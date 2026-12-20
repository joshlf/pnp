/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HelmiHW16RenamingModelCore

/-!
# Shared Lower-Bound Toolkit and Long-Lived Adaptive Renaming Lower Bound (Helmi-Higham-Woelfel 2014/2016)

This module establishes the shared asynchronous MWMR lower-bound toolkit and formalizes the full
space lower bound for long-lived loose adaptive renaming from Section 3 of:

- Maryam Helmi, Lisa Higham, and Philipp Woelfel,
  *"Space Bounds for Adaptive Renaming"*,
  *DISC 2014* (`doi:10.1007/978-3-662-45174-8_21`), full version `arXiv:1603.04067v6`.

## Main Results

1. **Shared Lower-Bound Toolkit (Section 1):**
   - `choice_of_soloTerminating`: extracts a witness `Choice` value from solo-termination.
   - `FirstWriteWitness`, `firstWriteOutside`, and `soloStopBeforeNewWrite_single`: stopping
     lemmas preserving single-call `getName()` executions and extracting minimal prefixes before
     new register writes.
   - `extractExactCover`, `exactCover_extend`, and `blockWrite_erase_proc`: covering and
     block-write obliteration helpers.
   - `SilentProcs` and `filterSilentProcs_indist`: silent-subset erasure showing that removing
     steps of processes that never wrote yields an indistinguishable execution for all others.
   - `batchSoloGetName_bounded`: sequential solo completion from a quiescent configuration with
     explicit `f`-adaptive name bounds.
   - `trivialZeroRegAlg`: explicit `0`-register deterministic wait-free renaming object used for
     sharpness boundary witnesses.
2. **Long-Lived Loose Renaming Lower Bound (Section 2 / Paper Section 3):**
   - `IsInvisible` and `IsInvisiblyNamed` (`l`-invisibly-named configurations).
   - `lemma_3_1_no_invisiblyNamed` (Lemma 3.1): no reachable `(n - d)`-invisibly-named
     configuration exists when `1 <= n`, `d <= n`, `d <= b`, and `f(d) <= n - 1`.
   - `lemma_3_2_invisiblyNamed_step` (Lemma 3.2): from any reachable `l`-invisibly-named
     configuration with `l + d + 1 <= n`, some schedule of at most `d + 1` processes either
     exactly covers `d + 1` registers or reaches an `(l + 1)`-invisibly-named configuration,
     requiring only `d`-boundedness because the first covering process performs zero writes.
   - `theorem_3_3_longLived_lower_bound` (Theorem 3.3): every non-deterministic solo-terminating
     long-lived `d`-bounded `f`-adaptive renaming algorithm with `1 <= d <= n` and
     `f(d) <= n - 1` uses at least `d + 1` registers.
   - `corollary_3_1_longLived_additive` (Corollary 3.1): for `c + 2 <= n` (`b = n - c >= 2`),
     long-lived `b`-bounded `(k + c)`-adaptive renaming requires at least `b` registers.
   - `corollary_3_1_sharpness_ce`: sharpness witness showing that at `c = n - 1`, `b = 1`
     (`n >= 1`), `0` registers suffice (each process `p` immediately returns `p.val + 1`).
-/

set_option autoImplicit false

namespace PNP.HelmiHW16RenamingLowerBoundsCore

open PNP.HelmiHW16RenamingModelCore

/-! ## Section 1: Shared Lower-Bound Infrastructure -/

/-- Any solo-terminating `getName()` algorithm on `n >= 1` processes has a nonempty `Choice` type. -/
theorem choice_of_soloTerminating {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hget : IsSoloTerminatingGetName A) (hn : 0 < n) : Nonempty Choice := by
  let p : Fin n := Fin.mk 0 hn
  cases hget (initCfg A) p (reachable_init A) (Or.inl (A.init_idle p)) with
  | intro sigma hs =>
    cases hs with
    | intro x hx =>
      cases sigma with
      | nil =>
        have hi := A.init_idle p
        have ho := hx.2
        simp only [OwnsName, exec_nil, initCfg] at ho
        rw [hi] at ho; cases ho
      | cons st _ => exact Nonempty.intro st.2

/-- If a schedule `sigma` is `S`-only, then `procsOf sigma` has length at most `S.length`. -/
theorem procsOf_length_le_of_isSetOnly {n : Nat} {Choice : Type}
    {S : List (Fin n)} {sigma : Schedule n Choice}
    (hS : IsSetOnly (fun p => Membership.mem S p) sigma) :
    (procsOf sigma).length <= S.length := by
  apply nodup_subset_length_le (nodup_procsOf sigma)
  intro p hp
  cases mem_procsOf.mp hp with
  | intro st hst => rw [<- hst.2]; exact hS st hst.1

/-- Filtering `List.finRange n` by membership in a `Nodup` list `S` yields length `S.length`. -/
theorem filter_mem_finRange_length {n : Nat} {S : List (Fin n)} (hS : S.Nodup) :
    ((List.finRange n).filter (fun p => decide (Membership.mem S p))).length = S.length := by
  have h1 : ((List.finRange n).filter (fun p => decide (Membership.mem S p))).length <= S.length :=
    nodup_subset_length_le ((List.nodup_finRange n).filter _)
      (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  have h2 : S.length <= ((List.finRange n).filter (fun p => decide (Membership.mem S p))).length :=
    nodup_subset_length_le hS
      (fun p hp => List.mem_filter.mpr (And.intro (List.mem_finRange p) (decide_eq_true hp)))
  omega

/-- Every singleton list has no duplicates. -/
theorem nodup_singleton {alpha : Type} (x : alpha) : [x].Nodup :=
  List.nodup_cons.mpr (And.intro (fun h => by cases h) List.nodup_nil)

/-- Partition identity on `List.filter`: filtered and complemented counts sum to `xs.length`. -/
theorem list_filter_partition_length {alpha : Type} (xs : List alpha) (p : alpha -> Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases hpa : p a <;> (simp [hpa]; omega)

/-- Removing a `Nodup` subset `Q'` from a `Nodup` list `Q` via filter reduces length by `Q'.length`. -/
theorem length_filter_not_mem_subset {alpha : Type} [DecidableEq alpha]
    {Q Q' : List alpha} (hQ : Q.Nodup) (hQ' : Q'.Nodup)
    (hsub : forall x, Membership.mem Q' x -> Membership.mem Q x) :
    (Q.filter (fun x => !decide (Membership.mem Q' x))).length + Q'.length = Q.length := by
  have hpart := list_filter_partition_length Q (fun x => decide (Membership.mem Q' x))
  have h1 : (Q.filter (fun x => decide (Membership.mem Q' x))).length <= Q'.length :=
    nodup_subset_length_le (hQ.filter _) (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have h2 : Q'.length <= (Q.filter (fun x => decide (Membership.mem Q' x))).length :=
    nodup_subset_length_le hQ'
      (fun x hx => List.mem_filter.mpr (And.intro (hsub x hx) (decide_eq_true hx)))
  omega

/-- An idle process does not participate (`participates A C p = false`). -/
theorem participates_false_of_isIdle {n m : Nat} {State Val Choice : Type}
    {A : SharedMemAlg n m State Val Choice} {C : Config n m State Val} {p : Fin n}
    (hi : IsIdle A C p) : participates A C p = false := by
  unfold participates; unfold IsIdle at hi; rw [hi]; rfl

/-- If `participates A C p = false`, then `IsIdle A C p`. -/
theorem isIdle_of_participates_false {n m : Nat} {State Val Choice : Type}
    {A : SharedMemAlg n m State Val Choice} {C : Config n m State Val} {p : Fin n}
    (h : participates A C p = false) : IsIdle A C p := by
  unfold participates at h; unfold IsIdle
  cases hph : A.phase (C.proc p) with
  | idle => rfl
  | inGetName => rw [hph] at h; cases h
  | ownsName _ => rw [hph] at h; cases h
  | inRelName => rw [hph] at h; cases h

/-- A `SingleGetNameExec` always ends with `OwnsName A (exec A C sigma) p x`. -/
theorem singleGetNameExec_owns {n m : Nat} {State Val Choice : Type}
    {A : SharedMemAlg n m State Val Choice} {C : Config n m State Val}
    {sigma : Schedule n Choice} {p : Fin n} {x : Nat}
    (hs : SingleGetNameExec A C sigma p x) : OwnsName A (exec A C sigma) p x := by
  cases hs.2 with | intro _ h1 => cases h1 with | intro _ h2 => exact h2.2.2.1

/-- A `SingleGetNameExec` of a `p`-only schedule transfers across configurations indistinguishable
to `p`. -/
theorem singleGetNameExec_of_indist {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {C1 C2 : Config n m State Val}
    {sigma : Schedule n Choice} {p : Fin n} {x : Nat}
    (hind : IndistTo (fun q => q = p) C1 C2)
    (honly : IsProcOnly p sigma)
    (hsingle : SingleGetNameExec A C1 sigma p x) :
    SingleGetNameExec A C2 sigma p x := by
  have hidle2 : IsIdle A C2 p := by unfold IsIdle; rw [<- hind.1 p rfl]; exact hsingle.1
  cases hsingle.2 with
  | intro st h1 =>
    cases h1 with
    | intro rest h2 =>
      refine And.intro hidle2 (Exists.intro st (Exists.intro rest
        (And.intro h2.1 (And.intro h2.2.1 (And.intro ?_ ?_)))))
      . have hend := indist_exec_of_setOnly A hind honly
        unfold OwnsName; rw [<- hend.1 p rfl]; exact h2.2.2.1
      . intro s1 s2 hrest hs2
        have honly1 : IsProcOnly p (st :: s1) := fun s hs => by
          apply honly s; rw [h2.1, hrest]
          cases hs with
          | head => exact List.mem_cons_self
          | tail _ hs' => exact List.mem_cons_of_mem st (List.mem_append_left s2 hs')
        have hmid := (indist_exec_of_setOnly A hind honly1).1 p rfl
        simp only [exec_cons] at hmid
        rw [<- hmid]
        exact h2.2.2.2 s1 s2 hrest hs2

/-- Witness for the first step of a schedule `sigma` that writes outside register set `L`. -/
inductive FirstWriteWitness {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (L : List (Fin m))
    (C : Config n m State Val) (sigma : Schedule n Choice) : Prop where
  -- Prefix `pre` writing only to `L`, followed by step `st` in `sigma` covering `reg` outside `L`.
  | mk (pre : Schedule n Choice) (st : Step n Choice) (reg : Fin m)
      (pre_sub : forall s, Membership.mem pre s -> Membership.mem sigma s)
      (st_mem : Membership.mem sigma st)
      (pre_writes : WritesOnlyIn A L C pre)
      (reg_not_mem : Not (Membership.mem L reg))
      (covers : Covers A (exec A C pre) st.1 reg) :
      FirstWriteWitness A L C sigma

/-- If `sigma` does not satisfy `WritesOnlyIn A L C sigma`, extract a `FirstWriteWitness`. -/
theorem firstWriteOutside {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {L : List (Fin m)}
    {C : Config n m State Val} {sigma : Schedule n Choice}
    (hnot : Not (WritesOnlyIn A L C sigma)) :
    FirstWriteWitness A L C sigma := by
  induction sigma generalizing C with
  | nil => exact False.elim (hnot trivial)
  | cons st rest ih =>
    by_cases hst : forall r, StepWritesReg A C st r -> Membership.mem L r
    . cases ih (fun hr => hnot (And.intro hst hr)) with
      | mk pre st' r hsub hmem hw hr hcov =>
        refine FirstWriteWitness.mk (st :: pre) st' r ?_ (List.mem_cons_of_mem st hmem)
          (And.intro hst hw) hr hcov
        intro s hs
        cases hs with
        | head => exact List.mem_cons_self
        | tail _ hs' => exact List.mem_cons_of_mem st (hsub s hs')
    . have hex : Exists fun r => Not (Membership.mem L r) /\ StepWritesReg A C st r :=
        Classical.byContradiction (fun hnone => hst (fun r hwr =>
          Classical.byContradiction (fun hnotL => hnone (Exists.intro r (And.intro hnotL hwr)))))
      cases hex with
      | intro r hr =>
        exact FirstWriteWitness.mk [] st r (fun _ h => by cases h) List.mem_cons_self
          trivial hr.1 hr.2

/-- Single-call solo-stopping lemma: given an idle process `p` and a `p`-only schedule `sigma`
completing `p`'s `getName()`, there exists a `p`-only schedule `gamma` writing only to `L` such
that either (1) `SingleGetNameExec A C gamma p y` for some `y`, or (2) `p` covers some register
`r` outside `L` in `exec A C gamma`. -/
theorem soloStopBeforeNewWrite_single {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (p : Fin n) (L : List (Fin m)) (sigma : Schedule n Choice) (x : Nat)
    (hidle : IsIdle A C p) (honly : IsProcOnly p sigma)
    (howns : OwnsName A (exec A C sigma) p x) :
    Exists fun gamma =>
      IsProcOnly p gamma /\
      WritesOnlyIn A L C gamma /\
      ((Exists fun y => SingleGetNameExec A C gamma p y) \/
       (Exists fun r => Not (Membership.mem L r) /\ Covers A (exec A C gamma) p r)) := by
  cases soloCompleteGetName_single A C p sigma x hidle honly howns with
  | intro tau h1 =>
    cases h1 with
    | intro y htau =>
      by_cases hw : WritesOnlyIn A L C tau
      . exact Exists.intro tau (And.intro htau.1 (And.intro hw (Or.inl (Exists.intro y htau.2))))
      . cases firstWriteOutside A hw with
        | mk pre st r hsub hmem hpre_w hr hcov =>
          have hstp : st.1 = p := htau.1 st hmem
          rw [hstp] at hcov
          exact Exists.intro pre (And.intro (fun s hs => htau.1 s (hsub s hs))
            (And.intro hpre_w (Or.inr (Exists.intro r (And.intro hr hcov)))))

/-- Extract an exact cover `Q''` (subset of `Q`) of `L` from any `CoversSet A C Q L` when
`L.Nodup`. -/
theorem extractExactCover {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    {Q : List (Fin n)} {L : List (Fin m)}
    (hL : L.Nodup) (hcov : CoversSet A C Q L) :
    Exists fun Q'' =>
      (forall p, Membership.mem Q'' p -> Membership.mem Q p) /\
      ExactCover A C Q'' L := by
  let w : { r : Fin m // Membership.mem L r } -> Fin n := fun r => Classical.choose (hcov r.1 r.2)
  have hw_mem : forall r : { r : Fin m // Membership.mem L r }, Membership.mem Q (w r) :=
    fun r => (Classical.choose_spec (hcov r.1 r.2)).1
  have hw_cov : forall r : { r : Fin m // Membership.mem L r }, Covers A C (w r) r.1 :=
    fun r => (Classical.choose_spec (hcov r.1 r.2)).2
  let Q'' := L.attach.map w
  have hQ''_nd : Q''.Nodup := by
    apply nodup_map_of_inj w (nodup_attach_of_nodup hL)
    intro a b hab
    have h1 := hw_cov a; rw [hab] at h1
    exact Subtype.ext (covers_unique_reg A C h1 (hw_cov b))
  have hQ''_sub : forall p, Membership.mem Q'' p -> Membership.mem Q p := fun _ hp => by
    cases List.mem_map.mp hp with | intro r hr => rw [<- hr.2]; exact hw_mem r
  have hQ''_cov : CoversSet A C Q'' L := fun r hr =>
    Exists.intro (w (Subtype.mk r hr)) (And.intro
      (List.mem_map.mpr (Exists.intro (Subtype.mk r hr) (And.intro (List.mem_attach L _) rfl)))
      (hw_cov (Subtype.mk r hr)))
  exact Exists.intro Q'' (And.intro hQ''_sub (And.intro hQ''_nd (And.intro hL
    (And.intro (by simp [Q'']) hQ''_cov))))

/-- Extending an `ExactCover A C (a :: tail) L` by a `p`-only schedule `gamma` (`p` outside
`a :: tail`) where `p` covers a register `r'` outside `L`. -/
theorem exactCover_extend {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {C : Config n m State Val}
    {a p : Fin n} {tail : List (Fin n)} {L : List (Fin m)} {r' : Fin m}
    {gamma : Schedule n Choice}
    (hex : ExactCover A C (a :: tail) L)
    (hp_not : Not (Membership.mem (a :: tail) p))
    (hr'_not : Not (Membership.mem L r'))
    (hgam_only : IsProcOnly p gamma)
    (hcov_p : Covers A (exec A C gamma) p r') :
    ExactCover A (exec A C gamma) (a :: p :: tail) (r' :: L) := by
  have hpc := List.nodup_cons.mp hex.1
  have hp_ne_a : Not (p = a) := fun h => hp_not (by subst h; exact List.mem_cons_self)
  have hnd' : (a :: p :: tail).Nodup := by
    refine List.nodup_cons.mpr (And.intro ?_
      (List.nodup_cons.mpr (And.intro (fun h => hp_not (List.mem_cons_of_mem a h)) hpc.2)))
    intro hm
    cases hm with
    | head => exact hp_ne_a rfl
    | tail _ h => exact hpc.1 h
  refine And.intro hnd' (And.intro (List.nodup_cons.mpr (And.intro hr'_not hex.2.1))
    (And.intro (by have hl := hex.2.2.1; simp only [List.length_cons] at hl |-; omega) ?_))
  intro reg hreg
  cases hreg with
  | head => exact Exists.intro p (And.intro (List.mem_cons_of_mem a List.mem_cons_self) hcov_p)
  | tail _ hregL =>
    cases hex.2.2.2 reg hregL with
    | intro w hw =>
      have hwp : Not (w = p) := fun h => hp_not (by rw [<- h]; exact hw.1)
      have hproc := exec_proc_unaffected A C
        (fun st hst heq => hwp (heq.symm.trans (hgam_only st hst)))
      refine Exists.intro w (And.intro ?_ (by unfold Covers; rw [hproc]; exact hw.2))
      cases hw.1 with
      | head => exact List.mem_cons_self
      | tail _ hwt => exact List.mem_cons_of_mem a (List.mem_cons_of_mem p hwt)

/-- Block-write erasure of a single process `p`: if `P` exactly covers `L` in `C` and `gamma` is a
`p`-only schedule (`p not in P`) writing only to `L`, then executing `blockWriteSched P tau0` from
`C` and from `exec A C gamma` yields configurations indistinguishable to all processes `!= p`. -/
theorem blockWrite_erase_proc {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {C : Config n m State Val}
    {P : List (Fin n)} {L : List (Fin m)} {p : Fin n} {gamma : Schedule n Choice} (tau0 : Choice)
    (hex : ExactCover A C P L)
    (hp_not : Not (Membership.mem P p))
    (hgam_only : IsProcOnly p gamma)
    (hgam_wL : WritesOnlyIn A L C gamma) :
    IndistTo (fun z => Not (z = p))
      (exec A C (blockWriteSched P tau0))
      (exec A (exec A C gamma) (blockWriteSched P tau0)) := by
  have hpeq : forall z, Not (z = p) -> C.proc z = (exec A C gamma).proc z := fun z hzp =>
    (exec_proc_unaffected A C (fun st hst heq => hzp (heq.symm.trans (hgam_only st hst)))).symm
  have hoblit := blockWrite_obliterate A tau0 hex
    (fun z hz => hpeq z (fun h => hp_not (by rw [<- h]; exact hz)))
    (fun r hr => (exec_reg_outside_writesOnlyIn A hgam_wL hr).symm)
  exact indistTo_mono hoblit hpeq

/-- In any reachable configuration of a one-shot algorithm, every process is in `idle`,
`inGetName`, or `ownsName` (ready for `batchSoloCompleteGetName`). -/
theorem oneShot_all_ready {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (hos : IsOneShot A)
    {C : Config n m State Val} (hC : Reachable A C) (q : Fin n) :
    IsIdle A C q \/ A.phase (C.proc q) = ProcPhase.inGetName \/
    Exists fun x => OwnsName A C q x := by
  have hno_rel := oneShot_no_inRelName A hos hC q
  cases hph : A.phase (C.proc q) with
  | idle => exact Or.inl hph
  | inGetName => exact Or.inr (Or.inl rfl)
  | ownsName x => exact Or.inr (Or.inr (Exists.intro x hph))
  | inRelName => exact False.elim (hno_rel hph)

/-- Predicate that no step taken by any process in `S` writes to any register during `(C; sigma)`. -/
def SilentProcs {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (S : Fin n -> Prop) :
    Config n m State Val -> Schedule n Choice -> Prop
  | _, [] => True
  | C, st :: rest =>
    (S st.1 -> forall r, Not (StepWritesReg A C st r)) /\
    SilentProcs A S (stepCfg A C st) rest

/-- Concatenation preserves `SilentProcs`. -/
theorem silentProcs_append {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {S : Fin n -> Prop}
    {C : Config n m State Val} {s1 s2 : Schedule n Choice}
    (h1 : SilentProcs A S C s1) (h2 : SilentProcs A S (exec A C s1) s2) :
    SilentProcs A S C (s1 ++ s2) := by
  induction s1 generalizing C with
  | nil => exact h2
  | cons _ _ ih => exact And.intro h1.1 (ih h1.2 h2)

/-- Any schedule that contains no steps by processes in `S` satisfies `SilentProcs A S`. -/
theorem silentProcs_of_disjoint {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {S : Fin n -> Prop}
    (C : Config n m State Val) {sigma : Schedule n Choice}
    (hdisj : forall st, Membership.mem sigma st -> Not (S st.1)) :
    SilentProcs A S C sigma := by
  induction sigma generalizing C with
  | nil => trivial
  | cons st rest ih =>
    exact And.intro (fun hs _ _ => False.elim (hdisj st List.mem_cons_self hs))
      (ih (stepCfg A C st) (fun s hs => hdisj s (List.mem_cons_of_mem st hs)))

/-- Any schedule performing no writes (`WritesOnlyIn A []`) satisfies `SilentProcs A S` for every `S`. -/
theorem silentProcs_of_noWrite {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (S : Fin n -> Prop)
    {C : Config n m State Val} {sigma : Schedule n Choice}
    (hnw : WritesOnlyIn A [] C sigma) :
    SilentProcs A S C sigma := by
  induction sigma generalizing C with
  | nil => trivial
  | cons _ _ ih => exact And.intro (fun _ r hwr => by cases hnw.1 r hwr) (ih hnw.2)

/-- Silent-subset erasure: deleting all steps of processes in `Q'` from a schedule `rho` in which
no process in `Q'` writes to any register yields a configuration indistinguishable from
`exec A D0 rho` to all processes outside `Q'`. -/
theorem filterSilentProcs_indist {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (Q' : List (Fin n))
    (D0 : Config n m State Val) (rho : Schedule n Choice)
    (hsil : SilentProcs A (fun p => Membership.mem Q' p) D0 rho) :
    let rho' := rho.filter (fun st => !decide (Membership.mem Q' st.1))
    IndistTo (fun p => Not (Membership.mem Q' p)) (exec A D0 rho) (exec A D0 rho') := by
  suffices hgen : forall (C1 C2 : Config n m State Val) (s : Schedule n Choice),
      IndistTo (fun p => Not (Membership.mem Q' p)) C1 C2 ->
      SilentProcs A (fun p => Membership.mem Q' p) C1 s ->
      IndistTo (fun p => Not (Membership.mem Q' p))
        (exec A C1 s) (exec A C2 (s.filter (fun st => !decide (Membership.mem Q' st.1)))) by
    exact hgen D0 D0 rho (indistTo_refl _ D0) hsil
  intro C1 C2 s
  induction s generalizing C1 C2 with
  | nil => intro hind _; exact hind
  | cons st rest ih =>
    intro hind hsil'
    by_cases hmem : Membership.mem Q' st.1
    . have hb : (!decide (Membership.mem Q' st.1)) = false := by simp [hmem]
      simp only [List.filter_cons, hb, Bool.false_eq_true, ite_false, exec_cons]
      apply ih (stepCfg A C1 st) C2 _ hsil'.2
      refine And.intro (fun p hp => ?_) (fun r => ?_)
      . have hne : Not (p = st.1) := fun heq => by subst heq; exact hp hmem
        rw [stepCfg_proc_other A C1 st hne]; exact hind.1 p hp
      . have hnw := hsil'.1 hmem
        have hreg_eq : (stepCfg A C1 st).reg r = C1.reg r := by
          simp only [stepCfg]
          cases hact : A.action st.1 (C1.proc st.1) with
          | invokeGetName _ => rfl
          | invokeRelName _ => rfl
          | readReg _ _ => rfl
          | writeReg r' v next =>
            exact False.elim (hnw r' (Exists.intro v (Exists.intro next hact)))
          | halt => rfl
        rw [hreg_eq]; exact hind.2 r
    . have hb : (!decide (Membership.mem Q' st.1)) = true := by simp [hmem]
      simp only [List.filter_cons, hb, ite_true, exec_cons]
      exact ih (stepCfg A C1 st) (stepCfg A C2 st)
        (indist_step_of_mem A hind st hmem) hsil'.2

/-- Sequential solo-completion of a `Nodup` list `S` from a reachable quiescent configuration `D`
in a `b`-bounded `f`-adaptive renaming algorithm (`S.length <= b`, `f` non-decreasing), giving
every `p` in `S` a valid name in `{1, ..., f S.length}`. -/
theorem batchSoloGetName_bounded {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {b : Nat} {f : Nat -> Nat}
    (hspec : IsRenamingSpec A b f)
    (hget : IsSoloTerminatingGetName A)
    (hmono : forall x y, x <= y -> f x <= f y)
    {D : Config n m State Val} (hD_reach : Reachable A D) (hD_qui : IsQuiescent A D)
    (S : List (Fin n)) (hS : S.Nodup) (hSb : S.length <= b) :
    Exists fun sigma =>
      IsSetOnly (fun p => Membership.mem S p) sigma /\
      forall p, Membership.mem S p ->
        Exists fun x => OwnsName A (exec A D sigma) p x /\ 1 <= x /\ x <= f S.length := by
  suffices hgen : forall (todo done : List (Fin n)) (C : Config n m State Val),
      Reachable A C -> todo.Nodup -> done.Nodup ->
      (forall p, Membership.mem todo p -> Not (Membership.mem done p)) ->
      done.length + todo.length <= b ->
      (forall p, participates A C p = true -> Membership.mem done p) ->
      (forall p, Membership.mem done p ->
        Exists fun x => OwnsName A C p x /\ 1 <= x /\ x <= f (done.length + todo.length)) ->
      Exists fun sigma =>
        IsSetOnly (fun p => Membership.mem todo p) sigma /\
        forall p, Membership.mem todo p \/ Membership.mem done p ->
          Exists fun x => OwnsName A (exec A C sigma) p x /\
            1 <= x /\ x <= f (done.length + todo.length) by
    cases hgen S [] D hD_reach hS List.nodup_nil (fun _ _ h => by cases h) (by simpa using hSb)
      (fun p hp => by have hf := participates_false_of_isIdle (hD_qui p); rw [hf] at hp; cases hp)
      (fun _ h => by cases h) with
    | intro sigma hsig =>
      refine Exists.intro sigma (And.intro hsig.1 (fun p hp => ?_))
      have hres := hsig.2 p (Or.inl hp); simpa using hres
  intro todo
  induction todo with
  | nil =>
    intro done C _ _ _ _ _ _ hdone_own
    refine Exists.intro [] (And.intro (isSetOnly_nil _) (fun p hp => ?_))
    cases hp with
    | inl hnil => cases hnil
    | inr hd => exact hdone_own p hd
  | cons a rest ih =>
    intro done C hC htodo_nd hdone_nd hdisj hbound hpart hdone_own
    have htc := List.nodup_cons.mp htodo_nd
    have ha_not_done : Not (Membership.mem done a) := hdisj a List.mem_cons_self
    have ha_idle : IsIdle A C a := by
      apply isIdle_of_participates_false
      cases hp : participates A C a with
      | false => rfl
      | true => exact False.elim (ha_not_done (hpart a hp))
    cases hget C a hC (Or.inl ha_idle) with
    | intro sa hsa =>
      cases hsa with
      | intro xa hxa =>
        cases soloCompleteGetName_single A C a sa xa ha_idle hxa.1 hxa.2 with
        | intro gam hgam1 =>
          cases hgam1 with
          | intro ya hya =>
            have hgam_only := hya.1
            have hsingle := hya.2
            have hmax_le : maxParticipants A C gam <= (a :: done).length := by
              apply maxParticipants_le_of_bound A C gam (a :: done)
              . intro p hp; exact List.mem_cons_of_mem a (hpart p hp)
              . intro st hst; rw [hgam_only st hst]; exact List.mem_cons_self
            have htot_eq : (a :: done).length + rest.length =
                done.length + (a :: rest).length := by
              simp only [List.length_cons]; omega
            have hmax_tot : maxParticipants A C gam <= done.length + (a :: rest).length := by
              simp only [List.length_cons] at hmax_le |-; omega
            have hya_own : OwnsName A (exec A C gam) a ya := singleGetNameExec_owns hsingle
            have hya_pos : 1 <= ya :=
              hspec.pos_names (exec A C gam) a ya (reachable_exec A hC gam) hya_own
            have hya_ub : ya <= f (done.length + (a :: rest).length) :=
              Nat.le_trans
                (hspec.adaptive_names C gam a ya hC hsingle (Nat.le_trans hmax_tot hbound))
                (hmono _ _ hmax_tot)
            have hdone1_nd : (a :: done).Nodup :=
              List.nodup_cons.mpr (And.intro ha_not_done hdone_nd)
            have hdisj1 : forall p, Membership.mem rest p -> Not (Membership.mem (a :: done) p) := by
              intro p hp hm
              cases hm with
              | head => exact htc.1 hp
              | tail _ hmd => exact hdisj p (List.mem_cons_of_mem a hp) hmd
            have hpart1 : forall p, participates A (exec A C gam) p = true ->
                Membership.mem (a :: done) p := by
              intro p hp
              by_cases hpa : p = a
              . subst hpa; exact List.mem_cons_self
              . have hproc := exec_proc_unaffected A C (fun st hst heq =>
                  hpa (heq.symm.trans (hgam_only st hst)))
                simp only [participates, hproc] at hp
                exact List.mem_cons_of_mem a (hpart p hp)
            have hdone1_own : forall p, Membership.mem (a :: done) p ->
                Exists fun x => OwnsName A (exec A C gam) p x /\
                  1 <= x /\ x <= f ((a :: done).length + rest.length) := by
              intro p hp; rw [htot_eq]
              cases hp with
              | head => exact Exists.intro ya (And.intro hya_own (And.intro hya_pos hya_ub))
              | tail _ hpd =>
                have hne : Not (p = a) := fun h => by subst h; exact ha_not_done hpd
                have hproc := exec_proc_unaffected A C (fun st hst heq =>
                  hne (heq.symm.trans (hgam_only st hst)))
                cases hdone_own p hpd with
                | intro xp hxp =>
                  exact Exists.intro xp
                    (And.intro (by unfold OwnsName; rw [hproc]; exact hxp.1) hxp.2)
            cases ih (a :: done) (exec A C gam) (reachable_exec A hC gam) htc.2 hdone1_nd
              hdisj1 (by omega) hpart1 hdone1_own with
            | intro srest hsrest =>
              refine Exists.intro (gam ++ srest) (And.intro (isSetOnly_append
                (isSetOnly_mono hgam_only (fun _ h => by subst h; exact List.mem_cons_self))
                (isSetOnly_mono hsrest.1 (fun _ h => List.mem_cons_of_mem a h))) ?_)
              intro p hp; rw [exec_append]
              have hp' : Membership.mem rest p \/ Membership.mem (a :: done) p := by
                cases hp with
                | inl h1 =>
                  cases h1 with
                  | head => exact Or.inr List.mem_cons_self
                  | tail _ h2 => exact Or.inl h2
                | inr h2 => exact Or.inr (List.mem_cons_of_mem a h2)
              have hres := hsrest.2 p hp'; rw [htot_eq] at hres; exact hres

/-- Explicit `0`-register deterministic algorithm (`State := Option Nat`) where each process
`p : Fin n` immediately returns its identifier `p.val + 1` in `getName()` and (when
`longLived = true`) immediately returns to `idle` in `relName()`. -/
def trivialZeroRegAlg (n : Nat) (longLived : Bool) : SharedMemAlg n 0 (Option Nat) Unit Unit where
  initState := fun _ => none
  initReg := fun r => Fin.elim0 r
  phase := fun s =>
    match s with
    | none => ProcPhase.idle
    | some x => ProcPhase.ownsName x
  action := fun p s =>
    match s with
    | none => StepAction.invokeGetName (fun _ => some (p.val + 1))
    | some _ =>
      if longLived then StepAction.invokeRelName (fun _ => none)
      else StepAction.halt
  init_idle := fun _ => rfl
  idle_action := fun p s h => by
    cases s with
    | none => exact Exists.intro (fun _ => some (p.val + 1)) rfl
    | some _ => cases h
  invokeGetName_phase := fun p s next tau ha => by
    cases s with
    | none => injection ha with hnext; subst hnext; exact Or.inr (Exists.intro (p.val + 1) rfl)
    | some _ => cases longLived <;> cases ha
  inGetName_action := fun _ s h => by cases s <;> cases h
  inGetName_read_phase := fun _ s _ _ _ _ h _ => by cases s <;> cases h
  inGetName_write_phase := fun _ s _ _ _ _ h _ => by cases s <;> cases h
  ownsName_action := fun _ s x h => by
    cases s with
    | none => cases h
    | some _ =>
      cases longLived
      . exact Or.inl rfl
      . exact Or.inr (Exists.intro (fun _ => none) rfl)
  invokeRelName_phase := fun _ s next tau ha => by
    cases s with
    | none => cases ha
    | some _ =>
      cases longLived
      . cases ha
      . injection ha with hnext; subst hnext; exact Or.inr rfl
  inRelName_action := fun _ s h => by cases s <;> cases h
  inRelName_read_phase := fun _ s _ _ _ _ h _ => by cases s <;> cases h
  inRelName_write_phase := fun _ s _ _ _ _ h _ => by cases s <;> cases h

/-- Invariant for `trivialZeroRegAlg`: in every reachable configuration, each process `p` has local
state `none` (`idle`) or `some (p.val + 1)` (`ownsName (p.val + 1)`). -/
theorem trivialZeroRegAlg_reachable_inv (n : Nat) (longLived : Bool)
    {C : Config n 0 (Option Nat) Unit} (hC : Reachable (trivialZeroRegAlg n longLived) C)
    (p : Fin n) :
    C.proc p = none \/ C.proc p = some (p.val + 1) := by
  have hgen : forall (sigma : Schedule n Unit) (D : Config n 0 (Option Nat) Unit),
      (forall q, D.proc q = none \/ D.proc q = some (q.val + 1)) ->
      forall q, (exec (trivialZeroRegAlg n longLived) D sigma).proc q = none \/
        (exec (trivialZeroRegAlg n longLived) D sigma).proc q = some (q.val + 1) := by
    intro sigma
    induction sigma with
    | nil => intro D hD q; exact hD q
    | cons st rest ih =>
      intro D hD q
      apply ih (stepCfg (trivialZeroRegAlg n longLived) D st)
      intro r
      by_cases hne : Not (r = st.1)
      . rw [stepCfg_proc_other (trivialZeroRegAlg n longLived) D st hne]; exact hD r
      . have heq : r = st.1 := Classical.byContradiction (fun h => hne h)
        subst heq
        cases hD st.1 with
        | inl hi => right; simp [stepCfg, trivialZeroRegAlg, hi]
        | inr ho =>
          cases longLived
          . right; simp [stepCfg, trivialZeroRegAlg, ho]
          . left; simp [stepCfg, trivialZeroRegAlg, ho]
  cases hC with
  | intro sigma hsig =>
    subst hsig
    exact hgen sigma (initCfg (trivialZeroRegAlg n longLived)) (fun _ => Or.inl rfl) p

/-- Helper: in any reachable configuration of `trivialZeroRegAlg`, an owned name equals `p.val + 1`. -/
theorem trivialZeroRegAlg_owned_eq (n : Nat) (longLived : Bool)
    {C : Config n 0 (Option Nat) Unit} (hC : Reachable (trivialZeroRegAlg n longLived) C)
    {p : Fin n} {x : Nat} (hp : OwnsName (trivialZeroRegAlg n longLived) C p x) :
    x = p.val + 1 := by
  unfold OwnsName at hp
  cases trivialZeroRegAlg_reachable_inv n longLived hC p with
  | inl hi => rw [hi] at hp; cases hp
  | inr ho =>
    rw [ho] at hp
    change ProcPhase.ownsName (p.val + 1) = ProcPhase.ownsName x at hp
    injection hp with h
    exact h.symm

/-- `trivialZeroRegAlg n longLived` satisfies `IsRenamingSpec` for `b`-bounded
`(fun k => k + (n - 1))`-adaptive renaming for any `b` and `n >= 1`. -/
theorem trivialZeroRegAlg_spec (n b : Nat) (longLived : Bool) (hn : 1 <= n) :
    IsRenamingSpec (trivialZeroRegAlg n longLived) b (fun k => k + (n - 1)) where
  unique_names := fun C p q x y hC hp hq hne heq => by
    have hpx := trivialZeroRegAlg_owned_eq n longLived hC hp
    have hqy := trivialZeroRegAlg_owned_eq n longLived hC hq
    exact hne (Fin.ext (by omega))
  pos_names := fun C p x hC hp => by
    have hpx := trivialZeroRegAlg_owned_eq n longLived hC hp
    omega
  adaptive_names := fun C_start sigma p x hC_start hsingle _ => by
    have hx := trivialZeroRegAlg_owned_eq n longLived
      (reachable_exec _ hC_start sigma) (singleGetNameExec_owns hsingle)
    have hpart1 : 1 <= maxParticipants (trivialZeroRegAlg n longLived) C_start sigma := by
      cases hsingle.2 with
      | intro st h1 =>
        cases h1 with
        | intro rest h2 =>
          rw [h2.1, maxParticipants]
          have hnone : C_start.proc p = none := by
            have hid := hsingle.1
            unfold IsIdle at hid
            cases hc : C_start.proc p with
            | none => rfl
            | some _ => rw [hc] at hid; cases hid
          have hstep_own : (stepCfg (trivialZeroRegAlg n longLived) C_start st).proc p =
              some (p.val + 1) := by
            simp [stepCfg, trivialZeroRegAlg, h2.2.1, hnone]
          have hnum_pos : 1 <= numParticipants (trivialZeroRegAlg n longLived)
              (stepCfg (trivialZeroRegAlg n longLived) C_start st) := by
            unfold numParticipants
            apply length_filter_pos _ (List.mem_finRange p)
            unfold participates; rw [hstep_own]; rfl
          exact Nat.le_trans hnum_pos
            (Nat.le_trans (numParticipants_le_maxParticipants _ _ rest) (Nat.le_max_right _ _))
    have hp_lt : p.val < n := p.isLt
    omega

/-- `trivialZeroRegAlg n longLived` has obstruction-free (1-step) `getName()`. -/
theorem trivialZeroRegAlg_obsFree_getName (n : Nat) (longLived : Bool) :
    IsObstructionFreeGetName (trivialZeroRegAlg n longLived) := by
  intro C p hC hph
  cases trivialZeroRegAlg_reachable_inv n longLived hC p with
  | inl hi =>
    refine Exists.intro 1 (Exists.intro (p.val + 1) ?_)
    simp [OwnsName, List.replicate, exec, stepCfg, trivialZeroRegAlg, hi]
  | inr ho =>
    cases hph with
    | inl h1 => unfold IsIdle at h1; rw [ho] at h1; cases h1
    | inr h2 => rw [ho] at h2; cases h2

/-- `trivialZeroRegAlg n true` has solo-terminating (1-step) `relName()`. -/
theorem trivialZeroRegAlg_soloRelName (n : Nat) :
    IsSoloTerminatingRelName (trivialZeroRegAlg n true) := by
  intro C p hC hph
  cases trivialZeroRegAlg_reachable_inv n true hC p with
  | inl hi =>
    cases hph with
    | inl ho => cases ho with | intro _ hx => unfold OwnsName at hx; rw [hi] at hx; cases hx
    | inr hr => rw [hi] at hr; cases hr
  | inr ho =>
    refine Exists.intro [(p, ())] (And.intro ?_ ?_)
    . intro st hst; cases hst with | head => rfl | tail _ h => cases h
    . simp [IsIdle, exec, stepCfg, trivialZeroRegAlg, ho]

/-! ## Section 2: Long-Lived Loose Renaming Lower Bound (Paper Section 3) -/

/-- Process set `Q` is invisible in configuration `C` if there exists a reachable quiescent
configuration `D` indistinguishable from `C` to all processes outside `Q` (Section 3). -/
def IsInvisible {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (Q : Fin n -> Prop) : Prop :=
  Exists fun D => Reachable A D /\ IsQuiescent A D /\ IndistTo (fun p => Not (Q p)) C D

/-- Configuration `C` is `l`-invisibly-named if there is a `Nodup` set `Q` of `l` processes that
all own names in `{1, ..., n - 1}` in `C` and are invisible in `C` (Section 3). -/
def IsInvisiblyNamed {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val) (l : Nat) : Prop :=
  Exists fun Q : List (Fin n) =>
    Q.Nodup /\ Q.length = l /\
    (forall p, Membership.mem Q p -> Exists fun x => OwnsName A C p x /\ 1 <= x /\ x <= n - 1) /\
    IsInvisible A C (fun p => Membership.mem Q p)

/-- The initial configuration `initCfg A` is `0`-invisibly-named. -/
theorem initCfg_zero_invisiblyNamed {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) :
    IsInvisiblyNamed A (initCfg A) 0 :=
  Exists.intro [] (And.intro List.nodup_nil (And.intro rfl (And.intro (fun _ h => by cases h)
    (Exists.intro (initCfg A) (And.intro (reachable_init A)
      (And.intro (fun p => A.init_idle p) (indistTo_refl _ _)))))))

/-- Lemma 3.1 (no `(n - d)`-invisibly-named configuration): for any `n >= 1`, `d <= n`, `d <= b`,
and non-decreasing `f` with `f(d) <= n - 1`, there is no reachable `(n - d)`-invisibly-named
configuration in any solo-terminating `b`-bounded `f`-adaptive renaming algorithm. -/
theorem lemma_3_1_no_invisiblyNamed {n m b d : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {f : Nat -> Nat}
    (hspec : IsRenamingSpec A b f)
    (hget : IsSoloTerminatingGetName A)
    (hmono : forall x y, x <= y -> f x <= f y)
    (hn : 1 <= n) (hdn : d <= n) (hdb : d <= b) (hfd : f d <= n - 1)
    {C : Config n m State Val} (hC : Reachable A C) :
    Not (IsInvisiblyNamed A C (n - d)) := by
  intro hinv
  cases hinv with
  | intro Q hQ =>
    cases hQ.2.2.2 with
    | intro D hD =>
      let Qbar := (List.finRange n).filter (fun p => !decide (Membership.mem Q p))
      have hQbar_nd : Qbar.Nodup := (List.nodup_finRange n).filter _
      have hQbar_len : Qbar.length = d := by
        have hpart := fin_partition_card (fun p : Fin n => decide (Membership.mem Q p))
        have hQf := filter_mem_finRange_length hQ.1
        have hQl := hQ.2.1
        have hQd : Qbar.length =
            ((List.finRange n).filter (fun i => !decide (Membership.mem Q i))).length := rfl
        omega
      have hQbar_notQ : forall p, Membership.mem Qbar p -> Not (Membership.mem Q p) := fun p hp => by
        have hc := (List.mem_filter.mp hp).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc
      cases batchSoloGetName_bounded A hspec hget hmono hD.1 hD.2.1 Qbar hQbar_nd (by omega) with
      | intro sigma hsig =>
        have hind_end := indist_exec_of_setOnly A hD.2.2 (isSetOnly_mono hsig.1 hQbar_notQ)
        have hall_own : forall p : Fin n,
            Exists fun x => OwnsName A (exec A C sigma) p x /\ 1 <= x /\ x <= n - 1 := by
          intro p
          by_cases hpQ : Membership.mem Q p
          . have hproc := exec_proc_unaffected A C (fun st hst heq =>
              hQbar_notQ st.1 (hsig.1 st hst) (by rw [heq]; exact hpQ))
            cases hQ.2.2.1 p hpQ with
            | intro x hx =>
              exact Exists.intro x (And.intro (by unfold OwnsName; rw [hproc]; exact hx.1) hx.2)
          . have hpbar : Membership.mem Qbar p :=
              List.mem_filter.mpr (And.intro (List.mem_finRange p) (by simp [hpQ]))
            cases hsig.2 p hpbar with
            | intro x hx =>
              rw [hQbar_len] at hx
              exact Exists.intro x
                (And.intro (by unfold OwnsName; rw [hind_end.1 p hpQ]; exact hx.1)
                  (And.intro hx.2.1 (Nat.le_trans hx.2.2 hfd)))
        let nameOf : Fin n -> Nat := fun p => Classical.choose (hall_own p)
        have hname_spec : forall p,
            OwnsName A (exec A C sigma) p (nameOf p) /\ 1 <= nameOf p /\ nameOf p <= n - 1 :=
          fun p => Classical.choose_spec (hall_own p)
        have hle := pigeonhole_nat_range (P := List.finRange n) (B := n - 1) nameOf
          (List.nodup_finRange n) (fun p _ => (hname_spec p).2)
          (fun p q _ _ heq => Classical.byContradiction (fun hne =>
            hspec.unique_names (exec A C sigma) p q (nameOf p) (nameOf q)
              (reachable_exec A hC sigma) (hname_spec p).1 (hname_spec q).1 hne heq))
        rw [List.length_finRange] at hle; omega

/-- Lemma 3.2 (inductive step for long-lived renaming): for any `1 <= d <= b`, `f(d) <= n - 1`,
`l + d + 1 <= n`, and any reachable `l`-invisibly-named configuration `C` of a solo-terminating
long-lived `b`-bounded `f`-adaptive renaming algorithm, there exists a schedule `sigma` using at
most `d + 1` processes such that in `exec A C sigma`, either `d + 1` distinct registers are
exactly covered or `exec A C sigma` is `(l + 1)`-invisibly-named. -/
theorem lemma_3_2_invisiblyNamed_step {n m b d l : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {f : Nat -> Nat}
    (hspec : IsRenamingSpec A b f)
    (hget : IsSoloTerminatingGetName A)
    (hrel : IsSoloTerminatingRelName A)
    (hmono : forall x y, x <= y -> f x <= f y)
    (hd1 : 1 <= d) (hdb : d <= b) (hfd : f d <= n - 1) (hldn : l + d + 1 <= n)
    {C : Config n m State Val} (hC : Reachable A C) (hinv : IsInvisiblyNamed A C l) :
    Exists fun sigma =>
      (procsOf sigma).length <= d + 1 /\
      ((Exists fun P => Exists fun L =>
          L.length = d + 1 /\ ExactCover A (exec A C sigma) P L) \/
       IsInvisiblyNamed A (exec A C sigma) (l + 1)) := by
  cases choice_of_soloTerminating A hget (by omega) with
  | intro tau0 =>
    cases hinv with
    | intro Q hQ =>
      cases hQ.2.2.2 with
      | intro D hD =>
        have hQ_nd := hQ.1; have hQ_len := hQ.2.1; have hQ_own := hQ.2.2.1
        have hD_reach := hD.1; have hD_qui := hD.2.1; have hCD := hD.2.2
        cases exists_not_mem_of_length_lt hQ_nd (by omega) with
        | intro p0 hp0_notQ =>
          have hp0_idle : IsIdle A C p0 := by
            unfold IsIdle; rw [hCD.1 p0 hp0_notQ]; exact hD_qui p0
          cases hget C p0 hC (Or.inl hp0_idle) with
          | intro s0 hs0 =>
            cases hs0 with
            | intro x0 hx0 =>
              cases soloStopBeforeNewWrite_single A C p0 [] s0 x0 hp0_idle hx0.1 hx0.2 with
              | intro delta1 hd1_spec =>
                have hd1_only := hd1_spec.1; have hd1_nw := hd1_spec.2.1
                cases hd1_spec.2.2 with
                | inl hfin0 =>
                  cases hfin0 with
                  | intro y0 hy0 =>
                    have hsingD := singleGetNameExec_of_indist A
                      (indistTo_mono hCD (fun q hq => by subst hq; exact hp0_notQ)) hd1_only hy0
                    have hmax1 : maxParticipants A D delta1 <= 1 :=
                      maxParticipants_le_of_bound A D delta1 [p0]
                        (fun q hq => by
                          have hf := participates_false_of_isIdle (hD_qui q)
                          rw [hf] at hq; cases hq)
                        (fun st hst => by rw [hd1_only st hst]; exact List.mem_cons_self)
                    have hy0_own := singleGetNameExec_owns hy0
                    have hy0_pos :=
                      hspec.pos_names (exec A C delta1) p0 y0 (reachable_exec A hC delta1) hy0_own
                    have hy0_ub : y0 <= n - 1 := Nat.le_trans
                      (hspec.adaptive_names D delta1 p0 y0 hD_reach hsingD (by omega))
                      (Nat.le_trans (hmono _ _ (by omega)) hfd)
                    have hind_nw := noWrite_indist A hd1_only hd1_nw
                    refine Exists.intro delta1 (And.intro ?_ (Or.inr ?_))
                    . have hpl := procsOf_length_le_of_isSetOnly (S := [p0])
                        (isSetOnly_mono hd1_only (fun _ h => by subst h; exact List.mem_cons_self))
                      simp only [List.length_cons, List.length_nil] at hpl; omega
                    . refine Exists.intro (p0 :: Q)
                        (And.intro (List.nodup_cons.mpr (And.intro hp0_notQ hQ_nd))
                          (And.intro (by simp [hQ_len]) (And.intro ?_ ?_)))
                      . intro q hq
                        cases hq with
                        | head => exact Exists.intro y0 (And.intro hy0_own (And.intro hy0_pos hy0_ub))
                        | tail _ hqQ =>
                          have hne : Not (q = p0) := fun h => by subst h; exact hp0_notQ hqQ
                          have hproc := exec_proc_unaffected A C (fun st hst heq =>
                            hne (heq.symm.trans (hd1_only st hst)))
                          cases hQ_own q hqQ with
                          | intro xq hxq =>
                            exact Exists.intro xq
                              (And.intro (by unfold OwnsName; rw [hproc]; exact hxq.1) hxq.2)
                      . exact Exists.intro D (And.intro hD_reach (And.intro hD_qui (indistTo_trans
                          (indistTo_mono hind_nw (fun q hq heq =>
                            hq (by subst heq; exact List.mem_cons_self)))
                          (indistTo_mono hCD (fun q hq hmQ => hq (List.mem_cons_of_mem p0 hmQ))))))
                | inr hcov0 =>
                  cases hcov0 with
                  | intro r0 hr0 =>
                    suffices hloop : forall (rem : Nat) (Ptail : List (Fin n)) (L : List (Fin m))
                        (deltaTail : Schedule n Choice),
                        Ptail.length + rem = d -> (p0 :: Ptail).Nodup ->
                        (forall z, Membership.mem (p0 :: Ptail) z -> Not (Membership.mem Q z)) ->
                        L.Nodup -> L.length = Ptail.length + 1 ->
                        IsSetOnly (fun z => Membership.mem Ptail z) deltaTail ->
                        ExactCover A (exec A C (delta1 ++ deltaTail)) (p0 :: Ptail) L ->
                        Exists fun sigma =>
                          (procsOf sigma).length <= d + 1 /\
                          ((Exists fun P => Exists fun L' =>
                              L'.length = d + 1 /\ ExactCover A (exec A C sigma) P L') \/
                           IsInvisiblyNamed A (exec A C sigma) (l + 1)) by
                      have hex0 : ExactCover A (exec A C (delta1 ++ [])) [p0] [r0] := by
                        simp only [List.append_nil]
                        refine And.intro (nodup_singleton p0)
                          (And.intro (nodup_singleton r0) (And.intro rfl (fun r hr => by
                            cases hr with
                            | head => exact Exists.intro p0 (And.intro List.mem_cons_self hr0.2)
                            | tail _ h => cases h)))
                      exact hloop d [] [r0] [] (Nat.zero_add d) (nodup_singleton p0)
                        (fun _ hz => by
                          cases hz with | head => exact hp0_notQ | tail _ h => cases h)
                        (nodup_singleton r0) rfl (isSetOnly_nil _) hex0
                    intro rem
                    induction rem with
                    | zero =>
                      intro Ptail L deltaTail hlen _ _ _ hLlen htail_only hex
                      have hset : IsSetOnly (fun z => Membership.mem (p0 :: Ptail) z)
                          (delta1 ++ deltaTail) :=
                        isSetOnly_append
                          (isSetOnly_mono hd1_only (fun _ h => by subst h; exact List.mem_cons_self))
                          (isSetOnly_mono htail_only (fun _ h => List.mem_cons_of_mem p0 h))
                      have hpl := procsOf_length_le_of_isSetOnly hset
                      simp only [List.length_cons] at hpl
                      exact Exists.intro (delta1 ++ deltaTail) (And.intro (by omega)
                        (Or.inl (Exists.intro (p0 :: Ptail) (Exists.intro L
                          (And.intro (by omega) hex)))))
                    | succ rem' ih =>
                      intro Ptail L deltaTail hlen hnd hdisjQ hLnd hLlen htail_only hex
                      have hcomb_nd : ((p0 :: Ptail) ++ Q).Nodup := List.nodup_append.mpr
                        (And.intro hnd (And.intro hQ_nd
                          (fun a ha b hb hab => by subst hab; exact hdisjQ a ha hb)))
                      have hcomb_lt : ((p0 :: Ptail) ++ Q).length < n := by
                        rw [List.length_append, List.length_cons, hQ_len]; omega
                      cases exists_not_mem_of_length_lt hcomb_nd hcomb_lt with
                      | intro p hp_not =>
                        have hp_notP : Not (Membership.mem (p0 :: Ptail) p) :=
                          fun h => hp_not (List.mem_append_left Q h)
                        have hp_notQ : Not (Membership.mem Q p) :=
                          fun h => hp_not (List.mem_append_right (p0 :: Ptail) h)
                        have hp_ne_p0 : Not (p = p0) :=
                          fun h => hp_notP (by subst h; exact List.mem_cons_self)
                        let Pcov := p0 :: Ptail
                        have hset_cur : IsSetOnly (fun z => Membership.mem Pcov z)
                            (delta1 ++ deltaTail) :=
                          isSetOnly_append
                            (isSetOnly_mono hd1_only
                              (fun _ h => by subst h; exact List.mem_cons_self))
                            (isSetOnly_mono htail_only (fun _ h => List.mem_cons_of_mem p0 h))
                        let Ccur := exec A C (delta1 ++ deltaTail)
                        have hCcur_reach := reachable_exec A hC (delta1 ++ deltaTail)
                        have hp_idle : IsIdle A Ccur p := by
                          have hproc := exec_proc_unaffected A C (q := p) (fun st hst heq =>
                            hp_notP (by rw [<- heq]; exact hset_cur st hst))
                          unfold IsIdle; rw [hproc, hCD.1 p hp_notQ]; exact hD_qui p
                        cases hget Ccur p hCcur_reach (Or.inl hp_idle) with
                        | intro sp hsp =>
                          cases hsp with
                          | intro xp hxp =>
                            cases soloStopBeforeNewWrite_single A Ccur p L sp xp hp_idle hxp.1
                                hxp.2 with
                            | intro gamma hgam =>
                              have hgam_only := hgam.1; have hgam_wL := hgam.2.1
                              cases hgam.2.2 with
                              | inr hcov_new =>
                                cases hcov_new with
                                | intro r' hr' =>
                                  have hex' :=
                                    exactCover_extend A hex hp_notP hr'.1 hgam_only hr'.2
                                  have hceq : exec A C (delta1 ++ (deltaTail ++ gamma)) =
                                      exec A Ccur gamma := by
                                    simp only [Ccur, exec_append]
                                  rw [<- hceq] at hex'
                                  have hdisjQ' : forall z, Membership.mem (p0 :: p :: Ptail) z ->
                                      Not (Membership.mem Q z) := fun z hz => by
                                    cases hz with
                                    | head => exact hdisjQ p0 List.mem_cons_self
                                    | tail _ hz1 =>
                                      cases hz1 with
                                      | head => exact hp_notQ
                                      | tail _ hz2 => exact hdisjQ z (List.mem_cons_of_mem p0 hz2)
                                  exact ih (p :: Ptail) (r' :: L) (deltaTail ++ gamma)
                                    (by simp only [List.length_cons]; omega) hex'.1 hdisjQ' hex'.2.1
                                    (by simp only [List.length_cons]; omega)
                                    (isSetOnly_append
                                      (isSetOnly_mono htail_only
                                        (fun _ h => List.mem_cons_of_mem p h))
                                      (isSetOnly_mono hgam_only
                                        (fun _ h => by subst h; exact List.mem_cons_self)))
                                    hex'
                              | inl hfin_p =>
                                cases hfin_p with
                                | intro yp hyp =>
                                  have hind_U :
                                      IndistTo (fun z => Not (z = p0) /\ Not (Membership.mem Q z))
                                        (exec A C delta1) D := indistTo_trans
                                    (indistTo_mono (noWrite_indist A hd1_only hd1_nw)
                                      (fun _ h => h.1))
                                    (indistTo_mono hCD (fun _ h => h.2))
                                  have htail_U :
                                      IsSetOnly (fun z => Not (z = p0) /\ Not (Membership.mem Q z))
                                        deltaTail := fun st hst =>
                                    And.intro
                                      (fun heq => (List.nodup_cons.mp hnd).1
                                        (by rw [<- heq]; exact htail_only st hst))
                                      (hdisjQ st.1 (List.mem_cons_of_mem p0 (htail_only st hst)))
                                  have hind_cur :
                                      IndistTo (fun z => Not (z = p0) /\ Not (Membership.mem Q z))
                                        Ccur (exec A D deltaTail) := by
                                    have hceq : Ccur = exec A (exec A C delta1) deltaTail :=
                                      exec_append A C delta1 deltaTail
                                    rw [hceq]; exact indist_exec_of_setOnly A hind_U htail_U
                                  have hsing_D := singleGetNameExec_of_indist A
                                    (indistTo_mono hind_cur (fun z hz => by
                                      subst hz; exact And.intro hp_ne_p0 hp_notQ))
                                    hgam_only hyp
                                  have hmax_le :
                                      maxParticipants A (exec A D deltaTail) gamma <=
                                        (p :: Ptail).length :=
                                    maxParticipants_le_of_bound A (exec A D deltaTail) gamma
                                      (p :: Ptail)
                                      (fun q hq => by
                                        by_cases hqm : Membership.mem Ptail q
                                        . exact List.mem_cons_of_mem p hqm
                                        . exfalso
                                          have hproc := exec_proc_unaffected A D (q := q) (fun st hst heq =>
                                            hqm (by rw [<- heq]; exact htail_only st hst))
                                          have hf := participates_false_of_isIdle (hD_qui q)
                                          unfold participates at hq hf
                                          rw [hproc] at hq; rw [hf] at hq; cases hq)
                                      (fun st hst => by
                                        rw [hgam_only st hst]; exact List.mem_cons_self)
                                  have hyp_own := singleGetNameExec_owns hyp
                                  have hyp_pos := hspec.pos_names (exec A Ccur gamma) p yp
                                    (reachable_exec A hCcur_reach gamma) hyp_own
                                  have hle_d : maxParticipants A (exec A D deltaTail) gamma <= d := by
                                    simp only [List.length_cons] at hmax_le; omega
                                  have hyp_ub : yp <= n - 1 := Nat.le_trans
                                    (hspec.adaptive_names (exec A D deltaTail) gamma p yp
                                      (reachable_exec A hD_reach deltaTail) hsing_D
                                      (Nat.le_trans hle_d hdb))
                                    (Nat.le_trans (hmono _ _ hle_d) hfd)
                                  let pi := blockWriteSched Pcov tau0
                                  let Cpost := exec A Ccur gamma
                                  have hpi_only := blockWriteSched_setOnly Pcov tau0
                                  have hind_pi1 : IndistTo (fun q => Not (Membership.mem (p :: Q) q))
                                      (exec A Cpost pi) (exec A Ccur pi) :=
                                    indistTo_symm (indistTo_mono
                                      (blockWrite_erase_proc A tau0 hex hp_notP hgam_only hgam_wL)
                                      (fun q hq heq => hq (by subst heq; exact List.mem_cons_self)))
                                  have hind_pi2 : IndistTo (fun q => Not (Membership.mem Q q))
                                      (exec A Ccur pi) (exec A D ((delta1 ++ deltaTail) ++ pi)) := by
                                    have h1 : exec A Ccur pi =
                                        exec A C ((delta1 ++ deltaTail) ++ pi) :=
                                      (exec_append A C (delta1 ++ deltaTail) pi).symm
                                    rw [h1]
                                    exact indist_exec_of_setOnly A hCD
                                      (isSetOnly_mono (isSetOnly_append hset_cur hpi_only) hdisjQ)
                                  have hind_pi := indistTo_trans hind_pi1
                                    (indistTo_mono hind_pi2
                                      (fun q hq hmQ => hq (List.mem_cons_of_mem p hmQ)))
                                  cases batchSoloToIdle A hget hrel
                                      (reachable_exec A hD_reach ((delta1 ++ deltaTail) ++ pi))
                                      Pcov hnd with
                                  | intro alpha halpha =>
                                    have halpha_notpQ :
                                        IsSetOnly (fun q => Not (Membership.mem (p :: Q) q))
                                          alpha := fun st hst hm => by
                                      have hc := halpha.1 st hst
                                      cases hm with
                                      | head => exact hp_notP hc
                                      | tail _ hmQ => exact hdisjQ st.1 hc hmQ
                                    let sigma_full := ((delta1 ++ deltaTail) ++ gamma) ++ (pi ++ alpha)
                                    have hCfull_eq : exec A C sigma_full =
                                        exec A (exec A Cpost pi) alpha := by
                                      simp only [sigma_full, Cpost, Ccur, exec_append]
                                    have hD'_qui : IsQuiescent A
                                        (exec A (exec A D ((delta1 ++ deltaTail) ++ pi)) alpha) := by
                                      intro q
                                      by_cases hqP : Membership.mem Pcov q
                                      . exact halpha.2 q hqP
                                      . have hall_Pcov := isSetOnly_append
                                          (isSetOnly_append hset_cur hpi_only) halpha.1
                                        have hproc : (exec A
                                            (exec A D ((delta1 ++ deltaTail) ++ pi)) alpha).proc q =
                                            D.proc q := by
                                          rw [<- exec_append]
                                          exact exec_proc_unaffected A D (fun st hst heq =>
                                            hqP (by rw [<- heq]; exact hall_Pcov st hst))
                                        unfold IsIdle; rw [hproc]; exact hD_qui q
                                    refine Exists.intro sigma_full (And.intro ?_ (Or.inr ?_))
                                    . have hsig_set :
                                          IsSetOnly (fun z => Membership.mem (p :: Pcov) z)
                                            sigma_full :=
                                        isSetOnly_append
                                          (isSetOnly_append
                                            (isSetOnly_mono hset_cur
                                              (fun _ h => List.mem_cons_of_mem p h))
                                            (isSetOnly_mono hgam_only
                                              (fun _ h => by subst h; exact List.mem_cons_self)))
                                          (isSetOnly_mono (isSetOnly_append hpi_only halpha.1)
                                            (fun _ h => List.mem_cons_of_mem p h))
                                      have hpl := procsOf_length_le_of_isSetOnly hsig_set
                                      simp only [Pcov, List.length_cons] at hpl; omega
                                    . refine Exists.intro (p :: Q)
                                        (And.intro (List.nodup_cons.mpr (And.intro hp_notQ hQ_nd))
                                          (And.intro (by simp [hQ_len]) (And.intro ?_ ?_)))
                                      . intro q hq
                                        have hq_notP : Not (Membership.mem Pcov q) := by
                                          cases hq with
                                          | head => exact hp_notP
                                          | tail _ hqQ => intro hm; exact hdisjQ q hm hqQ
                                        have hproc_pa : (exec A C sigma_full).proc q = Cpost.proc q := by
                                          rw [hCfull_eq, <- exec_append]
                                          exact exec_proc_unaffected A Cpost (fun st hst heq =>
                                            hq_notP (by
                                              rw [<- heq]
                                              exact (isSetOnly_append hpi_only halpha.1) st hst))
                                        cases hq with
                                        | head =>
                                          exact Exists.intro yp (And.intro
                                            (by unfold OwnsName; rw [hproc_pa]; exact hyp_own)
                                            (And.intro hyp_pos hyp_ub))
                                        | tail _ hqQ =>
                                          have hproc_c : Cpost.proc q = C.proc q := by
                                            have h1 : Cpost =
                                                exec A C ((delta1 ++ deltaTail) ++ gamma) := by
                                              simp only [Cpost, Ccur, exec_append]
                                            rw [h1]
                                            exact exec_proc_unaffected A C (fun st hst heq => by
                                              have hset1 := isSetOnly_append
                                                (isSetOnly_mono hset_cur
                                                  (fun _ h => List.mem_cons_of_mem p h))
                                                (isSetOnly_mono hgam_only
                                                  (fun _ h => by subst h; exact List.mem_cons_self))
                                              have hm := hset1 st hst; rw [heq] at hm
                                              cases hm with
                                              | head => exact hp_notQ hqQ
                                              | tail _ hmP => exact hdisjQ q hmP hqQ)
                                          cases hQ_own q hqQ with
                                          | intro xq hxq =>
                                            exact Exists.intro xq (And.intro
                                              (by unfold OwnsName; rw [hproc_pa, hproc_c]; exact hxq.1)
                                              hxq.2)
                                      . refine Exists.intro
                                          (exec A (exec A D ((delta1 ++ deltaTail) ++ pi)) alpha)
                                          (And.intro
                                            (reachable_exec A (reachable_exec A hD_reach _) alpha)
                                            (And.intro hD'_qui ?_))
                                        rw [hCfull_eq]
                                        exact indist_exec_of_setOnly A hind_pi halpha_notpQ

/-- Theorem 3.3 (long-lived loose renaming lower bound): for any `1 <= d <= n`, `d <= b`, and
non-decreasing `f` with `f(d) <= n - 1`, every non-deterministic solo-terminating long-lived
`b`-bounded `f`-adaptive renaming algorithm requires at least `d + 1` shared registers. -/
theorem theorem_3_3_longLived_lower_bound {n m b d : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {f : Nat -> Nat}
    (hspec : IsRenamingSpec A b f)
    (hget : IsSoloTerminatingGetName A)
    (hrel : IsSoloTerminatingRelName A)
    (hmono : forall x y, x <= y -> f x <= f y)
    (hd1 : 1 <= d) (hdn : d <= n) (hdb : d <= b) (hfd : f d <= n - 1) :
    d + 1 <= m := by
  suffices hreach : forall (k l : Nat) (C : Config n m State Val),
      l + k = n - d -> Reachable A C -> IsInvisiblyNamed A C l -> d + 1 <= m by
    exact hreach (n - d) 0 (initCfg A) (Nat.zero_add _) (reachable_init A)
      (initCfg_zero_invisiblyNamed A)
  intro k
  induction k with
  | zero =>
    intro l C hl hC hinv
    have hle : l = n - d := by omega
    subst hle
    exact False.elim
      (lemma_3_1_no_invisiblyNamed A hspec hget hmono (by omega) hdn hdb hfd hC hinv)
  | succ k' ih =>
    intro l C hl hC hinv
    cases lemma_3_2_invisiblyNamed_step A hspec hget hrel hmono hd1 hdb hfd (by omega) hC hinv with
    | intro sigma hsig =>
      cases hsig.2 with
      | inl hcov =>
        cases hcov with | intro _ hP => cases hP with | intro L hL =>
          have hle := coversSet_card_le_m hL.2.2.2.2 hL.2.2.1; omega
      | inr hinv' => exact ih (l + 1) (exec A C sigma) (by omega) (reachable_exec A hC sigma) hinv'

/-- Corollary 3.1 (long-lived additive loose renaming lower bound): for any `c <= n - 2` and
`b = n - c >= 2`, every non-deterministic solo-terminating long-lived `b`-bounded
`(k + c)`-adaptive renaming algorithm requires at least `b` shared registers. -/
theorem corollary_3_1_longLived_additive {n m c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hspec : IsRenamingSpec A (n - c) (fun k => k + c))
    (hget : IsSoloTerminatingGetName A)
    (hrel : IsSoloTerminatingRelName A)
    (hcn : c + 2 <= n) :
    n - c <= m := by
  have hres := theorem_3_3_longLived_lower_bound (d := n - c - 1) A hspec hget hrel
    (fun _ _ hxy => by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-- Sharpness witness for Corollary 3.1: at `c = n - 1`, `b = n - c = 1` (`n >= 1`),
`trivialZeroRegAlg n true` is a `0`-register deterministic long-lived solo-terminating
`1`-bounded `(k + (n - 1))`-adaptive renaming object. -/
theorem corollary_3_1_sharpness_ce (n : Nat) (hn : 1 <= n) :
    let A := trivialZeroRegAlg n true
    IsLongLived A /\
    IsRenamingSpec A (n - (n - 1)) (fun k => k + (n - 1)) /\
    IsObstructionFreeGetName A /\
    IsSoloTerminatingGetName A /\
    IsSoloTerminatingRelName A /\
    (0 : Nat) < n - (n - 1) := by
  refine And.intro ?_ (And.intro (trivialZeroRegAlg_spec n (n - (n - 1)) true hn)
    (And.intro (trivialZeroRegAlg_obsFree_getName n true)
      (And.intro (obsFree_imp_soloTerminating _ (trivialZeroRegAlg_obsFree_getName n true))
        (And.intro (trivialZeroRegAlg_soloRelName n) (by omega)))))
  intro p s x hph
  cases s with
  | none => cases hph
  | some _ => exact Exists.intro (fun _ => none) rfl

end PNP.HelmiHW16RenamingLowerBoundsCore
