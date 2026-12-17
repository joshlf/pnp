/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchmidtSabel21SyncLockCore

/-!
# Schmidt-Schauss and Sabel (2021): One-Lock Impossibility and Blocking Types

This module formalizes Sections 3, 4, 5.1, and 5.2 from:
- Manfred Schmidt-Schauss and David Sabel,
  *"Minimal Translations from Synchronous Communication to Synchronizing Locks"*,
  *EXPRESS/SOS 2021*, EPTCS Vol. 339, pp. 59-75 (`doi:10.4204/EPTCS.339.7`,
  `arXiv:2108.11226v1`; Extended Version `arXiv:2107.14651v2`).

## Main Contents

1. **Deterministic Single-Subprocess Engine and `k = 1` Impossibility (Section 3):**
   - `execOps` and general `RedStar` lifting lemmas `redStar_of_execOps_done` and
     `redStar_of_execOps_blocked`.
   - `lem_3_1_one_lock_structure` and `thm_3_2_one_lock_impossible`.
2. **General `k >= 2` Constraints and Blocking Types (Section 4):**
   - `lem_4_1_full_execution`, `prop_4_2_put_take_ineq`, `BlockingSubType` and
     `TransBlockingType` (`Definition 4.3`), `lem_4_4_has_blocking_type`, and
     `lem_4_5_blocking_type_init`.
3. **Two-Lock Combinators, Store-Shifting, and Lemma 5.3 (Sections 5.1-5.3):**
   - `store2`, `splitAtLock`, `execOps_prefix_cases`, `execOps_noOpOn_eq_on`, `IsFlatSync`,
     `FlatMustConvAt2`, `flatMustConv_swap2`, `flatMustConv_flip`, `hasBlockingPrefix_swap2`,
     and `lem_5_3_no_t1_t2_prefix` for arbitrary initial stores.

All code uses pure Lean 4 core (`ml = 0`, `R = 0`, zero Mathlib imports).
-/

set_option autoImplicit false

namespace PNP.SchmidtSabel21

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Deterministic Runner and One-Lock Impossibility (Section 3) -/

/-- Result of greedily executing a lock operation list starting from store `C`. -/
inductive ExecRes (k : Nat) : Type where
  | done (t : Terminal) (C : Store k) : ExecRes k
  | blocked (i : Fin k) (rest : List (LockOp k)) (t : Terminal) (C : Store k) : ExecRes k

/-- Greedily run a lock operation list `ops` with terminal `t` from store `C` until
    either termination (`done`) or the first full-lock `put` (`blocked`). -/
def execOps {k : Nat} (C : Store k) (ops : List (LockOp k)) (t : Terminal) : ExecRes k :=
  match ops with
  | [] => ExecRes.done t C
  | .put i :: rest =>
    if C i then ExecRes.blocked i rest t C else execOps (Store.set C i true) rest t
  | .take i :: rest =>
    execOps (Store.set C i false) rest t

/-- Lifting `execOps C ops t = .done t C'` into multi-step lock reductions in context. -/
theorem redStar_of_execOps_done {k : Nat} (pre post : LockProc k)
    (C C' : Store k) (ops : List (LockOp k)) (t : Terminal)
    (h : execOps C ops t = ExecRes.done t C') :
    RedStar (LockStep k)
      (pre ++ [LockSubproc.mk ops t] ++ post, C)
      (pre ++ [LockSubproc.mk [] t] ++ post, C') := by
  induction ops generalizing C with
  | nil =>
    simp only [execOps, ExecRes.done.injEq] at h
    rw [h.2]; exact RedStar.refl _
  | cons op rest ih =>
    cases op with
    | put i =>
      simp only [execOps] at h
      by_cases hci : C i = true
      . rw [hci] at h; simp only [ite_true] at h; cases h
      . have hfalse : C i = false := Bool.eq_false_iff.mpr hci
        rw [hfalse] at h; simp only [Bool.false_eq_true, ite_false] at h
        have hs := LockStep.putStep pre post i rest t C hfalse
        exact RedStar.head hs (ih (Store.set C i true) h)
    | take i =>
      simp only [execOps] at h
      have hs := LockStep.takeStep pre post i rest t C
      exact RedStar.head hs (ih (Store.set C i false) h)

/-- Lifting `execOps C ops t = .blocked i rest t C'` into multi-step lock reductions. -/
theorem redStar_of_execOps_blocked {k : Nat} (pre post : LockProc k)
    (C C' : Store k) (ops rest : List (LockOp k)) (i : Fin k) (t : Terminal)
    (h : execOps C ops t = ExecRes.blocked i rest t C') :
    C' i = true /\
    RedStar (LockStep k)
      (pre ++ [LockSubproc.mk ops t] ++ post, C)
      (pre ++ [LockSubproc.mk (.put i :: rest) t] ++ post, C') := by
  induction ops generalizing C with
  | nil => simp [execOps] at h
  | cons op ops' ih =>
    cases op with
    | put j =>
      simp only [execOps] at h
      by_cases hcj : C j = true
      . rw [hcj] at h; simp only [ite_true, ExecRes.blocked.injEq] at h
        match h with
        | And.intro hji (And.intro hrest (And.intro _ hC)) =>
          subst hji; subst hrest; subst hC
          exact And.intro hcj (RedStar.refl _)
      . have hfalse : C j = false := Bool.eq_false_iff.mpr hcj
        rw [hfalse] at h; simp only [Bool.false_eq_true, ite_false] at h
        match ih (Store.set C j true) h with
        | And.intro hCi hred =>
          have hs := LockStep.putStep pre post j ops' t C hfalse
          exact And.intro hCi (RedStar.head hs hred)
    | take j =>
      simp only [execOps] at h
      match ih (Store.set C j false) h with
      | And.intro hCi hred =>
        have hs := LockStep.takeStep pre post j ops' t C
        exact And.intro hCi (RedStar.head hs hred)

/-- Lifting prefix execution `execOps C pref t = .done t C'` onto `pref ++ suff`. -/
theorem redStar_of_execOps_prefix {k : Nat} (pre post : LockProc k)
    (C C' : Store k) (pref suff : List (LockOp k)) (t : Terminal)
    (h : execOps C pref t = ExecRes.done t C') :
    RedStar (LockStep k)
      (pre ++ [LockSubproc.mk (pref ++ suff) t] ++ post, C)
      (pre ++ [LockSubproc.mk suff t] ++ post, C') := by
  induction pref generalizing C with
  | nil =>
    simp only [execOps, ExecRes.done.injEq] at h
    rw [h.2]; exact RedStar.refl _
  | cons op rest ih =>
    cases op with
    | put i =>
      simp only [execOps] at h
      by_cases hci : C i = true
      . rw [hci] at h; simp only [ite_true] at h; cases h
      . have hfalse : C i = false := Bool.eq_false_iff.mpr hci
        rw [hfalse] at h; simp only [Bool.false_eq_true, ite_false] at h
        have hs := LockStep.putStep pre post i (rest ++ suff) t C hfalse
        simpa [List.cons_append] using RedStar.head hs (ih (Store.set C i true) h)
    | take i =>
      simp only [execOps] at h
      have hs := LockStep.takeStep pre post i (rest ++ suff) t C
      simpa [List.cons_append] using RedStar.head hs (ih (Store.set C i false) h)

/-- Running `execOps` over `pref ++ suff` splits cleanly when `pref` finishes at `C'`. -/
theorem execOps_append {k : Nat} (C C' : Store k) (pref suff : List (LockOp k))
    (t : Terminal) (h : execOps C pref t = ExecRes.done t C') :
    execOps C (pref ++ suff) t = execOps C' suff t := by
  induction pref generalizing C with
  | nil =>
    simp only [execOps, ExecRes.done.injEq] at h
    rw [h.2]; rfl
  | cons op rest ih =>
    cases op with
    | put i =>
      simp only [execOps] at h
      by_cases hci : C i = true
      . rw [hci] at h; simp only [ite_true] at h; cases h
      . have hfalse : C i = false := Bool.eq_false_iff.mpr hci
        rw [hfalse] at h; simp only [Bool.false_eq_true, ite_false] at h
        simp only [List.cons_append, execOps, hfalse, Bool.false_eq_true, ite_false]
        exact ih (Store.set C i true) h
    | take i =>
      simp only [execOps] at h |-
      exact ih (Store.set C i false) h

/-- Every operation list either finishes via `execOps` or blocks at a full-lock `put`. -/
theorem execOps_total {k : Nat} (C : Store k) (ops : List (LockOp k)) (t : Terminal) :
    (Exists fun C' => execOps C ops t = ExecRes.done t C') \/
    (Exists fun i => Exists fun rest => Exists fun C' =>
      execOps C ops t = ExecRes.blocked i rest t C') := by
  induction ops generalizing C with
  | nil => exact Or.inl (Exists.intro C rfl)
  | cons op rest ih =>
    cases op with
    | put i =>
      by_cases hci : C i = true
      . exact Or.inr (Exists.intro i (Exists.intro rest (Exists.intro C
          (by simp [execOps, hci]))))
      . have hfalse : C i = false := Bool.eq_false_iff.mpr hci
        simp only [execOps, hfalse, Bool.false_eq_true, ite_false]
        exact ih (Store.set C i true)
    | take i =>
      simp only [execOps]
      exact ih (Store.set C i false)

/-- If every subprocess in `L` is empty or starts with a full-lock `put`, `(L, C)` is a
    normal form of `LockStep k`. -/
theorem isNormalForm_of_all_blocked {k : Nat} (L : LockProc k) (C : Store k)
    (hall : forall sub : LockSubproc k, Membership.mem L sub ->
      sub.ops = [] \/ Exists fun i => Exists fun rest => sub.ops = .put i :: rest /\ C i = true) :
    IsNormalForm (LockStep k) (L, C) := by
  intro cfg' hstep
  cases hstep with
  | putStep pre post i rest t _ hempty =>
    match hall (LockSubproc.mk (.put i :: rest) t) (by simp) with
    | Or.inl hnil => cases hnil
    | Or.inr (Exists.intro j (Exists.intro rest' (And.intro hput hfull))) =>
      cases hput; rw [hfull] at hempty; cases hempty
  | takeStep pre post i rest t _ =>
    match hall (LockSubproc.mk (.take i :: rest) t) (by simp) with
    | Or.inl hnil => cases hnil
    | Or.inr (Exists.intro j (Exists.intro rest' (And.intro hput _))) =>
      cases hput

/-- A single-subprocess `execOps C ops .succ = .done .succ C'` witness immediately gives
    `LockMayConv k ([LockSubproc.mk ops .succ], C)`. -/
theorem lockMayConv_of_execOps_done {k : Nat} (C C' : Store k) (ops : List (LockOp k))
    (h : execOps C ops .succ = ExecRes.done .succ C') :
    LockMayConv k ([LockSubproc.mk ops .succ], C) := by
  refine Exists.intro ([LockSubproc.mk [] .succ], C')
    (And.intro ?_ (by simp [IsSuccLockCfg, IsSuccLock]))
  simpa using redStar_of_execOps_done ([] : LockProc k) ([] : LockProc k) C C' ops .succ h

private theorem syncStep_length_ge_two {P Q : SyncProc} (h : SyncStep P Q) :
    2 <= P.length := by
  cases h <;> simp <;> omega

private theorem syncMayConv_singleton_false (u : SyncSubproc) (hne : Not (u = .succ)) :
    Not (SyncMayConv [u]) := by
  intro hmay
  match hmay with
  | Exists.intro Q (And.intro hred hsucc) =>
    cases RedStar.cases_head hred with
    | inl hEq =>
      rw [<- hEq] at hsucc
      simp only [IsSuccSync, List.mem_singleton] at hsucc
      exact hne hsucc.symm
    | inr hstep =>
      match hstep with
      | Exists.intro P1 (And.intro hs _) =>
        have hlen := syncStep_length_ge_two hs
        simp at hlen

private theorem execOps_blocks_of_correct {k : Nat} (IS : Store k)
    (tau : LockTranslation k) (hcorr : CorrectTranslation k IS tau) :
    (Exists fun i => Exists fun rest => Exists fun C' =>
      execOps IS tau.bang .succ = ExecRes.blocked i rest .succ C') /\
    (Exists fun i => Exists fun rest => Exists fun C' =>
      execOps IS tau.ques .succ = ExecRes.blocked i rest .succ C') := by
  have hbang : Exists fun i => Exists fun rest => Exists fun C' =>
      execOps IS tau.bang .succ = ExecRes.blocked i rest .succ C' := by
    match execOps_total IS tau.bang .succ with
    | Or.inl (Exists.intro C' hdone) =>
      have hmay : LockMayConv k (tau.transProc [.send .succ], IS) := by
        simpa [LockTranslation.transProc, LockTranslation.transSub] using
          lockMayConv_of_execOps_done IS C' tau.bang hdone
      have hsync : SyncMayConv [.send .succ] := (hcorr [.send .succ]).1.mpr hmay
      exact False.elim (syncMayConv_singleton_false (.send .succ) (by simp) hsync)
    | Or.inr hblk => exact hblk
  have hques : Exists fun i => Exists fun rest => Exists fun C' =>
      execOps IS tau.ques .succ = ExecRes.blocked i rest .succ C' := by
    match execOps_total IS tau.ques .succ with
    | Or.inl (Exists.intro C' hdone) =>
      have hmay : LockMayConv k (tau.transProc [.recv .succ], IS) := by
        simpa [LockTranslation.transProc, LockTranslation.transSub] using
          lockMayConv_of_execOps_done IS C' tau.ques hdone
      have hsync : SyncMayConv [.recv .succ] := (hcorr [.recv .succ]).1.mpr hmay
      exact False.elim (syncMayConv_singleton_false (.recv .succ) (by simp) hsync)
    | Or.inr hblk => exact hblk
  exact And.intro hbang hques

/-- Predicate asserting that no operation in `ops` touches lock `i`. -/
def NoOpOn {k : Nat} (i : Fin k) (ops : List (LockOp k)) : Prop :=
  forall op : LockOp k, Membership.mem ops op -> Not (op = .put i) /\ Not (op = .take i)

/-- `NoOpOn` distributes over list concatenation. -/
theorem noOpOn_append {k : Nat} (i : Fin k) (a b : List (LockOp k)) :
    NoOpOn i (a ++ b) <-> NoOpOn i a /\ NoOpOn i b := by
  simp only [NoOpOn, List.mem_append]
  exact Iff.intro (fun h => And.intro (fun o ho => h o (Or.inl ho)) (fun o ho => h o (Or.inr ho)))
    (fun h o ho => Or.elim ho (h.1 o) (h.2 o))

/-- Executing a `NoOpOn i` prefix leaves lock `i` unchanged. -/
theorem execOps_noOpOn_preserves {k : Nat} {i : Fin k}
    {ops : List (LockOp k)} {C C' : Store k} {t : Terminal}
    (hno : NoOpOn i ops) (h : execOps C ops t = ExecRes.done t C') :
    C' i = C i := by
  induction ops generalizing C with
  | nil =>
    simp only [execOps, ExecRes.done.injEq] at h
    rw [h.2]
  | cons op rest ih =>
    have hhead := hno op (by simp)
    have htail : NoOpOn i rest := fun o ho => hno o (List.mem_cons_of_mem op ho)
    cases op with
    | put j =>
      have hne : Not (i = j) := fun heq => hhead.1 (congrArg LockOp.put heq.symm)
      simp only [execOps] at h
      cases hcj : C j
      . rw [hcj] at h; simp only [Bool.false_eq_true, ite_false] at h
        rw [ih htail h]
        simp [Store.set, hne]
      . rw [hcj] at h; simp only [ite_true] at h; cases h
    | take j =>
      have hne : Not (i = j) := fun heq => hhead.2 (congrArg LockOp.take heq.symm)
      simp only [execOps] at h
      rw [ih htail h]
      simp [Store.set, hne]

/-- A completed `a ++ [.put i] ++ b` run with `NoOpOn i b` leaves lock `i` full. -/
theorem execOps_done_put_noOpOn_full {k : Nat} {i : Fin k}
    {a b : List (LockOp k)} {C C' : Store k} {t : Terminal}
    (hno : NoOpOn i b) (h : execOps C (a ++ [.put i] ++ b) t = ExecRes.done t C') :
    C' i = true := by
  induction a generalizing C with
  | nil =>
    simp only [List.nil_append, List.cons_append, execOps] at h
    cases hci : C i
    . rw [hci] at h; simp only [Bool.false_eq_true, ite_false] at h
      rw [execOps_noOpOn_preserves hno h]
      simp [Store.set]
    . rw [hci] at h; simp only [ite_true] at h; cases h
  | cons op rest ih =>
    cases op with
    | put j =>
      simp only [List.cons_append, execOps] at h
      cases hcj : C j
      . rw [hcj] at h; simp only [Bool.false_eq_true, ite_false] at h
        exact ih h
      . rw [hcj] at h; simp only [ite_true] at h; cases h
    | take j =>
      simp only [List.cons_append, execOps] at h
      exact ih h

/-- `execOps` behavior is independent of the terminal marker `t`. -/
theorem execOps_term_done {k : Nat} {C C' : Store k} {ops : List (LockOp k)} {t1 t2 : Terminal}
    (h : execOps C ops t1 = ExecRes.done t1 C') :
    execOps C ops t2 = ExecRes.done t2 C' := by
  induction ops generalizing C with
  | nil =>
    simp only [execOps, ExecRes.done.injEq, true_and] at h |-
    exact h
  | cons op rest ih =>
    cases op with
    | put j =>
      simp only [execOps] at h |-
      cases hcj : C j
      . rw [hcj] at h; simp only [Bool.false_eq_true, ite_false] at h
        simp only [Bool.false_eq_true, ite_false]
        exact ih h
      . rw [hcj] at h; simp only [ite_true] at h; cases h
    | take j =>
      simp only [execOps] at h |-
      exact ih h

/-- `execOps` blocking point is independent of the terminal marker `t`. -/
theorem execOps_term_blocked {k : Nat} {C C' : Store k} {ops rest : List (LockOp k)}
    {i : Fin k} {t1 t2 : Terminal}
    (h : execOps C ops t1 = ExecRes.blocked i rest t1 C') :
    execOps C ops t2 = ExecRes.blocked i rest t2 C' := by
  induction ops generalizing C with
  | nil => simp [execOps] at h
  | cons op ops' ih =>
    cases op with
    | put j =>
      simp only [execOps] at h |-
      cases hcj : C j
      . rw [hcj] at h; simp only [Bool.false_eq_true, ite_false] at h
        simp only [Bool.false_eq_true, ite_false]
        exact ih h
      . rw [hcj] at h; simp only [ite_true, ExecRes.blocked.injEq] at h
        simp only [ite_true, ExecRes.blocked.injEq]
        exact And.intro h.1 (And.intro h.2.1 (And.intro trivial h.2.2.2))
    | take j =>
      simp only [execOps] at h |-
      exact ih h

/-- Blocking type of a lock operation sequence (`Definition 4.3`): either `single i` (`P_i`)
    or `double i` (`P_i P_i`). -/
inductive BlockingSubType (k : Nat) : Type where
  | single (i : Fin k) : BlockingSubType k
  | double (i : Fin k) : BlockingSubType k
  deriving DecidableEq, Repr

/-- The lock index associated with a `BlockingSubType`. -/
def BlockingSubType.lock {k : Nat} : BlockingSubType k -> Fin k
  | .single i => i
  | .double i => i

/-- Blocking type pair `(W1, W2)` of a compositional translation (`Definition 4.3`). -/
structure TransBlockingType (k : Nat) : Type where
  -- Blocking type of `tau(!)`.
  bang : BlockingSubType k
  -- Blocking type of `tau(?)`.
  ques : BlockingSubType k
  deriving DecidableEq, Repr

/-- A sequence `ops` has blocking prefix of type `bt` starting from store `C`
    (`Definition 4.3`). -/
def HasBlockingPrefix {k : Nat} (C : Store k) (ops : List (LockOp k)) :
    BlockingSubType k -> Prop
  | .single i =>
    Exists fun r1 => Exists fun r2 =>
      ops = r1 ++ [.put i] ++ r2 /\ NoOpOn i r1 /\
      Exists fun C' => execOps C r1 .zero = ExecRes.done .zero C' /\ C' i = true
  | .double i =>
    Exists fun r1 => Exists fun r2 => Exists fun r3 =>
      ops = r1 ++ [.put i] ++ r2 ++ [.put i] ++ r3 /\ NoOpOn i r2 /\
      Exists fun C' => execOps C (r1 ++ [.put i] ++ r2) .zero = ExecRes.done .zero C'

/-- A sequence with `HasBlockingPrefix C ops bt` deterministically blocks at `bt.lock`. -/
theorem hasBlockingPrefix_execOps {k : Nat} (C : Store k) (ops : List (LockOp k))
    (bt : BlockingSubType k) (t : Terminal) (h : HasBlockingPrefix C ops bt) :
    Exists fun rest => Exists fun C' =>
      execOps C ops t = ExecRes.blocked bt.lock rest t C' /\ C' bt.lock = true := by
  cases bt with
  | single i =>
    match h with
    | Exists.intro r1 (Exists.intro r2 (And.intro hops (And.intro _
        (Exists.intro C' (And.intro hr1 hfull))))) =>
      have hr1' := execOps_term_done (t2 := t) hr1
      have hblk : execOps C ops t = ExecRes.blocked i r2 t C' := by
        rw [hops]
        have hassoc : r1 ++ [.put i] ++ r2 = r1 ++ (.put i :: r2) := by simp [List.append_assoc]
        rw [hassoc, execOps_append C C' r1 (.put i :: r2) t hr1']
        simp [execOps, hfull]
      exact Exists.intro r2 (Exists.intro C' (And.intro hblk hfull))
  | double i =>
    match h with
    | Exists.intro r1 (Exists.intro r2 (Exists.intro r3
        (And.intro hops (And.intro hno (Exists.intro C' hr))))) =>
      have hr' := execOps_term_done (t2 := t) hr
      have hfull : C' i = true := execOps_done_put_noOpOn_full hno hr
      have hblk : execOps C ops t = ExecRes.blocked i r3 t C' := by
        have happ : ops = (r1 ++ [.put i] ++ r2) ++ (.put i :: r3) := by
          rw [hops]; simp [List.append_assoc]
        have hex := execOps_append C C' (r1 ++ [.put i] ++ r2) (.put i :: r3) t hr'
        rw [happ, hex]
        simp [execOps, hfull]
      exact Exists.intro r3 (Exists.intro C' (And.intro hblk hfull))

/-- Any blocked `execOps` run induces a `single i` or `double i` blocking prefix. -/
theorem execOps_blocked_decomp {k : Nat} (ops : List (LockOp k)) (C : Store k)
    (i : Fin k) (rest : List (LockOp k)) (t : Terminal) (C' : Store k)
    (h : execOps C ops t = ExecRes.blocked i rest t C') :
    HasBlockingPrefix C ops (.single i) \/ HasBlockingPrefix C ops (.double i) := by
  have hzero : execOps C ops .zero = ExecRes.blocked i rest .zero C' :=
    execOps_term_blocked h
  clear h t
  induction ops generalizing C with
  | nil => simp [execOps] at hzero
  | cons op xs ih =>
    cases op with
    | put j =>
      simp only [execOps] at hzero
      cases hcj : C j
      . rw [hcj] at hzero; simp only [Bool.false_eq_true, ite_false] at hzero
        match ih (Store.set C j true) hzero with
        | Or.inl (Exists.intro r1 (Exists.intro r2 (And.intro hxs (And.intro hno
            (Exists.intro C1 (And.intro hr1 hfull)))))) =>
          by_cases hji : j = i
          . subst hji
            right
            refine Exists.intro [] (Exists.intro r1 (Exists.intro r2
              (And.intro ?_ (And.intro hno (Exists.intro C1 ?_)))))
            . rw [hxs]; simp [List.append_assoc]
            . simp only [List.nil_append, List.cons_append, execOps, hcj, Bool.false_eq_true,
                ite_false]
              exact hr1
          . left
            have hne : Not (LockOp.put j = LockOp.put i) /\ Not (LockOp.put j = LockOp.take i) :=
              And.intro (fun heq => hji (LockOp.put.inj heq)) (fun heq => by cases heq)
            refine Exists.intro (.put j :: r1) (Exists.intro r2
              (And.intro ?_ (And.intro ?_ (Exists.intro C1 (And.intro ?_ hfull)))))
            . rw [hxs]; simp [List.append_assoc]
            . intro o ho
              cases List.mem_cons.mp ho with
              | inl heq => rw [heq]; exact hne
              | inr hm => exact hno o hm
            . simp only [execOps, hcj, Bool.false_eq_true, ite_false]; exact hr1
        | Or.inr (Exists.intro r1 (Exists.intro r2 (Exists.intro r3
            (And.intro hxs (And.intro hno (Exists.intro C1 hr)))))) =>
          right
          refine Exists.intro (.put j :: r1) (Exists.intro r2 (Exists.intro r3
            (And.intro ?_ (And.intro hno (Exists.intro C1 ?_)))))
          . rw [hxs]; simp [List.append_assoc]
          . simp only [List.cons_append, execOps, hcj, Bool.false_eq_true, ite_false]
            exact hr
      . rw [hcj] at hzero; simp only [ite_true, ExecRes.blocked.injEq] at hzero
        match hzero with
        | And.intro hji (And.intro hrest _) =>
          subst hji; subst hrest
          left
          refine Exists.intro [] (Exists.intro xs (And.intro rfl (And.intro ?_ ?_)))
          . intro o ho; simp at ho
          . exact Exists.intro C (And.intro rfl hcj)
    | take j =>
      simp only [execOps] at hzero
      match ih (Store.set C j false) hzero with
      | Or.inl (Exists.intro r1 (Exists.intro r2 (And.intro hxs (And.intro hno
          (Exists.intro C1 (And.intro hr1 hfull)))))) =>
        left
        have hji : Not (j = i) := by
          intro heq; subst heq
          have hp := execOps_noOpOn_preserves hno hr1
          rw [Store.set_self] at hp
          rw [hp] at hfull; cases hfull
        have hne : Not (LockOp.take j = LockOp.put i) /\ Not (LockOp.take j = LockOp.take i) :=
          And.intro (fun heq => by cases heq) (fun heq => hji (LockOp.take.inj heq))
        refine Exists.intro (.take j :: r1) (Exists.intro r2
          (And.intro ?_ (And.intro ?_ (Exists.intro C1 (And.intro ?_ hfull)))))
        . rw [hxs]; simp [List.append_assoc]
        . intro o ho
          cases List.mem_cons.mp ho with
          | inl heq => rw [heq]; exact hne
          | inr hm => exact hno o hm
        . simp only [execOps]; exact hr1
      | Or.inr (Exists.intro r1 (Exists.intro r2 (Exists.intro r3
          (And.intro hxs (And.intro hno (Exists.intro C1 hr)))))) =>
        right
        refine Exists.intro (.take j :: r1) (Exists.intro r2 (Exists.intro r3
          (And.intro ?_ (And.intro hno (Exists.intro C1 ?_)))))
        . rw [hxs]; simp [List.append_assoc]
        . simp only [List.cons_append, execOps]; exact hr

private theorem fin1_eq_zero (i : Fin 1) : i = 0 :=
  match i with | Fin.mk 0 _ => rfl

private theorem store1_eq_true {C : Store 1} (h : C 0 = true) :
    C = (fun _ : Fin 1 => true) := by
  funext i; rw [fin1_eq_zero i, h]

private theorem k1_noOpOn_eq_nil {ops : List (LockOp 1)} (h : NoOpOn 0 ops) :
    ops = [] := by
  cases ops with
  | nil => rfl
  | cons op _ =>
    cases op with
    | put j => exact False.elim ((h (.put j) (by simp)).1 (congrArg LockOp.put (fin1_eq_zero j)))
    | take j => exact False.elim ((h (.take j) (by simp)).2 (congrArg LockOp.take (fin1_eq_zero j)))

/-- Lemma 3.1: In `k = 1`, for any correct translation `tau`, both `tau(!)` and `tau(?)`
    either start with `put 0` or contain `put 0, put 0`. -/
theorem lem_3_1_one_lock_structure (IS : Store 1) (tau : LockTranslation 1)
    (hcorr : CorrectTranslation 1 IS tau) :
    ((Exists fun rest => tau.bang = .put 0 :: rest) \/
      (Exists fun r1 => Exists fun r3 => tau.bang = r1 ++ [.put 0, .put 0] ++ r3)) /\
    ((Exists fun rest => tau.ques = .put 0 :: rest) \/
      (Exists fun r1 => Exists fun r3 => tau.ques = r1 ++ [.put 0, .put 0] ++ r3)) := by
  have helper : forall ops : List (LockOp 1),
      (Exists fun i => Exists fun rest => Exists fun C' =>
        execOps IS ops .succ = ExecRes.blocked i rest .succ C') ->
      (Exists fun rest => ops = .put 0 :: rest) \/
      (Exists fun r1 => Exists fun r3 => ops = r1 ++ [.put 0, .put 0] ++ r3) := by
    intro ops hblk
    match hblk with
    | Exists.intro i (Exists.intro rest (Exists.intro C' hb)) =>
      have hi : i = 0 := fin1_eq_zero i
      subst hi
      match execOps_blocked_decomp ops IS 0 rest .succ C' hb with
      | Or.inl (Exists.intro r1 (Exists.intro r2 (And.intro hops (And.intro hno _)))) =>
        rw [k1_noOpOn_eq_nil hno] at hops
        exact Or.inl (Exists.intro r2 hops)
      | Or.inr (Exists.intro r1 (Exists.intro r2 (Exists.intro r3
          (And.intro hops (And.intro hno _))))) =>
        rw [k1_noOpOn_eq_nil hno] at hops
        exact Or.inr (Exists.intro r1 (Exists.intro r3 (by simpa [List.append_assoc] using hops)))
  have hb := execOps_blocks_of_correct IS tau hcorr
  exact And.intro (helper tau.bang hb.1) (helper tau.ques hb.2)

private theorem k1_blocks_from_true (ops : List (LockOp 1))
    (hstruct : (Exists fun rest => ops = .put 0 :: rest) \/
      (Exists fun r1 => Exists fun r3 => ops = r1 ++ [.put 0, .put 0] ++ r3)) :
    Exists fun rest =>
      execOps (fun _ : Fin 1 => true) ops .succ =
        ExecRes.blocked 0 rest .succ (fun _ : Fin 1 => true) := by
  match hstruct with
  | Or.inl (Exists.intro rest hhead) => rw [hhead]; exact Exists.intro rest rfl
  | Or.inr (Exists.intro r1 (Exists.intro r3 hsub)) =>
    have hrun : forall r1 : List (LockOp 1), forall C : Store 1,
        Exists fun rest => execOps C (r1 ++ [.put 0, .put 0] ++ r3) .succ =
          ExecRes.blocked 0 rest .succ (fun _ : Fin 1 => true) := by
      intro r1
      induction r1 with
      | nil =>
        intro C
        cases hC0 : C 0
        . refine Exists.intro r3 ?_
          have hst : Store.set C 0 true = (fun _ : Fin 1 => true) :=
            store1_eq_true (Store.set_self C 0 true)
          simp [execOps, hC0, hst]
        . refine Exists.intro (.put 0 :: r3) ?_
          simp only [List.nil_append, List.cons_append, execOps, hC0, ite_true,
            ExecRes.blocked.injEq, true_and]
          exact store1_eq_true hC0
      | cons op xs ih =>
        intro C
        cases op with
        | put j =>
          have hj : j = 0 := fin1_eq_zero j; subst hj
          cases hC0 : C 0
          . simp only [List.cons_append, execOps, hC0, Bool.false_eq_true, ite_false]
            exact ih (Store.set C 0 true)
          . refine Exists.intro (xs ++ [.put 0, .put 0] ++ r3) ?_
            simp only [List.cons_append, execOps, hC0, ite_true, ExecRes.blocked.injEq, true_and]
            exact store1_eq_true hC0
        | take j =>
          have hj : j = 0 := fin1_eq_zero j; subst hj
          simp only [List.cons_append, execOps]
          exact ih (Store.set C 0 false)
    rw [hsub]; exact hrun r1 (fun _ => true)


/-- Multi-step `SYNCSIMPLE` reductions preserve success `IsSuccSync`. -/
theorem syncRedStar_preserves_succ {P Q : SyncProc} (hred : RedStar SyncStep P Q)
    (hs : IsSuccSync P) : IsSuccSync Q := by
  induction hred with
  | refl => exact hs
  | tail _ hstep ih => exact syncStep_preserves_succ _ _ hstep ih

private theorem syncMustConv_of_succ_head (t : SyncProc) : SyncMustConv (.succ :: t) := by
  apply (syncMustConv_iff_all_nf_succ (.succ :: t)).mpr
  intro Q hnf
  exact syncRedStar_preserves_succ hnf.1 (by simp [IsSuccSync])

private theorem syncStep_pair_first (u1 u2 : SyncSubproc) {Q : SyncProc}
    (hs : SyncStep [.send u1, .recv u2] Q) : Q = [u1, u2] := by
  have hcases : forall A B : SyncProc, SyncStep A B ->
      A = [.send u1, .recv u2] -> B = [u1, u2] := by
    intro A B hab hA
    cases hab with
    | comm pre mid post a b =>
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hA
        have ha : a = u1 := SyncSubproc.send.inj hA.1
        cases mid with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hA
          have hb : b = u2 := SyncSubproc.recv.inj hA.2.1
          have hp : post = [] := hA.2.2
          subst ha; subst hb; subst hp; rfl
        | cons m ms =>
          have hm := congrArg List.length hA.2
          simp at hm
      | cons p ps =>
        have hm := congrArg List.length hA
        simp at hm; omega
    | commSym pre mid post a b =>
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hA
        cases hA.1
      | cons p ps =>
        have hm := congrArg List.length hA
        simp at hm; omega
  exact hcases [.send u1, .recv u2] Q hs rfl

/-- Any pair `u1 | u2` that must-converges forces `!u1 | ?u2` to must-converge. -/
theorem syncMustConv_pair {u1 u2 : SyncSubproc} (h : SyncMustConv [u1, u2]) :
    SyncMustConv [.send u1, .recv u2] := by
  apply (syncMustConv_iff_all_nf_succ [.send u1, .recv u2]).mpr
  intro Q hnf
  cases RedStar.cases_head hnf.1 with
  | inl hEq =>
    rw [<- hEq] at hnf
    exact False.elim (hnf.2 [u1, u2] (SyncStep.comm [] [] [] u1 u2))
  | inr hstep =>
    match hstep with
    | Exists.intro P1 (And.intro hs hred) =>
      rw [syncStep_pair_first u1 u2 hs] at hred
      exact (syncMustConv_iff_all_nf_succ [u1, u2]).mp h Q (And.intro hred hnf.2)

/-- For any `u` (`!0 | ?X`, `!X | ?0`, `!X | ?X`), the pair must-converges. -/
theorem syncMustConv_succ_left (u : SyncSubproc) :
    SyncMustConv [.send .succ, .recv u] :=
  syncMustConv_pair (syncMustConv_of_succ_head [u])

/-- Receiving `.succ` with any continuation on `.send` must-converges. -/
theorem syncMustConv_succ_right (u : SyncSubproc) :
    SyncMustConv [.send u, .recv .succ] := by
  apply syncMustConv_pair
  apply (syncMustConv_iff_all_nf_succ [u, .succ]).mpr
  intro Q hnf
  exact syncRedStar_preserves_succ hnf.1 (by simp [IsSuccSync])

/-- Theorem 3.2: No compositional translation from `SYNCSIMPLE` to `LOCKSIMPLE` with `k = 1`
    lock is correct for any initial store `IS : Store 1`. -/
theorem thm_3_2_one_lock_impossible (IS : Store 1) (tau : LockTranslation 1) :
    Not (CorrectTranslation 1 IS tau) := by
  intro hcorr
  have hstruct := lem_3_1_one_lock_structure IS tau hcorr
  have hb := (execOps_blocks_of_correct IS tau hcorr).1
  match hb with
  | Exists.intro i (Exists.intro restB (Exists.intro C1 hblkB)) =>
    have hi : i = 0 := fin1_eq_zero i; subst hi
    match redStar_of_execOps_blocked [] [tau.transSub (.recv .succ)] IS C1 tau.bang restB 0
        .succ hblkB with
    | And.intro hC1full hredB =>
      have hC1eq : C1 = (fun _ : Fin 1 => true) := store1_eq_true hC1full
      rw [hC1eq] at hredB
      match k1_blocks_from_true tau.ques hstruct.2 with
      | Exists.intro restQ hblkQ =>
        have hredQ := (redStar_of_execOps_blocked [LockSubproc.mk (.put 0 :: restB) .succ] []
          (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) tau.ques restQ 0 .succ hblkQ).2
        have hPmust : LockMustConv 1 (tau.transProc [.send .succ, .recv .succ], IS) :=
          (hcorr [.send .succ, .recv .succ]).2.mp (syncMustConv_succ_left .succ)
        have hred : RedStar (LockStep 1) (tau.transProc [.send .succ, .recv .succ], IS)
            ([LockSubproc.mk (.put 0 :: restB) .succ, LockSubproc.mk (.put 0 :: restQ) .succ],
              fun _ => true) := by
          have h0 : [tau.transSub (.send .succ), tau.transSub (.recv .succ)] =
              tau.transProc [.send .succ, .recv .succ] := rfl
          rw [<- h0]
          exact RedStar.trans (by simpa [LockTranslation.transSub] using hredB)
            (by simpa [LockTranslation.transSub] using hredQ)
        have hnf : IsNormalForm (LockStep 1)
            ([LockSubproc.mk (.put 0 :: restB) .succ, LockSubproc.mk (.put 0 :: restQ) .succ],
              fun _ => true) := by
          apply isNormalForm_of_all_blocked
          intro sub hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          cases hmem with
          | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro restB (And.intro rfl rfl)))
          | inr h2 => rw [h2]; exact Or.inr (Exists.intro 0 (Exists.intro restQ (And.intro rfl rfl)))
        have hnot : Not (IsSuccLockCfg
            ([LockSubproc.mk (.put 0 :: restB) .succ, LockSubproc.mk (.put 0 :: restQ) .succ],
              (fun _ : Fin 1 => true))) := by
          simp [IsSuccLockCfg, IsSuccLock]
        exact lockDeadlock_not_mustConv hred hnf hnot hPmust

/-! ## Section 2: General `k >= 2` Constraints and Blocking Types (Section 4) -/

private theorem lockStep_preserves_length {k : Nat} {c1 c2 : LockConfig k}
    (h : LockStep k c1 c2) : c2.1.length = c1.1.length := by
  cases h <;> simp

/-- `LockStep k` reductions preserve subprocess count. -/
theorem lockRedStar_preserves_length {k : Nat} {c1 c2 : LockConfig k}
    (h : RedStar (LockStep k) c1 c2) : c2.1.length = c1.1.length := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [lockStep_preserves_length hs, ih]

/-- Characterization of `IsNormalForm (LockStep k)` by per-subprocess head blocking. -/
theorem isNormalForm_iff_all_blocked {k : Nat} (L : LockProc k) (C : Store k) :
    IsNormalForm (LockStep k) (L, C) <->
    (forall sub : LockSubproc k, Membership.mem L sub ->
      sub.ops = [] \/ Exists fun i => Exists fun rest => sub.ops = .put i :: rest /\ C i = true) := by
  constructor
  . intro hnf sub hmem
    cases hsub : sub with
    | mk ops term =>
      cases ops with
      | nil => exact Or.inl rfl
      | cons op rest =>
        right
        match List.mem_iff_append.mp hmem with
        | Exists.intro pre (Exists.intro post hL) =>
          cases op with
          | put i =>
            cases hci : C i
            . have hL' : L = pre ++ [LockSubproc.mk (.put i :: rest) term] ++ post := by
                rw [hL, hsub]; simp
              have hs := LockStep.putStep pre post i rest term C hci
              rw [<- hL'] at hs
              exact False.elim (hnf _ hs)
            . exact Exists.intro i (Exists.intro rest (And.intro rfl hci))
          | take i =>
            have hL' : L = pre ++ [LockSubproc.mk (.take i :: rest) term] ++ post := by
              rw [hL, hsub]; simp
            have hs := LockStep.takeStep pre post i rest term C
            rw [<- hL'] at hs
            exact False.elim (hnf _ hs)
  . exact isNormalForm_of_all_blocked L C

private theorem lockStep_preserves_terms {k : Nat} {c1 c2 : LockConfig k}
    (h : LockStep k c1 c2) :
    c2.1.map LockSubproc.term = c1.1.map LockSubproc.term := by
  cases h <;> simp

/-- `LockStep k` reductions preserve subprocess terminal markers. -/
theorem lockRedStar_preserves_terms {k : Nat} {c1 c2 : LockConfig k}
    (h : RedStar (LockStep k) c1 c2) :
    c2.1.map LockSubproc.term = c1.1.map LockSubproc.term := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [lockStep_preserves_terms hs, ih]

private theorem zipWith_attachTail_mem {k : Nat} (L dorms : LockProc k)
    (hdnil : forall d : LockSubproc k, Membership.mem dorms d -> d.ops = [])
    {a : LockSubproc k} (hmem : Membership.mem (List.zipWith attachTail L dorms) a) :
    Exists fun b : LockSubproc k => Membership.mem L b /\ a.ops = b.ops := by
  induction L generalizing dorms with
  | nil => simp at hmem
  | cons x xs ih =>
    cases dorms with
    | nil => simp at hmem
    | cons d ds =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hmem
      cases hmem with
      | inl ha =>
        refine Exists.intro x (And.intro (by simp) ?_)
        rw [ha]; simp [attachTail, hdnil d (by simp)]
      | inr htail =>
        have hdnil' : forall d' : LockSubproc k, Membership.mem ds d' -> d'.ops = [] :=
          fun d' hd => hdnil d' (List.mem_cons_of_mem d hd)
        match ih ds hdnil' htail with
        | Exists.intro b (And.intro hb hops) =>
          exact Exists.intro b (And.intro (List.mem_cons_of_mem x hb) hops)

/-- Attaching empty dormant suffixes preserves `LockStep k` normal forms. -/
theorem attachTail_isNormalForm {k : Nat} {L dorms : LockProc k} {C : Store k}
    (hnf : IsNormalForm (LockStep k) (L, C))
    (hdnil : forall d : LockSubproc k, Membership.mem dorms d -> d.ops = []) :
    IsNormalForm (LockStep k) (List.zipWith attachTail L dorms, C) := by
  apply isNormalForm_of_all_blocked
  intro a ha
  match zipWith_attachTail_mem L dorms hdnil ha with
  | Exists.intro b (And.intro hb hops) =>
    rw [hops]
    exact (isNormalForm_iff_all_blocked L C).mp hnf b hb

private theorem lockRedStar_two_nf {k : Nat} (a b : LockSubproc k) (C : Store k) :
    Exists fun s1 : LockSubproc k => Exists fun s2 : LockSubproc k => Exists fun Cnf : Store k =>
      RedStar (LockStep k) ([a, b], C) ([s1, s2], Cnf) /\
      IsNormalForm (LockStep k) ([s1, s2], Cnf) /\
      s1.term = a.term /\ s2.term = b.term := by
  match noetherian_exists_normalForm (lockStep_noetherian k) ([a, b], C) with
  | Exists.intro (Lnf, Cnf) (And.intro hred hnf) =>
    have hlen : Lnf.length = 2 := by
      have hl := lockRedStar_preserves_length hred; simp at hl; exact hl
    cases hLnf : Lnf with
    | nil => rw [hLnf] at hlen; cases hlen
    | cons s1 r1 =>
      cases r1 with
      | nil => rw [hLnf] at hlen; cases hlen
      | cons s2 r2 =>
        cases r2 with
        | cons _ _ => rw [hLnf] at hlen; simp at hlen
        | nil =>
          subst hLnf
          have ht := lockRedStar_preserves_terms hred
          simp at ht
          exact Exists.intro s1 (Exists.intro s2 (Exists.intro Cnf
            (And.intro hred (And.intro hnf ht))))

/-- Lemma 4.1: For any correct translation `tau` into `LOCKSIMPLE_{k, IS}`, `tau(! | ?)`
    can completely execute all operations of both `tau(!)` and `tau(?)`. -/
theorem lem_4_1_full_execution {k : Nat} (IS : Store k) (tau : LockTranslation k)
    (hcorr : CorrectTranslation k IS tau) :
    Exists fun C' : Store k =>
      RedStar (LockStep k) (tau.transProc [.send .zero, .recv .zero], IS)
        ([LockSubproc.mk [] .zero, LockSubproc.mk [] .zero], C') := by
  match lockRedStar_two_nf (LockSubproc.mk tau.bang .zero) (LockSubproc.mk tau.ques .zero) IS with
  | Exists.intro s1 (Exists.intro s2 (Exists.intro Cnf (And.intro hred (And.intro hnf hterms)))) =>
    have htr0 : tau.transProc [.send .zero, .recv .zero] =
        [LockSubproc.mk tau.bang .zero, LockSubproc.mk tau.ques .zero] := by
      simp [LockTranslation.transProc, LockTranslation.transSub]
    have h10 : s1.ops = [] := by
      let d1 : LockProc k := [LockSubproc.mk [] .succ, LockSubproc.mk [] .zero]
      have hred1 := lockRedStar_zipWith_attachTail (dormants := d1) (by simp [d1]) hred
      have hnf1 : IsNormalForm (LockStep k) (List.zipWith attachTail [s1, s2] d1, Cnf) :=
        attachTail_isNormalForm hnf (fun d hd => by
          simp [d1] at hd; cases hd with | inl h => rw [h] | inr h => rw [h])
      have hst1 : List.zipWith attachTail [LockSubproc.mk tau.bang .zero,
          LockSubproc.mk tau.ques .zero] d1 = tau.transProc [.send .succ, .recv .zero] := by
        simp [d1, LockTranslation.transProc, LockTranslation.transSub, attachTail]
      rw [hst1] at hred1
      have hmust1 := (hcorr [.send .succ, .recv .zero]).2.mp (syncMustConv_succ_left .zero)
      have hsucc1 := (lockMustConv_iff_all_nf_succ _).mp hmust1 _ (And.intro hred1 hnf1)
      simp [IsSuccLockCfg, IsSuccLock, d1, attachTail] at hsucc1
      exact hsucc1
    have h20 : s2.ops = [] := by
      let d2 : LockProc k := [LockSubproc.mk [] .zero, LockSubproc.mk [] .succ]
      have hred2 := lockRedStar_zipWith_attachTail (dormants := d2) (by simp [d2]) hred
      have hnf2 : IsNormalForm (LockStep k) (List.zipWith attachTail [s1, s2] d2, Cnf) :=
        attachTail_isNormalForm hnf (fun d hd => by
          simp [d2] at hd; cases hd with | inl h => rw [h] | inr h => rw [h])
      have hst2 : List.zipWith attachTail [LockSubproc.mk tau.bang .zero,
          LockSubproc.mk tau.ques .zero] d2 = tau.transProc [.send .zero, .recv .succ] := by
        simp [d2, LockTranslation.transProc, LockTranslation.transSub, attachTail]
      rw [hst2] at hred2
      have hmust2 := (hcorr [.send .zero, .recv .succ]).2.mp (syncMustConv_succ_right .zero)
      have hsucc2 := (lockMustConv_iff_all_nf_succ _).mp hmust2 _ (And.intro hred2 hnf2)
      simp [IsSuccLockCfg, IsSuccLock, d2, attachTail] at hsucc2
      exact hsucc2
    have hs1 : s1 = LockSubproc.mk [] .zero := by cases s1; simp at h10 hterms; rw [h10, hterms.1]
    have hs2 : s2 = LockSubproc.mk [] .zero := by cases s2; simp at h20 hterms; rw [h20, hterms.2]
    rw [htr0]; rw [hs1, hs2] at hred; exact Exists.intro Cnf hred

private theorem lockRedStar_nil_head_eq {k : Nat} {t : Terminal}
    {xs rest' : LockProc k} {C C' : Store k} {b1 : LockSubproc k}
    (hred : RedStar (LockStep k) (LockSubproc.mk [] t :: xs, C) (b1 :: rest', C')) :
    b1 = LockSubproc.mk [] t := by
  suffices hgen : forall c1 c2 : LockConfig k, RedStar (LockStep k) c1 c2 ->
      forall ys b rest, c1.1 = LockSubproc.mk [] t :: ys -> c2.1 = b :: rest ->
        b = LockSubproc.mk [] t from
    hgen _ _ hred xs b1 rest' rfl rfl
  intro c1 c2 hr
  induction hr with
  | refl =>
    intro ys b rest h1 h2
    rw [h1] at h2; simp at h2; exact h2.1.symm
  | @tail c_y c_z hxy hyz ih =>
    intro ys b rest h1 h2
    cases hyz with
    | putStep pre post i r tm D hempty =>
      cases pre with
      | nil =>
        have ih' : LockSubproc.mk (.put i :: r) tm = LockSubproc.mk [] t :=
          ih ys (LockSubproc.mk (.put i :: r) tm) post h1 rfl
        cases ih'
      | cons p ps =>
        have hp : p = LockSubproc.mk [] t :=
          ih ys p (ps ++ [LockSubproc.mk (.put i :: r) tm] ++ post) h1 rfl
        simp at h2
        rw [<- h2.1, hp]
    | takeStep pre post i r tm D =>
      cases pre with
      | nil =>
        have ih' : LockSubproc.mk (.take i :: r) tm = LockSubproc.mk [] t :=
          ih ys (LockSubproc.mk (.take i :: r) tm) post h1 rfl
        cases ih'
      | cons p ps =>
        have hp : p = LockSubproc.mk [] t :=
          ih ys p (ps ++ [LockSubproc.mk (.take i :: r) tm] ++ post) h1 rfl
        simp at h2
        rw [<- h2.1, hp]

/-- Proposition 4.2: For `k >= 2` and any correct translation `tau`, for every lock `i`,
    `#(P_i, tau(!)) + #(P_i, tau(?)) <= #(T_i, tau(!)) + #(T_i, tau(?))`. -/
theorem prop_4_2_put_take_ineq {k : Nat} (IS : Store k) (tau : LockTranslation k)
    (hcorr : CorrectTranslation k IS tau) (i : Fin k) :
    countPutOp i tau.bang + countPutOp i tau.ques <=
    countTakeOp i tau.bang + countTakeOp i tau.ques := by
  by_cases hle : countPutOp i tau.bang + countPutOp i tau.ques <=
      countTakeOp i tau.bang + countTakeOp i tau.ques
  . exact hle
  . have hgt : countTakeOp i tau.bang + countTakeOp i tau.ques + 1 <=
        countPutOp i tau.bang + countPutOp i tau.ques := by omega
    match lem_4_1_full_execution IS tau hcorr with
  | Exists.intro C1 hR1 =>
    have hbal1 := lockRedStar_put_take_balance i hR1
    simp [LockTranslation.transProc, LockTranslation.transSub, countPutProc, countTakeProc,
      countPutOp, countTakeOp] at hbal1
    let dormsX0 : LockProc k := [LockSubproc.mk tau.bang .succ, LockSubproc.mk tau.ques .zero]
    have hR1_X0 : RedStar (LockStep k) (tau.transProc [.send (.send .succ), .recv (.recv .zero)], IS)
        (dormsX0, C1) := by
      have hm := lockRedStar_zipWith_attachTail (dormants := dormsX0)
        (by simp [LockTranslation.transProc, dormsX0]) hR1
      simpa [dormsX0, LockTranslation.transProc, LockTranslation.transSub, attachTail] using hm
    match lockRedStar_two_nf (LockSubproc.mk tau.bang .succ) (LockSubproc.mk tau.ques .zero) C1 with
    | Exists.intro a1 (Exists.intro a2 (Exists.intro C2 (And.intro hR2 (And.intro hnf2 hterms2)))) =>
      have hmustX0 : LockMustConv k (tau.transProc [.send (.send .succ), .recv (.recv .zero)], IS) :=
        (hcorr [.send (.send .succ), .recv (.recv .zero)]).2.mp
          (syncMustConv_pair (syncMustConv_succ_left .zero))
      have hsucc2 := (lockMustConv_iff_all_nf_succ _).mp hmustX0 ([a1, a2], C2)
        (And.intro (RedStar.trans hR1_X0 hR2) hnf2)
      simp [IsSuccLockCfg, IsSuccLock] at hsucc2
      have ha1 : a1 = LockSubproc.mk [] .succ := by
        cases hsucc2 with
        | inl h => cases a1; simp at h hterms2; rw [h.1, hterms2.1]
        | inr h => have ht := hterms2.2; rw [<- h] at ht; cases ht
      subst ha1
      let dorms0X : LockProc k := [LockSubproc.mk tau.bang .zero, LockSubproc.mk tau.ques .succ]
      have hR1_0X : RedStar (LockStep k) (tau.transProc [.send (.send .zero), .recv (.recv .succ)], IS)
          (dorms0X, C1) := by
        have hm := lockRedStar_zipWith_attachTail (dormants := dorms0X)
          (by simp [LockTranslation.transProc, dorms0X]) hR1
        simpa [dorms0X, LockTranslation.transProc, LockTranslation.transSub, attachTail] using hm
      let sw0X : LockProc k := [LockSubproc.mk [] .zero, LockSubproc.mk [] .succ]
      have hR2_0X : RedStar (LockStep k) (dorms0X, C1)
          ([LockSubproc.mk [] .zero, LockSubproc.mk a2.ops .succ], C2) := by
        have hm := lockRedStar_zipWith_attachTail (dormants := sw0X) (by simp [sw0X]) hR2
        simpa [dormsX0, sw0X, dorms0X, attachTail] using hm
      match lockRedStar_two_nf (LockSubproc.mk [] .zero) (LockSubproc.mk a2.ops .succ) C2 with
      | Exists.intro b1 (Exists.intro b2 (Exists.intro C3
          (And.intro hR3 (And.intro hnf3 hterms3)))) =>
        have hmust0X : LockMustConv k
            (tau.transProc [.send (.send .zero), .recv (.recv .succ)], IS) :=
          (hcorr [.send (.send .zero), .recv (.recv .succ)]).2.mp
            (syncMustConv_pair (syncMustConv_succ_right .zero))
        have hsucc3 := (lockMustConv_iff_all_nf_succ _).mp hmust0X ([b1, b2], C3)
          (And.intro (RedStar.trans hR1_0X (RedStar.trans hR2_0X hR3)) hnf3)
        simp [IsSuccLockCfg, IsSuccLock] at hsucc3
        have hb1 : b1.ops = [] := by rw [lockRedStar_nil_head_eq (t := .zero) hR3]
        have hb2 : b2.ops = [] := by
          cases hsucc3 with
          | inl h => have ht := hterms3.1; rw [<- h] at ht; cases ht
          | inr h => rw [<- h]
        have hbal23 := lockRedStar_put_take_balance i (RedStar.trans hR2_0X hR3)
        simp [dorms0X, countPutProc, countTakeProc, countPutOp, countTakeOp, hb1, hb2] at hbal23
        cases hIS : IS i <;> cases hC1 : C1 i <;> cases hC3 : C3 i <;>
          simp [boolNat, hIS, hC1, hC3] at hbal1 hbal23 <;> omega

/-- Lemma 4.4: For `k >= 2` and any correct translation `tau`, both `tau(!)` and `tau(?)`
    have a blocking prefix (`Definition 4.3`). -/
theorem lem_4_4_has_blocking_type {k : Nat} (IS : Store k) (tau : LockTranslation k)
    (hcorr : CorrectTranslation k IS tau) :
    Exists fun bt : TransBlockingType k =>
      HasBlockingPrefix IS tau.bang bt.bang /\ HasBlockingPrefix IS tau.ques bt.ques := by
  have hb := execOps_blocks_of_correct IS tau hcorr
  match hb.1, hb.2 with
  | Exists.intro ib (Exists.intro rb (Exists.intro Cb hbb)),
    Exists.intro iq (Exists.intro rq (Exists.intro Cq hbq)) =>
    rcases execOps_blocked_decomp tau.bang IS ib rb .succ Cb hbb with hsb | hdb
    . rcases execOps_blocked_decomp tau.ques IS iq rq .succ Cq hbq with hsq | hdq
      . exact Exists.intro (TransBlockingType.mk (.single ib) (.single iq)) (And.intro hsb hsq)
      . exact Exists.intro (TransBlockingType.mk (.single ib) (.double iq)) (And.intro hsb hdq)
    . rcases execOps_blocked_decomp tau.ques IS iq rq .succ Cq hbq with hsq | hdq
      . exact Exists.intro (TransBlockingType.mk (.double ib) (.single iq)) (And.intro hdb hsq)
      . exact Exists.intro (TransBlockingType.mk (.double ib) (.double iq)) (And.intro hdb hdq)

/-- Lemma 4.5 (single-blocking initial store): If `ops` has blocking type `P_i` (`single i`)
    starting from `IS`, then necessarily `IS i = true`.
    Note: The extended paper's Lemma 4.5 also asserts that `double i` with `IS i = false`
    forces the first `i`-operation to be `take i`; `lem_4_5_double_put_first_witness` records
    the formal counterexample `[.put 0, .put 0]` at `(false, false)`, while downstream
    impossibility theorems require only `lem_4_5_single_init`. -/
theorem lem_4_5_single_init {k : Nat} (IS : Store k) (ops : List (LockOp k)) (i : Fin k)
    (h : HasBlockingPrefix IS ops (.single i)) : IS i = true := by
  match h with
  | Exists.intro r1 (Exists.intro r2 (And.intro _ (And.intro hno
      (Exists.intro C' (And.intro hr1 hfull))))) =>
    rw [<- execOps_noOpOn_preserves hno hr1]
    exact hfull

/-- Concrete witness that a `double 0` blocking prefix at `IS 0 = false` can start with
    `put 0` rather than `take 0` (`[.put 0, .put 0]` at the empty store). -/
theorem lem_4_5_double_put_first_witness :
    HasBlockingPrefix (fun _ : Fin 2 => false) [.put 0, .put 0] (.double 0) /\
    (fun _ : Fin 2 => false) 0 = false := by
  refine And.intro ?_ rfl
  refine Exists.intro [] (Exists.intro [] (Exists.intro [] (And.intro rfl (And.intro ?_ ?_))))
  . intro o ho; simp at ho
  . exact Exists.intro (Store.set (fun _ : Fin 2 => false) 0 true) rfl



/-! ## Section 3: Two-Lock Subprocess Combinators and Lemma 5.3 (Sections 5.1-5.3) -/

/-- Build a 2-lock store from two booleans `(b0, b1)`. -/
def store2 (b0 b1 : Bool) : Store 2 := fun i => match i.1 with | 0 => b0 | _ => b1

/-- Every `i : Fin 2` is `0` or `1`. -/
theorem fin2_cases (i : Fin 2) : i = 0 \/ i = 1 :=
  match i with | Fin.mk 0 _ => Or.inl rfl | Fin.mk 1 _ => Or.inr rfl

/-- Eta expansion for `Store 2`. -/
theorem store2_eta (C : Store 2) : C = store2 (C 0) (C 1) := by
  funext i; cases fin2_cases i with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

/-- Updating lock `0` of `store2`. -/
theorem store2_set0 (b0 b1 v : Bool) : Store.set (store2 b0 b1) 0 v = store2 v b1 := by
  funext i; match i with | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl

/-- Updating lock `1` of `store2`. -/
theorem store2_set1 (b0 b1 v : Bool) : Store.set (store2 b0 b1) 1 v = store2 b0 v := by
  funext i; match i with | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl

/-- Split `ops` at the first operation touching lock `i`, if any. -/
theorem splitAtLock {k : Nat} (i : Fin k) (ops : List (LockOp k)) :
    NoOpOn i ops \/ (Exists fun pre => Exists fun op => Exists fun rest =>
      ops = pre ++ [op] ++ rest /\ NoOpOn i pre /\ (op = .put i \/ op = .take i)) := by
  induction ops with
  | nil => exact Or.inl (fun _ h => by simp at h)
  | cons x xs ih =>
    by_cases hx : x = .put i \/ x = .take i
    . exact Or.inr (Exists.intro [] (Exists.intro x (Exists.intro xs
        (And.intro rfl (And.intro (fun _ h => by simp at h) hx)))))
    . have hxne : Not (x = .put i) /\ Not (x = .take i) :=
        And.intro (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
      cases ih with
      | inl hno =>
        exact Or.inl (fun o ho => by
          cases List.mem_cons.mp ho with | inl he => rw [he]; exact hxne | inr hm => exact hno o hm)
      | inr hex =>
        match hex with
        | Exists.intro pre (Exists.intro op (Exists.intro rest (And.intro hxs (And.intro hp hop)))) =>
          refine Or.inr (Exists.intro (x :: pre) (Exists.intro op (Exists.intro rest
            (And.intro (by rw [hxs]; simp [List.append_assoc]) (And.intro ?_ hop)))))
          intro o ho
          cases List.mem_cons.mp ho with | inl he => rw [he]; exact hxne | inr hm => exact hp o hm

/-- Splitting `execOps` on `pref ++ suff` into prefix completion or prefix blocking. -/
theorem execOps_prefix_cases {k : Nat} (C : Store k) (pref suff : List (LockOp k))
    (t : Terminal) :
    (Exists fun C' => execOps C pref t = ExecRes.done t C' /\
      execOps C (pref ++ suff) t = execOps C' suff t) \/
    (Exists fun bi => Exists fun br => Exists fun C' =>
      execOps C pref t = ExecRes.blocked bi br t C' /\
      execOps C (pref ++ suff) t = ExecRes.blocked bi (br ++ suff) t C' /\ C' bi = true) := by
  induction pref generalizing C with
  | nil => exact Or.inl (Exists.intro C (And.intro rfl rfl))
  | cons op rest ih =>
    cases op with
    | put j =>
      cases hcj : C j
      . simp only [List.cons_append, execOps, hcj, Bool.false_eq_true, ite_false]
        exact ih (Store.set C j true)
      . exact Or.inr (Exists.intro j (Exists.intro rest (Exists.intro C
          (And.intro (by simp [execOps, hcj])
            (And.intro (by simp [execOps, hcj, List.cons_append]) hcj)))))
    | take j => simp only [List.cons_append, execOps]; exact ih (Store.set C j false)

/-- `execOps` on a `NoOpOn j` sequence depends only on locks other than `j`. -/
theorem execOps_noOpOn_eq_on {k : Nat} {j : Fin k} {ops : List (LockOp k)}
    (hno : NoOpOn j ops) {C D : Store k} (hagree : forall i, Not (i = j) -> C i = D i)
    (t : Terminal) :
    (forall C', execOps C ops t = ExecRes.done t C' ->
      Exists fun D' => execOps D ops t = ExecRes.done t D' /\
        (forall i, Not (i = j) -> C' i = D' i)) /\
    (forall bi br C', execOps C ops t = ExecRes.blocked bi br t C' ->
      Exists fun D' => execOps D ops t = ExecRes.blocked bi br t D' /\
        Not (bi = j) /\ (forall i, Not (i = j) -> C' i = D' i)) := by
  induction ops generalizing C D with
  | nil =>
    refine And.intro (fun C' h => ?_) (fun _ _ _ h => by simp [execOps] at h)
    simp only [execOps, ExecRes.done.injEq, true_and] at h
    exact Exists.intro D (And.intro rfl (fun i hi => by rw [<- h]; exact hagree i hi))
  | cons op xs ih =>
    have hhd := hno op (by simp)
    have htl : NoOpOn j xs := fun o ho => hno o (List.mem_cons_of_mem op ho)
    have hset : forall a b, (forall i, Not (i = j) ->
        Store.set C a b i = Store.set D a b i) := fun a b i hi => by
      by_cases hia : i = a
      . subst hia; simp [Store.set]
      . simp [Store.set, hia, hagree i hi]
    cases op with
    | put a =>
      have haj : Not (a = j) := fun h => hhd.1 (congrArg LockOp.put h)
      have hcd : C a = D a := hagree a haj
      cases hca : C a
      . have hda : D a = false := by rw [<- hcd, hca]
        simp only [execOps, hca, hda, Bool.false_eq_true, ite_false]
        exact ih htl (hset a true)
      . have hda : D a = true := by rw [<- hcd, hca]
        constructor
        . intro C' h; simp [execOps, hca] at h
        . intro bi br C' h; simp only [execOps, hca, ite_true, ExecRes.blocked.injEq] at h
          match h with
          | And.intro hab (And.intro hxs (And.intro _ hCC')) =>
            subst hab; subst hxs; subst hCC'
            exact Exists.intro D (And.intro (by simp [execOps, hda]) (And.intro haj hagree))
    | take a => simp only [execOps]; exact ih htl (hset a false)

/-- A `SYNCSIMPLE` subprocess is flat if its continuation is only `0` or `X` (`Section 5.3`). -/
def IsFlatSyncSub : SyncSubproc -> Prop
  | .zero => True
  | .succ => True
  | .send .zero => True
  | .send .succ => True
  | .recv .zero => True
  | .recv .succ => True
  | _ => False

/-- A `SYNCSIMPLE` process is flat if every subprocess is flat (`!0, ?0, !X, ?X, 0, X`). -/
def IsFlatSync (P : SyncProc) : Prop :=
  forall u : SyncSubproc, Membership.mem P u -> IsFlatSyncSub u

/-- Restricted must-convergence preservation for `tau` at store `K : Store 2` over all flat
    must-convergent `SYNCSIMPLE` processes (`Section 5.3` store-shifting). -/
def FlatMustConvAt2 (K : Store 2) (tau : LockTranslation 2) : Prop :=
  forall P : SyncProc, IsFlatSync P -> SyncMustConv P -> LockMustConv 2 (tau.transProc P, K)

/-- Any `CorrectTranslation` induces `FlatMustConvAt2`. -/
theorem flatMustConv_of_correct {K : Store 2} {tau : LockTranslation 2}
    (h : CorrectTranslation 2 K tau) : FlatMustConvAt2 K tau :=
  fun P _ hsync => (h P).2.mp hsync

/-- Any two flat subprocesses form a flat process. -/
theorem isFlatSync_pair {u1 u2 : SyncSubproc} (h1 : IsFlatSyncSub u1)
    (h2 : IsFlatSyncSub u2) : IsFlatSync [u1, u2] := by
  intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  cases hu with | inl ha => rw [ha]; exact h1 | inr hb => rw [hb]; exact h2

/-- Replicated `!X` alongside `?0` is flat. -/
theorem isFlatSync_rep_sendSucc_recvZero (n : Nat) :
    IsFlatSync (List.replicate n (.send .succ) ++ [.recv .zero]) := by
  intro u hu; simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hu
  cases hu with | inl hl => rw [hl.2]; trivial | inr hr => rw [hr]; trivial

/-- Replicated `!X` alongside `?0` (`n >= 1`) is must-convergent. -/
theorem syncMustConv_rep_sendSucc_recvZero (n : Nat) :
    SyncMustConv (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]) := by
  apply (syncMustConv_iff_all_nf_succ _).mpr
  intro Q hnf
  cases RedStar.cases_head hnf.1 with
  | inl hEq =>
    rw [<- hEq] at hnf
    have hs : SyncStep (List.replicate (n + 1) (.send .succ) ++ [.recv .zero])
        ([.succ] ++ List.replicate n (.send .succ) ++ [.zero]) := by
      have happ : List.replicate (n + 1) (SyncSubproc.send .succ) ++ [SyncSubproc.recv .zero] =
          [] ++ [SyncSubproc.send .succ] ++ List.replicate n (SyncSubproc.send .succ) ++
            [SyncSubproc.recv .zero] ++ [] := by
        rw [List.replicate_succ]; simp
      have hres : [SyncSubproc.succ] ++ List.replicate n (SyncSubproc.send .succ) ++
          [SyncSubproc.zero] =
          [] ++ [SyncSubproc.succ] ++ List.replicate n (SyncSubproc.send .succ) ++
            [SyncSubproc.zero] ++ [] := by
        simp
      rw [happ, hres]
      exact SyncStep.comm [] (List.replicate n (.send .succ)) [] .succ .zero
    exact False.elim (hnf.2 _ hs)
  | inr hstep =>
    match hstep with
    | Exists.intro P1 (And.intro hs hred) =>
      have hsucc1 : IsSuccSync P1 := by
        have hassoc : forall X, SyncStep X P1 ->
            X = List.replicate (n + 1) (.send .succ) ++ [.recv .zero] -> IsSuccSync P1 := by
          intro X hX hEqX
          cases hX with
          | comm pre mid post a b =>
            have hb : Membership.mem (pre ++ [SyncSubproc.send a] ++ mid ++
                [SyncSubproc.recv b] ++ post) (.recv b) := by simp
            rw [hEqX] at hb
            simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hb
            match hb with
            | Or.inl (And.intro _ hcontra) => cases hcontra
            | Or.inr heq =>
              have ha : Membership.mem (pre ++ [SyncSubproc.send a] ++ mid ++
                  [SyncSubproc.recv b] ++ post) (.send a) := by simp
              rw [hEqX] at ha
              simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ha
              match ha with
              | Or.inl (And.intro _ hsend) => cases hsend; simp [IsSuccSync]
              | Or.inr hcontra => cases hcontra
          | commSym pre mid post a b =>
            have ha : Membership.mem (pre ++ [SyncSubproc.recv b] ++ mid ++
                [SyncSubproc.send a] ++ post) (.send a) := by simp
            rw [hEqX] at ha
            simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ha
            match ha with
            | Or.inl (And.intro _ hsend) => cases hsend; simp [IsSuccSync]
            | Or.inr hcontra => cases hcontra
        exact hassoc _ hs rfl
      exact syncRedStar_preserves_succ hred hsucc1

/-- Swapping locks `0 <-> 1` preserves `FlatMustConvAt2`. -/
theorem flatMustConv_swap2 {K : Store 2} {tau : LockTranslation 2}
    (h : FlatMustConvAt2 K tau) : FlatMustConvAt2 (swapStore2 K) tau.swapLocks2 := by
  intro P hflat hmust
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
    clear hflat hmust
    induction P with
    | nil => rfl
    | cons u us ih =>
      simp only [LockTranslation.transProc, swapLockProc2, List.map_cons, hsub u]
      exact congrArg (List.cons _) ih
  rw [htr]
  exact (lockConv_swap2_iff (tau.transProc P) K).2.mpr (h P hflat hmust)

private theorem isFlatSync_flip {P : SyncProc} (h : IsFlatSync P) :
    IsFlatSync (flipSyncProc P) := by
  intro u hu
  simp only [flipSyncProc, List.mem_map] at hu
  match hu with
  | Exists.intro v (And.intro hv heq) =>
    subst heq
    have hvf := h v hv
    cases v with
    | zero => trivial
    | succ => trivial
    | send w =>
      cases w <;> simp [IsFlatSyncSub, flipSyncSub] at hvf |-
    | recv w =>
      cases w <;> simp [IsFlatSyncSub, flipSyncSub] at hvf |-

/-- `flipBangQues` preserves `FlatMustConvAt2`. -/
theorem flatMustConv_flip {K : Store 2} {tau : LockTranslation 2}
    (h : FlatMustConvAt2 K tau) : FlatMustConvAt2 K tau.flipBangQues := by
  intro P hflat hmust
  have htr : tau.flipBangQues.transProc P = tau.transProc (flipSyncProc P) := by
    clear hflat hmust
    induction P with
    | nil => rfl
    | cons u us ih =>
      simp only [LockTranslation.transProc, flipSyncProc, List.map_cons,
        LockTranslation.flipBangQues_transSub]
      exact congrArg (List.cons _) ih
  rw [htr]
  exact h (flipSyncProc P) (isFlatSync_flip hflat) ((syncConv_flip_iff P).2.mpr hmust)

/-- Swap locks `0 <-> 1` on a `BlockingSubType 2`. -/
def BlockingSubType.swap2 : BlockingSubType 2 -> BlockingSubType 2
  | .single i => .single (swapFin2 i)
  | .double i => .double (swapFin2 i)

private theorem noOpOn_swap2 {i : Fin 2} {ops : List (LockOp 2)} (h : NoOpOn i ops) :
    NoOpOn (swapFin2 i) (ops.map swapLockOp2) := by
  intro op ho
  simp only [List.mem_map] at ho
  match ho with
  | Exists.intro x (And.intro hx heq) =>
    subst heq
    have hxi := h x hx
    cases x with
    | put j =>
      refine And.intro (fun hpe => hxi.1 (congrArg LockOp.put ?_)) (fun hte => by cases hte)
      have := LockOp.put.inj hpe
      rw [<- swapFin2_involutive j, <- swapFin2_involutive i, this]
    | take j =>
      refine And.intro (fun hpe => by cases hpe) (fun hte => hxi.2 (congrArg LockOp.take ?_))
      have := LockOp.take.inj hte
      rw [<- swapFin2_involutive j, <- swapFin2_involutive i, this]

private theorem execOps_swap2_done {C C' : Store 2} {ops : List (LockOp 2)} {t : Terminal}
    (h : execOps C ops t = ExecRes.done t C') :
    execOps (swapStore2 C) (ops.map swapLockOp2) t = ExecRes.done t (swapStore2 C') := by
  have hset : forall D : Store 2, forall i : Fin 2, forall b : Bool,
      swapStore2 (Store.set D i b) = Store.set (swapStore2 D) (swapFin2 i) b := by
    intro D i b; funext j; by_cases hj : j = swapFin2 i
    . subst hj; simp [swapStore2, Store.set, swapFin2_involutive]
    . have hji : Not (swapFin2 j = i) := fun h => hj (by rw [<- h, swapFin2_involutive])
      simp [swapStore2, Store.set, hj, hji]
  induction ops generalizing C with
  | nil => simp only [execOps, ExecRes.done.injEq, true_and] at h |-; rw [h]; rfl
  | cons op xs ih =>
    cases op with
    | put j =>
      simp only [execOps] at h
      have hsw : swapStore2 C (swapFin2 j) = C j := by simp [swapStore2, swapFin2_involutive]
      cases hcj : C j
      . rw [hcj] at h; simp only [Bool.false_eq_true, ite_false] at h
        simp only [List.map_cons, swapLockOp2, execOps, hsw, hcj, Bool.false_eq_true, ite_false]
        rw [<- hset]; exact ih h
      . rw [hcj] at h; simp only [ite_true] at h; cases h
    | take j =>
      simp only [execOps] at h
      simp only [List.map_cons, swapLockOp2, execOps]
      rw [<- hset]; exact ih h

/-- Swapping locks `0 <-> 1` transports `HasBlockingPrefix` across `swapStore2`. -/
theorem hasBlockingPrefix_swap2 {C : Store 2} {ops : List (LockOp 2)}
    {bt : BlockingSubType 2} (h : HasBlockingPrefix C ops bt) :
    HasBlockingPrefix (swapStore2 C) (ops.map swapLockOp2) bt.swap2 := by
  cases bt with
  | single i =>
    match h with
    | Exists.intro r1 (Exists.intro r2 (And.intro hops (And.intro hno
        (Exists.intro C' (And.intro hr1 hfull))))) =>
      refine Exists.intro (r1.map swapLockOp2) (Exists.intro (r2.map swapLockOp2)
        (And.intro ?_ (And.intro (noOpOn_swap2 hno) ?_)))
      . rw [hops]; simp [swapLockOp2, List.map_append]
      . refine Exists.intro (swapStore2 C') (And.intro (execOps_swap2_done hr1) ?_)
        simp [swapStore2, swapFin2_involutive, hfull]
  | double i =>
    match h with
    | Exists.intro r1 (Exists.intro r2 (Exists.intro r3
        (And.intro hops (And.intro hno (Exists.intro C' hr))))) =>
      refine Exists.intro (r1.map swapLockOp2) (Exists.intro (r2.map swapLockOp2)
        (Exists.intro (r3.map swapLockOp2) (And.intro ?_ (And.intro (noOpOn_swap2 hno) ?_))))
      . rw [hops]; simp [swapLockOp2, List.map_append]
      . refine Exists.intro (swapStore2 C') ?_
        have hm := execOps_swap2_done hr
        simpa [List.map_append, swapLockOp2] using hm

private theorem lem_5_3_exec_prefix {tau : LockTranslation 2} {t1s rest : List (LockOp 2)}
    (ht1 : forall op, Membership.mem t1s op -> op = .take 0)
    (hbang : tau.bang = [.take 0] ++ t1s ++ [.take 1] ++ rest)
    (pre0 post0 : LockProc 2) (C0 : Store 2) :
    RedStar (LockStep 2)
      (pre0 ++ [LockSubproc.mk tau.bang .succ] ++ post0, C0)
      (pre0 ++ [LockSubproc.mk rest .succ] ++ post0, store2 false false) := by
  have hstar : forall ys suff D, (forall op, Membership.mem ys op -> op = .take 0) -> D 0 = false ->
      RedStar (LockStep 2) (pre0 ++ [LockSubproc.mk (ys ++ suff) .succ] ++ post0, D)
        (pre0 ++ [LockSubproc.mk suff .succ] ++ post0, D) := by
    intro ys suff D hys hD0
    induction ys with
    | nil => exact RedStar.refl _
    | cons y ys' ih =>
      have hy0 : y = .take 0 := hys y (by simp)
      subst hy0
      have hs := LockStep.takeStep pre0 post0 0 (ys' ++ suff) .succ D
      rw [show Store.set D 0 false = D from by
        funext j; cases fin2_cases j with
        | inl h0 => rw [h0, hD0]; simp [Store.set] | inr h1 => rw [h1]; simp [Store.set]] at hs
      exact RedStar.head hs (ih (fun o ho => hys o (List.mem_cons_of_mem _ ho)))
  rw [hbang]
  have hs1 := LockStep.takeStep pre0 post0 0 (t1s ++ [.take 1] ++ rest) .succ C0
  have hD0 : (Store.set C0 0 false) 0 = false := Store.set_self C0 0 false
  have hs2 := hstar t1s ([.take 1] ++ rest) (Store.set C0 0 false) ht1 hD0
  have hs3 := LockStep.takeStep pre0 post0 1 rest .succ (Store.set C0 0 false)
  rw [show Store.set (Store.set C0 0 false) 1 false = store2 false false from by
    funext j; match j with | Fin.mk 0 _ => exact hD0 | Fin.mk 1 _ => rfl] at hs3
  exact RedStar.head (by simpa [List.append_assoc] using hs1)
    (RedStar.trans (by simpa [List.append_assoc] using hs2)
      (RedStar.single (by simpa [List.append_assoc] using hs3)))

private theorem lem_5_3_reach_succ {tau : LockTranslation 2} {t1s rest : List (LockOp 2)}
    (ht1 : forall op, Membership.mem t1s op -> op = .take 0)
    (hbang : tau.bang = [.take 0] ++ t1s ++ [.take 1] ++ rest)
    (ops_rem : List (LockOp 2)) :
    forall m : Nat, ops_rem.length <= m -> forall pre post : LockProc 2, forall C : Store 2,
    Exists fun cfg' : LockConfig 2 => RedStar (LockStep 2)
      (List.replicate m (LockSubproc.mk tau.bang .succ) ++ pre ++
        [LockSubproc.mk ops_rem .succ] ++ post, C) cfg' /\ IsSuccLockCfg cfg' := by
  induction ops_rem with
  | nil => intro m _ pre post C; exact Exists.intro _ (And.intro (RedStar.refl _) (by simp [IsSuccLockCfg, IsSuccLock]))
  | cons op xs ih =>
    intro m hlen pre post C
    cases op with
    | take i =>
      match ih m (by simp at hlen; omega) pre post (Store.set C i false) with
      | Exists.intro cfg' (And.intro hr hs) =>
        have hstep := LockStep.takeStep (List.replicate m (LockSubproc.mk tau.bang .succ) ++ pre)
          post i xs .succ C
        exact Exists.intro cfg' (And.intro (RedStar.head (by simpa [List.append_assoc] using hstep) hr) hs)
    | put i =>
      cases hci : C i
      . match ih m (by simp at hlen; omega) pre post (Store.set C i true) with
        | Exists.intro cfg' (And.intro hr hs) =>
          have hstep := LockStep.putStep (List.replicate m (LockSubproc.mk tau.bang .succ) ++ pre)
            post i xs .succ C hci
          exact Exists.intro cfg' (And.intro (RedStar.head (by simpa [List.append_assoc] using hstep) hr) hs)
      . match m with
        | 0 => simp at hlen
        | Nat.succ m' =>
          have hr1 := lem_5_3_exec_prefix ht1 hbang (List.replicate m' (LockSubproc.mk tau.bang .succ))
            (pre ++ [LockSubproc.mk (.put i :: xs) .succ] ++ post) C
          have hr2 := LockStep.putStep (List.replicate m' (LockSubproc.mk tau.bang .succ) ++
            [LockSubproc.mk rest .succ] ++ pre) post i xs .succ (store2 false false)
            (by cases fin2_cases i with | inl h => rw [h]; rfl | inr h => rw [h]; rfl)
          match ih m' (by simp at hlen; omega) ([LockSubproc.mk rest .succ] ++ pre) post
              (Store.set (store2 false false) i true) with
          | Exists.intro cfg' (And.intro hr3 hs) =>
            refine Exists.intro cfg' (And.intro ?_ hs)
            rw [List.replicate_succ']
            exact RedStar.trans (by simpa [List.append_assoc] using hr1)
              (RedStar.head (by simpa [List.append_assoc] using hr2) hr3)

private theorem syncMayConv_rep_sendSucc_false (n : Nat) :
    Not (SyncMayConv (List.replicate n (.send .succ))) := by
  intro hmay
  match hmay with
  | Exists.intro Q (And.intro hred hsucc) =>
    cases RedStar.cases_head hred with
    | inl hEq => rw [<- hEq] at hsucc; simp only [IsSuccSync, List.mem_replicate] at hsucc; cases hsucc.2
    | inr hstep =>
      match hstep with
      | Exists.intro P1 (And.intro hs _) =>
        have hassoc : forall X : SyncProc, SyncStep X P1 -> X = List.replicate n (.send .succ) -> False := by
          intro X hX hEqX
          cases hX with
          | comm pre mid post a b =>
            have hb : Membership.mem (pre ++ [SyncSubproc.send a] ++ mid ++ [SyncSubproc.recv b] ++ post)
                (.recv b) := by simp
            rw [hEqX] at hb; simp only [List.mem_replicate] at hb; cases hb.2
          | commSym pre mid post a b =>
            have hb : Membership.mem (pre ++ [SyncSubproc.recv b] ++ mid ++ [SyncSubproc.send a] ++ post)
                (.recv b) := by simp
            rw [hEqX] at hb; simp only [List.mem_replicate] at hb; cases hb.2
        exact hassoc _ hs rfl

/-- Predicate asserting `tau(!)` avoids both `T1+ T2` and `T2+ T1` prefixes (`Lemma 5.3`). -/
def NoT1T2Prefix (tau : LockTranslation 2) : Prop :=
  (Not (Exists fun t1s => Exists fun rest =>
    (forall op, Membership.mem t1s op -> op = .take 0) /\
    tau.bang = [.take 0] ++ t1s ++ [.take 1] ++ rest)) /\
  (Not (Exists fun t2s => Exists fun rest =>
    (forall op, Membership.mem t2s op -> op = .take 1) /\
    tau.bang = [.take 1] ++ t2s ++ [.take 0] ++ rest))

/-- Lemma 5.3: For any initial store `IS : Store 2` and any correct translation `tau`,
    `tau(!)` cannot start with `T1+ T2` nor with `T2+ T1`. -/
theorem lem_5_3_no_t1_t2_prefix (IS : Store 2) (tau : LockTranslation 2)
    (hcorr : CorrectTranslation 2 IS tau) : NoT1T2Prefix tau := by
  have h1 : forall (IS0 : Store 2) (t0 : LockTranslation 2),
      CorrectTranslation 2 IS0 t0 ->
      Not (Exists fun t1s => Exists fun rest =>
        (forall op, Membership.mem t1s op -> op = .take 0) /\
        t0.bang = [.take 0] ++ t1s ++ [.take 1] ++ rest) := by
    intro IS0 t0 hc0 hex
    match hex with
    | Exists.intro t1s (Exists.intro rest (And.intro ht1 hbang)) =>
      match lem_5_3_reach_succ ht1 hbang t0.bang t0.bang.length (Nat.le_refl _) [] [] IS0 with
      | Exists.intro cfg' (And.intro hred hs) =>
        have hmay : LockMayConv 2 (t0.transProc (List.replicate (t0.bang.length + 1) (.send .succ)), IS0) := by
          refine Exists.intro cfg' (And.intro ?_ hs)
          simpa [LockTranslation.transProc, LockTranslation.transSub, List.replicate_succ'] using hred
        exact syncMayConv_rep_sendSucc_false (t0.bang.length + 1)
          ((hc0 (List.replicate (t0.bang.length + 1) (.send .succ))).1.mpr hmay)
  refine And.intro (h1 IS tau hcorr) ?_
  intro hex2
  match hex2 with
  | Exists.intro t2s (Exists.intro rest (And.intro ht2 hbang)) =>
    refine h1 (swapStore2 IS) tau.swapLocks2 (correctTranslation_swapLocks2 hcorr) ?_
    refine Exists.intro (t2s.map swapLockOp2) (Exists.intro (rest.map swapLockOp2)
      (And.intro ?_ ?_))
    . intro op ho
      simp only [List.mem_map] at ho
      match ho with
      | Exists.intro x (And.intro hx heq) => rw [<- heq, ht2 x hx]; rfl
    . simp only [LockTranslation.swapLocks2, hbang, List.map_append, List.map_cons,
        List.map_nil, swapLockOp2]
      rfl
