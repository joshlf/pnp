/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OH07ParallelHeapAndPermCore

/-!
# Concurrent Pointer Language, Operational Soundness, and DRF (O'Hearn 2007 Core)

This module formalizes the concurrent pointer language with conditional critical regions
(`withLock r when b do c`), small-step interleaving operational semantics with explicit data-race
and memory-fault detection (`CStep`, `HasRace`, `MemFault`), the Concurrent Separation Logic proof
system (`CSLHoare`), and **Flagship Theorem 1** (`ohearn07_csl_soundness`): Vafeiadis-style
operational soundness establishing memory safety, Data-Race Freedom (DRF), and partial-correctness
postconditions across all concurrent interleavings.

## Main Definitions

- `CCmd`, `UserCmd`, `RuntimeCmd`, `heldLocks`, `readLocs`, `writeLocs`, `modVars`, `cmdVars`:
  Concurrent imperative pointer language featuring fractional-permission reads (`lookup`),
  exclusive writes (`mutate`), fresh allocation (`alloc`), disposal (`dispose`), parallel
  composition (`par`), and conditional critical regions (`withLock` / runtime `inLock`).
- `DirectRace`, `HasRace`, `MemFault`: Explicit operational predicates detecting concurrent
  write–write and write–read data races (while permitting concurrent read–read sharing) and
  dangling heap accesses.
- `LockState`, `CStep`, `CStepN`, `CStepStar`: Interleaving small-step operational semantics over
  concrete permission-erased machine memories `Mem`.
- `LockEnv`, `PreciseLockEnv`, `freeLocks`, `WellScoped`, `AssnClosed`: Static resource-invariant
  environments mapping each lock to its invariant assertion and owned variables.
- `Safe`: Step-indexed Vafeiadis (2011) safety predicate parameterized by held locks, supporting
  framing, disjoint concurrency, lock transfer, and precise conjunction.
- `CSLHoare`: Inductive Concurrent Separation Logic proof system including sequential rules,
  `CSL-Frame`, `CSL-Par`, `CSL-With`, `CSL-Exists`, `CSL-Disj`, and precision-gated `CSL-Conj`.

## Main Theorems

- `csl_safe_soundness`: Every `CSLHoare Γ H P c Q` derivation implies `Safe n Γ H c s h Q` for
  all step counts `n`.
- `ohearn07_csl_soundness` (**Flagship Theorem 1**): Every top-level derivation
  `CSLHoare Γ [] P c Q` guarantees that every reachable configuration across all concurrent
  interleavings satisfies (1) memory safety (`¬ MemFault`), (2) Data-Race Freedom (`¬ HasRace`),
  and (3) upon termination (`c' = skip`), all locks are released and `Q ∗ ⊛_{r ∈ Γ.locks} Γ.inv r`
  holds on a permission heap erasing to the final concrete memory.
- `ohearn07_csl_drf_corollary`, `ohearn07_csl_memory_safety_corollary`,
  `ohearn07_csl_postcondition_corollary`: Direct component corollaries of Flagship Theorem 1.

## Prior Art & Credit

The CSL proof system and Disjoint Concurrency / Conditional Critical Region rules follow
Peter W. O'Hearn (*Resources, concurrency, and local reasoning*, *Theoretical Computer Science*
**375**(1–3):271–307, May 2007, `doi:10.1016/j.tcs.2006.12.035`). The operational step-indexed
`Safe` proof architecture follows Viktor Vafeiadis (*Concurrent Separation Logic and Operational
Semantics*, MFPS/ENTCS 2011), complementing Stephen Brookes's action-trace denotational soundness
(TCS 2007) and fractional permissions of Bornat–Calcagno–O'Hearn–Parkinson (2005).
-/

namespace PNP.OH07ConcurrentSepLogicCore

open PNP.OH07ParallelHeapAndPermCore

/-! ## Section 1: Concurrent Pointer Language (`CCmd`) and Access / Race Predicates -/

/-- Concurrent pointer-manipulating commands with parallel composition and conditional critical
    regions (`withLock r b c` in source syntax; `inLock r c` while holding lock `r` at runtime). -/
inductive CCmd where
  -- No-op terminated command.
  | skip : CCmd
  -- Variable assignment `x := e`.
  | assign (x : Var) (e : Expr) : CCmd
  -- Heap lookup `x := [e]` (requires positive permission `π > 0`).
  | lookup (x : Var) (e : Expr) : CCmd
  -- Heap mutation `[e₁] := e₂` (requires exclusive `full` permission).
  | mutate (e₁ e₂ : Expr) : CCmd
  -- Fresh heap allocation `x := alloc(e)` (yields `full` permission at a fresh location).
  | alloc (x : Var) (e : Expr) : CCmd
  -- Heap disposal `dispose(e)` (requires exclusive `full` permission).
  | dispose (e : Expr) : CCmd
  -- Sequential composition `c₁; c₂`.
  | seq (c₁ c₂ : CCmd) : CCmd
  -- Conditional branch `if b then c₁ else c₂`.
  | ite (b : BExpr) (c₁ c₂ : CCmd) : CCmd
  -- While loop `while b do c`.
  | whileDo (b : BExpr) (c : CCmd) : CCmd
  -- Parallel composition `c₁ ‖ c₂`.
  | par (c₁ c₂ : CCmd) : CCmd
  -- Conditional critical region `with r when b do c`.
  | withLock (r : LockId) (b : BExpr) (c : CCmd) : CCmd
  -- Runtime frame indicating lock `r` is currently held while executing `c`.
  | inLock (r : LockId) (c : CCmd) : CCmd
  deriving DecidableEq, Repr

/-- Predicate characterizing user-written source programs containing no runtime `inLock` frames. -/
def UserCmd : CCmd → Prop
  | .skip => True
  | .assign _ _ => True
  | .lookup _ _ => True
  | .mutate _ _ => True
  | .alloc _ _ => True
  | .dispose _ => True
  | .seq c₁ c₂ => UserCmd c₁ ∧ UserCmd c₂
  | .ite _ c₁ c₂ => UserCmd c₁ ∧ UserCmd c₂
  | .whileDo _ c => UserCmd c
  | .par c₁ c₂ => UserCmd c₁ ∧ UserCmd c₂
  | .withLock _ _ c => UserCmd c
  | .inLock _ _ => False

/-- Runtime command invariant: active execution positions may hold `inLock`, whereas dormant
    continuations (right of `seq`, branches of `ite`, bodies of `whileDo`/`withLock`) are `UserCmd`. -/
def RuntimeCmd : CCmd → Prop
  | .seq c₁ c₂ => RuntimeCmd c₁ ∧ UserCmd c₂
  | .ite _ c₁ c₂ => UserCmd c₁ ∧ UserCmd c₂
  | .whileDo _ c => UserCmd c
  | .par c₁ c₂ => RuntimeCmd c₁ ∧ RuntimeCmd c₂
  | .withLock _ _ c => UserCmd c
  | .inLock _ c => RuntimeCmd c
  | _ => True

/-- Every `UserCmd` is a valid `RuntimeCmd`. -/
theorem userCmd_runtimeCmd {c : CCmd} (hu : UserCmd c) : RuntimeCmd c := by
  induction c with
  | seq _ _ ih₁ _ => exact ⟨ih₁ hu.1, hu.2⟩
  | ite _ _ _ _ _ => exact hu
  | whileDo _ _ _ => exact hu
  | par _ _ ih₁ ih₂ => exact ⟨ih₁ hu.1, ih₂ hu.2⟩
  | withLock _ _ _ _ => exact hu
  | inLock _ _ _ => exact False.elim hu
  | _ => trivial

/-- List of locks currently held by active `inLock` frames in command `c`. -/
def heldLocks : CCmd → List LockId
  | .seq c₁ _ => heldLocks c₁
  | .par c₁ c₂ => heldLocks c₁ ++ heldLocks c₂
  | .inLock r c => r :: heldLocks c
  | _ => []

/-- User-written commands hold no locks initially. -/
theorem userCmd_heldLocks_nil {c : CCmd} (hu : UserCmd c) : heldLocks c = [] := by
  induction c with
  | seq _ _ ih₁ _ => exact ih₁ hu.1
  | par _ _ ih₁ ih₂ => simp only [heldLocks, ih₁ hu.1, ih₂ hu.2, List.append_nil]
  | inLock _ _ _ => exact False.elim hu
  | _ => rfl

/-- Heap locations immediately read by active redexes of `c` in store `s`. -/
def readLocs : CCmd → Store → List Loc
  | .lookup _ e, s => [evalExpr e s]
  | .seq c₁ _, s => readLocs c₁ s
  | .par c₁ c₂, s => readLocs c₁ s ++ readLocs c₂ s
  | .inLock _ c, s => readLocs c s
  | _, _ => []

/-- Heap locations immediately mutated or disposed by active redexes of `c` in store `s`. -/
def writeLocs : CCmd → Store → List Loc
  | .mutate e₁ _, s => [evalExpr e₁ s]
  | .dispose e, s => [evalExpr e s]
  | .seq c₁ _, s => writeLocs c₁ s
  | .par c₁ c₂, s => writeLocs c₁ s ++ writeLocs c₂ s
  | .inLock _ c, s => writeLocs c s
  | _, _ => []

/-- Direct memory data race between two concurrent threads `c₁` and `c₂` at store `s`:
    some location is written by one thread while simultaneously written or read by the other.
    Concurrent read–read access to the same location is explicitly permitted (not a race). -/
def DirectRace (c₁ c₂ : CCmd) (s : Store) : Prop :=
  (∃ l ∈ writeLocs c₁ s, l ∈ writeLocs c₂ s ∨ l ∈ readLocs c₂ s) ∨
  (∃ l ∈ writeLocs c₂ s, l ∈ readLocs c₁ s)

/-- `DirectRace` is decidable on any concrete command pair and store. -/
instance (c₁ c₂ : CCmd) (s : Store) : Decidable (DirectRace c₁ c₂ s) := by
  unfold DirectRace
  infer_instance

/-- Operational data-race predicate: some active parallel composition inside `c` exhibits a
    concurrent write–write or read–write conflict at store `s`. -/
def HasRace : CCmd → Store → Prop
  | .seq c₁ _, s => HasRace c₁ s
  | .inLock _ c, s => HasRace c s
  | .par c₁ c₂, s => HasRace c₁ s ∨ HasRace c₂ s ∨ DirectRace c₁ c₂ s
  | _, _ => False

/-- Computable decidability of `HasRace` via structural recursion. -/
def decHasRace : (c : CCmd) → (s : Store) → Decidable (HasRace c s)
  | .seq c₁ _, s => decHasRace c₁ s
  | .inLock _ c, s => decHasRace c s
  | .par c₁ c₂, s =>
      haveI := decHasRace c₁ s
      haveI := decHasRace c₂ s
      instDecidableOr
  | .skip, _ => isFalse id
  | .assign _ _, _ => isFalse id
  | .lookup _ _, _ => isFalse id
  | .mutate _ _, _ => isFalse id
  | .alloc _ _, _ => isFalse id
  | .dispose _, _ => isFalse id
  | .ite _ _ _, _ => isFalse id
  | .whileDo _ _, _ => isFalse id
  | .withLock _ _ _, _ => isFalse id

/-- `HasRace` is decidable on any command and store. -/
instance instDecidableHasRace (c : CCmd) (s : Store) : Decidable (HasRace c s) :=
  decHasRace c s

/-- Immediate memory-fault predicate: an active redex attempts to read, mutate, or dispose an
    unallocated address (`m l = none`) in the concrete machine memory `m`. -/
def MemFault : CCmd → Store → Mem → Prop
  | .lookup _ e, s, m => m (evalExpr e s) = none
  | .mutate e₁ _, s, m => m (evalExpr e₁ s) = none
  | .dispose e, s, m => m (evalExpr e s) = none
  | .seq c₁ _, s, m => MemFault c₁ s m
  | .par c₁ c₂, s, m => MemFault c₁ s m ∨ MemFault c₂ s m
  | .inLock _ c, s, m => MemFault c s m
  | _, _, _ => False

/-- Variables syntactically modified (assigned, looked up into, or allocated into) by `c`. -/
def modVars : CCmd → List Var
  | .skip => []
  | .assign x _ => [x]
  | .lookup x _ => [x]
  | .mutate _ _ => []
  | .alloc x _ => [x]
  | .dispose _ => []
  | .seq c₁ c₂ => modVars c₁ ++ modVars c₂
  | .ite _ c₁ c₂ => modVars c₁ ++ modVars c₂
  | .whileDo _ c => modVars c
  | .par c₁ c₂ => modVars c₁ ++ modVars c₂
  | .withLock _ _ c => modVars c
  | .inLock _ c => modVars c

/-- All variables syntactically occurring (read or written) anywhere inside `c`. -/
def cmdVars : CCmd → List Var
  | .skip => []
  | .assign x e => x :: exprVars e
  | .lookup x e => x :: exprVars e
  | .mutate e₁ e₂ => exprVars e₁ ++ exprVars e₂
  | .alloc x e => x :: exprVars e
  | .dispose e => exprVars e
  | .seq c₁ c₂ => cmdVars c₁ ++ cmdVars c₂
  | .ite b c₁ c₂ => bexprVars b ++ cmdVars c₁ ++ cmdVars c₂
  | .whileDo b c => bexprVars b ++ cmdVars c
  | .par c₁ c₂ => cmdVars c₁ ++ cmdVars c₂
  | .withLock _ b c => bexprVars b ++ cmdVars c
  | .inLock _ c => cmdVars c

/-- Updating a variable not in `cmdVars c` leaves `readLocs c` unchanged. -/
theorem readLocs_storeUpdate_ne (c : CCmd) (s : Store) {x : Var} (v : Val)
    (hx : x ∉ cmdVars c) :
    readLocs c (storeUpdate s x v) = readLocs c s := by
  induction c with
  | lookup _ e =>
      have he : x ∉ exprVars e := fun h => hx (by simp [cmdVars, h])
      simp [readLocs, evalExpr_storeUpdate_ne e s v he]
  | seq _ _ ih₁ _ => exact ih₁ (fun h => hx (by simp [cmdVars, h]))
  | par _ _ ih₁ ih₂ =>
      simp only [readLocs]
      rw [ih₁ (fun h => hx (by simp [cmdVars, h])),
          ih₂ (fun h => hx (by simp [cmdVars, h]))]
  | inLock _ _ ih => exact ih hx
  | _ => rfl

/-- Updating a variable not in `cmdVars c` leaves `writeLocs c` unchanged. -/
theorem writeLocs_storeUpdate_ne (c : CCmd) (s : Store) {x : Var} (v : Val)
    (hx : x ∉ cmdVars c) :
    writeLocs c (storeUpdate s x v) = writeLocs c s := by
  induction c with
  | mutate e₁ _ =>
      have he₁ : x ∉ exprVars e₁ := fun h => hx (by simp [cmdVars, h])
      simp [writeLocs, evalExpr_storeUpdate_ne e₁ s v he₁]
  | dispose e =>
      have he : x ∉ exprVars e := fun h => hx (by simp [cmdVars, h])
      simp [writeLocs, evalExpr_storeUpdate_ne e s v he]
  | seq _ _ ih₁ _ => exact ih₁ (fun h => hx (by simp [cmdVars, h]))
  | par _ _ ih₁ ih₂ =>
      simp only [writeLocs]
      rw [ih₁ (fun h => hx (by simp [cmdVars, h])),
          ih₂ (fun h => hx (by simp [cmdVars, h]))]
  | inLock _ _ ih => exact ih hx
  | _ => rfl

/-- Updating a variable not in `cmdVars c` preserves `HasRace c`. -/
theorem hasRace_storeUpdate_ne (c : CCmd) (s : Store) {x : Var} (v : Val)
    (hx : x ∉ cmdVars c) :
    HasRace c (storeUpdate s x v) ↔ HasRace c s := by
  induction c with
  | seq _ _ ih₁ _ => exact ih₁ (fun h => hx (by simp [cmdVars, h]))
  | inLock _ _ ih => exact ih hx
  | par c₁ c₂ ih₁ ih₂ =>
      have hx₁ : x ∉ cmdVars c₁ := fun h => hx (by simp [cmdVars, h])
      have hx₂ : x ∉ cmdVars c₂ := fun h => hx (by simp [cmdVars, h])
      simp only [HasRace, DirectRace, readLocs_storeUpdate_ne c₁ s v hx₁,
        readLocs_storeUpdate_ne c₂ s v hx₂, writeLocs_storeUpdate_ne c₁ s v hx₁,
        writeLocs_storeUpdate_ne c₂ s v hx₂]
      exact or_congr (ih₁ hx₁) (or_congr (ih₂ hx₂) Iff.rfl)
  | _ => exact Iff.rfl

/-- If every active read/write location of `c` has the required permission in `h` and `h ⊆ h_tot`,
    then `c` does not suffer an immediate memory fault in `h_tot.erasePerm`. -/
theorem not_memFault_of_access_owned {c : CCmd} {s : Store} {h h_tot : PHeap}
    (hsub : SubHeap h h_tot)
    (hread : ∀ l ∈ readLocs c s, ∃ π v, h.map l = some (π, v))
    (hwrite : ∀ l ∈ writeLocs c s, ∃ v, h.map l = some (Perm.full, v)) :
    ¬ MemFault c s h_tot.erasePerm := by
  rcases hsub with ⟨_, ha⟩
  induction c with
  | lookup _ e =>
      simp only [MemFault]
      rcases hread (evalExpr e s) (by simp [readLocs]) with ⟨_, _, hm⟩
      rw [heapAdd_erasePerm_read_left ha hm]; simp
  | mutate e₁ _ =>
      simp only [MemFault]
      rcases hwrite (evalExpr e₁ s) (by simp [writeLocs]) with ⟨_, hm⟩
      rw [heapAdd_erasePerm_read_left ha hm]; simp
  | dispose e =>
      simp only [MemFault]
      rcases hwrite (evalExpr e s) (by simp [writeLocs]) with ⟨_, hm⟩
      rw [heapAdd_erasePerm_read_left ha hm]; simp
  | seq _ _ ih₁ _ => exact ih₁ hread hwrite
  | par _ _ ih₁ ih₂ =>
      rintro (hf₁ | hf₂)
      · exact ih₁ (fun l hl => hread l (by simp [readLocs, hl]))
          (fun l hl => hwrite l (by simp [writeLocs, hl])) hf₁
      · exact ih₂ (fun l hl => hread l (by simp [readLocs, hl]))
          (fun l hl => hwrite l (by simp [writeLocs, hl])) hf₂
  | inLock _ _ ih => exact ih hread hwrite
  | _ => exact id

/-! ## Section 2: Interleaving Small-Step Operational Semantics (`CStep`) -/

/-- Runtime lock state mapping each lock identifier to `true` (held) or `false` (free). -/
abbrev LockState := LockId → Bool

/-- Initial lock state in which every lock is free. -/
def lockFreeAll : LockState := fun _ => false

/-- Update lock `r` in lock state `L` to Boolean status `b`. -/
def lockSet (L : LockState) (r : LockId) (b : Bool) : LockState :=
  fun r' => if r' = r then b else L r'

/-- Reading `lockSet L r b` at `r` returns `b`. -/
@[simp] theorem lockSet_eq (L : LockState) (r : LockId) (b : Bool) :
    lockSet L r b r = b := by
  simp [lockSet]

/-- Reading `lockSet L r b` at `r' ≠ r` returns `L r'`. -/
@[simp] theorem lockSet_ne (L : LockState) {r r' : LockId} (b : Bool) (h : r' ≠ r) :
    lockSet L r b r' = L r' := by
  simp [lockSet, h]

/-- Single-step interleaving operational semantics over `(CCmd, Store, Mem, LockState)`. -/
inductive CStep : CCmd → Store → Mem → LockState → CCmd → Store → Mem → LockState → Prop where
  -- Variable assignment step.
  | assign (x : Var) (e : Expr) (s : Store) (m : Mem) (L : LockState) :
      CStep (.assign x e) s m L .skip (storeUpdate s x (evalExpr e s)) m L
  -- Heap read step requiring the addressed location to be allocated in `m`.
  | lookup (x : Var) (e : Expr) (s : Store) (m : Mem) (L : LockState) (v : Val)
      (hmem : m (evalExpr e s) = some v) :
      CStep (.lookup x e) s m L .skip (storeUpdate s x v) m L
  -- Heap mutation step requiring the addressed location to be allocated in `m`.
  | mutate (e₁ e₂ : Expr) (s : Store) (m : Mem) (L : LockState) (v : Val)
      (hmem : m (evalExpr e₁ s) = some v) :
      CStep (.mutate e₁ e₂) s m L .skip s (memUpdate m (evalExpr e₁ s) (some (evalExpr e₂ s))) L
  -- Nondeterministic fresh heap allocation step.
  | alloc (x : Var) (e : Expr) (s : Store) (m : Mem) (L : LockState) (l : Loc)
      (hfresh : m l = none) :
      CStep (.alloc x e) s m L .skip (storeUpdate s x l)
        (memUpdate m l (some (evalExpr e s))) L
  -- Heap deallocation step requiring the addressed location to be allocated in `m`.
  | dispose (e : Expr) (s : Store) (m : Mem) (L : LockState) (v : Val)
      (hmem : m (evalExpr e s) = some v) :
      CStep (.dispose e) s m L .skip s (memUpdate m (evalExpr e s) none) L
  -- Sequential skip elimination.
  | seqSkip (c₂ : CCmd) (s : Store) (m : Mem) (L : LockState) :
      CStep (.seq .skip c₂) s m L c₂ s m L
  -- Sequential left congruence step.
  | seqStep {c₁ c₁' c₂ : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
      (h : CStep c₁ s m L c₁' s' m' L') :
      CStep (.seq c₁ c₂) s m L (.seq c₁' c₂) s' m' L'
  -- Conditional true branch.
  | iteTrue (b : BExpr) (c₁ c₂ : CCmd) (s : Store) (m : Mem) (L : LockState)
      (hb : evalBExpr b s = true) :
      CStep (.ite b c₁ c₂) s m L c₁ s m L
  -- Conditional false branch.
  | iteFalse (b : BExpr) (c₁ c₂ : CCmd) (s : Store) (m : Mem) (L : LockState)
      (hb : evalBExpr b s = false) :
      CStep (.ite b c₁ c₂) s m L c₂ s m L
  -- While loop unfolding when guard holds.
  | whileTrue (b : BExpr) (c : CCmd) (s : Store) (m : Mem) (L : LockState)
      (hb : evalBExpr b s = true) :
      CStep (.whileDo b c) s m L (.seq c (.whileDo b c)) s m L
  -- While loop exit when guard is false.
  | whileFalse (b : BExpr) (c : CCmd) (s : Store) (m : Mem) (L : LockState)
      (hb : evalBExpr b s = false) :
      CStep (.whileDo b c) s m L .skip s m L
  -- Interleaving left thread step in parallel composition.
  | parLeft {c₁ c₁' c₂ : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
      (h : CStep c₁ s m L c₁' s' m' L') :
      CStep (.par c₁ c₂) s m L (.par c₁' c₂) s' m' L'
  -- Interleaving right thread step in parallel composition.
  | parRight {c₁ c₂ c₂' : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
      (h : CStep c₂ s m L c₂' s' m' L') :
      CStep (.par c₁ c₂) s m L (.par c₁ c₂') s' m' L'
  -- Parallel join when both threads have terminated.
  | parSkip (s : Store) (m : Mem) (L : LockState) :
      CStep (.par .skip .skip) s m L .skip s m L
  -- Critical-region entry: atomically acquire free lock `r` when guard `b` holds.
  | withAcquire (r : LockId) (b : BExpr) (c : CCmd) (s : Store) (m : Mem) (L : LockState)
      (hfree : L r = false) (hb : evalBExpr b s = true) :
      CStep (.withLock r b c) s m L (.inLock r c) s m (lockSet L r true)
  -- Execution step inside a held critical region `inLock r c`.
  | inLockStep {r : LockId} {c c' : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
      (h : CStep c s m L c' s' m' L') :
      CStep (.inLock r c) s m L (.inLock r c') s' m' L'
  -- Critical-region exit: release lock `r` once body reduces to `skip`.
  | inLockRelease (r : LockId) (s : Store) (m : Mem) (L : LockState) :
      CStep (.inLock r .skip) s m L .skip s m (lockSet L r false)

/-- Exact `k`-step operational execution relation. -/
inductive CStepN : Nat → CCmd → Store → Mem → LockState → CCmd → Store → Mem → LockState → Prop where
  -- Zero-step reflexivity.
  | refl (c : CCmd) (s : Store) (m : Mem) (L : LockState) :
      CStepN 0 c s m L c s m L
  -- One step followed by `k` steps.
  | step {k : Nat} {c c₁ c₂ : CCmd} {s s₁ s₂ : Store} {m m₁ m₂ : Mem}
      {L L₁ L₂ : LockState}
      (hstep : CStep c s m L c₁ s₁ m₁ L₁)
      (hrest : CStepN k c₁ s₁ m₁ L₁ c₂ s₂ m₂ L₂) :
      CStepN (k + 1) c s m L c₂ s₂ m₂ L₂

/-- Reflexive-transitive multi-step concurrent execution (`∃ k, CStepN k ...`). -/
def CStepStar (c : CCmd) (s : Store) (m : Mem) (L : LockState)
    (c' : CCmd) (s' : Store) (m' : Mem) (L' : LockState) : Prop :=
  ∃ k, CStepN k c s m L c' s' m' L'

/-- `CStepStar` is reflexive. -/
theorem cstepStar_refl (c : CCmd) (s : Store) (m : Mem) (L : LockState) :
    CStepStar c s m L c s m L :=
  ⟨0, CStepN.refl c s m L⟩

/-- Prepending a single `CStep` to `CStepStar`. -/
theorem cstepStar_step {c c₁ c₂ : CCmd} {s s₁ s₂ : Store} {m m₁ m₂ : Mem}
    {L L₁ L₂ : LockState}
    (h : CStep c s m L c₁ s₁ m₁ L₁) (hr : CStepStar c₁ s₁ m₁ L₁ c₂ s₂ m₂ L₂) :
    CStepStar c s m L c₂ s₂ m₂ L₂ := by
  rcases hr with ⟨k, hk⟩
  exact ⟨k + 1, CStepN.step h hk⟩

/-- Transitivity of `CStepStar`. -/
theorem cstepStar_trans {c₁ c₂ c₃ : CCmd} {s₁ s₂ s₃ : Store} {m₁ m₂ m₃ : Mem}
    {L₁ L₂ L₃ : LockState}
    (h₁ : CStepStar c₁ s₁ m₁ L₁ c₂ s₂ m₂ L₂)
    (h₂ : CStepStar c₂ s₂ m₂ L₂ c₃ s₃ m₃ L₃) :
    CStepStar c₁ s₁ m₁ L₁ c₃ s₃ m₃ L₃ := by
  rcases h₁ with ⟨k₁, hk₁⟩
  induction hk₁ with
  | refl => exact h₂
  | step hs _ ih => exact cstepStar_step hs (ih h₂)

/-- `CStep` preserves `RuntimeCmd`. -/
theorem cstep_preserves_runtimeCmd {c c' : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
    (hr : RuntimeCmd c) (h : CStep c s m L c' s' m' L') : RuntimeCmd c' := by
  induction h with
  | seqSkip _ _ _ _ => exact userCmd_runtimeCmd hr.2
  | seqStep _ ih => exact ⟨ih hr.1, hr.2⟩
  | iteTrue _ _ _ _ _ _ _ => exact userCmd_runtimeCmd hr.1
  | iteFalse _ _ _ _ _ _ _ => exact userCmd_runtimeCmd hr.2
  | whileTrue _ cb _ _ _ _ => exact ⟨userCmd_runtimeCmd (c := cb) hr, hr⟩
  | parLeft _ ih => exact ⟨ih hr.1, hr.2⟩
  | parRight _ ih => exact ⟨hr.1, ih hr.2⟩
  | withAcquire _ _ cb _ _ _ _ _ => exact userCmd_runtimeCmd (c := cb) hr
  | inLockStep _ ih => exact ih hr
  | _ => trivial

/-- `CStep` never releases a lock currently held (`L r₀ = true`) outside `heldLocks c`. -/
theorem cstep_preserves_other_locks {c c' : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
    {r₀ : LockId} (hheld : L r₀ = true) (hnot : r₀ ∉ heldLocks c)
    (h : CStep c s m L c' s' m' L') : L' r₀ = true := by
  induction h with
  | seqStep _ ih => exact ih hheld hnot
  | parLeft _ ih => exact ih hheld (fun hm => hnot (by simp [heldLocks, hm]))
  | parRight _ ih => exact ih hheld (fun hm => hnot (by simp [heldLocks, hm]))
  | withAcquire r _ _ _ _ _ _ _ =>
      by_cases heq : r₀ = r
      · subst heq; simp
      · simp [heq, hheld]
  | inLockStep _ ih => exact ih hheld (fun hm => hnot (by simp [heldLocks, hm]))
  | inLockRelease r _ _ _ =>
      have hne : r₀ ≠ r := fun heq => hnot (by simp [heldLocks, heq])
      simp [hne, hheld]
  | _ => exact hheld

/-- `CStep` only adds a lock `r` to `heldLocks` when `L r = false` (atomic acquisition). -/
theorem cstep_heldLocks_new {c c' : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
    (hr : RuntimeCmd c) (h : CStep c s m L c' s' m' L') :
    ∀ r, r ∈ heldLocks c' → r ∈ heldLocks c ∨ (L r = false ∧ L' r = true) := by
  induction h with
  | seqSkip c₂ _ _ _ =>
      intro r hmem
      rw [userCmd_heldLocks_nil hr.2] at hmem
      exact False.elim (List.not_mem_nil hmem)
  | seqStep _ ih => exact ih hr.1
  | iteTrue _ c₁ _ _ _ _ _ =>
      intro r hmem
      rw [userCmd_heldLocks_nil hr.1] at hmem
      exact False.elim (List.not_mem_nil hmem)
  | iteFalse _ _ c₂ _ _ _ _ =>
      intro r hmem
      rw [userCmd_heldLocks_nil hr.2] at hmem
      exact False.elim (List.not_mem_nil hmem)
  | whileTrue _ cb _ _ _ _ =>
      intro r hmem
      simp only [heldLocks, userCmd_heldLocks_nil hr] at hmem
      exact False.elim (List.not_mem_nil hmem)
  | parLeft _ ih =>
      intro r hmem
      simp only [heldLocks, List.mem_append] at hmem ⊢
      rcases hmem with hl | hr'
      · exact (ih hr.1 r hl).elim (Or.inl ∘ Or.inl) Or.inr
      · exact Or.inl (Or.inr hr')
  | parRight _ ih =>
      intro r hmem
      simp only [heldLocks, List.mem_append] at hmem ⊢
      rcases hmem with hl | hr'
      · exact Or.inl (Or.inl hl)
      · exact (ih hr.2 r hr').elim (Or.inl ∘ Or.inr) Or.inr
  | withAcquire r₀ _ cb _ _ _ hfree _ =>
      intro r hmem
      simp only [heldLocks, userCmd_heldLocks_nil hr, List.mem_singleton] at hmem
      subst hmem
      exact Or.inr ⟨hfree, by simp⟩
  | inLockStep _ ih =>
      intro r hmem
      simp only [heldLocks, List.mem_cons] at hmem ⊢
      rcases hmem with rfl | htail
      · exact Or.inl (Or.inl rfl)
      · exact (ih hr r htail).elim (Or.inl ∘ Or.inr) Or.inr
  | _ => intro r hmem; simp [heldLocks] at hmem

/-- `CStep` never introduces new variables into `modVars`. -/
theorem cstep_modVars_sub {c c' : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
    (h : CStep c s m L c' s' m' L') :
    ∀ x, x ∈ modVars c' → x ∈ modVars c := by
  induction h with
  | seqSkip _ _ _ _ => intro x hx; simp [modVars, hx]
  | seqStep _ ih =>
      intro x hx
      simp only [modVars, List.mem_append] at hx ⊢
      exact hx.elim (Or.inl ∘ ih x) Or.inr
  | iteTrue _ _ _ _ _ _ _ => intro x hx; simp [modVars, hx]
  | iteFalse _ _ _ _ _ _ _ => intro x hx; simp [modVars, hx]
  | whileTrue _ _ _ _ _ _ =>
      intro x hx
      simp only [modVars, List.mem_append] at hx
      exact hx.elim id id
  | parLeft _ ih =>
      intro x hx
      simp only [modVars, List.mem_append] at hx ⊢
      exact hx.elim (Or.inl ∘ ih x) Or.inr
  | parRight _ ih =>
      intro x hx
      simp only [modVars, List.mem_append] at hx ⊢
      exact hx.elim Or.inl (Or.inr ∘ ih x)
  | withAcquire _ _ _ _ _ _ _ _ => intro x hx; exact hx
  | inLockStep _ ih => intro x hx; exact ih x hx
  | _ => intro x hx; simp [modVars] at hx

/-- `CStep` never introduces new variables into `cmdVars`. -/
theorem cstep_cmdVars_sub {c c' : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
    (h : CStep c s m L c' s' m' L') :
    ∀ x, x ∈ cmdVars c' → x ∈ cmdVars c := by
  induction h with
  | seqSkip _ _ _ _ => intro x hx; simp [cmdVars, hx]
  | seqStep _ ih =>
      intro x hx
      simp only [cmdVars, List.mem_append] at hx ⊢
      exact hx.elim (Or.inl ∘ ih x) Or.inr
  | iteTrue _ _ _ _ _ _ _ => intro x hx; simp [cmdVars, hx]
  | iteFalse _ _ _ _ _ _ _ => intro x hx; simp [cmdVars, hx]
  | whileTrue _ _ _ _ _ _ =>
      intro x hx
      simp only [cmdVars, List.mem_append] at hx ⊢
      rcases hx with h₁ | (h₂ | h₃)
      · exact Or.inr h₁
      · exact Or.inl h₂
      · exact Or.inr h₃
  | parLeft _ ih =>
      intro x hx
      simp only [cmdVars, List.mem_append] at hx ⊢
      exact hx.elim (Or.inl ∘ ih x) Or.inr
  | parRight _ ih =>
      intro x hx
      simp only [cmdVars, List.mem_append] at hx ⊢
      exact hx.elim Or.inl (Or.inr ∘ ih x)
  | withAcquire _ _ _ _ _ _ _ _ => intro x hx; exact List.mem_append_right _ hx
  | inLockStep _ ih => intro x hx; exact ih x hx
  | _ => intro x hx; simp [cmdVars] at hx

/-- Commutation of `CStep` with updating an unused variable `x ∉ cmdVars c`. -/
theorem cstep_storeUpdate_unused {c c' : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
    {x : Var} (v : Val) (hx : x ∉ cmdVars c)
    (h : CStep c s m L c' s' m' L') :
    CStep c (storeUpdate s x v) m L c' (storeUpdate s' x v) m' L' := by
  induction h with
  | assign y e s m L =>
      have hxy : x ≠ y := fun heq => hx (by simp [cmdVars, heq])
      have he : x ∉ exprVars e := fun h => hx (by simp [cmdVars, h])
      rw [storeUpdate_comm s (evalExpr e s) v hxy.symm, ← evalExpr_storeUpdate_ne e s v he]
      exact CStep.assign y e (storeUpdate s x v) m L
  | lookup y e s m L val hmem =>
      have hxy : x ≠ y := fun heq => hx (by simp [cmdVars, heq])
      have he : x ∉ exprVars e := fun h => hx (by simp [cmdVars, h])
      rw [storeUpdate_comm s val v hxy.symm]
      exact CStep.lookup y e (storeUpdate s x v) m L val
        (by rw [evalExpr_storeUpdate_ne e s v he]; exact hmem)
  | mutate e₁ e₂ s m L val hmem =>
      have he₁ : x ∉ exprVars e₁ := fun h => hx (by simp [cmdVars, h])
      have he₂ : x ∉ exprVars e₂ := fun h => hx (by simp [cmdVars, h])
      have h1 := evalExpr_storeUpdate_ne e₁ s v he₁
      have h2 := evalExpr_storeUpdate_ne e₂ s v he₂
      rw [← h1, ← h2]
      exact CStep.mutate e₁ e₂ (storeUpdate s x v) m L val (by rw [h1]; exact hmem)
  | alloc y e s m L l hfresh =>
      have hxy : x ≠ y := fun heq => hx (by simp [cmdVars, heq])
      have he : x ∉ exprVars e := fun h => hx (by simp [cmdVars, h])
      rw [storeUpdate_comm s l v hxy.symm, ← evalExpr_storeUpdate_ne e s v he]
      exact CStep.alloc y e (storeUpdate s x v) m L l hfresh
  | dispose e s m L val hmem =>
      have he : x ∉ exprVars e := fun h => hx (by simp [cmdVars, h])
      have h1 := evalExpr_storeUpdate_ne e s v he
      rw [← h1]
      exact CStep.dispose e (storeUpdate s x v) m L val (by rw [h1]; exact hmem)
  | seqSkip c₂ s m L => exact CStep.seqSkip c₂ (storeUpdate s x v) m L
  | seqStep _ ih => exact CStep.seqStep (ih (fun h => hx (by simp [cmdVars, h])))
  | iteTrue b c₁ c₂ s m L hb =>
      have hbx : x ∉ bexprVars b := fun h => hx (by simp [cmdVars, h])
      exact CStep.iteTrue b c₁ c₂ (storeUpdate s x v) m L
        (by rw [evalBExpr_storeUpdate_ne b s v hbx]; exact hb)
  | iteFalse b c₁ c₂ s m L hb =>
      have hbx : x ∉ bexprVars b := fun h => hx (by simp [cmdVars, h])
      exact CStep.iteFalse b c₁ c₂ (storeUpdate s x v) m L
        (by rw [evalBExpr_storeUpdate_ne b s v hbx]; exact hb)
  | whileTrue b c s m L hb =>
      have hbx : x ∉ bexprVars b := fun h => hx (by simp [cmdVars, h])
      exact CStep.whileTrue b c (storeUpdate s x v) m L
        (by rw [evalBExpr_storeUpdate_ne b s v hbx]; exact hb)
  | whileFalse b c s m L hb =>
      have hbx : x ∉ bexprVars b := fun h => hx (by simp [cmdVars, h])
      exact CStep.whileFalse b c (storeUpdate s x v) m L
        (by rw [evalBExpr_storeUpdate_ne b s v hbx]; exact hb)
  | parLeft _ ih => exact CStep.parLeft (ih (fun h => hx (by simp [cmdVars, h])))
  | parRight _ ih => exact CStep.parRight (ih (fun h => hx (by simp [cmdVars, h])))
  | parSkip s m L => exact CStep.parSkip (storeUpdate s x v) m L
  | withAcquire r b c s m L hfree hb =>
      have hbx : x ∉ bexprVars b := fun h => hx (by simp [cmdVars, h])
      exact CStep.withAcquire r b c (storeUpdate s x v) m L hfree
        (by rw [evalBExpr_storeUpdate_ne b s v hbx]; exact hb)
  | inLockStep _ ih => exact CStep.inLockStep (ih hx)
  | inLockRelease r s m L => exact CStep.inLockRelease r (storeUpdate s x v) m L

/-- Inverse store-update lemma: a step from `storeUpdate s x v` with `x ∉ cmdVars c` leaves `x`
    at `v` and corresponds to a step from `s`. -/
theorem cstep_of_storeUpdate_unused {c c' : CCmd} {s s'' : Store} {m m' : Mem}
    {L L' : LockState} {x : Var} (v : Val) (hx : x ∉ cmdVars c)
    (h : CStep c (storeUpdate s x v) m L c' s'' m' L') :
    ∃ s', CStep c s m L c' s' m' L' ∧ s'' = storeUpdate s' x v := by
  have hback := cstep_storeUpdate_unused (s x) hx h
  rw [storeUpdate_overwrite, storeUpdate_same] at hback
  refine ⟨storeUpdate s'' x (s x), hback, ?_⟩
  have hsx : s'' x = v := by
    have hstep_eq : ∀ {c₁ c₂ s₁ s₂ m₁ m₂ L₁ L₂},
        CStep c₁ s₁ m₁ L₁ c₂ s₂ m₂ L₂ → x ∉ cmdVars c₁ → s₂ x = s₁ x := by
      intro c₁ c₂ s₁ s₂ m₁ m₂ L₁ L₂ hs hxc
      induction hs with
      | assign y _ _ _ _ =>
          have hxy : x ≠ y := fun heq => hxc (by simp [cmdVars, heq])
          simp [hxy]
      | lookup y _ _ _ _ _ _ =>
          have hxy : x ≠ y := fun heq => hxc (by simp [cmdVars, heq])
          simp [hxy]
      | alloc y _ _ _ _ _ _ =>
          have hxy : x ≠ y := fun heq => hxc (by simp [cmdVars, heq])
          simp [hxy]
      | seqStep _ ih => exact ih (fun h => hxc (by simp [cmdVars, h]))
      | parLeft _ ih => exact ih (fun h => hxc (by simp [cmdVars, h]))
      | parRight _ ih => exact ih (fun h => hxc (by simp [cmdVars, h]))
      | inLockStep _ ih => exact ih hxc
      | _ => rfl
    rw [hstep_eq h hx, storeUpdate_eq]
  funext y
  by_cases hyx : y = x
  · subst hyx; simp [hsx]
  · simp [hyx]

/-- Exact consistency between runtime lock state `L` and the held locks of a top-level command `c`. -/
def LockStateExact (L : LockState) (c : CCmd) : Prop :=
  (heldLocks c).Nodup ∧ ∀ r, L r = true ↔ r ∈ heldLocks c

/-- `CStep` preserves exact lock-state consistency (`LockStateExact L c`) on `RuntimeCmd`s. -/
theorem cstep_preserves_lockStateExact {c c' : CCmd} {s s' : Store} {m m' : Mem}
    {L L' : LockState} (hrun : RuntimeCmd c) (hex : LockStateExact L c)
    (h : CStep c s m L c' s' m' L') :
    LockStateExact L' c' := by
  suffices hsub : ∀ {d d' sd sd' md md' Ld Ld'},
      RuntimeCmd d →
      (heldLocks d).Nodup →
      (∀ r, r ∈ heldLocks d → Ld r = true) →
      CStep d sd md Ld d' sd' md' Ld' →
      (heldLocks d').Nodup ∧
      (∀ r, r ∈ heldLocks d' → Ld' r = true) ∧
      (∀ r, Ld' r = true ↔ (Ld r = true ∧ r ∉ heldLocks d) ∨ r ∈ heldLocks d') by
    rcases hsub hrun hex.1 (fun r hr => (hex.2 r).mpr hr) h with ⟨hnd', _, hiff⟩
    refine ⟨hnd', fun r => ?_⟩
    rw [hiff r]
    constructor
    · rintro (⟨hLr, hnot⟩ | hmem)
      · exact False.elim (hnot ((hex.2 r).mp hLr))
      · exact hmem
    · exact Or.inr
  intro d d' sd sd' md md' Ld Ld' hrd hnd hsubd hstep
  induction hstep with
  | seqSkip c₂ _ _ _ =>
      have hnil : heldLocks c₂ = [] := userCmd_heldLocks_nil hrd.2
      refine ⟨by rw [hnil]; exact List.nodup_nil, by simp [hnil], fun r => by simp [heldLocks, hnil]⟩
  | seqStep _ ih => exact ih hrd.1 hnd hsubd
  | iteTrue _ c₁ _ _ _ _ _ =>
      have hnil : heldLocks c₁ = [] := userCmd_heldLocks_nil hrd.1
      refine ⟨by rw [hnil]; exact List.nodup_nil, by simp [hnil], fun r => by simp [heldLocks, hnil]⟩
  | iteFalse _ _ c₂ _ _ _ _ =>
      have hnil : heldLocks c₂ = [] := userCmd_heldLocks_nil hrd.2
      refine ⟨by rw [hnil]; exact List.nodup_nil, by simp [hnil], fun r => by simp [heldLocks, hnil]⟩
  | whileTrue _ cb _ _ _ _ =>
      have hnil : heldLocks cb = [] := userCmd_heldLocks_nil hrd
      refine ⟨by simp [heldLocks, hnil], by simp [heldLocks, hnil], fun r => by simp [heldLocks, hnil]⟩
  | @parLeft c₁ c₁' c₂ _ _ _ _ _ L₁' hs ih =>
      rw [heldLocks, List.nodup_append] at hnd
      rcases hnd with ⟨hndL, hndR, hdisj⟩
      rcases ih hrd.1 hndL (fun r hr => hsubd r (by simp [heldLocks, hr])) with
        ⟨hndL', hsubL', hiffL⟩
      have hdisj' : ∀ a ∈ heldLocks c₁', ∀ b ∈ heldLocks c₂, a ≠ b := by
        intro a ha b hb heq
        subst heq
        rcases cstep_heldLocks_new hrd.1 hs a ha with haL | ⟨hfalse, _⟩
        · exact hdisj a haL a hb rfl
        · have htrue := hsubd a (by simp [heldLocks, hb])
          rw [hfalse] at htrue; exact Bool.false_ne_true htrue
      have hsubR' : ∀ r, r ∈ heldLocks c₂ → L₁' r = true := fun r hr =>
        cstep_preserves_other_locks (hsubd r (by simp [heldLocks, hr]))
          (fun hL => hdisj r hL r hr rfl) hs
      refine ⟨by rw [heldLocks, List.nodup_append]; exact ⟨hndL', hndR, hdisj'⟩, ?_, ?_⟩
      · intro r hr
        simp only [heldLocks, List.mem_append] at hr
        exact hr.elim (hsubL' r) (hsubR' r)
      · intro r
        rw [hiffL r]
        simp only [heldLocks, List.mem_append, not_or]
        constructor
        · rintro (⟨hL, hnotL⟩ | hL')
          · by_cases hR : r ∈ heldLocks c₂
            · exact Or.inr (Or.inr hR)
            · exact Or.inl ⟨hL, hnotL, hR⟩
          · exact Or.inr (Or.inl hL')
        · rintro (⟨hL, hnotL, _⟩ | (hL' | hR))
          · exact Or.inl ⟨hL, hnotL⟩
          · exact Or.inr hL'
          · exact Or.inl ⟨hsubd r (by simp [heldLocks, hR]), fun hL => hdisj r hL r hR rfl⟩
  | @parRight c₁ c₂ c₂' _ _ _ _ _ L₁' hs ih =>
      rw [heldLocks, List.nodup_append] at hnd
      rcases hnd with ⟨hndL, hndR, hdisj⟩
      rcases ih hrd.2 hndR (fun r hr => hsubd r (by simp [heldLocks, hr])) with
        ⟨hndR', hsubR', hiffR⟩
      have hdisj' : ∀ a ∈ heldLocks c₁, ∀ b ∈ heldLocks c₂', a ≠ b := by
        intro a ha b hb heq
        subst heq
        rcases cstep_heldLocks_new hrd.2 hs a hb with haR | ⟨hfalse, _⟩
        · exact hdisj a ha a haR rfl
        · have htrue := hsubd a (by simp [heldLocks, ha])
          rw [hfalse] at htrue; exact Bool.false_ne_true htrue
      have hsubL' : ∀ r, r ∈ heldLocks c₁ → L₁' r = true := fun r hr =>
        cstep_preserves_other_locks (hsubd r (by simp [heldLocks, hr]))
          (fun hR => hdisj r hr r hR rfl) hs
      refine ⟨by rw [heldLocks, List.nodup_append]; exact ⟨hndL, hndR', hdisj'⟩, ?_, ?_⟩
      · intro r hr
        simp only [heldLocks, List.mem_append] at hr
        exact hr.elim (hsubL' r) (hsubR' r)
      · intro r
        rw [hiffR r]
        simp only [heldLocks, List.mem_append, not_or]
        constructor
        · rintro (⟨hL, hnotR⟩ | hR')
          · by_cases hLmem : r ∈ heldLocks c₁
            · exact Or.inr (Or.inl hLmem)
            · exact Or.inl ⟨hL, hLmem, hnotR⟩
          · exact Or.inr (Or.inr hR')
        · rintro (⟨hL, _, hnotR⟩ | (hLmem | hR'))
          · exact Or.inl ⟨hL, hnotR⟩
          · exact Or.inl ⟨hsubd r (by simp [heldLocks, hLmem]), fun hR => hdisj r hLmem r hR rfl⟩
          · exact Or.inr hR'
  | withAcquire r₀ _ cb _ _ _ _ _ =>
      have hnil : heldLocks cb = [] := userCmd_heldLocks_nil hrd
      refine ⟨by simp [heldLocks, hnil], ?_, ?_⟩
      · intro r hr
        simp only [heldLocks, hnil, List.mem_singleton] at hr
        subst hr; simp
      · intro r
        by_cases heq : r = r₀
        · subst heq; simp [heldLocks, hnil]
        · simp [heldLocks, hnil, heq]
  | @inLockStep r₀ cb cb' _ _ _ _ _ L₁' hs ih =>
      change RuntimeCmd cb at hrd
      rw [heldLocks, List.nodup_cons] at hnd
      rcases hnd with ⟨hrnot, hndb⟩
      rcases ih hrd hndb (fun r hr => hsubd r (by simp [heldLocks, hr])) with
        ⟨hndb', hsubb', hiffb⟩
      have hrnot' : r₀ ∉ heldLocks cb' := by
        intro hmem
        rcases cstep_heldLocks_new hrd hs r₀ hmem with hprev | ⟨hfalse, _⟩
        · exact hrnot hprev
        · have htrue := hsubd r₀ (by simp [heldLocks])
          rw [hfalse] at htrue; exact Bool.false_ne_true htrue
      have hrtrue' : L₁' r₀ = true :=
        cstep_preserves_other_locks (hsubd r₀ (by simp [heldLocks])) hrnot hs
      refine ⟨by rw [heldLocks, List.nodup_cons]; exact ⟨hrnot', hndb'⟩, ?_, ?_⟩
      · intro r hr
        simp only [heldLocks, List.mem_cons] at hr
        rcases hr with rfl | htail
        · exact hrtrue'
        · exact hsubb' r htail
      · intro r
        rw [hiffb r]
        simp only [heldLocks, List.mem_cons, not_or]
        constructor
        · rintro (⟨hL, hnotb⟩ | hb')
          · by_cases heq : r = r₀
            · exact Or.inr (Or.inl heq)
            · exact Or.inl ⟨hL, heq, hnotb⟩
          · exact Or.inr (Or.inr hb')
        · rintro (⟨hL, _, hnotb⟩ | (heq | hb'))
          · exact Or.inl ⟨hL, hnotb⟩
          · subst heq
            exact Or.inl ⟨hsubd r (by simp [heldLocks]), hrnot⟩
          · exact Or.inr hb'
  | inLockRelease r₀ _ _ _ =>
      refine ⟨List.nodup_nil, by simp [heldLocks], ?_⟩
      intro r
      by_cases heq : r = r₀
      · subst heq; simp [heldLocks]
      · simp [heldLocks, heq]
  | _ =>
      refine ⟨List.nodup_nil, by simp [heldLocks], fun r => by simp [heldLocks]⟩

/-! ## Section 3: Resource-Invariant Environments (`LockEnv`) and Variable Scoping -/

/-- A static resource-invariant environment `Γ` declaring a duplicate-free list of locks, each
    with its resource invariant `inv r` and disjoint owned variables `owned r`. -/
structure LockEnv where
  -- Static list of declared lock identifiers.
  locks : List LockId
  -- No duplicate lock identifiers.
  locks_nodup : locks.Nodup
  -- Resource invariant assertion protected by each lock.
  inv : LockId → SAssn
  -- Variables exclusively protected by each lock.
  owned : LockId → List Var
  -- Distinct locks protect disjoint variable sets.
  owned_disjoint : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ x, x ∈ owned r₁ → x ∉ owned r₂
  -- Each lock's invariant only depends on variables owned by that lock.
  inv_closed : ∀ r ∈ locks, ∀ x, x ∉ owned r → IndepVar (inv r) x

/-- Empty lock environment with no locks (for lock-free concurrent programs). -/
def emptyLockEnv : LockEnv where
  locks := []
  locks_nodup := List.nodup_nil
  inv := fun _ => assnEmp
  owned := fun _ => []
  owned_disjoint := fun _ _ _ _ hx => False.elim (List.not_mem_nil hx)
  inv_closed := fun _ hr => False.elim (List.not_mem_nil hr)

/-- A lock environment is precise when every declared lock invariant is a `Precise` assertion. -/
def PreciseLockEnv (Γ : LockEnv) : Prop :=
  ∀ r ∈ Γ.locks, Precise (Γ.inv r)

/-- The list of declared locks currently free (`L r = false`) in lock state `L`. -/
def freeLocks (Γ : LockEnv) (L : LockState) : List LockId :=
  Γ.locks.filter (fun r => !(L r))

/-- Membership characterization for `freeLocks Γ L`. -/
theorem mem_freeLocks {Γ : LockEnv} {L : LockState} {r : LockId} :
    r ∈ freeLocks Γ L ↔ r ∈ Γ.locks ∧ L r = false := by
  simp [freeLocks]

/-- `freeLocks Γ L` has no duplicate entries. -/
theorem freeLocks_nodup (Γ : LockEnv) (L : LockState) : (freeLocks Γ L).Nodup :=
  Γ.locks_nodup.filter _

/-- When all locks are free (`lockFreeAll`), `freeLocks Γ lockFreeAll = Γ.locks`. -/
theorem freeLocks_lockFreeAll (Γ : LockEnv) : freeLocks Γ lockFreeAll = Γ.locks := by
  simp [freeLocks, lockFreeAll]

/-- Acquiring a free lock `r ∈ Γ.locks` removes `r` from `freeLocks Γ L` (up to permutation). -/
theorem freeLocks_acquire_perm {Γ : LockEnv} {L : LockState} {r : LockId}
    (hr : r ∈ Γ.locks) (hfree : L r = false) :
    (freeLocks Γ L).Perm (r :: freeLocks Γ (lockSet L r true)) := by
  have hnd₁ : (freeLocks Γ L).Nodup := freeLocks_nodup Γ L
  have hnd₂ : (r :: freeLocks Γ (lockSet L r true)).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, freeLocks_nodup Γ _⟩
    simp [mem_freeLocks]
  rw [List.perm_ext_iff_of_nodup hnd₁ hnd₂]
  intro r'
  by_cases heq : r' = r
  · subst heq; simp [mem_freeLocks, hr, hfree]
  · simp [mem_freeLocks, heq]

/-- Releasing a held lock `r ∈ Γ.locks` restores `r` to `freeLocks Γ L` (up to permutation). -/
theorem freeLocks_release_perm {Γ : LockEnv} {L : LockState} {r : LockId}
    (hr : r ∈ Γ.locks) (hheld : L r = true) :
    (freeLocks Γ (lockSet L r false)).Perm (r :: freeLocks Γ L) := by
  have hnd₁ : (freeLocks Γ (lockSet L r false)).Nodup := freeLocks_nodup Γ _
  have hnd₂ : (r :: freeLocks Γ L).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, freeLocks_nodup Γ L⟩
    simp [mem_freeLocks, hheld]
  rw [List.perm_ext_iff_of_nodup hnd₁ hnd₂]
  intro r'
  by_cases heq : r' = r
  · subst heq; simp [mem_freeLocks, hr]
  · simp [mem_freeLocks, heq]

/-- A variable `x` is owned by some declared lock `r ∈ Γ.locks` not in the held-lock list `H`. -/
def IsUnheldOwned (Γ : LockEnv) (H : List LockId) (x : Var) : Prop :=
  ∃ r ∈ Γ.locks, r ∉ H ∧ x ∈ Γ.owned r

/-- Explicit finite list enumerating all variables owned by locks outside `H`. -/
def unheldOwnedList (Γ : LockEnv) (H : List LockId) : List Var :=
  (Γ.locks.filter (fun r => decide (r ∉ H))).flatMap Γ.owned

/-- Membership in `unheldOwnedList Γ H` coincides with `IsUnheldOwned Γ H`. -/
theorem mem_unheldOwnedList {Γ : LockEnv} {H : List LockId} {x : Var} :
    x ∈ unheldOwnedList Γ H ↔ IsUnheldOwned Γ H x := by
  simp only [unheldOwnedList, IsUnheldOwned, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨r, ⟨hr, hrH⟩, hx⟩ => ⟨r, hr, hrH, hx⟩, fun ⟨r, hr, hrH, hx⟩ => ⟨r, ⟨hr, hrH⟩, hx⟩⟩

/-- Monotonicity of `IsUnheldOwned` under shrinking the held-lock set. -/
theorem isUnheldOwned_mono {Γ : LockEnv} {H₁ H₂ : List LockId} {x : Var}
    (hsub : ∀ r, r ∈ H₁ → r ∈ H₂) (h : IsUnheldOwned Γ H₂ x) :
    IsUnheldOwned Γ H₁ x := by
  rcases h with ⟨r, hr, hr₂, hx⟩
  exact ⟨r, hr, fun hr₁ => hr₂ (hsub r hr₁), hx⟩

/-- An assertion `P` is closed with respect to unheld locks `H` iff it is independent of every
    variable owned by a lock outside `H`. -/
def AssnClosed (Γ : LockEnv) (H : List LockId) (P : SAssn) : Prop :=
  ∀ x, IsUnheldOwned Γ H x → IndepVar P x

/-- An expression `e` is closed with respect to unheld locks `H` iff none of its variables are
    owned by an unheld lock. -/
def ExprClosed (Γ : LockEnv) (H : List LockId) (e : Expr) : Prop :=
  ∀ x ∈ exprVars e, ¬ IsUnheldOwned Γ H x

/-- A Boolean expression `b` is closed with respect to unheld locks `H`. -/
def BExprClosed (Γ : LockEnv) (H : List LockId) (b : BExpr) : Prop :=
  ∀ x ∈ bexprVars b, ¬ IsUnheldOwned Γ H x

/-- `AssnClosed` is monotone under growing the held-lock list `H`. -/
theorem assnClosed_mono {Γ : LockEnv} {H₁ H₂ : List LockId} {P : SAssn}
    (hsub : ∀ r, r ∈ H₁ → r ∈ H₂) (hP : AssnClosed Γ H₁ P) : AssnClosed Γ H₂ P :=
  fun x hx => hP x (isUnheldOwned_mono hsub hx)

/-- `assnEmp` is closed under any held-lock list `H`. -/
theorem assnClosed_emp (Γ : LockEnv) (H : List LockId) : AssnClosed Γ H assnEmp :=
  fun x _ => indepVar_emp x

/-- `ptsTo π e₁ e₂` is closed when both `e₁` and `e₂` are closed. -/
theorem assnClosed_ptsTo {Γ : LockEnv} {H : List LockId} {π : Perm} {e₁ e₂ : Expr}
    (h₁ : ExprClosed Γ H e₁) (h₂ : ExprClosed Γ H e₂) :
    AssnClosed Γ H (ptsTo π e₁ e₂) :=
  fun x hx => indepVar_ptsTo (fun hm => h₁ x hm hx) (fun hm => h₂ x hm hx)

/-- `assnBool b` is closed when `b` is closed. -/
theorem assnClosed_bool {Γ : LockEnv} {H : List LockId} {b : BExpr}
    (hb : BExprClosed Γ H b) : AssnClosed Γ H (assnBool b) :=
  fun x hx => indepVar_bool (fun hm => hb x hm hx)

/-- `sepConj` preserves `AssnClosed`. -/
theorem assnClosed_sepConj {Γ : LockEnv} {H : List LockId} {P Q : SAssn}
    (hP : AssnClosed Γ H P) (hQ : AssnClosed Γ H Q) : AssnClosed Γ H (sepConj P Q) :=
  fun x hx => indepVar_sepConj (hP x hx) (hQ x hx)

/-- `assnAnd` preserves `AssnClosed`. -/
theorem assnClosed_and {Γ : LockEnv} {H : List LockId} {P Q : SAssn}
    (hP : AssnClosed Γ H P) (hQ : AssnClosed Γ H Q) : AssnClosed Γ H (assnAnd P Q) :=
  fun x hx => indepVar_and (hP x hx) (hQ x hx)

/-- `assnOr` preserves `AssnClosed`. -/
theorem assnClosed_or {Γ : LockEnv} {H : List LockId} {P Q : SAssn}
    (hP : AssnClosed Γ H P) (hQ : AssnClosed Γ H Q) : AssnClosed Γ H (assnOr P Q) :=
  fun x hx => indepVar_or (hP x hx) (hQ x hx)

/-- `assnExists` preserves `AssnClosed`. -/
theorem assnClosed_exists {α : Type} {Γ : LockEnv} {H : List LockId} {P : α → SAssn}
    (hP : ∀ a, AssnClosed Γ H (P a)) : AssnClosed Γ H (assnExists P) :=
  fun x hx => indepVar_exists (fun a => hP a x hx)

/-- `Γ.inv r` is closed with respect to `r :: H` for every `r ∈ Γ.locks`. -/
theorem assnClosed_lockInv {Γ : LockEnv} {H : List LockId} {r : LockId} (hr : r ∈ Γ.locks) :
    AssnClosed Γ (r :: H) (Γ.inv r) := by
  intro x ⟨r', _, hr'H, hx⟩
  have hne : r' ≠ r := fun heq => hr'H (by simp [heq])
  have hnot : x ∉ Γ.owned r := Γ.owned_disjoint r' r hne x hx
  exact Γ.inv_closed r hr x hnot

/-- `assnSubst P y e` is closed when `P` is closed and `e` is closed. -/
theorem assnClosed_subst {Γ : LockEnv} {H : List LockId} {P : SAssn} {y : Var} {e : Expr}
    (hP : AssnClosed Γ H P) (he : ExprClosed Γ H e) :
    AssnClosed Γ H (assnSubst P y e) := by
  intro x hx
  by_cases hxy : x = y
  · subst hxy; exact indepVar_subst_eq (fun hm => he x hm hx)
  · exact indepVar_subst_ne hxy (hP x hx) (fun hm => he x hm hx)

/-- Well-scopedness of commands with respect to lock-owned variables: a variable owned by lock `r`
    is accessed only when `r` is already in the held-lock scope `H` (or inside `withLock r`). -/
def WellScoped (Γ : LockEnv) (H : List LockId) : CCmd → Prop
  | .skip => True
  | .assign x e => ¬ IsUnheldOwned Γ H x ∧ ExprClosed Γ H e
  | .lookup x e => ¬ IsUnheldOwned Γ H x ∧ ExprClosed Γ H e
  | .mutate e₁ e₂ => ExprClosed Γ H e₁ ∧ ExprClosed Γ H e₂
  | .alloc x e => ¬ IsUnheldOwned Γ H x ∧ ExprClosed Γ H e
  | .dispose e => ExprClosed Γ H e
  | .seq c₁ c₂ => WellScoped Γ H c₁ ∧ WellScoped Γ H c₂
  | .ite b c₁ c₂ => BExprClosed Γ H b ∧ WellScoped Γ H c₁ ∧ WellScoped Γ H c₂
  | .whileDo b c => BExprClosed Γ H b ∧ WellScoped Γ H c
  | .par c₁ c₂ => WellScoped Γ H c₁ ∧ WellScoped Γ H c₂
  | .withLock r b c => r ∈ Γ.locks ∧ r ∉ H ∧ BExprClosed Γ (r :: H) b ∧ WellScoped Γ (r :: H) c
  | .inLock r c => r ∈ Γ.locks ∧ r ∉ H ∧ WellScoped Γ (r :: H) c

/-- `CStep` preserves `WellScoped Γ H`. -/
theorem cstep_preserves_wellScoped {Γ : LockEnv} {H : List LockId}
    {c c' : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
    (hw : WellScoped Γ H c) (h : CStep c s m L c' s' m' L') :
    WellScoped Γ H c' := by
  induction h generalizing H with
  | seqSkip _ _ _ _ => exact hw.2
  | seqStep _ ih => exact ⟨ih hw.1, hw.2⟩
  | iteTrue _ _ _ _ _ _ _ => exact hw.2.1
  | iteFalse _ _ _ _ _ _ _ => exact hw.2.2
  | whileTrue _ _ _ _ _ _ => exact ⟨hw.2, hw⟩
  | parLeft _ ih => exact ⟨ih hw.1, hw.2⟩
  | parRight _ ih => exact ⟨hw.1, ih hw.2⟩
  | withAcquire _ _ _ _ _ _ _ _ => exact ⟨hw.1, hw.2.1, hw.2.2.2⟩
  | inLockStep _ ih => exact ⟨hw.1, hw.2.1, ih hw.2.2⟩
  | _ => trivial

/-- Every single step of a well-scoped command either leaves the store unchanged or updates a
    single variable `x ∈ modVars c` that is NOT owned by any lock outside `H ++ heldLocks c`. -/
theorem cstep_store_change {Γ : LockEnv} {H : List LockId}
    {c c' : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
    (hw : WellScoped Γ H c) (h : CStep c s m L c' s' m' L') :
    s' = s ∨ ∃ x v, x ∈ modVars c ∧ s' = storeUpdate s x v ∧
      ¬ IsUnheldOwned Γ (H ++ heldLocks c) x := by
  induction h generalizing H with
  | assign x e s _ _ =>
      refine Or.inr ⟨x, evalExpr e s, by simp [modVars], rfl, ?_⟩
      simpa [heldLocks] using hw.1
  | lookup x e s _ _ v _ =>
      refine Or.inr ⟨x, v, by simp [modVars], rfl, ?_⟩
      simpa [heldLocks] using hw.1
  | alloc x e s _ _ l _ =>
      refine Or.inr ⟨x, l, by simp [modVars], rfl, ?_⟩
      simpa [heldLocks] using hw.1
  | seqStep _ ih =>
      rcases ih hw.1 with rfl | ⟨x, v, hx, rfl, hown⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨x, v, by simp [modVars, hx], rfl, hown⟩
  | parLeft _ ih =>
      rcases ih hw.1 with rfl | ⟨x, v, hx, rfl, hown⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨x, v, by simp [modVars, hx], rfl, fun hbad => hown ?_⟩
        exact isUnheldOwned_mono (fun r hr => by
          simp only [heldLocks, List.mem_append] at hr ⊢
          rcases hr with hrH | hrc₁
          · exact Or.inl hrH
          · exact Or.inr (Or.inl hrc₁)) hbad
  | parRight _ ih =>
      rcases ih hw.2 with rfl | ⟨x, v, hx, rfl, hown⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨x, v, by simp [modVars, hx], rfl, fun hbad => hown ?_⟩
        exact isUnheldOwned_mono (fun r hr => by
          simp only [heldLocks, List.mem_append] at hr ⊢
          rcases hr with hrH | hrc₂
          · exact Or.inl hrH
          · exact Or.inr (Or.inr hrc₂)) hbad
  | inLockStep _ ih =>
      rcases ih hw.2.2 with rfl | ⟨x, v, hx, rfl, hown⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨x, v, hx, rfl, fun hbad => hown ?_⟩
        exact isUnheldOwned_mono (fun r' hr' => by
          simp only [heldLocks, List.mem_append, List.mem_cons] at hr' ⊢
          rcases hr' with (rfl | hrH) | hrc
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hrH
          · exact Or.inr (Or.inr hrc)) hbad
  | _ => exact Or.inl rfl

/-! ## Section 4: Vafeiadis Step-Indexed Operational Safety (`Safe`) -/

/-- Environment store compatibility: `s_env` agrees with `s` on every variable not owned by an
    unheld lock outside `H ++ heldLocks c`. -/
def StoreEnvCompat (Γ : LockEnv) (H : List LockId) (c : CCmd) (s s_env : Store) : Prop :=
  ∀ x, ¬ IsUnheldOwned Γ (H ++ heldLocks c) x → s_env x = s x

/-- `StoreEnvCompat` is reflexive. -/
theorem storeEnvCompat_refl (Γ : LockEnv) (H : List LockId) (c : CCmd) (s : Store) :
    StoreEnvCompat Γ H c s s :=
  fun _ _ => rfl

/-- `StoreEnvCompat` is transitive. -/
theorem storeEnvCompat_trans {Γ : LockEnv} {H : List LockId} {c : CCmd} {s₁ s₂ s₃ : Store}
    (h₁ : StoreEnvCompat Γ H c s₁ s₂) (h₂ : StoreEnvCompat Γ H c s₂ s₃) :
    StoreEnvCompat Γ H c s₁ s₃ :=
  fun x hx => (h₂ x hx).trans (h₁ x hx)

/-- If `P` is `AssnClosed Γ (H ++ heldLocks c)` and `StoreEnvCompat Γ H c s s_env`, then
    `P s h ↔ P s_env h`. -/
theorem assnClosed_storeEnvCompat {Γ : LockEnv} {H : List LockId} {c : CCmd} {P : SAssn}
    {s s_env : Store} (hP : AssnClosed Γ (H ++ heldLocks c) P)
    (hcompat : StoreEnvCompat Γ H c s s_env) (h : PHeap) :
    P s h ↔ P s_env h := by
  apply indepVars_agreeOutside (xs := unheldOwnedList Γ (H ++ heldLocks c))
  · intro x hx
    exact hP x (mem_unheldOwnedList.mp hx)
  · intro x hx
    exact (hcompat x (fun hown => hx (mem_unheldOwnedList.mpr hown))).symm

/-- Lock-state consistency for a command `c` executing within enclosing locks `H`:
    no lock is held twice, and every lock in `H ++ heldLocks c` is marked `true` in `L`. -/
def LockConsistent (L : LockState) (H : List LockId) (c : CCmd) : Prop :=
  (H ++ heldLocks c).Nodup ∧ ∀ r, r ∈ H ++ heldLocks c → L r = true

/-- Vafeiadis-style step-indexed operational safety predicate `Safe n Γ H c s h Q`.
    Guarantees across `n` steps, under all environment perturbations to unheld lock-owned variables,
    all compatible lock-pool heaps `h_J`, and all frame heaps `h_F`:
    (1) postcondition `Q` on `skip`, (2) zero data races, (3) immediate read/write permission
    ownership, and (4) lock-pool & frame-preserving step preservation with deterministic
    `SyncPHeap`. -/
def Safe : Nat → LockEnv → List LockId → CCmd → Store → PHeap → SAssn → Prop
  | 0, _, _, _, _, _, _ => True
  | n + 1, Γ, H, c, s, h, Q =>
      ∀ s_env, StoreEnvCompat Γ H c s s_env →
        (c = CCmd.skip → Q s_env h) ∧
        (¬ HasRace c s_env) ∧
        (∀ l, l ∈ readLocs c s_env → ∃ π v, h.map l = some (π, v)) ∧
        (∀ l, l ∈ writeLocs c s_env → ∃ v, h.map l = some (Perm.full, v)) ∧
        (∀ (L : LockState) (h_J h_hj h_F h_tot : PHeap)
           (c' : CCmd) (s' : Store) (m' : Mem) (L' : LockState),
           LockConsistent L H c →
           iterSep (freeLocks Γ L) Γ.inv s_env h_J →
           HeapAdd h h_J h_hj →
           HeapAdd h_hj h_F h_tot →
           CStep c s_env h_tot.erasePerm L c' s' m' L' →
           ∃ h' h_J' h_hj' h_tot',
             HeapAdd h' h_J' h_hj' ∧
             HeapAdd h_hj' h_F h_tot' ∧
             h_tot'.erasePerm = m' ∧
             SyncPHeap h_hj h_hj' h_tot.erasePerm m' ∧
             iterSep (freeLocks Γ L') Γ.inv s' h_J' ∧
             Safe n Γ H c' s' h' Q)

/-- Downward monotonicity of `Safe` by one step. -/
theorem safe_mono {Γ : LockEnv} {H : List LockId} {Q : SAssn} :
    ∀ {n : Nat} {c : CCmd} {s : Store} {h : PHeap},
      Safe (n + 1) Γ H c s h Q → Safe n Γ H c s h Q := by
  intro n
  induction n with
  | zero => intro _ _ _ _; trivial
  | succ k ih =>
      intro c s h hsafe s_env hcompat
      rcases hsafe s_env hcompat with ⟨hskip, hnorace, hread, hwrite, hstep⟩
      refine ⟨hskip, hnorace, hread, hwrite,
        fun L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst => ?_⟩
      rcases hstep L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst with
        ⟨h', h_J', h_hj', h_tot', ha1, ha2, hm', hsync, hJ', hsafe'⟩
      exact ⟨h', h_J', h_hj', h_tot', ha1, ha2, hm', hsync, hJ', ih hsafe'⟩

/-- Downward monotonicity of `Safe` for any `m ≤ n`. -/
theorem safe_mono_le {Γ : LockEnv} {H : List LockId} {Q : SAssn} {m n : Nat}
    {c : CCmd} {s : Store} {h : PHeap} (hle : m ≤ n) (hsafe : Safe n Γ H c s h Q) :
    Safe m Γ H c s h Q := by
  induction hle with
  | refl => exact hsafe
  | step _ ih => exact ih (safe_mono hsafe)

/-- Invariance of `Safe` under compatible environment store changes. -/
theorem safe_storeEnvCompat {Γ : LockEnv} {H : List LockId} {n : Nat} {c : CCmd}
    {s₁ s₂ : Store} {h : PHeap} {Q : SAssn}
    (hcompat : StoreEnvCompat Γ H c s₁ s₂) (hsafe : Safe n Γ H c s₁ h Q) :
    Safe n Γ H c s₂ h Q := by
  cases n with
  | zero => trivial
  | succ _ =>
      intro s_env hcompat'
      exact hsafe s_env (storeEnvCompat_trans hcompat hcompat')

/-- Postcondition weakening for `Safe`. -/
theorem safe_conseq {Γ : LockEnv} {H : List LockId} {Q Q' : SAssn}
    (hQ : assnEntails Q Q') :
    ∀ {n : Nat} {c : CCmd} {s : Store} {h : PHeap},
      Safe n Γ H c s h Q → Safe n Γ H c s h Q' := by
  intro n
  induction n with
  | zero => intro _ _ _ _; trivial
  | succ _ ih =>
      intro c s h hsafe s_env hcompat
      rcases hsafe s_env hcompat with ⟨hskip, hnorace, hread, hwrite, hstep⟩
      refine ⟨fun hc => hQ s_env h (hskip hc), hnorace, hread, hwrite,
        fun L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst => ?_⟩
      rcases hstep L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst with
        ⟨h', h_J', h_hj', h_tot', ha1, ha2, hm', hsync, hJ', hsafe'⟩
      exact ⟨h', h_J', h_hj', h_tot', ha1, ha2, hm', hsync, hJ', ih hsafe'⟩

/-- Safety of `skip` under an `AssnClosed Γ H` postcondition `P`. -/
theorem safe_skip {Γ : LockEnv} {H : List LockId} {P : SAssn}
    (hP : AssnClosed Γ H P) {n : Nat} {s : Store} {h : PHeap} (hp : P s h) :
    Safe n Γ H .skip s h P := by
  cases n with
  | zero => trivial
  | succ _ =>
      intro s_env hcompat
      refine ⟨fun _ => ?_, id, fun _ hl => by simp [readLocs] at hl,
        fun _ hl => by simp [writeLocs] at hl,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ hst => nomatch hst⟩
      exact (assnClosed_storeEnvCompat (c := .skip) (by simpa [heldLocks] using hP) hcompat h).mp hp

/-- Helper: updating a variable `x` not owned by any unheld lock preserves `iterSep (freeLocks Γ L)`. -/
theorem iterSep_freeLocks_storeUpdate {Γ : LockEnv} {H : List LockId} {L : LockState}
    {x : Var} (v : Val) (hx : ¬ IsUnheldOwned Γ H x) (hH : ∀ r ∈ H, L r = true) :
    ∀ s h_J, iterSep (freeLocks Γ L) Γ.inv s h_J ↔
      iterSep (freeLocks Γ L) Γ.inv (storeUpdate s x v) h_J := by
  intro s h_J
  have hind : IndepVar (iterSep (freeLocks Γ L) Γ.inv) x := by
    apply indepVar_iterSep
    intro r hr
    rw [mem_freeLocks] at hr
    have hrH : r ∉ H := fun hmem => by
      have ht := hH r hmem
      rw [hr.2] at ht; exact Bool.false_ne_true ht
    have hxnot : x ∉ Γ.owned r := fun hown => hx ⟨r, hr.1, hrH, hown⟩
    exact Γ.inv_closed r hr.1 x hxnot
  exact (hind s v h_J).symm

/-- Safety of variable assignment `x := e`. -/
theorem safe_assign {Γ : LockEnv} {H : List LockId} {P : SAssn} {x : Var} {e : Expr}
    (hx : ¬ IsUnheldOwned Γ H x) (he : ExprClosed Γ H e) (hP : AssnClosed Γ H P)
    {n : Nat} {s : Store} {h : PHeap} (hp : assnSubst P x e s h) :
    Safe n Γ H (.assign x e) s h P := by
  cases n with
  | zero => trivial
  | succ _ =>
      intro s_env hcompat
      have hp_env : assnSubst P x e s_env h :=
        (assnClosed_storeEnvCompat (c := .assign x e)
          (by simpa [heldLocks] using assnClosed_subst hP he) hcompat h).mp hp
      refine ⟨(fun hc => nomatch hc), id, fun _ hl => by simp [readLocs] at hl,
        fun _ hl => by simp [writeLocs] at hl,
        fun L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst => ?_⟩
      cases hst
      have hH : ∀ r ∈ H, L r = true := fun r hr => hL.2 r (by simp [hr])
      refine ⟨h, h_J, h_hj, h_tot, h1, h2, rfl, syncPHeap_refl h_hj _, ?_, ?_⟩
      · exact (iterSep_freeLocks_storeUpdate (evalExpr e s_env) hx hH s_env h_J).mp hJ
      · exact safe_skip hP hp_env

/-- Safety of fractional-permission heap lookup `x := [e]`. -/
theorem safe_lookup {Γ : LockEnv} {H : List LockId} {x : Var} {e : Expr} {π : Perm} {v : Val}
    (hx : ¬ IsUnheldOwned Γ H x) (he : ExprClosed Γ H e) (hno : x ∉ exprVars e)
    {n : Nat} {s : Store} {h : PHeap} (hp : ptsTo π e (Expr.lit v) s h) :
    Safe n Γ H (.lookup x e) s h
      (assnAnd (ptsTo π e (Expr.lit v)) (assnProp (fun s' => s' x = v))) := by
  have he_lit : ExprClosed Γ H (Expr.lit v) := fun _ hm => by simp [exprVars] at hm
  have hPcl : AssnClosed Γ H (ptsTo π e (Expr.lit v)) := assnClosed_ptsTo he he_lit
  have hQcl : AssnClosed Γ H
      (assnAnd (ptsTo π e (Expr.lit v)) (assnProp (fun s' => s' x = v))) := by
    apply assnClosed_and hPcl
    intro y hy
    have hyx : y ≠ x := fun heq => hx (heq ▸ hy)
    exact indepVar_prop (fun _ _ => by simp [hyx.symm])
  cases n with
  | zero => trivial
  | succ _ =>
      intro s_env hcompat
      have hp_env : ptsTo π e (Expr.lit v) s_env h :=
        (assnClosed_storeEnvCompat (c := .lookup x e) (by simpa [heldLocks] using hPcl) hcompat h).mp hp
      rw [ptsTo] at hp_env
      refine ⟨(fun hc => nomatch hc), id, ?_, fun _ hl => by simp [writeLocs] at hl,
        fun L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst => ?_⟩
      · intro l hl
        simp only [readLocs, List.mem_singleton] at hl
        subst hl
        exact ⟨π, v, by rw [hp_env]; simp [evalExpr]⟩
      · cases hst with
        | lookup _ _ _ _ _ v' hmem =>
            rcases heapAdd_assoc_left h1 h2 with ⟨_, _, htot⟩
            have hread : h_tot.erasePerm (evalExpr e s_env) = some v :=
              heapAdd_erasePerm_read_left htot
                (by rw [hp_env]; exact singletonHeap_map_eq (evalExpr e s_env) π v)
            have hv' : v' = v := Option.some.inj (hmem.symm.trans hread)
            subst v'
            have hH : ∀ r ∈ H, L r = true := fun r hr => hL.2 r (by simp [hr])
            refine ⟨h, h_J, h_hj, h_tot, h1, h2, rfl, syncPHeap_refl h_hj _, ?_, ?_⟩
            · exact (iterSep_freeLocks_storeUpdate v hx hH s_env h_J).mp hJ
            · apply safe_skip hQcl
              refine ⟨?_, storeUpdate_eq s_env x v⟩
              rw [ptsTo, evalExpr_storeUpdate_ne e s_env v hno]
              exact hp_env

/-- Safety of exclusive heap mutation `[e₁] := e₂`. -/
theorem safe_mutate {Γ : LockEnv} {H : List LockId} {e₁ e₂ : Expr} {v : Val}
    (he₁ : ExprClosed Γ H e₁) (he₂ : ExprClosed Γ H e₂)
    {n : Nat} {s : Store} {h : PHeap} (hp : ptsTo Perm.full e₁ (Expr.lit v) s h) :
    Safe n Γ H (.mutate e₁ e₂) s h (ptsTo Perm.full e₁ e₂) := by
  have he_lit : ExprClosed Γ H (Expr.lit v) := fun _ hm => by simp [exprVars] at hm
  have hPcl : AssnClosed Γ H (ptsTo Perm.full e₁ (Expr.lit v)) := assnClosed_ptsTo he₁ he_lit
  have hQcl : AssnClosed Γ H (ptsTo Perm.full e₁ e₂) := assnClosed_ptsTo he₁ he₂
  cases n with
  | zero => trivial
  | succ _ =>
      intro s_env hcompat
      have hp_env : ptsTo Perm.full e₁ (Expr.lit v) s_env h :=
        (assnClosed_storeEnvCompat (c := .mutate e₁ e₂) (by simpa [heldLocks] using hPcl) hcompat h).mp hp
      rw [ptsTo] at hp_env
      refine ⟨(fun hc => nomatch hc), id, fun _ hl => by simp [readLocs] at hl, ?_,
        fun _ h_J h_hj h_F h_tot _ _ _ _ _ hJ h1 h2 hst => ?_⟩
      · intro l hl
        simp only [writeLocs, List.mem_singleton] at hl
        subst hl
        exact ⟨v, by rw [hp_env]; simp [evalExpr]⟩
      · cases hst with
        | mutate _ _ _ _ _ _ _ =>
            have hfull : h.map (evalExpr e₁ s_env) = some (Perm.full, v) := by
              rw [hp_env]; simp [evalExpr]
            have h1' := heapAdd_write_left (v' := evalExpr e₂ s_env) h1 hfull
            have ⟨_, hhj_full⟩ := heapAdd_full_left_none h1 hfull
            have h2' := heapAdd_write_left (v' := evalExpr e₂ s_env) h2 hhj_full
            have hwrite_eq : h.write (evalExpr e₁ s_env) (evalExpr e₂ s_env) =
                singletonHeap (evalExpr e₁ s_env) Perm.full (evalExpr e₂ s_env) := by
              apply PHeap.ext
              intro l
              by_cases hl : l = evalExpr e₁ s_env
              · subst hl; simp [PHeap.write, PHeap.setCell]
              · simp [PHeap.write, PHeap.setCell, hp_env, hl]
            refine ⟨h.write (evalExpr e₁ s_env) (evalExpr e₂ s_env), h_J,
              h_hj.write (evalExpr e₁ s_env) (evalExpr e₂ s_env),
              h_tot.write (evalExpr e₁ s_env) (evalExpr e₂ s_env),
              h1', h2', erasePerm_write h_tot _ _, syncPHeap_write h2 hhj_full, hJ, ?_⟩
            exact safe_skip hQcl hwrite_eq

/-- Safety of fresh heap allocation `x := alloc(e)`. -/
theorem safe_alloc {Γ : LockEnv} {H : List LockId} {x : Var} {e : Expr}
    (hx : ¬ IsUnheldOwned Γ H x) (he : ExprClosed Γ H e) (hno : x ∉ exprVars e)
    {n : Nat} {s : Store} {h : PHeap} (hp : assnEmp s h) :
    Safe n Γ H (.alloc x e) s h (ptsTo Perm.full (Expr.var x) e) := by
  have hx_expr : ExprClosed Γ H (Expr.var x) := fun y hy => by
    simp only [exprVars, List.mem_singleton] at hy
    subst hy; exact hx
  have hQcl : AssnClosed Γ H (ptsTo Perm.full (Expr.var x) e) := assnClosed_ptsTo hx_expr he
  cases n with
  | zero => trivial
  | succ _ =>
      intro s_env _
      rw [assnEmp] at hp
      subst hp
      refine ⟨(fun hc => nomatch hc), id, fun _ hl => by simp [readLocs] at hl,
        fun _ hl => by simp [writeLocs] at hl,
        fun L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst => ?_⟩
      cases hst with
      | alloc _ _ _ _ _ l hfresh =>
          have htot_none : h_tot.map l = none := by
            cases hm : h_tot.map l with
            | none => rfl
            | some p => simp [PHeap.erasePerm, hm] at hfresh
          have hhj_none : h_hj.map l = none := (cellAdd_eq_none (htot_none ▸ h2 l)).1
          have h1' := heapAdd_alloc_left (π := Perm.full) (v := evalExpr e s_env) h1 hhj_none
          have h2' := heapAdd_alloc_left (π := Perm.full) (v := evalExpr e s_env) h2 htot_none
          have hH : ∀ r ∈ H, L r = true := fun r hr => hL.2 r (by simp [hr])
          have hsing : empHeap.setCell l Perm.full (evalExpr e s_env) =
              singletonHeap l Perm.full (evalExpr e s_env) := by
            apply PHeap.ext; intro l'
            by_cases hl : l' = l <;> simp [PHeap.setCell, hl]
          refine ⟨empHeap.setCell l Perm.full (evalExpr e s_env), h_J,
            h_hj.setCell l Perm.full (evalExpr e s_env),
            h_tot.setCell l Perm.full (evalExpr e s_env),
            h1', h2', erasePerm_setCell h_tot l Perm.full (evalExpr e s_env),
            syncPHeap_alloc h2 hfresh,
            (iterSep_freeLocks_storeUpdate l hx hH s_env h_J).mp hJ, ?_⟩
          apply safe_skip hQcl
          rw [ptsTo, evalExpr, storeUpdate_eq, evalExpr_storeUpdate_ne e s_env l hno]
          exact hsing

/-- Safety of exclusive heap disposal `dispose(e)`. -/
theorem safe_dispose {Γ : LockEnv} {H : List LockId} {e : Expr} {v : Val}
    (he : ExprClosed Γ H e)
    {n : Nat} {s : Store} {h : PHeap} (hp : ptsTo Perm.full e (Expr.lit v) s h) :
    Safe n Γ H (.dispose e) s h assnEmp := by
  have he_lit : ExprClosed Γ H (Expr.lit v) := fun _ hm => by simp [exprVars] at hm
  have hPcl : AssnClosed Γ H (ptsTo Perm.full e (Expr.lit v)) := assnClosed_ptsTo he he_lit
  cases n with
  | zero => trivial
  | succ _ =>
      intro s_env hcompat
      have hp_env : ptsTo Perm.full e (Expr.lit v) s_env h :=
        (assnClosed_storeEnvCompat (c := .dispose e) (by simpa [heldLocks] using hPcl) hcompat h).mp hp
      rw [ptsTo] at hp_env
      refine ⟨(fun hc => nomatch hc), id, fun _ hl => by simp [readLocs] at hl, ?_,
        fun _ h_J h_hj h_F h_tot _ _ _ _ _ hJ h1 h2 hst => ?_⟩
      · intro l hl
        simp only [writeLocs, List.mem_singleton] at hl
        subst hl
        exact ⟨v, by rw [hp_env]; simp [evalExpr]⟩
      · cases hst with
        | dispose _ _ _ _ _ _ =>
            have hfull : h.map (evalExpr e s_env) = some (Perm.full, v) := by
              rw [hp_env]; simp [evalExpr]
            have h1' := heapAdd_freeCell_left h1 hfull
            have ⟨_, hhj_full⟩ := heapAdd_full_left_none h1 hfull
            have h2' := heapAdd_freeCell_left h2 hhj_full
            have hfree_eq : h.freeCell (evalExpr e s_env) = empHeap := by
              apply PHeap.ext; intro l
              by_cases hl : l = evalExpr e s_env
              · subst hl; simp [PHeap.freeCell]
              · simp [PHeap.freeCell, hp_env, hl]
            refine ⟨h.freeCell (evalExpr e s_env), h_J,
              h_hj.freeCell (evalExpr e s_env), h_tot.freeCell (evalExpr e s_env),
              h1', h2', erasePerm_freeCell h_tot _, syncPHeap_free h2 hhj_full, hJ, ?_⟩
            exact safe_skip (assnClosed_emp Γ H) hfree_eq

/-- Bounded-index sequential composition safety for `c₁; c₂`. -/
theorem safe_seq_le {Γ : LockEnv} {H : List LockId} {c₂ : CCmd} {M Q : SAssn} :
    ∀ {n : Nat} {c₁ : CCmd} {s : Store} {h : PHeap},
      (∀ j ≤ n, ∀ s' h', M s' h' → Safe j Γ H c₂ s' h' Q) →
      Safe n Γ H c₁ s h M →
      Safe n Γ H (.seq c₁ c₂) s h Q := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; trivial
  | succ k ih =>
      intro c₁ s h h₂ hs₁ s_env hcompat
      rcases hs₁ s_env hcompat with ⟨hskip, hnorace, hread, hwrite, hstep⟩
      refine ⟨(fun hc => nomatch hc), hnorace, hread, hwrite,
        fun L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst => ?_⟩
      cases hst with
      | seqSkip _ _ _ _ =>
          have hM : M s_env h := hskip rfl
          exact ⟨h, h_J, h_hj, h_tot, h1, h2, rfl, syncPHeap_refl h_hj _, hJ,
            h₂ k (Nat.le_succ k) s_env h hM⟩
      | seqStep hst₁ =>
          rcases hstep L h_J h_hj h_F h_tot _ s' m' L' hL hJ h1 h2 hst₁ with
            ⟨h', h_J', h_hj', h_tot', ha1, ha2, hm', hsync, hJ', hs₁'⟩
          exact ⟨h', h_J', h_hj', h_tot', ha1, ha2, hm', hsync, hJ',
            ih (fun j hj => h₂ j (Nat.le_trans hj (Nat.le_succ k))) hs₁'⟩

/-- Safety of conditional branching `if b then c₁ else c₂`. -/
theorem safe_ite {Γ : LockEnv} {H : List LockId} {b : BExpr} {c₁ c₂ : CCmd} {P Q : SAssn}
    (hP : AssnClosed Γ H P)
    (h₁ : ∀ k s h, assnAnd P (assnBool b) s h → Safe k Γ H c₁ s h Q)
    (h₂ : ∀ k s h, assnAnd P (assnBool (.not b)) s h → Safe k Γ H c₂ s h Q)
    {n : Nat} {s : Store} {h : PHeap} (hp : P s h) :
    Safe n Γ H (.ite b c₁ c₂) s h Q := by
  cases n with
  | zero => trivial
  | succ k =>
      intro s_env hcompat
      have hp_env : P s_env h :=
        (assnClosed_storeEnvCompat (c := .ite b c₁ c₂) (by simpa [heldLocks] using hP) hcompat h).mp hp
      refine ⟨(fun hc => nomatch hc), id, fun _ hl => by simp [readLocs] at hl,
        fun _ hl => by simp [writeLocs] at hl,
        fun _ h_J h_hj h_F h_tot _ _ _ _ _ hJ h1 h2 hst => ?_⟩
      cases hst with
      | iteTrue _ _ _ _ _ _ hb =>
          exact ⟨h, h_J, h_hj, h_tot, h1, h2, rfl, syncPHeap_refl h_hj _, hJ,
            h₁ k s_env h ⟨hp_env, hb⟩⟩
      | iteFalse _ _ _ _ _ _ hb =>
          refine ⟨h, h_J, h_hj, h_tot, h1, h2, rfl, syncPHeap_refl h_hj _, hJ,
            h₂ k s_env h ⟨hp_env, ?_⟩⟩
          simp [assnBool, evalBExpr, hb]

/-- Safety of while loops `while b do c`. -/
theorem safe_whileDo {Γ : LockEnv} {H : List LockId} {b : BExpr} {c : CCmd} {P : SAssn}
    (hb : BExprClosed Γ H b) (hP : AssnClosed Γ H P)
    (hbody : ∀ k s h, assnAnd P (assnBool b) s h → Safe k Γ H c s h P) :
    ∀ {n : Nat} {s : Store} {h : PHeap},
      P s h → Safe n Γ H (.whileDo b c) s h (assnAnd P (assnBool (.not b))) := by
  have hQcl : AssnClosed Γ H (assnAnd P (assnBool (.not b))) :=
    assnClosed_and hP (assnClosed_bool (fun x hx => hb x hx))
  intro n
  induction n with
  | zero => intro _ _ _; trivial
  | succ k ih =>
      intro s h hp s_env hcompat
      have hp_env : P s_env h :=
        (assnClosed_storeEnvCompat (c := .whileDo b c) (by simpa [heldLocks] using hP) hcompat h).mp hp
      refine ⟨(fun hc => nomatch hc), id, fun _ hl => by simp [readLocs] at hl,
        fun _ hl => by simp [writeLocs] at hl,
        fun _ h_J h_hj h_F h_tot _ _ _ _ _ hJ h1 h2 hst => ?_⟩
      cases hst with
      | whileTrue _ _ _ _ _ hbt =>
          refine ⟨h, h_J, h_hj, h_tot, h1, h2, rfl, syncPHeap_refl h_hj _, hJ, ?_⟩
          exact safe_seq_le (fun j hj s' h' hp' => safe_mono_le hj (ih hp'))
            (hbody k s_env h ⟨hp_env, hbt⟩)
      | whileFalse _ _ _ _ _ hbf =>
          refine ⟨h, h_J, h_hj, h_tot, h1, h2, rfl, syncPHeap_refl h_hj _, hJ, ?_⟩
          exact safe_skip hQcl ⟨hp_env, by simp [assnBool, evalBExpr, hbf]⟩

/-- Helper: adding a heap `h₂` preserves positive read permissions and `full` write permissions. -/
theorem heapAdd_preserves_read_left {h₁ h₂ h : PHeap} {l : Loc} {π : Perm} {v : Val}
    (ha : HeapAdd h₁ h₂ h) (hm : h₁.map l = some (π, v)) :
    ∃ π' v', h.map l = some (π', v') := by
  have hl := ha l
  rw [hm] at hl
  cases h₂l : h₂.map l with
  | none =>
      rw [h₂l] at hl
      exact ⟨π, v, hl⟩
  | some p₂ =>
      rcases p₂ with ⟨π₂, v₂⟩
      rw [h₂l] at hl
      rcases hl with ⟨π₃, _, _, hc⟩
      exact ⟨π₃, v, hc⟩

/-- Framing rule for `Safe` (`CSL-Frame`). -/
theorem safe_frame {Γ : LockEnv} {H : List LockId} {Q R : SAssn}
    (hR : AssnClosed Γ H R) :
    ∀ {n : Nat} {c : CCmd} {s : Store} {h h_R h_all : PHeap},
      WellScoped Γ H c →
      (∀ x ∈ modVars c, IndepVar R x) →
      HeapAdd h h_R h_all →
      R s h_R →
      Safe n Γ H c s h Q →
      Safe n Γ H c s h_all (sepConj Q R) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _; trivial
  | succ k ih =>
      intro c s h h_R h_all hw hmod ha hr hsafe s_env hcompat
      have hr_env : R s_env h_R :=
        (assnClosed_storeEnvCompat (assnClosed_mono (fun r hr => by simp [hr]) hR) hcompat h_R).mp hr
      rcases hsafe s_env hcompat with ⟨hskip, hnorace, hread, hwrite, hstep⟩
      refine ⟨fun hc => ⟨h, h_R, ha, hskip hc, hr_env⟩, hnorace, ?_, ?_, ?_⟩
      · intro l hl
        rcases hread l hl with ⟨π, v, hm⟩
        exact heapAdd_preserves_read_left ha hm
      · intro l hl
        rcases hwrite l hl with ⟨v, hm⟩
        exact ⟨v, (heapAdd_full_left_none ha hm).2⟩
      · intro L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst
        -- Reassociate `((h ⊕ h_R) ⊕ h_J) ⊕ h_F = h_tot` into `(h ⊕ h_J) ⊕ (h_R ⊕ h_F) = h_tot`.
        rcases heapAdd_assoc_left (heapAdd_comm ha) h1 with ⟨h_hJ, hhJ, hR_hJ⟩
        rcases heapAdd_assoc_left (heapAdd_comm hR_hJ) h2 with ⟨h_RF, hRF, htot'⟩
        rcases hstep L h_J h_hJ h_RF h_tot c' s' m' L' hL hJ hhJ htot' hst with
          ⟨h', h_J', h_hJ', h_tot', ha1', ha2', hm', hsync', hJ', hsafe'⟩
        -- Reassociate `(h' ⊕ h_J') ⊕ (h_R ⊕ h_F) = h_tot'` back to `((h' ⊕ h_R) ⊕ h_J') ⊕ h_F`.
        rcases heapAdd_assoc_right hRF ha2' with ⟨h_hj', hhJ'R, hF'⟩
        rcases heapAdd_assoc_left (heapAdd_comm ha1') hhJ'R with ⟨h_all', hR_h', hallJ'⟩
        have hsync : SyncPHeap h_hj h_hj' h_tot.erasePerm m' :=
          syncPHeap_frame hsync' (heapAdd_comm hR_hJ) hhJ'R hF' hm'
        have hr' : R s' h_R := by
          rcases cstep_store_change hw hst with rfl | ⟨x, v, hxm, rfl, _⟩
          · exact hr_env
          · exact (hmod x hxm s_env v h_R).mpr hr_env
        exact ⟨h_all', h_J', h_hj', h_tot', heapAdd_comm hallJ', hF', hm', hsync, hJ',
          ih (cstep_preserves_wellScoped hw hst) (fun x hx => hmod x (cstep_modVars_sub hst x hx))
            hR_h' hr' hsafe'⟩

/-- Variable-independence lemma for `Safe`: updating an unowned variable `x ∉ cmdVars c`
    independent of `Q` preserves `Safe n Γ H c`. -/
theorem safe_indep_var {Γ : LockEnv} {H : List LockId} {Q : SAssn} {x : Var} (v : Val)
    (hx_unowned : ¬ IsUnheldOwned Γ H x) (hQ : IndepVar Q x) :
    ∀ {n : Nat} {c : CCmd} {s : Store} {h : PHeap},
      x ∉ cmdVars c →
      Safe n Γ H c s h Q →
      Safe n Γ H c (storeUpdate s x v) h Q := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; trivial
  | succ k ih =>
      intro c s h hx hsafe s_env hcompat
      have hx_all : ¬ IsUnheldOwned Γ (H ++ heldLocks c) x :=
        fun hown => hx_unowned (isUnheldOwned_mono (fun r hr => by simp [hr]) hown)
      have hsenv_x : s_env x = v := by
        rw [hcompat x hx_all, storeUpdate_eq]
      let s_env₀ : Store := storeUpdate s_env x (s x)
      have hsenv_eq : s_env = storeUpdate s_env₀ x v := by
        funext y
        by_cases hyx : y = x
        · subst hyx; simp [hsenv_x]
        · simp [s_env₀, hyx]
      have hcompat₀ : StoreEnvCompat Γ H c s s_env₀ := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [s_env₀]
        · simp only [s_env₀, storeUpdate_ne _ _ hyx]
          rw [hcompat y hy, storeUpdate_ne _ _ hyx]
      rcases hsafe s_env₀ hcompat₀ with ⟨hskip, hnorace, hread, hwrite, hstep⟩
      refine ⟨fun hc => ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsenv_eq]; exact (hQ s_env₀ v h).mpr (hskip hc)
      · rw [hsenv_eq, hasRace_storeUpdate_ne c s_env₀ v hx]; exact hnorace
      · rw [hsenv_eq, readLocs_storeUpdate_ne c s_env₀ v hx]; exact hread
      · rw [hsenv_eq, writeLocs_storeUpdate_ne c s_env₀ v hx]; exact hwrite
      · intro L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst
        rw [hsenv_eq] at hst hJ
        rcases cstep_of_storeUpdate_unused v hx hst with ⟨s'₀, hst₀, rfl⟩
        have hH : ∀ r ∈ H, L r = true := fun r hr => hL.2 r (by simp [hr])
        have hJ₀ : iterSep (freeLocks Γ L) Γ.inv s_env₀ h_J :=
          (iterSep_freeLocks_storeUpdate v hx_unowned hH s_env₀ h_J).mpr hJ
        rcases hstep L h_J h_hj h_F h_tot c' s'₀ m' L' hL hJ₀ h1 h2 hst₀ with
          ⟨h', h_J', h_hj', h_tot', ha1', ha2', hm', hsync', hJ'₀, hsafe'⟩
        have hH' : ∀ r ∈ H, L' r = true := by
          intro r hr
          have hnot_held : r ∉ heldLocks c := by
            have hnd := List.nodup_append.mp hL.1
            intro hm
            exact hnd.2.2 r hr r hm rfl
          exact cstep_preserves_other_locks (hH r hr) hnot_held hst₀
        have hJ' : iterSep (freeLocks Γ L') Γ.inv (storeUpdate s'₀ x v) h_J' :=
          (iterSep_freeLocks_storeUpdate v hx_unowned hH' s'₀ h_J').mp hJ'₀
        have hx' : x ∉ cmdVars c' := fun hm => hx (cstep_cmdVars_sub hst₀ x hm)
        exact ⟨h', h_J', h_hj', h_tot', ha1', ha2', hm', hsync', hJ', ih hx' hsafe'⟩

/-- Disjoint Concurrency rule for `Safe` (`CSL-Par`). -/
theorem safe_par {Γ : LockEnv} {H : List LockId} {Q₁ Q₂ : SAssn} :
    ∀ {n : Nat} {c₁ c₂ : CCmd} {s : Store} {h₁ h₂ h : PHeap},
      WellScoped Γ H c₁ → WellScoped Γ H c₂ →
      (∀ x ∈ modVars c₁, ¬ IsUnheldOwned Γ H x → x ∉ cmdVars c₂ ∧ IndepVar Q₂ x) →
      (∀ x ∈ modVars c₂, ¬ IsUnheldOwned Γ H x → x ∉ cmdVars c₁ ∧ IndepVar Q₁ x) →
      HeapAdd h₁ h₂ h →
      Safe n Γ H c₁ s h₁ Q₁ →
      Safe n Γ H c₂ s h₂ Q₂ →
      Safe n Γ H (.par c₁ c₂) s h (sepConj Q₁ Q₂) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _; trivial
  | succ k ih =>
      intro c₁ c₂ s h₁ h₂ h hw₁ hw₂ hd₁ hd₂ ha hs₁ hs₂ s_env hcompat
      have hcompat₁ : StoreEnvCompat Γ H c₁ s s_env := fun x hx =>
        hcompat x (fun hbad => hx (isUnheldOwned_mono (fun r hr => by
          simp only [heldLocks, List.mem_append] at hr ⊢
          rcases hr with hrH | hrc₁
          · exact Or.inl hrH
          · exact Or.inr (Or.inl hrc₁)) hbad))
      have hcompat₂ : StoreEnvCompat Γ H c₂ s s_env := fun x hx =>
        hcompat x (fun hbad => hx (isUnheldOwned_mono (fun r hr => by
          simp only [heldLocks, List.mem_append] at hr ⊢
          rcases hr with hrH | hrc₂
          · exact Or.inl hrH
          · exact Or.inr (Or.inr hrc₂)) hbad))
      rcases hs₁ s_env hcompat₁ with ⟨hskip₁, hnr₁, hread₁, hwrite₁, hstep₁⟩
      rcases hs₂ s_env hcompat₂ with ⟨hskip₂, hnr₂, hread₂, hwrite₂, hstep₂⟩
      -- Prove `¬ DirectRace c₁ c₂ s_env` directly from full write-exclusivity in `PHeap`.
      have hnodirect : ¬ DirectRace c₁ c₂ s_env := by
        rintro (⟨l, hwl₁, hwl₂ | hrl₂⟩ | ⟨l, hwl₂, hrl₁⟩)
        · rcases hwrite₁ l hwl₁ with ⟨v₁, hm₁⟩
          rcases hwrite₂ l hwl₂ with ⟨v₂, hm₂⟩
          have ⟨hnone, _⟩ := heapAdd_full_left_none ha hm₁
          rw [hm₂] at hnone; cases hnone
        · rcases hwrite₁ l hwl₁ with ⟨v₁, hm₁⟩
          rcases hread₂ l hrl₂ with ⟨π₂, v₂, hm₂⟩
          have ⟨hnone, _⟩ := heapAdd_full_left_none ha hm₁
          rw [hm₂] at hnone; cases hnone
        · rcases hwrite₂ l hwl₂ with ⟨v₂, hm₂⟩
          rcases hread₁ l hrl₁ with ⟨π₁, v₁, hm₁⟩
          have ⟨hnone, _⟩ := heapAdd_full_right_none ha hm₂
          rw [hm₁] at hnone; cases hnone
      refine ⟨(fun hc => nomatch hc), fun hr => by
        rcases hr with h1 | h2 | h3
        · exact hnr₁ h1
        · exact hnr₂ h2
        · exact hnodirect h3, ?_, ?_, ?_⟩
      · intro l hl
        simp only [readLocs, List.mem_append] at hl
        rcases hl with hl₁ | hl₂
        · rcases hread₁ l hl₁ with ⟨π, v, hm⟩
          exact heapAdd_preserves_read_left ha hm
        · rcases hread₂ l hl₂ with ⟨π, v, hm⟩
          exact heapAdd_preserves_read_left (heapAdd_comm ha) hm
      · intro l hl
        simp only [writeLocs, List.mem_append] at hl
        rcases hl with hl₁ | hl₂
        · rcases hwrite₁ l hl₁ with ⟨v, hm⟩
          exact ⟨v, (heapAdd_full_left_none ha hm).2⟩
        · rcases hwrite₂ l hl₂ with ⟨v, hm⟩
          exact ⟨v, (heapAdd_full_right_none ha hm).2⟩
      · intro L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst
        have hL₁ : LockConsistent L H c₁ := by
          refine ⟨?_, fun r hr => hL.2 r (by
            simp only [heldLocks, List.mem_append] at hr ⊢
            rcases hr with hrH | hrc₁
            · exact Or.inl hrH
            · exact Or.inr (Or.inl hrc₁))⟩
          have hnd := hL.1
          simp only [heldLocks, ← List.append_assoc] at hnd
          exact (List.nodup_append.mp hnd).1
        have hL₂ : LockConsistent L H c₂ := by
          refine ⟨?_, fun r hr => hL.2 r (by
            simp only [heldLocks, List.mem_append] at hr ⊢
            rcases hr with hrH | hrc₂
            · exact Or.inl hrH
            · exact Or.inr (Or.inr hrc₂))⟩
          have hnd := hL.1
          rw [heldLocks, List.nodup_append] at hnd
          rcases hnd with ⟨hndH, hnd12, hdisjH⟩
          rw [List.nodup_append] at hnd12
          rw [List.nodup_append]
          exact ⟨hndH, hnd12.2.1, fun a ha b hb => hdisjH a ha b (by simp [hb])⟩
        cases hst with
        | parLeft hst₁ =>
            rcases heapAdd_assoc_left (heapAdd_comm ha) h1 with ⟨h_1J, h1J, h2_1J⟩
            rcases heapAdd_assoc_left (heapAdd_comm h2_1J) h2 with ⟨h_2F, h2F, htot₁⟩
            rcases hstep₁ L h_J h_1J h_2F h_tot _ s' m' L' hL₁ hJ h1J htot₁ hst₁ with
              ⟨h₁', h_J', h_1J', h_tot', ha1', ha2', hm', hsync', hJ', hs₁'⟩
            rcases heapAdd_assoc_right h2F ha2' with ⟨h_hj', h1J'2, hF'⟩
            rcases heapAdd_assoc_left (heapAdd_comm ha1') h1J'2 with ⟨h', h2_1', hh'J'⟩
            have hsync : SyncPHeap h_hj h_hj' h_tot.erasePerm m' :=
              syncPHeap_frame hsync' (heapAdd_comm h2_1J) h1J'2 hF' hm'
            have hs₂_env : Safe k Γ H c₂ s_env h₂ Q₂ :=
              safe_mono (safe_storeEnvCompat hcompat₂ hs₂)
            have hs₂' : Safe k Γ H c₂ s' h₂ Q₂ := by
              rcases cstep_store_change hw₁ hst₁ with rfl | ⟨x, v, hxm, rfl, hnotown₁⟩
              · exact hs₂_env
              · by_cases hownH : IsUnheldOwned Γ H x
                · rcases hownH with ⟨r, hrL, hrH, hxr⟩
                  have hrc₁ : r ∈ heldLocks c₁ := by
                    by_contra hnotc₁
                    exact hnotown₁ ⟨r, hrL, by simp [hrH, hnotc₁], hxr⟩
                  have hrnot₂ : r ∉ H ++ heldLocks c₂ := by
                    have hnd := hL.1
                    rw [heldLocks, List.nodup_append] at hnd
                    rw [List.nodup_append] at hnd
                    simp only [List.mem_append, not_or]
                    refine ⟨hrH, fun hrc₂ => hnd.2.1.2.2 r hrc₁ r hrc₂ rfl⟩
                  have hown₂ : IsUnheldOwned Γ (H ++ heldLocks c₂) x := ⟨r, hrL, hrnot₂, hxr⟩
                  exact safe_storeEnvCompat (fun y hy => by
                    have hyx : y ≠ x := fun heq => hy (heq ▸ hown₂)
                    simp [hyx]) hs₂_env
                · rcases hd₁ x hxm hownH with ⟨hxnot₂, hQ₂ind⟩
                  exact safe_indep_var v hownH hQ₂ind hxnot₂ hs₂_env
            refine ⟨h', h_J', h_hj', h_tot', heapAdd_comm hh'J', hF', hm', hsync, hJ',
              ih (cstep_preserves_wellScoped hw₁ hst₁) hw₂
                (fun x hx => hd₁ x (cstep_modVars_sub hst₁ x hx))
                (fun x hx hown => let ⟨h1, h2⟩ := hd₂ x hx hown
                  ⟨fun hm => h1 (cstep_cmdVars_sub hst₁ x hm), h2⟩)
                h2_1' hs₁' hs₂'⟩
        | parRight hst₂ =>
            rcases heapAdd_assoc_left ha h1 with ⟨h_2J, h2J, h1_2J⟩
            rcases heapAdd_assoc_left (heapAdd_comm h1_2J) h2 with ⟨h_1F, h1F, htot₂⟩
            rcases hstep₂ L h_J h_2J h_1F h_tot _ s' m' L' hL₂ hJ h2J htot₂ hst₂ with
              ⟨h₂', h_J', h_2J', h_tot', ha1', ha2', hm', hsync', hJ', hs₂'⟩
            rcases heapAdd_assoc_right h1F ha2' with ⟨h_hj', h2J'1, hF'⟩
            rcases heapAdd_assoc_left (heapAdd_comm ha1') h2J'1 with ⟨h', h1_2', hh'J'⟩
            have hsync : SyncPHeap h_hj h_hj' h_tot.erasePerm m' :=
              syncPHeap_frame hsync' (heapAdd_comm h1_2J) h2J'1 hF' hm'
            have hs₁_env : Safe k Γ H c₁ s_env h₁ Q₁ :=
              safe_mono (safe_storeEnvCompat hcompat₁ hs₁)
            have hs₁' : Safe k Γ H c₁ s' h₁ Q₁ := by
              rcases cstep_store_change hw₂ hst₂ with rfl | ⟨x, v, hxm, rfl, hnotown₂⟩
              · exact hs₁_env
              · by_cases hownH : IsUnheldOwned Γ H x
                · rcases hownH with ⟨r, hrL, hrH, hxr⟩
                  have hrc₂ : r ∈ heldLocks c₂ := by
                    by_contra hnotc₂
                    exact hnotown₂ ⟨r, hrL, by simp [hrH, hnotc₂], hxr⟩
                  have hrnot₁ : r ∉ H ++ heldLocks c₁ := by
                    have hnd := hL.1
                    rw [heldLocks, List.nodup_append] at hnd
                    rw [List.nodup_append] at hnd
                    simp only [List.mem_append, not_or]
                    refine ⟨hrH, fun hrc₁ => hnd.2.1.2.2 r hrc₁ r hrc₂ rfl⟩
                  have hown₁ : IsUnheldOwned Γ (H ++ heldLocks c₁) x := ⟨r, hrL, hrnot₁, hxr⟩
                  exact safe_storeEnvCompat (fun y hy => by
                    have hyx : y ≠ x := fun heq => hy (heq ▸ hown₁)
                    simp [hyx]) hs₁_env
                · rcases hd₂ x hxm hownH with ⟨hxnot₁, hQ₁ind⟩
                  exact safe_indep_var v hownH hQ₁ind hxnot₁ hs₁_env
            refine ⟨h', h_J', h_hj', h_tot', heapAdd_comm hh'J', hF', hm', hsync, hJ',
              ih hw₁ (cstep_preserves_wellScoped hw₂ hst₂)
                (fun x hx hown => let ⟨h1, h2⟩ := hd₁ x hx hown
                  ⟨fun hm => h1 (cstep_cmdVars_sub hst₂ x hm), h2⟩)
                (fun x hx => hd₂ x (cstep_modVars_sub hst₂ x hx))
                (heapAdd_comm h1_2') hs₁' hs₂'⟩
        | parSkip _ _ _ =>
            refine ⟨h, h_J, h_hj, h_tot, h1, h2, rfl, syncPHeap_refl h_hj _, hJ, ?_⟩
            cases k with
            | zero => trivial
            | succ k' =>
                intro s_env' hcompat'
                have hcompat_p : StoreEnvCompat Γ H (.par .skip .skip) s_env s_env' :=
                  fun x hx => hcompat' x (by simpa [heldLocks] using hx)
                have htot_compat : StoreEnvCompat Γ H .skip s s_env' :=
                  fun x hx => storeEnvCompat_trans hcompat hcompat_p x (by simpa [heldLocks] using hx)
                have hq₁ := (hs₁ s_env' htot_compat).1 rfl
                have hq₂ := (hs₂ s_env' htot_compat).1 rfl
                refine ⟨fun _ => ⟨h₁, h₂, ha, hq₁, hq₂⟩, id,
                  fun _ hl => by simp [readLocs] at hl,
                  fun _ hl => by simp [writeLocs] at hl,
                  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hst' => nomatch hst'⟩

/-- Lifting safety across an active critical region `inLock r c`. -/
theorem safe_inLock {Γ : LockEnv} {H : List LockId} {r : LockId} {Q : SAssn}
    (hr : r ∈ Γ.locks) (hQ : AssnClosed Γ H Q) :
    ∀ {n : Nat} {c : CCmd} {s : Store} {h : PHeap},
      Safe n Γ (r :: H) c s h (sepConj Q (Γ.inv r)) →
      Safe n Γ H (.inLock r c) s h Q := by
  intro n
  induction n with
  | zero => intro _ _ _ _; trivial
  | succ k ih =>
      intro c s h hsafe s_env hcompat
      have hperm : (H ++ heldLocks (.inLock r c)).Perm ((r :: H) ++ heldLocks c) := by
        simp [heldLocks, List.perm_middle]
      have hcompat_in : StoreEnvCompat Γ (r :: H) c s s_env := fun x hx =>
        hcompat x (fun hbad => hx (isUnheldOwned_mono (fun r' hr' => hperm.symm.subset hr') hbad))
      rcases hsafe s_env hcompat_in with ⟨_, hnorace, hread, hwrite, hstep⟩
      refine ⟨(fun hc => nomatch hc), hnorace, hread, hwrite,
        fun L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst => ?_⟩
      have hL_in : LockConsistent L (r :: H) c :=
        ⟨hperm.nodup_iff.mp hL.1, fun r' hr' => hL.2 r' (hperm.symm.subset hr')⟩
      cases hst with
      | inLockStep hst_body =>
          rcases hstep L h_J h_hj h_F h_tot _ s' m' L' hL_in hJ h1 h2 hst_body with
            ⟨h', h_J', h_hj', h_tot', ha1', ha2', hm', hsync', hJ', hsafe'⟩
          exact ⟨h', h_J', h_hj', h_tot', ha1', ha2', hm', hsync', hJ', ih hsafe'⟩
      | inLockRelease _ _ _ _ =>
          have hpost : sepConj Q (Γ.inv r) s_env h := (hsafe s_env hcompat_in).1 rfl
          rcases hpost with ⟨h_Q, h_r, hQr, hQs, hRs⟩
          rcases heapAdd_assoc_left hQr h1 with ⟨h_J', hrJ, hQJ'⟩
          have hLr : L r = true := hL.2 r (by simp [heldLocks])
          have hfp : (freeLocks Γ (lockSet L r false)).Perm (r :: freeLocks Γ L) :=
            freeLocks_release_perm hr hLr
          have hJ_cons : iterSep (r :: freeLocks Γ L) Γ.inv s_env h_J' :=
            ⟨h_r, h_J, hrJ, hRs, hJ⟩
          have hJ' : iterSep (freeLocks Γ (lockSet L r false)) Γ.inv s_env h_J' :=
            (iterSep_perm hfp Γ.inv s_env h_J').mpr hJ_cons
          exact ⟨h_Q, h_J', h_hj, h_tot, hQJ', h2, rfl, syncPHeap_refl h_hj _, hJ',
            safe_skip hQ hQs⟩

/-- Safety of conditional critical regions `withLock r when b do c` (`CSL-With`). -/
theorem safe_withLock {Γ : LockEnv} {H : List LockId} {r : LockId} {b : BExpr} {c : CCmd}
    {P Q : SAssn}
    (hr : r ∈ Γ.locks) (hP : AssnClosed Γ H P) (hQ : AssnClosed Γ H Q)
    (hbody : ∀ k s h, assnAnd (sepConj P (Γ.inv r)) (assnBool b) s h →
      Safe k Γ (r :: H) c s h (sepConj Q (Γ.inv r)))
    {n : Nat} {s : Store} {h : PHeap} (hp : P s h) :
    Safe n Γ H (.withLock r b c) s h Q := by
  cases n with
  | zero => trivial
  | succ k =>
      intro s_env hcompat
      have hp_env : P s_env h :=
        (assnClosed_storeEnvCompat (c := .withLock r b c) (by simpa [heldLocks] using hP) hcompat h).mp hp
      refine ⟨(fun hc => nomatch hc), id, fun _ hl => by simp [readLocs] at hl,
        fun _ hl => by simp [writeLocs] at hl,
        fun L h_J h_hj h_F h_tot c' s' m' L' _ hJ h1 h2 hst => ?_⟩
      cases hst with
      | withAcquire _ _ _ _ _ _ hfree hbt =>
          have hfp : (freeLocks Γ L).Perm (r :: freeLocks Γ (lockSet L r true)) :=
            freeLocks_acquire_perm hr hfree
          have hJ_cons : iterSep (r :: freeLocks Γ (lockSet L r true)) Γ.inv s_env h_J :=
            (iterSep_perm hfp Γ.inv s_env h_J).mp hJ
          rcases hJ_cons with ⟨h_r, h_J', hrJ', hRs, hJ'⟩
          rcases heapAdd_assoc_right hrJ' h1 with ⟨h', hhr, hh'J'⟩
          have hpre : assnAnd (sepConj P (Γ.inv r)) (assnBool b) s_env h' :=
            ⟨⟨h, h_r, hhr, hp_env, hRs⟩, hbt⟩
          exact ⟨h', h_J', h_hj, h_tot, hh'J', h2, rfl, syncPHeap_refl h_hj _, hJ',
            safe_inLock hr hQ (hbody k s_env h' hpre)⟩

/-- Precision-gated Conjunction Rule for `Safe` (`CSL-Conj`):
    when every lock invariant in `Γ` is precise, `Safe` distributes over classical conjunction. -/
theorem safe_conj {Γ : LockEnv} {H : List LockId} {Q₁ Q₂ : SAssn}
    (hprec : PreciseLockEnv Γ) :
    ∀ {n : Nat} {c : CCmd} {s : Store} {h : PHeap},
      Safe n Γ H c s h Q₁ →
      Safe n Γ H c s h Q₂ →
      Safe n Γ H c s h (assnAnd Q₁ Q₂) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; trivial
  | succ k ih =>
      intro c s h hs₁ hs₂ s_env hcompat
      rcases hs₁ s_env hcompat with ⟨hskip₁, hnr₁, hread₁, hwrite₁, hstep₁⟩
      rcases hs₂ s_env hcompat with ⟨hskip₂, _, _, _, hstep₂⟩
      refine ⟨fun hc => ⟨hskip₁ hc, hskip₂ hc⟩, hnr₁, hread₁, hwrite₁,
        fun L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst => ?_⟩
      rcases hstep₁ L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst with
        ⟨h₁', h_J1', h_hj1', h_tot1', ha1, ha2, hm1, hsync1, hJ1', hs₁'⟩
      rcases hstep₂ L h_J h_hj h_F h_tot c' s' m' L' hL hJ h1 h2 hst with
        ⟨h₂', h_J2', h_hj2', _, hb1, _, _, hsync2, hJ2', hs₂'⟩
      have hhj_eq : h_hj1' = h_hj2' := syncPHeap_unique hsync1 hsync2
      subst hhj_eq
      have hprec_J : Precise (iterSep (freeLocks Γ L') Γ.inv) :=
        precise_iterSep (fun r hr => hprec r (mem_freeLocks.mp hr).1)
      have hJ_eq : h_J1' = h_J2' :=
        hprec_J s' h_hj1' h_J1' h_J2' ⟨h₁', heapAdd_comm ha1⟩ ⟨h₂', heapAdd_comm hb1⟩ hJ1' hJ2'
      subst hJ_eq
      have hh_eq : h₁' = h₂' := heapAdd_cancel_right ha1 hb1
      subst hh_eq
      exact ⟨h₁', h_J1', h_hj1', h_tot1', ha1, ha2, hm1, hsync1, hJ1', ih hs₁' hs₂'⟩

/-! ## Section 5: Concurrent Separation Logic Proof System (`CSLHoare`) -/

/-- Concurrent Separation Logic derivation `CSLHoare Γ H P c Q` (written `Γ; H ⊢ {P} c {Q}`),
    combining O'Hearn's Disjoint Concurrency (`par`), Conditional Critical Region (`withLock`),
    Framing (`frame`), and precision-gated Conjunction (`conj`) rules. -/
inductive CSLHoare (Γ : LockEnv) : List LockId → SAssn → CCmd → SAssn → Prop where
  -- Empty no-op command rule.
  | skip {H : List LockId} {P : SAssn}
      (hP : AssnClosed Γ H P) :
      CSLHoare Γ H P .skip P
  -- Variable assignment rule `{P[e/x]} x := e {P}`.
  | assign {H : List LockId} {P : SAssn} {x : Var} {e : Expr}
      (hx : ¬ IsUnheldOwned Γ H x) (he : ExprClosed Γ H e) (hP : AssnClosed Γ H P) :
      CSLHoare Γ H (assnSubst P x e) (.assign x e) P
  -- Fractional-permission heap lookup `{e ↦_π v} x := [e] {(e ↦_π v) ∧ (x = v)}`.
  | lookup {H : List LockId} {x : Var} {e : Expr} {π : Perm} {v : Val}
      (hx : ¬ IsUnheldOwned Γ H x) (he : ExprClosed Γ H e) (hno : x ∉ exprVars e) :
      CSLHoare Γ H (ptsTo π e (Expr.lit v)) (.lookup x e)
        (assnAnd (ptsTo π e (Expr.lit v)) (assnProp (fun s => s x = v)))
  -- Exclusive heap mutation `{e₁ ↦_full v} [e₁] := e₂ {e₁ ↦_full e₂}`.
  | mutate {H : List LockId} {e₁ e₂ : Expr} {v : Val}
      (he₁ : ExprClosed Γ H e₁) (he₂ : ExprClosed Γ H e₂) :
      CSLHoare Γ H (ptsTo Perm.full e₁ (Expr.lit v)) (.mutate e₁ e₂) (ptsTo Perm.full e₁ e₂)
  -- Fresh heap allocation `{emp} x := alloc(e) {x ↦_full e}`.
  | alloc {H : List LockId} {x : Var} {e : Expr}
      (hx : ¬ IsUnheldOwned Γ H x) (he : ExprClosed Γ H e) (hno : x ∉ exprVars e) :
      CSLHoare Γ H assnEmp (.alloc x e) (ptsTo Perm.full (Expr.var x) e)
  -- Exclusive heap disposal `{e ↦_full v} dispose(e) {emp}`.
  | dispose {H : List LockId} {e : Expr} {v : Val}
      (he : ExprClosed Γ H e) :
      CSLHoare Γ H (ptsTo Perm.full e (Expr.lit v)) (.dispose e) assnEmp
  -- Sequential composition rule.
  | seq {H : List LockId} {P M Q : SAssn} {c₁ c₂ : CCmd}
      (h₁ : CSLHoare Γ H P c₁ M) (h₂ : CSLHoare Γ H M c₂ Q) :
      CSLHoare Γ H P (.seq c₁ c₂) Q
  -- Conditional branching rule.
  | ite {H : List LockId} {P Q : SAssn} {b : BExpr} {c₁ c₂ : CCmd}
      (hb : BExprClosed Γ H b) (hP : AssnClosed Γ H P)
      (h₁ : CSLHoare Γ H (assnAnd P (assnBool b)) c₁ Q)
      (h₂ : CSLHoare Γ H (assnAnd P (assnBool (.not b))) c₂ Q) :
      CSLHoare Γ H P (.ite b c₁ c₂) Q
  -- While loop invariant rule.
  | whileDo {H : List LockId} {P : SAssn} {b : BExpr} {c : CCmd}
      (hb : BExprClosed Γ H b) (hP : AssnClosed Γ H P)
      (hbody : CSLHoare Γ H (assnAnd P (assnBool b)) c P) :
      CSLHoare Γ H P (.whileDo b c) (assnAnd P (assnBool (.not b)))
  -- Frame rule (`CSL-Frame`): preserve frame `R` independent of `modVars c`.
  | frame {H : List LockId} {P Q R : SAssn} {c : CCmd}
      (hR : AssnClosed Γ H R) (hmod : ∀ x ∈ modVars c, IndepVar R x)
      (h : CSLHoare Γ H P c Q) :
      CSLHoare Γ H (sepConj P R) c (sepConj Q R)
  -- Rule of consequence.
  | conseq {H : List LockId} {P P' Q' Q : SAssn} {c : CCmd}
      (hP : assnEntails P P') (hQ : assnEntails Q' Q)
      (h : CSLHoare Γ H P' c Q') :
      CSLHoare Γ H P c Q
  -- Existential elimination rule (over any inhabited witness type `α`).
  | existsE {α : Type} [Nonempty α] {H : List LockId} {P : α → SAssn} {Q : SAssn} {c : CCmd}
      (h : ∀ a, CSLHoare Γ H (P a) c Q) :
      CSLHoare Γ H (assnExists P) c Q
  -- Disjunction rule.
  | disj {H : List LockId} {P₁ P₂ Q : SAssn} {c : CCmd}
      (h₁ : CSLHoare Γ H P₁ c Q) (h₂ : CSLHoare Γ H P₂ c Q) :
      CSLHoare Γ H (assnOr P₁ P₂) c Q
  -- Precision-gated Conjunction rule (`CSL-Conj`).
  | conj {H : List LockId} {P₁ P₂ Q₁ Q₂ : SAssn} {c : CCmd}
      (hprec : PreciseLockEnv Γ)
      (h₁ : CSLHoare Γ H P₁ c Q₁) (h₂ : CSLHoare Γ H P₂ c Q₂) :
      CSLHoare Γ H (assnAnd P₁ P₂) c (assnAnd Q₁ Q₂)
  -- Disjoint Concurrency rule (`CSL-Par`).
  | par {H : List LockId} {P₁ P₂ Q₁ Q₂ : SAssn} {c₁ c₂ : CCmd}
      (h₁ : CSLHoare Γ H P₁ c₁ Q₁) (h₂ : CSLHoare Γ H P₂ c₂ Q₂)
      (hd₁ : ∀ x ∈ modVars c₁, ¬ IsUnheldOwned Γ H x → x ∉ cmdVars c₂ ∧ IndepVar Q₂ x)
      (hd₂ : ∀ x ∈ modVars c₂, ¬ IsUnheldOwned Γ H x → x ∉ cmdVars c₁ ∧ IndepVar Q₁ x) :
      CSLHoare Γ H (sepConj P₁ P₂) (.par c₁ c₂) (sepConj Q₁ Q₂)
  -- Conditional Critical Region / Resource-Invariant rule (`CSL-With`).
  | withLock {H : List LockId} {r : LockId} {b : BExpr} {P Q : SAssn} {c : CCmd}
      (hr : r ∈ Γ.locks) (hrH : r ∉ H)
      (hb : BExprClosed Γ (r :: H) b) (hP : AssnClosed Γ H P) (hQ : AssnClosed Γ H Q)
      (hbody : CSLHoare Γ (r :: H) (assnAnd (sepConj P (Γ.inv r)) (assnBool b)) c
        (sepConj Q (Γ.inv r))) :
      CSLHoare Γ H P (.withLock r b c) Q

/-- Derived convenience form of `CSL-Par` matching the standard side condition
    `Disjoint (modVars c₁) (cmdVars c₂ ∪ fv Q₂)` and symmetric for `c₂`. -/
theorem csl_par_disjoint {Γ : LockEnv} {H : List LockId} {P₁ P₂ Q₁ Q₂ : SAssn} {c₁ c₂ : CCmd}
    (h₁ : CSLHoare Γ H P₁ c₁ Q₁) (h₂ : CSLHoare Γ H P₂ c₂ Q₂)
    (hd₁ : DisjointVars (modVars c₁) (cmdVars c₂)) (hQ₂ : ∀ x ∈ modVars c₁, IndepVar Q₂ x)
    (hd₂ : DisjointVars (modVars c₂) (cmdVars c₁)) (hQ₁ : ∀ x ∈ modVars c₂, IndepVar Q₁ x) :
    CSLHoare Γ H (sepConj P₁ P₂) (.par c₁ c₂) (sepConj Q₁ Q₂) :=
  CSLHoare.par h₁ h₂
    (fun x hx _ => ⟨hd₁ x hx, hQ₂ x hx⟩)
    (fun x hx _ => ⟨hd₂ x hx, hQ₁ x hx⟩)

/-- Every derivable `CSLHoare Γ H P c Q` command is `WellScoped Γ H c`. -/
theorem csl_wellScoped {Γ : LockEnv} {H : List LockId} {P Q : SAssn} {c : CCmd}
    (h : CSLHoare Γ H P c Q) : WellScoped Γ H c := by
  induction h with
  | skip _ => trivial
  | assign hx he _ => exact ⟨hx, he⟩
  | lookup hx he _ => exact ⟨hx, he⟩
  | mutate he₁ he₂ => exact ⟨he₁, he₂⟩
  | alloc hx he _ => exact ⟨hx, he⟩
  | dispose he => exact he
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ite hb _ _ _ ih₁ ih₂ => exact ⟨hb, ih₁, ih₂⟩
  | whileDo hb _ _ ih => exact ⟨hb, ih⟩
  | frame _ _ _ ih => exact ih
  | conseq _ _ _ ih => exact ih
  | @existsE α hne _ _ _ _ _ ih =>
      exact ih (Classical.choice hne)
  | disj _ _ ih₁ _ => exact ih₁
  | conj _ _ _ ih₁ _ => exact ih₁
  | par _ _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | withLock hr hrH hb _ _ _ ih => exact ⟨hr, hrH, hb, ih⟩

/-- Every derivable `CSLHoare Γ H P c Q` command is a user-written program (`UserCmd c`). -/
theorem csl_userCmd {Γ : LockEnv} {H : List LockId} {P Q : SAssn} {c : CCmd}
    (h : CSLHoare Γ H P c Q) : UserCmd c := by
  induction h with
  | skip _ => trivial
  | assign _ _ _ => trivial
  | lookup _ _ _ => trivial
  | mutate _ _ => trivial
  | alloc _ _ _ => trivial
  | dispose _ => trivial
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ite _ _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | whileDo _ _ _ ih => exact ih
  | frame _ _ _ ih => exact ih
  | conseq _ _ _ ih => exact ih
  | @existsE α hne _ _ _ _ _ ih => exact ih (Classical.choice hne)
  | disj _ _ ih₁ _ => exact ih₁
  | conj _ _ _ ih₁ _ => exact ih₁
  | par _ _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | withLock _ _ _ _ _ _ ih => exact ih

/-- **Core Operational Soundness Lemma (Vafeiadis 2011):**
    Every `CSLHoare Γ H P c Q` derivation validates `Safe n Γ H c s h Q` for all step indices `n`
    and all initial states `(s, h)` satisfying `P s h`. -/
theorem csl_safe_soundness {Γ : LockEnv} {H : List LockId} {P Q : SAssn} {c : CCmd}
    (hderiv : CSLHoare Γ H P c Q) :
    ∀ n s h, P s h → Safe n Γ H c s h Q := by
  induction hderiv with
  | skip hP => intro n s h hp; exact safe_skip hP hp
  | assign hx he hP => intro n s h hp; exact safe_assign hx he hP hp
  | lookup hx he hno => intro n s h hp; exact safe_lookup hx he hno hp
  | mutate he₁ he₂ => intro n s h hp; exact safe_mutate he₁ he₂ hp
  | alloc hx he hno => intro n s h hp; exact safe_alloc hx he hno hp
  | dispose he => intro n s h hp; exact safe_dispose he hp
  | seq _ _ ih₁ ih₂ =>
      intro n s h hp
      exact safe_seq_le (fun j _ s' h' hm => ih₂ j s' h' hm) (ih₁ n s h hp)
  | ite _ hP _ _ ih₁ ih₂ =>
      intro n s h hp
      exact safe_ite hP ih₁ ih₂ hp
  | whileDo hb hP _ ih =>
      intro n s h hp
      exact safe_whileDo hb hP ih hp
  | frame hR hmod hsub ih =>
      rintro n s h ⟨h₁, h₂, ha, hp, hr⟩
      exact safe_frame hR (csl_wellScoped hsub) hmod ha hr (ih n s h₁ hp)
  | conseq hP hQ _ ih =>
      intro n s h hp
      exact safe_conseq hQ (ih n s h (hP s h hp))
  | existsE _ ih =>
      rintro n s h ⟨a, hp⟩
      exact ih a n s h hp
  | disj _ _ ih₁ ih₂ =>
      rintro n s h (hp₁ | hp₂)
      · exact ih₁ n s h hp₁
      · exact ih₂ n s h hp₂
  | conj hprec _ _ ih₁ ih₂ =>
      rintro n s h ⟨hp₁, hp₂⟩
      exact safe_conj hprec (ih₁ n s h hp₁) (ih₂ n s h hp₂)
  | par h₁ h₂ hd₁ hd₂ ih₁ ih₂ =>
      rintro n s h ⟨h₁', h₂', ha, hp₁, hp₂⟩
      exact safe_par (csl_wellScoped h₁) (csl_wellScoped h₂) hd₁ hd₂ ha
        (ih₁ n s h₁' hp₁) (ih₂ n s h₂' hp₂)
  | withLock hr _ _ hP hQ _ ih =>
      intro n s h hp
      exact safe_withLock hr hP hQ ih hp

/-! ## Section 6: Flagship Theorem 1 — Operational Soundness & Data-Race Freedom -/

/-- Multi-step execution invariant lifting `Safe (k + 1)` across `CStepN k`. -/
theorem safe_stepN_preserve {Γ : LockEnv} {Q : SAssn} :
    ∀ {k : Nat} {c c' : CCmd} {s s' : Store} {h h_J h_tot : PHeap}
      {m' : Mem} {L L' : LockState},
      RuntimeCmd c →
      LockStateExact L c →
      iterSep (freeLocks Γ L) Γ.inv s h_J →
      HeapAdd h h_J h_tot →
      Safe (k + 1) Γ [] c s h Q →
      CStepN k c s h_tot.erasePerm L c' s' m' L' →
      ∃ h' h_J' h_tot',
        RuntimeCmd c' ∧
        LockStateExact L' c' ∧
        HeapAdd h' h_J' h_tot' ∧
        h_tot'.erasePerm = m' ∧
        iterSep (freeLocks Γ L') Γ.inv s' h_J' ∧
        Safe 1 Γ [] c' s' h' Q := by
  intro k
  induction k with
  | zero =>
      intro c c' s s' h h_J h_tot m' L L' hrun hex hJ ha hsafe hsteps
      cases hsteps
      exact ⟨h, h_J, h_tot, hrun, hex, ha, rfl, hJ, hsafe⟩
  | succ j ih =>
      intro c c' s s' h h_J h_tot m' L L' hrun hex hJ ha hsafe hsteps
      cases hsteps with
      | step hst hrest =>
          have hL : LockConsistent L [] c :=
            ⟨by simpa using hex.1, fun r hr => (hex.2 r).mpr (by simpa using hr)⟩
          have hstep := (hsafe s (storeEnvCompat_refl Γ [] c s)).2.2.2.2
          rcases hstep L h_J h_tot empHeap h_tot _ _ _ _ hL hJ ha (heapAdd_emp_right h_tot) hst with
            ⟨h₁, h_J₁, h_hj₁, h_tot₁, ha₁, ha₂, hm₁, _, hJ₁, hsafe₁⟩
          have htot_eq : h_hj₁ = h_tot₁ := heapAdd_unique (heapAdd_emp_right h_hj₁) ha₂
          subst htot_eq
          have hrun₁ : RuntimeCmd _ := cstep_preserves_runtimeCmd hrun hst
          have hex₁ : LockStateExact _ _ := cstep_preserves_lockStateExact hrun hex hst
          rw [← hm₁] at hrest
          exact ih hrun₁ hex₁ hJ₁ ha₁ hsafe₁ hrest

/-- **Flagship Theorem 1 (Soundness of Concurrent Separation Logic — O'Hearn 2007 / Vafeiadis 2011):**
    Every top-level CSL derivation `CSLHoare Γ [] P c Q` guarantees across ALL concurrent
    interleavings starting from `P s₀ h₀`, initial free locks `lockFreeAll`, and lock-pool heap
    `h_J0` satisfying `⊛_{r ∈ Γ.locks} Γ.inv r` with `h₀ ⊕ h_J0 = h_tot0`:
    1. **Memory Safety:** `¬ MemFault c' s' m'` (zero dangling reads, writes, or double-frees),
    2. **Data-Race Freedom (DRF):** `¬ HasRace c' s'` (zero concurrent write–write or read–write
       conflicts on any heap location),
    3. **Partial-Correctness Postcondition:** If `c' = skip`, then all locks are free
       (`L' = lockFreeAll`) and there exists a permission heap `h_tot'` erasing to `m'` satisfying
       `Q ∗ ⊛_{r ∈ Γ.locks} Γ.inv r`. -/
theorem ohearn07_csl_soundness {Γ : LockEnv} {P Q : SAssn} {c : CCmd}
    (hderiv : CSLHoare Γ [] P c Q)
    {s₀ : Store} {h₀ h_J0 h_tot0 : PHeap}
    (hP : P s₀ h₀)
    (hJ0 : iterSep Γ.locks Γ.inv s₀ h_J0)
    (hadd0 : HeapAdd h₀ h_J0 h_tot0)
    {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState}
    (hreach : CStepStar c s₀ h_tot0.erasePerm lockFreeAll c' s' m' L') :
    (¬ MemFault c' s' m') ∧
    (¬ HasRace c' s') ∧
    (c' = CCmd.skip →
      L' = lockFreeAll ∧
      ∃ h_tot', h_tot'.erasePerm = m' ∧ sepConj Q (iterSep Γ.locks Γ.inv) s' h_tot') := by
  rcases hreach with ⟨k, hk⟩
  have huser : UserCmd c := csl_userCmd hderiv
  have hrun : RuntimeCmd c := userCmd_runtimeCmd huser
  have hnil : heldLocks c = [] := userCmd_heldLocks_nil huser
  have hex0 : LockStateExact lockFreeAll c :=
    ⟨by rw [hnil]; exact List.nodup_nil, fun r => by simp [lockFreeAll, hnil]⟩
  have hJ0' : iterSep (freeLocks Γ lockFreeAll) Γ.inv s₀ h_J0 := by
    rw [freeLocks_lockFreeAll]; exact hJ0
  have hsafe0 : Safe (k + 1) Γ [] c s₀ h₀ Q := csl_safe_soundness hderiv (k + 1) s₀ h₀ hP
  rcases safe_stepN_preserve hrun hex0 hJ0' hadd0 hsafe0 hk with
    ⟨h', h_J', h_tot', _, hex', ha', hm', hJ', hsafe1⟩
  rcases hsafe1 s' (storeEnvCompat_refl Γ [] c' s') with
    ⟨hskip, hnorace, hread, hwrite, _⟩
  refine ⟨?_, hnorace, ?_⟩
  · rw [← hm']
    exact not_memFault_of_access_owned ⟨h_J', ha'⟩ hread hwrite
  · intro hceq
    subst hceq
    have hLfree : L' = lockFreeAll := by
      funext r
      cases hLr : L' r with
      | false => rfl
      | true =>
          have hm : r ∈ heldLocks CCmd.skip := (hex'.2 r).mp hLr
          simp [heldLocks] at hm
    subst hLfree
    rw [freeLocks_lockFreeAll] at hJ'
    exact ⟨rfl, h_tot', hm', ⟨h', h_J', ha', hskip rfl, hJ'⟩⟩

/-- Direct Data-Race Freedom corollary of `ohearn07_csl_soundness`. -/
theorem ohearn07_csl_drf_corollary {Γ : LockEnv} {P Q : SAssn} {c : CCmd}
    (hderiv : CSLHoare Γ [] P c Q)
    {s₀ : Store} {h₀ h_J0 h_tot0 : PHeap}
    (hP : P s₀ h₀) (hJ0 : iterSep Γ.locks Γ.inv s₀ h_J0) (hadd0 : HeapAdd h₀ h_J0 h_tot0)
    {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState}
    (hreach : CStepStar c s₀ h_tot0.erasePerm lockFreeAll c' s' m' L') :
    ¬ HasRace c' s' :=
  (ohearn07_csl_soundness hderiv hP hJ0 hadd0 hreach).2.1

/-- Direct Memory-Safety corollary of `ohearn07_csl_soundness`. -/
theorem ohearn07_csl_memory_safety_corollary {Γ : LockEnv} {P Q : SAssn} {c : CCmd}
    (hderiv : CSLHoare Γ [] P c Q)
    {s₀ : Store} {h₀ h_J0 h_tot0 : PHeap}
    (hP : P s₀ h₀) (hJ0 : iterSep Γ.locks Γ.inv s₀ h_J0) (hadd0 : HeapAdd h₀ h_J0 h_tot0)
    {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState}
    (hreach : CStepStar c s₀ h_tot0.erasePerm lockFreeAll c' s' m' L') :
    ¬ MemFault c' s' m' :=
  (ohearn07_csl_soundness hderiv hP hJ0 hadd0 hreach).1

/-- Direct Postcondition corollary of `ohearn07_csl_soundness` on terminating runs. -/
theorem ohearn07_csl_postcondition_corollary {Γ : LockEnv} {P Q : SAssn} {c : CCmd}
    (hderiv : CSLHoare Γ [] P c Q)
    {s₀ : Store} {h₀ h_J0 h_tot0 : PHeap}
    (hP : P s₀ h₀) (hJ0 : iterSep Γ.locks Γ.inv s₀ h_J0) (hadd0 : HeapAdd h₀ h_J0 h_tot0)
    {s' : Store} {m' : Mem} {L' : LockState}
    (hterm : CStepStar c s₀ h_tot0.erasePerm lockFreeAll .skip s' m' L') :
    L' = lockFreeAll ∧
    ∃ h_tot', h_tot'.erasePerm = m' ∧ sepConj Q (iterSep Γ.locks Γ.inv) s' h_tot' :=
  (ohearn07_csl_soundness hderiv hP hJ0 hadd0 hterm).2.2 rfl

end PNP.OH07ConcurrentSepLogicCore

