/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OH07ConcurrentSepLogicCore

/-!
# Producer–Consumer Ownership Transfer, Fractional Read-Sharing, and Sharpness (O'Hearn 2007)

This module proves **Flagship Theorem 2** (O'Hearn 2007 §4 pointer-transferring 1-slot bounded
buffer and Bornat–Calcagno–O'Hearn–Parkinson concurrent fractional read-sharing) and
**Flagship Theorem 3** (exact sharpness: Reynolds' imprecise resource-invariant counterexample
showing why `Precise (Γ.inv r)` is indispensable for CSL's Conjunction Rule, together with
write–write and write–read data-race underivability witnesses), plus kernel-checked `rfl`/`decide`
concrete interleaving traces.

## Main Definitions

- `bufInv`, `bufLockEnv`, `prodCmd`, `consCmd`, `prodConsCmd`: O'Hearn's 1-slot pointer-transfer
  buffer with lock invariant `I_buf := (full = 0 ∧ emp) ∨ (full = 1 ∧ ∃ p v, buf ↦ p ∗ p ↦ v)`.
- `parReadCmd`: Concurrent read-sharing benchmark `x := [l] ‖ y := [l]` splitting `full = half + half`.
- `writeWriteRaceCmd`, `writeReadRaceCmd`: Concrete conflicting concurrent mutation benchmarks.
- `badInv`, `badLockEnv`, `CSLHoareUnrestricted`: Reynolds' non-precise invariant
  `I_bad := emp ∨ (0 ↦ 0)` and the unrestricted CSL proof system omitting `PreciseLockEnv` on `conj`.
- `ConcreteState`, `StepAction`, `execStep`, `execTrace`: Computable concrete interleaving trace
  interpreter proved sound with respect to `CStepStar`.

## Main Theorems

- **Flagship Theorem 2A (`ohearn07_prodCons_ownership_transfer`):** Derives
  `CSLHoare bufLockEnv [] assnEmp (prodConsCmd v₀) assnEmp` via `CSL-Par` + `CSL-With` and proves
  zero memory faults, zero data races, lock release, and exact zero-leak empty-memory termination
  (`s' varFull = 0 ∧ m' = emptyMem`) across ALL concurrent interleavings.
- **Flagship Theorem 2B (`ohearn07_parRead_fractional_sharing`):** Derives
  `{l ↦_full v} x := [l] ‖ y := [l] {(l ↦_full v) ∧ (x = v ∧ y = v)}` via fractional splitting and
  proves memory safety, Data-Race Freedom, and exact read-agreement across all interleavings.
- **Flagship Theorem 3 (`ohearn07_sharpness_imprecise_and_races`):**
  1. Proves `¬ Precise badInv`, constructs a derivation in `CSLHoareUnrestricted` of
     `{0 ↦ 0} withLock 0 true skip {(0 ↦ 0) ∧ emp}`, exhibits a concrete 2-step terminating run
     from a valid initial heap, and proves the derived postcondition is unsatisfiable (refuting
     soundness when precision is dropped from `CSL-Conj`).
  2. Proves `[l] := 1 ‖ [l] := 2` and `[l] := 1 ‖ x := [l]` exhibit immediate `HasRace` faults
     and are underivable in `CSLHoare` under `l ↦_full v`.
- **Kernel-Verified Concrete Interleavings:** `trace_prodCons_verified`, `trace_parRead_LR_verified`,
  `trace_parRead_RL_verified`, `witness_writeWriteRace_decide`, `witness_writeReadRace_decide`.

## Prior Art & Credit

The 1-slot pointer-transferring bounded buffer and the non-precise invariant counterexample
(attributed to John C. Reynolds) appear in Peter W. O'Hearn (*Resources, concurrency, and local
reasoning*, *Theoretical Computer Science* **375**(1–3):271–307, May 2007,
`doi:10.1016/j.tcs.2006.12.035`), with fractional permission read-sharing from Bornat, Calcagno,
O'Hearn, and Parkinson (POPL 2005) and precision analysis in Brookes (TCS 2007) and Vafeiadis
(CONCUR 2011).
-/

namespace PNP.OH07DataRaceFreedomAndBufferTheorem

open PNP.OH07ParallelHeapAndPermCore
open PNP.OH07ConcurrentSepLogicCore

/-! ## Section 1: Benchmark A — Producer–Consumer 1-Slot Pointer-Transferring Buffer -/

/-- Variable ID for the lock-protected buffer fullness flag (`0` = empty, `1` = full). -/
def varFull : Var := 0

/-- Variable ID for the lock-protected buffer slot pointer (`buf`). -/
def varBuf : Var := 1

/-- Producer thread-local variable holding the allocated payload address `x`. -/
def varX : Var := 2

/-- Producer thread-local variable holding the allocated slot cell address `slot`. -/
def varSlot : Var := 3

/-- Consumer thread-local variable receiving the transferred slot address `slotC`. -/
def varSlotC : Var := 4

/-- Consumer thread-local variable receiving the dereferenced payload pointer `y`. -/
def varY : Var := 5

/-- Consumer thread-local variable receiving the dereferenced payload value `z`. -/
def varZ : Var := 6

/-- Lock identifier protecting the 1-slot bounded buffer. -/
def bufLock : LockId := 0

/-- O'Hearn (2007 §4) 1-slot bounded buffer resource invariant:
    `I_buf := (full = 0 ∧ emp) ∨ (full = 1 ∧ ∃ p v, buf ↦_full p ∗ p ↦_full v)`. -/
def bufInv : SAssn :=
  assnOr
    (assnAnd (assnProp (fun s => s varFull = 0)) assnEmp)
    (assnAnd (assnProp (fun s => s varFull = 1))
      (assnExists (fun p => assnExists (fun v =>
        sepConj (ptsTo Perm.full (.var varBuf) (.lit p))
                (ptsTo Perm.full (.lit p) (.lit v))))))

/-- `bufInv` is a `Precise` assertion: the mutually exclusive `full = 0` / `full = 1` guards and
    the two-hop pointer chain uniquely pin the resource heap inside any containing heap. -/
theorem precise_bufInv : Precise bufInv := by
  apply precise_disjoint_or
  · intro s h0 h1
    rw [h0] at h1
    exact Nat.zero_ne_one h1
  · exact precise_emp
  · exact precise_exists_ptsTo_chain (.var varBuf)

/-- `bufInv` depends only on the lock-owned variables `varFull` and `varBuf`. -/
theorem indepVar_bufInv {x : Var} (hfull : x ≠ varFull) (hbuf : x ≠ varBuf) :
    IndepVar bufInv x := by
  apply indepVar_or
  · apply indepVar_and
    · exact indepVar_prop (fun _ _ => by simp [hfull.symm])
    · exact indepVar_emp x
  · apply indepVar_and
    · exact indepVar_prop (fun _ _ => by simp [hfull.symm])
    · apply indepVar_exists; intro p
      apply indepVar_exists; intro v
      apply indepVar_sepConj
      · exact indepVar_ptsTo (by simp [exprVars, hbuf]) (by simp [exprVars])
      · exact indepVar_ptsTo (by simp [exprVars]) (by simp [exprVars])

/-- Resource-invariant environment for the 1-slot bounded buffer (`bufLock` owns `[varFull, varBuf]`). -/
def bufLockEnv : LockEnv where
  locks := [bufLock]
  locks_nodup := List.nodup_singleton bufLock
  inv := fun _ => bufInv
  owned := fun r => if r = bufLock then [varFull, varBuf] else []
  owned_disjoint := by
    intro r₁ r₂ hne x hx₁ hx₂
    by_cases h₁ : r₁ = bufLock <;> by_cases h₂ : r₂ = bufLock
    · exact hne (h₁.trans h₂.symm)
    · simp [h₂] at hx₂
    · simp [h₁] at hx₁
    · simp [h₁] at hx₁
  inv_closed := by
    intro r hr x hx
    simp only [List.mem_singleton] at hr
    subst hr
    simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact indepVar_bufInv hx.1 hx.2

/-- `bufLockEnv` is a `PreciseLockEnv`. -/
theorem preciseLockEnv_bufLockEnv : PreciseLockEnv bufLockEnv := by
  intro r hr
  simp only [bufLockEnv, List.mem_singleton] at hr
  subst hr
  exact precise_bufInv

/-- Inside `[bufLock]`, no variable is unheld-owned in `bufLockEnv`. -/
theorem not_isUnheldOwned_bufLock_held (x : Var) :
    ¬ IsUnheldOwned bufLockEnv [bufLock] x := by
  rintro ⟨r, hr, hrH, _⟩
  simp only [bufLockEnv, List.mem_singleton] at hr
  subst hr
  exact hrH (by simp)

/-- Outside locks (`H = []`), any variable distinct from `varFull` and `varBuf` is not unheld-owned. -/
theorem not_isUnheldOwned_bufLock_nil {x : Var} (hf : x ≠ varFull) (hb : x ≠ varBuf) :
    ¬ IsUnheldOwned bufLockEnv [] x := by
  rintro ⟨r, hr, _, hx⟩
  simp only [bufLockEnv, List.mem_singleton] at hr
  subst hr
  simp [bufLockEnv, hf, hb] at hx

/-- Producer command: allocates payload cell `x ↦ v₀` and slot cell `slot ↦ x`, then acquires
    `bufLock` when `full = 0` and transfers ownership of both cells into `bufInv`. -/
def prodCmd (v₀ : Val) : CCmd :=
  .seq (.alloc varX (.lit v₀))
    (.seq (.alloc varSlot (.var varX))
      (.withLock bufLock (.eq (.var varFull) (.lit 0))
        (.seq (.assign varBuf (.var varSlot))
              (.assign varFull (.lit 1)))))

/-- Consumer command: acquires `bufLock` when `full = 1`, extracts ownership of `slotC ↦ p ∗ p ↦ v`
    out of `bufInv`, reads `y := [slotC]`, disposes `slotC`, reads `z := [y]`, and disposes `y`. -/
def consCmd : CCmd :=
  .seq
    (.withLock bufLock (.eq (.var varFull) (.lit 1))
      (.seq (.assign varSlotC (.var varBuf))
            (.assign varFull (.lit 0))))
    (.seq (.lookup varY (.var varSlotC))
      (.seq (.dispose (.var varSlotC))
        (.seq (.lookup varZ (.var varY))
              (.dispose (.var varY)))))

/-- Parallel Producer–Consumer 1-slot pointer-transferring buffer benchmark (`prodCmd v₀ ‖ consCmd`). -/
def prodConsCmd (v₀ : Val) : CCmd :=
  .par (prodCmd v₀) consCmd

/-- CSL derivation for the Producer thread: starts with `emp`, allocates and transfers ownership
    of `slot ↦ x ∗ x ↦ v₀` into `bufInv`, returning `emp`. -/
theorem prod_csl (v₀ : Val) : CSLHoare bufLockEnv [] assnEmp (prodCmd v₀) assnEmp := by
  have hx_not : ¬ IsUnheldOwned bufLockEnv [] varX :=
    not_isUnheldOwned_bufLock_nil (by decide) (by decide)
  have hslot_not : ¬ IsUnheldOwned bufLockEnv [] varSlot :=
    not_isUnheldOwned_bufLock_nil (by decide) (by decide)
  have he_lit : ExprClosed bufLockEnv [] (.lit v₀) := fun _ hm => by simp [exprVars] at hm
  have he_varX : ExprClosed bufLockEnv [] (.var varX) := fun y hy => by
    simp only [exprVars, List.mem_singleton] at hy; subst hy; exact hx_not
  have he_varSlot : ExprClosed bufLockEnv [] (.var varSlot) := fun y hy => by
    simp only [exprVars, List.mem_singleton] at hy; subst hy; exact hslot_not
  -- Step 1: `varX := alloc(v₀)`
  have h1 : CSLHoare bufLockEnv [] assnEmp (.alloc varX (.lit v₀))
      (ptsTo Perm.full (.var varX) (.lit v₀)) :=
    CSLHoare.alloc hx_not he_lit (by simp [exprVars])
  -- Step 2: `varSlot := alloc(varX)` framed with `varX ↦_full v₀`
  have h2_core : CSLHoare bufLockEnv [] assnEmp (.alloc varSlot (.var varX))
      (ptsTo Perm.full (.var varSlot) (.var varX)) :=
    CSLHoare.alloc hslot_not he_varX (by decide)
  have h2 : CSLHoare bufLockEnv [] (ptsTo Perm.full (.var varX) (.lit v₀))
      (.alloc varSlot (.var varX))
      (sepConj (ptsTo Perm.full (.var varSlot) (.var varX))
               (ptsTo Perm.full (.var varX) (.lit v₀))) := by
    apply CSLHoare.conseq (fun s h hp => (sepConj_emp_left _ s h).mpr hp) (assnEntails_refl _)
    apply CSLHoare.frame (assnClosed_ptsTo he_varX he_lit)
    · intro y hy
      simp only [modVars, List.mem_singleton] at hy
      subst hy
      exact indepVar_ptsTo (by decide) (by simp [exprVars])
    · exact h2_core
  -- Step 3: `withLock bufLock (full = 0) do (buf := slot; full := 1)`
  let P_own : SAssn :=
    sepConj (ptsTo Perm.full (.var varSlot) (.var varX))
            (ptsTo Perm.full (.var varX) (.lit v₀))
  have hP_closed : AssnClosed bufLockEnv [] P_own :=
    assnClosed_sepConj (assnClosed_ptsTo he_varSlot he_varX) (assnClosed_ptsTo he_varX he_lit)
  have h3 : CSLHoare bufLockEnv [] P_own
      (.withLock bufLock (.eq (.var varFull) (.lit 0))
        (.seq (.assign varBuf (.var varSlot)) (.assign varFull (.lit 1))))
      assnEmp := by
    apply CSLHoare.withLock (by simp [bufLockEnv]) (by simp)
      (fun x _ => not_isUnheldOwned_bufLock_held x) hP_closed (assnClosed_emp _ _)
    have ha_full : CSLHoare bufLockEnv [bufLock]
        (assnSubst (sepConj assnEmp bufInv) varFull (.lit 1))
        (.assign varFull (.lit 1)) (sepConj assnEmp bufInv) :=
      CSLHoare.assign (not_isUnheldOwned_bufLock_held varFull)
        (fun x _ => not_isUnheldOwned_bufLock_held x)
        (fun x hx => False.elim (not_isUnheldOwned_bufLock_held x hx))
    have ha_buf : CSLHoare bufLockEnv [bufLock]
        (assnSubst (assnSubst (sepConj assnEmp bufInv) varFull (.lit 1)) varBuf (.var varSlot))
        (.assign varBuf (.var varSlot))
        (assnSubst (sepConj assnEmp bufInv) varFull (.lit 1)) :=
      CSLHoare.assign (not_isUnheldOwned_bufLock_held varBuf)
        (fun x _ => not_isUnheldOwned_bufLock_held x)
        (fun x hx => False.elim (not_isUnheldOwned_bufLock_held x hx))
    apply CSLHoare.conseq _ (assnEntails_refl _) (CSLHoare.seq ha_buf ha_full)
    rintro s h ⟨⟨h_p, h_i, ha_pi, ⟨h_s, h_x, ha_sx, hp_s, hp_x⟩, hinv⟩, hguard⟩
    have hsfull : s varFull = 0 := of_decide_eq_true hguard
    have h_i_emp : h_i = empHeap := by
      rcases hinv with ⟨_, hemp⟩ | ⟨h1, _⟩
      · exact hemp
      · change s varFull = 1 at h1
        rw [hsfull] at h1; exact False.elim (Nat.zero_ne_one h1)
    subst h_i_emp
    have hp_eq : h_p = h := heapAdd_unique (heapAdd_emp_right h_p) ha_pi
    subst h_p
    rw [ptsTo] at hp_s hp_x
    subst hp_s; subst hp_x
    unfold assnSubst
    refine ⟨empHeap, h, heapAdd_emp_left h, rfl, Or.inr ⟨?_, ?_⟩⟩
    · change storeUpdate (storeUpdate s varBuf (evalExpr (.var varSlot) s)) varFull 1 varFull = 1
      simp
    · refine ⟨s varX, v₀, singletonHeap (s varSlot) Perm.full (s varX),
        singletonHeap (s varX) Perm.full v₀, ha_sx, ?_, ?_⟩
      · rw [ptsTo]; simp [evalExpr, varFull, varBuf]
      · rw [ptsTo]; simp [evalExpr]
  exact CSLHoare.seq h1 (CSLHoare.seq h2 h3)

/-- Payload ownership assertion extracted by the Consumer from `bufInv`:
    `∃ p v, slotC ↦_full p ∗ p ↦_full v`. -/
def consPayload : SAssn :=
  assnExists (fun p => assnExists (fun v =>
    sepConj (ptsTo Perm.full (.var varSlotC) (.lit p))
            (ptsTo Perm.full (.lit p) (.lit v))))

/-- CSL derivation for the Consumer thread: starts with `emp`, extracts ownership of the
    2-cell chain from `bufInv`, reads both cells, disposes both cells, and returns `emp`. -/
theorem cons_csl : CSLHoare bufLockEnv [] assnEmp consCmd assnEmp := by
  have hsc_not : ¬ IsUnheldOwned bufLockEnv [] varSlotC :=
    not_isUnheldOwned_bufLock_nil (by decide) (by decide)
  have hy_not : ¬ IsUnheldOwned bufLockEnv [] varY :=
    not_isUnheldOwned_bufLock_nil (by decide) (by decide)
  have hz_not : ¬ IsUnheldOwned bufLockEnv [] varZ :=
    not_isUnheldOwned_bufLock_nil (by decide) (by decide)
  have he_sc : ExprClosed bufLockEnv [] (.var varSlotC) := fun y hy => by
    simp only [exprVars, List.mem_singleton] at hy; subst hy; exact hsc_not
  have he_y : ExprClosed bufLockEnv [] (.var varY) := fun y hy => by
    simp only [exprVars, List.mem_singleton] at hy; subst hy; exact hy_not
  have hQ_closed : AssnClosed bufLockEnv [] consPayload := by
    apply assnClosed_exists; intro p
    apply assnClosed_exists; intro v
    apply assnClosed_sepConj
    · exact assnClosed_ptsTo he_sc (fun _ hm => by simp [exprVars] at hm)
    · exact assnClosed_ptsTo (fun _ hm => by simp [exprVars] at hm)
        (fun _ hm => by simp [exprVars] at hm)
  -- Step 1: `withLock bufLock (full = 1) do (slotC := buf; full := 0)`
  have h1 : CSLHoare bufLockEnv [] assnEmp
      (.withLock bufLock (.eq (.var varFull) (.lit 1))
        (.seq (.assign varSlotC (.var varBuf)) (.assign varFull (.lit 0))))
      consPayload := by
    apply CSLHoare.withLock (by simp [bufLockEnv]) (by simp)
      (fun x _ => not_isUnheldOwned_bufLock_held x) (assnClosed_emp _ _) hQ_closed
    have ha_full : CSLHoare bufLockEnv [bufLock]
        (assnSubst (sepConj consPayload bufInv) varFull (.lit 0))
        (.assign varFull (.lit 0)) (sepConj consPayload bufInv) :=
      CSLHoare.assign (not_isUnheldOwned_bufLock_held varFull)
        (fun x _ => not_isUnheldOwned_bufLock_held x)
        (fun x hx => False.elim (not_isUnheldOwned_bufLock_held x hx))
    have ha_sc : CSLHoare bufLockEnv [bufLock]
        (assnSubst (assnSubst (sepConj consPayload bufInv) varFull (.lit 0)) varSlotC (.var varBuf))
        (.assign varSlotC (.var varBuf))
        (assnSubst (sepConj consPayload bufInv) varFull (.lit 0)) :=
      CSLHoare.assign (not_isUnheldOwned_bufLock_held varSlotC)
        (fun x _ => not_isUnheldOwned_bufLock_held x)
        (fun x hx => False.elim (not_isUnheldOwned_bufLock_held x hx))
    apply CSLHoare.conseq _ (assnEntails_refl _) (CSLHoare.seq ha_sc ha_full)
    rintro s h ⟨⟨h_e, h_i, ha_ei, rfl, hinv⟩, hguard⟩
    have hsfull : s varFull = 1 := of_decide_eq_true hguard
    have hi_eq : h_i = h := heapAdd_unique (heapAdd_emp_left h_i) ha_ei
    subst h_i
    rcases hinv with ⟨h0, _⟩ | ⟨_, p, v, h_s, h_x, ha_sx, hp_s, hp_x⟩
    · change s varFull = 0 at h0
      rw [hsfull] at h0; exact False.elim (Nat.one_ne_zero h0)
    · rw [ptsTo] at hp_s hp_x
      subst hp_s; subst hp_x
      unfold assnSubst
      refine ⟨h, empHeap, heapAdd_emp_right h, ⟨p, v, ?_⟩, Or.inl ⟨?_, rfl⟩⟩
      · refine ⟨singletonHeap (s varBuf) Perm.full p, singletonHeap p Perm.full v, ha_sx, ?_, ?_⟩
        · rw [ptsTo]; simp [evalExpr, varFull, varSlotC]
        · rw [ptsTo]; simp [evalExpr]
      · change storeUpdate (storeUpdate s varSlotC (evalExpr (.var varBuf) s)) varFull 0 varFull = 0
        simp
  -- Step 2: `y := [slotC]; dispose(slotC); z := [y]; dispose(y)`
  have h2 : CSLHoare bufLockEnv [] consPayload
      (.seq (.lookup varY (.var varSlotC))
        (.seq (.dispose (.var varSlotC))
          (.seq (.lookup varZ (.var varY)) (.dispose (.var varY)))))
      assnEmp := by
    apply CSLHoare.existsE; intro p
    apply CSLHoare.existsE; intro v
    have hlook1 : CSLHoare bufLockEnv []
        (sepConj (ptsTo Perm.full (.var varSlotC) (.lit p))
                 (ptsTo Perm.full (.lit p) (.lit v)))
        (.lookup varY (.var varSlotC))
        (sepConj (ptsTo Perm.full (.var varSlotC) (.lit p))
                 (ptsTo Perm.full (.var varY) (.lit v))) := by
      apply CSLHoare.conseq (assnEntails_refl _) _
        (CSLHoare.frame
          (assnClosed_ptsTo (fun _ hm => by simp [exprVars] at hm)
            (fun _ hm => by simp [exprVars] at hm))
          (fun x _ => indepVar_ptsTo (by simp [exprVars]) (by simp [exprVars]))
          (CSLHoare.lookup hy_not he_sc (by decide)))
      rintro s h ⟨h₁, h₂, ha, ⟨hp₁, hy⟩, hp₂⟩
      refine ⟨h₁, h₂, ha, hp₁, ?_⟩
      rw [ptsTo] at hp₂ ⊢
      simp only [evalExpr] at hp₂ ⊢
      rw [hy]; exact hp₂
    have hdisp1 : CSLHoare bufLockEnv []
        (sepConj (ptsTo Perm.full (.var varSlotC) (.lit p))
                 (ptsTo Perm.full (.var varY) (.lit v)))
        (.dispose (.var varSlotC))
        (ptsTo Perm.full (.var varY) (.lit v)) := by
      apply CSLHoare.conseq (assnEntails_refl _)
        (fun s h hp => (sepConj_emp_left _ s h).mp hp)
        (CSLHoare.frame
          (assnClosed_ptsTo he_y (fun _ hm => by simp [exprVars] at hm))
          (fun x hx => by simp [modVars] at hx)
          (CSLHoare.dispose he_sc))
    have hlook2 : CSLHoare bufLockEnv []
        (ptsTo Perm.full (.var varY) (.lit v))
        (.lookup varZ (.var varY))
        (ptsTo Perm.full (.var varY) (.lit v)) :=
      CSLHoare.conseq (assnEntails_refl _) (fun _ _ hp => hp.1)
        (CSLHoare.lookup hz_not he_y (by decide))
    have hdisp2 : CSLHoare bufLockEnv []
        (ptsTo Perm.full (.var varY) (.lit v))
        (.dispose (.var varY))
        assnEmp :=
      CSLHoare.dispose he_y
    exact CSLHoare.seq hlook1 (CSLHoare.seq hdisp1 (CSLHoare.seq hlook2 hdisp2))
  exact CSLHoare.seq h1 h2

/-- **CSL Derivation for Producer–Consumer (`CSL-Par` + `CSL-With`):**
    `bufLockEnv; [] ⊢ {emp} prodCmd v₀ ‖ consCmd {emp}`. -/
theorem prodCons_csl (v₀ : Val) :
    CSLHoare bufLockEnv [] assnEmp (prodConsCmd v₀) assnEmp := by
  apply CSLHoare.conseq (fun s h hp => (sepConj_emp_left assnEmp s h).mpr hp)
    (fun s h hp => (sepConj_emp_left assnEmp s h).mp hp)
  apply CSLHoare.par (prod_csl v₀) cons_csl
  · intro x hx hnot
    simp only [prodCmd, modVars, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨by decide, indepVar_emp _⟩
    · exact ⟨by decide, indepVar_emp _⟩
    · exact False.elim (hnot ⟨bufLock, by simp [bufLockEnv], by simp, by simp [bufLockEnv]⟩)
    · exact False.elim (hnot ⟨bufLock, by simp [bufLockEnv], by simp, by simp [bufLockEnv]⟩)
  · intro x hx hnot
    simp only [consCmd, modVars, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false, false_or] at hx
    rcases hx with (rfl | rfl) | rfl | rfl
    · exact ⟨by simp [prodCmd, cmdVars, exprVars, bexprVars, varSlotC, varX, varSlot, varFull, varBuf],
        indepVar_emp _⟩
    · exact False.elim (hnot ⟨bufLock, by simp [bufLockEnv], by simp, by simp [bufLockEnv]⟩)
    · exact ⟨by simp [prodCmd, cmdVars, exprVars, bexprVars, varY, varX, varSlot, varFull, varBuf],
        indepVar_emp _⟩
    · exact ⟨by simp [prodCmd, cmdVars, exprVars, bexprVars, varZ, varX, varSlot, varFull, varBuf],
        indepVar_emp _⟩

/-! ### Exact Zero-Leak Operational Conservation for Producer–Consumer -/

/-- Counts syntactic occurrences of `.assign x (.lit v)` remaining in command `c`. -/
def countAssignLit (x : Var) (v : Val) : CCmd → Nat
  | .assign y (.lit w) => if y = x ∧ w = v then 1 else 0
  | .seq c₁ c₂ => countAssignLit x v c₁ + countAssignLit x v c₂
  | .par c₁ c₂ => countAssignLit x v c₁ + countAssignLit x v c₂
  | .withLock _ _ c => countAssignLit x v c
  | .inLock _ c => countAssignLit x v c
  | _ => 0

/-- Syntactic shape invariant for `prodConsCmd` steps:
    no branches/loops, every `assign varFull _` sets `0` or `1`, `assign varFull 0` appears only
    under a `varFull = 1` lock guard (or active `inLock`), and no `lookup`/`alloc` writes `varFull`. -/
def BufCmdShape : CCmd → Prop
  | .skip => True
  | .assign x e => x ≠ varFull ∨ e = .lit 0 ∨ e = .lit 1
  | .lookup x _ => x ≠ varFull
  | .mutate _ _ => True
  | .alloc x _ => x ≠ varFull
  | .dispose _ => True
  | .seq c₁ c₂ => BufCmdShape c₁ ∧ BufCmdShape c₂
  | .par c₁ c₂ => BufCmdShape c₁ ∧ BufCmdShape c₂
  | .withLock _ b c => BufCmdShape c ∧ (countAssignLit varFull 0 c > 0 → b = .eq (.var varFull) (.lit 1))
  | .inLock _ c => BufCmdShape c
  | .ite _ _ _ => False
  | .whileDo _ _ => False

/-- Predicate tracking whether `assign varFull (lit 0)` currently lies outside a `withLock` guard
    (i.e. inside an already-acquired `inLock` frame of the Consumer). -/
def consPutActive : CCmd → Prop
  | .assign x (.lit 0) => x = varFull
  | .seq c₁ c₂ => consPutActive c₁ ∨ consPutActive c₂
  | .par c₁ c₂ => consPutActive c₁ ∨ consPutActive c₂
  | .inLock _ c => consPutActive c
  | _ => False

/-- Active `consPutActive c` implies `c` contains at least one `.assign varFull (.lit 0)`. -/
theorem consPutActive_count0_pos : ∀ c, consPutActive c → countAssignLit varFull 0 c > 0 := by
  intro c
  induction c with
  | assign x e =>
      cases e with
      | lit v =>
          cases v with
          | zero =>
              intro hx
              change x = varFull at hx
              subst hx
              simp [countAssignLit]
          | succ _ => intro h; exact False.elim h
      | _ => intro h; exact False.elim h
  | seq c₁ c₂ ih₁ ih₂ =>
      rintro (h1 | h2)
      · have := ih₁ h1; simp only [countAssignLit]; omega
      · have := ih₂ h2; simp only [countAssignLit]; omega
  | par c₁ c₂ ih₁ ih₂ =>
      rintro (h1 | h2)
      · have := ih₁ h1; simp only [countAssignLit]; omega
      · have := ih₂ h2; simp only [countAssignLit]; omega
  | inLock _ c ih => exact ih
  | _ => intro h; exact False.elim h

/-- Joint conservation invariant across all interleavings of `prodConsCmd`:
    `s varFull + count1 = count0`, `count0 ≤ 1`, and once Consumer enters its critical region
    (`consPutActive c`), Producer has already set `varFull := 1` (`count1 = 0`). -/
def BufConservation (c : CCmd) (s : Store) : Prop :=
  BufCmdShape c ∧
  s varFull + countAssignLit varFull 1 c = countAssignLit varFull 0 c ∧
  countAssignLit varFull 0 c ≤ 1 ∧
  (consPutActive c → countAssignLit varFull 1 c = 0)

/-- Every single step of `CStep` preserves `BufConservation`. -/
theorem cstep_preserves_bufConservation {c c' : CCmd} {s s' : Store} {m m' : Mem} {L L' : LockState}
    (hinv : BufConservation c s) (hst : CStep c s m L c' s' m' L') :
    BufConservation c' s' := by
  -- Prove a compositional step-effect lemma first.
  suffices hstep : ∀ {d d' sd sd' md md' Ld Ld'},
      BufCmdShape d →
      CStep d sd md Ld d' sd' md' Ld' →
      BufCmdShape d' ∧
      (∀ (k1 k0 : Nat),
        sd varFull + (countAssignLit varFull 1 d + k1) = countAssignLit varFull 0 d + k0 →
        countAssignLit varFull 0 d + k0 ≤ 1 →
        (consPutActive d → countAssignLit varFull 1 d + k1 = 0) →
        sd' varFull + (countAssignLit varFull 1 d' + k1) = countAssignLit varFull 0 d' + k0 ∧
        countAssignLit varFull 0 d' + k0 ≤ 1 ∧
        (consPutActive d' → countAssignLit varFull 1 d' + k1 = 0) ∧
        (¬ consPutActive d → consPutActive d' → countAssignLit varFull 1 d + k1 = 0) ∧
        countAssignLit varFull 1 d' ≤ countAssignLit varFull 1 d) by
    rcases hstep hinv.1 hst with ⟨hsh', heff⟩
    rcases heff 0 0 (by simpa using hinv.2.1) (by simpa using hinv.2.2.1)
      (by simpa using hinv.2.2.2) with ⟨heq', hle', hact', _, _⟩
    exact ⟨hsh', by simpa using heq', by simpa using hle', by simpa using hact'⟩
  intro d d' sd sd' md md' Ld Ld' hsh hs
  induction hs with
  | assign x e sd _ _ =>
      refine ⟨trivial, fun k1 k0 heq hle hact => ?_⟩
      rcases hsh with hne | rfl | rfl
      · have hc1 : countAssignLit varFull 1 (.assign x e) = 0 := by
          cases e <;> simp [countAssignLit, hne]
        have hc0 : countAssignLit varFull 0 (.assign x e) = 0 := by
          cases e <;> simp [countAssignLit, hne]
        simp only [hc1, hc0, countAssignLit, storeUpdate_ne _ _ hne.symm] at heq hle ⊢
        exact ⟨heq, hle, fun h => False.elim h, fun _ h => False.elim h, Nat.le_refl _⟩
      · by_cases hx : x = varFull
        · subst hx
          have hact0 : consPutActive (.assign varFull (.lit 0)) := rfl
          have hk1 : countAssignLit varFull 1 (.assign varFull (.lit 0)) + k1 = 0 := hact hact0
          have hc1 : countAssignLit varFull 1 (.assign varFull (.lit 0)) = 0 := by decide
          have hc0 : countAssignLit varFull 0 (.assign varFull (.lit 0)) = 1 := by decide
          rw [hc1, hc0] at heq
          rw [hc0] at hle
          rw [hc1] at hk1
          have heqN : (sd varFull : Nat) + (0 + k1) = 1 + k0 := heq
          have hsd' : storeUpdate sd varFull (evalExpr (.lit 0) sd) varFull = 0 := by
            simp [evalExpr]
          simp only [countAssignLit, hsd']
          exact ⟨by change (0 : Nat) + (0 + k1) = 0 + k0; omega,
            by omega, fun h => False.elim h, fun _ h => False.elim h, by omega⟩
        · simp only [countAssignLit, hx, false_and, ite_false, storeUpdate_ne _ _ (Ne.symm hx)]
            at heq hle ⊢
          exact ⟨heq, hle, fun h => False.elim h, fun _ h => False.elim h, Nat.le_refl _⟩
      · by_cases hx : x = varFull
        · subst hx
          have hc1 : countAssignLit varFull 1 (.assign varFull (.lit 1)) = 1 := by decide
          have hc0 : countAssignLit varFull 0 (.assign varFull (.lit 1)) = 0 := by decide
          rw [hc1, hc0] at heq
          rw [hc0] at hle
          let n : Nat := sd varFull
          have heqN : n + (1 + k1) = 0 + k0 := heq
          have hsd' : storeUpdate sd varFull (evalExpr (.lit 1) sd) varFull = 1 := by
            simp [evalExpr]
          simp only [countAssignLit, hsd']
          exact ⟨by change (1 : Nat) + (0 + k1) = 0 + k0; omega,
            by omega, fun h => False.elim h, fun _ h => False.elim h, by omega⟩
        · simp only [countAssignLit, hx, false_and, ite_false, storeUpdate_ne _ _ (Ne.symm hx)]
            at heq hle ⊢
          exact ⟨heq, hle, fun h => False.elim h, fun _ h => False.elim h, Nat.le_refl _⟩
  | lookup x _ sd _ _ _ _ =>
      refine ⟨trivial, fun k1 k0 heq hle _ => ?_⟩
      simp only [countAssignLit, storeUpdate_ne _ _ hsh.symm] at heq hle ⊢
      exact ⟨heq, hle, fun h => False.elim h, fun _ h => False.elim h, Nat.le_refl _⟩
  | alloc x _ sd _ _ _ _ =>
      refine ⟨trivial, fun k1 k0 heq hle _ => ?_⟩
      simp only [countAssignLit, storeUpdate_ne _ _ hsh.symm] at heq hle ⊢
      exact ⟨heq, hle, fun h => False.elim h, fun _ h => False.elim h, Nat.le_refl _⟩
  | seqSkip _ _ _ _ =>
      refine ⟨hsh.2, fun k1 k0 heq hle hact => ?_⟩
      simp only [countAssignLit, Nat.zero_add, consPutActive, false_or] at heq hle hact ⊢
      exact ⟨heq, hle, hact, fun hn hp => False.elim (hn hp), Nat.le_refl _⟩
  | @seqStep c₁ c₁' c₂ s₀ s₀' _ _ _ _ _ ih =>
      rcases ih hsh.1 with ⟨hsh1', heff1⟩
      refine ⟨⟨hsh1', hsh.2⟩, fun k1 k0 heq hle hact => ?_⟩
      have heq' : s₀ varFull + (countAssignLit varFull 1 c₁ + (countAssignLit varFull 1 c₂ + k1)) =
          countAssignLit varFull 0 c₁ + (countAssignLit varFull 0 c₂ + k0) := by
        simp only [countAssignLit, Nat.add_assoc] at heq ⊢; exact heq
      have hle' : countAssignLit varFull 0 c₁ + (countAssignLit varFull 0 c₂ + k0) ≤ 1 := by
        simp only [countAssignLit] at hle; omega
      have hact' : consPutActive c₁ →
          countAssignLit varFull 1 c₁ + (countAssignLit varFull 1 c₂ + k1) = 0 := by
        intro ha
        have := hact (Or.inl ha)
        simp only [countAssignLit] at this; omega
      rcases heff1 (countAssignLit varFull 1 c₂ + k1) (countAssignLit varFull 0 c₂ + k0)
        heq' hle' hact' with ⟨hr1, hr2, hr3, hr4, hr5⟩
      refine ⟨?_, by simp only [countAssignLit]; omega, ?_, ?_, ?_⟩
      · simp only [countAssignLit, Nat.add_assoc] at hr1 ⊢; exact hr1
      · rintro (ha₁ | ha₂)
        · have := hr3 ha₁; simp only [countAssignLit]; omega
        · have := hact (Or.inr ha₂); simp only [countAssignLit] at this ⊢; omega
      · intro hnot ha'
        simp only [consPutActive, not_or] at hnot
        rcases ha' with ha₁' | ha₂
        · have := hr4 hnot.1 ha₁'; simp only [countAssignLit]; omega
        · exact False.elim (hnot.2 ha₂)
      · simp only [countAssignLit]; omega
  | @parLeft c₁ c₁' c₂ s₀ s₀' _ _ _ _ _ ih =>
      rcases ih hsh.1 with ⟨hsh1', heff1⟩
      refine ⟨⟨hsh1', hsh.2⟩, fun k1 k0 heq hle hact => ?_⟩
      have heq' : s₀ varFull + (countAssignLit varFull 1 c₁ + (countAssignLit varFull 1 c₂ + k1)) =
          countAssignLit varFull 0 c₁ + (countAssignLit varFull 0 c₂ + k0) := by
        simp only [countAssignLit, Nat.add_assoc] at heq ⊢; exact heq
      have hle' : countAssignLit varFull 0 c₁ + (countAssignLit varFull 0 c₂ + k0) ≤ 1 := by
        simp only [countAssignLit] at hle; omega
      have hact' : consPutActive c₁ →
          countAssignLit varFull 1 c₁ + (countAssignLit varFull 1 c₂ + k1) = 0 := by
        intro ha
        have := hact (Or.inl ha)
        simp only [countAssignLit] at this; omega
      rcases heff1 (countAssignLit varFull 1 c₂ + k1) (countAssignLit varFull 0 c₂ + k0)
        heq' hle' hact' with ⟨hr1, hr2, hr3, hr4, hr5⟩
      refine ⟨?_, by simp only [countAssignLit]; omega, ?_, ?_, ?_⟩
      · simp only [countAssignLit, Nat.add_assoc] at hr1 ⊢; exact hr1
      · rintro (ha₁ | ha₂)
        · have := hr3 ha₁; simp only [countAssignLit]; omega
        · have := hact (Or.inr ha₂); simp only [countAssignLit] at this ⊢; omega
      · intro hnot ha'
        simp only [consPutActive, not_or] at hnot
        rcases ha' with ha₁' | ha₂
        · have := hr4 hnot.1 ha₁'; simp only [countAssignLit]; omega
        · exact False.elim (hnot.2 ha₂)
      · simp only [countAssignLit]; omega
  | @parRight c₁ c₂ c₂' s₀ s₀' _ _ _ _ _ ih =>
      rcases ih hsh.2 with ⟨hsh2', heff2⟩
      refine ⟨⟨hsh.1, hsh2'⟩, fun k1 k0 heq hle hact => ?_⟩
      have heq' : s₀ varFull + (countAssignLit varFull 1 c₂ + (countAssignLit varFull 1 c₁ + k1)) =
          countAssignLit varFull 0 c₂ + (countAssignLit varFull 0 c₁ + k0) := by
        simp only [countAssignLit] at heq
        rw [Nat.add_left_comm (countAssignLit varFull 1 c₂),
            Nat.add_left_comm (countAssignLit varFull 0 c₂)]
        simp only [Nat.add_assoc] at heq ⊢
        exact heq
      have hle' : countAssignLit varFull 0 c₂ + (countAssignLit varFull 0 c₁ + k0) ≤ 1 := by
        simp only [countAssignLit] at hle; omega
      have hact' : consPutActive c₂ →
          countAssignLit varFull 1 c₂ + (countAssignLit varFull 1 c₁ + k1) = 0 := by
        intro ha
        have := hact (Or.inr ha)
        simp only [countAssignLit] at this; omega
      rcases heff2 (countAssignLit varFull 1 c₁ + k1) (countAssignLit varFull 0 c₁ + k0)
        heq' hle' hact' with ⟨hr1, hr2, hr3, hr4, hr5⟩
      refine ⟨?_, by simp only [countAssignLit]; omega, ?_, ?_, ?_⟩
      · simp only [countAssignLit]
        rw [Nat.add_left_comm (countAssignLit varFull 1 c₂'),
            Nat.add_left_comm (countAssignLit varFull 0 c₂')] at hr1
        simp only [Nat.add_assoc] at hr1 ⊢
        exact hr1
      · rintro (ha₁ | ha₂)
        · have := hact (Or.inl ha₁); simp only [countAssignLit] at this ⊢; omega
        · have := hr3 ha₂; simp only [countAssignLit]; omega
      · intro hnot ha'
        simp only [consPutActive, not_or] at hnot
        rcases ha' with ha₁ | ha₂'
        · exact False.elim (hnot.1 ha₁)
        · have := hr4 hnot.2 ha₂'; simp only [countAssignLit]; omega
      · simp only [countAssignLit]; omega
  | withAcquire r b cb sd _ _ _ hb =>
      refine ⟨hsh.1, fun k1 k0 heq hle _ => ?_⟩
      simp only [countAssignLit] at heq hle ⊢
      have hzero : consPutActive cb → countAssignLit varFull 1 cb + k1 = 0 := by
        intro hactc
        have hpos : countAssignLit varFull 0 cb > 0 := consPutActive_count0_pos cb hactc
        have hbeq : b = .eq (.var varFull) (.lit 1) := hsh.2 hpos
        subst hbeq
        have hsf : sd varFull = 1 := of_decide_eq_true hb
        have heqN : (1 : Nat) + (countAssignLit varFull 1 cb + k1) =
            countAssignLit varFull 0 cb + k0 :=
          calc (1 : Nat) + (countAssignLit varFull 1 cb + k1)
              = sd varFull + (countAssignLit varFull 1 cb + k1) := by rw [hsf]
            _ = countAssignLit varFull 0 cb + k0 := heq
        omega
      exact ⟨heq, hle, hzero, fun _ ha => hzero ha, Nat.le_refl _⟩
  | inLockStep _ ih =>
      rcases ih hsh with ⟨hsh', heff⟩
      exact ⟨hsh', heff⟩
  | iteTrue _ _ _ _ _ _ _ => exact False.elim hsh
  | iteFalse _ _ _ _ _ _ _ => exact False.elim hsh
  | whileTrue _ _ _ _ _ _ => exact False.elim hsh
  | whileFalse _ _ _ _ _ _ => exact False.elim hsh
  | _ =>
      refine ⟨trivial, fun k1 k0 heq hle hact => ?_⟩
      simp only [countAssignLit] at heq hle hact ⊢
      exact ⟨heq, hle, fun h => False.elim h, fun _ h => False.elim h, by omega⟩

/-- Multi-step preservation of `BufConservation`. -/
theorem cstepStar_preserves_bufConservation {c c' : CCmd} {s s' : Store} {m m' : Mem}
    {L L' : LockState} (hinv : BufConservation c s) (hst : CStepStar c s m L c' s' m' L') :
    BufConservation c' s' := by
  rcases hst with ⟨k, hk⟩
  induction hk with
  | refl => exact hinv
  | step hs _ ih => exact ih (cstep_preserves_bufConservation hinv hs)

/-- `prodConsCmd v₀` satisfies `BufConservation` whenever `s₀ varFull = 0`. -/
theorem prodCons_bufConservation (v₀ : Val) {s₀ : Store} (h0 : s₀ varFull = 0) :
    BufConservation (prodConsCmd v₀) s₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [prodConsCmd, prodCmd, consCmd, BufCmdShape, countAssignLit,
      varFull, varBuf, varX, varSlot, varSlotC, varY, varZ]
  · simp only [prodConsCmd, prodCmd, consCmd, countAssignLit, h0]
    decide
  · simp only [prodConsCmd, prodCmd, consCmd, countAssignLit]
    decide
  · intro hact
    simp [prodConsCmd, prodCmd, consCmd, consPutActive] at hact

/-- **Flagship Theorem 2A (O'Hearn 2007 §4 Producer–Consumer Ownership Transfer):**
    Starting from `s₀ varFull = 0`, empty heap `emptyMem`, and free lock `bufLock`, EVERY
    concurrent interleaving of `prodConsCmd v₀` guarantees:
    1. **Zero Memory Faults (`¬ MemFault`),**
    2. **Zero Data Races (`¬ HasRace`),**
    3. **Exact Zero-Leak Termination:** if `c' = skip`, then all locks are free (`L' = lockFreeAll`),
       `s' varFull = 0`, and the entire concrete memory is empty (`m' = emptyMem`)! -/
theorem ohearn07_prodCons_ownership_transfer (v₀ : Val)
    {s₀ : Store} (h0 : s₀ varFull = 0)
    {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState}
    (hreach : CStepStar (prodConsCmd v₀) s₀ emptyMem lockFreeAll c' s' m' L') :
    (¬ MemFault c' s' m') ∧
    (¬ HasRace c' s') ∧
    (c' = CCmd.skip → L' = lockFreeAll ∧ s' varFull = 0 ∧ m' = emptyMem) := by
  have hJ0 : iterSep bufLockEnv.locks bufLockEnv.inv s₀ empHeap :=
    ⟨empHeap, empHeap, heapAdd_emp_left empHeap, Or.inl ⟨h0, rfl⟩, rfl⟩
  have hsound := ohearn07_csl_soundness (prodCons_csl v₀) (h₀ := empHeap) (h_J0 := empHeap)
    (h_tot0 := empHeap) rfl hJ0 (heapAdd_emp_left empHeap) (by simpa using hreach)
  refine ⟨hsound.1, hsound.2.1, fun hskip => ?_⟩
  rcases hsound.2.2 hskip with ⟨hL', h_tot', hm', hpost⟩
  have hcons := cstepStar_preserves_bufConservation (prodCons_bufConservation v₀ h0) hreach
  subst hskip
  have hfull0 : s' varFull = 0 := by
    have heq := hcons.2.1
    simp [countAssignLit] at heq
    exact heq
  rcases hpost with ⟨h₁, h₂, ha, rfl, ⟨h_inv, h_nil, ha_in, hbuf, rfl⟩⟩
  have h_inv_emp : h_inv = empHeap := by
    rcases hbuf with ⟨_, hemp⟩ | ⟨h1, _⟩
    · exact hemp
    · change s' varFull = 1 at h1
      rw [hfull0] at h1; exact False.elim (Nat.zero_ne_one h1)
  subst h_inv_emp
  have h₂_emp : h₂ = empHeap := heapAdd_unique ha_in (heapAdd_emp_left empHeap)
  subst h₂_emp
  have htot_emp : h_tot' = empHeap := heapAdd_unique ha (heapAdd_emp_left empHeap)
  subst htot_emp
  exact ⟨hL', hfull0, hm'.symm⟩

/-! ## Section 2: Benchmark B — Concurrent Read-Sharing via Fractional Permissions -/

/-- Concurrent read-sharing benchmark: two threads simultaneously read `[l]` into disjoint
    variables `varX` and `varY`. -/
def parReadCmd (l : Loc) : CCmd :=
  .par (.lookup varX (.lit l)) (.lookup varY (.lit l))

/-- CSL derivation for concurrent fractional read-sharing:
    splits `l ↦_full v ⊢ (l ↦_half v) ∗ (l ↦_half v)`, runs `x := [l] ‖ y := [l]` via `CSL-Par`,
    and recombines to `(l ↦_full v) ∧ (x = v ∧ y = v)`. -/
theorem parRead_csl (l : Loc) (v : Val) :
    CSLHoare emptyLockEnv []
      (ptsTo Perm.full (.lit l) (.lit v))
      (parReadCmd l)
      (assnAnd (ptsTo Perm.full (.lit l) (.lit v))
               (assnProp (fun s => s varX = v ∧ s varY = v))) := by
  have hnot_own : ∀ x, ¬ IsUnheldOwned emptyLockEnv [] x := fun _ ⟨_, hr, _, _⟩ =>
    List.not_mem_nil hr
  have hel : ExprClosed emptyLockEnv [] (.lit l) := fun _ hm => by simp [exprVars] at hm
  have hleft : CSLHoare emptyLockEnv []
      (ptsTo Perm.half (.lit l) (.lit v))
      (.lookup varX (.lit l))
      (assnAnd (ptsTo Perm.half (.lit l) (.lit v)) (assnProp (fun s => s varX = v))) :=
    CSLHoare.lookup (hnot_own varX) hel (by simp [exprVars])
  have hright : CSLHoare emptyLockEnv []
      (ptsTo Perm.half (.lit l) (.lit v))
      (.lookup varY (.lit l))
      (assnAnd (ptsTo Perm.half (.lit l) (.lit v)) (assnProp (fun s => s varY = v))) :=
    CSLHoare.lookup (hnot_own varY) hel (by simp [exprVars])
  have hpar := CSLHoare.par hleft hright
    (fun x hx _ => by
      simp only [modVars, List.mem_singleton] at hx; subst hx
      refine ⟨by simp [cmdVars, exprVars, varX, varY],
        indepVar_and (indepVar_ptsTo (by simp [exprVars]) (by simp [exprVars]))
          (indepVar_prop (fun _ _ => by simp [varX, varY]))⟩)
    (fun x hx _ => by
      simp only [modVars, List.mem_singleton] at hx; subst hx
      refine ⟨by simp [cmdVars, exprVars, varX, varY],
        indepVar_and (indepVar_ptsTo (by simp [exprVars]) (by simp [exprVars]))
          (indepVar_prop (fun _ _ => by simp [varX, varY]))⟩)
  apply CSLHoare.conseq (ptsTo_split_half (.lit l) (.lit v)) _ hpar
  rintro s h ⟨h₁, h₂, ha, ⟨hp₁, hx⟩, ⟨hp₂, hy⟩⟩
  have hcomb := ptsTo_combine_half (.lit l) (.lit v) (.lit v) s h ⟨h₁, h₂, ha, hp₁, hp₂⟩
  exact ⟨hcomb.1, hx, hy⟩

/-- **Flagship Theorem 2B (Concurrent Fractional Read-Sharing):**
    Across ALL concurrent interleavings of `x := [l] ‖ y := [l]` starting from `{l ↦ v}`:
    1. Zero memory faults (`¬ MemFault`),
    2. Zero data races (`¬ HasRace` — concurrent read–read access is safe),
    3. On termination, memory is preserved (`m' = memUpdate emptyMem l (some v)`) and both
       threads observe `s' varX = v ∧ s' varY = v`. -/
theorem ohearn07_parRead_fractional_sharing (l : Loc) (v : Val) (s₀ : Store)
    {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState}
    (hreach : CStepStar (parReadCmd l) s₀ (memUpdate emptyMem l (some v)) lockFreeAll c' s' m' L') :
    (¬ MemFault c' s' m') ∧
    (¬ HasRace c' s') ∧
    (c' = CCmd.skip → m' = memUpdate emptyMem l (some v) ∧ s' varX = v ∧ s' varY = v) := by
  have hmem : (singletonHeap l Perm.full v).erasePerm = memUpdate emptyMem l (some v) :=
    erasePerm_singletonHeap l Perm.full v
  have hsound := ohearn07_csl_soundness (parRead_csl l v)
    (h₀ := singletonHeap l Perm.full v) (h_J0 := empHeap)
    (h_tot0 := singletonHeap l Perm.full v) rfl rfl (heapAdd_emp_right _)
    (by rw [hmem]; exact hreach)
  refine ⟨hsound.1, hsound.2.1, fun hskip => ?_⟩
  rcases hsound.2.2 hskip with ⟨_, h_tot', hm', ⟨h₁, h₂, ha, ⟨hpts, hxy⟩, rfl⟩⟩
  have heq : h₁ = h_tot' := heapAdd_unique (heapAdd_emp_right h₁) ha
  subst heq
  rw [ptsTo] at hpts
  subst hpts
  exact ⟨hm'.symm.trans (erasePerm_singletonHeap l Perm.full v), hxy⟩

/-! ## Section 3: Flagship Theorem 3 — Sharpness (Data Races & Imprecise Invariant Unsoundness) -/

/-- Conflicting concurrent write–write command `[l] := 1 ‖ [l] := 2`. -/
def writeWriteRaceCmd (l : Loc) : CCmd :=
  .par (.mutate (.lit l) (.lit 1)) (.mutate (.lit l) (.lit 2))

/-- Conflicting concurrent write–read command `[l] := 1 ‖ varX := [l]`. -/
def writeReadRaceCmd (l : Loc) : CCmd :=
  .par (.mutate (.lit l) (.lit 1)) (.lookup varX (.lit l))

/-- `[l] := 1 ‖ [l] := 2` exhibits an immediate write–write `HasRace` in every store. -/
theorem writeWriteRace_hasRace (l : Loc) (s : Store) :
    HasRace (writeWriteRaceCmd l) s := by
  right; right; left
  exact ⟨l, by simp [writeLocs, evalExpr], Or.inl (by simp [writeLocs, evalExpr])⟩

/-- `[l] := 1 ‖ varX := [l]` exhibits an immediate write–read `HasRace` in every store. -/
theorem writeReadRace_hasRace (l : Loc) (s : Store) :
    HasRace (writeReadRaceCmd l) s := by
  right; right; left
  exact ⟨l, by simp [writeLocs, evalExpr], Or.inr (by simp [readLocs, evalExpr])⟩

/-- `[l] := 1 ‖ [l] := 2` is provably UNDERIVABLE in `CSLHoare` under `l ↦_full v`. -/
theorem writeWriteRace_underivable (l : Loc) (v : Val) (Q : SAssn) :
    ¬ CSLHoare emptyLockEnv [] (ptsTo Perm.full (.lit l) (.lit v)) (writeWriteRaceCmd l) Q := by
  intro hderiv
  let s₀ : Store := fun _ => 0
  have hnorace := ohearn07_csl_drf_corollary hderiv (s₀ := s₀)
    (h₀ := singletonHeap l Perm.full v) (h_J0 := empHeap)
    (h_tot0 := singletonHeap l Perm.full v) rfl rfl (heapAdd_emp_right _)
    (cstepStar_refl _ _ _ _)
  exact hnorace (writeWriteRace_hasRace l s₀)

/-- `[l] := 1 ‖ varX := [l]` is provably UNDERIVABLE in `CSLHoare` under `l ↦_full v`. -/
theorem writeReadRace_underivable (l : Loc) (v : Val) (Q : SAssn) :
    ¬ CSLHoare emptyLockEnv [] (ptsTo Perm.full (.lit l) (.lit v)) (writeReadRaceCmd l) Q := by
  intro hderiv
  let s₀ : Store := fun _ => 0
  have hnorace := ohearn07_csl_drf_corollary hderiv (s₀ := s₀)
    (h₀ := singletonHeap l Perm.full v) (h_J0 := empHeap)
    (h_tot0 := singletonHeap l Perm.full v) rfl rfl (heapAdd_emp_right _)
    (cstepStar_refl _ _ _ _)
  exact hnorace (writeReadRace_hasRace l s₀)

/-- Reynolds' classic imprecise resource invariant `I_bad := emp ∨ (0 ↦_full 0)`
    (O'Hearn 2007 §7; Brookes 2007). -/
def badInv : SAssn :=
  assnOr assnEmp (ptsTo Perm.full (.lit 0) (.lit 0))

/-- `badInv` is provably NOT precise. -/
theorem not_precise_badInv : ¬ Precise badInv :=
  not_precise_emp_or_ptsTo Perm.full (.lit 0) (.lit 0)

/-- Lock environment assigning lock `0` the imprecise invariant `badInv`. -/
def badLockEnv : LockEnv where
  locks := [0]
  locks_nodup := List.nodup_singleton 0
  inv := fun _ => badInv
  owned := fun _ => []
  owned_disjoint := fun _ _ _ _ hx => False.elim (List.not_mem_nil hx)
  inv_closed := fun _ _ x _ =>
    indepVar_or (indepVar_emp x) (indepVar_ptsTo (by simp [exprVars]) (by simp [exprVars]))

/-- `badLockEnv` violates `PreciseLockEnv`. -/
theorem not_preciseLockEnv_badLockEnv : ¬ PreciseLockEnv badLockEnv :=
  fun hprec => not_precise_badInv (hprec 0 (by simp [badLockEnv]))

/-- Unrestricted CSL proof system identical to `CSLHoare` except that `conj` OMITS the
    `PreciseLockEnv Γ` side condition. Used to prove sharpness of the precision requirement. -/
inductive CSLHoareUnrestricted (Γ : LockEnv) : List LockId → SAssn → CCmd → SAssn → Prop where
  -- Empty no-op command rule.
  | skip {H : List LockId} {P : SAssn}
      (hP : AssnClosed Γ H P) :
      CSLHoareUnrestricted Γ H P .skip P
  -- Rule of consequence.
  | conseq {H : List LockId} {P P' Q' Q : SAssn} {c : CCmd}
      (hP : assnEntails P P') (hQ : assnEntails Q' Q)
      (h : CSLHoareUnrestricted Γ H P' c Q') :
      CSLHoareUnrestricted Γ H P c Q
  -- Conditional Critical Region rule (`CSL-With`).
  | withLock {H : List LockId} {r : LockId} {b : BExpr} {P Q : SAssn} {c : CCmd}
      (hr : r ∈ Γ.locks) (hrH : r ∉ H)
      (hb : BExprClosed Γ (r :: H) b) (hP : AssnClosed Γ H P) (hQ : AssnClosed Γ H Q)
      (hbody : CSLHoareUnrestricted Γ (r :: H)
        (assnAnd (sepConj P (Γ.inv r)) (assnBool b)) c (sepConj Q (Γ.inv r))) :
      CSLHoareUnrestricted Γ H P (.withLock r b c) Q
  -- Unrestricted Conjunction rule (OMITS `PreciseLockEnv Γ`!).
  | conjUnrestricted {H : List LockId} {P₁ P₂ Q₁ Q₂ : SAssn} {c : CCmd}
      (h₁ : CSLHoareUnrestricted Γ H P₁ c Q₁) (h₂ : CSLHoareUnrestricted Γ H P₂ c Q₂) :
      CSLHoareUnrestricted Γ H (assnAnd P₁ P₂) c (assnAnd Q₁ Q₂)

/-- Reynolds' Derivation 1 under `badLockEnv`: `{0 ↦ 0} withLock 0 true skip {0 ↦ 0}`. -/
theorem reynolds_deriv_ptsTo :
    CSLHoareUnrestricted badLockEnv []
      (ptsTo Perm.full (.lit 0) (.lit 0))
      (.withLock 0 .btrue .skip)
      (ptsTo Perm.full (.lit 0) (.lit 0)) := by
  have hcl : AssnClosed badLockEnv [] (ptsTo Perm.full (.lit 0) (.lit 0)) :=
    fun x _ => indepVar_ptsTo (by simp [exprVars]) (by simp [exprVars])
  apply CSLHoareUnrestricted.withLock (by simp [badLockEnv]) (by simp)
    (fun _ hm => by simp [bexprVars] at hm) hcl hcl
  exact CSLHoareUnrestricted.conseq (fun _ _ h => h.1) (assnEntails_refl _)
    (CSLHoareUnrestricted.skip (fun x hx => by
      rcases hx with ⟨_, _, _, hown⟩; simp [badLockEnv] at hown))

/-- Reynolds' Derivation 2 under `badLockEnv`: `{0 ↦ 0} withLock 0 true skip {emp}`!
    The cell `0 ↦ 0` is absorbed into `badInv := emp ∨ (0 ↦ 0)` on lock exit. -/
theorem reynolds_deriv_emp :
    CSLHoareUnrestricted badLockEnv []
      (ptsTo Perm.full (.lit 0) (.lit 0))
      (.withLock 0 .btrue .skip)
      assnEmp := by
  have hclP : AssnClosed badLockEnv [] (ptsTo Perm.full (.lit 0) (.lit 0)) :=
    fun x _ => indepVar_ptsTo (by simp [exprVars]) (by simp [exprVars])
  have hclQ : AssnClosed badLockEnv [] assnEmp := assnClosed_emp _ _
  apply CSLHoareUnrestricted.withLock (by simp [badLockEnv]) (by simp)
    (fun _ hm => by simp [bexprVars] at hm) hclP hclQ
  apply CSLHoareUnrestricted.conseq _ (assnEntails_refl _)
    (CSLHoareUnrestricted.skip (fun x hx => by
      rcases hx with ⟨_, _, _, hown⟩; simp [badLockEnv] at hown))
  rintro s h ⟨⟨h₁, h₂, ha, hp₁, rfl | hp₂⟩, _⟩
  · have heq : h₁ = h := heapAdd_unique (heapAdd_emp_right h₁) ha
    subst heq
    exact ⟨empHeap, h₁, heapAdd_emp_left h₁, rfl, Or.inr hp₁⟩
  · exact False.elim (ptsTo_full_sepConj_false (.lit 0) (.lit 0) (.lit 0) s h ⟨h₁, h₂, ha, hp₁, hp₂⟩)

/-- Combining Reynolds' two derivations via `conjUnrestricted` derives the absurd triple
    `{0 ↦ 0} withLock 0 true skip {(0 ↦ 0) ∧ emp}`! -/
theorem reynolds_unrestricted_absurd_deriv :
    CSLHoareUnrestricted badLockEnv []
      (ptsTo Perm.full (.lit 0) (.lit 0))
      (.withLock 0 .btrue .skip)
      (assnAnd (ptsTo Perm.full (.lit 0) (.lit 0)) assnEmp) :=
  CSLHoareUnrestricted.conseq (fun _ _ hp => ⟨hp, hp⟩) (assnEntails_refl _)
    (CSLHoareUnrestricted.conjUnrestricted reynolds_deriv_ptsTo reynolds_deriv_emp)

/-- Concrete 2-step terminating operational execution of `withLock 0 true skip` starting from
    the valid singleton heap `{0 ↦ 0}` and free lock `0`. -/
theorem reynolds_concrete_execution (s₀ : Store) :
    CStepStar (.withLock 0 .btrue .skip) s₀ (singletonHeap 0 Perm.full 0).erasePerm lockFreeAll
      .skip s₀ (singletonHeap 0 Perm.full 0).erasePerm lockFreeAll := by
  have h1 : CStep (.withLock 0 .btrue .skip) s₀ (singletonHeap 0 Perm.full 0).erasePerm lockFreeAll
      (.inLock 0 .skip) s₀ (singletonHeap 0 Perm.full 0).erasePerm (lockSet lockFreeAll 0 true) :=
    CStep.withAcquire 0 .btrue .skip s₀ _ lockFreeAll rfl rfl
  have h2 : CStep (.inLock 0 .skip) s₀ (singletonHeap 0 Perm.full 0).erasePerm
      (lockSet lockFreeAll 0 true)
      .skip s₀ (singletonHeap 0 Perm.full 0).erasePerm
      (lockSet (lockSet lockFreeAll 0 true) 0 false) :=
    CStep.inLockRelease 0 s₀ _ _
  have hL : lockSet (lockSet lockFreeAll 0 true) 0 false = lockFreeAll := by
    funext r
    by_cases hr : r = 0
    · subst hr; rfl
    · simp [lockSet, hr]
  rw [hL] at h2
  exact cstepStar_step h1 (cstepStar_step h2 (cstepStar_refl _ _ _ _))

/-- The derived postcondition `(0 ↦ 0) ∧ emp` is unsatisfiable in every state and heap. -/
theorem reynolds_postcondition_unsatisfiable (s : Store) (h : PHeap) :
    ¬ assnAnd (ptsTo Perm.full (.lit 0) (.lit 0)) assnEmp s h := by
  rintro ⟨hpts, hemp⟩
  rw [ptsTo] at hpts
  rw [assnEmp] at hemp
  exact singletonHeap_ne_emp 0 Perm.full 0 (hpts.symm.trans hemp)

/-- **Flagship Theorem 3 (Sharpness — Precision Necessity & Data-Race Underivability):**
    Unites both exact sharpness boundaries of Concurrent Separation Logic:
    1. **Precision Necessity (Reynolds / O'Hearn 2007 §7):** `badLockEnv` is imprecise,
       `CSLHoareUnrestricted` derives `{0 ↦ 0} withLock 0 true skip {(0 ↦ 0) ∧ emp}`,
       the program terminates in 2 steps from a valid initial state satisfying `P ∗ badInv`,
       and NO final permission heap can satisfy `((0 ↦ 0) ∧ emp) ∗ ⊛ badInv`!
    2. **Data-Race Exclusion:** Both `[0] := 1 ‖ [0] := 2` and `[0] := 1 ‖ varX := [0]` exhibit
       immediate `HasRace` faults and are provably underivable in `CSLHoare` under `0 ↦_full 0`. -/
theorem ohearn07_sharpness_imprecise_and_races :
    (¬ PreciseLockEnv badLockEnv) ∧
    CSLHoareUnrestricted badLockEnv []
      (ptsTo Perm.full (.lit 0) (.lit 0))
      (.withLock 0 .btrue .skip)
      (assnAnd (ptsTo Perm.full (.lit 0) (.lit 0)) assnEmp) ∧
    (∃ s₀ h₀ h_J0 h_tot0,
      ptsTo Perm.full (.lit 0) (.lit 0) s₀ h₀ ∧
      iterSep badLockEnv.locks badLockEnv.inv s₀ h_J0 ∧
      HeapAdd h₀ h_J0 h_tot0 ∧
      CStepStar (.withLock 0 .btrue .skip) s₀ h_tot0.erasePerm lockFreeAll
        .skip s₀ h_tot0.erasePerm lockFreeAll ∧
      ∀ h_tot', ¬ sepConj (assnAnd (ptsTo Perm.full (.lit 0) (.lit 0)) assnEmp)
        (iterSep badLockEnv.locks badLockEnv.inv) s₀ h_tot') ∧
    (∀ Q, ¬ CSLHoare emptyLockEnv [] (ptsTo Perm.full (.lit 0) (.lit 0))
      (writeWriteRaceCmd 0) Q) ∧
    (∀ Q, ¬ CSLHoare emptyLockEnv [] (ptsTo Perm.full (.lit 0) (.lit 0))
      (writeReadRaceCmd 0) Q) := by
  refine ⟨not_preciseLockEnv_badLockEnv, reynolds_unrestricted_absurd_deriv, ?_,
    writeWriteRace_underivable 0 0, writeReadRace_underivable 0 0⟩
  refine ⟨fun _ => 0, singletonHeap 0 Perm.full 0, empHeap, singletonHeap 0 Perm.full 0,
    rfl, ⟨empHeap, empHeap, heapAdd_emp_left empHeap, Or.inl rfl, rfl⟩,
    heapAdd_emp_right _, reynolds_concrete_execution (fun _ => 0), ?_⟩
  rintro h_tot' ⟨h₁, _, _, hbad, _⟩
  exact reynolds_postcondition_unsatisfiable (fun _ => 0) h₁ hbad

/-! ## Section 4: Kernel-Verified Concrete Interleaving Traces (`decide` / `rfl`) -/

/-- Association-list concrete store representation for computable trace verification. -/
abbrev CStore := List (Var × Val)

/-- Association-list concrete memory representation for computable trace verification. -/
abbrev CMem := List (Loc × Val)

/-- Association-list concrete held-lock set for computable trace verification. -/
abbrev CLocks := List LockId

/-- Lookup a variable in a concrete store list (defaulting to `0`). -/
def cstoreGet : CStore → Var → Val
  | [], _ => 0
  | (y, v) :: rest, x => if x = y then v else cstoreGet rest x

/-- Update a concrete store list at variable `x`. -/
def cstoreSet (s : CStore) (x : Var) (v : Val) : CStore :=
  (x, v) :: s

/-- `cstoreGet` after `cstoreSet` equals `storeUpdate`. -/
theorem cstoreGet_set (s : CStore) (x : Var) (v : Val) :
    cstoreGet (cstoreSet s x v) = storeUpdate (cstoreGet s) x v := by
  funext y
  by_cases hy : y = x
  · subst hy; simp [cstoreSet, cstoreGet]
  · simp [cstoreSet, cstoreGet, hy]

/-- Lookup a location in a concrete memory list. -/
def cmemGet : CMem → Loc → Option Val
  | [], _ => none
  | (l', v) :: rest, l => if l = l' then some v else cmemGet rest l

/-- Write a value into a concrete memory list at location `l`. -/
def cmemSet (m : CMem) (l : Loc) (v : Val) : CMem :=
  (l, v) :: m

/-- Remove all entries for location `l` from a concrete memory list. -/
def cmemFree (m : CMem) (l : Loc) : CMem :=
  m.filter (fun p => decide (p.1 ≠ l))

/-- `cmemGet` after `cmemSet` equals `memUpdate ... (some v)`. -/
theorem cmemGet_set (m : CMem) (l : Loc) (v : Val) :
    cmemGet (cmemSet m l v) = memUpdate (cmemGet m) l (some v) := by
  funext l'
  by_cases hl : l' = l
  · subst hl; simp [cmemSet, cmemGet]
  · simp [cmemSet, cmemGet, hl]

/-- `cmemGet` after `cmemFree` equals `memUpdate ... none`. -/
theorem cmemGet_free (m : CMem) (l : Loc) :
    cmemGet (cmemFree m l) = memUpdate (cmemGet m) l none := by
  funext l'
  induction m with
  | nil =>
      by_cases hl : l' = l <;> simp [cmemFree, cmemGet, memUpdate, hl]
  | cons p rest ih =>
      rcases p with ⟨l₀, v₀⟩
      by_cases h0 : l₀ = l
      · subst h0
        by_cases hl : l' = l₀
        · subst hl; simp only [cmemFree, List.filter, ne_eq, not_true_eq_false, decide_false,
            cmemGet, memUpdate_eq] at ih ⊢; exact ih
        · simp only [cmemFree, List.filter, ne_eq, not_true_eq_false, decide_false,
            cmemGet, hl, ite_false, memUpdate_ne _ _ hl] at ih ⊢; exact ih
      · by_cases hl : l' = l
        · subst hl
          have hne : l' ≠ l₀ := fun heq => h0 heq.symm
          simp only [cmemFree, List.filter, ne_eq, h0, not_false_eq_true, decide_true,
            cmemGet, hne, ite_false, memUpdate_eq] at ih ⊢; exact ih
        · by_cases hl0 : l' = l₀
          · subst hl0
            simp [cmemFree, List.filter, h0, cmemGet]
          · simp only [cmemFree, List.filter, ne_eq, h0, not_false_eq_true, decide_true,
              cmemGet, hl0, ite_false, memUpdate_ne _ _ hl] at ih ⊢; exact ih

/-- Concrete lock-state membership evaluator. -/
def clocksGet (L : CLocks) (r : LockId) : Bool :=
  decide (r ∈ L)

/-- Acquire lock `r` in a concrete lock list. -/
def clocksAcquire (L : CLocks) (r : LockId) : CLocks :=
  r :: L

/-- Release lock `r` in a concrete lock list. -/
def clocksRelease (L : CLocks) (r : LockId) : CLocks :=
  L.filter (fun r' => decide (r' ≠ r))

/-- `clocksGet` after `clocksAcquire` equals `lockSet ... true`. -/
theorem clocksGet_acquire (L : CLocks) (r : LockId) :
    clocksGet (clocksAcquire L r) = lockSet (clocksGet L) r true := by
  funext r'
  by_cases hr : r' = r
  · subst hr; simp [clocksGet, clocksAcquire]
  · simp [clocksGet, clocksAcquire, hr]

/-- `clocksGet` after `clocksRelease` equals `lockSet ... false`. -/
theorem clocksGet_release (L : CLocks) (r : LockId) :
    clocksGet (clocksRelease L r) = lockSet (clocksGet L) r false := by
  funext r'
  by_cases hr : r' = r
  · subst hr; simp [clocksGet, clocksRelease]
  · simp [clocksGet, clocksRelease, hr]

/-- Concrete execution configuration for computable interleaving traces. -/
structure ConcreteState where
  -- Current concurrent command.
  cmd : CCmd
  -- Concrete variable store.
  store : CStore
  -- Concrete heap memory.
  mem : CMem
  -- Concrete held-lock list.
  locks : CLocks
  deriving DecidableEq, Repr

/-- Explicit scheduler step directives for deterministic interleaving replay. -/
inductive StepAction where
  -- Execute the atomic head redex (`assign`, `lookup`, `mutate`, `dispose`, `seqSkip`, `with`, etc.).
  | head : StepAction
  -- Execute fresh allocation choosing concrete address `l`.
  | allocAt (l : Loc) : StepAction
  -- Step inside the left subcommand of `seq`.
  | inSeq (a : StepAction) : StepAction
  -- Step inside an active `inLock` frame.
  | inLockA (a : StepAction) : StepAction
  -- Schedule the left thread of `par`.
  | parL (a : StepAction) : StepAction
  -- Schedule the right thread of `par`.
  | parR (a : StepAction) : StepAction
  deriving DecidableEq, Repr

/-- Computable single-step interpreter driven by a scheduler directive `StepAction`. -/
def execStep : ConcreteState → StepAction → Option ConcreteState
  | ⟨.assign x e, s, m, L⟩, .head =>
      some ⟨.skip, cstoreSet s x (evalExpr e (cstoreGet s)), m, L⟩
  | ⟨.lookup x e, s, m, L⟩, .head =>
      match cmemGet m (evalExpr e (cstoreGet s)) with
      | some v => some ⟨.skip, cstoreSet s x v, m, L⟩
      | none => none
  | ⟨.mutate e₁ e₂, s, m, L⟩, .head =>
      match cmemGet m (evalExpr e₁ (cstoreGet s)) with
      | some _ =>
          some ⟨.skip, s, cmemSet m (evalExpr e₁ (cstoreGet s)) (evalExpr e₂ (cstoreGet s)), L⟩
      | none => none
  | ⟨.alloc x e, s, m, L⟩, .allocAt l =>
      match cmemGet m l with
      | none => some ⟨.skip, cstoreSet s x l, cmemSet m l (evalExpr e (cstoreGet s)), L⟩
      | some _ => none
  | ⟨.dispose e, s, m, L⟩, .head =>
      match cmemGet m (evalExpr e (cstoreGet s)) with
      | some _ => some ⟨.skip, s, cmemFree m (evalExpr e (cstoreGet s)), L⟩
      | none => none
  | ⟨.seq .skip c₂, s, m, L⟩, .head =>
      some ⟨c₂, s, m, L⟩
  | ⟨.seq c₁ c₂, s, m, L⟩, .inSeq a =>
      match execStep ⟨c₁, s, m, L⟩ a with
      | some ⟨c₁', s', m', L'⟩ => some ⟨.seq c₁' c₂, s', m', L'⟩
      | none => none
  | ⟨.par .skip .skip, s, m, L⟩, .head =>
      some ⟨.skip, s, m, L⟩
  | ⟨.par c₁ c₂, s, m, L⟩, .parL a =>
      match execStep ⟨c₁, s, m, L⟩ a with
      | some ⟨c₁', s', m', L'⟩ => some ⟨.par c₁' c₂, s', m', L'⟩
      | none => none
  | ⟨.par c₁ c₂, s, m, L⟩, .parR a =>
      match execStep ⟨c₂, s, m, L⟩ a with
      | some ⟨c₂', s', m', L'⟩ => some ⟨.par c₁ c₂', s', m', L'⟩
      | none => none
  | ⟨.withLock r b c, s, m, L⟩, .head =>
      if clocksGet L r = false ∧ evalBExpr b (cstoreGet s) = true then
        some ⟨.inLock r c, s, m, clocksAcquire L r⟩
      else none
  | ⟨.inLock r .skip, s, m, L⟩, .head =>
      some ⟨.skip, s, m, clocksRelease L r⟩
  | ⟨.inLock r c, s, m, L⟩, .inLockA a =>
      match execStep ⟨c, s, m, L⟩ a with
      | some ⟨c', s', m', L'⟩ => some ⟨.inLock r c', s', m', L'⟩
      | none => none
  | _, _ => none

/-- Soundness of the computable single-step interpreter with respect to `CStep`. -/
theorem execStep_sound : ∀ {st st' : ConcreteState} {a : StepAction},
    execStep st a = some st' →
    CStep st.cmd (cstoreGet st.store) (cmemGet st.mem) (clocksGet st.locks)
      st'.cmd (cstoreGet st'.store) (cmemGet st'.mem) (clocksGet st'.locks) := by
  intro st st' a
  induction a generalizing st st' with
  | head =>
      rcases st with ⟨c, s, m, L⟩
      cases c with
      | assign x e =>
          intro h; simp only [execStep, Option.some.injEq] at h; subst h
          rw [cstoreGet_set]; exact CStep.assign x e _ _ _
      | lookup x e =>
          intro h
          simp only [execStep] at h
          cases hm : cmemGet m (evalExpr e (cstoreGet s)) with
          | none => simp [hm] at h
          | some v =>
              simp only [hm, Option.some.injEq] at h; subst h
              rw [cstoreGet_set]; exact CStep.lookup x e _ _ _ v hm
      | mutate e₁ e₂ =>
          intro h
          simp only [execStep] at h
          cases hm : cmemGet m (evalExpr e₁ (cstoreGet s)) with
          | none => simp [hm] at h
          | some v =>
              simp only [hm, Option.some.injEq] at h; subst h
              rw [cmemGet_set]; exact CStep.mutate e₁ e₂ _ _ _ v hm
      | dispose e =>
          intro h
          simp only [execStep] at h
          cases hm : cmemGet m (evalExpr e (cstoreGet s)) with
          | none => simp [hm] at h
          | some v =>
              simp only [hm, Option.some.injEq] at h; subst h
              rw [cmemGet_free]; exact CStep.dispose e _ _ _ v hm
      | seq c₁ c₂ =>
          cases c₁ with
          | skip =>
              intro h; simp only [execStep, Option.some.injEq] at h; subst h
              exact CStep.seqSkip c₂ _ _ _
          | _ => intro h; simp [execStep] at h
      | par c₁ c₂ =>
          cases c₁ with
          | skip =>
              cases c₂ with
              | skip =>
                  intro h; simp only [execStep, Option.some.injEq] at h; subst h
                  exact CStep.parSkip _ _ _
              | _ => intro h; simp [execStep] at h
          | _ => intro h; simp [execStep] at h
      | withLock r b c =>
          intro h
          simp only [execStep] at h
          split at h
          · rename_i hcond
            simp only [Option.some.injEq] at h; subst h
            rw [clocksGet_acquire]
            exact CStep.withAcquire r b c _ _ _ hcond.1 hcond.2
          · simp at h
      | inLock r c =>
          cases c with
          | skip =>
              intro h; simp only [execStep, Option.some.injEq] at h; subst h
              rw [clocksGet_release]; exact CStep.inLockRelease r _ _ _
          | _ => intro h; simp [execStep] at h
      | _ => intro h; simp [execStep] at h
  | allocAt l =>
      rcases st with ⟨c, s, m, L⟩
      cases c with
      | alloc x e =>
          intro h
          simp only [execStep] at h
          cases hm : cmemGet m l with
          | none =>
              simp only [hm, Option.some.injEq] at h; subst h
              rw [cstoreGet_set, cmemGet_set]
              exact CStep.alloc x e _ _ _ l hm
          | some _ => simp [hm] at h
      | _ => intro h; simp [execStep] at h
  | inSeq a ih =>
      rcases st with ⟨c, s, m, L⟩
      cases c with
      | seq c₁ c₂ =>
          intro h
          simp only [execStep] at h
          cases hs : execStep ⟨c₁, s, m, L⟩ a with
          | none => simp [hs] at h
          | some st₁ =>
              simp only [hs, Option.some.injEq] at h; subst h
              exact CStep.seqStep (ih hs)
      | _ => intro h; simp [execStep] at h
  | inLockA a ih =>
      rcases st with ⟨c, s, m, L⟩
      cases c with
      | inLock r cb =>
          intro h
          simp only [execStep] at h
          cases hs : execStep ⟨cb, s, m, L⟩ a with
          | none => simp [hs] at h
          | some st₁ =>
              simp only [hs, Option.some.injEq] at h; subst h
              exact CStep.inLockStep (ih hs)
      | _ => intro h; simp [execStep] at h
  | parL a ih =>
      rcases st with ⟨c, s, m, L⟩
      cases c with
      | par c₁ c₂ =>
          intro h
          simp only [execStep] at h
          cases hs : execStep ⟨c₁, s, m, L⟩ a with
          | none => simp [hs] at h
          | some st₁ =>
              simp only [hs, Option.some.injEq] at h; subst h
              exact CStep.parLeft (ih hs)
      | _ => intro h; simp [execStep] at h
  | parR a ih =>
      rcases st with ⟨c, s, m, L⟩
      cases c with
      | par c₁ c₂ =>
          intro h
          simp only [execStep] at h
          cases hs : execStep ⟨c₂, s, m, L⟩ a with
          | none => simp [hs] at h
          | some st₁ =>
              simp only [hs, Option.some.injEq] at h; subst h
              exact CStep.parRight (ih hs)
      | _ => intro h; simp [execStep] at h

/-- Execute a list of scheduler actions on a `ConcreteState`. -/
def execTrace : ConcreteState → List StepAction → Option ConcreteState
  | st, [] => some st
  | st, a :: rest =>
      match execStep st a with
      | some st₁ => execTrace st₁ rest
      | none => none

/-- Soundness of `execTrace`: any successful trace yields a genuine `CStepStar` execution. -/
theorem execTrace_sound {st st' : ConcreteState} {tr : List StepAction}
    (h : execTrace st tr = some st') :
    CStepStar st.cmd (cstoreGet st.store) (cmemGet st.mem) (clocksGet st.locks)
      st'.cmd (cstoreGet st'.store) (cmemGet st'.mem) (clocksGet st'.locks) := by
  induction tr generalizing st with
  | nil =>
      simp only [execTrace, Option.some.injEq] at h; subst h
      exact cstepStar_refl _ _ _ _
  | cons a rest ih =>
      simp only [execTrace] at h
      cases hs : execStep st a with
      | none => simp [hs] at h
      | some st₁ =>
          simp only [hs] at h
          exact cstepStar_step (execStep_sound hs) (ih h)

/-- Concrete initial configuration for Producer–Consumer (`v₀ = 42`, empty heap, `full = 0`). -/
def prodConsInit : ConcreteState :=
  ⟨prodConsCmd 42, [], [], []⟩

/-- Concrete 20-step interleaving schedule transferring payload `42` from Producer to Consumer
    via `bufLock` and disposing both cells with zero leaks. -/
def prodConsSchedule : List StepAction :=
  [ .parL (.inSeq (.allocAt 0)),                         -- Producer: varX := alloc(42) -> loc 0
    .parL .head,                                         -- Producer: seqSkip
    .parL (.inSeq (.allocAt 1)),                         -- Producer: varSlot := alloc(varX) -> loc 1
    .parL .head,                                         -- Producer: seqSkip
    .parL .head,                                         -- Producer: acquire bufLock (full = 0)
    .parL (.inLockA (.inSeq .head)),                     -- Producer: varBuf := varSlot (= 1)
    .parL (.inLockA .head),                              -- Producer: seqSkip inside lock
    .parL (.inLockA .head),                              -- Producer: varFull := 1
    .parL .head,                                         -- Producer: release bufLock
    .parR (.inSeq .head),                                -- Consumer: acquire bufLock (full = 1)
    .parR (.inSeq (.inLockA (.inSeq .head))),            -- Consumer: varSlotC := varBuf (= 1)
    .parR (.inSeq (.inLockA .head)),                     -- Consumer: seqSkip inside lock
    .parR (.inSeq (.inLockA .head)),                     -- Consumer: varFull := 0
    .parR (.inSeq .head),                                -- Consumer: release bufLock
    .parR .head,                                         -- Consumer: seqSkip
    .parR (.inSeq .head),                                -- Consumer: varY := [varSlotC] (= 0)
    .parR .head,                                         -- Consumer: seqSkip
    .parR (.inSeq .head),                                -- Consumer: dispose(varSlotC) (free 1)
    .parR .head,                                         -- Consumer: seqSkip
    .parR (.inSeq .head),                                -- Consumer: varZ := [varY] (= 42)
    .parR .head,                                         -- Consumer: seqSkip
    .parR .head,                                         -- Consumer: dispose(varY) (free 0)
    .head ]                                              -- Join: parSkip -> skip

/-- Expected final state of `prodConsSchedule`. -/
def prodConsFinal : ConcreteState :=
  ⟨.skip,
   [(varZ, 42), (varY, 0), (varFull, 0), (varSlotC, 1),
    (varFull, 1), (varBuf, 1), (varSlot, 1), (varX, 0)],
   [], []⟩

/-- Kernel-checked (`rfl`) concrete Producer–Consumer ownership-transfer trace: terminates with
    `varZ = 42`, `varFull = 0`, empty memory `[]`, and all locks released. -/
theorem trace_prodCons_rfl : execTrace prodConsInit prodConsSchedule = some prodConsFinal := rfl

/-- Empty concrete memory list equals `emptyMem`. -/
theorem cmemGet_nil : cmemGet [] = emptyMem := rfl

/-- Empty concrete lock list equals `lockFreeAll`. -/
theorem clocksGet_nil : clocksGet [] = lockFreeAll := by
  funext r
  simp [clocksGet, lockFreeAll]

/-- Operational `CStepStar` witness lifted from `trace_prodCons_rfl`: Producer transfers payload
    `42` to Consumer (`cstoreGet final varZ = 42`) with zero memory leaks (`cmemGet [] = emptyMem`). -/
theorem trace_prodCons_verified :
    CStepStar (prodConsCmd 42) (cstoreGet []) emptyMem lockFreeAll
      .skip (cstoreGet prodConsFinal.store) emptyMem lockFreeAll ∧
    cstoreGet prodConsFinal.store varZ = 42 ∧
    cstoreGet prodConsFinal.store varFull = 0 := by
  have hst := execTrace_sound trace_prodCons_rfl
  refine ⟨?_, by decide, by decide⟩
  simpa [prodConsInit, prodConsFinal, cmemGet_nil, clocksGet_nil] using hst

/-- Concrete initial configuration for concurrent fractional read-sharing (`l = 0, v = 7`). -/
def parReadInit : ConcreteState :=
  ⟨parReadCmd 0, [], [(0, 7)], []⟩

/-- Left-then-right interleaving schedule for `parReadCmd 0`. -/
def parReadScheduleLR : List StepAction :=
  [.parL .head, .parR .head, .head]

/-- Right-then-left interleaving schedule for `parReadCmd 0`. -/
def parReadScheduleRL : List StepAction :=
  [.parR .head, .parL .head, .head]

/-- Kernel-checked (`rfl`) left-then-right concurrent read-sharing trace. -/
theorem trace_parRead_LR_rfl :
    execTrace parReadInit parReadScheduleLR =
      some ⟨.skip, [(varY, 7), (varX, 7)], [(0, 7)], []⟩ := rfl

/-- Kernel-checked (`rfl`) right-then-left concurrent read-sharing trace. -/
theorem trace_parRead_RL_rfl :
    execTrace parReadInit parReadScheduleRL =
      some ⟨.skip, [(varX, 7), (varY, 7)], [(0, 7)], []⟩ := rfl

/-- Operational `CStepStar` witness for both interleavings of `parReadCmd 0`, plus `decide` proof
    that `parReadCmd 0` has NO data race (`¬ HasRace`). -/
theorem trace_parRead_both_interleavings_verified :
    (¬ HasRace (parReadCmd 0) (fun _ => 0)) ∧
    CStepStar (parReadCmd 0) (cstoreGet []) (cmemGet [(0, 7)]) lockFreeAll
      .skip (cstoreGet [(varY, 7), (varX, 7)]) (cmemGet [(0, 7)]) lockFreeAll ∧
    CStepStar (parReadCmd 0) (cstoreGet []) (cmemGet [(0, 7)]) lockFreeAll
      .skip (cstoreGet [(varX, 7), (varY, 7)]) (cmemGet [(0, 7)]) lockFreeAll := by
  refine ⟨by decide, ?_, ?_⟩
  · simpa [parReadInit, clocksGet_nil] using execTrace_sound trace_parRead_LR_rfl
  · simpa [parReadInit, clocksGet_nil] using execTrace_sound trace_parRead_RL_rfl

/-- Kernel-checked (`decide`) witness that `[0] := 1 ‖ [0] := 2` has an immediate data race. -/
theorem witness_writeWriteRace_decide :
    HasRace (writeWriteRaceCmd 0) (fun _ => 0) := by
  decide

/-- Kernel-checked (`decide`) witness that `[0] := 1 ‖ varX := [0]` has an immediate data race. -/
theorem witness_writeReadRace_decide :
    HasRace (writeReadRaceCmd 0) (fun _ => 0) := by
  decide

end PNP.OH07DataRaceFreedomAndBufferTheorem
