/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchmidtSabel21ThreeLockTranslationTheorem
import PNP.SchmidtSabel21TwoLockImpossibilityTheorem

/-!
# Schmidt-Schauss and Sabel (2021): Minimal Synchronizing Lock Separation Atlas

Unified zero-Mathlib (`ml = 0`, `R = 0`) atlas packaging the complete formalization of:
- Manfred Schmidt-Schauss and David Sabel,
  *"Minimal Translations from Synchronous Communication to Synchronizing Locks"*,
  *EXPRESS/SOS 2021*, EPTCS Vol. 339, pp. 59-75 (`doi:10.4204/EPTCS.339.7`,
  `arXiv:2108.11226v1`; Extended Version `arXiv:2107.14651v2`).

## Module Architecture

1. **`PNP.SchmidtSabel21SyncLockCore`:** `SYNCSIMPLE`, `LOCKSIMPLE_{k,IS}`, convergence, and symmetries.
2. **`PNP.SchmidtSabel21ThreeLockTranslationTheorem`:** `tau3` (`Theorem 2.9`) and standardization (`Theorem B.4`).
3. **`PNP.SchmidtSabel21OneLockAndBlockingTypesCore`:** `k = 1` (`Theorem 3.2`) and `k >= 2` blocking types (`Lem 5.3`).
4. **`PNP.SchmidtSabel21TwoLockReductionCore` & `PNP.SchmidtSabel21TwoLockImpossibilityTheorem`:**
   `k = 2` refutation across all 16 blocking types (`Theorem 5.17`) and `BP in {b, n}^2`.
5. **Section 2 Concrete Witnesses (`this module`):**
   `tau3` NC at `(false, false, false)` on `?X`; `Prop 5.13 Step 3(c)` witness `P1 T2` / `T1 P2 T1 P1`;
   and `k = 2` witness `!!!0 | ??!X` refuting `(P1 T2, T1 P2 T2)` at `(true, true)`.
-/

set_option autoImplicit false

namespace PNP.SchmidtSabel21SyncLockSeparationAtlas

open PNP.Huet80AbstractRewritingCore
open PNP.SchmidtSabel21

/-! ## Section 1: Minimal Lock-Count Separation Theorem and Unified Package -/

/-- Complete formal package bundling all positive, structural, and impossibility results from
    Schmidt-Schauss and Sabel (2021) across `k = 1`, `k = 2`, and `k = 3` binary locks. -/
structure SchmidtSabel21SyncLockPackage : Prop where
  -- Theorem 2.9: `tau3` at `(false, true, true)` is a correct 3-lock translation.
  tau3Correct : CorrectTranslation 3 initStore3 tau3
  -- Theorem B.4: general blocking patterns `BP in {b, n}^k` reduce bijectively to `allBPattern`.
  stdEquiv :
    forall (k : Nat) (BP : BlockingPattern k) (IS : Store k) (tau : LockTranslation k),
      CorrectGenTranslation k BP IS tau <-> CorrectTranslation k (stdStore BP IS) (stdTrans BP tau)
  -- Lemma 3.1: structural normal form for any hypothetical 1-lock translation.
  oneLockStructure :
    forall (IS : Store 1) (tau : LockTranslation 1), CorrectTranslation 1 IS tau ->
      ((Exists fun rest => tau.bang = .put 0 :: rest) \/
        (Exists fun r1 => Exists fun r3 => tau.bang = r1 ++ [.put 0, .put 0] ++ r3)) /\
      ((Exists fun rest => tau.ques = .put 0 :: rest) \/
        (Exists fun r1 => Exists fun r3 => tau.ques = r1 ++ [.put 0, .put 0] ++ r3))
  -- Theorem 3.2: no compositional translation into 1 binary lock is correct.
  oneLockImpossible :
    forall (IS : Store 1) (tau : LockTranslation 1), Not (CorrectTranslation 1 IS tau)
  -- Lemma 4.1: `tau(! | ?)` can completely execute all operations of `tau(!)` and `tau(?)`.
  fullExec :
    forall {k : Nat} (IS : Store k) (tau : LockTranslation k), CorrectTranslation k IS tau ->
      Exists fun C' : Store k =>
        RedStar (LockStep k) (tau.transProc [.send .zero, .recv .zero], IS)
          ([LockSubproc.mk [] .zero, LockSubproc.mk [] .zero], C')
  -- Proposition 4.2: total `put i` counts never exceed total `take i` counts in `tau(!) ++ tau(?)`.
  putTakeIneq :
    forall {k : Nat} (IS : Store k) (tau : LockTranslation k), CorrectTranslation k IS tau ->
      forall i : Fin k,
        countPutOp i tau.bang + countPutOp i tau.ques <=
        countTakeOp i tau.bang + countTakeOp i tau.ques
  -- Lemma 4.4: both `tau(!)` and `tau(?)` admit a single or double blocking prefix.
  hasBlockingType :
    forall {k : Nat} (IS : Store k) (tau : LockTranslation k), CorrectTranslation k IS tau ->
      Exists fun bt : TransBlockingType k =>
        HasBlockingPrefix IS tau.bang bt.bang /\ HasBlockingPrefix IS tau.ques bt.ques
  -- Lemma 4.5 (`double` boundary witness): `double 0` at `IS 0 = false` need not start with `take`.
  doublePutFirstWitness :
    HasBlockingPrefix (fun _ : Fin 2 => false) [.put 0, .put 0] (.double 0) /\
    (fun _ : Fin 2 => false) 0 = false
  -- Lemma 5.3: `tau(!)` cannot start with `T1+ T2` or `T2+ T1`.
  noT1T2Prefix :
    forall (IS : Store 2) (tau : LockTranslation 2), CorrectTranslation 2 IS tau -> NoT1T2Prefix tau
  -- Proposition 5.9: shifted refutation of `(Pi Pi, Pj Pj)`.
  twoLockProp59 :
    forall {K : Store 2} {tau : LockTranslation 2},
      FlatMustConvAt2 K tau -> NoT1T2Prefix tau -> forall i j : Fin 2,
      HasBlockingPrefix K tau.bang (.double i) -> HasBlockingPrefix K tau.ques (.double j) -> False
  -- Proposition 5.10: shifted refutation of same-lock single/double pairs.
  twoLockProp510 :
    forall {K : Store 2} {tau : LockTranslation 2} (btB btQ : BlockingSubType 2),
      FlatMustConvAt2 K tau ->
      HasBlockingPrefix K tau.bang btB -> HasBlockingPrefix K tau.ques btQ ->
      ((btB = .double 0 /\ btQ = .single 0) \/ (btB = .single 0 /\ btQ = .double 0) \/
       (btB = .single 0 /\ btQ = .single 0) \/ (btB = .double 1 /\ btQ = .single 1) \/
       (btB = .single 1 /\ btQ = .double 1) \/ (btB = .single 1 /\ btQ = .single 1)) -> False
  -- Lemma 5.11: shifted refutation of mixed-lock single/double pairs.
  twoLockLem511 :
    (forall {K : Store 2} {tau : LockTranslation 2} (i j : Fin 2), Not (i = j) ->
      FlatMustConvAt2 K tau ->
      HasBlockingPrefix K tau.bang (.double i) -> HasBlockingPrefix K tau.ques (.single j) -> False) /\
    (forall {K : Store 2} {tau : LockTranslation 2} (i j : Fin 2), Not (i = j) ->
      FlatMustConvAt2 K tau ->
      HasBlockingPrefix K tau.bang (.single i) -> HasBlockingPrefix K tau.ques (.double j) -> False)
  -- Proposition 5.13 & Corollary 5.14: `(P1, P2)` forces nontrivial trailing takes.
  twoLockCor514 :
    forall {K : Store 2} {tau : LockTranslation 2},
      FlatMustConvAt2 K tau ->
      HasBlockingPrefix K tau.bang (.single 0) -> HasBlockingPrefix K tau.ques (.single 1) ->
      (Exists fun pre => Exists fun i : Fin 2 => tau.bang = pre ++ [.take i]) /\
      (Exists fun pre => Exists fun j : Fin 2 => tau.ques = pre ++ [.take j])
  -- Proposition 5.16: `(P1, P2)` is impossible for any correct translation at `k = 2`.
  twoLockProp516 :
    forall {IS : Store 2} {tau : LockTranslation 2},
      CorrectTranslation 2 IS tau ->
      HasBlockingPrefix IS tau.bang (.single 0) -> HasBlockingPrefix IS tau.ques (.single 1) -> False
  -- Theorem 5.17: no compositional translation into `LOCKSIMPLE_{2, IS}` is correct.
  twoLockImpossible :
    forall (IS : Store 2) (tau : LockTranslation 2), Not (CorrectTranslation 2 IS tau)
  -- Theorem 5.17 (Appendix B): impossibility extends to all blocking patterns `BP in {b, n}^2`.
  twoLockGenImpossible :
    forall (BP : BlockingPattern 2) (IS : Store 2) (tau : LockTranslation 2),
      Not (CorrectGenTranslation 2 BP IS tau)

/-- Constructive atlas witness realizing `SchmidtSabel21SyncLockPackage`. -/
theorem schmidtSabel21_sync_lock_package : SchmidtSabel21SyncLockPackage where
  tau3Correct := theorem_2_9_tau3_correct
  stdEquiv := theorem_b_4_standardization
  oneLockStructure := lem_3_1_one_lock_structure
  oneLockImpossible := thm_3_2_one_lock_impossible
  fullExec := lem_4_1_full_execution
  putTakeIneq := prop_4_2_put_take_ineq
  hasBlockingType := lem_4_4_has_blocking_type
  doublePutFirstWitness := lem_4_5_double_put_first_witness
  noT1T2Prefix := lem_5_3_no_t1_t2_prefix
  twoLockProp59 := fun hf hno i j hb hq => prop_5_9_shifted hf hno i j hb hq
  twoLockProp510 := fun btB btQ hf hb hq hcase => prop_5_10_shifted hf btB btQ hb hq hcase
  twoLockLem511 :=
    And.intro (fun i j hne hf hb hq => lem_5_11_double_single_shifted hf i j hne hb hq)
      (fun i j hne hf hb hq => lem_5_11_single_double_shifted hf i j hne hb hq)
  twoLockCor514 := fun hf hb hq => cor_5_14_nontrivial_t1_t2_suffix hf hb hq
  twoLockProp516 := fun hcorr hb hq => prop_5_16_refute_p1_p2 hcorr hb hq
  twoLockImpossible := thm_5_17_two_lock_impossible
  twoLockGenImpossible := thm_5_17_gen_blocking_impossible

/-- Generalized one-lock impossibility for any blocking pattern `BP in {b, n}^1` via
    `theorem_b_4_standardization` and `thm_3_2_one_lock_impossible`. -/
theorem thm_3_2_gen_blocking_impossible (BP : BlockingPattern 1) (IS : Store 1)
    (tau : LockTranslation 1) : Not (CorrectGenTranslation 1 BP IS tau) :=
  fun hcorr => thm_3_2_one_lock_impossible (stdStore BP IS) (stdTrans BP tau)
    ((theorem_b_4_standardization 1 BP IS tau).mp hcorr)

/-- **Minimal Synchronizing Lock Separation Theorem (`Theorems 2.9, 3.2, 5.17, and B.4`):**
    exactly `k = 3` binary synchronizing locks are necessary and sufficient for a correct
    compositional translation from `SYNCSIMPLE` into `LOCKSIMPLE_{k, BP, IS}`: a correct
    translation exists at `k = 3` (`tau3` with `initStore3 = (false, true, true)`), whereas
    every translation fails for `k = 1` and `k = 2` across all stores `IS` and all blocking
    patterns `BP in {b, n}^k`. -/
theorem SyncLockMinimalNumberTheorem :
    (Exists fun IS : Store 3 => Exists fun tau : LockTranslation 3 =>
      CorrectTranslation 3 IS tau) /\
    CorrectTranslation 3 initStore3 tau3 /\
    (forall (IS : Store 1) (tau : LockTranslation 1), Not (CorrectTranslation 1 IS tau)) /\
    (forall (BP : BlockingPattern 1) (IS : Store 1) (tau : LockTranslation 1),
      Not (CorrectGenTranslation 1 BP IS tau)) /\
    (forall (IS : Store 2) (tau : LockTranslation 2), Not (CorrectTranslation 2 IS tau)) /\
    (forall (BP : BlockingPattern 2) (IS : Store 2) (tau : LockTranslation 2),
      Not (CorrectGenTranslation 2 BP IS tau)) :=
  And.intro (Exists.intro initStore3 (Exists.intro tau3 theorem_2_9_tau3_correct))
    (And.intro theorem_2_9_tau3_correct
      (And.intro thm_3_2_one_lock_impossible
        (And.intro thm_3_2_gen_blocking_impossible
          (And.intro thm_5_17_two_lock_impossible thm_5_17_gen_blocking_impossible))))

/-! ## Section 2: Concrete Counterexamples and Falsification Witnesses -/

/-- Empty initial 3-lock store `(false, false, false)`. -/
def emptyStore3 : Store 3 := store3 false false false

/-- At `IS = (false, false, false)`, `tau3` erroneously accepts `?X` (`[.recv .succ]`):
    `tau3(?) = [put 2, take 1]` succeeds immediately without any `!` partner. -/
theorem tau3_emptyStore3_recvSucc_lockMayConv :
    LockMayConv 3 (tau3.transProc [.recv .succ], emptyStore3) := by
  have hs1 : LockStep 3
      ([LockSubproc.mk [.put 2, .take 1] .succ], emptyStore3)
      ([LockSubproc.mk [.take 1] .succ], Store.set emptyStore3 2 true) :=
    LockStep.putStep [] [] 2 [.take 1] .succ emptyStore3 rfl
  have hs2 : LockStep 3
      ([LockSubproc.mk [.take 1] .succ], Store.set emptyStore3 2 true)
      ([LockSubproc.mk [] .succ], Store.set (Store.set emptyStore3 2 true) 1 false) :=
    LockStep.takeStep [] [] 1 [] .succ (Store.set emptyStore3 2 true)
  exact Exists.intro ([LockSubproc.mk [] .succ], Store.set (Store.set emptyStore3 2 true) 1 false)
    (And.intro (RedStar.tail (RedStar.single hs1) hs2) (by simp [IsSuccLockCfg, IsSuccLock]))

/-- Negative control for `Theorem 2.9`: `tau3` is NOT correct at `IS = (false, false, false)`,
    witnessed by `[.recv .succ]` (`?X`), which cannot synchronize in `SYNCSIMPLE`. -/
theorem tau3_emptyStore3_not_correct : Not (CorrectTranslation 3 emptyStore3 tau3) := by
  intro hcorr
  match (hcorr [.recv .succ]).1.mpr tau3_emptyStore3_recvSucc_lockMayConv with
  | Exists.intro Q (And.intro hred hsucc) =>
    cases RedStar.cases_head hred with
    | inl hEq => rw [<- hEq] at hsucc; simp [IsSuccSync] at hsucc
    | inr hst =>
      match hst with
      | Exists.intro _ (And.intro hs _) =>
        suffices hgen : forall A B : SyncProc, SyncStep A B -> A = [.recv .succ] -> False from
          hgen _ _ hs rfl
        intro A B hAB hA
        cases hAB with
        | comm pre _ _ _ _ => cases pre <;> simp at hA
        | commSym pre mid _ _ _ => cases pre with | nil => cases mid <;> simp at hA | cons _ _ => simp at hA

/-- Send component `P1 T2` of the minimal `Prop 5.13 Step 3(c)` witness (`IS = (true, true)`). -/
def step3cBang : List (LockOp 2) := [.put 0, .take 1]

/-- Receive component `T1 P2 T1 P1` of the minimal `Prop 5.13 Step 3(c)` witness. -/
def step3cQues : List (LockOp 2) := [.take 0, .put 1, .take 0, .put 0]

/-- Minimal two-lock translation witnessing the `Prop 5.13 Step 3(c)` paper omission. -/
def step3cTau : LockTranslation 2 := LockTranslation.mk step3cBang step3cQues

/-- `step3cTau` satisfies blocking type `(P1, P2)` at `(true, true)` and ends in `P1`. -/
theorem step3cTau_has_p1_p2_type :
    HasBlockingPrefix (store2 true true) step3cTau.bang (.single 0) /\
    HasBlockingPrefix (store2 true true) step3cTau.ques (.single 1) /\
    step3cTau.ques = [.take 0, .put 1, .take 0] ++ [.put 0] := by
  refine And.intro ?_ (And.intro ?_ rfl)
  . exact Exists.intro [] (Exists.intro [.take 1]
      (And.intro rfl (And.intro (fun _ h => by simp at h)
        (Exists.intro (store2 true true) (And.intro rfl rfl)))))
  . refine Exists.intro [.take 0] (Exists.intro [.take 0, .put 0]
      (And.intro rfl (And.intro ?_ (Exists.intro (store2 false true) (And.intro ?_ rfl)))))
    . intro o ho; simp only [List.mem_singleton] at ho; rw [ho]; exact And.intro (by decide) (by decide)
    . simp only [execOps, store2_set0]

/-- Intermediate `Prop 5.13` process leaving `P1 | P2 T1 P1` (`[.put 0]` and
    `[.put 1, .take 0, .put 0]`), falsifying the literal `Step 3(c)` claim that both active
    subprocesses must start with `P2`. -/
def step3cMidProc : LockProc 2 :=
  [LockSubproc.mk [] .zero, LockSubproc.mk [] .zero,
   LockSubproc.mk [.put 0] .succ, LockSubproc.mk [.put 1, .take 0, .put 0] .zero]

/-- Deadlocked normal form reached from `step3cMidProc` via repaired `Step 1` re-entry. -/
def step3cDeadlockProc : LockProc 2 :=
  [LockSubproc.mk [] .zero, LockSubproc.mk [] .zero,
   LockSubproc.mk [.put 0] .succ, LockSubproc.mk [] .zero]

/-- Explicit execution witnessing that `step3cTau` on `!0 | !0 | ?X | ?0` reaches
    `P1 | P2 T1 P1` (refuting literal `Step 3(c)`) and then deadlocks via `Step 1` re-entry. -/
theorem step3c_falsifies_literal_and_deadlocks :
    RedStar (LockStep 2)
      (step3cTau.transProc [.send .zero, .send .zero, .recv .succ, .recv .zero], store2 true true)
      (step3cMidProc, store2 true false) /\
    (Not (Exists fun r : List (LockOp 2) => (LockSubproc.mk [.put 0] .succ).ops = .put 1 :: r)) /\
    RedStar (LockStep 2) (step3cMidProc, store2 true false) (step3cDeadlockProc, store2 true true) /\
    Not (LockMustConv 2
      (step3cTau.transProc [.send .zero, .send .zero, .recv .succ, .recv .zero], store2 true true)) := by
  let b0 : LockSubproc 2 := LockSubproc.mk [.put 0, .take 1] .zero
  let b1 : LockSubproc 2 := LockSubproc.mk [.take 1] .zero
  let bE : LockSubproc 2 := LockSubproc.mk [] .zero
  let q0s : LockSubproc 2 := LockSubproc.mk [.take 0, .put 1, .take 0, .put 0] .succ
  let q1s : LockSubproc 2 := LockSubproc.mk [.put 1, .take 0, .put 0] .succ
  let q2s : LockSubproc 2 := LockSubproc.mk [.take 0, .put 0] .succ
  let q3s : LockSubproc 2 := LockSubproc.mk [.put 0] .succ
  let q0z : LockSubproc 2 := LockSubproc.mk [.take 0, .put 1, .take 0, .put 0] .zero
  let q1z : LockSubproc 2 := LockSubproc.mk [.put 1, .take 0, .put 0] .zero
  let q2z : LockSubproc 2 := LockSubproc.mk [.take 0, .put 0] .zero
  let q3z : LockSubproc 2 := LockSubproc.mk [.put 0] .zero
  have s1 : LockStep 2 ([b0, b0, q0s, q0z], store2 true true) ([b0, b0, q1s, q0z], store2 false true) := by
    simpa [b0, q0s, q1s, q0z, store2_set0] using
      LockStep.takeStep [b0, b0] [q0z] (0 : Fin 2) [.put 1, .take 0, .put 0] .succ (store2 true true)
  have s2 : LockStep 2 ([b0, b0, q1s, q0z], store2 false true) ([b0, b0, q1s, q1z], store2 false true) := by
    simpa [b0, q1s, q0z, q1z, store2_set0] using
      LockStep.takeStep [b0, b0, q1s] [] (0 : Fin 2) [.put 1, .take 0, .put 0] .zero (store2 false true)
  have s3 : LockStep 2 ([b0, b0, q1s, q1z], store2 false true) ([b1, b0, q1s, q1z], store2 true true) := by
    simpa [b0, b1, q1s, q1z, store2_set0] using
      LockStep.putStep [] [b0, q1s, q1z] (0 : Fin 2) [.take 1] .zero (store2 false true) rfl
  have s4 : LockStep 2 ([b1, b0, q1s, q1z], store2 true true) ([bE, b0, q1s, q1z], store2 true false) := by
    simpa [b1, bE, b0, q1s, q1z, store2_set1] using
      LockStep.takeStep [] [b0, q1s, q1z] (1 : Fin 2) [] .zero (store2 true true)
  have s5 : LockStep 2 ([bE, b0, q1s, q1z], store2 true false) ([bE, b0, q2s, q1z], store2 true true) := by
    simpa [bE, b0, q1s, q2s, q1z, store2_set1] using
      LockStep.putStep [bE, b0] [q1z] (1 : Fin 2) [.take 0, .put 0] .succ (store2 true false) rfl
  have s6 : LockStep 2 ([bE, b0, q2s, q1z], store2 true true) ([bE, b0, q3s, q1z], store2 false true) := by
    simpa [bE, b0, q2s, q3s, q1z, store2_set0] using
      LockStep.takeStep [bE, b0] [q1z] (0 : Fin 2) [.put 0] .succ (store2 true true)
  have s7 : LockStep 2 ([bE, b0, q3s, q1z], store2 false true) ([bE, b1, q3s, q1z], store2 true true) := by
    simpa [bE, b0, b1, q3s, q1z, store2_set0] using
      LockStep.putStep [bE] [q3s, q1z] (0 : Fin 2) [.take 1] .zero (store2 false true) rfl
  have s8 : LockStep 2 ([bE, b1, q3s, q1z], store2 true true) ([bE, bE, q3s, q1z], store2 true false) := by
    simpa [bE, b1, q3s, q1z, store2_set1] using
      LockStep.takeStep [bE] [q3s, q1z] (1 : Fin 2) [] .zero (store2 true true)
  have hmid : RedStar (LockStep 2)
      (step3cTau.transProc [.send .zero, .send .zero, .recv .succ, .recv .zero], store2 true true)
      (step3cMidProc, store2 true false) :=
    show RedStar (LockStep 2) ([b0, b0, q0s, q0z], store2 true true) ([bE, bE, q3s, q1z], store2 true false) from
      .tail (.tail (.tail (.tail (.tail (.tail (.tail (.single s1) s2) s3) s4) s5) s6) s7) s8
  have s9 : LockStep 2 ([bE, bE, q3s, q1z], store2 true false) ([bE, bE, q3s, q2z], store2 true true) := by
    simpa [bE, q3s, q1z, q2z, store2_set1] using
      LockStep.putStep [bE, bE, q3s] [] (1 : Fin 2) [.take 0, .put 0] .zero (store2 true false) rfl
  have s10 : LockStep 2 ([bE, bE, q3s, q2z], store2 true true) ([bE, bE, q3s, q3z], store2 false true) := by
    simpa [bE, q3s, q2z, q3z, store2_set0] using
      LockStep.takeStep [bE, bE, q3s] [] (0 : Fin 2) [.put 0] .zero (store2 true true)
  have s11 : LockStep 2 ([bE, bE, q3s, q3z], store2 false true) ([bE, bE, q3s, bE], store2 true true) := by
    simpa [bE, q3s, q3z, store2_set0] using
      LockStep.putStep [bE, bE, q3s] [] (0 : Fin 2) [] .zero (store2 false true) rfl
  have hdead : RedStar (LockStep 2) (step3cMidProc, store2 true false) (step3cDeadlockProc, store2 true true) :=
    show RedStar (LockStep 2) ([bE, bE, q3s, q1z], store2 true false) ([bE, bE, q3s, bE], store2 true true) from
      .tail (.tail (.single s9) s10) s11
  have hnf : IsNormalForm (LockStep 2) (step3cDeadlockProc, store2 true true) := by
    apply isNormalForm_of_all_blocked
    intro sub hmem
    simp only [step3cDeadlockProc, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    . exact Or.inl rfl
    . exact Or.inl rfl
    . exact Or.inr (Exists.intro 0 (Exists.intro [] (And.intro rfl rfl)))
    . exact Or.inl rfl
  have hns : Not (IsSuccLockCfg (step3cDeadlockProc, store2 true true)) := by
    simp [IsSuccLockCfg, IsSuccLock, step3cDeadlockProc]
  refine And.intro hmid (And.intro (fun h => by match h with | Exists.intro _ hp => cases hp)
    (And.intro hdead (lockDeadlock_not_mustConv (RedStar.trans hmid hdead) hnf hns)))

/-- Send component `P1 T2` of the concrete `k = 2` counterexample translation. -/
def k2CeBang : List (LockOp 2) := [.put 0, .take 1]

/-- Receive component `T1 P2 T2` of the concrete `k = 2` counterexample translation. -/
def k2CeQues : List (LockOp 2) := [.take 0, .put 1, .take 1]

/-- Concrete `k = 2` candidate translation `(P1 T2, T1 P2 T2)` at `(true, true)`. -/
def k2CeTau : LockTranslation 2 := LockTranslation.mk k2CeBang k2CeQues

/-- Separating `SYNCSIMPLE` process `!!!0 | ??!X` (`3`-deep send and `2`-deep receive). -/
def k2CeSyncProc : SyncProc := [.send (.send (.send .zero)), .recv (.recv (.send .succ))]

/-- `k2CeTau` satisfies `(P1, P2)` blocking at `(true, true)` and trailing takes on both sides. -/
theorem k2CeTau_blocking_and_takes :
    HasBlockingPrefix (store2 true true) k2CeTau.bang (.single 0) /\
    HasBlockingPrefix (store2 true true) k2CeTau.ques (.single 1) /\
    k2CeTau.bang = [.put 0] ++ [.take 1] /\
    k2CeTau.ques = [.take 0, .put 1] ++ [.take 1] := by
  refine And.intro ?_ (And.intro ?_ (And.intro rfl rfl))
  . exact Exists.intro [] (Exists.intro [.take 1]
      (And.intro rfl (And.intro (fun _ h => by simp at h)
        (Exists.intro (store2 true true) (And.intro rfl rfl)))))
  . refine Exists.intro [.take 0] (Exists.intro [.take 1]
      (And.intro rfl (And.intro ?_ (Exists.intro (store2 false true) (And.intro ?_ rfl)))))
    . intro o ho; simp only [List.mem_singleton] at ho; rw [ho]; exact And.intro (by decide) (by decide)
    . simp only [execOps, store2_set0]

/-- In `SYNCSIMPLE`, `!!!0 | ??!X` reduces only to `!0 | !X` and therefore cannot reach `succ`. -/
theorem k2Ce_not_syncMayConv : Not (SyncMayConv k2CeSyncProc) := by
  let s0 : SyncProc := [.send (.send (.send .zero)), .recv (.recv (.send .succ))]
  let s1 : SyncProc := [.send (.send .zero), .recv (.send .succ)]
  let s2 : SyncProc := [.send .zero, .send .succ]
  let Inv : SyncProc -> Prop := fun P => P = s0 \/ P = s1 \/ P = s2
  have ex2 : forall (a b : SyncSubproc) (pre mid post : SyncProc) (x y : SyncSubproc),
      [a, b] = pre ++ [x] ++ mid ++ [y] ++ post ->
      a = x /\ b = y /\ pre = [] /\ mid = [] /\ post = [] := by
    intro a b pre mid post x y heq
    cases pre with
    | nil => cases mid with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        exact And.intro heq.1 (And.intro heq.2.1 (And.intro rfl (And.intro rfl heq.2.2.symm)))
      | cons _ ms => cases ms <;> simp at heq
    | cons _ ps => cases ps <;> cases mid <;> simp at heq
  have hstep : forall A B : SyncProc, Inv A -> SyncStep A B -> Inv B := fun A B hA hs => by
    cases hs with
    | comm pre mid post u1 u2 =>
      rcases hA with h0 | h1 | h2
      . let m := ex2 _ _ pre mid post (.send u1) (.recv u2) h0.symm
        cases m.1; cases m.2.1; rw [m.2.2.1, m.2.2.2.1, m.2.2.2.2]; exact Or.inr (Or.inl rfl)
      . let m := ex2 _ _ pre mid post (.send u1) (.recv u2) h1.symm
        cases m.1; cases m.2.1; rw [m.2.2.1, m.2.2.2.1, m.2.2.2.2]; exact Or.inr (Or.inr rfl)
      . cases (ex2 _ _ pre mid post (.send u1) (.recv u2) h2.symm).2.1
    | commSym pre mid post u1 u2 =>
      rcases hA with h0 | h1 | h2
      . cases (ex2 _ _ pre mid post (.recv u2) (.send u1) h0.symm).1
      . cases (ex2 _ _ pre mid post (.recv u2) (.send u1) h1.symm).1
      . cases (ex2 _ _ pre mid post (.recv u2) (.send u1) h2.symm).1
  have hred : forall A B : SyncProc, RedStar SyncStep A B -> Inv A -> Inv B := fun A B hr hA => by
    induction hr with | refl => exact hA | tail _ hs ih => exact hstep _ _ ih hs
  intro hmay
  match hmay with
  | Exists.intro Q (And.intro hPQ hsucc) =>
    rcases hred _ Q hPQ (Or.inl rfl) with h | h | h <;> rw [h] at hsucc <;> simp [IsSuccSync, s0, s1, s2] at hsucc

/-- In `LOCKSIMPLE_{2, (true, true)}`, `k2CeTau.transProc k2CeSyncProc` executes a 10-step
    interleaving that reaches `succ` in the second subprocess. -/
theorem k2Ce_lockMayConv :
    LockMayConv 2 (k2CeTau.transProc k2CeSyncProc, store2 true true) := by
  let a0 : LockSubproc 2 := LockSubproc.mk [.put 0, .take 1, .put 0, .take 1, .put 0, .take 1] .zero
  let a1 : LockSubproc 2 := LockSubproc.mk [.take 1, .put 0, .take 1, .put 0, .take 1] .zero
  let a2 : LockSubproc 2 := LockSubproc.mk [.put 0, .take 1, .put 0, .take 1] .zero
  let c0 : LockSubproc 2 := LockSubproc.mk [.take 0, .put 1, .take 1, .take 0, .put 1, .take 1, .put 0, .take 1] .succ
  let c1 : LockSubproc 2 := LockSubproc.mk [.put 1, .take 1, .take 0, .put 1, .take 1, .put 0, .take 1] .succ
  let c2 : LockSubproc 2 := LockSubproc.mk [.take 1, .take 0, .put 1, .take 1, .put 0, .take 1] .succ
  let c3 : LockSubproc 2 := LockSubproc.mk [.take 0, .put 1, .take 1, .put 0, .take 1] .succ
  let c4 : LockSubproc 2 := LockSubproc.mk [.put 1, .take 1, .put 0, .take 1] .succ
  let c5 : LockSubproc 2 := LockSubproc.mk [.take 1, .put 0, .take 1] .succ
  let c6 : LockSubproc 2 := LockSubproc.mk [.put 0, .take 1] .succ
  let c7 : LockSubproc 2 := LockSubproc.mk [.take 1] .succ
  let c8 : LockSubproc 2 := LockSubproc.mk [] .succ
  have s1 : LockStep 2 ([a0, c0], store2 true true) ([a0, c1], store2 false true) := by
    simpa [a0, c0, c1, store2_set0] using LockStep.takeStep [a0] [] (0 : Fin 2)
      [.put 1, .take 1, .take 0, .put 1, .take 1, .put 0, .take 1] .succ (store2 true true)
  have s2 : LockStep 2 ([a0, c1], store2 false true) ([a1, c1], store2 true true) := by
    simpa [a0, a1, c1, store2_set0] using LockStep.putStep [] [c1] (0 : Fin 2)
      [.take 1, .put 0, .take 1, .put 0, .take 1] .zero (store2 false true) rfl
  have s3 : LockStep 2 ([a1, c1], store2 true true) ([a2, c1], store2 true false) := by
    simpa [a1, a2, c1, store2_set1] using LockStep.takeStep [] [c1] (1 : Fin 2)
      [.put 0, .take 1, .put 0, .take 1] .zero (store2 true true)
  have s4 : LockStep 2 ([a2, c1], store2 true false) ([a2, c2], store2 true true) := by
    simpa [a2, c1, c2, store2_set1] using LockStep.putStep [a2] [] (1 : Fin 2)
      [.take 1, .take 0, .put 1, .take 1, .put 0, .take 1] .succ (store2 true false) rfl
  have s5 : LockStep 2 ([a2, c2], store2 true true) ([a2, c3], store2 true false) := by
    simpa [a2, c2, c3, store2_set1] using LockStep.takeStep [a2] [] (1 : Fin 2)
      [.take 0, .put 1, .take 1, .put 0, .take 1] .succ (store2 true true)
  have s6 : LockStep 2 ([a2, c3], store2 true false) ([a2, c4], store2 false false) := by
    simpa [a2, c3, c4, store2_set0] using LockStep.takeStep [a2] [] (0 : Fin 2)
      [.put 1, .take 1, .put 0, .take 1] .succ (store2 true false)
  have s7 : LockStep 2 ([a2, c4], store2 false false) ([a2, c5], store2 false true) := by
    simpa [a2, c4, c5, store2_set1] using LockStep.putStep [a2] [] (1 : Fin 2)
      [.take 1, .put 0, .take 1] .succ (store2 false false) rfl
  have s8 : LockStep 2 ([a2, c5], store2 false true) ([a2, c6], store2 false false) := by
    simpa [a2, c5, c6, store2_set1] using LockStep.takeStep [a2] [] (1 : Fin 2)
      [.put 0, .take 1] .succ (store2 false true)
  have s9 : LockStep 2 ([a2, c6], store2 false false) ([a2, c7], store2 true false) := by
    simpa [a2, c6, c7, store2_set0] using LockStep.putStep [a2] [] (0 : Fin 2)
      [.take 1] .succ (store2 false false) rfl
  have s10 : LockStep 2 ([a2, c7], store2 true false) ([a2, c8], store2 true false) := by
    simpa [a2, c7, c8, store2_set1] using LockStep.takeStep [a2] [] (1 : Fin 2) [] .succ (store2 true false)
  have hred : RedStar (LockStep 2) (k2CeTau.transProc k2CeSyncProc, store2 true true)
      ([a2, c8], store2 true false) :=
    show RedStar (LockStep 2) ([a0, c0], store2 true true) ([a2, c8], store2 true false) from
      .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.single s1)
        s2) s3) s4) s5) s6) s7) s8) s9) s10
  exact Exists.intro ([a2, c8], store2 true false) (And.intro hred (by simp [IsSuccLockCfg, IsSuccLock, c8]))

/-- Concrete non-correctness witness for `k = 2`: `k2CeTau = (P1 T2, T1 P2 T2)` at `(true, true)`
    erroneously may-converges on `!!!0 | ??!X`. -/
theorem k2Ce_tau_not_correct : Not (CorrectTranslation 2 (store2 true true) k2CeTau) := by
  intro hcorr
  exact k2Ce_not_syncMayConv ((hcorr k2CeSyncProc).1.mpr k2Ce_lockMayConv)

end PNP.SchmidtSabel21SyncLockSeparationAtlas
