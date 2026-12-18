/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17AlgDecideStep2aCore

/-!
# Verified `FRuns` Bounds for Algorithm 5.2 Slots `35..36`, `40..42`, and Entry Point (Kop & Simonsen 2017, Sec. 5.2)

Self-contained core-Lean, choice-free polynomial `FRuns` correctness and cost proofs for streaming
pattern-binding search (`bodyAnyMatchPat`, `bodyAnyMatchBucket`), compiled-rule disjunction,
confirmation-table stepping, fixpoint iteration, and the top-level Algorithm 5.2 entry point.

## Contents

1. **Confirmation Size Bounds and Verified Program Layout (`algDecideProgV2`):**
   - `encList_stepConfList_size_le`, `encList_iterConfList_size_le`, and the 43-function
     `algDecideProgV2` layout extending `algExtraFns D` with verified slots `40..42` and entry `0`.
2. **Streaming Pattern-Binding Search (`prog[35..36]`):**
   - Verified `FRuns` bound `anyMatchPat_runs` covering `bodyAnyMatchPat` and `bodyAnyMatchBucket`.
3. **Rule Matching, Confirmation Fixpoint, and Entry Point (`prog[40..42]`, `prog[0]`):**
   - Verified `FRuns` bounds `anyRuleMatchV2_runs`, `stepConfV2_runs`, `iterConfV2_runs`, and
     `algDecideEntryV2_runs`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Confirmation Size Bounds and Verified Program Layout (`algDecideProgV2`) -/

/-- Confirmation-table filtering never increases the encoded size of a key list. -/
theorem encList_stepConfList_size_le (D : DeciderATRS) (B : List (Term D.sig))
    (crs : List (CompiledRule D.sig))
    (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))) :
    forall ks : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig))),
      (encList (encStmtKey D) (stepConfList B crs conf ks)).size <= (encList (encStmtKey D) ks).size
  | [] => Nat.le_refl 1
  | k :: ks => by
    have ih := encList_stepConfList_size_le D B crs conf ks
    unfold stepConfList; dsimp only
    cases (memBool k conf || anyRuleMatchPure B (fun f a u => memBool (f, (a, u)) conf) k.1 k.2.1 k.2.2 crs) with
    | true =>
      simp only [ite_true, encList, Val.size]
      exact Nat.add_le_add_right (Nat.add_le_add_left ih _) 1
    | false =>
      simp only [Bool.false_eq_true, ite_false, encList, Val.size]
      exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))

/-- Confirmation-table iteration preserves the encoded size bound `M`. -/
theorem encList_iterConfList_size_le (D : DeciderATRS) (B : List (Term D.sig))
    (crs : List (CompiledRule D.sig))
    (allKeys : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))) {M : Nat}
    (hall : (encList (encStmtKey D) allKeys).size <= M) :
    forall (n : Nat) (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      (encList (encStmtKey D) conf).size <= M ->
      (encList (encStmtKey D) (iterConfList B crs allKeys n conf)).size <= M
  | 0, _, hconf => hconf
  | n + 1, conf, _ =>
    encList_iterConfList_size_le D B crs allKeys hall n (stepConfList B crs conf allKeys)
      (Nat.le_trans (encList_stepConfList_size_le D B crs conf allKeys) hall)


/-- Slot 40: compiled-rule disjunction with exact `crV` index (`var 6`) matching `anyRuleMatchPure`. -/
def bodyAnyRuleMatchV2 : FExpr :=
  .matchPair (.var 0) fFalse
    (.matchPair (.var 0) fFalse
      (.matchPair (.var 3) fFalse
        (.matchPair (.var 0) fFalse
          (.matchPair (.var 1) fFalse
            (.matchPair (.var 6) fFalse
              (.matchPair (.var 1) fFalse
                (.matchPair (.var 1) fFalse
                  (fOr
                    (.matchPair (.call 1 (.pair (.var 4) (.var 8))) fFalse
                      (.matchPair (.call 12 (.pair (.call 8 (.var 8)) (.var 4)))
                        (.call 35 (.pair (.pair (.var 2) (.var 8))
                          (.pair .nil (.pair (.pair (.var 3) (.pair (.var 8) (.var 9))) (.var 13)))))
                        fFalse))
                    (.call 40 (.pair (.var 13) (.var 15)))))))))))

/-- Slot 41: confirmation-table step dispatching rule matching to slot `40` and recursing on slot `41`. -/
def bodyStepConfV2 (D : DeciderATRS) : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 0) .nil
      (.matchPair (.var 3) .nil
        (.matchPair (.var 1) .nil
          (.matchPair (.var 4) .nil
            (.matchPair (.var 1) .nil
              (.letE (.call 41 (.pair (.var 9) (.var 11)))
                (.matchPair
                  (fOr (.call 3 (.pair (.var 9) (.var 7)))
                    (.call 40 (.pair (valConst (encCompiledRules D))
                      (.pair (.pair (.var 3)
                        (.pair (.var 1)
                          (.pair (.call 7 (.pair (.call 7 (.pair (.var 3)
                            (.pair (valConst (encSymTargetSorts D)) fZero))) (.pair (.var 6) .nil))) (.var 2))))
                        (.var 12)))))
                  (.var 0) (.pair (.var 11) (.var 2)))))))))

/-- Slot 42: fixed-iteration confirmation loop calling slot `41` and recursing on slot `42`. -/
def bodyIterConfV2 : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 1) .nil
      (.matchPair (.var 1) .nil
        (.matchPair (.var 4)
          (.var 0)
          (.call 42 (.pair (.var 1)
            (.pair (.var 4) (.pair (.call 41 (.pair (.var 4) (.var 5))) (.var 3))))))))

/-- Slot 0: verified end-to-end entry point for Algorithm 5.2 dispatching iteration to slot `42`. -/
def bodyAlgDecideEntryV2 (D : DeciderATRS) : FExpr :=
  .letE (.call 21 (.pair (.var 0) (valConst (encSortSpecs D))))
    (.letE (.call 26 (.pair (valConst (encDefnSymSpecs D)) (.var 0)))
      (.letE (.call 42 (.pair (.var 0) (.pair (.var 0) (.pair .nil (.var 1)))))
        (.letE (fFst (.call 20 (.pair (.var 3) (.pair fTrue fFalse))))
          (.letE (.call 7 (.pair (valConst (encNat (sortId D D.sortList))) (.pair (fSnd (.var 3)) .nil)))
            (.letE (.matchPair (.call 5 (.pair (.var 1) (.var 0))) fZero
              (.call 11 (.pair (valConst (encNat 2)) (.var 1))))
              (.call 3 (.pair
                (.pair (valConst (encNat (symId D D.dDecide)))
                  (.pair (.pair (.var 0) .nil) (valConst (encTerm D (.sym D.cTrue)))))
                (.var 3))))))))

/-- Complete 43-function verified `FExpr` program implementing Algorithm 5.2 for `D`. -/
def algDecideProgV2 (D : DeciderATRS) : List FExpr :=
  bodyAlgDecideEntryV2 D :: stdLibFns ++ algExtraFns D ++ [bodyAnyRuleMatchV2, bodyStepConfV2 D, bodyIterConfV2]

/-- `1 <= (algDecideProgV2 D).length`. -/
theorem algDecideProgV2_len_pos (D : DeciderATRS) : 1 <= (algDecideProgV2 D).length :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Predicate certifying that `prog` hosts `HasAlgProg D` (`1..39`) plus verified slots `40..42`. -/
structure HasAlgProgV2 (D : DeciderATRS) (prog : List FExpr) : Prop where
  -- Standard library and slots `20..39`.
  hbase : HasAlgProg D prog
  -- Slot 40: `bodyAnyRuleMatchV2`.
  h40 : prog[40]? = some bodyAnyRuleMatchV2
  -- Slot 41: `bodyStepConfV2 D`.
  h41 : prog[41]? = some (bodyStepConfV2 D)
  -- Slot 42: `bodyIterConfV2`.
  h42 : prog[42]? = some bodyIterConfV2

/-- `algDecideProgV2 D` satisfies `HasAlgProgV2 D`. -/
theorem algDecideProgV2_hasAlgProgV2 (D : DeciderATRS) : HasAlgProgV2 D (algDecideProgV2 D) :=
  { hbase :=
      { hlib := hasStdLib_of_prefix (bodyAlgDecideEntryV2 D)
          (algExtraFns D ++ [bodyAnyRuleMatchV2, bodyStepConfV2 D, bodyIterConfV2]),
        h20 := rfl, h21 := rfl, h22 := rfl, h23 := rfl, h24 := rfl,
        h25 := rfl, h26 := rfl, h27 := rfl, h28 := rfl, h29 := rfl,
        h30 := rfl, h31 := rfl, h32 := rfl, h33 := rfl, h34 := rfl,
        h35 := rfl, h36 := rfl, h37 := rfl, h38 := rfl, h39 := rfl },
    h40 := rfl, h41 := rfl, h42 := rfl }


/-! ## Section 2: Streaming Pattern-Binding Search (`prog[35..36]`) -/


/-- Base case `pats = []` of `bodyAnyMatchPat` (`prog[35]`). -/
theorem anyMatchPat_nil_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog)
    (plan : NFPlan D.sig) (kBs : Nat) :
    Exists fun C => Exists fun e => forall (B : List (Term D.sig)) (U M : Nat)
      (tarSort : D.sig.SortId) (allArgs remArgs : List Nat) (t : Term D.sig)
      (accBs : List (Prod (Var D.sig) (Term D.sig)))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
      (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
      (forall g, (encNat (symId D g)).size <= M) ->
      (encList encNat allArgs).size <= M -> (encList encNat remArgs).size <= M ->
      (encTerm D t).size <= M -> (encBindings D accBs).size <= kBs * M ->
      (encList (encStmtKey D) conf).size <= M -> PlanWellBounded B U plan ->
      FRuns prog
        [.pair (.pair (encList (encPatSpec D) []) (encList encNat remArgs))
          (.pair (encBindings D accBs)
            (.pair (.pair (encNFPlan D plan)
              (.pair (encList encNat allArgs) (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))]
        bodyAnyMatchPat
        (encBool (anyMatchPatPure B
          (fun bs => semMemBool B tarSort (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
          [] remArgs accBs))
        (C * retScale prog * M ^ e) := by
  match evalPlan_runs D hprog kBs plan with
  | Exists.intro C33 (Exists.intro e33 h33) =>
    let eTot := Nat.max 4 e33
    have h4t : 4 <= eTot := Nat.le_max_left 4 e33
    have h33t : e33 <= eTot := Nat.le_max_right 4 e33
    have h1t : 1 <= eTot := Nat.le_trans (by decide : 1 <= 4) h4t
    apply exists2_intro_flip eTot; intro B U M tarSort allArgs remArgs t accBs conf
      hU hUM hBC hBK hBuckSz hSymId hAll hRem ht hbs hconf hpb
    let P := retScale prog; let X := P * M
    have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have htwoX : (encNat 2).size <= 5 * X := by rw [encNat_size]; exact const_le_mul_of_pos hX
    have hremX := le_one_X prog hRem; have hpa := pair_size_le_X hnil hremX hX
    have hbsX := lift_X prog hbs; have hplanX := val_size_le_self_X prog (encNFPlan D plan) hM
    have hallX := le_one_X prog hAll; have htbkX := le_one_X prog (hBuckSz tarSort); have htX := le_one_X prog ht
    have heI2 := pair_size_le_X htbkX htX hX; have heI1 := pair_size_le_X hallX heI2 hX
    have heI := pair_size_le_X hplanX heI1 hX
    have henvP := pair_size_le_X (le_one_X prog hconf)
      (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX
    have htail1 := pair_size_le_X heI henvP hX; have hrest0 := pair_size_le_X hbsX htail1 hX
    have hp0 := pair_size_le_X hpa hrest0 hX
    have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hpa (envSize_cons_le hrest0 he0)
    have he2 := envSize_cons_le hnil (envSize_cons_le hremX he1)
    have he3 := envSize_cons_le hbsX (envSize_cons_le htail1 he2)
    have he4 := envSize_cons_le heI (envSize_cons_le henvP he3)
    have he5 := envSize_cons_le hplanX (envSize_cons_le heI1 he4)
    have he6 := envSize_cons_le hallX (envSize_cons_le heI2 he5)
    have he7 := envSize_cons_le htbkX (envSize_cons_le htX he6)
    let val := evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs accBs plan
    have hvalM : val <= 1 * M := by
      rw [Nat.one_mul]; exact evalNFPlan_le_M B _ hUM (mem_le_of_encList_encNat_size_le hAll) accBs plan hpb
    have hvalX : (encNat val).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hvalM)
    have he8 := envSize_cons_le hvalX he7
    have hc33 := FRuns.callX hprog.h33
      (FRuns.pairX (FRuns.pairX (FRuns.varX 7 rfl he7)
        (FRuns.pairX (FRuns.varX 8 rfl he7) (FRuns.varX 2 rfl he7) hX) hX) (FRuns.varX 4 rfl he7) hX)
      (h33 B U M allArgs accBs conf hU hUM hBC hBK hBuckSz hSymId hAll hbs hconf hpb)
      (pair_size_le_X hplanX (pair_size_le_X (pair_size_le_X hallX hbsX hX) henvP hX) hX) hR
    have hc5 := FRuns.callX hprog.hlib.h5
      (FRuns.pairX (FRuns.varX 1 rfl he8) (FRuns.varX 2 rfl he8) hX)
      (listIdxOf_runs_M hprog.hlib (c1 := 1) (c2 := 1)
        (by rw [Nat.one_mul]; exact ht) (by rw [Nat.one_mul]; exact hBuckSz tarSort))
      (pair_size_le_X htX htbkX hX) hR
    rw [valIdxOf_encList (encTerm_inj D)] at hc5
    have hopt := FRuns.matchOptX (d := 3) (vN := encBool false)
      (vS := fun k => encBool (decide (getDigit 2 val k = 1) && true)) hc5
      (fun _ => FRuns.fFalseX hX)
      (fun k hsome => by
        have hkM : k <= 1 * M := by
          rw [Nat.one_mul]
          exact Nat.le_trans (Nat.le_of_lt (idxOf?_some_inv hsome).1)
            (Nat.le_trans (Nat.le_of_succ_le (encList_len_succ_le_size (encTerm D) _)) (hBuckSz tarSort))
        have hkX : (encNat k).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hkM)
        have he9 := envSize_cons_le hnil (envSize_cons_le hkX he8)
        have he10 := envSize_cons_le hnil (envSize_cons_le hnil he9)
        have hc16 := FRuns.callX hprog.hlib.h16
          (FRuns.pairX (FRuns.pairX (FRuns.varX 1 rfl he9) (FRuns.varX 2 rfl he9) hX) (FRuns.valConstX htwoX) hX)
          (getDigit_runs_M hprog.hlib (cb := 2) (cc := 1) (cj := 1) hM hvalM (const_le_mul_of_pos hM) hkM)
          (pair_size_le_X htwoX (pair_size_le_X hvalX hkX hX) hX) hR
        exact And.intro hkX (FRuns.matchBitX (getDigit_lt 2 val k (by decide)) hc16 he10
          (fun _ => FRuns.fTrueX hX) hX)) hX
    have hresEq : optVal (encBool false) (fun k => encBool (decide (getDigit 2 val k = 1) && true))
        (idxOf? t (baseBucket B tarSort)) =
        encBool (anyMatchPatPure B (fun bs => semMemBool B tarSort
          (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t) [] remArgs accBs) := by
      unfold anyMatchPatPure semMemBool; dsimp only [val]
      cases idxOf? t (baseBucket B tarSort) with
      | none => rfl
      | some k => simp only [optVal, Bool.and_true]
    rw [hresEq] at hopt
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
      (FRuns.matchPairX (FRuns.varX 3 rfl he2) (FRuns.matchPairX (FRuns.varX 1 rfl he3)
        (FRuns.matchNilX (FRuns.varX 4 rfl he4) (FRuns.matchPairX (FRuns.varX 0 rfl he4)
          (FRuns.matchPairX (FRuns.varX 1 rfl he5) (FRuns.matchPairX (FRuns.varX 1 rfl he6)
            (FRuns.letEX hc33 hopt hvalX) heI2) heI1) heI) hX) htail1) hrest0) hpa) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
    exact poly_add3_lin hM h1t (poly_bump hM h33t (Nat.le_refl _))
      (poly_bump hM (Nat.le_trans (by decide : 3 <= 4) h4t) (Nat.le_refl _)) (poly_bump hM h4t (Nat.le_refl _))

/-- Empty-argument case `remArgs = []` for non-empty patterns in `bodyAnyMatchPat` (`prog[35]`). -/
theorem anyMatchPat_remNil_runs (D : DeciderATRS) {prog : List FExpr}
    (plan : NFPlan D.sig) (ps : PatSpec D.sig) (restP : List (PatSpec D.sig)) (kBs : Nat) :
    Exists fun C => forall (B : List (Term D.sig)) (U M : Nat)
      (tarSort : D.sig.SortId) (allArgs : List Nat) (t : Term D.sig)
      (accBs : List (Prod (Var D.sig) (Term D.sig)))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
      (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
      (encList encNat allArgs).size <= M -> (encTerm D t).size <= M ->
      (encBindings D accBs).size <= kBs * M -> (encList (encStmtKey D) conf).size <= M ->
      FRuns prog
        [.pair (.pair (encList (encPatSpec D) (ps :: restP)) (encList encNat []))
          (.pair (encBindings D accBs)
            (.pair (.pair (encNFPlan D plan)
              (.pair (encList encNat allArgs) (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))]
        bodyAnyMatchPat (encBool false) (C * retScale prog * M ^ 1) := by
  apply exists_intro_flip; intro B U M tarSort allArgs t accBs conf hU hUM hBC hBK hBuckSz hAll ht hbs hconf
  let P := retScale prog; let X := P * M
  have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
  have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
  have hpsV := val_size_le_self_X prog (encPatSpec D ps) hM
  have hrestPV := val_size_le_self_X prog (encList (encPatSpec D) restP) hM
  have hpatsV := pair_size_le_X hpsV hrestPV hX; have hpa := pair_size_le_X hpatsV hnil hX
  have hbsX := lift_X prog hbs
  have heI := pair_size_le_X (val_size_le_self_X prog (encNFPlan D plan) hM)
    (pair_size_le_X (le_one_X prog hAll)
      (pair_size_le_X (le_one_X prog (hBuckSz tarSort)) (le_one_X prog ht) hX) hX) hX
  have henvP := pair_size_le_X (le_one_X prog hconf)
    (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX
  have htail1 := pair_size_le_X heI henvP hX; have hrest0 := pair_size_le_X hbsX htail1 hX
  have hp0 := pair_size_le_X hpa hrest0 hX
  have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hpa (envSize_cons_le hrest0 he0)
  have he2 := envSize_cons_le hpatsV (envSize_cons_le hnil he1)
  have he3 := envSize_cons_le hbsX (envSize_cons_le htail1 he2)
  have he4 := envSize_cons_le heI (envSize_cons_le henvP he3)
  have he5 := envSize_cons_le hpsV (envSize_cons_le hrestPV he4)
  refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
    (FRuns.matchPairX (FRuns.varX 3 rfl he2) (FRuns.matchPairX (FRuns.varX 1 rfl he3)
      (FRuns.matchPairX (FRuns.varX 4 rfl he4)
        (FRuns.matchNilX (FRuns.varX 7 rfl he5) (FRuns.fFalseX hX) hX)
        hpatsV) htail1) hrest0) hpa) hp0).mono ?_
  simp only [Nat.zero_add]; exact poly_lin hM (Nat.le_refl 1)

/-- Variable-pattern step of `bodyAnyMatchPat` (`prog[35]`). -/
theorem anyMatchPat_varPat_cons_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog)
    (plan : NFPlan D.sig) (restP : List (PatSpec D.sig)) (kBs Cr er : Nat)
    (fr : forall (B : List (Term D.sig)) (U M : Nat) (tarSort : D.sig.SortId) (allArgs remArgs : List Nat)
      (t : Term D.sig) (accBs : List (Prod (Var D.sig) (Term D.sig)))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
      (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
      (forall g, (encNat (symId D g)).size <= M) ->
      (encList encNat allArgs).size <= M -> (encList encNat remArgs).size <= M ->
      (encTerm D t).size <= M -> (encBindings D accBs).size <= kBs * M ->
      (encList (encStmtKey D) conf).size <= M -> PlanWellBounded B U plan ->
      FRuns prog
        [.pair (.pair (encList (encPatSpec D) restP) (encList encNat remArgs))
          (.pair (encBindings D accBs)
            (.pair (.pair (encNFPlan D plan)
              (.pair (encList encNat allArgs) (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))]
        bodyAnyMatchPat
        (encBool (anyMatchPatPure B
          (fun bs => semMemBool B tarSort (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
          restP remArgs accBs))
        (Cr * retScale prog * M ^ er)) :
    Exists fun Cc => forall (B : List (Term D.sig)) (U M a : Nat)
      (tarSort : D.sig.SortId) (allArgs restA : List Nat) (t : Term D.sig)
      (accBs : List (Prod (Var D.sig) (Term D.sig)))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
      (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
      (forall g, (encNat (symId D g)).size <= M) ->
      (encList encNat allArgs).size <= M -> (encList encNat (a :: restA)).size <= M ->
      (encTerm D t).size <= M -> (encBindings D accBs).size <= kBs * M ->
      (encList (encStmtKey D) conf).size <= M -> PlanWellBounded B U plan ->
      FRuns prog
        [.pair (.pair (encList (encPatSpec D) (.varPat :: restP)) (encList encNat (a :: restA)))
          (.pair (encBindings D accBs)
            (.pair (.pair (encNFPlan D plan)
              (.pair (encList encNat allArgs) (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))]
        bodyAnyMatchPat
        (encBool (anyMatchPatPure B
          (fun bs => semMemBool B tarSort (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
          (.varPat :: restP) (a :: restA) accBs))
        (Cc * retScale prog * M ^ (Nat.max er 1)) := by
  let eTot := Nat.max er 1
  have hert : er <= eTot := Nat.le_max_left er 1
  have h1t : 1 <= eTot := Nat.le_max_right er 1
  apply exists_intro_flip; intro B U M a tarSort allArgs restA t accBs conf
    hU hUM hBC hBK hBuckSz hSymId hAll hRem ht hbs hconf hpb
  let P := retScale prog; let X := P * M
  have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
  have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
  have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
  have hrestPV := val_size_le_self_X prog (encList (encPatSpec D) restP) hM
  have hpatsV := pair_size_le_X hnil hrestPV hX
  have hremX := le_one_X prog hRem; have haX := val_pair_left_X hremX
  have hrestAM : (encList encNat restA).size <= M := Nat.le_trans (val_pair_right_le _ _) hRem
  have hrestAX := le_one_X prog hrestAM; have hpa := pair_size_le_X hpatsV hremX hX
  have hbsX := lift_X prog hbs
  have heI := pair_size_le_X (val_size_le_self_X prog (encNFPlan D plan) hM)
    (pair_size_le_X (le_one_X prog hAll)
      (pair_size_le_X (le_one_X prog (hBuckSz tarSort)) (le_one_X prog ht) hX) hX) hX
  have henvP := pair_size_le_X (le_one_X prog hconf)
    (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX
  have htail1 := pair_size_le_X heI henvP hX; have hrest0 := pair_size_le_X hbsX htail1 hX
  have hp0 := pair_size_le_X hpa hrest0 hX
  have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hpa (envSize_cons_le hrest0 he0)
  have he2 := envSize_cons_le hpatsV (envSize_cons_le hremX he1)
  have he3 := envSize_cons_le hbsX (envSize_cons_le htail1 he2)
  have he4 := envSize_cons_le heI (envSize_cons_le henvP he3)
  have he5 := envSize_cons_le hnil (envSize_cons_le hrestPV he4)
  have he6 := envSize_cons_le haX (envSize_cons_le hrestAX he5)
  have hc35 := FRuns.callX hprog.h35
    (FRuns.pairX (FRuns.varX 11 rfl he6) (FRuns.pairX (FRuns.varX 1 rfl he6) (FRuns.varX 3 rfl he6) hX) hX)
    (fr B U M tarSort allArgs restA t accBs conf
      hU hUM hBC hBK hBuckSz hSymId hAll hrestAM ht hbs hconf hpb)
    (pair_size_le_X (pair_size_le_X hrestPV hrestAX hX) hrest0 hX) hR
  unfold anyMatchPatPure; dsimp only
  refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
    (FRuns.matchPairX (FRuns.varX 3 rfl he2) (FRuns.matchPairX (FRuns.varX 1 rfl he3)
      (FRuns.matchPairX (FRuns.varX 4 rfl he4) (FRuns.matchPairX (FRuns.varX 7 rfl he5)
        (FRuns.matchNilX (FRuns.varX 2 rfl he6) hc35 hX) hremX) hpatsV) htail1) hrest0) hpa) hp0).mono ?_
  simp only [Nat.zero_add, Nat.add_zero]
  exact poly_add1_lin hM h1t (poly_bump hM hert (Nat.le_refl _))

/-- Invalid-pattern case of `bodyAnyMatchPat` (`prog[35]`). -/
theorem anyMatchPat_badPat_cons_runs (D : DeciderATRS) {prog : List FExpr}
    (plan : NFPlan D.sig) (restP : List (PatSpec D.sig)) (kBs : Nat) :
    Exists fun Cc => forall (B : List (Term D.sig)) (U M a : Nat)
      (tarSort : D.sig.SortId) (allArgs restA : List Nat) (t : Term D.sig)
      (accBs : List (Prod (Var D.sig) (Term D.sig)))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
      (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
      (encList encNat allArgs).size <= M -> (encList encNat (a :: restA)).size <= M ->
      (encTerm D t).size <= M -> (encBindings D accBs).size <= kBs * M ->
      (encList (encStmtKey D) conf).size <= M ->
      FRuns prog
        [.pair (.pair (encList (encPatSpec D) (.badPat :: restP)) (encList encNat (a :: restA)))
          (.pair (encBindings D accBs)
            (.pair (.pair (encNFPlan D plan)
              (.pair (encList encNat allArgs) (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))]
        bodyAnyMatchPat (encBool false) (Cc * retScale prog * M ^ 1) := by
  apply exists_intro_flip; intro B U M a tarSort allArgs restA t accBs conf
    hU hUM hBC hBK hBuckSz hAll hRem ht hbs hconf
  let P := retScale prog; let X := P * M
  have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
  have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
  have hbadV : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
  have hrestPV := val_size_le_self_X prog (encList (encPatSpec D) restP) hM
  have hpatsV := pair_size_le_X hbadV hrestPV hX
  have hremX := le_one_X prog hRem; have haX := val_pair_left_X hremX; have hrestAX := val_pair_right_X hremX
  have hpa := pair_size_le_X hpatsV hremX hX; have hbsX := lift_X prog hbs
  have heI := pair_size_le_X (val_size_le_self_X prog (encNFPlan D plan) hM)
    (pair_size_le_X (le_one_X prog hAll)
      (pair_size_le_X (le_one_X prog (hBuckSz tarSort)) (le_one_X prog ht) hX) hX) hX
  have henvP := pair_size_le_X (le_one_X prog hconf)
    (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX
  have htail1 := pair_size_le_X heI henvP hX; have hrest0 := pair_size_le_X hbsX htail1 hX
  have hp0 := pair_size_le_X hpa hrest0 hX
  have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hpa (envSize_cons_le hrest0 he0)
  have he2 := envSize_cons_le hpatsV (envSize_cons_le hremX he1)
  have he3 := envSize_cons_le hbsX (envSize_cons_le htail1 he2)
  have he4 := envSize_cons_le heI (envSize_cons_le henvP he3)
  have he5 := envSize_cons_le hbadV (envSize_cons_le hrestPV he4)
  have he6 := envSize_cons_le haX (envSize_cons_le hrestAX he5)
  have he7 := envSize_cons_le hnil (envSize_cons_le hnil he6)
  refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
    (FRuns.matchPairX (FRuns.varX 3 rfl he2) (FRuns.matchPairX (FRuns.varX 1 rfl he3)
      (FRuns.matchPairX (FRuns.varX 4 rfl he4) (FRuns.matchPairX (FRuns.varX 7 rfl he5)
        (FRuns.matchPairX (FRuns.varX 2 rfl he6) (FRuns.matchNilX (FRuns.varX 0 rfl he7)
          (FRuns.fFalseX hX) hX) hbadV) hremX) hpatsV) htail1) hrest0) hpa) hp0).mono ?_
  simp only [Nat.zero_add]; exact poly_lin hM (Nat.le_refl 1)

/-- Empty-bucket base case of `bodyAnyMatchBucket` (`prog[36]`). -/
theorem anyMatchBucket_nil_runs (D : DeciderATRS) {prog : List FExpr}
    (plan : NFPlan D.sig) (p : Term D.sig) (restP : List (PatSpec D.sig)) (kBs eStep : Nat) (h1s : 1 <= eStep) :
    Exists fun C0 => forall (B : List (Term D.sig)) (U M idx a : Nat)
      (tarSort : D.sig.SortId) (allArgs restA : List Nat) (t : Term D.sig)
      (accBs : List (Prod (Var D.sig) (Term D.sig)))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
      (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
      (encList encNat allArgs).size <= M -> (encList encNat restA).size <= M ->
      (encTerm D t).size <= M -> (encBindings D accBs).size <= kBs * M ->
      (encList (encStmtKey D) conf).size <= M -> idx <= M -> a <= M ->
      FRuns prog
        [.pair (.pair (encNat idx) (encList (encTerm D) []))
          (.pair (.pair (encTerm D p) (encNat a))
            (.pair (.pair (encList (encPatSpec D) restP) (encList encNat restA))
              (.pair (encBindings D accBs)
                (.pair (.pair (encNFPlan D plan)
                  (.pair (encList encNat allArgs)
                    (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
                  (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))))]
        bodyAnyMatchBucket (encBool false) (C0 * retScale prog * M ^ eStep) := by
  apply exists_intro_flip; intro B U M idx a tarSort allArgs restA t accBs conf
    hU hUM hBC hBK hBuckSz hAll hRestA ht hbs hconf hidx ha
  let P := retScale prog; let X := P * M
  have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
  have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
  have hidxX : (encNat idx).size <= 3 * X :=
    lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hidx))
  have haX : (encNat a).size <= 3 * X := lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact ha))
  have hib := pair_size_le_X hidxX hnil hX
  have hpa := pair_size_le_X (val_size_le_self_X prog (encTerm D p) hM) haX hX
  have hrestPA := pair_size_le_X (val_size_le_self_X prog (encList (encPatSpec D) restP) hM)
    (le_one_X prog hRestA) hX
  have heI := pair_size_le_X (val_size_le_self_X prog (encNFPlan D plan) hM)
    (pair_size_le_X (le_one_X prog hAll)
      (pair_size_le_X (le_one_X prog (hBuckSz tarSort)) (le_one_X prog ht) hX) hX) hX
  have henvP := pair_size_le_X (le_one_X prog hconf)
    (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX
  have hrest0 := pair_size_le_X (lift_X prog hbs) (pair_size_le_X heI henvP hX) hX
  have htailB := pair_size_le_X hpa (pair_size_le_X hrestPA hrest0 hX) hX
  have hp0 := pair_size_le_X hib htailB hX
  have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hib (envSize_cons_le htailB he0)
  have he2 := envSize_cons_le hidxX (envSize_cons_le hnil he1)
  refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
    (FRuns.matchNilX (FRuns.varX 1 rfl he2) (FRuns.fFalseX hX) hX) hib) hp0).mono ?_
  simp only [Nat.zero_add]; exact poly_lin hM h1s

/-- Non-empty bucket step of `bodyAnyMatchBucket` (`prog[36]`). -/
theorem anyMatchBucket_step_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog)
    (plan : NFPlan D.sig) (p : Term D.sig) (restP : List (PatSpec D.sig)) (kBs C27 Cr er : Nat)
    (h27 : forall (d : Term D.sig) (M : Nat), 1 <= M -> (encTerm D d).size <= M ->
      FRuns prog [.pair (encTerm D p) (encTerm D d)] bodyMatchPattern
        (encOpt (encBindings D) (matchPattern p d)) (C27 * retScale prog * M ^ 2))
    (fr : forall (B : List (Term D.sig)) (U M : Nat) (tarSort : D.sig.SortId) (allArgs remArgs : List Nat)
      (t : Term D.sig) (accBs : List (Prod (Var D.sig) (Term D.sig)))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
      (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
      (forall g, (encNat (symId D g)).size <= M) ->
      (encList encNat allArgs).size <= M -> (encList encNat remArgs).size <= M ->
      (encTerm D t).size <= M -> (encBindings D accBs).size <= (kBs + (encTerm D p).size) * M ->
      (encList (encStmtKey D) conf).size <= M -> PlanWellBounded B U plan ->
      FRuns prog
        [.pair (.pair (encList (encPatSpec D) restP) (encList encNat remArgs))
          (.pair (encBindings D accBs)
            (.pair (.pair (encNFPlan D plan)
              (.pair (encList encNat allArgs) (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))]
        bodyAnyMatchPat
        (encBool (anyMatchPatPure B
          (fun bs => semMemBool B tarSort (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
          restP remArgs accBs))
        (Cr * retScale prog * M ^ er)) :
    Exists fun C1 => forall (B : List (Term D.sig)) (U M idx a R : Nat)
      (d : Term D.sig) (ds : List (Term D.sig)) (tarSort : D.sig.SortId)
      (allArgs restA : List Nat) (t : Term D.sig)
      (accBs : List (Prod (Var D.sig) (Term D.sig)))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
      (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
      (forall g, (encNat (symId D g)).size <= M) ->
      (encList encNat allArgs).size <= M -> (encList encNat restA).size <= M ->
      (encTerm D t).size <= M -> (encBindings D accBs).size <= kBs * M ->
      (encList (encStmtKey D) conf).size <= M -> PlanWellBounded B U plan ->
      (encList (encTerm D) (d :: ds)).size <= M -> idx + (d :: ds).length <= M -> a <= M ->
      FRuns prog
        [.pair (.pair (encNat (idx + 1)) (encList (encTerm D) ds))
          (.pair (.pair (encTerm D p) (encNat a))
            (.pair (.pair (encList (encPatSpec D) restP) (encList encNat restA))
              (.pair (encBindings D accBs)
                (.pair (.pair (encNFPlan D plan)
                  (.pair (encList encNat allArgs)
                    (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
                  (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))))]
        bodyAnyMatchBucket
        (encBool (anyMatchBucketPure B
          (fun bs => semMemBool B tarSort (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
          p a restP restA accBs (idx + 1) ds)) R ->
      FRuns prog
        [.pair (.pair (encNat idx) (encList (encTerm D) (d :: ds)))
          (.pair (.pair (encTerm D p) (encNat a))
            (.pair (.pair (encList (encPatSpec D) restP) (encList encNat restA))
              (.pair (encBindings D accBs)
                (.pair (.pair (encNFPlan D plan)
                  (.pair (encList encNat allArgs)
                    (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
                  (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))))]
        bodyAnyMatchBucket
        (encBool (anyMatchBucketPure B
          (fun bs => semMemBool B tarSort (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
          p a restP restA accBs idx (d :: ds))) (R + C1 * retScale prog * M ^ (Nat.max er 4)) := by
  let eStep := Nat.max er 4
  have h4s : 4 <= eStep := Nat.le_max_right er 4
  have h2s : 2 <= eStep := Nat.le_trans (by decide : 2 <= 4) h4s
  have h1s : 1 <= eStep := Nat.le_trans (by decide : 1 <= 4) h4s
  have hrs : er <= eStep := Nat.le_max_left er 4
  apply exists_intro_flip; intro B U M idx a R d ds tarSort allArgs restA t accBs conf
    hU hUM hBC hBK hBuckSz hSymId hAll hRestA ht hbs hconf hpb hbk hidxLen ha hrec
  let P := retScale prog; let X := P * M
  have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
  have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
  have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
  have htwoX : (encNat 2).size <= 5 * X := by rw [encNat_size]; exact const_le_mul_of_pos hX
  have hidxM : idx <= 1 * M := by rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_add_right idx _) hidxLen
  have hidx1M : idx + 1 <= 1 * M := by
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le ds.length)) idx) hidxLen
  have hidxX : (encNat idx).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hidxM)
  have hidx1X : (encNat (idx + 1)).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hidx1M)
  have hbkX := le_one_X prog hbk
  have hdM : (encTerm D d).size <= M := Nat.le_trans (val_pair_left_le _ _) hbk
  have hdX := le_one_X prog hdM; have hdsX := val_pair_right_X hbkX
  have hib := pair_size_le_X hidxX hbkX hX
  have hpV := val_size_le_self_X prog (encTerm D p) hM
  have haM : a <= 1 * M := by rw [Nat.one_mul]; exact ha
  have haX : (encNat a).size <= 3 * X := lift_X prog (encNat_size_le_kM hM haM)
  have hpa := pair_size_le_X hpV haX hX
  have hrestPA := pair_size_le_X (val_size_le_self_X prog (encList (encPatSpec D) restP) hM)
    (le_one_X prog hRestA) hX
  have hbsX := lift_X prog hbs
  have heI := pair_size_le_X (val_size_le_self_X prog (encNFPlan D plan) hM)
    (pair_size_le_X (le_one_X prog hAll)
      (pair_size_le_X (le_one_X prog (hBuckSz tarSort)) (le_one_X prog ht) hX) hX) hX
  have henvP := pair_size_le_X (le_one_X prog hconf)
    (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX
  have htail1 := pair_size_le_X heI henvP hX; have hrest0 := pair_size_le_X hbsX htail1 hX
  have hrestAll := pair_size_le_X hrestPA hrest0 hX; have htailB := pair_size_le_X hpa hrestAll hX
  have hp0 := pair_size_le_X hib htailB hX
  have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hib (envSize_cons_le htailB he0)
  have he2 := envSize_cons_le hidxX (envSize_cons_le hbkX he1)
  have he3 := envSize_cons_le hdX (envSize_cons_le hdsX he2)
  have he4 := envSize_cons_le hpa (envSize_cons_le hrestAll he3)
  have he5 := envSize_cons_le hpV (envSize_cons_le haX he4)
  have he6 := envSize_cons_le hrestPA (envSize_cons_le hrest0 he5)
  have he7 := envSize_cons_le hbsX (envSize_cons_le htail1 he6)
  have he8 := envSize_cons_le hnil (envSize_cons_le hnil he7)
  have hc16 := FRuns.callX hprog.hlib.h16
    (FRuns.pairX (FRuns.pairX (FRuns.varX 10 rfl he7) (FRuns.varX 5 rfl he7) hX) (FRuns.valConstX htwoX) hX)
    (getDigit_runs_M hprog.hlib (cb := 2) (cc := 1) (cj := 1) hM haM (const_le_mul_of_pos hM) hidxM)
    (pair_size_le_X htwoX (pair_size_le_X haX hidxX hX) hX) hR
  let mBool := match matchPattern p d with
    | some bs0 => anyMatchPatPure B
        (fun bs => semMemBool B tarSort
          (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
        restP restA (accBs ++ bs0)
    | none => false
  have hbit := FRuns.matchBitX (bT := mBool) (getDigit_lt 2 a idx (by decide)) hc16 he8 (fun _ => by
    have hc27 := FRuns.callX hprog.h27 (FRuns.pairX (FRuns.varX 10 rfl he8) (FRuns.varX 6 rfl he8) hX)
      (h27 d M hM hdM) (pair_size_le_X hpV hdX hX) hR
    have hopt := FRuns.matchOptX (d := (encTerm D p).size) (vN := encBool false)
      (vS := fun bs0 => encBool (anyMatchPatPure B
        (fun bs => semMemBool B tarSort
          (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
        restP restA (accBs ++ bs0))) hc27
      (fun _ => FRuns.fFalseX hX)
      (fun bs0 hms => by
        have hbs0M := matchPattern_encBindings_size_le D p d bs0 M hM hdM hms
        have hbs0X := lift_X prog hbs0M
        have he9 := envSize_cons_le hnil (envSize_cons_le hbs0X he8)
        have hbsAppM := encBindings_append_size_le D hbs hbs0M
        have hc2 := FRuns.callX hprog.hlib.h2 (FRuns.pairX (FRuns.varX 1 rfl he9) (FRuns.varX 4 rfl he9) hX)
          (listAppend_runs_M hprog.hlib hbs hbs0M) (pair_size_le_X hbsX hbs0X hX) hR
        rw [show valAppend (encBindings D accBs) (encBindings D bs0) = encBindings D (accBs ++ bs0) from
          valAppend_encList _ accBs bs0] at hc2
        exact And.intro hbs0X (FRuns.callX hprog.h35
          (FRuns.pairX (FRuns.pairX (FRuns.varX 5 rfl he9) hc2 hX) (FRuns.varX 6 rfl he9) hX)
          (fr B U M tarSort allArgs restA t (accBs ++ bs0) conf
            hU hUM hBC hBK hBuckSz hSymId hAll hRestA ht hbsAppM hconf hpb)
          (pair_size_le_X hrestPA (pair_size_le_X (lift_X prog hbsAppM) htail1 hX) hX) hR)) hX
    have hmeq : optVal (encBool false) (fun bs0 => encBool (anyMatchPatPure B
          (fun bs => semMemBool B tarSort
            (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
          restP restA (accBs ++ bs0))) (matchPattern p d) = encBool mBool := by
      dsimp only [mBool]; cases matchPattern p d <;> rfl
    rw [hmeq] at hopt; exact hopt) hX
  have hc36 := FRuns.callX hprog.h36
    (FRuns.pairX (FRuns.varX 13 rfl he7)
      (FRuns.pairX (FRuns.varX 9 rfl he7) (FRuns.fSuccX (FRuns.varX 10 rfl he7) hX) hX) hX)
    hrec (pair_size_le_X (pair_size_le_X hidx1X hdsX hX) htailB hX) hR
  have hmEq : (decide (getDigit 2 a idx = 1) && mBool ||
      anyMatchBucketPure B (fun bs => semMemBool B tarSort
        (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
        p a restP restA accBs (idx + 1) ds) =
      anyMatchBucketPure B (fun bs => semMemBool B tarSort
        (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
        p a restP restA accBs idx (d :: ds) := by
    conv => rhs; unfold anyMatchBucketPure
    dsimp only [mBool]; cases matchPattern p d <;> rfl
  rw [<- hmEq]
  refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
    (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchPairX (FRuns.varX 5 rfl he3)
      (FRuns.matchPairX (FRuns.varX 0 rfl he4) (FRuns.matchPairX (FRuns.varX 3 rfl he5)
        (FRuns.matchPairX (FRuns.varX 1 rfl he6) (FRuns.fOrX hbit (fun _ => hc36) hX)
          hrest0) hrestAll) hpa) htailB) hbkX) hib) hp0).mono ?_
  simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
  exact poly_step4_left hM h1s (poly_bump hM h4s (Nat.le_refl _)) (poly_bump hM h2s (Nat.le_refl _))
    (poly_bump hM h2s (Nat.le_refl _)) (poly_bump hM hrs (Nat.le_refl _))

/-- Data-pattern step of `bodyAnyMatchPat` (`prog[35]`) closing the `bodyAnyMatchBucket` loop. -/
theorem anyMatchPat_dataPat_cons_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog)
    (plan : NFPlan D.sig) (iota : D.sig.SortId) (p : Term D.sig) (restP : List (PatSpec D.sig)) (kBs Cr er : Nat)
    (fr : forall (B : List (Term D.sig)) (U M : Nat) (tarSort : D.sig.SortId) (allArgs remArgs : List Nat)
      (t : Term D.sig) (accBs : List (Prod (Var D.sig) (Term D.sig)))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
      (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
      (forall g, (encNat (symId D g)).size <= M) ->
      (encList encNat allArgs).size <= M -> (encList encNat remArgs).size <= M ->
      (encTerm D t).size <= M -> (encBindings D accBs).size <= (kBs + (encTerm D p).size) * M ->
      (encList (encStmtKey D) conf).size <= M -> PlanWellBounded B U plan ->
      FRuns prog
        [.pair (.pair (encList (encPatSpec D) restP) (encList encNat remArgs))
          (.pair (encBindings D accBs)
            (.pair (.pair (encNFPlan D plan)
              (.pair (encList encNat allArgs) (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))]
        bodyAnyMatchPat
        (encBool (anyMatchPatPure B
          (fun bs => semMemBool B tarSort (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
          restP remArgs accBs))
        (Cr * retScale prog * M ^ er)) :
    Exists fun Cc => forall (B : List (Term D.sig)) (U M a : Nat)
      (tarSort : D.sig.SortId) (allArgs restA : List Nat) (t : Term D.sig)
      (accBs : List (Prod (Var D.sig) (Term D.sig)))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
      (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
      (forall g, (encNat (symId D g)).size <= M) ->
      (encList encNat allArgs).size <= M -> (encList encNat (a :: restA)).size <= M ->
      (encTerm D t).size <= M -> (encBindings D accBs).size <= kBs * M ->
      (encList (encStmtKey D) conf).size <= M -> PlanWellBounded B U plan ->
      FRuns prog
        [.pair (.pair (encList (encPatSpec D) (.dataPat iota p :: restP)) (encList encNat (a :: restA)))
          (.pair (encBindings D accBs)
            (.pair (.pair (encNFPlan D plan)
              (.pair (encList encNat allArgs) (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))]
        bodyAnyMatchPat
        (encBool (anyMatchPatPure B
          (fun bs => semMemBool B tarSort (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
          (.dataPat iota p :: restP) (a :: restA) accBs))
        (Cc * retScale prog * M ^ (Nat.max er 4 + 1)) := by
  let eStep := Nat.max er 4
  have h4s : 4 <= eStep := Nat.le_max_right er 4
  have h1s : 1 <= eStep := Nat.le_trans (by decide : 1 <= 4) h4s
  let eTot := eStep + 1
  have h3t : 3 <= eTot := Nat.le_trans (by decide : 3 <= 4) (Nat.le_trans h4s (Nat.le_succ eStep))
  have h1t : 1 <= eTot := Nat.succ_le_succ (Nat.zero_le _)
  match matchPattern_runs D hprog p with
  | Exists.intro C27 h27 =>
    match anyMatchBucket_nil_runs D (prog := prog) plan p restP kBs eStep h1s,
        anyMatchBucket_step_runs D hprog plan p restP kBs C27 Cr er h27 fr with
    | Exists.intro C0 f0, Exists.intro C1 f1 =>
      let Cstep := C0 + C1
      apply exists_intro_flip; intro B U M a tarSort allArgs restA t accBs conf
        hU hUM hBC hBK hBuckSz hSymId hAll hRem ht hbs hconf hpb
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hnilM : Val.nil.size <= 1 * M := by rw [Nat.one_mul]; exact hM
      have htag : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
      have haM : a <= M := mem_le_of_encList_encNat_size_le hRem a (List.mem_cons_self ..)
      have hrestAM : (encList encNat restA).size <= M := Nat.le_trans (val_pair_right_le _ _) hRem
      have hloop : forall (buck : List (Term D.sig)) (idx : Nat),
          (encList (encTerm D) buck).size <= M -> idx + buck.length <= M ->
          FRuns prog
            [.pair (.pair (encNat idx) (encList (encTerm D) buck))
              (.pair (.pair (encTerm D p) (encNat a))
                (.pair (.pair (encList (encPatSpec D) restP) (encList encNat restA))
                  (.pair (encBindings D accBs)
                    (.pair (.pair (encNFPlan D plan)
                      (.pair (encList encNat allArgs)
                        (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
                      (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))))]
            bodyAnyMatchBucket
            (encBool (anyMatchBucketPure B
              (fun bs => semMemBool B tarSort
                (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
              p a restP restA accBs idx buck))
            ((buck.length + 1) * (Cstep * P * M ^ eStep)) := by
        intro buck
        induction buck with
        | nil =>
          intro idx _ hlen; rw [List.length_nil, Nat.zero_add, Nat.one_mul]
          have hidxM : idx <= M := by rw [List.length_nil, Nat.add_zero] at hlen; exact hlen
          unfold anyMatchBucketPure
          exact (f0 B U M idx a tarSort allArgs restA t accBs conf
            hU hUM hBC hBK hBuckSz hAll hrestAM ht hbs hconf hidxM haM).mono (poly_le_left (Nat.le_refl _))
        | cons d ds ih =>
          intro idx hbk hlen
          have hdsSz : (encList (encTerm D) ds).size <= M := Nat.le_trans (val_pair_right_le _ _) hbk
          have hlen' : (idx + 1) + ds.length <= M := by
            rw [List.length_cons] at hlen
            rw [Nat.add_assoc idx 1 ds.length, Nat.add_comm 1 ds.length]; exact hlen
          refine (f1 B U M idx a _ d ds tarSort allArgs restA t accBs conf
            hU hUM hBC hBK hBuckSz hSymId hAll hrestAM ht hbs hconf hpb hbk hlen haM
            (ih (idx + 1) hdsSz hlen')).mono ?_
          rw [List.length_cons]
          exact poly_loop_cons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_left C1 C0)
      have hbkLen : (baseBucket B iota).length + 1 <= 1 * M := by
        rw [Nat.one_mul]; exact Nat.le_trans (encList_len_succ_le_size (encTerm D) _) (hBuckSz iota)
      have h0len : 0 + (baseBucket B iota).length <= M := by
        rw [Nat.zero_add]; exact Nat.le_of_succ_le (by rw [Nat.one_mul] at hbkLen; exact hbkLen)
      have hloopRun := (hloop (baseBucket B iota) 0 (hBuckSz iota) h0len).mono
        (poly_loop_close hbkLen (Nat.le_refl _))
      have hsIdM := val_size_le_self_M (encNat (sortId D iota)) hM; have hsIdX := lift_X prog hsIdM
      have hpV := val_size_le_self_X prog (encTerm D p) hM
      have hpayP := pair_size_le_X hsIdX hpV hX; have hpsV := pair_size_le_X htag hpayP hX
      have hrestPV := val_size_le_self_X prog (encList (encPatSpec D) restP) hM
      have hpatsV := pair_size_le_X hpsV hrestPV hX
      have hremX := le_one_X prog hRem; have haX := val_pair_left_X hremX; have hrestAX := le_one_X prog hrestAM
      have hpa := pair_size_le_X hpatsV hremX hX; have hbsX := lift_X prog hbs
      have heI := pair_size_le_X (val_size_le_self_X prog (encNFPlan D plan) hM)
        (pair_size_le_X (le_one_X prog hAll)
          (pair_size_le_X (le_one_X prog (hBuckSz tarSort)) (le_one_X prog ht) hX) hX) hX
      have hconfX := le_one_X prog hconf; have hbcX := le_one_X prog hBC; have hbkX := le_one_X prog hBK
      have hstat := pair_size_le_X hbcX hbkX hX; have henvP := pair_size_le_X hconfX hstat hX
      have htail1 := pair_size_le_X heI henvP hX; have hrest0 := pair_size_le_X hbsX htail1 hX
      have hp0 := pair_size_le_X hpa hrest0 hX
      have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hpa (envSize_cons_le hrest0 he0)
      have he2 := envSize_cons_le hpatsV (envSize_cons_le hremX he1)
      have he3 := envSize_cons_le hbsX (envSize_cons_le htail1 he2)
      have he4 := envSize_cons_le heI (envSize_cons_le henvP he3)
      have he5 := envSize_cons_le hpsV (envSize_cons_le hrestPV he4)
      have he6 := envSize_cons_le haX (envSize_cons_le hrestAX he5)
      have he7 := envSize_cons_le htag (envSize_cons_le hpayP he6)
      have he8 := envSize_cons_le hnil (envSize_cons_le hnil he7)
      have he9 := envSize_cons_le hsIdX (envSize_cons_le hpV he8)
      have he10 := envSize_cons_le hconfX (envSize_cons_le hstat he9)
      have he11 := envSize_cons_le hbcX (envSize_cons_le hbkX he10)
      have hc7 := FRuns.callX hprog.hlib.h7
        (FRuns.pairX (FRuns.pairX (FRuns.nilX hX) (FRuns.varX 1 rfl he11) hX) (FRuns.varX 4 rfl he11) hX)
        (listLookupDef_runs_M hprog.hlib (c2 := 1) (c3 := 1) hsIdM (by rw [Nat.one_mul]; exact hBK) hnilM)
        (pair_size_le_X hsIdX (pair_size_le_X hbkX hnil hX) hX) hR
      rw [valLookupDef_encBuckets] at hc7
      have harg36 := pair_size_le_X (pair_size_le_X hnil (le_one_X prog (hBuckSz iota)) hX)
        (pair_size_le_X (pair_size_le_X hpV haX hX)
          (pair_size_le_X (pair_size_le_X hrestPV hrestAX hX) hrest0 hX) hX) hX
      have hc36 := FRuns.callX hprog.h36
        (FRuns.pairX
          (FRuns.pairX (FRuns.pairX (FRuns.varX 21 rfl he11)
            (FRuns.pairX (FRuns.varX 11 rfl he11) (FRuns.varX 13 rfl he11) hX) hX)
            (FRuns.pairX (FRuns.varX 10 rfl he11) (FRuns.varX 5 rfl he11) hX) hX)
          (FRuns.pairX hc7 (FRuns.nilX hX) hX) hX) hloopRun harg36 hR
      rw [anyMatchPatPure_dataPat]
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
        (FRuns.matchPairX (FRuns.varX 3 rfl he2) (FRuns.matchPairX (FRuns.varX 1 rfl he3)
          (FRuns.matchPairX (FRuns.varX 4 rfl he4) (FRuns.matchPairX (FRuns.varX 7 rfl he5)
            (FRuns.matchPairX (FRuns.varX 2 rfl he6) (FRuns.matchPairX (FRuns.varX 0 rfl he7)
              (FRuns.matchPairX (FRuns.varX 3 rfl he8) (FRuns.matchPairX (FRuns.varX 11 rfl he9)
                (FRuns.matchPairX (FRuns.varX 1 rfl he10) hc36 hstat) henvP) hpayP)
              htag) hpsV) hremX) hpatsV) htail1) hrest0) hpa) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
      exact poly_add2_lin hM h1t (poly_bump hM h3t (Nat.le_refl _)) (Nat.le_refl _)

/-- Correctness and polynomial cost bound for `bodyAnyMatchPat` (`prog[35]`) and `bodyAnyMatchBucket` (`prog[36]`). -/
theorem anyMatchPat_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) (plan : NFPlan D.sig) :
    forall (pats : List (PatSpec D.sig)) (kBs : Nat),
      Exists fun C => Exists fun e => forall (B : List (Term D.sig)) (U M : Nat)
        (tarSort : D.sig.SortId) (allArgs remArgs : List Nat) (t : Term D.sig)
        (accBs : List (Prod (Var D.sig) (Term D.sig)))
        (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
        1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
        (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
        (forall g, (encNat (symId D g)).size <= M) ->
        (encList encNat allArgs).size <= M -> (encList encNat remArgs).size <= M ->
        (encTerm D t).size <= M -> (encBindings D accBs).size <= kBs * M ->
        (encList (encStmtKey D) conf).size <= M -> PlanWellBounded B U plan ->
        FRuns prog
          [.pair (.pair (encList (encPatSpec D) pats) (encList encNat remArgs))
            (.pair (encBindings D accBs)
              (.pair (.pair (encNFPlan D plan)
                (.pair (encList encNat allArgs) (.pair (encList (encTerm D) (baseBucket B tarSort)) (encTerm D t))))
                (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))))]
          bodyAnyMatchPat
          (encBool (anyMatchPatPure B
            (fun bs => semMemBool B tarSort (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) allArgs bs plan) t)
            pats remArgs accBs))
          (C * retScale prog * M ^ e)
  | [], kBs => anyMatchPat_nil_runs D hprog plan kBs
  | ps :: restP, kBs => by
    match anyMatchPat_remNil_runs D (prog := prog) plan ps restP kBs with
    | Exists.intro Cnil fnil =>
      cases ps with
      | varPat =>
        match anyMatchPat_runs D hprog plan restP kBs with
        | Exists.intro Cr (Exists.intro er fr) =>
          match anyMatchPat_varPat_cons_runs D hprog plan restP kBs Cr er fr with
          | Exists.intro Cc fc =>
            refine Exists.intro (Cnil + Cc) (Exists.intro (Nat.max er 1)
              (fun B U M tarSort allArgs remArgs t accBs conf
                hU hUM hBC hBK hBuckSz hSymId hAll hRem ht hbs hconf hpb => ?_))
            cases remArgs with
            | nil =>
              unfold anyMatchPatPure
              exact (fnil B U M tarSort allArgs t accBs conf hU hUM hBC hBK hBuckSz hAll ht hbs hconf).mono
                (poly_le_left (poly_bump (Nat.le_trans hU hUM) (Nat.le_max_right er 1) (Nat.le_refl _)))
            | cons a restA =>
              exact (fc B U M a tarSort allArgs restA t accBs conf
                hU hUM hBC hBK hBuckSz hSymId hAll hRem ht hbs hconf hpb).mono (poly_le_right (Nat.le_refl _))
      | badPat =>
        match anyMatchPat_badPat_cons_runs D (prog := prog) plan restP kBs with
        | Exists.intro Cc fc =>
          refine Exists.intro (Cnil + Cc) (Exists.intro 1
            (fun B U M tarSort allArgs remArgs t accBs conf
              hU hUM hBC hBK hBuckSz _ hAll hRem ht hbs hconf _ => ?_))
          cases remArgs with
          | nil =>
            unfold anyMatchPatPure
            exact (fnil B U M tarSort allArgs t accBs conf hU hUM hBC hBK hBuckSz hAll ht hbs hconf).mono
              (poly_le_left (Nat.le_refl _))
          | cons a restA =>
            unfold anyMatchPatPure
            exact (fc B U M a tarSort allArgs restA t accBs conf hU hUM hBC hBK hBuckSz hAll hRem ht hbs hconf).mono
              (poly_le_right (Nat.le_refl _))
      | dataPat iota p =>
        match anyMatchPat_runs D hprog plan restP (kBs + (encTerm D p).size) with
        | Exists.intro Cr (Exists.intro er fr) =>
          match anyMatchPat_dataPat_cons_runs D hprog plan iota p restP kBs Cr er fr with
          | Exists.intro Cc fc =>
            refine Exists.intro (Cnil + Cc) (Exists.intro (Nat.max er 4 + 1)
              (fun B U M tarSort allArgs remArgs t accBs conf
                hU hUM hBC hBK hBuckSz hSymId hAll hRem ht hbs hconf hpb => ?_))
            cases remArgs with
            | nil =>
              unfold anyMatchPatPure
              exact (fnil B U M tarSort allArgs t accBs conf hU hUM hBC hBK hBuckSz hAll ht hbs hconf).mono
                (poly_le_left (poly_bump (Nat.le_trans hU hUM) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _)))
            | cons a restA =>
              exact (fc B U M a tarSort allArgs restA t accBs conf
                hU hUM hBC hBK hBuckSz hSymId hAll hRem ht hbs hconf hpb).mono (poly_le_right (Nat.le_refl _))

/-! ## Section 3: Rule Matching, Confirmation Fixpoint, and Entry Point (`prog[40..42]`, `prog[0]`) -/

/-- Correctness and polynomial cost bound for `bodyAnyRuleMatchV2` (`prog[40]`). -/
theorem anyRuleMatchV2_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProgV2 D prog) :
    forall crs : List (CompiledRule D.sig),
      Exists fun C => Exists fun e => forall (B : List (Term D.sig)) (U M : Nat)
        (f : D.sig.Sym) (args : List Nat) (t : Term D.sig)
        (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
        1 <= U -> U <= M ->
        (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
        (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
        (forall g, (encNat (symId D g)).size <= M) ->
        (encList encNat args).size <= M -> (encTerm D t).size <= M ->
        (encList (encStmtKey D) conf).size <= M ->
        (forall cr, Membership.mem crs cr -> PlanWellBounded B U cr.plan) ->
        FRuns prog
          [.pair (encList (encCompiledRule D) crs)
            (.pair (.pair (encNat (symId D f))
              (.pair (encList encNat args)
                (.pair (encList (encTerm D) (baseBucket B (D.sig.symType f).targetSort)) (encTerm D t))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
          bodyAnyRuleMatchV2
          (encBool (anyRuleMatchPure B (fun g a u => memBool (g, (a, u)) conf) f args t crs))
          (C * retScale prog * M ^ e)
  | [] => by
    apply exists2_intro_flip 1; intro B U M f args t conf hU hUM hBC hBK hBuckSz hSymId hargs ht hconf _
    let P := retScale prog; let X := P * M
    have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hq := pair_size_le_X (le_one_X prog (hSymId f))
      (pair_size_le_X (le_one_X prog hargs)
        (pair_size_le_X (le_one_X prog (hBuckSz (D.sig.symType f).targetSort)) (le_one_X prog ht) hX) hX) hX
    have henvP := pair_size_le_X (le_one_X prog hconf)
      (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX
    have hqe := pair_size_le_X hq henvP hX; have hp0 := pair_size_le_X hnil hqe hX
    have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hnil (envSize_cons_le hqe he0)
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 0 rfl he1) (FRuns.fFalseX hX) hX) hp0).mono ?_
    simp only [Nat.zero_add]; exact poly_lin hM (Nat.le_refl 1)
  | cr :: rest => by
    match anyMatchPat_runs D hprog.hbase cr.plan cr.patSpecs 1, anyRuleMatchV2_runs D hprog rest with
    | Exists.intro C35 (Exists.intro e35 h35), Exists.intro Cr (Exists.intro er hr) =>
      let eTot := Nat.max (Nat.max e35 er) 2
      have h35t : e35 <= eTot := Nat.le_trans (Nat.le_max_left e35 er) (Nat.le_max_left _ 2)
      have hrt : er <= eTot := Nat.le_trans (Nat.le_max_right e35 er) (Nat.le_max_left _ 2)
      have h2t : 2 <= eTot := Nat.le_max_right _ 2
      have h1t : 1 <= eTot := Nat.le_trans (by decide : 1 <= 2) h2t
      apply exists2_intro_flip eTot; intro B U M f args t conf hU hUM hBC hBK hBuckSz hSymId hargs ht hconf hpb
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hnilM : (encBindings D []).size <= 1 * M := by rw [Nat.one_mul]; exact hM
      have hhsM := val_size_le_self_M (encNat (symId D cr.headSym)) hM; have hhsX := lift_X prog hhsM
      have harX := val_size_le_self_X prog (encNat cr.arity) hM
      have hpatsX := val_size_le_self_X prog (encList (encPatSpec D) cr.patSpecs) hM
      have hplanX := val_size_le_self_X prog (encNFPlan D cr.plan) hM
      have hcr2 := pair_size_le_X hpatsX hplanX hX; have hcr1 := pair_size_le_X harX hcr2 hX
      have hcrV := pair_size_le_X hhsX hcr1 hX
      have hrestV := val_size_le_self_X prog (encList (encCompiledRule D) rest) hM
      have hcrsV := pair_size_le_X hcrV hrestV hX
      have hfX := le_one_X prog (hSymId f); have hargsX := le_one_X prog hargs
      have hbt := pair_size_le_X (le_one_X prog (hBuckSz (D.sig.symType f).targetSort)) (le_one_X prog ht) hX
      have hqTail := pair_size_le_X hargsX hbt hX; have hq := pair_size_le_X hfX hqTail hX
      have henvP := pair_size_le_X (le_one_X prog hconf)
        (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX
      have hqe := pair_size_le_X hq henvP hX; have hp0 := pair_size_le_X hcrsV hqe hX
      have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hcrsV (envSize_cons_le hqe he0)
      have he2 := envSize_cons_le hcrV (envSize_cons_le hrestV he1)
      have he3 := envSize_cons_le hq (envSize_cons_le henvP he2)
      have he4 := envSize_cons_le hfX (envSize_cons_le hqTail he3)
      have he5 := envSize_cons_le hargsX (envSize_cons_le hbt he4)
      have he6 := envSize_cons_le hhsX (envSize_cons_le hcr1 he5)
      have he7 := envSize_cons_le harX (envSize_cons_le hcr2 he6)
      have he8 := envSize_cons_le hpatsX (envSize_cons_le hplanX he7)
      have he9 := envSize_cons_le hnil (envSize_cons_le hnil he8)
      have hc1 := FRuns.callX hprog.hbase.hlib.h1 (FRuns.pairX (FRuns.varX 8 rfl he8) (FRuns.varX 4 rfl he8) hX)
        (valEq_runs_M hprog.hbase.hlib (cb := 1) hhsM (by rw [Nat.one_mul]; exact hSymId f))
        (pair_size_le_X hhsX hfX hX) hR
      have hdeq : decide (encNat (symId D cr.headSym) = encNat (symId D f)) = decide (cr.headSym = f) := by
        cases h : decide (cr.headSym = f) with
        | true => rw [of_decide_eq_true h]; exact decide_eq_true rfl
        | false => exact decide_eq_false (fun e => of_decide_eq_false h (symId_inj D (encNat_inj e)))
      rw [hdeq] at hc1
      have hlenM : args.length <= 1 * M := by
        rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_of_succ_le (encList_len_succ_le_size encNat args)) hargs
      have hlenX : (encNat args.length).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hlenM)
      have hc8 := FRuns.callX hprog.hbase.hlib.h8 (FRuns.varX 8 rfl he9)
        (listLen_runs_M hprog.hbase.hlib (c := 1) (by rw [Nat.one_mul]; exact hargs)) hargsX hR
      rw [valLen_encList] at hc8
      have hc12 := FRuns.callX hprog.hbase.hlib.h12 (FRuns.pairX (FRuns.varX 4 rfl he9) hc8 hX)
        (natLt_runs_M hprog.hbase.hlib (ca := 1) (cb := cr.arity) hM hlenM (const_le_mul_of_pos hM))
        (pair_size_le_X hlenX harX hX) hR
      have harg35 := pair_size_le_X (pair_size_le_X hpatsX hargsX hX)
        (pair_size_le_X hnil (pair_size_le_X (pair_size_le_X hplanX (pair_size_le_X hargsX hbt hX) hX) henvP hX) hX) hX
      have hc35 := FRuns.callX hprog.hbase.h35
        (FRuns.pairX
          (FRuns.pairX
            (FRuns.pairX (FRuns.varX 13 rfl he9)
              (FRuns.pairX (FRuns.pairX (FRuns.varX 9 rfl he9) (FRuns.varX 8 rfl he9) hX) (FRuns.varX 3 rfl he9) hX) hX)
            (FRuns.nilX hX) hX)
          (FRuns.pairX (FRuns.varX 8 rfl he9) (FRuns.varX 2 rfl he9) hX) hX)
        (h35 B U M (D.sig.symType f).targetSort args args t [] conf
          hU hUM hBC hBK hBuckSz hSymId hargs hargs ht hnilM hconf (hpb cr (List.mem_cons_self ..)))
        harg35 hR
      have hinner := FRuns.matchBoolX hc12 (fun _ => hc35) (fun _ => FRuns.fFalseX hX) hX
      have hleft := FRuns.matchBoolX hc1 (fun _ => FRuns.fFalseX hX) (fun _ => hinner) hX
      let mVal := anyMatchPatPure B
        (fun bs => semMemBool B (D.sig.symType f).targetSort
          (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) args bs cr.plan) t)
        cr.patSpecs args []
      have hlEq : (if decide (cr.headSym = f) = true then
          (if decide (args.length < cr.arity) = true then encBool false else encBool mVal) else encBool false) =
          encBool (decide (cr.headSym = f) && decide (cr.arity <= args.length) && mVal) := by
        cases h1 : decide (cr.headSym = f) with
        | false => rfl
        | true =>
          simp only [ite_true, Bool.true_and]
          cases h2 : decide (args.length < cr.arity) with
          | true => rw [decide_eq_false (Nat.not_le_of_gt (of_decide_eq_true h2))]; rfl
          | false => rw [decide_eq_true (Nat.le_of_not_lt (of_decide_eq_false h2))]; rfl
      rw [hlEq] at hleft
      have hc40 := FRuns.callX hprog.h40 (FRuns.pairX (FRuns.varX 15 rfl he8) (FRuns.varX 13 rfl he8) hX)
        (hr B U M f args t conf hU hUM hBC hBK hBuckSz hSymId hargs ht hconf
          (fun r hm => hpb r (List.mem_cons_of_mem cr hm))) (pair_size_le_X hrestV hqe hX) hR
      unfold anyRuleMatchPure
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
        (FRuns.matchPairX (FRuns.varX 3 rfl he2) (FRuns.matchPairX (FRuns.varX 0 rfl he3)
          (FRuns.matchPairX (FRuns.varX 1 rfl he4) (FRuns.matchPairX (FRuns.varX 6 rfl he5)
            (FRuns.matchPairX (FRuns.varX 1 rfl he6) (FRuns.matchPairX (FRuns.varX 1 rfl he7)
              (FRuns.fOrX hleft (fun _ => hc40) hX) hcr2) hcr1) hcrV) hqTail) hq) hqe) hcrsV) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
      exact poly_add5_lin hM h1t (poly_bump hM h2t (Nat.le_refl _)) (poly_bump hM h2t (Nat.le_refl _))
        (poly_bump hM h2t (Nat.le_refl _)) (poly_bump hM h35t (Nat.le_refl _)) (poly_bump hM hrt (Nat.le_refl _))

/-- Correctness and polynomial cost bound for `bodyStepConfV2 D` (`prog[41]`). -/
theorem stepConfV2_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProgV2 D prog) :
    Exists fun C => Exists fun e => forall (x : List Bool) (B : List (Term D.sig)) (U M : Nat)
      (remKeys conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      AlgBounds D x B U M ->
      (forall cr, Membership.mem (compiledRules D) cr -> PlanWellBounded B U cr.plan) ->
      (encList (encStmtKey D) remKeys).size <= M ->
      (encList (encStmtKey D) conf).size <= M ->
      FRuns prog [.pair (encList (encStmtKey D) remKeys)
        (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))]
        (bodyStepConfV2 D)
        (encList (encStmtKey D) (stepConfList B (compiledRules D) conf remKeys))
        (C * retScale prog * M ^ e) := by
  match anyRuleMatchV2_runs D hprog (compiledRules D) with
  | Exists.intro C40 (Exists.intro e40 h40) =>
    let eStep := Nat.max e40 3
    have h40s : e40 <= eStep := Nat.le_max_left e40 3
    have h3s : 3 <= eStep := Nat.le_max_right e40 3
    have h1s : 1 <= eStep := Nat.le_trans (by decide : 1 <= 3) h3s
    have h_nil : Exists fun C0 => forall (x : List Bool) (B : List (Term D.sig)) (U M : Nat)
        (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
        AlgBounds D x B U M -> (encList (encStmtKey D) conf).size <= M ->
        FRuns prog [.pair (encList (encStmtKey D) [])
          (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))]
          (bodyStepConfV2 D) (encList (encStmtKey D) []) (C0 * retScale prog * M ^ eStep) := by
      apply exists_intro_flip; intro x B U M conf hb hconf
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have henvP := pair_size_le_X (le_one_X prog hconf)
        (pair_size_le_X (le_one_X prog hb.hBaseCards) (le_one_X prog hb.hBuckets) hX) hX
      have hp0 := pair_size_le_X hnil henvP hX
      have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hnil (envSize_cons_le henvP he0)
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0)
        (FRuns.matchNilX (FRuns.varX 0 rfl he1) (FRuns.nilX hX) hX) hp0).mono ?_
      simp only [Nat.zero_add]; exact poly_lin hM h1s
    have h_cons : Exists fun C1 => forall (x : List Bool) (B : List (Term D.sig)) (U M R : Nat)
        (k : Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))
        (ks conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
        AlgBounds D x B U M ->
        (forall cr, Membership.mem (compiledRules D) cr -> PlanWellBounded B U cr.plan) ->
        (encList (encStmtKey D) (k :: ks)).size <= M -> (encList (encStmtKey D) conf).size <= M ->
        FRuns prog [.pair (encList (encStmtKey D) ks)
          (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))]
          (bodyStepConfV2 D) (encList (encStmtKey D) (stepConfList B (compiledRules D) conf ks)) R ->
        FRuns prog [.pair (encList (encStmtKey D) (k :: ks))
          (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))]
          (bodyStepConfV2 D) (encList (encStmtKey D) (stepConfList B (compiledRules D) conf (k :: ks)))
          (R + C1 * retScale prog * M ^ eStep) := by
      apply exists_intro_flip; intro x B U M R k ks conf hb hpb hrem hconf hrec
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hnilM : Val.nil.size <= 1 * M := by rw [Nat.one_mul]; exact hM
      have hremX := le_one_X prog hrem
      have hkM : (encStmtKey D k).size <= M := Nat.le_trans (val_pair_left_le _ _) hrem
      have hkX := le_one_X prog hkM
      have hksM : (encList (encStmtKey D) ks).size <= M := Nat.le_trans (val_pair_right_le _ _) hrem
      have hksX := le_one_X prog hksM; have hfX := le_one_X prog (hb.hSymId k.1)
      have hatM : (Val.pair (encList encNat k.2.1) (encTerm D k.2.2)).size <= M :=
        Nat.le_trans (val_pair_right_le _ _) hkM
      have hatX := le_one_X prog hatM
      have hargsM : (encList encNat k.2.1).size <= M := Nat.le_trans (val_pair_left_le _ _) hatM
      have hargsX := le_one_X prog hargsM
      have htM : (encTerm D k.2.2).size <= M := Nat.le_trans (val_pair_right_le _ _) hatM
      have htX := le_one_X prog htM
      have hconfX := le_one_X prog hconf; have hbcX := le_one_X prog hb.hBaseCards
      have hbkX := le_one_X prog hb.hBuckets
      have hstat := pair_size_le_X hbcX hbkX hX; have henvP := pair_size_le_X hconfX hstat hX
      have hp0 := pair_size_le_X hremX henvP hX
      have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hremX (envSize_cons_le henvP he0)
      have he2 := envSize_cons_le hkX (envSize_cons_le hksX he1)
      have he3 := envSize_cons_le hconfX (envSize_cons_le hstat he2)
      have he4 := envSize_cons_le hbcX (envSize_cons_le hbkX he3)
      have he5 := envSize_cons_le hfX (envSize_cons_le hatX he4)
      have he6 := envSize_cons_le hargsX (envSize_cons_le htX he5)
      have htailX := le_one_X prog (Nat.le_trans (encList_stepConfList_size_le D B (compiledRules D) conf ks) hksM)
      have he7 := envSize_cons_le htailX he6; have he8 := envSize_cons_le hnil (envSize_cons_le hnil he7)
      have hc41 := FRuns.callX hprog.h41 (FRuns.pairX (FRuns.varX 11 rfl he6) (FRuns.varX 9 rfl he6) hX)
        hrec (pair_size_le_X hksX henvP hX) hR
      have hc3 := FRuns.callX hprog.hbase.hlib.h3 (FRuns.pairX (FRuns.varX 7 rfl he7) (FRuns.varX 9 rfl he7) hX)
        (listMem_runs_M hprog.hbase.hlib (c1 := 1) (c2 := 1)
          (by rw [Nat.one_mul]; exact hkM) (by rw [Nat.one_mul]; exact hconf))
        (pair_size_le_X hkX hconfX hX) hR
      rw [valMem_encList (encStmtKey_inj D)] at hc3
      have hsymTX := le_one_X prog hb.hSymTargets; have hcrX := le_one_X prog hb.hCompRules
      let htarS := (D.sig.symType k.1).targetSort
      have htarIdX := le_one_X prog (hb.hSortId htarS); have htarBkX := le_one_X prog (hb.hBuckSize htarS)
      have hc7a := FRuns.callX hprog.hbase.hlib.h7
        (FRuns.pairX (FRuns.pairX (FRuns.nilX hX) (FRuns.valConstX hsymTX) hX) (FRuns.varX 3 rfl he7) hX)
        (listLookupDef_runs_M hprog.hbase.hlib (c1 := 1) (c2 := 1) (c3 := 1)
          (by rw [Nat.one_mul]; exact hb.hSymId k.1) (by rw [Nat.one_mul]; exact hb.hSymTargets) hnilM)
        (pair_size_le_X hfX (pair_size_le_X hsymTX hnil hX) hX) hR
      rw [show valLookupDef (encNat (symId D k.1)) .nil (encSymTargetSorts D) =
        encNat (sortId D htarS) from valLookupDef_encSymTargetSorts D k.1] at hc7a
      have hc7b := FRuns.callX hprog.hbase.hlib.h7
        (FRuns.pairX (FRuns.pairX (FRuns.nilX hX) (FRuns.varX 6 rfl he7) hX) hc7a hX)
        (listLookupDef_runs_M hprog.hbase.hlib (c1 := 1) (c2 := 1) (c3 := 1)
          (by rw [Nat.one_mul]; exact hb.hSortId htarS) (by rw [Nat.one_mul]; exact hb.hBuckets) hnilM)
        (pair_size_le_X htarIdX (pair_size_le_X hbkX hnil hX) hX) hR
      rw [valLookupDef_encBuckets] at hc7b
      have harg40 := pair_size_le_X hcrX
        (pair_size_le_X (pair_size_le_X hfX (pair_size_le_X hargsX (pair_size_le_X htarBkX htX hX) hX) hX) henvP hX) hX
      have hc40 := FRuns.callX hprog.h40
        (FRuns.pairX
          (FRuns.pairX (FRuns.varX 12 rfl he7)
            (FRuns.pairX (FRuns.pairX (FRuns.pairX (FRuns.varX 2 rfl he7) hc7b hX) (FRuns.varX 1 rfl he7) hX)
              (FRuns.varX 3 rfl he7) hX) hX)
          (FRuns.valConstX hcrX) hX)
        (h40 B U M k.1 k.2.1 k.2.2 conf hb.hU hb.hUM hb.hBaseCards hb.hBuckets hb.hBuckSize hb.hSymId
          hargsM htM hconf hpb) harg40 hR
      have hbr := FRuns.matchBoolX (FRuns.fOrX hc3 (fun _ => hc40) hX)
        (fun _ => FRuns.varX 0 rfl he7)
        (fun _ => FRuns.pairX (FRuns.varX 2 rfl he8) (FRuns.varX 11 rfl he8) hX) hX
      have hresEq : (if (memBool k conf || anyRuleMatchPure B (fun g a u => memBool (g, (a, u)) conf)
            k.1 k.2.1 k.2.2 (compiledRules D)) = true
          then .pair (encStmtKey D k) (encList (encStmtKey D) (stepConfList B (compiledRules D) conf ks))
          else encList (encStmtKey D) (stepConfList B (compiledRules D) conf ks)) =
          encList (encStmtKey D) (stepConfList B (compiledRules D) conf (k :: ks)) := by
        conv => rhs; unfold stepConfList
        dsimp only
        cases (memBool k conf || anyRuleMatchPure B (fun g a u => memBool (g, (a, u)) conf)
          k.1 k.2.1 k.2.2 (compiledRules D)) with
        | true => simp only [ite_true, encList]
        | false => simp only [Bool.false_eq_true, ite_false]
      rw [hresEq] at hbr
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
        (FRuns.matchPairX (FRuns.varX 3 rfl he2) (FRuns.matchPairX (FRuns.varX 1 rfl he3)
          (FRuns.matchPairX (FRuns.varX 4 rfl he4) (FRuns.matchPairX (FRuns.varX 1 rfl he5)
            (FRuns.letEX hc41 hbr htailX) hatX) hkX) hstat) henvP) hremX) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
      exact poly_step4_right hM h1s (poly_bump hM h3s (Nat.le_refl _)) (poly_bump hM h3s (Nat.le_refl _))
        (poly_bump hM h3s (Nat.le_refl _)) (poly_bump hM h40s (Nat.le_refl _))
    match h_nil, h_cons with
    | Exists.intro C0 f0, Exists.intro C1 f1 =>
      let Cstep := C0 + C1
      refine Exists.intro Cstep (Exists.intro (eStep + 1) (fun x B U M remKeys conf hb hpb hrem hconf => ?_))
      have hloop : forall ks : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig))),
          (encList (encStmtKey D) ks).size <= M ->
          FRuns prog [.pair (encList (encStmtKey D) ks)
            (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B)))]
            (bodyStepConfV2 D) (encList (encStmtKey D) (stepConfList B (compiledRules D) conf ks))
            ((ks.length + 1) * (Cstep * retScale prog * M ^ eStep)) := by
        intro ks
        induction ks with
        | nil =>
          intro _; rw [List.length_nil, Nat.zero_add, Nat.one_mul]
          exact (f0 x B U M conf hb hconf).mono (poly_le_left (Nat.le_refl _))
        | cons k rest ih =>
          intro hks
          have hrestSz : (encList (encStmtKey D) rest).size <= M := Nat.le_trans (val_pair_right_le _ _) hks
          refine (f1 x B U M _ k rest conf hb hpb hks hconf (ih hrestSz)).mono ?_
          rw [List.length_cons]
          exact poly_loop_cons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_left C1 C0)
      have hlen : remKeys.length + 1 <= 1 * M := by
        rw [Nat.one_mul]; exact Nat.le_trans (encList_len_succ_le_size (encStmtKey D) remKeys) hrem
      have hcl := poly_loop_close (n := remKeys.length + 1) (K := 1) (e := eStep) (C := Cstep)
        (P := retScale prog) (M := M) hlen (Nat.le_refl _)
      rw [Nat.one_mul] at hcl
      exact (hloop remKeys hrem).mono hcl

/-- Correctness and polynomial cost bound for `bodyIterConfV2` (`prog[42]`). -/
theorem iterConfV2_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProgV2 D prog) :
    Exists fun C => Exists fun e => forall (x : List Bool) (B : List (Term D.sig)) (U M : Nat)
      (fuelList allKeys conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      AlgBounds D x B U M ->
      (forall cr, Membership.mem (compiledRules D) cr -> PlanWellBounded B U cr.plan) ->
      (encList (encStmtKey D) fuelList).size <= M ->
      (encList (encStmtKey D) allKeys).size <= M ->
      (encList (encStmtKey D) conf).size <= M ->
      FRuns prog [.pair (encList (encStmtKey D) fuelList)
        (.pair (encList (encStmtKey D) allKeys)
          (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
        bodyIterConfV2
        (encList (encStmtKey D) (iterConfList B (compiledRules D) allKeys fuelList.length conf))
        (C * retScale prog * M ^ e) := by
  match stepConfV2_runs D hprog with
  | Exists.intro C41 (Exists.intro e41 h41) =>
    let eStep := Nat.max e41 1
    have h41s : e41 <= eStep := Nat.le_max_left e41 1
    have h1s : 1 <= eStep := Nat.le_max_right e41 1
    have h_nil : Exists fun C0 => forall (x : List Bool) (B : List (Term D.sig)) (U M : Nat)
        (allKeys conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
        AlgBounds D x B U M -> (encList (encStmtKey D) allKeys).size <= M ->
        (encList (encStmtKey D) conf).size <= M ->
        FRuns prog [.pair (encList (encStmtKey D) [])
          (.pair (encList (encStmtKey D) allKeys)
            (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
          bodyIterConfV2 (encList (encStmtKey D) conf) (C0 * retScale prog * M ^ eStep) := by
      apply exists_intro_flip; intro x B U M allKeys conf hb hall hconf
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hallX := le_one_X prog hall; have hconfX := le_one_X prog hconf
      have hstat := pair_size_le_X (le_one_X prog hb.hBaseCards) (le_one_X prog hb.hBuckets) hX
      have henvP := pair_size_le_X hconfX hstat hX
      have hp1 := pair_size_le_X hallX henvP hX; have hp0 := pair_size_le_X hnil hp1 hX
      have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hnil (envSize_cons_le hp1 he0)
      have he2 := envSize_cons_le hallX (envSize_cons_le henvP he1)
      have he3 := envSize_cons_le hconfX (envSize_cons_le hstat he2)
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchNilX (FRuns.varX 4 rfl he3)
          (FRuns.varX 0 rfl he3) hX) henvP) hp1) hp0).mono ?_
      simp only [Nat.zero_add]; exact poly_lin hM h1s
    have h_cons : Exists fun C1 => forall (x : List Bool) (B : List (Term D.sig)) (U M R : Nat)
        (k : Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))
        (ks allKeys conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
        AlgBounds D x B U M ->
        (forall cr, Membership.mem (compiledRules D) cr -> PlanWellBounded B U cr.plan) ->
        (encList (encStmtKey D) (k :: ks)).size <= M -> (encList (encStmtKey D) allKeys).size <= M ->
        (encList (encStmtKey D) conf).size <= M ->
        FRuns prog [.pair (encList (encStmtKey D) ks)
          (.pair (encList (encStmtKey D) allKeys)
            (.pair (encList (encStmtKey D) (stepConfList B (compiledRules D) conf allKeys))
              (.pair (encBaseCards D B) (encBuckets D B))))]
          bodyIterConfV2
          (encList (encStmtKey D) (iterConfList B (compiledRules D) allKeys ks.length
            (stepConfList B (compiledRules D) conf allKeys))) R ->
        FRuns prog [.pair (encList (encStmtKey D) (k :: ks))
          (.pair (encList (encStmtKey D) allKeys)
            (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
          bodyIterConfV2
          (encList (encStmtKey D) (iterConfList B (compiledRules D) allKeys (k :: ks).length conf))
          (R + C1 * retScale prog * M ^ eStep) := by
      apply exists_intro_flip; intro x B U M R k ks allKeys conf hb hpb hfuel hall hconf hrec
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have hfuelX := le_one_X prog hfuel; have hkX := val_pair_left_X hfuelX; have hksX := val_pair_right_X hfuelX
      have hallX := le_one_X prog hall; have hconfX := le_one_X prog hconf
      have hstat := pair_size_le_X (le_one_X prog hb.hBaseCards) (le_one_X prog hb.hBuckets) hX
      have henvP := pair_size_le_X hconfX hstat hX
      have hp1 := pair_size_le_X hallX henvP hX; have hp0 := pair_size_le_X hfuelX hp1 hX
      have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hfuelX (envSize_cons_le hp1 he0)
      have he2 := envSize_cons_le hallX (envSize_cons_le henvP he1)
      have he3 := envSize_cons_le hconfX (envSize_cons_le hstat he2)
      have he4 := envSize_cons_le hkX (envSize_cons_le hksX he3)
      have hnextX := le_one_X prog (Nat.le_trans (encList_stepConfList_size_le D B (compiledRules D) conf allKeys) hall)
      have hc41 := FRuns.callX hprog.h41 (FRuns.pairX (FRuns.varX 5 rfl he4) (FRuns.varX 4 rfl he4) hX)
        (h41 x B U M allKeys conf hb hpb hall hconf) (pair_size_le_X hallX henvP hX) hR
      have hc42 := FRuns.callX hprog.h42
        (FRuns.pairX (FRuns.pairX (FRuns.pairX (FRuns.varX 3 rfl he4) hc41 hX) (FRuns.varX 4 rfl he4) hX)
          (FRuns.varX 1 rfl he4) hX)
        hrec (pair_size_le_X hksX (pair_size_le_X hallX (pair_size_le_X hnextX hstat hX) hX) hX) hR
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchPairX (FRuns.varX 4 rfl he3) hc42 hfuelX)
          henvP) hp1) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
      exact poly_step1_left hM h1s (poly_bump hM h41s (Nat.le_refl _))
    match h_nil, h_cons with
    | Exists.intro C0 f0, Exists.intro C1 f1 =>
      let Cstep := C0 + C1
      refine Exists.intro Cstep (Exists.intro (eStep + 1)
        (fun x B U M fuelList allKeys conf hb hpb hfuel hall hconf => ?_))
      have hloop : forall (fl cf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
          (encList (encStmtKey D) fl).size <= M -> (encList (encStmtKey D) cf).size <= M ->
          FRuns prog [.pair (encList (encStmtKey D) fl)
            (.pair (encList (encStmtKey D) allKeys)
              (.pair (encList (encStmtKey D) cf) (.pair (encBaseCards D B) (encBuckets D B))))]
            bodyIterConfV2
            (encList (encStmtKey D) (iterConfList B (compiledRules D) allKeys fl.length cf))
            ((fl.length + 1) * (Cstep * retScale prog * M ^ eStep)) := by
        intro fl
        induction fl with
        | nil =>
          intro cf _ hcf; rw [List.length_nil, Nat.zero_add, Nat.one_mul]
          exact (f0 x B U M allKeys cf hb hall hcf).mono (poly_le_left (Nat.le_refl _))
        | cons k rest ih =>
          intro cf hfl hcf
          have hrestSz : (encList (encStmtKey D) rest).size <= M := Nat.le_trans (val_pair_right_le _ _) hfl
          have hnextSz : (encList (encStmtKey D) (stepConfList B (compiledRules D) cf allKeys)).size <= M :=
            Nat.le_trans (encList_stepConfList_size_le D B (compiledRules D) cf allKeys) hall
          refine (f1 x B U M _ k rest allKeys cf hb hpb hfl hall hcf (ih _ hrestSz hnextSz)).mono ?_
          rw [List.length_cons]
          exact poly_loop_cons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_left C1 C0)
      have hlen : fuelList.length + 1 <= 1 * M := by
        rw [Nat.one_mul]; exact Nat.le_trans (encList_len_succ_le_size (encStmtKey D) fuelList) hfuel
      have hcl := poly_loop_close (n := fuelList.length + 1) (K := 1) (e := eStep) (C := Cstep)
        (P := retScale prog) (M := M) hlen (Nat.le_refl _)
      rw [Nat.one_mul] at hcl
      exact (hloop fuelList conf hfuel hconf).mono hcl

/-- End-to-end correctness and polynomial `FRuns` cost bound for `algDecideProgV2 D` (`prog[0]`). -/
theorem algDecideEntryV2_runs (D : DeciderATRS) :
    Exists fun C => Exists fun e => forall (x : List Bool) (U M : Nat),
      let B := bList D.atrs (.app (.sym D.dDecide) (D.encodeBits x))
      AlgBounds D x B U M ->
      (forall f, D.sig.isCtor f = false ->
        forall a, Membership.mem (D.sig.symType f).argTypes a -> STypeBounded B U a) ->
      (forall cr, Membership.mem (compiledRules D) cr -> PlanWellBounded B U cr.plan) ->
      FRuns (algDecideProgV2 D) [encBitList x] (bodyAlgDecideEntryV2 D)
        (encBool (memBool (D.dDecide, ([semSingleton B D.sortList (D.encodeBits x)], .sym D.cTrue))
          (iterConfList B (compiledRules D) (allStmts B D.allSyms) (allStmts B D.allSyms).length [])))
        (C * retScale (algDecideProgV2 D) * M ^ e) := by
  let prog := algDecideProgV2 D
  have hprog : HasAlgProgV2 D prog := algDecideProgV2_hasAlgProgV2 D
  match buildStat_runs D hprog.hbase, buildAllKeys_runs D hprog.hbase, iterConfV2_runs D hprog with
  | Exists.intro C21 h21, Exists.intro C26 (Exists.intro e26 h26), Exists.intro C42 (Exists.intro e42 h42) =>
    let eTot := Nat.max (Nat.max 4 e26) e42
    have h4t : 4 <= eTot := Nat.le_trans (Nat.le_max_left 4 e26) (Nat.le_max_left _ e42)
    have h26t : e26 <= eTot := Nat.le_trans (Nat.le_max_right 4 e26) (Nat.le_max_left _ e42)
    have h42t : e42 <= eTot := Nat.le_max_right _ e42
    have h3t : 3 <= eTot := Nat.le_trans (by decide : 3 <= 4) h4t
    have h2t : 2 <= eTot := Nat.le_trans (by decide : 2 <= 4) h4t
    have h1t : 1 <= eTot := Nat.le_trans (by decide : 1 <= 4) h4t
    apply exists2_intro_flip eTot; intro x U M B hb hargTys hpb
    let P := retScale prog; let X := P * M
    have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hnilM : Val.nil.size <= 1 * M := by rw [Nat.one_mul]; exact hM
    have htwoX : (encNat 2).size <= 5 * X := by rw [encNat_size]; exact const_le_mul_of_pos hX
    have hbxX := le_one_X prog hb.hBits; have hspX := le_one_X prog hb.hSortSpecs
    have hdsX := le_one_X prog hb.hDefnSpecs
    have hbcX := le_one_X prog hb.hBaseCards; have hbkX := le_one_X prog hb.hBuckets
    have hstatX := pair_size_le_X hbcX hbkX hX; have hallX := le_one_X prog hb.hAllKeys
    let finalConf := iterConfList B (compiledRules D) (allStmts B D.allSyms) (allStmts B D.allSyms).length []
    have hconfM : (encList (encStmtKey D) finalConf).size <= M :=
      encList_iterConfList_size_le D B (compiledRules D) (allStmts B D.allSyms) hb.hAllKeys _ [] hM
    have hconfX := le_one_X prog hconfM
    have hinB := hb.hInBuck true false x (Nat.le_refl _)
    have hencInX := le_one_X prog hinB.1; have hinBkX := le_one_X prog hinB.2
    have hpairIn := pair_size_le_X hencInX hinBkX hX
    have hlBkX := le_one_X prog (hb.hBuckSize D.sortList)
    have hsIdLX := le_one_X prog (hb.hSortId D.sortList)
    have hdecIdX := le_one_X prog (hb.hSymId D.dDecide)
    have hcTrueX := le_one_X prog hb.hCtorTerm.2.2.2.2
    have htfX : (Val.pair (encBool true) (encBool false)).size <= 5 * X :=
      pair_size_le_X (const_le_mul_of_pos (c := 3) hX) hnil hX
    let inSem := semSingleton B D.sortList (D.encodeBits x)
    have hinSemM : inSem <= 1 * M := by
      rw [Nat.one_mul]
      exact Nat.le_trans (Nat.le_of_lt (semSingleton_lt B D.sortList (D.encodeBits x)))
        (Nat.le_trans (hb.hBaseCardLt D.sortList) hb.hUM)
    have hinSemX : (encNat inSem).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hinSemM)
    have he0 := envSize_single_le hbxX; have he1 := envSize_cons_le hstatX he0
    have he2 := envSize_cons_le hallX he1; have he3 := envSize_cons_le hconfX he2
    have he3p := envSize_cons_le hencInX (envSize_cons_le hinBkX he3)
    have he4 := envSize_cons_le hencInX he3
    have he4p := envSize_cons_le hbcX (envSize_cons_le hbkX he4)
    have he5 := envSize_cons_le hlBkX he4; have he6 := envSize_cons_le hinSemX he5
    have hc21 := FRuns.callX hprog.hbase.h21 (FRuns.pairX (FRuns.valConstX hspX) (FRuns.varX 0 rfl he0) hX)
      (h21 x U M hb) (pair_size_le_X hbxX hspX hX) hR
    have hc26 := FRuns.callX hprog.hbase.h26 (FRuns.pairX (FRuns.varX 0 rfl he1) (FRuns.valConstX hdsX) hX)
      (h26 x B U M hb hargTys) (pair_size_le_X hdsX hstatX hX) hR
    have hc42 := FRuns.callX hprog.h42
      (FRuns.pairX (FRuns.pairX (FRuns.pairX (FRuns.varX 1 rfl he2) (FRuns.nilX hX) hX) (FRuns.varX 0 rfl he2) hX)
        (FRuns.varX 0 rfl he2) hX)
      (h42 x B U M (allStmts B D.allSyms) (allStmts B D.allSyms) [] hb hpb hb.hAllKeys hb.hAllKeys hM)
      (pair_size_le_X hallX (pair_size_le_X hallX (pair_size_le_X hnil hstatX hX) hX) hX) hR
    have hc20 := FRuns.callX hprog.hbase.h20
      (FRuns.pairX (FRuns.pairX (FRuns.fFalseX hX) (FRuns.fTrueX hX) hX) (FRuns.varX 3 rfl he3) hX)
      (inputBucket_runs D hprog.hbase true false M hM hb.hCtorTerm.1 hb.hCtorTerm.2.1 hb.hCtorTerm.2.2.1
        hb.hCtorTerm.2.2.2.1 x hb.hBits (fun z hz => hb.hInBuck true false z hz))
      (pair_size_le_X hbxX htfX hX) hR
    have hffst := FRuns.fFstX hc20 he3p hpairIn
    have hfsnd := FRuns.fSndX (prog := prog) (FRuns.varX 3 rfl he4) he4p hstatX
    have hc7 := FRuns.callX hprog.hbase.hlib.h7
      (FRuns.pairX (FRuns.pairX (FRuns.nilX hX) hfsnd hX) (FRuns.valConstX hsIdLX) hX)
      (listLookupDef_runs_M hprog.hbase.hlib (c1 := 1) (c2 := 1) (c3 := 1)
        (by rw [Nat.one_mul]; exact hb.hSortId D.sortList) (by rw [Nat.one_mul]; exact hb.hBuckets) hnilM)
      (pair_size_le_X hsIdLX (pair_size_le_X hbkX hnil hX) hX) hR
    rw [valLookupDef_encBuckets] at hc7
    have hc5 := FRuns.callX hprog.hbase.hlib.h5
      (FRuns.pairX (FRuns.varX 0 rfl he5) (FRuns.varX 1 rfl he5) hX)
      (listIdxOf_runs_M hprog.hbase.hlib (c1 := 1) (c2 := 1)
        (by rw [Nat.one_mul]; exact hinB.1) (by rw [Nat.one_mul]; exact hb.hBuckSize D.sortList))
      (pair_size_le_X hencInX hlBkX hX) hR
    rw [valIdxOf_encList (encTerm_inj D)] at hc5
    have hopt := FRuns.matchOptX (d := 3) (vN := encNat 0) (vS := fun j => encNat (2 ^ j)) hc5
      (fun _ => FRuns.nilX hX)
      (fun j hsome => by
        have hjLt := (idxOf?_some_inv hsome).1
        have hjM : j <= 1 * M := by
          rw [Nat.one_mul]
          exact Nat.le_trans (Nat.le_of_lt hjLt) (Nat.le_trans (baseBucket_length_le B D.sortList) hb.hB)
        have h2jM : 2 ^ j <= 1 * M := by
          rw [Nat.one_mul]
          exact Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_lt hjLt))
            (Nat.le_trans (hb.hBaseCardLt D.sortList) hb.hUM)
        have hjX : (encNat j).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hjM)
        have he5p := envSize_cons_le hnil (envSize_cons_le hjX he5)
        exact And.intro hjX (FRuns.callX hprog.hbase.hlib.h11
          (FRuns.pairX (FRuns.varX 1 rfl he5p) (FRuns.valConstX htwoX) hX)
          (natPow_runs_M hprog.hbase.hlib (cb := 2) (ce := 1) (cp := 1) hM h2jM (const_le_mul_of_pos hM) hjM)
          (pair_size_le_X htwoX hjX hX) hR)) hX
    have hoptEq : optVal (encNat 0) (fun j => encNat (2 ^ j))
        (idxOf? (D.encodeBits x) (baseBucket B D.sortList)) = encNat inSem := by
      dsimp only [inSem]; rw [semSingleton_eq_pow_idxOf]
      cases idxOf? (D.encodeBits x) (baseBucket B D.sortList) <;> rfl
    rw [hoptEq] at hopt
    have hqKeyM : (encStmtKey D (D.dDecide, ([inSem], .sym D.cTrue))).size <= 9 * M := by
      simp only [encStmtKey, encList, Val.size]
      have h1 : (encNat (symId D D.dDecide)).size <= 1 * M := by rw [Nat.one_mul]; exact hb.hSymId D.dDecide
      have h2 : (encNat inSem).size <= 3 * M := encNat_size_le_kM hM hinSemM
      have h3 : (encTerm D (.sym D.cTrue)).size <= 1 * M := by rw [Nat.one_mul]; exact hb.hCtorTerm.2.2.2.2
      exact lin_add_le (lin_add_le h1 (lin_add_le (lin_add_le (lin_add_le (lin_add_le h2 hnilM) hnilM) h3) hnilM)) hnilM
    have hqKeyX := pair_size_le_X hdecIdX (pair_size_le_X (pair_size_le_X hinSemX hnil hX) hcTrueX hX) hX
    have hc3 := FRuns.callX hprog.hbase.hlib.h3
      (FRuns.pairX (FRuns.varX 3 rfl he6)
        (FRuns.pairX (FRuns.pairX (FRuns.valConstX hcTrueX) (FRuns.pairX (FRuns.nilX hX) (FRuns.varX 0 rfl he6) hX) hX)
          (FRuns.valConstX hdecIdX) hX) hX)
      (listMem_runs_M hprog.hbase.hlib (c1 := 9) (c2 := 1) hqKeyM (by rw [Nat.one_mul]; exact hconfM))
      (pair_size_le_X hqKeyX hconfX hX) hR
    rw [show valMem (.pair (encNat (symId D D.dDecide))
        (.pair (.pair (encNat inSem) .nil) (encTerm D (.sym D.cTrue))))
        (encList (encStmtKey D) finalConf) = memBool (D.dDecide, ([inSem], .sym D.cTrue)) finalConf from
      valMem_encList (encStmtKey_inj D) (D.dDecide, ([inSem], .sym D.cTrue)) finalConf] at hc3
    refine (FRuns.letEX hc21 (FRuns.letEX hc26 (FRuns.letEX hc42
      (FRuns.letEX hffst (FRuns.letEX hc7 (FRuns.letEX hopt hc3 hinSemX)
        hlBkX) hencInX) hconfX) hallX) hstatX).mono ?_
    simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
    have h20b : (x.length + 1) * (20000 * P * M) <= 20000 * P * M ^ eTot := by
      have h1 := poly_loop_close (n := x.length + 1) (K := 1) (e := 1) (C := 20000) (P := P) (M := M)
        (by rw [Nat.one_mul]; exact hb.hx) (by rw [Nat.pow_one]; exact Nat.le_refl _)
      rw [Nat.one_mul] at h1; exact poly_bump hM h2t h1
    exact poly_add8_lin hM h1t (poly_bump hM h4t (Nat.le_refl _)) (poly_bump hM h26t (Nat.le_refl _))
      (poly_bump hM h42t (Nat.le_refl _)) h20b (poly_bump hM h3t (Nat.le_refl _))
      (poly_bump hM h3t (Nat.le_refl _)) (poly_bump hM h4t (Nat.le_refl _)) (poly_bump hM h3t (Nat.le_refl _))

end PNP.KopS17
