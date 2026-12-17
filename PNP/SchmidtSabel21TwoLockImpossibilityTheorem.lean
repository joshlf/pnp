/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchmidtSabel21TwoLockReductionCore

/-!
# Schmidt-Schauss and Sabel (2021): Two-Lock Impossibility Theorem (Section 5)

This module completes the refutation of all remaining `k = 2` blocking types (`Prop 5.9`,
`Lem 5.11`, `Lem 5.12`, `Prop 5.13`, `Cor 5.14`, `Lem 5.15`, `Prop 5.16`) and establishes
the general `k = 2` impossibility theorem (`Theorem 5.17`) plus generalized blocking patterns
via `Theorem B.4`.

All code uses pure Lean 4 core (`ml = 0`, `R = 0`, zero Mathlib imports).
-/

set_option autoImplicit false

namespace PNP.SchmidtSabel21

open PNP.Huet80AbstractRewritingCore

private theorem lem_5_6_no_p1_prefix {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hb : HasBlockingPrefix K tau.bang (.double 0))
    (hq : HasBlockingPrefix K tau.ques (.double 1))
    (brest : List (LockOp 2)) (hbeq : tau.bang = .put 0 :: brest) : False := by
  match hb with
  | Exists.intro m1 (Exists.intro r1 (Exists.intro b_tail
      (And.intro hdb (And.intro hnor1 (Exists.intro Db hDb))))) =>
    have hrend := lem_5_2_bang_r1_ends_take1 hf hq hdb hnor1 hDb
    have hK0 : K 0 = false := by
      have hm_eq : m1 ++ [.put 0] ++ r1 ++ [.put 0] ++ b_tail = .put 0 :: brest := hdb.symm.trans hbeq
      cases m1 with
      | nil =>
        simp only [List.nil_append, List.cons_append, execOps] at hDb
        cases hk : K 0
        . rfl
        . rw [hk] at hDb; simp only [ite_true] at hDb; cases hDb
      | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at hm_eq
        rw [hm_eq.1] at hDb
        simp only [List.cons_append, execOps] at hDb
        cases hk : K 0
        . rfl
        . rw [hk] at hDb; simp only [ite_true] at hDb; cases hDb
    match double0_double1_bang_has_take1_prefix hf hb hq with
    | Exists.intro bpre (Exists.intro bafter (And.intro hbpre hnob1)) =>
      have hKpre_ex : Exists fun DKpre => execOps K bpre .zero = ExecRes.done .zero DKpre := by
        cases splitAtLock 1 (m1 ++ [.put 0] ++ r1) with
        | inl hno1 =>
          match hrend with
          | Exists.intro r1p hr1p =>
            exact False.elim ((hno1 (.take 1) (by rw [hr1p]; simp)).2 rfl)
        | inr hex =>
          match hex with
          | Exists.intro pre (Exists.intro op1 (Exists.intro mid (And.intro hmeq (And.intro hnopre hop1)))) =>
            have hjoin : pre ++ [op1] ++ (mid ++ [.put 0] ++ b_tail) = bpre ++ [.take 1] ++ bafter := by
              have he := hdb.symm.trans hbpre
              rw [hmeq] at he; simpa [List.append_assoc] using he
            match prefix_first_op_unique hnopre hnob1 hop1 (Or.inr rfl) hjoin with
            | And.intro h1 _ =>
              rw [h1] at hmeq; rw [hmeq] at hDb
              have hDb' : execOps K (bpre ++ (op1 :: mid)) .zero = ExecRes.done .zero Db := by
                simpa [List.append_assoc] using hDb
              exact Exists.intro (execOps_prefix_done_decomp hDb').choose
                (execOps_prefix_done_decomp hDb').choose_spec.1
      match hKpre_ex with
      | Exists.intro DKpre hKpre =>
        have hpush0 : forall c1 : Bool,
            RedStar (LockStep 2) ([LockSubproc.mk tau.bang .succ], store2 false c1)
              ([LockSubproc.mk (.put 0 :: b_tail) .succ], store2 true false) := by
          intro c1
          have hagree0 : (store2 false c1) 0 = K 0 := by simp [store2, hK0]
          match (execOps_noOpOn_eq_on hnob1 (C := K) (D := store2 false c1) (fun i hi => by
              cases fin2_cases i with
              | inl h0 => rw [h0, hagree0]
              | inr h1 => exact False.elim (hi h1)) .zero).1 DKpre hKpre with
          | Exists.intro DC (And.intro hDCz hDCeq) =>
            have hDC := execOps_term_done (t2 := .succ) hDCz
            have hstep := bang_step_from_bpre_take1 hnor1 hrend hDb (hdb.symm.trans hbpre) hnob1
              hKpre hDC (hDCeq 0 (by decide)).symm
            have hst : LockSubproc.mk tau.bang .succ =
                LockSubproc.mk ((m1 ++ [.put 0] ++ r1) ++ (.put 0 :: b_tail)) .succ := by
              simp [hdb, List.append_assoc]
            rw [hst]
            exact redStar_step_prefix_done [] [] (store2 false c1) (store2 true false)
              (m1 ++ [.put 0] ++ r1) (.put 0 :: b_tail) .succ hstep
        match double1_ques_decomp hq with
        | Exists.intro qm (Exists.intro qr (Exists.intro qtail (Exists.intro Dq
            (And.intro hqeq (And.intro _ (And.intro hDq (And.intro hDq1 hqlen))))))) =>
          cases hDq0 : Dq 0
          . have hDqe : Dq = store2 false true := by rw [store2_eta Dq, hDq0, hDq1]
            let n := tau.ques.length
            have hinitQ : RedStar (LockStep 2)
                (tau.transProc (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]), K)
                (List.replicate (n + 1) (LockSubproc.mk tau.bang .succ) ++
                  [LockSubproc.mk (.put 1 :: qtail) .zero], store2 false true) := by
              rw [transProc_rep_sendSucc_recvZero, <- hDqe]
              have hs := redStar_step_prefix_done
                (List.replicate (n + 1) (LockSubproc.mk tau.bang .succ)) [] K Dq
                (qm ++ [.put 1] ++ qr) (.put 1 :: qtail) .zero hDq
              simpa [hqeq, List.append_assoc] using hs
            have hpushF := lockRedStar_frame_right
              (List.replicate n (LockSubproc.mk tau.bang .succ) ++
                [LockSubproc.mk (.put 1 :: qtail) .zero]) (hpush0 true)
            have hrep : List.replicate (n + 1) (LockSubproc.mk tau.bang .succ) =
                [LockSubproc.mk tau.bang .succ] ++
                List.replicate n (LockSubproc.mk tau.bang .succ) := rfl
            rw [hrep] at hinitQ
            have hafter0 : RedStar (LockStep 2)
                (tau.transProc (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]), K)
                ([LockSubproc.mk (.put 0 :: b_tail) .succ] ++
                  List.replicate n (LockSubproc.mk tau.bang .succ) ++
                  [LockSubproc.mk (.put 1 :: qtail) .zero], store2 true false) :=
              RedStar.trans hinitQ (by simpa [List.append_assoc] using hpushF)
            exact put0_remQ_loop hf n tau.bang
              (fun c1 => Exists.intro b_tail (Exists.intro false (hpush0 c1)))
              (Or.inl (Exists.intro brest hbeq)) (.put 1 :: qtail)
              [LockSubproc.mk (.put 0 :: b_tail) .succ] n false
              (fun u hu => by simp at hu; rw [hu]; exact Exists.intro b_tail rfl)
              hqlen hafter0
          . have hred0 : RedStar (LockStep 2) (tau.transProc [.send .succ, .recv .zero], K)
                ([LockSubproc.mk (.put 0 :: brest) .succ,
                  LockSubproc.mk (.put 1 :: qtail) .zero], Dq) := by
              have h0 : [tau.transSub (.send .succ), tau.transSub (.recv .zero)] =
                  tau.transProc [.send .succ, .recv .zero] := rfl
              rw [<- h0]
              have hs := redStar_step_prefix_done [LockSubproc.mk tau.bang .succ] [] K Dq
                (qm ++ [.put 1] ++ qr) (.put 1 :: qtail) .zero hDq
              simpa [LockTranslation.transSub, hbeq, hqeq, List.append_assoc] using hs
            exact flat_deadlock_contra hf
              (@isFlatSync_pair (.send .succ) (.recv .zero) trivial trivial)
              (syncMustConv_succ_left .zero) hred0 (fun sub hm => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                cases hm with
                | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro brest (And.intro rfl hDq0)))
                | inr h2 => rw [h2]; exact Or.inr (Exists.intro 1 (Exists.intro qtail (And.intro rfl hDq1))))

private theorem lem_5_7_no_t2plus_p1 {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hb : HasBlockingPrefix K tau.bang (.double 0))
    (hq : HasBlockingPrefix K tau.ques (.double 1))
    (t2s brest : List (LockOp 2))
    (ht2 : forall op, Membership.mem t2s op -> op = .take 1)
    (hbeq : tau.bang = [.take 1] ++ t2s ++ [.put 0] ++ brest) : False := by
  match hb with
  | Exists.intro m1 (Exists.intro r1 (Exists.intro b_tail
      (And.intro hdb (And.intro hnor1 (Exists.intro Db hDb))))) =>
    have hrend := lem_5_2_bang_r1_ends_take1 hf hq hdb hnor1 hDb
    have hDb_eq := double0_db_eq_true_false hnor1 hrend hDb
    let K' := Store.set K 1 false
    have htake : execOps K ([.take 1] ++ t2s) .zero = ExecRes.done .zero K' := by
      simp only [List.cons_append, List.nil_append, execOps]
      exact execOps_all_take 1 t2s K .zero ht2
    have hnot0 : NoOpOn 0 ([.take 1] ++ t2s) := fun op ho => by
      simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
      cases ho with
      | inl h => rw [h]; exact And.intro (by decide) (by decide)
      | inr hm => rw [ht2 op hm]; exact And.intro (by decide) (by decide)
    have hmidB : Exists fun midB =>
        .put 0 :: brest = midB ++ [.put 0] ++ b_tail /\
        (Exists fun mb => midB = .put 0 :: mb) /\
        Membership.mem midB (.take 1) /\
        execOps K' midB .zero = ExecRes.done .zero (store2 true false) := by
      cases splitAtLock 0 m1 with
      | inl hnom1 =>
        have heq := hdb.symm.trans hbeq
        have heq' : m1 ++ [.put 0] ++ (r1 ++ [.put 0] ++ b_tail) =
            ([.take 1] ++ t2s) ++ [.put 0] ++ brest := by
          simpa [List.append_assoc] using heq
        match prefix_first_op_unique hnom1 hnot0 (Or.inl rfl) (Or.inl rfl) heq' with
        | And.intro hm1 (And.intro _ hrest) =>
          rw [hm1] at hDb
          have hDb' : execOps K (([.take 1] ++ t2s) ++ (.put 0 :: r1)) .zero =
              ExecRes.done .zero (store2 true false) := by
            simpa [List.append_assoc, hDb_eq] using hDb
          match execOps_prefix_done_decomp hDb' with
          | Exists.intro D1 (And.intro hD1 hr) =>
            rw [htake, ExecRes.done.injEq] at hD1
            rw [<- hD1.2] at hr
            match hrend with
            | Exists.intro r1p hr1p =>
              exact Exists.intro (.put 0 :: r1) (And.intro
                (by simpa [List.append_assoc] using hrest.symm)
                (And.intro (Exists.intro r1 rfl) (And.intro (by rw [hr1p]; simp) hr)))
      | inr hex =>
        match hex with
        | Exists.intro ma (Exists.intro op0 (Exists.intro mb (And.intro hma (And.intro hnoma hop0)))) =>
          have heq := hdb.symm.trans hbeq
          rw [hma] at heq
          have heq' : ma ++ [op0] ++ (mb ++ [.put 0] ++ r1 ++ [.put 0] ++ b_tail) =
              ([.take 1] ++ t2s) ++ [.put 0] ++ brest := by
            simpa [List.append_assoc] using heq
          match prefix_first_op_unique hnoma hnot0 hop0 (Or.inl rfl) heq' with
          | And.intro h1 (And.intro h2 hrest) =>
            subst h2
            rw [hma, h1] at hDb
            have hDb' : execOps K (([.take 1] ++ t2s) ++ ((.put 0 :: mb) ++ [.put 0] ++ r1)) .zero =
                ExecRes.done .zero (store2 true false) := by
              simpa [List.append_assoc, hDb_eq] using hDb
            match execOps_prefix_done_decomp hDb' with
            | Exists.intro D1 (And.intro hD1 hr) =>
              rw [htake, ExecRes.done.injEq] at hD1
              rw [<- hD1.2] at hr
              match hrend with
              | Exists.intro r1p hr1p =>
                exact Exists.intro ((.put 0 :: mb) ++ [.put 0] ++ r1) (And.intro
                  (by simpa [List.append_assoc] using hrest.symm)
                  (And.intro (Exists.intro (mb ++ [.put 0] ++ r1) rfl)
                    (And.intro (by rw [hr1p]; simp) hr)))
    match hmidB with
    | Exists.intro midB (And.intro hbreq (And.intro (Exists.intro midBt hmb0)
        (And.intro hmemtk hmidDone))) =>
      have hK'0 : K' 0 = false := by
        rw [hmb0] at hmidDone
        simp only [execOps] at hmidDone
        cases hk0 : K' 0
        . rfl
        . rw [hk0] at hmidDone; simp only [ite_true] at hmidDone; cases hmidDone
      have hK'eq : K' = store2 false false := by
        rw [store2_eta K', hK'0]; simp [K', Store.set_self]
      have hK'le : (forall j : Fin 2, Not (j = 1) -> K' j = K j) /\
          (K 1 = false -> K' 1 = false) :=
        And.intro (fun j hj => Store.set_ne K hj false) (fun _ => Store.set_self K 1 false)
      match double1_ques_decomp hq with
      | Exists.intro qm (Exists.intro qr (Exists.intro qtail (Exists.intro Dq
          (And.intro hqeq (And.intro _ (And.intro hDq (And.intro hDq1 hqlen))))))) =>
        match execOps_done_of_le1 hK'le hDq with
        | Exists.intro E1 (And.intro hE1 _) =>
          have hmemQ : Membership.mem (qm ++ [.put 1] ++ qr) (.put 1) \/
              Membership.mem (qm ++ [.put 1] ++ qr) (.take 1) := Or.inl (by simp)
          have hE1_1 : E1 1 = true := by rw [execOps_done_eq_of_mem hE1 hDq hmemQ, hDq1]
          cases execOps_total (store2 false true) midB .succ with
          | inr hexM =>
            match hexM with
            | Exists.intro bi (Exists.intro rm (Exists.intro Cb htot)) =>
            have hno0 := execOps_no_block_other_of_done (i := 0) (S1 := store2 false true) (S2 := K')
              (by simp [hK'eq, store2]) (execOps_term_done (t2 := .succ) hmidDone)
            have hbi1 : bi = 1 := by
              match hno0 with
              | Or.inl (Exists.intro E2 (And.intro hd _)) =>
                rw [hd] at htot; cases htot
              | Or.inr (Exists.intro j (Exists.intro rb2 (Exists.intro C2 (And.intro hblk2 (And.intro hne _))))) =>
                rw [hblk2, ExecRes.blocked.injEq] at htot
                cases fin2_cases bi with
                | inl h0 => exact False.elim (hne (by rw [<- h0]; exact htot.1))
                | inr h1 => exact h1
            have hCb1 : Cb 1 = true := by
              have hb' := execOps_blocked_true htot; rw [<- hbi1]; exact hb'
            have hstepB1 : RedStar (LockStep 2) (tau.transProc [.send .succ, .recv .zero], K)
                ([LockSubproc.mk (.put 0 :: brest) .succ, tau.transSub (.recv .zero)], K') := by
              have h0 : [tau.transSub (.send .succ), tau.transSub (.recv .zero)] =
                  tau.transProc [.send .succ, .recv .zero] := rfl
              rw [<- h0]
              have hpre : tau.bang = ([.take 1] ++ t2s) ++ (.put 0 :: brest) := by
                rw [hbeq]; simp [List.append_assoc]
              have hst : tau.transSub (.send .succ) =
                  LockSubproc.mk (([.take 1] ++ t2s) ++ (.put 0 :: brest)) .succ := by
                simp [LockTranslation.transSub, hpre]
              rw [hst]
              exact redStar_step_prefix_done [] [tau.transSub (.recv .zero)] K K'
                ([.take 1] ++ t2s) (.put 0 :: brest) .succ (execOps_term_done htake)
            have hstepQ1 := redStar_step_prefix_done [LockSubproc.mk (.put 0 :: brest) .succ] []
              K' E1 (qm ++ [.put 1] ++ qr) (.put 1 :: qtail) .zero hE1
            have hmidQ : RedStar (LockStep 2) (tau.transProc [.send .succ, .recv .zero], K)
                ([LockSubproc.mk (.put 0 :: brest) .succ, LockSubproc.mk (.put 1 :: qtail) .zero],
                  E1) :=
              RedStar.trans hstepB1
                (by simpa [LockTranslation.transSub, hqeq, List.append_assoc] using hstepQ1)
            cases hE1_0 : E1 0
            . have hE1eq : E1 = store2 false true := by rw [store2_eta E1, hE1_0, hE1_1]
              rw [hbi1] at htot; rw [hE1eq] at hmidQ
              have hblkFull : execOps (store2 false true) (.put 0 :: brest) .succ =
                  ExecRes.blocked 1 (rm ++ [.put 0] ++ b_tail) .succ Cb := by
                rw [hbreq]
                have hres := execOps_blocked_append (suf := [.put 0] ++ b_tail) htot
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using hres
              match redStar_of_execOps_blocked [] [LockSubproc.mk (.put 1 :: qtail) .zero]
                  (store2 false true) Cb (.put 0 :: brest) (rm ++ [.put 0] ++ b_tail) 1 .succ hblkFull with
              | And.intro _ hstepB2 =>
                refine flat_deadlock_contra hf
                  (@isFlatSync_pair (.send .succ) (.recv .zero) trivial trivial)
                  (syncMustConv_succ_left .zero) (RedStar.trans hmidQ hstepB2) ?_
                intro sub hm
                simp only [List.nil_append, List.cons_append, List.mem_cons,
                  List.not_mem_nil, or_false] at hm
                cases hm with
                | inl h1 =>
                  rw [h1]; exact Or.inr (Exists.intro 1 (Exists.intro (rm ++ [.put 0] ++ b_tail)
                    (And.intro rfl hCb1)))
                | inr h2 =>
                  rw [h2]; exact Or.inr (Exists.intro 1 (Exists.intro qtail (And.intro rfl hCb1)))
            . exact flat_deadlock_contra hf
                (@isFlatSync_pair (.send .succ) (.recv .zero) trivial trivial)
                (syncMustConv_succ_left .zero) hmidQ (fun sub hm => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  cases hm with
                  | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro brest (And.intro rfl hE1_0)))
                  | inr h2 => rw [h2]; exact Or.inr (Exists.intro 1 (Exists.intro qtail (And.intro rfl hE1_1))))
          | inl hexD2 =>
            match hexD2 with
            | Exists.intro D2 htot =>
            have hD2eq : D2 = store2 true false := by
              have hmem0 : Membership.mem midB (.put 0) \/ Membership.mem midB (.take 0) :=
                Or.inl (by rw [hmb0]; simp)
              have hmem1 : Membership.mem midB (.put 1) \/ Membership.mem midB (.take 1) :=
                Or.inr hmemtk
              have h0 := execOps_done_eq_of_mem htot hmidDone hmem0
              have h1 := execOps_done_eq_of_mem htot hmidDone hmem1
              rw [store2_eta D2, h0, h1]; rfl
            have hpush0 : forall c1 : Bool,
                RedStar (LockStep 2) ([LockSubproc.mk (.put 0 :: brest) .succ], store2 false c1)
                  ([LockSubproc.mk (.put 0 :: b_tail) .succ], store2 true false) := by
              intro c1
              have hst : LockSubproc.mk (.put 0 :: brest) .succ =
                  LockSubproc.mk (midB ++ (.put 0 :: b_tail)) .succ := by
                rw [hbreq, List.append_assoc]; rfl
              rw [hst]
              cases c1
              . exact redStar_step_prefix_done [] [] (store2 false false) (store2 true false)
                  midB (.put 0 :: b_tail) .succ (by rw [<- hK'eq]; exact execOps_term_done hmidDone)
              . exact redStar_step_prefix_done [] [] (store2 false true) (store2 true false)
                  midB (.put 0 :: b_tail) .succ (by rw [<- hD2eq]; exact htot)
            let n := tau.ques.length
            have hstrip_pre : tau.bang = ([.take 1] ++ t2s) ++ (.put 0 :: brest) := by
              rw [hbeq]; simp [List.append_assoc]
            have hstrip_K : execOps K ([.take 1] ++ t2s) .succ = ExecRes.done .succ K' :=
              execOps_term_done htake
            have hstrip_K' : execOps K' ([.take 1] ++ t2s) .succ = ExecRes.done .succ K' := by
              have hks : Store.set K' 1 false = K' := by
                funext j; by_cases hj : j = 1
                . rw [hj, Store.set_self]; simp [K', Store.set_self]
                . rw [Store.set_ne K' hj false]
              simp only [List.cons_append, List.nil_append, execOps, hks]
              exact execOps_all_take 1 t2s K .succ ht2
            have hstrip1 : RedStar (LockStep 2)
                (tau.transProc (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]), K)
                (List.replicate (n + 1) (LockSubproc.mk (.put 0 :: brest) .succ) ++
                  [LockSubproc.mk tau.ques .zero], K') := by
              rw [transProc_rep_sendSucc_recvZero, hstrip_pre]
              exact redStar_strip_all_reps ([.take 1] ++ t2s) (.put 0 :: brest) n K K'
                [LockSubproc.mk tau.ques .zero] hstrip_K hstrip_K'
            have hstepQ1 := redStar_step_prefix_done
              (List.replicate (n + 1) (LockSubproc.mk (.put 0 :: brest) .succ)) [] K' E1
              (qm ++ [.put 1] ++ qr) (.put 1 :: qtail) .zero hE1
            have hmidQ := RedStar.trans hstrip1 (by simpa [hqeq, List.append_assoc] using hstepQ1)
            cases hE1_0 : E1 0
            . have hE1eq : E1 = store2 false true := by rw [store2_eta E1, hE1_0, hE1_1]
              rw [hE1eq] at hmidQ
              have hpushF := lockRedStar_frame_right
                (List.replicate n (LockSubproc.mk (.put 0 :: brest) .succ) ++
                  [LockSubproc.mk (.put 1 :: qtail) .zero]) (hpush0 true)
              have hrep : List.replicate (n + 1) (LockSubproc.mk (.put 0 :: brest) .succ) =
                  [LockSubproc.mk (.put 0 :: brest) .succ] ++
                  List.replicate n (LockSubproc.mk (.put 0 :: brest) .succ) := rfl
              rw [hrep] at hmidQ
              have hafter0 : RedStar (LockStep 2)
                  (tau.transProc (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]), K)
                  ([LockSubproc.mk (.put 0 :: b_tail) .succ] ++
                    List.replicate n (LockSubproc.mk (.put 0 :: brest) .succ) ++
                    [LockSubproc.mk (.put 1 :: qtail) .zero], store2 true false) :=
                RedStar.trans hmidQ (by simpa [List.append_assoc] using hpushF)
              exact put0_remQ_loop hf n (.put 0 :: brest)
                (fun c1 => Exists.intro b_tail (Exists.intro false (hpush0 c1)))
                (Or.inl (Exists.intro brest rfl)) (.put 1 :: qtail)
                [LockSubproc.mk (.put 0 :: b_tail) .succ] n false
                (fun u hu => by simp at hu; rw [hu]; exact Exists.intro b_tail rfl)
                hqlen hafter0
            . exact flat_deadlock_contra hf (isFlatSync_rep_sendSucc_recvZero (n + 1))
                (syncMustConv_rep_sendSucc_recvZero n) hmidQ (fun sub hm => by
                  simp only [List.mem_append, List.mem_singleton] at hm
                  cases hm with
                  | inl hl =>
                    simp only [List.mem_replicate] at hl
                    rw [hl.2]; exact Or.inr (Exists.intro 0 (Exists.intro brest (And.intro rfl hE1_0)))
                  | inr hq2 => rw [hq2]; exact Or.inr (Exists.intro 1 (Exists.intro qtail (And.intro rfl hE1_1))))


private theorem lem_5_8_no_t1plus_p1 {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hb : HasBlockingPrefix K tau.bang (.double 0))
    (hq : HasBlockingPrefix K tau.ques (.double 1))
    (t1s brest : List (LockOp 2))
    (_ht1 : forall op, Membership.mem t1s op -> op = .take 0)
    (hbeq : tau.bang = [.take 0] ++ t1s ++ [.put 0] ++ brest) : False := by
  match hb with
  | Exists.intro m1 (Exists.intro r1 (Exists.intro b_tail
      (And.intro hdb (And.intro hnor1 (Exists.intro Db hDb))))) =>
    have hrend := lem_5_2_bang_r1_ends_take1 hf hq hdb hnor1 hDb
    match double0_double1_bang_has_take1_prefix hf hb hq with
    | Exists.intro bpre (Exists.intro bafter (And.intro hbpre hnob1)) =>
      have hKpre_ex : Exists fun DKpre => execOps K bpre .zero = ExecRes.done .zero DKpre := by
        cases splitAtLock 1 (m1 ++ [.put 0] ++ r1) with
        | inl hno1 =>
          match hrend with
          | Exists.intro r1p hr1p =>
            exact False.elim ((hno1 (.take 1) (by rw [hr1p]; simp)).2 rfl)
        | inr hex =>
          match hex with
          | Exists.intro pre (Exists.intro op1 (Exists.intro mid (And.intro hmeq (And.intro hnopre hop1)))) =>
            have hjoin : pre ++ [op1] ++ (mid ++ [.put 0] ++ b_tail) = bpre ++ [.take 1] ++ bafter := by
              have he := hdb.symm.trans hbpre
              rw [hmeq] at he; simpa [List.append_assoc] using he
            match prefix_first_op_unique hnopre hnob1 hop1 (Or.inr rfl) hjoin with
            | And.intro h1 _ =>
              rw [h1] at hmeq; rw [hmeq] at hDb
              have hDb' : execOps K (bpre ++ (op1 :: mid)) .zero = ExecRes.done .zero Db := by
                simpa [List.append_assoc] using hDb
              exact Exists.intro (execOps_prefix_done_decomp hDb').choose
                (execOps_prefix_done_decomp hDb').choose_spec.1
      match hKpre_ex with
      | Exists.intro DKpre hKpre =>
        have hbpre_head : Exists fun bpre' => bpre = .take 0 :: bpre' := by
          cases bpre with
          | nil =>
            simp only [List.nil_append, List.cons_append] at hbpre
            have he := hbeq.symm.trans hbpre
            simp only [List.cons_append, List.cons.injEq] at he
            cases he.1
          | cons b bs =>
            have he := hbeq.symm.trans hbpre
            simp only [List.cons_append, List.cons.injEq] at he
            rw [he.1]; exact Exists.intro bs rfl
        match hbpre_head with
        | Exists.intro bpre' hbp' =>
          have hnob1' : NoOpOn 1 bpre' := fun op ho => hnob1 op (by rw [hbp']; exact List.mem_cons_of_mem _ ho)
          have hKpre' : execOps (Store.set K 0 false) bpre' .zero = ExecRes.done .zero DKpre := by
            rw [hbp'] at hKpre; simpa [execOps] using hKpre
          have hpush_any : forall c0 c1 : Bool,
              RedStar (LockStep 2) ([LockSubproc.mk tau.bang .succ], store2 c0 c1)
                ([LockSubproc.mk (.put 0 :: b_tail) .succ], store2 true false) := by
            intro c0 c1
            have hC0 : (Store.set (store2 c0 c1) 0 false) 0 = (Store.set K 0 false) 0 := by
              rw [Store.set_self, Store.set_self]
            match (execOps_noOpOn_eq_on hnob1' (C := Store.set K 0 false)
                (D := Store.set (store2 c0 c1) 0 false) (fun i hi => by
                  cases fin2_cases i with
                  | inl h0 => rw [h0, hC0.symm]
                  | inr h1 => exact False.elim (hi h1)) .zero).1 DKpre hKpre' with
            | Exists.intro DC (And.intro hDCz hDCeq) =>
              have hDC : execOps (store2 c0 c1) bpre .succ = ExecRes.done .succ DC := by
                rw [hbp']; simp only [execOps]; exact execOps_term_done (t2 := .succ) hDCz
              have hstep := bang_step_from_bpre_take1 hnor1 hrend hDb (hdb.symm.trans hbpre) hnob1
                hKpre hDC (hDCeq 0 (by decide)).symm
              have hst : LockSubproc.mk tau.bang .succ =
                  LockSubproc.mk ((m1 ++ [.put 0] ++ r1) ++ (.put 0 :: b_tail)) .succ := by
                simp [hdb, List.append_assoc]
              rw [hst]
              exact redStar_step_prefix_done [] [] (store2 c0 c1) (store2 true false)
                (m1 ++ [.put 0] ++ r1) (.put 0 :: b_tail) .succ hstep
          match double1_ques_decomp hq with
          | Exists.intro qm (Exists.intro qr (Exists.intro qtail (Exists.intro Dq
              (And.intro hqeq (And.intro _ (And.intro hDq (And.intro hDq1 hqlen))))))) =>
            let n := tau.ques.length
            have hinitQ : RedStar (LockStep 2)
                (tau.transProc (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]), K)
                (List.replicate (n + 1) (LockSubproc.mk tau.bang .succ) ++
                  [LockSubproc.mk (.put 1 :: qtail) .zero], Dq) := by
              rw [transProc_rep_sendSucc_recvZero]
              have hs := redStar_step_prefix_done
                (List.replicate (n + 1) (LockSubproc.mk tau.bang .succ)) [] K Dq
                (qm ++ [.put 1] ++ qr) (.put 1 :: qtail) .zero hDq
              simpa [hqeq, List.append_assoc] using hs
            have hpushF := lockRedStar_frame_right
              (List.replicate n (LockSubproc.mk tau.bang .succ) ++
                [LockSubproc.mk (.put 1 :: qtail) .zero]) (hpush_any (Dq 0) (Dq 1))
            rw [<- store2_eta Dq] at hpushF
            have hrep : List.replicate (n + 1) (LockSubproc.mk tau.bang .succ) =
                [LockSubproc.mk tau.bang .succ] ++
                List.replicate n (LockSubproc.mk tau.bang .succ) := rfl
            rw [hrep] at hinitQ
            have hafter0 : RedStar (LockStep 2)
                (tau.transProc (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]), K)
                ([LockSubproc.mk (.put 0 :: b_tail) .succ] ++
                  List.replicate n (LockSubproc.mk tau.bang .succ) ++
                  [LockSubproc.mk (.put 1 :: qtail) .zero], store2 true false) :=
              RedStar.trans hinitQ (by simpa [List.append_assoc] using hpushF)
            exact put0_remQ_loop hf n tau.bang
              (fun c1 => Exists.intro b_tail (Exists.intro false (hpush_any false c1)))
              (Or.inr (fun c0 c1 => Exists.intro b_tail (Exists.intro false (hpush_any c0 c1))))
              (.put 1 :: qtail) [LockSubproc.mk (.put 0 :: b_tail) .succ] n false
              (fun u hu => by simp at hu; rw [hu]; exact Exists.intro b_tail rfl)
              hqlen hafter0

private theorem split_takes_prefix {k : Nat} (i : Fin k) (ops : List (LockOp k)) :
    Exists fun ts => Exists fun rest =>
      ops = ts ++ rest /\ (forall op, Membership.mem ts op -> op = .take i) /\
      (rest = [] \/ Exists fun h => Exists fun tl => rest = h :: tl /\ Not (h = .take i)) := by
  induction ops with
  | nil => exact Exists.intro [] (Exists.intro [] (And.intro rfl (And.intro (fun _ h => by simp at h) (Or.inl rfl))))
  | cons x xs ih =>
    by_cases hx : x = .take i
    . match ih with
      | Exists.intro ts (Exists.intro rest (And.intro hxs (And.intro hts hrest))) =>
        refine Exists.intro (x :: ts) (Exists.intro rest (And.intro (by rw [hxs]; rfl) (And.intro ?_ hrest)))
        intro op ho; cases List.mem_cons.mp ho with
        | inl he => rw [he, hx]
        | inr hm => exact hts op hm
    . exact Exists.intro [] (Exists.intro (x :: xs) (And.intro rfl
        (And.intro (fun _ h => by simp at h) (Or.inr (Exists.intro x (Exists.intro xs (And.intro rfl hx)))))))

private theorem noT1T2Prefix_swap2 {tau : LockTranslation 2} (hno : NoT1T2Prefix tau) :
    NoT1T2Prefix tau.swapLocks2 := by
  refine And.intro ?_ ?_
  . intro hex
    match hex with
    | Exists.intro t1s (Exists.intro rest (And.intro ht1 hbang)) =>
      refine hno.2 (Exists.intro (t1s.map swapLockOp2) (Exists.intro (rest.map swapLockOp2)
        (And.intro ?_ ?_)))
      . intro op ho; simp only [List.mem_map] at ho
        match ho with
        | Exists.intro x (And.intro hx heq) => rw [<- heq, ht1 x hx]; rfl
      . have hm := congrArg (List.map swapLockOp2) hbang
        simp only [LockTranslation.swapLocks2, List.map_append, List.map_cons, List.map_nil, List.map_map] at hm
        have hx : forall x : LockOp 2, swapLockOp2 (swapLockOp2 x) = x := by
          intro x; cases x with
          | put j => cases fin2_cases j with | inl h => rw [h]; rfl | inr h => rw [h]; rfl
          | take j => cases fin2_cases j with | inl h => rw [h]; rfl | inr h => rw [h]; rfl
        have hid : List.map (Function.comp swapLockOp2 swapLockOp2) tau.bang = tau.bang := by
          induction tau.bang with
          | nil => rfl
          | cons a as ih => simp only [List.map_cons, Function.comp_apply, hx a, ih]
        rw [hid] at hm; exact hm
  . intro hex
    match hex with
    | Exists.intro t2s (Exists.intro rest (And.intro ht2 hbang)) =>
      refine hno.1 (Exists.intro (t2s.map swapLockOp2) (Exists.intro (rest.map swapLockOp2)
        (And.intro ?_ ?_)))
      . intro op ho; simp only [List.mem_map] at ho
        match ho with
        | Exists.intro x (And.intro hx heq) => rw [<- heq, ht2 x hx]; rfl
      . have hm := congrArg (List.map swapLockOp2) hbang
        simp only [LockTranslation.swapLocks2, List.map_append, List.map_cons, List.map_nil, List.map_map] at hm
        have hx : forall x : LockOp 2, swapLockOp2 (swapLockOp2 x) = x := by
          intro x; cases x with
          | put j => cases fin2_cases j with | inl h => rw [h]; rfl | inr h => rw [h]; rfl
          | take j => cases fin2_cases j with | inl h => rw [h]; rfl | inr h => rw [h]; rfl
        have hid : List.map (Function.comp swapLockOp2 swapLockOp2) tau.bang = tau.bang := by
          induction tau.bang with
          | nil => rfl
          | cons a as ih => simp only [List.map_cons, Function.comp_apply, hx a, ih]
        rw [hid] at hm; exact hm

private theorem prop_5_9_double0_double1 {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) (hno : NoT1T2Prefix tau)
    (hb : HasBlockingPrefix K tau.bang (.double 0))
    (hq : HasBlockingPrefix K tau.ques (.double 1)) : False := by
  match hb with
  | Exists.intro m1 (Exists.intro r1 (Exists.intro b_tail
      (And.intro hdb (And.intro _ (Exists.intro Db hDb))))) =>
    have has_put0 : Exists fun p => Exists fun q => tau.bang = p ++ [.put 0] ++ q :=
      Exists.intro m1 (Exists.intro (r1 ++ [.put 0] ++ b_tail) (by simpa [List.append_assoc] using hdb))
    cases hbang : tau.bang with
    | nil =>
      match hasBlockingPrefix_execOps K tau.bang (.double 0) .zero hb with
      | Exists.intro _ (Exists.intro _ (And.intro hblk _)) =>
        rw [hbang] at hblk; simp [execOps] at hblk
    | cons x xs =>
      cases x with
      | put j =>
        cases fin2_cases j with
        | inl hj0 => subst hj0; exact lem_5_6_no_p1_prefix hf hb hq xs hbang
        | inr hj1 => subst hj1; exact lem_5_4_no_t1star_p2 hf hb hq [] xs (fun _ h => by simp at h) hbang
      | take j =>
        cases fin2_cases j with
        | inl hj0 =>
          subst hj0
          match split_takes_prefix 0 xs with
          | Exists.intro ts (Exists.intro rest (And.intro hxs (And.intro hts hrest))) =>
            have hbeq : tau.bang = [.take 0] ++ ts ++ rest := by
              rw [hbang, hxs]; simp [List.cons_append]
            cases hrest with
            | inl hnil =>
              rw [hnil, List.append_nil] at hbeq
              match has_put0 with
              | Exists.intro p (Exists.intro q hpq) =>
                have hmem : Membership.mem ([.take 0] ++ ts) (.put 0) := by
                  rw [<- hbeq, hpq]; simp
                simp only [List.mem_append, List.mem_singleton] at hmem
                cases hmem with
                | inl h => cases h
                | inr h => have := hts (.put 0) h; cases this
            | inr hex =>
              match hex with
              | Exists.intro h (Exists.intro tl (And.intro hrt hne)) =>
                rw [hrt] at hbeq
                cases h with
                | take k =>
                  cases fin2_cases k with
                  | inl hk0 => exact False.elim (hne (by rw [hk0]))
                  | inr hk1 =>
                    subst hk1
                    exact hno.1 (Exists.intro ts (Exists.intro tl (And.intro hts
                      (by simpa [List.append_assoc] using hbeq))))
                | put k =>
                  cases fin2_cases k with
                  | inl hk0 =>
                    subst hk0
                    exact lem_5_8_no_t1plus_p1 hf hb hq ts tl hts
                      (by simpa [List.append_assoc] using hbeq)
                  | inr hk1 =>
                    subst hk1
                    refine lem_5_4_no_t1star_p2 hf hb hq (.take 0 :: ts) tl (fun o ho => ?_)
                      (by simpa [List.append_assoc] using hbeq)
                    cases List.mem_cons.mp ho with
                    | inl he => exact he
                    | inr hm => exact hts o hm
        | inr hj1 =>
          subst hj1
          match split_takes_prefix 1 xs with
          | Exists.intro ts (Exists.intro rest (And.intro hxs (And.intro hts hrest))) =>
            have hbeq : tau.bang = [.take 1] ++ ts ++ rest := by
              rw [hbang, hxs]; simp [List.cons_append]
            cases hrest with
            | inl hnil =>
              rw [hnil, List.append_nil] at hbeq
              match has_put0 with
              | Exists.intro p (Exists.intro q hpq) =>
                have hmem : Membership.mem ([.take 1] ++ ts) (.put 0) := by
                  rw [<- hbeq, hpq]; simp
                simp only [List.mem_append, List.mem_singleton] at hmem
                cases hmem with
                | inl h => cases h
                | inr h => have := hts (.put 0) h; cases this
            | inr hex =>
              match hex with
              | Exists.intro h (Exists.intro tl (And.intro hrt hne)) =>
                rw [hrt] at hbeq
                cases h with
                | take k =>
                  cases fin2_cases k with
                  | inl hk0 =>
                    subst hk0
                    exact hno.2 (Exists.intro ts (Exists.intro tl (And.intro hts
                      (by simpa [List.append_assoc] using hbeq))))
                  | inr hk1 => exact False.elim (hne (by rw [hk1]))
                | put k =>
                  cases fin2_cases k with
                  | inl hk0 =>
                    subst hk0
                    exact lem_5_7_no_t2plus_p1 hf hb hq ts tl hts
                      (by simpa [List.append_assoc] using hbeq)
                  | inr hk1 =>
                    subst hk1
                    exact lem_5_5_no_t2plus_p2 hf hq ts tl hts
                      (by simpa [List.append_assoc] using hbeq)

/-- Proposition 5.9 (shifted store version): Blocking types `(Pi Pi, Pj Pj)` are impossible
    for a translation satisfying `FlatMustConvAt2 K tau` and `NoT1T2Prefix tau`. -/
theorem prop_5_9_shifted {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) (hno : NoT1T2Prefix tau) (i j : Fin 2)
    (hb : HasBlockingPrefix K tau.bang (.double i))
    (hq : HasBlockingPrefix K tau.ques (.double j)) : False := by
  cases fin2_cases i with
  | inl hi0 =>
    subst hi0
    cases fin2_cases j with
    | inl hj0 => subst hj0; exact prop_5_1_shifted hf 0 hb hq
    | inr hj1 => subst hj1; exact prop_5_9_double0_double1 hf hno hb hq
  | inr hi1 =>
    subst hi1
    cases fin2_cases j with
    | inl hj0 =>
      subst hj0
      exact prop_5_9_double0_double1 (flatMustConv_swap2 hf) (noT1T2Prefix_swap2 hno)
        (by simpa [LockTranslation.swapLocks2, BlockingSubType.swap2, swapFin2]
          using hasBlockingPrefix_swap2 hb)
        (by simpa [LockTranslation.swapLocks2, BlockingSubType.swap2, swapFin2]
          using hasBlockingPrefix_swap2 hq)
    | inr hj1 => subst hj1; exact prop_5_1_shifted hf 1 hb hq


/-! ## Section 4: Lemma 5.11 (Section 5.2) -/

private theorem double0_db_0_true {K Db : Store 2} {m1 r1 : List (LockOp 2)}
    (hno : NoOpOn 0 r1)
    (hDb : execOps K (m1 ++ [.put 0] ++ r1) .zero = ExecRes.done .zero Db) :
    Db 0 = true := by
  have hm' : execOps K (m1 ++ (.put 0 :: r1)) .zero = ExecRes.done .zero Db := by
    simpa [List.append_assoc] using hDb
  match execOps_prefix_done_decomp hm' with
  | Exists.intro D0 (And.intro _ hr) =>
    simp only [execOps] at hr
    have hD0f : D0 0 = false := by
      cases h0 : D0 0
      . rfl
      . rw [h0] at hr; simp only [ite_true] at hr; cases hr
    rw [hD0f] at hr; simp only [Bool.false_eq_true, ite_false] at hr
    rw [execOps_noOpOn_preserves hno hr, Store.set_self]

private theorem lem_5_11_double0_single1 {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hb : HasBlockingPrefix K tau.bang (.double 0))
    (hq : HasBlockingPrefix K tau.ques (.single 1)) : False := by
  have hK1 : K 1 = true := lem_4_5_single_init K tau.ques 1 hq
  match hq with
  | Exists.intro q1 (Exists.intro q2 (And.intro hqeq (And.intro _
      (Exists.intro Dq (And.intro hDq hDq1))))) =>
    have hqlen : (LockOp.put 1 :: q2).length <= tau.ques.length := by
      rw [hqeq]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      rw [Nat.add_assoc, Nat.add_comm 1 q2.length]
      exact Nat.le_add_left _ _
    match hb with
    | Exists.intro m1 (Exists.intro r1 (Exists.intro b_tail
        (And.intro hdb (And.intro hnor1 (Exists.intro Db hDb))))) =>
      have hDb0 := double0_db_0_true hnor1 hDb
      cases splitAtLock 1 (m1 ++ [.put 0] ++ r1) with
      | inl hno1 =>
        have hredQ := redStar_step_prefix_done [LockSubproc.mk tau.bang .succ] [] K Dq q1
          (.put 1 :: q2) .zero (execOps_term_done hDq)
        match hasBlockingPrefix_double_blocks_before (C := Dq) (b_tail := b_tail) .succ hnor1 hDb with
        | Exists.intro bi (Exists.intro rb (Exists.intro Cb (And.intro hblkPre (And.intro hCbbi hblkTail)))) =>
          have hno1' : NoOpOn 1 (m1 ++ [.put 0] ++ r1 ++ [.put 0]) := by
            intro o ho
            cases List.mem_append.mp ho with
            | inl hm => exact hno1 o hm
            | inr hp =>
              simp only [List.mem_singleton] at hp; rw [hp]
              exact And.intro (by decide) (by decide)
          have hCb1 : Cb 1 = true := by
            rw [(execOps_noOpOn_blocked_preserves hno1' hblkPre).1, hDq1]
          have hblkFull : execOps Dq tau.bang .succ = ExecRes.blocked bi (rb ++ b_tail) .succ Cb := by
            rw [hdb]; exact hblkTail
          match redStar_of_execOps_blocked [] [LockSubproc.mk (.put 1 :: q2) .zero]
              Dq Cb tau.bang (rb ++ b_tail) bi .succ hblkFull with
          | And.intro _ hredB =>
            have hstart : RedStar (LockStep 2) (tau.transProc [.send .succ, .recv .zero], K)
                ([LockSubproc.mk tau.bang .succ, LockSubproc.mk (.put 1 :: q2) .zero], Dq) := by
              have h0 : [tau.transSub (.send .succ), tau.transSub (.recv .zero)] =
                  tau.transProc [.send .succ, .recv .zero] := rfl
              rw [<- h0]
              simpa [LockTranslation.transSub, hqeq, List.append_assoc] using hredQ
            refine flat_deadlock_contra hf
              (@isFlatSync_pair (.send .succ) (.recv .zero) trivial trivial)
              (syncMustConv_succ_left .zero) (RedStar.trans hstart hredB) ?_
            intro sub hm; simp only [List.nil_append, List.cons_append, List.mem_cons,
              List.not_mem_nil, or_false] at hm
            cases hm with
            | inl h1 => rw [h1]; exact Or.inr (Exists.intro bi (Exists.intro (rb ++ b_tail) (And.intro rfl hCbbi)))
            | inr h2 => rw [h2]; exact Or.inr (Exists.intro 1 (Exists.intro q2 (And.intro rfl hCb1)))
      | inr hex =>
        match hex with
        | Exists.intro bpre (Exists.intro op1 (Exists.intro mid
            (And.intro hmeq (And.intro hnob hop1)))) =>
          have hDb' : execOps K (bpre ++ (op1 :: mid)) .zero = ExecRes.done .zero Db := by
            rw [hmeq] at hDb; simpa [List.append_assoc] using hDb
          match execOps_prefix_done_decomp hDb' with
          | Exists.intro DKpre (And.intro hKpre hKmid0) =>
            have hop1_tk : op1 = .take 1 := by
              cases hop1 with
              | inr ht => exact ht
              | inl hp =>
                rw [hp] at hKmid0; simp only [execOps] at hKmid0
                have hDK1 : DKpre 1 = true := by rw [execOps_noOpOn_preserves hnob hKpre, hK1]
                rw [hDK1] at hKmid0; simp only [ite_true] at hKmid0; cases hKmid0
            rw [hop1_tk] at hmeq hKmid0
            simp only [execOps] at hKmid0
            have hpush_any : forall c0 c1 : Bool,
                Exists fun restB => Exists fun c1' =>
                  RedStar (LockStep 2) ([LockSubproc.mk tau.bang .succ], store2 c0 c1)
                    ([LockSubproc.mk (.put 0 :: restB) .succ], store2 true c1') := by
              intro c0 c1
              match hasBlockingPrefix_double_blocks_before (C := store2 c0 c1) (b_tail := b_tail)
                  .succ hnor1 hDb with
              | Exists.intro bi (Exists.intro rb (Exists.intro Cb
                  (And.intro hblkPre (And.intro hCbbi hblkTail)))) =>
                have hbi0 : bi = 0 := by
                  cases fin2_cases bi with
                  | inl h0 => exact h0
                  | inr h1 =>
                    exfalso
                    rw [h1] at hblkPre
                    cases execOps_total (store2 c0 c1) bpre .succ with
                    | inr hex2 =>
                      match hex2 with
                      | Exists.intro bi2 (Exists.intro rb2 (Exists.intro Cb2 hbp2)) =>
                        have hne1 := (execOps_noOpOn_blocked_preserves hnob hbp2).2
                        have hpre_eq : m1 ++ [.put 0] ++ r1 ++ [.put 0] =
                            bpre ++ (.take 1 :: (mid ++ [.put 0])) := by
                          rw [hmeq]; simp [List.append_assoc]
                        have hba := execOps_blocked_append (suf := .take 1 :: (mid ++ [.put 0])) hbp2
                        rw [hpre_eq, hba, ExecRes.blocked.injEq] at hblkPre
                        exact hne1 hblkPre.1
                    | inl hexDC =>
                      match hexDC with
                      | Exists.intro DC hDC =>
                        have heqm := execOps_no_block_other_of_done (i := 1)
                          (S1 := Store.set DC 1 false) (S2 := Store.set DKpre 1 false)
                          (by rw [Store.set_self, Store.set_self])
                          (execOps_term_done (t2 := .succ) hKmid0)
                        have hpre_eq : m1 ++ [.put 0] ++ r1 ++ [.put 0] =
                            bpre ++ [.take 1] ++ (mid ++ [.put 0]) := by
                          rw [hmeq]; simp [List.append_assoc]
                        have hprefC := execOps_append (store2 c0 c1) DC bpre
                          (.take 1 :: (mid ++ [.put 0])) .succ hDC
                        simp only [execOps] at hprefC
                        cases heqm with
                        | inr hex3 =>
                          match hex3 with
                          | Exists.intro bi3 (Exists.intro rb3 (Exists.intro Cb3
                              (And.intro hm3 (And.intro hne3 _)))) =>
                            have hma := execOps_blocked_append (suf := [.put 0]) hm3
                            rw [hpre_eq] at hblkPre
                            have heq2 : execOps (store2 c0 c1)
                                (bpre ++ [.take 1] ++ (mid ++ [.put 0])) .succ =
                                ExecRes.blocked bi3 (rb3 ++ [.put 0]) .succ Cb3 := by
                              simpa [List.append_assoc, hprefC] using hma
                            rw [heq2, ExecRes.blocked.injEq] at hblkPre
                            exact hne3 hblkPre.1
                        | inl hexDM =>
                          match hexDM with
                          | Exists.intro DM (And.intro hDM _) =>
                            have hfull1 : execOps (store2 c0 c1) (m1 ++ [.put 0] ++ r1) .succ =
                                ExecRes.done .succ DM := by
                              rw [hmeq]
                              have h1a := execOps_append (store2 c0 c1) DC bpre (.take 1 :: mid) .succ hDC
                              simp only [execOps, hDM] at h1a
                              simpa [List.append_assoc] using h1a
                            have hmem0 : Membership.mem (m1 ++ [.put 0] ++ r1) (.put 0) \/
                                Membership.mem (m1 ++ [.put 0] ++ r1) (.take 0) := Or.inl (by simp)
                            have hDM0 : DM 0 = true := by
                              rw [execOps_done_eq_of_mem hfull1 hDb hmem0, hDb0]
                            have hlast : execOps (store2 c0 c1)
                                ((m1 ++ [.put 0] ++ r1) ++ [.put 0]) .succ =
                                ExecRes.blocked 0 [] .succ DM := by
                              rw [execOps_append _ DM _ [.put 0] .succ hfull1]
                              simp [execOps, hDM0]
                            have heq' : execOps (store2 c0 c1)
                                (m1 ++ [.put 0] ++ r1 ++ [.put 0]) .succ =
                                ExecRes.blocked 0 [] .succ DM := by
                              simpa [List.append_assoc] using hlast
                            rw [heq', ExecRes.blocked.injEq] at hblkPre
                            cases hblkPre.1
                rw [hbi0] at hblkTail hCbbi
                have hblkFull : execOps (store2 c0 c1) tau.bang .succ =
                    ExecRes.blocked 0 (rb ++ b_tail) .succ Cb := by
                  rw [hdb]; exact hblkTail
                have hCbeq : Cb = store2 true (Cb 1) := by
                  funext j; cases fin2_cases j with
                  | inl hj0 => rw [hj0, hCbbi]; rfl
                  | inr hj1 => rw [hj1]; rfl
                rw [hCbeq] at hblkFull
                exact Exists.intro (rb ++ b_tail) (Exists.intro (Cb 1)
                  (redStar_of_execOps_blocked [] [] (store2 c0 c1) (store2 true (Cb 1))
                    tau.bang (rb ++ b_tail) 0 .succ hblkFull).2)
            let n := tau.ques.length
            have hinitQ : RedStar (LockStep 2)
                (tau.transProc (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]), K)
                (List.replicate (n + 1) (LockSubproc.mk tau.bang .succ) ++
                  [LockSubproc.mk (.put 1 :: q2) .zero], Dq) := by
              rw [transProc_rep_sendSucc_recvZero]
              have hs := redStar_step_prefix_done
                (List.replicate (n + 1) (LockSubproc.mk tau.bang .succ)) [] K Dq q1
                (.put 1 :: q2) .zero (execOps_term_done hDq)
              simpa [hqeq, List.append_assoc] using hs
            match hpush_any (Dq 0) (Dq 1) with
            | Exists.intro rest0 (Exists.intro c1' hstep0) =>
              rw [<- store2_eta Dq] at hstep0
              have hpushF := lockRedStar_frame_right
                (List.replicate n (LockSubproc.mk tau.bang .succ) ++
                  [LockSubproc.mk (.put 1 :: q2) .zero]) hstep0
              have hrep : List.replicate (n + 1) (LockSubproc.mk tau.bang .succ) =
                  [LockSubproc.mk tau.bang .succ] ++
                  List.replicate n (LockSubproc.mk tau.bang .succ) := rfl
              rw [hrep] at hinitQ
              have hafter0 : RedStar (LockStep 2)
                  (tau.transProc (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]), K)
                  ([LockSubproc.mk (.put 0 :: rest0) .succ] ++
                    List.replicate n (LockSubproc.mk tau.bang .succ) ++
                    [LockSubproc.mk (.put 1 :: q2) .zero], store2 true c1') :=
                RedStar.trans hinitQ (by simpa [List.append_assoc] using hpushF)
              exact put0_remQ_loop hf n tau.bang
                (fun c1 => hpush_any false c1) (Or.inr hpush_any) (.put 1 :: q2)
                [LockSubproc.mk (.put 0 :: rest0) .succ] n c1'
                (fun u hu => by simp at hu; rw [hu]; exact Exists.intro rest0 rfl)
                hqlen hafter0

/-- Lemma 5.11 (shifted store version, `(Pi Pi, Pj)`): Blocking types `(P1 P1, P2)` and
    `(P2 P2, P1)` are impossible under `FlatMustConvAt2 K tau`. -/
theorem lem_5_11_double_single_shifted {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) (i j : Fin 2) (hne : Not (i = j))
    (hb : HasBlockingPrefix K tau.bang (.double i))
    (hq : HasBlockingPrefix K tau.ques (.single j)) : False := by
  cases fin2_cases i with
  | inl hi0 =>
    subst hi0
    cases fin2_cases j with
    | inl hj0 => exact False.elim (hne hj0.symm)
    | inr hj1 => subst hj1; exact lem_5_11_double0_single1 hf hb hq
  | inr hi1 =>
    subst hi1
    cases fin2_cases j with
    | inl hj0 =>
      subst hj0
      exact lem_5_11_double0_single1 (flatMustConv_swap2 hf)
        (by simpa [LockTranslation.swapLocks2, BlockingSubType.swap2, swapFin2]
          using hasBlockingPrefix_swap2 hb)
        (by simpa [LockTranslation.swapLocks2, BlockingSubType.swap2, swapFin2]
          using hasBlockingPrefix_swap2 hq)
    | inr hj1 => exact False.elim (hne hj1.symm)

/-- Lemma 5.11 (shifted store version, `(Pi, Pj Pj)`): Blocking types `(P1, P2 P2)` and
    `(P2, P1 P1)` are impossible under `FlatMustConvAt2 K tau`. -/
theorem lem_5_11_single_double_shifted {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) (i j : Fin 2) (hne : Not (i = j))
    (hb : HasBlockingPrefix K tau.bang (.single i))
    (hq : HasBlockingPrefix K tau.ques (.double j)) : False :=
  lem_5_11_double_single_shifted (flatMustConv_flip hf) j i (fun e => hne e.symm) hq hb


/-! ## Section 5: Lemma 5.12 and Proposition 5.13 (Section 5.3, Appendix C) -/

/-- Lemma 5.12: For `k = 2` and blocking type `(P1, P2)`, the store must be `(true, true)`
    and `tau(!)`, `tau(?)` have prefixes `{P2, T2}* P1` and `{P1, T1}* P2`. -/
theorem lem_5_12_single_diff_init {K : Store 2} {tau : LockTranslation 2}
    (hb : HasBlockingPrefix K tau.bang (.single 0))
    (hq : HasBlockingPrefix K tau.ques (.single 1)) :
    K = store2 true true /\
    (Exists fun b1 => Exists fun b2 => tau.bang = b1 ++ [.put 0] ++ b2 /\ NoOpOn 0 b1) /\
    (Exists fun q1 => Exists fun q2 => tau.ques = q1 ++ [.put 1] ++ q2 /\ NoOpOn 1 q1) := by
  have h0 : K 0 = true := lem_4_5_single_init K tau.bang 0 hb
  have h1 : K 1 = true := lem_4_5_single_init K tau.ques 1 hq
  refine And.intro (by rw [store2_eta K, h0, h1]) (And.intro ?_ ?_)
  . match hb with
    | Exists.intro r1 (Exists.intro r2 (And.intro heq (And.intro hno _))) =>
      exact Exists.intro r1 (Exists.intro r2 (And.intro heq hno))
  . match hq with
    | Exists.intro r1 (Exists.intro r2 (And.intro heq (And.intro hno _))) =>
      exact Exists.intro r1 (Exists.intro r2 (And.intro heq hno))

private def countPuts (ops : List (LockOp 2)) : Nat :=
  match ops with
  | [] => 0
  | .put _ :: xs => countPuts xs + 1
  | .take _ :: xs => countPuts xs

private def endsInPutBool (ops : List (LockOp 2)) : Bool :=
  match ops with
  | [] => false
  | [.put _] => true
  | [.take _] => false
  | _ :: xs => endsInPutBool xs

private def endsInPut (ops : List (LockOp 2)) : Prop :=
  Exists fun pre => Exists fun i => ops = pre ++ [.put i]

private def Flushed (ops : List (LockOp 2)) : Prop :=
  ops = [] \/ Exists fun i => Exists fun rest => ops = .put i :: rest

private def IsPutBlocked (C : Store 2) (ops : List (LockOp 2)) : Prop :=
  ops = [] \/ Exists fun i => Exists fun rest => ops = .put i :: rest /\ C i = true

private theorem endsInPutBool_iff (ops : List (LockOp 2)) :
    endsInPutBool ops = true <-> endsInPut ops := by
  induction ops with
  | nil =>
    constructor
    . intro h; cases h
    . intro h; match h with | Exists.intro p (Exists.intro i he) => cases p <;> simp at he
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | put i =>
        constructor
        . intro _; exact Exists.intro [] (Exists.intro i rfl)
        . intro _; rfl
      | take i =>
        constructor
        . intro h; cases h
        . intro h; match h with
          | Exists.intro p (Exists.intro j he) =>
            cases p with
            | nil => cases he
            | cons a as => simp at he
    | cons y ys =>
      simp only [endsInPutBool]
      constructor
      . intro h
        match ih.mp h with
        | Exists.intro p (Exists.intro i he) =>
          exact Exists.intro (x :: p) (Exists.intro i (by rw [he]; rfl))
      . intro h
        match h with
        | Exists.intro p (Exists.intro i he) =>
          cases p with
          | nil => simp at he
          | cons a as =>
            simp only [List.cons_append, List.cons.injEq] at he
            exact ih.mpr (Exists.intro as (Exists.intro i he.2))

private theorem endsInPut_tail {x : LockOp 2} {xs : List (LockOp 2)}
    (h : endsInPut (x :: xs)) (hne : Not (xs = [])) : endsInPut xs := by
  match h with
  | Exists.intro p (Exists.intro i he) =>
    cases p with
    | nil => simp only [List.nil_append, List.cons.injEq] at he; exact False.elim (hne he.2)
    | cons a as =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact Exists.intro as (Exists.intro i he.2)

private theorem endsInPut_countPuts_one {q : List (LockOp 2)}
    (hfl : Flushed q) (hend : endsInPut q) (hcp : countPuts q = 1) :
    Exists fun j => q = [.put j] := by
  cases hfl with
  | inl hnil => match hend with | Exists.intro p (Exists.intro i he) => rw [hnil] at he; cases p <;> simp at he
  | inr hex =>
    match hex with
    | Exists.intro j (Exists.intro rest hqeq) =>
      rw [hqeq] at hcp hend
      simp only [countPuts] at hcp
      have h0 : countPuts rest = 0 := Nat.add_right_cancel hcp
      cases rest with
      | nil => exact Exists.intro j hqeq
      | cons y ys =>
        exfalso
        have htail := endsInPut_tail hend (fun h => by cases h)
        match htail with
        | Exists.intro p (Exists.intro k he) =>
          have hcount_app : forall a b : List (LockOp 2), countPuts (a ++ b) = countPuts a + countPuts b := by
            intro a b; induction a with
            | nil => simp [countPuts]
            | cons z zs ih =>
              cases z with
              | put _ => simp only [List.cons_append, countPuts, ih]; exact Nat.add_right_comm _ _ _
              | take _ => simp only [List.cons_append, countPuts, ih]
          rw [he, hcount_app] at h0
          simp only [countPuts] at h0
          have : countPuts p + 1 = 0 := h0
          cases this

private theorem list_last_eq {alpha : Type} {a1 a2 : List alpha} {x1 x2 : alpha}
    (heq : a1 ++ [x1] = a2 ++ [x2]) : x1 = x2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil => simp at heq; exact heq
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      cases bs <;> simp at heq
  | cons a as ih =>
    cases a2 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      cases as <;> simp at heq
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact ih heq.2

private theorem list_last_eq_of_suffix {alpha : Type} {tq a1 a2 : List alpha} {x1 x2 : alpha}
    (h1 : tq = a1 ++ [x1]) (h2 : tq = a2 ++ [x2]) : x1 = x2 :=
  list_last_eq (h1.symm.trans h2)

private theorem endsInPut_suffix_unique {tq a1 a2 q1 q2 : List (LockOp 2)}
    (hq1 : tq = a1 ++ q1) (hq2 : tq = a2 ++ q2)
    (hfl1 : Flushed q1) (hfl2 : Flushed q2)
    (he1 : endsInPut q1) (he2 : endsInPut q2)
    (hc1 : countPuts q1 = 1) (hc2 : countPuts q2 = 1) : q1 = q2 := by
  match endsInPut_countPuts_one hfl1 he1 hc1, endsInPut_countPuts_one hfl2 he2 hc2 with
  | Exists.intro j1 h1, Exists.intro j2 h2 =>
    rw [h1] at hq1; rw [h2] at hq2
    rw [list_last_eq_of_suffix hq1 hq2] at h1
    rw [h1, h2]

private structure Raw4 : Type where
  q0 : List (LockOp 2)
  q1 : List (LockOp 2)
  q2 : List (LockOp 2)
  q3 : List (LockOp 2)
  store : Store 2

private def Raw4.toProc (r : Raw4) (t0 t1 t2 t3 : Terminal) : LockProc 2 :=
  [LockSubproc.mk r.q0 t0, LockSubproc.mk r.q1 t1, LockSubproc.mk r.q2 t2, LockSubproc.mk r.q3 t3]

private inductive RawStep4 : ARS Raw4 where
  | put0 (i : Fin 2) (rest q1 q2 q3 : List (LockOp 2)) (C : Store 2) (h : C i = false) :
      RawStep4 (Raw4.mk (.put i :: rest) q1 q2 q3 C) (Raw4.mk rest q1 q2 q3 (Store.set C i true))
  | take0 (i : Fin 2) (rest q1 q2 q3 : List (LockOp 2)) (C : Store 2) :
      RawStep4 (Raw4.mk (.take i :: rest) q1 q2 q3 C) (Raw4.mk rest q1 q2 q3 (Store.set C i false))
  | put1 (q0 : List (LockOp 2)) (i : Fin 2) (rest q2 q3 : List (LockOp 2)) (C : Store 2) (h : C i = false) :
      RawStep4 (Raw4.mk q0 (.put i :: rest) q2 q3 C) (Raw4.mk q0 rest q2 q3 (Store.set C i true))
  | take1 (q0 : List (LockOp 2)) (i : Fin 2) (rest q2 q3 : List (LockOp 2)) (C : Store 2) :
      RawStep4 (Raw4.mk q0 (.take i :: rest) q2 q3 C) (Raw4.mk q0 rest q2 q3 (Store.set C i false))
  | put2 (q0 q1 : List (LockOp 2)) (i : Fin 2) (rest q3 : List (LockOp 2)) (C : Store 2) (h : C i = false) :
      RawStep4 (Raw4.mk q0 q1 (.put i :: rest) q3 C) (Raw4.mk q0 q1 rest q3 (Store.set C i true))
  | take2 (q0 q1 : List (LockOp 2)) (i : Fin 2) (rest q3 : List (LockOp 2)) (C : Store 2) :
      RawStep4 (Raw4.mk q0 q1 (.take i :: rest) q3 C) (Raw4.mk q0 q1 rest q3 (Store.set C i false))
  | put3 (q0 q1 q2 : List (LockOp 2)) (i : Fin 2) (rest : List (LockOp 2)) (C : Store 2) (h : C i = false) :
      RawStep4 (Raw4.mk q0 q1 q2 (.put i :: rest) C) (Raw4.mk q0 q1 q2 rest (Store.set C i true))
  | take3 (q0 q1 q2 : List (LockOp 2)) (i : Fin 2) (rest : List (LockOp 2)) (C : Store 2) :
      RawStep4 (Raw4.mk q0 q1 q2 (.take i :: rest) C) (Raw4.mk q0 q1 q2 rest (Store.set C i false))

private theorem raw4Step_lift {r1 r2 : Raw4} (t0 t1 t2 t3 : Terminal) (h : RawStep4 r1 r2) :
    LockStep 2 (r1.toProc t0 t1 t2 t3, r1.store) (r2.toProc t0 t1 t2 t3, r2.store) := by
  cases h with
  | put0 i rest q1 q2 q3 C hC =>
    exact LockStep.putStep [] [LockSubproc.mk q1 t1, LockSubproc.mk q2 t2, LockSubproc.mk q3 t3] i rest t0 C hC
  | take0 i rest q1 q2 q3 C =>
    exact LockStep.takeStep [] [LockSubproc.mk q1 t1, LockSubproc.mk q2 t2, LockSubproc.mk q3 t3] i rest t0 C
  | put1 q0 i rest q2 q3 C hC =>
    exact LockStep.putStep [LockSubproc.mk q0 t0] [LockSubproc.mk q2 t2, LockSubproc.mk q3 t3] i rest t1 C hC
  | take1 q0 i rest q2 q3 C =>
    exact LockStep.takeStep [LockSubproc.mk q0 t0] [LockSubproc.mk q2 t2, LockSubproc.mk q3 t3] i rest t1 C
  | put2 q0 q1 i rest q3 C hC =>
    exact LockStep.putStep [LockSubproc.mk q0 t0, LockSubproc.mk q1 t1] [LockSubproc.mk q3 t3] i rest t2 C hC
  | take2 q0 q1 i rest q3 C =>
    exact LockStep.takeStep [LockSubproc.mk q0 t0, LockSubproc.mk q1 t1] [LockSubproc.mk q3 t3] i rest t2 C
  | put3 q0 q1 q2 i rest C hC =>
    exact LockStep.putStep [LockSubproc.mk q0 t0, LockSubproc.mk q1 t1, LockSubproc.mk q2 t2] [] i rest t3 C hC
  | take3 q0 q1 q2 i rest C =>
    exact LockStep.takeStep [LockSubproc.mk q0 t0, LockSubproc.mk q1 t1, LockSubproc.mk q2 t2] [] i rest t3 C

private theorem raw4RedStar_lift {r1 r2 : Raw4} (t0 t1 t2 t3 : Terminal) (h : RedStar RawStep4 r1 r2) :
    RedStar (LockStep 2) (r1.toProc t0 t1 t2 t3, r1.store) (r2.toProc t0 t1 t2 t3, r2.store) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih => exact RedStar.tail ih (raw4Step_lift t0 t1 t2 t3 hs)

private def flushTakeSeq (C : Store 2) (ops : List (LockOp 2)) :
    Prod (List (LockOp 2)) (Prod (List (LockOp 2)) (Store 2)) :=
  match ops with
  | .take i :: rest =>
    let res := flushTakeSeq (Store.set C i false) rest
    (.take i :: res.1, res.2)
  | _ => ([], (ops, C))

private theorem flushTakeSeq_spec (C : Store 2) (ops : List (LockOp 2)) :
    let res := flushTakeSeq C ops
    ops = res.1 ++ res.2.1 /\ Flushed res.2.1 /\ countPuts res.2.1 = countPuts ops /\
    res.2.1.length <= ops.length /\ (endsInPut ops -> Not (res.2.1 = []) -> endsInPut res.2.1) := by
  induction ops generalizing C with
  | nil =>
    refine And.intro rfl (And.intro (Or.inl rfl) (And.intro rfl (And.intro (Nat.le_refl _) ?_)))
    intro _ h; exact False.elim (h rfl)
  | cons x xs ih =>
    cases x with
    | put i =>
      refine And.intro rfl (And.intro (Or.inr (Exists.intro i (Exists.intro xs rfl)))
        (And.intro rfl (And.intro (Nat.le_refl _) (fun h _ => h))))
    | take i =>
      match ih (Store.set C i false) with
      | And.intro heq (And.intro hfl (And.intro hcp (And.intro hlen hend))) =>
        refine And.intro ?_ (And.intro hfl (And.intro hcp
          (And.intro (Nat.le_trans hlen (Nat.le_succ _)) (fun h hne => ?_))))
        . change .take i :: xs = (.take i :: (flushTakeSeq (Store.set C i false) xs).1) ++
            (flushTakeSeq (Store.set C i false) xs).2.1
          rw [List.cons_append, <- heq]
        . exact hend (endsInPut_tail h (fun hxs => by
            change Not ((flushTakeSeq (Store.set C i false) xs).2.1 = []) at hne
            rw [hxs] at hne; exact hne rfl)) hne

private theorem raw4_flush0 (r : Raw4) : RedStar RawStep4 r
    (Raw4.mk (flushTakeSeq r.store r.q0).2.1 r.q1 r.q2 r.q3 (flushTakeSeq r.store r.q0).2.2) := by
  cases r with
  | mk q0 q1 q2 q3 C =>
    induction q0 generalizing C with
    | nil => exact RedStar.refl _
    | cons x xs ih =>
      cases x with
      | put _ => exact RedStar.refl _
      | take i => exact RedStar.head (.take0 i xs q1 q2 q3 C) (ih _)

private theorem raw4_flush1 (r : Raw4) : RedStar RawStep4 r
    (Raw4.mk r.q0 (flushTakeSeq r.store r.q1).2.1 r.q2 r.q3 (flushTakeSeq r.store r.q1).2.2) := by
  cases r with
  | mk q0 q1 q2 q3 C =>
    induction q1 generalizing C with
    | nil => exact RedStar.refl _
    | cons x xs ih =>
      cases x with
      | put _ => exact RedStar.refl _
      | take i => exact RedStar.head (.take1 q0 i xs q2 q3 C) (ih _)

private theorem raw4_flush2 (r : Raw4) : RedStar RawStep4 r
    (Raw4.mk r.q0 r.q1 (flushTakeSeq r.store r.q2).2.1 r.q3 (flushTakeSeq r.store r.q2).2.2) := by
  cases r with
  | mk q0 q1 q2 q3 C =>
    induction q2 generalizing C with
    | nil => exact RedStar.refl _
    | cons x xs ih =>
      cases x with
      | put _ => exact RedStar.refl _
      | take i => exact RedStar.head (.take2 q0 q1 i xs q3 C) (ih _)

private theorem raw4_flush3 (r : Raw4) : RedStar RawStep4 r
    (Raw4.mk r.q0 r.q1 r.q2 (flushTakeSeq r.store r.q3).2.1 (flushTakeSeq r.store r.q3).2.2) := by
  cases r with
  | mk q0 q1 q2 q3 C =>
    induction q3 generalizing C with
    | nil => exact RedStar.refl _
    | cons x xs ih =>
      cases x with
      | put _ => exact RedStar.refl _
      | take i => exact RedStar.head (.take3 q0 q1 q2 i xs C) (ih _)

private theorem flushTakeSeq_flushed {C : Store 2} {q : List (LockOp 2)} (h : Flushed q) :
    (flushTakeSeq C q).2.1 = q /\ (flushTakeSeq C q).2.2 = C := by
  cases h with
  | inl hn => rw [hn]; exact And.intro rfl rfl
  | inr hex => match hex with | Exists.intro _ (Exists.intro _ hq) => rw [hq]; exact And.intro rfl rfl

private def scoreNat (C : Store 2) (q : List (LockOp 2)) : Nat :=
  match q with
  | .put i :: _ => if C i then 0 else 2 * countPuts q + (if endsInPutBool q then 0 else 1)
  | _ => 0

private theorem scoreNat_pos {C : Store 2} {q : List (LockOp 2)} (h : 0 < scoreNat C q) :
    Exists fun i => Exists fun rest => q = .put i :: rest /\ C i = false := by
  cases q with
  | nil => simp [scoreNat] at h
  | cons x xs =>
    cases x with
    | take _ => simp [scoreNat] at h
    | put i =>
      simp only [scoreNat] at h
      cases hci : C i
      . exact Exists.intro i (Exists.intro xs (And.intro rfl hci))
      . rw [hci] at h; simp only [ite_true] at h; cases h

private theorem scoreNat_zero_of_flushed {C : Store 2} {q : List (LockOp 2)}
    (hfl : Flushed q) (hz : scoreNat C q = 0) : IsPutBlocked C q := by
  cases hfl with
  | inl hn => exact Or.inl hn
  | inr hex =>
    match hex with
    | Exists.intro i (Exists.intro rest hq) =>
      rw [hq] at hz; simp only [scoreNat] at hz
      cases hci : C i
      . rw [hci] at hz; simp only [Bool.false_eq_true, ite_false] at hz
        simp only [countPuts] at hz
        have hgt : 0 < 2 * (countPuts rest + 1) + (if endsInPutBool (.put i :: rest) then 0 else 1) :=
          Nat.add_pos_left (Nat.mul_pos (by decide) (Nat.succ_pos _)) _
        rw [hz] at hgt; cases hgt
      . exact Or.inr (Exists.intro i (Exists.intro rest (And.intro hq hci)))

private theorem scoreNat_le2_imp {C : Store 2} {q : List (LockOp 2)}
    (hpos : 0 < scoreNat C q) (hle : scoreNat C q <= 2) : countPuts q = 1 /\ endsInPut q := by
  match scoreNat_pos hpos with
  | Exists.intro i (Exists.intro rest (And.intro hq hci)) =>
    rw [hq] at hle; rw [hq]
    simp only [scoreNat, hci, Bool.false_eq_true, ite_false, countPuts] at hle
    simp only [countPuts]
    have hc0 : countPuts rest = 0 := by
      cases hc : countPuts rest with
      | zero => rfl
      | succ m =>
        exfalso
        have hbig : 4 <= 2 * (m + 1 + 1) + (if endsInPutBool (.put i :: rest) then 0 else 1) := by
          refine Nat.le_trans ?_ (Nat.le_add_right _ _)
          exact Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)))
        rw [hc] at hle
        exact Nat.not_le_of_gt (by decide : 2 < 4) (Nat.le_trans hbig hle)
    have hb : endsInPutBool (.put i :: rest) = true := by
      cases heb : endsInPutBool (.put i :: rest)
      . rw [hc0, heb] at hle; simp at hle
      . rfl
    exact And.intro (by rw [hc0]) ((endsInPutBool_iff _).mp hb)

private theorem scoreNat_zero_of_ge2_le2 {C : Store 2} {q : List (LockOp 2)}
    (hge : 2 <= countPuts q) (hle : scoreNat C q <= 2) : scoreNat C q = 0 := by
  cases h : scoreNat C q with
  | zero => rfl
  | succ k =>
    exfalso
    have h1 := (scoreNat_le2_imp (by rw [h]; exact Nat.succ_pos k) hle).1
    rw [h1] at hge; cases (Nat.not_le_of_gt (by decide : 1 < 2) hge)

private def AllBlocked4 (r : Raw4) : Prop :=
  IsPutBlocked r.store r.q0 /\ IsPutBlocked r.store r.q1 /\
  IsPutBlocked r.store r.q2 /\ IsPutBlocked r.store r.q3

private theorem blocked_store2_tt {q : List (LockOp 2)} (hfl : Flushed q) :
    IsPutBlocked (store2 true true) q := by
  cases hfl with
  | inl hn => exact Or.inl hn
  | inr hex =>
    match hex with
    | Exists.intro i (Exists.intro rest hq) =>
      refine Or.inr (Exists.intro i (Exists.intro rest (And.intro hq ?_)))
      cases fin2_cases i with | inl h0 => rw [h0]; rfl | inr h1 => rw [h1]; rfl

private theorem set_store_ne_tt {C : Store 2} {j k : Fin 2}
    (hCj : C j = true) (hCk : C k = false) : Store.set C k true = store2 true true := by
  have hkj : Not (k = j) := fun he => by rw [he, hCj] at hCk; cases hCk
  funext x; cases fin2_cases x with
  | inl hx0 => cases fin2_cases k with
    | inl hk0 => rw [hx0, hk0, Store.set_self]; rfl
    | inr hk1 => cases fin2_cases j with
      | inl hj0 => rw [hj0] at hCj; rw [hx0, hk1, Store.set_ne C (by decide) true, hCj]; rfl
      | inr hj1 => exact False.elim (hkj (hk1.trans hj1.symm))
  | inr hx1 => cases fin2_cases k with
    | inr hk1 => rw [hx1, hk1, Store.set_self]; rfl
    | inl hk0 => cases fin2_cases j with
      | inr hj1 => rw [hj1] at hCj; rw [hx1, hk0, Store.set_ne C (by decide) true, hCj]; rfl
      | inl hj0 => exact False.elim (hkj (hk0.trans hj0.symm))

private theorem raw4_close_one_put {q0 q1 qother : List (LockOp 2)} {C : Store 2} {j : Fin 2}
    (hCj : C j = false) (hfl0 : Flushed q0) (hfl1 : Flushed q1) (hflO : Flushed qother)
    (hblkO : qother = [.put j] \/ Exists fun i => Exists fun rest => qother = .put i :: rest /\ C i = true)
    (hs0 : scoreNat C q0 <= 2) (hs1 : scoreNat C q1 <= 2) :
    Exists fun q0' => Exists fun q1' => Exists fun C' =>
      RedStar RawStep4 (Raw4.mk q0 q1 [] qother (Store.set C j true)) (Raw4.mk q0' q1' [] qother C') /\
      AllBlocked4 (Raw4.mk q0' q1' [] qother C') := by
  let C1 := Store.set C j true
  have hC1j : C1 j = true := Store.set_self C j true
  have hbo1 : IsPutBlocked C1 qother := by
    cases hblkO with
    | inl hqj => exact Or.inr (Exists.intro j (Exists.intro [] (And.intro hqj hC1j)))
    | inr hex => match hex with
      | Exists.intro i (Exists.intro rest (And.intro hqo hCi)) =>
        have hne : Not (i = j) := fun hij => by rw [hij, hCj] at hCi; cases hCi
        have hC1i : C1 i = true := by change (Store.set C j true) i = true; rw [Store.set_ne C hne true]; exact hCi
        exact Or.inr (Exists.intro i (Exists.intro rest (And.intro hqo hC1i)))
  have hscore_le : forall q, Flushed q -> scoreNat C1 q <= scoreNat C q := by
    intro q hfl; cases hfl with
    | inl hn => rw [hn]; exact Nat.le_refl 0
    | inr hex => match hex with
      | Exists.intro i (Exists.intro rest hq) =>
        rw [hq]; simp only [scoreNat]
        by_cases hij : i = j
        . rw [hij, hC1j, hCj]; simp only [ite_true, Bool.false_eq_true, ite_false]; exact Nat.zero_le _
        . have heq1 : C1 i = C i := by change (Store.set C j true) i = C i; exact Store.set_ne C hij true
          rw [heq1]; cases C i <;> exact Nat.le_refl _
  by_cases h0 : 0 < scoreNat C1 q0
  . match scoreNat_le2_imp h0 (Nat.le_trans (hscore_le q0 hfl0) hs0), scoreNat_pos h0 with
    | And.intro hcp0 hend0, Exists.intro k' (Exists.intro _ (And.intro hqk' hC1k)) =>
      match endsInPut_countPuts_one hfl0 hend0 hcp0 with
      | Exists.intro k hqk =>
        rw [hqk, List.cons.injEq] at hqk'
        have hC1kt : C1 k = false := by cases hqk'.1; exact hC1k
        have hstep := RawStep4.put0 k [] q1 [] qother C1 hC1kt
        rw [<- hqk, set_store_ne_tt hC1j hC1kt] at hstep
        exact Exists.intro [] (Exists.intro q1 (Exists.intro (store2 true true)
          (And.intro (RedStar.head hstep (RedStar.refl _)) (And.intro (Or.inl rfl)
            (And.intro (blocked_store2_tt hfl1) (And.intro (Or.inl rfl) (blocked_store2_tt hflO)))))))
  . have hz0 : scoreNat C1 q0 = 0 := Nat.eq_zero_of_not_pos h0
    by_cases h1 : 0 < scoreNat C1 q1
    . match scoreNat_le2_imp h1 (Nat.le_trans (hscore_le q1 hfl1) hs1), scoreNat_pos h1 with
      | And.intro hcp1 hend1, Exists.intro k' (Exists.intro _ (And.intro hqk' hC1k)) =>
        match endsInPut_countPuts_one hfl1 hend1 hcp1 with
        | Exists.intro k hqk =>
          rw [hqk, List.cons.injEq] at hqk'
          have hC1kt : C1 k = false := by cases hqk'.1; exact hC1k
          have hstep := RawStep4.put1 q0 k [] [] qother C1 hC1kt
          rw [<- hqk, set_store_ne_tt hC1j hC1kt] at hstep
          exact Exists.intro q0 (Exists.intro [] (Exists.intro (store2 true true)
            (And.intro (RedStar.head hstep (RedStar.refl _)) (And.intro (blocked_store2_tt hfl0)
              (And.intro (Or.inl rfl) (And.intro (Or.inl rfl) (blocked_store2_tt hflO)))))))
    . have hz1 : scoreNat C1 q1 = 0 := Nat.eq_zero_of_not_pos h1
      exact Exists.intro q0 (Exists.intro q1 (Exists.intro C1 (And.intro (RedStar.refl (Raw4.mk q0 q1 [] qother C1))
        (And.intro (scoreNat_zero_of_flushed hfl0 hz0)
          (And.intro (scoreNat_zero_of_flushed hfl1 hz1) (And.intro (Or.inl rfl) hbo1))))))

private theorem raw4_swap23_step {r1 r2 : Raw4} (h : RawStep4 r1 r2) :
    RawStep4 (Raw4.mk r1.q0 r1.q1 r1.q3 r1.q2 r1.store)
      (Raw4.mk r2.q0 r2.q1 r2.q3 r2.q2 r2.store) := by
  cases h with
  | put0 i r q1 q2 q3 C hC => exact .put0 i r q1 q3 q2 C hC
  | take0 i r q1 q2 q3 C => exact .take0 i r q1 q3 q2 C
  | put1 q0 i r q2 q3 C hC => exact .put1 q0 i r q3 q2 C hC
  | take1 q0 i r q2 q3 C => exact .take1 q0 i r q3 q2 C
  | put2 q0 q1 i r q3 C hC => exact .put3 q0 q1 q3 i r C hC
  | take2 q0 q1 i r q3 C => exact .take3 q0 q1 q3 i r C
  | put3 q0 q1 q2 i r C hC => exact .put2 q0 q1 i r q2 C hC
  | take3 q0 q1 q2 i r C => exact .take2 q0 q1 i r q2 C

private theorem raw4_swap23_red {r1 r2 : Raw4} (h : RedStar RawStep4 r1 r2) :
    RedStar RawStep4 (Raw4.mk r1.q0 r1.q1 r1.q3 r1.q2 r1.store)
      (Raw4.mk r2.q0 r2.q1 r2.q3 r2.q2 r2.store) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih => exact RedStar.tail ih (raw4_swap23_step hs)

private theorem countPuts_nonempty {q : List (LockOp 2)} (h : 0 < countPuts q) : Not (q = []) := by
  intro hn; rw [hn] at h; simp [countPuts] at h

private theorem prop513_close_q2 {tq : List (LockOp 2)} {r : Raw4} {p2 p3 : List (LockOp 2)}
    (hfl0 : Flushed r.q0) (hfl1 : Flushed r.q1) (hfl2 : Flushed r.q2) (hfl3 : Flushed r.q3)
    (hq3ne : Not (r.q3 = [])) (he2 : endsInPut r.q2) (he3 : endsInPut r.q3)
    (hsuf2 : tq = p2 ++ r.q2) (hsuf3 : tq = p3 ++ r.q3)
    {j : Fin 2} {r2 : List (LockOp 2)} (hq2 : r.q2 = .put j :: r2) (hcj : r.store j = false)
    (hcr2 : countPuts r2 = 0)
    (hs0 : scoreNat r.store r.q0 <= scoreNat r.store r.q2)
    (hs1 : scoreNat r.store r.q1 <= scoreNat r.store r.q2)
    (hs3 : scoreNat r.store r.q3 <= scoreNat r.store r.q2) :
    Exists fun r' : Raw4 =>
      RedStar RawStep4 r r' /\ AllBlocked4 r' /\ (Not (r'.q2 = []) \/ Not (r'.q3 = [])) := by
  have hcp2 : countPuts r.q2 = 1 := by rw [hq2]; simp [countPuts, hcr2]
  match endsInPut_countPuts_one hfl2 he2 hcp2 with
  | Exists.intro j' hj' =>
    have hq2eq : r.q2 = [.put j] /\ r2 = [] := by
      rw [hq2] at hj'; simp only [List.cons.injEq] at hj'
      exact And.intro (by rw [hq2, hj'.2]) hj'.2
    have hs2 : scoreNat r.store r.q2 = 2 := by
      rw [hq2eq.1]; simp only [scoreNat, hcj, Bool.false_eq_true, ite_false, countPuts, endsInPutBool]; rfl
    rw [hs2] at hs0 hs1 hs3
    have hblk3 : r.q3 = [.put j] \/ Exists fun i => Exists fun rest => r.q3 = .put i :: rest /\ r.store i = true := by
      cases Nat.eq_zero_or_pos (scoreNat r.store r.q3) with
      | inl hz =>
        cases scoreNat_zero_of_flushed hfl3 hz with
        | inl hn => exact False.elim (hq3ne hn)
        | inr hex => exact Or.inr hex
      | inr hp =>
        have hc3 := (scoreNat_le2_imp hp hs3).1
        exact Or.inl ((endsInPut_suffix_unique hsuf2 hsuf3 hfl2 hfl3 he2 he3 hcp2 hc3).symm.trans hq2eq.1)
    match raw4_close_one_put hcj hfl0 hfl1 hfl3 hblk3 hs0 hs1 with
    | Exists.intro q0' (Exists.intro q1' (Exists.intro C' (And.intro hred hblk))) =>
      have hst : RawStep4 r (Raw4.mk r.q0 r.q1 [] r.q3 (Store.set r.store j true)) := by
        cases r with | mk q0 q1 q2 q3 C =>
          simp only at hq2eq hcj; rw [hq2eq.1]
          exact .put2 q0 q1 j [] q3 C hcj
      exact Exists.intro (Raw4.mk q0' q1' [] r.q3 C')
        (And.intro (RedStar.head hst hred) (And.intro hblk (Or.inr hq3ne)))

private theorem prop513_step_q2 {tq : List (LockOp 2)} {r : Raw4} {p2 : List (LockOp 2)}
    (he2 : endsInPut r.q2) (hsuf2 : tq = p2 ++ r.q2)
    {j : Fin 2} {r2 : List (LockOp 2)} (hq2 : r.q2 = .put j :: r2) (hcj : r.store j = false)
    (hcr2 : 0 < countPuts r2) :
    Exists fun r' : Raw4 => Exists fun p2' : List (LockOp 2) =>
      RedStar RawStep4 r r' /\ r'.q0 = r.q0 /\ r'.q1 = r.q1 /\ r'.q3 = r.q3 /\
      Flushed r'.q2 /\ Not (r'.q2 = []) /\ endsInPut r'.q2 /\ tq = p2' ++ r'.q2 /\
      r'.q2.length < r.q2.length := by
  have hr2ne : Not (r2 = []) := countPuts_nonempty hcr2
  have her2 : endsInPut r2 := endsInPut_tail (by rw [hq2] at he2; exact he2) hr2ne
  let C1 := Store.set r.store j true
  let res := flushTakeSeq C1 r2
  have hspec := flushTakeSeq_spec C1 r2
  have hcp' : 0 < countPuts res.2.1 := by rw [hspec.2.2.1]; exact hcr2
  have hq2'ne : Not (res.2.1 = []) := countPuts_nonempty hcp'
  have hst : RawStep4 r (Raw4.mk r.q0 r.q1 r2 r.q3 C1) := by
    cases r with | mk q0 q1 q2 q3 C =>
      simp only at hq2 hcj; rw [hq2]; exact .put2 q0 q1 j r2 q3 C hcj
  have hfl2 := raw4_flush2 (Raw4.mk r.q0 r.q1 r2 r.q3 C1)
  have hlen : res.2.1.length < r.q2.length := by
    rw [hq2]; exact Nat.lt_of_le_of_lt hspec.2.2.2.1 (Nat.lt_succ_self _)
  have hsuf' : tq = (p2 ++ [.put j] ++ res.1) ++ res.2.1 := by
    have hs1 : (.put j :: r2) = [.put j] ++ res.1 ++ res.2.1 := by
      change .put j :: r2 = .put j :: (res.1 ++ res.2.1)
      exact congrArg (List.cons (.put j)) hspec.1
    rw [hsuf2, hq2, hs1]; simp only [List.append_assoc]
  exact Exists.intro (Raw4.mk r.q0 r.q1 res.2.1 r.q3 res.2.2)
    (Exists.intro (p2 ++ [.put j] ++ res.1)
      (And.intro (RedStar.head hst hfl2) (And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro hspec.2.1 (And.intro hq2'ne (And.intro (hspec.2.2.2.2 her2 hq2'ne)
          (And.intro hsuf' hlen)))))))))

private theorem max_eq_cases (x y : Nat) : Nat.max x y = x \/ Nat.max x y = y := by
  by_cases h : x <= y
  . right; exact Nat.max_eq_right h
  . left; exact Nat.max_eq_left (Nat.le_of_not_le h)

private theorem max4_split (a b c d : Nat) :
    (c = Nat.max (Nat.max a b) (Nat.max c d) /\ a <= c /\ b <= c /\ d <= c) \/
    (d = Nat.max (Nat.max a b) (Nat.max c d) /\ a <= d /\ b <= d /\ c <= d) \/
    a = Nat.max (Nat.max a b) (Nat.max c d) \/
    b = Nat.max (Nat.max a b) (Nat.max c d) := by
  let m := Nat.max (Nat.max a b) (Nat.max c d)
  have ha : a <= m := Nat.le_trans (Nat.le_max_left a b) (Nat.le_max_left _ _)
  have hb : b <= m := Nat.le_trans (Nat.le_max_right a b) (Nat.le_max_left _ _)
  have hc : c <= m := Nat.le_trans (Nat.le_max_left c d) (Nat.le_max_right _ _)
  have hd : d <= m := Nat.le_trans (Nat.le_max_right c d) (Nat.le_max_right _ _)
  cases max_eq_cases (Nat.max a b) (Nat.max c d) with
  | inl h12 =>
    cases max_eq_cases a b with
    | inl h0 => right; right; left; exact (h12.trans h0).symm
    | inr h1 => right; right; right; exact (h12.trans h1).symm
  | inr h12 =>
    cases max_eq_cases c d with
    | inl h2 =>
      have hm : m = c := h12.trans h2
      left; exact And.intro hm.symm (by rw [hm] at ha hb hd; exact And.intro ha (And.intro hb hd))
    | inr h3 =>
      have hm : m = d := h12.trans h3
      right; left; exact And.intro hm.symm (by rw [hm] at ha hb hc; exact And.intro ha (And.intro hb hc))

private theorem prop513_run (tq : List (LockOp 2)) :
    forall n : Nat, forall r : Raw4, forall p2 p3 : List (LockOp 2),
      r.q0.length + r.q1.length + r.q2.length + r.q3.length <= n ->
      Flushed r.q0 -> Flushed r.q1 -> Flushed r.q2 -> Flushed r.q3 ->
      Not (r.q2 = []) -> Not (r.q3 = []) ->
      endsInPut r.q2 -> endsInPut r.q3 ->
      tq = p2 ++ r.q2 -> tq = p3 ++ r.q3 ->
      Exists fun r' : Raw4 =>
        RedStar RawStep4 r r' /\ AllBlocked4 r' /\ (Not (r'.q2 = []) \/ Not (r'.q3 = [])) := by
  intro n; induction n with
  | zero =>
    intro r _ _ hlen _ _ _ _ hq2ne _ _ _ _ _
    have hz : r.q2.length = 0 := by omega
    cases h : r.q2 with | nil => exact False.elim (hq2ne h) | cons _ _ => rw [h] at hz; cases hz
  | succ n ih =>
    intro r p2 p3 hlen hfl0 hfl1 hfl2 hfl3 hq2ne hq3ne he2 he3 hsuf2 hsuf3
    let s0 := scoreNat r.store r.q0; let s1 := scoreNat r.store r.q1
    let s2 := scoreNat r.store r.q2; let s3 := scoreNat r.store r.q3
    let m := Nat.max (Nat.max s0 s1) (Nat.max s2 s3)
    cases hm : m with
    | zero =>
      have hz0 : s0 = 0 := Nat.eq_zero_of_le_zero
        (by rw [<- hm]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      have hz1 : s1 = 0 := Nat.eq_zero_of_le_zero
        (by rw [<- hm]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      have hz2 : s2 = 0 := Nat.eq_zero_of_le_zero
        (by rw [<- hm]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      have hz3 : s3 = 0 := Nat.eq_zero_of_le_zero
        (by rw [<- hm]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      exact Exists.intro r (And.intro (RedStar.refl r) (And.intro (And.intro (scoreNat_zero_of_flushed hfl0 hz0)
        (And.intro (scoreNat_zero_of_flushed hfl1 hz1) (And.intro (scoreNat_zero_of_flushed hfl2 hz2)
          (scoreNat_zero_of_flushed hfl3 hz3)))) (Or.inl hq2ne)))
    | succ m' =>
      have hmpos : 0 < m := by rw [hm]; exact Nat.succ_pos m'
      match max4_split s0 s1 s2 s3 with
      | Or.inl (And.intro hs2 (And.intro hs0 (And.intro hs1 hs3))) =>
        match scoreNat_pos (Nat.lt_of_lt_of_eq hmpos hs2.symm) with
        | Exists.intro j (Exists.intro r2 (And.intro hq2 hcj)) =>
          cases hcr2 : countPuts r2 with
          | zero =>
            exact prop513_close_q2 hfl0 hfl1 hfl2 hfl3 hq3ne he2 he3 hsuf2 hsuf3 hq2 hcj hcr2 hs0 hs1 hs3
          | succ c =>
            match prop513_step_q2 he2 hsuf2 hq2 hcj (by rw [hcr2]; exact Nat.succ_pos c) with
            | Exists.intro r' (Exists.intro p2' (And.intro hr (And.intro e0 (And.intro e1
                (And.intro e3 (And.intro fl2' (And.intro ne2' (And.intro he2' (And.intro suf2' lt2))))))))) =>
              match ih r' p2' p3 (by rw [e0, e1, e3]; omega) (by rw [e0]; exact hfl0)
                  (by rw [e1]; exact hfl1) fl2' (by rw [e3]; exact hfl3) ne2'
                  (by rw [e3]; exact hq3ne) he2' (by rw [e3]; exact he3) suf2' (by rw [e3]; exact hsuf3) with
              | Exists.intro fin (And.intro hf1 (And.intro hblk hne)) =>
                exact Exists.intro fin (And.intro (RedStar.trans hr hf1) (And.intro hblk hne))
      | Or.inr (Or.inl (And.intro hs3 (And.intro hs0 (And.intro hs1 hs2)))) =>
        match scoreNat_pos (Nat.lt_of_lt_of_eq hmpos hs3.symm) with
        | Exists.intro j (Exists.intro r3 (And.intro hq3 hcj)) =>
          let rsw := Raw4.mk r.q0 r.q1 r.q3 r.q2 r.store
          cases hcr3 : countPuts r3 with
          | zero =>
            match prop513_close_q2 (r := rsw) hfl0 hfl1 hfl3 hfl2 hq2ne he3 he2 hsuf3 hsuf2
                hq3 hcj hcr3 hs0 hs1 hs2 with
            | Exists.intro fin (And.intro hr (And.intro hblk hne)) =>
              exact Exists.intro (Raw4.mk fin.q0 fin.q1 fin.q3 fin.q2 fin.store)
                (And.intro (raw4_swap23_red hr)
                  (And.intro (And.intro hblk.1 (And.intro hblk.2.1 (And.intro hblk.2.2.2 hblk.2.2.1)))
                    (Or.symm hne)))
          | succ c =>
            match prop513_step_q2 (r := rsw) he3 hsuf3 hq3 hcj (by rw [hcr3]; exact Nat.succ_pos c) with
            | Exists.intro r' (Exists.intro p3' (And.intro hr (And.intro e0 (And.intro e1
                (And.intro e2 (And.intro fl3' (And.intro ne3' (And.intro he3' (And.intro suf3' lt3))))))))) =>
              let rb := Raw4.mk r'.q0 r'.q1 r'.q3 r'.q2 r'.store
              have hlen' : rb.q0.length + rb.q1.length + rb.q2.length + rb.q3.length <= n := by
                have e0' : r'.q0 = r.q0 := e0
                have e1' : r'.q1 = r.q1 := e1
                have e2' : r'.q3 = r.q2 := e2
                have lt3' : r'.q2.length < r.q3.length := lt3
                change r'.q0.length + r'.q1.length + r'.q3.length + r'.q2.length <= n
                rw [e0', e1', e2']; omega
              match ih rb p2 p3' hlen' (by dsimp only [rb]; rw [e0]; exact hfl0)
                  (by dsimp only [rb]; rw [e1]; exact hfl1)
                  (by dsimp only [rb]; rw [e2]; exact hfl2) fl3'
                  (by dsimp only [rb]; rw [e2]; exact hq2ne) ne3'
                  (by dsimp only [rb]; rw [e2]; exact he2) he3'
                  (by dsimp only [rb]; rw [e2]; exact hsuf2) suf3' with
              | Exists.intro fin (And.intro hf1 (And.intro hblk hne)) =>
                exact Exists.intro fin (And.intro (RedStar.trans (raw4_swap23_red hr) hf1) (And.intro hblk hne))
      | Or.inr (Or.inr (Or.inl hs0)) =>
        match scoreNat_pos (Nat.lt_of_lt_of_eq hmpos hs0.symm) with
        | Exists.intro j (Exists.intro r0 (And.intro hq0 hcj)) =>
          let C1 := Store.set r.store j true; let res := flushTakeSeq C1 r0
          have hspec := flushTakeSeq_spec C1 r0
          have hst : RawStep4 r (Raw4.mk r0 r.q1 r.q2 r.q3 C1) := by
            cases r with | mk q0 q1 q2 q3 C => simp only at hq0 hcj; rw [hq0]; exact .put0 j r0 q1 q2 q3 C hcj
          have hlen' : res.2.1.length + r.q1.length + r.q2.length + r.q3.length <= n := by
            have hlt : (flushTakeSeq C1 r0).2.1.length < r.q0.length :=
              Nat.lt_of_le_of_lt hspec.2.2.2.1 (by rw [hq0]; exact Nat.lt_succ_self _)
            dsimp only [res]; omega
          match ih (Raw4.mk res.2.1 r.q1 r.q2 r.q3 res.2.2) p2 p3 hlen' hspec.2.1 hfl1 hfl2 hfl3
              hq2ne hq3ne he2 he3 hsuf2 hsuf3 with
          | Exists.intro fin (And.intro hf1 (And.intro hblk hne)) =>
            exact Exists.intro fin (And.intro (RedStar.trans (RedStar.head hst (raw4_flush0 _)) hf1)
              (And.intro hblk hne))
      | Or.inr (Or.inr (Or.inr hs1)) =>
        match scoreNat_pos (Nat.lt_of_lt_of_eq hmpos hs1.symm) with
        | Exists.intro j (Exists.intro r1 (And.intro hq1 hcj)) =>
          let C1 := Store.set r.store j true; let res := flushTakeSeq C1 r1
          have hspec := flushTakeSeq_spec C1 r1
          have hst : RawStep4 r (Raw4.mk r.q0 r1 r.q2 r.q3 C1) := by
            cases r with | mk q0 q1 q2 q3 C => simp only at hq1 hcj; rw [hq1]; exact .put1 q0 j r1 q2 q3 C hcj
          have hlen' : r.q0.length + res.2.1.length + r.q2.length + r.q3.length <= n := by
            have hlt : (flushTakeSeq C1 r1).2.1.length < r.q1.length :=
              Nat.lt_of_le_of_lt hspec.2.2.2.1 (by rw [hq1]; exact Nat.lt_succ_self _)
            dsimp only [res]; omega
          match ih (Raw4.mk r.q0 res.2.1 r.q2 r.q3 res.2.2) p2 p3 hlen' hfl0 hspec.2.1 hfl2 hfl3
              hq2ne hq3ne he2 he3 hsuf2 hsuf3 with
          | Exists.intro fin (And.intro hf1 (And.intro hblk hne)) =>
            exact Exists.intro fin (And.intro (RedStar.trans (RedStar.head hst (raw4_flush1 _)) hf1)
              (And.intro hblk hne))

private theorem syncMustConv_perm {P P' : SyncProc} (hperm : P.Perm P') (hm : SyncMustConv P) :
    SyncMustConv P' := by
  refine (syncMustConv_iff_all_nf_succ P').mpr (fun Q' hnf => ?_)
  match syncRedStar_perm hperm.symm hnf.1 with
  | Exists.intro Q (And.intro hQQ' hPQ) =>
    have hnfQ : IsNormalForm SyncStep Q := fun R hQR =>
      match syncStep_perm hQQ'.symm hQR with
      | Exists.intro R' (And.intro _ hs') => hnf.2 R' hs'
    exact hQQ'.symm.subset ((syncMustConv_iff_all_nf_succ P).mp hm Q (And.intro hPQ hnfQ))

private theorem syncMayConv_perm {P P' : SyncProc} (hperm : P.Perm P') (hm : SyncMayConv P) :
    SyncMayConv P' := by
  match hm with
  | Exists.intro Q (And.intro hPQ hQ) =>
    match syncRedStar_perm hperm hPQ with
    | Exists.intro Q' (And.intro hQQ' hPQ') =>
      exact Exists.intro Q' (And.intro hPQ' (hQQ'.subset hQ))

private def countEqSub (u : SyncSubproc) (P : SyncProc) : Nat :=
  match P with | [] => 0 | x :: xs => countEqSub u xs + if x == u then 1 else 0

private theorem countEqSub_append (u : SyncSubproc) (A B : SyncProc) :
    countEqSub u (A ++ B) = countEqSub u A + countEqSub u B := by
  induction A with
  | nil => simp [countEqSub]
  | cons x xs ih => simp only [List.cons_append, countEqSub, ih]; omega

private theorem countEqSub_pos_mem {u : SyncSubproc} {P : SyncProc} (h : 0 < countEqSub u P) :
    Membership.mem P u := by
  induction P with
  | nil => simp [countEqSub] at h
  | cons x xs ih =>
    simp only [countEqSub] at h
    by_cases hxu : (x == u) = true
    . have hx : x = u := of_decide_eq_true hxu; rw [hx]; simp
    . have hf : (x == u) = false := Bool.eq_false_iff.mpr hxu
      rw [hf] at h; simp at h; exact List.mem_cons_of_mem x (ih h)

private theorem syncMustConv_four_left :
    SyncMustConv [.send .zero, .send .zero, .recv .succ, .recv .zero] := by
  let Inv : SyncProc -> Prop := fun P =>
    IsSuccSync P \/
    ((forall x, Membership.mem P x ->
        x = .zero \/ x = .send .zero \/ x = .recv .zero \/ x = .recv .succ) /\
      countEqSub (.send .zero) P = countEqSub (.recv .zero) P + 1 /\
      countEqSub (.recv .succ) P = 1)
  have hinv0 : Inv [.send .zero, .send .zero, .recv .succ, .recv .zero] := by
    right
    refine And.intro (fun x hx => ?_) (And.intro (by decide) (by decide))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    cases hx with
    | inl h => exact Or.inr (Or.inl h)
    | inr hx => cases hx with
      | inl h => exact Or.inr (Or.inl h)
      | inr hx => cases hx with
        | inl h => exact Or.inr (Or.inr (Or.inr h))
        | inr h => exact Or.inr (Or.inr (Or.inl h))
  have e1 : (SyncSubproc.send .zero == .send .zero) = true := rfl
  have e2 : (SyncSubproc.zero == .send .zero) = false := rfl
  have e3 : (SyncSubproc.recv .zero == .send .zero) = false := rfl
  have e4 : (SyncSubproc.recv .zero == .recv .zero) = true := rfl
  have e5 : (SyncSubproc.zero == .recv .zero) = false := rfl
  have e6 : (SyncSubproc.send .zero == .recv .zero) = false := rfl
  have e7 : (SyncSubproc.zero == .recv .succ) = false := rfl
  have e8 : (SyncSubproc.send .zero == .recv .succ) = false := rfl
  have e9 : (SyncSubproc.recv .zero == .recv .succ) = false := rfl
  have hstep : forall A B : SyncProc, Inv A -> SyncStep A B -> Inv B := fun A B hA hAB => by
    cases hA with
    | inl hs => exact Or.inl (syncStep_preserves_succ A B hAB hs)
    | inr hrest =>
      match hrest with
      | And.intro hall (And.intro hcnt hrec) =>
        have checkU : forall pre mid post : SyncProc, forall x y x' y' : SyncSubproc,
            A = pre ++ [x] ++ mid ++ [y] ++ post ->
            B = pre ++ [x'] ++ mid ++ [y'] ++ post ->
            ((x = .send .zero /\ y = .recv .succ /\ x' = .zero /\ y' = .succ) \/
             (x = .recv .succ /\ y = .send .zero /\ x' = .succ /\ y' = .zero) \/
             (x = .send .zero /\ y = .recv .zero /\ x' = .zero /\ y' = .zero) \/
             (x = .recv .zero /\ y = .send .zero /\ x' = .zero /\ y' = .zero)) -> Inv B := by
          intro pre mid post x y x' y' hAeq hBeq hcases
          match hcases with
          | Or.inl (And.intro _ (And.intro _ (And.intro _ hy'))) =>
            left; rw [hBeq, hy']; simp [IsSuccSync]
          | Or.inr (Or.inl (And.intro _ (And.intro _ (And.intro hx' _)))) =>
            left; rw [hBeq, hx']; simp [IsSuccSync]
          | Or.inr (Or.inr (Or.inl (And.intro hx (And.intro hy (And.intro hx' hy'))))) =>
            right; subst hx; subst hy; subst hx'; subst hy'
            refine And.intro (fun w hw => ?_) (And.intro ?_ ?_)
            . rw [hBeq] at hw; simp only [List.mem_append, List.mem_singleton] at hw
              rcases hw with (((hp | h0) | hm) | h0') | hq
              . exact hall w (by rw [hAeq]; simp [hp])
              . exact Or.inl h0
              . exact hall w (by rw [hAeq]; simp [hm])
              . exact Or.inl h0'
              . exact hall w (by rw [hAeq]; simp [hq])
            . rw [hAeq] at hcnt; rw [hBeq]
              simp only [countEqSub_append, countEqSub, e1, e2, e3, e4, e5, e6, ite_true]
                at hcnt |-
              omega
            . rw [hAeq] at hrec; rw [hBeq]
              simp only [countEqSub_append, countEqSub, e7, e8, e9] at hrec |-
              exact hrec
          | Or.inr (Or.inr (Or.inr (And.intro hx (And.intro hy (And.intro hx' hy'))))) =>
            right; subst hx; subst hy; subst hx'; subst hy'
            refine And.intro (fun w hw => ?_) (And.intro ?_ ?_)
            . rw [hBeq] at hw; simp only [List.mem_append, List.mem_singleton] at hw
              rcases hw with (((hp | h0) | hm) | h0') | hq
              . exact hall w (by rw [hAeq]; simp [hp])
              . exact Or.inl h0
              . exact hall w (by rw [hAeq]; simp [hm])
              . exact Or.inl h0'
              . exact hall w (by rw [hAeq]; simp [hq])
            . rw [hAeq] at hcnt; rw [hBeq]
              simp only [countEqSub_append, countEqSub, e1, e2, e3, e4, e5, e6, ite_true]
                at hcnt |-
              omega
            . rw [hAeq] at hrec; rw [hBeq]
              simp only [countEqSub_append, countEqSub, e7, e8, e9] at hrec |-
              exact hrec
        cases hAB with
        | comm pre mid post u1 u2 =>
          have hu1 : u1 = .zero := by
            rcases hall (.send u1) (by simp) with h | h | h | h <;> cases h <;> rfl
          have hu2 : u2 = .zero \/ u2 = .succ := by
            rcases hall (.recv u2) (by simp) with h | h | h | h <;> cases h <;> simp
          cases hu2 with
          | inl hz =>
            exact checkU pre mid post (.send u1) (.recv u2) u1 u2 rfl rfl
              (Or.inr (Or.inr (Or.inl (And.intro (by rw [hu1]) (And.intro (by rw [hz]) (And.intro hu1 hz))))))
          | inr hs =>
            exact checkU pre mid post (.send u1) (.recv u2) u1 u2 rfl rfl
              (Or.inl (And.intro (by rw [hu1]) (And.intro (by rw [hs]) (And.intro hu1 hs))))
        | commSym pre mid post u1 u2 =>
          have hu1 : u1 = .zero := by
            rcases hall (.send u1) (by simp) with h | h | h | h <;> cases h <;> rfl
          have hu2 : u2 = .zero \/ u2 = .succ := by
            rcases hall (.recv u2) (by simp) with h | h | h | h <;> cases h <;> simp
          cases hu2 with
          | inl hz =>
            exact checkU pre mid post (.recv u2) (.send u1) u2 u1 rfl rfl
              (Or.inr (Or.inr (Or.inr (And.intro (by rw [hz]) (And.intro (by rw [hu1]) (And.intro hz hu1))))))
          | inr hs =>
            exact checkU pre mid post (.recv u2) (.send u1) u2 u1 rfl rfl
              (Or.inr (Or.inl (And.intro (by rw [hs]) (And.intro (by rw [hu1]) (And.intro hs hu1)))))
  have hred : forall A B : SyncProc, RedStar SyncStep A B -> Inv A -> Inv B := fun A B hr hA => by
    induction hr with | refl => exact hA | tail _ hs ih => exact hstep _ _ ih hs
  refine (syncMustConv_iff_all_nf_succ _).mpr (fun Q hnf => ?_)
  cases hred _ _ hnf.1 hinv0 with
  | inl hs => exact hs
  | inr hrest =>
    match hrest with
    | And.intro _ (And.intro hcnt hrec) =>
      have hms : Membership.mem Q (.send .zero) := countEqSub_pos_mem (by rw [hcnt]; exact Nat.succ_pos _)
      have hmr : Membership.mem Q (.recv .succ) := countEqSub_pos_mem (by rw [hrec]; decide)
      match List.mem_iff_append.mp hms with
      | Exists.intro q1 (Exists.intro q2 hqeq) =>
        rw [hqeq] at hmr; simp only [List.mem_append, List.mem_cons] at hmr
        cases hmr with
        | inl hq1 =>
          match List.mem_iff_append.mp hq1 with
          | Exists.intro pre (Exists.intro mid h1) =>
            have hstep := SyncStep.commSym pre mid q2 .zero .succ
            have hq' : Q = pre ++ [.recv .succ] ++ mid ++ [.send .zero] ++ q2 := by
              rw [hqeq, h1]; simp [List.append_assoc]
            exact False.elim (hnf.2 _ (by rw [hq']; exact hstep))
        | inr hq2e =>
          cases hq2e with
          | inl hr1 => cases hr1
          | inr hq2 =>
            match List.mem_iff_append.mp hq2 with
            | Exists.intro mid (Exists.intro post h2) =>
              have hstep := SyncStep.comm q1 mid post .zero .succ
              have hq' : Q = q1 ++ [.send .zero] ++ mid ++ [.recv .succ] ++ post := by
                rw [hqeq, h2]; simp [List.append_assoc]
              exact False.elim (hnf.2 _ (by rw [hq']; exact hstep))

private theorem countPuts_pos_of_mem_put {ops : List (LockOp 2)} {i : Fin 2}
    (hm : Membership.mem ops (.put i)) : 0 < countPuts ops := by
  induction ops with
  | nil => simp at hm
  | cons x xs ih =>
    cases x with
    | put _ => simp [countPuts]
    | take _ => simp [countPuts]; simp at hm; exact ih hm

/-- Proposition 5.13 (`P1`, `P2` block-pattern refutation): For `K = (true, true)`, if
    both `tau(!)` and `tau(?)` contain a `put`, and `tau(?)` ends in a `put`, then `tau`
    cannot be flat must-convergent at `(true, true)`. -/
theorem prop_5_13_p1_p2_blocks {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 (store2 true true) tau)
    (hb : Exists fun i : Fin 2 => Membership.mem tau.bang (.put i))
    (hq : Exists fun i : Fin 2 => Membership.mem tau.ques (.put i))
    (hend : Exists fun pre => Exists fun i : Fin 2 => tau.ques = pre ++ [.put i]) :
    False := by
  have _ := hb
  match hq with
  | Exists.intro iq hiq =>
    have hcpq : 0 < countPuts tau.ques := countPuts_pos_of_mem_put hiq
    let r0 := Raw4.mk tau.bang tau.bang tau.ques tau.ques (store2 true true)
    let res0 := flushTakeSeq r0.store r0.q0
    let r1 := Raw4.mk res0.2.1 r0.q1 r0.q2 r0.q3 res0.2.2
    let res1 := flushTakeSeq r1.store r1.q1
    let r2 := Raw4.mk r1.q0 res1.2.1 r1.q2 r1.q3 res1.2.2
    let res2 := flushTakeSeq r2.store r2.q2
    let r3 := Raw4.mk r2.q0 r2.q1 res2.2.1 r2.q3 res2.2.2
    let res3 := flushTakeSeq r3.store r3.q3
    let r4 := Raw4.mk r3.q0 r3.q1 r3.q2 res3.2.1 res3.2.2
    have hfl : RedStar RawStep4 r0 r4 := RedStar.trans (raw4_flush0 r0)
      (RedStar.trans (raw4_flush1 r1) (RedStar.trans (raw4_flush2 r2) (raw4_flush3 r3)))
    have hs0 := flushTakeSeq_spec r0.store r0.q0
    have hs1 := flushTakeSeq_spec r1.store r1.q1
    have hs2 := flushTakeSeq_spec r2.store r2.q2
    have hs3 := flushTakeSeq_spec r3.store r3.q3
    have hne2 : Not (r4.q2 = []) := countPuts_nonempty (by change 0 < countPuts res2.2.1; rw [hs2.2.2.1]; exact hcpq)
    have hne3 : Not (r4.q3 = []) := countPuts_nonempty (by change 0 < countPuts res3.2.1; rw [hs3.2.2.1]; exact hcpq)
    match prop513_run tau.ques (r4.q0.length + r4.q1.length + r4.q2.length + r4.q3.length) r4 res2.1 res3.1
        (Nat.le_refl _) hs0.2.1 hs1.2.1 hs2.2.1 hs3.2.1 hne2 hne3
        (hs2.2.2.2.2 hend hne2) (hs3.2.2.2.2 hend hne3) hs2.1 hs3.1 with
    | Exists.intro fin (And.intro hrun (And.intro hblk hne)) =>
      have hred_all := RedStar.trans hfl hrun
      cases hne with
      | inl h2ne =>
        refine flat_deadlock_contra hf
          (fun u hu => by simp at hu; rcases hu with h | h | h <;> rw [h] <;> trivial)
          syncMustConv_four_left
          (by simpa [r0, Raw4.toProc, LockTranslation.transProc, LockTranslation.transSub]
            using raw4RedStar_lift .zero .zero .succ .zero hred_all) (fun sub hm => by
            simp at hm; rcases hm with h | h | h | h <;> rw [h]
            . cases hblk.1 with | inl hn => exact Or.inl (And.intro hn rfl) | inr hx => exact Or.inr hx
            . cases hblk.2.1 with | inl hn => exact Or.inl (And.intro hn rfl) | inr hx => exact Or.inr hx
            . cases hblk.2.2.1 with | inl hn => exact False.elim (h2ne hn) | inr hx => exact Or.inr hx
            . cases hblk.2.2.2 with | inl hn => exact Or.inl (And.intro hn rfl) | inr hx => exact Or.inr hx)
      | inr h3ne =>
        have hperm : List.Perm [SyncSubproc.send .zero, SyncSubproc.send .zero,
              SyncSubproc.recv .succ, SyncSubproc.recv .zero]
            [SyncSubproc.send .zero, SyncSubproc.send .zero,
              SyncSubproc.recv .zero, SyncSubproc.recv .succ] :=
          List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ []))
        refine flat_deadlock_contra hf
          (fun u hu => by simp at hu; rcases hu with h | h | h <;> rw [h] <;> trivial)
          (syncMustConv_perm hperm syncMustConv_four_left)
          (by simpa [r0, Raw4.toProc, LockTranslation.transProc, LockTranslation.transSub]
            using raw4RedStar_lift .zero .zero .zero .succ hred_all) (fun sub hm => by
            simp at hm; rcases hm with h | h | h | h <;> rw [h]
            . cases hblk.1 with | inl hn => exact Or.inl (And.intro hn rfl) | inr hx => exact Or.inr hx
            . cases hblk.2.1 with | inl hn => exact Or.inl (And.intro hn rfl) | inr hx => exact Or.inr hx
            . cases hblk.2.2.1 with | inl hn => exact Or.inl (And.intro hn rfl) | inr hx => exact Or.inr hx
            . cases hblk.2.2.2 with | inl hn => exact False.elim (h3ne hn) | inr hx => exact Or.inr hx)


/-! ## Section 6: Corollary 5.14, Lemma 5.15, Proposition 5.16, and Theorem 5.17 -/

private def endsInTake (ops : List (LockOp 2)) : Prop :=
  Exists fun pre => Exists fun i : Fin 2 => ops = pre ++ [.take i]

private theorem not_endsInPut_exists_take {ops : List (LockOp 2)} (hne : Not (ops = []))
    (hnot : Not (Exists fun pre => Exists fun i : Fin 2 => ops = pre ++ [.put i])) :
    endsInTake ops := by
  match list_split_last ops with
  | Or.inl h => exact False.elim (hne h)
  | Or.inr (Exists.intro pre (Exists.intro x hx)) =>
    cases x with
    | put i => exact False.elim (hnot (Exists.intro pre (Exists.intro i hx)))
    | take i => exact Exists.intro pre (Exists.intro i hx)

/-- Corollary 5.14: Under `FlatMustConvAt2` and blocking type `(P1, P2)`, both `tau(!)` and
    `tau(?)` end with a nontrivial `{T1, T2}+` suffix (a trailing `take`). -/
theorem cor_5_14_nontrivial_t1_t2_suffix {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hb : HasBlockingPrefix K tau.bang (.single 0))
    (hq : HasBlockingPrefix K tau.ques (.single 1)) :
    (Exists fun pre => Exists fun i : Fin 2 => tau.bang = pre ++ [.take i]) /\
    (Exists fun pre => Exists fun j : Fin 2 => tau.ques = pre ++ [.take j]) := by
  match lem_5_12_single_diff_init hb hq with
  | And.intro hK (And.intro (Exists.intro b1 (Exists.intro b2 (And.intro hb_eq _)))
      (Exists.intro q1 (Exists.intro q2 (And.intro hq_eq _)))) =>
    rw [hK] at hf
    have hmemB : Exists fun i : Fin 2 => Membership.mem tau.bang (.put i) :=
      Exists.intro 0 (by rw [hb_eq]; simp)
    have hmemQ : Exists fun j : Fin 2 => Membership.mem tau.ques (.put j) :=
      Exists.intro 1 (by rw [hq_eq]; simp)
    have hneB : Not (tau.bang = []) := fun h => by rw [hb_eq] at h; cases b1 <;> simp at h
    have hneQ : Not (tau.ques = []) := fun h => by rw [hq_eq] at h; cases q1 <;> simp at h
    have hnotQ := fun hend => prop_5_13_p1_p2_blocks hf hmemB hmemQ hend
    have hnotB := fun hend => prop_5_13_p1_p2_blocks (flatMustConv_flip hf) hmemQ hmemB hend
    exact And.intro (not_endsInPut_exists_take hneB hnotB) (not_endsInPut_exists_take hneQ hnotQ)

private theorem endsInTake_cons_step {op : LockOp 2} {rest : List (LockOp 2)}
    (h : endsInTake (op :: rest)) :
    (rest = [] /\ Exists fun i : Fin 2 => op = .take i) \/ (Not (rest = []) /\ endsInTake rest) := by
  match h with
  | Exists.intro pre (Exists.intro i heq) =>
    cases pre with
    | nil => simp at heq; exact Or.inl (And.intro heq.2 (Exists.intro i heq.1))
    | cons a as =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact Or.inr (And.intro (by rw [heq.2]; cases as <;> simp) (Exists.intro as (Exists.intro i heq.2)))

private theorem endsInTake_two_red_ne_tt {b q : List (LockOp 2)} {t1 t2 : Terminal}
    {C C' : Store 2} (hb : endsInTake b) (hq : endsInTake q)
    (hred : RedStar (LockStep 2) ([LockSubproc.mk b t1, LockSubproc.mk q t2], C)
      ([LockSubproc.mk [] t1, LockSubproc.mk [] t2], C')) :
    Exists fun k : Fin 2 => C' k = false := by
  let Inv : LockConfig 2 -> Prop := fun c =>
    Exists fun a => Exists fun d =>
      c.1 = [LockSubproc.mk a t1, LockSubproc.mk d t2] /\
      (Not (a = []) -> endsInTake a) /\ (Not (d = []) -> endsInTake d) /\
      (a = [] /\ d = [] -> Exists fun k : Fin 2 => c.2 k = false)
  have h0 : Inv ([LockSubproc.mk b t1, LockSubproc.mk q t2], C) := by
    have hbne : Not (b = []) := by match hb with | Exists.intro p (Exists.intro _ h) => rw [h]; cases p <;> simp
    exact Exists.intro b (Exists.intro q (And.intro rfl
      (And.intro (fun _ => hb) (And.intro (fun _ => hq) (fun h => False.elim (hbne h.1))))))
  have hstep : forall c1 c2 : LockConfig 2, Inv c1 -> LockStep 2 c1 c2 -> Inv c2 := fun c1 c2 hc1 hs => by
    match hc1 with
    | Exists.intro a (Exists.intro d (And.intro hL (And.intro ha (And.intro hd hdone)))) =>
      cases hs with
      | putStep pre post i rest t D _ =>
        have hlen := congrArg List.length hL
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hL
          have hp0 : LockSubproc.mk a t1 = LockSubproc.mk (.put i :: rest) t := hL.1.symm
          have hps : post = [LockSubproc.mk d t2] := by simpa using hL.2
          cases hp0; rw [hps]
          match endsInTake_cons_step (ha (by simp)) with
          | Or.inl (And.intro _ (Exists.intro _ hcon)) => cases hcon
          | Or.inr (And.intro hrne hrend) =>
            exact Exists.intro rest (Exists.intro d (And.intro rfl
              (And.intro (fun _ => hrend) (And.intro hd (fun h => False.elim (hrne h.1))))))
        | cons x pre' => cases pre' with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hL
            cases post with
            | cons _ _ => simp at hL
            | nil =>
              have hx0 : LockSubproc.mk a t1 = x := hL.1.symm
              have hp1 : LockSubproc.mk d t2 = LockSubproc.mk (.put i :: rest) t := by simpa using hL.2.1.symm
              cases hp1; rw [<- hx0]
              match endsInTake_cons_step (hd (by simp)) with
              | Or.inl (And.intro _ (Exists.intro _ hcon)) => cases hcon
              | Or.inr (And.intro hrne hrend) =>
                exact Exists.intro a (Exists.intro rest (And.intro rfl
                  (And.intro ha (And.intro (fun _ => hrend) (fun h => False.elim (hrne h.2))))))
          | cons _ _ => simp at hlen
      | takeStep pre post i rest t D =>
        have hlen := congrArg List.length hL
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hL
          have hp0 : LockSubproc.mk a t1 = LockSubproc.mk (.take i :: rest) t := hL.1.symm
          have hps : post = [LockSubproc.mk d t2] := by simpa using hL.2
          cases hp0; rw [hps]
          match endsInTake_cons_step (ha (by simp)) with
          | Or.inl (And.intro hrnil _) =>
            subst hrnil
            exact Exists.intro [] (Exists.intro d (And.intro rfl
              (And.intro (fun h => False.elim (h rfl)) (And.intro hd
                (fun _ => Exists.intro i (Store.set_self D i false))))))
          | Or.inr (And.intro hrne hrend) =>
            exact Exists.intro rest (Exists.intro d (And.intro rfl
              (And.intro (fun _ => hrend) (And.intro hd (fun h => False.elim (hrne h.1))))))
        | cons x pre' => cases pre' with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hL
            cases post with
            | cons _ _ => simp at hL
            | nil =>
              have hx0 : LockSubproc.mk a t1 = x := hL.1.symm
              have hp1 : LockSubproc.mk d t2 = LockSubproc.mk (.take i :: rest) t := by simpa using hL.2.1.symm
              cases hp1; rw [<- hx0]
              match endsInTake_cons_step (hd (by simp)) with
              | Or.inl (And.intro hrnil _) =>
                subst hrnil
                exact Exists.intro a (Exists.intro [] (And.intro rfl
                  (And.intro ha (And.intro (fun h => False.elim (h rfl))
                    (fun _ => Exists.intro i (Store.set_self D i false))))))
              | Or.inr (And.intro hrne hrend) =>
                exact Exists.intro a (Exists.intro rest (And.intro rfl
                  (And.intro ha (And.intro (fun _ => hrend) (fun h => False.elim (hrne h.2))))))
          | cons _ _ => simp at hlen
  have hinv : forall c1 c2 : LockConfig 2, RedStar (LockStep 2) c1 c2 -> Inv c1 -> Inv c2 := by
    intro c1 c2 hr hc1; induction hr with | refl => exact hc1 | tail _ hs ih => exact hstep _ _ ih hs
  match hinv _ _ hred h0 with
  | Exists.intro a (Exists.intro d (And.intro hL (And.intro _ (And.intro _ hf)))) =>
    simp only [List.cons.injEq] at hL
    have hae : a = [] := by cases hL.1; rfl
    have hde : d = [] := by cases hL.2.1; rfl
    exact hf (And.intro hae hde)

private theorem isFlatSync_step {P Q : SyncProc} (hstep : SyncStep P Q) (hflat : IsFlatSync P) :
    IsFlatSync Q := by
  have flat1 : forall pre mid post : SyncProc, forall x y u1 u2 : SyncSubproc,
      P = pre ++ [x] ++ mid ++ [y] ++ post -> Q = pre ++ [u1] ++ mid ++ [u2] ++ post ->
      IsFlatSyncSub u1 -> IsFlatSyncSub u2 -> IsFlatSync Q := by
    intro pre mid post x y u1 u2 hP hQ hu1 hu2 w hw
    rw [hQ] at hw; simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (((hp | h1) | hm) | h2) | hq
    . exact hflat w (by rw [hP]; simp [hp])
    . rw [h1]; exact hu1
    . exact hflat w (by rw [hP]; simp [hm])
    . rw [h2]; exact hu2
    . exact hflat w (by rw [hP]; simp [hq])
  cases hstep with
  | comm pre mid post u1 u2 =>
    have h1 := hflat (.send u1) (by simp)
    have h2 := hflat (.recv u2) (by simp)
    have hu1 : IsFlatSyncSub u1 := by cases u1 <;> simp [IsFlatSyncSub] at h1 |-
    have hu2 : IsFlatSyncSub u2 := by cases u2 <;> simp [IsFlatSyncSub] at h2 |-
    exact flat1 pre mid post (.send u1) (.recv u2) u1 u2 rfl rfl hu1 hu2
  | commSym pre mid post u1 u2 =>
    have h1 := hflat (.send u1) (by simp)
    have h2 := hflat (.recv u2) (by simp)
    have hu1 : IsFlatSyncSub u1 := by cases u1 <;> simp [IsFlatSyncSub] at h1 |-
    have hu2 : IsFlatSyncSub u2 := by cases u2 <;> simp [IsFlatSyncSub] at h2 |-
    exact flat1 pre mid post (.recv u2) (.send u1) u2 u1 rfl rfl hu2 hu1

private theorem syncMustConv_cons_zero {Q : SyncProc} (hm : SyncMustConv Q) :
    SyncMustConv (.zero :: Q) := by
  refine (syncMustConv_iff_all_nf_succ (.zero :: Q)).mpr (fun R hnf => ?_)
  match (syncRedStar_cons_zero_iff Q R).mp hnf.1 with
  | Exists.intro Q' (And.intro hR hred) =>
    subst hR
    have hnfQ' : IsNormalForm SyncStep Q' := fun S hQS =>
      hnf.2 (.zero :: S) ((syncStep_cons_zero_iff Q' (.zero :: S)).mpr (Exists.intro S (And.intro rfl hQS)))
    exact List.mem_cons_of_mem .zero ((syncMustConv_iff_all_nf_succ Q).mp hm Q' (And.intro hred hnfQ'))

private theorem perm_extract {alpha : Type} (l1 l2 : List alpha) (a : alpha) :
    (a :: l1 ++ l2).Perm (l1 ++ [a] ++ l2) := by
  induction l1 with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simpa [List.cons_append, List.append_assoc]
      using (List.Perm.swap x a (xs ++ l2)).trans (List.Perm.cons x ih)

private theorem syncStep_pair0_cases {Q P1 : SyncProc} (hflat : IsFlatSync Q)
    (hs : SyncStep (.send .zero :: .recv .zero :: Q) P1) :
    P1 = .zero :: .zero :: Q \/
    (Exists fun Q' => P1 = .send .zero :: .recv .zero :: Q' /\ SyncStep Q Q') \/
    IsSuccSync P1 \/
    List.Perm (.zero :: .zero :: Q) P1 := by
  suffices hgen : forall A B : SyncProc, SyncStep A B -> A = .send .zero :: .recv .zero :: Q ->
      B = .zero :: .zero :: Q \/
      (Exists fun Q' => B = .send .zero :: .recv .zero :: Q' /\ SyncStep Q Q') \/
      IsSuccSync B \/
      List.Perm (.zero :: .zero :: Q) B from hgen _ _ hs rfl
  intro A B hAB hA
  cases hAB with
  | comm pre mid post u1 u2 =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hA
      have hu1 : u1 = .zero := by cases hA.1; rfl
      subst hu1
      cases mid with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hA
        have hu2 : u2 = .zero := by cases hA.2.1; rfl
        subst hu2; left; simp [hA.2.2]
      | cons m1 mid' =>
        simp only [List.cons_append, List.cons.injEq] at hA
        have hm1 : m1 = .recv .zero := hA.2.1
        subst hm1
        have hu2 : u2 = .zero \/ u2 = .succ := by
          have hf := hflat (.recv u2) (by rw [<- hA.2.2]; simp)
          cases u2 <;> simp [IsFlatSyncSub] at hf |-
        cases hu2 with
        | inr h2s => right; right; left; subst h2s; simp [IsSuccSync]
        | inl h2z =>
          subst h2z; right; right; right
          rw [<- hA.2.2]; simp only [List.nil_append, List.cons_append]
          have ha1 := List.Perm.cons .zero (perm_extract mid' post (.recv .zero)).symm
          have ha2 := List.Perm.swap (.recv .zero) .zero (mid' ++ post)
          have ha3 := List.Perm.cons (.recv .zero) (perm_extract mid' post .zero)
          exact List.Perm.cons .zero ((ha1.trans ha2).trans ha3)
    | cons x pre' =>
      cases pre' with
      | nil => simp only [List.cons_append, List.nil_append, List.cons.injEq] at hA; cases hA.2.1
      | cons y pre'' =>
        simp only [List.cons_append, List.cons.injEq] at hA
        right; left; rw [<- hA.1, <- hA.2.1, <- hA.2.2]
        exact Exists.intro (pre'' ++ [u1] ++ mid ++ [u2] ++ post)
          (And.intro rfl (SyncStep.comm pre'' mid post u1 u2))
  | commSym pre mid post u1 u2 =>
    cases pre with
    | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at hA; cases hA.1
    | cons x pre' =>
      cases pre' with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hA
        have hu2 : u2 = .zero := by cases hA.2.1; rfl
        subst hu2
        have hu1 : u1 = .zero \/ u1 = .succ := by
          have hf := hflat (.send u1) (by rw [<- hA.2.2]; simp)
          cases u1 <;> simp [IsFlatSyncSub] at hf |-
        cases hu1 with
        | inr h1s => right; right; left; subst h1s; simp [IsSuccSync]
        | inl h1z =>
          subst h1z; right; right; right
          rw [hA.1, <- hA.2.2]; simp only [List.cons_append, List.nil_append]
          have hb1 := List.Perm.cons .zero (List.Perm.cons .zero (perm_extract mid post (.send .zero)).symm)
          have hb2 := List.Perm.cons .zero (List.Perm.swap (.send .zero) .zero (mid ++ post))
          have hb3 := List.Perm.swap (.send .zero) .zero (.zero :: mid ++ post)
          have hb4 := List.Perm.cons (.send .zero) (List.Perm.cons .zero (perm_extract mid post .zero))
          exact ((hb1.trans hb2).trans hb3).trans hb4
      | cons y pre'' =>
        simp only [List.cons_append, List.cons.injEq] at hA
        right; left; rw [<- hA.1, <- hA.2.1, <- hA.2.2]
        exact Exists.intro (pre'' ++ [u2] ++ mid ++ [u1] ++ post)
          (And.intro rfl (SyncStep.commSym pre'' mid post u1 u2))

/-- Lemma 5.15: Extending any flat must-convergent `SYNCSIMPLE` process `Q` by `! | ?`
    preserves must-convergence (`! | ? | Q` is must-convergent). -/
theorem lem_5_15_flat_extension (Q : SyncProc) (hflat : IsFlatSync Q) (hmust : SyncMustConv Q) :
    SyncMustConv ([.send .zero, .recv .zero] ++ Q) := by
  suffices hgen : forall n : Nat, forall Q0 : SyncProc, syncProcCommSize Q0 <= n ->
      IsFlatSync Q0 -> SyncMustConv Q0 -> SyncMustConv (.send .zero :: .recv .zero :: Q0) from
    hgen (syncProcCommSize Q) Q (Nat.le_refl _) hflat hmust
  intro n
  induction n with
  | zero =>
    intro Q0 hsz hfl0 hm0
    refine (syncMustConv_iff_all_nf_succ _).mpr (fun R hnf => ?_)
    cases RedStar.cases_head hnf.1 with
    | inl hEq =>
      exact False.elim (hnf.2 (.zero :: .zero :: Q0) (by rw [<- hEq]; exact SyncStep.comm [] [] Q0 .zero .zero))
    | inr hex =>
      match hex with
      | Exists.intro P1 (And.intro hs hred1) =>
        match syncStep_pair0_cases hfl0 hs with
        | Or.inl h00 =>
          exact ((syncMustConv_iff_all_nf_succ _).mp (syncMustConv_cons_zero (syncMustConv_cons_zero hm0))
            R (And.intro (by rw [h00] at hred1; exact hred1) hnf.2))
        | Or.inr (Or.inl (Exists.intro Q' (And.intro _ hQQ'))) =>
          have hlt := Nat.lt_of_lt_of_le (syncStep_commSize_lt _ _ hQQ') hsz; cases hlt
        | Or.inr (Or.inr (Or.inl hsucc)) => exact syncRedStar_preserves_succ hred1 hsucc
        | Or.inr (Or.inr (Or.inr hperm)) =>
          exact ((syncMustConv_iff_all_nf_succ _).mp
            (syncMustConv_perm hperm (syncMustConv_cons_zero (syncMustConv_cons_zero hm0)))
            R (And.intro hred1 hnf.2))
  | succ n ih =>
    intro Q0 hsz hfl0 hm0
    refine (syncMustConv_iff_all_nf_succ _).mpr (fun R hnf => ?_)
    cases RedStar.cases_head hnf.1 with
    | inl hEq =>
      exact False.elim (hnf.2 (.zero :: .zero :: Q0) (by rw [<- hEq]; exact SyncStep.comm [] [] Q0 .zero .zero))
    | inr hex =>
      match hex with
      | Exists.intro P1 (And.intro hs hred1) =>
        match syncStep_pair0_cases hfl0 hs with
        | Or.inl h00 =>
          exact ((syncMustConv_iff_all_nf_succ _).mp (syncMustConv_cons_zero (syncMustConv_cons_zero hm0))
            R (And.intro (by rw [h00] at hred1; exact hred1) hnf.2))
        | Or.inr (Or.inl (Exists.intro Q' (And.intro hP1 hQQ'))) =>
          have hsz' : syncProcCommSize Q' <= n :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (syncStep_commSize_lt _ _ hQQ') hsz)
          have hm' : SyncMustConv Q' := (syncMustConv_iff_all_nf_succ Q').mpr (fun S hnfS =>
            (syncMustConv_iff_all_nf_succ Q0).mp hm0 S (And.intro (RedStar.head hQQ' hnfS.1) hnfS.2))
          exact ((syncMustConv_iff_all_nf_succ _).mp (ih Q' hsz' (isFlatSync_step hQQ' hfl0) hm')
            R (And.intro (by rw [hP1] at hred1; exact hred1) hnf.2))
        | Or.inr (Or.inr (Or.inl hsucc)) => exact syncRedStar_preserves_succ hred1 hsucc
        | Or.inr (Or.inr (Or.inr hperm)) =>
          exact ((syncMustConv_iff_all_nf_succ _).mp
            (syncMustConv_perm hperm (syncMustConv_cons_zero (syncMustConv_cons_zero hm0)))
            R (And.intro hred1 hnf.2))

private theorem lockMustConv_drop_two_zeros {L : LockProc 2} {K : Store 2}
    (hm : LockMustConv 2 ([LockSubproc.mk [] .zero, LockSubproc.mk [] .zero] ++ L, K)) :
    LockMustConv 2 (L, K) := by
  refine (lockMustConv_iff_all_nf_succ (L, K)).mpr (fun cfg hnf => ?_)
  match cfg with
  | (Lnf, Cnf) =>
    have hred := lockRedStar_frame_left [LockSubproc.mk [] .zero, LockSubproc.mk [] .zero] hnf.1
    have hnf2 : IsNormalForm (LockStep 2) ([LockSubproc.mk [] .zero, LockSubproc.mk [] .zero] ++ Lnf, Cnf) := by
      apply isNormalForm_of_all_blocked
      intro sub hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      cases hmem with
      | inl hd => cases hd with | inl h => rw [h]; exact Or.inl rfl | inr h => rw [h]; exact Or.inl rfl
      | inr hl => exact (isNormalForm_iff_all_blocked Lnf Cnf).mp hnf.2 sub hl
    have hs := (lockMustConv_iff_all_nf_succ _).mp hm _ (And.intro hred hnf2)
    simp only [IsSuccLockCfg, IsSuccLock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    cases hs with
    | inl hd => cases hd with | inl h => cases h | inr h => cases h
    | inr hl => exact hl

private theorem not_syncMayConv_sendRecvSucc : Not (SyncMayConv [.send (.recv .succ), .recv .zero]) := by
  let Inv : SyncProc -> Prop := fun P =>
    P = [.send (.recv .succ), .recv .zero] \/ P = [.recv .succ, .zero]
  have hstep : forall A B : SyncProc, Inv A -> SyncStep A B -> Inv B := fun A B hA hs => by
    cases hA with
    | inr hdone =>
      have hn : Not (Membership.mem B (.succ)) /\ False := by
        cases hs with
        | comm pre mid post u1 u2 =>
          have hmem : Membership.mem (pre ++ [.send u1] ++ mid ++ [.recv u2] ++ post) (.send u1) := by simp
          rw [hdone] at hmem; simp at hmem
        | commSym pre mid post u1 u2 =>
          have hmem : Membership.mem (pre ++ [.recv u2] ++ mid ++ [.send u1] ++ post) (.send u1) := by simp
          rw [hdone] at hmem; simp at hmem
      exact False.elim hn.2
    | inl hstart =>
      cases hs with
      | comm pre mid post u1 u2 =>
        cases pre with
        | cons x pre' => cases pre' <;> simp at hstart
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hstart
          cases mid with
          | cons _ _ => simp at hstart
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hstart
            have hu1 : u1 = .recv .succ := by cases hstart.1; rfl
            have hu2 : u2 = .zero := by cases hstart.2.1; rfl
            subst hu1; subst hu2; right; simp [hstart.2.2]
      | commSym pre mid post u1 u2 =>
        cases pre with
        | nil => simp at hstart
        | cons x pre' => cases pre' with
          | cons _ _ => simp at hstart
          | nil => cases mid <;> simp at hstart
  have hred : forall A B : SyncProc, RedStar SyncStep A B -> Inv A -> Inv B := fun A B hr hA => by
    induction hr with | refl => exact hA | tail _ hs ih => exact hstep _ _ ih hs
  intro hmay
  match hmay with
  | Exists.intro Q (And.intro hPQ hsucc) =>
    cases hred _ Q hPQ (Or.inl rfl) with
    | inl h => rw [h] at hsucc; simp [IsSuccSync] at hsucc
    | inr h => rw [h] at hsucc; simp [IsSuccSync] at hsucc

/-- Proposition 5.16: For `k = 2`, blocking type `(P1, P2)` is impossible for a correct translation. -/
theorem prop_5_16_refute_p1_p2 {IS : Store 2} {tau : LockTranslation 2}
    (hcorr : CorrectTranslation 2 IS tau)
    (hb : HasBlockingPrefix IS tau.bang (.single 0))
    (hq : HasBlockingPrefix IS tau.ques (.single 1)) : False := by
  have hflat0 : FlatMustConvAt2 IS tau := flatMustConv_of_correct hcorr
  match cor_5_14_nontrivial_t1_t2_suffix hflat0 hb hq with
  | And.intro htakeB htakeQ =>
    match lem_4_1_full_execution IS tau hcorr with
    | Exists.intro K hpair =>
      have hK_ne : Exists fun k : Fin 2 => K k = false :=
        endsInTake_two_red_ne_tt htakeB htakeQ
          (by simpa [LockTranslation.transProc, LockTranslation.transSub] using hpair)
      have hpair_tr : RedStar (LockStep 2)
          ([LockSubproc.mk tau.bang .zero, LockSubproc.mk tau.ques .zero], IS)
          ([LockSubproc.mk [] .zero, LockSubproc.mk [] .zero], K) := by
        simpa [LockTranslation.transProc, LockTranslation.transSub] using hpair
      have hflatK : FlatMustConvAt2 K tau := fun Q hflQ hsmQ => by
        have hstep1 := lockRedStar_frame_right (tau.transProc Q) hpair
        rw [<- LockTranslation.transProc_append] at hstep1
        have hm1 : LockMustConv 2 (tau.transProc ([.send .zero, .recv .zero] ++ Q), IS) :=
          (hcorr _).2.mp (lem_5_15_flat_extension Q hflQ hsmQ)
        exact lockMustConv_drop_two_zeros (mustConv_of_redStar hm1 hstep1)
      have hblkQ : Exists fun iq => Exists fun rq => Exists fun Cq =>
          execOps K tau.ques .succ = ExecRes.blocked iq rq .succ Cq := by
        cases execOps_total K tau.ques .succ with
        | inr hex => exact hex
        | inl hex =>
          match hex with
          | Exists.intro C' hres =>
            exfalso
            let dorms : LockProc 2 := [LockSubproc.mk tau.ques .succ, LockSubproc.mk [] .zero]
            have h1 := @lockRedStar_zipWith_attachTail 2
              [LockSubproc.mk tau.bang .zero, LockSubproc.mk tau.ques .zero]
              [LockSubproc.mk [] .zero, LockSubproc.mk [] .zero] dorms IS K rfl hpair_tr
            have h2 := redStar_of_execOps_done [] [LockSubproc.mk [] .zero] K C' tau.ques .succ hres
            have hmay : LockMayConv 2 (tau.transProc [.send (.recv .succ), .recv .zero], IS) := by
              refine Exists.intro ([LockSubproc.mk [] .succ, LockSubproc.mk [] .zero], C') (And.intro ?_ ?_)
              . exact RedStar.trans (by simpa [dorms, LockTranslation.transProc, LockTranslation.transSub,
                  attachTail] using h1) (by simpa using h2)
              . simp [IsSuccLockCfg, IsSuccLock]
            exact not_syncMayConv_sendRecvSucc ((hcorr _).1.mpr hmay)
      have hblkB : Exists fun ib => Exists fun rb => Exists fun Cb =>
          execOps K tau.bang .succ = ExecRes.blocked ib rb .succ Cb := by
        cases execOps_total K tau.bang .succ with
        | inr hex => exact hex
        | inl hex =>
          match hex with
          | Exists.intro C' hres =>
            exfalso
            let dorms : LockProc 2 := [LockSubproc.mk [] .zero, LockSubproc.mk tau.bang .succ]
            have h1 := @lockRedStar_zipWith_attachTail 2
              [LockSubproc.mk tau.bang .zero, LockSubproc.mk tau.ques .zero]
              [LockSubproc.mk [] .zero, LockSubproc.mk [] .zero] dorms IS K rfl hpair_tr
            have h2 := redStar_of_execOps_done [LockSubproc.mk [] .zero] [] K C' tau.bang .succ hres
            have hmay : LockMayConv 2 (tau.transProc [.send .zero, .recv (.send .succ)], IS) := by
              refine Exists.intro ([LockSubproc.mk [] .zero, LockSubproc.mk [] .succ], C') (And.intro ?_ ?_)
              . exact RedStar.trans (by simpa [dorms, LockTranslation.transProc, LockTranslation.transSub,
                  attachTail] using h1) (by simpa using h2)
              . simp [IsSuccLockCfg, IsSuccLock]
            have hflip : Not (SyncMayConv [.send .zero, .recv (.send .succ)]) := fun hm =>
              not_syncMayConv_sendRecvSucc (by
                have hf := (syncConv_flip_iff [.send .zero, .recv (.send .succ)]).1.mpr hm
                have hf' : SyncMayConv [.recv .zero, .send (.recv .succ)] := by
                  simpa [flipSyncProc, flipSyncSub] using hf
                exact syncMayConv_perm
                  (List.Perm.swap (SyncSubproc.send (SyncSubproc.recv .succ)) (SyncSubproc.recv .zero) []) hf')
            exact hflip ((hcorr _).1.mpr hmay)
      have hnoT := lem_5_3_no_t1_t2_prefix IS tau hcorr
      match hblkB, hblkQ with
      | Exists.intro ib (Exists.intro rb (Exists.intro Cb hbK)),
        Exists.intro iq (Exists.intro rq (Exists.intro Cq hqK)) =>
        rcases execOps_blocked_decomp tau.bang K ib rb .succ Cb hbK with hsb | hdb
        . rcases execOps_blocked_decomp tau.ques K iq rq .succ Cq hqK with hsq | hdq
          . by_cases h : ib = iq
            . subst h
              exact prop_5_10_shifted hflatK (.single ib) (.single ib) hsb hsq
                (by cases fin2_cases ib with | inl h0 => simp [h0] | inr h1 => simp [h1])
            . have h0 := lem_4_5_single_init K tau.bang ib hsb
              have h1 := lem_4_5_single_init K tau.ques iq hsq
              match hK_ne with
              | Exists.intro k hk =>
                cases fin2_cases ib with
                | inl hib => subst hib; cases fin2_cases iq with
                  | inl hiq => exact h hiq.symm
                  | inr hiq => subst hiq; cases fin2_cases k with
                    | inl hk0 => rw [hk0, h0] at hk; cases hk
                    | inr hk1 => rw [hk1, h1] at hk; cases hk
                | inr hib => subst hib; cases fin2_cases iq with
                  | inr hiq => exact h hiq.symm
                  | inl hiq => subst hiq; cases fin2_cases k with
                    | inl hk0 => rw [hk0, h1] at hk; cases hk
                    | inr hk1 => rw [hk1, h0] at hk; cases hk
          . by_cases h : ib = iq
            . subst h
              exact prop_5_10_shifted hflatK (.single ib) (.double ib) hsb hdq
                (by cases fin2_cases ib with | inl h0 => simp [h0] | inr h1 => simp [h1])
            . exact lem_5_11_single_double_shifted hflatK ib iq h hsb hdq
        . rcases execOps_blocked_decomp tau.ques K iq rq .succ Cq hqK with hsq | hdq
          . by_cases h : ib = iq
            . subst h
              exact prop_5_10_shifted hflatK (.double ib) (.single ib) hdb hsq
                (by cases fin2_cases ib with | inl h0 => simp [h0] | inr h1 => simp [h1])
            . exact lem_5_11_double_single_shifted hflatK ib iq h hdb hsq
          . exact prop_5_9_shifted hflatK hnoT ib iq hdb hdq

/-- Theorem 5.17 (`Section 5`, master `k = 2` impossibility): For every initial two-lock
    store `IS : Store 2` and every compositional translation `tau : LockTranslation 2`,
    `tau` is not correct into `LOCKSIMPLE_{2, IS}`. -/
theorem thm_5_17_two_lock_impossible (IS : Store 2) (tau : LockTranslation 2) :
    Not (CorrectTranslation 2 IS tau) := by
  intro hcorr
  have hf := flatMustConv_of_correct hcorr
  have hno := lem_5_3_no_t1_t2_prefix IS tau hcorr
  match lem_4_4_has_blocking_type IS tau hcorr with
  | Exists.intro bt (And.intro hb hq) =>
    cases hbtB : bt.bang with
    | double ib => cases hbtQ : bt.ques with
      | double iq =>
        rw [hbtB] at hb; rw [hbtQ] at hq
        exact prop_5_9_shifted hf hno ib iq hb hq
      | single iq =>
        rw [hbtB] at hb; rw [hbtQ] at hq
        by_cases h : ib = iq
        . subst h
          exact prop_5_10_shifted hf (.double ib) (.single ib) hb hq
            (by cases fin2_cases ib with | inl h0 => simp [h0] | inr h1 => simp [h1])
        . exact lem_5_11_double_single_shifted hf ib iq h hb hq
    | single ib => cases hbtQ : bt.ques with
      | double iq =>
        rw [hbtB] at hb; rw [hbtQ] at hq
        by_cases h : ib = iq
        . subst h
          exact prop_5_10_shifted hf (.single ib) (.double ib) hb hq
            (by cases fin2_cases ib with | inl h0 => simp [h0] | inr h1 => simp [h1])
        . exact lem_5_11_single_double_shifted hf ib iq h hb hq
      | single iq =>
        rw [hbtB] at hb; rw [hbtQ] at hq
        cases fin2_cases ib with
        | inl hib0 =>
          subst hib0
          cases fin2_cases iq with
          | inl hiq0 =>
            subst hiq0; exact prop_5_10_shifted hf (.single 0) (.single 0) hb hq (by simp)
          | inr hiq1 => subst hiq1; exact prop_5_16_refute_p1_p2 hcorr hb hq
        | inr hib1 =>
          subst hib1
          cases fin2_cases iq with
          | inl hiq0 =>
            subst hiq0
            exact prop_5_16_refute_p1_p2 (correctTranslation_flipBangQues hcorr) hq hb
          | inr hiq1 =>
            subst hiq1; exact prop_5_10_shifted hf (.single 1) (.single 1) hb hq (by simp)

/-- Theorem 5.17 (`Appendix B`, generalized blocking `BP in {b, n}^2`): Every compositional
    translation from `SYNCSIMPLE` into any `2`-lock blocking-pattern language
    `LOCKSIMPLE_{2, BP, IS}` is incorrect. -/
theorem thm_5_17_gen_blocking_impossible (BP : BlockingPattern 2) (IS : Store 2)
    (tau : LockTranslation 2) : Not (CorrectGenTranslation 2 BP IS tau) := by
  intro hcorr
  exact thm_5_17_two_lock_impossible (stdStore BP IS) (stdTrans BP tau)
    ((theorem_b_4_standardization 2 BP IS tau).mp hcorr)

end PNP.SchmidtSabel21
