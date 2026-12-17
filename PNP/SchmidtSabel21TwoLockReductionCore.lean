/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchmidtSabel21OneLockAndBlockingTypesCore
import PNP.SchmidtSabel21ThreeLockTranslationTheorem

/-!
# Schmidt-Schauss and Sabel (2021): Two-Lock Reduction Core (Section 5.1-5.2)

This module formalizes same-lock and double-prefix reduction helpers for two-lock
impossibility from:
- Manfred Schmidt-Schauss and David Sabel,
  *"Minimal Translations from Synchronous Communication to Synchronizing Locks"*,
  *EXPRESS/SOS 2021*, EPTCS Vol. 339, pp. 59-75 (`doi:10.4204/EPTCS.339.7`,
  `arXiv:2108.11226v1`; Extended Version `arXiv:2107.14651v2`).

All code uses pure Lean 4 core (`ml = 0`, `R = 0`, zero Mathlib imports).
-/

set_option autoImplicit false

namespace PNP.SchmidtSabel21

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Deadlock Combinators, Proposition 5.10, and Proposition 5.1 -/

/-- Deadlock refutation helper against `FlatMustConvAt2`. -/
theorem flat_deadlock_contra {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) {P : SyncProc} (hflat : IsFlatSync P) (hmust : SyncMustConv P)
    {L : LockProc 2} {C : Store 2} (hred : RedStar (LockStep 2) (tau.transProc P, K) (L, C))
    (hnf : forall sub : LockSubproc 2, Membership.mem L sub ->
      (sub.ops = [] /\ sub.term = .zero) \/
      Exists fun i => Exists fun rest => sub.ops = .put i :: rest /\ C i = true) :
    False := by
  have hnf' : IsNormalForm (LockStep 2) (L, C) := by
    apply isNormalForm_of_all_blocked
    intro sub hmem
    match hnf sub hmem with
    | Or.inl h => exact Or.inl h.1
    | Or.inr h => exact Or.inr h
  have hnot : Not (IsSuccLockCfg (L, C)) := by
    intro hs
    simp only [IsSuccLockCfg, IsSuccLock] at hs
    match hnf (LockSubproc.mk [] .succ) hs with
    | Or.inl h => cases h.2
    | Or.inr (Exists.intro _ (Exists.intro _ (And.intro hop _))) => cases hop
  exact lockDeadlock_not_mustConv hred hnf' hnot (hf P hflat hmust)

/-- Preserves unaffected lock under `NoOpOn` blocking execution. -/
theorem execOps_noOpOn_blocked_preserves {k : Nat} {i : Fin k}
    {ops rest : List (LockOp k)} {C C' : Store k} {bi : Fin k} {t : Terminal}
    (hno : NoOpOn i ops) (h : execOps C ops t = ExecRes.blocked bi rest t C') :
    C' i = C i /\ Not (bi = i) := by
  induction ops generalizing C with
  | nil => simp [execOps] at h
  | cons op xs ih =>
    have hhd := hno op (by simp)
    have htl : NoOpOn i xs := fun o ho => hno o (List.mem_cons_of_mem op ho)
    cases op with
    | put j =>
      have hne : Not (j = i) := fun heq => hhd.1 (congrArg LockOp.put heq)
      simp only [execOps] at h
      cases hcj : C j
      . rw [hcj] at h; simp only [Bool.false_eq_true, ite_false] at h
        match ih htl h with
        | And.intro hp hbi =>
          have hni : Not (i = j) := fun heq => hne heq.symm
          rw [hp]; simp [Store.set, hni, hbi]
      . rw [hcj] at h; simp only [ite_true, ExecRes.blocked.injEq] at h
        match h with
        | And.intro hji (And.intro _ (And.intro _ hCC')) =>
          subst hji; subst hCC'; exact And.intro rfl hne
    | take j =>
      have hne : Not (j = i) := fun heq => hhd.2 (congrArg LockOp.take heq)
      simp only [execOps] at h
      match ih htl h with
      | And.intro hp hbi =>
        have hni : Not (i = j) := fun heq => hne heq.symm
        rw [hp]; simp [Store.set, hni, hbi]

private theorem deadlock_of_block0_then_noOp_put0 {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) (btB : BlockingSubType 2) (hbl : btB.lock = 0)
    (hb : HasBlockingPrefix K tau.bang btB) (q0 qs : List (LockOp 2))
    (hqeq : tau.ques = q0 ++ [.put 0] ++ qs) (hqno : NoOpOn 0 q0) : False := by
  match hasBlockingPrefix_execOps K tau.bang btB .succ hb with
  | Exists.intro restB (Exists.intro C1 (And.intro hblkB hC1full)) =>
    rw [hbl] at hblkB hC1full
    have hredB := (redStar_of_execOps_blocked [] [tau.transSub (.recv .zero)]
      K C1 tau.bang restB 0 .succ hblkB).2
    have hqblk : Exists fun bq => Exists fun rq => Exists fun C2 =>
        execOps C1 tau.ques .zero = ExecRes.blocked bq rq .zero C2 /\ C2 0 = true := by
      rw [hqeq]
      match execOps_prefix_cases C1 q0 (.put 0 :: qs) .zero with
      | Or.inl (Exists.intro C2 (And.intro hq1 hqapp)) =>
        have hC20 : C2 0 = true := by rw [execOps_noOpOn_preserves hqno hq1, hC1full]
        refine Exists.intro 0 (Exists.intro qs (Exists.intro C2 (And.intro ?_ hC20)))
        simp [List.append_assoc, hqapp, execOps, hC20]
      | Or.inr (Exists.intro bi (Exists.intro br (Exists.intro C2
          (And.intro hq1 (And.intro hqapp _))))) =>
        have hC20 : C2 0 = true := by rw [(execOps_noOpOn_blocked_preserves hqno hq1).1, hC1full]
        exact Exists.intro bi (Exists.intro (br ++ .put 0 :: qs) (Exists.intro C2
          (And.intro (by simp [List.append_assoc, hqapp]) hC20)))
    match hqblk with
    | Exists.intro bq (Exists.intro rq (Exists.intro C2 (And.intro hblkQ hC20))) =>
      match redStar_of_execOps_blocked [LockSubproc.mk (.put 0 :: restB) .succ] []
          C1 C2 tau.ques rq bq .zero hblkQ with
      | And.intro hC2bq hredQ =>
        have hred : RedStar (LockStep 2) (tau.transProc [.send .succ, .recv .zero], K)
            ([LockSubproc.mk (.put 0 :: restB) .succ, LockSubproc.mk (.put bq :: rq) .zero],
              C2) := by
          have h0 : [tau.transSub (.send .succ), tau.transSub (.recv .zero)] =
              tau.transProc [.send .succ, .recv .zero] := rfl
          rw [<- h0]
          exact RedStar.trans (by simpa [LockTranslation.transSub] using hredB)
            (by simpa [LockTranslation.transSub] using hredQ)
        refine flat_deadlock_contra hf
          (@isFlatSync_pair (.send .succ) (.recv .zero) trivial trivial)
          (syncMustConv_succ_left .zero) hred ?_
        intro sub hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        cases hmem with
        | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro restB (And.intro rfl hC20)))
        | inr h2 => rw [h2]; exact Or.inr (Exists.intro bq (Exists.intro rq (And.intro rfl hC2bq)))

private theorem prop_5_10_same0_single {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) (btB : BlockingSubType 2) (hbl : btB.lock = 0)
    (hb : HasBlockingPrefix K tau.bang btB) (hq : HasBlockingPrefix K tau.ques (.single 0)) :
    False := by
  match hq with
  | Exists.intro q1 (Exists.intro q2 (And.intro hqeq (And.intro hqno _))) =>
    exact deadlock_of_block0_then_noOp_put0 hf btB hbl hb q1 q2 hqeq hqno

/-- Proposition 5.10 (shifted store version): None of `(P1 P1, P1)`, `(P1, P1 P1)`, `(P1, P1)`
    nor their lock-`1` counterparts `(P2 P2, P2)`, `(P2, P2 P2)`, `(P2, P2)` can occur under
    `FlatMustConvAt2 K tau`. -/
theorem prop_5_10_shifted {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) (btB btQ : BlockingSubType 2)
    (hb : HasBlockingPrefix K tau.bang btB) (hq : HasBlockingPrefix K tau.ques btQ)
    (hcase : (btB = .double 0 /\ btQ = .single 0) \/
             (btB = .single 0 /\ btQ = .double 0) \/
             (btB = .single 0 /\ btQ = .single 0) \/
             (btB = .double 1 /\ btQ = .single 1) \/
             (btB = .single 1 /\ btQ = .double 1) \/
             (btB = .single 1 /\ btQ = .single 1)) : False := by
  match hcase with
  | Or.inl (And.intro h1 h2) =>
    rw [h1] at hb; rw [h2] at hq; exact prop_5_10_same0_single hf (.double 0) rfl hb hq
  | Or.inr (Or.inl (And.intro h1 h2)) =>
    rw [h1] at hb; rw [h2] at hq
    exact prop_5_10_same0_single (flatMustConv_flip hf) (.double 0) rfl hq hb
  | Or.inr (Or.inr (Or.inl (And.intro h1 h2))) =>
    rw [h1] at hb; rw [h2] at hq; exact prop_5_10_same0_single hf (.single 0) rfl hb hq
  | Or.inr (Or.inr (Or.inr (Or.inl (And.intro h1 h2)))) =>
    rw [h1] at hb; rw [h2] at hq
    exact prop_5_10_same0_single (flatMustConv_swap2 hf) (.double 0) rfl
      (by simpa [LockTranslation.swapLocks2, BlockingSubType.swap2, swapFin2]
        using hasBlockingPrefix_swap2 hb)
      (by simpa [LockTranslation.swapLocks2, BlockingSubType.swap2, swapFin2]
        using hasBlockingPrefix_swap2 hq)
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro h1 h2))))) =>
    rw [h1] at hb; rw [h2] at hq
    exact prop_5_10_same0_single (flatMustConv_flip (flatMustConv_swap2 hf)) (.double 0) rfl
      (by simpa [LockTranslation.flipBangQues, LockTranslation.swapLocks2,
        BlockingSubType.swap2, swapFin2] using hasBlockingPrefix_swap2 hq)
      (by simpa [LockTranslation.flipBangQues, LockTranslation.swapLocks2,
        BlockingSubType.swap2, swapFin2] using hasBlockingPrefix_swap2 hb)
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro h1 h2))))) =>
    rw [h1] at hb; rw [h2] at hq
    exact prop_5_10_same0_single (flatMustConv_swap2 hf) (.single 0) rfl
      (by simpa [LockTranslation.swapLocks2, BlockingSubType.swap2, swapFin2]
        using hasBlockingPrefix_swap2 hb)
      (by simpa [LockTranslation.swapLocks2, BlockingSubType.swap2, swapFin2]
        using hasBlockingPrefix_swap2 hq)

private theorem prop_5_1_take0_prefix {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hb : HasBlockingPrefix K tau.bang (.double 0))
    (hq : HasBlockingPrefix K tau.ques (.double 0)) :
    Exists fun q0 => Exists fun qs =>
      tau.ques = q0 ++ [.take 0] ++ qs /\ NoOpOn 0 q0 := by
  match splitAtLock 0 tau.ques with
  | Or.inl hno0 =>
    match hq with
    | Exists.intro r1 (Exists.intro _ (Exists.intro _ (And.intro hqeq _))) =>
      have hmem : Membership.mem tau.ques (.put 0) := by rw [hqeq]; simp
      exact False.elim ((hno0 (.put 0) hmem).1 rfl)
  | Or.inr (Exists.intro q0 (Exists.intro op0 (Exists.intro qs
      (And.intro hqeq (And.intro hqno hop0))))) =>
    cases hop0 with
    | inl hput0 =>
      subst hput0
      exact False.elim (deadlock_of_block0_then_noOp_put0 hf (.double 0) rfl hb q0 qs hqeq hqno)
    | inr htake0 => subst htake0; exact Exists.intro q0 (Exists.intro qs (And.intro hqeq hqno))

private theorem noOpOn01_eq_nil {ops : List (LockOp 2)} (h0 : NoOpOn 0 ops)
    (h1 : NoOpOn 1 ops) : ops = [] := by
  cases ops with
  | nil => rfl
  | cons op _ =>
    cases op with
    | put j =>
      cases fin2_cases j with
      | inl hj => exact False.elim ((h0 (.put j) (by simp)).1 (congrArg LockOp.put hj))
      | inr hj => exact False.elim ((h1 (.put j) (by simp)).1 (congrArg LockOp.put hj))
    | take j =>
      cases fin2_cases j with
      | inl hj => exact False.elim ((h0 (.take j) (by simp)).2 (congrArg LockOp.take hj))
      | inr hj => exact False.elim ((h1 (.take j) (by simp)).2 (congrArg LockOp.take hj))

private theorem prefix_noOpOn_of_eq {k : Nat} {j : Fin k}
    (a b c d : List (LockOp k)) (heq : a ++ b = c ++ d)
    (hle : a.length <= c.length) (hno : NoOpOn j c) : NoOpOn j a := by
  induction a generalizing c with
  | nil => intro _ ho; simp at ho
  | cons x xs ih =>
    cases c with
    | nil => simp at hle
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have hxs : NoOpOn j xs := ih ys heq.2 (by simp at hle; omega)
        (fun o ho => hno o (List.mem_cons_of_mem y ho))
      intro o ho
      cases List.mem_cons.mp ho with
      | inl hx => rw [hx, heq.1]; exact hno y (by simp)
      | inr hm => exact hxs o hm

private theorem execOps_double0_same_suffix {K C1 : Store 2} {tau : LockTranslation 2}
    (hq : HasBlockingPrefix K tau.ques (.double 0))
    (pref suff : List (LockOp 2)) (heq : tau.ques = pref ++ suff)
    (hK : Exists fun D => execOps K pref .succ = ExecRes.done .succ D /\
      execOps C1 pref .succ = ExecRes.done .succ D) :
    Exists fun rq => Exists fun C2 =>
      execOps C1 tau.ques .succ = ExecRes.blocked 0 rq .succ C2 /\ C2 0 = true := by
  match hasBlockingPrefix_execOps K tau.ques (.double 0) .succ hq, hK with
  | Exists.intro rq (Exists.intro C2 (And.intro hblk hC2)),
    Exists.intro D (And.intro hKp hC1p) =>
    rw [heq] at hblk; rw [heq]
    rw [execOps_append K D pref suff .succ hKp] at hblk
    rw [execOps_append C1 D pref suff .succ hC1p]
    exact Exists.intro rq (Exists.intro C2 (And.intro hblk hC2))

private theorem execOps_double0_same_noOp0_suffix {K C1 D1 D2 : Store 2} {tau : LockTranslation 2}
    (hq : HasBlockingPrefix K tau.ques (.double 0))
    (p0 pre suf : List (LockOp 2))
    (hqeq : tau.ques = p0 ++ pre ++ [.take 0] ++ suf)
    (hp1 : execOps K p0 .succ = ExecRes.done .succ D1)
    (hp2 : execOps C1 p0 .succ = ExecRes.done .succ D2)
    (hno : NoOpOn 0 pre) (hagree : forall i, Not (i = 0) -> D1 i = D2 i) :
    Exists fun rq => Exists fun C2 =>
      execOps C1 tau.ques .succ = ExecRes.blocked 0 rq .succ C2 /\ C2 0 = true := by
  match hasBlockingPrefix_execOps K tau.ques (.double 0) .succ hq with
  | Exists.intro w1 (Exists.intro w2 (And.intro hblkK _)) =>
    have hq1 : tau.ques = p0 ++ (pre ++ [.take 0] ++ suf) := by
      rw [hqeq]; simp [List.append_assoc]
    have hblkK' : execOps D1 (pre ++ [.take 0] ++ suf) .succ = ExecRes.blocked 0 w1 .succ w2 := by
      dsimp only [BlockingSubType.lock] at hblkK
      rw [hq1] at hblkK
      have hsub := execOps_append K D1 p0 (pre ++ [.take 0] ++ suf) .succ hp1
      rw [hsub] at hblkK
      exact hblkK
    match execOps_prefix_cases D1 pre (.take 0 :: suf) .succ with
    | Or.inr (Exists.intro bi (Exists.intro br (Exists.intro Dk (And.intro hq0k (And.intro happ _))))) =>
      have happ' : execOps D1 (pre ++ [.take 0] ++ suf) .succ =
          ExecRes.blocked bi (br ++ .take 0 :: suf) .succ Dk := by simpa [List.append_assoc] using happ
      rw [happ'] at hblkK'; simp only [ExecRes.blocked.injEq] at hblkK'
      have hbi : bi = 0 := hblkK'.1; subst hbi
      exact False.elim ((execOps_noOpOn_blocked_preserves hno hq0k).2 rfl)
    | Or.inl (Exists.intro Dk (And.intro hq0k _)) =>
      match (execOps_noOpOn_eq_on hno hagree .succ).1 Dk hq0k with
      | Exists.intro Dc (And.intro hq0c hDc_ag) =>
        have hDk0 : Store.set Dk 0 false = Store.set Dc 0 false := by
          funext i; cases fin2_cases i with
          | inl h0 => rw [h0]; simp [Store.set]
          | inr h1 => simp [Store.set, h1, hDc_ag 1 (by decide)]
        refine execOps_double0_same_suffix hq (p0 ++ pre ++ [.take 0]) suf (by rw [hqeq]) ?_
        refine Exists.intro (Store.set Dk 0 false) (And.intro ?_ ?_)
        . have ha : execOps K (p0 ++ pre ++ [.take 0]) .succ =
              execOps D1 (pre ++ [.take 0]) .succ := by
            simpa [List.append_assoc] using execOps_append K D1 p0 (pre ++ [.take 0]) .succ hp1
          rw [ha, execOps_append D1 Dk pre [.take 0] .succ hq0k]; rfl
        . have ha : execOps C1 (p0 ++ pre ++ [.take 0]) .succ =
              execOps D2 (pre ++ [.take 0]) .succ := by
            simpa [List.append_assoc] using execOps_append C1 D2 p0 (pre ++ [.take 0]) .succ hp2
          rw [ha, execOps_append D2 Dc pre [.take 0] .succ hq0c, hDk0]; rfl

private theorem execOps_block_before_put1 {K C1 : Store 2} {tau : LockTranslation 2}
    (hq : HasBlockingPrefix K tau.ques (.double 0))
    (xs suf : List (LockOp 2)) (heq : tau.ques = .take 0 :: xs ++ [.put 1] ++ suf)
    (hno1 : NoOpOn 1 xs) (hK1 : K 1 = true) (_hC10 : C1 0 = true) :
    Exists fun rq => Exists fun C2 =>
      execOps C1 tau.ques .succ = ExecRes.blocked 0 rq .succ C2 /\ C2 0 = true := by
  match hasBlockingPrefix_execOps K tau.ques (.double 0) .succ hq with
  | Exists.intro rq (Exists.intro C2 (And.intro hblk _)) =>
    have hD0 : (Store.set K 0 false) 0 = (Store.set C1 0 false) 0 := by
      simp [Store.set]
    have hblk' : execOps (Store.set K 0 false) (xs ++ [.put 1] ++ suf) .succ =
        ExecRes.blocked 0 rq .succ C2 := by
      rw [heq] at hblk; exact hblk
    match execOps_prefix_cases (Store.set K 0 false) xs (.put 1 :: suf) .succ with
    | Or.inl (Exists.intro D (And.intro hxs happ)) =>
      have happ' : execOps (Store.set K 0 false) (xs ++ [.put 1] ++ suf) .succ =
          execOps D (.put 1 :: suf) .succ := by simpa [List.append_assoc] using happ
      have hD1 : D 1 = true := by rw [execOps_noOpOn_preserves hno1 hxs]; simp [Store.set, hK1]
      rw [happ'] at hblk'
      simp only [execOps, hD1, ite_true, ExecRes.blocked.injEq] at hblk'
      cases hblk'.1
    | Or.inr (Exists.intro bi (Exists.intro br (Exists.intro D (And.intro hxs (And.intro happ _))))) =>
      have happ' : execOps (Store.set K 0 false) (xs ++ [.put 1] ++ suf) .succ =
          ExecRes.blocked bi (br ++ .put 1 :: suf) .succ D := by
        simpa [List.append_assoc] using happ
      rw [happ'] at hblk'; simp only [ExecRes.blocked.injEq] at hblk'
      have hbi : bi = 0 := hblk'.1; subst hbi
      match (execOps_noOpOn_eq_on hno1 (C := Store.set K 0 false) (D := Store.set C1 0 false)
          (fun i hi => by
            cases fin2_cases i with | inl h0 => rw [h0, hD0] | inr h1 => exact False.elim (hi h1))
          .succ).2 0 br D hxs with
      | Exists.intro D' (And.intro hxs' (And.intro _ hD'agree)) =>
        have hD'0 : D' 0 = true := by
          rw [<- hD'agree 0 (by decide)]
          exact (redStar_of_execOps_blocked [] [] (Store.set K 0 false) D xs br 0 .succ hxs).1
        refine Exists.intro (br ++ .put 1 :: suf) (Exists.intro D' (And.intro ?_ hD'0))
        rw [heq]; simp only [List.cons_append, execOps]
        match execOps_prefix_cases (Store.set C1 0 false) xs (.put 1 :: suf) .succ with
        | Or.inl (Exists.intro E (And.intro hE _)) => rw [hE] at hxs'; cases hxs'
        | Or.inr (Exists.intro bi2 (Exists.intro br2 (Exists.intro E
            (And.intro hE (And.intro hEapp _))))) =>
          rw [hE] at hxs'; simp only [ExecRes.blocked.injEq] at hxs'
          match hxs' with
          | And.intro h0 (And.intro hbr (And.intro _ hDE)) =>
            subst h0; subst hbr; subst hDE
            simpa [List.append_assoc] using hEapp

private theorem prop_5_1_c1_full_second {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (_hb : HasBlockingPrefix K tau.bang (.double 0))
    (hq : HasBlockingPrefix K tau.ques (.double 0))
    {q0 qs : List (LockOp 2)} (hqeq : tau.ques = q0 ++ [.take 0] ++ qs) (hqno : NoOpOn 0 q0)
    {C1 : Store 2} {restB : List (LockOp 2)}
    (hredB : RedStar (LockStep 2)
      ([tau.transSub (.send .zero), tau.transSub (.recv .succ)], K)
      ([LockSubproc.mk (.put 0 :: restB) .zero, tau.transSub (.recv .succ)], C1))
    (hC10 : C1 0 = true) :
    C1 1 = true := by
  by_cases hC11 : C1 1 = true
  . exact hC11
  . have hC11f : C1 1 = false := Bool.eq_false_iff.mpr hC11
    have hqblk : Exists fun rq => Exists fun C2 =>
        execOps C1 tau.ques .succ = ExecRes.blocked 0 rq .succ C2 /\ C2 0 = true := by
      cases hK1 : K 1
      . exact execOps_double0_same_noOp0_suffix hq [] q0 qs (by simpa using hqeq) rfl rfl hqno
          (fun i hi => by
            cases fin2_cases i with
            | inl h0 => exact False.elim (hi h0)
            | inr h1 => rw [h1, hK1, hC11f])
      . match splitAtLock 1 tau.ques with
        | Or.inl hno1 =>
          -- both q0 ++ [.take 0] ++ qs and NoOpOn 1 tau.ques => q0 = []
          have hno1q : NoOpOn 1 q0 := fun o ho =>
            hno1 o (by rw [hqeq]; simp [List.mem_append, ho])
          have hq0nil : q0 = [] := noOpOn01_eq_nil hqno hno1q
          rw [hq0nil, List.nil_append, List.cons_append] at hqeq
          have hno1qs : NoOpOn 1 qs := fun o ho =>
            hno1 o (by rw [hqeq]; simp [ho])
          match hasBlockingPrefix_execOps K tau.ques (.double 0) .succ hq with
          | Exists.intro rq (Exists.intro C2 (And.intro hblk _)) =>
            have hblk' : execOps (Store.set K 0 false) qs .succ =
                ExecRes.blocked 0 rq .succ C2 := by rw [hqeq] at hblk; exact hblk
            have hD0 : (Store.set K 0 false) 0 = (Store.set C1 0 false) 0 := by
              rw [Store.set_self, Store.set_self]
            match (execOps_noOpOn_eq_on hno1qs (C := Store.set K 0 false) (D := Store.set C1 0 false)
                (fun i hi => by
                  cases fin2_cases i with | inl h0 => rw [h0, hD0] | inr h1 => exact False.elim (hi h1))
                .succ).2 0 rq C2 hblk' with
            | Exists.intro D' (And.intro hqsc hDag) =>
              have hD'0 : D' 0 = true := by
                rw [<- hDag.2 0 (by decide)]
                exact (redStar_of_execOps_blocked [] [] (Store.set K 0 false) C2 qs rq 0 .succ hblk').1
              refine Exists.intro rq (Exists.intro D' (And.intro ?_ hD'0))
              rw [hqeq]; simp [execOps, hqsc]
        | Or.inr (Exists.intro pre (Exists.intro op2 (Exists.intro suf
            (And.intro hqeq1 (And.intro hnopre hop2))))) =>
          have hq1_prefix : NoOpOn 1 q0 -> q0 = [] := noOpOn01_eq_nil hqno
          by_cases hlt : pre.length < q0.length
          . have hpre_no0 : NoOpOn 0 pre := prefix_noOpOn_of_eq
                pre ([op2] ++ suf) q0 ([.take 0] ++ qs)
                (by simpa [List.append_assoc] using (hqeq1.symm.trans hqeq)) (Nat.le_of_lt hlt) hqno
            have hprenil : pre = [] := noOpOn01_eq_nil hpre_no0 hnopre
            rw [hprenil, List.nil_append] at hqeq1
            cases hop2 with
            | inl hput1 =>
              subst hput1
              match hasBlockingPrefix_execOps K tau.ques (.double 0) .succ hq with
              | Exists.intro _ (Exists.intro _ (And.intro hblk _)) =>
                rw [hqeq1] at hblk; simp [execOps, hK1] at hblk; cases hblk.1
            | inr htake1 =>
              subst htake1
              cases hq0c : q0 with
              | nil => rw [hq0c] at hlt; simp at hlt
              | cons q0h q0' =>
                have hq0h : q0h = .take 1 := by
                  have hc := congrArg List.head? (hqeq.symm.trans hqeq1)
                  rw [hq0c] at hc; simp at hc; exact hc
                subst hq0h
                have hq0'no : NoOpOn 0 q0' := fun o ho =>
                  hqno o (by rw [hq0c]; exact List.mem_cons_of_mem _ ho)
                exact execOps_double0_same_noOp0_suffix hq [.take 1] q0' qs
                  (by rw [hqeq, hq0c]; simp [List.append_assoc]) rfl rfl hq0'no
                  (fun i hi => by
                    cases fin2_cases i with
                    | inl h0 => exact False.elim (hi h0)
                    | inr h1 => simp [Store.set, h1])
          . have hle : q0.length <= pre.length := by omega
            have hq0no1 : NoOpOn 1 q0 := prefix_noOpOn_of_eq
              q0 ([.take 0] ++ qs) pre ([op2] ++ suf)
              (by simpa [List.append_assoc] using (hqeq.symm.trans hqeq1)) hle hnopre
            have hq0nil : q0 = [] := hq1_prefix hq0no1
            rw [hq0nil, List.nil_append, List.cons_append] at hqeq
            cases hpre : pre with
            | nil =>
              rw [hpre, List.nil_append] at hqeq1
              have h := hqeq.symm.trans hqeq1
              simp at h
              cases hop2 with | inl he => rw [he] at h; cases h.1 | inr he => rw [he] at h; cases h.1
            | cons p0 xs =>
              have hp0 : p0 = .take 0 := by
                have hc := congrArg List.head? (hqeq.symm.trans hqeq1)
                rw [hpre] at hc; simp at hc; exact hc.symm
              subst hp0
              have heq_xs : tau.ques = .take 0 :: xs ++ [op2] ++ suf := by rw [hqeq1, hpre]
              have hnoxs : NoOpOn 1 xs := fun o ho =>
                hnopre o (by rw [hpre]; exact List.mem_cons_of_mem _ ho)
              cases hop2 with
              | inl hput1 =>
                subst hput1
                exact execOps_block_before_put1 hq xs suf
                  (by simpa [List.append_assoc] using heq_xs) hnoxs hK1 hC10
              | inr htake1 =>
                subst htake1
                match hasBlockingPrefix_execOps K tau.ques (.double 0) .succ hq with
                | Exists.intro rq (Exists.intro C2 (And.intro hblk _)) =>
                  dsimp only [BlockingSubType.lock] at hblk
                  have hblk' : execOps (Store.set K 0 false) (xs ++ [.take 1] ++ suf) .succ =
                      ExecRes.blocked 0 rq .succ C2 := by
                    rw [heq_xs] at hblk
                    simpa [List.cons_append, List.append_assoc, execOps] using hblk
                  match execOps_prefix_cases (Store.set K 0 false) xs (.take 1 :: suf) .succ with
                  | Or.inr (Exists.intro bi (Exists.intro br (Exists.intro D (And.intro hxs (And.intro happ _))))) =>
                    have happ' : execOps (Store.set K 0 false) (xs ++ [.take 1] ++ suf) .succ =
                        ExecRes.blocked bi (br ++ .take 1 :: suf) .succ D := by simpa [List.append_assoc] using happ
                    rw [happ'] at hblk'; simp only [ExecRes.blocked.injEq] at hblk'
                    have hbi : bi = 0 := hblk'.1; subst hbi
                    have hD0 : (Store.set K 0 false) 0 = (Store.set C1 0 false) 0 := by
                      rw [Store.set_self, Store.set_self]
                    match (execOps_noOpOn_eq_on hnoxs (C := Store.set K 0 false)
                        (D := Store.set C1 0 false) (fun i hi => by
                          cases fin2_cases i with | inl h0 => rw [h0, hD0] | inr h1 => exact False.elim (hi h1))
                        .succ).2 0 br D hxs with
                    | Exists.intro D' (And.intro hxs' hDag) =>
                      have hD'0 : D' 0 = true := by
                        rw [<- hDag.2 0 (by decide)]
                        exact (redStar_of_execOps_blocked [] [] (Store.set K 0 false) D xs br 0 .succ hxs).1
                      refine Exists.intro (br ++ .take 1 :: suf) (Exists.intro D' (And.intro ?_ hD'0))
                      rw [heq_xs]; simp only [List.cons_append, execOps]
                      match execOps_prefix_cases (Store.set C1 0 false) xs (.take 1 :: suf) .succ with
                      | Or.inl (Exists.intro E (And.intro hE _)) => rw [hE] at hxs'; cases hxs'
                      | Or.inr (Exists.intro bi2 (Exists.intro br2 (Exists.intro E
                          (And.intro hE (And.intro hEapp _))))) =>
                        rw [hE] at hxs'; simp only [ExecRes.blocked.injEq] at hxs'
                        match hxs' with
                        | And.intro h0 (And.intro hbr (And.intro _ hDE)) =>
                          subst h0; subst hbr; subst hDE
                          simpa [List.append_assoc] using hEapp
                  | Or.inl (Exists.intro Dk (And.intro hxs _)) =>
                    have hD0 : (Store.set K 0 false) 0 = (Store.set C1 0 false) 0 := by
                      rw [Store.set_self, Store.set_self]
                    match (execOps_noOpOn_eq_on hnoxs (C := Store.set K 0 false)
                        (D := Store.set C1 0 false) (fun i hi => by
                          cases fin2_cases i with | inl h0 => rw [h0, hD0] | inr h1 => exact False.elim (hi h1))
                        .succ).1 Dk hxs with
                    | Exists.intro Dc (And.intro hxsc hDag) =>
                      have hDk0 : Store.set Dk 1 false = Store.set Dc 1 false := by
                        funext i; cases fin2_cases i with
                        | inl h0 => simp [Store.set, h0, hDag 0 (by decide)]
                        | inr h1 => rw [h1]; simp [Store.set]
                      refine execOps_double0_same_suffix hq (.take 0 :: xs ++ [.take 1]) suf
                        (by rw [heq_xs]) ?_
                      refine Exists.intro (Store.set Dk 1 false) (And.intro ?_ ?_)
                      . simp only [List.cons_append, execOps]
                        rw [execOps_append (Store.set K 0 false) Dk xs [.take 1] .succ hxs]; rfl
                      . simp only [List.cons_append, execOps]
                        rw [execOps_append (Store.set C1 0 false) Dc xs [.take 1] .succ hxsc, hDk0]; rfl
    match hqblk with
    | Exists.intro rq (Exists.intro C2 (And.intro hblkQ hC20)) =>
      match redStar_of_execOps_blocked [LockSubproc.mk (.put 0 :: restB) .zero] []
          C1 C2 tau.ques rq 0 .succ hblkQ with
      | And.intro _ hredQ =>
        have hred : RedStar (LockStep 2) (tau.transProc [.send .zero, .recv .succ], K)
            ([LockSubproc.mk (.put 0 :: restB) .zero, LockSubproc.mk (.put 0 :: rq) .succ],
              C2) := by
          have h0 : [tau.transSub (.send .zero), tau.transSub (.recv .succ)] =
              tau.transProc [.send .zero, .recv .succ] := rfl
          rw [<- h0]
          exact RedStar.trans hredB (by simpa [LockTranslation.transSub] using hredQ)
        exact False.elim (flat_deadlock_contra hf
          (@isFlatSync_pair (.send .zero) (.recv .succ) trivial trivial)
          (syncMustConv_succ_right .zero) hred (fun sub hm => by
            simp at hm; cases hm with
            | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro restB (And.intro rfl hC20)))
            | inr h2 => rw [h2]; exact Or.inr (Exists.intro 0 (Exists.intro rq (And.intro rfl hC20)))))

private def spanTake0 : List (LockOp 2) -> Prod (List (LockOp 2)) (List (LockOp 2))
  | .take 0 :: xs =>
    let r := spanTake0 xs
    (.take 0 :: r.1, r.2)
  | xs => ([], xs)

private theorem spanTake0_spec (ops : List (LockOp 2)) :
    (spanTake0 ops).1 ++ (spanTake0 ops).2 = ops /\
    (forall op, Membership.mem (spanTake0 ops).1 op -> op = .take 0) /\
    (forall rest, (spanTake0 ops).2 = .take 0 :: rest -> False) := by
  induction ops with
  | nil => simp [spanTake0]
  | cons x xs ih =>
    cases x with
    | put i => simp [spanTake0]
    | take i =>
      cases fin2_cases i with
      | inl h0 =>
        subst h0; simp only [spanTake0, List.cons_append]
        refine And.intro (congrArg (List.cons _) ih.1) (And.intro (fun o ho => ?_) ih.2.2)
        cases List.mem_cons.mp ho with
        | inl h => exact h
        | inr h => exact ih.2.1 o h
      | inr h1 =>
        subst h1
        exact And.intro rfl (And.intro (fun _ h => by simp [spanTake0] at h)
          (fun _ h => by simp [spanTake0] at h))

private theorem split_proper_prefix_elem {alpha : Type} (a c d1 d2 : List alpha) (x : alpha)
    (heq : a ++ [x] ++ d1 = c ++ d2) (hlt : a.length < c.length) :
    Exists fun mid : List alpha => c = a ++ [x] ++ mid := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp at hlt
    | cons ch ct => simp at heq; rw [heq.1]; exact Exists.intro ct rfl
  | cons ah at_ ih =>
    cases c with
    | nil => simp at hlt
    | cons ch ct =>
      simp only [List.cons_append, List.cons.injEq] at heq
      match ih ct heq.2 (by simp at hlt; omega) with
      | Exists.intro mid hmid => exact Exists.intro mid (by rw [heq.1, hmid]; rfl)

private theorem redStar_take0_star_preserves {pre post : LockProc 2} {t : Terminal}
    {ys suff : List (LockOp 2)} (hys : forall op, Membership.mem ys op -> op = .take 0)
    (D : Store 2) (hD0 : D 0 = false) :
    RedStar (LockStep 2)
      (pre ++ [LockSubproc.mk (ys ++ suff) t] ++ post, D)
      (pre ++ [LockSubproc.mk suff t] ++ post, D) := by
  induction ys with
  | nil => exact RedStar.refl _
  | cons y ys' ih =>
    have hy0 : y = .take 0 := hys y (by simp)
    subst hy0
    have hs := LockStep.takeStep pre post 0 (ys' ++ suff) t D
    rw [show Store.set D 0 false = D from by
      funext j; cases fin2_cases j with
      | inl h0 => rw [h0, hD0]; simp [Store.set] | inr h1 => rw [h1]; simp [Store.set]] at hs
    exact RedStar.head hs (ih (fun o ho => hys o (List.mem_cons_of_mem _ ho)))

private theorem prop_5_1_double0_double0 {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hb : HasBlockingPrefix K tau.bang (.double 0))
    (hq : HasBlockingPrefix K tau.ques (.double 0)) : False := by
  match prop_5_1_take0_prefix hf hb hq,
      prop_5_1_take0_prefix (flatMustConv_flip hf) hq hb with
  | Exists.intro q0 (Exists.intro qs (And.intro hqeq hqno)),
    Exists.intro b0 (Exists.intro bs (And.intro hbeq hbno)) =>
    match hb with
    | Exists.intro m1 (Exists.intro r1 (Exists.intro b_tail
        (And.intro hbeq_blk (And.intro hno_r1 (Exists.intro C1 hr_prefB))))) =>
      have hC10 : C1 0 = true := execOps_done_put_noOpOn_full hno_r1 hr_prefB
      have hredB_full : RedStar (LockStep 2)
          ([tau.transSub (.send .zero), tau.transSub (.recv .succ)], K)
          ([LockSubproc.mk (.put 0 :: b_tail) .zero, tau.transSub (.recv .succ)], C1) := by
        have hp := redStar_of_execOps_prefix [] [tau.transSub (.recv .succ)]
          K C1 (m1 ++ [.put 0] ++ r1) (.put 0 :: b_tail) .zero hr_prefB
        have hjoin : (m1 ++ [.put 0] ++ r1) ++ (.put 0 :: b_tail) = tau.bang := by
          rw [hbeq_blk]; simp [List.append_assoc]
        rw [hjoin] at hp
        simpa [LockTranslation.transSub] using hp
      have hC11 : C1 1 = true :=
        prop_5_1_c1_full_second hf hb hq hqeq hqno hredB_full hC10
      have hsp := spanTake0_spec tau.ques
      cases hqrem : (spanTake0 tau.ques).2 with
      | nil =>
        have htauq : tau.ques = (spanTake0 tau.ques).1 := by
          have h := hsp.1; rw [hqrem, List.append_nil] at h; exact h.symm
        match hq with
        | Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro hqblk _))) =>
          have hmem : Membership.mem tau.ques (.put 0) := by rw [hqblk]; simp
          rw [htauq] at hmem
          cases hsp.2.1 (.put 0) hmem
      | cons opq q_rem =>
        cases opq with
        | put iq =>
          have hltb : b0.length < (m1 ++ [LockOp.put 0] ++ r1).length := by
            by_cases hlt : b0.length < (m1 ++ [LockOp.put 0] ++ r1).length
            . exact hlt
            . have hle : (m1 ++ [LockOp.put 0] ++ r1).length <= b0.length := by omega
              have hno_pref := prefix_noOpOn_of_eq (m1 ++ [LockOp.put 0] ++ r1) (.put 0 :: b_tail)
                b0 (.take 0 :: bs) (by
                  dsimp only [LockTranslation.flipBangQues] at hbeq
                  have h := hbeq_blk.symm.trans hbeq
                  simpa [List.append_assoc] using h) hle hbno
              exact False.elim ((hno_pref (.put 0) (by simp)).1 rfl)
          match split_proper_prefix_elem b0 (m1 ++ [.put 0] ++ r1) bs (.put 0 :: b_tail) (.take 0)
              (by
                dsimp only [LockTranslation.flipBangQues] at hbeq
                have h := hbeq.symm.trans hbeq_blk
                simpa [List.append_assoc] using h) hltb with
          | Exists.intro b_mid hb_split =>
            have hp0 : (m1 ++ [.put 0] ++ r1) = (b0 ++ [.take 0]) ++ b_mid := by rw [hb_split]
            rw [hp0] at hr_prefB
            match execOps_prefix_cases K (b0 ++ [.take 0]) b_mid .zero with
            | Or.inr (Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro _ (And.intro happ _))))) =>
              rw [happ] at hr_prefB; cases hr_prefB
            | Or.inl (Exists.intro D0 (And.intro hD0 hr_mid)) =>
              rw [hr_mid] at hr_prefB
              have hD0_0 : D0 0 = false := by
                match execOps_prefix_cases K b0 [.take 0] .zero with
                | Or.inr (Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro _ (And.intro happ _))))) =>
                  rw [happ] at hD0; cases hD0
                | Or.inl (Exists.intro D' (And.intro _ happ)) =>
                  rw [happ] at hD0; simp [execOps, ExecRes.done.injEq] at hD0
                  rw [<- hD0]; simp [Store.set]
              have hr1 := redStar_of_execOps_prefix [] [tau.transSub (.recv .succ)]
                K D0 (b0 ++ [.take 0]) (b_mid ++ [.put 0] ++ b_tail) .zero hD0
              have hr2 := redStar_take0_star_preserves (pre := [LockSubproc.mk (b_mid ++ [.put 0] ++ b_tail) .zero])
                (post := []) (t := .succ) (suff := .put iq :: q_rem) hsp.2.1 D0 hD0_0
              have hr3 := redStar_of_execOps_prefix [] [LockSubproc.mk (.put iq :: q_rem) .succ]
                D0 C1 b_mid (.put 0 :: b_tail) .zero hr_prefB
              have hj1 : (b0 ++ [.take 0]) ++ (b_mid ++ [.put 0] ++ b_tail) = tau.bang := by
                rw [hbeq_blk, hp0]; simp [List.append_assoc]
              have hj2 : (spanTake0 tau.ques).1 ++ (.put iq :: q_rem) = tau.ques := by
                rw [<- hqrem]; exact hsp.1
              have hred : RedStar (LockStep 2) (tau.transProc [.send .zero, .recv .succ], K)
                  ([LockSubproc.mk (.put 0 :: b_tail) .zero, LockSubproc.mk (.put iq :: q_rem) .succ],
                    C1) := by
                have h0 : [tau.transSub (.send .zero), tau.transSub (.recv .succ)] =
                    tau.transProc [.send .zero, .recv .succ] := rfl
                rw [<- h0]
                have hr1' : RedStar (LockStep 2)
                    ([tau.transSub (.send .zero), tau.transSub (.recv .succ)], K)
                    ([LockSubproc.mk (b_mid ++ [.put 0] ++ b_tail) .zero,
                      LockSubproc.mk tau.ques .succ], D0) := by
                  simp only [LockTranslation.transSub] at hr1 |-
                  rw [<- hj1]
                  simpa [List.append_assoc] using hr1
                exact RedStar.trans hr1' (RedStar.trans (by simpa [hj2] using hr2)
                  (by simpa [List.append_assoc] using hr3))
              exact flat_deadlock_contra hf
                (@isFlatSync_pair (.send .zero) (.recv .succ) trivial trivial)
                (syncMustConv_succ_right .zero) hred (fun sub hm => by
                  simp at hm; cases hm with
                  | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro b_tail (And.intro rfl hC10)))
                  | inr h2 =>
                    rw [h2]
                    have hCiq : C1 iq = true := by
                      cases fin2_cases iq with | inl hi => rw [hi, hC10] | inr hi => rw [hi, hC11]
                    exact Or.inr (Exists.intro iq (Exists.intro q_rem (And.intro rfl hCiq))))
        | take iq =>
          cases fin2_cases iq with
          | inl hi => exact hsp.2.2 q_rem (by rw [hqrem, hi])
          | inr hi =>
            subst hi
            have hqblk : Exists fun rq => Exists fun C2 =>
                execOps C1 tau.ques .succ = ExecRes.blocked 0 rq .succ C2 /\ C2 0 = true := by
              cases ht1c : (spanTake0 tau.ques).1 with
              | nil =>
                have htauq : tau.ques = .take 1 :: q_rem := by
                  rw [<- hsp.1, ht1c, hqrem, List.nil_append]
                cases hq0c : q0 with
                | nil =>
                  rw [hq0c, List.nil_append, List.cons_append] at hqeq
                  have h := hqeq.symm.trans htauq; simp at h
                | cons q0h q0' =>
                  have hq0h : q0h = .take 1 := by
                    have hc := congrArg List.head? (hqeq.symm.trans htauq)
                    rw [hq0c] at hc; simp at hc; exact hc
                  subst hq0h
                  have hq0'no : NoOpOn 0 q0' := fun o ho =>
                    hqno o (by rw [hq0c]; exact List.mem_cons_of_mem _ ho)
                  exact execOps_double0_same_noOp0_suffix hq [.take 1] q0' qs
                    (by rw [hqeq, hq0c]; simp [List.append_assoc]) rfl rfl hq0'no
                    (fun i hi => by
                      cases fin2_cases i with
                      | inl h0 => exact False.elim (hi h0)
                      | inr h1 => simp [Store.set, h1])
              | cons t0 t1s' =>
                have htauq : tau.ques = (t0 :: t1s' ++ [.take 1]) ++ q_rem := by
                  rw [<- hsp.1, ht1c, hqrem]; simp [List.append_assoc]
                have hdone_t : forall (D : Store 2) (ys : List (LockOp 2)),
                    (forall op, Membership.mem ys op -> op = .take 0) -> D 0 = false ->
                    execOps D (ys ++ [.take 1]) .succ = ExecRes.done .succ (store2 false false) := by
                  intro D ys hys hD0
                  induction ys with
                  | nil =>
                    simp only [List.nil_append, execOps]
                    have heq : Store.set D 1 false = store2 false false := by
                      funext j; match j with | Fin.mk 0 _ => exact hD0 | Fin.mk 1 _ => rfl
                    rw [heq]
                  | cons y ys' ih =>
                    have hy0 : y = .take 0 := hys y (by simp)
                    subst hy0; simp only [List.cons_append, execOps]
                    have hDset : Store.set D 0 false = D := by
                      funext j; cases fin2_cases j with
                      | inl h0 => rw [h0, hD0]; simp [Store.set] | inr h1 => rw [h1]; simp [Store.set]
                    rw [hDset]; exact ih (fun o ho => hys o (List.mem_cons_of_mem _ ho))
                have ht0 : t0 = .take 0 := hsp.2.1 t0 (by rw [ht1c]; simp)
                have ht1s' : forall op, Membership.mem t1s' op -> op = .take 0 :=
                  fun o ho => hsp.2.1 o (by rw [ht1c]; exact List.mem_cons_of_mem _ ho)
                refine execOps_double0_same_suffix hq (t0 :: t1s' ++ [.take 1]) q_rem htauq ?_
                refine Exists.intro (store2 false false) (And.intro ?_ ?_)
                . rw [ht0]; simp only [List.cons_append, execOps]
                  exact hdone_t (Store.set K 0 false) t1s' ht1s' (Store.set_self K 0 false)
                . rw [ht0]; simp only [List.cons_append, execOps]
                  exact hdone_t (Store.set C1 0 false) t1s' ht1s' (Store.set_self C1 0 false)
            match hqblk with
            | Exists.intro rq (Exists.intro C2 (And.intro hblkQ hC20)) =>
              match redStar_of_execOps_blocked [LockSubproc.mk (.put 0 :: b_tail) .zero] []
                  C1 C2 tau.ques rq 0 .succ hblkQ with
              | And.intro _ hredQ =>
                have hred : RedStar (LockStep 2) (tau.transProc [.send .zero, .recv .succ], K)
                    ([LockSubproc.mk (.put 0 :: b_tail) .zero, LockSubproc.mk (.put 0 :: rq) .succ],
                      C2) := by
                  have h0 : [tau.transSub (.send .zero), tau.transSub (.recv .succ)] =
                      tau.transProc [.send .zero, .recv .succ] := rfl
                  rw [<- h0]
                  exact RedStar.trans hredB_full (by simpa [LockTranslation.transSub] using hredQ)
                exact flat_deadlock_contra hf
                  (@isFlatSync_pair (.send .zero) (.recv .succ) trivial trivial)
                  (syncMustConv_succ_right .zero) hred (fun sub hm => by
                    simp at hm; cases hm with
                    | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro b_tail (And.intro rfl hC20)))
                    | inr h2 => rw [h2]; exact Or.inr (Exists.intro 0 (Exists.intro rq (And.intro rfl hC20))))

/-- Proposition 5.1 (shifted store version): Blocking types `(P1 P1, P1 P1)` and
    `(P2 P2, P2 P2)` are impossible under `FlatMustConvAt2 K tau`. -/
theorem prop_5_1_shifted {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) (i : Fin 2)
    (hb : HasBlockingPrefix K tau.bang (.double i))
    (hq : HasBlockingPrefix K tau.ques (.double i)) : False := by
  cases fin2_cases i with
  | inl h0 => subst h0; exact prop_5_1_double0_double0 hf hb hq
  | inr h1 =>
    subst h1
    exact prop_5_1_double0_double0 (flatMustConv_swap2 hf)
      (by simpa [LockTranslation.swapLocks2, BlockingSubType.swap2, swapFin2]
        using hasBlockingPrefix_swap2 hb)
      (by simpa [LockTranslation.swapLocks2, BlockingSubType.swap2, swapFin2]
        using hasBlockingPrefix_swap2 hq)


/-! ## Section 2: Lemma 5.2 and Lemmas 5.4-5.5 -/

/-- Blocked lock is `true` after `execOps` blocks. -/
theorem execOps_blocked_true {k : Nat} {C C' : Store k} {ops rest : List (LockOp k)}
    {bi : Fin k} {t : Terminal} (h : execOps C ops t = ExecRes.blocked bi rest t C') :
    C' bi = true :=
  (redStar_of_execOps_blocked [] [] C C' ops rest bi t h).1

/-- Completed `execOps` fixes locks mentioned in `ops`. -/
theorem execOps_done_eq_of_mem {k : Nat} {i : Fin k} {ops : List (LockOp k)}
    {S1 S2 E1 E2 : Store k} {t1 t2 : Terminal}
    (h1 : execOps S1 ops t1 = ExecRes.done t1 E1)
    (h2 : execOps S2 ops t2 = ExecRes.done t2 E2)
    (hmem : Membership.mem ops (.put i) \/ Membership.mem ops (.take i)) :
    E1 i = E2 i := by
  induction ops generalizing S1 S2 with
  | nil => simp at hmem
  | cons op xs ih =>
    by_cases hxs : Membership.mem xs (.put i) \/ Membership.mem xs (.take i)
    . cases op with
      | put j =>
        simp only [execOps] at h1 h2
        cases h1j : S1 j
        . rw [h1j] at h1; simp only [Bool.false_eq_true, ite_false] at h1
          cases h2j : S2 j
          . rw [h2j] at h2; simp only [Bool.false_eq_true, ite_false] at h2
            exact ih h1 h2 hxs
          . rw [h2j] at h2; simp only [ite_true] at h2; cases h2
        . rw [h1j] at h1; simp only [ite_true] at h1; cases h1
      | take j =>
        simp only [execOps] at h1 h2
        exact ih h1 h2 hxs
    . have hnox : NoOpOn i xs := by
        intro o ho
        exact And.intro (fun heq => hxs (Or.inl (by rw [<- heq]; exact ho)))
          (fun heq => hxs (Or.inr (by rw [<- heq]; exact ho)))
      have hop : op = .put i \/ op = .take i := by
        cases hmem with
        | inl hp =>
          cases List.mem_cons.mp hp with
          | inl h => exact Or.inl h.symm
          | inr hm => exact False.elim (hxs (Or.inl hm))
        | inr ht =>
          cases List.mem_cons.mp ht with
          | inl h => exact Or.inr h.symm
          | inr hm => exact False.elim (hxs (Or.inr hm))
      cases hop with
      | inl hp =>
        subst hp; simp only [execOps] at h1 h2
        cases h1i : S1 i
        . rw [h1i] at h1; simp only [Bool.false_eq_true, ite_false] at h1
          cases h2i : S2 i
          . rw [h2i] at h2; simp only [Bool.false_eq_true, ite_false] at h2
            rw [execOps_noOpOn_preserves hnox h1, execOps_noOpOn_preserves hnox h2]
            rw [Store.set_self, Store.set_self]
          . rw [h2i] at h2; simp only [ite_true] at h2; cases h2
        . rw [h1i] at h1; simp only [ite_true] at h1; cases h1
      | inr ht =>
        subst ht; simp only [execOps] at h1 h2
        rw [execOps_noOpOn_preserves hnox h1, execOps_noOpOn_preserves hnox h2]
        rw [Store.set_self, Store.set_self]

/-- Appending a suffix extends blocked `execOps` results. -/
theorem execOps_blocked_append {k : Nat} {C C' : Store k} {pre suf rest : List (LockOp k)}
    {bi : Fin k} {t : Terminal} (h : execOps C pre t = ExecRes.blocked bi rest t C') :
    execOps C (pre ++ suf) t = ExecRes.blocked bi (rest ++ suf) t C' := by
  induction pre generalizing C with
  | nil => simp [execOps] at h
  | cons x xs ih =>
    cases x with
    | put j =>
      simp only [execOps] at h; simp only [List.cons_append, execOps]
      by_cases hcj : C j = true
      . rw [hcj] at h; simp only [ite_true, ExecRes.blocked.injEq] at h
        rw [hcj]; simp only [ite_true]
        match h with
        | And.intro hbi (And.intro hrest (And.intro _ hCC')) =>
          subst hbi; subst hrest; subst hCC'; rfl
      . have hf : C j = false := Bool.eq_false_iff.mpr hcj
        rw [hf] at h; simp only [Bool.false_eq_true, ite_false] at h
        rw [hf]; simp only [Bool.false_eq_true, ite_false]; exact ih h
    | take j =>
      simp only [execOps] at h; simp only [List.cons_append, execOps]; exact ih h

/-- Double-blocking prefix blocks before its tail from any store. -/
theorem hasBlockingPrefix_double_blocks_before {k : Nat} {K C : Store k}
    {m1 r1 b_tail : List (LockOp k)} {i : Fin k} {DK : Store k} (t : Terminal)
    (hno : NoOpOn i r1)
    (hDK : execOps K (m1 ++ [.put i] ++ r1) .zero = ExecRes.done .zero DK) :
    Exists fun bi => Exists fun rb => Exists fun C' =>
      execOps C (m1 ++ [.put i] ++ r1 ++ [.put i]) t = ExecRes.blocked bi rb t C' /\
      C' bi = true /\
      execOps C (m1 ++ [.put i] ++ r1 ++ [.put i] ++ b_tail) t =
        ExecRes.blocked bi (rb ++ b_tail) t C' := by
  have hDKi : DK i = true := by
    match execOps_prefix_cases K m1 (.put i :: r1) .zero with
    | Or.inl (Exists.intro D1 (And.intro _ hm)) =>
      have hm' : execOps D1 (.put i :: r1) .zero = ExecRes.done .zero DK := by
        simpa [List.append_assoc, hm] using hDK
      simp only [execOps] at hm'
      cases h1i : D1 i
      . rw [h1i] at hm'; simp only [Bool.false_eq_true, ite_false] at hm'
        rw [execOps_noOpOn_preserves hno hm', Store.set_self]
      . rw [h1i] at hm'; simp only [ite_true] at hm'; cases hm'
    | Or.inr (Exists.intro bi (Exists.intro rb (Exists.intro C' (And.intro _ (And.intro hm _))))) =>
      have hm' : execOps K (m1 ++ [.put i] ++ r1) .zero =
          ExecRes.blocked bi (rb ++ .put i :: r1) .zero C' := by
        simpa [List.append_assoc] using hm
      rw [hm'] at hDK; cases hDK
  have hblk_pre : Exists fun bi => Exists fun rb => Exists fun C' =>
      execOps C (m1 ++ [.put i] ++ r1 ++ [.put i]) t = ExecRes.blocked bi rb t C' /\
      C' bi = true := by
    match execOps_prefix_cases C (m1 ++ [.put i] ++ r1) [.put i] t with
    | Or.inr (Exists.intro bi (Exists.intro rb (Exists.intro C' (And.intro hb (And.intro happ _))))) =>
      refine Exists.intro bi (Exists.intro (rb ++ [.put i])
        (Exists.intro C' (And.intro ?_ (execOps_blocked_true hb))))
      simpa [List.append_assoc] using happ
    | Or.inl (Exists.intro DC (And.intro hDC happ)) =>
      have hmem : Membership.mem (m1 ++ [.put i] ++ r1) (.put i) \/
          Membership.mem (m1 ++ [.put i] ++ r1) (.take i) := Or.inl (by simp)
      have hDCi : DC i = true := by rw [execOps_done_eq_of_mem hDC hDK hmem]; exact hDKi
      refine Exists.intro i (Exists.intro [] (Exists.intro DC (And.intro ?_ hDCi)))
      simpa [List.append_assoc, execOps, hDCi] using happ
  match hblk_pre with
  | Exists.intro bi (Exists.intro rb (Exists.intro C' (And.intro h1 h2))) =>
    refine Exists.intro bi (Exists.intro rb (Exists.intro C' (And.intro h1 (And.intro h2 ?_))))
    have hpre_eq : m1 ++ [.put i] ++ r1 ++ [.put i] ++ b_tail =
        (m1 ++ [.put i] ++ r1 ++ [.put i]) ++ b_tail := by simp [List.append_assoc]
    rw [hpre_eq]
    exact execOps_blocked_append h1

private theorem hasBlockingPrefix_double_blocks_any {k : Nat} {K C : Store k}
    {ops : List (LockOp k)} {i : Fin k} (t : Terminal)
    (h : HasBlockingPrefix K ops (.double i)) :
    Exists fun bi => Exists fun rest => Exists fun C' =>
      execOps C ops t = ExecRes.blocked bi rest t C' /\ C' bi = true := by
  match h with
  | Exists.intro m1 (Exists.intro r1 (Exists.intro b_tail
      (And.intro hops (And.intro hno (Exists.intro DK hDK))))) =>
    match hasBlockingPrefix_double_blocks_before (C := C) (b_tail := b_tail) t hno hDK with
    | Exists.intro bi (Exists.intro rb (Exists.intro C' (And.intro _ (And.intro hC' hfull)))) =>
      refine Exists.intro bi (Exists.intro (rb ++ b_tail) (Exists.intro C' (And.intro ?_ hC')))
      rw [hops]; simpa [List.append_assoc] using hfull

/-- Lower lock store preserves completed `execOps` on `k = 2`. -/
theorem execOps_done_of_le1 {k : Nat} {i : Fin k} {ops : List (LockOp k)}
    {S1 S2 E2 : Store k} {t : Terminal}
    (hle : (forall j, Not (j = i) -> S1 j = S2 j) /\ (S2 i = false -> S1 i = false))
    (h2 : execOps S2 ops t = ExecRes.done t E2) :
    Exists fun E1 => execOps S1 ops t = ExecRes.done t E1 /\
      ((forall j, Not (j = i) -> E1 j = E2 j) /\ (E2 i = false -> E1 i = false)) := by
  induction ops generalizing S1 S2 with
  | nil =>
    simp only [execOps, ExecRes.done.injEq] at h2
    rw [<- h2.2]; exact Exists.intro S1 (And.intro rfl hle)
  | cons op xs ih =>
    cases op with
    | put j =>
      simp only [execOps] at h2; simp only [execOps]
      cases h2j : S2 j
      . rw [h2j] at h2; simp only [Bool.false_eq_true, ite_false] at h2
        have h1j : S1 j = false := by
          by_cases hji : j = i
          . rw [hji]; rw [hji] at h2j; exact hle.2 h2j
          . rw [hle.1 j hji]; exact h2j
        rw [h1j]; simp only [Bool.false_eq_true, ite_false]
        apply ih _ h2
        refine And.intro (fun m hm => ?_) (fun hs => ?_)
        . by_cases hmj : m = j
          . rw [hmj, Store.set_self, Store.set_self]
          . rw [Store.set_ne S1 hmj true, Store.set_ne S2 hmj true]
            exact hle.1 m hm
        . by_cases hij : i = j
          . rw [hij, Store.set_self] at hs; cases hs
          . rw [Store.set_ne S2 hij true] at hs
            rw [Store.set_ne S1 hij true]
            exact hle.2 hs
      . rw [h2j] at h2; simp only [ite_true] at h2; cases h2
    | take j =>
      simp only [execOps] at h2; simp only [execOps]
      apply ih _ h2
      refine And.intro (fun m hm => ?_) (fun hs => ?_)
      . by_cases hmj : m = j
        . rw [hmj, Store.set_self, Store.set_self]
        . rw [Store.set_ne S1 hmj false, Store.set_ne S2 hmj false]
          exact hle.1 m hm
      . by_cases hij : i = j
        . rw [hij, Store.set_self]
        . rw [Store.set_ne S2 hij false] at hs
          rw [Store.set_ne S1 hij false]
          exact hle.2 hs

/-- Two-lock prefix agreeing on lock `i` never blocks on `i`. -/
theorem execOps_no_block_other_of_done {k : Nat} {i : Fin k} {ops : List (LockOp k)}
    {S1 S2 E2 : Store k} {t : Terminal}
    (heq : S1 i = S2 i) (h2 : execOps S2 ops t = ExecRes.done t E2) :
    (Exists fun E1 => execOps S1 ops t = ExecRes.done t E1 /\ E1 i = E2 i) \/
    (Exists fun j => Exists fun rest => Exists fun C' =>
      execOps S1 ops t = ExecRes.blocked j rest t C' /\ Not (j = i) /\ C' j = true) := by
  induction ops generalizing S1 S2 with
  | nil =>
    simp only [execOps, ExecRes.done.injEq] at h2
    rw [<- h2.2]; exact Or.inl (Exists.intro S1 (And.intro rfl heq))
  | cons op xs ih =>
    cases op with
    | put j =>
      simp only [execOps] at h2; simp only [execOps]
      cases h2j : S2 j
      . rw [h2j] at h2; simp only [Bool.false_eq_true, ite_false] at h2
        cases h1j : S1 j
        . simp only [Bool.false_eq_true, ite_false]
          apply ih _ h2
          by_cases hij : i = j
          . rw [hij, Store.set_self, Store.set_self]
          . rw [Store.set_ne S1 hij true, Store.set_ne S2 hij true]
            exact heq
        . simp only [ite_true]
          have hne : Not (j = i) := by
            intro hij; rw [hij] at h1j h2j; rw [heq, h2j] at h1j; cases h1j
          exact Or.inr (Exists.intro j (Exists.intro xs (Exists.intro S1
            (And.intro rfl (And.intro hne h1j)))))
      . rw [h2j] at h2; simp only [ite_true] at h2; cases h2
    | take j =>
      simp only [execOps] at h2; simp only [execOps]
      apply ih _ h2
      by_cases hij : i = j
      . rw [hij, Store.set_self, Store.set_self]
      . rw [Store.set_ne S1 hij false, Store.set_ne S2 hij false]
        exact heq

/-- Splits a non-empty list into prefix and final element. -/
theorem list_split_last {alpha : Type} (xs : List alpha) :
    xs = [] \/ Exists fun init => Exists fun x => xs = init ++ [x] := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    cases ih with
    | inl h => rw [h]; exact Or.inr (Exists.intro [] (Exists.intro a rfl))
    | inr hex =>
      match hex with
      | Exists.intro init (Exists.intro x h) =>
        rw [h]; exact Or.inr (Exists.intro (a :: init) (Exists.intro x rfl))

private theorem noOpOn_mem_two {i : Fin 2} {ops : List (LockOp 2)} (hno : NoOpOn i ops)
    {op : LockOp 2} (hm : Membership.mem ops op) :
    (i = 0 -> op = .put 1 \/ op = .take 1) /\ (i = 1 -> op = .put 0 \/ op = .take 0) := by
  have hmem := hno op hm
  cases op with
  | put j =>
    refine And.intro (fun hi => ?_) (fun hi => ?_)
    . cases fin2_cases j with
      | inl h0 => exact False.elim (hmem.1 (by rw [h0, hi]))
      | inr h1 => rw [h1]; exact Or.inl rfl
    . cases fin2_cases j with
      | inl h0 => rw [h0]; exact Or.inl rfl
      | inr h1 => exact False.elim (hmem.1 (by rw [h1, hi]))
  | take j =>
    refine And.intro (fun hi => ?_) (fun hi => ?_)
    . cases fin2_cases j with
      | inl h0 => exact False.elim (hmem.2 (by rw [h0, hi]))
      | inr h1 => rw [h1]; exact Or.inr rfl
    . cases fin2_cases j with
      | inl h0 => rw [h0]; exact Or.inr rfl
      | inr h1 => exact False.elim (hmem.2 (by rw [h1, hi]))

/-- First non-`NoOpOn` lock operation position is unique. -/
theorem prefix_first_op_unique {k : Nat} {i : Fin k}
    {a1 b1 a2 b2 : List (LockOp k)} {op1 op2 : LockOp k}
    (h1 : NoOpOn i a1) (h2 : NoOpOn i a2)
    (hop1 : op1 = .put i \/ op1 = .take i) (hop2 : op2 = .put i \/ op2 = .take i)
    (heq : a1 ++ [op1] ++ b1 = a2 ++ [op2] ++ b2) :
    a1 = a2 /\ op1 = op2 /\ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact And.intro rfl heq
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      have hy := h2 y (by simp)
      cases hop1 with
      | inl hp => exact False.elim (hy.1 (heq.1.symm.trans hp))
      | inr ht => exact False.elim (hy.2 (heq.1.symm.trans ht))
  | cons x xs ih =>
    cases a2 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      have hx := h1 x (by simp)
      cases hop2 with
      | inl hp => exact False.elim (hx.1 (heq.1.trans hp))
      | inr ht => exact False.elim (hx.2 (heq.1.trans ht))
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have h1' : NoOpOn i xs := fun o ho => h1 o (List.mem_cons_of_mem x ho)
      have h2' : NoOpOn i ys := fun o ho => h2 o (List.mem_cons_of_mem y ho)
      match ih h1' h2' heq.2 with
      | And.intro ha hb =>
        exact And.intro (by rw [heq.1, ha]) hb

/-- Decomposes completed `execOps` across prefix and suffix. -/
theorem execOps_prefix_done_decomp {k : Nat} {C E : Store k}
    {pre suff : List (LockOp k)} {t : Terminal}
    (h : execOps C (pre ++ suff) t = ExecRes.done t E) :
    Exists fun D => execOps C pre t = ExecRes.done t D /\ execOps D suff t = ExecRes.done t E := by
  match execOps_prefix_cases C pre suff t with
  | Or.inl (Exists.intro D (And.intro hp happ)) =>
    rw [h] at happ; exact Exists.intro D (And.intro hp happ.symm)
  | Or.inr (Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro _ (And.intro happ _))))) =>
    rw [h] at happ; cases happ

/-- Lifts completed prefix `execOps` inside `LockStep` reductions. -/
theorem redStar_step_prefix_done {k : Nat} (pre post : LockProc k)
    (C D : Store k) (ops suf : List (LockOp k)) (t : Terminal)
    (h : execOps C ops t = ExecRes.done t D) :
    RedStar (LockStep k)
      (pre ++ [LockSubproc.mk (ops ++ suf) t] ++ post, C)
      (pre ++ [LockSubproc.mk suf t] ++ post, D) :=
  (redStar_of_execOps_prefix pre post C D ops suf t h)

private theorem double0_double1_has_take0_prefix {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hb : HasBlockingPrefix K tau.bang (.double 0))
    (hq : HasBlockingPrefix K tau.ques (.double 1)) :
    Exists fun qpre => Exists fun qrest =>
      tau.ques = qpre ++ [.take 0] ++ qrest /\ NoOpOn 0 qpre := by
  cases splitAtLock 0 tau.ques with
  | inr hex =>
    match hex with
    | Exists.intro qpre (Exists.intro op (Exists.intro qrest (And.intro hqeq (And.intro hno hop)))) =>
      cases hop with
      | inl hp =>
        rw [hp] at hqeq
        exact False.elim (deadlock_of_block0_then_noOp_put0 hf (.double 0) rfl hb qpre qrest hqeq hno)
      | inr ht =>
        rw [ht] at hqeq
        exact Exists.intro qpre (Exists.intro qrest (And.intro hqeq hno))
  | inl hno0 =>
    match hasBlockingPrefix_execOps K tau.bang (.double 0) .succ hb with
    | Exists.intro restB (Exists.intro C1 (And.intro hblkB hC10)) =>
      change execOps K tau.bang .succ = ExecRes.blocked 0 restB .succ C1 at hblkB
      change C1 0 = true at hC10
      have hredB := (redStar_of_execOps_blocked [] [tau.transSub (.recv .zero)]
        K C1 tau.bang restB 0 .succ hblkB).2
      have hqblk : Exists fun bi => Exists fun rq => Exists fun C2 =>
          execOps C1 tau.ques .zero = ExecRes.blocked bi rq .zero C2 /\ C2 0 = true := by
        match hasBlockingPrefix_double_blocks_any (C := C1) .zero hq with
        | Exists.intro bi (Exists.intro rq (Exists.intro C2 (And.intro hqblk' _))) =>
          have hC20 : C2 0 = true := by rw [(execOps_noOpOn_blocked_preserves hno0 hqblk').1, hC10]
          exact Exists.intro bi (Exists.intro rq (Exists.intro C2 (And.intro hqblk' hC20)))
      match hqblk with
      | Exists.intro bi (Exists.intro rq (Exists.intro C2 (And.intro hblkQ hC20))) =>
        match redStar_of_execOps_blocked [LockSubproc.mk (.put 0 :: restB) .succ] []
            C1 C2 tau.ques rq bi .zero hblkQ with
        | And.intro hC2bi hredQ =>
          have hred : RedStar (LockStep 2) (tau.transProc [.send .succ, .recv .zero], K)
              ([LockSubproc.mk (.put 0 :: restB) .succ, LockSubproc.mk (.put bi :: rq) .zero],
                C2) := by
            have h0 : [tau.transSub (.send .succ), tau.transSub (.recv .zero)] =
                tau.transProc [.send .succ, .recv .zero] := rfl
            rw [<- h0]
            exact RedStar.trans (by simpa [LockTranslation.transSub] using hredB)
              (by simpa [LockTranslation.transSub] using hredQ)
          apply False.elim
          refine flat_deadlock_contra hf
            (@isFlatSync_pair (.send .succ) (.recv .zero) trivial trivial)
            (syncMustConv_succ_left .zero) hred ?_
          intro sub hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          cases hmem with
          | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro restB (And.intro rfl hC20)))
          | inr h2 => rw [h2]; exact Or.inr (Exists.intro bi (Exists.intro rq (And.intro rfl hC2bi)))

/-- Forces a `take 1` prefix before `put 0` under `(0,1)` double types. -/
theorem double0_double1_bang_has_take1_prefix {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hb : HasBlockingPrefix K tau.bang (.double 0))
    (hq : HasBlockingPrefix K tau.ques (.double 1)) :
    Exists fun bpre => Exists fun brest =>
      tau.bang = bpre ++ [.take 1] ++ brest /\ NoOpOn 1 bpre := by
  have hflip := double0_double1_has_take0_prefix (flatMustConv_flip (flatMustConv_swap2 hf))
    (by simpa [LockTranslation.flipBangQues, LockTranslation.swapLocks2,
        BlockingSubType.swap2, swapFin2] using hasBlockingPrefix_swap2 hq)
    (by simpa [LockTranslation.flipBangQues, LockTranslation.swapLocks2,
        BlockingSubType.swap2, swapFin2] using hasBlockingPrefix_swap2 hb)
  match hflip with
  | Exists.intro qpre (Exists.intro qrest (And.intro hqeq hqno)) =>
    have hmap : tau.bang = qpre.map swapLockOp2 ++ [.take 1] ++ qrest.map swapLockOp2 := by
      have hm := congrArg (List.map swapLockOp2) hqeq
      simp only [LockTranslation.flipBangQues, LockTranslation.swapLocks2, List.map_append,
        List.map_cons, List.map_nil, List.map_map] at hm
      have hx : forall x : LockOp 2, swapLockOp2 (swapLockOp2 x) = x := by
        intro x; cases x with
        | put j => cases fin2_cases j with | inl h => rw [h]; rfl | inr h => rw [h]; rfl
        | take j => cases fin2_cases j with | inl h => rw [h]; rfl | inr h => rw [h]; rfl
      have hid : List.map (Function.comp swapLockOp2 swapLockOp2) tau.bang = tau.bang := by
        induction tau.bang with
        | nil => rfl
        | cons a as ih => simp only [List.map_cons, Function.comp_apply, hx a, ih]
      have htk : swapLockOp2 (.take 0) = .take 1 := rfl
      rw [hid, htk] at hm; exact hm
    refine Exists.intro (qpre.map swapLockOp2) (Exists.intro (qrest.map swapLockOp2)
      (And.intro hmap ?_))
    intro op ho; simp only [List.mem_map] at ho
    match ho with
    | Exists.intro x (And.intro hx heq) =>
      rw [<- heq]
      have hx0 := hqno x hx
      cases x with
      | put j =>
        cases fin2_cases j with
        | inl h0 => exact False.elim (hx0.1 (by rw [h0]))
        | inr h1 => rw [h1]; exact And.intro (by decide) (by decide)
      | take j =>
        cases fin2_cases j with
        | inl h0 => exact False.elim (hx0.2 (by rw [h0]))
        | inr h1 => rw [h1]; exact And.intro (by decide) (by decide)

/-- Lemma 5.2 suffix property for `tau(!)` under `(0,1)` double types. -/
theorem lem_5_2_bang_r1_ends_take1 {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hq : HasBlockingPrefix K tau.ques (.double 1))
    {m1 r1 b_tail : List (LockOp 2)} {Db : Store 2}
    (hbeq : tau.bang = m1 ++ [.put 0] ++ r1 ++ [.put 0] ++ b_tail)
    (hno0 : NoOpOn 0 r1)
    (hDb : execOps K (m1 ++ [.put 0] ++ r1) .zero = ExecRes.done .zero Db) :
    Exists fun r1p => r1 = r1p ++ [.take 1] := by
  cases list_split_last r1 with
  | inl hnil =>
    rw [hnil] at hbeq hDb
    have hDb' : execOps K (m1 ++ [.put 0]) .zero = ExecRes.done .zero Db := by
      simpa using hDb
    match execOps_prefix_done_decomp hDb' with
    | Exists.intro Cm1 (And.intro hm1 hput0) =>
      have hredB : RedStar (LockStep 2) (tau.transProc [.send .zero, .recv .succ], K)
          ([LockSubproc.mk (.put 0 :: (.put 0 :: b_tail)) .zero,
            tau.transSub (.recv .succ)], Cm1) := by
        have h0 : [tau.transSub (.send .zero), tau.transSub (.recv .succ)] =
            tau.transProc [.send .zero, .recv .succ] := rfl
        rw [<- h0]
        simpa [LockTranslation.transSub, hbeq, List.append_assoc] using
          redStar_step_prefix_done [] [tau.transSub (.recv .succ)] K Cm1 m1
            (.put 0 :: .put 0 :: b_tail) .zero hm1
      match hasBlockingPrefix_double_blocks_any (C := Cm1) .succ hq with
      | Exists.intro bi (Exists.intro rq (Exists.intro C2 (And.intro hblkQ hC2bi))) =>
        match redStar_of_execOps_blocked
            [LockSubproc.mk (.put 0 :: (.put 0 :: b_tail)) .zero] []
            Cm1 C2 tau.ques rq bi .succ hblkQ with
        | And.intro _ hredQ =>
          cases fin2_cases bi with
          | inl hbi0 =>
            rw [hbi0] at hblkQ hC2bi
            refine False.elim (flat_deadlock_contra hf
              (@isFlatSync_pair (.send .zero) (.recv .succ) trivial trivial)
              (syncMustConv_succ_right .zero) (RedStar.trans hredB
                (by simpa [LockTranslation.transSub, hbi0] using hredQ)) ?_)
            intro sub hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            cases hm with
            | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro (.put 0 :: b_tail) (And.intro rfl hC2bi)))
            | inr h2 => rw [h2]; exact Or.inr (Exists.intro 0 (Exists.intro rq (And.intro rfl hC2bi)))
          | inr hbi1 =>
            rw [hbi1] at hblkQ hC2bi
            cases hc20 : C2 0
            . have hstep0 : RedStar (LockStep 2)
                  ([LockSubproc.mk (.put 0 :: (.put 0 :: b_tail)) .zero,
                    LockSubproc.mk (.put 1 :: rq) .succ], C2)
                  ([LockSubproc.mk (.put 0 :: b_tail) .zero,
                    LockSubproc.mk (.put 1 :: rq) .succ], Store.set C2 0 true) :=
                RedStar.head (LockStep.putStep [] [LockSubproc.mk (.put 1 :: rq) .succ]
                  0 (.put 0 :: b_tail) .zero C2 hc20) (RedStar.refl _)
              have hS0 : (Store.set C2 0 true) 0 = true := Store.set_self C2 0 true
              have hS1 : (Store.set C2 0 true) 1 = true := by
                rw [Store.set_ne C2 (by decide) true, hC2bi]
              refine False.elim (flat_deadlock_contra hf
                (@isFlatSync_pair (.send .zero) (.recv .succ) trivial trivial)
                (syncMustConv_succ_right .zero)
                (RedStar.trans hredB (RedStar.trans
                  (by simpa [LockTranslation.transSub, hbi1] using hredQ) hstep0)) ?_)
              intro sub hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              cases hm with
              | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro b_tail (And.intro rfl hS0)))
              | inr h2 => rw [h2]; exact Or.inr (Exists.intro 1 (Exists.intro rq (And.intro rfl hS1)))
            . refine False.elim (flat_deadlock_contra hf
                (@isFlatSync_pair (.send .zero) (.recv .succ) trivial trivial)
                (syncMustConv_succ_right .zero) (RedStar.trans hredB
                  (by simpa [LockTranslation.transSub, hbi1] using hredQ)) ?_)
              intro sub hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              cases hm with
              | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro (.put 0 :: b_tail) (And.intro rfl hc20)))
              | inr h2 => rw [h2]; exact Or.inr (Exists.intro 1 (Exists.intro rq (And.intro rfl hC2bi)))
  | inr hex =>
    match hex with
    | Exists.intro r1p (Exists.intro last hr1eq) =>
      match (noOpOn_mem_two hno0 (op := last) (by rw [hr1eq]; simp)).1 rfl with
      | Or.inr ht => rw [hr1eq, ht]; exact Exists.intro r1p rfl
      | Or.inl hp =>
        rw [hr1eq, hp] at hbeq hDb
        have hpre_eq : m1 ++ [.put 0] ++ (r1p ++ [.put 1]) = (m1 ++ [.put 0] ++ r1p) ++ [.put 1] := by
          simp [List.append_assoc]
        rw [hpre_eq] at hDb
        match execOps_prefix_done_decomp hDb with
        | Exists.intro D0 (And.intro hD0 _) =>
          have hredB : RedStar (LockStep 2) (tau.transProc [.send .zero, .recv .succ], K)
              ([LockSubproc.mk (.put 1 :: .put 0 :: b_tail) .zero,
                tau.transSub (.recv .succ)], D0) := by
            have h0 : [tau.transSub (.send .zero), tau.transSub (.recv .succ)] =
                tau.transProc [.send .zero, .recv .succ] := rfl
            rw [<- h0]
            have hst : tau.transSub (.send .zero) =
                LockSubproc.mk ((m1 ++ [.put 0] ++ r1p) ++ (.put 1 :: .put 0 :: b_tail)) .zero := by
              simp [LockTranslation.transSub, hbeq, List.append_assoc]
            rw [hst]
            exact redStar_step_prefix_done [] [tau.transSub (.recv .succ)] K D0
              (m1 ++ [.put 0] ++ r1p) (.put 1 :: .put 0 :: b_tail) .zero hD0
          match hasBlockingPrefix_double_blocks_any (C := D0) .succ hq with
          | Exists.intro bi (Exists.intro rq (Exists.intro C2 (And.intro hblkQ hC2bi))) =>
            match redStar_of_execOps_blocked
                [LockSubproc.mk (.put 1 :: .put 0 :: b_tail) .zero] []
                D0 C2 tau.ques rq bi .succ hblkQ with
            | And.intro _ hredQ =>
              cases fin2_cases bi with
              | inr hbi1 =>
                rw [hbi1] at hblkQ hC2bi
                refine False.elim (flat_deadlock_contra hf
                  (@isFlatSync_pair (.send .zero) (.recv .succ) trivial trivial)
                  (syncMustConv_succ_right .zero) (RedStar.trans hredB
                    (by simpa [LockTranslation.transSub, hbi1] using hredQ)) ?_)
                intro sub hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                cases hm with
                | inl h1 =>
                  rw [h1]
                  exact Or.inr (Exists.intro 1 (Exists.intro (.put 0 :: b_tail) (And.intro rfl hC2bi)))
                | inr h2 => rw [h2]; exact Or.inr (Exists.intro 1 (Exists.intro rq (And.intro rfl hC2bi)))
              | inl hbi0 =>
                rw [hbi0] at hblkQ hC2bi
                cases hc21 : C2 1
                . have hstep1 : RedStar (LockStep 2)
                      ([LockSubproc.mk (.put 1 :: .put 0 :: b_tail) .zero,
                        LockSubproc.mk (.put 0 :: rq) .succ], C2)
                      ([LockSubproc.mk (.put 0 :: b_tail) .zero,
                        LockSubproc.mk (.put 0 :: rq) .succ], Store.set C2 1 true) :=
                    RedStar.head (LockStep.putStep [] [LockSubproc.mk (.put 0 :: rq) .succ]
                      1 (.put 0 :: b_tail) .zero C2 hc21) (RedStar.refl _)
                  have hS0 : (Store.set C2 1 true) 0 = true := by
                    rw [Store.set_ne C2 (by decide) true, hC2bi]
                  refine False.elim (flat_deadlock_contra hf
                    (@isFlatSync_pair (.send .zero) (.recv .succ) trivial trivial)
                    (syncMustConv_succ_right .zero)
                    (RedStar.trans hredB (RedStar.trans
                      (by simpa [LockTranslation.transSub, hbi0] using hredQ) hstep1)) ?_)
                  intro sub hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  cases hm with
                  | inl h1 => rw [h1]; exact Or.inr (Exists.intro 0 (Exists.intro b_tail (And.intro rfl hS0)))
                  | inr h2 => rw [h2]; exact Or.inr (Exists.intro 0 (Exists.intro rq (And.intro rfl hS0)))
                . refine False.elim (flat_deadlock_contra hf
                    (@isFlatSync_pair (.send .zero) (.recv .succ) trivial trivial)
                    (syncMustConv_succ_right .zero) (RedStar.trans hredB
                      (by simpa [LockTranslation.transSub, hbi0] using hredQ)) ?_)
                  intro sub hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  cases hm with
                  | inl h1 =>
                    rw [h1]
                    exact Or.inr (Exists.intro 1 (Exists.intro (.put 0 :: b_tail) (And.intro rfl hc21)))
                  | inr h2 => rw [h2]; exact Or.inr (Exists.intro 0 (Exists.intro rq (And.intro rfl hC2bi)))

/-- Lemma 5.4: `(0,1)` double blocking forbids `T1* P2` prefixes. -/
theorem lem_5_4_no_t1star_p2 {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hb : HasBlockingPrefix K tau.bang (.double 0))
    (hq : HasBlockingPrefix K tau.ques (.double 1))
    (t1s rest : List (LockOp 2))
    (ht1 : forall op, Membership.mem t1s op -> op = .take 0)
    (hbeq : tau.bang = t1s ++ [.put 1] ++ rest) : False := by
  match double0_double1_bang_has_take1_prefix hf hb hq with
  | Exists.intro bpre (Exists.intro brest (And.intro hbp hnob)) =>
    have hnot1 : NoOpOn 1 t1s := fun op ho => by
      rw [ht1 op ho]; exact And.intro (by decide) (by decide)
    have heq := hbeq.symm.trans hbp
    match prefix_first_op_unique hnot1 hnob (Or.inl rfl) (Or.inr rfl) heq with
    | And.intro _ (And.intro hcon _) => cases hcon

/-- Executes a list of identical `take` operations cleanly. -/
theorem execOps_all_take {k : Nat} (i : Fin k) (ops : List (LockOp k)) (C : Store k)
    (t : Terminal) (hall : forall op, Membership.mem ops op -> op = .take i) :
    execOps (Store.set C i false) ops t = ExecRes.done t (Store.set C i false) := by
  induction ops with
  | nil => rfl
  | cons x xs ih =>
    rw [hall x (by simp)]
    have hs : Store.set (Store.set C i false) i false = Store.set C i false := by
      funext j; by_cases hj : j = i
      . rw [hj, Store.set_self, Store.set_self]
      . rw [Store.set_ne _ hj false, Store.set_ne _ hj false]
    simp only [execOps, hs]
    exact ih (fun o ho => hall o (List.mem_cons_of_mem x ho))

/-- Lemma 5.5: `(0,1)` double blocking forbids `T2+ P2` prefixes. -/
theorem lem_5_5_no_t2plus_p2 {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau)
    (hq : HasBlockingPrefix K tau.ques (.double 1))
    (t2s rest : List (LockOp 2))
    (ht2 : forall op, Membership.mem t2s op -> op = .take 1)
    (hbeq : tau.bang = [.take 1] ++ t2s ++ [.put 1] ++ rest) : False := by
  have htake : execOps K ([.take 1] ++ t2s) .succ = ExecRes.done .succ (Store.set K 1 false) := by
    simp only [List.cons_append, List.nil_append, execOps]
    exact execOps_all_take 1 t2s K .succ ht2
  have hredB : RedStar (LockStep 2) (tau.transProc [.send .succ, .recv .zero], K)
      ([LockSubproc.mk (.put 1 :: rest) .succ, tau.transSub (.recv .zero)],
        Store.set K 1 false) := by
    have h0 : [tau.transSub (.send .succ), tau.transSub (.recv .zero)] =
        tau.transProc [.send .succ, .recv .zero] := rfl
    rw [<- h0]
    have hpre : tau.bang = ([.take 1] ++ t2s) ++ (.put 1 :: rest) := by
      rw [hbeq]; simp [List.append_assoc]
    have hst : tau.transSub (.send .succ) =
        LockSubproc.mk (([.take 1] ++ t2s) ++ (.put 1 :: rest)) .succ := by
      simp [LockTranslation.transSub, hpre]
    rw [hst]
    exact redStar_step_prefix_done [] [tau.transSub (.recv .zero)] K (Store.set K 1 false)
      ([.take 1] ++ t2s) (.put 1 :: rest) .succ htake
  match hq with
  | Exists.intro qm (Exists.intro qr (Exists.intro qtail
      (And.intro hqeq (And.intro hqnor (Exists.intro DK hDK))))) =>
    have hle : (forall j : Fin 2, Not (j = 1) -> (Store.set K 1 false) j = K j) /\
        (K 1 = false -> (Store.set K 1 false) 1 = false) :=
      And.intro (fun j hj => Store.set_ne K hj false) (fun _ => Store.set_self K 1 false)
    match execOps_done_of_le1 hle (execOps_term_done (t2 := .zero) hDK) with
    | Exists.intro E1 (And.intro hE1 hagree) =>
      have hmem : Membership.mem (qm ++ [.put 1] ++ qr) (.put 1) \/
          Membership.mem (qm ++ [.put 1] ++ qr) (.take 1) := Or.inl (by simp)
      have hDK1 : DK 1 = true := by
        have hDK' : execOps K (qm ++ (.put 1 :: qr)) .zero = ExecRes.done .zero DK := by
          simpa [List.append_assoc] using hDK
        match execOps_prefix_done_decomp hDK' with
        | Exists.intro Dq (And.intro _ hm) =>
          simp only [execOps] at hm
          cases hqi : Dq 1
          . rw [hqi] at hm; simp only [Bool.false_eq_true, ite_false] at hm
            rw [execOps_noOpOn_preserves hqnor hm, Store.set_self]
          . rw [hqi] at hm; simp only [ite_true] at hm; cases hm
      have hE1_1 : E1 1 = true := by rw [execOps_done_eq_of_mem hE1 hDK hmem, hDK1]
      have hblkQ : execOps (Store.set K 1 false) tau.ques .zero =
          ExecRes.blocked 1 qtail .zero E1 := by
        rw [hqeq]
        have heq_app : qm ++ [.put 1] ++ qr ++ [.put 1] ++ qtail =
            (qm ++ [.put 1] ++ qr) ++ (.put 1 :: qtail) := by simp [List.append_assoc]
        rw [heq_app, execOps_append _ E1 _ _ .zero hE1]
        simp [execOps, hE1_1]
      match redStar_of_execOps_blocked [LockSubproc.mk (.put 1 :: rest) .succ] []
          (Store.set K 1 false) E1 tau.ques qtail 1 .zero hblkQ with
      | And.intro _ hredQ =>
        refine flat_deadlock_contra hf
          (@isFlatSync_pair (.send .succ) (.recv .zero) trivial trivial)
          (syncMustConv_succ_left .zero)
          (RedStar.trans hredB (by simpa [LockTranslation.transSub] using hredQ)) ?_
        intro sub hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        cases hm with
        | inl h1 => rw [h1]; exact Or.inr (Exists.intro 1 (Exists.intro rest (And.intro rfl hE1_1)))
        | inr h2 => rw [h2]; exact Or.inr (Exists.intro 1 (Exists.intro qtail (And.intro rfl hE1_1)))


/-! ## Section 3: Lemmas 5.6-5.8 and Proposition 5.9 (Section 5.1) -/

/-- After double-0 prefix and take-1 middle, store equals `(true, false)`. -/
theorem double0_db_eq_true_false {K Db : Store 2} {m1 r1 : List (LockOp 2)}
    (hno : NoOpOn 0 r1) (hrend : Exists fun r1p => r1 = r1p ++ [.take 1])
    (hDb : execOps K (m1 ++ [.put 0] ++ r1) .zero = ExecRes.done .zero Db) :
    Db = store2 true false := by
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
    have hDb0 : Db 0 = true := by rw [execOps_noOpOn_preserves hno hr, Store.set_self]
    have hDb1 : Db 1 = false := by
      match hrend with
      | Exists.intro r1p hr1p =>
        rw [hr1p] at hr
        match execOps_prefix_done_decomp hr with
        | Exists.intro Dp (And.intro _ htk) =>
          simp only [execOps, ExecRes.done.injEq] at htk
          rw [<- htk.2, Store.set_self]
    rw [store2_eta Db, hDb0, hDb1]

/-- Advances `tau(!)` past its initial `take 1` prefix cleanly. -/
theorem bang_step_from_bpre_take1 {K C : Store 2}
    {m1 r1 b_tail bpre brest : List (LockOp 2)} {Db DKpre DC : Store 2}
    (hno : NoOpOn 0 r1) (hrend : Exists fun r1p => r1 = r1p ++ [.take 1])
    (hDb : execOps K (m1 ++ [.put 0] ++ r1) .zero = ExecRes.done .zero Db)
    (heq_full : m1 ++ [.put 0] ++ r1 ++ [.put 0] ++ b_tail = bpre ++ [.take 1] ++ brest)
    (hnob : NoOpOn 1 bpre)
    (hKpre : execOps K bpre .zero = ExecRes.done .zero DKpre)
    (hCpre : execOps C bpre .succ = ExecRes.done .succ DC)
    (hagree0 : DC 0 = DKpre 0) :
    execOps C (m1 ++ [.put 0] ++ r1) .succ = ExecRes.done .succ (store2 true false) := by
  have hDb_eq : Db = store2 true false := double0_db_eq_true_false hno hrend hDb
  have hsplit : Exists fun mid => m1 ++ [.put 0] ++ r1 = bpre ++ [.take 1] ++ mid := by
    cases splitAtLock 1 (m1 ++ [.put 0] ++ r1) with
    | inl hno1 =>
      match hrend with
      | Exists.intro r1p hr1p =>
        exact False.elim ((hno1 (.take 1) (by rw [hr1p]; simp)).2 rfl)
    | inr hex =>
      match hex with
      | Exists.intro pre (Exists.intro op1 (Exists.intro mid (And.intro hmeq (And.intro hnopre hop1)))) =>
        have hjoin : pre ++ [op1] ++ (mid ++ [.put 0] ++ b_tail) = bpre ++ [.take 1] ++ brest := by
          have := heq_full
          rw [hmeq] at this
          simpa [List.append_assoc] using this
        match prefix_first_op_unique hnopre hnob hop1 (Or.inr rfl) hjoin with
        | And.intro h1 (And.intro h2 _) =>
          rw [h1, h2] at hmeq; exact Exists.intro mid hmeq
  match hsplit with
  | Exists.intro mid hmid =>
    rw [hmid] at hDb; rw [hmid]
    have hDb' : execOps K (bpre ++ (.take 1 :: mid)) .zero = ExecRes.done .zero Db := by
      simpa [List.append_assoc] using hDb
    match execOps_prefix_done_decomp hDb' with
    | Exists.intro DK1 (And.intro hK1' hKmid) =>
      rw [hKpre, ExecRes.done.injEq] at hK1'
      rw [<- hK1'.2] at hKmid
      simp only [execOps] at hKmid
      have hmid_eq : execOps (Store.set DC 1 false) mid .succ = ExecRes.done .succ Db := by
        have hst : Store.set DC 1 false = Store.set DKpre 1 false := by
          funext i; cases fin2_cases i with
          | inl h0 => rw [h0, Store.set_ne DC (by decide) false, Store.set_ne DKpre (by decide) false, hagree0]
          | inr h1 => rw [h1, Store.set_self, Store.set_self]
        rw [hst]; exact execOps_term_done (t2 := .succ) hKmid
      have hpref := execOps_append C DC bpre (.take 1 :: mid) .succ hCpre
      have htail : execOps DC (.take 1 :: mid) .succ = ExecRes.done .succ (store2 true false) := by
        simp only [execOps]; rw [hmid_eq, hDb_eq]
      have hres := hpref.trans htail
      simpa [List.append_assoc] using hres

private theorem put0_drain_at0 {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) (n : Nat) (freshOps remQ : List (LockOp 2))
    (hremq_stuck : remQ = [] \/ Exists fun r => remQ = .put 0 :: r)
    (hpush_any : forall c0 c1 : Bool,
      Exists fun restB => Exists fun c1' =>
        RedStar (LockStep 2) ([LockSubproc.mk freshOps .succ], store2 c0 c1)
          ([LockSubproc.mk (.put 0 :: restB) .succ], store2 true c1'))
    (stuck : LockProc 2) (fresh : Nat) (c1 : Bool)
    (hstuck : forall u, Membership.mem stuck u -> Exists fun r => u.ops = .put 0 :: r)
    (hinit : RedStar (LockStep 2)
      (tau.transProc (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]), K)
      (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ) ++ [LockSubproc.mk remQ .zero],
        store2 true c1)) : False := by
  induction fresh generalizing stuck c1 with
  | zero =>
    simp only [List.replicate, List.append_nil] at hinit
    refine flat_deadlock_contra hf (isFlatSync_rep_sendSucc_recvZero (n + 1))
      (syncMustConv_rep_sendSucc_recvZero n) hinit ?_
    intro sub hm; simp only [List.mem_append, List.mem_singleton] at hm
    cases hm with
    | inl hs =>
      match hstuck sub hs with
      | Exists.intro r hr => exact Or.inr (Exists.intro 0 (Exists.intro r (And.intro hr rfl)))
    | inr hq =>
      rw [hq]
      cases hremq_stuck with
      | inl hnil => exact Or.inl (And.intro hnil rfl)
      | inr hp =>
        match hp with
        | Exists.intro r hr => exact Or.inr (Exists.intro 0 (Exists.intro r (And.intro hr rfl)))
  | succ f ih =>
    match hpush_any true c1 with
    | Exists.intro restB (Exists.intro c1' hstep) =>
      have hstep1 := lockRedStar_frame_right
        (List.replicate f (LockSubproc.mk freshOps .succ) ++ [LockSubproc.mk remQ .zero]) hstep
      have hstep2 := lockRedStar_frame_left stuck hstep1
      have hrep : List.replicate (f + 1) (LockSubproc.mk freshOps .succ) =
          [LockSubproc.mk freshOps .succ] ++ List.replicate f (LockSubproc.mk freshOps .succ) := rfl
      rw [hrep] at hinit
      have hstep2' : RedStar (LockStep 2)
          (stuck ++ ([LockSubproc.mk freshOps .succ] ++
            List.replicate f (LockSubproc.mk freshOps .succ)) ++ [LockSubproc.mk remQ .zero],
            store2 true c1)
          ((stuck ++ [LockSubproc.mk (.put 0 :: restB) .succ]) ++
            List.replicate f (LockSubproc.mk freshOps .succ) ++ [LockSubproc.mk remQ .zero],
            store2 true c1') := by
        simpa [List.append_assoc] using hstep2
      refine ih (stuck ++ [LockSubproc.mk (.put 0 :: restB) .succ]) c1' (fun u hu => by
        simp only [List.mem_append, List.mem_singleton] at hu
        cases hu with
        | inl hl => exact hstuck u hl
        | inr hr => rw [hr]; exact Exists.intro restB rfl) (RedStar.trans hinit hstep2')

private theorem put0_drain_fixed_tt {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) (n : Nat) (freshOps rq restB_tt : List (LockOp 2))
    (hrd_tt : RedStar (LockStep 2) ([LockSubproc.mk freshOps .succ], store2 true true)
      ([LockSubproc.mk (.put 0 :: restB_tt) .succ], store2 true true))
    (stuck : LockProc 2) (fresh : Nat)
    (hstuck : forall u, Membership.mem stuck u -> Exists fun r => u.ops = .put 0 :: r)
    (hinit : RedStar (LockStep 2)
      (tau.transProc (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]), K)
      (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ) ++
        [LockSubproc.mk (.put 1 :: rq) .zero], store2 true true)) : False := by
  induction fresh generalizing stuck with
  | zero =>
    simp only [List.replicate, List.append_nil] at hinit
    refine flat_deadlock_contra hf (isFlatSync_rep_sendSucc_recvZero (n + 1))
      (syncMustConv_rep_sendSucc_recvZero n) hinit ?_
    intro sub hm; simp only [List.mem_append, List.mem_singleton] at hm
    cases hm with
    | inl hs =>
      match hstuck sub hs with
      | Exists.intro r hr => exact Or.inr (Exists.intro 0 (Exists.intro r (And.intro hr rfl)))
    | inr hq => rw [hq]; exact Or.inr (Exists.intro 1 (Exists.intro rq (And.intro rfl rfl)))
  | succ f ih =>
    have hstep1 := lockRedStar_frame_right
      (List.replicate f (LockSubproc.mk freshOps .succ) ++
        [LockSubproc.mk (.put 1 :: rq) .zero]) hrd_tt
    have hstep2 := lockRedStar_frame_left stuck hstep1
    have hrep : List.replicate (f + 1) (LockSubproc.mk freshOps .succ) =
        [LockSubproc.mk freshOps .succ] ++ List.replicate f (LockSubproc.mk freshOps .succ) := rfl
    rw [hrep] at hinit
    have hstep2' : RedStar (LockStep 2)
        (stuck ++ ([LockSubproc.mk freshOps .succ] ++
          List.replicate f (LockSubproc.mk freshOps .succ)) ++
          [LockSubproc.mk (.put 1 :: rq) .zero], store2 true true)
        ((stuck ++ [LockSubproc.mk (.put 0 :: restB_tt) .succ]) ++
          List.replicate f (LockSubproc.mk freshOps .succ) ++
          [LockSubproc.mk (.put 1 :: rq) .zero], store2 true true) := by
      simpa [List.append_assoc] using hstep2
    refine ih (stuck ++ [LockSubproc.mk (.put 0 :: restB_tt) .succ]) (fun u hu => by
      simp only [List.mem_append, List.mem_singleton] at hu
      cases hu with
      | inl hl => exact hstuck u hl
      | inr hr => rw [hr]; exact Exists.intro restB_tt rfl) (RedStar.trans hinit hstep2')

/-- Induction loop forcing remaining `put 1` suffix deadlock. -/
theorem put0_remQ_loop {K : Store 2} {tau : LockTranslation 2}
    (hf : FlatMustConvAt2 K tau) (n : Nat) (freshOps : List (LockOp 2))
    (hpush0 : forall c1 : Bool,
      Exists fun restB => Exists fun c1' =>
        RedStar (LockStep 2) ([LockSubproc.mk freshOps .succ], store2 false c1)
          ([LockSubproc.mk (.put 0 :: restB) .succ], store2 true c1'))
    (hfin : (Exists fun restF => freshOps = .put 0 :: restF) \/
      (forall c0 c1 : Bool, Exists fun restB => Exists fun c1' =>
        RedStar (LockStep 2) ([LockSubproc.mk freshOps .succ], store2 c0 c1)
          ([LockSubproc.mk (.put 0 :: restB) .succ], store2 true c1')))
    (remQ : List (LockOp 2)) (stuck : LockProc 2) (fresh : Nat) (c1 : Bool)
    (hstuck : forall u, Membership.mem stuck u -> Exists fun r => u.ops = .put 0 :: r)
    (hlen : remQ.length <= fresh)
    (hinit : RedStar (LockStep 2)
      (tau.transProc (List.replicate (n + 1) (.send .succ) ++ [.recv .zero]), K)
      (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ) ++
        [LockSubproc.mk remQ .zero], store2 true c1)) : False := by
  induction remQ generalizing stuck fresh c1 with
  | nil =>
    cases hfin with
    | inl hput0 =>
      match hput0 with
      | Exists.intro restF hfops =>
        refine flat_deadlock_contra hf (isFlatSync_rep_sendSucc_recvZero (n + 1))
          (syncMustConv_rep_sendSucc_recvZero n) hinit ?_
        intro sub hm; simp only [List.mem_append, List.mem_singleton] at hm
        cases hm with
        | inl hl =>
          simp only [List.mem_replicate] at hl
          cases hl with
          | inl hs =>
            match hstuck sub hs with
            | Exists.intro r hr => exact Or.inr (Exists.intro 0 (Exists.intro r (And.intro hr rfl)))
          | inr hf =>
            rw [hf.2, hfops]; exact Or.inr (Exists.intro 0 (Exists.intro restF (And.intro rfl rfl)))
        | inr hq => rw [hq]; exact Or.inl (And.intro rfl rfl)
    | inr hpush_any =>
      exact put0_drain_at0 hf n freshOps [] (Or.inl rfl) hpush_any stuck fresh c1 hstuck hinit
  | cons op rq ih =>
    cases op with
    | take j =>
      cases fin2_cases j with
      | inl hj0 =>
        subst hj0
        have hstepQ : RedStar (LockStep 2)
            (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ) ++
              [LockSubproc.mk (.take 0 :: rq) .zero], store2 true c1)
            (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ) ++
              [LockSubproc.mk rq .zero], store2 false c1) := by
          have hs := LockStep.takeStep
            (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ))
            [] 0 rq .zero (store2 true c1)
          rw [store2_set0] at hs
          simpa [List.append_assoc] using RedStar.head hs (RedStar.refl _)
        have hf_pos : Exists fun f => fresh = f + 1 := by
          cases fresh with
          | zero => simp at hlen
          | succ f => exact Exists.intro f rfl
        match hf_pos with
        | Exists.intro f hfeq =>
          rw [hfeq] at hinit hstepQ hlen
          match hpush0 c1 with
          | Exists.intro restB (Exists.intro c1' hstep) =>
            have hstepF1 := lockRedStar_frame_right
              (List.replicate f (LockSubproc.mk freshOps .succ) ++ [LockSubproc.mk rq .zero]) hstep
            have hstepF2 := lockRedStar_frame_left stuck hstepF1
            have hrep : List.replicate (f + 1) (LockSubproc.mk freshOps .succ) =
                [LockSubproc.mk freshOps .succ] ++ List.replicate f (LockSubproc.mk freshOps .succ) := rfl
            have hstepF2' : RedStar (LockStep 2)
                (stuck ++ ([LockSubproc.mk freshOps .succ] ++
                  List.replicate f (LockSubproc.mk freshOps .succ)) ++ [LockSubproc.mk rq .zero],
                  store2 false c1)
                ((stuck ++ [LockSubproc.mk (.put 0 :: restB) .succ]) ++
                  List.replicate f (LockSubproc.mk freshOps .succ) ++ [LockSubproc.mk rq .zero],
                  store2 true c1') := by
              simpa [List.append_assoc] using hstepF2
            have hc := RedStar.trans hinit hstepQ
            rw [hrep] at hc
            exact ih (stuck ++ [LockSubproc.mk (.put 0 :: restB) .succ]) f c1' (fun u hu => by
              simp only [List.mem_append, List.mem_singleton] at hu
              cases hu with
              | inl hl => exact hstuck u hl
              | inr hr => rw [hr]; exact Exists.intro restB rfl)
              (Nat.le_of_succ_le_succ hlen) (RedStar.trans hc hstepF2')
      | inr hj1 =>
        subst hj1
        have hstepQ : RedStar (LockStep 2)
            (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ) ++
              [LockSubproc.mk (.take 1 :: rq) .zero], store2 true c1)
            (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ) ++
              [LockSubproc.mk rq .zero], store2 true false) := by
          have hs := LockStep.takeStep
            (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ))
            [] 1 rq .zero (store2 true c1)
          rw [store2_set1] at hs
          simpa [List.append_assoc] using RedStar.head hs (RedStar.refl _)
        exact ih stuck fresh false hstuck (Nat.le_trans (Nat.le_succ _) hlen)
          (RedStar.trans hinit hstepQ)
    | put j =>
      cases fin2_cases j with
      | inl hj0 =>
        subst hj0
        cases hfin with
        | inl hput0 =>
          match hput0 with
          | Exists.intro restF hfops =>
            refine flat_deadlock_contra hf (isFlatSync_rep_sendSucc_recvZero (n + 1))
              (syncMustConv_rep_sendSucc_recvZero n) hinit ?_
            intro sub hm; simp only [List.mem_append, List.mem_singleton] at hm
            cases hm with
            | inl hl =>
              simp only [List.mem_replicate] at hl
              cases hl with
              | inl hs =>
                match hstuck sub hs with
                | Exists.intro r hr => exact Or.inr (Exists.intro 0 (Exists.intro r (And.intro hr rfl)))
              | inr hf =>
                rw [hf.2, hfops]; exact Or.inr (Exists.intro 0 (Exists.intro restF (And.intro rfl rfl)))
            | inr hq => rw [hq]; exact Or.inr (Exists.intro 0 (Exists.intro rq (And.intro rfl rfl)))
        | inr hpush_any =>
          exact put0_drain_at0 hf n freshOps (.put 0 :: rq) (Or.inr (Exists.intro rq rfl))
            hpush_any stuck fresh c1 hstuck hinit
      | inr hj1 =>
        subst hj1
        cases hc1 : c1
        . rw [hc1] at hinit
          have hstepQ : RedStar (LockStep 2)
              (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ) ++
                [LockSubproc.mk (.put 1 :: rq) .zero], store2 true false)
              (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ) ++
                [LockSubproc.mk rq .zero], store2 true true) := by
            have hs := LockStep.putStep
              (stuck ++ List.replicate fresh (LockSubproc.mk freshOps .succ))
              [] 1 rq .zero (store2 true false) rfl
            rw [store2_set1] at hs
            simpa [List.append_assoc] using RedStar.head hs (RedStar.refl _)
          exact ih stuck fresh true hstuck (Nat.le_trans (Nat.le_succ _) hlen)
            (RedStar.trans hinit hstepQ)
        . cases hfin with
          | inl hput0 =>
            match hput0 with
            | Exists.intro restF hfops =>
              rw [hc1] at hinit
              refine flat_deadlock_contra hf (isFlatSync_rep_sendSucc_recvZero (n + 1))
                (syncMustConv_rep_sendSucc_recvZero n) hinit ?_
              intro sub hm; simp only [List.mem_append, List.mem_singleton] at hm
              cases hm with
              | inl hl =>
                simp only [List.mem_replicate] at hl
                cases hl with
                | inl hs =>
                  match hstuck sub hs with
                  | Exists.intro r hr => exact Or.inr (Exists.intro 0 (Exists.intro r (And.intro hr rfl)))
                | inr hf =>
                  rw [hf.2, hfops]; exact Or.inr (Exists.intro 0 (Exists.intro restF (And.intro rfl rfl)))
              | inr hq => rw [hq]; exact Or.inr (Exists.intro 1 (Exists.intro rq (And.intro rfl rfl)))
          | inr hpush_any =>
            have hf_pos : Exists fun f => fresh = f + 1 := by
              cases fresh with
              | zero => simp at hlen
              | succ f => exact Exists.intro f rfl
            match hf_pos with
            | Exists.intro f hfeq =>
              rw [hfeq, hc1] at hinit; rw [hfeq] at hlen
              match hpush_any true true with
              | Exists.intro restB (Exists.intro c1' hstep) =>
                have hstepF1 := lockRedStar_frame_right
                  (List.replicate f (LockSubproc.mk freshOps .succ) ++
                    [LockSubproc.mk (.put 1 :: rq) .zero]) hstep
                have hstepF2 := lockRedStar_frame_left stuck hstepF1
                have hrep : List.replicate (f + 1) (LockSubproc.mk freshOps .succ) =
                    [LockSubproc.mk freshOps .succ] ++ List.replicate f (LockSubproc.mk freshOps .succ) := rfl
                rw [hrep] at hinit
                have hstepF2' : RedStar (LockStep 2)
                    (stuck ++ ([LockSubproc.mk freshOps .succ] ++
                      List.replicate f (LockSubproc.mk freshOps .succ)) ++
                      [LockSubproc.mk (.put 1 :: rq) .zero], store2 true true)
                    ((stuck ++ [LockSubproc.mk (.put 0 :: restB) .succ]) ++
                      List.replicate f (LockSubproc.mk freshOps .succ) ++
                      [LockSubproc.mk (.put 1 :: rq) .zero], store2 true c1') := by
                  simpa [List.append_assoc] using hstepF2
                have hafterF := RedStar.trans hinit hstepF2'
                cases hc1' : c1'
                . rw [hc1'] at hafterF
                  have hstepQ : RedStar (LockStep 2)
                      ((stuck ++ [LockSubproc.mk (.put 0 :: restB) .succ]) ++
                        List.replicate f (LockSubproc.mk freshOps .succ) ++
                        [LockSubproc.mk (.put 1 :: rq) .zero], store2 true false)
                      ((stuck ++ [LockSubproc.mk (.put 0 :: restB) .succ]) ++
                        List.replicate f (LockSubproc.mk freshOps .succ) ++
                        [LockSubproc.mk rq .zero], store2 true true) := by
                    have hs := LockStep.putStep
                      ((stuck ++ [LockSubproc.mk (.put 0 :: restB) .succ]) ++
                        List.replicate f (LockSubproc.mk freshOps .succ))
                      [] 1 rq .zero (store2 true false) rfl
                    rw [store2_set1] at hs
                    simpa [List.append_assoc] using RedStar.head hs (RedStar.refl _)
                  exact ih (stuck ++ [LockSubproc.mk (.put 0 :: restB) .succ]) f true (fun u hu => by
                    simp only [List.mem_append, List.mem_singleton] at hu
                    cases hu with
                    | inl hl => exact hstuck u hl
                    | inr hr => rw [hr]; exact Exists.intro restB rfl)
                    (Nat.le_of_succ_le_succ hlen) (RedStar.trans hafterF hstepQ)
                . rw [hc1'] at hstep hafterF
                  exact put0_drain_fixed_tt hf n freshOps rq restB hstep
                    (stuck ++ [LockSubproc.mk (.put 0 :: restB) .succ]) f (fun u hu => by
                      simp only [List.mem_append, List.mem_singleton] at hu
                      cases hu with
                      | inl hl => exact hstuck u hl
                      | inr hr => rw [hr]; exact Exists.intro restB rfl) hafterF


/-- Decomposes `tau(?)` under `.double 1` blocking prefix. -/
theorem double1_ques_decomp {K : Store 2} {tau : LockTranslation 2}
    (hq : HasBlockingPrefix K tau.ques (.double 1)) :
    Exists fun qm => Exists fun qr => Exists fun qtail => Exists fun Dq =>
      tau.ques = qm ++ [.put 1] ++ qr ++ [.put 1] ++ qtail /\
      NoOpOn 1 qr /\
      execOps K (qm ++ [.put 1] ++ qr) .zero = ExecRes.done .zero Dq /\
      Dq 1 = true /\
      (LockOp.put 1 :: qtail).length <= tau.ques.length := by
  match hq with
  | Exists.intro qm (Exists.intro qr (Exists.intro qtail
      (And.intro hqeq (And.intro hqnor (Exists.intro Dq hDK))))) =>
    have hDq1 : Dq 1 = true := by
      have hDK' : execOps K (qm ++ (.put 1 :: qr)) .zero = ExecRes.done .zero Dq := by
        simpa [List.append_assoc] using hDK
      match execOps_prefix_done_decomp hDK' with
      | Exists.intro D1 (And.intro _ hm) =>
        simp only [execOps] at hm
        cases h1 : D1 1
        . rw [h1] at hm; simp only [Bool.false_eq_true, ite_false] at hm
          rw [execOps_noOpOn_preserves hqnor hm, Store.set_self]
        . rw [h1] at hm; simp only [ite_true] at hm; cases hm
    have hlen : (LockOp.put 1 :: qtail).length <= tau.ques.length := by
      rw [hqeq]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      rw [Nat.add_assoc (qm.length + 1 + qr.length) 1 qtail.length, Nat.add_comm 1 qtail.length]
      exact Nat.le_add_left (qtail.length + 1) (qm.length + 1 + qr.length)
    exact Exists.intro qm (Exists.intro qr (Exists.intro qtail (Exists.intro Dq
      (And.intro hqeq (And.intro hqnor (And.intro hDK (And.intro hDq1 hlen)))))))

/-- Translates replicated `!X` alongside `?0`. -/
theorem transProc_rep_sendSucc_recvZero (tau : LockTranslation 2) (m : Nat) :
    tau.transProc (List.replicate m (.send .succ) ++ [.recv .zero]) =
      List.replicate m (LockSubproc.mk tau.bang .succ) ++ [LockSubproc.mk tau.ques .zero] := by
  simp only [LockTranslation.transProc, List.map_append, List.map_replicate,
    List.map_cons, List.map_nil, LockTranslation.transSub, List.append_nil]

/-- Strips identical lock prefixes across replicated processes. -/
theorem redStar_strip_all_reps {k : Nat} (pre : List (LockOp k)) (suf : List (LockOp k))
    (m : Nat) (C C' : Store k) (post : LockProc k)
    (h1 : execOps C pre .succ = ExecRes.done .succ C')
    (h2 : execOps C' pre .succ = ExecRes.done .succ C') :
    RedStar (LockStep k)
      (List.replicate (m + 1) (LockSubproc.mk (pre ++ suf) .succ) ++ post, C)
      (List.replicate (m + 1) (LockSubproc.mk suf .succ) ++ post, C') := by
  have hkeep : forall p : Nat, RedStar (LockStep k)
      (List.replicate p (LockSubproc.mk (pre ++ suf) .succ) ++ post, C')
      (List.replicate p (LockSubproc.mk suf .succ) ++ post, C') := by
    intro p
    induction p with
    | zero => exact RedStar.refl _
    | succ j ih =>
      have ha := redStar_step_prefix_done []
        (List.replicate j (LockSubproc.mk (pre ++ suf) .succ) ++ post) C' C' pre suf .succ h2
      have hb := lockRedStar_frame_left [LockSubproc.mk suf .succ] ih
      exact RedStar.trans (by simpa [List.replicate_succ, List.append_assoc] using ha)
        (by simpa [List.replicate_succ, List.append_assoc] using hb)
  have hf := redStar_step_prefix_done []
    (List.replicate m (LockSubproc.mk (pre ++ suf) .succ) ++ post) C C' pre suf .succ h1
  have hr := lockRedStar_frame_left [LockSubproc.mk suf .succ] (hkeep m)
  exact RedStar.trans (by simpa [List.replicate_succ, List.append_assoc] using hf)
    (by simpa [List.replicate_succ, List.append_assoc] using hr)

end PNP.SchmidtSabel21
