/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchmidtSabel21SyncLockCore

/-!
# Schmidt-Schauss and Sabel (2021): Three-Lock Translation and Blocking Standardization

This module formalizes the positive translation result (`Theorem 2.9`, Appendix A) and
the blocking-variant standardization bijection (`Theorem B.4`, Appendix B) from:
- Manfred Schmidt-Schauss and David Sabel,
  *"Minimal Translations from Synchronous Communication to Synchronizing Locks"*,
  *EXPRESS/SOS 2021*, EPTCS Vol. 339, pp. 59-75 (`doi:10.4204/EPTCS.339.7`,
  `arXiv:2108.11226v1`; Extended Version `arXiv:2107.14651v2`), Sections 2.3-2.4,
  Appendices A and B.

## Main Contents

1. **Three-Lock Compositional Translation (`Theorem 2.9`, Appendix A):**
   - `tau3Bang = [put 0, take 2, put 1, take 0]` (`P1 T3 P2 T1`),
     `tau3Ques = [put 2, take 1]` (`P3 T2`), and `initStore3 = (false, true, true)`.
   - Exact 6-phase protocol invariant `Tau3State` proving all four correctness implications
     (`theorem_2_9_tau3_correct`) and the concrete length-8 variant from Section 2.3.
2. **General Blocking Variants and Standardization (`Definition B.1`, `Theorem B.4`):**
   - `BlockingMode` (`b` / `n`), `BlockingPattern k`, and `GenLockStep k BP` where
     either `P_i` blocks on full or `T_i` blocks on empty.
   - Standardization bijection `stdTrans`, exact step-for-step simulation
     (`genLockStep_std_iff`), and full preservation/reflection of observational correctness
     (`theorem_b_4_standardization`).

All code uses pure Lean 4 core (`ml = 0`, `R = 0`, zero Mathlib imports).
-/

set_option autoImplicit false

namespace PNP.SchmidtSabel21

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Three-Lock Translation `tau3` (Theorem 2.9, Appendix A) -/

/-- Send translation `tau(!) = P1 T3 P2 T1` (`Theorem 2.9`, 0-indexed over `Fin 3`). -/
def tau3Bang : List (LockOp 3) :=
  [.put 0, .take 2, .put 1, .take 0]

/-- Receive translation `tau(?) = P3 T2` (`Theorem 2.9`, 0-indexed over `Fin 3`). -/
def tau3Ques : List (LockOp 3) :=
  [.put 2, .take 1]

/-- The 3-lock compositional translation `tau3` of `Theorem 2.9`. -/
def tau3 : LockTranslation 3 :=
  LockTranslation.mk tau3Bang tau3Ques

/-- Helper building a `Store 3` from a 3-tuple of booleans. -/
def store3 (b0 b1 b2 : Bool) : Store 3 :=
  fun i => match i.1 with
    | 0 => b0
    | 1 => b1
    | _ => b2

/-- Initial store `(empty, full, full)` (`(false, true, true)`) for `Theorem 2.9`. -/
def initStore3 : Store 3 :=
  store3 false true true

private def subWith3 (pref : List (LockOp 3)) (u : SyncSubproc) : LockSubproc 3 :=
  let sub := tau3.transSub u
  { ops := pref ++ sub.ops, term := sub.term }

private theorem subWith3_nil (u : SyncSubproc) :
    subWith3 [] u = tau3.transSub u := rfl

private theorem tau3_transSub_ops_head (u : SyncSubproc) :
    (tau3.transSub u).ops = [] \/
    (exists rest, (tau3.transSub u).ops = .put 0 :: rest) \/
    (exists rest, (tau3.transSub u).ops = .put 2 :: rest) := by
  cases u with
  | zero => exact Or.inl rfl
  | succ => exact Or.inl rfl
  | send u1 => exact Or.inr (Or.inl (Exists.intro _ rfl))
  | recv u2 => exact Or.inr (Or.inr (Exists.intro _ rfl))

private theorem tau3_transSub_blocked_at_full02 {C : Store 3}
    (h0 : C 0 = true) (h2 : C 2 = true) (u : SyncSubproc)
    (op : LockOp 3) (rest : List (LockOp 3)) (hops : (tau3.transSub u).ops = op :: rest) :
    exists i : Fin 3, op = .put i /\ C i = true := by
  rcases tau3_transSub_ops_head u with hnil | hp0 | hp2
  . rw [hnil] at hops; cases hops
  . match hp0 with
    | Exists.intro r hr =>
      rw [hr] at hops; cases hops
      exact Exists.intro 0 (And.intro rfl h0)
  . match hp2 with
    | Exists.intro r hr =>
      rw [hr] at hops; cases hops
      exact Exists.intro 2 (And.intro rfl h2)

private theorem tau3_transProc_blocked_at_full02 {C : Store 3}
    (h0 : C 0 = true) (h2 : C 2 = true) (R : SyncProc)
    {pre post : LockProc 3} {op : LockOp 3} {rest : List (LockOp 3)} {t : Terminal}
    (hsplit : tau3.transProc R = pre ++ [LockSubproc.mk (op :: rest) t] ++ post) :
    exists i : Fin 3, op = .put i /\ C i = true := by
  have hmem : Membership.mem (tau3.transProc R) (LockSubproc.mk (op :: rest) t) := by
    rw [hsplit]; simp
  simp only [LockTranslation.transProc, List.mem_map] at hmem
  match hmem with
  | Exists.intro u (And.intro _ heq) =>
    have hops : (tau3.transSub u).ops = op :: rest := by rw [heq]
    exact tau3_transSub_blocked_at_full02 h0 h2 u op rest hops

private theorem tau3_transSub_not_succ_of_nonempty (pref : List (LockOp 3))
    (hne : Not (pref = [])) (u : SyncSubproc) :
    Not (subWith3 pref u = { ops := [], term := .succ }) := by
  intro heq
  have hops : (subWith3 pref u).ops = [] := congrArg LockSubproc.ops heq
  cases pref with
  | nil => exact hne rfl
  | cons x xs => cases hops

private theorem isSuccLock_tau3_transProc_iff (P : SyncProc) :
    IsSuccLock (tau3.transProc P) <-> IsSuccSync P := by
  constructor
  . intro h
    simp only [IsSuccLock, LockTranslation.transProc, List.mem_map] at h
    match h with
    | Exists.intro u (And.intro hu heq) =>
      cases u with
      | zero => simp [LockTranslation.transSub] at heq
      | succ => exact hu
      | send u1 => simp [LockTranslation.transSub, tau3, tau3Bang] at heq
      | recv u2 => simp [LockTranslation.transSub, tau3, tau3Ques] at heq
  . intro h
    simp only [IsSuccLock, LockTranslation.transProc, List.mem_map]
    exact Exists.intro .succ (And.intro h rfl)

private inductive Tau3State (P : SyncProc) : LockProc 3 -> Store 3 -> Prop where
  | s0 (L : LockProc 3) :
      L.Perm (tau3.transProc P) ->
      Tau3State P L (store3 false true true)
  | s1 (rest : SyncProc) (u1 : SyncSubproc) (L : LockProc 3) :
      P.Perm (.send u1 :: rest) ->
      L.Perm (subWith3 [.take 2, .put 1, .take 0] u1 :: tau3.transProc rest) ->
      Tau3State P L (store3 true true true)
  | s2 (rest : SyncProc) (u1 : SyncSubproc) (L : LockProc 3) :
      P.Perm (.send u1 :: rest) ->
      L.Perm (subWith3 [.put 1, .take 0] u1 :: tau3.transProc rest) ->
      Tau3State P L (store3 true true false)
  | s3 (rest : SyncProc) (u1 u2 : SyncSubproc) (L : LockProc 3) :
      P.Perm (.send u1 :: .recv u2 :: rest) ->
      L.Perm (subWith3 [.put 1, .take 0] u1 :: subWith3 [.take 1] u2 :: tau3.transProc rest) ->
      Tau3State P L (store3 true true true)
  | s4 (rest : SyncProc) (u1 u2 : SyncSubproc) (L : LockProc 3) :
      P.Perm (.send u1 :: .recv u2 :: rest) ->
      L.Perm (subWith3 [.put 1, .take 0] u1 :: tau3.transProc (u2 :: rest)) ->
      Tau3State P L (store3 true false true)
  | s5 (rest : SyncProc) (u1 u2 : SyncSubproc) (L : LockProc 3) :
      P.Perm (.send u1 :: .recv u2 :: rest) ->
      L.Perm (subWith3 [.take 0] u1 :: tau3.transProc (u2 :: rest)) ->
      Tau3State P L (store3 true true true)

private theorem tau3State_perm {P P' : SyncProc} {L L' : LockProc 3} {C : Store 3}
    (hP : P.Perm P') (hL : L.Perm L') (hst : Tau3State P L C) : Tau3State P' L' C := by
  cases hst with
  | s0 L hp =>
    have htp : (tau3.transProc P).Perm (tau3.transProc P') := List.Perm.map tau3.transSub hP
    exact Tau3State.s0 L' ((hL.symm.trans hp).trans htp)
  | s1 rest u1 L hp hl => exact Tau3State.s1 rest u1 L' (hP.symm.trans hp) (hL.symm.trans hl)
  | s2 rest u1 L hp hl => exact Tau3State.s2 rest u1 L' (hP.symm.trans hp) (hL.symm.trans hl)
  | s3 rest u1 u2 L hp hl =>
    exact Tau3State.s3 rest u1 u2 L' (hP.symm.trans hp) (hL.symm.trans hl)
  | s4 rest u1 u2 L hp hl =>
    exact Tau3State.s4 rest u1 u2 L' (hP.symm.trans hp) (hL.symm.trans hl)
  | s5 rest u1 u2 L hp hl =>
    exact Tau3State.s5 rest u1 u2 L' (hP.symm.trans hp) (hL.symm.trans hl)

private theorem perm_comm_step {P rest : SyncProc} {u1 u2 : SyncSubproc}
    (hP : P.Perm (.send u1 :: .recv u2 :: rest)) :
    Exists fun P1 : SyncProc => P1.Perm (u1 :: u2 :: rest) /\ SyncStep P P1 := by
  have h1 : SyncStep (.send u1 :: .recv u2 :: rest) (u1 :: u2 :: rest) :=
    SyncStep.comm [] [] rest u1 u2
  match syncStep_perm hP.symm h1 with
  | Exists.intro P1 (And.intro hP1 hstep) =>
    exact Exists.intro P1 (And.intro hP1.symm hstep)

private theorem tau3State_succ_implies_mayConv {P : SyncProc} {L : LockProc 3} {C : Store 3}
    (hst : Tau3State P L C) (hsucc : IsSuccLock L) : SyncMayConv P := by
  have hmem : forall {X Y : LockProc 3}, X.Perm Y -> IsSuccLock X -> IsSuccLock Y :=
    fun hp hx => hp.subset hx
  have hs_sub : forall {R : SyncProc}, IsSuccLock (tau3.transProc R) -> IsSuccSync R :=
    fun h => (isSuccLock_tau3_transProc_iff _).mp h
  have hne : forall a : LockOp 3, forall xs : List (LockOp 3), Not (a :: xs = []) := by
    intro a xs h; cases h
  cases hst with
  | s0 L hl =>
    exact mayConv_of_isSucc (hs_sub (hmem hl hsucc))
  | s1 rest u1 L hp hl =>
    have hm := hmem hl hsucc
    cases List.mem_cons.mp hm with
    | inl h0 => exact False.elim (tau3_transSub_not_succ_of_nonempty _ (hne _ _) u1 h0.symm)
    | inr hrest =>
      have hs : IsSuccSync (.send u1 :: rest) := List.mem_cons.mpr (Or.inr (hs_sub hrest))
      exact mayConv_of_isSucc (hp.symm.subset hs)
  | s2 rest u1 L hp hl =>
    have hm := hmem hl hsucc
    cases List.mem_cons.mp hm with
    | inl h0 => exact False.elim (tau3_transSub_not_succ_of_nonempty _ (hne _ _) u1 h0.symm)
    | inr hrest =>
      have hs : IsSuccSync (.send u1 :: rest) := List.mem_cons.mpr (Or.inr (hs_sub hrest))
      exact mayConv_of_isSucc (hp.symm.subset hs)
  | s3 rest u1 u2 L hp hl =>
    have hm := hmem hl hsucc
    cases List.mem_cons.mp hm with
    | inl h0 => exact False.elim (tau3_transSub_not_succ_of_nonempty _ (hne _ _) u1 h0.symm)
    | inr hm1 =>
      cases List.mem_cons.mp hm1 with
      | inl h1 => exact False.elim (tau3_transSub_not_succ_of_nonempty _ (hne _ _) u2 h1.symm)
      | inr hrest =>
        have hs : IsSuccSync (.send u1 :: .recv u2 :: rest) :=
          List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (hs_sub hrest))))
        exact mayConv_of_isSucc (hp.symm.subset hs)
  | s4 rest u1 u2 L hp hl =>
    have hm := hmem hl hsucc
    cases List.mem_cons.mp hm with
    | inl h0 => exact False.elim (tau3_transSub_not_succ_of_nonempty _ (hne _ _) u1 h0.symm)
    | inr hrest =>
      have hs : IsSuccSync (u1 :: u2 :: rest) :=
        List.mem_cons.mpr (Or.inr (hs_sub hrest))
      match perm_comm_step hp with
      | Exists.intro P1 (And.intro hP1 hstep) =>
        exact Exists.intro P1 (And.intro (RedStar.single hstep) (hP1.symm.subset hs))
  | s5 rest u1 u2 L hp hl =>
    have hm := hmem hl hsucc
    cases List.mem_cons.mp hm with
    | inl h0 => exact False.elim (tau3_transSub_not_succ_of_nonempty _ (hne _ _) u1 h0.symm)
    | inr hrest =>
      have hs : IsSuccSync (u1 :: u2 :: rest) :=
        List.mem_cons.mpr (Or.inr (hs_sub hrest))
      match perm_comm_step hp with
      | Exists.intro P1 (And.intro hP1 hstep) =>
        exact Exists.intro P1 (And.intro (RedStar.single hstep) (hP1.symm.subset hs))

private theorem transProc_split {k : Nat} (tau : LockTranslation k)
    (R : SyncProc) (pre post : LockProc k) (sub : LockSubproc k)
    (h : tau.transProc R = pre ++ [sub] ++ post) :
    Exists fun Rpre : SyncProc => Exists fun u : SyncSubproc => Exists fun Rpost : SyncProc =>
      R = Rpre ++ [u] ++ Rpost /\
      pre = tau.transProc Rpre /\
      sub = tau.transSub u /\
      post = tau.transProc Rpost := by
  have hlen : R.length = pre.length + 1 + post.length := by
    have hm := congrArg List.length h
    simp only [LockTranslation.transProc, List.length_map, List.length_append,
      List.length_cons, List.length_nil] at hm
    omega
  have hd := List.take_append_drop pre.length R
  have hrem : (R.drop pre.length).length = post.length + 1 := by
    simp only [List.length_drop, hlen]
    omega
  cases hdrop : R.drop pre.length with
  | nil => simp [hdrop] at hrem
  | cons u Rpost =>
    have hR : R = R.take pre.length ++ [u] ++ Rpost := by
      calc R = R.take pre.length ++ R.drop pre.length := hd.symm
        _ = R.take pre.length ++ [u] ++ Rpost := by rw [hdrop]; simp
    have hmap : (R.take pre.length).map tau.transSub ++ [tau.transSub u] ++ Rpost.map tau.transSub =
        pre ++ [sub] ++ post := by
      have hm := congrArg (List.map tau.transSub) hR
      simp only [List.map_append, List.map_cons, List.map_nil] at hm
      rw [<- hm]
      exact h
    have hlen1 : ((R.take pre.length).map tau.transSub).length = pre.length := by
      simp only [List.length_map, List.length_take, hlen]
      omega
    have heq1 := List.append_inj
      (by simpa [List.append_assoc] using hmap) hlen1
    have htail : tau.transSub u :: Rpost.map tau.transSub = sub :: post := heq1.2
    simp only [List.cons.injEq] at htail
    exact Exists.intro (R.take pre.length) (Exists.intro u (Exists.intro Rpost
      (And.intro hR (And.intro heq1.1.symm (And.intro htail.1.symm htail.2.symm)))))

private theorem store3_0_false : store3 false true true 0 = false := rfl
private theorem store3_1_true : store3 false true true 1 = true := rfl
private theorem store3_2_true : store3 false true true 2 = true := rfl
private theorem store3_s1_0 : store3 true true true 0 = true := rfl
private theorem store3_s1_1 : store3 true true true 1 = true := rfl
private theorem store3_s1_2 : store3 true true true 2 = true := rfl
private theorem store3_s2_0 : store3 true true false 0 = true := rfl
private theorem store3_s2_1 : store3 true true false 1 = true := rfl
private theorem store3_s2_2 : store3 true true false 2 = false := rfl
private theorem store3_s4_0 : store3 true false true 0 = true := rfl
private theorem store3_s4_1 : store3 true false true 1 = false := rfl
private theorem store3_s4_2 : store3 true false true 2 = true := rfl

private theorem store3_set_0_t : Store.set (store3 false true true) 0 true = store3 true true true := by
  funext i; match i with | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk 2 _ => rfl

private theorem store3_set_2_f : Store.set (store3 true true true) 2 false = store3 true true false := by
  funext i; match i with | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk 2 _ => rfl

private theorem store3_set_2_t : Store.set (store3 true true false) 2 true = store3 true true true := by
  funext i; match i with | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk 2 _ => rfl

private theorem store3_set_1_f : Store.set (store3 true true true) 1 false = store3 true false true := by
  funext i; match i with | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk 2 _ => rfl

private theorem store3_set_1_t : Store.set (store3 true false true) 1 true = store3 true true true := by
  funext i; match i with | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk 2 _ => rfl

private theorem store3_set_0_f : Store.set (store3 true true true) 0 false = store3 false true true := by
  funext i; match i with | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk 2 _ => rfl

private theorem lockStep_cases {k : Nat} {L L' : LockProc k} {C C' : Store k}
    (hstep : LockStep k (L, C) (L', C')) :
    (Exists fun pre : LockProc k => Exists fun post : LockProc k =>
      Exists fun i : Fin k => Exists fun rest : List (LockOp k) => Exists fun t : Terminal =>
      L = pre ++ [LockSubproc.mk (.put i :: rest) t] ++ post /\
      L' = pre ++ [LockSubproc.mk rest t] ++ post /\
      C i = false /\ C' = Store.set C i true) \/
    (Exists fun pre : LockProc k => Exists fun post : LockProc k =>
      Exists fun i : Fin k => Exists fun rest : List (LockOp k) => Exists fun t : Terminal =>
      L = pre ++ [LockSubproc.mk (.take i :: rest) t] ++ post /\
      L' = pre ++ [LockSubproc.mk rest t] ++ post /\
      C' = Store.set C i false) := by
  cases hstep with
  | putStep pre post i rest t C hempty =>
    exact Or.inl (Exists.intro pre (Exists.intro post (Exists.intro i
      (Exists.intro rest (Exists.intro t (And.intro rfl (And.intro rfl (And.intro hempty rfl))))))))
  | takeStep pre post i rest t C =>
    exact Or.inr (Exists.intro pre (Exists.intro post (Exists.intro i
      (Exists.intro rest (Exists.intro t (And.intro rfl (And.intro rfl rfl)))))))

private theorem tau3State_step {P : SyncProc} {L L' : LockProc 3} {C C' : Store 3}
    (hst : Tau3State P L C) (hstep : LockStep 3 (L, C) (L', C')) :
    Exists fun P' : SyncProc => RedStar SyncStep P P' /\ Tau3State P' L' C' := by
  cases hst with
  | s0 L0 hl =>
    match lockStep_perm hl hstep with
    | Exists.intro M' (And.intro hLM' hM') =>
      rcases lockStep_cases hM' with hput | htake
      . match hput with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL (And.intro hR' (And.intro hempty hC'))))))) =>
          match transProc_split tau3 P pre post (LockSubproc.mk (.put i :: restOp) t) hL with
          | Exists.intro Rpre (Exists.intro u (Exists.intro Rpost
              (And.intro hR (And.intro hpre (And.intro hsub hpost))))) =>
            cases u with
            | zero => simp [LockTranslation.transSub] at hsub
            | succ => simp [LockTranslation.transSub] at hsub
            | send u1 =>
              simp only [LockTranslation.transSub, tau3, tau3Bang, List.cons_append,
                LockSubproc.mk.injEq] at hsub
              match hsub with
              | And.intro hops ht =>
                simp only [List.cons.injEq] at hops
                match hops with
                | And.intro hpi hrest =>
                  have hi0 : i = 0 := by cases hpi; rfl
                  subst hi0; subst hrest; subst ht; subst hC'
                  refine Exists.intro P (And.intro (RedStar.refl P) ?_)
                  rw [store3_set_0_t]
                  have hPperm : List.Perm P (.send u1 :: (Rpre ++ Rpost)) := by
                    rw [hR, List.append_assoc]
                    exact @List.perm_middle SyncSubproc (.send u1) Rpre Rpost
                  have hLperm : List.Perm M' (subWith3 [.take 2, .put 1, .take 0] u1 ::
                      tau3.transProc (Rpre ++ Rpost)) := by
                    rw [hR', hpre, hpost, List.append_assoc]
                    have hproc_eq : tau3.transProc Rpre ++ tau3.transProc Rpost =
                        tau3.transProc (Rpre ++ Rpost) := by
                      simp [LockTranslation.transProc, List.map_append]
                    rw [<- hproc_eq]
                    change List.Perm
                      (tau3.transProc Rpre ++ subWith3 [.take 2, .put 1, .take 0] u1 ::
                        tau3.transProc Rpost)
                      (subWith3 [.take 2, .put 1, .take 0] u1 ::
                        (tau3.transProc Rpre ++ tau3.transProc Rpost))
                    exact @List.perm_middle (LockSubproc 3)
                      (subWith3 [.take 2, .put 1, .take 0] u1)
                      (tau3.transProc Rpre) (tau3.transProc Rpost)
                  exact Tau3State.s1 (Rpre ++ Rpost) u1 L' hPperm (hLM'.trans hLperm)
            | recv u2 =>
              simp only [LockTranslation.transSub, tau3, tau3Ques, List.cons_append,
                LockSubproc.mk.injEq] at hsub
              have hi2 : i = 2 := by cases (List.cons.inj hsub.1).1; rfl
              subst hi2; cases hempty
      . match htake with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL _))))) =>
          match transProc_split tau3 P pre post (LockSubproc.mk (.take i :: restOp) t) hL with
          | Exists.intro _ (Exists.intro u (Exists.intro _ (And.intro _ (And.intro _ (And.intro hsub _))))) =>
            cases u with
            | zero => simp [LockTranslation.transSub] at hsub
            | succ => simp [LockTranslation.transSub] at hsub
            | send u1 => simp [LockTranslation.transSub, tau3, tau3Bang] at hsub
            | recv u2 => simp [LockTranslation.transSub, tau3, tau3Ques] at hsub
  | s1 rest u1 L0 hp hl =>
    match lockStep_perm hl hstep with
    | Exists.intro M' (And.intro hLM' hM') =>
      rcases lockStep_cases hM' with hput | htake
      . match hput with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL (And.intro _ (And.intro hempty _))))))) =>
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, subWith3,
              LockSubproc.mk.injEq] at hL
            cases hL.1.1.1
          | cons x pre' =>
            simp only [List.cons_append, List.cons.injEq] at hL
            match tau3_transProc_blocked_at_full02 store3_s1_0 store3_s1_2 rest hL.2 with
            | Exists.intro j (And.intro hpeq hj) =>
              cases hpeq; rw [hj] at hempty; cases hempty
      . match htake with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL (And.intro hR' hC')))))) =>
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, subWith3,
              LockSubproc.mk.injEq] at hL
            match hL with
            | And.intro (And.intro hops ht) hpost =>
              match hops with
              | And.intro hti hrest =>
                have hi2 : i = 2 := by cases hti; rfl
                subst hi2; subst hrest; subst ht; subst hC'
                refine Exists.intro P (And.intro (RedStar.refl P) ?_)
                rw [store3_set_2_f]
                have hLperm : List.Perm M'
                    (subWith3 [.put 1, .take 0] u1 :: tau3.transProc rest) := by
                  rw [hR', <- hpost]; simp [subWith3]
                exact Tau3State.s2 rest u1 L' hp (hLM'.trans hLperm)
          | cons x pre' =>
            simp only [List.cons_append, List.cons.injEq] at hL
            match tau3_transProc_blocked_at_full02 store3_s1_0 store3_s1_2 rest hL.2 with
            | Exists.intro j (And.intro hj _) => cases hj
  | s2 rest u1 L0 hp hl =>
    match lockStep_perm hl hstep with
    | Exists.intro M' (And.intro hLM' hM') =>
      rcases lockStep_cases hM' with hput | htake
      . match hput with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL (And.intro hR' (And.intro hempty hC'))))))) =>
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, subWith3,
              LockSubproc.mk.injEq] at hL
            have hi1 : i = 1 := by cases hL.1.1.1; rfl
            subst hi1; cases hempty
          | cons x pre' =>
            simp only [List.cons_append, List.cons.injEq] at hL
            match transProc_split tau3 rest pre' post (LockSubproc.mk (.put i :: restOp) t) hL.2 with
            | Exists.intro Rpre (Exists.intro u (Exists.intro Rpost
                (And.intro hR (And.intro hpre (And.intro hsubu hpost))))) =>
              cases u with
              | zero => simp [LockTranslation.transSub] at hsubu
              | succ => simp [LockTranslation.transSub] at hsubu
              | send v =>
                simp only [LockTranslation.transSub, tau3, tau3Bang, List.cons_append,
                  LockSubproc.mk.injEq] at hsubu
                have hi0 : i = 0 := by cases (List.cons.inj hsubu.1).1; rfl
                subst hi0; cases hempty
              | recv u2 =>
                simp only [LockTranslation.transSub, tau3, tau3Ques, List.cons_append,
                  LockSubproc.mk.injEq] at hsubu
                match hsubu with
                | And.intro hops ht =>
                  simp only [List.cons.injEq] at hops
                  match hops with
                  | And.intro hpi hrest =>
                    have hi2 : i = 2 := by cases hpi; rfl
                    subst hi2; subst hrest; subst ht; subst hC'
                    refine Exists.intro P (And.intro (RedStar.refl P) ?_)
                    rw [store3_set_2_t]
                    have hPperm : List.Perm P (.send u1 :: .recv u2 :: (Rpre ++ Rpost)) := by
                      have hrp : List.Perm rest (.recv u2 :: (Rpre ++ Rpost)) := by
                        rw [hR, List.append_assoc]
                        exact @List.perm_middle SyncSubproc (.recv u2) Rpre Rpost
                      exact hp.trans (List.Perm.cons (.send u1) hrp)
                    have hLperm : List.Perm M' (subWith3 [.put 1, .take 0] u1 ::
                        subWith3 [.take 1] u2 :: tau3.transProc (Rpre ++ Rpost)) := by
                      rw [hR', <- hL.1, hpre, hpost, List.append_assoc]
                      apply List.Perm.cons
                      have hproc_eq : tau3.transProc Rpre ++ tau3.transProc Rpost =
                          tau3.transProc (Rpre ++ Rpost) := by
                        simp [LockTranslation.transProc, List.map_append]
                      rw [<- hproc_eq]
                      change List.Perm
                        (tau3.transProc Rpre ++ subWith3 [.take 1] u2 :: tau3.transProc Rpost)
                        (subWith3 [.take 1] u2 :: (tau3.transProc Rpre ++ tau3.transProc Rpost))
                      exact @List.perm_middle (LockSubproc 3)
                        (subWith3 [.take 1] u2)
                        (tau3.transProc Rpre) (tau3.transProc Rpost)
                    exact Tau3State.s3 (Rpre ++ Rpost) u1 u2 L' hPperm (hLM'.trans hLperm)
      . match htake with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL _))))) =>
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, subWith3,
              LockSubproc.mk.injEq] at hL
            cases hL.1.1.1
          | cons x pre' =>
            simp only [List.cons_append, List.cons.injEq] at hL
            match transProc_split tau3 rest pre' post (LockSubproc.mk (.take i :: restOp) t) hL.2 with
            | Exists.intro _ (Exists.intro u (Exists.intro _ (And.intro _ (And.intro _ (And.intro hsubu _))))) =>
              cases u with
              | zero => simp [LockTranslation.transSub] at hsubu
              | succ => simp [LockTranslation.transSub] at hsubu
              | send v => simp [LockTranslation.transSub, tau3, tau3Bang] at hsubu
              | recv u2 => simp [LockTranslation.transSub, tau3, tau3Ques] at hsubu
  | s3 rest u1 u2 L0 hp hl =>
    match lockStep_perm hl hstep with
    | Exists.intro M' (And.intro hLM' hM') =>
      rcases lockStep_cases hM' with hput | htake
      . match hput with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL (And.intro _ (And.intro hempty _))))))) =>
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, subWith3,
              LockSubproc.mk.injEq] at hL
            have hi1 : i = 1 := by cases hL.1.1.1; rfl
            subst hi1; cases hempty
          | cons x pre' =>
            cases pre' with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq, subWith3,
                LockSubproc.mk.injEq] at hL
              cases hL.2.1.1.1
            | cons y pre'' =>
              simp only [List.cons_append, List.cons.injEq] at hL
              match tau3_transProc_blocked_at_full02 store3_s1_0 store3_s1_2 rest hL.2.2 with
              | Exists.intro j (And.intro hpeq hj) =>
                cases hpeq; rw [hj] at hempty; cases hempty
      . match htake with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL (And.intro hR' hC')))))) =>
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, subWith3,
              LockSubproc.mk.injEq] at hL
            cases hL.1.1.1
          | cons x pre' =>
            cases pre' with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq, subWith3,
                LockSubproc.mk.injEq] at hL
              match hL with
              | And.intro hx (And.intro (And.intro hops ht) hpost) =>
                match hops with
                | And.intro hti hrest =>
                  have hi1 : i = 1 := by cases hti; rfl
                  subst hi1; subst hrest; subst ht; subst hC'
                  refine Exists.intro P (And.intro (RedStar.refl P) ?_)
                  rw [store3_set_1_f]
                  have hLperm : List.Perm M' (subWith3 [.put 1, .take 0] u1 ::
                      tau3.transProc (u2 :: rest)) := by
                    rw [hR', <- hx, <- hpost]
                    simp [LockTranslation.transProc, subWith3]
                  exact Tau3State.s4 rest u1 u2 L' hp (hLM'.trans hLperm)
            | cons y pre'' =>
              simp only [List.cons_append, List.cons.injEq] at hL
              match tau3_transProc_blocked_at_full02 store3_s1_0 store3_s1_2 rest hL.2.2 with
              | Exists.intro j (And.intro hj _) => cases hj
  | s4 rest u1 u2 L0 hp hl =>
    match lockStep_perm hl hstep with
    | Exists.intro M' (And.intro hLM' hM') =>
      rcases lockStep_cases hM' with hput | htake
      . match hput with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL (And.intro hR' (And.intro hempty hC'))))))) =>
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, subWith3,
              LockSubproc.mk.injEq] at hL
            match hL with
            | And.intro (And.intro hops ht) hpost =>
              match hops with
              | And.intro hpi hrest =>
                have hi1 : i = 1 := by cases hpi; rfl
                subst hi1; subst hrest; subst ht; subst hC'
                refine Exists.intro P (And.intro (RedStar.refl P) ?_)
                rw [store3_set_1_t]
                have hLperm : List.Perm M'
                    (subWith3 [.take 0] u1 :: tau3.transProc (u2 :: rest)) := by
                  rw [hR', <- hpost]; simp [subWith3]
                exact Tau3State.s5 rest u1 u2 L' hp (hLM'.trans hLperm)
          | cons x pre' =>
            simp only [List.cons_append, List.cons.injEq] at hL
            match tau3_transProc_blocked_at_full02 store3_s4_0 store3_s4_2 (u2 :: rest) hL.2 with
            | Exists.intro j (And.intro hpeq hj) =>
              cases hpeq; rw [hj] at hempty; cases hempty
      . match htake with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL _))))) =>
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, subWith3,
              LockSubproc.mk.injEq] at hL
            cases hL.1.1.1
          | cons x pre' =>
            simp only [List.cons_append, List.cons.injEq] at hL
            match tau3_transProc_blocked_at_full02 store3_s4_0 store3_s4_2 (u2 :: rest) hL.2 with
            | Exists.intro j (And.intro hj _) => cases hj
  | s5 rest u1 u2 L0 hp hl =>
    match lockStep_perm hl hstep with
    | Exists.intro M' (And.intro hLM' hM') =>
      rcases lockStep_cases hM' with hput | htake
      . match hput with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL (And.intro _ (And.intro hempty _))))))) =>
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, subWith3,
              LockSubproc.mk.injEq] at hL
            cases hL.1.1.1
          | cons x pre' =>
            simp only [List.cons_append, List.cons.injEq] at hL
            match tau3_transProc_blocked_at_full02 store3_s1_0 store3_s1_2 (u2 :: rest) hL.2 with
            | Exists.intro j (And.intro hpeq hj) =>
              cases hpeq; rw [hj] at hempty; cases hempty
      . match htake with
        | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
            (And.intro hL (And.intro hR' hC')))))) =>
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, subWith3,
              LockSubproc.mk.injEq] at hL
            match hL with
            | And.intro (And.intro hops ht) hpost =>
              match hops with
              | And.intro hti hrest =>
                have hi0 : i = 0 := by cases hti; rfl
                subst hi0; subst hrest; subst ht; subst hC'
                match perm_comm_step hp with
                | Exists.intro P1 (And.intro hP1 hsync) =>
                  refine Exists.intro P1 (And.intro (RedStar.single hsync) ?_)
                  rw [store3_set_0_f]
                  have hLperm : List.Perm M' (tau3.transProc P1) := by
                    rw [hR', <- hpost]
                    have heq_sub : LockSubproc.mk (tau3.transSub u1).ops (tau3.transSub u1).term =
                        tau3.transSub u1 := rfl
                    rw [heq_sub]
                    have hm := List.Perm.map tau3.transSub hP1.symm
                    simpa [LockTranslation.transProc] using hm
                  exact Tau3State.s0 L' (hLM'.trans hLperm)
          | cons x pre' =>
            simp only [List.cons_append, List.cons.injEq] at hL
            match tau3_transProc_blocked_at_full02 store3_s1_0 store3_s1_2 (u2 :: rest) hL.2 with
            | Exists.intro j (And.intro hj _) => cases hj


private theorem tau3State_redStar {P0 : SyncProc} {cfg0 cfg1 : LockConfig 3}
    (hred : RedStar (LockStep 3) cfg0 cfg1) (hst : Tau3State P0 cfg0.1 cfg0.2) :
    Exists fun P1 : SyncProc => RedStar SyncStep P0 P1 /\ Tau3State P1 cfg1.1 cfg1.2 := by
  induction hred with
  | refl => exact Exists.intro P0 (And.intro (RedStar.refl P0) hst)
  | tail _ hstep ih =>
    match ih with
    | Exists.intro Py (And.intro hPy hsty) =>
      match tau3State_step hsty hstep with
      | Exists.intro Pz (And.intro hPyz hstz) =>
        exact Exists.intro Pz (And.intro (RedStar.trans hPy hPyz) hstz)

private theorem tau3_putStep0 (Lpre Lpost : LockProc 3) (u1 : SyncSubproc) :
    LockStep 3 (Lpre ++ [tau3.transSub (.send u1)] ++ Lpost, initStore3)
      (Lpre ++ [subWith3 [.take 2, .put 1, .take 0] u1] ++ Lpost, store3 true true true) := by
  have hs := LockStep.putStep Lpre Lpost 0
    (.take 2 :: .put 1 :: .take 0 :: (tau3.transSub u1).ops) (tau3.transSub u1).term
    initStore3 rfl
  rw [show Store.set initStore3 0 true = store3 true true true from store3_set_0_t] at hs
  exact hs

private theorem tau3_comm_in_place (u1 u2 : SyncSubproc) (Lpre Lmid Lpost : LockProc 3) :
    RedStar (LockStep 3)
      (Lpre ++ [tau3.transSub (.send u1)] ++ Lmid ++ [tau3.transSub (.recv u2)] ++ Lpost, initStore3)
      (Lpre ++ [tau3.transSub u1] ++ Lmid ++ [tau3.transSub u2] ++ Lpost, initStore3) := by
  have h1 : LockStep 3
      (Lpre ++ [tau3.transSub (.send u1)] ++ Lmid ++ [tau3.transSub (.recv u2)] ++ Lpost,
        initStore3)
      (Lpre ++ [subWith3 [.take 2, .put 1, .take 0] u1] ++ Lmid ++
        [tau3.transSub (.recv u2)] ++ Lpost, store3 true true true) := by
    simpa [List.append_assoc] using
      tau3_putStep0 Lpre (Lmid ++ [tau3.transSub (.recv u2)] ++ Lpost) u1
  have h2 : LockStep 3
      (Lpre ++ [subWith3 [.take 2, .put 1, .take 0] u1] ++ Lmid ++
        [tau3.transSub (.recv u2)] ++ Lpost, store3 true true true)
      (Lpre ++ [subWith3 [.put 1, .take 0] u1] ++ Lmid ++
        [tau3.transSub (.recv u2)] ++ Lpost, store3 true true false) := by
    have hs := LockStep.takeStep Lpre (Lmid ++ [tau3.transSub (.recv u2)] ++ Lpost) 2
      (.put 1 :: .take 0 :: (tau3.transSub u1).ops) (tau3.transSub u1).term
      (store3 true true true)
    rw [store3_set_2_f] at hs
    simpa [subWith3, List.append_assoc] using hs
  have h3 : LockStep 3
      (Lpre ++ [subWith3 [.put 1, .take 0] u1] ++ Lmid ++
        [tau3.transSub (.recv u2)] ++ Lpost, store3 true true false)
      (Lpre ++ [subWith3 [.put 1, .take 0] u1] ++ Lmid ++
        [subWith3 [.take 1] u2] ++ Lpost, store3 true true true) := by
    have hs := LockStep.putStep (Lpre ++ [subWith3 [.put 1, .take 0] u1] ++ Lmid) Lpost 2
      (.take 1 :: (tau3.transSub u2).ops) (tau3.transSub u2).term (store3 true true false) rfl
    rw [store3_set_2_t] at hs
    simpa [LockTranslation.transSub, tau3, tau3Ques, subWith3, List.append_assoc] using hs
  have h4 : LockStep 3
      (Lpre ++ [subWith3 [.put 1, .take 0] u1] ++ Lmid ++
        [subWith3 [.take 1] u2] ++ Lpost, store3 true true true)
      (Lpre ++ [subWith3 [.put 1, .take 0] u1] ++ Lmid ++
        [tau3.transSub u2] ++ Lpost, store3 true false true) := by
    have hs := LockStep.takeStep (Lpre ++ [subWith3 [.put 1, .take 0] u1] ++ Lmid) Lpost 1
      (tau3.transSub u2).ops (tau3.transSub u2).term (store3 true true true)
    rw [store3_set_1_f] at hs
    simpa [subWith3, List.append_assoc] using hs
  have h5 : LockStep 3
      (Lpre ++ [subWith3 [.put 1, .take 0] u1] ++ Lmid ++
        [tau3.transSub u2] ++ Lpost, store3 true false true)
      (Lpre ++ [subWith3 [.take 0] u1] ++ Lmid ++
        [tau3.transSub u2] ++ Lpost, store3 true true true) := by
    have hs := LockStep.putStep Lpre (Lmid ++ [tau3.transSub u2] ++ Lpost) 1
      (.take 0 :: (tau3.transSub u1).ops) (tau3.transSub u1).term (store3 true false true) rfl
    rw [store3_set_1_t] at hs
    simpa [subWith3, List.append_assoc] using hs
  have h6 : LockStep 3
      (Lpre ++ [subWith3 [.take 0] u1] ++ Lmid ++
        [tau3.transSub u2] ++ Lpost, store3 true true true)
      (Lpre ++ [tau3.transSub u1] ++ Lmid ++ [tau3.transSub u2] ++ Lpost, initStore3) := by
    have hs := LockStep.takeStep Lpre (Lmid ++ [tau3.transSub u2] ++ Lpost) 0
      (tau3.transSub u1).ops (tau3.transSub u1).term (store3 true true true)
    rw [store3_set_0_f] at hs
    simpa [subWith3, initStore3, List.append_assoc] using hs
  exact RedStar.tail (RedStar.tail (RedStar.tail (RedStar.tail (RedStar.tail
    (RedStar.single h1) h2) h3) h4) h5) h6

private theorem tau3_commSym_in_place (u1 u2 : SyncSubproc) (Lpre Lmid Lpost : LockProc 3) :
    RedStar (LockStep 3)
      (Lpre ++ [tau3.transSub (.recv u2)] ++ Lmid ++ [tau3.transSub (.send u1)] ++ Lpost, initStore3)
      (Lpre ++ [tau3.transSub u2] ++ Lmid ++ [tau3.transSub u1] ++ Lpost, initStore3) := by
  have h1 : LockStep 3
      (Lpre ++ [tau3.transSub (.recv u2)] ++ Lmid ++ [tau3.transSub (.send u1)] ++ Lpost,
        initStore3)
      (Lpre ++ [tau3.transSub (.recv u2)] ++ Lmid ++
        [subWith3 [.take 2, .put 1, .take 0] u1] ++ Lpost, store3 true true true) := by
    simpa [List.append_assoc] using
      tau3_putStep0 (Lpre ++ [tau3.transSub (.recv u2)] ++ Lmid) Lpost u1
  have h2 : LockStep 3
      (Lpre ++ [tau3.transSub (.recv u2)] ++ Lmid ++
        [subWith3 [.take 2, .put 1, .take 0] u1] ++ Lpost, store3 true true true)
      (Lpre ++ [tau3.transSub (.recv u2)] ++ Lmid ++
        [subWith3 [.put 1, .take 0] u1] ++ Lpost, store3 true true false) := by
    have hs := LockStep.takeStep (Lpre ++ [tau3.transSub (.recv u2)] ++ Lmid) Lpost 2
      (.put 1 :: .take 0 :: (tau3.transSub u1).ops) (tau3.transSub u1).term
      (store3 true true true)
    rw [store3_set_2_f] at hs
    simpa [subWith3, List.append_assoc] using hs
  have h3 : LockStep 3
      (Lpre ++ [tau3.transSub (.recv u2)] ++ Lmid ++
        [subWith3 [.put 1, .take 0] u1] ++ Lpost, store3 true true false)
      (Lpre ++ [subWith3 [.take 1] u2] ++ Lmid ++
        [subWith3 [.put 1, .take 0] u1] ++ Lpost, store3 true true true) := by
    have hs := LockStep.putStep Lpre (Lmid ++ [subWith3 [.put 1, .take 0] u1] ++ Lpost) 2
      (.take 1 :: (tau3.transSub u2).ops) (tau3.transSub u2).term (store3 true true false) rfl
    rw [store3_set_2_t] at hs
    simpa [LockTranslation.transSub, tau3, tau3Ques, subWith3, List.append_assoc] using hs
  have h4 : LockStep 3
      (Lpre ++ [subWith3 [.take 1] u2] ++ Lmid ++
        [subWith3 [.put 1, .take 0] u1] ++ Lpost, store3 true true true)
      (Lpre ++ [tau3.transSub u2] ++ Lmid ++
        [subWith3 [.put 1, .take 0] u1] ++ Lpost, store3 true false true) := by
    have hs := LockStep.takeStep Lpre (Lmid ++ [subWith3 [.put 1, .take 0] u1] ++ Lpost) 1
      (tau3.transSub u2).ops (tau3.transSub u2).term (store3 true true true)
    rw [store3_set_1_f] at hs
    simpa [subWith3, List.append_assoc] using hs
  have h5 : LockStep 3
      (Lpre ++ [tau3.transSub u2] ++ Lmid ++
        [subWith3 [.put 1, .take 0] u1] ++ Lpost, store3 true false true)
      (Lpre ++ [tau3.transSub u2] ++ Lmid ++
        [subWith3 [.take 0] u1] ++ Lpost, store3 true true true) := by
    have hs := LockStep.putStep (Lpre ++ [tau3.transSub u2] ++ Lmid) Lpost 1
      (.take 0 :: (tau3.transSub u1).ops) (tau3.transSub u1).term (store3 true false true) rfl
    rw [store3_set_1_t] at hs
    simpa [subWith3, List.append_assoc] using hs
  have h6 : LockStep 3
      (Lpre ++ [tau3.transSub u2] ++ Lmid ++ [subWith3 [.take 0] u1] ++ Lpost, store3 true true true)
      (Lpre ++ [tau3.transSub u2] ++ Lmid ++ [tau3.transSub u1] ++ Lpost, initStore3) := by
    have hs := LockStep.takeStep (Lpre ++ [tau3.transSub u2] ++ Lmid) Lpost 0
      (tau3.transSub u1).ops (tau3.transSub u1).term (store3 true true true)
    rw [store3_set_0_f] at hs
    simpa [subWith3, initStore3, List.append_assoc] using hs
  exact RedStar.tail (RedStar.tail (RedStar.tail (RedStar.tail (RedStar.tail
    (RedStar.single h1) h2) h3) h4) h5) h6

/-- Forward 1-step simulation: every `SYNCSIMPLE` step is simulated in 6 `tau3` lock steps. -/
theorem tau3_syncStep_sim {P P' : SyncProc} (hstep : SyncStep P P') :
    RedStar (LockStep 3) (tau3.transProc P, initStore3) (tau3.transProc P', initStore3) := by
  cases hstep with
  | comm pre mid post u1 u2 =>
    simpa [LockTranslation.transProc, List.map_append] using
      tau3_comm_in_place u1 u2 (tau3.transProc pre) (tau3.transProc mid) (tau3.transProc post)
  | commSym pre mid post u1 u2 =>
    simpa [LockTranslation.transProc, List.map_append] using
      tau3_commSym_in_place u1 u2 (tau3.transProc pre) (tau3.transProc mid) (tau3.transProc post)

/-- Multi-step forward simulation for `tau3`. -/
theorem tau3_redStar_sim {P P' : SyncProc} (hred : RedStar SyncStep P P') :
    RedStar (LockStep 3) (tau3.transProc P, initStore3) (tau3.transProc P', initStore3) := by
  induction hred with
  | refl => exact RedStar.refl (tau3.transProc P, initStore3)
  | tail _ hstep ih => exact RedStar.trans ih (tau3_syncStep_sim hstep)

private theorem syncStep_has_send {P P1 : SyncProc} (h : SyncStep P P1) :
    Exists fun u1 : SyncSubproc => Membership.mem P (.send u1) := by
  cases h with
  | comm pre mid post u1 u2 => exact Exists.intro u1 (by simp)
  | commSym pre mid post u1 u2 => exact Exists.intro u1 (by simp)

private theorem syncStep_has_recv {P P1 : SyncProc} (h : SyncStep P P1) :
    Exists fun u2 : SyncSubproc => Membership.mem P (.recv u2) := by
  cases h with
  | comm pre mid post u1 u2 => exact Exists.intro u2 (by simp)
  | commSym pre mid post u1 u2 => exact Exists.intro u2 (by simp)

private theorem tau3_nf_s2_of_no_recv {Rpre Rpost : SyncProc} (u1 : SyncSubproc)
    (hnpre : forall w, Membership.mem Rpre (.recv w) -> False)
    (hnpost : forall w, Membership.mem Rpost (.recv w) -> False) :
    IsNormalForm (LockStep 3)
      (tau3.transProc Rpre ++ [subWith3 [.put 1, .take 0] u1] ++ tau3.transProc Rpost,
        store3 true true false) := by
  intro cfg' hstep
  match cfg' with
  | (L', C') =>
    rcases lockStep_cases hstep with hput | htake
    . match hput with
      | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
          (And.intro hL (And.intro _ (And.intro hempty _))))))) =>
        have hmem : Membership.mem
            (tau3.transProc Rpre ++ [subWith3 [.put 1, .take 0] u1] ++ tau3.transProc Rpost)
            (LockSubproc.mk (.put i :: restOp) t) := by
          rw [hL]; simp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (hpre | hmid) | hpost
        . simp only [LockTranslation.transProc, List.mem_map] at hpre
          match hpre with
          | Exists.intro w (And.intro hw hsub) =>
            cases w with
            | zero => simp [LockTranslation.transSub] at hsub
            | succ => simp [LockTranslation.transSub] at hsub
            | send _ =>
              simp only [LockTranslation.transSub, tau3, tau3Bang, List.cons_append,
                LockSubproc.mk.injEq, List.cons.injEq] at hsub
              cases hsub.1.1; cases hempty
            | recv v => exact hnpre v hw
        . simp only [subWith3, LockSubproc.mk.injEq, List.cons_append, List.cons.injEq] at hmid
          cases hmid.1.1; cases hempty
        . simp only [LockTranslation.transProc, List.mem_map] at hpost
          match hpost with
          | Exists.intro w (And.intro hw hsub) =>
            cases w with
            | zero => simp [LockTranslation.transSub] at hsub
            | succ => simp [LockTranslation.transSub] at hsub
            | send _ =>
              simp only [LockTranslation.transSub, tau3, tau3Bang, List.cons_append,
                LockSubproc.mk.injEq, List.cons.injEq] at hsub
              cases hsub.1.1; cases hempty
            | recv v => exact hnpost v hw
    . match htake with
      | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp (Exists.intro t
          (And.intro hL _))))) =>
        have hmem : Membership.mem
            (tau3.transProc Rpre ++ [subWith3 [.put 1, .take 0] u1] ++ tau3.transProc Rpost)
            (LockSubproc.mk (.take i :: restOp) t) := by
          rw [hL]; simp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (hpre | hmid) | hpost
        . simp only [LockTranslation.transProc, List.mem_map] at hpre
          match hpre with
          | Exists.intro w (And.intro _ hsub) =>
            cases w <;> simp [LockTranslation.transSub, tau3, tau3Bang, tau3Ques] at hsub
        . simp [subWith3] at hmid
        . simp only [LockTranslation.transProc, List.mem_map] at hpost
          match hpost with
          | Exists.intro w (And.intro _ hsub) =>
            cases w <;> simp [LockTranslation.transSub, tau3, tau3Bang, tau3Ques] at hsub

private theorem tau3State_nf_implies_sync_nf {P : SyncProc} {L : LockProc 3} {C : Store 3}
    (hst : Tau3State P L C) (hnf : IsNormalForm (LockStep 3) (L, C)) :
    IsNormalForm SyncStep P /\ (IsNormalForm SyncStep P -> SyncMustConv P -> IsSuccLock L) := by
  cases hst with
  | s0 L0 hl =>
    have hs0 : IsNormalForm SyncStep P := by
      intro P1 hsync
      match syncStep_has_send hsync with
      | Exists.intro u1 hu1 =>
        match List.mem_iff_append.mp hu1 with
        | Exists.intro rpre (Exists.intro rpost hp_eq) =>
          have hst_tau : LockStep 3 (tau3.transProc P, initStore3)
              (tau3.transProc rpre ++ [subWith3 [.take 2, .put 1, .take 0] u1] ++
                tau3.transProc rpost, store3 true true true) := by
            rw [hp_eq]
            simpa [LockTranslation.transProc, List.map_append, List.append_assoc] using
              tau3_putStep0 (tau3.transProc rpre) (tau3.transProc rpost) u1
          match lockStep_perm hl.symm hst_tau with
          | Exists.intro M' (And.intro _ hLstep) => exact hnf (M', store3 true true true) hLstep
    refine And.intro hs0 ?_
    intro _ hmust
    have hsuccP : IsSuccSync P :=
      (syncMustConv_iff_all_nf_succ P).mp hmust P (And.intro (RedStar.refl P) hs0)
    have hsuccT : IsSuccLock (tau3.transProc P) := (isSuccLock_tau3_transProc_iff P).mpr hsuccP
    exact hl.symm.subset hsuccT
  | s1 rest u1 L0 hp hl =>
    have hs := LockStep.takeStep [] (tau3.transProc rest) 2
      (.put 1 :: .take 0 :: (tau3.transSub u1).ops) (tau3.transSub u1).term (store3 true true true)
    match lockStep_perm hl.symm hs with
    | Exists.intro M' (And.intro _ hLstep) =>
      exact False.elim (hnf (M', Store.set (store3 true true true) 2 false) hLstep)
  | s2 rest u1 L0 hp hl =>
    have hnorecv : forall w, Membership.mem rest (.recv w) -> False := by
      intro w hw
      match List.mem_iff_append.mp hw with
      | Exists.intro rpre (Exists.intro rpost hr_eq) =>
        have hs := LockStep.putStep (subWith3 [.put 1, .take 0] u1 :: tau3.transProc rpre)
          (tau3.transProc rpost) 2 (.take 1 :: (tau3.transSub w).ops) (tau3.transSub w).term
          (store3 true true false) rfl
        have hs' : LockStep 3
            (subWith3 [.put 1, .take 0] u1 :: tau3.transProc rest, store3 true true false)
            (subWith3 [.put 1, .take 0] u1 :: tau3.transProc rpre ++
              [LockSubproc.mk (.take 1 :: (tau3.transSub w).ops) (tau3.transSub w).term] ++
              tau3.transProc rpost, Store.set (store3 true true false) 2 true) := by
          rw [hr_eq]
          simpa [LockTranslation.transProc, List.map_append, LockTranslation.transSub,
            tau3, tau3Ques, List.append_assoc] using hs
        match lockStep_perm hl.symm hs' with
        | Exists.intro M' (And.intro _ hLstep) =>
          exact hnf (M', Store.set (store3 true true false) 2 true) hLstep
    have hnfP : IsNormalForm SyncStep P := by
      intro P1 hsync
      match syncStep_has_recv hsync with
      | Exists.intro b hb =>
        have hb' : Membership.mem (.send u1 :: rest) (.recv b) := hp.subset hb
        cases List.mem_cons.mp hb' with
        | inl heq => cases heq
        | inr hrest => exact hnorecv b hrest
    refine And.intro hnfP ?_
    intro _ hmust
    have hsuccP : IsSuccSync P :=
      (syncMustConv_iff_all_nf_succ P).mp hmust P (And.intro (RedStar.refl P) hnfP)
    have hsucc1 : Membership.mem (.send u1 :: rest) .succ := hp.subset hsuccP
    cases List.mem_cons.mp hsucc1 with
    | inl heq => cases heq
    | inr hrest =>
      have hsuccT : IsSuccLock (tau3.transProc rest) :=
        (isSuccLock_tau3_transProc_iff rest).mpr hrest
      exact hl.symm.subset (List.mem_cons.mpr (Or.inr hsuccT))
  | s3 rest u1 u2 L0 hp hl =>
    have hs := LockStep.takeStep [subWith3 [.put 1, .take 0] u1] (tau3.transProc rest) 1
      (tau3.transSub u2).ops (tau3.transSub u2).term (store3 true true true)
    match lockStep_perm hl.symm hs with
    | Exists.intro M' (And.intro _ hLstep) =>
      exact False.elim (hnf (M', Store.set (store3 true true true) 1 false) hLstep)
  | s4 rest u1 u2 L0 hp hl =>
    have hs := LockStep.putStep [] (tau3.transProc (u2 :: rest)) 1
      (.take 0 :: (tau3.transSub u1).ops) (tau3.transSub u1).term (store3 true false true) rfl
    match lockStep_perm hl.symm hs with
    | Exists.intro M' (And.intro _ hLstep) =>
      exact False.elim (hnf (M', Store.set (store3 true false true) 1 true) hLstep)
  | s5 rest u1 u2 L0 hp hl =>
    have hs := LockStep.takeStep [] (tau3.transProc (u2 :: rest)) 0
      (tau3.transSub u1).ops (tau3.transSub u1).term (store3 true true true)
    match lockStep_perm hl.symm hs with
    | Exists.intro M' (And.intro _ hLstep) =>
      exact False.elim (hnf (M', Store.set (store3 true true true) 0 false) hLstep)

/-- Theorem 2.9 (Appendix A): `tau3` at `initStore3 = (false, true, true)` is a correct
    compositional translation from `SYNCSIMPLE` to `LOCKSIMPLE` with `k = 3` locks. -/
theorem theorem_2_9_tau3_correct : CorrectTranslation 3 initStore3 tau3 := by
  intro P
  refine And.intro ?_ ?_
  . constructor
    . intro hmay
      match hmay with
      | Exists.intro P' (And.intro hred hsucc) =>
        exact Exists.intro (tau3.transProc P', initStore3)
          (And.intro (tau3_redStar_sim hred) ((isSuccLock_tau3_transProc_iff P').mpr hsucc))
    . intro hmay
      match hmay with
      | Exists.intro (L', C') (And.intro hred hsucc) =>
        match tau3State_redStar hred (Tau3State.s0 (tau3.transProc P) (List.Perm.refl _)) with
        | Exists.intro P' (And.intro hPred hst') =>
          match tau3State_succ_implies_mayConv hst' hsucc with
          | Exists.intro P'' (And.intro hP'red hsucc'') =>
            exact Exists.intro P'' (And.intro (RedStar.trans hPred hP'red) hsucc'')
  . constructor
    . intro hmust
      apply (lockMustConv_iff_all_nf_succ (tau3.transProc P, initStore3)).mpr
      intro cfg' hnf_pair
      match cfg', hnf_pair with
      | (L', C'), And.intro hred hnf =>
        match tau3State_redStar hred (Tau3State.s0 (tau3.transProc P) (List.Perm.refl _)) with
        | Exists.intro P' (And.intro hPred hst') =>
          have hmustP' : SyncMustConv P' := mustConv_of_redStar hmust hPred
          have hinfo := tau3State_nf_implies_sync_nf hst' hnf
          exact hinfo.2 hinfo.1 hmustP'
    . intro hmust
      apply (syncMustConv_iff_all_nf_succ P).mpr
      intro P' hnf_pair
      match hnf_pair with
      | And.intro hred hnfP' =>
        have hmustT : LockMustConv 3 (tau3.transProc P', initStore3) :=
          mustConv_of_redStar hmust (tau3_redStar_sim hred)
        by_cases hsend : Exists fun u1 : SyncSubproc => Membership.mem P' (.send u1)
        . match hsend with
          | Exists.intro u1 hu1 =>
            match List.mem_iff_append.mp hu1 with
            | Exists.intro Rpre (Exists.intro Rpost hPeq) =>
              have hnpre : forall w, Membership.mem Rpre (.recv w) -> False := by
                intro w hw
                match List.mem_iff_append.mp hw with
                | Exists.intro a (Exists.intro b hab) =>
                  have hst : SyncStep P' (a ++ [w] ++ b ++ [u1] ++ Rpost) := by
                    rw [hPeq, hab]
                    simpa [List.append_assoc] using SyncStep.commSym a b Rpost u1 w
                  exact hnfP' _ hst
              have hnpost : forall w, Membership.mem Rpost (.recv w) -> False := by
                intro w hw
                match List.mem_iff_append.mp hw with
                | Exists.intro a (Exists.intro b hab) =>
                  have hst : SyncStep P' (Rpre ++ [u1] ++ a ++ [w] ++ b) := by
                    rw [hPeq, hab]
                    simpa [List.append_assoc] using SyncStep.comm Rpre a b u1 w
                  exact hnfP' _ hst
              have hs1 : LockStep 3 (tau3.transProc P', initStore3)
                  (tau3.transProc Rpre ++ [subWith3 [.take 2, .put 1, .take 0] u1] ++
                    tau3.transProc Rpost, store3 true true true) := by
                rw [hPeq]
                simpa [LockTranslation.transProc, List.map_append, List.append_assoc] using
                  tau3_putStep0 (tau3.transProc Rpre) (tau3.transProc Rpost) u1
              have hs2 : LockStep 3
                  (tau3.transProc Rpre ++ [subWith3 [.take 2, .put 1, .take 0] u1] ++
                    tau3.transProc Rpost, store3 true true true)
                  (tau3.transProc Rpre ++ [subWith3 [.put 1, .take 0] u1] ++
                    tau3.transProc Rpost, store3 true true false) := by
                have h0 := LockStep.takeStep (tau3.transProc Rpre) (tau3.transProc Rpost) 2
                  (.put 1 :: .take 0 :: (tau3.transSub u1).ops) (tau3.transSub u1).term
                  (store3 true true true)
                rw [store3_set_2_f] at h0
                simpa [subWith3, List.append_assoc] using h0
              have hred2 : RedStar (LockStep 3) (tau3.transProc P', initStore3)
                  (tau3.transProc Rpre ++ [subWith3 [.put 1, .take 0] u1] ++
                    tau3.transProc Rpost, store3 true true false) :=
                RedStar.tail (RedStar.single hs1) hs2
              have hnf2 := tau3_nf_s2_of_no_recv u1 hnpre hnpost
              have hsucc2 : IsSuccLock (tau3.transProc Rpre ++ [subWith3 [.put 1, .take 0] u1] ++
                  tau3.transProc Rpost) :=
                (lockMustConv_iff_all_nf_succ (tau3.transProc P', initStore3)).mp hmustT _
                  (And.intro hred2 hnf2)
              simp only [IsSuccLock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
                at hsucc2
              rcases hsucc2 with (hpre | hmid) | hpost
              . have h1 : IsSuccSync Rpre := (isSuccLock_tau3_transProc_iff Rpre).mp hpre
                rw [hPeq]; simp [IsSuccSync]; exact Or.inl h1
              . simp [subWith3] at hmid
              . have h1 : IsSuccSync Rpost := (isSuccLock_tau3_transProc_iff Rpost).mp hpost
                rw [hPeq]; simp [IsSuccSync]; exact Or.inr h1
        . have hnfT : IsNormalForm (LockStep 3) (tau3.transProc P', initStore3) := by
            intro cfg' hstep
            match cfg' with
            | (L', C') =>
              rcases lockStep_cases hstep with hput | htake
              . match hput with
                | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp
                    (Exists.intro t (And.intro hL (And.intro _ (And.intro hempty _))))))) =>
                  have hmem : Membership.mem (tau3.transProc P')
                      (LockSubproc.mk (.put i :: restOp) t) := by
                    rw [hL]; simp
                  simp only [LockTranslation.transProc, List.mem_map] at hmem
                  match hmem with
                  | Exists.intro w (And.intro hw hsub) =>
                    cases w with
                    | zero => simp [LockTranslation.transSub] at hsub
                    | succ => simp [LockTranslation.transSub] at hsub
                    | send u1 => exact hsend (Exists.intro u1 hw)
                    | recv v =>
                      simp only [LockTranslation.transSub, tau3, tau3Ques, List.cons_append,
                        LockSubproc.mk.injEq, List.cons.injEq] at hsub
                      cases hsub.1.1; cases hempty
              . match htake with
                | Exists.intro pre (Exists.intro post (Exists.intro i (Exists.intro restOp
                    (Exists.intro t (And.intro hL _))))) =>
                  have hmem : Membership.mem (tau3.transProc P')
                      (LockSubproc.mk (.take i :: restOp) t) := by
                    rw [hL]; simp
                  simp only [LockTranslation.transProc, List.mem_map] at hmem
                  match hmem with
                  | Exists.intro w (And.intro _ hsub) =>
                    cases w <;> simp [LockTranslation.transSub, tau3, tau3Bang, tau3Ques] at hsub
          have hsuccT : IsSuccLock (tau3.transProc P') :=
            (lockMustConv_iff_all_nf_succ (tau3.transProc P', initStore3)).mp hmustT
              (tau3.transProc P', initStore3) (And.intro (RedStar.refl _) hnfT)
          exact (isSuccLock_tau3_transProc_iff P').mp hsuccT

/-! ## Section 2: General Blocking Variants and Standardization (Appendix B) -/

/-- Blocking mode for a lock index `i`: `b` means `put i` blocks on a full lock and `take i`
    is non-blocking; `n` means `take i` blocks on an empty lock and `put i` is non-blocking. -/
inductive BlockingMode : Type where
  | b : BlockingMode
  | n : BlockingMode
  deriving DecidableEq, Repr

/-- A blocking pattern assigns a `BlockingMode` to each of the `k` locks (`Definition B.1`). -/
abbrev BlockingPattern (k : Nat) : Type := Fin k -> BlockingMode

/-- Standard blocking pattern `(b, ..., b)` where all `put` operations are blocking. -/
def allBPattern (k : Nat) : BlockingPattern k :=
  fun _ => BlockingMode.b

/-- Operational semantics for `LOCKSIMPLE_{k, BP, IS}` (`Definition B.1`):
    when `BP i = .b`, `put i` waits on `C i = true` and `take i` never blocks;
    when `BP i = .n`, `take i` waits on `C i = false` and `put i` never blocks. -/
inductive GenLockStep (k : Nat) (BP : BlockingPattern k) : ARS (LockConfig k) where
  | putStep (pre post : LockProc k) (i : Fin k) (rest : List (LockOp k)) (t : Terminal)
      (C : Store k) (hb : BP i = BlockingMode.b -> C i = false) :
      GenLockStep k BP
        (pre ++ [LockSubproc.mk (.put i :: rest) t] ++ post, C)
        (pre ++ [LockSubproc.mk rest t] ++ post, Store.set C i true)
  | takeStep (pre post : LockProc k) (i : Fin k) (rest : List (LockOp k)) (t : Terminal)
      (C : Store k) (hn : BP i = BlockingMode.n -> C i = true) :
      GenLockStep k BP
        (pre ++ [LockSubproc.mk (.take i :: rest) t] ++ post, C)
        (pre ++ [LockSubproc.mk rest t] ++ post, Store.set C i false)

/-- May-convergence in `LOCKSIMPLE_{k, BP, IS}`. -/
def GenLockMayConv (k : Nat) (BP : BlockingPattern k) (cfg : LockConfig k) : Prop :=
  MayConv (GenLockStep k BP) IsSuccLockCfg cfg

/-- Must-convergence in `LOCKSIMPLE_{k, BP, IS}`. -/
def GenLockMustConv (k : Nat) (BP : BlockingPattern k) (cfg : LockConfig k) : Prop :=
  MustConv (GenLockStep k BP) IsSuccLockCfg cfg

/-- Correctness of a translation `tau` into `LOCKSIMPLE_{k, BP, IS}` (`Definition 2.8`
    extended to general blocking pattern `BP`). -/
def CorrectGenTranslation (k : Nat) (BP : BlockingPattern k) (IS : Store k)
    (tau : LockTranslation k) : Prop :=
  forall P : SyncProc,
    (SyncMayConv P <-> GenLockMayConv k BP (tau.transProc P, IS)) /\
    (SyncMustConv P <-> GenLockMustConv k BP (tau.transProc P, IS))

/-- Under `allBPattern k`, generalized `GenLockStep` agrees identically with `LockStep k`. -/
theorem genLockStep_allB_iff_lockStep {k : Nat} (cfg cfg' : LockConfig k) :
    GenLockStep k (allBPattern k) cfg cfg' <-> LockStep k cfg cfg' := by
  constructor
  . intro h
    cases h with
    | putStep pre post i rest t C hb =>
      exact LockStep.putStep pre post i rest t C (hb rfl)
    | takeStep pre post i rest t C hn =>
      exact LockStep.takeStep pre post i rest t C
  . intro h
    cases h with
    | putStep pre post i rest t C hempty =>
      exact GenLockStep.putStep pre post i rest t C (fun _ => hempty)
    | takeStep pre post i rest t C =>
      exact GenLockStep.takeStep pre post i rest t C (fun h => by cases h)

/-- Multi-step equivalence between `GenLockStep k (allBPattern k)` and `LockStep k`. -/
theorem genRedStar_allB_iff {k : Nat} (cfg cfg' : LockConfig k) :
    RedStar (GenLockStep k (allBPattern k)) cfg cfg' <-> RedStar (LockStep k) cfg cfg' := by
  constructor
  . intro h
    exact RedStar.mono (fun _ _ hs => (genLockStep_allB_iff_lockStep _ _).mp hs) h
  . intro h
    exact RedStar.mono (fun _ _ hs => (genLockStep_allB_iff_lockStep _ _).mpr hs) h

/-- Correctness under `allBPattern k` is equivalent to standard `CorrectTranslation`. -/
theorem correctGenTranslation_allB_iff {k : Nat} (IS : Store k) (tau : LockTranslation k) :
    CorrectGenTranslation k (allBPattern k) IS tau <-> CorrectTranslation k IS tau := by
  have hmay : forall cfg, GenLockMayConv k (allBPattern k) cfg <-> LockMayConv k cfg := by
    intro cfg; constructor
    . intro h
      match h with
      | Exists.intro c' (And.intro hr hs) =>
        exact Exists.intro c' (And.intro ((genRedStar_allB_iff _ _).mp hr) hs)
    . intro h
      match h with
      | Exists.intro c' (And.intro hr hs) =>
        exact Exists.intro c' (And.intro ((genRedStar_allB_iff _ _).mpr hr) hs)
  have hmust : forall cfg, GenLockMustConv k (allBPattern k) cfg <-> LockMustConv k cfg := by
    intro cfg; constructor
    . intro h c' hr
      exact (hmay c').mp (h c' ((genRedStar_allB_iff _ _).mpr hr))
    . intro h c' hr
      exact (hmay c').mpr (h c' ((genRedStar_allB_iff _ _).mp hr))
  constructor
  . intro h P
    exact And.intro ((h P).1.trans (hmay _)) ((h P).2.trans (hmust _))
  . intro h P
    exact And.intro ((h P).1.trans (hmay _).symm) ((h P).2.trans (hmust _).symm)

/-- Standardization map `sigma` on individual lock operations (`Definition B.3` to `allB`). -/
def stdOp {k : Nat} (BP : BlockingPattern k) : LockOp k -> LockOp k
  | .put i => match BP i with | .b => .put i | .n => .take i
  | .take i => match BP i with | .b => .take i | .n => .put i

/-- Standardization map on subprocesses (`Definition B.3`). -/
def stdSub {k : Nat} (BP : BlockingPattern k) (sub : LockSubproc k) : LockSubproc k :=
  { ops := sub.ops.map (stdOp BP), term := sub.term }

/-- Standardization map on processes (`Definition B.3`). -/
def stdProc {k : Nat} (BP : BlockingPattern k) (L : LockProc k) : LockProc k :=
  L.map (stdSub BP)

/-- Standardization negation on lock stores (`Definition B.3` to `allB`). -/
def stdStore {k : Nat} (BP : BlockingPattern k) (C : Store k) : Store k :=
  fun i => match BP i with | .b => C i | .n => !(C i)

/-- Standardized translation `sigma(tau)` targeting `(allBPattern k, stdStore BP IS)`
    (`Definition B.3`). -/
def stdTrans {k : Nat} (BP : BlockingPattern k) (tau : LockTranslation k) :
    LockTranslation k :=
  LockTranslation.mk (tau.bang.map (stdOp BP)) (tau.ques.map (stdOp BP))

/-- `stdOp BP` is an involution on `LockOp k`. -/
theorem stdOp_involutive {k : Nat} (BP : BlockingPattern k) (op : LockOp k) :
    stdOp BP (stdOp BP op) = op := by
  cases op with
  | put i => cases h : BP i <;> simp [stdOp, h]
  | take i => cases h : BP i <;> simp [stdOp, h]

/-- `stdSub BP` is an involution on `LockSubproc k`. -/
theorem stdSub_involutive {k : Nat} (BP : BlockingPattern k) (sub : LockSubproc k) :
    stdSub BP (stdSub BP sub) = sub := by
  cases sub with
  | mk ops term =>
    simp only [stdSub, List.map_map, Function.comp_def, stdOp_involutive, List.map_id']

/-- `stdProc BP` is an involution on `LockProc k`. -/
theorem stdProc_involutive {k : Nat} (BP : BlockingPattern k) (L : LockProc k) :
    stdProc BP (stdProc BP L) = L := by
  simp only [stdProc, List.map_map, Function.comp_def, stdSub_involutive, List.map_id']

/-- `stdStore BP` is an involution on `Store k`. -/
theorem stdStore_involutive {k : Nat} (BP : BlockingPattern k) (C : Store k) :
    stdStore BP (stdStore BP C) = C := by
  funext i
  cases h : BP i <;> simp [stdStore, h]

private theorem stdTrans_transSub {k : Nat} (BP : BlockingPattern k)
    (tau : LockTranslation k) (u : SyncSubproc) :
    (stdTrans BP tau).transSub u = stdSub BP (tau.transSub u) := by
  induction u with
  | zero => rfl
  | succ => rfl
  | send u1 ih =>
    simp only [LockTranslation.transSub]
    rw [ih]
    simp [stdSub, stdTrans, List.map_append]
  | recv u2 ih =>
    simp only [LockTranslation.transSub]
    rw [ih]
    simp [stdSub, stdTrans, List.map_append]

/-- `stdProc BP` commutes with compositional translation `(stdTrans BP tau).transProc`. -/
theorem stdTrans_transProc {k : Nat} (BP : BlockingPattern k)
    (tau : LockTranslation k) (P : SyncProc) :
    (stdTrans BP tau).transProc P = stdProc BP (tau.transProc P) := by
  simp only [LockTranslation.transProc, stdProc, List.map_map]
  refine congrFun (congrArg List.map ?_) P
  funext u
  exact stdTrans_transSub BP tau u

/-- Standardization preserves and reflects the success marker `X`. -/
theorem isSuccLock_stdProc_iff {k : Nat} (BP : BlockingPattern k) (L : LockProc k) :
    IsSuccLock (stdProc BP L) <-> IsSuccLock L := by
  simp only [IsSuccLock, stdProc, List.mem_map]
  constructor
  . intro h
    match h with
    | Exists.intro sub (And.intro hmem hsub) =>
      cases sub with
      | mk ops term =>
        simp only [stdSub, LockSubproc.mk.injEq, List.map_eq_nil_iff] at hsub
        rw [hsub.1, hsub.2] at hmem
        exact hmem
  . intro h
    exact Exists.intro (LockSubproc.mk [] .succ) (And.intro h rfl)

private theorem stdStore_set {k : Nat} (BP : BlockingPattern k) (C : Store k)
    (i : Fin k) (b : Bool) :
    stdStore BP (Store.set C i b) =
      Store.set (stdStore BP C) i (match BP i with | .b => b | .n => !b) := by
  funext j
  by_cases hj : j = i
  . subst hj; simp [stdStore, Store.set]
  . simp [stdStore, Store.set, hj]

private theorem genLockStep_std_forward {k : Nat} {BP : BlockingPattern k}
    {cfg cfg' : LockConfig k} (h : GenLockStep k BP cfg cfg') :
    LockStep k (stdProc BP cfg.1, stdStore BP cfg.2)
      (stdProc BP cfg'.1, stdStore BP cfg'.2) := by
  cases h with
  | putStep pre post i rest t C hb =>
    cases hbi : BP i
    . have hs := LockStep.putStep (stdProc BP pre) (stdProc BP post) i
        (rest.map (stdOp BP)) t (stdStore BP C) (by simp [stdStore, hbi, hb hbi])
      simpa [stdProc, stdSub, stdOp, hbi, stdStore_set, List.map_append] using hs
    . have hs := LockStep.takeStep (stdProc BP pre) (stdProc BP post) i
        (rest.map (stdOp BP)) t (stdStore BP C)
      simpa [stdProc, stdSub, stdOp, hbi, stdStore_set, List.map_append] using hs
  | takeStep pre post i rest t C hn =>
    cases hbi : BP i
    . have hs := LockStep.takeStep (stdProc BP pre) (stdProc BP post) i
        (rest.map (stdOp BP)) t (stdStore BP C)
      simpa [stdProc, stdSub, stdOp, hbi, stdStore_set, List.map_append] using hs
    . have hs := LockStep.putStep (stdProc BP pre) (stdProc BP post) i
        (rest.map (stdOp BP)) t (stdStore BP C) (by simp [stdStore, hbi, hn hbi])
      simpa [stdProc, stdSub, stdOp, hbi, stdStore_set, List.map_append] using hs

private theorem lockStep_std_backward {k : Nat} {BP : BlockingPattern k}
    {cfg cfg' : LockConfig k} (h : LockStep k cfg cfg') :
    GenLockStep k BP (stdProc BP cfg.1, stdStore BP cfg.2)
      (stdProc BP cfg'.1, stdStore BP cfg'.2) := by
  cases h with
  | putStep pre post i rest t C hempty =>
    cases hbi : BP i
    . have hb : BP i = BlockingMode.b -> stdStore BP C i = false := by
        intro _; simp [stdStore, hbi, hempty]
      have hs := GenLockStep.putStep (stdProc BP pre) (stdProc BP post) i
        (rest.map (stdOp BP)) t (stdStore BP C) hb
      simpa [stdProc, stdSub, stdOp, hbi, stdStore_set, List.map_append] using hs
    . have hn : BP i = BlockingMode.n -> stdStore BP C i = true := by
        intro _; simp [stdStore, hbi, hempty]
      have hs := GenLockStep.takeStep (stdProc BP pre) (stdProc BP post) i
        (rest.map (stdOp BP)) t (stdStore BP C) hn
      simpa [stdProc, stdSub, stdOp, hbi, stdStore_set, List.map_append] using hs
  | takeStep pre post i rest t C =>
    cases hbi : BP i
    . have hs := GenLockStep.takeStep (BP := BP) (stdProc BP pre) (stdProc BP post) i
        (rest.map (stdOp BP)) t (stdStore BP C) (fun h => by rw [hbi] at h; cases h)
      simpa [stdProc, stdSub, stdOp, hbi, stdStore_set, List.map_append] using hs
    . have hs := GenLockStep.putStep (BP := BP) (stdProc BP pre) (stdProc BP post) i
        (rest.map (stdOp BP)) t (stdStore BP C) (fun h => by rw [hbi] at h; cases h)
      simpa [stdProc, stdSub, stdOp, hbi, stdStore_set, List.map_append] using hs

/-- Single-step lock equivalence under `stdProc` / `stdStore` (`Theorem B.4`). -/
theorem genLockStep_std_iff {k : Nat} (BP : BlockingPattern k) (cfg cfg' : LockConfig k) :
    GenLockStep k BP cfg cfg' <->
    LockStep k (stdProc BP cfg.1, stdStore BP cfg.2) (stdProc BP cfg'.1, stdStore BP cfg'.2) := by
  constructor
  . exact genLockStep_std_forward
  . intro h
    have hb := @lockStep_std_backward k BP _ _ h
    simpa [stdProc_involutive, stdStore_involutive] using hb

private theorem redStar_map {alpha beta : Type} {R1 : ARS alpha} {R2 : ARS beta}
    (f : alpha -> beta) (hf : forall {x y}, R1 x y -> R2 (f x) (f y))
    {a b : alpha} (h : RedStar R1 a b) : RedStar R2 (f a) (f b) := by
  induction h with
  | refl => exact RedStar.refl (f a)
  | tail _ hs ih => exact RedStar.tail ih (hf hs)

/-- Multi-step lock equivalence under `stdProc` / `stdStore` (`Theorem B.4`). -/
theorem genRedStar_std_iff {k : Nat} (BP : BlockingPattern k) (cfg cfg' : LockConfig k) :
    RedStar (GenLockStep k BP) cfg cfg' <->
    RedStar (LockStep k) (stdProc BP cfg.1, stdStore BP cfg.2)
      (stdProc BP cfg'.1, stdStore BP cfg'.2) := by
  constructor
  . intro h
    exact redStar_map (fun c => (stdProc BP c.1, stdStore BP c.2)) genLockStep_std_forward h
  . intro h
    have hb := redStar_map (fun c => (stdProc BP c.1, stdStore BP c.2))
      (@lockStep_std_backward k BP) h
    simpa [stdProc_involutive, stdStore_involutive] using hb

/-- May-convergence equivalence under `Theorem B.4` standardization. -/
theorem genMayConv_std_iff {k : Nat} (BP : BlockingPattern k) (cfg : LockConfig k) :
    GenLockMayConv k BP cfg <-> LockMayConv k (stdProc BP cfg.1, stdStore BP cfg.2) := by
  constructor
  . intro h
    match h with
    | Exists.intro c' (And.intro hr hs) =>
      exact Exists.intro (stdProc BP c'.1, stdStore BP c'.2)
        (And.intro ((genRedStar_std_iff BP cfg c').mp hr) ((isSuccLock_stdProc_iff BP c'.1).mpr hs))
  . intro h
    match h with
    | Exists.intro c' (And.intro hr hs) =>
      have hc' : c' = (stdProc BP (stdProc BP c'.1), stdStore BP (stdStore BP c'.2)) := by
        simp [stdProc_involutive, stdStore_involutive]
      rw [hc'] at hr
      have hr' := (genRedStar_std_iff BP cfg (stdProc BP c'.1, stdStore BP c'.2)).mpr hr
      have hs' : IsSuccLockCfg (stdProc BP c'.1, stdStore BP c'.2) :=
        (isSuccLock_stdProc_iff BP (stdProc BP c'.1)).mp
          (by simpa [IsSuccLockCfg, stdProc_involutive] using hs)
      exact Exists.intro (stdProc BP c'.1, stdStore BP c'.2) (And.intro hr' hs')

/-- Must-convergence equivalence under `Theorem B.4` standardization. -/
theorem genMustConv_std_iff {k : Nat} (BP : BlockingPattern k) (cfg : LockConfig k) :
    GenLockMustConv k BP cfg <-> LockMustConv k (stdProc BP cfg.1, stdStore BP cfg.2) := by
  constructor
  . intro h c' hr
    have hc' : c' = (stdProc BP (stdProc BP c'.1), stdStore BP (stdStore BP c'.2)) := by
      simp [stdProc_involutive, stdStore_involutive]
    rw [hc'] at hr
    have hr' := (genRedStar_std_iff BP cfg (stdProc BP c'.1, stdStore BP c'.2)).mpr hr
    have hmay := h _ hr'
    have hmay' := (genMayConv_std_iff BP (stdProc BP c'.1, stdStore BP c'.2)).mp hmay
    simpa [stdProc_involutive, stdStore_involutive] using hmay'
  . intro h c' hr
    have hr' := (genRedStar_std_iff BP cfg c').mp hr
    exact (genMayConv_std_iff BP c').mpr (h _ hr')

/-- Theorem B.4 (Appendix B): every generalized blocking language `LOCKSIMPLE_{k, BP, IS}`
    is observationally equivalent via the standardization bijection `stdTrans BP` to standard
    put-blocking `LOCKSIMPLE_{k, stdStore BP IS}`. -/
theorem theorem_b_4_standardization (k : Nat) (BP : BlockingPattern k) (IS : Store k)
    (tau : LockTranslation k) :
    CorrectGenTranslation k BP IS tau <->
    CorrectTranslation k (stdStore BP IS) (stdTrans BP tau) := by
  constructor
  . intro h P
    have hmay : GenLockMayConv k BP (tau.transProc P, IS) <->
        LockMayConv k ((stdTrans BP tau).transProc P, stdStore BP IS) := by
      rw [stdTrans_transProc]; exact genMayConv_std_iff BP (tau.transProc P, IS)
    have hmust : GenLockMustConv k BP (tau.transProc P, IS) <->
        LockMustConv k ((stdTrans BP tau).transProc P, stdStore BP IS) := by
      rw [stdTrans_transProc]; exact genMustConv_std_iff BP (tau.transProc P, IS)
    exact And.intro ((h P).1.trans hmay) ((h P).2.trans hmust)
  . intro h P
    have hmay : GenLockMayConv k BP (tau.transProc P, IS) <->
        LockMayConv k ((stdTrans BP tau).transProc P, stdStore BP IS) := by
      rw [stdTrans_transProc]; exact genMayConv_std_iff BP (tau.transProc P, IS)
    have hmust : GenLockMustConv k BP (tau.transProc P, IS) <->
        LockMustConv k ((stdTrans BP tau).transProc P, stdStore BP IS) := by
      rw [stdTrans_transProc]; exact genMustConv_std_iff BP (tau.transProc P, IS)
    exact And.intro ((h P).1.trans hmay.symm) ((h P).2.trans hmust.symm)
