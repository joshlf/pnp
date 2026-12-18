/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HirokawaMiddeldorp15PositionOrderCore

/-!
# Hirokawa, Middeldorp, and Moser (2015) Module 2: Leftmost-Outermost Hyper-Normalization

This module formalizes Section 3 of Nao Hirokawa, Aart Middeldorp, and Georg Moser,
*"Leftmost Outermost Revisited"*, *RTA 2015*, LIPIcs Vol. 36, pp. 209-222
(`doi:10.4230/LIPIcs.RTA.2015.209`), including the verified proof repair for `Lemma 19` and
`Lemma 21` and the reusable parameterized subtype engine used in Module 3.

## Main Components

1. **Leftmost-Outermost and Non-LO Rewriting (`Def 2`, `Def 10`, `Lemmas 11-15`, `Example 16`):**
   - `IsLoPos`, `LoStepAt`, `LoStep`, `NonLoParStepAt`, `NonLoParStep`, `NonLoParNE`, `NonLoStepAt`,
     and `NonLoStep`.
   - Overlap uniqueness (`Lemma 11`), step partition (`Lemma 12`), multi-overlap parallel
     collapse (`Lemma 13`), parallel step factorization (`Lemma 14`), determinism (`Lemma 15`),
     and `Example 16` showing non-serializability of `-~lo||->` in weakly orthogonal TRSs.
2. **Repaired `Lemma 19`, `R_K` Refutation, and `Example 20`:**
   - Parameterized `lemma19_core` establishing `<-lo- . -~lo||-> <= -||-> . <-lo-`, its
     specialization `lemma19_commute`, explicit refutation of the literal unrelaxed `-~lo||->`
     versions of `Lemma 19` and `Lemma 21` on `R_K = { k(x, y) -> x }` at `k(k(z, z), z)`, and
     the `Example 20` necessity witness for left-normality.
3. **Parameterized Subtype Engine and Hyper-Normalization (`Lemma 21'`, `Cors 22-24`, `Thm 25`):**
   - Subtype reductions `SubStep`, `SubLoStep`, `SubNonLoParStep`, and `SubNonLoParNE` over
     any step-closed term predicate `P`, yielding `Lemma 21'`, `Corollaries 22-24`, and `Theorem 25`
     (`isHyperNormalizing` for left-normal weakly orthogonal TRSs).
-/

set_option autoImplicit false

namespace PNP.HirokawaMiddeldorp15

open PNP.Huet80AbstractRewritingCore
open PNP.Gmeiner17

/-! ## Section 1: Leftmost-Outermost Steps, Non-LO Parallel Steps, and Lemmas 11-15 -/

/-- `IsLoPos R t p` asserts that `p` is the `<lo`-smallest redex position in `t` (Def 2). -/
def IsLoPos {F : Type} (R : TRS F) (t : Term F) (p : Pos) : Prop :=
  IsRedexAt R t p /\ forall q, IsRedexAt R t q -> Pos.LeLO p q

/-- The leftmost-outermost redex position of a term is unique whenever it exists. -/
theorem isLoPos_unique {F : Type} {R : TRS F} {t : Term F} {p q : Pos}
    (hp : IsLoPos R t p) (hq : IsLoPos R t q) : p = q :=
  Pos.leLO_antisymm (hp.2 q hq.1) (hq.2 p hp.1)

/-- Every term containing at least one redex has a leftmost-outermost redex position. -/
theorem exists_isLoPos_of_isRedexAt {F : Type} {R : TRS F} {t : Term F}
    (hex : exists q, IsRedexAt R t q) : exists p, IsLoPos R t p := by
  cases hex with | intro q hq =>
  have hmem : Membership.mem (termPositions t) q := by
    rw [mem_termPositions_iff]
    cases hq with | intro rl hrl =>
    cases hrl.2 with | intro sigma hsig =>
    rw [hsig]; rfl
  cases exists_min_ltLO_of_list (termPositions t) (Exists.intro q (And.intro hmem hq)) with | intro m hm =>
  refine Exists.intro m (And.intro hm.2.1 ?_)
  intro r hr
  have hrmem : Membership.mem (termPositions t) r := by
    rw [mem_termPositions_iff]
    cases hr with | intro rl hrl =>
    cases hrl.2 with | intro sigma hsig =>
    rw [hsig]; rfl
  exact hm.2.2 r hrmem hr

/-- Position-indexed leftmost-outermost step `s -lo->_p t` (Definition 2). -/
def LoStepAt {F : Type} (R : TRS F) (s : Term F) (p : Pos) (t : Term F) : Prop :=
  IsLoPos R s p /\ StepAt R s p t

/-- Leftmost-outermost rewrite strategy `-lo->` (Definition 2). -/
def LoStep {F : Type} (R : TRS F) : ARS (Term F) :=
  fun s t => exists p, LoStepAt R s p t

/-- Every leftmost-outermost step is a one-step rewrite of `R`. -/
theorem loStep_sub_step {F : Type} {R : TRS F} {s t : Term F} (h : LoStep R s t) : Step R s t :=
  match h with | Exists.intro p hp => Exists.intro p hp.2

/-- Leftmost-outermost reduction is a one-step strategy for every TRS `R`. -/
theorem loStep_isOneStepStrategy {F : Type} (R : TRS F) :
    IsOneStepStrategy (Step R) (LoStep R) := by
  refine And.intro (fun _ _ h => loStep_sub_step h) ?_
  intro s
  constructor
  . intro hnf t hstep
    cases hstep with | intro q hq =>
    cases exists_isLoPos_of_isRedexAt (Exists.intro q hq.isRedexAt) with | intro p hp =>
    cases hp.1.exists_stepAt with | intro u hu =>
    exact hnf u (Exists.intro p (And.intro hp hu))
  . intro hnf t hlo
    exact hnf t (loStep_sub_step hlo)

/-- Leftmost-outermost reduction is a rewrite strategy for every TRS `R`. -/
theorem loStep_isStrategy {F : Type} (R : TRS F) : IsStrategy (Step R) (LoStep R) :=
  isStrategy_of_isOneStepStrategy (loStep_isOneStepStrategy R)

/-- Non-leftmost-outermost parallel step `s -~lo||->_P t` (Definition 10): `lo(s)` overlaps with
none of the contracted positions in `P`. -/
def NonLoParStepAt {F : Type} (R : TRS F) (s : Term F) (P : List Pos) (t : Term F) : Prop :=
  ParStepAt R s P t /\ forall p q, IsLoPos R s p -> Membership.mem P q -> Not (Overlaps R s p q)

/-- Non-leftmost-outermost parallel rewrite relation `-~lo||->` (Definition 10). -/
def NonLoParStep {F : Type} (R : TRS F) : ARS (Term F) :=
  fun s t => exists P, NonLoParStepAt R s P t

/-- Non-empty non-leftmost-outermost parallel step (`P != []`) for normal-form factorization. -/
def NonLoParNE {F : Type} (R : TRS F) : ARS (Term F) :=
  fun s t => exists P, Ne P [] /\ NonLoParStepAt R s P t

/-- Single non-leftmost-outermost rewrite step `s -~lo->_q t` (Definition 10). -/
def NonLoStepAt {F : Type} (R : TRS F) (s : Term F) (q : Pos) (t : Term F) : Prop :=
  StepAt R s q t /\ forall p, IsLoPos R s p -> Not (Overlaps R s p q)

/-- Single non-leftmost-outermost rewrite relation `-~lo->` (Definition 10). -/
def NonLoStep {F : Type} (R : TRS F) : ARS (Term F) :=
  fun s t => exists q, NonLoStepAt R s q t

/-- Every single non-LO step embeds into `NonLoParNE` (with `P = [q]`). -/
theorem nonLoParNE_of_nonLoStep {F : Type} {R : TRS F} {s t : Term F}
    (h : NonLoStep R s t) : NonLoParNE R s t := by
  cases h with | intro q hq =>
  refine Exists.intro [q] (And.intro (fun e => by cases e) (And.intro (parStepAt_of_stepAt hq.1) ?_))
  intro p q' hp hmem
  rcases List.mem_cons.mp hmem with rfl | hnil
  . exact hq.2 p hp
  . exact False.elim (List.not_mem_nil hnil)

/-- Every non-empty non-LO parallel step embeds into `NonLoParStep`. -/
theorem nonLoParStep_of_nonLoParNE {F : Type} {R : TRS F} {s t : Term F}
    (h : NonLoParNE R s t) : NonLoParStep R s t :=
  match h with | Exists.intro P hP => Exists.intro P hP.2

/-- Every `NonLoParStep` step embeds into `ParStep`. -/
theorem parStep_of_nonLoParStep {F : Type} {R : TRS F} {s t : Term F}
    (h : NonLoParStep R s t) : ParStep R s t :=
  match h with | Exists.intro P hP => Exists.intro P hP.1

private theorem isRedexAt_app_cons_iff {F : Type} {R : TRS F} {f : F} {ss : List (Term F)}
    {i : Nat} {q : Pos} :
    IsRedexAt R (.app f ss) (i :: q) <-> exists a, ss[i]? = some a /\ IsRedexAt R a q := by
  constructor
  . intro h
    cases h with | intro rl hrl =>
    cases hrl.2 with | intro sigma hsig =>
    simp only [Term.subterm?] at hsig
    cases hi : ss[i]? with
    | none => rw [hi] at hsig; cases hsig
    | some a =>
      rw [hi] at hsig
      exact Exists.intro a (And.intro rfl (Exists.intro rl (And.intro hrl.1 (Exists.intro sigma hsig))))
  . intro h
    cases h with | intro a ha =>
    cases ha.2 with | intro rl hrl =>
    cases hrl.2 with | intro sigma hsig =>
    refine Exists.intro rl (And.intro hrl.1 (Exists.intro sigma ?_))
    simp only [Term.subterm?, ha.1]
    exact hsig

private theorem stepAt_app_cons_iff {F : Type} {R : TRS F} {f : F} {ss : List (Term F)}
    {i : Nat} {q : Pos} {u : Term F} :
    StepAt R (.app f ss) (i :: q) u <->
      exists a b, ss[i]? = some a /\ StepAt R a q b /\ u = .app f (ss.set i b) := by
  constructor
  . intro h
    cases h with | intro rl hrl =>
    cases hrl.2 with | intro sigma hsig =>
    have hsub := hsig.1
    simp only [Term.subterm?] at hsub
    cases hi : ss[i]? with
    | none => rw [hi] at hsub; cases hsub
    | some a =>
      rw [hi] at hsub
      refine Exists.intro a (Exists.intro (a.replace q (rl.rhs.subst sigma))
        (And.intro rfl (And.intro ?_ ?_)))
      . exact Exists.intro rl (And.intro hrl.1 (Exists.intro sigma (And.intro hsub rfl)))
      . rw [hsig.2, Term.replace, hi]
  . intro h
    cases h with | intro a ha2 =>
    cases ha2 with | intro b hb =>
    cases hb.2.1 with | intro rl hrl =>
    cases hrl.2 with | intro sigma hsig =>
    refine Exists.intro rl (And.intro hrl.1 (Exists.intro sigma (And.intro ?_ ?_)))
    . simp only [Term.subterm?, hb.1]; exact hsig.1
    . rw [hb.2.2, Term.replace, hb.1, hsig.2]

private theorem overlaps_app_cons_of {F : Type} {R : TRS F} {f : F} {ss : List (Term F)}
    {i : Nat} {a : Term F} {p q : Pos} (hi : ss[i]? = some a) (hov : Overlaps R a p q) :
    Overlaps R (.app f ss) (i :: p) (i :: q) := by
  cases hov with | intro rl hrl =>
  cases hrl.2 with | intro p0 hp0 =>
  cases hp0 with | intro sigma hsig =>
  refine Exists.intro rl (And.intro hrl.1 (Exists.intro p0 (Exists.intro sigma (And.intro hsig.1 (And.intro ?_ ?_)))))
  . simp only [Term.subterm?, hi]; exact hsig.2.1
  . rw [hsig.2.2, List.cons_append]

private theorem overlaps_self {F : Type} {R : TRS F} (htrs : IsTRS R) {s : Term F} {p : Pos}
    (hred : IsRedexAt R s p) : Overlaps R s p p := by
  cases hred with | intro rl hrl =>
  cases hrl.2 with | intro sigma hsig =>
  have hnv : rl.lhs.isVar = false := (htrs rl hrl.1).1
  have hfun : Pos.IsFunAt rl.lhs [] := by
    cases hl : rl.lhs with
    | var _ => rw [hl] at hnv; cases hnv
    | app f args => exact Exists.intro f (Exists.intro args rfl)
  exact Exists.intro rl (And.intro hrl.1 (Exists.intro [] (Exists.intro sigma
    (And.intro hfun (And.intro hsig (List.append_nil p).symm)))))

private theorem noDup_append {alpha : Type} :
    forall {xs ys : List alpha}, NoDup xs -> NoDup ys ->
      (forall x, Membership.mem xs x -> Not (Membership.mem ys x)) -> NoDup (xs ++ ys)
  | [], _, _, hys, _ => hys
  | x :: xs, ys, hxs, hys, hdisj => by
    cases hxs with | cons hx hxs' =>
    refine NoDup.cons ?_ (noDup_append hxs' hys (fun z hz => hdisj z (List.mem_cons_of_mem _ hz)))
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    . exact hx h1
    . exact hdisj x (List.mem_cons_self ..) h2

private theorem noDup_map_cons (i : Nat) :
    forall {ps : List Pos}, NoDup ps -> NoDup (ps.map (i :: .))
  | [], _ => NoDup.nil
  | p :: ps, h => by
    cases h with | cons hp hps =>
    refine NoDup.cons ?_ (noDup_map_cons i hps)
    intro hmem
    rcases List.mem_map.mp hmem with hq_ex
    cases hq_ex with | intro q hq_and =>
    have hqp := (List.cons.inj hq_and.2).2
    rw [<- hqp] at hp
    exact hp hq_and.1

private theorem noDup_flattenPosArgs :
    forall (idx : Nat) (Ps : List (List Pos)),
      (forall i (hi : i < Ps.length), NoDup Ps[i]) -> NoDup (flattenPosArgs idx Ps)
  | _, [], _ => NoDup.nil
  | idx, ps :: rest, h => by
    simp only [flattenPosArgs]
    refine noDup_append (noDup_map_cons idx (h 0 (by simp)))
      (noDup_flattenPosArgs (idx + 1) rest (fun i hi => h (i + 1) (by simp; omega))) ?_
    intro q h1 h2
    rcases List.mem_map.mp h1 with hq_ex
    cases hq_ex with | intro q' hq'_and =>
    rw [<- hq'_and.2] at h2
    cases (mem_flattenPosArgs_iff (idx + 1) rest (idx :: q')).mp h2 with | intro j hj =>
    cases hj with | intro _ hjp =>
    cases hjp.2.2 with | intro _ hqeq =>
    have hij := (List.cons.inj hqeq.2).1
    omega

/-- Every parallel step `ParStepAt R s P t` produces a duplicate-free position list `P`. -/
theorem parStepAt_nodup {F : Type} {R : TRS F} :
    forall {s t : Term F} {P : List Pos}, ParStepAt R s P t -> NoDup P := by
  intro s t P h
  induction h with
  | refl _ => exact NoDup.nil
  | rule _ _ => exact NoDup.cons List.not_mem_nil NoDup.nil
  | @app _ _ _ Ps _ hlen2 _ ih =>
    exact noDup_flattenPosArgs 0 Ps (fun i hi => ih i (by omega) (by omega) hi)

private theorem exists_two_distinct_of_noDup_ge2 {alpha : Type} :
    forall {xs : List alpha}, NoDup xs -> 2 <= xs.length ->
      exists a b, Membership.mem xs a /\ Membership.mem xs b /\ Ne a b
  | [], _, hlen => by simp at hlen
  | [_], _, hlen => by simp at hlen
  | a :: b :: _, hnd, _ => by
    cases hnd with | cons ha _ =>
    refine Exists.intro a (Exists.intro b (And.intro (List.mem_cons_self ..)
      (And.intro (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_)))
    intro hab
    rw [hab] at ha
    exact ha (List.mem_cons_self ..)

private theorem flattenPosArgs_eq_singleton :
    forall (idx : Nat) (Ps : List (List Pos)) (r : Pos),
      flattenPosArgs idx Ps = [r] ->
      exists k q', exists hk : k < Ps.length, Ps[k] = [q'] /\ r = (idx + k) :: q' /\
        forall j (hj : j < Ps.length), Ne j k -> Ps[j] = []
  | _, [], _, h => by simp [flattenPosArgs] at h
  | idx, ps :: rest, r, h => by
    simp only [flattenPosArgs] at h
    cases ps with
    | nil =>
      simp only [List.map_nil, List.nil_append] at h
      cases flattenPosArgs_eq_singleton (idx + 1) rest r h with | intro k hk =>
      cases hk with | intro q' hq' =>
      cases hq' with | intro hk_lt hrest =>
      have hk1_lt : k + 1 < (List.nil :: rest).length := by simp; exact hk_lt
      refine Exists.intro (k + 1) (Exists.intro q' (Exists.intro hk1_lt
        (And.intro (by simp only [List.getElem_cons_succ]; exact hrest.1) (And.intro ?_ ?_))))
      . rw [hrest.2.1, Nat.add_assoc, Nat.add_comm 1 k]
      . intro j hj hne
        cases j with
        | zero => rfl
        | succ j' => exact hrest.2.2 j' (by simp at hj; omega) (fun e => hne (congrArg Nat.succ e))
    | cons q0 qs0 =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      have hnil1 : qs0 = [] := by
        cases qs0 with
        | nil => rfl
        | cons _ _ => simp [List.map_cons, List.cons_append] at h
      subst hnil1
      simp only [List.map_nil, List.nil_append] at h
      have hflat : flattenPosArgs (idx + 1) rest = [] := h.2
      refine Exists.intro 0 (Exists.intro q0 (Exists.intro (by simp)
        (And.intro rfl (And.intro (by simpa [Nat.add_zero] using h.1.symm) ?_))))
      intro j hj hne
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j' =>
        have hj' : j' < rest.length := by simp at hj; omega
        have hmem : Membership.mem rest rest[j'] := List.getElem_mem hj'
        exact flattenPosArgs_eq_nil (idx + 1) rest hflat _ hmem
where
  flattenPosArgs_eq_nil : forall (idx : Nat) (Ps : List (List Pos)),
      flattenPosArgs idx Ps = [] -> forall p, Membership.mem Ps p -> p = []
    | _, [], _, _, hp => False.elim (List.not_mem_nil hp)
    | idx, ps :: rest, hflat, p, hp => by
      simp only [flattenPosArgs, List.append_eq_nil_iff, List.map_eq_nil_iff] at hflat
      rcases List.mem_cons.mp hp with rfl | hprest
      . exact hflat.1
      . exact flattenPosArgs_eq_nil (idx + 1) rest hflat.2 p hprest

/-- Any singleton parallel step `ParStepAt R s [q] t` is a single rewrite step `StepAt R s q t`. -/
theorem parStepAt_singleton_to_stepAt {F : Type} {R : TRS F} :
    forall {s t : Term F} {q : Pos}, ParStepAt R s [q] t -> StepAt R s q t := by
  intro s t q h
  generalize hP : [q] = P at h
  induction h generalizing q with
  | refl _ => cases hP
  | rule hR sigma =>
    cases List.cons.inj hP with | intro hq _ =>
    rw [hq]
    exact Exists.intro _ (And.intro hR (Exists.intro sigma (And.intro rfl rfl)))
  | @app f ss ts Ps hlen1 hlen2 hargs ih =>
    cases flattenPosArgs_eq_singleton 0 Ps q hP.symm with | intro k hk =>
    cases hk with | intro q' hq' =>
    cases hq' with | intro hk_ps hrest =>
    have hk_ss : k < ss.length := by omega
    have hk_ts : k < ts.length := by omega
    have hstep_k : StepAt R ss[k] q' ts[k] :=
      ih k hk_ss hk_ts hk_ps hrest.1.symm
    have hsub_k : ss[k]? = some ss[k] := List.getElem?_eq_getElem hk_ss
    have hset : ts = ss.set k ts[k] := by
      refine List.ext_getElem (by simp [hlen1]) fun j hj1 hj2 => ?_
      by_cases hjk : j = k
      . subst hjk; simp
      . rw [List.getElem_set_ne (Ne.symm hjk)]
        exact (parStepAt_empty_eq (hargs j (by omega) hj1 (by omega))
          (hrest.2.2 j (by omega) hjk)).symm
    rw [hrest.2.1, Nat.zero_add]
    exact stepAt_app_cons_iff.mpr (Exists.intro ss[k] (Exists.intro ts[k]
      (And.intro hsub_k (And.intro hstep_k (congrArg (Term.app f) hset)))))

private theorem stepAt_eq_of_redex_root {F : Type} {R : TRS F} (hwo : IsWeaklyOrthogonal R)
    {rl1 rl2 : Rule F} (h1 : Membership.mem R rl1) (h2 : Membership.mem R rl2)
    {sigma1 sigma2 : Nat -> Term F} (heq : rl1.lhs.subst sigma1 = rl2.lhs.subst sigma2) :
    rl1.rhs.subst sigma1 = rl2.rhs.subst sigma2 := by
  have hnv : rl2.lhs.isVar = false := (hwo.1 rl2 h2).1
  have htriv := hwo.2.2 rl1 rl2 h1 h2 [] rl2.lhs rfl hnv sigma1 sigma2 heq
  simpa [Term.replace] using htriv

/-- **Lemma 11 (Hirokawa, Middeldorp, and Moser 2015, p. 213):**
If `R` is weakly orthogonal, `s ->_p t`, `s ->_q u`, and `p` overlaps with `q`, then `t = u`. -/
theorem lemma11_overlap_eq {F : Type} {R : TRS F} (hwo : IsWeaklyOrthogonal R)
    {s t u : Term F} {p q : Pos}
    (hp : StepAt R s p t) (hq : StepAt R s q u) (hov : Overlaps R s p q) : t = u := by
  cases hov with | intro rl2 hrl2 =>
  cases hrl2.2 with | intro p0 hp0 =>
  cases hp0 with | intro sigma2 hsig2 =>
  cases hp with | intro rl1 hrl1 =>
  cases hrl1.2 with | intro sigma1 hsig1 =>
  cases hq with | intro rl3 hrl3 =>
  cases hrl3.2 with | intro sigma3 hsig3 =>
  have heq_lhs : rl1.lhs.subst sigma1 = rl2.lhs.subst sigma2 := by
    have h1 := hsig1.1
    rw [hsig2.2.1] at h1
    exact (Option.some.inj h1).symm
  have heq_rhs : rl1.rhs.subst sigma1 = rl2.rhs.subst sigma2 :=
    stepAt_eq_of_redex_root hwo hrl1.1 hrl2.1 heq_lhs
  have ht_eq : t = s.replace p (rl2.rhs.subst sigma2) := by
    rw [hsig1.2, heq_rhs]
  cases hsig2.1 with | intro f hf =>
  cases hf with | intro args hfun =>
  have hsub_p0 : (rl2.lhs.subst sigma2).subterm? p0 = some ((Term.app f args).subst sigma2) :=
    Term.subterm?_subst sigma2 hfun
  have hsub_q : s.subterm? (p ++ p0) = some ((Term.app f args).subst sigma2) := by
    rw [Term.subterm?_append, hsig2.2.1, Option.bind_some, hsub_p0]
  have heq_ov : rl3.lhs.subst sigma3 = (Term.app f args).subst sigma2 := by
    have hq1 := hsig3.1
    rw [hsig2.2.2, hsub_q] at hq1
    exact (Option.some.inj hq1).symm
  have htriv := hwo.2.2 rl3 rl2 hrl3.1 hrl2.1 p0 (.app f args) hfun rfl sigma3 sigma2 heq_ov
  have hrep := Term.replace_replace_below (t := s) (p := p) (r := p0)
    (rl2.lhs.subst sigma2) (rl3.rhs.subst sigma3) hsig2.2.1
  rw [Term.replace_self hsig2.2.1, htriv] at hrep
  rw [ht_eq, hsig3.2, hsig2.2.2, hrep]

/-- **Lemma 12 (Hirokawa, Middeldorp, and Moser 2015, p. 213):**
For every weakly orthogonal TRS `R`, `-> = -lo-> U -~lo->`. -/
theorem lemma12_step_iff {F : Type} {R : TRS F} (hwo : IsWeaklyOrthogonal R)
    {s t : Term F} : Step R s t <-> LoStep R s t \/ NonLoStep R s t := by
  constructor
  . intro h
    cases h with | intro q hq =>
    cases exists_isLoPos_of_isRedexAt (Exists.intro q hq.isRedexAt) with | intro p hp =>
    by_cases hov : Overlaps R s p q
    . exact Or.inl (by
        cases hp.1.exists_stepAt with | intro u hu =>
        have hut := lemma11_overlap_eq hwo hu hq hov
        rw [hut] at hu
        exact Exists.intro p (And.intro hp hu))
    . exact Or.inr (Exists.intro q (And.intro hq (fun p' hp' => by
        rw [isLoPos_unique hp' hp]; exact hov)))
  . intro h
    rcases h with hlo | hnlo
    . exact loStep_sub_step hlo
    . cases hnlo with | intro q hq => exact Exists.intro q hq.1

/-- **Lemma 13 (Hirokawa, Middeldorp, and Moser 2015, p. 213):**
If `R` is weakly orthogonal, `s ->_p t`, `s -||->_Q u`, `p` overlaps with all positions in `Q`,
and `|Q| >= 2`, then `s = t` and `s = u`. -/
theorem lemma13_overlap_parallel_eq {F : Type} {R : TRS F} (hwo : IsWeaklyOrthogonal R)
    {s t u : Term F} {p : Pos} {Q : List Pos}
    (hp : StepAt R s p t) (hQ : ParStepAt R s Q u)
    (hov : forall q, Membership.mem Q q -> Overlaps R s p q)
    (hlen : 2 <= Q.length) : s = t /\ s = u := by
  cases exists_two_distinct_of_noDup_ge2 (parStepAt_nodup hQ) hlen with | intro q1 hq1 =>
  cases hq1 with | intro q2 hq2 =>
  have ht_of_mem : forall q, Membership.mem Q q ->
      exists w, u.subterm? q = some w /\ StepAt R s q (s.replace q w) /\ t = s.replace q w := by
    intro q hq
    cases parStepAt_subterm_step hQ q hq with | intro w hw =>
    exact Exists.intro w (And.intro hw.1 (And.intro hw.2 (lemma11_overlap_eq hwo hp hw.2 (hov q hq))))
  cases ht_of_mem q1 hq2.1 with | intro w1 hw1 =>
  cases ht_of_mem q2 hq2.2.1 with | intro w2 hw2 =>
  have hpar := parStepAt_pairwise_parallel hQ q1 q2 hq2.1 hq2.2.1 hq2.2.2
  have hsub1 : s.subterm? q1 = some w1 := by
    have hpar_sym := Pos.parallel_symm hpar
    have h1 := Term.subterm?_replace_parallel s w2 hpar_sym
    rw [<- hw2.2.2, hw1.2.2] at h1
    have hred1 : IsRedexAt R s q1 := parStepAt_isRedexAt hQ q1 hq2.1
    cases hred1 with | intro rl1 hrl1 =>
    cases hrl1.2 with | intro sig1 hsig1 =>
    have h2 := Term.subterm?_replace_same w1 hsig1
    rw [h2] at h1
    exact h1.symm
  have hst : s = t := by
    rw [hw1.2.2, Term.replace_self hsub1]
  refine And.intro hst ?_
  refine parStepAt_eq_of_subterms hQ fun q hq => ?_
  cases ht_of_mem q hq with | intro w hw =>
  have hsq : s = s.replace q w := hst.trans hw.2.2
  have hredq : IsRedexAt R s q := parStepAt_isRedexAt hQ q hq
  cases hredq with | intro rlq hrlq =>
  cases hrlq.2 with | intro sigq hsigq =>
  have hrep_sub := Term.subterm?_replace_same w hsigq
  rw [<- hsq] at hrep_sub
  rw [hw.1, hrep_sub]

private theorem length_filter_lt_of_mem {alpha : Type} (b : alpha -> Bool) :
    forall {xs : List alpha} {x : alpha}, Membership.mem xs x -> b x = true ->
      (xs.filter (fun y => !(b y))).length < xs.length
  | [], _, hx, _ => False.elim (List.not_mem_nil hx)
  | y :: ys, x, hx, hbx => by
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    . rw [hbx, Bool.not_true, ite_of_false (by decide)]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    . cases hby : b y
      . simp only [Bool.not_false, List.length_cons]
        exact Nat.succ_lt_succ (length_filter_lt_of_mem b hys hbx)
      . simp only [Bool.not_true]
        exact Nat.lt_succ_of_le (Nat.le_of_lt (length_filter_lt_of_mem b hys hbx))

private theorem lemma14_aux {F : Type} {R : TRS F} (hwo : IsWeaklyOrthogonal R) :
    forall (n : Nat) {s t : Term F} {P : List Pos},
      P.length <= n -> ParStepAt R s P t -> CompRel (RedStar (LoStep R)) (NonLoParStep R) s t
  | n, s, t, P, hlen, hP => by
    by_cases hnil : P = []
    . refine Exists.intro s (And.intro (RedStar.refl s) (Exists.intro P (And.intro hP ?_)))
      intro _ q _ hq
      rw [hnil] at hq
      exact False.elim (List.not_mem_nil hq)
    . have hex_q : exists q, Membership.mem P q := by
        cases P with
        | nil => exact False.elim (hnil rfl)
        | cons q _ => exact Exists.intro q (List.mem_cons_self ..)
      cases hex_q with | intro q0 hq0 =>
      cases exists_isLoPos_of_isRedexAt (Exists.intro q0 (parStepAt_isRedexAt hP q0 hq0)) with | intro l hl =>
      open Classical in
      let b : Pos -> Bool := fun q => decide (Overlaps R s l q)
      cases parStepAt_split hP b with | intro u hu =>
      let P1 := P.filter b
      let P2 := P.filter (fun q => !(b q))
      have hnonlo_P2 : forall {w : Term F}, ParStepAt R w P2 t ->
          (forall q, Membership.mem P2 q -> Not (Overlaps R s l q)) := by
        intro _ _ q hq hov
        have hf := (List.mem_filter.mp hq).2
        simp only [b, Bool.not_eq_true', decide_eq_false_iff_not] at hf
        exact hf hov
      by_cases hP1_nil : P1 = []
      . have hsu : s = u := parStepAt_empty_eq hu.1 hP1_nil
        rw [<- hsu] at hu
        refine Exists.intro s (And.intro (RedStar.refl s) (Exists.intro P2 (And.intro hu.2 ?_)))
        intro p q hp hq
        rw [isLoPos_unique hp hl]
        exact hnonlo_P2 hu.2 q hq
      . by_cases hP1_ge2 : 2 <= P1.length
        . cases hl.1.exists_stepAt with | intro v hv =>
          have hov1 : forall q, Membership.mem P1 q -> Overlaps R s l q := by
            intro q hq
            have ht := (List.mem_filter.mp hq).2
            simp only [b, decide_eq_true_eq] at ht
            exact ht
          have hsu : s = u := (lemma13_overlap_parallel_eq hwo hv hu.1 hov1 hP1_ge2).2
          rw [<- hsu] at hu
          refine Exists.intro s (And.intro (RedStar.refl s) (Exists.intro P2 (And.intro hu.2 ?_)))
          intro p q hp hq
          rw [isLoPos_unique hp hl]
          exact hnonlo_P2 hu.2 q hq
        . have hP1_len1 : P1.length = 1 := by
            cases hP1_eq : P1 with
            | nil => exact False.elim (hP1_nil hP1_eq)
            | cons x xs =>
              cases xs with
              | nil => rfl
              | cons _ _ =>
                exfalso; apply hP1_ge2; rw [hP1_eq]; simp
          cases P1_eq : P1 with
          | nil => rw [P1_eq] at hP1_len1; simp at hP1_len1
          | cons q1 rest =>
            have hrest_nil : rest = [] := by
              rw [P1_eq] at hP1_len1; simp only [List.length_cons] at hP1_len1
              exact List.eq_nil_of_length_eq_zero (Nat.succ.inj hP1_len1)
            subst hrest_nil
            have hq1_mem : Membership.mem P1 q1 := by rw [P1_eq]; exact List.mem_cons_self ..
            have hq1_P : Membership.mem P q1 := (List.mem_filter.mp hq1_mem).1
            have hq1_b : b q1 = true := (List.mem_filter.mp hq1_mem).2
            have hov_q1 : Overlaps R s l q1 := by
              simp only [b, decide_eq_true_eq] at hq1_b; exact hq1_b
            have hpar1 : ParStepAt R s [q1] u := by rw [<- P1_eq]; exact hu.1
            have hstep_q1 : StepAt R s q1 u := parStepAt_singleton_to_stepAt hpar1
            cases hl.1.exists_stepAt with | intro v hv =>
            have hvu : v = u := lemma11_overlap_eq hwo hv hstep_q1 hov_q1
            rw [hvu] at hv
            have hlo_su : LoStep R s u := Exists.intro l (And.intro hl hv)
            have hlt : P2.length < P.length := length_filter_lt_of_mem b hq1_P hq1_b
            cases n with
            | zero => omega
            | succ m =>
              cases lemma14_aux hwo m (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen)) hu.2 with
              | intro w hw =>
                exact Exists.intro w (And.intro (RedStar.head hlo_su hw.1) hw.2)

/-- **Lemma 14 (Hirokawa, Middeldorp, and Moser 2015, p. 213):**
For every weakly orthogonal TRS `R`, `-||-> <= -lo->* . -~lo||->`. -/
theorem lemma14_parStep_factor {F : Type} {R : TRS F} (hwo : IsWeaklyOrthogonal R)
    {s t : Term F} (h : ParStep R s t) : CompRel (RedStar (LoStep R)) (NonLoParStep R) s t := by
  cases h with | intro P hP =>
  exact lemma14_aux hwo P.length (Nat.le_refl P.length) hP

/-- **Lemma 15 (Hirokawa, Middeldorp, and Moser 2015, p. 214):**
The leftmost-outermost strategy is deterministic for every weakly orthogonal TRS `R`. -/
theorem lemma15_loStep_deterministic {F : Type} {R : TRS F} (hwo : IsWeaklyOrthogonal R) :
    IsDeterministic (LoStep R) := by
  intro a b c hb hc
  cases hb with | intro p1 hp1 =>
  cases hc with | intro p2 hp2 =>
  have heq : p1 = p2 := isLoPos_unique hp1.1 hp2.1
  subst heq
  exact lemma11_overlap_eq hwo hp1.2 hp2.2 (overlaps_self hwo.1 hp1.1.1)

/-! ### Example 16: Non-Serializability of `-~lo||->` in Weakly Orthogonal TRSs -/

/-- Signature for Example 16 (`a, b, f, g`). -/
inductive Ex16Sym : Type where
  | a
  | b
  | f
  | g
  deriving DecidableEq

/-- The weakly orthogonal, left-normal TRS of Example 16 (p. 214):
`a -> b`, `g(x, y) -> g(b, b)`, `f(g(a, b)) -> f(g(b, b))`, `f(g(b, a)) -> f(g(b, b))`. -/
def ex16TRS : TRS Ex16Sym :=
  [ { lhs := .app .a [], rhs := .app .b [] },
    { lhs := .app .g [.var 0, .var 1], rhs := .app .g [.app .b [], .app .b []] },
    { lhs := .app .f [.app .g [.app .a [], .app .b []]],
      rhs := .app .f [.app .g [.app .b [], .app .b []]] },
    { lhs := .app .f [.app .g [.app .b [], .app .a []]],
      rhs := .app .f [.app .g [.app .b [], .app .b []]] } ]

/-- Starting term `f(g(a, a))` of Example 16. -/
def ex16Start : Term Ex16Sym := .app .f [.app .g [.app .a [], .app .a []]]

/-- Target term `f(g(b, b))` of Example 16. -/
def ex16Target : Term Ex16Sym := .app .f [.app .g [.app .b [], .app .b []]]

/-- `ex16TRS` is left-normal. -/
theorem ex16_isLeftNormal : IsLeftNormalTRS ex16TRS := by
  intro rl hrl p q hp hq hlo
  simp only [ex16TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl | rfl
  . cases hp with | intro _ h =>
    cases p with | nil => cases h | cons _ _ => simp [Term.subterm?] at h
  . have hp_cases : p = [0] \/ p = [1] := by
      cases hp with | intro _ h =>
      cases p with
      | nil => cases h
      | cons i p' =>
        cases p' with
        | cons _ _ =>
          cases i with
          | zero => simp [Term.subterm?] at h
          | succ i' => cases i' <;> simp [Term.subterm?] at h
        | nil =>
          cases i with
          | zero => exact Or.inl rfl
          | succ i' => cases i' with | zero => exact Or.inr rfl | succ _ => simp [Term.subterm?] at h
    have hq_cases : q = [] \/ q = [0] \/ q = [1] := by
      cases q with
      | nil => exact Or.inl rfl
      | cons j q' =>
        cases q' with
        | cons _ _ =>
          cases j with
          | zero => simp [Pos.Valid, Term.subterm?] at hq
          | succ j' => cases j' <;> simp [Pos.Valid, Term.subterm?] at hq
        | nil =>
          cases j with
          | zero => exact Or.inr (Or.inl rfl)
          | succ j' =>
            cases j' with
            | zero => exact Or.inr (Or.inr rfl)
            | succ _ => simp [Pos.Valid, Term.subterm?] at hq
    rcases hp_cases with rfl | rfl <;> rcases hq_cases with rfl | rfl | rfl
    . cases hlo
    . exact Exists.intro 0 rfl
    . exact Exists.intro 1 rfl
    . cases hlo
    . cases hlo with | head_lt _ _ hlt => omega
    . exact Exists.intro 1 rfl
  . cases hp with | intro _ h =>
    match p with
    | [] | [0] | [0, 0] | [0, 1] => cases h
    | i :: p' =>
      cases i with
      | succ _ => simp [Term.subterm?] at h
      | zero =>
        match p' with
        | [] | [0] | [1] => cases h
        | j :: k :: _ =>
          cases j with
          | zero => simp [Term.subterm?] at h
          | succ j' => cases j' <;> simp [Term.subterm?] at h
        | [j + 2] => simp [Term.subterm?] at h
  . cases hp with | intro _ h =>
    match p with
    | [] | [0] | [0, 0] | [0, 1] => cases h
    | i :: p' =>
      cases i with
      | succ _ => simp [Term.subterm?] at h
      | zero =>
        match p' with
        | [] | [0] | [1] => cases h
        | j :: k :: _ =>
          cases j with
          | zero => simp [Term.subterm?] at h
          | succ j' => cases j' <;> simp [Term.subterm?] at h
        | [j + 2] => simp [Term.subterm?] at h

/-- `ex16TRS` is weakly orthogonal. -/
theorem ex16_isWeaklyOrthogonal : IsWeaklyOrthogonal ex16TRS := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro rl hrl
    simp only [ex16TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl | rfl | rfl <;>
      exact And.intro rfl (fun _ hx => by simp [Term.vars, Term.varsList] at hx)
  . intro rl hrl
    simp only [ex16TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl | rfl | rfl
    . exact NoDup.nil
    . exact NoDup.cons (fun h => by simp [Term.vars, Term.varsList] at h) (NoDup.cons List.not_mem_nil NoDup.nil)
    . exact NoDup.nil
    . exact NoDup.nil
  . intro rl1 rl2 h1 h2 p0 s2 hs2 hnv sigma1 sigma2 heq
    simp only [ex16TRS, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h2 with rfl | rfl | rfl | rfl
    . cases p0 with
      | cons _ _ => simp [Term.subterm?] at hs2
      | nil =>
        cases hs2
        rcases h1 with rfl | rfl | rfl | rfl <;>
          (simp [Term.subst, Term.substList] at heq; try cases heq) <;> rfl
    . match p0 with
      | [] =>
        cases hs2
        rcases h1 with rfl | rfl | rfl | rfl <;>
          (simp [Term.subst, Term.substList] at heq; try cases heq) <;> rfl
      | [0] | [1] => simp [Term.subterm?] at hs2; subst hs2; cases hnv
      | i :: j :: _ =>
        cases i with
        | zero => simp [Term.subterm?] at hs2
        | succ i' => cases i' <;> simp [Term.subterm?] at hs2
      | [i + 2] => simp [Term.subterm?] at hs2
    . match p0 with
      | [] =>
        cases hs2
        rcases h1 with rfl | rfl | rfl | rfl <;>
          (simp [Term.subst, Term.substList] at heq; try cases heq) <;> try rfl
      | [0] =>
        cases hs2
        rcases h1 with rfl | rfl | rfl | rfl <;>
          (simp [Term.subst, Term.substList] at heq; try cases heq) <;> try rfl
      | [0, 0] =>
        cases hs2
        rcases h1 with rfl | rfl | rfl | rfl <;>
          (simp [Term.subst, Term.substList] at heq; try cases heq) <;> try rfl
      | [0, 1] =>
        cases hs2
        rcases h1 with rfl | rfl | rfl | rfl <;>
          (simp [Term.subst, Term.substList] at heq; try cases heq) <;> try rfl
      | i :: j :: k :: _ =>
        cases i with
        | succ _ => simp [Term.subterm?] at hs2
        | zero =>
          cases j with
          | zero => simp [Term.subterm?] at hs2
          | succ j' => cases j' <;> simp [Term.subterm?] at hs2
      | [i + 1] => simp [Term.subterm?] at hs2
      | [0, j + 2] => simp [Term.subterm?] at hs2
    . match p0 with
      | [] =>
        cases hs2
        rcases h1 with rfl | rfl | rfl | rfl <;>
          (simp [Term.subst, Term.substList] at heq; try cases heq) <;> try rfl
      | [0] =>
        cases hs2
        rcases h1 with rfl | rfl | rfl | rfl <;>
          (simp [Term.subst, Term.substList] at heq; try cases heq) <;> try rfl
      | [0, 0] =>
        cases hs2
        rcases h1 with rfl | rfl | rfl | rfl <;>
          (simp [Term.subst, Term.substList] at heq; try cases heq) <;> try rfl
      | [0, 1] =>
        cases hs2
        rcases h1 with rfl | rfl | rfl | rfl <;>
          (simp [Term.subst, Term.substList] at heq; try cases heq) <;> try rfl
      | i :: j :: k :: _ =>
        cases i with
        | succ _ => simp [Term.subterm?] at hs2
        | zero =>
          cases j with
          | zero => simp [Term.subterm?] at hs2
          | succ j' => cases j' <;> simp [Term.subterm?] at hs2
      | [i + 1] => simp [Term.subterm?] at hs2
      | [0, j + 2] => simp [Term.subterm?] at hs2

private theorem ex16_loPos_start : IsLoPos ex16TRS ex16Start [0] := by
  refine And.intro ?_ ?_
  . refine Exists.intro (Rule.mk (.app .g [.var 0, .var 1]) (.app .g [.app .b [], .app .b []]))
      (And.intro (by simp [ex16TRS]) (Exists.intro (fun _ => .app .a []) rfl))
  . intro q hq
    cases q with
    | nil =>
      exfalso
      cases hq with | intro rl hrl =>
      cases hrl.2 with | intro sigma hsig =>
      have hrl_mem := hrl.1
      simp only [ex16TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl_mem
      rcases hrl_mem with rfl | rfl | rfl | rfl <;>
        simp [ex16Start, Term.subterm?, Term.subst, Term.substList] at hsig
    | cons i q' =>
      cases i with
      | zero =>
        cases q' with
        | nil => exact Or.inl rfl
        | cons _ _ => exact Or.inr (Pos.LtLO.cons_eq 0 (Pos.LtLO.nil_lt (fun e => by cases e)))
      | succ _ =>
        exfalso
        cases hq with | intro rl hrl =>
        cases hrl.2 with | intro sigma hsig =>
        simp [ex16Start, Term.subterm?] at hsig

/-- Applying the identity substitution `Term.var` leaves every term unchanged. -/
theorem term_subst_var {F : Type} : forall t : Term F, t.subst Term.var = t :=
  Term.ind (P := fun t => t.subst Term.var = t) (fun _ => rfl) fun f _ ih => by
    rw [Term.subst_app, list_map_eq_self ih]

private theorem ex16_rootRedex_nonLo_nf {rl0 : Rule Ex16Sym} (hmem0 : Membership.mem ex16TRS rl0)
    {u : Term Ex16Sym} (heq0 : rl0.lhs = u)
    (hfun_all : forall r : Pos, Pos.Valid u r -> Pos.IsFunAt u r) :
    IsNormalForm (NonLoStep ex16TRS) u := by
  intro w hw
  cases hw with | intro r hr =>
  have hlo_u : IsLoPos ex16TRS u [] :=
    And.intro (Exists.intro rl0 (And.intro hmem0 (Exists.intro Term.var (by rw [heq0, term_subst_var]; rfl))))
      (fun q _ => by
        cases q with
        | nil => exact Or.inl rfl
        | cons _ _ => exact Or.inr (Pos.LtLO.nil_lt (fun e => by cases e)))
  apply hr.2 [] hlo_u
  have hval : Pos.Valid u r := by
    cases hr.1.isRedexAt with | intro rl hrl =>
    cases hrl.2 with | intro sig hsig =>
    simp [Pos.Valid, hsig]
  have hfun : Pos.IsFunAt rl0.lhs r := by rw [heq0]; exact hfun_all r hval
  exact Exists.intro rl0 (And.intro hmem0 (Exists.intro r (Exists.intro Term.var
    (And.intro hfun (And.intro (by rw [heq0, term_subst_var]; rfl) rfl)))))

/-- **Example 16 (Hirokawa, Middeldorp, and Moser 2015, p. 214):**
`ex16TRS` is left-normal and weakly orthogonal, `ex16Start -~lo||-> ex16Target`, yet
`ex16Start` cannot reach `ex16Target` by any sequence of single `-~lo->` steps. -/
theorem ex16_nonLoPar_not_serializable :
    NonLoParStep ex16TRS ex16Start ex16Target /\
    Not (RedStar (NonLoStep ex16TRS) ex16Start ex16Target) := by
  refine And.intro ?_ ?_
  . let ps_g : List (List Pos) := [[[]], [[]]]
    have hpar_g : ParStepAt ex16TRS (.app .g [.app .a [], .app .a []]) (flattenPosArgs 0 ps_g)
        (.app .g [.app .b [], .app .b []]) := by
      refine ParStepAt.app Ex16Sym.g rfl rfl ?_
      intro i hi1 hi2 hi3
      cases i with
      | zero =>
        exact ParStepAt.rule (rl := Rule.mk (.app Ex16Sym.a []) (.app Ex16Sym.b []))
          (by simp [ex16TRS]) Term.var
      | succ i' =>
        cases i' with
        | zero =>
          exact ParStepAt.rule (rl := Rule.mk (.app Ex16Sym.a []) (.app Ex16Sym.b []))
            (by simp [ex16TRS]) Term.var
        | succ _ => simp at hi1; omega
    let ps_f : List (List Pos) := [flattenPosArgs 0 ps_g]
    have hpar_f : ParStepAt ex16TRS ex16Start (flattenPosArgs 0 ps_f) ex16Target := by
      refine ParStepAt.app Ex16Sym.f rfl rfl ?_
      intro i hi1 hi2 hi3
      cases i with
      | zero => exact hpar_g
      | succ _ => simp at hi1
    refine Exists.intro (flattenPosArgs 0 ps_f) (And.intro hpar_f ?_)
    intro p q hp hq hov
    have hp0 : p = [0] := isLoPos_unique hp ex16_loPos_start
    subst hp0
    cases hov with | intro rl hrl =>
    cases hrl.2 with | intro p0 hp0' =>
    cases hp0' with | intro sigma hsig =>
    have hsub := hsig.2.1
    have hrl_mem := hrl.1
    simp only [ex16TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl_mem
    rcases hrl_mem with rfl | rfl | rfl | rfl
    . simp [ex16Start, Term.subterm?, Term.subst, Term.substList] at hsub
    . have hp0_nil : p0 = [] := by
        cases hsig.1 with | intro sym hf =>
        cases hf with | intro args hfun =>
        match p0 with
        | [] => rfl
        | [0] | [1] => simp [Term.subterm?] at hfun
        | i :: j :: _ =>
          cases i with
          | zero => simp [Term.subterm?] at hfun
          | succ i' => cases i' <;> simp [Term.subterm?] at hfun
        | [i + 2] => simp [Term.subterm?] at hfun
      rw [hp0_nil, List.append_nil] at hsig
      rw [hsig.2.2] at hq
      simp [ps_f, ps_g, flattenPosArgs] at hq
    . simp [ex16Start, Term.subterm?, Term.subst, Term.substList] at hsub
    . simp [ex16Start, Term.subterm?, Term.subst, Term.substList] at hsub
  . intro hstar
    rcases RedStar.cases_head hstar with heq | hhead
    . cases heq
    . cases hhead with | intro u hu_pair =>
      have hstep := hu_pair.1
      have hrest := hu_pair.2
      cases hstep with | intro q hq =>
      have hne_0 : Ne q [0] := fun he => by
        rw [he] at hq
        exact hq.2 [0] ex16_loPos_start (overlaps_self ex16_isWeaklyOrthogonal.1 ex16_loPos_start.1)
      have hstep_cases : (q = [0, 0] /\ u = .app .f [.app .g [.app .b [], .app .a []]]) \/
          (q = [0, 1] /\ u = .app .f [.app .g [.app .a [], .app .b []]]) := by
        cases hq.1 with | intro rl hrl =>
        cases hrl.2 with | intro sigma hsig =>
        have hsub := hsig.1
        have hrl_mem := hrl.1
        simp only [ex16TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl_mem
        match q with
        | [] =>
          rcases hrl_mem with rfl | rfl | rfl | rfl <;>
            simp [ex16Start, Term.subterm?, Term.subst, Term.substList] at hsub
        | [0] => exact False.elim (hne_0 rfl)
        | [0, 0] =>
          rcases hrl_mem with rfl | rfl | rfl | rfl
          . rw [hsig.2]; simp [ex16Start, Term.replace, Term.subst, Term.substList]
          . simp [ex16Start, Term.subterm?, Term.subst, Term.substList] at hsub
          . simp [ex16Start, Term.subterm?, Term.subst, Term.substList] at hsub
          . simp [ex16Start, Term.subterm?, Term.subst, Term.substList] at hsub
        | [0, 1] =>
          rcases hrl_mem with rfl | rfl | rfl | rfl
          . rw [hsig.2]; simp [ex16Start, Term.replace, Term.subst, Term.substList]
          . simp [ex16Start, Term.subterm?, Term.subst, Term.substList] at hsub
          . simp [ex16Start, Term.subterm?, Term.subst, Term.substList] at hsub
          . simp [ex16Start, Term.subterm?, Term.subst, Term.substList] at hsub
        | [i + 1] => simp [ex16Start, Term.subterm?] at hsub
        | [0, j + 2] => simp [ex16Start, Term.subterm?] at hsub
        | i :: j :: k :: _ =>
          cases i with
          | succ _ => simp [ex16Start, Term.subterm?] at hsub
          | zero =>
            cases j with
            | zero => simp [ex16Start, Term.subterm?] at hsub
            | succ j' => cases j' <;> simp [ex16Start, Term.subterm?] at hsub
      have hnf_u : IsNormalForm (NonLoStep ex16TRS) u := by
        rcases hstep_cases with hleft_case | hright_case
        . rw [hleft_case.2]
          refine ex16_rootRedex_nonLo_nf
            (rl0 := Rule.mk (.app .f [.app .g [.app .b [], .app .a []]])
              (.app .f [.app .g [.app .b [], .app .b []]]))
            (by simp [ex16TRS]) rfl fun r hr => ?_
          match r with
          | [] => exact Exists.intro .f (Exists.intro _ rfl)
          | [0] => exact Exists.intro .g (Exists.intro _ rfl)
          | [0, 0] => exact Exists.intro .b (Exists.intro [] rfl)
          | [0, 1] => exact Exists.intro .a (Exists.intro [] rfl)
          | [i + 1] => simp [Pos.Valid, Term.subterm?] at hr
          | [0, j + 2] => simp [Pos.Valid, Term.subterm?] at hr
          | i :: j :: k :: _ =>
            cases i with
            | succ _ => simp [Pos.Valid, Term.subterm?] at hr
            | zero =>
              cases j with
              | zero => simp [Pos.Valid, Term.subterm?] at hr
              | succ j' => cases j' <;> simp [Pos.Valid, Term.subterm?] at hr
        . rw [hright_case.2]
          refine ex16_rootRedex_nonLo_nf
            (rl0 := Rule.mk (.app .f [.app .g [.app .a [], .app .b []]])
              (.app .f [.app .g [.app .b [], .app .b []]]))
            (by simp [ex16TRS]) rfl fun r hr => ?_
          match r with
          | [] => exact Exists.intro .f (Exists.intro _ rfl)
          | [0] => exact Exists.intro .g (Exists.intro _ rfl)
          | [0, 0] => exact Exists.intro .a (Exists.intro [] rfl)
          | [0, 1] => exact Exists.intro .b (Exists.intro [] rfl)
          | [i + 1] => simp [Pos.Valid, Term.subterm?] at hr
          | [0, j + 2] => simp [Pos.Valid, Term.subterm?] at hr
          | i :: j :: k :: _ =>
            cases i with
            | succ _ => simp [Pos.Valid, Term.subterm?] at hr
            | zero =>
              cases j with
              | zero => simp [Pos.Valid, Term.subterm?] at hr
              | succ j' => cases j' <;> simp [Pos.Valid, Term.subterm?] at hr
      have hu_eq : u = ex16Target := by
        rcases RedStar.cases_head hrest with rfl | hw_ex
        . rfl
        . cases hw_ex with | intro w hw_pair =>
          exact False.elim (hnf_u w hw_pair.1)
      rcases hstep_cases with hleft_case | hright_case
      . rw [hleft_case.2] at hu_eq; cases hu_eq
      . rw [hright_case.2] at hu_eq; cases hu_eq

/-! ## Section 2: Repaired Lemma 19 Core, `R_K` Refutation, and Example 20 -/

private theorem noDup_append_left {alpha : Type} :
    forall {xs ys : List alpha}, NoDup (xs ++ ys) -> NoDup xs
  | [], _, _ => NoDup.nil
  | _ :: xs, ys, h => by
    cases h with | cons hx hrest =>
    exact NoDup.cons (fun hm => hx (List.mem_append_left ys hm)) (noDup_append_left hrest)

private theorem noDup_append_right {alpha : Type} :
    forall {xs ys : List alpha}, NoDup (xs ++ ys) -> NoDup ys
  | [], _, h => h
  | _ :: xs, ys, h => by
    cases h with | cons _ hrest => exact noDup_append_right hrest

private theorem noDup_append_disjoint {alpha : Type} :
    forall {xs ys : List alpha}, NoDup (xs ++ ys) ->
      forall x, Membership.mem xs x -> Not (Membership.mem ys x)
  | [], _, _, _, hx => False.elim (List.not_mem_nil hx)
  | a :: xs, ys, h, x, hx => by
    cases h with | cons ha hrest =>
    rcases List.mem_cons.mp hx with rfl | hxs
    . intro hy; exact ha (List.mem_append_right xs hy)
    . exact noDup_append_disjoint hrest x hxs

private theorem not_isFunAt_of_below {F : Type} {t : Term F} {q : Pos}
    (h : Pos.Below t q) : Not (Pos.IsFunAt t q) := by
  intro hfun
  cases h with | intro q0 hq0 =>
  cases hq0.2 with | intro r hr =>
  subst hr
  cases r with
  | nil =>
    rw [List.append_nil] at hfun
    exact Pos.not_isFunAt_of_isVarAt hq0.1 hfun
  | cons a r' =>
    cases hq0.1 with | intro x hx =>
    cases hfun with | intro f hf =>
    cases hf with | intro args hsub =>
    rw [Term.subterm?_append, hx, Option.bind_some, Term.subterm?] at hsub
    cases hsub

private theorem parStepAt_subst_extract_list {F : Type} {R : TRS F} (sigma : Nat -> Term F) :
    forall (largs ts : List (Term F)) (Ps : List (List Pos)),
      NoDup (Term.varsList largs) ->
      largs.length = ts.length -> largs.length = Ps.length ->
      (forall i (h1 : i < largs.length) (h2 : i < ts.length) (_h3 : i < Ps.length),
        exists tau_i : Nat -> Term F,
          ts[i] = largs[i].subst tau_i /\
          forall x, Membership.mem largs[i].vars x -> ParStep R (sigma x) (tau_i x)) ->
      exists tau : Nat -> Term F,
        ts = largs.map (Term.subst tau) /\
        forall x, Membership.mem (Term.varsList largs) x -> ParStep R (sigma x) (tau x)
  | [], [], [], _, _, _, _ =>
    Exists.intro sigma (And.intro rfl (fun _ hx => False.elim (List.not_mem_nil hx)))
  | [], _ :: _, _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _ => by simp at h1
  | _ :: _, _, [], _, _, h2, _ => by simp at h2
  | a :: as, b :: bs, _ :: ps, hnd, h1, h2, hex => by
    simp only [Term.varsList] at hnd
    have ha_0 := hex 0 (by simp) (by simp) (by simp)
    cases ha_0 with | intro tau_a htau_a =>
    have hrest := parStepAt_subst_extract_list sigma as bs ps
      (noDup_append_right hnd) (by simp at h1; exact h1) (by simp at h2; exact h2)
      (fun i hi1 hi2 hi3 => hex (i + 1) (by simp; omega) (by simp; omega) (by simp; omega))
    cases hrest with | intro tau_as htau_as =>
    open Classical in
    let tau : Nat -> Term F := fun x => if decide (Membership.mem a.vars x) then tau_a x else tau_as x
    have hdisj := noDup_append_disjoint hnd
    have ha_eq : b = a.subst tau := by
      simp only [List.getElem_cons_zero] at htau_a
      rw [htau_a.1]
      exact Term.subst_eq_of_agree (fun x hx => by simp [tau, hx])
    have has_eq : bs = as.map (Term.subst tau) := by
      rw [htau_as.1]
      refine List.map_congr_left fun c hc => ?_
      refine Term.subst_eq_of_agree (fun x hx => ?_)
      have hxin : Membership.mem (Term.varsList as) x := by
        rw [Term.varsList_eq_flatMap]
        exact List.mem_flatMap.mpr (Exists.intro c (And.intro hc hx))
      have hna : Not (Membership.mem a.vars x) := fun hxa => hdisj x hxa hxin
      simp [tau, hna]
    refine Exists.intro tau (And.intro (by simp [ha_eq, has_eq]) ?_)
    intro x hx
    rcases List.mem_append.mp hx with hxa | hxas
    . simpa [tau, hxa] using htau_a.2 x hxa
    . have hna : Not (Membership.mem a.vars x) := fun ha => hdisj x ha hxas
      simpa [tau, hna] using htau_as.2 x hxas

private theorem isLinear_getElem_of_varsList {F : Type} :
    forall (largs : List (Term F)), NoDup (Term.varsList largs) ->
      forall (i : Nat) (hi : i < largs.length), largs[i].isLinear
  | [], _, _, hi => by simp at hi
  | a :: as, hnd, 0, _ => noDup_append_left hnd
  | _ :: as, hnd, i + 1, hi =>
    isLinear_getElem_of_varsList as (noDup_append_right hnd) i (by simp at hi; omega)

/-- Extracting a pointwise parallel substitution `tau` from `ParStepAt R (l.subst sigma) Q t`
when `l` is linear and `Q` avoids all function positions of `l`. -/
theorem parStepAt_subst_extract {F : Type} {R : TRS F} :
    forall (l : Term F), l.isLinear ->
      forall {sigma : Nat -> Term F} {Q : List Pos} {t : Term F},
        ParStepAt R (l.subst sigma) Q t ->
        (forall q, Membership.mem Q q -> Not (Pos.IsFunAt l q)) ->
        exists tau : Nat -> Term F,
          t = l.subst tau /\
          forall x, Membership.mem l.vars x -> ParStep R (sigma x) (tau x) := by
  intro l
  refine Term.ind (P := fun l => l.isLinear ->
      forall {sigma : Nat -> Term F} {Q : List Pos} {t : Term F},
        ParStepAt R (l.subst sigma) Q t ->
        (forall q, Membership.mem Q q -> Not (Pos.IsFunAt l q)) ->
        exists tau : Nat -> Term F,
          t = l.subst tau /\
          forall x, Membership.mem l.vars x -> ParStep R (sigma x) (tau x))
    (fun x _ sigma Q t hQ _ => by
      open Classical in
      let tau : Nat -> Term F := fun y => if decide (y = x) then t else sigma y
      refine Exists.intro tau (And.intro (by simp [Term.subst, tau]) ?_)
      intro y hy
      simp only [Term.vars, List.mem_singleton] at hy
      subst hy
      have htau_y : tau y = t := by simp [tau]
      rw [htau_y]
      exact Exists.intro Q hQ)
    (fun f largs ih hlin sigma Q t hQ hnfun => by
      rw [Term.subst_app] at hQ
      generalize hss_eq : largs.map (Term.subst sigma) = ss at hQ
      generalize hlhs_eq : Term.app f ss = lhsTerm at hQ
      cases hQ with
      | refl _ =>
        rw [<- hlhs_eq, <- hss_eq, <- Term.subst_app]
        exact Exists.intro sigma (And.intro rfl (fun x _ => parStep_refl (sigma x)))
      | rule _ _ =>
        exact False.elim (hnfun [] (List.mem_cons_self ..) (Exists.intro f (Exists.intro largs rfl)))
      | @app f' ss' ts Ps hlen1 hlen2 hargs =>
        cases Term.app.inj hlhs_eq with | intro hf hss' =>
        subst hf; subst hss'
        have hlin_list : NoDup (Term.varsList largs) := hlin
        have hl1 : largs.length = ts.length := by rw [<- List.length_map (Term.subst sigma), hss_eq]; exact hlen1
        have hl2 : largs.length = Ps.length := by rw [<- List.length_map (Term.subst sigma), hss_eq]; exact hlen2
        have hex : forall i (h1 : i < largs.length) (h2 : i < ts.length) (h3 : i < Ps.length),
            exists tau_i : Nat -> Term F,
              ts[i] = largs[i].subst tau_i /\
              forall x, Membership.mem largs[i].vars x -> ParStep R (sigma x) (tau_i x) := by
          intro i hi1 hi2 hi3
          have hlin_i : largs[i].isLinear := isLinear_getElem_of_varsList largs hlin_list i hi1
          have hi_ss : i < (largs.map (Term.subst sigma)).length := by simp; exact hi1
          have hpar_i : ParStepAt R (largs[i].subst sigma) Ps[i] ts[i] := by
            have h := hargs i (by rw [<- hss_eq]; exact hi_ss) hi2 hi3
            simp only [<- hss_eq, List.getElem_map] at h
            exact h
          have hnfun_i : forall q, Membership.mem Ps[i] q -> Not (Pos.IsFunAt largs[i] q) := by
            intro q hq hfun_q
            have hmemQ : Membership.mem (flattenPosArgs 0 Ps) (i :: q) :=
              (mem_flattenPosArgs_iff 0 Ps (i :: q)).mpr
                (Exists.intro i (Exists.intro Ps[i] (And.intro (Nat.zero_le i)
                  (And.intro (by simp [List.getElem?_eq_getElem hi3]) (Exists.intro q (And.intro hq rfl))))))
            apply hnfun (i :: q) hmemQ
            cases hfun_q with | intro g hg =>
            cases hg with | intro gargs hgsub =>
            exact Exists.intro g (Exists.intro gargs
              (by simp [Term.subterm?, List.getElem?_eq_getElem hi1, hgsub]))
          exact ih largs[i] (List.getElem_mem hi1) hlin_i hpar_i hnfun_i
        cases parStepAt_subst_extract_list sigma largs ts Ps hlin_list hl1 hl2 hex with | intro tau htau =>
        refine Exists.intro tau (And.intro ?_ htau.2)
        rw [Term.subst_app, <- htau.1])
    l

private theorem parStepAt_rev_subst_instance_list {F : Type} (tau : Nat -> Term F) :
    forall (largs ss : List (Term F)),
      NoDup (Term.varsList largs) ->
      ss.length = largs.length ->
      (forall i (h1 : i < ss.length) (h2 : i < largs.length),
        exists sigma_i : Nat -> Term F, ss[i] = largs[i].subst sigma_i) ->
      exists sigma : Nat -> Term F, ss = largs.map (Term.subst sigma)
  | [], [], _, _, _ => Exists.intro tau rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: as, s :: ss, hnd, hlen, hex => by
    simp only [Term.varsList] at hnd
    cases hex 0 (by simp) (by simp) with | intro sig_a hsig_a =>
    have hrest := parStepAt_rev_subst_instance_list tau as ss (noDup_append_right hnd)
      (by simp at hlen; exact hlen) (fun i hi1 hi2 => hex (i + 1) (by simp; omega) (by simp; omega))
    cases hrest with | intro sig_as hsig_as =>
    open Classical in
    let sigma : Nat -> Term F := fun x => if decide (Membership.mem a.vars x) then sig_a x else sig_as x
    have hdisj := noDup_append_disjoint hnd
    have ha_eq : s = a.subst sigma := by
      simp only [List.getElem_cons_zero] at hsig_a
      rw [hsig_a]
      exact Term.subst_eq_of_agree (fun x hx => by simp [sigma, hx])
    have has_eq : ss = as.map (Term.subst sigma) := by
      rw [hsig_as]
      refine List.map_congr_left fun c hc => ?_
      refine Term.subst_eq_of_agree (fun x hx => ?_)
      have hxin : Membership.mem (Term.varsList as) x := by
        rw [Term.varsList_eq_flatMap]
        exact List.mem_flatMap.mpr (Exists.intro c (And.intro hc hx))
      have hna : Not (Membership.mem a.vars x) := fun hxa => hdisj x hxa hxin
      simp [sigma, hna]
    exact Exists.intro sigma (by simp [ha_eq, has_eq])

/-- Reverse matching: if `ParStepAt R s Q (l.subst tau)` with linear `l` and `Q` avoiding
`Pos_F(l)`, then `s` is already an instance `l.subst sigma`. -/
theorem parStepAt_rev_subst_instance {F : Type} {R : TRS F} :
    forall (l : Term F), l.isLinear ->
      forall {tau : Nat -> Term F} {Q : List Pos} {s : Term F},
        ParStepAt R s Q (l.subst tau) ->
        (forall q, Membership.mem Q q -> Not (Pos.IsFunAt l q)) ->
        exists sigma : Nat -> Term F, s = l.subst sigma := by
  intro l
  refine Term.ind (P := fun l => l.isLinear ->
      forall {tau : Nat -> Term F} {Q : List Pos} {s : Term F},
        ParStepAt R s Q (l.subst tau) ->
        (forall q, Membership.mem Q q -> Not (Pos.IsFunAt l q)) ->
        exists sigma : Nat -> Term F, s = l.subst sigma)
    (fun x _ tau Q s _ _ => by
      open Classical in
      let sigma : Nat -> Term F := fun y => if decide (y = x) then s else tau y
      exact Exists.intro sigma (by simp [Term.subst, sigma]))
    (fun f largs ih hlin tau Q s hQ hnfun => by
      rw [Term.subst_app] at hQ
      generalize hts_eq : largs.map (Term.subst tau) = ts at hQ
      generalize hrhs_eq : Term.app f ts = rhsTerm at hQ
      cases hQ with
      | refl _ =>
        rw [<- hrhs_eq, <- hts_eq, <- Term.subst_app]
        exact Exists.intro tau rfl
      | rule _ _ =>
        exact False.elim (hnfun [] (List.mem_cons_self ..) (Exists.intro f (Exists.intro largs rfl)))
      | @app f' ss ts' Ps hlen1 hlen2 hargs =>
        cases Term.app.inj hrhs_eq with | intro hf hts' =>
        subst hf; subst hts'
        have hlin_list : NoDup (Term.varsList largs) := hlin
        have hl1 : ss.length = largs.length := by rw [hlen1, <- hts_eq, List.length_map]
        have hl2 : ss.length = Ps.length := hlen2
        have hex : forall i (h1 : i < ss.length) (h2 : i < largs.length),
            exists sigma_i : Nat -> Term F, ss[i] = largs[i].subst sigma_i := by
          intro i hi1 hi2
          have hlin_i : largs[i].isLinear := isLinear_getElem_of_varsList largs hlin_list i hi2
          have hi_ts : i < ts.length := by rw [<- hlen1]; exact hi1
          have hi_ps : i < Ps.length := by rw [<- hl2]; exact hi1
          have hpar_i : ParStepAt R ss[i] Ps[i] (largs[i].subst tau) := by
            have h := hargs i hi1 hi_ts hi_ps
            simp only [<- hts_eq, List.getElem_map] at h
            exact h
          have hnfun_i : forall q, Membership.mem Ps[i] q -> Not (Pos.IsFunAt largs[i] q) := by
            intro q hq hfun_q
            have hmemQ : Membership.mem (flattenPosArgs 0 Ps) (i :: q) :=
              (mem_flattenPosArgs_iff 0 Ps (i :: q)).mpr
                (Exists.intro i (Exists.intro Ps[i] (And.intro (Nat.zero_le i)
                  (And.intro (by simp [List.getElem?_eq_getElem hi_ps]) (Exists.intro q (And.intro hq rfl))))))
            apply hnfun (i :: q) hmemQ
            cases hfun_q with | intro g hg =>
            cases hg with | intro gargs hgsub =>
            exact Exists.intro g (Exists.intro gargs
              (by simp [Term.subterm?, List.getElem?_eq_getElem hi2, hgsub]))
          exact ih largs[i] (List.getElem_mem hi2) hlin_i hpar_i hnfun_i
        cases parStepAt_rev_subst_instance_list tau largs ss hlin_list hl1 hex with | intro sigma hsig =>
        exact Exists.intro sigma (by rw [Term.subst_app, hsig]))
    l

/-- If `ParStepAt R s Q t` contracts no position overlapping `p` and no ancestor of `p`, then
any redex at `p` in `s` survives at `p` in `t`. -/
theorem parStepAt_preserves_isRedexAt {F : Type} {R : TRS F} (htrs : IsTRS R) (hlin : IsLeftLinear R) :
    forall (p : Pos) {s t : Term F} {Q : List Pos},
      ParStepAt R s Q t -> IsRedexAt R s p ->
      (forall q, Membership.mem Q q -> Pos.Parallel p q \/ (Pos.StrictPrefix p q /\ Not (Overlaps R s p q))) ->
      IsRedexAt R t p
  | [], s, t, Q, hQ, hred, hcond => by
    cases hred with | intro rl hrl =>
    cases hrl.2 with | intro sigma hsig =>
    simp only [Term.subterm?, Option.some.injEq] at hsig
    subst hsig
    have hnfun : forall q, Membership.mem Q q -> Not (Pos.IsFunAt rl.lhs q) := by
      intro q hq hfun
      rcases hcond q hq with hpar | hnov_pair
      . exact hpar.1 (Exists.intro q rfl)
      . exact hnov_pair.2 (Exists.intro rl (And.intro hrl.1 (Exists.intro q (Exists.intro sigma
          (And.intro hfun (And.intro rfl rfl))))))
    cases parStepAt_subst_extract rl.lhs (hlin rl hrl.1) hQ hnfun with | intro tau htau =>
    exact Exists.intro rl (And.intro hrl.1 (Exists.intro tau (by simp [Term.subterm?, htau.1])))
  | i :: p', s, t, Q, hQ, hred, hcond => by
    cases hQ with
    | refl _ => exact hred
    | rule _ _ =>
      rcases hcond [] (List.mem_cons_self ..) with hpar | hsp_pair
      . exact False.elim (hpar.2 (Exists.intro (i :: p') rfl))
      . cases hsp_pair.1 with | intro _ hk => cases hk with | intro _ h1 => cases h1
    | @app f ss ts Ps hlen1 hlen2 hargs =>
      cases isRedexAt_app_cons_iff.mp hred with | intro a ha =>
      have hi_ss : i < ss.length := lt_of_getElem?_eq_some ha.1
      have hi_ts : i < ts.length := by omega
      have hi_ps : i < Ps.length := by omega
      have ha_eq : ss[i] = a := Option.some.inj ((List.getElem?_eq_getElem hi_ss).symm.trans ha.1)
      have hcond_i : forall q', Membership.mem Ps[i] q' ->
          Pos.Parallel p' q' \/ (Pos.StrictPrefix p' q' /\ Not (Overlaps R a p' q')) := by
        intro q' hq'
        have hmemQ : Membership.mem (flattenPosArgs 0 Ps) (i :: q') :=
          (mem_flattenPosArgs_iff 0 Ps (i :: q')).mpr
            (Exists.intro i (Exists.intro Ps[i] (And.intro (Nat.zero_le i)
              (And.intro (by simp [List.getElem?_eq_getElem hi_ps]) (Exists.intro q' (And.intro hq' rfl))))))
        rcases hcond (i :: q') hmemQ with hpar | hsp_pair
        . exact Or.inl (And.intro
            (fun h_ex => by
              cases h_ex with | intro r hr =>
              exact hpar.1 (Exists.intro r (by simp [hr])))
            (fun h_ex => by
              cases h_ex with | intro r hr =>
              exact hpar.2 (Exists.intro r (by simp [hr]))))
        . refine Or.inr (And.intro ?_ (fun hov => hsp_pair.2 (overlaps_app_cons_of ha.1 hov)))
          cases hsp_pair.1 with | intro k hk =>
          cases hk with | intro r hkr =>
          simp only [List.cons_append, List.cons.injEq] at hkr
          exact Exists.intro k (Exists.intro r hkr.2)
      have hred_i := parStepAt_preserves_isRedexAt htrs hlin p'
        (s := ss[i]) (t := ts[i]) (Q := Ps[i])
        (hargs i hi_ss hi_ts hi_ps) (by rw [ha_eq]; exact ha.2)
        (by rw [ha_eq]; exact hcond_i)
      exact isRedexAt_app_cons_iff.mpr (Exists.intro ts[i]
        (And.intro (List.getElem?_eq_getElem hi_ts) hred_i))

private def posListWeight : List Pos -> Nat
  | [] => 0
  | q :: qs => q.length + posListWeight qs

private theorem posListWeight_append (xs ys : List Pos) :
    posListWeight (xs ++ ys) = posListWeight xs + posListWeight ys := by
  induction xs with
  | nil => simp [posListWeight]
  | cons x xs ih => simp [posListWeight, ih, Nat.add_assoc]

private theorem posListWeight_map_cons (i : Nat) (ps : List Pos) :
    posListWeight (ps.map (i :: .)) = ps.length + posListWeight ps := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, posListWeight, List.length_cons, ih]
    omega

private theorem posListWeight_flattenPosArgs_le :
    forall (idx : Nat) (Ps : List (List Pos)) (j : Nat) (hj : j < Ps.length),
      posListWeight Ps[j] + Ps[j].length <= posListWeight (flattenPosArgs idx Ps)
  | _, [], _, hj => by simp at hj
  | idx, ps :: _, 0, _ => by
    simp only [flattenPosArgs, posListWeight_append, posListWeight_map_cons, List.getElem_cons_zero]
    omega
  | idx, ps :: rest, j + 1, hj => by
    simp only [flattenPosArgs, posListWeight_append, List.getElem_cons_succ]
    have ih := posListWeight_flattenPosArgs_le (idx + 1) rest j (by simp at hj; omega)
    omega

private theorem posListWeight_flattenPosArgs_pos :
    forall (idx : Nat) (Ps : List (List Pos)),
      Ne (flattenPosArgs idx Ps) [] -> 1 <= posListWeight (flattenPosArgs idx Ps)
  | _, [], hne => False.elim (hne rfl)
  | idx, ps :: rest, hne => by
    simp only [flattenPosArgs, posListWeight_append, posListWeight_map_cons]
    cases ps with
    | nil =>
      have hne' : Ne (flattenPosArgs (idx + 1) rest) [] := by
        intro he
        apply hne
        simp [flattenPosArgs, he]
      have ih := posListWeight_flattenPosArgs_pos (idx + 1) rest hne'
      simp only [List.length_nil, posListWeight, Nat.zero_add]
      exact ih
    | cons _ _ =>
      simp only [List.length_cons, posListWeight]
      omega

private theorem posListWeight_sub_lt_flatten {Ps : List (List Pos)} {j : Nat} (hj : j < Ps.length)
    (hne : Ne (flattenPosArgs 0 Ps) []) :
    posListWeight Ps[j] < posListWeight (flattenPosArgs 0 Ps) := by
  have hle := posListWeight_flattenPosArgs_le 0 Ps j hj
  have hpos := posListWeight_flattenPosArgs_pos 0 Ps hne
  cases hps : Ps[j] with
  | nil => simp [posListWeight]; exact hpos
  | cons _ _ =>
    rw [hps] at hle
    simp only [List.length_cons] at hle
    omega

private theorem parStepAt_app_patch {F : Type} {R : TRS F} (f : F)
    (j : Nat) (ss ts : List (Term F)) (Ps : List (List Pos)) (uj vj : Term F) (Pj : List Pos)
    (h1 : ss.length = ts.length) (h2 : ss.length = Ps.length) (hj : j < ss.length)
    (hleft : forall i (hi1 : i < ss.length) (hi2 : i < ts.length), i < j -> ss[i] = ts[i])
    (hmid : ParStepAt R uj Pj vj)
    (hright : forall i (hi1 : i < ss.length) (hi2 : i < ts.length) (hi3 : i < Ps.length),
      j < i -> ParStepAt R ss[i] Ps[i] ts[i]) :
    ParStep R (.app f (ss.set j uj)) (.app f (ts.set j vj)) := by
  have hex : forall i (hi1 : i < (ss.set j uj).length) (hi2 : i < (ts.set j vj).length),
      exists Pi : List Pos, ParStepAt R (ss.set j uj)[i] Pi (ts.set j vj)[i] := by
    intro i hi1 hi2
    by_cases hij : i = j
    . subst hij
      simp only [List.getElem_set_self]
      exact Exists.intro Pj hmid
    . simp only [List.getElem_set_ne (Ne.symm hij)]
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      . rw [hleft i (by simp at hi1; exact hi1) (by simp at hi2; exact hi2) hlt]
        exact Exists.intro [] (ParStepAt.refl _)
      . have hi_ss : i < ss.length := by simp at hi1; exact hi1
        exact Exists.intro Ps[i] (hright i hi_ss (by omega) (by omega) hgt)
  have hlist : forall (xs ys : List (Term F)), xs.length = ys.length ->
      (forall i (h1 : i < xs.length) (h2 : i < ys.length), exists Pi, ParStepAt R xs[i] Pi ys[i]) ->
      exists Ps' : List (List Pos), xs.length = Ps'.length /\
        forall i (h1 : i < xs.length) (h2 : i < ys.length) (h3 : i < Ps'.length),
          ParStepAt R xs[i] Ps'[i] ys[i] := by
    intro xs ys hlen hpw
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact Exists.intro [] (And.intro rfl (fun _ h _ _ => False.elim (Nat.not_lt_zero _ h)))
      | cons _ _ => simp at hlen
    | cons a as ih =>
      cases ys with
      | nil => simp at hlen
      | cons b bs =>
        cases hpw 0 (by simp) (by simp) with | intro P0 hP0 =>
        cases ih bs (by simp at hlen; exact hlen)
          (fun i hi1 hi2 => hpw (i + 1) (by simp; omega) (by simp; omega)) with | intro Ps' hPs' =>
        refine Exists.intro (P0 :: Ps') (And.intro (by simp [hPs'.1]) ?_)
        intro i hi1 hi2 hi3
        cases i with
        | zero => exact hP0
        | succ k =>
          exact hPs'.2 k (by simp at hi1; exact hi1) (by simp at hi2; exact hi2)
            (by simp at hi3; exact hi3)
  cases hlist (ss.set j uj) (ts.set j vj) (by simp [h1]) hex with | intro Ps' hPs' =>
  exact Exists.intro (flattenPosArgs 0 Ps') (ParStepAt.app f (by simp [h1]) hPs'.1 hPs'.2)

private theorem lemma19_core_aux {F : Type} {R : TRS F} (hwo : IsWeaklyOrthogonal R)
    (P : Term F -> Prop)
    (hchild : forall {f : F} {ss : List (Term F)} {j : Nat} {pj : Pos} {sj : Term F},
      P (.app f ss) -> IsLoPos R (.app f ss) (j :: pj) -> ss[j]? = some sj -> P sj)
    (hbelow : forall {s t : Term F} {Q : List Pos} {rl : Rule F} {tau : Nat -> Term F} {p' : Pos},
      P s -> ParStepAt R s Q t -> t = rl.lhs.subst tau -> Membership.mem R rl ->
      IsRedexAt R t p' -> Pos.Below rl.lhs p' ->
      (forall q, Membership.mem Q q -> Pos.LtLO p' q) ->
      forall q, Membership.mem Q q -> Pos.Below rl.lhs q) :
    forall (n : Nat) {s t u : Term F} {Q : List Pos} {p : Pos},
      posListWeight Q <= n -> P s -> NonLoParStepAt R s Q t -> LoStepAt R s p u ->
      CompRel (ParStep R) (fun x y => LoStep R y x) u t
  | n, s, t, u, Q, p, hwt, hPs, hQ, hp => by
    by_cases hQ_nil : Q = []
    . have hst : s = t := parStepAt_empty_eq hQ.1 hQ_nil
      rw [<- hst]
      exact Exists.intro u (And.intro (parStep_refl u) (Exists.intro p hp))
    . have hno_root : Not (Membership.mem Q []) := by
        intro hmem0
        cases p with
        | nil => exact hQ.2 [] [] hp.1 hmem0 (overlaps_self hwo.1 hp.1.1)
        | cons j pj =>
          have hle := hp.1.2 [] (parStepAt_isRedexAt hQ.1 [] hmem0)
          rcases hle with heq | hlt
          . cases heq
          . cases hlt
      cases hQ with | intro hQ_par hQ_nlo =>
      cases hQ_par with
      | refl _ => exact False.elim (hQ_nil rfl)
      | rule _ _ => exact False.elim (hno_root (List.mem_cons_self ..))
      | @app f ss ts Ps hlen1 hlen2 hargs =>
        have hQ_par_orig : ParStepAt R (.app f ss) (flattenPosArgs 0 Ps) (.app f ts) :=
          ParStepAt.app f hlen1 hlen2 hargs
        cases p with
        | nil =>
          cases hp.2 with | intro rl hrl =>
          cases hrl.2 with | intro sigma hsig =>
          simp only [Term.subterm?, Option.some.injEq] at hsig
          have hs_eq : Term.app f ss = rl.lhs.subst sigma := hsig.1
          have hu_eq : u = rl.rhs.subst sigma := by rw [hsig.2, Term.replace]
          have hQ_par' : ParStepAt R (rl.lhs.subst sigma) (flattenPosArgs 0 Ps) (.app f ts) := by
            rw [<- hs_eq]; exact hQ_par_orig
          have hnfun : forall q, Membership.mem (flattenPosArgs 0 Ps) q -> Not (Pos.IsFunAt rl.lhs q) := by
            intro q hq hfun
            apply hQ_nlo [] q hp.1 hq
            exact Exists.intro rl (And.intro hrl.1 (Exists.intro q (Exists.intro sigma
              (And.intro hfun (And.intro (by simp [Term.subterm?, hs_eq]) rfl)))))
          cases parStepAt_subst_extract rl.lhs (hwo.2.1 rl hrl.1) hQ_par' hnfun with | intro tau htau =>
          have hrhs_par : ParStep R (rl.rhs.subst sigma) (rl.rhs.subst tau) :=
            parStep_subst rl.rhs (fun x hx => htau.2 x ((hwo.1 rl hrl.1).2 x hx))
          let v := rl.rhs.subst tau
          have hlo_tv : LoStep R (.app f ts) v := by
            refine Exists.intro [] (And.intro (And.intro ?_ ?_) ?_)
            . exact Exists.intro rl (And.intro hrl.1 (Exists.intro tau (by simp [Term.subterm?, htau.1])))
            . intro q _
              cases q with
              | nil => exact Or.inl rfl
              | cons _ _ => exact Or.inr (Pos.LtLO.nil_lt (fun e => by cases e))
            . exact Exists.intro rl (And.intro hrl.1 (Exists.intro tau
                (by simp [Term.subterm?, Term.replace, htau.1, v])))
          rw [hu_eq]
          exact Exists.intro v (And.intro hrhs_par hlo_tv)
        | cons j pj =>
          cases stepAt_app_cons_iff.mp hp.2 with | intro sj hsj =>
          cases hsj with | intro uj huj =>
          have hj_ss : j < ss.length := lt_of_getElem?_eq_some huj.1
          have hj_ts : j < ts.length := by omega
          have hj_ps : j < Ps.length := by omega
          have hsj_eq : ss[j] = sj := Option.some.inj ((List.getElem?_eq_getElem hj_ss).symm.trans huj.1)
          have hlo_sj : LoStepAt R sj pj uj := by
            refine And.intro (And.intro huj.2.1.isRedexAt ?_) huj.2.1
            intro q' hq'
            have hred_j : IsRedexAt R (.app f ss) (j :: q') :=
              isRedexAt_app_cons_iff.mpr (Exists.intro sj (And.intro huj.1 hq'))
            rcases hp.1.2 (j :: q') hred_j with heq | hlt
            . rw [(List.cons.inj heq).2]; exact Pos.leLO_refl q'
            . exact Or.inr ((Pos.ltLO_cons_iff j pj q').mp hlt)
          have hnonlo_sj : NonLoParStepAt R sj Ps[j] ts[j] := by
            refine And.intro (by rw [<- hsj_eq]; exact hargs j hj_ss hj_ts hj_ps) ?_
            intro psub qsub hpsub hqsub hov
            have hpeq : psub = pj := isLoPos_unique hpsub hlo_sj.1
            subst psub
            have hmemQ : Membership.mem (flattenPosArgs 0 Ps) (j :: qsub) :=
              (mem_flattenPosArgs_iff 0 Ps (j :: qsub)).mpr
                (Exists.intro j (Exists.intro Ps[j] (And.intro (Nat.zero_le j)
                  (And.intro (by simp [List.getElem?_eq_getElem hj_ps]) (Exists.intro qsub (And.intro hqsub rfl))))))
            exact hQ_nlo (j :: pj) (j :: qsub) hp.1 hmemQ (overlaps_app_cons_of huj.1 hov)
          have hPsj : P sj := hchild hPs hp.1 huj.1
          have hwt_lt : posListWeight Ps[j] < posListWeight (flattenPosArgs 0 Ps) :=
            posListWeight_sub_lt_flatten hj_ps hQ_nil
          have hn_succ : exists m, n = m + 1 /\ posListWeight Ps[j] <= m := by
            have hpos := posListWeight_flattenPosArgs_pos 0 Ps hQ_nil
            cases n with
            | zero => omega
            | succ m => exact Exists.intro m (And.intro rfl (by omega))
          cases hn_succ with | intro m hm =>
          cases hm with | intro hn_eq hm_le =>
          subst hn_eq
          cases lemma19_core_aux hwo P hchild hbelow m hm_le hPsj hnonlo_sj hlo_sj with | intro vj hvj =>
          cases hvj.2 with | intro pj' hpj' =>
          have hleft_eq : forall i (hi1 : i < ss.length) (hi2 : i < ts.length), i < j -> ss[i] = ts[i] := by
            intro i hi1 hi2 hij
            have hi_ps : i < Ps.length := by omega
            have hPi_nil : Ps[i] = [] := by
              cases hpi : Ps[i] with
              | nil => rfl
              | cons q0 _ =>
                exfalso
                have hmemQ : Membership.mem (flattenPosArgs 0 Ps) (i :: q0) :=
                  (mem_flattenPosArgs_iff 0 Ps (i :: q0)).mpr
                    (Exists.intro i (Exists.intro Ps[i] (And.intro (Nat.zero_le i)
                      (And.intro (by simp [List.getElem?_eq_getElem hi_ps])
                        (Exists.intro q0 (And.intro (by rw [hpi]; exact List.mem_cons_self ..) rfl))))))
                have hred_i := parStepAt_isRedexAt hQ_par_orig (i :: q0) hmemQ
                have hlt_ij : Pos.LtLO (i :: q0) (j :: pj) := Pos.LtLO.head_lt q0 pj hij
                exact Pos.ltLO_irrefl _ (Pos.ltLO_of_leLO_of_ltLO (hp.1.2 (i :: q0) hred_i) hlt_ij)
            exact parStepAt_empty_eq (hargs i hi1 hi2 hi_ps) hPi_nil
          cases hvj.1 with | intro Pj hPj =>
          let v := Term.app f (ts.set j vj)
          have hpar_uv : ParStep R u v := by
            rw [huj.2.2]
            exact parStepAt_app_patch f j ss ts Ps uj vj Pj hlen1 hlen2 hj_ss
              hleft_eq hPj (fun i hi1 hi2 hi3 _ => hargs i hi1 hi2 hi3)
          have hstep_tv : StepAt R (.app f ts) (j :: pj') v :=
            stepAt_app_cons_iff.mpr (Exists.intro ts[j] (Exists.intro vj
              (And.intro (List.getElem?_eq_getElem hj_ts) (And.intro hpj'.2 rfl))))
          have hlo_tv : LoStep R (.app f ts) v := by
            cases exists_isLoPos_of_isRedexAt (Exists.intro (j :: pj') hstep_tv.isRedexAt) with | intro plo hplo =>
            by_cases hpeq : plo = j :: pj'
            . rw [hpeq] at hplo
              exact Exists.intro (j :: pj') (And.intro hplo hstep_tv)
            . have hplo_lt : Pos.LtLO plo (j :: pj') := by
                rcases hplo.2 (j :: pj') hstep_tv.isRedexAt with heq | hlt
                . exact False.elim (hpeq heq)
                . exact hlt
              have hplo_nil : plo = [] := by
                cases plo with
                | nil => rfl
                | cons i q' =>
                  exfalso
                  rcases Nat.lt_trichotomy i j with hij | hij_eq | hij
                  . have hred_i : IsRedexAt R (.app f ss) (i :: q') := by
                      cases isRedexAt_app_cons_iff.mp hplo.1 with | intro ti hti =>
                      have hi_ts : i < ts.length := lt_of_getElem?_eq_some hti.1
                      have hi_ss : i < ss.length := by omega
                      have htieq : ts[i] = ti := Option.some.inj ((List.getElem?_eq_getElem hi_ts).symm.trans hti.1)
                      have hsi : ss[i] = ti := (hleft_eq i hi_ss hi_ts hij).trans htieq
                      exact isRedexAt_app_cons_iff.mpr (Exists.intro ti
                        (And.intro (by simp [List.getElem?_eq_getElem hi_ss, hsi]) hti.2))
                    have hlt_ij : Pos.LtLO (i :: q') (j :: pj) := Pos.LtLO.head_lt q' pj hij
                    exact Pos.ltLO_irrefl _ (Pos.ltLO_of_leLO_of_ltLO (hp.1.2 (i :: q') hred_i) hlt_ij)
                  . subst i
                    cases isRedexAt_app_cons_iff.mp hplo.1 with | intro tj htj =>
                    have htjeq : ts[j] = tj := Option.some.inj ((List.getElem?_eq_getElem hj_ts).symm.trans htj.1)
                    rw [<- htjeq] at htj
                    have hle_j := hpj'.1.2 q' htj.2
                    rcases hle_j with rfl | hlt_j
                    . exact Pos.ltLO_irrefl _ hplo_lt
                    . exact Pos.ltLO_asymm hplo_lt ((Pos.ltLO_cons_iff j pj' q').mpr hlt_j)
                  . exact Pos.ltLO_asymm hplo_lt (Pos.LtLO.head_lt pj' q' hij)
              subst hplo_nil
              cases hplo.1 with | intro rl hrl =>
              cases hrl.2 with | intro tau htau =>
              simp only [Term.subterm?, Option.some.injEq] at htau
              by_cases hbel : Pos.Below rl.lhs (j :: pj')
              . exfalso
                have hred_pj : IsRedexAt R ts[j] pj := by
                  refine parStepAt_preserves_isRedexAt hwo.1 hwo.2.1 pj
                    (s := ss[j]) (t := ts[j]) (Q := Ps[j])
                    (hargs j hj_ss hj_ts hj_ps) (by rw [hsj_eq]; exact hlo_sj.1.1) ?_
                  intro q' hq'
                  have hred_q' := parStepAt_isRedexAt (hargs j hj_ss hj_ts hj_ps) q' hq'
                  have hne_q' : Ne q' pj := fun he => by
                    rw [he] at hq'
                    exact hnonlo_sj.2 pj pj hlo_sj.1 hq' (overlaps_self hwo.1 hlo_sj.1.1)
                  have hlt_q' : Pos.LtLO pj q' := by
                    rcases hlo_sj.1.2 q' (by rw [<- hsj_eq]; exact hred_q') with he | hlt
                    . exact False.elim (hne_q' he.symm)
                    . exact hlt
                  rcases (Pos.ltLO_iff_ltLeft_or_strictPrefix pj q').mp hlt_q' with hl | hsp
                  . exact Or.inl ((Pos.ltLeft_iff_parallel_or pj q').mpr (Or.inl hl))
                  . exact Or.inr (And.intro hsp (by
                      intro hov
                      apply hnonlo_sj.2 pj q' hlo_sj.1 hq'
                      rw [<- hsj_eq]
                      exact hov))
                have hle_pj : Pos.LeLO pj' pj := hpj'.1.2 pj hred_pj
                have hle_p : Pos.LeLO (j :: pj') (j :: pj) := by
                  rcases hle_pj with he | hlt
                  . exact Or.inl (congrArg (j :: .) he)
                  . exact Or.inr ((Pos.ltLO_cons_iff j pj' pj).mpr hlt)
                have hlt_all : forall q, Membership.mem (flattenPosArgs 0 Ps) q -> Pos.LtLO (j :: pj') q := by
                  intro q hq
                  have hred_q := parStepAt_isRedexAt hQ_par_orig q hq
                  have hne_q : Ne q (j :: pj) := fun he => by
                    rw [he] at hq
                    exact hQ_nlo (j :: pj) (j :: pj) hp.1 hq (overlaps_self hwo.1 hp.1.1)
                  have hlt_pq : Pos.LtLO (j :: pj) q := by
                    rcases hp.1.2 q hred_q with he | hlt
                    . exact False.elim (hne_q he.symm)
                    . exact hlt
                  exact Pos.ltLO_of_leLO_of_ltLO hle_p hlt_pq
                have hbel_all : forall q, Membership.mem (flattenPosArgs 0 Ps) q -> Pos.Below rl.lhs q :=
                  hbelow hPs hQ_par_orig htau hrl.1 hstep_tv.isRedexAt hbel hlt_all
                have hnfun_all : forall q, Membership.mem (flattenPosArgs 0 Ps) q -> Not (Pos.IsFunAt rl.lhs q) :=
                  fun q hq => not_isFunAt_of_below (hbel_all q hq)
                have hrev : ParStepAt R (.app f ss) (flattenPosArgs 0 Ps) (rl.lhs.subst tau) := by
                  rw [<- htau]; exact hQ_par_orig
                cases parStepAt_rev_subst_instance rl.lhs (hwo.2.1 rl hrl.1) hrev hnfun_all with | intro sig0 hsig0 =>
                have hred0 : IsRedexAt R (.app f ss) [] :=
                  Exists.intro rl (And.intro hrl.1 (Exists.intro sig0 (by simp [Term.subterm?, hsig0])))
                rcases hp.1.2 [] hred0 with he | hlt
                . cases he
                . cases hlt
              . have hval_tv : Pos.Valid (rl.lhs.subst tau) (j :: pj') := by
                  rw [<- htau]
                  cases hstep_tv.isRedexAt with | intro rl' hrl' =>
                  cases hrl'.2 with | intro sig' hsig' =>
                  simp [Pos.Valid, hsig']
                have hfun_tv : Pos.IsFunAt rl.lhs (j :: pj') :=
                  (Pos.valid_subst_iff hval_tv).resolve_right hbel
                have hov_tv : Overlaps R (.app f ts) [] (j :: pj') :=
                  Exists.intro rl (And.intro hrl.1 (Exists.intro (j :: pj') (Exists.intro tau
                    (And.intro hfun_tv (And.intro (by simp [Term.subterm?, htau]) rfl)))))
                cases hplo.1.exists_stepAt with | intro vroot hvroot =>
                have hveq := lemma11_overlap_eq hwo hvroot hstep_tv hov_tv
                rw [hveq] at hvroot
                exact Exists.intro [] (And.intro hplo hvroot)
          exact Exists.intro v (And.intro hpar_uv hlo_tv)

/-- Parameterized core of **Lemma 19 (`[HM15-E1]` repair)** over an arbitrary term invariant `P`
whose subterms at leftmost-outermost child indices preserve `P` and whose `Pos.Below` order
transports along `<lo` for redexes reachable under `P`. -/
theorem lemma19_core {F : Type} {R : TRS F} (hwo : IsWeaklyOrthogonal R)
    (P : Term F -> Prop)
    (hchild : forall {f : F} {ss : List (Term F)} {j : Nat} {pj : Pos} {sj : Term F},
      P (.app f ss) -> IsLoPos R (.app f ss) (j :: pj) -> ss[j]? = some sj -> P sj)
    (hbelow : forall {s t : Term F} {Q : List Pos} {rl : Rule F} {tau : Nat -> Term F} {p' : Pos},
      P s -> ParStepAt R s Q t -> t = rl.lhs.subst tau -> Membership.mem R rl ->
      IsRedexAt R t p' -> Pos.Below rl.lhs p' ->
      (forall q, Membership.mem Q q -> Pos.LtLO p' q) ->
      forall q, Membership.mem Q q -> Pos.Below rl.lhs q) :
    forall {s t u : Term F}, P s -> NonLoParStep R s t -> LoStep R s u ->
      CompRel (ParStep R) (fun x y => LoStep R y x) u t := by
  intro s t u hPs ht hu
  cases ht with | intro Q hQ =>
  cases hu with | intro p hp =>
  exact lemma19_core_aux hwo P hchild hbelow (posListWeight Q) (Nat.le_refl _) hPs hQ hp

/-- **Repaired Lemma 19 (Hirokawa, Middeldorp, and Moser 2015, p. 214):**
For every left-normal weakly orthogonal TRS `R`, `<-lo- . -~lo||-> <= -||-> . <-lo-`. -/
theorem lemma19_commute {F : Type} {R : TRS F}
    (hwo : IsWeaklyOrthogonal R) (hln : IsLeftNormalTRS R)
    {s t u : Term F} (ht : NonLoParStep R s t) (hu : LoStep R s u) :
    CompRel (ParStep R) (fun x y => LoStep R y x) u t := by
  refine lemma19_core hwo (fun _ => True) (fun _ _ _ => trivial)
    (fun {_ t Q rl tau p'} _ hQ htau hrl hred hbel hlt q hq => ?_) trivial ht hu
  have hp'_val : Pos.Valid (rl.lhs.subst tau) p' := by
    rw [<- htau]
    cases hred with | intro rl' hrl' =>
    cases hrl'.2 with | intro sig' hsig' =>
    simp [Pos.Valid, hsig']
  have hq_val : Pos.Valid (rl.lhs.subst tau) q := by
    rw [<- htau]
    exact parStepAt_preserves_valid hQ q hq
  exact lemma18_below_of_ltLO (hln rl hrl) tau hp'_val hq_val hbel (hlt q hq)

/-! ### `R_K` Refutation of Literal Unrelaxed Lemmas 19 & 21 and Example 20 -/

/-- Signature for the collapsing K-combinator counterexample `R_K = { k(x, y) -> x }`. -/
inductive RKSym : Type where
  | k
  | z
  deriving DecidableEq

/-- The single collapsing rule `k(x, y) -> x`. -/
def rkRule : Rule RKSym :=
  { lhs := .app .k [.var 0, .var 1], rhs := .var 0 }

/-- Left-normal orthogonal TRS `R_K = { k(x, y) -> x }`. -/
def rkTRS : TRS RKSym := [rkRule]

/-- Witness start term `k(k(z, z), z)` refuting literal unrelaxed `Lemma 19` and `Lemma 21`. -/
def rkStart : Term RKSym :=
  .app .k [.app .k [.app .z [], .app .z []], .app .z []]

/-- Witness middle term `k(z, z)`. -/
def rkMid : Term RKSym :=
  .app .k [.app .z [], .app .z []]

/-- `rkTRS` is left-normal. -/
theorem rk_isLeftNormal : IsLeftNormalTRS rkTRS := by
  intro rl hrl p q hp hq hlo
  simp only [rkTRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
  subst hrl
  have hp_cases : p = [0] \/ p = [1] := by
    cases hp with | intro _ h =>
    match p with
    | [] => cases h
    | [0] => exact Or.inl rfl
    | [1] => exact Or.inr rfl
    | [i + 2] => simp [rkRule, Term.subterm?] at h
    | i :: j :: _ =>
      cases i with
      | zero => simp [rkRule, Term.subterm?] at h
      | succ i' => cases i' <;> simp [rkRule, Term.subterm?] at h
  have hq_cases : q = [] \/ q = [0] \/ q = [1] := by
    cases q with
    | nil => exact Or.inl rfl
    | cons j q' =>
      cases q' with
      | nil =>
        cases j with
        | zero => exact Or.inr (Or.inl rfl)
        | succ j' =>
          cases j' with
          | zero => exact Or.inr (Or.inr rfl)
          | succ _ => simp [Pos.Valid, rkRule, Term.subterm?] at hq
      | cons _ _ =>
        cases j with
        | zero => simp [Pos.Valid, rkRule, Term.subterm?] at hq
        | succ j' => cases j' <;> simp [Pos.Valid, rkRule, Term.subterm?] at hq
  rcases hp_cases with rfl | rfl <;> rcases hq_cases with rfl | rfl | rfl
  . cases hlo
  . exact Exists.intro 0 rfl
  . exact Exists.intro 1 rfl
  . cases hlo
  . cases hlo with | head_lt _ _ hlt => omega
  . exact Exists.intro 1 rfl

/-- `rkTRS` is weakly orthogonal (in fact orthogonal). -/
theorem rk_isWeaklyOrthogonal : IsWeaklyOrthogonal rkTRS := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro rl hrl
    simp only [rkTRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
    subst hrl
    refine And.intro rfl fun x hx => ?_
    simp [rkRule, Term.vars, Term.varsList] at hx |-
    exact Or.inl hx
  . intro rl hrl
    simp only [rkTRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
    subst hrl
    exact NoDup.cons (fun h => by simp [Term.vars, Term.varsList] at h) (NoDup.cons List.not_mem_nil NoDup.nil)
  . intro rl1 rl2 h1 h2 p0 s2 hs2 hnv sigma1 sigma2 heq
    simp only [rkTRS, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    subst h1; subst h2
    match p0 with
    | [] =>
      cases hs2
      simp only [rkRule, Term.subst, Term.substList, Term.app.injEq, List.cons.injEq] at heq
      simp [rkRule, Term.replace, Term.subst, heq.2.1]
    | [0] | [1] => simp [rkRule, Term.subterm?] at hs2; subst hs2; cases hnv
    | [i + 2] => simp [rkRule, Term.subterm?] at hs2
    | i :: j :: _ =>
      cases i with
      | zero => simp [rkRule, Term.subterm?] at hs2
      | succ i' => cases i' <;> simp [rkRule, Term.subterm?] at hs2

private theorem rk_loPos_mid : IsLoPos rkTRS rkMid [] := by
  refine And.intro (Exists.intro rkRule (And.intro (List.mem_cons_self ..)
    (Exists.intro (fun _ => .app .z []) rfl))) fun q _ => ?_
  cases q with
  | nil => exact Or.inl rfl
  | cons _ _ => exact Or.inr (Pos.LtLO.nil_lt (fun e => by cases e))

/-- **Refutation of Literal Unrelaxed Lemmas 19 & 21 (`[HM15-E1..E2]`):**
On left-normal orthogonal `rkTRS = { k(x, y) -> x }`, `rkStart -lo-> rkMid` and
`rkStart -~lo||-> rkMid`, yet there is NO `v` with `rkMid -~lo||-> v` and `rkMid -lo-> v`,
and literal `Lemma 21` (`-~lo||-> <= -lo-> . -~lo||-> . <-lo- U =`) fails at `(rkStart, rkMid)`,
while repaired `Lemma 19` (`rkMid -||-> z <-lo- rkMid`) holds. -/
theorem rk_refutes_literal_lem19_lem21 :
    IsLeftNormalTRS rkTRS /\ IsWeaklyOrthogonal rkTRS /\
    LoStep rkTRS rkStart rkMid /\ NonLoParStep rkTRS rkStart rkMid /\
    Not (exists v, NonLoParStep rkTRS rkMid v /\ LoStep rkTRS rkMid v) /\
    Not (rkStart = rkMid \/
      exists u v, LoStep rkTRS rkStart u /\ NonLoParStep rkTRS u v /\ LoStep rkTRS rkMid v) /\
    CompRel (ParStep rkTRS) (fun x y => LoStep rkTRS y x) rkMid rkMid := by
  have hlo_start : LoStep rkTRS rkStart rkMid := by
    let sig : Nat -> Term RKSym := fun i => if i = 0 then rkMid else .app .z []
    refine Exists.intro [] (And.intro (And.intro (Exists.intro rkRule
      (And.intro (List.mem_cons_self ..) (Exists.intro sig rfl))) ?_) ?_)
    . intro q _
      cases q with
      | nil => exact Or.inl rfl
      | cons _ _ => exact Or.inr (Pos.LtLO.nil_lt (fun e => by cases e))
    . exact Exists.intro rkRule (And.intro (List.mem_cons_self ..) (Exists.intro sig (And.intro rfl rfl)))
  have hnlo_start : NonLoParStep rkTRS rkStart rkMid := by
    let ps : List (List Pos) := [[[]], []]
    have hpar : ParStepAt rkTRS rkStart (flattenPosArgs 0 ps) rkMid := by
      refine ParStepAt.app RKSym.k rfl rfl ?_
      intro i hi1 hi2 hi3
      cases i with
      | zero => exact ParStepAt.rule (List.mem_cons_self ..) (fun _ => .app RKSym.z [])
      | succ i' =>
        cases i' with
        | zero => exact ParStepAt.refl _
        | succ _ => simp at hi1; omega
    refine Exists.intro (flattenPosArgs 0 ps) (And.intro hpar ?_)
    intro p q hp hq hov
    have hp0 : p = [] := isLoPos_unique hp (And.intro (Exists.intro rkRule
      (And.intro (List.mem_cons_self ..)
        (Exists.intro (fun i => if i = 0 then rkMid else .app .z []) rfl)))
      (fun r _ => by
        cases r with
        | nil => exact Or.inl rfl
        | cons _ _ => exact Or.inr (Pos.LtLO.nil_lt (fun e => by cases e))))
    subst hp0
    cases hov with | intro rl hrl =>
    cases hrl.2 with | intro p0 hp0 =>
    cases hp0 with | intro sig hsig =>
    have hrl_eq : rl = rkRule := by
      have hm := hrl.1
      simp only [rkTRS, List.mem_cons, List.not_mem_nil, or_false] at hm
      exact hm
    subst hrl_eq
    have hp0_nil : p0 = [] := by
      cases hsig.1 with | intro sym hf =>
      cases hf with | intro args hfun =>
      match p0 with
      | [] => rfl
      | [0] | [1] => simp [rkRule, Term.subterm?] at hfun
      | [i + 2] => simp [rkRule, Term.subterm?] at hfun
      | i :: j :: _ =>
        cases i with
        | zero => simp [rkRule, Term.subterm?] at hfun
        | succ i' => cases i' <;> simp [rkRule, Term.subterm?] at hfun
    rw [hp0_nil, List.append_nil] at hsig
    rw [hsig.2.2] at hq
    simp [ps, flattenPosArgs] at hq
  have hno_v : Not (exists v, NonLoParStep rkTRS rkMid v /\ LoStep rkTRS rkMid v) := by
    intro hex
    cases hex with | intro v hv =>
    have hv_z : v = .app .z [] := by
      have hlo_z : LoStep rkTRS rkMid (.app .z []) :=
        Exists.intro [] (And.intro rk_loPos_mid
          (Exists.intro rkRule (And.intro (List.mem_cons_self ..)
            (Exists.intro (fun _ => .app .z []) (And.intro rfl rfl)))))
      exact lemma15_loStep_deterministic rk_isWeaklyOrthogonal rkMid v (.app .z []) hv.2 hlo_z
    subst hv_z
    cases hv.1 with | intro Q hQ =>
    cases hQ with | intro hQp hQnlo =>
    generalize hs_eq : rkMid = s_m at hQp
    generalize ht_eq : Term.app RKSym.z [] = t_z at hQp
    cases hQp with
    | refl _ => rw [<- hs_eq] at ht_eq; cases ht_eq
    | rule _ _ =>
      exact hQnlo [] [] rk_loPos_mid (List.mem_cons_self ..) (overlaps_self rk_isWeaklyOrthogonal.1 rk_loPos_mid.1)
    | @app _ _ _ _ _ _ _ =>
      have h1 := (Term.app.inj hs_eq).1
      have h2 := (Term.app.inj ht_eq).1
      rw [<- h1] at h2
      cases h2
  have hno_lem21 : Not (rkStart = rkMid \/
      exists u v, LoStep rkTRS rkStart u /\ NonLoParStep rkTRS u v /\ LoStep rkTRS rkMid v) := by
    intro hor
    rcases hor with heq | h_ex
    . cases heq
    . cases h_ex with | intro u hu_ex =>
      cases hu_ex with | intro v hv_all =>
      have hu_eq : u = rkMid :=
        lemma15_loStep_deterministic rk_isWeaklyOrthogonal rkStart u rkMid hv_all.1 hlo_start
      rw [hu_eq] at hv_all
      exact hno_v (Exists.intro v hv_all.2)
  exact And.intro rk_isLeftNormal (And.intro rk_isWeaklyOrthogonal
    (And.intro hlo_start (And.intro hnlo_start (And.intro hno_v
      (And.intro hno_lem21 (lemma19_commute rk_isWeaklyOrthogonal rk_isLeftNormal hnlo_start hlo_start))))))

/-- Signature for Example 20 (`a, b, c, f`). -/
inductive Ex20Sym : Type where
  | a
  | b
  | c
  | f
  deriving DecidableEq

/-- Non-left-normal orthogonal TRS of Example 20 (p. 216): `a -> b`, `f(x, b) -> c`. -/
def ex20TRS : TRS Ex20Sym :=
  [ { lhs := .app .a [], rhs := .app .b [] },
    { lhs := .app .f [.var 0, .app .b []], rhs := .app .c [] } ]

/-- `ex20TRS` is orthogonal (hence weakly orthogonal). -/
theorem ex20_isWeaklyOrthogonal : IsWeaklyOrthogonal ex20TRS := by
  refine isWeaklyOrthogonal_of_isOrthogonal (And.intro ?_ (And.intro ?_ ?_))
  . intro rl hrl
    simp only [ex20TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl <;>
      exact And.intro rfl (fun _ hx => by simp [Term.vars, Term.varsList] at hx)
  . intro rl hrl
    simp only [ex20TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl
    . exact NoDup.nil
    . exact NoDup.cons List.not_mem_nil NoDup.nil
  . intro rl1 rl2 h1 h2 p0 s2 hs2 hnv sigma1 sigma2 heq
    simp only [ex20TRS, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h2 with rfl | rfl
    . cases p0 with
      | cons _ _ => simp [Term.subterm?] at hs2
      | nil =>
        cases hs2
        rcases h1 with rfl | rfl
        . exact And.intro rfl rfl
        . simp [Term.subst, Term.substList] at heq
    . match p0 with
      | [] =>
        cases hs2
        rcases h1 with rfl | rfl
        . simp [Term.subst, Term.substList] at heq
        . exact And.intro rfl rfl
      | [0] => simp [Term.subterm?] at hs2; subst hs2; cases hnv
      | [1] =>
        cases hs2
        rcases h1 with rfl | rfl <;> simp [Term.subst, Term.substList] at heq
      | [i + 2] => simp [Term.subterm?] at hs2
      | i :: j :: _ =>
        cases i with
        | zero => simp [Term.subterm?] at hs2
        | succ i' => cases i' <;> simp [Term.subterm?] at hs2

/-- **Example 20 (Hirokawa, Middeldorp, and Moser 2015, p. 216):**
`ex20TRS` is orthogonal yet fails left-normality, and `f(a, a)` witnesses the necessity of
left-normality even for repaired `Lemma 19`: `f(a, a) -lo-> f(b, a)` and
`f(a, a) -~lo||-> f(a, b)`, yet there is no `t` with `f(b, a) -||-> t` and `f(a, b) -lo-> t`. -/
theorem ex20_necessity_of_leftNormal :
    IsWeaklyOrthogonal ex20TRS /\ Not (IsLeftNormalTRS ex20TRS) /\
    LoStep ex20TRS (.app .f [.app .a [], .app .a []]) (.app .f [.app .b [], .app .a []]) /\
    NonLoParStep ex20TRS (.app .f [.app .a [], .app .a []]) (.app .f [.app .a [], .app .b []]) /\
    Not (exists t, ParStep ex20TRS (.app .f [.app .b [], .app .a []]) t /\
      LoStep ex20TRS (.app .f [.app .a [], .app .b []]) t) := by
  let s : Term Ex20Sym := .app .f [.app .a [], .app .a []]
  let u : Term Ex20Sym := .app .f [.app .b [], .app .a []]
  let v : Term Ex20Sym := .app .f [.app .a [], .app .b []]
  have hnln : Not (IsLeftNormalTRS ex20TRS) := by
    intro hln
    have hvar := hln { lhs := .app .f [.var 0, .app .b []], rhs := .app .c [] }
      (by simp [ex20TRS]) [0] [1] (Exists.intro 0 rfl) rfl (Pos.LtLO.head_lt [] [] (by decide))
    cases hvar with | intro _ h => cases h
  have hlo_pos_s : IsLoPos ex20TRS s [0] := by
    refine And.intro (Exists.intro { lhs := .app .a [], rhs := .app .b [] }
      (And.intro (by simp [ex20TRS]) (Exists.intro Term.var rfl))) fun q hq => ?_
    cases q with
    | nil =>
      exfalso
      cases hq with | intro rl hrl =>
      cases hrl.2 with | intro sig hsig =>
      have hm := hrl.1
      simp only [ex20TRS, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp [s, Term.subterm?, Term.subst, Term.substList] at hsig
    | cons i q' =>
      cases i with
      | zero =>
        cases q' with
        | nil => exact Or.inl rfl
        | cons _ _ => exact Or.inr (Pos.LtLO.cons_eq 0 (Pos.LtLO.nil_lt (fun e => by cases e)))
      | succ i' => exact Or.inr (Pos.LtLO.head_lt [] q' (Nat.zero_lt_succ i'))
  have hlo_su : LoStep ex20TRS s u :=
    Exists.intro [0] (And.intro hlo_pos_s (Exists.intro { lhs := .app .a [], rhs := .app .b [] }
      (And.intro (by simp [ex20TRS]) (Exists.intro Term.var (And.intro rfl rfl)))))
  have hnlo_sv : NonLoParStep ex20TRS s v := by
    let ps : List (List Pos) := [[], [[]]]
    have hpar : ParStepAt ex20TRS s (flattenPosArgs 0 ps) v := by
      refine ParStepAt.app Ex20Sym.f rfl rfl ?_
      intro i hi1 hi2 hi3
      cases i with
      | zero => exact ParStepAt.refl _
      | succ i' =>
        cases i' with
        | zero =>
          exact @ParStepAt.rule Ex20Sym ex20TRS { lhs := .app .a [], rhs := .app .b [] }
            (by simp [ex20TRS]) Term.var
        | succ _ => simp at hi1; omega
    refine Exists.intro (flattenPosArgs 0 ps) (And.intro hpar ?_)
    intro p q hp hq hov
    have hp0 : p = [0] := isLoPos_unique hp hlo_pos_s
    subst hp0
    cases hov with | intro rl hrl =>
    cases hrl.2 with | intro p0 hp0 =>
    cases hp0 with | intro sig hsig =>
    have hsub := hsig.2.1
    have hm := hrl.1
    simp only [ex20TRS, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    . have hp0_nil : p0 = [] := by
        cases hsig.1 with | intro _ hf =>
        cases hf with | intro _ hfun =>
        cases p0 with | nil => rfl | cons _ _ => simp [Term.subterm?] at hfun
      rw [hp0_nil, List.append_nil] at hsig
      rw [hsig.2.2] at hq
      simp [ps, flattenPosArgs] at hq
    . simp [s, Term.subterm?, Term.subst, Term.substList] at hsub
  have hno_t : Not (exists t, ParStep ex20TRS u t /\ LoStep ex20TRS v t) := by
    intro hex
    cases hex with | intro t ht =>
    have hlo_vc : LoStep ex20TRS v (.app .c []) := by
      let sig : Nat -> Term Ex20Sym := fun _ => .app .a []
      refine Exists.intro [] (And.intro (And.intro
        (Exists.intro { lhs := .app .f [.var 0, .app .b []], rhs := .app .c [] }
          (And.intro (by simp [ex20TRS]) (Exists.intro sig rfl))) ?_)
        (Exists.intro { lhs := .app .f [.var 0, .app .b []], rhs := .app .c [] }
          (And.intro (by simp [ex20TRS]) (Exists.intro sig (And.intro rfl rfl)))))
      intro q _
      cases q with
      | nil => exact Or.inl rfl
      | cons _ _ => exact Or.inr (Pos.LtLO.nil_lt (fun e => by cases e))
    have ht_eq : t = .app .c [] :=
      lemma15_loStep_deterministic ex20_isWeaklyOrthogonal v t (.app .c []) ht.2 hlo_vc
    subst ht_eq
    cases ht.1 with | intro Q hQ =>
    generalize hu_eq : u = u_m at hQ
    generalize hc_eq : Term.app Ex20Sym.c [] = c_m at hQ
    cases hQ with
    | refl _ =>
      have h := hu_eq.trans hc_eq.symm
      simp [u] at h
    | rule hR sig =>
      have hm := hR
      simp only [ex20TRS, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp [u, Term.subst, Term.substList] at hu_eq
    | @app _ _ _ _ _ _ _ =>
      have h1 := (Term.app.inj hu_eq).1
      have h2 := (Term.app.inj hc_eq).1
      rw [<- h1] at h2
      cases h2
  exact And.intro ex20_isWeaklyOrthogonal (And.intro hnln (And.intro hlo_su (And.intro hnlo_sv hno_t)))

/-! ## Section 3: Parameterized Subtype Engine, Lemma 21', Corollaries 22-24, and Theorem 25 -/

/-- Subtype of terms satisfying a step-closed invariant `P : Term F -> Prop`. -/
abbrev SubTerm {F : Type} (P : Term F -> Prop) : Type := { t : Term F // P t }

/-- One-step reduction restricted to `SubTerm P`. -/
def SubStep {F : Type} (R : TRS F) (P : Term F -> Prop) : ARS (SubTerm P) :=
  fun a b => Step R a.1 b.1

/-- Leftmost-outermost reduction restricted to `SubTerm P`. -/
def SubLoStep {F : Type} (R : TRS F) (P : Term F -> Prop) : ARS (SubTerm P) :=
  fun a b => LoStep R a.1 b.1

/-- Parallel reduction restricted to `SubTerm P`. -/
def SubParStep {F : Type} (R : TRS F) (P : Term F -> Prop) : ARS (SubTerm P) :=
  fun a b => ParStep R a.1 b.1

/-- Non-LO parallel reduction restricted to `SubTerm P`. -/
def SubNonLoParStep {F : Type} (R : TRS F) (P : Term F -> Prop) : ARS (SubTerm P) :=
  fun a b => NonLoParStep R a.1 b.1

/-- Non-empty non-LO parallel reduction restricted to `SubTerm P`. -/
def SubNonLoParNE {F : Type} (R : TRS F) (P : Term F -> Prop) : ARS (SubTerm P) :=
  fun a b => NonLoParNE R a.1 b.1

private theorem step_closed_redStar {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b) :
    forall {a b : Term F}, P a -> RedStar (Step R) a b -> P b := by
  intro a b ha hred
  induction hred with
  | refl => exact ha
  | tail _ hstep ih => exact hclosed ih hstep

private theorem redStar_loStep_lift_sub {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b) :
    forall {a b : Term F} (ha : P a) (_hred : RedStar (LoStep R) a b),
      exists hb : P b, RedStar (SubLoStep R P) (Subtype.mk a ha) (Subtype.mk b hb) := by
  intro a b ha hred
  induction hred with
  | refl => exact Exists.intro ha (RedStar.refl _)
  | @tail y z _ hyz ih =>
    cases ih with | intro hy hsub =>
    have hz : P z := hclosed hy (loStep_sub_step hyz)
    exact Exists.intro hz (RedStar.tail hsub hyz)

/-- Projects a subtype `RedPlus` derivation back onto `Term F`. -/
theorem redPlus_val_of_sub {F : Type} {P : Term F -> Prop} {S : ARS (Term F)}
    {Rsub : ARS (SubTerm P)} (hmap : forall a b : SubTerm P, Rsub a b -> S a.1 b.1)
    {x y : SubTerm P} (h : RedPlus Rsub x y) : RedPlus S x.1 y.1 := by
  induction h with
  | single hs => exact RedPlus.single (hmap _ _ hs)
  | tail _ hs ih => exact RedPlus.tail ih (hmap _ _ hs)

/-- Projects a subtype `RedStar` derivation back onto `Term F`. -/
theorem redStar_val_of_sub {F : Type} {P : Term F -> Prop} {S : ARS (Term F)}
    {Rsub : ARS (SubTerm P)} (hmap : forall a b : SubTerm P, Rsub a b -> S a.1 b.1)
    {x y : SubTerm P} (h : RedStar Rsub x y) : RedStar S x.1 y.1 := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih => exact RedStar.tail ih (hmap _ _ hs)

private theorem redPlus_cases_head {alpha : Type} {R : ARS alpha} {a c : alpha}
    (h : RedPlus R a c) : exists b, R a b /\ RedStar R b c := by
  induction h with
  | single hab => exact Exists.intro _ (And.intro hab (RedStar.refl _))
  | tail _ hbc ih =>
    cases ih with | intro b hb =>
    exact Exists.intro b (And.intro hb.1 (RedStar.tail hb.2 hbc))

private theorem redStar_step_lift_sub {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b) :
    forall {a b : Term F} (ha : P a) (hb : P b),
      RedStar (Step R) a b -> RedStar (SubStep R P) (Subtype.mk a ha) (Subtype.mk b hb) := by
  intro a b ha hb hred
  have hgen : forall {x y : Term F} (hx : P x) (hy : P y),
      RedStar (Step R) x y -> RedStar (SubStep R P) (Subtype.mk x hx) (Subtype.mk y hy) := by
    intro x y hx hy hxy
    induction hxy with
    | refl => exact RedStar.refl _
    | @tail w z hxw hwz ih =>
      have hw : P w := step_closed_redStar hclosed hx hxw
      exact RedStar.tail (ih hw) hwz
  exact hgen ha hb hred

/-- `SubLoStep R P` is a rewrite strategy for `SubStep R P` whenever `P` is closed under `Step R`. -/
theorem subLoStep_isStrategy {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b) :
    IsStrategy (SubStep R P) (SubLoStep R P) := by
  refine And.intro (fun _ _ h => RedPlus.single (loStep_sub_step h)) ?_
  intro a
  constructor
  . intro hnf b hstep
    have hlo_strat := (loStep_isOneStepStrategy R).2 a.1
    by_cases hnf_lo : IsNormalForm (LoStep R) a.1
    . exact hlo_strat.mp hnf_lo b.1 hstep
    . cases exists_isLoPos_of_isRedexAt (by
        cases hstep with | intro q hq => exact Exists.intro q hq.isRedexAt) with | intro p hp =>
      cases hp.1.exists_stepAt with | intro c hc =>
      have hlo_ac : LoStep R a.1 c := Exists.intro p (And.intro hp hc)
      exact False.elim (hnf (Subtype.mk c (hclosed a.2 (loStep_sub_step hlo_ac))) hlo_ac)
  . intro hnf b hlo
    exact hnf b (loStep_sub_step hlo)

/-- `SubLoStep R P` is deterministic for every weakly orthogonal TRS `R`. -/
theorem subLoStep_deterministic {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hwo : IsWeaklyOrthogonal R) : IsDeterministic (SubLoStep R P) := by
  intro a b c hb hc
  exact Subtype.ext (lemma15_loStep_deterministic hwo a.1 b.1 c.1 hb hc)

/-- Subtype lifting of `Lemma 12`: `SubStep R P` decomposes into `SubLoStep R P` or `SubNonLoParNE R P`. -/
theorem sub_step_union {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hwo : IsWeaklyOrthogonal R) {a b : SubTerm P} (h : SubStep R P a b) :
    SubLoStep R P a b \/ SubNonLoParNE R P a b := by
  rcases (lemma12_step_iff hwo).mp h with hlo | hnlo
  . exact Or.inl hlo
  . exact Or.inr (nonLoParNE_of_nonLoStep hnlo)

/-- Subtype lifting of `Lemma 14`: `SubParStep R P <= (SubLoStep R P)* . SubNonLoParStep R P`. -/
theorem sub_lemma14_factor {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hwo : IsWeaklyOrthogonal R)
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b)
    {a b : SubTerm P} (h : SubParStep R P a b) :
    CompRel (RedStar (SubLoStep R P)) (SubNonLoParStep R P) a b := by
  cases lemma14_parStep_factor hwo h with | intro c hc =>
  cases redStar_loStep_lift_sub hclosed a.2 hc.1 with | intro hcP hstar =>
  exact Exists.intro (Subtype.mk c hcP) (And.intro hstar hc.2)

/-- Parameterized **Lemma 21' (`[HM15-E2]`)** on `SubTerm P`:
`SubNonLoParStep R P <= (SubLoStep R P)+ . SubNonLoParStep R P . (SubLoStep R P)^-1 U =`. -/
theorem sub_lemma21 {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hwo : IsWeaklyOrthogonal R)
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b)
    (hcomm : forall {s t u : Term F}, P s -> NonLoParStep R s t -> LoStep R s u ->
      CompRel (ParStep R) (fun x y => LoStep R y x) u t)
    {s t : SubTerm P} (h : SubNonLoParStep R P s t) :
    s = t \/ exists u v : SubTerm P,
      RedPlus (SubLoStep R P) s u /\ SubNonLoParStep R P u v /\ SubLoStep R P t v := by
  cases h with | intro Q hQ =>
  by_cases hnil : Q = []
  . exact Or.inl (Subtype.ext (parStepAt_empty_eq hQ.1 hnil))
  . have hex_q : exists q, Membership.mem Q q := by
      cases Q with
      | nil => exact False.elim (hnil rfl)
      | cons q _ => exact Exists.intro q (List.mem_cons_self ..)
    cases hex_q with | intro q hq =>
    cases exists_isLoPos_of_isRedexAt (Exists.intro q (parStepAt_isRedexAt hQ.1 q hq)) with | intro l hl =>
    cases hl.1.exists_stepAt with | intro u0 hu0 =>
    have hlo_su0 : LoStep R s.1 u0 := Exists.intro l (And.intro hl hu0)
    have hu0_P : P u0 := hclosed s.2 (loStep_sub_step hlo_su0)
    cases hcomm s.2 (Exists.intro Q hQ) hlo_su0 with | intro w hw =>
    have hw_P : P w := hclosed t.2 (loStep_sub_step hw.2)
    have hsub_par : SubParStep R P (Subtype.mk u0 hu0_P) (Subtype.mk w hw_P) := hw.1
    cases sub_lemma14_factor hwo hclosed hsub_par with | intro u hu =>
    refine Or.inr (Exists.intro u (Exists.intro (Subtype.mk w hw_P) (And.intro ?_ (And.intro hu.2 hw.2))))
    exact RedPlus.of_redPlus_trans_redStar
      (RedPlus.single (R := SubLoStep R P) (y := Subtype.mk u0 hu0_P) hlo_su0) hu.1

/-- Parameterized **Corollary 22** on `SubTerm P`:
`SubNonLoParStep R P . SubLoStep R P <= (SubLoStep R P)+ . SubNonLoParStep R P`. -/
theorem sub_cor22 {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hwo : IsWeaklyOrthogonal R)
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b)
    (hcomm : forall {s t u : Term F}, P s -> NonLoParStep R s t -> LoStep R s u ->
      CompRel (ParStep R) (fun x y => LoStep R y x) u t)
    {a b c : SubTerm P} (hab : SubNonLoParStep R P a b) (hbc : SubLoStep R P b c) :
    exists w : SubTerm P, RedPlus (SubLoStep R P) a w /\ SubNonLoParStep R P w c := by
  rcases sub_lemma21 hwo hclosed hcomm hab with rfl | hex_uv
  . exact Exists.intro c (And.intro (RedPlus.single hbc)
      (Exists.intro [] (And.intro (ParStepAt.refl c.1) (fun _ _ _ hm => False.elim (List.not_mem_nil hm)))))
  . cases hex_uv with | intro u hu_ex =>
    cases hu_ex with | intro v hv_all =>
    have hvc : v = c := subLoStep_deterministic hwo b v c hv_all.2.2 hbc
    have huv := hv_all.2.1
    rw [hvc] at huv
    exact Exists.intro u (And.intro hv_all.1 huv)

/-- Parameterized **Corollary 23** on `SubTerm P`: `SubLoStep R P` quasi-commutes over
`SubNonLoParStep R P`. -/
theorem sub_cor23_nonLoPar {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hwo : IsWeaklyOrthogonal R)
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b)
    (hcomm : forall {s t u : Term F}, P s -> NonLoParStep R s t -> LoStep R s u ->
      CompRel (ParStep R) (fun x y => LoStep R y x) u t) :
    QuasiCommutes (SubLoStep R P) (SubNonLoParStep R P) := by
  intro a c hac
  cases hac with | intro b hb =>
  cases sub_cor22 hwo hclosed hcomm hb.1 hb.2 with | intro w hw =>
  cases redPlus_cases_head hw.1 with | intro x hx =>
  have hxw : RedStar (UnionRel (SubLoStep R P) (SubNonLoParStep R P)) x w :=
    RedStar.mono (fun _ _ hr => Or.inl hr) hx.2
  have hwc : RedStar (UnionRel (SubLoStep R P) (SubNonLoParStep R P)) w c :=
    RedStar.single (Or.inr hw.2)
  exact Exists.intro x (And.intro hx.1 (RedStar.trans hxw hwc))

/-- Parameterized **Corollary 23 (full step)** on `SubTerm P`: `SubLoStep R P` quasi-commutes
over `SubStep R P`. -/
theorem sub_cor23_step {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hwo : IsWeaklyOrthogonal R)
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b)
    (hcomm : forall {s t u : Term F}, P s -> NonLoParStep R s t -> LoStep R s u ->
      CompRel (ParStep R) (fun x y => LoStep R y x) u t) :
    QuasiCommutes (SubLoStep R P) (SubStep R P) := by
  intro a c hac
  cases hac with | intro b hb =>
  rcases sub_step_union hwo hb.1 with hlo | hnlo
  . exact Exists.intro b (And.intro hlo (RedStar.single (Or.inl hb.2)))
  . cases sub_cor22 hwo hclosed hcomm (nonLoParStep_of_nonLoParNE hnlo) hb.2 with | intro w hw =>
    cases redPlus_cases_head hw.1 with | intro x hx =>
    have hxw : RedStar (UnionRel (SubLoStep R P) (SubStep R P)) x w :=
      RedStar.mono (fun _ _ hr => Or.inl hr) hx.2
    have hwc_step : RedStar (SubStep R P) w c :=
      redStar_step_lift_sub hclosed w.2 c.2 (parStep_to_redStar_step (parStep_of_nonLoParStep hw.2))
    have hwc : RedStar (UnionRel (SubLoStep R P) (SubStep R P)) w c :=
      RedStar.mono (fun _ _ hr => Or.inr hr) hwc_step
    exact Exists.intro x (And.intro hx.1 (RedStar.trans hxw hwc))

/-- Parameterized **Corollary 24 (non-empty non-LO factorization)** on `SubTerm P`:
`(SubStep R P)* <= (SubLoStep R P)* . (SubNonLoParNE R P)*`. -/
theorem sub_cor24_ne {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hwo : IsWeaklyOrthogonal R)
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b)
    (hcomm : forall {s t u : Term F}, P s -> NonLoParStep R s t -> LoStep R s u ->
      CompRel (ParStep R) (fun x y => LoStep R y x) u t)
    {a c : SubTerm P} (h : RedStar (SubStep R P) a c) :
    CompRel (RedStar (SubLoStep R P)) (RedStar (SubNonLoParNE R P)) a c := by
  have hunion : RedStar (UnionRel (SubLoStep R P) (SubNonLoParNE R P)) a c :=
    RedStar.mono (fun _ _ hr => sub_step_union hwo hr) h
  refine lemma5_commute_star ?_ hunion
  intro x z hxz
  cases hxz with | intro y hy =>
  cases sub_cor22 hwo hclosed hcomm (nonLoParStep_of_nonLoParNE hy.1) hy.2 with | intro w hw =>
  cases hw.2 with | intro Q hQ =>
  by_cases hQ_nil : Q = []
  . have hwz : w = z := Subtype.ext (parStepAt_empty_eq hQ.1 hQ_nil)
    rw [hwz] at hw
    exact Exists.intro z (And.intro hw.1.toRedStar (Or.inl rfl))
  . exact Exists.intro w (And.intro hw.1.toRedStar (Or.inr (Exists.intro Q (And.intro hQ_nil hQ))))

/-- Parameterized **Corollary 24** on `SubTerm P`:
`(SubStep R P)* <= (SubLoStep R P)* . (SubNonLoParStep R P)*`. -/
theorem sub_cor24 {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hwo : IsWeaklyOrthogonal R)
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b)
    (hcomm : forall {s t u : Term F}, P s -> NonLoParStep R s t -> LoStep R s u ->
      CompRel (ParStep R) (fun x y => LoStep R y x) u t)
    {a c : SubTerm P} (h : RedStar (SubStep R P) a c) :
    CompRel (RedStar (SubLoStep R P)) (RedStar (SubNonLoParStep R P)) a c := by
  cases sub_cor24_ne hwo hclosed hcomm h with | intro b hb =>
  exact Exists.intro b (And.intro hb.1 (RedStar.mono (fun _ _ hr => nonLoParStep_of_nonLoParNE hr) hb.2))

/-- Parameterized normalization on `SubTerm P` via `Lemma 7` and `NonLoParNE`. -/
theorem sub_thm25_normalizing {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hwo : IsWeaklyOrthogonal R)
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b)
    (hcomm : forall {s t u : Term F}, P s -> NonLoParStep R s t -> LoStep R s u ->
      CompRel (ParStep R) (fun x y => LoStep R y x) u t) :
    IsNormalizing (SubStep R P) (SubLoStep R P) := by
  refine lemma7_normalizing_of_factorization (subLoStep_isStrategy hclosed)
    (subLoStep_deterministic hwo) (fun _ _ h => sub_cor24_ne hwo hclosed hcomm h) ?_
  intro b hnf y hyb
  cases hyb with | intro Q hQ =>
  have hex_q : exists q, Membership.mem Q q := by
    cases Q with
    | nil => exact False.elim (hQ.1 rfl)
    | cons q _ => exact Exists.intro q (List.mem_cons_self ..)
  cases hex_q with | intro q hq =>
  cases exists_isLoPos_of_isRedexAt (Exists.intro q (parStepAt_isRedexAt hQ.2.1 q hq)) with | intro l hl =>
  cases hl.1.exists_stepAt with | intro u hu =>
  have hlo_yu : LoStep R y.1 u := Exists.intro l (And.intro hl hu)
  cases hcomm y.2 (Exists.intro Q hQ.2) hlo_yu with | intro v hv =>
  have hstep_bv : Step R b.1 v := loStep_sub_step hv.2
  exact hnf (Subtype.mk v (hclosed b.2 hstep_bv)) hstep_bv

/-- Parameterized **Theorem 25** on `SubTerm P`: `SubLoStep R P` is hyper-normalizing for
`SubStep R P`. -/
theorem sub_thm25 {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hwo : IsWeaklyOrthogonal R)
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b)
    (hcomm : forall {s t u : Term F}, P s -> NonLoParStep R s t -> LoStep R s u ->
      CompRel (ParStep R) (fun x y => LoStep R y x) u t) :
    IsHyperNormalizing (SubStep R P) (SubLoStep R P) :=
  theorem8_hyperNormalizing_of_quasiCommute (subLoStep_isStrategy hclosed)
    (sub_thm25_normalizing hwo hclosed hcomm) (sub_cor23_step hwo hclosed hcomm)

/-- Transfers `TerminatingAt (SubLoStep R P)` back to `TerminatingAt (LoStep R)` when `P` is
step-closed. -/
theorem terminatingAt_loStep_of_subTerm {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b) :
    forall {x : SubTerm P}, TerminatingAt (SubLoStep R P) x -> TerminatingAt (LoStep R) x.1 := by
  intro x hx
  induction hx with
  | intro x _ ih =>
    refine Acc.intro x.1 fun y hxy => ?_
    have hyP : P y := hclosed x.2 (loStep_sub_step hxy)
    exact ih (Subtype.mk y hyP) hxy

/-- Transfers `TerminatingAt (RelStep (SubLoStep R P) (SubStep R P))` back to
`TerminatingAt (RelStep (LoStep R) (Step R))` when `P` is step-closed. -/
theorem terminatingAt_relStep_of_subTerm {F : Type} {R : TRS F} {P : Term F -> Prop}
    (hclosed : forall {a b : Term F}, P a -> Step R a b -> P b) :
    forall {x : SubTerm P},
      TerminatingAt (RelStep (SubLoStep R P) (SubStep R P)) x ->
      TerminatingAt (RelStep (LoStep R) (Step R)) x.1 := by
  intro x hx
  induction hx with
  | intro x _ ih =>
    refine Acc.intro x.1 fun y hxy => ?_
    cases hxy with | intro u hu =>
    cases hu with | intro v hv =>
    have huP : P u := step_closed_redStar hclosed x.2 hv.1
    have hvP : P v := hclosed huP (loStep_sub_step hv.2.1)
    have hyP : P y := step_closed_redStar hclosed hvP hv.2.2
    refine ih (Subtype.mk y hyP) (Exists.intro (Subtype.mk u huP) (Exists.intro (Subtype.mk v hvP)
      (And.intro (redStar_step_lift_sub hclosed x.2 huP hv.1)
        (And.intro hv.2.1 (redStar_step_lift_sub hclosed hvP hyP hv.2.2)))))

/-- **Repaired Lemma 21' (`[HM15-E2]`, Hirokawa, Middeldorp, and Moser 2015, p. 216):**
For every left-normal weakly orthogonal TRS `R`, `-~lo||-> <= -lo->+ . -~lo||-> . <-lo- U =`. -/
theorem lemma21_nonLoPar_decomp {F : Type} {R : TRS F}
    (hwo : IsWeaklyOrthogonal R) (hln : IsLeftNormalTRS R)
    {s t : Term F} (h : NonLoParStep R s t) :
    s = t \/ exists u v : Term F,
      RedPlus (LoStep R) s u /\ NonLoParStep R u v /\ LoStep R t v := by
  rcases sub_lemma21 hwo (fun _ _ => trivial)
    (fun {_ _ _} _ ht hu => lemma19_commute hwo hln ht hu)
    (s := Subtype.mk s trivial) (t := Subtype.mk t trivial) h with heq | hex_uv
  . exact Or.inl (congrArg Subtype.val heq)
  . cases hex_uv with | intro u hu_ex =>
    cases hu_ex with | intro v hv_all =>
    exact Or.inr (Exists.intro u.1 (Exists.intro v.1
      (And.intro (redPlus_val_of_sub (fun _ _ hr => hr) hv_all.1) (And.intro hv_all.2.1 hv_all.2.2))))

/-- **Corollary 22 (Hirokawa, Middeldorp, and Moser 2015, p. 216):**
For every left-normal weakly orthogonal TRS `R`, `-~lo||-> . -lo-> <= -lo->+ . -~lo||->`. -/
theorem corollary22_commute {F : Type} {R : TRS F}
    (hwo : IsWeaklyOrthogonal R) (hln : IsLeftNormalTRS R)
    {a b c : Term F} (hab : NonLoParStep R a b) (hbc : LoStep R b c) :
    exists w : Term F, RedPlus (LoStep R) a w /\ NonLoParStep R w c := by
  cases sub_cor22 hwo (fun _ _ => trivial) (fun {_ _ _} _ ht hu => lemma19_commute hwo hln ht hu)
    (a := Subtype.mk a trivial) (b := Subtype.mk b trivial) (c := Subtype.mk c trivial) hab hbc with | intro w hw =>
  exact Exists.intro w.1 (And.intro (redPlus_val_of_sub (fun _ _ hr => hr) hw.1) hw.2)

/-- **Corollary 23 (Hirokawa, Middeldorp, and Moser 2015, p. 216):**
For every left-normal weakly orthogonal TRS `R`, `-lo->` quasi-commutes over `-~lo||->`. -/
theorem corollary23_quasiCommutes_nonLoPar {F : Type} {R : TRS F}
    (hwo : IsWeaklyOrthogonal R) (hln : IsLeftNormalTRS R) :
    QuasiCommutes (LoStep R) (NonLoParStep R) := by
  intro a c hac
  cases hac with | intro b hb =>
  cases sub_cor23_nonLoPar hwo (fun _ _ => trivial)
    (fun {_ _ _} _ ht hu => lemma19_commute hwo hln ht hu)
    (Subtype.mk a trivial) (Subtype.mk c trivial)
    (Exists.intro (Subtype.mk b trivial) hb) with | intro x hx =>
  exact Exists.intro x.1 (And.intro hx.1
    (redStar_val_of_sub (S := UnionRel (LoStep R) (NonLoParStep R)) (fun _ _ hr => hr) hx.2))

/-- For every left-normal weakly orthogonal TRS `R`, `-lo->` quasi-commutes over `->`. -/
theorem corollary23_quasiCommutes_step {F : Type} {R : TRS F}
    (hwo : IsWeaklyOrthogonal R) (hln : IsLeftNormalTRS R) :
    QuasiCommutes (LoStep R) (Step R) := by
  intro a c hac
  cases hac with | intro b hb =>
  cases sub_cor23_step hwo (fun _ _ => trivial)
    (fun {_ _ _} _ ht hu => lemma19_commute hwo hln ht hu)
    (Subtype.mk a trivial) (Subtype.mk c trivial)
    (Exists.intro (Subtype.mk b trivial) hb) with | intro x hx =>
  exact Exists.intro x.1 (And.intro hx.1
    (redStar_val_of_sub (S := UnionRel (LoStep R) (Step R)) (fun _ _ hr => hr) hx.2))

/-- **Corollary 24 (Hirokawa, Middeldorp, and Moser 2015, p. 216):**
For every left-normal weakly orthogonal TRS `R`, `->* <= -lo->* . -~lo||->*`. -/
theorem corollary24_factorization {F : Type} {R : TRS F}
    (hwo : IsWeaklyOrthogonal R) (hln : IsLeftNormalTRS R)
    {a c : Term F} (h : RedStar (Step R) a c) :
    CompRel (RedStar (LoStep R)) (RedStar (NonLoParStep R)) a c := by
  have hsub : RedStar (SubStep R (fun _ => True)) (Subtype.mk a trivial) (Subtype.mk c trivial) :=
    redStar_step_lift_sub (fun _ _ => trivial) trivial trivial h
  cases sub_cor24 hwo (fun _ _ => trivial)
    (fun {_ _ _} _ ht hu => lemma19_commute hwo hln ht hu) hsub with | intro b hb =>
  exact Exists.intro b.1 (And.intro
    (redStar_val_of_sub (fun _ _ hr => hr) hb.1)
    (redStar_val_of_sub (fun _ _ hr => hr) hb.2))

/-- Leftmost-outermost reduction is normalizing for every left-normal weakly orthogonal TRS. -/
theorem theorem25_loStep_normalizing {F : Type} {R : TRS F}
    (hwo : IsWeaklyOrthogonal R) (hln : IsLeftNormalTRS R) :
    IsNormalizing (Step R) (LoStep R) := by
  intro a ha
  cases ha with | intro b hb =>
  have hnorm_sub : NormalizingAt (SubStep R (fun _ => True)) (Subtype.mk a trivial) :=
    Exists.intro (Subtype.mk b trivial) (And.intro
      (redStar_step_lift_sub (fun _ _ => trivial) trivial trivial hb.1)
      (fun y hy => hb.2 y.1 hy))
  exact terminatingAt_loStep_of_subTerm (fun _ _ => trivial)
    (sub_thm25_normalizing hwo (fun _ _ => trivial)
      (fun {_ _ _} _ ht hu => lemma19_commute hwo hln ht hu)
      (Subtype.mk a trivial) hnorm_sub)

/-- **Theorem 25 (Hirokawa, Middeldorp, and Moser 2015, p. 216):**
The leftmost-outermost strategy is hyper-normalizing for every left-normal weakly orthogonal TRS. -/
theorem theorem25_loStep_hyperNormalizing {F : Type} {R : TRS F}
    (hwo : IsWeaklyOrthogonal R) (hln : IsLeftNormalTRS R) :
    IsHyperNormalizing (Step R) (LoStep R) := by
  intro a ha
  cases ha with | intro b hb =>
  have hnorm_sub : NormalizingAt (SubStep R (fun _ => True)) (Subtype.mk a trivial) :=
    Exists.intro (Subtype.mk b trivial) (And.intro
      (redStar_step_lift_sub (fun _ _ => trivial) trivial trivial hb.1)
      (fun y hy => hb.2 y.1 hy))
  exact terminatingAt_relStep_of_subTerm (fun _ _ => trivial)
    (sub_thm25 hwo (fun _ _ => trivial)
      (fun {_ _ _} _ ht hu => lemma19_commute hwo hln ht hu)
      (Subtype.mk a trivial) hnorm_sub)

/-- Repaired `Lemma 21'` holds on the `rkTRS` (`R_K`) counterexample. -/
theorem rk_passes_repaired_lem21 :
    rkStart = rkMid \/ exists u v : Term RKSym,
      RedPlus (LoStep rkTRS) rkStart u /\ NonLoParStep rkTRS u v /\ LoStep rkTRS rkMid v :=
  lemma21_nonLoPar_decomp rk_isWeaklyOrthogonal rk_isLeftNormal
    rk_refutes_literal_lem19_lem21.2.2.2.1

end PNP.HirokawaMiddeldorp15
