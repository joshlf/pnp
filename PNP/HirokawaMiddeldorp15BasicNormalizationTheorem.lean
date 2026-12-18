/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HirokawaMiddeldorp15LeftmostOutermostTheorem

/-!
# Hirokawa, Middeldorp, and Moser (2015) Module 3: Basic Normalization Theorem

This module formalizes Section 4 of Nao Hirokawa, Aart Middeldorp, and Georg Moser,
*"Leftmost Outermost Revisited"*, *RTA 2015*, LIPIcs Vol. 36, pp. 209-222
(`doi:10.4230/LIPIcs.RTA.2015.209`), establishing basic hyper-normalization of the
leftmost-outermost strategy (`Theorem 33`) via the repaired `Lemma 32` (`[HM15-E3]`),
together with the Sieve of Eratosthenes witness (`Example 30`), sharpness and refutation
controls, and the `hirokowamiddeldorp15_master_atlas`.

## Main Components

1. **Context-Sensitive Rewriting and Basic Terms (`Defs 26-29`, `Lemma 31`):**
   - `ReplacementMap`, `activePos`, `IsDefinedSym`, `NoDefinedSym`, `IsBasicTerm`,
     `Accessible`, `IsUsableMap`, `IsMuLeftNormalTerm`, `IsMuLeftNormal`,
     `IsBasicallyNormalizing`, `IsBasicallyHyperNormalizing`, and `lemma31_below_of_active_ltLO`.
2. **Repaired `Lemma 32` (`[HM15-E3]`) and `Theorem 33`:**
   - The step-hereditary active-redex invariant `RedexActiveHereditary R mu`, proving
     subterm preservation (`redexActiveHereditary_child`) and parallel position preservation
     (`activePos_parStepAt`) to instantiate `lemma19_core` and the Module 2 subtype engine
     over `{ t // Accessible R t }` for `theorem33_basically_normalizing` and
     `theorem33_basically_hyperNormalizing` (parameterized over arbitrary usable `mu`).
3. **`Example 30` (`R_sieve`) Witness:**
   - 9-symbol, 8-rule Eratosthenes sieve TRS `sieveTRS` with `sieveMu`, proofs of
     `sieve_isWeaklyOrthogonal`, `sieve_isMuLeftNormal`, `sieve_not_leftNormal`,
     `sieve_isUsableMap` (via `AllInactiveCtor`), and executable `primes(3) -lo->* [2, 3, 5]`.
4. **Sharpness / Refutation Controls and Master Atlas:**
   - Non-left-normal orthogonal divergence, non-usable replacement map redex leak on `primes(1)`,
     over-permissive map failing `IsMuLeftNormal`, non-weakly-orthogonal divergence, `R_K`
     refutation and repair integration, and `hirokowamiddeldorp15_master_atlas`.
-/

set_option autoImplicit false

namespace PNP.HirokawaMiddeldorp15

open PNP.Huet80AbstractRewritingCore
open PNP.Gmeiner17 hiding IsDefinedSym

/-! ## Section 1: Context-Sensitive Rewriting (Defs 26-29) and Lemma 31 -/

/-- A replacement map `mu` associates each function symbol `f` with its active 0-indexed
argument positions (`mu f i`) (Definition 26). -/
abbrev ReplacementMap (F : Type) : Type := F -> Nat -> Prop

/-- `activePos mu t p` holds when `p` is an active position in `t` under `mu` (`p in Pos^mu(t)`,
Definition 26). -/
def activePos {F : Type} (mu : ReplacementMap F) (t : Term F) : Pos -> Prop
  | [] => True
  | i :: p => match t with
    | .var _ => False
    | .app f args => mu f i /\ exists a, args[i]? = some a /\ activePos mu a p

/-- Every active position in `t` is a valid position of `t`. -/
theorem activePos_valid {F : Type} {mu : ReplacementMap F} :
    forall {t : Term F} {p : Pos}, activePos mu t p -> Pos.Valid t p
  | _, [], _ => rfl
  | .var _, _ :: _, h => False.elim h
  | .app _ args, i :: p, h => by
    cases h.2 with | intro a ha =>
    simp only [Pos.Valid, Term.subterm?, ha.1]
    exact activePos_valid ha.2

/-- Active position characterization along concatenated positions `p ++ q`. -/
theorem activePos_append_iff {F : Type} {mu : ReplacementMap F} :
    forall (t : Term F) (p q : Pos),
      activePos mu t (p ++ q) <->
        activePos mu t p /\ exists s, t.subterm? p = some s /\ activePos mu s q
  | t, [], q => by
    simp only [List.nil_append, activePos, Term.subterm?, true_and]
    constructor
    . intro h; exact Exists.intro t (And.intro rfl h)
    . intro h; cases h with | intro s hs => cases hs.1; exact hs.2
  | .var _, _ :: _, _ => by
    constructor
    . intro h; cases h
    . intro h; cases h.1
  | .app f args, i :: p, q => by
    simp only [List.cons_append, activePos, Term.subterm?]
    constructor
    . intro h
      cases h.2 with | intro a ha =>
      have ih := (activePos_append_iff a p q).mp ha.2
      cases ih.2 with | intro s hs =>
      refine And.intro (And.intro h.1 (Exists.intro a (And.intro ha.1 ih.1)))
        (Exists.intro s (And.intro ?_ hs.2))
      rw [ha.1]; exact hs.1
    . intro h
      cases h.1.2 with | intro a ha =>
      cases h.2 with | intro s hs =>
      rw [ha.1] at hs
      refine And.intro h.1.1 (Exists.intro a (And.intro ha.1 ((activePos_append_iff a p q).mpr
        (And.intro ha.2 (Exists.intro s hs)))))

/-- Active positions are closed under prefixes. -/
theorem activePos_prefix_closed {F : Type} {mu : ReplacementMap F} {t : Term F} {p q : Pos}
    (hq : activePos mu t q) (hpre : Pos.Prefix p q) : activePos mu t p := by
  cases hpre with | intro r hr =>
  rw [hr] at hq
  exact ((activePos_append_iff t p r).mp hq).1

/-- Reading a subterm along an active position preserves activity of the suffix. -/
theorem activePos_subterm {F : Type} {mu : ReplacementMap F} {t s : Term F} {p q : Pos}
    (hq : activePos mu t (p ++ q)) (hsub : t.subterm? p = some s) : activePos mu s q := by
  cases ((activePos_append_iff t p q).mp hq).2 with | intro s' hs' =>
  rw [hsub, Option.some.injEq] at hs'
  rw [hs'.1]; exact hs'.2

/-- If `p` is both active in `t sigma` and a valid position of `t`, then `p` is active in `t`. -/
theorem activePos_subst_of_valid {F : Type} {mu : ReplacementMap F} :
    forall {t : Term F} {sigma : Nat -> Term F} {p : Pos},
      activePos mu (t.subst sigma) p -> Pos.Valid t p -> activePos mu t p
  | _, _, [], _, _ => trivial
  | .var _, _, _ :: _, _, hval => by simp [Pos.Valid, Term.subterm?] at hval
  | .app f args, sigma, i :: p, hact, hval => by
    simp only [Pos.Valid, Term.subterm?] at hval
    cases hi : args[i]? with
    | none => rw [hi] at hval; simp at hval
    | some a =>
      rw [hi] at hval
      rw [Term.subst_app] at hact
      simp only [activePos, List.getElem?_map, hi, Option.map_some] at hact
      cases hact.2 with | intro b hb =>
      cases hb.1
      exact And.intro hact.1 (Exists.intro a (And.intro hi (activePos_subst_of_valid hb.2 hval)))

/-- Function symbol `f` is defined in `R` iff it is the root of some rule's left-hand side. -/
def IsDefinedSym {F : Type} (R : TRS F) (f : F) : Prop :=
  exists rl, Membership.mem R rl /\ exists args, rl.lhs = .app f args

/-- `NoDefinedSym R t` holds when `t` contains no defined symbols of `R` (`Pos_D(t) = empty`). -/
def NoDefinedSym {F : Type} (R : TRS F) (t : Term F) : Prop :=
  forall p f args, t.subterm? p = some (.app f args) -> Not (IsDefinedSym R f)

/-- Every variable trivially contains no defined symbols. -/
theorem noDefinedSym_var {F : Type} (R : TRS F) (x : Nat) : NoDefinedSym R (.var x) := by
  intro p f args hsub hdef
  cases p with
  | nil => cases hsub
  | cons _ _ => simp [Term.subterm?] at hsub

/-- Constructor-only application characterization of `NoDefinedSym`. -/
theorem noDefinedSym_app_iff {F : Type} {R : TRS F} {f : F} {args : List (Term F)} :
    NoDefinedSym R (.app f args) <->
      Not (IsDefinedSym R f) /\ forall a, Membership.mem args a -> NoDefinedSym R a := by
  constructor
  . intro h
    refine And.intro (h [] f args rfl) ?_
    intro a ha p g gargs hsub hdef
    cases List.getElem_of_mem ha with | intro i hi =>
    apply h (i :: p) g gargs _ hdef
    simp only [Term.subterm?, List.getElem?_eq_getElem hi.1, hi.2]
    exact hsub
  . intro h p g gargs hsub hdef
    cases p with
    | nil =>
      cases hsub
      exact h.1 hdef
    | cons i p' =>
      simp only [Term.subterm?] at hsub
      cases hi : args[i]? with
      | none => rw [hi] at hsub; cases hsub
      | some a =>
        rw [hi] at hsub
        exact h.2 a (List.mem_of_getElem? hi) p' g gargs hsub hdef

/-- A term `t` containing no defined symbols admits no redexes of a well-formed TRS `R`. -/
theorem not_isRedexAt_of_noDefinedSym {F : Type} {R : TRS F} (htrs : IsTRS R)
    {t : Term F} (hno : NoDefinedSym R t) {p : Pos} : Not (IsRedexAt R t p) := by
  intro hred
  cases hred with | intro rl hrl =>
  cases hrl.2 with | intro sigma hsig =>
  have hnv := (htrs rl hrl.1).1
  cases hl : rl.lhs with
  | var _ => rw [hl] at hnv; cases hnv
  | app f args =>
    rw [hl, Term.subst_app] at hsig
    exact hno p f (args.map (Term.subst sigma)) hsig (Exists.intro rl (And.intro hrl.1 (Exists.intro args hl)))

/-- `IsBasicTerm R t` asserts `Pos_D(t) = { [] }`: `t` has a defined root symbol and no
defined symbols at any non-empty position (Section 4, p. 217). -/
def IsBasicTerm {F : Type} (R : TRS F) (t : Term F) : Prop :=
  (exists f args, t = .app f args /\ IsDefinedSym R f) /\
  (forall p f args, t.subterm? p = some (.app f args) -> IsDefinedSym R f -> p = [])

/-- Basic terms are equivalently root-defined applications whose arguments contain no defined
symbols. -/
theorem isBasicTerm_iff {F : Type} {R : TRS F} {t : Term F} :
    IsBasicTerm R t <->
      exists f args, t = .app f args /\ IsDefinedSym R f /\
        forall a, Membership.mem args a -> NoDefinedSym R a := by
  constructor
  . intro h
    cases h.1 with | intro f hf =>
    cases hf with | intro args hargs =>
    refine Exists.intro f (Exists.intro args (And.intro hargs.1 (And.intro hargs.2 ?_)))
    intro a ha p g gargs hsub hdef
    cases List.getElem_of_mem ha with | intro i hi =>
    have hp : i :: p = [] := h.2 (i :: p) g gargs (by
      rw [hargs.1]; simp [Term.subterm?, List.getElem?_eq_getElem hi.1, hi.2, hsub]) hdef
    cases hp
  . intro h
    cases h with | intro f hf =>
    cases hf with | intro args hargs =>
    refine And.intro (Exists.intro f (Exists.intro args (And.intro hargs.1 hargs.2.1))) ?_
    intro p g gargs hsub hdef
    cases p with
    | nil => rfl
    | cons i p' =>
      rw [hargs.1] at hsub
      simp only [Term.subterm?] at hsub
      cases hi : args[i]? with
      | none => rw [hi] at hsub; cases hsub
      | some a =>
        rw [hi] at hsub
        exact False.elim (hargs.2.2 a (List.mem_of_getElem? hi) p' g gargs hsub hdef)

/-- A term `t` is accessible under `R` if `s ->*_R t` for some basic term `s` (Definition 28). -/
def Accessible {F : Type} (R : TRS F) (t : Term F) : Prop :=
  exists s, IsBasicTerm R s /\ RedStar (Step R) s t

/-- Every basic term is accessible. -/
theorem accessible_of_isBasicTerm {F : Type} {R : TRS F} {s : Term F} (hs : IsBasicTerm R s) :
    Accessible R s :=
  Exists.intro s (And.intro hs (RedStar.refl s))

/-- Accessibility is closed under one-step reduction. -/
theorem accessible_step_closed {F : Type} {R : TRS F} {a b : Term F}
    (ha : Accessible R a) (hab : Step R a b) : Accessible R b := by
  cases ha with | intro s hs =>
  exact Exists.intro s (And.intro hs.1 (RedStar.tail hs.2 hab))

/-- Accessibility is closed under multi-step reduction. -/
theorem accessible_redStar_closed {F : Type} {R : TRS F} {a b : Term F}
    (ha : Accessible R a) (hab : RedStar (Step R) a b) : Accessible R b := by
  cases ha with | intro s hs =>
  exact Exists.intro s (And.intro hs.1 (RedStar.trans hs.2 hab))

/-- A replacement map `mu` is usable for `R` if every redex position in every accessible term
`t` is active under `mu` (Definition 28). -/
def IsUsableMap {F : Type} (R : TRS F) (mu : ReplacementMap F) : Prop :=
  forall t p, Accessible R t -> IsRedexAt R t p -> activePos mu t p

/-- A term `t` is `mu`-left-normal if `p in Pos^mu_V(t)`, `q in Pos^mu(t)`, and `p <lo q` imply
`q in Pos_V(t)` (Definition 29). -/
def IsMuLeftNormalTerm {F : Type} (mu : ReplacementMap F) (t : Term F) : Prop :=
  forall p q, Pos.IsVarAt t p -> activePos mu t p -> activePos mu t q -> Pos.LtLO p q -> Pos.IsVarAt t q

/-- A TRS `R` is `mu`-left-normal if every rule's left-hand side is `mu`-left-normal
(Definition 29). -/
def IsMuLeftNormal {F : Type} (R : TRS F) (mu : ReplacementMap F) : Prop :=
  forall rl, Membership.mem R rl -> IsMuLeftNormalTerm mu rl.lhs

/-- Strategy `S` is basically normalizing for `R` if every `R`-normalizing basic term is
`S`-terminating (Definition 27). -/
def IsBasicallyNormalizing {F : Type} (R : TRS F) (S : ARS (Term F)) : Prop :=
  forall s, IsBasicTerm R s -> NormalizingAt (Step R) s -> TerminatingAt S s

/-- Strategy `S` is basically hyper-normalizing for `R` if every `R`-normalizing basic term is
`S/R`-terminating (Section 4, p. 218). -/
def IsBasicallyHyperNormalizing {F : Type} (R : TRS F) (S : ARS (Term F)) : Prop :=
  forall s, IsBasicTerm R s -> NormalizingAt (Step R) s -> TerminatingAt (RelStep S (Step R)) s

/-- **Lemma 31 (Hirokawa, Middeldorp, and Moser 2015, p. 218):**
If `t` is `mu`-left-normal, `p, q in Pos^mu(t sigma)` with `p` below `t` and `p <lo q`, then
`q` is below `t`. -/
theorem lemma31_below_of_active_ltLO {F : Type} {mu : ReplacementMap F} {t : Term F}
    (hmln : IsMuLeftNormalTerm mu t) (sigma : Nat -> Term F) {p q : Pos}
    (hp : activePos mu (t.subst sigma) p) (hq : activePos mu (t.subst sigma) q)
    (hbelow : Pos.Below t p) (hlo : Pos.LtLO p q) : Pos.Below t q := by
  cases hbelow with | intro q0 hq0all =>
  have hq0 := hq0all.1
  have hq0p := hq0all.2
  have hq0_val : Pos.Valid t q0 := Pos.valid_iff_isVarAt_or_isFunAt.mpr (Or.inl hq0)
  have hq0_act : activePos mu t q0 :=
    activePos_subst_of_valid (activePos_prefix_closed hp hq0p) hq0_val
  rcases Pos.trichotomy q0 q with hq0q | hqq0 | hpar
  . exact Exists.intro q0 (And.intro hq0 hq0q)
  . exfalso
    have hqsp : Pos.LtLO q p :=
      Pos.ltLO_of_ltLO_of_leLO
        ((Pos.ltLO_iff_ltLeft_or_strictPrefix q q0).mpr (Or.inr hqq0))
        (match hq0p with
        | Exists.intro [] hr => Or.inl (by simp [hr])
        | Exists.intro (a :: r) hr =>
          Or.inr ((Pos.ltLO_iff_ltLeft_or_strictPrefix q0 p).mpr (Or.inr (Exists.intro a (Exists.intro r hr)))))
    exact Pos.ltLO_asymm hlo hqsp
  . have hq0q_lt : Pos.LtLO q0 q := by
      rcases (Pos.ltLeft_iff_parallel_or q0 q).mp hpar with hl | hl
      . exact (Pos.ltLO_iff_ltLeft_or_strictPrefix q0 q).mpr (Or.inl hl)
      . exfalso
        cases hq0p with | intro r hr =>
        subst hr
        have hqp : Pos.LtLeft q (q0 ++ r) := by
          have h1 := Pos.ltLeft_append [] r hl
          simp only [List.append_nil] at h1
          exact h1
        have hqlo : Pos.LtLO q (q0 ++ r) :=
          (Pos.ltLO_iff_ltLeft_or_strictPrefix q (q0 ++ r)).mpr (Or.inl hqp)
        exact Pos.ltLO_asymm hlo hqlo
    rcases Pos.valid_subst_iff (activePos_valid hq) with hfun | hbel
    . have hq_val : Pos.Valid t q := Pos.valid_iff_isVarAt_or_isFunAt.mpr (Or.inr hfun)
      have hq_act : activePos mu t q := activePos_subst_of_valid hq hq_val
      have hq_var : Pos.IsVarAt t q := hmln q0 q hq0 hq0_act hq_act hq0q_lt
      exact Exists.intro q (And.intro hq_var (Pos.prefix_refl q))
    . exact hbel

/-! ## Section 2: Repaired Lemma 32 (`[HM15-E3]`) and Theorem 33 (Basic Hyper-Normalization) -/

/-- Step-hereditary active-redex invariant: every redex in every `R`-reduct of `s` lies at
an active position under `mu`. This generalizes `Accessible R s` to subterms at active child
positions (which may themselves fail to be basic-accessible), repairing `Lemma 32` (`[HM15-E3]`). -/
def RedexActiveHereditary {F : Type} (R : TRS F) (mu : ReplacementMap F) (s : Term F) : Prop :=
  forall w, RedStar (Step R) s w -> forall q, IsRedexAt R w q -> activePos mu w q

/-- Every accessible term satisfies `RedexActiveHereditary R mu` whenever `mu` is usable. -/
theorem redexActiveHereditary_of_accessible {F : Type} {R : TRS F} {mu : ReplacementMap F}
    (hus : IsUsableMap R mu) {s : Term F} (hacc : Accessible R s) :
    RedexActiveHereditary R mu s :=
  fun _ hw q hred => hus _ q (accessible_redStar_closed hacc hw) hred

/-- `RedexActiveHereditary` is preserved when descending to the child `ss[j]` selected by a
leftmost-outermost redex `(j :: pj)` (used as the `hchild` premise of `lemma19_core`). -/
theorem redexActiveHereditary_child {F : Type} {R : TRS F} {mu : ReplacementMap F}
    {f : F} {ss : List (Term F)} {j : Nat} {pj : Pos} {sj : Term F}
    (hPs : RedexActiveHereditary R mu (.app f ss))
    (_hlo : IsLoPos R (.app f ss) (j :: pj)) (hj : ss[j]? = some sj) :
    RedexActiveHereditary R mu sj := by
  intro w hw q hq
  have hsub : (Term.app f ss).subterm? [j] = some sj := by simp [Term.subterm?, hj]
  have hred_parent : RedStar (Step R) (.app f ss) ((Term.app f ss).replace [j] w) :=
    redStar_step_replace_ctx hsub hw
  simp only [Term.replace, hj] at hred_parent
  have hred_jq : IsRedexAt R (.app f (ss.set j w)) (j :: q) := by
    cases hq with | intro rl hrl =>
    cases hrl.2 with | intro sig hsig =>
    refine Exists.intro rl (And.intro hrl.1 (Exists.intro sig ?_))
    simp only [Term.subterm?, getElem?_set_self_of_some (b := w) hj]
    exact hsig
  have hact := hPs (.app f (ss.set j w)) hred_parent (j :: q) hred_jq
  simp only [activePos] at hact
  cases hact.2 with | intro a ha =>
  have hget := getElem?_set_self_of_some (b := w) hj
  rw [hget, Option.some.injEq] at ha
  rw [ha.1]
  exact ha.2

/-- Parallel steps preserve active status of every contracted position `q in Q`. -/
theorem activePos_parStepAt {F : Type} {R : TRS F} {mu : ReplacementMap F} :
    forall {s t : Term F} {Q : List Pos}, ParStepAt R s Q t ->
      forall q, Membership.mem Q q -> activePos mu s q -> activePos mu t q := by
  intro s t Q h
  induction h with
  | refl _ => intro _ hq; exact False.elim (List.not_mem_nil hq)
  | rule _ _ =>
    intro q hq _
    rcases List.mem_cons.mp hq with rfl | hnil
    . trivial
    . exact False.elim (List.not_mem_nil hnil)
  | @app f ss ts Ps hlen1 hlen2 hargs ih =>
    intro q hq hact
    cases (mem_flattenPosArgs_iff 0 Ps q).mp hq with | intro i hi =>
    cases hi with | intro pi hpi =>
    have hget := hpi.2.1
    simp only [Nat.sub_zero] at hget
    cases hpi.2.2 with | intro q' hq' =>
    have hi3 : i < Ps.length := lt_of_getElem?_eq_some hget
    have hi1 : i < ss.length := by omega
    have hi2 : i < ts.length := by omega
    have hpieq : Ps[i] = pi := Option.some.inj ((List.getElem?_eq_getElem hi3).symm.trans hget)
    rw [hq'.2] at hact
    simp only [activePos, List.getElem?_eq_getElem hi1] at hact
    cases hact.2 with | intro a ha =>
    cases ha.1
    rw [hq'.2]
    refine And.intro hact.1 (Exists.intro ts[i] (And.intro (List.getElem?_eq_getElem hi2) ?_))
    exact ih i hi1 hi2 hi3 q' (by rw [hpieq]; exact hq'.1) ha.2

/-- **Repaired Lemma 32 (`[HM15-E3]`, general hereditary form):**
For any weakly orthogonal `mu`-left-normal TRS `R`, `<-lo- . -~lo||-> <= -||-> . <-lo-`
holds at every term satisfying `RedexActiveHereditary R mu`. -/
theorem lemma32_hereditary_commute {F : Type} {R : TRS F} {mu : ReplacementMap F}
    (hwo : IsWeaklyOrthogonal R) (hmln : IsMuLeftNormal R mu)
    {s t u : Term F} (hs : RedexActiveHereditary R mu s)
    (ht : NonLoParStep R s t) (hu : LoStep R s u) :
    CompRel (ParStep R) (fun x y => LoStep R y x) u t := by
  refine lemma19_core hwo (RedexActiveHereditary R mu)
    (fun hP hlo hj => redexActiveHereditary_child hP hlo hj)
    (fun {s' t' Q rl tau p'} hPs' hQ htau hrl hred hbel hlt q hq => ?_) hs ht hu
  have hp'_act : activePos mu (rl.lhs.subst tau) p' := by
    rw [<- htau]
    exact hPs' t' (parStepAt_to_redStar_step hQ) p' hred
  have hq_act_s : activePos mu s' q :=
    hPs' s' (RedStar.refl s') q (parStepAt_isRedexAt hQ q hq)
  have hq_act_t : activePos mu (rl.lhs.subst tau) q := by
    rw [<- htau]
    exact activePos_parStepAt hQ q hq hq_act_s
  exact lemma31_below_of_active_ltLO (hmln rl hrl) tau hp'_act hq_act_t hbel (hlt q hq)

/-- **Repaired Lemma 32 (`[HM15-E3]`, Hirokawa, Middeldorp, and Moser 2015, p. 218):**
For any weakly orthogonal TRS `R` with usable replacement map `mu` satisfying `IsMuLeftNormal`,
`<-lo- . -~lo||-> <= -||-> . <-lo-` holds at every accessible term `s`. -/
theorem lemma32_accessible_commute {F : Type} {R : TRS F} {mu : ReplacementMap F}
    (hwo : IsWeaklyOrthogonal R) (hus : IsUsableMap R mu) (hmln : IsMuLeftNormal R mu)
    {s t u : Term F} (hs : Accessible R s)
    (ht : NonLoParStep R s t) (hu : LoStep R s u) :
    CompRel (ParStep R) (fun x y => LoStep R y x) u t :=
  lemma32_hereditary_commute hwo hmln (redexActiveHereditary_of_accessible hus hs) ht hu

private theorem subStep_redStar_of_accessible {F : Type} {R : TRS F}
    {a b : Term F} (ha : Accessible R a) (hb : Accessible R b)
    (hred : RedStar (Step R) a b) :
    RedStar (SubStep R (Accessible R)) (Subtype.mk a ha) (Subtype.mk b hb) := by
  have hgen : forall {x y : Term F} (hx : Accessible R x) (hy : Accessible R y),
      RedStar (Step R) x y -> RedStar (SubStep R (Accessible R)) (Subtype.mk x hx) (Subtype.mk y hy) := by
    intro x y hx hy hxy
    induction hxy with
    | refl =>
      have heq : hx = hy := Subsingleton.elim hx hy
      subst heq; exact RedStar.refl _
    | @tail w z hxw hwz ih =>
      have hw : Accessible R w := accessible_redStar_closed hx hxw
      exact RedStar.tail (ih hw) hwz
  exact hgen ha hb hred

/-- **Accessible Lemma 21' (`[HM15-E3]`):**
On `SubTerm (Accessible R)`, `SubNonLoParStep <= (SubLoStep)+ . SubNonLoParStep . (SubLoStep)^-1 U =`. -/
theorem lemma32_accessible_lemma21 {F : Type} {R : TRS F} {mu : ReplacementMap F}
    (hwo : IsWeaklyOrthogonal R) (hus : IsUsableMap R mu) (hmln : IsMuLeftNormal R mu)
    {s t : SubTerm (Accessible R)} (h : SubNonLoParStep R (Accessible R) s t) :
    s = t \/ exists u v : SubTerm (Accessible R),
      RedPlus (SubLoStep R (Accessible R)) s u /\
      SubNonLoParStep R (Accessible R) u v /\
      SubLoStep R (Accessible R) t v :=
  sub_lemma21 hwo (fun ha hs => accessible_step_closed ha hs)
    (fun hs ht hu => lemma32_accessible_commute hwo hus hmln hs ht hu) h

/-- **Accessible Corollary 23:** On `SubTerm (Accessible R)`, `SubLoStep` quasi-commutes over
`SubStep`. -/
theorem lemma32_accessible_cor23_step {F : Type} {R : TRS F} {mu : ReplacementMap F}
    (hwo : IsWeaklyOrthogonal R) (hus : IsUsableMap R mu) (hmln : IsMuLeftNormal R mu) :
    QuasiCommutes (SubLoStep R (Accessible R)) (SubStep R (Accessible R)) :=
  sub_cor23_step hwo (fun ha hs => accessible_step_closed ha hs)
    (fun hs ht hu => lemma32_accessible_commute hwo hus hmln hs ht hu)

/-- **Accessible Corollary 24:** On `SubTerm (Accessible R)`,
`(SubStep)* <= (SubLoStep)* . (SubNonLoParStep)*`. -/
theorem lemma32_accessible_cor24 {F : Type} {R : TRS F} {mu : ReplacementMap F}
    (hwo : IsWeaklyOrthogonal R) (hus : IsUsableMap R mu) (hmln : IsMuLeftNormal R mu)
    {a c : SubTerm (Accessible R)} (h : RedStar (SubStep R (Accessible R)) a c) :
    CompRel (RedStar (SubLoStep R (Accessible R))) (RedStar (SubNonLoParStep R (Accessible R))) a c :=
  sub_cor24 hwo (fun ha hs => accessible_step_closed ha hs)
    (fun hs ht hu => lemma32_accessible_commute hwo hus hmln hs ht hu) h

/-- **Basic Normalization Theorem (Theorem 33 part 1):**
For every weakly orthogonal TRS `R` and arbitrary usable replacement map `mu` such that `R` is
`mu`-left-normal, the leftmost-outermost strategy `-lo->` is basically normalizing. -/
theorem theorem33_basically_normalizing {F : Type} {R : TRS F} {mu : ReplacementMap F}
    (hwo : IsWeaklyOrthogonal R) (hus : IsUsableMap R mu) (hmln : IsMuLeftNormal R mu) :
    IsBasicallyNormalizing R (LoStep R) := by
  intro s hs hnorm
  cases hnorm with | intro b hb =>
  have hs_acc : Accessible R s := accessible_of_isBasicTerm hs
  have hb_acc : Accessible R b := accessible_redStar_closed hs_acc hb.1
  have hnorm_sub : NormalizingAt (SubStep R (Accessible R)) (Subtype.mk s hs_acc) :=
    Exists.intro (Subtype.mk b hb_acc)
      (And.intro (subStep_redStar_of_accessible hs_acc hb_acc hb.1) (fun y hy => hb.2 y.1 hy))
  exact terminatingAt_loStep_of_subTerm (fun ha step => accessible_step_closed ha step)
    (sub_thm25_normalizing hwo (fun ha step => accessible_step_closed ha step)
      (fun hs' ht hu => lemma32_accessible_commute hwo hus hmln hs' ht hu)
      (Subtype.mk s hs_acc) hnorm_sub)

/-- **Theorem 33 (Hirokawa, Middeldorp, and Moser 2015, p. 218):**
For every weakly orthogonal TRS `R` and arbitrary usable replacement map `mu` such that `R` is
`mu`-left-normal, the leftmost-outermost strategy `-lo->` is basically hyper-normalizing. -/
theorem theorem33_basically_hyperNormalizing {F : Type} {R : TRS F} {mu : ReplacementMap F}
    (hwo : IsWeaklyOrthogonal R) (hus : IsUsableMap R mu) (hmln : IsMuLeftNormal R mu) :
    IsBasicallyHyperNormalizing R (LoStep R) := by
  intro s hs hnorm
  cases hnorm with | intro b hb =>
  have hs_acc : Accessible R s := accessible_of_isBasicTerm hs
  have hb_acc : Accessible R b := accessible_redStar_closed hs_acc hb.1
  have hnorm_sub : NormalizingAt (SubStep R (Accessible R)) (Subtype.mk s hs_acc) :=
    Exists.intro (Subtype.mk b hb_acc)
      (And.intro (subStep_redStar_of_accessible hs_acc hb_acc hb.1) (fun y hy => hb.2 y.1 hy))
  exact terminatingAt_relStep_of_subTerm (fun ha step => accessible_step_closed ha step)
    (sub_thm25 hwo (fun ha step => accessible_step_closed ha step)
      (fun hs' ht hu => lemma32_accessible_commute hwo hus hmln hs' ht hu)
      (Subtype.mk s hs_acc) hnorm_sub)

/-! ## Section 3: Example 30 (`R_sieve`) Witness -/

/-- Signature for Example 30 (Sieve of Eratosthenes, Introduction p. 209 and Section 4 p. 217). -/
inductive SieveSym : Type where
  | primes
  | sieve
  | fromSym
  | filter
  | take
  | s
  | zero
  | cons
  | nil
  deriving DecidableEq, Repr

/-- Encodes a natural number `n` as `s^n(0)` in `Term SieveSym`. -/
def sieveNat : Nat -> Term SieveSym
  | 0 => .app .zero []
  | n + 1 => .app .s [sieveNat n]

/-- Encodes a list of natural numbers `[n_1, ..., n_k]` as a `cons`/`nil` term. -/
def sieveList : List Nat -> Term SieveSym
  | [] => .app .nil []
  | x :: xs => .app .cons [sieveNat x, sieveList xs]

/-- Encodes the basic starting term `primes(s^n(0))`. -/
def sievePrimesTerm (n : Nat) : Term SieveSym :=
  .app .primes [sieveNat n]

/-- The 8-rule orthogonal Sieve of Eratosthenes TRS `R_sieve` (Introduction, p. 209). -/
def sieveTRS : TRS SieveSym :=
  [ { lhs := .app .primes [.var 0],
      rhs := .app .take [.var 0, .app .sieve [.app .fromSym [.app .s [.app .s [.app .zero []]]]]] },
    { lhs := .app .sieve [.app .cons [.app .zero [], .var 0]],
      rhs := .app .sieve [.var 0] },
    { lhs := .app .sieve [.app .cons [.app .s [.var 0], .var 1]],
      rhs := .app .cons [.app .s [.var 0], .app .sieve [.app .filter [.var 0, .var 1, .var 0]]] },
    { lhs := .app .fromSym [.var 0],
      rhs := .app .cons [.var 0, .app .fromSym [.app .s [.var 0]]] },
    { lhs := .app .filter [.app .zero [], .app .cons [.var 0, .var 1], .var 2],
      rhs := .app .cons [.app .zero [], .app .filter [.var 2, .var 1, .var 2]] },
    { lhs := .app .filter [.app .s [.var 0], .app .cons [.var 1, .var 2], .var 3],
      rhs := .app .cons [.var 1, .app .filter [.var 0, .var 2, .var 3]] },
    { lhs := .app .take [.app .zero [], .var 0],
      rhs := .app .nil [] },
    { lhs := .app .take [.app .s [.var 0], .app .cons [.var 1, .var 2]],
      rhs := .app .cons [.var 1, .app .take [.var 0, .var 2]] } ]

/-- Boolean representation of the usable replacement map of Example 30 (`0`-indexed:
`sieve -> {0}`, `filter -> {1}`, `take -> {1}`, `cons -> {1}`, all others empty). -/
def sieveMuB : SieveSym -> Nat -> Bool
  | .sieve, 0 => true
  | .filter, 1 => true
  | .take, 1 => true
  | .cons, 1 => true
  | _, _ => false

/-- Usable replacement map for `R_sieve` (Example 30, p. 217). -/
def sieveMu : ReplacementMap SieveSym :=
  fun f i => sieveMuB f i = true

/-- Computable decidability instance for `sieveMu f i`. -/
instance (f : SieveSym) (i : Nat) : Decidable (sieveMu f i) :=
  inferInstanceAs (Decidable (sieveMuB f i = true))

/-- Boolean classifier of defined symbols in `R_sieve` (`primes, sieve, fromSym, filter, take`). -/
def sieveIsDefB : SieveSym -> Bool
  | .primes => true
  | .sieve => true
  | .fromSym => true
  | .filter => true
  | .take => true
  | .s => false
  | .zero => false
  | .cons => false
  | .nil => false

/-- Characterization of `IsDefinedSym sieveTRS` via `sieveIsDefB`. -/
theorem sieve_isDefinedSym_iff {f : SieveSym} :
    IsDefinedSym sieveTRS f <-> sieveIsDefB f = true := by
  constructor
  . intro h
    cases h with | intro rl hrl =>
    cases hrl.2 with | intro args hargs =>
    have hm := hrl.1
    simp only [sieveTRS, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases hargs <;> rfl
  . intro hf
    cases f <;> simp [sieveIsDefB] at hf
    . exact Exists.intro (Rule.mk (.app .primes [.var 0])
        (.app .take [.var 0, .app .sieve [.app .fromSym [.app .s [.app .s [.app .zero []]]]]]))
        (And.intro (by simp [sieveTRS]) (Exists.intro [.var 0] rfl))
    . exact Exists.intro (Rule.mk (.app .sieve [.app .cons [.app .zero [], .var 0]])
        (.app .sieve [.var 0]))
        (And.intro (by simp [sieveTRS]) (Exists.intro _ rfl))
    . exact Exists.intro (Rule.mk (.app .fromSym [.var 0])
        (.app .cons [.var 0, .app .fromSym [.app .s [.var 0]]]))
        (And.intro (by simp [sieveTRS]) (Exists.intro _ rfl))
    . exact Exists.intro (Rule.mk (.app .filter [.app .zero [], .app .cons [.var 0, .var 1], .var 2])
        (.app .cons [.app .zero [], .app .filter [.var 2, .var 1, .var 2]]))
        (And.intro (by simp [sieveTRS]) (Exists.intro _ rfl))
    . exact Exists.intro (Rule.mk (.app .take [.app .zero [], .var 0])
        (.app .nil []))
        (And.intro (by simp [sieveTRS]) (Exists.intro _ rfl))

mutual
  private def sieveNoDefTermB : Term SieveSym -> Bool
    | .var _ => true
    | .app f args => !(sieveIsDefB f) && sieveNoDefListB args

  private def sieveNoDefListB : List (Term SieveSym) -> Bool
    | [] => true
    | t :: ts => sieveNoDefTermB t && sieveNoDefListB ts
end

private theorem sieveNoDefListB_mem :
    forall {args : List (Term SieveSym)}, sieveNoDefListB args = true ->
      forall {a : Term SieveSym}, Membership.mem args a -> sieveNoDefTermB a = true
  | [], _, _, ha => False.elim (List.not_mem_nil ha)
  | x :: xs, h, a, ha => by
    simp only [sieveNoDefListB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | hxs
    . exact h.1
    . exact sieveNoDefListB_mem h.2 hxs

private theorem sieveNoDefTermB_subterm :
    forall {t : Term SieveSym} {p : Pos} {f : SieveSym} {args : List (Term SieveSym)},
      sieveNoDefTermB t = true -> t.subterm? p = some (.app f args) -> sieveIsDefB f = false
  | .var _, [], _, _, _, hsub => by cases hsub
  | .var _, _ :: _, _, _, _, hsub => by simp [Term.subterm?] at hsub
  | .app g gargs, [], f, args, ht, hsub => by
    cases hsub
    simp only [sieveNoDefTermB, Bool.and_eq_true, Bool.not_eq_true'] at ht
    exact ht.1
  | .app g gargs, i :: p, f, args, ht, hsub => by
    simp only [sieveNoDefTermB, Bool.and_eq_true] at ht
    simp only [Term.subterm?] at hsub
    cases hi : gargs[i]? with
    | none => rw [hi] at hsub; cases hsub
    | some a =>
      rw [hi] at hsub
      exact sieveNoDefTermB_subterm (sieveNoDefListB_mem ht.2 (List.mem_of_getElem? hi)) hsub

/-- `sieveTRS` is a well-formed TRS. -/
theorem sieve_isTRS : IsTRS sieveTRS := by
  intro rl hrl
  simp only [sieveTRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine And.intro rfl fun x hx => ?_
  all_goals simp [Term.vars, Term.varsList] at hx |-
  . exact hx
  . exact hx
  . rcases hx with rfl | rfl | rfl <;> simp
  . exact hx
  . rcases hx with rfl | rfl | rfl <;> simp
  . rcases hx with rfl | rfl | rfl | rfl <;> simp
  . rcases hx with rfl | rfl | rfl <;> simp

/-- `sieveTRS` is left-linear. -/
theorem sieve_isLeftLinear : IsLeftLinear sieveTRS := by
  intro rl hrl
  simp only [sieveTRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Term.isLinear, Term.vars, Term.varsList]
  all_goals
    repeat
      refine NoDup.cons (fun h => ?_) ?_
      . simp at h
    exact NoDup.nil

/-- `sieveTRS` is orthogonal (no overlaps except identical rules at root). -/
theorem sieve_isOrthogonal : IsOrthogonal sieveTRS := by
  refine And.intro sieve_isTRS (And.intro sieve_isLeftLinear ?_)
  intro rl1 rl2 h1 h2 p0 s2 hs2 hnv sigma1 sigma2 heq
  have hdef1 : exists f1 args1, rl1.lhs = .app f1 args1 /\ sieveIsDefB f1 = true := by
    have hm := h1
    simp only [sieveTRS, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Exists.intro _ (Exists.intro _ (And.intro rfl rfl))
  have hprop2 : exists f2 args2, rl2.lhs = .app f2 args2 /\ sieveNoDefListB args2 = true := by
    have hm := h2
    simp only [sieveTRS, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Exists.intro _ (Exists.intro _ (And.intro rfl rfl))
  cases hdef1 with | intro f1 hf1 =>
  cases hf1 with | intro args1 hrl1 =>
  cases hprop2 with | intro f2 hf2 =>
  cases hf2 with | intro args2 hrl2 =>
  cases p0 with
  | cons i p' =>
    exfalso
    rw [hrl2.1] at hs2
    simp only [Term.subterm?] at hs2
    cases hi : args2[i]? with
    | none => rw [hi] at hs2; cases hs2
    | some a =>
      rw [hi] at hs2
      cases hs2_eq : s2 with
      | var _ => rw [hs2_eq] at hnv; cases hnv
      | app g gargs =>
        rw [hs2_eq] at hs2 heq
        have hg_false := sieveNoDefTermB_subterm (sieveNoDefListB_mem hrl2.2 (List.mem_of_getElem? hi)) hs2
        rw [hrl1.1, Term.subst_app, Term.subst_app] at heq
        cases (Term.app.inj heq).1
        rw [hrl1.2] at hg_false
        cases hg_false
  | nil =>
    cases hs2
    refine And.intro rfl ?_
    simp only [sieveTRS, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try rfl) <;>
      (simp only [Term.subst, Term.substList] at heq; cases heq)

/-- **Example 30 (`R_sieve`) Weak Orthogonality:** `sieveTRS` is weakly orthogonal. -/
theorem sieve_isWeaklyOrthogonal : IsWeaklyOrthogonal sieveTRS :=
  isWeaklyOrthogonal_of_isOrthogonal sieve_isOrthogonal

private theorem sieveCons_var_active_eq {c : Term SieveSym} {v : Nat} {p : Pos}
    (hvar : Pos.IsVarAt (.app .cons [c, .var v]) p)
    (hact : activePos sieveMu (.app .cons [c, .var v]) p) : p = [1] := by
  cases p with
  | nil => cases hvar with | intro _ h => cases h
  | cons i p' =>
    cases i with
    | zero => cases hact.1
    | succ i' =>
      cases i' with
      | zero =>
        cases p' with
        | nil => rfl
        | cons _ _ =>
          cases hact.2 with | intro a ha =>
          simp at ha
          rw [<- ha.1] at ha
          cases ha.2
      | succ _ =>
        cases hact.2 with | intro a ha =>
        simp at ha

private theorem sieveCons_active_cases {c : Term SieveSym} {v : Nat} {q : Pos}
    (hact : activePos sieveMu (.app .cons [c, .var v]) q) : q = [] \/ q = [1] := by
  cases q with
  | nil => exact Or.inl rfl
  | cons i q' =>
    cases i with
    | zero => cases hact.1
    | succ i' =>
      cases i' with
      | zero =>
        cases q' with
        | nil => exact Or.inr rfl
        | cons _ _ =>
          cases hact.2 with | intro a ha =>
          simp at ha
          rw [<- ha.1] at ha
          cases ha.2
      | succ _ =>
        cases hact.2 with | intro a ha =>
        simp at ha

private theorem sieve_mln_cons_child {f : SieveSym} {args : List (Term SieveSym)}
    {idx : Nat} {c : Term SieveSym} {v : Nat}
    (hidx : args[idx]? = some (.app .cons [c, .var v]))
    (honly : forall j, sieveMu f j -> j = idx) :
    IsMuLeftNormalTerm sieveMu (.app f args) := by
  intro p q hp hact_p hact_q hlo
  cases p with
  | nil => cases hp with | intro _ h => cases h
  | cons i p' =>
    have hi : i = idx := honly i hact_p.1
    subst i
    cases hact_p.2 with | intro a ha =>
    rw [hidx, Option.some.injEq] at ha
    rw [<- ha.1] at ha
    cases hp with | intro x hx =>
    simp only [Term.subterm?, hidx] at hx
    have hp' := sieveCons_var_active_eq (Exists.intro x hx) ha.2
    subst hp'
    cases q with
    | nil => cases hlo
    | cons j q' =>
      have hj : j = idx := honly j hact_q.1
      rw [hj] at hact_q hlo
      cases hact_q.2 with | intro b hb =>
      rw [hidx, Option.some.injEq] at hb
      rw [<- hb.1] at hb
      rcases sieveCons_active_cases hb.2 with rfl | rfl
      . cases hlo with
        | head_lt _ _ hlt => exact False.elim (Nat.lt_irrefl _ hlt)
        | cons_eq _ h => cases h
      . exact False.elim (Pos.ltLO_irrefl _ hlo)

/-- **Example 30 `mu`-Left-Normality:** `sieveTRS` is `sieveMu`-left-normal (Definition 29). -/
theorem sieve_isMuLeftNormal : IsMuLeftNormal sieveTRS sieveMu := by
  intro rl hrl
  simp only [sieveTRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  . intro p q hp hact_p _ _
    cases p with
    | nil => cases hp with | intro _ h => cases h
    | cons i _ => cases i with
      | zero => cases hact_p.1
      | succ _ => cases hact_p.2 with | intro _ h => simp at h
  . exact sieve_mln_cons_child (idx := 0) rfl (fun j hj => by cases j with | zero => rfl | succ _ => cases hj)
  . exact sieve_mln_cons_child (idx := 0) rfl (fun j hj => by cases j with | zero => rfl | succ _ => cases hj)
  . intro p q hp hact_p _ _
    cases p with
    | nil => cases hp with | intro _ h => cases h
    | cons i _ => cases i with
      | zero => cases hact_p.1
      | succ _ => cases hact_p.2 with | intro _ h => simp at h
  . exact sieve_mln_cons_child (idx := 1) rfl
      (fun j hj => by cases j with | zero => cases hj | succ j' => cases j' with | zero => rfl | succ _ => cases hj)
  . exact sieve_mln_cons_child (idx := 1) rfl
      (fun j hj => by cases j with | zero => cases hj | succ j' => cases j' with | zero => rfl | succ _ => cases hj)
  . intro p q hp hact_p hact_q hlo
    cases p with
    | nil => cases hp with | intro _ h => cases h
    | cons i p' =>
      cases i with
      | zero => cases hact_p.1
      | succ i' =>
        cases i' with
        | succ _ => cases hact_p.1
        | zero =>
          cases p' with
          | cons _ _ =>
            cases hact_p.2 with | intro a ha =>
            simp at ha; rw [<- ha.1] at ha; cases ha.2
          | nil =>
            cases q with
            | nil => cases hlo
            | cons j q' =>
              cases j with
              | zero => cases hact_q.1
              | succ j' =>
                cases j' with
                | succ _ => cases hact_q.1
                | zero =>
                  cases q' with
                  | nil => exact False.elim (Pos.ltLO_irrefl _ hlo)
                  | cons _ _ =>
                    cases hact_q.2 with | intro b hb =>
                    simp at hb; rw [<- hb.1] at hb; cases hb.2
  . exact sieve_mln_cons_child (idx := 1) rfl
      (fun j hj => by cases j with | zero => cases hj | succ j' => cases j' with | zero => rfl | succ _ => cases hj)

/-- **Example 30 Failure of Classical Left-Normality:** `sieveTRS` is NOT left-normal
(`take(s(n), x : y)` has `[0, 0] <lo [1]` with `n` at `[0, 0]` and `x : y` at `[1]`). -/
theorem sieve_not_leftNormal : Not (IsLeftNormalTRS sieveTRS) := by
  intro hln
  let rl : Rule SieveSym :=
    { lhs := .app .take [.app .s [.var 0], .app .cons [.var 1, .var 2]],
      rhs := .app .cons [.var 1, .app .take [.var 0, .var 2]] }
  have hmem : Membership.mem sieveTRS rl := by simp [sieveTRS, rl]
  have hvar := hln rl hmem [0, 0] [1] (Exists.intro 0 rfl) rfl (Pos.LtLO.head_lt [0] [] (by decide))
  cases hvar with | intro _ h => cases h

/-- `AllInactiveCtor R mu t` asserts that along every active path of `t`, every inactive child
position (`Not (mu f i)`) contains no defined symbols (`NoDefinedSym`). -/
def AllInactiveCtor {F : Type} (R : TRS F) (mu : ReplacementMap F) (t : Term F) : Prop :=
  forall p f args i a,
    activePos mu t p -> t.subterm? p = some (.app f args) -> args[i]? = some a ->
    Not (mu f i) -> NoDefinedSym R a

private theorem allInactiveCtor_app_intro {F : Type} {R : TRS F} {mu : ReplacementMap F}
    {f : F} {args : List (Term F)}
    (h : forall i (hi : i < args.length),
      (mu f i -> AllInactiveCtor R mu args[i]) /\
      (Not (mu f i) -> NoDefinedSym R args[i])) :
    AllInactiveCtor R mu (.app f args) := by
  intro p g gargs j a hact hsub hj hnot
  cases p with
  | nil =>
    cases hsub
    have hlt := lt_of_getElem?_eq_some hj
    have ha_eq : args[j] = a := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hj)
    rw [<- ha_eq]
    exact (h j hlt).2 hnot
  | cons k p' =>
    simp only [activePos] at hact
    cases hact.2 with | intro b hb =>
    have hlt := lt_of_getElem?_eq_some hb.1
    have hb_eq : args[k] = b := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hb.1)
    have hAll_b : AllInactiveCtor R mu b := by rw [<- hb_eq]; exact (h k hlt).1 hact.1
    simp only [Term.subterm?, hb.1] at hsub
    exact hAll_b p' g gargs j a hb.2 hsub hj hnot

private theorem allInactiveCtor_app_elim {F : Type} {R : TRS F} {mu : ReplacementMap F}
    {f : F} {args : List (Term F)} (hAll : AllInactiveCtor R mu (.app f args)) :
    forall i (hi : i < args.length),
      (mu f i -> AllInactiveCtor R mu args[i]) /\
      (Not (mu f i) -> NoDefinedSym R args[i]) := by
  intro i hi
  have hi_opt : args[i]? = some args[i] := List.getElem?_eq_getElem hi
  constructor
  . intro hmu p g gargs j a hact hsub hj hnot
    refine hAll (i :: p) g gargs j a (And.intro hmu (Exists.intro args[i] (And.intro hi_opt hact))) ?_ hj hnot
    simp only [Term.subterm?, hi_opt]
    exact hsub
  . intro hnot
    exact hAll [] f args i args[i] trivial rfl hi_opt hnot

/-- Every term with no defined symbols trivially satisfies `AllInactiveCtor R mu`. -/
theorem allInactiveCtor_of_noDefinedSym {F : Type} {R : TRS F} {mu : ReplacementMap F} :
    forall t : Term F, NoDefinedSym R t -> AllInactiveCtor R mu t := by
  refine Term.ind (P := fun t => NoDefinedSym R t -> AllInactiveCtor R mu t)
    (fun x _ p _ _ _ _ _ hsub => by cases p with | nil => cases hsub | cons _ _ => simp [Term.subterm?] at hsub)
    (fun f args ih hno => ?_)
  have hno_args := (noDefinedSym_app_iff.mp hno).2
  refine allInactiveCtor_app_intro fun i hi => ?_
  have hno_i := hno_args args[i] (List.getElem_mem hi)
  exact And.intro (fun _ => ih args[i] (List.getElem_mem hi) hno_i) (fun _ => hno_i)

/-- Every basic term satisfies `AllInactiveCtor R mu`. -/
theorem allInactiveCtor_of_isBasicTerm {F : Type} {R : TRS F} {mu : ReplacementMap F}
    {s : Term F} (hs : IsBasicTerm R s) : AllInactiveCtor R mu s := by
  cases isBasicTerm_iff.mp hs with | intro f hf =>
  cases hf with | intro args hargs =>
  rw [hargs.1]
  refine allInactiveCtor_app_intro fun i hi => ?_
  have hno_i := hargs.2.2 args[i] (List.getElem_mem hi)
  exact And.intro (fun _ => allInactiveCtor_of_noDefinedSym args[i] hno_i) (fun _ => hno_i)

/-- Every redex position in an `AllInactiveCtor` term of a well-formed TRS is active. -/
theorem activePos_of_allInactiveCtor {F : Type} {R : TRS F} {mu : ReplacementMap F}
    (htrs : IsTRS R) [forall f i, Decidable (mu f i)] :
    forall (p : Pos) {t : Term F}, AllInactiveCtor R mu t -> IsRedexAt R t p -> activePos mu t p
  | [], _, _, _ => trivial
  | i :: p', .var _, _, hred => by
    exfalso
    cases hred with | intro _ hrl =>
    cases hrl.2 with | intro _ hsig =>
    simp [Term.subterm?] at hsig
  | i :: p', .app f args, hAll, hred => by
    cases hred with | intro rl hrl =>
    cases hrl.2 with | intro sig hsig =>
    simp only [Term.subterm?] at hsig
    cases hi_opt : args[i]? with
    | none => rw [hi_opt] at hsig; cases hsig
    | some a =>
      rw [hi_opt] at hsig
      have hi : i < args.length := lt_of_getElem?_eq_some hi_opt
      have ha_eq : args[i] = a := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hi_opt)
      have hred_a : IsRedexAt R a p' := Exists.intro rl (And.intro hrl.1 (Exists.intro sig hsig))
      have hAll_elim := allInactiveCtor_app_elim hAll i hi
      by_cases hmu : mu f i
      . refine And.intro hmu (Exists.intro a (And.intro hi_opt ?_))
        have hAll_a : AllInactiveCtor R mu a := by rw [<- ha_eq]; exact hAll_elim.1 hmu
        exact activePos_of_allInactiveCtor htrs p' hAll_a hred_a
      . exfalso
        have hno_a : NoDefinedSym R a := by rw [<- ha_eq]; exact hAll_elim.2 hmu
        exact not_isRedexAt_of_noDefinedSym htrs hno_a hred_a

private theorem sieve_noDefinedSym_of_noDefTermB {t : Term SieveSym}
    (ht : sieveNoDefTermB t = true) : NoDefinedSym sieveTRS t := by
  intro p f args hsub hdef
  have hf_true := sieve_isDefinedSym_iff.mp hdef
  have hf_false := sieveNoDefTermB_subterm ht hsub
  rw [hf_true] at hf_false
  cases hf_false

private theorem sieve_noDefinedSym_s_inv {u : Term SieveSym}
    (h : NoDefinedSym sieveTRS (.app .s [u])) : NoDefinedSym sieveTRS u :=
  (noDefinedSym_app_iff.mp h).2 u (List.mem_cons_self ..)

private theorem sieve_allInactive_active {f : SieveSym} {args : List (Term SieveSym)}
    {i : Nat} {a : Term SieveSym} (hAll : AllInactiveCtor sieveTRS sieveMu (.app f args))
    (hi : args[i]? = some a) (hmu : sieveMu f i) : AllInactiveCtor sieveTRS sieveMu a := by
  have hlt := lt_of_getElem?_eq_some hi
  have ha_eq : args[i] = a := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hi)
  rw [<- ha_eq]
  exact (allInactiveCtor_app_elim hAll i hlt).1 hmu

private theorem sieve_allInactive_inactive {f : SieveSym} {args : List (Term SieveSym)}
    {i : Nat} {a : Term SieveSym} (hAll : AllInactiveCtor sieveTRS sieveMu (.app f args))
    (hi : args[i]? = some a) (hmu : Not (sieveMu f i)) : NoDefinedSym sieveTRS a := by
  have hlt := lt_of_getElem?_eq_some hi
  have ha_eq : args[i] = a := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hi)
  rw [<- ha_eq]
  exact (allInactiveCtor_app_elim hAll i hlt).2 hmu

private theorem sieve_allInactive_app1 {f : SieveSym} {a : Term SieveSym}
    (h0 : (sieveMu f 0 -> AllInactiveCtor sieveTRS sieveMu a) /\
          (Not (sieveMu f 0) -> NoDefinedSym sieveTRS a)) :
    AllInactiveCtor sieveTRS sieveMu (.app f [a]) := by
  refine allInactiveCtor_app_intro fun i hi => ?_
  cases i with
  | zero => exact h0
  | succ _ => simp at hi

private theorem sieve_allInactive_app2 {f : SieveSym} {a b : Term SieveSym}
    (h0 : (sieveMu f 0 -> AllInactiveCtor sieveTRS sieveMu a) /\
          (Not (sieveMu f 0) -> NoDefinedSym sieveTRS a))
    (h1 : (sieveMu f 1 -> AllInactiveCtor sieveTRS sieveMu b) /\
          (Not (sieveMu f 1) -> NoDefinedSym sieveTRS b)) :
    AllInactiveCtor sieveTRS sieveMu (.app f [a, b]) := by
  refine allInactiveCtor_app_intro fun i hi => ?_
  cases i with
  | zero => exact h0
  | succ i' =>
    cases i' with
    | zero => exact h1
    | succ _ => simp at hi; omega

private theorem sieve_allInactive_app3 {f : SieveSym} {a b c : Term SieveSym}
    (h0 : (sieveMu f 0 -> AllInactiveCtor sieveTRS sieveMu a) /\
          (Not (sieveMu f 0) -> NoDefinedSym sieveTRS a))
    (h1 : (sieveMu f 1 -> AllInactiveCtor sieveTRS sieveMu b) /\
          (Not (sieveMu f 1) -> NoDefinedSym sieveTRS b))
    (h2 : (sieveMu f 2 -> AllInactiveCtor sieveTRS sieveMu c) /\
          (Not (sieveMu f 2) -> NoDefinedSym sieveTRS c)) :
    AllInactiveCtor sieveTRS sieveMu (.app f [a, b, c]) := by
  refine allInactiveCtor_app_intro fun i hi => ?_
  cases i with
  | zero => exact h0
  | succ i' =>
    cases i' with
    | zero => exact h1
    | succ i'' =>
      cases i'' with
      | zero => exact h2
      | succ _ => simp at hi; omega

private theorem sieve_allInactiveCtor_stepAt :
    forall (p : Pos) {s t : Term SieveSym},
      AllInactiveCtor sieveTRS sieveMu s -> StepAt sieveTRS s p t ->
      AllInactiveCtor sieveTRS sieveMu t
  | [], s, t, hAll, hstep => by
    cases hstep with | intro rl hrl =>
    cases hrl.2 with | intro sig hsig =>
    simp only [Term.subterm?, Option.some.injEq] at hsig
    have hs_eq := hsig.1
    have ht_eq := hsig.2
    simp only [Term.replace] at ht_eq
    rw [hs_eq] at hAll
    rw [ht_eq]
    have hrl_mem := hrl.1
    simp only [sieveTRS, List.mem_cons, List.not_mem_nil, or_false] at hrl_mem
    rcases hrl_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    . have hsig0 : NoDefinedSym sieveTRS (sig 0) :=
        sieve_allInactive_inactive (i := 0) hAll rfl (by decide)
      have hss0 : NoDefinedSym sieveTRS (.app .s [.app .s [.app .zero []]]) :=
        sieve_noDefinedSym_of_noDefTermB (by decide)
      refine sieve_allInactive_app2
        (And.intro (fun h => by cases h) (fun _ => hsig0))
        (And.intro (fun _ => sieve_allInactive_app1 (And.intro (fun _ =>
          sieve_allInactive_app1 (And.intro (fun h => by cases h) (fun _ => hss0)))
          (fun h => False.elim (h rfl)))) (fun h => False.elim (h rfl)))
    . have hcons := sieve_allInactive_active (i := 0) hAll rfl rfl
      have hsig0 := sieve_allInactive_active (i := 1) hcons rfl rfl
      exact sieve_allInactive_app1 (And.intro (fun _ => hsig0) (fun h => False.elim (h rfl)))
    . have hcons := sieve_allInactive_active (i := 0) hAll rfl rfl
      have hs0 : NoDefinedSym sieveTRS (.app .s [sig 0]) :=
        sieve_allInactive_inactive (i := 0) hcons rfl (by decide)
      have hsig0 := sieve_noDefinedSym_s_inv hs0
      have hsig1 := sieve_allInactive_active (i := 1) hcons rfl rfl
      refine sieve_allInactive_app2
        (And.intro (fun h => by cases h) (fun _ => hs0))
        (And.intro (fun _ => sieve_allInactive_app1 (And.intro (fun _ =>
          sieve_allInactive_app3
            (And.intro (fun h => by cases h) (fun _ => hsig0))
            (And.intro (fun _ => hsig1) (fun h => False.elim (h rfl)))
            (And.intro (fun h => by cases h) (fun _ => hsig0)))
          (fun h => False.elim (h rfl)))) (fun h => False.elim (h rfl)))
    . have hsig0 := sieve_allInactive_inactive (i := 0) hAll rfl (by decide)
      have hssig0 : NoDefinedSym sieveTRS (.app .s [sig 0]) :=
        noDefinedSym_app_iff.mpr (And.intro (fun h => by
          have h1 := sieve_isDefinedSym_iff.mp h; cases h1)
          fun a ha => by
            simp only [List.mem_singleton] at ha
            rw [ha]; exact hsig0)
      refine sieve_allInactive_app2
        (And.intro (fun h => by cases h) (fun _ => hsig0))
        (And.intro (fun _ => sieve_allInactive_app1
          (And.intro (fun h => by cases h) (fun _ => hssig0))) (fun h => False.elim (h rfl)))
    . have hcons := sieve_allInactive_active (i := 1) hAll rfl rfl
      have hsig1 := sieve_allInactive_active (i := 1) hcons rfl rfl
      have hsig2 := sieve_allInactive_inactive (i := 2) hAll rfl (by decide)
      have hz : NoDefinedSym sieveTRS (.app .zero []) := sieve_noDefinedSym_of_noDefTermB (by decide)
      refine sieve_allInactive_app2
        (And.intro (fun h => by cases h) (fun _ => hz))
        (And.intro (fun _ => sieve_allInactive_app3
          (And.intro (fun h => by cases h) (fun _ => hsig2))
          (And.intro (fun _ => hsig1) (fun h => False.elim (h rfl)))
          (And.intro (fun h => by cases h) (fun _ => hsig2))) (fun h => False.elim (h rfl)))
    . have hs0 : NoDefinedSym sieveTRS (.app .s [sig 0]) :=
        sieve_allInactive_inactive (i := 0) hAll rfl (by decide)
      have hsig0 := sieve_noDefinedSym_s_inv hs0
      have hcons := sieve_allInactive_active (i := 1) hAll rfl rfl
      have hsig1 := sieve_allInactive_inactive (i := 0) hcons rfl (by decide)
      have hsig2 := sieve_allInactive_active (i := 1) hcons rfl rfl
      have hsig3 := sieve_allInactive_inactive (i := 2) hAll rfl (by decide)
      refine sieve_allInactive_app2
        (And.intro (fun h => by cases h) (fun _ => hsig1))
        (And.intro (fun _ => sieve_allInactive_app3
          (And.intro (fun h => by cases h) (fun _ => hsig0))
          (And.intro (fun _ => hsig2) (fun h => False.elim (h rfl)))
          (And.intro (fun h => by cases h) (fun _ => hsig3))) (fun h => False.elim (h rfl)))
    . exact allInactiveCtor_of_noDefinedSym (.app .nil []) (sieve_noDefinedSym_of_noDefTermB (by decide))
    . have hs0 : NoDefinedSym sieveTRS (.app .s [sig 0]) :=
        sieve_allInactive_inactive (i := 0) hAll rfl (by decide)
      have hsig0 := sieve_noDefinedSym_s_inv hs0
      have hcons := sieve_allInactive_active (i := 1) hAll rfl rfl
      have hsig1 := sieve_allInactive_inactive (i := 0) hcons rfl (by decide)
      have hsig2 := sieve_allInactive_active (i := 1) hcons rfl rfl
      refine sieve_allInactive_app2
        (And.intro (fun h => by cases h) (fun _ => hsig1))
        (And.intro (fun _ => sieve_allInactive_app2
          (And.intro (fun h => by cases h) (fun _ => hsig0))
          (And.intro (fun _ => hsig2) (fun h => False.elim (h rfl)))) (fun h => False.elim (h rfl)))
  | i :: p', .var _, _, _, hstep => by
    exfalso
    cases hstep with | intro _ hrl =>
    cases hrl.2 with | intro _ hsig =>
    simp [Term.subterm?] at hsig
  | i :: p', .app f args, t, hAll, hstep => by
    cases hstep with | intro rl hrl =>
    cases hrl.2 with | intro sig hsig =>
    have hsub := hsig.1
    simp only [Term.subterm?] at hsub
    cases hi_opt : args[i]? with
    | none => rw [hi_opt] at hsub; cases hsub
    | some a =>
      rw [hi_opt] at hsub
      have hi : i < args.length := lt_of_getElem?_eq_some hi_opt
      have ha_eq : args[i] = a := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hi_opt)
      have hstep_a : StepAt sieveTRS a p' (a.replace p' (rl.rhs.subst sig)) :=
        Exists.intro rl (And.intro hrl.1 (Exists.intro sig (And.intro hsub rfl)))
      have hAll_elim := allInactiveCtor_app_elim hAll i hi
      have hmu : sieveMu f i := by
        by_cases h : sieveMu f i
        . exact h
        . exfalso
          have hno_a : NoDefinedSym sieveTRS a := by rw [<- ha_eq]; exact hAll_elim.2 h
          exact not_isRedexAt_of_noDefinedSym sieve_isTRS hno_a hstep_a.isRedexAt
      have hAll_a : AllInactiveCtor sieveTRS sieveMu a := by
        rw [<- ha_eq]; exact hAll_elim.1 hmu
      have hAll_b := sieve_allInactiveCtor_stepAt p' hAll_a hstep_a
      rw [hsig.2, Term.replace, hi_opt]
      refine allInactiveCtor_app_intro fun j hj => ?_
      by_cases hji : j = i
      . subst hji
        simp only [List.getElem_set_self]
        exact And.intro (fun _ => hAll_b) (fun h => False.elim (h hmu))
      . simp only [List.getElem_set_ne (Ne.symm hji)]
        exact allInactiveCtor_app_elim hAll j (by simp at hj; exact hj)

private theorem sieve_allInactiveCtor_redStar {s t : Term SieveSym}
    (hs : AllInactiveCtor sieveTRS sieveMu s) (hred : RedStar (Step sieveTRS) s t) :
    AllInactiveCtor sieveTRS sieveMu t := by
  induction hred with
  | refl => exact hs
  | tail _ hstep ih =>
    cases hstep with | intro q hq =>
    exact sieve_allInactiveCtor_stepAt q ih hq

/-- **Example 30 Usable Replacement Map:** `sieveMu` is usable for `sieveTRS` (Definition 28). -/
theorem sieve_isUsableMap : IsUsableMap sieveTRS sieveMu := by
  intro t p hacc hred
  cases hacc with | intro s hs =>
  have hAll_t := sieve_allInactiveCtor_redStar (allInactiveCtor_of_isBasicTerm hs.1) hs.2
  exact activePos_of_allInactiveCtor sieve_isTRS p hAll_t hred

private def sieveMatchZero? : Term SieveSym -> Bool
  | .app .zero [] => true
  | _ => false

private def sieveMatchSucc? : Term SieveSym -> Option (Term SieveSym)
  | .app .s [x] => some x
  | _ => none

private def sieveMatchCons? : Term SieveSym -> Option (Prod (Term SieveSym) (Term SieveSym))
  | .app .cons [a, b] => some (a, b)
  | _ => none

private theorem sieveMatchZero?_eq : forall {t : Term SieveSym}, sieveMatchZero? t = true -> t = .app .zero []
  | .app .zero [], _ => rfl
  | .var _, h | .app .primes _, h | .app .sieve _, h | .app .fromSym _, h
  | .app .filter _, h | .app .take _, h | .app .s _, h | .app .cons _, h | .app .nil _, h
  | .app .zero (_ :: _), h => by cases h

private theorem sieveMatchSucc?_eq : forall {t x : Term SieveSym}, sieveMatchSucc? t = some x -> t = .app .s [x]
  | .app .s [y], x, h => by cases h; rfl
  | .var _, _, h | .app .primes _, _, h | .app .sieve _, _, h | .app .fromSym _, _, h
  | .app .filter _, _, h | .app .take _, _, h | .app .zero _, _, h | .app .cons _, _, h | .app .nil _, _, h
  | .app .s [], _, h | .app .s (_ :: _ :: _), _, h => by cases h

private theorem sieveMatchCons?_eq {t a b : Term SieveSym}
    (h : sieveMatchCons? t = some (a, b)) : t = .app .cons [a, b] := by
  cases t with
  | var _ => cases h
  | app f args =>
    cases f with
    | cons =>
      cases args with
      | nil => cases h
      | cons a' rest =>
        cases rest with
        | nil => cases h
        | cons b' tail =>
          cases tail with
          | nil => cases h; rfl
          | cons _ _ => cases h
    | primes | sieve | fromSym | filter | take | s | zero | nil => cases h

/-- Root redex contraction for `sieveTRS`, returning `some rhs` iff `t` is a root redex. -/
def sieveRootRedex? : Term SieveSym -> Option (Term SieveSym)
  | .var _ => none
  | .app .primes [n] =>
    some (.app .take [n, .app .sieve [.app .fromSym [.app .s [.app .s [.app .zero []]]]]])
  | .app .sieve [arg] =>
    match sieveMatchCons? arg with
    | some (hd, tl) =>
      if sieveMatchZero? hd then some (.app .sieve [tl])
      else match sieveMatchSucc? hd with
        | some x => some (.app .cons [.app .s [x], .app .sieve [.app .filter [x, tl, x]]])
        | none => none
    | none => none
  | .app .fromSym [x] =>
    some (.app .cons [x, .app .fromSym [.app .s [x]]])
  | .app .filter [a, b, w] =>
    match sieveMatchCons? b with
    | some (y, z) =>
      if sieveMatchZero? a then some (.app .cons [.app .zero [], .app .filter [w, z, w]])
      else match sieveMatchSucc? a with
        | some x => some (.app .cons [y, .app .filter [x, z, w]])
        | none => none
    | none => none
  | .app .take [a, b] =>
    if sieveMatchZero? a then some (.app .nil [])
    else match sieveMatchSucc? a, sieveMatchCons? b with
      | some n, some (x, y) => some (.app .cons [x, .app .take [n, y]])
      | _, _ => none
  | .app _ _ => none

private theorem sieveRootRedex?_sound :
    forall {t u : Term SieveSym}, sieveRootRedex? t = some u -> StepAt sieveTRS t [] u
  | .var _, _, h => by cases h
  | .app .primes args, u, h => by
    match args with
    | [n] =>
      cases h
      exact Exists.intro (Rule.mk (.app .primes [.var 0])
          (.app .take [.var 0, .app .sieve [.app .fromSym [.app .s [.app .s [.app .zero []]]]]]))
        (And.intro (by simp [sieveTRS]) (Exists.intro (fun _ => n) (And.intro rfl rfl)))
    | [] | _ :: _ :: _ => cases h
  | .app .sieve args, u, h => by
    match args with
    | [arg] =>
      simp only [sieveRootRedex?] at h
      cases hc : sieveMatchCons? arg with
      | none => rw [hc] at h; cases h
      | some p =>
        rw [hc] at h; dsimp only at h
        have harg := sieveMatchCons?_eq hc
        subst harg
        cases hz : sieveMatchZero? p.1 with
        | true =>
          simp only [hz, ite_true] at h; cases h
          rw [sieveMatchZero?_eq hz]
          exact Exists.intro (Rule.mk (.app .sieve [.app .cons [.app .zero [], .var 0]])
              (.app .sieve [.var 0]))
            (And.intro (by simp [sieveTRS]) (Exists.intro (fun _ => p.2) (And.intro rfl rfl)))
        | false =>
          simp only [hz] at h
          cases hs : sieveMatchSucc? p.1 with
          | none => rw [hs] at h; cases h
          | some x =>
            rw [hs] at h; dsimp only at h; cases h
            rw [sieveMatchSucc?_eq hs]
            exact Exists.intro (Rule.mk (.app .sieve [.app .cons [.app .s [.var 0], .var 1]])
                (.app .cons [.app .s [.var 0], .app .sieve [.app .filter [.var 0, .var 1, .var 0]]]))
              (And.intro (by simp [sieveTRS])
                (Exists.intro (fun k => if k = 0 then x else p.2) (And.intro rfl rfl)))
    | [] | _ :: _ :: _ => cases h
  | .app .fromSym args, u, h => by
    match args with
    | [x] =>
      cases h
      exact Exists.intro (Rule.mk (.app .fromSym [.var 0])
          (.app .cons [.var 0, .app .fromSym [.app .s [.var 0]]]))
        (And.intro (by simp [sieveTRS]) (Exists.intro (fun _ => x) (And.intro rfl rfl)))
    | [] | _ :: _ :: _ => cases h
  | .app .filter args, u, h => by
    match args with
    | [a, b, w] =>
      simp only [sieveRootRedex?] at h
      cases hc : sieveMatchCons? b with
      | none => rw [hc] at h; cases h
      | some p =>
        rw [hc] at h; dsimp only at h
        rw [sieveMatchCons?_eq hc]
        cases hz : sieveMatchZero? a with
        | true =>
          simp only [hz, ite_true] at h; cases h
          rw [sieveMatchZero?_eq hz]
          exact Exists.intro (Rule.mk (.app .filter [.app .zero [], .app .cons [.var 0, .var 1], .var 2])
              (.app .cons [.app .zero [], .app .filter [.var 2, .var 1, .var 2]]))
            (And.intro (by simp [sieveTRS])
              (Exists.intro (fun k => if k = 0 then p.1 else if k = 1 then p.2 else w) (And.intro rfl rfl)))
        | false =>
          simp only [hz] at h
          cases hs : sieveMatchSucc? a with
          | none => rw [hs] at h; cases h
          | some x =>
            rw [hs] at h; dsimp only at h; cases h
            rw [sieveMatchSucc?_eq hs]
            exact Exists.intro (Rule.mk (.app .filter [.app .s [.var 0], .app .cons [.var 1, .var 2], .var 3])
                (.app .cons [.var 1, .app .filter [.var 0, .var 2, .var 3]]))
              (And.intro (by simp [sieveTRS])
                (Exists.intro (fun k => if k = 0 then x else if k = 1 then p.1 else if k = 2 then p.2 else w)
                  (And.intro rfl rfl)))
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases h
  | .app .take args, u, h => by
    match args with
    | [a, b] =>
      simp only [sieveRootRedex?] at h
      cases hz : sieveMatchZero? a with
      | true =>
        simp only [hz, ite_true] at h; cases h
        rw [sieveMatchZero?_eq hz]
        exact Exists.intro (Rule.mk (.app .take [.app .zero [], .var 0]) (.app .nil []))
          (And.intro (by simp [sieveTRS]) (Exists.intro (fun _ => b) (And.intro rfl rfl)))
      | false =>
        simp only [hz] at h
        cases hs : sieveMatchSucc? a with
        | none => rw [hs] at h; cases h
        | some n =>
          rw [hs] at h
          cases hc : sieveMatchCons? b with
          | none => rw [hc] at h; cases h
          | some p =>
            rw [hc] at h; dsimp only at h; cases h
            rw [sieveMatchSucc?_eq hs, sieveMatchCons?_eq hc]
            exact Exists.intro (Rule.mk (.app .take [.app .s [.var 0], .app .cons [.var 1, .var 2]])
                (.app .cons [.var 1, .app .take [.var 0, .var 2]]))
              (And.intro (by simp [sieveTRS])
                (Exists.intro (fun k => if k = 0 then n else if k = 1 then p.1 else p.2) (And.intro rfl rfl)))
    | [] | [_] | _ :: _ :: _ :: _ => cases h
  | .app .s _, _, h | .app .zero _, _, h | .app .cons _, _, h | .app .nil _, _, h => by cases h

private theorem sieveRootRedex?_none_not_isRedexAt {t : Term SieveSym}
    (hnone : sieveRootRedex? t = none) : Not (IsRedexAt sieveTRS t []) := by
  intro hred
  cases hred with | intro rl hrl =>
  cases hrl.2 with | intro sig hsig =>
  simp only [Term.subterm?, Option.some.injEq] at hsig
  rw [hsig] at hnone
  have hm := hrl.1
  simp only [sieveTRS, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Term.subst, Term.substList, sieveRootRedex?, sieveMatchZero?, sieveMatchSucc?, sieveMatchCons?] at hnone

mutual
  /-- Computable leftmost-outermost one-step evaluator for `sieveTRS`. -/
  def sieveLoStep? : Term SieveSym -> Option (Term SieveSym)
    | .var _ => none
    | .app f args =>
      match sieveRootRedex? (.app f args) with
      | some u => some u
      | none =>
        match sieveLoStepArgs? args with
        | some args' => some (.app f args')
        | none => none

  /-- Left-to-right argument-list helper for `sieveLoStep?`. -/
  def sieveLoStepArgs? : List (Term SieveSym) -> Option (List (Term SieveSym))
    | [] => none
    | a :: rest =>
      match sieveLoStep? a with
      | some a' => some (a' :: rest)
      | none =>
        match sieveLoStepArgs? rest with
        | some rest' => some (a :: rest')
        | none => none
end

/-- Multi-step bounded leftmost-outermost evaluator for `sieveTRS`. -/
def sieveRunLo : Nat -> Term SieveSym -> Term SieveSym
  | 0, t => t
  | k + 1, t =>
    match sieveLoStep? t with
    | some u => sieveRunLo k u
    | none => t

private theorem sieve_stepAt_app_cons {R : TRS SieveSym} {f : SieveSym}
    {args : List (Term SieveSym)} {j : Nat} {a b : Term SieveSym} {pj : Pos}
    (hj : args[j]? = some a) (hstep : StepAt R a pj b) :
    StepAt R (.app f args) (j :: pj) (.app f (args.set j b)) := by
  have hsub : (Term.app f args).subterm? [j] = some a := by simp [Term.subterm?, hj]
  have hctx := stepAt_replace_ctx hsub hstep
  simpa [Term.replace, hj] using hctx

private theorem sieve_isRedexAt_app_cons_inv {R : TRS SieveSym} {f : SieveSym}
    {args : List (Term SieveSym)} {k : Nat} {q' : Pos}
    (h : IsRedexAt R (.app f args) (k :: q')) :
    exists a, args[k]? = some a /\ IsRedexAt R a q' := by
  cases h with | intro rl hrl =>
  cases hrl.2 with | intro sig hsig =>
  simp only [Term.subterm?] at hsig
  cases hk : args[k]? with
  | none => rw [hk] at hsig; cases hsig
  | some a =>
    rw [hk] at hsig
    exact Exists.intro a (And.intro rfl (Exists.intro rl (And.intro hrl.1 (Exists.intro sig hsig))))

private theorem sieveLoStepArgs?_spec :
    forall (args : List (Term SieveSym)),
      (forall a, Membership.mem args a ->
        (forall u, sieveLoStep? a = some u -> LoStep sieveTRS a u) /\
        (sieveLoStep? a = none -> forall q, Not (IsRedexAt sieveTRS a q))) ->
      (forall args', sieveLoStepArgs? args = some args' ->
        exists j a b pj, args[j]? = some a /\ LoStepAt sieveTRS a pj b /\ args' = args.set j b /\
          forall i, i < j -> forall ai q, args[i]? = some ai -> Not (IsRedexAt sieveTRS ai q)) /\
      (sieveLoStepArgs? args = none ->
        forall (i : Nat) ai q, args[i]? = some ai -> Not (IsRedexAt sieveTRS ai q))
  | [], _ =>
    And.intro (fun _ h => by cases h) (fun _ i _ _ hi => by simp at hi)
  | a :: rest, hargs => by
    have ha_spec := hargs a (List.mem_cons_self ..)
    have ih := sieveLoStepArgs?_spec rest (fun b hb => hargs b (List.mem_cons_of_mem _ hb))
    constructor
    . intro args' h
      simp only [sieveLoStepArgs?] at h
      cases ha : sieveLoStep? a with
      | some a' =>
        rw [ha] at h; cases h
        cases ha_spec.1 a' ha with | intro pj hpj =>
        refine Exists.intro 0 (Exists.intro a (Exists.intro a' (Exists.intro pj
          (And.intro rfl (And.intro hpj (And.intro rfl fun i hi => by omega))))))
      | none =>
        rw [ha] at h
        cases hrest : sieveLoStepArgs? rest with
        | none => rw [hrest] at h; cases h
        | some rest' =>
          rw [hrest] at h; cases h
          cases ih.1 rest' hrest with | intro j hj =>
          cases hj with | intro aj haj =>
          cases haj with | intro bj hbj =>
          cases hbj with | intro pj hpj =>
          refine Exists.intro (j + 1) (Exists.intro aj (Exists.intro bj (Exists.intro pj
            (And.intro hpj.1 (And.intro hpj.2.1 (And.intro (congrArg (a :: .) hpj.2.2.1) ?_))))))
          intro i hi ai q hai
          cases i with
          | zero => cases hai; exact ha_spec.2 ha q
          | succ i' => exact hpj.2.2.2 i' (Nat.lt_of_succ_lt_succ hi) ai q hai
    . intro h i ai q hai
      simp only [sieveLoStepArgs?] at h
      cases ha : sieveLoStep? a with
      | some _ => rw [ha] at h; cases h
      | none =>
        rw [ha] at h
        cases hrest : sieveLoStepArgs? rest with
        | some _ => rw [hrest] at h; cases h
        | none =>
          cases i with
          | zero => cases hai; exact ha_spec.2 ha q
          | succ i' => exact ih.2 hrest i' ai q hai

private theorem sieveLoStep?_spec :
    forall t : Term SieveSym,
      (forall u, sieveLoStep? t = some u -> LoStep sieveTRS t u) /\
      (sieveLoStep? t = none -> forall q, Not (IsRedexAt sieveTRS t q)) := by
  refine Term.ind (P := fun t =>
      (forall u, sieveLoStep? t = some u -> LoStep sieveTRS t u) /\
      (sieveLoStep? t = none -> forall q, Not (IsRedexAt sieveTRS t q)))
    (fun x => And.intro (fun _ h => by cases h) (fun _ q hred => by
      cases hred with | intro rl hrl =>
      cases hrl.2 with | intro sig hsig =>
      cases q with
      | nil =>
        have hnv := (sieve_isTRS rl hrl.1).1
        cases hl : rl.lhs with
        | var _ => rw [hl] at hnv; cases hnv
        | app _ _ => rw [hl, Term.subst_app] at hsig; cases hsig
      | cons _ _ => simp [Term.subterm?] at hsig))
    (fun f args ih => ?_)
  constructor
  . intro u h
    simp only [sieveLoStep?] at h
    cases hroot : sieveRootRedex? (.app f args) with
    | some r =>
      rw [hroot] at h; cases h
      refine Exists.intro [] (And.intro (And.intro (sieveRootRedex?_sound hroot).isRedexAt ?_)
        (sieveRootRedex?_sound hroot))
      intro q _
      cases q with
      | nil => exact Or.inl rfl
      | cons _ _ => exact Or.inr (Pos.LtLO.nil_lt (fun e => by cases e))
    | none =>
      rw [hroot] at h
      cases hargs : sieveLoStepArgs? args with
      | none => rw [hargs] at h; cases h
      | some args' =>
        rw [hargs] at h; cases h
        cases (sieveLoStepArgs?_spec args ih).1 args' hargs with | intro j hj =>
        cases hj with | intro aj haj =>
        cases haj with | intro bj hbj =>
        cases hbj with | intro pj hpj =>
        have hstep_j := sieve_stepAt_app_cons (f := f) hpj.1 hpj.2.1.2
        rw [<- hpj.2.2.1] at hstep_j
        refine Exists.intro (j :: pj) (And.intro (And.intro hstep_j.isRedexAt ?_) hstep_j)
        intro q hq
        cases q with
        | nil => exact False.elim (sieveRootRedex?_none_not_isRedexAt hroot hq)
        | cons k q' =>
          cases sieve_isRedexAt_app_cons_inv hq with | intro ak hak =>
          rcases Nat.lt_trichotomy k j with hlt | rfl | hgt
          . exact False.elim (hpj.2.2.2 k hlt ak q' hak.1 hak.2)
          . rw [hpj.1, Option.some.injEq] at hak
            rw [<- hak.1] at hak
            rcases hpj.2.1.1.2 q' hak.2 with rfl | hlo_q'
            . exact Or.inl rfl
            . exact Or.inr (Pos.LtLO.cons_eq k hlo_q')
          . exact Or.inr (Pos.LtLO.head_lt pj q' hgt)
  . intro h q hq
    simp only [sieveLoStep?] at h
    cases hroot : sieveRootRedex? (.app f args) with
    | some _ => rw [hroot] at h; cases h
    | none =>
      rw [hroot] at h
      cases hargs : sieveLoStepArgs? args with
      | some _ => rw [hargs] at h; cases h
      | none =>
        cases q with
        | nil => exact sieveRootRedex?_none_not_isRedexAt hroot hq
        | cons k q' =>
          cases sieve_isRedexAt_app_cons_inv hq with | intro ak hak =>
          exact (sieveLoStepArgs?_spec args ih).2 hargs k ak q' hak.1 hak.2

/-- Every `sieveLoStep?` output witnesses a leftmost-outermost step of `sieveTRS`. -/
theorem sieveLoStep?_sound {t u : Term SieveSym} (h : sieveLoStep? t = some u) :
    LoStep sieveTRS t u :=
  (sieveLoStep?_spec t).1 u h

/-- If `sieveLoStep? t = none`, then `t` is a normal form of `sieveTRS`. -/
theorem sieveLoStep?_none_isNormalForm {t : Term SieveSym} (h : sieveLoStep? t = none) :
    IsNormalForm (Step sieveTRS) t := by
  intro u hu
  cases hu with | intro q hq =>
  exact (sieveLoStep?_spec t).2 h q hq.isRedexAt

/-- Every `sieveRunLo k t` evaluation witnesses a `RedStar (LoStep sieveTRS)` derivation. -/
theorem sieveRunLo_sound :
    forall (k : Nat) (t : Term SieveSym), RedStar (LoStep sieveTRS) t (sieveRunLo k t)
  | 0, t => RedStar.refl t
  | k + 1, t => by
    simp only [sieveRunLo]
    cases hs : sieveLoStep? t with
    | none => exact RedStar.refl t
    | some u => exact RedStar.head (sieveLoStep?_sound hs) (sieveRunLo_sound k u)

/-- **Example 30 Executable Evaluation (`18` `-lo->` steps):**
`primes(3)` reduces under leftmost-outermost reduction to `[2, 3, 5]`. -/
theorem sieve_primes3_eval :
    RedStar (LoStep sieveTRS) (sievePrimesTerm 3) (sieveList [2, 3, 5]) := by
  have h : sieveRunLo 18 (sievePrimesTerm 3) = sieveList [2, 3, 5] := rfl
  rw [<- h]
  exact sieveRunLo_sound 18 (sievePrimesTerm 3)

/-- `[2, 3, 5]` is a normal form of `sieveTRS`. -/
theorem sieve_list235_isNormalForm : IsNormalForm (Step sieveTRS) (sieveList [2, 3, 5]) :=
  sieveLoStep?_none_isNormalForm rfl

/-- `primes(3)` is a basic term of `sieveTRS`. -/
theorem sieve_primes3_isBasic : IsBasicTerm sieveTRS (sievePrimesTerm 3) := by
  refine isBasicTerm_iff.mpr (Exists.intro .primes (Exists.intro [sieveNat 3]
    (And.intro rfl (And.intro (sieve_isDefinedSym_iff.mpr rfl) ?_))))
  intro a ha
  simp only [List.mem_singleton] at ha
  rw [ha]
  exact sieve_noDefinedSym_of_noDefTermB rfl

/-- **Example 30 Hyper-Normalization Synthesis:**
`primes(3)` is `(LoStep sieveTRS) / (Step sieveTRS)`-terminating by `Theorem 33`. -/
theorem sieve_primes3_hyperNormalizing :
    TerminatingAt (RelStep (LoStep sieveTRS) (Step sieveTRS)) (sievePrimesTerm 3) := by
  have hnorm : NormalizingAt (Step sieveTRS) (sievePrimesTerm 3) :=
    Exists.intro (sieveList [2, 3, 5])
      (And.intro (RedStar.mono (fun _ _ h => loStep_sub_step h) sieve_primes3_eval)
        sieve_list235_isNormalForm)
  exact theorem33_basically_hyperNormalizing sieve_isWeaklyOrthogonal sieve_isUsableMap
    sieve_isMuLeftNormal (sievePrimesTerm 3) sieve_primes3_isBasic hnorm

/-! ## Section 4: Sharpness / Refutation Controls and Master Atlas -/

private theorem not_terminatingAt_of_self_step {alpha : Type} {R : ARS alpha} {a : alpha}
    (hstep : R a a) : Not (TerminatingAt R a) := by
  intro hacc
  have hgen : forall x : alpha, TerminatingAt R x -> x = a -> False := by
    intro x hx
    induction hx with
    | intro y _ ih =>
      intro hy
      subst y
      exact ih a hstep rfl
  exact hgen a hacc rfl

/-- Signature for Control 1 (`NC-3`): `{ a -> a, b -> c, f(x, c) -> d }`. -/
inductive NC3Sym : Type where
  | a
  | b
  | c
  | d
  | f
  deriving DecidableEq, Repr

/-- Non-left-normal orthogonal TRS `{ a -> a, b -> c, f(x, c) -> d }` breaking
normalization of the leftmost-outermost strategy. -/
def nc3TRS : TRS NC3Sym :=
  [ { lhs := .app .a [], rhs := .app .a [] },
    { lhs := .app .b [], rhs := .app .c [] },
    { lhs := .app .f [.var 0, .app .c []], rhs := .app .d [] } ]

/-- Witness starting term `f(a, b)` for Control 1 (`NC-3`). -/
def nc3Start : Term NC3Sym :=
  .app .f [.app .a [], .app .b []]

/-- `nc3TRS` is orthogonal (hence weakly orthogonal). -/
theorem nc3_isWeaklyOrthogonal : IsWeaklyOrthogonal nc3TRS := by
  refine isWeaklyOrthogonal_of_isOrthogonal (And.intro ?_ (And.intro ?_ ?_))
  . intro rl hrl
    simp only [nc3TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl | rfl <;>
      exact And.intro rfl (fun _ hx => by simp [Term.vars, Term.varsList] at hx)
  . intro rl hrl
    simp only [nc3TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl | rfl
    . exact NoDup.nil
    . exact NoDup.nil
    . exact NoDup.cons List.not_mem_nil NoDup.nil
  . intro rl1 rl2 h1 h2 p0 s2 hs2 hnv sigma1 sigma2 heq
    simp only [nc3TRS, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h2 with rfl | rfl | rfl
    . cases p0 with
      | cons _ _ => simp [Term.subterm?] at hs2
      | nil =>
        cases hs2
        rcases h1 with rfl | rfl | rfl
        . exact And.intro rfl rfl
        . simp [Term.subst, Term.substList] at heq
        . simp [Term.subst, Term.substList] at heq
    . cases p0 with
      | cons _ _ => simp [Term.subterm?] at hs2
      | nil =>
        cases hs2
        rcases h1 with rfl | rfl | rfl
        . simp [Term.subst, Term.substList] at heq
        . exact And.intro rfl rfl
        . simp [Term.subst, Term.substList] at heq
    . match p0 with
      | [] =>
        cases hs2
        rcases h1 with rfl | rfl | rfl
        . simp [Term.subst, Term.substList] at heq
        . simp [Term.subst, Term.substList] at heq
        . exact And.intro rfl rfl
      | [0] => simp [Term.subterm?] at hs2; subst hs2; cases hnv
      | [1] =>
        cases hs2
        rcases h1 with rfl | rfl | rfl <;> simp [Term.subst, Term.substList] at heq
      | [i + 2] => simp [Term.subterm?] at hs2
      | i :: j :: _ =>
        cases i with
        | zero => simp [Term.subterm?] at hs2
        | succ i' => cases i' <;> simp [Term.subterm?] at hs2

/-- **Control 1 (`NC-3`):** `nc3TRS` is orthogonal yet non-left-normal and fails `-lo->`
normalization on `f(a, b)` (which normalizes to `d`), paired with `Example 20`. -/
theorem control_nc3_nonLeftNormal_breaks_normalization :
    IsWeaklyOrthogonal nc3TRS /\
    Not (IsLeftNormalTRS nc3TRS) /\
    NormalizingAt (Step nc3TRS) nc3Start /\
    Not (TerminatingAt (LoStep nc3TRS) nc3Start) /\
    Not (IsNormalizing (Step nc3TRS) (LoStep nc3TRS)) /\
    (IsWeaklyOrthogonal ex20TRS /\ Not (IsLeftNormalTRS ex20TRS) /\
      LoStep ex20TRS (.app .f [.app .a [], .app .a []]) (.app .f [.app .b [], .app .a []]) /\
      NonLoParStep ex20TRS (.app .f [.app .a [], .app .a []]) (.app .f [.app .a [], .app .b []]) /\
      Not (exists t, ParStep ex20TRS (.app .f [.app .b [], .app .a []]) t /\
        LoStep ex20TRS (.app .f [.app .a [], .app .b []]) t)) := by
  have hnln : Not (IsLeftNormalTRS nc3TRS) := by
    intro hln
    let rl : Rule NC3Sym := { lhs := .app .f [.var 0, .app .c []], rhs := .app .d [] }
    have hvar := hln rl (by simp [nc3TRS, rl]) [0] [1] (Exists.intro 0 rfl) rfl
      (Pos.LtLO.head_lt [] [] (by decide))
    cases hvar with | intro _ h => cases h
  have hstep1 : Step nc3TRS nc3Start (.app .f [.app .a [], .app .c []]) := by
    refine Exists.intro [1] (Exists.intro { lhs := .app .b [], rhs := .app .c [] }
      (And.intro (by simp [nc3TRS]) (Exists.intro Term.var (And.intro rfl rfl))))
  have hstep2 : Step nc3TRS (.app .f [.app .a [], .app .c []]) (.app .d []) := by
    refine Exists.intro [] (Exists.intro { lhs := .app .f [.var 0, .app .c []], rhs := .app .d [] }
      (And.intro (by simp [nc3TRS]) (Exists.intro (fun _ => .app .a []) (And.intro rfl rfl))))
  have hnf_d : IsNormalForm (Step nc3TRS) (.app .d []) := by
    intro w hw
    cases hw with | intro q hq =>
    cases hq with | intro rl hrl =>
    cases hrl.2 with | intro sig hsig =>
    have hm := hrl.1
    simp only [nc3TRS, List.mem_cons, List.not_mem_nil, or_false] at hm
    cases q with
    | nil =>
      rcases hm with rfl | rfl | rfl <;> simp [Term.subterm?, Term.subst, Term.substList] at hsig
    | cons _ _ => simp [Term.subterm?] at hsig
  have hnorm : NormalizingAt (Step nc3TRS) nc3Start :=
    Exists.intro (.app .d []) (And.intro (RedStar.tail (RedStar.single hstep1) hstep2) hnf_d)
  have hlo_self : LoStep nc3TRS nc3Start nc3Start := by
    refine Exists.intro [0] (And.intro (And.intro ?_ ?_) ?_)
    . exact Exists.intro { lhs := .app .a [], rhs := .app .a [] }
        (And.intro (by simp [nc3TRS]) (Exists.intro Term.var rfl))
    . intro q hq
      cases q with
      | nil =>
        exfalso
        cases hq with | intro rl hrl =>
        cases hrl.2 with | intro sig hsig =>
        have hm := hrl.1
        simp only [nc3TRS, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> simp [nc3Start, Term.subterm?, Term.subst, Term.substList] at hsig
      | cons i q' =>
        cases i with
        | zero =>
          cases q' with
          | nil => exact Or.inl rfl
          | cons _ _ => exact Or.inr (Pos.LtLO.cons_eq 0 (Pos.LtLO.nil_lt (fun e => by cases e)))
        | succ i' => exact Or.inr (Pos.LtLO.head_lt [] q' (Nat.zero_lt_succ i'))
    . exact Exists.intro { lhs := .app .a [], rhs := .app .a [] }
        (And.intro (by simp [nc3TRS]) (Exists.intro Term.var (And.intro rfl rfl)))
  have hnot_term : Not (TerminatingAt (LoStep nc3TRS) nc3Start) :=
    not_terminatingAt_of_self_step hlo_self
  have hnot_norm : Not (IsNormalizing (Step nc3TRS) (LoStep nc3TRS)) :=
    fun hn => hnot_term (hn nc3Start hnorm)
  exact And.intro nc3_isWeaklyOrthogonal (And.intro hnln (And.intro hnorm
    (And.intro hnot_term (And.intro hnot_norm ex20_necessity_of_leftNormal))))

/-- Non-usable replacement map for `sieveTRS` obtained by omitting `0` from `mu(sieve)`. -/
def sieveMuBad : ReplacementMap SieveSym :=
  fun f i => Ne f .sieve /\ sieveMu f i

/-- **Control 2 (`NC-4`):** `sieveMuBad` satisfies `IsMuLeftNormal sieveTRS sieveMuBad`, yet
is NOT usable: `primes(1) -> take(1, sieve(from(2)))` reaches an accessible term whose
redex at `[1, 0]` lies outside `activePos sieveMuBad`. -/
theorem control_nc4_nonUsable_redex_leak :
    IsMuLeftNormal sieveTRS sieveMuBad /\
    Not (IsUsableMap sieveTRS sieveMuBad) := by
  have hsub : forall f i, sieveMuBad f i -> sieveMu f i := fun _ _ h => h.2
  have hact_mono : forall {t : Term SieveSym} {p : Pos},
      activePos sieveMuBad t p -> activePos sieveMu t p := by
    intro t p
    induction p generalizing t with
    | nil => intro _; trivial
    | cons i p' ih =>
      intro h
      cases t with
      | var _ => cases h
      | app f args =>
        cases h.2 with | intro a ha =>
        exact And.intro (hsub f i h.1) (Exists.intro a (And.intro ha.1 (ih ha.2)))
  refine And.intro ?_ ?_
  . intro rl hrl p q hp hact_p hact_q hlo
    exact sieve_isMuLeftNormal rl hrl p q hp (hact_mono hact_p) (hact_mono hact_q) hlo
  . intro hus
    let t : Term SieveSym :=
      .app .take [sieveNat 1, .app .sieve [.app .fromSym [.app .s [.app .s [.app .zero []]]]]]
    have hbasic : IsBasicTerm sieveTRS (sievePrimesTerm 1) := by
      refine isBasicTerm_iff.mpr (Exists.intro .primes (Exists.intro [sieveNat 1]
        (And.intro rfl (And.intro (sieve_isDefinedSym_iff.mpr rfl) ?_))))
      intro a ha; simp only [List.mem_singleton] at ha; rw [ha]
      exact sieve_noDefinedSym_of_noDefTermB rfl
    have hstep : Step sieveTRS (sievePrimesTerm 1) t :=
      Exists.intro [] (Exists.intro
        (Rule.mk (.app .primes [.var 0])
          (.app .take [.var 0, .app .sieve [.app .fromSym [.app .s [.app .s [.app .zero []]]]]]))
        (And.intro (by simp [sieveTRS]) (Exists.intro (fun _ => sieveNat 1) (And.intro rfl rfl))))
    have hacc : Accessible sieveTRS t := accessible_step_closed (accessible_of_isBasicTerm hbasic) hstep
    have hred : IsRedexAt sieveTRS t [1, 0] :=
      Exists.intro (Rule.mk (.app .fromSym [.var 0])
          (.app .cons [.var 0, .app .fromSym [.app .s [.var 0]]]))
        (And.intro (by simp [sieveTRS]) (Exists.intro (fun _ => .app .s [.app .s [.app .zero []]]) rfl))
    have hact := hus t [1, 0] hacc hred
    cases hact.2 with | intro a ha =>
    simp at ha
    rw [<- ha.1] at ha
    exact ha.2.1.1 rfl

/-- Over-permissive replacement map making all argument positions active. -/
def sieveMuPerm : ReplacementMap SieveSym :=
  fun _ _ => True

/-- **Control 3 (`NC-5`):** `sieveMuPerm` is usable for `sieveTRS`, yet fails
`IsMuLeftNormal` specifically on `take(s(n), x : y)`. -/
theorem control_nc5_permissive_fails_muLeftNormal :
    IsUsableMap sieveTRS sieveMuPerm /\
    Not (IsMuLeftNormal sieveTRS sieveMuPerm) := by
  have hact_of_valid : forall {t : Term SieveSym} {p : Pos}, Pos.Valid t p -> activePos sieveMuPerm t p := by
    intro t p
    induction p generalizing t with
    | nil => intro _; trivial
    | cons i p' ih =>
      intro hval
      cases t with
      | var _ => simp [Pos.Valid, Term.subterm?] at hval
      | app f args =>
        simp only [Pos.Valid, Term.subterm?] at hval
        cases hi : args[i]? with
        | none => rw [hi] at hval; simp at hval
        | some a =>
          rw [hi] at hval
          exact And.intro trivial (Exists.intro a (And.intro hi (ih hval)))
  refine And.intro ?_ ?_
  . intro t p _ hred
    apply hact_of_valid
    cases hred with | intro rl hrl =>
    cases hrl.2 with | intro sig hsig =>
    simp [Pos.Valid, hsig]
  . intro hmln
    let rl : Rule SieveSym :=
      { lhs := .app .take [.app .s [.var 0], .app .cons [.var 1, .var 2]],
        rhs := .app .cons [.var 1, .app .take [.var 0, .var 2]] }
    have hvar := hmln rl (by simp [sieveTRS, rl]) [0, 0] [1]
      (Exists.intro 0 rfl) (And.intro trivial (Exists.intro (.app .s [.var 0])
        (And.intro rfl (And.intro trivial (Exists.intro (.var 0) (And.intro rfl trivial))))))
      (And.intro trivial (Exists.intro (.app .cons [.var 1, .var 2]) (And.intro rfl trivial)))
      (Pos.LtLO.head_lt [0] [] (by decide))
    cases hvar with | intro _ h => cases h

/-- Signature for Control 4 (`NC-6`): `{ a -> a, a -> b }`. -/
inductive NC6Sym : Type where
  | a
  | b
  deriving DecidableEq, Repr

/-- Left-linear, left-normal, non-weakly-orthogonal TRS `{ a -> a, a -> b }` breaking
both `-lo->` determinism and basic normalization. -/
def nc6TRS : TRS NC6Sym :=
  [ { lhs := .app .a [], rhs := .app .a [] },
    { lhs := .app .a [], rhs := .app .b [] } ]

/-- **Control 4 (`NC-6`):** `nc6TRS` is well-formed, left-linear, and left-normal, yet
violates `IsWeaklyOrthogonal`, breaking `-lo->` determinism and `IsBasicallyNormalizing`. -/
theorem control_nc6_nonWeaklyOrthogonal_breaks_det_and_norm :
    IsTRS nc6TRS /\ IsLeftLinear nc6TRS /\ IsLeftNormalTRS nc6TRS /\
    Not (IsWeaklyOrthogonal nc6TRS) /\
    Not (IsDeterministic (LoStep nc6TRS)) /\
    Not (IsBasicallyNormalizing nc6TRS (LoStep nc6TRS)) := by
  have htrs : IsTRS nc6TRS := by
    intro rl hrl
    simp only [nc6TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl <;> exact And.intro rfl fun _ hx => by simp [Term.vars, Term.varsList] at hx
  have hll : IsLeftLinear nc6TRS := by
    intro rl hrl
    simp only [nc6TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl <;> exact NoDup.nil
  have hln : IsLeftNormalTRS nc6TRS := by
    intro rl hrl p q hp _ _
    simp only [nc6TRS, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl <;> cases hp with | intro _ h =>
      cases p with | nil => cases h | cons _ _ => simp [Term.subterm?] at h
  have hnwo : Not (IsWeaklyOrthogonal nc6TRS) := by
    intro hwo
    have htriv := hwo.2.2 { lhs := .app .a [], rhs := .app .a [] }
      { lhs := .app .a [], rhs := .app .b [] }
      (by simp [nc6TRS]) (by simp [nc6TRS]) [] (.app .a []) rfl rfl Term.var Term.var rfl
    cases htriv
  have hlo_pos : IsLoPos nc6TRS (.app .a []) [] :=
    And.intro (Exists.intro { lhs := .app .a [], rhs := .app .a [] }
      (And.intro (by simp [nc6TRS]) (Exists.intro Term.var rfl)))
      (fun q _ => by
        cases q with
        | nil => exact Or.inl rfl
        | cons _ _ => exact Or.inr (Pos.LtLO.nil_lt (fun e => by cases e)))
  have hlo_aa : LoStep nc6TRS (.app .a []) (.app .a []) :=
    Exists.intro [] (And.intro hlo_pos (Exists.intro { lhs := .app .a [], rhs := .app .a [] }
      (And.intro (by simp [nc6TRS]) (Exists.intro Term.var (And.intro rfl rfl)))))
  have hlo_ab : LoStep nc6TRS (.app .a []) (.app .b []) :=
    Exists.intro [] (And.intro hlo_pos (Exists.intro { lhs := .app .a [], rhs := .app .b [] }
      (And.intro (by simp [nc6TRS]) (Exists.intro Term.var (And.intro rfl rfl)))))
  have hndet : Not (IsDeterministic (LoStep nc6TRS)) := by
    intro hdet
    have heq := hdet _ _ _ hlo_aa hlo_ab
    cases heq
  have hbasic : IsBasicTerm nc6TRS (.app .a []) := by
    refine isBasicTerm_iff.mpr (Exists.intro .a (Exists.intro []
      (And.intro rfl (And.intro (Exists.intro { lhs := .app .a [], rhs := .app .a [] }
        (And.intro (by simp [nc6TRS]) (Exists.intro [] rfl))) (fun _ hm => False.elim (List.not_mem_nil hm))))))
  have hnf_b : IsNormalForm (Step nc6TRS) (.app .b []) := by
    intro w hw
    cases hw with | intro q hq =>
    cases hq with | intro rl hrl =>
    cases hrl.2 with | intro sig hsig =>
    have hm := hrl.1
    simp only [nc6TRS, List.mem_cons, List.not_mem_nil, or_false] at hm
    cases q with
    | nil => rcases hm with rfl | rfl <;> simp [Term.subterm?, Term.subst] at hsig
    | cons _ _ => simp [Term.subterm?] at hsig
  have hnorm : NormalizingAt (Step nc6TRS) (.app .a []) :=
    Exists.intro (.app .b []) (And.intro (RedStar.single (loStep_sub_step hlo_ab)) hnf_b)
  have hnbn : Not (IsBasicallyNormalizing nc6TRS (LoStep nc6TRS)) :=
    fun hbn => not_terminatingAt_of_self_step hlo_aa (hbn (.app .a []) hbasic hnorm)
  exact And.intro htrs (And.intro hll (And.intro hln (And.intro hnwo (And.intro hndet hnbn))))

/-- **Control 5 (`NC-7`, `[HM15-E1..E3]`):** `rkTRS` (`{ k(x, y) -> x }`) refutes the literal
published `Lemma 19` and `Lemma 21` at `k(k(z, z), z)`, yet passes repaired `Lemma 19`,
repaired `Lemma 21'`, and `Theorem 33` (`IsBasicallyHyperNormalizing`). -/
theorem control_nc7_rk_refutation_and_thm33 :
    (IsLeftNormalTRS rkTRS /\ IsWeaklyOrthogonal rkTRS /\
      LoStep rkTRS rkStart rkMid /\ NonLoParStep rkTRS rkStart rkMid /\
      Not (exists v, NonLoParStep rkTRS rkMid v /\ LoStep rkTRS rkMid v) /\
      Not (rkStart = rkMid \/
        exists u v, LoStep rkTRS rkStart u /\ NonLoParStep rkTRS u v /\ LoStep rkTRS rkMid v) /\
      CompRel (ParStep rkTRS) (fun x y => LoStep rkTRS y x) rkMid rkMid) /\
    (rkStart = rkMid \/ exists u v : Term RKSym,
      RedPlus (LoStep rkTRS) rkStart u /\ NonLoParStep rkTRS u v /\ LoStep rkTRS rkMid v) /\
    IsBasicallyHyperNormalizing rkTRS (LoStep rkTRS) := by
  let mu_full : ReplacementMap RKSym := fun _ _ => True
  have hact_of_valid : forall {t : Term RKSym} {p : Pos}, Pos.Valid t p -> activePos mu_full t p := by
    intro t p
    induction p generalizing t with
    | nil => intro _; trivial
    | cons i p' ih =>
      intro hval
      cases t with
      | var _ => simp [Pos.Valid, Term.subterm?] at hval
      | app f args =>
        simp only [Pos.Valid, Term.subterm?] at hval
        cases hi : args[i]? with
        | none => rw [hi] at hval; simp at hval
        | some a => rw [hi] at hval; exact And.intro trivial (Exists.intro a (And.intro hi (ih hval)))
  have hus : IsUsableMap rkTRS mu_full := by
    intro t p _ hred
    apply hact_of_valid
    cases hred with | intro rl hrl =>
    cases hrl.2 with | intro sig hsig =>
    simp [Pos.Valid, hsig]
  have hmln : IsMuLeftNormal rkTRS mu_full := by
    intro rl hrl p q hp _ hact_q hlo
    exact rk_isLeftNormal rl hrl p q hp (activePos_valid hact_q) hlo
  exact And.intro rk_refutes_literal_lem19_lem21 (And.intro rk_passes_repaired_lem21
    (theorem33_basically_hyperNormalizing rk_isWeaklyOrthogonal hus hmln))

/-- **Master Synthesis Atlas for Hirokawa, Middeldorp, and Moser (2015):**
Bundles Modules 1-3 (`Pos.ltLO_trichotomy`, `Lemma 5-7`, `Theorem 8`, `Lemmas 11-15`,
`Example 16`, `Lemma 18`, repaired `Lemma 19 [HM15-E1]`, `Example 20`, repaired
`Lemma 21' [HM15-E2]`, `Corollaries 22-24`, `Theorem 25`, `Lemma 31`, repaired
`Lemma 32 [HM15-E3]`, `Theorem 33`, `Example 30` Sieve witness, and Controls `NC-3..NC-7`). -/
theorem hirokowamiddeldorp15_master_atlas :
    (forall p q : Pos, Pos.LtLO p q \/ p = q \/ Pos.LtLO q p) /\
    (forall {alpha : Type} {A S : ARS alpha},
      IsStrategy A S -> IsNormalizing A S -> QuasiCommutes S A -> IsHyperNormalizing A S) /\
    (forall {F : Type} {R : TRS F}, IsWeaklyOrthogonal R -> IsDeterministic (LoStep R)) /\
    (forall {F : Type} {R : TRS F}, IsWeaklyOrthogonal R -> IsLeftNormalTRS R ->
      IsHyperNormalizing (Step R) (LoStep R)) /\
    (forall {F : Type} {R : TRS F} {mu : ReplacementMap F},
      IsWeaklyOrthogonal R -> IsUsableMap R mu -> IsMuLeftNormal R mu ->
      IsBasicallyNormalizing R (LoStep R) /\ IsBasicallyHyperNormalizing R (LoStep R)) /\
    (IsWeaklyOrthogonal sieveTRS /\ IsMuLeftNormal sieveTRS sieveMu /\
      Not (IsLeftNormalTRS sieveTRS) /\ IsUsableMap sieveTRS sieveMu /\
      RedStar (LoStep sieveTRS) (sievePrimesTerm 3) (sieveList [2, 3, 5]) /\
      TerminatingAt (RelStep (LoStep sieveTRS) (Step sieveTRS)) (sievePrimesTerm 3)) /\
    (Not (IsNormalizing (Step nc3TRS) (LoStep nc3TRS)) /\
      Not (IsUsableMap sieveTRS sieveMuBad) /\
      Not (IsMuLeftNormal sieveTRS sieveMuPerm) /\
      Not (IsBasicallyNormalizing nc6TRS (LoStep nc6TRS)) /\
      IsBasicallyHyperNormalizing rkTRS (LoStep rkTRS)) := by
  refine And.intro Pos.ltLO_trichotomy (And.intro (fun hs hn hq => theorem8_hyperNormalizing_of_quasiCommute hs hn hq)
    (And.intro (fun hwo => lemma15_loStep_deterministic hwo)
      (And.intro (fun hwo hln => theorem25_loStep_hyperNormalizing hwo hln)
        (And.intro (fun hwo hus hmln =>
          And.intro (theorem33_basically_normalizing hwo hus hmln)
            (theorem33_basically_hyperNormalizing hwo hus hmln))
          (And.intro (And.intro sieve_isWeaklyOrthogonal (And.intro sieve_isMuLeftNormal
            (And.intro sieve_not_leftNormal (And.intro sieve_isUsableMap
              (And.intro sieve_primes3_eval sieve_primes3_hyperNormalizing)))))
            (And.intro control_nc3_nonLeftNormal_breaks_normalization.2.2.2.2.1
              (And.intro control_nc4_nonUsable_redex_leak.2
                (And.intro control_nc5_permissive_fails_muLeftNormal.2
                  (And.intro control_nc6_nonWeaklyOrthogonal_breaks_det_and_norm.2.2.2.2.2
                    control_nc7_rk_refutation_and_thm33.2.2)))))))))

end PNP.HirokawaMiddeldorp15
