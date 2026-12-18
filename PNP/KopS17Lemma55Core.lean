/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17FOCtorRestrictCore

/-!
# Lemma 5.5 Soundness and Completeness (Kop & Simonsen 2017)

Self-contained Lean 4 proof of Lemma 5.5 (`lem55_alg_sound_complete`) and `algDecide_iff_accepts`
linking Algorithm 5.2's memoized bottom-up fixpoint (`confAt`, `algFixpoint`, `algDecide`)
to labeled semi-outermost reductions (`SemiOutermost (LabRules R)`) and unlabeled reductions
(`RedStar (Step R)`) for any `ValidConsFreeATRS` decider with `FirstOrderCtors`:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Core Utilities & `confLim` Fixed-Point Lemmas (`confLim`, `Approx`):**
   - Clamped memoized configuration predicate `confLim` and semantic approximation `Approx`.
2. **Lemma 5.5 (`lem55_alg_sound_complete`, `algDecide_iff_accepts`):**
   - Mutual `Acc (RedSub (LabRules R))` induction (`PropA` and `PropB`) and decision equivalence.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Utilities, `confLim`, and `Approx` -/

/-- `List.getD` equals indexing at any in-bounds position. -/
theorem list_getD_eq_getElem {alpha : Type} (xs : List alpha) (d : alpha)
    {i : Nat} (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp only [List.getD, List.getElem?_eq_getElem hi]; rfl

/-- An application spine headed by a variable cannot equal one headed by a symbol. -/
theorem mkApps_var_sym_absurd {sig : Sig} {x : Var sig} {c : sig.Sym}
    {a1 a2 : List (Term sig)} (h : Term.mkApps (.var x) a1 = Term.mkApps (.sym c) a2) : False := by
  have hh := congrArg Term.head h
  rw [Term.head_mkApps, Term.head_mkApps] at hh
  cases hh

/-- Inversion of `LabRules` when the LHS is `Term.mkApps (.sym f_lab) pats_lab`. -/
theorem labRules_mkApps_inv {sig : Sig} {R : RuleSet sig}
    {f_lab : (LabSig sig).Sym} {pats_lab : List (Term (LabSig sig))} {rhs_lab : Term (LabSig sig)}
    (h : LabRules R (Rule.mk (Term.mkApps (.sym f_lab) pats_lab) rhs_lab)) :
    (Exists fun f => Exists fun hf => Exists fun i =>
      f_lab = LabSym.defn f hf (i + 1) /\ pats_lab = [] /\ rhs_lab = .sym (LabSym.defn f hf i)) \/
    (Exists fun f => Exists fun hf => Exists fun pats => Exists fun rhs => Exists fun i =>
      R (Rule.mk (Term.mkApps (.sym f) pats) rhs) /\
      (forall p, Membership.mem pats p -> IsPattern p) /\
      f_lab = LabSym.defn f hf (i + 1) /\
      pats_lab = pats.map (labelTerm 0) /\
      rhs_lab = labelTerm i rhs) := by
  generalize heq : Rule.mk (Term.mkApps (.sym f_lab) pats_lab) rhs_lab = rl0 at h
  cases h with
  | dec f hf i =>
    have hrl := Rule.mk.inj heq
    have hmk : Term.mkApps (.sym f_lab) pats_lab =
        Term.mkApps (Term.sym (LabSym.defn f hf (i + 1))) [] := hrl.1
    have hinj := Term.mkApps_sym_inj hmk
    exact Or.inl (Exists.intro f (Exists.intro hf (Exists.intro i
      (And.intro hinj.1 (And.intro hinj.2 hrl.2)))))
  | rule f hf pats rhs i hmem hpat =>
    have hrl := Rule.mk.inj heq
    have hinj := Term.mkApps_sym_inj hrl.1
    exact Or.inr (Exists.intro f (Exists.intro hf (Exists.intro pats (Exists.intro rhs
      (Exists.intro i (And.intro hmem (And.intro hpat
        (And.intro hinj.1 (And.intro hinj.2 hrl.2)))))))))

/-- Congruence for `LabSym.defn` ignoring proof fields on `sig.isCtor`. -/
theorem labSym_defn_congr {sig : Sig} {f1 f2 : sig.Sym}
    {h1 : sig.isCtor f1 = false} {h2 : sig.isCtor f2 = false} {i1 i2 : Nat}
    (hf : f1 = f2) (hi : i1 = i2) :
    LabSym.defn f1 h1 i1 = LabSym.defn f2 h2 i2 := by
  subst hf; subst hi; rfl

/-- Any `SemiOutermost` reduction starting from a data term `d` ends at `d`. -/
theorem semiOutermost_data_eq {sig : Sig} {R : RuleSet sig} {d t : Term (LabSig sig)}
    (hd : IsData d) (hso : SemiOutermost (LabRules R) d t) : d = t := by
  cases hso with
  | refl _ => rfl
  | @rule f_l pats_l rhs_l sArgs_l _ hmem_l _ _ _ _ _ _ _ _ =>
    exfalso
    match hd.1.inv with
    | Or.inl (Exists.intro _ e) =>
      exact False.elim (mkApps_var_sym_absurd (a1 := []) e.symm)
    | Or.inr (Exists.intro c (Exists.intro _ (Exists.intro _
        (And.intro hvm (And.intro hc _))))) =>
      have hcc := (Term.mkApps_sym_inj hvm).1
      cases labRules_mkApps_inv hmem_l with
      | inl hdec =>
        match hdec with
        | Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro heq_f _))) =>
          rw [heq_f] at hcc; rw [<- hcc] at hc; cases hc
      | inr hrl =>
        match hrl with
        | Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _
            (And.intro _ (And.intro _ (And.intro heq_f _))))))) =>
          rw [heq_f] at hcc; rw [<- hcc] at hc; cases hc

/-- Mapping `unlabelTerm` after `labelTerm 0` recovers the original list of terms. -/
theorem map_unlabel_label_list {sig : Sig} :
    forall args : List (Term sig), (args.map (labelTerm 0)).map unlabelTerm = args
  | [] => rfl
  | a :: as => by simp only [List.map_cons, unlabel_labelTerm, map_unlabel_label_list as]

/-- Labeled `B`-predicate lifting `Membership.mem B` to `Term (LabSig sig)`. -/
def bLabPred {sig : Sig} (B : List (Term sig)) (t : Term (LabSig sig)) : Prop :=
  IsData t /\ Membership.mem B (unlabelTerm t)

/-- `confLim A B syms i` clamps `confAt A B i` at `I = algFixpoint A B syms`. -/
def confLim {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym)
    (i : Nat) : sig.Sym -> List Nat -> Term sig -> Bool :=
  confAt A B (Nat.min i (algFixpoint A B syms))

/-- Monotonicity of `Nat.min` in the left operand. -/
theorem nat_min_le_min_right (c : Nat) {a b : Nat} (hle : a <= b) :
    Nat.min a c <= Nat.min b c := by
  simp only [Nat.min_def]
  split
  . next hac =>
    split
    . exact hle
    . exact hac
  . next hca =>
    split
    . next hbc => exact False.elim (hca (Nat.le_trans hle hbc))
    . exact Nat.le_refl c

/-- Monotonicity of `confLim` in step index `i <= j`. -/
theorem confLim_mono {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym)
    {i j : Nat} (hle : i <= j) {f : sig.Sym} {args : List Nat} {t : Term sig}
    (h : confLim A B syms i f args t = true) : confLim A B syms j f args t = true :=
  confAt_mono A B (nat_min_le_min_right (algFixpoint A B syms) hle) h

/-- Characterization of `confLim` at positive index `i + 1`. -/
theorem confLim_succ_iff {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym)
    (i : Nat) (f : sig.Sym) (args : List Nat) (t : Term sig) :
    confLim A B syms (i + 1) f args t = true <->
      confLim A B syms i f args t = true \/
      (i < algFixpoint A B syms /\
        A.rules.any (fun rl => ruleMatches B (confLim A B syms i) f rl args t) = true) := by
  let I := algFixpoint A B syms
  cases hlt : decide (i < I) with
  | true =>
    have hi : i < I := of_decide_eq_true hlt
    have h1 : Nat.min (i + 1) I = i + 1 := Nat.min_eq_left hi
    have h2 : Nat.min i I = i := Nat.min_eq_left (Nat.le_of_lt hi)
    unfold confLim; rw [h1, h2]
    change (confAt A B i f args t ||
      A.rules.any (fun rl => ruleMatches B (confAt A B i) f rl args t)) = true <-> _
    rw [Bool.or_eq_true]
    exact Iff.intro
      (fun h => match h with | Or.inl a => Or.inl a | Or.inr b => Or.inr (And.intro hi b))
      (fun h => match h with | Or.inl a => Or.inl a | Or.inr b => Or.inr b.2)
  | false =>
    have hge : I <= i := Nat.le_of_not_lt (of_decide_eq_false hlt)
    have h1 : Nat.min (i + 1) I = I := Nat.min_eq_right (Nat.le_trans hge (Nat.le_succ i))
    have h2 : Nat.min i I = I := Nat.min_eq_right hge
    unfold confLim; rw [h1, h2]
    exact Iff.intro (fun h => Or.inl h)
      (fun h => match h with | Or.inl a => a | Or.inr b => False.elim (Nat.not_lt_of_ge hge b.1))

/-- Any `confLim (i + 1) = true` with `confLim i = false` witnesses a matching rule at `i`. -/
theorem confLim_rule_match_of_new {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym)
    {i : Nat} {f : sig.Sym} {args : List Nat} {t : Term sig}
    (h1 : confLim A B syms (i + 1) f args t = true)
    (h0 : confLim A B syms i f args t = false) :
    Exists fun rl => Membership.mem A.rules rl /\ ruleMatches B (confLim A B syms i) f rl args t = true := by
  cases (confLim_succ_iff A B syms i f args t).mp h1 with
  | inl ht => rw [ht] at h0; cases h0
  | inr hr => exact List.any_eq_true.mp hr.2

/-- Soundness of `ruleMatches`: a matching rule yields a `confLim (i + 1)` entry. -/
theorem confLim_of_ruleMatches {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym)
    (hsym : forall f : sig.Sym, Membership.mem syms f)
    {i : Nat} {f : sig.Sym} {rl : Rule sig} {args : List Nat} {t : Term sig}
    (hf : sig.isCtor f = false)
    (hlen : args.length = (sig.symType f).argTypes.length)
    (hok : forall j (hj : j < (sig.symType f).argTypes.length),
      args[j]'(by rw [hlen]; exact hj) < semCard B ((sig.symType f).argTypes[j]'hj))
    (ht : Membership.mem (baseBucket B (sig.symType f).targetSort) t)
    (hrl : Membership.mem A.rules rl)
    (hmatch : ruleMatches B (confLim A B syms i) f rl args t = true) :
    confLim A B syms (i + 1) f args t = true := by
  let I := algFixpoint A B syms
  cases hlt : decide (i < I) with
  | true =>
    exact (confLim_succ_iff A B syms i f args t).mpr
      (Or.inr (And.intro (of_decide_eq_true hlt)
        (List.any_eq_true.mpr (Exists.intro rl (And.intro hrl hmatch)))))
  | false =>
    have hge : I <= i := Nat.le_of_not_lt (of_decide_eq_false hlt)
    have h1 : Nat.min (i + 1) I = I := Nat.min_eq_right (Nat.le_trans hge (Nat.le_succ i))
    have h2 : Nat.min i I = I := Nat.min_eq_right hge
    unfold confLim at hmatch |-
    rw [h1]; rw [h2] at hmatch
    have hk : Membership.mem (allStmts B syms) (f, (args, t)) :=
      (mem_allStmts_iff B syms (f, (args, t))).mpr
        (And.intro (hsym f) (And.intro hf (And.intro (Exists.intro hlen hok) ht)))
    have hspec := (algFixpoint_spec A B syms).2 (f, (args, t)) hk
    have hstep : confAt A B (I + 1) f args t = true := by
      change (confAt A B I f args t ||
        A.rules.any (fun r => ruleMatches B (confAt A B I) f r args t)) = true
      exact (Bool.or_eq_true _ _).mpr
        (Or.inr (List.any_eq_true.mpr (Exists.intro rl (And.intro hrl hmatch))))
    rw [hspec] at hstep; exact hstep

/-- Approximation relation `u ~ D` between labeled terms and semantic values (Section 5.1). -/
inductive Approx {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym) :
    SType sig.SortId -> Term (LabSig sig) -> Nat -> Prop where
  | mk {i : Nat} {v : Term sig} {ty : SType sig.SortId}
      {delta : Subst (LabSig sig)} {eta : Var sig -> Nat}
      (hv_ty : HasType v ty)
      (hv_safe : IsBSafe (fun t => Membership.mem B t) v)
      (hd_ty : TypedSubst delta)
      (hd_safe : forall x, Membership.mem v.vars x -> IsBSafe (bLabPred B) (delta x))
      (heta : forall x, Membership.mem v.vars x -> eta x < semCard B x.2)
      (hsub : forall x, Membership.mem v.vars x -> Approx A B syms x.2 (delta x) (eta x)) :
      Approx A B syms ty ((labelTerm i v).subst delta) (nfVal B (confLim A B syms i) eta v)

/-- Strict subterms inside a substitution are either substituted strict subterms
or strict subterms of substituted vars. -/
theorem strictSubterm_subst_inv {sig : Sig} (g : Subst sig) :
    forall {t w : Term sig}, StrictSubterm (t.subst g) w ->
      (Exists fun s => StrictSubterm t s /\ w = s.subst g) \/
      (Exists fun x => Membership.mem t.vars x /\ StrictSubterm (g x) w)
  | .var x, w, h => Or.inr (Exists.intro x (And.intro (List.mem_cons_self ..) h))
  | .sym _, _, h => False.elim h
  | .app s1 s2, w, h => by
    cases h with
    | inl h1 =>
      cases strictSubterm_subst_inv g h1 with
      | inl hex =>
        match hex with
        | Exists.intro s (And.intro hs e) =>
          exact Or.inl (Exists.intro s (And.intro (Or.inl hs) e))
      | inr hex =>
        match hex with
        | Exists.intro x (And.intro hx hs) =>
          exact Or.inr (Exists.intro x (And.intro (List.mem_append_left s2.vars hx) hs))
    | inr h2 =>
      cases h2 with
      | inl e => exact Or.inl (Exists.intro s2 (And.intro (Or.inr (Or.inl rfl)) e.symm))
      | inr h3 =>
        cases strictSubterm_subst_inv g h3 with
        | inl hex =>
          match hex with
          | Exists.intro s (And.intro hs e) =>
            exact Or.inl (Exists.intro s (And.intro (Or.inr (Or.inr hs)) e))
        | inr hex =>
          match hex with
          | Exists.intro x (And.intro hx hs) =>
            exact Or.inr (Exists.intro x (And.intro (List.mem_append_right s1.vars hx) hs))

/-- Subterms inside a substitution are either substituted subterms or strict subterms of substituted vars. -/
theorem subterm_subst_inv {sig : Sig} (g : Subst sig) {t w : Term sig} (h : Subterm (t.subst g) w) :
    (Exists fun s => Subterm t s /\ w = s.subst g) \/
    (Exists fun x => Membership.mem t.vars x /\ StrictSubterm (g x) w) := by
  cases h with
  | inl e => exact Or.inl (Exists.intro t (And.intro (Or.inl rfl) e.symm))
  | inr hs =>
    cases strictSubterm_subst_inv g hs with
    | inl hex =>
      match hex with
      | Exists.intro s (And.intro hst e) => exact Or.inl (Exists.intro s (And.intro (Or.inr hst) e))
    | inr hex => exact Or.inr hex

/-- Helper: `(labelTerm i v).subst delta` is `bLabPred B`-safe whenever `v` is `B`-safe and `delta` is on `v.vars`. -/
theorem isBSafe_label_subst {sig : Sig} {A : FinATRS sig} {B : List (Term sig)}
    (hB : ValidBSet A.toRuleSet (fun t => Membership.mem B t))
    {i : Nat} {v : Term sig} {ty : SType sig.SortId} {delta : Subst (LabSig sig)}
    (hv_ty : HasType v ty)
    (hv_safe : IsBSafe (fun t => Membership.mem B t) v)
    (hd_ty : TypedSubst delta)
    (hd_safe : forall x, Membership.mem v.vars x -> IsBSafe (bLabPred B) (delta x)) :
    IsBSafe (bLabPred B) ((labelTerm i v).subst delta) := by
  intro w hw hch
  cases subterm_subst_inv delta hw with
  | inr hex =>
    match hex with
    | Exists.intro x (And.intro hx hsub) =>
      rw [vars_labelTerm] at hx
      exact hd_safe x hx w (Or.inr hsub) hch
  | inl hex =>
    match hex with
    | Exists.intro s0 (And.intro hs0 hw_eq) =>
      have hs0_eq : s0 = labelTerm i (unlabelTerm s0) := subterm_labelTerm_eq i hs0
      have hsub_v : Subterm v (unlabelTerm s0) := by
        have hu := hs0.unlabel; rw [unlabel_labelTerm] at hu; exact hu
      let s := unlabelTerm s0
      have hsub_s : Subterm v s := hsub_v
      have hw_s : w = (labelTerm i s).subst delta := by rw [<- hs0_eq]; exact hw_eq
      have hs_safe := hv_safe.of_subterm hsub_s
      have hwt_s := WellTyped.of_subterm (Exists.intro ty hv_ty) hsub_s
      have heq_s := Term.mkApps_head_args s
      cases hhd : s.head with
      | app a b => exact False.elim (Term.head_not_app s a b hhd)
      | sym g =>
        cases hcg : sig.isCtor g with
        | false =>
          rw [hw_s, <- heq_s, hhd, labelTerm_mkApps, labelTerm_sym_defn i hcg, Term.subst_mkApps] at hch
          dsimp only [Term.subst] at hch
          match hch with
          | Exists.intro c (Exists.intro cargs (And.intro hc hmk)) =>
            have hcc := (Term.mkApps_sym_inj hmk).1
            rw [<- hcc] at hc; cases hc
        | true =>
          have hch_s : HasCtorHead s :=
            Exists.intro g (Exists.intro s.args (And.intro hcg (by rw [<- hhd, heq_s])))
          have hsB := hv_safe s hsub_s hch_s
          have hsd := hB.is_data s hsB
          have hvars_nil : (labelTerm i s).vars = [] := by rw [vars_labelTerm]; exact hsd.2
          have hw_lab : w = labelTerm i s := by rw [hw_s]; exact Term.subst_of_ground hvars_nil delta
          rw [hw_lab]
          exact And.intro (hsd.map_labelTerm i) (by rw [unlabel_labelTerm]; exact hsB)
      | var x =>
        cases hargs : s.args with
        | nil =>
          have hs_eq : s = .var x := by rw [<- heq_s, hhd, hargs]; rfl
          have hx : Membership.mem v.vars x :=
            mem_vars_of_subterm hsub_s (by rw [hs_eq]; exact List.mem_cons_self ..)
          have hw_dx : w = delta x := by rw [hw_s, hs_eq]; rfl
          rw [hw_dx] at hch |-; exact hd_safe x hx (delta x) (Or.inl rfl) hch
        | cons a as =>
          have hsub_x : Membership.mem v.vars x := mem_vars_of_subterm hsub_s
            (by rw [<- heq_s, hhd, Term.vars_mkApps]; exact List.mem_append_left _ (List.mem_cons_self ..))
          have hmk_s : s = Term.mkApps (.var x) (a :: as) := by rw [<- heq_s, hhd, hargs]
          match hwt_s with
          | Exists.intro tyS htyS =>
            rw [hmk_s] at htyS
            match HasType.mkApps_iff.mp htyS with
            | Exists.intro argTys (Exists.intro hlen (And.intro hx_ty _)) =>
              have hx_arr : x.2 = argTys.foldr SType.arr tyS := Option.some.inj hx_ty
              have hne_nil : Not (argTys = []) := fun h => by rw [h] at hlen; cases hlen
              rw [hw_s, hmk_s, labelTerm_mkApps, Term.subst_mkApps] at hch
              dsimp only [labelTerm, Term.subst] at hch
              have hdx_hd : HasCtorHead (delta x) := by
                match hch with
                | Exists.intro c (Exists.intro cargs (And.intro hc hmk_w)) =>
                  have heq_dx := Term.mkApps_head_args (delta x)
                  rw [<- heq_dx, <- Term.mkApps_append] at hmk_w
                  cases hdxh : (delta x).head with
                  | app p q => exact False.elim (Term.head_not_app (delta x) p q hdxh)
                  | var y => rw [hdxh] at hmk_w; exact False.elim (mkApps_var_sym_absurd hmk_w)
                  | sym d =>
                    rw [hdxh] at hmk_w
                    have hds := Term.mkApps_sym_inj hmk_w
                    refine Exists.intro d (Exists.intro (delta x).args (And.intro ?_ ?_))
                    . rw [hds.1]; exact hc
                    . rw [<- hdxh, heq_dx]
              have hbdx := hd_safe x hsub_x (delta x) (Or.inl rfl) hdx_hd
              have hdx_ty : HasType (delta x) x.2 := hd_ty x
              match hbdx.1.1.inv with
              | Or.inl (Exists.intro _ e) =>
                rw [e] at hdx_hd
                match hdx_hd with
                | Exists.intro _ (Exists.intro _ (And.intro _ heq)) =>
                  exact False.elim (mkApps_var_sym_absurd (a1 := []) heq)
              | Or.inr (Exists.intro _ (Exists.intro _ (Exists.intro iota
                  (And.intro _ (And.intro _ (And.intro htb _)))))) =>
                have hbase := HasType.unique hdx_ty htb
                rw [hx_arr] at hbase
                cases argTys with
                | nil => exact False.elim (hne_nil rfl)
                | cons _ _ => cases hbase

/-- Fundamental invariants carried by `Approx`: typing, value bound, and `bLabPred B`-safety. -/
theorem Approx.facts {sig : Sig} {A : FinATRS sig} {B : List (Term sig)} {syms : List sig.Sym}
    (hB : ValidBSet A.toRuleSet (fun t => Membership.mem B t)) :
    forall {ty : SType sig.SortId} {u : Term (LabSig sig)} {D : Nat},
      Approx A B syms ty u D ->
      HasType u ty /\ D < semCard B ty /\ IsBSafe (bLabPred B) u := by
  intro ty u D happ
  induction happ with
  | @mk i v ty0 delta eta hv_ty hv_safe hd_ty hd_safe heta _ =>
    refine And.intro ?_ (And.intro ?_ ?_)
    . exact HasType.subst hd_ty
        (by unfold HasType; rw [typeOf?_labelTerm]; exact hv_ty)
    . exact nfVal_lt B (confLim A B syms i) eta v.size v ty0 (Nat.le_refl _) hv_ty hv_safe heta
    . exact isBSafe_label_subst hB hv_ty hv_safe hd_ty hd_safe

/-- Every `B`-data term approximates its singleton code. -/
theorem Approx.of_data {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym)
    (hB : ValidBSet A.toRuleSet (fun t => Membership.mem B t))
    {d : Term sig} {iota : sig.SortId} (hd : IsData d) (hty : HasType d (.base iota))
    (hm : Membership.mem B d) :
    Approx A B syms (.base iota) (labelTerm 0 d) (semSingleton B iota d) := by
  have hsub : labelTerm 0 d = (labelTerm 0 d).subst (fun v => .var v) := (Term.subst_id _).symm
  have hval : semSingleton B iota d = nfVal B (confLim A B syms 0) (fun _ => 0) d :=
    (nfVal_of_data B (confLim A B syms 0) (fun _ => 0) hd hty).symm
  rw [hsub, hval]
  refine Approx.mk hty (fun u hu _ => hB.subterm_closed d u hm hu)
    (fun v => rfl) (fun x hx => False.elim (by rw [hd.2] at hx; exact List.not_mem_nil hx))
    (fun x hx => False.elim (by rw [hd.2] at hx; exact List.not_mem_nil hx))
    (fun x hx => False.elim (by rw [hd.2] at hx; exact List.not_mem_nil hx))

/-- Helper: mapping `unlabelTerm` then `labelTerm 0` over a list fixes elements satisfying the identity. -/
private theorem map_label_unlabel_list {sig : Sig} :
    forall (xs : List (Term (LabSig sig))),
      (forall x, Membership.mem xs x -> labelTerm 0 (unlabelTerm x) = x) ->
      (xs.map unlabelTerm).map (labelTerm 0) = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons]
    rw [h x (List.mem_cons_self ..), map_label_unlabel_list xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Helper: `labelTerm 0 (unlabelTerm d) = d` for any pattern `d : Term (LabSig sig)`. -/
theorem labelTerm_unlabelTerm_of_isPattern {sig : Sig} {d : Term (LabSig sig)} (hp : IsPattern d) :
    labelTerm 0 (unlabelTerm d) = d := by
  induction hp with
  | var _ => rfl
  | ctor c dargs iota hc _ _ ihd =>
    cases c with
    | defn _ _ _ => cases hc
    | ctor c0 hc0 =>
      rw [unlabelTerm_mkApps, labelTerm_mkApps]
      change Term.mkApps (labelTerm 0 (.sym c0)) _ = _
      rw [labelTerm_sym_ctor 0 hc0]
      exact congrArg (Term.mkApps (Term.sym (LabSym.ctor c0 hc0))) (map_label_unlabel_list dargs ihd)

/-- If `(labelTerm 0 p).subst g` is data for a pattern `p`, then every variable in `p` maps to a data term. -/
theorem subst_labelTerm_zero_of_isData {sig : Sig} {g : Subst (LabSig sig)} :
    forall {p : Term sig}, IsPattern p -> IsData ((labelTerm 0 p).subst g) ->
      (forall v, Membership.mem p.vars v -> IsData (g v)) /\
      (labelTerm 0 p).subst g = labelTerm 0 (p.subst (fun v => unlabelTerm (g v))) := by
  intro p hp
  induction hp with
  | var v =>
    intro hd
    have hv : forall w, Membership.mem (.var v : Term sig).vars w -> IsData (g w) := by
      intro w hw
      cases List.mem_cons.mp hw with
      | inl e => subst e; exact hd
      | inr hn => exact False.elim (List.not_mem_nil hn)
    have hlab : labelTerm 0 (unlabelTerm (g v)) = g v := labelTerm_unlabelTerm_of_isPattern hd.1
    exact And.intro hv (by simp only [labelTerm, Term.subst, hlab])
  | ctor c args iota hc hty hargs ih =>
    intro hd
    rw [labelTerm_mkApps, labelTerm_sym_ctor 0 hc, Term.subst_mkApps] at hd
    have hsub_all : forall a, Membership.mem args a -> IsData ((labelTerm 0 a).subst g) := by
      intro a ha
      have hpat_a : IsPattern ((labelTerm 0 a).subst g) := by
        match hd.1.inv with
        | Or.inl (Exists.intro _ e) =>
          exact False.elim (mkApps_var_sym_absurd (a1 := []) e.symm)
        | Or.inr (Exists.intro c1 (Exists.intro cargs (Exists.intro _
            (And.intro hmk (And.intro _ (And.intro _ hcargs)))))) =>
          have hinj := Term.mkApps_sym_inj hmk
          rw [<- hinj.2] at hcargs
          exact hcargs _ (List.mem_map.mpr (Exists.intro (labelTerm 0 a)
            (And.intro (List.mem_map.mpr (Exists.intro a (And.intro ha rfl))) rfl)))
      have hvars_nil : ((labelTerm 0 a).subst g).vars = [] := by
        have hfv := hd.2
        dsimp only [Term.subst] at hfv
        have hvt : (Term.sym (LabSym.ctor c hc) : Term (LabSig sig)).vars = [] := rfl
        rw [Term.vars_mkApps, hvt, List.nil_append, List.flatten_eq_nil_iff] at hfv
        exact hfv _ (List.mem_map.mpr (Exists.intro _ (And.intro
          (List.mem_map.mpr (Exists.intro _ (And.intro
            (List.mem_map.mpr (Exists.intro a (And.intro ha rfl))) rfl))) rfl)))
      exact And.intro hpat_a hvars_nil
    have ih_all : forall a, Membership.mem args a ->
        (forall v, Membership.mem a.vars v -> IsData (g v)) /\
        (labelTerm 0 a).subst g = labelTerm 0 (a.subst (fun v => unlabelTerm (g v))) :=
      fun a ha => ih a ha (hsub_all a ha)
    refine And.intro (fun v hv => ?_) ?_
    . rw [Term.vars_mkApps] at hv
      have hvc : (Term.sym c : Term sig).vars = [] := rfl
      rw [hvc, List.nil_append] at hv
      match List.mem_flatten.mp hv with
      | Exists.intro vs (And.intro hvs hvv) =>
        match List.mem_map.mp hvs with
        | Exists.intro a (And.intro ha heq) => rw [<- heq] at hvv; exact (ih_all a ha).1 v hvv
    . rw [labelTerm_mkApps, labelTerm_sym_ctor 0 hc, Term.subst_mkApps, Term.subst_mkApps,
        labelTerm_mkApps]
      have hsym_eq : (Term.sym (LabSym.ctor c hc) : Term (LabSig sig)).subst g =
          labelTerm 0 ((Term.sym c : Term sig).subst (fun v => unlabelTerm (g v))) :=
        (labelTerm_sym_ctor 0 hc).symm
      have hmap : ((args.map (labelTerm 0)).map (Term.subst g)) =
          ((args.map (fun v => v.subst (fun w => unlabelTerm (g w)))).map (labelTerm 0)) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun a ha => (ih_all a ha).2)
      rw [hsym_eq, hmap]

/-- Strict subterm for elements of `t.args` given `t.head.mkApps t.args = t`. -/
theorem strictSubterm_args_elem {sig : Sig} {t : Term sig} (heq : Term.mkApps t.head t.args = t)
    {j : Nat} (hj : j < t.args.length) : StrictSubterm t (t.args[j]'hj) := by
  have h0 : StrictSubterm (Term.mkApps t.head t.args) (t.args[j]'hj) :=
    strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro (t.args[j]'hj)
      (And.intro (List.getElem_mem hj) (Or.inl rfl))))
  exact Eq.mp (congrArg (fun x => StrictSubterm x (t.args[j]'hj)) heq) h0

/-- Appending a `Step` onto a `RedStar` yields `RedPlus`. -/
theorem redPlus_of_redStar_step {alpha : Type} {R : ARS alpha} {a b c : alpha}
    (hs : RedStar R a b) (hst : R b c) : RedPlus R a c := by
  induction hs generalizing c with
  | refl => exact RedPlus.single hst
  | tail _ h1 ih => exact RedPlus.tail (ih h1) hst

/-- Any confirmed entry in `confAt A B i f args t` ensures `t` lies in `baseBucket B (sig.symType f).targetSort`. -/
theorem mem_baseBucket_of_confAt_true {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) :
    forall (i : Nat) {f : sig.Sym} {args : List Nat} {t : Term sig},
      confAt A B i f args t = true -> Membership.mem (baseBucket B (sig.symType f).targetSort) t
  | 0, _, _, _, h => False.elim (nomatch h)
  | i + 1, f, args, t, h => by
    change (confAt A B i f args t ||
      A.rules.any (fun rl => ruleMatches B (confAt A B i) f rl args t)) = true at h
    cases (Bool.or_eq_true _ _).mp h with
    | inl hp => exact mem_baseBucket_of_confAt_true A B i hp
    | inr hr =>
      match List.any_eq_true.mp hr with
      | Exists.intro rl (And.intro _ hm) =>
        unfold ruleMatches at hm
        split at hm
        . dsimp only at hm
          split at hm
          . match List.any_eq_true.mp hm with
            | Exists.intro bs (And.intro _ hsem) =>
              exact mem_baseBucket_iff.mpr
                (mem_B_of_semMem (B := B) (iota := (sig.symType f).targetSort) hsem)
          . cases hm
        . cases hm

/-- Under `NoDup (pats.map Term.vars).flatten`, `findVarPatIdx pats k v` finds the exact position of `.var v`. -/
theorem findVarPatIdx_eq_of_getElem {sig : Sig} :
    forall (pats : List (Term sig)) (k : Nat) (v : Var sig) (j : Nat) (hj : j < pats.length),
      NoDup (pats.map Term.vars).flatten -> pats[j]'hj = .var v ->
      findVarPatIdx pats k v = some (k + j)
  | [], _, _, j, hj, _, _ => False.elim (Nat.not_lt_zero j hj)
  | .var w :: ps, k, v, 0, _, _, heq => by
    have e : w = v := Term.var.inj heq
    subst e; unfold findVarPatIdx; simp
  | .var w :: ps, k, v, j + 1, hj, hnd, heq => by
    have hsp := (noDup_append_iff (xs := [w]) (ys := (ps.map Term.vars).flatten)).mp hnd
    have hmem : Membership.mem ps (ps[j]'(Nat.lt_of_succ_lt_succ hj)) := List.getElem_mem _
    have hps_v : ps[j]'(Nat.lt_of_succ_lt_succ hj) = .var v := heq
    have hv_ps : Membership.mem (ps.map Term.vars).flatten v :=
      List.mem_flatten.mpr (Exists.intro [v]
        (And.intro (List.mem_map.mpr (Exists.intro (ps[j]'(Nat.lt_of_succ_lt_succ hj))
          (And.intro hmem (by rw [hps_v]; rfl)))) (List.mem_cons_self ..)))
    have hne : Not (w = v) := fun e => by subst e; exact hsp.2.2 w (List.mem_cons_self ..) hv_ps
    unfold findVarPatIdx; rw [ite_of_false hne]
    rw [findVarPatIdx_eq_of_getElem ps (k + 1) v j (Nat.lt_of_succ_lt_succ hj) hsp.2.1 heq]
    rw [Nat.add_assoc, Nat.add_comm 1 j]
  | .sym _ :: ps, k, v, j + 1, hj, hnd, heq => by
    have hsp := (noDup_append_iff (xs := []) (ys := (ps.map Term.vars).flatten)).mp hnd
    unfold findVarPatIdx
    rw [findVarPatIdx_eq_of_getElem ps (k + 1) v j (Nat.lt_of_succ_lt_succ hj) hsp.2.1 heq]
    rw [Nat.add_assoc, Nat.add_comm 1 j]
  | .app a b :: ps, k, v, j + 1, hj, hnd, heq => by
    have hsp := (noDup_append_iff (xs := (Term.app a b).vars) (ys := (ps.map Term.vars).flatten)).mp hnd
    unfold findVarPatIdx
    rw [findVarPatIdx_eq_of_getElem ps (k + 1) v j (Nat.lt_of_succ_lt_succ hj) hsp.2.1 heq]
    rw [Nat.add_assoc, Nat.add_comm 1 j]
  | .sym _ :: _, _, _, 0, _, _, heq => by cases heq
  | .app _ _ :: _, _, _, 0, _, _, heq => by cases heq

/-- Under `NoDup ws`, `findVarIdx ws k (ws[idx]'hi)` returns `some (k + idx)`. -/
theorem findVarIdx_eq_of_getElem {sig : Sig} :
    forall (ws : List (Var sig)) (k idx : Nat) (hi : idx < ws.length),
      NoDup ws -> findVarIdx ws k (ws[idx]'hi) = some (k + idx)
  | [], _, idx, hi, _ => False.elim (Nat.not_lt_zero idx hi)
  | w :: _, k, 0, _, _ => by unfold findVarIdx; simp
  | w :: ws, k, idx + 1, hi, hnd => by
    cases hnd with
    | cons hnot hnd_ws =>
      have hne : Not (w = ws[idx]'(Nat.lt_of_succ_lt_succ hi)) := fun e => by
        rw [e] at hnot; exact hnot (List.getElem_mem _)
      unfold findVarIdx; simp only [List.getElem_cons_succ]; rw [ite_of_false hne]
      rw [findVarIdx_eq_of_getElem ws (k + 1) idx (Nat.lt_of_succ_lt_succ hi) hnd_ws]
      rw [Nat.add_assoc, Nat.add_comm 1 idx]

/-- Every variable surviving in `(rhsBody.subst (substOfPairs bs))` is either a top-level
variable in `pats0` or one of `freshVs`. -/
theorem rhsBody_vars_inv {sig : Sig} {B : List (Term sig)} {rl : Rule sig} {f : sig.Sym}
    {pats0 : List (Term sig)} {freshVs : List (Var sig)} {bs : List (Prod (Var sig) (Term sig))}
    (hval : rl.Valid) (hlhs0 : rl.lhs = Term.mkApps (.sym f) pats0)
    (hnd_pats : NoDup (pats0.map Term.vars).flatten)
    (hsnd : NoDup (bs.map Prod.fst) /\
      (forall v, Membership.mem (bs.map Prod.fst) v ->
        Membership.mem (pats0.map Term.vars).flatten v /\
        Not (Exists fun j => Exists fun (hj : j < pats0.length) => pats0[j]'hj = .var v)) /\
      (forall q, Membership.mem bs q -> Membership.mem B q.2 /\ IsData q.2 /\ HasType q.2 q.1.2) /\
      (forall j (hj : j < pats0.length) (_hjA : j < pats0.length) (iota : sig.SortId),
        Not (Exists fun v => pats0[j]'hj = .var v) ->
        HasType (pats0[j]'hj) (.base iota) -> True) /\
      (forall j (hj : j < pats0.length),
        Not (Exists fun v => pats0[j]'hj = .var v) ->
        forall v, Membership.mem (pats0[j]'hj).vars v -> Membership.mem (bs.map Prod.fst) v))
    (hfresh : forall v, Membership.mem freshVs v -> Not (Membership.mem rl.lhs.vars v)) :
    forall {v : Var sig},
      Membership.mem ((Term.mkApps rl.rhs (freshVs.map Term.var)).subst (substOfPairs bs)).vars v ->
      (Not (findVarPatIdx pats0 0 v = none) /\ Membership.mem pats0 (.var v)) \/
      (findVarPatIdx pats0 0 v = none /\ Membership.mem freshVs v) := by
  let g0 := substOfPairs bs
  intro v hv
  have hv_mem : Membership.mem (pats0.map Term.vars).flatten v \/ Membership.mem freshVs v := by
    rw [Term.subst_mkApps, Term.vars_mkApps] at hv
    cases List.mem_append.mp hv with
    | inl hvr =>
      match mem_vars_subst_iff.mp hvr with
      | Exists.intro w (And.intro hw hvw) =>
        cases hwb : memBool w (bs.map Prod.fst) with
        | true =>
          match List.mem_map.mp ((memBool_eq_true_iff w (bs.map Prod.fst)).mp hwb) with
          | Exists.intro q0 (And.intro hqb hq1) =>
            have hgw : substOfPairs bs w = q0.2 :=
              substOfPairs_mem hsnd.1 (by cases q0; dsimp at hq1; rw [<- hq1]; exact hqb)
            rw [hgw, (hsnd.2.2.1 q0 hqb).2.1.2] at hvw
            exact False.elim (List.not_mem_nil hvw)
        | false =>
          have hnw : Not (Membership.mem (bs.map Prod.fst) w) := fun h => by
            have ht := (memBool_eq_true_iff w (bs.map Prod.fst)).mpr h; rw [hwb] at ht; cases ht
          rw [substOfPairs_not_mem hnw] at hvw
          cases List.mem_cons.mp hvw with
          | inl e =>
            subst e; left
            have hl := hval.2 v hw
            have hvc : (Term.sym f : Term sig).vars = [] := rfl
            rw [hlhs0, Term.vars_mkApps, hvc, List.nil_append] at hl; exact hl
          | inr hn => exact False.elim (List.not_mem_nil hn)
    | inr hvf =>
      right
      match List.mem_flatten.mp hvf with
      | Exists.intro l (And.intro hl hvl) =>
        match List.mem_map.mp hl with
        | Exists.intro tm (And.intro htm hte) =>
          subst hte
          match List.mem_map.mp htm with
          | Exists.intro tm0 (And.intro htm0 htme) =>
            subst htme
            match List.mem_map.mp htm0 with
            | Exists.intro w (And.intro hw hwe) =>
              subst hwe
              have hnot_bs : Not (Membership.mem (bs.map Prod.fst) w) := fun h => by
                have hvc : (Term.sym f : Term sig).vars = [] := rfl
                have hm_lhs : Membership.mem rl.lhs.vars w := by
                  rw [hlhs0, Term.vars_mkApps, hvc, List.nil_append]; exact (hsnd.2.1 w h).1
                exact hfresh w hw hm_lhs
              rw [Term.subst, substOfPairs_not_mem hnot_bs] at hvl
              cases List.mem_cons.mp hvl with
              | inl e => subst e; exact hw
              | inr hn => exact False.elim (List.not_mem_nil hn)
  cases hp0 : findVarPatIdx pats0 0 v with
  | some idx =>
    have hsp := findVarPatIdx_some pats0 0 v idx hp0
    rw [Nat.sub_zero] at hsp
    left; refine And.intro (by simp) ?_
    rw [<- hsp.2.2]; exact List.getElem_mem hsp.2.1
  | none =>
    right; refine And.intro rfl ?_
    cases hv_mem with
    | inr h => exact h
    | inl h_lhs =>
      exfalso
      match List.mem_flatten.mp h_lhs with
      | Exists.intro vs (And.intro hvs hvv) =>
        match List.mem_map.mp hvs with
        | Exists.intro p (And.intro hp hpeq) =>
          rw [<- hpeq] at hvv
          match List.getElem_of_mem hp with
          | Exists.intro j (Exists.intro hj hj_eq) =>
            have hnot_bs : Not (Membership.mem (bs.map Prod.fst) v) := by
              intro hv_bs
              rw [Term.subst_mkApps, Term.vars_mkApps] at hv
              cases List.mem_append.mp hv with
              | inl hvr =>
                match mem_vars_subst_iff.mp hvr with
                | Exists.intro w (And.intro _ hvw) =>
                  cases hwb : memBool w (bs.map Prod.fst) with
                  | true =>
                    match List.mem_map.mp ((memBool_eq_true_iff w (bs.map Prod.fst)).mp hwb) with
                    | Exists.intro q0 (And.intro hqb hq1) =>
                      have hgw : substOfPairs bs w = q0.2 :=
                        substOfPairs_mem hsnd.1 (by cases q0; dsimp at hq1; rw [<- hq1]; exact hqb)
                      rw [hgw, (hsnd.2.2.1 q0 hqb).2.1.2] at hvw
                      exact List.not_mem_nil hvw
                  | false =>
                    have hnw : Not (Membership.mem (bs.map Prod.fst) w) := fun h => by
                      have ht := (memBool_eq_true_iff w (bs.map Prod.fst)).mpr h; rw [hwb] at ht; cases ht
                    rw [substOfPairs_not_mem hnw] at hvw
                    cases List.mem_cons.mp hvw with
                    | inl e => subst e; exact hnw hv_bs
                    | inr hn => exact List.not_mem_nil hn
              | inr hvf =>
                match List.mem_flatten.mp hvf with
                | Exists.intro l (And.intro hl hvl) =>
                  match List.mem_map.mp hl with
                  | Exists.intro tm (And.intro htm hte) =>
                    subst hte
                    match List.mem_map.mp htm with
                    | Exists.intro tm0 (And.intro htm0 htme) =>
                      subst htme
                      match List.mem_map.mp htm0 with
                      | Exists.intro w (And.intro hw hwe) =>
                        subst hwe
                        have hnot_w : Not (Membership.mem (bs.map Prod.fst) w) := fun h => by
                          have hvc : (Term.sym f : Term sig).vars = [] := rfl
                          have hm_lhs : Membership.mem rl.lhs.vars w := by
                            rw [hlhs0, Term.vars_mkApps, hvc, List.nil_append]; exact (hsnd.2.1 w h).1
                          exact hfresh w hw hm_lhs
                        rw [Term.subst, substOfPairs_not_mem hnot_w] at hvl
                        cases List.mem_cons.mp hvl with
                        | inl e => subst e; exact hnot_w hv_bs
                        | inr hn => exact List.not_mem_nil hn
            cases hpj : pats0[j]'hj with
            | sym _ =>
              have hnv : Not (Exists fun x => pats0[j]'hj = .var x) := fun hex => by
                match hex with | Exists.intro _ e => rw [hpj] at e; cases e
              exact hnot_bs (hsnd.2.2.2.2 j hj hnv v (by rw [hj_eq]; exact hvv))
            | app _ _ =>
              have hnv : Not (Exists fun x => pats0[j]'hj = .var x) := fun hex => by
                match hex with | Exists.intro _ e => rw [hpj] at e; cases e
              exact hnot_bs (hsnd.2.2.2.2 j hj hnv v (by rw [hj_eq]; exact hvv))
            | var u =>
              rw [<- hj_eq, hpj] at hvv
              cases List.mem_cons.mp hvv with
              | inl e =>
                have heu : v = u := e; subst heu
                have hfp := findVarPatIdx_eq_of_getElem pats0 0 v j hj hnd_pats hpj
                rw [Nat.zero_add, hp0] at hfp; cases hfp
              | inr hn => exact List.not_mem_nil hn

/-- Mutual statement `(A)` of Lemma 5.5 at labeled term `q`. -/
def PropA {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym)
    (q : Term (LabSig sig)) : Prop :=
  forall (i : Nat) (f : sig.Sym) (hf : sig.isCtor f = false)
    (ss : List (Term (LabSig sig))) (As : List Nat) (t : Term sig)
    (hlen_ss : ss.length = (sig.symType f).argTypes.length)
    (hlen_As : As.length = (sig.symType f).argTypes.length),
    q = Term.mkApps (Term.sym (LabSym.defn f hf i)) ss ->
    (forall j (hj : j < (sig.symType f).argTypes.length),
      Approx A B syms ((sig.symType f).argTypes[j]'hj)
        (ss[j]'(by rw [hlen_ss]; exact hj)) (As[j]'(by rw [hlen_As]; exact hj))) ->
    Membership.mem (baseBucket B (sig.symType f).targetSort) t ->
    (confLim A B syms i f As t = true <->
      SemiOutermost (LabRules A.toRuleSet) q (labelTerm 0 t))

/-- Mutual statement `(B)` of Lemma 5.5 at labeled term `q`. -/
def PropB {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym)
    (q : Term (LabSig sig)) : Prop :=
  forall (ty : SType sig.SortId) (u : Term (LabSig sig)) (D : Nat)
    (ss : List (Term (LabSig sig))) (As : List Nat) (iota : sig.SortId) (t : Term sig)
    (hlen_ty : ss.length = ty.argTypes.length)
    (hlen_As : As.length = ty.argTypes.length),
    Approx A B syms ty u D ->
    ty.targetSort = iota ->
    (forall j (hj : j < ty.argTypes.length),
      Approx A B syms (ty.argTypes[j]'hj)
        (ss[j]'(by rw [hlen_ty]; exact hj)) (As[j]'(by rw [hlen_As]; exact hj))) ->
    q = Term.mkApps u ss ->
    Membership.mem (baseBucket B iota) t ->
    (semMem B iota (applyList B ty D As) t <->
      SemiOutermost (LabRules A.toRuleSet) q (labelTerm 0 t))

/-- Helper: lifts `Approx` across `v.args` concatenated with an outer spine `ss`. -/
theorem approx_spine_append {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym)
    {v : Term sig} {i : Nat} {delta : Subst (LabSig sig)} {eta : Var sig -> Nat}
    {ty0 : SType sig.SortId} {argTys : List (SType sig.SortId)} {ss : List (Term (LabSig sig))} {As : List Nat}
    (heq_v : Term.mkApps v.head v.args = v) (hv_safe : IsBSafe (fun t => Membership.mem B t) v)
    (hd_ty : TypedSubst delta)
    (hd_safe : forall x, Membership.mem v.vars x -> IsBSafe (bLabPred B) (delta x))
    (heta : forall x, Membership.mem v.vars x -> eta x < semCard B x.2)
    (hsub : forall x, Membership.mem v.vars x -> Approx A B syms x.2 (delta x) (eta x))
    (hlen_aT : argTys.length = v.args.length)
    (hargTys : forall j (hj : j < v.args.length), HasType (v.args[j]'hj) (argTys[j]'(by rw [hlen_aT]; exact hj)))
    (hlen_ss : ss.length = ty0.argTypes.length) (hlen_As : As.length = ty0.argTypes.length)
    (hss : forall j (hj : j < ty0.argTypes.length),
      Approx A B syms (ty0.argTypes[j]'hj)
        (ss[j]'(by rw [hlen_ss]; exact hj)) (As[j]'(by rw [hlen_As]; exact hj))) :
    let vs_lab := v.args.map (fun b => (labelTerm i b).subst delta)
    let Cs := v.args.map (nfVal B (confLim A B syms i) eta)
    forall j (hj : j < (argTys ++ ty0.argTypes).length),
      Approx A B syms ((argTys ++ ty0.argTypes)[j]'hj)
        ((vs_lab ++ ss)[j]'(by
          rw [List.length_append, List.length_map, <- hlen_aT, hlen_ss, <- List.length_append]; exact hj))
        ((Cs ++ As)[j]'(by
          rw [List.length_append, List.length_map, <- hlen_aT, hlen_As, <- List.length_append]; exact hj)) := by
  intro vs_lab Cs j hj
  cases hlt : decide (j < argTys.length) with
  | true =>
    have hj_aT := of_decide_eq_true hlt
    have hj0 : j < v.args.length := by rw [<- hlen_aT]; exact hj_aT
    have hjL : j < vs_lab.length := by simp only [vs_lab, List.length_map]; exact hj0
    have hjC : j < Cs.length := by simp only [Cs, List.length_map]; exact hj0
    rw [List.getElem_append_left hj_aT, List.getElem_append_left hjL, List.getElem_append_left hjC]
    simp only [vs_lab, Cs, List.getElem_map]
    have hsub_j : StrictSubterm v (v.args[j]'hj0) := strictSubterm_args_elem heq_v hj0
    exact Approx.mk (hargTys j hj0) (hv_safe.of_subterm (Or.inr hsub_j)) hd_ty
      (fun w hw => hd_safe w (mem_vars_of_subterm (Or.inr hsub_j) hw))
      (fun w hw => heta w (mem_vars_of_subterm (Or.inr hsub_j) hw))
      (fun w hw => hsub w (mem_vars_of_subterm (Or.inr hsub_j) hw))
  | false =>
    have hge := Nat.le_of_not_lt (of_decide_eq_false hlt)
    have hgeL : vs_lab.length <= j := by simp only [vs_lab, List.length_map, <- hlen_aT]; exact hge
    have hgeC : Cs.length <= j := by simp only [Cs, List.length_map, <- hlen_aT]; exact hge
    have hlen_lc : vs_lab.length = argTys.length := by simp only [vs_lab, List.length_map, hlen_aT]
    have hlen_cc : Cs.length = argTys.length := by simp only [Cs, List.length_map, hlen_aT]
    rw [List.getElem_append_right hge, List.getElem_append_right hgeL, List.getElem_append_right hgeC]
    simp only [hlen_lc, hlen_cc]
    have hj_ty : j - argTys.length < ty0.argTypes.length := by
      rw [List.length_append] at hj; exact Nat.sub_lt_left_of_lt_add hge hj
    exact hss (j - argTys.length) hj_ty

/-- Shared helper constructing the RHS `Approx` witness from rule substitution and `enumMatchBindings` proof. -/
theorem rhsBody_approx {sig : Sig} {A : FinATRS sig} {B : List (Term sig)} {syms : List sig.Sym}
    (hR : ValidConsFreeATRS A.toRuleSet) (hB : ValidBSet A.toRuleSet (fun t => Membership.mem B t))
    {rl : Rule sig} (hrl : Membership.mem A.rules rl)
    {f : sig.Sym} {pats0 : List (Term sig)} (hlhs0 : rl.lhs = Term.mkApps (.sym f) pats0)
    (hpat0 : forall p, Membership.mem pats0 p -> IsPattern p)
    (hnd_pats : NoDup (pats0.map Term.vars).flatten)
    {ss : List (Term (LabSig sig))} {As : List Nat}
    (hlen_ss : ss.length = (sig.symType f).argTypes.length)
    (hlen_As : As.length = (sig.symType f).argTypes.length)
    (hss : forall j (hj : j < (sig.symType f).argTypes.length),
      Approx A B syms ((sig.symType f).argTypes[j]'hj)
        (ss[j]'(by rw [hlen_ss]; exact hj)) (As[j]'(by rw [hlen_As]; exact hj)))
    (hle_As : pats0.length <= As.length)
    {bs : List (Prod (Var sig) (Term sig))}
    (hbs : Membership.mem (enumMatchBindings B pats0 (As.take pats0.length)) bs)
    {delta : Subst (LabSig sig)} (hd_ty : TypedSubst delta)
    (hd_pat : forall j (hj : j < pats0.length) v, pats0[j]'hj = .var v ->
      delta v = ss[j]'(Nat.lt_of_lt_of_le hj (by rw [hlen_ss, <- hlen_As]; exact hle_As)))
    (hd_fv : forall idx (hi : idx < (freshVars rl ((sig.symType f).argTypes.drop pats0.length)).length),
      let fv := (freshVars rl ((sig.symType f).argTypes.drop pats0.length))[idx]'hi
      delta fv = ss[pats0.length + idx]'(by
        have hlf : (freshVars rl ((sig.symType f).argTypes.drop pats0.length)).length =
            (sig.symType f).argTypes.length - pats0.length := by
          unfold freshVars; rw [mkVars_length, List.length_drop]
        rw [hlen_ss]; rw [hlf] at hi; exact Nat.add_lt_of_lt_sub' hi))
    (i' : Nat) :
    let freshVs := freshVars rl ((sig.symType f).argTypes.drop pats0.length)
    let rhsBody := Term.mkApps rl.rhs (freshVs.map Term.var)
    let g0 := substOfPairs bs
    Approx A B syms (.base (sig.symType f).targetSort)
      ((labelTerm i' (rhsBody.subst g0)).subst delta)
      (nfVal B (confLim A B syms i') (mkEta pats0 freshVs As) (rhsBody.subst g0)) := by
  intro freshVs rhsBody g0
  have hrl_cf := hR rl hrl
  have hval := hrl_cf.1
  have hhd_rl : rl.lhs.head = .sym f := by rw [hlhs0, Term.head_mkApps]; rfl
  have hpats_rl : rl.lhs.args = pats0 := by rw [hlhs0, Term.args_mkApps]; exact List.nil_append _
  have hss_facts : forall j (hj : j < (sig.symType f).argTypes.length),
      IsBSafe (bLabPred B) (ss[j]'(by rw [hlen_ss]; exact hj)) /\
      As[j]'(by rw [hlen_As]; exact hj) < semCard B ((sig.symType f).argTypes[j]'hj) :=
    fun j hj => And.intro ((Approx.facts hB (hss j hj)).2.2) ((Approx.facts hB (hss j hj)).2.1)
  have hbs_ok := bSafe_rhsBody_subst hR hB hrl hhd_rl hlen_As (fun j hj => (hss_facts j hj).2)
    (by rw [hpats_rl]; exact hle_As) (by rw [hpats_rl]; exact hbs)
  rw [hpats_rl] at hbs_ok
  have hsnd := enumMatchBindings_sound hB.is_data hB.subterm_closed pats0
    (As.take pats0.length) hpat0 hnd_pats bs hbs
  have hle_ss : pats0.length <= ss.length := by rw [hlen_ss, <- hlen_As]; exact hle_As
  match hval.1 with
  | Exists.intro ty0 (And.intro hlhs_ty _) =>
    rw [hlhs0] at hlhs_ty
    match HasType.mkApps_iff.mp hlhs_ty with
    | Exists.intro argTys (Exists.intro hlen_aT (And.intro hfsym hargTys)) =>
      have hf_eq : sig.symType f = argTys.foldr SType.arr ty0 := Option.some.inj hfsym
      have harg_eq : (sig.symType f).argTypes = argTys ++ ty0.argTypes := by
        rw [hf_eq, SType.argTypes_foldr_arr]
      have hinv := @rhsBody_vars_inv sig B rl f pats0 freshVs bs hval hlhs0 hnd_pats
        (And.intro hsnd.1 (And.intro hsnd.2.1 (And.intro hsnd.2.2.1
          (And.intro (fun _ _ _ _ _ _ => True.intro) hsnd.2.2.2.2))))
        (fun _ hv => freshVars_not_mem_lhs hv)
      have hpair : forall v, Membership.mem (rhsBody.subst g0).vars v ->
          IsBSafe (bLabPred B) (delta v) /\ Approx A B syms v.2 (delta v) (mkEta pats0 freshVs As v) := by
        intro v hv
        cases hinv hv with
        | inl hpat_v =>
          cases hp0 : findVarPatIdx pats0 0 v with
          | none => exact False.elim (hpat_v.1 (by simp [hp0]))
          | some idx =>
            have hsp := findVarPatIdx_some pats0 0 v idx hp0
            rw [Nat.sub_zero] at hsp
            have hi_ar : idx < (sig.symType f).argTypes.length := by
              rw [<- hlen_As]; exact Nat.lt_of_lt_of_le hsp.2.1 hle_As
            have hty_p := hargTys idx hsp.2.1
            rw [hsp.2.2] at hty_p
            have hv_ty : v.2 = (sig.symType f).argTypes[idx]'hi_ar := by
              have h1 : v.2 = argTys[idx]'(by rw [hlen_aT]; exact hsp.2.1) := Option.some.inj hty_p
              have h2 : (sig.symType f).argTypes[idx]'hi_ar =
                  argTys[idx]'(by rw [hlen_aT]; exact hsp.2.1) := by
                simp only [harg_eq]; rw [List.getElem_append_left (by rw [hlen_aT]; exact hsp.2.1)]
              exact h1.trans h2.symm
            have hmk_eq : mkEta pats0 freshVs As v = As[idx]'(by rw [hlen_As]; exact hi_ar) := by
              dsimp only [mkEta]; rw [hp0]
              simp [List.getD, List.getElem?_eq_getElem (by rw [hlen_As]; exact hi_ar)]
            rw [hd_pat idx hsp.2.1 v hsp.2.2, hmk_eq]
            exact And.intro (hss_facts idx hi_ar).1 (by rw [hv_ty]; exact hss idx hi_ar)
        | inr hfv_v =>
          match (findVarIdx_spec freshVs 0 v).2 hfv_v.2 with
          | Exists.intro idx hfv =>
            have hsi := (findVarIdx_spec freshVs 0 v).1 idx hfv
            rw [Nat.sub_zero] at hsi
            have hlen_f : freshVs.length = (sig.symType f).argTypes.length - pats0.length := by
              dsimp only [freshVs, freshVars]; rw [mkVars_length, List.length_drop]
            have hi_ar : pats0.length + idx < (sig.symType f).argTypes.length := by
              have hi0 := hsi.2.1; rw [hlen_f] at hi0; exact Nat.add_lt_of_lt_sub' hi0
            have hi_drop : idx < ((sig.symType f).argTypes.drop pats0.length).length := by
              rw [List.length_drop, <- hlen_f]; exact hsi.2.1
            have hv_ty : v.2 = (sig.symType f).argTypes[pats0.length + idx]'hi_ar := by
              have hget := congrArg Prod.snd (getElem_mkVars
                (Nat.max (maxVarId rl.lhs) (maxVarId rl.rhs) + 1)
                ((sig.symType f).argTypes.drop pats0.length) idx (by rw [mkVars_length]; exact hi_drop))
              have hget' : (freshVs[idx]'hsi.2.1).2 =
                  ((sig.symType f).argTypes.drop pats0.length)[idx]'hi_drop := hget
              rw [hsi.2.2, List.getElem_drop] at hget'; exact hget'
            have hd_eq : delta v = ss[pats0.length + idx]'(by rw [hlen_ss]; exact hi_ar) := by
              rw [<- hsi.2.2]; exact hd_fv idx hsi.2.1
            have hmk_eq : mkEta pats0 freshVs As v = As[pats0.length + idx]'(by rw [hlen_As]; exact hi_ar) := by
              dsimp only [mkEta]; rw [hfv_v.1, hfv]
              simp [List.getD, List.getElem?_eq_getElem (by rw [hlen_As]; exact hi_ar)]
            rw [hd_eq, hmk_eq]
            exact And.intro (hss_facts (pats0.length + idx) hi_ar).1
              (by rw [hv_ty]; exact hss (pats0.length + idx) hi_ar)
      exact Approx.mk hbs_ok.1 hbs_ok.2.1 hd_ty
        (fun v hv => (hpair v hv).1) hbs_ok.2.2
        (fun v hv => (hpair v hv).2)

/-- `findVarPatIdx pats0 0 fv = none` for any variable `fv` in `freshVars rl rest`. -/
theorem findVarPatIdx_freshVars_none {sig : Sig} {rl : Rule sig} {f : sig.Sym}
    {pats0 : List (Term sig)} {rest : List (SType sig.SortId)}
    (hlhs0 : rl.lhs = Term.mkApps (.sym f) pats0)
    {fv : Var sig} (hfv : Membership.mem (freshVars rl rest) fv) :
    findVarPatIdx pats0 0 fv = none := by
  cases hp0 : findVarPatIdx pats0 0 fv with
  | none => rfl
  | some j0 =>
    have hsp := findVarPatIdx_some pats0 0 fv j0 hp0
    rw [Nat.sub_zero] at hsp
    have hvc : (Term.sym f : Term sig).vars = [] := rfl
    have hm_lhs : Membership.mem rl.lhs.vars fv := by
      rw [hlhs0, Term.vars_mkApps, hvc, List.nil_append]
      exact List.mem_flatten.mpr (Exists.intro [fv]
        (And.intro (List.mem_map.mpr (Exists.intro (.var fv)
          (And.intro (by rw [<- hsp.2.2]; exact List.getElem_mem hsp.2.1) rfl)))
          (List.mem_cons_self ..)))
    exact False.elim (freshVars_not_mem_lhs hfv hm_lhs)

/-- Substitution mapping rule LHS pattern variables and extra argument variables to `ss`,
and optionally mapping inner pattern variables via `bs`. -/
def ruleEnvSubst {sig : Sig} (pats0 : List (Term sig)) (freshVs : List (Var sig))
    (ss : List (Term (LabSig sig))) (bs : List (Prod (Var sig) (Term sig)))
    (useBs : Bool) : Subst (LabSig sig) := fun v =>
  match findVarPatIdx pats0 0 v with
  | some idx => ss.getD idx (labelTerm 0 (.var v))
  | none =>
    match findVarIdx freshVs 0 v with
    | some idx => ss.getD (pats0.length + idx) (labelTerm 0 (.var v))
    | none =>
      if useBs && memBool v (bs.map Prod.fst) then labelTerm 0 (substOfPairs bs v)
      else labelTerm 0 (.var v)

/-- `ruleEnvSubst` is well-typed when `ss` and `bs` match the rule argument types. -/
theorem ruleEnvSubst_typed {sig : Sig} {rl : Rule sig} {f : sig.Sym}
    {pats0 : List (Term sig)} {freshVs : List (Var sig)}
    {ss : List (Term (LabSig sig))} {bs : List (Prod (Var sig) (Term sig))} {useBs : Bool}
    {ty0 : SType sig.SortId} {argTys : List (SType sig.SortId)}
    (hlen_aT : argTys.length = pats0.length)
    (hf_eq : sig.symType f = argTys.foldr SType.arr ty0)
    (hargTys : forall j (hj : j < pats0.length),
      HasType (pats0[j]'hj) (argTys[j]'(by rw [hlen_aT]; exact hj)))
    (hfv_def : freshVs = freshVars rl ((sig.symType f).argTypes.drop pats0.length))
    (hlen_ss : ss.length = (sig.symType f).argTypes.length)
    (hle_ar : pats0.length <= (sig.symType f).argTypes.length)
    (hss_ty : forall j (hj : j < (sig.symType f).argTypes.length),
      HasType (ss[j]'(by rw [hlen_ss]; exact hj)) ((sig.symType f).argTypes[j]'hj))
    (hbs_nd : NoDup (bs.map Prod.fst))
    (hbs_ty : forall q, Membership.mem bs q -> HasType q.2 q.1.2) :
    TypedSubst (ruleEnvSubst pats0 freshVs ss bs useBs) := by
  have harg_eq : (sig.symType f).argTypes = argTys ++ ty0.argTypes := by
    rw [hf_eq, SType.argTypes_foldr_arr]
  intro v
  let v0 : Var sig := v
  change HasType (ruleEnvSubst pats0 freshVs ss bs useBs v0) v0.2
  dsimp only [ruleEnvSubst]
  cases hpv : findVarPatIdx pats0 0 v0 with
  | some idx =>
    have hsp := findVarPatIdx_some pats0 0 v0 idx hpv
    rw [Nat.sub_zero] at hsp
    have hi_ar : idx < (sig.symType f).argTypes.length := Nat.lt_of_lt_of_le hsp.2.1 hle_ar
    have hi_ss : idx < ss.length := by rw [hlen_ss]; exact hi_ar
    dsimp only
    rw [list_getD_eq_getElem _ _ hi_ss]
    have hty_v : HasType (.var v0 : Term sig) (argTys[idx]'(by rw [hlen_aT]; exact hsp.2.1)) := by
      have hty_p := hargTys idx hsp.2.1; rw [hsp.2.2] at hty_p; exact hty_p
    have hv_eq : v0.2 = (sig.symType f).argTypes[idx]'hi_ar := by
      have h1 : v0.2 = argTys[idx]'(by rw [hlen_aT]; exact hsp.2.1) := Option.some.inj hty_v
      have h2 : (sig.symType f).argTypes[idx]'hi_ar =
          argTys[idx]'(by rw [hlen_aT]; exact hsp.2.1) := by
        simp only [harg_eq]; rw [List.getElem_append_left (by rw [hlen_aT]; exact hsp.2.1)]
      exact h1.trans h2.symm
    rw [hv_eq]; exact hss_ty idx hi_ar
  | none =>
    dsimp only
    cases hfv : findVarIdx freshVs 0 v0 with
    | some idx =>
      have hsi := (findVarIdx_spec freshVs 0 v0).1 idx hfv
      rw [Nat.sub_zero] at hsi
      have hlen_f : freshVs.length = (sig.symType f).argTypes.length - pats0.length := by
        rw [hfv_def]; unfold freshVars; rw [mkVars_length, List.length_drop]
      have hi_ar : pats0.length + idx < (sig.symType f).argTypes.length := by
        have hi0 := hsi.2.1; rw [hlen_f] at hi0; exact Nat.add_lt_of_lt_sub' hi0
      have hi_ss : pats0.length + idx < ss.length := by rw [hlen_ss]; exact hi_ar
      dsimp only
      rw [list_getD_eq_getElem _ _ hi_ss]
      have hi_drop : idx < ((sig.symType f).argTypes.drop pats0.length).length := by
        rw [List.length_drop, <- hlen_f]; exact hsi.2.1
      have hv_eq : v0.2 = (sig.symType f).argTypes[pats0.length + idx]'hi_ar := by
        have hget := congrArg Prod.snd (getElem_mkVars
          (Nat.max (maxVarId rl.lhs) (maxVarId rl.rhs) + 1)
          ((sig.symType f).argTypes.drop pats0.length) idx (by rw [mkVars_length]; exact hi_drop))
        have h1 : v0.2 = (freshVs[idx]'hsi.2.1).2 := congrArg Prod.snd hsi.2.2.symm
        have h2 : (freshVs[idx]'hsi.2.1).2 =
            ((sig.symType f).argTypes.drop pats0.length)[idx]'hi_drop := by
          have haux : forall (l : List (Var sig)) (hl : idx < l.length),
              l = mkVars (Nat.max (maxVarId rl.lhs) (maxVarId rl.rhs) + 1)
                ((sig.symType f).argTypes.drop pats0.length) ->
              (l[idx]'hl).2 = ((sig.symType f).argTypes.drop pats0.length)[idx]'hi_drop := by
            intro l hl heq; subst heq; exact hget
          exact haux freshVs hsi.2.1 hfv_def
        rw [List.getElem_drop] at h2
        exact h1.trans h2
      rw [hv_eq]; exact hss_ty (pats0.length + idx) hi_ar
    | none =>
      dsimp only
      split
      . next hmb =>
        have hm := ((Bool.and_eq_true _ _).mp hmb).2
        match List.mem_map.mp ((memBool_eq_true_iff v0 (bs.map Prod.fst)).mp hm) with
        | Exists.intro q0 (And.intro hqb hq1) =>
          have hq1_e : q0.1 = v0 := hq1
          have hgw : substOfPairs bs v0 = q0.2 :=
            substOfPairs_mem hbs_nd (by cases q0; dsimp at hq1_e; rw [<- hq1_e]; exact hqb)
          have hq_ty := hbs_ty q0 hqb
          rw [hq1_e, <- hgw] at hq_ty
          unfold HasType; rw [typeOf?_labelTerm]; exact hq_ty
      . exact rfl

/-- Value of `ruleEnvSubst` at any top-level pattern variable `pats0[j] = .var v`. -/
theorem ruleEnvSubst_pat_eq {sig : Sig} {pats0 : List (Term sig)} {freshVs : List (Var sig)}
    {ss : List (Term (LabSig sig))} {bs : List (Prod (Var sig) (Term sig))} {useBs : Bool}
    (hnd_pats : NoDup (pats0.map Term.vars).flatten) (hle_ss : pats0.length <= ss.length)
    {j : Nat} (hj : j < pats0.length) {v : Var sig} (hpj : pats0[j]'hj = .var v) :
    ruleEnvSubst pats0 freshVs ss bs useBs v = ss[j]'(Nat.lt_of_lt_of_le hj hle_ss) := by
  have hfvp := findVarPatIdx_eq_of_getElem pats0 0 v j hj hnd_pats hpj
  rw [Nat.zero_add] at hfvp
  dsimp only [ruleEnvSubst]; rw [hfvp]
  exact list_getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hj hle_ss)

/-- Value of `ruleEnvSubst` at any fresh extra-argument variable `freshVs[idx]`. -/
theorem ruleEnvSubst_fresh_eq {sig : Sig} {rl : Rule sig} {f : sig.Sym}
    {pats0 : List (Term sig)} {freshVs : List (Var sig)}
    {ss : List (Term (LabSig sig))} {bs : List (Prod (Var sig) (Term sig))} {useBs : Bool}
    (hlhs0 : rl.lhs = Term.mkApps (.sym f) pats0)
    (hfv_def : freshVs = freshVars rl ((sig.symType f).argTypes.drop pats0.length))
    (hlen_ss : ss.length = (sig.symType f).argTypes.length)
    {idx : Nat} (hi : idx < freshVs.length) :
    ruleEnvSubst pats0 freshVs ss bs useBs (freshVs[idx]'hi) =
      ss[pats0.length + idx]'(by
        have hlen_f : freshVs.length = (sig.symType f).argTypes.length - pats0.length := by
          rw [hfv_def]; unfold freshVars; rw [mkVars_length, List.length_drop]
        rw [hlen_ss]; rw [hlen_f] at hi; exact Nat.add_lt_of_lt_sub' hi) := by
  have hnot_pat := findVarPatIdx_freshVars_none hlhs0
    (by rw [<- hfv_def]; exact List.getElem_mem hi)
  have hnd_f : NoDup freshVs := by rw [hfv_def]; unfold freshVars; exact noDup_mkVars _ _
  have hfv_idx := findVarIdx_eq_of_getElem freshVs 0 idx hi hnd_f
  rw [Nat.zero_add] at hfv_idx
  dsimp only [ruleEnvSubst]; rw [hnot_pat, hfv_idx]
  exact list_getD_eq_getElem _ _ _

/-- `sArgs_lab.drop (pats0.map (labelTerm 0)).length` equals `freshVs.map (ruleEnvSubst ...)`. -/
theorem ruleEnvSubst_drop_eq {sig : Sig} {rl : Rule sig} {f : sig.Sym}
    {pats0 : List (Term sig)} {freshVs : List (Var sig)}
    {ss sArgs_lab : List (Term (LabSig sig))} {bs : List (Prod (Var sig) (Term sig))} {useBs : Bool}
    (hlhs0 : rl.lhs = Term.mkApps (.sym f) pats0)
    (hfv_def : freshVs = freshVars rl ((sig.symType f).argTypes.drop pats0.length))
    (hlen_ss : ss.length = (sig.symType f).argTypes.length)
    (hsArgs_eq : sArgs_lab = ss) :
    sArgs_lab.drop (pats0.map (labelTerm 0)).length =
      freshVs.map (ruleEnvSubst pats0 freshVs ss bs useBs) := by
  rw [hsArgs_eq, List.length_map]
  have hlen_f : freshVs.length = (sig.symType f).argTypes.length - pats0.length := by
    rw [hfv_def]; unfold freshVars; rw [mkVars_length, List.length_drop]
  have hlen_l : (ss.drop pats0.length).length = freshVs.length := by
    rw [List.length_drop, hlen_f, hlen_ss]
  have hlen_r : (freshVs.map (ruleEnvSubst pats0 freshVs ss bs useBs)).length = freshVs.length :=
    List.length_map ..
  refine List.ext_getElem (hlen_l.trans hlen_r.symm) (fun idx hi1 hi2 => ?_)
  have hi_f : idx < freshVs.length := by rw [<- hlen_r]; exact hi2
  have hfr := ruleEnvSubst_fresh_eq hlhs0 hfv_def hlen_ss (bs := bs) (useBs := useBs) hi_f
  have hg1 : (ss.drop pats0.length)[idx]'hi1 = ss[pats0.length + idx]'(by
    rw [List.length_drop] at hi1; exact Nat.add_lt_of_lt_sub' hi1) := List.getElem_drop
  have hg2 : (freshVs.map (ruleEnvSubst pats0 freshVs ss bs useBs))[idx]'hi2 =
      ruleEnvSubst pats0 freshVs ss bs useBs (freshVs[idx]'hi_f) :=
    List.getElem_map (f := (ruleEnvSubst pats0 freshVs ss bs useBs : Var sig -> Term (LabSig sig)))
  exact hg1.trans (hfr.symm.trans hg2.symm)

/-- Shared spine-reduction + labeled-rule-application witness yielding `RedSub q_cont q`. -/
theorem ruleEnvSubst_pre_red {sig : Sig} {A : FinATRS sig} {i' : Nat} {f : sig.Sym}
    (hf : sig.isCtor f = false) {pats0 : List (Term sig)}
    {sArgs_lab : List (Term (LabSig sig))} {g : Subst (LabSig sig)}
    {q rhs_lab : Term (LabSig sig)}
    (hq : q = Term.mkApps (Term.sym (LabSym.defn f hf (i' + 1))) sArgs_lab)
    (hle : (pats0.map (labelTerm 0)).length <= sArgs_lab.length)
    (hvar : forall j (hj : j < (pats0.map (labelTerm 0)).length) (v : Var (LabSig sig)),
      (pats0.map (labelTerm 0))[j]'hj = .var v ->
      sArgs_lab[j]'(Nat.lt_of_lt_of_le hj hle) = g v)
    (hargs : forall j (hj : j < (pats0.map (labelTerm 0)).length),
      Not (Exists fun v => (pats0.map (labelTerm 0))[j]'hj = .var v) ->
      SemiOutermost (LabRules A.toRuleSet)
        (sArgs_lab[j]'(Nat.lt_of_lt_of_le hj hle))
        (((pats0.map (labelTerm 0))[j]'hj).subst g))
    (hmem_lab : LabRules A.toRuleSet
      (Rule.mk (Term.mkApps (Term.sym (LabSym.defn f hf (i' + 1))) (pats0.map (labelTerm 0))) rhs_lab))
    (hg_ty : TypedSubst g) :
    RedSub (LabRules A.toRuleSet)
      (Term.mkApps (rhs_lab.subst g) (sArgs_lab.drop (pats0.map (labelTerm 0)).length)) q := by
  have hpre_red : RedStar (Step (LabRules A.toRuleSet))
      (Term.mkApps (Term.sym (LabSym.defn f hf (i' + 1)))
        (sArgs_lab.take (pats0.map (labelTerm 0)).length))
      (Term.mkApps (Term.sym (LabSym.defn f hf (i' + 1)))
        ((pats0.map (labelTerm 0)).map (Term.subst g))) := by
    refine RedStar.mkApps_args (by
      have h1 : (sArgs_lab.take (pats0.map (labelTerm 0)).length).length = (pats0.map (labelTerm 0)).length :=
        List.length_take_of_le hle
      have h2 : ((pats0.map (labelTerm 0)).map (Term.subst g)).length = (pats0.map (labelTerm 0)).length :=
        List.length_map ..
      exact h1.trans h2.symm) (fun j hj => ?_)
    have hj_len : j < (pats0.map (labelTerm 0)).length := by
      rw [List.length_take_of_le hle] at hj; exact hj
    have hj0 : j < pats0.length := by rw [List.length_map] at hj_len; exact hj_len
    simp only [List.getElem_take]
    rw [List.getElem_map]
    cases hpv : pats0[j]'hj0 with
    | var w =>
      have hw := hvar j hj_len w (by rw [List.getElem_map, hpv]; rfl)
      rw [List.getElem_map, hpv, labelTerm]
      change RedStar _ (sArgs_lab[j]'_) (g w)
      rw [hw]; exact RedStar.refl _
    | sym c =>
      exact (hargs j hj_len (fun hex => by
        match hex with
        | Exists.intro _ e =>
          rw [List.getElem_map, hpv] at e
          cases hc : sig.isCtor c <;>
            (try rw [labelTerm_sym_ctor 0 hc] at e) <;>
            (try rw [labelTerm_sym_defn 0 hc] at e) <;>
            cases e)).toRedStar
    | app _ _ =>
      exact (hargs j hj_len (fun hex => by
        match hex with | Exists.intro _ e => rw [List.getElem_map, hpv] at e; cases e)).toRedStar
  have h1_red : RedStar (Step (LabRules A.toRuleSet)) q
      (Term.mkApps (Term.mkApps (Term.sym (LabSym.defn f hf (i' + 1)))
        ((pats0.map (labelTerm 0)).map (Term.subst g)))
        (sArgs_lab.drop (pats0.map (labelTerm 0)).length)) := by
    have hsplit : q = Term.mkApps
        (Term.mkApps (Term.sym (LabSym.defn f hf (i' + 1)))
          (sArgs_lab.take (pats0.map (labelTerm 0)).length))
        (sArgs_lab.drop (pats0.map (labelTerm 0)).length) := by
      rw [hq, <- Term.mkApps_append, List.take_append_drop]
    rw [hsplit]
    exact RedStar.mkApps_left hpre_red (sArgs_lab.drop (pats0.map (labelTerm 0)).length)
  have h2_step : Step (LabRules A.toRuleSet)
      (Term.mkApps (Term.mkApps (Term.sym (LabSym.defn f hf (i' + 1)))
        ((pats0.map (labelTerm 0)).map (Term.subst g)))
        (sArgs_lab.drop (pats0.map (labelTerm 0)).length))
      (Term.mkApps (rhs_lab.subst g) (sArgs_lab.drop (pats0.map (labelTerm 0)).length)) := by
    have hsl : (Term.mkApps (Term.sym (LabSym.defn f hf (i' + 1)))
          (pats0.map (labelTerm 0))).subst g =
        Term.mkApps (Term.sym (LabSym.defn f hf (i' + 1)))
          ((pats0.map (labelTerm 0)).map (Term.subst g)) := Term.subst_mkApps ..
    rw [<- hsl]; exact Step.mkApps_left (Step.rule hmem_lab g hg_ty) _
  exact Or.inl (redPlus_of_redStar_step h1_red h2_step)

/-- `subst (substOfPairs bs)` followed by `labelTerm i'` leaves `freshVs.map Term.var` variables unchanged. -/
theorem rhsBody_right_label {sig : Sig} {rl : Rule sig} {f : sig.Sym}
    {pats0 : List (Term sig)} {freshVs : List (Var sig)} {bs : List (Prod (Var sig) (Term sig))}
    (hlhs0 : rl.lhs = Term.mkApps (.sym f) pats0)
    (hsnd_pat : forall v, Membership.mem (bs.map Prod.fst) v ->
      Membership.mem (pats0.map Term.vars).flatten v /\
      Not (Exists fun j => Exists fun (hj : j < pats0.length) => pats0[j]'hj = .var v))
    (hfresh : forall v, Membership.mem freshVs v -> Not (Membership.mem rl.lhs.vars v))
    (i' : Nat) :
    ((freshVs.map Term.var).map (Term.subst (substOfPairs bs))).map (labelTerm i') =
    freshVs.map (fun v => labelTerm i' (.var v)) := by
  simp only [List.map_map]
  refine List.map_congr_left (fun v hv => ?_)
  have hnot_bs : Not (Membership.mem (bs.map Prod.fst) v) := fun h => by
    have hvc : (Term.sym f : Term sig).vars = [] := rfl
    have hm_lhs : Membership.mem rl.lhs.vars v := by
      rw [hlhs0, Term.vars_mkApps, hvc, List.nil_append]; exact (hsnd_pat v h).1
    exact hfresh v hv hm_lhs
  dsimp only [Function.comp_apply, Term.subst]
  rw [substOfPairs_not_mem hnot_bs]

/-- Core mutual proof of `(PropA q /\ PropB q)` by induction on `Acc (RedSub (LabRules A.toRuleSet)) q`. -/
theorem lem55_AB_aux {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym)
    (hsym : forall f : sig.Sym, Membership.mem syms f)
    (hR : ValidConsFreeATRS A.toRuleSet)
    (hB : ValidBSet A.toRuleSet (fun t => Membership.mem B t)) :
    forall q : Term (LabSig sig),
      Acc (RedSub (LabRules A.toRuleSet)) q ->
      PropA A B syms q /\ PropB A B syms q := by
  intro q hacc
  induction hacc using Acc.rec with
  | intro q hacc_q ih =>
    have hPropA : PropA A B syms q := by
      intro i f hf ss As t hlen_ss hlen_As hq hss ht_buck
      have hss_facts : forall j (hj : j < (sig.symType f).argTypes.length),
          HasType (ss[j]'(by rw [hlen_ss]; exact hj)) ((sig.symType f).argTypes[j]'hj) /\
          As[j]'(by rw [hlen_As]; exact hj) < semCard B ((sig.symType f).argTypes[j]'hj) /\
          IsBSafe (bLabPred B) (ss[j]'(by rw [hlen_ss]; exact hj)) :=
        fun j hj => (Approx.facts hB) (hss j hj)
      have hsub_ss : forall j (hj : j < ss.length), RedSub (LabRules A.toRuleSet) (ss[j]'hj) q := by
        intro j hj; refine Or.inr ?_; rw [hq]
        exact strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro _ (And.intro (List.getElem_mem hj) (Or.inl rfl))))
      constructor
      . -- (A) only if case
        intro hconf
        cases i with
        | zero =>
          unfold confLim at hconf; simp only [Nat.min_def] at hconf; cases hconf
        | succ i' =>
          cases hprev : confLim A B syms i' f As t with
          | true =>
            let q' := Term.mkApps (Term.sym (LabSym.defn f hf i')) ss
            have hstep : Step (LabRules A.toRuleSet) q q' := by
              rw [hq]
              exact Step.mkApps_left (Step.rule (LabRules.dec f hf i') (fun v => .var v) (fun _ => rfl)) ss
            have hso' := ((ih q' (Or.inl (RedPlus.single hstep))).1 i' f hf ss As t
              hlen_ss hlen_As rfl hss ht_buck).mp hprev
            rw [hq]
            refine SemiOutermost.rule (LabRules.dec f hf i') (fun _ h => False.elim (List.not_mem_nil h))
              (Nat.zero_le _) (fun v => .var v) (fun _ => rfl)
              (fun j hj => False.elim (Nat.not_lt_zero j hj))
              (fun j hj => False.elim (Nat.not_lt_zero j hj))
              (fun j hj => False.elim (Nat.not_lt_zero j hj)) ?_
            have hq_eq : Term.mkApps ((Term.sym (LabSym.defn f hf i')).subst (fun v => .var v))
                (ss.drop ([] : List (Term (LabSig sig))).length) = q' := rfl
            rw [hq_eq]; exact hso'
          | false =>
            match confLim_rule_match_of_new A B syms hconf hprev with
            | Exists.intro rl (And.intro hrl hmatch) =>
              have hrl_cf := hR rl hrl
              have hval := hrl_cf.1
              have hctor := hrl_cf.2.1
              have hll := hrl_cf.2.2.1
              unfold ruleMatches at hmatch
              split at hmatch
              . next hhd =>
                dsimp only at hmatch
                split at hmatch
                . next hle =>
                  match List.any_eq_true.mp hmatch with
                  | Exists.intro bs (And.intro hbs hsem_rhs) =>
                    match hctor with
                    | Exists.intro f0 (Exists.intro pats0 (And.intro hf0 (And.intro hlhs0 hpat0))) =>
                      have heq_f : f0 = f := by
                        rw [hlhs0, Term.head_mkApps] at hhd; exact Term.sym.inj hhd
                      clear hf0
                      subst f0
                      have hpats_eq : rl.lhs.args = pats0 := by
                        rw [hlhs0, Term.args_mkApps]; exact List.nil_append _
                      rw [hpats_eq] at hle hbs hsem_rhs
                      have hle_ss : pats0.length <= ss.length := by rw [hlen_ss, <- hlen_As]; exact hle
                      have hle_ar : pats0.length <= (sig.symType f).argTypes.length := by
                        rw [<- hlen_As]; exact hle
                      have hnd_pats : NoDup (pats0.map Term.vars).flatten := by
                        have hv := hll; unfold Rule.IsLeftLinear at hv
                        have hvc : (Term.sym f : Term sig).vars = [] := rfl
                        rw [hlhs0, Term.vars_mkApps, hvc, List.nil_append] at hv; exact hv
                      have hsnd := enumMatchBindings_sound hB.is_data hB.subterm_closed pats0
                        (As.take pats0.length) hpat0 hnd_pats bs hbs
                      let g0 : Subst sig := substOfPairs bs
                      let freshVs := freshVars rl ((sig.symType f).argTypes.drop pats0.length)
                      let rhsBody := Term.mkApps rl.rhs (freshVs.map Term.var)
                      let g_sub : Subst (LabSig sig) := ruleEnvSubst pats0 freshVs ss bs true
                      match hval.1 with
                      | Exists.intro ty0 (And.intro hlhs_ty _) =>
                        rw [hlhs0] at hlhs_ty
                        match HasType.mkApps_iff.mp hlhs_ty with
                        | Exists.intro argTys (Exists.intro hlen_aT (And.intro hfsym hargTys)) =>
                          have hf_eq : sig.symType f = argTys.foldr SType.arr ty0 := Option.some.inj hfsym
                          have harg_eq : (sig.symType f).argTypes = argTys ++ ty0.argTypes := by
                            rw [hf_eq, SType.argTypes_foldr_arr]
                          have hg_ty : TypedSubst g_sub := ruleEnvSubst_typed hlen_aT hf_eq hargTys rfl
                            hlen_ss hle_ar (fun j hj => (hss_facts j hj).1) hsnd.1
                            (fun q0 hqb => (hsnd.2.2.1 q0 hqb).2.2)
                          have hmem_lab : LabRules A.toRuleSet
                              (Rule.mk (Term.mkApps (Term.sym (LabSym.defn f hf (i' + 1))) (pats0.map (labelTerm 0)))
                                (labelTerm i' rl.rhs)) :=
                            LabRules.rule f hf pats0 rl.rhs i' (by rw [<- hlhs0]; exact hrl) hpat0
                          have hpat_lab : forall p, Membership.mem (pats0.map (labelTerm 0)) p -> IsPattern p := by
                            intro p hp
                            match List.mem_map.mp hp with
                            | Exists.intro q0 (And.intro hq0 heq) =>
                              rw [<- heq]; exact (hpat0 q0 hq0).map_labelTerm 0
                          have hvar_lab : forall j (hj : j < (pats0.map (labelTerm 0)).length) (v : Var (LabSig sig)),
                              (pats0.map (labelTerm 0))[j]'hj = .var v ->
                              ss[j]'(Nat.lt_of_lt_of_le hj (by rw [List.length_map]; exact hle_ss)) = g_sub v := by
                            intro j hj v heq_j
                            have hj0 : j < pats0.length := by rw [List.length_map] at hj; exact hj
                            rw [List.getElem_map] at heq_j
                            have hpj_var : pats0[j]'hj0 = .var v := by
                              cases hpj : pats0[j]'hj0 with
                              | var w =>
                                rw [hpj] at heq_j; dsimp only [labelTerm] at heq_j
                                have hwv : (w : Var sig) = (v : Var sig) :=
                                  @Term.var.inj (LabSig sig) w v heq_j
                                exact congrArg (@Term.var sig) hwv
                              | sym c =>
                                rw [hpj] at heq_j
                                cases hc : sig.isCtor c with
                                | true => rw [labelTerm_sym_ctor 0 hc] at heq_j; cases heq_j
                                | false => rw [labelTerm_sym_defn 0 hc] at heq_j; cases heq_j
                              | app _ _ => rw [hpj] at heq_j; cases heq_j
                            exact (ruleEnvSubst_pat_eq hnd_pats hle_ss hj0 hpj_var).symm
                          have hnonvar_sub : forall j (hj : j < pats0.length),
                              Not (Exists fun v => pats0[j]'hj = .var v) ->
                              (labelTerm 0 (pats0[j]'hj)).subst g_sub =
                                labelTerm 0 ((pats0[j]'hj).subst g0) := by
                            intro j hj hnv
                            rw [labelTerm_subst 0 g0]
                            refine Term.subst_congr (fun v hv => ?_)
                            have hv_bs : Membership.mem (bs.map Prod.fst) v :=
                              hsnd.2.2.2.2 j hj hnv v (by rw [vars_labelTerm] at hv; exact hv)
                            have hsub_s := hsnd.2.1 v hv_bs
                            have hnot_pat : findVarPatIdx pats0 0 v = none := by
                              cases hp : findVarPatIdx pats0 0 v with
                              | none => rfl
                              | some idx =>
                                have hsp := findVarPatIdx_some pats0 0 v idx hp
                                rw [Nat.sub_zero] at hsp
                                exact False.elim (hsub_s.2 (Exists.intro idx (Exists.intro hsp.2.1 hsp.2.2)))
                            have hnot_fv : findVarIdx freshVs 0 v = none := by
                              cases hf0 : findVarIdx freshVs 0 v with
                              | none => rfl
                              | some idx =>
                                have hsi := (findVarIdx_spec freshVs 0 v).1 idx hf0
                                rw [Nat.sub_zero] at hsi
                                have hvc : (Term.sym f : Term sig).vars = [] := rfl
                                have hm_lhs : Membership.mem rl.lhs.vars v := by
                                  rw [hlhs0, Term.vars_mkApps, hvc, List.nil_append]; exact hsub_s.1
                                exact False.elim (freshVars_not_mem_lhs (by
                                  rw [<- hsi.2.2]; exact List.getElem_mem hsi.2.1) hm_lhs)
                            dsimp only [g_sub, ruleEnvSubst]
                            rw [hnot_pat, hnot_fv, (memBool_eq_true_iff v (bs.map Prod.fst)).mpr hv_bs]; rfl
                          have hnonvar_lab : forall j (hj : j < (pats0.map (labelTerm 0)).length),
                              Not (Exists fun v => (pats0.map (labelTerm 0))[j]'hj = .var v) ->
                              IsData (((pats0.map (labelTerm 0))[j]'hj).subst g_sub) := by
                            intro j hj hnv
                            have hj0 : j < pats0.length := by rw [List.length_map] at hj; exact hj
                            have hnv0 : Not (Exists fun v => pats0[j]'hj0 = .var v) := fun hex => by
                              match hex with
                              | Exists.intro v e => apply hnv; exact Exists.intro v (by rw [List.getElem_map, e]; rfl)
                            rw [List.getElem_map, hnonvar_sub j hj0 hnv0]
                            have hpj_pat := hpat0 (pats0[j]'hj0) (List.getElem_mem hj0)
                            cases hpj_pat.inv with
                            | inl hv => exact False.elim (hnv0 hv)
                            | inr hex_c =>
                              match hex_c with
                              | Exists.intro _ (Exists.intro _ (Exists.intro iota
                                  (And.intro _ (And.intro _ (And.intro hty_p _))))) =>
                                have hjA : j < (As.take pats0.length).length := by
                                  rw [List.length_take_of_le hle]; exact hj0
                                exact (hsnd.2.2.2.1 j hj0 hjA iota hnv0 hty_p).2.2.map_labelTerm 0
                          have hargs_lab : forall j (hj : j < (pats0.map (labelTerm 0)).length),
                              Not (Exists fun v => (pats0.map (labelTerm 0))[j]'hj = .var v) ->
                              SemiOutermost (LabRules A.toRuleSet)
                                (ss[j]'(Nat.lt_of_lt_of_le hj (by rw [List.length_map]; exact hle_ss)))
                                (((pats0.map (labelTerm 0))[j]'hj).subst g_sub) := by
                            intro j hj hnv
                            have hj0 : j < pats0.length := by rw [List.length_map] at hj; exact hj
                            have hnv0 : Not (Exists fun v => pats0[j]'hj0 = .var v) := fun hex => by
                              match hex with
                              | Exists.intro v e => apply hnv; exact Exists.intro v (by rw [List.getElem_map, e]; rfl)
                            rw [List.getElem_map, hnonvar_sub j hj0 hnv0]
                            have hj_ar : j < (sig.symType f).argTypes.length := by
                              rw [<- hlen_As]; exact Nat.lt_of_lt_of_le hj0 hle
                            have hj_ss : j < ss.length := by rw [hlen_ss]; exact hj_ar
                            have hpj_pat := hpat0 (pats0[j]'hj0) (List.getElem_mem hj0)
                            cases hpj_pat.inv with
                            | inl hv => exact False.elim (hnv0 hv)
                            | inr hex_c =>
                              match hex_c with
                              | Exists.intro _ (Exists.intro _ (Exists.intro iota
                                  (And.intro _ (And.intro _ (And.intro hty_p _))))) =>
                                have hty_ar : (sig.symType f).argTypes[j]'hj_ar = .base iota := by
                                  have h1 := HasType.unique (hargTys j hj0) hty_p
                                  have h2 : (sig.symType f).argTypes[j]'hj_ar =
                                      argTys[j]'(by rw [hlen_aT]; exact hj0) := by
                                    simp only [harg_eq]; rw [List.getElem_append_left (by rw [hlen_aT]; exact hj0)]
                                  exact h2.trans h1
                                have hjA : j < (As.take pats0.length).length := by
                                  rw [List.length_take_of_le hle]; exact hj0
                                have hsem_j := hsnd.2.2.2.1 j hj0 hjA iota hnv0 hty_p
                                have hmem_buck : Membership.mem (baseBucket B iota) ((pats0[j]'hj0).subst g0) :=
                                  mem_baseBucket_iff.mpr (And.intro hsem_j.2.1 (HasType.subst (fun w => by
                                    cases hw : memBool w (bs.map Prod.fst) with
                                    | false =>
                                      have hnw : Not (Membership.mem (bs.map Prod.fst) w) := fun h => by
                                        have ht := (memBool_eq_true_iff w (bs.map Prod.fst)).mpr h
                                        rw [hw] at ht; cases ht
                                      dsimp only [g0]; rw [substOfPairs_not_mem hnw]; exact rfl
                                    | true =>
                                      match List.mem_map.mp ((memBool_eq_true_iff w (bs.map Prod.fst)).mp hw) with
                                      | Exists.intro q0 (And.intro hqb hq1) =>
                                        have hq1_e : q0.1 = w := hq1
                                        have hgw : g0 w = q0.2 := substOfPairs_mem hsnd.1 (by
                                          cases q0; dsimp at hq1_e; rw [<- hq1_e]; exact hqb)
                                        have hqt := (hsnd.2.2.1 q0 hqb).2.2
                                        rw [hgw, <- hq1_e]; exact hqt) hty_p))
                                have hhapp_j := hss j hj_ar
                                rw [hty_ar] at hhapp_j
                                have ih_ssj := (ih (ss[j]'hj_ss) (hsub_ss j hj_ss)).2 (.base iota) (ss[j]'hj_ss)
                                  (As[j]'(by rw [hlen_As]; exact hj_ar)) [] [] iota ((pats0[j]'hj0).subst g0)
                                  rfl rfl hhapp_j rfl (fun k hk => False.elim (Nat.not_lt_zero k hk)) rfl hmem_buck
                                refine ih_ssj.mp ?_
                                have htak : (As.take pats0.length)[j]'hjA = As[j]'(by rw [hlen_As]; exact hj_ar) :=
                                  List.getElem_take
                                rw [<- htak]; exact hsem_j.1
                          let q_cont := Term.mkApps ((labelTerm i' rl.rhs).subst g_sub)
                            (ss.drop (pats0.map (labelTerm 0)).length)
                          have hred_cont : RedSub (LabRules A.toRuleSet) q_cont q :=
                            ruleEnvSubst_pre_red hf hq (by rw [List.length_map]; exact hle_ss)
                              hvar_lab hargs_lab hmem_lab hg_ty
                          have hdrop_eq := ruleEnvSubst_drop_eq hlhs0 rfl hlen_ss
                            (bs := bs) (useBs := true) rfl
                          have hq_cont_eq : q_cont = (labelTerm i' (rhsBody.subst g0)).subst g_sub := by
                            dsimp only [q_cont, rhsBody]
                            rw [Term.subst_mkApps, labelTerm_mkApps, Term.subst_mkApps]
                            have hleft : (labelTerm i' (rl.rhs.subst g0)).subst g_sub =
                                (labelTerm i' rl.rhs).subst g_sub := by
                              rw [labelTerm_subst i' g0, Term.subst_comp]
                              refine Term.subst_congr (fun v _ => ?_)
                              cases hm : memBool v (bs.map Prod.fst) with
                              | false =>
                                have hnot : Not (Membership.mem (bs.map Prod.fst) v) := fun h => by
                                  have ht := (memBool_eq_true_iff v (bs.map Prod.fst)).mpr h
                                  rw [hm] at ht; cases ht
                                dsimp only [g0]; rw [substOfPairs_not_mem hnot]; rfl
                              | true =>
                                match List.mem_map.mp ((memBool_eq_true_iff v (bs.map Prod.fst)).mp hm) with
                                | Exists.intro q0 (And.intro hqb hq1) =>
                                  have hq1_e : q0.1 = v := hq1
                                  have hgw : g0 v = q0.2 :=
                                    substOfPairs_mem hsnd.1 (by cases q0; dsimp at hq1_e; rw [<- hq1_e]; exact hqb)
                                  have hqd := (hsnd.2.2.1 q0 hqb).2.1
                                  rw [<- hgw] at hqd
                                  have hvars_nil : (labelTerm i' (g0 v)).vars = [] := by
                                    rw [vars_labelTerm]; exact hqd.2
                                  have hsub_s := hsnd.2.1 v ((memBool_eq_true_iff v (bs.map Prod.fst)).mp hm)
                                  have hnot_pat : findVarPatIdx pats0 0 v = none := by
                                    cases hp0 : findVarPatIdx pats0 0 v with
                                    | none => rfl
                                    | some idx =>
                                      have hsp := findVarPatIdx_some pats0 0 v idx hp0
                                      rw [Nat.sub_zero] at hsp
                                      exact False.elim (hsub_s.2 (Exists.intro idx (Exists.intro hsp.2.1 hsp.2.2)))
                                  have hnot_fv : findVarIdx freshVs 0 v = none := by
                                    cases hf0 : findVarIdx freshVs 0 v with
                                    | none => rfl
                                    | some idx =>
                                      have hsi := (findVarIdx_spec freshVs 0 v).1 idx hf0
                                      rw [Nat.sub_zero] at hsi
                                      have hvc : (Term.sym f : Term sig).vars = [] := rfl
                                      have hm_lhs : Membership.mem rl.lhs.vars v := by
                                        rw [hlhs0, Term.vars_mkApps, hvc, List.nil_append]; exact hsub_s.1
                                      exact False.elim (freshVars_not_mem_lhs (by
                                        rw [<- hsi.2.2]; exact List.getElem_mem hsi.2.1) hm_lhs)
                                  rw [Term.subst_of_ground hvars_nil g_sub, labelTerm_pattern_indep i' 0 hqd.1]
                                  dsimp only [g_sub, ruleEnvSubst]; rw [hnot_pat, hnot_fv, hm]; rfl
                            have hright := rhsBody_right_label (freshVs := freshVs) hlhs0 hsnd.2.1
                              (fun _ hv => freshVars_not_mem_lhs hv) i'
                            rw [hleft, hright, List.map_map, hdrop_eq]; rfl
                          have happ_cont := rhsBody_approx hR hB hrl hlhs0 hpat0 hnd_pats hlen_ss hlen_As hss
                            hle hbs hg_ty
                            (fun j hj v hpj => ruleEnvSubst_pat_eq hnd_pats hle_ss hj hpj)
                            (fun idx hi => ruleEnvSubst_fresh_eq hlhs0 rfl hlen_ss hi)
                            i'
                          change Approx A B syms (.base (sig.symType f).targetSort)
                              ((labelTerm i' (rhsBody.subst g0)).subst g_sub)
                              (nfVal B (confLim A B syms i') (mkEta pats0 freshVs As) (rhsBody.subst g0))
                            at happ_cont
                          rw [<- hq_cont_eq] at happ_cont
                          have ih_cont := (ih q_cont hred_cont).2 (.base (sig.symType f).targetSort) q_cont
                            (nfVal B (confLim A B syms i') (mkEta pats0 freshVs As) (rhsBody.subst g0))
                            [] [] (sig.symType f).targetSort t rfl rfl happ_cont rfl
                            (fun k hk => False.elim (Nat.not_lt_zero k hk)) rfl ht_buck
                          have hso_cont := ih_cont.mp hsem_rhs
                          rw [hq]
                          exact SemiOutermost.rule hmem_lab hpat_lab (by rw [List.length_map]; exact hle_ss)
                            g_sub hg_ty hvar_lab hnonvar_lab hargs_lab hso_cont
                . cases hmatch
              . cases hmatch
      . -- (A) if case
        intro hso
        cases hso with
        | refl hd =>
          rw [hq] at hd
          match hd.1.inv with
          | Or.inl (Exists.intro _ e) =>
            exact False.elim (mkApps_var_sym_absurd (a1 := []) e.symm)
          | Or.inr (Exists.intro c (Exists.intro _ (Exists.intro _
              (And.intro hm (And.intro hc _))))) =>
            have hcc := (Term.mkApps_sym_inj hm).1
            rw [<- hcc] at hc; cases hc
        | @rule f_lab pats_lab rhs_lab sArgs_lab _ hmem_lab hpat_lab hlen_lab g hg_ty hvar_lab hnonvar_lab
            hargs_lab hcont =>
          have hs_eq : Term.mkApps (.sym f_lab) sArgs_lab =
              Term.mkApps (Term.sym (LabSym.defn f hf i)) ss := hq
          have hinj := Term.mkApps_sym_inj hs_eq
          have hf_eq := hinj.1
          have hsArgs_eq := hinj.2
          cases labRules_mkApps_inv hmem_lab with
          | inl hdec =>
            match hdec with
            | Exists.intro f0 (Exists.intro hf0 (Exists.intro i'
                (And.intro heq_f (And.intro hpats_nil hrhs_eq)))) =>
              have hf_inj := LabSym.defn.inj (heq_f.symm.trans hf_eq)
              have hi_eq : i = i' + 1 := hf_inj.2.symm
              have heqf : f0 = f := hf_inj.1
              have hsym_eq : LabSym.defn f0 hf0 i' = LabSym.defn f hf i' := labSym_defn_congr heqf rfl
              subst hi_eq; subst hpats_nil; subst hrhs_eq
              have hcont' : SemiOutermost (LabRules A.toRuleSet)
                  (Term.mkApps (Term.sym (LabSym.defn f hf i')) ss) (labelTerm 0 t) := by
                have hq_d : Term.mkApps ((Term.sym (LabSym.defn f0 hf0 i')).subst g)
                    (sArgs_lab.drop ([] : List (Term (LabSig sig))).length) =
                    Term.mkApps (Term.sym (LabSym.defn f hf i')) ss := by
                  simp only [Term.subst, hsym_eq, List.length_nil, List.drop_zero, hsArgs_eq]
                rw [hq_d] at hcont; exact hcont
              have hstep : Step (LabRules A.toRuleSet) (Term.mkApps (.sym f_lab) sArgs_lab)
                  (Term.mkApps (Term.sym (LabSym.defn f hf i')) ss) := by
                rw [hq]
                exact Step.mkApps_left (Step.rule (LabRules.dec f hf i') (fun v => .var v) (fun _ => rfl)) ss
              have ih_dec := (ih _ (Or.inl (RedPlus.single hstep))).1 i' f hf ss As t
                hlen_ss hlen_As rfl hss ht_buck
              exact confLim_mono A B syms (Nat.le_succ i') (ih_dec.mpr hcont')
          | inr hrl_ex =>
            match hrl_ex with
            | Exists.intro f0 (Exists.intro hf0 (Exists.intro pats0 (Exists.intro rhs0 (Exists.intro i'
                (And.intro hrl_mem (And.intro hpat0 (And.intro heq_f (And.intro hpats_eq hrhs_eq)))))))) =>
            have hf_inj := LabSym.defn.inj (heq_f.symm.trans hf_eq)
            have hi_eq : i = i' + 1 := hf_inj.2.symm
            have heqf : f0 = f := hf_inj.1
            clear heq_f hf0
            subst f0; subst hi_eq; subst hpats_eq; subst hrhs_eq
            have hrl : Membership.mem A.rules (Rule.mk (Term.mkApps (.sym f) pats0) rhs0) := hrl_mem
            let rl := Rule.mk (Term.mkApps (.sym f) pats0) rhs0
            have hrl_cf := hR rl hrl
            have hval := hrl_cf.1
            have hll := hrl_cf.2.2.1
            have hnd_pats : NoDup (pats0.map Term.vars).flatten := by
              have hv := hll; unfold Rule.IsLeftLinear at hv
              have hvc : (Term.sym f : Term sig).vars = [] := rfl
              rw [Term.vars_mkApps, hvc, List.nil_append] at hv; exact hv
            have hle_ss : pats0.length <= ss.length := by
              rw [List.length_map, hsArgs_eq] at hlen_lab; exact hlen_lab
            have hle_As : pats0.length <= As.length := by rw [hlen_As, <- hlen_ss]; exact hle_ss
            let g_unlab : Subst sig := fun v => unlabelTerm (g v)
            match hval.1 with
            | Exists.intro ty0 (And.intro hlhs_ty _) =>
              match HasType.mkApps_iff.mp hlhs_ty with
              | Exists.intro argTys (Exists.intro hlen_aT (And.intro hfsym hargTys)) =>
                have hf_eq_ty : sig.symType f = argTys.foldr SType.arr ty0 := Option.some.inj hfsym
                have harg_eq : (sig.symType f).argTypes = argTys ++ ty0.argTypes := by
                  rw [hf_eq_ty, SType.argTypes_foldr_arr]
                have hnv_match : forall j (hj : j < pats0.length),
                    Not (Exists fun v => pats0[j]'hj = .var v) ->
                    Exists fun iota : sig.SortId =>
                      HasType (pats0[j]'hj) (.base iota) /\
                      semMem B iota ((As.take pats0.length)[j]'(by rw [List.length_take_of_le hle_As]; exact hj))
                        ((pats0[j]'hj).subst g_unlab) /\
                      (forall v, Membership.mem (pats0[j]'hj).vars v -> IsData (g v)) /\
                      (labelTerm 0 (pats0[j]'hj)).subst g = labelTerm 0 ((pats0[j]'hj).subst g_unlab) := by
                  intro j hj hnv0
                  have hj_lab : j < (pats0.map (labelTerm 0)).length := by rw [List.length_map]; exact hj
                  have hnv_lab : Not (Exists fun v => (pats0.map (labelTerm 0))[j]'hj_lab = .var v) := fun hex => by
                    match hex with
                    | Exists.intro v e =>
                      rw [List.getElem_map] at e
                      cases hpj : pats0[j]'hj with
                      | var w => exact hnv0 (Exists.intro w hpj)
                      | sym c =>
                        rw [hpj] at e
                        cases hc : sig.isCtor c with
                        | true => rw [labelTerm_sym_ctor 0 hc] at e; cases e
                        | false => rw [labelTerm_sym_defn 0 hc] at e; cases e
                      | app _ _ => rw [hpj] at e; cases e
                  have hd_g : IsData ((labelTerm 0 (pats0[j]'hj)).subst g) := by
                    have h0 := hnonvar_lab j hj_lab hnv_lab; rw [List.getElem_map] at h0; exact h0
                  have hsub_0 := subst_labelTerm_zero_of_isData (hpat0 (pats0[j]'hj) (List.getElem_mem hj)) hd_g
                  have hj_ar : j < (sig.symType f).argTypes.length := by
                    rw [<- hlen_As]; exact Nat.lt_of_lt_of_le hj hle_As
                  have hj_ss : j < ss.length := by rw [hlen_ss]; exact hj_ar
                  have hso_j : SemiOutermost (LabRules A.toRuleSet) (ss[j]'hj_ss)
                      (labelTerm 0 ((pats0[j]'hj).subst g_unlab)) := by
                    have h0 := hargs_lab j hj_lab hnv_lab
                    simp only [hsArgs_eq, List.getElem_map] at h0
                    rw [hsub_0.2] at h0; exact h0
                  have hwt_j : WellTyped (ss[j]'hj_ss) := Exists.intro _ (hss_facts j hj_ar).1
                  have hsafe_end := bSafe_preserved_redStar (labRules_validConsFree hR) (validBSet_lab_of_unlab hB)
                    hwt_j (hss_facts j hj_ar).2.2 hso_j.toRedStar
                  have hd_end : IsData (labelTerm 0 ((pats0[j]'hj).subst g_unlab)) := by
                    rw [<- hsub_0.2]; exact hd_g
                  have hm_B_end : Membership.mem B ((pats0[j]'hj).subst g_unlab) := by
                    match hd_end.1.inv with
                    | Or.inl (Exists.intro _ e) => rw [e] at hd_end; cases hd_end.2
                    | Or.inr (Exists.intro c (Exists.intro cargs (Exists.intro _
                        (And.intro hmk (And.intro hc _))))) =>
                      have hb := hsafe_end.2 _ (Or.inl rfl) (Exists.intro c (Exists.intro cargs (And.intro hc hmk)))
                      dsimp only at hb; rw [unlabel_labelTerm] at hb; exact hb.2
                  have hpj_pat := hpat0 (pats0[j]'hj) (List.getElem_mem hj)
                  cases hpj_pat.inv with
                  | inl hv => exact False.elim (hnv0 hv)
                  | inr hex_c =>
                    match hex_c with
                    | Exists.intro _ (Exists.intro _ (Exists.intro iota
                        (And.intro _ (And.intro _ (And.intro hty_p _))))) =>
                      have hty_ar : (sig.symType f).argTypes[j]'hj_ar = .base iota := by
                        have h1 := HasType.unique (hargTys j hj) hty_p
                        have h2 : (sig.symType f).argTypes[j]'hj_ar = argTys[j]'(by rw [hlen_aT]; exact hj) := by
                          simp only [harg_eq]; rw [List.getElem_append_left (by rw [hlen_aT]; exact hj)]
                        exact h2.trans h1
                      have hm_buck : Membership.mem (baseBucket B iota) ((pats0[j]'hj).subst g_unlab) :=
                        mem_baseBucket_iff.mpr (And.intro hm_B_end (HasType.subst (fun w => by
                          unfold g_unlab HasType; rw [typeOf?_unlabelTerm]; exact hg_ty w) hty_p))
                      have hhapp_j := hss j hj_ar
                      rw [hty_ar] at hhapp_j
                      have ih_j := (ih (ss[j]'hj_ss) (hsub_ss j hj_ss)).2 (.base iota) (ss[j]'hj_ss)
                        (As[j]'(by rw [hlen_As]; exact hj_ar)) [] [] iota ((pats0[j]'hj).subst g_unlab)
                        rfl rfl hhapp_j rfl (fun k hk => False.elim (Nat.not_lt_zero k hk)) rfl hm_buck
                      have hsem_j := ih_j.mpr hso_j
                      have htak : (As.take pats0.length)[j]'(by rw [List.length_take_of_le hle_As]; exact hj) =
                          As[j]'(by rw [hlen_As]; exact hj_ar) := List.getElem_take
                      refine Exists.intro iota (And.intro hty_p (And.intro ?_ (And.intro hsub_0.1 hsub_0.2)))
                      rw [htak]; exact hsem_j
                have hcomp := enumMatchBindings_complete pats0 (As.take pats0.length) g_unlab
                  (by rw [List.length_take_of_le hle_As]; exact Nat.le_refl _) hpat0 hnd_pats
                  (fun j hj hnv => match hnv_match j hj hnv with
                    | Exists.intro iota (And.intro h1 (And.intro h2 _)) => Exists.intro iota (And.intro h1 h2))
                match hcomp with
                | Exists.intro bs (And.intro hbs (And.intro hbs_g hbs_nv)) =>
                  let g0 : Subst sig := substOfPairs bs
                  let freshVs := freshVars rl ((sig.symType f).argTypes.drop pats0.length)
                  let rhsBody := Term.mkApps rl.rhs (freshVs.map Term.var)
                  have hsnd := enumMatchBindings_sound hB.is_data hB.subterm_closed pats0
                    (As.take pats0.length) hpat0 hnd_pats bs hbs
                  have hle_ar : pats0.length <= (sig.symType f).argTypes.length := by
                    rw [<- hlen_As]; exact hle_As
                  let delta2 : Subst (LabSig sig) := ruleEnvSubst pats0 freshVs ss bs false
                  have hdelta2_ty : TypedSubst delta2 := ruleEnvSubst_typed hlen_aT hf_eq_ty hargTys rfl
                    hlen_ss hle_ar (fun j hj => (hss_facts j hj).1) hsnd.1
                    (fun q0 hqb => (hsnd.2.2.1 q0 hqb).2.2)
                  let q_cont := Term.mkApps ((labelTerm i' rhs0).subst g)
                    (sArgs_lab.drop (pats0.map (labelTerm 0)).length)
                  have hred_cont : RedSub (LabRules A.toRuleSet) q_cont
                      (Term.mkApps (.sym f_lab) sArgs_lab) :=
                    ruleEnvSubst_pre_red hf (by rw [hq, hsArgs_eq])
                      (by rw [List.length_map, hsArgs_eq]; exact hle_ss)
                      hvar_lab hargs_lab (LabRules.rule f hf pats0 rhs0 i' hrl_mem hpat0) hg_ty
                  have hdrop_eq := ruleEnvSubst_drop_eq (rl := rl) (f := f) (pats0 := pats0)
                    rfl rfl hlen_ss (bs := bs) (useBs := false) hsArgs_eq
                  have hq_cont_eq : q_cont = (labelTerm i' (rhsBody.subst g0)).subst delta2 := by
                    dsimp only [q_cont, rhsBody]
                    rw [Term.subst_mkApps, labelTerm_mkApps, Term.subst_mkApps]
                    have hleft : (labelTerm i' rhs0).subst g = (labelTerm i' (rhs0.subst g0)).subst delta2 := by
                      rw [labelTerm_subst i' g0, Term.subst_comp]
                      refine Term.subst_congr (fun v hv => ?_)
                      have hv_lhs : Membership.mem rl.lhs.vars v :=
                        hval.2 v (by rw [vars_labelTerm] at hv; exact hv)
                      have hvc : (Term.sym f : Term sig).vars = [] := rfl
                      rw [Term.vars_mkApps, hvc, List.nil_append] at hv_lhs
                      cases hm_bs : memBool v (bs.map Prod.fst) with
                      | true =>
                        have hv_bs := (memBool_eq_true_iff v (bs.map Prod.fst)).mp hm_bs
                        have hg0_eq : g0 v = g_unlab v := hbs_g v hv_bs
                        have hsub_s := hsnd.2.1 v hv_bs
                        match List.mem_flatten.mp hsub_s.1 with
                        | Exists.intro vs (And.intro hvs hvv) =>
                          match List.mem_map.mp hvs with
                          | Exists.intro p (And.intro hp hpeq) =>
                            rw [<- hpeq] at hvv
                            match List.getElem_of_mem hp with
                            | Exists.intro j (Exists.intro hj hj_eq) =>
                              have hnv0 : Not (Exists fun x => pats0[j]'hj = .var x) := fun hex => by
                                match hex with
                                | Exists.intro x ex =>
                                  have hvv2 := hvv; rw [<- hj_eq, ex] at hvv2
                                  cases List.mem_cons.mp hvv2 with
                                  | inl e => subst e; exact hsub_s.2 (Exists.intro j (Exists.intro hj ex))
                                  | inr hn => exact List.not_mem_nil hn
                              match hnv_match j hj hnv0 with
                              | Exists.intro _ (And.intro _ (And.intro _ (And.intro hgv_d _))) =>
                                have hd_gv : IsData (g v) := hgv_d v (by rw [hj_eq]; exact hvv)
                                have hvars_nil : (labelTerm i' (g0 v)).vars = [] := by
                                  rw [vars_labelTerm, hg0_eq]; exact hd_gv.map_unlabelTerm.2
                                rw [Term.subst_of_ground hvars_nil delta2, hg0_eq]
                                rw [labelTerm_pattern_indep i' 0 hd_gv.map_unlabelTerm.1]
                                exact (labelTerm_unlabelTerm_of_isPattern hd_gv.1).symm
                      | false =>
                        have hnw : Not (Membership.mem (bs.map Prod.fst) v) := fun h => by
                          have ht := (memBool_eq_true_iff v (bs.map Prod.fst)).mpr h; rw [hm_bs] at ht; cases ht
                        dsimp only [g0]; rw [substOfPairs_not_mem hnw]
                        match List.mem_flatten.mp hv_lhs with
                        | Exists.intro vs (And.intro hvs hvv) =>
                          match List.mem_map.mp hvs with
                          | Exists.intro p (And.intro hp hpeq) =>
                            rw [<- hpeq] at hvv
                            match List.getElem_of_mem hp with
                            | Exists.intro j (Exists.intro hj hj_eq) =>
                              cases hpj : pats0[j]'hj with
                              | sym _ =>
                                have hnv0 : Not (Exists fun x => pats0[j]'hj = .var x) := fun hex => by
                                  match hex with | Exists.intro _ e => rw [hpj] at e; cases e
                                exact False.elim (hnw (hbs_nv j hj hnv0 v (by rw [hj_eq]; exact hvv)))
                              | app _ _ =>
                                have hnv0 : Not (Exists fun x => pats0[j]'hj = .var x) := fun hex => by
                                  match hex with | Exists.intro _ e => rw [hpj] at e; cases e
                                exact False.elim (hnw (hbs_nv j hj hnv0 v (by rw [hj_eq]; exact hvv)))
                              | var w =>
                                rw [<- hj_eq, hpj] at hvv
                                cases List.mem_cons.mp hvv with
                                | inr hn => exact False.elim (List.not_mem_nil hn)
                                | inl e =>
                                  have heu : v = w := e; subst heu
                                  have hfp := findVarPatIdx_eq_of_getElem pats0 0 v j hj hnd_pats hpj
                                  rw [Nat.zero_add] at hfp
                                  have hj_lab : j < (pats0.map (labelTerm 0)).length := by
                                    rw [List.length_map]; exact hj
                                  have hgv_ss := hvar_lab j hj_lab v (by rw [List.getElem_map, hpj]; rfl)
                                  have hi_ss : j < ss.length := Nat.lt_of_lt_of_le hj hle_ss
                                  have hss_eq : sArgs_lab[j]'(Nat.lt_of_lt_of_le hj_lab hlen_lab) = ss[j]'hi_ss := by
                                    simp only [hsArgs_eq]
                                  rw [hss_eq] at hgv_ss
                                  change g v = delta2 v
                                  rw [<- hgv_ss]
                                  dsimp only [delta2, ruleEnvSubst]; rw [hfp]
                                  exact (list_getD_eq_getElem _ _ hi_ss).symm
                    have hright : ((freshVs.map Term.var).map (Term.subst g0)).map (labelTerm i') =
                        freshVs.map (fun v => labelTerm i' (.var v)) := by
                      simp only [List.map_map]
                      refine List.map_congr_left (fun v hv => ?_)
                      have hnot_bs : Not (Membership.mem (bs.map Prod.fst) v) := fun h => by
                        have hvc : (Term.sym f : Term sig).vars = [] := rfl
                        have hm_lhs : Membership.mem rl.lhs.vars v := by
                          dsimp only [rl]; rw [Term.vars_mkApps, hvc, List.nil_append]; exact (hsnd.2.1 v h).1
                        exact freshVars_not_mem_lhs hv hm_lhs
                      dsimp only [g0, Function.comp_apply, Term.subst]; rw [substOfPairs_not_mem hnot_bs]
                    rw [hleft, hright, List.map_map, hdrop_eq]; rfl
                  have happ_cont := rhsBody_approx hR hB hrl rfl hpat0 hnd_pats hlen_ss hlen_As hss
                    hle_As hbs hdelta2_ty
                    (fun j hj v hpj => by
                      have hfvp := findVarPatIdx_eq_of_getElem pats0 0 v j hj hnd_pats hpj
                      rw [Nat.zero_add] at hfvp
                      dsimp only [delta2, ruleEnvSubst]; rw [hfvp]
                      exact list_getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hj hle_ss))
                    (fun idx hi => ruleEnvSubst_fresh_eq (rl := rl) (f := f) (pats0 := pats0) rfl rfl hlen_ss hi)
                    i'
                  change Approx A B syms (.base (sig.symType f).targetSort)
                      ((labelTerm i' (rhsBody.subst g0)).subst delta2)
                      (nfVal B (confLim A B syms i') (mkEta pats0 freshVs As) (rhsBody.subst g0))
                    at happ_cont
                  rw [<- hq_cont_eq] at happ_cont
                  have ih_cont := (ih q_cont hred_cont).2 (.base (sig.symType f).targetSort) q_cont
                    (nfVal B (confLim A B syms i') (mkEta pats0 freshVs As) (rhsBody.subst g0))
                    [] [] (sig.symType f).targetSort t rfl rfl happ_cont rfl
                    (fun k hk => False.elim (Nat.not_lt_zero k hk)) rfl ht_buck
                  have hsem_cont : semMemBool B (sig.symType f).targetSort
                      (nfVal B (confLim A B syms i') (mkEta pats0 freshVs As) (rhsBody.subst g0)) t = true := by
                    change semMem B (sig.symType f).targetSort
                      (applyList B (.base (sig.symType f).targetSort)
                        (nfVal B (confLim A B syms i') (mkEta pats0 freshVs As) (rhsBody.subst g0)) []) t
                    exact ih_cont.mpr hcont
                  have hmatch_rl : ruleMatches B (confLim A B syms i') f rl As t = true := by
                    unfold ruleMatches
                    have hhd_rl : rl.lhs.head = .sym f := by rw [Term.head_mkApps]; rfl
                    have hpats_rl : rl.lhs.args = pats0 := by
                      dsimp only [rl]; rw [Term.args_mkApps]; exact List.nil_append _
                    rw [ite_of_true hhd_rl, ite_of_true (by rw [hpats_rl]; exact hle_As)]
                    refine List.any_eq_true.mpr (Exists.intro bs (And.intro (by rw [hpats_rl]; exact hbs) ?_))
                    dsimp only [freshVs, rhsBody, g0] at hsem_cont
                    rw [<- hpats_rl] at hsem_cont; exact hsem_cont
                  exact confLim_of_ruleMatches A B syms hsym hf hlen_As
                    (fun j hj => (hss_facts j hj).2.1) ht_buck hrl hmatch_rl
    have hPropB : PropB A B syms q := by
      intro ty u D ss As iota t hlen_ty hlen_As happ
      induction happ generalizing ss As iota q with
      | @mk i v ty0 delta eta hv_ty hv_safe hd_ty hd_safe heta hsub ih_sub =>
        intro htar_eq hss hq ht_buck
        cases hdb : v.isDataBool with
        | true =>
          have hvd := (isDataBool_eq_true_iff v).mp hdb
          have hbase_v : ty0 = .base iota := by
            match hvd.1.inv with
            | Or.inl (Exists.intro _ e) => rw [e] at hvd; cases hvd.2
            | Or.inr (Exists.intro _ (Exists.intro _ (Exists.intro iota0
                (And.intro _ (And.intro _ (And.intro hty0 _)))))) =>
              have hte := HasType.unique hv_ty hty0
              rw [hte] at htar_eq; exact hte.trans (congrArg SType.base htar_eq)
          subst hbase_v
          have hnil_ss : ss = [] := List.eq_nil_of_length_eq_zero hlen_ty
          have hnil_As : As = [] := List.eq_nil_of_length_eq_zero hlen_As
          subst hnil_ss; subst hnil_As
          have hv_lab_nil : (labelTerm i v).vars = [] := by rw [vars_labelTerm]; exact hvd.2
          have hu_eq : (labelTerm i v).subst delta = labelTerm 0 v := by
            rw [Term.subst_of_ground hv_lab_nil delta, labelTerm_pattern_indep i 0 hvd.1]
          rw [hu_eq, Term.mkApps] at hq
          rw [nfVal_of_data B (confLim A B syms i) eta hvd hv_ty]
          simp only [applyList]
          have hv_buck : Membership.mem (baseBucket B iota) v :=
            mem_baseBucket_iff.mpr (And.intro (hv_safe v (Or.inl rfl) (by
              match hvd.1.inv with
              | Or.inl (Exists.intro _ e) => rw [e] at hvd; cases hvd.2
              | Or.inr (Exists.intro c (Exists.intro cargs (Exists.intro _
                  (And.intro hm (And.intro hc _))))) =>
                exact Exists.intro c (Exists.intro cargs (And.intro hc hm)))) hv_ty)
          rw [semMem_semSingleton_iff hv_buck]
          constructor
          . intro e; subst e; rw [hq]; exact SemiOutermost.refl (hvd.map_labelTerm 0)
          . intro hso
            dsimp only [List.foldl] at hq
            have hu : labelTerm 0 v = labelTerm 0 t :=
              semiOutermost_data_eq (R := A.toRuleSet) (hvd.map_labelTerm 0) (by rw [<- hq]; exact hso)
            have hu' := congrArg unlabelTerm hu
            rw [unlabel_labelTerm, unlabel_labelTerm] at hu'; exact hu'.symm
        | false =>
          have heq_v := Term.mkApps_head_args v
          cases hvh : v.head with
          | app a b => exact False.elim (Term.head_not_app v a b hvh)
          | var x =>
            have hq' : q = Term.mkApps (delta x)
                (v.args.map (fun b => (labelTerm i b).subst delta) ++ ss) := by
              have hl0 : (labelTerm i v).subst delta =
                  Term.mkApps (delta x) (v.args.map (fun b => (labelTerm i b).subst delta)) := by
                conv => lhs; rw [<- heq_v, hvh, labelTerm_mkApps, Term.subst_mkApps]
                dsimp only [labelTerm, Term.subst]; rw [List.map_map]; rfl
              rw [hq, hl0, <- Term.mkApps_append]
            have hty_m : HasType (Term.mkApps (.var x) v.args) ty0 := by rw [<- hvh, heq_v]; exact hv_ty
            match HasType.mkApps_iff.mp hty_m with
            | Exists.intro argTys (Exists.intro hlen_aT (And.intro hx_ty hargTys)) =>
              have hx_eq : x.2 = argTys.foldr SType.arr ty0 := Option.some.inj hx_ty
              have hx_in : Membership.mem v.vars x := by
                rw [<- heq_v, hvh, Term.vars_mkApps]; exact List.mem_append_left _ (List.mem_cons_self ..)
              have harg_eq : x.2.argTypes = argTys ++ ty0.argTypes := by rw [hx_eq, SType.argTypes_foldr_arr]
              have htar_x : x.2.targetSort = iota := by rw [hx_eq, SType.targetSort_foldr_arr]; exact htar_eq
              let vs_lab := v.args.map (fun b => (labelTerm i b).subst delta)
              let Cs := v.args.map (nfVal B (confLim A B syms i) eta)
              have hvs_raw := approx_spine_append (i := i) A B syms heq_v hv_safe hd_ty hd_safe heta hsub
                hlen_aT hargTys hlen_ty hlen_As hss
              have hvs_app : forall j (hj : j < x.2.argTypes.length),
                  Approx A B syms (x.2.argTypes[j]'hj)
                    ((vs_lab ++ ss)[j]'(by
                      rw [List.length_append, List.length_map, <- hlen_aT, hlen_ty,
                        <- List.length_append, <- harg_eq]; exact hj))
                    ((Cs ++ As)[j]'(by
                      rw [List.length_append, List.length_map, <- hlen_aT, hlen_As,
                        <- List.length_append, <- harg_eq]; exact hj)) := by
                intro j hj
                have haux : forall (l : List (SType sig.SortId)) (hl : j < l.length)
                    (hvl : j < (vs_lab ++ ss).length) (hcl : j < (Cs ++ As).length),
                    l = argTys ++ ty0.argTypes ->
                    Approx A B syms (l[j]'hl) ((vs_lab ++ ss)[j]'hvl) ((Cs ++ As)[j]'hcl) :=
                  fun l hl _ _ he => by subst he; exact hvs_raw j hl
                exact haux x.2.argTypes hj _ _ harg_eq
              have ih_x := ih_sub x hx_in q hacc_q ih hPropA
                (vs_lab ++ ss) (Cs ++ As) iota
                (by rw [harg_eq, List.length_append, List.length_map, <- hlen_aT, hlen_ty, List.length_append])
                (by rw [harg_eq, List.length_append, List.length_map, <- hlen_aT, hlen_As, List.length_append])
                htar_x hvs_app hq' ht_buck
              have happ_nf : applyList B ty0 (nfVal B (confLim A B syms i) eta v) As =
                  applyList B x.2 (eta x) (Cs ++ As) := by
                have hv_nf : nfVal B (confLim A B syms i) eta v = applyList B x.2 (eta x) Cs := by
                  rw [<- heq_v, hvh]; exact nfVal_of_var_mkApps B (confLim A B syms i) eta x v.args
                rw [hv_nf]
                have hty0_eq : ty0 = ty0.argTypes.foldr SType.arr (.base iota) := by
                  rw [<- htar_eq, SType.foldr_arr_base]; exact (SType.mkArr_argTypes_targetSort ty0).symm
                have hty_app : x.2 = (argTys ++ ty0.argTypes).foldr SType.arr (.base iota) := by
                  rw [hx_eq, List.foldr_append]; rw [<- hty0_eq]
                have h1 : applyList B ty0 (applyList B x.2 (eta x) Cs) As =
                    applyList B (ty0.argTypes.foldr SType.arr (.base iota))
                      (applyList B (argTys.foldr SType.arr (ty0.argTypes.foldr SType.arr (.base iota)))
                        (eta x) Cs) As := by
                  rw [<- hty0_eq, hx_eq]
                rw [h1, hty_app]
                exact (applyList_append B argTys ty0.argTypes (.base iota) (eta x) Cs As
                  (by simp only [Cs, List.length_map]; exact hlen_aT.symm)).symm
              rw [happ_nf]; exact ih_x
          | sym f =>
            cases hcf : sig.isCtor f with
            | true =>
              have hch : HasCtorHead v := Exists.intro f (Exists.intro v.args (And.intro hcf (by rw [<- hvh, heq_v])))
              have hvB := hv_safe v (Or.inl rfl) hch
              have hdb2 := (isDataBool_eq_true_iff v).mpr (hB.is_data v hvB)
              rw [hdb] at hdb2; cases hdb2
            | false =>
              have hq' : q = Term.mkApps (Term.sym (LabSym.defn f hcf i))
                  (v.args.map (fun b => (labelTerm i b).subst delta) ++ ss) := by
                have hl0 : (labelTerm i v).subst delta =
                    Term.mkApps (Term.sym (LabSym.defn f hcf i))
                      (v.args.map (fun b => (labelTerm i b).subst delta)) := by
                  let args0 := v.args
                  have hv_eq : v = Term.mkApps (.sym f) args0 := by rw [<- hvh, heq_v]
                  rw [hv_eq, labelTerm_mkApps, labelTerm_sym_defn i hcf, Term.subst_mkApps]
                  have hnil : ((Term.sym f : Term sig).args) = [] := rfl
                  dsimp only [Term.subst]; rw [Term.args_mkApps, hnil, List.nil_append, List.map_map]; rfl
                rw [hq, hl0, <- Term.mkApps_append]
              have hty_m : HasType (Term.mkApps (.sym f) v.args) ty0 := by rw [<- hvh, heq_v]; exact hv_ty
              match HasType.mkApps_iff.mp hty_m with
              | Exists.intro argTys (Exists.intro hlen_aT (And.intro hfsym hargTys)) =>
                have hf_eq : sig.symType f = argTys.foldr SType.arr ty0 := Option.some.inj hfsym
                have harg_eq : (sig.symType f).argTypes = argTys ++ ty0.argTypes := by
                  rw [hf_eq, SType.argTypes_foldr_arr]
                have hdrop_ty : (sig.symType f).argTypes.drop v.args.length = ty0.argTypes := by
                  rw [harg_eq, <- hlen_aT, List.drop_left]
                have htar_f : (sig.symType f).targetSort = iota := by
                  rw [hf_eq, SType.targetSort_foldr_arr]; exact htar_eq
                let vs_lab := v.args.map (fun b => (labelTerm i b).subst delta)
                let Cs := v.args.map (nfVal B (confLim A B syms i) eta)
                have hvs_raw := approx_spine_append (i := i) A B syms heq_v hv_safe hd_ty hd_safe heta hsub
                  hlen_aT hargTys hlen_ty hlen_As hss
                have hvs_app : forall j (hj : j < (sig.symType f).argTypes.length),
                    Approx A B syms ((sig.symType f).argTypes[j]'hj)
                      ((vs_lab ++ ss)[j]'(by
                        rw [List.length_append, List.length_map, <- hlen_aT, hlen_ty,
                          <- List.length_append, <- harg_eq]; exact hj))
                      ((Cs ++ As)[j]'(by
                        rw [List.length_append, List.length_map, <- hlen_aT, hlen_As,
                          <- List.length_append, <- harg_eq]; exact hj)) := by
                  intro j hj
                  have haux : forall (l : List (SType sig.SortId)) (hl : j < l.length)
                      (hvl : j < (vs_lab ++ ss).length) (hcl : j < (Cs ++ As).length),
                      l = argTys ++ ty0.argTypes ->
                      Approx A B syms (l[j]'hl) ((vs_lab ++ ss)[j]'hvl) ((Cs ++ As)[j]'hcl) :=
                    fun l hl _ _ he => by subst he; exact hvs_raw j hl
                  exact haux (sig.symType f).argTypes hj _ _ harg_eq
                have happ_nf : applyList B ty0 (nfVal B (confLim A B syms i) eta v) As =
                    semOfPred B iota (fun u => confLim A B syms i f (Cs ++ As) u) := by
                  have hv_nf : nfVal B (confLim A B syms i) eta v =
                      packCurry B ty0.argTypes (.base iota)
                        (fun rest => semOfPred B iota (fun u => confLim A B syms i f (Cs ++ rest) u)) := by
                    rw [<- heq_v, hvh]
                    have h0 := nfVal_of_defn_mkApps B (confLim A B syms i) eta hcf v.args
                    rw [hdrop_ty, htar_f] at h0; exact h0
                  have hty0_eq : ty0 = ty0.argTypes.foldr SType.arr (.base iota) := by
                    rw [<- htar_eq, SType.foldr_arr_base]; exact (SType.mkArr_argTypes_targetSort ty0).symm
                  rw [hv_nf]
                  refine (congrArg (fun t => applyList B t (packCurry B ty0.argTypes (.base iota)
                    (fun rest => semOfPred B iota (fun u => confLim A B syms i f (Cs ++ rest) u))) As)
                    hty0_eq).trans ?_
                  exact applyList_packCurry B ty0.argTypes (.base iota)
                    (fun rest => semOfPred B iota (fun u => confLim A B syms i f (Cs ++ rest) u))
                    As hlen_As (fun j hj => (Approx.facts hB (hss j hj)).2.1)
                    (fun _ _ _ => semOfPred_lt B iota _)
                rw [happ_nf]
                unfold semMem; rw [semMemBool_semOfPred B iota _ ht_buck]
                exact hPropA i f hcf (vs_lab ++ ss) (Cs ++ As) t
                  (by rw [harg_eq, List.length_append, List.length_map, <- hlen_aT, hlen_ty, List.length_append])
                  (by rw [harg_eq, List.length_append, List.length_map, <- hlen_aT, hlen_As, List.length_append])
                  hq' hvs_app (by rw [htar_f]; exact ht_buck)
    exact And.intro hPropA hPropB

/-- **Lemma 5.5 (Algorithm 5.2 Soundness and Completeness, Kop & Simonsen 2017):**
For any left-linear cons-free constructor ATRS with first-order constructors and any basic term
`s = g a_1 ... a_m`, `t in baseBucket B iota /\ confAt A B (algFixpoint A B syms) g {a_j} t = true`
holds if and only if `s ->*_A t`. -/
theorem lem55_alg_sound_complete {sig : Sig} (A : FinATRS sig) (syms : List sig.Sym)
    (hsym : forall f : sig.Sym, Membership.mem syms f)
    (hR : ValidConsFreeATRS A.toRuleSet) (hFO : FirstOrderCtors sig)
    {g : sig.Sym} (hg : sig.isCtor g = false)
    {args : List (Term sig)} (hargs_data : forall a, Membership.mem args a -> IsData a)
    {iota : sig.SortId} (hs_ty : HasType (Term.mkApps (.sym g) args) (.base iota))
    {t : Term sig} (ht_data : IsData t) (ht_ty : HasType t (.base iota)) :
    let s := Term.mkApps (.sym g) args
    let B := bList A s
    let I := algFixpoint A B syms
    let codeArgs := args.attach.map (fun a =>
      match a.1.typeOf? with
      | some (.base iota_a) => semSingleton B iota_a a.1
      | _ => 0)
    (Membership.mem (baseBucket B iota) t /\
      confAt A B I g codeArgs t = true) <->
    RedStar (Step A.toRuleSet) s t := by
  intro s B I codeArgs
  have hB := bList_validBSet A s
  have hb : IsBasic s := Exists.intro g (Exists.intro args (Exists.intro iota
    (And.intro hg (And.intro rfl (And.intro hs_ty hargs_data)))))
  have hs_safe := IsBasic.bSafe_bList A hb
  have hwt_s : WellTyped s := Exists.intro (SType.base iota) hs_ty
  match HasType.mkApps_iff.mp hs_ty with
  | Exists.intro argTys (Exists.intro hlen_aT (And.intro hgsym hargTys)) =>
    have hg_eq : sig.symType g = argTys.foldr SType.arr (.base iota) := Option.some.inj hgsym
    have harg_eq : (sig.symType g).argTypes = argTys := by
      rw [hg_eq, SType.argTypes_foldr_arr]; exact List.append_nil argTys
    have htar_eq : (sig.symType g).targetSort = iota := by rw [hg_eq, SType.targetSort_foldr_arr]; rfl
    have hlen_m : (args.map (labelTerm 0)).length = (sig.symType g).argTypes.length := by
      rw [List.length_map, harg_eq, hlen_aT]
    have hlen_c : codeArgs.length = (sig.symType g).argTypes.length := by
      simp only [codeArgs, List.length_map, List.length_attach, harg_eq, hlen_aT]
    have hargs_lab_app : forall (i j : Nat) (hj : j < (sig.symType g).argTypes.length),
        Approx A B syms ((sig.symType g).argTypes[j]'hj)
          ((args.map (labelTerm 0))[j]'(by rw [hlen_m]; exact hj))
          (codeArgs[j]'(by rw [hlen_c]; exact hj)) := by
      intro _ j hj
      have hj_args : j < args.length := by rw [harg_eq, hlen_aT] at hj; exact hj
      have hj_ty : HasType (args[j]'hj_args) (argTys[j]'(by rw [hlen_aT]; exact hj_args)) := hargTys j hj_args
      have hd_j := hargs_data (args[j]'hj_args) (List.getElem_mem hj_args)
      have hbase_j : Exists fun iota_j => argTys[j]'(by rw [hlen_aT]; exact hj_args) = .base iota_j := by
        match hd_j.1.inv with
        | Or.inl (Exists.intro _ e) => rw [e] at hd_j; cases hd_j.2
        | Or.inr (Exists.intro _ (Exists.intro _ (Exists.intro iota_j
            (And.intro _ (And.intro _ (And.intro hty_j _)))))) =>
          exact Exists.intro iota_j (HasType.unique hj_ty hty_j)
      match hbase_j with
      | Exists.intro iota_j hiota_j =>
        have harg_ty_j : (sig.symType g).argTypes[j]'hj = .base iota_j := by
          simp only [harg_eq]; exact hiota_j
        rw [harg_ty_j]
        have htj : (args[j]'hj_args).typeOf? = some (.base iota_j) := by rw [<- hiota_j]; exact hj_ty
        have hcode_j : codeArgs[j]'(by rw [hlen_c]; exact hj) = semSingleton B iota_j (args[j]'hj_args) := by
          have hcmap : codeArgs = args.map (fun a =>
              match a.typeOf? with
              | some (.base iota_a) => semSingleton B iota_a a
              | _ => 0) := list_attach_map_eq (fun a =>
              match a.typeOf? with | some (.base iota_a) => semSingleton B iota_a a | _ => 0) args
          simp only [hcmap, List.getElem_map, htj]
        rw [List.getElem_map, hcode_j]
        have hm_Bj : Membership.mem B (args[j]'hj_args) := by
          refine List.mem_filter.mpr (And.intro ?_ ((isDataBool_eq_true_iff _).mpr hd_j))
          exact List.mem_append_left _ (mem_subterms_iff.mpr (Or.inr
            (strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro _
              (And.intro (List.getElem_mem hj_args) (Or.inl rfl)))))))
        exact Approx.of_data A B syms hB hd_j (by rw [<- hiota_j]; exact hj_ty) hm_Bj
    constructor
    . intro hleft
      have ht_buck := hleft.1
      have hconf_I := hleft.2
      let q := Term.mkApps (Term.sym (LabSym.defn g hg I)) (args.map (labelTerm 0))
      have hwt_q : WellTyped q := by
        refine Exists.intro (.base iota) (HasType.mkApps_iff.mpr (Exists.intro argTys (Exists.intro
          (by rw [List.length_map]; exact hlen_aT) (And.intro ?_ (fun j hj => by
            rw [List.length_map] at hj; rw [List.getElem_map]
            unfold HasType; rw [typeOf?_labelTerm]; exact hargTys j hj)))))
        exact hgsym
      have hacc_q : Acc (RedSub (LabRules A.toRuleSet)) q :=
        acc_redSub_of_sn (lem59_labeled_sn (fun rl hrl => (hR rl hrl).1) hFO hwt_q.choose_spec)
      have hPA := (lem55_AB_aux A B syms hsym hR hB q hacc_q).1 I g hg (args.map (labelTerm 0)) codeArgs t
        hlen_m hlen_c rfl (hargs_lab_app I) (by rw [htar_eq]; exact ht_buck)
      have hconf_lim : confLim A B syms I g codeArgs t = true := by
        unfold confLim; simp only [I, Nat.min_self]; exact hconf_I
      have hunl := (hPA.mp hconf_lim).unlabel
      rw [unlabelTerm_mkApps, unlabel_labelTerm] at hunl
      have hmap_u : (args.map (labelTerm 0)).map unlabelTerm = args := map_unlabel_label_list args
      change SemiOutermost A.toRuleSet (Term.mkApps (unlabelTerm (Term.sym (LabSym.defn g hg I))) _) _ at hunl
      rw [hmap_u] at hunl
      exact hunl.toRedStar
    . intro hred
      have hred_B := bSafe_preserved_redStar hR hB hwt_s hs_safe hred
      have hm_Bt : Membership.mem B t := hred_B.2 t (Or.inl rfl) (by
        match ht_data.1.inv with
        | Or.inl (Exists.intro _ e) => rw [e] at ht_data; cases ht_data.2
        | Or.inr (Exists.intro c (Exists.intro cargs (Exists.intro _
            (And.intro hm (And.intro hc _))))) =>
          exact Exists.intro c (Exists.intro cargs (And.intro hc hm)))
      have ht_buck : Membership.mem (baseBucket B iota) t := mem_baseBucket_iff.mpr (And.intro hm_Bt ht_ty)
      match (lem58_labeled_equiv (fun r hr => (hR r hr).2.1)).mp hred with
      | Exists.intro i hred_i =>
        have hwt_i : WellTyped (labelTerm i s) := by
          refine Exists.intro (.base iota) ?_
          unfold HasType; rw [typeOf?_labelTerm]; exact hs_ty
        have hsafe_i : IsBSafe (bLabPred B) (labelTerm i s) := by
          intro w hw hch
          have hu := hw.unlabel; rw [unlabel_labelTerm] at hu
          have hchu : HasCtorHead (unlabelTerm w) :=
            match hch with
            | Exists.intro (.defn _ _ _) (Exists.intro _ (And.intro hc _)) => nomatch hc
            | Exists.intro (.ctor c0 hc0) (Exists.intro cargs (And.intro _ heq)) =>
              Exists.intro c0 (Exists.intro (cargs.map unlabelTerm)
                (And.intro hc0 (by rw [heq, unlabelTerm_mkApps]; rfl)))
          have hBt := hs_safe (unlabelTerm w) hu hchu
          exact And.intro (by rw [subterm_labelTerm_eq i hw]; exact (hB.is_data _ hBt).map_labelTerm i) hBt
        have hso_i := lem510_semiOutermost_labeled hR hFO (validBSet_lab_of_unlab hB)
          hwt_i hsafe_i (ht_data.map_labelTerm 0) hred_i
        have hlab_s : labelTerm i s = Term.mkApps (Term.sym (LabSym.defn g hg i)) (args.map (labelTerm 0)) := by
          dsimp only [s]; rw [labelTerm_mkApps, labelTerm_sym_defn i hg]
          congr 1
          exact List.map_congr_left (fun a ha => labelTerm_pattern_indep i 0 (hargs_data a ha).1)
        rw [hlab_s] at hso_i hwt_i
        have hacc_q : Acc (RedSub (LabRules A.toRuleSet))
            (Term.mkApps (Term.sym (LabSym.defn g hg i)) (args.map (labelTerm 0))) :=
          acc_redSub_of_sn (lem59_labeled_sn (fun rl hrl => (hR rl hrl).1) hFO hwt_i.choose_spec)
        have hPA := (lem55_AB_aux A B syms hsym hR hB _ hacc_q).1 i g hg (args.map (labelTerm 0)) codeArgs t
          hlen_m hlen_c rfl (hargs_lab_app i) (by rw [htar_eq]; exact ht_buck)
        have hconf_lim := hPA.mpr hso_i
        have hconf_I : confAt A B I g codeArgs t = true := by
          unfold confLim at hconf_lim
          exact confAt_mono A B (Nat.min_le_right i I) hconf_lim
        exact And.intro ht_buck hconf_I

/-- Algorithm 5.2 decision procedure on binary input `x : List Bool`. -/
def algDecide (D : DeciderATRS) (x : List Bool) : Bool :=
  let s := Term.app (.sym D.dDecide) (D.encodeBits x)
  let B := bList D.atrs s
  let I := algFixpoint D.atrs B D.allSyms
  confAt D.atrs B I D.dDecide [semSingleton B D.sortList (D.encodeBits x)] (.sym D.cTrue)

/-- Exact correctness of `algDecide (foDecider D) x` for any `ValidConsFreeATRS` decider `D`. -/
theorem algDecide_iff_accepts {D : DeciderATRS} {L : List Bool -> Prop}
    (hR : ValidConsFreeATRS D.atrs.toRuleSet) (hacc : D.Accepts L)
    {x : List Bool} (hx : 1 <= x.length) :
    algDecide (foDecider D) x = true <-> L x := by
  let Dfo := foDecider D
  have hR_fo : ValidConsFreeATRS Dfo.atrs.toRuleSet := foATRS_validConsFree hR
  have hFO : FirstOrderCtors Dfo.sig := foDecider_firstOrderCtors D
  have hacc_fo : Dfo.Accepts L := foDecider_accepts hR hacc
  let s : Term Dfo.sig := Term.mkApps (.sym Dfo.dDecide) [Dfo.encodeBits x]
  let B := bList Dfo.atrs s
  let I := algFixpoint Dfo.atrs B Dfo.allSyms
  have hs_ty : HasType s (.base Dfo.sortBool) := by
    refine HasType.app ?_ (Dfo.encodeBits_hasType x)
    unfold HasType Term.typeOf?; exact congrArg some Dfo.dDecide_type
  have hargs_data : forall a, Membership.mem [Dfo.encodeBits x] a -> IsData a := by
    intro a ha
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact Dfo.encodeBits_isData x
    | inr hn => exact False.elim (List.not_mem_nil hn)
  have ht_data : IsData (.sym Dfo.cTrue : Term Dfo.sig) :=
    And.intro (IsPattern.ctor Dfo.cTrue [] Dfo.sortBool Dfo.cTrue_ctor
      (by unfold HasType Term.typeOf?; exact congrArg some Dfo.cTrue_type)
      (fun _ h => False.elim (List.not_mem_nil h))) rfl
  have ht_ty : HasType (.sym Dfo.cTrue : Term Dfo.sig) (.base Dfo.sortBool) := by
    unfold HasType Term.typeOf?; exact congrArg some Dfo.cTrue_type
  have h55 := lem55_alg_sound_complete Dfo.atrs Dfo.allSyms Dfo.allSyms_complete hR_fo hFO
    Dfo.dDecide_defn hargs_data hs_ty ht_data ht_ty
  have h55' : (Membership.mem (baseBucket B Dfo.sortBool) (.sym Dfo.cTrue) /\
      confAt Dfo.atrs B I Dfo.dDecide [semSingleton B Dfo.sortList (Dfo.encodeBits x)] (.sym Dfo.cTrue) = true) <->
      RedStar (Step Dfo.atrs.toRuleSet) s (.sym Dfo.cTrue) := by
    dsimp only at h55
    simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil] at h55
    have hty_e : (Dfo.encodeBits x).typeOf? = some (.base Dfo.sortList) := Dfo.encodeBits_hasType x
    rw [hty_e] at h55
    dsimp only [B, I, s] at h55 |-
    exact h55
  have hmem_iff : (confAt Dfo.atrs B I Dfo.dDecide
        [semSingleton B Dfo.sortList (Dfo.encodeBits x)] (.sym Dfo.cTrue) = true) <->
      (Membership.mem (baseBucket B Dfo.sortBool) (.sym Dfo.cTrue) /\
        confAt Dfo.atrs B I Dfo.dDecide
          [semSingleton B Dfo.sortList (Dfo.encodeBits x)] (.sym Dfo.cTrue) = true) := by
    constructor
    . intro h0
      have hbuck := mem_baseBucket_of_confAt_true Dfo.atrs B I h0
      rw [Dfo.dDecide_type] at hbuck
      exact And.intro hbuck h0
    . intro h; exact h.2
  exact hmem_iff.trans (h55'.trans (hacc_fo x hx))

end PNP.KopS17
