/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15FlattenAndHORSTheorem

/-!
# Alternating Ordered Multi-Pushdown Encoding into AOTPS (`Clemente et al. 2015`, Section 4.1)

Self-contained pure Lean 4 formalization of the generic alternating reachability lifting
(`GenPreStar`) and the alternating ordered multi-pushdown system (`OMPDS`) encoding into
order-`n` linear alternating ordered tree-pushdown systems (`AOTPS`) from:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Section 4.1.

## Contents

1. **Generic Alternating Reachability & Sequence Utilities (`GenPreStar`, `varSeq`):**
   - Reusable `Huet80.RedStar`-anchored alternating backward reachability `GenPreStar`, step
     bisimulation lifting `gen_preStar_sim_iff`, invariant target congruence
     `aotps_preStar_target_congr`, and shared order-indexed variable sequences `varSeq`.
2. **Ordered Multi-Pushdown Systems (`Section 4.1`, `OMPDS`, `ompToAOTPS`):**
   - `n`-tuple pushdown states `Fin n -> List Gamma`, `OMPOp` (`push`/`pop` with prefix-discard
     semantics), `OMPStep`, `OMPPreStar`, `OMPSym` encoding into order-`n` linear AOTPS
     `ompToAOTPS`, exact `PreStar` equivalence (`omp_preStar_iff`), alternating `n`-EXPTIME
     bound (`omp_n_exptime_thm3`), and non-deterministic `2`-EXPTIME bound
     (`omp_nondet_2exptime_thm5`).

See `PNP.ClementePSW15PushdownEncodingsCore` for Section 4.2 (`Ann-HOPDS`), which imports this
module directly.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Generic Alternating Reachability and Shared Sequence Helpers -/

/-- Generic one-step alternating configuration-set relation `A ->_1 B` over `step`. -/
def GenAltStepSet {Cfg : Type} (step : Cfg -> List Cfg -> Prop) : ARS (Cfg -> Prop) :=
  fun A B => forall c : Cfg, A c ->
    B c \/ Exists (fun U : List Cfg => step c U /\ forall u : Cfg, Membership.mem U u -> B u)

/-- Generic backward reachability `Pre*(target)` anchored on `Huet80.RedStar`. -/
def GenPreStar {Cfg : Type} (step : Cfg -> List Cfg -> Prop)
    (target : Cfg -> Prop) (c : Cfg) : Prop :=
  RedStar (GenAltStepSet step) (fun x => x = c) target

/-- Inductive backward reachability closure for a generic alternating step relation. -/
inductive GenIndPreStar {Cfg : Type} (step : Cfg -> List Cfg -> Prop)
    (target : Cfg -> Prop) : Cfg -> Prop where
  -- Target configurations belong to `Pre*` in zero steps.
  | base {c : Cfg} : target c -> GenIndPreStar step target c
  -- Predecessor step: `c -> U` with every `u in U` in `GenIndPreStar`.
  | step {c : Cfg} {U : List Cfg} :
      step c U -> (forall u, Membership.mem U u -> GenIndPreStar step target u) ->
      GenIndPreStar step target c

/-- Pointwise lifting of `GenIndPreStar` along `GenAltStepSet`. -/
private theorem genAltStepSet_preserves_ind {Cfg : Type} {step : Cfg -> List Cfg -> Prop}
    {target A B : Cfg -> Prop}
    (hstep : GenAltStepSet step A B) (hB : forall c, B c -> GenIndPreStar step target c) :
    forall c, A c -> GenIndPreStar step target c := by
  intro c hc; cases hstep c hc with
  | inl hcB => exact hB c hcB
  | inr hUex =>
      match hUex with
      | Exists.intro U (And.intro hU hUB) => exact GenIndPreStar.step hU (fun u hu => hB u (hUB u hu))

/-- Union closure for `RedStar (GenAltStepSet step)` into a common target. -/
private theorem redStar_genAlt_union {Cfg : Type} {step : Cfg -> List Cfg -> Prop}
    {A1 A2 B : Cfg -> Prop}
    (h1 : RedStar (GenAltStepSet step) A1 B)
    (h2 : RedStar (GenAltStepSet step) A2 B) :
    RedStar (GenAltStepSet step) (fun x => A1 x \/ A2 x) B :=
  @RedStar.induction_head (Cfg -> Prop) (GenAltStepSet step)
    (fun X Y => RedStar (GenAltStepSet step) A2 Y -> RedStar (GenAltStepSet step) (fun x => X x \/ A2 x) Y)
    (fun Y h2' =>
      @RedStar.induction_head (Cfg -> Prop) (GenAltStepSet step)
        (fun Z W => RedStar (GenAltStepSet step) (fun x => W x \/ Z x) W)
        (fun _ => RedStar.single (fun _ hx => Or.inl (match hx with | Or.inl h => h | Or.inr h => h)))
        (fun hs2 _ ih2 => RedStar.head (fun x hx => match hx with
          | Or.inl hxb => Or.inl (Or.inl hxb)
          | Or.inr hxa => match hs2 x hxa with
            | Or.inl hy => Or.inl (Or.inr hy)
            | Or.inr (Exists.intro U (And.intro hU hUY)) =>
                Or.inr (Exists.intro U (And.intro hU (fun u hu => Or.inr (hUY u hu))))) ih2)
        A2 Y h2')
    (fun hs1 _ ih1 h2' => RedStar.head (fun x hx => match hx with
      | Or.inl hxa => match hs1 x hxa with
        | Or.inl hy => Or.inl (Or.inl hy)
        | Or.inr (Exists.intro U (And.intro hU hUY)) =>
            Or.inr (Exists.intro U (And.intro hU (fun u hu => Or.inl (hUY u hu))))
      | Or.inr hxa2 => Or.inl (Or.inr hxa2)) (ih1 h2'))
    A1 B h1 h2

/-- Exact equivalence between `GenPreStar` (`RedStar`) and `GenIndPreStar`. -/
theorem genPreStar_iff_ind {Cfg : Type} {step : Cfg -> List Cfg -> Prop}
    {target : Cfg -> Prop} {c : Cfg} :
    GenPreStar step target c <-> GenIndPreStar step target c := by
  constructor
  . intro hpre
    exact @RedStar.induction_head (Cfg -> Prop) (GenAltStepSet step)
      (fun X Y => (forall x, Y x -> GenIndPreStar step target x) ->
        forall x, X x -> GenIndPreStar step target x)
      (fun _ h x hx => h x hx)
      (fun h1 _ ih h x hx => genAltStepSet_preserves_ind h1 (ih h) x hx)
      (fun x => x = c) target hpre (fun _ hx => GenIndPreStar.base hx) c rfl
  . intro hind; induction hind with
    | base ht => exact RedStar.single (fun _ hx => Or.inl (by subst hx; exact ht))
    | @step c0 U hstep _ ih =>
        have hlist : forall V : List Cfg,
            (forall u, Membership.mem V u -> GenPreStar step target u) ->
            RedStar (GenAltStepSet step) (fun x => Membership.mem V x) target := by
          intro V hV; induction V with
          | nil => exact RedStar.single (fun _ hx => False.elim (List.not_mem_nil hx))
          | cons v vs ihv =>
              have hcomb := redStar_genAlt_union (hV v (List.mem_cons_self ..))
                (ihv (fun u hu => hV u (List.mem_cons_of_mem v hu)))
              have heqSet : (fun x => Membership.mem (v :: vs) x) =
                  (fun x => x = v \/ Membership.mem vs x) :=
                funext (fun _ => propext List.mem_cons)
              rw [heqSet]; exact hcomb
        exact RedStar.head
          (fun x hx => Or.inr (Exists.intro U (And.intro (by subst hx; exact hstep) (fun _ hu => hu))))
          (hlist U ih)

/-- Generic forward-and-backward bisimulation lifting from `step1` into an AOTPS `sys`. -/
theorem gen_preStar_sim_iff {Cfg1 Sigma P : Type}
    (step1 : Cfg1 -> List Cfg1 -> Prop) (sys : AOTPS Sigma P)
    (Valid : Cfg1 -> Prop) (enc : Cfg1 -> AOTPSConfig sys.sym P)
    (hvalid : forall c U, Valid c -> step1 c U -> forall u, Membership.mem U u -> Valid u)
    (hinj : forall c1 c2, Valid c1 -> Valid c2 -> enc c1 = enc c2 -> c1 = c2)
    (hfwd : forall c U, Valid c -> step1 c U -> StepCfg sys (enc c) (U.map enc))
    (hbwd : forall c U', Valid c -> StepCfg sys (enc c) U' ->
      Exists (fun U => step1 c U /\ U' = U.map enc))
    (target : Cfg1 -> Prop) (c : Cfg1) (hc : Valid c) :
    PreStar sys (fun c' => Exists (fun d => Valid d /\ c' = enc d /\ target d)) (enc c) <->
    GenPreStar step1 target c := by
  have hind_fwd : forall d, GenIndPreStar step1 target d -> Valid d ->
      IndPreStar sys (fun c' => Exists (fun e => Valid e /\ c' = enc e /\ target e)) (enc d) := by
    intro d hd; induction hd with
    | @base d0 htd => intro hv; exact IndPreStar.base (Exists.intro d0 (And.intro hv (And.intro rfl htd)))
    | @step d0 U hst _ ih =>
        intro hv
        refine IndPreStar.step (hfwd d0 U hv hst) (fun u' hu' => ?_)
        match List.mem_map.mp hu' with
        | Exists.intro u (And.intro hu heq) =>
            subst heq; exact ih u hu (hvalid d0 U hv hst u hu)
  have hind_bwd : forall c',
      IndPreStar sys (fun x => Exists (fun e => Valid e /\ x = enc e /\ target e)) c' ->
      forall d, Valid d -> c' = enc d -> GenIndPreStar step1 target d := by
    intro c' hc'; induction hc' with
    | @base c0 hc0 =>
        intro d hd heq
        match hc0 with
        | Exists.intro e (And.intro hve (And.intro hce hte)) =>
            have hde := hinj e d hve hd (hce.symm.trans heq)
            subst hde; exact GenIndPreStar.base hte
    | @step c0 U' hst _ ih =>
        intro d hd heq; subst heq
        match hbwd d U' hd hst with
        | Exists.intro U (And.intro hst1 hUeq) =>
            refine GenIndPreStar.step hst1 (fun u hu => ?_)
            exact ih (enc u) (by rw [hUeq]; exact List.mem_map_of_mem hu) u
              (hvalid d U hd hst1 u hu) rfl
  constructor
  . intro hpre
    exact genPreStar_iff_ind.mpr (hind_bwd (enc c) (preStar_iff_indPreStar.mp hpre) c hc rfl)
  . intro hpre
    exact preStar_iff_indPreStar.mpr (hind_fwd c (genPreStar_iff_ind.mp hpre) hc)

/-- Congruence of `PreStar sys` on invariant-closed configuration subspaces. -/
theorem aotps_preStar_target_congr {Sigma P : Type} (sys : AOTPS Sigma P)
    (Inv target1 target2 : AOTPSConfig sys.sym P -> Prop)
    (hInvStep : forall c U, Inv c -> StepCfg sys c U -> forall u, Membership.mem U u -> Inv u)
    (hIff : forall c, Inv c -> (target1 c <-> target2 c))
    (c : AOTPSConfig sys.sym P) (hc : Inv c) :
    PreStar sys target1 c <-> PreStar sys target2 c := by
  have hgen : forall (tA tB : AOTPSConfig sys.sym P -> Prop),
      (forall d, Inv d -> tA d -> tB d) ->
      forall d, IndPreStar sys tA d -> Inv d -> IndPreStar sys tB d := by
    intro tA tB hAB d hd; induction hd with
    | @base d0 ht => intro hv; exact IndPreStar.base (hAB d0 hv ht)
    | @step d0 U hst _ ih =>
        intro hv; exact IndPreStar.step hst (fun u hu => ih u hu (hInvStep d0 U hv hst u hu))
  constructor
  . intro h1
    exact preStar_iff_indPreStar.mpr
      (hgen target1 target2 (fun d hd => (hIff d hd).mp) c (preStar_iff_indPreStar.mp h1) hc)
  . intro h2
    exact preStar_iff_indPreStar.mpr
      (hgen target2 target1 (fun d hd => (hIff d hd).mpr) c (preStar_iff_indPreStar.mp h2) hc)

/-- Helper: `finPosList n` has length `n`. -/
theorem finPosList_length : forall n : Nat, (finPosList n).length = n
  | 0 => rfl
  | n + 1 => by simp [finPosList, finPosList_length n]

/-- Helper: `List.range (n + 1)` expands from `0` and shifted `List.range n`. -/
private theorem list_range_succ_front :
    forall n : Nat, List.range (n + 1) = 0 :: (List.range n).map (fun k => k + 1)
  | 0 => rfl
  | n + 1 => by
      conv => lhs; rw [List.range_succ, list_range_succ_front n, List.cons_append]
      rw [List.range_succ, List.map_append, List.map_singleton]

/-- Arithmetic helper: `b < c - a -> a + b < c`. -/
private theorem nat_add_lt_of_lt_sub {a b c : Nat} (h : b < c - a) : a + b < c := by
  have hac : a <= c := Nat.le_of_not_lt (fun hlt => by
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)] at h; exact Nat.not_lt_zero b h)
  have h1 := Nat.add_lt_add_left h a
  rw [Nat.add_sub_cancel' hac] at h1
  exact h1

/-- Helper: mapping over `finPosList n` agrees with mapping over `List.range n`. -/
private theorem map_finPosList_eq_range {alpha : Type} :
    forall (n : Nat) (f : Fin n -> alpha) (g : Nat -> alpha),
      (forall (j : Nat) (hj : j < n), f (Fin.mk j hj) = g j) ->
      (finPosList n).map f = (List.range n).map g
  | 0, _, _, _ => rfl
  | n + 1, f, g, hfg => by
      rw [finPosList, list_range_succ_front n, List.map_cons, List.map_cons,
        hfg 0 (Nat.zero_lt_succ n), List.map_map, List.map_map]
      exact congrArg (List.cons (g 0))
        (map_finPosList_eq_range n (fun k => f k.succ) (fun k => g (k + 1))
          (fun j hj => hfg (j + 1) (Nat.succ_lt_succ hj)))

/-- Helper: `xs.map f1 = xs.map f2` implies pointwise agreement on elements of `xs`. -/
private theorem map_eq_map_mem {alpha beta : Type} {f1 f2 : alpha -> beta} :
    forall {xs : List alpha}, xs.map f1 = xs.map f2 ->
      forall x : alpha, Membership.mem xs x -> f1 x = f2 x
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | y :: ys, h, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at h
      cases List.mem_cons.mp hx with
      | inl heq => subst heq; exact h.1
      | inr htail => exact map_eq_map_mem h.2 x htail

/-- Helper: `Nodup` preservation for `flatMap` over disjoint image lists. -/
private theorem nodup_flatMap_disjoint_enc {alpha beta : Type} (f : alpha -> List beta) :
    forall (xs : List alpha), xs.Nodup ->
      (forall a, (f a).Nodup) ->
      (forall a1 a2 b, Membership.mem xs a1 -> Membership.mem xs a2 ->
        Membership.mem (f a1) b -> Membership.mem (f a2) b -> a1 = a2) ->
      (xs.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: xs, hnd, hndF, hdisj => by
      simp only [List.flatMap_cons]
      have hc := List.nodup_cons.mp hnd
      refine List.nodup_append.mpr (And.intro (hndF a) (And.intro
        (nodup_flatMap_disjoint_enc f xs hc.2 hndF (fun a1 a2 b h1 h2 =>
          hdisj a1 a2 b (List.mem_cons_of_mem a h1) (List.mem_cons_of_mem a h2)))
        (fun b1 hb1 b2 hb2 heq => by
          subst heq
          match List.mem_flatMap.mp hb2 with
          | Exists.intro a2 (And.intro ha2 hba2) =>
              have haEq := hdisj a a2 b1 (List.mem_cons_self ..) (List.mem_cons_of_mem a ha2) hb1 hba2
              subst haEq; exact hc.1 ha2)))

/-- Helper: splitting `List.range n` around index `idx < n`. -/
private theorem list_range_split {idx n : Nat} (h : idx < n) :
    List.range n = List.range idx ++ [idx] ++
      (List.range (n - (idx + 1))).map (fun off => idx + 1 + off) := by
  have h1 : idx + 1 <= n := h
  have hadd : n = (idx + 1) + (n - (idx + 1)) := (Nat.add_sub_cancel' h1).symm
  conv => lhs; rw [hadd]
  rw [List.range_add, List.range_succ, List.append_assoc]

/-- Helper: splitting `List.range n` at boundary `k <= n`. -/
private theorem list_range_split_at {k n : Nat} (h : k <= n) :
    List.range n = List.range k ++ (List.range (n - k)).map (fun off => k + off) := by
  have hadd : n = k + (n - k) := (Nat.add_sub_cancel' h).symm
  conv => lhs; rw [hadd]
  rw [List.range_add]

/-- Order-indexed variable sequence `[OVar.mk (start + 1) name, ..., OVar.mk (start + len) name]`. -/
def varSeq {Sigma : Type} (name start len : Nat) : List (Term Sigma OVar) :=
  (List.range len).map (fun off => Term.var (OVar.mk (start + off + 1) name))

/-- Length of `varSeq name start len` is `len`. -/
private theorem varSeq_length {Sigma : Type} (name start len : Nat) :
    (varSeq (Sigma := Sigma) name start len).length = len := by
  dsimp only [varSeq]; rw [list_map_length, List.length_range]

/-- `varList` of `varSeq` is the mapped `OVar` list. -/
private theorem varSeq_varList {Sigma : Type} (name start len : Nat) :
    ((varSeq (Sigma := Sigma) name start len).flatMap Term.varList) =
    (List.range len).map (fun off => OVar.mk (start + off + 1) name) := by
  dsimp only [varSeq]
  have hgen : forall xs : List Nat,
      (xs.map (fun off => Term.var (F := Sigma) (OVar.mk (start + off + 1) name))).flatMap Term.varList =
      xs.map (fun off => OVar.mk (start + off + 1) name) := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.flatMap_cons, Term.varList_var, List.singleton_append, ih]
  exact hgen (List.range len)

/-- `varSeq` variable lists are duplicate-free. -/
private theorem nodup_varSeq_vars (name start len : Nat) :
    ((List.range len).map (fun off => OVar.mk (start + off + 1) name)).Nodup := by
  refine nodup_map_of_inj (fun i j heq => ?_) List.nodup_range
  exact Nat.add_left_cancel (Nat.succ.inj (congrArg OVar.order heq))

/-- `WellArity` holds for every term in `varSeq`. -/
private theorem wellArity_varSeq {Sigma : Type} (ar : Sigma -> Nat) (name start len : Nat) :
    forall u, Membership.mem (varSeq (Sigma := Sigma) name start len) u -> u.WellArity ar := by
  intro u hu; dsimp only [varSeq] at hu
  match List.mem_map.mp hu with | Exists.intro _ (And.intro _ heq) => subst heq; exact Term.WellArity.var _

/-- Every element of `varSeq` is a variable (`IsVarOrRelGround`). -/
private theorem varOrRel_varSeq {Sigma : Type} (name start len : Nat) (r : Term Sigma OVar) :
    forall u, Membership.mem (varSeq (Sigma := Sigma) name start len) u -> IsVarOrRelGround u r := by
  intro u hu; dsimp only [varSeq] at hu
  match List.mem_map.mp hu with | Exists.intro _ (And.intro _ heq) => subst heq; exact Or.inl (Exists.intro _ rfl)

/-- Splitting `varSeq name start n` at `k <= n`. -/
private theorem varSeq_split_at {Sigma : Type} (name start k n : Nat) (hk : k <= n) :
    varSeq (Sigma := Sigma) name start n =
      varSeq name start k ++ varSeq name (start + k) (n - k) := by
  dsimp only [varSeq]
  rw [list_range_split_at hk, List.map_append, List.map_map]
  refine congrArg (List.append _) (List.map_congr_left (fun off _ => ?_))
  dsimp only [Function.comp_def]; rw [Nat.add_assoc start k off]

/-- Substituting `sigma` across `varSeq name start len`. -/
private theorem subst_varSeq {Sigma : Type} (sigma : Subst Sigma OVar) (name start len : Nat) :
    ((varSeq (Sigma := Sigma) name start len).map (Term.subst sigma)) =
    (List.range len).map (fun off => sigma (OVar.mk (start + off + 1) name)) := by
  dsimp only [varSeq]; rw [List.map_map]
  exact List.map_congr_left (fun _ _ => Term.subst_var sigma _)

/-- Helper: `RelGround` for a variable `Term.var x` reduces to non-occurrence in `r`. -/
private theorem relGround_var_iff {Sigma : Type} (x : OVar) (r : Term Sigma OVar) :
    RelGround (Term.var x) r <-> Not (r.hasVar x) := by
  constructor
  . intro hrg hx; exact hrg x (by simp [Term.hasVar]) hx
  . intro hnot y hy
    simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hy
    subst hy; exact hnot

/-! ## Section 2: Ordered Multi-Pushdown Systems (`Section 4.1`, `OMPDS`) -/

/-- Valid 1-based stack order guard `1 <= k <= n`. -/
def ValidStackOrd (n k : Nat) : Prop := 1 <= k /\ k <= n

/-- Operations of an ordered multi-pushdown system (`Section 4.1`): `push k a` and `pop k a`. -/
inductive OMPOp (Gamma : Type) : Type where
  -- Push `a` onto the `k`-th pushdown (`1 <= k <= n`).
  | push (k : Nat) (a : Gamma) : OMPOp Gamma
  -- Pop `a` from the `k`-th pushdown, discarding pushdowns `1 .. k - 1` (`1 <= k <= n`).
  | pop (k : Nat) (a : Gamma) : OMPOp Gamma
  deriving DecidableEq

/-- 1-based stack index targeted by an `OMPOp`. -/
def OMPOp.ord {Gamma : Type} : OMPOp Gamma -> Nat
  | .push k _ => k
  | .pop k _ => k

/-- Rewrite rule `(src, op, dst)` of an alternating ordered multi-pushdown system. -/
structure OMPRule (Gamma P : Type) : Type where
  -- Source control location `p`.
  src : P
  -- Stack operation `push k a` or `pop k a`.
  op : OMPOp Gamma
  -- Target control-location set `P_dst`.
  dst : List P

/-- Alternating ordered multi-pushdown system `O = (n, Gamma, P, Delta)` (`Section 4.1`). -/
structure OMPDS (Gamma P : Type) : Type where
  -- Number of pushdowns `n >= 1`.
  order : Nat
  -- Positivity invariant `1 <= n`.
  order_pos : 1 <= order
  -- Finite list of multi-pushdown transition rules.
  rules : List (OMPRule Gamma P)
  -- Every rule targets a valid stack index `1 <= k <= n`.
  rules_wf : forall rl : OMPRule Gamma P, Membership.mem rules rl -> ValidStackOrd order rl.op.ord

/-- Apply an `OMPOp` to an `n`-tuple of pushdown words `Fin n -> List Gamma`. -/
def applyOMPOp {Gamma : Type} {n : Nat} [DecidableEq Gamma]
    (op : OMPOp Gamma) (w : Fin n -> List Gamma) : Option (Fin n -> List Gamma) :=
  match op with
  | .push k a =>
      if h : 1 <= k /\ k <= n then
        let kIdx : Fin n := Fin.mk (k - 1) (sub_one_lt_of_pos_le h.1 h.2)
        some (fun j => if j = kIdx then a :: w j else w j)
      else none
  | .pop k a =>
      if h : 1 <= k /\ k <= n then
        let kIdx : Fin n := Fin.mk (k - 1) (sub_one_lt_of_pos_le h.1 h.2)
        match w kIdx with
        | a' :: rest =>
            if a' == a then
              some (fun j => if j.1 < kIdx.1 then [] else if j = kIdx then rest else w j)
            else none
        | [] => none
      else none

/-- `OMPDS` configuration `(p, w)` where `w : Fin n -> List Gamma`. -/
abbrev OMPConfig (Gamma P : Type) (n : Nat) : Type := Prod P (Fin n -> List Gamma)

/-- Non-determinism predicate for `OMPDS`: every rule has a singleton target set. -/
def OMPDS.IsNonDet {Gamma P : Type} (O : OMPDS Gamma P) : Prop :=
  forall rl : OMPRule Gamma P, Membership.mem O.rules rl -> rl.dst.length = 1

/-- One-step alternating transition relation for `OMPDS` (`Section 4.1`). -/
def OMPStep {Gamma P : Type} [DecidableEq Gamma] (O : OMPDS Gamma P)
    (c : OMPConfig Gamma P O.order) (U : List (OMPConfig Gamma P O.order)) : Prop :=
  Exists (fun rl : OMPRule Gamma P =>
    Membership.mem O.rules rl /\ rl.src = c.1 /\
    Exists (fun w' : Fin O.order -> List Gamma =>
      applyOMPOp rl.op c.2 = some w' /\ U = rl.dst.map (fun q => (q, w'))))

/-- Backward reachability `Pre*(target)` for an `OMPDS` anchored on `Huet80.RedStar`. -/
def OMPPreStar {Gamma P : Type} [DecidableEq Gamma] (O : OMPDS Gamma P)
    (target : OMPConfig Gamma P O.order -> Prop) (c : OMPConfig Gamma P O.order) : Prop :=
  GenPreStar (OMPStep O) target c

/-- Ordered alphabet for the AOTPS encoding of an order-`n` `OMPDS`:
    `bullet` (rank `n`, order `1`), leaves `bot k` (rank `0`, order `k+1`),
    and unary letters `sym a k` (rank `1`, order `k+1`). -/
inductive OMPSym (Gamma : Type) (n : Nat) : Type where
  -- Root multi-stack tuple constructor `bullet`.
  | bullet : OMPSym Gamma n
  -- Empty-stack leaf `(bot, k + 1)`.
  | bot (k : Fin n) : OMPSym Gamma n
  -- Unary pushdown letter `(a, k + 1)`.
  | sym (a : Gamma) (k : Fin n) : OMPSym Gamma n
  deriving DecidableEq

/-- `FinAlpha` instance for `OMPSym Gamma n`. -/
instance instFinAlphaOMPSym {Gamma : Type} [FinAlpha Gamma] (n : Nat) : FinAlpha (OMPSym Gamma n) where
  univ := [OMPSym.bullet] ++ (finPosList n).map OMPSym.bot ++
    (FinAlpha.univ : List Gamma).flatMap (fun a => (finPosList n).map (OMPSym.sym a))
  mem_univ := fun s => by
    cases s with
    | bullet => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
    | bot k =>
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr (Exists.intro k (And.intro (mem_finPosList k) rfl))))
    | sym a k =>
        exact List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro a
          (And.intro (FinAlpha.mem_univ a) (List.mem_map.mpr (Exists.intro k (And.intro (mem_finPosList k) rfl))))))
  nodup_univ := by
    have hndBot : ((finPosList n).map (OMPSym.bot (Gamma := Gamma))).Nodup :=
      nodup_map_of_inj (fun _ _ h => by cases h; rfl) (nodup_finPosList n)
    have hndSym : ((FinAlpha.univ : List Gamma).flatMap (fun a =>
        (finPosList n).map (OMPSym.sym a))).Nodup := by
      refine nodup_flatMap_disjoint_enc _ FinAlpha.univ FinAlpha.nodup_univ
        (fun a => nodup_map_of_inj (fun _ _ h => by cases h; rfl) (nodup_finPosList n))
        (fun a1 a2 b _ _ h1 h2 => ?_)
      match List.mem_map.mp h1, List.mem_map.mp h2 with
      | Exists.intro _ (And.intro _ heq1), Exists.intro _ (And.intro _ heq2) =>
          have h := heq1.trans heq2.symm; cases h; rfl
    have h12 : ([OMPSym.bullet] ++ (finPosList n).map (OMPSym.bot (Gamma := Gamma))).Nodup := by
      refine List.nodup_append.mpr (And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
        (And.intro hndBot (fun x hx y hy heq => ?_)))
      rw [List.mem_singleton.mp hx] at heq
      match List.mem_map.mp hy with | Exists.intro _ (And.intro _ heq2) => rw [<- heq2] at heq; cases heq
    refine List.nodup_append.mpr (And.intro h12 (And.intro hndSym (fun x hx y hy heq => ?_)))
    match List.mem_flatMap.mp hy with
    | Exists.intro a (And.intro _ ha) =>
        match List.mem_map.mp ha with
        | Exists.intro k (And.intro _ hk) =>
            rw [<- hk] at heq; subst heq
            cases List.mem_append.mp hx with
            | inl hx1 => cases List.mem_singleton.mp hx1
            | inr hx2 =>
                match List.mem_map.mp hx2 with
                | Exists.intro _ (And.intro _ hbot) => cases hbot

/-- Ordered ranked signature `ompOrdSym` for `OMPSym Gamma n`. -/
def ompOrdSym (Gamma : Type) (n : Nat) : OrdSym (OMPSym Gamma n) where
  rank := fun s => match s with | .bullet => n | .bot _ => 0 | .sym _ _ => 1
  ord := fun s => match s with | .bullet => 1 | .bot k => k.1 + 1 | .sym _ k => k.1 + 1

/-- Every symbol in `ompOrdSym Gamma n` has order at least `1`. -/
theorem ompOrdSym_pos (Gamma : Type) (n : Nat) (s : OMPSym Gamma n) :
    1 <= (ompOrdSym Gamma n).ord s := by
  cases s with
  | bullet => exact Nat.le_refl 1
  | bot k => exact Nat.succ_le_succ (Nat.zero_le k.1)
  | sym _ k => exact Nat.succ_le_succ (Nat.zero_le k.1)

/-- Every symbol in `ompOrdSym Gamma n` has order at most `n` whenever `1 <= n`. -/
theorem ompOrdSym_le (Gamma : Type) {n : Nat} (hn : 1 <= n) (s : OMPSym Gamma n) :
    (ompOrdSym Gamma n).ord s <= n := by
  cases s with
  | bullet => exact hn
  | bot k => exact Nat.succ_le_of_lt k.isLt
  | sym _ k => exact Nat.succ_le_of_lt k.isLt

/-- Encode a single word `w` on pushdown index `k : Fin n` as a linear unary tree. -/
def encOMPWordRaw {Gamma : Type} {n : Nat} (k : Fin n) :
    List Gamma -> Term (OMPSym Gamma n) OVar
  | [] => Term.app (.bot k) []
  | a :: rest => Term.app (.sym a k) [encOMPWordRaw k rest]

/-- `encOMPWordRaw` is always well-arity with respect to `ompOrdSym`. -/
theorem encOMPWordRaw_wellArity {Gamma : Type} {n : Nat} (k : Fin n) :
    forall w : List Gamma, (encOMPWordRaw (n := n) k w).WellArity (ompOrdSym Gamma n).rank
  | [] => Term.WellArity.app rfl (fun _ h => False.elim (List.not_mem_nil h))
  | _ :: rest => Term.WellArity.app rfl (fun u hu => by
      rw [List.mem_singleton.mp hu]; exact encOMPWordRaw_wellArity k rest)

/-- `encOMPWordRaw` is always ground. -/
theorem encOMPWordRaw_ground {Gamma : Type} {n : Nat} (k : Fin n) :
    forall w : List Gamma, (encOMPWordRaw (n := n) k w).Ground
  | [] => by simp [encOMPWordRaw, Term.Ground]
  | _ :: rest => by
      unfold Term.Ground; simp only [encOMPWordRaw, Term.varList_app, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      exact encOMPWordRaw_ground k rest

/-- `encOMPWordRaw` has order `k.1 + 1`. -/
theorem encOMPWordRaw_order {Gamma : Type} {n : Nat} (k : Fin n) (w : List Gamma) :
    termOrder (ompOrdSym Gamma n) (encOMPWordRaw k w) = k.1 + 1 := by
  cases w <;> rfl

/-- Injectivity of `encOMPWordRaw` at a fixed pushdown index `k`. -/
theorem encOMPWordRaw_inj {Gamma : Type} {n : Nat} (k : Fin n) :
    forall w1 w2 : List Gamma,
      encOMPWordRaw (n := n) k w1 = encOMPWordRaw (n := n) k w2 -> w1 = w2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a1 :: r1, a2 :: r2, h => by
      dsimp only [encOMPWordRaw] at h
      injection h with hs htl
      have ha : a1 = a2 := by cases hs; rfl
      rw [ha, encOMPWordRaw_inj k r1 r2 (List.cons.inj htl).1]

/-- Encode an `n`-tuple `w : Fin n -> List Gamma` as a ground tree `GTree (ompOrdSym Gamma n)`. -/
def encOMPTree {Gamma : Type} {n : Nat} (w : Fin n -> List Gamma) :
    GTree (ompOrdSym Gamma n) where
  term := Term.app .bullet ((finPosList n).map (fun j => encOMPWordRaw j (w j)))
  wellArity := by
    refine Term.WellArity.app (by rw [list_map_length, finPosList_length]; rfl) (fun u hu => ?_)
    match List.mem_map.mp hu with | Exists.intro j (And.intro _ heq) => rw [<- heq]; exact encOMPWordRaw_wellArity j _
  ground := by
    unfold Term.Ground; rw [Term.varList_app, List.flatMap_eq_nil_iff]
    intro u hu; match List.mem_map.mp hu with
    | Exists.intro j (And.intro _ heq) => rw [<- heq]; exact encOMPWordRaw_ground j _

/-- Injectivity of `encOMPTree` on `Fin n -> List Gamma`. -/
theorem encOMPTree_inj {Gamma : Type} {n : Nat} {w1 w2 : Fin n -> List Gamma}
    (h : encOMPTree w1 = encOMPTree w2) : w1 = w2 := by
  have ht := congrArg GTree.term h; dsimp only [encOMPTree] at ht
  injection ht with _ hch
  funext j; exact encOMPWordRaw_inj j _ _ (map_eq_map_mem hch j (mem_finPosList j))

/-- Encode an `OMPConfig` `(p, w)` into an `AOTPSConfig (ompOrdSym Gamma n) P`. -/
def encOMPCfg {Gamma P : Type} (O : OMPDS Gamma P) (c : OMPConfig Gamma P O.order) :
    AOTPSConfig (ompOrdSym Gamma O.order) P :=
  (c.1, encOMPTree c.2)

/-- Compiled AOTPS push rule for `OMPOp.push k a`. -/
private def ompPushRule {Gamma P : Type} (n k : Nat) (hk1 : 1 <= k) (hkn : k <= n)
    (a : Gamma) (src : P) (dst : List P) : AOTPSRule (ompOrdSym Gamma n) P :=
  let kIdx : Fin n := Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)
  { src := src
    lhs := RuleLHS.shallow .bullet (varSeq 1 0 n)
    dst := dst
    rhs := Term.app .bullet ((finPosList n).map (fun j =>
      if j == kIdx then Term.app (.sym a kIdx) [Term.var (OVar.mk (j.1 + 1) 1)]
      else Term.var (OVar.mk (j.1 + 1) 1))) }

/-- Compiled AOTPS pop rule for `OMPOp.pop k a`. -/
private def ompPopRule {Gamma P : Type} (n k : Nat) (hk1 : 1 <= k) (hkn : k <= n)
    (a : Gamma) (src : P) (dst : List P) : AOTPSRule (ompOrdSym Gamma n) P :=
  let hlt : k - 1 < n := sub_one_lt_of_pos_le hk1 hkn
  let kIdx : Fin n := Fin.mk (k - 1) hlt
  { src := src
    lhs := RuleLHS.deep .bullet
      (varSeq 1 0 (k - 1)) (.sym a kIdx) [Term.var (OVar.mk k 1)] (varSeq 1 k (n - k))
    dst := dst
    rhs := Term.app .bullet
      ((finPosList (k - 1)).map (fun j =>
        Term.app (.bot (Fin.mk j.1 (Nat.lt_trans j.isLt hlt))) []) ++
        varSeq 1 (k - 1) (n - (k - 1))) }

/-- Compile a single `OMPRule` into a well-formed linear `AOTPSRule (ompOrdSym Gamma n) P`. -/
def ompRuleToAOTPS {Gamma P : Type} (n : Nat) (rl : OMPRule Gamma P)
    (hwf : ValidStackOrd n rl.op.ord) : AOTPSRule (ompOrdSym Gamma n) P :=
  match hop : rl.op with
  | .push k a =>
      ompPushRule n k (by rw [hop] at hwf; exact hwf.1) (by rw [hop] at hwf; exact hwf.2) a rl.src rl.dst
  | .pop k a =>
      ompPopRule n k (by rw [hop] at hwf; exact hwf.1) (by rw [hop] at hwf; exact hwf.2) a rl.src rl.dst

/-- Reduction equation for `ompRuleToAOTPS` on a `push` rule. -/
private theorem ompRuleToAOTPS_push {Gamma P : Type} {n k : Nat} {a : Gamma}
    {rl : OMPRule Gamma P} (hop : rl.op = .push k a) (hwf : ValidStackOrd n rl.op.ord) :
    ompRuleToAOTPS n rl hwf =
      ompPushRule n k (by rw [hop] at hwf; exact hwf.1) (by rw [hop] at hwf; exact hwf.2) a rl.src rl.dst := by
  unfold ompRuleToAOTPS; split
  . next k' a' h =>
      have he := hop.symm.trans h; injection he with hk ha; subst hk ha; rfl
  . next h => cases hop.symm.trans h

/-- Reduction equation for `ompRuleToAOTPS` on a `pop` rule. -/
private theorem ompRuleToAOTPS_pop {Gamma P : Type} {n k : Nat} {a : Gamma}
    {rl : OMPRule Gamma P} (hop : rl.op = .pop k a) (hwf : ValidStackOrd n rl.op.ord) :
    ompRuleToAOTPS n rl hwf =
      ompPopRule n k (by rw [hop] at hwf; exact hwf.1) (by rw [hop] at hwf; exact hwf.2) a rl.src rl.dst := by
  unfold ompRuleToAOTPS; split
  . next h => cases hop.symm.trans h
  . next k' a' h =>
      have he := hop.symm.trans h; injection he with hk ha; subst hk ha; rfl

/-- Helper: `varList` of the `push` rule RHS matches `(List.range n).map (fun off => OVar.mk (0 + off + 1) 1)`. -/
private theorem omp_push_rhs_varList {Gamma : Type} {n : Nat} (a : Gamma) (kIdx : Fin n) :
    (((finPosList n).map (fun j =>
      if j == kIdx then Term.app (F := OMPSym Gamma n) (.sym a kIdx) [Term.var (OVar.mk (j.1 + 1) 1)]
      else Term.var (OVar.mk (j.1 + 1) 1))).flatMap Term.varList) =
    (List.range n).map (fun off => OVar.mk (0 + off + 1) 1) := by
  have hgen : forall xs : List (Fin n),
      (xs.map (fun j =>
        if j == kIdx then Term.app (F := OMPSym Gamma n) (.sym a kIdx) [Term.var (OVar.mk (j.1 + 1) 1)]
        else Term.var (OVar.mk (j.1 + 1) 1))).flatMap Term.varList =
      xs.map (fun j => OVar.mk (j.1 + 1) 1) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.flatMap_cons, ih]; cases (x == kIdx) <;> simp
  rw [hgen]
  exact map_finPosList_eq_range n _ _ (fun j _ => by dsimp only; rw [Nat.zero_add])

/-- `ompPushRule` is well-formed and linear in RHS. -/
private theorem ompPushRule_wf_and_lin {Gamma P : Type} (n k : Nat) (hk1 : 1 <= k) (hkn : k <= n)
    (a : Gamma) (src : P) (dst : List P) :
    (ompPushRule n k hk1 hkn a src dst).WellFormed n /\ IsLinearTerm (ompPushRule n k hk1 hkn a src dst).rhs := by
  let kIdx : Fin n := Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)
  have hwaL : (RuleLHS.shallow (OMPSym.bullet (Gamma := Gamma) (n := n)) (varSeq 1 0 n)).toTerm.WellArity
      (ompOrdSym Gamma n).rank :=
    Term.WellArity.app (by rw [varSeq_length]; rfl) (wellArity_varSeq _ _ _ _)
  have hwaR : (Term.app (OMPSym.bullet (Gamma := Gamma) (n := n))
      ((finPosList n).map (fun j =>
        if j == kIdx then Term.app (.sym a kIdx) [Term.var (OVar.mk (j.1 + 1) 1)]
        else Term.var (OVar.mk (j.1 + 1) 1)))).WellArity (ompOrdSym Gamma n).rank := by
    refine Term.WellArity.app (by rw [list_map_length, finPosList_length]; rfl) (fun u hu => ?_)
    match List.mem_map.mp hu with
    | Exists.intro _ (And.intro _ heq) =>
        rw [<- heq]; cases (_ == kIdx) with
        | true =>
            exact Term.WellArity.app rfl (fun v hv => by rw [List.mem_singleton.mp hv]; exact Term.WellArity.var _)
        | false => exact Term.WellArity.var _
  have hlinL : IsLinearTerm (RuleLHS.shallow (OMPSym.bullet (Gamma := Gamma) (n := n)) (varSeq 1 0 n)).toTerm := by
    unfold IsLinearTerm RuleLHS.toTerm; rw [Term.varList_app, varSeq_varList]; exact nodup_varSeq_vars 1 0 n
  have hlinR : IsLinearTerm (ompPushRule n k hk1 hkn a src dst).rhs := by
    unfold IsLinearTerm ompPushRule; dsimp only; rw [Term.varList_app, omp_push_rhs_varList a kIdx]
    exact nodup_varSeq_vars 1 0 n
  have hvr : forall x : OVar, (ompPushRule n k hk1 hkn a src dst).rhs.hasVar x ->
      (ompPushRule n k hk1 hkn a src dst).lhs.toTerm.hasVar x := by
    intro x hx
    simp only [ompPushRule, Term.hasVar, Term.varList_app, omp_push_rhs_varList,
      RuleLHS.toTerm, varSeq_varList] at hx |-
    exact hx
  have hord : forall x : OVar,
      (RuleLHS.shallow (OMPSym.bullet (Gamma := Gamma) (n := n)) (varSeq 1 0 n)).toTerm.hasVar x -> x.order <= n := by
    intro x hx
    simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, varSeq_varList, List.mem_map, List.mem_range] at hx
    match hx with
    | Exists.intro _ (And.intro hoff heq) => subst heq; rw [Nat.zero_add]; exact hoff
  exact And.intro
    (And.intro hwaL (And.intro hwaR (And.intro hlinL (And.intro hvr (And.intro hord (varOrRel_varSeq 1 0 n _))))))
    hlinR

/-- `ompPopRule` is well-formed and linear in RHS. -/
private theorem ompPopRule_wf_and_lin {Gamma P : Type} (n k : Nat) (hk1 : 1 <= k) (hkn : k <= n)
    (a : Gamma) (src : P) (dst : List P) :
    (ompPopRule n k hk1 hkn a src dst).WellFormed n /\ IsLinearTerm (ompPopRule n k hk1 hkn a src dst).rhs := by
  have hlt : k - 1 < n := sub_one_lt_of_pos_le hk1 hkn
  let kIdx : Fin n := Fin.mk (k - 1) hlt
  have hkPred : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  have hrangeAll : List.range n = List.range (k - 1) ++ [k - 1] ++ (List.range (n - k)).map (fun off => k + off) := by
    have h := list_range_split hlt; rw [hkPred] at h; exact h
  have hvlL : ((RuleLHS.deep (OMPSym.bullet (Gamma := Gamma) (n := n))
      (varSeq 1 0 (k - 1)) (.sym a kIdx) [Term.var (OVar.mk k 1)] (varSeq 1 k (n - k))).toTerm).varList =
      (List.range n).map (fun off => OVar.mk (0 + off + 1) 1) := by
    dsimp only [RuleLHS.toTerm]
    simp only [Term.varList_app, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Term.varList_var, varSeq_varList]
    rw [hrangeAll, List.map_append, List.map_append, List.map_cons, List.map_nil, List.map_map, Nat.zero_add, hkPred]
    have h2 : (List.range (n - k)).map
        (Function.comp (fun off => OVar.mk (0 + off + 1) 1) (fun off => k + off)) =
        (List.range (n - k)).map (fun off => OVar.mk (k + off + 1) 1) :=
      List.map_congr_left (fun _ _ => by dsimp only [Function.comp_def]; rw [Nat.zero_add])
    rw [h2]
  have hvlR : (ompPopRule (Gamma := Gamma) (P := P) n k hk1 hkn a src dst).rhs.varList =
      (List.range (n - (k - 1))).map (fun off => OVar.mk ((k - 1) + off + 1) 1) := by
    unfold ompPopRule; dsimp only; rw [Term.varList_app, List.flatMap_append]
    have hnil : ((finPosList (k - 1)).map (fun j =>
        Term.app (V := OVar) (OMPSym.bot (Gamma := Gamma) (n := n) (Fin.mk j.1 (Nat.lt_trans j.isLt hlt))) [])).flatMap
        (Term.varList (F := OMPSym Gamma n) (V := OVar)) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro u hu
      match List.mem_map.mp hu with
      | Exists.intro _ (And.intro _ heq) => subst heq; rw [Term.varList_app]; rfl
    rw [hnil, List.nil_append, varSeq_varList]
  have hwaL : (ompPopRule (Gamma := Gamma) (P := P) n k hk1 hkn a src dst).lhs.toTerm.WellArity
      (ompOrdSym Gamma n).rank := by
    refine Term.WellArity.app ?_ (fun u hu => ?_)
    . simp only [List.length_append, List.length_singleton, varSeq_length, ompOrdSym]
      rw [hkPred]; exact Nat.add_sub_cancel' hkn
    . simp only [List.mem_append, List.mem_singleton] at hu
      cases hu with
      | inl h1 => cases h1 with
        | inl hl => exact wellArity_varSeq _ _ _ _ _ hl
        | inr hm =>
            rw [hm]
            exact Term.WellArity.app rfl (fun v hv => by rw [List.mem_singleton.mp hv]; exact Term.WellArity.var _)
      | inr hr => exact wellArity_varSeq _ _ _ _ _ hr
  have hwaR : (ompPopRule (Gamma := Gamma) (P := P) n k hk1 hkn a src dst).rhs.WellArity
      (ompOrdSym Gamma n).rank := by
    refine Term.WellArity.app ?_ (fun u hu => ?_)
    . simp only [List.length_append, list_map_length, finPosList_length, varSeq_length, ompOrdSym]
      exact Nat.add_sub_cancel' (Nat.le_of_lt hlt)
    . cases List.mem_append.mp hu with
      | inl hb =>
          match List.mem_map.mp hb with
          | Exists.intro _ (And.intro _ heq) =>
              subst heq; exact Term.WellArity.app rfl (fun _ h => False.elim (List.not_mem_nil h))
      | inr hr => exact wellArity_varSeq _ _ _ _ _ hr
  have hlinL : IsLinearTerm (ompPopRule (Gamma := Gamma) (P := P) n k hk1 hkn a src dst).lhs.toTerm := by
    unfold IsLinearTerm ompPopRule; dsimp only; rw [hvlL]; exact nodup_varSeq_vars 1 0 n
  have hlinR : IsLinearTerm (ompPopRule (Gamma := Gamma) (P := P) n k hk1 hkn a src dst).rhs := by
    unfold IsLinearTerm; rw [hvlR]; exact nodup_varSeq_vars 1 (k - 1) (n - (k - 1))
  have hvr : forall x : OVar, (ompPopRule (Gamma := Gamma) (P := P) n k hk1 hkn a src dst).rhs.hasVar x ->
      (ompPopRule (Gamma := Gamma) (P := P) n k hk1 hkn a src dst).lhs.toTerm.hasVar x := by
    intro x hx; simp only [Term.hasVar] at hx |-; rw [hvlR, List.mem_map] at hx
    unfold ompPopRule; dsimp only; rw [hvlL, List.mem_map]
    match hx with
    | Exists.intro off (And.intro hoff heq) =>
        rw [List.mem_range] at hoff
        exact Exists.intro ((k - 1) + off) (And.intro (List.mem_range.mpr (nat_add_lt_of_lt_sub hoff))
          (by rw [Nat.zero_add]; exact heq))
  have hord : forall x : OVar, (ompPopRule (Gamma := Gamma) (P := P) n k hk1 hkn a src dst).lhs.toTerm.hasVar x ->
      x.order <= n := by
    intro x hx; simp only [Term.hasVar] at hx; dsimp only [ompPopRule] at hx; rw [hvlL, List.mem_map] at hx
    match hx with
    | Exists.intro _ (And.intro hoff heq) => rw [List.mem_range] at hoff; subst heq; rw [Nat.zero_add]; exact hoff
  have houter : forall u, Membership.mem (varSeq (Sigma := OMPSym Gamma n) 1 0 (k - 1) ++ varSeq 1 k (n - k)) u ->
      IsVarOrRelGround u (ompPopRule (Gamma := Gamma) (P := P) n k hk1 hkn a src dst).rhs := fun u hu =>
    match List.mem_append.mp hu with
    | Or.inl hl => varOrRel_varSeq _ _ _ _ u hl
    | Or.inr hr => varOrRel_varSeq _ _ _ _ u hr
  have hlook : forall v, Membership.mem [Term.var (F := OMPSym Gamma n) (OVar.mk k 1)] v ->
      IsVarOrRelGround v (ompPopRule (Gamma := Gamma) (P := P) n k hk1 hkn a src dst).rhs :=
    fun v hv => by rw [List.mem_singleton.mp hv]; exact Or.inl (Exists.intro _ rfl)
  have hordCond : forall u, Membership.mem (varSeq (Sigma := OMPSym Gamma n) 1 0 (k - 1) ++ varSeq 1 k (n - k)) u ->
      termOrder (ompOrdSym Gamma n) u <= (ompOrdSym Gamma n).ord (.sym a kIdx) ->
      RelGround u (ompPopRule (Gamma := Gamma) (P := P) n k hk1 hkn a src dst).rhs := by
    intro u hu hle; cases List.mem_append.mp hu with
    | inl hl =>
        dsimp only [varSeq] at hl
        match List.mem_map.mp hl with
        | Exists.intro off (And.intro hoff heq) =>
            rw [List.mem_range] at hoff; subst heq; rw [relGround_var_iff]
            intro hhas; simp only [Term.hasVar] at hhas; rw [hvlR, List.mem_map] at hhas
            match hhas with
            | Exists.intro off2 (And.intro _ heq2) =>
                have ho := congrArg OVar.order heq2; dsimp only at ho; rw [Nat.zero_add] at ho
                exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hoff (Nat.le_add_right _ _)) (Nat.succ.inj ho).symm
    | inr hr =>
        dsimp only [varSeq] at hr
        match List.mem_map.mp hr with
        | Exists.intro off (And.intro _ heq) =>
            subst heq; dsimp only [termOrder, ompOrdSym, kIdx] at hle
            exact False.elim (Nat.not_le_of_gt
              (Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.sub_lt hk1 (Nat.zero_lt_succ 0)) (Nat.le_add_right _ _))) hle)
  exact And.intro
    (And.intro hwaL (And.intro hwaR
      (And.intro hlinL (And.intro hvr (And.intro hord (And.intro houter (And.intro hlook hordCond)))))))
    hlinR

/-- Every compiled rule `ompRuleToAOTPS n rl hwf` is well-formed and linear in RHS. -/
theorem ompRuleToAOTPS_wf_and_lin {Gamma P : Type} (n : Nat) (rl : OMPRule Gamma P)
    (hwf : ValidStackOrd n rl.op.ord) :
    (ompRuleToAOTPS n rl hwf).WellFormed n /\ IsLinearTerm (ompRuleToAOTPS n rl hwf).rhs := by
  cases hop : rl.op with
  | push k a => rw [ompRuleToAOTPS_push hop hwf]; exact ompPushRule_wf_and_lin _ _ _ _ _ _ _
  | pop k a => rw [ompRuleToAOTPS_pop hop hwf]; exact ompPopRule_wf_and_lin _ _ _ _ _ _ _

/-- AOTPS encoding `ompToAOTPS O` of an order-`n` `OMPDS O` (`Section 4.1`). -/
def ompToAOTPS {Gamma P : Type} (O : OMPDS Gamma P) : AOTPS (OMPSym Gamma O.order) P where
  orderBound := O.order
  sym := ompOrdSym Gamma O.order
  sym_order_le := ompOrdSym_le Gamma O.order_pos
  rules := O.rules.attach.map (fun pr => ompRuleToAOTPS O.order pr.1 (O.rules_wf pr.1 pr.2))
  rules_wf := fun rl hrl => by
    match List.mem_map.mp hrl with
    | Exists.intro pr (And.intro _ heq) =>
        subst heq; exact (ompRuleToAOTPS_wf_and_lin O.order pr.1 (O.rules_wf pr.1 pr.2)).1

/-- `ompToAOTPS O` always has linear right-hand sides (`IsLinearRhs`). -/
theorem ompToAOTPS_isLinearRhs {Gamma P : Type} (O : OMPDS Gamma P) : IsLinearRhs (ompToAOTPS O) := by
  intro rl hrl
  match List.mem_map.mp hrl with
  | Exists.intro pr (And.intro _ heq) =>
      subst heq; exact (ompRuleToAOTPS_wf_and_lin O.order pr.1 (O.rules_wf pr.1 pr.2)).2

/-- `ompToAOTPS O` preserves non-determinism (`OMPDS.IsNonDet -> IsNonDet`). -/
theorem ompToAOTPS_isNonDet {Gamma P : Type} (O : OMPDS Gamma P) (hnd : O.IsNonDet) :
    IsNonDet (ompToAOTPS O) := by
  intro rl hrl
  match List.mem_map.mp hrl with
  | Exists.intro pr (And.intro _ heq) =>
      subst heq
      cases hop : pr.1.op with
      | push k a => rw [ompRuleToAOTPS_push hop]; exact hnd pr.1 pr.2
      | pop k a => rw [ompRuleToAOTPS_pop hop]; exact hnd pr.1 pr.2

/-- Every alphabet symbol in `ompToAOTPS O` has positive order (`>= 1`). -/
theorem ompToAOTPS_sym_pos {Gamma P : Type} (O : OMPDS Gamma P) :
    forall s : OMPSym Gamma O.order, 1 <= (ompToAOTPS O).sym.ord s :=
  ompOrdSym_pos Gamma O.order

/-- Helper: substituting `sigma` across `varSeq 1 0 n` vs `encOMPTree w` children. -/
private theorem subst_varSeq_fin_eq {Gamma : Type} {n : Nat} (sigma : Subst (OMPSym Gamma n) OVar)
    (w : Fin n -> List Gamma) (hsig : forall j : Fin n, sigma (OVar.mk (j.1 + 1) 1) = encOMPWordRaw j (w j)) :
    (varSeq (Sigma := OMPSym Gamma n) 1 0 n).map (Term.subst sigma) =
      (finPosList n).map (fun j => encOMPWordRaw j (w j)) := by
  rw [subst_varSeq]; exact (map_finPosList_eq_range n _ _ (fun j hj => by
    rw [Nat.zero_add]; exact (hsig (Fin.mk j hj)).symm)).symm

/-- Helper: pop-RHS evaluation vs `encOMPTree` children when `sigma` matches `rest` and upper stacks. -/
private theorem omp_pop_rhs_subst_eq {Gamma : Type} {n k : Nat} (hk1 : 1 <= k) (hkn : k <= n)
    (w : Fin n -> List Gamma) (rest : List Gamma) (sigma : Subst (OMPSym Gamma n) OVar)
    (hsigK : sigma (OVar.mk k 1) = encOMPWordRaw (Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)) rest)
    (hsigR : forall (off : Nat) (hoff : off < n - k),
      let hj : k + off < n := nat_add_lt_of_lt_sub hoff
      sigma (OVar.mk (k + off + 1) 1) = encOMPWordRaw (Fin.mk (k + off) hj) (w (Fin.mk (k + off) hj))) :
    let hlt : k - 1 < n := sub_one_lt_of_pos_le hk1 hkn
    let kIdx : Fin n := Fin.mk (k - 1) hlt
    Term.subst sigma (Term.app (F := OMPSym Gamma n) .bullet
      ((finPosList (k - 1)).map (fun j => Term.app (.bot (Fin.mk j.1 (Nat.lt_trans j.isLt hlt))) []) ++
        varSeq 1 (k - 1) (n - (k - 1)))) =
    (encOMPTree (fun j => if j.1 < kIdx.1 then [] else if j = kIdx then rest else w j)).term := by
  intro hlt kIdx
  have hkPred : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  dsimp only [encOMPTree]; rw [Term.subst_app, List.map_append, List.map_map]
  refine congrArg (Term.app (OMPSym.bullet (Gamma := Gamma) (n := n))) ?_
  have hmap1 : (finPosList n).map
      (fun j => encOMPWordRaw j (if j.1 < kIdx.1 then [] else if j = kIdx then rest else w j)) =
      (List.range n).map (fun j =>
        if hj : j < n then
          encOMPWordRaw (Fin.mk j hj)
            (if j < k - 1 then [] else if Fin.mk j hj = kIdx then rest else w (Fin.mk j hj))
        else Term.var (OVar.mk 0 0)) :=
    map_finPosList_eq_range n _ _ (fun j hj => by
      dsimp only [kIdx]; simp only [dite_eq_left_of_eq_true (eq_true hj)])
  rw [hmap1, list_range_split_at (Nat.le_of_lt hlt), List.map_append]
  refine congr (congrArg List.append ?_) ?_
  . have hmap2 : (finPosList (k - 1)).map (fun j => Term.subst sigma
        (Term.app (OMPSym.bot (Gamma := Gamma) (n := n) (Fin.mk j.1 (Nat.lt_trans j.isLt hlt))) [])) =
        (List.range (k - 1)).map (fun j =>
          if hj : j < n then
            encOMPWordRaw (Fin.mk j hj)
              (if j < k - 1 then [] else if Fin.mk j hj = kIdx then rest else w (Fin.mk j hj))
          else Term.var (OVar.mk 0 0)) := by
      have h0 : (finPosList (k - 1)).map (fun j => Term.subst sigma
          (Term.app (OMPSym.bot (Gamma := Gamma) (n := n) (Fin.mk j.1 (Nat.lt_trans j.isLt hlt))) [])) =
          (finPosList (k - 1)).map (fun j => encOMPWordRaw (Fin.mk j.1 (Nat.lt_trans j.isLt hlt)) []) :=
        List.map_congr_left (fun j _ => by simp only [Term.subst_app, List.map_nil]; rfl)
      rw [h0]
      exact map_finPosList_eq_range (k - 1) _ _ (fun j hj => by
        have hjN := Nat.lt_trans hj hlt; simp only [dite_eq_left_of_eq_true (eq_true hjN), ite_true, hj])
    exact hmap2
  . rw [subst_varSeq, List.map_map]; refine List.map_congr_left (fun off hoff => ?_)
    rw [List.mem_range] at hoff; dsimp only [Function.comp_def]
    have hlt2 : (k - 1) + off < n := nat_add_lt_of_lt_sub hoff
    simp only [dite_eq_left_of_eq_true (eq_true hlt2)]
    cases off with
    | zero =>
        rw [Nat.add_zero, hkPred, hsigK]
        have hnot : Not (k - 1 < k - 1) := Nat.lt_irrefl _
        simp [hnot, kIdx]
    | succ off' =>
        have hadd : (k - 1) + (off' + 1) = k + off' :=
          calc (k - 1) + (off' + 1) = (k - 1) + (1 + off') := congrArg (fun z => (k - 1) + z) (Nat.add_comm off' 1)
          _ = ((k - 1) + 1) + off' := (Nat.add_assoc (k - 1) 1 off').symm
          _ = k + off' := by rw [hkPred]
        have hhoff : off' < n - k := Nat.lt_sub_of_add_lt (by rw [Nat.add_comm, <- hadd]; exact hlt2)
        have hnot : Not (k - 1 + (off' + 1) < k - 1) := Nat.not_lt_of_ge (Nat.le_add_right _ _)
        have hne : Not (Fin.mk (k - 1 + (off' + 1)) hlt2 = kIdx) :=
          fun he => Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ off')) (congrArg Fin.val he)
        simp only [hnot, ite_false, hne]
        have hs := hsigR off' hhoff
        simp only [hadd]; exact hs

/-- Helper: pop-LHS substitution matches `encOMPTree w` children when `w kIdx = a :: rest`. -/
private theorem omp_pop_lhs_subst_eq {Gamma : Type} {n k : Nat} (hk1 : 1 <= k) (hkn : k <= n)
    (a : Gamma) (w : Fin n -> List Gamma) (rest : List Gamma) (sigma : Subst (OMPSym Gamma n) OVar)
    (hw : w (Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)) = a :: rest)
    (hsigL : forall (j : Nat) (hj : j < k - 1),
      sigma (OVar.mk (j + 1) 1) =
        encOMPWordRaw (Fin.mk j (Nat.lt_trans hj (sub_one_lt_of_pos_le hk1 hkn)))
          (w (Fin.mk j (Nat.lt_trans hj (sub_one_lt_of_pos_le hk1 hkn)))))
    (hsigK : sigma (OVar.mk k 1) = encOMPWordRaw (Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)) rest)
    (hsigR : forall (off : Nat) (hoff : off < n - k),
      let hj : k + off < n := nat_add_lt_of_lt_sub hoff
      sigma (OVar.mk (k + off + 1) 1) = encOMPWordRaw (Fin.mk (k + off) hj) (w (Fin.mk (k + off) hj))) :
    let hlt : k - 1 < n := sub_one_lt_of_pos_le hk1 hkn
    (RuleLHS.deep (OMPSym.bullet (Gamma := Gamma) (n := n))
        (varSeq 1 0 (k - 1)) (.sym a (Fin.mk (k - 1) hlt))
        [Term.var (OVar.mk k 1)] (varSeq 1 k (n - k))).toTerm.subst sigma =
      (encOMPTree w).term := by
  intro hlt
  have hkPred : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  dsimp only [RuleLHS.toTerm, encOMPTree]
  rw [Term.subst_app, List.map_append, List.map_append, List.map_cons, List.map_nil,
    Term.subst_app, List.map_cons, List.map_nil, Term.subst_var]
  refine congrArg (Term.app (OMPSym.bullet (Gamma := Gamma) (n := n))) ?_
  have hmap : (finPosList n).map (fun j => encOMPWordRaw j (w j)) =
      (List.range n).map (fun j =>
        if hj : j < n then encOMPWordRaw (Fin.mk j hj) (w (Fin.mk j hj)) else Term.var (OVar.mk 0 0)) :=
    map_finPosList_eq_range n _ _ (fun j hj => by simp only [dite_eq_left_of_eq_true (eq_true hj)])
  rw [hmap]
  have hsp := list_range_split hlt; rw [hkPred] at hsp
  conv => rhs; rw [hsp, List.map_append, List.map_append, List.map_cons, List.map_nil, List.map_map]
  refine congr (congrArg List.append (congr (congrArg List.append ?_) ?_)) ?_
  . rw [subst_varSeq]; refine List.map_congr_left (fun j hj => ?_)
    rw [List.mem_range] at hj; have hjN := Nat.lt_trans hj hlt; rw [Nat.zero_add, hsigL j hj]; simp [hjN]
  . rw [hsigK]; simp only [dite_eq_left_of_eq_true (eq_true hlt), hw]; rfl
  . rw [subst_varSeq]; refine List.map_congr_left (fun off hoff => ?_)
    rw [List.mem_range] at hoff; have hlt2 := nat_add_lt_of_lt_sub hoff
    rw [hsigR off hoff]; simp [hlt2]

/-- Forward one-step simulation from `OMPStep` to `StepCfg (ompToAOTPS O)`. -/
theorem omp_step_fwd {Gamma P : Type} [DecidableEq Gamma] (O : OMPDS Gamma P) :
    forall (c : OMPConfig Gamma P O.order) (U : List (OMPConfig Gamma P O.order)),
      OMPStep O c U -> StepCfg (ompToAOTPS O) (encOMPCfg O c) (U.map (encOMPCfg O)) := by
  intro c U hstep
  match hstep with
  | Exists.intro rl (And.intro hrl (And.intro hsrc (Exists.intro w' (And.intro hap hU)))) =>
  have hwf := O.rules_wf rl hrl
  let rl' := ompRuleToAOTPS O.order rl hwf
  have hrl' : Membership.mem (ompToAOTPS O).rules rl' :=
    List.mem_map.mpr (Exists.intro (Subtype.mk rl hrl) (And.intro (List.mem_attach _ _) rfl))
  cases hop : rl.op with
  | push k a =>
      have hk1 : 1 <= k := by rw [hop] at hwf; exact hwf.1
      have hkn : k <= O.order := by rw [hop] at hwf; exact hwf.2
      let kIdx : Fin O.order := Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)
      have hrlEq : rl' = ompPushRule O.order k hk1 hkn a rl.src rl.dst := ompRuleToAOTPS_push hop hwf
      have hw' : w' = fun j => if j = kIdx then a :: c.2 j else c.2 j := by
        rw [hop] at hap
        simp only [applyOMPOp, dite_eq_left_of_eq_true (eq_true (And.intro hk1 hkn)), Option.some.injEq] at hap
        exact hap.symm
      let sigma : Subst (OMPSym Gamma O.order) OVar := fun x =>
        if h : x.order - 1 < O.order then
          encOMPWordRaw (Fin.mk (x.order - 1) h) (c.2 (Fin.mk (x.order - 1) h))
        else Term.var x
      have hgs : GroundSubstOn (ompToAOTPS O).sym rl'.lhs.toTerm.hasVar sigma := by
        intro x hx; rw [hrlEq] at hx
        dsimp only [ompPushRule, RuleLHS.toTerm, Term.hasVar] at hx
        rw [Term.varList_app, varSeq_varList, List.mem_map] at hx
        match hx with
        | Exists.intro off (And.intro hoff he) =>
            rw [List.mem_range] at hoff; subst he; rw [Nat.zero_add]
            dsimp only [sigma]; rw [Nat.add_sub_cancel]; simp only [dite_eq_left_of_eq_true (eq_true hoff)]
            exact And.intro (encOMPWordRaw_wellArity _ _)
              (And.intro (encOMPWordRaw_order _ _) (encOMPWordRaw_ground _ _))
      have hterm : (encOMPTree c.2).term = rl'.lhs.toTerm.subst sigma := by
        rw [hrlEq]; dsimp only [encOMPTree, ompPushRule, RuleLHS.toTerm]; rw [Term.subst_app]
        have hsv := subst_varSeq_fin_eq sigma c.2 (fun j => by
          dsimp only [sigma]; rw [Nat.add_sub_cancel]; simp [j.isLt])
        exact congrArg (Term.app (OMPSym.bullet (Gamma := Gamma) (n := O.order))) hsv.symm
      have huTerm : (encOMPTree w').term = rl'.rhs.subst sigma := by
        rw [hrlEq, hw']; dsimp only [encOMPTree, ompPushRule]; rw [Term.subst_app, List.map_map]
        refine congrArg (Term.app (OMPSym.bullet (Gamma := Gamma) (n := O.order)))
          (List.map_congr_left (fun j _ => ?_))
        dsimp only [Function.comp_def]
        cases hj : (j == kIdx) with
        | true =>
            simp only [eq_self, ite_true]
            rw [beq_iff_eq.mp hj]
            simp only [eq_self, ite_true, Term.subst_app, List.map_cons, List.map_nil, Term.subst_var]
            dsimp only [sigma, encOMPWordRaw]; rw [Nat.add_sub_cancel]
            simp only [dite_eq_left_of_eq_true (eq_true kIdx.isLt)]
            rfl
        | false =>
            have hne : Not (j = kIdx) := fun he => by rw [he, beq_self_eq_true] at hj; cases hj
            simp only [Bool.false_eq_true, ite_false, Term.subst_var, hne]
            dsimp only [sigma]; rw [Nat.add_sub_cancel]; simp [j.isLt]
      exact Exists.intro rl' (And.intro hrl' (And.intro (by rw [hrlEq]; exact hsrc)
        (Exists.intro sigma (And.intro hgs (And.intro hterm (Exists.intro (encOMPTree w')
          (And.intro huTerm (by
            rw [hU, hrlEq]
            change List.map (encOMPCfg O) (List.map (fun q => (q, w')) rl.dst) =
              List.map (fun q => (q, encOMPTree w')) rl.dst
            rw [List.map_map]; rfl))))))))
  | pop k a =>
      have hk1 : 1 <= k := by rw [hop] at hwf; exact hwf.1
      have hkn : k <= O.order := by rw [hop] at hwf; exact hwf.2
      have hlt : k - 1 < O.order := sub_one_lt_of_pos_le hk1 hkn
      let kIdx : Fin O.order := Fin.mk (k - 1) hlt
      have hrlEq : rl' = ompPopRule O.order k hk1 hkn a rl.src rl.dst := ompRuleToAOTPS_pop hop hwf
      rw [hop] at hap; simp only [applyOMPOp, dite_eq_left_of_eq_true (eq_true (And.intro hk1 hkn))] at hap
      change (match c.2 kIdx with | a' :: rest => if a' == a then some _ else none | [] => none) = some w' at hap
      cases hw : c.2 kIdx with
      | nil => simp only [hw] at hap; cases hap
      | cons a' rest =>
          simp only [hw] at hap; cases ha' : (a' == a) with
          | false => simp only [ha', Bool.false_eq_true, ite_false] at hap; cases hap
          | true =>
              simp only [ha', ite_true, Option.some.injEq] at hap
              have haEq : a' = a := beq_iff_eq.mp ha'; subst a'; subst w'
              let sigma : Subst (OMPSym Gamma O.order) OVar := fun x =>
                if h : x.order - 1 < O.order then
                  if x.order == k then encOMPWordRaw (Fin.mk (x.order - 1) h) rest
                  else encOMPWordRaw (Fin.mk (x.order - 1) h) (c.2 (Fin.mk (x.order - 1) h))
                else Term.var x
              have hgs : GroundSubstOn (ompToAOTPS O).sym rl'.lhs.toTerm.hasVar sigma := by
                intro x hx
                have hwf' := (ompRuleToAOTPS_wf_and_lin O.order rl hwf).1
                have hle := hwf'.2.2.2.2.1 x hx
                have hpos : 1 <= x.order := by
                  rw [hrlEq] at hx; dsimp only [ompPopRule, RuleLHS.toTerm, Term.hasVar] at hx
                  simp only [Term.varList_app, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                    List.append_nil, Term.varList_var, varSeq_varList, List.mem_append, List.mem_cons,
                    List.mem_map, List.mem_range] at hx
                  cases hx with
                  | inl hl =>
                      cases hl with
                      | inl hll =>
                          match hll with
                          | Exists.intro _ (And.intro _ he) => subst he; exact Nat.succ_le_succ (Nat.zero_le _)
                      | inr hmid =>
                          cases hmid with
                          | inl he => rw [he]; exact hk1
                          | inr hno => cases hno
                  | inr hr =>
                      match hr with
                      | Exists.intro _ (And.intro _ he) => subst he; exact Nat.succ_le_succ (Nat.zero_le _)
                have hsub := sub_one_lt_of_pos_le hpos hle
                dsimp only [sigma]; simp only [dite_eq_left_of_eq_true (eq_true hsub)]
                cases (x.order == k) <;>
                  (simp only [Bool.false_eq_true, eq_self, ite_true, ite_false]
                   refine And.intro (encOMPWordRaw_wellArity _ _)
                     (And.intro ?_ (encOMPWordRaw_ground _ _)))
                . change termOrder (ompOrdSym Gamma O.order)
                      (encOMPWordRaw (Fin.mk (x.order - 1) hsub) (c.2 (Fin.mk (x.order - 1) hsub))) = x.order
                  rw [encOMPWordRaw_order]; exact Nat.sub_add_cancel hpos
                . change termOrder (ompOrdSym Gamma O.order)
                      (encOMPWordRaw (Fin.mk (x.order - 1) hsub) rest) = x.order
                  rw [encOMPWordRaw_order]; exact Nat.sub_add_cancel hpos
              have hterm : (encOMPTree c.2).term = rl'.lhs.toTerm.subst sigma := by
                rw [hrlEq]; dsimp only [ompPopRule]
                exact (omp_pop_lhs_subst_eq hk1 hkn a c.2 rest sigma hw
                  (fun j hj => by
                    have hjN := Nat.lt_trans hj hlt
                    have hne : (j + 1 == k) = false := beq_false_of_ne (fun h => by
                      have hkPred : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
                      rw [<- hkPred] at h; exact Nat.ne_of_lt hj (Nat.succ.inj h))
                    dsimp only [sigma]; rw [Nat.add_sub_cancel]; simp [hjN, hne])
                  (by dsimp only [sigma]; simp [hlt])
                  (fun off hoff => by
                    have hj := nat_add_lt_of_lt_sub hoff
                    have hne : (k + off + 1 == k) = false :=
                      beq_false_of_ne (Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_add_right k off)))
                    dsimp only [sigma]; rw [Nat.add_sub_cancel]; simp [hj, hne])).symm
              let wNew : Fin O.order -> List Gamma :=
                fun j => if j.1 < kIdx.1 then [] else if j = kIdx then rest else c.2 j
              have huTerm : (encOMPTree wNew).term = rl'.rhs.subst sigma := by
                rw [hrlEq]; dsimp only [ompPopRule]
                exact (omp_pop_rhs_subst_eq hk1 hkn c.2 rest sigma
                  (by dsimp only [sigma]; simp [hlt])
                  (fun off hoff => by
                    have hj := nat_add_lt_of_lt_sub hoff
                    have hne : (k + off + 1 == k) = false :=
                      beq_false_of_ne (Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_add_right k off)))
                    dsimp only [sigma]; rw [Nat.add_sub_cancel]; simp [hj, hne])).symm
              exact Exists.intro rl' (And.intro hrl' (And.intro (by rw [hrlEq]; exact hsrc)
                (Exists.intro sigma (And.intro hgs (And.intro hterm (Exists.intro (encOMPTree wNew)
                  (And.intro huTerm (by
                    rw [hU, hrlEq]
                    change List.map (encOMPCfg O) (List.map (fun q => (q, wNew)) rl.dst) =
                      List.map (fun q => (q, encOMPTree wNew)) rl.dst
                    rw [List.map_map]; rfl))))))))

/-- Backward one-step simulation from `StepCfg (ompToAOTPS O)` back to `OMPStep`. -/
theorem omp_step_bwd {Gamma P : Type} [DecidableEq Gamma] (O : OMPDS Gamma P) :
    forall (c : OMPConfig Gamma P O.order) (U' : List (AOTPSConfig (ompToAOTPS O).sym P)),
      StepCfg (ompToAOTPS O) (encOMPCfg O c) U' ->
      Exists (fun U => OMPStep O c U /\ U' = U.map (encOMPCfg O)) := by
  intro c U' hstep
  match hstep with
  | Exists.intro rl' (And.intro hrl' (And.intro hsrc' (Exists.intro sigma (And.intro _
      (And.intro hterm (Exists.intro u' (And.intro huTerm hU'))))))) =>
  match List.mem_map.mp hrl' with
  | Exists.intro pr (And.intro _ hrlEq) =>
      let rl := pr.1; have hrl := pr.2; have hwf := O.rules_wf rl hrl
      rw [<- hrlEq] at hsrc' hterm huTerm hU'
      cases hop : rl.op with
      | push k a =>
          have hk1 : 1 <= k := by rw [hop] at hwf; exact hwf.1
          have hkn : k <= O.order := by rw [hop] at hwf; exact hwf.2
          let kIdx : Fin O.order := Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)
          rw [ompRuleToAOTPS_push hop hwf] at hsrc' hterm huTerm hU'
          dsimp only [ompPushRule, encOMPCfg, encOMPTree, RuleLHS.toTerm] at hsrc' hterm huTerm hU'
          rw [Term.subst_app] at hterm; injection hterm with _ hch
          have hvar := map_finPosList_eq_range O.order (fun m => sigma (OVar.mk (m.1 + 1) 1))
            (fun j => sigma (OVar.mk (0 + j + 1) 1)) (fun j _ => by dsimp only; rw [Nat.zero_add])
          rw [subst_varSeq, <- hvar] at hch
          have hsig : forall j : Fin O.order, sigma (OVar.mk (j.1 + 1) 1) = encOMPWordRaw j (c.2 j) :=
            fun j => (map_eq_map_mem hch j (mem_finPosList j)).symm
          let w' : Fin O.order -> List Gamma := fun j => if j = kIdx then a :: c.2 j else c.2 j
          have huEq : u' = encOMPTree w' := by
            apply GTree.ext; rw [huTerm]; dsimp only [encOMPTree, w']; rw [Term.subst_app, List.map_map]
            refine congrArg (Term.app (OMPSym.bullet (Gamma := Gamma) (n := O.order)))
              (List.map_congr_left (fun j _ => ?_))
            dsimp only [Function.comp_def]
            cases hj : (j == kIdx) with
            | true =>
                rw [beq_iff_eq.mp hj]
                simp only [ite_true, Term.subst_app, List.map_cons, List.map_nil, Term.subst_var, hsig]
                rfl
            | false =>
                have hne : Not (j = kIdx) := fun he => by rw [he, beq_self_eq_true] at hj; cases hj
                simp only [Bool.false_eq_true, ite_false, Term.subst_var, hne, hsig]
          have hap : applyOMPOp rl.op c.2 = some w' := by rw [hop]; simp [applyOMPOp, hk1, hkn, w', kIdx]
          exact Exists.intro (rl.dst.map (fun q => (q, w')))
            (And.intro (Exists.intro rl (And.intro hrl (And.intro hsrc' (Exists.intro w' (And.intro hap rfl))))) (by
              rw [hU', huEq]
              change List.map (fun q => (q, encOMPTree w')) rl.dst =
                List.map (encOMPCfg O) (List.map (fun q => (q, w')) rl.dst)
              rw [List.map_map]; rfl))
      | pop k a =>
          have hk1 : 1 <= k := by rw [hop] at hwf; exact hwf.1
          have hkn : k <= O.order := by rw [hop] at hwf; exact hwf.2
          have hlt : k - 1 < O.order := sub_one_lt_of_pos_le hk1 hkn
          let kIdx : Fin O.order := Fin.mk (k - 1) hlt
          have hkPred : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
          rw [ompRuleToAOTPS_pop hop hwf] at hsrc' hterm huTerm hU'
          dsimp only [ompPopRule, encOMPCfg, encOMPTree, RuleLHS.toTerm] at hsrc' hterm huTerm hU'
          rw [Term.subst_app, List.map_append, List.map_append, List.map_cons, List.map_nil,
            Term.subst_app, List.map_cons, List.map_nil, Term.subst_var] at hterm
          injection hterm with _ hch
          have hlenL :
              ((varSeq (Sigma := OMPSym Gamma O.order) 1 0 (k - 1)).map (Term.subst sigma)).length = k - 1 := by
            rw [list_map_length, varSeq_length]
          have hgetEnc : forall (j : Nat) (hj : j < O.order),
              ((finPosList O.order).map (fun m => encOMPWordRaw m (c.2 m)))[j]? =
              some (encOMPWordRaw (Fin.mk j hj) (c.2 (Fin.mk j hj))) := by
            intro j hj
            have hmap : (finPosList O.order).map (fun m => encOMPWordRaw m (c.2 m)) =
                (List.range O.order).map (fun i =>
                  if hi : i < O.order then encOMPWordRaw (Fin.mk i hi) (c.2 (Fin.mk i hi))
                  else Term.var (OVar.mk 0 0)) :=
              map_finPosList_eq_range O.order _ _ (fun i hi => by simp only [dite_eq_left_of_eq_true (eq_true hi)])
            rw [hmap, List.getElem?_map, List.getElem?_range hj]; simp [hj]
          have hchIdx := congrArg (fun l => l[k - 1]?) hch
          rw [hgetEnc (k - 1) hlt, List.append_assoc, List.getElem?_append_right (by rw [hlenL]; exact Nat.le_refl _),
            hlenL, Nat.sub_self] at hchIdx
          have hmid : Term.app (.sym a kIdx) [sigma (OVar.mk k 1)] = encOMPWordRaw kIdx (c.2 kIdx) :=
            (Option.some.inj hchIdx).symm
          cases hw : c.2 kIdx with
          | nil => rw [hw] at hmid; cases hmid
          | cons b rest =>
              rw [hw] at hmid; dsimp only [encOMPWordRaw] at hmid
              injection hmid with hsym hsub
              have hbEq : b = a := by cases hsym; rfl
              have hsigK : sigma (OVar.mk k 1) = encOMPWordRaw kIdx rest := (List.cons.inj hsub).1
              have hsigR : forall (off : Nat) (hoff : off < O.order - k),
                  let hj : k + off < O.order := nat_add_lt_of_lt_sub hoff
                  sigma (OVar.mk (k + off + 1) 1) =
                    encOMPWordRaw (Fin.mk (k + off) hj) (c.2 (Fin.mk (k + off) hj)) := by
                intro off hoff
                have hj := nat_add_lt_of_lt_sub hoff
                have hidx := congrArg (fun l => l[k + off]?) hch
                have hpreLen : ((varSeq (Sigma := OMPSym Gamma O.order) 1 0 (k - 1)).map (Term.subst sigma) ++
                    [Term.app (.sym a kIdx) [sigma (OVar.mk k 1)]]).length = k := by
                  rw [List.length_append, hlenL, List.length_singleton]; exact hkPred
                rw [hgetEnc (k + off) hj, List.getElem?_append_right (by rw [hpreLen]; exact Nat.le_add_right k off),
                  hpreLen, Nat.add_sub_cancel_left, subst_varSeq, List.getElem?_map, List.getElem?_range hoff] at hidx
                exact (Option.some.inj hidx).symm
              let w' : Fin O.order -> List Gamma :=
                fun j => if j.1 < kIdx.1 then [] else if j = kIdx then rest else c.2 j
              have huEq : u' = encOMPTree w' := by
                apply GTree.ext; rw [huTerm]
                exact omp_pop_rhs_subst_eq hk1 hkn c.2 rest sigma hsigK hsigR
              have hap : applyOMPOp rl.op c.2 = some w' := by
                rw [hop]; simp only [applyOMPOp, dite_eq_left_of_eq_true (eq_true (And.intro hk1 hkn))]
                change (match c.2 kIdx with | a' :: rest => if a' == a then some _ else none | [] => none) = some w'
                rw [hw]; simp [hbEq, w', kIdx]
              exact Exists.intro (rl.dst.map (fun q => (q, w')))
                (And.intro (Exists.intro rl (And.intro hrl (And.intro hsrc' (Exists.intro w' (And.intro hap rfl))))) (by
                  rw [hU', huEq]
                  change List.map (fun q => (q, encOMPTree w')) rl.dst =
                    List.map (encOMPCfg O) (List.map (fun q => (q, w')) rl.dst)
                  rw [List.map_map]; rfl))

/-- Exact backward reachability equivalence between `OMPDS O` and `ompToAOTPS O` (`Section 4.1`). -/
theorem omp_preStar_iff {Gamma P : Type} [DecidableEq Gamma] (O : OMPDS Gamma P)
    (target : OMPConfig Gamma P O.order -> Prop) (c : OMPConfig Gamma P O.order) :
    PreStar (ompToAOTPS O)
      (fun c' => Exists (fun d : OMPConfig Gamma P O.order => c' = encOMPCfg O d /\ target d))
      (encOMPCfg O c) <->
    OMPPreStar O target c := by
  have h1 := gen_preStar_sim_iff (OMPStep O) (ompToAOTPS O) (fun _ => True) (encOMPCfg O)
    (fun _ _ _ _ _ _ => trivial)
    (fun c1 c2 _ _ heq => by
      cases c1; cases c2; unfold encOMPCfg at heq; injection heq with hf hs; exact Prod.ext hf (encOMPTree_inj hs))
    (fun d U _ hs => omp_step_fwd O d U hs)
    (fun d U' _ hs => omp_step_bwd O d U' hs)
    target c trivial
  have hpred : (fun c' : AOTPSConfig (ompToAOTPS O).sym P => Exists (fun d : OMPConfig Gamma P O.order =>
      True /\ c' = encOMPCfg O d /\ target d)) =
      (fun c' : AOTPSConfig (ompToAOTPS O).sym P => Exists (fun d : OMPConfig Gamma P O.order =>
      c' = encOMPCfg O d /\ target d)) := by
    funext c'; apply propext; constructor
    . intro h
      match h with
      | Exists.intro d (And.intro _ (And.intro he ht)) => exact Exists.intro d (And.intro he ht)
    . intro h
      match h with
      | Exists.intro d (And.intro he ht) => exact Exists.intro d (And.intro trivial (And.intro he ht))
  rw [hpred] at h1; exact h1

/-- Non-deterministic control-state target automaton for `OMPDS` (`Sum P (Fin O.order)`). -/
def ompCtrlAut {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P]
    (O : OMPDS Gamma P) (T : List P) :
    AltTreeAutomaton (ompToAOTPS O).sym (Sum P (Fin O.order)) where
  stateOrd := fun q => match q with | .inl _ => 1 | .inr k => k.1 + 1
  trans :=
    T.map (fun p => { state := .inl p, sym := .bullet, children := (finPosList O.order).map (fun k => [.inr k]) }) ++
    (finPosList O.order).map (fun k => { state := .inr k, sym := .bot k, children := [] }) ++
    (FinAlpha.univ : List Gamma).flatMap (fun a =>
      (finPosList O.order).map (fun k => { state := .inr k, sym := .sym a k, children := [[.inr k]] }))
  trans_arity := fun tr htr => by
    cases List.mem_append.mp htr with
    | inl h12 => cases List.mem_append.mp h12 with
      | inl h1 =>
          match List.mem_map.mp h1 with
          | Exists.intro _ (And.intro _ heq) =>
              subst heq; dsimp only; rw [list_map_length, finPosList_length]; rfl
      | inr h2 =>
          match List.mem_map.mp h2 with
          | Exists.intro _ (And.intro _ heq) => subst heq; rfl
    | inr h3 =>
        match List.mem_flatMap.mp h3 with
        | Exists.intro _ (And.intro _ hm) =>
            match List.mem_map.mp hm with
            | Exists.intro _ (And.intro _ heq) => subst heq; rfl
  trans_ordered := fun tr htr => by
    cases List.mem_append.mp htr with
    | inl h12 => cases List.mem_append.mp h12 with
      | inl h1 =>
          match List.mem_map.mp h1 with
          | Exists.intro _ (And.intro _ heq) => subst heq; rfl
      | inr h2 =>
          match List.mem_map.mp h2 with
          | Exists.intro _ (And.intro _ heq) => subst heq; rfl
    | inr h3 =>
        match List.mem_flatMap.mp h3 with
        | Exists.intro _ (And.intro _ hm) =>
            match List.mem_map.mp hm with
            | Exists.intro _ (And.intro _ heq) => subst heq; rfl

/-- `ompCtrlAut O T` is non-deterministic (`IsNonDetAut`). -/
theorem ompCtrlAut_isNonDetAut {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P]
    (O : OMPDS Gamma P) (T : List P) : IsNonDetAut (ompCtrlAut O T) := by
  intro tr htr cs hcs
  cases List.mem_append.mp htr with
  | inl h12 => cases List.mem_append.mp h12 with
    | inl h1 =>
        match List.mem_map.mp h1 with
        | Exists.intro _ (And.intro _ heq) =>
            subst heq; dsimp only at hcs
            match List.mem_map.mp hcs with
            | Exists.intro _ (And.intro _ hcsEq) => rw [<- hcsEq]; exact Nat.le_refl 1
    | inr h2 =>
        match List.mem_map.mp h2 with
        | Exists.intro _ (And.intro _ heq) => subst heq; cases hcs
  | inr h3 =>
      match List.mem_flatMap.mp h3 with
      | Exists.intro _ (And.intro _ hm) =>
          match List.mem_map.mp hm with
          | Exists.intro _ (And.intro _ heq) =>
              subst heq; dsimp only at hcs; rw [List.mem_singleton.mp hcs]; exact Nat.le_refl 1

/-- `ompCtrlAut O T` satisfies `SaturationReady (ompToAOTPS O) (ompCtrlAut O T) Sum.inl T`. -/
theorem ompCtrlAut_ready {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P]
    (O : OMPDS Gamma P) (T : List P) :
    SaturationReady (ompToAOTPS O) (ompCtrlAut O T) Sum.inl T where
  embed_inj := fun h => Sum.inl.inj h
  no_incoming_to_P := fun tr htr cs hcs p hmem => by
    cases List.mem_append.mp htr with
    | inl h12 => cases List.mem_append.mp h12 with
      | inl h1 =>
          match List.mem_map.mp h1 with
          | Exists.intro _ (And.intro _ heq) =>
              subst heq; dsimp only at hcs
              match List.mem_map.mp hcs with
              | Exists.intro _ (And.intro _ hcsEq) => rw [<- hcsEq, List.mem_singleton] at hmem; cases hmem
      | inr h2 =>
          match List.mem_map.mp h2 with
          | Exists.intro _ (And.intro _ heq) => subst heq; cases hcs
    | inr h3 =>
        match List.mem_flatMap.mp h3 with
        | Exists.intro _ (And.intro _ hm) =>
            match List.mem_map.mp hm with
            | Exists.intro _ (And.intro _ heq) =>
                subst heq; dsimp only at hcs; rw [List.mem_singleton.mp hcs, List.mem_singleton] at hmem; cases hmem
  out_only_in_Ps := fun tr htr p hst => by
    cases List.mem_append.mp htr with
    | inl h12 => cases List.mem_append.mp h12 with
      | inl h1 =>
          match List.mem_map.mp h1 with
          | Exists.intro q (And.intro hq heq) => subst heq; dsimp only at hst; rw [<- Sum.inl.inj hst]; exact hq
      | inr h2 =>
          match List.mem_map.mp h2 with
          | Exists.intro _ (And.intro _ heq) => subst heq; cases hst
    | inr h3 =>
        match List.mem_flatMap.mp h3 with
        | Exists.intro _ (And.intro _ hm) =>
            match List.mem_map.mp hm with
            | Exists.intro _ (And.intro _ heq) => subst heq; cases hst
  rule_ord_match := fun rl hrl => by
    match List.mem_map.mp hrl with
    | Exists.intro pr (And.intro _ heq) =>
        subst heq; cases hop : pr.1.op with
        | push _ _ => rw [ompRuleToAOTPS_push hop]; rfl
        | pop _ _ => rw [ompRuleToAOTPS_pop hop]; rfl

/-- `ompCtrlAut` recognizes `encOMPTree w` from `[.inl p]` if and only if `p in T`. -/
theorem ompCtrlAut_lang_enc_iff {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P]
    (O : OMPDS Gamma P) (T : List P) (p : P) (w : Fin O.order -> List Gamma) :
    LangState (ompCtrlAut O T) [.inl p] (encOMPTree w) <-> Membership.mem T p := by
  have hword : forall (k : Fin O.order) (wd : List Gamma),
      HasRun (ompCtrlAut O T) [.inr k] (encOMPWordRaw k wd) := by
    intro k wd; induction wd with
    | nil =>
        refine Exists.intro (.node [.inr k] []) (And.intro rfl ?_)
        dsimp only [encOMPWordRaw]; rw [validRunTree_app_iff]
        have htr : Membership.mem (ompCtrlAut O T).trans { state := .inr k, sym := .bot k, children := [] } :=
          List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr (Exists.intro k (And.intro (mem_finPosList k) rfl))))
        exact And.intro rfl (And.intro rfl (And.intro (setStep_singleton _ htr) ListRel.nil))
    | cons a rest ih =>
        match ih with
        | Exists.intro rt (And.intro hrtRoot hrtVal) =>
            refine Exists.intro (.node [.inr k] [rt]) (And.intro rfl ?_)
            dsimp only [encOMPWordRaw]; rw [validRunTree_app_iff]
            have htr : Membership.mem (ompCtrlAut O T).trans
                { state := .inr k, sym := .sym a k, children := [[.inr k]] } :=
              List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a)
                (List.mem_map.mpr (Exists.intro k (And.intro (mem_finPosList k) rfl))))))
            refine And.intro rfl (And.intro rfl (And.intro ?_ (ListRel.cons hrtVal ListRel.nil)))
            rw [List.map_cons, List.map_nil, hrtRoot]; exact setStep_singleton _ htr
  constructor
  . intro h
    match h with
    | Exists.intro rt (And.intro hroot hval) =>
        cases rt with
    | leaf _ => dsimp only [encOMPTree] at hval; cases hval
    | node S rs =>
        dsimp only [encOMPTree] at hval
        match (validRunTree_app_iff _ S rs _ _).mp hval with
        | And.intro _ (And.intro _ (And.intro (And.intro _ (Exists.intro _ (And.intro hrel _))) _)) =>
            have hpS : Membership.mem S (.inl p) := by
              dsimp only [RunTree.root] at hroot; rw [hroot]; exact List.mem_cons_self ..
            match listRel_mem_left hrel hpS with
            | Exists.intro tr (And.intro _ (And.intro htrA (And.intro hst _))) =>
                cases List.mem_append.mp htrA with
                | inl h12 => cases List.mem_append.mp h12 with
                  | inl h1 =>
                      match List.mem_map.mp h1 with
                      | Exists.intro q (And.intro hq heq) =>
                          subst heq; dsimp only at hst; rw [<- Sum.inl.inj hst]; exact hq
                  | inr h2 =>
                      match List.mem_map.mp h2 with
                      | Exists.intro _ (And.intro _ heq) => subst heq; cases hst
                | inr h3 =>
                    match List.mem_flatMap.mp h3 with
                    | Exists.intro _ (And.intro _ hm) =>
                        match List.mem_map.mp hm with
                        | Exists.intro _ (And.intro _ heq) => subst heq; cases hst
  . intro hpT
    let tr : ATATrans (OMPSym Gamma O.order) (Sum P (Fin O.order)) :=
      { state := .inl p, sym := .bullet, children := (finPosList O.order).map (fun k => [.inr k]) }
    have htrIn : Membership.mem (ompCtrlAut O T).trans tr :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr (Exists.intro p (And.intro hpT rfl))))
    let ts := (finPosList O.order).map (fun k => encOMPWordRaw k (w k))
    have hclen : tr.children.length = ts.length := by dsimp only [tr, ts]; rw [list_map_length, list_map_length]
    have hzip : forall pr, Membership.mem (tr.children.zip ts) pr -> HasRun (ompCtrlAut O T) pr.1 pr.2 := by
      intro pr hpr
      have hgen : forall ks : List (Fin O.order), forall x, Membership.mem
          ((ks.map (fun k => ([.inr k] : List (Sum P (Fin O.order))))).zip
            (ks.map (fun k => encOMPWordRaw k (w k)))) x ->
          HasRun (ompCtrlAut O T) x.1 x.2 := by
        intro ks x hx; induction ks with
        | nil => cases hx
        | cons k ks ih =>
            simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
            cases hx with | inl h => subst h; exact hword k _ | inr h => exact ih h
      exact hgen (finPosList O.order) pr hpr
    match build_child_runTrees (ompCtrlAut O T) tr.children ts hclen hzip with
    | Exists.intro rs (And.intro hrsMap hrsVal) =>
        dsimp only [LangState, encOMPTree]
        refine Exists.intro (.node [.inl p] rs) (And.intro rfl ?_); rw [validRunTree_app_iff]
        have hrl : rs.length = ts.length := by rw [<- list_map_length RunTree.root rs, hrsMap]; exact hclen
        refine And.intro (by rw [list_map_length, finPosList_length]; rfl) (And.intro hrl (And.intro ?_ hrsVal))
        rw [hrsMap]; exact setStep_singleton (ompCtrlAut O T) htrIn

/-- `satMaxOrd` for `ompToAOTPS O` and `ompCtrlAut O T` equals `O.order`. -/
private theorem omp_satMaxOrd_eq {Gamma P : Type} [FinAlpha Gamma] [FinAlpha P] [DecidableEq P]
    (O : OMPDS Gamma P) (T : List P) :
    satMaxOrd (ompToAOTPS O) (ompCtrlAut O T) = O.order := by
  unfold satMaxOrd
  have hle : ((FinAlpha.univ : List (Sum P (Fin O.order))).foldl
      (fun acc q => Nat.max acc ((ompCtrlAut O T).stateOrd q)) 0) <= O.order := by
    have hgen : forall (xs : List (Sum P (Fin O.order))) (acc : Nat), acc <= O.order ->
        xs.foldl (fun a q => Nat.max a ((ompCtrlAut O T).stateOrd q)) acc <= O.order := by
      intro xs; induction xs with
      | nil => intro acc h; exact h
      | cons x xs ih =>
          intro acc h; refine ih _ (Nat.max_le.mpr (And.intro h ?_))
          cases x with | inl _ => exact O.order_pos | inr k => exact Nat.succ_le_of_lt k.isLt
    exact hgen _ 0 (Nat.zero_le _)
  exact Nat.max_eq_left hle

/-- Helper: `OrderPositive (ompToAOTPS O) (ompCtrlAut O T)`. -/
private theorem omp_orderPositive {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P]
    (O : OMPDS Gamma P) (T : List P) : OrderPositive (ompToAOTPS O) (ompCtrlAut O T) :=
  And.intro (ompToAOTPS_sym_pos O) (fun q => by
    cases q with | inl _ => exact Nat.le_refl 1 | inr k => exact Nat.succ_le_succ (Nat.zero_le k.1))

/-- Helper: exact control-state saturation reachability equivalence for `ompToAOTPS O`. -/
private theorem omp_ctrl_sat_iff {Gamma P : Type} [FinAlpha Gamma] [FinAlpha P]
    [DecidableEq Gamma] [DecidableEq P]
    (O : OMPDS Gamma P) (T : List P) (p : P) (w : Fin O.order -> List Gamma) :
    LangState (satAutB (ompToAOTPS O) (ompCtrlAut O T) Sum.inl (ompCtrlAut_ready O T).rule_ord_match)
      [origSat (ompToAOTPS O) (ompCtrlAut O T) (.inl p)] (encOMPTree w) <->
    OMPPreStar O (fun c => Membership.mem T c.1) (p, w) := by
  have hsat := lem2_saturation_correct (ompCtrlAut_ready O T) p (encOMPTree w)
  have hcongr := aotps_preStar_target_congr (ompToAOTPS O)
    (fun c' => Exists (fun d : OMPConfig Gamma P O.order => c' = encOMPCfg O d))
    (LangConfig (ompCtrlAut O T) Sum.inl T)
    (fun c' => Exists (fun d : OMPConfig Gamma P O.order => c' = encOMPCfg O d /\ Membership.mem T d.1))
    (fun c' U' hd hst u' hu' => by
      match hd with
      | Exists.intro d heq =>
          rw [heq] at hst
          match omp_step_bwd O d U' hst with
          | Exists.intro U (And.intro _ hUeq) =>
              rw [hUeq] at hu'
              match List.mem_map.mp hu' with
              | Exists.intro u (And.intro _ hue) => exact Exists.intro u hue.symm)
    (fun c' hd => by
      match hd with
      | Exists.intro d heq =>
          subst heq; constructor
          . intro hlc; exact Exists.intro d (And.intro rfl ((ompCtrlAut_lang_enc_iff O T d.1 d.2).mp hlc.2))
          . intro hex; match hex with
            | Exists.intro d' (And.intro hd' ht') =>
                unfold encOMPCfg at hd'; injection hd' with hf _
                have htD : Membership.mem T d.1 := by rw [hf]; exact ht'
                exact And.intro htD ((ompCtrlAut_lang_enc_iff O T d.1 d.2).mpr htD))
    (encOMPCfg O (p, w)) (Exists.intro (p, w) rfl)
  exact hsat.trans (hcongr.trans (omp_preStar_iff O (fun c => Membership.mem T c.1) (p, w)))

/-- Theorem 3 / Theorem 9 (`OMPDS` `n`-EXPTIME upper bound): alternating ordered multi-pushdown
    reachability reduces to order-`n` AOTPS saturation with `(n - 1)`-fold exponential states
    and `n`-fold exponential transitions (`Section 4.1`). -/
theorem omp_n_exptime_thm3 {Gamma P : Type} [FinAlpha Gamma] [FinAlpha P]
    [DecidableEq Gamma] [DecidableEq P]
    (O : OMPDS Gamma P) (T : List P) :
    let sys := ompToAOTPS O
    let A := ompCtrlAut O T
    let B := satAutB sys A Sum.inl (ompCtrlAut_ready O T).rule_ord_match
    (forall (p : P) (w : Fin O.order -> List Gamma),
      LangState B [origSat sys A (.inl p)] (encOMPTree w) <->
      OMPPreStar O (fun c => Membership.mem T c.1) (p, w)) /\
    (satStateAllList sys A).length <= nexp (O.order - 1) (thm3Seed sys A) + 1 /\
    B.trans.length <=
      (satAut0 sys A).trans.length +
        nexp O.order (thm3Seed sys A + (FinAlpha.univ : List (OMPSym Gamma O.order)).length +
          maxSymbolRank sys + 4) := by
  intro sys A B
  have hmax := omp_satMaxOrd_eq O T; have hpos := omp_orderPositive O T
  have hn : 1 <= satMaxOrd sys A := by rw [hmax]; exact O.order_pos
  have hs := thm3_satState_tower_bound sys A hpos hn
  have ht := thm3_satAutB_trans_tower_bound sys A Sum.inl (ompCtrlAut_ready O T).rule_ord_match hpos hn
  rw [hmax] at hs ht
  exact And.intro (omp_ctrl_sat_iff O T) (And.intro hs ht)

/-- Theorem 5 / Theorem 9 (non-deterministic `OMPDS` `2`-EXPTIME upper bound): when `O.IsNonDet`,
    `ompToAOTPS O` is linear and non-deterministic, preserving `IsNonDetAut` and confining
    saturation to the doubly-exponential state/transition bounds (`Section 4.1`). -/
theorem omp_nondet_2exptime_thm5 {Gamma P : Type} [FinAlpha Gamma] [FinAlpha P]
    [DecidableEq Gamma] [DecidableEq P]
    (O : OMPDS Gamma P) (hnd : O.IsNonDet) (T : List P) :
    let sys := ompToAOTPS O
    let A := ompCtrlAut O T
    let B := satAutB sys A Sum.inl (ompCtrlAut_ready O T).rule_ord_match
    (forall (p : P) (w : Fin O.order -> List Gamma),
      LangState B [origSat sys A (.inl p)] (encOMPTree w) <->
      OMPPreStar O (fun c => Membership.mem T c.1) (p, w)) /\
    IsNonDetAut B /\
    (linRawUniv sys A).length <=
      (layerBaseCount sys A + sys.rules.length + 1 + sys.rules.length + 2) ^
        ((maxSymbolRank sys - 1 + 2) ^ O.order) /\
    (listDedup B.trans).length <=
      (linRawUniv sys A).length * (FinAlpha.univ : List (OMPSym Gamma O.order)).length *
        ((linRawUniv sys A).length + 1) ^ maxSymbolRank sys := by
  intro sys A B
  have hmax := omp_satMaxOrd_eq O T; have hndS := ompToAOTPS_isNonDet O hnd
  have hlin := ompToAOTPS_isLinearRhs O; have hndA := ompCtrlAut_isNonDetAut O T
  have hs := thm5_linear_nondet_state_bound sys A; rw [hmax] at hs
  exact And.intro (omp_ctrl_sat_iff O T) (And.intro
    (linear_nondet_preserves_nondet sys A Sum.inl (ompCtrlAut_ready O T).rule_ord_match hndS hlin hndA)
    (And.intro hs (thm5_linear_nondet_trans_bound sys A Sum.inl (ompCtrlAut_ready O T).rule_ord_match hndS hlin hndA)))

end PNP.ClementePSW15
