/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15OMPDSEncodingCore

/-!
# Annotated Higher-Order Pushdown Encoding into AOTPS (`Clemente et al. 2015`, Section 4.2)

Self-contained pure Lean 4 formalization of alternating order-`n` annotated higher-order pushdown
systems (`Ann-HOPDS`) and their simulation by flat order-`n` alternating ordered tree-pushdown
systems (`AOTPS`) from:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Section 4.2.

## Contents

1. **Shared Sequence & Variable-Block Utilities:**
   - Reusable order-indexed variable sequence lemmas (`varSeq_length_enc`, `varSeq_varList_enc`,
     `nodup_varSeq_vars_enc`, `wellArity_varSeq_enc`, `varOrRel_varSeq_enc`, `subst_varSeq_enc`,
     `map_finPosList_eq_range_enc`, `list_range_split_enc`, `list_range_split_at_enc`).
2. **Annotated Higher-Order Pushdowns, `[ClementePSW15-P2-2]` Guards, and Negative Controls:**
   - Recursive annotated stack datatype `AnnStack`, mutual validity predicates `IsValidAnnStack`
     and `IsValidAnnSubs`, guarded stack operations `AnnOp` (`push1`, `pop1`, `pushLink`,
     `pushCopy`, `popHigher`, `collapse`) enforcing `ValidHigherOrd n k := 2 <= k /\ k <= n`
     on higher-order `pushCopy`/`popHigher`, operational preservation `applyAnnOp_valid`,
     alternating transition semantics `AnnStep`/`AnnPreStar`, and concrete negative-control
     witnesses for both `k = 1` and `k > n` alongside positive contrast witnesses.
3. **Flat Order-`n` AOTPS Compilation (`annToAOTPS`), Reachability Equivalence, & Complexity:**
   - Ordered alphabet `AnnSym` (`bot`, `node`), injective stack encoding `encAnnGTree`, flat
     positive-order compilation `annToAOTPS` with disjoint LHS variable namespaces (`0..3`),
     bisimulation equivalence `ann_preStar_iff`, alternating `n`-EXPTIME upper bound
     (`ann_n_exptime_thm3`), and non-deterministic `(n - 1)`-EXPTIME upper bound for `n >= 2`
     (`ann_nondet_n_minus_1_exptime_thm4`).
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Shared Sequence and Variable-Block Utilities -/

/-- Arithmetic helper: `b < c - a -> a + b < c`. -/
theorem nat_add_lt_of_lt_sub_enc {a b c : Nat} (h : b < c - a) : a + b < c := by
  have hac : a <= c := Nat.le_of_not_lt (fun hlt => by
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)] at h; exact Nat.not_lt_zero b h)
  have h1 := Nat.add_lt_add_left h a; rw [Nat.add_sub_cancel' hac] at h1; exact h1

/-- Helper: `xs.map f1 = xs.map f2` implies pointwise agreement on elements of `xs`. -/
theorem map_eq_map_mem_enc {alpha beta : Type} {f1 f2 : alpha -> beta} :
    forall {xs : List alpha}, xs.map f1 = xs.map f2 ->
      forall x : alpha, Membership.mem xs x -> f1 x = f2 x
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | _ :: _, h, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at h
      cases List.mem_cons.mp hx with
      | inl heq => subst heq; exact h.1
      | inr htail => exact map_eq_map_mem_enc h.2 x htail

/-- Helper: `List.range (n + 1)` expands from `0` and shifted `List.range n`. -/
theorem list_range_succ_front_enc :
    forall n : Nat, List.range (n + 1) = 0 :: (List.range n).map (fun k => k + 1)
  | 0 => rfl
  | n + 1 => by
      conv => lhs; rw [List.range_succ, list_range_succ_front_enc n, List.cons_append]
      rw [List.range_succ, List.map_append, List.map_singleton]

/-- Helper: mapping over `finPosList n` agrees with mapping over `List.range n`. -/
theorem map_finPosList_eq_range_enc {alpha : Type} :
    forall (n : Nat) (f : Fin n -> alpha) (g : Nat -> alpha),
      (forall (j : Nat) (hj : j < n), f (Fin.mk j hj) = g j) ->
      (finPosList n).map f = (List.range n).map g
  | 0, _, _, _ => rfl
  | n + 1, f, g, hfg => by
      rw [finPosList, list_range_succ_front_enc n, List.map_cons, List.map_cons,
        hfg 0 (Nat.zero_lt_succ n), List.map_map, List.map_map]
      exact congrArg (List.cons (g 0))
        (map_finPosList_eq_range_enc n (fun k => f k.succ) (fun k => g (k + 1))
          (fun j hj => hfg (j + 1) (Nat.succ_lt_succ hj)))

/-- Helper: `Nodup` preservation for `flatMap` over disjoint image lists. -/
theorem nodup_flatMap_disjoint_shared {alpha beta : Type} (f : alpha -> List beta) :
    forall (xs : List alpha), xs.Nodup ->
      (forall a, (f a).Nodup) ->
      (forall a1 a2 b, Membership.mem xs a1 -> Membership.mem xs a2 ->
        Membership.mem (f a1) b -> Membership.mem (f a2) b -> a1 = a2) ->
      (xs.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: xs, hnd, hndF, hdisj => by
      simp only [List.flatMap_cons]; have hc := List.nodup_cons.mp hnd
      refine List.nodup_append.mpr (And.intro (hndF a) (And.intro
        (nodup_flatMap_disjoint_shared f xs hc.2 hndF (fun a1 a2 b h1 h2 =>
          hdisj a1 a2 b (List.mem_cons_of_mem a h1) (List.mem_cons_of_mem a h2)))
        (fun b1 hb1 b2 hb2 heq => by
          subst heq; match List.mem_flatMap.mp hb2 with
          | Exists.intro a2 (And.intro ha2 hba2) =>
              have haEq := hdisj a a2 b1 (List.mem_cons_self ..) (List.mem_cons_of_mem a ha2) hb1 hba2
              subst haEq; exact hc.1 ha2)))

/-- Helper: splitting `List.range n` around index `idx < n`. -/
theorem list_range_split_enc {idx n : Nat} (h : idx < n) :
    List.range n = List.range idx ++ [idx] ++
      (List.range (n - (idx + 1))).map (fun off => idx + 1 + off) := by
  have h1 : idx + 1 <= n := h
  have hadd : n = (idx + 1) + (n - (idx + 1)) := (Nat.add_sub_cancel' h1).symm
  conv => lhs; rw [hadd]
  rw [List.range_add, List.range_succ]

/-- Helper: splitting `List.range n` at boundary `k <= n`. -/
theorem list_range_split_at_enc {k n : Nat} (h : k <= n) :
    List.range n = List.range k ++ (List.range (n - k)).map (fun off => k + off) := by
  have hadd : n = k + (n - k) := (Nat.add_sub_cancel' h).symm
  conv => lhs; rw [hadd]; rw [List.range_add]

/-- Length of `varSeq name start len` is `len`. -/
theorem varSeq_length_enc {Sigma : Type} (name start len : Nat) :
    (varSeq (Sigma := Sigma) name start len).length = len := by
  dsimp only [varSeq]; rw [list_map_length, List.length_range]

/-- `varList` of `varSeq` is the mapped `OVar` list. -/
theorem varSeq_varList_enc {Sigma : Type} (name start len : Nat) :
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
theorem nodup_varSeq_vars_enc (name start len : Nat) :
    ((List.range len).map (fun off => OVar.mk (start + off + 1) name)).Nodup := by
  refine nodup_map_of_inj (fun _ _ heq => ?_) List.nodup_range
  exact Nat.add_left_cancel (Nat.succ.inj (congrArg OVar.order heq))

/-- `WellArity` holds for every term in `varSeq`. -/
theorem wellArity_varSeq_enc {Sigma : Type} (ar : Sigma -> Nat) (name start len : Nat) :
    forall u, Membership.mem (varSeq (Sigma := Sigma) name start len) u -> u.WellArity ar := by
  intro u hu; dsimp only [varSeq] at hu
  match List.mem_map.mp hu with | Exists.intro _ (And.intro _ heq) => subst heq; exact Term.WellArity.var _

/-- Every element of `varSeq` is a variable (`IsVarOrRelGround`). -/
theorem varOrRel_varSeq_enc {Sigma : Type} (name start len : Nat) (r : Term Sigma OVar) :
    forall u, Membership.mem (varSeq (Sigma := Sigma) name start len) u -> IsVarOrRelGround u r := by
  intro u hu; dsimp only [varSeq] at hu
  match List.mem_map.mp hu with | Exists.intro _ (And.intro _ heq) => subst heq; exact Or.inl (Exists.intro _ rfl)

/-- Splitting `varSeq name start n` at `k <= n`. -/
theorem varSeq_split_at_enc {Sigma : Type} (name start k n : Nat) (hk : k <= n) :
    varSeq (Sigma := Sigma) name start n =
      varSeq name start k ++ varSeq name (start + k) (n - k) := by
  dsimp only [varSeq]; rw [list_range_split_at_enc hk, List.map_append, List.map_map]
  exact congrArg (List.append _) (List.map_congr_left (fun off _ => by
    dsimp only [Function.comp_def]; rw [Nat.add_assoc start k off]))

/-- Substituting `sigma` across `varSeq name start len`. -/
theorem subst_varSeq_enc {Sigma : Type} (sigma : Subst Sigma OVar) (name start len : Nat) :
    ((varSeq (Sigma := Sigma) name start len).map (Term.subst sigma)) =
    (List.range len).map (fun off => sigma (OVar.mk (start + off + 1) name)) := by
  dsimp only [varSeq]; rw [List.map_map]
  exact List.map_congr_left (fun _ _ => Term.subst_var sigma _)

/-- `RelGround` for a variable `Term.var x` reduces to non-occurrence in `r`. -/
theorem relGround_var_iff_enc {Sigma : Type} (x : OVar) (r : Term Sigma OVar) :
    RelGround (Term.var x) r <-> Not (r.hasVar x) := by
  constructor
  . intro hrg hx; exact hrg x (by simp [Term.hasVar]) hx
  . intro hnot y hy; simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hy; subst hy; exact hnot

/-- Every variable in `varSeq` has `Term.isVar = true`. -/
theorem all_isVar_varSeq_enc {Sigma : Type} (name start len : Nat) :
    (varSeq (Sigma := Sigma) name start len).all Term.isVar = true := by
  rw [List.all_eq_true]; intro u hu; dsimp only [varSeq] at hu
  match List.mem_map.mp hu with | Exists.intro _ (And.intro _ heq) => subst heq; rfl

/-- Order bounds `1 <= x.order <= n` for all variables in a shifted `varSeq` block. -/
theorem varSeq_ord_bounds_enc {name start len n : Nat} (hb : start + len <= n) :
    forall x : OVar,
      Membership.mem ((List.range len).map (fun off => OVar.mk (start + off + 1) name)) x ->
      1 <= x.order /\ x.order <= n := by
  intro x hx
  match List.mem_map.mp hx with
  | Exists.intro off (And.intro hoff he) =>
      rw [List.mem_range] at hoff; subst he
      exact And.intro (Nat.succ_le_succ (Nat.zero_le _))
        (Nat.le_trans (Nat.add_lt_add_left hoff start) hb)

/-- Inclusion of a sub-range `varSeq name start len` inside `varSeq name 0 n`. -/
theorem varSeq_mem_range_enc {name start len n : Nat} (hb : start + len <= n) :
    forall x : OVar,
      Membership.mem ((List.range len).map (fun off => OVar.mk (start + off + 1) name)) x ->
      Membership.mem ((List.range n).map (fun off => OVar.mk (0 + off + 1) name)) x := by
  intro x hx
  match List.mem_map.mp hx with
  | Exists.intro off (And.intro hoff he) =>
      rw [List.mem_range] at hoff; subst he
      refine List.mem_map.mpr (Exists.intro (start + off) (And.intro (List.mem_range.mpr ?_) ?_))
      . exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff start) hb
      . rw [Nat.zero_add]

/-- Mapping `f` over `(xs.drop start).take len` agrees with mapping `g (start + off)` over `List.range len`. -/
theorem map_take_drop_eq_range {alpha beta : Type} (f : alpha -> beta) (xs : List alpha) (start len : Nat)
    (hb : start + len <= xs.length) (g : Nat -> beta)
    (hg : forall (j : Nat) (hj : j < xs.length), f (xs[j]'hj) = g j) :
    ((xs.drop start).take len).map f = (List.range len).map (fun off => g (start + off)) := by
  refine List.ext_getElem ?_ (fun i hi1 hi2 => ?_)
  . rw [list_map_length, List.length_take, List.length_drop, list_map_length, List.length_range]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hb)
  . rw [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    exact hg (start + i) _

/-! ## Section 2: Annotated Higher-Order Pushdowns (`Section 4.2`, `[ClementePSW15-P2-2]`) -/

/-- Valid higher-order stack-copy/pop guard `2 <= k <= n` (`[ClementePSW15-P2-2]`):
    `pushCopy k` and `popHigher k` manipulate an order-`(k - 1)` stack and require `2 <= k`. -/
def ValidHigherOrd (n k : Nat) : Prop := 2 <= k /\ k <= n

/-- Recursive annotated higher-order pushdown stack (`Section 4.2`):
    either an empty stack of explicit order `k`, or `<a^ann, u_1, ..., u_k>` storing
    top symbol `a`, annotation stack `ann`, and lower-order sub-stacks `subs`. -/
inductive AnnStack (Gamma : Type) : Type where
  -- Empty annotated stack of order `k`.
  | empty (k : Nat) : AnnStack Gamma
  -- Non-empty annotated stack `<a^ann, subs>`.
  | node (a : Gamma) (ann : AnnStack Gamma) (subs : List (AnnStack Gamma)) : AnnStack Gamma

/-- Structural order of an `AnnStack`: `k` for `empty k` and `subs.length` for `node`. -/
def AnnStack.ord {Gamma : Type} : AnnStack Gamma -> Nat
  | .empty k => k
  | .node _ _ subs => subs.length

/-- Topmost stack symbol of an `AnnStack`, or `none` when empty. -/
def AnnStack.topSym {Gamma : Type} : AnnStack Gamma -> Option Gamma
  | .empty _ => none
  | .node a _ _ => some a

/- Mutually recursive order-validity predicates for annotated pushdowns and sub-stack lists. -/
mutual
  /-- Order-`req` validity predicate `IsValidAnnStack n req s` (`1 <= req <= n`):
      `empty k` must satisfy `k = req`; `node _ ann subs` must satisfy `subs.length = req`,
      `ann` valid at `ann.ord` (`1 <= ann.ord <= n`), and `subs` valid at orders `1..req`. -/
  def IsValidAnnStack {Gamma : Type} (n req : Nat) : AnnStack Gamma -> Prop
    | .empty k => ValidStackOrd n req /\ k = req
    | .node _ ann subs =>
        ValidStackOrd n req /\ subs.length = req /\
        ValidStackOrd n ann.ord /\ IsValidAnnStack n ann.ord ann /\
        IsValidAnnSubs n 1 subs

  /-- Pointwise order-validity of sub-stacks `[u_j, ..., u_k]` at orders `j, j + 1, ...`. -/
  def IsValidAnnSubs {Gamma : Type} (n j : Nat) : List (AnnStack Gamma) -> Prop
    | [] => True
    | u :: us => IsValidAnnStack n j u /\ IsValidAnnSubs n (j + 1) us
end

/-- Valid `AnnStack` matches the requested order `req` and satisfies `ValidStackOrd n req`. -/
theorem isValidAnnStack_ord {Gamma : Type} {n req : Nat} :
    forall {s : AnnStack Gamma}, IsValidAnnStack n req s -> s.ord = req /\ ValidStackOrd n req
  | .empty _, h => And.intro h.2 h.1
  | .node _ _ _, h => And.intro h.2.1 h.1

/-- Pointwise characterization of `IsValidAnnSubs n j us` by `0`-based index. -/
theorem isValidAnnSubs_iff_forall {Gamma : Type} (n : Nat) :
    forall (j : Nat) (us : List (AnnStack Gamma)),
      IsValidAnnSubs n j us <->
      forall (idx : Nat) (h : idx < us.length), IsValidAnnStack n (j + idx) (us[idx]'h)
  | j, [] => by
      simp only [IsValidAnnSubs, List.length_nil]
      exact Iff.intro (fun _ _ h => False.elim (Nat.not_lt_zero _ h)) (fun _ => True.intro)
  | j, u :: us => by
      simp only [IsValidAnnSubs, List.length_cons]
      rw [isValidAnnSubs_iff_forall n (j + 1) us]; constructor
      . intro h idx hlt; cases idx with
        | zero => exact h.1
        | succ idx' =>
            have hadd : j + (idx' + 1) = (j + 1) + idx' := Nat.add_right_comm j idx' 1
            rw [hadd]; exact h.2 idx' (Nat.lt_of_succ_lt_succ hlt)
      . intro hall
        refine And.intro (hall 0 (Nat.zero_lt_succ us.length)) (fun idx' hlt' => ?_)
        have hadd : (j + 1) + idx' = j + (idx' + 1) := (Nat.add_right_comm j idx' 1).symm
        rw [hadd]; exact hall (idx' + 1) (Nat.succ_lt_succ hlt')

/-- Taking a prefix preserves `IsValidAnnSubs`. -/
theorem isValidAnnSubs_take {Gamma : Type} {n j : Nat} {us : List (AnnStack Gamma)}
    (hus : IsValidAnnSubs n j us) (k : Nat) : IsValidAnnSubs n j (us.take k) := by
  refine (isValidAnnSubs_iff_forall n j (us.take k)).mpr (fun idx hidx => ?_)
  have hltU : idx < us.length := by
    rw [List.length_take] at hidx; exact Nat.lt_of_lt_of_le hidx (Nat.min_le_right _ _)
  rw [List.getElem_take]; exact (isValidAnnSubs_iff_forall n j us).mp hus idx hltU

/-- Dropping a prefix shifts the starting order by `k` in `IsValidAnnSubs`. -/
theorem isValidAnnSubs_drop {Gamma : Type} {n j : Nat} {us : List (AnnStack Gamma)}
    (hus : IsValidAnnSubs n j us) (k : Nat) : IsValidAnnSubs n (j + k) (us.drop k) := by
  refine (isValidAnnSubs_iff_forall n (j + k) (us.drop k)).mpr (fun idx hidx => ?_)
  have hltU : k + idx < us.length := by rw [List.length_drop] at hidx; exact nat_add_lt_of_lt_sub_enc hidx
  rw [List.getElem_drop, Nat.add_assoc]; exact (isValidAnnSubs_iff_forall n j us).mp hus (k + idx) hltU

/-- Concatenating two `IsValidAnnSubs` lists preserves `IsValidAnnSubs`. -/
theorem isValidAnnSubs_append {Gamma : Type} {n j : Nat} {us vs : List (AnnStack Gamma)}
    (hus : IsValidAnnSubs n j us) (hvs : IsValidAnnSubs n (j + us.length) vs) :
    IsValidAnnSubs n j (us ++ vs) := by
  refine (isValidAnnSubs_iff_forall n j (us ++ vs)).mpr (fun idx hidx => ?_)
  cases (inferInstance : Decidable (idx < us.length)) with
  | isTrue hlt => rw [List.getElem_append_left hlt]; exact (isValidAnnSubs_iff_forall n j us).mp hus idx hlt
  | isFalse hge =>
      have hle : us.length <= idx := Nat.le_of_not_lt hge
      rw [List.getElem_append_right hle]
      have hvlt : idx - us.length < vs.length := by
        rw [List.length_append] at hidx; exact Nat.sub_lt_left_of_lt_add hle hidx
      have hadd : j + idx = (j + us.length) + (idx - us.length) := by rw [Nat.add_assoc, Nat.add_sub_cancel' hle]
      rw [hadd]; exact (isValidAnnSubs_iff_forall n (j + us.length) vs).mp hvs (idx - us.length) hvlt

/-- Indexing into an `IsValidAnnSubs` list returns an order-`(j + idx)` valid stack. -/
theorem isValidAnnSubs_getElem {Gamma : Type} {n j : Nat} {us : List (AnnStack Gamma)}
    (hus : IsValidAnnSubs n j us) {idx : Nat} (h : idx < us.length) :
    IsValidAnnStack n (j + idx) (us[idx]'h) :=
  (isValidAnnSubs_iff_forall n j us).mp hus idx h

/-- Annotated higher-order pushdown operations (`Section 4.2`):
    `push1`/`pop1` at order `1`, `pushLink`/`collapse` at `1 <= k <= n`, and
    `pushCopy`/`popHigher` guarded by `ValidHigherOrd n k` (`2 <= k <= n`). -/
inductive AnnOp (Gamma : Type) : Type where
  -- Order-1 push `b` annotated with the topmost order-1 stack.
  | push1 (b : Gamma) : AnnOp Gamma
  -- Order-1 pop removing the topmost symbol.
  | pop1 : AnnOp Gamma
  -- Link-annotated push `push_k^b` (`1 <= k <= n`).
  | pushLink (k : Nat) (b : Gamma) : AnnOp Gamma
  -- Order-`(k - 1)` stack duplication `push_k` (`2 <= k <= n`).
  | pushCopy (k : Nat) : AnnOp Gamma
  -- Order-`(k - 1)` stack pop `pop_k` (`2 <= k <= n`).
  | popHigher (k : Nat) : AnnOp Gamma
  -- Annotation collapse `collapse_k` (`1 <= k <= n`).
  | collapse (k : Nat) : AnnOp Gamma
  deriving DecidableEq

/-- Well-formedness predicate on `AnnOp` enforcing `[ClementePSW15-P2-2]`. -/
def AnnOp.WellFormed {Gamma : Type} (n : Nat) : AnnOp Gamma -> Prop
  | .push1 _ => ValidStackOrd n 1
  | .pop1 => ValidStackOrd n 1
  | .pushLink k _ => ValidStackOrd n k
  | .pushCopy k => ValidHigherOrd n k
  | .popHigher k => ValidHigherOrd n k
  | .collapse k => ValidStackOrd n k

/-- Stack transformation helper for `pushLink k b` (also implementing `push1 b` at `k = 1`). -/
def annPushLinkStack {Gamma : Type} (k : Nat) (b a : Gamma) (ann : AnnStack Gamma)
    (subs : List (AnnStack Gamma)) : AnnStack Gamma :=
  .node b (.node a ann (subs.take k)) (.node a ann (subs.take 1) :: subs.drop 1)

/-- Stack transformation helper for `pushCopy k`. -/
def annPushCopyStack {Gamma : Type} (k : Nat) (a : Gamma) (ann : AnnStack Gamma)
    (subs : List (AnnStack Gamma)) : AnnStack Gamma :=
  .node a ann (subs.take (k - 1) ++ [.node a ann (subs.take k)] ++ subs.drop k)

/-- Deterministic semantics of applying an `AnnOp` to an order-`n` `AnnStack`. -/
def applyAnnOp {Gamma : Type} (n : Nat) (op : AnnOp Gamma) (s : AnnStack Gamma) :
    Option (AnnStack Gamma) :=
  match s with
  | .empty _ => none
  | .node a ann subs =>
      if subs.length == n then
        match op with
        | .push1 b => if 1 <= n then some (annPushLinkStack 1 b a ann subs) else none
        | .pushLink k b => if 1 <= k /\ k <= n then some (annPushLinkStack k b a ann subs) else none
        | .pushCopy k => if 2 <= k /\ k <= n then some (annPushCopyStack k a ann subs) else none
        | .pop1 =>
            if 1 <= n then
              match subs[0]? with
              | some (AnnStack.node b v u1s) =>
                  if u1s.length == 1 then some (.node b v (u1s ++ subs.drop 1)) else none
              | _ => none
            else none
        | .popHigher k =>
            if 2 <= k /\ k <= n then
              match subs[k - 1]? with
              | some (AnnStack.node b v uks) =>
                  if uks.length == k then some (.node b v (uks ++ subs.drop k)) else none
              | _ => none
            else none
        | .collapse k =>
            if 1 <= k /\ k <= n then
              match ann with
              | AnnStack.node b v vks =>
                  if vks.length == k then some (.node b v (vks ++ subs.drop k)) else none
              | AnnStack.empty _ => none
            else none
      else none

/-- Validity preservation for `annPushLinkStack` (`1 <= k <= n`). -/
private theorem annPushLinkStack_valid {Gamma : Type} {n k : Nat} (hk : ValidStackOrd n k)
    {a b : Gamma} {ann : AnnStack Gamma} {subs : List (AnnStack Gamma)}
    (hs : IsValidAnnStack n n (.node a ann subs)) :
    IsValidAnnStack n n (annPushLinkStack k b a ann subs) := by
  have hn := hs.1; have hlen := hs.2.1; have hannO := hs.2.2.1; have hannV := hs.2.2.2.1; have hsubs := hs.2.2.2.2
  have htakeK : (subs.take k).length = k := List.length_take_of_le (by rw [hlen]; exact hk.2)
  have htake1 : (subs.take 1).length = 1 := List.length_take_of_le (by rw [hlen]; exact hn.1)
  have hannK : IsValidAnnStack n k (.node a ann (subs.take k)) :=
    And.intro hk (And.intro htakeK (And.intro hannO (And.intro hannV (isValidAnnSubs_take hsubs k))))
  have hsub1 : IsValidAnnStack n 1 (.node a ann (subs.take 1)) :=
    And.intro (And.intro (Nat.le_refl 1) hn.1)
      (And.intro htake1 (And.intro hannO (And.intro hannV (isValidAnnSubs_take hsubs 1))))
  have hlen' : (AnnStack.node a ann (subs.take 1) :: subs.drop 1).length = n := by
    rw [List.length_cons, List.length_drop, hlen, Nat.add_comm]; exact Nat.add_sub_cancel' hn.1
  exact And.intro hn (And.intro hlen' (And.intro (by dsimp only [AnnStack.ord]; rw [htakeK]; exact hk)
    (And.intro (by dsimp only [AnnStack.ord]; rw [htakeK]; exact hannK)
      (And.intro hsub1 (isValidAnnSubs_drop hsubs 1)))))

/-- Validity preservation for popping or collapsing `k`-th sub-stack/annotation (`1 <= k <= n`). -/
private theorem annPopCollapse_valid {Gamma : Type} {n k : Nat} (hk : ValidStackOrd n k)
    {b : Gamma} {v : AnnStack Gamma} {uks subs : List (AnnStack Gamma)}
    (hs : IsValidAnnStack n n (.node b v subs))
    (hnode : IsValidAnnStack n k (.node b v uks)) :
    IsValidAnnStack n n (.node b v (uks ++ subs.drop k)) := by
  have hn := hs.1; have hlen := hs.2.1; have hsubs := hs.2.2.2.2
  have hlen' : (uks ++ subs.drop k).length = n := by
    rw [List.length_append, List.length_drop, hlen, hnode.2.1]; exact Nat.add_sub_cancel' hk.2
  have hsubs' : IsValidAnnSubs n 1 (uks ++ subs.drop k) := by
    refine isValidAnnSubs_append hnode.2.2.2.2 ?_
    rw [hnode.2.1]; exact isValidAnnSubs_drop hsubs k
  exact And.intro hn (And.intro hlen' (And.intro hnode.2.2.1 (And.intro hnode.2.2.2.1 hsubs')))

/-- Every transition `applyAnnOp n op s = some s'` preserves order-`n` stack validity. -/
theorem applyAnnOp_valid {Gamma : Type} {n : Nat} {op : AnnOp Gamma} {s s' : AnnStack Gamma}
    (hs : IsValidAnnStack n n s) (hap : applyAnnOp n op s = some s') :
    IsValidAnnStack n n s' := by
  cases s with
  | empty _ => cases hap
  | node a ann subs =>
      have hn := hs.1; have hlen := hs.2.1; have hannO := hs.2.2.1; have hannV := hs.2.2.2.1; have hsubs := hs.2.2.2.2
      simp only [applyAnnOp, hlen, beq_self_eq_true, ite_true] at hap
      cases op with
      | push1 b =>
          dsimp only at hap; split at hap
          . injection hap with hs'; subst hs'
            exact annPushLinkStack_valid (And.intro (Nat.le_refl 1) hn.1) hs
          . next hnot => exact absurd hn.1 hnot
      | pushLink k b =>
          dsimp only at hap; split at hap
          . next hk =>
              injection hap with hs'; subst hs'; exact annPushLinkStack_valid hk hs
          . cases hap
      | pushCopy k =>
          dsimp only at hap; split at hap
          . next hk =>
              injection hap with hs'; subst hs'
              have hk1 : 1 <= k := Nat.le_trans (by decide : 1 <= 2) hk.1
              have hkl : k <= subs.length := by rw [hlen]; exact hk.2
              have htakeKm1 : (subs.take (k - 1)).length = k - 1 :=
                List.length_take_of_le (Nat.le_trans (Nat.sub_le k 1) hkl)
              have htakeK : (subs.take k).length = k := List.length_take_of_le hkl
              have hdup : IsValidAnnStack n k (AnnStack.node a ann (subs.take k)) :=
                And.intro (And.intro hk1 hk.2) (And.intro htakeK
                  (And.intro hannO (And.intro hannV (isValidAnnSubs_take hsubs k))))
              have hlen' : (subs.take (k - 1) ++ [AnnStack.node a ann (subs.take k)] ++ subs.drop k).length = n := by
                rw [List.length_append, List.length_append, List.length_singleton, htakeKm1,
                  List.length_drop, hlen, Nat.sub_add_cancel hk1]
                exact Nat.add_sub_cancel' hk.2
              have h12 : IsValidAnnSubs n 1 (subs.take (k - 1) ++ [AnnStack.node a ann (subs.take k)]) := by
                refine isValidAnnSubs_append (isValidAnnSubs_take hsubs (k - 1)) ?_
                rw [htakeKm1, Nat.add_comm, Nat.sub_add_cancel hk1]; exact And.intro hdup True.intro
              have hsubs' : IsValidAnnSubs n 1
                  (subs.take (k - 1) ++ [AnnStack.node a ann (subs.take k)] ++ subs.drop k) := by
                refine isValidAnnSubs_append h12 ?_
                rw [List.length_append, List.length_singleton, htakeKm1, Nat.sub_add_cancel hk1]
                exact isValidAnnSubs_drop hsubs k
              exact And.intro hn (And.intro hlen' (And.intro hannO (And.intro hannV hsubs')))
          . cases hap
      | pop1 =>
          dsimp only at hap; split at hap
          . have h0 : 0 < subs.length := by rw [hlen]; exact hn.1
            rw [List.getElem?_eq_getElem h0] at hap
            cases hsub0 : subs[0]'h0 with
            | empty _ => rw [hsub0] at hap; cases hap
            | node b v u1s =>
                rw [hsub0] at hap; dsimp only at hap
                cases hu1 : (u1s.length == 1) with
                | false => rw [hu1] at hap; cases hap
                | true =>
                    rw [hu1] at hap; simp only [ite_true, Option.some.injEq] at hap; subst hap
                    have hsub0V := isValidAnnSubs_getElem hsubs h0; rw [hsub0] at hsub0V
                    exact annPopCollapse_valid (And.intro (Nat.le_refl 1) hn.1)
                      (And.intro hn (And.intro hlen (And.intro hsub0V.2.2.1 (And.intro hsub0V.2.2.2.1 hsubs))))
                      hsub0V
          . next hnot => exact absurd hn.1 hnot
      | popHigher k =>
          dsimp only at hap; split at hap
          . next hk =>
              have hk1 : 1 <= k := Nat.le_trans (by decide : 1 <= 2) hk.1
              have hlt : k - 1 < subs.length := by rw [hlen]; exact sub_one_lt_of_pos_le hk1 hk.2
              rw [List.getElem?_eq_getElem hlt] at hap
              cases hsubk : subs[k - 1]'hlt with
              | empty _ => rw [hsubk] at hap; cases hap
              | node b v uks =>
                  rw [hsubk] at hap; dsimp only at hap
                  cases huk : (uks.length == k) with
                  | false => rw [huk] at hap; cases hap
                  | true =>
                      rw [huk] at hap; simp only [ite_true, Option.some.injEq] at hap; subst hap
                      have hsubkV := isValidAnnSubs_getElem hsubs hlt
                      rw [hsubk, Nat.add_comm, Nat.sub_add_cancel hk1] at hsubkV
                      exact annPopCollapse_valid (And.intro hk1 hk.2)
                        (And.intro hn (And.intro hlen (And.intro hsubkV.2.2.1 (And.intro hsubkV.2.2.2.1 hsubs))))
                        hsubkV
          . cases hap
      | collapse k =>
          dsimp only at hap; split at hap
          . next hk =>
              cases hann : ann with
              | empty _ => rw [hann] at hap; cases hap
              | node b v vks =>
                  rw [hann] at hap; dsimp only at hap
                  cases hvk : (vks.length == k) with
                  | false => rw [hvk] at hap; cases hap
                  | true =>
                      rw [hvk] at hap; simp only [ite_true, Option.some.injEq] at hap; subst hap
                      rw [hann] at hannV
                      have hnode : IsValidAnnStack n k (.node b v vks) :=
                        And.intro hk (And.intro (beq_iff_eq.mp hvk) hannV.2.2)
                      exact annPopCollapse_valid hk
                        (And.intro hn (And.intro hlen (And.intro hannV.2.2.1 (And.intro hannV.2.2.2.1 hsubs)))) hnode
          . cases hap

/-- Rewrite rule `(src, top, op, dst)` of an alternating annotated higher-order pushdown system. -/
structure AnnRule (Gamma P : Type) : Type where
  -- Source control location `p`.
  src : P
  -- Expected topmost stack symbol `a`.
  top : Gamma
  -- Annotated stack operation `op`.
  op : AnnOp Gamma
  -- Target control-location set `P_dst`.
  dst : List P

/-- Alternating order-`n` annotated higher-order pushdown system `H = (n, Gamma, P, Delta)`
    (`Section 4.2`). -/
structure AnnHOPDS (Gamma P : Type) : Type where
  -- Order `n >= 1`.
  order : Nat
  -- Positivity invariant `1 <= n`.
  order_pos : 1 <= order
  -- Finite list of annotated pushdown transition rules.
  rules : List (AnnRule Gamma P)
  -- Every rule satisfies the `[ClementePSW15-P2-2]` operation guard.
  rules_wf : forall rl : AnnRule Gamma P, Membership.mem rules rl -> rl.op.WellFormed order

/-- Configuration `(p, s)` of an `AnnHOPDS`. -/
abbrev AnnConfig (Gamma P : Type) : Type := Prod P (AnnStack Gamma)

/-- Non-determinism predicate for `AnnHOPDS`: every rule has a singleton target set. -/
def AnnHOPDS.IsNonDet {Gamma P : Type} (H : AnnHOPDS Gamma P) : Prop :=
  forall rl : AnnRule Gamma P, Membership.mem H.rules rl -> rl.dst.length = 1

/-- One-step alternating transition relation for `AnnHOPDS` (`Section 4.2`). -/
def AnnStep {Gamma P : Type} (H : AnnHOPDS Gamma P)
    (c : AnnConfig Gamma P) (U : List (AnnConfig Gamma P)) : Prop :=
  Exists (fun rl : AnnRule Gamma P =>
    Membership.mem H.rules rl /\ rl.src = c.1 /\ c.2.topSym = some rl.top /\
    Exists (fun s' : AnnStack Gamma =>
      applyAnnOp H.order rl.op c.2 = some s' /\ U = rl.dst.map (fun q => (q, s'))))

/-- Backward reachability `Pre*(target)` for an `AnnHOPDS` anchored on `Huet80.RedStar`. -/
def AnnPreStar {Gamma P : Type} (H : AnnHOPDS Gamma P)
    (target : AnnConfig Gamma P -> Prop) (c : AnnConfig Gamma P) : Prop :=
  GenPreStar (AnnStep H) target c

/-! ### `[ClementePSW15-P2-2]` Negative Control & Positive Contrast Witnesses (`k = 1` & `k > n`) -/

/-- Negative control (`k = 1`): `ValidHigherOrd n 1` fails for every `n : Nat`. -/
theorem ann_k1_not_validHigherOrd (n : Nat) : Not (ValidHigherOrd n 1) :=
  fun h => by cases h.1 with | step h' => cases h'

/-- Negative control (`k = 1`): `pushCopy 1` and `popHigher 1` violate `AnnOp.WellFormed n`
    and return `none` under `applyAnnOp n`. -/
theorem ann_k1_pushCopy_popHigher_rejected {Gamma : Type} (n : Nat) (s : AnnStack Gamma) :
    Not (AnnOp.WellFormed (Gamma := Gamma) n (.pushCopy 1)) /\
    Not (AnnOp.WellFormed (Gamma := Gamma) n (.popHigher 1)) /\
    applyAnnOp n (.pushCopy 1) s = none /\
    applyAnnOp n (.popHigher 1) s = none := by
  refine And.intro (ann_k1_not_validHigherOrd n) (And.intro (ann_k1_not_validHigherOrd n) (And.intro ?_ ?_))
  . cases s with
    | empty _ => rfl
    | node _ _ subs => dsimp only [applyAnnOp]; cases (subs.length == n) <;> simp
  . cases s with
    | empty _ => rfl
    | node _ _ subs => dsimp only [applyAnnOp]; cases (subs.length == n) <;> simp

/-- Negative control (`k > n`, generic): any `n < k` fails `ValidStackOrd n k`,
    `ValidHigherOrd n k`, `IsValidAnnStack n k (.empty k)`, and causes `applyAnnOp` to return `none`. -/
theorem ann_gt_order_rejected {Gamma : Type} {n k : Nat} (hgt : n < k) (a : Gamma) (s : AnnStack Gamma) :
    Not (ValidStackOrd n k) /\
    Not (ValidHigherOrd n k) /\
    Not (IsValidAnnStack (Gamma := Gamma) n k (.empty k)) /\
    applyAnnOp n (.pushLink k a) s = none /\
    applyAnnOp n (.pushCopy k) s = none /\
    applyAnnOp n (.popHigher k) s = none /\
    applyAnnOp n (.collapse k) s = none := by
  have hnotStack : Not (ValidStackOrd n k) := fun h => Nat.not_le_of_gt hgt h.2
  have hnotHigh : Not (ValidHigherOrd n k) := fun h => Nat.not_le_of_gt hgt h.2
  have hnot1 : Not (1 <= k /\ k <= n) := hnotStack
  have hnot2 : Not (2 <= k /\ k <= n) := hnotHigh
  refine And.intro hnotStack (And.intro hnotHigh (And.intro (fun h => hnotStack h.1) ?_))
  cases s with
  | empty _ => exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  | node _ _ subs =>
      dsimp only [applyAnnOp]; cases (subs.length == n)
      . exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
      . exact And.intro (by simp [hnot1]) (And.intro (by simp [hnot2]) (And.intro (by simp [hnot2]) (by simp [hnot1])))

/-- Concrete negative control (`n = 2, k = 3`): explicit rejection for `pushLink 3`,
    `pushCopy 3`, `popHigher 3`, and `collapse 3`. -/
theorem ann_n2_k3_concrete_nc (s : AnnStack Bool) :
    Not (ValidHigherOrd 2 3) /\
    Not (ValidStackOrd 2 3) /\
    Not (IsValidAnnStack (Gamma := Bool) 2 3 (.empty 3)) /\
    Not (AnnOp.WellFormed (Gamma := Bool) 2 (.pushLink 3 true)) /\
    Not (AnnOp.WellFormed (Gamma := Bool) 2 (.pushCopy 3)) /\
    Not (AnnOp.WellFormed (Gamma := Bool) 2 (.popHigher 3)) /\
    Not (AnnOp.WellFormed (Gamma := Bool) 2 (.collapse 3)) /\
    applyAnnOp 2 (.pushLink 3 true) s = none /\
    applyAnnOp 2 (.pushCopy 3) s = none /\
    applyAnnOp 2 (.popHigher 3) s = none /\
    applyAnnOp 2 (.collapse 3) s = none := by
  have h := ann_gt_order_rejected (by decide : 2 < 3) true s
  exact And.intro h.2.1 (And.intro h.1 (And.intro h.2.2.1
    (And.intro h.1 (And.intro h.2.1 (And.intro h.2.1 (And.intro h.1 h.2.2.2))))))

/-- Concrete positive contrast witness at `n = 2` showing order-1 `push1`/`pop1`,
    order-1 `collapse 1`, and order-2 `pushCopy 2`/`popHigher 2` all succeed
    and preserve `IsValidAnnStack 2 2`. -/
theorem ann_positive_contrast_n2 :
    let base1 : AnnStack Bool := .node true (.empty 1) [.empty 1]
    let s0 : AnnStack Bool := .node false base1 [.empty 1, .node true (.empty 1) [.empty 1, .empty 2]]
    ValidHigherOrd 2 2 /\
    AnnOp.WellFormed (Gamma := Bool) 2 (.push1 true) /\
    AnnOp.WellFormed (Gamma := Bool) 2 .pop1 /\
    AnnOp.WellFormed (Gamma := Bool) 2 (.pushCopy 2) /\
    AnnOp.WellFormed (Gamma := Bool) 2 (.popHigher 2) /\
    AnnOp.WellFormed (Gamma := Bool) 2 (.collapse 1) /\
    IsValidAnnStack 2 2 s0 /\
    Exists (fun s1 => applyAnnOp 2 (.push1 true) s0 = some s1 /\
      applyAnnOp 2 .pop1 s1 = some s0 /\ IsValidAnnStack 2 2 s1) /\
    Exists (fun s2 => applyAnnOp 2 (.pushCopy 2) s0 = some s2 /\
      applyAnnOp 2 (.popHigher 2) s2 = some s0 /\ IsValidAnnStack 2 2 s2) /\
    Exists (fun s3 => applyAnnOp 2 (.collapse 1) s0 = some s3 /\ IsValidAnnStack 2 2 s3) := by
  intro base1 s0
  have hv21 : ValidStackOrd 2 1 := And.intro (Nat.le_refl 1) (by decide)
  have hv22 : ValidStackOrd 2 2 := And.intro (by decide : 1 <= 2) (Nat.le_refl 2)
  have hbase1 : IsValidAnnStack 2 1 base1 :=
    And.intro hv21 (And.intro rfl (And.intro hv21
      (And.intro (And.intro hv21 rfl) (And.intro (And.intro hv21 rfl) True.intro))))
  have hs0 : IsValidAnnStack 2 2 s0 := by
    refine And.intro hv22 (And.intro rfl (And.intro hv21 (And.intro hbase1 ?_)))
    refine And.intro (And.intro hv21 rfl) (And.intro ?_ True.intro)
    exact And.intro hv22 (And.intro rfl (And.intro hv21
      (And.intro (And.intro hv21 rfl) (And.intro (And.intro hv21 rfl) (And.intro (And.intro hv22 rfl) True.intro)))))
  have hp1 : applyAnnOp 2 (.push1 true) s0 =
      some (.node true (.node false base1 [.empty 1]) [.node false base1 [.empty 1],
        .node true (.empty 1) [.empty 1, .empty 2]]) := rfl
  have hpc2 : applyAnnOp 2 (.pushCopy 2) s0 =
      some (.node false base1 [.empty 1,
        .node false base1 [.empty 1, .node true (.empty 1) [.empty 1, .empty 2]]]) := rfl
  have hcol1 : applyAnnOp 2 (.collapse 1) s0 =
      some (.node true (.empty 1) [.empty 1, .node true (.empty 1) [.empty 1, .empty 2]]) := rfl
  refine And.intro (And.intro (Nat.le_refl 2) (Nat.le_refl 2))
    (And.intro hv21 (And.intro hv21 (And.intro (And.intro (Nat.le_refl 2) (Nat.le_refl 2))
      (And.intro (And.intro (Nat.le_refl 2) (Nat.le_refl 2)) (And.intro hv21 (And.intro hs0
        (And.intro (Exists.intro _ (And.intro hp1 (And.intro rfl (applyAnnOp_valid hs0 hp1))))
          (And.intro (Exists.intro _ (And.intro hpc2 (And.intro rfl (applyAnnOp_valid hs0 hpc2))))
            (Exists.intro _ (And.intro hcol1 (applyAnnOp_valid hs0 hcol1)))))))))))

/-! ## Section 3: AOTPS Encoding (`annToAOTPS`), Reachability Equivalence, & Complexity -/

/-- Ordered alphabet `AnnSym Gamma n` (`Section 4.2`):
    empty-stack leaves `bot k` (order `k + 1`, rank `0`) and internal stack root nodes
    `node a k` (order `k + 1`, rank `k + 2` for annotation child + `k + 1` sub-stacks). -/
inductive AnnSym (Gamma : Type) (n : Nat) : Type where
  -- Empty-stack leaf `bot^{k + 1}` of rank `0` and order `k + 1`.
  | bot (k : Fin n) : AnnSym Gamma n
  -- Stack root constructor `<a, k + 1>` of rank `k + 2` and order `k + 1`.
  | node (a : Gamma) (kIdx : Fin n) : AnnSym Gamma n
  deriving DecidableEq

/-- `FinAlpha` instance for `AnnSym Gamma n`. -/
instance instFinAlphaAnnSym {Gamma : Type} [FinAlpha Gamma] (n : Nat) : FinAlpha (AnnSym Gamma n) where
  univ := (finPosList n).map AnnSym.bot ++
    (FinAlpha.univ : List Gamma).flatMap (fun a => (finPosList n).map (AnnSym.node a))
  mem_univ := fun s => by
    cases s with
    | bot k => exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro k (And.intro (mem_finPosList k) rfl)))
    | node a k =>
        exact List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro a
          (And.intro (FinAlpha.mem_univ a) (List.mem_map.mpr (Exists.intro k (And.intro (mem_finPosList k) rfl))))))
  nodup_univ := by
    have hndBot : ((finPosList n).map (AnnSym.bot (Gamma := Gamma))).Nodup :=
      nodup_map_of_inj (fun _ _ h => by cases h; rfl) (nodup_finPosList n)
    have hndNode : ((FinAlpha.univ : List Gamma).flatMap (fun a =>
        (finPosList n).map (AnnSym.node a))).Nodup := by
      refine nodup_flatMap_disjoint_shared _ FinAlpha.univ FinAlpha.nodup_univ
        (fun a => nodup_map_of_inj (fun _ _ h => by cases h; rfl) (nodup_finPosList n))
        (fun a1 a2 b _ _ h1 h2 => ?_)
      match List.mem_map.mp h1, List.mem_map.mp h2 with
      | Exists.intro _ (And.intro _ heq1), Exists.intro _ (And.intro _ heq2) =>
          have h := heq1.trans heq2.symm; cases h; rfl
    refine List.nodup_append.mpr (And.intro hndBot (And.intro hndNode (fun x hx y hy heq => ?_)))
    match List.mem_map.mp hx, List.mem_flatMap.mp hy with
    | Exists.intro _ (And.intro _ hxEq), Exists.intro _ (And.intro _ ha) =>
        match List.mem_map.mp ha with
        | Exists.intro _ (And.intro _ hyEq) =>
            have h := hxEq.trans (heq.trans hyEq.symm); cases h

/-- Ordered ranked signature `annOrdSym Gamma n`:
    `bot k` has rank `0` and order `k.1 + 1`; `node a k` has rank `k.1 + 2` and order `k.1 + 1`. -/
def annOrdSym (Gamma : Type) (n : Nat) : OrdSym (AnnSym Gamma n) where
  rank := fun s => match s with | .bot _ => 0 | .node _ k => k.1 + 2
  ord := fun s => match s with | .bot k => k.1 + 1 | .node _ k => k.1 + 1

/-- Every symbol in `annOrdSym Gamma n` has order at least `1`. -/
theorem annOrdSym_pos (Gamma : Type) (n : Nat) (s : AnnSym Gamma n) :
    1 <= (annOrdSym Gamma n).ord s := by
  cases s <;> exact Nat.succ_le_succ (Nat.zero_le _)

/-- Every symbol in `annOrdSym Gamma n` has order at most `n`. -/
theorem annOrdSym_le (Gamma : Type) (n : Nat) (s : AnnSym Gamma n) :
    (annOrdSym Gamma n).ord s <= n := by
  cases s with
  | bot k => exact Nat.succ_le_of_lt k.isLt
  | node _ k => exact Nat.succ_le_of_lt k.isLt

/-- Arithmetic helper: `(k - 1) + 2 = k + 1` when `1 <= k`. -/
private theorem pred_add_two_eq_add_one {k : Nat} (hk : 1 <= k) : k - 1 + 2 = k + 1 :=
  congrArg Nat.succ (Nat.sub_add_cancel hk)

/-- Helpers extracting payload indices from `AnnSym` constructor equalities. -/
private theorem annSym_bot_val {Gamma : Type} {n : Nat} {k1 k2 : Fin n}
    (h : AnnSym.bot (Gamma := Gamma) k1 = AnnSym.bot k2) : k1.1 = k2.1 := by cases h; rfl

private theorem annSym_node_eq {Gamma : Type} {n : Nat} {a1 a2 : Gamma} {k1 k2 : Fin n}
    (h : AnnSym.node a1 k1 = AnnSym.node a2 k2) : a1 = a2 /\ k1.1 = k2.1 := by
  cases h; exact And.intro rfl rfl

/- Mutually recursive encoding of annotated stacks and sub-stack lists into `GTree`. -/
mutual
  /-- Total encoding of an `AnnStack Gamma` into a ground tree `GTree (annOrdSym Gamma n)`
      (falling back to `bot 0` on out-of-range stacks). -/
  def encAnnGTree {Gamma : Type} (n : Nat) (hn : 1 <= n) : AnnStack Gamma -> GTree (annOrdSym Gamma n)
    | .empty k =>
        if h : 1 <= k /\ k <= n then
          GTree.mkApp (annOrdSym Gamma n) (.bot (Fin.mk (k - 1) (sub_one_lt_of_pos_le h.1 h.2))) [] rfl
        else
          GTree.mkApp (annOrdSym Gamma n) (.bot (Fin.mk 0 hn)) [] rfl
    | .node a ann subs =>
        if h : 1 <= subs.length /\ subs.length <= n then
          let kIdx : Fin n := Fin.mk (subs.length - 1) (sub_one_lt_of_pos_le h.1 h.2)
          let subRes := encAnnSubsPair n hn subs
          GTree.mkApp (annOrdSym Gamma n) (.node a kIdx) (encAnnGTree n hn ann :: subRes.1) (by
            have hrank : (annOrdSym Gamma n).rank (.node a kIdx) = kIdx.1 + 2 := rfl
            rw [hrank, List.length_cons, subRes.2]; exact (pred_add_two_eq_add_one h.1).symm)
        else
          GTree.mkApp (annOrdSym Gamma n) (.bot (Fin.mk 0 hn)) [] rfl

  /-- Length-certified recursive sub-stack list encoder ensuring structural termination. -/
  def encAnnSubsPair {Gamma : Type} (n : Nat) (hn : 1 <= n) :
      (us : List (AnnStack Gamma)) -> Subtype (fun ts : List (GTree (annOrdSym Gamma n)) => ts.length = us.length)
    | [] => Subtype.mk [] rfl
    | u :: us =>
        let tail := encAnnSubsPair n hn us
        Subtype.mk (encAnnGTree n hn u :: tail.1) (congrArg Nat.succ tail.2)
end

/-- `encAnnSubsPair` agrees with `List.map (encAnnGTree n hn)`. -/
theorem encAnnSubsPair_eq_map {Gamma : Type} (n : Nat) (hn : 1 <= n) :
    forall us : List (AnnStack Gamma), (encAnnSubsPair n hn us).1 = us.map (encAnnGTree n hn)
  | [] => rfl
  | u :: us => congrArg (List.cons (encAnnGTree n hn u)) (encAnnSubsPair_eq_map n hn us)

/-- Unfolding equation for `encAnnGTree` on a valid empty stack. -/
theorem encAnnGTree_empty {Gamma : Type} (n : Nat) (hn : 1 <= n) {k : Nat} (hk : ValidStackOrd n k) :
    (encAnnGTree (Gamma := Gamma) n hn (.empty k)).term =
      Term.app (.bot (Fin.mk (k - 1) (sub_one_lt_of_pos_le hk.1 hk.2))) [] := by
  rw [encAnnGTree.eq_1]; split; rfl; next hnot => exact absurd hk hnot

/-- Unfolding equation for `encAnnGTree` on a valid non-empty stack node. -/
theorem encAnnGTree_node {Gamma : Type} (n : Nat) (hn : 1 <= n) {a : Gamma}
    {ann : AnnStack Gamma} {subs : List (AnnStack Gamma)} (h : ValidStackOrd n subs.length) :
    (encAnnGTree n hn (.node a ann subs)).term =
      Term.app (.node a (Fin.mk (subs.length - 1) (sub_one_lt_of_pos_le h.1 h.2)))
        ((encAnnGTree n hn ann).term :: (subs.map (encAnnGTree n hn)).map GTree.term) := by
  rw [encAnnGTree.eq_2]; split
  . dsimp only [GTree.mkApp, List.map_cons]; rw [encAnnSubsPair_eq_map]; rfl
  . next hnot => exact absurd h hnot

/-- Unfolding equation for `encAnnGTree` on a valid stack node at fixed arity `k = subs.length`. -/
theorem encAnnGTree_node_at {Gamma : Type} (n : Nat) (hn : 1 <= n) {a : Gamma}
    {ann : AnnStack Gamma} {subs : List (AnnStack Gamma)} {k : Nat}
    (hk : ValidStackOrd n k) (hlen : subs.length = k) :
    (encAnnGTree n hn (.node a ann subs)).term =
      Term.app (.node a (Fin.mk (k - 1) (sub_one_lt_of_pos_le hk.1 hk.2)))
        ((encAnnGTree n hn ann).term :: (subs.map (encAnnGTree n hn)).map GTree.term) := by
  subst hlen; exact encAnnGTree_node n hn hk

/-- Valid `AnnStack` trees have order matching `req`. -/
theorem encAnnGTree_order {Gamma : Type} {n req : Nat} (hn : 1 <= n) {s : AnnStack Gamma}
    (hs : IsValidAnnStack n req s) : (encAnnGTree n hn s).order = req := by
  cases s with
  | empty k =>
      have hk : ValidStackOrd n k := by rw [hs.2]; exact hs.1
      dsimp only [GTree.order]; rw [encAnnGTree_empty n hn hk]
      dsimp only [termOrder, annOrdSym]; rw [Nat.sub_add_cancel hk.1, hs.2]
  | node a ann subs =>
      have hlen : ValidStackOrd n subs.length := by rw [hs.2.1]; exact hs.1
      dsimp only [GTree.order]; rw [encAnnGTree_node n hn hlen]
      dsimp only [termOrder, annOrdSym]; rw [Nat.sub_add_cancel hlen.1, hs.2.1]

/- Mutually recursive injectivity of `encAnnGTree` on valid stacks and sub-stack lists. -/
mutual
  /-- Injectivity of `encAnnGTree` on valid stacks. -/
  theorem encAnnGTree_inj {Gamma : Type} {n : Nat} (hn : 1 <= n) :
      forall {s1 s2 : AnnStack Gamma} {r1 r2 : Nat},
        IsValidAnnStack n r1 s1 -> IsValidAnnStack n r2 s2 ->
        encAnnGTree n hn s1 = encAnnGTree n hn s2 -> s1 = s2
    | .empty k1, .empty k2, _, _, hs1, hs2, heq => by
        have ht := congrArg GTree.term heq
        have hk1 : ValidStackOrd n k1 := by rw [hs1.2]; exact hs1.1
        have hk2 : ValidStackOrd n k2 := by rw [hs2.2]; exact hs2.1
        rw [encAnnGTree_empty n hn hk1, encAnnGTree_empty n hn hk2] at ht
        injection ht with hsym
        have hval : k1 - 1 = k2 - 1 := annSym_bot_val hsym
        rw [<- Nat.sub_add_cancel hk1.1, <- Nat.sub_add_cancel hk2.1, hval]
    | .empty k1, .node _ _ subs2, _, _, hs1, hs2, heq => by
        have ht := congrArg GTree.term heq
        have hk1 : ValidStackOrd n k1 := by rw [hs1.2]; exact hs1.1
        have hlen2 : ValidStackOrd n subs2.length := by rw [hs2.2.1]; exact hs2.1
        rw [encAnnGTree_empty n hn hk1, encAnnGTree_node n hn hlen2] at ht; cases ht
    | .node _ _ subs1, .empty k2, _, _, hs1, hs2, heq => by
        have ht := congrArg GTree.term heq
        have hlen1 : ValidStackOrd n subs1.length := by rw [hs1.2.1]; exact hs1.1
        have hk2 : ValidStackOrd n k2 := by rw [hs2.2]; exact hs2.1
        rw [encAnnGTree_node n hn hlen1, encAnnGTree_empty n hn hk2] at ht; cases ht
    | .node a1 ann1 subs1, .node a2 ann2 subs2, _, _, hs1, hs2, heq => by
        have ht := congrArg GTree.term heq
        have hlen1 : ValidStackOrd n subs1.length := by rw [hs1.2.1]; exact hs1.1
        have hlen2 : ValidStackOrd n subs2.length := by rw [hs2.2.1]; exact hs2.1
        rw [encAnnGTree_node n hn hlen1, encAnnGTree_node n hn hlen2] at ht
        injection ht with hsym hch; injection hch with hannCh hsubsCh
        have haEq := (annSym_node_eq hsym).1
        have hannEq : ann1 = ann2 := encAnnGTree_inj hn hs1.2.2.2.1 hs2.2.2.2.1 (GTree.ext hannCh)
        have hsubsEq : subs1 = subs2 := encAnnSubs_inj hn hs1.2.2.2.2 hs2.2.2.2.2 hsubsCh
        rw [haEq, hannEq, hsubsEq]

  /-- Elementwise injectivity of encoded valid sub-stack lists. -/
  theorem encAnnSubs_inj {Gamma : Type} {n : Nat} (hn : 1 <= n) :
      forall {j : Nat} {us1 us2 : List (AnnStack Gamma)},
        IsValidAnnSubs n j us1 -> IsValidAnnSubs n j us2 ->
        (us1.map (encAnnGTree n hn)).map GTree.term = (us2.map (encAnnGTree n hn)).map GTree.term ->
        us1 = us2
    | _, [], [], _, _, _ => rfl
    | _, [], _ :: _, _, _, h => by cases h
    | _, _ :: _, [], _, _, h => by cases h
    | j, u1 :: us1, u2 :: us2, h1, h2, h => by
        simp only [List.map_cons, List.cons.injEq] at h
        rw [encAnnGTree_inj hn h1.1 h2.1 (GTree.ext h.1), encAnnSubs_inj hn h1.2 h2.2 h.2]
end

/-- Encode an `AnnConfig` `(p, s)` into an `AOTPSConfig (annOrdSym Gamma n) P`. -/
def encAnnCfg {Gamma P : Type} (H : AnnHOPDS Gamma P) (c : AnnConfig Gamma P) :
    AOTPSConfig (annOrdSym Gamma H.order) P :=
  (c.1, encAnnGTree H.order H.order_pos c.2)

/-- Compiled AOTPS rule for `pushLink k b` (`1 <= k <= n`, also covering `push1 b` at `k = 1`).
    Uses LHS var names `0` (`y_m`) and `1` (`x_1..x_n`). -/
def annPushLinkRule {Gamma P : Type} (n k : Nat) (hk1 : 1 <= k) (hkn : k <= n)
    (a b : Gamma) (m : Fin n) (src : P) (dst : List P) : AOTPSRule (annOrdSym Gamma n) P :=
  let hn1 : 1 <= n := Nat.le_trans hk1 hkn
  let nIdx : Fin n := Fin.mk (n - 1) (sub_one_lt_of_pos_le hn1 (Nat.le_refl n))
  let kIdx : Fin n := Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)
  let zeroIdx : Fin n := Fin.mk 0 hn1
  let ym : Term (AnnSym Gamma n) OVar := Term.var (OVar.mk (m.1 + 1) 0)
  { src := src
    lhs := RuleLHS.shallow (.node a nIdx) (ym :: varSeq 1 0 n)
    dst := dst
    rhs := Term.app (.node b nIdx)
      (Term.app (.node a kIdx) (ym :: varSeq 1 0 k) ::
        Term.app (.node a zeroIdx) (ym :: varSeq 1 0 1) ::
        varSeq 1 1 (n - 1)) }

/-- Compiled AOTPS rule for `pushCopy k` (`2 <= k <= n`). -/
def annPushCopyRule {Gamma P : Type} (n k : Nat) (hk2 : 2 <= k) (hkn : k <= n)
    (a : Gamma) (m : Fin n) (src : P) (dst : List P) : AOTPSRule (annOrdSym Gamma n) P :=
  let hk1 : 1 <= k := Nat.le_trans (by decide : 1 <= 2) hk2
  let hn1 : 1 <= n := Nat.le_trans hk1 hkn
  let nIdx : Fin n := Fin.mk (n - 1) (sub_one_lt_of_pos_le hn1 (Nat.le_refl n))
  let kIdx : Fin n := Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)
  let ym : Term (AnnSym Gamma n) OVar := Term.var (OVar.mk (m.1 + 1) 0)
  { src := src
    lhs := RuleLHS.shallow (.node a nIdx) (ym :: varSeq 1 0 n)
    dst := dst
    rhs := Term.app (.node a nIdx)
      (ym :: (varSeq 1 0 (k - 1) ++
        [Term.app (.node a kIdx) (ym :: varSeq 1 0 k)] ++
        varSeq 1 k (n - k))) }

/-- Compiled AOTPS rule for `popHigher k` (`2 <= k <= n`, also covering `pop1` at `k = 1`).
    Uses LHS var names `0` (`y_m`), `1` (`x_1..x_n`), `2` (`z_1..z_{k-1}`), `3` (`z'_m1`). -/
def annPopRule {Gamma P : Type} (n k : Nat) (hk1 : 1 <= k) (hkn : k <= n)
    (a b : Gamma) (m m1 : Fin n) (src : P) (dst : List P) : AOTPSRule (annOrdSym Gamma n) P :=
  let hn1 : 1 <= n := Nat.le_trans hk1 hkn
  let nIdx : Fin n := Fin.mk (n - 1) (sub_one_lt_of_pos_le hn1 (Nat.le_refl n))
  let kIdx : Fin n := Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)
  let ym : Term (AnnSym Gamma n) OVar := Term.var (OVar.mk (m.1 + 1) 0)
  let zm1 : Term (AnnSym Gamma n) OVar := Term.var (OVar.mk (m1.1 + 1) 3)
  { src := src
    lhs := RuleLHS.deep (.node a nIdx)
      (zm1 :: varSeq 2 0 (k - 1)) (.node b kIdx) (ym :: varSeq 1 0 k) (varSeq 1 k (n - k))
    dst := dst
    rhs := Term.app (.node b nIdx) (ym :: varSeq 1 0 n) }

/-- Compiled AOTPS rule for `collapse k` (`1 <= k <= n`).
    Uses LHS var names `0` (`y_m`), `1` (`x_1..x_n`), `2` (`z_1..z_k`). -/
def annCollapseRule {Gamma P : Type} (n k : Nat) (hk1 : 1 <= k) (hkn : k <= n)
    (a b : Gamma) (m : Fin n) (src : P) (dst : List P) : AOTPSRule (annOrdSym Gamma n) P :=
  let hn1 : 1 <= n := Nat.le_trans hk1 hkn
  let nIdx : Fin n := Fin.mk (n - 1) (sub_one_lt_of_pos_le hn1 (Nat.le_refl n))
  let kIdx : Fin n := Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)
  let ym : Term (AnnSym Gamma n) OVar := Term.var (OVar.mk (m.1 + 1) 0)
  { src := src
    lhs := RuleLHS.deep (.node a nIdx)
      [] (.node b kIdx) (ym :: varSeq 1 0 k) (varSeq 2 0 k ++ varSeq 1 k (n - k))
    dst := dst
    rhs := Term.app (.node b nIdx) (ym :: varSeq 1 0 n) }

/-- Helper: `ym :: varSeq 1 0 len` variable list is duplicate-free. -/
private theorem nodup_ym_varSeq (m len : Nat) :
    (OVar.mk (m + 1) 0 :: (List.range len).map (fun off => OVar.mk (0 + off + 1) 1)).Nodup := by
  refine List.nodup_cons.mpr (And.intro ?_ (nodup_varSeq_vars_enc 1 0 len))
  intro hm; match List.mem_map.mp hm with | Exists.intro _ (And.intro _ he) => cases (congrArg OVar.name he)

/-- Helper: variable disjointness between distinct `OVar.name` sequences. -/
private theorem disj_varSeq_names {n1 n2 s1 l1 s2 l2 : Nat} (hne : n1 != n2)
    (x y : OVar)
    (hx : Membership.mem ((List.range l1).map (fun off => OVar.mk (s1 + off + 1) n1)) x)
    (hy : Membership.mem ((List.range l2).map (fun off => OVar.mk (s2 + off + 1) n2)) y)
    (heq : x = y) : False := by
  subst heq
  match List.mem_map.mp hx, List.mem_map.mp hy with
  | Exists.intro _ (And.intro _ he1), Exists.intro _ (And.intro _ he2) =>
      have hn := congrArg OVar.name (he1.trans he2.symm); dsimp only at hn; simp [hn] at hne

/-- Helper: variable disjointness between `varSeq name 0 k` and `varSeq name k len2`. -/
private theorem disj_varSeq_split (name k len1 len2 : Nat)
    (x y : OVar)
    (hx : Membership.mem ((List.range len1).map (fun off => OVar.mk (0 + off + 1) name)) x)
    (hy : Membership.mem ((List.range len2).map (fun off => OVar.mk (k + off + 1) name)) y)
    (hle : len1 <= k) (heq : x = y) : False := by
  subst heq
  match List.mem_map.mp hx, List.mem_map.mp hy with
  | Exists.intro o1 (And.intro ho1 he1), Exists.intro o2 (And.intro _ he2) =>
      rw [List.mem_range] at ho1
      have ho := Nat.succ.inj (congrArg OVar.order (he1.trans he2.symm))
      rw [Nat.zero_add] at ho
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ho1 (Nat.le_trans hle (Nat.le_add_right k o2))) ho

/-- Helper: `RelGround` for `varSeq 2 start len` against `ym :: varSeq 1 0 n`. -/
private theorem relGround_varSeq2_against_rhs {Sigma : Type} (m start len n : Nat) (b : Sigma)
    (u : Term Sigma OVar) (hu : Membership.mem (varSeq 2 start len) u) :
    RelGround u (Term.app b (Term.var (OVar.mk (m + 1) 0) :: varSeq 1 0 n)) := by
  dsimp only [varSeq] at hu
  match List.mem_map.mp hu with
  | Exists.intro _ (And.intro _ he) =>
      subst he; rw [relGround_var_iff_enc]; intro hhas
      simp only [Term.hasVar, Term.varList_app, List.flatMap_cons, Term.varList_var,
        varSeq_varList_enc, List.cons_append, List.nil_append, List.mem_cons] at hhas
      cases hhas with
      | inl h => cases (congrArg OVar.name h)
      | inr h => match List.mem_map.mp h with | Exists.intro _ (And.intro _ he2) => cases (congrArg OVar.name he2)

/-- Compile an `AnnOp` into its list of equivalent flat AOTPS rules (`Section 4.2`). -/
def annRulesForOp {Gamma P : Type} [FinAlpha Gamma] (n : Nat) (hn : 1 <= n)
    (top : Gamma) (src : P) (dst : List P) :
    (op : AnnOp Gamma) -> op.WellFormed n -> List (AOTPSRule (annOrdSym Gamma n) P)
  | .push1 b, _ =>
      (finPosList n).map (fun m => annPushLinkRule n 1 (Nat.le_refl 1) hn top b m src dst)
  | .pop1, _ =>
      (finPosList n).flatMap (fun m => (finPosList n).flatMap (fun m1 =>
        FinAlpha.univ.map (fun b => annPopRule n 1 (Nat.le_refl 1) hn top b m m1 src dst)))
  | .pushLink k b, hwf =>
      (finPosList n).map (fun m => annPushLinkRule n k hwf.1 hwf.2 top b m src dst)
  | .pushCopy k, hwf =>
      (finPosList n).map (fun m => annPushCopyRule n k hwf.1 hwf.2 top m src dst)
  | .popHigher k, hwf =>
      (finPosList n).flatMap (fun m => (finPosList n).flatMap (fun m1 =>
        FinAlpha.univ.map (fun b =>
          annPopRule n k (Nat.le_trans (by decide : 1 <= 2) hwf.1) hwf.2 top b m m1 src dst)))
  | .collapse k, hwf =>
      (finPosList n).flatMap (fun m =>
        FinAlpha.univ.map (fun b => annCollapseRule n k hwf.1 hwf.2 top b m src dst))

/-- Compile a single `AnnRule` into its list of equivalent flat AOTPS rules (`Section 4.2`). -/
def annRulesForRule {Gamma P : Type} [FinAlpha Gamma] (n : Nat) (hn : 1 <= n)
    (rl : AnnRule Gamma P) (hwf : rl.op.WellFormed n) :
    List (AOTPSRule (annOrdSym Gamma n) P) :=
  annRulesForOp n hn rl.top rl.src rl.dst rl.op hwf

/-- Property bundle satisfied by every compiled rule in `annToAOTPS`. -/
def AnnRuleProps {Gamma P : Type} (n : Nat) (hn1 : 1 <= n) (top : Gamma) (src : P) (dst : List P)
    (rl' : AOTPSRule (annOrdSym Gamma n) P) : Prop :=
  rl'.WellFormed n /\ rl'.lhs.isFlat = true /\ rl'.src = src /\ rl'.dst = dst /\
  (forall x : OVar, rl'.lhs.toTerm.hasVar x -> 1 <= x.order) /\
  rl'.lhs.rootSym = .node top (Fin.mk (n - 1) (sub_one_lt_of_pos_le hn1 (Nat.le_refl n)))

/-- Helper: order bounds `1 <= x.order <= n` for `x in ym :: varSeq 1 0 n`. -/
private theorem varSeq_ym_ord_bounds {m len n : Nat} (hb : len <= n) (x : OVar)
    (hx : Membership.mem
      (OVar.mk (m + 1) 0 :: (List.range len).map (fun off => OVar.mk (0 + off + 1) 1)) x)
    (hm : m < n) : 1 <= x.order /\ x.order <= n := by
  cases List.mem_cons.mp hx with
  | inl he => subst he; exact And.intro (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_of_lt hm)
  | inr ht => exact varSeq_ord_bounds_enc (by rw [Nat.zero_add]; exact hb) x ht

/-- Helper: `Term.WellArity` for `AnnSym.node a kIdx (ym :: varSeq 1 0 k)`. -/
private theorem annNodeK_varSeq_wellArity {Gamma : Type} (n k : Nat) (hk1 : 1 <= k) (hkn : k <= n)
    (a : Gamma) (m : Fin n) :
    (Term.app (.node a (Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)))
      (Term.var (OVar.mk (m.1 + 1) 0) :: varSeq 1 0 k)).WellArity (annOrdSym Gamma n).rank := by
  refine Term.WellArity.app (by
    dsimp only [annOrdSym]; rw [List.length_cons, varSeq_length_enc]
    exact (pred_add_two_eq_add_one hk1).symm)
    (fun u hu => by cases List.mem_cons.mp hu with
      | inl h => subst h; exact Term.WellArity.var _
      | inr ht => exact wellArity_varSeq_enc _ 1 0 k u ht)

/-- Helper: outer `IsVarOrRelGround` for `ym :: varSeq 1 0 len`. -/
private theorem varOrRel_ym_varSeq {Sigma : Type} (m len : Nat) (r : Term Sigma OVar)
    (u : Term Sigma OVar)
    (hu : Membership.mem (Term.var (OVar.mk (m + 1) 0) :: varSeq 1 0 len) u) :
    IsVarOrRelGround u r := by
  cases List.mem_cons.mp hu with
  | inl h => subst h; exact Or.inl (Exists.intro _ rfl)
  | inr ht => exact varOrRel_varSeq_enc 1 0 len r u ht

/-- Helper: membership lifting from `varSeq 1 start len` into `ym :: varSeq 1 0 n`. -/
private theorem mem_varSeq_sub_ym {m start len n : Nat} (hb : start + len <= n) {x : OVar}
    (hx : Membership.mem ((List.range len).map (fun off => OVar.mk (start + off + 1) 1)) x) :
    Membership.mem
      (OVar.mk (m + 1) 0 :: (List.range n).map (fun off => OVar.mk (0 + off + 1) 1)) x := by
  match List.mem_map.mp hx with
  | Exists.intro off (And.intro hoff he) =>
      rw [List.mem_range] at hoff; subst he
      refine List.mem_cons_of_mem _
        (List.mem_map.mpr (Exists.intro (start + off) (And.intro ?_ ?_)))
      . rw [List.mem_range]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff start) hb
      . rw [Nat.zero_add]

/-- Helper: flatness, arity, linearity, var order, and LHS `IsVarOrRelGround`. -/
private theorem annShallowLhs_props {Gamma : Type} (n : Nat) (hn1 : 1 <= n)
    (a : Gamma) (m : Fin n) (rhs : Term (AnnSym Gamma n) OVar) :
    let nIdx : Fin n := Fin.mk (n - 1) (sub_one_lt_of_pos_le hn1 (Nat.le_refl n))
    let ym : Term (AnnSym Gamma n) OVar := Term.var (OVar.mk (m.1 + 1) 0)
    let lhs := RuleLHS.shallow (.node a nIdx) (ym :: varSeq 1 0 n)
    lhs.toTerm.WellArity (annOrdSym Gamma n).rank /\
    IsLinearTerm lhs.toTerm /\
    (forall x : OVar, lhs.toTerm.hasVar x -> 1 <= x.order /\ x.order <= n) /\
    lhs.isFlat = true /\
    (forall u : Term (AnnSym Gamma n) OVar,
      Membership.mem (ym :: varSeq 1 0 n) u -> IsVarOrRelGround u rhs) := by
  refine And.intro (annNodeK_varSeq_wellArity n n hn1 (Nat.le_refl n) a m)
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (fun u hu => varOrRel_ym_varSeq m.1 n rhs u hu))))
  . simp only [IsLinearTerm, RuleLHS.toTerm, Term.varList_app, List.flatMap_cons,
      Term.varList_var, varSeq_varList_enc, List.cons_append, List.nil_append]
    exact nodup_ym_varSeq m.1 n
  . intro x hx
    simp only [Term.hasVar, RuleLHS.toTerm, Term.varList_app, List.flatMap_cons,
      Term.varList_var, varSeq_varList_enc, List.cons_append, List.nil_append] at hx
    exact varSeq_ym_ord_bounds (Nat.le_refl n) x hx m.isLt
  . dsimp only [RuleLHS.isFlat]; rw [List.all_cons, Term.isVar]; exact all_isVar_varSeq_enc 1 0 n

/-- Soundness bundle for `annPushLinkRule`. -/
theorem annPushLinkRule_props {Gamma P : Type} (n k : Nat) (hk1 : 1 <= k) (hkn : k <= n)
    (a b : Gamma) (m : Fin n) (src : P) (dst : List P) :
    AnnRuleProps n (Nat.le_trans hk1 hkn) a src dst (annPushLinkRule n k hk1 hkn a b m src dst) := by
  have hn1 : 1 <= n := Nat.le_trans hk1 hkn
  have hbase := annShallowLhs_props n hn1 a m (annPushLinkRule n k hk1 hkn a b m src dst).rhs
  refine And.intro (And.intro hbase.1 (And.intro ?_ (And.intro hbase.2.1
    (And.intro ?_ (And.intro (fun x hx => (hbase.2.2.1 x hx).2) hbase.2.2.2.2)))))
    (And.intro hbase.2.2.2.1 (And.intro rfl (And.intro rfl
      (And.intro (fun x hx => (hbase.2.2.1 x hx).1) rfl))))
  . refine Term.WellArity.app ?_ (fun u hu => ?_)
    . dsimp only [annPushLinkRule, annOrdSym]
      rw [List.length_cons, List.length_cons, varSeq_length_enc]
    . cases List.mem_cons.mp hu with
      | inl h => subst h; exact annNodeK_varSeq_wellArity n k hk1 hkn a m
      | inr ht =>
          cases List.mem_cons.mp ht with
          | inl h => subst h; exact annNodeK_varSeq_wellArity n 1 (Nat.le_refl 1) hn1 a m
          | inr htt => exact wellArity_varSeq_enc _ 1 1 (n - 1) u htt
  . intro x hx
    simp only [annPushLinkRule, Term.hasVar, RuleLHS.toTerm, Term.varList_app,
      List.flatMap_cons, Term.varList_var, varSeq_varList_enc,
      List.cons_append, List.nil_append] at hx |-
    cases List.mem_cons.mp hx with
    | inl hm => subst hm; exact List.mem_cons_self
    | inr hx1 =>
        rcases List.mem_append.mp hx1 with ht | hx2
        . exact mem_varSeq_sub_ym (by rw [Nat.zero_add]; exact hkn) ht
        . cases List.mem_cons.mp hx2 with
          | inl hm => subst hm; exact List.mem_cons_self
          | inr hx3 =>
              rcases List.mem_append.mp hx3 with ht1 | ht2
              . exact mem_varSeq_sub_ym hn1 ht1
              . exact mem_varSeq_sub_ym (by rw [Nat.add_sub_of_le hn1]; exact Nat.le_refl n) ht2

/-- Soundness bundle for `annPushCopyRule`. -/
theorem annPushCopyRule_props {Gamma P : Type} (n k : Nat) (hk2 : 2 <= k) (hkn : k <= n)
    (a : Gamma) (m : Fin n) (src : P) (dst : List P) :
    let hk1 : 1 <= k := Nat.le_trans (by decide : 1 <= 2) hk2
    AnnRuleProps n (Nat.le_trans hk1 hkn) a src dst (annPushCopyRule n k hk2 hkn a m src dst) := by
  have hk1 : 1 <= k := Nat.le_trans (by decide : 1 <= 2) hk2
  have hn1 : 1 <= n := Nat.le_trans hk1 hkn
  have hbase := annShallowLhs_props n hn1 a m (annPushCopyRule n k hk2 hkn a m src dst).rhs
  refine And.intro (And.intro hbase.1 (And.intro ?_ (And.intro hbase.2.1
    (And.intro ?_ (And.intro (fun x hx => (hbase.2.2.1 x hx).2) hbase.2.2.2.2)))))
    (And.intro hbase.2.2.2.1 (And.intro rfl (And.intro rfl
      (And.intro (fun x hx => (hbase.2.2.1 x hx).1) rfl))))
  . refine Term.WellArity.app ?_ (fun u hu => ?_)
    . dsimp only [annPushCopyRule, annOrdSym]
      rw [List.length_cons, List.length_append, List.length_append, List.length_singleton,
        varSeq_length_enc, varSeq_length_enc,
        Nat.sub_add_cancel hk1, Nat.add_sub_of_le hkn]
      exact (pred_add_two_eq_add_one hn1).symm
    . cases List.mem_cons.mp hu with
      | inl h => subst h; exact Term.WellArity.var _
      | inr ht =>
          rcases List.mem_append.mp ht with ht12 | ht3
          . rcases List.mem_append.mp ht12 with ht1 | ht2
            . exact wellArity_varSeq_enc _ 1 0 (k - 1) u ht1
            . cases List.mem_singleton.mp ht2; exact annNodeK_varSeq_wellArity n k hk1 hkn a m
          . exact wellArity_varSeq_enc _ 1 k (n - k) u ht3
  . intro x hx
    simp only [annPushCopyRule, Term.hasVar, RuleLHS.toTerm, Term.varList_app,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      Term.varList_var, varSeq_varList_enc,
      List.cons_append, List.nil_append, List.append_nil] at hx |-
    cases List.mem_cons.mp hx with
    | inl hm => subst hm; exact List.mem_cons_self
    | inr ht =>
        rcases List.mem_append.mp ht with ht12 | ht3
        . rcases List.mem_append.mp ht12 with ht1 | ht2
          . exact mem_varSeq_sub_ym (by rw [Nat.zero_add]; exact Nat.le_trans (Nat.sub_le k 1) hkn) ht1
          . cases List.mem_cons.mp ht2 with
            | inl hm => subst hm; exact List.mem_cons_self
            | inr hk => exact mem_varSeq_sub_ym (by rw [Nat.zero_add]; exact hkn) hk
        . exact mem_varSeq_sub_ym (by rw [Nat.add_sub_of_le hkn]; exact Nat.le_refl n) ht3

/-- Soundness bundle for `annPopRule`. -/
theorem annPopRule_props {Gamma P : Type} (n k : Nat) (hk1 : 1 <= k) (hkn : k <= n)
    (a b : Gamma) (m m1 : Fin n) (src : P) (dst : List P) :
    AnnRuleProps n (Nat.le_trans hk1 hkn) a src dst (annPopRule n k hk1 hkn a b m m1 src dst) := by
  have hn1 : 1 <= n := Nat.le_trans hk1 hkn
  refine And.intro (And.intro ?_ (And.intro (annNodeK_varSeq_wellArity n n hn1 (Nat.le_refl n) b m)
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
    (And.intro ?_ (And.intro rfl (And.intro rfl (And.intro ?_ rfl))))
  . refine Term.WellArity.app ?_ (fun u hu => ?_)
    . dsimp only [annPopRule, RuleLHS.toTerm, annOrdSym]
      rw [List.length_append, List.length_append, List.length_cons, List.length_singleton,
        varSeq_length_enc, varSeq_length_enc,
        Nat.sub_add_cancel hk1, Nat.add_right_comm k 1 (n - k), Nat.add_sub_of_le hkn]
      exact (pred_add_two_eq_add_one hn1).symm
    . rcases List.mem_append.mp hu with h12 | h3
      . rcases List.mem_append.mp h12 with h1 | h2
        . cases List.mem_cons.mp h1 with
          | inl hm => subst hm; exact Term.WellArity.var _
          | inr ht => exact wellArity_varSeq_enc _ 2 0 (k - 1) u ht
        . cases List.mem_singleton.mp h2; exact annNodeK_varSeq_wellArity n k hk1 hkn b m
      . exact wellArity_varSeq_enc _ 1 k (n - k) u h3
  . simp only [IsLinearTerm, annPopRule, RuleLHS.toTerm, Term.varList_app,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      Term.varList_var, varSeq_varList_enc, List.append_nil]
    have hnd2 : (OVar.mk (m1.1 + 1) 3 ::
        (List.range (k - 1)).map (fun off => OVar.mk (0 + off + 1) 2)).Nodup := by
      refine List.nodup_cons.mpr (And.intro ?_ (nodup_varSeq_vars_enc 2 0 (k - 1)))
      intro hm
      match List.mem_map.mp hm with
      | Exists.intro _ (And.intro _ he) => cases (congrArg OVar.name he)
    have hnd1 : ((OVar.mk (m.1 + 1) 0 :: (List.range k).map (fun off => OVar.mk (0 + off + 1) 1)) ++
        (List.range (n - k)).map (fun off => OVar.mk (k + off + 1) 1)).Nodup := by
      refine List.nodup_append.mpr (And.intro (nodup_ym_varSeq m.1 k)
        (And.intro (nodup_varSeq_vars_enc 1 k (n - k)) (fun x hx y hy heq => ?_)))
      cases List.mem_cons.mp hx with
      | inl hm =>
          subst hm; subst heq
          match List.mem_map.mp hy with
          | Exists.intro _ (And.intro _ he) => cases (congrArg OVar.name he)
      | inr hx' => exact disj_varSeq_split 1 k k (n - k) x y hx' hy (Nat.le_refl k) heq
    rw [List.append_assoc]
    refine List.nodup_append.mpr (And.intro hnd2 (And.intro hnd1 (fun x hx y hy heq => ?_)))
    subst heq
    rcases List.mem_cons.mp hx with hx3 | hx2
    . subst hx3
      rcases List.mem_append.mp hy with hy01 | hy1b
      . rcases List.mem_cons.mp hy01 with hy0 | hy1a
        . cases (congrArg OVar.name hy0)
        . match List.mem_map.mp hy1a with
          | Exists.intro _ (And.intro _ he) => cases (congrArg OVar.name he)
      . match List.mem_map.mp hy1b with
        | Exists.intro _ (And.intro _ he) => cases (congrArg OVar.name he)
    . rcases List.mem_append.mp hy with hy01 | hy1b
      . rcases List.mem_cons.mp hy01 with hy0 | hy1a
        . subst hy0
          match List.mem_map.mp hx2 with
          | Exists.intro _ (And.intro _ he) => cases (congrArg OVar.name he)
        . exact disj_varSeq_names (by decide : (2 != 1) = true) x x hx2 hy1a rfl
      . exact disj_varSeq_names (by decide : (2 != 1) = true) x x hx2 hy1b rfl
  . intro x hx
    simp only [annPopRule, Term.hasVar, RuleLHS.toTerm, Term.varList_app,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      Term.varList_var, varSeq_varList_enc, List.append_nil] at hx |-
    cases List.mem_cons.mp hx with
    | inl hm => subst hm; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    | inr ht =>
        match List.mem_map.mp ht with
        | Exists.intro off (And.intro hoff he) =>
            rw [List.mem_range] at hoff; subst he
            cases Nat.lt_or_ge off k with
            | inl hlt =>
                refine List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _
                  (List.mem_map.mpr (Exists.intro off
                    (And.intro (List.mem_range.mpr hlt) (by rw [Nat.zero_add]))))))
            | inr hge =>
                refine List.mem_append_right _
                  (List.mem_map.mpr (Exists.intro (off - k) (And.intro ?_ ?_)))
                . rw [List.mem_range]
                  exact Nat.sub_lt_left_of_lt_add hge
                    (by rw [Nat.add_sub_of_le hkn]; exact hoff)
                . rw [Nat.add_sub_cancel' hge, Nat.zero_add]
  . intro x hx
    simp only [annPopRule, Term.hasVar, RuleLHS.toTerm, Term.varList_app,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      Term.varList_var, varSeq_varList_enc, List.append_nil] at hx
    rcases List.mem_append.mp hx with h12 | hright
    . rcases List.mem_append.mp h12 with hleft | hmid
      . cases List.mem_cons.mp hleft with
        | inl hm => subst hm; exact Nat.succ_le_of_lt m1.isLt
        | inr ht =>
            exact (varSeq_ord_bounds_enc (by rw [Nat.zero_add]; exact Nat.le_trans (Nat.sub_le k 1) hkn) x ht).2
      . exact (varSeq_ym_ord_bounds hkn x hmid m.isLt).2
    . exact (varSeq_ord_bounds_enc (by rw [Nat.add_sub_of_le hkn]; exact Nat.le_refl n) x hright).2
  . refine And.intro (fun u hu => ?_) (And.intro (fun v hv => ?_) (fun u hu hord => ?_))
    . rcases List.mem_append.mp hu with hleft | hright
      . cases List.mem_cons.mp hleft with
        | inl hm => subst hm; exact Or.inl (Exists.intro _ rfl)
        | inr ht => exact varOrRel_varSeq_enc 2 0 (k - 1) _ u ht
      . exact varOrRel_varSeq_enc 1 k (n - k) _ u hright
    . exact varOrRel_ym_varSeq m.1 k _ v hv
    . rcases List.mem_append.mp hu with hleft | hright
      . cases List.mem_cons.mp hleft with
        | inl hm =>
            subst hm; rw [relGround_var_iff_enc]; intro hhas
            simp only [annPopRule, Term.hasVar, Term.varList_app, List.flatMap_cons,
              Term.varList_var, varSeq_varList_enc, List.cons_append, List.nil_append] at hhas
            cases List.mem_cons.mp hhas with
            | inl h => cases (congrArg OVar.name h)
            | inr ht =>
                match List.mem_map.mp ht with
                | Exists.intro _ (And.intro _ he) => cases (congrArg OVar.name he)
        | inr ht => exact relGround_varSeq2_against_rhs m.1 0 (k - 1) n _ u ht
      . dsimp only [varSeq] at hright
        match List.mem_map.mp hright with
        | Exists.intro off (And.intro _ he) =>
            subst he; dsimp only [termOrder, annOrdSym] at hord
            rw [Nat.sub_add_cancel hk1] at hord
            exact absurd (Nat.lt_of_lt_of_le (Nat.succ_le_succ (Nat.le_add_right k off)) hord)
              (Nat.lt_irrefl _)
  . dsimp only [annPopRule, RuleLHS.isFlat]
    have h1 :
        (Term.var (OVar.mk (m1.1 + 1) 3) ::
          varSeq (Sigma := AnnSym Gamma n) 2 0 (k - 1)).all Term.isVar = true := by
      rw [List.all_cons, Term.isVar]; exact all_isVar_varSeq_enc 2 0 (k - 1)
    have h2 :
        (Term.var (OVar.mk (m.1 + 1) 0) ::
          varSeq (Sigma := AnnSym Gamma n) 1 0 k).all Term.isVar = true := by
      rw [List.all_cons, Term.isVar]; exact all_isVar_varSeq_enc 1 0 k
    have h3 : (varSeq (Sigma := AnnSym Gamma n) 1 k (n - k)).all Term.isVar = true :=
      all_isVar_varSeq_enc 1 k (n - k)
    rw [h1, h2, h3]; rfl
  . intro x hx
    simp only [annPopRule, Term.hasVar, RuleLHS.toTerm, Term.varList_app,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      Term.varList_var, varSeq_varList_enc, List.append_nil] at hx
    rcases List.mem_append.mp hx with h12 | hright
    . rcases List.mem_append.mp h12 with hleft | hmid
      . cases List.mem_cons.mp hleft with
        | inl hm => subst hm; exact Nat.succ_le_succ (Nat.zero_le _)
        | inr ht =>
            exact (varSeq_ord_bounds_enc (by rw [Nat.zero_add]; exact Nat.le_trans (Nat.sub_le k 1) hkn) x ht).1
      . exact (varSeq_ym_ord_bounds hkn x hmid m.isLt).1
    . exact (varSeq_ord_bounds_enc (by rw [Nat.add_sub_of_le hkn]; exact Nat.le_refl n) x hright).1

/-- Soundness bundle for `annCollapseRule`. -/
theorem annCollapseRule_props {Gamma P : Type} (n k : Nat) (hk1 : 1 <= k) (hkn : k <= n)
    (a b : Gamma) (m : Fin n) (src : P) (dst : List P) :
    AnnRuleProps n (Nat.le_trans hk1 hkn) a src dst (annCollapseRule n k hk1 hkn a b m src dst) := by
  have hn1 : 1 <= n := Nat.le_trans hk1 hkn
  refine And.intro (And.intro ?_ (And.intro (annNodeK_varSeq_wellArity n n hn1 (Nat.le_refl n) b m)
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
    (And.intro ?_ (And.intro rfl (And.intro rfl (And.intro ?_ rfl))))
  . refine Term.WellArity.app ?_ (fun u hu => ?_)
    . dsimp only [annCollapseRule, RuleLHS.toTerm, annOrdSym]
      rw [List.nil_append, List.singleton_append, List.length_cons, List.length_append,
        varSeq_length_enc, varSeq_length_enc, Nat.add_sub_of_le hkn]
      exact (pred_add_two_eq_add_one hn1).symm
    . rw [List.nil_append, List.singleton_append] at hu
      cases List.mem_cons.mp hu with
      | inl h => subst h; exact annNodeK_varSeq_wellArity n k hk1 hkn b m
      | inr ht =>
          rcases List.mem_append.mp ht with ht1 | ht2
          . exact wellArity_varSeq_enc _ 2 0 k u ht1
          . exact wellArity_varSeq_enc _ 1 k (n - k) u ht2
  . simp only [IsLinearTerm, annCollapseRule, RuleLHS.toTerm, Term.varList_app,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      Term.varList_var, varSeq_varList_enc, List.nil_append, List.append_nil]
    have hndR : ((List.range k).map (fun off => OVar.mk (0 + off + 1) 2) ++
        (List.range (n - k)).map (fun off => OVar.mk (k + off + 1) 1)).Nodup := by
      refine List.nodup_append.mpr (And.intro (nodup_varSeq_vars_enc 2 0 k)
        (And.intro (nodup_varSeq_vars_enc 1 k (n - k)) (fun x hx y hy heq =>
          disj_varSeq_names (by decide : (2 != 1) = true) x y hx hy heq)))
    refine List.nodup_append.mpr (And.intro (nodup_ym_varSeq m.1 k)
      (And.intro hndR (fun x hx y hy heq => ?_)))
    subst heq
    rcases List.mem_append.mp hy with hy2 | hy1
    . rcases List.mem_cons.mp hx with hx0 | hx1
      . subst hx0
        match List.mem_map.mp hy2 with
        | Exists.intro _ (And.intro _ he) => cases (congrArg OVar.name he)
      . exact disj_varSeq_names (by decide : (1 != 2) = true) x x hx1 hy2 rfl
    . rcases List.mem_cons.mp hx with hx0 | hx1
      . subst hx0
        match List.mem_map.mp hy1 with
        | Exists.intro _ (And.intro _ he) => cases (congrArg OVar.name he)
      . exact disj_varSeq_split 1 k k (n - k) x x hx1 hy1 (Nat.le_refl k) rfl
  . intro x hx
    simp only [annCollapseRule, Term.hasVar, RuleLHS.toTerm, Term.varList_app,
      List.flatMap_append, List.flatMap_cons,
      Term.varList_var, varSeq_varList_enc, List.nil_append,
      List.singleton_append] at hx |-
    cases List.mem_cons.mp hx with
    | inl hm => subst hm; exact List.mem_cons_self
    | inr ht =>
        match List.mem_map.mp ht with
        | Exists.intro off (And.intro hoff he) =>
            rw [List.mem_range] at hoff; subst he
            cases Nat.lt_or_ge off k with
            | inl hlt =>
                refine List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_map.mpr (Exists.intro off
                    (And.intro (List.mem_range.mpr hlt) (by rw [Nat.zero_add])))))
            | inr hge =>
                refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
                  (List.mem_map.mpr (Exists.intro (off - k) (And.intro ?_ ?_)))))
                . rw [List.mem_range]
                  exact Nat.sub_lt_left_of_lt_add hge
                    (by rw [Nat.add_sub_of_le hkn]; exact hoff)
                . rw [Nat.add_sub_cancel' hge, Nat.zero_add]
  . intro x hx
    simp only [annCollapseRule, Term.hasVar, RuleLHS.toTerm, Term.varList_app,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      Term.varList_var, varSeq_varList_enc, List.nil_append, List.append_nil] at hx
    rcases List.mem_append.mp hx with hmid | hright
    . exact (varSeq_ym_ord_bounds hkn x hmid m.isLt).2
    . rcases List.mem_append.mp hright with h2 | h1
      . exact (varSeq_ord_bounds_enc (by rw [Nat.zero_add]; exact hkn) x h2).2
      . exact (varSeq_ord_bounds_enc (by rw [Nat.add_sub_of_le hkn]; exact Nat.le_refl n) x h1).2
  . refine And.intro (fun u hu => ?_) (And.intro (fun v hv => ?_) (fun u hu hord => ?_))
    . rw [List.nil_append] at hu
      rcases List.mem_append.mp hu with h2 | h1
      . exact varOrRel_varSeq_enc 2 0 k _ u h2
      . exact varOrRel_varSeq_enc 1 k (n - k) _ u h1
    . exact varOrRel_ym_varSeq m.1 k _ v hv
    . rw [List.nil_append] at hu
      rcases List.mem_append.mp hu with h2 | h1
      . exact relGround_varSeq2_against_rhs m.1 0 k n _ u h2
      . dsimp only [varSeq] at h1
        match List.mem_map.mp h1 with
        | Exists.intro off (And.intro _ he) =>
            subst he; dsimp only [termOrder, annOrdSym] at hord
            rw [Nat.sub_add_cancel hk1] at hord
            exact absurd (Nat.lt_of_lt_of_le (Nat.succ_le_succ (Nat.le_add_right k off)) hord)
              (Nat.lt_irrefl _)
  . dsimp only [annCollapseRule, RuleLHS.isFlat]
    have h1 :
        (Term.var (OVar.mk (m.1 + 1) 0) :: varSeq (Sigma := AnnSym Gamma n) 1 0 k).all Term.isVar =
        true := by rw [List.all_cons, Term.isVar]; exact all_isVar_varSeq_enc 1 0 k
    have h2 :
        (varSeq (Sigma := AnnSym Gamma n) 2 0 k ++
          varSeq (Sigma := AnnSym Gamma n) 1 k (n - k)).all Term.isVar = true := by
      rw [List.all_append, all_isVar_varSeq_enc 2 0 k, all_isVar_varSeq_enc 1 k (n - k)]; rfl
    rw [h1, h2]; rfl
  . intro x hx
    simp only [annCollapseRule, Term.hasVar, RuleLHS.toTerm, Term.varList_app,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      Term.varList_var, varSeq_varList_enc, List.nil_append, List.append_nil] at hx
    rcases List.mem_append.mp hx with hmid | hright
    . exact (varSeq_ym_ord_bounds hkn x hmid m.isLt).1
    . rcases List.mem_append.mp hright with h2 | h1
      . exact (varSeq_ord_bounds_enc (by rw [Nat.zero_add]; exact hkn) x h2).1
      . exact (varSeq_ord_bounds_enc (by rw [Nat.add_sub_of_le hkn]; exact Nat.le_refl n) x h1).1

/-- Soundness bundle for `annRulesForOp`. -/
theorem annRulesForOp_props {Gamma P : Type} [FinAlpha Gamma] (n : Nat) (hn : 1 <= n)
    (top : Gamma) (src : P) (dst : List P) :
    forall (op : AnnOp Gamma) (hwf : op.WellFormed n) (rl' : AOTPSRule (annOrdSym Gamma n) P),
      Membership.mem (annRulesForOp n hn top src dst op hwf) rl' ->
      AnnRuleProps n hn top src dst rl'
  | .push1 b, _, rl', hmem => by
      match List.mem_map.mp hmem with
      | Exists.intro m (And.intro _ he) =>
          subst he; exact annPushLinkRule_props n 1 (Nat.le_refl 1) hn top b m src dst
  | .pop1, _, rl', hmem => by
      match List.mem_flatMap.mp hmem with
      | Exists.intro m (And.intro _ hm1) =>
          match List.mem_flatMap.mp hm1 with
          | Exists.intro m1 (And.intro _ hb) =>
              match List.mem_map.mp hb with
              | Exists.intro b (And.intro _ he) =>
                  subst he; exact annPopRule_props n 1 (Nat.le_refl 1) hn top b m m1 src dst
  | .pushLink k b, hwf, rl', hmem => by
      match List.mem_map.mp hmem with
      | Exists.intro m (And.intro _ he) =>
          subst he; exact annPushLinkRule_props n k hwf.1 hwf.2 top b m src dst
  | .pushCopy k, hwf, rl', hmem => by
      match List.mem_map.mp hmem with
      | Exists.intro m (And.intro _ he) =>
          subst he; exact annPushCopyRule_props n k hwf.1 hwf.2 top m src dst
  | .popHigher k, hwf, rl', hmem => by
      match List.mem_flatMap.mp hmem with
      | Exists.intro m (And.intro _ hm1) =>
          match List.mem_flatMap.mp hm1 with
          | Exists.intro m1 (And.intro _ hb) =>
              match List.mem_map.mp hb with
              | Exists.intro b (And.intro _ he) =>
                  subst he
                  exact annPopRule_props n k (Nat.le_trans (by decide : 1 <= 2) hwf.1) hwf.2 top b m m1 src dst
  | .collapse k, hwf, rl', hmem => by
      match List.mem_flatMap.mp hmem with
      | Exists.intro m (And.intro _ hb) =>
          match List.mem_map.mp hb with
          | Exists.intro b (And.intro _ he) =>
              subst he; exact annCollapseRule_props n k hwf.1 hwf.2 top b m src dst

/-- Non-dependent operational characterization of compiled rules in `annRulesForOp`. -/
private def AnnRuleSpec {Gamma P : Type} (n : Nat) (hn : 1 <= n)
    (top : Gamma) (src : P) (dst : List P) (rl' : AOTPSRule (annOrdSym Gamma n) P) :
    AnnOp Gamma -> Prop
  | .push1 b => Exists (fun m : Fin n => rl' = annPushLinkRule n 1 (Nat.le_refl 1) hn top b m src dst)
  | .pop1 => Exists (fun m : Fin n => Exists (fun m1 : Fin n => Exists (fun b : Gamma =>
      rl' = annPopRule n 1 (Nat.le_refl 1) hn top b m m1 src dst)))
  | .pushLink k b => Exists (fun hk : ValidStackOrd n k => Exists (fun m : Fin n =>
      rl' = annPushLinkRule n k hk.1 hk.2 top b m src dst))
  | .pushCopy k => Exists (fun hk : ValidHigherOrd n k => Exists (fun m : Fin n =>
      rl' = annPushCopyRule n k hk.1 hk.2 top m src dst))
  | .popHigher k => Exists (fun hk : ValidHigherOrd n k => Exists (fun m : Fin n =>
      Exists (fun m1 : Fin n => Exists (fun b : Gamma =>
        rl' = annPopRule n k (Nat.le_trans (by decide : 1 <= 2) hk.1) hk.2 top b m m1 src dst))))
  | .collapse k => Exists (fun hk : ValidStackOrd n k => Exists (fun m : Fin n =>
      Exists (fun b : Gamma => rl' = annCollapseRule n k hk.1 hk.2 top b m src dst)))

/-- Structural inversion for membership in `annRulesForOp`, independent of dependent `hwf`. -/
private theorem annRulesForOp_mem {Gamma P : Type} [FinAlpha Gamma] (n : Nat) (hn : 1 <= n)
    (top : Gamma) (src : P) (dst : List P) :
    forall (op : AnnOp Gamma) (hwf : op.WellFormed n) (rl' : AOTPSRule (annOrdSym Gamma n) P),
      Membership.mem (annRulesForOp n hn top src dst op hwf) rl' ->
      AnnRuleSpec n hn top src dst rl' op
  | .push1 _, _, _, hmem => by
      match List.mem_map.mp hmem with
      | Exists.intro m (And.intro _ he) => exact Exists.intro m he.symm
  | .pop1, _, _, hmem => by
      match List.mem_flatMap.mp hmem with
      | Exists.intro m (And.intro _ hm1) =>
          match List.mem_flatMap.mp hm1 with
          | Exists.intro m1 (And.intro _ hb) =>
              match List.mem_map.mp hb with
              | Exists.intro b (And.intro _ he) =>
                  exact Exists.intro m (Exists.intro m1 (Exists.intro b he.symm))
  | .pushLink _ _, hwf, _, hmem => by
      match List.mem_map.mp hmem with
      | Exists.intro m (And.intro _ he) => exact Exists.intro hwf (Exists.intro m he.symm)
  | .pushCopy _, hwf, _, hmem => by
      match List.mem_map.mp hmem with
      | Exists.intro m (And.intro _ he) => exact Exists.intro hwf (Exists.intro m he.symm)
  | .popHigher _, hwf, _, hmem => by
      match List.mem_flatMap.mp hmem with
      | Exists.intro m (And.intro _ hm1) =>
          match List.mem_flatMap.mp hm1 with
          | Exists.intro m1 (And.intro _ hb) =>
              match List.mem_map.mp hb with
              | Exists.intro b (And.intro _ he) =>
                  exact Exists.intro hwf (Exists.intro m (Exists.intro m1 (Exists.intro b he.symm)))
  | .collapse _, hwf, _, hmem => by
      match List.mem_flatMap.mp hmem with
      | Exists.intro m (And.intro _ hb) =>
          match List.mem_map.mp hb with
          | Exists.intro b (And.intro _ he) =>
              exact Exists.intro hwf (Exists.intro m (Exists.intro b he.symm))

/-- Every compiled rule in `annRulesForRule` satisfies `AnnRuleProps`. -/
theorem annRulesForRule_props {Gamma P : Type} [FinAlpha Gamma] (n : Nat) (hn : 1 <= n)
    (rl : AnnRule Gamma P) (hwf : rl.op.WellFormed n) (rl' : AOTPSRule (annOrdSym Gamma n) P)
    (hmem : Membership.mem (annRulesForRule n hn rl hwf) rl') :
    AnnRuleProps n hn rl.top rl.src rl.dst rl' :=
  annRulesForOp_props n hn rl.top rl.src rl.dst rl.op hwf rl' hmem

/-- Flat order-`n` AOTPS encoding `annToAOTPS H` of an `AnnHOPDS H` (`Section 4.2`). -/
def annToAOTPS {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P) :
    AOTPS (AnnSym Gamma H.order) P where
  orderBound := H.order
  sym := annOrdSym Gamma H.order
  sym_order_le := annOrdSym_le Gamma H.order
  rules := H.rules.attach.flatMap
    (fun pr => annRulesForRule H.order H.order_pos pr.1 (H.rules_wf pr.1 pr.2))
  rules_wf := fun rl hrl => by
    match List.mem_flatMap.mp hrl with
    | Exists.intro pr (And.intro _ hmem) =>
        exact (annRulesForRule_props H.order H.order_pos pr.1 (H.rules_wf pr.1 pr.2) rl hmem).1

/-- `annToAOTPS H` is always flat (`IsFlat`). -/
theorem annToAOTPS_isFlat {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P) :
    IsFlat (annToAOTPS H) := by
  intro rl hrl; match List.mem_flatMap.mp hrl with
  | Exists.intro pr (And.intro _ hmem) =>
      exact (annRulesForRule_props H.order H.order_pos pr.1 (H.rules_wf pr.1 pr.2) rl hmem).2.1

/-- `annToAOTPS H` preserves non-determinism (`AnnHOPDS.IsNonDet -> IsNonDet`). -/
theorem annToAOTPS_isNonDet {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P)
    (hnd : H.IsNonDet) : IsNonDet (annToAOTPS H) := by
  intro rl hrl; match List.mem_flatMap.mp hrl with
  | Exists.intro pr (And.intro _ hmem) =>
      exact (congrArg List.length (annRulesForRule_props H.order H.order_pos pr.1
        (H.rules_wf pr.1 pr.2) rl hmem).2.2.2.1).trans (hnd pr.1 pr.2)

/-- Every alphabet symbol in `annToAOTPS H` has order `>= 1`. -/
theorem annToAOTPS_sym_pos {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P) :
    forall s : AnnSym Gamma H.order, 1 <= (annToAOTPS H).sym.ord s :=
  annOrdSym_pos Gamma H.order

/-- Every LHS variable in `annToAOTPS H` has order `>= 1`. -/
theorem annToAOTPS_var_pos {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P) :
    forall rl, Membership.mem (annToAOTPS H).rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> 1 <= x.order := by
  intro rl hrl x hx; match List.mem_flatMap.mp hrl with
  | Exists.intro pr (And.intro _ hmem) =>
      exact (annRulesForRule_props H.order H.order_pos pr.1
        (H.rules_wf pr.1 pr.2) rl hmem).2.2.2.2.1 x hx

/-- Exact drop across a concatenated prefix of length `k`. -/
private theorem list_drop_append_exact {alpha : Type} :
    forall (xs ys : List alpha) (k : Nat), xs.length = k -> (xs ++ ys).drop k = ys
  | [], ys, 0, _ => rfl
  | _ :: xs, ys, k + 1, hk => list_drop_append_exact xs ys k (Nat.succ.inj hk)
  | _ :: _, _, 0, hk => by cases hk
  | [], _, _ + 1, hk => by cases hk

/-- Helper: membership lifting from `annRulesForOp` cleanly via `subst hop`. -/
private theorem annRulesForOp_mem_push1 {Gamma P : Type} [FinAlpha Gamma] {n : Nat} (hn : 1 <= n)
    {top : Gamma} {src : P} {dst : List P} {op : AnnOp Gamma} (hwf : op.WellFormed n)
    {b : Gamma} (hop : op = .push1 b) (m : Fin n) :
    Membership.mem (annRulesForOp n hn top src dst op hwf)
      (annPushLinkRule n 1 (Nat.le_refl 1) hn top b m src dst) := by
  subst hop; exact List.mem_map.mpr (Exists.intro m (And.intro (mem_finPosList m) rfl))

private theorem annRulesForOp_mem_pushLink {Gamma P : Type} [FinAlpha Gamma] {n : Nat} (hn : 1 <= n)
    {top : Gamma} {src : P} {dst : List P} {op : AnnOp Gamma} (hwf : op.WellFormed n)
    {k : Nat} {b : Gamma} (hop : op = .pushLink k b) (hk : ValidStackOrd n k) (m : Fin n) :
    Membership.mem (annRulesForOp n hn top src dst op hwf)
      (annPushLinkRule n k hk.1 hk.2 top b m src dst) := by
  subst hop; exact List.mem_map.mpr (Exists.intro m (And.intro (mem_finPosList m) rfl))

private theorem annRulesForOp_mem_pushCopy {Gamma P : Type} [FinAlpha Gamma] {n : Nat} (hn : 1 <= n)
    {top : Gamma} {src : P} {dst : List P} {op : AnnOp Gamma} (hwf : op.WellFormed n)
    {k : Nat} (hop : op = .pushCopy k) (hk : ValidHigherOrd n k) (m : Fin n) :
    Membership.mem (annRulesForOp n hn top src dst op hwf)
      (annPushCopyRule n k hk.1 hk.2 top m src dst) := by
  subst hop; exact List.mem_map.mpr (Exists.intro m (And.intro (mem_finPosList m) rfl))

private theorem annRulesForOp_mem_pop1 {Gamma P : Type} [FinAlpha Gamma] {n : Nat} (hn : 1 <= n)
    {top b : Gamma} {src : P} {dst : List P} {op : AnnOp Gamma} (hwf : op.WellFormed n)
    (hop : op = .pop1) (mv m : Fin n) :
    Membership.mem (annRulesForOp n hn top src dst op hwf)
      (annPopRule n 1 (Nat.le_refl 1) hn top b mv m src dst) := by
  subst hop
  exact List.mem_flatMap.mpr (Exists.intro mv (And.intro (mem_finPosList mv)
    (List.mem_flatMap.mpr (Exists.intro m (And.intro (mem_finPosList m)
      (List.mem_map.mpr (Exists.intro b (And.intro (FinAlpha.mem_univ b) rfl))))))))

private theorem annRulesForOp_mem_popHigher {Gamma P : Type} [FinAlpha Gamma] {n : Nat} (hn : 1 <= n)
    {top b : Gamma} {src : P} {dst : List P} {op : AnnOp Gamma} (hwf : op.WellFormed n)
    {k : Nat} (hop : op = .popHigher k) (hk : ValidHigherOrd n k) (mv m : Fin n) :
    Membership.mem (annRulesForOp n hn top src dst op hwf)
      (annPopRule n k (Nat.le_trans (by decide : 1 <= 2) hk.1) hk.2 top b mv m src dst) := by
  subst hop
  exact List.mem_flatMap.mpr (Exists.intro mv (And.intro (mem_finPosList mv)
    (List.mem_flatMap.mpr (Exists.intro m (And.intro (mem_finPosList m)
      (List.mem_map.mpr (Exists.intro b (And.intro (FinAlpha.mem_univ b) rfl))))))))

private theorem annRulesForOp_mem_collapse {Gamma P : Type} [FinAlpha Gamma] {n : Nat} (hn : 1 <= n)
    {top b : Gamma} {src : P} {dst : List P} {op : AnnOp Gamma} (hwf : op.WellFormed n)
    {k : Nat} (hop : op = .collapse k) (hk : ValidStackOrd n k) (mv : Fin n) :
    Membership.mem (annRulesForOp n hn top src dst op hwf)
      (annCollapseRule n k hk.1 hk.2 top b mv src dst) := by
  subst hop
  exact List.mem_flatMap.mpr (Exists.intro mv (And.intro (mem_finPosList mv)
    (List.mem_map.mpr (Exists.intro b (And.intro (FinAlpha.mem_univ b) rfl)))))

/-- Index-equality helper for `List.getElem` without `List.getElem_congr`. -/
private theorem list_getElem_eq {alpha : Type} {xs : List alpha} {i j : Nat}
    (he : i = j) (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by
  subst he; rfl

/-- Helper: substituting `sigma` across `varSeq name start len` matching `xs[start..start+len)`. -/
private theorem ann_varSeq_subst_subs {Gamma : Type} {n : Nat} (hn : 1 <= n)
    (name : Nat) (xs : List (AnnStack Gamma)) (start len : Nat) (hb : start + len <= xs.length)
    (sigma : Subst (AnnSym Gamma n) OVar)
    (hmatch : forall off (hoff : off < len),
      sigma (OVar.mk (start + off + 1) name) =
        (encAnnGTree n hn
          (xs[start + off]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff start) hb))).term) :
    (varSeq name start len).map (Term.subst sigma) =
      (((xs.drop start).take len).map (encAnnGTree n hn)).map GTree.term := by
  refine List.ext_getElem ?_ (fun off hi1 hi2 => ?_)
  . rw [list_map_length, varSeq_length_enc, list_map_length, list_map_length,
      List.length_take, List.length_drop]
    exact (Nat.min_eq_left (Nat.le_sub_of_add_le' hb)).symm
  . have hoff : off < len := by rw [list_map_length, varSeq_length_enc] at hi1; exact hi1
    simp only [varSeq, List.getElem_map, List.getElem_take, List.getElem_drop,
      List.getElem_range, Term.subst_var]
    exact hmatch off hoff

/-- Specialized `ann_varSeq_subst_subs` for `start = 0` matching `xs[off]`. -/
private theorem ann_varSeq_subst_zero_subs {Gamma : Type} {n : Nat} (hn : 1 <= n)
    (name : Nat) (xs : List (AnnStack Gamma)) (len : Nat) (hb : len <= xs.length)
    (sigma : Subst (AnnSym Gamma n) OVar)
    (hmatch : forall off (hoff : off < len),
      sigma (OVar.mk (0 + off + 1) name) =
        (encAnnGTree n hn (xs[off]'(Nat.lt_of_lt_of_le hoff hb))).term) :
    (varSeq name 0 len).map (Term.subst sigma) =
      ((xs.take len).map (encAnnGTree n hn)).map GTree.term := by
  have h := ann_varSeq_subst_subs hn name xs 0 len (by rw [Nat.zero_add]; exact hb) sigma
    (fun off hoff => by
      rw [list_getElem_eq (Nat.zero_add off)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff 0) (by rw [Nat.zero_add]; exact hb))
        (Nat.lt_of_lt_of_le hoff hb)]
      exact hmatch off hoff)
  rw [List.drop_zero] at h; exact h

/-- Helper: inverting `(varSeq name start len).map (Term.subst sigma)` against encoded trees. -/
private theorem ann_varSeq_getElem_eq {Gamma : Type} {n : Nat} (hn : 1 <= n)
    (name start len : Nat) (sigma : Subst (AnnSym Gamma n) OVar)
    (xs : List (AnnStack Gamma)) (hlen : xs.length = len)
    (h : (varSeq name start len).map (Term.subst sigma) =
      (xs.map (encAnnGTree n hn)).map GTree.term) :
    forall off (hoff : off < len),
      sigma (OVar.mk (start + off + 1) name) =
        (encAnnGTree n hn (xs[off]'(by rw [hlen]; exact hoff))).term := by
  intro off hoff
  have hget := congrArg (fun l => l[off]?) h
  have hlen' : off < (varSeq (Sigma := AnnSym Gamma n) name start len).length := by
    rw [varSeq_length_enc]; exact hoff
  have hxs : off < xs.length := by rw [hlen]; exact hoff
  rw [List.getElem?_map, List.getElem?_eq_getElem hlen', List.getElem?_map, List.getElem?_map,
    List.getElem?_eq_getElem hxs] at hget
  simp only [Option.map, varSeq, List.getElem_map, List.getElem_range, Term.subst_var] at hget
  exact Option.some.inj hget

/-- Ground-witness triple returned by `IsValidAnnStack`. -/
private theorem encAnn_ground_witness {Gamma : Type} {n req : Nat} (hn : 1 <= n)
    {s : AnnStack Gamma} (hs : IsValidAnnStack n req s) :
    (encAnnGTree n hn s).term.WellArity (annOrdSym Gamma n).rank /\
    (encAnnGTree n hn s).order = req /\
    (encAnnGTree n hn s).term.Ground :=
  And.intro (encAnnGTree n hn s).wellArity
    (And.intro (encAnnGTree_order hn hs) (encAnnGTree n hn s).ground)

/-- Witness helper avoiding `rw`-expansion of `let`-bound substitutions. -/
private theorem encAnn_witness_raw {Gamma : Type} {n ord name : Nat} (hn : 1 <= n)
    {t : Term (AnnSym Gamma n) OVar} {v : AnnStack Gamma} {req : Nat}
    (ht : t = (encAnnGTree n hn v).term) (hord : req = ord) (hv : IsValidAnnStack n req v) :
    t.WellArity (annOrdSym Gamma n).rank /\
    termOrder (annOrdSym Gamma n) t = (OVar.mk ord name).order /\
    t.Ground := by
  rw [ht, <- hord]; exact encAnn_ground_witness hn hv

/-- Helper: splitting a list at index `k - 1` when `1 <= k <= xs.length`. -/
private theorem list_split_at_pred {alpha : Type} :
    forall (k : Nat) (xs : List alpha) (hk1 : 1 <= k) (hkx : k <= xs.length),
      xs = xs.take (k - 1) ++
        [xs[k - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hk1 (Nat.zero_lt_succ 0)) hkx)] ++ xs.drop k
  | 0, _, hk1, _ => absurd hk1 (by decide)
  | k + 1, xs, hk1, hkx => by
      have hklt : k < xs.length := hkx
      have helem : xs[k + 1 - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hk1 (Nat.zero_lt_succ 0)) hkx) =
          xs[k]'hklt := list_getElem_eq (Nat.add_sub_cancel k 1) _ hklt
      rw [helem, Nat.add_sub_cancel, List.take_append_getElem, List.take_append_drop]

/-- Helper: `GTree` equality from `.term` equality. -/
private theorem gtree_eq_of_term_eq {Sigma : Type} {sym : OrdSym Sigma} {t1 t2 : GTree sym}
    (h : t1.term = t2.term) : t1 = t2 := by
  cases t1; cases t2; cases h; rfl

/-- Inversion lemma recovering `(b, v, uks)` from a `.node` encoded term. -/
private theorem encAnnGTree_eq_node_inv {Gamma : Type} {n : Nat} (hn : 1 <= n)
    {s : AnnStack Gamma} {b : Gamma} {kIdx : Fin n} {ts : List (Term (AnnSym Gamma n) OVar)}
    (h : (encAnnGTree n hn s).term = Term.app (.node b kIdx) ts) :
    Exists (fun v => Exists (fun uks =>
      s = AnnStack.node b v uks /\ uks.length = kIdx.1 + 1 /\
      ts = (encAnnGTree n hn v).term :: (uks.map (encAnnGTree n hn)).map GTree.term)) := by
  cases s with
  | empty _ => rw [encAnnGTree.eq_1] at h; split at h <;> cases h
  | node b' v uks =>
      rw [encAnnGTree.eq_2] at h; split at h
      . next hval =>
          injection h with hsym hch
          have he := annSym_node_eq hsym
          refine Exists.intro v (Exists.intro uks
            (And.intro (congrArg (fun x => AnnStack.node x v uks) he.1) (And.intro ?_ ?_)))
          . rw [<- he.2, Nat.sub_add_cancel hval.1]
          . rw [List.map_cons, encAnnSubsPair_eq_map] at hch; exact hch.symm
      . cases h

/-- Build ground substitution for `push1` / `pushLink` / `pushCopy` (`0` -> `ann`, `1` -> `subs`). -/
private def annShallowSubst {Gamma : Type} (n : Nat) (hn : 1 <= n)
    (m : Fin n) (ann : AnnStack Gamma) (subs : List (AnnStack Gamma)) : Subst (AnnSym Gamma n) OVar :=
  fun x =>
    match (x.order == m.1 + 1 && x.name == 0) with
    | true => (encAnnGTree n hn ann).term
    | false =>
        match x.name == 1 with
        | true =>
            match subs[x.order - 1]? with
            | some u => (encAnnGTree n hn u).term
            | none => Term.app (.bot (Fin.mk 0 hn)) []
        | false => Term.app (.bot (Fin.mk 0 hn)) []

/-- Helper: evaluation and `GroundSubstOn` properties of `annShallowSubst`. -/
private theorem annShallowSubst_props {Gamma : Type} (n : Nat) (hn : 1 <= n) (a : Gamma)
    (m : Fin n) (ann : AnnStack Gamma) (subs : List (AnnStack Gamma))
    (hannOrd : m.1 + 1 = ann.ord) (hannVal : IsValidAnnStack n ann.ord ann)
    (hsLen : subs.length = n) (hsubs : IsValidAnnSubs n 1 subs) :
    annShallowSubst n hn m ann subs (OVar.mk (m.1 + 1) 0) = (encAnnGTree n hn ann).term /\
    (forall off (hoff : off < n),
      annShallowSubst n hn m ann subs (OVar.mk (0 + off + 1) 1) =
        (encAnnGTree n hn (subs[off]'(by rw [hsLen]; exact hoff))).term) /\
    GroundSubstOn (annOrdSym Gamma n)
      (fun x => Term.hasVar x
        (RuleLHS.shallow (AnnSym.node a (Fin.mk (n - 1) (sub_one_lt_of_pos_le hn (Nat.le_refl n))))
          (Term.var (OVar.mk (m.1 + 1) 0) :: varSeq 1 0 n)).toTerm)
      (annShallowSubst n hn m ann subs) := by
  have hym : annShallowSubst n hn m ann subs (OVar.mk (m.1 + 1) 0) = (encAnnGTree n hn ann).term := by
    dsimp only [annShallowSubst]; simp
  have hv : forall off (hoff : off < n),
      annShallowSubst n hn m ann subs (OVar.mk (0 + off + 1) 1) =
        (encAnnGTree n hn (subs[off]'(by rw [hsLen]; exact hoff))).term := by
    intro off hoff
    have hlt : off < subs.length := by rw [hsLen]; exact hoff
    dsimp only [annShallowSubst]
    have hne : ((OVar.mk (0 + off + 1) 1).order == m.1 + 1 &&
        (OVar.mk (0 + off + 1) 1).name == 0) = false := by simp
    rw [hne]; dsimp only
    rw [Nat.zero_add, Nat.add_sub_cancel, List.getElem?_eq_getElem hlt]; rfl
  refine And.intro hym (And.intro hv (fun x hx => ?_))
  simp only [Term.hasVar, RuleLHS.toTerm, Term.varList_app, List.flatMap_cons,
    Term.varList_var, varSeq_varList_enc, List.cons_append, List.nil_append] at hx
  cases List.mem_cons.mp hx with
  | inl he => subst he; rw [hym, hannOrd]; exact encAnn_ground_witness hn hannVal
  | inr ht =>
      match List.mem_map.mp ht with
      | Exists.intro off (And.intro hoff he) =>
          rw [List.mem_range] at hoff; subst he
          rw [hv off hoff, Nat.zero_add]
          have hsub := isValidAnnSubs_getElem hsubs (by rw [hsLen]; exact hoff)
          rw [Nat.add_comm 1 off] at hsub
          exact encAnn_ground_witness hn hsub

/-- Forward simulation for `push1` / `pushLink` / `pushCopy`. -/
private theorem ann_shallow_step_fwd {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P)
    (a b : Gamma) (ann : AnnStack Gamma) (subs : List (AnnStack Gamma)) (src : P) (dst : List P)
    (hannOrd : ValidStackOrd H.order ann.ord) (hannVal : IsValidAnnStack H.order ann.ord ann)
    (hsLen : subs.length = H.order) (hsubs : IsValidAnnSubs H.order 1 subs) :
    let m : Fin H.order := Fin.mk (ann.ord - 1) (sub_one_lt_of_pos_le hannOrd.1 hannOrd.2)
    let sigma := annShallowSubst H.order H.order_pos m ann subs
    (forall (k : Nat) (hk1 : 1 <= k) (hkn : k <= H.order),
      Term.subst sigma (annPushLinkRule H.order k hk1 hkn a b m src dst).rhs =
        (encAnnGTree H.order H.order_pos (annPushLinkStack k b a ann subs)).term /\
      Term.subst sigma (annPushLinkRule H.order k hk1 hkn a b m src dst).lhs.toTerm =
        (encAnnGTree H.order H.order_pos (.node a ann subs)).term /\
      GroundSubstOn (annOrdSym Gamma H.order)
        (fun x => Term.hasVar x (annPushLinkRule H.order k hk1 hkn a b m src dst).lhs.toTerm) sigma) /\
    (forall (k : Nat) (hk2 : 2 <= k) (hkn : k <= H.order),
      Term.subst sigma (annPushCopyRule H.order k hk2 hkn a m src dst).rhs =
        (encAnnGTree H.order H.order_pos (annPushCopyStack k a ann subs)).term /\
      Term.subst sigma (annPushCopyRule H.order k hk2 hkn a m src dst).lhs.toTerm =
        (encAnnGTree H.order H.order_pos (.node a ann subs)).term /\
      GroundSubstOn (annOrdSym Gamma H.order)
        (fun x => Term.hasVar x (annPushCopyRule H.order k hk2 hkn a m src dst).lhs.toTerm) sigma) := by
  have hn := H.order_pos
  let m : Fin H.order := Fin.mk (ann.ord - 1) (sub_one_lt_of_pos_le hannOrd.1 hannOrd.2)
  have hmOrd : m.1 + 1 = ann.ord := Nat.sub_add_cancel hannOrd.1
  have hsh := annShallowSubst_props H.order hn a m ann subs hmOrd hannVal hsLen hsubs
  have hlhsEq : Term.subst (annShallowSubst H.order hn m ann subs)
        (.app (.node a (Fin.mk (H.order - 1) (sub_one_lt_of_pos_le hn (Nat.le_refl H.order))))
          (Term.var (OVar.mk (m.1 + 1) 0) :: varSeq 1 0 H.order)) =
      (encAnnGTree H.order hn (.node a ann subs)).term := by
    rw [encAnnGTree_node_at H.order hn (And.intro hn (Nat.le_refl H.order)) hsLen]
    simp only [Term.subst_app, Term.subst_var, List.map_cons]
    have hsEq := ann_varSeq_subst_zero_subs hn 1 subs H.order (by rw [hsLen]; exact Nat.le_refl _)
      (annShallowSubst H.order hn m ann subs) hsh.2.1
    rw [List.take_of_length_le (by rw [hsLen]; exact Nat.le_refl _)] at hsEq
    rw [hsh.1, hsEq]
  refine And.intro (fun k hk1 hkn => ?_) (fun k hk2 hkn => ?_)
  . refine And.intro ?_ (And.intro hlhsEq hsh.2.2)
    have htakeK : (subs.take k).length = k := List.length_take_of_le (by rw [hsLen]; exact hkn)
    have htake1 : (subs.take 1).length = 1 := List.length_take_of_le (by rw [hsLen]; exact hn)
    have hdrop1 : (subs.drop 1).length = H.order - 1 := by rw [List.length_drop, hsLen]
    have hlenOuter : (AnnStack.node a ann (subs.take 1) :: subs.drop 1).length = H.order := by
      rw [List.length_cons, hdrop1]; exact Nat.sub_add_cancel hn
    simp only [annPushLinkRule, annPushLinkStack, Term.subst_app, Term.subst_var, List.map_cons]
    rw [encAnnGTree_node_at H.order hn (And.intro hn (Nat.le_refl H.order)) hlenOuter]
    simp only [List.map_cons]
    rw [encAnnGTree_node_at H.order hn (And.intro hk1 hkn) htakeK,
      encAnnGTree_node_at H.order hn (And.intro (Nat.le_refl 1) hn) htake1]
    have hkEq := ann_varSeq_subst_zero_subs hn 1 subs k (by rw [hsLen]; exact hkn)
      (annShallowSubst H.order hn m ann subs) (fun off hoff => hsh.2.1 off (Nat.lt_of_lt_of_le hoff hkn))
    have h1Eq := ann_varSeq_subst_zero_subs hn 1 subs 1 (by rw [hsLen]; exact hn)
      (annShallowSubst H.order hn m ann subs) (fun off hoff => hsh.2.1 off (Nat.lt_of_lt_of_le hoff hn))
    have hdEq := ann_varSeq_subst_subs hn 1 subs 1 (H.order - 1)
      (by rw [Nat.add_sub_cancel' hn, hsLen]; exact Nat.le_refl _)
      (annShallowSubst H.order hn m ann subs) (fun off hoff => by
        have hlt : 1 + off < H.order := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff 1)
          (by rw [Nat.add_sub_cancel' hn]; exact Nat.le_refl _)
        have hstep := hsh.2.1 (1 + off) hlt; rw [Nat.zero_add] at hstep; exact hstep)
    rw [List.take_of_length_le (by rw [hdrop1]; exact Nat.le_refl _)] at hdEq
    rw [hsh.1, hkEq, h1Eq, hdEq]
  . have hk1 : 1 <= k := Nat.le_trans (by decide : 1 <= 2) hk2
    refine And.intro ?_ (And.intro hlhsEq hsh.2.2)
    have htakeKm1 : (subs.take (k - 1)).length = k - 1 :=
      List.length_take_of_le (by rw [hsLen]; exact Nat.le_trans (Nat.sub_le k 1) hkn)
    have htakeK : (subs.take k).length = k := List.length_take_of_le (by rw [hsLen]; exact hkn)
    have hdropK : (subs.drop k).length = H.order - k := by rw [List.length_drop, hsLen]
    have hlenOuter :
        (subs.take (k - 1) ++ [AnnStack.node a ann (subs.take k)] ++ subs.drop k).length = H.order := by
      rw [List.length_append, List.length_append, List.length_singleton,
        htakeKm1, hdropK, Nat.sub_add_cancel hk1, Nat.add_sub_of_le hkn]
    dsimp only [annPushCopyStack]
    rw [encAnnGTree_node_at H.order hn (And.intro hn (Nat.le_refl H.order)) hlenOuter]
    simp only [annPushCopyRule, Term.subst_app, Term.subst_var,
      List.map_append, List.map_cons, List.map_nil]
    rw [encAnnGTree_node_at H.order hn (And.intro hk1 hkn) htakeK]
    have hkm1Eq := ann_varSeq_subst_zero_subs hn 1 subs (k - 1)
      (by rw [hsLen]; exact Nat.le_trans (Nat.sub_le k 1) hkn)
      (annShallowSubst H.order hn m ann subs)
      (fun off hoff => hsh.2.1 off (Nat.lt_of_lt_of_le hoff (Nat.le_trans (Nat.sub_le k 1) hkn)))
    have hkEq := ann_varSeq_subst_zero_subs hn 1 subs k (by rw [hsLen]; exact hkn)
      (annShallowSubst H.order hn m ann subs) (fun off hoff => hsh.2.1 off (Nat.lt_of_lt_of_le hoff hkn))
    have hdkEq := ann_varSeq_subst_subs hn 1 subs k (H.order - k)
      (by rw [Nat.add_sub_of_le hkn, hsLen]; exact Nat.le_refl _)
      (annShallowSubst H.order hn m ann subs) (fun off hoff => by
        have hlt : k + off < H.order := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff k)
          (by rw [Nat.add_sub_of_le hkn]; exact Nat.le_refl _)
        have hstep := hsh.2.1 (k + off) hlt; rw [Nat.zero_add] at hstep; exact hstep)
    rw [List.take_of_length_le (by rw [hdropK]; exact Nat.le_refl _)] at hdkEq
    rw [hsh.1, hkm1Eq, hkEq, hdkEq]

/-- Build ground substitution for `pop1` / `popHigher` / `collapse`. -/
private def annPopSubst {Gamma : Type} (n k : Nat) (hn : 1 <= n) (m m1 : Fin n)
    (ann v : AnnStack Gamma) (zsubs uks rest : List (AnnStack Gamma)) : Subst (AnnSym Gamma n) OVar :=
  fun x =>
    match (x.order == m.1 + 1 && x.name == 0) with
    | true => (encAnnGTree n hn v).term
    | false =>
        match (x.order == m1.1 + 1 && x.name == 3) with
        | true => (encAnnGTree n hn ann).term
        | false =>
            match x.name == 2 with
            | true =>
                match zsubs[x.order - 1]? with
                | some u => (encAnnGTree n hn u).term
                | none => Term.app (.bot (Fin.mk 0 hn)) []
            | false =>
                match x.name == 1 with
                | true =>
                    if x.order - 1 < k then
                      match uks[x.order - 1]? with
                      | some u => (encAnnGTree n hn u).term
                      | none => Term.app (.bot (Fin.mk 0 hn)) []
                    else
                      match rest[x.order - 1 - k]? with
                      | some u => (encAnnGTree n hn u).term
                      | none => Term.app (.bot (Fin.mk 0 hn)) []
                | false => Term.app (.bot (Fin.mk 0 hn)) []

/-- Helper: RHS evaluation shared by `pop1` / `popHigher` and `collapse`. -/
private theorem ann_popCollapse_rhs_eval {Gamma : Type} {n k : Nat} (hn : 1 <= n) (_hk1 : 1 <= k) (hkn : k <= n)
    (b : Gamma) (m : Fin n) (v : AnnStack Gamma) (us rest : List (AnnStack Gamma))
    (husLen : us.length = k) (hrLen : rest.length = n - k)
    (sigma : Subst (AnnSym Gamma n) OVar)
    (hv0 : sigma (OVar.mk (m.1 + 1) 0) = (encAnnGTree n hn v).term)
    (hu1 : forall off (hoff : off < k),
      sigma (OVar.mk (0 + off + 1) 1) = (encAnnGTree n hn (us[off]'(by rw [husLen]; exact hoff))).term)
    (hr1 : forall off (hoff : off < n - k),
      sigma (OVar.mk (k + off + 1) 1) = (encAnnGTree n hn (rest[off]'(by rw [hrLen]; exact hoff))).term) :
    Term.subst sigma (Term.app (.node b (Fin.mk (n - 1) (sub_one_lt_of_pos_le hn (Nat.le_refl n))))
      (Term.var (OVar.mk (m.1 + 1) 0) :: varSeq 1 0 n)) =
      (encAnnGTree n hn (.node b v (us ++ rest))).term := by
  have hpopLen : (us ++ rest).length = n := by rw [List.length_append, husLen, hrLen, Nat.add_sub_of_le hkn]
  rw [encAnnGTree_node_at n hn (And.intro hn (Nat.le_refl n)) hpopLen]
  simp only [Term.subst_app, Term.subst_var, List.map_cons]
  have hsSplit := ann_varSeq_subst_subs hn 1 (us ++ rest) 0 n
    (by rw [Nat.zero_add, hpopLen]; exact Nat.le_refl _) sigma (fun off hoff => by
      cases Nat.lt_or_ge off k with
      | inl hlt =>
          have hlt' : off < k := hlt
          exact (hu1 off hlt').trans (congrArg (fun z => (encAnnGTree n hn z).term)
            ((List.getElem_append_left (by rw [husLen]; exact hlt')).symm.trans
              (@list_getElem_eq _ (us ++ rest) off (0 + off) (Nat.zero_add off).symm
                (by rw [List.length_append, husLen, hrLen, Nat.add_sub_of_le hkn]; exact Nat.lt_of_lt_of_le hlt' hkn)
                (by rw [hpopLen, Nat.zero_add]; exact hoff))))
      | inr hge =>
          have hoffSub : off - k < n - k :=
            Nat.sub_lt_left_of_lt_add hge (by rw [Nat.add_sub_of_le hkn]; exact hoff)
          have hstep := hr1 (off - k) hoffSub
          rw [Nat.add_sub_cancel' hge] at hstep
          have hstep0 : sigma (OVar.mk (0 + off + 1) 1) = (encAnnGTree n hn (rest[off - k]'(by
              rw [hrLen]; exact hoffSub))).term := by
            rw [Nat.zero_add]; exact hstep
          exact hstep0.trans (congrArg (fun z => (encAnnGTree n hn z).term)
            ((@list_getElem_eq _ rest (off - k) (0 + off - us.length)
                (by rw [Nat.zero_add, husLen])
                (by rw [hrLen]; exact hoffSub)
                (by rw [Nat.zero_add, husLen, hrLen]; exact hoffSub)).trans
              (List.getElem_append_right (by rw [husLen, Nat.zero_add]; exact hge)).symm)))
  rw [List.drop_zero, List.take_of_length_le (by rw [hpopLen]; exact Nat.le_refl _)] at hsSplit
  rw [hv0, hsSplit]

/-- Forward simulation for `pop1` / `popHigher` and `collapse`. -/
private theorem ann_popCollapse_step_fwd {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P)
    (a b : Gamma) (ann v : AnnStack Gamma) (subs us : List (AnnStack Gamma)) (k : Nat)
    (hk1 : 1 <= k) (hkn : k <= H.order) (src : P) (dst : List P)
    (hsLen : subs.length = H.order) (hsubs : IsValidAnnSubs H.order 1 subs)
    (husLen : us.length = k) (hus : IsValidAnnSubs H.order 1 us)
    (hvOrd : ValidStackOrd H.order v.ord) (hvVal : IsValidAnnStack H.order v.ord v) :
    let hn := H.order_pos
    let m : Fin H.order := Fin.mk (v.ord - 1) (sub_one_lt_of_pos_le hvOrd.1 hvOrd.2)
    let rhs := Term.app (.node b (Fin.mk (H.order - 1) (sub_one_lt_of_pos_le hn (Nat.le_refl H.order))))
      (Term.var (OVar.mk (m.1 + 1) 0) :: varSeq 1 0 H.order)
    (forall (hannOrd : ValidStackOrd H.order ann.ord) (hannVal : IsValidAnnStack H.order ann.ord ann)
        (hsEq : subs[k - 1]'(by rw [hsLen]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hk1 (Nat.zero_lt_succ 0)) hkn) =
          .node b v us),
      let m1 : Fin H.order := Fin.mk (ann.ord - 1) (sub_one_lt_of_pos_le hannOrd.1 hannOrd.2)
      let sigma := annPopSubst H.order k hn m m1 ann v (subs.take (k - 1)) us (subs.drop k)
      Term.subst sigma rhs = (encAnnGTree H.order hn (.node b v (us ++ subs.drop k))).term /\
      Term.subst sigma (annPopRule H.order k hk1 hkn a b m m1 src dst).lhs.toTerm =
        (encAnnGTree H.order hn (.node a ann subs)).term /\
      GroundSubstOn (annOrdSym Gamma H.order)
        (fun x => Term.hasVar x (annPopRule H.order k hk1 hkn a b m m1 src dst).lhs.toTerm) sigma) /\
    (ann = .node b v us ->
      let sigma := annPopSubst H.order k hn m (Fin.mk 0 hn) ann v (subs.take k) us (subs.drop k)
      Term.subst sigma rhs = (encAnnGTree H.order hn (.node b v (us ++ subs.drop k))).term /\
      Term.subst sigma (annCollapseRule H.order k hk1 hkn a b m src dst).lhs.toTerm =
        (encAnnGTree H.order hn (.node a ann subs)).term /\
      GroundSubstOn (annOrdSym Gamma H.order)
        (fun x => Term.hasVar x (annCollapseRule H.order k hk1 hkn a b m src dst).lhs.toTerm) sigma) := by
  have hn := H.order_pos
  let m : Fin H.order := Fin.mk (v.ord - 1) (sub_one_lt_of_pos_le hvOrd.1 hvOrd.2)
  have hmOrd : m.1 + 1 = v.ord := Nat.sub_add_cancel hvOrd.1
  have hdropLen : (subs.drop k).length = H.order - k := by rw [List.length_drop, hsLen]
  have hshared : forall (m1 : Fin H.order) (zsubs : List (AnnStack Gamma)),
      let sigma := annPopSubst H.order k hn m m1 ann v zsubs us (subs.drop k)
      sigma (OVar.mk (m.1 + 1) 0) = (encAnnGTree H.order hn v).term /\
      (forall off (hoff : off < k),
        sigma (OVar.mk (0 + off + 1) 1) = (encAnnGTree H.order hn (us[off]'(by rw [husLen]; exact hoff))).term) /\
      (forall off (hoff : off < H.order - k),
        sigma (OVar.mk (k + off + 1) 1) =
          (encAnnGTree H.order hn (subs[k + off]'(by
            rw [hsLen]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff k)
              (by rw [Nat.add_sub_of_le hkn]; exact Nat.le_refl _)))).term) /\
      (forall zlen (hzlen : zsubs.length = zlen) off (hoff : off < zlen),
        sigma (OVar.mk (0 + off + 1) 2) = (encAnnGTree H.order hn (zsubs[off]'(by rw [hzlen]; exact hoff))).term) /\
      Term.subst sigma
        (Term.app (.node b (Fin.mk (H.order - 1) (sub_one_lt_of_pos_le hn (Nat.le_refl H.order))))
          (Term.var (OVar.mk (m.1 + 1) 0) :: varSeq 1 0 H.order)) =
        (encAnnGTree H.order hn (.node b v (us ++ subs.drop k))).term := by
    intro m1 zsubs
    have hv0 : annPopSubst H.order k hn m m1 ann v zsubs us (subs.drop k) (OVar.mk (m.1 + 1) 0) =
        (encAnnGTree H.order hn v).term := by dsimp only [annPopSubst]; simp
    have hu1 : forall off (hoff : off < k),
        annPopSubst H.order k hn m m1 ann v zsubs us (subs.drop k) (OVar.mk (0 + off + 1) 1) =
          (encAnnGTree H.order hn (us[off]'(by rw [husLen]; exact hoff))).term := by
      intro off hoff; dsimp only [annPopSubst]
      have hne0 : ((OVar.mk (0 + off + 1) 1).order == m.1 + 1 &&
          (OVar.mk (0 + off + 1) 1).name == 0) = false := by simp
      have hne3 : ((OVar.mk (0 + off + 1) 1).order == m1.1 + 1 &&
          (OVar.mk (0 + off + 1) 1).name == 3) = false := by simp
      have hne2 : (1 == 2) = false := by decide
      have heq1 : (1 == 1) = true := by decide
      rw [hne0, hne3]; dsimp only
      rw [hne2, heq1]; dsimp only
      rw [Nat.zero_add, Nat.add_sub_cancel]; split
      . rw [List.getElem?_eq_getElem (by rw [husLen]; exact hoff)]
      . next hnot => exact absurd hoff hnot
    have hr1 : forall off (hoff : off < H.order - k),
        annPopSubst H.order k hn m m1 ann v zsubs us (subs.drop k) (OVar.mk (k + off + 1) 1) =
          (encAnnGTree H.order hn (subs[k + off]'(by
            rw [hsLen]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff k)
              (by rw [Nat.add_sub_of_le hkn]; exact Nat.le_refl _)))).term := by
      intro off hoff; dsimp only [annPopSubst]
      have hne0 : ((OVar.mk (k + off + 1) 1).order == m.1 + 1 &&
          (OVar.mk (k + off + 1) 1).name == 0) = false := by simp
      have hne3 : ((OVar.mk (k + off + 1) 1).order == m1.1 + 1 &&
          (OVar.mk (k + off + 1) 1).name == 3) = false := by simp
      have hne2 : (1 == 2) = false := by decide
      have heq1 : (1 == 1) = true := by decide
      rw [hne0, hne3]; dsimp only
      rw [hne2, heq1]; dsimp only
      rw [Nat.add_sub_cancel]; split
      . next hlt => exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_right k off))
      . rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by rw [hdropLen]; exact hoff), List.getElem_drop]
    have hz2 : forall zlen (hzlen : zsubs.length = zlen) off (hoff : off < zlen),
        annPopSubst H.order k hn m m1 ann v zsubs us (subs.drop k) (OVar.mk (0 + off + 1) 2) =
          (encAnnGTree H.order hn (zsubs[off]'(by rw [hzlen]; exact hoff))).term := by
      intro zlen hzlen off hoff; dsimp only [annPopSubst]
      have hne0 : ((OVar.mk (0 + off + 1) 2).order == m.1 + 1 &&
          (OVar.mk (0 + off + 1) 2).name == 0) = false := by simp
      have hne3 : ((OVar.mk (0 + off + 1) 2).order == m1.1 + 1 &&
          (OVar.mk (0 + off + 1) 2).name == 3) = false := by simp
      rw [hne0, hne3]; dsimp only
      rw [Nat.zero_add, Nat.add_sub_cancel, List.getElem?_eq_getElem (by rw [hzlen]; exact hoff)]; rfl
    refine And.intro hv0 (And.intro hu1 (And.intro hr1 (And.intro hz2 ?_)))
    exact ann_popCollapse_rhs_eval hn hk1 hkn b m v us (subs.drop k) husLen hdropLen _ hv0 hu1
      (fun off hoff => by rw [hr1 off hoff, List.getElem_drop])
  refine And.intro ?_ ?_
  . intro hannOrd hannVal hsEq
    let m1 : Fin H.order := Fin.mk (ann.ord - 1) (sub_one_lt_of_pos_le hannOrd.1 hannOrd.2)
    have hm1Ord : m1.1 + 1 = ann.ord := Nat.sub_add_cancel hannOrd.1
    have hsh := hshared m1 (subs.take (k - 1))
    let sigma := annPopSubst H.order k hn m m1 ann v (subs.take (k - 1)) us (subs.drop k)
    have hz1 : sigma (OVar.mk (m1.1 + 1) 3) = (encAnnGTree H.order hn ann).term := by
      dsimp only [sigma, annPopSubst]
      have hne0 : ((OVar.mk (m1.1 + 1) 3).order == m.1 + 1 &&
          (OVar.mk (m1.1 + 1) 3).name == 0) = false := by simp
      rw [hne0]; simp
    have htakeLen : (subs.take (k - 1)).length = k - 1 :=
      List.length_take_of_le (by rw [hsLen]; exact Nat.le_trans (Nat.sub_le k 1) hkn)
    refine And.intro hsh.2.2.2.2 (And.intro ?_ ?_)
    . rw [encAnnGTree_node_at H.order hn (And.intro hn (Nat.le_refl H.order)) hsLen]
      conv => rhs; arg 2; arg 2; rw [list_split_at_pred k subs hk1 (by rw [hsLen]; exact hkn)]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [hsEq, encAnnGTree_node_at H.order hn (And.intro hk1 hkn) husLen]
      simp only [annPopRule, RuleLHS.toTerm, Term.subst_app, Term.subst_var,
        List.map_append, List.map_cons, List.map_nil]
      have hleft := ann_varSeq_subst_zero_subs hn 2 (subs.take (k - 1)) (k - 1)
        (by rw [htakeLen]; exact Nat.le_refl _) sigma (hsh.2.2.2.1 (k - 1) htakeLen)
      have huEq := ann_varSeq_subst_zero_subs hn 1 us k
        (by rw [husLen]; exact Nat.le_refl _) sigma hsh.2.1
      have hright := ann_varSeq_subst_subs hn 1 subs k (H.order - k)
        (by rw [Nat.add_sub_of_le hkn, hsLen]; exact Nat.le_refl _) sigma hsh.2.2.1
      rw [List.take_of_length_le (by rw [htakeLen]; exact Nat.le_refl _)] at hleft
      rw [List.take_of_length_le (by rw [husLen]; exact Nat.le_refl _)] at huEq
      rw [List.take_of_length_le (by rw [hdropLen]; exact Nat.le_refl _)] at hright
      have hm0 := hsh.1
      dsimp only [m, m1, sigma] at hz1 hm0 hleft huEq hright
      rw [hz1, hleft, hm0, huEq, hright]; rfl
    . intro x hx
      simp only [annPopRule, Term.hasVar, RuleLHS.toTerm, Term.varList_app,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        Term.varList_var, varSeq_varList_enc, List.append_nil] at hx
      rcases List.mem_append.mp hx with hl | hrr
      . rcases List.mem_append.mp hl with hleft | hmid
        . cases List.mem_cons.mp hleft with
          | inl h3 => subst h3; exact encAnn_witness_raw hn hz1 hm1Ord.symm hannVal
          | inr h2 =>
              match List.mem_map.mp h2 with
              | Exists.intro off (And.intro hoff he) =>
                  rw [List.mem_range] at hoff; subst he
                  have hlt : off < subs.length :=
                    by rw [hsLen]; exact Nat.lt_of_lt_of_le hoff (Nat.le_trans (Nat.sub_le k 1) hkn)
                  have hsub := isValidAnnSubs_getElem hsubs hlt
                  exact encAnn_witness_raw hn
                    ((hsh.2.2.2.1 (k - 1) htakeLen off hoff).trans
                      (congrArg (fun u => (encAnnGTree H.order hn u).term) List.getElem_take))
                    (by rw [Nat.zero_add, Nat.add_comm 1 off]) hsub
        . cases List.mem_cons.mp hmid with
          | inl h0 => subst h0; exact encAnn_witness_raw hn hsh.1 hmOrd.symm hvVal
          | inr h1 =>
              match List.mem_map.mp h1 with
              | Exists.intro off (And.intro hoff he) =>
                  rw [List.mem_range] at hoff; subst he
                  have hsub := isValidAnnSubs_getElem hus (by rw [husLen]; exact hoff)
                  exact encAnn_witness_raw hn (hsh.2.1 off hoff)
                    (by rw [Nat.zero_add, Nat.add_comm 1 off]) hsub
      . match List.mem_map.mp hrr with
        | Exists.intro off (And.intro hoff he) =>
            rw [List.mem_range] at hoff; subst he
            have hlt : k + off < subs.length := by
              rw [hsLen]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff k)
                (by rw [Nat.add_sub_of_le hkn]; exact Nat.le_refl _)
            have hsub := isValidAnnSubs_getElem hsubs hlt
            exact encAnn_witness_raw hn (hsh.2.2.1 off hoff) (Nat.add_comm 1 (k + off)) hsub
  . intro hannEq
    have hsh := hshared (Fin.mk 0 hn) (subs.take k)
    let sigma := annPopSubst H.order k hn m (Fin.mk 0 hn) ann v (subs.take k) us (subs.drop k)
    have htakeLen : (subs.take k).length = k := List.length_take_of_le (by rw [hsLen]; exact hkn)
    refine And.intro hsh.2.2.2.2 (And.intro ?_ ?_)
    . rw [encAnnGTree_node_at H.order hn (And.intro hn (Nat.le_refl H.order)) hsLen, hannEq,
        encAnnGTree_node_at H.order hn (And.intro hk1 hkn) husLen]
      simp only [annCollapseRule, RuleLHS.toTerm, Term.subst_app, Term.subst_var,
        List.nil_append, List.map_append, List.map_cons, List.singleton_append]
      have huEq := ann_varSeq_subst_zero_subs hn 1 us k
        (by rw [husLen]; exact Nat.le_refl _) sigma hsh.2.1
      have h2Eq := ann_varSeq_subst_zero_subs hn 2 (subs.take k) k
        (by rw [htakeLen]; exact Nat.le_refl _) sigma (hsh.2.2.2.1 k htakeLen)
      have h1Eq := ann_varSeq_subst_subs hn 1 subs k (H.order - k)
        (by rw [Nat.add_sub_of_le hkn, hsLen]; exact Nat.le_refl _) sigma hsh.2.2.1
      rw [List.take_of_length_le (by rw [husLen]; exact Nat.le_refl _)] at huEq
      rw [List.take_of_length_le (by rw [htakeLen]; exact Nat.le_refl _)] at h2Eq
      rw [List.take_of_length_le (by rw [hdropLen]; exact Nat.le_refl _)] at h1Eq
      have hm0 := hsh.1
      dsimp only [m, sigma] at hm0 huEq h2Eq h1Eq
      rw [hannEq] at hm0 huEq h2Eq h1Eq
      rw [hm0, huEq, h2Eq, h1Eq, <- List.map_append, <- List.map_append, List.take_append_drop]
    . intro x hx
      simp only [annCollapseRule, Term.hasVar, RuleLHS.toTerm, Term.varList_app,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        Term.varList_var, varSeq_varList_enc, List.nil_append, List.append_nil] at hx
      rcases List.mem_append.mp hx with hmid | hrr
      . cases List.mem_cons.mp hmid with
        | inl h0 => subst h0; exact encAnn_witness_raw hn hsh.1 hmOrd.symm hvVal
        | inr h1 =>
            change Membership.mem ((List.range k).map (fun off => OVar.mk (0 + off + 1) 1)) x at h1
            match List.mem_map.mp h1 with
            | Exists.intro off (And.intro hoff he) =>
                rw [List.mem_range] at hoff; subst he
                have hsub := isValidAnnSubs_getElem hus (by rw [husLen]; exact hoff)
                exact encAnn_witness_raw hn (hsh.2.1 off hoff) (by rw [Nat.zero_add, Nat.add_comm 1 off]) hsub
      . rcases List.mem_append.mp hrr with h2 | h1b
        . match List.mem_map.mp h2 with
            | Exists.intro off (And.intro hoff he) =>
                rw [List.mem_range] at hoff; subst he
                have hlt : off < subs.length := by rw [hsLen]; exact Nat.lt_of_lt_of_le hoff hkn
                have hsub := isValidAnnSubs_getElem hsubs hlt
                exact encAnn_witness_raw hn
                  ((hsh.2.2.2.1 k htakeLen off hoff).trans
                    (congrArg (fun u => (encAnnGTree H.order hn u).term) List.getElem_take))
                  (by rw [Nat.zero_add, Nat.add_comm 1 off]) hsub
        . match List.mem_map.mp h1b with
            | Exists.intro off (And.intro hoff he) =>
                rw [List.mem_range] at hoff; subst he
                have hlt : k + off < subs.length := by
                  rw [hsLen]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff k)
                    (by rw [Nat.add_sub_of_le hkn]; exact Nat.le_refl _)
                have hsub := isValidAnnSubs_getElem hsubs hlt
                exact encAnn_witness_raw hn (hsh.2.2.1 off hoff) (Nat.add_comm 1 (k + off)) hsub

/-- Forward simulation: every valid `AnnStep H c U` maps to `StepCfg (annToAOTPS H)` (`Section 4.2`). -/
theorem ann_step_fwd {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P)
    (c : AnnConfig Gamma P) (U : List (AnnConfig Gamma P))
    (hc : IsValidAnnStack H.order H.order c.2) (hst : AnnStep H c U) :
    StepCfg (annToAOTPS H) (encAnnCfg H c) (U.map (encAnnCfg H)) := by
  match hst with
  | Exists.intro rl (And.intro hrlMem (And.intro hsrc (And.intro htop
      (Exists.intro s' (And.intro hap hU))))) =>
      have hwf := H.rules_wf rl hrlMem
      cases cs : c.2 with
      | empty _ => rw [cs] at htop; cases htop
      | node a ann subs =>
          rw [cs] at hc htop hap
          have htopEq : a = rl.top := Option.some.inj htop
          subst htopEq
          have hsLen : subs.length = H.order := hc.2.1
          have hannOrd : ValidStackOrd H.order ann.ord := hc.2.2.1
          have hannVal : IsValidAnnStack H.order ann.ord ann := hc.2.2.2.1
          have hsubs : IsValidAnnSubs H.order 1 subs := hc.2.2.2.2
          let m : Fin H.order := Fin.mk (ann.ord - 1) (sub_one_lt_of_pos_le hannOrd.1 hannOrd.2)
          have hUeq : U.map (encAnnCfg H) =
              rl.dst.map (fun q => (q, encAnnGTree H.order H.order_pos s')) := by
            rw [hU, List.map_map]; rfl
          have hcfgC : (encAnnCfg H c).2 = encAnnGTree H.order H.order_pos (.node rl.top ann subs) := by
            dsimp only [encAnnCfg]; rw [cs]
          cases hop : rl.op with
          | push1 b =>
              rw [hop] at hwf hap; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true] at hap
              split at hap
              . have hs' : s' = annPushLinkStack 1 b rl.top ann subs := (Option.some.inj hap).symm
                subst hs'
                have hfwd := (ann_shallow_step_fwd H rl.top b ann subs rl.src rl.dst
                  hannOrd hannVal hsLen hsubs).1 1 (Nat.le_refl 1) H.order_pos
                refine Exists.intro
                  (annPushLinkRule H.order 1 (Nat.le_refl 1) H.order_pos rl.top b m rl.src rl.dst)
                  (And.intro ?_ (And.intro hsrc (Exists.intro _ (And.intro hfwd.2.2 (And.intro ?_
                    (Exists.intro (encAnnGTree H.order H.order_pos _) (And.intro hfwd.1.symm hUeq)))))))
                . refine List.mem_flatMap.mpr
                    (Exists.intro (Subtype.mk rl hrlMem) (And.intro (List.mem_attach _ (Subtype.mk rl hrlMem))
                      (annRulesForOp_mem_push1 H.order_pos (H.rules_wf rl hrlMem) hop m)))
                . rw [hcfgC]; exact hfwd.2.1.symm
              . next hnot => exact absurd H.order_pos hnot
          | pushLink k b =>
              rw [hop] at hwf hap; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true] at hap
              split at hap
              . have hs' : s' = annPushLinkStack k b rl.top ann subs := (Option.some.inj hap).symm
                subst hs'
                have hfwd := (ann_shallow_step_fwd H rl.top b ann subs rl.src rl.dst
                  hannOrd hannVal hsLen hsubs).1 k hwf.1 hwf.2
                refine Exists.intro (annPushLinkRule H.order k hwf.1 hwf.2 rl.top b m rl.src rl.dst)
                  (And.intro ?_ (And.intro hsrc (Exists.intro _ (And.intro hfwd.2.2 (And.intro ?_
                    (Exists.intro (encAnnGTree H.order H.order_pos _) (And.intro hfwd.1.symm hUeq)))))))
                . refine List.mem_flatMap.mpr
                    (Exists.intro (Subtype.mk rl hrlMem) (And.intro (List.mem_attach _ (Subtype.mk rl hrlMem))
                      (annRulesForOp_mem_pushLink H.order_pos (H.rules_wf rl hrlMem) hop hwf m)))
                . rw [hcfgC]; exact hfwd.2.1.symm
              . cases hap
          | pushCopy k =>
              rw [hop] at hwf hap; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true] at hap
              split at hap
              . have hs' : s' = annPushCopyStack k rl.top ann subs := (Option.some.inj hap).symm
                subst hs'
                have hfwd := (ann_shallow_step_fwd H rl.top rl.top ann subs rl.src rl.dst
                  hannOrd hannVal hsLen hsubs).2 k hwf.1 hwf.2
                refine Exists.intro (annPushCopyRule H.order k hwf.1 hwf.2 rl.top m rl.src rl.dst)
                  (And.intro ?_ (And.intro hsrc (Exists.intro _ (And.intro hfwd.2.2 (And.intro ?_
                    (Exists.intro (encAnnGTree H.order H.order_pos _) (And.intro hfwd.1.symm hUeq)))))))
                . refine List.mem_flatMap.mpr
                    (Exists.intro (Subtype.mk rl hrlMem) (And.intro (List.mem_attach _ (Subtype.mk rl hrlMem))
                      (annRulesForOp_mem_pushCopy H.order_pos (H.rules_wf rl hrlMem) hop hwf m)))
                . rw [hcfgC]; exact hfwd.2.1.symm
              . cases hap
          | pop1 =>
              rw [hop] at hwf hap; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true] at hap
              split at hap
              . cases hget : subs[0]? with
                | none => rw [hget] at hap; cases hap
                | some u =>
                    rw [hget] at hap
                    cases hu : u with
                    | empty _ => rw [hu] at hap; cases hap
                    | node b v uks =>
                        rw [hu] at hap; dsimp only at hap
                        cases hlenU : (uks.length == 1) with
                        | false => rw [hlenU] at hap; cases hap
                        | true =>
                            rw [hlenU] at hap; simp only [ite_true] at hap
                            have hs' : s' = .node b v (uks ++ subs.drop 1) := (Option.some.inj hap).symm
                            have huksLen : uks.length = 1 := beq_iff_eq.mp hlenU
                            have hs0 : subs[0]'(by rw [hsLen]; exact H.order_pos) = .node b v uks := by
                              have hlt : 0 < subs.length := by rw [hsLen]; exact H.order_pos
                              rw [List.getElem?_eq_getElem hlt] at hget; exact (Option.some.inj hget).trans hu
                            have hsub0 := isValidAnnSubs_getElem hsubs (by rw [hsLen]; exact H.order_pos)
                            rw [hs0] at hsub0
                            have hpc := (ann_popCollapse_step_fwd H rl.top b ann v subs uks 1 (Nat.le_refl 1)
                              H.order_pos rl.src rl.dst hsLen hsubs huksLen hsub0.2.2.2.2 hsub0.2.2.1 hsub0.2.2.2.1).1
                              hannOrd hannVal hs0
                            let mv : Fin H.order :=
                              Fin.mk (v.ord - 1) (sub_one_lt_of_pos_le hsub0.2.2.1.1 hsub0.2.2.1.2)
                            refine Exists.intro
                              (annPopRule H.order 1 (Nat.le_refl 1) H.order_pos rl.top b mv m rl.src rl.dst)
                              (And.intro ?_ (And.intro hsrc (Exists.intro _ (And.intro hpc.2.2 (And.intro ?_
                                (Exists.intro (encAnnGTree H.order H.order_pos s') (And.intro ?_ hUeq)))))))
                            . refine List.mem_flatMap.mpr
                                (Exists.intro (Subtype.mk rl hrlMem)
                                  (And.intro (List.mem_attach _ (Subtype.mk rl hrlMem))
                                    (annRulesForOp_mem_pop1 H.order_pos (H.rules_wf rl hrlMem) hop mv m)))
                            . rw [hcfgC]; exact hpc.2.1.symm
                            . rw [hs']; exact hpc.1.symm
              . next hnot => exact absurd H.order_pos hnot
          | popHigher k =>
              rw [hop] at hwf hap; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true] at hap
              have hk1 : 1 <= k := Nat.le_trans (by decide : 1 <= 2) hwf.1
              split at hap
              . cases hget : subs[k - 1]? with
                | none => rw [hget] at hap; cases hap
                | some u =>
                    rw [hget] at hap
                    cases hu : u with
                    | empty _ => rw [hu] at hap; cases hap
                    | node b v uks =>
                        rw [hu] at hap; dsimp only at hap
                        cases hlenU : (uks.length == k) with
                        | false => rw [hlenU] at hap; cases hap
                        | true =>
                            rw [hlenU] at hap; simp only [ite_true] at hap
                            have hs' : s' = .node b v (uks ++ subs.drop k) := (Option.some.inj hap).symm
                            have huksLen : uks.length = k := beq_iff_eq.mp hlenU
                            have hlt : k - 1 < subs.length :=
                              by rw [hsLen]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hk1 (Nat.zero_lt_succ 0)) hwf.2
                            have hsk : subs[k - 1]'hlt = .node b v uks := by
                              rw [List.getElem?_eq_getElem hlt] at hget; exact (Option.some.inj hget).trans hu
                            have hsubk := isValidAnnSubs_getElem hsubs hlt
                            rw [Nat.add_sub_cancel' hk1, hsk] at hsubk
                            have hpc := (ann_popCollapse_step_fwd H rl.top b ann v subs uks k hk1 hwf.2
                              rl.src rl.dst hsLen hsubs huksLen hsubk.2.2.2.2 hsubk.2.2.1 hsubk.2.2.2.1).1
                              hannOrd hannVal hsk
                            let mv : Fin H.order :=
                              Fin.mk (v.ord - 1) (sub_one_lt_of_pos_le hsubk.2.2.1.1 hsubk.2.2.1.2)
                            refine Exists.intro
                              (annPopRule H.order k hk1 hwf.2 rl.top b mv m rl.src rl.dst)
                              (And.intro ?_ (And.intro hsrc (Exists.intro _ (And.intro hpc.2.2 (And.intro ?_
                                (Exists.intro (encAnnGTree H.order H.order_pos s') (And.intro ?_ hUeq)))))))
                            . refine List.mem_flatMap.mpr
                                (Exists.intro (Subtype.mk rl hrlMem)
                                  (And.intro (List.mem_attach _ (Subtype.mk rl hrlMem))
                                    (annRulesForOp_mem_popHigher H.order_pos (H.rules_wf rl hrlMem) hop hwf mv m)))
                            . rw [hcfgC]; exact hpc.2.1.symm
                            . rw [hs']; exact hpc.1.symm
              . cases hap
          | collapse k =>
              rw [hop] at hwf hap; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true] at hap
              split at hap
              . cases hannC : ann with
                | empty _ => rw [hannC] at hap; cases hap
                | node b v vks =>
                    rw [hannC] at hap hannVal; dsimp only at hap
                    cases hlenV : (vks.length == k) with
                    | false => rw [hlenV] at hap; cases hap
                    | true =>
                        rw [hlenV] at hap; simp only [ite_true] at hap
                        have hs' : s' = .node b v (vks ++ subs.drop k) := (Option.some.inj hap).symm
                        have hvksLen : vks.length = k := beq_iff_eq.mp hlenV
                        have hpc := (ann_popCollapse_step_fwd H rl.top b (.node b v vks) v subs vks k hwf.1 hwf.2
                          rl.src rl.dst hsLen hsubs hvksLen hannVal.2.2.2.2 hannVal.2.2.1 hannVal.2.2.2.1).2 rfl
                        let mv : Fin H.order :=
                          Fin.mk (v.ord - 1) (sub_one_lt_of_pos_le hannVal.2.2.1.1 hannVal.2.2.1.2)
                        refine Exists.intro
                          (annCollapseRule H.order k hwf.1 hwf.2 rl.top b mv rl.src rl.dst)
                          (And.intro ?_ (And.intro hsrc (Exists.intro _ (And.intro hpc.2.2 (And.intro ?_
                            (Exists.intro (encAnnGTree H.order H.order_pos s') (And.intro ?_ hUeq)))))))
                        . refine List.mem_flatMap.mpr
                            (Exists.intro (Subtype.mk rl hrlMem)
                              (And.intro (List.mem_attach _ (Subtype.mk rl hrlMem))
                                (annRulesForOp_mem_collapse H.order_pos (H.rules_wf rl hrlMem) hop hwf mv)))
                        . rw [hcfgC, hannC]; exact hpc.2.1.symm
                        . rw [hs']; exact hpc.1.symm
              . cases hap

/-- Helper: extracting encoded stack root equality from shallow rule matching. -/
private theorem ann_shallow_lhs_bwd {Gamma : Type} {n : Nat} (hn : 1 <= n)
    (a top : Gamma) (ann : AnnStack Gamma) (subs : List (AnnStack Gamma)) (hsLen : subs.length = n)
    (m : Fin n) (sigma : Subst (AnnSym Gamma n) OVar)
    (h : (encAnnGTree n hn (.node a ann subs)).term =
      Term.subst sigma (RuleLHS.shallow (.node top (Fin.mk (n - 1) (sub_one_lt_of_pos_le hn (Nat.le_refl n))))
        (Term.var (OVar.mk (m.1 + 1) 0) :: varSeq 1 0 n)).toTerm) :
    a = top /\ sigma (OVar.mk (m.1 + 1) 0) = (encAnnGTree n hn ann).term /\
    forall off (hoff : off < n),
      sigma (OVar.mk (0 + off + 1) 1) = (encAnnGTree n hn (subs[off]'(by rw [hsLen]; exact hoff))).term := by
  rw [encAnnGTree_node_at n hn (And.intro hn (Nat.le_refl n)) hsLen] at h
  simp only [RuleLHS.toTerm, Term.subst_app, Term.subst_var, List.map_cons] at h
  injection h with hsym hch
  have ha : a = top := (annSym_node_eq hsym).1
  injection hch with h0 htail
  exact And.intro ha (And.intro h0.symm (ann_varSeq_getElem_eq hn 1 0 n sigma subs hsLen htail.symm))

/-- Backward simulation for `push1` / `pushLink`. -/
private theorem ann_pushLink_step_bwd {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P)
    (p : P) (a : Gamma) (ann : AnnStack Gamma) (subs : List (AnnStack Gamma))
    (hsLen : subs.length = H.order) (rl : AnnRule Gamma P) (hrlMem : Membership.mem H.rules rl)
    (k : Nat) (hk1 : 1 <= k) (hkn : k <= H.order) (b : Gamma) (m : Fin H.order)
    (sigma : Subst (AnnSym Gamma H.order) OVar) (u : GTree (annOrdSym Gamma H.order))
    (U' : List (AOTPSConfig (annOrdSym Gamma H.order) P))
    (hsrc : rl.src = p) (hlhs : (encAnnGTree H.order H.order_pos (.node a ann subs)).term =
      Term.subst sigma (annPushLinkRule H.order k hk1 hkn rl.top b m rl.src rl.dst).lhs.toTerm)
    (hrhs : u.term = Term.subst sigma (annPushLinkRule H.order k hk1 hkn rl.top b m rl.src rl.dst).rhs)
    (hU' : U' = rl.dst.map (fun q => (q, u)))
    (hopEq : applyAnnOp H.order rl.op (.node a ann subs) = some (annPushLinkStack k b a ann subs)) :
    Exists (fun U : List (AnnConfig Gamma P) => AnnStep H (p, .node a ann subs) U /\ U' = U.map (encAnnCfg H)) := by
  have hn := H.order_pos
  have hsh := ann_shallow_lhs_bwd hn a rl.top ann subs hsLen m sigma hlhs
  have haTop : a = rl.top := hsh.1
  let s' := annPushLinkStack k b a ann subs
  have huEq : u = encAnnGTree H.order hn s' := by
    refine gtree_eq_of_term_eq (hrhs.trans ?_)
    have htakeK : (subs.take k).length = k := List.length_take_of_le (by rw [hsLen]; exact hkn)
    have htake1 : (subs.take 1).length = 1 := List.length_take_of_le (by rw [hsLen]; exact hn)
    have hdrop1 : (subs.drop 1).length = H.order - 1 := by rw [List.length_drop, hsLen]
    have hlenOuter : (AnnStack.node a ann (subs.take 1) :: subs.drop 1).length = H.order := by
      rw [List.length_cons, hdrop1]; exact Nat.sub_add_cancel hn
    simp only [annPushLinkRule, Term.subst_app, Term.subst_var, List.map_cons]
    rw [<- haTop]; dsimp only [s', annPushLinkStack]
    rw [encAnnGTree_node_at H.order hn (And.intro hn (Nat.le_refl H.order)) hlenOuter]
    simp only [List.map_cons]
    rw [encAnnGTree_node_at H.order hn (And.intro hk1 hkn) htakeK,
      encAnnGTree_node_at H.order hn (And.intro (Nat.le_refl 1) hn) htake1]
    have hkEq := ann_varSeq_subst_zero_subs hn 1 subs k (by rw [hsLen]; exact hkn) sigma
      (fun off hoff => hsh.2.2 off (Nat.lt_of_lt_of_le hoff hkn))
    have h1Eq := ann_varSeq_subst_zero_subs hn 1 subs 1 (by rw [hsLen]; exact hn) sigma
      (fun off hoff => hsh.2.2 off (Nat.lt_of_lt_of_le hoff hn))
    have hdEq := ann_varSeq_subst_subs hn 1 subs 1 (H.order - 1)
      (by rw [Nat.add_sub_cancel' hn, hsLen]; exact Nat.le_refl _) sigma (fun off hoff => by
        have hlt : 1 + off < H.order := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff 1)
          (by rw [Nat.add_sub_cancel' hn]; exact Nat.le_refl _)
        have hstep := hsh.2.2 (1 + off) hlt; rw [Nat.zero_add] at hstep; exact hstep)
    rw [List.take_of_length_le (by rw [hdrop1]; exact Nat.le_refl _)] at hdEq
    rw [hsh.2.1, hkEq, h1Eq, hdEq]
  refine Exists.intro (rl.dst.map (fun q => (q, s'))) (And.intro
    (Exists.intro rl (And.intro hrlMem (And.intro hsrc (And.intro (congrArg some haTop)
      (Exists.intro s' (And.intro hopEq rfl)))))) ?_)
  rw [hU', huEq, List.map_map]; rfl

/-- Backward simulation for `pop1` / `popHigher`. -/
private theorem ann_pop_step_bwd {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P)
    (p : P) (a : Gamma) (ann : AnnStack Gamma) (subs : List (AnnStack Gamma))
    (hsLen : subs.length = H.order) (rl : AnnRule Gamma P) (hrlMem : Membership.mem H.rules rl)
    (k : Nat) (hk1 : 1 <= k) (hkn : k <= H.order) (b : Gamma) (m m1 : Fin H.order)
    (sigma : Subst (AnnSym Gamma H.order) OVar) (u : GTree (annOrdSym Gamma H.order))
    (U' : List (AOTPSConfig (annOrdSym Gamma H.order) P))
    (hsrc : rl.src = p) (hlhs : (encAnnGTree H.order H.order_pos (.node a ann subs)).term =
      Term.subst sigma (annPopRule H.order k hk1 hkn rl.top b m m1 rl.src rl.dst).lhs.toTerm)
    (hrhs : u.term = Term.subst sigma (annPopRule H.order k hk1 hkn rl.top b m m1 rl.src rl.dst).rhs)
    (hU' : U' = rl.dst.map (fun q => (q, u)))
    (hopPop : forall (v : AnnStack Gamma) (uks : List (AnnStack Gamma)),
      subs[k - 1]'(by rw [hsLen]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hk1 (Nat.zero_lt_succ 0)) hkn) = .node b v uks ->
      uks.length = k -> applyAnnOp H.order rl.op (.node a ann subs) = some (.node b v (uks ++ subs.drop k))) :
    Exists (fun U : List (AnnConfig Gamma P) => AnnStep H (p, .node a ann subs) U /\ U' = U.map (encAnnCfg H)) := by
  have hn := H.order_pos
  rw [encAnnGTree_node_at H.order hn (And.intro hn (Nat.le_refl H.order)) hsLen] at hlhs
  simp only [annPopRule, RuleLHS.toTerm, Term.subst_app, Term.subst_var,
    List.map_append, List.map_cons, List.map_nil] at hlhs
  injection hlhs with hsym hch
  have haTop : a = rl.top := (annSym_node_eq hsym).1
  have hltSub : k - 1 < subs.length :=
    by rw [hsLen]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hk1 (Nat.zero_lt_succ 0)) hkn
  have hlook := congrArg (fun l => l[k]?) hch
  have hlLen : (sigma (OVar.mk (m1.1 + 1) 3) ::
      (varSeq (Sigma := AnnSym Gamma H.order) 2 0 (k - 1)).map (Term.subst sigma)).length = k := by
    rw [List.length_cons, List.length_map, varSeq_length_enc, Nat.sub_add_cancel hk1]
  have hkIdxEq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
  have hlookL : ((encAnnGTree H.order hn ann).term ::
      (subs.map (encAnnGTree H.order hn)).map GTree.term)[k]? =
      some (encAnnGTree H.order hn (subs[k - 1]'hltSub)).term := by
    rw [show ((encAnnGTree H.order hn ann).term ::
        (subs.map (encAnnGTree H.order hn)).map GTree.term)[k]? =
        ((encAnnGTree H.order hn ann).term ::
        (subs.map (encAnnGTree H.order hn)).map GTree.term)[(k - 1) + 1]? from
      congrArg (fun idx => ((encAnnGTree H.order hn ann).term ::
        (subs.map (encAnnGTree H.order hn)).map GTree.term)[idx]?) hkIdxEq]
    rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hltSub]; rfl
  rw [hlookL,
    List.getElem?_append_left (by rw [List.length_append, List.length_singleton, hlLen]; exact Nat.lt_succ_self k),
    List.getElem?_append_right (Nat.le_of_eq hlLen), hlLen, Nat.sub_self, List.getElem?_cons_zero] at hlook
  match encAnnGTree_eq_node_inv hn (Option.some.inj hlook) with
  | Exists.intro v (Exists.intro uks (And.intro hsk (And.intro huksPre hts))) =>
      have huksLen : uks.length = k := by rw [huksPre, Nat.sub_add_cancel hk1]
      injection hts with hv0 huEq
      have hu1 := ann_varSeq_getElem_eq hn 1 0 k sigma uks huksLen huEq
      have hdrop := congrArg (fun l => l.drop (k + 1)) hch
      have hdLenL : (sigma (OVar.mk (m1.1 + 1) 3) ::
          (varSeq (Sigma := AnnSym Gamma H.order) 2 0 (k - 1)).map (Term.subst sigma) ++
          [Term.app (.node b (Fin.mk (k - 1) (sub_one_lt_of_pos_le hk1 hkn)))
            (sigma (OVar.mk (m.1 + 1) 0) ::
              (varSeq (Sigma := AnnSym Gamma H.order) 1 0 k).map (Term.subst sigma))]).length = k + 1 := by
        rw [List.length_append, List.length_singleton, hlLen]
      rw [List.drop_succ_cons, <- List.map_drop, <- List.map_drop,
        list_drop_append_exact _ _ (k + 1) hdLenL] at hdrop
      have hdropLen : (subs.drop k).length = H.order - k := by rw [List.length_drop, hsLen]
      have hr1 := ann_varSeq_getElem_eq hn 1 k (H.order - k) sigma (subs.drop k) hdropLen hdrop.symm
      let s' : AnnStack Gamma := .node b v (uks ++ subs.drop k)
      have huEqTree : u = encAnnGTree H.order hn s' :=
        gtree_eq_of_term_eq (hrhs.trans (ann_popCollapse_rhs_eval hn hk1 hkn b m v uks (subs.drop k)
          huksLen hdropLen sigma hv0 hu1 hr1))
      refine Exists.intro (rl.dst.map (fun q => (q, s'))) (And.intro
        (Exists.intro rl (And.intro hrlMem (And.intro hsrc (And.intro (congrArg some haTop)
          (Exists.intro s' (And.intro (hopPop v uks hsk huksLen) rfl)))))) ?_)
      rw [hU', huEqTree, List.map_map]; rfl

/-- Backward simulation: every `StepCfg (annToAOTPS H)` from a valid encoded config simulates an `AnnStep H`. -/
theorem ann_step_bwd {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P)
    (c : AnnConfig Gamma P) (U' : List (AOTPSConfig (annOrdSym Gamma H.order) P))
    (hc : IsValidAnnStack H.order H.order c.2) (hst : StepCfg (annToAOTPS H) (encAnnCfg H c) U') :
    Exists (fun U : List (AnnConfig Gamma P) => AnnStep H c U /\ U' = U.map (encAnnCfg H)) := by
  match hst with
  | Exists.intro rl' (And.intro hrlMem' (And.intro hsrc (Exists.intro sigma (And.intro _
      (And.intro hlhs (Exists.intro u (And.intro hrhs hU'))))))) =>
      match List.mem_flatMap.mp hrlMem' with
      | Exists.intro pr (And.intro _ hmem) =>
          let rl := pr.1
          have hrlMem : Membership.mem H.rules rl := pr.2
          have hwf := H.rules_wf rl hrlMem
          have hprops := annRulesForOp_props H.order H.order_pos rl.top rl.src rl.dst rl.op hwf rl' hmem
          have hspec := annRulesForOp_mem H.order H.order_pos rl.top rl.src rl.dst rl.op hwf rl' hmem
          dsimp only [encAnnCfg] at hsrc hlhs
          have hsrc' : rl.src = c.1 := hprops.2.2.1.symm.trans hsrc
          have hU'' : U' = rl.dst.map (fun q => (q, u)) := by rw [hU', hprops.2.2.2.1]
          cases cs : c.2 with
          | empty k0 =>
              rw [cs] at hc hlhs
              rw [encAnnGTree_empty H.order H.order_pos (by rw [hc.2]; exact hc.1)] at hlhs
              have hroot := hprops.2.2.2.2.2
              cases hlhsE : rl'.lhs with
              | shallow _ _ =>
                  rw [hlhsE] at hlhs hroot; dsimp only [RuleLHS.rootSym] at hroot
                  rw [hroot] at hlhs; simp only [RuleLHS.toTerm, Term.subst_app] at hlhs; cases hlhs
              | deep _ _ _ _ _ =>
                  rw [hlhsE] at hlhs hroot; dsimp only [RuleLHS.rootSym] at hroot
                  rw [hroot] at hlhs; simp only [RuleLHS.toTerm, Term.subst_app] at hlhs; cases hlhs
          | node a ann subs =>
              rw [cs] at hc hlhs
              have hcEq : c = (c.1, .node a ann subs) := Prod.ext rfl cs
              rw [hcEq]
              have hsLen : subs.length = H.order := hc.2.1
              have hn := H.order_pos
              cases hop : rl.op with
              | push1 b =>
                  rw [hop] at hspec; dsimp only [AnnRuleSpec] at hspec
                  match hspec with
                  | Exists.intro m he =>
                      rw [he] at hlhs hrhs
                      have hap : applyAnnOp H.order rl.op (.node a ann subs) =
                          some (annPushLinkStack 1 b a ann subs) := by
                        rw [hop]; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true]; split
                        . rfl
                        . next hnot => exact absurd hn hnot
                      exact ann_pushLink_step_bwd H c.1 a ann subs hsLen rl hrlMem 1
                        (Nat.le_refl 1) hn b m sigma u U' hsrc' hlhs hrhs hU'' hap
              | pushLink k b =>
                  rw [hop] at hspec; dsimp only [AnnRuleSpec] at hspec
                  match hspec with
                  | Exists.intro hk (Exists.intro m he) =>
                      rw [he] at hlhs hrhs
                      have hap : applyAnnOp H.order rl.op (.node a ann subs) =
                          some (annPushLinkStack k b a ann subs) := by
                        rw [hop]; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true]; split
                        . rfl
                        . next hnot => exact absurd hk hnot
                      exact ann_pushLink_step_bwd H c.1 a ann subs hsLen rl hrlMem k
                        hk.1 hk.2 b m sigma u U' hsrc' hlhs hrhs hU'' hap
              | pushCopy k =>
                  rw [hop] at hspec; dsimp only [AnnRuleSpec] at hspec
                  match hspec with
                  | Exists.intro hk (Exists.intro m he) =>
                      rw [he] at hlhs hrhs
                      have hk1 : 1 <= k := Nat.le_trans (by decide : 1 <= 2) hk.1
                      have hsh := ann_shallow_lhs_bwd hn a rl.top ann subs hsLen m sigma hlhs
                      let s' := annPushCopyStack k a ann subs
                      have huEq : u = encAnnGTree H.order hn s' := by
                        refine gtree_eq_of_term_eq (hrhs.trans ?_)
                        have hkm1Len : (subs.take (k - 1)).length = k - 1 :=
                          List.length_take_of_le (by rw [hsLen]; exact Nat.le_trans (Nat.sub_le k 1) hk.2)
                        have hkLen : (subs.take k).length = k := List.length_take_of_le (by rw [hsLen]; exact hk.2)
                        have hdkLen : (subs.drop k).length = H.order - k := by rw [List.length_drop, hsLen]
                        have hlenO :
                            (subs.take (k - 1) ++ [AnnStack.node a ann (subs.take k)] ++ subs.drop k).length =
                            H.order := by
                          rw [List.length_append, List.length_append, List.length_singleton,
                            hkm1Len, hdkLen, Nat.sub_add_cancel hk1, Nat.add_sub_of_le hk.2]
                        rw [<- hsh.1]; dsimp only [s', annPushCopyStack]
                        rw [encAnnGTree_node_at H.order hn (And.intro hn (Nat.le_refl H.order)) hlenO]
                        simp only [annPushCopyRule, Term.subst_app, Term.subst_var,
                          List.map_append, List.map_cons, List.map_nil]
                        rw [encAnnGTree_node_at H.order hn (And.intro hk1 hk.2) hkLen]
                        have hkm1 := ann_varSeq_subst_zero_subs hn 1 subs (k - 1)
                          (by rw [hsLen]; exact Nat.le_trans (Nat.sub_le k 1) hk.2)
                          sigma (fun off hoff => hsh.2.2 off
                            (Nat.lt_of_lt_of_le hoff (Nat.le_trans (Nat.sub_le k 1) hk.2)))
                        have hkEq := ann_varSeq_subst_zero_subs hn 1 subs k (by rw [hsLen]; exact hk.2)
                          sigma (fun off hoff => hsh.2.2 off (Nat.lt_of_lt_of_le hoff hk.2))
                        have hdkEq := ann_varSeq_subst_subs hn 1 subs k (H.order - k)
                          (by rw [Nat.add_sub_of_le hk.2, hsLen]; exact Nat.le_refl _) sigma (fun off hoff => by
                            have hlt : k + off < H.order := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff k)
                              (by rw [Nat.add_sub_of_le hk.2]; exact Nat.le_refl _)
                            have hstep := hsh.2.2 (k + off) hlt; rw [Nat.zero_add] at hstep; exact hstep)
                        rw [List.take_of_length_le (by rw [hdkLen]; exact Nat.le_refl _)] at hdkEq
                        rw [hsh.2.1, hkm1, hkEq, hdkEq]
                      have hap : applyAnnOp H.order rl.op (.node a ann subs) = some s' := by
                        rw [hop]; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true]; split
                        . rfl
                        . next hnot => exact absurd hk hnot
                      refine Exists.intro (rl.dst.map (fun q => (q, s'))) (And.intro
                        (Exists.intro rl (And.intro hrlMem (And.intro hsrc' (And.intro (congrArg some hsh.1)
                          (Exists.intro s' (And.intro hap rfl)))))) ?_)
                      rw [hU'', huEq, List.map_map]; rfl
              | pop1 =>
                  rw [hop] at hspec; dsimp only [AnnRuleSpec] at hspec
                  match hspec with
                  | Exists.intro m (Exists.intro m1 (Exists.intro b he)) =>
                      rw [he] at hlhs hrhs
                      exact ann_pop_step_bwd H c.1 a ann subs hsLen rl hrlMem 1 (Nat.le_refl 1) hn b m m1
                        sigma u U' hsrc' hlhs hrhs hU'' (fun v uks hsk hulen => by
                          rw [hop]; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true]; split
                          . have h0 : 0 < subs.length := by rw [hsLen]; exact hn
                            rw [list_getElem_eq (Nat.sub_self 1) _ h0] at hsk
                            rw [List.getElem?_eq_getElem h0, hsk]
                            simp only [beq_iff_eq.mpr hulen, ite_true]
                          . next hnot => exact absurd hn hnot)
              | popHigher k =>
                  rw [hop] at hspec; dsimp only [AnnRuleSpec] at hspec
                  match hspec with
                  | Exists.intro hk (Exists.intro m (Exists.intro m1 (Exists.intro b he))) =>
                      have hk1 : 1 <= k := Nat.le_trans (by decide : 1 <= 2) hk.1
                      rw [he] at hlhs hrhs
                      exact ann_pop_step_bwd H c.1 a ann subs hsLen rl hrlMem k hk1 hk.2 b m m1
                        sigma u U' hsrc' hlhs hrhs hU'' (fun v uks hsk hulen => by
                          rw [hop]; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true]; split
                          . have hlt : k - 1 < subs.length :=
                              by rw [hsLen]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hk1 (Nat.zero_lt_succ 0)) hk.2
                            rw [List.getElem?_eq_getElem hlt, hsk]
                            simp only [beq_iff_eq.mpr hulen, ite_true]
                          . next hnot => exact absurd hk hnot)
              | collapse k =>
                  rw [hop] at hspec; dsimp only [AnnRuleSpec] at hspec
                  match hspec with
                  | Exists.intro hk (Exists.intro m (Exists.intro b he)) =>
                      rw [he] at hlhs hrhs
                      rw [encAnnGTree_node_at H.order hn (And.intro hn (Nat.le_refl H.order)) hsLen] at hlhs
                      simp only [annCollapseRule, RuleLHS.toTerm, Term.subst_app, Term.subst_var,
                        List.nil_append, List.map_append, List.map_cons, List.singleton_append] at hlhs
                      injection hlhs with hsym hch
                      have haTop : a = rl.top := (annSym_node_eq hsym).1
                      injection hch with h0 hsubsT
                      match encAnnGTree_eq_node_inv hn h0 with
                      | Exists.intro v (Exists.intro vks (And.intro hannEq (And.intro hvksPre hts))) =>
                          have hvksLen : vks.length = k := by rw [hvksPre, Nat.sub_add_cancel hk.1]
                          injection hts with hv0 hvEq
                          have hu1 := ann_varSeq_getElem_eq hn 1 0 k sigma vks hvksLen hvEq
                          have hdrop := congrArg (fun l => l.drop k) hsubsT
                          have h2Len :
                              ((varSeq (Sigma := AnnSym Gamma H.order) 2 0 k).map (Term.subst sigma)).length = k :=
                            by rw [List.length_map, varSeq_length_enc]
                          rw [<- List.map_drop, <- List.map_drop, list_drop_append_exact _ _ k h2Len] at hdrop
                          have hdropLen : (subs.drop k).length = H.order - k := by rw [List.length_drop, hsLen]
                          have hr1 := ann_varSeq_getElem_eq hn 1 k (H.order - k) sigma (subs.drop k) hdropLen
                            hdrop.symm
                          let s' : AnnStack Gamma := .node b v (vks ++ subs.drop k)
                          have huEqTree : u = encAnnGTree H.order hn s' :=
                            gtree_eq_of_term_eq (hrhs.trans (ann_popCollapse_rhs_eval hn hk.1 hk.2 b m v
                              vks (subs.drop k) hvksLen hdropLen sigma hv0 hu1 hr1))
                          have hap : applyAnnOp H.order rl.op (.node a ann subs) = some s' := by
                            rw [hop]; simp only [applyAnnOp, hsLen, beq_self_eq_true, ite_true]; split
                            . rw [hannEq]
                              simp only [beq_iff_eq.mpr hvksLen, ite_true]; rfl
                            . next hnot => exact absurd hk hnot
                          refine Exists.intro (rl.dst.map (fun q => (q, s'))) (And.intro
                            (Exists.intro rl (And.intro hrlMem (And.intro hsrc' (And.intro (congrArg some haTop)
                              (Exists.intro s' (And.intro hap rfl)))))) ?_)
                          rw [hU'', huEqTree, List.map_map]; rfl

/-- Order-`n` validity invariant along `AnnStep`. -/
theorem annStep_valid {Gamma P : Type} (H : AnnHOPDS Gamma P) (c : AnnConfig Gamma P) (U : List (AnnConfig Gamma P))
    (hc : IsValidAnnStack H.order H.order c.2) (hst : AnnStep H c U) :
    forall u : AnnConfig Gamma P, Membership.mem U u -> IsValidAnnStack H.order H.order u.2 := by
  match hst with
  | Exists.intro rl (And.intro _ (And.intro _ (And.intro _ (Exists.intro s' (And.intro hap hU))))) =>
      intro u hu; rw [hU] at hu
      match List.mem_map.mp hu with
      | Exists.intro _ (And.intro _ he) =>
          subst he; exact applyAnnOp_valid hc hap

/-- Injectivity of `encAnnCfg` on valid `AnnHOPDS` configurations. -/
theorem encAnnCfg_inj {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P)
    (c1 c2 : AnnConfig Gamma P) (h1 : IsValidAnnStack H.order H.order c1.2)
    (h2 : IsValidAnnStack H.order H.order c2.2) (heq : encAnnCfg H c1 = encAnnCfg H c2) : c1 = c2 := by
  cases c1; cases c2; dsimp only [encAnnCfg] at heq
  injection heq with hp ht
  exact Prod.ext hp (encAnnGTree_inj H.order_pos h1 h2 ht)

/-- Exact alternating backward-reachability correspondence `PreStar (annToAOTPS H) <-> AnnPreStar H`. -/
theorem ann_preStar_iff {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P)
    (target : AnnConfig Gamma P -> Prop) (c : AnnConfig Gamma P) (hc : IsValidAnnStack H.order H.order c.2) :
    PreStar (annToAOTPS H) (fun c' => Exists (fun d : AnnConfig Gamma P =>
      IsValidAnnStack H.order H.order d.2 /\ c' = encAnnCfg H d /\ target d)) (encAnnCfg H c) <->
      AnnPreStar H target c :=
  gen_preStar_sim_iff (AnnStep H) (annToAOTPS H)
    (fun c => IsValidAnnStack H.order H.order c.2) (encAnnCfg H)
    (annStep_valid H) (encAnnCfg_inj H) (ann_step_fwd H) (ann_step_bwd H) target c hc

/-- Control-state backward-reachability equivalence
    `PreStar (annToAOTPS H) (ctrl in T) <-> AnnPreStar H (ctrl in T)`. -/
theorem ann_preStar_ctrl_iff {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P) (T : List P)
    (c : AnnConfig Gamma P) (hc : IsValidAnnStack H.order H.order c.2) :
    PreStar (annToAOTPS H) (fun c' => Membership.mem T c'.1) (encAnnCfg H c) <->
      AnnPreStar H (fun d => Membership.mem T d.1) c := by
  refine Iff.intro (fun hpre => ?_) (fun hann => ?_)
  . have hind := IndPreStar.rec (motive := fun c' _ =>
        forall d : AnnConfig Gamma P, IsValidAnnStack H.order H.order d.2 -> c' = encAnnCfg H d ->
          GenIndPreStar (AnnStep H) (fun e => Membership.mem T e.1) d)
      (fun hc0 d _ heq => GenIndPreStar.base (by rw [heq] at hc0; exact hc0))
      (fun {c0} {U'} hst _ ih d hd heq => by
        subst heq
        match ann_step_bwd H d U' hd hst with
        | Exists.intro U (And.intro hst1 hUeq) =>
            refine GenIndPreStar.step hst1 (fun u hu => ih (encAnnCfg H u)
              (by rw [hUeq]; exact List.mem_map_of_mem hu) u (annStep_valid H d U hd hst1 u hu) rfl))
      (preStar_iff_indPreStar.mp hpre)
    exact genPreStar_iff_ind.mpr (hind c hc rfl)
  . have hind := GenIndPreStar.rec (motive := fun d _ =>
        IsValidAnnStack H.order H.order d.2 ->
        IndPreStar (annToAOTPS H) (fun c' => Membership.mem T c'.1) (encAnnCfg H d))
      (fun hd _ => IndPreStar.base hd)
      (fun {d} {U} hst _ ih hd => by
        refine IndPreStar.step (ann_step_fwd H d U hd hst) (fun u' hu' => ?_)
        match List.mem_map.mp hu' with
        | Exists.intro u (And.intro hu heq) =>
            subst heq; exact ih u hu (annStep_valid H d U hd hst u hu))
      (genPreStar_iff_ind.mp hann)
    exact preStar_iff_indPreStar.mpr (hind hc)

/-! ### Control-State Automaton & `n-EXPTIME` / `(n-1)-EXPTIME` Complexity Theorems -/

/-- Helper: child state singletons `[Sum.inr start, ..., Sum.inr (start + len - 1)]`. -/
private def finOrderStates {P : Type} (n : Nat) :
    (start len : Nat) -> start + len <= n -> List (List (Sum P (Fin n)))
  | _, 0, _ => []
  | start, len + 1, hb =>
      [Sum.inr (Fin.mk start (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ len)) hb))] ::
      finOrderStates n (start + 1) len (by rw [Nat.add_assoc, Nat.add_comm 1 len]; exact hb)

private theorem finOrderStates_eq_range {P : Type} (n : Nat) :
    forall (len start : Nat) (hb : start + len <= n),
      finOrderStates (P := P) n start len hb =
        (List.range len).map (fun off =>
          if h : start + off < n then [(@Sum.inr P _) (Fin.mk (start + off) h)]
          else ([] : List (Sum P (Fin n))))
  | 0, _, _ => rfl
  | len + 1, start, hb => by
      dsimp only [finOrderStates]; rw [list_range_succ_front_enc, List.map_cons, List.map_map]
      have h0 : start + 0 < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ len)) hb
      have hhd :
          [(@Sum.inr P _) (Fin.mk start
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ len)) hb))] =
          (if h : start + 0 < n then [(@Sum.inr P _) (Fin.mk (start + 0) h)]
          else ([] : List (Sum P (Fin n)))) := by
        split
        . exact congrArg (fun x => [(@Sum.inr P _) x]) (Fin.ext (Nat.add_zero start).symm)
        . next hnot => exact absurd h0 hnot
      have htl := finOrderStates_eq_range (P := P) n len (start + 1)
        (by rw [Nat.add_assoc, Nat.add_comm 1 len]; exact hb)
      have hmap : (List.range len).map (fun off =>
            if h : start + 1 + off < n then [(@Sum.inr P _) (Fin.mk (start + 1 + off) h)]
            else ([] : List (Sum P (Fin n)))) =
          (List.range len).map (fun off =>
            if h : start + (off + 1) < n then [(@Sum.inr P _) (Fin.mk (start + (off + 1)) h)]
            else ([] : List (Sum P (Fin n)))) :=
        List.map_congr_left (fun off _ => by
          have heq : start + 1 + off = start + (off + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 off]
          split <;> split
          . exact congrArg (fun x => [(@Sum.inr P _) x]) (Fin.ext heq)
          . next h1 h2 => exact absurd (by rw [<- heq]; exact h1) h2
          . next h1 h2 => exact absurd (by rw [heq]; exact h2) h1
          . rfl)
      rw [hhd, htl, hmap]; rfl

private theorem finOrderStates_zero_eq_finPosList {P : Type} (n m : Nat) (hm : m <= n) :
    finOrderStates (P := P) n 0 m (by rw [Nat.zero_add]; exact hm) =
      (finPosList m).map (fun j => [(@Sum.inr P _) (Fin.mk j.1 (Nat.lt_of_lt_of_le j.isLt hm))]) := by
  rw [finOrderStates_eq_range, map_finPosList_eq_range_enc m _ (fun j =>
    if h : 0 + j < n then [(@Sum.inr P _) (Fin.mk (0 + j) h)]
    else ([] : List (Sum P (Fin n))))]
  intro j hj
  have hlt : 0 + j < n := Nat.lt_of_lt_of_le (by rw [Nat.zero_add]; exact hj) hm
  split
  . exact congrArg (fun x => [(@Sum.inr P _) x]) (Fin.ext (Nat.zero_add j).symm)
  . next hnot => exact absurd hlt hnot

/-- Initial alternating tree automaton accepting all valid order-`n` `AnnStack` trees in control states `T`. -/
def annCtrlAut {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P] (H : AnnHOPDS Gamma P) (T : List P) :
    AltTreeAutomaton (annToAOTPS H).sym (Sum P (Fin H.order)) where
  stateOrd := fun q => match q with | .inl _ => H.order | .inr k => k.1 + 1
  trans :=
    let n := H.order
    let hn := H.order_pos
    let nIdx : Fin n := Fin.mk (n - 1) (sub_one_lt_of_pos_le hn (Nat.le_refl n))
    T.map (fun p => { state := .inl p, sym := .bot nIdx, children := [] }) ++
    T.flatMap (fun p => FinAlpha.univ.flatMap (fun a => (finPosList n).map (fun m =>
      { state := .inl p, sym := .node a nIdx,
        children := [Sum.inr m] :: (finPosList n).map (fun j => [Sum.inr j]) }))) ++
    (finPosList n).map (fun k => { state := .inr k, sym := .bot k, children := [] }) ++
    FinAlpha.univ.flatMap (fun a => (finPosList n).flatMap (fun k => (finPosList n).map (fun m =>
      { state := .inr k, sym := .node a k,
        children := [Sum.inr m] :: (finPosList (k.1 + 1)).map (fun j =>
          [Sum.inr (Fin.mk j.1 (Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)))]) })))
  trans_arity := fun tr htr => by
    rcases List.mem_append.mp htr with h123 | h4
    . rcases List.mem_append.mp h123 with h12 | h3
      . rcases List.mem_append.mp h12 with h1 | h2
        . match List.mem_map.mp h1 with | Exists.intro _ (And.intro _ he) => subst he; rfl
        . match List.mem_flatMap.mp h2 with
          | Exists.intro _ (And.intro _ ha) =>
              match List.mem_flatMap.mp ha with
              | Exists.intro _ (And.intro _ hm) =>
                  match List.mem_map.mp hm with
                  | Exists.intro _ (And.intro _ he) =>
                      subst he; dsimp only [annToAOTPS, annOrdSym]
                      rw [List.length_cons, List.length_map, finPosList_length]
                      exact (pred_add_two_eq_add_one H.order_pos).symm
      . match List.mem_map.mp h3 with | Exists.intro _ (And.intro _ he) => subst he; rfl
    . match List.mem_flatMap.mp h4 with
      | Exists.intro _ (And.intro _ hk) =>
          match List.mem_flatMap.mp hk with
          | Exists.intro _ (And.intro _ hm) =>
              match List.mem_map.mp hm with
              | Exists.intro _ (And.intro _ he) =>
                  subst he; dsimp only [annToAOTPS, annOrdSym]
                  rw [List.length_cons, List.length_map, finPosList_length]
  trans_ordered := fun tr htr => by
    rcases List.mem_append.mp htr with h123 | h4
    . rcases List.mem_append.mp h123 with h12 | h3
      . rcases List.mem_append.mp h12 with h1 | h2
        . match List.mem_map.mp h1 with
          | Exists.intro _ (And.intro _ he) =>
              subst he; dsimp only [annToAOTPS, annOrdSym]; exact (Nat.sub_add_cancel H.order_pos).symm
        . match List.mem_flatMap.mp h2 with
          | Exists.intro _ (And.intro _ ha) =>
              match List.mem_flatMap.mp ha with
              | Exists.intro _ (And.intro _ hm) =>
                  match List.mem_map.mp hm with
                  | Exists.intro _ (And.intro _ he) =>
                      subst he; dsimp only [annToAOTPS, annOrdSym]; exact (Nat.sub_add_cancel H.order_pos).symm
      . match List.mem_map.mp h3 with | Exists.intro _ (And.intro _ he) => subst he; rfl
    . match List.mem_flatMap.mp h4 with
      | Exists.intro _ (And.intro _ hk) =>
          match List.mem_flatMap.mp hk with
          | Exists.intro _ (And.intro _ hm) =>
              match List.mem_map.mp hm with
              | Exists.intro _ (And.intro _ he) => subst he; rfl

/-- `annCtrlAut H T` satisfies `SaturationReady (annToAOTPS H) (annCtrlAut H T) Sum.inl T`. -/
theorem annCtrlAut_ready {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P] (H : AnnHOPDS Gamma P) (T : List P) :
    SaturationReady (annToAOTPS H) (annCtrlAut H T) Sum.inl T where
  embed_inj := fun h => Sum.inl.inj h
  no_incoming_to_P := fun tr htr cs hcs p hp => by
    rcases List.mem_append.mp htr with h123 | h4
    . rcases List.mem_append.mp h123 with h12 | h3
      . rcases List.mem_append.mp h12 with h1 | h2
        . match List.mem_map.mp h1 with | Exists.intro _ (And.intro _ he) => rw [<- he] at hcs; cases hcs
        . match List.mem_flatMap.mp h2 with
          | Exists.intro _ (And.intro _ ha) =>
              match List.mem_flatMap.mp ha with
              | Exists.intro _ (And.intro _ hm) =>
                  match List.mem_map.mp hm with
                  | Exists.intro _ (And.intro _ he) =>
                      rw [<- he] at hcs
                      cases List.mem_cons.mp hcs with
                      | inl hc => rw [hc] at hp; cases List.mem_singleton.mp hp
                      | inr htail =>
                          match List.mem_map.mp htail with
                          | Exists.intro _ (And.intro _ hcj) => rw [<- hcj] at hp; cases List.mem_singleton.mp hp
      . match List.mem_map.mp h3 with | Exists.intro _ (And.intro _ he) => rw [<- he] at hcs; cases hcs
    . match List.mem_flatMap.mp h4 with
      | Exists.intro _ (And.intro _ hk) =>
          match List.mem_flatMap.mp hk with
          | Exists.intro _ (And.intro _ hm) =>
              match List.mem_map.mp hm with
              | Exists.intro _ (And.intro _ he) =>
                  rw [<- he] at hcs
                  cases List.mem_cons.mp hcs with
                  | inl hc => rw [hc] at hp; cases List.mem_singleton.mp hp
                  | inr htail =>
                      match List.mem_map.mp htail with
                      | Exists.intro _ (And.intro _ hcj) => rw [<- hcj] at hp; cases List.mem_singleton.mp hp
  out_only_in_Ps := fun tr htr p hst => by
    rcases List.mem_append.mp htr with h123 | h4
    . rcases List.mem_append.mp h123 with h12 | h3
      . rcases List.mem_append.mp h12 with h1 | h2
        . match List.mem_map.mp h1 with
          | Exists.intro p' (And.intro hp' he) =>
              rw [<- he] at hst; injection hst with hpp; rw [<- hpp]; exact hp'
        . match List.mem_flatMap.mp h2 with
          | Exists.intro p' (And.intro hp' ha) =>
              match List.mem_flatMap.mp ha with
              | Exists.intro _ (And.intro _ hm) =>
                  match List.mem_map.mp hm with
                  | Exists.intro _ (And.intro _ he) =>
                      rw [<- he] at hst; injection hst with hpp; rw [<- hpp]; exact hp'
      . match List.mem_map.mp h3 with | Exists.intro _ (And.intro _ he) => rw [<- he] at hst; cases hst
    . match List.mem_flatMap.mp h4 with
      | Exists.intro _ (And.intro _ hk) =>
          match List.mem_flatMap.mp hk with
          | Exists.intro _ (And.intro _ hm) =>
              match List.mem_map.mp hm with
              | Exists.intro _ (And.intro _ he) => rw [<- he] at hst; cases hst
  rule_ord_match := fun rl hrl => by
    match List.mem_flatMap.mp hrl with
    | Exists.intro pr (And.intro _ hmem) =>
        have hroot := (annRulesForRule_props H.order H.order_pos pr.1 (H.rules_wf pr.1 pr.2) rl hmem).2.2.2.2.2
        dsimp only [annCtrlAut, RuleLHS.rootOrder, annToAOTPS, annOrdSym]
        rw [hroot]; exact (Nat.sub_add_cancel H.order_pos).symm

/-- Helper: `finOrderStates` preserves length. -/
private theorem finOrderStates_length {P : Type} (n : Nat) :
    forall (len start : Nat) (_hb : start + len <= n), (finOrderStates (P := P) n start len _hb).length = len
  | 0, _, _ => rfl
  | len + 1, start, _hb => congrArg Nat.succ (finOrderStates_length n len (start + 1) _)

mutual
  /-- Valid stacks `IsValidAnnStack n (k.1 + 1) s` have runs from `Sum.inr k` in `annCtrlAut H T`. -/
  private theorem annCtrlAut_inr_rt {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P]
      (H : AnnHOPDS Gamma P) (T : List P) :
      forall (s : AnnStack Gamma) (k : Fin H.order),
        IsValidAnnStack H.order (k.1 + 1) s ->
        Exists (fun rt : RunTree (Sum P (Fin H.order)) =>
          rt.root = [Sum.inr k] /\ ValidRunTree (annCtrlAut H T) rt (encAnnGTree H.order H.order_pos s).term)
    | .empty j, k, hs => by
        have hj : j = k.1 + 1 := hs.2
        subst hj
        have hbot : (encAnnGTree (Gamma := Gamma) H.order H.order_pos (.empty (k.1 + 1))).term =
            Term.app (.bot k) [] := by
          rw [encAnnGTree_empty H.order H.order_pos
            (And.intro (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_of_lt k.isLt))]
          exact congrArg (fun x => Term.app (AnnSym.bot x) []) (Fin.ext (Nat.add_sub_cancel k.1 1))
        have htr : Membership.mem (annCtrlAut H T).trans
            ({ state := Sum.inr k, sym := AnnSym.bot (Gamma := Gamma) k, children := [] } :
              ATATrans (AnnSym Gamma H.order) (Sum P (Fin H.order))) := by
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr (Exists.intro k (And.intro (mem_finPosList k) rfl))))
        refine Exists.intro (RunTree.node [Sum.inr k] []) (And.intro rfl ?_)
        rw [hbot]; refine (validRunTree_app_iff (annCtrlAut H T) [Sum.inr k] [] (.bot k) []).mpr
          (And.intro rfl (And.intro rfl (And.intro (setStep_singleton (annCtrlAut H T) htr) ListRel.nil)))
    | .node a ann subs, k, hs => by
        have hn := H.order_pos
        have hsLen : subs.length = k.1 + 1 := hs.2.1
        have hannOrd : ValidStackOrd H.order ann.ord := hs.2.2.1
        have hannVal : IsValidAnnStack H.order ann.ord ann := hs.2.2.2.1
        have hsubs : IsValidAnnSubs H.order 1 subs := hs.2.2.2.2
        let m : Fin H.order := Fin.mk (ann.ord - 1) (sub_one_lt_of_pos_le hannOrd.1 hannOrd.2)
        have hmEq : m.1 + 1 = ann.ord := Nat.sub_add_cancel hannOrd.1
        match annCtrlAut_inr_rt H T ann m (by rw [hmEq]; exact hannVal) with
        | Exists.intro rAnn (And.intro hrAnnRoot hrAnnVal) =>
            have hbound : 0 + subs.length <= H.order := by
              rw [Nat.zero_add, hsLen]; exact Nat.succ_le_of_lt k.isLt
            match annCtrlAut_subs_rt H T subs 0 hbound hsubs with
            | Exists.intro rs (And.intro hrsRoot hrsVal) =>
                have hlenRs : rs.length = subs.length := by
                  have h1 := congrArg List.length hrsRoot
                  rw [List.length_map, finOrderStates_length] at h1; exact h1
                have hchildEq : (rAnn :: rs).map RunTree.root =
                    [Sum.inr m] :: (finPosList (k.1 + 1)).map (fun j =>
                      [Sum.inr (Fin.mk j.1 (Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)))]) := by
                  rw [List.map_cons, hrAnnRoot, hrsRoot]
                  have hzero := finOrderStates_zero_eq_finPosList (P := P) H.order (k.1 + 1)
                    (Nat.succ_le_of_lt k.isLt)
                  have hfin : finOrderStates (P := P) H.order 0 subs.length hbound =
                      finOrderStates (P := P) H.order 0 (k.1 + 1)
                        (by rw [Nat.zero_add]; exact Nat.succ_le_of_lt k.isLt) := by
                    have hcongr : forall (l1 l2 : Nat) (hl : l1 = l2) (hb1 : 0 + l1 <= H.order)
                        (hb2 : 0 + l2 <= H.order),
                        finOrderStates (P := P) H.order 0 l1 hb1 = finOrderStates (P := P) H.order 0 l2 hb2 :=
                      fun _ _ hl _ _ => by subst hl; rfl
                    exact hcongr subs.length (k.1 + 1) hsLen _ _
                  rw [hfin, hzero]
                let tr : ATATrans (AnnSym Gamma H.order) (Sum P (Fin H.order)) :=
                  { state := Sum.inr k, sym := .node a k,
                    children := [Sum.inr m] :: (finPosList (k.1 + 1)).map (fun j =>
                      [Sum.inr (Fin.mk j.1 (Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)))]) }
                have htr : Membership.mem (annCtrlAut H T).trans tr := by
                  refine List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a)
                    (List.mem_flatMap.mpr (Exists.intro k (And.intro (mem_finPosList k)
                      (List.mem_map.mpr (Exists.intro m (And.intro (mem_finPosList m) rfl)))))))))
                refine Exists.intro (RunTree.node [Sum.inr k] (rAnn :: rs)) (And.intro rfl ?_)
                rw [encAnnGTree_node_at H.order hn (And.intro (Nat.succ_le_succ (Nat.zero_le k.1))
                  (Nat.succ_le_of_lt k.isLt)) hsLen]
                have hfinK : Fin.mk (k.1 + 1 - 1) (sub_one_lt_of_pos_le (Nat.succ_le_succ (Nat.zero_le k.1))
                    (Nat.succ_le_of_lt k.isLt)) = k := Fin.ext (Nat.add_sub_cancel k.1 1)
                rw [hfinK]
                refine (validRunTree_app_iff (annCtrlAut H T) [Sum.inr k] (rAnn :: rs) (.node a k) _).mpr ?_
                have hstep : SetStep (annCtrlAut H T) [Sum.inr k] (.node a k) ((rAnn :: rs).map RunTree.root) := by
                  rw [hchildEq]; exact setStep_singleton (annCtrlAut H T) htr
                refine And.intro ?_ (And.intro ?_ (And.intro hstep (ListRel.cons hrAnnVal hrsVal)))
                . rw [List.length_cons, List.length_map, List.length_map, hsLen]
                  dsimp only [annToAOTPS, annOrdSym]
                . rw [List.length_cons, List.length_cons, List.length_map, List.length_map, hlenRs]

  private theorem annCtrlAut_subs_rt {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P]
      (H : AnnHOPDS Gamma P) (T : List P) :
      forall (subs : List (AnnStack Gamma)) (start : Nat) (hb : start + subs.length <= H.order),
        IsValidAnnSubs H.order (start + 1) subs ->
        Exists (fun rs : List (RunTree (Sum P (Fin H.order))) =>
          rs.map RunTree.root = finOrderStates H.order start subs.length hb /\
          ListRel (ValidRunTree (annCtrlAut H T)) rs
            ((subs.map (encAnnGTree H.order H.order_pos)).map GTree.term))
    | [], _, _, _ => Exists.intro [] (And.intro rfl ListRel.nil)
    | u :: us, start, hb, hus => by
        have hlt : start < H.order :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ us.length)) hb
        let k : Fin H.order := Fin.mk start hlt
        match annCtrlAut_inr_rt H T u k hus.1 with
        | Exists.intro ru (And.intro hruRoot hruVal) =>
            have hsub : start + 1 + us.length <= H.order := by
              rw [Nat.add_assoc, Nat.add_comm 1 us.length]; exact hb
            match annCtrlAut_subs_rt H T us (start + 1) hsub hus.2 with
            | Exists.intro rus (And.intro hrusRoot hrusVal) =>
                refine Exists.intro (ru :: rus) (And.intro ?_ (ListRel.cons hruVal hrusVal))
                rw [List.map_cons, hruRoot, hrusRoot]; rfl
end

/-- Exact acceptance characterization of `annCtrlAut H T` on encoded valid stacks. -/
theorem annCtrlAut_lang_enc_iff {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P]
    (H : AnnHOPDS Gamma P) (T : List P) (p : P) (s : AnnStack Gamma)
    (hs : IsValidAnnStack H.order H.order s) :
    LangState (annCtrlAut H T) [Sum.inl p] (encAnnGTree H.order H.order_pos s) <-> Membership.mem T p := by
  have hn := H.order_pos
  let nIdx : Fin H.order := Fin.mk (H.order - 1) (sub_one_lt_of_pos_le hn (Nat.le_refl H.order))
  refine Iff.intro (fun hlang => ?_) (fun hpT => ?_)
  . match hlang with
    | Exists.intro rt (And.intro hroot hval) =>
        match GTree.cases_app (encAnnGTree H.order hn s) with
        | Exists.intro sym (Exists.intro ts (Exists.intro _ htEq)) =>
            cases rt with
            | leaf _ => rw [htEq] at hval; cases hval
            | node S rs =>
                rw [htEq] at hval
                match (validRunTree_app_iff (annCtrlAut H T) S rs _ _).mp hval with
                | And.intro _ (And.intro _ (And.intro
                    (And.intro _ (Exists.intro chosen (And.intro hrel _))) _)) =>
                    have hpS : Membership.mem S (Sum.inl p) := by
                      dsimp only [RunTree.root] at hroot; rw [hroot]; exact List.mem_cons_self
                    match listRel_mem_left hrel hpS with
                    | Exists.intro tr (And.intro _ (And.intro htrIn (And.intro htrSt _))) =>
                        exact (annCtrlAut_ready H T).out_only_in_Ps tr htrIn p htrSt
  . cases s with
    | empty j =>
        have hj : j = H.order := hs.2
        subst hj
        have htr : Membership.mem (annCtrlAut H T).trans
            ({ state := Sum.inl p, sym := AnnSym.bot (Gamma := Gamma) nIdx, children := [] } :
              ATATrans (AnnSym Gamma H.order) (Sum P (Fin H.order))) := by
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr (Exists.intro p (And.intro hpT rfl)))))
        refine Exists.intro (RunTree.node [Sum.inl p] []) (And.intro rfl ?_)
        rw [encAnnGTree_empty H.order hn hs.1]
        exact (validRunTree_app_iff (annCtrlAut H T) [Sum.inl p] [] (.bot nIdx) []).mpr
          (And.intro rfl (And.intro rfl (And.intro (setStep_singleton (annCtrlAut H T) htr) ListRel.nil)))
    | node a ann subs =>
        have hsLen : subs.length = H.order := hs.2.1
        have hannOrd : ValidStackOrd H.order ann.ord := hs.2.2.1
        have hannVal : IsValidAnnStack H.order ann.ord ann := hs.2.2.2.1
        have hsubs : IsValidAnnSubs H.order 1 subs := hs.2.2.2.2
        let m : Fin H.order := Fin.mk (ann.ord - 1) (sub_one_lt_of_pos_le hannOrd.1 hannOrd.2)
        have hmEq : m.1 + 1 = ann.ord := Nat.sub_add_cancel hannOrd.1
        match annCtrlAut_inr_rt H T ann m (by rw [hmEq]; exact hannVal) with
        | Exists.intro rAnn (And.intro hrAnnRoot hrAnnVal) =>
            have hbound : 0 + subs.length <= H.order := by
              rw [Nat.zero_add, hsLen]; exact Nat.le_refl H.order
            match annCtrlAut_subs_rt H T subs 0 hbound hsubs with
            | Exists.intro rs (And.intro hrsRoot hrsVal) =>
                have hlenRs : rs.length = subs.length := by
                  have h1 := congrArg List.length hrsRoot
                  rw [List.length_map, finOrderStates_length] at h1; exact h1
                have hchildEq : (rAnn :: rs).map RunTree.root =
                    [Sum.inr m] :: (finPosList H.order).map (fun j => [Sum.inr j]) := by
                  rw [List.map_cons, hrAnnRoot, hrsRoot]
                  have hzero := finOrderStates_zero_eq_finPosList (P := P) H.order H.order (Nat.le_refl H.order)
                  have hfin : finOrderStates (P := P) H.order 0 subs.length hbound =
                      finOrderStates (P := P) H.order 0 H.order
                        (by rw [Nat.zero_add]; exact Nat.le_refl H.order) := by
                    have hcongr : forall (l1 l2 : Nat) (hl : l1 = l2) (hb1 : 0 + l1 <= H.order)
                        (hb2 : 0 + l2 <= H.order),
                        finOrderStates (P := P) H.order 0 l1 hb1 = finOrderStates (P := P) H.order 0 l2 hb2 :=
                      fun _ _ hl _ _ => by subst hl; rfl
                    exact hcongr subs.length H.order hsLen _ _
                  rw [hfin, hzero]
                let tr : ATATrans (AnnSym Gamma H.order) (Sum P (Fin H.order)) :=
                  { state := Sum.inl p, sym := .node a nIdx,
                    children := [Sum.inr m] :: (finPosList H.order).map (fun j => [Sum.inr j]) }
                have htr : Membership.mem (annCtrlAut H T).trans tr := by
                  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                    (List.mem_flatMap.mpr (Exists.intro p (And.intro hpT
                      (List.mem_flatMap.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a)
                        (List.mem_map.mpr (Exists.intro m (And.intro (mem_finPosList m) rfl)))))))))))
                refine Exists.intro (RunTree.node [Sum.inl p] (rAnn :: rs)) (And.intro rfl ?_)
                rw [encAnnGTree_node_at H.order hn (And.intro hn (Nat.le_refl H.order)) hsLen]
                refine (validRunTree_app_iff (annCtrlAut H T) [Sum.inl p] (rAnn :: rs) (.node a nIdx) _).mpr ?_
                have hstep :
                    SetStep (annCtrlAut H T) [Sum.inl p] (.node a nIdx) ((rAnn :: rs).map RunTree.root) := by
                  rw [hchildEq]; exact setStep_singleton (annCtrlAut H T) htr
                refine And.intro ?_ (And.intro ?_ (And.intro hstep (ListRel.cons hrAnnVal hrsVal)))
                . rw [List.length_cons, List.length_map, List.length_map, hsLen]
                  dsimp only [annToAOTPS, annOrdSym]
                  exact (pred_add_two_eq_add_one hn).symm
                . rw [List.length_cons, List.length_cons, List.length_map, List.length_map, hlenRs]

private theorem foldl_max_le {alpha : Type} (n : Nat) (f : alpha -> Nat) :
    forall (acc : Nat) (xs : List alpha),
      acc <= n -> (forall x : alpha, Membership.mem xs x -> f x <= n) ->
      List.foldl (fun a x => Nat.max a (f x)) acc xs <= n
  | acc, [], hacc, _ => hacc
  | acc, x :: xs, hacc, hxs => by
      dsimp only [List.foldl]
      refine foldl_max_le n f (Nat.max acc (f x)) xs
        (Nat.max_le.mpr (And.intro hacc (hxs x List.mem_cons_self)))
        (fun y hy => hxs y (List.mem_cons_of_mem x hy))

private theorem ann_satMaxOrd_eq {Gamma P : Type} [FinAlpha Gamma] [FinAlpha P] [DecidableEq P]
    (H : AnnHOPDS Gamma P) (T : List P) :
    satMaxOrd (annToAOTPS H) (annCtrlAut H T) = H.order := by
  dsimp only [satMaxOrd, annToAOTPS]
  refine Nat.max_eq_left
    (foldl_max_le H.order (annCtrlAut H T).stateOrd 0
      (FinAlpha.univ : List (Sum P (Fin H.order))) (Nat.zero_le _) (fun q _ => ?_))
  cases q with
  | inl _ => exact Nat.le_refl H.order
  | inr k => exact Nat.succ_le_of_lt k.isLt

private theorem ann_orderPositive {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P]
    (H : AnnHOPDS Gamma P) (T : List P) :
    OrderPositive (annToAOTPS H) (annCtrlAut H T) :=
  And.intro (annToAOTPS_sym_pos H) (fun q => by
    cases q with
    | inl _ => exact H.order_pos
    | inr k => exact Nat.succ_le_succ (Nat.zero_le _))

private theorem indPreStar_mono {Sigma P : Type} {sys : AOTPS Sigma P}
    {tgt1 tgt2 : AOTPSConfig sys.sym P -> Prop} (hsub : forall c, tgt1 c -> tgt2 c)
    {c : AOTPSConfig sys.sym P} (h : IndPreStar sys tgt1 c) : IndPreStar sys tgt2 c :=
  IndPreStar.rec (motive := fun x _ => IndPreStar sys tgt2 x)
    (fun hc => IndPreStar.base (hsub _ hc))
    (fun hst _ ih => IndPreStar.step hst ih) h

/-- Theorem 3 (`n-EXPTIME` saturation for alternating order-`n` `AnnHOPDS`, `Section 4.2`). -/
theorem ann_n_exptime_thm3 {Gamma P : Type} [FinAlpha Gamma] [FinAlpha P] [DecidableEq Gamma] [DecidableEq P]
    (H : AnnHOPDS Gamma P) (T : List P) :
    let sys := annToAOTPS H
    let A := annCtrlAut H T
    let B := satAutB sys A Sum.inl (annCtrlAut_ready H T).rule_ord_match
    (forall (p : P) (s : AnnStack Gamma), IsValidAnnStack H.order H.order s ->
      (LangState B [origSat sys A (Sum.inl p)] (encAnnGTree H.order H.order_pos s) <->
        AnnPreStar H (fun c => Membership.mem T c.1) (p, s))) /\
    (satStateAllList sys A).length <= nexp (H.order - 1) (thm3Seed sys A) + 1 /\
    B.trans.length <= (satAut0 sys A).trans.length +
      nexp H.order (thm3Seed sys A + (FinAlpha.univ : List (AnnSym Gamma H.order)).length + maxSymbolRank sys + 4) := by
  intro sys A B
  have hmax := ann_satMaxOrd_eq H T
  have hpos := ann_orderPositive H T
  have hn : 1 <= satMaxOrd sys A := by rw [hmax]; exact H.order_pos
  have hs := thm3_satState_tower_bound sys A hpos hn
  have ht := thm3_satAutB_trans_tower_bound sys A Sum.inl (annCtrlAut_ready H T).rule_ord_match hpos hn
  rw [hmax] at hs ht
  refine And.intro (fun p s hsVal => ?_) (And.intro hs ht)
  have hsat := lem2_saturation_correct (annCtrlAut_ready H T) p (encAnnGTree H.order H.order_pos s)
  refine hsat.trans (Iff.intro (fun hpre => ?_) (fun hann => ?_))
  . have hctrl : PreStar sys (fun c' => Membership.mem T c'.1) (encAnnCfg H (p, s)) :=
      preStar_iff_indPreStar.mpr (indPreStar_mono (fun _ hc => hc.1) (preStar_iff_indPreStar.mp hpre))
    exact (ann_preStar_ctrl_iff H T (p, s) hsVal).mp hctrl
  . have hpre := (ann_preStar_iff H (fun c => Membership.mem T c.1) (p, s) hsVal).mpr hann
    refine preStar_iff_indPreStar.mpr (indPreStar_mono (fun _ hc => ?_) (preStar_iff_indPreStar.mp hpre))
    match hc with
    | Exists.intro d (And.intro hdVal (And.intro hceq hdT)) =>
        subst hceq; exact And.intro hdT ((annCtrlAut_lang_enc_iff H T d.1 d.2 hdVal).mpr hdT)

/-- Theorem 4 (`(n - 1)-EXPTIME` saturation for non-deterministic order-`n` `AnnHOPDS` with `n >= 2`). -/
theorem ann_nondet_n_minus_1_exptime_thm4 {Gamma P : Type} [FinAlpha Gamma] [FinAlpha P]
    [DecidableEq Gamma] [DecidableEq P]
    (H : AnnHOPDS Gamma P) (hn2 : 2 <= H.order) (hnd : H.IsNonDet) (T : List P) :
    let sys := annToAOTPS H
    let sSys := splitPosSys sys (annToAOTPS_sym_pos H) (annToAOTPS_var_pos H)
    let cAut := ctrlAut sys (annToAOTPS_sym_pos H) T
    let hordM : forall rl, Membership.mem sSys.rules rl ->
        cAut.stateOrd rl.src = rl.lhs.rootOrder sSys.sym := by
      intro rl hrl; match List.mem_map.mp hrl with
      | Exists.intro pr (And.intro _ heq) =>
          subst heq; dsimp only [splitPosRule, ctrlAut]
          exact Nat.sub_add_cancel (annToAOTPS_sym_pos H pr.1.lhs.rootSym)
    let activeTrans := listDedup (((satAutB sSys cAut (fun x => x) hordM).trans.filter
      (fun tr => isNonPatHead tr.state.1)).map (fun tr =>
        ({ state := tr.state.1
           sym := tr.sym
           children := tr.children.map (fun cs => (q2CanonUniv sSys cAut).filter
             (fun r => (cs.map Subtype.val).contains r)) } :
          ATATrans (AnnSym Gamma H.order) (RawSatState (AnnSym Gamma H.order)
            (SplitPosP P H.order) (SplitPosP P H.order)))))
    (forall (p : P) (s : AnnStack Gamma), IsValidAnnStack H.order H.order s ->
      (LangState (satAutB sSys cAut (fun x => x) hordM)
        [origSat sSys cAut (p, Fin.mk (H.order - 1) (sub_one_lt_of_pos_le H.order_pos (Nat.le_refl H.order)))]
        (encAnnGTree H.order H.order_pos s) <->
      AnnPreStar H (fun c => Membership.mem T c.1) (p, s))) /\
    (q2CanonUniv sSys cAut).length <= nexp (H.order - 2) (thm15Seed sSys cAut) + 1 /\
    activeTrans.length <=
      nexp (H.order - 1)
        (thm15Seed sSys cAut + (FinAlpha.univ : List (AnnSym Gamma H.order)).length + maxSymbolRank sSys + 4) := by
  intro sys sSys cAut hordM activeTrans
  have hthm4 := thm4_control_state_reachability_n_minus_1_exp sys (annToAOTPS_sym_pos H) (annToAOTPS_var_pos H)
    hn2 (annToAOTPS_isFlat H) (annToAOTPS_isNonDet H hnd) T
  refine And.intro ?_ (And.intro hthm4.2.1 hthm4.2.2)
  intro p s hsVal
  have h1 := hthm4.1 p (encAnnGTree H.order H.order_pos s)
  have htOrd : (encAnnGTree H.order H.order_pos s).order = H.order :=
    encAnnGTree_order H.order_pos hsVal
  have hfin : (Fin.mk ((encAnnGTree H.order H.order_pos s).order - 1)
      (sub_one_lt_of_pos_le (by rw [htOrd]; exact H.order_pos)
        (by rw [htOrd]; exact Nat.le_refl H.order)) : Fin sys.orderBound) =
      Fin.mk (H.order - 1) (sub_one_lt_of_pos_le H.order_pos (Nat.le_refl H.order)) :=
    Fin.ext (congrArg (fun x => x - 1) htOrd)
  have horig : origSat sSys cAut (p, Fin.mk ((encAnnGTree H.order H.order_pos s).order - 1)
      (sub_one_lt_of_pos_le (by rw [htOrd]; exact H.order_pos)
        (by rw [htOrd]; exact Nat.le_refl H.order))) =
      origSat sSys cAut (p, Fin.mk (H.order - 1) (sub_one_lt_of_pos_le H.order_pos (Nat.le_refl H.order))) :=
    congrArg (fun idx : Fin sys.orderBound => origSat sSys cAut (p, idx)) hfin
  have hl : LangState (satAutB sSys cAut (fun x => x) hordM)
      [origSat sSys cAut (p, Fin.mk (H.order - 1) (sub_one_lt_of_pos_le H.order_pos (Nat.le_refl H.order)))]
      (encAnnGTree H.order H.order_pos s) <->
      PreStar sys (fun c => Membership.mem T c.1) (encAnnCfg H (p, s)) := by
    rw [<- horig]; dsimp only at h1; exact h1
  exact hl.trans (ann_preStar_ctrl_iff H T (p, s) hsVal)

end PNP.ClementePSW15
