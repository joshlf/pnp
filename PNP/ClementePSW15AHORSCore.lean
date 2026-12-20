/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15LocFreeCore

/-!
# Alternating Higher-Order Recursion Schemes Compilation (Clemente et al. 2015, App. E Step 3)

Self-contained pure Lean 4 formalization of the order-`n` alternating higher-order recursion
scheme (`AHORS`) syntax, simple type hierarchy, rewriting semantics, and compilation `aotpsToAHORS`
with well-formedness (`baseHORSRule_wf`, `waitHORSRule_wf`) from:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Appendix E Step 3.

## Contents

1. **Simple Types, Extended Letters, and Tuple Type Hierarchy (`STy`, `ExtLetter`, `psiTyList`):**
   - Simple types `STy` with type level `STy.level`, extended letters `(a, o)`, index-tracked
     triples `SigmaBar`, and well-founded `psiTyList lf k` bounded in level by `n - k <= n - 1`.
2. **Applicative Terms, Simple Typing, and AHORS Semantics (`AppTerm`, `AHORS`, `HORSPreStar`):**
   - Flat curried applicative terms `appL`, structural head/arg inversion `appL_atom_inj`,
     simple typing `AppTermHasType`, single-state alternating disjunction/conjunction constants
     `HORSConst`, and backward reachability `HORSPreStar` anchored on `Huet80.RedStar`.
3. **AHORS Compilation and Typing Preservation (`aotpsToAHORS`, `baseHORSRule_wf`, `waitHORSRule_wf`):**
   - Tree/term encodings `encHORS`, `encTermBasic`/`encTermWait`, rule compilation, substitution
     preservation (`substApp_encTerm`), and full typing soundness (`aotpsToAHORS`).
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Simple Types, Extended Letters, and Type Hierarchy -/

/-- Simple types over a single base type `0`. -/
inductive STy : Type where
  -- Ground base type `0`.
  | base : STy
  -- Function arrow `a -> b`.
  | arr : STy -> STy -> STy
  deriving DecidableEq, Repr

/-- Type level (`level 0 = 0`, `level (a -> b) = max (level a + 1) (level b)`). -/
def STy.level : STy -> Nat
  | .base => 0
  | .arr a b => Nat.max (a.level + 1) b.level

/-- Curried argument arity of a simple type (`arity (a1 -> ... -> ak -> 0) = k`). -/
def STy.arity : STy -> Nat
  | .base => 0
  | .arr _ b => 1 + b.arity

/-- List of top-level argument types of a curried simple type. -/
def STy.argTys : STy -> List STy
  | .base => []
  | .arr a b => a :: b.argTys

/-- `STy.argTys` has length equal to `STy.arity`. -/
theorem STy.argTys_length : forall t : STy, t.argTys.length = t.arity
  | .base => rfl
  | .arr _ b => by
      dsimp only [STy.argTys, STy.arity]
      rw [List.length_cons, STy.argTys_length b, Nat.add_comm]

/-- Curried arrow type `a1 -> ... -> ak -> tgt`. -/
def STy.arrList (args : List STy) (tgt : STy) : STy :=
  args.foldr STy.arr tgt

/-- Equation lemma for `STy.arrList [] tgt`. -/
theorem STy.arrList_nil (tgt : STy) : STy.arrList [] tgt = tgt := rfl

/-- Equation lemma for `STy.arrList (a :: args) tgt`. -/
theorem STy.arrList_cons (a : STy) (args : List STy) (tgt : STy) :
    STy.arrList (a :: args) tgt = STy.arr a (STy.arrList args tgt) := rfl

/-- Appending curried argument lists distributes through `STy.arrList`. -/
theorem STy.arrList_append (xs ys : List STy) (tgt : STy) :
    STy.arrList (xs ++ ys) tgt = STy.arrList xs (STy.arrList ys tgt) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, STy.arrList_cons, ih]

/-- Level upper bound for `STy.arrList args tgt`. -/
theorem STy.arrList_level {m : Nat} :
    forall (args : List STy) (tgt : STy),
      (forall a, Membership.mem args a -> a.level + 1 <= m) ->
      tgt.level <= m -> (STy.arrList args tgt).level <= m
  | [], _, _, ht => ht
  | a :: args, tgt, hargs, ht => by
      dsimp only [STy.arrList, List.foldr, STy.level]
      exact Nat.max_le.mpr (And.intro (hargs a (List.mem_cons_self ..))
        (STy.arrList_level args tgt (fun b hb => hargs b (List.mem_cons_of_mem a hb)) ht))

/-- Extended letter `(a, o)` pairing a symbol `a` with child order list `o` (`App. E Step 3`). -/
structure ExtLetter (Sigma : Type) : Type where
  -- Underlying alphabet symbol `a`.
  sym : Sigma
  -- Child tree orders `[o(0), ..., o(rank a - 1)]`.
  childOrds : List Nat
  deriving DecidableEq

/-- Extended letter parent-position triple `((b, o'), iHat)` in `SigmaBar_k` (`App. E Step 3`). -/
structure SigmaBar (Sigma : Type) : Type where
  -- Parent extended letter `(b, o')`.
  ext : ExtLetter Sigma
  -- Position `iHat` of the child of order `k` under `b`.
  iHat : Nat
  deriving DecidableEq

/-- Validity predicate for an extended letter relative to a location-free AOTPS `lf`. -/
def ExtLetter.IsValid {Sigma : Type} (lf : LocFreeAOTPS Sigma) (e : ExtLetter Sigma) : Prop :=
  e.childOrds.length = lf.sym.rank e.sym /\
  forall o : Nat, Membership.mem e.childOrds o -> 1 <= o /\ o <= lf.orderBound

/-- Helper: `orderRange minOrd maxOrd` is duplicate-free. -/
private theorem nodup_orderRange (minOrd maxOrd : Nat) : (orderRange minOrd maxOrd).Nodup := by
  unfold orderRange
  have hinj : forall a b : Nat, a + minOrd = b + minOrd -> a = b := fun _ _ h => Nat.add_right_cancel h
  have hgen : forall xs : List Nat, xs.Nodup -> (xs.map (fun k => k + minOrd)).Nodup := by
    intro xs; induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons x xs' ih =>
        intro hnd; have hc := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (ih hc.2))
        match List.mem_map.mp hm with
        | Exists.intro y (And.intro hy heq) => rw [hinj y x heq] at hy; exact hc.1 hy
  exact hgen _ List.nodup_range

/-- `List.map` preserves `Nodup` under an injective function. -/
theorem nodup_map_of_inj {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall x y, f x = f y -> x = y) :
    forall {xs : List alpha}, xs.Nodup -> (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have hc := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (nodup_map_of_inj hinj hc.2))
      match List.mem_map.mp hm with
      | Exists.intro y (And.intro hy heq) => rw [hinj y x heq] at hy; exact hc.1 hy

/-- Finite duplicate-free enumeration of all valid extended letters for `lf`. -/
def allExtLetters {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) : List (ExtLetter Sigma) :=
  (FinAlpha.univ : List Sigma).flatMap (fun a =>
    (listProd (List.replicate (lf.sym.rank a) (orderRange 1 lf.orderBound))).map
      (fun os => { sym := a, childOrds := os }))

/-- Exact membership characterization of `allExtLetters lf`. -/
theorem mem_allExtLetters_iff {Sigma : Type} [FinAlpha Sigma]
    (lf : LocFreeAOTPS Sigma) (e : ExtLetter Sigma) :
    Membership.mem (allExtLetters lf) e <-> e.IsValid lf := by
  unfold allExtLetters ExtLetter.IsValid; rw [List.mem_flatMap]; constructor
  . intro h; match h with
    | Exists.intro a (And.intro _ hm) =>
        match List.mem_map.mp hm with
        | Exists.intro os (And.intro hos heq) =>
            subst heq; have hrel := (mem_listProd_iff _ _).mp hos
            refine And.intro ((ListRel.length_eq hrel).symm.trans (List.length_replicate ..))
              (fun o ho => ?_)
            match listRel_mem_right hrel ho with
            | Exists.intro rng (And.intro hrng hmem) =>
                rw [(List.mem_replicate.mp hrng).2] at hmem
                exact (mem_orderRange_iff 1 lf.orderBound o).mp hmem
  . intro h
    refine Exists.intro e.sym (And.intro (FinAlpha.mem_univ e.sym)
      (List.mem_map.mpr (Exists.intro e.childOrds (And.intro ?_ rfl))))
    rw [mem_listProd_iff]
    have hgen : forall (k : Nat) (os : List Nat),
        os.length = k -> (forall o, Membership.mem os o -> 1 <= o /\ o <= lf.orderBound) ->
        ListRel Membership.mem (List.replicate k (orderRange 1 lf.orderBound)) os := by
      intro k; induction k with
      | zero => intro os hl _; cases os with | nil => exact ListRel.nil | cons _ _ => cases hl
      | succ k ih =>
          intro os hl ho; cases os with
          | nil => cases hl
          | cons o os' =>
              refine ListRel.cons ((mem_orderRange_iff 1 lf.orderBound o).mpr (ho o (List.mem_cons_self ..)))
                (ih os' (Nat.succ.inj hl) (fun o' ho' => ho o' (List.mem_cons_of_mem o ho')))
    exact hgen (lf.sym.rank e.sym) e.childOrds h.1 h.2

/-- `allExtLetters lf` is duplicate-free. -/
theorem nodup_allExtLetters {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) :
    (allExtLetters lf).Nodup := by
  unfold allExtLetters
  have hgen : forall (as : List Sigma), as.Nodup ->
      (as.flatMap (fun a =>
        (listProd (List.replicate (lf.sym.rank a) (orderRange 1 lf.orderBound))).map
          (fun os => ({ sym := a, childOrds := os } : ExtLetter Sigma)))).Nodup := by
    intro as; induction as with
    | nil => intro _; exact List.nodup_nil
    | cons a as' ih =>
        intro hnd; have hc := List.nodup_cons.mp hnd; rw [List.flatMap_cons]
        have hndA : ((listProd (List.replicate (lf.sym.rank a) (orderRange 1 lf.orderBound))).map
            (fun os => ({ sym := a, childOrds := os } : ExtLetter Sigma))).Nodup := by
          refine nodup_map_of_inj (fun _ _ h => congrArg ExtLetter.childOrds h)
            (nodup_listProd (fun _ h => by
              rw [(List.mem_replicate.mp h).2]; exact nodup_orderRange 1 lf.orderBound))
        refine List.nodup_append.mpr (And.intro hndA (And.intro (ih hc.2) ?_))
        intro e1 h1 e2 h2 heq; subst heq
        match List.mem_map.mp h1, List.mem_flatMap.mp h2 with
        | Exists.intro _ (And.intro _ he1), Exists.intro a' (And.intro ha' hm') =>
            match List.mem_map.mp hm' with
            | Exists.intro _ (And.intro _ he2) =>
                have haEq : a = a' := congrArg ExtLetter.sym (he1.trans he2.symm)
                subst haEq; exact hc.1 ha'
  exact hgen FinAlpha.univ FinAlpha.nodup_univ

/-- Finite duplicate-free enumeration of `SigmaBar_k`: triples `((b, o'), iHat)` with `o'[iHat] = k`. -/
def sigmaBar {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) (k : Nat) :
    List (SigmaBar Sigma) :=
  (allExtLetters lf).flatMap (fun e =>
    ((listWithIdx 0 e.childOrds).filter (fun pr => pr.2 == k)).map
      (fun pr => { ext := e, iHat := pr.1 }))

/-- Exact membership characterization of `sigmaBar lf k`. -/
theorem mem_sigmaBar_iff {Sigma : Type} [FinAlpha Sigma]
    (lf : LocFreeAOTPS Sigma) (k : Nat) (sb : SigmaBar Sigma) :
    Membership.mem (sigmaBar lf k) sb <->
    sb.ext.IsValid lf /\
    Exists (fun hi : sb.iHat < sb.ext.childOrds.length => sb.ext.childOrds[sb.iHat]'hi = k) := by
  unfold sigmaBar; rw [List.mem_flatMap]; constructor
  . intro h; match h with
    | Exists.intro e (And.intro he hm) =>
        match List.mem_map.mp hm with
        | Exists.intro pr (And.intro hpr hsb) =>
            subst hsb; rw [List.mem_filter] at hpr
            match (mem_listWithIdx_iff 0 e.childOrds pr.1 pr.2).mp hpr.1 with
            | Exists.intro i (Exists.intro hi (And.intro hpi hget)) =>
                simp only [Nat.zero_add] at hpi; subst hpi
                exact And.intro ((mem_allExtLetters_iff lf e).mp he)
                  (Exists.intro hi (hget.trans (beq_iff_eq.mp hpr.2)))
  . intro h; match h with
    | And.intro hval (Exists.intro hi hget) =>
        refine Exists.intro sb.ext (And.intro ((mem_allExtLetters_iff lf sb.ext).mpr hval)
          (List.mem_map.mpr (Exists.intro (sb.iHat, k) (And.intro ?_ rfl))))
        rw [List.mem_filter]; refine And.intro ((mem_listWithIdx_iff 0 sb.ext.childOrds sb.iHat k).mpr
          (Exists.intro sb.iHat (Exists.intro hi (And.intro (Nat.zero_add _).symm hget)))) (beq_iff_eq.mpr rfl)

/-- Helper: `listWithIdx off xs` has pairwise distinct first coordinates. -/
private theorem nodup_listWithIdx {alpha : Type} :
    forall (off : Nat) (xs : List alpha),
      (listWithIdx off xs).Nodup /\
      forall pr, Membership.mem (listWithIdx off xs) pr -> off <= pr.1
  | _, [] => And.intro List.nodup_nil (fun _ h => by cases h)
  | off, _ :: xs => by
      have ih := nodup_listWithIdx (off + 1) xs
      refine And.intro (List.nodup_cons.mpr (And.intro (fun hm => ?_) ih.1)) (fun pr hpr => ?_)
      . exact Nat.not_lt_of_le (ih.2 (off, _) hm) (Nat.lt_succ_self off)
      . cases List.mem_cons.mp hpr with
        | inl heq => subst heq; exact Nat.le_refl off
        | inr htl => exact Nat.le_trans (Nat.le_succ off) (ih.2 pr htl)

/-- Helper: if two pairs in `listWithIdx off xs` share the same index, they are equal. -/
private theorem listWithIdx_inj_fst {alpha : Type} :
    forall (off : Nat) (xs : List alpha) (p1 p2 : Prod Nat alpha),
      Membership.mem (listWithIdx off xs) p1 -> Membership.mem (listWithIdx off xs) p2 ->
      p1.1 = p2.1 -> p1 = p2
  | _, [], _, _, h1, _, _ => by cases h1
  | off, _ :: xs, p1, p2, h1, h2, hfst => by
      cases List.mem_cons.mp h1 with
      | inl he1 =>
          cases List.mem_cons.mp h2 with
          | inl he2 => exact he1.trans he2.symm
          | inr ht2 =>
              have hge := (nodup_listWithIdx (off + 1) xs).2 p2 ht2
              rw [<- hfst, he1] at hge; exact False.elim (Nat.not_lt_of_le hge (Nat.lt_succ_self off))
      | inr ht1 =>
          cases List.mem_cons.mp h2 with
          | inl he2 =>
              have hge := (nodup_listWithIdx (off + 1) xs).2 p1 ht1
              rw [hfst, he2] at hge; exact False.elim (Nat.not_lt_of_le hge (Nat.lt_succ_self off))
          | inr ht2 => exact listWithIdx_inj_fst (off + 1) xs p1 p2 ht1 ht2 hfst

/-- `sigmaBar lf k` is duplicate-free. -/
theorem nodup_sigmaBar {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) (k : Nat) :
    (sigmaBar lf k).Nodup := by
  unfold sigmaBar
  have hgen : forall es : List (ExtLetter Sigma), es.Nodup ->
      (es.flatMap (fun e =>
        ((listWithIdx 0 e.childOrds).filter (fun pr => pr.2 == k)).map
          (fun pr => ({ ext := e, iHat := pr.1 } : SigmaBar Sigma)))).Nodup := by
    intro es; induction es with
    | nil => intro _; exact List.nodup_nil
    | cons e es' ih =>
        intro hnd; have hc := List.nodup_cons.mp hnd; rw [List.flatMap_cons]
        have hgenMap : forall fl : List (Prod Nat Nat), fl.Nodup ->
            (forall pr, Membership.mem fl pr -> Membership.mem (listWithIdx 0 e.childOrds) pr) ->
            (fl.map (fun pr => ({ ext := e, iHat := pr.1 } : SigmaBar Sigma))).Nodup := by
          intro fl; induction fl with
          | nil => intro _ _; exact List.nodup_nil
          | cons pr0 prs ihp =>
              intro hfl hsub; have hpc := List.nodup_cons.mp hfl
              refine List.nodup_cons.mpr (And.intro (fun hm => ?_)
                (ihp hpc.2 (fun q hq => hsub q (List.mem_cons_of_mem pr0 hq))))
              match List.mem_map.mp hm with
              | Exists.intro pr1 (And.intro hpr1 heq) =>
                  have hfst : pr1.1 = pr0.1 := congrArg SigmaBar.iHat heq
                  have hpeq := listWithIdx_inj_fst 0 e.childOrds pr1 pr0
                    (hsub pr1 (List.mem_cons_of_mem pr0 hpr1)) (hsub pr0 (List.mem_cons_self ..)) hfst
                  subst hpeq; exact hpc.1 hpr1
        have hndE := hgenMap ((listWithIdx 0 e.childOrds).filter (fun pr => pr.2 == k))
          (nodup_filter_list (p := fun pr => pr.2 == k) (nodup_listWithIdx 0 e.childOrds).1)
          (fun pr h => (List.mem_filter.mp h).1)
        refine List.nodup_append.mpr (And.intro hndE (And.intro (ih hc.2) ?_))
        intro s1 hs1 s2 hs2 heq; subst heq
        match List.mem_map.mp hs1, List.mem_flatMap.mp hs2 with
        | Exists.intro _ (And.intro _ hs1eq), Exists.intro e' (And.intro he' hm') =>
            match List.mem_map.mp hm' with
            | Exists.intro _ (And.intro _ hs2eq) =>
                have hee : e = e' := congrArg SigmaBar.ext (hs1eq.trans hs2eq.symm)
                subst hee; exact hc.1 he'
  exact hgen _ (nodup_allExtLetters lf)

/-- Whenever `k = 0` or `lf.orderBound < k`, `sigmaBar lf k = []`. -/
theorem sigmaBar_eq_nil_of_out {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) (k : Nat)
    (hout : k = 0 \/ lf.orderBound < k) : sigmaBar lf k = [] := by
  cases h : sigmaBar lf k with
  | nil => rfl
  | cons sb _ =>
      have hm := (mem_sigmaBar_iff lf k sb).mp (by rw [h]; exact List.mem_cons_self ..)
      match hm with
      | And.intro hval (Exists.intro hi hget) =>
          have h12 := hval.2 k (by rw [<- hget]; exact List.getElem_mem hi)
          cases hout with
          | inl hz => rw [hz] at h12; cases h12.1
          | inr hgt => exact False.elim (Nat.not_lt_of_le h12.2 hgt)

mutual
  /-- Type tuple `Psi_k` for order-`k` tree encodings (`App. E Step 3`):
      `base :: [alpha_{b, o', >k} | (b, o', iHat) in sigmaBar lf k]`. -/
  def psiTyList {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) (k : Nat) : List STy :=
    .base :: psiTail lf (sigmaBar lf k) k
  termination_by (lf.orderBound - k, 2, 0)
  decreasing_by
    exact Prod.Lex.right (lf.orderBound - k) (Prod.Lex.left (sigmaBar lf k).length 0 (by decide))

  /-- Map a list of `SigmaBar` triples at order `k` to their `alpha_{e, >k}` arrow types. -/
  def psiTail {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) :
      List (SigmaBar Sigma) -> Nat -> List STy
    | [], _ => []
    | sb :: sbs, k =>
        STy.arrList (alphaGtArgs lf sb.ext.childOrds k) .base :: psiTail lf sbs k
  termination_by sbs k => (lf.orderBound - k, 1, sbs.length)
  decreasing_by
    . exact Prod.Lex.right (lf.orderBound - k)
        (Prod.Lex.left sb.ext.childOrds.length (sb :: sbs).length (by decide))
    . exact Prod.Lex.right (lf.orderBound - k) (Prod.Lex.right 1 (Nat.lt_succ_self _))

  /-- Argument type list `Psi_{o(i_1)} ++ ... ++ Psi_{o(i_d)}` over child orders `o > k`. -/
  def alphaGtArgs {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) :
      List Nat -> Nat -> List STy
    | [], _ => []
    | o :: os, k =>
        (if _h : k < o /\ o <= lf.orderBound then psiTyList lf o else []) ++
          alphaGtArgs lf os k
  termination_by os k => (lf.orderBound - k, 0, os.length)
  decreasing_by
    . exact Prod.Lex.left _ _ (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le _h.1 _h.2) _h.1)
    . exact Prod.Lex.right (lf.orderBound - k) (Prod.Lex.right 0 (Nat.lt_succ_self _))
end

/-- Arrow type `alpha_{e, >k} = Psi_{o(i_1)} -> ... -> Psi_{o(i_d)} -> 0` for `e : ExtLetter`. -/
def alphaGt {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (e : ExtLetter Sigma) (k : Nat) : STy :=
  STy.arrList (alphaGtArgs lf e.childOrds k) .base

/-- `psiTail lf sbs k` equals `sbs.map (fun sb => alphaGt lf sb.ext k)`. -/
theorem psiTail_eq_map {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) :
    forall (sbs : List (SigmaBar Sigma)) (k : Nat),
      psiTail lf sbs k = sbs.map (fun sb => alphaGt lf sb.ext k)
  | [], _ => by rw [psiTail, List.map_nil]
  | sb :: sbs, k => by rw [psiTail, List.map_cons, psiTail_eq_map lf sbs k]; rfl

/-- Unfolding lemma for `psiTyList lf k`. -/
theorem psiTyList_eq {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) (k : Nat) :
    psiTyList lf k = .base :: (sigmaBar lf k).map (fun sb => alphaGt lf sb.ext k) := by
  rw [psiTyList, psiTail_eq_map]

/-- Whenever every `o in os` satisfies `o <= lf.orderBound`, `alphaGtArgs lf os k` equals
    `(os.filter (fun o => decide (k < o))).flatMap (psiTyList lf)`. -/
theorem alphaGtArgs_eq_flatMap {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) :
    forall (os : List Nat) (k : Nat),
      (forall o, Membership.mem os o -> o <= lf.orderBound) ->
      alphaGtArgs lf os k = (os.filter (fun o => decide (k < o))).flatMap (psiTyList lf)
  | [], _, _ => by rw [alphaGtArgs, List.filter_nil, List.flatMap_nil]
  | o :: os, k, hos => by
      rw [alphaGtArgs]
      have ho : o <= lf.orderBound := hos o (List.mem_cons_self ..)
      have ih := alphaGtArgs_eq_flatMap lf os k (fun o' ho' => hos o' (List.mem_cons_of_mem o ho'))
      split
      . next hcond =>
          have hk : decide (k < o) = true := decide_eq_true hcond.1
          simp only [List.filter_cons, hk, ite_true, List.flatMap_cons, ih]
      . next hnot =>
          have hnk : Not (k < o) := fun hlt => hnot (And.intro hlt ho)
          have hk : decide (k < o) = false := decide_eq_false hnk
          simp only [List.filter_cons, hk, Bool.false_eq_true, ite_false,
            List.nil_append, ih]

/-- Every type appearing in `psiTyList lf k` has level at most `lf.orderBound - k`
    (when `k <= lf.orderBound`), and `alphaGt lf e k` likewise has level at most `lf.orderBound - k`. -/
theorem psiTyList_and_alphaGt_level {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) :
    forall (d k : Nat), k <= lf.orderBound -> lf.orderBound - k <= d ->
      (forall ty, Membership.mem (psiTyList lf k) ty -> ty.level <= lf.orderBound - k) /\
      (forall e, (alphaGt lf e k).level <= lf.orderBound - k) := by
  intro d; induction d with
  | zero =>
      intro k hk hle
      have hsub0 : lf.orderBound - k = 0 := Nat.eq_zero_of_le_zero hle
      have hkeq : k = lf.orderBound := Nat.le_antisymm hk (Nat.sub_eq_zero_iff_le.mp hsub0)
      subst hkeq
      have halpha : forall e : ExtLetter Sigma,
          (alphaGt lf e lf.orderBound).level <= lf.orderBound - lf.orderBound := by
        intro e; unfold alphaGt
        have hnil : alphaGtArgs lf e.childOrds lf.orderBound = [] := by
          clear hle hk
          induction e.childOrds with
          | nil => rw [alphaGtArgs]
          | cons o os ih =>
              rw [alphaGtArgs]
              split
              . next hcond => exact False.elim (Nat.not_lt_of_le hcond.2 hcond.1)
              . rw [List.nil_append]; exact ih
        rw [hnil]; exact Nat.zero_le _
      refine And.intro (fun ty hty => ?_) halpha
      rw [psiTyList_eq, List.mem_cons] at hty
      cases hty with
      | inl heq => subst heq; exact Nat.zero_le _
      | inr htl =>
          match List.mem_map.mp htl with
          | Exists.intro sb (And.intro _ heq) => subst heq; exact halpha sb.ext
  | succ d ih =>
      intro k hk hle
      have halpha : forall e : ExtLetter Sigma,
          (alphaGt lf e k).level <= lf.orderBound - k := by
        intro e; unfold alphaGt
        refine STy.arrList_level _ .base (fun ty hty => ?_) (Nat.zero_le _)
        have hgen : forall (os : List Nat),
            Membership.mem (alphaGtArgs lf os k) ty -> ty.level + 1 <= lf.orderBound - k := by
          intro os hmem; induction os with
          | nil => rw [alphaGtArgs] at hmem; cases hmem
          | cons o os' iho =>
              rw [alphaGtArgs, List.mem_append] at hmem
              cases hmem with
              | inr htl => exact iho htl
              | inl hhd =>
                  split at hhd
                  . next hcond =>
                      have hlt := hcond.1; have hole := hcond.2
                      have hsub : lf.orderBound - o <= d := by
                        have h1 := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt hole) hlt
                        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h1 hle)
                      have hpsi := (ih o hole hsub).1 ty hhd
                      have hposSub : 1 <= lf.orderBound - k :=
                        Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hlt hole)
                      have hle1 : lf.orderBound - o <= lf.orderBound - k - 1 := by
                        have hk1 : k + 1 <= o := hlt
                        have h2 := Nat.sub_le_sub_left hk1 lf.orderBound
                        rw [Nat.sub_add_eq] at h2; exact h2
                      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hpsi hle1) 1)
                        (Nat.le_of_eq (Nat.sub_add_cancel hposSub))
                  . cases hhd
        exact hgen e.childOrds hty
      refine And.intro (fun ty hty => ?_) halpha
      rw [psiTyList_eq, List.mem_cons] at hty
      cases hty with
      | inl heq => subst heq; exact Nat.zero_le _
      | inr htl =>
          match List.mem_map.mp htl with
          | Exists.intro sb (And.intro _ heq) => subst heq; exact halpha sb.ext

/-- Unconditional type level bound on `psiTyList lf k` for all `k : Nat` when `1 <= lf.orderBound`. -/
theorem psiTyList_level_add_one_le {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (hn : 1 <= lf.orderBound) (k : Nat) :
    forall ty, Membership.mem (psiTyList lf k) ty -> ty.level + 1 <= lf.orderBound := by
  intro ty hty
  cases k with
  | zero =>
      rw [psiTyList_eq, sigmaBar_eq_nil_of_out lf 0 (Or.inl rfl), List.map_nil, List.mem_singleton] at hty
      subst hty; exact hn
  | succ k' =>
      cases Nat.lt_or_ge lf.orderBound (k' + 1) with
      | inl hgt =>
          rw [psiTyList_eq, sigmaBar_eq_nil_of_out lf (k' + 1) (Or.inr hgt),
            List.map_nil, List.mem_singleton] at hty
          subst hty; exact hn
      | inr hle =>
          have h1 := (psiTyList_and_alphaGt_level lf lf.orderBound (k' + 1) hle
            (Nat.sub_le lf.orderBound (k' + 1))).1 ty hty
          have hsub : lf.orderBound - (k' + 1) <= lf.orderBound - 1 :=
            Nat.sub_le_sub_left (Nat.succ_le_succ (Nat.zero_le k')) lf.orderBound
          exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans h1 hsub) 1)
            (Nat.le_of_eq (Nat.sub_add_cancel hn))

/-! ## Section 2: Applicative Terms, Simple Typing, and AHORS Semantics -/

/-- Alternating HORS constants: `disj i` (nondeterministic choice) and `conj i` (universal branching). -/
inductive HORSConst : Type where
  -- Disjunction constant `\/_i` of type `0^i -> 0`.
  | disj (arity : Nat) : HORSConst
  -- Conjunction constant `/\_i` of type `0^i -> 0`.
  | conj (arity : Nat) : HORSConst
  deriving DecidableEq, Repr

/-- Typed nonterminals of the compiled AHORS (`A_{a, o}` and `A_{a, o}^{b, o', iHat}`). -/
inductive HORSNonTerm (Sigma : Type) : Type where
  -- Shallow/root nonterminal `A_{a, o}`.
  | base (ext : ExtLetter Sigma) : HORSNonTerm Sigma
  -- Deep-lookahead nonterminal `A_{a, o}^{b, o', iHat}`.
  | wait (ext : ExtLetter Sigma) (parent : SigmaBar Sigma) : HORSNonTerm Sigma
  deriving DecidableEq

/-- Variable component selector: basic tree encoding or a `SigmaBar` wait component. -/
inductive HORSComp (Sigma : Type) : Type where
  -- Primary ground-typed component `x_i`.
  | basic : HORSComp Sigma
  -- Parent-waiting component `x_i^{b, o', iHat}`.
  | wait (sb : SigmaBar Sigma) : HORSComp Sigma
  deriving DecidableEq

/-- Canonical parameter variable in an AHORS rule (`isY = false` for `x_i`, `true` for `y_i`). -/
structure HORSVar (Sigma : Type) : Type where
  -- `false` for primary/lookahead args `x_i`, `true` for outer parent args `y_i`.
  isY : Bool
  -- Zero-based child position `i` of the parent node.
  argIdx : Nat
  -- Component selector within the tuple `Enc(x_i)` or `Enc(y_i)`.
  comp : HORSComp Sigma
  deriving DecidableEq

/-- Applicative terms over variables, `disj`/`conj` constants, and AHORS nonterminals. -/
inductive AppTerm (Sigma : Type) : Type where
  -- Typed variable occurrence.
  | var (v : HORSVar Sigma) : AppTerm Sigma
  -- Constant `\/_i` or `/\_i`.
  | const (c : HORSConst) : AppTerm Sigma
  -- Nonterminal `A_{a, o}` or `A_{a, o}^{b, o', iHat}`.
  | nonTerm (nt : HORSNonTerm Sigma) : AppTerm Sigma
  -- Curried left-associative application `fn arg`.
  | app (fn arg : AppTerm Sigma) : AppTerm Sigma
  deriving DecidableEq

/-- Curried multi-argument application `f a1 ... ak`. -/
def appL {Sigma : Type} (f : AppTerm Sigma) (args : List (AppTerm Sigma)) : AppTerm Sigma :=
  args.foldl AppTerm.app f

/-- Equation lemma for `appL f []`. -/
theorem appL_nil {Sigma : Type} (f : AppTerm Sigma) : appL f [] = f := rfl

/-- Equation lemma for `appL f (a :: args)`. -/
theorem appL_cons {Sigma : Type} (f a : AppTerm Sigma) (args : List (AppTerm Sigma)) :
    appL f (a :: args) = appL (.app f a) args := rfl

/-- Associativity of `appL` across list concatenation (`appL f (xs ++ ys) = appL (appL f xs) ys`). -/
theorem appL_append {Sigma : Type} (f : AppTerm Sigma) (xs ys : List (AppTerm Sigma)) :
    appL f (xs ++ ys) = appL (appL f xs) ys := by
  unfold appL; exact List.foldl_append

/-- Extract the leftmost non-application head atom of an `AppTerm`. -/
def AppTerm.head {Sigma : Type} : AppTerm Sigma -> AppTerm Sigma
  | .app f _ => f.head
  | t => t

/-- Extract the left-to-right argument spine of an `AppTerm`. -/
def AppTerm.args {Sigma : Type} : AppTerm Sigma -> List (AppTerm Sigma)
  | .app f a => f.args ++ [a]
  | _ => []

/-- Predicate characterizing non-application head atoms. -/
def AppTerm.isAtom {Sigma : Type} : AppTerm Sigma -> Bool
  | .app _ _ => false
  | _ => true

/-- Head of `appL f xs` equals `f.head`. -/
theorem appL_head {Sigma : Type} (f : AppTerm Sigma) :
    forall xs : List (AppTerm Sigma), (appL f xs).head = f.head
  | [] => rfl
  | a :: xs => (appL_head (.app f a) xs).trans rfl

/-- Argument spine of `appL f xs` equals `f.args ++ xs`. -/
theorem appL_args {Sigma : Type} (f : AppTerm Sigma) :
    forall xs : List (AppTerm Sigma), (appL f xs).args = f.args ++ xs
  | [] => (List.append_nil _).symm
  | a :: xs => by
      have ih := appL_args (.app f a) xs
      dsimp only [AppTerm.args] at ih
      rw [appL_cons, ih, List.append_assoc, List.singleton_append]

/-- Structural head/argument injectivity for `appL` on atomic heads. -/
theorem appL_atom_inj {Sigma : Type} {h1 h2 : AppTerm Sigma} {xs1 xs2 : List (AppTerm Sigma)}
    (ha1 : h1.isAtom = true) (ha2 : h2.isAtom = true) (heq : appL h1 xs1 = appL h2 xs2) :
    h1 = h2 /\ xs1 = xs2 := by
  have hh1 : h1.head = h1 := by cases h1 <;> first | rfl | cases ha1
  have hh2 : h2.head = h2 := by cases h2 <;> first | rfl | cases ha2
  have ha1' : h1.args = [] := by cases h1 <;> first | rfl | cases ha1
  have ha2' : h2.args = [] := by cases h2 <;> first | rfl | cases ha2
  have hhd := congrArg AppTerm.head heq
  rw [appL_head, appL_head, hh1, hh2] at hhd
  have harg := congrArg AppTerm.args heq
  rw [appL_args, appL_args, ha1', ha2', List.nil_append, List.nil_append] at harg
  exact And.intro hhd harg

/-- Capture-avoiding simultaneous variable substitution on closed-RHS `AppTerm`s. -/
def substApp {Sigma : Type} (phi : HORSVar Sigma -> AppTerm Sigma) : AppTerm Sigma -> AppTerm Sigma
  | .var v => phi v
  | .const c => .const c
  | .nonTerm nt => .nonTerm nt
  | .app fn arg => .app (substApp phi fn) (substApp phi arg)

/-- `substApp` commutes with `appL`. -/
theorem substApp_appL {Sigma : Type} (phi : HORSVar Sigma -> AppTerm Sigma)
    (f : AppTerm Sigma) :
    forall args : List (AppTerm Sigma),
      substApp phi (appL f args) = appL (substApp phi f) (args.map (substApp phi))
  | [] => rfl
  | a :: args => by
      simp only [appL_cons, List.map_cons, substApp_appL phi (.app f a) args]; rfl

/-- Simple type assigned to each `HORSConst`: `0^i -> 0`. -/
def horsConstTy : HORSConst -> STy
  | .disj i => STy.arrList (List.replicate i .base) .base
  | .conj i => STy.arrList (List.replicate i .base) .base

/-- Every `HORSConst` has type level at most `1`. -/
theorem horsConstTy_level_le_one (c : HORSConst) : (horsConstTy c).level <= 1 := by
  have hgen : forall n : Nat, (STy.arrList (List.replicate n .base) .base).level <= 1 := fun n =>
    STy.arrList_level _ .base (fun a ha => by rw [(List.mem_replicate.mp ha).2]; exact Nat.le_refl 1)
      (Nat.zero_le 1)
  cases c with
  | disj i => exact hgen i
  | conj i => exact hgen i

/-- Simple typing judgment for `AppTerm Sigma` relative to nonterminal types and variable context. -/
inductive AppTermHasType {Sigma : Type} (ntTy : HORSNonTerm Sigma -> STy)
    (ctx : HORSVar Sigma -> Option STy) : AppTerm Sigma -> STy -> Prop where
  -- Typed variable from `ctx`.
  | var {v : HORSVar Sigma} {ty : STy} : ctx v = some ty -> AppTermHasType ntTy ctx (.var v) ty
  -- Typed constant `\/_i` or `/\_i`.
  | const (c : HORSConst) : AppTermHasType ntTy ctx (.const c) (horsConstTy c)
  -- Typed nonterminal.
  | nonTerm (nt : HORSNonTerm Sigma) : AppTermHasType ntTy ctx (.nonTerm nt) (ntTy nt)
  -- Curried function application.
  | app {fn arg : AppTerm Sigma} {a b : STy} :
      AppTermHasType ntTy ctx fn (.arr a b) -> AppTermHasType ntTy ctx arg a ->
      AppTermHasType ntTy ctx (.app fn arg) b

/-- Multi-argument `appL` typing rule from `ListRel (AppTermHasType ...)`. -/
theorem appL_hasType {Sigma : Type} {ntTy : HORSNonTerm Sigma -> STy}
    {ctx : HORSVar Sigma -> Option STy} :
    forall {args : List (AppTerm Sigma)} {argTys : List STy} {f : AppTerm Sigma} {tgt : STy},
      AppTermHasType ntTy ctx f (STy.arrList argTys tgt) ->
      ListRel (AppTermHasType ntTy ctx) args argTys ->
      AppTermHasType ntTy ctx (appL f args) tgt
  | [], [], _, _, hf, _ => hf
  | [], _ :: _, _, _, _, hrel => by cases hrel
  | _ :: _, [], _, _, _, hrel => by cases hrel
  | _ :: _, _ :: _, _, _, hf, hrel => by
      cases hrel with
      | cons ha hrest =>
          rw [STy.arrList_cons] at hf
          rw [appL_cons]
          exact appL_hasType (AppTermHasType.app hf ha) hrest

/-- Context induced by a duplicate-free list of typed parameters `(v, ty)`. -/
def paramCtx {Sigma : Type} [DecidableEq Sigma]
    (params : List (Prod (HORSVar Sigma) STy)) (v : HORSVar Sigma) : Option STy :=
  (params.find? (fun pr => pr.1 == v)).map Prod.snd

/-- Lookup helper for `paramCtx` on duplicate-free parameter lists. -/
theorem paramCtx_lookup {Sigma : Type} [DecidableEq Sigma] :
    forall (params : List (Prod (HORSVar Sigma) STy)) (v : HORSVar Sigma) (ty : STy),
      (params.map Prod.fst).Nodup -> Membership.mem params (v, ty) ->
      paramCtx params v = some ty
  | [], _, _, _, h => by cases h
  | pr :: prs, v, ty, hnd, hmem => by
      have hcons := List.nodup_cons.mp hnd
      dsimp only [paramCtx, List.find?]
      cases List.mem_cons.mp hmem with
      | inl heq => subst heq; simp only [beq_self_eq_true]; rfl
      | inr htl =>
          have hne : (pr.1 == v) = false := beq_false_of_ne (fun he => by
            subst he; exact hcons.1 (List.mem_map.mpr (Exists.intro (pr.1, ty) (And.intro htl rfl))))
          rw [hne]; exact paramCtx_lookup prs v ty hcons.2 htl

/-- An alternating higher-order recursion scheme rule `nt x1 ... xk -> rhs`. -/
structure HORSRule (Sigma : Type) : Type where
  -- Head nonterminal rewritten by this rule.
  nt : HORSNonTerm Sigma
  -- Ordered list of typed formal parameter variables.
  params : List (Prod (HORSVar Sigma) STy)
  -- Right-hand side applicative term of base type `0`.
  rhs : AppTerm Sigma

/-- Alternating higher-order recursion scheme (`AHORS`) of level `orderBound` over single ATA state `Unit`. -/
structure AHORS (Sigma : Type) [DecidableEq Sigma] : Type where
  -- Level bound `n >= 1` of the recursion scheme.
  orderBound : Nat
  -- Positive level bound `1 <= n`.
  level_pos : 1 <= orderBound
  -- Nonterminal simple type assignment.
  ntTy : HORSNonTerm Sigma -> STy
  -- Every nonterminal has type level at most `orderBound`.
  nt_level_le : forall nt : HORSNonTerm Sigma, (ntTy nt).level <= orderBound
  -- Finite list of nonterminal rewrite rules.
  rules : List (HORSRule Sigma)
  -- Every rule has duplicate-free parameter names and well-typed base-type RHS matching `ntTy rl.nt`.
  rules_wf : forall rl : HORSRule Sigma, Membership.mem rules rl ->
    (rl.params.map Prod.fst).Nodup /\
    ntTy rl.nt = STy.arrList (rl.params.map Prod.snd) .base /\
    AppTermHasType ntTy (paramCtx rl.params) rl.rhs .base

/-- Bind parameter variables to concrete arguments in an AHORS rewrite step. -/
def bindParams {Sigma : Type} [DecidableEq Sigma]
    (params : List (HORSVar Sigma)) (args : List (AppTerm Sigma)) (v : HORSVar Sigma) :
    AppTerm Sigma :=
  match (params.zip args).find? (fun pr => pr.1 == v) with
  | some pr => pr.2
  | none => .var v

/-- Lookup theorem for `bindParams`: when `params` is duplicate-free and aligned with `args`
    via `ListRel (fun v a => a = f v) params args`, `bindParams params args v = f v`. -/
theorem bindParams_of_listRel {Sigma : Type} [DecidableEq Sigma]
    (f : HORSVar Sigma -> AppTerm Sigma) :
    forall {xs : List (HORSVar Sigma)} {ys : List (AppTerm Sigma)},
      xs.Nodup -> ListRel (fun v a => a = f v) xs ys ->
      forall v : HORSVar Sigma, Membership.mem xs v -> bindParams xs ys v = f v
  | [], [], _, _, _, hv => False.elim (List.not_mem_nil hv)
  | x :: xs, y :: ys, hnd, hrel, v, hv => by
      cases hrel with
      | cons hxy hrest =>
          have hcons := List.nodup_cons.mp hnd
          dsimp only [bindParams, List.zip_cons_cons, List.find?]
          cases heq : (x == v) with
          | true => rw [<- beq_iff_eq.mp heq]; exact hxy
          | false =>
              have hne : Not (x = v) := fun h => by subst h; simp at heq
              have hv' : Membership.mem xs v := by
                cases List.mem_cons.mp hv with
                | inl h => exact False.elim (hne h.symm)
                | inr h => exact h
              exact bindParams_of_listRel f hcons.2 hrest v hv'

/-- AHORS configuration `((), M)` over single ATA state `Unit`. -/
abbrev HORSConfig (Sigma : Type) : Type := Prod Unit (AppTerm Sigma)

/-- One-step alternating transition `((), M) ->_G Next` for `AHORS`:
    nonterminal beta-unfolding plus `disj` (choice) and `conj` (branching) ATA rules. -/
def HORSStep {Sigma : Type} [DecidableEq Sigma] (G : AHORS Sigma)
    (c : HORSConfig Sigma) (Next : List (HORSConfig Sigma)) : Prop :=
  (Exists (fun rl : HORSRule Sigma => Exists (fun args : List (AppTerm Sigma) =>
    Membership.mem G.rules rl /\
    c.2 = appL (.nonTerm rl.nt) args /\
    args.length = rl.params.length /\
    Next = [((), substApp (bindParams (rl.params.map Prod.fst) args) rl.rhs)]))) \/
  (Exists (fun i : Nat => Exists (fun args : List (AppTerm Sigma) =>
    Exists (fun tgt : AppTerm Sigma =>
      c.2 = appL (.const (.disj i)) args /\
      args.length = i /\
      Membership.mem args tgt /\
      Next = [((), tgt)])))) \/
  (Exists (fun i : Nat => Exists (fun args : List (AppTerm Sigma) =>
    c.2 = appL (.const (.conj i)) args /\
    args.length = i /\
    Next = args.map (fun m => ((), m)))))

/-- Alternating configuration-set step relation for `AHORS` anchored on `Huet80.ARS`. -/
def HORSAltStepSet {Sigma : Type} [DecidableEq Sigma] (G : AHORS Sigma) :
    ARS (HORSConfig Sigma -> Prop) :=
  fun A B => forall c : HORSConfig Sigma, A c ->
    B c \/ Exists (fun Next : List (HORSConfig Sigma) =>
      HORSStep G c Next /\ forall u : HORSConfig Sigma, Membership.mem Next u -> B u)

/-- Backward reachability `HORSPreStar G target c` anchored on `Huet80.RedStar`. -/
def HORSPreStar {Sigma : Type} [DecidableEq Sigma] (G : AHORS Sigma)
    (target : HORSConfig Sigma -> Prop) (c : HORSConfig Sigma) : Prop :=
  RedStar (HORSAltStepSet G) (fun x => x = c) target

/-- Inductive backward reachability closure for `AHORS`. -/
inductive HORSIndPreStar {Sigma : Type} [DecidableEq Sigma] (G : AHORS Sigma)
    (target : HORSConfig Sigma -> Prop) : HORSConfig Sigma -> Prop where
  -- Target configurations belong to `Pre*` in zero steps.
  | base {c : HORSConfig Sigma} : target c -> HORSIndPreStar G target c
  -- Predecessor step: `c ->_G Next` with every `u in Next` in `HORSIndPreStar`.
  | step {c : HORSConfig Sigma} {Next : List (HORSConfig Sigma)} :
      HORSStep G c Next -> (forall u, Membership.mem Next u -> HORSIndPreStar G target u) ->
      HORSIndPreStar G target c

/-- Pointwise lifting of `HORSIndPreStar` along `HORSAltStepSet`. -/
private theorem horsAltStepSet_preserves_ind {Sigma : Type} [DecidableEq Sigma] {G : AHORS Sigma}
    {target A B : HORSConfig Sigma -> Prop}
    (hstep : HORSAltStepSet G A B) (hB : forall c, B c -> HORSIndPreStar G target c) :
    forall c, A c -> HORSIndPreStar G target c := by
  intro c hc; cases hstep c hc with
  | inl hcB => exact hB c hcB
  | inr hNex =>
      match hNex with
      | Exists.intro Next (And.intro hN hNB) =>
          exact HORSIndPreStar.step hN (fun u hu => hB u (hNB u hu))

/-- Left-monotonicity helper for `RedStar (HORSAltStepSet G)`. -/
private theorem redStar_hors_union {Sigma : Type} [DecidableEq Sigma] {G : AHORS Sigma}
    {A1 A2 B : HORSConfig Sigma -> Prop} (h1 : RedStar (HORSAltStepSet G) A1 B)
    (h2 : RedStar (HORSAltStepSet G) A2 B) :
    RedStar (HORSAltStepSet G) (fun x => A1 x \/ A2 x) B :=
  @RedStar.induction_head _ (HORSAltStepSet G)
    (fun X Y => RedStar (HORSAltStepSet G) A2 Y ->
      RedStar (HORSAltStepSet G) (fun x => X x \/ A2 x) Y)
    (fun Y h2' =>
      @RedStar.induction_head _ (HORSAltStepSet G)
        (fun Z W => RedStar (HORSAltStepSet G) (fun x => W x \/ Z x) W)
        (fun _ => RedStar.single (fun _ hx => Or.inl (match hx with | Or.inl h => h | Or.inr h => h)))
        (fun hs2 _ ih2 => RedStar.head (fun x hx => match hx with
          | Or.inl hxb => Or.inl (Or.inl hxb)
          | Or.inr hxa => match hs2 x hxa with
            | Or.inl hy => Or.inl (Or.inr hy)
            | Or.inr (Exists.intro N (And.intro hN hNY)) =>
                Or.inr (Exists.intro N (And.intro hN (fun u hu => Or.inr (hNY u hu))))) ih2)
        A2 Y h2')
    (fun hs1 _ ih1 h2' => RedStar.head (fun x hx => match hx with
      | Or.inl hxa => match hs1 x hxa with
        | Or.inl hy => Or.inl (Or.inl hy)
        | Or.inr (Exists.intro N (And.intro hN hNY)) =>
            Or.inr (Exists.intro N (And.intro hN (fun u hu => Or.inl (hNY u hu))))
      | Or.inr hxa2 => Or.inl (Or.inr hxa2)) (ih1 h2'))
    A1 B h1 h2

/-- Equivalence between `HORSPreStar` (via `Huet80.RedStar`) and `HORSIndPreStar`. -/
theorem horsPreStar_iff_ind {Sigma : Type} [DecidableEq Sigma] {G : AHORS Sigma}
    {target : HORSConfig Sigma -> Prop} {c : HORSConfig Sigma} :
    HORSPreStar G target c <-> HORSIndPreStar G target c := by
  constructor
  . intro hpre
    exact @RedStar.induction_head _ (HORSAltStepSet G)
      (fun X Y => (forall x, Y x -> HORSIndPreStar G target x) ->
        forall x, X x -> HORSIndPreStar G target x)
      (fun _ h x hx => h x hx)
      (fun h1 _ ih h x hx => horsAltStepSet_preserves_ind h1 (ih h) x hx)
      (fun x => x = c) target hpre (fun _ hx => HORSIndPreStar.base hx) c rfl
  . intro hind; induction hind with
    | base ht => exact RedStar.single (fun _ hx => Or.inl (by subst hx; exact ht))
    | @step c0 Next hstep _ ih =>
        have hlist : forall V : List (HORSConfig Sigma),
            (forall u, Membership.mem V u -> HORSPreStar G target u) ->
            RedStar (HORSAltStepSet G) (fun x => Membership.mem V x) target := by
          intro V hV; induction V with
          | nil => exact RedStar.single (fun _ hx => False.elim (List.not_mem_nil hx))
          | cons v vs ihv =>
              have hcomb := redStar_hors_union (hV v (List.mem_cons_self ..))
                (ihv (fun u hu => hV u (List.mem_cons_of_mem v hu)))
              have heqSet : (fun x => Membership.mem (v :: vs) x) =
                  (fun x => x = v \/ Membership.mem vs x) :=
                funext (fun _ => propext List.mem_cons)
              rw [heqSet]; exact hcomb
        exact RedStar.head
          (fun x hx => Or.inr (Exists.intro Next (And.intro (by subst hx; exact hstep) (fun _ hu => hu))))
          (hlist Next ih)

/-! ## Section 3: Tree/Rule Compilation (`aotpsToAHORS`) and Equivalence (`thm16_aotps_to_ahors_equiv`) -/

mutual
  /-- Encode a ground term `a(u_1, ..., u_m)` as basic applicative term `A_{a, o} Enc(u_1) ... Enc(u_m)`. -/
  def encRawBasic {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) :
      Term Sigma OVar -> AppTerm Sigma
    | .var _ => .const (.disj 0)
    | .app a ts =>
        let ext : ExtLetter Sigma := { sym := a, childOrds := ts.map (termOrder lf.sym) }
        appL (.nonTerm (.base ext)) (encRawTupleList lf ts)

  /-- Encode a ground term `a(u_1, ..., u_m)` waiting on parent `(b, o', iHat)`. -/
  def encRawWait {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
      (t : Term Sigma OVar) (sb : SigmaBar Sigma) : AppTerm Sigma :=
    match t with
    | .var _ => .const (.disj 0)
    | .app a ts =>
        let ext : ExtLetter Sigma := { sym := a, childOrds := ts.map (termOrder lf.sym) }
        appL (.nonTerm (.wait ext sb)) (encRawTupleList lf ts)

  /-- Encode a ground term as its full tuple `[encRawBasic, encRawWait sb_1, ...]`. -/
  def encRawTuple {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
      (t : Term Sigma OVar) : List (AppTerm Sigma) :=
    encRawBasic lf t ::
      (sigmaBar lf (termOrder lf.sym t)).map (fun sb => encRawWait lf t sb)

  /-- Concatenate encoded tuples for a list of ground child terms. -/
  def encRawTupleList {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) :
      List (Term Sigma OVar) -> List (AppTerm Sigma)
    | [] => []
    | t :: ts => encRawTuple lf t ++ encRawTupleList lf ts
end

/-- Equation lemma for `encRawBasic lf (.app a ts)`. -/
theorem encRawBasic_app {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (a : Sigma) (ts : List (Term Sigma OVar)) :
    encRawBasic lf (.app a ts) =
      appL (.nonTerm (.base { sym := a, childOrds := ts.map (termOrder lf.sym) }))
        (encRawTupleList lf ts) := by
  simp [encRawBasic]

/-- Equation lemma for `encRawWait lf (.app a ts) sb`. -/
theorem encRawWait_app {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (a : Sigma) (ts : List (Term Sigma OVar)) (sb : SigmaBar Sigma) :
    encRawWait lf (.app a ts) sb =
      appL (.nonTerm (.wait { sym := a, childOrds := ts.map (termOrder lf.sym) } sb))
        (encRawTupleList lf ts) := by
  simp [encRawWait]

/-- Equation lemma for `encRawTupleList lf (t :: ts)`. -/
theorem encRawTupleList_cons {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (t : Term Sigma OVar) (ts : List (Term Sigma OVar)) :
    encRawTupleList lf (t :: ts) = encRawTuple lf t ++ encRawTupleList lf ts := by
  rw [encRawTupleList]

/-- Encode a ground `GTree lf.sym` as a closed base-type applicative term. -/
def encHORS {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) (t : GTree lf.sym) :
    AppTerm Sigma :=
  encRawBasic lf t.term

/-- Helper: length of `encRawTuple lf t` depends solely on `termOrder lf.sym t`. -/
theorem encRawTuple_length {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (t : Term Sigma OVar) :
    (encRawTuple lf t).length = 1 + (sigmaBar lf (termOrder lf.sym t)).length := by
  rw [encRawTuple, List.length_cons, list_map_length, Nat.add_comm]

/-- Helper: injectivity of `encRawTupleList` when child order lists coincide. -/
private theorem encRawTupleList_inj {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) :
    forall (ts1 ts2 : List (Term Sigma OVar)),
      (forall u1, Membership.mem ts1 u1 -> forall u2, u1.Ground -> u2.Ground ->
        encRawBasic lf u1 = encRawBasic lf u2 -> u1 = u2) ->
      (forall t, Membership.mem ts1 t -> t.Ground) ->
      (forall t, Membership.mem ts2 t -> t.Ground) ->
      ts1.map (termOrder lf.sym) = ts2.map (termOrder lf.sym) ->
      encRawTupleList lf ts1 = encRawTupleList lf ts2 -> ts1 = ts2
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, ho, _ => by cases ho
  | _ :: _, [], _, _, _, ho, _ => by cases ho
  | t1 :: ts1, t2 :: ts2, hb, hg1, hg2, ho, henc => by
      simp only [List.map_cons, List.cons.injEq] at ho
      have hlenEq : (encRawTuple lf t1).length = (encRawTuple lf t2).length := by
        rw [encRawTuple_length, encRawTuple_length, ho.1]
      rw [encRawTupleList_cons, encRawTupleList_cons] at henc
      have htk := congrArg (List.take (encRawTuple lf t1).length) henc
      rw [List.take_left' rfl, List.take_left' hlenEq.symm] at htk
      have hdr := congrArg (List.drop (encRawTuple lf t1).length) henc
      rw [List.drop_left' rfl, List.drop_left' hlenEq.symm] at hdr
      have hhd := congrArg List.head? htk
      rw [encRawTuple, encRawTuple, List.head?, List.head?] at hhd
      have htEq := hb t1 (List.mem_cons_self ..) t2 (hg1 t1 (List.mem_cons_self ..))
        (hg2 t2 (List.mem_cons_self ..)) (Option.some.inj hhd)
      have htsEq := encRawTupleList_inj lf ts1 ts2
        (fun u1 hu1 => hb u1 (List.mem_cons_of_mem t1 hu1))
        (fun t ht => hg1 t (List.mem_cons_of_mem t1 ht))
        (fun t ht => hg2 t (List.mem_cons_of_mem t2 ht)) ho.2 hdr
      exact congr (congrArg List.cons htEq) htsEq

/-- Injectivity of `encHORS lf` on `GTree lf.sym`. -/
theorem encHORS_inj {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    {t1 t2 : GTree lf.sym} (h : encHORS lf t1 = encHORS lf t2) : t1 = t2 := by
  have hraw : forall (s1 : Term Sigma OVar) (s2 : Term Sigma OVar), s1.Ground -> s2.Ground ->
      encRawBasic lf s1 = encRawBasic lf s2 -> s1 = s2 := by
    intro s1; induction s1 using Term.ind with
    | hvar _ => intro _ hg1; unfold Term.Ground at hg1; simp at hg1
    | happ a1 ts1 ih =>
        intro s2 hg1 hg2 henc; cases s2 with
        | var _ => unfold Term.Ground at hg2; simp at hg2
        | app a2 ts2 =>
            rw [encRawBasic_app, encRawBasic_app] at henc
            have hinj := appL_atom_inj rfl rfl henc
            have hext : ({ sym := a1, childOrds := ts1.map (termOrder lf.sym) } : ExtLetter Sigma) =
                { sym := a2, childOrds := ts2.map (termOrder lf.sym) } :=
              HORSNonTerm.base.inj (AppTerm.nonTerm.inj hinj.1)
            have ha : a1 = a2 := congrArg ExtLetter.sym hext
            have ho : ts1.map (termOrder lf.sym) = ts2.map (termOrder lf.sym) :=
              congrArg ExtLetter.childOrds hext
            have hgr1 : forall u, Membership.mem ts1 u -> u.Ground := by
              intro u hu; unfold Term.Ground at hg1
              simp only [Term.varList_app, List.flatMap_eq_nil_iff] at hg1; exact hg1 u hu
            have hgr2 : forall u, Membership.mem ts2 u -> u.Ground := by
              intro u hu; unfold Term.Ground at hg2
              simp only [Term.varList_app, List.flatMap_eq_nil_iff] at hg2; exact hg2 u hu
            have hts := encRawTupleList_inj lf ts1 ts2 ih hgr1 hgr2 ho hinj.2
            subst ha; rw [hts]
  exact GTree.ext (hraw t1.term t2.term t1.ground t2.ground h)

mutual
  /-- Encode an AOTPS RHS term into an applicative term over `env : OVar -> Option (Bool x Nat)`. -/
  def encTermBasic {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
      (env : OVar -> Option (Prod Bool Nat)) : Term Sigma OVar -> AppTerm Sigma
    | .var x =>
        match env x with
        | some (isY, idx) => .var { isY := isY, argIdx := idx, comp := .basic }
        | none => .const (.disj 0)
    | .app a ts =>
        let ext : ExtLetter Sigma := { sym := a, childOrds := ts.map (termOrder lf.sym) }
        appL (.nonTerm (.base ext)) (encTermTupleList lf env ts)

  /-- Encode an AOTPS RHS term in waiting mode for parent `(b, o', iHat)`. -/
  def encTermWait {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
      (env : OVar -> Option (Prod Bool Nat)) (t : Term Sigma OVar) (sb : SigmaBar Sigma) :
      AppTerm Sigma :=
    match t with
    | .var x =>
        match env x with
        | some (isY, idx) => .var { isY := isY, argIdx := idx, comp := .wait sb }
        | none => .const (.disj 0)
    | .app a ts =>
        let ext : ExtLetter Sigma := { sym := a, childOrds := ts.map (termOrder lf.sym) }
        appL (.nonTerm (.wait ext sb)) (encTermTupleList lf env ts)

  /-- Encode an AOTPS RHS term as its full tuple `[encTermBasic, encTermWait sb_1, ...]`. -/
  def encTermTuple {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
      (env : OVar -> Option (Prod Bool Nat)) (t : Term Sigma OVar) : List (AppTerm Sigma) :=
    encTermBasic lf env t ::
      (sigmaBar lf (termOrder lf.sym t)).map (fun sb => encTermWait lf env t sb)

  /-- Concatenate encoded tuples for a list of RHS child terms. -/
  def encTermTupleList {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
      (env : OVar -> Option (Prod Bool Nat)) : List (Term Sigma OVar) -> List (AppTerm Sigma)
    | [] => []
    | t :: ts => encTermTuple lf env t ++ encTermTupleList lf env ts
end

/-- Equation lemma for `encTermBasic lf env (.var x)`. -/
theorem encTermBasic_var {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (env : OVar -> Option (Prod Bool Nat)) (x : OVar) :
    encTermBasic lf env (.var x) =
      match env x with
      | some (isY, idx) => .var { isY := isY, argIdx := idx, comp := .basic }
      | none => .const (.disj 0) := by
  simp [encTermBasic]

/-- Equation lemma for `encTermBasic lf env (.app a ts)`. -/
theorem encTermBasic_app {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (env : OVar -> Option (Prod Bool Nat)) (a : Sigma) (ts : List (Term Sigma OVar)) :
    encTermBasic lf env (.app a ts) =
      appL (.nonTerm (.base { sym := a, childOrds := ts.map (termOrder lf.sym) }))
        (encTermTupleList lf env ts) := by
  simp [encTermBasic]

/-- Equation lemma for `encTermWait lf env (.var x) sb`. -/
theorem encTermWait_var {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (env : OVar -> Option (Prod Bool Nat)) (x : OVar) (sb : SigmaBar Sigma) :
    encTermWait lf env (.var x) sb =
      match env x with
      | some (isY, idx) => .var { isY := isY, argIdx := idx, comp := .wait sb }
      | none => .const (.disj 0) := by
  simp [encTermWait]

/-- Equation lemma for `encTermWait lf env (.app a ts) sb`. -/
theorem encTermWait_app {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (env : OVar -> Option (Prod Bool Nat)) (a : Sigma) (ts : List (Term Sigma OVar))
    (sb : SigmaBar Sigma) :
    encTermWait lf env (.app a ts) sb =
      appL (.nonTerm (.wait { sym := a, childOrds := ts.map (termOrder lf.sym) } sb))
        (encTermTupleList lf env ts) := by
  simp [encTermWait]

/-- Substitution bridge: `substApp phi (encTermBasic lf env r) = encRawBasic lf (r.subst sigma)`
    and likewise for `encTermWait`, whenever `phi` agrees with `sigma` on `r`'s variables. -/
theorem substApp_encTerm {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    {dom : OVar -> Prop} {sigma : Subst Sigma OVar} (hgs : GroundSubstOn lf.sym dom sigma)
    {env : OVar -> Option (Prod Bool Nat)} {phi : HORSVar Sigma -> AppTerm Sigma}
    (hagree : forall x : OVar, dom x ->
      Exists (fun pr : Prod Bool Nat =>
        env x = some pr /\
        phi { isY := pr.1, argIdx := pr.2, comp := .basic } = encRawBasic lf (sigma x) /\
        forall sb, Membership.mem (sigmaBar lf x.order) sb ->
          phi { isY := pr.1, argIdx := pr.2, comp := .wait sb } = encRawWait lf (sigma x) sb)) :
    forall r : Term Sigma OVar, (forall x, r.hasVar x -> dom x) ->
      substApp phi (encTermBasic lf env r) = encRawBasic lf (r.subst sigma) /\
      (forall sb : SigmaBar Sigma, Membership.mem (sigmaBar lf (termOrder lf.sym r)) sb ->
        substApp phi (encTermWait lf env r sb) = encRawWait lf (r.subst sigma) sb) := by
  intro r; induction r using Term.ind with
  | hvar x =>
      intro hdom
      match hagree x (hdom x (by simp [Term.hasVar])) with
      | Exists.intro pr (And.intro henv (And.intro hbas hwt)) =>
          rw [encTermBasic_var, henv, Term.subst_var]
          refine And.intro hbas (fun sb hsb => by
            rw [encTermWait_var, henv]; exact hwt sb hsb)
  | happ a ts ih =>
      intro hdom
      have hts : forall u, Membership.mem ts u -> forall x, u.hasVar x -> dom x := by
        intro u hu x hx; exact hdom x (by
          simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
          exact Exists.intro u (And.intro hu hx))
      have hordMap : (ts.map (Term.subst sigma)).map (termOrder lf.sym) = ts.map (termOrder lf.sym) := by
        rw [List.map_map]; refine List.map_congr_left (fun u hu => ?_)
        exact termOrder_subst_on lf.sym hgs u (hts u hu)
      have hlist : (encTermTupleList lf env ts).map (substApp phi) =
          encRawTupleList lf (ts.map (Term.subst sigma)) := by
        clear hdom hordMap
        induction ts with
        | nil => rw [encTermTupleList, List.map_nil, List.map_nil, encRawTupleList.eq_def]
        | cons u us ihu =>
            have ihu1 := ih u (List.mem_cons_self ..) (hts u (List.mem_cons_self ..))
            have ihu2 := ihu (fun v hv => ih v (List.mem_cons_of_mem u hv))
              (fun v hv => hts v (List.mem_cons_of_mem u hv))
            rw [encTermTupleList, List.map_append, encTermTuple, List.map_cons, List.map_map, ihu1.1,
              List.map_cons, encRawTupleList_cons, encRawTuple,
              termOrder_subst_on lf.sym hgs u (hts u (List.mem_cons_self ..)), ihu2]
            congr 1; congr 1; refine List.map_congr_left (fun sb hsb => ihu1.2 sb hsb)
      rw [encTermBasic_app, Term.subst_app, encRawBasic_app, substApp_appL, substApp, hlist, hordMap]
      refine And.intro rfl (fun sb _ => by
        rw [encTermWait_app, encRawWait_app, substApp_appL, substApp, hlist, hordMap])

/-- Formal parameter list for one tuple variable `(isY, idx)` of order `ord`. -/
def tupleParams {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (isY : Bool) (idx ord : Nat) : List (Prod (HORSVar Sigma) STy) :=
  ({ isY := isY, argIdx := idx, comp := .basic }, STy.base) ::
    (sigmaBar lf ord).map (fun sb =>
      ({ isY := isY, argIdx := idx, comp := .wait sb }, alphaGt lf sb.ext ord))

/-- `tupleParams` types coincide exactly with `psiTyList lf ord`. -/
theorem tupleParams_snd {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (isY : Bool) (idx ord : Nat) :
    (tupleParams lf isY idx ord).map Prod.snd = psiTyList lf ord := by
  dsimp only [tupleParams]; rw [List.map_cons, List.map_map, psiTyList_eq]; rfl

/-- `tupleParams` variable names are duplicate-free and carry `(isY, idx)`. -/
theorem tupleParams_fst_nodup {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (isY : Bool) (idx ord : Nat) :
    ((tupleParams lf isY idx ord).map Prod.fst).Nodup /\
    forall v, Membership.mem ((tupleParams lf isY idx ord).map Prod.fst) v ->
      v.isY = isY /\ v.argIdx = idx := by
  dsimp only [tupleParams]; rw [List.map_cons, List.map_map]
  have hinj : forall s1 s2 : SigmaBar Sigma,
      ({ isY := isY, argIdx := idx, comp := HORSComp.wait s1 } : HORSVar Sigma) =
      { isY := isY, argIdx := idx, comp := HORSComp.wait s2 } -> s1 = s2 := by
    intro s1 s2 h; cases h; rfl
  have hndTail := nodup_map_of_inj hinj (nodup_sigmaBar lf ord)
  refine And.intro (List.nodup_cons.mpr (And.intro (fun hm => ?_) hndTail)) (fun v hv => ?_)
  . match List.mem_map.mp hm with | Exists.intro _ (And.intro _ heq) => cases heq
  . cases List.mem_cons.mp hv with
    | inl heq => subst heq; exact And.intro rfl rfl
    | inr htl =>
        match List.mem_map.mp htl with
        | Exists.intro _ (And.intro _ heq) => subst heq; exact And.intro rfl rfl

/-- Helper: `Nodup` across `flatMap` over index-annotated pairs `(idx, ord)` of `listWithIdx`. -/
private theorem nodup_flatMap_tupleParams {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (isY : Bool) :
    forall (prs : List (Prod Nat Nat)),
      (prs.map Prod.fst).Nodup ->
      ((prs.flatMap (fun pr => tupleParams lf isY pr.1 pr.2)).map Prod.fst).Nodup /\
      forall v, Membership.mem ((prs.flatMap (fun pr => tupleParams lf isY pr.1 pr.2)).map Prod.fst) v ->
        v.isY = isY := by
  intro prs; induction prs with
  | nil => intro _; exact And.intro List.nodup_nil (fun _ h => by cases h)
  | cons pr prs' ih =>
      intro hnd; have hc := List.nodup_cons.mp hnd; have ih1 := ih hc.2
      have h1 := tupleParams_fst_nodup lf isY pr.1 pr.2
      rw [List.flatMap_cons, List.map_append]
      refine And.intro (List.nodup_append.mpr (And.intro h1.1 (And.intro ih1.1 ?_))) (fun v hv => ?_)
      . intro v1 hv1 v2 hv2 heq; subst heq
        have hidx1 := (h1.2 v1 hv1).2
        rw [List.mem_map] at hv2
        match hv2 with
        | Exists.intro (v', _) (And.intro hv' heqv) =>
            rw [List.mem_flatMap] at hv'
            match hv' with
            | Exists.intro pr' (And.intro hpr' hv'') =>
                have hv''m := List.mem_map.mpr (Exists.intro (v', _) (And.intro hv'' heqv))
                have hidx2 := (tupleParams_fst_nodup lf isY pr'.1 pr'.2).2 v1 hv''m
                rw [hidx1] at hidx2
                exact hc.1 (List.mem_map.mpr (Exists.intro pr' (And.intro hpr' hidx2.2.symm)))
      . cases List.mem_append.mp hv with
        | inl hl => exact (h1.2 v hl).1
        | inr hr => exact ih1.2 v hr

/-- Nonterminal type assignment `aotpsHORSTy` for the AHORS compiled from `lf`. -/
def aotpsHORSTy {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma) :
    HORSNonTerm Sigma -> STy
  | .base ext => STy.arrList (ext.childOrds.flatMap (psiTyList lf)) .base
  | .wait ext parent =>
      STy.arrList (ext.childOrds.flatMap (psiTyList lf)) (alphaGt lf parent.ext (lf.sym.ord ext.sym))

/-- Every nonterminal type in `aotpsHORSTy lf` has level at most `lf.orderBound`
    unconditionally under `LocFreeOrderPositive`. -/
theorem aotpsHORSTy_level_le {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (hpos : LocFreeOrderPositive lf) (nt : HORSNonTerm Sigma) :
    (aotpsHORSTy lf nt).level <= lf.orderBound := by
  have harg : forall (os : List Nat),
      forall ty, Membership.mem (os.flatMap (psiTyList lf)) ty -> ty.level + 1 <= lf.orderBound := by
    intro os ty hty
    match List.mem_flatMap.mp hty with
    | Exists.intro o (And.intro _ hm) => exact psiTyList_level_add_one_le lf hpos.1 o ty hm
  cases nt with
  | base ext => exact STy.arrList_level _ .base (harg ext.childOrds) (Nat.zero_le _)
  | wait ext parent =>
      have hordLe := lf.sym_order_le ext.sym
      have halpha := (psiTyList_and_alphaGt_level lf lf.orderBound (lf.sym.ord ext.sym)
        hordLe (Nat.sub_le lf.orderBound (lf.sym.ord ext.sym))).2 parent.ext
      exact STy.arrList_level _ _ (harg ext.childOrds) (Nat.le_trans halpha (Nat.sub_le _ _))

/-- Match predicate for shallow rules against an extended letter `ext = (a, o)`. -/
def rlMatchesShallow {Sigma : Type} [DecidableEq Sigma] (lf : LocFreeAOTPS Sigma)
    (ext : ExtLetter Sigma) (rl : LocFreeRule lf.sym) : Bool :=
  match rl.lhs with
  | .shallow a args => (a == ext.sym) && (args.map (termOrder lf.sym) == ext.childOrds)
  | .deep _ _ _ _ _ => false

/-- Match predicate for deep rules against `ext = (a, o)` at parent `((b, o'), iHat)`. -/
def rlMatchesDeep {Sigma : Type} [DecidableEq Sigma] (lf : LocFreeAOTPS Sigma)
    (ext : ExtLetter Sigma) (parent : SigmaBar Sigma) (rl : LocFreeRule lf.sym) : Bool :=
  match rl.lhs with
  | .deep b leftArgs lookRoot lookArgs rightArgs =>
      (b == parent.ext.sym) &&
      (leftArgs.length == parent.iHat) &&
      (lookRoot == ext.sym) &&
      ((leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).map (termOrder lf.sym) ==
        parent.ext.childOrds) &&
      (lookArgs.map (termOrder lf.sym) == ext.childOrds)
  | .shallow _ _ => false

/-- Predicate testing whether a `Term Sigma OVar` is the specific variable `.var x`. -/
def termIsVar {Sigma : Type} (x : OVar) : Term Sigma OVar -> Bool
  | .var y => decide (y = x)
  | .app _ _ => false

/-- Build variable-to-slot environment for a shallow or deep rule LHS. -/
def ruleVarEnv {Sigma : Type} (lhs : RuleLHS Sigma) (x : OVar) : Option (Prod Bool Nat) :=
  match lhs with
  | .shallow _ args =>
      match (listWithIdx 0 args).find? (fun pr => termIsVar x pr.2) with
      | some pr => some (false, pr.1)
      | none => none
  | .deep _ leftArgs lookRoot lookArgs rightArgs =>
      match (listWithIdx 0 lookArgs).find? (fun pr => termIsVar x pr.2) with
      | some pr => some (false, pr.1)
      | none =>
          match (listWithIdx 0 (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs)).find?
              (fun pr => termIsVar x pr.2) with
          | some pr => some (true, pr.1)
          | none => none

/-- Encode the right-hand side `dst` of a location-free rule as `/\_l enc(r_1) ... enc(r_l)`. -/
def encRuleRhs {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (rl : LocFreeRule lf.sym) : AppTerm Sigma :=
  appL (.const (.conj rl.dst.length)) (rl.dst.map (encTermBasic lf (ruleVarEnv rl.lhs)))

/-- Compiled AHORS rule for shallow/root nonterminal `A_{a, o}` (`App. E Step 3`). -/
def baseHORSRule {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (ext : ExtLetter Sigma) : HORSRule Sigma :=
  let indexed := listWithIdx 0 ext.childOrds
  let params := indexed.flatMap (fun pr => tupleParams lf false pr.1 pr.2)
  let matchingRhss := (lf.rules.filter (rlMatchesShallow lf ext)).map (encRuleRhs lf)
  let deepApps := indexed.map (fun pr =>
    let iHat := pr.1
    let ordI := pr.2
    let sb : SigmaBar Sigma := { ext := ext, iHat := iHat }
    let gtIdxs := indexed.filter (fun q => decide (ordI < q.2))
    let gtVars := gtIdxs.flatMap (fun q =>
      ((tupleParams lf false q.1 q.2).map (fun p => AppTerm.var p.1)))
    appL (.var { isY := false, argIdx := iHat, comp := .wait sb }) gtVars)
  { nt := .base ext
    params := params
    rhs := appL (.const (.disj (matchingRhss.length + deepApps.length))) (matchingRhss ++ deepApps) }

/-- Compiled AHORS rule for deep-lookahead nonterminal `A_{a, o}^{b, o', iHat}` (`App. E Step 3`). -/
def waitHORSRule {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (ext : ExtLetter Sigma) (parent : SigmaBar Sigma) : HORSRule Sigma :=
  let xParams := (listWithIdx 0 ext.childOrds).flatMap (fun pr => tupleParams lf false pr.1 pr.2)
  let ordA := lf.sym.ord ext.sym
  let gtParent := (listWithIdx 0 parent.ext.childOrds).filter (fun pr => decide (ordA < pr.2))
  let yParams := gtParent.flatMap (fun pr => tupleParams lf true pr.1 pr.2)
  let matchingRhss := (lf.rules.filter (rlMatchesDeep lf ext parent)).map (encRuleRhs lf)
  { nt := .wait ext parent
    params := xParams ++ yParams
    rhs := appL (.const (.disj matchingRhss.length)) matchingRhss }

/-- Complete list of compiled AHORS rules for `lf`. -/
def aotpsHORSRules {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) : List (HORSRule Sigma) :=
  (allExtLetters lf).map (baseHORSRule lf) ++
  (allExtLetters lf).flatMap (fun ext =>
    (sigmaBar lf (lf.sym.ord ext.sym)).map (waitHORSRule lf ext))

/-- Helper: flattening `tupleParams` over `listWithIdx off os` produces `os.flatMap (psiTyList lf)`. -/
private theorem flatMap_tupleParams_snd {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (isY : Bool) :
    forall (off : Nat) (os : List Nat),
      ((listWithIdx off os).flatMap (fun pr => tupleParams lf isY pr.1 pr.2)).map Prod.snd =
        os.flatMap (psiTyList lf)
  | _, [] => rfl
  | off, o :: os => by
      simp only [listWithIdx, List.flatMap_cons, List.map_append, tupleParams_snd,
        flatMap_tupleParams_snd lf isY (off + 1) os]

/-- Helper: flattening `tupleParams` over filtered `listWithIdx off os` produces
    `((os.filter (fun o => decide (k < o))).flatMap (psiTyList lf))`. -/
private theorem flatMap_filter_tupleParams_snd {Sigma : Type} [FinAlpha Sigma]
    (lf : LocFreeAOTPS Sigma) (isY : Bool) (k : Nat) :
    forall (off : Nat) (os : List Nat),
      (((listWithIdx off os).filter (fun pr => decide (k < pr.2))).flatMap
        (fun pr => tupleParams lf isY pr.1 pr.2)).map Prod.snd =
      (os.filter (fun o => decide (k < o))).flatMap (psiTyList lf)
  | _, [] => rfl
  | off, o :: os => by
      dsimp only [listWithIdx]
      cases hk : decide (k < o) with
      | true =>
          simp only [List.filter_cons, hk, ite_true, List.flatMap_cons, List.map_append,
            tupleParams_snd, flatMap_filter_tupleParams_snd lf isY k (off + 1) os]
      | false =>
          simp only [List.filter_cons, hk, Bool.false_eq_true, ite_false,
            flatMap_filter_tupleParams_snd lf isY k (off + 1) os]

/-- Helper: `(listWithIdx off xs).map Prod.fst` is duplicate-free and bounded below by `off`. -/
private theorem listWithIdx_fst_nodup {alpha : Type} :
    forall (off : Nat) (xs : List alpha),
      ((listWithIdx off xs).map Prod.fst).Nodup /\
      forall k, Membership.mem ((listWithIdx off xs).map Prod.fst) k -> off <= k
  | _, [] => And.intro List.nodup_nil (fun _ h => by cases h)
  | off, _ :: xs => by
      have ih := listWithIdx_fst_nodup (off + 1) xs
      refine And.intro (List.nodup_cons.mpr (And.intro (fun hm => ?_) ih.1)) (fun k hk => ?_)
      . exact Nat.not_lt_of_le (ih.2 off hm) (Nat.lt_succ_self off)
      . cases List.mem_cons.mp hk with
        | inl heq => subst heq; exact Nat.le_refl _
        | inr htl => exact Nat.le_trans (Nat.le_succ off) (ih.2 k htl)

/-- Helper: `AppTermHasType` for `appL (.const (.disj k)) ms` / `appL (.const (.conj k)) ms`. -/
private theorem const_appL_hasType {Sigma : Type} {ntTy : HORSNonTerm Sigma -> STy}
    {ctx : HORSVar Sigma -> Option STy} (isConj : Bool) (ms : List (AppTerm Sigma))
    (hm : forall m, Membership.mem ms m -> AppTermHasType ntTy ctx m .base) :
    AppTermHasType ntTy ctx
      (appL (.const (if isConj then .conj ms.length else .disj ms.length)) ms) .base := by
  have hrel : ListRel (AppTermHasType ntTy ctx) ms (List.replicate ms.length STy.base) := by
    induction ms with
    | nil => exact ListRel.nil
    | cons m ms' ih =>
        exact ListRel.cons (hm m (List.mem_cons_self ..))
          (ih (fun m' hm' => hm m' (List.mem_cons_of_mem m hm')))
  cases isConj with
  | false => exact appL_hasType (AppTermHasType.const (.disj ms.length)) hrel
  | true => exact appL_hasType (AppTermHasType.const (.conj ms.length)) hrel

/-- Helper: `encTermBasic` and `encTermWait` preserve simple typing when every variable of `r`
    maps to a valid tuple in `params`. -/
private theorem encTerm_hasType {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma)
    (env : OVar -> Option (Prod Bool Nat)) (params : List (Prod (HORSVar Sigma) STy))
    (hnd : (params.map Prod.fst).Nodup) :
    forall r : Term Sigma OVar, r.WellArity lf.sym.rank ->
      (forall x : OVar, r.hasVar x ->
        Exists (fun pr : Prod Bool Nat =>
          env x = some pr /\
          forall p, Membership.mem (tupleParams lf pr.1 pr.2 x.order) p -> Membership.mem params p)) ->
      AppTermHasType (aotpsHORSTy lf) (paramCtx params) (encTermBasic lf env r) .base /\
      forall sb : SigmaBar Sigma, Membership.mem (sigmaBar lf (termOrder lf.sym r)) sb ->
        AppTermHasType (aotpsHORSTy lf) (paramCtx params) (encTermWait lf env r sb)
          (alphaGt lf sb.ext (termOrder lf.sym r)) := by
  intro r; induction r using Term.ind with
  | hvar x =>
      intro _ hx
      match hx x (by simp [Term.hasVar]) with
      | Exists.intro pr (And.intro hpr hmem) =>
          rw [encTermBasic_var, hpr]
          refine And.intro (AppTermHasType.var (paramCtx_lookup params _ .base hnd
            (hmem _ (List.mem_cons_self ..)))) (fun sb hsb => ?_)
          rw [encTermWait_var, hpr]
          exact AppTermHasType.var (paramCtx_lookup params _ _ hnd
            (hmem _ (List.mem_cons_of_mem _ (List.mem_map.mpr (Exists.intro sb (And.intro hsb rfl))))))
  | happ a ts ih =>
      intro hwa hx
      cases hwa with
      | app hlen hsub =>
          clear hlen
          have htsDom : forall u, Membership.mem ts u -> forall y, u.hasVar y ->
              Exists (fun pr : Prod Bool Nat =>
                env y = some pr /\
                forall p, Membership.mem (tupleParams lf pr.1 pr.2 y.order) p -> Membership.mem params p) :=
            fun u hu y hy =>
              hx y (by simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
                       exact Exists.intro u (And.intro hu hy))
          have htupleRel : ListRel (AppTermHasType (aotpsHORSTy lf) (paramCtx params))
              (encTermTupleList lf env ts)
              ((ts.map (termOrder lf.sym)).flatMap (psiTyList lf)) := by
            clear hx
            induction ts with
            | nil =>
                rw [encTermTupleList, List.map_nil, List.flatMap_nil]
                exact ListRel.nil
            | cons u us ihu =>
                have ih1 := ih u (List.mem_cons_self ..) (hsub u (List.mem_cons_self ..))
                  (htsDom u (List.mem_cons_self ..))
                have ih2 := ihu (fun v hv => ih v (List.mem_cons_of_mem u hv))
                  (fun v hv => hsub v (List.mem_cons_of_mem u hv))
                  (fun v hv => htsDom v (List.mem_cons_of_mem u hv))
                rw [encTermTupleList, encTermTuple, List.map_cons, List.flatMap_cons, psiTyList_eq]
                have htail : ListRel (AppTermHasType (aotpsHORSTy lf) (paramCtx params))
                    ((sigmaBar lf (termOrder lf.sym u)).map (fun sb => encTermWait lf env u sb))
                    ((sigmaBar lf (termOrder lf.sym u)).map (fun sb => alphaGt lf sb.ext (termOrder lf.sym u))) := by
                  clear ih2
                  have hgen : forall sbs : List (SigmaBar Sigma),
                      (forall sb, Membership.mem sbs sb -> Membership.mem (sigmaBar lf (termOrder lf.sym u)) sb) ->
                      ListRel (AppTermHasType (aotpsHORSTy lf) (paramCtx params))
                        (sbs.map (fun sb => encTermWait lf env u sb))
                        (sbs.map (fun sb => alphaGt lf sb.ext (termOrder lf.sym u))) := by
                    intro sbs hsbs; induction sbs with
                    | nil => exact ListRel.nil
                    | cons s0 ss ihs =>
                        exact ListRel.cons (ih1.2 s0 (hsbs s0 (List.mem_cons_self ..)))
                          (ihs (fun s hs => hsbs s (List.mem_cons_of_mem s0 hs)))
                  exact hgen _ (fun _ h => h)
                have hgenApp : forall (xs : List (AppTerm Sigma)) (ys : List STy),
                    ListRel (AppTermHasType (aotpsHORSTy lf) (paramCtx params)) xs ys ->
                    ListRel (AppTermHasType (aotpsHORSTy lf) (paramCtx params))
                      (xs ++ encTermTupleList lf env us)
                      (ys ++ (us.map (termOrder lf.sym)).flatMap (psiTyList lf)) := by
                  intro xs; induction xs with
                  | nil => intro ys hc; cases hc; exact ih2
                  | cons a0 as0 iha =>
                      intro ys hc
                      cases hc with | cons hc1 hc2 => exact ListRel.cons hc1 (iha _ hc2)
                exact hgenApp _ _ (ListRel.cons ih1.1 htail)
          rw [encTermBasic_app]
          have hntB : AppTermHasType (aotpsHORSTy lf) (paramCtx params)
              (.nonTerm (.base { sym := a, childOrds := ts.map (termOrder lf.sym) }))
              (STy.arrList ((ts.map (termOrder lf.sym)).flatMap (psiTyList lf)) .base) :=
            AppTermHasType.nonTerm _
          refine And.intro (appL_hasType hntB htupleRel) (fun sb _ => ?_)
          rw [encTermWait_app]
          exact appL_hasType (AppTermHasType.nonTerm _) htupleRel

/-- Shared typing lemma for `encRuleRhs lf rl` under any duplicate-free parameter list. -/
private theorem encRuleRhs_hasType {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (rl : LocFreeRule lf.sym)
    (hwf : rl.WellFormed lf.orderBound)
    (params : List (Prod (HORSVar Sigma) STy))
    (hnd : (params.map Prod.fst).Nodup)
    (hvarIn : forall x : OVar,
      (Exists (fun r => Membership.mem rl.dst r /\ r.hasVar x)) ->
      Exists (fun pr : Prod Bool Nat =>
        ruleVarEnv rl.lhs x = some pr /\
        forall p, Membership.mem (tupleParams lf pr.1 pr.2 x.order) p -> Membership.mem params p)) :
    AppTermHasType (aotpsHORSTy lf) (paramCtx params) (encRuleRhs lf rl) .base := by
  dsimp only [encRuleRhs]
  have hlen : (rl.dst.map (encTermBasic lf (ruleVarEnv rl.lhs))).length = rl.dst.length :=
    list_map_length _ _
  rw [<- hlen]
  refine const_appL_hasType true _ (fun m hm => ?_)
  match List.mem_map.mp hm with
  | Exists.intro r (And.intro hr hmEq) =>
      subst hmEq
      exact (encTerm_hasType lf (ruleVarEnv rl.lhs) params hnd r (hwf.2.1 r hr)
        (fun x hx => hvarIn x (Exists.intro r (And.intro hr hx)))).1

/-- Helper: `termIsVar x u = true` holds iff `u = .var x`. -/
theorem termIsVar_iff {Sigma : Type} (x : OVar) (u : Term Sigma OVar) :
    termIsVar x u = true <-> u = .var x := by
  cases u with
  | var _ => dsimp only [termIsVar]; rw [decide_eq_true_iff, Term.var.injEq]
  | app _ _ => dsimp only [termIsVar]; exact Iff.intro (fun h => by cases h) (fun h => by cases h)

/-- Helper: in a flat argument list, variable membership in `varList` matches `.var x` elementhood. -/
theorem flat_args_varList_mem {Sigma : Type} :
    forall (args : List (Term Sigma OVar)), args.all Term.isVar = true ->
      forall x : OVar, Membership.mem (args.flatMap Term.varList) x <-> Membership.mem args (.var x)
  | [], _ => fun _ => Iff.intro (fun h => False.elim (List.not_mem_nil h)) (fun h => False.elim (List.not_mem_nil h))
  | u :: us, hall => fun x => by
      cases u with
      | app _ _ => simp [List.all_cons, Term.isVar] at hall
      | var y =>
          simp only [List.all_cons, Term.isVar, Bool.true_and] at hall
          have ih := flat_args_varList_mem us hall x
          simp only [List.flatMap_cons, Term.varList, List.singleton_append, List.mem_cons,
            Term.var.injEq, ih]

/-- Helper: inversion of `find?` on `listWithIdx off xs`. -/
theorem find?_listWithIdx_some {alpha : Type} (p : alpha -> Bool) :
    forall (off : Nat) (xs : List alpha) (pr : Prod Nat alpha),
      (listWithIdx off xs).find? (fun q => p q.2) = some pr ->
      p pr.2 = true /\ Exists (fun i : Fin xs.length => pr.1 = off + i.1 /\ xs[i.1]'i.isLt = pr.2)
  | _, [], _, h => by cases h
  | off, x :: xs, pr, h => by
      dsimp only [listWithIdx, List.find?] at h
      cases hx : p x with
      | true =>
          rw [hx] at h; simp only [Option.some.injEq] at h; subst h
          exact And.intro hx (Exists.intro (Fin.mk 0 (Nat.zero_lt_succ _))
            (And.intro (Nat.add_zero off).symm rfl))
      | false =>
          rw [hx] at h
          match find?_listWithIdx_some p (off + 1) xs pr h with
          | And.intro hp (Exists.intro i (And.intro hi1 hi2)) =>
              refine And.intro hp (Exists.intro (Fin.mk (i.1 + 1) (Nat.succ_lt_succ i.isLt))
                (And.intro ?_ hi2))
              rw [hi1, Nat.add_assoc, Nat.add_comm 1 i.1]

/-- Helper: negative inversion of `find?` returning `none` on `listWithIdx off xs`. -/
theorem find?_listWithIdx_none {alpha : Type} (p : alpha -> Bool) :
    forall (off : Nat) (xs : List alpha),
      (listWithIdx off xs).find? (fun q => p q.2) = none ->
      forall a : alpha, Membership.mem xs a -> p a = false
  | _, [], _, _, ha => False.elim (List.not_mem_nil ha)
  | off, x :: xs, h, a, ha => by
      dsimp only [listWithIdx, List.find?] at h
      cases hx : p x with
      | true => rw [hx] at h; cases h
      | false =>
          rw [hx] at h
          cases List.mem_cons.mp ha with
          | inl heq => subst heq; exact hx
          | inr htl => exact find?_listWithIdx_none p (off + 1) xs h a htl

/-- Helper: completeness of `find?` on `listWithIdx off xs`. -/
theorem find?_listWithIdx_complete {alpha : Type} (p : alpha -> Bool) :
    forall (off : Nat) (xs : List alpha) (a : alpha),
      Membership.mem xs a -> p a = true ->
      Exists (fun pr => (listWithIdx off xs).find? (fun q => p q.2) = some pr)
  | _, [], _, ha, _ => False.elim (List.not_mem_nil ha)
  | off, x :: xs, a, ha, hpa => by
      dsimp only [listWithIdx, List.find?]
      cases hx : p x with
      | true => exact Exists.intro (off, x) rfl
      | false =>
          cases List.mem_cons.mp ha with
          | inl heq => subst heq; rw [hpa] at hx; cases hx
          | inr htl => exact find?_listWithIdx_complete p (off + 1) xs a htl hpa

/-- Helper: matching `.var x` via `find?` in `args` yields index `pr.1` with `os[pr.1] = x.order`. -/
theorem flat_findVar_order_at {Sigma : Type} (sym : OrdSym Sigma)
    {args : List (Term Sigma OVar)} {os : List Nat} (hmap : args.map (termOrder sym) = os)
    {x : OVar} {pr : Prod Nat (Term Sigma OVar)}
    (hfind : (listWithIdx 0 args).find? (fun q => termIsVar x q.2) = some pr) :
    Exists (fun hi : pr.1 < os.length => os[pr.1]'hi = x.order) := by
  match find?_listWithIdx_some (termIsVar x) 0 args pr hfind with
  | And.intro htv (Exists.intro i (And.intro hi1 hi2)) =>
      have hpeq := (termIsVar_iff x pr.2).mp htv
      have haeq : args[i.1]'i.isLt = .var x := hi2.trans hpeq
      have hp : pr.1 = i.1 := hi1.trans (Nat.zero_add i.1)
      have hiOrd : pr.1 < os.length := by rw [hp, <- hmap, list_map_length]; exact i.isLt
      have hg := congrArg (fun l => l[i.1]?) hmap.symm
      rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some, haeq, termOrder,
        List.getElem?_eq_getElem (by rw [<- hp]; exact hiOrd), Option.some.injEq] at hg
      have hsub : os[pr.1]'hiOrd = os[i.1]'(by rw [<- hp]; exact hiOrd) := by congr 1
      exact Exists.intro hiOrd (hsub.trans hg)

/-- Helper: index membership into `(listWithIdx 0 os).flatMap (fun q => tupleParams lf isY q.1 q.2)`. -/
theorem tupleParams_mem_flatMap {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (isY : Bool) (os : List Nat) (i : Nat) (hi : i < os.length) (p : Prod (HORSVar Sigma) STy)
    (hp : Membership.mem (tupleParams lf isY i (os[i]'hi)) p) :
    Membership.mem ((listWithIdx 0 os).flatMap (fun q => tupleParams lf isY q.1 q.2)) p :=
  List.mem_flatMap.mpr (Exists.intro (i, os[i]'hi)
    (And.intro ((mem_listWithIdx_iff 0 os i (os[i]'hi)).mpr
      (Exists.intro i (Exists.intro hi (And.intro (Nat.zero_add i).symm rfl)))) hp))

/-- Helper: variable occurring in a deep rule RHS and outer `leftArgs ++ rightArgs` exceeds `ord lookRoot`. -/
theorem deep_rhs_var_gt_ord {Sigma : Type} (sym : OrdSym Sigma) (bound : Nat)
    {rl : LocFreeRule sym} (hwf : rl.WellFormed bound)
    {b lookRoot : Sigma} {leftArgs lookArgs rightArgs : List (Term Sigma OVar)}
    (hl : rl.lhs = .deep b leftArgs lookRoot lookArgs rightArgs)
    {r : Term Sigma OVar} (hr : Membership.mem rl.dst r) {x : OVar} (hx : r.hasVar x)
    (hu : Membership.mem (leftArgs ++ rightArgs) (.var x)) :
    sym.ord lookRoot < x.order := by
  have hrel := hwf.2.2.2.2.2; rw [hl] at hrel
  cases Nat.lt_or_ge (sym.ord lookRoot) x.order with
  | inl hlt => exact hlt
  | inr hle =>
      have hrg := (hrel r hr).2.2 (.var x) hu (by exact hle)
      exact False.elim (hrg x (by simp [Term.hasVar]) hx)

/-- Helper: `((listWithIdx off xs).filter p).map Prod.fst` is duplicate-free. -/
theorem nodup_filter_listWithIdx_fst {alpha : Type} (p : Prod Nat alpha -> Bool) :
    forall (off : Nat) (xs : List alpha),
      (((listWithIdx off xs).filter p).map Prod.fst).Nodup
  | _, [] => List.nodup_nil
  | off, x :: xs => by
      rw [listWithIdx, List.filter_cons]
      cases hp : p (off, x) with
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact nodup_filter_listWithIdx_fst p (off + 1) xs
      | true =>
          simp only [ite_true, List.map_cons]
          refine List.nodup_cons.mpr (And.intro (fun hm => ?_)
            (nodup_filter_listWithIdx_fst p (off + 1) xs))
          match List.mem_map.mp hm with
          | Exists.intro q (And.intro hq heq) =>
              have hle := (nodup_listWithIdx (off + 1) xs).2 q (List.mem_filter.mp hq).1
              rw [heq] at hle; exact Nat.not_lt_of_le hle (Nat.lt_succ_self off)

/-- Helper: mapping `.var p.1` over a subset of `params` preserves `ListRel AppTermHasType`. -/
theorem listRel_var_hasType {Sigma : Type} [DecidableEq Sigma]
    {ntTy : HORSNonTerm Sigma -> STy} {params : List (Prod (HORSVar Sigma) STy)}
    (hnd : (params.map Prod.fst).Nodup) :
    forall sub : List (Prod (HORSVar Sigma) STy),
      (forall p, Membership.mem sub p -> Membership.mem params p) ->
      ListRel (AppTermHasType ntTy (paramCtx params))
        (sub.map (fun p => AppTerm.var p.1)) (sub.map Prod.snd)
  | [], _ => ListRel.nil
  | p :: sub, hsub =>
      ListRel.cons (AppTermHasType.var (paramCtx_lookup params p.1 p.2 hnd
        (hsub p (List.mem_cons_self ..))))
        (listRel_var_hasType hnd sub (fun q hq => hsub q (List.mem_cons_of_mem p hq)))

/-- Helper: in a linear term list `xs`, `find?` locates `.var x` at its exact index. -/
theorem find?_var_of_linear {Sigma : Type} :
    forall (off : Nat) (xs : List (Term Sigma OVar)) (i : Nat) (hi : i < xs.length) (x : OVar),
      (xs.flatMap Term.varList).Nodup -> xs[i]'hi = .var x ->
      (listWithIdx off xs).find? (fun q => termIsVar x q.2) = some (off + i, .var x)
  | _, [], _, hi, _, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | off, u :: us, i, hi, x, hnd, hget => by
      simp only [List.flatMap_cons] at hnd
      have hdisj := List.nodup_append.mp hnd
      dsimp only [listWithIdx, List.find?]
      cases i with
      | zero =>
          have hu : u = .var x := hget
          subst hu; rw [(termIsVar_iff x (.var x)).mpr rfl]; rfl
      | succ j =>
          have hxUs : Membership.mem (us.flatMap Term.varList) x := List.mem_flatMap.mpr
            (Exists.intro (.var x) (And.intro (by
              rw [<- hget]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) (by simp)))
          have htv : termIsVar (Sigma := Sigma) x u = false := by
            cases u with
            | app _ _ => rfl
            | var y =>
                dsimp only [termIsVar]
                exact decide_eq_false (fun h => by
                  subst h; exact hdisj.2.2 y (by simp) y hxUs rfl)
          rw [htv]; dsimp only
          have ih := find?_var_of_linear (off + 1) us j (Nat.lt_of_succ_lt_succ hi) x hdisj.2.1 hget
          rw [Nat.add_assoc, Nat.add_comm 1 j] at ih; exact ih

/-- Helper: variable parameter coverage for shallow rules matching `ext`. -/
theorem ruleVarEnv_shallow_spec {Sigma : Type} [FinAlpha Sigma]
    (lf : LocFreeAOTPS Sigma) {rl : LocFreeRule lf.sym} (hwf : rl.WellFormed lf.orderBound)
    {a : Sigma} {args : List (Term Sigma OVar)} (hl : rl.lhs = .shallow a args)
    (hfl : args.all Term.isVar = true) {ext : ExtLetter Sigma}
    (hord : args.map (termOrder lf.sym) = ext.childOrds)
    {r : Term Sigma OVar} (hr : Membership.mem rl.dst r) {x : OVar} (hxr : r.hasVar x) :
    Exists (fun i : Nat => Exists (fun hi : i < args.length =>
      args[i]'hi = .var x /\ ruleVarEnv rl.lhs x = some (false, i) /\
      (exists hiO : i < ext.childOrds.length, ext.childOrds[i]'hiO = x.order) /\
      forall p, Membership.mem (tupleParams lf false i x.order) p ->
        Membership.mem ((listWithIdx 0 ext.childOrds).flatMap (fun q => tupleParams lf false q.1 q.2)) p)) := by
  have hxL := hwf.2.2.2.1 r hr x hxr
  rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hxL
  have hmemA := (flat_args_varList_mem args hfl x).mp hxL
  match find?_listWithIdx_complete (termIsVar x) 0 args (.var x) hmemA
      ((termIsVar_iff x (.var x)).mpr rfl) with
  | Exists.intro pr hpr =>
      match find?_listWithIdx_some (termIsVar x) 0 args pr hpr, flat_findVar_order_at lf.sym hord hpr with
      | And.intro htv (Exists.intro i (And.intro hi1 hi2)), Exists.intro hiO hordEq =>
          have hp : pr.1 = i.1 := hi1.trans (Nat.zero_add i.1)
          have haeq : args[i.1]'i.isLt = .var x := hi2.trans ((termIsVar_iff x pr.2).mp htv)
          refine Exists.intro i.1 (Exists.intro i.isLt (And.intro haeq (And.intro ?_
            (And.intro (Exists.intro (by rw [<- hp]; exact hiO)
              (by simp only [<- hp]; exact hordEq)) (fun p hpm => ?_)))))
          . simp only [ruleVarEnv, hl, hpr, hp]
          . rw [<- hp, <- hordEq] at hpm
            exact tupleParams_mem_flatMap lf false ext.childOrds pr.1 hiO p hpm

/-- Helper: variable parameter coverage for deep rules matching `(ext, parent)`. -/
theorem ruleVarEnv_deep_spec {Sigma : Type} [FinAlpha Sigma]
    (lf : LocFreeAOTPS Sigma) {rl : LocFreeRule lf.sym} (hwf : rl.WellFormed lf.orderBound)
    {b lookRoot : Sigma} {leftArgs lookArgs rightArgs : List (Term Sigma OVar)}
    (hl : rl.lhs = .deep b leftArgs lookRoot lookArgs rightArgs)
    (hflL : leftArgs.all Term.isVar = true) (hflLk : lookArgs.all Term.isVar = true)
    (hflR : rightArgs.all Term.isVar = true)
    {ext : ExtLetter Sigma} {parent : SigmaBar Sigma}
    (hroot : lookRoot = ext.sym)
    (hParOrd : (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).map (termOrder lf.sym) =
      parent.ext.childOrds)
    (hExtOrd : lookArgs.map (termOrder lf.sym) = ext.childOrds)
    {r : Term Sigma OVar} (hr : Membership.mem rl.dst r) {x : OVar} (hxr : r.hasVar x) :
    Exists (fun pr : Prod Bool Nat =>
      ruleVarEnv rl.lhs x = some pr /\
      (forall p, Membership.mem (tupleParams lf pr.1 pr.2 x.order) p ->
        Membership.mem ((listWithIdx 0 ext.childOrds).flatMap (fun q => tupleParams lf false q.1 q.2) ++
          ((listWithIdx 0 parent.ext.childOrds).filter
            (fun q => decide (lf.sym.ord ext.sym < q.2))).flatMap
            (fun q => tupleParams lf true q.1 q.2)) p) /\
      ((pr.1 = false /\ Exists (fun hi : pr.2 < lookArgs.length => lookArgs[pr.2]'hi = .var x)) \/
       (pr.1 = true /\ Exists (fun hi : pr.2 < (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).length =>
         (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs)[pr.2]'hi = .var x)))) := by
  cases hflk : (listWithIdx 0 lookArgs).find? (fun q => termIsVar x q.2) with
  | some pr =>
      match find?_listWithIdx_some (termIsVar x) 0 lookArgs pr hflk,
          flat_findVar_order_at lf.sym hExtOrd hflk with
      | And.intro htv (Exists.intro i (And.intro hi1 hi2)), Exists.intro hiO hordEq =>
          have hp : pr.1 = i.1 := hi1.trans (Nat.zero_add i.1)
          have haeq : lookArgs[i.1]'i.isLt = .var x := hi2.trans ((termIsVar_iff x pr.2).mp htv)
          refine Exists.intro (false, pr.1) (And.intro (by simp only [ruleVarEnv, hl, hflk])
            (And.intro (fun p hpm => ?_) (Or.inl (And.intro rfl
              (Exists.intro (by rw [hp]; exact i.isLt) (by simp only [hp]; exact haeq))))))
          rw [<- hordEq] at hpm
          exact List.mem_append_left _ (tupleParams_mem_flatMap lf false ext.childOrds pr.1 hiO p hpm)
  | none =>
      have hnotLkV : Not (Membership.mem (lookArgs.flatMap Term.varList) x) := fun hmV => by
        have hfa := find?_listWithIdx_none (termIsVar x) 0 lookArgs hflk (.var x)
          ((flat_args_varList_mem lookArgs hflLk x).mp hmV)
        rw [(termIsVar_iff x (.var x)).mpr rfl] at hfa; cases hfa
      have hxL := hwf.2.2.2.1 r hr x hxr
      rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hxL
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Term.varList_app, List.mem_append] at hxL
      have hxLR : Membership.mem ((leftArgs ++ rightArgs).flatMap Term.varList) x := by
        rw [List.flatMap_append, List.mem_append]
        cases hxL with
        | inl h12 => cases h12 with | inl hL => exact Or.inl hL | inr hM => exact False.elim (hnotLkV hM)
        | inr hR => exact Or.inr hR
      have hflLR : (leftArgs ++ rightArgs).all Term.isVar = true := by
        rw [List.all_append, Bool.and_eq_true]; exact And.intro hflL hflR
      have hmemLR := (flat_args_varList_mem _ hflLR x).mp hxLR
      have hgt := deep_rhs_var_gt_ord lf.sym lf.orderBound hwf hl hr hxr hmemLR
      rw [hroot] at hgt
      have hmemPar : Membership.mem (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs) (.var x) := by
        simp only [List.mem_append]; cases List.mem_append.mp hmemLR with
        | inl hL => exact Or.inl (Or.inl hL) | inr hR => exact Or.inr hR
      match find?_listWithIdx_complete (termIsVar x) 0
          (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs) (.var x) hmemPar
          ((termIsVar_iff x (.var x)).mpr rfl) with
      | Exists.intro pr hpr =>
          match find?_listWithIdx_some (termIsVar x) 0 _ pr hpr,
              flat_findVar_order_at lf.sym hParOrd hpr with
          | And.intro htv (Exists.intro i (And.intro hi1 hi2)), Exists.intro hiO hordEq =>
              have hp : pr.1 = i.1 := hi1.trans (Nat.zero_add i.1)
              have haeq : (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs)[i.1]'i.isLt = .var x :=
                hi2.trans ((termIsVar_iff x pr.2).mp htv)
              refine Exists.intro (true, pr.1) (And.intro (by simp only [ruleVarEnv, hl, hflk, hpr])
                (And.intro (fun p hpm => ?_) (Or.inr (And.intro rfl
                  (Exists.intro (by rw [hp]; exact i.isLt) (by simp only [hp]; exact haeq))))))
              rw [<- hordEq] at hpm
              exact List.mem_append_right _ (List.mem_flatMap.mpr
                (Exists.intro (pr.1, parent.ext.childOrds[pr.1]'hiO)
                  (And.intro (List.mem_filter.mpr (And.intro
                    ((mem_listWithIdx_iff 0 parent.ext.childOrds pr.1 _).mpr
                      (Exists.intro pr.1 (Exists.intro hiO (And.intro (Nat.zero_add _).symm rfl))))
                    (decide_eq_true (by rw [hordEq]; exact hgt)))) hpm)))

/-- Well-formedness of `baseHORSRule lf ext` for every valid extended letter `ext`. -/
theorem baseHORSRule_wf {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (hflat : LocFreeIsFlat lf)
    (ext : ExtLetter Sigma) (hext : Membership.mem (allExtLetters lf) ext) :
    ((baseHORSRule lf ext).params.map Prod.fst).Nodup /\
    aotpsHORSTy lf (baseHORSRule lf ext).nt =
      STy.arrList ((baseHORSRule lf ext).params.map Prod.snd) .base /\
    AppTermHasType (aotpsHORSTy lf) (paramCtx (baseHORSRule lf ext).params)
      (baseHORSRule lf ext).rhs .base := by
  dsimp only [baseHORSRule]
  have hnd : (((listWithIdx 0 ext.childOrds).flatMap
      (fun pr => tupleParams lf false pr.1 pr.2)).map Prod.fst).Nodup :=
    (nodup_flatMap_tupleParams lf false (listWithIdx 0 ext.childOrds)
      (listWithIdx_fst_nodup 0 ext.childOrds).1).1
  refine And.intro hnd (And.intro (by dsimp only [aotpsHORSTy]; rw [flatMap_tupleParams_snd]) ?_)
  rw [<- List.length_append]
  refine const_appL_hasType false _ (fun m hm => ?_)
  cases List.mem_append.mp hm with
  | inl hmR =>
      match List.mem_map.mp hmR with
      | Exists.intro rl (And.intro hrlf hmEq) =>
          subst hmEq; rw [List.mem_filter] at hrlf
          have hwf := lf.rules_wf rl hrlf.1; have hfl := hflat rl hrlf.1; have hmat := hrlf.2
          refine encRuleRhs_hasType lf rl hwf _ hnd (fun x hx => ?_)
          cases hl : rl.lhs with
          | deep _ _ _ _ _ => rw [rlMatchesShallow, hl] at hmat; cases hmat
          | shallow a args =>
              rw [rlMatchesShallow, hl, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hmat
              rw [hl, RuleLHS.isFlat] at hfl
              match hx with
              | Exists.intro r (And.intro hr hxr) =>
                  match ruleVarEnv_shallow_spec lf hwf hl hfl hmat.2 hr hxr with
                  | Exists.intro i (Exists.intro _ (And.intro _ (And.intro henv (And.intro _ hmem)))) =>
                      exact Exists.intro (false, i) (And.intro (by rw [<- hl]; exact henv) hmem)
  | inr hmD =>
      match List.mem_map.mp hmD with
      | Exists.intro pr (And.intro hpr hmEq) =>
          subst hmEq
          match (mem_listWithIdx_iff 0 ext.childOrds pr.1 pr.2).mp hpr with
          | Exists.intro i (Exists.intro hi (And.intro hpi hget)) =>
              simp only [Nat.zero_add] at hpi
              let sb : SigmaBar Sigma := { ext := ext, iHat := pr.1 }
              have hval : ext.IsValid lf := (mem_allExtLetters_iff lf ext).mp hext
              have hget' : sb.ext.childOrds[sb.iHat]'(by dsimp only [sb]; rw [hpi]; exact hi) = pr.2 := by
                dsimp only [sb]; simp only [hpi]; exact hget
              have hsb : Membership.mem (sigmaBar lf pr.2) sb :=
                (mem_sigmaBar_iff lf pr.2 sb).mpr (And.intro hval (Exists.intro _ hget'))
              have hpWait : Membership.mem ((listWithIdx 0 ext.childOrds).flatMap
                  (fun q => tupleParams lf false q.1 q.2))
                  ({ isY := false, argIdx := pr.1, comp := .wait sb }, alphaGt lf ext pr.2) :=
                List.mem_flatMap.mpr (Exists.intro pr (And.intro hpr
                  (List.mem_cons_of_mem _ (List.mem_map.mpr (Exists.intro sb (And.intro hsb rfl))))))
              have hfn : AppTermHasType (aotpsHORSTy lf)
                  (paramCtx ((listWithIdx 0 ext.childOrds).flatMap (fun q => tupleParams lf false q.1 q.2)))
                  (.var { isY := false, argIdx := pr.1, comp := .wait sb })
                  (STy.arrList ((((listWithIdx 0 ext.childOrds).filter
                    (fun q => decide (pr.2 < q.2))).flatMap
                      (fun q => tupleParams lf false q.1 q.2)).map Prod.snd) .base) := by
                rw [flatMap_filter_tupleParams_snd,
                  <- alphaGtArgs_eq_flatMap lf ext.childOrds pr.2 (fun o ho => (hval.2 o ho).2)]
                exact AppTermHasType.var (paramCtx_lookup _ _ _ hnd hpWait)
              have hvars := listRel_var_hasType (ntTy := aotpsHORSTy lf) hnd
                (((listWithIdx 0 ext.childOrds).filter (fun q => decide (pr.2 < q.2))).flatMap
                  (fun q => tupleParams lf false q.1 q.2))
                (fun p hp => by
                  match List.mem_flatMap.mp hp with
                  | Exists.intro q (And.intro hq hqp) =>
                      exact List.mem_flatMap.mpr
                        (Exists.intro q (And.intro (List.mem_filter.mp hq).1 hqp)))
              rw [List.map_flatMap] at hvars
              exact appL_hasType hfn hvars

/-- Well-formedness of `waitHORSRule lf ext parent` for valid `ext` and `parent`. -/
theorem waitHORSRule_wf {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (hflat : LocFreeIsFlat lf)
    (ext : ExtLetter Sigma)
    (parent : SigmaBar Sigma) (hpar : Membership.mem (sigmaBar lf (lf.sym.ord ext.sym)) parent) :
    ((waitHORSRule lf ext parent).params.map Prod.fst).Nodup /\
    aotpsHORSTy lf (waitHORSRule lf ext parent).nt =
      STy.arrList ((waitHORSRule lf ext parent).params.map Prod.snd) .base /\
    AppTermHasType (aotpsHORSTy lf) (paramCtx (waitHORSRule lf ext parent).params)
      (waitHORSRule lf ext parent).rhs .base := by
  dsimp only [waitHORSRule]
  have hvalP := ((mem_sigmaBar_iff lf (lf.sym.ord ext.sym) parent).mp hpar).1
  have hndX := nodup_flatMap_tupleParams lf false (listWithIdx 0 ext.childOrds)
    (listWithIdx_fst_nodup 0 ext.childOrds).1
  have hndY := nodup_flatMap_tupleParams lf true
    ((listWithIdx 0 parent.ext.childOrds).filter (fun pr => decide (lf.sym.ord ext.sym < pr.2)))
    (nodup_filter_listWithIdx_fst _ 0 parent.ext.childOrds)
  have hnd : ((((listWithIdx 0 ext.childOrds).flatMap (fun pr => tupleParams lf false pr.1 pr.2)) ++
      (((listWithIdx 0 parent.ext.childOrds).filter (fun pr => decide (lf.sym.ord ext.sym < pr.2))).flatMap
        (fun pr => tupleParams lf true pr.1 pr.2))).map Prod.fst).Nodup := by
    rw [List.map_append]; refine List.nodup_append.mpr (And.intro hndX.1 (And.intro hndY.1 ?_))
    intro v1 hv1 v2 hv2 heq; subst heq
    have hf1 := hndX.2 v1 hv1; have hf2 := hndY.2 v1 hv2; rw [hf1] at hf2; cases hf2
  refine And.intro hnd (And.intro ?_ ?_)
  . dsimp only [aotpsHORSTy]; rw [List.map_append, STy.arrList_append, flatMap_tupleParams_snd,
      flatMap_filter_tupleParams_snd]; unfold alphaGt
    rw [alphaGtArgs_eq_flatMap lf parent.ext.childOrds (lf.sym.ord ext.sym) (fun o ho => (hvalP.2 o ho).2)]
  . refine const_appL_hasType false _ (fun m hm => ?_)
    match List.mem_map.mp hm with
    | Exists.intro rl (And.intro hrlf hmEq) =>
        subst hmEq; rw [List.mem_filter] at hrlf
        have hwf := lf.rules_wf rl hrlf.1; have hfl := hflat rl hrlf.1; have hmat := hrlf.2
        refine encRuleRhs_hasType lf rl hwf _ hnd (fun x hx => ?_)
        cases hl : rl.lhs with
        | shallow _ _ => rw [rlMatchesDeep, hl] at hmat; cases hmat
        | deep b leftArgs lookRoot lookArgs rightArgs =>
            rw [rlMatchesDeep, hl] at hmat; simp only [Bool.and_eq_true, beq_iff_eq] at hmat
            rw [hl, RuleLHS.isFlat, Bool.and_eq_true, Bool.and_eq_true] at hfl
            match hx with
            | Exists.intro r (And.intro hr hxr) =>
                match ruleVarEnv_deep_spec lf hwf hl hfl.1.1 hfl.1.2 hfl.2
                    hmat.1.1.2 hmat.1.2 hmat.2 hr hxr with
                | Exists.intro pr (And.intro henv (And.intro hmem _)) =>
                    exact Exists.intro pr (And.intro (by rw [<- hl]; exact henv) hmem)

/-- Compiled order-`n` alternating HORS from any flat positive-order location-free AOTPS. -/
def aotpsToAHORS {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (hflat : LocFreeIsFlat lf) (hpos : LocFreeOrderPositive lf) :
    AHORS Sigma where
  orderBound := lf.orderBound
  level_pos := hpos.1
  ntTy := aotpsHORSTy lf
  nt_level_le := aotpsHORSTy_level_le lf hpos
  rules := aotpsHORSRules lf
  rules_wf := fun rl hrl => by
    dsimp only [aotpsHORSRules] at hrl
    cases List.mem_append.mp hrl with
    | inl hB =>
        match List.mem_map.mp hB with
        | Exists.intro ext (And.intro hext hEq) =>
            subst hEq; exact baseHORSRule_wf lf hflat ext hext
    | inr hW =>
        match List.mem_flatMap.mp hW with
        | Exists.intro ext (And.intro _ hm) =>
            match List.mem_map.mp hm with
            | Exists.intro par (And.intro hpar hEq) =>
                subst hEq; exact waitHORSRule_wf lf hflat ext par hpar

end PNP.ClementePSW15
