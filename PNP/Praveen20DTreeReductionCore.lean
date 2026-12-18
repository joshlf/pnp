/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Praveen20SSRTConstructionCore

/-!
# Dependency Tree Shortening and Trimming (Praveen 2020)

Formalizes dependency tree shortening and simultaneous trimming (`Definitions 26-28`,
`Proposition 29`, `Lemmas 27, 30`) from Section 4.3 and Appendix C.3 of:
- M. Praveen, *"What You Must Remember When Transforming Datawords"*, *FSTTCS 2020* (*LIPIcs*
  Vol. 182, pp. 55:1-55:14, `doi:10.4230/LIPIcs.FSTTCS.2020.55`) and full version
  `arXiv:2005.02596v2`.

## Main Contents

1. **Dependency Tree Shortening (`Definition 26`, `Lemma 27`, Handshaking & Depth Bound):**
   - `inlinePref`, `isShortenEligible`, `shortenAt`, `shortenStep`, `shortenLoop`, `shortenDTree`.
   - `shortenDTree_spec`, `lemma27_shortenAt_complete`, `lemma27_shortenDTree_complete`, and
     `shortenDTree_size_and_depth` establishing `|V(T')| <= 2 * K` and root distance `<= K`
     (including the `K = 1` boundary).
2. **Simultaneous Trimming (`Definition 28`, `Proposition 29`, `Lemma 30`):**
   - `TrimPiece`, `splitAtoms`, `piecesVarRuns`, `nodeAllVarRuns`, `blockVarRunOffset`,
     `numberPieces`, `trimDTree`, and simultaneous copyless variable update `trimUd`.
   - `prop29_trim_complete`, `lemma30_reduce_isReduced`, and `lemma30_reduce_complete`.
-/

set_option autoImplicit false

namespace PNP.Praveen20

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Dependency Tree Shortening (`Definition 26`, `Lemma 27`, Size & Depth Bounds) -/

section DependencyTreeShortening

-- Helper: swap two nested `foldl` sums over arbitrary lists.
private theorem foldl_add_swap {alpha beta : Type} (g : alpha -> beta -> Nat)
    (xs : List alpha) (ys : List beta) :
    xs.foldl (fun acc a => acc + ys.foldl (fun acc2 b => acc2 + g a b) 0) 0 =
      ys.foldl (fun acc2 b => acc2 + xs.foldl (fun acc a => acc + g a b) 0) 0 := by
  induction xs with
  | nil =>
      simp only [List.foldl_nil]
      have hrew : (fun acc2 (_ : beta) => acc2 + 0) = (fun acc2 (_ : beta) => acc2 + 0) := rfl
      rw [foldl_add_zero ys]
  | cons a xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init (fun x => ys.foldl (fun acc2 b => acc2 + g x b) 0) xs _, ih]
      have hrew : (fun acc2 (b : beta) =>
          acc2 + xs.foldl (fun acc x => acc + g x b) (g a b)) =
          (fun acc2 b => acc2 + (g a b + xs.foldl (fun acc x => acc + g x b) 0)) := by
        funext acc2 b
        rw [foldl_add_init (fun x => g x b) xs (g a b)]
      rw [hrew, foldl_add_distrib]

-- Helper: `foldl` of a pointwise `0/1` indicator equals `(xs.filter p).length`.
private theorem foldl_add_indicator_eq_filter_length {alpha : Type} (p : alpha -> Bool)
    (xs : List alpha) :
    xs.foldl (fun acc a => acc + if p a then 1 else 0) 0 = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.filter_cons]
      rw [foldl_add_init (fun x => if p x then 1 else 0) xs _, ih]
      cases hp : p a with
      | false => simp
      | true =>
          simp only [ite_true, List.length_cons]
          exact Nat.add_comm 1 (xs.filter p).length

-- Helper: `foldl` of a constant `c` over `xs` equals `c * xs.length`.
private theorem foldl_add_const {alpha : Type} (c : Nat) (xs : List alpha) :
    xs.foldl (fun acc (_ : alpha) => acc + c) 0 = c * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_init (fun (_ : alpha) => c) xs c, ih, Nat.mul_succ, Nat.add_comm]

-- Helper: if `g a = h a` for every `a` in `xs`, their `foldl` sums agree.
private theorem foldl_add_congr {alpha : Type} (g h : alpha -> Nat) (xs : List alpha)
    (heq : forall a, LMem a xs -> g a = h a) :
    xs.foldl (fun acc a => acc + g a) 0 = xs.foldl (fun acc a => acc + h a) 0 :=
  Nat.le_antisymm
    (foldl_add_le g h xs (fun a ha => Nat.le_of_eq (heq a ha)))
    (foldl_add_le h g xs (fun a ha => Nat.le_of_eq (heq a ha).symm))

-- Helper: length of a `Nodup` list mapped injectively into `ys` is bounded by `ys.length`.
private theorem nodup_length_le_of_subset {alpha : Type} [DecidableEq alpha] :
    forall (xs ys : List alpha), xs.Nodup ->
      (forall a, LMem a xs -> LMem a ys) -> xs.length <= ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      have hnd' := List.nodup_cons.mp hnd
      have hx : LMem x ys := hsub x (List.mem_cons_self ..)
      have hrec := nodup_length_le_of_subset xs (ys.erase x) hnd'.2 (fun a ha => by
        have hne : Not (a = x) := fun h => hnd'.1 (by rw [<- h]; exact ha)
        exact (List.mem_erase_of_ne hne).mpr (hsub a (List.mem_cons_of_mem _ ha)))
      have hlen_er := List.length_erase_of_mem hx
      have hpos : 0 < ys.length := by
        cases ys with
        | nil => cases hx
        | cons _ _ => exact Nat.zero_lt_succ _
      have hys : ys.length = (ys.erase x).length + 1 := by
        rw [hlen_er]
        exact (Nat.sub_add_cancel hpos).symm
      rw [hys, List.length_cons]
      exact Nat.succ_le_succ hrec

-- Helper: `a <= 1` implies `a * b <= b`.
private theorem mul_le_right_of_le_one {a b : Nat} (ha : a <= 1) : a * b <= b := by
  have h := Nat.mul_le_mul_right b ha
  rwa [Nat.one_mul] at h

-- Helper: `a <= b + 1` implies `a - 1 <= b`.
private theorem sub_one_le_of_le_succ {a b : Nat} (h : a <= b + 1) : a - 1 <= b := by
  cases a with
  | zero => exact Nat.zero_le b
  | succ k => exact Nat.le_of_succ_le_succ h

/-- Replace each parent block reference `.pref j` in `mu` with `blU j`, preserving variables. -/
def inlinePref {K B : Nat} (blU : Fin B -> List (DAtom K B))
    (mu : List (DAtom K B)) : List (DAtom K B) :=
  mu.flatMap (fun a => match a with | .var x => [.var x] | .pref j => blU j)

/-- Check whether node `u` is a non-root active internal node with exactly one active child. -/
def isShortenEligible {K B : Nat} (T : DTree K B) (u : Fin (3 * K + 1)) : Bool :=
  (u != rootNode K) && T.active u && (T.leafCls u).isNone && ((dtreeChildren T u).length == 1)

/-- `Definition 26` (Single shortening step): splice out a single-child internal node `u` by
    re-attaching its sole child `v` directly to `u`'s parent `p` and inlining `T.bl u` into
    `T.bl v`. Leaves `T` unchanged if `u` is not shorten-eligible. -/
def shortenAt {K B : Nat} (T : DTree K B) (u : Fin (3 * K + 1)) : DTree K B :=
  if isShortenEligible T u then
    match dtreeChildren T u, T.parent u with
    | [v], some p =>
        { active := fun w => if w == u then false else T.active w
          parent := fun w => if w == u then none else if w == v then some p else T.parent w
          leafCls := fun w => if w == u then none else T.leafCls w
          bl := fun w i =>
            if w == u then []
            else if w == v then inlinePref (T.bl u) (T.bl v i)
            else T.bl w i }
    | _, _ => T
  else T

/-- Perform one shortening step on the first shorten-eligible node, if any exists. -/
def shortenStep {K B : Nat} (T : DTree K B) : DTree K B :=
  match (List.finRange (3 * K + 1)).find? (isShortenEligible T) with
  | none => T
  | some u => shortenAt T u

/-- Iterate `shortenStep` for `n` steps. -/
def shortenLoop {K B : Nat} : Nat -> DTree K B -> DTree K B
  | 0, T => T
  | n + 1, T => shortenLoop n (shortenStep T)

/-- Exhaustively shorten `T` (`3 * K + 1` iterations suffice since each splice removes one active
    node out of at most `3 * K + 1`). -/
def shortenDTree {K B : Nat} (T : DTree K B) : DTree K B :=
  shortenLoop (3 * K + 1) T

-- Helper: `countDVar` after `inlinePref`.
private theorem countDVar_inlinePref {K B : Nat} (blU : Fin B -> List (DAtom K B))
    (x : DVar K B) (mu : List (DAtom K B)) :
    countDVar x (inlinePref blU mu) =
      countDVar x mu +
        (List.finRange B).foldl (fun acc j => acc + countDPref j mu * countDVar x (blU j)) 0 := by
  induction mu with
  | nil =>
      change 0 = 0 + (List.finRange B).foldl (fun acc j => acc + countDPref j [] * countDVar x (blU j)) 0
      rw [Nat.zero_add]
      have hrew : (fun acc (j : Fin B) => acc + countDPref (K := K) j [] * countDVar x (blU j)) =
          (fun acc (_ : Fin B) => acc + 0) := by
        funext acc j; simp [countDPref]
      rw [hrew, foldl_add_zero]
  | cons a rest ih =>
      simp only [inlinePref, List.flatMap_cons]
      rw [countDVar_append]
      change countDVar x _ + countDVar x (inlinePref blU rest) = _
      rw [ih]
      cases a with
      | var y =>
          have hcp : forall j : Fin B, countDPref j (.var y :: rest) = countDPref j rest :=
            fun _ => rfl
          simp only [hcp]
          have hcv : countDVar x (.var y :: rest) = countDVar x [.var y] + countDVar x rest :=
            countDVar_append x [.var y] rest
          rw [hcv, Nat.add_assoc]
      | pref k =>
          have hcv : countDVar x (.pref k :: rest) = countDVar x rest := rfl
          have hcp : forall j : Fin B,
              countDPref j (.pref k :: rest) = (if j = k then 1 else 0) + countDPref j rest := by
            intro j
            simp only [countDPref, List.filter_cons]
            by_cases hjk : j = k
            . subst hjk
              simp only [beq_self_eq_true, ite_true, List.length_cons]
              exact Nat.add_comm _ 1
            . have hkj : (k == j) = false := beq_eq_false_iff_ne.mpr (fun h => hjk h.symm)
              simp only [hjk, hkj, Bool.false_eq_true, ite_false, Nat.zero_add]
          have hsum : (List.finRange B).foldl
              (fun acc j => acc + countDPref j (.pref k :: rest) * countDVar x (blU j)) 0 =
              countDVar x (blU k) +
                (List.finRange B).foldl (fun acc j => acc + countDPref j rest * countDVar x (blU j)) 0 := by
            have hrew : (fun acc (j : Fin B) =>
                acc + countDPref j (.pref k :: rest) * countDVar x (blU j)) =
                (fun acc j => acc + ((if j = k then countDVar x (blU k) else 0) +
                  countDPref j rest * countDVar x (blU j))) := by
              funext acc j
              rw [hcp j, Nat.add_mul]
              by_cases hjk : j = k
              . subst hjk; simp only [ite_true, Nat.one_mul]
              . simp only [eq_false hjk, ite_false, Nat.zero_mul]
            rw [hrew, foldl_add_distrib,
              foldl_add_ite_eq k (countDVar x (blU k)) (List.finRange B) (List.nodup_finRange B)]
            simp only [LMem, List.mem_finRange, ite_true]
          rw [hcv, hsum, Nat.add_left_comm]

-- Helper: `countDPref` after `inlinePref`.
private theorem countDPref_inlinePref {K B : Nat} (blU : Fin B -> List (DAtom K B))
    (k : Fin B) (mu : List (DAtom K B)) :
    countDPref k (inlinePref blU mu) =
      (List.finRange B).foldl (fun acc j => acc + countDPref j mu * countDPref k (blU j)) 0 := by
  induction mu with
  | nil =>
      change 0 = (List.finRange B).foldl (fun acc j => acc + countDPref j [] * countDPref k (blU j)) 0
      have hrew : (fun acc (j : Fin B) => acc + countDPref (K := K) j [] * countDPref k (blU j)) =
          (fun acc (_ : Fin B) => acc + 0) := by
        funext acc j; simp [countDPref]
      rw [hrew, foldl_add_zero]
  | cons a rest ih =>
      simp only [inlinePref, List.flatMap_cons]
      rw [countDPref_append]
      change countDPref k _ + countDPref k (inlinePref blU rest) = _
      rw [ih]
      cases a with
      | var y =>
          have h0 : countDPref k [.var y] = 0 := rfl
          have hcp : forall j : Fin B, countDPref j (.var y :: rest) = countDPref j rest :=
            fun _ => rfl
          simp only [h0, Nat.zero_add, hcp]
      | pref m =>
          have hcp : forall j : Fin B,
              countDPref j (.pref m :: rest) = (if j = m then 1 else 0) + countDPref j rest := by
            intro j
            simp only [countDPref, List.filter_cons]
            by_cases hjm : j = m
            . subst hjm
              simp only [beq_self_eq_true, ite_true, List.length_cons]
              exact Nat.add_comm _ 1
            . have hmj : (m == j) = false := beq_eq_false_iff_ne.mpr (fun h => hjm h.symm)
              simp only [hjm, hmj, Bool.false_eq_true, ite_false, Nat.zero_add]
          have hrew : (fun acc (j : Fin B) =>
              acc + countDPref j (.pref m :: rest) * countDPref k (blU j)) =
              (fun acc j => acc + ((if j = m then countDPref k (blU m) else 0) +
                countDPref j rest * countDPref k (blU j))) := by
            funext acc j
            rw [hcp j, Nat.add_mul]
            by_cases hjm : j = m
            . subst hjm; simp only [ite_true, Nat.one_mul]
            . simp only [eq_false hjm, ite_false, Nat.zero_mul]
          rw [hrew, foldl_add_distrib,
            foldl_add_ite_eq m (countDPref k (blU m)) (List.finRange B) (List.nodup_finRange B)]
          simp only [LMem, List.mem_finRange, ite_true]

-- Helper: `pathToRoot` always contains its starting node as head.
private theorem mem_pathToRoot_self {K : Nat}
    (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1))) (d : Nat) (u : Fin (3 * K + 1)) :
    LMem u (pathToRoot par d u) := by
  cases d with
  | zero => exact List.mem_cons_self ..
  | succ d' =>
      simp only [pathToRoot]
      by_cases hr : (u == rootNode K) = true
      . simp only [hr, ite_true]; exact List.mem_cons_self ..
      . simp only [hr, Bool.false_eq_true, ite_false]
        cases par u <;> exact List.mem_cons_self ..

-- Helper: `parent` of any non-root node reaching root is distinct from the node itself.
private theorem parent_ne_self_of_reachesRoot {K : Nat}
    (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1)))
    {d : Nat} {u p : Fin (3 * K + 1)} (hr : reachesRoot par d u = true)
    (hne : Not (u = rootNode K)) (hp : par u = some p) : Not (p = u) := by
  intro heq
  subst p
  have hnd := (pathToRoot_nodup_and_len par d u hr).1
  cases d with
  | zero => exact hne (beq_iff_eq.mp hr)
  | succ d' =>
      have hru : (u == rootNode K) = false := beq_eq_false_iff_ne.mpr hne
      have hpath : pathToRoot par (d' + 1) u = u :: pathToRoot par d' u := by
        simp only [pathToRoot, hru, Bool.false_eq_true, ite_false, hp]
      rw [hpath] at hnd
      exact (List.nodup_cons.mp hnd).1 (mem_pathToRoot_self par d' u)

-- Helper: a node reaching root cannot equal its grandparent.
private theorem grandparent_ne_self_of_reachesRoot {K : Nat}
    (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1)))
    {d : Nat} {v u p : Fin (3 * K + 1)} (hr : reachesRoot par d v = true)
    (hnev : Not (v = rootNode K)) (hneu : Not (u = rootNode K))
    (hv : par v = some u) (hu : par u = some p) : Not (p = v) := by
  intro heq
  subst p
  have hnd := (pathToRoot_nodup_and_len par d v hr).1
  cases d with
  | zero => exact hnev (beq_iff_eq.mp hr)
  | succ d1 =>
      have hrv : (v == rootNode K) = false := beq_eq_false_iff_ne.mpr hnev
      simp only [reachesRoot, hrv, Bool.false_eq_true, ite_false, hv] at hr
      cases d1 with
      | zero => exact hneu (beq_iff_eq.mp hr)
      | succ d2 =>
          have hru : (u == rootNode K) = false := beq_eq_false_iff_ne.mpr hneu
          have hpath : pathToRoot par (d2 + 1 + 1) v = v :: u :: pathToRoot par d2 v := by
            simp only [pathToRoot, hrv, hru, Bool.false_eq_true, ite_false, hv, hu]
          rw [hpath] at hnd
          exact (List.nodup_cons.mp hnd).1
            (List.mem_cons_of_mem u (mem_pathToRoot_self par d2 v))

-- Helper: `shortenAt` preserves `DTreeWF`, leaves, unrolling, and strictly decreases active count.
private theorem shortenAt_spec {K B : Nat} {T : DTree K B} (hwf : DTreeWF T)
    (u : Fin (3 * K + 1)) :
    let T' := shortenAt T u
    DTreeWF T' /\
    (isEmptyDTree T' <-> isEmptyDTree T) /\
    (forall w, T'.active w = true -> T.active w = true /\ T'.leafCls w = T.leafCls w) /\
    (forall w, T.active w = true -> (T.leafCls w).isSome = true ->
      T'.active w = true /\ T'.leafCls w = T.leafCls w) /\
    (forall w, T'.active w = true -> forall i : Fin B,
      urDTree T' w (T'.bl w i) = urDTree T w (T.bl w i)) /\
    (isShortenEligible T u = true ->
      (dtreeActiveNodes T').length + 1 = (dtreeActiveNodes T).length) := by
  intro T'
  by_cases helig : isShortenEligible T u = true
  . have hparts := helig
    simp only [isShortenEligible, Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none,
      beq_iff_eq] at hparts
    have hu_ne_root : Not (u = rootNode K) := hparts.1.1.1
    have hu_act : T.active u = true := hparts.1.1.2
    have hu_noleaf : T.leafCls u = none := hparts.1.2
    have hch_len : (dtreeChildren T u).length = 1 := hparts.2
    cases hch : dtreeChildren T u with
    | nil => rw [hch] at hch_len; cases hch_len
    | cons v rest =>
        cases rest with
        | cons _ _ => rw [hch] at hch_len; cases hch_len
        | nil =>
            cases hwf.2.2.2.2.2.1 u hu_act hu_ne_root with | intro p hp_spec =>
            have hp : T.parent u = some p := hp_spec.1
            have hp_act : T.active p = true := hp_spec.2
            have hT'_def : T' =
                { active := fun w => if w == u then false else T.active w
                  parent := fun w => if w == u then none else if w == v then some p else T.parent w
                  leafCls := fun w => if w == u then none else T.leafCls w
                  bl := fun w i =>
                    if w == u then []
                    else if w == v then inlinePref (T.bl u) (T.bl v i)
                    else T.bl w i } := by
              simp only [T', shortenAt, helig, ite_true, hch, hp]
            have hv_mem : LMem v (dtreeChildren T u) := by
              rw [hch]; exact List.mem_cons_self ..
            have hv_filt := List.mem_filter.mp hv_mem
            simp only [Bool.and_eq_true, beq_iff_eq] at hv_filt
            have hv_act : T.active v = true := hv_filt.2.1
            have hv_par : T.parent v = some u := hv_filt.2.2
            have hv_ne_root : Not (v = rootNode K) := fun h => by
              rw [h, hwf.2.1] at hv_par; cases hv_par
            have hu_ne_v : Not (u = v) :=
              parent_ne_self_of_reachesRoot T.parent (hwf.2.2.2.2.2.2.1 v hv_act) hv_ne_root hv_par
            have hv_ne_u : Not (v = u) := fun h => hu_ne_v h.symm
            have hp_ne_u : Not (p = u) :=
              parent_ne_self_of_reachesRoot T.parent (hwf.2.2.2.2.2.2.1 u hu_act) hu_ne_root hp
            have hp_ne_v : Not (p = v) :=
              grandparent_ne_self_of_reachesRoot T.parent (hwf.2.2.2.2.2.2.1 v hv_act)
                hv_ne_root hu_ne_root hv_par hp
            have honly_v : forall w, T.active w = true -> T.parent w = some u -> w = v := by
              intro w hw hpw
              have hm : LMem w (dtreeChildren T u) :=
                List.mem_filter.mpr (And.intro (List.mem_finRange w)
                  (Bool.and_eq_true _ _ |>.mpr (And.intro hw (beq_iff_eq.mpr hpw))))
              rw [hch] at hm
              exact List.mem_singleton.mp hm
            have hT'_not_empty : Not (isEmptyDTree T) := fun hem => by
              have ha := hem.2.1 u hu_ne_root
              rw [hu_act] at ha; cases ha
            have hT'_act_root : T'.active (rootNode K) = true := by
              rw [hT'_def]; dsimp only
              rw [beq_eq_false_iff_ne.mpr (fun h => hu_ne_root h.symm)]
              exact hwf.1
            have hT'_par_root : T'.parent (rootNode K) = none := by
              rw [hT'_def]; dsimp only
              rw [beq_eq_false_iff_ne.mpr (fun h => hu_ne_root h.symm),
                beq_eq_false_iff_ne.mpr (fun h => hv_ne_root h.symm)]
              exact hwf.2.1
            have hT'_leaf_root : T'.leafCls (rootNode K) = none := by
              rw [hT'_def]; dsimp only
              rw [beq_eq_false_iff_ne.mpr (fun h => hu_ne_root h.symm)]
              exact hwf.2.2.1
            have hT'_bl_root : forall i, T'.bl (rootNode K) i = [] := by
              intro i; rw [hT'_def]; dsimp only
              rw [beq_eq_false_iff_ne.mpr (fun h => hu_ne_root h.symm),
                beq_eq_false_iff_ne.mpr (fun h => hv_ne_root h.symm)]
              exact hwf.2.2.2.1 i
            have hT'_act_iff : forall w, T'.active w = true <-> T.active w = true /\ Not (w = u) := by
              intro w; rw [hT'_def]; dsimp only
              by_cases hwu : w = u
              . subst hwu; simp
              . simp [beq_eq_false_iff_ne.mpr hwu, hwu]
            have hT'_inact : forall w, T'.active w = false ->
                T'.parent w = none /\ T'.leafCls w = none /\ forall i, T'.bl w i = [] := by
              intro w hw
              rw [hT'_def] at hw |-
              dsimp only at hw |-
              by_cases hwu : w = u
              . subst hwu; simp
              . have hbeq_u : (w == u) = false := beq_eq_false_iff_ne.mpr hwu
                simp only [hbeq_u, Bool.false_eq_true, ite_false] at hw |-
                have hw_ne_v : Not (w = v) := fun h => by
                  rw [h, hv_act] at hw; cases hw
                have hbeq_v : (w == v) = false := beq_eq_false_iff_ne.mpr hw_ne_v
                simp only [hbeq_v, Bool.false_eq_true, ite_false]
                exact hwf.2.2.2.2.1 w hw
            have hT'_par_act : forall w, T'.active w = true -> Not (w = rootNode K) ->
                Exists fun q => T'.parent w = some q /\ T'.active q = true := by
              intro w hw hne
              have hw' := (hT'_act_iff w).mp hw
              by_cases hwv : w = v
              . subst hwv
                refine Exists.intro p (And.intro ?_ ((hT'_act_iff p).mpr (And.intro hp_act hp_ne_u)))
                rw [hT'_def]; dsimp only
                simp only [beq_eq_false_iff_ne.mpr hv_ne_u, Bool.false_eq_true, ite_false,
                  beq_self_eq_true, ite_true]
              . cases hwf.2.2.2.2.2.1 w hw'.1 hne with | intro q hq =>
                have hq_ne_u : Not (q = u) := fun h => by
                  rw [h] at hq; exact hwv (honly_v w hw'.1 hq.1)
                refine Exists.intro q (And.intro ?_ ((hT'_act_iff q).mpr (And.intro hq.2 hq_ne_u)))
                rw [hT'_def]; dsimp only
                simp only [beq_eq_false_iff_ne.mpr hw'.2, beq_eq_false_iff_ne.mpr hwv,
                  Bool.false_eq_true, ite_false, hq.1]
            have hT'_reach : forall d w, T'.active w = true ->
                reachesRoot T.parent d w = true -> reachesRoot T'.parent d w = true := by
              intro d
              induction d with
              | zero =>
                  intro w _ hr
                  have hwr : w = rootNode K := beq_iff_eq.mp hr
                  subst hwr; exact hr
              | succ d ih =>
                  intro w hw hr
                  by_cases hwr : w = rootNode K
                  . subst hwr; simp [reachesRoot]
                  . have hw' := (hT'_act_iff w).mp hw
                    have hbeq_r : (w == rootNode K) = false := beq_eq_false_iff_ne.mpr hwr
                    simp only [reachesRoot, hbeq_r, Bool.false_eq_true, ite_false] at hr |-
                    by_cases hwv : w = v
                    . subst w
                      rw [hv_par] at hr
                      have hpar'_v : T'.parent v = some p := by
                        rw [hT'_def]; dsimp only
                        simp only [beq_eq_false_iff_ne.mpr hv_ne_u, Bool.false_eq_true, ite_false,
                          beq_self_eq_true, ite_true]
                      rw [hpar'_v]
                      cases d with
                      | zero => exact absurd (beq_iff_eq.mp hr) hu_ne_root
                      | succ d' =>
                          simp only [reachesRoot, beq_eq_false_iff_ne.mpr hu_ne_root,
                            Bool.false_eq_true, ite_false, hp] at hr
                          have hp_act' : T'.active p = true :=
                            (hT'_act_iff p).mpr (And.intro hp_act hp_ne_u)
                          exact ih p hp_act' (reachesRoot_mono T.parent (Nat.le_succ d') hr)
                    . cases hwf.2.2.2.2.2.1 w hw'.1 hwr with | intro q hq =>
                      rw [hq.1] at hr
                      have hq_ne_u : Not (q = u) := fun h => by
                        rw [h] at hq; exact hwv (honly_v w hw'.1 hq.1)
                      have hpar'_w : T'.parent w = some q := by
                        rw [hT'_def]; dsimp only
                        simp only [beq_eq_false_iff_ne.mpr hw'.2, beq_eq_false_iff_ne.mpr hwv,
                          Bool.false_eq_true, ite_false, hq.1]
                      rw [hpar'_w]
                      exact ih q ((hT'_act_iff q).mpr (And.intro hq.2 hq_ne_u)) hr
            have hT'_reach3K : forall w, T'.active w = true ->
                reachesRoot T'.parent (3 * K) w = true := fun w hw =>
              hT'_reach (3 * K) w hw (hwf.2.2.2.2.2.2.1 w ((hT'_act_iff w).mp hw).1)
            have hleaves := hwf.2.2.2.2.2.2.2.1.resolve_left hT'_not_empty
            have hT'_leaves : (forall c : Fin K, Exists fun w =>
                T'.active w = true /\ T'.leafCls w = some c /\
                forall z, T'.active z = true -> T'.leafCls z = some c -> z = w) /\
                (forall w, T'.active w = true -> Not (w = rootNode K) ->
                  ((T'.leafCls w).isSome = true <-> dtreeChildren T' w = [])) := by
              constructor
              . intro c
                cases hleaves.1 c with | intro w hw =>
                have hw_ne_u : Not (w = u) := fun h => by
                  rw [h, hu_noleaf] at hw; cases hw.2.1
                have hw_act' : T'.active w = true := (hT'_act_iff w).mpr (And.intro hw.1 hw_ne_u)
                have hw_lc' : T'.leafCls w = some c := by
                  rw [hT'_def]; dsimp only
                  simp only [beq_eq_false_iff_ne.mpr hw_ne_u, Bool.false_eq_true, ite_false, hw.2.1]
                refine Exists.intro w (And.intro hw_act' (And.intro hw_lc' ?_))
                intro z hz hzl
                have hz' := (hT'_act_iff z).mp hz
                rw [hT'_def] at hzl; dsimp only at hzl
                simp only [beq_eq_false_iff_ne.mpr hz'.2, Bool.false_eq_true, ite_false] at hzl
                exact hw.2.2 z hz'.1 hzl
              . intro w hw hne
                have hw' := (hT'_act_iff w).mp hw
                have hlc_eq : T'.leafCls w = T.leafCls w := by
                  rw [hT'_def]; dsimp only
                  simp only [beq_eq_false_iff_ne.mpr hw'.2, Bool.false_eq_true, ite_false]
                rw [hlc_eq]
                have horig := hleaves.2 w hw'.1 hne
                refine Iff.trans horig ?_
                by_cases hwp : w = p
                . subst w
                  have hne1 : Not (dtreeChildren T p = []) := by
                    intro hemp
                    have hm : LMem u (dtreeChildren T p) :=
                      List.mem_filter.mpr (And.intro (List.mem_finRange u)
                        (Bool.and_eq_true _ _ |>.mpr (And.intro hu_act (beq_iff_eq.mpr hp))))
                    rw [hemp] at hm; cases hm
                  have hne2 : Not (dtreeChildren T' p = []) := by
                    intro hemp
                    have hpar'_v : T'.parent v = some p := by
                      rw [hT'_def]; dsimp only
                      simp only [beq_eq_false_iff_ne.mpr hv_ne_u, Bool.false_eq_true, ite_false,
                        beq_self_eq_true, ite_true]
                    have hm : LMem v (dtreeChildren T' p) :=
                      List.mem_filter.mpr (And.intro (List.mem_finRange v)
                        (Bool.and_eq_true _ _ |>.mpr
                          (And.intro ((hT'_act_iff v).mpr (And.intro hv_act hv_ne_u))
                            (beq_iff_eq.mpr hpar'_v))))
                    rw [hemp] at hm; cases hm
                  exact Iff.intro (fun h => absurd h hne1) (fun h => absurd h hne2)
                . have hch_eq : dtreeChildren T' w = dtreeChildren T w := by
                    unfold dtreeChildren
                    refine List.filter_congr (fun z _ => ?_)
                    rw [hT'_def]; dsimp only
                    by_cases hzu : z = u
                    . subst z
                      have hne_p : (T.parent u == some w) = false :=
                        beq_eq_false_iff_ne.mpr (fun h => by rw [hp] at h; exact hwp (Option.some.inj h).symm)
                      simp [hne_p]
                    . have hbeq_u : (z == u) = false := beq_eq_false_iff_ne.mpr hzu
                      simp only [hbeq_u, Bool.false_eq_true, ite_false]
                      by_cases hzv : z = v
                      . subst z
                        have hne_p : (some p == some w) = false :=
                          beq_eq_false_iff_ne.mpr (fun h => hwp (Option.some.inj h).symm)
                        have hne_u : (T.parent v == some w) = false :=
                          beq_eq_false_iff_ne.mpr (fun h => by rw [hv_par] at h; exact hw'.2 (Option.some.inj h).symm)
                        simp [hne_p, hne_u]
                      . simp only [beq_eq_false_iff_ne.mpr hzv, Bool.false_eq_true, ite_false]
                  rw [hch_eq]
            have hT'_var_le : forall x : DVar K B, countDVarTree T' x <= 1 := by
              intro x
              have hv_node_le : countDVarNode x (T'.bl v) <=
                  countDVarNode x (T.bl v) + countDVarNode x (T.bl u) := by
                have hblv : forall i : Fin B, T'.bl v i = inlinePref (T.bl u) (T.bl v i) := by
                  intro i; rw [hT'_def]; dsimp only
                  simp only [beq_eq_false_iff_ne.mpr hv_ne_u, Bool.false_eq_true, ite_false,
                    beq_self_eq_true, ite_true]
                unfold countDVarNode
                have hrew : (fun acc (i : Fin B) => acc + countDVar x (T'.bl v i)) =
                    (fun acc i => acc + (countDVar x (T.bl v i) +
                      (List.finRange B).foldl (fun acc2 j => acc2 + countDPref j (T.bl v i) *
                        countDVar x (T.bl u j)) 0)) := by
                  funext acc i; rw [hblv i, countDVar_inlinePref]
                rw [hrew, foldl_add_distrib]
                refine Nat.add_le_add_left ?_ _
                rw [foldl_add_swap (fun i j => countDPref j (T.bl v i) * countDVar x (T.bl u j))
                  (List.finRange B) (List.finRange B)]
                have hsum_j : forall j : Fin B,
                    (List.finRange B).foldl (fun acc i => acc + countDPref j (T.bl v i) *
                      countDVar x (T.bl u j)) 0 =
                    countDPrefNode j (T.bl v) * countDVar x (T.bl u j) := by
                  intro j
                  have hmul := foldl_add_mul_left (countDVar x (T.bl u j))
                    (fun i => countDPref j (T.bl v i)) (List.finRange B)
                  have hcomm : (fun acc (i : Fin B) => acc + countDPref j (T.bl v i) *
                      countDVar x (T.bl u j)) =
                      (fun acc i => acc + countDVar x (T.bl u j) * countDPref j (T.bl v i)) := by
                    funext acc i; rw [Nat.mul_comm]
                  rw [hcomm, hmul, Nat.mul_comm]
                  rfl
                rw [foldl_add_congr _ _ (List.finRange B) (fun j _ => hsum_j j)]
                exact foldl_add_le _ _ (List.finRange B) (fun j _ =>
                  mul_le_right_of_le_one (hwf.2.2.2.2.2.2.2.2.2 v hv_act j))
              let gOrig : Fin (3 * K + 1) -> Nat :=
                fun w => if T.active w then countDVarNode x (T.bl w) else 0
              let gMid : Fin (3 * K + 1) -> Nat :=
                fun w => if w = u then 0 else gOrig w
              let gNew : Fin (3 * K + 1) -> Nat :=
                fun w => if w = v then countDVarNode x (T'.bl v) else gMid w
              have hT'_eq : countDVarTree T' x = (List.finRange (3 * K + 1)).foldl (fun acc w => acc + gNew w) 0 := by
                unfold countDVarTree
                refine foldl_add_congr _ _ (List.finRange (3 * K + 1)) (fun w _ => ?_)
                by_cases hwv : w = v
                . subst w
                  have hv_act' : T'.active v = true := (hT'_act_iff v).mpr (And.intro hv_act hv_ne_u)
                  simp only [hv_act', ite_true, gNew]
                . by_cases hwu : w = u
                  . subst w
                    have hu_inact' : T'.active u = false := by rw [hT'_def]; simp
                    simp only [hu_inact', Bool.false_eq_true, ite_false, gNew, eq_false hu_ne_v, gMid,
                      ite_true]
                  . have hact_eq : T'.active w = T.active w := by
                      rw [hT'_def]; dsimp only
                      simp only [beq_eq_false_iff_ne.mpr hwu, Bool.false_eq_true, ite_false]
                    have hbl_eq : T'.bl w = T.bl w := by
                      funext i; rw [hT'_def]; dsimp only
                      simp only [beq_eq_false_iff_ne.mpr hwu, beq_eq_false_iff_ne.mpr hwv,
                        Bool.false_eq_true, ite_false]
                    simp only [hact_eq, hbl_eq, gNew, eq_false hwv, ite_false, gMid, eq_false hwu, gOrig]
              have hu_upd : (List.finRange (3 * K + 1)).foldl (fun acc w => acc + gMid w) 0 +
                  countDVarNode x (T.bl u) = countDVarTree T x := by
                have h0 := foldl_add_update (List.finRange (3 * K + 1)) (List.nodup_finRange _)
                  u (List.mem_finRange u) gOrig 0
                have hgu : gOrig u = countDVarNode x (T.bl u) := by simp [gOrig, hu_act]
                simpa [gMid, hgu, countDVarTree, gOrig] using h0
              have hv_upd : (List.finRange (3 * K + 1)).foldl (fun acc w => acc + gNew w) 0 +
                  countDVarNode x (T.bl v) =
                  (List.finRange (3 * K + 1)).foldl (fun acc w => acc + gMid w) 0 +
                    countDVarNode x (T'.bl v) := by
                have h0 := foldl_add_update (List.finRange (3 * K + 1)) (List.nodup_finRange _)
                  v (List.mem_finRange v) gMid (countDVarNode x (T'.bl v))
                have hgv : gMid v = countDVarNode x (T.bl v) := by
                  simp [gMid, eq_false hv_ne_u, gOrig, hv_act]
                simpa [gNew, hgv] using h0
              have hle_sum : countDVarTree T' x + countDVarNode x (T.bl v) <=
                  countDVarTree T x + countDVarNode x (T.bl v) := by
                rw [hT'_eq]
                have h1 : (List.finRange (3 * K + 1)).foldl (fun acc w => acc + gNew w) 0 +
                    countDVarNode x (T.bl v) =
                    (List.finRange (3 * K + 1)).foldl (fun acc w => acc + gMid w) 0 +
                      countDVarNode x (T'.bl v) := hv_upd
                rw [h1]
                have h2 : (List.finRange (3 * K + 1)).foldl (fun acc w => acc + gMid w) 0 +
                    countDVarNode x (T'.bl v) <=
                    (List.finRange (3 * K + 1)).foldl (fun acc w => acc + gMid w) 0 +
                      (countDVarNode x (T.bl v) + countDVarNode x (T.bl u)) :=
                  Nat.add_le_add_left hv_node_le _
                have h3 : (List.finRange (3 * K + 1)).foldl (fun acc w => acc + gMid w) 0 +
                    (countDVarNode x (T.bl v) + countDVarNode x (T.bl u)) =
                    countDVarTree T x + countDVarNode x (T.bl v) := by
                  rw [Nat.add_comm (countDVarNode x (T.bl v)) (countDVarNode x (T.bl u)),
                    <- Nat.add_assoc]
                  change ((List.finRange (3 * K + 1)).foldl (fun acc w => acc + gMid w) 0 +
                    countDVarNode x (T.bl u)) + countDVarNode x (T.bl v) = _
                  rw [hu_upd]
                rw [<- h3]
                exact h2
              exact Nat.le_trans (Nat.le_of_add_le_add_right hle_sum)
                (hwf.2.2.2.2.2.2.2.2.1 x)
            have hT'_pref_le : forall w, T'.active w = true ->
                forall k : Fin B, countDPrefNode k (T'.bl w) <= 1 := by
              intro w hw k
              have hw' := (hT'_act_iff w).mp hw
              by_cases hwv : w = v
              . subst w
                have hblv : forall i : Fin B, T'.bl v i = inlinePref (T.bl u) (T.bl v i) := by
                  intro i; rw [hT'_def]; dsimp only
                  simp only [beq_eq_false_iff_ne.mpr hv_ne_u, Bool.false_eq_true, ite_false,
                    beq_self_eq_true, ite_true]
                unfold countDPrefNode
                have hrew : (fun acc (i : Fin B) => acc + countDPref k (T'.bl v i)) =
                    (fun acc i => acc + (List.finRange B).foldl
                      (fun acc2 j => acc2 + countDPref j (T.bl v i) * countDPref k (T.bl u j)) 0) := by
                  funext acc i; rw [hblv i, countDPref_inlinePref]
                rw [hrew, foldl_add_swap (fun i j => countDPref j (T.bl v i) * countDPref k (T.bl u j))
                  (List.finRange B) (List.finRange B)]
                have hsum_j : forall j : Fin B,
                    (List.finRange B).foldl (fun acc i => acc + countDPref j (T.bl v i) *
                      countDPref k (T.bl u j)) 0 =
                    countDPrefNode j (T.bl v) * countDPref k (T.bl u j) := by
                  intro j
                  have hmul := foldl_add_mul_left (countDPref k (T.bl u j))
                    (fun i => countDPref j (T.bl v i)) (List.finRange B)
                  have hcomm : (fun acc (i : Fin B) => acc + countDPref j (T.bl v i) *
                      countDPref k (T.bl u j)) =
                      (fun acc i => acc + countDPref k (T.bl u j) * countDPref j (T.bl v i)) := by
                    funext acc i; rw [Nat.mul_comm]
                  rw [hcomm, hmul, Nat.mul_comm]
                  rfl
                rw [foldl_add_congr _ _ (List.finRange B) (fun j _ => hsum_j j)]
                refine Nat.le_trans (foldl_add_le _ _ (List.finRange B) (fun j _ =>
                  mul_le_right_of_le_one (hwf.2.2.2.2.2.2.2.2.2 v hv_act j))) ?_
                exact hwf.2.2.2.2.2.2.2.2.2 u hu_act k
              . have hbl_eq : T'.bl w = T.bl w := by
                  funext i; rw [hT'_def]; dsimp only
                  simp only [beq_eq_false_iff_ne.mpr hw'.2, beq_eq_false_iff_ne.mpr hwv,
                    Bool.false_eq_true, ite_false]
                rw [hbl_eq]
                exact hwf.2.2.2.2.2.2.2.2.2 w hw'.1 k
            have hwf' : DTreeWF T' :=
              And.intro hT'_act_root (And.intro hT'_par_root (And.intro hT'_leaf_root
                (And.intro hT'_bl_root (And.intro hT'_inact (And.intro hT'_par_act
                  (And.intro hT'_reach3K (And.intro (Or.inr hT'_leaves)
                    (And.intro hT'_var_le hT'_pref_le))))))))
            have hT'_not_empty' : Not (isEmptyDTree T') := fun hem => by
              have hv_act' : T'.active v = true := (hT'_act_iff v).mpr (And.intro hv_act hv_ne_u)
              have ha := hem.2.1 v hv_ne_root
              rw [hv_act'] at ha; cases ha
            have hur : forall d w, T'.active w = true -> reachesRoot T'.parent d w = true ->
                forall i : Fin B, urDTree T' w (T'.bl w i) = urDTree T w (T.bl w i) := by
              intro d
              induction d with
              | zero =>
                  intro w _ hr i
                  have hwr : w = rootNode K := beq_iff_eq.mp hr
                  subst hwr
                  rw [hT'_bl_root i, hwf.2.2.2.1 i]
                  rfl
              | succ d ih =>
                  intro w hw hr i
                  by_cases hwr : w = rootNode K
                  . subst hwr; rw [hT'_bl_root i, hwf.2.2.2.1 i]; rfl
                  . have hw' := (hT'_act_iff w).mp hw
                    have hbeq_r : (w == rootNode K) = false := beq_eq_false_iff_ne.mpr hwr
                    simp only [reachesRoot, hbeq_r, Bool.false_eq_true, ite_false] at hr
                    by_cases hwv : w = v
                    . subst w
                      have hpar'_v : T'.parent v = some p := by
                        rw [hT'_def]; dsimp only
                        simp only [beq_eq_false_iff_ne.mpr hv_ne_u, Bool.false_eq_true, ite_false,
                          beq_self_eq_true, ite_true]
                      rw [hpar'_v] at hr
                      have hp_act' : T'.active p = true :=
                        (hT'_act_iff p).mpr (And.intro hp_act hp_ne_u)
                      have hblv : T'.bl v i = inlinePref (T.bl u) (T.bl v i) := by
                        rw [hT'_def]; dsimp only
                        simp only [beq_eq_false_iff_ne.mpr hv_ne_u, Bool.false_eq_true, ite_false,
                          beq_self_eq_true, ite_true]
                      have hur_nu : forall nu : List (DAtom K B),
                          urDTree T' v nu = urDTree T u nu := by
                        intro nu
                        induction nu with
                        | nil => rfl
                        | cons a rest ihr =>
                            have hcons : a :: rest = [a] ++ rest := rfl
                            rw [hcons, urDTree_append, urDTree_append, ihr]
                            congr 1
                            cases a with
                            | var x => rw [urDTree_var, urDTree_var]
                            | pref k =>
                                rw [urDTree_pref T' hT'_par_root hpar'_v (hT'_reach3K v hw) k]
                                rw [urDTree_pref T hwf.2.1 hp (hwf.2.2.2.2.2.2.1 u hu_act) k]
                                exact ih p hp_act' hr k
                      have hur_mu : forall mu : List (DAtom K B),
                          urDTree T' v (inlinePref (T.bl u) mu) = urDTree T v mu := by
                        intro mu
                        induction mu with
                        | nil => rfl
                        | cons a rest ihr =>
                            have hcons : a :: rest = [a] ++ rest := rfl
                            simp only [inlinePref, List.flatMap_cons]
                            rw [urDTree_append, hcons, urDTree_append]
                            change urDTree T' v _ ++ urDTree T' v (inlinePref (T.bl u) rest) = _
                            rw [ihr]
                            congr 1
                            cases a with
                            | var x => rw [urDTree_var, urDTree_var]
                            | pref j =>
                                rw [hur_nu (T.bl u j)]
                                exact (urDTree_pref T hwf.2.1 hv_par
                                  (hwf.2.2.2.2.2.2.1 v hv_act) j).symm
                      rw [hblv]
                      exact hur_mu (T.bl v i)
                    . cases hwf.2.2.2.2.2.1 w hw'.1 hwr with | intro q hq =>
                      have hq_ne_u : Not (q = u) := fun h => by
                        rw [h] at hq; exact hwv (honly_v w hw'.1 hq.1)
                      have hpar'_w : T'.parent w = some q := by
                        rw [hT'_def]; dsimp only
                        simp only [beq_eq_false_iff_ne.mpr hw'.2, beq_eq_false_iff_ne.mpr hwv,
                          Bool.false_eq_true, ite_false, hq.1]
                      rw [hpar'_w] at hr
                      have hq_act' : T'.active q = true :=
                        (hT'_act_iff q).mpr (And.intro hq.2 hq_ne_u)
                      have hblw : T'.bl w i = T.bl w i := by
                        rw [hT'_def]; dsimp only
                        simp only [beq_eq_false_iff_ne.mpr hw'.2, beq_eq_false_iff_ne.mpr hwv,
                          Bool.false_eq_true, ite_false]
                      rw [hblw]
                      suffices hmu : forall mu : List (DAtom K B),
                          urDTree T' w mu = urDTree T w mu from hmu (T.bl w i)
                      intro mu
                      induction mu with
                      | nil => rfl
                      | cons a rest ihr =>
                          have hcons : a :: rest = [a] ++ rest := rfl
                          rw [hcons, urDTree_append, urDTree_append, ihr]
                          congr 1
                          cases a with
                          | var x => rw [urDTree_var, urDTree_var]
                          | pref j =>
                              rw [urDTree_pref T' hT'_par_root hpar'_w (hT'_reach3K w hw) j]
                              rw [urDTree_pref T hwf.2.1 hq.1 (hwf.2.2.2.2.2.2.1 w hw'.1) j]
                              exact ih q hq_act' hr j
            have hdec : (dtreeActiveNodes T').length + 1 = (dtreeActiveNodes T).length := by
              unfold dtreeActiveNodes
              rw [<- foldl_add_indicator_eq_filter_length, <- foldl_add_indicator_eq_filter_length]
              have hrew : (fun acc (w : Fin (3 * K + 1)) => acc + if T'.active w then 1 else 0) =
                  (fun acc w => acc + if w = u then 0 else if T.active w then 1 else 0) := by
                funext acc w; rw [hT'_def]; dsimp only
                by_cases hwu : w = u
                . subst hwu; simp
                . simp [beq_eq_false_iff_ne.mpr hwu, hwu]
              rw [hrew]
              have hupd := foldl_add_update (List.finRange (3 * K + 1)) (List.nodup_finRange _)
                u (List.mem_finRange u) (fun w => if T.active w then 1 else 0) 0
              simp only [hu_act, ite_true, Nat.add_zero] at hupd
              exact hupd
            refine And.intro hwf' (And.intro (Iff.intro (fun h => absurd h hT'_not_empty')
              (fun h => absurd h hT'_not_empty)) (And.intro ?_ (And.intro ?_ (And.intro ?_ (fun _ => hdec)))))
            . intro w hw
              have hw' := (hT'_act_iff w).mp hw
              refine And.intro hw'.1 ?_
              rw [hT'_def]; dsimp only
              simp only [beq_eq_false_iff_ne.mpr hw'.2, Bool.false_eq_true, ite_false]
            . intro w hw hlc
              have hw_ne_u : Not (w = u) := fun h => by
                rw [h, hu_noleaf] at hlc; cases hlc
              refine And.intro ((hT'_act_iff w).mpr (And.intro hw hw_ne_u)) ?_
              rw [hT'_def]; dsimp only
              simp only [beq_eq_false_iff_ne.mpr hw_ne_u, Bool.false_eq_true, ite_false]
            . intro w hw i
              exact hur (3 * K) w hw (hT'_reach3K w hw) i
  . have hT'_eq : T' = T := by simp only [T', shortenAt, eq_false helig, ite_false]
    rw [hT'_eq]
    exact And.intro hwf (And.intro Iff.rfl (And.intro (fun w hw => And.intro hw rfl)
      (And.intro (fun w hw _ => And.intro hw rfl)
        (And.intro (fun _ _ _ => rfl) (fun h => absurd h helig)))))

/-- `Lemma 27` (Single step): shortening `T` at any node `v` preserves `DTreeComplete` without
    changing the variable valuation `valVar`. -/
theorem lemma27_shortenAt_complete {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (B : Nat)
    {T : DTree CS.reps.length B} {valVar : DVar CS.reps.length B -> OriginWord Gamma D}
    {u : Dataword Sigma D} (hcomp : DTreeComplete E CS B T valVar u)
    (v : Fin (3 * CS.reps.length + 1)) :
    DTreeComplete E CS B (shortenAt T v) valVar u := by
  have hsp := shortenAt_spec hcomp.1 v
  dsimp only at hsp
  refine And.intro hsp.1 ?_
  rcases hcomp.2 with hnil | hne
  . exact Or.inl (And.intro hnil.1 (hsp.2.1.mpr hnil.2))
  . refine Or.inr (And.intro hne.1 (fun c => ?_))
    cases hne.2 c with | intro th hth =>
    have hact_lc := hsp.2.2.2.1 th hth.1 (by simp [hth.2.1])
    refine Exists.intro th (And.intro hact_lc.1 (And.intro (hact_lc.2.trans hth.2.1) (fun i => ?_)))
    rw [hsp.2.2.2.2.1 th hact_lc.1 i]
    exact hth.2.2 i

-- Helper: `shortenLoop n` preserves invariants and terminates once `n >= (dtreeActiveNodes T).length`.
private theorem shortenLoop_spec {K B : Nat} :
    forall (n : Nat) (T : DTree K B),
      DTreeWF T ->
      let T' := shortenLoop n T
      DTreeWF T' /\
      (isEmptyDTree T' <-> isEmptyDTree T) /\
      (forall w, T.active w = true -> (T.leafCls w).isSome = true ->
        T'.active w = true /\ T'.leafCls w = T.leafCls w) /\
      (forall w, T'.active w = true -> forall i : Fin B,
        urDTree T' w (T'.bl w i) = urDTree T w (T.bl w i)) /\
      ((dtreeActiveNodes T).length <= n -> forall w, isShortenEligible T' w = false)
  | 0, T, hwf => by
      refine And.intro hwf (And.intro Iff.rfl (And.intro (fun _ hw _ => And.intro hw rfl)
        (And.intro (fun _ _ _ => rfl) (fun hle w => ?_))))
      exfalso
      have hroot : LMem (rootNode K) (dtreeActiveNodes T) :=
        List.mem_filter.mpr (And.intro (List.mem_finRange _) hwf.1)
      cases hact : dtreeActiveNodes T with
      | nil => rw [hact] at hroot; cases hroot
      | cons _ _ => rw [hact] at hle; cases hle
  | n + 1, T, hwf => by
      dsimp only [shortenLoop]
      unfold shortenStep
      cases hf : (List.finRange (3 * K + 1)).find? (isShortenEligible T) with
      | none =>
          have hno : forall w, isShortenEligible T w = false := fun w =>
            Bool.eq_false_iff.mpr (List.find?_eq_none.mp hf w (List.mem_finRange w))
          have hih := shortenLoop_spec n T hwf
          dsimp only at hih
          have hfix : forall m : Nat, shortenLoop m T = T := by
            intro m
            induction m with
            | zero => rfl
            | succ m' ihm =>
                dsimp only [shortenLoop]
                unfold shortenStep
                rw [hf]
                exact ihm
          rw [hfix n]
          exact And.intro hwf (And.intro Iff.rfl (And.intro (fun _ hw _ => And.intro hw rfl)
            (And.intro (fun _ _ _ => rfl) (fun _ => hno))))
      | some u =>
          have helig : isShortenEligible T u = true :=
            List.find?_some (p := isShortenEligible T) hf
          have hsp := shortenAt_spec hwf u
          dsimp only at hsp
          have hih := shortenLoop_spec n (shortenAt T u) hsp.1
          dsimp only at hih
          refine And.intro hih.1 (And.intro (Iff.trans hih.2.1 hsp.2.1)
            (And.intro ?_ (And.intro ?_ ?_)))
          . intro w hw hlc
            have h1 := hsp.2.2.2.1 w hw hlc
            have h2 := hih.2.2.1 w h1.1 (by rw [h1.2]; exact hlc)
            exact And.intro h2.1 (h2.2.trans h1.2)
          . intro w hw i
            have hact_mid : (shortenAt T u).active w = true := by
              suffices hsub : forall (m : Nat) (T0 : DTree K B), DTreeWF T0 ->
                  forall z, (shortenLoop m T0).active z = true -> T0.active z = true from
                hsub n (shortenAt T u) hsp.1 w hw
              intro m
              induction m with
              | zero => intro _ _ _ hz; exact hz
              | succ m' ihm =>
                  intro T0 hwf0 z hz
                  dsimp only [shortenLoop] at hz
                  unfold shortenStep at hz
                  cases hf0 : (List.finRange (3 * K + 1)).find? (isShortenEligible T0) with
                  | none =>
                      rw [hf0] at hz
                      exact ihm T0 hwf0 z hz
                  | some u0 =>
                      rw [hf0] at hz
                      have hsp0 := shortenAt_spec hwf0 u0
                      dsimp only at hsp0
                      exact (hsp0.2.2.1 z (ihm (shortenAt T0 u0) hsp0.1 z hz)).1
            rw [hih.2.2.2.1 w hw i, hsp.2.2.2.2.1 w hact_mid i]
          . intro hle
            have hdec := hsp.2.2.2.2.2 helig
            have hle' : (dtreeActiveNodes (shortenAt T u)).length <= n := by
              rw [<- hdec] at hle
              exact Nat.le_of_succ_le_succ hle
            exact hih.2.2.2.2 hle'

/-- Exhaustive shortening `shortenDTree` preserves `DTreeWF`, emptiness, leaves, and unrolling,
    and eliminates every shorten-eligible single-child internal node. -/
theorem shortenDTree_spec {K B : Nat} {T : DTree K B} (hwf : DTreeWF T) :
    let T' := shortenDTree T
    DTreeWF T' /\
    (isEmptyDTree T' <-> isEmptyDTree T) /\
    (forall w, isShortenEligible T' w = false) /\
    (forall w, T.active w = true -> (T.leafCls w).isSome = true ->
      T'.active w = true /\ T'.leafCls w = T.leafCls w) /\
    (forall w, T'.active w = true -> forall i : Fin B,
      urDTree T' w (T'.bl w i) = urDTree T w (T.bl w i)) := by
  have hsp := shortenLoop_spec (3 * K + 1) T hwf
  dsimp only at hsp
  have hle : (dtreeActiveNodes T).length <= 3 * K + 1 := by
    have hsum := active_add_inactive_length T
    have h1 := Nat.le_add_right (dtreeActiveNodes T).length (dtreeInactiveNodes T).length
    rwa [hsum] at h1
  exact And.intro hsp.1 (And.intro hsp.2.1 (And.intro (hsp.2.2.2.2 hle)
    (And.intro hsp.2.2.1 hsp.2.2.2.1)))

/-- `Lemma 27`: exhaustive shortening `shortenDTree T` preserves `DTreeComplete` under the same
    variable valuation `valVar`. -/
theorem lemma27_shortenDTree_complete {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (B : Nat)
    {T : DTree CS.reps.length B} {valVar : DVar CS.reps.length B -> OriginWord Gamma D}
    {u : Dataword Sigma D} (hcomp : DTreeComplete E CS B T valVar u) :
    DTreeComplete E CS B (shortenDTree T) valVar u := by
  have hsp := shortenDTree_spec hcomp.1
  dsimp only at hsp
  refine And.intro hsp.1 ?_
  rcases hcomp.2 with hnil | hne
  . exact Or.inl (And.intro hnil.1 (hsp.2.1.mpr hnil.2))
  . refine Or.inr (And.intro hne.1 (fun c => ?_))
    cases hne.2 c with | intro th hth =>
    have hact_lc := hsp.2.2.2.1 th hth.1 (by simp [hth.2.1])
    refine Exists.intro th (And.intro hact_lc.1 (And.intro (hact_lc.2.trans hth.2.1) (fun i => ?_)))
    rw [hsp.2.2.2.2 th hact_lc.1 i]
    exact hth.2.2 i

-- Helper: any active non-root node reaching root gives an active child of `rootNode K`.
private theorem exists_root_child_of_reachesRoot {K B : Nat} {T : DTree K B} (hwf : DTreeWF T) :
    forall (d : Nat) (w : Fin (3 * K + 1)),
      T.active w = true -> Not (w = rootNode K) -> reachesRoot T.parent d w = true ->
      Exists fun ch => T.active ch = true /\ T.parent ch = some (rootNode K)
  | 0, w, _, hne, hr => absurd (beq_iff_eq.mp hr) hne
  | d + 1, w, hw, hne, hr => by
      simp only [reachesRoot, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ite_false] at hr
      cases hwf.2.2.2.2.2.1 w hw hne with | intro p hp =>
      rw [hp.1] at hr
      by_cases hpr : p = rootNode K
      . subst hpr; exact Exists.intro w (And.intro hw hp.1)
      . exact exists_root_child_of_reachesRoot hwf d p hp.2 hpr hr

-- Helper: every node on `pathToRoot T.parent d w` is active when `DTreeWF T` and `T.active w`.
private theorem pathToRoot_active_mem {K B : Nat} {T : DTree K B} (hwf : DTreeWF T) :
    forall (d : Nat) (w : Fin (3 * K + 1)), T.active w = true ->
      forall z, LMem z (pathToRoot T.parent d w) -> T.active z = true
  | 0, w, hw, z, hz => by
      simp only [pathToRoot, LMem, List.mem_singleton] at hz
      rw [hz]; exact hw
  | d + 1, w, hw, z, hz => by
      simp only [pathToRoot] at hz
      by_cases hwr : (w == rootNode K) = true
      . simp only [hwr, ite_true, LMem, List.mem_singleton] at hz
        rw [hz]; exact hw
      . simp only [hwr, Bool.false_eq_true, ite_false] at hz
        have hne : Not (w = rootNode K) := fun h => hwr (beq_iff_eq.mpr h)
        cases hwf.2.2.2.2.2.1 w hw hne with | intro p hp =>
        rw [hp.1] at hz
        rcases List.mem_cons.mp hz with rfl | htail
        . exact hw
        . exact pathToRoot_active_mem hwf d p hp.2 z htail

-- Helper: every non-head node `z` on `pathToRoot par d w` has a child on `pathToRoot par d w`.
private theorem pathToRoot_child_of_ne_head {K : Nat}
    (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1))) :
    forall (d : Nat) (w : Fin (3 * K + 1)), reachesRoot par d w = true ->
      forall z, LMem z (pathToRoot par d w) -> Not (z = w) ->
        Exists fun ch => LMem ch (pathToRoot par d w) /\ par ch = some z
  | 0, w, _, z, hz, hne => by
      simp only [pathToRoot, LMem, List.mem_singleton] at hz
      exact absurd hz hne
  | d + 1, w, hr, z, hz, hne => by
      by_cases hwr : (w == rootNode K) = true
      . simp only [pathToRoot, hwr, ite_true, LMem, List.mem_singleton] at hz
        exact absurd hz hne
      . simp only [reachesRoot, hwr, Bool.false_eq_true, ite_false] at hr
        cases hp : par w with
        | none => rw [hp] at hr; cases hr
        | some p =>
            rw [hp] at hr
            have hpath : pathToRoot par (d + 1) w = w :: pathToRoot par d p := by
              simp only [pathToRoot, hwr, Bool.false_eq_true, ite_false, hp]
            rw [hpath] at hz
            rcases List.mem_cons.mp hz with rfl | htail
            . exact absurd rfl hne
            . by_cases hzp : z = p
              . subst hzp
                exact Exists.intro w (And.intro (by rw [hpath]; exact List.mem_cons_self ..) hp)
              . cases pathToRoot_child_of_ne_head par d p hr z htail hzp with | intro ch hch =>
                exact Exists.intro ch (And.intro (by rw [hpath]; exact List.mem_cons_of_mem w hch.1) hch.2)

/-- Handshaking and depth bound on exhaustively shortened trees: whenever `0 < K` and `DTreeWF T`,
    `T' := shortenDTree T` has at most `2 * K` active nodes and every active node reaches
    `rootNode K` within at most `K` parent steps (including `K = 1`). -/
theorem shortenDTree_size_and_depth {K B : Nat} (hK : 0 < K) {T : DTree K B} (hwf : DTreeWF T) :
    let T' := shortenDTree T
    (dtreeActiveNodes T').length <= 2 * K /\
    (forall w, T'.active w = true -> reachesRoot T'.parent K w = true) := by
  intro T'
  have hsp := shortenDTree_spec hwf
  dsimp only at hsp
  have hwf' : DTreeWF T' := hsp.1
  have hno : forall w, isShortenEligible T' w = false := hsp.2.2.1
  by_cases hemp : isEmptyDTree T'
  . have hact_eq : (dtreeActiveNodes T').length = 1 := by
      unfold dtreeActiveNodes
      rw [<- foldl_add_indicator_eq_filter_length]
      have hrew : (fun acc (w : Fin (3 * K + 1)) => acc + if T'.active w then 1 else 0) =
          (fun acc w => acc + if w = rootNode K then 1 else 0) := by
        funext acc w
        by_cases hwr : w = rootNode K
        . subst hwr; simp [hemp.1]
        . simp [hemp.2.1 w hwr, hwr]
      rw [hrew, foldl_add_ite_eq (rootNode K) 1 (List.finRange (3 * K + 1)) (List.nodup_finRange _)]
      simp only [LMem, List.mem_finRange, ite_true]
    have h2K : 1 <= 2 * K := by
      rw [Nat.two_mul]
      exact Nat.le_trans hK (Nat.le_add_right K K)
    refine And.intro (by rw [hact_eq]; exact h2K) (fun w hw => ?_)
    by_cases hwr : w = rootNode K
    . subst hwr
      exact reachesRoot_mono T'.parent (Nat.zero_le K) (beq_iff_eq.mpr rfl)
    . rw [hemp.2.1 w hwr] at hw; cases hw
  . have hleaves := hwf'.2.2.2.2.2.2.2.1.resolve_left hemp
    let isLeafB : Fin (3 * K + 1) -> Bool := fun w => T'.active w && (T'.leafCls w).isSome
    let isIntB : Fin (3 * K + 1) -> Bool :=
      fun w => T'.active w && (w != rootNode K) && (T'.leafCls w).isNone
    let leafNodes := (List.finRange (3 * K + 1)).filter isLeafB
    let intNodes := (List.finRange (3 * K + 1)).filter isIntB
    have hleaf_len : leafNodes.length = K := by
      have hle1 : leafNodes.length <= K := by
        let mapped := (List.finRange K).map (findLeafOfCls T')
        have hlen_m : mapped.length = K := by simp [mapped]
        refine Nat.le_trans ?_ (Nat.le_of_eq hlen_m)
        refine nodup_length_le_of_subset leafNodes mapped ((List.nodup_finRange _).filter _) (fun w hw => ?_)
        have hf := (List.mem_filter.mp hw).2
        simp only [isLeafB, Bool.and_eq_true] at hf
        cases hlc : T'.leafCls w with
        | none => rw [hlc] at hf; cases hf.2
        | some c =>
            have hfl := findLeafOfCls_spec hwf' hemp c
            have hweq : w = findLeafOfCls T' c := hfl.2.2 w hf.1 hlc
            rw [hweq]
            exact List.mem_map.mpr (Exists.intro c (And.intro (List.mem_finRange c) rfl))
      have hle2 : K <= leafNodes.length := by
        let mapped := (List.finRange K).map (findLeafOfCls T')
        have hnd_m : mapped.Nodup := by
          refine nodup_map_of_inj_on (findLeafOfCls T') (List.finRange K) (List.nodup_finRange K)
            (fun c1 c2 _ _ heq => ?_)
          have h1 := (findLeafOfCls_spec hwf' hemp c1).2.1
          have h2 := (findLeafOfCls_spec hwf' hemp c2).2.1
          rw [heq, h2] at h1
          exact Option.some.inj h1.symm
        have hlen_m : mapped.length = K := by simp [mapped]
        refine Nat.le_trans (Nat.le_of_eq hlen_m.symm) ?_
        refine nodup_length_le_of_subset mapped leafNodes hnd_m (fun w hw => ?_)
        cases List.mem_map.mp hw with | intro c hc =>
        rw [<- hc.2]
        have hfl := findLeafOfCls_spec hwf' hemp c
        exact List.mem_filter.mpr (And.intro (List.mem_finRange _) (by simp [isLeafB, hfl.1, hfl.2.1]))
      exact Nat.le_antisymm hle1 hle2
    have hact_part : (dtreeActiveNodes T').length = 1 + (leafNodes.length + intNodes.length) := by
      unfold dtreeActiveNodes
      rw [<- foldl_add_indicator_eq_filter_length, <- foldl_add_indicator_eq_filter_length,
        <- foldl_add_indicator_eq_filter_length]
      have hpoint : forall w : Fin (3 * K + 1),
          (if T'.active w then 1 else 0) =
            (if w = rootNode K then 1 else 0) +
              ((if isLeafB w then 1 else 0) + (if isIntB w then 1 else 0)) := by
        intro w
        by_cases hwr : w = rootNode K
        . subst hwr; simp [hwf'.1, isLeafB, isIntB, hwf'.2.2.1]
        . have hne_b : (w != rootNode K) = true := bne_iff_ne.mpr hwr
          cases hact : T'.active w with
          | false => simp [hwr, isLeafB, isIntB, hact]
          | true =>
              cases hlc : T'.leafCls w with
              | none => simp [hwr, hne_b, isLeafB, isIntB, hact, hlc]
              | some c => simp [hwr, hne_b, isLeafB, isIntB, hact, hlc]
      rw [foldl_add_congr _ _ (List.finRange (3 * K + 1)) (fun w _ => hpoint w),
        foldl_add_distrib, foldl_add_distrib,
        foldl_add_ite_eq (rootNode K) 1 (List.finRange (3 * K + 1)) (List.nodup_finRange _)]
      simp only [LMem, List.mem_finRange, ite_true]
    have hedge_sum : (List.finRange (3 * K + 1)).foldl
        (fun acc u => acc + (dtreeChildren T' u).length) 0 =
        leafNodes.length + intNodes.length := by
      have hch_ind : forall u : Fin (3 * K + 1),
          (dtreeChildren T' u).length = (List.finRange (3 * K + 1)).foldl
            (fun acc v => acc + if T'.active v && (T'.parent v == some u) then 1 else 0) 0 := by
        intro u
        unfold dtreeChildren
        exact (foldl_add_indicator_eq_filter_length _ _).symm
      rw [foldl_add_congr _ _ (List.finRange (3 * K + 1)) (fun u _ => hch_ind u),
        foldl_add_swap (fun u v => if T'.active v && (T'.parent v == some u) then 1 else 0)
          (List.finRange (3 * K + 1)) (List.finRange (3 * K + 1))]
      have hinner : forall v : Fin (3 * K + 1),
          (List.finRange (3 * K + 1)).foldl
            (fun acc u => acc + if T'.active v && (T'.parent v == some u) then 1 else 0) 0 =
          (if isLeafB v then 1 else 0) + (if isIntB v then 1 else 0) := by
        intro v
        by_cases hvr : v = rootNode K
        . subst hvr
          have hrew : (fun acc (u : Fin (3 * K + 1)) =>
              acc + if T'.active (rootNode K) && (T'.parent (rootNode K) == some u) then 1 else 0) =
              (fun acc (_ : Fin (3 * K + 1)) => acc + 0) := by
            funext acc u; simp [hwf'.2.1]
          rw [hrew, foldl_add_zero]
          simp [isLeafB, isIntB, hwf'.2.2.1]
        . cases hact : T'.active v with
          | false =>
              have hrew : (fun acc (u : Fin (3 * K + 1)) =>
                  acc + if false && (T'.parent v == some u) then 1 else 0) =
                  (fun acc (_ : Fin (3 * K + 1)) => acc + 0) := by
                funext acc u; rfl
              rw [hrew, foldl_add_zero]
              simp [isLeafB, isIntB, hact]
          | true =>
              cases hwf'.2.2.2.2.2.1 v hact hvr with | intro p hp =>
              have hrew : (fun acc (u : Fin (3 * K + 1)) =>
                  acc + if true && (T'.parent v == some u) then 1 else 0) =
                  (fun acc u => acc + if u = p then 1 else 0) := by
                funext acc u
                by_cases hup : u = p
                . subst u; simp [hp.1]
                . have hne : (some p == some u) = false :=
                    beq_eq_false_iff_ne.mpr (fun h => hup (Option.some.inj h).symm)
                  simp [hp.1, hne, hup]
              rw [hrew, foldl_add_ite_eq p 1 (List.finRange (3 * K + 1)) (List.nodup_finRange _)]
              simp only [LMem, List.mem_finRange, ite_true]
              have hne_b : (v != rootNode K) = true := bne_iff_ne.mpr hvr
              cases hlc : T'.leafCls v with
              | none => simp [isLeafB, isIntB, hact, hne_b, hlc]
              | some _ => simp [isLeafB, isIntB, hact, hne_b, hlc]
      rw [foldl_add_congr _ _ (List.finRange (3 * K + 1)) (fun v _ => hinner v),
        foldl_add_distrib, foldl_add_indicator_eq_filter_length, foldl_add_indicator_eq_filter_length]
    have hroot_ch_pos : 1 <= (dtreeChildren T' (rootNode K)).length := by
      cases hleaves.1 (Fin.mk 0 hK) with | intro w hw =>
      have hw_ne_r : Not (w = rootNode K) := fun h => by
        rw [h, hwf'.2.2.1] at hw; cases hw.2.1
      cases exists_root_child_of_reachesRoot hwf' (3 * K) w hw.1 hw_ne_r
          (hwf'.2.2.2.2.2.2.1 w hw.1) with | intro ch hch =>
      have hm : LMem ch (dtreeChildren T' (rootNode K)) :=
        List.mem_filter.mpr (And.intro (List.mem_finRange ch)
          (Bool.and_eq_true _ _ |>.mpr (And.intro hch.1 (beq_iff_eq.mpr hch.2))))
      cases hcl : dtreeChildren T' (rootNode K) with
      | nil => rw [hcl] at hm; cases hm
      | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hint_ch_ge2 : forall w : Fin (3 * K + 1), isIntB w = true ->
        2 <= (dtreeChildren T' w).length := by
      intro w hw
      simp only [isIntB, Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at hw
      have hne_nil : Not (dtreeChildren T' w = []) := fun hemp' => by
        have his := (hleaves.2 w hw.1.1 hw.1.2).mpr hemp'
        rw [hw.2] at his; cases his
      have hne_one : Not ((dtreeChildren T' w).length = 1) := fun hone => by
        have hel := hno w
        have hne_b : (w != rootNode K) = true := bne_iff_ne.mpr hw.1.2
        simp only [isShortenEligible, hne_b, hw.1.1, hw.2, hone,
          Option.isNone_none, beq_self_eq_true, Bool.and_true] at hel
        cases hel
      cases hcl : dtreeChildren T' w with
      | nil => exact absurd hcl hne_nil
      | cons _ rest =>
          cases rest with
          | nil => exact absurd (by rw [hcl]; rfl) hne_one
          | cons _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    have hlower : 1 + 2 * intNodes.length <= leafNodes.length + intNodes.length := by
      rw [<- hedge_sum]
      have hlb_pt : forall w : Fin (3 * K + 1),
          (if w = rootNode K then 1 else 0) + (if isIntB w then 2 else 0) <=
            (dtreeChildren T' w).length := by
        intro w
        by_cases hwr : w = rootNode K
        . subst hwr
          simp only [ite_true, isIntB, bne_self_eq_false, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ite_false, Nat.add_zero]
          exact hroot_ch_pos
        . simp only [eq_false hwr, ite_false, Nat.zero_add]
          cases hi : isIntB w with
          | false => exact Nat.zero_le _
          | true => exact hint_ch_ge2 w hi
      have hsum_le := foldl_add_le
        (fun w => (if w = rootNode K then 1 else 0) + (if isIntB w then 2 else 0))
        (fun w => (dtreeChildren T' w).length) (List.finRange (3 * K + 1)) (fun w _ => hlb_pt w)
      rw [foldl_add_distrib,
        foldl_add_ite_eq (rootNode K) 1 (List.finRange (3 * K + 1)) (List.nodup_finRange _)] at hsum_le
      simp only [LMem, List.mem_finRange, ite_true] at hsum_le
      have h2int : (List.finRange (3 * K + 1)).foldl
          (fun acc w => acc + if isIntB w then 2 else 0) 0 = 2 * intNodes.length := by
        have hrew : (fun acc (w : Fin (3 * K + 1)) => acc + if isIntB w then 2 else 0) =
            (fun acc w => acc + 2 * if isIntB w then 1 else 0) := by
          funext acc w; cases isIntB w <;> rfl
        rw [hrew, foldl_add_mul_left, foldl_add_indicator_eq_filter_length]
      rw [h2int] at hsum_le
      exact hsum_le
    have hint_le : 1 + intNodes.length <= K := by
      rw [hleaf_len, Nat.two_mul, <- Nat.add_assoc] at hlower
      exact Nat.le_of_add_le_add_right hlower
    have hact_le : (dtreeActiveNodes T').length <= 2 * K := by
      rw [hact_part, hleaf_len, Nat.two_mul, <- Nat.add_assoc, Nat.add_comm 1 K, Nat.add_assoc]
      exact Nat.add_le_add_left hint_le K
    refine And.intro hact_le (fun w hw => ?_)
    by_cases hwr : w = rootNode K
    . subst hwr
      exact reachesRoot_mono T'.parent (Nat.zero_le K) (beq_iff_eq.mpr rfl)
    . have hreach := hwf'.2.2.2.2.2.2.1 w hw
      let P := pathToRoot T'.parent (3 * K) w
      have hP_nd : P.Nodup := (pathToRoot_nodup_and_len T'.parent (3 * K) w hreach).1
      let Pmid := P.filter (fun z => (z != w) && (z != rootNode K))
      have hPmid_sub : forall z, LMem z Pmid -> LMem z intNodes := by
        intro z hz
        have hf := List.mem_filter.mp hz
        simp only [Bool.and_eq_true, bne_iff_ne] at hf
        have hz_act : T'.active z = true := pathToRoot_active_mem hwf' (3 * K) w hw z hf.1
        cases pathToRoot_child_of_ne_head T'.parent (3 * K) w hreach z hf.1 hf.2.1 with
        | intro ch hch =>
            have hch_act : T'.active ch = true := pathToRoot_active_mem hwf' (3 * K) w hw ch hch.1
            have hch_mem : LMem ch (dtreeChildren T' z) :=
              List.mem_filter.mpr (And.intro (List.mem_finRange ch)
                (Bool.and_eq_true _ _ |>.mpr (And.intro hch_act (beq_iff_eq.mpr hch.2))))
            have hne_nil : Not (dtreeChildren T' z = []) := fun h0 => by rw [h0] at hch_mem; cases hch_mem
            have hnot_some : Not ((T'.leafCls z).isSome = true) := fun hs =>
              hne_nil ((hleaves.2 z hz_act hf.2.2).mp hs)
            have hnone : (T'.leafCls z).isNone = true := by
              cases hlc : T'.leafCls z with
              | none => rfl
              | some _ => exact absurd (by simp [hlc]) hnot_some
            exact List.mem_filter.mpr (And.intro (List.mem_finRange z)
              (by simp [isIntB, hz_act, bne_iff_ne.mpr hf.2.2, hnone]))
      have hPmid_le : Pmid.length <= intNodes.length :=
        nodup_length_le_of_subset Pmid intNodes (hP_nd.filter _) hPmid_sub
      have hP_le : P.length <= Pmid.length + 2 := by
        let Pend := P.filter (fun z => !((z != w) && (z != rootNode K)))
        have hPend_sub : forall z, LMem z Pend -> LMem z [w, rootNode K] := by
          intro z hz
          have hf := (List.mem_filter.mp hz).2
          by_cases hzw : z = w
          . rw [hzw]; exact List.mem_cons_self ..
          . by_cases hzr : z = rootNode K
            . rw [hzr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            . simp [bne_iff_ne.mpr hzw, bne_iff_ne.mpr hzr] at hf
        have hPend_le : Pend.length <= 2 :=
          nodup_length_le_of_subset Pend [w, rootNode K] (hP_nd.filter _) hPend_sub
        have hpart : Pmid.length + Pend.length = P.length := by
          have aux : forall (p : Fin (3 * K + 1) -> Bool) (xs : List (Fin (3 * K + 1))),
              (xs.filter p).length + (xs.filter (fun z => !p z)).length = xs.length := by
            intro p xs
            induction xs with
            | nil => rfl
            | cons a xs ih =>
                simp only [List.filter_cons, List.length_cons]
                cases p a with
                | true =>
                    simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
                      List.length_cons, Nat.succ_add]
                    exact congrArg Nat.succ ih
                | false =>
                    simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
                      List.length_cons, Nat.add_succ]
                    exact congrArg Nat.succ ih
          exact aux _ P
        rw [<- hpart]
        exact Nat.add_le_add_left hPend_le Pmid.length
      have hP_le_K1 : P.length <= K + 1 := by
        have h1 : P.length <= intNodes.length + 2 := Nat.le_trans hP_le (Nat.add_le_add_right hPmid_le 2)
        have h2 : intNodes.length + 2 = (1 + intNodes.length) + 1 := by
          rw [Nat.add_comm 1 intNodes.length, Nat.add_assoc]
        rw [h2] at h1
        exact Nat.le_trans h1 (Nat.add_le_add_right hint_le 1)
      exact reachesRoot_mono T'.parent (sub_one_le_of_le_succ hP_le_K1)
        (reachesRoot_of_pathToRoot_len T'.parent (3 * K) w hreach)

end DependencyTreeShortening

/-! ## Section 2: Simultaneous Trimming (`Definition 28`, `Proposition 29`, `Lemma 30`) -/

section DependencyTreeTrimming

/-- Piece of a block description after partitioning into maximal non-empty variable runs
    separated by parent block references `P_j`. -/
inductive TrimPiece (K B : Nat) : Type where
  -- Maximal non-empty contiguous run of data word variables.
  | varRun (xs : List (DVar K B))
  -- Single parent block reference `P_j`.
  | prefTok (j : Fin B)
  deriving DecidableEq, Repr

/-- Partition an atom list into alternating maximal non-empty `.var` runs and `.pref` tokens. -/
def splitAtoms {K B : Nat} : List (DAtom K B) -> List (TrimPiece K B)
  | [] => []
  | .pref j :: rest => .prefTok j :: splitAtoms rest
  | .var x :: rest =>
      match splitAtoms rest with
      | .varRun xs :: ps => .varRun (x :: xs) :: ps
      | ps => .varRun [x] :: ps

/-- Extract the list of maximal `.var` runs from a `TrimPiece` sequence. -/
def piecesVarRuns {K B : Nat} (ps : List (TrimPiece K B)) : List (List (DVar K B)) :=
  ps.filterMap (fun p => match p with | .varRun xs => some xs | .prefTok _ => none)

/-- Concatenate all maximal `.var` runs across all `B` blocks of a node `v`. -/
def nodeAllVarRuns {K B : Nat} (blV : Fin B -> List (DAtom K B)) : List (List (DVar K B)) :=
  (List.finRange B).flatMap (fun i => piecesVarRuns (splitAtoms (blV i)))

/-- Starting variable-slot offset for block `i : Fin B` of a node `v` during trimming. -/
def blockVarRunOffset {K B : Nat} (blV : Fin B -> List (DAtom K B)) (i : Fin B) : Nat :=
  ((List.finRange B).take i.val).foldl
    (fun acc j => acc + (piecesVarRuns (splitAtoms (blV j))).length) 0

/-- Replace each `.varRun` piece sequentially with a fresh local variable `(v, slot)`. -/
def numberPieces {K B : Nat} (hB : 0 < B) (v : Fin (3 * K + 1)) :
    Nat -> List (TrimPiece K B) -> List (DAtom K B)
  | _, [] => []
  | s, .prefTok j :: rest => .pref j :: numberPieces hB v s rest
  | s, .varRun _ :: rest =>
      let slot : Fin (B * B + B) :=
        if hs : s < B * B + B then Fin.mk s hs
        else Fin.mk 0 (Nat.lt_of_lt_of_le hB (Nat.le_add_left B (B * B)))
      .var (v, slot) :: numberPieces hB v (s + 1) rest

/-- `Definition 28` (Trimming of a dependency tree): replace every maximal non-parent `.var` run
    in each active node `v` by a fresh local variable `(v, slot)`. Preserves tree topology. -/
def trimDTree {K B : Nat} (hB : 0 < B) (T : DTree K B) : DTree K B where
  active := T.active
  parent := T.parent
  leafCls := T.leafCls
  bl := fun v i =>
    if T.active v then
      numberPieces hB v (blockVarRunOffset (T.bl v) i) (splitAtoms (T.bl v i))
    else []

/-- Simultaneous variable update for `Definition 28`: maps each local variable slot `(v, s)` to
    the list of old variables in the `s`-th non-parent block of node `v` (or `[]` if unused).
    Computing all slots simultaneously avoids sequential-overwrite clobbering. -/
def trimUd {K B : Nat} (T : DTree K B) (y : DVar K B) : List (DVar K B) :=
  if T.active y.1 then
    (nodeAllVarRuns (T.bl y.1)).getD y.2.val []
  else []

-- Helper: flatten a `TrimPiece` sequence back into raw `DAtom`s.
private def flattenPieces {K B : Nat} (ps : List (TrimPiece K B)) : List (DAtom K B) :=
  ps.flatMap (fun p => match p with | .varRun xs => xs.map .var | .prefTok j => [.pref j])

-- Helper: `flattenPieces (splitAtoms mu) = mu`.
private theorem flattenPieces_splitAtoms {K B : Nat} :
    forall mu : List (DAtom K B), flattenPieces (splitAtoms mu) = mu
  | [] => rfl
  | .pref j :: rest => by
      simp only [splitAtoms, flattenPieces, List.flatMap_cons, List.singleton_append]
      exact congrArg (List.cons (.pref j)) (flattenPieces_splitAtoms rest)
  | .var x :: rest => by
      have ih := flattenPieces_splitAtoms rest
      simp only [splitAtoms]
      cases hs : splitAtoms rest with
      | nil =>
          rw [hs] at ih
          simp only [flattenPieces, List.flatMap_cons, List.flatMap_nil, List.map_cons,
            List.map_nil, List.append_nil] at ih |-
          rw [<- ih]
      | cons p ps =>
          rw [hs] at ih
          cases p with
          | prefTok j =>
              simp only [flattenPieces, List.flatMap_cons, List.map_cons, List.map_nil,
                List.singleton_append]
              exact congrArg (List.cons (.var x)) ih
          | varRun xs =>
              simp only [flattenPieces, List.flatMap_cons, List.map_cons, List.cons_append] at ih |-
              exact congrArg (List.cons (.var x)) ih

-- Helper: total `.pref` atoms in `mu`.
private def totalPrefs {K B : Nat} (mu : List (DAtom K B)) : Nat :=
  (mu.filter (fun a => match a with | .pref _ => true | .var _ => false)).length

-- Helper: count of `.prefTok` pieces in `ps`.
private def countPrefToks {K B : Nat} (ps : List (TrimPiece K B)) : Nat :=
  (ps.filter (fun p => match p with | .prefTok _ => true | .varRun _ => false)).length

-- Helper: `ps.length = (piecesVarRuns ps).length + countPrefToks ps`.
private theorem pieces_length_split {K B : Nat} :
    forall ps : List (TrimPiece K B),
      ps.length = (piecesVarRuns ps).length + countPrefToks ps
  | [] => rfl
  | .varRun xs :: ps => by
      have ih := pieces_length_split ps
      simp only [List.length_cons, piecesVarRuns, List.filterMap_cons, countPrefToks,
        List.filter_cons, Bool.false_eq_true, ite_false, Nat.succ_add]
      exact congrArg Nat.succ ih
  | .prefTok j :: ps => by
      have ih := pieces_length_split ps
      simp only [List.length_cons, piecesVarRuns, List.filterMap_cons, countPrefToks,
        List.filter_cons, ite_true, Nat.add_succ]
      exact congrArg Nat.succ ih

-- Helper: `splitAtoms` preserves `.pref` count and bounds `.varRun` count by `totalPrefs + 0/1`.
private theorem splitAtoms_counts {K B : Nat} :
    forall mu : List (DAtom K B),
      countPrefToks (splitAtoms mu) = totalPrefs mu /\
      (piecesVarRuns (splitAtoms mu)).length <=
        totalPrefs mu + (match splitAtoms mu with | .varRun _ :: _ => 1 | _ => 0)
  | [] => And.intro rfl (Nat.le_refl 0)
  | .pref j :: rest => by
      have ih := splitAtoms_counts rest
      constructor
      . simp only [splitAtoms, countPrefToks, List.filter_cons, ite_true, List.length_cons,
          totalPrefs]
        exact congrArg Nat.succ ih.1
      . simp only [splitAtoms, piecesVarRuns, List.filterMap_cons, totalPrefs, List.filter_cons,
          ite_true, List.length_cons, Nat.add_zero]
        have hstep : (match splitAtoms rest with | .varRun _ :: _ => 1 | _ => 0) <= 1 := by
          cases splitAtoms rest with
          | nil => exact Nat.zero_le 1
          | cons p _ =>
              cases p with
              | varRun _ => exact Nat.le_refl 1
              | prefTok _ => exact Nat.zero_le 1
        exact Nat.le_trans ih.2 (Nat.add_le_add_left hstep _)
  | .var x :: rest => by
      have ih := splitAtoms_counts rest
      have htp : totalPrefs (.var x :: rest) = totalPrefs rest := rfl
      rw [htp]
      simp only [splitAtoms]
      cases hs : splitAtoms rest with
      | nil =>
          rw [hs] at ih
          simp only [countPrefToks, piecesVarRuns, List.filter_cons, List.filter_nil,
            List.filterMap_cons, List.filterMap_nil, List.length_nil, List.length_cons,
            Bool.false_eq_true, ite_false] at ih |-
          exact And.intro ih.1 (Nat.add_le_add_right ih.2 1)
      | cons p ps =>
          rw [hs] at ih
          cases p with
          | varRun xs =>
              simp only [countPrefToks, piecesVarRuns, List.filter_cons, List.filterMap_cons,
                List.length_cons, Bool.false_eq_true, ite_false] at ih |-
              exact ih
          | prefTok j =>
              simp only [countPrefToks, piecesVarRuns, List.filter_cons, List.filterMap_cons,
                List.length_cons, Bool.false_eq_true, ite_false, Nat.add_zero] at ih |-
              exact And.intro ih.1 (Nat.add_le_add_right ih.2 1)

-- Helper: `totalPrefs mu` equals the sum of `countDPref j mu` over `j : Fin B`.
private theorem totalPrefs_eq_foldl_countDPref {K B : Nat} :
    forall mu : List (DAtom K B),
      totalPrefs mu = (List.finRange B).foldl (fun acc j => acc + countDPref j mu) 0
  | [] => by
      simp only [totalPrefs, List.filter_nil, List.length_nil]
      have hrew : (fun acc (j : Fin B) => acc + countDPref (K := K) j []) =
          (fun acc (_ : Fin B) => acc + 0) := by
        funext acc j; rfl
      rw [hrew, foldl_add_zero]
  | .var x :: rest => totalPrefs_eq_foldl_countDPref rest
  | .pref k :: rest => by
      have ih := totalPrefs_eq_foldl_countDPref rest
      have htp : totalPrefs (.pref k :: rest) = 1 + totalPrefs rest := by
        simp only [totalPrefs, List.filter_cons, ite_true, List.length_cons]
        exact Nat.add_comm _ 1
      have hcp : forall j : Fin B,
          countDPref j (.pref k :: rest) = (if j = k then 1 else 0) + countDPref j rest := by
        intro j
        simp only [countDPref, List.filter_cons]
        by_cases hjk : j = k
        . subst hjk
          simp only [beq_self_eq_true, ite_true, List.length_cons]
          exact Nat.add_comm _ 1
        . have hkj : (k == j) = false := beq_eq_false_iff_ne.mpr (fun h => hjk h.symm)
          simp only [hjk, hkj, Bool.false_eq_true, ite_false, Nat.zero_add]
      rw [htp, ih, foldl_add_congr _ _ (List.finRange B) (fun j _ => hcp j), foldl_add_distrib,
        foldl_add_ite_eq k 1 (List.finRange B) (List.nodup_finRange B)]
      simp only [LMem, List.mem_finRange, ite_true]

-- Helper: length of `xs.flatMap f` equals the `foldl` sum of `(f a).length`.
private theorem length_flatMap_eq_foldl {alpha beta : Type} (f : alpha -> List beta) :
    forall xs : List alpha,
      (xs.flatMap f).length = xs.foldl (fun acc a => acc + (f a).length) 0
  | [] => rfl
  | a :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.foldl_cons, Nat.zero_add]
      rw [length_flatMap_eq_foldl f xs, foldl_add_init (fun x => (f x).length) xs (f a).length]

-- Helper: bounds on `splitAtoms` length and `nodeAllVarRuns` length from `countDPrefNode <= 1`.
private theorem trim_node_bounds {K B : Nat} (hB : 0 < B)
    (blV : Fin B -> List (DAtom K B)) (hpref : forall j : Fin B, countDPrefNode j blV <= 1) :
    (forall i : Fin B, (splitAtoms (blV i)).length <= 2 * B + 1) /\
    (nodeAllVarRuns blV).length <= B * B + B := by
  have hsum_tp : (List.finRange B).foldl (fun acc i => acc + totalPrefs (blV i)) 0 <= B := by
    rw [foldl_add_congr _ _ (List.finRange B) (fun i _ => totalPrefs_eq_foldl_countDPref (blV i)),
      foldl_add_swap (fun i j => countDPref j (blV i)) (List.finRange B) (List.finRange B)]
    have hle := foldl_add_le (fun j => countDPrefNode j blV) (fun _ => 1)
      (List.finRange B) (fun j _ => hpref j)
    rw [foldl_add_const 1 (List.finRange B), List.length_finRange, Nat.one_mul] at hle
    exact hle
  constructor
  . intro i
    have htp_le : totalPrefs (blV i) <= B :=
      Nat.le_trans (le_foldl_add (fun j => totalPrefs (blV j)) (List.finRange B) (List.mem_finRange i))
        hsum_tp
    have hc := splitAtoms_counts (blV i)
    have hvr_le : (piecesVarRuns (splitAtoms (blV i))).length <= totalPrefs (blV i) + 1 := by
      have h01 : (match splitAtoms (blV i) with | .varRun _ :: _ => 1 | _ => 0) <= 1 := by
        cases splitAtoms (blV i) with
        | nil => exact Nat.zero_le 1
        | cons p _ => cases p with | varRun _ => exact Nat.le_refl 1 | prefTok _ => exact Nat.zero_le 1
      exact Nat.le_trans hc.2 (Nat.add_le_add_left h01 _)
    rw [pieces_length_split (splitAtoms (blV i)), hc.1, Nat.two_mul]
    have h1 := Nat.add_le_add hvr_le (Nat.le_refl (totalPrefs (blV i)))
    have h2 : totalPrefs (blV i) + 1 + totalPrefs (blV i) =
        totalPrefs (blV i) + totalPrefs (blV i) + 1 := by
      rw [Nat.add_right_comm]
    rw [h2] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.add_le_add htp_le htp_le) 1)
  . unfold nodeAllVarRuns
    rw [length_flatMap_eq_foldl]
    have hstep : forall i : Fin B,
        (piecesVarRuns (splitAtoms (blV i))).length <= totalPrefs (blV i) + 1 := by
      intro i
      have hc := splitAtoms_counts (blV i)
      have h01 : (match splitAtoms (blV i) with | .varRun _ :: _ => 1 | _ => 0) <= 1 := by
        cases splitAtoms (blV i) with
        | nil => exact Nat.zero_le 1
        | cons p _ => cases p with | varRun _ => exact Nat.le_refl 1 | prefTok _ => exact Nat.zero_le 1
      exact Nat.le_trans hc.2 (Nat.add_le_add_left h01 _)
    have hsum1 : (List.finRange B).foldl (fun acc i => acc + (piecesVarRuns (splitAtoms (blV i))).length) 0 <=
        (List.finRange B).foldl (fun acc i => acc + (totalPrefs (blV i) + 1)) 0 :=
      foldl_add_le _ _ (List.finRange B) (fun i _ => hstep i)
    rw [foldl_add_distrib, foldl_add_const 1 (List.finRange B), List.length_finRange, Nat.one_mul] at hsum1
    have hsum2 : (List.finRange B).foldl (fun acc i => acc + (piecesVarRuns (splitAtoms (blV i))).length) 0 <=
        B + B := Nat.le_trans hsum1 (Nat.add_le_add_right hsum_tp B)
    have hBB : B <= B * B := by
      have h := Nat.mul_le_mul_right B hB
      rwa [Nat.one_mul] at h
    exact Nat.le_trans hsum2 (Nat.add_le_add_right hBB B)

-- Helper: split a list at index `k < xs.length`.
private theorem list_split_at {alpha : Type} :
    forall (xs : List alpha) (k : Nat) (hk : k < xs.length),
      xs = xs.take k ++ [xs[k]'hk] ++ xs.drop (k + 1)
  | [], _, hk => by cases hk
  | _ :: _, 0, _ => rfl
  | a :: xs, k + 1, hk => by
      simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (List.cons a) (list_split_at xs k (Nat.lt_of_succ_lt_succ hk))

-- Helper: `blockVarRunOffset` indexes directly into `nodeAllVarRuns`.
private theorem nodeAllVarRuns_getD_offset {K B : Nat} (blV : Fin B -> List (DAtom K B))
    (i : Fin B) :
    let off := blockVarRunOffset blV i
    let runs := piecesVarRuns (splitAtoms (blV i))
    off + runs.length <= (nodeAllVarRuns blV).length /\
    (forall (r : Nat) (hr : r < runs.length),
      (nodeAllVarRuns blV).getD (off + r) [] = runs[r]'hr) := by
  intro off runs
  let g : Fin B -> List (List (DVar K B)) := fun j => piecesVarRuns (splitAtoms (blV j))
  have hi_lt : i.val < (List.finRange B).length := by simp [i.isLt]
  have hsplit := list_split_at (List.finRange B) i.val hi_lt
  have hget_i : (List.finRange B)[i.val]'hi_lt = i := by
    apply Fin.ext; simp
  rw [hget_i] at hsplit
  have hflat : nodeAllVarRuns blV =
      ((List.finRange B).take i.val).flatMap g ++ runs ++
        ((List.finRange B).drop (i.val + 1)).flatMap g := by
    unfold nodeAllVarRuns
    conv => lhs; rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, g, runs]
  have hoff_len : (((List.finRange B).take i.val).flatMap g).length = off :=
    length_flatMap_eq_foldl g ((List.finRange B).take i.val)
  constructor
  . rw [hflat, List.length_append, List.length_append, hoff_len]
    exact Nat.le_add_right _ _
  . intro r hr
    have hlt_pre : off + r < (((List.finRange B).take i.val).flatMap g ++ runs).length := by
      rw [List.length_append, hoff_len]
      exact Nat.add_lt_add_left hr off
    have hlt_all : off + r < (nodeAllVarRuns blV).length := by
      rw [hflat, List.length_append]
      exact Nat.lt_of_lt_of_le hlt_pre (Nat.le_add_right _ _)
    simp only [List.getD, List.getElem?_eq_getElem hlt_all, Option.getD_some]
    have hge : (((List.finRange B).take i.val).flatMap g).length <= off + r := by
      rw [hoff_len]; exact Nat.le_add_right off r
    have hget1 : (nodeAllVarRuns blV)[off + r]'hlt_all =
        (((List.finRange B).take i.val).flatMap g ++ runs)[off + r]'hlt_pre := by
      conv => lhs; simp only [hflat]
      exact List.getElem_append_left hlt_pre
    rw [hget1, List.getElem_append_right hge]
    simp only [hoff_len, Nat.add_sub_cancel_left]

-- Helper: `numberPieces` preserves list length and produces only local variables `(v, _)`.
private theorem numberPieces_len_and_local {K B : Nat} (hB : 0 < B) (v : Fin (3 * K + 1)) :
    forall (s : Nat) (ps : List (TrimPiece K B)),
      (numberPieces hB v s ps).length = ps.length /\
      (forall a, LMem a (numberPieces hB v s ps) ->
        match a with | .var x => x.1 = v | .pref _ => True)
  | _, [] => And.intro rfl (fun _ h => by cases h)
  | s, .prefTok j :: rest => by
      have ih := numberPieces_len_and_local hB v s rest
      refine And.intro (congrArg Nat.succ ih.1) (fun a ha => ?_)
      rcases List.mem_cons.mp ha with rfl | htail
      . exact trivial
      . exact ih.2 a htail
  | s, .varRun _ :: rest => by
      have ih := numberPieces_len_and_local hB v (s + 1) rest
      refine And.intro (congrArg Nat.succ ih.1) (fun a ha => ?_)
      rcases List.mem_cons.mp ha with rfl | htail
      . exact rfl
      . exact ih.2 a htail

-- Helper: `countDPref` on `numberPieces` equals `countDPref` on `flattenPieces`.
private theorem countDPref_numberPieces {K B : Nat} (hB : 0 < B) (v : Fin (3 * K + 1)) (j : Fin B) :
    forall (s : Nat) (ps : List (TrimPiece K B)),
      countDPref j (numberPieces hB v s ps) = countDPref j (flattenPieces ps)
  | _, [] => rfl
  | s, .prefTok k :: rest => by
      have ih := countDPref_numberPieces hB v j s rest
      simp only [numberPieces, flattenPieces, List.flatMap_cons, List.singleton_append,
        countDPref, List.filter_cons] at ih |-
      by_cases hkj : (k == j) = true
      . simp only [hkj, ite_true, List.length_cons, ih]
      . simp only [hkj, Bool.false_eq_true, ite_false, ih]
  | s, .varRun xs :: rest => by
      have ih := countDPref_numberPieces hB v j (s + 1) rest
      have hzero : countDPref j (xs.map DAtom.var) = 0 := by
        clear ih
        induction xs with
        | nil => rfl
        | cons _ xs ihx => exact ihx
      simp only [numberPieces, flattenPieces, List.flatMap_cons]
      rw [countDPref_append, hzero, Nat.zero_add]
      exact ih

-- Helper: `countDVar x (numberPieces hB v s ps)` is `1` iff `x.1 = v` and `x.2.val in [s, s + len)`.
private theorem countDVar_numberPieces {K B : Nat} (hB : 0 < B) (v : Fin (3 * K + 1))
    (x : DVar K B) :
    forall (s : Nat) (ps : List (TrimPiece K B)),
      s + (piecesVarRuns ps).length <= B * B + B ->
      countDVar x (numberPieces hB v s ps) =
        if x.1 = v /\ s <= x.2.val /\ x.2.val < s + (piecesVarRuns ps).length then 1 else 0
  | s, [], _ => by
      have hnot : Not (x.1 = v /\ s <= x.2.val /\ x.2.val < s + 0) := fun h =>
        Nat.not_lt_of_ge h.2.1 (Nat.lt_of_lt_of_eq h.2.2 (Nat.add_zero s))
      simp only [numberPieces, piecesVarRuns, List.filterMap_nil, List.length_nil, countDVar,
        List.filter_nil, eq_false hnot, ite_false]
  | s, .prefTok j :: rest, hle => by
      exact countDVar_numberPieces hB v x s rest hle
  | s, .varRun xs :: rest, hle => by
      have hle' : (s + 1) + (piecesVarRuns rest).length <= B * B + B := by
        simp only [piecesVarRuns, List.filterMap_cons, List.length_cons] at hle
        rwa [Nat.add_succ, <- Nat.succ_add] at hle
      have hs_lt : s < B * B + B :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_add_right _ _)) hle'
      have ih := countDVar_numberPieces hB v x (s + 1) rest hle'
      have hcons : numberPieces hB v s (.varRun xs :: rest) =
          .var (v, Fin.mk s hs_lt) :: numberPieces hB v (s + 1) rest := by
        simp only [numberPieces, hs_lt, dite_true]
      rw [hcons]
      have hcv : countDVar x (.var (v, Fin.mk s hs_lt) :: numberPieces hB v (s + 1) rest) =
          (if (v, Fin.mk s hs_lt) = x then 1 else 0) + countDVar x (numberPieces hB v (s + 1) rest) := by
        simp only [countDVar, List.filter_cons]
        by_cases heq : (v, Fin.mk s hs_lt) = x
        . simp only [heq, beq_self_eq_true, ite_true, List.length_cons]; exact Nat.add_comm _ 1
        . simp only [heq, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ite_false, Nat.zero_add]
      rw [hcv, ih]
      change (if (v, Fin.mk s hs_lt) = x then 1 else 0) +
          (if x.1 = v /\ s + 1 <= x.2.val /\ x.2.val < s + 1 + (piecesVarRuns rest).length then 1 else 0) =
        if x.1 = v /\ s <= x.2.val /\ x.2.val < s + ((piecesVarRuns rest).length + 1) then 1 else 0
      rw [Nat.add_succ s (piecesVarRuns rest).length, <- Nat.succ_add s (piecesVarRuns rest).length]
      by_cases hxv : x.1 = v
      . by_cases hxs : x.2.val = s
        . have hpair : (v, Fin.mk s hs_lt) = x := by
            cases x with | mk x1 x2 =>
            dsimp only at hxv hxs
            exact Prod.ext hxv.symm (Fin.ext hxs.symm)
          have hnot_hi : Not (x.1 = v /\ s + 1 <= x.2.val /\ x.2.val < s + 1 + (piecesVarRuns rest).length) :=
            fun h => Nat.not_lt_of_ge (by rw [hxs] at h; exact h.2.1) (Nat.lt_succ_self s)
          have hin : x.1 = v /\ s <= x.2.val /\ x.2.val < s + 1 + (piecesVarRuns rest).length :=
            And.intro hxv (And.intro (Nat.le_of_eq hxs.symm)
              (by rw [hxs]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_add_right _ _)))
          simp only [eq_true hpair, ite_true, eq_false hnot_hi, ite_false, eq_true hin, Nat.add_zero]
        . have hne_pair : Not ((v, Fin.mk s hs_lt) = x) := fun h =>
            hxs (congrArg (fun p : DVar K B => p.2.val) h).symm
          simp only [eq_false hne_pair, ite_false, Nat.zero_add]
          by_cases hge : s <= x.2.val
          . have hge1 : s + 1 <= x.2.val :=
              Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge (fun h => hxs h.symm))
            by_cases hlt : x.2.val < s + 1 + (piecesVarRuns rest).length
            . simp only [eq_true (And.intro hxv (And.intro hge1 hlt)),
                eq_true (And.intro hxv (And.intro hge hlt)), ite_true]
            . have h1 : Not (x.1 = v /\ s + 1 <= x.2.val /\ x.2.val < s + 1 + (piecesVarRuns rest).length) :=
                fun h => hlt h.2.2
              have h2 : Not (x.1 = v /\ s <= x.2.val /\ x.2.val < s + 1 + (piecesVarRuns rest).length) :=
                fun h => hlt h.2.2
              simp only [eq_false h1, eq_false h2, ite_false]
          . have h1 : Not (x.1 = v /\ s + 1 <= x.2.val /\ x.2.val < s + 1 + (piecesVarRuns rest).length) :=
              fun h => hge (Nat.le_trans (Nat.le_succ s) h.2.1)
            have h2 : Not (x.1 = v /\ s <= x.2.val /\ x.2.val < s + 1 + (piecesVarRuns rest).length) :=
              fun h => hge h.2.1
            simp only [eq_false h1, eq_false h2, ite_false]
      . have hne_pair : Not ((v, Fin.mk s hs_lt) = x) := fun h =>
          hxv (congrArg Prod.fst h).symm
        have h1 : Not (x.1 = v /\ s + 1 <= x.2.val /\ x.2.val < s + 1 + (piecesVarRuns rest).length) :=
          fun h => hxv h.1
        have h2 : Not (x.1 = v /\ s <= x.2.val /\ x.2.val < s + 1 + (piecesVarRuns rest).length) :=
          fun h => hxv h.1
        simp only [eq_false hne_pair, eq_false h1, eq_false h2, ite_false, Nat.zero_add]

-- Helper: sum of disjoint prefix-offset interval indicators over `List.finRange B` is `<= 1`.
private theorem foldl_block_intervals_le_one {B : Nat} (len : Fin B -> Nat) (t : Nat) :
    (List.finRange B).foldl (fun acc i =>
      let off := ((List.finRange B).take i.val).foldl (fun a j => a + len j) 0
      acc + if off <= t /\ t < off + len i then 1 else 0) 0 <= 1 := by
  have aux : forall n : Nat, n <= B ->
      ((List.finRange B).take n).foldl (fun acc i =>
        let off := ((List.finRange B).take i.val).foldl (fun a j => a + len j) 0
        acc + if off <= t /\ t < off + len i then 1 else 0) 0 =
      if t < ((List.finRange B).take n).foldl (fun a j => a + len j) 0 then 1 else 0 := by
    intro n
    induction n with
    | zero =>
        intro _
        have hnot : Not (t < 0) := Nat.not_lt_zero t
        simp only [List.take_zero, List.foldl_nil, eq_false hnot, ite_false]
    | succ n ih =>
        intro hn
        have hn_lt : n < (List.finRange B).length := by
          rw [List.length_finRange]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn
        have htake : (List.finRange B).take (n + 1) =
            (List.finRange B).take n ++ [(List.finRange B)[n]'hn_lt] := by
          have h1 := list_split_at ((List.finRange B).take (n + 1)) n (by
            rw [List.length_take]; exact Nat.lt_min.mpr (And.intro (Nat.lt_succ_self n) hn_lt))
          have hdrop : ((List.finRange B).take (n + 1)).drop (n + 1) = [] := by
            rw [List.drop_eq_nil_iff, List.length_take]; exact Nat.min_le_left _ _
          have htk : ((List.finRange B).take (n + 1)).take n = (List.finRange B).take n := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_succ n)]
          rw [hdrop, List.append_nil, htk, List.getElem_take] at h1
          exact h1
        have hidx : ((List.finRange B)[n]'hn_lt).val = n := by simp
        rw [htake, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_cons, List.foldl_nil, ih (Nat.le_trans (Nat.le_succ n) hn)]
        dsimp only
        rw [hidx]
        generalize ((List.finRange B).take n).foldl (fun a j => a + len j) 0 = S
        generalize len ((List.finRange B)[n]'hn_lt) = L
        by_cases ht1 : t < S
        . have hnot : Not (S <= t) := Nat.not_le_of_gt ht1
          have ht2 : t < S + L := Nat.lt_of_lt_of_le ht1 (Nat.le_add_right S L)
          simp only [eq_true ht1, eq_false hnot, false_and, eq_true ht2, ite_true, ite_false,
            Nat.add_zero]
        . have hge : S <= t := Nat.le_of_not_lt ht1
          simp only [eq_false ht1, ite_false, Nat.zero_add]
          by_cases ht2 : t < S + L
          . simp only [eq_true hge, eq_true ht2, true_and, ite_true]
          . simp only [eq_false ht2, and_false, ite_false]
  have hall := aux B (Nat.le_refl B)
  have htakeB : (List.finRange B).take B = List.finRange B := by
    rw [List.take_of_length_le]; rw [List.length_finRange]; exact Nat.le_refl B
  rw [htakeB] at hall
  rw [hall]
  by_cases hlt : t < (List.finRange B).foldl (fun a j => a + len j) 0
  . simp only [eq_true hlt, ite_true]; exact Nat.le_refl 1
  . simp only [eq_false hlt, ite_false]; exact Nat.zero_le 1

-- Helper: `countDVar x (flattenPieces ps)` equals occurrences of `x` in `(piecesVarRuns ps).flatten`.
private theorem countDVar_flattenPieces_eq_runs {K B : Nat} (x : DVar K B) :
    forall ps : List (TrimPiece K B),
      countDVar x (flattenPieces ps) =
        (((piecesVarRuns ps).flatten).filter (fun y => y == x)).length
  | [] => rfl
  | .prefTok _ :: rest => countDVar_flattenPieces_eq_runs x rest
  | .varRun xs :: rest => by
      have ih := countDVar_flattenPieces_eq_runs x rest
      change countDVar x (xs.map DAtom.var ++ flattenPieces rest) =
        ((xs ++ (piecesVarRuns rest).flatten).filter (fun y => y == x)).length
      rw [countDVar_append, List.filter_append, List.length_append, ih]
      congr 1
      clear ih
      induction xs with
      | nil => rfl
      | cons y ys ihy =>
          simp only [List.map_cons, countDVar, List.filter_cons] at ihy |-
          by_cases hy : (y == x) = true
          . simp only [hy, ite_true, List.length_cons, ihy]
          . simp only [hy, Bool.false_eq_true, ite_false, ihy]

-- Helper: `foldl` of filter count over `getD i.val []` for `i : Fin n` is bounded by `flatten` count.
private theorem foldl_getD_filter_le_flatten {alpha : Type} (p : alpha -> Bool) :
    forall (n : Nat) (xs : List (List alpha)),
      (List.finRange n).foldl (fun acc i => acc + ((xs.getD i.val []).filter p).length) 0 <=
        (xs.flatten.filter p).length
  | 0, _ => Nat.zero_le _
  | n + 1, [] => by
      have hrew : (fun acc (i : Fin (n + 1)) =>
          acc + (([].getD i.val ([] : List alpha)).filter p).length) =
          (fun acc (_ : Fin (n + 1)) => acc + 0) := by
        funext acc i; simp [List.getD]
      rw [hrew, foldl_add_zero]; exact Nat.zero_le _
  | n + 1, hd :: tl => by
      rw [List.finRange_succ, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init (fun i : Fin (n + 1) => (((hd :: tl).getD i.val []).filter p).length) _ _]
      have hmap : ((List.finRange n).map Fin.succ).foldl
          (fun acc i => acc + (((hd :: tl).getD i.val []).filter p).length) 0 =
          (List.finRange n).foldl (fun acc i => acc + ((tl.getD i.val []).filter p).length) 0 := by
        rw [List.foldl_map]; rfl
      rw [hmap]
      simp only [List.getD, Fin.val_zero, List.getElem?_cons_zero, Option.getD_some,
        List.flatten_cons, List.filter_append, List.length_append]
      exact Nat.add_le_add_left (foldl_getD_filter_le_flatten p n tl) _

-- Helper: `foldl` over `xs.flatMap (fun a => ys.map (fun b => (a, b)))` splits into nested `foldl`s.
private theorem foldl_prod_flatMap {alpha beta : Type} (g : Prod alpha beta -> Nat)
    (xs : List alpha) (ys : List beta) :
    (xs.flatMap (fun a => ys.map (fun b => (a, b)))).foldl (fun acc p => acc + g p) 0 =
      xs.foldl (fun acc a => acc + ys.foldl (fun acc2 b => acc2 + g (a, b)) 0) 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init g (xs.flatMap (fun a' => ys.map (fun b => (a', b)))) _, ih,
        List.foldl_map]
      exact (foldl_add_init (fun a' => ys.foldl (fun acc2 b => acc2 + g (a', b)) 0) xs _).symm

/-- Copylessness of simultaneous trimming (`trimUd`): for every `DTreeWF` tree `T` and every old
    variable `x : DVar K B`, `x` appears at most once across all `trimUd T y` (`y : DVar K B`). -/
theorem trimUd_copyless {K B : Nat} {T : DTree K B} (hwf : DTreeWF T) (x : DVar K B) :
    (FiniteAlpha.elems (alpha := DVar K B)).foldl
      (fun acc y => acc + ((trimUd T y).filter (fun z => z == x)).length) 0 <= 1 := by
  change ((List.finRange (3 * K + 1)).flatMap (fun v =>
      (List.finRange (B * B + B)).map (fun s => (v, s)))).foldl
      (fun acc y => acc + ((trimUd T y).filter (fun z => z == x)).length) 0 <= 1
  rw [foldl_prod_flatMap]
  refine Nat.le_trans ?_ (hwf.2.2.2.2.2.2.2.2.1 x)
  unfold countDVarTree
  refine foldl_add_le _ _ (List.finRange (3 * K + 1)) (fun v _ => ?_)
  cases hact : T.active v with
  | false =>
      have hrew : (fun acc (s : Fin (B * B + B)) =>
          acc + ((trimUd T (v, s)).filter (fun z => z == x)).length) =
          (fun acc (_ : Fin (B * B + B)) => acc + 0) := by
        funext acc s; simp [trimUd, hact]
      rw [hrew, foldl_add_zero]
      exact Nat.zero_le _
  | true =>
      have hrew : (fun acc (s : Fin (B * B + B)) =>
          acc + ((trimUd T (v, s)).filter (fun z => z == x)).length) =
          (fun acc s => acc + (((nodeAllVarRuns (T.bl v)).getD s.val []).filter (fun z => z == x)).length) := by
        funext acc s; simp [trimUd, hact]
      rw [hrew]
      refine Nat.le_trans (foldl_getD_filter_le_flatten (fun z => z == x) (B * B + B) (nodeAllVarRuns (T.bl v))) ?_
      have hflat : (((nodeAllVarRuns (T.bl v)).flatten).filter (fun z => z == x)).length =
          countDVarNode x (T.bl v) := by
        unfold nodeAllVarRuns countDVarNode
        suffices h : forall is : List (Fin B),
            (((is.flatMap (fun i => piecesVarRuns (splitAtoms (T.bl v i)))).flatten).filter
              (fun z => z == x)).length =
            is.foldl (fun acc i => acc + countDVar x (T.bl v i)) 0 from h (List.finRange B)
        intro is
        induction is with
        | nil => rfl
        | cons i is ihis =>
            simp only [List.flatMap_cons, List.flatten_append, List.filter_append, List.length_append,
              List.foldl_cons, Nat.zero_add, ihis]
            rw [foldl_add_init (fun j => countDVar x (T.bl v j)) is (countDVar x (T.bl v i))]
            congr 1
            rw [<- countDVar_flattenPieces_eq_runs x (splitAtoms (T.bl v i)), flattenPieces_splitAtoms]
      rw [hflat]; exact Nat.le_refl _

-- Helper: `urDTree` on `xs.map .var` returns `xs`.
private theorem urDTree_map_var {K B : Nat} (T : DTree K B) (v : Fin (3 * K + 1)) :
    forall xs : List (DVar K B), urDTree T v (xs.map DAtom.var) = xs
  | [] => rfl
  | x :: xs => by
      have hcons : DAtom.var x :: xs.map DAtom.var = [DAtom.var x] ++ xs.map DAtom.var := rfl
      rw [List.map_cons, hcons, urDTree_append, urDTree_var, urDTree_map_var T v xs]
      rfl

-- Helper: `trimDTree` preserves `DTreeWF`, emptiness, local vars, `<= 2*B+1` lengths, and semantics.
private theorem trimDTree_spec {K B : Nat} (hB : 0 < B) {T : DTree K B} (hwf : DTreeWF T) :
    let T' := trimDTree hB T
    DTreeWF T' /\
    (isEmptyDTree T' <-> isEmptyDTree T) /\
    (forall v i a, LMem a (T'.bl v i) -> match a with | .var x => x.1 = v | .pref _ => True) /\
    (forall v i, (T'.bl v i).length <= 2 * B + 1) /\
    (forall {Gamma D : Type} (valVar : DVar K B -> OriginWord Gamma D)
        (v : Fin (3 * K + 1)), T.active v = true -> forall i : Fin B,
      evalDVars (fun y => evalDVars valVar (trimUd T y)) (urDTree T' v (T'.bl v i)) =
        evalDVars valVar (urDTree T v (T.bl v i))) := by
  intro T'
  have hbl_root : forall i : Fin B, T'.bl (rootNode K) i = [] := by
    intro i; simp only [T', trimDTree, hwf.1, ite_true, hwf.2.2.2.1 i, splitAtoms, numberPieces]
  have hinact : forall v, T'.active v = false ->
      T'.parent v = none /\ T'.leafCls v = none /\ forall i, T'.bl v i = [] := by
    intro v hv
    have hvT : T.active v = false := hv
    have h0 := hwf.2.2.2.2.1 v hvT
    exact And.intro h0.1 (And.intro h0.2.1 (fun i => by simp [T', trimDTree, hvT]))
  have hch_eq : forall v, dtreeChildren T' v = dtreeChildren T v := fun _ => rfl
  have hemp_iff : isEmptyDTree T' <-> isEmptyDTree T := by
    constructor
    . intro hem
      refine And.intro hem.1 (And.intro hem.2.1 (fun u => ?_))
      have h0 := hem.2.2 u
      refine And.intro h0.1 (And.intro h0.2.1 (fun i => ?_))
      by_cases hur : u = rootNode K
      . subst u; exact hwf.2.2.2.1 i
      . exact (hwf.2.2.2.2.1 u (hem.2.1 u hur)).2.2 i
    . intro hem
      refine And.intro hem.1 (And.intro hem.2.1 (fun u => ?_))
      have h0 := hem.2.2 u
      refine And.intro h0.1 (And.intro h0.2.1 (fun i => ?_))
      simp only [T', trimDTree, h0.2.2 i, splitAtoms, numberPieces]
      cases T.active u <;> rfl
  have hleaves' : isEmptyDTree T' \/
      ((forall c : Fin K, Exists fun u => T'.active u = true /\ T'.leafCls u = some c /\
          forall v, T'.active v = true -> T'.leafCls v = some c -> v = u) /\
       (forall u, T'.active u = true -> Not (u = rootNode K) ->
          ((T'.leafCls u).isSome = true <-> dtreeChildren T' u = []))) := by
    rcases hwf.2.2.2.2.2.2.2.1 with h | h
    . exact Or.inl (hemp_iff.mpr h)
    . exact Or.inr h
  have hvar_le : forall x : DVar K B, countDVarTree T' x <= 1 := by
    intro x
    unfold countDVarTree
    have hnode : forall v : Fin (3 * K + 1),
        (if T'.active v then countDVarNode x (T'.bl v) else 0) =
          if v = x.1 then (if T.active x.1 then countDVarNode x (T'.bl x.1) else 0) else 0 := by
      intro v
      by_cases hvx : v = x.1
      . subst v; simp [T', trimDTree]
      . simp only [eq_false hvx, ite_false]
        cases hact : T'.active v with
        | false => rfl
        | true =>
            simp only [ite_true]
            unfold countDVarNode
            have hrew : (fun acc (i : Fin B) => acc + countDVar x (T'.bl v i)) =
                (fun acc (_ : Fin B) => acc + 0) := by
              funext acc i
              have hzero : forall mu : List (DAtom K B),
                  (forall a, LMem a mu -> match a with | .var y => y.1 = v | .pref _ => True) ->
                  countDVar x mu = 0 := by
                intro mu hmu
                induction mu with
                | nil => rfl
                | cons a rest ihmu =>
                    have ha := hmu a (List.mem_cons_self ..)
                    have iht := ihmu (fun a' ha' => hmu a' (List.mem_cons_of_mem _ ha'))
                    cases a with
                    | pref _ => exact iht
                    | var y =>
                        have hne : Not (y = x) := fun heq => hvx (ha.symm.trans (congrArg Prod.fst heq))
                        simp only [countDVar, List.filter_cons, beq_eq_false_iff_ne.mpr hne,
                          Bool.false_eq_true, ite_false]
                        exact iht
              have hloc : forall a, LMem a (T'.bl v i) -> match a with | .var y => y.1 = v | .pref _ => True := by
                have hactT : T.active v = true := hact
                simp only [T', trimDTree, hactT, ite_true]
                exact (numberPieces_len_and_local hB v _ _).2
              rw [hzero (T'.bl v i) hloc]
            rw [hrew, foldl_add_zero]
    rw [foldl_add_congr _ _ (List.finRange (3 * K + 1)) (fun v _ => hnode v),
      foldl_add_ite_eq x.1 _ (List.finRange (3 * K + 1)) (List.nodup_finRange _)]
    simp only [LMem, List.mem_finRange, ite_true]
    cases hact : T.active x.1 with
    | false => exact Nat.zero_le 1
    | true =>
        have hnb := (trim_node_bounds hB (T.bl x.1) (hwf.2.2.2.2.2.2.2.2.2 x.1 hact)).2
        unfold countDVarNode
        have hpt : forall i : Fin B,
            countDVar x (T'.bl x.1 i) =
              let off := blockVarRunOffset (T.bl x.1) i
              if off <= x.2.val /\ x.2.val < off + (piecesVarRuns (splitAtoms (T.bl x.1 i))).length
              then 1 else 0 := by
          intro i
          simp only [T', trimDTree, hact, ite_true]
          have hle_b := Nat.le_trans (nodeAllVarRuns_getD_offset (T.bl x.1) i).1 hnb
          rw [countDVar_numberPieces hB x.1 x (blockVarRunOffset (T.bl x.1) i)
            (splitAtoms (T.bl x.1 i)) hle_b]
          simp only [true_and]
        rw [foldl_add_congr _ _ (List.finRange B) (fun i _ => hpt i)]
        exact foldl_block_intervals_le_one (fun j => (piecesVarRuns (splitAtoms (T.bl x.1 j))).length) x.2.val
  have hpref_le : forall v, T'.active v = true -> forall j : Fin B, countDPrefNode j (T'.bl v) <= 1 := by
    intro v hv j
    unfold countDPrefNode
    have hpt : forall i : Fin B, countDPref j (T'.bl v i) = countDPref j (T.bl v i) := by
      intro i
      have hvT : T.active v = true := hv
      simp only [T', trimDTree, hvT, ite_true]
      rw [countDPref_numberPieces, flattenPieces_splitAtoms]
    rw [foldl_add_congr _ _ (List.finRange B) (fun i _ => hpt i)]
    exact hwf.2.2.2.2.2.2.2.2.2 v hv j
  have hwf' : DTreeWF T' :=
    And.intro hwf.1 (And.intro hwf.2.1 (And.intro hwf.2.2.1 (And.intro hbl_root
      (And.intro hinact (And.intro hwf.2.2.2.2.2.1 (And.intro hwf.2.2.2.2.2.2.1
        (And.intro hleaves' (And.intro hvar_le hpref_le))))))))
  have hloc : forall v i a, LMem a (T'.bl v i) -> match a with | .var x => x.1 = v | .pref _ => True := by
    intro v i a ha
    cases hact : T.active v with
    | false => simp only [T', trimDTree, hact, Bool.false_eq_true, ite_false] at ha; cases ha
    | true =>
        simp only [T', trimDTree, hact, ite_true] at ha
        exact (numberPieces_len_and_local hB v _ _).2 a ha
  have hlen : forall v i, (T'.bl v i).length <= 2 * B + 1 := by
    intro v i
    cases hact : T.active v with
    | false => simp only [T', trimDTree, hact, Bool.false_eq_true, ite_false]; exact Nat.zero_le _
    | true =>
        simp only [T', trimDTree, hact, ite_true, (numberPieces_len_and_local hB v _ _).1]
        exact (trim_node_bounds hB (T.bl v) (hwf.2.2.2.2.2.2.2.2.2 v hact)).1 i
  refine And.intro hwf' (And.intro hemp_iff (And.intro hloc (And.intro hlen ?_)))
  intro Gamma D valVar v hv i
  let valVar' : DVar K B -> OriginWord Gamma D := fun y => evalDVars valVar (trimUd T y)
  have heval_depth : forall d w, T.active w = true -> reachesRoot T.parent d w = true ->
      forall j : Fin B,
        evalDVars valVar' (urDTree T' w (T'.bl w j)) = evalDVars valVar (urDTree T w (T.bl w j)) := by
    intro d
    induction d with
    | zero =>
        intro w _ hr j
        have hwr : w = rootNode K := beq_iff_eq.mp hr
        subst w
        rw [hbl_root j, hwf.2.2.2.1 j]; rfl
    | succ d ih =>
        intro w hw hr j
        by_cases hwr : w = rootNode K
        . subst w; rw [hbl_root j, hwf.2.2.2.1 j]; rfl
        . have hbeq_r : (w == rootNode K) = false := beq_eq_false_iff_ne.mpr hwr
          simp only [reachesRoot, hbeq_r, Bool.false_eq_true, ite_false] at hr
          cases hwf.2.2.2.2.2.1 w hw hwr with | intro p hp =>
          rw [hp.1] at hr
          have hnb := (trim_node_bounds hB (T.bl w) (hwf.2.2.2.2.2.2.2.2.2 w hw)).2
          have hoff := nodeAllVarRuns_getD_offset (T.bl w) j
          dsimp only at hoff
          have hpieces : forall (s : Nat) (ps : List (TrimPiece K B)),
              s + (piecesVarRuns ps).length <= B * B + B ->
              (forall (r : Nat) (hr' : r < (piecesVarRuns ps).length),
                (nodeAllVarRuns (T.bl w)).getD (s + r) [] = (piecesVarRuns ps)[r]'hr') ->
              evalDVars valVar' (urDTree T' w (numberPieces hB w s ps)) =
                evalDVars valVar (urDTree T w (flattenPieces ps)) := by
            intro s ps
            induction ps generalizing s with
            | nil => intro _ _; rfl
            | cons piece rest ihr =>
                intro hle_s hget_s
                cases piece with
                | prefTok k =>
                    have hcons1 : DAtom.pref k :: numberPieces hB w s rest =
                        [DAtom.pref k] ++ numberPieces hB w s rest := rfl
                    simp only [numberPieces, flattenPieces, List.flatMap_cons]
                    rw [hcons1, urDTree_append, urDTree_append, evalDVars_append, evalDVars_append,
                      ihr s hle_s hget_s]
                    congr 1
                    rw [urDTree_pref T' hwf'.2.1 hp.1 (hwf'.2.2.2.2.2.2.1 w hw) k,
                      urDTree_pref T hwf.2.1 hp.1 (hwf.2.2.2.2.2.2.1 w hw) k]
                    exact ih p hp.2 hr k
                | varRun xs =>
                    have hle_next : (s + 1) + (piecesVarRuns rest).length <= B * B + B := by
                      simp only [piecesVarRuns, List.filterMap_cons, List.length_cons] at hle_s
                      rwa [Nat.add_succ, <- Nat.succ_add] at hle_s
                    have hs_lt : s < B * B + B :=
                      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_add_right _ _))
                        hle_next
                    have hget_next : forall (r : Nat) (hr' : r < (piecesVarRuns rest).length),
                        (nodeAllVarRuns (T.bl w)).getD ((s + 1) + r) [] = (piecesVarRuns rest)[r]'hr' := by
                      intro r hr'
                      have h0 := hget_s (r + 1) (by
                        simp only [piecesVarRuns, List.filterMap_cons, List.length_cons]
                        exact Nat.succ_lt_succ hr')
                      have hadd : (s + 1) + r = s + (r + 1) := by
                        rw [Nat.add_assoc, Nat.add_comm 1 r]
                      rw [hadd]
                      exact h0
                    have hget0 : (nodeAllVarRuns (T.bl w)).getD s [] = xs := by
                      have h0 := hget_s 0 (by simp [piecesVarRuns])
                      simpa [piecesVarRuns] using h0
                    have hnp : numberPieces hB w s (.varRun xs :: rest) =
                        [.var (w, Fin.mk s hs_lt)] ++ numberPieces hB w (s + 1) rest := by
                      simp only [numberPieces, hs_lt, dite_true]; rfl
                    simp only [flattenPieces, List.flatMap_cons]
                    rw [hnp, urDTree_append, urDTree_append, evalDVars_append, evalDVars_append,
                      ihr (s + 1) hle_next hget_next]
                    congr 1
                    rw [urDTree_var, urDTree_map_var]
                    simp only [evalDVars, List.map_cons, List.map_nil, List.flatten_cons,
                      List.flatten_nil, List.append_nil, valVar', trimUd, hw, ite_true, hget0]
          simp only [T', trimDTree, hw, ite_true]
          have hres := hpieces (blockVarRunOffset (T.bl w) j) (splitAtoms (T.bl w j))
            (Nat.le_trans hoff.1 hnb) hoff.2
          rwa [flattenPieces_splitAtoms] at hres
  exact heval_depth (3 * K) v hv (hwf.2.2.2.2.2.2.1 v hv) i

/-- `Proposition 29`: trimming `T` via `trimDTree hB T` with simultaneous variable update
    `valVar' y := evalDVars valVar (trimUd T y)` preserves `DTreeComplete`. -/
theorem prop29_trim_complete {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (B : Nat) (hB : 0 < B)
    {T : DTree CS.reps.length B} {valVar : DVar CS.reps.length B -> OriginWord Gamma D}
    {u : Dataword Sigma D} (hcomp : DTreeComplete E CS B T valVar u) :
    DTreeComplete E CS B (trimDTree hB T) (fun y => evalDVars valVar (trimUd T y)) u := by
  have hsp := trimDTree_spec hB hcomp.1
  dsimp only at hsp
  refine And.intro hsp.1 ?_
  rcases hcomp.2 with hnil | hne
  . exact Or.inl (And.intro hnil.1 (hsp.2.1.mpr hnil.2))
  . refine Or.inr (And.intro hne.1 (fun c => ?_))
    cases hne.2 c with | intro th hth =>
    refine Exists.intro th (And.intro hth.1 (And.intro hth.2.1 (fun i => ?_)))
    rw [hsp.2.2.2.2 valVar th hth.1 i]
    exact hth.2.2 i

/-- `Lemma 30` (Full reduction invariance): composing `extendDTree`, `shortenDTree`, and
    `trimDTree` on any reduced dependency tree `T` produces an `IsReducedDTree` tree `T3`, and
    preserves `DTreeComplete` across one input letter `(sigma, d)`. -/
theorem lemma30_reduce_isReduced {K B : Nat} (hK : 0 < K) (hB : 0 < B)
    {T : DTree K B} (hred : IsReducedDTree T)
    {isEmpty : Bool} (hemp : isEmpty = true <-> isEmptyDTree T)
    (parCls : Fin K -> Fin K) (skel : Fin K -> List (List NonRightSym)) (hskel : SkelWF B skel) :
    let T1 := extendDTree hB T isEmpty parCls skel
    let T2 := shortenDTree T1
    let T3 := trimDTree hB T2
    IsReducedDTree T3 /\ DTreeWF T2 := by
  intro T1 T2 T3
  have hext := (extendDTree_wf_and_ur hK hB hred hemp parCls skel hskel).1
  have hsh_wf := (shortenDTree_spec hext).1
  have hsh_sd := shortenDTree_size_and_depth hK hext
  dsimp only at hsh_sd
  have htr := trimDTree_spec hB hsh_wf
  dsimp only at htr
  refine And.intro (And.intro htr.1 (And.intro hsh_sd.1 (And.intro hsh_sd.2
    (And.intro htr.2.2.1 htr.2.2.2.1)))) hsh_wf

/-- Completeness companion to `Lemma 30`: the reduced tree `T3 := trimDTree hB (shortenDTree T1)`
    with trimmed valuation `valVar3 y := evalDVars valVar1 (trimUd T2 y)` is `DTreeComplete` for
    `u ++ [(sigma, d)]`. -/
theorem lemma30_reduce_complete {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (B : Nat) (hB : 0 < B)
    {T : DTree CS.reps.length B} (hred : IsReducedDTree T)
    {valVar valVar1 : DVar CS.reps.length B -> OriginWord Gamma D}
    {u : Dataword Sigma D} (hcomp : DTreeComplete E CS B T valVar u)
    (sigma : Sigma) (d : D)
    {isEmpty : Bool} (hemp : isEmpty = true <-> isEmptyDTree T)
    (parCls : Fin CS.reps.length -> Fin CS.reps.length)
    (skel : Fin CS.reps.length -> List (List NonRightSym)) (hskel : SkelWF B skel)
    (hskel_eq : forall c : Fin CS.reps.length,
      skel c = skelOfAll (fOutAll f u [(sigma, d)]
        (permWord (E.perm (u ++ [(sigma, d)])).symm CS.reps[c])))
    (hpar_eq : Not (u = []) -> forall c : Fin CS.reps.length,
      concreteOriginBlocks (fOutR f u ([(sigma, d)] ++
        permWord (E.perm (u ++ [(sigma, d)])).symm CS.reps[c])) =
      concreteOriginBlocks (fOutR f u (permWord (E.perm u).symm CS.reps[parCls c])))
    (hval_old : forall u0, T.active u0 = true -> forall s : Fin (B * B + B),
      valVar1 (u0, s) = valVar (u0, s))
    (hval_new : forall (c : Fin CS.reps.length) (k : Nat) (hk : k < B * B + B),
      valVar1 (allocNewLeafId T c, Fin.mk k hk) =
        (concreteOriginBlocks (fOutMid f u [(sigma, d)]
          (permWord (E.perm (u ++ [(sigma, d)])).symm CS.reps[c]))).getD k []) :
    let T1 := extendDTree hB T isEmpty parCls skel
    let T2 := shortenDTree T1
    let T3 := trimDTree hB T2
    IsReducedDTree T3 /\
    DTreeComplete E CS B T3 (fun y => evalDVars valVar1 (trimUd T2 y)) (u ++ [(sigma, d)]) := by
  intro T1 T2 T3
  have hred3 := (lemma30_reduce_isReduced CS.nonempty hB hred hemp parCls skel hskel).1
  have hc1 := lemma25_extend_complete E CS B hB hred hcomp sigma d hemp parCls skel hskel
    hskel_eq hpar_eq hval_old hval_new
  have hc2 := lemma27_shortenDTree_complete E CS B hc1
  have hc3 := prop29_trim_complete E CS B hB hc2
  exact And.intro hred3 hc3

end DependencyTreeTrimming

end PNP.Praveen20
