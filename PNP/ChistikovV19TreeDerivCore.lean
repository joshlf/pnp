/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ChistikovV19RepairingCore

/-!
# Tree Derivations, Re-Pairing Equivalence (Theorem 6), and Width-1 Fragments (Lemma 2)

This module (`M1b`) builds the tree-derivation representation of Dyck re-pairings for Dmitry
Chistikov and Mikhail Vyalyi, *"Re-pairing brackets"* (*35th ACM/IEEE LICS 2020*, pp. 312-326,
`doi:10.1145/3373718.3394752`; full 54-page proof version `arXiv:1904.08402v1`), with zero
direct Mathlib imports on top of `PNP.ChistikovV19RepairingCore`:

1. **Ordered Rooted Binary Trees & DFS Traversals (`Section 1`):**
   - `BinTree`, left-to-right edge-visit traversal `traversal`, `treeEdges`, `edgeSetWidth`,
     `treeWidth`, `maxTreeDepth`, and uniqueness invariants (`treeEdgesAux_nodup`,
     `traversalAux_nodup`).
2. **Tree Derivations and Forward Translation (`Section 2`):**
   - `TreeDeriv`, `derivWord`, `treeDerivToRepairing`, `repairingWidth_treeDerivToRepairing`,
     `isDyck_of_repairing`, `isDyck_derivWord`, and `wordWidth_derivWord_le_treeWidth`.
3. **Backward Translation (`LTree`, `buildLTree`) and `Theorem 6` (`Section 3`):**
   - Uniform 2-layer labeled binary tree construction `buildLTree` realizing every `Repairing w`
     as a `TreeDeriv T` with `treeWidth T <= repairingWidth p + 1`, establishing `Theorem 6`
     (`thm6_tree_word_width_diff`).
4. **Tree Fragments, `maxFactorWidthLen` (`L(W, k)`), and `Lemma 2` (`Section 4`):**
   - Traversal slices (`sliceList`, `sliceEdges`, `sliceWord`), maximum factor length `L(W, k)`
     (`maxFactorWidthLen`), width-1 path decomposition (`slice_width_one_split`), and `Lemma 2`
     (`lemma2_width_one_len_le`: `maxFactorWidthLen W 1 <= 4 * maxHeight W`).
-/

set_option autoImplicit false

namespace PNP.ChistikovV19TreeDerivCore

open PNP.ChistikovV19RepairingCore

/-! ## Section 1: Ordered Rooted Binary Trees, Traversals, and Tree Width -/

private theorem foldl_max_le {alpha : Type} {f : alpha -> Nat} {xs : List alpha} {acc B : Nat}
    (hacc : acc <= B) (hxs : forall x, Membership.mem xs x -> f x <= B) :
    xs.foldl (fun a x => max a (f x)) acc <= B := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    exact ih (max_le hacc (hxs x List.mem_cons_self))
      (fun y hy => hxs y (List.mem_cons_of_mem x hy))

private theorem foldl_max_ge_init {alpha : Type} (f : alpha -> Nat) (xs : List alpha) (acc : Nat) :
    acc <= xs.foldl (fun a x => max a (f x)) acc := by
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact le_trans (le_max_left acc (f x)) (ih (max acc (f x)))

private theorem foldl_max_mem {alpha : Type} {f : alpha -> Nat} {xs : List alpha} {x : alpha}
    {acc : Nat} (hx : Membership.mem xs x) :
    f x <= xs.foldl (fun a y => max a (f y)) acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    . exact le_trans (le_max_right acc (f x)) (foldl_max_ge_init f ys (max acc (f x)))
    . exact ih hys

private theorem foldl_max_eq_mem {xs : List Nat} (hne : Ne xs []) :
    Membership.mem xs (xs.foldl max 0) := by
  have haux : forall (ys : List Nat) (acc : Nat),
      ys.foldl max acc = acc \/ Membership.mem ys (ys.foldl max acc) := by
    intro ys
    induction ys with
    | nil => intro acc; left; rfl
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons]
      rcases ih (max acc y) with h1 | h2
      . rw [h1]
        by_cases hle : acc <= y
        . right; rw [max_eq_right hle]; exact List.mem_cons_self
        . left; rw [max_eq_left (by omega)]
      . right; exact List.mem_cons_of_mem y h2
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons x rest =>
    simp only [List.foldl_cons, Nat.zero_max]
    rcases haux rest x with h1 | h2
    . rw [h1]; exact List.mem_cons_self
    . exact List.mem_cons_of_mem x h2

private theorem take_succ_eq_append {alpha : Type} {xs : List alpha} {t : Nat} (ht : t < xs.length) :
    xs.take (t + 1) = xs.take t ++ [xs[t]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  simp

private theorem range'_eq_map_range (a m : Nat) :
    List.range' a m = (List.range m).map (fun x => x + a) := by
  induction m generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.zero_add, Function.comp_def, ih (a + 1)]
    congr 1
    apply List.map_congr_left
    intro x _
    omega

private theorem intervalCount_range'_le (a m : Nat) :
    intervalCount (List.range' a m).toFinset <= 1 := by
  cases m with
  | zero =>
    simp [intervalCount_empty]
  | succ k =>
    have heq : (List.range' a (k + 1)).toFinset = Finset.Icc a (a + k) := by
      ext x
      simp only [List.mem_toFinset, List.mem_range', Finset.mem_Icc]
      constructor
      . intro _h0; cases _h0 with | _ i _hm0 => cases _hm0 with | _ hi _hrfl2 =>
        subst _hrfl2
        omega
      . intro h
        exact Exists.intro (x - a) (And.intro (by omega) (by omega))
    rw [heq]
    exact intervalCount_Icc_le a (a + k)

/-- Ordered rooted binary tree (`leaf` has zero outgoing edges, `one` has one child edge `false`,
`two` has left `false` and right `true` child edges). -/
inductive BinTree : Type
  | leaf : BinTree
  | one : BinTree -> BinTree
  | two : BinTree -> BinTree -> BinTree
  deriving DecidableEq, Repr

/-- Left-to-right depth-first edge-visit traversal helper returning `(edgePath, isRightVisit)`. -/
def traversalAux (pref : List Bool) : BinTree -> List (Prod (List Bool) Bool)
  | .leaf => []
  | .one c =>
    let e := pref ++ [false]
    [(e, false)] ++ traversalAux e c ++ [(e, true)]
  | .two l r =>
    let eL := pref ++ [false]
    let eR := pref ++ [true]
    [(eL, false)] ++ traversalAux eL l ++ [(eL, true)] ++
      [(eR, false)] ++ traversalAux eR r ++ [(eR, true)]

/-- Canonical left-to-right depth-first traversal `tau(T)` listing every edge twice (`false` left,
`true` right). -/
def traversal (T : BinTree) : List (Prod (List Bool) Bool) :=
  traversalAux [] T

/-- Helper collecting all edge paths in `T` under prefix `pref`. -/
def treeEdgesAux (pref : List Bool) : BinTree -> List (List Bool)
  | .leaf => []
  | .one c =>
    let e := pref ++ [false]
    e :: treeEdgesAux e c
  | .two l r =>
    let eL := pref ++ [false]
    let eR := pref ++ [true]
    [eL] ++ treeEdgesAux eL l ++ [eR] ++ treeEdgesAux eR r

/-- List of all edges of `T`. -/
def treeEdges (T : BinTree) : List (List Bool) :=
  treeEdgesAux [] T

/-- Maximum number of edges of `S : Finset (List Bool)` sharing any common depth `e.length`. -/
noncomputable def edgeSetWidth (S : Finset (List Bool)) : Nat :=
  (S.toList.map List.length).foldl
    (fun acc t => max acc (S.filter fun e => e.length == t).card) 0

/-- Width `Wd(T)` of an ordered rooted binary tree `T`. -/
noncomputable def treeWidth (T : BinTree) : Nat :=
  edgeSetWidth (treeEdges T).toFinset

/-- Maximum edge length in `T`. -/
def maxTreeDepth (T : BinTree) : Nat :=
  (treeEdges T).foldl (fun acc e => max acc e.length) 0

/-- Upper bound criterion for `edgeSetWidth S`. -/
theorem edgeSetWidth_le_of_forall {S : Finset (List Bool)} {B : Nat}
    (h : forall t, (S.filter fun e => e.length == t).card <= B) :
    edgeSetWidth S <= B :=
  foldl_max_le (Nat.zero_le B) (fun t _ => h t)

/-- At every depth `t`, the number of edges in `S` of length `t` is at most `edgeSetWidth S`. -/
theorem card_depth_le_edgeSetWidth {S : Finset (List Bool)} (t : Nat) :
    (S.filter fun e => e.length == t).card <= edgeSetWidth S := by
  by_cases hne : (S.filter fun e => e.length == t).card = 0
  . omega
  . have hpos : 0 < (S.filter fun e => e.length == t).card := Nat.pos_of_ne_zero hne
    cases Finset.card_pos.mp hpos with | _ e he =>
    rw [Finset.mem_filter] at he
    have ht : Membership.mem (S.toList.map List.length) t := by
      refine List.mem_map.mpr (Exists.intro e (And.intro (Finset.mem_toList.mpr he.1) ?_))
      simpa [beq_iff_eq] using he.2
    exact foldl_max_mem (f := fun t => (S.filter fun e => e.length == t).card) ht

/-- `edgeSetWidth` is monotone under set inclusion. -/
theorem edgeSetWidth_mono {F G : Finset (List Bool)} (hsub : F <= G) :
    edgeSetWidth F <= edgeSetWidth G := by
  refine edgeSetWidth_le_of_forall (fun t => ?_)
  exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
    (card_depth_le_edgeSetWidth t)

/-- `edgeSetWidth` of the empty finset is zero. -/
@[simp] theorem edgeSetWidth_empty :
    edgeSetWidth (EmptyCollection.emptyCollection : Finset (List Bool)) = 0 := by
  apply Nat.le_zero.mp
  refine edgeSetWidth_le_of_forall (fun t => ?_)
  simp

/-- Every edge visited in `traversalAux pref T` has length strictly exceeding `pref.length`. -/
theorem traversalAux_length_gt (pref : List Bool) (T : BinTree) :
    forall p, Membership.mem (traversalAux pref T) p -> pref.length < p.1.length := by
  induction T generalizing pref with
  | leaf =>
    intro p hp
    simp [traversalAux] at hp
  | one c ih =>
    intro p hp
    simp only [traversalAux, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hL | hc) | hR
    . subst hL; simp
    . have h := ih (pref ++ [false]) p hc
      simp only [List.length_append, List.length_singleton] at h; omega
    . subst hR; simp
  | two l r ihl ihr =>
    intro p hp
    simp only [traversalAux, List.mem_append, List.mem_singleton] at hp
    rcases hp with ((((hL | hl) | hR1) | hL2) | hr) | hR2
    . subst hL; simp
    . have h := ihl (pref ++ [false]) p hl
      simp only [List.length_append, List.length_singleton] at h; omega
    . subst hR1; simp
    . subst hL2; simp
    . have h := ihr (pref ++ [true]) p hr
      simp only [List.length_append, List.length_singleton] at h; omega
    . subst hR2; simp

/-- Every edge visited in `traversalAux pref T` belongs to `treeEdgesAux pref T`. -/
theorem mem_treeEdgesAux_of_traversalAux (pref : List Bool) (T : BinTree) :
    forall p, Membership.mem (traversalAux pref T) p ->
      Membership.mem (treeEdgesAux pref T) p.1 := by
  induction T generalizing pref with
  | leaf =>
    intro p hp
    simp [traversalAux] at hp
  | one c ih =>
    intro p hp
    simp only [traversalAux, List.mem_append, List.mem_singleton] at hp
    simp only [treeEdgesAux, List.mem_cons]
    rcases hp with (hL | hc) | hR
    . left; rw [hL]
    . right; exact ih (pref ++ [false]) p hc
    . left; rw [hR]
  | two l r ihl ihr =>
    intro p hp
    simp only [traversalAux, List.mem_append, List.mem_singleton] at hp
    simp only [treeEdgesAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hp with ((((hL | hl) | hR1) | hL2) | hr) | hR2
    . left; left; left; rw [hL]
    . left; left; right; exact ihl (pref ++ [false]) p hl
    . left; left; left; rw [hR1]
    . left; right; rw [hL2]
    . right; exact ihr (pref ++ [true]) p hr
    . left; right; rw [hR2]

/-- Every edge visited in `traversalAux q T` has `q` as a prefix. -/
theorem traversalAux_prefix (q : List Bool) (T : BinTree) :
    forall p, Membership.mem (traversalAux q T) p -> List.IsPrefix q p.1 := by
  induction T generalizing q with
  | leaf =>
    intro p hp
    simp [traversalAux] at hp
  | one c ih =>
    intro p hp
    simp only [traversalAux, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hL | hc) | hR
    . subst hL; exact List.prefix_append q [false]
    . exact (List.prefix_append q [false]).trans (ih (q ++ [false]) p hc)
    . subst hR; exact List.prefix_append q [false]
  | two l r ihl ihr =>
    intro p hp
    simp only [traversalAux, List.mem_append, List.mem_singleton] at hp
    rcases hp with ((((hL | hl) | hR1) | hL2) | hr) | hR2
    . subst hL; exact List.prefix_append q [false]
    . exact (List.prefix_append q [false]).trans (ihl (q ++ [false]) p hl)
    . subst hR1; exact List.prefix_append q [false]
    . subst hL2; exact List.prefix_append q [true]
    . exact (List.prefix_append q [true]).trans (ihr (q ++ [true]) p hr)
    . subst hR2; exact List.prefix_append q [true]

/-- Every edge in `treeEdgesAux q T` has `q` as a strict prefix. -/
theorem treeEdgesAux_prefix (q : List Bool) (T : BinTree) :
    forall e, Membership.mem (treeEdgesAux q T) e -> List.IsPrefix q e /\ q.length < e.length := by
  induction T generalizing q with
  | leaf =>
    intro e he
    simp [treeEdgesAux] at he
  | one c ih =>
    intro e he
    simp only [treeEdgesAux, List.mem_cons] at he
    rcases he with rfl | hc
    . exact And.intro (List.prefix_append q [false]) (by simp)
    . cases ih (q ++ [false]) e hc with | _ hp hl =>
      exact And.intro ((List.prefix_append q [false]).trans hp) (by simp at hl; omega)
  | two l r ihl ihr =>
    intro e he
    simp only [treeEdgesAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((hL | hl) | hR) | hr
    . subst hL; exact And.intro (List.prefix_append q [false]) (by simp)
    . cases ihl (q ++ [false]) e hl with | _ hp hl' =>
      exact And.intro ((List.prefix_append q [false]).trans hp) (by simp at hl'; omega)
    . subst hR; exact And.intro (List.prefix_append q [true]) (by simp)
    . cases ihr (q ++ [true]) e hr with | _ hp hr' =>
      exact And.intro ((List.prefix_append q [true]).trans hp) (by simp at hr'; omega)

/-- All edges in `treeEdgesAux pref T` are pairwise distinct. -/
theorem treeEdgesAux_nodup (pref : List Bool) (T : BinTree) :
    (treeEdgesAux pref T).Nodup := by
  induction T generalizing pref with
  | leaf => simp [treeEdgesAux]
  | one c ih =>
    simp only [treeEdgesAux, List.nodup_cons]
    refine And.intro ?_ (ih (pref ++ [false]))
    intro hmem
    have h := (treeEdgesAux_prefix (pref ++ [false]) c (pref ++ [false]) hmem).2
    simp at h
  | two l r ihl ihr =>
    simp only [treeEdgesAux]
    have hl : ([pref ++ [false]] ++ treeEdgesAux (pref ++ [false]) l).Nodup := by
      refine (List.nodup_singleton _).append (ihl (pref ++ [false])) ?_
      intro e he1 he2
      simp only [List.mem_singleton] at he1; subst he1
      have h := (treeEdgesAux_prefix (pref ++ [false]) l _ he2).2
      simp at h
    have hr : ([pref ++ [true]] ++ treeEdgesAux (pref ++ [true]) r).Nodup := by
      refine (List.nodup_singleton _).append (ihr (pref ++ [true])) ?_
      intro e he1 he2
      simp only [List.mem_singleton] at he1; subst he1
      have h := (treeEdgesAux_prefix (pref ++ [true]) r _ he2).2
      simp at h
    simpa [List.append_assoc] using hl.append hr (fun e heL heR => by
      have hpL : List.IsPrefix (pref ++ [false]) e := by
        simp only [List.mem_append, List.mem_singleton] at heL
        rcases heL with rfl | hmem
        . exact List.prefix_refl _
        . exact (treeEdgesAux_prefix (pref ++ [false]) l e hmem).1
      have hpR : List.IsPrefix (pref ++ [true]) e := by
        simp only [List.mem_append, List.mem_singleton] at heR
        rcases heR with rfl | hmem
        . exact List.prefix_refl _
        . exact (treeEdgesAux_prefix (pref ++ [true]) r e hmem).1
      cases hpL with | _ s1 hs1 =>
      cases hpR with | _ s2 hs2 =>
      have heq := hs1.trans hs2.symm
      simp only [List.append_assoc, List.cons_append] at heq
      have heq2 := List.append_cancel_left heq
      injection heq2 with hf
      cases hf)

/-- All edge-visit entries in `traversalAux pref T` are pairwise distinct. -/
theorem traversalAux_nodup (pref : List Bool) (T : BinTree) :
    (traversalAux pref T).Nodup := by
  induction T generalizing pref with
  | leaf => simp [traversalAux]
  | one c ih =>
    simp only [traversalAux]
    have hc := ih (pref ++ [false])
    have hgt : forall p, Membership.mem (traversalAux (pref ++ [false]) c) p ->
        (pref ++ [false]).length < p.1.length :=
      traversalAux_length_gt (pref ++ [false]) c
    refine (List.Nodup.append (List.nodup_singleton _) hc ?_).append (List.nodup_singleton _) ?_
    . intro p hp1 hp2
      simp only [List.mem_singleton] at hp1; subst hp1
      have h := hgt _ hp2; simp at h
    . intro p hp1 hp2
      simp only [List.mem_singleton] at hp2; subst hp2
      rcases List.mem_append.mp hp1 with hpL | hpc
      . simp at hpL
      . have h := hgt _ hpc; simp at h
  | two l r ihl ihr =>
    simp only [traversalAux]
    have hl := ihl (pref ++ [false])
    have hr := ihr (pref ++ [true])
    have hgtL := traversalAux_length_gt (pref ++ [false]) l
    have hgtR := traversalAux_length_gt (pref ++ [true]) r
    have hDisjLR : forall p q,
        Membership.mem ([(pref ++ [false], false)] ++ traversalAux (pref ++ [false]) l ++
          [(pref ++ [false], true)]) p ->
        Membership.mem ([(pref ++ [true], false)] ++ traversalAux (pref ++ [true]) r ++
          [(pref ++ [true], true)]) q -> Ne p q := by
      intro p q hp hq hpq; subst hpq
      have hpP : List.IsPrefix (pref ++ [false]) p.1 := by
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with (h | h) | h
        . subst h; exact List.prefix_refl _
        . exact traversalAux_prefix (pref ++ [false]) l p (by simpa using h)
        . subst h; exact List.prefix_refl _
      have hqP : List.IsPrefix (pref ++ [true]) p.1 := by
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with (h | h) | h
        . subst h; exact List.prefix_refl _
        . exact traversalAux_prefix (pref ++ [true]) r p (by simpa using h)
        . subst h; exact List.prefix_refl _
      cases hpP with | _ s1 hs1 =>
      cases hqP with | _ s2 hs2 =>
      have heq := hs1.trans hs2.symm
      simp only [List.append_assoc, List.cons_append] at heq
      have heq2 := List.append_cancel_left heq
      injection heq2 with hf
      cases hf
    have hnodL : ([(pref ++ [false], false)] ++ traversalAux (pref ++ [false]) l ++
        [(pref ++ [false], true)]).Nodup := by
      refine (List.Nodup.append (List.nodup_singleton _) hl ?_).append (List.nodup_singleton _) ?_
      . intro p hp1 hp2
        simp only [List.mem_singleton] at hp1; subst hp1
        have h := hgtL _ hp2; simp at h
      . intro p hp1 hp2
        simp only [List.mem_singleton] at hp2; subst hp2
        rcases List.mem_append.mp hp1 with hp1 | hp1
        . simp at hp1
        . have h := hgtL _ hp1; simp at h
    have hnodR : ([(pref ++ [true], false)] ++ traversalAux (pref ++ [true]) r ++
        [(pref ++ [true], true)]).Nodup := by
      refine (List.Nodup.append (List.nodup_singleton _) hr ?_).append (List.nodup_singleton _) ?_
      . intro p hp1 hp2
        simp only [List.mem_singleton] at hp1; subst hp1
        have h := hgtR _ hp2; simp at h
      . intro p hp1 hp2
        simp only [List.mem_singleton] at hp2; subst hp2
        rcases List.mem_append.mp hp1 with hp1 | hp1
        . simp at hp1
        . have h := hgtR _ hp1; simp at h
    simpa [List.append_assoc] using
      hnodL.append hnodR (fun x hx hy => False.elim (hDisjLR x x hx hy rfl))

/-! ## Section 2: Tree Derivations and Forward Translation -/

/-- A tree derivation over `T` assigns optional signs (`true` = `+`, `false` = `-`) to traversal
positions such that at every depth `t`, the derived subsequence is empty or `[true, false]`. -/
structure TreeDeriv (T : BinTree) where
  val : Prod (List Bool) Bool -> Option Bool
  depth_valid : forall t : Nat,
    ((traversal T).filter fun p => p.1.length == t).filterMap val = [] \/
      ((traversal T).filter fun p => p.1.length == t).filterMap val = [true, false]

/-- The bracket word derived by `d : TreeDeriv T`. -/
def derivWord (T : BinTree) (d : TreeDeriv T) : List Bool :=
  (traversal T).filterMap d.val

private theorem derivWord_maxDepth {T : BinTree} (p : Prod (List Bool) Bool)
    (hp : Membership.mem (traversal T) p) :
    1 <= p.1.length /\ p.1.length <= maxTreeDepth T := by
  refine And.intro (traversalAux_length_gt [] T p hp) ?_
  exact foldl_max_mem (mem_treeEdgesAux_of_traversalAux [] T p hp)

/-- Tags every emitted bracket in a traversal list with its word index, edge depth, and sign. -/
def derivTaggedAux : Nat -> List (Prod (List Bool) Bool) ->
    (Prod (List Bool) Bool -> Option Bool) -> List (Prod Nat (Prod Nat Bool))
  | _, [], _ => []
  | idx, p :: ps, val =>
    match val p with
    | none => derivTaggedAux idx ps val
    | some b => (idx, p.1.length, b) :: derivTaggedAux (idx + 1) ps val

private theorem derivTaggedAux_map_bool (idx : Nat) (trav : List (Prod (List Bool) Bool))
    (val : Prod (List Bool) Bool -> Option Bool) :
    (derivTaggedAux idx trav val).map (fun q => q.2.2) = trav.filterMap val := by
  induction trav generalizing idx with
  | nil => simp [derivTaggedAux]
  | cons p ps ih =>
    simp only [derivTaggedAux, List.filterMap_cons]
    cases val p with
    | none => exact ih idx
    | some b => simp [ih (idx + 1)]

private theorem derivTaggedAux_length (idx : Nat) (trav : List (Prod (List Bool) Bool))
    (val : Prod (List Bool) Bool -> Option Bool) :
    (derivTaggedAux idx trav val).length = (trav.filterMap val).length := by
  rw [<- derivTaggedAux_map_bool idx trav val, List.length_map]

private theorem derivTaggedAux_map_idx (idx : Nat) (trav : List (Prod (List Bool) Bool))
    (val : Prod (List Bool) Bool -> Option Bool) :
    (derivTaggedAux idx trav val).map Prod.fst = List.range' idx (trav.filterMap val).length := by
  induction trav generalizing idx with
  | nil => simp [derivTaggedAux]
  | cons p ps ih =>
    simp only [derivTaggedAux, List.filterMap_cons]
    cases val p with
    | none => exact ih idx
    | some b => simp [List.length_cons, List.range'_succ, ih (idx + 1)]

private theorem derivTaggedAux_append (idx : Nat) (xs ys : List (Prod (List Bool) Bool))
    (val : Prod (List Bool) Bool -> Option Bool) :
    derivTaggedAux idx (xs ++ ys) val =
      derivTaggedAux idx xs val ++ derivTaggedAux (idx + (xs.filterMap val).length) ys val := by
  induction xs generalizing idx with
  | nil => simp [derivTaggedAux]
  | cons hd tl ih =>
    simp only [List.cons_append, derivTaggedAux, List.filterMap_cons]
    cases val hd with
    | none => exact ih idx
    | some b =>
      simp only [List.length_cons, List.cons_append]
      congr 1
      have h := ih (idx + 1)
      rw [show idx + ((tl.filterMap val).length + 1) = idx + 1 + (tl.filterMap val).length by omega]
      exact h

private theorem derivTaggedAux_mem_depth {idx : Nat} {trav : List (Prod (List Bool) Bool)}
    {val : Prod (List Bool) Bool -> Option Bool} {q : Prod Nat (Prod Nat Bool)}
    (hq : Membership.mem (derivTaggedAux idx trav val) q) :
    Exists (fun p => Membership.mem trav p /\ val p = some q.2.2 /\ p.1.length = q.2.1) := by
  induction trav generalizing idx with
  | nil => simp [derivTaggedAux] at hq
  | cons p ps ih =>
    simp only [derivTaggedAux] at hq
    cases hvp : val p with
    | none =>
      rw [hvp] at hq
      cases ih hq with | _ p' _hm0 => cases _hm0 with | _ hp' _hm1 => cases _hm1 with | _ hv' hl' =>
      exact Exists.intro p' (And.intro (List.mem_cons_of_mem p hp') (And.intro hv' hl'))
    | some b =>
      rw [hvp] at hq
      rcases List.mem_cons.mp hq with rfl | htl
      . exact Exists.intro p (And.intro List.mem_cons_self (And.intro hvp rfl))
      . cases ih htl with | _ p' _hm0 => cases _hm0 with | _ hp' _hm1 => cases _hm1 with | _ hv' hl' =>
        exact Exists.intro p' (And.intro (List.mem_cons_of_mem p hp') (And.intro hv' hl'))

private theorem derivTaggedAux_filter_depth (idx : Nat) (trav : List (Prod (List Bool) Bool))
    (val : Prod (List Bool) Bool -> Option Bool) (t : Nat) :
    ((derivTaggedAux idx trav val).filter fun q => q.2.1 == t).map (fun q => q.2.2) =
      (trav.filter fun p => p.1.length == t).filterMap val := by
  induction trav generalizing idx with
  | nil => simp [derivTaggedAux]
  | cons p ps ih =>
    simp only [derivTaggedAux, List.filter_cons]
    by_cases ht : (p.1.length == t) = true
    . simp only [ht, ite_true, List.filterMap_cons]
      cases hvp : val p with
      | none => simp [ih idx]
      | some b => simp [ht, ih (idx + 1)]
    . have hf : (p.1.length == t) = false := Bool.eq_false_iff.mpr ht
      simp only [hf]
      cases hvp : val p with
      | none => simp [ih idx]
      | some b => simp [hf, ih (idx + 1)]

private theorem derivTaggedAux_getElem? (idx : Nat) (trav : List (Prod (List Bool) Bool))
    (val : Prod (List Bool) Bool -> Option Bool) {q : Prod Nat (Prod Nat Bool)}
    (hq : Membership.mem (derivTaggedAux idx trav val) q) :
    idx <= q.1 /\ q.1 < idx + (trav.filterMap val).length /\
      (trav.filterMap val)[q.1 - idx]? = some q.2.2 := by
  induction trav generalizing idx with
  | nil => simp [derivTaggedAux] at hq
  | cons p ps ih =>
    simp only [derivTaggedAux] at hq
    simp only [List.filterMap_cons]
    cases hvp : val p with
    | none =>
      rw [hvp] at hq
      exact ih idx hq
    | some b =>
      rw [hvp] at hq
      rcases List.mem_cons.mp hq with rfl | htl
      . simp
      . cases ih (idx + 1) htl with | _ h1 _hm0 => cases _hm0 with | _ h2 h3 =>
        refine And.intro (by omega) (And.intro (by simp; omega) ?_)
        have hsub : q.1 - idx = (q.1 - (idx + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
        exact h3

private theorem mem_range'_one {a s n : Nat} (h : Membership.mem (List.range' s n) a) :
    s <= a /\ a < s + n := by
  induction n generalizing s with
  | zero => simp at h
  | succ k ih =>
    rw [List.range'_succ, List.mem_cons] at h
    rcases h with rfl | hk
    . omega
    . have h' := ih hk; omega

private theorem derivTaggedAux_idx_lt_of_append {idx : Nat} {trav : List (Prod (List Bool) Bool)}
    {val : Prod (List Bool) Bool -> Option Bool} {q1 q2 : Prod Nat (Prod Nat Bool)}
    (hq : List.Sublist [q1, q2] (derivTaggedAux idx trav val)) : q1.1 < q2.1 := by
  have hmap := derivTaggedAux_map_idx idx trav val
  have hsub := hq.map Prod.fst
  rw [hmap] at hsub
  clear hq hmap
  generalize (trav.filterMap val).length = len at hsub
  induction len generalizing idx with
  | zero => simp [List.range'] at hsub
  | succ m ih =>
    have hsub' : List.Sublist [q1.1, q2.1] (idx :: List.range' (idx + 1) m) := by
      simpa [List.range'_succ] using hsub
    cases hsub' with
    | cons _ hsub1 => exact ih hsub1
    | cons_cons _ hsub1 =>
      have hmem : Membership.mem (List.range' (q1.1 + 1) m) q2.1 :=
        hsub1.subset List.mem_cons_self
      have h := mem_range'_one hmem
      omega

private def extractPairAt (tagged : List (Prod Nat (Prod Nat Bool))) (t : Nat) :
    List (Prod Nat Nat) :=
  match tagged.filter fun q => q.2.1 == t with
  | [(i1, _, true), (i2, _, false)] => [(i1, i2)]
  | _ => []

private theorem mem_extractPairAt {tagged : List (Prod Nat (Prod Nat Bool))} {t : Nat}
    {pr : Prod Nat Nat} (hpr : Membership.mem (extractPairAt tagged t) pr) :
    Exists (fun d1 => Exists (fun d2 =>
      Membership.mem tagged (pr.1, d1, true) /\
      Membership.mem tagged (pr.2, d2, false) /\
      d1 = t /\ d2 = t /\
      List.Sublist [(pr.1, d1, true), (pr.2, d2, false)] tagged)) := by
  unfold extractPairAt at hpr
  cases hfil : tagged.filter fun q => q.2.1 == t with
  | nil => rw [hfil] at hpr; simp at hpr
  | cons q1 rest =>
    cases rest with
    | nil => rw [hfil] at hpr; simp at hpr
    | cons q2 rest2 =>
      cases rest2 with
      | cons _ _ => rw [hfil] at hpr; simp at hpr
      | nil =>
        cases q1 with | _ i1 _hm0 => cases _hm0 with | _ d1 b1 =>
        cases q2 with | _ i2 _hm0 => cases _hm0 with | _ d2 b2 =>
        cases b1 <;> cases b2 <;> simp [hfil] at hpr
        subst hpr
        have hsub : List.Sublist [(i1, d1, true), (i2, d2, false)] tagged := by
          rw [<- hfil]
          exact List.filter_sublist
        have hm1 : Membership.mem (tagged.filter fun q => q.2.1 == t) (i1, d1, true) := by
          rw [hfil]; simp
        have hm2 : Membership.mem (tagged.filter fun q => q.2.1 == t) (i2, d2, false) := by
          rw [hfil]; simp
        rw [List.mem_filter] at hm1 hm2
        exact Exists.intro d1 (Exists.intro d2 (And.intro hm1.1 (And.intro hm2.1
          (And.intro (by simpa using hm1.2) (And.intro (by simpa using hm2.2) hsub)))))

private theorem intervalCount_erasedDepthAux (pref : List Bool) (T : BinTree) (idx t0 : Nat)
    (val : Prod (List Bool) Bool -> Option Bool) (ht0 : pref.length < t0) :
    intervalCount (((derivTaggedAux idx (traversalAux pref T) val).filter
        fun q => decide (t0 <= q.2.1)).map Prod.fst).toFinset <=
      ((treeEdgesAux pref T).filter fun e => e.length == t0).length := by
  induction T generalizing pref idx with
  | leaf =>
    simp [traversalAux, treeEdgesAux, derivTaggedAux, intervalCount]
  | one c ih =>
    let e := pref ++ [false]
    have helen : e.length = pref.length + 1 := by simp [e]
    by_cases heEq : e.length = t0
    . have hall : forall q, Membership.mem (derivTaggedAux idx (traversalAux pref (.one c)) val) q ->
          t0 <= q.2.1 := by
        intro q hq
        cases derivTaggedAux_mem_depth hq with | _ p _hm0 => cases _hm0 with | _ hp _hm1 =>
        cases _hm1 with | _ _ hl =>
        have hgt := traversalAux_length_gt pref (.one c) p hp
        omega
      have hfil : ((derivTaggedAux idx (traversalAux pref (.one c)) val).filter
          fun q => decide (t0 <= q.2.1)) = derivTaggedAux idx (traversalAux pref (.one c)) val :=
        List.filter_eq_self.mpr (fun q hq => decide_eq_true (hall q hq))
      rw [hfil, derivTaggedAux_map_idx]
      have hicc := intervalCount_range'_le idx ((traversalAux pref (.one c)).filterMap val).length
      refine le_trans hicc ?_
      dsimp only [treeEdgesAux]
      rw [List.filter_cons]
      have hb : ((pref ++ [false]).length == t0) = true := beq_iff_eq.mpr heEq
      simp only [hb, ite_true, List.length_cons]
      omega
    . have hlt : e.length < t0 := by omega
      have heTrav : traversalAux pref (.one c) = [(e, false)] ++ traversalAux e c ++ [(e, true)] :=
        rfl
      have hsplit : ((derivTaggedAux idx ([(e, false)] ++ traversalAux e c ++ [(e, true)]) val).filter
          fun q => decide (t0 <= q.2.1)).map Prod.fst =
          ((derivTaggedAux (idx + (if (val (e, false)).isSome then 1 else 0))
            (traversalAux e c) val).filter fun q => decide (t0 <= q.2.1)).map Prod.fst := by
        simp only [derivTaggedAux, List.cons_append, List.nil_append]
        have hn : Not (t0 <= pref.length + 1) := by omega
        cases val (e, false) with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero]
          clear heTrav
          induction (traversalAux e c) generalizing idx with
          | nil =>
            simp only [derivTaggedAux, List.nil_append]
            cases val (e, true) <;> simp [helen, hn]
          | cons hd tl ih2 =>
            simp only [List.cons_append, derivTaggedAux]
            cases val hd with
            | none => exact ih2 idx
            | some b =>
              simp only [List.filter_cons]
              by_cases hb : decide (t0 <= hd.1.length) = true
              . simp [hb, ih2 (idx + 1)]
              . simp [hb, ih2 (idx + 1)]
        | some b0 =>
          simp only [Option.isSome_some, ite_true, List.filter_cons, helen,
            decide_eq_true_eq, hn, ite_false]
          clear heTrav
          induction (traversalAux e c) generalizing idx with
          | nil =>
            simp only [derivTaggedAux, List.nil_append]
            cases val (e, true) <;> simp [helen, hn]
          | cons hd tl ih2 =>
            simp only [List.cons_append, derivTaggedAux]
            cases val hd with
            | none => exact ih2 idx
            | some b =>
              simp only [List.filter_cons]
              by_cases hb : decide (t0 <= hd.1.length) = true
              . simp [hb, ih2 (idx + 1)]
              . simp [hb, ih2 (idx + 1)]
      rw [heTrav, hsplit]
      have hih := ih e (idx + (if (val (e, false)).isSome then 1 else 0)) hlt
      refine le_trans hih ?_
      have hne' : ((pref ++ [false]).length == t0) = false := beq_false_of_ne (by omega)
      dsimp only [treeEdgesAux]
      rw [List.filter_cons, hne']
      simp [e]
  | two l r ihl ihr =>
    let eL := pref ++ [false]
    let eR := pref ++ [true]
    have heTrav : traversalAux pref (.two l r) =
        ([(eL, false)] ++ traversalAux eL l ++ [(eL, true)]) ++
          ([(eR, false)] ++ traversalAux eR r ++ [(eR, true)]) := by
      simp [traversalAux, eL, eR, List.append_assoc]
    rw [heTrav, derivTaggedAux_append]
    rw [List.filter_append, List.map_append, List.toFinset_append]
    refine le_trans (intervalCount_union_le _ _) ?_
    let xsL := [(eL, false)] ++ traversalAux eL l ++ [(eL, true)]
    let xsR := [(eR, false)] ++ traversalAux eR r ++ [(eR, true)]
    by_cases heEq : pref.length + 1 = t0
    . have hallL : forall q, Membership.mem (derivTaggedAux idx xsL val) q -> t0 <= q.2.1 := by
        intro q hq
        cases derivTaggedAux_mem_depth hq with | _ p _hm0 => cases _hm0 with | _ hp _hm1 =>
        cases _hm1 with | _ _ hl =>
        simp only [xsL, List.mem_append, List.mem_singleton] at hp
        rcases hp with (h | h) | h
        . subst h; simp only [eL, List.length_append, List.length_singleton] at hl; omega
        . have hgt := traversalAux_length_gt eL l p h
          simp only [eL, List.length_append, List.length_singleton] at hgt; omega
        . subst h; simp only [eL, List.length_append, List.length_singleton] at hl; omega
      have hallR : forall q,
          Membership.mem (derivTaggedAux (idx + (xsL.filterMap val).length) xsR val) q ->
          t0 <= q.2.1 := by
        intro q hq
        cases derivTaggedAux_mem_depth hq with | _ p _hm0 => cases _hm0 with | _ hp _hm1 =>
        cases _hm1 with | _ _ hl =>
        simp only [xsR, List.mem_append, List.mem_singleton] at hp
        rcases hp with (h | h) | h
        . subst h; simp only [eR, List.length_append, List.length_singleton] at hl; omega
        . have hgt := traversalAux_length_gt eR r p h
          simp only [eR, List.length_append, List.length_singleton] at hgt; omega
        . subst h; simp only [eR, List.length_append, List.length_singleton] at hl; omega
      have hfL : ((derivTaggedAux idx xsL val).filter fun q => decide (t0 <= q.2.1)).map Prod.fst =
          List.range' idx (xsL.filterMap val).length := by
        rw [List.filter_eq_self.mpr (fun q hq => decide_eq_true (hallL q hq)),
          derivTaggedAux_map_idx]
      have hfR : ((derivTaggedAux (idx + (xsL.filterMap val).length) xsR val).filter
          fun q => decide (t0 <= q.2.1)).map Prod.fst =
          List.range' (idx + (xsL.filterMap val).length) (xsR.filterMap val).length := by
        rw [List.filter_eq_self.mpr (fun q hq => decide_eq_true (hallR q hq)),
          derivTaggedAux_map_idx]
      rw [hfL, hfR]
      refine le_trans (Nat.add_le_add (intervalCount_range'_le _ _) (intervalCount_range'_le _ _)) ?_
      have hbL : ((pref ++ [false]).length == t0) = true := beq_iff_eq.mpr (by simp [heEq])
      have hbR : ((pref ++ [true]).length == t0) = true := beq_iff_eq.mpr (by simp [heEq])
      dsimp only [treeEdgesAux]
      rw [List.filter_append, List.filter_append, List.filter_append,
        List.filter_cons, hbL, List.filter_cons, hbR]
      simp only [ite_true, List.filter_nil, List.length_append, List.length_cons]
      omega
    . have hltL : eL.length < t0 := by simp [eL]; omega
      have hltR : eR.length < t0 := by simp [eR]; omega
      have hstrip : forall (e0 : List Bool) (sub : BinTree) (i0 : Nat),
          e0.length < t0 ->
          ((derivTaggedAux i0 ([(e0, false)] ++ traversalAux e0 sub ++ [(e0, true)]) val).filter
            fun q => decide (t0 <= q.2.1)).map Prod.fst =
          ((derivTaggedAux (i0 + (if (val (e0, false)).isSome then 1 else 0))
            (traversalAux e0 sub) val).filter fun q => decide (t0 <= q.2.1)).map Prod.fst := by
        intro e0 sub i0 he0lt
        have hn : Not (t0 <= e0.length) := by omega
        simp only [List.cons_append, List.nil_append, derivTaggedAux]
        cases val (e0, false) with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero]
          induction (traversalAux e0 sub) generalizing i0 with
          | nil =>
            simp only [derivTaggedAux, List.nil_append]
            cases val (e0, true) <;> simp [hn]
          | cons hd tl ihs =>
            simp only [List.cons_append, derivTaggedAux]
            cases val hd with
            | none => exact ihs i0
            | some b =>
              simp only [List.filter_cons]
              by_cases hb : decide (t0 <= hd.1.length) = true
              . simp [hb, ihs (i0 + 1)]
              . simp [hb, ihs (i0 + 1)]
        | some b0 =>
          simp only [Option.isSome_some, ite_true, List.filter_cons,
            decide_eq_true_eq, hn, ite_false]
          induction (traversalAux e0 sub) generalizing i0 with
          | nil =>
            simp only [derivTaggedAux, List.nil_append]
            cases val (e0, true) <;> simp [hn]
          | cons hd tl ihs =>
            simp only [List.cons_append, derivTaggedAux]
            cases val hd with
            | none => exact ihs i0
            | some b =>
              simp only [List.filter_cons]
              by_cases hb : decide (t0 <= hd.1.length) = true
              . simp [hb, ihs (i0 + 1)]
              . simp [hb, ihs (i0 + 1)]
      rw [hstrip eL l idx hltL, hstrip eR r _ hltR]
      refine le_trans (Nat.add_le_add (ihl eL _ hltL) (ihr eR _ hltR)) ?_
      simp [treeEdgesAux, eL, eR,
        show (pref.length + 1 == t0) = false from beq_false_of_ne heEq,
        List.filter_append, List.length_append]

/-- Converts a `TreeDeriv T` into a valid `Repairing (derivWord T d)` of width at most
`treeWidth T`. -/
def treeDerivToRepairing (T : BinTree) (d : TreeDeriv T) : Repairing (derivWord T d) :=
  let tagged := derivTaggedAux 0 (traversal T) d.val
  let depthOrder := (List.range (maxTreeDepth T)).reverse.map (fun x => x + 1)
  let ps := depthOrder.flatMap (extractPairAt tagged)
  { pairs := ps
    pairs_valid := by
      intro pr hpr
      cases List.mem_flatMap.mp hpr with | _ t _hm0 => cases _hm0 with | _ _ hpt =>
      cases mem_extractPairAt hpt with | _ d1 _hm0 => cases _hm0 with | _ d2 _hm1 => cases _hm1 with | _ hq1 _hm2 =>
      cases _hm2 with | _ hq2 _hm3 => cases _hm3 with | _ _ _hm4 => cases _hm4 with | _ _ hsub =>
      cases derivTaggedAux_getElem? 0 (traversal T) d.val hq1 with | _ _ _hm0 => cases _hm0 with | _ _ hg1 =>
      cases derivTaggedAux_getElem? 0 (traversal T) d.val hq2 with | _ _ _hm0 => cases _hm0 with | _ h2b hg2 =>
      have hlt := derivTaggedAux_idx_lt_of_append hsub
      refine And.intro hlt (And.intro ?_ (And.intro ?_ ?_))
      . simpa [derivWord] using h2b
      . simpa [derivWord] using hg1
      . simpa [derivWord] using hg2
    pairs_nodup := by
      let tagged := derivTaggedAux 0 (traversal T) d.val
      have hidx_nodup : (tagged.map Prod.fst).Nodup := by
        rw [derivTaggedAux_map_idx]
        exact List.nodup_range'
      have hsub_all : forall t,
          forall i, Membership.mem ((extractPairAt tagged t).flatMap fun pr => [pr.1, pr.2]) i ->
            Membership.mem ((tagged.filter fun q => q.2.1 == t).map Prod.fst) i := by
        intro t i hi
        cases List.mem_flatMap.mp hi with | _ pr _hm0 => cases _hm0 with | _ hpr hipr =>
        unfold extractPairAt at hpr
        cases hfil : tagged.filter fun q => q.2.1 == t with
        | nil => rw [hfil] at hpr; simp at hpr
        | cons q1 rest =>
          cases rest with
          | nil => rw [hfil] at hpr; simp at hpr
          | cons q2 rest2 =>
            cases rest2 with
            | cons _ _ => rw [hfil] at hpr; simp at hpr
            | nil =>
              cases q1 with | _ i1 _hm0 => cases _hm0 with | _ d1 b1 =>
              cases q2 with | _ i2 _hm0 => cases _hm0 with | _ d2 b2 =>
              cases b1 <;> cases b2 <;> simp [hfil] at hpr
              rw [hpr] at hipr
              rcases List.mem_cons.mp hipr with hi1 | h2
              . refine List.mem_map.mpr (Exists.intro (i1, d1, true) (And.intro ?_ hi1.symm))
                simp
              . have hi2 : i = i2 := by simpa using h2
                refine List.mem_map.mpr (Exists.intro (i2, d2, false) (And.intro ?_ hi2.symm))
                simp
      have hnod_t : forall t, ((extractPairAt tagged t).flatMap fun pr => [pr.1, pr.2]).Nodup := by
        intro t
        unfold extractPairAt
        cases hfil : tagged.filter fun q => q.2.1 == t with
        | nil => simp
        | cons q1 rest =>
          cases rest with
          | nil => simp
          | cons q2 rest2 =>
            cases rest2 with
            | cons _ _ => simp
            | nil =>
              cases q1 with | _ i1 _hm0 => cases _hm0 with | _ d1 b1 =>
              cases q2 with | _ i2 _hm0 => cases _hm0 with | _ d2 b2 =>
              cases b1 <;> cases b2 <;> simp
              have hsub : List.Sublist [(i1, d1, true), (i2, d2, false)] tagged := by
                rw [<- hfil]; exact List.filter_sublist
              have hlt := derivTaggedAux_idx_lt_of_append hsub
              omega
      have hdisj : forall t1 t2, Ne t1 t2 ->
          List.Disjoint ((extractPairAt tagged t1).flatMap fun pr => [pr.1, pr.2])
            ((extractPairAt tagged t2).flatMap fun pr => [pr.1, pr.2]) := by
        intro t1 t2 hne i hi1 hi2
        have h1 := hsub_all t1 i hi1
        have h2 := hsub_all t2 i hi2
        cases List.mem_map.mp h1 with | _ q1 _hm0 => cases _hm0 with | _ hq1 _hrfl2 =>
        subst _hrfl2
        cases List.mem_map.mp h2 with | _ q2 _hm0 => cases _hm0 with | _ hq2 hqeq =>
        have hdep : q1.2.1 = t1 /\ q2.2.1 = t2 := by
          rw [List.mem_filter] at hq1 hq2
          exact And.intro (by simpa using hq1.2) (by simpa using hq2.2)
        have hget : forall (xs : List (Prod Nat (Prod Nat Bool)))
            (a b : Prod Nat (Prod Nat Bool)),
            (xs.map Prod.fst).Nodup -> Membership.mem xs a -> Membership.mem xs b ->
            a.1 = b.1 -> a = b := by
          intro xs
          induction xs with
          | nil => intro a b _ ha; cases ha
          | cons x xs ihxs =>
            intro a b hnd ha hb heq1
            rw [List.map_cons, List.nodup_cons] at hnd
            rcases List.mem_cons.mp ha with rfl | hax
            . rcases List.mem_cons.mp hb with rfl | hbx
              . rfl
              . exact False.elim (hnd.1 (List.mem_map.mpr (Exists.intro b (And.intro hbx heq1.symm))))
            . rcases List.mem_cons.mp hb with rfl | hbx
              . exact False.elim (hnd.1 (List.mem_map.mpr (Exists.intro a (And.intro hax heq1))))
              . exact ihxs a b hnd.2 hax hbx heq1
        have hsame := hget tagged q1 q2 hidx_nodup (List.mem_of_mem_filter hq1)
          (List.mem_of_mem_filter hq2) hqeq.symm
        rw [hsame] at hdep
        exact hne (hdep.1.symm.trans hdep.2)
      have hdn : depthOrder.Nodup :=
        (List.nodup_reverse.mpr List.nodup_range).map (fun _ _ h => by omega)
      change (ps.flatMap fun pr => [pr.1, pr.2]).Nodup
      dsimp only [ps]
      clear hsub_all
      revert hdn
      induction depthOrder with
      | nil => intro _; simp
      | cons t ts ihts =>
        intro hdn
        rw [List.nodup_cons] at hdn
        rw [List.flatMap_cons, List.flatMap_append]
        refine (hnod_t t).append (ihts hdn.2) ?_
        intro i hi1 hi2
        cases List.mem_flatMap.mp hi2 with | _ pr _hm0 => cases _hm0 with | _ hpr hipr =>
        cases List.mem_flatMap.mp hpr with | _ t2 _hm0 => cases _hm0 with | _ ht2 hpt2 =>
        have hne : Ne t t2 := fun heq => hdn.1 (by rw [heq]; exact ht2)
        exact hdisj t t2 hne hi1 (List.mem_flatMap.mpr (Exists.intro pr (And.intro hpt2 hipr)))
    pairs_cover := by
      intro i hi
      let tagged := derivTaggedAux 0 (traversal T) d.val
      have himem : Membership.mem (tagged.map Prod.fst) i := by
        rw [derivTaggedAux_map_idx]
        simp only [derivWord] at hi
        rw [range'_eq_map_range, List.mem_map]
        exact Exists.intro i (And.intro (List.mem_range.mpr hi) (by omega))
      cases List.mem_map.mp himem with | _ q _hm0 => cases _hm0 with | _ hq _hrfl2 =>
      subst _hrfl2
      cases q with | _ qi _hm0 => cases _hm0 with | _ qd qb =>
      cases derivTaggedAux_mem_depth hq with | _ p _hm0 => cases _hm0 with | _ hpTrav _hm1 =>
      cases _hm1 with | _ _ hplen =>
      cases derivWord_maxDepth p hpTrav with | _ hbd1 hbd2 =>
      dsimp only at hplen
      rw [hplen] at hbd1 hbd2
      have hqd_in : Membership.mem depthOrder qd :=
        List.mem_map.mpr (Exists.intro (qd - 1)
          (And.intro (List.mem_reverse.mpr (List.mem_range.mpr (by omega))) (by omega)))
      have hfil := derivTaggedAux_filter_depth 0 (traversal T) d.val qd
      have hdv := d.depth_valid qd
      rw [<- hfil] at hdv
      have hqfil : Membership.mem (tagged.filter fun x => x.2.1 == qd) (qi, qd, qb) :=
        List.mem_filter.mpr (And.intro hq (by simp))
      rcases hdv with h0 | htf
      . have hmap0 := congrArg (fun l => Membership.mem l qb) h0
        simp only [List.not_mem_nil, eq_iff_iff, iff_false] at hmap0
        exact False.elim (hmap0 (List.mem_map.mpr (Exists.intro (qi, qd, qb) (And.intro hqfil rfl))))
      . have hlen2 : (tagged.filter fun x => x.2.1 == qd).length = 2 := by
          have h := congrArg List.length htf
          simpa using h
        cases hfilList : tagged.filter fun x => x.2.1 == qd with
        | nil => rw [hfilList] at hlen2; simp at hlen2
        | cons x1 xs1 =>
          cases xs1 with
          | nil => rw [hfilList] at hlen2; simp at hlen2
          | cons x2 xs2 =>
            cases xs2 with
            | cons _ _ => rw [hfilList] at hlen2; simp at hlen2
            | nil =>
              rw [hfilList] at htf
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at htf
              cases x1 with | _ i1 _hm0 => cases _hm0 with | _ d1 b1 =>
              cases x2 with | _ i2 _hm0 => cases _hm0 with | _ d2 b2 =>
              dsimp only at htf
              cases htf with | _ _hrfl0 _hrfl1 =>
              subst _hrfl0; subst _hrfl1
              have hextr : Membership.mem (extractPairAt tagged qd) (i1, i2) := by
                simp [extractPairAt, hfilList]
              have hmemps : Membership.mem ps (i1, i2) :=
                List.mem_flatMap.mpr (Exists.intro qd (And.intro hqd_in hextr))
              rw [hfilList] at hqfil
              rcases List.mem_cons.mp hqfil with hq1 | hq2
              . injection hq1 with hqi
                rw [hqi]
                exact List.mem_flatMap.mpr (Exists.intro (i1, i2) (And.intro hmemps (by simp)))
              . have hq2' : (qi, qd, qb) = (i2, d2, false) := by simpa using hq2
                injection hq2' with hqi
                rw [hqi]
                exact List.mem_flatMap.mpr (Exists.intro (i1, i2) (And.intro hmemps (by simp))) }

private theorem range_reverse_map_pairwise (D : Nat) :
    ((List.range D).reverse.map (fun x => x + 1)).Pairwise (fun a b => b < a) := by
  induction D with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.pairwise_cons]
    refine And.intro (fun b hb => ?_) ih
    cases List.mem_map.mp hb with | _ x _hm0 => cases _hm0 with | _ hx _hrfl2 =>
    subst _hrfl2
    have h := List.mem_range.mp (List.mem_reverse.mp hx)
    omega

private theorem extractPairAt_eq_of_depth_valid (T : BinTree) (d : TreeDeriv T) (t0 : Nat) :
    ((extractPairAt (derivTaggedAux 0 (traversal T) d.val) t0).flatMap
      fun pr => [pr.1, pr.2]).toFinset =
      (((derivTaggedAux 0 (traversal T) d.val).filter fun q => q.2.1 == t0).map Prod.fst).toFinset := by
  let tagged := derivTaggedAux 0 (traversal T) d.val
  have hfil := derivTaggedAux_filter_depth 0 (traversal T) d.val t0
  have hdv := d.depth_valid t0
  rw [<- hfil] at hdv
  change ((extractPairAt tagged t0).flatMap fun pr => [pr.1, pr.2]).toFinset =
    ((tagged.filter fun q => q.2.1 == t0).map Prod.fst).toFinset
  rcases hdv with h0 | htf
  . have hnil : tagged.filter (fun q => q.2.1 == t0) = [] := by
      cases hfl : tagged.filter fun q => q.2.1 == t0
      . rfl
      . rw [hfl] at h0; simp at h0
    simp [extractPairAt, hnil]
  . have hlen2 : (tagged.filter fun q => q.2.1 == t0).length = 2 := by
      have h := congrArg List.length htf; simpa using h
    cases hfl : tagged.filter fun q => q.2.1 == t0 with
    | nil => rw [hfl] at hlen2; simp at hlen2
    | cons q1 xs1 =>
      cases xs1 with
      | nil => rw [hfl] at hlen2; simp at hlen2
      | cons q2 xs2 =>
        cases xs2 with
        | cons _ _ => rw [hfl] at hlen2; simp at hlen2
        | nil =>
          rw [hfl] at htf
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at htf
          cases q1 with | _ i1 _hm0 => cases _hm0 with | _ d1 b1 =>
          cases q2 with | _ i2 _hm0 => cases _hm0 with | _ d2 b2 =>
          dsimp only at htf
          cases htf with | _ _hrfl0 _hrfl1 =>
          subst _hrfl0; subst _hrfl1
          simp [extractPairAt, hfl]

/-- Width bound for the forward `TreeDeriv -> Repairing` translation:
`repairingWidth (treeDerivToRepairing T d) <= treeWidth T`. -/
theorem repairingWidth_treeDerivToRepairing (T : BinTree) (d : TreeDeriv T) :
    repairingWidth (treeDerivToRepairing T d) <= treeWidth T := by
  let p := treeDerivToRepairing T d
  refine repairingWidth_le_of_forall (fun t ht => ?_)
  cases t with
  | zero => simp [erasedSet, intervalCount]
  | succ m =>
    let tagged := derivTaggedAux 0 (traversal T) d.val
    let depthOrder := (List.range (maxTreeDepth T)).reverse.map (fun x => x + 1)
    have hps_eq : p.pairs = depthOrder.flatMap (extractPairAt tagged) := rfl
    have htake : Exists (fun t0 => 1 <= t0 /\ t0 <= maxTreeDepth T /\
        erasedSet p.pairs (m + 1) =
          ((tagged.filter fun q => decide (t0 <= q.2.1)).map Prod.fst).toFinset) := by
      have hgen : forall (ds : List Nat) (k : Nat),
          ds.Pairwise (fun a b => b < a) ->
          (forall d0, Membership.mem ds d0 -> 1 <= d0 /\ d0 <= maxTreeDepth T) ->
          1 <= k -> k <= (ds.flatMap (extractPairAt tagged)).length ->
          Exists (fun t0 => Membership.mem ds t0 /\
            (((ds.flatMap (extractPairAt tagged)).take k).flatMap
              fun pr => [pr.1, pr.2]).toFinset =
              ((tagged.filter fun q =>
                (decide (Membership.mem ds q.2.1) && decide (t0 <= q.2.1))).map Prod.fst).toFinset) := by
        clear ht m
        intro ds
        induction ds with
        | nil => intro k _ _ hk1 hk2; simp at hk2; omega
        | cons d0 ds ih =>
          intro k hpair hbd hk1 hk2
          rw [List.pairwise_cons] at hpair
          let ext0 := extractPairAt tagged d0
          have hlen0 : ext0.length <= 1 := by
            dsimp only [ext0, extractPairAt]
            cases hf : tagged.filter fun q => q.2.1 == d0 with
            | nil => simp
            | cons q1 rest =>
              cases rest with
              | nil => simp
              | cons q2 rest2 =>
                cases rest2 with
                | cons _ _ => simp
                | nil =>
                  cases q1 with | _ _ _hm0 => cases _hm0 with | _ _ b1 =>
                  cases q2 with | _ _ _hm0 => cases _hm0 with | _ _ b2 =>
                  cases b1 <;> cases b2 <;> simp
          have hEq0 : (ext0.flatMap fun pr => [pr.1, pr.2]).toFinset =
              ((tagged.filter fun q => q.2.1 == d0).map Prod.fst).toFinset :=
            extractPairAt_eq_of_depth_valid T d d0
          by_cases hk0 : k <= ext0.length
          . have hkEq : k = 1 := by omega
            subst hkEq
            refine Exists.intro d0 (And.intro List.mem_cons_self ?_)
            have htk : ((d0 :: ds).flatMap (extractPairAt tagged)).take 1 = ext0 := by
              rw [List.flatMap_cons, List.take_append_of_le_length (by simpa [ext0] using hk0),
                List.take_of_length_le (by simpa [ext0] using hlen0)]
            have hflEq : tagged.filter (fun q => q.2.1 == d0) =
                tagged.filter (fun q =>
                  decide (Membership.mem (d0 :: ds) q.2.1) && decide (d0 <= q.2.1)) := by
              refine List.filter_congr (fun q _ => ?_)
              by_cases hqd : q.2.1 = d0
              . simp [hqd]
              . have hgtF : Not (Membership.mem (d0 :: ds) q.2.1 /\ d0 <= q.2.1) := by
                  intro _h0; cases _h0 with | _ hmem hle =>
                  rcases List.mem_cons.mp hmem with rfl | hds
                  . exact hqd rfl
                  . have h := hpair.1 q.2.1 hds; omega
                have hb1 : (q.2.1 == d0) = false := beq_false_of_ne hqd
                have hb2 : (decide (Membership.mem (d0 :: ds) q.2.1) && decide (d0 <= q.2.1)) =
                    false := by
                  rw [Bool.and_eq_false_iff]
                  by_cases hmem : Membership.mem (d0 :: ds) q.2.1
                  . right; exact decide_eq_false (fun hle => hgtF (And.intro hmem hle))
                  . left; exact decide_eq_false hmem
                rw [hb1, hb2]
            rw [htk, hEq0, hflEq]
          . have hkgt : ext0.length < k := Nat.lt_of_not_ge hk0
            have hk1' : 1 <= k - ext0.length := by omega
            have hk2' : k - ext0.length <= (ds.flatMap (extractPairAt tagged)).length := by
              rw [List.flatMap_cons, List.length_append] at hk2
              change k <= ext0.length + (ds.flatMap (extractPairAt tagged)).length at hk2
              omega
            cases ih (k - ext0.length) hpair.2 (fun x hx => hbd x (List.mem_cons_of_mem d0 hx)) hk1' hk2' with
            | _ t0 _hm0 => cases _hm0 with | _ ht0ds hEqRest =>
            refine Exists.intro t0 (And.intro (List.mem_cons_of_mem d0 ht0ds) ?_)
            have htk : ((d0 :: ds).flatMap (extractPairAt tagged)).take k =
                ext0 ++ (ds.flatMap (extractPairAt tagged)).take (k - ext0.length) := by
              rw [List.flatMap_cons, List.take_append,
                List.take_of_length_le (by simpa [ext0] using Nat.le_of_lt hkgt)]
            rw [htk, List.flatMap_append, List.toFinset_append, hEq0, hEqRest]
            have ht0lt : t0 < d0 := hpair.1 t0 ht0ds
            ext i
            simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
              beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
            constructor
            . intro h; cases h with
              | inl h =>
                cases h with | _ q hm => cases hm with | _ hm1 hm2 =>
                cases hm1 with | _ hq hqt =>
                subst hqt; subst hm2
                exact Exists.intro q (And.intro (And.intro hq (And.intro (Or.inl rfl) (le_of_lt ht0lt))) rfl)
              | inr h =>
                cases h with | _ q hm => cases hm with | _ hm1 hm2 =>
                cases hm1 with | _ hq hm3 => cases hm3 with | _ hqds hqt =>
                subst hm2
                exact Exists.intro q (And.intro (And.intro hq (And.intro (Or.inr hqds) hqt)) rfl)
            . intro h; cases h with | _ q hm => cases hm with | _ hm1 hm2 =>
              cases hm1 with | _ hq hm3 => cases hm3 with | _ hor hqt =>
              subst hm2; rcases hor with rfl | hqds
              . left; exact Exists.intro q (And.intro (And.intro hq rfl) rfl)
              . right; exact Exists.intro q (And.intro (And.intro hq (And.intro hqds hqt)) rfl)
      have hbd_all : forall d0, Membership.mem depthOrder d0 -> 1 <= d0 /\ d0 <= maxTreeDepth T := by
        intro d0 hd0
        cases List.mem_map.mp hd0 with | _ x _hm0 => cases _hm0 with | _ hx _hrfl2 =>
        subst _hrfl2
        have h := List.mem_range.mp (List.mem_reverse.mp hx)
        omega
      cases hgen depthOrder (m + 1) (range_reverse_map_pairwise (maxTreeDepth T)) hbd_all (by omega) ht with
      | _ t0 _hm0 => cases _hm0 with | _ ht0_in hEq =>
      cases hbd_all t0 ht0_in with | _ ht0_1 ht0_max =>
      refine Exists.intro t0 (And.intro ht0_1 (And.intro ht0_max ?_))
      change ((p.pairs.take (m + 1)).flatMap fun pr => [pr.1, pr.2]).toFinset = _
      rw [hps_eq, hEq]
      ext i
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      . intro h; cases h with | _ q hm => cases hm with | _ hm1 hm2 =>
        cases hm1 with | _ hq hm3 => cases hm3 with | _ _ hqt =>
        subst hm2
        exact Exists.intro q (And.intro (And.intro hq hqt) rfl)
      . intro h; cases h with | _ q hm => cases hm with | _ hm1 hm2 =>
        cases hm1 with | _ hq hqt =>
        subst hm2
        cases derivTaggedAux_mem_depth hq with | _ pr _hm0 => cases _hm0 with | _ hpTrav _hm1 =>
        cases _hm1 with | _ _ hplen =>
        have hdm := derivWord_maxDepth pr hpTrav
        refine Exists.intro q (And.intro (And.intro hq (And.intro ?_ hqt)) rfl)
        exact List.mem_map.mpr (Exists.intro (q.2.1 - 1)
          (And.intro (List.mem_reverse.mpr (List.mem_range.mpr (by omega))) (by omega)))
    cases htake with | _ t0 _hm0 => cases _hm0 with | _ ht0_1 _hm1 => cases _hm1 with | _ _ hset =>
    rw [hset]
    refine le_trans (intervalCount_erasedDepthAux [] T 0 t0 d.val ht0_1) ?_
    have hnod : (treeEdges T).Nodup := treeEdgesAux_nodup [] T
    have hcard : ((treeEdges T).filter fun e => e.length == t0).length =
        ((treeEdges T).toFinset.filter fun e => e.length == t0).card := by
      have hfn : ((treeEdges T).filter fun e => e.length == t0).Nodup := hnod.filter _
      rw [<- List.toFinset_card_of_nodup hfn]
      congr 1
      ext e; simp
    change ((treeEdges T).filter fun e => e.length == t0).length <= treeWidth T
    rw [hcard]
    exact card_depth_le_edgeSetWidth t0

private theorem range_map_signWeight_local (w : List Bool) (i : Nat) (hi : i <= w.length) :
    ((List.range i).map (fun j => signWeight (w[j]?.getD false))).sum =
      wordDelta (w.take i) := by
  induction w generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [wordDelta_nil]
  | cons b w ih =>
    cases i with
    | zero => simp [wordDelta_nil]
    | succ k =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
        List.take_succ_cons, wordDelta_cons]
      have hsub : (List.range k).map
          (Function.comp (fun j => signWeight ((b :: w)[j]?.getD false)) Nat.succ) =
          (List.range k).map (fun j => signWeight (w[j]?.getD false)) := by
        apply List.map_congr_left
        intro j _; simp
      rw [hsub, ih k (by simp at hi; omega)]
      simp

private theorem range_map_posWeight_sum_local (w : List Bool) (i : Nat) (hi : i <= w.length) :
    ((List.range w.length).map
        (fun j => if j < i then signWeight (w[j]?.getD false) else 0)).sum =
      wordDelta (w.take i) := by
  have hsplit : List.range w.length =
      List.range i ++ (List.range (w.length - i)).map (fun x => i + x) := by
    have heq : w.length = i + (w.length - i) := by omega
    conv_lhs => rw [heq, List.range_add]
  rw [hsplit, List.map_append, List.sum_append]
  have h1 : (List.range i).map (fun j => if j < i then signWeight (w[j]?.getD false) else 0) =
      (List.range i).map (fun j => signWeight (w[j]?.getD false)) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp [hj]
  have hzero : (((List.range (w.length - i)).map (fun x => i + x)).map
      (fun j => if j < i then signWeight (w[j]?.getD false) else 0)).sum = 0 := by
    have h0 : (((List.range (w.length - i)).map (fun x => i + x)).map
        (fun j => if j < i then signWeight (w[j]?.getD false) else 0)) =
        List.replicate (w.length - i) 0 := by
      apply List.ext_getElem
      . simp
      . intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        have hlt : Not (i + k < i) := by omega
        simp [hlt]
    rw [h0]
    clear h0 h1 hsplit hi
    induction (w.length - i) with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, ih]
  rw [h1, hzero, add_zero, range_map_signWeight_local w i hi]

private theorem flatMap_pairs_posWeight_sum_local (w : List Bool) (i : Nat)
    (ps : List (Prod Nat Nat))
    (hvalid : forall pr, Membership.mem ps pr ->
      pr.1 < pr.2 /\ pr.2 < w.length /\ w[pr.1]? = some true /\ w[pr.2]? = some false) :
    ((ps.flatMap fun pr => [pr.1, pr.2]).map
        (fun j => if j < i then signWeight (w[j]?.getD false) else 0)).sum =
      ((ps.countP fun pr => decide (pr.1 < i /\ i <= pr.2)) : Int) := by
  induction ps with
  | nil => simp
  | cons pr ps ih =>
    have hv := hvalid pr List.mem_cons_self
    have ih' := ih (fun q hq => hvalid q (List.mem_cons_of_mem pr hq))
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, ih', List.countP_cons]
    cases hv with | _ h12 _hm0 => cases _hm0 with | _ h2w _hm1 => cases _hm1 with | _ hw1 hw2 =>
    simp [hw1, hw2, signWeight]
    by_cases h1 : pr.1 < i <;> by_cases h2 : pr.2 < i <;> simp [h1, h2] <;> omega

/-- Every word admitting a valid `Repairing w` is a well-formed Dyck word. -/
theorem isDyck_of_repairing {w : List Bool} (p : Repairing w) : IsDyck w := by
  let flat := p.pairs.flatMap fun pr => [pr.1, pr.2]
  have hperm : List.Perm flat (List.range w.length) := by
    rw [List.perm_ext_iff_of_nodup p.pairs_nodup List.nodup_range]
    intro x
    simp only [List.mem_range]
    constructor
    . intro hx
      cases List.mem_flatMap.mp hx with | _ pr _hm0 => cases _hm0 with | _ hpr hxpr =>
      have hv := p.pairs_valid pr hpr
      rcases List.mem_cons.mp hxpr with rfl | h2
      . exact Nat.lt_trans hv.1 hv.2.1
      . have hx2 : x = pr.2 := by simpa using h2
        rw [hx2]; exact hv.2.1
    . intro hx; exact p.pairs_cover x hx
  have hpref : forall i, i <= w.length ->
      wordDelta (w.take i) = ((p.pairs.countP fun pr => decide (pr.1 < i /\ i <= pr.2)) : Int) := by
    intro i hi
    let f : Nat -> Int := fun j => if j < i then signWeight (w[j]?.getD false) else 0
    have hsum := (hperm.map f).sum_eq
    rw [range_map_posWeight_sum_local w i hi,
      flatMap_pairs_posWeight_sum_local w i p.pairs p.pairs_valid] at hsum
    exact hsum.symm
  refine And.intro ?_ (fun k => ?_)
  . have hfull := hpref w.length le_rfl
    rw [List.take_length] at hfull
    rw [hfull]
    have hc0 : (p.pairs.countP fun pr => decide (pr.1 < w.length /\ w.length <= pr.2)) = 0 := by
      rw [List.countP_eq_zero]
      intro pr hpr
      have hv := p.pairs_valid pr hpr
      simp only [decide_eq_true_eq]
      omega
    rw [hc0]; rfl
  . by_cases hk : k <= w.length
    . rw [hpref k hk]; omega
    . rw [List.take_of_length_le (by omega)]
      have hfull := hpref w.length le_rfl
      rw [List.take_length] at hfull
      rw [hfull]; omega

/-- Every word derived by a `TreeDeriv T` is a well-formed Dyck word. -/
theorem isDyck_derivWord (T : BinTree) (d : TreeDeriv T) : IsDyck (derivWord T d) :=
  isDyck_of_repairing (treeDerivToRepairing T d)

/-- The re-pairing width of any tree-derived word is at most the width of the deriving tree. -/
theorem wordWidth_derivWord_le_treeWidth (T : BinTree) (d : TreeDeriv T) :
    wordWidth (derivWord T d) <= treeWidth T := by
  rw [wordWidth_le_iff (isDyck_derivWord T d)]
  exact Exists.intro (treeDerivToRepairing T d) (repairingWidth_treeDerivToRepairing T d)

/-! ## Section 3: Backward Translation (`LTree`, `buildLTree`) and `Theorem 6` -/

/-- Labeled binary derivation tree storing optional brackets at each edge visit. -/
inductive LTree : Type
  | leaf : LTree
  | one : Option Bool -> Option Bool -> LTree -> LTree
  | two : Option Bool -> Option Bool -> Option Bool -> Option Bool -> LTree -> LTree -> LTree

/-- Forgets bracket labels to obtain the underlying `BinTree`. -/
def LTree.toBinTree : LTree -> BinTree
  | .leaf => .leaf
  | .one _ _ c => .one c.toBinTree
  | .two _ _ _ _ c1 c2 => .two c1.toBinTree c2.toBinTree

/-- Looks up the optional bracket label at traversal visit `(edgePath, isRightVisit)`. -/
def LTree.edgeLabel : LTree -> Prod (List Bool) Bool -> Option Bool
  | .leaf, _ => none
  | .one l r c, (e, side) =>
    match e with
    | [false] => if side then r else l
    | false :: rest => c.edgeLabel (rest, side)
    | _ => none
  | .two l1 r1 l2 r2 c1 c2, (e, side) =>
    match e with
    | [false] => if side then r1 else l1
    | [true] => if side then r2 else l2
    | false :: rest => c1.edgeLabel (rest, side)
    | true :: rest => c2.edgeLabel (rest, side)
    | _ => none

/-- Converts an optional bracket to a 0- or 1-element list. -/
def optToList : Option Bool -> List Bool
  | none => []
  | some b => [b]

/-- Total bracket word emitted by `L` in depth-first traversal order. -/
def LTree.word : LTree -> List Bool
  | .leaf => []
  | .one l r c => optToList l ++ c.word ++ optToList r
  | .two l1 r1 l2 r2 c1 c2 =>
    optToList l1 ++ c1.word ++ optToList r1 ++ optToList l2 ++ c2.word ++ optToList r2

/-- Subsequence of brackets emitted by `L` at edge depth `d`. -/
def LTree.atDepth : LTree -> Nat -> List Bool
  | .leaf, _ => []
  | .one l r c, d =>
    match d with
    | 0 => []
    | 1 => optToList l ++ optToList r
    | k + 2 => c.atDepth (k + 1)
  | .two l1 r1 l2 r2 c1 c2, d =>
    match d with
    | 0 => []
    | 1 => optToList l1 ++ optToList r1 ++ optToList l2 ++ optToList r2
    | k + 2 => c1.atDepth (k + 1) ++ c2.atDepth (k + 1)

/-- Number of edges of `L` at depth `d`. -/
def LTree.edgesAtDepth : LTree -> Nat -> Nat
  | .leaf, _ => 0
  | .one _ _ c, d =>
    match d with
    | 0 => 0
    | 1 => 1
    | k + 2 => c.edgesAtDepth (k + 1)
  | .two _ _ _ _ c1 c2, d =>
    match d with
    | 0 => 0
    | 1 => 2
    | k + 2 => c1.edgesAtDepth (k + 1) + c2.edgesAtDepth (k + 1)

private theorem filterMap_congr_mem {alpha beta : Type} {xs : List alpha}
    {f g : alpha -> Option beta} (h : forall x, Membership.mem xs x -> f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem optToList_eq_filterMap_singleton (f : Prod (List Bool) Bool -> Option Bool)
    (p : Prod (List Bool) Bool) :
    [p].filterMap f = optToList (f p) := by
  cases h : f p <;> simp [h, optToList]

private theorem drop_pref_cons_ne_nil {pref e : List Bool} {bit : Bool}
    (hp : List.IsPrefix (pref ++ [bit]) e) (hgt : (pref ++ [bit]).length < e.length) :
    Exists (fun b => Exists (fun s => e.drop pref.length = bit :: b :: s /\
      e.drop (pref ++ [bit]).length = b :: s)) := by
  cases hp with | _ s hs =>
  cases s with
  | nil =>
    rw [List.append_nil] at hs
    rw [<- hs] at hgt
    omega
  | cons b rest =>
    refine Exists.intro b (Exists.intro rest (And.intro ?_ ?_))
    . rw [<- hs, List.append_assoc, List.drop_left' rfl]
      rfl
    . rw [<- hs, List.drop_left' rfl]

private theorem LTree_filterMap_word (L : LTree) (pref : List Bool) :
    (traversalAux pref L.toBinTree).filterMap (fun p => L.edgeLabel (p.1.drop pref.length, p.2)) =
      L.word := by
  induction L generalizing pref with
  | leaf => simp [LTree.toBinTree, traversalAux, LTree.word]
  | one l r c ih =>
    simp only [LTree.toBinTree, traversalAux, LTree.word, List.filterMap_append]
    have hL : [(pref ++ [false], false)].filterMap
        (fun p => (LTree.one l r c).edgeLabel (p.1.drop pref.length, p.2)) = optToList l := by
      rw [optToList_eq_filterMap_singleton]; simp [LTree.edgeLabel]
    have hR : [(pref ++ [false], true)].filterMap
        (fun p => (LTree.one l r c).edgeLabel (p.1.drop pref.length, p.2)) = optToList r := by
      rw [optToList_eq_filterMap_singleton]; simp [LTree.edgeLabel]
    have hc : (traversalAux (pref ++ [false]) c.toBinTree).filterMap
        (fun p => (LTree.one l r c).edgeLabel (p.1.drop pref.length, p.2)) = c.word := by
      rw [filterMap_congr_mem (fun p hp => ?_), ih (pref ++ [false])]
      cases drop_pref_cons_ne_nil (traversalAux_prefix (pref ++ [false]) c.toBinTree p hp)
        (traversalAux_length_gt (pref ++ [false]) c.toBinTree p hp) with
      | _ b _hm0 => cases _hm0 with | _ s _hm1 => cases _hm1 with | _ h1 h2 =>
      rw [h1, h2]; rfl
    rw [hL, hR, hc]
  | two l1 r1 l2 r2 c1 c2 ih1 ih2 =>
    simp only [LTree.toBinTree, traversalAux, LTree.word, List.filterMap_append]
    have hL1 : [(pref ++ [false], false)].filterMap
        (fun p => (LTree.two l1 r1 l2 r2 c1 c2).edgeLabel (p.1.drop pref.length, p.2)) =
        optToList l1 := by
      rw [optToList_eq_filterMap_singleton]; simp [LTree.edgeLabel]
    have hR1 : [(pref ++ [false], true)].filterMap
        (fun p => (LTree.two l1 r1 l2 r2 c1 c2).edgeLabel (p.1.drop pref.length, p.2)) =
        optToList r1 := by
      rw [optToList_eq_filterMap_singleton]; simp [LTree.edgeLabel]
    have hL2 : [(pref ++ [true], false)].filterMap
        (fun p => (LTree.two l1 r1 l2 r2 c1 c2).edgeLabel (p.1.drop pref.length, p.2)) =
        optToList l2 := by
      rw [optToList_eq_filterMap_singleton]; simp [LTree.edgeLabel]
    have hR2 : [(pref ++ [true], true)].filterMap
        (fun p => (LTree.two l1 r1 l2 r2 c1 c2).edgeLabel (p.1.drop pref.length, p.2)) =
        optToList r2 := by
      rw [optToList_eq_filterMap_singleton]; simp [LTree.edgeLabel]
    have hc1 : (traversalAux (pref ++ [false]) c1.toBinTree).filterMap
        (fun p => (LTree.two l1 r1 l2 r2 c1 c2).edgeLabel (p.1.drop pref.length, p.2)) =
        c1.word := by
      rw [filterMap_congr_mem (fun p hp => ?_), ih1 (pref ++ [false])]
      cases drop_pref_cons_ne_nil (traversalAux_prefix (pref ++ [false]) c1.toBinTree p hp)
        (traversalAux_length_gt (pref ++ [false]) c1.toBinTree p hp) with
      | _ b _hm0 => cases _hm0 with | _ s _hm1 => cases _hm1 with | _ h1 h2 =>
      rw [h1, h2]; rfl
    have hc2 : (traversalAux (pref ++ [true]) c2.toBinTree).filterMap
        (fun p => (LTree.two l1 r1 l2 r2 c1 c2).edgeLabel (p.1.drop pref.length, p.2)) =
        c2.word := by
      rw [filterMap_congr_mem (fun p hp => ?_), ih2 (pref ++ [true])]
      cases drop_pref_cons_ne_nil (traversalAux_prefix (pref ++ [true]) c2.toBinTree p hp)
        (traversalAux_length_gt (pref ++ [true]) c2.toBinTree p hp) with
      | _ b _hm0 => cases _hm0 with | _ s _hm1 => cases _hm1 with | _ h1 h2 =>
      rw [h1, h2]; rfl
    rw [hL1, hR1, hL2, hR2, hc1, hc2, List.append_assoc]

private theorem LTree_filter_atDepth (L : LTree) (pref : List Bool) (d : Nat) :
    ((traversalAux pref L.toBinTree).filter fun p => p.1.length == pref.length + d).filterMap
      (fun p => L.edgeLabel (p.1.drop pref.length, p.2)) = L.atDepth d := by
  induction L generalizing pref d with
  | leaf => simp [LTree.toBinTree, traversalAux, LTree.atDepth]
  | one l r c ih =>
    cases d with
    | zero =>
      have h0 : (traversalAux pref (LTree.one l r c).toBinTree).filter
          (fun p => p.1.length == pref.length + 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        have h := traversalAux_length_gt pref _ p hp
        intro heq; rw [beq_iff_eq] at heq; omega
      rw [h0]; rfl
    | succ d' =>
      cases d' with
      | zero =>
        have hc0 : (traversalAux (pref ++ [false]) c.toBinTree).filter
            (fun p => p.1.length == pref.length + 1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          have h := traversalAux_length_gt (pref ++ [false]) _ p hp
          simp only [List.length_append, List.length_singleton] at h
          intro heq; rw [beq_iff_eq] at heq; omega
        simp only [LTree.toBinTree, traversalAux, List.filter_append, List.filter_cons,
          List.length_append, List.length_singleton, beq_self_eq_true, ite_true,
          List.filter_nil, hc0, List.append_nil, List.filterMap_append, LTree.atDepth]
        rw [optToList_eq_filterMap_singleton, optToList_eq_filterMap_singleton]
        simp [LTree.edgeLabel]
      | succ k =>
        have hne : ((pref ++ [false]).length == pref.length + (k + 2)) = false :=
          beq_false_of_ne (by simp)
        simp only [LTree.toBinTree, traversalAux, List.filter_append, List.filter_cons, hne,
          Bool.false_eq_true, ite_false, List.filter_nil, List.nil_append, List.append_nil,
          LTree.atDepth]
        have heq : pref.length + (k + 2) = (pref ++ [false]).length + (k + 1) := by simp; omega
        rw [filterMap_congr_mem (fun p hp => ?_), heq, ih (pref ++ [false]) (k + 1)]
        have hp' := List.mem_of_mem_filter hp
        cases drop_pref_cons_ne_nil (traversalAux_prefix (pref ++ [false]) c.toBinTree p hp')
          (traversalAux_length_gt (pref ++ [false]) c.toBinTree p hp') with
        | _ b _hm0 => cases _hm0 with | _ s _hm1 => cases _hm1 with | _ h1 h2 =>
        rw [h1, h2]; rfl
  | two l1 r1 l2 r2 c1 c2 ih1 ih2 =>
    cases d with
    | zero =>
      have h0 : (traversalAux pref (LTree.two l1 r1 l2 r2 c1 c2).toBinTree).filter
          (fun p => p.1.length == pref.length + 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        have h := traversalAux_length_gt pref _ p hp
        intro heq; rw [beq_iff_eq] at heq; omega
      rw [h0]; rfl
    | succ d' =>
      cases d' with
      | zero =>
        have hc1 : (traversalAux (pref ++ [false]) c1.toBinTree).filter
            (fun p => p.1.length == pref.length + 1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          have h := traversalAux_length_gt (pref ++ [false]) _ p hp
          simp only [List.length_append, List.length_singleton] at h
          intro heq; rw [beq_iff_eq] at heq; omega
        have hc2 : (traversalAux (pref ++ [true]) c2.toBinTree).filter
            (fun p => p.1.length == pref.length + 1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          have h := traversalAux_length_gt (pref ++ [true]) _ p hp
          simp only [List.length_append, List.length_singleton] at h
          intro heq; rw [beq_iff_eq] at heq; omega
        simp only [LTree.toBinTree, traversalAux, List.filter_append, List.filter_cons,
          List.length_append, List.length_singleton, beq_self_eq_true, ite_true, List.filter_nil,
          hc1, hc2, List.append_nil, List.filterMap_append, LTree.atDepth]
        rw [optToList_eq_filterMap_singleton, optToList_eq_filterMap_singleton,
          optToList_eq_filterMap_singleton, optToList_eq_filterMap_singleton]
        simp [LTree.edgeLabel, List.append_assoc]
      | succ k =>
        have hneF : ((pref ++ [false]).length == pref.length + (k + 2)) = false :=
          beq_false_of_ne (by simp)
        have hneT : ((pref ++ [true]).length == pref.length + (k + 2)) = false :=
          beq_false_of_ne (by simp)
        simp only [LTree.toBinTree, traversalAux, List.filter_append, List.filter_cons, hneF, hneT,
          Bool.false_eq_true, ite_false, List.filter_nil, List.nil_append, List.append_nil,
          List.filterMap_append, LTree.atDepth]
        have heqF : pref.length + (k + 2) = (pref ++ [false]).length + (k + 1) := by simp; omega
        have heqT : pref.length + (k + 2) = (pref ++ [true]).length + (k + 1) := by simp; omega
        have hm1 : ((traversalAux (pref ++ [false]) c1.toBinTree).filter
            fun p => p.1.length == pref.length + (k + 2)).filterMap
            (fun p => (LTree.two l1 r1 l2 r2 c1 c2).edgeLabel (p.1.drop pref.length, p.2)) =
            c1.atDepth (k + 1) := by
          rw [filterMap_congr_mem (fun p hp => ?_), heqF, ih1 (pref ++ [false]) (k + 1)]
          have hp' := List.mem_of_mem_filter hp
          cases drop_pref_cons_ne_nil (traversalAux_prefix (pref ++ [false]) c1.toBinTree p hp')
            (traversalAux_length_gt (pref ++ [false]) c1.toBinTree p hp') with
          | _ b _hm0 => cases _hm0 with | _ s _hm1 => cases _hm1 with | _ h1 h2 =>
          rw [h1, h2]; rfl
        have hm2 : ((traversalAux (pref ++ [true]) c2.toBinTree).filter
            fun p => p.1.length == pref.length + (k + 2)).filterMap
            (fun p => (LTree.two l1 r1 l2 r2 c1 c2).edgeLabel (p.1.drop pref.length, p.2)) =
            c2.atDepth (k + 1) := by
          rw [filterMap_congr_mem (fun p hp => ?_), heqT, ih2 (pref ++ [true]) (k + 1)]
          have hp' := List.mem_of_mem_filter hp
          cases drop_pref_cons_ne_nil (traversalAux_prefix (pref ++ [true]) c2.toBinTree p hp')
            (traversalAux_length_gt (pref ++ [true]) c2.toBinTree p hp') with
          | _ b _hm0 => cases _hm0 with | _ s _hm1 => cases _hm1 with | _ h1 h2 =>
          rw [h1, h2]; rfl
        rw [hm1, hm2]

private theorem LTree_edgesAtDepth_eq (L : LTree) (pref : List Bool) (d : Nat) :
    ((treeEdgesAux pref L.toBinTree).filter fun e => e.length == pref.length + d).length =
      L.edgesAtDepth d := by
  induction L generalizing pref d with
  | leaf => simp [LTree.toBinTree, treeEdgesAux, LTree.edgesAtDepth]
  | one _ _ c ih =>
    cases d with
    | zero =>
      have h0 : (treeEdgesAux pref (LTree.one none none c).toBinTree).filter
          (fun e => e.length == pref.length + 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        have h := (treeEdgesAux_prefix pref _ e he).2
        intro heq; rw [beq_iff_eq] at heq; omega
      simp only [LTree.toBinTree] at h0
      simp only [LTree.toBinTree, h0, List.length_nil, LTree.edgesAtDepth]
    | succ d' =>
      cases d' with
      | zero =>
        have hc0 : (treeEdgesAux (pref ++ [false]) c.toBinTree).filter
            (fun e => e.length == pref.length + 1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          have h := (treeEdgesAux_prefix (pref ++ [false]) _ e he).2
          simp only [List.length_append, List.length_singleton] at h
          intro heq; rw [beq_iff_eq] at heq; omega
        simp [LTree.toBinTree, treeEdgesAux, hc0, LTree.edgesAtDepth]
      | succ k =>
        have hne : ((pref ++ [false]).length == pref.length + (k + 2)) = false :=
          beq_false_of_ne (by simp)
        have heq : pref.length + (k + 2) = (pref ++ [false]).length + (k + 1) := by simp; omega
        simp only [LTree.toBinTree, treeEdgesAux, List.filter_cons, hne, Bool.false_eq_true,
          ite_false, LTree.edgesAtDepth]
        rw [heq]
        exact ih (pref ++ [false]) (k + 1)
  | two _ _ _ _ c1 c2 ih1 ih2 =>
    cases d with
    | zero =>
      have h0 : (treeEdgesAux pref (LTree.two none none none none c1 c2).toBinTree).filter
          (fun e => e.length == pref.length + 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        have h := (treeEdgesAux_prefix pref _ e he).2
        intro heq; rw [beq_iff_eq] at heq; omega
      simp only [LTree.toBinTree] at h0
      simp only [LTree.toBinTree, h0, List.length_nil, LTree.edgesAtDepth]
    | succ d' =>
      cases d' with
      | zero =>
        have hc1 : (treeEdgesAux (pref ++ [false]) c1.toBinTree).filter
            (fun e => e.length == pref.length + 1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          have h := (treeEdgesAux_prefix (pref ++ [false]) _ e he).2
          simp only [List.length_append, List.length_singleton] at h
          intro heq; rw [beq_iff_eq] at heq; omega
        have hc2 : (treeEdgesAux (pref ++ [true]) c2.toBinTree).filter
            (fun e => e.length == pref.length + 1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          have h := (treeEdgesAux_prefix (pref ++ [true]) _ e he).2
          simp only [List.length_append, List.length_singleton] at h
          intro heq; rw [beq_iff_eq] at heq; omega
        simp [LTree.toBinTree, treeEdgesAux, List.filter_append, hc1, hc2,
          LTree.edgesAtDepth]
      | succ k =>
        have hneF : ((pref ++ [false]).length == pref.length + (k + 2)) = false :=
          beq_false_of_ne (by simp)
        have hneT : ((pref ++ [true]).length == pref.length + (k + 2)) = false :=
          beq_false_of_ne (by simp)
        have heqF : pref.length + (k + 2) = (pref ++ [false]).length + (k + 1) := by simp; omega
        have heqT : pref.length + (k + 2) = (pref ++ [true]).length + (k + 1) := by simp; omega
        have h1 : (List.filter (fun e => e.length == pref.length + (k + 2))
            (treeEdgesAux (pref ++ [false]) c1.toBinTree)).length = c1.edgesAtDepth (k + 1) := by
          rw [heqF]; exact ih1 (pref ++ [false]) (k + 1)
        have h2 : (List.filter (fun e => e.length == pref.length + (k + 2))
            (treeEdgesAux (pref ++ [true]) c2.toBinTree)).length = c2.edgesAtDepth (k + 1) := by
          rw [heqT]; exact ih2 (pref ++ [true]) (k + 1)
        simp only [LTree.toBinTree, treeEdgesAux, List.filter_append, List.filter_cons,
          List.filter_nil, hneF, hneT, Bool.false_eq_true, ite_false, List.nil_append,
          LTree.edgesAtDepth]
        rw [List.length_append, List.length_append, List.length_nil, Nat.add_zero]
        change (List.filter (fun e => e.length == pref.length + (k + 2))
            (treeEdgesAux (pref ++ [false]) c1.toBinTree)).length +
          (List.filter (fun e => e.length == pref.length + (k + 2))
            (treeEdgesAux (pref ++ [true]) c2.toBinTree)).length = _
        rw [h1, h2]

private def singleEndpointLTree (b0 cL cR : Bool) (tL tR : LTree) : LTree :=
  match cL, cR with
  | true,  true  => .two none none none none (.one none (some b0) tL) (.one none none tR)
  | true,  false => .one none none (.one none (some b0) tL)
  | false, true  => .one none none (.one (some b0) none tR)
  | false, false => .one none none (.one (some b0) none .leaf)

private def splitInt (l r a b : Nat) : List (Prod Nat Nat) :=
  match decide (a <= l /\ l <= b), decide (a <= r /\ r <= b) with
  | false, false => [(a, b)]
  | true,  false => (if a < l then [(a, l - 1)] else []) ++ (if l < b then [(l + 1, b)] else [])
  | false, true  => (if a < r then [(a, r - 1)] else []) ++ (if r < b then [(r + 1, b)] else [])
  | true,  true  => (if a < l then [(a, l - 1)] else []) ++
      (if l + 1 < r then [(l + 1, r - 1)] else []) ++ (if r < b then [(r + 1, b)] else [])

private def buildLTree (ps : List (Prod Nat Nat)) : Nat -> Nat -> Nat -> LTree
  | 0, _, _ => .leaf
  | t + 1, a, b =>
    let pr := ps.getD t (0, 0)
    let l := pr.1
    let r := pr.2
    match decide (a <= l /\ l <= b), decide (a <= r /\ r <= b) with
    | false, false => .one none none (.one none none (buildLTree ps t a b))
    | true,  false => singleEndpointLTree true (decide (a < l)) (decide (l < b))
        (buildLTree ps t a (l - 1)) (buildLTree ps t (l + 1) b)
    | false, true  => singleEndpointLTree false (decide (a < r)) (decide (r < b))
        (buildLTree ps t a (r - 1)) (buildLTree ps t (r + 1) b)
    | true,  true  =>
      let t1 := buildLTree ps t a (l - 1)
      let t2 := buildLTree ps t (l + 1) (r - 1)
      let t3 := buildLTree ps t (r + 1) b
      match decide (a < l), decide (l + 1 < r), decide (r < b) with
      | true,  true,  true  =>
        .two none none none none (.two none (some true) none none t1 t2) (.one (some false) none t3)
      | true,  true,  false =>
        .two none none none none (.one none (some true) t1) (.one none (some false) t2)
      | true,  false, true  =>
        .two none none none none (.one none (some true) t1) (.one (some false) none t3)
      | false, true,  true  =>
        .two none none none none (.one (some true) none t2) (.one (some false) none t3)
      | true,  false, false =>
        .one none none (.two none none (some true) (some false) t1 .leaf)
      | false, true,  false =>
        .one none none (.one (some true) (some false) t2)
      | false, false, true  =>
        .one none none (.two (some true) (some false) none none .leaf t3)
      | false, false, false =>
        .one none none (.one (some true) (some false) .leaf)

private theorem range_filterMap_split {w : List Bool} (a m b : Nat) (hm1 : a <= m) (hm2 : m <= b)
    {bm : Bool} (hwm : w[m]? = some bm) :
    (List.range (b + 1 - a)).filterMap (fun k => w[a + k]?) =
      (if a < m then (List.range (m - a)).filterMap (fun k => w[a + k]?) else []) ++
        [bm] ++
        (if m < b then (List.range (b - m)).filterMap (fun k => w[m + 1 + k]?) else []) := by
  have hlen : b + 1 - a = (m - a) + (1 + (b - m)) := by omega
  rw [hlen, List.range_add, List.filterMap_append]
  have hL : (List.range (m - a)).filterMap (fun k => w[a + k]?) =
      if a < m then (List.range (m - a)).filterMap (fun k => w[a + k]?) else [] := by
    by_cases ham : a < m
    . simp [ham]
    . have h0 : m - a = 0 := by omega
      simp [ham, h0]
  conv_lhs => rw [hL]
  have hR : ((List.range (1 + (b - m))).map (fun x => (m - a) + x)).filterMap (fun k => w[a + k]?) =
      [bm] ++ if m < b then (List.range (b - m)).filterMap (fun k => w[m + 1 + k]?) else [] := by
    rw [List.filterMap_map]
    change (List.range (1 + (b - m))).filterMap (fun x => w[a + ((m - a) + x)]?) = _
    have hfn : (List.range (1 + (b - m))).filterMap (fun x => w[a + ((m - a) + x)]?) =
        (List.range (1 + (b - m))).filterMap (fun x => w[m + x]?) := by
      apply filterMap_congr_mem
      intro x _; congr 1; omega
    rw [hfn, List.range_add, List.filterMap_append, List.range_one, List.filterMap_cons,
      Nat.add_zero, hwm]
    simp only [List.filterMap_nil, List.singleton_append]
    congr 1
    by_cases hmb : m < b
    . simp only [hmb, ite_true, List.filterMap_map]
      apply filterMap_congr_mem
      intro x _
      simp only [Function.comp_def]
      congr 1; omega
    . have h0 : b - m = 0 := by omega
      simp [hmb, h0]
  rw [hR, <- List.append_assoc]

private theorem buildLTree_word {w : List Bool} (p : Repairing w) (t : Nat)
    (ht : t <= p.pairs.length) :
    forall a b, a <= b -> b < w.length ->
      (forall x, a <= x -> x <= b -> Membership.mem (erasedSet p.pairs t) x) ->
      (buildLTree p.pairs t a b).word = (List.range (b + 1 - a)).filterMap (fun k => w[a + k]?) := by
  induction t with
  | zero =>
    intro a b hab _ hsub
    have ha := hsub a le_rfl hab
    simp [erasedSet] at ha
  | succ t ih =>
    intro a b hab hbw hsub
    have hlt : t < p.pairs.length := by omega
    have hget : p.pairs.getD t (0, 0) = p.pairs[t] := by simp [List.getD_eq_getElem?_getD, hlt]
    have hv := p.pairs_valid (p.pairs[t]) (List.getElem_mem hlt)
    let l := (p.pairs.getD t (0, 0)).1
    let r := (p.pairs.getD t (0, 0)).2
    have hlr : l = p.pairs[t].1 /\ r = p.pairs[t].2 :=
      And.intro (congrArg Prod.fst hget) (congrArg Prod.snd hget)
    have hl_lt : l < r := by rw [hlr.1, hlr.2]; exact hv.1
    have hwl : w[l]? = some true := by rw [hlr.1]; exact hv.2.2.1
    have hwr : w[r]? = some false := by rw [hlr.2]; exact hv.2.2.2
    have herased : forall x, a <= x -> x <= b -> Ne x l -> Ne x r ->
        Membership.mem (erasedSet p.pairs t) x := by
      intro x hx1 hx2 hxl hxr
      have hx := hsub x hx1 hx2
      have htk : p.pairs.take (t + 1) = p.pairs.take t ++ [p.pairs[t]] :=
        take_succ_eq_append hlt
      simp only [erasedSet, htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.toFinset_append, Finset.mem_union, List.mem_toFinset] at hx
      rcases hx with hprev | hnew
      . exact List.mem_toFinset.mpr hprev
      . simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
        rcases hnew with h1 | h2
        . exact False.elim (hxl (h1.trans hlr.1.symm))
        . exact False.elim (hxr (h2.trans hlr.2.symm))
    unfold buildLTree
    change (match decide (a <= l /\ l <= b), decide (a <= r /\ r <= b) with
      | false, false => LTree.one none none (LTree.one none none (buildLTree p.pairs t a b))
      | true, false => singleEndpointLTree true (decide (a < l)) (decide (l < b))
          (buildLTree p.pairs t a (l - 1)) (buildLTree p.pairs t (l + 1) b)
      | false, true => singleEndpointLTree false (decide (a < r)) (decide (r < b))
          (buildLTree p.pairs t a (r - 1)) (buildLTree p.pairs t (r + 1) b)
      | true, true =>
        let t1 := buildLTree p.pairs t a (l - 1)
        let t2 := buildLTree p.pairs t (l + 1) (r - 1)
        let t3 := buildLTree p.pairs t (r + 1) b
        match decide (a < l), decide (l + 1 < r), decide (r < b) with
        | true, true, true =>
          .two none none none none (.two none (some true) none none t1 t2) (.one (some false) none t3)
        | true, true, false =>
          .two none none none none (.one none (some true) t1) (.one none (some false) t2)
        | true, false, true =>
          .two none none none none (.one none (some true) t1) (.one (some false) none t3)
        | false, true, true =>
          .two none none none none (.one (some true) none t2) (.one (some false) none t3)
        | true, false, false =>
          .one none none (.two none none (some true) (some false) t1 .leaf)
        | false, true, false =>
          .one none none (.one (some true) (some false) t2)
        | false, false, true =>
          .one none none (.two (some true) (some false) none none .leaf t3)
        | false, false, false =>
          .one none none (.one (some true) (some false) .leaf)).word = _
    by_cases hl : a <= l /\ l <= b <;> by_cases hr : a <= r /\ r <= b
    . simp only [decide_eq_true hl, decide_eq_true hr]
      have h1 : (if a < l then (buildLTree p.pairs t a (l - 1)).word else []) =
          if a < l then (List.range (l - a)).filterMap (fun k => w[a + k]?) else [] := by
        by_cases hal : a < l
        . simp only [hal, ite_true]
          rw [ih (Nat.le_of_succ_le ht) a (l - 1) (by omega) (by omega)
            (fun x hx1 hx2 => herased x (by omega) (by omega) (by omega) (by omega))]
          rw [show l - 1 + 1 - a = l - a by omega]
        . simp [hal]
      have h2 : (if l + 1 < r then (buildLTree p.pairs t (l + 1) (r - 1)).word else []) =
          if l + 1 < r then (List.range (r - (l + 1))).filterMap (fun k => w[l + 1 + k]?) else [] := by
        by_cases hlr1 : l + 1 < r
        . simp only [hlr1, ite_true]
          rw [ih (Nat.le_of_succ_le ht) (l + 1) (r - 1) (by omega) (by omega)
            (fun x hx1 hx2 => herased x (by omega) (by omega) (by omega) (by omega))]
          rw [show r - 1 + 1 - (l + 1) = r - (l + 1) by omega]
        . simp [hlr1]
      have h3 : (if r < b then (buildLTree p.pairs t (r + 1) b).word else []) =
          if r < b then (List.range (b - r)).filterMap (fun k => w[r + 1 + k]?) else [] := by
        by_cases hrb : r < b
        . simp only [hrb, ite_true]
          rw [ih (Nat.le_of_succ_le ht) (r + 1) b (by omega) hbw
            (fun x hx1 hx2 => herased x (by omega) (by omega) (by omega) (by omega))]
          rw [show b + 1 - (r + 1) = b - r by omega]
        . simp [hrb]
      have hgoal : (List.range (b + 1 - a)).filterMap (fun k => w[a + k]?) =
          (if a < l then (List.range (l - a)).filterMap (fun k => w[a + k]?) else []) ++ [true] ++
          (if l + 1 < r then (List.range (r - (l + 1))).filterMap (fun k => w[l + 1 + k]?) else []) ++
          [false] ++
          (if r < b then (List.range (b - r)).filterMap (fun k => w[r + 1 + k]?) else []) := by
        rw [range_filterMap_split a l b hl.1 hl.2 hwl]
        have hlb : l < b := by omega
        simp only [hlb, ite_true]
        have hrg2 : (List.range (b - l)).filterMap (fun k => w[l + 1 + k]?) =
            (List.range (b + 1 - (l + 1))).filterMap (fun k => w[l + 1 + k]?) := by
          rw [show b - l = b + 1 - (l + 1) by omega]
        rw [hrg2, range_filterMap_split (l + 1) r b (by omega) hr.2 hwr]
        by_cases hlr1 : l + 1 < r <;> simp [hlr1, List.append_assoc]
      rw [hgoal, <- h1, <- h2, <- h3]
      by_cases c1 : a < l <;> by_cases c2 : l + 1 < r <;> by_cases c3 : r < b <;>
        simp [c1, c2, c3, LTree.word, optToList]
    . simp only [decide_eq_true hl, decide_eq_false hr]
      have hL : (if a < l then (buildLTree p.pairs t a (l - 1)).word else []) =
          if a < l then (List.range (l - a)).filterMap (fun k => w[a + k]?) else [] := by
        by_cases hal : a < l
        . simp only [hal, ite_true]
          rw [ih (Nat.le_of_succ_le ht) a (l - 1) (by omega) (by omega)
            (fun x hx1 hx2 => herased x (by omega) (by omega) (by omega) (by omega))]
          rw [show l - 1 + 1 - a = l - a by omega]
        . simp [hal]
      have hR : (if l < b then (buildLTree p.pairs t (l + 1) b).word else []) =
          if l < b then (List.range (b - l)).filterMap (fun k => w[l + 1 + k]?) else [] := by
        by_cases hlb : l < b
        . simp only [hlb, ite_true]
          rw [ih (Nat.le_of_succ_le ht) (l + 1) b (by omega) hbw
            (fun x hx1 hx2 => herased x (by omega) (by omega) (by omega) (by omega))]
          rw [show b + 1 - (l + 1) = b - l by omega]
        . simp [hlb]
      rw [range_filterMap_split a l b hl.1 hl.2 hwl, <- hL, <- hR]
      by_cases cL : a < l <;> by_cases cR : l < b <;>
        simp [singleEndpointLTree, cL, cR, LTree.word, optToList]
    . simp only [decide_eq_false hl, decide_eq_true hr]
      have hL : (if a < r then (buildLTree p.pairs t a (r - 1)).word else []) =
          if a < r then (List.range (r - a)).filterMap (fun k => w[a + k]?) else [] := by
        by_cases har : a < r
        . simp only [har, ite_true]
          rw [ih (Nat.le_of_succ_le ht) a (r - 1) (by omega) (by omega)
            (fun x hx1 hx2 => herased x (by omega) (by omega) (by omega) (by omega))]
          rw [show r - 1 + 1 - a = r - a by omega]
        . simp [har]
      have hR : (if r < b then (buildLTree p.pairs t (r + 1) b).word else []) =
          if r < b then (List.range (b - r)).filterMap (fun k => w[r + 1 + k]?) else [] := by
        by_cases hrb : r < b
        . simp only [hrb, ite_true]
          rw [ih (Nat.le_of_succ_le ht) (r + 1) b (by omega) hbw
            (fun x hx1 hx2 => herased x (by omega) (by omega) (by omega) (by omega))]
          rw [show b + 1 - (r + 1) = b - r by omega]
        . simp [hrb]
      rw [range_filterMap_split a r b hr.1 hr.2 hwr, <- hL, <- hR]
      by_cases cL : a < r <;> by_cases cR : r < b <;>
        simp [singleEndpointLTree, cL, cR, LTree.word, optToList]
    . simp only [decide_eq_false hl, decide_eq_false hr, LTree.word, optToList,
        List.nil_append, List.append_nil]
      exact ih (Nat.le_of_succ_le ht) a b hab hbw (fun x hx1 hx2 =>
        herased x hx1 hx2 (fun hxl => hl (And.intro (by rw [<- hxl]; exact hx1)
          (by rw [<- hxl]; exact hx2))) (fun hxr => hr (And.intro (by rw [<- hxr]; exact hx1)
          (by rw [<- hxr]; exact hx2))))

private theorem buildLTree_atDepth_shift (ps : List (Prod Nat Nat)) (t a b m : Nat) :
    (buildLTree ps (t + 1) a b).atDepth (m + 3) =
      (splitInt (ps.getD t (0, 0)).1 (ps.getD t (0, 0)).2 a b).flatMap
        (fun iv => (buildLTree ps t iv.1 iv.2).atDepth (m + 1)) := by
  let l := (ps.getD t (0, 0)).1
  let r := (ps.getD t (0, 0)).2
  dsimp only [buildLTree, splitInt]
  change (match decide (a <= l /\ l <= b), decide (a <= r /\ r <= b) with
    | false, false => LTree.one none none (LTree.one none none (buildLTree ps t a b))
    | true, false => singleEndpointLTree true (decide (a < l)) (decide (l < b))
        (buildLTree ps t a (l - 1)) (buildLTree ps t (l + 1) b)
    | false, true => singleEndpointLTree false (decide (a < r)) (decide (r < b))
        (buildLTree ps t a (r - 1)) (buildLTree ps t (r + 1) b)
    | true, true =>
      let t1 := buildLTree ps t a (l - 1)
      let t2 := buildLTree ps t (l + 1) (r - 1)
      let t3 := buildLTree ps t (r + 1) b
      match decide (a < l), decide (l + 1 < r), decide (r < b) with
      | true, true, true =>
        .two none none none none (.two none (some true) none none t1 t2) (.one (some false) none t3)
      | true, true, false =>
        .two none none none none (.one none (some true) t1) (.one none (some false) t2)
      | true, false, true =>
        .two none none none none (.one none (some true) t1) (.one (some false) none t3)
      | false, true, true =>
        .two none none none none (.one (some true) none t2) (.one (some false) none t3)
      | true, false, false =>
        .one none none (.two none none (some true) (some false) t1 .leaf)
      | false, true, false =>
        .one none none (.one (some true) (some false) t2)
      | false, false, true =>
        .one none none (.two (some true) (some false) none none .leaf t3)
      | false, false, false =>
        .one none none (.one (some true) (some false) .leaf)).atDepth (m + 3) = _
  by_cases hl : a <= l /\ l <= b <;> by_cases hr : a <= r /\ r <= b
  . have h1 : a <= (ps.getD t (0, 0)).1 /\ (ps.getD t (0, 0)).1 <= b := hl
    have h2 : a <= (ps.getD t (0, 0)).2 /\ (ps.getD t (0, 0)).2 <= b := hr
    simp only [decide_eq_true hl, decide_eq_true hr, decide_eq_true h1, decide_eq_true h2]
    by_cases c1 : a < (ps.getD t (0, 0)).1 <;>
      by_cases c2 : (ps.getD t (0, 0)).1 + 1 < (ps.getD t (0, 0)).2 <;>
      by_cases c3 : (ps.getD t (0, 0)).2 < b <;>
      simp only [c1, c2, c3, l, r, decide_true, decide_false, ite_true, ite_false,
        LTree.atDepth, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.append_assoc]
  . have h1 : a <= (ps.getD t (0, 0)).1 /\ (ps.getD t (0, 0)).1 <= b := hl
    have h2 : Not (a <= (ps.getD t (0, 0)).2 /\ (ps.getD t (0, 0)).2 <= b) := hr
    simp only [decide_eq_true hl, decide_eq_false hr, decide_eq_true h1, decide_eq_false h2]
    by_cases c1 : a < (ps.getD t (0, 0)).1 <;> by_cases c2 : (ps.getD t (0, 0)).1 < b <;>
      simp only [singleEndpointLTree, c1, c2, l, decide_true, decide_false, ite_true, ite_false,
        LTree.atDepth, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append]
  . have h1 : Not (a <= (ps.getD t (0, 0)).1 /\ (ps.getD t (0, 0)).1 <= b) := hl
    have h2 : a <= (ps.getD t (0, 0)).2 /\ (ps.getD t (0, 0)).2 <= b := hr
    simp only [decide_eq_false hl, decide_eq_true hr, decide_eq_false h1, decide_eq_true h2]
    by_cases c1 : a < (ps.getD t (0, 0)).2 <;> by_cases c2 : (ps.getD t (0, 0)).2 < b <;>
      simp only [singleEndpointLTree, c1, c2, r, decide_true, decide_false, ite_true, ite_false,
        LTree.atDepth, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append]
  . have h1 : Not (a <= (ps.getD t (0, 0)).1 /\ (ps.getD t (0, 0)).1 <= b) := hl
    have h2 : Not (a <= (ps.getD t (0, 0)).2 /\ (ps.getD t (0, 0)).2 <= b) := hr
    simp only [decide_eq_false hl, decide_eq_false hr, decide_eq_false h1, decide_eq_false h2,
      LTree.atDepth, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem buildLTree_edgesAtDepth_shift (ps : List (Prod Nat Nat)) (t a b m : Nat) :
    (buildLTree ps (t + 1) a b).edgesAtDepth (m + 3) =
      ((splitInt (ps.getD t (0, 0)).1 (ps.getD t (0, 0)).2 a b).map
        (fun iv => (buildLTree ps t iv.1 iv.2).edgesAtDepth (m + 1))).sum := by
  let l := (ps.getD t (0, 0)).1
  let r := (ps.getD t (0, 0)).2
  dsimp only [buildLTree, splitInt]
  change (match decide (a <= l /\ l <= b), decide (a <= r /\ r <= b) with
    | false, false => LTree.one none none (LTree.one none none (buildLTree ps t a b))
    | true, false => singleEndpointLTree true (decide (a < l)) (decide (l < b))
        (buildLTree ps t a (l - 1)) (buildLTree ps t (l + 1) b)
    | false, true => singleEndpointLTree false (decide (a < r)) (decide (r < b))
        (buildLTree ps t a (r - 1)) (buildLTree ps t (r + 1) b)
    | true, true =>
      let t1 := buildLTree ps t a (l - 1)
      let t2 := buildLTree ps t (l + 1) (r - 1)
      let t3 := buildLTree ps t (r + 1) b
      match decide (a < l), decide (l + 1 < r), decide (r < b) with
      | true, true, true =>
        .two none none none none (.two none (some true) none none t1 t2) (.one (some false) none t3)
      | true, true, false =>
        .two none none none none (.one none (some true) t1) (.one none (some false) t2)
      | true, false, true =>
        .two none none none none (.one none (some true) t1) (.one (some false) none t3)
      | false, true, true =>
        .two none none none none (.one (some true) none t2) (.one (some false) none t3)
      | true, false, false =>
        .one none none (.two none none (some true) (some false) t1 .leaf)
      | false, true, false =>
        .one none none (.one (some true) (some false) t2)
      | false, false, true =>
        .one none none (.two (some true) (some false) none none .leaf t3)
      | false, false, false =>
        .one none none (.one (some true) (some false) .leaf)).edgesAtDepth (m + 3) = _
  by_cases hl : a <= l /\ l <= b <;> by_cases hr : a <= r /\ r <= b
  . have h1 : a <= (ps.getD t (0, 0)).1 /\ (ps.getD t (0, 0)).1 <= b := hl
    have h2 : a <= (ps.getD t (0, 0)).2 /\ (ps.getD t (0, 0)).2 <= b := hr
    simp only [decide_eq_true hl, decide_eq_true hr, decide_eq_true h1, decide_eq_true h2]
    by_cases c1 : a < (ps.getD t (0, 0)).1 <;>
      by_cases c2 : (ps.getD t (0, 0)).1 + 1 < (ps.getD t (0, 0)).2 <;>
      by_cases c3 : (ps.getD t (0, 0)).2 < b <;>
      simp only [c1, c2, c3, l, r, decide_true, decide_false, ite_true, ite_false,
        LTree.edgesAtDepth, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
  . have h1 : a <= (ps.getD t (0, 0)).1 /\ (ps.getD t (0, 0)).1 <= b := hl
    have h2 : Not (a <= (ps.getD t (0, 0)).2 /\ (ps.getD t (0, 0)).2 <= b) := hr
    simp only [decide_eq_true hl, decide_eq_false hr, decide_eq_true h1, decide_eq_false h2]
    by_cases c1 : a < (ps.getD t (0, 0)).1 <;> by_cases c2 : (ps.getD t (0, 0)).1 < b <;>
      simp only [singleEndpointLTree, c1, c2, l, decide_true, decide_false, ite_true, ite_false,
        LTree.edgesAtDepth, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add]
  . have h1 : Not (a <= (ps.getD t (0, 0)).1 /\ (ps.getD t (0, 0)).1 <= b) := hl
    have h2 : a <= (ps.getD t (0, 0)).2 /\ (ps.getD t (0, 0)).2 <= b := hr
    simp only [decide_eq_false hl, decide_eq_true hr, decide_eq_false h1, decide_eq_true h2]
    by_cases c1 : a < (ps.getD t (0, 0)).2 <;> by_cases c2 : (ps.getD t (0, 0)).2 < b <;>
      simp only [singleEndpointLTree, c1, c2, r, decide_true, decide_false, ite_true, ite_false,
        LTree.edgesAtDepth, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add]
  . have h1 : Not (a <= (ps.getD t (0, 0)).1 /\ (ps.getD t (0, 0)).1 <= b) := hl
    have h2 : Not (a <= (ps.getD t (0, 0)).2 /\ (ps.getD t (0, 0)).2 <= b) := hr
    simp only [decide_eq_false hl, decide_eq_false hr, decide_eq_false h1, decide_eq_false h2,
      LTree.edgesAtDepth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

private theorem splitInt_mem_iff {l r a b x : Nat} (hlr : l < r) (_hab : a <= b) :
    Exists (fun iv => Membership.mem (splitInt l r a b) iv /\ iv.1 <= x /\ x <= iv.2) <->
      (a <= x /\ x <= b /\ Ne x l /\ Ne x r) := by
  unfold splitInt
  by_cases hl : a <= l /\ l <= b <;> by_cases hr : a <= r /\ r <= b
  . simp only [decide_eq_true hl, decide_eq_true hr]
    constructor
    . intro _h0; cases _h0 with | _ iv _hm0 => cases _hm0 with | _ hiv _hm1 => cases _hm1 with | _ h1 h2 =>
      by_cases c1 : a < l <;> by_cases c2 : l + 1 < r <;> by_cases c3 : r < b <;>
        simp [c1, c2, c3] at hiv <;> rcases hiv with rfl | rfl | rfl <;> omega
    . intro _h0; cases _h0 with | _ h1 _hm0 => cases _hm0 with | _ h2 _hm1 => cases _hm1 with | _ hxl hxr =>
      by_cases hx1 : x < l
      . refine Exists.intro (a, l - 1) (And.intro ?_ (by omega))
        have c1 : a < l := by omega
        simp [c1]
      . by_cases hx2 : x < r
        . refine Exists.intro (l + 1, r - 1) (And.intro ?_ (by omega))
          have c2 : l + 1 < r := by omega
          simp [c2]
        . refine Exists.intro (r + 1, b) (And.intro ?_ (by omega))
          have c3 : r < b := by omega
          simp [c3]
  . simp only [decide_eq_true hl, decide_eq_false hr]
    constructor
    . intro _h0; cases _h0 with | _ iv _hm0 => cases _hm0 with | _ hiv _hm1 => cases _hm1 with | _ h1 h2 =>
      by_cases c1 : a < l <;> by_cases c2 : l < b <;>
        simp [c1, c2] at hiv <;> rcases hiv with rfl | rfl <;> omega
    . intro _h0; cases _h0 with | _ h1 _hm0 => cases _hm0 with | _ h2 _hm1 => cases _hm1 with | _ hxl _ =>
      by_cases hx1 : x < l
      . refine Exists.intro (a, l - 1) (And.intro ?_ (by omega))
        have c1 : a < l := by omega
        simp [c1]
      . refine Exists.intro (l + 1, b) (And.intro ?_ (by omega))
        have c2 : l < b := by omega
        simp [c2]
  . simp only [decide_eq_false hl, decide_eq_true hr]
    constructor
    . intro _h0; cases _h0 with | _ iv _hm0 => cases _hm0 with | _ hiv _hm1 => cases _hm1 with | _ h1 h2 =>
      by_cases c1 : a < r <;> by_cases c2 : r < b <;>
        simp [c1, c2] at hiv <;> rcases hiv with rfl | rfl <;> omega
    . intro _h0; cases _h0 with | _ h1 _hm0 => cases _hm0 with | _ h2 _hm1 => cases _hm1 with | _ _ hxr =>
      by_cases hx1 : x < r
      . refine Exists.intro (a, r - 1) (And.intro ?_ (by omega))
        have c1 : a < r := by omega
        simp [c1]
      . refine Exists.intro (r + 1, b) (And.intro ?_ (by omega))
        have c2 : r < b := by omega
        simp [c2]
  . simp only [decide_eq_false hl, decide_eq_false hr]
    constructor
    . intro _h0; cases _h0 with | _ iv _hm0 => cases _hm0 with | _ hiv _hm1 => cases _hm1 with | _ h1 h2 =>
      simp at hiv; rw [hiv] at h1 h2; omega
    . intro _h0; cases _h0 with | _ h1 _hm0 => cases _hm0 with | _ h2 _hm1 => cases _hm1 with | _ _ _ =>
      exact Exists.intro (a, b) (And.intro List.mem_cons_self (And.intro h1 h2))

private theorem splitInt_valid_and_pairwise {l r a b : Nat} (hlr : l < r) (hab : a <= b) :
    (forall iv, Membership.mem (splitInt l r a b) iv -> a <= iv.1 /\ iv.1 <= iv.2 /\ iv.2 <= b) /\
    (splitInt l r a b).Pairwise (fun x y => x.2 + 1 < y.1) := by
  unfold splitInt
  by_cases hl : a <= l /\ l <= b <;> by_cases hr : a <= r /\ r <= b
  . simp only [decide_eq_true hl, decide_eq_true hr]
    by_cases c1 : a < l <;> by_cases c2 : l + 1 < r <;> by_cases c3 : r < b <;>
      simp [c1, c2, c3] <;> omega
  . simp only [decide_eq_true hl, decide_eq_false hr]
    by_cases c1 : a < l <;> by_cases c2 : l < b <;>
      simp [c1, c2] <;> omega
  . simp only [decide_eq_false hl, decide_eq_true hr]
    by_cases c1 : a < r <;> by_cases c2 : r < b <;>
      simp [c1, c2] <;> omega
  . simp only [decide_eq_false hl, decide_eq_false hr]
    simp; omega

private theorem flatMap_pair_hits_of_pairwise {cs : List (Prod Nat Nat)} {u v : Nat} (huv : u < v)
    (hvalid : forall iv, Membership.mem cs iv -> iv.1 <= iv.2)
    (hpair : cs.Pairwise (fun x y => x.2 < y.1)) :
    cs.flatMap (fun iv =>
        (if iv.1 <= u /\ u <= iv.2 then [true] else []) ++
        (if iv.1 <= v /\ v <= iv.2 then [false] else [])) =
      (if Exists (fun iv => Membership.mem cs iv /\ iv.1 <= u /\ u <= iv.2) then [true] else []) ++
      (if Exists (fun iv => Membership.mem cs iv /\ iv.1 <= v /\ v <= iv.2) then [false] else []) := by
  induction cs with
  | nil => simp
  | cons iv rest ih =>
    rw [List.pairwise_cons] at hpair
    rw [List.flatMap_cons, ih (fun x hx => hvalid x (List.mem_cons_of_mem iv hx)) hpair.2]
    by_cases hu : iv.1 <= u /\ u <= iv.2 <;> by_cases hv : iv.1 <= v /\ v <= iv.2
    . have hnu : Not (Exists (fun j => Membership.mem rest j /\ j.1 <= u /\ u <= j.2)) := by
        intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ hj1 _ =>
        have := hpair.1 j hj; omega
      have hnv : Not (Exists (fun j => Membership.mem rest j /\ j.1 <= v /\ v <= j.2)) := by
        intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ hj1 _ =>
        have := hpair.1 j hj; omega
      have hexu : Exists (fun j => Membership.mem (iv :: rest) j /\ j.1 <= u /\ u <= j.2) :=
        Exists.intro iv (And.intro List.mem_cons_self hu)
      have hexv : Exists (fun j => Membership.mem (iv :: rest) j /\ j.1 <= v /\ v <= j.2) :=
        Exists.intro iv (And.intro List.mem_cons_self hv)
      simp only [hu.1, hu.2, hv.1, hv.2, and_self, hnu, hnv, hexu, hexv, ite_true, ite_false,
        List.append_nil]
    . have hnu : Not (Exists (fun j => Membership.mem rest j /\ j.1 <= u /\ u <= j.2)) := by
        intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ hj1 _ =>
        have := hpair.1 j hj; omega
      have hexu : Exists (fun j => Membership.mem (iv :: rest) j /\ j.1 <= u /\ u <= j.2) :=
        Exists.intro iv (And.intro List.mem_cons_self hu)
      have hiffv : Exists (fun j => Membership.mem (iv :: rest) j /\ j.1 <= v /\ v <= j.2) <->
          Exists (fun j => Membership.mem rest j /\ j.1 <= v /\ v <= j.2) := by
        constructor
        . intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ h1 h2 =>
          rcases List.mem_cons.mp hj with rfl | hrest
          . exact False.elim (hv (And.intro h1 h2))
          . exact Exists.intro j (And.intro hrest (And.intro h1 h2))
        . intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ h1 h2 =>
          exact Exists.intro j (And.intro (List.mem_cons_of_mem iv hj) (And.intro h1 h2))
      simp only [hu.1, hu.2, and_self, hv, hnu, hexu, hiffv, ite_true, ite_false,
        List.append_nil, List.nil_append]
    . have hnv : Not (Exists (fun j => Membership.mem rest j /\ j.1 <= v /\ v <= j.2)) := by
        intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ hj1 _ =>
        have := hpair.1 j hj; omega
      have hnu : Not (Exists (fun j => Membership.mem rest j /\ j.1 <= u /\ u <= j.2)) := by
        intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ hj1 _ =>
        have := hpair.1 j hj; omega
      have hexv : Exists (fun j => Membership.mem (iv :: rest) j /\ j.1 <= v /\ v <= j.2) :=
        Exists.intro iv (And.intro List.mem_cons_self hv)
      have hnux : Not (Exists (fun j => Membership.mem (iv :: rest) j /\ j.1 <= u /\ u <= j.2)) := by
        intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ h1 h2 =>
        rcases List.mem_cons.mp hj with rfl | hrest
        . exact hu (And.intro h1 h2)
        . exact hnu (Exists.intro j (And.intro hrest (And.intro h1 h2)))
      simp only [hu, hv.1, hv.2, and_self, hnu, hnv, hexv, hnux, ite_true, ite_false,
        List.append_nil, List.nil_append]
    . have hiffu : Exists (fun j => Membership.mem (iv :: rest) j /\ j.1 <= u /\ u <= j.2) <->
          Exists (fun j => Membership.mem rest j /\ j.1 <= u /\ u <= j.2) := by
        constructor
        . intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ h1 h2 =>
          rcases List.mem_cons.mp hj with rfl | hrest
          . exact False.elim (hu (And.intro h1 h2))
          . exact Exists.intro j (And.intro hrest (And.intro h1 h2))
        . intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ h1 h2 =>
          exact Exists.intro j (And.intro (List.mem_cons_of_mem iv hj) (And.intro h1 h2))
      have hiffv : Exists (fun j => Membership.mem (iv :: rest) j /\ j.1 <= v /\ v <= j.2) <->
          Exists (fun j => Membership.mem rest j /\ j.1 <= v /\ v <= j.2) := by
        constructor
        . intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ h1 h2 =>
          rcases List.mem_cons.mp hj with rfl | hrest
          . exact False.elim (hv (And.intro h1 h2))
          . exact Exists.intro j (And.intro hrest (And.intro h1 h2))
        . intro _h0; cases _h0 with | _ j _hm0 => cases _hm0 with | _ hj _hm1 => cases _hm1 with | _ h1 h2 =>
          exact Exists.intro j (And.intro (List.mem_cons_of_mem iv hj) (And.intro h1 h2))
      simp only [hu, hv, hiffu, hiffv, ite_false, List.append_nil, List.nil_append]

private theorem buildLTree_atDepth {w : List Bool} (p : Repairing w) (t : Nat)
    (ht : t <= p.pairs.length) :
    forall k a b, a <= b ->
      (forall x, a <= x -> x <= b -> Membership.mem (erasedSet p.pairs t) x) ->
      (buildLTree p.pairs t a b).atDepth (2 * k + 1) = [] /\
      (buildLTree p.pairs t a b).atDepth (2 * k + 2) =
        if hkt : k < t then
          (if a <= p.pairs[t - 1 - k].1 /\ p.pairs[t - 1 - k].1 <= b then [true] else []) ++
          (if a <= p.pairs[t - 1 - k].2 /\ p.pairs[t - 1 - k].2 <= b then [false] else [])
        else [] := by
  induction t with
  | zero =>
    intro k a b hab hsub
    have ha := hsub a le_rfl hab
    simp [erasedSet] at ha
  | succ t ih =>
    intro k a b hab hsub
    have hlt : t < p.pairs.length := by omega
    have hget : p.pairs.getD t (0, 0) = p.pairs[t] := by simp [List.getD_eq_getElem?_getD, hlt]
    have hv := p.pairs_valid (p.pairs[t]) (List.getElem_mem hlt)
    let l := (p.pairs.getD t (0, 0)).1
    let r := (p.pairs.getD t (0, 0)).2
    have hlr : l = p.pairs[t].1 /\ r = p.pairs[t].2 :=
      And.intro (congrArg Prod.fst hget) (congrArg Prod.snd hget)
    have hl_lt : l < r := by rw [hlr.1, hlr.2]; exact hv.1
    have herased : forall x, a <= x -> x <= b -> Ne x l -> Ne x r ->
        Membership.mem (erasedSet p.pairs t) x := by
      intro x hx1 hx2 hxl hxr
      have hx := hsub x hx1 hx2
      have htk : p.pairs.take (t + 1) = p.pairs.take t ++ [p.pairs[t]] :=
        take_succ_eq_append hlt
      simp only [erasedSet, htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.toFinset_append, Finset.mem_union, List.mem_toFinset] at hx
      rcases hx with hprev | hnew
      . exact List.mem_toFinset.mpr hprev
      . simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
        rcases hnew with h1 | h2
        . exact False.elim (hxl (h1.trans hlr.1.symm))
        . exact False.elim (hxr (h2.trans hlr.2.symm))
    cases k with
    | zero =>
      dsimp only [buildLTree]
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_sub_cancel, Nat.sub_zero,
        Nat.zero_lt_succ, dite_true, <- hlr.1, <- hlr.2]
      by_cases hl : a <= l /\ l <= b <;> by_cases hr : a <= r /\ r <= b
      . have h1 : a <= (p.pairs.getD t (0, 0)).1 /\ (p.pairs.getD t (0, 0)).1 <= b := hl
        have h2 : a <= (p.pairs.getD t (0, 0)).2 /\ (p.pairs.getD t (0, 0)).2 <= b := hr
        simp only [hl.1, hl.2, hr.1, hr.2, and_self, decide_eq_true h1, decide_eq_true h2, ite_true]
        by_cases c1 : a < (p.pairs.getD t (0, 0)).1 <;>
          by_cases c2 : (p.pairs.getD t (0, 0)).1 + 1 < (p.pairs.getD t (0, 0)).2 <;>
          by_cases c3 : (p.pairs.getD t (0, 0)).2 < b <;>
          simp only [c1, c2, c3, decide_true, decide_false, LTree.atDepth, optToList,
            List.nil_append, List.append_nil, List.cons_append, and_self]
      . have h1 : a <= (p.pairs.getD t (0, 0)).1 /\ (p.pairs.getD t (0, 0)).1 <= b := hl
        have h2 : Not (a <= (p.pairs.getD t (0, 0)).2 /\ (p.pairs.getD t (0, 0)).2 <= b) := hr
        simp only [hl.1, hl.2, and_self, hr, decide_eq_true h1, decide_eq_false h2, ite_true, ite_false]
        by_cases cL : a < (p.pairs.getD t (0, 0)).1 <;> by_cases cR : (p.pairs.getD t (0, 0)).1 < b <;>
          simp only [singleEndpointLTree, cL, cR, decide_true, decide_false, LTree.atDepth,
            optToList, List.nil_append, List.append_nil, and_self]
      . have h1 : Not (a <= (p.pairs.getD t (0, 0)).1 /\ (p.pairs.getD t (0, 0)).1 <= b) := hl
        have h2 : a <= (p.pairs.getD t (0, 0)).2 /\ (p.pairs.getD t (0, 0)).2 <= b := hr
        simp only [hl, hr.1, hr.2, and_self, decide_eq_false h1, decide_eq_true h2, ite_true, ite_false]
        by_cases cL : a < (p.pairs.getD t (0, 0)).2 <;> by_cases cR : (p.pairs.getD t (0, 0)).2 < b <;>
          simp only [singleEndpointLTree, cL, cR, decide_true, decide_false, LTree.atDepth,
            optToList, List.nil_append, List.append_nil, and_self]
      . have h1 : Not (a <= (p.pairs.getD t (0, 0)).1 /\ (p.pairs.getD t (0, 0)).1 <= b) := hl
        have h2 : Not (a <= (p.pairs.getD t (0, 0)).2 /\ (p.pairs.getD t (0, 0)).2 <= b) := hr
        simp only [hl, hr, decide_eq_false h1, decide_eq_false h2, ite_false, LTree.atDepth, optToList,
          List.append_nil, and_self]
    | succ k' =>
      have h1 : 2 * (k' + 1) + 1 = (2 * k') + 3 := by omega
      have h2 : 2 * (k' + 1) + 2 = (2 * k' + 1) + 3 := by omega
      rw [h1, h2, buildLTree_atDepth_shift, buildLTree_atDepth_shift]
      have hvp := splitInt_valid_and_pairwise hl_lt hab
      have hmem_erased : forall iv, Membership.mem (splitInt l r a b) iv ->
          iv.1 <= iv.2 /\ (forall x, iv.1 <= x -> x <= iv.2 -> Membership.mem (erasedSet p.pairs t) x) := by
        intro iv hiv
        have hb := hvp.1 iv hiv
        refine And.intro hb.2.1 (fun x hx1 hx2 => ?_)
        have hm := (splitInt_mem_iff hl_lt hab (x := x)).mp
          (Exists.intro iv (And.intro hiv (And.intro hx1 hx2)))
        exact herased x hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
      refine And.intro ?_ ?_
      . rw [List.flatMap_eq_nil_iff]
        intro iv hiv
        have hm := hmem_erased iv hiv
        exact (ih (Nat.le_of_succ_le ht) k' iv.1 iv.2 hm.1 hm.2).1
      . by_cases hk : k' < t
        . have hk1 : k' + 1 < t + 1 := by omega
          simp only [hk1, dite_true]
          have hidxEq : t + 1 - 1 - (k' + 1) = t - 1 - k' := by omega
          simp only [hidxEq]
          let idx := t - 1 - k'
          have hidxlt : idx < t := by omega
          have hvidx := p.pairs_valid (p.pairs[idx]) (List.getElem_mem (by omega))
          have hdisj_idx : Ne p.pairs[idx].1 l /\ Ne p.pairs[idx].1 r /\
              Ne p.pairs[idx].2 l /\ Ne p.pairs[idx].2 r := by
            have hsub1 : Membership.mem ((p.pairs.take t).flatMap fun pr => [pr.1, pr.2])
                p.pairs[idx].1 :=
              List.mem_flatMap.mpr (Exists.intro p.pairs[idx]
                (And.intro (List.mem_take_iff_getElem.mpr
                  (Exists.intro idx (Exists.intro (by omega) rfl))) (by simp)))
            have hsub2 : Membership.mem ((p.pairs.take t).flatMap fun pr => [pr.1, pr.2])
                p.pairs[idx].2 :=
              List.mem_flatMap.mpr (Exists.intro p.pairs[idx]
                (And.intro (List.mem_take_iff_getElem.mpr
                  (Exists.intro idx (Exists.intro (by omega) rfl))) (by simp)))
            have htk : p.pairs.take (t + 1) = p.pairs.take t ++ [p.pairs[t]] :=
              take_succ_eq_append hlt
            have hnod : ((p.pairs.take (t + 1)).flatMap fun pr => [pr.1, pr.2]).Nodup :=
              p.pairs_nodup.sublist ((List.take_sublist (t + 1) p.pairs).flatMap _)
            rw [htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.nodup_append] at hnod
            have hdj := hnod.2.2
            refine And.intro (fun h => hdj _ hsub1 p.pairs[t].1 (by simp) (by rw [h, hlr.1]))
              (And.intro (fun h => hdj _ hsub1 p.pairs[t].2 (by simp) (by rw [h, hlr.2]))
              (And.intro (fun h => hdj _ hsub2 p.pairs[t].1 (by simp) (by rw [h, hlr.1]))
                (fun h => hdj _ hsub2 p.pairs[t].2 (by simp) (by rw [h, hlr.2]))))
          have hcongr : (splitInt l r a b).flatMap
              (fun iv => (buildLTree p.pairs t iv.1 iv.2).atDepth (2 * k' + 2)) =
              (splitInt l r a b).flatMap (fun iv =>
                (if iv.1 <= p.pairs[idx].1 /\ p.pairs[idx].1 <= iv.2 then [true] else []) ++
                (if iv.1 <= p.pairs[idx].2 /\ p.pairs[idx].2 <= iv.2 then [false] else [])) := by
            apply List.flatMap_congr
            intro iv hiv
            have hm := hmem_erased iv hiv
            have hih := (ih (Nat.le_of_succ_le ht) k' iv.1 iv.2 hm.1 hm.2).2
            simp only [hk, dite_true] at hih
            exact hih
          change (splitInt l r a b).flatMap
            (fun iv => (buildLTree p.pairs t iv.1 iv.2).atDepth (2 * k' + 2)) = _
          rw [hcongr]
          have hpairLt : (splitInt l r a b).Pairwise (fun x y => x.2 < y.1) :=
            hvp.2.imp (fun h => by omega)
          rw [flatMap_pair_hits_of_pairwise hvidx.1 (fun iv hiv => (hvp.1 iv hiv).2.1) hpairLt]
          have h1iff : Exists (fun iv => Membership.mem (splitInt l r a b) iv /\
              iv.1 <= p.pairs[idx].1 /\ p.pairs[idx].1 <= iv.2) <->
              (a <= p.pairs[idx].1 /\ p.pairs[idx].1 <= b) := by
            rw [splitInt_mem_iff hl_lt hab]
            exact Iff.intro (fun h => And.intro h.1 h.2.1)
              (fun h => And.intro h.1 (And.intro h.2 (And.intro hdisj_idx.1 hdisj_idx.2.1)))
          have h2iff : Exists (fun iv => Membership.mem (splitInt l r a b) iv /\
              iv.1 <= p.pairs[idx].2 /\ p.pairs[idx].2 <= iv.2) <->
              (a <= p.pairs[idx].2 /\ p.pairs[idx].2 <= b) := by
            rw [splitInt_mem_iff hl_lt hab]
            exact Iff.intro (fun h => And.intro h.1 h.2.1)
              (fun h => And.intro h.1 (And.intro h.2 (And.intro hdisj_idx.2.2.1 hdisj_idx.2.2.2)))
          simp only [h1iff, h2iff]; rfl
        . have hk1 : Not (k' + 1 < t + 1) := by omega
          simp only [hk1, dite_false]
          rw [List.flatMap_eq_nil_iff]
          intro iv hiv
          have hm := hmem_erased iv hiv
          have hih := (ih (Nat.le_of_succ_le ht) k' iv.1 iv.2 hm.1 hm.2).2
          simp only [hk, dite_false] at hih
          exact hih

private theorem buildLTree_edges_top_single (ps : List (Prod Nat Nat)) (t a b d : Nat)
    (hd : d = 1 \/ d = 2) (_hlr : (ps.getD t (0, 0)).1 < (ps.getD t (0, 0)).2) :
    let l := (ps.getD t (0, 0)).1
    let r := (ps.getD t (0, 0)).2
    let e := (buildLTree ps (t + 1) a b).edgesAtDepth d
    let c := (splitInt l r a b).length
    ((Not (a <= l /\ l <= b) /\ Not (a <= r /\ r <= b)) -> e = 1 /\ c = 1) /\
    (((a <= l /\ l <= b) /\ Not (a <= r /\ r <= b)) ->
      e <= 2 /\ e <= c + 1 /\ (e = 1 \/ e = c)) /\
    ((Not (a <= l /\ l <= b) /\ (a <= r /\ r <= b)) ->
      e <= 2 /\ e <= c + 1 /\ (e = 1 \/ e = c)) /\
    (((a <= l /\ l <= b) /\ (a <= r /\ r <= b)) -> e <= max 1 c + 1) := by
  intro l r e c
  rcases hd with rfl | rfl
  . refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro _h0; cases _h0 with | _ hnl hnr =>
      dsimp only [e, c, buildLTree, splitInt]
      simp only [show (ps.getD t (0, 0)).1 = l from rfl, show (ps.getD t (0, 0)).2 = r from rfl,
        decide_eq_false hnl, decide_eq_false hnr, LTree.edgesAtDepth, List.length_cons,
        List.length_nil, and_self]
    . intro _h0; cases _h0 with | _ hl hnr =>
      dsimp only [e, c, buildLTree, splitInt]
      simp only [show (ps.getD t (0, 0)).1 = l from rfl, show (ps.getD t (0, 0)).2 = r from rfl,
        decide_eq_true hl, decide_eq_false hnr]
      by_cases c1 : a < l <;> by_cases c2 : l < b <;>
        simp [singleEndpointLTree, c1, c2, LTree.edgesAtDepth]
    . intro _h0; cases _h0 with | _ hnl hr =>
      dsimp only [e, c, buildLTree, splitInt]
      simp only [show (ps.getD t (0, 0)).1 = l from rfl, show (ps.getD t (0, 0)).2 = r from rfl,
        decide_eq_false hnl, decide_eq_true hr]
      by_cases c1 : a < r <;> by_cases c2 : r < b <;>
        simp [singleEndpointLTree, c1, c2, LTree.edgesAtDepth]
    . intro _h0; cases _h0 with | _ hl hr =>
      dsimp only [e, c, buildLTree, splitInt]
      simp only [show (ps.getD t (0, 0)).1 = l from rfl, show (ps.getD t (0, 0)).2 = r from rfl,
        decide_eq_true hl, decide_eq_true hr]
      by_cases c1 : a < l <;> by_cases c2 : l + 1 < r <;> by_cases c3 : r < b <;>
        simp [c1, c2, c3, LTree.edgesAtDepth]
  . refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro _h0; cases _h0 with | _ hnl hnr =>
      dsimp only [e, c, buildLTree, splitInt]
      simp only [show (ps.getD t (0, 0)).1 = l from rfl, show (ps.getD t (0, 0)).2 = r from rfl,
        decide_eq_false hnl, decide_eq_false hnr, LTree.edgesAtDepth, List.length_cons,
        List.length_nil, and_self]
    . intro _h0; cases _h0 with | _ hl hnr =>
      dsimp only [e, c, buildLTree, splitInt]
      simp only [show (ps.getD t (0, 0)).1 = l from rfl, show (ps.getD t (0, 0)).2 = r from rfl,
        decide_eq_true hl, decide_eq_false hnr]
      by_cases c1 : a < l <;> by_cases c2 : l < b <;>
        simp [singleEndpointLTree, c1, c2, LTree.edgesAtDepth]
    . intro _h0; cases _h0 with | _ hnl hr =>
      dsimp only [e, c, buildLTree, splitInt]
      simp only [show (ps.getD t (0, 0)).1 = l from rfl, show (ps.getD t (0, 0)).2 = r from rfl,
        decide_eq_false hnl, decide_eq_true hr]
      by_cases c1 : a < r <;> by_cases c2 : r < b <;>
        simp [singleEndpointLTree, c1, c2, LTree.edgesAtDepth]
    . intro _h0; cases _h0 with | _ hl hr =>
      dsimp only [e, c, buildLTree, splitInt]
      simp only [show (ps.getD t (0, 0)).1 = l from rfl, show (ps.getD t (0, 0)).2 = r from rfl,
        decide_eq_true hl, decide_eq_true hr]
      by_cases c1 : a < l <;> by_cases c2 : l + 1 < r <;> by_cases c3 : r < b <;>
        simp [c1, c2, c3, LTree.edgesAtDepth]

private theorem sum_edges_top_bound (ps : List (Prod Nat Nat)) (t d : Nat) (hd : d = 1 \/ d = 2)
    (hlr : (ps.getD t (0, 0)).1 < (ps.getD t (0, 0)).2) (cs : List (Prod Nat Nat))
    (hpair : cs.Pairwise (fun x y => x.2 < y.1)) :
    let l := (ps.getD t (0, 0)).1
    let r := (ps.getD t (0, 0)).2
    let sE := (cs.map (fun iv => (buildLTree ps (t + 1) iv.1 iv.2).edgesAtDepth d)).sum
    let sC := (cs.flatMap (fun iv => splitInt l r iv.1 iv.2)).length
    ((forall iv, Membership.mem cs iv -> Not (iv.1 <= l /\ l <= iv.2) /\ Not (iv.1 <= r /\ r <= iv.2)) ->
      sE = cs.length /\ sC = cs.length) /\
    ((forall iv, Membership.mem cs iv -> Not (iv.1 <= r /\ r <= iv.2)) ->
      sE <= cs.length + 1 /\ sE <= sC + 1 /\ (sE <= cs.length \/ sE <= sC)) /\
    ((forall iv, Membership.mem cs iv -> Not (iv.1 <= l /\ l <= iv.2)) ->
      sE <= cs.length + 1 /\ sE <= sC + 1 /\ (sE <= cs.length \/ sE <= sC)) /\
    (sE <= max cs.length sC + 1) := by
  induction cs with
  | nil => simp
  | cons iv rest ih =>
    rw [List.pairwise_cons] at hpair
    cases ih hpair.2 with | _ ih0 _hm0 => cases _hm0 with | _ ihL _hm1 => cases _hm1 with | _ ihR ihBoth =>
    let l := (ps.getD t (0, 0)).1
    let r := (ps.getD t (0, 0)).2
    have hs := buildLTree_edges_top_single ps t iv.1 iv.2 d hd hlr
    dsimp only at hs ih0 ihL ihR ihBoth
    have hnoL : iv.1 <= l /\ l <= iv.2 ->
        forall j, Membership.mem rest j -> Not (j.1 <= l /\ l <= j.2) := by
      intro hl j hj hjj; cases hjj with | _ hj1 _ => have := hpair.1 j hj; omega
    have hnoR : iv.1 <= r /\ r <= iv.2 ->
        forall j, Membership.mem rest j -> Not (j.1 <= r /\ r <= j.2) := by
      intro hr j hj hjj; cases hjj with | _ hj1 _ => have := hpair.1 j hj; omega
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      List.length_cons]
    revert ihBoth; revert ihR; revert ihL; revert ih0; revert hs
    generalize (buildLTree ps (t + 1) iv.1 iv.2).edgesAtDepth d = e0
    generalize (splitInt l r iv.1 iv.2).length = c0
    generalize (rest.map (fun jv => (buildLTree ps (t + 1) jv.1 jv.2).edgesAtDepth d)).sum = eR
    generalize (rest.flatMap (fun jv => splitInt l r jv.1 jv.2)).length = cR
    intro hs ih0 ihL ihR ihBoth
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro hnone
      have h1 := hs.1 (hnone iv List.mem_cons_self)
      have h2 := ih0 (fun j hj => hnone j (List.mem_cons_of_mem iv hj))
      omega
    . intro hnoRall
      have hnr := hnoRall iv List.mem_cons_self
      by_cases hl : iv.1 <= l /\ l <= iv.2
      . have h1 := hs.2.1 (And.intro hl hnr)
        have h2 := ih0 (fun j hj => And.intro (hnoL hl j hj) (hnoRall j (List.mem_cons_of_mem iv hj)))
        omega
      . have h1 := hs.1 (And.intro hl hnr)
        have h2 := ihL (fun j hj => hnoRall j (List.mem_cons_of_mem iv hj))
        omega
    . intro hnoLall
      have hnl := hnoLall iv List.mem_cons_self
      by_cases hr : iv.1 <= r /\ r <= iv.2
      . have h1 := hs.2.2.1 (And.intro hnl hr)
        have h2 := ih0 (fun j hj => And.intro (hnoLall j (List.mem_cons_of_mem iv hj)) (hnoR hr j hj))
        omega
      . have h1 := hs.1 (And.intro hnl hr)
        have h2 := ihR (fun j hj => hnoLall j (List.mem_cons_of_mem iv hj))
        omega
    . by_cases hl : iv.1 <= l /\ l <= iv.2 <;> by_cases hr : iv.1 <= r /\ r <= iv.2
      . have h1 := hs.2.2.2 (And.intro hl hr)
        have h2 := ih0 (fun j hj => And.intro (hnoL hl j hj) (hnoR hr j hj))
        omega
      . have h1 := hs.2.1 (And.intro hl hr)
        have h2 := ihR (hnoL hl)
        omega
      . have h1 := hs.2.2.1 (And.intro hl hr)
        have h2 := ihL (hnoR hr)
        omega
      . have h1 := hs.1 (And.intro hl hr)
        omega

private theorem length_le_intervalCount_of_sep {S : Finset Nat} {cs : List (Prod Nat Nat)}
    (hvalid : forall iv, Membership.mem cs iv -> iv.1 <= iv.2)
    (hsep : cs.Pairwise (fun x y => x.2 + 1 < y.1))
    (hcov : forall x, Membership.mem S x <->
      Exists (fun iv => Membership.mem cs iv /\ iv.1 <= x /\ x <= iv.2)) :
    cs.length <= intervalCount S := by
  have hsub : (cs.map Prod.snd).toFinset <= S.filter (fun x => Not (Membership.mem S (x + 1))) := by
    intro b hb
    rw [List.mem_toFinset, List.mem_map] at hb
    cases hb with | _ iv _hm0 => cases _hm0 with | _ hiv _hrfl2 =>
    subst _hrfl2
    rw [Finset.mem_filter]
    refine And.intro ?_ ?_
    . exact (hcov iv.2).mpr (Exists.intro iv (And.intro hiv (And.intro (hvalid iv hiv) le_rfl)))
    . intro hsucc
      cases (hcov (iv.2 + 1)).mp hsucc with | _ jw _hm0 => cases _hm0 with | _ hjw _hm1 =>
      cases _hm1 with | _ hj1 hj2 =>
      have hne : Ne iv jw := by
        intro heq; rw [heq] at hj2; omega
      have hord : iv.2 + 1 < jw.1 \/ jw.2 + 1 < iv.1 := by
        have hmem := List.pairwise_iff_getElem.mp hsep
        cases List.mem_iff_getElem.mp hiv with | _ i _hm0 => cases _hm0 with | _ hi _hrfl2 =>
        subst _hrfl2
        cases List.mem_iff_getElem.mp hjw with | _ j _hm0 => cases _hm0 with | _ hj _hrfl2 =>
        subst _hrfl2
        by_cases hij : i < j
        . left; exact hmem i j hi hj hij
        . have hji : j < i := by
            by_cases heqij : i = j
            . subst heqij; exact False.elim (hne rfl)
            . omega
          right; exact hmem j i hj hi hji
      rcases hord with h1 | h2
      . omega
      . have := hvalid iv hiv; omega
  have hnod : (cs.map Prod.snd).Nodup := by
    rw [List.nodup_map_iff_inj_on]
    . intro x hx y hy hxy
      cases List.mem_iff_getElem.mp hx with | _ i _hm0 => cases _hm0 with | _ hi _hrfl2 =>
      subst _hrfl2
      cases List.mem_iff_getElem.mp hy with | _ j _hm0 => cases _hm0 with | _ hj _hrfl2 =>
      subst _hrfl2
      have hmem := List.pairwise_iff_getElem.mp hsep
      by_cases hij : i < j
      . have h1 := hmem i j hi hj hij
        have h2 := hvalid cs[j] hy
        omega
      . by_cases hji : j < i
        . have h1 := hmem j i hj hi hji
          have h2 := hvalid cs[i] hx
          omega
        . have heq : i = j := by omega
          subst heq; rfl
    . exact hsep.imp_of_mem (fun {x y} hx _ h heq => by
        subst heq; have := hvalid x hx; omega)
  have hcard : cs.length = (cs.map Prod.snd).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnod, List.length_map]
  rw [hcard]
  exact Finset.card_le_card hsub

private theorem buildLTree_sum_edges_le {w : List Bool} (p : Repairing w) :
    forall t, t <= p.pairs.length ->
    forall cs : List (Prod Nat Nat),
      (forall iv, Membership.mem cs iv -> iv.1 <= iv.2) ->
      cs.Pairwise (fun x y => x.2 + 1 < y.1) ->
      (forall x, Membership.mem (erasedSet p.pairs t) x <->
        Exists (fun iv => Membership.mem cs iv /\ iv.1 <= x /\ x <= iv.2)) ->
      forall d, 1 <= d ->
        (cs.map (fun iv => (buildLTree p.pairs t iv.1 iv.2).edgesAtDepth d)).sum <=
          repairingWidth p + 1 := by
  intro t
  induction t with
  | zero =>
    intro _ cs _ _ _ d _
    have h0 : (cs.map (fun iv => (buildLTree p.pairs 0 iv.1 iv.2).edgesAtDepth d)).sum = 0 := by
      induction cs with
      | nil => simp
      | cons iv rest ihc => simp [buildLTree, LTree.edgesAtDepth]
    omega
  | succ t ih =>
    intro ht cs hvalid hsep hcov d hd1
    have hlt : t < p.pairs.length := by omega
    have hget : p.pairs.getD t (0, 0) = p.pairs[t] := by simp [List.getD_eq_getElem?_getD, hlt]
    have hv := p.pairs_valid (p.pairs[t]) (List.getElem_mem hlt)
    let l := (p.pairs.getD t (0, 0)).1
    let r := (p.pairs.getD t (0, 0)).2
    have hlr : l = p.pairs[t].1 /\ r = p.pairs[t].2 :=
      And.intro (congrArg Prod.fst hget) (congrArg Prod.snd hget)
    have hl_lt : l < r := by rw [hlr.1, hlr.2]; exact hv.1
    let csNext := cs.flatMap (fun iv => splitInt l r iv.1 iv.2)
    have hvalidN : forall jw, Membership.mem csNext jw -> jw.1 <= jw.2 := by
      intro jw hjw
      cases List.mem_flatMap.mp hjw with | _ iv _hm0 => cases _hm0 with | _ hiv hsplit =>
      exact ((splitInt_valid_and_pairwise hl_lt (hvalid iv hiv)).1 jw hsplit).2.1
    have hsepN : csNext.Pairwise (fun x y => x.2 + 1 < y.1) := by
      dsimp only [csNext]
      clear ih hcov hvalidN
      induction cs with
      | nil => simp
      | cons iv rest ihc =>
        rw [List.pairwise_cons] at hsep
        rw [List.flatMap_cons, List.pairwise_append]
        have hvp := splitInt_valid_and_pairwise hl_lt (hvalid iv List.mem_cons_self)
        refine And.intro hvp.2 (And.intro
          (ihc (fun x hx => hvalid x (List.mem_cons_of_mem iv hx)) hsep.2) ?_)
        intro x hx y hy
        cases List.mem_flatMap.mp hy with | _ jw _hm0 => cases _hm0 with | _ hjw hjws =>
        have hxle := (hvp.1 x hx).2.2
        have hyge := ((splitInt_valid_and_pairwise hl_lt
          (hvalid jw (List.mem_cons_of_mem iv hjw))).1 y hjws).1
        have hgap := hsep.1 jw hjw
        omega
    have hcovN : forall x, Membership.mem (erasedSet p.pairs t) x <->
        Exists (fun jw => Membership.mem csNext jw /\ jw.1 <= x /\ x <= jw.2) := by
      intro x
      have htk : p.pairs.take (t + 1) = p.pairs.take t ++ [p.pairs[t]] :=
        take_succ_eq_append hlt
      have hnod : ((p.pairs.take (t + 1)).flatMap fun pr => [pr.1, pr.2]).Nodup :=
        p.pairs_nodup.sublist ((List.take_sublist (t + 1) p.pairs).flatMap _)
      rw [htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nodup_append] at hnod
      have hdisj : forall y, Membership.mem (erasedSet p.pairs t) y -> Ne y l /\ Ne y r := by
        intro y hy
        simp only [erasedSet, List.mem_toFinset] at hy
        exact And.intro
          (fun h => hnod.2.2 y hy p.pairs[t].1 (by simp) (by rw [h, hlr.1]))
          (fun h => hnod.2.2 y hy p.pairs[t].2 (by simp) (by rw [h, hlr.2]))
      have hmemNext : Membership.mem (erasedSet p.pairs t) x <->
          (Membership.mem (erasedSet p.pairs (t + 1)) x /\ Ne x l /\ Ne x r) := by
        constructor
        . intro hx
          have hne := hdisj x hx
          refine And.intro ?_ hne
          simp only [erasedSet, htk, List.flatMap_append, List.toFinset_append,
            Finset.mem_union]
          exact Or.inl hx
        . intro _h0; cases _h0 with | _ hx _hm0 => cases _hm0 with | _ hxl hxr =>
          simp only [erasedSet, htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.toFinset_append, Finset.mem_union, List.mem_toFinset] at hx
          rcases hx with hprev | hnew
          . exact List.mem_toFinset.mpr hprev
          . simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
            rcases hnew with h1 | h2
            . exact False.elim (hxl (h1.trans hlr.1.symm))
            . exact False.elim (hxr (h2.trans hlr.2.symm))
      rw [hmemNext, hcov x]
      constructor
      . intro h; cases h with | _ hm1 hm2 =>
        cases hm1 with | _ iv hm3 => cases hm3 with | _ hiv hm4 =>
        cases hm4 with | _ h1 h2 => cases hm2 with | _ hxl hxr =>
        cases (splitInt_mem_iff hl_lt (hvalid iv hiv) (x := x)).mpr (And.intro h1 (And.intro h2 (And.intro
          hxl hxr))) with
        | _ jw _hm0 => cases _hm0 with | _ hjw _hm1 => cases _hm1 with | _ hj1 hj2 =>
        exact Exists.intro jw (And.intro (List.mem_flatMap.mpr (Exists.intro iv (And.intro hiv hjw)))
          (And.intro hj1 hj2))
      . intro _h0; cases _h0 with | _ jw _hm0 => cases _hm0 with | _ hjw _hm1 => cases _hm1 with | _ hj1 hj2 =>
        cases List.mem_flatMap.mp hjw with | _ iv _hm0 => cases _hm0 with | _ hiv hsplit =>
        have hm := (splitInt_mem_iff hl_lt (hvalid iv hiv) (x := x)).mp
          (Exists.intro jw (And.intro hsplit (And.intro hj1 hj2)))
        exact And.intro (Exists.intro iv (And.intro hiv (And.intro hm.1 hm.2.1))) hm.2.2
    cases d with
    | zero => omega
    | succ d' =>
      cases d' with
      | zero =>
        have hbd := (sum_edges_top_bound p.pairs t 1 (Or.inl rfl) hl_lt cs
          (hsep.imp (fun h => by omega))).2.2.2
        have h1 : cs.length <= repairingWidth p :=
          le_trans (length_le_intervalCount_of_sep hvalid hsep hcov)
            (intervalCount_erasedSet_le p (t + 1))
        have h2 : csNext.length <= repairingWidth p :=
          le_trans (length_le_intervalCount_of_sep hvalidN hsepN hcovN)
            (intervalCount_erasedSet_le p t)
        change (cs.map (fun iv => (buildLTree p.pairs (t + 1) iv.1 iv.2).edgesAtDepth 1)).sum <=
          max cs.length csNext.length + 1 at hbd
        change (cs.map (fun iv => (buildLTree p.pairs (t + 1) iv.1 iv.2).edgesAtDepth 1)).sum <=
          repairingWidth p + 1
        omega
      | succ d'' =>
        cases d'' with
        | zero =>
          have hbd := (sum_edges_top_bound p.pairs t 2 (Or.inr rfl) hl_lt cs
            (hsep.imp (fun h => by omega))).2.2.2
          have h1 : cs.length <= repairingWidth p :=
            le_trans (length_le_intervalCount_of_sep hvalid hsep hcov)
              (intervalCount_erasedSet_le p (t + 1))
          have h2 : csNext.length <= repairingWidth p :=
            le_trans (length_le_intervalCount_of_sep hvalidN hsepN hcovN)
              (intervalCount_erasedSet_le p t)
          change (cs.map (fun iv => (buildLTree p.pairs (t + 1) iv.1 iv.2).edgesAtDepth 2)).sum <=
            max cs.length csNext.length + 1 at hbd
          change (cs.map (fun iv => (buildLTree p.pairs (t + 1) iv.1 iv.2).edgesAtDepth 2)).sum <=
            repairingWidth p + 1
          omega
        | succ m =>
          have hshift : (cs.map (fun iv => (buildLTree p.pairs (t + 1) iv.1 iv.2).edgesAtDepth
              (m + 3))).sum =
              (csNext.map (fun iv => (buildLTree p.pairs t iv.1 iv.2).edgesAtDepth (m + 1))).sum := by
            dsimp only [csNext]
            clear ih hcov hcovN hsepN hvalidN hvalid hsep
            induction cs with
            | nil => simp
            | cons iv rest ihc =>
              rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
                List.sum_append, buildLTree_edgesAtDepth_shift, ihc]
          rw [hshift]
          exact ih (Nat.le_of_lt ht) csNext hvalidN hsepN hcovN (m + 1) (by omega)

/-- Constructs a binary tree `T` and `TreeDeriv T` realizing any valid re-pairing `p : Repairing w`
with `treeWidth T <= repairingWidth p + 1`. -/
theorem repairingToTreeDeriv {w : List Bool} (p : Repairing w) :
    Exists (fun T : BinTree => Exists (fun d : TreeDeriv T =>
      derivWord T d = w /\ treeWidth T <= repairingWidth p + 1)) := by
  by_cases hw : w.length = 0
  . have hwnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hwnil
    refine Exists.intro BinTree.leaf (Exists.intro
      { val := fun _ => none
        depth_valid := fun _ => Or.inl rfl }
      (And.intro rfl ?_))
    simp [treeWidth, treeEdges, treeEdgesAux]
  . have hwpos : 0 < w.length := Nat.pos_of_ne_zero hw
    let L := buildLTree p.pairs p.pairs.length 0 (w.length - 1)
    have hcovAll : forall x, Membership.mem (erasedSet p.pairs p.pairs.length) x <->
        0 <= x /\ x <= w.length - 1 := by
      intro x
      simp only [erasedSet, List.take_length, List.mem_toFinset]
      constructor
      . intro hx
        cases List.mem_flatMap.mp hx with | _ pr _hm0 => cases _hm0 with | _ hpr hxpr =>
        have hv := p.pairs_valid pr hpr
        rcases List.mem_cons.mp hxpr with rfl | h2
        . omega
        . have hx2 : x = pr.2 := by simpa using h2
          omega
      . intro hx
        exact p.pairs_cover x (by omega)
    have hword : L.word = w := by
      have hw1 := buildLTree_word p p.pairs.length le_rfl 0 (w.length - 1) (by omega) (by omega)
        (fun x hx1 hx2 => (hcovAll x).mpr (And.intro hx1 hx2))
      rw [show w.length - 1 + 1 - 0 = w.length by omega] at hw1
      have hrg : (List.range w.length).filterMap (fun k => w[0 + k]?) = w := by
        have hmap : (List.range w.length).filterMap (fun k => w[0 + k]?) =
            (List.range w.length).filterMap (fun k => w[k]?) := by
          apply filterMap_congr_mem; intro k _; simp
        rw [hmap]
        clear hmap hw1 hcovAll L p hw hwpos
        induction w with
        | nil => simp
        | cons b ws ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.getElem?_cons_zero]
          simp only [List.filterMap_map]
          congr 1
      exact hw1.trans hrg
    have hd_valid : forall d : Nat,
        ((traversal L.toBinTree).filter fun pr => pr.1.length == d).filterMap L.edgeLabel = [] \/
        ((traversal L.toBinTree).filter fun pr => pr.1.length == d).filterMap L.edgeLabel =
          [true, false] := by
      intro d
      have hfil := LTree_filter_atDepth L [] d
      simp only [List.length_nil, Nat.zero_add, List.drop_zero] at hfil
      change ((traversal L.toBinTree).filter fun pr => pr.1.length == d).filterMap L.edgeLabel =
        L.atDepth d at hfil
      rw [hfil]
      cases d with
      | zero =>
        left
        cases L <;> rfl
      | succ d' =>
        have hpar : Exists (fun k => d' + 1 = 2 * k + 1 \/ d' + 1 = 2 * k + 2) := by
          refine Exists.intro (d' / 2) ?_
          omega
        cases hpar with | _ k hk =>
        rcases hk with hk1 | hk2
        . rw [hk1]
          left
          exact (buildLTree_atDepth p p.pairs.length le_rfl k 0 (w.length - 1) (by omega)
            (fun x hx1 hx2 => (hcovAll x).mpr (And.intro hx1 hx2))).1
        . rw [hk2]
          have h2 := (buildLTree_atDepth p p.pairs.length le_rfl k 0 (w.length - 1) (by omega)
            (fun x hx1 hx2 => (hcovAll x).mpr (And.intro hx1 hx2))).2
          rw [h2]
          by_cases hkt : k < p.pairs.length
          . simp only [hkt, dite_true]
            have hv := p.pairs_valid p.pairs[p.pairs.length - 1 - k]
              (List.getElem_mem (by omega))
            have h1 : 0 <= p.pairs[p.pairs.length - 1 - k].1 /\
                p.pairs[p.pairs.length - 1 - k].1 <= w.length - 1 := by omega
            have h2' : 0 <= p.pairs[p.pairs.length - 1 - k].2 /\
                p.pairs[p.pairs.length - 1 - k].2 <= w.length - 1 := by omega
            right
            simp [h1, h2']
          . left
            simp [hkt]
    refine Exists.intro L.toBinTree (Exists.intro { val := L.edgeLabel, depth_valid := hd_valid }
      (And.intro ?_ ?_))
    . unfold derivWord
      have hfw := LTree_filterMap_word L []
      simp only [List.length_nil, List.drop_zero] at hfw
      exact hfw.trans hword
    . unfold treeWidth
      refine edgeSetWidth_le_of_forall (fun d => ?_)
      have hnod : (treeEdges L.toBinTree).Nodup := treeEdgesAux_nodup [] L.toBinTree
      have hcard : ((treeEdges L.toBinTree).toFinset.filter fun e => e.length == d).card =
          ((treeEdges L.toBinTree).filter fun e => e.length == d).length := by
        have hfn : ((treeEdges L.toBinTree).filter fun e => e.length == d).Nodup := hnod.filter _
        rw [<- List.toFinset_card_of_nodup hfn]
        congr 1; ext e; simp
      rw [hcard]
      have hed := LTree_edgesAtDepth_eq L [] d
      simp only [List.length_nil, Nat.zero_add] at hed
      change ((treeEdges L.toBinTree).filter fun e => e.length == d).length = L.edgesAtDepth d at hed
      rw [hed]
      cases d with
      | zero =>
        have h0 : L.edgesAtDepth 0 = 0 := by cases L <;> rfl
        omega
      | succ d' =>
        have hsum := buildLTree_sum_edges_le p p.pairs.length le_rfl [(0, w.length - 1)]
          (fun iv hiv => by simp at hiv; rw [hiv]; omega)
          (List.pairwise_singleton _ _)
          (fun x => by
            rw [hcovAll x]
            constructor
            . intro hx; exact Exists.intro (0, w.length - 1) (And.intro List.mem_cons_self hx)
            . intro _h0; cases _h0 with | _ iv _hm0 => cases _hm0 with | _ hiv _hm1 => cases _hm1 with | _ h1 h2 =>
              simp at hiv; rw [hiv] at h1 h2; exact And.intro h1 h2)
          (d' + 1) (by omega)
        simpa [L] using hsum

/-- Minimum width `minTreeWidth w` of any binary tree admitting a derivation of the Dyck word `w`
(returns `0` if `w` is not Dyck). -/
noncomputable def minTreeWidth (w : List Bool) : Nat :=
  open Classical in
  if hw : IsDyck w then
    Nat.find (p := fun K => Exists (fun T : BinTree => Exists (fun d : TreeDeriv T =>
        derivWord T d = w /\ treeWidth T <= K)))
      (by
        cases exists_optimal_repairing hw with | _ p _ =>
        cases repairingToTreeDeriv p with | _ T _hm0 => cases _hm0 with | _ d _hm1 => cases _hm1 with | _ hdw htw =>
        exact Exists.intro (repairingWidth p + 1) (Exists.intro T (Exists.intro d (And.intro hdw htw))))
  else 0

/-- Characterization of `minTreeWidth w <= K` for Dyck words `w`. -/
theorem minTreeWidth_le_iff {w : List Bool} (hw : IsDyck w) (K : Nat) :
    minTreeWidth w <= K <->
      Exists (fun T : BinTree => Exists (fun d : TreeDeriv T =>
        derivWord T d = w /\ treeWidth T <= K)) := by
  classical
  unfold minTreeWidth
  simp only [hw, dite_true]
  constructor
  . intro h
    cases Nat.find_spec (p := fun K => Exists (fun T : BinTree => Exists (fun d : TreeDeriv T => derivWord T
      d = w /\ treeWidth T <= K))) _ with
    | _ T _hm0 => cases _hm0 with | _ d _hm1 => cases _hm1 with | _ hdw htw =>
    exact Exists.intro T (Exists.intro d (And.intro hdw (le_trans htw h)))
  . intro h
    exact Nat.find_min' _ h

/-- `Theorem 6` (`app:th:pm1` of Chistikov & Vyalyi 2020): for every Dyck word `w`, the minimum
tree-derivation width differs from `wordWidth w` by at most `1`, specifically
`wordWidth w <= minTreeWidth w <= wordWidth w + 1`. -/
theorem thm6_tree_word_width_diff {w : List Bool} (hw : IsDyck w) :
    wordWidth w <= minTreeWidth w /\ minTreeWidth w <= wordWidth w + 1 := by
  refine And.intro ?_ ?_
  . cases (minTreeWidth_le_iff hw (minTreeWidth w)).mp le_rfl with | _ T _hm0 => cases _hm0 with | _ d _hm1 =>
    cases _hm1 with | _ hdw htw =>
    have h1 := wordWidth_derivWord_le_treeWidth T d
    rw [hdw] at h1
    exact le_trans h1 htw
  . rw [minTreeWidth_le_iff hw (wordWidth w + 1)]
    cases exists_optimal_repairing hw with | _ p hp =>
    cases repairingToTreeDeriv p with | _ T _hm0 => cases _hm0 with | _ d _hm1 => cases _hm1 with | _ hdw htw =>
    exact Exists.intro T (Exists.intro d (And.intro hdw (by omega)))

/-! ## Section 4: Tree Fragments, `maxFactorWidthLen` (`L(W, k)`), and `Lemma 2` -/

/-- Contiguous slice `[i, j)` of `traversal T`. -/
def sliceList (T : BinTree) (i j : Nat) : List (Prod (List Bool) Bool) :=
  ((traversal T).drop i).take (j - i)

/-- Fragment edge set `F_w` associated to the traversal slice `[i, j)`. -/
def sliceEdges (T : BinTree) (i j : Nat) : Finset (List Bool) :=
  ((sliceList T i j).map Prod.fst).toFinset

/-- Factor of `derivWord T d` derived by the traversal slice `[i, j)`. -/
def sliceWord (T : BinTree) (d : TreeDeriv T) (i j : Nat) : List Bool :=
  (sliceList T i j).filterMap d.val

/-- Predicate witnessing that `W` has a tree-derivation factor of length `m` associated to a
fragment of width at most `k`. -/
def HasFactorOfWidth (W : List Bool) (k m : Nat) : Prop :=
  Exists (fun T : BinTree => Exists (fun d : TreeDeriv T =>
    derivWord T d = W /\
    Exists (fun i : Nat => Exists (fun j : Nat =>
      i <= j /\ j <= (traversal T).length /\
      edgeSetWidth (sliceEdges T i j) <= k /\
      (sliceWord T d i j).length = m))))

/-- Maximum length `L(W, k)` of a factor of `W` derived by a fragment of width at most `k` in any
tree derivation of `W` (`Definition 1` / `def:L` of Chistikov & Vyalyi 2020). -/
noncomputable def maxFactorWidthLen (W : List Bool) (k : Nat) : Nat :=
  open Classical in
  ((List.range (W.length + 1)).filter (fun m => decide (HasFactorOfWidth W k m))).foldl max 0

/-- Every traversal slice derives a factor no longer than the whole derived word. -/
theorem sliceWord_length_le (T : BinTree) (d : TreeDeriv T) (i j : Nat) :
    (sliceWord T d i j).length <= (derivWord T d).length := by
  have hsub : List.Sublist (sliceList T i j) (traversal T) :=
    (List.take_sublist (j - i) ((traversal T).drop i)).trans (List.drop_sublist i (traversal T))
  exact (hsub.filterMap d.val).length_le

/-- Every width-`<= k` slice of a derivation of `W` has derived length at most
`maxFactorWidthLen W k`. -/
theorem sliceWord_length_le_maxFactorWidthLen {W : List Bool} {T : BinTree} {d : TreeDeriv T}
    {i j k : Nat} (hdw : derivWord T d = W) (hij : i <= j) (hj : j <= (traversal T).length)
    (hw : edgeSetWidth (sliceEdges T i j) <= k) :
    (sliceWord T d i j).length <= maxFactorWidthLen W k := by
  classical
  have hlen : (sliceWord T d i j).length <= W.length := by
    rw [<- hdw]; exact sliceWord_length_le T d i j
  have hmem : Membership.mem
      ((List.range (W.length + 1)).filter (fun m => decide (HasFactorOfWidth W k m)))
      (sliceWord T d i j).length := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine And.intro (by omega) ?_
    exact Exists.intro T (Exists.intro d (And.intro hdw
      (Exists.intro i (Exists.intro j (And.intro hij (And.intro hj (And.intro hw rfl)))))))
  unfold maxFactorWidthLen
  exact foldl_max_mem (f := id) hmem

/-- Upper bound criterion for `maxFactorWidthLen W k`. -/
theorem maxFactorWidthLen_le_of_forall {W : List Bool} {k B : Nat}
    (h : forall (T : BinTree) (d : TreeDeriv T) (i j : Nat),
      derivWord T d = W -> i <= j -> j <= (traversal T).length ->
      edgeSetWidth (sliceEdges T i j) <= k -> (sliceWord T d i j).length <= B) :
    maxFactorWidthLen W k <= B := by
  classical
  unfold maxFactorWidthLen
  refine foldl_max_le (f := id) (Nat.zero_le B) (fun m hm => ?_)
  rw [List.mem_filter, decide_eq_true_eq] at hm
  cases hm.2 with | _ T _hm0 => cases _hm0 with | _ d _hm1 => cases _hm1 with | _ hdw _hm2 =>
  cases _hm2 with | _ i _hm3 => cases _hm3 with | _ j _hm4 => cases _hm4 with | _ hij _hm5 =>
  cases _hm5 with | _ hj _hm6 => cases _hm6 with | _ hwd hlen =>
  rw [<- hlen]
  exact h T d i j hdw hij hj hwd

/-- Every Dyck word `W` admits a concrete witness realizing `maxFactorWidthLen W k`. -/
theorem exists_maxFactor_witness {W : List Bool} (hW : IsDyck W) (k : Nat) :
    Exists (fun T : BinTree => Exists (fun d : TreeDeriv T =>
      derivWord T d = W /\
      Exists (fun i : Nat => Exists (fun j : Nat =>
        i <= j /\ j <= (traversal T).length /\
        edgeSetWidth (sliceEdges T i j) <= k /\
        (sliceWord T d i j).length = maxFactorWidthLen W k)))) := by
  classical
  let valid := (List.range (W.length + 1)).filter (fun m => decide (HasFactorOfWidth W k m))
  have hmem0 : Membership.mem valid 0 := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine And.intro (by omega) ?_
    cases exists_optimal_repairing hW with | _ p _ =>
    cases repairingToTreeDeriv p with | _ T _hm0 => cases _hm0 with | _ d _hm1 => cases _hm1 with | _ hdw _ =>
    refine Exists.intro T (Exists.intro d (And.intro hdw
      (Exists.intro 0 (Exists.intro 0 (And.intro le_rfl (And.intro (Nat.zero_le _) ?_))))))
    simp [sliceEdges, sliceList, sliceWord]
  have hne : Ne valid [] := by
    intro h0; rw [h0] at hmem0; cases hmem0
  have hmaxMem : Membership.mem valid (valid.foldl max 0) := foldl_max_eq_mem hne
  have hhas : HasFactorOfWidth W k (valid.foldl max 0) := by
    rw [List.mem_filter, decide_eq_true_eq] at hmaxMem
    exact hmaxMem.2
  exact hhas

/-- Monotonicity of `maxFactorWidthLen W k` in the width parameter `k`. -/
theorem maxFactorWidthLen_mono {W : List Bool} {k1 k2 : Nat} (hk : k1 <= k2) :
    maxFactorWidthLen W k1 <= maxFactorWidthLen W k2 :=
  maxFactorWidthLen_le_of_forall (fun _ _ _ _ hdw hij hj hwd =>
    sliceWord_length_le_maxFactorWidthLen hdw hij hj (le_trans hwd hk))

/-- By `Theorem 6`, if `wordWidth W <= k` for a Dyck word `W`, then
`W.length <= maxFactorWidthLen W (k + 1)`. -/
theorem length_le_maxFactorWidthLen_of_wordWidth {W : List Bool} (hW : IsDyck W) {k : Nat}
    (hk : wordWidth W <= k) :
    W.length <= maxFactorWidthLen W (k + 1) := by
  have hmt : minTreeWidth W <= k + 1 :=
    le_trans (thm6_tree_word_width_diff hW).2 (Nat.add_le_add_right hk 1)
  cases (minTreeWidth_le_iff hW (k + 1)).mp hmt with | _ T _hm0 => cases _hm0 with | _ d _hm1 =>
  cases _hm1 with | _ hdw htw =>
  have hfull : sliceWord T d 0 (traversal T).length = W := by
    simpa [sliceWord, sliceList, derivWord] using hdw
  have hsub : sliceEdges T 0 (traversal T).length <= (treeEdges T).toFinset := by
    intro e he
    simp only [sliceEdges, sliceList, List.drop_zero, Nat.sub_zero, List.take_length,
      List.mem_toFinset, List.mem_map] at he
    cases he with | _ p _hm0 => cases _hm0 with | _ hp _hrfl2 =>
    subst _hrfl2
    exact List.mem_toFinset.mpr (mem_treeEdgesAux_of_traversalAux [] T p hp)
  conv_lhs => rw [<- hfull]
  exact sliceWord_length_le_maxFactorWidthLen hdw (Nat.zero_le _) le_rfl
    (le_trans (edgeSetWidth_mono hsub) htw)

private theorem contiguous_slice_in_wrap {alpha : Type} {a b : alpha} {mid pre S post : List alpha}
    (h : [a] ++ mid ++ [b] = pre ++ S ++ post) :
    S = [] \/
    Exists (fun Smid => Exists (fun p1 => Exists (fun p2 =>
      mid = p1 ++ Smid ++ p2 /\
      (S = Smid \/ S = [a] ++ Smid \/ S = Smid ++ [b] \/ S = [a] ++ Smid ++ [b])))) := by
  by_cases hS : S = []
  . left; exact hS
  . right
    have hfront : (pre = [] /\ Exists (fun S1 => S = a :: S1 /\ mid ++ [b] = S1 ++ post)) \/
        Exists (fun pre' => mid ++ [b] = pre' ++ S ++ post) := by
      cases pre with
      | nil =>
        cases S with
        | nil => exact False.elim (hS rfl)
        | cons x S1 =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          left
          exact And.intro rfl (Exists.intro S1 (And.intro (by rw [h.1]) h.2))
      | cons x pre' =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        right
        exact Exists.intro pre' h.2
    have hback : forall (u v w : List alpha), mid ++ [b] = u ++ v ++ w ->
        Exists (fun vmid => Exists (fun q1 => Exists (fun q2 =>
          mid = q1 ++ vmid ++ q2 /\ (v = vmid \/ v = vmid ++ [b])))) := by
      intro u v w heq
      cases w with
      | nil =>
        rw [List.append_nil] at heq
        cases hv : v.reverse with
        | nil =>
          have hv0 : v = [] := List.reverse_eq_nil_iff.mp hv
          subst hv0
          rw [List.append_nil] at heq
          exact Exists.intro [] (Exists.intro mid (Exists.intro []
            (And.intro (by simp) (Or.inl rfl))))
        | cons y ys =>
          have hveq : v = ys.reverse ++ [y] := by
            have := congrArg List.reverse hv
            simpa using this
          rw [hveq, <- List.append_assoc] at heq
          have hmid := List.append_inj_left' heq rfl
          have hy := List.append_inj_right' heq rfl
          injection hy with hyb
          subst hyb
          exact Exists.intro ys.reverse (Exists.intro u (Exists.intro []
            (And.intro (by simpa using hmid) (Or.inr hveq))))
      | cons z zs =>
        cases hrev : (z :: zs).reverse with
        | nil => simp at hrev
        | cons y ys =>
          have hweq : z :: zs = ys.reverse ++ [y] := by
            have := congrArg List.reverse hrev
            simpa using this
          rw [hweq, <- List.append_assoc] at heq
          have hmid := List.append_inj_left' heq rfl
          exact Exists.intro v (Exists.intro u (Exists.intro ys.reverse
            (And.intro hmid (Or.inl rfl))))
    cases hfront with
    | inl hf =>
      cases hf with | _ _ hm => cases hm with | _ S1 hm =>
      cases hm with | _ hS1 hrest =>
      cases hback [] S1 post (by simpa using hrest) with | _ Smid hm =>
      cases hm with | _ q1 hm => cases hm with | _ q2 hm =>
      cases hm with | _ hmid hor =>
      rcases hor with h1 | h2
      . refine Exists.intro Smid (Exists.intro q1 (Exists.intro q2 (And.intro hmid ?_)))
        right; left; rw [hS1, h1]; rfl
      . refine Exists.intro Smid (Exists.intro q1 (Exists.intro q2 (And.intro hmid ?_)))
        right; right; right; rw [hS1, h2]; rfl
    | inr hf =>
      cases hf with | _ pre' hrest =>
      cases hback pre' S post hrest with | _ Smid hm =>
      cases hm with | _ q1 hm => cases hm with | _ q2 hm =>
      cases hm with | _ hmid hor =>
      rcases hor with h1 | h2
      . refine Exists.intro Smid (Exists.intro q1 (Exists.intro q2 (And.intro hmid ?_)))
        left; exact h1
      . refine Exists.intro Smid (Exists.intro q1 (Exists.intro q2 (And.intro hmid ?_)))
        right; right; left; exact h2

private theorem slice_width_one_split_aux (pref : List Bool) (T : BinTree) :
    forall pre S post, traversalAux pref T = pre ++ S ++ post ->
      edgeSetWidth (S.map Prod.fst).toFinset <= 1 ->
      Exists (fun S1 => Exists (fun S2 =>
        S = S1 ++ S2 /\
        (S1.map (fun p => p.1.length)).Pairwise (fun a b => a < b) /\
        (S2.map (fun p => p.1.length)).Pairwise (fun a b => b < a))) := by
  have hwrap : forall (e : List Bool) (sub : BinTree)
      (ih : forall pre S post, traversalAux e sub = pre ++ S ++ post ->
        edgeSetWidth (S.map Prod.fst).toFinset <= 1 ->
        Exists (fun S1 => Exists (fun S2 =>
          S = S1 ++ S2 /\
          (S1.map (fun p => p.1.length)).Pairwise (fun a b => a < b) /\
          (S2.map (fun p => p.1.length)).Pairwise (fun a b => b < a))))
      (pre S post : List (Prod (List Bool) Bool)),
      [(e, false)] ++ traversalAux e sub ++ [(e, true)] = pre ++ S ++ post ->
      edgeSetWidth (S.map Prod.fst).toFinset <= 1 ->
      Exists (fun S1 => Exists (fun S2 =>
        S = S1 ++ S2 /\
        (S1.map (fun p => p.1.length)).Pairwise (fun a b => a < b) /\
        (S2.map (fun p => p.1.length)).Pairwise (fun a b => b < a))) := by
    intro e sub ih pre S post heq hwd
    cases contiguous_slice_in_wrap heq with
    | inl hS0 =>
      subst hS0
      exact Exists.intro [] (Exists.intro [] (And.intro rfl (And.intro List.Pairwise.nil List.Pairwise.nil)))
    | inr hm =>
      cases hm with | _ Smid hm => cases hm with | _ p1 hm =>
      cases hm with | _ p2 hm => cases hm with | _ hmid hcase =>
      have hsub : (Smid.map Prod.fst).toFinset <= (S.map Prod.fst).toFinset := by
        intro x hx
        simp only [List.mem_toFinset, List.mem_map] at hx
        simp only [List.mem_toFinset, List.mem_map]
        cases hx with | _ q _hm0 => cases _hm0 with | _ hq _hrfl2 =>
        subst _hrfl2
        rcases hcase with h1 | h2 | h3 | h4
        . rw [h1]; exact Exists.intro q (And.intro hq rfl)
        . rw [h2]; exact Exists.intro q (And.intro (List.mem_append_right _ hq) rfl)
        . rw [h3]; exact Exists.intro q (And.intro (List.mem_append_left _ hq) rfl)
        . rw [h4]
          exact Exists.intro q (And.intro (List.mem_append_left _ (List.mem_append_right _ hq)) rfl)
      cases ih p1 Smid p2 hmid (le_trans (edgeSetWidth_mono hsub) hwd) with | _ S1 _hm0 =>
      cases _hm0 with | _ S2 _hm1 => cases _hm1 with | _ hSmid _hm2 => cases _hm2 with | _ hp1 hp2 =>
      have hgtSmid : forall p, Membership.mem Smid p -> e.length < p.1.length := by
        intro p hp
        refine traversalAux_length_gt e sub p ?_
        rw [hmid]
        exact List.mem_append_left _ (List.mem_append_right _ hp)
      have hgt1 : forall x, Membership.mem (S1.map (fun p => p.1.length)) x -> e.length < x := by
        intro x hx
        cases List.mem_map.mp hx with | _ p _hm0 => cases _hm0 with | _ hp _hrfl2 =>
        subst _hrfl2
        exact hgtSmid p (by rw [hSmid]; exact List.mem_append_left _ hp)
      have hgt2 : forall x, Membership.mem (S2.map (fun p => p.1.length)) x -> e.length < x := by
        intro x hx
        cases List.mem_map.mp hx with | _ p _hm0 => cases _hm0 with | _ hp _hrfl2 =>
        subst _hrfl2
        exact hgtSmid p (by rw [hSmid]; exact List.mem_append_right _ hp)
      rcases hcase with h1 | h2 | h3 | h4
      . exact Exists.intro S1 (Exists.intro S2 (And.intro (h1.trans hSmid) (And.intro hp1 hp2)))
      . refine Exists.intro ((e, false) :: S1) (Exists.intro S2 (And.intro ?_ (And.intro ?_ hp2)))
        . rw [h2, hSmid]; rfl
        . rw [List.map_cons, List.pairwise_cons]; exact And.intro hgt1 hp1
      . refine Exists.intro S1 (Exists.intro (S2 ++ [(e, true)]) (And.intro ?_ (And.intro hp1 ?_)))
        . rw [h3, hSmid, List.append_assoc]
        . rw [List.map_append, List.pairwise_append]
          refine And.intro hp2 (And.intro (List.pairwise_singleton _ _) ?_)
          intro x hx y hy; simp at hy; rw [hy]; exact hgt2 x hx
      . refine Exists.intro ((e, false) :: S1) (Exists.intro (S2 ++ [(e, true)])
          (And.intro ?_ (And.intro ?_ ?_)))
        . rw [h4, hSmid]; simp [List.append_assoc]
        . rw [List.map_cons, List.pairwise_cons]; exact And.intro hgt1 hp1
        . rw [List.map_append, List.pairwise_append]
          refine And.intro hp2 (And.intro (List.pairwise_singleton _ _) ?_)
          intro x hx y hy; simp at hy; rw [hy]; exact hgt2 x hx
  induction T generalizing pref with
  | leaf =>
    intro pre S post heq _
    have h0 : S = [] := by
      have hl := congrArg List.length heq
      simp [traversalAux] at hl
      have hSlen : S.length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero hSlen
    subst h0
    exact Exists.intro [] (Exists.intro [] (And.intro rfl (And.intro List.Pairwise.nil List.Pairwise.nil)))
  | one c ih =>
    intro pre S post heq hwd
    exact hwrap (pref ++ [false]) c (ih (pref ++ [false])) pre S post heq hwd
  | two l r ihl ihr =>
    intro pre S post heq hwd
    let eL := pref ++ [false]
    let eR := pref ++ [true]
    let xsL := [(eL, false)] ++ traversalAux eL l ++ [(eL, true)]
    let xsR := [(eR, false)] ++ traversalAux eR r ++ [(eR, true)]
    have hT : xsL ++ xsR = pre ++ S ++ post := by
      simpa [traversalAux, xsL, xsR, eL, eR, List.append_assoc] using heq
    by_cases hL : pre.length + S.length <= xsL.length
    . have htake : xsL = pre ++ S ++ (xsL.drop (pre.length + S.length)) := by
        have h1 := congrArg (List.take xsL.length) hT
        rw [List.take_left] at h1
        rw [List.append_assoc] at h1
        have h2 : (pre ++ (S ++ post)).take xsL.length =
            pre ++ S ++ post.take (xsL.length - (pre.length + S.length)) := by
          rw [<- List.append_assoc, List.take_append,
            List.take_of_length_le (by simp; omega)]
          simp only [List.length_append]
        rw [h2] at h1
        have hdrop : xsL.drop (pre.length + S.length) =
            post.take (xsL.length - (pre.length + S.length)) := by
          conv_lhs => rw [h1]
          rw [List.drop_append_of_le_length (by simp)]
          simp
        rw [hdrop]; exact h1
      exact hwrap eL l (ihl eL) pre S _ htake hwd
    . by_cases hR : xsL.length <= pre.length
      . have hdrop : xsR = (pre.drop xsL.length) ++ S ++ post := by
          have h1 := congrArg (List.drop xsL.length) hT
          rw [List.drop_left] at h1
          rw [List.append_assoc, List.drop_append_of_le_length hR] at h1
          simpa [List.append_assoc] using h1
        exact hwrap eR r (ihr eR) _ S post hdrop hwd
      . exfalso
        have hlt1 : pre.length < xsL.length := by omega
        have hlt2 : xsL.length < pre.length + S.length := by omega
        have hxsLpos : 0 < xsL.length := by omega
        have hmemL : Membership.mem S (eL, true) := by
          have hg1 : (xsL ++ xsR)[xsL.length - 1]? = some (eL, true) := by
            rw [List.getElem?_append_left (by omega)]
            have hlast : xsL = ([(eL, false)] ++ traversalAux eL l) ++ [(eL, true)] := rfl
            conv_lhs => rw [hlast]
            rw [List.getElem?_append_right (by simp)]
            have hz : xsL.length - 1 - ([(eL, false)] ++ traversalAux eL l).length = 0 := by
              simp [xsL]
            rw [hz]; rfl
          rw [hT, List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega)] at hg1
          exact List.mem_of_getElem? hg1
        have hmemR : Membership.mem S (eR, false) := by
          have hg2 : (xsL ++ xsR)[xsL.length]? = some (eR, false) := by
            rw [List.getElem?_append_right le_rfl, Nat.sub_self]
            rfl
          rw [hT, List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega)] at hg2
          exact List.mem_of_getElem? hg2
        have hinL : Membership.mem
            ((S.map Prod.fst).toFinset.filter fun e => e.length == pref.length + 1) eL := by
          rw [Finset.mem_filter, List.mem_toFinset]
          exact And.intro (List.mem_map.mpr (Exists.intro (eL, true) (And.intro hmemL rfl)))
            (by simp [eL])
        have hinR : Membership.mem
            ((S.map Prod.fst).toFinset.filter fun e => e.length == pref.length + 1) eR := by
          rw [Finset.mem_filter, List.mem_toFinset]
          exact And.intro (List.mem_map.mpr (Exists.intro (eR, false) (And.intro hmemR rfl)))
            (by simp [eR])
        have hne : Ne eL eR := by
          intro he
          have := List.append_cancel_left he
          simp at this
        have hpairSub : ({eL, eR} : Finset (List Bool)) <=
            (S.map Prod.fst).toFinset.filter (fun e => e.length == pref.length + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          . exact hinL
          . exact hinR
        have hcard2 : 2 <= ((S.map Prod.fst).toFinset.filter
            fun e => e.length == pref.length + 1).card := by
          have hc := Finset.card_le_card hpairSub
          rw [Finset.card_pair hne] at hc
          exact hc
        have hle1 := le_trans (card_depth_le_edgeSetWidth (pref.length + 1)) hwd
        omega

private theorem nodup_depths_slice_len_le {T : BinTree} (d : TreeDeriv T)
    {pre Sk post : List (Prod (List Bool) Bool)}
    (hsplit : traversal T = pre ++ Sk ++ post)
    (hnod : (Sk.map (fun p => p.1.length)).Nodup) :
    (Sk.filterMap d.val).length <= 2 * maxHeight (derivWord T d) := by
  let W := derivWord T d
  let p := treeDerivToRepairing T d
  let a := (pre.filterMap d.val).length
  let b := a + (Sk.filterMap d.val).length
  have hb_le : b <= W.length := by
    have hWlen : W.length = (pre.filterMap d.val).length + (Sk.filterMap d.val).length +
        (post.filterMap d.val).length := by
      simp [W, derivWord, hsplit, List.filterMap_append, List.length_append, Nat.add_assoc]
    omega
  have ha_le : a <= W.length := by omega
  let tagged := derivTaggedAux 0 (traversal T) d.val
  have htagged_split : tagged =
      derivTaggedAux 0 pre d.val ++ derivTaggedAux a Sk d.val ++ derivTaggedAux b post d.val := by
    dsimp only [tagged]
    rw [hsplit, derivTaggedAux_append, derivTaggedAux_append]
    simp only [Nat.zero_add, List.filterMap_append, List.length_append, a, b]
  have hnod_depth_Sk : ((derivTaggedAux a Sk d.val).map (fun q => q.2.1)).Nodup := by
    have hsub : forall (a0 : Nat) (xs : List (Prod (List Bool) Bool)),
        List.Sublist ((derivTaggedAux a0 xs d.val).map (fun q => q.2.1))
          (xs.map (fun p => p.1.length)) := by
      intro a0 xs
      induction xs generalizing a0 with
      | nil => simp [derivTaggedAux]
      | cons hd tl ih =>
        simp only [derivTaggedAux, List.map_cons]
        cases d.val hd with
        | none => exact List.Sublist.cons _ (ih a0)
        | some _ => exact List.Sublist.cons_cons _ (ih (a0 + 1))
    exact hnod.sublist (hsub a Sk)
  have hmem_Sk : forall q : Prod Nat (Prod Nat Bool), Membership.mem tagged q ->
      a <= q.1 -> q.1 < b -> Membership.mem (derivTaggedAux a Sk d.val) q := by
    intro q hq hqa hqb
    rw [htagged_split, List.mem_append, List.mem_append] at hq
    rcases hq with (hpre | hsk) | hpost
    . have hbd := derivTaggedAux_getElem? 0 pre d.val hpre
      omega
    . exact hsk
    . have hbd := derivTaggedAux_getElem? b post d.val hpost
      omega
  have hno_internal : forall pr : Prod Nat Nat, Membership.mem p.pairs pr ->
      Not (a <= pr.1 /\ pr.1 < b /\ a <= pr.2 /\ pr.2 < b) := by
    intro pr hpr hbox
    cases hbox with | _ h1a hm => cases hm with | _ h1b hm => cases hm with | _ h2a h2b =>
    cases List.mem_flatMap.mp hpr with | _ t _hm0 => cases _hm0 with | _ _ hpt =>
    cases mem_extractPairAt hpt with | _ d1 _hm0 => cases _hm0 with | _ d2 _hm1 => cases _hm1 with | _ hq1 _hm2 =>
    cases _hm2 with | _ hq2 _hm3 => cases _hm3 with | _ _hrfl4 _hm4 => cases _hm4 with | _ hd2 _ =>
    subst _hrfl4
    have hv := p.pairs_valid pr hpr
    have hm1 : Membership.mem (derivTaggedAux a Sk d.val) (pr.1, d1, true) := hmem_Sk _ hq1 h1a h1b
    have hm2 : Membership.mem (derivTaggedAux a Sk d.val) (pr.2, d2, false) := hmem_Sk _ hq2 h2a h2b
    have hne : Ne (pr.1, d1, true) (pr.2, d2, false) := by
      intro heq; injection heq with h1 _; omega
    have hinj : forall (xs : List (Prod Nat (Prod Nat Bool)))
        (x y : Prod Nat (Prod Nat Bool)),
        (xs.map (fun q => q.2.1)).Nodup -> Membership.mem xs x -> Membership.mem xs y ->
        x.2.1 = y.2.1 -> x = y := by
      intro xs
      induction xs with
      | nil => intro _ _ _ hx; cases hx
      | cons hd tl ih =>
        intro x y hnd hx hy heq
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hx with rfl | hxt
        . rcases List.mem_cons.mp hy with rfl | hyt
          . rfl
          . exact False.elim (hnd.1 (List.mem_map.mpr (Exists.intro y (And.intro hyt heq.symm))))
        . rcases List.mem_cons.mp hy with rfl | hyt
          . exact False.elim (hnd.1 (List.mem_map.mpr (Exists.intro x (And.intro hxt heq))))
          . exact ih x y hnd.2 hxt hyt heq
    exact hne (hinj _ _ _ hnod_depth_Sk hm1 hm2 hd2.symm)
  let Lset := ((p.pairs.filter fun pr => decide (pr.1 < b /\ b <= pr.2)).map Prod.fst).toFinset
  let Rset := ((p.pairs.filter fun pr => decide (pr.1 < a /\ a <= pr.2)).map Prod.snd).toFinset
  have hcovIco : Finset.Ico a b <= Union.union Lset Rset := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    have hxlt : x < (derivWord T d).length := by change x < W.length; omega
    have hcov := p.pairs_cover x hxlt
    cases List.mem_flatMap.mp hcov with | _ pr _hm0 => cases _hm0 with | _ hpr hxpr =>
    have hv := p.pairs_valid pr hpr
    have hni := hno_internal pr hpr
    rw [Finset.mem_union]
    rcases List.mem_cons.mp hxpr with rfl | h2
    . left
      simp only [Lset, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine Exists.intro pr (And.intro (And.intro hpr (And.intro hx.2 ?_)) rfl)
      by_cases h2lt : pr.2 < b
      . exact False.elim (hni (And.intro hx.1 (And.intro hx.2 (And.intro (by omega) h2lt))))
      . omega
    . have hx2 : x = pr.2 := by simpa using h2
      subst hx2
      right
      simp only [Rset, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine Exists.intro pr (And.intro (And.intro hpr (And.intro ?_ hx.1)) rfl)
      by_cases h1ge : a <= pr.1
      . exact False.elim (hni (And.intro h1ge (And.intro (by omega) (And.intro hx.1 hx.2))))
      . omega
  have hcard : (Finset.Ico a b).card <= Lset.card + Rset.card :=
    le_trans (Finset.card_le_card hcovIco) (Finset.card_union_le Lset Rset)
  have hLle : Lset.card <= (p.pairs.countP fun pr => decide (pr.1 < b /\ b <= pr.2)) := by
    rw [List.countP_eq_length_filter]
    refine le_trans (List.toFinset_card_le _) ?_
    simp
  have hRle : Rset.card <= (p.pairs.countP fun pr => decide (pr.1 < a /\ a <= pr.2)) := by
    rw [List.countP_eq_length_filter]
    refine le_trans (List.toFinset_card_le _) ?_
    simp
  rw [repairing_crossings_eq_height p hb_le] at hLle
  rw [repairing_crossings_eq_height p ha_le] at hRle
  have hhb := height_le_maxHeight W hb_le
  have hha := height_le_maxHeight W ha_le
  have hba : b - a = (Sk.filterMap d.val).length := by dsimp only [b]; omega
  rw [Nat.card_Ico, hba] at hcard
  have hLle' : Lset.card <= maxHeight (derivWord T d) := le_trans hLle hhb
  have hRle' : Rset.card <= maxHeight (derivWord T d) := le_trans hRle hha
  omega

/-- `Lemma 2` (`base-length` of Chistikov & Vyalyi 2020): every word `W` satisfies
`maxFactorWidthLen W 1 <= 4 * maxHeight W`. -/
theorem lemma2_width_one_len_le (W : List Bool) :
    maxFactorWidthLen W 1 <= 4 * maxHeight W := by
  refine maxFactorWidthLen_le_of_forall (fun T d i j hdw hij hj hwd => ?_)
  have hdecomp : traversal T =
      (traversal T).take i ++ sliceList T i j ++ (traversal T).drop j := by
    unfold sliceList
    have h1 := List.take_append_drop i (traversal T)
    have h2 := List.take_append_drop (j - i) ((traversal T).drop i)
    rw [List.drop_drop, show i + (j - i) = j by omega] at h2
    rw [List.append_assoc, h2, h1]
  cases slice_width_one_split_aux [] T _ (sliceList T i j) _ hdecomp hwd with | _ S1 _hm0 =>
  cases _hm0 with | _ S2 _hm1 => cases _hm1 with | _ hS _hm2 => cases _hm2 with | _ hp1 hp2 =>
  have hnod1 : (S1.map (fun p => p.1.length)).Nodup :=
    hp1.imp (fun h => Nat.ne_of_lt h)
  have hnod2 : (S2.map (fun p => p.1.length)).Nodup :=
    hp2.imp (fun h => Nat.ne_of_gt h)
  have hlen1 : (S1.filterMap d.val).length <= 2 * maxHeight W := by
    rw [<- hdw]
    refine nodup_depths_slice_len_le d (pre := (traversal T).take i)
      (post := S2 ++ (traversal T).drop j) ?_ hnod1
    rw [hS] at hdecomp
    simpa [List.append_assoc] using hdecomp
  have hlen2 : (S2.filterMap d.val).length <= 2 * maxHeight W := by
    rw [<- hdw]
    refine nodup_depths_slice_len_le d (pre := (traversal T).take i ++ S1)
      (post := (traversal T).drop j) ?_ hnod2
    rw [hS] at hdecomp
    simpa [List.append_assoc] using hdecomp
  have hsw : (sliceWord T d i j).length =
      (S1.filterMap d.val).length + (S2.filterMap d.val).length := by
    simp [sliceWord, hS, List.filterMap_append, List.length_append]
  omega

end PNP.ChistikovV19TreeDerivCore
