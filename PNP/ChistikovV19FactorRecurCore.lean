/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ChistikovV19TreeDerivCore

/-!
# Factor Recurrence Core for Tree-Derivation Width (Lemmas 4-6)

This module (`M2a`) builds the core factor-balance and ancestor-trunk machinery for the inductive
factor-length recurrence on `maxFactorWidthLen W k` (`L(W, k)`) in Dmitry Chistikov and Mikhail
Vyalyi, *"Re-pairing brackets"* (*35th ACM/IEEE LICS 2020*, pp. 312-326,
`doi:10.1145/3373718.3394752`; full 54-page proof version `arXiv:1904.08402v1`), with zero direct
Mathlib imports on top of `PNP.ChistikovV19TreeDerivCore`:

1. **Traversal Continuity, Discrete IVT, and Mirror Symmetry (`Section 1`):**
   - Adjacent-step depth continuity (`traversal_adjacent_step`), discrete intermediate value
     property on traversal intervals (`traversal_ivt`), and sign-inverting tree reflection
     (`mirrorTree`, `mirrorDeriv`, `derivWord_mirrorDeriv`, `edgeSetWidth_mirror`,
     `maxFactorWidthLen_flipRev`).
2. **Factor Balance Functions (`phi`, `psi`) and `Lemma 4` (`raise2left`) (`Section 2`):**
   - Pure-`Nat` `maxMinusRun`, `minMinusRun` (`phi`), and `minRiseDist` (`psi`) with unconditional
     monotonicity, plus `Lemma 4` (`lemma4_raise2left`) via maximal contiguous depth-band runs.
3. **Ancestor-Trunk Decomposition and Repaired `Lemma 5` / `Lemma 6` (`Section 3`):**
   - Prefix-ancestor traversal bracketing (`traversal_ancestor_bracket`), long-branch width
     accounting, and repaired overlap-distance bounds (`lemma5_overlap_dist_le`,
     `lemma6_overlap_factor_dist_le`) handling the trunk prefix and final trunk tail uniformly.
-/

set_option autoImplicit false

namespace PNP.ChistikovV19FactorRecurCore

open PNP.ChistikovV19RepairingCore
open PNP.ChistikovV19TreeDerivCore

/-! ## Section 1: Traversal Continuity, Discrete IVT, and Mirror Symmetry -/

private theorem foldl_max_le' {alpha : Type} {f : alpha -> Nat} {xs : List alpha} {acc B : Nat}
    (hacc : acc <= B) (hxs : forall x, Membership.mem xs x -> f x <= B) :
    xs.foldl (fun a x => max a (f x)) acc <= B := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    exact ih (max_le hacc (hxs x List.mem_cons_self))
      (fun y hy => hxs y (List.mem_cons_of_mem x hy))

private theorem foldl_max_ge_init' {alpha : Type} (f : alpha -> Nat) (xs : List alpha) (acc : Nat) :
    acc <= xs.foldl (fun a x => max a (f x)) acc := by
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact le_trans (le_max_left acc (f x)) (ih (max acc (f x)))

private theorem foldl_max_mem' {alpha : Type} {f : alpha -> Nat} {xs : List alpha} {x : alpha}
    {acc : Nat} (hx : Membership.mem xs x) :
    f x <= xs.foldl (fun a y => max a (f y)) acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    . exact le_trans (le_max_right acc (f x)) (foldl_max_ge_init' f ys (max acc (f x)))
    . exact ih hys

private theorem foldl_max_eq_mem' {xs : List Nat} (hne : Ne xs []) :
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

private theorem traversalAux_head_last (pref : List Bool) (T : BinTree) :
    (forall p rest, traversalAux pref T = p :: rest ->
      p.1.length = pref.length + 1 /\ p.2 = false) /\
    (forall init p, traversalAux pref T = init ++ [p] ->
      p.1.length = pref.length + 1 /\ p.2 = true) := by
  cases T with
  | leaf =>
    refine And.intro (fun p rest h => by simp [traversalAux] at h)
      (fun init p h => by simp [traversalAux] at h)
  | one c =>
    refine And.intro ?_ ?_
    . intro p rest h
      simp only [traversalAux, List.cons_append, List.nil_append, List.cons.injEq] at h
      rw [<- h.1]; simp
    . intro init p h
      simp only [traversalAux] at h
      have hlast := List.append_inj_right' h rfl
      injection hlast with hp
      rw [<- hp]; simp
  | two l r =>
    refine And.intro ?_ ?_
    . intro p rest h
      simp only [traversalAux, List.cons_append, List.nil_append, List.cons.injEq] at h
      rw [<- h.1]; simp
    . intro init p h
      simp only [traversalAux] at h
      have hlast := List.append_inj_right' h rfl
      injection hlast with hp
      rw [<- hp]; simp

private theorem adj_in_append {alpha : Type} {xs ys : List alpha} {a b : alpha} {i : Nat}
    (h1 : (xs ++ ys)[i]? = some a) (h2 : (xs ++ ys)[i + 1]? = some b) :
    (xs[i]? = some a /\ xs[i + 1]? = some b) \/
    (i + 1 = xs.length /\ xs[i]? = some a /\ ys[0]? = some b) \/
    (xs.length <= i /\ ys[i - xs.length]? = some a /\ ys[i - xs.length + 1]? = some b) := by
  by_cases hi : i + 1 < xs.length
  . left
    rw [List.getElem?_append_left (by omega)] at h1
    rw [List.getElem?_append_left hi] at h2
    exact And.intro h1 h2
  . by_cases heq : i + 1 = xs.length
    . right; left
      rw [List.getElem?_append_left (by omega)] at h1
      rw [List.getElem?_append_right (by omega), show i + 1 - xs.length = 0 by omega] at h2
      exact And.intro heq (And.intro h1 h2)
    . right; right
      have hge : xs.length <= i := by omega
      rw [List.getElem?_append_right hge] at h1
      rw [List.getElem?_append_right (by omega),
        show i + 1 - xs.length = i - xs.length + 1 by omega] at h2
      exact And.intro hge (And.intro h1 h2)

private theorem getElem?_zero_eq_cons {alpha : Type} {xs : List alpha} {a : alpha}
    (h : xs[0]? = some a) : Exists (fun rest => xs = a :: rest) := by
  cases xs with
  | nil => simp at h
  | cons x rest =>
    simp at h
    exact Exists.intro rest (by rw [h])

private theorem getElem?_last_eq_append {alpha : Type} {xs : List alpha} {a : alpha} {i : Nat}
    (hlen : i + 1 = xs.length) (h : xs[i]? = some a) :
    Exists (fun init => xs = init ++ [a]) := by
  refine Exists.intro (xs.take i) ?_
  have hlt : i < xs.length := by omega
  have h1 : xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
  have hdrop : xs.drop i = [a] := by
    have hlenD : (xs.drop i).length = 1 := by simp; omega
    cases hd : xs.drop i with
    | nil => rw [hd] at hlenD; simp at hlenD
    | cons x rest =>
      rw [hd] at hlenD
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hlenD
      subst hrest
      have hx : xs[i]? = some x := by
        have h0 : (xs.drop i)[0]? = xs[i]? := by simp
        rw [hd] at h0
        simpa using h0.symm
      rw [hx] at h
      injection h with hxa
      rw [hxa]
  rw [hdrop] at h1
  exact h1

private theorem traversalAux_adjacent_step_one (pref : List Bool) (bit : Bool) (sub : BinTree)
    (ihsub : forall i a b, (traversalAux (pref ++ [bit]) sub)[i]? = some a ->
      (traversalAux (pref ++ [bit]) sub)[i + 1]? = some b ->
      (a.1.length = b.1.length) \/
      (a.1.length + 1 = b.1.length /\ a.2 = false) \/
      (b.1.length + 1 = a.1.length /\ a.2 = true /\ b.2 = true))
    (j : Nat) (x y : Prod (List Bool) Bool)
    (hx : ([(pref ++ [bit], false)] ++ traversalAux (pref ++ [bit]) sub ++
      [(pref ++ [bit], true)])[j]? = some x)
    (hy : ([(pref ++ [bit], false)] ++ traversalAux (pref ++ [bit]) sub ++
      [(pref ++ [bit], true)])[j + 1]? = some y) :
    (x.1.length = y.1.length) \/
    (x.1.length + 1 = y.1.length /\ x.2 = false) \/
    (y.1.length + 1 = x.1.length /\ x.2 = true /\ y.2 = true) := by
  cases adj_in_append hx hy with
  | inl ha =>
    cases ha with | _ ha1 ha2 =>
    cases adj_in_append ha1 ha2 with
    | inl hb =>
      cases hb with | _ h1' h2' =>
      cases j with
      | zero => simp at h2'
      | succ _ => simp at h1'
    | inr hb =>
      cases hb with
      | inl hc =>
        cases hc with | _ hlen' h12 =>
        cases h12 with | _ h1' h2' =>
        have hj0 : j = 0 := by simp at hlen'; omega
        subst hj0
        simp at h1'; rw [<- h1']
        cases getElem?_zero_eq_cons h2' with | _ rest hrest =>
        have hhd := (traversalAux_head_last (pref ++ [bit]) sub).1 y rest hrest
        right; left
        refine And.intro ?_ rfl
        simp only [List.length_append, List.length_singleton] at hhd
        simp only [List.length_append, List.length_singleton]; omega
      | inr hc =>
        cases hc with | _ _ h12 =>
        cases h12 with | _ h1' h2' =>
        exact ihsub _ x y h1' h2'
  | inr ha =>
    cases ha with
    | inl hb =>
      cases hb with | _ hlen h12 =>
      cases h12 with | _ ha1 hb0 =>
      simp at hb0; rw [<- hb0]
      cases getElem?_last_eq_append hlen ha1 with | _ init hinit =>
      cases hc : traversalAux (pref ++ [bit]) sub with
      | nil =>
        rw [hc, List.append_nil] at hinit
        have heq : x = (pref ++ [bit], false) := by
          cases init with
          | nil => simpa using hinit.symm
          | cons _ _ =>
            have hlen1 := congrArg List.length hinit
            simp at hlen1
        rw [heq]; left; rfl
      | cons u us =>
        have hlast : Exists (fun init' => traversalAux (pref ++ [bit]) sub = init' ++ [x]) := by
          cases init with
          | nil =>
            rw [hc] at hinit
            have hlen1 := congrArg List.length hinit
            simp at hlen1
          | cons v vs =>
            rw [List.cons_append, List.nil_append, List.cons_append, List.cons.injEq] at hinit
            exact Exists.intro vs hinit.2
        cases hlast with | _ init' hinit' =>
        have hlt := (traversalAux_head_last (pref ++ [bit]) sub).2 init' x hinit'
        right; right
        refine And.intro ?_ (And.intro hlt.2 rfl)
        simp only [List.length_append, List.length_singleton] at hlt
        simp only [List.length_append, List.length_singleton]; omega
    | inr hb =>
      cases hb with | _ _ h12 =>
      cases h12 with | _ _ ha2 =>
      have h1 := List.getElem?_eq_some_iff.mp ha2
      simp at h1

/-- Adjacent-step continuity in `traversalAux pref T`: consecutive visits differ in depth by at
most `1`, descending only from a left visit (`false`) and ascending only from a right visit
(`true`). -/
theorem traversalAux_adjacent_step (pref : List Bool) (T : BinTree) :
    forall i a b, (traversalAux pref T)[i]? = some a ->
      (traversalAux pref T)[i + 1]? = some b ->
      (a.1.length = b.1.length) \/
      (a.1.length + 1 = b.1.length /\ a.2 = false) \/
      (b.1.length + 1 = a.1.length /\ a.2 = true /\ b.2 = true) := by
  induction T generalizing pref with
  | leaf =>
    intro i a b h1 _
    simp [traversalAux] at h1
  | one c ih =>
    intro i a b h1 h2
    exact traversalAux_adjacent_step_one pref false c (ih (pref ++ [false])) i a b h1 h2
  | two l r ihl ihr =>
    intro i a b h1 h2
    let xsL := [(pref ++ [false], false)] ++ traversalAux (pref ++ [false]) l ++
      [(pref ++ [false], true)]
    let xsR := [(pref ++ [true], false)] ++ traversalAux (pref ++ [true]) r ++
      [(pref ++ [true], true)]
    have hTrav : traversalAux pref (.two l r) = xsL ++ xsR := by
      simp [traversalAux, xsL, xsR, List.append_assoc]
    rw [hTrav] at h1 h2
    cases adj_in_append h1 h2 with
    | inl ha =>
      cases ha with | _ ha1 ha2 =>
      exact traversalAux_adjacent_step_one pref false l (ihl (pref ++ [false])) i a b ha1 ha2
    | inr ha =>
      cases ha with
      | inl hb =>
        cases hb with | _ hlen h12 =>
        cases h12 with | _ ha1 hb0 =>
        have haEq : a = (pref ++ [false], true) := by
          cases getElem?_last_eq_append hlen ha1 with | _ init hinit =>
          have hlast := List.append_inj_right' hinit rfl
          injection hlast with ha'
          exact ha'.symm
        have hbEq : b = (pref ++ [true], false) := by
          simp [xsR] at hb0
          exact hb0.symm
        rw [haEq, hbEq]; left; simp
      | inr hb =>
        cases hb with | _ _ h12 =>
        cases h12 with | _ ha1 ha2 =>
        exact traversalAux_adjacent_step_one pref true r (ihr (pref ++ [true])) _ a b ha1 ha2

/-- Adjacent-step continuity in `traversal T`. -/
theorem traversal_adjacent_step (T : BinTree) {i : Nat} {a b : Prod (List Bool) Bool}
    (h1 : (traversal T)[i]? = some a) (h2 : (traversal T)[i + 1]? = some b) :
    (a.1.length = b.1.length) \/
    (a.1.length + 1 = b.1.length /\ a.2 = false) \/
    (b.1.length + 1 = a.1.length /\ a.2 = true /\ b.2 = true) :=
  traversalAux_adjacent_step [] T i a b h1 h2

/-- Discrete intermediate value theorem for edge depths along a contiguous traversal interval. -/
theorem traversal_ivt (T : BinTree) {u v t : Nat} (huv : u <= v) (hv : v < (traversal T).length)
    (ht : ((traversal T)[u].1.length <= t /\ t <= (traversal T)[v].1.length) \/
          ((traversal T)[v].1.length <= t /\ t <= (traversal T)[u].1.length)) :
    Exists (fun w : Nat => u <= w /\ w <= v /\
      Exists (fun hw : w < (traversal T).length => (traversal T)[w].1.length = t)) := by
  have haux : forall d : Nat, forall u0 : Nat, u0 + d = v ->
      (forall hu0 : u0 < (traversal T).length,
        (((traversal T)[u0]'hu0).1.length <= t /\ t <= ((traversal T)[v]'hv).1.length) \/
        (((traversal T)[v]'hv).1.length <= t /\ t <= ((traversal T)[u0]'hu0).1.length)) ->
      Exists (fun w : Nat => u0 <= w /\ w <= v /\
        Exists (fun hw : w < (traversal T).length => (traversal T)[w].1.length = t)) := by
    intro d
    induction d with
    | zero =>
      intro u0 hu htu
      have huv' : u0 = v := by omega
      subst huv'
      have htu' := htu hv
      refine Exists.intro u0 (And.intro le_rfl (And.intro le_rfl (Exists.intro hv ?_)))
      cases htu' with
      | inl h => omega
      | inr h => omega
    | succ d' ih =>
      intro u0 hu htu
      have hu0 : u0 < (traversal T).length := by omega
      have hu1 : u0 + 1 < (traversal T).length := by omega
      have htu' := htu hu0
      by_cases heq : ((traversal T)[u0]'hu0).1.length = t
      . exact Exists.intro u0 (And.intro le_rfl (And.intro (by omega) (Exists.intro hu0 heq)))
      . have hstep := traversal_adjacent_step T
          (a := (traversal T)[u0]'hu0)
          (b := (traversal T)[u0 + 1]'hu1)
          (List.getElem?_eq_getElem hu0)
          (List.getElem?_eq_getElem hu1)
        have htu1 : forall hu1' : u0 + 1 < (traversal T).length,
            (((traversal T)[u0 + 1]'hu1').1.length <= t /\
              t <= ((traversal T)[v]'hv).1.length) \/
            (((traversal T)[v]'hv).1.length <= t /\
              t <= ((traversal T)[u0 + 1]'hu1').1.length) := by
          intro _
          cases htu' with
          | inl h =>
            left
            rcases hstep with hs | hs | hs <;> omega
          | inr h =>
            right
            rcases hstep with hs | hs | hs <;> omega
        cases ih (u0 + 1) (by omega) htu1 with | _ w hw =>
        cases hw with | _ h1 h2 =>
        cases h2 with | _ h2' h3 =>
        exact Exists.intro w (And.intro (by omega) (And.intro h2' h3))
  exact haux (v - u) u (by omega) (fun _ => ht)

/-- Left-right mirror reflection of an ordered rooted binary tree. -/
def mirrorTree : BinTree -> BinTree
  | .leaf => .leaf
  | .one c => .one (mirrorTree c)
  | .two l r => .two (mirrorTree r) (mirrorTree l)

/-- Maps an edge path relative to `T` to its mirror path in `mirrorTree T`. -/
def mirrorPath : BinTree -> List Bool -> List Bool
  | .leaf, e => e
  | .one c, b :: rest => b :: mirrorPath c rest
  | .one _, [] => []
  | .two l _, false :: rest => true :: mirrorPath l rest
  | .two _ r, true :: rest => false :: mirrorPath r rest
  | .two _ _, [] => []

private theorem mirrorPath_nil (T : BinTree) : mirrorPath T [] = [] := by
  cases T <;> rfl

/-- `mirrorTree` is an involution. -/
theorem mirrorTree_invol (T : BinTree) : mirrorTree (mirrorTree T) = T := by
  induction T with
  | leaf => rfl
  | one c ih => simp [mirrorTree, ih]
  | two l r ihl ihr => simp [mirrorTree, ihl, ihr]

/-- `mirrorPath` preserves edge length. -/
theorem mirrorPath_length (T : BinTree) (e : List Bool) :
    (mirrorPath T e).length = e.length := by
  induction T generalizing e with
  | leaf => rfl
  | one c ih =>
    cases e with
    | nil => rfl
    | cons b rest => simp [mirrorPath, ih]
  | two l r ihl ihr =>
    cases e with
    | nil => rfl
    | cons b rest =>
      cases b with
      | false => simp [mirrorPath, ihl]
      | true => simp [mirrorPath, ihr]

/-- `mirrorPath` is an involution paired with `mirrorTree`. -/
theorem mirrorPath_invol (T : BinTree) (e : List Bool) :
    mirrorPath (mirrorTree T) (mirrorPath T e) = e := by
  induction T generalizing e with
  | leaf => rfl
  | one c ih =>
    cases e with
    | nil => rfl
    | cons b rest => simp [mirrorTree, mirrorPath, ih]
  | two l r ihl ihr =>
    cases e with
    | nil => rfl
    | cons b rest =>
      cases b with
      | false => simp [mirrorTree, mirrorPath, ihl]
      | true => simp [mirrorTree, mirrorPath, ihr]

private theorem traversalAux_map_prefix (p1 p2 : List Bool) (T : BinTree) :
    traversalAux (p1 ++ p2) T =
      (traversalAux p2 T).map (fun pr => (p1 ++ pr.1, pr.2)) := by
  induction T generalizing p2 with
  | leaf => rfl
  | one c ih =>
    simp only [traversalAux, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rw [ih (p2 ++ [false])]
  | two l r ihl ihr =>
    simp only [traversalAux, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rw [ihl (p2 ++ [false]), ihr (p2 ++ [true])]

/-- The traversal of `mirrorTree T` is the reversal of `traversal T` with mirrored paths and
swapped left/right visit sides. -/
theorem traversal_mirrorTree (T : BinTree) :
    traversal (mirrorTree T) =
      (traversal T).reverse.map (fun pr => (mirrorPath T pr.1, !pr.2)) := by
  induction T with
  | leaf => rfl
  | one c ih =>
    unfold traversal mirrorTree
    simp only [traversalAux, List.nil_append]
    have hL : traversalAux [false] (mirrorTree c) =
        (traversal (mirrorTree c)).map (fun pr => (false :: pr.1, pr.2)) := by
      simpa [traversal] using traversalAux_map_prefix [false] [] (mirrorTree c)
    have hR : traversalAux [false] c =
        (traversal c).map (fun pr => (false :: pr.1, pr.2)) := by
      simpa [traversal] using traversalAux_map_prefix [false] [] c
    rw [hL, hR, ih]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map_append, List.map_cons, List.map_nil, List.map_reverse, List.map_map,
      List.append_assoc, Function.comp_def]
    simp [mirrorPath, mirrorPath_nil]
  | two l r ihl ihr =>
    unfold traversal mirrorTree
    simp only [traversalAux, List.nil_append]
    have hL1 : traversalAux [false] (mirrorTree r) =
        (traversal (mirrorTree r)).map (fun pr => (false :: pr.1, pr.2)) := by
      simpa [traversal] using traversalAux_map_prefix [false] [] (mirrorTree r)
    have hR1 : traversalAux [true] (mirrorTree l) =
        (traversal (mirrorTree l)).map (fun pr => (true :: pr.1, pr.2)) := by
      simpa [traversal] using traversalAux_map_prefix [true] [] (mirrorTree l)
    have hL2 : traversalAux [false] l =
        (traversal l).map (fun pr => (false :: pr.1, pr.2)) := by
      simpa [traversal] using traversalAux_map_prefix [false] [] l
    have hR2 : traversalAux [true] r =
        (traversal r).map (fun pr => (true :: pr.1, pr.2)) := by
      simpa [traversal] using traversalAux_map_prefix [true] [] r
    rw [hL1, hR1, hL2, hR2, ihl, ihr]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map_append, List.map_cons, List.map_nil, List.map_reverse, List.map_map,
      List.append_assoc, Function.comp_def]
    simp [mirrorPath, mirrorPath_nil]

private theorem filterMap_reverse_neg {alpha : Type} (xs : List alpha) (f : alpha -> Option Bool) :
    xs.reverse.filterMap (fun x => (f x).map Bool.not) = flipRev (xs.filterMap f) := by
  induction xs with
  | nil => simp [flipRev]
  | cons x xs ih =>
    simp only [List.reverse_cons, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      ih]
    cases hfx : f x with
    | none => simp
    | some b => simp [flipRev]

/-- Sign-inverting mirror reflection of a `TreeDeriv T` onto `mirrorTree T`. -/
def mirrorDeriv (T : BinTree) (d : TreeDeriv T) : TreeDeriv (mirrorTree T) where
  val := fun pr => (d.val (mirrorPath (mirrorTree T) pr.1, !pr.2)).map Bool.not
  depth_valid := by
    intro t
    rw [traversal_mirrorTree]
    have hfil : ((traversal T).reverse.map (fun pr => (mirrorPath T pr.1, !pr.2))).filter
        (fun p => p.1.length == t) =
        ((traversal T).filter (fun p => p.1.length == t)).reverse.map
          (fun pr => (mirrorPath T pr.1, !pr.2)) := by
      rw [List.filter_map, List.filter_reverse]
      congr 1
      congr 1
      apply List.filter_congr
      intro p _
      simp [mirrorPath_length]
    rw [hfil, List.filterMap_map]
    have hfun : (fun pr : Prod (List Bool) Bool =>
        (d.val (mirrorPath (mirrorTree T) (mirrorPath T pr.1), !(!pr.2))).map Bool.not) =
        (fun pr : Prod (List Bool) Bool => (d.val pr).map Bool.not) := by
      funext pr
      rw [mirrorPath_invol, Bool.not_not]
    rw [show (Function.comp (fun p : Prod (List Bool) Bool =>
        (d.val (mirrorPath (mirrorTree T) p.1, !p.2)).map Bool.not)
        (fun pr => (mirrorPath T pr.1, !pr.2))) =
        (fun pr : Prod (List Bool) Bool => (d.val pr).map Bool.not) from hfun]
    rw [filterMap_reverse_neg]
    rcases d.depth_valid t with h0 | htf
    . left; rw [h0]; rfl
    . right; rw [htf]; rfl

/-- `mirrorDeriv` derives the sign-inverted reversal `flipRev (derivWord T d)`. -/
theorem derivWord_mirrorDeriv (T : BinTree) (d : TreeDeriv T) :
    derivWord (mirrorTree T) (mirrorDeriv T d) = flipRev (derivWord T d) := by
  unfold derivWord mirrorDeriv
  rw [traversal_mirrorTree, List.filterMap_map]
  have hfun : (Function.comp (fun p : Prod (List Bool) Bool =>
      (d.val (mirrorPath (mirrorTree T) p.1, !p.2)).map Bool.not)
      (fun pr => (mirrorPath T pr.1, !pr.2))) =
      (fun pr : Prod (List Bool) Bool => (d.val pr).map Bool.not) := by
    funext pr
    dsimp only [Function.comp_def]
    rw [mirrorPath_invol, Bool.not_not]
  rw [hfun, filterMap_reverse_neg]

private theorem slice_reverse_eq {alpha : Type} (xs : List alpha) {i j : Nat}
    (hij : i <= j) (hj : j <= xs.length) :
    (xs.reverse.drop (xs.length - j)).take (j - i) = ((xs.drop i).take (j - i)).reverse := by
  have hsplit : xs = xs.take i ++ ((xs.drop i).take (j - i)) ++ xs.drop j := by
    have h1 := List.take_append_drop i xs
    have h2 := List.take_append_drop (j - i) (xs.drop i)
    rw [List.drop_drop, show i + (j - i) = j by omega] at h2
    rw [List.append_assoc, h2, h1]
  have hrev : xs.reverse = (xs.drop j).reverse ++
      (((xs.drop i).take (j - i)).reverse ++ (xs.take i).reverse) := by
    conv_lhs => rw [hsplit]
    simp [List.reverse_append, List.append_assoc]
  rw [hrev]
  have hlen1 : (xs.drop j).reverse.length = xs.length - j := by simp
  have hlen2 : (((xs.drop i).take (j - i)).reverse).length = j - i := by
    simp; omega
  rw [List.drop_left' hlen1, List.take_left' hlen2]

/-- Mirror reflection reverses contiguous traversal slices. -/
theorem sliceList_mirrorTree (T : BinTree) {i j : Nat}
    (hij : i <= j) (hj : j <= (traversal T).length) :
    sliceList (mirrorTree T) ((traversal T).length - j) ((traversal T).length - i) =
      (sliceList T i j).reverse.map (fun pr => (mirrorPath T pr.1, !pr.2)) := by
  unfold sliceList
  rw [traversal_mirrorTree, <- List.map_drop, <- List.map_take]
  have hsub : (traversal T).length - i - ((traversal T).length - j) = j - i := by omega
  rw [hsub, slice_reverse_eq (traversal T) hij hj]

/-- Mirror reflection preserves the width of every traversal slice. -/
theorem edgeSetWidth_mirror (T : BinTree) {i j : Nat}
    (hij : i <= j) (hj : j <= (traversal T).length) :
    edgeSetWidth (sliceEdges (mirrorTree T) ((traversal T).length - j) ((traversal T).length - i)) =
      edgeSetWidth (sliceEdges T i j) := by
  have hinj : Function.Injective (mirrorPath T) := by
    intro e1 e2 heq
    have h := congrArg (mirrorPath (mirrorTree T)) heq
    rw [mirrorPath_invol, mirrorPath_invol] at h
    exact h
  have hS : sliceEdges (mirrorTree T) ((traversal T).length - j) ((traversal T).length - i) =
      (sliceEdges T i j).image (mirrorPath T) := by
    ext e
    simp only [sliceEdges, sliceList_mirrorTree T hij hj, List.map_map, List.mem_toFinset,
      List.mem_map, List.mem_reverse, Finset.mem_image]
    constructor
    . intro h
      cases h with | _ p hp =>
      cases hp with | _ hp1 hp2 =>
      exact Exists.intro p.1 (And.intro (Exists.intro p (And.intro hp1 rfl)) hp2)
    . intro h
      cases h with | _ e0 he0 =>
      cases he0 with | _ he1 he2 =>
      cases he1 with | _ p hp =>
      cases hp with | _ hp1 hp2 =>
      subst hp2
      exact Exists.intro p (And.intro hp1 he2)
  rw [hS]
  apply le_antisymm
  . refine edgeSetWidth_le_of_forall (fun t => ?_)
    have hfil : ((sliceEdges T i j).image (mirrorPath T)).filter (fun e => e.length == t) =
        ((sliceEdges T i j).filter (fun e => e.length == t)).image (mirrorPath T) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      . intro h
        cases h with | _ h1 h2 =>
        cases h1 with | _ e0 he0 =>
        cases he0 with | _ he1 he2 =>
        refine Exists.intro e0 (And.intro (And.intro he1 ?_) he2)
        rw [<- he2, mirrorPath_length] at h2
        exact h2
      . intro h
        cases h with | _ e0 he0 =>
        cases he0 with | _ he1 he2 =>
        cases he1 with | _ hm1 hm2 =>
        refine And.intro (Exists.intro e0 (And.intro hm1 he2)) ?_
        rw [<- he2, mirrorPath_length]
        exact hm2
    rw [hfil, Finset.card_image_of_injective _ hinj]
    exact card_depth_le_edgeSetWidth t
  . refine edgeSetWidth_le_of_forall (fun t => ?_)
    have hfil : ((sliceEdges T i j).image (mirrorPath T)).filter (fun e => e.length == t) =
        ((sliceEdges T i j).filter (fun e => e.length == t)).image (mirrorPath T) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      . intro h
        cases h with | _ h1 h2 =>
        cases h1 with | _ e0 he0 =>
        cases he0 with | _ he1 he2 =>
        refine Exists.intro e0 (And.intro (And.intro he1 ?_) he2)
        rw [<- he2, mirrorPath_length] at h2
        exact h2
      . intro h
        cases h with | _ e0 he0 =>
        cases he0 with | _ he1 he2 =>
        cases he1 with | _ hm1 hm2 =>
        refine And.intro (Exists.intro e0 (And.intro hm1 he2)) ?_
        rw [<- he2, mirrorPath_length]
        exact hm2
    have hcard := card_depth_le_edgeSetWidth (S := (sliceEdges T i j).image (mirrorPath T)) t
    rw [hfil, Finset.card_image_of_injective _ hinj] at hcard
    exact hcard

/-- Mirror reflection applies `flipRev` to every slice word. -/
theorem sliceWord_mirrorDeriv (T : BinTree) (d : TreeDeriv T) {i j : Nat}
    (hij : i <= j) (hj : j <= (traversal T).length) :
    sliceWord (mirrorTree T) (mirrorDeriv T d)
      ((traversal T).length - j) ((traversal T).length - i) =
      flipRev (sliceWord T d i j) := by
  unfold sliceWord mirrorDeriv
  rw [sliceList_mirrorTree T hij hj, List.filterMap_map]
  have hfun : (Function.comp (fun p : Prod (List Bool) Bool =>
      (d.val (mirrorPath (mirrorTree T) p.1, !p.2)).map Bool.not)
      (fun pr => (mirrorPath T pr.1, !pr.2))) =
      (fun pr : Prod (List Bool) Bool => (d.val pr).map Bool.not) := by
    funext pr
    dsimp only [Function.comp_def]
    rw [mirrorPath_invol, Bool.not_not]
  rw [hfun, filterMap_reverse_neg]

/-- `maxFactorWidthLen` is invariant under sign-inverting reversal `flipRev`. -/
theorem maxFactorWidthLen_flipRev (W : List Bool) (k : Nat) :
    maxFactorWidthLen (flipRev W) k = maxFactorWidthLen W k := by
  have hle : forall U : List Bool, maxFactorWidthLen U k <= maxFactorWidthLen (flipRev U) k := by
    intro U
    refine maxFactorWidthLen_le_of_forall (fun T d i j hdw hij hj hwd => ?_)
    have hlenM : (traversal (mirrorTree T)).length = (traversal T).length := by
      rw [traversal_mirrorTree, List.length_map, List.length_reverse]
    have hdw' : derivWord (mirrorTree T) (mirrorDeriv T d) = flipRev U := by
      rw [derivWord_mirrorDeriv, hdw]
    have hwd' : edgeSetWidth (sliceEdges (mirrorTree T)
        ((traversal T).length - j) ((traversal T).length - i)) <= k := by
      rw [edgeSetWidth_mirror T hij hj]
      exact hwd
    have hsw := sliceWord_length_le_maxFactorWidthLen hdw'
      (by omega) (by rw [hlenM]; omega) hwd'
    rw [sliceWord_mirrorDeriv T d hij hj] at hsw
    simpa [flipRev] using hsw
  apply le_antisymm
  . have h := hle (flipRev W)
    have hinv : flipRev (flipRev W) = W := by
      unfold flipRev
      rw [<- List.map_reverse, List.reverse_reverse, List.map_map]
      simp [Function.comp_def]
    rw [hinv] at h
    exact h
  . exact hle W

/-! ## Section 2: Factor Balance Functions (`phi`, `psi`) and `Lemma 4` (`raise2left`) -/

/-- `IsFactor u W` holds iff `u` occurs as a contiguous subword of `W`. -/
def IsFactor (u W : List Bool) : Prop :=
  Exists (fun pre : List Bool => Exists (fun post : List Bool => W = pre ++ u ++ post))

/-- Length of a factor is at most the length of the ambient word. -/
theorem isFactor_length_le {u W : List Bool} (h : IsFactor u W) : u.length <= W.length := by
  cases h with | _ pre h1 =>
  cases h1 with | _ post heq =>
  rw [heq]; simp only [List.length_append]; omega

/-- Factor relation is transitive. -/
theorem isFactor_trans {u v W : List Bool} (h1 : IsFactor u v) (h2 : IsFactor v W) :
    IsFactor u W := by
  cases h1 with | _ p1 hp1 =>
  cases hp1 with | _ q1 hq1 =>
  cases h2 with | _ p2 hp2 =>
  cases hp2 with | _ q2 hq2 =>
  refine Exists.intro (p2 ++ p1) (Exists.intro (q1 ++ q2) ?_)
  rw [hq2, hq1]; simp [List.append_assoc]

/-- The empty word is a factor of every word. -/
theorem isFactor_nil (W : List Bool) : IsFactor [] W :=
  Exists.intro [] (Exists.intro W (by simp))

/-- Every word is a factor of itself. -/
theorem isFactor_refl (W : List Bool) : IsFactor W W :=
  Exists.intro [] (Exists.intro [] (by simp))

/-- Any prefix of a run of `false` brackets of length `d` is a factor if the full run is. -/
theorem isFactor_replicate_le {W : List Bool} {d1 d2 : Nat} (hd : d1 <= d2)
    (h : IsFactor (List.replicate d2 false) W) :
    IsFactor (List.replicate d1 false) W := by
  refine isFactor_trans ?_ h
  refine Exists.intro [] (Exists.intro (List.replicate (d2 - d1) false) ?_)
  rw [List.nil_append, <- List.replicate_add, show d1 + (d2 - d1) = d2 by omega]

/-- Maximum length `mu(w)` of a contiguous run of closing brackets (`false`) in `w`. -/
noncomputable def maxMinusRun (w : List Bool) : Nat :=
  open Classical in
  ((List.range (w.length + 1)).filter
    (fun d => decide (IsFactor (List.replicate d false) w))).foldl max 0

/-- `List.replicate (maxMinusRun w) false` occurs as a factor of `w`. -/
theorem isFactor_maxMinusRun (w : List Bool) :
    IsFactor (List.replicate (maxMinusRun w) false) w := by
  classical
  let valid := (List.range (w.length + 1)).filter
    (fun d => decide (IsFactor (List.replicate d false) w))
  have hmem0 : Membership.mem valid 0 := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact And.intro (by omega) (isFactor_nil w)
  have hne : Ne valid [] := by intro h0; rw [h0] at hmem0; cases hmem0
  have hmax := foldl_max_eq_mem' hne
  rw [List.mem_filter, decide_eq_true_eq] at hmax
  exact hmax.2

/-- `d <= maxMinusRun w` whenever `List.replicate d false` is a factor of `w`. -/
theorem le_maxMinusRun_of_isFactor {w : List Bool} {d : Nat}
    (h : IsFactor (List.replicate d false) w) : d <= maxMinusRun w := by
  classical
  have hlen : d <= w.length := by
    have hl := isFactor_length_le h
    simpa using hl
  have hmem : Membership.mem
      ((List.range (w.length + 1)).filter
        (fun m => decide (IsFactor (List.replicate m false) w))) d := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact And.intro (by omega) h
  unfold maxMinusRun
  exact foldl_max_mem' (f := id) hmem

/-- `maxMinusRun w <= w.length`. -/
theorem maxMinusRun_le_length (w : List Bool) : maxMinusRun w <= w.length := by
  have h := isFactor_length_le (isFactor_maxMinusRun w)
  simpa using h

/-- Minimum guaranteed closing-bracket run length `phi(W, x)` across all factors of `W` of length
at least `x` (`Definition 2` / `def:phi` of Chistikov & Vyalyi 2020). -/
noncomputable def minMinusRun (W : List Bool) (x : Nat) : Nat :=
  open Classical in
  ((List.range (W.length + 1)).filter (fun d =>
    decide (forall w : List Bool, IsFactor w W -> x <= w.length ->
      IsFactor (List.replicate d false) w))).foldl max 0

/-- Every factor of `W` of length at least `x` contains a closing-bracket run of length
`minMinusRun W x`. -/
theorem isFactor_minMinusRun {W w : List Bool} {x : Nat}
    (hw : IsFactor w W) (hlen : x <= w.length) :
    IsFactor (List.replicate (minMinusRun W x) false) w := by
  classical
  let valid := (List.range (W.length + 1)).filter (fun d =>
    decide (forall u : List Bool, IsFactor u W -> x <= u.length ->
      IsFactor (List.replicate d false) u))
  have hmem0 : Membership.mem valid 0 := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact And.intro (by omega) (fun u _ _ => isFactor_nil u)
  have hne : Ne valid [] := by intro h0; rw [h0] at hmem0; cases hmem0
  have hmax := foldl_max_eq_mem' hne
  rw [List.mem_filter, decide_eq_true_eq] at hmax
  exact hmax.2 w hw hlen

/-- Lower-bound criterion for `minMinusRun W x`. -/
theorem le_minMinusRun_of_forall {W : List Bool} {x B : Nat}
    (hB : B <= W.length)
    (h : forall w : List Bool, IsFactor w W -> x <= w.length ->
      IsFactor (List.replicate B false) w) :
    B <= minMinusRun W x := by
  classical
  have hmem : Membership.mem
      ((List.range (W.length + 1)).filter (fun d =>
        decide (forall w : List Bool, IsFactor w W -> x <= w.length ->
          IsFactor (List.replicate d false) w))) B := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact And.intro (by omega) h
  unfold minMinusRun
  exact foldl_max_mem' (f := id) hmem

/-- Monotonicity of `minMinusRun W x` in `x`. -/
theorem minMinusRun_mono {W : List Bool} {x1 x2 : Nat} (hx : x1 <= x2) :
    minMinusRun W x1 <= minMinusRun W x2 := by
  have hle : minMinusRun W x1 <= W.length := by
    classical
    unfold minMinusRun
    refine foldl_max_le' (f := id) (Nat.zero_le W.length) (fun m hm => ?_)
    rw [List.mem_filter, List.mem_range] at hm
    dsimp only [id]
    omega
  exact le_minMinusRun_of_forall hle (fun w hw hlen =>
    isFactor_minMinusRun hw (le_trans hx hlen))

/-- `minMinusRun W 0 = 0` because the empty factor has length `0`. -/
theorem minMinusRun_zero (W : List Bool) : minMinusRun W 0 = 0 := by
  have h := isFactor_minMinusRun (isFactor_nil W) (Nat.zero_le 0)
  have hl := isFactor_length_le h
  simp at hl
  exact hl

/-- Predicate certifying that every factor `u ++ v ++ (-^x)` of `W` with `wordDelta u >= x` has
length strictly exceeding `ell`. -/
def PsiSafe (W : List Bool) (x ell : Nat) : Prop :=
  forall (u v : List Bool),
    IsFactor (u ++ v ++ List.replicate x false) W ->
    (x : Int) <= wordDelta u ->
    ell < (u ++ v ++ List.replicate x false).length

/-- Distance function `psi(W, x)` (`Definition 3` / `def:psi` of Chistikov & Vyalyi 2020): largest
`ell <= W.length` such that every factor `u ++ v ++ (-^x)` of `W` with `wordDelta u >= x` has
length strictly greater than `ell`. -/
noncomputable def minRiseDist (W : List Bool) (x : Nat) : Nat :=
  open Classical in
  ((List.range (W.length + 1)).filter (fun ell => decide (PsiSafe W x ell))).foldl max 0

/-- `minRiseDist W x` is strictly smaller than the length of any factor `u ++ v ++ (-^x)` of `W`
whose prefix `u` has height increase `wordDelta u >= x`. -/
theorem minRiseDist_lt_of_factor {W u v : List Bool} {x : Nat} (hx : 0 < x)
    (hfac : IsFactor (u ++ v ++ List.replicate x false) W)
    (hdel : (x : Int) <= wordDelta u) :
    minRiseDist W x < (u ++ v ++ List.replicate x false).length := by
  classical
  have hpos : 0 < (u ++ v ++ List.replicate x false).length := by
    simp only [List.length_append, List.length_replicate]
    omega
  unfold minRiseDist
  have hle : ((List.range (W.length + 1)).filter
      (fun ell => decide (PsiSafe W x ell))).foldl max 0 <=
      (u ++ v ++ List.replicate x false).length - 1 := by
    refine foldl_max_le' (f := id) (Nat.zero_le _) (fun ell hell => ?_)
    rw [List.mem_filter, decide_eq_true_eq] at hell
    have hlt := hell.2 u v hfac hdel
    dsimp only [id]
    omega
  omega

/-- `minRiseDist W 0 = 0`. -/
theorem minRiseDist_zero (W : List Bool) : minRiseDist W 0 = 0 := by
  classical
  unfold minRiseDist
  have hle : ((List.range (W.length + 1)).filter
      (fun ell => decide (PsiSafe W 0 ell))).foldl max 0 <= 0 := by
    refine foldl_max_le' (f := id) le_rfl (fun ell hell => ?_)
    rw [List.mem_filter, decide_eq_true_eq] at hell
    have hlt := hell.2 [] [] (by simpa using isFactor_nil W) (by simp)
    simp at hlt
  omega

/-- Lower-bound criterion for `minRiseDist W x`. -/
theorem le_minRiseDist_of_forall {W : List Bool} {x B : Nat}
    (hB : B <= W.length) (h : PsiSafe W x B) :
    B <= minRiseDist W x := by
  classical
  have hmem : Membership.mem
      ((List.range (W.length + 1)).filter (fun ell => decide (PsiSafe W x ell))) B := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact And.intro (by omega) h
  unfold minRiseDist
  exact foldl_max_mem' (f := id) hmem

/-- Monotonicity of `minRiseDist W x` in `x`. -/
theorem minRiseDist_mono {W : List Bool} {x1 x2 : Nat} (hx : x1 <= x2) :
    minRiseDist W x1 <= minRiseDist W x2 := by
  classical
  have haux : forall ell, PsiSafe W x1 ell -> PsiSafe W x2 ell := by
    intro ell h1 u v hfac hdel
    have hfac1 : IsFactor (u ++ v ++ List.replicate x1 false) W := by
      refine isFactor_trans ?_ hfac
      refine Exists.intro [] (Exists.intro (List.replicate (x2 - x1) false) ?_)
      rw [List.nil_append, List.append_assoc, List.append_assoc, <- List.replicate_add,
        show x1 + (x2 - x1) = x2 by omega, List.append_assoc]
    have hlt := h1 u v hfac1 (le_trans (Int.ofNat_le.mpr hx) hdel)
    simp only [List.length_append, List.length_replicate] at hlt
    simp only [List.length_append, List.length_replicate]
    omega
  unfold minRiseDist
  refine foldl_max_le' (f := id) (Nat.zero_le _) (fun ell hell => ?_)
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hell
  have hmem : Membership.mem
      ((List.range (W.length + 1)).filter (fun m => decide (PsiSafe W x2 m))) ell := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact And.intro hell.1 (haux ell hell.2)
  exact foldl_max_mem' (f := id) hmem

/-- Every closing-bracket run occurring in a Dyck word `W` has length at most `maxHeight W`. -/
theorem minusRun_len_le_maxHeight {W : List Bool} (hW : IsDyck W) {d : Nat}
    (hfac : IsFactor (List.replicate d false) W) :
    d <= maxHeight W := by
  cases hfac with | _ pre h1 =>
  cases h1 with | _ post heq =>
  have hpre_le : pre.length <= W.length := by rw [heq]; simp
  have htake1 : W.take pre.length = pre := by
    rw [heq, List.append_assoc, List.take_left]
  have htake2 : W.take (pre.length + d) = pre ++ List.replicate d false := by
    rw [heq]
    have hlen : (pre ++ List.replicate d false).length = pre.length + d := by simp
    exact List.take_left' hlen
  have hnonneg := hW.2 (pre.length + d)
  rw [htake2, wordDelta_append] at hnonneg
  have hrep : wordDelta (List.replicate d false) = -(d : Int) := by
    clear hW heq hpre_le htake1 htake2 hnonneg
    induction d with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, wordDelta_cons, ih]
      have hsw : signWeight false = -1 := rfl
      rw [hsw]; omega
  rw [hrep] at hnonneg
  have hht : height W pre.length = (wordDelta pre).toNat := by
    unfold height
    rw [htake1]
  have hnonneg_pre := hW.2 pre.length
  rw [htake1] at hnonneg_pre
  have hle := height_le_maxHeight W hpre_le
  rw [hht] at hle
  omega

private def bandRunsAux {alpha : Type} (p : alpha -> Bool) :
    Nat -> List alpha -> List (Prod Nat (List alpha))
  | _, [] => []
  | off, x :: xs =>
    if p x then
      match bandRunsAux p (off + 1) xs with
      | [] => [(off, [x])]
      | (s, r) :: rest =>
        if s == off + 1 then (off, x :: r) :: rest
        else (off, [x]) :: (s, r) :: rest
    else bandRunsAux p (off + 1) xs

private theorem bandRunsAux_head_of_true {alpha : Type} (p : alpha -> Bool) (off : Nat)
    (x : alpha) (xs : List alpha) (hx : p x = true) :
    Exists (fun r => Exists (fun rest => bandRunsAux p off (x :: xs) = (off, x :: r) :: rest)) := by
  simp only [bandRunsAux, hx, ite_true]
  cases h : bandRunsAux p (off + 1) xs with
  | nil => exact Exists.intro [] (Exists.intro [] rfl)
  | cons hd tl =>
    cases hd with | _ s r =>
    by_cases hs : (s == off + 1) = true
    . simp only [hs, ite_true]
      exact Exists.intro r (Exists.intro tl rfl)
    . have hsf : (s == off + 1) = false := Bool.eq_false_iff.mpr hs
      simp only [hsf]
      exact Exists.intro [] (Exists.intro ((s, r) :: tl) rfl)

private theorem bandRunsAux_flatten {alpha : Type} (p : alpha -> Bool) :
    forall (off : Nat) (xs : List alpha),
      ((bandRunsAux p off xs).map Prod.snd).flatten = xs.filter p
  | _, [] => rfl
  | off, x :: xs => by
    have ih := bandRunsAux_flatten p (off + 1) xs
    simp only [bandRunsAux, List.filter_cons]
    cases hpx : p x with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ih
    | true =>
      simp only [ite_true]
      cases h : bandRunsAux p (off + 1) xs with
      | nil =>
        rw [h] at ih
        simp only [List.map_nil, List.flatten_nil] at ih
        simp [<- ih]
      | cons hd tl =>
        cases hd with | _ s r =>
        rw [h] at ih
        simp only [List.map_cons, List.flatten_cons] at ih
        by_cases hs : (s == off + 1) = true
        . simp only [hs, ite_true, List.map_cons, List.flatten_cons, List.cons_append]
          rw [ih]
        . have hsf : (s == off + 1) = false := Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ite_false, List.map_cons, List.flatten_cons,
            List.cons_append, List.nil_append]
          rw [ih]

private theorem bandRunsAux_bounds {alpha : Type} (p : alpha -> Bool) :
    forall (off : Nat) (xs : List alpha) (s : Nat) (r : List alpha),
      Membership.mem (bandRunsAux p off xs) (s, r) ->
      0 < r.length /\ off <= s /\ s + r.length <= off + xs.length /\
      r = (xs.drop (s - off)).take r.length /\
      (forall y, Membership.mem r y -> p y = true) /\
      (s + r.length < off + xs.length ->
        Exists (fun a => Exists (fun b =>
          xs[s - off + r.length - 1]? = some a /\
          xs[s - off + r.length]? = some b /\
          p a = true /\ p b = false))) := by
  intro off xs
  induction xs generalizing off with
  | nil =>
    intro s r hmem
    simp [bandRunsAux] at hmem
  | cons x xs ih =>
    intro s r hmem
    simp only [bandRunsAux] at hmem
    have hstep_tail : forall s' r', Membership.mem (bandRunsAux p (off + 1) xs) (s', r') ->
        0 < r'.length /\ off <= s' /\ s' + r'.length <= off + (x :: xs).length /\
        r' = ((x :: xs).drop (s' - off)).take r'.length /\
        (forall y, Membership.mem r' y -> p y = true) /\
        (s' + r'.length < off + (x :: xs).length ->
          Exists (fun a => Exists (fun b =>
            (x :: xs)[s' - off + r'.length - 1]? = some a /\
            (x :: xs)[s' - off + r'.length]? = some b /\
            p a = true /\ p b = false))) := by
      intro s' r' hm'
      cases ih (off + 1) s' r' hm' with | _ hpos h1 =>
      cases h1 with | _ hge h2 =>
      cases h2 with | _ hle h3 =>
      cases h3 with | _ hslice h4 =>
      cases h4 with | _ hall hexit =>
      refine And.intro hpos (And.intro (by omega) (And.intro (by simp; omega)
        (And.intro ?_ (And.intro hall ?_))))
      . have hsub : s' - off = (s' - (off + 1)) + 1 := by omega
        rw [hsub, List.drop_succ_cons]
        exact hslice
      . intro hlt
        simp only [List.length_cons] at hlt
        cases hexit (by omega) with | _ a ha =>
        cases ha with | _ b hb =>
        cases hb with | _ ha1 hb1 =>
        cases hb1 with | _ hb2 hp =>
        refine Exists.intro a (Exists.intro b (And.intro ?_ (And.intro ?_ hp)))
        . have hsub1 : s' - off + r'.length - 1 = (s' - (off + 1) + r'.length - 1) + 1 := by omega
          rw [hsub1, List.getElem?_cons_succ]; exact ha1
        . have hsub2 : s' - off + r'.length = (s' - (off + 1) + r'.length) + 1 := by omega
          rw [hsub2, List.getElem?_cons_succ]; exact hb2
    cases hpx : p x with
    | false =>
      simp only [hpx, Bool.false_eq_true, ite_false] at hmem
      exact hstep_tail s r hmem
    | true =>
      simp only [hpx, ite_true] at hmem
      cases hrec : bandRunsAux p (off + 1) xs with
      | nil =>
        rw [hrec] at hmem
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        cases hmem with | _ hs hr =>
        subst s; subst r
        refine And.intro (by simp) (And.intro le_rfl (And.intro (by simp)
          (And.intro (by simp) (And.intro (fun y hy => by simp at hy; rw [hy]; exact hpx) ?_))))
        intro hlt
        cases xs with
        | nil => simp at hlt
        | cons y ys =>
          have hpy : p y = false := by
            cases hpy' : p y with
            | false => rfl
            | true =>
              cases bandRunsAux_head_of_true p (off + 1) y ys hpy' with | _ r0 hr0 =>
              cases hr0 with | _ tl htl =>
              rw [htl] at hrec; cases hrec
          refine Exists.intro x (Exists.intro y (And.intro ?_ (And.intro ?_ (And.intro hpx hpy))))
          . simp
          . simp
      | cons hd tl =>
        cases hd with | _ s0 r0 =>
        rw [hrec] at hmem
        have hhd_mem : Membership.mem (bandRunsAux p (off + 1) xs) (s0, r0) := by
          rw [hrec]; exact List.mem_cons_self
        by_cases hadj : (s0 == off + 1) = true
        . simp only [hadj, ite_true, List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with hfirst | htl
          . cases hfirst with | _ hs hr =>
            subst s; subst r
            have hs0eq : s0 = off + 1 := by simpa [beq_iff_eq] using hadj
            cases ih (off + 1) s0 r0 hhd_mem with | _ hpos h1 =>
            cases h1 with | _ hge h2 =>
            cases h2 with | _ hle h3 =>
            cases h3 with | _ hslice h4 =>
            cases h4 with | _ hall hexit =>
            refine And.intro (by simp) (And.intro le_rfl (And.intro (by simp; omega)
              (And.intro ?_ (And.intro ?_ ?_))))
            . simp only [Nat.sub_self, List.drop_zero, List.length_cons, List.take_succ_cons]
              congr 1
              rw [hs0eq, Nat.sub_self, List.drop_zero] at hslice
              exact hslice
            . intro y hy
              rcases List.mem_cons.mp hy with rfl | hyr
              . exact hpx
              . exact hall y hyr
            . intro hlt
              simp only [List.length_cons] at hlt
              cases hexit (by omega) with | _ a ha =>
              cases ha with | _ b hb =>
              cases hb with | _ ha1 hb1 =>
              cases hb1 with | _ hb2 hp =>
              refine Exists.intro a (Exists.intro b (And.intro ?_ (And.intro ?_ hp)))
              . have hsub1 : off - off + (x :: r0).length - 1 = (s0 - (off + 1) + r0.length - 1) + 1 := by
                  simp only [List.length_cons]; omega
                rw [hsub1, List.getElem?_cons_succ]; exact ha1
              . have hsub2 : off - off + (x :: r0).length = (s0 - (off + 1) + r0.length) + 1 := by
                  simp only [List.length_cons]; omega
                rw [hsub2, List.getElem?_cons_succ]; exact hb2
          . exact hstep_tail s r (by rw [hrec]; exact List.mem_cons_of_mem _ htl)
        . have hadjf : (s0 == off + 1) = false := Bool.eq_false_iff.mpr hadj
          simp only [hadjf, Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with hfirst | htl
          . cases hfirst with | _ hs hr =>
            subst s; subst r
            refine And.intro (by simp) (And.intro le_rfl (And.intro (by simp)
              (And.intro (by simp) (And.intro (fun y hy => by simp at hy; rw [hy]; exact hpx) ?_))))
            intro hlt
            cases xs with
            | nil => simp [bandRunsAux] at hrec
            | cons y ys =>
              have hpy : p y = false := by
                cases hpy' : p y with
                | false => rfl
                | true =>
                  cases bandRunsAux_head_of_true p (off + 1) y ys hpy' with | _ r1 hr1 =>
                  cases hr1 with | _ tl1 htl1 =>
                  rw [htl1] at hrec
                  injection hrec with heq _
                  injection heq with hs0' _
                  have : (s0 == off + 1) = true := by rw [<- hs0']; simp
                  exact False.elim (hadj this)
              refine Exists.intro x (Exists.intro y (And.intro ?_ (And.intro ?_ (And.intro hpx hpy))))
              . simp
              . simp
          . refine hstep_tail s r ?_
            rw [hrec, List.mem_cons]
            rcases htl with h0 | h1
            . left; exact Prod.ext h0.1 h0.2
            . right; exact h1

private theorem bandRunsAux_ends_pairwise {alpha : Type} (p : alpha -> Bool) :
    forall (off : Nat) (xs : List alpha),
      ((bandRunsAux p off xs).map (fun pr => pr.1 + pr.2.length - 1)).Pairwise (fun a b => a < b) := by
  intro off xs
  induction xs generalizing off with
  | nil => simp [bandRunsAux]
  | cons x xs ih =>
    simp only [bandRunsAux]
    cases hpx : p x with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ih (off + 1)
    | true =>
      simp only [ite_true]
      have hih := ih (off + 1)
      cases hrec : bandRunsAux p (off + 1) xs with
      | nil => simp
      | cons hd tl =>
        cases hd with | _ s0 r0 =>
        rw [hrec, List.map_cons, List.pairwise_cons] at hih
        have hb0 := bandRunsAux_bounds p (off + 1) xs s0 r0 (by rw [hrec]; exact List.mem_cons_self)
        by_cases hadj : (s0 == off + 1) = true
        . simp only [hadj, ite_true, List.map_cons, List.pairwise_cons]
          have hs0eq : s0 = off + 1 := by simpa [beq_iff_eq] using hadj
          have heq : off + (x :: r0).length - 1 = s0 + r0.length - 1 := by simp; omega
          rw [heq]
          exact hih
        . have hadjf : (s0 == off + 1) = false := Bool.eq_false_iff.mpr hadj
          simp only [hadjf, Bool.false_eq_true, ite_false, List.map_cons, List.pairwise_cons]
          refine And.intro ?_ (And.intro hih.1 hih.2)
          intro e he
          have hs0gt : off + 1 < s0 := by
            have hne : Ne s0 (off + 1) := by intro h; apply hadj; rw [h]; simp
            omega
          simp only [List.length_singleton, Nat.add_sub_cancel]
          rcases List.mem_cons.mp he with rfl | hetl
          . omega
          . have hgt := hih.1 e hetl
            omega

private theorem range'_sum_indicator (t1 m d : Nat) (c : Int) :
    ((List.range' t1 m).map (fun t => if d == t then c else 0)).sum =
      if t1 <= d /\ d < t1 + m then c else 0 := by
  induction m generalizing t1 with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (t1 + 1)]
    by_cases heq : d = t1
    . subst heq
      have h2 : Not (d + 1 <= d /\ d < d + 1 + k) := by omega
      have h3 : d <= d /\ d < d + (k + 1) := by omega
      simp [h3]
    . have h1 : (d == t1) = false := by
        cases h : (d == t1) with
        | false => rfl
        | true => exact False.elim (heq (by simpa [beq_iff_eq] using h))
      simp only [h1, Bool.false_eq_true, ite_false, zero_add]
      by_cases hmem : t1 + 1 <= d /\ d < t1 + 1 + k
      . have hmem2 : t1 <= d /\ d < t1 + (k + 1) := by omega
        simp [hmem, hmem2]
      . have hmem2 : Not (t1 <= d /\ d < t1 + (k + 1)) := by omega
        simp [hmem, hmem2]

/-- Decomposes `wordDelta` over a depth band `[t1, t1 + m)` as the sum of depth-wise balances. -/
theorem wordDelta_filter_range_eq_sum (xs : List (Prod (List Bool) Bool))
    (val : Prod (List Bool) Bool -> Option Bool) (t1 m : Nat) :
    wordDelta ((xs.filter (fun x => decide (t1 <= x.1.length /\ x.1.length < t1 + m))).filterMap val) =
      ((List.range' t1 m).map (fun t =>
        wordDelta ((xs.filter (fun x => x.1.length == t)).filterMap val))).sum := by
  induction xs with
  | nil =>
    simp only [List.filter_nil, List.filterMap_nil, wordDelta_nil]
    clear val
    induction m generalizing t1 with
    | zero => rfl
    | succ k ih =>
      rw [List.range'_succ, List.map_cons, List.sum_cons, <- ih (t1 + 1), zero_add]
  | cons x xs ih =>
    simp only [List.filter_cons]
    let c : Int := match val x with | none => 0 | some b => signWeight b
    have hmap : ((List.range' t1 m).map (fun t =>
        wordDelta (((if (x.1.length == t) = true then x :: xs.filter (fun y => y.1.length == t)
          else xs.filter (fun y => y.1.length == t))).filterMap val))).sum =
        ((List.range' t1 m).map (fun t => if x.1.length == t then c else 0)).sum +
        ((List.range' t1 m).map (fun t =>
          wordDelta ((xs.filter (fun y => y.1.length == t)).filterMap val))).sum := by
      clear ih
      have hterm : forall t : Nat,
          wordDelta (((if (x.1.length == t) = true then x :: xs.filter (fun y => y.1.length == t)
            else xs.filter (fun y => y.1.length == t))).filterMap val) =
          (if x.1.length == t then c else 0) +
          wordDelta ((xs.filter (fun y => y.1.length == t)).filterMap val) := by
        intro t
        by_cases ht : (x.1.length == t) = true
        . simp only [ht, ite_true, List.filterMap_cons]
          cases hvx : val x with
          | none => simp [c, hvx]
          | some b => simp [c, hvx, wordDelta_cons]
        . have htf : (x.1.length == t) = false := Bool.eq_false_iff.mpr ht
          simp [htf]
      have hsum_add : forall (ts : List Nat) (f g : Nat -> Int),
          (ts.map (fun t => f t + g t)).sum = (ts.map f).sum + (ts.map g).sum := by
        intro ts f g
        induction ts with
        | nil => simp
        | cons u us ihu =>
          simp only [List.map_cons, List.sum_cons, ihu]
          omega
      rw [<- hsum_add]
      congr 1
      apply List.map_congr_left
      intro t _
      exact hterm t
    rw [hmap, range'_sum_indicator, <- ih]
    by_cases hmem : t1 <= x.1.length /\ x.1.length < t1 + m
    . have hdec : decide (t1 <= x.1.length /\ x.1.length < t1 + m) = true := decide_eq_true hmem
      rw [hdec]
      simp only [hmem, ite_true, List.filterMap_cons]
      cases hvx : val x with
      | none => simp [c, hvx]
      | some b => simp [c, hvx, wordDelta_cons]
    . have hdec : decide (t1 <= x.1.length /\ x.1.length < t1 + m) = false := decide_eq_false hmem
      rw [hdec]
      simp only [hmem, Bool.false_eq_true, ite_false, zero_add]

private theorem length_filter_range_eq_sum (xs : List (Prod (List Bool) Bool))
    (val : Prod (List Bool) Bool -> Option Bool) (t1 m : Nat) :
    (((xs.filter (fun x => decide (t1 <= x.1.length /\ x.1.length < t1 + m))).filterMap val).length : Int) =
      ((List.range' t1 m).map (fun t =>
        (((xs.filter (fun x => x.1.length == t)).filterMap val).length : Int))).sum := by
  induction xs with
  | nil =>
    simp only [List.filter_nil, List.filterMap_nil, List.length_nil, Int.ofNat_zero]
    clear val
    induction m generalizing t1 with
    | zero => rfl
    | succ k ih =>
      rw [List.range'_succ, List.map_cons, List.sum_cons, <- ih (t1 + 1), zero_add]
  | cons x xs ih =>
    simp only [List.filter_cons]
    let c : Int := match val x with | none => 0 | some _ => 1
    have hmap : ((List.range' t1 m).map (fun t =>
        ((((if (x.1.length == t) = true then x :: xs.filter (fun y => y.1.length == t)
          else xs.filter (fun y => y.1.length == t))).filterMap val).length : Int))).sum =
        ((List.range' t1 m).map (fun t => if x.1.length == t then c else 0)).sum +
        ((List.range' t1 m).map (fun t =>
          (((xs.filter (fun y => y.1.length == t)).filterMap val).length : Int))).sum := by
      clear ih
      have hterm : forall t : Nat,
          ((((if (x.1.length == t) = true then x :: xs.filter (fun y => y.1.length == t)
            else xs.filter (fun y => y.1.length == t))).filterMap val).length : Int) =
          (if x.1.length == t then c else 0) +
          (((xs.filter (fun y => y.1.length == t)).filterMap val).length : Int) := by
        intro t
        by_cases ht : (x.1.length == t) = true
        . simp only [ht, ite_true, List.filterMap_cons]
          cases hvx : val x with
          | none => simp [c, hvx]
          | some b => simp [c, hvx]; omega
        . have htf : (x.1.length == t) = false := Bool.eq_false_iff.mpr ht
          simp [htf]
      have hsum_add : forall (ts : List Nat) (f g : Nat -> Int),
          (ts.map (fun t => f t + g t)).sum = (ts.map f).sum + (ts.map g).sum := by
        intro ts f g
        induction ts with
        | nil => simp
        | cons u us ihu =>
          simp only [List.map_cons, List.sum_cons, ihu]
          omega
      rw [<- hsum_add]
      congr 1
      apply List.map_congr_left
      intro t _
      exact hterm t
    rw [hmap, range'_sum_indicator, <- ih]
    by_cases hmem : t1 <= x.1.length /\ x.1.length < t1 + m
    . have hdec : decide (t1 <= x.1.length /\ x.1.length < t1 + m) = true := decide_eq_true hmem
      rw [hdec]
      simp only [hmem, ite_true, List.filterMap_cons]
      cases hvx : val x with
      | none => simp [c, hvx]
      | some b => simp [c, hvx]; omega
    . have hdec : decide (t1 <= x.1.length /\ x.1.length < t1 + m) = false := decide_eq_false hmem
      rw [hdec]
      simp only [hmem, Bool.false_eq_true, ite_false, zero_add]

private theorem depth_balance_le {A B C D : List Bool}
    (htot : A ++ B ++ C ++ D = [] \/ A ++ B ++ C ++ D = [true, false])
    (hA : A = [] \/ A = [true, false])
    (hC : forall b, Membership.mem C b -> b = false) :
    (C.length : Int) <= wordDelta B := by
  rcases htot with hnil | hpair
  . have h1 : C = [] := by
      have hl := congrArg List.length hnil
      simp only [List.length_append, List.length_nil] at hl
      exact List.eq_nil_of_length_eq_zero (by omega)
    have h2 : B = [] := by
      have hl := congrArg List.length hnil
      simp only [List.length_append, List.length_nil] at hl
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; simp
  . rcases hA with hA0 | hA2
    . subst hA0
      simp only [List.nil_append] at hpair
      cases B with
      | nil =>
        simp only [List.nil_append] at hpair
        cases C with
        | nil => simp
        | cons c cs =>
          simp only [List.cons_append, List.cons.injEq] at hpair
          have hc := hC c List.mem_cons_self
          rw [hpair.1] at hc
          cases hc
      | cons b1 bs =>
        cases bs with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpair
          rw [hpair.1]
          have hClen : C.length <= 1 := by
            have hl := congrArg List.length hpair.2
            simp only [List.length_append, List.length_singleton] at hl
            omega
          have hwb : wordDelta [true] = 1 := rfl
          rw [hwb]; omega
        | cons b2 bs2 =>
          simp only [List.cons_append, List.cons.injEq] at hpair
          rw [hpair.1, hpair.2.1]
          have hClen : C.length = 0 := by
            have hl := congrArg List.length hpair.2.2
            simp only [List.length_append, List.length_nil] at hl
            omega
          have hbs2 : bs2 = [] := by
            have hl := congrArg List.length hpair.2.2
            simp only [List.length_append, List.length_nil] at hl
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hbs2
          have hwb : wordDelta [true, false] = 0 := rfl
          rw [hwb, hClen]; simp
    . subst hA2
      have hlen := congrArg List.length hpair
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have hB : B = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hC0 : C = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hB; subst hC0; simp

private theorem sum_map_le_sum_map {alpha : Type} {xs : List alpha} {f g : alpha -> Int}
    (h : forall x, Membership.mem xs x -> f x <= g x) :
    (xs.map f).sum <= (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem sum_pigeonhole_int {alpha : Type} {xs : List alpha} {f : alpha -> Int} {D : Int}
    (hpos : 0 < D) (hsum : D <= (xs.map f).sum) :
    Exists (fun x => Membership.mem xs x /\ D <= (xs.length : Int) * f x) := by
  have hmax : forall (ys : List alpha), Ne ys [] ->
      Exists (fun x => Membership.mem ys x /\ (ys.map f).sum <= (ys.length : Int) * f x) := by
    intro ys
    induction ys with
    | nil => intro h; exact False.elim (h rfl)
    | cons y ys ih =>
      intro _
      cases ys with
      | nil =>
        exact Exists.intro y (And.intro List.mem_cons_self (by simp))
      | cons y2 ys2 =>
        cases ih (by simp) with | _ m hm =>
        cases hm with | _ hmm hmle =>
        by_cases hcmp : f m <= f y
        . refine Exists.intro y (And.intro List.mem_cons_self ?_)
          have hmul : ((y2 :: ys2).length : Int) * f m <= ((y2 :: ys2).length : Int) * f y := by
            have hnonneg : (0 : Int) <= ((y2 :: ys2).length : Int) := Int.natCast_nonneg _
            exact Int.mul_le_mul_of_nonneg_left hcmp hnonneg
          have hcast : (((y :: y2 :: ys2).length : Nat) : Int) * f y =
              f y + ((y2 :: ys2).length : Int) * f y := by
            have hlen : (y :: y2 :: ys2).length = (y2 :: ys2).length + 1 := rfl
            rw [hlen, Int.natCast_add, Int.natCast_one, add_mul, one_mul, add_comm]
          rw [hcast]
          simp only [List.map_cons, List.sum_cons] at hmle
          simp only [List.map_cons, List.sum_cons]
          omega
        . refine Exists.intro m (And.intro (List.mem_cons_of_mem y hmm) ?_)
          have hcast : (((y :: y2 :: ys2).length : Nat) : Int) * f m =
              f m + ((y2 :: ys2).length : Int) * f m := by
            have hlen : (y :: y2 :: ys2).length = (y2 :: ys2).length + 1 := rfl
            rw [hlen, Int.natCast_add, Int.natCast_one, add_mul, one_mul, add_comm]
          rw [hcast]
          simp only [List.map_cons, List.sum_cons] at hmle
          simp only [List.map_cons, List.sum_cons]
          omega
  have hne : Ne xs [] := by
    intro h0; subst h0; simp at hsum; omega
  cases hmax xs hne with | _ x hx =>
  cases hx with | _ hxm hxle =>
  exact Exists.intro x (And.intro hxm (le_trans hsum hxle))

/-- Predicate asserting that no depth `t` pair in `(T, d)` crosses traversal index `i` (i.e., the
prefix `sliceList T 0 i` emits either `[]` or `[true, false]` at depth `t`). -/
def DepthNotCrossedAt (T : BinTree) (d : TreeDeriv T) (i t : Nat) : Prop :=
  ((sliceList T 0 i).filter (fun p => p.1.length == t)).filterMap d.val = [] \/
    ((sliceList T 0 i).filter (fun p => p.1.length == t)).filterMap d.val = [true, false]

/-- Splits `traversal T` into four consecutive slices at `0 <= i <= p <= q`. -/
theorem traversal_split4 (T : BinTree) {i p q : Nat}
    (hip : i <= p) (hpq : p <= q) :
    traversal T = sliceList T 0 i ++ sliceList T i p ++ sliceList T p q ++
      sliceList T q (traversal T).length := by
  unfold sliceList
  simp only [List.drop_zero, Nat.sub_zero]
  have h1 := List.take_append_drop i (traversal T)
  have h2 := List.take_append_drop (p - i) ((traversal T).drop i)
  have h3 := List.take_append_drop (q - p) ((traversal T).drop p)
  rw [List.drop_drop, show i + (p - i) = p by omega] at h2
  rw [List.drop_drop, show p + (q - p) = q by omega] at h3
  have htail : ((traversal T).drop q).take ((traversal T).length - q) = (traversal T).drop q := by
    exact List.take_of_length_le (by simp)
  rw [htail, List.append_assoc, List.append_assoc, h3, h2, h1]

/-- Expresses a sub-slice of `sliceList T i p` directly as a `sliceList`. -/
theorem sliceList_subslice (T : BinTree) {i p s len : Nat}
    (hip : i <= p) (hs : s + len <= p - i) :
    ((sliceList T i p).drop s).take len = sliceList T (i + s) (i + s + len) := by
  unfold sliceList
  rw [List.drop_take, List.drop_drop, List.take_take]
  have h1 : i + s + len - (i + s) = len := by omega
  have h2 : min len (p - i - s) = len := by omega
  rw [h1, h2]

private theorem length_filter_add_not {alpha : Type} (xs : List alpha) (p : alpha -> Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      List.length_cons] <;> omega

private theorem wordDelta_flatten_filterMap {alpha : Type} (val : alpha -> Option Bool)
    (rs : List (List alpha)) :
    wordDelta (rs.flatten.filterMap val) =
      (rs.map (fun r => wordDelta (r.filterMap val))).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatten_cons, List.filterMap_append, wordDelta_append, List.map_cons,
      List.sum_cons, ih]

/-- Injectivity-based cardinality bound from a list into a `Finset`. -/
theorem nodup_card_le_of_inj {alpha beta : Type} [DecidableEq beta]
    {xs : List alpha} {S : Finset beta} (f : alpha -> beta)
    (hinj : forall i j : Nat, (hi : i < xs.length) -> (hj : j < xs.length) ->
      f xs[i] = f xs[j] -> i = j)
    (hmem : forall x, Membership.mem xs x -> Membership.mem S (f x)) :
    xs.length <= S.card := by
  have hnod : (xs.map f).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    simp only [List.getElem_map] at heq
    have hi : i.val < xs.length := by have := i.isLt; simp at this; exact this
    have hj : j.val < xs.length := by have := j.isLt; simp at this; exact this
    exact Fin.ext (hinj i.val j.val hi hj heq)
  have hlen : xs.length = (xs.map f).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnod, List.length_map]
  rw [hlen]
  refine Finset.card_le_card (fun b hb => ?_)
  rw [List.mem_toFinset, List.mem_map] at hb
  cases hb with | _ x hx =>
  cases hx with | _ hxm hfx =>
  rw [<- hfx]
  exact hmem x hxm

/-- `Lemma 4` (`raise2left` of Chistikov & Vyalyi 2020): if a non-empty closing-bracket run
`sliceWord T d p q = List.replicate dLen false` (`dLen >= 1`) is derived inside `[i, p] ++ [p, q)`
at depths contained in `[t1, t2]`, every depth in `[t1, t2]` is uncrossed at `i`, and
`sliceEdges T i p` has width at most `k >= 1`, then there is a non-empty contiguous sub-slice
`[uStart, uEnd)` of `[i, p)` with all depths in `[t1, t2]` and height increase
`(dLen : Int) <= (6 * k : Int) * wordDelta (sliceWord T d uStart uEnd)`. -/
theorem lemma4_raise2left {T : BinTree} {d : TreeDeriv T} {i p q k t1 t2 dLen : Nat}
    (hk : 1 <= k) (hdLen : 1 <= dLen) (ht : t1 <= t2)
    (hip : i <= p) (hpq : p <= q) (hq : q <= (traversal T).length)
    (hwd : edgeSetWidth (sliceEdges T i p) <= k)
    (hrun : sliceWord T d p q = List.replicate dLen false)
    (hbandPQ : forall x, Membership.mem (sliceList T p q) x -> t1 <= x.1.length /\ x.1.length <= t2)
    (hnoCross : forall t, t1 <= t -> t <= t2 -> DepthNotCrossedAt T d i t) :
    Exists (fun uStart : Nat => Exists (fun uEnd : Nat =>
      i <= uStart /\ uStart < uEnd /\ uEnd <= p /\
      (forall x, Membership.mem (sliceList T uStart uEnd) x ->
        t1 <= x.1.length /\ x.1.length <= t2) /\
      (dLen : Int) <= (6 * k : Int) * wordDelta (sliceWord T d uStart uEnd))) := by
  let inBand : Prod (List Bool) Bool -> Bool :=
    fun x => decide (t1 <= x.1.length /\ x.1.length < t1 + (t2 - t1 + 1))
  have hinBand_iff : forall x : Prod (List Bool) Bool,
      inBand x = true <-> t1 <= x.1.length /\ x.1.length <= t2 := by
    intro x
    simp only [inBand, decide_eq_true_eq]
    omega
  -- Step 1: Total balance of inBand elements of sliceList T i p is at least dLen.
  have hsum_ge : (dLen : Int) <= wordDelta (((sliceList T i p).filter inBand).filterMap d.val) := by
    have hPQ_fil : (sliceList T p q).filter inBand = sliceList T p q := by
      rw [List.filter_eq_self]
      intro x hx
      exact (hinBand_iff x).mpr (hbandPQ x hx)
    have hlenPQ : (dLen : Int) = (((sliceList T p q).filter inBand).filterMap d.val).length := by
      rw [hPQ_fil]
      have hsw : (sliceWord T d p q).length = dLen := by rw [hrun, List.length_replicate]
      exact (congrArg (fun n : Nat => (n : Int)) hsw).symm
    rw [hlenPQ, length_filter_range_eq_sum, wordDelta_filter_range_eq_sum]
    refine sum_map_le_sum_map (fun t htmem => ?_)
    rw [List.mem_range'] at htmem
    cases htmem with | _ j hj =>
    cases hj with | _ hj1 hj2 =>
    have ht1 : t1 <= t := by omega
    have ht2 : t <= t2 := by omega
    have htot := d.depth_valid t
    rw [traversal_split4 T hip hpq] at htot
    simp only [List.filter_append, List.filterMap_append] at htot
    refine depth_balance_le htot (hnoCross t ht1 ht2) (fun b hb => ?_)
    have hsub : List.Sublist (((sliceList T p q).filter (fun x => x.1.length == t)).filterMap d.val)
        (sliceWord T d p q) :=
      (List.filter_sublist).filterMap d.val
    have hmemW := hsub.subset hb
    rw [hrun] at hmemW
    exact List.eq_of_mem_replicate hmemW
  -- Step 2: Split sliceList T i p into maximal contiguous inBand runs.
  let Sleft := sliceList T i p
  let runs := bandRunsAux inBand 0 Sleft
  have hSleft_len : Sleft.length = p - i := by
    simp [Sleft, sliceList]; omega
  have hflat : (runs.map Prod.snd).flatten = Sleft.filter inBand :=
    bandRunsAux_flatten inBand 0 Sleft
  have hsum_runs : (dLen : Int) <=
      (runs.map (fun pr => wordDelta (pr.2.filterMap d.val))).sum := by
    have h1 := wordDelta_flatten_filterMap d.val (runs.map Prod.snd)
    rw [hflat, List.map_map] at h1
    have h2 : wordDelta ((Sleft.filter inBand).filterMap d.val) =
        (runs.map (fun pr => wordDelta (pr.2.filterMap d.val))).sum := by
      simpa [Function.comp_def] using h1
    rw [<- h2]
    exact hsum_ge
  -- Step 3: Bound runs.length <= 2 * k + 1 using traversal_adjacent_step and traversalAux_nodup.
  let nonFinal := runs.filter (fun pr => decide (pr.1 + pr.2.length < Sleft.length))
  let finalRuns := runs.filter (fun pr => decide (Not (pr.1 + pr.2.length < Sleft.length)))
  have hruns_len : runs.length = nonFinal.length + finalRuns.length := by
    have h1 := length_filter_add_not runs (fun pr => decide (pr.1 + pr.2.length < Sleft.length))
    have h2 : finalRuns = runs.filter (fun pr => !decide (pr.1 + pr.2.length < Sleft.length)) := by
      dsimp only [finalRuns]
      apply List.filter_congr
      intro pr _
      by_cases h : pr.1 + pr.2.length < Sleft.length
      . simp [h]
      . simp [h]
    dsimp only [nonFinal]
    rw [h2]; omega
  have hends_pw := bandRunsAux_ends_pairwise inBand 0 Sleft
  have hfinal_le : finalRuns.length <= 1 := by
    have hsub : List.Sublist finalRuns runs := List.filter_sublist
    have hpw : (finalRuns.map (fun pr => pr.1 + pr.2.length - 1)).Pairwise (fun a b => a < b) :=
      hends_pw.sublist (hsub.map _)
    cases hf : finalRuns with
    | nil => simp
    | cons r1 rest =>
      cases rest with
      | nil => simp
      | cons r2 rest2 =>
        exfalso
        rw [hf, List.map_cons, List.map_cons, List.pairwise_cons] at hpw
        have hlt : r1.1 + r1.2.length - 1 < r2.1 + r2.2.length - 1 := hpw.1 _ List.mem_cons_self
        have hm1 : Membership.mem finalRuns r1 := by rw [hf]; exact List.mem_cons_self
        have hm2 : Membership.mem finalRuns r2 := by
          rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self
        rw [List.mem_filter, decide_eq_true_eq] at hm1 hm2
        have hb1 := bandRunsAux_bounds inBand 0 Sleft r1.1 r1.2 hm1.1
        have hb2 := bandRunsAux_bounds inBand 0 Sleft r2.1 r2.2 hm2.1
        omega
  have hSleft_nodup : Sleft.Nodup := by
    have hsub : List.Sublist Sleft (traversal T) :=
      (List.take_sublist _ _).trans (List.drop_sublist _ _)
    exact (traversalAux_nodup [] T).sublist hsub
  let badSet : Finset (Prod (List Bool) Bool) :=
    Union.union
      (((sliceEdges T i p).filter (fun e => e.length == t1)).image (fun e => (e, true)))
      (((sliceEdges T i p).filter (fun e => e.length == t2)).image (fun e => (e, false)))
  have hbad_card : badSet.card <= 2 * k := by
    have hu := Finset.card_union_le
      (((sliceEdges T i p).filter (fun e => e.length == t1)).image (fun e => (e, true)))
      (((sliceEdges T i p).filter (fun e => e.length == t2)).image (fun e => (e, false)))
    have h1 := le_trans (Finset.card_image_le (f := fun e : List Bool => (e, true)))
      (le_trans (card_depth_le_edgeSetWidth (S := sliceEdges T i p) t1) hwd)
    have h2 := le_trans (Finset.card_image_le (f := fun e : List Bool => (e, false)))
      (le_trans (card_depth_le_edgeSetWidth (S := sliceEdges T i p) t2) hwd)
    dsimp only [badSet]
    omega
  have hnonFinal_le : nonFinal.length <= 2 * k := by
    refine le_trans ?_ hbad_card
    let f : Prod Nat (List (Prod (List Bool) Bool)) -> Prod (List Bool) Bool :=
      fun pr => Sleft.getD (pr.1 + pr.2.length - 1) ([], false)
    have hsub : List.Sublist nonFinal runs := List.filter_sublist
    have hpw : (nonFinal.map (fun pr => pr.1 + pr.2.length - 1)).Pairwise (fun a b => a < b) :=
      hends_pw.sublist (hsub.map _)
    refine nodup_card_le_of_inj f ?_ ?_
    . intro idx1 idx2 hi1 hi2 heq
      have hmem1 : Membership.mem nonFinal nonFinal[idx1] := List.getElem_mem hi1
      have hmem2 : Membership.mem nonFinal nonFinal[idx2] := List.getElem_mem hi2
      rw [List.mem_filter, decide_eq_true_eq] at hmem1 hmem2
      have hb1 := bandRunsAux_bounds inBand 0 Sleft nonFinal[idx1].1 nonFinal[idx1].2 hmem1.1
      have hb2 := bandRunsAux_bounds inBand 0 Sleft nonFinal[idx2].1 nonFinal[idx2].2 hmem2.1
      have hlt1 : nonFinal[idx1].1 + nonFinal[idx1].2.length - 1 < Sleft.length := by omega
      have hlt2 : nonFinal[idx2].1 + nonFinal[idx2].2.length - 1 < Sleft.length := by omega
      simp only [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
        List.getElem?_eq_getElem hlt2, Option.getD_some] at heq
      have hidxEq : nonFinal[idx1].1 + nonFinal[idx1].2.length - 1 =
          nonFinal[idx2].1 + nonFinal[idx2].2.length - 1 := by
        have hinjS := List.nodup_iff_injective_getElem.mp hSleft_nodup
        have hfin : (Fin.mk (nonFinal[idx1].1 + nonFinal[idx1].2.length - 1) hlt1) =
            (Fin.mk (nonFinal[idx2].1 + nonFinal[idx2].2.length - 1) hlt2) := hinjS heq
        exact congrArg Fin.val hfin
      by_cases hlt12 : idx1 < idx2
      . have hltEnd := (List.pairwise_iff_getElem.mp hpw) idx1 idx2 (by simp; exact hi1)
          (by simp; exact hi2) hlt12
        simp only [List.getElem_map] at hltEnd
        omega
      . by_cases hlt21 : idx2 < idx1
        . have hltEnd := (List.pairwise_iff_getElem.mp hpw) idx2 idx1 (by simp; exact hi2)
            (by simp; exact hi1) hlt21
          simp only [List.getElem_map] at hltEnd
          omega
        . omega
    . intro pr hpr
      rw [List.mem_filter, decide_eq_true_eq] at hpr
      have hb := bandRunsAux_bounds inBand 0 Sleft pr.1 pr.2 hpr.1
      cases hb with | _ hpos h1 =>
      cases h1 with | _ _ h2 =>
      cases h2 with | _ _ h3 =>
      cases h3 with | _ _ h4 =>
      cases h4 with | _ _ hexit =>
      cases hexit (by omega) with | _ a ha =>
      cases ha with | _ b hb' =>
      cases hb' with | _ ha1 hb1 =>
      cases hb1 with | _ hb2 hpab =>
      simp only [Nat.sub_zero] at ha1 hb2
      have hfa : f pr = a := by
        simp only [f, List.getD_eq_getElem?_getD, ha1, Option.getD_some]
      rw [hfa]
      have hlt_a : pr.1 + pr.2.length - 1 < Sleft.length := by omega
      have hlt_b : pr.1 + pr.2.length < Sleft.length := hpr.2
      have hTa : (traversal T)[i + (pr.1 + pr.2.length - 1)]? = some a := by
        have hget : Sleft[pr.1 + pr.2.length - 1]? = (traversal T)[i + (pr.1 + pr.2.length - 1)]? := by
          dsimp only [Sleft, sliceList]
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        rw [<- hget]; exact ha1
      have hTb : (traversal T)[i + (pr.1 + pr.2.length - 1) + 1]? = some b := by
        have hget : Sleft[pr.1 + pr.2.length]? = (traversal T)[i + (pr.1 + pr.2.length)]? := by
          dsimp only [Sleft, sliceList]
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        rw [show i + (pr.1 + pr.2.length - 1) + 1 = i + (pr.1 + pr.2.length) by omega, <- hget]
        exact hb2
      have hstep := traversal_adjacent_step T hTa hTb
      have ha_in := (hinBand_iff a).mp hpab.1
      have hb_out : Not (t1 <= b.1.length /\ b.1.length <= t2) := by
        intro hbin
        have := (hinBand_iff b).mpr hbin
        rw [hpab.2] at this
        cases this
      have ha_mem : Membership.mem (sliceEdges T i p) a.1 := by
        simp only [sliceEdges, List.mem_toFinset, List.mem_map]
        exact Exists.intro a (And.intro (List.mem_of_getElem? ha1) rfl)
      rw [Finset.mem_union]
      rcases hstep with heq | hdown | hup
      . exact False.elim (hb_out (by omega))
      . right
        rw [Finset.mem_image]
        refine Exists.intro a.1 (And.intro ?_ ?_)
        . rw [Finset.mem_filter]
          exact And.intro ha_mem (by simp; omega)
        . cases a with | _ e side =>
          exact Prod.ext rfl hdown.2.symm
      . left
        rw [Finset.mem_image]
        refine Exists.intro a.1 (And.intro ?_ ?_)
        . rw [Finset.mem_filter]
          exact And.intro ha_mem (by simp; omega)
        . cases a with | _ e side =>
          exact Prod.ext rfl hup.2.1.symm
  have hruns_le_6k : runs.length <= 6 * k := by omega
  -- Step 4: Pigeonhole over runs.
  cases sum_pigeonhole_int (by omega : (0 : Int) < (dLen : Int)) hsum_runs with | _ pr hpr =>
  cases hpr with | _ hpr_mem hpr_ge =>
  have hb := bandRunsAux_bounds inBand 0 Sleft pr.1 pr.2 hpr_mem
  cases hb with | _ hpos h1 =>
  cases h1 with | _ _ h2 =>
  cases h2 with | _ hle_len h3 =>
  cases h3 with | _ hslice h4 =>
  cases h4 with | _ hall _ =>
  have hpr_eq : pr.2 = sliceList T (i + pr.1) (i + pr.1 + pr.2.length) := by
    conv_lhs => rw [hslice, Nat.sub_zero]
    exact sliceList_subslice T (i := i) (p := p) (s := pr.1) (len := pr.2.length) hip (by omega)
  refine Exists.intro (i + pr.1) (Exists.intro (i + pr.1 + pr.2.length)
    (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro ?_ ?_)))))
  . intro x hx
    rw [<- hpr_eq] at hx
    exact (hinBand_iff x).mp (hall x hx)
  . have hwd_eq : sliceWord T d (i + pr.1) (i + pr.1 + pr.2.length) = pr.2.filterMap d.val := by
      unfold sliceWord; rw [<- hpr_eq]
    rw [hwd_eq]
    have hdel_pos : 0 <= wordDelta (pr.2.filterMap d.val) := by
      have hlen_pos : (0 : Int) <= (runs.length : Int) := Int.natCast_nonneg _
      by_cases hneg : wordDelta (pr.2.filterMap d.val) < 0
      . have hmul : (runs.length : Int) * wordDelta (pr.2.filterMap d.val) <= 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos hlen_pos (by omega)
        omega
      . omega
    have hmul_le : (runs.length : Int) * wordDelta (pr.2.filterMap d.val) <=
        ((6 * k : Nat) : Int) * wordDelta (pr.2.filterMap d.val) :=
      Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hruns_le_6k) hdel_pos
    simpa [Int.natCast_mul] using le_trans hpr_ge hmul_le

/-! ## Section 3: Ancestor-Trunk Decomposition and Repaired `Lemma 5` / `Lemma 6` -/

private theorem prefix_of_same_target {alpha : Type} {a b e : List alpha}
    (ha : List.IsPrefix a e) (hb : List.IsPrefix b e) (hlen : b.length <= a.length) :
    List.IsPrefix b a := by
  cases ha with | _ sa hsa =>
  cases hb with | _ sb hsb =>
  have heq : b ++ sb = a ++ sa := hsb.trans hsa.symm
  have htake := congrArg (List.take a.length) heq
  rw [List.take_left, List.take_append] at htake
  refine Exists.intro (sb.take (a.length - b.length)) ?_
  rw [List.take_of_length_le hlen] at htake
  exact htake

private theorem not_prefix_diff_bit {pref : List Bool} {b1 b2 : Bool} (hne : Ne b1 b2)
    {e1 e2 : List Bool} (h1 : List.IsPrefix (pref ++ [b1]) e1)
    (h2 : List.IsPrefix (pref ++ [b2]) e2) :
    Not (List.IsPrefix e1 e2) := by
  intro h12
  have h12' := h1.trans h12
  cases h12' with | _ s1 hs1 =>
  cases h2 with | _ s2 hs2 =>
  have heq := hs1.trans hs2.symm
  simp only [List.append_assoc, List.cons_append] at heq
  have heq2 := List.append_cancel_left heq
  injection heq2 with hbit
  exact hne hbit

private theorem traversalAux_ancestor_bracket_one (pref : List Bool) (bit : Bool) (sub : BinTree)
    (ih : forall (idx : Nat) (e : List Bool) (side : Bool) (anc : List Bool),
      (traversalAux (pref ++ [bit]) sub)[idx]? = some (e, side) ->
      List.IsPrefix anc e -> (pref ++ [bit]).length < anc.length ->
      Exists (fun L : Nat => Exists (fun R : Nat =>
        L <= idx /\ idx <= R /\ R < (traversalAux (pref ++ [bit]) sub).length /\
        (traversalAux (pref ++ [bit]) sub)[L]? = some (anc, false) /\
        (traversalAux (pref ++ [bit]) sub)[R]? = some (anc, true) /\
        (forall j p, L < j -> j < R -> (traversalAux (pref ++ [bit]) sub)[j]? = some p ->
          List.IsPrefix anc p.1 /\ anc.length < p.1.length) /\
        (forall j p, (j < L \/ R < j) -> (traversalAux (pref ++ [bit]) sub)[j]? = some p ->
          Not (List.IsPrefix anc p.1)))))
    (idx : Nat) (e : List Bool) (side : Bool) (anc : List Bool)
    (hget : ([(pref ++ [bit], false)] ++ traversalAux (pref ++ [bit]) sub ++
      [(pref ++ [bit], true)])[idx]? = some (e, side))
    (hpre : List.IsPrefix anc e) (hgt : pref.length < anc.length) :
    Exists (fun L : Nat => Exists (fun R : Nat =>
      L <= idx /\ idx <= R /\
      R < ([(pref ++ [bit], false)] ++ traversalAux (pref ++ [bit]) sub ++
        [(pref ++ [bit], true)]).length /\
      ([(pref ++ [bit], false)] ++ traversalAux (pref ++ [bit]) sub ++
        [(pref ++ [bit], true)])[L]? = some (anc, false) /\
      ([(pref ++ [bit], false)] ++ traversalAux (pref ++ [bit]) sub ++
        [(pref ++ [bit], true)])[R]? = some (anc, true) /\
      (forall j p, L < j -> j < R ->
        ([(pref ++ [bit], false)] ++ traversalAux (pref ++ [bit]) sub ++
          [(pref ++ [bit], true)])[j]? = some p ->
        List.IsPrefix anc p.1 /\ anc.length < p.1.length) /\
      (forall j p, (j < L \/ R < j) ->
        ([(pref ++ [bit], false)] ++ traversalAux (pref ++ [bit]) sub ++
          [(pref ++ [bit], true)])[j]? = some p ->
        Not (List.IsPrefix anc p.1)))) := by
  let e0 := pref ++ [bit]
  let mid := traversalAux e0 sub
  let xs := [(e0, false)] ++ mid ++ [(e0, true)]
  have he0Len : e0.length = pref.length + 1 := by simp [e0]
  have hxsLen : xs.length = mid.length + 2 := by simp [xs]
  have hxsLen' : ([(pref ++ [bit], false)] ++ traversalAux (pref ++ [bit]) sub ++
      [(pref ++ [bit], true)]).length = mid.length + 2 := hxsLen
  have hidxLt : idx < xs.length := by
    have := (List.getElem?_eq_some_iff.mp hget)
    cases this with | _ h _ => exact h
  have hePre : List.IsPrefix e0 e := by
    have hmem : Membership.mem xs (e, side) := List.mem_of_getElem? hget
    simp only [xs, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (h1 | h2) | h3
    . injection h1 with he _
      rw [he]
    . exact traversalAux_prefix e0 sub (e, side) h2
    . injection h3 with he _
      rw [he]
  have hancPre : List.IsPrefix e0 anc :=
    prefix_of_same_target hpre hePre (by omega)
  by_cases heqLen : anc.length = e0.length
  . have hancEq : anc = e0 := by
      cases hancPre with | _ s hs =>
      have hs0 : s = [] := by
        have hl := congrArg List.length hs
        simp only [List.length_append] at hl
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hs0; simpa using hs.symm
    subst hancEq
    refine Exists.intro 0 (Exists.intro (mid.length + 1)
      (And.intro (Nat.zero_le _) (And.intro (by omega) (And.intro (by omega)
        (And.intro rfl (And.intro ?_ (And.intro ?_ ?_)))))))
    . change ([(e0, false)] ++ mid ++ [(e0, true)])[mid.length + 1]? = some (e0, true)
      rw [List.getElem?_append_right (by simp), show mid.length + 1 - ([(e0, false)] ++ mid).length = 0 by simp]
      rfl
    . intro j p hj1 hj2 hjp
      change ([(e0, false)] ++ mid ++ [(e0, true)])[j]? = some p at hjp
      rw [List.getElem?_append_left (by simp; omega)] at hjp
      rw [List.getElem?_append_right (by simp; omega)] at hjp
      have hmem : Membership.mem mid p := List.mem_of_getElem? hjp
      exact And.intro (traversalAux_prefix e0 sub p hmem) (traversalAux_length_gt e0 sub p hmem)
    . intro j p hor hjp
      have hlt : j < xs.length := (List.getElem?_eq_some_iff.mp hjp).1
      omega
  . have hancGt : e0.length < anc.length := by
      have := hancPre.length_le; omega
    have heGt : e0.length < e.length := lt_of_lt_of_le hancGt hpre.length_le
    have hidx0 : Ne idx 0 := by
      intro h0; subst h0; simp at hget; rw [<- hget.1] at heGt; dsimp only [e0] at heGt; omega
    have hidxLast : Ne idx (mid.length + 1) := by
      intro hl; subst hl
      have hlast : xs[mid.length + 1]? = some (e0, true) := by
        change ([(e0, false)] ++ mid ++ [(e0, true)])[mid.length + 1]? = some (e0, true)
        rw [List.getElem?_append_right (by simp),
          show mid.length + 1 - ([(e0, false)] ++ mid).length = 0 by simp]
        rfl
      rw [hlast] at hget; injection hget with heq; injection heq with he _
      rw [<- he] at heGt; omega
    have hmidGet : mid[idx - 1]? = some (e, side) := by
      change ([(e0, false)] ++ mid ++ [(e0, true)])[idx]? = some (e, side) at hget
      rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega)] at hget
      simpa using hget
    cases ih (idx - 1) e side anc hmidGet hpre hancGt with | _ L hL =>
    cases hL with | _ R hR =>
    cases hR with | _ h1 hR1 =>
    cases hR1 with | _ h2 hR2 =>
    cases hR2 with | _ h3 hR3 =>
    cases hR3 with | _ h4 hR4 =>
    cases hR4 with | _ h5 hR5 =>
    cases hR5 with | _ h6 h7 =>
    have hRltMid : R < mid.length := h3
    refine Exists.intro (L + 1) (Exists.intro (R + 1)
      (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
    . change ([(e0, false)] ++ mid ++ [(e0, true)])[L + 1]? = some (anc, false)
      rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp)]
      simpa using h4
    . change ([(e0, false)] ++ mid ++ [(e0, true)])[R + 1]? = some (anc, true)
      rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp)]
      simpa using h5
    . intro j p hj1 hj2 hjp
      change ([(e0, false)] ++ mid ++ [(e0, true)])[j]? = some p at hjp
      rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega)] at hjp
      exact h6 (j - 1) p (by omega) (by omega) (by simpa using hjp)
    . intro j p hor hjp
      by_cases hj0 : j = 0
      . subst hj0
        simp at hjp; rw [<- hjp]
        intro hbad; have := hbad.length_le; simp only at this; dsimp only [e0] at hancGt; omega
      . by_cases hjLast : j = mid.length + 1
        . subst hjLast
          have hlast : xs[mid.length + 1]? = some (e0, true) := by
            change ([(e0, false)] ++ mid ++ [(e0, true)])[mid.length + 1]? = some (e0, true)
            rw [List.getElem?_append_right (by simp),
              show mid.length + 1 - ([(e0, false)] ++ mid).length = 0 by simp]
            rfl
          rw [hlast] at hjp; injection hjp with hp; rw [<- hp]
          intro hbad; have := hbad.length_le; simp only at this; omega
        . have hjLt : j < xs.length := (List.getElem?_eq_some_iff.mp hjp).1
          change ([(e0, false)] ++ mid ++ [(e0, true)])[j]? = some p at hjp
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega)] at hjp
          exact h7 (j - 1) p (by omega) (by simpa using hjp)

/-- Ancestor bracketing in `traversalAux pref T`: every prefix `anc` of an edge `e` visited at
index `idx` (with `pref.length < anc.length`) has matching left/right visits `L <= idx <= R`
bracketing strictly the subtree under `anc`. -/
theorem traversalAux_ancestor_bracket (pref : List Bool) (T : BinTree) :
    forall (idx : Nat) (e : List Bool) (side : Bool) (anc : List Bool),
      (traversalAux pref T)[idx]? = some (e, side) ->
      List.IsPrefix anc e -> pref.length < anc.length ->
      Exists (fun L : Nat => Exists (fun R : Nat =>
        L <= idx /\ idx <= R /\ R < (traversalAux pref T).length /\
        (traversalAux pref T)[L]? = some (anc, false) /\
        (traversalAux pref T)[R]? = some (anc, true) /\
        (forall j p, L < j -> j < R -> (traversalAux pref T)[j]? = some p ->
          List.IsPrefix anc p.1 /\ anc.length < p.1.length) /\
        (forall j p, (j < L \/ R < j) -> (traversalAux pref T)[j]? = some p ->
          Not (List.IsPrefix anc p.1)))) := by
  induction T generalizing pref with
  | leaf =>
    intro idx e side anc h _ _
    simp [traversalAux] at h
  | one c ih =>
    intro idx e side anc h hpre hgt
    exact traversalAux_ancestor_bracket_one pref false c (ih (pref ++ [false])) idx e side anc
      h hpre hgt
  | two l r ihl ihr =>
    intro idx e side anc h hpre hgt
    let xsL := [(pref ++ [false], false)] ++ traversalAux (pref ++ [false]) l ++
      [(pref ++ [false], true)]
    let xsR := [(pref ++ [true], false)] ++ traversalAux (pref ++ [true]) r ++
      [(pref ++ [true], true)]
    have hTrav : traversalAux pref (.two l r) = xsL ++ xsR := by
      simp [traversalAux, xsL, xsR, List.append_assoc]
    rw [hTrav] at h
    rw [hTrav]
    have hxsL_pre : forall p, Membership.mem xsL p -> List.IsPrefix (pref ++ [false]) p.1 := by
      intro p hp
      simp only [xsL, List.mem_append, List.mem_singleton] at hp
      rcases hp with (h1 | h2) | h3
      . rw [h1]
      . exact traversalAux_prefix (pref ++ [false]) l p h2
      . rw [h3]
    have hxsR_pre : forall p, Membership.mem xsR p -> List.IsPrefix (pref ++ [true]) p.1 := by
      intro p hp
      simp only [xsR, List.mem_append, List.mem_singleton] at hp
      rcases hp with (h1 | h2) | h3
      . rw [h1]
      . exact traversalAux_prefix (pref ++ [true]) r p h2
      . rw [h3]
    by_cases hleft : idx < xsL.length
    . rw [List.getElem?_append_left hleft] at h
      have heL := hxsL_pre (e, side) (List.mem_of_getElem? h)
      have hancL : List.IsPrefix (pref ++ [false]) anc :=
        prefix_of_same_target hpre heL (by simp; omega)
      cases traversalAux_ancestor_bracket_one pref false l (ihl (pref ++ [false])) idx e side anc
          h hpre hgt with | _ L hL =>
      cases hL with | _ R hR =>
      cases hR with | _ h1 hR1 =>
      cases hR1 with | _ h2 hR2 =>
      cases hR2 with | _ h3 hR3 =>
      cases hR3 with | _ h4 hR4 =>
      cases hR4 with | _ h5 hR5 =>
      cases hR5 with | _ h6 h7 =>
      have hlenL : ([(pref ++ [false], false)] ++ traversalAux (pref ++ [false]) l ++
          [(pref ++ [false], true)]).length = xsL.length := rfl
      refine Exists.intro L (Exists.intro R
        (And.intro h1 (And.intro h2 (And.intro (by simp [List.length_append]; omega)
          (And.intro (by rw [List.getElem?_append_left (by omega)]; exact h4)
            (And.intro (by rw [List.getElem?_append_left (by omega)]; exact h5)
              (And.intro ?_ ?_)))))))
      . intro j p hj1 hj2 hjp
        rw [List.getElem?_append_left (by omega)] at hjp
        exact h6 j p hj1 hj2 hjp
      . intro j p hor hjp
        by_cases hjL : j < xsL.length
        . rw [List.getElem?_append_left hjL] at hjp
          exact h7 j p hor hjp
        . rw [List.getElem?_append_right (by omega)] at hjp
          exact not_prefix_diff_bit Bool.false_ne_true hancL (hxsR_pre p (List.mem_of_getElem? hjp))
    . rw [List.getElem?_append_right (by omega)] at h
      have heR := hxsR_pre (e, side) (List.mem_of_getElem? h)
      have hancR : List.IsPrefix (pref ++ [true]) anc :=
        prefix_of_same_target hpre heR (by simp; omega)
      cases traversalAux_ancestor_bracket_one pref true r (ihr (pref ++ [true]))
          (idx - xsL.length) e side anc h hpre hgt with | _ L hL =>
      cases hL with | _ R hR =>
      cases hR with | _ h1 hR1 =>
      cases hR1 with | _ h2 hR2 =>
      cases hR2 with | _ h3 hR3 =>
      cases hR3 with | _ h4 hR4 =>
      cases hR4 with | _ h5 hR5 =>
      cases hR5 with | _ h6 h7 =>
      refine Exists.intro (xsL.length + L) (Exists.intro (xsL.length + R)
        (And.intro (by omega) (And.intro (by omega) (And.intro (by simp; omega)
          (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
      . rw [List.getElem?_append_right (by omega), show xsL.length + L - xsL.length = L by omega]
        exact h4
      . rw [List.getElem?_append_right (by omega), show xsL.length + R - xsL.length = R by omega]
        exact h5
      . intro j p hj1 hj2 hjp
        rw [List.getElem?_append_right (by omega)] at hjp
        exact h6 (j - xsL.length) p (by omega) (by omega) hjp
      . intro j p hor hjp
        by_cases hjL : j < xsL.length
        . rw [List.getElem?_append_left hjL] at hjp
          exact not_prefix_diff_bit Bool.false_ne_true.symm hancR (hxsL_pre p (List.mem_of_getElem? hjp))
        . rw [List.getElem?_append_right (by omega)] at hjp
          exact h7 (j - xsL.length) p (by omega) hjp

/-- Ancestor bracketing in `traversal T`. -/
theorem traversal_ancestor_bracket (T : BinTree) {idx : Nat} {e : List Bool} {side : Bool}
    {anc : List Bool} (hget : (traversal T)[idx]? = some (e, side))
    (hpre : List.IsPrefix anc e) (hpos : 0 < anc.length) :
    Exists (fun L : Nat => Exists (fun R : Nat =>
      L <= idx /\ idx <= R /\ R < (traversal T).length /\
      (traversal T)[L]? = some (anc, false) /\
      (traversal T)[R]? = some (anc, true) /\
      (forall j p, L < j -> j < R -> (traversal T)[j]? = some p ->
        List.IsPrefix anc p.1 /\ anc.length < p.1.length) /\
      (forall j p, (j < L \/ R < j) -> (traversal T)[j]? = some p ->
        Not (List.IsPrefix anc p.1)))) :=
  traversalAux_ancestor_bracket [] T idx e side anc hget hpre hpos

/-- Additivity of `sliceWord` length under splitting at an intermediate traversal index. -/
theorem sliceWord_split_len (T : BinTree) (d : TreeDeriv T) {a b c : Nat}
    (hab : a <= b) (hbc : b <= c) :
    (sliceWord T d a c).length = (sliceWord T d a b).length + (sliceWord T d b c).length := by
  have hS : sliceList T a c = sliceList T a b ++ sliceList T b c := by
    unfold sliceList
    have h1 := List.take_append_drop (b - a) ((traversal T).drop a)
    have h2 := congrArg (List.take (c - a)) h1
    rw [List.take_append, List.take_take, min_eq_right (by omega), List.length_take] at h2
    by_cases hlen : b - a <= ((traversal T).drop a).length
    . rw [min_eq_left hlen, List.drop_drop, show a + (b - a) = b by omega,
        show c - a - (b - a) = c - b by omega] at h2
      exact h2.symm
    . have hge : ((traversal T).drop a).length <= b - a := by omega
      have hgeC : ((traversal T).drop a).length <= c - a := by omega
      have hgeB : ((traversal T).drop b).length = 0 := by simp at hge; simp; omega
      have hdb : (traversal T).drop b = [] := List.eq_nil_of_length_eq_zero hgeB
      rw [List.take_of_length_le hgeC, List.take_of_length_le hge, hdb, List.take_nil,
        List.append_nil]
  unfold sliceWord
  rw [hS, List.filterMap_append, List.length_append]

/-- Derived slice word length never exceeds the traversal slice span `b - a`. -/
theorem sliceWord_length_le_len (T : BinTree) (d : TreeDeriv T) (a b : Nat) :
    (sliceWord T d a b).length <= b - a := by
  unfold sliceWord sliceList
  refine le_trans (List.length_filterMap_le d.val _) ?_
  exact List.length_take_le _ _

/-- Edge-set monotonicity under containment of traversal slices. -/
theorem sliceEdges_subset_of_subslice (T : BinTree) {a1 b1 a2 b2 : Nat}
    (h1 : a2 <= a1) (h2 : b1 <= b2) :
    sliceEdges T a1 b1 <= sliceEdges T a2 b2 := by
  intro e he
  simp only [sliceEdges, List.mem_toFinset, List.mem_map] at he
  simp only [sliceEdges, List.mem_toFinset, List.mem_map]
  cases he with | _ p hp =>
  cases hp with | _ hpm hpe =>
  refine Exists.intro p (And.intro ?_ hpe)
  cases List.mem_iff_getElem?.mp hpm with | _ r hr =>
  have hrLt : r < b1 - a1 := by
    have hlt := (List.getElem?_eq_some_iff.mp hr).1
    simp only [sliceList, List.length_take, List.length_drop] at hlt
    omega
  simp only [sliceList, List.getElem?_take_of_lt hrLt, List.getElem?_drop] at hr
  have hmem2 : (sliceList T a2 b2)[a1 - a2 + r]? = some p := by
    dsimp only [sliceList]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    rw [show a2 + (a1 - a2 + r) = a1 + r by omega]
    exact hr
  exact List.mem_of_getElem? hmem2

/-- Indexing into `sliceList T a b` shifts indices by `a` inside `traversal T`. -/
theorem sliceList_getElem_eq (T : BinTree) {a b r : Nat}
    (hr : r < b - a) :
    (sliceList T a b)[r]? = (traversal T)[a + r]? := by
  dsimp only [sliceList]
  rw [List.getElem?_take_of_lt hr, List.getElem?_drop]

private theorem edgeSetWidth_le_pred_of_witness {F G : Finset (List Bool)} {k : Nat}
    (hsub : F <= G) (hG : edgeSetWidth G <= k)
    (hwit : forall t, (Exists (fun e => Membership.mem F e /\ e.length = t)) ->
      Exists (fun e0 => Membership.mem G e0 /\ Not (Membership.mem F e0) /\ e0.length = t)) :
    edgeSetWidth F <= k - 1 := by
  refine edgeSetWidth_le_of_forall (fun t => ?_)
  by_cases hempty : (F.filter (fun e => e.length == t)).card = 0
  . omega
  . have hpos : 0 < (F.filter (fun e => e.length == t)).card := Nat.pos_of_ne_zero hempty
    cases Finset.card_pos.mp hpos with | _ e he =>
    rw [Finset.mem_filter] at he
    have helen : e.length = t := by simpa [beq_iff_eq] using he.2
    cases hwit t (Exists.intro e (And.intro he.1 helen)) with | _ e0 he0 =>
    cases he0 with | _ he0G he0' =>
    cases he0' with | _ he0nF he0len =>
    have hssub : insert e0 (F.filter (fun x => x.length == t)) <=
        G.filter (fun x => x.length == t) := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | hxF
      . exact And.intro he0G (by simp [he0len])
      . rw [Finset.mem_filter] at hxF
        exact And.intro (hsub hxF.1) hxF.2
    have hnotmem : Not (Membership.mem (F.filter (fun x => x.length == t)) e0) := by
      intro hmem; rw [Finset.mem_filter] at hmem; exact he0nF hmem.1
    have hcard := Finset.card_le_card hssub
    rw [Finset.card_insert_of_notMem hnotmem] at hcard
    have hGle := le_trans (card_depth_le_edgeSetWidth (S := G) t) hG
    omega

/-- Repaired `Lemma 5` (`app:branches-dist0` of Chistikov & Vyalyi 2020): in a traversal slice
`sliceList T i m1` of width at most `k` whose last entry `(traversal T)[m1 - 1]` achieves the
maximum depth in the slice, any two indices `i <= xIdx <= yIdx < m1` visiting edges of equal depth
satisfy `(sliceWord T d xIdx (yIdx + 1)).length <= 2 * (k - 1) * maxFactorWidthLen W (k - 1) + 2`.
This ancestor-trunk decomposition handles `b_0` and final trunk tails uniformly without undefined
`t_max^{(0)}` or trunk-tail overflow. -/
theorem lemma5_overlap_dist_le {T : BinTree} {d : TreeDeriv T} {W : List Bool}
    {i m1 k xIdx yIdx : Nat}
    (hdw : derivWord T d = W) (him : i < m1) (hm1 : m1 <= (traversal T).length)
    (hwd : edgeSetWidth (sliceEdges T i m1) <= k)
    (hmaxD : forall j : Nat, i <= j -> j < m1 -> (hj : j < (traversal T).length) ->
      ((traversal T)[j]'hj).1.length <= ((traversal T)[m1 - 1]'(by omega)).1.length)
    (hx_ge : i <= xIdx) (hxy : xIdx <= yIdx) (hy_lt : yIdx < m1)
    (hdepthEq : ((traversal T)[xIdx]'(by omega)).1.length =
      ((traversal T)[yIdx]'(by omega)).1.length) :
    (sliceWord T d xIdx (yIdx + 1)).length <= 2 * (k - 1) * maxFactorWidthLen W (k - 1) + 2 := by
  classical
  let eDeep := ((traversal T)[m1 - 1]'(by omega)).1
  let sideDeep := ((traversal T)[m1 - 1]'(by omega)).2
  let dMax := eDeep.length
  let tStar := ((traversal T)[xIdx]'(by omega)).1.length
  have htStar_le : tStar <= dMax := hmaxD xIdx hx_ge (by omega) (by omega)
  have htStar_pos : 1 <= tStar :=
    traversalAux_length_gt [] T _ (List.getElem_mem (by omega : xIdx < (traversal T).length))
  -- Minimum depth t0 in sliceList T i m1.
  have hS1_ne : Ne (sliceList T i m1) [] := by
    intro h0
    have hl := congrArg List.length h0
    simp only [sliceList, List.length_take, List.length_drop, List.length_nil] at hl
    omega
  have hexMin : Exists (fun t0 : Nat =>
      (Exists (fun j0 : Nat => i <= j0 /\ j0 < m1 /\
        Exists (fun hj0 : j0 < (traversal T).length => ((traversal T)[j0]'hj0).1.length = t0))) /\
      (forall j : Nat, i <= j -> j < m1 -> (hj : j < (traversal T).length) ->
        t0 <= ((traversal T)[j]'hj).1.length)) := by
    have haux : forall (n : Nat), Exists (fun t0 : Nat =>
        (Exists (fun j0 : Nat => i <= j0 /\ j0 < i + (n + 1) /\
          Exists (fun hj0 : j0 < (traversal T).length => ((traversal T)[j0]'hj0).1.length = t0))) /\
        (forall j : Nat, i <= j -> j < i + (n + 1) -> (hj : j < (traversal T).length) ->
          t0 <= ((traversal T)[j]'hj).1.length)) := by
      intro n
      induction n with
      | zero =>
        refine Exists.intro ((traversal T)[i]'(by omega)).1.length
          (And.intro (Exists.intro i (And.intro le_rfl (And.intro (by omega)
            (Exists.intro (by omega) rfl)))) ?_)
        intro j hj1 hj2 hj
        have : j = i := by omega
        subst this; exact le_rfl
      | succ n' ih =>
        cases ih with | _ t0 ht0 =>
        cases ht0 with | _ hex hall =>
        by_cases hbound : i + n' + 1 < (traversal T).length
        . let tNew := ((traversal T)[i + n' + 1]'hbound).1.length
          by_cases hle : t0 <= tNew
          . refine Exists.intro t0 (And.intro ?_ ?_)
            . cases hex with | _ j0 hj0 =>
              cases hj0 with | _ h1 h2 =>
              cases h2 with | _ h2' h3 =>
              exact Exists.intro j0 (And.intro h1 (And.intro (by omega) h3))
            . intro j hj1 hj2 hj
              by_cases hlt : j < i + (n' + 1)
              . exact hall j hj1 hlt hj
              . have hjeq : j = i + n' + 1 := by omega
                subst hjeq; exact hle
          . refine Exists.intro tNew (And.intro ?_ ?_)
            . exact Exists.intro (i + n' + 1) (And.intro (by omega) (And.intro (by omega)
                (Exists.intro hbound rfl)))
            . intro j hj1 hj2 hj
              by_cases hlt : j < i + (n' + 1)
              . have := hall j hj1 hlt hj; omega
              . have hjeq : j = i + n' + 1 := by omega
                subst hjeq; exact le_rfl
        . refine Exists.intro t0 (And.intro ?_ ?_)
          . cases hex with | _ j0 hj0 =>
            cases hj0 with | _ h1 h2 =>
            cases h2 with | _ h2' h3 =>
            exact Exists.intro j0 (And.intro h1 (And.intro (by omega) h3))
          . intro j hj1 hj2 hj
            exact hall j hj1 (by omega) hj
    have hres := haux (m1 - i - 1)
    have heq : i + (m1 - i - 1 + 1) = m1 := by omega
    rw [heq] at hres
    exact hres
  cases hexMin with | _ t0 ht0 =>
  cases ht0 with | _ ht0_ex ht0_min =>
  have ht0_le_tStar : t0 <= tStar := ht0_min xIdx hx_ge (by omega) (by omega)
  have ht0_pos : 1 <= t0 := by
    cases ht0_ex with | _ j0 hj0 =>
    cases hj0 with | _ _ h2 =>
    cases h2 with | _ _ h3 =>
    cases h3 with | _ hj0' heq =>
    rw [<- heq]
    exact traversalAux_length_gt [] T _ (List.getElem_mem hj0')
  -- Bracket each ancestor anc(t) = eDeep.take t for 1 <= t <= dMax.
  have hbr : forall t : Nat, 1 <= t -> t <= dMax ->
      Exists (fun L : Nat => Exists (fun R : Nat =>
        L <= m1 - 1 /\ m1 - 1 <= R /\ R < (traversal T).length /\
        (traversal T)[L]? = some (eDeep.take t, false) /\
        (traversal T)[R]? = some (eDeep.take t, true) /\
        (forall j p, L < j -> j < R -> (traversal T)[j]? = some p ->
          List.IsPrefix (eDeep.take t) p.1 /\ t < p.1.length) /\
        (forall j p, (j < L \/ R < j) -> (traversal T)[j]? = some p ->
          Not (List.IsPrefix (eDeep.take t) p.1)))) := by
    intro t ht1 ht2
    have hpre : List.IsPrefix (eDeep.take t) eDeep := List.take_prefix t eDeep
    have hlen : (eDeep.take t).length = t := List.length_take_of_le ht2
    have hget : (traversal T)[m1 - 1]? = some (eDeep, sideDeep) :=
      List.getElem?_eq_getElem (by omega)
    cases traversal_ancestor_bracket T hget hpre (by omega) with | _ L hL =>
    cases hL with | _ R hR =>
    rw [hlen] at hR
    exact Exists.intro L (Exists.intro R hR)
  let L_anc : Nat -> Nat := fun t =>
    if ht : 1 <= t /\ t <= dMax then Classical.choose (hbr t ht.1 ht.2) else 0
  let R_anc : Nat -> Nat := fun t =>
    if ht : 1 <= t /\ t <= dMax then
      Classical.choose (Classical.choose_spec (hbr t ht.1 ht.2)) else 0
  have hLR_spec : forall t : Nat, 1 <= t -> t <= dMax ->
      L_anc t <= m1 - 1 /\ m1 - 1 <= R_anc t /\ R_anc t < (traversal T).length /\
      (traversal T)[L_anc t]? = some (eDeep.take t, false) /\
      (traversal T)[R_anc t]? = some (eDeep.take t, true) /\
      (forall j p, L_anc t < j -> j < R_anc t -> (traversal T)[j]? = some p ->
        List.IsPrefix (eDeep.take t) p.1 /\ t < p.1.length) /\
      (forall j p, (j < L_anc t \/ R_anc t < j) -> (traversal T)[j]? = some p ->
        Not (List.IsPrefix (eDeep.take t) p.1)) := by
    intro t ht1 ht2
    have ht : 1 <= t /\ t <= dMax := And.intro ht1 ht2
    dsimp only [L_anc, R_anc]
    simp only [ht]
    exact Classical.choose_spec (Classical.choose_spec (hbr t ht1 ht2))
  -- Handle the trivial case L_anc dMax < i (slice has length 1).
  by_cases hLdMax_lt : L_anc dMax < i
  . have hspecD := hLR_spec dMax (by omega) le_rfl
    have hi_eq : i = m1 - 1 := by
      by_cases hlt : i < m1 - 1
      . exfalso
        have hgt := (hspecD.2.2.2.2.2.1 i ((traversal T)[i]'(by omega))
          hLdMax_lt (by omega) (List.getElem?_eq_getElem (by omega))).2
        have hle : ((traversal T)[i]'(by omega)).1.length <= dMax := hmaxD i le_rfl (by omega) (by omega)
        omega
      . omega
    have hlen1 := sliceWord_length_le_len T d xIdx (yIdx + 1)
    omega
  -- Now i <= L_anc dMax <= m1 - 1, and in fact i <= L_anc t for ALL t0 <= t <= dMax.
  have hL_ge_i : forall t : Nat, t0 <= t -> t <= dMax -> i <= L_anc t := by
    intro t ht1 ht2
    by_cases htd : t = dMax
    . subst htd; omega
    . by_cases hlt : L_anc t < i
      . exfalso
        have hsp := hLR_spec t (by omega) ht2
        have hRm : m1 - 1 < R_anc t := by
          by_cases heq : m1 - 1 = R_anc t
          . have h1 : (traversal T)[m1 - 1]? = some (eDeep, sideDeep) :=
              List.getElem?_eq_getElem (by omega)
            rw [<- heq, h1] at hsp
            injection hsp.2.2.2.2.1 with hpair
            injection hpair with heqE _
            have hl := congrArg List.length heqE
            rw [List.length_take_of_le ht2] at hl
            omega
          . omega
        cases ht0_ex with | _ j0 hj0 =>
        cases hj0 with | _ hj01 hj02 =>
        cases hj02 with | _ hj03 hj04 =>
        cases hj04 with | _ hj0lt hj0eq =>
        have hgt := (hsp.2.2.2.2.2.1 j0 ((traversal T)[j0]'hj0lt)
          (by omega) (by omega) (List.getElem?_eq_getElem hj0lt)).2
        omega
      . omega
  have hR_gt_m1 : forall t : Nat, t0 <= t -> t < dMax -> m1 - 1 < R_anc t := by
    intro t ht1 ht2
    have hsp := hLR_spec t (by omega) (by omega)
    by_cases heq : m1 - 1 = R_anc t
    . exfalso
      have h1 : (traversal T)[m1 - 1]? = some (eDeep, sideDeep) :=
        List.getElem?_eq_getElem (by omega)
      rw [<- heq, h1] at hsp
      injection hsp.2.2.2.2.1 with hpair
      injection hpair with heqE _
      have hl := congrArg List.length heqE
      rw [List.length_take_of_le (by omega)] at hl
      omega
    . omega
  have hL_strict : forall t1 t2 : Nat, t0 <= t1 -> t1 < t2 -> t2 <= dMax ->
      L_anc t1 < L_anc t2 := by
    intro t1 t2 ht1 hlt ht2
    have hsp1 := hLR_spec t1 (by omega) (by omega)
    have hsp2 := hLR_spec t2 (by omega) ht2
    have hpre12 : List.IsPrefix (eDeep.take t1) (eDeep.take t2) := by
      have h1 : (eDeep.take t2).take t1 = eDeep.take t1 := by
        rw [List.take_take, min_eq_left (by omega)]
      rw [<- h1]
      exact List.take_prefix t1 (eDeep.take t2)
    have hnotOut : Not (L_anc t2 < L_anc t1 \/ R_anc t1 < L_anc t2) := fun hor =>
      hsp1.2.2.2.2.2.2 (L_anc t2) (eDeep.take t2, false) hor hsp2.2.2.2.1 hpre12
    have hne : Ne (L_anc t1) (L_anc t2) := by
      intro heq
      rw [heq] at hsp1
      rw [hsp1.2.2.2.1] at hsp2
      injection hsp2.2.2.2.1 with hpair
      injection hpair with heqE _
      have hl := congrArg List.length heqE
      rw [List.length_take_of_le (by omega), List.length_take_of_le ht2] at hl
      omega
    omega
  have hm1_le_LdMax : m1 <= L_anc dMax + 2 := by
    have hsp := hLR_spec dMax (by omega) le_rfl
    by_cases hgt : L_anc dMax + 2 < m1
    . exfalso
      have h1 : (traversal T)[L_anc dMax + 1]? =
          some ((traversal T)[L_anc dMax + 1]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      have hgtD := (hsp.2.2.2.2.2.1 (L_anc dMax + 1) _ (by omega) (by omega) h1).2
      have hleD : ((traversal T)[L_anc dMax + 1]'(by omega)).1.length <= dMax :=
        hmaxD (L_anc dMax + 1) (by have := hL_ge_i dMax (by omega) le_rfl; omega) (by omega)
          (by omega)
      omega
    . omega
  -- For any t in [t0, dMax], eDeep.take t is in sliceEdges T i m1.
  have hanc_mem : forall t : Nat, t0 <= t -> t <= dMax ->
      Membership.mem (sliceEdges T i m1) (eDeep.take t) := by
    intro t ht1 ht2
    have hsp := hLR_spec t (by omega) ht2
    have hge := hL_ge_i t ht1 ht2
    have hget : (sliceList T i m1)[L_anc t - i]? = some (eDeep.take t, false) := by
      rw [sliceList_getElem_eq T (by omega), show i + (L_anc t - i) = L_anc t by omega]
      exact hsp.2.2.2.1
    simp only [sliceEdges, List.mem_toFinset, List.mem_map]
    exact Exists.intro (eDeep.take t, false) (And.intro (List.mem_of_getElem? hget) rfl)
  -- For any j in [i, m1), if j > L_anc t (t < dMax), depth(j) > t.
  have hdepth_gt_after_L : forall (t j : Nat), t0 <= t -> t < dMax ->
      L_anc t < j -> j < m1 -> (hj : j < (traversal T).length) ->
      t < ((traversal T)[j]'hj).1.length := by
    intro t j ht1 ht2 hlj hjm hj
    have hsp := hLR_spec t (by omega) (by omega)
    have hRm := hR_gt_m1 t ht1 ht2
    exact (hsp.2.2.2.2.2.1 j _ hlj (by omega) (List.getElem?_eq_getElem hj)).2
  -- Case 1: L_anc tStar <= xIdx (distance <= 2).
  by_cases hxGeL : L_anc tStar <= xIdx
  . by_cases htd : tStar = dMax
    . rw [htd] at hxGeL
      have hlen := sliceWord_length_le_len T d xIdx (yIdx + 1)
      omega
    . have hy_le : yIdx <= L_anc tStar := by
        by_cases hgt : L_anc tStar < yIdx
        . exfalso
          have h := hdepth_gt_after_L tStar yIdx ht0_le_tStar (by omega) hgt hy_lt (by omega)
          omega
        . omega
      have hlen := sliceWord_length_le_len T d xIdx (yIdx + 1)
      omega
  -- Case 2: xIdx < L_anc tStar.
  have hxLtL : xIdx < L_anc tStar := by omega
  -- Note k >= 2 because xIdx < L_anc tStar gives an edge at depth tStar distinct from anc(tStar).
  have hxNotAnc : Not (List.IsPrefix (eDeep.take tStar) ((traversal T)[xIdx]'(by omega)).1) := by
    have hsp := hLR_spec tStar (by omega) htStar_le
    exact hsp.2.2.2.2.2.2 xIdx _ (Or.inl hxLtL) (List.getElem?_eq_getElem (by omega))
  have hk2 : 2 <= k := by
    have hne : Ne ((traversal T)[xIdx]'(by omega)).1 (eDeep.take tStar) := by
      intro heq; apply hxNotAnc; rw [heq]
    have hxMem : Membership.mem (sliceEdges T i m1) ((traversal T)[xIdx]'(by omega)).1 := by
      have hget : (sliceList T i m1)[xIdx - i]? = some ((traversal T)[xIdx]'(by omega)) := by
        rw [sliceList_getElem_eq T (by omega), show i + (xIdx - i) = xIdx by omega]
        exact List.getElem?_eq_getElem (by omega)
      simp only [sliceEdges, List.mem_toFinset, List.mem_map]
      exact Exists.intro _ (And.intro (List.mem_of_getElem? hget) rfl)
    have hsub2 : ({((traversal T)[xIdx]'(by omega)).1, eDeep.take tStar} : Finset (List Bool)) <=
        (sliceEdges T i m1).filter (fun e => e.length == tStar) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [Finset.mem_filter]
      rcases he with rfl | rfl
      . exact And.intro hxMem (by simp [tStar])
      . exact And.intro (hanc_mem tStar ht0_le_tStar htStar_le)
          (by simp [List.length_take_of_le htStar_le])
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_pair hne] at hc
    have hle := le_trans (card_depth_le_edgeSetWidth (S := sliceEdges T i m1) tStar) hwd
    omega
  -- Find the branch B_start = [bStart, L_anc sLo) containing xIdx.
  have hexBranch : Exists (fun sLo : Nat => Exists (fun bStart : Nat =>
      t0 <= sLo /\ sLo <= tStar /\ i <= bStart /\ bStart <= xIdx /\ xIdx < L_anc sLo /\
      (forall j, bStart <= j -> j < L_anc sLo -> (hj : j < (traversal T).length) ->
        sLo <= ((traversal T)[j]'hj).1.length) /\
      (Exists (fun jLo : Nat => bStart <= jLo /\ jLo < L_anc sLo /\
        Exists (fun hjLo : jLo < (traversal T).length =>
          ((traversal T)[jLo]'hjLo).1.length = sLo))))) := by
    by_cases hxLt0 : xIdx < L_anc t0
    . refine Exists.intro t0 (Exists.intro i
        (And.intro le_rfl (And.intro ht0_le_tStar (And.intro le_rfl
          (And.intro hx_ge (And.intro hxLt0 (And.intro ?_ ?_)))))))
      . intro j hj1 hj2 hj
        have hLt0_le := (hLR_spec t0 (by omega) (by omega)).1
        exact ht0_min j hj1 (by omega) hj
      . have hi_lt : i < L_anc t0 := by omega
        have hprev_lt : L_anc t0 - 1 < (traversal T).length := by
          have := (hLR_spec t0 (by omega) (by omega)).1; omega
        have hsp0 := hLR_spec t0 (by omega) (by omega)
        have hstep := traversal_adjacent_step T
          (a := (traversal T)[L_anc t0 - 1]'hprev_lt)
          (b := (eDeep.take t0, false))
          (List.getElem?_eq_getElem hprev_lt)
          (by rw [show L_anc t0 - 1 + 1 = L_anc t0 by omega]; exact hsp0.2.2.2.1)
        have hlen0 : (eDeep.take t0).length = t0 := List.length_take_of_le (by omega)
        have hmin0 := ht0_min (L_anc t0 - 1) (by omega) (by omega) hprev_lt
        refine Exists.intro (L_anc t0 - 1)
          (And.intro (by omega) (And.intro (by omega) (Exists.intro hprev_lt ?_)))
        rcases hstep with hs | hs | hs
        . rw [hlen0] at hs; exact hs
        . rw [hlen0] at hs; omega
        . cases hs.2.2
    . -- xIdx >= L_anc t0 and xIdx < L_anc tStar, so find largest s0 in [t0, tStar) with L_anc s0 < xIdx.
      have hfind : forall (d : Nat), t0 + d <= tStar -> L_anc (t0 + d) <= xIdx ->
          Exists (fun s0 : Nat => t0 + d <= s0 /\ s0 < tStar /\ L_anc s0 < xIdx /\ xIdx < L_anc (s0 + 1)) := by
        intro d
        have hrec : forall (rem : Nat) (s : Nat), s + rem = tStar -> t0 <= s -> L_anc s <= xIdx ->
            Exists (fun s0 : Nat => s <= s0 /\ s0 < tStar /\ L_anc s0 < xIdx /\ xIdx < L_anc (s0 + 1)) := by
          intro rem
          induction rem with
          | zero =>
            intro s hs _ hle
            have hst : s = tStar := by omega
            rw [hst] at hle; omega
          | succ rem' ih =>
            intro s hs hst0 hle
            have hne : Ne (L_anc s) xIdx := by
              intro heq
              have hsp := hLR_spec s (by omega) (by omega)
              have hget := hsp.2.2.2.1
              rw [heq, List.getElem?_eq_getElem (by omega)] at hget
              injection hget with hpair
              have hl := congrArg (fun p : Prod (List Bool) Bool => p.1.length) hpair
              simp only [List.length_take_of_le (by omega : s <= dMax)] at hl
              omega
            by_cases hnext : L_anc (s + 1) <= xIdx
            . cases ih (s + 1) (by omega) (by omega) hnext with | _ s0 hs0 =>
              exact Exists.intro s0 (And.intro (by omega) hs0.2)
            . exact Exists.intro s (And.intro le_rfl (And.intro (by omega) (And.intro (by omega) (by omega))))
        intro hle1 hle2
        exact hrec (tStar - (t0 + d)) (t0 + d) (by omega) (by omega) hle2
      cases hfind 0 (by omega) (by simp; omega) with | _ s0 hs0 =>
      cases hs0 with | _ hs0_ge hs0' =>
      cases hs0' with | _ hs0_lt hs0'' =>
      cases hs0'' with | _ hLs0_lt hx_lt_s1 =>
      have hs0_ge' : t0 <= s0 := by omega
      have hLs0_ge_i : i <= L_anc s0 := hL_ge_i s0 hs0_ge' (by omega)
      refine Exists.intro (s0 + 1) (Exists.intro (L_anc s0 + 1)
        (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
          (And.intro (by omega) (And.intro hx_lt_s1 (And.intro ?_ ?_)))))))
      . intro j hj1 hj2 hj
        have hLm1 := (hLR_spec (s0 + 1) (by omega) (by omega)).1
        have hgt := hdepth_gt_after_L s0 j hs0_ge' (by omega) (by omega) (by omega) hj
        omega
      . have hnext_lt : L_anc s0 + 1 < (traversal T).length := by
          have := (hLR_spec (s0 + 1) (by omega) (by omega)).1; omega
        have hsp := hLR_spec s0 (by omega) (by omega)
        have hstep := traversal_adjacent_step T
          (a := (eDeep.take s0, false))
          (b := (traversal T)[L_anc s0 + 1]'hnext_lt)
          hsp.2.2.2.1 (List.getElem?_eq_getElem hnext_lt)
        have hlen := List.length_take_of_le (by omega : s0 <= dMax)
        have hLm1 := (hLR_spec (s0 + 1) (by omega) (by omega)).1
        have hgt := hdepth_gt_after_L s0 (L_anc s0 + 1) hs0_ge' (by omega) (by omega) (by omega) hnext_lt
        refine Exists.intro (L_anc s0 + 1)
          (And.intro le_rfl (And.intro (by omega) (Exists.intro hnext_lt ?_)))
        rcases hstep with hs | hs | hs
        . rw [hlen] at hs; omega
        . rw [hlen] at hs; omega
        . cases hs.2.1
  cases hexBranch with | _ sLo hsLo =>
  cases hsLo with | _ bStart hbS =>
  cases hbS with | _ hsLo_ge hbS1 =>
  cases hbS1 with | _ hsLo_le hbS2 =>
  cases hbS2 with | _ hbStart_ge hbS3 =>
  cases hbS3 with | _ hbStart_le hbS4 =>
  cases hbS4 with | _ hx_lt_LsLo hbS5 =>
  cases hbS5 with | _ hBstart_ge hBstart_hit =>
  -- Helper: any subslice of [bStart, L_anc sLo) has width <= k - 1.
  have hBstart_width : forall a b : Nat, bStart <= a -> a <= b -> b <= L_anc sLo ->
      edgeSetWidth (sliceEdges T a b) <= k - 1 := by
    intro a b ha hab hb
    have hLsLo_le := (hLR_spec sLo (by omega) (by omega)).1
    refine edgeSetWidth_le_pred_of_witness
      (sliceEdges_subset_of_subslice T (by omega) (by omega)) hwd (fun t ht => ?_)
    cases ht with | _ e he =>
    cases he with | _ heMem helen =>
    simp only [sliceEdges, List.mem_toFinset, List.mem_map] at heMem
    cases heMem with | _ p hp =>
    cases hp with | _ hpm hpe =>
    cases List.mem_iff_getElem?.mp hpm with | _ r hr =>
    have hrLt : r < b - a := by
      have hlt := (List.getElem?_eq_some_iff.mp hr).1
      simp only [sliceList, List.length_take, List.length_drop] at hlt; omega
    rw [sliceList_getElem_eq T hrLt] at hr
    have hj_lt : a + r < (traversal T).length := by omega
    rw [List.getElem?_eq_getElem hj_lt] at hr
    injection hr with hpEq
    have htGe : sLo <= t := by
      rw [<- helen, <- hpe, <- hpEq]
      exact hBstart_ge (a + r) (by omega) (by omega) hj_lt
    have htLe : t <= dMax := by
      rw [<- helen, <- hpe, <- hpEq]
      exact hmaxD (a + r) (by omega) (by omega) hj_lt
    refine Exists.intro (eDeep.take t)
      (And.intro (hanc_mem t (by omega) htLe) (And.intro ?_ (List.length_take_of_le htLe)))
    intro hbad
    simp only [sliceEdges, List.mem_toFinset, List.mem_map] at hbad
    cases hbad with | _ q hq =>
    cases hq with | _ hqm hqe =>
    cases List.mem_iff_getElem?.mp hqm with | _ r2 hr2 =>
    have hr2Lt : r2 < b - a := by
      have hlt := (List.getElem?_eq_some_iff.mp hr2).1
      simp only [sliceList, List.length_take, List.length_drop] at hlt; omega
    rw [sliceList_getElem_eq T hr2Lt] at hr2
    have hsp := hLR_spec t (by omega) htLe
    have hLt_ge : L_anc sLo <= L_anc t := by
      by_cases heq : sLo = t
      . subst heq; exact le_rfl
      . exact Nat.le_of_lt (hL_strict sLo t hsLo_ge (by omega) htLe)
    exact hsp.2.2.2.2.2.2 (a + r2) q (Or.inl (by omega)) hr2 (by rw [hqe])
  -- If yIdx < L_anc sLo, the entire interval [xIdx, yIdx + 1) lies in B_start!
  by_cases hyLtB : yIdx < L_anc sLo
  . have hLsLo_le := (hLR_spec sLo (by omega) (by omega)).1
    have hle := sliceWord_length_le_maxFactorWidthLen hdw (by omega : xIdx <= yIdx + 1) (by omega)
      (hBstart_width xIdx (yIdx + 1) hbStart_le (by omega) (by omega))
    have hmul : 1 * maxFactorWidthLen W (k - 1) <= 2 * (k - 1) * maxFactorWidthLen W (k - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  -- Now L_anc sLo <= yIdx. First note B_start contains an edge at every depth s in [sLo, tStar].
  have hBstart_cov : forall s : Nat, sLo <= s -> s <= tStar ->
      Exists (fun e0 : List Bool => Membership.mem (sliceEdges T bStart (L_anc sLo)) e0 /\
        Not (List.IsPrefix (eDeep.take sLo) e0) /\ e0.length = s) := by
    intro s hs1 hs2
    cases hBstart_hit with | _ jLo hjLo =>
    cases hjLo with | _ h1 h2 =>
    cases h2 with | _ h2' h3 =>
    cases h3 with | _ hjLo_lt hjLo_eq =>
    have hLsLo_le := (hLR_spec sLo (by omega) (by omega)).1
    have hexW : Exists (fun w : Nat => bStart <= w /\ w < L_anc sLo /\
        Exists (fun hw : w < (traversal T).length => ((traversal T)[w]'hw).1.length = s)) := by
      by_cases hord : jLo <= xIdx
      . cases traversal_ivt T (t := s) hord (by omega) (Or.inl (And.intro (by omega) (by omega))) with | _ w hw =>
        cases hw with | _ hw1 hw2 =>
        cases hw2 with | _ hw2' hw3 =>
        exact Exists.intro w (And.intro (by omega) (And.intro (by omega) hw3))
      . cases traversal_ivt T (t := s) (by omega : xIdx <= jLo) hjLo_lt
            (Or.inr (And.intro (by omega) (by omega))) with | _ w hw =>
        cases hw with | _ hw1 hw2 =>
        cases hw2 with | _ hw2' hw3 =>
        exact Exists.intro w (And.intro (by omega) (And.intro (by omega) hw3))
    cases hexW with | _ w hw =>
    cases hw with | _ hw1 hw2 =>
    cases hw2 with | _ hw2' hw3 =>
    cases hw3 with | _ hw_lt hw_eq =>
    have hsp := hLR_spec sLo (by omega) (by omega)
    refine Exists.intro ((traversal T)[w]'hw_lt).1 (And.intro ?_ (And.intro ?_ hw_eq))
    . have hget : (sliceList T bStart (L_anc sLo))[w - bStart]? = some ((traversal T)[w]'hw_lt) := by
        rw [sliceList_getElem_eq T (by omega), show bStart + (w - bStart) = w by omega]
        exact List.getElem?_eq_getElem hw_lt
      simp only [sliceEdges, List.mem_toFinset, List.mem_map]
      exact Exists.intro _ (And.intro (List.mem_of_getElem? hget) rfl)
    . exact hsp.2.2.2.2.2.2 w _ (Or.inl hw2') (List.getElem?_eq_getElem hw_lt)
  -- Helper: every entry in [L_anc sLo, m1) has eDeep.take sLo as prefix.
  have hafter_pre : forall (t j : Nat) (p : Prod (List Bool) Bool),
      t0 <= t -> t <= dMax -> L_anc t <= j -> j < m1 -> (traversal T)[j]? = some p ->
      List.IsPrefix (eDeep.take t) p.1 := by
    intro t j p ht1 ht2 hlj hjm hjp
    have hsp := hLR_spec t (by omega) ht2
    by_cases heq : j = L_anc t
    . subst heq; rw [hsp.2.2.2.1] at hjp; injection hjp with hp; rw [<- hp]
    . by_cases heqR : j = R_anc t
      . subst heqR; rw [hsp.2.2.2.2.1] at hjp; injection hjp with hp; rw [<- hp]
      . exact (hsp.2.2.2.2.2.1 j p (by omega) (by omega) hjp).1
  -- Helper: any single branch B_t = [L_anc t + 1, L_anc (t + 1)) (sLo <= t < tStar) has width <= k - 1.
  have hbranch_width : forall (t a b : Nat), sLo <= t -> t < tStar ->
      L_anc t + 1 <= a -> a <= b -> b <= L_anc (t + 1) ->
      edgeSetWidth (sliceEdges T a b) <= k - 1 := by
    intro t a b ht1 ht2 ha hab hb
    have hLt1_le := (hLR_spec (t + 1) (by omega) (by omega)).1
    have hLt_ge := hL_ge_i t (by omega) (by omega)
    refine edgeSetWidth_le_pred_of_witness
      (sliceEdges_subset_of_subslice T (by omega) (by omega)) hwd (fun s hs => ?_)
    cases hs with | _ e he =>
    cases he with | _ heMem helen =>
    simp only [sliceEdges, List.mem_toFinset, List.mem_map] at heMem
    cases heMem with | _ p hp =>
    cases hp with | _ hpm hpe =>
    cases List.mem_iff_getElem?.mp hpm with | _ r hr =>
    have hrLt : r < b - a := by
      have hlt := (List.getElem?_eq_some_iff.mp hr).1
      simp only [sliceList, List.length_take, List.length_drop] at hlt; omega
    rw [sliceList_getElem_eq T hrLt] at hr
    have hj_lt : a + r < (traversal T).length := by omega
    rw [List.getElem?_eq_getElem hj_lt] at hr
    injection hr with hpEq
    have hsGt : t < s := by
      rw [<- helen, <- hpe, <- hpEq]
      exact hdepth_gt_after_L t (a + r) (by omega) (by omega) (by omega) (by omega) hj_lt
    have hsLe : s <= dMax := by
      rw [<- helen, <- hpe, <- hpEq]
      exact hmaxD (a + r) (by omega) (by omega) hj_lt
    refine Exists.intro (eDeep.take s)
      (And.intro (hanc_mem s (by omega) hsLe) (And.intro ?_ (List.length_take_of_le hsLe)))
    intro hbad
    simp only [sliceEdges, List.mem_toFinset, List.mem_map] at hbad
    cases hbad with | _ q hq =>
    cases hq with | _ hqm hqe =>
    cases List.mem_iff_getElem?.mp hqm with | _ r2 hr2 =>
    have hr2Lt : r2 < b - a := by
      have hlt := (List.getElem?_eq_some_iff.mp hr2).1
      simp only [sliceList, List.length_take, List.length_drop] at hlt; omega
    rw [sliceList_getElem_eq T hr2Lt] at hr2
    have hsp := hLR_spec s (by omega) hsLe
    have hLs_ge : L_anc (t + 1) <= L_anc s := by
      by_cases heq : t + 1 = s
      . subst heq; exact le_rfl
      . exact Nat.le_of_lt (hL_strict (t + 1) s (by omega) (by omega) hsLe)
    exact hsp.2.2.2.2.2.2 (a + r2) q (Or.inl (by omega)) hr2 (by rw [hqe])
  -- Long predicate: branch B_t reaches depth tStar.
  let isLong : Nat -> Prop := fun t =>
    Exists (fun j : Nat => L_anc t < j /\ j < L_anc (t + 1) /\
      Exists (fun hj : j < (traversal T).length => ((traversal T)[j]'hj).1.length = tStar))
  -- Helper: gap [L_anc a, b) containing no long branch has width <= k - 1 (when b <= L_anc tStar).
  have hgap_width : forall (a b : Nat), sLo <= a -> a <= tStar ->
      L_anc a <= b -> b <= L_anc tStar ->
      (forall t : Nat, a <= t -> t < tStar -> L_anc t + 1 < b -> Not (isLong t)) ->
      edgeSetWidth (sliceEdges T (L_anc a) b) <= k - 1 := by
    intro a b ha1 ha2 hLab hb hnoLong
    have hLa_ge := hL_ge_i a (by omega) (by omega)
    have hLtStar_le := (hLR_spec tStar (by omega) htStar_le).1
    refine edgeSetWidth_le_pred_of_witness
      (sliceEdges_subset_of_subslice T hLa_ge (by omega)) hwd (fun s hs => ?_)
    cases hs with | _ e he =>
    cases he with | _ heMem helen =>
    simp only [sliceEdges, List.mem_toFinset, List.mem_map] at heMem
    cases heMem with | _ p hp =>
    cases hp with | _ hpm hpe =>
    cases List.mem_iff_getElem?.mp hpm with | _ r hr =>
    have hrLt : r < b - L_anc a := by
      have hlt := (List.getElem?_eq_some_iff.mp hr).1
      simp only [sliceList, List.length_take, List.length_drop] at hlt; omega
    rw [sliceList_getElem_eq T hrLt] at hr
    have hj_lt : L_anc a + r < (traversal T).length := by omega
    have hLsLo_le_La : L_anc sLo <= L_anc a := by
      by_cases heq : sLo = a
      . subst heq; exact le_rfl
      . exact Nat.le_of_lt (hL_strict sLo a hsLo_ge (by omega) (by omega))
    -- Show sLo <= s and s < tStar.
    have hsGe : sLo <= s := by
      by_cases heq : L_anc a + r = L_anc sLo
      . rw [heq] at hr
        have hsp := hLR_spec sLo (by omega) (by omega)
        rw [hsp.2.2.2.1] at hr; injection hr with hpEq
        rw [<- helen, <- hpe, <- hpEq, List.length_take_of_le (by omega : sLo <= dMax)]
      . by_cases hsd : sLo = dMax
        . have haEq : a = tStar := by omega
          rw [haEq] at hrLt; omega
        . have hgt := hdepth_gt_after_L sLo (L_anc a + r) hsLo_ge (by omega) (by omega) (by omega) hj_lt
          rw [List.getElem?_eq_getElem hj_lt] at hr; injection hr with hpEq
          rw [<- helen, <- hpe, <- hpEq]; omega
    have hsLt : s < tStar := by
      -- Locate t in [a, tStar) such that L_anc t <= L_anc a + r < L_anc (t + 1).
      have hloc : forall (rem : Nat) (cur : Nat), cur + rem = tStar -> a <= cur ->
          L_anc cur <= L_anc a + r ->
          Exists (fun t : Nat => a <= t /\ t < tStar /\ L_anc t <= L_anc a + r /\
            L_anc a + r < L_anc (t + 1)) := by
        intro rem
        induction rem with
        | zero =>
          intro cur hc _ hle
          have hct : cur = tStar := by omega
          rw [hct] at hle; omega
        | succ rem' ih =>
          intro cur hc hca hle
          by_cases hnext : L_anc (cur + 1) <= L_anc a + r
          . exact ih (cur + 1) (by omega) (by omega) hnext
          . exact Exists.intro cur (And.intro hca (And.intro (by omega) (And.intro hle (by omega))))
      cases hloc (tStar - a) a (by omega) le_rfl (by omega) with | _ t ht =>
      cases ht with | _ ht_ge ht' =>
      cases ht' with | _ ht_lt ht'' =>
      cases ht'' with | _ hLt_le hLt1_gt =>
      by_cases heqL : L_anc a + r = L_anc t
      . rw [heqL] at hr
        have hsp := hLR_spec t (by omega) (by omega)
        rw [hsp.2.2.2.1] at hr; injection hr with hpEq
        rw [<- helen, <- hpe, <- hpEq, List.length_take_of_le (by omega : t <= dMax)]
        exact ht_lt
      . -- L_anc t < L_anc a + r < L_anc (t + 1), so L_anc t + 1 < b, hence Not (isLong t)!
        have hnotL := hnoLong t ht_ge ht_lt (by omega)
        have hnext_lt : L_anc t + 1 < (traversal T).length := by
          have := (hLR_spec (t + 1) (by omega) (by omega)).1; omega
        have hsp := hLR_spec t (by omega) (by omega)
        have hstep := traversal_adjacent_step T
          (a := (eDeep.take t, false))
          (b := (traversal T)[L_anc t + 1]'hnext_lt)
          hsp.2.2.2.1 (List.getElem?_eq_getElem hnext_lt)
        have hlenT := List.length_take_of_le (by omega : t <= dMax)
        have hgtT := hdepth_gt_after_L t (L_anc t + 1) (by omega) (by omega) (by omega)
          (by have := (hLR_spec (t + 1) (by omega) (by omega)).1; omega) hnext_lt
        have hdFirst : ((traversal T)[L_anc t + 1]'hnext_lt).1.length = t + 1 := by
          rcases hstep with hs' | hs' | hs'
          . rw [hlenT] at hs'; omega
          . rw [hlenT] at hs'; omega
          . cases hs'.2.1
        by_cases hgeStar : tStar <= s
        . exfalso
          rw [List.getElem?_eq_getElem hj_lt] at hr; injection hr with hpEq
          have hcur_eq : ((traversal T)[L_anc a + r]'hj_lt).1.length = s := by
            rw [hpEq, hpe, helen]
          cases traversal_ivt T (t := tStar) (by omega : L_anc t + 1 <= L_anc a + r) hj_lt
              (Or.inl (And.intro (by omega) (by omega))) with | _ w hw =>
          cases hw with | _ hw1 hw2 =>
          cases hw2 with | _ hw2' hw3 =>
          exact hnotL (Exists.intro w (And.intro (by omega) (And.intro (by omega) hw3)))
        . omega
    -- Witness from B_start at depth s!
    cases hBstart_cov s hsGe (by omega) with | _ e0 he0 =>
    cases he0 with | _ he0Mem he0' =>
    cases he0' with | _ he0NotPre he0Len =>
    have hLsLo_le := (hLR_spec sLo (by omega) (by omega)).1
    refine Exists.intro e0 (And.intro
      (sliceEdges_subset_of_subslice T hbStart_ge (by omega) he0Mem)
      (And.intro ?_ he0Len))
    intro hbad
    simp only [sliceEdges, List.mem_toFinset, List.mem_map] at hbad
    cases hbad with | _ q hq =>
    cases hq with | _ hqm hqe =>
    cases List.mem_iff_getElem?.mp hqm with | _ r2 hr2 =>
    have hr2Lt : r2 < b - L_anc a := by
      have hlt := (List.getElem?_eq_some_iff.mp hr2).1
      simp only [sliceList, List.length_take, List.length_drop] at hlt; omega
    rw [sliceList_getElem_eq T hr2Lt] at hr2
    have hpre := hafter_pre sLo (L_anc a + r2) q hsLo_ge (by omega) (by omega) (by omega) hr2
    rw [hqe] at hpre
    exact he0NotPre hpre
  -- Count long branches in [sLo, tStar): at most k - 2.
  let longList : List Nat := (List.range' sLo (tStar - sLo)).filter (fun t => decide (isLong t))
  have hlong_len : longList.length <= k - 2 := by
    let target : Finset (List Bool) :=
      (((sliceEdges T i m1).filter (fun e => e.length == tStar)).erase (eDeep.take tStar)).erase
        ((traversal T)[xIdx]'(by omega)).1
    have htarget_card : target.card <= k - 2 := by
      have h1 : Membership.mem ((sliceEdges T i m1).filter (fun e => e.length == tStar))
          (eDeep.take tStar) := by
        rw [Finset.mem_filter]
        exact And.intro (hanc_mem tStar ht0_le_tStar htStar_le)
          (by simp [List.length_take_of_le htStar_le])
      have hxMem : Membership.mem (sliceEdges T i m1) ((traversal T)[xIdx]'(by omega)).1 := by
        have hget : (sliceList T i m1)[xIdx - i]? = some ((traversal T)[xIdx]'(by omega)) := by
          rw [sliceList_getElem_eq T (by omega), show i + (xIdx - i) = xIdx by omega]
          exact List.getElem?_eq_getElem (by omega)
        simp only [sliceEdges, List.mem_toFinset, List.mem_map]
        exact Exists.intro _ (And.intro (List.mem_of_getElem? hget) rfl)
      have hne : Ne ((traversal T)[xIdx]'(by omega)).1 (eDeep.take tStar) := by
        intro heq; apply hxNotAnc; rw [heq]
      have h2 : Membership.mem
          (((sliceEdges T i m1).filter (fun e => e.length == tStar)).erase (eDeep.take tStar))
          ((traversal T)[xIdx]'(by omega)).1 := by
        rw [Finset.mem_erase, Finset.mem_filter]
        exact And.intro hne (And.intro hxMem (by simp [tStar]))
      have hc1 := Finset.card_erase_of_mem h1
      have hc2 := Finset.card_erase_of_mem h2
      have hle := le_trans (card_depth_le_edgeSetWidth (S := sliceEdges T i m1) tStar) hwd
      dsimp only [target]
      omega
    refine le_trans ?_ htarget_card
    let pickEdge : Nat -> List Bool := fun t =>
      if h : isLong t then
        let j := Classical.choose h
        let hj := Classical.choose (Classical.choose_spec h).2.2
        ((traversal T)[j]'hj).1
      else []
    have hlong_pw : longList.Pairwise (fun a b => a < b) := by
      have hpw : (List.range' sLo (tStar - sLo)).Pairwise (fun a b => a < b) := by
        clear * -
        generalize (tStar - sLo) = n
        generalize sLo = a
        induction n generalizing a with
        | zero => simp
        | succ m ih =>
          rw [List.range'_succ, List.pairwise_cons]
          refine And.intro (fun x hx => ?_) (ih (a + 1))
          rw [List.mem_range'] at hx
          cases hx with | _ r hr => omega
      exact hpw.sublist List.filter_sublist
    refine nodup_card_le_of_inj pickEdge ?_ ?_
    . intro idx1 idx2 hi1 hi2 heq
      have hget : forall idx : Nat, (hi : idx < longList.length) ->
          sLo <= longList[idx] /\ longList[idx] < tStar /\ isLong longList[idx] := by
        intro idx hi
        have hmem := List.getElem_mem hi
        rw [List.mem_filter, List.mem_range', decide_eq_true_eq] at hmem
        cases hmem.1 with | _ r hr =>
        exact And.intro (by omega) (And.intro (by omega) hmem.2)
      have h1 := hget idx1 hi1
      have h2 := hget idx2 hi2
      have hne_of_lt : forall t1 t2 : Nat, sLo <= t1 -> t1 < t2 -> t2 < tStar ->
          isLong t1 -> isLong t2 -> Ne (pickEdge t1) (pickEdge t2) := by
        intro t1 t2 ht1 hlt ht2 hl1 hl2 hpeq
        simp only [pickEdge, hl1, hl2, dite_true] at hpeq
        let j1 := Classical.choose hl1
        let hj1 := Classical.choose (Classical.choose_spec hl1).2.2
        let j2 := Classical.choose hl2
        let hj2 := Classical.choose (Classical.choose_spec hl2).2.2
        have hj1_lt : j1 < L_anc (t1 + 1) := (Classical.choose_spec hl1).2.1
        have hj2_gt : L_anc t2 < j2 := (Classical.choose_spec hl2).1
        have hj2_lt : j2 < L_anc (t2 + 1) := (Classical.choose_spec hl2).2.1
        have hLt1_le_Lt2 : L_anc (t1 + 1) <= L_anc t2 := by
          by_cases he : t1 + 1 = t2
          . subst he; exact le_rfl
          . exact Nat.le_of_lt (hL_strict (t1 + 1) t2 (by omega) (by omega) (by omega))
        have hLt21_le := (hLR_spec (t2 + 1) (by omega) (by omega)).1
        have hpre2 := hafter_pre (t1 + 1) j2 ((traversal T)[j2]'hj2) (by omega) (by omega)
          (by omega) (by omega) (List.getElem?_eq_getElem hj2)
        have hsp := hLR_spec (t1 + 1) (by omega) (by omega)
        have hnot1 := hsp.2.2.2.2.2.2 j1 ((traversal T)[j1]'hj1) (Or.inl hj1_lt)
          (List.getElem?_eq_getElem hj1)
        exact hnot1 (by rw [hpeq]; exact hpre2)
      by_cases hlt12 : idx1 < idx2
      . have htlt := (List.pairwise_iff_getElem.mp hlong_pw) idx1 idx2 hi1 hi2 hlt12
        exact False.elim (hne_of_lt _ _ h1.1 htlt h2.2.1 h1.2.2 h2.2.2 heq)
      . by_cases hlt21 : idx2 < idx1
        . have htlt := (List.pairwise_iff_getElem.mp hlong_pw) idx2 idx1 hi2 hi1 hlt21
          exact False.elim (hne_of_lt _ _ h2.1 htlt h1.2.1 h2.2.2 h1.2.2 heq.symm)
        . omega
    . intro t ht
      rw [List.mem_filter, List.mem_range', decide_eq_true_eq] at ht
      cases ht.1 with | _ r hr =>
      have ht1 : sLo <= t := by omega
      have ht2 : t < tStar := by omega
      have hlong : isLong t := ht.2
      simp only [pickEdge, hlong, dite_true]
      let j := Classical.choose hlong
      have hjSpec := Classical.choose_spec hlong
      let hj := Classical.choose hjSpec.2.2
      have hjLen : ((traversal T)[j]'hj).1.length = tStar := Classical.choose_spec hjSpec.2.2
      have hLt_ge := hL_ge_i t (by omega) (by omega)
      have hLt1_le := (hLR_spec (t + 1) (by omega) (by omega)).1
      have hLsLo_le_Lt : L_anc sLo <= L_anc t := by
        by_cases he : sLo = t
        . subst he; exact le_rfl
        . exact Nat.le_of_lt (hL_strict sLo t hsLo_ge (by omega) (by omega))
      have hLt1_le_LtStar : L_anc (t + 1) <= L_anc tStar := by
        by_cases he : t + 1 = tStar
        . rw [he]
        . exact Nat.le_of_lt (hL_strict (t + 1) tStar (by omega) (by omega) htStar_le)
      dsimp only [target]
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_filter]
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (by rw [beq_iff_eq]; exact hjLen)))
      . intro heq
        have hpreJ := hafter_pre sLo j ((traversal T)[j]'hj) hsLo_ge (by omega)
          (by omega) (by omega) (List.getElem?_eq_getElem hj)
        have hsp := hLR_spec sLo (by omega) (by omega)
        have hnotX := hsp.2.2.2.2.2.2 xIdx ((traversal T)[xIdx]'(by omega))
          (Or.inl hx_lt_LsLo) (List.getElem?_eq_getElem (by omega))
        exact hnotX (by rw [<- heq]; exact hpreJ)
      . intro heq
        have hsp := hLR_spec tStar (by omega) htStar_le
        have hnotJ := hsp.2.2.2.2.2.2 j ((traversal T)[j]'hj) (Or.inl (by omega))
          (List.getElem?_eq_getElem hj)
        exact hnotJ (by rw [heq])
      . have hget : (sliceList T i m1)[j - i]? = some ((traversal T)[j]'hj) := by
          rw [sliceList_getElem_eq T (by omega), show i + (j - i) = j by omega]
          exact List.getElem?_eq_getElem hj
        simp only [sliceEdges, List.mem_toFinset, List.mem_map]
        exact Exists.intro _ (And.intro (List.mem_of_getElem? hget) rfl)
  -- Induct over longList to bound sliceWord from L_anc sLo to min (yIdx + 1) (L_anc tStar).
  let endMid := min (yIdx + 1) (L_anc tStar)
  have hendMid_ge : L_anc sLo <= endMid := by
    have h1 : L_anc sLo <= L_anc tStar := by
      by_cases he : sLo = tStar
      . subst he; exact le_rfl
      . exact Nat.le_of_lt (hL_strict sLo tStar hsLo_ge (by omega) htStar_le)
    omega
  have hendMid_le : endMid <= (traversal T).length := by
    have := (hLR_spec tStar (by omega) htStar_le).1; omega
  have hind : forall (ls : List Nat) (cur : Nat),
      sLo <= cur -> cur <= tStar -> L_anc cur <= endMid ->
      ls.Pairwise (fun a b => a < b) ->
      (forall t, Membership.mem ls t -> cur <= t /\ t < tStar) ->
      (forall t, cur <= t -> t < tStar -> Not (Membership.mem ls t) -> Not (isLong t)) ->
      (sliceWord T d (L_anc cur) endMid).length <= (2 * ls.length + 1) * maxFactorWidthLen W (k - 1) := by
    intro ls
    induction ls with
    | nil =>
      intro cur hcur1 hcur2 hcurE _ _ hnoL
      have h1 := sliceWord_length_le_maxFactorWidthLen hdw hcurE hendMid_le
        (hgap_width cur endMid hcur1 hcur2 hcurE (Nat.min_le_right _ _)
          (fun t ht1 ht2 _ => hnoL t ht1 ht2 (by simp)))
      simpa using h1
    | cons t rest ih =>
      intro cur hcur1 hcur2 hcurE hpw hmem hnoL
      have ht_bounds := hmem t List.mem_cons_self
      have hcur_le_t : cur <= t := ht_bounds.1
      have ht_lt : t < tStar := ht_bounds.2
      have hLt_ge_cur : L_anc cur <= L_anc t := by
        by_cases he : cur = t
        . subst he; exact le_rfl
        . exact Nat.le_of_lt (hL_strict cur t (by omega) (by omega) (by omega))
      have hLt1_le_tStar : L_anc (t + 1) <= L_anc tStar := by
        by_cases he : t + 1 = tStar
        . rw [he]
        . exact Nat.le_of_lt (hL_strict (t + 1) tStar (by omega) (by omega) htStar_le)
      have hLt_lt_Lt1 : L_anc t < L_anc (t + 1) :=
        hL_strict t (t + 1) (by omega) (by omega) (by omega)
      have hnoBefore : forall u : Nat, cur <= u -> u < t -> Not (isLong u) := by
        intro u hu1 hu2
        refine hnoL u hu1 (by omega) (fun huMem => ?_)
        rw [List.pairwise_cons] at hpw
        rcases List.mem_cons.mp huMem with rfl | hrest
        . omega
        . have := hpw.1 u hrest; omega
      by_cases hE1 : endMid <= L_anc t + 1
      . have h1 := sliceWord_length_le_maxFactorWidthLen hdw hcurE hendMid_le
          (hgap_width cur endMid hcur1 hcur2 hcurE (Nat.min_le_right _ _)
            (fun u hu1 hu2 hLu => by
              have hult : u < t := by
                by_cases hge : t <= u
                . exfalso
                  have hLu_ge : L_anc t <= L_anc u := by
                    by_cases he : t = u
                    . subst he; exact le_rfl
                    . exact Nat.le_of_lt (hL_strict t u (by omega) (by omega) (by omega))
                  omega
                . omega
              exact hnoBefore u hu1 hult))
        have hmul : 1 * maxFactorWidthLen W (k - 1) <=
            (2 * (t :: rest).length + 1) * maxFactorWidthLen W (k - 1) :=
          Nat.mul_le_mul_right _ (by simp)
        omega
      . have hgap1 := sliceWord_length_le_maxFactorWidthLen hdw (by omega : L_anc cur <= L_anc t + 1)
          (by have := (hLR_spec (t + 1) (by omega) (by omega)).1; omega)
          (hgap_width cur (L_anc t + 1) hcur1 hcur2 (by omega) (by omega)
            (fun u hu1 hu2 hLu => by
              have hult : u < t := by
                by_cases hge : t <= u
                . exfalso
                  have hLu_ge : L_anc t <= L_anc u := by
                    by_cases he : t = u
                    . subst he; exact le_rfl
                    . exact Nat.le_of_lt (hL_strict t u (by omega) (by omega) (by omega))
                  omega
                . omega
              exact hnoBefore u hu1 hult))
        by_cases hE2 : endMid <= L_anc (t + 1)
        . have hbr1 := sliceWord_length_le_maxFactorWidthLen hdw (by omega : L_anc t + 1 <= endMid)
            hendMid_le (hbranch_width t (L_anc t + 1) endMid (by omega) ht_lt le_rfl (by omega) hE2)
          have hsp := sliceWord_split_len T d (by omega : L_anc cur <= L_anc t + 1)
            (by omega : L_anc t + 1 <= endMid)
          have hmul : 2 * maxFactorWidthLen W (k - 1) <=
              (2 * (t :: rest).length + 1) * maxFactorWidthLen W (k - 1) :=
            Nat.mul_le_mul_right _ (by simp only [List.length_cons]; omega)
          omega
        . have hbr1 := sliceWord_length_le_maxFactorWidthLen hdw
            (by omega : L_anc t + 1 <= L_anc (t + 1))
            (by have := (hLR_spec (t + 1) (by omega) (by omega)).1; omega)
            (hbranch_width t (L_anc t + 1) (L_anc (t + 1)) (by omega) ht_lt le_rfl (by omega) le_rfl)
          rw [List.pairwise_cons] at hpw
          have hrest_ih := ih (t + 1) (by omega) (by omega) (by omega) hpw.2
            (fun u hu => And.intro (by have := hpw.1 u hu; omega) (hmem u (List.mem_cons_of_mem t hu)).2)
            (fun u hu1 hu2 huNot => hnoL u (by omega) hu2 (fun huMem => by
              rcases List.mem_cons.mp huMem with rfl | hru
              . omega
              . exact huNot hru))
          have hsp1 := sliceWord_split_len T d (by omega : L_anc cur <= L_anc t + 1)
            (by omega : L_anc t + 1 <= endMid)
          have hsp2 := sliceWord_split_len T d (by omega : L_anc t + 1 <= L_anc (t + 1))
            (by omega : L_anc (t + 1) <= endMid)
          simp only [List.length_cons]
          have hmul : (2 * rest.length + 1) * maxFactorWidthLen W (k - 1) +
              maxFactorWidthLen W (k - 1) + maxFactorWidthLen W (k - 1) =
              (2 * (rest.length + 1) + 1) * maxFactorWidthLen W (k - 1) := by
            have : 2 * (rest.length + 1) + 1 = (2 * rest.length + 1) + 1 + 1 := by omega
            conv_rhs => rw [this, Nat.add_mul, Nat.add_mul, Nat.one_mul]
          omega
  have hpw_long : longList.Pairwise (fun a b => a < b) := by
    have hpw : (List.range' sLo (tStar - sLo)).Pairwise (fun a b => a < b) := by
      clear * -
      generalize (tStar - sLo) = n
      generalize sLo = a
      induction n generalizing a with
      | zero => simp
      | succ m ih =>
        rw [List.range'_succ, List.pairwise_cons]
        refine And.intro (fun x hx => ?_) (ih (a + 1))
        rw [List.mem_range'] at hx
        cases hx with | _ r hr => omega
    exact hpw.sublist List.filter_sublist
  have hmid_le := hind longList sLo le_rfl hsLo_le hendMid_ge hpw_long
    (fun t ht => by
      rw [List.mem_filter, List.mem_range'] at ht
      cases ht.1 with | _ r hr => omega)
    (fun t ht1 ht2 htNot hlong => by
      apply htNot
      rw [List.mem_filter, List.mem_range', decide_eq_true_eq]
      exact And.intro (Exists.intro (t - sLo) (And.intro (by omega) (by omega))) hlong)
  -- Piece 1: [xIdx, L_anc sLo) has width <= k - 1.
  have hLsLo_le := (hLR_spec sLo (by omega) (by omega)).1
  have hpiece1 := sliceWord_length_le_maxFactorWidthLen hdw (by omega : xIdx <= L_anc sLo)
    (by omega) (hBstart_width xIdx (L_anc sLo) hbStart_le (by omega) le_rfl)
  -- Piece 3: [endMid, yIdx + 1) has length <= 2.
  have hpiece3 : (sliceWord T d endMid (yIdx + 1)).length <= 2 := by
    have hle := sliceWord_length_le_len T d endMid (yIdx + 1)
    by_cases hyLtL : yIdx < L_anc tStar
    . have : endMid = yIdx + 1 := by dsimp only [endMid]; omega
      omega
    . by_cases htd : tStar = dMax
      . rw [htd] at hyLtL
        have : endMid = L_anc dMax := by dsimp only [endMid]; rw [htd]; omega
        omega
      . have hy_le : yIdx <= L_anc tStar := by
          by_cases hgt : L_anc tStar < yIdx
          . exfalso
            have := hdepth_gt_after_L tStar yIdx ht0_le_tStar (by omega) hgt hy_lt (by omega)
            omega
          . omega
        have : endMid = L_anc tStar := by dsimp only [endMid]; omega
        omega
  -- Combine all 3 pieces!
  have hsp1 := sliceWord_split_len T d (by omega : xIdx <= L_anc sLo) (by omega : L_anc sLo <= yIdx + 1)
  have hsp2 := sliceWord_split_len T d hendMid_ge (Nat.min_le_left _ _)
  have hmul_le : (2 * longList.length + 1) * maxFactorWidthLen W (k - 1) <=
      (2 * (k - 2) + 1) * maxFactorWidthLen W (k - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hcoeff : maxFactorWidthLen W (k - 1) + (2 * (k - 2) + 1) * maxFactorWidthLen W (k - 1) =
      2 * (k - 1) * maxFactorWidthLen W (k - 1) := by
    have : 1 + (2 * (k - 2) + 1) = 2 * (k - 1) := by omega
    conv_rhs => rw [<- this, Nat.add_mul, Nat.one_mul]
  omega

/-- Repaired `Lemma 6` (`branches-dist` of Chistikov & Vyalyi 2020): if `[uStart, uEnd)` and
`[p, q)` are sub-slices of `sliceList T i m1` (whose last entry achieves maximum depth),
`uStart < uEnd <= p < q <= m1`, `sliceWord T d p q = List.replicate dLen false`, and the first
entry of `[uStart, uEnd)` has depth within the depth range `[t1, t2]` of `[p, q)`, then
`(sliceWord T d uStart q).length <= 2 * (k - 1) * maxFactorWidthLen W (k - 1) + maxHeight W + 2`. -/
theorem lemma6_overlap_factor_dist_le {T : BinTree} {d : TreeDeriv T} {W : List Bool}
    {i m1 k uStart uEnd p q t1 t2 dLen : Nat}
    (hdw : derivWord T d = W) (him : i < m1) (hm1 : m1 <= (traversal T).length)
    (hwd : edgeSetWidth (sliceEdges T i m1) <= k)
    (hmaxD : forall j : Nat, i <= j -> j < m1 -> (hj : j < (traversal T).length) ->
      ((traversal T)[j]'hj).1.length <= ((traversal T)[m1 - 1]'(by omega)).1.length)
    (hu1 : i <= uStart) (hu2 : uStart < uEnd) (hup : uEnd <= p) (hpq : p < q) (hqm : q <= m1)
    (hrun : sliceWord T d p q = List.replicate dLen false)
    (ht1_hit : Exists (fun j1 : Nat => p <= j1 /\ j1 < q /\
      Exists (fun hj1 : j1 < (traversal T).length => ((traversal T)[j1]'hj1).1.length = t1)))
    (ht2_hit : Exists (fun j2 : Nat => p <= j2 /\ j2 < q /\
      Exists (fun hj2 : j2 < (traversal T).length => ((traversal T)[j2]'hj2).1.length = t2)))
    (huDepth : t1 <= ((traversal T)[uStart]'(by omega)).1.length /\
      ((traversal T)[uStart]'(by omega)).1.length <= t2) :
    (sliceWord T d uStart q).length <=
      2 * (k - 1) * maxFactorWidthLen W (k - 1) + maxHeight W + 2 := by
  let tStar := ((traversal T)[uStart]'(by omega)).1.length
  cases ht1_hit with | _ j1 hj1 =>
  cases hj1 with | _ hj1a hj1b =>
  cases hj1b with | _ hj1c hj1d =>
  cases hj1d with | _ hj1lt hj1eq =>
  cases ht2_hit with | _ j2 hj2 =>
  cases hj2 with | _ hj2a hj2b =>
  cases hj2b with | _ hj2c hj2d =>
  cases hj2d with | _ hj2lt hj2eq =>
  have hexY : Exists (fun yIdx : Nat => p <= yIdx /\ yIdx < q /\
      Exists (fun hy : yIdx < (traversal T).length => ((traversal T)[yIdx]'hy).1.length = tStar)) := by
    by_cases hord : j1 <= j2
    . cases traversal_ivt T (t := tStar) hord hj2lt (Or.inl (And.intro (by omega) (by omega))) with | _ w hw =>
      cases hw with | _ hw1 hw2 =>
      cases hw2 with | _ hw2' hw3 =>
      exact Exists.intro w (And.intro (by omega) (And.intro (by omega) hw3))
    . cases traversal_ivt T (t := tStar) (by omega : j2 <= j1) hj1lt
          (Or.inr (And.intro (by omega) (by omega))) with | _ w hw =>
      cases hw with | _ hw1 hw2 =>
      cases hw2 with | _ hw2' hw3 =>
      exact Exists.intro w (And.intro (by omega) (And.intro (by omega) hw3))
  cases hexY with | _ yIdx hy =>
  cases hy with | _ hy1 hy2 =>
  cases hy2 with | _ hy3 hy4 =>
  cases hy4 with | _ hylt hyeq =>
  have hlem5 := lemma5_overlap_dist_le hdw him hm1 hwd hmaxD hu1 (by omega : uStart <= yIdx)
    (by omega : yIdx < m1) hyeq.symm
  have hsp := sliceWord_split_len T d (by omega : uStart <= yIdx + 1) (by omega : yIdx + 1 <= q)
  have htail_le : (sliceWord T d (yIdx + 1) q).length <= dLen := by
    have hsp2 := sliceWord_split_len T d (by omega : p <= yIdx + 1) (by omega : yIdx + 1 <= q)
    have hlenPQ : (sliceWord T d p q).length = dLen := by rw [hrun, List.length_replicate]
    omega
  have hdLen_le : dLen <= maxHeight W := by
    have hW : IsDyck W := by rw [<- hdw]; exact isDyck_derivWord T d
    have hfac : IsFactor (List.replicate dLen false) W := by
      have hdecomp := traversal_split4 T (i := p) (p := q) (q := q) (by omega) le_rfl
      have hW' : W = (sliceList T 0 p).filterMap d.val ++ sliceWord T d p q ++
          (sliceList T q (traversal T).length).filterMap d.val := by
        rw [<- hdw]
        unfold derivWord sliceWord
        conv_lhs => rw [hdecomp]
        have hnil : sliceList T q q = [] := by simp [sliceList]
        rw [hnil]
        simp [List.filterMap_append, List.append_assoc]
      rw [hrun] at hW'
      exact Exists.intro _ (Exists.intro _ hW')
    exact minusRun_len_le_maxHeight hW hfac
  omega

end PNP.ChistikovV19FactorRecurCore
