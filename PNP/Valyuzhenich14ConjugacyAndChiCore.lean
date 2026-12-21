/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Valyuzhenich14ClassQlAndLexCore

/-!
# Valyuzhenich (2014) Module 2: Permutation Conjugacy, Lemma 7, and Theorem 1

This module formalizes Sections 5 and 6 (pp. 103-114) of:
- Alexandr Valyuzhenich, *"On permutation complexity of fixed points of some uniform binary
  morphisms"*, *Discrete Mathematics & Theoretical Computer Science* (DMTCS), Vol. 16:3 (2014),
  pp. 95-128, `doi:10.46298/dmtcs.2096`.

## Main Components

1. **Finite Enumeration, Counting, and Involution Utilities:**
   - Duplicate-free universes `allBinWords` and `allBoundLists`, cardinality bounds under
     injections/bijections (`nodup_length_eq_of_mem_iff`, `nodup_length_le_of_inj`,
     `nodup_length_eq_of_bij`, `nodup_length_union_disjoint`), `listSum` algebra, and
     fixed-point-free involution counting (`nodup_involution_card`, `nodup_involution_free_le`).
2. **Permutations as 1-Indexed Rank Lists and Conjugacy (Section 5):**
   - `IsPerm`, rank identity `isPerm_getElem_eq_rank`, relational extensionality
     `isPerm_eq_of_rel_iff`, computable `permAt` via `lexLtDec`, `permAt_lt_iff`, `permAt_eq_iff`,
     `IsConjugate`, `swapEnds`, **Lemma 6** (`lemma6_conjugate_iff_abs_diff_one`), uniqueness of
     conjugates (`isConjugate_unique`), concrete length-3 examples, and distinct-endpoint
     non-conjugacy (`not_conjugate_of_distinct_ends`).
3. **Lemma 7 (All Six Parts, Strengthened to `n >= l^2`):**
   - Complete 0-indexed formalization (`lemma7_part1` through `lemma7_part6`), including both
     non-extreme ancestor branches (`s' < k - 1` with `r = l - 1` and `0 < t'` with `r = 0`)
     satisfying exact relative index bounds `s' * l + (l - 1) - i < n - 1` and `s' * l - i < n`.
4. **Sets `F_w`, `H_u`, `M_u`, `C_u`, `N_u`, Maps `Psi_u`/`Lambda_u`, and Lemmas 8-11 & Theorem 1:**
   - Exact finite sets `Fw`, `Hu`, `PermSet`, `Mu`, `Cu`, `NuRep`, counting functions `lambdaVal`,
     `fVal`, `mVal`, `nVal`, `chiVal`, `muVal`, ancestor/child maps `psiMap` and `lambdaMap`,
     **Lemma 8**, **Lemma 9**, **Proposition 4**, **Lemma 10**, unique decomposition
     `(decompS, decompK, decompR)`, **Lemma 11**, and **Theorem 1** (`theorem1_chi_recurrence`,
     `theorem1_chi_decomp`) with explicit handling of the `k(n) = l^2 - 1` wrap-around via
     Lemma 10(2) at `n = l^2 + 1`.
-/

set_option autoImplicit false

namespace PNP.Valyuzhenich14ConjugacyAndChiCore

open PNP.Garg21UniformMorphicWordsCore
open PNP.Valyuzhenich14ClassQlAndLexCore

/-! ## Section 1: Finite Enumeration, Counting, List Sums, and Involution Bounds -/

/-- Two duplicate-free lists with identical membership have equal length. -/
theorem nodup_length_eq_of_mem_iff {alpha : Type} [DecidableEq alpha] {A B : List alpha}
    (hA : A.Nodup) (hB : B.Nodup) (hiff : forall x, Membership.mem A x <-> Membership.mem B x) :
    A.length = B.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset hA (fun x hx => (hiff x).mp hx))
    (nodup_length_le_of_subset hB (fun x hx => (hiff x).mpr hx))

/-- `A.map f` is duplicate-free when `A` is duplicate-free and `f` is injective on `A`. -/
theorem nodup_map_of_inj_on {alpha beta : Type} {A : List alpha} {f : alpha -> beta}
    (hA : A.Nodup)
    (hinj : forall x y, Membership.mem A x -> Membership.mem A y -> f x = f y -> x = y) :
    (A.map f).Nodup := by
  induction A with
  | nil => simp
  | cons a as ih =>
    have hnd := List.nodup_cons.mp hA
    rw [List.map_cons, List.nodup_cons]
    refine And.intro ?_ (ih hnd.2 (fun x y hx hy hxy =>
      hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hxy))
    intro hmem
    cases List.mem_map.mp hmem with
    | intro x hx =>
      have heq := hinj x a (List.mem_cons_of_mem a hx.1) (List.mem_cons_self ..) hx.2
      subst heq; exact hnd.1 hx.1

/-- An injection on a duplicate-free list `A` into a list `B` yields `A.length <= B.length`. -/
theorem nodup_length_le_of_inj {alpha beta : Type} [DecidableEq beta] {A : List alpha}
    {B : List beta} {f : alpha -> beta} (hA : A.Nodup)
    (hmap : forall x, Membership.mem A x -> Membership.mem B (f x))
    (hinj : forall x y, Membership.mem A x -> Membership.mem A y -> f x = f y -> x = y) :
    A.length <= B.length := by
  have hnd := nodup_map_of_inj_on hA hinj
  have hsub : forall y, Membership.mem (A.map f) y -> Membership.mem B y := by
    intro y hy
    cases List.mem_map.mp hy with
    | intro x hx => rw [<- hx.2]; exact hmap x hx.1
  have hle := nodup_length_le_of_subset hnd hsub
  rwa [List.length_map] at hle

/-- A bijection from duplicate-free `A` onto duplicate-free `B` gives `A.length = B.length`. -/
theorem nodup_length_eq_of_bij {alpha beta : Type} [DecidableEq beta] {A : List alpha}
    {B : List beta} {f : alpha -> beta} (hA : A.Nodup) (hB : B.Nodup)
    (hmap : forall x, Membership.mem A x -> Membership.mem B (f x))
    (hinj : forall x y, Membership.mem A x -> Membership.mem A y -> f x = f y -> x = y)
    (hsurj : forall y, Membership.mem B y -> Exists fun x => Membership.mem A x /\ f x = y) :
    A.length = B.length := by
  have hnd := nodup_map_of_inj_on hA hinj
  have hiff : forall y, Membership.mem (A.map f) y <-> Membership.mem B y := by
    intro y
    constructor
    . intro hy
      cases List.mem_map.mp hy with
      | intro x hx => rw [<- hx.2]; exact hmap x hx.1
    . intro hy
      cases hsurj y hy with
      | intro x hx => exact List.mem_map.mpr (Exists.intro x hx)
  have heq := nodup_length_eq_of_mem_iff hnd hB hiff
  rwa [List.length_map] at heq

/-- Partitioning a list by a Boolean predicate sums the two filtered lengths to `L.length`. -/
theorem filter_length_add_not {alpha : Type} (L : List alpha) (p : alpha -> Bool) :
    (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- Filtering preserves `Nodup`. -/
theorem nodup_filter {alpha : Type} {L : List alpha} (hL : L.Nodup) (p : alpha -> Bool) :
    (L.filter p).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hnd := List.nodup_cons.mp hL
    simp only [List.filter_cons]
    cases hp : p a
    . simp only [Bool.false_eq_true, ite_false]; exact ih hnd.2
    . simp only [ite_true, List.nodup_cons]
      exact And.intro (fun hm => hnd.1 (List.mem_filter.mp hm).1) (ih hnd.2)

/-- Disjoint duplicate-free append is duplicate-free. -/
theorem nodup_append_of_disjoint {alpha : Type} {A B : List alpha} (hA : A.Nodup) (hB : B.Nodup)
    (hdisj : forall x, Membership.mem A x -> Not (Membership.mem B x)) : (A ++ B).Nodup := by
  induction A with
  | nil => simpa using hB
  | cons a as ih =>
    have hnd := List.nodup_cons.mp hA
    rw [List.cons_append, List.nodup_cons]
    refine And.intro ?_ (ih hnd.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx)))
    intro hm
    cases List.mem_append.mp hm with
    | inl h1 => exact hnd.1 h1
    | inr h2 => exact hdisj a (List.mem_cons_self ..) h2

/-- Disjoint union cardinality for duplicate-free lists. -/
theorem nodup_length_union_disjoint {alpha : Type} [DecidableEq alpha] {A B C : List alpha}
    (hA : A.Nodup) (hB : B.Nodup) (hC : C.Nodup)
    (hdisj : forall x, Membership.mem A x -> Not (Membership.mem B x))
    (hiff : forall x, Membership.mem C x <-> Membership.mem A x \/ Membership.mem B x) :
    C.length = A.length + B.length := by
  have hAB := nodup_append_of_disjoint hA hB hdisj
  have hmem : forall x, Membership.mem C x <-> Membership.mem (A ++ B) x := fun x => by
    rw [List.mem_append]; exact hiff x
  have heq := nodup_length_eq_of_mem_iff hC hAB hmem
  rwa [List.length_append] at heq

/-- Strictly smaller length when a duplicate-free list misses an element of a superset list. -/
theorem nodup_length_lt_of_ssubset {alpha : Type} [DecidableEq alpha] {A B : List alpha}
    (hA : A.Nodup) (hsub : forall x, Membership.mem A x -> Membership.mem B x)
    {z : alpha} (hzB : Membership.mem B z) (hzA : Not (Membership.mem A z)) :
    A.length < B.length := by
  have hnd : (z :: A).Nodup := List.nodup_cons.mpr (And.intro hzA hA)
  have hsub' : forall x, Membership.mem (z :: A) x -> Membership.mem B x := by
    intro x hx
    cases List.mem_cons.mp hx with
    | inl h => subst h; exact hzB
    | inr h => exact hsub x h
  have hle := nodup_length_le_of_subset hnd hsub'
  simp only [List.length_cons] at hle; omega

/-- Fixed-point-free involution halves a duplicate-free set when partitioned by an antisymmetric
Boolean selector `sel`. -/
theorem nodup_involution_card {alpha : Type} [DecidableEq alpha] {L : List alpha}
    (hL : L.Nodup) (inv : alpha -> alpha) (sel : alpha -> Bool)
    (hinv_mem : forall x, Membership.mem L x -> Membership.mem L (inv x))
    (hinv_inv : forall x, Membership.mem L x -> inv (inv x) = x)
    (hsel : forall x, Membership.mem L x -> sel (inv x) = !(sel x)) :
    L.length = 2 * (L.filter sel).length := by
  let L0 := L.filter sel
  let L1 := L.filter (fun x => !(sel x))
  have h0 : L0.Nodup := nodup_filter hL sel
  have h1 : L1.Nodup := nodup_filter hL (fun x => !(sel x))
  have hbij : L0.length = L1.length := by
    apply nodup_length_eq_of_bij h0 h1 (f := inv)
    . intro x hx
      have hm := List.mem_filter.mp hx
      exact List.mem_filter.mpr (And.intro (hinv_mem x hm.1) (by rw [hsel x hm.1, hm.2]; rfl))
    . intro x y hx hy hxy
      have hmx := (List.mem_filter.mp hx).1
      have hmy := (List.mem_filter.mp hy).1
      rw [<- hinv_inv x hmx, <- hinv_inv y hmy, hxy]
    . intro y hy
      have hm := List.mem_filter.mp hy
      refine Exists.intro (inv y) (And.intro ?_ (hinv_inv y hm.1))
      refine List.mem_filter.mpr (And.intro (hinv_mem y hm.1) ?_)
      rw [hsel y hm.1]; exact hm.2
  have hsum := filter_length_add_not L sel
  change L0.length + L1.length = L.length at hsum
  change L.length = 2 * L0.length
  omega

/-- Any involution-free duplicate-free subset `S` of `L` has size at most `(L.filter sel).length`. -/
theorem nodup_involution_free_le {alpha : Type} [DecidableEq alpha] {L S : List alpha}
    (hS : S.Nodup) (inv : alpha -> alpha) (sel : alpha -> Bool)
    (hsub : forall x, Membership.mem S x -> Membership.mem L x)
    (hinv_mem : forall x, Membership.mem L x -> Membership.mem L (inv x))
    (hinv_inv : forall x, Membership.mem L x -> inv (inv x) = x)
    (hsel : forall x, Membership.mem L x -> sel (inv x) = !(sel x))
    (hfree : forall x, Membership.mem S x -> Not (Membership.mem S (inv x))) :
    S.length <= (L.filter sel).length := by
  let g : alpha -> alpha := fun x => if sel x then x else inv x
  apply nodup_length_le_of_inj hS (f := g)
  . intro x hx
    have hxL := hsub x hx
    dsimp only [g]
    cases hs : sel x
    . simp only [Bool.false_eq_true, ite_false]
      exact List.mem_filter.mpr (And.intro (hinv_mem x hxL) (by rw [hsel x hxL, hs]; rfl))
    . simp only [ite_true]
      exact List.mem_filter.mpr (And.intro hxL hs)
  . intro x y hx hy hxy
    have hxL := hsub x hx; have hyL := hsub y hy
    dsimp only [g] at hxy
    cases hsx : sel x <;> cases hsy : sel y
    . simp only [hsx, hsy, Bool.false_eq_true, ite_false] at hxy
      rw [<- hinv_inv x hxL, <- hinv_inv y hyL, hxy]
    . simp only [hsx, hsy, Bool.false_eq_true, ite_false, ite_true] at hxy
      exact absurd (by rw [hxy]; exact hy) (hfree x hx)
    . simp only [hsx, hsy, Bool.false_eq_true, ite_false, ite_true] at hxy
      exact absurd (by rw [<- hxy]; exact hx) (hfree y hy)
    . simp only [hsx, hsy, ite_true] at hxy
      exact hxy

/-- Sum of `f x` over elements of a list `L`. -/
def listSum {alpha : Type} (L : List alpha) (f : alpha -> Nat) : Nat :=
  match L with
  | [] => 0
  | x :: xs => f x + listSum xs f

/-- `listSum` distributes over list append. -/
theorem listSum_append {alpha : Type} (A B : List alpha) (f : alpha -> Nat) :
    listSum (A ++ B) f = listSum A f + listSum B f := by
  induction A with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, ih, Nat.add_assoc]

/-- Pointwise agreement on `L` implies equal `listSum`. -/
theorem listSum_congr {alpha : Type} {L : List alpha} {f g : alpha -> Nat}
    (h : forall x, Membership.mem L x -> f x = g x) : listSum L f = listSum L g := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [listSum, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- `listSum` is additive in the summed function. -/
theorem listSum_add {alpha : Type} (L : List alpha) (f g : alpha -> Nat) :
    listSum L (fun x => f x + g x) = listSum L f + listSum L g := by
  induction L with
  | nil => simp [listSum]
  | cons a as ih => simp only [listSum, ih]; omega

/-- `listSum` of a constant equals `L.length * c`. -/
theorem listSum_const {alpha : Type} (L : List alpha) (c : Nat) :
    listSum L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [listSum]
  | cons a as ih => simp only [listSum, ih, List.length_cons, Nat.succ_mul]; omega

/-- Factoring out a left constant multiplier from `listSum`. -/
theorem listSum_mul_const {alpha : Type} (L : List alpha) (c : Nat) (f : alpha -> Nat) :
    listSum L (fun x => c * f x) = c * listSum L f := by
  induction L with
  | nil => simp [listSum]
  | cons a as ih => simp only [listSum, ih, Nat.mul_add]

/-- `listSum` over `L.map g` composes with `g`. -/
theorem listSum_map {alpha beta : Type} (L : List alpha) (g : alpha -> beta) (f : beta -> Nat) :
    listSum (L.map g) f = listSum L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [listSum, ih]

/-- `listSum` over `L.flatMap g` sums the inner `listSum`s. -/
theorem listSum_flatMap {alpha beta : Type} (L : List alpha) (g : alpha -> List beta)
    (f : beta -> Nat) : listSum (L.flatMap g) f = listSum L (fun x => listSum (g x) f) := by
  induction L with
  | nil => rfl
  | cons a as ih => rw [List.flatMap_cons, listSum_append, listSum, ih]

/-- Helper: removing one occurrence of `x` from a duplicate-free list subtracts `f x` from `listSum`. -/
private def eraseFirst {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> List alpha
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseFirst x ys

private theorem eraseFirst_nodup {alpha : Type} [DecidableEq alpha] {x : alpha} {L : List alpha}
    (hL : L.Nodup) : (eraseFirst x L).Nodup := by
  induction L with
  | nil => simp [eraseFirst]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp hL
    simp only [eraseFirst]
    by_cases hxy : x = y
    . simp only [hxy, ite_true]; exact hnd.2
    . simp only [hxy, ite_false, List.nodup_cons]
      refine And.intro ?_ (ih hnd.2)
      intro hm
      have : Membership.mem ys y := by
        clear ih hnd hL hxy
        induction ys with
        | nil => simp [eraseFirst] at hm
        | cons z zs ih2 =>
          simp only [eraseFirst] at hm
          by_cases hxz : x = z
          . simp only [hxz, ite_true] at hm; exact List.mem_cons_of_mem z hm
          . simp only [hxz, ite_false, List.mem_cons] at hm
            cases hm with
            | inl h => exact by rw [h]; exact List.mem_cons_self ..
            | inr h => exact List.mem_cons_of_mem z (ih2 h)
      exact hnd.1 this

private theorem mem_eraseFirst_iff {alpha : Type} [DecidableEq alpha] {x z : alpha}
    {L : List alpha} (hL : L.Nodup) :
    Membership.mem (eraseFirst x L) z <-> Membership.mem L z /\ Ne z x := by
  induction L with
  | nil => simp [eraseFirst]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp hL
    simp only [eraseFirst]
    by_cases hxy : x = y
    . subst hxy; simp only [ite_true, List.mem_cons]
      constructor
      . intro hz; exact And.intro (Or.inr hz) (fun h => hnd.1 (by rw [<- h]; exact hz))
      . intro hz
        cases hz.1 with
        | inl h => exact absurd h hz.2
        | inr h => exact h
    . simp only [hxy, ite_false, List.mem_cons, ih hnd.2]
      constructor
      . intro hz
        cases hz with
        | inl h => subst h; exact And.intro (Or.inl rfl) (Ne.symm hxy)
        | inr h => exact And.intro (Or.inr h.1) h.2
      . intro hz
        cases hz.1 with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (And.intro h hz.2)

private theorem listSum_eraseFirst {alpha : Type} [DecidableEq alpha] {x : alpha} {L : List alpha}
    (hx : Membership.mem L x) (f : alpha -> Nat) :
    listSum L f = f x + listSum (eraseFirst x L) f := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [eraseFirst]
    by_cases hxy : x = y
    . subst hxy; simp only [ite_true, listSum]
    . simp only [hxy, ite_false, listSum]
      cases List.mem_cons.mp hx with
      | inl h => exact absurd h hxy
      | inr hm => have := ih hm; omega

/-- Two duplicate-free lists with identical membership have identical `listSum`. -/
theorem listSum_eq_of_mem_iff {alpha : Type} [DecidableEq alpha] {A B : List alpha}
    (hA : A.Nodup) (hB : B.Nodup) (hiff : forall x, Membership.mem A x <-> Membership.mem B x)
    (f : alpha -> Nat) : listSum A f = listSum B f := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b bs => exact absurd ((hiff b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a as ih =>
    have hnd := List.nodup_cons.mp hA
    have haB : Membership.mem B a := (hiff a).mp (List.mem_cons_self ..)
    rw [listSum, listSum_eraseFirst haB f]
    congr 1
    apply ih hnd.2 (eraseFirst_nodup hB)
    intro z
    rw [mem_eraseFirst_iff hB, <- hiff z, List.mem_cons]
    constructor
    . intro hz; exact And.intro (Or.inr hz) (fun h => hnd.1 (by rw [<- h]; exact hz))
    . intro hz
      cases hz.1 with
      | inl h => exact absurd h hz.2
      | inr h => exact h

/-- Reindexing `listSum` along a bijection between duplicate-free lists. -/
theorem listSum_bij {alpha beta : Type} [DecidableEq beta] {A : List alpha} {B : List beta}
    {g : alpha -> beta} (hA : A.Nodup) (hB : B.Nodup)
    (hmap : forall x, Membership.mem A x -> Membership.mem B (g x))
    (hinj : forall x y, Membership.mem A x -> Membership.mem A y -> g x = g y -> x = y)
    (hsurj : forall y, Membership.mem B y -> Exists fun x => Membership.mem A x /\ g x = y)
    (f : beta -> Nat) : listSum A (fun x => f (g x)) = listSum B f := by
  rw [<- listSum_map]
  apply listSum_eq_of_mem_iff (nodup_map_of_inj_on hA hinj) hB
  intro y
  constructor
  . intro hy
    cases List.mem_map.mp hy with
    | intro x hx => rw [<- hx.2]; exact hmap x hx.1
  . intro hy
    cases hsurj y hy with
    | intro x hx => exact List.mem_map.mpr (Exists.intro x hx)

/-- Splitting `listSum` over a disjoint duplicate-free union `C = A union B`. -/
theorem listSum_union_disjoint {alpha : Type} [DecidableEq alpha] {A B C : List alpha}
    (hA : A.Nodup) (hB : B.Nodup) (hC : C.Nodup)
    (hdisj : forall x, Membership.mem A x -> Not (Membership.mem B x))
    (hiff : forall x, Membership.mem C x <-> Membership.mem A x \/ Membership.mem B x)
    (f : alpha -> Nat) : listSum C f = listSum A f + listSum B f := by
  rw [<- listSum_append]
  apply listSum_eq_of_mem_iff hC (nodup_append_of_disjoint hA hB hdisj)
  intro x; rw [List.mem_append]; exact hiff x

/-- Duplicate-free list of all binary words of length `n`. -/
def allBinWords : Nat -> List (List (Fin 2))
  | 0 => [[]]
  | n + 1 => (allBinWords n).map (fun u => b0 :: u) ++ (allBinWords n).map (fun u => b1 :: u)

/-- `allBinWords n` is duplicate-free. -/
theorem allBinWords_nodup (n : Nat) : (allBinWords n).Nodup := by
  induction n with
  | zero => simp [allBinWords]
  | succ n ih =>
    apply nodup_append_of_disjoint
    . exact nodup_map_of_inj_on ih (fun _ _ _ _ h => (List.cons.inj h).2)
    . exact nodup_map_of_inj_on ih (fun _ _ _ _ h => (List.cons.inj h).2)
    . intro x hx1 hx2
      cases List.mem_map.mp hx1 with
      | intro u hu =>
        cases List.mem_map.mp hx2 with
        | intro v hv =>
          have h := (List.cons.inj (hu.2.trans hv.2.symm)).1
          exact b0_ne_b1 h

/-- Membership in `allBinWords n` holds iff `u.length = n`. -/
theorem mem_allBinWords_iff (n : Nat) (u : List (Fin 2)) :
    Membership.mem (allBinWords n) u <-> u.length = n := by
  induction n generalizing u with
  | zero =>
    cases u with
    | nil => simp [allBinWords]
    | cons _ _ => simp [allBinWords]
  | succ n ih =>
    simp only [allBinWords, List.mem_append, List.mem_map]
    cases u with
    | nil => simp
    | cons a us =>
      constructor
      . intro h
        cases h with
        | inl h0 =>
          cases h0 with
          | intro v hv =>
            have heq := (List.cons.inj hv.2).2
            subst heq; simp [(ih v).mp hv.1]
        | inr h1 =>
          cases h1 with
          | intro v hv =>
            have heq := (List.cons.inj hv.2).2
            subst heq; simp [(ih v).mp hv.1]
      . intro hlen
        have hlen' : us.length = n := by simp at hlen; exact hlen
        cases fin2_cases a with
        | inl ha => subst ha; exact Or.inl (Exists.intro us (And.intro ((ih us).mpr hlen') rfl))
        | inr ha => subst ha; exact Or.inr (Exists.intro us (And.intro ((ih us).mpr hlen') rfl))

/-- Duplicate-free list of all `Nat` lists of length `n` with every entry `< bound`. -/
def allBoundLists (bound : Nat) : Nat -> List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range bound).flatMap fun x => (allBoundLists bound n).map (fun xs => x :: xs)

/-- Helper: `Nodup` of `flatMap` when outer list is `Nodup`, each bucket is `Nodup`, and
distinct outer keys produce disjoint buckets. -/
theorem nodup_flatMap_of_disjoint {alpha beta : Type} {L : List alpha} {g : alpha -> List beta}
    (hL : L.Nodup) (hbucket : forall x, Membership.mem L x -> (g x).Nodup)
    (hdisj : forall x y z, Membership.mem L x -> Membership.mem L y -> Ne x y ->
      Membership.mem (g x) z -> Not (Membership.mem (g y) z)) :
    (L.flatMap g).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hnd := List.nodup_cons.mp hL
    rw [List.flatMap_cons]
    apply nodup_append_of_disjoint (hbucket a (List.mem_cons_self ..))
    . exact ih hnd.2 (fun x hx => hbucket x (List.mem_cons_of_mem a hx))
        (fun x y z hx hy => hdisj x y z (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))
    . intro z hza hzas
      cases List.mem_flatMap.mp hzas with
      | intro y hy =>
        have hne : Ne a y := fun h => hnd.1 (by rw [h]; exact hy.1)
        exact hdisj a y z (List.mem_cons_self ..) (List.mem_cons_of_mem a hy.1) hne hza hy.2

/-- `allBoundLists bound n` is duplicate-free. -/
theorem allBoundLists_nodup (bound n : Nat) : (allBoundLists bound n).Nodup := by
  induction n with
  | zero => simp [allBoundLists]
  | succ n ih =>
    apply nodup_flatMap_of_disjoint List.nodup_range
    . intro x _; exact nodup_map_of_inj_on ih (fun _ _ _ _ h => (List.cons.inj h).2)
    . intro x y z _ _ hne hz1 hz2
      cases List.mem_map.mp hz1 with
      | intro u hu =>
        cases List.mem_map.mp hz2 with
        | intro v hv => exact hne (List.cons.inj (hu.2.trans hv.2.symm)).1

/-- Membership in `allBoundLists bound n` holds iff `p.length = n` and all entries `< bound`. -/
theorem mem_allBoundLists_iff (bound n : Nat) (p : List Nat) :
    Membership.mem (allBoundLists bound n) p <->
      p.length = n /\ forall x, Membership.mem p x -> x < bound := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [allBoundLists]
    | cons _ _ => simp [allBoundLists]
  | succ n ih =>
    simp only [allBoundLists, List.mem_flatMap, List.mem_range, List.mem_map]
    cases p with
    | nil => simp
    | cons a as =>
      constructor
      . intro h
        cases h with
        | intro x hx =>
          cases hx.2 with
          | intro v hv =>
            cases List.cons.inj hv.2 with
            | intro hxa hsa =>
              subst hxa; subst hsa
              have hv' := (ih v).mp hv.1
              refine And.intro (by simp [hv'.1]) ?_
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact hx.1
              | inr h => exact hv'.2 z h
      . intro h
        have hlen' : as.length = n := by simp at h; exact h.1
        refine Exists.intro a (And.intro (h.2 a (List.mem_cons_self ..)) ?_)
        refine Exists.intro as (And.intro ((ih as).mpr (And.intro hlen'
          (fun z hz => h.2 z (List.mem_cons_of_mem a hz)))) rfl)

/-! ## Section 2: Permutations as 1-Indexed Rank Lists, `permAt`, and Conjugacy (Lemma 6) -/

/-- A valid permutation of length `n`: duplicate-free list of length `n` with entries in `{1..n}`. -/
def IsPerm (p : List Nat) (n : Nat) : Prop :=
  p.length = n /\ (forall x, Membership.mem p x -> 1 <= x /\ x <= n) /\ p.Nodup

/-- Every permutation `p` of length `n` hits every value `v` with `1 <= v <= n`. -/
theorem isPerm_surj {p : List Nat} {n : Nat} (hp : IsPerm p n) {v : Nat} (hv1 : 1 <= v)
    (hvn : v <= n) : Membership.mem p v := by
  apply Classical.byContradiction
  intro hnot
  let univ := (List.range n).map (fun t => t + 1)
  have hvU : Membership.mem univ v :=
    List.mem_map.mpr (Exists.intro (v - 1) (And.intro (List.mem_range.mpr (by omega)) (by omega)))
  have hsub : forall x, Membership.mem p x -> Membership.mem univ x := by
    intro x hx
    have hxb := hp.2.1 x hx
    exact List.mem_map.mpr
      (Exists.intro (x - 1) (And.intro (List.mem_range.mpr (by omega)) (by omega)))
  have hlt := nodup_length_lt_of_ssubset hp.2.2 hsub hvU hnot
  have hlenp : p.length = n := hp.1
  have hlenU : univ.length = n := by simp [univ]
  omega

/-- A list is duplicate-free iff its indexed element access is injective. -/
theorem nodup_iff_inj_getElem {alpha : Type} {L : List alpha} :
    L.Nodup <-> forall i j (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj -> i = j := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons, ih]
    constructor
    . intro h i j hi hj heq
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact absurd (by rw [heq]; exact List.getElem_mem (by simp at hj; omega : j' < as.length)) h.1
      | succ i' =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact absurd (by rw [<- heq]; exact List.getElem_mem (by simp at hi; omega : i' < as.length)) h.1
        | succ j' =>
          simp only [List.getElem_cons_succ] at heq
          exact congrArg Nat.succ (h.2 i' j' (by simp at hi; omega) (by simp at hj; omega) heq)
    . intro hinj
      refine And.intro ?_ ?_
      . intro hm
        cases List.mem_iff_getElem.mp hm with
        | intro j hj =>
          cases hj with
          | intro hjl hja =>
            have h0 := hinj 0 (j + 1) (by simp) (by simp; omega) (by simp [hja])
            omega
      . intro i j hi hj heq
        exact Nat.succ.inj (hinj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by simpa using heq))

/-- Distinct indices in a permutation hold distinct values. -/
theorem isPerm_getElem_ne {p : List Nat} {n : Nat} (hp : IsPerm p n) {i j : Nat}
    (hi : i < p.length) (hj : j < p.length) (hne : Ne i j) : Ne (p[i]'hi) (p[j]'hj) := by
  intro heq
  exact hne ((nodup_iff_inj_getElem.mp hp.2.2) i j hi hj heq)

/-- Exact rank identity for any permutation `p` of length `n`:
`p[t] = 1 + |{s < n | p[s] < p[t]}|`. -/
theorem isPerm_getElem_eq_rank {p : List Nat} {n : Nat} (hp : IsPerm p n) {t : Nat}
    (ht : t < p.length) :
    p[t]'ht = 1 + ((List.range n).filter fun s =>
      if hs : s < p.length then decide (p[s]'hs < p[t]'ht) else false).length := by
  have hlen : p.length = n := hp.1
  let val := p[t]'ht
  have hvb := hp.2.1 val (List.getElem_mem ht)
  let S := (List.range n).filter fun s =>
    if hs : s < p.length then decide (p[s]'hs < val) else false
  let T := (List.range (val - 1)).map (fun t => t + 1)
  have hS_nd : S.Nodup := nodup_filter List.nodup_range _
  have hT_nd : T.Nodup := nodup_map_of_inj_on List.nodup_range (fun _ _ _ _ h => by omega)
  have hbij : S.length = T.length := by
    apply nodup_length_eq_of_bij hS_nd hT_nd (f := fun s => if hs : s < p.length then p[s]'hs else 0)
    . intro s hs
      have hm := List.mem_filter.mp hs
      have hsn : s < p.length := by have := List.mem_range.mp hm.1; omega
      simp only [hsn, dite_true, decide_eq_true_eq] at hm |-
      have hsb := hp.2.1 (p[s]'hsn) (List.getElem_mem hsn)
      exact List.mem_map.mpr
        (Exists.intro (p[s]'hsn - 1) (And.intro (List.mem_range.mpr (by omega)) (by omega)))
    . intro s1 s2 hs1 hs2 heq
      have h1 : s1 < p.length := by have := List.mem_range.mp (List.mem_filter.mp hs1).1; omega
      have h2 : s2 < p.length := by have := List.mem_range.mp (List.mem_filter.mp hs2).1; omega
      simp only [h1, h2, dite_true] at heq
      exact (nodup_iff_inj_getElem.mp hp.2.2) s1 s2 h1 h2 heq
    . intro y hy
      cases List.mem_map.mp hy with
      | intro z hz =>
        have hzr := List.mem_range.mp hz.1
        have hy_mem : Membership.mem p y := isPerm_surj hp (by omega) (by omega)
        cases List.mem_iff_getElem.mp hy_mem with
        | intro s hs =>
          cases hs with
          | intro hsp hsy =>
            refine Exists.intro s (And.intro ?_ (by simp only [hsp, dite_true]; exact hsy))
            refine List.mem_filter.mpr (And.intro (List.mem_range.mpr (by omega)) ?_)
            simp only [hsp, dite_true, decide_eq_true_eq]; omega
  have hT_len : T.length = val - 1 := by simp [T]
  change val = 1 + S.length
  omega

/-- Relational extensionality: two length-`n` permutations with identical pairwise `<` relations
are equal. -/
theorem isPerm_eq_of_rel_iff {p q : List Nat} {n : Nat} (hp : IsPerm p n) (hq : IsPerm q n)
    (hrel : forall t s (ht : t < n) (hs : s < n), t < s ->
      (p[t]'(by rw [hp.1]; exact ht) < p[s]'(by rw [hp.1]; exact hs) <->
       q[t]'(by rw [hq.1]; exact ht) < q[s]'(by rw [hq.1]; exact hs))) :
    p = q := by
  have hall : forall s t (hs : s < n) (ht : t < n),
      (p[s]'(by rw [hp.1]; exact hs) < p[t]'(by rw [hp.1]; exact ht) <->
       q[s]'(by rw [hq.1]; exact hs) < q[t]'(by rw [hq.1]; exact ht)) := by
    intro s t hs ht
    by_cases hst : s < t
    . exact hrel s t hs ht hst
    . by_cases hts : t < s
      . have hne_p := isPerm_getElem_ne hp (by rw [hp.1]; exact hs) (by rw [hp.1]; exact ht) (by omega)
        have hne_q := isPerm_getElem_ne hq (by rw [hq.1]; exact hs) (by rw [hq.1]; exact ht) (by omega)
        have hr := hrel t s ht hs hts
        constructor <;> intro h <;> omega
      . have heq : s = t := by omega
        subst heq; exact Iff.intro (fun h => by omega) (fun h => by omega)
  apply List.ext_getElem (hp.1.trans hq.1.symm)
  intro t ht1 ht2
  have htn : t < n := by rw [<- hp.1]; exact ht1
  rw [isPerm_getElem_eq_rank hp ht1, isPerm_getElem_eq_rank hq ht2]
  congr 2
  apply List.filter_congr
  intro s hs
  have hsn : s < n := List.mem_range.mp hs
  have hsp : s < p.length := by rw [hp.1]; exact hsn
  have hsq : s < q.length := by rw [hq.1]; exact hsn
  simp only [hsp, hsq, dite_true]
  by_cases h : p[s]'hsp < p[t]'ht1
  . simp only [h, decide_true, (hall s t hsn htn).mp h]
  . have hq_n : Not (q[s]'hsq < q[t]'ht2) := fun h' => h ((hall s t hsn htn).mpr h')
    simp only [h, hq_n, decide_false]

/-- Computable 1-indexed rank permutation generated by the occurrence of length `n` at index `m`
in `omegaOf phi hl`. -/
def permAt {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (m n : Nat) : List Nat :=
  (List.range n).map fun t =>
    1 + ((List.range n).filter fun s => lexLtDec phi hl (m + s) (m + t)).length

/-- Length of `permAt phi hl m n` is `n`. -/
theorem permAt_length {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (m n : Nat) :
    (permAt phi hl m n).length = n := by simp [permAt]

/-- Indexing into `permAt phi hl m n`. -/
theorem permAt_getElem {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (m n t : Nat)
    (ht : t < (permAt phi hl m n).length) :
    (permAt phi hl m n)[t]'ht =
      1 + ((List.range n).filter fun s => lexLtDec phi hl (m + s) (m + t)).length := by
  simp [permAt]

/-- Order-preservation: for distinct `t, s < n`, `(permAt ...)[t] < (permAt ...)[s]` iff
`lexLt w (m + t) (m + s)`. -/
theorem permAt_lt_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (m n : Nat) {t s : Nat} (ht : t < n) (hs : s < n) :
    (permAt phi hl m n)[t]'(by rw [permAt_length]; exact ht) <
      (permAt phi hl m n)[s]'(by rw [permAt_length]; exact hs) <->
    lexLt (omegaOf phi hl) (m + t) (m + s) := by
  have hfwd : forall (a b : Nat) (ha : a < n) (hb : b < n),
      lexLt (omegaOf phi hl) (m + a) (m + b) ->
      (permAt phi hl m n)[a]'(by rw [permAt_length]; exact ha) <
      (permAt phi hl m n)[b]'(by rw [permAt_length]; exact hb) := by
    intro a b ha hb hlt
    rw [permAt_getElem, permAt_getElem]
    let A := (List.range n).filter fun r => lexLtDec phi hl (m + r) (m + a)
    let B := (List.range n).filter fun r => lexLtDec phi hl (m + r) (m + b)
    have hndA : A.Nodup := nodup_filter List.nodup_range _
    have hsub : forall r, Membership.mem A r -> Membership.mem B r := by
      intro r hr
      have hm := List.mem_filter.mp hr
      refine List.mem_filter.mpr (And.intro hm.1 ?_)
      rw [lexLtDec_eq_true_iff hql] at hm |-
      exact lexLt_trans _ hm.2 hlt
    have haB : Membership.mem B a :=
      List.mem_filter.mpr (And.intro (List.mem_range.mpr ha) ((lexLtDec_eq_true_iff hql _ _).mpr hlt))
    have haNotA : Not (Membership.mem A a) := by
      intro hm
      have h1 := (lexLtDec_eq_true_iff hql _ _).mp (List.mem_filter.mp hm).2
      exact lexLt_irrefl _ _ h1
    have hltLen := nodup_length_lt_of_ssubset hndA hsub haB haNotA
    change 1 + A.length < 1 + B.length; omega
  constructor
  . intro hlt
    by_cases heq : t = s
    . subst heq; omega
    . cases lexLt_trichotomy hql (show Ne (m + t) (m + s) by omega) with
      | inl h1 => exact h1
      | inr h2 => have := hfwd s t hs ht h2; omega
  . exact hfwd t s ht hs

/-- Every `permAt phi hl m n` is a valid permutation (`IsPerm`) of length `n`. -/
theorem permAt_isPerm {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (m n : Nat) : IsPerm (permAt phi hl m n) n := by
  refine And.intro (permAt_length phi hl m n) (And.intro ?_ ?_)
  . intro x hx
    cases List.mem_map.mp hx with
    | intro t ht =>
      have htn := List.mem_range.mp ht.1
      rw [<- ht.2]
      let A := (List.range n).filter fun s => lexLtDec phi hl (m + s) (m + t)
      have hndA : A.Nodup := nodup_filter List.nodup_range _
      have htNotA : Not (Membership.mem A t) := by
        intro hm
        exact lexLt_irrefl _ _ ((lexLtDec_eq_true_iff hql _ _).mp (List.mem_filter.mp hm).2)
      have hlt := nodup_length_lt_of_ssubset hndA (fun r hr => (List.mem_filter.mp hr).1)
        (List.mem_range.mpr htn) htNotA
      rw [List.length_range] at hlt
      change 1 <= 1 + A.length /\ 1 + A.length <= n; omega
  . rw [nodup_iff_inj_getElem]
    intro i j hi hj heq
    have hin : i < n := by rw [permAt_length] at hi; exact hi
    have hjn : j < n := by rw [permAt_length] at hj; exact hj
    apply Classical.byContradiction
    intro hne
    cases lexLt_trichotomy hql (show Ne (m + i) (m + j) by omega) with
    | inl h1 => have := (permAt_lt_iff hql m n hin hjn).mpr h1; omega
    | inr h2 => have := (permAt_lt_iff hql m n hjn hin).mpr h2; omega

/-- Every `permAt phi hl m n` lies in `allBoundLists (n + 1) n`. -/
theorem permAt_mem_allBoundLists {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (m n : Nat) :
    Membership.mem (allBoundLists (n + 1) n) (permAt phi hl m n) := by
  have hp := permAt_isPerm hql m n
  exact (mem_allBoundLists_iff (n + 1) n _).mpr (And.intro hp.1 (fun x hx => by have := hp.2.1 x hx; omega))

/-- Equality criterion for `permAt`: two occurrences generate the same length-`n` permutation iff
they induce identical pairwise `lexLt` relations on all `0 <= t < s < n`. -/
theorem permAt_eq_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (m1 m2 n : Nat) :
    permAt phi hl m1 n = permAt phi hl m2 n <->
      forall t s, t < s -> s < n ->
        (lexLt (omegaOf phi hl) (m1 + t) (m1 + s) <-> lexLt (omegaOf phi hl) (m2 + t) (m2 + s)) := by
  constructor
  . intro heq t s hts hsn
    rw [<- permAt_lt_iff hql m1 n (by omega) hsn, <- permAt_lt_iff hql m2 n (by omega) hsn]
    simp only [heq]
  . intro hrel
    apply isPerm_eq_of_rel_iff (permAt_isPerm hql m1 n) (permAt_isPerm hql m2 n)
    intro t s ht hs hts
    rw [permAt_lt_iff hql m1 n ht hs, permAt_lt_iff hql m2 n ht hs]
    exact hrel t s hts hs

/-- Two permutations `p, q` of length `n >= 2` are conjugate (`p ~ q`) when they agree on all
pairwise `<` relations except the extreme pair `(0, n - 1)`. -/
structure IsConjugate (p q : List Nat) : Prop where
  -- Length at least `2`.
  len_ge : 2 <= p.length
  -- Equal lengths.
  len_eq : p.length = q.length
  -- `p` is a valid permutation.
  perm_p : IsPerm p p.length
  -- `q` is a valid permutation.
  perm_q : IsPerm q q.length
  -- Non-extreme pairwise orderings coincide.
  non_ext : forall t s (ht : t < p.length) (hs : s < p.length),
    t < s -> Not (t = 0 /\ s = p.length - 1) ->
      (p[t]'ht < p[s]'hs <-> q[t]'(by omega) < q[s]'(by omega))
  -- Extreme pair `(0, n - 1)` reverses.
  ext_flip : p[0]'(by omega) < p[p.length - 1]'(by omega) <->
    Not (q[0]'(by omega) < q[p.length - 1]'(by omega))

/-- Symmetry of `IsConjugate`. -/
theorem isConjugate_symm {p q : List Nat} (h : IsConjugate p q) : IsConjugate q p := by
  have h2 := h.len_ge; have hlen := h.len_eq
  refine { len_ge := by omega, len_eq := hlen.symm, perm_p := h.perm_q, perm_q := h.perm_p,
           non_ext := ?_, ext_flip := ?_ }
  . intro t s ht hs hts hne
    exact (h.non_ext t s (by omega) (by omega) hts (by omega)).symm
  . have he := h.ext_flip
    have hlp : p[p.length - 1]'(by omega) = p[q.length - 1]'(by omega) := list_getElem_congr (by omega) _ _
    have hlq : q[p.length - 1]'(by omega) = q[q.length - 1]'(by omega) := list_getElem_congr (by omega) _ _
    rw [hlp, hlq] at he
    exact Iff.intro (fun hq hp => (he.mp hp) hq)
      (fun hnp => Classical.byContradiction (fun hnq => hnp (he.mpr hnq)))

/-- Irreflexivity of `IsConjugate`. -/
theorem isConjugate_irrefl (p : List Nat) : Not (IsConjugate p p) := fun h => by
  have h2 := h.len_ge; have he := h.ext_flip
  by_cases hlt : p[0]'(by omega) < p[p.length - 1]'(by omega)
  . exact (he.mp hlt) hlt
  . exact hlt (he.mpr hlt)

/-- Conjugate permutations are distinct. -/
theorem isConjugate_ne {p q : List Nat} (h : IsConjugate p q) : Ne p q := fun heq => by
  rw [<- heq] at h; exact isConjugate_irrefl p h

/-- Relational characterization of `IsConjugate` for `permAt` (`2 <= n`). -/
theorem permAt_isConjugate_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (m1 m2 n : Nat) (hn : 2 <= n) :
    IsConjugate (permAt phi hl m1 n) (permAt phi hl m2 n) <->
      (forall t s, t < s -> s < n -> Not (t = 0 /\ s = n - 1) ->
        (lexLt (omegaOf phi hl) (m1 + t) (m1 + s) <-> lexLt (omegaOf phi hl) (m2 + t) (m2 + s))) /\
      (lexLt (omegaOf phi hl) (m1 + 0) (m1 + (n - 1)) <->
        Not (lexLt (omegaOf phi hl) (m2 + 0) (m2 + (n - 1)))) := by
  have hl1 := permAt_length phi hl m1 n
  have hl2 := permAt_length phi hl m2 n
  constructor
  . intro h
    refine And.intro ?_ ?_
    . intro t s hts hsn hne
      have h1 := h.non_ext t s (by omega) (by omega) hts (by omega)
      rwa [permAt_lt_iff hql m1 n (by omega) hsn, permAt_lt_iff hql m2 n (by omega) hsn] at h1
    . have h2 := h.ext_flip
      have e1 : (permAt phi hl m1 n)[(permAt phi hl m1 n).length - 1]'(by omega) =
          (permAt phi hl m1 n)[n - 1]'(by omega) := list_getElem_congr (by omega) _ _
      have e2 : (permAt phi hl m2 n)[(permAt phi hl m1 n).length - 1]'(by omega) =
          (permAt phi hl m2 n)[n - 1]'(by omega) := list_getElem_congr (by omega) _ _
      rw [e1, e2, permAt_lt_iff hql m1 n (by omega) (by omega),
        permAt_lt_iff hql m2 n (by omega) (by omega)] at h2
      exact h2
  . intro h
    refine { len_ge := by omega, len_eq := by omega,
             perm_p := by rw [hl1]; exact permAt_isPerm hql m1 n,
             perm_q := by rw [hl2]; exact permAt_isPerm hql m2 n,
             non_ext := ?_, ext_flip := ?_ }
    . intro t s ht hs hts hne
      have h1 := h.1 t s hts (by omega) (by omega)
      rwa [<- permAt_lt_iff hql m1 n (by omega) (by omega),
        <- permAt_lt_iff hql m2 n (by omega) (by omega)] at h1
    . have e1 : (permAt phi hl m1 n)[(permAt phi hl m1 n).length - 1]'(by omega) =
          (permAt phi hl m1 n)[n - 1]'(by omega) := list_getElem_congr (by omega) _ _
      have e2 : (permAt phi hl m2 n)[(permAt phi hl m1 n).length - 1]'(by omega) =
          (permAt phi hl m2 n)[n - 1]'(by omega) := list_getElem_congr (by omega) _ _
      rw [e1, e2, permAt_lt_iff hql m1 n (by omega) (by omega),
        permAt_lt_iff hql m2 n (by omega) (by omega)]
      exact h.2

/-- Swap the first and last entries of a list (identity for length `< 2`). -/
def swapEnds (p : List Nat) : List Nat :=
  if h : 2 <= p.length then
    List.ofFn fun i : Fin p.length =>
      if i.val = 0 then p[p.length - 1]'(by omega)
      else if i.val = p.length - 1 then p[0]'(by omega)
      else p[i.val]'i.isLt
  else p

/-- Length of `swapEnds p` equals `p.length`. -/
theorem swapEnds_length (p : List Nat) : (swapEnds p).length = p.length := by
  unfold swapEnds
  by_cases h : 2 <= p.length
  . simp only [h, dite_true, List.length_ofFn]
  . simp only [h, dite_false]

/-- Element access into `swapEnds p` when `2 <= p.length`. -/
theorem swapEnds_getElem {p : List Nat} (hp : 2 <= p.length) (t : Nat)
    (ht : t < (swapEnds p).length) :
    (swapEnds p)[t]'ht =
      if t = 0 then p[p.length - 1]'(by omega)
      else if t = p.length - 1 then p[0]'(by omega)
      else p[t]'(by rw [swapEnds_length] at ht; exact ht) := by
  have ht' : t < p.length := by rw [swapEnds_length] at ht; exact ht
  simp only [swapEnds, hp, dite_true, List.getElem_ofFn]

/-- `swapEnds` is an involution on all lists. -/
theorem swapEnds_invol (p : List Nat) : swapEnds (swapEnds p) = p := by
  by_cases h : 2 <= p.length
  . apply List.ext_getElem (by rw [swapEnds_length, swapEnds_length])
    intro t ht1 ht2
    have h2 : 2 <= (swapEnds p).length := by rw [swapEnds_length]; exact h
    rw [swapEnds_getElem h2 t ht1]
    have hl : (swapEnds p).length = p.length := swapEnds_length p
    by_cases ht0 : t = 0
    . subst ht0; simp only [ite_true]
      have hidx : (swapEnds p)[(swapEnds p).length - 1]'(by omega) = (swapEnds p)[p.length - 1]'(by omega) :=
        list_getElem_congr (by omega) _ _
      rw [hidx, swapEnds_getElem h (p.length - 1) (by omega)]
      have hne : Ne (p.length - 1) 0 := by omega
      simp only [hne, ite_false, ite_true]
    . simp only [ht0, ite_false]
      by_cases htl : t = (swapEnds p).length - 1
      . simp only [htl, ite_true]
        rw [swapEnds_getElem h 0 (by omega)]; simp only [ite_true]
        exact list_getElem_congr (by omega) _ _
      . simp only [htl, ite_false]
        rw [swapEnds_getElem h t (by omega)]
        have htl' : Ne t (p.length - 1) := by omega
        simp only [ht0, htl', ite_false]
  . simp only [swapEnds, h, dite_false]

/-- `swapEnds` preserves `IsPerm`. -/
theorem swapEnds_isPerm {p : List Nat} {n : Nat} (hp : IsPerm p n) : IsPerm (swapEnds p) n := by
  by_cases h2 : 2 <= p.length
  . have hlen : (swapEnds p).length = n := (swapEnds_length p).trans hp.1
    refine And.intro hlen (And.intro ?_ ?_)
    . intro x hx
      cases List.mem_iff_getElem.mp hx with
      | intro t ht =>
        cases ht with
        | intro htl hxt =>
          rw [<- hxt, swapEnds_getElem h2 t htl]
          split
          . exact hp.2.1 _ (List.getElem_mem _)
          . split
            . exact hp.2.1 _ (List.getElem_mem _)
            . exact hp.2.1 _ (List.getElem_mem _)
    . rw [nodup_iff_inj_getElem]
      intro i j hi hj heq
      rw [swapEnds_getElem h2 i hi, swapEnds_getElem h2 j hj] at heq
      have hinj := nodup_iff_inj_getElem.mp hp.2.2
      have hne0 : Ne (p.length - 1) 0 := by omega
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
      . omega
      . by_cases hjl : j = p.length - 1
        . simp only [hi0, hjl, hne0, ite_true, ite_false] at heq
          have := hinj (p.length - 1) 0 (by omega) (by omega) heq; omega
        . simp only [hi0, hj0, hjl, ite_true, ite_false] at heq
          have := hinj (p.length - 1) j (by omega) (by rw [swapEnds_length] at hj; exact hj) heq; omega
      . by_cases hil : i = p.length - 1
        . simp only [hil, hj0, hne0, ite_true, ite_false] at heq
          have := hinj 0 (p.length - 1) (by omega) (by omega) heq; omega
        . simp only [hi0, hj0, hil, ite_true, ite_false] at heq
          have := hinj i (p.length - 1) (by rw [swapEnds_length] at hi; exact hi) (by omega) heq; omega
      . by_cases hil : i = p.length - 1 <;> by_cases hjl : j = p.length - 1
        . omega
        . simp only [hj0, hil, hjl, hne0, ite_true, ite_false] at heq
          have := hinj 0 j (by omega) (by rw [swapEnds_length] at hj; exact hj) heq; omega
        . simp only [hi0, hil, hjl, hne0, ite_true, ite_false] at heq
          have := hinj i 0 (by rw [swapEnds_length] at hi; exact hi) (by omega) heq; omega
        . simp only [hi0, hj0, hil, hjl, ite_false] at heq
          exact hinj i j (by rw [swapEnds_length] at hi; exact hi) (by rw [swapEnds_length] at hj; exact hj) heq
  . simp only [swapEnds, h2, dite_false]; exact hp

/-- **Lemma 6 (Valyuzhenich 2014, p. 103):** A length-`n` permutation `p` (`n >= 2`) admits a
conjugate `q` iff `|p[0] - p[n-1]| = 1`, and the conjugate is uniquely `q = swapEnds p`. -/
theorem lemma6_conjugate_iff_abs_diff_one {p q : List Nat} :
    IsConjugate p q <->
      Exists fun h2 : 2 <= p.length =>
        IsPerm p p.length /\
        (p[0]'(by omega) + 1 = p[p.length - 1]'(by omega) \/
         p[p.length - 1]'(by omega) + 1 = p[0]'(by omega)) /\
        q = swapEnds p := by
  constructor
  . intro hc
    have h2 : 2 <= p.length := hc.len_ge
    have hlen : p.length = q.length := hc.len_eq
    have hp : IsPerm p p.length := hc.perm_p
    have hq : IsPerm q p.length := by rw [hlen]; exact hc.perm_q
    have hdiff1 : p[0]'(by omega) + 1 = p[p.length - 1]'(by omega) \/
        p[p.length - 1]'(by omega) + 1 = p[0]'(by omega) := by
      have hne := isPerm_getElem_ne hp (by omega : 0 < p.length) (by omega : p.length - 1 < p.length) (by omega)
      apply Classical.byContradiction
      intro hno
      have hmid_ex : Exists fun mid =>
          (p[0]'(by omega) < mid /\ mid < p[p.length - 1]'(by omega)) \/
          (p[p.length - 1]'(by omega) < mid /\ mid < p[0]'(by omega)) := by
        by_cases hlt : p[0]'(by omega) < p[p.length - 1]'(by omega)
        . exact Exists.intro (p[0]'(by omega) + 1) (Or.inl (And.intro (by omega) (by omega)))
        . exact Exists.intro (p[p.length - 1]'(by omega) + 1) (Or.inr (And.intro (by omega) (by omega)))
      cases hmid_ex with
      | intro mid hmid =>
        have hb0 := hp.2.1 _ (List.getElem_mem (by omega : 0 < p.length))
        have hbl := hp.2.1 _ (List.getElem_mem (by omega : p.length - 1 < p.length))
        have hmem : Membership.mem p mid := isPerm_surj hp (by omega) (by omega)
        cases List.mem_iff_getElem.mp hmem with
        | intro i hi =>
          cases hi with
          | intro hip him =>
            have hi0 : 0 < i := by
              cases i with
              | zero => rw [him] at hmid; omega
              | succ _ => omega
            have hil : i < p.length - 1 := by
              by_cases he : i = p.length - 1
              . subst he; rw [him] at hmid; omega
              . omega
            have hr1 := hc.non_ext 0 i (by omega) hip hi0 (by omega)
            have hr2 := hc.non_ext i (p.length - 1) hip (by omega) hil (by omega)
            have he := hc.ext_flip
            cases hmid with
            | inl h =>
              have hq1 := hr1.mp (by rw [him]; exact h.1)
              have hq2 := hr2.mp (by rw [him]; exact h.2)
              exact (he.mp (by omega)) (by omega)
            | inr h =>
              have hne_q1 := isPerm_getElem_ne hq (i := 0) (j := i) (by omega) (by omega) (by omega)
              have hne_q2 := isPerm_getElem_ne hq (i := i) (j := p.length - 1) (by omega) (by omega) (by omega)
              have hq1 : Not (q[0]'(by omega) < q[i]'(by omega)) := by
                intro h'; have := hr1.mpr h'; rw [him] at this; omega
              have hq2 : Not (q[i]'(by omega) < q[p.length - 1]'(by omega)) := by
                intro h'; have := hr2.mpr h'; rw [him] at this; omega
              have hlt_q : q[p.length - 1]'(by omega) < q[0]'(by omega) := by omega
              have := he.mpr (by omega); omega
    have hsw : IsPerm (swapEnds p) p.length := swapEnds_isPerm hp
    have hq_eq : q = swapEnds p := by
      apply isPerm_eq_of_rel_iff hq hsw
      intro t s ht hs hts
      rw [swapEnds_getElem h2 t (by rw [swapEnds_length]; exact ht),
        swapEnds_getElem h2 s (by rw [swapEnds_length]; exact hs)]
      by_cases hex : t = 0 /\ s = p.length - 1
      . cases hex with
        | intro ht0 hsl =>
          subst ht0; subst hsl
          have hne0 : Ne (p.length - 1) 0 := by omega
          simp only [hne0, ite_true, ite_false]
          have he := hc.ext_flip
          have hne_p := isPerm_getElem_ne hp (i := 0) (j := p.length - 1) (by omega) (by omega) (by omega)
          have hne_q := isPerm_getElem_ne hq (i := 0) (j := p.length - 1) (by omega) (by omega) (by omega)
          constructor
          . intro h
            by_cases hp0 : p[0]'(by omega) < p[p.length - 1]'(by omega)
            . exact absurd h (he.mp hp0)
            . omega
          . intro h
            apply Classical.byContradiction; intro hnq
            have hp0 := he.mpr hnq; omega
      . have hrel := hc.non_ext t s ht hs hts hex
        rw [<- hrel]
        by_cases ht0 : t = 0
        . subst ht0
          have hsl : Ne s (p.length - 1) := fun h => hex (And.intro rfl h)
          have hs0 : Ne s 0 := by omega
          simp only [hs0, hsl, ite_true, ite_false]
          have hne_s0 := isPerm_getElem_ne hp (i := 0) (j := s) (by omega) hs (by omega)
          have hne_sl := isPerm_getElem_ne hp (i := p.length - 1) (j := s) (by omega) hs (by omega)
          constructor <;> intro h' <;> omega
        . have htl : Ne t (p.length - 1) := by omega
          have hs0 : Ne s 0 := by omega
          by_cases hsl : s = p.length - 1
          . subst hsl
            simp only [ht0, htl, hs0, ite_true, ite_false]
            have hne_t0 := isPerm_getElem_ne hp (i := t) (j := 0) ht (by omega) (by omega)
            have hne_tl := isPerm_getElem_ne hp (i := t) (j := p.length - 1) ht (by omega) (by omega)
            constructor <;> intro h' <;> omega
          . simp only [ht0, htl, hs0, hsl, ite_false]
    exact Exists.intro h2 (And.intro hp (And.intro hdiff1 hq_eq))
  . intro h
    cases h with
    | intro h2 hrest =>
      have hp := hrest.1; have hdiff1 := hrest.2.1; have hqeq := hrest.2.2
      subst hqeq
      have hlen : (swapEnds p).length = p.length := swapEnds_length p
      have hsw : IsPerm (swapEnds p) (swapEnds p).length := by rw [hlen]; exact swapEnds_isPerm hp
      refine { len_ge := h2, len_eq := hlen.symm, perm_p := hp, perm_q := hsw, non_ext := ?_, ext_flip := ?_ }
      . intro t s ht hs hts hne
        rw [swapEnds_getElem h2 t (by omega), swapEnds_getElem h2 s (by omega)]
        by_cases ht0 : t = 0
        . subst ht0
          have hsl : Ne s (p.length - 1) := fun h => hne (And.intro rfl h)
          have hs0 : Ne s 0 := by omega
          simp only [hs0, hsl, ite_true, ite_false]
          have hne_s0 := isPerm_getElem_ne hp (i := 0) (j := s) (by omega) hs (by omega)
          have hne_sl := isPerm_getElem_ne hp (i := p.length - 1) (j := s) (by omega) hs (by omega)
          constructor <;> intro h' <;> omega
        . have htl : Ne t (p.length - 1) := by omega
          have hs0 : Ne s 0 := by omega
          by_cases hsl : s = p.length - 1
          . subst hsl
            simp only [ht0, htl, hs0, ite_true, ite_false]
            have hne_t0 := isPerm_getElem_ne hp (i := t) (j := 0) ht (by omega) (by omega)
            have hne_tl := isPerm_getElem_ne hp (i := t) (j := p.length - 1) ht (by omega) (by omega)
            constructor <;> intro h' <;> omega
          . simp only [ht0, htl, hs0, hsl, ite_false]
      . rw [swapEnds_getElem h2 0 (by omega), swapEnds_getElem h2 (p.length - 1) (by omega)]
        have hne0 : Ne (p.length - 1) 0 := by omega
        simp only [hne0, ite_true, ite_false]
        constructor <;> intro h' <;> omega

/-- Uniqueness of conjugates: `p ~ q1` and `p ~ q2` implies `q1 = q2`. -/
theorem isConjugate_unique {p q1 q2 : List Nat} (h1 : IsConjugate p q1) (h2 : IsConjugate p q2) :
    q1 = q2 := by
  cases lemma6_conjugate_iff_abs_diff_one.mp h1 with
  | intro _ hr1 =>
    cases lemma6_conjugate_iff_abs_diff_one.mp h2 with
    | intro _ hr2 => exact hr1.2.2.trans hr2.2.2.symm

/-- Concrete Section 5 examples (p. 103): `132 ~ 231` and `213 ~ 312`. -/
theorem sec5_conjugate_examples :
    IsConjugate [1, 3, 2] [2, 3, 1] /\ IsConjugate [2, 1, 3] [3, 1, 2] := by
  constructor
  . apply lemma6_conjugate_iff_abs_diff_one.mpr
    exact Exists.intro (by decide) (And.intro
      (And.intro rfl (And.intro (by intro x hx; simp at hx; cases hx with
        | inl h => subst h; decide
        | inr h => cases h with | inl h => subst h; decide | inr h => subst h; decide) (by decide)))
      (And.intro (Or.inl (by decide)) (by decide)))
  . apply lemma6_conjugate_iff_abs_diff_one.mpr
    exact Exists.intro (by decide) (And.intro
      (And.intro rfl (And.intro (by intro x hx; simp at hx; cases hx with
        | inl h => subst h; decide
        | inr h => cases h with | inl h => subst h; decide | inr h => subst h; decide) (by decide)))
      (And.intro (Or.inl (by decide)) (by decide)))

/-- Section 7 endpoint non-conjugacy: if a factor `u` of length `n >= 2` has distinct first and
last letters (`u[0] != u[n - 1]`), no two occurrences of `u` can generate conjugate permutations. -/
theorem not_conjugate_of_distinct_ends {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : 2 <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    (hdiff : Ne (omegaOf phi hl m1) (omegaOf phi hl (m1 + (n - 1)))) :
    Not (IsConjugate (permAt phi hl m1 n) (permAt phi hl m2 n)) := by
  intro hc
  have hpt := (factor_eq_iff (omegaOf phi hl) m1 m2 n).mp heq
  have h0 : omegaOf phi hl m1 = omegaOf phi hl m2 := by simpa using hpt 0 (by omega)
  have hl_eq : omegaOf phi hl (m1 + (n - 1)) = omegaOf phi hl (m2 + (n - 1)) := hpt (n - 1) (by omega)
  have hiff := ((permAt_isConjugate_iff hql m1 m2 n hn).mp hc).2
  simp only [Nat.add_zero] at hiff
  cases fin2_cases (omegaOf phi hl m1) with
  | inl ha0 =>
    have hb1 : omegaOf phi hl (m1 + (n - 1)) = b1 := by rw [ha0] at hdiff; exact eq_flipBit_of_ne hdiff
    have hl1 : lexLt (omegaOf phi hl) m1 (m1 + (n - 1)) :=
      Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro ha0 hb1))
    have hl2 : lexLt (omegaOf phi hl) m2 (m2 + (n - 1)) :=
      Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro (h0.symm.trans ha0) (hl_eq.symm.trans hb1)))
    exact (hiff.mp hl1) hl2
  | inr ha1 =>
    have hb0 : omegaOf phi hl (m1 + (n - 1)) = b0 := by rw [ha1] at hdiff; exact eq_flipBit_of_ne hdiff
    have hn1 : Not (lexLt (omegaOf phi hl) m1 (m1 + (n - 1))) :=
      lexLt_asymm _ (Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro hb0 ha1)))
    have hn2 : Not (lexLt (omegaOf phi hl) m2 (m2 + (n - 1))) :=
      lexLt_asymm _ (Exists.intro 0 (And.intro (fun _ h => by omega)
        (And.intro (hl_eq.symm.trans hb0) (h0.symm.trans ha1))))
    exact hn1 (hiff.mpr hn2)

/-! ## Section 3: Lemma 7 (All Six Parts, Strengthened to `n >= l^2`) -/

/-- Helper: ancestor length is at least `2` whenever `n >= l * l` (`l >= 2`). -/
theorem ancLen_ge_two_of_ge_sq {l : Nat} (hl : 2 <= l) (m n : Nat) (hn : l * l <= n) :
    2 <= ancLen l m n := by
  have h1 := ancLen_mul_eq hl m n (by have := Nat.mul_le_mul_left l hl; omega)
  have hsq : 2 * l <= l * l := Nat.mul_le_mul_right l hl
  apply Classical.byContradiction; intro hlt
  have hle : ancLen l m n <= 1 := by omega
  have hmul : ancLen l m n * l <= 1 * l := Nat.mul_le_mul_right l hle
  omega

/-- **Lemma 7(1) (Valyuzhenich 2014, p. 104, strengthened to `n >= l^2`):** Distinct permutations
for occurrences `(u, m1), (u, m2)` imply distinct ancestor permutations. -/
theorem lemma7_part1 {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : l * l <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    (hne : Ne (permAt phi hl m1 n) (permAt phi hl m2 n)) :
    Ne (permAt phi hl (ancStart l m1) (ancLen l m1 n))
       (permAt phi hl (ancStart l m2) (ancLen l m1 n)) := by
  intro heq'
  apply hne
  rw [permAt_eq_iff hql]
  intro t s hts hsn
  cases lemma3_same_rel_or_aligned hql hn heq hts hsn with
  | inl h => exact h
  | inr hal =>
    cases hal with
    | intro t' hal1 =>
      cases hal1 with
      | intro s' hal2 =>
        cases hal2 with
        | intro r hr =>
          have h1 := lemma4_lift_lexLt hql hr.2.2.2.2.2.2.2.1 hr.2.2.1
          have h2 := lemma4_lift_lexLt hql hr.2.2.2.2.2.2.2.2.1 hr.2.2.1
          rw [<- hr.2.2.2.1, <- hr.2.2.2.2.1] at h1
          rw [<- hr.2.2.2.2.2.1, <- hr.2.2.2.2.2.2.1] at h2
          exact h1.trans (((permAt_eq_iff hql _ _ _).mp heq' t' s' hr.1 hr.2.1).trans h2.symm)

/-- **Lemma 7(2) (Valyuzhenich 2014, p. 104, strengthened to `n >= l^2`):** Conjugate permutations
for `(u, m1), (u, m2)` imply conjugate ancestor permutations and `n = (k - 1) * l + 1`. -/
theorem lemma7_part2 {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : l * l <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    (hc : IsConjugate (permAt phi hl m1 n) (permAt phi hl m2 n)) :
    IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 n))
                (permAt phi hl (ancStart l m2) (ancLen l m1 n)) /\
    n = (ancLen l m1 n - 1) * l + 1 := by
  have hn2 : 2 <= n := by have := Nat.mul_le_mul_left l hl; omega
  have hln : l <= n := by have := Nat.mul_le_mul_left l hl; omega
  have hk2 : 2 <= ancLen l m1 n := ancLen_ge_two_of_ge_sq hl m1 n hn
  have hmod := prop3_strengthened_mod_eq hql hn heq
  have hsame := same_ancestor_of_mod_eq hql.marked hql.prol hln hmod heq
  have hanc_eq : factor (omegaOf phi hl) (ancStart l m1) (ancLen l m1 n) =
      factor (omegaOf phi hl) (ancStart l m2) (ancLen l m1 n) := by
    have h := hsame.2.2; rwa [<- hsame.1] at h
  have hanc_pt := (factor_eq_iff (omegaOf phi hl) (ancStart l m1) (ancStart l m2) (ancLen l m1 n)).mp hanc_eq
  have hc_iff := (permAt_isConjugate_iff hql m1 m2 n hn2).mp hc
  have hm1_div := div_mul_add_mod m1 l
  have hm2_div := div_mul_add_mod m2 l
  have hmul := ancLen_mul_eq hl m1 n (by omega)
  have hi_lt : m1 % l < l := Nat.mod_lt m1 (by omega)
  have hj_lt : ancRight l m1 n < l := by unfold ancRight; omega
  let k := ancLen l m1 n; let i := m1 % l
  have hnot_ext : Not (lexLt (omegaOf phi hl) (m1 + 0) (m1 + (n - 1)) <->
      lexLt (omegaOf phi hl) (m2 + 0) (m2 + (n - 1))) := fun h => by
    by_cases h1 : lexLt (omegaOf phi hl) (m1 + 0) (m1 + (n - 1))
    . exact (hc_iff.2.mp h1) (h.mp h1)
    . exact h1 (hc_iff.2.mpr (fun h2 => h1 (h.mpr h2)))
  have hal : Exists fun t' => Exists fun s' => Exists fun r =>
      t' < s' /\ s' < k /\ r < l /\
      m1 + 0 = (ancStart l m1 + t') * l + r /\ m1 + (n - 1) = (ancStart l m1 + s') * l + r /\
      m2 + 0 = (ancStart l m2 + t') * l + r /\ m2 + (n - 1) = (ancStart l m2 + s') * l + r /\
      omegaOf phi hl (ancStart l m1 + t') = omegaOf phi hl (ancStart l m1 + s') /\
      omegaOf phi hl (ancStart l m2 + t') = omegaOf phi hl (ancStart l m2 + s') /\
      omegaOf phi hl (ancStart l m1 + t') = omegaOf phi hl (ancStart l m2 + t') := by
    cases lemma3_same_rel_or_aligned hql hn heq (t := 0) (s := n - 1) (by omega) (by omega) with
    | inl h => exact absurd h hnot_ext
    | inr h => exact h
  cases hal with
  | intro t0 hal1 =>
    cases hal1 with
    | intro s0 hal2 =>
      cases hal2 with
      | intro r0 hr =>
        have hr0_eq : r0 = i := by
          have h := hr.2.2.2.1; unfold ancStart at h
          have hmod' : (m1 + 0) % l = ((m1 / l + t0) * l + r0) % l := congrArg (fun z => z % l) h
          rw [Nat.add_zero, Nat.mul_comm _ l, Nat.mul_add_mod, Nat.mod_eq_of_lt hr.2.2.1] at hmod'
          exact hmod'.symm
        have ht0_eq : t0 = 0 := by
          have h := hr.2.2.2.1; unfold ancStart at h; rw [Nat.add_mul, hr0_eq] at h
          have h0 : t0 * l = 0 := by omega
          cases t0 with | zero => rfl | succ t0' => rw [Nat.succ_mul] at h0; omega
        have hs0_eq : s0 = k - 1 := by
          have h := hr.2.2.2.2.1; unfold ancStart at h; unfold ancOffset at hmul; rw [hr0_eq] at h
          have h1 : (m1 / l + (k - 1)) * l + (l - 1 - ancRight l m1 n) = m1 + (n - 1) := by
            rw [Nat.add_mul, Nat.sub_mul, Nat.one_mul]
            have : l <= k * l := Nat.le_mul_of_pos_left l (by omega)
            dsimp only [k] at hmul |-; omega
          have h2 : (m1 / l + s0) * l + i = (m1 / l + (k - 1)) * l + (l - 1 - ancRight l m1 n) := h.symm.trans h1.symm
          have hq := congrArg (fun z => z / l) h2
          have hrl_lt : l - 1 - ancRight l m1 n < l := by omega
          rw [Nat.mul_comm _ l, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi_lt,
            Nat.mul_comm _ l, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrl_lt] at hq
          omega
        have hn_eq : n = (k - 1) * l + 1 := by
          have h := hr.2.2.2.2.1; unfold ancStart at h; rw [hs0_eq, hr0_eq, Nat.add_mul] at h; omega
        refine And.intro ?_ hn_eq
        rw [permAt_isConjugate_iff hql (ancStart l m1) (ancStart l m2) k hk2]
        refine And.intro ?_ ?_
        . intro t' s' ht's' hs'k hne_ext
          by_cases hlet : omegaOf phi hl (ancStart l m1 + t') = omegaOf phi hl (ancStart l m1 + s')
          . have hlet2 : omegaOf phi hl (ancStart l m2 + t') = omegaOf phi hl (ancStart l m2 + s') :=
              (hanc_pt t' (by omega)).symm.trans (hlet.trans (hanc_pt s' hs'k))
            by_cases hs'lt : s' < k - 1
            . let t := t' * l + (l - 1) - i; let s := s' * l + (l - 1) - i
              have hs_lt : s < n - 1 := by
                have hle : (s' + 1) * l <= (k - 1) * l := Nat.mul_le_mul_right l (by omega)
                rw [Nat.succ_mul] at hle; omega
              have hts : t < s := by
                have hle : (t' + 1) * l <= s' * l := Nat.mul_le_mul_right l ht's'
                rw [Nat.succ_mul] at hle; omega
              have hm1t : m1 + t = (ancStart l m1 + t') * l + (l - 1) := by unfold ancStart; rw [Nat.add_mul]; omega
              have hm1s : m1 + s = (ancStart l m1 + s') * l + (l - 1) := by unfold ancStart; rw [Nat.add_mul]; omega
              have hm2t : m2 + t = (ancStart l m2 + t') * l + (l - 1) := by unfold ancStart; rw [Nat.add_mul]; omega
              have hm2s : m2 + s = (ancStart l m2 + s') * l + (l - 1) := by unfold ancStart; rw [Nat.add_mul]; omega
              have h4a := lemma4_lift_lexLt hql hlet (r := l - 1) (by omega)
              have h4b := lemma4_lift_lexLt hql hlet2 (r := l - 1) (by omega)
              rw [<- hm1t, <- hm1s] at h4a; rw [<- hm2t, <- hm2s] at h4b
              exact h4a.symm.trans ((hc_iff.1 t s hts (by omega) (by omega)).trans h4b)
            . have ht'pos : 1 <= t' := by omega
              let t := t' * l - i; let s := s' * l - i
              have ht1 : 1 <= t := by have := Nat.le_mul_of_pos_left l ht'pos; omega
              have hs_lt : s < n := by
                have hle : s' * l <= (k - 1) * l := Nat.mul_le_mul_right l (by omega)
                omega
              have hts : t < s := by
                have hle : (t' + 1) * l <= s' * l := Nat.mul_le_mul_right l ht's'
                rw [Nat.succ_mul] at hle; omega
              have hm1t : m1 + t = (ancStart l m1 + t') * l + 0 := by
                unfold ancStart; rw [Nat.add_mul]; have := Nat.le_mul_of_pos_left l ht'pos; omega
              have hm1s : m1 + s = (ancStart l m1 + s') * l + 0 := by
                unfold ancStart; rw [Nat.add_mul]; have := Nat.le_mul_of_pos_left l (by omega : 1 <= s'); omega
              have hm2t : m2 + t = (ancStart l m2 + t') * l + 0 := by
                unfold ancStart; rw [Nat.add_mul]; have := Nat.le_mul_of_pos_left l ht'pos; omega
              have hm2s : m2 + s = (ancStart l m2 + s') * l + 0 := by
                unfold ancStart; rw [Nat.add_mul]; have := Nat.le_mul_of_pos_left l (by omega : 1 <= s'); omega
              have h4a := lemma4_lift_lexLt hql hlet (r := 0) (by omega)
              have h4b := lemma4_lift_lexLt hql hlet2 (r := 0) (by omega)
              rw [<- hm1t, <- hm1s] at h4a; rw [<- hm2t, <- hm2s] at h4b
              exact h4a.symm.trans ((hc_iff.1 t s hts hs_lt (by omega)).trans h4b)
          . cases fin2_cases (omegaOf phi hl (ancStart l m1 + t')) with
            | inl h0 =>
              have h1 : omegaOf phi hl (ancStart l m1 + s') = b1 := by rw [h0] at hlet; exact eq_flipBit_of_ne hlet
              exact Iff.intro
                (fun _ => Exists.intro 0 (And.intro (fun _ h => by omega)
                  (And.intro ((hanc_pt t' (by omega)).symm.trans h0) ((hanc_pt s' hs'k).symm.trans h1))))
                (fun _ => Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro h0 h1)))
            | inr h1 =>
              have h0 : omegaOf phi hl (ancStart l m1 + s') = b0 := by rw [h1] at hlet; exact eq_flipBit_of_ne hlet
              have hno1 := lexLt_asymm _ (Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro h0 h1)))
              have hno2 := lexLt_asymm _ (Exists.intro 0 (And.intro (fun _ h => by omega)
                (And.intro ((hanc_pt s' hs'k).symm.trans h0) ((hanc_pt t' (by omega)).symm.trans h1))))
              exact Iff.intro (fun h => absurd h hno1) (fun h => absurd h hno2)
        . have h4a := lemma4_lift_lexLt hql hr.2.2.2.2.2.2.2.1 hr.2.2.1
          have h4b := lemma4_lift_lexLt hql hr.2.2.2.2.2.2.2.2.1 hr.2.2.1
          rw [<- hr.2.2.2.1, <- hr.2.2.2.2.1, ht0_eq, hs0_eq] at h4a
          rw [<- hr.2.2.2.2.2.1, <- hr.2.2.2.2.2.2.1, ht0_eq, hs0_eq] at h4b
          exact h4a.symm.trans (hc_iff.2.trans (not_congr h4b))

/-- **Lemma 7(3) (Valyuzhenich 2014, p. 104-105, strengthened to `n >= l^2`):** If the ancestor
permutations are neither equal nor conjugate, then neither are the child permutations. -/
theorem lemma7_part3 {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : l * l <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    (hne : Ne (permAt phi hl (ancStart l m1) (ancLen l m1 n))
              (permAt phi hl (ancStart l m2) (ancLen l m1 n)))
    (hnc : Not (IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 n))
                            (permAt phi hl (ancStart l m2) (ancLen l m1 n)))) :
    Ne (permAt phi hl m1 n) (permAt phi hl m2 n) /\
    Not (IsConjugate (permAt phi hl m1 n) (permAt phi hl m2 n)) := by
  have hn2 : 2 <= n := by have := Nat.mul_le_mul_left l hl; omega
  have hln : l <= n := by have := Nat.mul_le_mul_left l hl; omega
  let k := ancLen l m1 n; let i := m1 % l; let j := ancRight l m1 n
  have hk2 : 2 <= k := ancLen_ge_two_of_ge_sq hl m1 n hn
  have hmod := prop3_strengthened_mod_eq hql hn heq
  have hsame := same_ancestor_of_mod_eq hql.marked hql.prol hln hmod heq
  have hanc_eq : factor (omegaOf phi hl) (ancStart l m1) k = factor (omegaOf phi hl) (ancStart l m2) k := by
    have h := hsame.2.2; rwa [<- hsame.1] at h
  have hanc_pt := (factor_eq_iff (omegaOf phi hl) (ancStart l m1) (ancStart l m2) k).mp hanc_eq
  have hm1_div := div_mul_add_mod m1 l; have hm2_div := div_mul_add_mod m2 l
  have hmul := ancLen_mul_eq hl m1 n (by omega)
  have hi_lt : i < l := Nat.mod_lt m1 (by omega)
  have hj_lt : j < l := by unfold j ancRight; omega
  have hex_ne : Exists fun t' => Exists fun s' =>
      t' < s' /\ s' < k /\ Not (t' = 0 /\ s' = k - 1) /\
      Not (lexLt (omegaOf phi hl) (ancStart l m1 + t') (ancStart l m1 + s') <->
           lexLt (omegaOf phi hl) (ancStart l m2 + t') (ancStart l m2 + s')) := by
    apply Classical.byContradiction
    intro hno
    have hall : forall t' s', t' < s' -> s' < k -> Not (t' = 0 /\ s' = k - 1) ->
        (lexLt (omegaOf phi hl) (ancStart l m1 + t') (ancStart l m1 + s') <->
         lexLt (omegaOf phi hl) (ancStart l m2 + t') (ancStart l m2 + s')) := by
      intro t' s' ht's' hs'k hne_ext
      exact Classical.byContradiction (fun h => hno (Exists.intro t' (Exists.intro s'
        (And.intro ht's' (And.intro hs'k (And.intro hne_ext h))))))
    by_cases hext : lexLt (omegaOf phi hl) (ancStart l m1 + 0) (ancStart l m1 + (k - 1)) <->
        lexLt (omegaOf phi hl) (ancStart l m2 + 0) (ancStart l m2 + (k - 1))
    . apply hne; rw [permAt_eq_iff hql]
      intro t' s' ht's' hs'k
      by_cases h0k : t' = 0 /\ s' = k - 1
      . rw [h0k.1, h0k.2]; exact hext
      . exact hall t' s' ht's' hs'k h0k
    . apply hnc; rw [permAt_isConjugate_iff hql _ _ k hk2]
      refine And.intro hall ?_
      by_cases h1 : lexLt (omegaOf phi hl) (ancStart l m1 + 0) (ancStart l m1 + (k - 1))
      . have h2 : Not (lexLt (omegaOf phi hl) (ancStart l m2 + 0) (ancStart l m2 + (k - 1))) :=
          fun h2 => hext (Iff.intro (fun _ => h2) (fun _ => h1))
        exact Iff.intro (fun _ => h2) (fun _ => h1)
      . have h2 : lexLt (omegaOf phi hl) (ancStart l m2 + 0) (ancStart l m2 + (k - 1)) :=
          Classical.byContradiction (fun hn2 => hext (Iff.intro (fun h => absurd h h1) (fun h => absurd h hn2)))
        exact Iff.intro (fun h => absurd h h1) (fun hn2 => absurd h2 hn2)
  cases hex_ne with
  | intro t' h1 =>
    cases h1 with
    | intro s' hs' =>
      have ht's' := hs'.1; have hs'k := hs'.2.1; have hne_ext := hs'.2.2.1; have hdis := hs'.2.2.2
      have hlet : omegaOf phi hl (ancStart l m1 + t') = omegaOf phi hl (ancStart l m1 + s') := by
        apply Classical.byContradiction; intro hne_l; apply hdis
        cases fin2_cases (omegaOf phi hl (ancStart l m1 + t')) with
        | inl h0 =>
          have h1 : omegaOf phi hl (ancStart l m1 + s') = b1 := by rw [h0] at hne_l; exact eq_flipBit_of_ne hne_l
          exact Iff.intro
            (fun _ => Exists.intro 0 (And.intro (fun _ h => by omega)
              (And.intro ((hanc_pt t' (by omega)).symm.trans h0) ((hanc_pt s' hs'k).symm.trans h1))))
            (fun _ => Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro h0 h1)))
        | inr h1 =>
          have h0 : omegaOf phi hl (ancStart l m1 + s') = b0 := by rw [h1] at hne_l; exact eq_flipBit_of_ne hne_l
          have hno1 := lexLt_asymm _ (Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro h0 h1)))
          have hno2 := lexLt_asymm _ (Exists.intro 0 (And.intro (fun _ h => by omega)
            (And.intro ((hanc_pt s' hs'k).symm.trans h0) ((hanc_pt t' (by omega)).symm.trans h1))))
          exact Iff.intro (fun h => absurd h hno1) (fun h => absurd h hno2)
      have hlet2 : omegaOf phi hl (ancStart l m2 + t') = omegaOf phi hl (ancStart l m2 + s') :=
        (hanc_pt t' (by omega)).symm.trans (hlet.trans (hanc_pt s' hs'k))
      have hfinish : forall t s, t < s -> s < n -> Not (t = 0 /\ s = n - 1) ->
          Not (lexLt (omegaOf phi hl) (m1 + t) (m1 + s) <-> lexLt (omegaOf phi hl) (m2 + t) (m2 + s)) ->
          Ne (permAt phi hl m1 n) (permAt phi hl m2 n) /\
          Not (IsConjugate (permAt phi hl m1 n) (permAt phi hl m2 n)) := fun t s hts hsn hne' hbad =>
        And.intro
          (fun heqp => hbad ((permAt_eq_iff hql m1 m2 n).mp heqp t s hts hsn))
          (fun hcp => hbad (((permAt_isConjugate_iff hql m1 m2 n hn2).mp hcp).1 t s hts hsn hne'))
      by_cases hs'lt : s' < k - 1
      . let t := t' * l + (l - 1) - i; let s := s' * l + (l - 1) - i
        have hts : t < s := by
          have hle : (t' + 1) * l <= s' * l := Nat.mul_le_mul_right l ht's'
          rw [Nat.succ_mul] at hle; omega
        have hs_lt : s < n - 1 := by
          have hle : (s' + 2) * l <= k * l := Nat.mul_le_mul_right l (by omega)
          rw [Nat.add_mul] at hle
          dsimp only [s, i, k, j] at hmul hle hj_lt |-; unfold ancOffset at hmul; omega
        have hm1t : m1 + t = (ancStart l m1 + t') * l + (l - 1) := by unfold ancStart; rw [Nat.add_mul]; omega
        have hm1s : m1 + s = (ancStart l m1 + s') * l + (l - 1) := by unfold ancStart; rw [Nat.add_mul]; omega
        have hm2t : m2 + t = (ancStart l m2 + t') * l + (l - 1) := by unfold ancStart; rw [Nat.add_mul]; omega
        have hm2s : m2 + s = (ancStart l m2 + s') * l + (l - 1) := by unfold ancStart; rw [Nat.add_mul]; omega
        have h4a := lemma4_lift_lexLt hql hlet (r := l - 1) (by omega)
        have h4b := lemma4_lift_lexLt hql hlet2 (r := l - 1) (by omega)
        rw [<- hm1t, <- hm1s] at h4a; rw [<- hm2t, <- hm2s] at h4b
        exact hfinish t s hts (by omega) (by omega) (fun h => hdis (h4a.symm.trans (h.trans h4b)))
      . have ht'pos : 1 <= t' := by omega
        let t := t' * l - i; let s := s' * l - i
        have ht1 : 1 <= t := by have := Nat.le_mul_of_pos_left l ht'pos; omega
        have hts : t < s := by
          have hle : (t' + 1) * l <= s' * l := Nat.mul_le_mul_right l ht's'
          rw [Nat.succ_mul] at hle; omega
        have hs_lt : s < n := by
          have hle : (s' + 1) * l <= k * l := Nat.mul_le_mul_right l hs'k
          rw [Nat.succ_mul] at hle
          dsimp only [s, i, k, j] at hmul hle hj_lt |-; unfold ancOffset at hmul; omega
        have hm1t : m1 + t = (ancStart l m1 + t') * l + 0 := by
          unfold ancStart; rw [Nat.add_mul]; have := Nat.le_mul_of_pos_left l ht'pos; omega
        have hm1s : m1 + s = (ancStart l m1 + s') * l + 0 := by
          unfold ancStart; rw [Nat.add_mul]; have := Nat.le_mul_of_pos_left l (by omega : 1 <= s'); omega
        have hm2t : m2 + t = (ancStart l m2 + t') * l + 0 := by
          unfold ancStart; rw [Nat.add_mul]; have := Nat.le_mul_of_pos_left l ht'pos; omega
        have hm2s : m2 + s = (ancStart l m2 + s') * l + 0 := by
          unfold ancStart; rw [Nat.add_mul]; have := Nat.le_mul_of_pos_left l (by omega : 1 <= s'); omega
        have h4a := lemma4_lift_lexLt hql hlet (r := 0) (by omega)
        have h4b := lemma4_lift_lexLt hql hlet2 (r := 0) (by omega)
        rw [<- hm1t, <- hm1s] at h4a; rw [<- hm2t, <- hm2s] at h4b
        exact hfinish t s hts hs_lt (by omega) (fun h => hdis (h4a.symm.trans (h.trans h4b)))

/-- **Lemma 7(4) (Valyuzhenich 2014, p. 104-106, strengthened to `n >= l^2`):** If
`n = (k - 1) * l + 1` and the ancestor permutations are conjugate, so are the child permutations. -/
theorem lemma7_part4 {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : l * l <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    (hn_eq : n = (ancLen l m1 n - 1) * l + 1)
    (hc : IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 n))
                      (permAt phi hl (ancStart l m2) (ancLen l m1 n))) :
    IsConjugate (permAt phi hl m1 n) (permAt phi hl m2 n) := by
  have hn2 : 2 <= n := by have := Nat.mul_le_mul_left l hl; omega
  have hln : l <= n := by have := Nat.mul_le_mul_left l hl; omega
  let k := ancLen l m1 n; let i := m1 % l
  have hk2 : 2 <= k := ancLen_ge_two_of_ge_sq hl m1 n hn
  have hmod := prop3_strengthened_mod_eq hql hn heq
  have hsame := same_ancestor_of_mod_eq hql.marked hql.prol hln hmod heq
  have hanc_eq : factor (omegaOf phi hl) (ancStart l m1) k = factor (omegaOf phi hl) (ancStart l m2) k := by
    have h := hsame.2.2; rwa [<- hsame.1] at h
  have hanc_pt := (factor_eq_iff (omegaOf phi hl) (ancStart l m1) (ancStart l m2) k).mp hanc_eq
  have hc_iff := (permAt_isConjugate_iff hql (ancStart l m1) (ancStart l m2) k hk2).mp hc
  rw [permAt_isConjugate_iff hql m1 m2 n hn2]
  refine And.intro ?_ ?_
  . intro t s hts hsn hne_ext
    cases lemma3_same_rel_or_aligned hql hn heq hts hsn with
    | inl h => exact h
    | inr hal =>
      cases hal with
      | intro t' hal1 =>
        cases hal1 with
        | intro s' hal2 =>
          cases hal2 with
          | intro r hr =>
            have hnot0k : Not (t' = 0 /\ s' = k - 1) := by
              intro h0k
              have h1 := hr.2.2.2.1; have h2 := hr.2.2.2.2.1
              rw [h0k.1, Nat.add_zero] at h1; rw [h0k.2, Nat.add_mul] at h2
              have hdiff : s - t = (k - 1) * l := by omega
              have hn_eq' : n = (k - 1) * l + 1 := hn_eq
              exact hne_ext (And.intro (by omega) (by omega))
            have h4a := lemma4_lift_lexLt hql hr.2.2.2.2.2.2.2.1 hr.2.2.1
            have h4b := lemma4_lift_lexLt hql hr.2.2.2.2.2.2.2.2.1 hr.2.2.1
            rw [<- hr.2.2.2.1, <- hr.2.2.2.2.1] at h4a
            rw [<- hr.2.2.2.2.2.1, <- hr.2.2.2.2.2.2.1] at h4b
            exact h4a.trans ((hc_iff.1 t' s' hr.1 hr.2.1 hnot0k).trans h4b.symm)
  . have hlet : omegaOf phi hl (ancStart l m1) = omegaOf phi hl (ancStart l m1 + (k - 1)) :=
      Classical.byContradiction (fun hne_l => not_conjugate_of_distinct_ends hql hk2 hanc_eq hne_l hc)
    have hpt0 : omegaOf phi hl (ancStart l m1) = omegaOf phi hl (ancStart l m2) := by
      simpa using hanc_pt 0 (by omega)
    have hlet2 : omegaOf phi hl (ancStart l m2) = omegaOf phi hl (ancStart l m2 + (k - 1)) :=
      hpt0.symm.trans (hlet.trans (hanc_pt (k - 1) (by omega)))
    have hm1_div := div_mul_add_mod m1 l; have hm2_div := div_mul_add_mod m2 l
    rw [<- hmod] at hm2_div
    have hi_lt : i < l := Nat.mod_lt m1 (by omega)
    have e1a : m1 + 0 = (ancStart l m1 + 0) * l + i := by
      rw [Nat.add_zero, Nat.add_zero]; unfold ancStart; exact hm1_div.symm
    have e1b : m1 + (n - 1) = (ancStart l m1 + (k - 1)) * l + i := by
      unfold ancStart; dsimp only [k, i] at hn_eq |-; rw [Nat.add_mul]; omega
    have e2a : m2 + 0 = (ancStart l m2 + 0) * l + i := by
      rw [Nat.add_zero, Nat.add_zero]; unfold ancStart; exact hm2_div.symm
    have e2b : m2 + (n - 1) = (ancStart l m2 + (k - 1)) * l + i := by
      unfold ancStart; dsimp only [k, i] at hn_eq |-; rw [Nat.add_mul]; omega
    have h4a := lemma4_lift_lexLt hql (i := ancStart l m1 + 0) (j := ancStart l m1 + (k - 1))
      (by simpa using hlet) hi_lt
    have h4b := lemma4_lift_lexLt hql (i := ancStart l m2 + 0) (j := ancStart l m2 + (k - 1))
      (by simpa using hlet2) hi_lt
    rw [<- e1a, <- e1b] at h4a; rw [<- e2a, <- e2b] at h4b
    exact h4a.trans (hc_iff.2.trans (not_congr h4b.symm))

/-- **Lemma 7(5) (Valyuzhenich 2014, p. 104-106, strengthened to `n >= l^2`):** If
`n < (k - 1) * l + 1` and the ancestor permutations are conjugate, then the child permutations
are equal. -/
theorem lemma7_part5 {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : l * l <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    (hn_lt : n < (ancLen l m1 n - 1) * l + 1)
    (hc : IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 n))
                      (permAt phi hl (ancStart l m2) (ancLen l m1 n))) :
    permAt phi hl m1 n = permAt phi hl m2 n := by
  let k := ancLen l m1 n
  have hk2 : 2 <= k := ancLen_ge_two_of_ge_sq hl m1 n hn
  have hc_iff := (permAt_isConjugate_iff hql (ancStart l m1) (ancStart l m2) k hk2).mp hc
  rw [permAt_eq_iff hql]
  intro t s hts hsn
  cases lemma3_same_rel_or_aligned hql hn heq hts hsn with
  | inl h => exact h
  | inr hal =>
    cases hal with
    | intro t' hal1 =>
      cases hal1 with
      | intro s' hal2 =>
        cases hal2 with
        | intro r hr =>
          have hnot0k : Not (t' = 0 /\ s' = k - 1) := by
            intro h0k
            have h1 := hr.2.2.2.1; have h2 := hr.2.2.2.2.1
            rw [h0k.1, Nat.add_zero] at h1; rw [h0k.2, Nat.add_mul] at h2
            have hn_lt' : n < (k - 1) * l + 1 := hn_lt
            omega
          have h4a := lemma4_lift_lexLt hql hr.2.2.2.2.2.2.2.1 hr.2.2.1
          have h4b := lemma4_lift_lexLt hql hr.2.2.2.2.2.2.2.2.1 hr.2.2.1
          rw [<- hr.2.2.2.1, <- hr.2.2.2.2.1] at h4a
          rw [<- hr.2.2.2.2.2.1, <- hr.2.2.2.2.2.2.1] at h4b
          exact h4a.trans ((hc_iff.1 t' s' hr.1 hr.2.1 hnot0k).trans h4b.symm)

/-- **Lemma 7(6) (Valyuzhenich 2014, p. 104-106, strengthened to `n >= l^2`):** If
`n > (k - 1) * l + 1` and the ancestor permutations are conjugate, then the child permutations
are distinct. -/
theorem lemma7_part6 {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : l * l <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    (hn_gt : (ancLen l m1 n - 1) * l + 1 < n)
    (hc : IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 n))
                      (permAt phi hl (ancStart l m2) (ancLen l m1 n))) :
    Ne (permAt phi hl m1 n) (permAt phi hl m2 n) := by
  have hln : l <= n := by have := Nat.mul_le_mul_left l hl; omega
  let k := ancLen l m1 n; let i := m1 % l
  have hk2 : 2 <= k := ancLen_ge_two_of_ge_sq hl m1 n hn
  have hmod := prop3_strengthened_mod_eq hql hn heq
  have hsame := same_ancestor_of_mod_eq hql.marked hql.prol hln hmod heq
  have hanc_eq : factor (omegaOf phi hl) (ancStart l m1) k = factor (omegaOf phi hl) (ancStart l m2) k := by
    have h := hsame.2.2; rwa [<- hsame.1] at h
  have hanc_pt := (factor_eq_iff (omegaOf phi hl) (ancStart l m1) (ancStart l m2) k).mp hanc_eq
  have hc_iff := (permAt_isConjugate_iff hql (ancStart l m1) (ancStart l m2) k hk2).mp hc
  have hlet : omegaOf phi hl (ancStart l m1) = omegaOf phi hl (ancStart l m1 + (k - 1)) :=
    Classical.byContradiction (fun hne_l => not_conjugate_of_distinct_ends hql hk2 hanc_eq hne_l hc)
  have hpt0 : omegaOf phi hl (ancStart l m1) = omegaOf phi hl (ancStart l m2) := by
    simpa using hanc_pt 0 (by omega)
  have hlet2 : omegaOf phi hl (ancStart l m2) = omegaOf phi hl (ancStart l m2 + (k - 1)) :=
    hpt0.symm.trans (hlet.trans (hanc_pt (k - 1) (by omega)))
  have hm1_div := div_mul_add_mod m1 l; have hm2_div := div_mul_add_mod m2 l
  rw [<- hmod] at hm2_div
  have hi_lt : i < l := Nat.mod_lt m1 (by omega)
  let s := (k - 1) * l
  have hs_pos : 0 < s := Nat.mul_pos (by omega) (by omega)
  have e1a : m1 + 0 = (ancStart l m1 + 0) * l + i := by
    rw [Nat.add_zero, Nat.add_zero]; unfold ancStart; exact hm1_div.symm
  have e1b : m1 + s = (ancStart l m1 + (k - 1)) * l + i := by
    unfold ancStart; dsimp only [s, i]; rw [Nat.add_mul]; omega
  have e2a : m2 + 0 = (ancStart l m2 + 0) * l + i := by
    rw [Nat.add_zero, Nat.add_zero]; unfold ancStart; exact hm2_div.symm
  have e2b : m2 + s = (ancStart l m2 + (k - 1)) * l + i := by
    unfold ancStart; dsimp only [s, i]; rw [Nat.add_mul]; omega
  have h4a := lemma4_lift_lexLt hql (i := ancStart l m1 + 0) (j := ancStart l m1 + (k - 1))
    (by simpa using hlet) hi_lt
  have h4b := lemma4_lift_lexLt hql (i := ancStart l m2 + 0) (j := ancStart l m2 + (k - 1))
    (by simpa using hlet2) hi_lt
  rw [<- e1a, <- e1b] at h4a; rw [<- e2a, <- e2b] at h4b
  intro heqp
  have hsn : s < n := by dsimp only [s, k] at hn_gt |-; omega
  have hrel := (permAt_eq_iff hql m1 m2 n).mp heqp 0 s hs_pos hsn
  have hext : lexLt (omegaOf phi hl) (ancStart l m1 + 0) (ancStart l m1 + (k - 1)) <->
      lexLt (omegaOf phi hl) (ancStart l m2 + 0) (ancStart l m2 + (k - 1)) :=
    h4a.symm.trans (hrel.trans h4b)
  by_cases h1 : lexLt (omegaOf phi hl) (ancStart l m1 + 0) (ancStart l m1 + (k - 1))
  . exact (hc_iff.2.mp h1) (hext.mp h1)
  . exact h1 (hc_iff.2.mpr (fun h2 => h1 (hext.mpr h2)))

/-! ## Section 4: Sets `F_w`, `H_u`, `M_u`, `C_u`, `N_u`, Maps `Psi_u`/`Lambda_u`, & Lemmas 8-9 -/

/-- Duplicate-free list of all factors of `omegaOf phi hl` of length `n` (`F_w(n)`). -/
noncomputable def Fw {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) :
    List (List (Fin 2)) :=
  letI := Classical.propDecidable
  (allBinWords n).filter fun u => decide (IsFactorOf u (omegaOf phi hl))

/-- `Fw phi hl n` is duplicate-free. -/
theorem Fw_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) :
    (Fw phi hl n).Nodup :=
  nodup_filter (allBinWords_nodup n) _

/-- Membership in `Fw phi hl n`. -/
theorem mem_Fw_iff {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat)
    (u : List (Fin 2)) :
    Membership.mem (Fw phi hl n) u <-> u.length = n /\ IsFactorOf u (omegaOf phi hl) := by
  classical
  simp only [Fw, List.mem_filter, mem_allBinWords_iff, decide_eq_true_eq]

/-- Duplicate-free list of all permutations of length `u.length` generated by occurrences of `u` (`H_u`). -/
noncomputable def Hu {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    List (List Nat) :=
  letI := Classical.propDecidable
  (allBoundLists (u.length + 1) u.length).filter fun p =>
    decide (Exists fun m => factor (omegaOf phi hl) m u.length = u /\ permAt phi hl m u.length = p)

/-- `Hu phi hl u` is duplicate-free. -/
theorem Hu_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    (Hu phi hl u).Nodup :=
  nodup_filter (allBoundLists_nodup (u.length + 1) u.length) _

/-- Membership in `Hu phi hl u` for `phi in Q_l`. -/
theorem mem_Hu_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l} (hql : IsClassQl phi hl)
    (u : List (Fin 2)) (p : List Nat) :
    Membership.mem (Hu phi hl u) p <->
      Exists fun m => factor (omegaOf phi hl) m u.length = u /\ permAt phi hl m u.length = p := by
  classical
  simp only [Hu, List.mem_filter, decide_eq_true_eq]
  constructor
  . exact fun h => h.2
  . intro h
    refine And.intro ?_ h
    cases h with
    | intro m hm => rw [<- hm.2]; exact permAt_mem_allBoundLists hql m u.length

/-- Duplicate-free list of all length-`n` subpermutations of `omegaOf phi hl` (`Perm(n)`). -/
noncomputable def PermSet {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) :
    List (List Nat) :=
  letI := Classical.propDecidable
  (allBoundLists (n + 1) n).filter fun p => decide (Exists fun m => permAt phi hl m n = p)

/-- `PermSet phi hl n` is duplicate-free. -/
theorem PermSet_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) :
    (PermSet phi hl n).Nodup :=
  nodup_filter (allBoundLists_nodup (n + 1) n) _

/-- Membership in `PermSet phi hl n` for `phi in Q_l`. -/
theorem mem_PermSet_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l} (hql : IsClassQl phi hl)
    (n : Nat) (p : List Nat) :
    Membership.mem (PermSet phi hl n) p <-> Exists fun m => permAt phi hl m n = p := by
  classical
  simp only [PermSet, List.mem_filter, decide_eq_true_eq]
  constructor
  . exact fun h => h.2
  . intro h
    refine And.intro ?_ h
    cases h with
    | intro m hm => rw [<- hm]; exact permAt_mem_allBoundLists hql m n

/-- Permutation complexity `lambda(n) = |Perm(n)|` of `omegaOf phi hl`. -/
noncomputable def lambdaVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) : Nat :=
  (PermSet phi hl n).length

/-- Number of permutations generated by factor `u`: `f(u) = |H_u|`. -/
noncomputable def fVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    Nat := (Hu phi hl u).length

/-- Predicate asserting `p` has a conjugate inside `S`. -/
def HasConjIn (S : List (List Nat)) (p : List Nat) : Prop :=
  Exists fun q => Membership.mem S q /\ IsConjugate p q

/-- Antisymmetric selector choosing the representative of a conjugate pair with `p[0] < p[n-1]`. -/
def isLowerConj (p : List Nat) : Bool :=
  if h : 2 <= p.length then decide (p[0]'(by omega) < p[p.length - 1]'(by omega)) else false

/-- `swapEnds` flips `isLowerConj` on any permutation of length `>= 2`. -/
theorem isLowerConj_swapEnds {p : List Nat} (h2 : 2 <= p.length) (hp : IsPerm p p.length) :
    isLowerConj (swapEnds p) = !(isLowerConj p) := by
  have hlen : (swapEnds p).length = p.length := swapEnds_length p
  have h2' : 2 <= (swapEnds p).length := by omega
  unfold isLowerConj
  simp only [h2, h2', dite_true]
  have e1 : (swapEnds p)[(swapEnds p).length - 1]'(by omega) = (swapEnds p)[p.length - 1]'(by omega) :=
    list_getElem_congr (by omega) _ _
  rw [e1, swapEnds_getElem h2 0 (by omega), swapEnds_getElem h2 (p.length - 1) (by omega)]
  have hne0 : Ne (p.length - 1) 0 := by omega
  simp only [hne0, ite_true, ite_false]
  have hne := isPerm_getElem_ne hp (by omega : 0 < p.length) (by omega : p.length - 1 < p.length) (by omega)
  by_cases hlt : p[0]'(by omega) < p[p.length - 1]'(by omega)
  . have hgt : Not (p[p.length - 1]'(by omega) < p[0]'(by omega)) := by omega
    simp only [hlt, hgt, decide_true, decide_false]; rfl
  . have hgt : p[p.length - 1]'(by omega) < p[0]'(by omega) := by omega
    simp only [hlt, hgt, decide_true, decide_false]; rfl

/-- Non-conjugate permutations generated by `u` (`M_u`). -/
noncomputable def Mu {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    List (List Nat) :=
  letI := Classical.propDecidable
  (Hu phi hl u).filter fun p => decide (Not (HasConjIn (Hu phi hl u) p))

/-- Conjugate-bearing permutations generated by `u` (`H_u \ M_u`). -/
noncomputable def Cu {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    List (List Nat) :=
  letI := Classical.propDecidable
  (Hu phi hl u).filter fun p => decide (HasConjIn (Hu phi hl u) p)

/-- Canonical lower representatives of conjugate pairs in `H_u` (in bijection with `N_u`). -/
noncomputable def NuRep {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    List (List Nat) :=
  (Cu phi hl u).filter isLowerConj

/-- `m_u = |M_u|`. -/
noncomputable def mVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    Nat := (Mu phi hl u).length

/-- `n_u = |N_u|` (number of conjugate pairs in `H_u`). -/
noncomputable def nVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    Nat := (NuRep phi hl u).length

/-- `Mu phi hl u` is duplicate-free. -/
theorem Mu_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    (Mu phi hl u).Nodup := nodup_filter (Hu_nodup phi hl u) _

/-- `Cu phi hl u` is duplicate-free. -/
theorem Cu_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    (Cu phi hl u).Nodup := nodup_filter (Hu_nodup phi hl u) _

/-- `NuRep phi hl u` is duplicate-free. -/
theorem NuRep_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    (NuRep phi hl u).Nodup := nodup_filter (Cu_nodup phi hl u) _

/-- Membership in `Mu phi hl u`. -/
theorem mem_Mu_iff {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2))
    (p : List Nat) :
    Membership.mem (Mu phi hl u) p <->
      Membership.mem (Hu phi hl u) p /\ Not (HasConjIn (Hu phi hl u) p) := by
  classical
  simp only [Mu, List.mem_filter, decide_eq_true_eq]

/-- Membership in `Cu phi hl u`. -/
theorem mem_Cu_iff {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2))
    (p : List Nat) :
    Membership.mem (Cu phi hl u) p <->
      Membership.mem (Hu phi hl u) p /\ HasConjIn (Hu phi hl u) p := by
  classical
  simp only [Cu, List.mem_filter, decide_eq_true_eq]

/-- `Cu` is closed under `swapEnds`, which acts as a fixed-point-free involution reversing
`isLowerConj`. -/
theorem Cu_swapEnds_mem {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2))
    {p : List Nat} (hp : Membership.mem (Cu phi hl u) p) :
    Membership.mem (Cu phi hl u) (swapEnds p) := by
  have hm := (mem_Cu_iff phi hl u p).mp hp
  cases hm.2 with
  | intro q hq =>
    cases lemma6_conjugate_iff_abs_diff_one.mp hq.2 with
    | intro _ hr =>
      rw [<- hr.2.2]
      exact (mem_Cu_iff phi hl u q).mpr
        (And.intro hq.1 (Exists.intro p (And.intro hm.1 (isConjugate_symm hq.2))))

/-- `|Cu| = 2 * n_u`. -/
theorem Cu_length_eq_two_mul_nVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l)
    (u : List (Fin 2)) : (Cu phi hl u).length = 2 * nVal phi hl u := by
  unfold nVal NuRep
  apply nodup_involution_card (Cu_nodup phi hl u) swapEnds isLowerConj
  . exact fun x hx => Cu_swapEnds_mem phi hl u hx
  . exact fun x _ => swapEnds_invol x
  . intro x hx
    cases ((mem_Cu_iff phi hl u x).mp hx).2 with
    | intro q hq => exact isLowerConj_swapEnds hq.2.len_ge hq.2.perm_p

/-- `f(u) = m_u + 2 * n_u` (Valyuzhenich 2014, p. 107). -/
theorem fVal_eq_mVal_add_two_nVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l)
    (u : List (Fin 2)) : fVal phi hl u = mVal phi hl u + 2 * nVal phi hl u := by
  have hsum : (Cu phi hl u).length + (Mu phi hl u).length = (Hu phi hl u).length := by
    classical
    have h := filter_length_add_not (Hu phi hl u) (fun p => decide (HasConjIn (Hu phi hl u) p))
    have hmu : (Hu phi hl u).filter (fun p => !(decide (HasConjIn (Hu phi hl u) p))) = Mu phi hl u := by
      apply List.filter_congr; intro p _
      by_cases hc : HasConjIn (Hu phi hl u) p <;> simp [hc]
    rw [hmu] at h; exact h
  have hc2 := Cu_length_eq_two_mul_nVal phi hl u
  unfold fVal mVal; omega

/-- Canonical conjugate-free subset `Pu := Mu ++ NuRep` of `Hu` with exact size `m_u + n_u`. -/
noncomputable def Pu {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    List (List Nat) := Mu phi hl u ++ NuRep phi hl u

/-- Properties of `Pu`: duplicate-free, subset of `Hu`, length `m_u + n_u`, and conjugate-free. -/
theorem Pu_spec {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    (Pu phi hl u).Nodup /\
    (forall p, Membership.mem (Pu phi hl u) p -> Membership.mem (Hu phi hl u) p) /\
    (Pu phi hl u).length = mVal phi hl u + nVal phi hl u /\
    (forall p q, Membership.mem (Pu phi hl u) p -> Membership.mem (Pu phi hl u) q ->
      Not (IsConjugate p q)) := by
  have hdisj : forall x, Membership.mem (Mu phi hl u) x -> Not (Membership.mem (NuRep phi hl u) x) := by
    intro x hxm hxn
    have hc := ((mem_Cu_iff phi hl u x).mp (List.mem_filter.mp hxn).1).2
    exact ((mem_Mu_iff phi hl u x).mp hxm).2 hc
  refine And.intro (nodup_append_of_disjoint (Mu_nodup phi hl u) (NuRep_nodup phi hl u) hdisj)
    (And.intro ?_ (And.intro (by simp [Pu, mVal, nVal]) ?_))
  . intro p hp
    cases List.mem_append.mp hp with
    | inl hm => exact ((mem_Mu_iff phi hl u p).mp hm).1
    | inr hn => exact ((mem_Cu_iff phi hl u p).mp (List.mem_filter.mp hn).1).1
  . intro p q hp hq hc
    cases List.mem_append.mp hp with
    | inl hpm =>
      have hqh : Membership.mem (Hu phi hl u) q :=
        match List.mem_append.mp hq with
        | Or.inl hm => ((mem_Mu_iff phi hl u q).mp hm).1
        | Or.inr hn => ((mem_Cu_iff phi hl u q).mp (List.mem_filter.mp hn).1).1
      exact ((mem_Mu_iff phi hl u p).mp hpm).2 (Exists.intro q (And.intro hqh hc))
    | inr hpn =>
      cases List.mem_append.mp hq with
      | inl hqm =>
        have hph := ((mem_Cu_iff phi hl u p).mp (List.mem_filter.mp hpn).1).1
        exact ((mem_Mu_iff phi hl u q).mp hqm).2 (Exists.intro p (And.intro hph (isConjugate_symm hc)))
      | inr hqn =>
        have hp_lo := (List.mem_filter.mp hpn).2
        have hq_lo := (List.mem_filter.mp hqn).2
        cases lemma6_conjugate_iff_abs_diff_one.mp hc with
        | intro h2 hr =>
          rw [hr.2.2, isLowerConj_swapEnds h2 hr.1, hp_lo] at hq_lo
          cases hq_lo

/-- Upper bound: any conjugate-free duplicate-free subset `S` of `Hu` has `|S| <= m_u + n_u`. -/
theorem conjFree_subset_Hu_length_le {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l)
    (u : List (Fin 2)) {S : List (List Nat)} (hS : S.Nodup)
    (hsub : forall p, Membership.mem S p -> Membership.mem (Hu phi hl u) p)
    (hfree : forall p q, Membership.mem S p -> Membership.mem S q -> Not (IsConjugate p q)) :
    S.length <= mVal phi hl u + nVal phi hl u := by
  classical
  let Sc := S.filter fun p => decide (HasConjIn (Hu phi hl u) p)
  let Sm := S.filter fun p => !(decide (HasConjIn (Hu phi hl u) p))
  have hsum := filter_length_add_not S (fun p => decide (HasConjIn (Hu phi hl u) p))
  have hSm_le : Sm.length <= mVal phi hl u := by
    apply nodup_length_le_of_subset (nodup_filter hS _)
    intro p hp
    have hm := List.mem_filter.mp hp
    refine (mem_Mu_iff phi hl u p).mpr (And.intro (hsub p hm.1) ?_)
    intro hc; simp [hc] at hm
  have hSc_le : Sc.length <= nVal phi hl u := by
    unfold nVal NuRep
    apply nodup_involution_free_le (nodup_filter hS _) swapEnds isLowerConj
    . intro p hp
      have hm := List.mem_filter.mp hp
      exact (mem_Cu_iff phi hl u p).mpr (And.intro (hsub p hm.1) (of_decide_eq_true hm.2))
    . exact fun x hx => Cu_swapEnds_mem phi hl u hx
    . exact fun x _ => swapEnds_invol x
    . intro x hx
      cases ((mem_Cu_iff phi hl u x).mp hx).2 with
      | intro q hq => exact isLowerConj_swapEnds hq.2.len_ge hq.2.perm_p
    . intro p hp hsw
      have hmp := List.mem_filter.mp hp
      have hmsw := List.mem_filter.mp hsw
      cases (of_decide_eq_true hmp.2) with
      | intro q hq =>
        cases lemma6_conjugate_iff_abs_diff_one.mp hq.2 with
        | intro _ hr =>
          exact hfree p (swapEnds p) hmp.1 hmsw.1 (by rw [<- hr.2.2]; exact hq.2)
  change Sc.length + Sm.length = S.length at hsum
  omega

/-- `chi(n) = sum_{|u| = n} f(u)` (Valyuzhenich 2014, p. 107). -/
noncomputable def chiVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) : Nat :=
  listSum (Fw phi hl n) (fVal phi hl)

/-- `mu(n) = sum_{|u| = n} (m_u + n_u)` (Valyuzhenich 2014, p. 107). -/
noncomputable def muVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) : Nat :=
  listSum (Fw phi hl n) (fun u => mVal phi hl u + nVal phi hl u)

/-- Ancestor map `Psi_u : H_u -> H_{u'}` induced by a fixed choice of witnessing occurrence `m`
for each `p in H_u` (reused in both Section 6 and Section 7). -/
noncomputable def psiMap {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l)
    (u u' : List (Fin 2)) (p : List Nat) : List Nat :=
  letI := Classical.propDecidable
  if h : Exists fun m => factor (omegaOf phi hl) m u.length = u /\ permAt phi hl m u.length = p then
    permAt phi hl (ancStart l (Classical.choose h)) u'.length
  else []

/-- Child lift map `Lambda_u : H_{u'} -> H_u` for an interpretation `<u', i, j>` of `u`. -/
noncomputable def lambdaMap {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l)
    (u u' : List (Fin 2)) (i : Nat) (p' : List Nat) : List Nat :=
  letI := Classical.propDecidable
  if h : Exists fun m' => factor (omegaOf phi hl) m' u'.length = u' /\ permAt phi hl m' u'.length = p' then
    permAt phi hl (Classical.choose h * l + i) u.length
  else []

/-- Specification of `psiMap`: for any `p in Hu u` where `u` (`|u| >= l^2`) has interpretation
`<u', i, j>`, `psiMap` witnesses a specific occurrence `m` of `u` whose ancestor `(u', m/l)`
generates `psiMap p`. -/
theorem psiMap_spec {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u u' : List (Fin 2)} {i j : Nat}
    (hu : l * l <= u.length) (hint : IsInterpOn phi hl u u' i j)
    {p : List Nat} (hp : Membership.mem (Hu phi hl u) p) :
    Exists fun m =>
      factor (omegaOf phi hl) m u.length = u /\
      permAt phi hl m u.length = p /\
      ancOffset l m = i /\ ancRight l m u.length = j /\ ancLen l m u.length = u'.length /\
      factor (omegaOf phi hl) (ancStart l m) u'.length = u' /\
      psiMap phi hl u u' p = permAt phi hl (ancStart l m) u'.length /\
      Membership.mem (Hu phi hl u') (psiMap phi hl u u' p) := by
  have hex := (mem_Hu_iff hql u p).mp hp
  let m := Classical.choose hex
  have hm := Classical.choose_spec hex
  have hupos : 1 <= u.length := by have := Nat.mul_le_mul_left l hl; omega
  have hocc := occ_isInterpOn (hl := hl) hql.prol m u.length hupos
  rw [hm.1] at hocc
  have huniq := unique_interp_of_ge_sq hql hu hocc hint
  have hlen' : ancLen l m u.length = u'.length := by
    have := congrArg List.length huniq.2.2; rwa [factor_length] at this
  have hanc : factor (omegaOf phi hl) (ancStart l m) u'.length = u' := by
    rw [<- hlen']; exact huniq.2.2
  have hpsi : psiMap phi hl u u' p = permAt phi hl (ancStart l m) u'.length := by
    unfold psiMap; simp only [eq_true hex, dite_true]; rfl
  refine Exists.intro m (And.intro hm.1 (And.intro hm.2 (And.intro huniq.1 (And.intro huniq.2.1
    (And.intro hlen' (And.intro hanc (And.intro hpsi ?_)))))))
  rw [hpsi]; exact (mem_Hu_iff hql u' _).mpr (Exists.intro (ancStart l m) (And.intro hanc rfl))

/-- Specification of `lambdaMap`: for any `p' in Hu u'` where `u` (`|u| >= l^2`) has interpretation
`<u', i, j>`, `lambdaMap` lifts a witnessing occurrence `m'` of `u'` to `m = m' * l + i`. -/
theorem lambdaMap_spec {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u u' : List (Fin 2)} {i j : Nat}
    (hu : l * l <= u.length) (hint : IsInterpOn phi hl u u' i j)
    {p' : List Nat} (hp' : Membership.mem (Hu phi hl u') p') :
    Exists fun m' =>
      factor (omegaOf phi hl) m' u'.length = u' /\
      permAt phi hl m' u'.length = p' /\
      factor (omegaOf phi hl) (m' * l + i) u.length = u /\
      ancStart l (m' * l + i) = m' /\
      ancOffset l (m' * l + i) = i /\
      ancRight l (m' * l + i) u.length = j /\
      ancLen l (m' * l + i) u.length = u'.length /\
      lambdaMap phi hl u u' i p' = permAt phi hl (m' * l + i) u.length /\
      Membership.mem (Hu phi hl u) (lambdaMap phi hl u u' i p') := by
  have hex := (mem_Hu_iff hql u' p').mp hp'
  let m' := Classical.choose hex
  have hm' := Classical.choose_spec hex
  have hfac := factor_of_interp hql.prol hint.2.2.2.1 hint.2.2.2.2 hm'.1
  have hupos : 1 <= u.length := by have := Nat.mul_le_mul_left l hl; omega
  have hocc := occ_isInterpOn (hl := hl) hql.prol (m' * l + i) u.length hupos
  rw [hfac] at hocc
  have huniq := unique_interp_of_ge_sq hql hu hocc hint
  have hlen' : ancLen l (m' * l + i) u.length = u'.length := by
    have := congrArg List.length huniq.2.2; rwa [factor_length] at this
  have hst : ancStart l (m' * l + i) = m' := by
    unfold ancStart; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hint.2.1, Nat.add_zero]
  have hlam : lambdaMap phi hl u u' i p' = permAt phi hl (m' * l + i) u.length := by
    unfold lambdaMap; simp only [eq_true hex, dite_true]; rfl
  refine Exists.intro m' (And.intro hm'.1 (And.intro hm'.2 (And.intro hfac (And.intro hst
    (And.intro huniq.1 (And.intro huniq.2.1 (And.intro hlen' (And.intro hlam ?_))))))))
  rw [hlam]; exact (mem_Hu_iff hql u _).mpr (Exists.intro (m' * l + i) (And.intro hfac rfl))

/-- `psiMap` is injective on `Hu u` whenever `|u| >= l^2`. -/
theorem psiMap_inj_on_Hu {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u u' : List (Fin 2)} {i j : Nat}
    (hu : l * l <= u.length) (hint : IsInterpOn phi hl u u' i j)
    {p1 p2 : List Nat} (hp1 : Membership.mem (Hu phi hl u) p1) (hp2 : Membership.mem (Hu phi hl u) p2)
    (heq : psiMap phi hl u u' p1 = psiMap phi hl u u' p2) : p1 = p2 := by
  cases psiMap_spec hql hu hint hp1 with
  | intro m1 hm1 =>
    cases psiMap_spec hql hu hint hp2 with
    | intro m2 hm2 =>
      apply Classical.byContradiction
      intro hne
      have h1 := lemma7_part1 hql hu (hm1.1.trans hm2.1.symm) (by rw [hm1.2.1, hm2.2.1]; exact hne)
      rw [hm1.2.2.2.2.1] at h1
      exact h1 (hm1.2.2.2.2.2.2.1.symm.trans (heq.trans hm2.2.2.2.2.2.2.1))

/-- **Lemma 8 (Valyuzhenich 2014, p. 107-108, strengthened to `|u| >= l^2`):** If `|u| = x * l + r >= l^2`
(`1 <= r <= l`) has ancestor `u'` of length `x + 2`, then `f(u) = m_{u'} + n_{u'}`. -/
theorem lemma8_fVal_ancestor_add_two {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u u' : List (Fin 2)} {i j x r : Nat}
    (hlen : u.length = x * l + r) (hge : l * l <= u.length) (_hr1 : 1 <= r) (hrl : r <= l)
    (hint : IsInterpOn phi hl u u' i j) (hu' : u'.length = x + 2) :
    fVal phi hl u = mVal phi hl u' + nVal phi hl u' := by
  have hlt_bound : u.length < (u'.length - 1) * l + 1 := by
    rw [hlen, hu']; have : x + 2 - 1 = x + 1 := by omega
    rw [this, Nat.succ_mul]; omega
  have hlb : mVal phi hl u' + nVal phi hl u' <= fVal phi hl u := by
    have hPu := Pu_spec phi hl u'
    rw [<- hPu.2.2.1]
    apply nodup_length_le_of_inj hPu.1 (f := lambdaMap phi hl u u' i)
    . intro p' hp'
      cases lambdaMap_spec hql hge hint (hPu.2.1 p' hp') with
      | intro _ hm' => exact hm'.2.2.2.2.2.2.2.2
    . intro p1' p2' hp1' hp2' heq
      apply Classical.byContradiction; intro hne
      cases lambdaMap_spec hql hge hint (hPu.2.1 p1' hp1') with
      | intro m1' hm1' =>
        cases lambdaMap_spec hql hge hint (hPu.2.1 p2' hp2') with
        | intro m2' hm2' =>
          have h3 := lemma7_part3 hql hge (hm1'.2.2.1.trans hm2'.2.2.1.symm)
            (by rw [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]; exact hne)
            (by rw [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]
                exact hPu.2.2.2 p1' p2' hp1' hp2')
          exact h3.1 (hm1'.2.2.2.2.2.2.2.1.symm.trans (heq.trans hm2'.2.2.2.2.2.2.2.1))
  have hub : fVal phi hl u <= mVal phi hl u' + nVal phi hl u' := by
    let img := (Hu phi hl u).map (psiMap phi hl u u')
    have hnd : img.Nodup := nodup_map_of_inj_on (Hu_nodup phi hl u)
      (fun p1 p2 hp1 hp2 heq => psiMap_inj_on_Hu hql hge hint hp1 hp2 heq)
    have hsub : forall p', Membership.mem img p' -> Membership.mem (Hu phi hl u') p' := by
      intro p' hp'
      cases List.mem_map.mp hp' with
      | intro p hp =>
        cases psiMap_spec hql hge hint hp.1 with
        | intro _ hm => rw [<- hp.2]; exact hm.2.2.2.2.2.2.2
    have hfree : forall p1' p2', Membership.mem img p1' -> Membership.mem img p2' ->
        Not (IsConjugate p1' p2') := by
      intro p1' p2' hp1' hp2' hc
      cases List.mem_map.mp hp1' with
      | intro p1 hp1 =>
        cases List.mem_map.mp hp2' with
        | intro p2 hp2 =>
          cases psiMap_spec hql hge hint hp1.1 with
          | intro m1 hm1 =>
            cases psiMap_spec hql hge hint hp2.1 with
            | intro m2 hm2 =>
              have hc' : IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 u.length))
                  (permAt phi hl (ancStart l m2) (ancLen l m1 u.length)) := by
                rw [hm1.2.2.2.2.1, <- hm1.2.2.2.2.2.2.1, <- hm2.2.2.2.2.2.2.1, hp1.2, hp2.2]
                exact hc
              have heq_p := lemma7_part5 hql hge (hm1.1.trans hm2.1.symm)
                (by rw [hm1.2.2.2.2.1]; exact hlt_bound) hc'
              have h12 : p1 = p2 := hm1.2.1.symm.trans (heq_p.trans hm2.2.1)
              have h12' : p1' = p2' := hp1.2.symm.trans (congrArg _ h12 |>.trans hp2.2)
              exact isConjugate_ne hc h12'
    have hle := conjFree_subset_Hu_length_le phi hl u' hnd hsub hfree
    simpa [img, fVal] using hle
  omega

/-- **Lemma 9 (Valyuzhenich 2014, p. 108-109, strengthened to `|u| >= l^2`):** If `|u| = x * l + r >= l^2`
(`1 <= r <= l`) has ancestor `u'` of length `x + 1`, then:
1. `f(u) = f(u')`;
2. if `r = 1`, then `m_u + n_u = m_{u'} + n_{u'}`. -/
theorem lemma9_ancestor_add_one {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u u' : List (Fin 2)} {i j x r : Nat}
    (hlen : u.length = x * l + r) (hge : l * l <= u.length) (hr1 : 1 <= r) (_hrl : r <= l)
    (hint : IsInterpOn phi hl u u' i j) (hu' : u'.length = x + 1) :
    fVal phi hl u = fVal phi hl u' /\
    (r = 1 -> mVal phi hl u + nVal phi hl u = mVal phi hl u' + nVal phi hl u') := by
  have hlam_inj : forall p1' p2', Membership.mem (Hu phi hl u') p1' ->
      Membership.mem (Hu phi hl u') p2' ->
      lambdaMap phi hl u u' i p1' = lambdaMap phi hl u u' i p2' -> p1' = p2' := by
    intro p1' p2' hp1' hp2' heq
    apply Classical.byContradiction; intro hne
    cases lambdaMap_spec hql hge hint hp1' with
    | intro m1' hm1' =>
      cases lambdaMap_spec hql hge hint hp2' with
      | intro m2' hm2' =>
        have hch : permAt phi hl (m1' * l + i) u.length = permAt phi hl (m2' * l + i) u.length :=
          hm1'.2.2.2.2.2.2.2.1.symm.trans (heq.trans hm2'.2.2.2.2.2.2.2.1)
        by_cases hc : IsConjugate p1' p2'
        . have hc' : IsConjugate (permAt phi hl (ancStart l (m1' * l + i)) (ancLen l (m1' * l + i) u.length))
              (permAt phi hl (ancStart l (m2' * l + i)) (ancLen l (m1' * l + i) u.length)) := by
            rwa [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]
          by_cases hr_eq : r = 1
          . have hn_eq : u.length = (ancLen l (m1' * l + i) u.length - 1) * l + 1 := by
              rw [hm1'.2.2.2.2.2.2.1, hu', hlen, hr_eq]; simp
            have h4 := lemma7_part4 hql hge (hm1'.2.2.1.trans hm2'.2.2.1.symm) hn_eq hc'
            exact isConjugate_ne h4 hch
          . have hn_gt : (ancLen l (m1' * l + i) u.length - 1) * l + 1 < u.length := by
              rw [hm1'.2.2.2.2.2.2.1, hu', hlen]; simp; omega
            exact lemma7_part6 hql hge (hm1'.2.2.1.trans hm2'.2.2.1.symm) hn_gt hc' hch
        . have h3 := lemma7_part3 hql hge (hm1'.2.2.1.trans hm2'.2.2.1.symm)
            (by rw [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]; exact hne)
            (by rw [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]; exact hc)
          exact h3.1 hch
  have hf_le : fVal phi hl u <= fVal phi hl u' := by
    apply nodup_length_le_of_inj (Hu_nodup phi hl u) (f := psiMap phi hl u u')
    . intro p hp; cases psiMap_spec hql hge hint hp with | intro _ hm => exact hm.2.2.2.2.2.2.2
    . exact fun p1 p2 hp1 hp2 heq => psiMap_inj_on_Hu hql hge hint hp1 hp2 heq
  have hf_ge : fVal phi hl u' <= fVal phi hl u := by
    apply nodup_length_le_of_inj (Hu_nodup phi hl u') (f := lambdaMap phi hl u u' i)
    . intro p' hp'; cases lambdaMap_spec hql hge hint hp' with | intro _ hm' => exact hm'.2.2.2.2.2.2.2.2
    . exact hlam_inj
  have hf_eq : fVal phi hl u = fVal phi hl u' := Nat.le_antisymm hf_le hf_ge
  refine And.intro hf_eq ?_
  intro hr_eq
  have hCu_le : (Cu phi hl u).length <= (Cu phi hl u').length := by
    apply nodup_length_le_of_inj (Cu_nodup phi hl u) (f := psiMap phi hl u u')
    . intro p hp
      have hm := (mem_Cu_iff phi hl u p).mp hp
      cases hm.2 with
      | intro q hq =>
        cases psiMap_spec hql hge hint hm.1 with
        | intro m1 hm1 =>
          cases psiMap_spec hql hge hint hq.1 with
          | intro m2 hm2 =>
            have h2 := lemma7_part2 hql hge (hm1.1.trans hm2.1.symm)
              (by rw [hm1.2.1, hm2.2.1]; exact hq.2)
            rw [hm1.2.2.2.2.1, <- hm1.2.2.2.2.2.2.1, <- hm2.2.2.2.2.2.2.1] at h2
            exact (mem_Cu_iff phi hl u' _).mpr
              (And.intro hm1.2.2.2.2.2.2.2 (Exists.intro _ (And.intro hm2.2.2.2.2.2.2.2 h2.1)))
    . exact fun p1 p2 hp1 hp2 heq =>
        psiMap_inj_on_Hu hql hge hint ((mem_Cu_iff phi hl u p1).mp hp1).1
          ((mem_Cu_iff phi hl u p2).mp hp2).1 heq
  have hCu_ge : (Cu phi hl u').length <= (Cu phi hl u).length := by
    apply nodup_length_le_of_inj (Cu_nodup phi hl u') (f := lambdaMap phi hl u u' i)
    . intro p' hp'
      have hm := (mem_Cu_iff phi hl u' p').mp hp'
      cases hm.2 with
      | intro q' hq' =>
        cases lambdaMap_spec hql hge hint hm.1 with
        | intro m1' hm1' =>
          cases lambdaMap_spec hql hge hint hq'.1 with
          | intro m2' hm2' =>
            have hn_eq : u.length = (ancLen l (m1' * l + i) u.length - 1) * l + 1 := by
              rw [hm1'.2.2.2.2.2.2.1, hu', hlen, hr_eq]; simp
            have h4 := lemma7_part4 hql hge (hm1'.2.2.1.trans hm2'.2.2.1.symm) hn_eq
              (by rw [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]; exact hq'.2)
            rw [<- hm1'.2.2.2.2.2.2.2.1, <- hm2'.2.2.2.2.2.2.2.1] at h4
            exact (mem_Cu_iff phi hl u _).mpr
              (And.intro hm1'.2.2.2.2.2.2.2.2 (Exists.intro _ (And.intro hm2'.2.2.2.2.2.2.2.2 h4)))
    . exact fun p1' p2' hp1' hp2' heq =>
        hlam_inj p1' p2' ((mem_Cu_iff phi hl u' p1').mp hp1').1 ((mem_Cu_iff phi hl u' p2').mp hp2').1 heq
  have hn_eq' : nVal phi hl u = nVal phi hl u' := by
    have h1 := Cu_length_eq_two_mul_nVal phi hl u
    have h2 := Cu_length_eq_two_mul_nVal phi hl u'
    omega
  have hf1 := fVal_eq_mVal_add_two_nVal phi hl u
  have hf2 := fVal_eq_mVal_add_two_nVal phi hl u'
  omega

/-! ## Section 5: Proposition 4, Lemma 10, Decomposition `(k, s, r)`, Lemma 11, and Theorem 1 -/

/-- `A1(x, r) = {phi_{i; 2l-r-i}(v) | v in F_w(x+2), l-r+1 <= i < l}` (Proposition 4). -/
noncomputable def A1List {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (x r : Nat) :
    List (List (Fin 2)) :=
  (Fw phi hl (x + 2)).flatMap fun v =>
    (List.range (r - 1)).map fun d =>
      sliceBlock phi v (l - r + 1 + d) (2 * l - r - (l - r + 1 + d))

/-- `A2(x, r) = {phi_{i; l-r-i}(v) | v in F_w(x+1), 0 <= i <= l-r}` (Proposition 4). -/
noncomputable def A2List {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (x r : Nat) :
    List (List (Fin 2)) :=
  (Fw phi hl (x + 1)).flatMap fun v =>
    (List.range (l - r + 1)).map fun i =>
      sliceBlock phi v i (l - r - i)

/-- **Proposition 4 (Valyuzhenich 2014, p. 109, strengthened to `n >= l^2`):** For `n = x * l + r >= l^2`
(`1 <= r <= l`), `A1List` and `A2List` are duplicate-free, disjoint, partition `Fw phi hl n`, and
`A1List = []` when `r = 1`. -/
theorem prop4_factor_partition {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {x r : Nat} (hn : l * l <= x * l + r) (hr1 : 1 <= r) (hrl : r <= l) :
    (A1List phi hl x r).Nodup /\
    (A2List phi hl x r).Nodup /\
    (forall u, Membership.mem (A1List phi hl x r) u -> Not (Membership.mem (A2List phi hl x r) u)) /\
    (forall u, Membership.mem (Fw phi hl (x * l + r)) u <->
      Membership.mem (A1List phi hl x r) u \/ Membership.mem (A2List phi hl x r) u) /\
    (r = 1 -> A1List phi hl x r = []) := by
  have hA1_interp : forall v d, Membership.mem (Fw phi hl (x + 2)) v -> d < r - 1 ->
      (sliceBlock phi v (l - r + 1 + d) (2 * l - r - (l - r + 1 + d))).length = x * l + r /\
      IsInterpOn phi hl (sliceBlock phi v (l - r + 1 + d) (2 * l - r - (l - r + 1 + d)))
        v (l - r + 1 + d) (2 * l - r - (l - r + 1 + d)) := by
    intro v d hv hd
    have hvm := (mem_Fw_iff phi hl (x + 2) v).mp hv
    have hij : (l - r + 1 + d) + (2 * l - r - (l - r + 1 + d)) <= v.length * l := by
      rw [hvm.1, Nat.add_mul]; omega
    have hulen : (sliceBlock phi v (l - r + 1 + d) (2 * l - r - (l - r + 1 + d))).length = x * l + r := by
      rw [sliceBlock_length phi v _ _ hij, hvm.1, Nat.add_mul]; omega
    refine And.intro hulen (And.intro hvm.2 (And.intro (by omega) (And.intro (by omega)
      (And.intro (by rw [hulen, hvm.1, Nat.add_mul]; omega) rfl))))
  have hA2_interp : forall v i, Membership.mem (Fw phi hl (x + 1)) v -> i < l - r + 1 ->
      (sliceBlock phi v i (l - r - i)).length = x * l + r /\
      IsInterpOn phi hl (sliceBlock phi v i (l - r - i)) v i (l - r - i) := by
    intro v i hv hi
    have hvm := (mem_Fw_iff phi hl (x + 1) v).mp hv
    have hij : i + (l - r - i) <= v.length * l := by rw [hvm.1, Nat.succ_mul]; omega
    have hulen : (sliceBlock phi v i (l - r - i)).length = x * l + r := by
      rw [sliceBlock_length phi v _ _ hij, hvm.1, Nat.succ_mul]; omega
    refine And.intro hulen (And.intro hvm.2 (And.intro (by omega) (And.intro (by omega)
      (And.intro (by rw [hulen, hvm.1, Nat.succ_mul]; omega) rfl))))
  have hA1_nd : (A1List phi hl x r).Nodup := by
    apply nodup_flatMap_of_disjoint (Fw_nodup phi hl (x + 2))
    . intro v hv
      apply nodup_map_of_inj_on List.nodup_range
      intro d1 d2 hd1 hd2 heq
      have hi1 := hA1_interp v d1 hv (List.mem_range.mp hd1)
      have hi2 := hA1_interp v d2 hv (List.mem_range.mp hd2)
      rw [<- heq] at hi2
      have hu := unique_interp_of_ge_sq hql (by rw [hi1.1]; exact hn) hi1.2 hi2.2
      omega
    . intro v1 v2 u hv1 hv2 hne hu1 hu2
      cases List.mem_map.mp hu1 with
      | intro d1 hd1 =>
        cases List.mem_map.mp hu2 with
        | intro d2 hd2 =>
          have hi1 := hA1_interp v1 d1 hv1 (List.mem_range.mp hd1.1)
          have hi2 := hA1_interp v2 d2 hv2 (List.mem_range.mp hd2.1)
          rw [hd1.2] at hi1; rw [hd2.2] at hi2
          exact hne (unique_interp_of_ge_sq hql (by rw [hi1.1]; exact hn) hi1.2 hi2.2).2.2
  have hA2_nd : (A2List phi hl x r).Nodup := by
    apply nodup_flatMap_of_disjoint (Fw_nodup phi hl (x + 1))
    . intro v hv
      apply nodup_map_of_inj_on List.nodup_range
      intro i1 i2 hi1_m hi2_m heq
      have hi1 := hA2_interp v i1 hv (List.mem_range.mp hi1_m)
      have hi2 := hA2_interp v i2 hv (List.mem_range.mp hi2_m)
      rw [<- heq] at hi2
      exact (unique_interp_of_ge_sq hql (by rw [hi1.1]; exact hn) hi1.2 hi2.2).1
    . intro v1 v2 u hv1 hv2 hne hu1 hu2
      cases List.mem_map.mp hu1 with
      | intro i1 hi1_m =>
        cases List.mem_map.mp hu2 with
        | intro i2 hi2_m =>
          have hi1 := hA2_interp v1 i1 hv1 (List.mem_range.mp hi1_m.1)
          have hi2 := hA2_interp v2 i2 hv2 (List.mem_range.mp hi2_m.1)
          rw [hi1_m.2] at hi1; rw [hi2_m.2] at hi2
          exact hne (unique_interp_of_ge_sq hql (by rw [hi1.1]; exact hn) hi1.2 hi2.2).2.2
  have hdisj : forall u, Membership.mem (A1List phi hl x r) u -> Not (Membership.mem (A2List phi hl x r) u) := by
    intro u hu1 hu2
    cases List.mem_flatMap.mp hu1 with
    | intro v1 hv1 =>
      cases List.mem_map.mp hv1.2 with
      | intro d hd =>
        cases List.mem_flatMap.mp hu2 with
        | intro v2 hv2 =>
          cases List.mem_map.mp hv2.2 with
          | intro i hi =>
            have hi1 := hA1_interp v1 d hv1.1 (List.mem_range.mp hd.1)
            have hi2 := hA2_interp v2 i hv2.1 (List.mem_range.mp hi.1)
            rw [hd.2] at hi1; rw [hi.2] at hi2
            have heqv := (unique_interp_of_ge_sq hql (by rw [hi1.1]; exact hn) hi1.2 hi2.2).2.2
            have h1 := ((mem_Fw_iff phi hl (x + 2) v1).mp hv1.1).1
            have h2 := ((mem_Fw_iff phi hl (x + 1) v2).mp hv2.1).1
            rw [heqv] at h1; omega
  have hmem : forall u, Membership.mem (Fw phi hl (x * l + r)) u <->
      Membership.mem (A1List phi hl x r) u \/ Membership.mem (A2List phi hl x r) u := by
    intro u
    constructor
    . intro hu
      have hum := (mem_Fw_iff phi hl (x * l + r) u).mp hu
      cases hum.2 with
      | intro m hm =>
        have hpos : 1 <= u.length := by rw [hum.1]; omega
        have hocc := occ_isInterpOn (hl := hl) hql.prol m u.length hpos
        rw [hm] at hocc
        let v := factor (omegaOf phi hl) (ancStart l m) (ancLen l m u.length)
        let i := ancOffset l m; let j := ancRight l m u.length
        have hv_eq : u.length + i + j = v.length * l := hocc.2.2.2.1
        have hi_lt : i < l := hocc.2.1; have hj_lt : j < l := hocc.2.2.1
        have hsum_eq : x * l + (r + i + j) = v.length * l := by have := hum.1; omega
        have hv_len_cases : v.length = x + 1 \/ v.length = x + 2 := by
          by_cases h1 : r + i + j < 2 * l
          . left
            have hge1 : l <= r + i + j := by
              apply Classical.byContradiction; intro hlt
              have hvx : v.length * l <= x * l := by
                by_cases hgt : v.length <= x
                . exact Nat.mul_le_mul_right l hgt
                . have := Nat.mul_le_mul_right l (by omega : x + 1 <= v.length)
                  rw [Nat.succ_mul] at this; omega
              omega
            have heq : (x + 1) * l = v.length * l := by
              by_cases hle : v.length <= x + 1
              . have hge : x + 1 <= v.length := by
                  apply Classical.byContradiction; intro hlt
                  have := Nat.mul_le_mul_right l (by omega : v.length <= x); omega
                have : v.length = x + 1 := by omega
                rw [this]
              . have := Nat.mul_le_mul_right l (by omega : x + 2 <= v.length)
                rw [Nat.add_mul] at this; omega
            exact (Nat.eq_of_mul_eq_mul_right (by omega) heq).symm
          . right
            have heq : (x + 2) * l = v.length * l := by
              by_cases hle : v.length <= x + 2
              . have hge : x + 2 <= v.length := by
                  apply Classical.byContradiction; intro hlt
                  have := Nat.mul_le_mul_right l (by omega : v.length <= x + 1)
                  rw [Nat.succ_mul] at this; omega
                have : v.length = x + 2 := by omega
                rw [this]
              . have := Nat.mul_le_mul_right l (by omega : x + 3 <= v.length)
                rw [Nat.add_mul] at this; omega
            exact (Nat.eq_of_mul_eq_mul_right (by omega) heq).symm
        cases hv_len_cases with
        | inl hv1 =>
          right
          have hij : i + j = l - r := by rw [hv1, Nat.succ_mul] at hsum_eq; omega
          have hj_eq : j = l - r - i := by omega
          have hvF : Membership.mem (Fw phi hl (x + 1)) v := (mem_Fw_iff phi hl (x + 1) v).mpr (And.intro hv1 hocc.1)
          refine List.mem_flatMap.mpr (Exists.intro v (And.intro hvF ?_))
          refine List.mem_map.mpr (Exists.intro i (And.intro (List.mem_range.mpr (by omega)) ?_))
          rw [<- hj_eq]; exact hocc.2.2.2.2.symm
        | inr hv2 =>
          left
          have hij : i + j = 2 * l - r := by rw [hv2, Nat.add_mul] at hsum_eq; omega
          have hj_eq : j = 2 * l - r - i := by omega
          have hi_ge : l - r + 1 <= i := by omega
          let d := i - (l - r + 1)
          have hd_eq : l - r + 1 + d = i := by omega
          have hvF : Membership.mem (Fw phi hl (x + 2)) v := (mem_Fw_iff phi hl (x + 2) v).mpr (And.intro hv2 hocc.1)
          refine List.mem_flatMap.mpr (Exists.intro v (And.intro hvF ?_))
          refine List.mem_map.mpr (Exists.intro d (And.intro (List.mem_range.mpr (by omega)) ?_))
          rw [hd_eq, <- hj_eq]; exact hocc.2.2.2.2.symm
    . intro hor
      cases hor with
      | inl hu1 =>
        cases List.mem_flatMap.mp hu1 with
        | intro v hv =>
          cases List.mem_map.mp hv.2 with
          | intro d hd =>
            have hi := hA1_interp v d hv.1 (List.mem_range.mp hd.1)
            rw [hd.2] at hi
            refine (mem_Fw_iff phi hl (x * l + r) u).mpr (And.intro hi.1 ?_)
            cases hi.2.1 with
            | intro p hp =>
              exact Exists.intro (p * l + (l - r + 1 + d))
                (factor_of_interp hql.prol hi.2.2.2.2.1 hi.2.2.2.2.2 hp)
      | inr hu2 =>
        cases List.mem_flatMap.mp hu2 with
        | intro v hv =>
          cases List.mem_map.mp hv.2 with
          | intro i hi_m =>
            have hi := hA2_interp v i hv.1 (List.mem_range.mp hi_m.1)
            rw [hi_m.2] at hi
            refine (mem_Fw_iff phi hl (x * l + r) u).mpr (And.intro hi.1 ?_)
            cases hi.2.1 with
            | intro p hp =>
              exact Exists.intro (p * l + i)
                (factor_of_interp hql.prol hi.2.2.2.2.1 hi.2.2.2.2.2 hp)
  refine And.intro hA1_nd (And.intro hA2_nd (And.intro hdisj (And.intro hmem ?_)))
  intro hr_eq; subst hr_eq; simp [A1List]

/-- **Lemma 10 (Valyuzhenich 2014, p. 109-110, strengthened to `n >= l^2`):** For `n = x * l + r >= l^2`
(`1 <= r <= l`):
1. `chi(n) = (r - 1) * mu(x + 2) + (l - r + 1) * chi(x + 1)`;
2. `mu(n) = chi(n)` for `r > 1`, and `mu(x * l + 1) = l * mu(x + 1)`. -/
theorem lemma10_chi_mu_step {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {x r : Nat} (hn : l * l <= x * l + r) (hr1 : 1 <= r) (hrl : r <= l) :
    chiVal phi hl (x * l + r) =
      (r - 1) * muVal phi hl (x + 2) + (l - r + 1) * chiVal phi hl (x + 1) /\
    (2 <= r -> muVal phi hl (x * l + r) = chiVal phi hl (x * l + r)) /\
    (r = 1 -> muVal phi hl (x * l + 1) = l * muVal phi hl (x + 1)) := by
  have hp4 := prop4_factor_partition hql hn hr1 hrl
  have hA1_int : forall v d, Membership.mem (Fw phi hl (x + 2)) v -> d < r - 1 ->
      let i := l - r + 1 + d; let j := 2 * l - r - i; let u := sliceBlock phi v i j
      u.length = x * l + r /\ IsInterpOn phi hl u v i j := by
    intro v d hv hd
    have hvm := (mem_Fw_iff phi hl (x + 2) v).mp hv
    have hij : (l - r + 1 + d) + (2 * l - r - (l - r + 1 + d)) <= v.length * l := by
      rw [hvm.1, Nat.add_mul]; omega
    have hulen : (sliceBlock phi v (l - r + 1 + d) (2 * l - r - (l - r + 1 + d))).length = x * l + r := by
      rw [sliceBlock_length phi v _ _ hij, hvm.1, Nat.add_mul]; omega
    refine And.intro hulen (And.intro hvm.2 (And.intro (by omega) (And.intro (by omega)
      (And.intro (by rw [hulen, hvm.1, Nat.add_mul]; omega) rfl))))
  have hA2_int : forall v i, Membership.mem (Fw phi hl (x + 1)) v -> i < l - r + 1 ->
      let j := l - r - i; let u := sliceBlock phi v i j
      u.length = x * l + r /\ IsInterpOn phi hl u v i j := by
    intro v i hv hi
    have hvm := (mem_Fw_iff phi hl (x + 1) v).mp hv
    have hij : i + (l - r - i) <= v.length * l := by rw [hvm.1, Nat.succ_mul]; omega
    have hulen : (sliceBlock phi v i (l - r - i)).length = x * l + r := by
      rw [sliceBlock_length phi v _ _ hij, hvm.1, Nat.succ_mul]; omega
    refine And.intro hulen (And.intro hvm.2 (And.intro (by omega) (And.intro (by omega)
      (And.intro (by rw [hulen, hvm.1, Nat.succ_mul]; omega) rfl))))
  have hpart1 : chiVal phi hl (x * l + r) =
      (r - 1) * muVal phi hl (x + 2) + (l - r + 1) * chiVal phi hl (x + 1) := by
    unfold chiVal muVal
    rw [listSum_union_disjoint hp4.1 hp4.2.1 (Fw_nodup phi hl _) hp4.2.2.1 hp4.2.2.2.1]
    have hsum1 : listSum (A1List phi hl x r) (fVal phi hl) =
        (r - 1) * listSum (Fw phi hl (x + 2)) (fun v => mVal phi hl v + nVal phi hl v) := by
      unfold A1List
      rw [listSum_flatMap, <- listSum_mul_const]
      apply listSum_congr
      intro v hv
      rw [listSum_map]
      have hcongr : listSum (List.range (r - 1))
            (fun d => fVal phi hl (sliceBlock phi v (l - r + 1 + d) (2 * l - r - (l - r + 1 + d)))) =
          listSum (List.range (r - 1)) (fun _ => mVal phi hl v + nVal phi hl v) := by
        apply listSum_congr; intro d hd
        have hi := hA1_int v d hv (List.mem_range.mp hd)
        have hvl := ((mem_Fw_iff phi hl (x + 2) v).mp hv).1
        exact lemma8_fVal_ancestor_add_two hql hi.1 (by rw [hi.1]; exact hn) hr1 hrl hi.2 hvl
      rw [hcongr, listSum_const, List.length_range]
    have hsum2 : listSum (A2List phi hl x r) (fVal phi hl) =
        (l - r + 1) * listSum (Fw phi hl (x + 1)) (fVal phi hl) := by
      unfold A2List
      rw [listSum_flatMap, <- listSum_mul_const]
      apply listSum_congr
      intro v hv
      rw [listSum_map]
      have hcongr : listSum (List.range (l - r + 1))
            (fun i => fVal phi hl (sliceBlock phi v i (l - r - i))) =
          listSum (List.range (l - r + 1)) (fun _ => fVal phi hl v) := by
        apply listSum_congr; intro i hi_m
        have hi := hA2_int v i hv (List.mem_range.mp hi_m)
        have hvl := ((mem_Fw_iff phi hl (x + 1) v).mp hv).1
        exact (lemma9_ancestor_add_one hql hi.1 (by rw [hi.1]; exact hn) hr1 hrl hi.2 hvl).1
      rw [hcongr, listSum_const, List.length_range]
    rw [hsum1, hsum2]
  refine And.intro hpart1 (And.intro ?_ ?_)
  . intro hr2
    unfold muVal chiVal
    apply listSum_congr
    intro u hu
    have hum := (mem_Fw_iff phi hl (x * l + r) u).mp hu
    have hn0 : nVal phi hl u = 0 := by
      apply Classical.byContradiction; intro hnz
      have hpos : 0 < (Cu phi hl u).length := by have := Cu_length_eq_two_mul_nVal phi hl u; omega
      cases hCu : Cu phi hl u with
      | nil => rw [hCu] at hpos; simp at hpos
      | cons p ps =>
        have hp : Membership.mem (Cu phi hl u) p := by rw [hCu]; exact List.mem_cons_self ..
        have hpm := (mem_Cu_iff phi hl u p).mp hp
        cases hpm.2 with
        | intro q hq =>
          cases (mem_Hu_iff hql u p).mp hpm.1 with
          | intro m1 hm1 =>
            cases (mem_Hu_iff hql u q).mp hq.1 with
            | intro m2 hm2 =>
              have h72 := lemma7_part2 hql (by rw [hum.1]; exact hn) (hm1.1.trans hm2.1.symm)
                (by rw [hm1.2, hm2.2]; exact hq.2)
              have hmod : (x * l + r) % l = 1 % l := by
                rw [<- hum.1, h72.2, Nat.mul_comm _ l, Nat.mul_add_mod]
              rw [Nat.mul_comm x l, Nat.mul_add_mod] at hmod
              by_cases hrl' : r = l
              . subst hrl'; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
              . rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have hf := fVal_eq_mVal_add_two_nVal phi hl u
    omega
  . intro hr_eq
    subst hr_eq
    unfold muVal
    rw [listSum_union_disjoint hp4.1 hp4.2.1 (Fw_nodup phi hl _) hp4.2.2.1 hp4.2.2.2.1,
      hp4.2.2.2.2 rfl, listSum, Nat.zero_add]
    unfold A2List
    rw [listSum_flatMap, <- listSum_mul_const]
    apply listSum_congr
    intro v hv
    rw [listSum_map]
    have hcongr : listSum (List.range (l - 1 + 1))
          (fun i => mVal phi hl (sliceBlock phi v i (l - 1 - i)) +
                    nVal phi hl (sliceBlock phi v i (l - 1 - i))) =
        listSum (List.range (l - 1 + 1)) (fun _ => mVal phi hl v + nVal phi hl v) := by
      apply listSum_congr; intro i hi_m
      have hi := hA2_int v i hv (List.mem_range.mp hi_m)
      have hvl := ((mem_Fw_iff phi hl (x + 1) v).mp hv).1
      exact (lemma9_ancestor_add_one hql hi.1 (by rw [hi.1]; exact hn) (by omega) (by omega) hi.2 hvl).2 rfl
    rw [hcongr, listSum_const, List.length_range]
    have hl_eq : l - 1 + 1 = l := by omega
    rw [hl_eq]

/-- Helper computing `s(n)` for `m = n - 1 >= l^2`: unique `s >= 1` with `l^(s+1) <= m < l^(s+2)`. -/
def decompSAux (l : Nat) (hl : 2 <= l) (m : Nat) : Nat :=
  if h : m < l * l * l then 1
  else 1 + decompSAux l hl (m / l)
termination_by m
decreasing_by
  have hpos : 0 < m := by
    have h1 : 2 * 2 <= l * l := Nat.mul_le_mul hl hl
    have h2 : 4 * 2 <= l * l * l := Nat.mul_le_mul h1 hl
    omega
  exact Nat.div_lt_self hpos (by omega)

/-- Exponent `s(n) >= 1` in the unique representation `n = k(n) * l^s(n) + r(n)` (`n >= l^2 + 1`). -/
def decompS {l : Nat} (hl : 2 <= l) (n : Nat) : Nat := decompSAux l hl (n - 1)

/-- Quotient block index `k(n) in {l..l^2-1}` in `n = k(n) * l^s(n) + r(n)`. -/
def decompK {l : Nat} (hl : 2 <= l) (n : Nat) : Nat := (n - 1) / l ^ decompS hl n

/-- Remainder `r(n) in {1..l^s(n)}` in `n = k(n) * l^s(n) + r(n)`. -/
def decompR {l : Nat} (hl : 2 <= l) (n : Nat) : Nat := (n - 1) % l ^ decompS hl n + 1

private theorem decompSAux_bounds {l : Nat} (hl : 2 <= l) (m : Nat) (hm : l * l <= m) :
    1 <= decompSAux l hl m /\
    l ^ (decompSAux l hl m + 1) <= m /\
    m < l ^ (decompSAux l hl m + 2) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    unfold decompSAux
    by_cases hlt : m < l * l * l
    . simp only [hlt, dite_true]
      refine And.intro (Nat.le_refl 1) (And.intro ?_ ?_)
      . simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact hm
      . simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact hlt
    . simp only [hlt, dite_false]
      have hml : l * l <= m / l := by
        have h1 : l * l * l <= m := by omega
        exact Nat.le_div_iff_mul_le (by omega) |>.mpr h1
      have hpos : 0 < m := by
        have h1 : 2 * 2 <= l * l := Nat.mul_le_mul hl hl
        have h2 : 4 * 2 <= l * l * l := Nat.mul_le_mul h1 hl
        omega
      have hrec := ih (m / l) (Nat.div_lt_self hpos (by omega)) hml
      refine And.intro (by omega) (And.intro ?_ ?_)
      . have h1 : (1 + decompSAux l hl (m / l)) + 1 = (decompSAux l hl (m / l) + 1) + 1 := by omega
        rw [h1, Nat.pow_succ]
        have hd := div_mul_add_mod m l
        have := Nat.mul_le_mul_right l hrec.2.1; omega
      . have h1 : (1 + decompSAux l hl (m / l)) + 2 = (decompSAux l hl (m / l) + 2) + 1 := by omega
        rw [h1, Nat.pow_succ]
        have hd := div_mul_add_mod m l
        have hmod := Nat.mod_lt m (by omega : 0 < l)
        have hle : m / l + 1 <= l ^ (decompSAux l hl (m / l) + 2) := hrec.2.2
        have hmul := Nat.mul_le_mul_right l hle
        rw [Nat.succ_mul] at hmul; omega

/-- Existence and bounds of the canonical decomposition `(k(n), s(n), r(n))` for `n >= l^2 + 1`. -/
theorem decomp_spec {l : Nat} (hl : 2 <= l) {n : Nat} (hn : l * l + 1 <= n) :
    let s := decompS hl n; let k := decompK hl n; let r := decompR hl n
    1 <= s /\ l <= k /\ k < l * l /\ 1 <= r /\ r <= l ^ s /\ n = k * l ^ s + r := by
  have hb := decompSAux_bounds hl (n - 1) (by omega)
  let s := decompS hl n; let k := decompK hl n; let r := decompR hl n
  have hpow_pos : 0 < l ^ s := Nat.pow_pos (by omega)
  have hlo : l * l ^ s <= n - 1 := by
    have h1 : l ^ (s + 1) <= n - 1 := hb.2.1
    rw [Nat.pow_succ, Nat.mul_comm] at h1; exact h1
  have hhi : n - 1 < (l * l) * l ^ s := by
    have h1 : n - 1 < l ^ (s + 2) := hb.2.2
    have h2 : l ^ (s + 2) = (l * l) * l ^ s := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (l ^ s)]
    rw [h2] at h1; exact h1
  have hk_ge : l <= k := (Nat.le_div_iff_mul_le hpow_pos).mpr hlo
  have hk_lt : k < l * l := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hhi)
  have hrm := Nat.mod_lt (n - 1) hpow_pos
  have hd := div_mul_add_mod (n - 1) (l ^ s)
  change 1 <= s /\ l <= k /\ k < l * l /\ 1 <= r /\ r <= l ^ s /\ n = k * l ^ s + r
  refine And.intro hb.1 (And.intro hk_ge (And.intro hk_lt
    (And.intro (Nat.succ_le_succ (Nat.zero_le _)) (And.intro hrm ?_))))
  change n = ((n - 1) / l ^ s) * l ^ s + ((n - 1) % l ^ s + 1)
  omega

/-- Uniqueness of `(k, s, r)` satisfying `1 <= s`, `l <= k < l^2`, `1 <= r <= l^s`, `n = k * l^s + r`. -/
theorem decomp_unique {l : Nat} (hl : 2 <= l) {n s k r : Nat}
    (hs : 1 <= s) (hk1 : l <= k) (hk2 : k < l * l) (hr1 : 1 <= r) (hr2 : r <= l ^ s)
    (heq : n = k * l ^ s + r) :
    decompS hl n = s /\ decompK hl n = k /\ decompR hl n = r := by
  have hpow_pos : 0 < l ^ s := Nat.pow_pos (by omega)
  have hn_ge : l * l + 1 <= n := by
    have h1 : l <= l ^ s := by
      have : l ^ 1 <= l ^ s := Nat.pow_le_pow_right (by omega) hs
      simpa using this
    have h2 := Nat.mul_le_mul hk1 h1
    omega
  have hsp := decomp_spec hl hn_ge
  let s' := decompS hl n; let k' := decompK hl n; let r' := decompR hl n
  have hlo : l ^ (s + 1) <= n - 1 := by
    rw [Nat.pow_succ, Nat.mul_comm]; have := Nat.mul_le_mul_right (l ^ s) hk1; omega
  have hhi : n - 1 < l ^ (s + 2) := by
    have h2 : l ^ (s + 2) = (l * l) * l ^ s := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (l ^ s)]
    rw [h2]
    have hle := Nat.mul_le_mul_right (l ^ s) (by omega : k + 1 <= l * l)
    rw [Nat.succ_mul] at hle; omega
  have hb' := decompSAux_bounds hl (n - 1) (by omega)
  have hb1 : l ^ (s' + 1) <= n - 1 := hb'.2.1
  have hb2 : n - 1 < l ^ (s' + 2) := hb'.2.2
  have hs_eq : s' = s := by
    by_cases hlt : s' < s
    . have : l ^ (s' + 2) <= l ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    . by_cases hgt : s < s'
      . have : l ^ (s + 2) <= l ^ (s' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      . omega
  have hk_eq : k' = k := by
    change (n - 1) / l ^ s' = k; rw [hs_eq]
    have hsub : n - 1 = k * l ^ s + (r - 1) := by omega
    rw [hsub, Nat.mul_comm k _, Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hr_eq : r' = r := by
    change (n - 1) % l ^ s' + 1 = r; rw [hs_eq]
    have hsub : n - 1 = k * l ^ s + (r - 1) := by omega
    rw [hsub, Nat.mul_comm k _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  exact And.intro hs_eq (And.intro hk_eq hr_eq)

/-- **Lemma 11 (Valyuzhenich 2014, p. 110-111):** For `n = k * l^s + r` with `s >= 1`,
`l <= k < l^2`, `1 <= r <= l^s`:
1. if `r >= 2`, then `mu(n) = chi(n)`;
2. if `r = 1`, then `mu(n) = mu(k + 1) * l^s`. -/
theorem lemma11_mu_recurrence {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) :
    forall s, 1 <= s -> forall k r, l <= k -> k < l * l -> 1 <= r -> r <= l ^ s ->
      (2 <= r -> muVal phi hl (k * l ^ s + r) = chiVal phi hl (k * l ^ s + r)) /\
      (r = 1 -> muVal phi hl (k * l ^ s + 1) = muVal phi hl (k + 1) * l ^ s) := by
  intro s
  induction s with
  | zero => intro hs; omega
  | succ s ih =>
    intro _ k r hk1 hk2 hr1 hr2
    cases s with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_one] at hr2 |-
      have hn : l * l <= k * l + r := by have := Nat.mul_le_mul_right l hk1; omega
      have h10 := lemma10_chi_mu_step hql hn hr1 hr2
      refine And.intro h10.2.1 ?_
      intro hreq; subst hreq; rw [h10.2.2 rfl, Nat.mul_comm]
    | succ s' =>
      let s0 := s' + 1
      have hs0 : 1 <= s0 := by omega
      have hpow_ge : l <= l ^ s0 := by have := Nat.pow_le_pow_right (by omega : 0 < l) hs0; simpa using this
      have hpow_pos : 0 < l ^ s0 := by omega
      have hpow_succ : l ^ (s0 + 1) = l ^ s0 * l := Nat.pow_succ l s0
      refine And.intro ?_ ?_
      . intro hr2'
        let n := k * l ^ (s0 + 1) + r
        let x := (n - 1) / l; let r0 := (n - 1) % l + 1
        have hrm := Nat.mod_lt (n - 1) (by omega : 0 < l)
        have hd := div_mul_add_mod (n - 1) l
        have hn_pos : 1 <= n := by omega
        have hn_eq : n = x * l + r0 := by change n = ((n - 1) / l) * l + ((n - 1) % l + 1); omega
        have hn_ge : l * l <= x * l + r0 := by
          rw [<- hn_eq]
          have h1 : l <= l ^ (s0 + 1) := by
            have := Nat.pow_le_pow_right (by omega : 0 < l) (by omega : 1 <= s0 + 1); simpa using this
          have := Nat.mul_le_mul hk1 h1; omega
        have h10 := lemma10_chi_mu_step hql hn_ge (by omega : 1 <= r0) (by omega : r0 <= l)
        change muVal phi hl n = chiVal phi hl n
        rw [hn_eq]
        by_cases hr0 : 2 <= r0
        . exact h10.2.1 hr0
        . have hr0_eq : r0 = 1 := by omega
          have h10_1 := h10.2.2 hr0_eq
          have h10_a := h10.1
          rw [hr0_eq] at h10_a
          rw [hr0_eq, h10_1, h10_a]
          simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add]
          have hl1 : l - 1 + 1 = l := by omega
          rw [hl1]
          have hx_ge : k * l ^ s0 + 1 <= x := by
            have h1 : k * l ^ (s0 + 1) = (k * l ^ s0) * l := by rw [hpow_succ, Nat.mul_assoc]
            have h2 : (k * l ^ s0) * l + 1 <= x * l := by
              have : n = x * l + 1 := by rw [hn_eq, hr0_eq]
              omega
            apply Classical.byContradiction; intro hlt
            have := Nat.mul_le_mul_right l (by omega : x <= k * l ^ s0); omega
          have hx_le : x + 1 <= (k + 1) * l ^ s0 := by
            have h1 : (k + 1) * l ^ (s0 + 1) = ((k + 1) * l ^ s0) * l := by rw [hpow_succ, Nat.mul_assoc]
            have h2 : x * l + 1 <= ((k + 1) * l ^ s0) * l := by
              have : n = x * l + 1 := by rw [hn_eq, hr0_eq]
              have h3 : n <= (k + 1) * l ^ (s0 + 1) := by dsimp only [n, s0]; rw [Nat.succ_mul]; omega
              omega
            apply Classical.byContradiction; intro hgt
            have := Nat.mul_le_mul_right l (by omega : (k + 1) * l ^ s0 <= x); omega
          let r' := x + 1 - k * l ^ s0
          have hx1 : x + 1 = k * l ^ s0 + r' := by omega
          have hr'_le : r' <= l ^ s0 := by rw [Nat.succ_mul] at hx_le; omega
          have hrec := (ih hs0 k r' hk1 hk2 (by omega) hr'_le).1 (by omega)
          rw [hx1, hrec]
      . intro hreq; subst hreq
        have hn_eq : k * l ^ (s0 + 1) + 1 = (k * l ^ s0) * l + 1 := by rw [hpow_succ, Nat.mul_assoc]
        have hn_ge : l * l <= (k * l ^ s0) * l + 1 := by
          have h1 := Nat.mul_le_mul hk1 hpow_ge
          have h2 : k * l ^ s0 <= (k * l ^ s0) * l := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have h10 := lemma10_chi_mu_step hql hn_ge (by omega : 1 <= 1) (by omega : 1 <= l)
        have hrec := (ih hs0 k 1 hk1 hk2 (Nat.le_refl 1) hpow_pos).2 rfl
        rw [hn_eq, h10.2.2 rfl, hrec, hpow_succ, Nat.mul_left_comm, Nat.mul_comm l (l ^ s0)]

/-- **Theorem 1 (Valyuzhenich 2014, p. 107 & pp. 111-112):** Exact formula for `chi(n) = sum_{|u|=n} f(u)`
for all `n = k * l^s + r` (`s >= 1`, `l <= k < l^2`, `1 <= r <= l^s`), explicitly closing the
`k = l^2 - 1` wrap-around via Lemma 10(2) at `n = l^2 + 1`. -/
theorem theorem1_chi_recurrence {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) :
    forall s, 1 <= s -> forall k r, l <= k -> k < l * l -> 1 <= r -> r <= l ^ s ->
      chiVal phi hl (k * l ^ s + r) =
        (r - 1) * muVal phi hl (k + 2) + (l ^ s - r + 1) * chiVal phi hl (k + 1) := by
  intro s
  induction s with
  | zero => intro hs; omega
  | succ s ih =>
    intro _ k r hk1 hk2 hr1 hr2
    cases s with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_one] at hr2 |-
      have hn : l * l <= k * l + r := by have := Nat.mul_le_mul_right l hk1; omega
      exact (lemma10_chi_mu_step hql hn hr1 hr2).1
    | succ s' =>
      let s0 := s' + 1
      have hs0 : 1 <= s0 := by omega
      have hpow_ge : l <= l ^ s0 := by have := Nat.pow_le_pow_right (by omega : 0 < l) hs0; simpa using this
      have hpow_pos : 0 < l ^ s0 := by omega
      have hpow_succ : l ^ (s0 + 1) = l ^ s0 * l := Nat.pow_succ l s0
      let n := k * l ^ (s0 + 1) + r
      let x := (n - 1) / l; let r0 := (n - 1) % l + 1
      have hrm := Nat.mod_lt (n - 1) (by omega : 0 < l)
      have hd := div_mul_add_mod (n - 1) l
      have hn_eq : n = x * l + r0 := by change n = ((n - 1) / l) * l + ((n - 1) % l + 1); omega
      have hn_ge : l * l <= x * l + r0 := by
        rw [<- hn_eq]
        have h1 : l <= l ^ (s0 + 1) := by
          have := Nat.pow_le_pow_right (by omega : 0 < l) (by omega : 1 <= s0 + 1); simpa using this
        have := Nat.mul_le_mul hk1 h1; omega
      have h10 := (lemma10_chi_mu_step hql hn_ge (by omega : 1 <= r0) (by omega : r0 <= l)).1
      have hx_lo : k * l ^ s0 <= x := by
        have h1 : (k * l ^ s0) * l <= n - 1 := by rw [Nat.mul_assoc, <- hpow_succ]; omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
      have hx_hi : x + 1 <= (k + 1) * l ^ s0 := by
        have h1 : n - 1 < ((k + 1) * l ^ s0) * l := by
          dsimp only [n]; rw [Nat.mul_assoc, <- hpow_succ, Nat.succ_mul]; dsimp only [s0]; omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
      let d := x - k * l ^ s0
      have hx_eq : x = k * l ^ s0 + d := by omega
      have hd_lt : d < l ^ s0 := by rw [Nat.succ_mul] at hx_hi; omega
      have hr_eq : r = d * l + r0 := by
        have h1 : k * l ^ (s0 + 1) + r = (k * l ^ s0 + d) * l + r0 := by rw [<- hx_eq, <- hn_eq]
        rw [Nat.add_mul, Nat.mul_assoc, <- hpow_succ] at h1; omega
      have hih1 := ih hs0 k (d + 1) hk1 hk2 (by omega) (by dsimp only [s0] at hd_lt; omega)
      have hx1_eq : x + 1 = k * l ^ s0 + (d + 1) := by omega
      rw [<- hx1_eq] at hih1
      change chiVal phi hl n = _
      rw [hn_eq, h10]
      let M := muVal phi hl (k + 2); let C := chiVal phi hl (k + 1)
      by_cases hcase : d + 2 <= l ^ s0
      . have hx2_eq : x + 2 = k * l ^ s0 + (d + 2) := by omega
        have hmu2 := (lemma11_mu_recurrence hql s0 hs0 k (d + 2) hk1 hk2 (by omega) hcase).1 (by omega)
        have hih2 := ih hs0 k (d + 2) hk1 hk2 (by omega) hcase
        rw [<- hx2_eq] at hmu2 hih2
        rw [hmu2, hih2, hih1]
        have h1 : d + 2 - 1 = d + 1 := by omega
        have h2 : d + 1 - 1 = d := by omega
        have h3 : l ^ s0 - (d + 2) + 1 = l ^ s0 - d - 1 := by omega
        have h4 : l ^ s0 - (d + 1) + 1 = l ^ s0 - d := by omega
        rw [h1, h2, h3, h4]
        change (r0 - 1) * ((d + 1) * M + (l ^ s0 - d - 1) * C) +
            (l - r0 + 1) * (d * M + (l ^ s0 - d) * C) =
          (r - 1) * M + (l ^ (s0 + 1) - r + 1) * C
        have hcM : (r0 - 1) * (d + 1) + (l - r0 + 1) * d = r - 1 := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm, <- Nat.add_mul]
          have : r0 - 1 + (l - r0 + 1) = l := by omega
          rw [this, Nat.mul_comm l d]; omega
        have hcC : (r0 - 1) * (l ^ s0 - d - 1) + (l - r0 + 1) * (l ^ s0 - d) = l ^ (s0 + 1) - r + 1 := by
          have hsub : l ^ s0 - d = (l ^ s0 - d - 1) + 1 := by omega
          have h1' : (r0 - 1) * (l ^ s0 - d - 1) + (l - r0 + 1) * ((l ^ s0 - d - 1) + 1) =
              l * (l ^ s0 - d - 1) + (l - r0 + 1) := by
            rw [Nat.mul_add, Nat.mul_one, <- Nat.add_assoc, <- Nat.add_mul]
            have : r0 - 1 + (l - r0 + 1) = l := by omega
            rw [this]
          rw [<- hsub] at h1'
          rw [h1', Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one,
            Nat.mul_comm l (l ^ s0), <- hpow_succ, Nat.mul_comm l d]
          have hdl : d * l + l <= l ^ (s0 + 1) := by
            have := Nat.mul_le_mul_right l (by omega : d + 1 <= l ^ s0)
            rw [Nat.succ_mul, <- hpow_succ] at this; omega
          omega
        rw [Nat.mul_add, Nat.mul_add, <- Nat.mul_assoc, <- Nat.mul_assoc, <- Nat.mul_assoc, <- Nat.mul_assoc]
        let a1 := (r0 - 1) * (d + 1); let a2 := (l - r0 + 1) * d
        let b1 := (r0 - 1) * (l ^ s0 - d - 1); let b2 := (l - r0 + 1) * (l ^ s0 - d)
        have heq1 : a1 * M + b1 * C + (a2 * M + b2 * C) = (a1 + a2) * M + (b1 + b2) * C := by
          rw [Nat.add_mul, Nat.add_mul]; omega
        change a1 * M + b1 * C + (a2 * M + b2 * C) = _
        rw [heq1, show a1 + a2 = r - 1 from hcM, show b1 + b2 = l ^ (s0 + 1) - r + 1 from hcC]
      . have hd_eq : d = l ^ s0 - 1 := by omega
        have hx2_eq : x + 2 = (k + 1) * l ^ s0 + 1 := by
          rw [hx_eq, hd_eq, Nat.succ_mul]; omega
        have hmu2 : muVal phi hl (x + 2) = muVal phi hl (k + 2) * l ^ s0 := by
          rw [hx2_eq]
          by_cases hk_top : k + 1 < l * l
          . exact (lemma11_mu_recurrence hql s0 hs0 (k + 1) 1 (by omega) hk_top (Nat.le_refl 1) hpow_pos).2 rfl
          . have hk_eq : k + 1 = l * l := by omega
            rw [hk_eq]
            have hwrap : l * l * l ^ s0 + 1 = l * l ^ (s0 + 1) + 1 := by
              rw [Nat.mul_assoc, Nat.mul_comm l (l ^ s0), <- hpow_succ]
            rw [hwrap]
            have h11 := (lemma11_mu_recurrence hql (s0 + 1) (by omega) l 1 (Nat.le_refl l)
              (by have := Nat.mul_le_mul_left l hl; omega) (Nat.le_refl 1) (Nat.pow_pos (by omega))).2 rfl
            have h10_bridge := (lemma10_chi_mu_step hql (x := l) (r := 1) (by omega) (Nat.le_refl 1) (by omega)).2.2 rfl
            have hk2_eq : k + 2 = l * l + 1 := by omega
            rw [h11, hk2_eq, h10_bridge, hpow_succ, Nat.mul_comm (l ^ s0) l, <- Nat.mul_assoc,
              Nat.mul_comm (muVal phi hl (l + 1)) l, Nat.mul_assoc]
        rw [hmu2, hih1]
        have h1 : d + 1 - 1 = l ^ s0 - 1 := by omega
        have h2 : l ^ s0 - (d + 1) + 1 = 1 := by omega
        rw [h1, h2, Nat.one_mul]
        change (r0 - 1) * (M * l ^ s0) + (l - r0 + 1) * ((l ^ s0 - 1) * M + C) =
          (r - 1) * M + (l ^ (s0 + 1) - r + 1) * C
        have hr_val : r = l ^ (s0 + 1) - l + r0 := by
          rw [hr_eq, hd_eq, Nat.sub_mul, Nat.one_mul, hpow_succ]
        have hcM : (r0 - 1) * l ^ s0 + (l - r0 + 1) * (l ^ s0 - 1) = r - 1 := by
          have h1' : (l - r0 + 1) * (l ^ s0 - 1) + (l - r0 + 1) = (l - r0 + 1) * l ^ s0 := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            have : l - r0 + 1 <= (l - r0 + 1) * l ^ s0 := Nat.le_mul_of_pos_right _ hpow_pos
            omega
          have h2' : (r0 - 1) * l ^ s0 + (l - r0 + 1) * l ^ s0 = l ^ (s0 + 1) := by
            rw [<- Nat.add_mul, hpow_succ, Nat.mul_comm (l ^ s0) l]
            congr 1; omega
          have h3' : l <= l ^ (s0 + 1) := by rw [hpow_succ]; exact Nat.le_mul_of_pos_left l hpow_pos
          omega
        have hcC : l - r0 + 1 = l ^ (s0 + 1) - r + 1 := by
          have h3' : l <= l ^ (s0 + 1) := by rw [hpow_succ]; exact Nat.le_mul_of_pos_left l hpow_pos
          omega
        let p1 := (r0 - 1) * l ^ s0; let p2 := (l - r0 + 1) * (l ^ s0 - 1)
        have hrew : (r0 - 1) * (M * l ^ s0) + (l - r0 + 1) * ((l ^ s0 - 1) * M + C) =
            (p1 + p2) * M + (l - r0 + 1) * C := by
          rw [Nat.mul_add, Nat.mul_comm M (l ^ s0), <- Nat.mul_assoc, <- Nat.mul_assoc,
            <- Nat.add_assoc]
          dsimp only [p1, p2]; rw [<- Nat.add_mul]
        rw [hrew, show p1 + p2 = r - 1 from hcM, hcC]

/-- **Theorem 1 (Decomposition Form):** For every `n >= l^2 + 1` and `phi in Q_l`,
`chi(n) = (r(n) - 1) * mu(k(n) + 2) + (l^s(n) - r(n) + 1) * chi(k(n) + 1)`. -/
theorem theorem1_chi_decomp {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {n : Nat} (hn : l * l + 1 <= n) :
    chiVal phi hl n =
      (decompR hl n - 1) * muVal phi hl (decompK hl n + 2) +
      (l ^ decompS hl n - decompR hl n + 1) * chiVal phi hl (decompK hl n + 1) := by
  have hs := decomp_spec hl hn
  have h1 := theorem1_chi_recurrence hql (decompS hl n) hs.1 (decompK hl n) (decompR hl n)
    hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
  rwa [<- hs.2.2.2.2.2] at h1

end PNP.Valyuzhenich14ConjugacyAndChiCore
