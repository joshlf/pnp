/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CS63DyckAndCFGCore

/-!
# Dyck Re-Pairing Width, Logarithmic Upper Bound, and Separator Crossing Count (Chistikov & Vyalyi 2020)

This module (`M1`) establishes the foundational formalization for Dmitry Chistikov and Mikhail
Vyalyi, *"Re-pairing brackets"* (*35th ACM/IEEE LICS 2020*, pp. 312-326, `doi:10.1145/3373718.3394752`;
full 54-page proof version `arXiv:1904.08402v1`), anchored onto `PNP.CS63DyckAndCFGCore`:

1. **Dyck Words, Height, Symmetry, and `CS63DyckAndCFGCore` Bridge:**
   - Binary bracket words `List Bool` (`true` = `+1`, `false` = `-1`), integer balance `wordDelta`,
     `IsDyck` equivalence to `CS63DyckAndCFGCore.Dyck 1`, prefix height `height`, `maxHeight`,
     Dyck prime factorization, and sign-inversion reversal symmetry `flipRev`.
2. **Re-Pairings, Interval Width (`Repairing`, `intervalCount`), `Theorem 1`, and `Claim 22`:**
   - Exact right-endpoint interval count `intervalCount S = (S.filter (fun x => x + 1 notin S)).card`,
     proving single-element stability `|intervalCount (insert x S) - intervalCount S| <= 1`,
     subadditivity, and left-endpoint duality.
   - `Repairing w`, `wordWidth w`, forest/cut composition bounds, `Theorem 1` (`wordWidth_le_log2`:
     `wordWidth w <= Nat.log 2 w.length`, and `thm1_log_upper_bound`:
     `wordWidth w <= 3 * Nat.log 2 w.length`), and `Claim 22` (`repairing_crossings_eq_height`:
     exact separator crossing count equals `height w i`).
-/

set_option autoImplicit false

namespace PNP.ChistikovV19RepairingCore

open PNP.CS63DyckAndCFGCore

/-! ## Section 1: Dyck Words, Balance, Symmetry, and CS63 Bridge -/

/-- Maps a binary bracket symbol (`true` = opening `+`, `false` = closing `-`) to `Bracket 1`. -/
def toCS63Bracket (b : Bool) : Bracket 1 :=
  if b then openB 0 else closeB 0

/-- Signed integer weight of a bracket symbol (`true |-> 1`, `false |-> -1`). -/
def signWeight (b : Bool) : Int :=
  if b then 1 else -1

/-- Total height change (number of `+` minus number of `-`) across a word `w : List Bool`. -/
def wordDelta : List Bool -> Int
  | [] => 0
  | b :: w => signWeight b + wordDelta w

/-- `wordDelta` on empty list is zero. -/
@[simp] theorem wordDelta_nil : wordDelta [] = 0 := rfl

/-- `wordDelta` on `b :: w`. -/
@[simp] theorem wordDelta_cons (b : Bool) (w : List Bool) :
    wordDelta (b :: w) = signWeight b + wordDelta w := rfl

/-- `wordDelta` is additive under list concatenation. -/
theorem wordDelta_append (u v : List Bool) :
    wordDelta (u ++ v) = wordDelta u + wordDelta v := by
  induction u with
  | nil => simp
  | cons b u ih =>
      simp only [List.cons_append, wordDelta_cons, ih, add_assoc]

/-- Absolute value of `wordDelta w` is bounded by `w.length`. -/
theorem wordDelta_abs_le_length (w : List Bool) :
    - (w.length : Int) <= wordDelta w /\ wordDelta w <= (w.length : Int) := by
  induction w with
  | nil => simp
  | cons b w ih =>
      cases b <;> simp only [wordDelta_cons, signWeight, List.length_cons] <;> omega

/-- A word `w : List Bool` is a well-formed Dyck word iff its total balance is `0` and every
prefix has non-negative balance. -/
def IsDyck (w : List Bool) : Prop :=
  wordDelta w = 0 /\ forall k : Nat, 0 <= wordDelta (w.take k)

/-- Empty word is Dyck. -/
theorem isDyck_nil : IsDyck [] := by
  refine And.intro rfl (fun k => ?_)
  simp

/-- Concatenation of two Dyck words is Dyck. -/
theorem isDyck_append {u v : List Bool} (hu : IsDyck u) (hv : IsDyck v) :
    IsDyck (u ++ v) := by
  refine And.intro ?_ (fun k => ?_)
  . rw [wordDelta_append, hu.1, hv.1]; simp
  . by_cases hk : k <= u.length
    . rw [List.take_append_of_le_length hk]
      exact hu.2 k
    . have hkgt : u.length < k := Nat.lt_of_not_ge hk
      rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hkgt),
        wordDelta_append, hu.1, zero_add]
      exact hv.2 (k - u.length)

/-- Wrapping a Dyck word in `[true] ++ u ++ [false]` produces a Dyck word. -/
theorem isDyck_wrap {u : List Bool} (hu : IsDyck u) :
    IsDyck (true :: (u ++ [false])) := by
  refine And.intro ?_ (fun k => ?_)
  . rw [wordDelta_cons, wordDelta_append, hu.1]
    simp [signWeight]
  . cases k with
    | zero => simp
    | succ k' =>
      rw [List.take_succ_cons, wordDelta_cons]
      have hsw : signWeight true = 1 := rfl
      rw [hsw]
      by_cases hk : k' <= u.length
      . rw [List.take_append_of_le_length hk]
        have hpos := hu.2 k'
        omega
      . have hkgt : u.length < k' := Nat.lt_of_not_ge hk
        rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hkgt),
          wordDelta_append, hu.1, zero_add]
        have hsub : 1 <= k' - u.length := by omega
        have htake : ([false].take (k' - u.length)) = [false] :=
          List.take_of_length_le hsub
        rw [htake]
        simp [signWeight]

private theorem dyckRun_map_toCS63Bracket_iff :
    forall (w : List Bool) (s s' : List (Fin 1)),
      dyckRun (some s) (w.map toCS63Bracket) = some s' <->
        (forall k : Nat, 0 <= (s.length : Int) + wordDelta (w.take k)) /\
        (s'.length : Int) = (s.length : Int) + wordDelta w
  | [], s, s' => by
      simp only [List.map_nil, dyckRun, List.foldl_nil, Option.some.injEq, List.take_nil,
        wordDelta_nil, add_zero]
      constructor
      . intro h; subst h; exact And.intro (fun _ => Int.natCast_nonneg s.length) rfl
      . intro hpair; cases hpair with | intro _ hlen =>
        have hlenNat : s.length = s'.length := by omega
        exact List.ext_getElem hlenNat (fun _ _ _ => Subsingleton.elim _ _)
  | b :: w, s, s' => by
      cases b with
      | true =>
        have hih := dyckRun_map_toCS63Bracket_iff w (0 :: s) s'
        have hstep : dyckRun (some s) ((true :: w).map toCS63Bracket) =
            dyckRun (some (0 :: s)) (w.map toCS63Bracket) := by
          simp [dyckRun, toCS63Bracket, dyckStep]
        rw [hstep, hih]
        constructor
        . intro hpair; cases hpair with | intro hp hl =>
          refine And.intro (fun k => ?_) ?_
          . cases k with
            | zero => simp
            | succ k' =>
              rw [List.take_succ_cons, wordDelta_cons]
              have hsw : signWeight true = 1 := rfl
              have hpk := hp k'
              simp only [List.length_cons] at hpk
              omega
          . rw [wordDelta_cons]
            have hsw : signWeight true = 1 := rfl
            simp only [List.length_cons] at hl
            omega
        . intro hpair; cases hpair with | intro hp hl =>
          refine And.intro (fun k => ?_) ?_
          . have hpk := hp (k + 1)
            rw [List.take_succ_cons, wordDelta_cons] at hpk
            have hsw : signWeight true = 1 := rfl
            simp only [List.length_cons]
            omega
          . rw [wordDelta_cons] at hl
            have hsw : signWeight true = 1 := rfl
            simp only [List.length_cons]
            omega
      | false =>
        cases s with
        | nil =>
          have hfc : toCS63Bracket false = closeB 0 := rfl
          rw [dyckRun, List.map_cons, hfc, List.foldl_cons, dyckStep]
          have hnone : List.foldl dyckStep (none : Option (List (Fin 1)))
              (w.map toCS63Bracket) = none := foldl_dyckStep_none _
          rw [hnone]
          constructor
          . intro h; cases h
          . intro hpair; cases hpair with | intro hp _ =>
            have hp1 := hp 1
            simp [wordDelta_cons, wordDelta_nil, signWeight] at hp1
        | cons j s =>
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          have hih := dyckRun_map_toCS63Bracket_iff w s s'
          have hstep : dyckRun (some (0 :: s)) ((false :: w).map toCS63Bracket) =
              dyckRun (some s) (w.map toCS63Bracket) := by
            simp [dyckRun, toCS63Bracket, dyckStep]
          rw [hstep, hih]
          constructor
          . intro hpair; cases hpair with | intro hp hl =>
            refine And.intro (fun k => ?_) ?_
            . cases k with
              | zero => simp; omega
              | succ k' =>
                rw [List.take_succ_cons, wordDelta_cons]
                have hsw : signWeight false = -1 := rfl
                have hpk := hp k'
                simp only [List.length_cons]
                omega
            . rw [wordDelta_cons]
              have hsw : signWeight false = -1 := rfl
              simp only [List.length_cons]
              omega
          . intro hpair; cases hpair with | intro hp hl =>
            refine And.intro (fun k => ?_) ?_
            . have hpk := hp (k + 1)
              rw [List.take_succ_cons, wordDelta_cons] at hpk
              have hsw : signWeight false = -1 := rfl
              simp only [List.length_cons] at hpk
              omega
            . rw [wordDelta_cons] at hl
              have hsw : signWeight false = -1 := rfl
              simp only [List.length_cons] at hl
              omega

/-- Equivalence between `IsDyck w` and `CS63DyckAndCFGCore.Dyck 1 (w.map toCS63Bracket)`. -/
theorem isDyck_iff_cs63Dyck (w : List Bool) :
    IsDyck w <-> Dyck 1 (w.map toCS63Bracket) := by
  rw [dyck_grammar_iff_stack]
  change IsDyck w <-> dyckRun (some []) (w.map toCS63Bracket) = some []
  rw [dyckRun_map_toCS63Bracket_iff]
  simp only [IsDyck, List.length_nil, Int.natCast_zero, zero_add]
  constructor
  . intro h; cases h with | intro h1 h2 => exact And.intro h2 h1.symm
  . intro h; cases h with | intro h1 h2 => exact And.intro h2.symm h1

private theorem map_toCS63Bracket_eq_append {w : List Bool} {m1 m2 : List (Bracket 1)}
    (h : w.map toCS63Bracket = m1 ++ m2) :
    Exists (fun u1 => Exists (fun u2 =>
      w = u1 ++ u2 /\ m1 = u1.map toCS63Bracket /\ m2 = u2.map toCS63Bracket)) := by
  refine Exists.intro (w.take m1.length) (Exists.intro (w.drop m1.length) ?_)
  have htake : m1 = (w.take m1.length).map toCS63Bracket := by
    have ht := congrArg (List.take m1.length) h
    rw [<- List.map_take, List.take_append, List.take_of_length_le (le_refl m1.length),
      Nat.sub_self, List.take_zero, List.append_nil] at ht
    exact ht.symm
  have hdrop : m2 = (w.drop m1.length).map toCS63Bracket := by
    have hd := congrArg (List.drop m1.length) h
    rw [<- List.map_drop, List.drop_append] at hd
    have hm1len : (m1.map (fun x => x)).length = m1.length := by simp
    have hd1 : m1.drop m1.length = [] := List.drop_of_length_le (le_refl m1.length)
    rw [hd1, Nat.sub_self, List.drop_zero, List.nil_append] at hd
    exact hd.symm
  exact And.intro (List.take_append_drop m1.length w).symm (And.intro htake hdrop)

/-- Deleting a Dyck subword `b` from a Dyck word `a ++ b ++ c` leaves a Dyck word `a ++ c`. -/
theorem isDyck_of_insert_dyck {a b c : List Bool}
    (habc : IsDyck (a ++ b ++ c)) (hb : IsDyck b) : IsDyck (a ++ c) := by
  refine And.intro ?_ (fun k => ?_)
  . have h0 := habc.1
    rw [wordDelta_append, wordDelta_append, hb.1, add_zero] at h0
    rw [wordDelta_append]
    exact h0
  . by_cases hk : k <= a.length
    . have htake : (a ++ c).take k = (a ++ b ++ c).take k := by
        rw [List.take_append_of_le_length hk, List.append_assoc, List.take_append_of_le_length hk]
      rw [htake]
      exact habc.2 k
    . have hkgt : a.length < k := Nat.lt_of_not_ge hk
      have htake1 : (a ++ c).take k = a ++ c.take (k - a.length) := by
        rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hkgt)]
      have htake2 : (a ++ b ++ c).take (a.length + b.length + (k - a.length)) =
          a ++ b ++ c.take (k - a.length) := by
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
          List.take_append]
        have hlen1 : a.length + b.length + (k - a.length) - a.length =
            b.length + (k - a.length) := by omega
        rw [hlen1, List.take_of_length_le (by omega)]
        have hlen2 : b.length + (k - a.length) - b.length = k - a.length := by omega
        rw [hlen2, List.append_assoc]
      have hd1 : wordDelta ((a ++ c).take k) =
          wordDelta ((a ++ b ++ c).take (a.length + b.length + (k - a.length))) := by
        rw [htake1, htake2, wordDelta_append, wordDelta_append, wordDelta_append, hb.1, add_zero]
      rw [hd1]
      exact habc.2 _

/-- Every nonempty Dyck word decomposes at its first return as `true :: u1 ++ false :: u2` with
`IsDyck u1` and `IsDyck u2`. -/
theorem isDyck_prime_decomp {w : List Bool} (hw : IsDyck w) (hne : Ne w []) :
    Exists (fun u1 => Exists (fun u2 =>
      w = true :: u1 ++ false :: u2 /\ IsDyck u1 /\ IsDyck u2)) := by
  have hwcs : Dyck 1 (w.map toCS63Bracket) := (isDyck_iff_cs63Dyck w).mp hw
  have hnecs : Ne (w.map toCS63Bracket) [] := by
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  cases dyck_prime_decomp hwcs hnecs with
  | intro _ hm => cases hm with | intro m1 hm => cases hm with | intro m2 hm =>
    cases hm with | intro hmEq hm => cases hm with | intro hm1 hm2 =>
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons b0 rest =>
    rw [List.map_cons, List.cons_append] at hmEq
    injection hmEq with hb0 hrestMap
    have hb0t : b0 = true := by
      cases b0 <;> simp [toCS63Bracket, openB, closeB] at hb0; rfl
    subst hb0t
    cases map_toCS63Bracket_eq_append hrestMap with
    | intro u1 hm => cases hm with | intro tail hm =>
      cases hm with | intro hrest hm => cases hm with | intro hu1map htailmap =>
    cases tail with
    | nil => simp at htailmap
    | cons b1 u2 =>
      rw [List.map_cons] at htailmap
      injection htailmap with hb1 hu2map
      have hb1f : b1 = false := by
        cases b1 <;> simp [toCS63Bracket, openB, closeB] at hb1; rfl
      subst hb1f
      have hu1 : IsDyck u1 := (isDyck_iff_cs63Dyck u1).mpr (by rw [<- hu1map]; exact hm1)
      have hu2 : IsDyck u2 := (isDyck_iff_cs63Dyck u2).mpr (by rw [<- hu2map]; exact hm2)
      refine Exists.intro u1 (Exists.intro u2 (And.intro ?_ (And.intro hu1 hu2)))
      rw [hrest, List.cons_append]

/-- Every Dyck word has even length (`2 * (w.length / 2) = w.length`). -/
theorem isDyck_even_length {w : List Bool} (hw : IsDyck w) : Even w.length := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil => exact Exists.intro 0 (by simp [<- hn])
    | cons b rest =>
      cases isDyck_prime_decomp hw (by simp) with
      | intro u1 hm => cases hm with | intro u2 hm =>
        cases hm with | intro heq hm => cases hm with | intro hu1 hu2 =>
      have hlen : (b :: rest).length = (true :: u1 ++ false :: u2).length := congrArg List.length heq
      simp only [List.length_cons, List.length_append] at hlen hn
      have hu1e := ih u1.length (by omega) hu1 rfl
      have hu2e := ih u2.length (by omega) hu2 rfl
      cases hu1e with | intro k1 hk1 =>
      cases hu2e with | intro k2 hk2 =>
      refine Exists.intro (k1 + k2 + 1) ?_
      omega

/-- Prefix height `h(i)` of position `i` in `w` (`max 0 (wordDelta (w.take i))`). -/
def height (w : List Bool) (i : Nat) : Nat :=
  (wordDelta (w.take i)).toNat

/-- Maximum prefix height `H(w)` over all positions `0 <= i <= w.length`. -/
def maxHeight (w : List Bool) : Nat :=
  (List.range (w.length + 1)).foldl (fun acc i => max acc (height w i)) 0

private theorem foldl_max_ge_init {alpha : Type} (l : List alpha) (f : alpha -> Nat) (init : Nat) :
    init <= l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (le_max_left init (f x)) (ih _)

private theorem foldl_max_mem {alpha : Type} {l : List alpha} {f : alpha -> Nat} {init : Nat} {x : alpha}
    (hx : Membership.mem l x) : f x <= l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hys
      . exact le_trans (le_max_right init (f x)) (foldl_max_ge_init ys f _)
      . exact ih hys

private theorem foldl_max_le {alpha : Type} {l : List alpha} {f : alpha -> Nat} {init B : Nat}
    (hinit : init <= B) (hall : forall x, Membership.mem l x -> f x <= B) :
    l.foldl (fun acc y => max acc (f y)) init <= B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
      exact ih (max_le hinit (hall y List.mem_cons_self))
        (fun x hx => hall x (List.mem_cons_of_mem y hx))

/-- Every position `i <= w.length` satisfies `height w i <= maxHeight w`. -/
theorem height_le_maxHeight (w : List Bool) {i : Nat} (hi : i <= w.length) :
    height w i <= maxHeight w :=
  foldl_max_mem (List.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- `maxHeight w <= B` whenever `height w i <= B` for all `i <= w.length`. -/
theorem maxHeight_le_of_forall {w : List Bool} {B : Nat}
    (h : forall i, i <= w.length -> height w i <= B) : maxHeight w <= B :=
  foldl_max_le (Nat.zero_le B) (fun i hi => h i (Nat.lt_succ_iff.mp (List.mem_range.mp hi)))

/-- Sign-inverted reversal reflection of a bracket word (`true <-> false`, reversed). -/
def flipRev (w : List Bool) : List Bool :=
  (w.reverse).map Bool.not

/-- A bracket word is symmetric iff it equals its sign-inverted reversal. -/
def IsSymmetric (w : List Bool) : Prop :=
  flipRev w = w

/-- `flipRev` negates `wordDelta`. -/
theorem wordDelta_flipRev (w : List Bool) :
    wordDelta (flipRev w) = - wordDelta w := by
  induction w with
  | nil => simp [flipRev]
  | cons b w ih =>
      simp only [flipRev, List.reverse_cons, List.map_append, List.map_singleton,
        wordDelta_append, wordDelta_cons, wordDelta_nil]
      simp only [flipRev, List.map_reverse] at ih
      cases b <;> simp [signWeight, ih]

/-- `flipRev` preserves `IsDyck`. -/
theorem isDyck_flipRev {w : List Bool} (hw : IsDyck w) : IsDyck (flipRev w) := by
  refine And.intro ?_ (fun k => ?_)
  . rw [wordDelta_flipRev, hw.1]; simp
  . by_cases hk : k <= w.length
    . have hrev : (flipRev w).take k = flipRev (w.drop (w.length - k)) := by
        simp only [flipRev, <- List.map_take, List.take_reverse]
      rw [hrev, wordDelta_flipRev]
      have hsplit : w = w.take (w.length - k) ++ w.drop (w.length - k) :=
        (List.take_append_drop (w.length - k) w).symm
      have h0 := hw.1
      conv_lhs at h0 => rw [hsplit, wordDelta_append]
      have hpos := hw.2 (w.length - k)
      omega
    . have hkgt : w.length < k := Nat.lt_of_not_ge hk
      have hlen : (flipRev w).length <= k := by
        simp only [flipRev, List.length_map, List.length_reverse]
        exact Nat.le_of_lt hkgt
      rw [List.take_of_length_le hlen, wordDelta_flipRev, hw.1]
      simp

/-- `flipRev` preserves `maxHeight`. -/
theorem maxHeight_flipRev {w : List Bool} (hw : IsDyck w) :
    maxHeight (flipRev w) = maxHeight w := by
  have hle : forall u, IsDyck u -> maxHeight (flipRev u) <= maxHeight u := by
    intro u hu
    apply maxHeight_le_of_forall
    intro i hi
    have hlen : (flipRev u).length = u.length := by
      simp [flipRev]
    rw [hlen] at hi
    have hrev : (flipRev u).take i = flipRev (u.drop (u.length - i)) := by
      simp only [flipRev, <- List.map_take, List.take_reverse]
    have hsplit := congrArg wordDelta (List.take_append_drop (u.length - i) u).symm
    rw [wordDelta_append, hu.1] at hsplit
    have hpos := hu.2 (u.length - i)
    have hhi : height (flipRev u) i = height u (u.length - i) := by
      simp only [height, hrev, wordDelta_flipRev]
      omega
    rw [hhi]
    exact height_le_maxHeight u (Nat.sub_le u.length i)
  have h1 := hle w hw
  have h2 := hle (flipRev w) (isDyck_flipRev hw)
  have hinv : flipRev (flipRev w) = w := by
    simp [flipRev, List.map_reverse, List.map_map, Function.comp_def]
  rw [hinv] at h2
  exact Nat.le_antisymm h1 h2

/-! ## Section 2: Interval Count, Re-Pairings, and Logarithmic Upper Bound (Theorem 1) -/

/-- Number of maximal contiguous integer intervals in `S : Finset Nat`, counted via unique
right endpoints `{x in S | x + 1 notin S}`. -/
def intervalCount (S : Finset Nat) : Nat :=
  (S.filter fun x => Not (Membership.mem S (x + 1))).card

/-- The empty set has `intervalCount = 0`. -/
@[simp] theorem intervalCount_empty : intervalCount (EmptyCollection.emptyCollection : Finset Nat) = 0 := by
  simp [intervalCount]

/-- `intervalCount S <= S.card`. -/
theorem intervalCount_le_card (S : Finset Nat) : intervalCount S <= S.card :=
  Finset.card_filter_le S _

/-- Inserting one element increases `intervalCount` by at most `1`. -/
theorem intervalCount_insert_le (S : Finset Nat) (x : Nat) :
    intervalCount (insert x S) <= intervalCount S + 1 := by
  have hsub : ((insert x S).filter (fun y => Not (Membership.mem (insert x S) (y + 1)))) <=
      (insert x (S.filter fun y => Not (Membership.mem S (y + 1)))) := by
    intro y hy
    cases Finset.mem_filter.mp hy with | intro hyIn hyNext =>
    rcases Finset.mem_insert.mp hyIn with rfl | hyS
    . exact Finset.mem_insert_self y _
    . exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr (And.intro hyS (fun h => hyNext (Finset.mem_insert_of_mem h))))
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le x _)

/-- Inserting one element decreases `intervalCount` by at most `1`. -/
theorem intervalCount_le_insert_add_one (S : Finset Nat) (x : Nat) :
    intervalCount S <= intervalCount (insert x S) + 1 := by
  by_cases hx : x = 0
  . subst hx
    have hsub : (S.filter (fun y => Not (Membership.mem S (y + 1)))) <=
        ((insert 0 S).filter (fun y => Not (Membership.mem (insert 0 S) (y + 1)))) := by
      intro y hy
      cases Finset.mem_filter.mp hy with | intro hyS hyNext =>
      refine Finset.mem_filter.mpr (And.intro (Finset.mem_insert_of_mem hyS) (fun h => ?_))
      rcases Finset.mem_insert.mp h with h0 | hS
      . omega
      . exact hyNext hS
    exact le_trans (Finset.card_le_card hsub) (Nat.le_succ _)
  . have hsub : (S.filter (fun y => Not (Membership.mem S (y + 1)))) <=
        (insert (x - 1) ((insert x S).filter fun y => Not (Membership.mem (insert x S) (y + 1)))) := by
      intro y hy
      cases Finset.mem_filter.mp hy with | intro hyS hyNext =>
      by_cases hyx : y + 1 = x
      . have : y = x - 1 := by omega
        subst this
        exact Finset.mem_insert_self _ _
      . refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          (And.intro (Finset.mem_insert_of_mem hyS) (fun h => ?_)))
        rcases Finset.mem_insert.mp h with h0 | hS
        . exact hyx h0
        . exact hyNext hS
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le (x - 1) _)

/-- `intervalCount` is subadditive under finite union. -/
theorem intervalCount_union_le (A B : Finset Nat) :
    intervalCount (Union.union A B) <= intervalCount A + intervalCount B := by
  have hsub : ((Union.union A B).filter (fun y => Not (Membership.mem (Union.union A B) (y + 1)))) <=
      (Union.union (A.filter fun y => Not (Membership.mem A (y + 1)))
        (B.filter fun y => Not (Membership.mem B (y + 1)))) := by
    intro y hy
    cases Finset.mem_filter.mp hy with | intro hyAB hyNext =>
    have hyNA : Not (Membership.mem A (y + 1)) := fun h => hyNext (Finset.mem_union_left B h)
    have hyNB : Not (Membership.mem B (y + 1)) := fun h => hyNext (Finset.mem_union_right A h)
    rcases Finset.mem_union.mp hyAB with hyA | hyB
    . exact Finset.mem_union_left _ (Finset.mem_filter.mpr (And.intro hyA hyNA))
    . exact Finset.mem_union_right _ (Finset.mem_filter.mpr (And.intro hyB hyNB))
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Any contiguous closed interval `Finset.Icc a b` has `intervalCount <= 1`. -/
theorem intervalCount_Icc_le (a b : Nat) : intervalCount (Finset.Icc a b) <= 1 := by
  have hsub : ((Finset.Icc a b).filter (fun y => Not (Membership.mem (Finset.Icc a b) (y + 1)))) <= {b} := by
    intro y hy
    cases Finset.mem_filter.mp hy with | intro hyIcc hyNext =>
    cases Finset.mem_Icc.mp hyIcc with | intro hay ylb =>
    have hyb : y = b := by
      by_cases hlt : y < b
      . exact False.elim (hyNext (Finset.mem_Icc.mpr (And.intro (by omega) (by omega))))
      . omega
    exact Finset.mem_singleton.mpr hyb
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Removing a finite set `L` from `S` increases `intervalCount` by at most `L.card`. -/
theorem intervalCount_sdiff_le (S L : Finset Nat) :
    intervalCount (S \ L) <= intervalCount S + L.card := by
  classical
  induction L using Finset.induction_on generalizing S with
  | empty => simp
  | insert x L hx ih =>
      rw [Finset.card_insert_of_notMem hx]
      have h1 : S \ insert x L = (S \ L) \ {x} := by
        ext y; simp [Finset.mem_sdiff, Finset.mem_insert]; tauto
      rw [h1]
      have h2 : intervalCount ((S \ L) \ {x}) <= intervalCount (S \ L) + 1 := by
        by_cases hxSL : Membership.mem (S \ L) x
        . have hins : insert x ((S \ L) \ {x}) = S \ L := by
            ext y; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            . intro hcase; rcases hcase with rfl | hrest
              . exact Finset.mem_sdiff.mp hxSL
              . cases hrest with | intro h12 _ => exact h12
            . intro hy
              by_cases hyx : y = x
              . exact Or.inl hyx
              . exact Or.inr (And.intro hy hyx)
          have hstep := intervalCount_le_insert_add_one ((S \ L) \ {x}) x
          rwa [hins] at hstep
        . have hsdiff : (S \ L) \ {x} = S \ L := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            . intro hh; cases hh with | intro h _ => exact h
            . intro h; exact And.intro h (fun heq => hxSL (by rw [<- heq]; exact Finset.mem_sdiff.mpr h))
          rw [hsdiff]; omega
      have h3 := ih S
      omega

/-- Left-endpoint count of `S : Finset Nat` (`{x in S | x = 0 or x - 1 notin S}`). -/
def leftEndCount (S : Finset Nat) : Nat :=
  (S.filter fun x => x = 0 \/ Not (Membership.mem S (x - 1))).card

/-- Every finite set `S : Finset Nat` has `leftEndCount S = intervalCount S`. -/
theorem leftEndCount_eq_intervalCount (S : Finset Nat) :
    leftEndCount S = intervalCount S := by
  classical
  let T := S.image (fun x => x + 1)
  have hcard : T.card = S.card :=
    Finset.card_image_of_injective S (fun _ _ h => Nat.succ.inj h)
  have hleft : S \ T = S.filter (fun x => x = 0 \/ Not (Membership.mem S (x - 1))) := by
    ext x
    simp only [T, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
    constructor
    . intro hh; cases hh with | intro hxS hnx =>
      refine And.intro hxS ?_
      cases x with
      | zero => exact Or.inl rfl
      | succ y => exact Or.inr (fun hyS => hnx (Exists.intro y (And.intro hyS rfl)))
    . intro hh; cases hh with | intro hxS hxdisj =>
      rcases hxdisj with hx0 | hnx
      . refine And.intro hxS ?_
        intro hhy; cases hhy with | intro y hm => cases hm with | intro _ hyEq => omega
      . refine And.intro hxS ?_
        intro hhy; cases hhy with | intro y hm => cases hm with | intro hyS hyEq =>
        have : y = x - 1 := by omega
        subst this
        exact hnx hyS
  have hright : T \ S = (S.filter fun x => Not (Membership.mem S (x + 1))).image (fun x => x + 1) := by
    ext z
    simp only [T, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
    constructor
    . intro hh; cases hh with | intro h1 hnz =>
      cases h1 with | intro x hx1 => cases hx1 with | intro hxS hxeq =>
      subst hxeq; exact Exists.intro x (And.intro (And.intro hxS hnz) rfl)
    . intro hh; cases hh with | intro x hx1 =>
      cases hx1 with | intro hx2 hxeq => cases hx2 with | intro hxS hnx =>
      subst hxeq; exact And.intro (Exists.intro x (And.intro hxS rfl)) hnx
  have hrcard : (T \ S).card = intervalCount S := by
    rw [hright, Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
    rfl
  have hS : (S \ T).card + (Inter.inter S T).card = S.card := Finset.card_sdiff_add_card_inter S T
  have hT : (T \ S).card + (Inter.inter T S).card = T.card := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S, hcard] at hT
  have hle : leftEndCount S = (S \ T).card := by simp [leftEndCount, hleft]
  omega

/-- Reflecting a subset `S <= Finset.range N` via `x |-> N - 1 - x` preserves `intervalCount`. -/
theorem intervalCount_reflect {S : Finset Nat} {N : Nat}
    (hS : forall x, Membership.mem S x -> x < N) :
    intervalCount (S.image fun x => N - 1 - x) = intervalCount S := by
  classical
  let R := S.image (fun x => N - 1 - x)
  have hcard : (R.filter fun y => Not (Membership.mem R (y + 1))).card =
      (S.filter fun x => x = 0 \/ Not (Membership.mem S (x - 1))).card := by
    have hinj : Function.Injective (fun x : Nat => if x < N then N - 1 - x else x + N) := by
      intro a b h
      by_cases ha : a < N <;> by_cases hb : b < N <;> simp [ha, hb] at h <;> omega
    have himg : R.filter (fun y => Not (Membership.mem R (y + 1))) =
        (S.filter fun x => x = 0 \/ Not (Membership.mem S (x - 1))).image (fun x => N - 1 - x) := by
      ext y
      simp only [R, Finset.mem_filter, Finset.mem_image]
      constructor
      . intro hh; cases hh with | intro h1 hnext =>
        cases h1 with | intro x hx1 => cases hx1 with | intro hxS hxeq =>
        subst hxeq
        have hxN := hS x hxS
        refine Exists.intro x (And.intro (And.intro hxS ?_) rfl)
        by_cases hx0 : x = 0
        . exact Or.inl hx0
        . refine Or.inr (fun hx1 => hnext ?_)
          refine Exists.intro (x - 1) (And.intro hx1 ?_)
          omega
      . intro hh; cases hh with | intro x hx1 =>
        cases hx1 with | intro hx2 hxeq => cases hx2 with | intro hxS hxdisj =>
        subst hxeq
        rcases hxdisj with hx0 | hnx
        . have hxN := hS x hxS
          refine And.intro (Exists.intro x (And.intro hxS rfl)) ?_
          intro hhz; cases hhz with | intro z hz1 => cases hz1 with | intro hzS hzEq =>
          have hzN := hS z hzS
          omega
        . have hxN := hS x hxS
          refine And.intro (Exists.intro x (And.intro hxS rfl)) ?_
          intro hhz; cases hhz with | intro z hz1 => cases hz1 with | intro hzS hzEq =>
          have hzN := hS z hzS
          have : z = x - 1 := by omega
          subst this
          exact hnx hzS
    rw [himg, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have haN := hS a (Finset.mem_filter.mp ha).1
    have hbN := hS b (Finset.mem_filter.mp hb).1
    dsimp only at hab
    omega
  rw [intervalCount, hcard]
  exact leftEndCount_eq_intervalCount S

/-- Valid re-pairing `p` of a binary Dyck word `w : List Bool`: an ordered list of pairs
`(l, r)` covering all positions of `w` disjointly with `l < r`, `w[l] = true`, `w[r] = false`. -/
structure Repairing (w : List Bool) where
  -- Sequence of erased bracket pairs `(l_i, r_i)`.
  pairs : List (Prod Nat Nat)
  -- Every pair erases a `+` to the left of a `-` within `w`.
  pairs_valid : forall pr, Membership.mem pairs pr ->
    pr.1 < pr.2 /\ pr.2 < w.length /\ w[pr.1]? = some true /\ w[pr.2]? = some false
  -- No position is erased twice.
  pairs_nodup : (pairs.flatMap fun pr => [pr.1, pr.2]).Nodup
  -- Every position of `w` is erased by some pair.
  pairs_cover : forall i, i < w.length -> Membership.mem (pairs.flatMap fun pr => [pr.1, pr.2]) i

/-- Set of positions of `w` erased during the first `t` moves of `pairs`. -/
def erasedSet (pairs : List (Prod Nat Nat)) (t : Nat) : Finset Nat :=
  ((pairs.take t).flatMap fun pr => [pr.1, pr.2]).toFinset

/-- Width of a re-pairing `p`: maximum `intervalCount (erasedSet p.pairs t)` over `t`. -/
def repairingWidth {w : List Bool} (p : Repairing w) : Nat :=
  ((List.range (p.pairs.length + 1)).map fun t => intervalCount (erasedSet p.pairs t)).foldl max 0

/-- `repairingWidth p` bounds `intervalCount (erasedSet p.pairs t)` for every `t`. -/
theorem intervalCount_erasedSet_le {w : List Bool} (p : Repairing w) (t : Nat) :
    intervalCount (erasedSet p.pairs t) <= repairingWidth p := by
  by_cases ht : t <= p.pairs.length
  . exact foldl_max_mem (f := id)
      (List.mem_map.mpr (Exists.intro t (And.intro (List.mem_range.mpr (Nat.lt_succ_of_le ht)) rfl)))
  . have htgt : p.pairs.length < t := Nat.lt_of_not_ge ht
    have htake : p.pairs.take t = p.pairs := List.take_of_length_le (Nat.le_of_lt htgt)
    have hfull : erasedSet p.pairs t = erasedSet p.pairs p.pairs.length := by
      simp [erasedSet, htake, List.take_length]
    rw [hfull]
    exact foldl_max_mem (f := id)
      (List.mem_map.mpr (Exists.intro p.pairs.length (And.intro (List.mem_range.mpr (Nat.lt_succ_self _)) rfl)))

/-- Bound on `repairingWidth p` from a uniform bound on all `t <= p.pairs.length`. -/
theorem repairingWidth_le_of_forall {w : List Bool} {p : Repairing w} {B : Nat}
    (h : forall t, t <= p.pairs.length -> intervalCount (erasedSet p.pairs t) <= B) :
    repairingWidth p <= B := by
  refine foldl_max_le (f := id) (Nat.zero_le B) (fun v hv => ?_)
  cases List.mem_map.mp hv with | intro t htm => cases htm with | intro ht hteq =>
  subst hteq
  exact h t (Nat.lt_succ_iff.mp (List.mem_range.mp ht))

private theorem length_flatMap_pairs (ps : List (Prod Nat Nat)) :
    (ps.flatMap fun pr => [pr.1, pr.2]).length = 2 * ps.length := by
  induction ps with
  | nil => simp
  | cons _ ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    omega

/-- A valid re-pairing of `w` has `2 * p.pairs.length = w.length`. -/
theorem repairing_length {w : List Bool} (p : Repairing w) :
    2 * p.pairs.length = w.length := by
  let flat := p.pairs.flatMap fun pr => [pr.1, pr.2]
  have hlen : flat.length = 2 * p.pairs.length := length_flatMap_pairs p.pairs
  have hset : flat.toFinset = Finset.range w.length := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_range]
    constructor
    . intro hi
      cases List.mem_flatMap.mp hi with | intro pr hm => cases hm with | intro hpr hipr =>
      have hv := p.pairs_valid pr hpr
      rcases List.mem_cons.mp hipr with rfl | h2
      . omega
      . have : i = pr.2 := by simpa using h2
        omega
    . intro hi; exact p.pairs_cover i hi
  have hfc : flat.toFinset.card = flat.length := List.toFinset_card_of_nodup p.pairs_nodup
  rw [hset, Finset.card_range] at hfc
  omega

/-- Every valid re-pairing of `w` has width at most `w.length`. -/
theorem repairingWidth_le_length {w : List Bool} (p : Repairing w) :
    repairingWidth p <= w.length := by
  refine repairingWidth_le_of_forall (fun t _ => ?_)
  refine le_trans (intervalCount_le_card _) ?_
  have hsub : erasedSet p.pairs t <= Finset.range w.length := by
    intro i hi
    cases List.mem_flatMap.mp (List.mem_toFinset.mp hi) with | intro pr hm => cases hm with | intro hpr hipr =>
    have hv := p.pairs_valid pr (List.mem_of_mem_take hpr)
    rcases List.mem_cons.mp hipr with rfl | h2
    . exact Finset.mem_range.mpr (Nat.lt_trans hv.1 hv.2.1)
    . have : i = pr.2 := by simpa using h2
      exact Finset.mem_range.mpr (by rw [this]; exact hv.2.1)
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Helper: shift all pair indices of a `Repairing` by a constant offset `off`. -/
def shiftPairs (off : Nat) (ps : List (Prod Nat Nat)) : List (Prod Nat Nat) :=
  ps.map fun pr => (pr.1 + off, pr.2 + off)

private theorem flatMap_shiftPairs (off : Nat) (ps : List (Prod Nat Nat)) :
    (shiftPairs off ps).flatMap (fun pr => [pr.1, pr.2]) =
      (ps.flatMap (fun pr => [pr.1, pr.2])).map (fun x => x + off) := by
  induction ps with
  | nil => simp [shiftPairs]
  | cons pr ps ih =>
      dsimp [shiftPairs] at ih; dsimp [shiftPairs]
      simp only [List.map_cons, List.flatMap_cons, List.map_append, List.map_nil]
      rw [ih]

private theorem intervalCount_image_add (S : Finset Nat) (off : Nat) :
    intervalCount (S.image (fun x => x + off)) = intervalCount S := by
  have himg : (S.image (fun x => x + off)).filter (fun y => Not (Membership.mem (S.image (fun x => x + off)) (y + 1))) =
      (S.filter fun x => Not (Membership.mem S (x + 1))).image (fun x => x + off) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    . intro hh; cases hh with | intro h1 hnext =>
      cases h1 with | intro x hx1 => cases hx1 with | intro hxS hxeq =>
      subst hxeq
      exact Exists.intro x (And.intro
        (And.intro hxS (fun h => hnext (Exists.intro (x + 1) (And.intro h (by omega))))) rfl)
    . intro hh; cases hh with | intro x hx1 => cases hx1 with | intro hx2 hxeq =>
      cases hx2 with | intro hxS hnext =>
      subst hxeq
      refine And.intro (Exists.intro x (And.intro hxS rfl)) ?_
      intro hhz; cases hhz with | intro z hz1 => cases hz1 with | intro hzS hzEq =>
      have : z = x + 1 := by omega
      subst this
      exact hnext hzS
  rw [intervalCount, himg, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  rfl

private theorem exists_repairing_aux (n : Nat) :
    forall {w : List Bool}, IsDyck w -> w.length = n -> Nonempty (Repairing w) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw hn
    cases w with
    | nil =>
      refine Nonempty.intro {
        pairs := []
        pairs_valid := fun _ h => by simp at h
        pairs_nodup := List.nodup_nil
        pairs_cover := fun _ hi => by simp at hi
      }
    | cons b rest =>
      cases isDyck_prime_decomp hw (by simp) with
      | intro u1 hm => cases hm with | intro u2 hm =>
        cases hm with | intro heq hm => cases hm with | intro hu1 hu2 =>
      have hlen : (true :: u1 ++ false :: u2).length = u1.length + u2.length + 2 := by
        simp [List.length_append]; omega
      rw [<- heq, hn] at hlen
      cases ih u1.length (by omega) hu1 rfl with | intro p1 =>
      cases ih u2.length (by omega) hu2 rfl with | intro p2 =>
      let off1 := 1
      let off2 := u1.length + 2
      let ps := [(0, u1.length + 1)] ++ shiftPairs off1 p1.pairs ++ shiftPairs off2 p2.pairs
      have hflat : ps.flatMap (fun pr => [pr.1, pr.2]) =
          [0, u1.length + 1] ++
          (p1.pairs.flatMap (fun pr => [pr.1, pr.2])).map (fun x => x + off1) ++
          (p2.pairs.flatMap (fun pr => [pr.1, pr.2])).map (fun x => x + off2) := by
        simp only [ps, List.flatMap_append, flatMap_shiftPairs]
        rfl
      have hnodup : (ps.flatMap fun pr => [pr.1, pr.2]).Nodup := by
        rw [hflat]
        have hn1 : ((p1.pairs.flatMap fun pr => [pr.1, pr.2]).map (fun x => x + off1)).Nodup :=
          p1.pairs_nodup.map (fun _ _ h => by omega)
        have hn2 : ((p2.pairs.flatMap fun pr => [pr.1, pr.2]).map (fun x => x + off2)).Nodup :=
          p2.pairs_nodup.map (fun _ _ h => by omega)
        have hd01 : List.Disjoint [0, u1.length + 1]
            ((p1.pairs.flatMap fun pr => [pr.1, pr.2]).map (fun x => x + off1)) := by
          intro x hx1 hx2
          cases List.mem_map.mp hx2 with | intro y hym => cases hym with | intro hy hyeq =>
          subst hyeq
          cases List.mem_flatMap.mp hy with | intro pr hm => cases hm with | intro hpr hypr =>
          have hv := p1.pairs_valid pr hpr
          have hyb : y < u1.length := by
            rcases List.mem_cons.mp hypr with rfl | h2
            . omega
            . have : y = pr.2 := by simpa using h2
              omega
          rcases List.mem_cons.mp hx1 with h0 | h2
          . omega
          . have : y + off1 = u1.length + 1 := by simpa using h2
            omega
        have hd12 : List.Disjoint
            ([0, u1.length + 1] ++ (p1.pairs.flatMap fun pr => [pr.1, pr.2]).map (fun x => x + off1))
            ((p2.pairs.flatMap fun pr => [pr.1, pr.2]).map (fun x => x + off2)) := by
          intro x hx1 hx2
          cases List.mem_map.mp hx2 with | intro y hym => cases hym with | intro _ hyeq =>
          subst hyeq
          rcases List.mem_append.mp hx1 with h0 | h1
          . rcases List.mem_cons.mp h0 with h00 | h2
            . omega
            . have : y + off2 = u1.length + 1 := by simpa using h2
              omega
          . cases List.mem_map.mp h1 with | intro z hzm => cases hzm with | intro hz hzx =>
            cases List.mem_flatMap.mp hz with | intro pr hm => cases hm with | intro hpr hzpr =>
            have hv := p1.pairs_valid pr hpr
            have hzb : z < u1.length := by
              rcases List.mem_cons.mp hzpr with rfl | h2
              . omega
              . have : z = pr.2 := by simpa using h2
                omega
            omega
        have h0nodup : ([0, u1.length + 1] : List Nat).Nodup := by
          simp [List.nodup_cons]
        exact ((h0nodup.append hn1 hd01).append hn2 hd12)
      refine Nonempty.intro { pairs := ps, pairs_valid := ?_, pairs_nodup := hnodup, pairs_cover := ?_ }
      . intro pr hpr
        rw [heq]
        rcases List.mem_append.mp hpr with h01 | h2
        . rcases List.mem_append.mp h01 with h0 | h1
          . have : pr = (0, u1.length + 1) := by simpa using h0
            subst this
            simp only [List.length_cons, List.length_append]
            refine And.intro (by omega) (And.intro (by omega) (And.intro rfl ?_))
            rw [List.getElem?_append_right (by simp)]
            simp
          . cases List.mem_map.mp h1 with | intro pr1 hm1 => cases hm1 with | intro hpr1 hpreq =>
            subst hpreq
            have hv := p1.pairs_valid pr1 hpr1
            dsimp only
            refine And.intro (by omega) (And.intro (by simp [List.length_append]; omega) (And.intro ?_ ?_))
            . rw [show pr1.1 + off1 = pr1.1 + 1 from rfl,
                List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ]
              exact hv.2.2.1
            . rw [show pr1.2 + off1 = pr1.2 + 1 from rfl,
                List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ]
              exact hv.2.2.2
        . cases List.mem_map.mp h2 with | intro pr2 hm2 => cases hm2 with | intro hpr2 hpreq =>
          subst hpreq
          have hv := p2.pairs_valid pr2 hpr2
          dsimp only
          refine And.intro (by omega) (And.intro (by simp [List.length_append]; omega) (And.intro ?_ ?_))
          . rw [List.getElem?_append_right (by simp [off2]; omega)]
            have hidx : pr2.1 + off2 - (true :: u1).length = pr2.1 + 1 := by simp [off2]; omega
            rw [hidx, List.getElem?_cons_succ]
            exact hv.2.2.1
          . rw [List.getElem?_append_right (by simp [off2]; omega)]
            have hidx : pr2.2 + off2 - (true :: u1).length = pr2.2 + 1 := by simp [off2]; omega
            rw [hidx, List.getElem?_cons_succ]
            exact hv.2.2.2
      . intro i hi
        rw [hflat]
        by_cases hi0 : i = 0
        . subst hi0; simp
        . by_cases hi1 : i <= u1.length
          . have hmem := p1.pairs_cover (i - 1) (by omega)
            refine List.mem_append_left _ (List.mem_append_right _ ?_)
            exact List.mem_map.mpr (Exists.intro (i - 1) (And.intro hmem (by omega)))
          . by_cases hi2 : i = u1.length + 1
            . subst hi2; simp
            . have hmem := p2.pairs_cover (i - (u1.length + 2)) (by omega)
              refine List.mem_append_right _ ?_
              exact List.mem_map.mpr (Exists.intro (i - (u1.length + 2)) (And.intro hmem (by omega)))

/-- Every Dyck word admits a valid re-pairing. -/
theorem exists_repairing_of_isDyck {w : List Bool} (hw : IsDyck w) :
    Nonempty (Repairing w) :=
  exists_repairing_aux w.length hw rfl

/-- The minimum width `wordWidth w` of any valid re-pairing of a Dyck word `w` (returns `0`
if `w` is not Dyck). -/
noncomputable def wordWidth (w : List Bool) : Nat :=
  open Classical in
  if hw : IsDyck w then
    Nat.find (p := fun K => Exists (fun p : Repairing w => repairingWidth p <= K))
      (Exists.intro (repairingWidth (Classical.choice (exists_repairing_of_isDyck hw)))
        (Exists.intro (Classical.choice (exists_repairing_of_isDyck hw)) le_rfl))
  else 0

/-- Characterization of `wordWidth w <= K` for Dyck words `w`. -/
theorem wordWidth_le_iff {w : List Bool} (hw : IsDyck w) (K : Nat) :
    wordWidth w <= K <-> Exists (fun p : Repairing w => repairingWidth p <= K) := by
  classical
  unfold wordWidth
  simp only [hw, dite_true]
  constructor
  . intro h
    have hex : Exists (fun K => Exists (fun p : Repairing w => repairingWidth p <= K)) :=
      Exists.intro (repairingWidth (Classical.choice (exists_repairing_of_isDyck hw)))
        (Exists.intro (Classical.choice (exists_repairing_of_isDyck hw)) le_rfl)
    have hs := Nat.find_spec hex
    cases hs with | intro p hp => exact Exists.intro p (le_trans hp h)
  . intro h
    exact Nat.find_min' _ h

/-- Every Dyck word `w` admits an optimal re-pairing `p` with `repairingWidth p <= wordWidth w`. -/
theorem exists_optimal_repairing {w : List Bool} (hw : IsDyck w) :
    Exists (fun p : Repairing w => repairingWidth p <= wordWidth w) :=
  (wordWidth_le_iff hw (wordWidth w)).mp le_rfl

/-- `wordWidth [] = 0`. -/
@[simp] theorem wordWidth_nil : wordWidth [] = 0 := by
  apply Nat.le_zero.mp
  rw [wordWidth_le_iff isDyck_nil 0]
  refine Exists.intro (Repairing.mk [] (fun _ h => by cases h) List.nodup_nil
    (fun _ hi => by cases hi)) ?_
  simp [repairingWidth, erasedSet]

private theorem perm_flatMap_swap (ps : List (Prod Nat Nat)) :
    (ps.flatMap fun pr => [pr.2, pr.1]).Perm (ps.flatMap fun pr => [pr.1, pr.2]) := by
  induction ps with
  | nil => simp
  | cons pr ps ih =>
      simp only [List.flatMap_cons]
      exact (List.Perm.cons pr.2 (List.Perm.cons pr.1 ih)).trans (List.Perm.swap pr.1 pr.2 _)

private theorem flatMap_reflect_pairs (N : Nat) (ps : List (Prod Nat Nat)) :
    ((ps.map fun pr => (N - 1 - pr.2, N - 1 - pr.1)).flatMap fun pr => [pr.1, pr.2]) =
      (ps.flatMap fun pr => [pr.2, pr.1]).map (fun i => N - 1 - i) := by
  induction ps with
  | nil => simp
  | cons pr ps ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append]
      rw [ih]; simp

/-- Reflecting a `Repairing w` gives a `Repairing (flipRev w)` of the exact same width. -/
theorem wordWidth_flipRev {w : List Bool} (hw : IsDyck w) :
    wordWidth (flipRev w) = wordWidth w := by
  have hle : forall u, IsDyck u -> wordWidth (flipRev u) <= wordWidth u := by
    intro u hu
    rw [wordWidth_le_iff (isDyck_flipRev hu) (wordWidth u)]
    cases exists_optimal_repairing hu with | intro p hp =>
    let N := u.length
    let rpairs := p.pairs.map fun pr => (N - 1 - pr.2, N - 1 - pr.1)
    have hflat : rpairs.flatMap (fun pr => [pr.1, pr.2]) =
        (p.pairs.flatMap fun pr => [pr.2, pr.1]).map (fun i => N - 1 - i) :=
      flatMap_reflect_pairs N p.pairs
    have hget_flipRev : forall i, i < N ->
        (flipRev u)[N - 1 - i]? = (u[i]?).map Bool.not := by
      intro i hi
      simp only [flipRev, List.getElem?_map]
      rw [List.getElem?_reverse (by omega : N - 1 - i < u.length)]
      have hidx : u.length - 1 - (N - 1 - i) = i := by simp only [N]; omega
      rw [hidx]
    have hlen_fr : (flipRev u).length = N := by simp [flipRev, N]
    have hnodup_swap : (p.pairs.flatMap fun pr => [pr.2, pr.1]).Nodup :=
      (perm_flatMap_swap p.pairs).nodup_iff.mpr p.pairs_nodup
    have hnodup : (rpairs.flatMap fun pr => [pr.1, pr.2]).Nodup := by
      rw [hflat]
      refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnodup_swap
      have ha_mem : Membership.mem (p.pairs.flatMap (fun pr => [pr.1, pr.2])) a :=
        (perm_flatMap_swap p.pairs).subset ha
      have hb_mem : Membership.mem (p.pairs.flatMap (fun pr => [pr.1, pr.2])) b :=
        (perm_flatMap_swap p.pairs).subset hb
      cases List.mem_flatMap.mp ha_mem with | intro pa hma => cases hma with | intro hpa hapa =>
      cases List.mem_flatMap.mp hb_mem with | intro pb hmb => cases hmb with | intro hpb hbpb =>
      have hva := p.pairs_valid pa hpa
      have hvb := p.pairs_valid pb hpb
      have haN : a < N := by
        rcases List.mem_cons.mp hapa with rfl | h2
        . omega
        . have : a = pa.2 := by simpa using h2
          omega
      have hbN : b < N := by
        rcases List.mem_cons.mp hbpb with rfl | h2
        . omega
        . have : b = pb.2 := by simpa using h2
          omega
      omega
    refine Exists.intro { pairs := rpairs, pairs_valid := ?_, pairs_nodup := hnodup, pairs_cover := ?_ } ?_
    . intro pr hpr
      cases List.mem_map.mp hpr with | intro pr0 hm0 => cases hm0 with | intro hpr0 hpreq =>
      subst hpreq
      have hv := p.pairs_valid pr0 hpr0
      refine And.intro (by omega) (And.intro (by rw [hlen_fr]; omega) (And.intro ?_ ?_))
      . rw [hget_flipRev pr0.2 hv.2.1, hv.2.2.2]; rfl
      . rw [hget_flipRev pr0.1 (Nat.lt_trans hv.1 hv.2.1), hv.2.2.1]; rfl
    . intro i hi
      rw [hlen_fr] at hi
      rw [hflat]
      have hcov := p.pairs_cover (N - 1 - i) (by omega)
      have hcov2 : Membership.mem (p.pairs.flatMap (fun pr => [pr.2, pr.1])) (N - 1 - i) :=
        (perm_flatMap_swap p.pairs).symm.subset hcov
      exact List.mem_map.mpr (Exists.intro (N - 1 - i) (And.intro hcov2 (by omega)))
    . refine repairingWidth_le_of_forall (fun t _ => ?_)
      have himg : erasedSet rpairs t = (erasedSet p.pairs t).image (fun x => N - 1 - x) := by
        ext y
        simp only [erasedSet, rpairs, <- List.map_take, List.mem_toFinset, List.mem_flatMap,
          Finset.mem_image]
        constructor
        . intro hh; cases hh with | intro pr hpr1 => cases hpr1 with | intro hpr hypr =>
          cases List.mem_map.mp hpr with | intro pr0 hm0 => cases hm0 with | intro hpr0 hpreq =>
          subst hpreq
          rcases List.mem_cons.mp hypr with rfl | h2
          . exact Exists.intro pr0.2 (And.intro (Exists.intro pr0 (And.intro hpr0 (by simp))) rfl)
          . have : y = N - 1 - pr0.1 := by simpa using h2
            subst this
            exact Exists.intro pr0.1 (And.intro (Exists.intro pr0 (And.intro hpr0 (by simp))) rfl)
        . intro hh; cases hh with | intro x hx1 => cases hx1 with | intro hx2 hxeq =>
          cases hx2 with | intro pr0 hpr02 => cases hpr02 with | intro hpr0 hxpr0 =>
          subst hxeq
          refine Exists.intro (N - 1 - pr0.2, N - 1 - pr0.1)
            (And.intro (List.mem_map.mpr (Exists.intro pr0 (And.intro hpr0 rfl))) ?_)
          rcases List.mem_cons.mp hxpr0 with rfl | h2
          . simp
          . have : x = pr0.2 := by simpa using h2
            subst this; simp
      rw [himg, intervalCount_reflect]
      . exact le_trans (intervalCount_erasedSet_le p t) hp
      . intro x hx
        cases List.mem_flatMap.mp (List.mem_toFinset.mp hx) with | intro pr0 hm0 => cases hm0 with | intro hpr0 hxpr0 =>
        have hv := p.pairs_valid pr0 (List.mem_of_mem_take hpr0)
        rcases List.mem_cons.mp hxpr0 with rfl | h2
        . exact Nat.lt_trans hv.1 hv.2.1
        . have : x = pr0.2 := by simpa using h2
          rw [this]; exact hv.2.1
  have h1 := hle w hw
  have h2 := hle (flipRev w) (isDyck_flipRev hw)
  have hinv : flipRev (flipRev w) = w := by
    simp [flipRev, List.map_reverse, List.map_map, Function.comp_def]
  rw [hinv] at h2
  exact Nat.le_antisymm h1 h2

private theorem erasedSet_full {w : List Bool} (p : Repairing w) {t : Nat}
    (ht : p.pairs.length <= t) :
    erasedSet p.pairs t = Finset.range w.length := by
  ext i
  simp only [erasedSet, List.take_of_length_le ht, List.mem_toFinset, Finset.mem_range]
  constructor
  . intro hi
    cases List.mem_flatMap.mp hi with | intro pr hm => cases hm with | intro hpr hipr =>
    have hv := p.pairs_valid pr hpr
    rcases List.mem_cons.mp hipr with rfl | h2
    . exact Nat.lt_trans hv.1 hv.2.1
    . have : i = pr.2 := by simpa using h2
      rw [this]; exact hv.2.1
  . intro hi; exact p.pairs_cover i hi

private theorem intervalCount_range_le (n : Nat) :
    intervalCount (Finset.range n) <= 1 := by
  cases n with
  | zero => simp [intervalCount]
  | succ m =>
    have hEq : Finset.range (m + 1) = Finset.Icc 0 m := by
      ext x; simp [Finset.mem_range, Finset.mem_Icc]; omega
    rw [hEq]
    exact intervalCount_Icc_le 0 m

private theorem intervalCount_range_union_image_add (m : Nat) (S : Finset Nat) :
    intervalCount (Union.union (Finset.range m) (S.image (fun x => x + m))) <= 1 + intervalCount S := by
  cases m with
  | zero =>
    have h0 : Union.union (Finset.range 0) (S.image (fun x => x + 0)) = S := by ext x; simp
    rw [h0]
    omega
  | succ k =>
    let T := Union.union (Finset.range (k + 1)) (S.image (fun x => x + (k + 1)))
    have hsub : (T.filter (fun y => Not (Membership.mem T (y + 1)))) <=
        (Union.union {k} ((S.filter fun x => Not (Membership.mem S (x + 1))).image (fun x => x + (k + 1)))) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      cases hy with | intro hyT hnext =>
      rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      by_cases hyk : y < k + 1
      . left
        by_cases hyEq : y = k
        . exact hyEq
        . exfalso
          apply hnext
          exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      . right
        rcases Finset.mem_union.mp hyT with hR | hI
        . rw [Finset.mem_range] at hR; omega
        . cases Finset.mem_image.mp hI with | intro x hxm => cases hxm with | intro hxS hxeq =>
          subst hxeq
          refine Exists.intro x (And.intro (Finset.mem_filter.mpr (And.intro hxS ?_)) rfl)
          intro hxs
          apply hnext
          exact Finset.mem_union_right _ (Finset.mem_image.mpr (Exists.intro (x + 1) (And.intro hxs (by omega))))
    refine le_trans (Finset.card_le_card hsub) ?_
    refine le_trans (Finset.card_union_le _ _) ?_
    simp only [Finset.card_singleton]
    exact Nat.add_le_add_left Finset.card_image_le 1

/-- Index shift used when deleting a contiguous block of length `bLen` starting at `a`. -/
def liftIdx (a bLen x : Nat) : Nat :=
  if x < a then x else x + bLen

/-- Lifts all pair endpoints by `liftIdx a bLen`. -/
def liftPairs (a bLen : Nat) (ps : List (Prod Nat Nat)) : List (Prod Nat Nat) :=
  ps.map fun pr => (liftIdx a bLen pr.1, liftIdx a bLen pr.2)

private theorem liftIdx_strictMono (a bLen : Nat) {x y : Nat} (h : x < y) :
    liftIdx a bLen x < liftIdx a bLen y := by
  by_cases hx : x < a <;> by_cases hy : y < a <;> simp [liftIdx, hx, hy] <;> omega

private theorem liftIdx_injective (a bLen : Nat) : Function.Injective (liftIdx a bLen) := by
  intro x y hxy
  by_cases hlt : x < y
  . exact False.elim ((Nat.ne_of_lt (liftIdx_strictMono a bLen hlt)) hxy)
  . by_cases hgt : y < x
    . exact False.elim ((Nat.ne_of_gt (liftIdx_strictMono a bLen hgt)) hxy)
    . omega

private theorem flatMap_liftPairs (a bLen : Nat) (ps : List (Prod Nat Nat)) :
    (liftPairs a bLen ps).flatMap (fun pr => [pr.1, pr.2]) =
      (ps.flatMap fun pr => [pr.1, pr.2]).map (liftIdx a bLen) := by
  induction ps with
  | nil => simp [liftPairs]
  | cons pr ps ih =>
      dsimp [liftPairs] at ih; dsimp [liftPairs]
      simp only [List.map_cons, List.flatMap_cons, List.map_append, List.map_nil]
      rw [ih]

private theorem intervalCount_cut_union_le (a bLen : Nat) (S : Finset Nat) :
    intervalCount (Union.union ((Finset.range bLen).image (fun x => x + a)) (S.image (liftIdx a bLen))) <=
      1 + intervalCount S := by
  cases bLen with
  | zero =>
    have h0 : Union.union ((Finset.range 0).image (fun x => x + a)) (S.image (liftIdx a 0)) = S := by
      ext x
      simp only [Finset.range_zero, Finset.image_empty, Finset.empty_union, Finset.mem_image]
      constructor
      . intro hh; cases hh with | intro y hym => cases hym with | intro hy hyeq =>
        subst hyeq
        by_cases hya : y < a <;> simp [liftIdx, hya, hy]
      . intro hx
        exact Exists.intro x (And.intro hx (by by_cases hxa : x < a <;> simp [liftIdx, hxa]))
    rw [h0]
    omega
  | succ k =>
    let T := Union.union ((Finset.range (k + 1)).image (fun x => x + a)) (S.image (liftIdx a (k + 1)))
    have hsub : (T.filter (fun y => Not (Membership.mem T (y + 1)))) <=
        (Union.union {a + k} ((S.filter fun x => Not (Membership.mem S (x + 1))).image (liftIdx a (k + 1)))) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      cases hy with | intro hyT hnext =>
      rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      by_cases hyLt : y < a
      . right
        rcases Finset.mem_union.mp hyT with hB | hS
        . cases Finset.mem_image.mp hB with | intro z hzm => cases hzm with | intro _ hzeq => subst hzeq; omega
        . cases Finset.mem_image.mp hS with | intro x hxm => cases hxm with | intro hxS hxeq =>
          subst hxeq
          have hxa : x < a := by
            by_cases hx : x < a
            . exact hx
            . simp [liftIdx, hx] at hyLt; omega
          have hyx : liftIdx a (k + 1) x = x := by simp [liftIdx, hxa]
          rw [hyx] at hyLt hnext
          have hx1 : x + 1 < a := by
            by_cases hx1a : x + 1 < a
            . exact hx1a
            . have hEq : x + 1 = a := by omega
              exfalso; apply hnext
              exact Finset.mem_union_left _
                (Finset.mem_image.mpr (Exists.intro 0 (And.intro (Finset.mem_range.mpr (by omega)) (by omega))))
          refine Exists.intro x (And.intro (Finset.mem_filter.mpr (And.intro hxS ?_)) rfl)
          intro hxs
          apply hnext
          refine Finset.mem_union_right _ (Finset.mem_image.mpr (Exists.intro (x + 1) (And.intro hxs ?_)))
          simp [liftIdx, hx1]
      . by_cases hyMid : y < a + (k + 1)
        . left
          by_cases hyEq : y = a + k
          . exact hyEq
          . exfalso; apply hnext
            refine Finset.mem_union_left _ (Finset.mem_image.mpr (Exists.intro (y + 1 - a) (And.intro ?_ (by omega))))
            rw [Finset.mem_range]; omega
        . right
          rcases Finset.mem_union.mp hyT with hB | hS
          . cases Finset.mem_image.mp hB with | intro z hzm => cases hzm with | intro hz hzeq =>
            subst hzeq
            rw [Finset.mem_range] at hz; omega
          . cases Finset.mem_image.mp hS with | intro x hxm => cases hxm with | intro hxS hxeq =>
            subst hxeq
            have hxa : Not (x < a) := by
              intro hxa
              have hlt : liftIdx a (k + 1) x < a := by simp [liftIdx, hxa]
              omega
            have hyx : liftIdx a (k + 1) x = x + (k + 1) := by simp [liftIdx, hxa]
            refine Exists.intro x (And.intro (Finset.mem_filter.mpr (And.intro hxS ?_)) rfl)
            intro hxs
            apply hnext
            refine Finset.mem_union_right _ (Finset.mem_image.mpr (Exists.intro (x + 1) (And.intro hxs ?_)))
            have hx1 : Not (x + 1 < a) := by omega
            have hstep : liftIdx a (k + 1) (x + 1) = x + 1 + (k + 1) := by simp [liftIdx, hx1]
            rw [hstep, hyx]; omega
    refine le_trans (Finset.card_le_card hsub) ?_
    refine le_trans (Finset.card_union_le _ _) ?_
    simp only [Finset.card_singleton]
    exact Nat.add_le_add_left Finset.card_image_le 1

/-- Wrapping a re-pairing of `u` inside an outer pair `(0, u.length + 1)` preserves width above `1`. -/
def repairWrapPrime {u : List Bool} (p : Repairing u) : Repairing (true :: u ++ [false]) where
  pairs := shiftPairs 1 p.pairs ++ [(0, u.length + 1)]
  pairs_valid := by
    intro pr hpr
    rcases List.mem_append.mp hpr with h1 | h0
    . cases List.mem_map.mp h1 with | intro pr0 hm0 => cases hm0 with | intro hpr0 hpreq =>
      subst hpreq
      have hv := p.pairs_valid pr0 hpr0
      dsimp only
      refine And.intro (by omega) (And.intro (by simp [List.length_append]; omega) (And.intro ?_ ?_))
      . rw [List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ]
        exact hv.2.2.1
      . rw [List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ]
        exact hv.2.2.2
    . have : pr = (0, u.length + 1) := by simpa using h0
      subst this
      simp only [List.length_cons, List.length_append, List.length_nil]
      refine And.intro (by omega) (And.intro (by omega) (And.intro rfl ?_))
      rw [List.getElem?_append_right (by simp)]
      simp
  pairs_nodup := by
    rw [List.flatMap_append, flatMap_shiftPairs]
    have hnod1 : ((p.pairs.flatMap fun pr => [pr.1, pr.2]).map (fun x => x + 1)).Nodup :=
      p.pairs_nodup.map (fun _ _ h => by omega)
    have hnod0 : (([(0, u.length + 1)] : List (Prod Nat Nat)).flatMap fun pr => [pr.1, pr.2]).Nodup := by
      simp [List.nodup_cons]
    refine hnod1.append hnod0 ?_
    intro x hx1 hx0
    cases List.mem_map.mp hx1 with | intro y hym => cases hym with | intro hy hyeq =>
    subst hyeq
    cases List.mem_flatMap.mp hy with | intro pr0 hm0 => cases hm0 with | intro hpr0 hypr0 =>
    have hv := p.pairs_valid pr0 hpr0
    have hyb : y < u.length := by
      rcases List.mem_cons.mp hypr0 with rfl | h2
      . exact Nat.lt_trans hv.1 hv.2.1
      . have : y = pr0.2 := by simpa using h2
        rw [this]; exact hv.2.1
    have hxmem : Membership.mem [0, u.length + 1] (y + 1) := by simpa using hx0
    rcases List.mem_cons.mp hxmem with h0 | h2
    . omega
    . have : y + 1 = u.length + 1 := by simpa using h2
      omega
  pairs_cover := by
    intro i hi
    rw [List.flatMap_append, flatMap_shiftPairs]
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hi0 : i = 0
    . subst hi0; exact List.mem_append_right _ (by simp)
    . by_cases hiend : i = u.length + 1
      . subst hiend; exact List.mem_append_right _ (by simp)
      . refine List.mem_append_left _
          (List.mem_map.mpr (Exists.intro (i - 1) (And.intro (p.pairs_cover (i - 1) (by omega)) (by omega))))

/-- Width bound for `repairWrapPrime`: `<= max 1 (repairingWidth p)`. -/
theorem repairingWidth_repairWrapPrime {u : List Bool} (p : Repairing u) :
    repairingWidth (repairWrapPrime p) <= max 1 (repairingWidth p) := by
  refine repairingWidth_le_of_forall (fun t _ => ?_)
  by_cases ht : t <= p.pairs.length
  . have htake : (repairWrapPrime p).pairs.take t = shiftPairs 1 (p.pairs.take t) := by
      dsimp only [repairWrapPrime]
      rw [List.take_append_of_le_length (by simp [shiftPairs]; exact ht)]
      simp [shiftPairs, List.map_take]
    have heq : erasedSet (repairWrapPrime p).pairs t = (erasedSet p.pairs t).image (fun x => x + 1) := by
      ext y
      simp only [erasedSet, htake, flatMap_shiftPairs, List.mem_toFinset, List.mem_map, Finset.mem_image]
    rw [heq, intervalCount_image_add]
    exact le_trans (intervalCount_erasedSet_le p t) (le_max_right _ _)
  . have htge : (repairWrapPrime p).pairs.length <= t := by
      simp only [repairWrapPrime, shiftPairs, List.length_append, List.length_map,
        List.length_cons, List.length_nil]
      omega
    rw [erasedSet_full (repairWrapPrime p) htge]
    exact le_trans (intervalCount_range_le _) (le_max_left _ _)

/-- Bounds the width of `(true :: u ++ [false])` by `max 1 (wordWidth u)`. -/
theorem wordWidth_wrap_prime {u : List Bool} (hu : IsDyck u) :
    wordWidth (true :: u ++ [false]) <= max 1 (wordWidth u) := by
  cases exists_optimal_repairing hu with | intro p hp =>
  have hu' : IsDyck (true :: u ++ [false]) := by simpa only [List.cons_append] using isDyck_wrap hu
  rw [wordWidth_le_iff hu' _]
  exact Exists.intro (repairWrapPrime p) (le_trans (repairingWidth_repairWrapPrime p)
    (max_le (le_max_left _ _) (le_trans hp (le_max_right _ _))))

/-- Concatenates two re-pairings sequentially on `u ++ v`, shifting `v` by `u.length`. -/
def repairAppend {u v : List Bool} (p1 : Repairing u) (p2 : Repairing v) : Repairing (u ++ v) where
  pairs := p1.pairs ++ shiftPairs u.length p2.pairs
  pairs_valid := by
    intro pr hpr
    rcases List.mem_append.mp hpr with h1 | h2
    . have hv := p1.pairs_valid pr h1
      refine And.intro hv.1 (And.intro (by simp [List.length_append]; omega) (And.intro ?_ ?_))
      . rw [List.getElem?_append_left (Nat.lt_trans hv.1 hv.2.1)]; exact hv.2.2.1
      . rw [List.getElem?_append_left hv.2.1]; exact hv.2.2.2
    . cases List.mem_map.mp h2 with | intro pr2 hm2 => cases hm2 with | intro hpr2 hpreq =>
      subst hpreq
      have hv := p2.pairs_valid pr2 hpr2
      dsimp only
      refine And.intro (by omega) (And.intro (by simp [List.length_append]; omega) (And.intro ?_ ?_))
      . rw [List.getElem?_append_right (by omega)]
        simpa [Nat.add_sub_cancel_left] using hv.2.2.1
      . rw [List.getElem?_append_right (by omega)]
        simpa [Nat.add_sub_cancel_left] using hv.2.2.2
  pairs_nodup := by
    rw [List.flatMap_append, flatMap_shiftPairs]
    have hnod2 : ((p2.pairs.flatMap fun pr => [pr.1, pr.2]).map (fun x => x + u.length)).Nodup :=
      p2.pairs_nodup.map (fun _ _ h => by omega)
    refine p1.pairs_nodup.append hnod2 ?_
    intro x hx1 hx2
    cases List.mem_flatMap.mp hx1 with | intro pr1 hm1 => cases hm1 with | intro hpr1 hxpr1 =>
    have hv1 := p1.pairs_valid pr1 hpr1
    have hxlt : x < u.length := by
      rcases List.mem_cons.mp hxpr1 with rfl | h2
      . exact Nat.lt_trans hv1.1 hv1.2.1
      . have : x = pr1.2 := by simpa using h2
        rw [this]; exact hv1.2.1
    cases List.mem_map.mp hx2 with | intro y hym => cases hym with | intro _ hyeq =>
    subst hyeq
    omega
  pairs_cover := by
    intro i hi
    rw [List.flatMap_append, flatMap_shiftPairs]
    simp only [List.length_append] at hi
    by_cases hiu : i < u.length
    . exact List.mem_append_left _ (p1.pairs_cover i hiu)
    . refine List.mem_append_right _ ?_
      exact List.mem_map.mpr
        (Exists.intro (i - u.length) (And.intro (p2.pairs_cover (i - u.length) (by omega)) (by omega)))

/-- Width bound for sequential concatenation `repairAppend`. -/
theorem repairingWidth_repairAppend {u v : List Bool} (p1 : Repairing u) (p2 : Repairing v) :
    repairingWidth (repairAppend p1 p2) <= max (repairingWidth p1) (1 + repairingWidth p2) := by
  refine repairingWidth_le_of_forall (fun t _ => ?_)
  by_cases ht : t <= p1.pairs.length
  . have htake : (repairAppend p1 p2).pairs.take t = p1.pairs.take t := by
      simp [repairAppend, List.take_append_of_le_length ht]
    have heq : erasedSet (repairAppend p1 p2).pairs t = erasedSet p1.pairs t := by
      simp [erasedSet, htake]
    rw [heq]
    exact le_trans (intervalCount_erasedSet_le p1 t) (le_max_left _ _)
  . have htgt : p1.pairs.length < t := Nat.lt_of_not_ge ht
    have htake : (repairAppend p1 p2).pairs.take t =
        p1.pairs ++ shiftPairs u.length (p2.pairs.take (t - p1.pairs.length)) := by
      simp [repairAppend, List.take_append, List.take_of_length_le (Nat.le_of_lt htgt),
        shiftPairs, List.map_take]
    have heq : erasedSet (repairAppend p1 p2).pairs t =
        Union.union (Finset.range u.length)
          ((erasedSet p2.pairs (t - p1.pairs.length)).image (fun x => x + u.length)) := by
      have hfull := erasedSet_full p1 (le_refl p1.pairs.length)
      rw [erasedSet, htake, List.flatMap_append, flatMap_shiftPairs, List.toFinset_append]
      have h1 : (p1.pairs.flatMap fun pr => [pr.1, pr.2]).toFinset = Finset.range u.length := by
        simpa [erasedSet] using hfull
      rw [h1]
      congr 1
      ext y
      simp only [erasedSet, List.mem_toFinset, List.mem_map, Finset.mem_image]
    rw [heq]
    refine le_trans (intervalCount_range_union_image_add _ _) (le_trans ?_ (le_max_right _ _))
    exact Nat.add_le_add_left (intervalCount_erasedSet_le p2 _) 1

/-- Sequential concatenation width bound: `wordWidth (u ++ v) <= max (wordWidth u) (1 + wordWidth v)`. -/
theorem wordWidth_append {u v : List Bool} (hu : IsDyck u) (hv : IsDyck v) :
    wordWidth (u ++ v) <= max (wordWidth u) (1 + wordWidth v) := by
  cases exists_optimal_repairing hu with | intro p1 hp1 =>
  cases exists_optimal_repairing hv with | intro p2 hp2 =>
  rw [wordWidth_le_iff (isDyck_append hu hv) _]
  refine Exists.intro (repairAppend p1 p2) (le_trans (repairingWidth_repairAppend p1 p2) ?_)
  exact max_le (le_trans hp1 (le_max_left _ _)) (le_trans (Nat.add_le_add_left hp2 1) (le_max_right _ _))

/-- Three-way sequential concatenation keeps `+1` instead of `+2` via left-associated `repairAppend`. -/
theorem wordWidth_append3 {u v w : List Bool} (hu : IsDyck u) (hv : IsDyck v) (hw : IsDyck w) :
    wordWidth (u ++ v ++ w) <= max (wordWidth u) (max (1 + wordWidth v) (1 + wordWidth w)) := by
  cases exists_optimal_repairing hu with | intro p1 hp1 =>
  cases exists_optimal_repairing hv with | intro p2 hp2 =>
  cases exists_optimal_repairing hw with | intro p3 hp3 =>
  let p12 := repairAppend p1 p2
  let p123 := repairAppend p12 p3
  rw [wordWidth_le_iff (isDyck_append (isDyck_append hu hv) hw) _]
  refine Exists.intro p123 (repairingWidth_le_of_forall (fun t _ => ?_))
  by_cases ht : t <= p12.pairs.length
  . have htake : p123.pairs.take t = p12.pairs.take t := by
      simp [p123, repairAppend, List.take_append_of_le_length ht]
    have hle := intervalCount_erasedSet_le p12 t
    simp only [erasedSet, htake]
    refine le_trans (intervalCount_erasedSet_le p12 t) (le_trans (repairingWidth_repairAppend p1 p2) ?_)
    exact max_le (le_trans hp1 (le_max_left _ _))
      (le_trans (Nat.add_le_add_left hp2 1) (le_trans (le_max_left _ _) (le_max_right _ _)))
  . have htgt : p12.pairs.length < t := Nat.lt_of_not_ge ht
    have htake : p123.pairs.take t =
        p12.pairs ++ shiftPairs (u ++ v).length (p3.pairs.take (t - p12.pairs.length)) := by
      simp [p123, repairAppend, List.take_append, List.take_of_length_le (Nat.le_of_lt htgt),
        shiftPairs, List.map_take]
    have heq : erasedSet p123.pairs t =
        Union.union (Finset.range (u ++ v).length)
          ((erasedSet p3.pairs (t - p12.pairs.length)).image (fun x => x + (u ++ v).length)) := by
      have hfull := erasedSet_full p12 (le_refl p12.pairs.length)
      rw [erasedSet, htake, List.flatMap_append, flatMap_shiftPairs, List.toFinset_append]
      have h1 : (p12.pairs.flatMap fun pr => [pr.1, pr.2]).toFinset = Finset.range (u ++ v).length := by
        simpa [erasedSet] using hfull
      rw [h1]
      congr 1
      ext y
      simp only [erasedSet, List.mem_toFinset, List.mem_map, Finset.mem_image]
    rw [heq]
    refine le_trans (intervalCount_range_union_image_add _ _) ?_
    exact le_trans (Nat.add_le_add_left (le_trans (intervalCount_erasedSet_le p3 _) hp3) 1)
      (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Cuts out a Dyck subword `b` first and then erases `u1 ++ u2`. -/
def repairCut {u1 b u2 : List Bool} (pb : Repairing b) (pac : Repairing (u1 ++ u2)) :
    Repairing (u1 ++ b ++ u2) where
  pairs := shiftPairs u1.length pb.pairs ++ liftPairs u1.length b.length pac.pairs
  pairs_valid := by
    intro pr hpr
    rcases List.mem_append.mp hpr with hb | hac
    . cases List.mem_map.mp hb with | intro prb hmb => cases hmb with | intro hprb hpreq =>
      subst hpreq
      have hv := pb.pairs_valid prb hprb
      dsimp only
      refine And.intro (by omega) (And.intro (by simp [List.length_append]; omega) (And.intro ?_ ?_))
      . rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_left (by simp; omega)]
        simpa [Nat.add_sub_cancel_left] using hv.2.2.1
      . rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_left (by simp; omega)]
        simpa [Nat.add_sub_cancel_left] using hv.2.2.2
    . cases List.mem_map.mp hac with | intro prac hmac => cases hmac with | intro hprac hpreq =>
      subst hpreq
      have hv := pac.pairs_valid prac hprac
      dsimp only
      have hget : forall x, x < (u1 ++ u2).length ->
          (u1 ++ b ++ u2)[liftIdx u1.length b.length x]? = (u1 ++ u2)[x]? := by
        intro x hx
        by_cases hxa : x < u1.length
        . have hl : liftIdx u1.length b.length x = x := by simp [liftIdx, hxa]
          rw [hl, List.append_assoc, List.getElem?_append_left hxa, List.getElem?_append_left hxa]
        . have hr : liftIdx u1.length b.length x = x + b.length := by simp [liftIdx, hxa]
          rw [hr, List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          have hsub : x + b.length - u1.length - b.length = x - u1.length := by omega
          rw [hsub]
      have hlt : forall x, x < (u1 ++ u2).length ->
          liftIdx u1.length b.length x < (u1 ++ b ++ u2).length := by
        intro x hx
        simp only [List.length_append] at hx; simp only [List.length_append]
        by_cases hxa : x < u1.length <;> simp [liftIdx, hxa] <;> omega
      refine And.intro (liftIdx_strictMono _ _ hv.1) (And.intro (hlt prac.2 hv.2.1) (And.intro ?_ ?_))
      . rw [hget prac.1 (Nat.lt_trans hv.1 hv.2.1)]; exact hv.2.2.1
      . rw [hget prac.2 hv.2.1]; exact hv.2.2.2
  pairs_nodup := by
    rw [List.flatMap_append, flatMap_shiftPairs, flatMap_liftPairs]
    have hnod1 : ((pb.pairs.flatMap fun pr => [pr.1, pr.2]).map (fun x => x + u1.length)).Nodup :=
      pb.pairs_nodup.map (fun _ _ h => by omega)
    have hnod2 : ((pac.pairs.flatMap fun pr => [pr.1, pr.2]).map (liftIdx u1.length b.length)).Nodup :=
      pac.pairs_nodup.map (liftIdx_injective _ _)
    refine hnod1.append hnod2 ?_
    intro y hy1 hy2
    cases List.mem_map.mp hy1 with | intro xb hxm => cases hxm with | intro hxb hxeq =>
    subst hxeq
    cases List.mem_flatMap.mp hxb with | intro prb hm => cases hm with | intro hprb hxbpr =>
    have hv := pb.pairs_valid prb hprb
    have hxblt : xb < b.length := by
      rcases List.mem_cons.mp hxbpr with rfl | h2
      . exact Nat.lt_trans hv.1 hv.2.1
      . have : xb = prb.2 := by simpa using h2
        rw [this]; exact hv.2.1
    cases List.mem_map.mp hy2 with | intro xac hxm => cases hxm with | intro _ hxacy =>
    by_cases hxa : xac < u1.length
    . simp [liftIdx, hxa] at hxacy; omega
    . simp [liftIdx, hxa] at hxacy; omega
  pairs_cover := by
    intro i hi
    rw [List.flatMap_append, flatMap_shiftPairs, flatMap_liftPairs]
    simp only [List.length_append] at hi
    by_cases hi1 : i < u1.length
    . refine List.mem_append_right _
        (List.mem_map.mpr (Exists.intro i (And.intro (pac.pairs_cover i (by simp [List.length_append]; omega)) ?_)))
      simp [liftIdx, hi1]
    . by_cases hib : i < u1.length + b.length
      . refine List.mem_append_left _ ?_
        exact List.mem_map.mpr
          (Exists.intro (i - u1.length) (And.intro (pb.pairs_cover (i - u1.length) (by omega)) (by omega)))
      . refine List.mem_append_right _ (List.mem_map.mpr (Exists.intro (i - b.length)
          (And.intro (pac.pairs_cover (i - b.length) (by simp [List.length_append]; omega)) ?_)))
        have hlt : Not (i - b.length < u1.length) := by omega
        simp [liftIdx, hlt]; omega

/-- Width bound for subword cutting `repairCut`. -/
theorem repairingWidth_repairCut {u1 b u2 : List Bool} (pb : Repairing b) (pac : Repairing (u1 ++ u2)) :
    repairingWidth (repairCut pb pac) <= max (repairingWidth pb) (1 + repairingWidth pac) := by
  refine repairingWidth_le_of_forall (fun t _ => ?_)
  by_cases ht : t <= pb.pairs.length
  . have htake : (repairCut pb pac).pairs.take t = shiftPairs u1.length (pb.pairs.take t) := by
      dsimp only [repairCut]
      rw [List.take_append_of_le_length (by simp [shiftPairs]; exact ht)]
      simp [shiftPairs, List.map_take]
    have heq : erasedSet (repairCut pb pac).pairs t = (erasedSet pb.pairs t).image (fun x => x + u1.length) := by
      ext y
      simp only [erasedSet, htake, flatMap_shiftPairs, List.mem_toFinset, List.mem_map, Finset.mem_image]
    rw [heq, intervalCount_image_add]
    exact le_trans (intervalCount_erasedSet_le pb t) (le_max_left _ _)
  . have htgt : pb.pairs.length < t := Nat.lt_of_not_ge ht
    have htake : (repairCut pb pac).pairs.take t =
        shiftPairs u1.length pb.pairs ++ liftPairs u1.length b.length (pac.pairs.take (t - pb.pairs.length)) := by
      dsimp only [repairCut]
      rw [List.take_append, List.take_of_length_le (by simp [shiftPairs]; exact Nat.le_of_lt htgt)]
      simp only [shiftPairs, liftPairs, List.length_map, List.map_take]
    have heq : erasedSet (repairCut pb pac).pairs t =
        Union.union ((Finset.range b.length).image (fun x => x + u1.length))
          ((erasedSet pac.pairs (t - pb.pairs.length)).image (liftIdx u1.length b.length)) := by
      have hfull : (pb.pairs.flatMap fun pr => [pr.1, pr.2]).toFinset = Finset.range b.length := by
        simpa [erasedSet] using erasedSet_full pb (le_refl pb.pairs.length)
      rw [erasedSet, htake, List.flatMap_append, flatMap_shiftPairs, flatMap_liftPairs, List.toFinset_append]
      congr 1
      . ext y
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_range]
        constructor
        . intro hh; cases hh with | intro x hxm => cases hxm with | intro hx hxeq =>
          subst hxeq
          refine Exists.intro x (And.intro ?_ rfl)
          rw [<- Finset.mem_range, <- hfull, List.mem_toFinset]
          exact hx
        . intro hh; cases hh with | intro x hxm => cases hxm with | intro hx hxeq =>
          subst hxeq
          refine Exists.intro x (And.intro ?_ rfl)
          rw [<- Finset.mem_range, <- hfull, List.mem_toFinset] at hx
          exact hx
      . ext y
        simp only [erasedSet, List.mem_toFinset, List.mem_map, Finset.mem_image]
    rw [heq]
    refine le_trans (intervalCount_cut_union_le _ _ _) (le_trans ?_ (le_max_right _ _))
    exact Nat.add_le_add_left (intervalCount_erasedSet_le pac _) 1

/-- Subword cut bound: `wordWidth (u1 ++ b ++ u2) <= max (wordWidth b) (1 + wordWidth (u1 ++ u2))`. -/
theorem wordWidth_cut {u1 b u2 : List Bool} (hb : IsDyck b) (hac : IsDyck (u1 ++ u2))
    (hall : IsDyck (u1 ++ b ++ u2)) :
    wordWidth (u1 ++ b ++ u2) <= max (wordWidth b) (1 + wordWidth (u1 ++ u2)) := by
  cases exists_optimal_repairing hb with | intro pb hpb =>
  cases exists_optimal_repairing hac with | intro pac hpac =>
  rw [wordWidth_le_iff hall _]
  refine Exists.intro (repairCut pb pac) (le_trans (repairingWidth_repairCut pb pac) ?_)
  exact max_le (le_trans hpb (le_max_left _ _)) (le_trans (Nat.add_le_add_left hpac 1) (le_max_right _ _))

private theorem dyck_prime_list_aux (n : Nat) :
    forall {w : List Bool}, IsDyck w -> w.length = n ->
      Exists (fun ps : List (List Bool) =>
        (forall p, Membership.mem ps p -> IsDyck p /\ Exists (fun v => IsDyck v /\ p = true :: v ++ [false])) /\
          ps.flatten = w) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw hn
    cases w with
    | nil => exact Exists.intro [] (And.intro (fun _ h => by simp at h) rfl)
    | cons _ _ =>
      cases isDyck_prime_decomp hw (by simp) with
      | intro u1 hm => cases hm with | intro u2 hm =>
        cases hm with | intro heq hm => cases hm with | intro hu1 hu2 =>
      have hlen : (true :: u1 ++ false :: u2).length = u1.length + u2.length + 2 := by
        simp [List.length_append]; omega
      rw [<- heq, hn] at hlen
      cases ih u2.length (by omega) hu2 rfl with
      | intro ps2 hm => cases hm with | intro hps2 hflat2 =>
      let p1 := true :: u1 ++ [false]
      refine Exists.intro (p1 :: ps2) (And.intro ?_ ?_)
      . intro p hp
        rcases List.mem_cons.mp hp with rfl | hp2
        . exact And.intro (isDyck_wrap hu1) (Exists.intro u1 (And.intro hu1 rfl))
        . exact hps2 p hp2
      . simp only [List.flatten_cons, hflat2, p1, heq]
        simp [List.cons_append, List.append_assoc]

private theorem flatten_append_middle {alpha : Type} (l1 l2 : List (List alpha)) (x : List alpha) :
    (l1 ++ x :: l2).flatten = l1.flatten ++ x ++ l2.flatten := by
  simp [List.flatten_append, List.flatten_cons, List.append_assoc]

private theorem list_balanced_split (ps : List (List Bool)) (M accLen : Nat)
    (hacc : accLen <= M) (hsum : M < accLen + ps.flatten.length)
    (hall : forall p, Membership.mem ps p -> p.length <= M) :
    Exists (fun ps1 => Exists (fun p => Exists (fun ps2 =>
      ps = ps1 ++ p :: ps2 /\ ps1.flatten.length + accLen <= M /\ p.length <= M /\
        ps2.flatten.length < accLen + ps.flatten.length - M))) := by
  induction ps generalizing accLen with
  | nil => simp at hsum; omega
  | cons hd tl ih =>
    by_cases hgt : M < accLen + hd.length
    . refine Exists.intro [] (Exists.intro hd (Exists.intro tl
        (And.intro rfl (And.intro ?_ (And.intro (hall hd List.mem_cons_self) ?_)))))
      . simpa using hacc
      . simp only [List.flatten_cons, List.length_append]
        omega
    . have hle : accLen + hd.length <= M := Nat.le_of_not_lt hgt
      have hsum' : M < (accLen + hd.length) + tl.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hsum
        omega
      cases ih (accLen + hd.length) hle hsum' (fun q hq => hall q (List.mem_cons_of_mem hd hq)) with
      | intro ps1 hm => cases hm with | intro p hm => cases hm with | intro ps2 hm =>
        cases hm with | intro hEq hm => cases hm with | intro h1 hm => cases hm with | intro hp h2 =>
      refine Exists.intro (hd :: ps1)
        (Exists.intro p (Exists.intro ps2 (And.intro ?_ (And.intro ?_ (And.intro hp ?_)))))
      . simp [hEq]
      . simp only [List.flatten_cons, List.length_append]; omega
      . have hfl : (hd :: tl).flatten.length = hd.length + tl.flatten.length := by
          simp [List.flatten_cons, List.length_append]
        rw [hfl]; omega

private theorem list_split_heavy (ps : List (List Bool)) (M : Nat)
    (hex : Exists (fun p => Membership.mem ps p /\ M < p.length)) :
    Exists (fun ps1 => Exists (fun p => Exists (fun ps2 =>
      ps = ps1 ++ p :: ps2 /\ M < p.length))) := by
  induction ps with
  | nil => cases hex with | intro _ hm => cases hm with | intro h _ => simp at h
  | cons hd tl ih =>
    by_cases hhd : M < hd.length
    . exact Exists.intro [] (Exists.intro hd (Exists.intro tl (And.intro rfl hhd)))
    . cases hex with | intro p hm => cases hm with | intro hp hgt =>
      rcases List.mem_cons.mp hp with rfl | htl
      . exact False.elim (hhd hgt)
      . cases ih (Exists.intro p (And.intro htl hgt)) with
        | intro ps1 hm => cases hm with | intro q hm => cases hm with | intro ps2 hm =>
          cases hm with | intro hEq hq =>
        exact Exists.intro (hd :: ps1) (Exists.intro q (Exists.intro ps2 (And.intro (by simp [hEq]) hq)))

private theorem isDyck_of_flatten {ps : List (List Bool)} (hall : forall p, Membership.mem ps p -> IsDyck p) :
    IsDyck ps.flatten := by
  induction ps with
  | nil => exact isDyck_nil
  | cons p ps ih =>
    simp only [List.flatten_cons]
    exact isDyck_append (hall p List.mem_cons_self)
      (ih (fun q hq => hall q (List.mem_cons_of_mem p hq)))

private theorem wordWidth_le_log2_aux (n : Nat) :
    forall {w : List Bool}, IsDyck w -> w.length = n -> wordWidth w <= Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw hn
    by_cases hwNil : w = []
    . subst hwNil; subst hn; simp [wordWidth_nil]
    . have hn2 : 2 <= n := by
        cases isDyck_even_length hw with | intro k hk =>
        cases k with
        | zero =>
          have h0 : w.length = 0 := by omega
          exact False.elim (hwNil (List.eq_nil_of_length_eq_zero h0))
        | succ m => rw [<- hn]; omega
      have hlog1 : 1 <= Nat.log 2 n := Nat.log_pos (by omega) (by omega)
      have hhalfLog : 1 + Nat.log 2 (n / 2) <= Nat.log 2 n := by
        have hp : 2 ^ Nat.log 2 (n / 2) <= n / 2 := Nat.pow_log_le_self 2 (by omega)
        have hp1 : 2 ^ (Nat.log 2 (n / 2) + 1) <= n := by
          rw [Nat.pow_succ]; omega
        refine Nat.le_of_not_lt (fun hgt => ?_)
        have hpow := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
        have hpow2 : 2 ^ (Nat.log 2 n + 1) <= 2 ^ (Nat.log 2 (n / 2) + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      cases dyck_prime_list_aux n hw hn with | intro ps hm => cases hm with | intro hps hflat =>
      have hdyck_all : forall p, Membership.mem ps p -> IsDyck p := fun p hp => (hps p hp).1
      have hps_cases : ps = [] \/ Exists (fun p0 => ps = [p0]) \/
          Exists (fun p0 => Exists (fun p1 => Exists (fun pr => ps = p0 :: p1 :: pr))) := by
        cases ps with
        | nil => exact Or.inl rfl
        | cons p0 ps' =>
          cases ps' with
          | nil => exact Or.inr (Or.inl (Exists.intro p0 rfl))
          | cons p1 pr => exact Or.inr (Or.inr (Exists.intro p0 (Exists.intro p1 (Exists.intro pr rfl))))
      rcases hps_cases with rfl | h1 | h2
      . simp at hflat; exact False.elim (hwNil hflat)
      . cases h1 with | intro p0 hpeq =>
        subst hpeq
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hflat
        cases (hps p0 List.mem_cons_self).2 with | intro v hm => cases hm with | intro hv hp0 =>
        have hlen : p0.length = v.length + 2 := by rw [hp0]; simp [List.length_append]
        have hvn : v.length < n := by rw [<- hn, <- hflat, hlen]; omega
        have hih := ih v.length hvn hv rfl
        have hmono : Nat.log 2 v.length <= Nat.log 2 n := Nat.log_mono_right (by omega)
        rw [<- hflat, hp0]
        exact le_trans (wordWidth_wrap_prime hv) (max_le hlog1 (le_trans hih hmono))
      . cases h2 with | intro p0 hm => cases hm with | intro p1 hm => cases hm with | intro ps_rest hps_eq =>
        have hps_len : ps.flatten.length = n := by rw [hflat, hn]
        by_cases hex : Exists (fun p => Membership.mem ps p /\ n / 2 < p.length)
        . cases list_split_heavy ps (n / 2) hex with
          | intro ps1 hm => cases hm with | intro p hm => cases hm with | intro ps2 hm =>
            cases hm with | intro hEq hpgt =>
          have hA : IsDyck ps1.flatten := isDyck_of_flatten (fun q hq => hdyck_all q (by rw [hEq]; simp [hq]))
          have hpD : IsDyck p := hdyck_all p (by rw [hEq]; simp)
          have hC : IsDyck ps2.flatten := isDyck_of_flatten (fun q hq => hdyck_all q (by rw [hEq]; simp [hq]))
          have hAC : IsDyck (ps1.flatten ++ ps2.flatten) := isDyck_append hA hC
          have hsplit : w = ps1.flatten ++ p ++ ps2.flatten := by
            rw [<- hflat, hEq, flatten_append_middle]
          have hsum : ps1.flatten.length + p.length + ps2.flatten.length = n := by
            rw [<- hn, hsplit]; simp [List.length_append]; omega
          have hplen_lt : p.length < n := by
            have hlen2 : forall q, Membership.mem ps q -> 2 <= q.length := by
              intro q hq
              cases (hps q hq).2 with | intro v hm => cases hm with | intro _ hqv =>
              rw [hqv]; simp [List.length_append]
            cases ps1 with
            | nil =>
              cases ps2 with
              | nil =>
                have := congrArg List.length hEq; rw [hps_eq] at this; simp at this
              | cons q1 _ =>
                have h2 := hlen2 q1 (by rw [hEq]; simp)
                simp only [List.flatten_cons, List.length_append] at hsum; omega
            | cons q0 _ =>
              have h2 := hlen2 q0 (by rw [hEq]; simp)
              simp only [List.flatten_cons, List.length_append] at hsum; omega
          have hAClen : (ps1.flatten ++ ps2.flatten).length <= n / 2 := by
            simp only [List.length_append]; omega
          have hcut := wordWidth_cut hpD hAC (by rw [<- hsplit]; exact hw)
          have hihp := ih p.length hplen_lt hpD rfl
          have hihAC := ih (ps1.flatten ++ ps2.flatten).length (by omega) hAC rfl
          rw [hsplit]
          refine le_trans hcut (max_le (le_trans hihp (Nat.log_mono_right (by omega))) ?_)
          exact le_trans (Nat.add_le_add_left (le_trans hihAC (Nat.log_mono_right hAClen)) 1) hhalfLog
        . have hall_le : forall p, Membership.mem ps p -> p.length <= n / 2 := fun p hp =>
            Nat.le_of_not_lt (fun hgt => hex (Exists.intro p (And.intro hp hgt)))
          cases list_balanced_split ps (n / 2) 0 (Nat.zero_le _) (by rw [hps_len]; omega) hall_le with
          | intro ps1 hm => cases hm with | intro p hm => cases hm with | intro ps2 hm =>
            cases hm with | intro hEq hm => cases hm with | intro h1len hm =>
              cases hm with | intro hplen h2len =>
          have hA : IsDyck ps1.flatten := isDyck_of_flatten (fun q hq => hdyck_all q (by rw [hEq]; simp [hq]))
          have hpD : IsDyck p := hdyck_all p (by rw [hEq]; simp)
          have hC : IsDyck ps2.flatten := isDyck_of_flatten (fun q hq => hdyck_all q (by rw [hEq]; simp [hq]))
          have hsplit : w = ps1.flatten ++ p ++ ps2.flatten := by
            rw [<- hflat, hEq, flatten_append_middle]
          have h1lt : ps1.flatten.length < n := by omega
          have hplt : p.length < n := by omega
          have h2lt : ps2.flatten.length < n := by
            rw [hps_len] at h2len; omega
          have h1log : Nat.log 2 ps1.flatten.length <= Nat.log 2 n := Nat.log_mono_right (by omega)
          have hplog : Nat.log 2 p.length <= Nat.log 2 (n / 2) := Nat.log_mono_right hplen
          have h2log : Nat.log 2 ps2.flatten.length <= Nat.log 2 (n / 2) := by
            rw [hps_len] at h2len
            exact Nat.log_mono_right (by omega)
          rw [hsplit]
          refine le_trans (wordWidth_append3 hA hpD hC) ?_
          exact max_le (le_trans (ih _ h1lt hA rfl) h1log)
            (max_le (le_trans (Nat.add_le_add_left (le_trans (ih _ hplt hpD rfl) hplog) 1) hhalfLog)
              (le_trans (Nat.add_le_add_left (le_trans (ih _ h2lt hC rfl) h2log) 1) hhalfLog))

/-- Tight logarithmic upper bound on Dyck re-pairing width (`Theorem 1` sharpened):
every Dyck word `w` has `wordWidth w <= Nat.log 2 w.length`. -/
theorem wordWidth_le_log2 {w : List Bool} (hw : IsDyck w) :
    wordWidth w <= Nat.log 2 w.length :=
  wordWidth_le_log2_aux w.length hw rfl

/-- `Theorem 1` (`log-upbnd` of Chistikov & Vyalyi 2020): every Dyck word `w` has
`wordWidth w <= 3 * Nat.log 2 w.length`. -/
theorem thm1_log_upper_bound {w : List Bool} (hw : IsDyck w) :
    wordWidth w <= 3 * Nat.log 2 w.length := by
  have h := wordWidth_le_log2 hw
  omega

private theorem range_map_signWeight (w : List Bool) (i : Nat) (hi : i <= w.length) :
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
      have hsub : (List.range k).map (Function.comp (fun j => signWeight ((b :: w)[j]?.getD false)) Nat.succ) =
          (List.range k).map (fun j => signWeight (w[j]?.getD false)) := by
        apply List.map_congr_left
        intro j _; simp
      rw [hsub, ih k (by simp at hi; omega)]
      simp

private theorem range_map_posWeight_sum (w : List Bool) (i : Nat) (hi : i <= w.length) :
    ((List.range w.length).map (fun j => if j < i then signWeight (w[j]?.getD false) else 0)).sum =
      wordDelta (w.take i) := by
  have hsplit : List.range w.length = List.range i ++ (List.range (w.length - i)).map (fun x => i + x) := by
    have heq : w.length = i + (w.length - i) := by omega
    conv_lhs => rw [heq, List.range_add]
  rw [hsplit, List.map_append, List.sum_append]
  have h1 : (List.range i).map (fun j => if j < i then signWeight (w[j]?.getD false) else 0) =
      (List.range i).map (fun j => signWeight (w[j]?.getD false)) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp [hj]
  have hzero : ((List.range (w.length - i)).map (fun x => i + x) |>.map
      (fun j => if j < i then signWeight (w[j]?.getD false) else 0)).sum = 0 := by
    have h0 : ((List.range (w.length - i)).map (fun x => i + x)).map
        (fun j => if j < i then signWeight (w[j]?.getD false) else 0) =
        List.replicate (w.length - i) 0 := by
      apply List.ext_getElem
      . simp
      . intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        have : Not (i + k < i) := by omega
        simp [this]
    rw [h0]
    clear h0 h1 hsplit hi
    induction (w.length - i) with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, ih]
  rw [h1, hzero, add_zero, range_map_signWeight w i hi]

private theorem flatMap_pairs_posWeight_sum (w : List Bool) (i : Nat) (ps : List (Prod Nat Nat))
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
    cases hv with | intro h12 hm => cases hm with | intro h2w hm => cases hm with | intro hw1 hw2 =>
    simp [hw1, hw2, signWeight]
    by_cases h1 : pr.1 < i <;> by_cases h2 : pr.2 < i <;> simp [h1, h2] <;> omega

/-- `Claim 22` (separator pair count): in any valid re-pairing `p : Repairing w` and any
boundary `i <= w.length`, the number of pairs `(l, r)` in `p.pairs` crossing `i` (`l < i <= r`)
equals the prefix height `height w i`. -/
theorem repairing_crossings_eq_height {w : List Bool} (p : Repairing w) {i : Nat}
    (hi : i <= w.length) :
    (p.pairs.countP fun pr => decide (pr.1 < i /\ i <= pr.2)) = height w i := by
  let flat := p.pairs.flatMap fun pr => [pr.1, pr.2]
  let f : Nat -> Int := fun j => if j < i then signWeight (w[j]?.getD false) else 0
  have hperm : List.Perm flat (List.range w.length) := by
    rw [List.perm_ext_iff_of_nodup p.pairs_nodup List.nodup_range]
    intro x
    simp only [List.mem_range]
    constructor
    . intro hx
      cases List.mem_flatMap.mp hx with | intro pr hm => cases hm with | intro hpr hxpr =>
      have hv := p.pairs_valid pr hpr
      rcases List.mem_cons.mp hxpr with rfl | h2
      . exact Nat.lt_trans hv.1 hv.2.1
      . have : x = pr.2 := by simpa using h2
        rw [this]; exact hv.2.1
    . intro hx; exact p.pairs_cover x hx
  have hsum : (flat.map f).sum = ((List.range w.length).map f).sum :=
    (hperm.map f).sum_eq
  rw [range_map_posWeight_sum w i hi, flatMap_pairs_posWeight_sum w i p.pairs p.pairs_valid] at hsum
  simp only [height, <- hsum, Int.toNat_natCast]

