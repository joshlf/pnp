/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LomazovaBJ22PetriBisimCore
import PNP.Huet80AbstractRewritingCore

/-!
# Finite LTS, Homomorphisms, Bounded Petri Nets, and Saturated Regions

This module formalizes Section 2 of Uli Schlachter and Harro Wimmel,
*"$k$-Bounded Petri Net Synthesis from Modal Transition Systems"* (*CONCUR 2017*,
LIPIcs Vol. 85, Article No. 6, pp. 6:1-6:15, `doi:10.4230/LIPIcs.CONCUR.2017.6`):

1. **Finite Labelled Transition Systems and Homomorphisms (`Def. 1`, `Lem. 2-3`):**
   - `FinLTS`, word reachability `PathReach` and `RedStar` equivalence via
     `PNP.Huet80AbstractRewritingCore`, language `Language`, deterministic and
     totally reachable predicates, homomorphism preorder `LTSLeq`, and isomorphism `LTSIso`.
   - Uniqueness of homomorphisms from totally reachable to deterministic LTS (`lem2_ltsHom_unique`)
     and antisymmetry up to isomorphism (`lem3_lts_antisymm_iso`).
2. **Unlabelled Petri Nets, `LomazovaBJ22` Bridge, and Reachability Graphs (`Def. 4`, `Lem. 5-6`):**
   - `Net` with embedding `Net.toLomazova` into `PNP.LomazovaBJ22.PetriNet`, enabledness,
     firing steps, `k`-boundedness, pure nets, and solvability.
   - Canonical reachability-graph specification `IsReachGraph`, computable BFS builder `rgOfNet`,
     properties `lem5_rg_properties`, and finiteness of `k`-bounded reachability graphs up to
     isomorphism (`lem6_finite_kBounded_rgs`).
3. **$k$-Bounded Regions and Saturated Net `SN_k(A)` (`Def. 7, 9`, `Lem. 8, 10`, `Thm. 11`):**
   - `IsRegion`, active-alphabet guard `IsActiveAct` (blocking absent actions with arc weight
     `k + 1` in `SN_k`), pruned backtracking enumerator `allRegions`, pullback `lem8_region_pullback`,
     complement invariant and `k`-boundedness `lem10_sn_kBounded` (handling self-loop cancellation),
     and universal minimal over-approximation `thm11_sn_universal_overapprox` (requiring total
     reachability of `A`).
   - Explicit 1-place blocking net `trivialBlockingNet` for the edgeless 1-state LTS `trivialLTS`.
-/

set_option autoImplicit false

namespace PNP.SchlachterW17

open PNP.Huet80AbstractRewritingCore
open PNP.LomazovaBJ22

/-! ## Section 1: Finite List, Arithmetic, and Function Enumeration Helpers -/

/-- `List.Nodup` preservation under an injective map `f`. -/
theorem nodup_map_inj {alpha beta : Type} {f : alpha -> beta} {xs : List alpha}
    (hinj : forall x y, f x = f y -> x = y) (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x _ ih =>
      cases hn with
      | cons hnot hxs =>
          refine List.nodup_cons.mpr (And.intro ?_ (ih hxs))
          intro hmem
          cases List.mem_map.mp hmem with
          | intro y hy =>
              have hxy : y = x := hinj y x hy.2
              subst hxy; exact hnot y hy.1 rfl

/-- Indexing into a `Nodup` list is injective. -/
theorem list_get_inj_of_nodup {alpha : Type} {xs : List alpha} (hn : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (heq : xs[i]'hi = xs[j]'hj) : i = j := by
  induction xs generalizing i j with
  | nil => cases Nat.not_lt_zero i hi
  | cons y ys ih =>
      cases hn with
      | cons hy hys =>
          cases i with
          | zero =>
              cases j with
              | zero => rfl
              | succ j' =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                  have hmem : Membership.mem ys (ys[j']'(Nat.lt_of_succ_lt_succ hj)) := List.getElem_mem _
                  rw [<- heq] at hmem; exact False.elim (hy y hmem rfl)
          | succ i' =>
              cases j with
              | zero =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                  have hmem : Membership.mem ys (ys[i']'(Nat.lt_of_succ_lt_succ hi)) := List.getElem_mem _
                  rw [heq] at hmem; exact False.elim (hy y hmem rfl)
              | succ j' =>
                  simp only [List.getElem_cons_succ] at heq
                  exact congrArg Nat.succ (ih hys _ _ heq)

/-- If `l1` has no duplicates and `l1 <= l2`, then `l1.length <= l2.length`. -/
theorem nodup_length_le_of_subset {alpha : Type} [DecidableEq alpha]
    (l1 l2 : List alpha) (hn : l1.Nodup) (hsub : forall x, Membership.mem l1 x -> Membership.mem l2 x) :
    l1.length <= l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      cases hn with
      | cons hnot hxs =>
          have hx2 : Membership.mem l2 x := hsub x List.mem_cons_self
          have hsub' : forall y, Membership.mem xs y -> Membership.mem (l2.erase x) y := by
            intro y hy
            exact (List.mem_erase_of_ne (fun heq => hnot y hy heq.symm)).mpr
              (hsub y (List.mem_cons_of_mem x hy))
          have hlen := ih (l2.erase x) hxs hsub'
          rw [List.length_erase_of_mem hx2] at hlen
          exact Nat.le_trans (Nat.succ_le_succ hlen)
            (Nat.le_of_eq (Nat.sub_add_cancel (List.length_pos_of_mem hx2)))

/-- Bijection between `Fin n` and `Fin m` implies `n = m`. -/
theorem fin_bijection_eq_card {n m : Nat} (f : Fin n -> Fin m) (g : Fin m -> Fin n)
    (hgf : forall x, g (f x) = x) (hfg : forall y, f (g y) = y) : n = m := by
  have h1 : n <= m := by
    have hmap : ((List.finRange n).map f).Nodup := nodup_map_inj
      (fun x1 x2 h => by have h' := congrArg g h; rw [hgf x1, hgf x2] at h'; exact h') (List.nodup_finRange n)
    simpa [List.length_map, List.length_finRange] using
      nodup_length_le_of_subset _ (List.finRange m) hmap (fun y _ => List.mem_finRange y)
  have h2 : m <= n := by
    have hmap : ((List.finRange m).map g).Nodup := nodup_map_inj
      (fun y1 y2 h => by have h' := congrArg f h; rw [hfg y1, hfg y2] at h'; exact h') (List.nodup_finRange m)
    simpa [List.length_map, List.length_finRange] using
      nodup_length_le_of_subset _ (List.finRange n) hmap (fun x _ => List.mem_finRange x)
  exact Nat.le_antisymm h1 h2

/-- Computable `DecidableEq` for functions out of `Fin n`. -/
instance instDecidableEqFinFun (n : Nat) {beta : Type} [DecidableEq beta] : DecidableEq (Fin n -> beta) := fun f g =>
  match decForallFin n (fun i => f i = g i) (fun _ => inferInstance) with
  | isTrue h => isTrue (funext h) | isFalse hn => isFalse (fun heq => hn (fun i => congrFun heq i))

/-- Computable universal quantification over functions `Fin n -> Fin m`. -/
def decForallFinFun : (n m : Nat) -> (P : (Fin n -> Fin m) -> Prop) ->
    ((f : Fin n -> Fin m) -> Decidable (P f)) -> Decidable (forall f : Fin n -> Fin m, P f)
  | 0, _, P, dec => match dec Fin.elim0 with
      | isTrue h0 => isTrue (fun f => by rw [show f = Fin.elim0 from funext (fun i => Fin.elim0 i)]; exact h0)
      | isFalse hn => isFalse (fun hall => hn (hall Fin.elim0))
  | n + 1, m, P, dec =>
      match decForallFin m _
          (fun v => decForallFinFun n m (fun g => P (Fin.cases v g)) (fun g => dec (Fin.cases v g))) with
      | isTrue hall => isTrue (fun f => by
          have heq : f = Fin.cases (f 0) (fun i => f i.succ) := funext fun i => by cases i using Fin.cases <;> rfl
          rw [heq]; exact hall (f 0) (fun i => f i.succ))
      | isFalse hnot => isFalse (fun hall => hnot (fun v g => hall (Fin.cases v g)))

/-- Computable existential quantification over functions `Fin n -> Fin m`. -/
def decExistsFinFun : (n m : Nat) -> (P : (Fin n -> Fin m) -> Prop) ->
    ((f : Fin n -> Fin m) -> Decidable (P f)) -> Decidable (Exists fun f : Fin n -> Fin m => P f)
  | 0, _, P, dec => match dec Fin.elim0 with
      | isTrue h0 => isTrue (Exists.intro Fin.elim0 h0)
      | isFalse hn => isFalse (fun h => by
          cases h with | intro f hf => rw [show f = Fin.elim0 from funext (fun i => Fin.elim0 i)] at hf; exact hn hf)
  | n + 1, m, P, dec =>
      match decExistsFin m _
          (fun v => decExistsFinFun n m (fun g => P (Fin.cases v g)) (fun g => dec (Fin.cases v g))) with
      | isTrue hex => isTrue (by
          cases hex with | intro v hv => cases hv with | intro g hg => exact Exists.intro (Fin.cases v g) hg)
      | isFalse hnot => isFalse (fun h => by
          cases h with | intro f hf =>
            have heq : f = Fin.cases (f 0) (fun i => f i.succ) := funext fun i => by cases i using Fin.cases <;> rfl
            rw [heq] at hf; exact hnot (Exists.intro (f 0) (Exists.intro (fun i => f i.succ) hf)))

/-- Fold-left invariant preservation. -/
theorem foldl_inv_preserve {alpha beta : Type} (P : alpha -> Prop)
    (f : alpha -> beta -> alpha) (hstep : forall acc b, P acc -> P (f acc b))
    (bs : List beta) (acc : alpha) (h0 : P acc) : P (bs.foldl f acc) := by
  induction bs generalizing acc with | nil => exact h0 | cons b _ ih => exact ih (f acc b) (hstep acc b h0)

/-- Fold-left membership iff over `List.any`. -/
theorem list_any_eq_true_iff {alpha : Type} (p : alpha -> Bool) (xs : List alpha) :
    xs.any p = true <-> Exists fun x : alpha => Membership.mem xs x /\ p x = true := by
  induction xs with
  | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h with | intro _ hx => cases hx.1)
  | cons y _ ih =>
      simp only [List.any_cons, Bool.or_eq_true]; constructor
      . intro h; cases h with
        | inl hy => exact Exists.intro y (And.intro List.mem_cons_self hy)
        | inr hys => cases ih.mp hys with
          | intro z hz => exact Exists.intro z (And.intro (List.mem_cons_of_mem y hz.1) hz.2)
      . intro h; cases h with | intro z hz =>
          cases List.mem_cons.mp hz.1 with
          | inl hzy => subst hzy; exact Or.inl hz.2
          | inr hzys => exact Or.inr (ih.mpr (Exists.intro z (And.intro hzys hz.2)))

/-- `List.find?` returning `some x` implies `x in xs` and `p x = true`. -/
theorem list_find?_some_mem_pred {alpha : Type} {p : alpha -> Bool} {xs : List alpha} {x : alpha}
    (h : xs.find? p = some x) : Membership.mem xs x /\ p x = true := by
  induction xs with
  | nil => simp at h
  | cons y _ ih =>
      simp only [List.find?_cons] at h
      cases hp : p y with
      | true => simp only [hp] at h; cases h; exact And.intro List.mem_cons_self hp
      | false => simp only [hp] at h; cases ih h with | intro hm hpx => exact And.intro (List.mem_cons_of_mem y hm) hpx

/-- Filter length strict monotonicity when `p <= q` and some `x in xs` satisfies `!p x && q x`. -/
theorem list_filter_length_le_and_lt {alpha : Type} (p q : alpha -> Bool) (xs : List alpha)
    (hle : forall x, Membership.mem xs x -> p x = true -> q x = true) :
    (xs.filter p).length <= (xs.filter q).length /\
    ((Exists fun x => Membership.mem xs x /\ p x = false /\ q x = true) ->
      (xs.filter p).length < (xs.filter q).length) := by
  induction xs with
  | nil => exact And.intro (Nat.le_refl 0) (fun hex => by cases hex with | intro _ hx => cases hx.1)
  | cons y ys ih =>
      have ih' := ih (fun x hx => hle x (List.mem_cons_of_mem y hx))
      have hy_imp : p y = true -> q y = true := hle y List.mem_cons_self
      simp only [List.filter_cons]
      cases hpy : p y <;> cases hqy : q y
      case false.false =>
          simp only [Bool.false_eq_true, ite_false]
          refine And.intro ih'.1 (fun hex => ih'.2 (by
            cases hex with | intro x hx =>
              cases List.mem_cons.mp hx.1 with
              | inl hxy => subst hxy; rw [hqy] at hx; cases hx.2.2
              | inr hxs => exact Exists.intro x (And.intro hxs hx.2)))
      case false.true =>
          simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]
          exact And.intro (Nat.le_trans ih'.1 (Nat.le_succ _)) (fun _ => Nat.lt_succ_of_le ih'.1)
      case true.false => have hbad := hy_imp hpy; rw [hqy] at hbad; cases hbad
      case true.true =>
          simp only [ite_true, List.length_cons]
          refine And.intro (Nat.succ_le_succ ih'.1) (fun hex => Nat.succ_lt_succ (ih'.2 (by
            cases hex with | intro x hx =>
              cases List.mem_cons.mp hx.1 with
              | inl hxy => subst hxy; rw [hpy] at hx; cases hx.2.1
              | inr hxs => exact Exists.intro x (And.intro hxs hx.2))))

/-- `Int` arithmetic identity for `(k - b) - (k - a) = -(b - a)` when `a, b <= k`. -/
theorem int_complement_diff {a b k : Nat} (ha : a <= k) (hb : b <= k) :
    ((k - b : Nat) : Int) - ((k - a : Nat) : Int) = -(((b : Int) - (a : Int))) := by
  rw [Int.ofNat_sub hb, Int.ofNat_sub ha]; simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  rw [Int.add_comm (-(b : Int)) (a : Int), Int.add_assoc (k : Int) (-(b : Int)),
    Int.add_comm (-(b : Int)) (-(k : Int) + (a : Int)), Int.add_assoc (-(k : Int)) (a : Int) (-(b : Int)),
    <- Int.add_assoc (k : Int) (-(k : Int)), Int.add_right_neg, Int.zero_add]

/-- Conservation under firing when `m1 + m2 = k` and `d1 + d2 = 0`. -/
theorem nat_complement_fire_sum {m1 m2 pre1 pre2 post1 post2 k : Nat}
    (hsum : m1 + m2 = k) (hp1 : pre1 <= m1) (hp2 : pre2 <= m2)
    (hdelta : ((post1 : Int) - (pre1 : Int)) + ((post2 : Int) - (pre2 : Int)) = 0) :
    (m1 - pre1 + post1) + (m2 - pre2 + post2) = k := by
  have hcast : (((m1 - pre1 + post1) + (m2 - pre2 + post2) : Nat) : Int) = (k : Int) := by
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.ofNat_sub hp1, Int.ofNat_sub hp2]
    have hm : ((m1 : Int) + (m2 : Int)) = (k : Int) := by rw [<- Int.natCast_add, hsum]
    have hrearr : ((m1 : Int) - (pre1 : Int) + (post1 : Int)) + ((m2 : Int) - (pre2 : Int) + (post2 : Int)) =
        ((m1 : Int) + (m2 : Int)) + (((post1 : Int) - (pre1 : Int)) + ((post2 : Int) - (pre2 : Int))) := by
      simp only [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_comm, Int.add_comm]
    rw [hrearr, hm, hdelta, Int.add_zero]
  exact Int.ofNat.inj hcast

/-- Cancellation identity `(a - b) + Int.toNat (d + b) = k` when `a + d = k`. -/
theorem nat_sub_add_int_add {a b k : Nat} {d : Int} (hba : b <= a)
    (hdb0 : (0 : Int) <= d + (b : Int)) (hdab : (a : Int) + d = (k : Int)) :
    a - b + Int.toNat (d + (b : Int)) = k := by
  have h1 : ((a - b + Int.toNat (d + (b : Int)) : Nat) : Int) = (k : Int) := by
    rw [Int.natCast_add, Int.ofNat_sub hba, Int.toNat_of_nonneg hdb0, <- hdab, Int.sub_eq_add_neg,
      Int.add_assoc (a : Int) (-(b : Int)) (d + (b : Int)), Int.add_comm (-(b : Int)) (d + (b : Int)),
      Int.add_assoc d (b : Int) (-(b : Int)), Int.add_right_neg, Int.add_zero]
  exact Int.ofNat.inj h1

/-- `List.findSome?` returning `some y` witnesses `x in xs` with `f x = some y`. -/
theorem list_findSome?_some_mem {alpha beta : Type} {f : alpha -> Option beta}
    {xs : List alpha} {y : beta} (h : xs.findSome? f = some y) :
    Exists fun x : alpha => Membership.mem xs x /\ f x = some y := by
  induction xs with
  | nil => simp at h
  | cons a _ ih =>
      simp only [List.findSome?] at h
      cases hfa : f a with
      | some b =>
          simp only [hfa] at h; cases h
          exact Exists.intro a (And.intro List.mem_cons_self hfa)
      | none =>
          simp only [hfa] at h
          cases ih h with | intro x hx => exact Exists.intro x (And.intro (List.mem_cons_of_mem a hx.1) hx.2)

/-- Deterministic choice of `i : Fin n` satisfying `p i`, defaulting to `dflt`. -/
def chooseFin (n : Nat) (p : Fin n -> Bool) (dflt : Fin n) : Fin n :=
  match (List.finRange n).find? p with
  | some i => i
  | none => dflt

/-- If some index satisfies `p`, `chooseFin n p dflt` satisfies `p`. -/
theorem chooseFin_spec {n : Nat} (p : Fin n -> Bool) (dflt : Fin n)
    (hex : Exists fun i : Fin n => p i = true) : p (chooseFin n p dflt) = true := by
  unfold chooseFin
  cases hfind : (List.finRange n).find? p with
  | some _ => exact (list_find?_some_mem_pred hfind).2
  | none =>
      cases hex with | intro i hi =>
        have hbad := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp [hi] at hbad

/-- When `g i = y` holds for some `i`, `chooseFin` over `decide (g i = y)` recovers `y`. -/
theorem chooseFin_eq_of_exists {n : Nat} {alpha : Type} [DecidableEq alpha]
    (g : Fin n -> alpha) (y : alpha) (dflt : Fin n) (hex : Exists fun i : Fin n => g i = y) :
    g (chooseFin n (fun i => decide (g i = y)) dflt) = y :=
  of_decide_eq_true (chooseFin_spec (fun i => decide (g i = y)) dflt
    (by cases hex with | intro i hi => exact Exists.intro i (decide_eq_true hi)))

/-- Filtered minimum over a list starting at `init`. -/
def listMinFilter {alpha : Type} (p : alpha -> Bool) (f : alpha -> Nat)
    (es : List alpha) (init : Nat) : Nat :=
  es.foldl (fun acc e => if p e then Nat.min acc (f e) else acc) init

/-- `listMinFilter` returns at most `f x` for every matching element `x in es`. -/
theorem listMinFilter_le_mem {alpha : Type} (p : alpha -> Bool) (f : alpha -> Nat)
    (es : List alpha) (init : Nat) {x : alpha} (hx : Membership.mem es x) (hpx : p x = true) :
    listMinFilter p f es init <= f x := by
  let step (acc : Nat) (e : alpha) : Nat := if p e then Nat.min acc (f e) else acc
  have hle_init : forall (xs : List alpha) (a : Nat), xs.foldl step a <= a := fun xs a =>
    foldl_inv_preserve (fun v => v <= a) step (fun acc e ha => by
      dsimp only [step]
      cases p e with | false => exact ha | true => exact Nat.le_trans (Nat.min_le_left _ _) ha)
      xs a (Nat.le_refl a)
  unfold listMinFilter
  induction es generalizing init with
  | nil => cases hx
  | cons e rest ih =>
      simp only [List.foldl_cons]
      cases List.mem_cons.mp hx with
      | inl hxe =>
          subst hxe
          have hstep : step init x <= f x := by
            dsimp only [step]; simp only [hpx, ite_true]; exact Nat.min_le_right _ _
          exact Nat.le_trans (hle_init rest _) hstep
      | inr hxrest => exact ih (step init e) hxrest

/-- Either `listMinFilter` equals `init`, or it equals `f x` for some matching `x in es`. -/
theorem listMinFilter_dichotomy {alpha : Type} (p : alpha -> Bool) (f : alpha -> Nat)
    (es : List alpha) (init : Nat) :
    listMinFilter p f es init = init \/
    Exists fun x : alpha => Membership.mem es x /\ p x = true /\ listMinFilter p f es init = f x := by
  unfold listMinFilter
  induction es generalizing init with
  | nil => exact Or.inl rfl
  | cons e rest ih =>
      simp only [List.foldl_cons]
      let next := if p e then Nat.min init (f e) else init
      cases ih next with
      | inr hex =>
          cases hex with | intro x hx =>
            exact Or.inr (Exists.intro x (And.intro (List.mem_cons_of_mem e hx.1) hx.2))
      | inl heq =>
          rw [heq]
          cases hpe : p e with
          | false => exact Or.inl (by dsimp only [next]; simp [hpe])
          | true =>
              cases hle : decide (init <= f e) with
              | true =>
                  exact Or.inl (by
                    dsimp only [next]; simp only [hpe, ite_true]; exact Nat.min_eq_left (of_decide_eq_true hle))
              | false =>
                  have hlt : f e <= init := Nat.le_of_lt (Nat.gt_of_not_le (of_decide_eq_false hle))
                  refine Or.inr (Exists.intro e (And.intro List.mem_cons_self (And.intro hpe ?_)))
                  dsimp only [next]; simp only [hpe, ite_true]; exact Nat.min_eq_right hlt

/-- Firing difference `(m' : Int) - m = post - pre` when `pre <= m` and `m' = m - pre + post`. -/
theorem int_fire_diff {m m' pre post : Nat} (hle : pre <= m) (hm : m' = m - pre + post) :
    (m' : Int) - (m : Int) = (post : Int) - (pre : Int) := by
  rw [hm, Int.natCast_add, Int.ofNat_sub hle, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.add_assoc (m : Int) (-(pre : Int)) (post : Int),
    Int.add_assoc (m : Int) (-(pre : Int) + (post : Int)) (-(m : Int)),
    Int.add_comm (-(pre : Int) + (post : Int)) (-(m : Int)), <- Int.add_assoc, Int.add_right_neg,
    Int.zero_add, Int.add_comm, <- Int.sub_eq_add_neg]

/-- Four-term integer cancellation `((d + a) - a) + ((-d + b) - b) = 0`. -/
theorem int_cancel_complement (d : Int) (a b : Nat) :
    (((d + (a : Int)) - (a : Int)) + ((-d + (b : Int)) - (b : Int))) = 0 := by
  simp only [Int.sub_eq_add_neg]
  rw [Int.add_assoc d (a : Int), Int.add_right_neg, Int.add_zero,
    Int.add_assoc (-d) (b : Int), Int.add_right_neg, Int.add_zero, Int.add_right_neg]

/-- Nat firing equality `(m - pre1 + post1) = (m - pre2 + post2)` from equal integer delta. -/
theorem nat_fire_from_int_delta {m pre1 post1 pre2 post2 : Nat}
    (h1 : pre1 <= m) (h2 : pre2 <= m)
    (hgrad : (post1 : Int) - (pre1 : Int) = (post2 : Int) - (pre2 : Int)) :
    m - pre1 + post1 = m - pre2 + post2 := by
  have hcast : ((m - pre1 + post1 : Nat) : Int) = ((m - pre2 + post2 : Nat) : Int) := by
    rw [Int.natCast_add, Int.ofNat_sub h1, Int.natCast_add, Int.ofNat_sub h2,
      Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc (m : Int), Int.add_assoc (m : Int)]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg] at hgrad
    rw [Int.add_comm (-(pre1 : Int)) (post1 : Int), Int.add_comm (-(pre2 : Int)) (post2 : Int), hgrad]
  exact Int.ofNat.inj hcast

/-- Arithmetic helper `(b : Int) - a = d - c -> b - (d - c) = a`. -/
theorem int_solve_src (a b c d : Int) (h : b - a = d - c) : b - (d - c) = a := by
  rw [<- h, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
    <- Int.add_assoc, Int.add_right_neg, Int.zero_add]

/-- Arithmetic helper `(b : Int) - a = d - c -> a + (d - c) = b`. -/
theorem int_solve_tgt (a b c d : Int) (h : b - a = d - c) : a + (d - c) = b := by
  rw [<- h, Int.sub_eq_add_neg, Int.add_comm b (-a), <- Int.add_assoc, Int.add_right_neg, Int.zero_add]

/-! ## Section 2: Finite Labelled Transition Systems and Homomorphisms (`Def. 1`, `Lem. 2-3`) -/

/-- A finite labelled transition system (`Def. 1`) over `numAct` actions with non-empty state
set `Fin numStates`, initial state `init`, and decidable transition relation `edge`. -/
structure FinLTS (numAct : Nat) where
  -- Number of states `|Q| >= 1`.
  numStates : Nat
  -- Designated initial state `q_0 in Q`.
  init : Fin numStates
  -- Boolean transition table `edge q a q' = true` representing `q -a-> q'`.
  edge : Fin numStates -> Fin numAct -> Fin numStates -> Bool

namespace FinLTS

/-- One-step labelled transition `q -a-> q'` in `A`. -/
def Step {numAct : Nat} (A : FinLTS numAct) (q : Fin A.numStates) (a : Fin numAct)
    (q' : Fin A.numStates) : Prop :=
  A.edge q a q' = true

/-- Computable decidability of `A.Step q a q'`. -/
instance instDecidableStep {numAct : Nat} (A : FinLTS numAct)
    (q : Fin A.numStates) (a : Fin numAct) (q' : Fin A.numStates) :
    Decidable (A.Step q a q') :=
  inferInstanceAs (Decidable (A.edge q a q' = true))

/-- Underlying unlabelled Abstract Reduction System (`Huet80.ARS`) of `A`. -/
def toARS {numAct : Nat} (A : FinLTS numAct) : ARS (Fin A.numStates) :=
  fun q q' => Exists fun a : Fin numAct => A.Step q a q'

/-- Reflexive-transitive reachability `q ->* q'` in `A` via `Huet80.RedStar`. -/
abbrev Reachable {numAct : Nat} (A : FinLTS numAct) :
    Fin A.numStates -> Fin A.numStates -> Prop :=
  RedStar A.toARS

/-- Word-indexed transition path `q -w-> q'` (`Def. 1`). -/
def PathReach {numAct : Nat} (A : FinLTS numAct) :
    Fin A.numStates -> List (Fin numAct) -> Fin A.numStates -> Prop
  | q, [], q' => q = q'
  | q, a :: rest, q' => Exists fun q'' : Fin A.numStates => A.Step q a q'' /\ PathReach A q'' rest q'

/-- Concatenation composition for word-indexed paths. -/
theorem pathReach_append {numAct : Nat} (A : FinLTS numAct)
    {q q'' q' : Fin A.numStates} {u v : List (Fin numAct)}
    (hu : PathReach A q u q'') (hv : PathReach A q'' v q') :
    PathReach A q (u ++ v) q' := by
  induction u generalizing q with
  | nil => simp only [PathReach] at hu; subst hu; exact hv
  | cons _ _ ih =>
      simp only [PathReach] at hu
      cases hu with | intro qm hm => exact Exists.intro qm (And.intro hm.1 (ih hm.2))

/-- Snoc-step extension `q -w-> q''` and `q'' -a-> q'` yields `q -(w ++ [a])-> q'`. -/
theorem pathReach_snoc {numAct : Nat} (A : FinLTS numAct)
    {q q'' q' : Fin A.numStates} {w : List (Fin numAct)} {a : Fin numAct}
    (hw : PathReach A q w q'') (ha : A.Step q'' a q') :
    PathReach A q (w ++ [a]) q' :=
  pathReach_append A hw (Exists.intro q' (And.intro ha rfl))

/-- Existence of a word path `q -w-> q'` is equivalent to `RedStar A.toARS q q'`. -/
theorem exists_pathReach_iff_reachable {numAct : Nat} (A : FinLTS numAct)
    (q q' : Fin A.numStates) :
    (Exists fun w : List (Fin numAct) => PathReach A q w q') <-> A.Reachable q q' := by
  constructor
  . intro hex
    cases hex with | intro w hw =>
      induction w generalizing q with
      | nil => simp only [PathReach] at hw; subst hw; exact RedStar.refl q
      | cons _ _ ih =>
          simp only [PathReach] at hw
          cases hw with | intro qm hm => exact RedStar.trans (RedStar.single (Exists.intro _ hm.1)) (ih qm hm.2)
  . intro hr
    induction hr with
    | refl => exact Exists.intro [] rfl
    | tail _ hstep ih =>
        cases ih with | intro w hw =>
          cases hstep with | intro a ha => exact Exists.intro (w ++ [a]) (pathReach_snoc A hw ha)

/-- Language `L(A)` (`Def. 1`): words executable from `A.init`. -/
def Language {numAct : Nat} (A : FinLTS numAct) (w : List (Fin numAct)) : Prop :=
  Exists fun q' : Fin A.numStates => A.PathReach A.init w q'

/-- `A` is deterministic (`Def. 1`) if every `(q, a)` has at most one target state. -/
def Deterministic {numAct : Nat} (A : FinLTS numAct) : Prop :=
  forall (q : Fin A.numStates) (a : Fin numAct) (q1 q2 : Fin A.numStates),
    A.Step q a q1 -> A.Step q a q2 -> q1 = q2

/-- Computable decidability of `A.Deterministic`. -/
instance instDecidableDeterministic {numAct : Nat} (A : FinLTS numAct) :
    Decidable A.Deterministic :=
  decForallFin A.numStates _ (fun _ =>
    decForallFin numAct _ (fun _ =>
      decForallFin A.numStates _ (fun _ =>
        decForallFin A.numStates _ (fun _ => inferInstance))))

/-- `A` is totally reachable (`Def. 1`) if every state `q` is reachable from `A.init`. -/
def TotallyReachable {numAct : Nat} (A : FinLTS numAct) : Prop :=
  forall q : Fin A.numStates, A.Reachable A.init q

/-- Single relaxation step for finite reachability from `A.init`. -/
def reachStep {numAct : Nat} (A : FinLTS numAct) (S : Fin A.numStates -> Bool) :
    Fin A.numStates -> Bool :=
  fun q' => S q' || (List.finRange A.numStates).any (fun q =>
    S q && (List.finRange numAct).any (fun a => A.edge q a q'))

/-- `n`-step Bellman-Ford reachability closure starting at `{A.init}`. -/
def reachN {numAct : Nat} (A : FinLTS numAct) : Nat -> Fin A.numStates -> Bool
  | 0 => fun q => decide (q = A.init)
  | n + 1 => reachStep A (reachN A n)

/-- Every state marked by `reachN A n` is `A.Reachable A.init`. -/
theorem reachN_sound {numAct : Nat} (A : FinLTS numAct) (n : Nat) :
    forall q : Fin A.numStates, reachN A n q = true -> A.Reachable A.init q := by
  induction n with
  | zero =>
      intro q hq; have heq : q = A.init := of_decide_eq_true hq; subst heq; exact RedStar.refl A.init
  | succ _ ih =>
      intro q' hq'
      simp only [reachN, reachStep, Bool.or_eq_true] at hq'
      cases hq' with
      | inl hold => exact ih q' hold
      | inr hstep =>
          rw [list_any_eq_true_iff] at hstep
          cases hstep with | intro q hq =>
            simp only [Bool.and_eq_true] at hq
            rw [list_any_eq_true_iff] at hq
            cases hq.2.2 with | intro a ha => exact RedStar.tail (ih q hq.2.1) (Exists.intro a ha.2)

/-- Monotonicity of `reachN A n` in `n`. -/
theorem reachN_mono {numAct : Nat} (A : FinLTS numAct) {n m : Nat} (hnm : n <= m)
    (q : Fin A.numStates) (hq : reachN A n q = true) : reachN A m q = true := by
  induction hnm with
  | refl => exact hq
  | step _ ih => simp only [reachN, reachStep, Bool.or_eq_true]; exact Or.inl ih

/-- Number of states marked true in `S : Fin n -> Bool`. -/
def countTrue (n : Nat) (S : Fin n -> Bool) : Nat :=
  ((List.finRange n).filter S).length

/-- Fixed-point propagation: if `reachN A (i + 1)` equals `reachN A i`, then `reachN A (i + d) = reachN A i`. -/
theorem reachN_fixpoint {numAct : Nat} (A : FinLTS numAct) (i : Nat)
    (hfix : forall q, reachN A (i + 1) q = reachN A i q) :
    forall d q, reachN A (i + d) q = reachN A i q := by
  intro d
  induction d with
  | zero => intro q; rfl
  | succ k ih =>
      intro q
      have hfn : reachN A (i + k) = reachN A i := funext ih
      change reachStep A (reachN A (i + k)) q = reachN A i q
      rw [hfn]
      exact hfix q

/-- Total reachability is equivalent to `reachN A A.numStates` covering all states. -/
theorem totallyReachable_iff_reachN {numAct : Nat} (A : FinLTS numAct) :
    A.TotallyReachable <-> forall q : Fin A.numStates, reachN A A.numStates q = true := by
  constructor
  . intro htr q
    have hex_n : Exists fun n : Nat => reachN A n q = true := by
      induction htr q with
      | refl => exact Exists.intro 0 (by simp [reachN])
      | @tail y z _ hstep ih =>
          cases ih with | intro n hn =>
            cases hstep with | intro a ha =>
              refine Exists.intro (n + 1) ?_
              simp only [reachN, reachStep, Bool.or_eq_true]
              refine Or.inr ?_
              rw [list_any_eq_true_iff]
              refine Exists.intro y (And.intro (List.mem_finRange y) ?_)
              simp only [Bool.and_eq_true]
              exact And.intro hn ((list_any_eq_true_iff _ _).mpr
                (Exists.intro a (And.intro (List.mem_finRange a) ha)))
    have hstab : Exists fun i : Nat => i < A.numStates /\ forall x, reachN A (i + 1) x = reachN A i x := by
      cases decExistsFin A.numStates (fun i => forall x, reachN A (i.val + 1) x = reachN A i.val x)
          (fun _ => decForallFin A.numStates _ (fun _ => inferInstance)) with
      | isTrue hex => cases hex with | intro i hi => exact Exists.intro i.val (And.intro i.isLt hi)
      | isFalse hnot =>
          exfalso
          have hgrow : forall m : Nat, m <= A.numStates -> m + 1 <= countTrue A.numStates (reachN A m) := by
            intro m; induction m with
            | zero =>
                intro _
                exact List.length_pos_of_mem
                  (List.mem_filter.mpr (And.intro (List.mem_finRange A.init) (by simp [reachN])))
            | succ k ih =>
                intro hkle
                have hklt : k < A.numStates := hkle
                have hex_diff : Exists fun x => reachN A k x = false /\ reachN A (k + 1) x = true := by
                  cases decExistsFin A.numStates (fun x => reachN A k x = false /\ reachN A (k + 1) x = true)
                      (fun _ => inferInstance) with
                  | isTrue h => exact h
                  | isFalse hn =>
                      exfalso; apply hnot; refine Exists.intro (Fin.mk k hklt) (fun x => ?_)
                      cases h1 : reachN A k x <;> cases h2 : reachN A (k + 1) x
                      case false.false => rfl
                      case false.true => exact False.elim (hn (Exists.intro x (And.intro h1 h2)))
                      case true.false => rw [reachN_mono A (Nat.le_succ k) x h1] at h2; cases h2
                      case true.true => rfl
                have hlt := (list_filter_length_le_and_lt (reachN A k) (reachN A (k + 1)) (List.finRange A.numStates)
                  (fun x _ hx => reachN_mono A (Nat.le_succ k) x hx)).2 (by
                  cases hex_diff with | intro x hx => exact Exists.intro x (And.intro (List.mem_finRange x) hx))
                exact Nat.le_trans (Nat.succ_le_succ (ih (Nat.le_of_lt hklt))) hlt
          have hle : countTrue A.numStates (reachN A A.numStates) <= A.numStates := by
            simpa [countTrue, List.length_finRange] using
              List.Sublist.length_le (List.filter_sublist (p := reachN A A.numStates) (l := List.finRange A.numStates))
          exact Nat.not_lt_of_le (Nat.le_trans (hgrow A.numStates (Nat.le_refl _)) hle) (Nat.lt_succ_self _)
    cases hex_n with | intro n hn =>
      cases hstab with | intro i hi =>
        have hn2 : reachN A (i + n) q = true := reachN_mono A (Nat.le_add_left n i) q hn
        rw [reachN_fixpoint A i hi.2 n q] at hn2
        exact reachN_mono A (Nat.le_of_lt hi.1) q hn2
  . intro h q; exact reachN_sound A A.numStates q (h q)

/-- Computable decidability of `A.TotallyReachable`. -/
instance instDecidableTotallyReachable {numAct : Nat} (A : FinLTS numAct) : Decidable A.TotallyReachable :=
  match decForallFin A.numStates (fun q => reachN A A.numStates q = true) (fun _ => inferInstance) with
  | isTrue h => isTrue ((totallyReachable_iff_reachN A).mpr h)
  | isFalse hn => isFalse (fun htr => hn ((totallyReachable_iff_reachN A).mp htr))

/-- LTS homomorphism (`Def. 1`): `f` maps `A.init` to `B.init` and preserves every edge. -/
def LTSHom {numAct : Nat} (A B : FinLTS numAct) (f : Fin A.numStates -> Fin B.numStates) : Prop :=
  f A.init = B.init /\ forall (q : Fin A.numStates) (a : Fin numAct) (q' : Fin A.numStates),
    A.Step q a q' -> B.Step (f q) a (f q')

/-- Computable decidability of `LTSHom A B f`. -/
instance instDecidableLTSHom {numAct : Nat} (A B : FinLTS numAct)
    (f : Fin A.numStates -> Fin B.numStates) : Decidable (LTSHom A B f) :=
  let _ : Decidable (forall q a q', A.Step q a q' -> B.Step (f q) a (f q')) := decForallFin A.numStates _
    (fun _ => decForallFin numAct _ (fun _ => decForallFin A.numStates _ (fun _ => inferInstance)))
  inferInstanceAs (Decidable (f A.init = B.init /\ forall q a q', A.Step q a q' -> B.Step (f q) a (f q')))

/-- Homomorphism preorder `A <= B` (`Def. 1`). -/
def LTSLeq {numAct : Nat} (A B : FinLTS numAct) : Prop :=
  Exists fun f : Fin A.numStates -> Fin B.numStates => LTSHom A B f

/-- Computable decidability of `LTSLeq A B`. -/
instance instDecidableLTSLeq {numAct : Nat} (A B : FinLTS numAct) : Decidable (LTSLeq A B) :=
  decExistsFinFun A.numStates B.numStates (LTSHom A B) (fun _ => inferInstance)

/-- Isomorphism between two `FinLTS` (`Def. 1`). -/
def LTSIso {numAct : Nat} (A B : FinLTS numAct) : Prop :=
  Exists fun f : Fin A.numStates -> Fin B.numStates => Exists fun g : Fin B.numStates -> Fin A.numStates =>
    LTSHom A B f /\ LTSHom B A g /\ (forall q, g (f q) = q) /\ (forall q', f (g q') = q')

/-- Computable decidability of `LTSIso A B`. -/
instance instDecidableLTSIso {numAct : Nat} (A B : FinLTS numAct) : Decidable (LTSIso A B) :=
  decExistsFinFun A.numStates B.numStates _ (fun f => decExistsFinFun B.numStates A.numStates _ (fun g =>
    let _ : Decidable (forall q, g (f q) = q) := decForallFin A.numStates _ (fun _ => inferInstance)
    let _ : Decidable (forall q', f (g q') = q') := decForallFin B.numStates _ (fun _ => inferInstance)
    inferInstanceAs (Decidable (LTSHom A B f /\ LTSHom B A g /\
      (forall q, g (f q) = q) /\ (forall q', f (g q') = q')))))

/-- Identity homomorphism witnessing reflexivity of `LTSLeq`. -/
theorem ltsHom_id {numAct : Nat} (A : FinLTS numAct) : LTSHom A A id := And.intro rfl (fun _ _ _ h => h)

/-- Composition of LTS homomorphisms. -/
theorem ltsHom_comp {numAct : Nat} {A B C : FinLTS numAct}
    {f : Fin A.numStates -> Fin B.numStates} {g : Fin B.numStates -> Fin C.numStates}
    (hf : LTSHom A B f) (hg : LTSHom B C g) : LTSHom A C (fun q => g (f q)) := by
  refine And.intro ?_ (fun q a q' hstep => hg.2 (f q) a (f q') (hf.2 q a q' hstep))
  show g (f A.init) = C.init; rw [hf.1, hg.1]

/-- Reflexivity of `LTSLeq`. -/
theorem ltsLeq_refl {numAct : Nat} (A : FinLTS numAct) : LTSLeq A A := Exists.intro id (ltsHom_id A)

/-- Transitivity of `LTSLeq`. -/
theorem ltsLeq_trans {numAct : Nat} {A B C : FinLTS numAct}
    (h1 : LTSLeq A B) (h2 : LTSLeq B C) : LTSLeq A C := by
  cases h1 with | intro f hf => cases h2 with | intro g hg => exact Exists.intro (fun q => g (f q)) (ltsHom_comp hf hg)

/-- Symmetry of `LTSIso`. -/
theorem ltsIso_symm {numAct : Nat} {A B : FinLTS numAct} (h : LTSIso A B) : LTSIso B A := by
  cases h with | intro f hf => cases hf with | intro g hg =>
    exact Exists.intro g (Exists.intro f (And.intro hg.2.1 (And.intro hg.1 (And.intro hg.2.2.2 hg.2.2.1))))

/-- Transitivity of `LTSIso`. -/
theorem ltsIso_trans {numAct : Nat} {A B C : FinLTS numAct}
    (h1 : LTSIso A B) (h2 : LTSIso B C) : LTSIso A C := by
  cases h1 with | intro f1 hf1 => cases hf1 with | intro g1 hg1 =>
    cases h2 with | intro f2 hf2 => cases hf2 with | intro g2 hg2 =>
      refine Exists.intro (fun q => f2 (f1 q))
        (Exists.intro (fun r => g1 (g2 r)) (And.intro (ltsHom_comp hg1.1 hg2.1)
          (And.intro (ltsHom_comp hg2.2.1 hg1.2.1) (And.intro ?_ ?_))))
      . intro q; show g1 (g2 (f2 (f1 q))) = q; rw [hg2.2.2.1 (f1 q), hg1.2.2.1 q]
      . intro r; show f2 (f1 (g1 (g2 r))) = r; rw [hg1.2.2.2 (g2 r), hg2.2.2.2 r]

/-- Homomorphism `A <= B` implies language inclusion `L(A) <= L(B)`. -/
theorem ltsLeq_language_subset {numAct : Nat} {A B : FinLTS numAct}
    (h : LTSLeq A B) (w : List (Fin numAct)) (hw : A.Language w) : B.Language w := by
  cases h with | intro f hf => cases hw with | intro q' hreach =>
    have hlift : forall q q'' u, A.PathReach q u q'' -> B.PathReach (f q) u (f q'') := by
      intro q q'' u hu
      induction u generalizing q with
      | nil => simp only [PathReach] at hu; subst hu; rfl
      | cons a _ ih =>
          simp only [PathReach] at hu
          cases hu with | intro qm hm => exact Exists.intro (f qm) (And.intro (hf.2 q a qm hm.1) (ih qm hm.2))
    have hb := hlift A.init q' w hreach
    rw [hf.1] at hb; exact Exists.intro (f q') hb

/-- **Lemma 2:** Any two homomorphisms from a totally reachable LTS `A` to a deterministic
LTS `B` coincide on every state. -/
theorem lem2_ltsHom_unique {numAct : Nat} {A B : FinLTS numAct}
    (hA : A.TotallyReachable) (hB : B.Deterministic)
    {f f' : Fin A.numStates -> Fin B.numStates}
    (hf : LTSHom A B f) (hf' : LTSHom A B f') :
    forall q : Fin A.numStates, f q = f' q := by
  intro q
  induction hA q with
  | refl => rw [hf.1, hf'.1]
  | tail _ hstep ih =>
      cases hstep with | intro a ha =>
        have h1 : B.Step (f _) a (f _) := hf.2 _ a _ ha
        have h2 : B.Step (f' _) a (f' _) := hf'.2 _ a _ ha
        rw [ih] at h1; exact hB _ a _ _ h1 h2

/-- **Lemma 3:** For totally reachable deterministic LTS `A` and `B`, `A <= B` and `B <= A`
implies `A` and `B` are isomorphic (`LTSIso A B`). -/
theorem lem3_lts_antisymm_iso {numAct : Nat} {A B : FinLTS numAct}
    (hA_tr : A.TotallyReachable) (hA_det : A.Deterministic)
    (hB_tr : B.TotallyReachable) (hB_det : B.Deterministic)
    (hAB : LTSLeq A B) (hBA : LTSLeq B A) : LTSIso A B := by
  cases hAB with | intro f hf => cases hBA with | intro g hg =>
    exact Exists.intro f (Exists.intro g (And.intro hf (And.intro hg (And.intro
      (lem2_ltsHom_unique hA_tr hA_det (ltsHom_comp hf hg) (ltsHom_id A))
      (lem2_ltsHom_unique hB_tr hB_det (ltsHom_comp hg hf) (ltsHom_id B))))))

/-- Isomorphic `FinLTS` have the same number of states. -/
theorem ltsIso_numStates_eq {numAct : Nat} {A B : FinLTS numAct} (h : LTSIso A B) :
    A.numStates = B.numStates := by
  cases h with | intro f hf => cases hf with | intro g hg =>
    exact fin_bijection_eq_card f g hg.2.2.1 hg.2.2.2

/-- Total reachability is preserved along an isomorphism. -/
theorem ltsIso_totallyReachable {numAct : Nat} {A B : FinLTS numAct}
    (h : LTSIso A B) (hA : A.TotallyReachable) : B.TotallyReachable := by
  cases h with | intro f hf => cases hf with | intro g hg =>
    intro q'
    have hlift : forall x y, A.Reachable x y -> B.Reachable (f x) (f y) := by
      intro x y hr
      induction hr with
      | refl => exact RedStar.refl _
      | tail _ hstep ih =>
          cases hstep with | intro a ha => exact RedStar.tail ih (Exists.intro a (hg.1.2 _ a _ ha))
    have hres := hlift A.init (g q') (hA (g q'))
    rw [hg.1.1, hg.2.2.2 q'] at hres; exact hres

/-- Determinism is preserved along an isomorphism. -/
theorem ltsIso_deterministic {numAct : Nat} {A B : FinLTS numAct}
    (h : LTSIso A B) (hA : A.Deterministic) : B.Deterministic := by
  cases h with | intro f hf => cases hf with | intro g hg =>
    intro q a q1 q2 hs1 hs2
    have heq := hA (g q) a (g q1) (g q2) (hg.2.1.2 q a q1 hs1) (hg.2.1.2 q a q2 hs2)
    have h' := congrArg f heq; rw [hg.2.2.2 q1, hg.2.2.2 q2] at h'; exact h'

end FinLTS

/-! ## Section 3: Unlabelled Petri Nets, `LomazovaBJ22` Bridge, and `RG(N)` (`Def. 4`, `Lem. 5-6`) -/

/-- An unlabelled Place/Transition Petri net (`Def. 4`) with `numPlaces` places and
`numTrans` transitions. -/
structure Net (numPlaces numTrans : Nat) where
  -- Pre-arcs `F(p, t)` indexed as `pre t p`.
  pre : Fin numTrans -> MS numPlaces
  -- Post-arcs `F(t, p)` indexed as `post t p`.
  post : Fin numTrans -> MS numPlaces
  -- Initial marking `M_0 : P -> Nat`.
  init : MS numPlaces

namespace Net

open FinLTS

/-- Bridge embedding an unlabelled `Net` into `PNP.LomazovaBJ22.PetriNet` with identity labels. -/
def toLomazova {P T : Nat} (N : Net P T) : PetriNet P T (Fin T) where
  pre := N.pre
  post := N.post
  label := id

/-- Transition `t` is enabled in marking `M` iff `forall p, N.pre t p <= M p` (`Def. 4`). -/
def Enabled {P T : Nat} (N : Net P T) (M : MS P) (t : Fin T) : Prop :=
  msLe (N.pre t) M

/-- Boolean enabledness test for `t` in marking `M`. -/
def enabledB {P T : Nat} (N : Net P T) (M : MS P) (t : Fin T) : Bool :=
  msLeB (N.pre t) M

/-- Reflection between `enabledB` and `Enabled`. -/
theorem enabledB_eq_true_iff {P T : Nat} (N : Net P T) (M : MS P) (t : Fin T) :
    N.enabledB M t = true <-> N.Enabled M t :=
  msLeB_eq_true_iff

/-- Result marking `(M - pre(t)) + post(t)` after firing `t` in `M` (`Def. 4`). -/
def fireResult {P T : Nat} (N : Net P T) (M : MS P) (t : Fin T) : MS P :=
  LomazovaBJ22.fireResult N.toLomazova M t

/-- Firing relation `M [t> M'` bridged directly to `LomazovaBJ22.fires`. -/
def Fires {P T : Nat} (N : Net P T) (M : MS P) (t : Fin T) (M' : MS P) : Prop :=
  LomazovaBJ22.fires N.toLomazova M t M'

/-- Computable decidability of `N.Fires M t M'`. -/
instance instDecidableFires {P T : Nat} (N : Net P T) (M : MS P) (t : Fin T) (M' : MS P) :
    Decidable (N.Fires M t M') :=
  LomazovaBJ22.instDecidableFires N.toLomazova M t M'

/-- Computable firing step function returning `some M'` iff `t` is enabled in `M`. -/
def fireStep {P T : Nat} (N : Net P T) (M : MS P) (t : Fin T) : Option (MS P) :=
  LomazovaBJ22.fireStep N.toLomazova M t

/-- Reachability `M in E(N)` bridged to `LomazovaBJ22.NetReachable`. -/
def Reachable {P T : Nat} (N : Net P T) (M : MS P) : Prop :=
  NetReachable N.toLomazova N.init M

/-- Firing sequences `M [\sigma> M'` over words `\sigma in T^*` (`Def. 4`). -/
def FiresWord {P T : Nat} (N : Net P T) : MS P -> List (Fin T) -> MS P -> Prop
  | M, [], M' => M = M'
  | M, t :: ts, M' => Exists fun M'' : MS P => N.Fires M t M'' /\ FiresWord N M'' ts M'

/-- Reachability from `M` via a firing sequence is equivalent to `NetReachable N.toLomazova`. -/
theorem exists_firesWord_iff_netReachable {P T : Nat} (N : Net P T) (M M' : MS P) :
    (Exists fun w : List (Fin T) => N.FiresWord M w M') <-> NetReachable N.toLomazova M M' := by
  constructor
  . intro h; cases h with | intro w hw =>
      induction w generalizing M with
      | nil => simp only [FiresWord] at hw; subst hw; exact RedStar.refl M
      | cons _ _ ih =>
          simp only [FiresWord] at hw
          cases hw with | intro M'' hm => exact RedStar.trans (netReachable_of_fires hm.1) (ih M'' hm.2)
  . intro hr; induction hr with
    | refl => exact Exists.intro [] rfl
    | tail _ hstep ih =>
        cases ih with | intro w hw => cases hstep with | intro t ht =>
          have hsnoc : forall A B C (xs : List (Fin T)),
              N.FiresWord A xs B -> N.Fires B t C -> N.FiresWord A (xs ++ [t]) C := by
            intro A B C xs hAB hBC; induction xs generalizing A with
            | nil => simp only [FiresWord] at hAB; subst hAB; exact Exists.intro C (And.intro hBC rfl)
            | cons _ _ ihu => cases hAB with | intro M1 hm1 => exact Exists.intro M1 (And.intro hm1.1 (ihu M1 hm1.2))
          exact Exists.intro (w ++ [t]) (hsnoc M _ _ w hw ht)

/-- `N` is `k`-bounded (`Def. 4`): every reachable marking places at most `k` tokens in each place. -/
def IsKBounded {P T : Nat} (N : Net P T) (k : Nat) : Prop :=
  forall M : MS P, N.Reachable M -> forall p : Fin P, M p <= k

/-- A self-loop exists at `(p, t)` iff both `F(p, t) > 0` and `F(t, p) > 0` (`Def. 4`). -/
def HasSelfLoop {P T : Nat} (N : Net P T) (p : Fin P) (t : Fin T) : Prop :=
  0 < N.pre t p /\ 0 < N.post t p

/-- A Petri net is pure iff it has no self-loops (`Def. 4`). -/
def IsPure {P T : Nat} (N : Net P T) : Prop :=
  forall (p : Fin P) (t : Fin T), Not (N.HasSelfLoop p t)

/-- A marking is bounded by `k` on all places. -/
def IsBoundedMarking (P k : Nat) (M : MS P) : Prop :=
  forall p : Fin P, M p <= k

/-- Computable decidability of `IsBoundedMarking P k M`. -/
instance instDecidableIsBoundedMarking (P k : Nat) (M : MS P) :
    Decidable (IsBoundedMarking P k M) :=
  decForallFin P _ (fun _ => inferInstance)

/-- Boolean check for `IsBoundedMarking P k M`. -/
abbrev isBoundedMarkingB (P k : Nat) (M : MS P) : Bool :=
  decide (IsBoundedMarking P k M)

/-- Canonical specification `IsReachGraph N rg mark` characterizing `rg = RG(N)` (`Def. 4`). -/
structure IsReachGraph {P numAct : Nat} (N : Net P numAct) (rg : FinLTS numAct)
    (mark : Fin rg.numStates -> MS P) : Prop where
  init_eq : mark rg.init = N.init
  all_reachable : forall q : Fin rg.numStates, N.Reachable (mark q)
  mark_inj : forall q1 q2 : Fin rg.numStates, mark q1 = mark q2 -> q1 = q2
  step_iff : forall q t q', rg.Step q t q' <-> N.Fires (mark q) t (mark q')
  closed_fires : forall q t M', N.Fires (mark q) t M' -> Exists fun q' => mark q' = M'
  totally_reachable : rg.TotallyReachable

/-- **Lemma 5:** Any reachability graph satisfying `IsReachGraph` is totally reachable and
deterministic. -/
theorem lem5_rg_properties {P numAct : Nat} {N : Net P numAct} {rg : FinLTS numAct}
    {mark : Fin rg.numStates -> MS P} (hrg : IsReachGraph N rg mark) :
    rg.TotallyReachable /\ rg.Deterministic := by
  refine And.intro hrg.totally_reachable ?_
  intro q t q1 q2 h1 h2
  have hf1 := (hrg.step_iff q t q1).mp h1
  have hf2 := (hrg.step_iff q t q2).mp h2
  exact hrg.mark_inj q1 q2 (by rw [hf1.2, hf2.2])

/-- Every reachable marking of `N` appears in any valid `IsReachGraph`. -/
theorem isReachGraph_covers_reachable {P numAct : Nat} {N : Net P numAct}
    {rg : FinLTS numAct} {mark : Fin rg.numStates -> MS P}
    (hrg : IsReachGraph N rg mark) {M : MS P} (hM : N.Reachable M) :
    Exists fun q : Fin rg.numStates => mark q = M := by
  induction hM with
  | refl => exact Exists.intro rg.init hrg.init_eq
  | tail _ hstep ih =>
      cases ih with | intro q hq => cases hstep with | intro t ht =>
        rw [<- hq] at ht; exact hrg.closed_fires q t _ ht

/-- Uniqueness up to isomorphism of any two `IsReachGraph` representations of `N`. -/
theorem isReachGraph_unique_iso {P numAct : Nat} {N : Net P numAct}
    {rg1 rg2 : FinLTS numAct} {m1 : Fin rg1.numStates -> MS P} {m2 : Fin rg2.numStates -> MS P}
    (h1 : IsReachGraph N rg1 m1) (h2 : IsReachGraph N rg2 m2) :
    LTSIso rg1 rg2 := by
  have hhom : forall (a b : FinLTS numAct) (ma : Fin a.numStates -> MS P)
      (mb : Fin b.numStates -> MS P),
      IsReachGraph N a ma -> IsReachGraph N b mb -> LTSLeq a b := by
    intro a b ma mb ha hb
    let f : Fin a.numStates -> Fin b.numStates := fun qa =>
      chooseFin b.numStates (fun qb => decide (mb qb = ma qa)) b.init
    have hf_eq : forall qa, mb (f qa) = ma qa := fun qa => by
      cases isReachGraph_covers_reachable hb (ha.all_reachable qa) with | intro qb hqb =>
        dsimp only [f]
        exact chooseFin_eq_of_exists mb (ma qa) b.init (Exists.intro qb hqb)
    refine Exists.intro f (And.intro (hb.mark_inj _ _ (by rw [hf_eq, ha.init_eq, hb.init_eq])) ?_)
    intro qa t qa' hstep
    have hf := (ha.step_iff qa t qa').mp hstep
    rw [<- hf_eq qa, <- hf_eq qa'] at hf
    exact (hb.step_iff (f qa) t (f qa')).mpr hf
  have hp1 := lem5_rg_properties h1
  have hp2 := lem5_rg_properties h2
  exact lem3_lts_antisymm_iso hp1.1 hp1.2 hp2.1 hp2.2 (hhom _ _ m1 m2 h1 h2) (hhom _ _ m2 m1 h2 h1)

/-- Enumerate all markings `Fin P -> Nat` bounded pointwise by `k`. -/
def allBoundedMarkings : (P k : Nat) -> List (MS P)
  | 0, _ => [fun i => Fin.elim0 i]
  | P + 1, k =>
      (List.finRange (k + 1)).flatMap (fun v =>
        (allBoundedMarkings P k).map (fun tail => Fin.cases v.val tail))

/-- Length of `allBoundedMarkings P k` is `(k + 1) ^ P`. -/
theorem allBoundedMarkings_length (P k : Nat) : (allBoundedMarkings P k).length = (k + 1) ^ P := by
  induction P with
  | zero => simp [allBoundedMarkings]
  | succ n ih =>
      have hlen : forall (l : List (Fin (k + 1))) (m : Nat), (allBoundedMarkings n k).length = m ->
          (l.flatMap (fun v => (allBoundedMarkings n k).map
            (fun (tail : MS n) => (Fin.cases v.val tail : MS (n + 1))))).length = l.length * m := by
        intro l m hm; induction l with
        | nil => simp
        | cons _ xs ihx =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, hm, ihx, List.length_cons]
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have h1 := hlen (List.finRange (k + 1)) ((k + 1) ^ n) ih
      rw [List.length_finRange, Nat.mul_comm, <- Nat.pow_succ] at h1; exact h1

/-- Completeness of `allBoundedMarkings`: every `k`-bounded marking occurs in the list. -/
theorem mem_allBoundedMarkings {P k : Nat} {M : MS P} (h : IsBoundedMarking P k M) :
    Membership.mem (allBoundedMarkings P k) M := by
  induction P with
  | zero => simp only [allBoundedMarkings, List.mem_singleton]; exact funext (fun i => Fin.elim0 i)
  | succ _ ih =>
      simp only [allBoundedMarkings, List.mem_flatMap, List.mem_map]
      refine Exists.intro (Fin.mk (M 0) (Nat.lt_succ_of_le (h 0))) (And.intro (List.mem_finRange _)
        (Exists.intro (fun i => M i.succ) (And.intro (ih (fun i => h i.succ)) ?_)))
      funext i; cases i using Fin.cases <;> rfl

/-- Collect all `k`-bounded enabled successor markings from a frontier list. -/
def stepMarkings {P numAct : Nat} (N : Net P numAct) (k : Nat) (frontier : List (MS P)) : List (MS P) :=
  frontier.flatMap (fun m => (List.finRange numAct).filterMap (fun t =>
    if N.enabledB m t then let m' := N.fireResult m t; if isBoundedMarkingB P k m' then some m' else none else none))

/-- Specification of `stepMarkings`. -/
theorem mem_stepMarkings_iff {P numAct : Nat} (N : Net P numAct) (k : Nat) (frontier : List (MS P)) (m' : MS P) :
    Membership.mem (stepMarkings N k frontier) m' <->
      Exists fun m => Exists fun t =>
        Membership.mem frontier m /\ N.Enabled m t /\ m' = N.fireResult m t /\ IsBoundedMarking P k m' := by
  simp only [stepMarkings, List.mem_flatMap, List.mem_filterMap]
  constructor
  . intro h; cases h with | intro m hm => cases hm.2 with | intro t ht =>
      cases hen : N.enabledB m t with
      | false => simp [hen] at ht
      | true =>
          simp only [hen, ite_true] at ht
          cases hbm : isBoundedMarkingB P k (N.fireResult m t) with
          | false => simp [hbm] at ht
          | true =>
              simp only [hbm, ite_true, Option.some.injEq] at ht
              have hmeq : m' = N.fireResult m t := ht.2.symm
              exact Exists.intro m (Exists.intro t (And.intro hm.1 (And.intro ((N.enabledB_eq_true_iff m t).mp hen)
                (And.intro hmeq (by rw [hmeq]; exact of_decide_eq_true hbm)))))
  . intro h; cases h with | intro m hm => cases hm with | intro t ht =>
      refine Exists.intro m (And.intro ht.1 (Exists.intro t (And.intro (List.mem_finRange t) ?_)))
      have hbmB : isBoundedMarkingB P k (N.fireResult m t) = true := by rw [<- ht.2.2.1]; exact decide_eq_true ht.2.2.2
      simp [(N.enabledB_eq_true_iff m t).mpr ht.2.1, hbmB, ht.2.2.1]

/-- Append unseen candidates from `cands` into `(visited, frontier')`. -/
def addFresh {P : Nat} (acc : Prod (List (MS P)) (List (MS P))) (cands : List (MS P)) :
    Prod (List (MS P)) (List (MS P)) :=
  cands.foldl (fun p m' => if Membership.mem p.1 m' then p else (p.1 ++ [m'], p.2 ++ [m'])) acc

/-- Fuel-bounded BFS loop for net reachability markings. -/
def bfsLoop {P numAct : Nat} (N : Net P numAct) (k : Nat) :
    Nat -> List (MS P) -> List (MS P) -> Option (List (MS P))
  | _, vis, [] => some vis
  | 0, _, _ => none
  | fuel + 1, vis, front =>
      let next := addFresh (vis, []) (stepMarkings N k front)
      bfsLoop N k fuel next.1 next.2

/-- Top-level bounded BFS marking enumerator from `N.init`. -/
def bfsMarkings {P numAct : Nat} (N : Net P numAct) (k fuel : Nat) : Option (List (MS P)) :=
  if isBoundedMarkingB P k N.init then bfsLoop N k fuel [N.init] [N.init] else none

/-- Reachability-graph BFS loop invariant. -/
structure BfsInv {P numAct : Nat} (N : Net P numAct) (k : Nat)
    (visited frontier : List (MS P)) : Prop where
  nodup : visited.Nodup
  head_init : Exists fun rest => visited = N.init :: rest
  all_valid : forall m, Membership.mem visited m -> N.Reachable m /\ IsBoundedMarking P k m
  front_sub : forall m, Membership.mem frontier m -> Membership.mem visited m
  expanded_closed : forall m, Membership.mem visited m -> Not (Membership.mem frontier m) ->
    forall t, N.Enabled m t -> IsBoundedMarking P k (N.fireResult m t) ->
      Membership.mem visited (N.fireResult m t)

/-- Accumulator invariant during `addFresh` in a BFS step. -/
structure FreshAccInv {P numAct : Nat} (N : Net P numAct) (k : Nat)
    (vis : List (MS P)) (acc : Prod (List (MS P)) (List (MS P))) : Prop where
  nodup : acc.1.Nodup
  head_init : Exists fun rest => acc.1 = N.init :: rest
  all_valid : forall m, Membership.mem acc.1 m -> N.Reachable m /\ IsBoundedMarking P k m
  front_sub : forall m, Membership.mem acc.2 m -> Membership.mem acc.1 m
  vis_sub : forall m, Membership.mem vis m -> Membership.mem acc.1 m
  front_new : forall m, Membership.mem acc.2 m -> Not (Membership.mem vis m)
  new_in_front : forall m, Membership.mem acc.1 m -> Membership.mem vis m \/ Membership.mem acc.2 m

/-- Base invariant for `[N.init], [N.init]`. -/
theorem bfsInv_base {P numAct : Nat} (N : Net P numAct) (k : Nat)
    (hinit : IsBoundedMarking P k N.init) : BfsInv N k [N.init] [N.init] where
  nodup := List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)
  head_init := Exists.intro [] rfl
  all_valid := fun m hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact And.intro (RedStar.refl N.init) hinit
  front_sub := fun _ hm => hm
  expanded_closed := fun m hm hnot => False.elim (hnot hm)

/-- Step preservation for `addFresh (vis, []) (stepMarkings N k front)`. -/
theorem bfsStep_preserves {P numAct : Nat} (N : Net P numAct) (k : Nat)
    (vis front : List (MS P)) (hinv : BfsInv N k vis front) :
    BfsInv N k (addFresh (vis, []) (stepMarkings N k front)).1
      (addFresh (vis, []) (stepMarkings N k front)).2 /\
    (Not ((addFresh (vis, []) (stepMarkings N k front)).2 = []) ->
      vis.length < (addFresh (vis, []) (stepMarkings N k front)).1.length) := by
  let cands := stepMarkings N k front
  have hcand_val : forall m', Membership.mem cands m' -> N.Reachable m' /\ IsBoundedMarking P k m' := fun m' hm' => by
    cases (mem_stepMarkings_iff N k front m').mp hm' with | intro m hm => cases hm with | intro t ht =>
      have hrm := (hinv.all_valid m (hinv.front_sub m ht.1)).1
      rw [ht.2.2.1]
      exact And.intro (RedStar.tail hrm (Exists.intro t (And.intro ht.2.1 rfl))) (by rw [<- ht.2.2.1]; exact ht.2.2.2)
  have hadd_one : forall (c : MS P) (acc : Prod (List (MS P)) (List (MS P))),
      (N.Reachable c /\ IsBoundedMarking P k c) -> FreshAccInv N k vis acc ->
      FreshAccInv N k vis (if Membership.mem acc.1 c then acc else (acc.1 ++ [c], acc.2 ++ [c])) /\
      Membership.mem (if Membership.mem acc.1 c then acc else (acc.1 ++ [c], acc.2 ++ [c])).1 c := by
    intro c acc hc ha
    cases hmem : decide (Membership.mem acc.1 c) with
    | true =>
        have hc1 := of_decide_eq_true hmem
        have hif : (if Membership.mem acc.1 c then acc else (acc.1 ++ [c], acc.2 ++ [c])) = acc := by simp [hc1]
        rw [hif]; exact And.intro ha hc1
    | false =>
        have hnot := of_decide_eq_false hmem; simp only [hnot, ite_false]
        refine And.intro {
          nodup := List.nodup_append.mpr (And.intro ha.nodup (And.intro
            (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
            (fun _ ha1 _ hb heq => by simp only [List.mem_singleton] at hb; subst hb; rw [heq] at ha1; exact hnot ha1)))
          head_init := by cases ha.head_init with | intro r hr => rw [hr]; exact Exists.intro (r ++ [c]) rfl
          all_valid := fun x hx => by
            cases List.mem_append.mp hx with
            | inl hx1 => exact ha.all_valid x hx1
            | inr hx2 => simp only [List.mem_singleton] at hx2; subst hx2; exact hc
          front_sub := fun x hx => by
            cases List.mem_append.mp hx with
            | inl hx1 => exact List.mem_append.mpr (Or.inl (ha.front_sub x hx1))
            | inr hx2 => exact List.mem_append.mpr (Or.inr hx2)
          vis_sub := fun x hx => List.mem_append.mpr (Or.inl (ha.vis_sub x hx))
          front_new := fun x hx => by
            cases List.mem_append.mp hx with
            | inl hx1 => exact ha.front_new x hx1
            | inr hx2 => simp only [List.mem_singleton] at hx2; subst hx2; exact fun hmv => hnot (ha.vis_sub _ hmv)
          new_in_front := fun x hx => by
            cases List.mem_append.mp hx with
            | inl hx1 =>
                cases ha.new_in_front x hx1 with
                | inl v => exact Or.inl v
                | inr f => exact Or.inr (List.mem_append.mpr (Or.inl f))
            | inr hx2 => exact Or.inr (List.mem_append.mpr (Or.inr hx2))
        } (List.mem_append.mpr (Or.inr List.mem_cons_self))
  have hfold : forall (cs : List (MS P)) (acc : Prod (List (MS P)) (List (MS P))),
      (forall x, Membership.mem cs x -> N.Reachable x /\ IsBoundedMarking P k x) -> FreshAccInv N k vis acc ->
      FreshAccInv N k vis (addFresh acc cs) /\
      (forall x, Membership.mem cs x -> Membership.mem (addFresh acc cs).1 x) := by
    intro cs; induction cs with
    | nil => intro acc _ ha; exact And.intro ha (fun _ hx => False.elim (List.not_mem_nil hx))
    | cons c cs' ih =>
        intro acc hcs ha
        have hstep := hadd_one c acc (hcs c List.mem_cons_self) ha
        have hrec := ih _ (fun x hx => hcs x (List.mem_cons_of_mem c hx)) hstep.1
        refine And.intro hrec.1 (fun x hx => ?_)
        cases List.mem_cons.mp hx with
        | inl hxc =>
            subst hxc
            exact foldl_inv_preserve (fun p => Membership.mem p.1 x)
              (fun p m' => if Membership.mem p.1 m' then p else (p.1 ++ [m'], p.2 ++ [m']))
              (fun p m' hp => by
                cases hdec : decide (Membership.mem p.1 m') with
                | true => simp [of_decide_eq_true hdec, hp]
                | false => simp [of_decide_eq_false hdec, List.mem_append.mpr (Or.inl hp)]) cs' _ hstep.2
        | inr hxcs => exact hrec.2 x hxcs
  have hres := hfold cands (vis, []) hcand_val {
    nodup := hinv.nodup, head_init := hinv.head_init, all_valid := hinv.all_valid
    front_sub := fun _ hm => False.elim (List.not_mem_nil hm), vis_sub := fun _ hm => hm
    front_new := fun _ hm => False.elim (List.not_mem_nil hm), new_in_front := fun _ hm => Or.inl hm }
  refine And.intro {
    nodup := hres.1.nodup, head_init := hres.1.head_init, all_valid := hres.1.all_valid
    front_sub := hres.1.front_sub
    expanded_closed := fun m hm hnot t hen hbm => by
      cases hres.1.new_in_front m hm with
      | inr hfr => exact False.elim (hnot hfr)
      | inl hvis =>
          cases hdec : decide (Membership.mem front m) with
          | true =>
              exact hres.2 _ ((mem_stepMarkings_iff N k front _).mpr (Exists.intro m
                (Exists.intro t (And.intro (of_decide_eq_true hdec) (And.intro hen (And.intro rfl hbm))))))
          | false => exact hres.1.vis_sub _ (hinv.expanded_closed m hvis (of_decide_eq_false hdec) t hen hbm)
  } (fun hne => by
    cases hf : (addFresh (vis, []) cands).2 with
    | nil => exact False.elim (hne hf)
    | cons y _ =>
        have hy1 := hres.1.front_sub y (by rw [hf]; exact List.mem_cons_self)
        have hy0 := hres.1.front_new y (by rw [hf]; exact List.mem_cons_self)
        exact nodup_length_le_of_subset (y :: vis) _ (List.nodup_cons.mpr (And.intro hy0 hinv.nodup)) (fun z hz => by
          cases List.mem_cons.mp hz with | inl hzy => subst hzy; exact hy1 | inr hzv => exact hres.1.vis_sub z hzv))

/-- Soundness of `bfsLoop`: returning `some vis` yields `BfsInv N k vis []`. -/
theorem bfsLoop_sound {P numAct : Nat} (N : Net P numAct) (k fuel : Nat)
    (vis front : List (MS P)) (hinv : BfsInv N k vis front)
    {out : List (MS P)} (hsome : bfsLoop N k fuel vis front = some out) : BfsInv N k out [] := by
  induction fuel generalizing vis front with
  | zero =>
      cases front with
      | nil => simp [bfsLoop] at hsome; subst hsome; exact hinv
      | cons _ _ => simp [bfsLoop] at hsome
  | succ _ ih =>
      cases front with
      | nil => simp [bfsLoop] at hsome; subst hsome; exact hinv
      | cons f fs => simp only [bfsLoop] at hsome; exact ih _ _ (bfsStep_preserves N k vis (f :: fs) hinv).1 hsome

/-- Termination of `bfsLoop`: `(k + 1) ^ P < vis.length + fuel` guarantees `some out`. -/
theorem bfsLoop_terminates {P numAct : Nat} (N : Net P numAct) (k fuel : Nat)
    (vis front : List (MS P)) (hinv : BfsInv N k vis front) (hf : (k + 1) ^ P < vis.length + fuel) :
    Exists fun out : List (MS P) => bfsLoop N k fuel vis front = some out := by
  induction fuel generalizing vis front with
  | zero =>
      have hle := nodup_length_le_of_subset vis (allBoundedMarkings P k) hinv.nodup
        (fun m hm => mem_allBoundedMarkings (hinv.all_valid m hm).2)
      rw [allBoundedMarkings_length] at hle; rw [Nat.add_zero] at hf
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle hf))
  | succ n ih =>
      cases front with
      | nil => exact Exists.intro vis rfl
      | cons f fs =>
          have hround := bfsStep_preserves N k vis (f :: fs) hinv
          cases hnf : (addFresh (vis, []) (stepMarkings N k (f :: fs))).2 with
          | nil => simp only [bfsLoop, hnf]; cases n <;> exact Exists.intro _ rfl
          | cons y ys =>
              have hne : Not ((addFresh (vis, []) (stepMarkings N k (f :: fs))).2 = []) := by
                rw [hnf]; intro h; cases h
              have h1 : vis.length + (n + 1) = (vis.length + 1) + n := by
                rw [Nat.add_assoc, Nat.add_comm n 1, <- Nat.add_assoc]
              rw [h1] at hf
              have hf' := Nat.lt_of_lt_of_le hf (Nat.add_le_add_right (hround.2 hne) n)
              simp only [bfsLoop, hnf]; rw [hnf] at hround; exact ih _ (y :: ys) hround.1 hf'

/-- Build a `FinLTS` reachability graph from a non-empty list of markings whose head is `N.init`. -/
def buildRGFromList {P numAct : Nat} (N : Net P numAct) (ms : List (MS P)) (hne : 0 < ms.length) :
    FinLTS numAct where
  numStates := ms.length
  init := (Fin.mk 0 hne)
  edge := fun q t q' => decide (N.Fires (ms[q]) t (ms[q']))

/-- `buildRGFromList` satisfies `IsReachGraph N` whenever `ms` satisfies `BfsInv N k ms []`. -/
theorem buildRGFromList_isReachGraph {P numAct : Nat} {N : Net P numAct} {k : Nat}
    (hkb : N.IsKBounded k) {ms : List (MS P)} (hinv : BfsInv N k ms []) (hne : 0 < ms.length) :
    IsReachGraph N (buildRGFromList N ms hne) (fun q => ms[q.val]'(q.isLt)) := by
  have hinit0 : ms[0]'hne = N.init := by cases hinv.head_init with | intro _ hrest => simp [hrest]
  have hclosed : forall q : Fin ms.length, forall t M', N.Fires (ms[q.val]) t M' ->
      Exists fun q' : Fin ms.length => ms[q'.val] = M' := fun q t M' hfire => by
    have hm := List.getElem_mem q.isLt
    have hfr : M' = N.fireResult (ms[q.val]'q.isLt) t := hfire.2
    have hmem' := hinv.expanded_closed _ hm List.not_mem_nil t hfire.1 (fun p => by
      rw [<- hfr]; exact hkb M' (RedStar.tail (hinv.all_valid _ hm).1 (Exists.intro t hfire)) p)
    rw [<- hfr] at hmem'
    cases List.mem_iff_getElem.mp hmem' with | intro idx hidx => exact Exists.intro (Fin.mk idx hidx.1) hidx.2
  have hinj : forall q1 q2 : Fin ms.length, ms[q1.val] = ms[q2.val] -> q1 = q2 :=
    fun q1 q2 heq => Fin.ext (list_get_inj_of_nodup hinv.nodup q1.isLt q2.isLt heq)
  refine {
    init_eq := hinit0, all_reachable := fun q => (hinv.all_valid (ms[q.val]'q.isLt) (List.getElem_mem _)).1
    mark_inj := hinj
    step_iff := fun q t q' => by
      change decide (N.Fires (ms[q.val]'q.isLt) t (ms[q'.val]'q'.isLt)) = true <->
        N.Fires (ms[q.val]'q.isLt) t (ms[q'.val]'q'.isLt)
      exact decide_eq_true_iff
    closed_fires := hclosed
    totally_reachable := by
      have hreach_q : forall M, N.Reachable M -> Exists fun q : Fin ms.length =>
          ms[q.val] = M /\ (buildRGFromList N ms hne).Reachable (Fin.mk 0 hne) q := fun M hM => by
        induction hM with
        | refl => exact Exists.intro (Fin.mk 0 hne) (And.intro hinit0 (RedStar.refl _))
        | tail _ hstep ih =>
            cases ih with | intro q hq => cases hstep with | intro t ht =>
              rw [<- hq.1] at ht
              cases hclosed q t _ ht with | intro q' hq' =>
                have hs : (buildRGFromList N ms hne).Step q t q' := by
                  change decide (N.Fires (ms[q.val]'q.isLt) t (ms[q'.val]'q'.isLt)) = true
                  rw [decide_eq_true_iff, hq']; exact ht
                exact Exists.intro q' (And.intro hq' (RedStar.tail hq.2 (Exists.intro t hs)))
      intro q; cases hreach_q (ms[q.val]'q.isLt) (hinv.all_valid _ (List.getElem_mem _)).1 with
      | intro q' hq' => rw [<- hinj q' q hq'.1]; exact hq'.2
  }

/-- Canonical marking list produced by exact-fuel bounded BFS (`default = [N.init]`). -/
def bfsExactList {P numAct : Nat} (N : Net P numAct) (k : Nat) : List (MS P) :=
  (bfsMarkings N k ((k + 1) ^ P + 1)).getD [N.init]

/-- `bfsExactList` is non-empty and satisfies `BfsInv N k _ []` whenever `N.IsKBounded k`. -/
theorem bfsExactList_inv {P numAct : Nat} (N : Net P numAct) (k : Nat) (hkb : N.IsKBounded k) :
    BfsInv N k (bfsExactList N k) [] := by
  have hinitB : IsBoundedMarking P k N.init := fun p => hkb N.init (RedStar.refl N.init) p
  have hlt : (k + 1) ^ P < ([N.init] : List (MS P)).length + ((k + 1) ^ P + 1) := by
    simp only [List.length_singleton]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ 1)
  cases bfsLoop_terminates N k ((k + 1) ^ P + 1) [N.init] [N.init] (bfsInv_base N k hinitB) hlt with
  | intro ms hms =>
      have hinv := bfsLoop_sound N k ((k + 1) ^ P + 1) [N.init] [N.init] (bfsInv_base N k hinitB) hms
      have heq : bfsExactList N k = ms := by
        unfold bfsExactList bfsMarkings isBoundedMarkingB; rw [decide_eq_true hinitB]; simp [hms]
      rw [heq]; exact hinv

/-- Positivity of `(bfsExactList N k).length` when `N.IsKBounded k`. -/
theorem bfsExactList_length_pos {P numAct : Nat} (N : Net P numAct) (k : Nat) (hkb : N.IsKBounded k) :
    0 < (bfsExactList N k).length := by
  cases (bfsExactList_inv N k hkb).head_init with | intro _ h => rw [h]; exact Nat.zero_lt_succ _

/-- Canonical `k`-bounded reachability graph `RG(N)` as a `FinLTS`. -/
def rgOfNet {P numAct : Nat} (N : Net P numAct) (k : Nat) (hkb : N.IsKBounded k) : FinLTS numAct :=
  buildRGFromList N (bfsExactList N k) (bfsExactList_length_pos N k hkb)

/-- Marking map associated with `rgOfNet N k hkb`. -/
def rgOfNetMark {P numAct : Nat} (N : Net P numAct) (k : Nat) (hkb : N.IsKBounded k) :
    Fin (rgOfNet N k hkb).numStates -> MS P :=
  fun q => (bfsExactList N k)[q.val]'(q.isLt)

/-- `rgOfNet N k hkb` satisfies `IsReachGraph N`. -/
theorem rgOfNet_isReachGraph {P numAct : Nat} (N : Net P numAct) (k : Nat) (hkb : N.IsKBounded k) :
    IsReachGraph N (rgOfNet N k hkb) (rgOfNetMark N k hkb) :=
  buildRGFromList_isReachGraph hkb (bfsExactList_inv N k hkb) (bfsExactList_length_pos N k hkb)

/-- Fast computable reachability-graph builder parameterized by an explicit fuel budget. -/
def rgOfNetFast? {P numAct : Nat} (N : Net P numAct) (k fuel : Nat) : Option (FinLTS numAct) :=
  match bfsMarkings N k fuel with
  | none => none
  | some ms => if hne : 0 < ms.length then some (buildRGFromList N ms hne) else none

/-- Any fast BFS reachability graph returned by `rgOfNetFast?` is isomorphic to `rgOfNet`. -/
theorem rgOfNetFast?_iso {P numAct : Nat} {N : Net P numAct} {k fuel : Nat}
    (hkb : N.IsKBounded k) {rg : FinLTS numAct} (hfast : rgOfNetFast? N k fuel = some rg) :
    LTSIso rg (rgOfNet N k hkb) := by
  unfold rgOfNetFast? at hfast
  cases hm : bfsMarkings N k fuel with
  | none => simp [hm] at hfast
  | some ms =>
      simp only [hm] at hfast
      cases hne : decide (0 < ms.length) with
      | false => simp [of_decide_eq_false hne] at hfast
      | true =>
          have hpos : 0 < ms.length := of_decide_eq_true hne
          simp only [hpos, dite_true, Option.some.injEq] at hfast; subst hfast
          unfold bfsMarkings isBoundedMarkingB at hm
          have hinitB : IsBoundedMarking P k N.init := fun p => hkb N.init (RedStar.refl N.init) p
          rw [decide_eq_true hinitB] at hm; simp only [ite_true] at hm
          have hinv := bfsLoop_sound N k fuel [N.init] [N.init] (bfsInv_base N k hinitB) hm
          exact isReachGraph_unique_iso (buildRGFromList_isReachGraph hkb hinv hpos) (rgOfNet_isReachGraph N k hkb)

/-- An LTS `A` is `k`-bounded Petri net solvable if some `k`-bounded `Net` solves it (`Def. 4`). -/
def IsKBoundedSolvable {numAct : Nat} (A : FinLTS numAct) (k : Nat) : Prop :=
  Exists fun P : Nat => Exists fun N : Net P numAct => Exists fun hkb : N.IsKBounded k => LTSIso A (rgOfNet N k hkb)

/-- General marking-bijection bridge yielding `IsKBounded` and `LTSIso rg1 rg2`. -/
theorem net_iso_of_marking_map {P1 P2 numAct k : Nat} {N1 : Net P1 numAct} {N2 : Net P2 numAct}
    (hkb1 : N1.IsKBounded k) (lift : MS P1 -> MS P2) (hinit : lift N1.init = N2.init)
    (hfwd : forall M t M', N1.Reachable M -> N1.Fires M t M' -> N2.Fires (lift M) t (lift M'))
    (hbwd : forall M t M2, N1.Reachable M -> N2.Fires (lift M) t M2 ->
      Exists fun M' => N1.Fires M t M' /\ M2 = lift M')
    (hinj : forall M1 M2, N1.Reachable M1 -> N1.Reachable M2 -> lift M1 = lift M2 -> M1 = M2)
    (hbd2 : forall M, N1.Reachable M -> IsBoundedMarking P2 k (lift M)) :
    Exists fun hkb2 : N2.IsKBounded k => LTSIso (rgOfNet N1 k hkb1) (rgOfNet N2 k hkb2) := by
  have hcov2 : forall M2, N2.Reachable M2 -> Exists fun M1 => N1.Reachable M1 /\ M2 = lift M1 := fun M2 hM2 => by
    induction hM2 with
    | refl => exact Exists.intro N1.init (And.intro (RedStar.refl N1.init) hinit.symm)
    | tail _ hstep ih =>
        cases ih with | intro M1 hM1 => cases hstep with | intro t ht =>
          rw [hM1.2] at ht
          cases hbwd M1 t _ hM1.1 ht with | intro M' hM' =>
            exact Exists.intro M' (And.intro (RedStar.tail hM1.1 (Exists.intro t hM'.1)) hM'.2)
  have hkb2 : N2.IsKBounded k := fun M2 hM2 p2 => by
    cases hcov2 M2 hM2 with | intro M1 hM1 => rw [hM1.2]; exact hbd2 M1 hM1.1 p2
  have hlift_reach : forall M1, N1.Reachable M1 -> N2.Reachable (lift M1) := fun M1 hM1 => by
    induction hM1 with
    | refl => rw [hinit]; exact RedStar.refl N2.init
    | @tail M1 _ hM1 hs ih =>
        cases hs with | intro t ht => exact RedStar.tail ih (Exists.intro t (hfwd M1 t _ hM1 ht))
  have hrg1 := rgOfNet_isReachGraph N1 k hkb1; have hrg2 := rgOfNet_isReachGraph N2 k hkb2
  have hp1 := lem5_rg_properties hrg1; have hp2 := lem5_rg_properties hrg2
  have h12 : LTSLeq (rgOfNet N1 k hkb1) (rgOfNet N2 k hkb2) := by
    let f : Fin (rgOfNet N1 k hkb1).numStates -> Fin (rgOfNet N2 k hkb2).numStates := fun q1 =>
      chooseFin _ (fun q2 => decide (rgOfNetMark N2 k hkb2 q2 = lift (rgOfNetMark N1 k hkb1 q1)))
        (rgOfNet N2 k hkb2).init
    have hf_eq : forall q1, rgOfNetMark N2 k hkb2 (f q1) = lift (rgOfNetMark N1 k hkb1 q1) := fun q1 => by
      cases isReachGraph_covers_reachable hrg2 (hlift_reach _ (hrg1.all_reachable q1)) with
      | intro q2 hq2 => dsimp only [f]; exact chooseFin_eq_of_exists (rgOfNetMark N2 k hkb2) _ _ (Exists.intro q2 hq2)
    refine Exists.intro f (And.intro (hrg2.mark_inj _ _ (by rw [hf_eq, hrg1.init_eq, hrg2.init_eq, hinit])) ?_)
    intro q1 t q1' hs
    have hf' := hfwd _ t _ (hrg1.all_reachable q1) ((hrg1.step_iff q1 t q1').mp hs)
    rw [<- hf_eq q1, <- hf_eq q1'] at hf'; exact (hrg2.step_iff (f q1) t (f q1')).mpr hf'
  have h21 : LTSLeq (rgOfNet N2 k hkb2) (rgOfNet N1 k hkb1) := by
    let g : Fin (rgOfNet N2 k hkb2).numStates -> Fin (rgOfNet N1 k hkb1).numStates := fun q2 =>
      chooseFin _ (fun q1 => decide (lift (rgOfNetMark N1 k hkb1 q1) = rgOfNetMark N2 k hkb2 q2))
        (rgOfNet N1 k hkb1).init
    have hg_eq : forall q2, lift (rgOfNetMark N1 k hkb1 (g q2)) = rgOfNetMark N2 k hkb2 q2 := fun q2 => by
      cases hcov2 (rgOfNetMark N2 k hkb2 q2) (hrg2.all_reachable q2) with | intro M1 hM1 =>
        cases isReachGraph_covers_reachable hrg1 hM1.1 with | intro q1 hq1 =>
          dsimp only [g]
          exact chooseFin_eq_of_exists (fun q1 => lift (rgOfNetMark N1 k hkb1 q1)) _ _
            (Exists.intro q1 (by rw [hq1, <- hM1.2]))
    refine Exists.intro g (And.intro (hrg1.mark_inj _ _ (hinj _ _ (hrg1.all_reachable _)
      (hrg1.all_reachable _) (by rw [hg_eq, hrg2.init_eq, hrg1.init_eq, hinit]))) ?_)
    intro q2 t q2' hs
    have hf2 := (hrg2.step_iff q2 t q2').mp hs; rw [<- hg_eq q2, <- hg_eq q2'] at hf2
    cases hbwd _ t _ (hrg1.all_reachable (g q2)) hf2 with | intro M' hM' =>
      have hmeq := hinj _ _ (hrg1.all_reachable (g q2'))
        (RedStar.tail (hrg1.all_reachable (g q2)) (Exists.intro t hM'.1)) hM'.2
      rw [<- hmeq] at hM'; exact (hrg1.step_iff (g q2) t (g q2')).mpr hM'.1
  exact Exists.intro hkb2 (lem3_lts_antisymm_iso hp1.1 hp1.2 hp2.1 hp2.2 h12 h21)

/-- Canonical bounded place profile `(init, pre/post per transition)` for `Lemma 6`. -/
abbrev PlaceProfile (k numAct : Nat) : Type :=
  Prod (Fin (k + 1)) (Fin numAct -> Prod (Fin (k + 2)) (Fin (k + 1)))

/-- Enumerate all arc functions `Fin numAct -> Prod (Fin (k + 2)) (Fin (k + 1))`. -/
def allArcMaps (k : Nat) : (numAct : Nat) -> List (Fin numAct -> Prod (Fin (k + 2)) (Fin (k + 1)))
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (List.finRange (k + 2)).flatMap (fun pr =>
        (List.finRange (k + 1)).flatMap (fun po =>
          (allArcMaps k n).map (fun tail => Fin.cases (pr, po) tail)))

/-- Completeness of `allArcMaps k numAct`. -/
theorem mem_allArcMaps (k numAct : Nat)
    (f : Fin numAct -> Prod (Fin (k + 2)) (Fin (k + 1))) : Membership.mem (allArcMaps k numAct) f := by
  induction numAct with
  | zero => simp only [allArcMaps, List.mem_singleton]; exact funext (fun i => Fin.elim0 i)
  | succ _ ih =>
      simp only [allArcMaps, List.mem_flatMap, List.mem_map]
      refine Exists.intro (f 0).1 (And.intro (List.mem_finRange _)
        (Exists.intro (f 0).2 (And.intro (List.mem_finRange _)
          (Exists.intro (fun i => f i.succ) (And.intro (ih _) ?_)))))
      funext i; cases i using Fin.cases <;> rfl

/-- Finite list of all `PlaceProfile k numAct` values. -/
def allProfiles (k numAct : Nat) : List (PlaceProfile k numAct) :=
  (List.finRange (k + 1)).flatMap (fun iv => (allArcMaps k numAct).map (fun am => (iv, am)))

/-- Completeness of `allProfiles`: every `PlaceProfile k numAct` belongs to `allProfiles`. -/
theorem mem_allProfiles (k numAct : Nat) (prof : PlaceProfile k numAct) :
    Membership.mem (allProfiles k numAct) prof := by
  simp only [allProfiles, List.mem_flatMap, List.mem_map]
  exact Exists.intro prof.1 (And.intro (List.mem_finRange _)
    (Exists.intro prof.2 (And.intro (mem_allArcMaps k numAct prof.2) rfl)))

/-- Canonical Petri net determined by a boolean mask over `allProfiles k numAct`. -/
def netOfMask (k numAct : Nat) (mask : Fin (allProfiles k numAct).length -> Bool) :
    Net (allProfiles k numAct).length numAct where
  init := fun i => if mask i then ((allProfiles k numAct)[i]).1.val else 0
  pre := fun t i => if mask i then (((allProfiles k numAct)[i]).2 t).1.val else 0
  post := fun t i => if mask i then (((allProfiles k numAct)[i]).2 t).2.val else 0

/-- **Lemma 6 (Finitely Many `k`-Bounded Reachability Graphs):** Any `k`-bounded Petri net `N`
has its reachability graph isomorphic to `rgOfNet (netOfMask k numAct mask) k` for some mask. -/
theorem lem6_finite_kBounded_rgs {P numAct k : Nat} (_ : 0 < k) (N : Net P numAct)
    (hkb : N.IsKBounded k) :
    Exists fun mask : Fin (allProfiles k numAct).length -> Bool =>
      Exists fun hkb' : (netOfMask k numAct mask).IsKBounded k =>
        LTSIso (rgOfNet N k hkb) (rgOfNet (netOfMask k numAct mask) k hkb') := by
  let clampProf (p : Fin P) : PlaceProfile k numAct :=
    ((Fin.mk (N.init p) (Nat.lt_succ_of_le (hkb N.init (RedStar.refl N.init) p))), fun t =>
      if h : N.pre t p <= k /\ N.post t p <= k then
        ((Fin.mk (N.pre t p) (Nat.lt_succ_of_le (Nat.le_trans h.1 (Nat.le_succ k)))),
         (Fin.mk (N.post t p) (Nat.lt_succ_of_le h.2)))
      else ((Fin.mk (k + 1) (Nat.lt_succ_self (k + 1))), (Fin.mk 0 (Nat.zero_lt_succ k))))
  let mask : Fin (allProfiles k numAct).length -> Bool := fun i =>
    (List.finRange P).any (fun p => decide (clampProf p = (allProfiles k numAct)[i]))
  let N' := netOfMask k numAct mask
  let witnessP (i : Fin (allProfiles k numAct).length) : Option (Fin P) :=
    (List.finRange P).find? (fun p => decide (clampProf p = (allProfiles k numAct)[i]))
  let lift (M : MS P) : MS (allProfiles k numAct).length := fun i =>
    match witnessP i with | some p => M p | none => 0
  have hwit_some : forall i p, witnessP i = some p -> mask i = true /\ clampProf p = (allProfiles k numAct)[i] :=
    fun i p hw => let hp := of_decide_eq_true (list_find?_some_mem_pred hw).2; And.intro
      ((list_any_eq_true_iff _ _).mpr (Exists.intro p (And.intro (List.mem_finRange p) (decide_eq_true hp)))) hp
  have hwit_none : forall i, witnessP i = none -> mask i = false := fun i hw => by
    unfold mask
    cases hm : (List.finRange P).any (fun p => decide (clampProf p = (allProfiles k numAct)[i])) with
    | false => rfl
    | true =>
        cases (list_any_eq_true_iff _ _).mp hm with | intro p hp =>
          have hbad := List.find?_eq_none.mp hw p hp.1; rw [hp.2] at hbad; exact False.elim (hbad rfl)
  have hprof_of_p : forall p : Fin P,
      Exists fun i : Fin (allProfiles k numAct).length => clampProf p = (allProfiles k numAct)[i] /\ mask i = true :=
    fun p => by
      cases List.mem_iff_getElem.mp (mem_allProfiles k numAct (clampProf p)) with | intro idx hidx =>
        exact Exists.intro (Fin.mk idx hidx.1) (And.intro hidx.2.symm ((list_any_eq_true_iff _ _).mpr
          (Exists.intro p (And.intro (List.mem_finRange p) (decide_eq_true hidx.2.symm)))))
  have hsame_prof : forall M : MS P, N.Reachable M ->
      forall p1 p2 : Fin P, clampProf p1 = clampProf p2 -> M p1 = M p2 := fun M hM => by
    induction hM with
    | refl => intro p1 p2 heq; exact congrArg (fun x => x.1.val) heq
    | @tail y z hM1 hstep ih =>
        intro p1 p2 heq
        cases hstep with | intro t ht =>
          have hM2 := RedStar.tail hM1 (Exists.intro t ht)
          have hle1 : N.pre t p1 <= k /\ N.post t p1 <= k := And.intro (Nat.le_trans (ht.1 p1) (hkb _ hM1 p1))
            (by have h := hkb _ hM2 p1; rw [ht.2] at h; exact Nat.le_trans (Nat.le_add_left _ _) h)
          have hle2 : N.pre t p2 <= k /\ N.post t p2 <= k := And.intro (Nat.le_trans (ht.1 p2) (hkb _ hM1 p2))
            (by have h := hkb _ hM2 p2; rw [ht.2] at h; exact Nat.le_trans (Nat.le_add_left _ _) h)
          have ham := congrArg (fun x => x.2 t) heq; simp only [clampProf, hle1, hle2, and_self, dite_true] at ham
          have hpre_eq : N.pre t p1 = N.pre t p2 := congrArg (fun w => w.1.val) ham
          have hpost_eq : N.post t p1 = N.post t p2 := congrArg (fun w => w.2.val) ham
          rw [ht.2]; dsimp only [Net.fireResult, LomazovaBJ22.fireResult, msAdd, msSub, toLomazova]
          rw [ih p1 p2 heq, hpre_eq, hpost_eq]
  have hplace_at : forall M M' t i, N.Reachable M -> N.Fires M t M' ->
      lift M' i = N'.fireResult (lift M) t i /\
      (N'.pre t i <= lift M i <-> match witnessP i with | some p => N.pre t p <= M p | none => True) := by
    intro M M' t i hM hf; have hM' := RedStar.tail hM (Exists.intro t hf)
    dsimp only [lift, N', netOfMask, Net.fireResult, LomazovaBJ22.fireResult, msAdd, msSub, toLomazova]
    cases hw : witnessP i with
    | none => have hm0 := hwit_none i hw; simp [hm0]
    | some p =>
        have hwp := hwit_some i p hw
        have hle : N.pre t p <= k /\ N.post t p <= k := And.intro (Nat.le_trans (hf.1 p) (hkb M hM p))
          (by have h := hkb M' hM' p; rw [hf.2] at h; exact Nat.le_trans (Nat.le_add_left _ _) h)
        simp only [hwp.1, ite_true, <- hwp.2, clampProf, hle]
        exact And.intro (congrFun hf.2 p) Iff.rfl
  have hinit_eq : lift N.init = N'.init := funext fun i => by
    unfold lift N' netOfMask
    cases hw : witnessP i with
    | none => simp [hwit_none i hw]
    | some p => have hwp := hwit_some i p hw; simp [hwp.1, <- hwp.2, clampProf]
  have hfwd : forall M t M', N.Reachable M -> N.Fires M t M' -> N'.Fires (lift M) t (lift M') := fun M t M' hM hf =>
    And.intro (fun i => (hplace_at M M' t i hM hf).2.mpr
      (by cases witnessP i with | none => trivial | some p => exact hf.1 p))
      (funext fun i => (hplace_at M M' t i hM hf).1)
  have hbwd : forall M t M2, N.Reachable M -> N'.Fires (lift M) t M2 ->
      Exists fun M' => N.Fires M t M' /\ M2 = lift M' := by
    intro M t M2 hM hf2
    have hen : N.Enabled M t := fun p => by
      cases hprof_of_p p with | intro i hi =>
        have hi_le := hf2.1 i
        have hm_eq : lift M i = M p := by
          unfold lift; cases hw : witnessP i with
          | none => have hm := hwit_none i hw; rw [hi.2] at hm; cases hm
          | some p0 => exact hsame_prof M hM p0 p (by rw [(hwit_some i p0 hw).2, hi.1])
        have hlim : N'.pre t i <= k := by rw [hm_eq] at hi_le; exact Nat.le_trans hi_le (hkb M hM p)
        have hpre_eq : N'.pre t i = N.pre t p := by
          unfold N' netOfMask at hlim |-; simp only [hi.2, ite_true] at hlim |-; rw [<- hi.1] at hlim |-
          cases hdec : decide (N.pre t p <= k /\ N.post t p <= k) with
          | true => simp [clampProf, of_decide_eq_true hdec]
          | false =>
              simp [clampProf, of_decide_eq_false hdec] at hlim
              exact False.elim (Nat.not_lt_of_le hlim (Nat.lt_succ_self k))
        rw [<- hpre_eq, <- hm_eq]; exact hi_le
    refine Exists.intro (N.fireResult M t) (And.intro (And.intro hen rfl) ?_)
    rw [hf2.2]; funext i; exact ((hplace_at M (N.fireResult M t) t i hM (And.intro hen rfl)).1).symm
  have hinj : forall M1 M2, N.Reachable M1 -> N.Reachable M2 -> lift M1 = lift M2 -> M1 = M2 := fun M1 M2 h1 h2 heq =>
    funext fun p => by
      cases hprof_of_p p with | intro i hi =>
        have hi_eq := congrFun heq i; unfold lift at hi_eq
        cases hw : witnessP i with
        | none => have hf := hwit_none i hw; rw [hi.2] at hf; cases hf
        | some p0 =>
            have hce : clampProf p0 = clampProf p := by rw [(hwit_some i p0 hw).2, hi.1]
            simp only [hw] at hi_eq; rw [<- hsame_prof M1 h1 p0 p hce, <- hsame_prof M2 h2 p0 p hce, hi_eq]
  have hbd2 : forall M, N.Reachable M -> IsBoundedMarking (allProfiles k numAct).length k (lift M) := fun M hM i => by
    unfold lift; cases witnessP i with | none => exact Nat.zero_le k | some p => exact hkb M hM p
  exact Exists.intro mask (net_iso_of_marking_map hkb lift hinit_eq hfwd hbwd hinj hbd2)

end Net

/-! ## Section 4: `k`-Bounded Regions and Saturated Net `SN_k(A)` (`Def. 7, 9`, `Lem. 8, 10`, `Thm. 11`) -/

/-- A `k`-bounded region of finite LTS `A` (`Def. 7`): a map `r : Q_A -> {0, ..., k}` assigning
equal gradient `r(q') - r(q)` to all edges sharing the same action label `a`. -/
def IsRegion {numAct : Nat} (A : FinLTS numAct) (k : Nat) (r : Fin A.numStates -> Nat) : Prop :=
  (forall q : Fin A.numStates, r q <= k) /\
    forall (a : Fin numAct) (q1 q1' q2 q2' : Fin A.numStates),
      A.Step q1 a q1' -> A.Step q2 a q2' ->
      (r q1' : Int) - (r q1 : Int) = (r q2' : Int) - (r q2 : Int)

/-- Computable decidability of `IsRegion A k r`. -/
instance instDecidableIsRegion {numAct : Nat} (A : FinLTS numAct) (k : Nat)
    (r : Fin A.numStates -> Nat) : Decidable (IsRegion A k r) :=
  let _ : Decidable (forall q : Fin A.numStates, r q <= k) :=
    decForallFin A.numStates _ (fun _ => inferInstance)
  let _ : Decidable (forall a q1 q1' q2 q2', A.Step q1 a q1' -> A.Step q2 a q2' ->
      (r q1' : Int) - (r q1 : Int) = (r q2' : Int) - (r q2 : Int)) :=
    decForallFin numAct _ (fun _ =>
      decForallFin A.numStates _ (fun _ =>
        decForallFin A.numStates _ (fun _ =>
          decForallFin A.numStates _ (fun _ =>
            decForallFin A.numStates _ (fun _ => inferInstance)))))
  inferInstanceAs (Decidable ((forall q, r q <= k) /\ _))

/-- A `k`-bounded region `r` is minimal (`Sec. 6`) if `r != 0` and no nonzero region `r' <= r`
differs from `r`. -/
def IsMinimalRegion {numAct : Nat} (A : FinLTS numAct) (k : Nat) (r : Fin A.numStates -> Nat) : Prop :=
  IsRegion A k r /\ (Exists fun q => 0 < r q) /\ forall r' : Fin A.numStates -> Nat,
    IsRegion A k r' -> (Exists fun q => 0 < r' q) -> (forall q, r' q <= r q) -> forall q, r' q = r q

/-- **Lemma 8 (Region Pullback):** Pulling back a `k`-bounded region `r` of `B` along an LTS
homomorphism `f : A -> B` yields a `k`-bounded region `r o f` of `A`. -/
theorem lem8_region_pullback {numAct : Nat} {A B : FinLTS numAct} {k : Nat}
    {f : Fin A.numStates -> Fin B.numStates} (hf : FinLTS.LTSHom A B f)
    {r : Fin B.numStates -> Nat} (hr : IsRegion B k r) : IsRegion A k (fun q => r (f q)) :=
  And.intro (fun q => hr.1 (f q)) (fun a q1 q1' q2 q2' h1 h2 =>
    hr.2 a (f q1) (f q1') (f q2) (f q2') (hf.2 q1 a q1' h1) (hf.2 q2 a q2' h2))

/-- Complement region `r'(q) = k - r(q)` used in `Lemma 10`. -/
def complementRegion {numAct : Nat} (A : FinLTS numAct) (k : Nat)
    (r : Fin A.numStates -> Nat) : Fin A.numStates -> Nat := fun q => k - r q

/-- The complement `r'(q) = k - r(q)` of a `k`-bounded region is a `k`-bounded region. -/
theorem isRegion_complement {numAct : Nat} (A : FinLTS numAct) (k : Nat)
    {r : Fin A.numStates -> Nat} (hr : IsRegion A k r) : IsRegion A k (complementRegion A k r) := by
  refine And.intro (fun q => Nat.sub_le k (r q)) (fun a q1 q1' q2 q2' h1 h2 => ?_)
  dsimp only [complementRegion]
  rw [int_complement_diff (hr.1 q1) (hr.1 q1'), int_complement_diff (hr.1 q2) (hr.1 q2')]
  exact congrArg Neg.neg (hr.2 a q1 q1' q2 q2' h1 h2)

/-- Active-action predicate (`Def. 7` guard): action `a` labels at least one edge of `A`. -/
def IsActiveAct {numAct : Nat} (A : FinLTS numAct) (a : Fin numAct) : Prop :=
  Exists fun q : Fin A.numStates => Exists fun q' : Fin A.numStates => A.Step q a q'

/-- Computable boolean test for `IsActiveAct A a`. -/
def isActiveActB {numAct : Nat} (A : FinLTS numAct) (a : Fin numAct) : Bool :=
  (List.finRange A.numStates).any (fun q => (List.finRange A.numStates).any (fun q' => A.edge q a q'))

/-- Reflection between `isActiveActB A a` and `IsActiveAct A a`. -/
theorem isActiveActB_eq_true_iff {numAct : Nat} (A : FinLTS numAct) (a : Fin numAct) :
    isActiveActB A a = true <-> IsActiveAct A a := by
  unfold isActiveActB IsActiveAct; rw [list_any_eq_true_iff]; constructor
  . intro h; cases h with | intro q hq =>
      have hq2 := (list_any_eq_true_iff _ _).mp hq.2
      cases hq2 with | intro q' hq' => exact Exists.intro q (Exists.intro q' hq'.2)
  . intro h; cases h with | intro q hq => cases hq with | intro q' hq' =>
      exact Exists.intro q (And.intro (List.mem_finRange q)
        ((list_any_eq_true_iff _ _).mpr (Exists.intro q' (And.intro (List.mem_finRange q') hq'))))

/-- List of all edges `(q, a, q')` in `A`. -/
def allEdgesList {numAct : Nat} (A : FinLTS numAct) :
    List (Prod (Fin A.numStates) (Prod (Fin numAct) (Fin A.numStates))) :=
  (List.finRange A.numStates).flatMap (fun q =>
    (List.finRange numAct).flatMap (fun a =>
      (List.finRange A.numStates).filterMap (fun q' =>
        if A.edge q a q' then some (q, a, q') else none)))

/-- Membership iff for `allEdgesList`. -/
theorem mem_allEdgesList_iff {numAct : Nat} (A : FinLTS numAct)
    (q : Fin A.numStates) (a : Fin numAct) (q' : Fin A.numStates) :
    Membership.mem (allEdgesList A) (q, a, q') <-> A.Step q a q' := by
  simp only [allEdgesList, List.mem_flatMap, List.mem_filterMap]
  constructor
  . intro h
    cases h with | intro x hx => cases hx.2 with | intro act hact => cases hact.2 with | intro y hy =>
      cases hed : A.edge x act y with
      | false => simp [hed] at hy
      | true => simp only [hed, ite_true, Option.some.injEq] at hy; cases hy.2; exact hed
  . intro hs
    refine Exists.intro q (And.intro (List.mem_finRange q)
      (Exists.intro a (And.intro (List.mem_finRange a)
        (Exists.intro q' (And.intro (List.mem_finRange q') ?_)))))
    simp [FinLTS.Step] at hs
    simp [hs]

/-- Gradient `\Delta_r(a) = r(q') - r(q)` of action `a` (`Def. 7`; `0` when inactive). -/
def gradInt {numAct : Nat} (A : FinLTS numAct) (r : Fin A.numStates -> Nat) (a : Fin numAct) :
    Int :=
  match (allEdgesList A).find? (fun e => decide (e.2.1 = a)) with
  | some (q, _, q') => (r q' : Int) - (r q : Int)
  | none => 0

/-- On any edge `q -a-> q'`, `gradInt A r a = r(q') - r(q)` for any region `r`. -/
theorem gradInt_eq_of_step {numAct : Nat} {A : FinLTS numAct} {k : Nat}
    {r : Fin A.numStates -> Nat} (hr : IsRegion A k r)
    {q q' : Fin A.numStates} {a : Fin numAct} (hs : A.Step q a q') :
    gradInt A r a = (r q' : Int) - (r q : Int) := by
  unfold gradInt
  cases hfind : (allEdgesList A).find? (fun e => decide (e.2.1 = a)) with
  | none =>
      have hbad := List.find?_eq_none.mp hfind (q, a, q') ((mem_allEdgesList_iff A q a q').mpr hs)
      simp at hbad
  | some e =>
      have hmem := list_find?_some_mem_pred hfind
      have he : A.Step e.1 e.2.1 e.2.2 := (mem_allEdgesList_iff A e.1 e.2.1 e.2.2).mp hmem.1
      have ha : e.2.1 = a := of_decide_eq_true hmem.2
      rw [ha] at he
      exact hr.2 a e.1 e.2.2 q q' he hs

/-- Gradient of the complement region `k - r` negates `gradInt A r a`. -/
theorem gradInt_complement {numAct : Nat} (A : FinLTS numAct) (k : Nat)
    {r : Fin A.numStates -> Nat} (hr : IsRegion A k r) (a : Fin numAct) :
    gradInt A (complementRegion A k r) a = -(gradInt A r a) := by
  unfold gradInt
  cases hfind : (allEdgesList A).find? (fun e => decide (e.2.1 = a)) with
  | none => simp
  | some e =>
      have hmem := (list_find?_some_mem_pred hfind).1
      have _ : A.Step e.1 e.2.1 e.2.2 := (mem_allEdgesList_iff A e.1 e.2.1 e.2.2).mp hmem
      dsimp only [complementRegion]
      exact int_complement_diff (hr.1 e.1) (hr.1 e.2.2)

/-- Minimum source region value `\mu_r(a) = min { r(q) | q -a-> }` (`Def. 7`). -/
def muNat {numAct : Nat} (A : FinLTS numAct) (r : Fin A.numStates -> Nat) (a : Fin numAct)
    (k : Nat) : Nat :=
  listMinFilter (fun e => decide (e.2.1 = a)) (fun e => r e.1) (allEdgesList A) k

/-- For any edge `q -a-> q'` and region `r`, `muNat A r a k <= r q`. -/
theorem muNat_le_of_step {numAct : Nat} {A : FinLTS numAct} {k : Nat}
    {r : Fin A.numStates -> Nat} (_ : forall q, r q <= k)
    {q q' : Fin A.numStates} {a : Fin numAct} (hs : A.Step q a q') :
    muNat A r a k <= r q := by
  unfold muNat
  exact listMinFilter_le_mem (fun e => decide (e.2.1 = a)) (fun e => r e.1) (allEdgesList A) k
    ((mem_allEdgesList_iff A q a q').mpr hs) (decide_eq_true rfl)

/-- Whenever `a` is active in `A` and `r <= k`, `muNat A r a k` is attained at some `a`-edge. -/
theorem muNat_attained {numAct : Nat} {A : FinLTS numAct} {k : Nat}
    {r : Fin A.numStates -> Nat} (hr : forall q, r q <= k) {a : Fin numAct}
    (hact : IsActiveAct A a) :
    Exists fun q0 : Fin A.numStates => Exists fun q0' : Fin A.numStates =>
      A.Step q0 a q0' /\ muNat A r a k = r q0 := by
  cases listMinFilter_dichotomy (fun e => decide (e.2.1 = a)) (fun e => r e.1) (allEdgesList A) k with
  | inr hex =>
      cases hex with | intro e he =>
        have hstep := (mem_allEdgesList_iff A e.1 e.2.1 e.2.2).mp he.1
        rw [of_decide_eq_true he.2.1] at hstep
        exact Exists.intro e.1 (Exists.intro e.2.2 (And.intro hstep he.2.2))
  | inl heqk =>
      cases hact with | intro q hq => cases hq with | intro q' hq' =>
        have hle := muNat_le_of_step hr hq'
        rw [show listMinFilter (fun e => decide (e.2.1 = a)) (fun e => r e.1) (allEdgesList A) k =
          muNat A r a k from rfl] at heqk
        rw [heqk] at hle
        exact Exists.intro q (Exists.intro q' (And.intro hq' (heqk.trans (Nat.le_antisymm (hr q) hle).symm)))

/-- For an active action `a` and `k`-bounded region `r`, `0 <= gradInt + muNat <= k`. -/
theorem gradInt_add_muNat_bounds {numAct : Nat} {A : FinLTS numAct} {k : Nat}
    {r : Fin A.numStates -> Nat} (hr : IsRegion A k r) {a : Fin numAct} (hact : IsActiveAct A a) :
    (0 : Int) <= gradInt A r a + (muNat A r a k : Int) /\
    Int.toNat (gradInt A r a + (muNat A r a k : Int)) <= k := by
  cases muNat_attained hr.1 hact with | intro q0 h0 => cases h0 with | intro q0' h0' =>
    have hgr := gradInt_eq_of_step hr h0'.1
    have hsum : gradInt A r a + (muNat A r a k : Int) = (r q0' : Int) := by
      rw [hgr, h0'.2, Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero]
    rw [hsum]
    exact And.intro (Int.natCast_nonneg (r q0')) (by rw [Int.toNat_natCast]; exact hr.1 q0')

/-- Petri net `N(R)` generated by a region list `regs` (`Def. 7`), blocking inactive
actions with `pre = k + 1` and `post = 0`. -/
def netOfRegions {numAct : Nat} (A : FinLTS numAct) (k : Nat)
    (regs : List (Fin A.numStates -> Nat)) : Net regs.length numAct where
  init := fun p => regs[p.val] A.init
  pre := fun a p =>
    if isActiveActB A a then muNat A (regs[p.val]) a k else k + 1
  post := fun a p =>
    if isActiveActB A a then Int.toNat (gradInt A (regs[p.val]) a + (muNat A (regs[p.val]) a k : Int))
    else 0

/-- Find an existing edge labelled by `a` strictly below state index `i`. -/
def findParallelEdge {numAct : Nat} (A : FinLTS numAct) (i : Nat) (a : Fin numAct) :
    Option (Prod (Fin A.numStates) (Prod (Fin numAct) (Fin A.numStates))) :=
  (allEdgesList A).find? (fun e2 => decide (e2.2.1 = a) && decide (e2.1.val < i) && decide (e2.2.2.val < i))

/-- Forced value check along one edge incident to state `i` when a parallel `a`-edge exists below `i`. -/
def edgeMatchForced {numAct : Nat} (A : FinLTS numAct) (i : Nat) (vals : List Nat)
    (e : Prod (Fin A.numStates) (Prod (Fin numAct) (Fin A.numStates))) : Option Int :=
  if e.1.val = i /\ e.2.2.val < i then
    match findParallelEdge A i e.2.1 with
    | some (p, _, q) =>
        some ((vals[e.2.2.val]?.getD 0 : Int) - ((vals[q.val]?.getD 0 : Int) - (vals[p.val]?.getD 0 : Int)))
    | none => none
  else if e.2.2.val = i /\ e.1.val < i then
    match findParallelEdge A i e.2.1 with
    | some (p, _, q) =>
        some ((vals[e.1.val]?.getD 0 : Int) + ((vals[q.val]?.getD 0 : Int) - (vals[p.val]?.getD 0 : Int)))
    | none => none
  else none

/-- Lookup value of state index `j <= i` extending `vals` (length `i`) with `v` at `i`. -/
def valAtStep (i v : Nat) (vals : List Nat) (j : Nat) : Nat :=
  if j = i then v else vals[j]?.getD 0

/-- Gradient consistency check when assigning `r(i) = v` on top of `vals` (`0 .. i-1`). -/
def stepConsistent {numAct : Nat} (A : FinLTS numAct) (i : Nat) (vals : List Nat) (v : Nat) : Bool :=
  (allEdgesList A).all (fun e1 =>
    if e1.1.val <= i /\ e1.2.2.val <= i then
      (allEdgesList A).all (fun e2 =>
        if e2.2.1 = e1.2.1 /\ e2.1.val <= i /\ e2.2.2.val <= i then
          decide ((valAtStep i v vals e1.2.2.val : Int) - (valAtStep i v vals e1.1.val : Int) =
                  (valAtStep i v vals e2.2.2.val : Int) - (valAtStep i v vals e2.1.val : Int))
        else true)
    else true)

/-- Single state-extension step of `enumRegionLists`. -/
def enumRegionStep {numAct : Nat} (A : FinLTS numAct) (k : Nat) (vals : List Nat) :
    List (List Nat) :=
  let i := vals.length
  let cands : List Nat :=
    match (allEdgesList A).findSome? (edgeMatchForced A i vals) with
    | some z => if 0 <= z /\ z <= (k : Int) then [z.toNat] else []
    | none => (List.finRange (k + 1)).map Fin.val
  (cands.filter (fun v => stepConsistent A i vals v)).map (fun v => vals ++ [v])

/-- Pruned backtracking enumerator of region value lists up to state `A.numStates`. -/
def enumRegionLists {numAct : Nat} (A : FinLTS numAct) (k : Nat) :
    Nat -> List (List Nat) -> List (List Nat)
  | 0, acc => acc
  | rem + 1, acc => enumRegionLists A k rem (acc.flatMap (enumRegionStep A k))

/-- All `k`-bounded regions of `A` (`Def. 9`). -/
def allRegions {numAct : Nat} (A : FinLTS numAct) (k : Nat) : List (Fin A.numStates -> Nat) :=
  (enumRegionLists A k A.numStates [[]]).map (fun vals q => vals[q.val]?.getD 0)

/-- Invariant for partial region assignment lists of length `len`. -/
def PartialRegionInv {numAct : Nat} (A : FinLTS numAct) (k len : Nat) (vals : List Nat) : Prop :=
  vals.length = len /\
    (forall x, Membership.mem vals x -> x <= k) /\
    (forall a q1 q1' q2 q2', A.Step q1 a q1' -> A.Step q2 a q2' ->
      q1.val < len -> q1'.val < len -> q2.val < len -> q2'.val < len ->
      (vals[q1'.val]?.getD 0 : Int) - (vals[q1.val]?.getD 0 : Int) =
      (vals[q2'.val]?.getD 0 : Int) - (vals[q2.val]?.getD 0 : Int))

/-- Soundness of `allRegions`: every enumerated function is a `k`-bounded region. -/
theorem allRegions_sound {numAct : Nat} (A : FinLTS numAct) (k : Nat)
    {r : Fin A.numStates -> Nat} (hr : Membership.mem (allRegions A k) r) : IsRegion A k r := by
  have hstep : forall len acc,
      (forall vals, Membership.mem acc vals -> PartialRegionInv A k len vals) ->
      forall rem vals', Membership.mem (enumRegionLists A k rem acc) vals' ->
      PartialRegionInv A k (len + rem) vals' := by
    intro len acc hacc rem
    induction rem generalizing len acc with
    | zero => intro vals' hv; exact hacc vals' hv
    | succ r' ih =>
        intro vals' hv
        simp only [enumRegionLists] at hv
        have hnext : forall vals2, Membership.mem (acc.flatMap (enumRegionStep A k)) vals2 ->
            PartialRegionInv A k (len + 1) vals2 := by
          intro vals2 hv2
          rw [List.mem_flatMap] at hv2
          cases hv2 with | intro vals hv1 =>
            have hinv := hacc vals hv1.1
            have hmemM := hv1.2
            dsimp only [enumRegionStep] at hmemM
            rw [List.mem_map] at hmemM
            cases hmemM with | intro v hv3 =>
              have hmemF := List.mem_filter.mp hv3.1
              have hv_le : v <= k := by
                cases hfor : (allEdgesList A).findSome? (edgeMatchForced A vals.length vals) with
                | some z =>
                    have hc := hmemF.1; simp only [hfor] at hc
                    cases hdz : decide (0 <= z /\ z <= (k : Int)) with
                    | false => simp [of_decide_eq_false hdz] at hc
                    | true =>
                        have hzb := of_decide_eq_true hdz
                        simp only [hzb, and_self, ite_true, List.mem_singleton] at hc
                        subst hc
                        exact Int.ofNat_le.mp (by rw [Int.toNat_of_nonneg hzb.1]; exact hzb.2)
                | none =>
                    have hc := hmemF.1; simp only [hfor, List.mem_map] at hc
                    cases hc with | intro fv hfv => rw [<- hfv.2]; exact Nat.le_of_lt_succ fv.isLt
              rw [<- hv3.2]
              have hget_append : forall j, j <= vals.length ->
                  ((vals ++ [v])[j]?.getD 0) = valAtStep vals.length v vals j := fun j hj => by
                unfold valAtStep
                cases hji : decide (j = vals.length) with
                | true => have heq := of_decide_eq_true hji; subst heq; simp
                | false =>
                    have hlt := Nat.lt_of_le_of_ne hj (of_decide_eq_false hji)
                    simp [of_decide_eq_false hji, List.getElem?_append_left hlt]
              refine And.intro (by rw [List.length_append, List.length_singleton, hinv.1])
                (And.intro (fun x hx => by
                  cases List.mem_append.mp hx with
                  | inl hx1 => exact hinv.2.1 x hx1
                  | inr hx2 => simp only [List.mem_singleton] at hx2; subst hx2; exact hv_le) ?_)
              intro a q1 q1' q2 q2' hs1 hs2 h1 h1' h2 h2'
              rw [<- hinv.1] at h1 h1' h2 h2'
              have h1le := Nat.le_of_lt_succ h1
              have h1'le := Nat.le_of_lt_succ h1'
              have h2le := Nat.le_of_lt_succ h2
              have h2'le := Nat.le_of_lt_succ h2'
              rw [hget_append _ h1le, hget_append _ h1'le, hget_append _ h2le, hget_append _ h2'le]
              have hsc := hmemF.2; unfold stepConsistent at hsc
              have ha1 := List.all_eq_true.mp hsc (q1, a, q1') ((mem_allEdgesList_iff A q1 a q1').mpr hs1)
              simp only [h1le, h1'le, and_self, ite_true] at ha1
              have ha2 := List.all_eq_true.mp ha1 (q2, a, q2') ((mem_allEdgesList_iff A q2 a q2').mpr hs2)
              simp only [h2le, h2'le, and_self, ite_true] at ha2
              exact of_decide_eq_true ha2
        have hrec := ih (len + 1) (acc.flatMap (enumRegionStep A k)) hnext vals' hv
        rw [Nat.add_assoc, Nat.add_comm 1 r', <- Nat.add_assoc] at hrec; exact hrec
  unfold allRegions at hr; rw [List.mem_map] at hr
  cases hr with | intro vals hvals =>
    have hinv := hstep 0 [[]] (fun v hv => by
      simp only [List.mem_singleton] at hv; subst hv
      exact And.intro rfl (And.intro (fun _ hx => False.elim (List.not_mem_nil hx))
        (fun _ _ _ _ _ _ _ h1 => False.elim (Nat.not_lt_zero _ h1)))) A.numStates vals hvals.1
    rw [Nat.zero_add] at hinv; rw [<- hvals.2]
    refine And.intro (fun q => ?_) (fun a q1 q1' q2 q2' hs1 hs2 => by
      exact hinv.2.2 a q1 q1' q2 q2' hs1 hs2 q1.isLt q1'.isLt q2.isLt q2'.isLt)
    have hlt : q.val < vals.length := by rw [hinv.1]; exact q.isLt
    exact hinv.2.1 _ (by dsimp only; rw [List.getElem?_eq_getElem hlt]; exact List.getElem_mem _)

/-- Prefix list `[r(0), ..., r(len - 1)]` used to prove `allRegions_complete`. -/
def regionPrefix {n : Nat} (r : Fin n -> Nat) : (len : Nat) -> len <= n -> List Nat
  | 0, _ => []
  | len + 1, h => regionPrefix r len (Nat.le_of_lt h) ++ [r (Fin.mk len h)]

/-- Length of `regionPrefix r len h` equals `len`. -/
theorem regionPrefix_length {n : Nat} (r : Fin n -> Nat) (len : Nat) (h : len <= n) :
    (regionPrefix r len h).length = len := by
  induction len with
  | zero => rfl
  | succ i ih => simp [regionPrefix, List.length_append, ih]

/-- Element lookup in `regionPrefix r len h` for `j < len`. -/
theorem regionPrefix_get {n : Nat} (r : Fin n -> Nat) (len : Nat) (h : len <= n)
    (j : Nat) (hj : j < len) :
    (regionPrefix r len h)[j]?.getD 0 = r (Fin.mk j (Nat.lt_of_lt_of_le hj h)) := by
  induction len with
  | zero => cases Nat.not_lt_zero j hj
  | succ i ih =>
      unfold regionPrefix
      cases hji : decide (j = i) with
      | true =>
          have heq := of_decide_eq_true hji; subst heq
          rw [List.getElem?_append_right (Nat.le_of_eq (regionPrefix_length r j (Nat.le_of_lt h)))]
          simp [regionPrefix_length]
      | false =>
          have hlt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (of_decide_eq_false hji)
          rw [List.getElem?_append_left (by rw [regionPrefix_length]; exact hlt)]
          exact ih (Nat.le_of_lt h) hlt

/-- Completeness of `allRegions`: every `k`-bounded region agrees pointwise with a member of `allRegions`. -/
theorem allRegions_complete {numAct : Nat} (A : FinLTS numAct) (k : Nat)
    {r : Fin A.numStates -> Nat} (hr : IsRegion A k r) :
    Exists fun r' : Fin A.numStates -> Nat => Membership.mem (allRegions A k) r' /\ forall q, r' q = r q := by
  have hforced_eq : forall i (hi : i < A.numStates) z,
      (allEdgesList A).findSome? (edgeMatchForced A i (regionPrefix r i (Nat.le_of_lt hi))) = some z ->
      z = (r (Fin.mk i hi) : Int) := by
    intro i hi z hf
    cases list_findSome?_some_mem hf with | intro e he =>
      have hed := (mem_allEdgesList_iff A e.1 e.2.1 e.2.2).mp he.1
      have hfm := he.2; dsimp only [edgeMatchForced] at hfm
      cases h1 : decide (e.1.val = i /\ e.2.2.val < i) with
      | true =>
          have hb1 := of_decide_eq_true h1; simp only [hb1, and_self, ite_true] at hfm
          cases hfind : findParallelEdge A i e.2.1 with
          | none => simp [hfind] at hfm
          | some e2 =>
              simp only [hfind, Option.some.injEq] at hfm
              have hm2 := list_find?_some_mem_pred hfind
              have hed2 := (mem_allEdgesList_iff A e2.1 e2.2.1 e2.2.2).mp hm2.1
              have hb2 : e2.2.1 = e.2.1 /\ e2.1.val < i /\ e2.2.2.val < i := by
                have b := hm2.2; simp only [Bool.and_eq_true, decide_eq_true_eq] at b
                exact And.intro b.1.1 (And.intro b.1.2 b.2)
              rw [regionPrefix_get r i _ e.2.2.val hb1.2,
                  regionPrefix_get r i _ e2.2.2.val hb2.2.2,
                  regionPrefix_get r i _ e2.1.val hb2.2.1] at hfm
              have hgr := hr.2 e.2.1 e.1 e.2.2 e2.1 e2.2.2 hed (by rw [<- hb2.1]; exact hed2)
              rw [show e.1 = (Fin.mk i hi) from Fin.ext hb1.1] at hgr
              rw [<- hfm]; exact int_solve_src _ _ _ _ hgr
      | false =>
          simp only [of_decide_eq_false h1, ite_false] at hfm
          cases h2 : decide (e.2.2.val = i /\ e.1.val < i) with
          | false => simp [of_decide_eq_false h2] at hfm
          | true =>
              have hb2 := of_decide_eq_true h2; simp only [hb2, and_self, ite_true] at hfm
              cases hfind : findParallelEdge A i e.2.1 with
              | none => simp [hfind] at hfm
              | some e2 =>
                  simp only [hfind, Option.some.injEq] at hfm
                  have hm2 := list_find?_some_mem_pred hfind
                  have hed2 := (mem_allEdgesList_iff A e2.1 e2.2.1 e2.2.2).mp hm2.1
                  have hb : e2.2.1 = e.2.1 /\ e2.1.val < i /\ e2.2.2.val < i := by
                    have b := hm2.2; simp only [Bool.and_eq_true, decide_eq_true_eq] at b
                    exact And.intro b.1.1 (And.intro b.1.2 b.2)
                  rw [regionPrefix_get r i _ e.1.val hb2.2,
                      regionPrefix_get r i _ e2.2.2.val hb.2.2,
                      regionPrefix_get r i _ e2.1.val hb.2.1] at hfm
                  have hgr := hr.2 e.2.1 e.1 e.2.2 e2.1 e2.2.2 hed (by rw [<- hb.1]; exact hed2)
                  rw [show e.2.2 = (Fin.mk i hi) from Fin.ext hb2.1] at hgr
                  rw [<- hfm]; exact int_solve_tgt _ _ _ _ hgr
  have hbuild : forall len (hlen : len <= A.numStates),
      Exists fun acc =>
        enumRegionLists A k A.numStates [[]] = enumRegionLists A k (A.numStates - len) acc /\
        Membership.mem acc (regionPrefix r len hlen) := by
    intro len
    induction len with
    | zero => intro _; exact Exists.intro [[]] (And.intro rfl List.mem_cons_self)
    | succ i ih =>
        intro hlen
        have hi : i < A.numStates := hlen
        cases ih (Nat.le_of_lt hi) with | intro acc hacc =>
          have hrem : A.numStates - i = (A.numStates - (i + 1)) + 1 := by
            rw [Nat.sub_succ]; exact (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hi)).symm
          refine Exists.intro (acc.flatMap (enumRegionStep A k)) (And.intro ?_ ?_)
          . rw [hacc.1, hrem]; rfl
          . rw [List.mem_flatMap]
            refine Exists.intro (regionPrefix r i (Nat.le_of_lt hi)) (And.intro hacc.2 ?_)
            dsimp only [enumRegionStep]; rw [List.mem_map]
            refine Exists.intro (r (Fin.mk i hi)) (And.intro (List.mem_filter.mpr (And.intro ?_ ?_)) rfl)
            . rw [regionPrefix_length]
              cases hfor : (allEdgesList A).findSome?
                  (edgeMatchForced A i (regionPrefix r i (Nat.le_of_lt hi))) with
              | none =>
                  rw [List.mem_map]
                  exact Exists.intro (Fin.mk (r (Fin.mk i hi)) (Nat.lt_succ_of_le (hr.1 _)))
                    (And.intro (List.mem_finRange _) rfl)
              | some z => rw [hforced_eq i hi z hfor]; simp [hr.1 (Fin.mk i hi)]
            . rw [regionPrefix_length]; unfold stepConsistent
              apply List.all_eq_true.mpr; intro e1 he1
              cases hc1 : decide (e1.1.val <= i /\ e1.2.2.val <= i) with
              | false => simp [of_decide_eq_false hc1]
              | true =>
                  have hb1 := of_decide_eq_true hc1; simp only [hb1, and_self, ite_true]
                  apply List.all_eq_true.mpr; intro e2 he2
                  cases hc2 : decide (e2.2.1 = e1.2.1 /\ e2.1.val <= i /\ e2.2.2.val <= i) with
                  | false => simp [of_decide_eq_false hc2]
                  | true =>
                      have hb2 := of_decide_eq_true hc2; simp only [hb2, and_self, ite_true, decide_eq_true_eq]
                      have hval_eq : forall (x : Fin A.numStates), x.val <= i ->
                          valAtStep i (r (Fin.mk i hi)) (regionPrefix r i (Nat.le_of_lt hi)) x.val = r x := by
                        intro x hx; unfold valAtStep
                        cases hxi : decide (x.val = i) with
                        | true => simp [show x = (Fin.mk i hi) from Fin.ext (of_decide_eq_true hxi)]
                        | false =>
                            have hlt := Nat.lt_of_le_of_ne hx (of_decide_eq_false hxi)
                            simp [of_decide_eq_false hxi, regionPrefix_get r i _ x.val hlt]
                      rw [hval_eq e1.2.2 hb1.2, hval_eq e1.1 hb1.1, hval_eq e2.2.2 hb2.2.2, hval_eq e2.1 hb2.2.1]
                      have hed1 := (mem_allEdgesList_iff A e1.1 e1.2.1 e1.2.2).mp he1
                      have hed2 := (mem_allEdgesList_iff A e2.1 e2.2.1 e2.2.2).mp he2
                      exact hr.2 e1.2.1 e1.1 e1.2.2 e2.1 e2.2.2 hed1 (by rw [<- hb2.1]; exact hed2)
  cases hbuild A.numStates (Nat.le_refl _) with | intro acc hacc =>
    rw [Nat.sub_self] at hacc
    have hmem : Membership.mem (enumRegionLists A k A.numStates [[]]) (regionPrefix r A.numStates (Nat.le_refl _)) := by
      rw [hacc.1]; exact hacc.2
    refine Exists.intro (fun q => (regionPrefix r A.numStates (Nat.le_refl _))[q.val]?.getD 0)
      (And.intro ?_ (fun q => regionPrefix_get r A.numStates (Nat.le_refl _) q.val q.isLt))
    exact List.mem_map.mpr (Exists.intro (regionPrefix r A.numStates (Nat.le_refl _)) (And.intro hmem rfl))

/-- Saturated Petri net `SN_k(A)` built from all `k`-bounded regions of `A` (`Def. 9`). -/
def snNet {numAct : Nat} (A : FinLTS numAct) (k : Nat) :
    Net (allRegions A k).length numAct :=
  netOfRegions A k (allRegions A k)

/-- **Lemma 10 (`SN_k(A)` is `k`-Bounded):** For `k >= 1` and any finite LTS `A`,
`snNet A k` is `k`-bounded, proved via complement regions `k - r` and self-loop cancellation. -/
theorem lem10_sn_kBounded {numAct : Nat} (A : FinLTS numAct) {k : Nat} (_ : 0 < k) :
    (snNet A k).IsKBounded k := by
  have hcomp_idx : forall p : Fin (allRegions A k).length,
      Exists fun p' : Fin (allRegions A k).length =>
        forall q, (allRegions A k)[p'.val] q = k - (allRegions A k)[p.val] q := by
    intro p
    have hr := allRegions_sound A k (List.getElem_mem p.isLt)
    cases allRegions_complete A k (isRegion_complement A k hr) with | intro r' hr' =>
      cases List.mem_iff_getElem.mp hr'.1 with | intro idx hidx =>
        cases hidx with | intro hlt heq =>
          exact Exists.intro (Fin.mk idx hlt) (fun q => by
            change (allRegions A k)[idx] q = k - (allRegions A k)[p.val] q
            rw [heq]; exact hr'.2 q)
  have hinv : forall M : MS (allRegions A k).length, (snNet A k).Reachable M ->
      forall p p' : Fin (allRegions A k).length,
      (forall q, (allRegions A k)[p'.val] q = k - (allRegions A k)[p.val] q) -> M p + M p' = k := by
    intro M hM
    induction hM with
    | refl =>
        intro p p' hcomp
        dsimp only [snNet, netOfRegions]; rw [hcomp A.init]
        exact Nat.add_sub_cancel' ((allRegions_sound A k (List.getElem_mem p.isLt)).1 A.init)
    | @tail M1 M2 _ hstep ih =>
        intro p p' hcomp
        cases hstep with | intro a ha =>
          have hsum := ih p p' hcomp
          have hr1 := allRegions_sound A k (List.getElem_mem p.isLt)
          have hr2 := allRegions_sound A k (List.getElem_mem p'.isLt)
          cases hact : isActiveActB A a with
          | false =>
              have hpre : (snNet A k).pre a p = k + 1 := by dsimp only [snNet, netOfRegions]; simp [hact]
              have hle1 : M1 p <= k := Nat.le_trans (Nat.le_add_right (M1 p) (M1 p')) (Nat.le_of_eq hsum)
              have hge1 : k + 1 <= M1 p := by rw [<- hpre]; exact ha.1 p
              exact False.elim (Nat.not_lt_of_le (Nat.le_trans hge1 hle1) (Nat.lt_succ_self k))
          | true =>
              have hactP := (isActiveActB_eq_true_iff A a).mp hact
              have hb1 := gradInt_add_muNat_bounds hr1 hactP
              have hb2 := gradInt_add_muNat_bounds hr2 hactP
              have hgr_comp : gradInt A ((allRegions A k)[p'.val]) a =
                  -(gradInt A ((allRegions A k)[p.val]) a) := by
                rw [show (allRegions A k)[p'.val] = complementRegion A k ((allRegions A k)[p.val]) from funext hcomp]
                exact gradInt_complement A k hr1 a
              have hdelta : (((snNet A k).post a p : Int) - ((snNet A k).pre a p : Int)) +
                  (((snNet A k).post a p' : Int) - ((snNet A k).pre a p' : Int)) = 0 := by
                dsimp only [snNet, netOfRegions]; simp only [hact, ite_true]
                rw [Int.toNat_of_nonneg hb1.1, Int.toNat_of_nonneg hb2.1, hgr_comp]
                exact int_cancel_complement _ _ _
              rw [congrFun ha.2 p, congrFun ha.2 p']
              exact nat_complement_fire_sum hsum (ha.1 p) (ha.1 p') hdelta
  intro M hM p
  cases hcomp_idx p with | intro p' hp' =>
    exact Nat.le_trans (Nat.le_add_right (M p) (M p')) (Nat.le_of_eq (hinv M hM p p' hp'))

/-- **Theorem 11 (Universal Minimal `k`-Bounded Over-Approximation):**
1. For any `k >= 1` and totally reachable finite LTS `A`, `A <= RG(SN_k(A))`.
2. For every `k`-bounded Petri net `N` with `A <= RG(N)`, `RG(SN_k(A)) <= RG(N)`. -/
theorem thm11_sn_universal_overapprox {numAct k : Nat} (A : FinLTS numAct) (hk : 0 < k) :
    (A.TotallyReachable -> FinLTS.LTSLeq A (Net.rgOfNet (snNet A k) k (lem10_sn_kBounded A hk))) /\
    (forall P (N : Net P numAct) (hN : N.IsKBounded k),
      FinLTS.LTSLeq A (Net.rgOfNet N k hN) ->
      FinLTS.LTSLeq (Net.rgOfNet (snNet A k) k (lem10_sn_kBounded A hk)) (Net.rgOfNet N k hN)) := by
  let hsn := lem10_sn_kBounded A hk
  let rgSN := Net.rgOfNet (snNet A k) k hsn
  let hrgSN := Net.rgOfNet_isReachGraph (snNet A k) k hsn
  constructor
  . intro htr
    let markQ (q : Fin A.numStates) : MS (allRegions A k).length := fun p => (allRegions A k)[p.val] q
    have hstep_sn : forall q a q', A.Step q a q' -> (snNet A k).Fires (markQ q) a (markQ q') := by
      intro q a q' hs
      have hactB := (isActiveActB_eq_true_iff A a).mpr (Exists.intro q (Exists.intro q' hs))
      have hen : (snNet A k).Enabled (markQ q) a := fun p => by
        dsimp only [snNet, netOfRegions, markQ]; simp only [hactB, ite_true]
        exact muNat_le_of_step (allRegions_sound A k (List.getElem_mem p.isLt)).1 hs
      refine And.intro hen (funext fun p => ?_)
      have hrp := allRegions_sound A k (List.getElem_mem p.isLt)
      have hb := gradInt_add_muNat_bounds hrp (Exists.intro q (Exists.intro q' hs))
      have hgr := gradInt_eq_of_step hrp hs
      dsimp only [Net.fireResult, LomazovaBJ22.fireResult, msAdd, msSub, Net.toLomazova, snNet,
        netOfRegions, markQ]
      simp only [hactB, ite_true]
      have hdab : ((allRegions A k)[p.val] q : Int) + gradInt A ((allRegions A k)[p.val]) a =
          ((allRegions A k)[p.val] q' : Int) := by
        rw [hgr, Int.sub_eq_add_neg, Int.add_comm ((allRegions A k)[p.val] q' : Int),
          <- Int.add_assoc, Int.add_right_neg, Int.zero_add]
      exact (nat_sub_add_int_add (muNat_le_of_step hrp.1 hs) hb.1 hdab).symm
    have hcov : forall q : Fin A.numStates, (snNet A k).Reachable (markQ q) := fun q => by
      induction htr q with
      | refl => exact RedStar.refl _
      | @tail q1 q2 _ hstep ih =>
          cases hstep with | intro a ha => exact RedStar.tail ih (Exists.intro a (hstep_sn q1 a q2 ha))
    let f : Fin A.numStates -> Fin rgSN.numStates := fun q =>
      chooseFin rgSN.numStates (fun q' => decide (Net.rgOfNetMark (snNet A k) k hsn q' = markQ q)) rgSN.init
    have hf_spec : forall q, Net.rgOfNetMark (snNet A k) k hsn (f q) = markQ q := fun q => by
      cases Net.isReachGraph_covers_reachable hrgSN (hcov q) with | intro q' hq' =>
        dsimp only [f]
        exact chooseFin_eq_of_exists (Net.rgOfNetMark (snNet A k) k hsn) _ _ (Exists.intro q' hq')
    refine Exists.intro f (And.intro (hrgSN.mark_inj _ _ (by rw [hf_spec, hrgSN.init_eq]; rfl)) ?_)
    intro q a q' hs
    have hfire := hstep_sn q a q' hs; rw [<- hf_spec q, <- hf_spec q'] at hfire
    exact (hrgSN.step_iff (f q) a (f q')).mpr hfire
  . intro P N hN hAN
    cases hAN with | intro f hf =>
      let hrgN := Net.rgOfNet_isReachGraph N k hN
      let placeReg (p : Fin P) : Fin A.numStates -> Nat := fun q => Net.rgOfNetMark N k hN (f q) p
      have hplace_isReg : forall p : Fin P, IsRegion A k (placeReg p) := fun p =>
        lem8_region_pullback hf (And.intro (fun qN => hN _ (hrgN.all_reachable qN) p) (fun t q1 q1' q2 q2' h1 h2 => by
          have hf1 := (hrgN.step_iff q1 t q1').mp h1
          have hf2 := (hrgN.step_iff q2 t q2').mp h2
          rw [int_fire_diff (hf1.1 p) (congrFun hf1.2 p), int_fire_diff (hf2.1 p) (congrFun hf2.2 p)]))
      have hregs_ne : 0 < (allRegions A k).length := by
        cases allRegions_complete A k (And.intro (fun _ => Nat.zero_le k) (fun _ _ _ _ _ _ _ => rfl)) with
        | intro _ hr0 => exact List.length_pos_of_mem hr0.1
      let dfltIdx : Fin (allRegions A k).length := (Fin.mk 0 hregs_ne)
      let alpha (p : Fin P) : Fin (allRegions A k).length :=
        chooseFin (allRegions A k).length (fun idx => decide ((allRegions A k)[idx.val] = placeReg p)) dfltIdx
      have halpha_eq : forall p q, (allRegions A k)[(alpha p).val] q = placeReg p q := fun p q => by
        cases allRegions_complete A k (hplace_isReg p) with | intro r' hr' =>
          cases List.mem_iff_getElem.mp hr'.1 with | intro idx hidx =>
            cases hidx with | intro hlt heq =>
              have hex : Exists fun i : Fin (allRegions A k).length => (allRegions A k)[i.val] = placeReg p :=
                Exists.intro (Fin.mk idx hlt)
                  (funext fun x => by change (allRegions A k)[idx] x = placeReg p x; rw [heq]; exact hr'.2 x)
              have heqF : (allRegions A k)[(alpha p).val] = placeReg p := by
                dsimp only [alpha]
                exact chooseFin_eq_of_exists (fun i : Fin (allRegions A k).length => (allRegions A k)[i.val])
                  _ dfltIdx hex
              exact congrFun heqF q
      let beta (M : MS (allRegions A k).length) : MS P := fun p => M (alpha p)
      have hbeta_init : beta (snNet A k).init = N.init := funext fun p => by
        dsimp only [beta, snNet, netOfRegions]; rw [halpha_eq p A.init]; dsimp only [placeReg]; rw [hf.1, hrgN.init_eq]
      have hbeta_fires : forall M t M', (snNet A k).Reachable M ->
          (snNet A k).Fires M t M' -> N.Fires (beta M) t (beta M') := by
        intro M t M' hM hfire
        cases hact : isActiveActB A t with
        | false =>
            have hpre : (snNet A k).pre t dfltIdx = k + 1 := by dsimp only [snNet, netOfRegions]; simp [hact]
            have hge : k + 1 <= M dfltIdx := by rw [<- hpre]; exact hfire.1 dfltIdx
            exact False.elim (Nat.not_lt_of_le (Nat.le_trans hge (hsn M hM dfltIdx)) (Nat.lt_succ_self k))
        | true =>
            have hactP := (isActiveActB_eq_true_iff A t).mp hact
            cases hactP with | intro q0 hq0 => cases hq0 with | intro q0' hstep0 =>
              have hf0 := (hrgN.step_iff (f q0) t (f q0')).mp (hf.2 q0 t q0' hstep0)
              have hen : N.Enabled (beta M) t := fun p => by
                have hleM := hfire.1 (alpha p); dsimp only [Net.toLomazova, snNet, netOfRegions] at hleM
                rw [hact] at hleM; simp only [ite_true] at hleM
                cases muNat_attained (allRegions_sound A k (List.getElem_mem (alpha p).isLt)).1
                    (Exists.intro q0 (Exists.intro q0' hstep0)) with | intro q1 hq1 =>
                  cases hq1 with | intro q1' hq1' =>
                    have hmu : N.pre t p <= muNat A ((allRegions A k)[(alpha p).val]) t k := by
                      rw [hq1'.2, halpha_eq p q1]
                      exact ((hrgN.step_iff (f q1) t (f q1')).mp (hf.2 q1 t q1' hq1'.1)).1 p
                    exact Nat.le_trans hmu hleM
              refine And.intro hen (funext fun p => ?_)
              have hm_eq := congrFun hfire.2 (alpha p)
              have hrp := allRegions_sound A k (List.getElem_mem (alpha p).isLt)
              have hb := gradInt_add_muNat_bounds hrp (Exists.intro q0 (Exists.intro q0' hstep0))
              have hgr := gradInt_eq_of_step hrp hstep0
              have hpost_pre : gradInt A ((allRegions A k)[(alpha p).val]) t =
                  (N.post t p : Int) - (N.pre t p : Int) := by
                rw [hgr, halpha_eq p q0, halpha_eq p q0']
                exact int_fire_diff (hf0.1 p) (congrFun hf0.2 p)
              have hle_sn := hfire.1 (alpha p); dsimp only [Net.toLomazova, snNet, netOfRegions] at hle_sn
              dsimp only [beta, Net.fireResult, LomazovaBJ22.fireResult, msAdd, msSub, Net.toLomazova,
                snNet, netOfRegions] at hm_eq |-
              rw [hact] at hm_eq hle_sn; simp only [ite_true] at hm_eq hle_sn
              have hgrad : ((Int.toNat (gradInt A ((allRegions A k)[(alpha p).val]) t +
                    (muNat A ((allRegions A k)[(alpha p).val]) t k : Int)) : Nat) : Int) -
                  (muNat A ((allRegions A k)[(alpha p).val]) t k : Int) =
                  (N.post t p : Int) - (N.pre t p : Int) := by
                rw [Int.toNat_of_nonneg hb.1, hpost_pre, Int.sub_eq_add_neg, Int.add_assoc,
                  Int.add_right_neg, Int.add_zero]
              rw [hm_eq]; exact nat_fire_from_int_delta hle_sn (hen p) hgrad
      have hbeta_reach : forall M, (snNet A k).Reachable M -> N.Reachable (beta M) := fun M hM => by
        induction hM with
        | refl => rw [hbeta_init]; exact RedStar.refl _
        | @tail M1 M2 hM1 hs ih =>
            cases hs with | intro t ht => exact RedStar.tail ih (Exists.intro t (hbeta_fires M1 t M2 hM1 ht))
      let g : Fin rgSN.numStates -> Fin (Net.rgOfNet N k hN).numStates := fun qSN =>
        chooseFin _ (fun qN => decide (Net.rgOfNetMark N k hN qN = beta (Net.rgOfNetMark (snNet A k) k hsn qSN)))
          (Net.rgOfNet N k hN).init
      have hg_eq : forall qSN,
          Net.rgOfNetMark N k hN (g qSN) = beta (Net.rgOfNetMark (snNet A k) k hsn qSN) := fun qSN => by
        cases Net.isReachGraph_covers_reachable hrgN (hbeta_reach _ (hrgSN.all_reachable qSN)) with | intro qN hqN =>
          dsimp only [g]
          exact chooseFin_eq_of_exists (Net.rgOfNetMark N k hN) _ _ (Exists.intro qN hqN)
      refine Exists.intro g (And.intro (hrgN.mark_inj _ _ (by rw [hg_eq, hrgSN.init_eq, hrgN.init_eq, hbeta_init])) ?_)
      intro qSN t qSN' hs
      have hfire := hbeta_fires _ t _ (hrgSN.all_reachable qSN) ((hrgSN.step_iff qSN t qSN').mp hs)
      rw [<- hg_eq qSN, <- hg_eq qSN'] at hfire
      exact (hrgN.step_iff (g qSN) t (g qSN')).mpr hfire

/-- Trivial 1-state edgeless LTS `A_0` used at the root of `RealiseMTS`. -/
def trivialLTS (numAct : Nat) : FinLTS numAct where
  numStates := 1
  init := (Fin.mk 0 (Nat.zero_lt_succ 0))
  edge := fun _ _ _ => false

/-- Minimal 1-place blocking Petri net for `trivialLTS` (`M_0(p_0) = 0`, `F(p_0, t) = 1`, `F(t, p_0) = 0`). -/
def trivialBlockingNet (numAct : Nat) : Net 1 numAct where
  init := fun _ => 0
  pre := fun _ _ => 1
  post := fun _ _ => 0

/-- `trivialBlockingNet` is `k`-bounded for every `k` (all reachable markings stay `0`) and solves `trivialLTS`. -/
theorem trivialBlockingNet_kBounded_and_solves (numAct k : Nat) :
    (trivialBlockingNet numAct).IsKBounded k /\
    Exists fun hkb : (trivialBlockingNet numAct).IsKBounded k =>
      FinLTS.LTSIso (trivialLTS numAct) (Net.rgOfNet (trivialBlockingNet numAct) k hkb) := by
  have honly : forall M : MS 1, (trivialBlockingNet numAct).Reachable M -> M = (trivialBlockingNet numAct).init :=
    fun M hM => by
      induction hM with
      | refl => rfl
      | @tail M1 M2 _ hs ih =>
          cases hs with | intro t ht =>
            have h0 : 1 <= M1 (Fin.mk 0 (Nat.zero_lt_succ 0)) := ht.1 (Fin.mk 0 (Nat.zero_lt_succ 0))
            rw [ih] at h0; exact False.elim (Nat.not_lt_of_le h0 (Nat.lt_succ_self 0))
  have hkb : (trivialBlockingNet numAct).IsKBounded k := fun M hM p => by
    rw [congrFun (honly M hM) p]; exact Nat.zero_le k
  refine And.intro hkb (Exists.intro hkb ?_)
  have hrg := Net.rgOfNet_isReachGraph (trivialBlockingNet numAct) k hkb
  let rg := Net.rgOfNet (trivialBlockingNet numAct) k hkb
  have hno_step : forall q a q', Not (rg.Step q a q') := fun q a q' hs => by
    have h0 : 1 <= Net.rgOfNetMark (trivialBlockingNet numAct) k hkb q (Fin.mk 0 (Nat.zero_lt_succ 0)) :=
      ((hrg.step_iff q a q').mp hs).1 (Fin.mk 0 (Nat.zero_lt_succ 0))
    rw [congrFun (honly _ (hrg.all_reachable q)) (Fin.mk 0 (Nat.zero_lt_succ 0))] at h0
    exact Nat.not_lt_of_le h0 (Nat.lt_succ_self 0)
  refine Exists.intro (fun _ => rg.init) (Exists.intro (fun _ => (Fin.mk 0 (Nat.zero_lt_succ 0)))
    (And.intro (And.intro rfl (fun _ _ _ h => by cases h))
      (And.intro (And.intro rfl (fun q a q' hs => False.elim (hno_step q a q' hs)))
        (And.intro (fun x => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)).symm)
          (fun q => (hrg.mark_inj _ _ (by rw [hrg.init_eq, honly _ (hrg.all_reachable q)])).symm)))))

end PNP.SchlachterW17
