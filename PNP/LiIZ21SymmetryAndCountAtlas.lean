/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LiIZ21SymmetryAndCombinatoricsCore

/-!
# Exact Enumeration Theorems and Unified Atlas for Nested Canalizing Functions

This module formalizes the exact enumeration theorems of Section 4 (Propositions 4.12,
Theorems 4.11, 4.13, and 4.14, Equation (4), Rosenkrantz et al. Corollary 3.3, and negative
controls NC7 and NC8), exhaustive small-`n` verification (`n = 2..4`), and the unified capstone
atlas `LiIZ21Atlas` for:
- Yuan Li, Frank Ingram, and Huaming Zhang,
  *"Certificate complexity and symmetry of nested canalizing functions"*,
  *Discrete Mathematics & Theoretical Computer Science (DMTCS)*, Vol. 23:3, Article 12 (2021),
  `doi:10.46298/dmtcs.6191` (`arXiv:2001.09094v6`).

## Contents

1. **Exact Enumeration Theorems and Negative Controls (Section 1, Prop. 4.12, Thms. 4.11, 4.13, 4.14, Eq. (4)):**
   - Theorem 4.14 exact cardinality `ncfSymCount n s` (`n >= 2, 1 <= s <= n`),
   - Proposition 4.12 (`N(n, 1) = 4`), Equation (4) layer count, total NCF sum identity,
     Rosenkrantz et al. Corollary 3.3 existence,
   - Guarded Theorem 4.11 (`n >= 2`, inline zero-BB `n! * 2^(n-1)`) and negative control NC8 (`n = 1`),
   - Pure-`Nat` / `Z[sqrt(2)]` Pell closed form for Theorem 4.13 (`N(n, n)`), strict `n >= 4` lower
     bound, and negative control NC7 (`n = 3` equality `24 = 24`).
2. **Exhaustive Small-`n` Verification (`n = 2..4`, Total `808`) and Unified `LiIZ21Atlas` (Section 2):**
   - Machine-checked counts across `n = 2, 3, 4` and the capstone bundle `LiIZ21Atlas` / `liIZ21_atlas`.
-/

set_option autoImplicit false

namespace PNP.LiIZ21SymmetryAndCountAtlas

open PNP.LiIZ21NestedCanalizingCore
open PNP.LiIZ21CertComplexityTheorem
open PNP.LiIZ21SymmetryAndCombinatoricsCore

/-! ## Section 1: Exact Enumeration Theorems (Thm. 4.14, Prop. 4.12, Eq. (4), Thms. 4.11 & 4.13) -/

/-- Helper: factoring a constant multiplier out of a list sum. -/
private theorem liiz21_sum_map_mul_left {alpha : Type} (c : Nat) (g : alpha -> Nat) :
    forall l : List alpha, (l.map (fun x => c * g x)).sum = c * (l.map g).sum
  | [] => by simp
  | a :: tl => by simp [liiz21_sum_map_mul_left c g tl, Nat.mul_add]

/-- Helper: splitting a nonempty list into `dropLast` and `getLast`. -/
private theorem dropLast_append_getLast {alpha : Type} :
    forall (l : List alpha) (hne : Ne l []), l.dropLast ++ [l.getLast hne] = l
  | [], hne => False.elim (hne rfl)
  | [_], _ => rfl
  | a :: b :: tl, _ => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b tl),
      List.getLast_cons (List.cons_ne_nil b tl), List.cons_append]
    exact congrArg (List.cons a) (dropLast_append_getLast (b :: tl) (List.cons_ne_nil b tl))

/-- Helper: `flatMap` prepending distinct head elements preserves `Nodup`. -/
private theorem nodup_flatMap_cons {alpha : Type} {l : List alpha} {g : alpha -> List (List alpha)}
    (hl : l.Nodup) (hg : forall k, Membership.mem l k -> (g k).Nodup) :
    (l.flatMap (fun k => (g k).map (fun rest => k :: rest))).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hp := List.nodup_cons.mp hl
    have h1 : ((g a).map (fun rest => a :: rest)).Nodup :=
      nodup_map_of_injective (fun _ _ h => (List.cons.inj h).2) (hg a (List.mem_cons_self ..))
    have h2 := ih hp.2 (fun k hk => hg k (List.mem_cons_of_mem a hk))
    rw [List.flatMap_cons, List.nodup_append]
    refine And.intro h1 (And.intro h2 fun x hx y hy heq => ?_)
    subst heq
    match List.mem_map.mp hx, List.mem_flatMap.mp hy with
    | Exists.intro r1 (And.intro _ hr1), Exists.intro k (And.intro hk hm) =>
      match List.mem_map.mp hm with
      | Exists.intro r2 (And.intro _ hr2) =>
        rw [<- hr1] at hr2; have hka := (List.cons.inj hr2).1; subst hka; exact hp.1 hk

/-- All length-`r` layer-size compositions `ks` of `m` (`k_i >= 1`, `k_r >= 2`, `ks.sum = m`). -/
def layerComps : Nat -> Nat -> List (List Nat)
  | _, 0 => []
  | m, 1 => if 2 <= m then [[m]] else []
  | m, r + 2 =>
      ((List.range m).filter (fun k => decide (1 <= k))).flatMap (fun k =>
        (layerComps (m - k) (r + 1)).map (fun rest => k :: rest))

/-- `layerComps m r` has no duplicates. -/
theorem layerComps_nodup : forall (m r : Nat), (layerComps m r).Nodup
  | _, 0 => List.nodup_nil
  | m, 1 => by unfold layerComps; by_cases h : 2 <= m <;> simp [h]
  | m, r + 2 =>
      nodup_flatMap_cons (nodup_filter _ List.nodup_range) (fun k _ => layerComps_nodup (m - k) (r + 1))

/-- Exact membership characterization of `layerComps m r`. -/
theorem mem_layerComps_iff : forall (m r : Nat) (ks : List Nat),
    Membership.mem (layerComps m r) ks <->
      ks.length = r /\ 1 <= r /\ ks.sum = m /\
      (forall k, Membership.mem ks k -> 1 <= k) /\ (forall h : Ne ks [], 2 <= ks.getLast h)
  | m, 0, ks => Iff.intro (fun h => by cases h) (fun p => by omega)
  | m, 1, ks => by
    unfold layerComps
    refine Iff.intro (fun h => ?_) (fun p => ?_)
    . by_cases hm : 2 <= m
      . simp [hm] at h; subst h
        exact And.intro rfl (And.intro (Nat.le_refl 1) (And.intro (by simp)
          (And.intro (fun k hk => by simp at hk; omega) (fun _ => by simpa using hm))))
      . simp [hm] at h
    . match ks with
      | [a] =>
        have ha : a = m := by simpa using p.2.2.1
        subst ha; have hm : 2 <= a := by simpa using p.2.2.2.2 (List.cons_ne_nil _ _)
        simp [hm]
      | [] | _ :: _ :: _ => simp at p
  | m, r + 2, ks => by
    unfold layerComps; rw [List.mem_flatMap]
    refine Iff.intro (fun hex => match hex with
      | Exists.intro k (And.intro hk hm) => match List.mem_map.mp hm with
        | Exists.intro rest (And.intro hrest heq) => by
          subst heq
          have hk1 : k < m /\ 1 <= k := by
            have := List.mem_filter.mp hk; exact And.intro (List.mem_range.mp this.1) (of_decide_eq_true this.2)
          have hr := (mem_layerComps_iff (m - k) (r + 1) rest).mp hrest
          have hne : Ne rest [] := fun h => by subst h; simp at hr
          refine And.intro (by simp [hr.1]) (And.intro (by omega) (And.intro (by simp [hr.2.2.1]; omega)
            (And.intro (fun x hx => (List.mem_cons.mp hx).elim (fun e => by subst e; exact hk1.2) (hr.2.2.2.1 x))
              (fun _ => by rw [List.getLast_cons hne]; exact hr.2.2.2.2 hne)))))
      (fun p => match ks with
        | [] => False.elim (by simp at p)
        | k :: rest => by
          have hrl : rest.length = r + 1 := by have := p.1; simp at this; exact this
          have hne : Ne rest [] := fun h => by subst h; simp at hrl
          have hk1 : 1 <= k := p.2.2.2.1 k (List.mem_cons_self ..)
          have hlast : 2 <= rest.getLast hne := by
            have := p.2.2.2.2 (List.cons_ne_nil _ _); rwa [List.getLast_cons hne] at this
          have hrest_ge2 : 2 <= rest.sum := by
            have hm := List.getLast_mem hne
            have hle : forall (l : List Nat) (x : Nat), Membership.mem l x -> x <= l.sum := fun l => by
              induction l with
              | nil => intro _ h; cases h
              | cons a tl ih => intro x hx; cases List.mem_cons.mp hx with
                | inl e => subst e; simp
                | inr h => have := ih x h; simp; omega
            exact Nat.le_trans hlast (hle rest _ hm)
          have hsum : k + rest.sum = m := by simpa using p.2.2.1
          have hkm : k < m := by omega
          have hrest_mem : Membership.mem (layerComps (m - k) (r + 1)) rest :=
            (mem_layerComps_iff (m - k) (r + 1) rest).mpr (And.intro hrl (And.intro (by omega)
              (And.intro (by omega) (And.intro (fun x hx => p.2.2.2.1 x (List.mem_cons_of_mem k hx))
                (fun _ => hlast)))))
          exact Exists.intro k (And.intro (List.mem_filter.mpr (And.intro (List.mem_range.mpr hkm)
            (decide_eq_true hk1))) (List.mem_map.mpr (Exists.intro rest (And.intro hrest_mem rfl)))))

/-- All valid symmetry-class decompositions `ts` for layer sizes `ks` summing to `s`. -/
def symDecomps : List Nat -> Nat -> List (List Nat)
  | [], s => if s == 0 then [[]] else []
  | k :: ks, s =>
      (if 1 <= k /\ 1 <= s then (symDecomps ks (s - 1)).map (fun rest => 1 :: rest) else []) ++
      (if 2 <= k /\ 2 <= s then (symDecomps ks (s - 2)).map (fun rest => 2 :: rest) else [])

/-- `symDecomps ks s` has no duplicates. -/
theorem symDecomps_nodup : forall (ks : List Nat) (s : Nat), (symDecomps ks s).Nodup
  | [], s => by unfold symDecomps; by_cases h : s = 0 <;> simp [h]
  | k :: ks, s => by
    unfold symDecomps; rw [List.nodup_append]
    have h1 : (if 1 <= k /\ 1 <= s then
        (symDecomps ks (s - 1)).map (fun rest => 1 :: rest) else []).Nodup := by
      by_cases h : 1 <= k /\ 1 <= s
      . simp only [h, and_self, ite_true]
        exact nodup_map_of_injective (fun _ _ e => (List.cons.inj e).2) (symDecomps_nodup ks (s - 1))
      . simp [h]
    have h2 : (if 2 <= k /\ 2 <= s then
        (symDecomps ks (s - 2)).map (fun rest => 2 :: rest) else []).Nodup := by
      by_cases h : 2 <= k /\ 2 <= s
      . simp only [h, and_self, ite_true]
        exact nodup_map_of_injective (fun _ _ e => (List.cons.inj e).2) (symDecomps_nodup ks (s - 2))
      . simp [h]
    refine And.intro h1 (And.intro h2 fun x hx y hy heq => ?_)
    subst heq
    by_cases ha : 1 <= k /\ 1 <= s <;> by_cases hb : 2 <= k /\ 2 <= s <;> simp [ha, hb] at hx hy
    match hx, hy with
    | Exists.intro _ (And.intro _ e1), Exists.intro _ (And.intro _ e2) =>
      rw [<- e1] at e2; cases e2

/-- Exact membership characterization of `symDecomps ks s`. -/
theorem mem_symDecomps_iff : forall (ks : List Nat) (s : Nat) (ts : List Nat),
    Membership.mem (symDecomps ks s) ts <-> ValidSymDecomp ks ts /\ ts.sum = s
  | [], s, ts => by
    unfold symDecomps
    refine Iff.intro (fun h => ?_) (fun p => ?_)
    . by_cases hs : s = 0
      . simp [hs] at h; subst h; subst hs; exact And.intro ValidSymDecomp.nil rfl
      . simp [hs] at h
    . cases p.1; simp at p; simp [p.2]
  | k :: ks, s, ts => by
    unfold symDecomps; rw [List.mem_append]
    refine Iff.intro (fun hor => ?_) (fun p => ?_)
    . cases hor with
      | inl h1 =>
        by_cases hs : 1 <= k /\ 1 <= s
        . simp only [hs, and_self, ite_true, List.mem_map] at h1
          match h1 with
          | Exists.intro rest (And.intro hr heq) =>
            subst heq; have ih := (mem_symDecomps_iff ks (s - 1) rest).mp hr
            exact And.intro (ValidSymDecomp.cons (Nat.le_refl 1) (by omega) ih.1)
              (by simp [ih.2]; omega)
        . simp [hs] at h1
      | inr h2 =>
        by_cases hs : 2 <= k /\ 2 <= s
        . simp only [hs, and_self, ite_true, List.mem_map] at h2
          match h2 with
          | Exists.intro rest (And.intro hr heq) =>
            subst heq; have ih := (mem_symDecomps_iff ks (s - 2) rest).mp hr
            exact And.intro (ValidSymDecomp.cons (by omega) (by omega) ih.1)
              (by simp [ih.2]; omega)
        . simp [hs] at h2
    . cases p.1 with
      | @cons _ t _ ts' ht1 ht2 hrest =>
        have hsum : t + ts'.sum = s := by simpa using p.2
        have ht : t = 1 \/ t = 2 := by omega
        cases ht with
        | inl h1 =>
          subst h1; apply Or.inl
          have hs : 1 <= k /\ 1 <= s := by omega
          simp only [hs, and_self, ite_true, List.mem_map]
          exact Exists.intro ts'
            (And.intro ((mem_symDecomps_iff ks (s - 1) ts').mpr (And.intro hrest (by omega))) rfl)
        | inr h2 =>
          subst h2; apply Or.inr
          have hs : 2 <= k /\ 2 <= s := by omega
          simp only [hs, and_self, ite_true, List.mem_map]
          exact Exists.intro ts'
            (And.intro ((mem_symDecomps_iff ks (s - 2) ts').mpr (And.intro hrest (by omega))) rfl)

/-- Valid layer-count range `ceil(s / 2) <= r <= s` from Theorem 4.14. -/
def validLayerCounts (s : Nat) : List Nat :=
  (List.range (s + 1)).filter (fun r => decide ((s + 1) / 2 <= r))

/-- Every `ValidLayerFormOn` induces a `ValidSupportPartitionOn` of its layer supports and sizes. -/
theorem validLayerFormOn_to_partition {n : Nat} :
    forall (layers : List (Layer n)) (active : Fin n -> Bool),
      ValidLayerFormOn active layers ->
      ValidSupportPartitionOn active (layers.map layerSize) (layers.map layerSupport)
  | [], _, hv => False.elim (hv.nonempty rfl)
  | [L], active, hv => by
    have hsup : layerSupport L = active := funext fun v => by
      cases ha : active v
      . have h0 : L v = none := hv.inactive_none v ha (Fin.mk 0 (by simp))
        simp [layerSupport, h0]
      . match hv.cover v ha with
        | Exists.intro i hi => match i with
          | Fin.mk 0 _ => exact hi
          | Fin.mk (_ + 1) h => exact False.elim (by simp at h)
    have hcomp : forall v, (active v && !layerSupport L v) = false := fun v => by rw [hsup]; cases active v <;> rfl
    exact ValidSupportPartitionOn.cons active (layerSize L) [] (layerSupport L) []
      (fun v hvL => by rw [hsup] at hvL; exact hvL) rfl (ValidSupportPartitionOn.nil _ hcomp)
  | L :: L' :: tl, active, hv => by
    have htail := validLayerFormOn_to_partition (L' :: tl) (fun v => active v && (L v).isNone)
      (hv.tail (List.cons_ne_nil _ _))
    have hcomp : (fun v => active v && !layerSupport L v) = (fun v => active v && (L v).isNone) :=
      funext fun v => by cases hLv : L v <;> simp [layerSupport, hLv]
    rw [<- hcomp] at htail
    exact ValidSupportPartitionOn.cons active (layerSize L) ((L' :: tl).map layerSize) (layerSupport L)
      ((L' :: tl).map layerSupport)
      (fun v hvL => by
        cases ha : active v
        . have h0 : L v = none := hv.inactive_none v ha (Fin.mk 0 (by simp))
          simp [layerSupport, h0] at hvL
        . rfl)
      rfl htail

/-- Converse: any `layers` matching a `ValidSupportPartitionOn` with valid `ks` satisfies `ValidLayerFormOn`. -/
theorem partition_to_validLayerFormOn {n : Nat} :
    forall {active : Fin n -> Bool} {ks : List Nat} {Ss : List (Fin n -> Bool)} {layers : List (Layer n)},
      ValidSupportPartitionOn active ks Ss ->
      Ne ks [] -> (forall k, Membership.mem ks k -> 1 <= k) -> (forall h : Ne ks [], 2 <= ks.getLast h) ->
      layers.map layerSupport = Ss ->
      ValidLayerFormOn active layers /\ layers.map layerSize = ks
  | active, [k], [S], [L], ValidSupportPartitionOn.cons _ _ _ _ _ hsub hcard hnil, _, hpos, hlast, hmap => by
    have hSL : layerSupport L = S := (List.cons.inj hmap).1
    have hsz : layerSize L = k := by unfold layerSize; rw [hSL, hcard]
    have hall_act : forall v, active v = true -> S v = true := fun v ha => by
      cases hnil with
      | nil _ hzero =>
        have hz := hzero v; cases hSv : S v; (simp [ha, hSv] at hz); rfl
    refine And.intro
      { nonempty := List.cons_ne_nil _ _
        layer_pos := fun M hM => by simp at hM; subst hM; rw [hsz]; exact hpos k (List.mem_cons_self ..)
        last_ge_two := by simp; rw [hsz]; exact hlast (List.cons_ne_nil _ _)
        cover := fun v ha => Exists.intro (Fin.mk 0 (by simp)) (by
          change layerSupport L v = true; rw [hSL]; exact hall_act v ha)
        inactive_none := fun v ha i => match i with
          | Fin.mk 0 _ => by
            change L v = none
            cases hLv : L v with
            | none => rfl
            | some _ =>
              have hSv : S v = true := by rw [<- hSL]; simp [layerSupport, hLv]
              have := hsub v hSv; rw [ha] at this; cases this
          | Fin.mk (_ + 1) h => by simp at h
        disjoint := fun i j hne => False.elim (hne (Fin.ext (by
          have hi : i.val < 1 := i.isLt; have hj : j.val < 1 := j.isLt; omega))) }
      (by simp [hsz])
  | active, k :: k2 :: ks, S :: S2 :: Ss, L :: L2 :: ls,
    ValidSupportPartitionOn.cons _ _ _ _ _ hsub hcard hrest, _, hpos, hlast, hmap => by
    have hSL : layerSupport L = S := (List.cons.inj hmap).1
    have hsz : layerSize L = k := by unfold layerSize; rw [hSL, hcard]
    have hrec := partition_to_validLayerFormOn hrest (List.cons_ne_nil _ _)
      (fun x hx => hpos x (List.mem_cons_of_mem k hx))
      (fun _ => by have := hlast (List.cons_ne_nil _ _); rwa [List.getLast_cons (List.cons_ne_nil _ _)] at this)
      (List.cons.inj hmap).2
    have htv := hrec.1
    refine And.intro
      { nonempty := List.cons_ne_nil _ _
        layer_pos := fun M hM => (List.mem_cons.mp hM).elim
          (fun e => by subst e; rw [hsz]; exact hpos k (List.mem_cons_self ..)) (htv.layer_pos M)
        last_ge_two := by rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact htv.last_ge_two
        cover := fun v ha => by
          by_cases hSv : S v = true
          . exact Exists.intro (Fin.mk 0 (by simp)) (by change layerSupport L v = true; rw [hSL]; exact hSv)
          . have hSf : S v = false := by cases h : S v <;> simp_all
            match htv.cover v (by simp [ha, hSf]) with
            | Exists.intro i hi => exact Exists.intro (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)) hi
        inactive_none := fun v ha i => match i with
          | Fin.mk 0 _ => by
            change L v = none
            cases hLv : L v with
            | none => rfl
            | some _ =>
              have hSv : S v = true := by rw [<- hSL]; simp [layerSupport, hLv]
              have := hsub v hSv; rw [ha] at this; cases this
          | Fin.mk (j + 1) hj => htv.inactive_none v (by simp [ha]) (Fin.mk j (by simp at hj; omega))
        disjoint := fun i j hne v hvi => match i, j with
          | Fin.mk 0 _, Fin.mk 0 _ => False.elim (hne (Fin.ext rfl))
          | Fin.mk 0 _, Fin.mk (j' + 1) hj => by
            have hSv : S v = true := by rw [<- hSL]; exact hvi
            exact htv.inactive_none v (by simp [hSv]) (Fin.mk j' (by simp at hj; omega))
          | Fin.mk (i' + 1) hi, Fin.mk 0 _ => by
            change L v = none
            cases hLv : L v with
            | none => rfl
            | some _ =>
              have hSv : S v = true := by rw [<- hSL]; simp [layerSupport, hLv]
              have hnone := htv.inactive_none v (by simp [hSv]) (Fin.mk i' (by simp at hi; omega))
              have hvi' : (((L2 :: ls)[i']'(by simp at hi; omega)) v).isSome = true := hvi
              simp [hnone] at hvi'
          | Fin.mk (i' + 1) hi, Fin.mk (j' + 1) hj =>
            htv.disjoint (Fin.mk i' (by simp at hi; omega)) (Fin.mk j' (by simp at hj; omega))
              (fun e => hne (Fin.ext (congrArg Nat.succ (congrArg Fin.val e)))) v hvi }
      (by simp [hsz, hrec.2])
  | _, [], _, _, _, hne, _, _, _ => False.elim (hne rfl)
  | _, [_], [_], [], _, _, _, _, hmap => by cases hmap
  | _, [_], [_], _ :: _ :: _, _, _, _, _, hmap => by cases hmap
  | _, _ :: _ :: _, _ :: _ :: _, [], _, _, _, _, hmap => by cases hmap
  | _, _ :: _ :: _, _ :: _ :: _, [_], _, _, _, _, hmap => by cases hmap
  | _, [_], [], _, h, _, _, _, _ => by cases h
  | _, [_], _ :: _ :: _, _, h, _, _, _, _ => by cases h with | cons _ _ _ _ _ _ _ hr => cases hr
  | _, _ :: _ :: _, [], _, h, _, _, _, _ => by cases h
  | _, _ :: _ :: _, [_], _, h, _, _, _, _ => by cases h with | cons _ _ _ _ _ _ _ hr => cases hr

/-- Every `ValidLayerFormOn` has `ValidSymDecomp (layers.map layerSize) (layers.map layerSymClasses)`. -/
theorem validLayerFormOn_validSymDecomp {n : Nat} :
    forall {active : Fin n -> Bool} {layers : List (Layer n)},
      ValidLayerFormOn active layers -> ValidSymDecomp (layers.map layerSize) (layers.map layerSymClasses)
  | _, [], hv => False.elim (hv.nonempty rfl)
  | _, [L], hv =>
    let hb := layerSymClasses_bounds L (hv.layer_pos L (List.mem_cons_self ..))
    ValidSymDecomp.cons hb.1 hb.2 ValidSymDecomp.nil
  | _, L :: _ :: _, hv =>
    let hb := layerSymClasses_bounds L (hv.layer_pos L (List.mem_cons_self ..))
    ValidSymDecomp.cons hb.1 hb.2 (validLayerFormOn_validSymDecomp (hv.tail (List.cons_ne_nil _ _)))

/-- Half of the Theorem 4.14 count (before the factor of `2` for outer bit `b`). -/
def ncfSymHalfCount (n s : Nat) : Nat :=
  ((validLayerCounts s).map (fun r =>
    ((layerComps n r).map (fun ks =>
      multinomial n ks * ((symDecomps ks s).map (prodLayerColorCount ks)).sum)).sum)).sum

/-- Exact Theorem 4.14 formula `N(n, s)` for the number of `n`-variable `s`-symmetric NCFs. -/
def ncfSymCount (n s : Nat) : Nat := 2 * ncfSymHalfCount n s

/-- Fixed `(ks, ts)` layer-list fiber cardinality: `multinomial n ks * prodLayerColorCount ks ts`. -/
private theorem hasCard_layers_ks_ts {n r s : Nat} {ks ts : List Nat}
    (hks : Membership.mem (layerComps n r) ks) (hts : Membership.mem (symDecomps ks s) ts) :
    HasCard {layers : List (Layer n) // ValidLayerFormOn (fun _ => true) layers /\
      layers.map layerSize = ks /\ layers.map layerSymClasses = ts}
      (multinomial n ks * prodLayerColorCount ks ts) := by
  have hk := (mem_layerComps_iff n r ks).mp hks
  have ht := (mem_symDecomps_iff ks s ts).mp hts
  have hne : Ne ks [] := fun h => by subst h; simp at hk; omega
  let Base := {Ss : List (Fin n -> Bool) // ValidSupportPartitionOn (fun _ => true) ks Ss}
  let Fib (b : Base) := {layers : List (Layer n) // layers.map layerSupport = b.val /\ layers.map layerSymClasses = ts}
  have e : Bij {layers : List (Layer n) // ValidLayerFormOn (fun _ => true) layers /\
      layers.map layerSize = ks /\ layers.map layerSymClasses = ts} (Sigma Fib) :=
    Bij.mk
      (fun p => Sigma.mk (Subtype.mk (p.val.map layerSupport) (by
          have hpart := validLayerFormOn_to_partition p.val (fun _ => true) p.property.1
          rwa [p.property.2.1] at hpart))
        (Subtype.mk p.val (And.intro rfl p.property.2.2)))
      (fun q => Subtype.mk q.2.val (by
        have hp := partition_to_validLayerFormOn q.1.property hne hk.2.2.2.1 hk.2.2.2.2 q.2.property.1
        exact And.intro hp.1 (And.intro hp.2 q.2.property.2)))
      (fun _ => rfl)
      (fun q => by
        cases q with
        | mk a b => cases a with
          | mk av ap => cases b with
            | mk bv bp => have heq := bp.1; subst heq; rfl)
  have hbase : HasCard Base (multinomial n ks) := by
    have hc := hasCard_validSupportPartitionOn ks (fun _ : Fin n => true) (by rw [subsetCard_all]; exact hk.2.2.1)
    rwa [subsetCard_all] at hc
  exact (hasCard_congr e).mpr (hasCard_sigma_const hbase (fun b => hasCard_layers_for_partition b.property ht.1))

/-- Theorem 4.14 (general form, valid for all `n >= 2` and `1 <= s <= n`):
the set of `n`-variable `s`-symmetric NCFs has exact cardinality `ncfSymCount n s`. -/
theorem thm4_14_card_all {n s : Nat} (hn : n >= 2) (hs1 : 1 <= s) (hsn : s <= n) :
    HasCard {f : BoolFun n // IsNCF f /\ IsSSymmetric f s} (ncfSymCount n s) := by
  have _ := hs1; have _ := hsn
  -- Step 1: bijection `f <-> lf` via Theorem 2.1 (`thm2_1_layer_char`).
  have e1 : Bij {f : BoolFun n // IsNCF f /\ IsSSymmetric f s} {lf : LayerForm n // IsSSymmetric lf.eval s} :=
    Bij.mk
      (fun p => let h := (thm2_1_layer_char hn p.val).1.mp p.property.1
        Subtype.mk (Classical.choose h) (by rw [Classical.choose_spec h]; exact p.property.2))
      (fun q => Subtype.mk q.val.eval (And.intro (layerForm_to_ncf q.val) q.property))
      (fun p => Subtype.ext (Classical.choose_spec ((thm2_1_layer_char hn p.val).1.mp p.property.1)))
      (fun q => Subtype.ext (layerForm_unique
        (Classical.choose_spec ((thm2_1_layer_char hn q.val.eval).1.mp (layerForm_to_ncf q.val)))))
  -- Step 2: `lf <-> (b, layers)` using Proposition 4.9.
  let GoodLayers := {layers : List (Layer n) //
    ValidLayerFormOn (fun _ => true) layers /\ (layers.map layerSymClasses).sum = s}
  have e2 : Bij {lf : LayerForm n // IsSSymmetric lf.eval s} (Prod Bool GoodLayers) :=
    Bij.mk
      (fun q => (q.val.b, Subtype.mk q.val.layers (And.intro q.val.valid
        (by rw [<- (prop4_9_symClassCount q.val).2]; exact q.property))))
      (fun p => Subtype.mk (LayerForm.mk p.2.val p.1 p.2.property.1)
        (by unfold IsSSymmetric; rw [(prop4_9_symClassCount _).2]; exact p.2.property.2))
      (fun q => Subtype.ext (LayerForm.ext rfl rfl)) (fun _ => rfl)
  -- Step 3: decompose `GoodLayers` over `(r, ks, ts)`.
  let FibT (ks : List Nat) (ts : List Nat) :=
    {layers : List (Layer n) // ValidLayerFormOn (fun _ => true) layers /\
      layers.map layerSize = ks /\ layers.map layerSymClasses = ts}
  let FibK (r : Nat) (ks : List Nat) := Sigma (fun t : {ts // Membership.mem (symDecomps ks s) ts} => FibT ks t.val)
  let FibR (r : Nat) := Sigma (fun k : {ks // Membership.mem (layerComps n r) ks} => FibK r k.val)
  let TotalSig := Sigma (fun r : {r // Membership.mem (validLayerCounts s) r} => FibR r.val)
  have e3 : Bij GoodLayers TotalSig :=
    Bij.mk
      (fun g =>
        let lf : LayerForm n := LayerForm.mk g.val false g.property.1
        have hsym : IsSSymmetric lf.eval s := by
          unfold IsSSymmetric; rw [(prop4_9_symClassCount lf).2]; exact g.property.2
        have hrb := (prop4_7_bounds lf).2 s hsym
        have hle_s : g.val.length <= s := Nat.le_trans hrb.2 (Nat.min_le_right _ _)
        have hrmem : Membership.mem (validLayerCounts s) g.val.length :=
          List.mem_filter.mpr (And.intro (List.mem_range.mpr (by omega))
            (decide_eq_true (by unfold LayerForm.numLayers at hrb; exact hrb.1)))
        have hkmem : Membership.mem (layerComps n g.val.length) (g.val.map layerSize) :=
          (mem_layerComps_iff n g.val.length _).mpr (And.intro (List.length_map ..)
            (And.intro (by have := lf.numLayers_bounds.1; exact this)
              (And.intro (by exact lf.layerStructure_sum)
                (And.intro (fun k hk => match List.mem_map.mp hk with
                    | Exists.intro L (And.intro hL hLk) => by rw [<- hLk]; exact g.property.1.layer_pos L hL)
                  (fun hne => by
                    rw [List.getLast_map hne]; exact g.property.1.last_ge_two)))))
        have htmem : Membership.mem (symDecomps (g.val.map layerSize) s) (g.val.map layerSymClasses) :=
          (mem_symDecomps_iff _ s _).mpr (And.intro (validLayerFormOn_validSymDecomp g.property.1) g.property.2)
        Sigma.mk (Subtype.mk g.val.length hrmem)
          (Sigma.mk (Subtype.mk (g.val.map layerSize) hkmem)
            (Sigma.mk (Subtype.mk (g.val.map layerSymClasses) htmem)
              (Subtype.mk g.val (And.intro g.property.1 (And.intro rfl rfl))))))
      (fun t => Subtype.mk t.2.2.2.val (And.intro t.2.2.2.property.1 (by
        rw [t.2.2.2.property.2.2]; exact ((mem_symDecomps_iff _ s _).mp t.2.2.1.property).2)))
      (fun _ => rfl)
      (fun t => by
        cases t with
        | mk r1 t1 => cases r1 with | mk rv hr => cases t1 with
          | mk k1 t2 => cases k1 with | mk kv hk => cases t2 with
            | mk ts1 g => cases ts1 with | mk tsv hts => cases g with
              | mk ls hls =>
                have hlv : ls.length = rv := by
                  have h1 := ((mem_layerComps_iff n rv kv).mp hk).1
                  have h2 := congrArg List.length hls.2.1; simp at h2; omega
                subst hlv
                have hkv : ls.map layerSize = kv := hls.2.1; subst hkv
                have htsv : ls.map layerSymClasses = tsv := hls.2.2; subst htsv
                rfl)
  have htot : HasCard TotalSig (ncfSymHalfCount n s) := by
    unfold ncfSymHalfCount
    apply hasCard_sigma_list (validLayerCounts s) (nodup_filter _ List.nodup_range)
    intro r _
    apply hasCard_sigma_list (layerComps n r) (layerComps_nodup n r)
    intro ks hks
    rw [<- liiz21_sum_map_mul_left (multinomial n ks) (prodLayerColorCount ks) (symDecomps ks s)]
    exact hasCard_sigma_list (symDecomps ks s) (symDecomps_nodup ks s)
      (fun ts => multinomial n ks * prodLayerColorCount ks ts) (fun ts hts => hasCard_layers_ks_ts hks hts)
  have hgood : HasCard GoodLayers (ncfSymHalfCount n s) := (hasCard_congr e3).mpr htot
  exact (hasCard_congr (e1.trans e2)).mpr (hasCard_prod hasCard_bool hgood)

/-- Theorem 4.14 (Li-Ingram-Zhang 2021): for `n >= 3` and `2 <= s <= n - 1`, the set of
`n`-variable `s`-symmetric NCFs has exact cardinality `ncfSymCount n s`. -/
theorem thm4_14_card {n s : Nat} (hn : n >= 3) (hs2 : 2 <= s) (hsn : s <= n - 1) :
    HasCard {f : BoolFun n // IsNCF f /\ IsSSymmetric f s} (ncfSymCount n s) :=
  thm4_14_card_all (by omega) (by omega) (by omega)

/-- Proposition 4.12 (value): for `n >= 2`, `ncfSymCount n 1 = 4`. -/
theorem ncfSymCount_one {n : Nat} (hn : n >= 2) : ncfSymCount n 1 = 4 := by
  have hvl : validLayerCounts 1 = [1] := by decide
  have hlc : layerComps n 1 = [[n]] := by unfold layerComps; simp [hn]
  have hsd : symDecomps [n] 1 = [[1]] := by
    unfold symDecomps
    have h1 : 1 <= n /\ 1 <= 1 := by omega
    simp [h1]; rfl
  unfold ncfSymCount ncfSymHalfCount
  rw [hvl]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [hlc]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [hsd]; simp [multinomial, choose_self, prodLayerColorCount, layerColorCount]

/-- Proposition 4.12 (Proposition 3.9 in Rosenkrantz et al. 2019):
for `n >= 2`, there are exactly `4` totally symmetric NCFs: `x_1...x_n`, `x_1...x_n ^ 1`,
`(x_1^1)...(x_n^1)`, and `(x_1^1)...(x_n^1) ^ 1`. -/
theorem prop4_12_totally_symmetric {n : Nat} (hn : n >= 2) :
    ncfSymCount n 1 = 4 /\
    HasCard {f : BoolFun n // IsNCF f /\ IsTotallySymmetric f} 4 /\
    (forall f : BoolFun n, IsNCF f /\ IsTotallySymmetric f <->
      exists a b : Bool, f = evalLayerForm [constLayer (fun _ => true) a] b) := by
  have h4 := ncfSymCount_one hn
  have hcard : HasCard {f : BoolFun n // IsNCF f /\ IsTotallySymmetric f} 4 := by
    rw [<- h4]; exact thm4_14_card_all hn (Nat.le_refl 1) (by omega)
  refine And.intro h4 (And.intro hcard fun f => Iff.intro (fun hp => ?_) (fun hex => ?_))
  . match (thm2_1_layer_char hn f).1.mp hp.1 with
    | Exists.intro lf hlf =>
      have hsym : IsSSymmetric lf.eval 1 := by rw [hlf]; exact hp.2
      have hrb := (prop4_7_bounds lf).2 1 hsym
      have hr1 : lf.layers.length = 1 := by have := lf.numLayers_bounds.1; unfold LayerForm.numLayers at hrb this; omega
      match hls : lf.layers with
      | [L] =>
        have htwo : layerHasTwoInputs L = false := by
          have hsc := (prop4_9_symClassCount lf).2
          rw [hlf, hp.2, hls] at hsc; simp [layerSymClasses] at hsc
          cases h : layerHasTwoInputs L <;> simp [h] at hsc |-
        have hsup : layerSupport L = (fun _ => true) := funext fun v => by
          have hv_cov := lf.valid.cover v rfl
          match hv_cov with
          | Exists.intro i hi =>
            have hmem : L = lf.layers[i.val] := by
              cases i with
              | mk iv hiv => match iv with
                | 0 => simp [hls]
                | _ + 1 => simp [hls] at hiv
            change (L v).isSome = true
            rw [hmem]; exact hi
        have hv0 : (L (Fin.mk 0 (by omega))).isSome = true := congrFun hsup (Fin.mk 0 (by omega))
        cases hL0 : L (Fin.mk 0 (by omega)) with
        | none => simp [hL0] at hv0
        | some a0 =>
          have hLeq : L = constLayer (fun _ => true) a0 := funext fun v => by
            have hvs : (L v).isSome = true := congrFun hsup v
            cases hLv : L v with
            | none => simp [hLv] at hvs
            | some av =>
              by_cases heq : av = a0
              . subst heq; rfl
              . exfalso
                have hf : layerHasInput L false = true := (layerHasInput_eq_true_iff L false).mpr (by
                  cases a0 <;> cases av
                  . exact False.elim (heq rfl)
                  . exact Exists.intro _ hL0
                  . exact Exists.intro _ hLv
                  . exact False.elim (heq rfl))
                have ht : layerHasInput L true = true := (layerHasInput_eq_true_iff L true).mpr (by
                  cases a0 <;> cases av
                  . exact False.elim (heq rfl)
                  . exact Exists.intro _ hLv
                  . exact Exists.intro _ hL0
                  . exact False.elim (heq rfl))
                simp [layerHasTwoInputs, hf, ht] at htwo
          exact Exists.intro a0 (Exists.intro lf.b (by rw [<- hlf]; unfold LayerForm.eval; rw [hls, hLeq]))
      | [] | _ :: _ :: _ => simp [hls] at hr1
  . match hex with
    | Exists.intro a (Exists.intro b hf) =>
      let L := constLayer (fun _ : Fin n => true) a
      have hsup : layerSupport L = (fun _ => true) := funext fun _ => rfl
      have hv : ValidLayerFormOn (fun _ => true) [L] :=
        (partition_to_validLayerFormOn (ValidSupportPartitionOn.cons (fun _ => true) n [] (fun _ => true) []
          (fun _ h => h) (subsetCard_all n) (ValidSupportPartitionOn.nil _ (fun _ => rfl)))
          (List.cons_ne_nil _ _) (fun k hk => by simp at hk; omega) (fun _ => by simpa using hn)
          (by simp [hsup])).1
      let lf : LayerForm n := LayerForm.mk [L] b hv
      have htwo : layerHasTwoInputs L = false := by
        unfold layerHasTwoInputs
        have hno : layerHasInput L (!a) = false := by
          cases h : layerHasInput L (!a); rfl
          match (layerHasInput_eq_true_iff _ _).mp h with
          | Exists.intro _ hL => cases a <;> simp [L, constLayer] at hL
        cases a with
        | false => simp at hno; simp [hno]
        | true => simp at hno; simp [hno]
      have hfeq : f = lf.eval := hf
      rw [hfeq]
      exact And.intro (layerForm_to_ncf lf) (by
        unfold IsTotallySymmetric; rw [(prop4_9_symClassCount lf).2]; simp [lf, layerSymClasses, htwo])

/-- Equation (4) layer-count formula: number of `n`-variable NCFs with exactly `r` layers. -/
def ncfLayerCount (n r : Nat) : Nat :=
  2 ^ (n + 1) * ((layerComps n r).map (multinomial n)).sum

/-- Total number of `n`-variable NCFs (sum of Equation (4) over `r = 1 .. n - 1`). -/
def totalNCFCount (n : Nat) : Nat :=
  (((List.range n).filter (fun r => decide (1 <= r))).map (ncfLayerCount n)).sum

/-- Equation (4) (Corollary 4.9 in Li et al. 2013, proved inline zero-BB):
for `n >= 2` and any `r`, the `n`-variable NCFs with `r` layers have cardinality `ncfLayerCount n r`. -/
theorem eq4_layer_count {n : Nat} (hn : n >= 2) (r : Nat) :
    HasCard {f : BoolFun n // exists lf : LayerForm n, lf.eval = f /\ lf.numLayers = r} (ncfLayerCount n r) := by
  have _ := hn
  have e1 : Bij {f : BoolFun n // exists lf : LayerForm n, lf.eval = f /\ lf.numLayers = r}
      (Prod Bool {layers : List (Layer n) // ValidLayerFormOn (fun _ => true) layers /\ layers.length = r}) :=
    Bij.mk
      (fun p => let lf := Classical.choose p.property
        (lf.b, Subtype.mk lf.layers (And.intro lf.valid (Classical.choose_spec p.property).2)))
      (fun q => Subtype.mk (evalLayerForm q.2.val q.1)
        (Exists.intro (LayerForm.mk q.2.val q.1 q.2.property.1) (And.intro rfl q.2.property.2)))
      (fun p => Subtype.ext (Classical.choose_spec p.property).1)
      (fun q => by
        let lf : LayerForm n := LayerForm.mk q.2.val q.1 q.2.property.1
        have hpf : exists lf' : LayerForm n, lf'.eval = evalLayerForm q.2.val q.1 /\ lf'.numLayers = r :=
          Exists.intro lf (And.intro rfl q.2.property.2)
        have huniq : Classical.choose hpf = lf := layerForm_unique (Classical.choose_spec hpf).1
        cases q with
        | mk b l =>
          cases l
          exact Prod.ext (congrArg LayerForm.b huniq)
            (Subtype.ext (congrArg LayerForm.layers huniq)))
  let FibK (ks : List Nat) :=
    {layers : List (Layer n) // ValidLayerFormOn (fun _ => true) layers /\ layers.map layerSize = ks}
  have e2 : Bij {layers : List (Layer n) // ValidLayerFormOn (fun _ => true) layers /\ layers.length = r}
      (Sigma (fun k : {ks // Membership.mem (layerComps n r) ks} => FibK k.val)) :=
    Bij.mk
      (fun l =>
        let lf : LayerForm n := LayerForm.mk l.val false l.property.1
        have hk : Membership.mem (layerComps n r) (l.val.map layerSize) :=
          (mem_layerComps_iff n r _).mpr (And.intro (by simp [l.property.2])
            (And.intro (by
                have h1 := lf.numLayers_bounds.1
                have h2 : lf.numLayers = r := l.property.2
                omega)
              (And.intro lf.layerStructure_sum
                (And.intro (fun k hk => match List.mem_map.mp hk with
                    | Exists.intro L (And.intro hL hLk) => by rw [<- hLk]; exact l.property.1.layer_pos L hL)
                  (fun hne => by rw [List.getLast_map hne]; exact l.property.1.last_ge_two)))))
        Sigma.mk (Subtype.mk (l.val.map layerSize) hk) (Subtype.mk l.val (And.intro l.property.1 rfl)))
      (fun s => Subtype.mk s.2.val (And.intro s.2.property.1 (by
        have h1 := ((mem_layerComps_iff n r s.1.val).mp s.1.property).1
        have h2 := congrArg List.length s.2.property.2; simp at h2; omega)))
      (fun _ => rfl)
      (fun s => by cases s with | mk k l => cases k with | mk kv hk => cases l with
        | mk lv hlv => have hkv := hlv.2; subst hkv; rfl)
  have hfib : forall ks, Membership.mem (layerComps n r) ks ->
      HasCard (FibK ks) (multinomial n ks * 2 ^ n) := fun ks hks => by
    have hk := (mem_layerComps_iff n r ks).mp hks
    have hne : Ne ks [] := fun h => by subst h; simp at hk; omega
    let Base := {Ss : List (Fin n -> Bool) // ValidSupportPartitionOn (fun _ => true) ks Ss}
    let FibS (b : Base) := {layers : List (Layer n) // layers.map layerSupport = b.val}
    have es : Bij (FibK ks) (Sigma FibS) :=
      Bij.mk (fun p => Sigma.mk (Subtype.mk (p.val.map layerSupport) (by
            have hpart := validLayerFormOn_to_partition p.val (fun _ => true) p.property.1
            rwa [p.property.2] at hpart))
          (Subtype.mk p.val rfl))
        (fun q => Subtype.mk q.2.val
          (partition_to_validLayerFormOn q.1.property hne hk.2.2.2.1 hk.2.2.2.2 q.2.property))
        (fun _ => rfl)
        (fun q => by
          cases q with
          | mk a b => cases a with
            | mk av ap => cases b with
              | mk bv bp => have heq : bv.map layerSupport = av := bp; subst heq; rfl)
    have hbase : HasCard Base (multinomial n ks) := by
      have hc := hasCard_validSupportPartitionOn ks (fun _ : Fin n => true) (by rw [subsetCard_all]; exact hk.2.2.1)
      rwa [subsetCard_all] at hc
    exact (hasCard_congr es).mpr (hasCard_sigma_const hbase (fun b => by
      have hc := hasCard_layers_all_for_partition b.property; rwa [hk.2.2.1] at hc))
  have hsig := hasCard_sigma_list (layerComps n r) (layerComps_nodup n r) (fun ks => multinomial n ks * 2 ^ n) hfib
  have hsum : ((layerComps n r).map (fun ks => multinomial n ks * 2 ^ n)).sum =
      2 ^ n * ((layerComps n r).map (multinomial n)).sum := by
    rw [<- liiz21_sum_map_mul_left (2 ^ n) (multinomial n)]
    congr 1; exact List.map_congr_left fun ks _ => Nat.mul_comm _ _
  rw [hsum] at hsig
  have hprod := hasCard_prod hasCard_bool ((hasCard_congr e2).mpr hsig)
  have hpow : 2 * (2 ^ n * ((layerComps n r).map (multinomial n)).sum) = ncfLayerCount n r := by
    unfold ncfLayerCount; rw [<- Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]
  rw [hpow] at hprod
  exact (hasCard_congr e1).mpr hprod

/-- The unique maximal-layer composition of `n >= 2` is `[1, ..., 1, 2]` (`n - 2` ones followed by `2`). -/
theorem layerComps_max {n : Nat} (hn : n >= 2) :
    layerComps n (n - 1) = [List.replicate (n - 2) 1 ++ [2]] := by
  let target := List.replicate (n - 2) 1 ++ [2]
  have hmem_t : Membership.mem (layerComps n (n - 1)) target :=
    (mem_layerComps_iff n (n - 1) target).mpr (And.intro (by simp [target]; omega)
      (And.intro (by omega) (And.intro (by simp [target]; omega)
        (And.intro (fun k hk => by simp [target] at hk; cases hk with | inl h => omega | inr h => omega)
          (fun _ => by simp [target])))))
  have huniq : forall ks, Membership.mem (layerComps n (n - 1)) ks -> ks = target := fun ks hks => by
    have hp := (mem_layerComps_iff n (n - 1) ks).mp hks
    have hne : Ne ks [] := fun h => by subst h; simp at hp; omega
    have hinit : forall (l : List Nat), (forall x, Membership.mem l x -> 1 <= x) ->
        l.length <= l.sum /\ (l.sum = l.length -> l = List.replicate l.length 1) := fun l => by
      induction l with
      | nil => intro _; exact And.intro (Nat.le_refl 0) (fun _ => rfl)
      | cons a tl ih =>
        intro h1
        have ha := h1 a (List.mem_cons_self ..)
        have iht := ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
        exact And.intro (by simp; omega) (fun heq => by
          have ha1 : a = 1 := by simp at heq; omega
          subst ha1
          have htl := iht.2 (by simp at heq; omega)
          rw [List.length_cons, List.replicate_succ, <- htl])
    have hdrop := dropLast_append_getLast ks hne
    have hdl_len : ks.dropLast.length = n - 2 := by rw [List.length_dropLast, hp.1]; omega
    have hlast_ge := hp.2.2.2.2 hne
    have hdl_ge := (hinit ks.dropLast (fun x hx => hp.2.2.2.1 x (List.dropLast_subset _ hx))).1
    have hsum_split : ks.dropLast.sum + ks.getLast hne = n := by
      have := congrArg List.sum hdrop; rw [List.sum_append] at this; simpa [hp.2.2.1] using this
    have hlast_eq : ks.getLast hne = 2 := by omega
    have hdl_eq : ks.dropLast = List.replicate (n - 2) 1 := by
      rw [<- hdl_len]
      exact (hinit ks.dropLast (fun x hx => hp.2.2.2.1 x (List.dropLast_subset _ hx))).2 (by omega)
    rw [<- hdrop, hdl_eq, hlast_eq]
  cases hlc : layerComps n (n - 1) with
  | nil => rw [hlc] at hmem_t; cases hmem_t
  | cons a tl =>
    have ha : a = target := huniq a (by rw [hlc]; exact List.mem_cons_self ..)
    subst ha
    cases tl with
    | nil => rfl
    | cons b _ =>
      have hb : b = target := huniq b (by rw [hlc]; exact List.mem_cons_of_mem target (List.mem_cons_self ..))
      have hnd := layerComps_nodup n (n - 1); rw [hlc] at hnd
      exact False.elim ((List.nodup_cons.mp hnd).1 (by rw [hb]; exact List.mem_cons_self ..))

/-- `prodFact (List.replicate m 1 ++ [2]) = 2`. -/
theorem prodFact_max : forall m : Nat, prodFact (List.replicate m 1 ++ [2]) = 2
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, prodFact, fact, prodFact_max m]

/-- Equation (4) at maximal layer count `r = n - 1`: `ncfLayerCount n (n - 1) = n! * 2^n` (for `n >= 2`). -/
theorem eq4_max_layers {n : Nat} (hn : n >= 2) : ncfLayerCount n (n - 1) = fact n * 2 ^ n := by
  unfold ncfLayerCount; rw [layerComps_max hn]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hmul := multinomial_mul_prodFact (List.replicate (n - 2) 1 ++ [2]) n
    (by simp; omega)
  rw [prodFact_max] at hmul
  calc 2 ^ (n + 1) * multinomial n (List.replicate (n - 2) 1 ++ [2])
      = 2 ^ n * (multinomial n (List.replicate (n - 2) 1 ++ [2]) * 2) := by
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2]
    _ = 2 ^ n * fact n := by rw [hmul]
    _ = fact n * 2 ^ n := Nat.mul_comm _ _

/-- Total NCF identity: summing `ncfSymCount n s` over `s = 1 .. n` equals `totalNCFCount n`
(double-counting `{f : BoolFun n // IsNCF f}` by symmetry classes vs. layer count). -/
theorem sum_ncfSymCount_eq_totalNCF {n : Nat} (hn : n >= 2) :
    HasCard {f : BoolFun n // IsNCF f} (totalNCFCount n) /\
    (((List.range (n + 1)).filter (fun s => decide (1 <= s))).map (ncfSymCount n)).sum = totalNCFCount n := by
  let SList := (List.range (n + 1)).filter (fun s => decide (1 <= s))
  let RList := (List.range n).filter (fun r => decide (1 <= r))
  have eS : Bij {f : BoolFun n // IsNCF f}
      (Sigma (fun s : {s // Membership.mem SList s} => {f : BoolFun n // IsNCF f /\ IsSSymmetric f s.val})) :=
    Bij.mk (fun p => Sigma.mk (Subtype.mk (symClassCount p.val) (List.mem_filter.mpr (And.intro
        (List.mem_range.mpr (Nat.lt_succ_of_le (symClassCount_le_n p.val)))
        (decide_eq_true (symClassCount_pos (by omega) p.val))))) (Subtype.mk p.val (And.intro p.property rfl)))
      (fun q => Subtype.mk q.2.val q.2.property.1) (fun _ => rfl)
      (fun q => by cases q with | mk s f => cases s with | mk sv _ => cases f with | mk fv hfv =>
        have h := hfv.2; unfold IsSSymmetric at h; subst h; rfl)
  have eR : Bij {f : BoolFun n // IsNCF f}
      (Sigma (fun r : {r // Membership.mem RList r} =>
        {f : BoolFun n // exists lf : LayerForm n, lf.eval = f /\ lf.numLayers = r.val})) :=
    Bij.mk (fun p =>
        let h := (thm2_1_layer_char hn p.val).1.mp p.property
        let lf := Classical.choose h
        have hb := lf.numLayers_bounds
        Sigma.mk (Subtype.mk lf.numLayers (List.mem_filter.mpr (And.intro
          (List.mem_range.mpr (by omega)) (decide_eq_true hb.1))))
          (Subtype.mk p.val (Exists.intro lf (And.intro (Classical.choose_spec h) rfl))))
      (fun q => Subtype.mk q.2.val (match q.2.property with
        | Exists.intro lf (And.intro hev _) => by rw [<- hev]; exact layerForm_to_ncf lf))
      (fun _ => rfl)
      (fun q => by cases q with | mk r f => cases r with | mk rv hr => cases f with | mk fv hfv =>
        match hfv with
        | Exists.intro lf (And.intro hev hlen) =>
          have hch := (thm2_1_layer_char hn fv).1.mp (by rw [<- hev]; exact layerForm_to_ncf lf)
          have huniq : Classical.choose hch = lf := layerForm_unique ((Classical.choose_spec hch).trans hev.symm)
          have hrv : (Classical.choose hch).numLayers = rv := by rw [huniq, hlen]
          subst hrv; simp)
  have hcS : HasCard {f : BoolFun n // IsNCF f} (SList.map (ncfSymCount n)).sum :=
    (hasCard_congr eS).mpr (hasCard_sigma_list SList (nodup_filter _ List.nodup_range) (ncfSymCount n)
      (fun s hs => by
        have hp := List.mem_filter.mp hs
        exact thm4_14_card_all hn (of_decide_eq_true hp.2) (Nat.lt_succ_iff.mp (List.mem_range.mp hp.1))))
  have hcR : HasCard {f : BoolFun n // IsNCF f} (totalNCFCount n) :=
    (hasCard_congr eR).mpr (hasCard_sigma_list RList (nodup_filter _ List.nodup_range) (ncfLayerCount n)
      (fun r _ => eq4_layer_count hn r))
  exact And.intro hcR (hasCard_unique hcS hcR)

/-- Corollary 3.3 in Rosenkrantz et al. 2019 (proved inline from `thm4_14_card_all`):
for `n >= 2` and `1 <= s <= n`, `1 <= ncfSymCount n s`; hence for every `s`, there exists an `n`-variable
NCF that is NOT `s`-symmetric (in particular, not `(n - 1)`-symmetric). -/
theorem cor_rosenkrantz_3_3 {n : Nat} (hn : n >= 2) :
    (forall s : Nat, 1 <= s -> s <= n -> 1 <= ncfSymCount n s) /\
    (forall s : Nat, exists f : BoolFun n, IsNCF f /\ Not (IsSSymmetric f s)) := by
  have hge_mem : forall {alpha : Type} (l : List alpha) (g : alpha -> Nat) (a : alpha),
      Membership.mem l a -> g a <= (l.map g).sum := fun l g a ha => by
    induction l with
    | nil => cases ha
    | cons x tl ih => cases List.mem_cons.mp ha with
      | inl e => subst e; simp
      | inr h => have := ih h; simp; omega
  have hpos : forall s : Nat, 1 <= s -> s <= n -> 1 <= ncfSymCount n s := fun s hs1 hsn => by
    by_cases h1 : s = 1
    . subst h1; rw [ncfSymCount_one hn]; omega
    . have hs2 : 2 <= s := by omega
      let r := s - 1
      let ks := List.replicate (s - 2) 1 ++ [n - (s - 2)]
      let ts := List.replicate (s - 2) 1 ++ [2]
      have hr : Membership.mem (validLayerCounts s) r :=
        List.mem_filter.mpr (And.intro (List.mem_range.mpr (by omega)) (decide_eq_true (by omega)))
      have hks : Membership.mem (layerComps n r) ks :=
        (mem_layerComps_iff n r ks).mpr (And.intro (by simp [ks, r]; omega)
          (And.intro (by omega) (And.intro (by simp [ks]; omega)
            (And.intro (fun k hk => by simp [ks] at hk; cases hk with | inl h => omega | inr h => omega)
              (fun _ => by simp [ks]; omega)))))
      have hvsd : forall m k : Nat, 2 <= k ->
          ValidSymDecomp (List.replicate m 1 ++ [k]) (List.replicate m 1 ++ [2]) := fun m k hk => by
        induction m with
        | zero => exact ValidSymDecomp.cons (by omega) (by omega) ValidSymDecomp.nil
        | succ m ih => exact ValidSymDecomp.cons (Nat.le_refl 1) (by omega) ih
      have hts : Membership.mem (symDecomps ks s) ts :=
        (mem_symDecomps_iff ks s ts).mpr (And.intro (hvsd (s - 2) (n - (s - 2)) (by omega))
          (by simp [ts]; omega))
      have hmpos : 1 <= multinomial n ks := by
        have hmul := multinomial_mul_prodFact ks n (by simp [ks]; omega)
        have hf := fact_pos n
        by_cases hz : multinomial n ks = 0
        . rw [hz, Nat.zero_mul] at hmul; omega
        . omega
      have hcpos : forall m k : Nat, 2 <= k ->
          1 <= prodLayerColorCount (List.replicate m 1 ++ [k]) (List.replicate m 1 ++ [2]) := fun m k hk => by
        induction m with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, prodLayerColorCount, layerColorCount]
          have hge4 : 4 <= 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hk
          dsimp; omega
        | succ m ih =>
          simp only [List.replicate_succ, List.cons_append, prodLayerColorCount, layerColorCount]
          dsimp; omega
      have h1_le_inner : 1 <= ((symDecomps ks s).map (prodLayerColorCount ks)).sum :=
        Nat.le_trans (hcpos (s - 2) (n - (s - 2)) (by omega))
          (hge_mem (symDecomps ks s) (prodLayerColorCount ks) ts hts)
      have h1_le_ks : 1 <= multinomial n ks * ((symDecomps ks s).map (prodLayerColorCount ks)).sum :=
        Nat.mul_pos hmpos h1_le_inner
      let fks (ks' : List Nat) := multinomial n ks' * ((symDecomps ks' s).map (prodLayerColorCount ks')).sum
      have h1_le_r : 1 <= ((layerComps n r).map fks).sum :=
        Nat.le_trans h1_le_ks (hge_mem (layerComps n r) fks ks hks)
      let fr (r' : Nat) := ((layerComps n r').map fks).sum
      have h1_le_half : 1 <= ((validLayerCounts s).map fr).sum :=
        Nat.le_trans h1_le_r (hge_mem (validLayerCounts s) fr r hr)
      have hhalf_eq : ncfSymHalfCount n s = ((validLayerCounts s).map fr).sum := rfl
      unfold ncfSymCount; omega
  refine And.intro hpos fun s => ?_
  let s' := if s == 1 then 2 else 1
  have hs' : 1 <= s' /\ s' <= n /\ Ne s' s := by by_cases h : s = 1 <;> simp [s', h] <;> omega
  have hcard := thm4_14_card_all hn hs'.1 hs'.2.1
  have hlt : 0 < ncfSymCount n s' := hpos s' hs'.1 hs'.2.1
  match hcard with
  | Nonempty.intro e =>
    let p := e.invFun (Fin.mk 0 hlt)
    exact Exists.intro p.val (And.intro p.property.1 (fun heq => hs'.2.2 (p.property.2.symm.trans heq)))

/-- Helper: `symDecomps` on `[1, ..., 1, 2]` with target sum `m + 2` has a unique entry `[1, ..., 1, 2]`. -/
theorem symDecomps_max : forall m : Nat,
    symDecomps (List.replicate m 1 ++ [2]) (m + 2) = [List.replicate m 1 ++ [2]]
  | 0 => by decide
  | m + 1 => by
    have hstep : symDecomps (1 :: (List.replicate m 1 ++ [2])) ((m + 1) + 2) =
        (symDecomps (List.replicate m 1 ++ [2]) (m + 2)).map (fun rest => 1 :: rest) := by
      conv => lhs; unfold symDecomps
      simp
    simpa [List.replicate_succ, symDecomps_max m] using hstep

/-- Helper: `prodLayerColorCount` on `([1, ..., 1, 2], [1, ..., 1, 2])` equals `2 ^ (m + 1)`. -/
theorem prodLayerColorCount_max : forall m : Nat,
    prodLayerColorCount (List.replicate m 1 ++ [2]) (List.replicate m 1 ++ [2]) = 2 ^ (m + 1)
  | 0 => rfl
  | m + 1 => by
    simp only [List.replicate_succ, List.cons_append, prodLayerColorCount, layerColorCount]
    dsimp; rw [prodLayerColorCount_max m, Nat.pow_succ, Nat.mul_comm]
    rfl

/-- Theorem 4.11 (guarded `n >= 2`, proved inline zero-BB):
there are exactly `n! * 2 ^ (n - 1)` strongly asymmetric `n`-variable NCFs with `n - 1` layers. -/
theorem thm4_11_max_layers {n : Nat} (hn : n >= 2) :
    HasCard {f : BoolFun n // exists lf : LayerForm n, lf.eval = f /\ lf.numLayers = n - 1 /\ IsStronglyAsymmetric f}
      (fact n * 2 ^ (n - 1)) := by
  let ks := List.replicate (n - 2) 1 ++ [2]
  have hks : Membership.mem (layerComps n (n - 1)) ks := by rw [layerComps_max hn]; exact List.mem_cons_self ..
  have hts : Membership.mem (symDecomps ks n) ks := by
    have h := symDecomps_max (n - 2); rw [show n - 2 + 2 = n by omega] at h; rw [h]; exact List.mem_cons_self ..
  let LayersMax := {layers : List (Layer n) // ValidLayerFormOn (fun _ => true) layers /\
    layers.map layerSize = ks /\ layers.map layerSymClasses = ks}
  have e : Bij {f : BoolFun n // exists lf : LayerForm n, lf.eval = f /\ lf.numLayers = n - 1 /\ IsStronglyAsymmetric f}
      (Prod Bool LayersMax) :=
    Bij.mk
      (fun p =>
        let lf := Classical.choose p.property
        have hsp := Classical.choose_spec p.property
        have hlen : lf.layers.length = n - 1 := hsp.2.1
        have hks_eq : lf.layers.map layerSize = ks := by
          have hmem : Membership.mem (layerComps n (n - 1)) (lf.layers.map layerSize) :=
            (mem_layerComps_iff n (n - 1) _).mpr (And.intro (by simp [hlen])
              (And.intro (by omega) (And.intro lf.layerStructure_sum
                (And.intro (fun k hk => match List.mem_map.mp hk with
                    | Exists.intro L (And.intro hL hLk) => by rw [<- hLk]; exact lf.valid.layer_pos L hL)
                  (fun hne => by rw [List.getLast_map hne]; exact lf.valid.last_ge_two)))))
          rw [layerComps_max hn] at hmem; simpa using hmem
        have hts_eq : lf.layers.map layerSymClasses = ks := by
          have hnsym : IsSSymmetric lf.eval n := (prop4_10_stronglyAsymmetric_iff lf).mp (by rw [hsp.1]; exact hsp.2.2)
          have hsum : (lf.layers.map layerSymClasses).sum = n := by rw [<- (prop4_9_symClassCount lf).2]; exact hnsym
          have hmem : Membership.mem (symDecomps ks n) (lf.layers.map layerSymClasses) :=
            (mem_symDecomps_iff ks n _).mpr
              (And.intro (by rw [<- hks_eq]; exact validLayerFormOn_validSymDecomp lf.valid) hsum)
          have hsd := symDecomps_max (n - 2)
          rw [show n - 2 + 2 = n by omega] at hsd; rw [hsd] at hmem; simpa using hmem
        (lf.b, Subtype.mk lf.layers (And.intro lf.valid (And.intro hks_eq hts_eq))))
      (fun q =>
        let lf : LayerForm n := LayerForm.mk q.2.val q.1 q.2.property.1
        Subtype.mk lf.eval (Exists.intro lf (And.intro rfl (And.intro
          (by
            unfold LayerForm.numLayers; dsimp [lf]
            have h := congrArg List.length q.2.property.2.1; simp [ks] at h; omega)
          ((prop4_10_stronglyAsymmetric_iff lf).mpr (by
            unfold IsSSymmetric; rw [(prop4_9_symClassCount lf).2, q.2.property.2.2]
            simp [ks]; omega))))))
      (fun p => Subtype.ext (Classical.choose_spec p.property).1)
      (fun q => by
        let lf : LayerForm n := LayerForm.mk q.2.val q.1 q.2.property.1
        have hpf : exists lf' : LayerForm n,
            lf'.eval = lf.eval /\ lf'.numLayers = n - 1 /\ IsStronglyAsymmetric lf.eval :=
          Exists.intro lf (And.intro rfl (And.intro
            (by
              unfold LayerForm.numLayers; dsimp [lf]
              have h := congrArg List.length q.2.property.2.1; simp [ks] at h; omega)
            ((prop4_10_stronglyAsymmetric_iff lf).mpr (by
              unfold IsSSymmetric; rw [(prop4_9_symClassCount lf).2, q.2.property.2.2]
              simp [ks]; omega))))
        have huniq : Classical.choose hpf = lf := layerForm_unique (Classical.choose_spec hpf).1
        cases q with
        | mk b l =>
          cases l
          exact Prod.ext (congrArg LayerForm.b huniq)
            (Subtype.ext (congrArg LayerForm.layers huniq)))
  have hcard := hasCard_prod hasCard_bool (hasCard_layers_ks_ts hks hts)
  have hmul := multinomial_mul_prodFact ks n (by simp [ks]; omega)
  rw [prodFact_max] at hmul
  have hcol := prodLayerColorCount_max (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega] at hcol
  have hnum : 2 * (multinomial n ks * prodLayerColorCount ks ks) = fact n * 2 ^ (n - 1) := by
    rw [hcol, <- Nat.mul_assoc, Nat.mul_comm 2 (multinomial n ks), hmul]
  rw [hnum] at hcard
  exact (hasCard_congr e).mpr hcard

/-- Negative control NC8: at `n = 1`, Theorem 4.11's formula `1! * 2^0 = 1` fails --
there are `2` strongly asymmetric 1-variable NCFs (`x_1` and `!x_1`), and `LayerForm 1` is empty. -/
theorem nc8_thm4_11_n1_fails :
    HasCard {f : BoolFun 1 // IsNCF f /\ IsStronglyAsymmetric f} 2 /\
    Ne 2 (fact 1 * 2 ^ (1 - 1)) /\ (LayerForm 1 -> False) := by
  have hsa1 : forall f : BoolFun 1, IsStronglyAsymmetric f := fun _ sigma _ => Perm.ext fun i =>
    Fin.ext (by have := i.isLt; have := (sigma.toFun i).isLt; omega)
  have hncf1 : forall f : BoolFun 1, IsNCF f <-> f (fun _ => false) = !(f (fun _ => true)) := fun f => by
    refine Iff.intro (fun hf => match hf with
      | Exists.intro hn (Exists.intro sigma (Exists.intro a (Exists.intro b hord))) => by
        have h0 := hord (fun _ => false); have h1 := hord (fun _ => true)
        unfold evalNCFFrom at h0 h1; simp only [Nat.zero_lt_one, dite_true] at h0 h1
        have hstep : forall x : Word 1,
            evalNCFFrom hn sigma a b (0 + 1) x = !(b (Fin.mk 0 (by omega))) := fun x => by
          unfold evalNCFFrom; simp
        rw [hstep] at h0 h1; rw [h0, h1]
        cases a (Fin.mk 0 (by omega)) <;> cases b (Fin.mk 0 (by omega)) <;> rfl)
      (fun hdiff => Exists.intro (Nat.le_refl 1) (Exists.intro (Perm.id 1)
        (Exists.intro (fun _ => false) (Exists.intro (fun _ => f (fun _ => false)) fun x => by
          unfold evalNCFFrom; simp only [Nat.zero_lt_one, dite_true, Perm.id]
          by_cases hx0 : x (Fin.mk 0 (by omega)) = false
          . have hx : x = (fun _ => false) := funext fun i => by
              have hi : i = Fin.mk 0 (by omega) := Fin.ext (by have := i.isLt; omega); rw [hi, hx0]
            simp [hx]
          . have hx1 : x (Fin.mk 0 (by omega)) = true := by
              cases h : x (Fin.mk 0 (by omega)) <;> simp_all
            have hx : x = (fun _ => true) := funext fun i => by
              have hi : i = Fin.mk 0 (by omega) := Fin.ext (by have := i.isLt; omega); rw [hi, hx1]
            rw [hx, hdiff]; unfold evalNCFFrom; simp))))
  have e : Bij {f : BoolFun 1 // IsNCF f /\ IsStronglyAsymmetric f} Bool :=
    Bij.mk (fun p => p.val (fun _ => false))
      (fun c => Subtype.mk (fun x => xor (x (Fin.mk 0 (by omega))) c)
        (And.intro ((hncf1 _).mpr (by cases c <;> rfl)) (hsa1 _)))
      (fun p => Subtype.ext (funext fun x => by
        have hd := (hncf1 p.val).mp p.property.1
        cases hx0 : x (Fin.mk 0 (by omega))
        . have hx : x = (fun _ => false) := funext fun i => by
            have hi : i = Fin.mk 0 (by omega) := Fin.ext (by have := i.isLt; omega); rw [hi, hx0]
          rw [hx]; cases p.val (fun _ => false) <;> rfl
        . have hx : x = (fun _ => true) := funext fun i => by
            have hi : i = Fin.mk 0 (by omega) := Fin.ext (by have := i.isLt; omega); rw [hi, hx0]
          rw [hx, hd]; cases p.val (fun _ => true) <;> rfl))
      (fun c => by cases c <;> rfl)
  exact And.intro ((hasCard_congr e).mpr hasCard_bool)
    (And.intro (by decide) (fun lf => by have := lf.numLayers_bounds; omega))

/-- Pell sequence: `P_0 = 0`, `P_1 = 1`, `P_{m+2} = 2 * P_{m+1} + P_m`. -/
def pell : Nat -> Nat | 0 => 0 | 1 => 1 | m + 2 => 2 * pell (m + 1) + pell m

/-- Individual binomial-weighted term `choose (m - k) k * 2 ^ (m - 2 * k)` in Theorem 4.13. -/
def pellTerm (m k : Nat) : Nat := choose (m - k) k * 2 ^ (m - 2 * k)

/-- Binomial sum `sum_{k=0}^{m/2} choose (m - k) k * 2 ^ (m - 2 * k)` (strictly `k <= m / 2`, pure `Nat`). -/
def pellSum (m : Nat) : Nat := ((List.range (m / 2 + 1)).map (pellTerm m)).sum

/-- Extending the upper range limit past `m / 2 + 1` adds only zero terms to `pellSum m`. -/
private theorem pellSum_eq_range {m M : Nat} (hM : m / 2 + 1 <= M) :
    ((List.range M).map (pellTerm m)).sum = pellSum m := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases heq : m / 2 + 1 = M + 1
    . rw [<- heq]; rfl
    . rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      have h0 : pellTerm m M = 0 := by
        unfold pellTerm; rw [choose_eq_zero_of_lt (by omega : m - M < M), Nat.zero_mul]
      simp [h0]

/-- Pascal-induction identity: `pellSum m = pell (m + 1)` for all `m`. -/
theorem pellSum_eq_pell : forall m : Nat, pellSum m = pell (m + 1)
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    have ih1 := pellSum_eq_pell (m + 1)
    have ih0 := pellSum_eq_pell m
    have hsplit : forall (f : Nat -> Nat) (k : Nat),
        ((List.range (k + 1)).map f).sum = f 0 + ((List.range k).map (fun j => f (j + 1))).sum := fun f k => by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih,
              List.range_succ, List.map_append, List.sum_append]
          simp; omega
    have hadd : forall (f g : Nat -> Nat) (k : Nat),
        ((List.range k).map (fun j => f j + g j)).sum =
          ((List.range k).map f).sum + ((List.range k).map g).sum := fun f g k => by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih,
              List.map_append, List.sum_append, List.map_append, List.sum_append]
          simp; omega
    have hpt : forall j : Nat, j <= m / 2 ->
        pellTerm (m + 2) (j + 1) = 2 * pellTerm (m + 1) (j + 1) + pellTerm m j := fun j hj => by
      unfold pellTerm
      have hsub1 : m + 2 - (j + 1) = (m - j) + 1 := by omega
      have hsub2 : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
      have hsub3 : m + 1 - (j + 1) = m - j := by omega
      rw [hsub1, hsub2, hsub3, choose, Nat.add_mul]
      by_cases hlt : 2 * j + 1 <= m
      . have hexp : 2 ^ (m - 2 * j) = 2 * 2 ^ (m + 1 - 2 * (j + 1)) := by
          rw [show m - 2 * j = (m + 1 - 2 * (j + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [Nat.add_comm (choose (m - j) j * _), hexp, <- Nat.mul_assoc,
            Nat.mul_comm (choose (m - j) (j + 1)) 2, Nat.mul_assoc]
      . have hzero : choose (m - j) (j + 1) = 0 := choose_eq_zero_of_lt (by omega)
        simp [hzero]
    have hM1 : (m + 1) / 2 + 1 <= m / 2 + 2 := by omega
    have hM2 : (m + 2) / 2 + 1 = m / 2 + 2 := by omega
    have hsum1 := pellSum_eq_range hM1
    have hsum2 : pellSum (m + 2) = ((List.range (m / 2 + 2)).map (pellTerm (m + 2))).sum := by
      unfold pellSum; rw [hM2]
    rw [hsum2, hsplit (pellTerm (m + 2)) (m / 2 + 1)]
    have hcongr : ((List.range (m / 2 + 1)).map (fun j => pellTerm (m + 2) (j + 1))).sum =
        ((List.range (m / 2 + 1)).map (fun j => 2 * pellTerm (m + 1) (j + 1) + pellTerm m j)).sum := by
      congr 1; exact List.map_congr_left fun j hj => hpt j (Nat.lt_succ_iff.mp (List.mem_range.mp hj))
    rw [hcongr, hadd, liiz21_sum_map_mul_left 2 (fun j => pellTerm (m + 1) (j + 1))]
    have h0term : pellTerm (m + 2) 0 = 2 * pellTerm (m + 1) 0 := by
      unfold pellTerm; simp [choose, Nat.pow_succ, Nat.mul_comm]
    have h1split := hsplit (pellTerm (m + 1)) (m / 2 + 1)
    rw [show m / 2 + 1 + 1 = m / 2 + 2 by omega, hsum1] at h1split
    unfold pell; rw [<- ih1, <- ih0, h0term, h1split]; unfold pellSum; omega

/-- Helper: counting `{1, 2}`-compositions of `n` of length `r = n - 1 - k` yields `choose (n - 2 - k) k`. -/
private theorem count_small_layerComps {n k : Nat} (hn : n >= 2) (hk : 2 * k <= n - 2) :
    ((layerComps n (n - 1 - k)).filter (fun ks => ks.all (fun x => decide (x <= 2)))).length =
      choose (n - 2 - k) k := by
  let L := (layerComps n (n - 1 - k)).filter (fun ks => ks.all (fun x => decide (x <= 2)))
  let m := n - 2 - k
  have hcardL : HasCard {ks // Membership.mem L ks} L.length :=
    hasCard_list_mem (nodup_filter _ (layerComps_nodup n (n - 1 - k)))
  have hcardS : HasCard {S : Fin m -> Bool //
      (forall v, S v = true -> true = true) /\ subsetCard S = k} (choose m k) := by
    have hc := hasCard_subsets_of_size (fun _ : Fin m => true) k; rwa [subsetCard_all] at hc
  let toKs (S : Fin m -> Bool) : List Nat := (List.finRange m).map (fun i => if S i then 2 else 1) ++ [2]
  have hsum_toKs : forall S : Fin m -> Bool,
      ((List.finRange m).map (fun i => if S i then 2 else 1)).sum = m + subsetCard S := fun S => by
    have hgen : forall (l : List (Fin m)),
        (l.map (fun i => if S i then 2 else 1)).sum = l.length + (l.filter S).length := fun l => by
      induction l with
      | nil => simp
      | cons a tl ih => cases ha : S a <;> simp [ha, ih] <;> omega
    have := hgen (List.finRange m); rwa [List.length_finRange] at this
  have htoKs_mem : forall (S : Fin m -> Bool), subsetCard S = k -> Membership.mem L (toKs S) := fun S hSk => by
    apply List.mem_filter.mpr
    refine And.intro ((mem_layerComps_iff n (n - 1 - k) (toKs S)).mpr ?_) ?_
    . refine And.intro (by simp [toKs, m]; omega) (And.intro (by omega)
        (And.intro (by simp [toKs, hsum_toKs S, hSk, m]; omega)
          (And.intro (fun x hx => by
              simp [toKs] at hx; cases hx with
              | inl hex => match hex with
                | Exists.intro i heq => cases hSi : S i <;> simp [hSi] at heq <;> omega
              | inr heq => omega)
            (fun _ => by simp [toKs]))))
    . rw [List.all_eq_true]; intro x hx; simp [toKs] at hx
      cases hx with
      | inl hex => match hex with
        | Exists.intro i heq =>
          apply decide_eq_true
          cases hSi : S i <;> simp [hSi] at heq <;> omega
      | inr heq => subst heq; rfl
  have hks_len : forall ks, Membership.mem L ks -> ks.length = m + 1 := fun ks hks => by
    have hf := List.mem_filter.mp hks
    have hp := (mem_layerComps_iff n (n - 1 - k) ks).mp hf.1
    dsimp only [m]; omega
  have hks_form : forall (ks : List Nat) (hks : Membership.mem L ks),
      (forall (i : Fin m),
        ks[i.val]'(by have := hks_len ks hks; omega) = 1 \/
        ks[i.val]'(by have := hks_len ks hks; omega) = 2) /\
      ks = toKs (fun i : Fin m => ks[i.val]'(by have := hks_len ks hks; omega) == 2) /\
      subsetCard (fun i : Fin m => ks[i.val]'(by have := hks_len ks hks; omega) == 2) = k := fun ks hks => by
    have hf := List.mem_filter.mp hks
    have hp := (mem_layerComps_iff n (n - 1 - k) ks).mp hf.1
    have hall2 : forall x, Membership.mem ks x -> x <= 2 := fun x hx =>
      of_decide_eq_true (List.all_eq_true.mp hf.2 x hx)
    have hlen : ks.length = m + 1 := hks_len ks hks
    have hne : Ne ks [] := fun h => by subst h; simp at hlen
    have hlast : ks.getLast hne = 2 := Nat.le_antisymm (hall2 _ (List.getLast_mem hne)) (hp.2.2.2.2 hne)
    have h12 : forall i : Fin m,
        ks[i.val]'(by omega) = 1 \/ ks[i.val]'(by omega) = 2 := fun i => by
      have hmem := List.getElem_mem (show i.val < ks.length by omega)
      have h1 := hp.2.2.2.1 _ hmem; have h2 := hall2 _ hmem; omega
    let S : Fin m -> Bool := fun i => ks[i.val]'(by omega) == 2
    have hdrop : ks.dropLast = (List.finRange m).map (fun i => if S i then 2 else 1) := by
      apply List.ext_getElem (by simp [hlen])
      intro idx hi1 hi2
      have him : idx < m := by simp [hlen] at hi1; omega
      have hget : ks.dropLast[idx]'hi1 = ks[idx]'(by omega) := List.getElem_dropLast hi1
      rw [hget]; simp only [List.getElem_map, List.getElem_finRange]
      cases h12 (Fin.mk idx him) with | inl h1 => simp [S, h1] | inr h2 => simp [S, h2]
    have hks_eq : ks = toKs S := by
      have hsp := dropLast_append_getLast ks hne; rw [hdrop, hlast] at hsp; exact hsp.symm
    have hSk : subsetCard S = k := by
      have hsum := congrArg List.sum hks_eq; rw [hp.2.2.1] at hsum
      simp only [toKs, List.sum_append, hsum_toKs S, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      dsimp only [m] at hsum; omega
    exact And.intro h12 (And.intro hks_eq hSk)
  have e : Bij {ks // Membership.mem L ks}
      {S : Fin m -> Bool // (forall v, S v = true -> true = true) /\ subsetCard S = k} :=
    Bij.mk
      (fun p => Subtype.mk
        (fun i : Fin m => p.val[i.val]'(by have := hks_len p.val p.property; omega) == 2)
        (And.intro (fun _ _ => rfl) (hks_form p.val p.property).2.2))
      (fun q => Subtype.mk (toKs q.val) (htoKs_mem q.val q.property.2))
      (fun p => Subtype.ext ((hks_form p.val p.property).2.1).symm)
      (fun q => Subtype.ext (funext fun i => by
        have hi : i.val < ((List.finRange m).map (fun j => if q.val j then 2 else 1)).length := by simp [i.isLt]
        simp only [toKs, List.getElem_append_left hi, List.getElem_map, List.getElem_finRange]
        cases hqi : q.val i <;> simp [hqi]))
  exact hasCard_unique hcardL ((hasCard_congr e).mpr hcardS)

/-- Exact Pell identity for diagonal `N(n, n)`: for `n >= 2`, `ncfSymCount n n = 2 * n! * P_{n - 1}`. -/
theorem ncfSymCount_diag {n : Nat} (hn : n >= 2) : ncfSymCount n n = 2 * fact n * pell (n - 1) := by
  have hsd_diag : forall (ks : List Nat) (r : Nat), Membership.mem (layerComps n r) ks ->
      ((symDecomps ks n).map (prodLayerColorCount ks)).sum =
        if ks.all (fun x => decide (x <= 2)) then 2 ^ r else 0 := fun ks r hks => by
    have hk := (mem_layerComps_iff n r ks).mp hks
    have hle_sum : forall (a b : List Nat), ValidSymDecomp a b -> b.sum <= a.sum /\
        (b.sum = a.sum -> b = a /\ forall x, Membership.mem a x -> x <= 2) := fun a b hv => by
      induction hv with
      | nil => exact And.intro (Nat.le_refl 0) (fun _ => And.intro rfl (fun _ h => by cases h))
      | @cons k t a' b' ht1 ht2 hrest ih =>
        refine And.intro (by simp; omega) (fun heq => by
          have htk : t = k := by simp at heq; omega
          have h2 : k <= 2 := by omega
          have ihr := ih.2 (by simp at heq; omega)
          exact And.intro (by rw [htk, ihr.1])
            (fun x hx => (List.mem_cons.mp hx).elim (fun e => by subst e; exact h2) (ihr.2 x)))
    cases hall : ks.all (fun x => decide (x <= 2))
    . simp only [Bool.false_eq_true, ite_false]
      have hnil : symDecomps ks n = [] := by
        cases hs : symDecomps ks n with
        | nil => rfl
        | cons ts _ =>
          have hmem := (mem_symDecomps_iff ks n ts).mp (by rw [hs]; exact List.mem_cons_self ..)
          have h2 := (hle_sum ks ts hmem.1).2 (hmem.2.trans hk.2.2.1.symm)
          have ht : ks.all (fun x => decide (x <= 2)) = true :=
            List.all_eq_true.mpr (fun x hx => decide_eq_true (h2.2 x hx))
          rw [ht] at hall; cases hall
      simp [hnil]
    . simp only [ite_true]
      have hall2 : forall x, Membership.mem ks x -> x <= 2 := fun x hx =>
        of_decide_eq_true (List.all_eq_true.mp hall x hx)
      have hvsd : forall l : List Nat, (forall x, Membership.mem l x -> 1 <= x /\ x <= 2) ->
          ValidSymDecomp l l /\ prodLayerColorCount l l = 2 ^ l.length := fun l => by
        induction l with
        | nil => intro _; exact And.intro ValidSymDecomp.nil rfl
        | cons x tl ih =>
          intro h12
          have hx := h12 x (List.mem_cons_self ..)
          have iht := ih (fun y hy => h12 y (List.mem_cons_of_mem x hy))
          have hcol : layerColorCount x x = 2 := by
            have : x = 1 \/ x = 2 := by omega
            cases this with | inl e => subst e; rfl | inr e => subst e; rfl
          exact And.intro (ValidSymDecomp.cons hx.1 (by omega) iht.1)
            (by simp [prodLayerColorCount, hcol, iht.2, Nat.pow_succ, Nat.mul_comm])
      have h12 : forall x, Membership.mem ks x -> 1 <= x /\ x <= 2 := fun x hx =>
        And.intro (hk.2.2.2.1 x hx) (hall2 x hx)
      have hmem_ks : Membership.mem (symDecomps ks n) ks :=
        (mem_symDecomps_iff ks n ks).mpr (And.intro (hvsd ks h12).1 hk.2.2.1)
      have hsd_eq : symDecomps ks n = [ks] := by
        cases hs : symDecomps ks n with
        | nil => rw [hs] at hmem_ks; cases hmem_ks
        | cons a tl =>
          have ha : a = ks := ((hle_sum ks a ((mem_symDecomps_iff ks n a).mp
              (by rw [hs]; exact List.mem_cons_self ..)).1).2
            (((mem_symDecomps_iff ks n a).mp (by rw [hs]; exact List.mem_cons_self ..)).2.trans hk.2.2.1.symm)).1
          subst ha
          cases tl with
          | nil => rfl
          | cons b _ =>
            have hb : b = a := ((hle_sum a b ((mem_symDecomps_iff a n b).mp
              (by rw [hs]; exact List.mem_cons_of_mem a (List.mem_cons_self ..))).1).2
              (((mem_symDecomps_iff a n b).mp
                (by rw [hs]; exact List.mem_cons_of_mem a (List.mem_cons_self ..))).2.trans hk.2.2.1.symm)).1
            have hnd := symDecomps_nodup a n; rw [hs] at hnd
            exact False.elim ((List.nodup_cons.mp hnd).1 (by rw [hb]; exact List.mem_cons_self ..))
      rw [hsd_eq]; simp [(hvsd ks h12).2, hk.1]
  -- Evaluate each `r`-term for `r = n - 1 - k` (`0 <= k <= (n - 2) / 2`).
  have hprodFact_12 : forall (l : List Nat), (forall x, Membership.mem l x -> 1 <= x /\ x <= 2) ->
      prodFact l = 2 ^ (l.sum - l.length) /\ l.length <= l.sum := fun l => by
    induction l with
    | nil => intro _; exact And.intro rfl (Nat.le_refl 0)
    | cons x tl ih =>
      intro h12
      have hx := h12 x (List.mem_cons_self ..)
      have iht := ih (fun y hy => h12 y (List.mem_cons_of_mem x hy))
      have hcases : x = 1 \/ x = 2 := by omega
      cases hcases with
      | inl e =>
        subst e
        simp [prodFact, fact, iht.1, show 1 + tl.sum - (tl.length + 1) = tl.sum - tl.length by omega]
        omega
      | inr e =>
        subst e
        simp [prodFact, fact, iht.1,
          show 2 + tl.sum - (tl.length + 1) = (tl.sum - tl.length) + 1 by omega,
          Nat.pow_succ, Nat.mul_comm]
        omega
  have hr_term : forall k : Nat, 2 * k <= n - 2 ->
      ((layerComps n (n - 1 - k)).map (fun ks =>
        multinomial n ks * ((symDecomps ks n).map (prodLayerColorCount ks)).sum)).sum =
      fact n * pellTerm (n - 2) k := fun k hk => by
    let r := n - 1 - k
    have hfilter_sum : forall (l : List (List Nat)) (p : List Nat -> Bool) (g : List Nat -> Nat) (c : Nat),
        (forall x, Membership.mem l x -> p x = true -> g x = c) ->
        (l.map (fun x => if p x then g x else 0)).sum = (l.filter p).length * c := fun l p g c hc => by
      induction l with
      | nil => simp
      | cons a tl ih =>
        have iht := ih (fun x hx => hc x (List.mem_cons_of_mem a hx))
        cases hp : p a
        . simp [hp, iht]
        . have hga := hc a (List.mem_cons_self ..) hp; simp [hp, hga, iht, Nat.add_mul, Nat.add_comm]
    have hrew : ((layerComps n r).map (fun ks =>
        multinomial n ks * ((symDecomps ks n).map (prodLayerColorCount ks)).sum)).sum =
        ((layerComps n r).map (fun ks =>
          if ks.all (fun x => decide (x <= 2)) then multinomial n ks * 2 ^ r else 0)).sum := by
      congr 1; apply List.map_congr_left; intro ks hks
      rw [hsd_diag ks r hks]; cases ks.all (fun x => decide (x <= 2)) <;> simp
    rw [hrew, hfilter_sum _ _ _ (fact n * 2 ^ (n - 2 - 2 * k))]
    . rw [count_small_layerComps hn hk]; unfold pellTerm
      rw [Nat.mul_left_comm (choose (n - 2 - k) k) (fact n)]
    . intro ks hks hall
      have hkp := (mem_layerComps_iff n r ks).mp hks
      have h12 : forall x, Membership.mem ks x -> 1 <= x /\ x <= 2 := fun x hx =>
        And.intro (hkp.2.2.2.1 x hx) (of_decide_eq_true (List.all_eq_true.mp hall x hx))
      have hpf := (hprodFact_12 ks h12).1
      rw [hkp.2.2.1, hkp.1] at hpf
      have hmul := multinomial_mul_prodFact ks n hkp.2.2.1
      rw [hpf] at hmul
      have hexp : r = (n - r) + (n - 2 - 2 * k) := by omega
      calc multinomial n ks * 2 ^ r = (multinomial n ks * 2 ^ (n - r)) * 2 ^ (n - 2 - 2 * k) := by
              rw [Nat.mul_assoc, <- Nat.pow_add, <- hexp]
        _ = fact n * 2 ^ (n - 2 - 2 * k) := by rw [hmul]
  -- Match `validLayerCounts n` sum with `pellSum (n - 2)` via `r = n - 1 - k`
  -- (dropping `r = n` where `layerComps n n = []`).
  have hlc_n : layerComps n n = [] := by
    cases h : layerComps n n with
    | nil => rfl
    | cons ks _ =>
      have hp := (mem_layerComps_iff n n ks).mp (by rw [h]; exact List.mem_cons_self ..)
      have hne : Ne ks [] := fun e => by subst e; simp at hp; omega
      have hge : ks.length + 1 <= ks.sum := by
        have hdrop := dropLast_append_getLast ks hne
        have h1 : forall l : List Nat, (forall x, Membership.mem l x -> 1 <= x) -> l.length <= l.sum := fun l => by
          induction l with
          | nil => intro _; exact Nat.le_refl 0
          | cons a tl ih =>
            intro h1
            have := h1 a (List.mem_cons_self ..)
            have := ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
            simp; omega
        have hs1 := h1 ks.dropLast (fun x hx => hp.2.2.2.1 x (List.dropLast_subset _ hx))
        have hlast := hp.2.2.2.2 hne
        have hsum := congrArg List.sum hdrop; rw [List.sum_append] at hsum; simp at hsum
        rw [List.length_dropLast] at hs1; omega
      omega
  have hsum_rev : forall (a b : Nat) (f : Nat -> Nat), a <= b ->
      (((List.range (b + 1)).filter (fun r => decide (a <= r))).map f).sum =
      ((List.range (b - a + 1)).map (fun k => f (b - k))).sum := fun a b f hab => by
    have hgen : forall d : Nat,
        (((List.range (a + d + 1)).filter (fun r => decide (a <= r))).map f).sum =
        ((List.range (d + 1)).map (fun k => f (a + d - k))).sum := fun d => by
      induction d with
      | zero =>
        have hnil : (List.range a).filter (fun r => decide (a <= r)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx => by have := List.mem_range.mp hx; simp; omega
        rw [Nat.add_zero, List.range_succ, List.filter_append, hnil]; simp
      | succ d ih =>
        have hstep : ((List.range (d + 2)).map (fun k => f (a + (d + 1) - k))).sum =
            f (a + (d + 1)) + ((List.range (d + 1)).map (fun k => f (a + d - k))).sum := by
          have h0 : forall (g : Nat -> Nat) (m : Nat),
              ((List.range (m + 1)).map g).sum = g 0 + ((List.range m).map (fun j => g (j + 1))).sum := fun g m => by
            induction m with
            | zero => simp
            | succ m ih' =>
                rw [List.range_succ, List.map_append, List.sum_append, ih',
                    List.range_succ, List.map_append, List.sum_append]
                simp; omega
          rw [h0 _ (d + 1)]
          exact congrArg (fun t => f (a + (d + 1)) + t)
            (by congr 1; exact List.map_congr_left fun j _ => by congr 1; omega)
        rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega, List.range_succ, List.filter_append,
            List.map_append, List.sum_append, ih, hstep]
        rw [show a + (d + 1) = a + d + 1 by omega]
        simp [show a <= a + d + 1 by omega, Nat.add_comm]
    have h := hgen (b - a); rw [show a + (b - a) = b by omega] at h; exact h
  have hdrop_n : ncfSymHalfCount n n =
      (((List.range n).filter (fun r => decide ((n + 1) / 2 <= r))).map (fun r =>
        ((layerComps n r).map (fun ks =>
          multinomial n ks * ((symDecomps ks n).map (prodLayerColorCount ks)).sum)).sum)).sum := by
    unfold ncfSymHalfCount validLayerCounts
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
    simp [show (n + 1) / 2 <= n by omega, hlc_n]
  have hhalf : ncfSymHalfCount n n = fact n * pell (n - 1) := by
    have hrev := hsum_rev ((n + 1) / 2) (n - 1) (fun r =>
      ((layerComps n r).map (fun ks =>
        multinomial n ks * ((symDecomps ks n).map (prodLayerColorCount ks)).sum)).sum) (by omega)
    rw [show (n - 1) + 1 = n by omega] at hrev
    rw [hdrop_n, hrev]
    rw [show (n - 1) - (n + 1) / 2 + 1 = (n - 2) / 2 + 1 by omega]
    have hcongr : ((List.range ((n - 2) / 2 + 1)).map (fun k =>
        ((layerComps n (n - 1 - k)).map (fun ks =>
          multinomial n ks * ((symDecomps ks n).map (prodLayerColorCount ks)).sum)).sum)).sum =
        ((List.range ((n - 2) / 2 + 1)).map (fun k => fact n * pellTerm (n - 2) k)).sum := by
      congr 1; exact List.map_congr_left fun k hk => hr_term k (by have := List.mem_range.mp hk; omega)
    rw [hcongr, liiz21_sum_map_mul_left (fact n) (pellTerm (n - 2))]
    change fact n * pellSum (n - 2) = fact n * pell (n - 1)
    rw [pellSum_eq_pell (n - 2), show n - 2 + 1 = n - 1 by omega]
  unfold ncfSymCount; rw [hhalf, Nat.mul_assoc]

/-- Quadratic integer ring `Z[sqrt(2)] = { a + b * sqrt(2) | a, b in Int }` (zero `Real` dependency). -/
structure ZSqrt2 where
  -- Integer rational part `a` of `a + b * sqrt(2)`.
  re : Int
  -- Integer radical coefficient `b` of `a + b * sqrt(2)`.
  im : Int
deriving DecidableEq

/-- Embed a `Nat` into `Z[sqrt(2)]`. -/
def ZSqrt2.ofNat (n : Nat) : ZSqrt2 := ZSqrt2.mk (Int.ofNat n) 0

/-- Addition in `Z[sqrt(2)]`. -/
def ZSqrt2.add (x y : ZSqrt2) : ZSqrt2 := ZSqrt2.mk (x.re + y.re) (x.im + y.im)

/-- Subtraction in `Z[sqrt(2)]`. -/
def ZSqrt2.sub (x y : ZSqrt2) : ZSqrt2 := ZSqrt2.mk (x.re - y.re) (x.im - y.im)

/-- Multiplication in `Z[sqrt(2)]`:
`(a1 + b1*sqrt(2))*(a2 + b2*sqrt(2)) = (a1*a2 + 2*b1*b2) + (a1*b2 + b1*a2)*sqrt(2)`. -/
def ZSqrt2.mul (x y : ZSqrt2) : ZSqrt2 := ZSqrt2.mk (x.re * y.re + 2 * x.im * y.im) (x.re * y.im + x.im * y.re)

/-- Natural-number exponentiation in `Z[sqrt(2)]`. -/
def ZSqrt2.pow (x : ZSqrt2) : Nat -> ZSqrt2 | 0 => ZSqrt2.ofNat 1 | m + 1 => ZSqrt2.mul (ZSqrt2.pow x m) x

/-- Fundamental unit `1 + sqrt(2)` in `Z[sqrt(2)]`. -/
def ZSqrt2.alpha : ZSqrt2 := ZSqrt2.mk 1 1

/-- Conjugate unit `1 - sqrt(2)` in `Z[sqrt(2)]`. -/
def ZSqrt2.beta : ZSqrt2 := ZSqrt2.mk 1 (-1)

/-- Radical generator `sqrt(2)` in `Z[sqrt(2)]`. -/
def ZSqrt2.sqrt2 : ZSqrt2 := ZSqrt2.mk 0 1

/-- Exact Binet-Pell identity in `Z[sqrt(2)]`: `(1 + sqrt(2))^m - (1 - sqrt(2))^m = 2 * P_m * sqrt(2)`. -/
theorem zsqrt2_pell_diff (m : Nat) :
    ZSqrt2.sub (ZSqrt2.pow ZSqrt2.alpha m) (ZSqrt2.pow ZSqrt2.beta m) = ZSqrt2.mk 0 (2 * (pell m : Int)) := by
  have hrec : forall (u : ZSqrt2), ZSqrt2.mul u u = ZSqrt2.add (ZSqrt2.mul (ZSqrt2.ofNat 2) u) (ZSqrt2.ofNat 1) ->
      forall k : Nat, ZSqrt2.pow u (k + 2) =
        ZSqrt2.add (ZSqrt2.mul (ZSqrt2.ofNat 2) (ZSqrt2.pow u (k + 1))) (ZSqrt2.pow u k) := fun u hu k => by
    have hmul_assoc : forall a b c : ZSqrt2, ZSqrt2.mul (ZSqrt2.mul a b) c = ZSqrt2.mul a (ZSqrt2.mul b c) := by
      intro a b c; cases a; cases b; cases c; unfold ZSqrt2.mul; congr 1 <;>
        simp [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm,
          Int.add_assoc, Int.add_left_comm, Int.add_comm]
    have hmul_add : forall a b c : ZSqrt2,
        ZSqrt2.mul a (ZSqrt2.add b c) = ZSqrt2.add (ZSqrt2.mul a b) (ZSqrt2.mul a c) := by
      intro a b c; cases a; cases b; cases c; unfold ZSqrt2.mul ZSqrt2.add; congr 1 <;>
        simp [Int.mul_add, Int.mul_assoc, Int.add_assoc, Int.add_left_comm]
    have hmul_one : forall a : ZSqrt2, ZSqrt2.mul a (ZSqrt2.ofNat 1) = a := by
      intro a; cases a; unfold ZSqrt2.mul ZSqrt2.ofNat; simp
    have hmul_two : forall a b : ZSqrt2, ZSqrt2.mul a (ZSqrt2.mul (ZSqrt2.ofNat 2) b) =
        ZSqrt2.mul (ZSqrt2.ofNat 2) (ZSqrt2.mul a b) := by
      intro a b; cases a; cases b; unfold ZSqrt2.mul ZSqrt2.ofNat; congr 1 <;>
        simp [Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
    calc ZSqrt2.pow u (k + 2) = ZSqrt2.mul (ZSqrt2.pow u k) (ZSqrt2.mul u u) := hmul_assoc _ _ _
      _ = ZSqrt2.mul (ZSqrt2.pow u k) (ZSqrt2.add (ZSqrt2.mul (ZSqrt2.ofNat 2) u) (ZSqrt2.ofNat 1)) := by rw [hu]
      _ = ZSqrt2.add (ZSqrt2.mul (ZSqrt2.pow u k) (ZSqrt2.mul (ZSqrt2.ofNat 2) u))
            (ZSqrt2.mul (ZSqrt2.pow u k) (ZSqrt2.ofNat 1)) := hmul_add _ _ _
      _ = ZSqrt2.add (ZSqrt2.mul (ZSqrt2.ofNat 2) (ZSqrt2.pow u (k + 1))) (ZSqrt2.pow u k) := by
            rw [hmul_two, hmul_one]; rfl
  have ha2 : ZSqrt2.mul ZSqrt2.alpha ZSqrt2.alpha =
      ZSqrt2.add (ZSqrt2.mul (ZSqrt2.ofNat 2) ZSqrt2.alpha) (ZSqrt2.ofNat 1) := rfl
  have hb2 : ZSqrt2.mul ZSqrt2.beta ZSqrt2.beta =
      ZSqrt2.add (ZSqrt2.mul (ZSqrt2.ofNat 2) ZSqrt2.beta) (ZSqrt2.ofNat 1) := rfl
  suffices h : forall k,
      ZSqrt2.sub (ZSqrt2.pow ZSqrt2.alpha k) (ZSqrt2.pow ZSqrt2.beta k) =
        ZSqrt2.mk 0 (2 * (pell k : Int)) /\
      ZSqrt2.sub (ZSqrt2.pow ZSqrt2.alpha (k + 1)) (ZSqrt2.pow ZSqrt2.beta (k + 1)) =
        ZSqrt2.mk 0 (2 * (pell (k + 1) : Int)) from (h m).1
  intro k; induction k with
  | zero => exact And.intro rfl rfl
  | succ k ih =>
    refine And.intro ih.2 ?_
    rw [hrec ZSqrt2.alpha ha2 k, hrec ZSqrt2.beta hb2 k]
    have hsub_add : forall a1 b1 a2 b2 : ZSqrt2,
        ZSqrt2.sub (ZSqrt2.add (ZSqrt2.mul (ZSqrt2.ofNat 2) a1) b1)
          (ZSqrt2.add (ZSqrt2.mul (ZSqrt2.ofNat 2) a2) b2) =
        ZSqrt2.add (ZSqrt2.mul (ZSqrt2.ofNat 2) (ZSqrt2.sub a1 a2)) (ZSqrt2.sub b1 b2) := by
      intro a1 b1 a2 b2; cases a1; cases b1; cases a2; cases b2
      unfold ZSqrt2.sub ZSqrt2.add ZSqrt2.mul ZSqrt2.ofNat; dsimp; congr 1 <;> omega
    rw [hsub_add, ih.2, ih.1]
    have hpell : pell (k + 1 + 1) = 2 * pell (k + 1) + pell k := rfl
    rw [hpell]
    unfold ZSqrt2.add ZSqrt2.mul ZSqrt2.ofNat; dsimp; congr 1 <;> omega

/-- Strict exponential growth of Pell numbers: `2 ^ m <= pell (m + 1)` and `2 ^ m < pell (m + 1)` for `m >= 2`. -/
theorem pow_two_lt_pell : forall m : Nat, 2 ^ m <= pell (m + 1) /\ (2 <= m -> 2 ^ m < pell (m + 1))
  | 0 => And.intro (Nat.le_refl 1) (fun h => by omega)
  | 1 => And.intro (Nat.le_refl 2) (fun h => by omega)
  | m + 2 =>
    have ih := pow_two_lt_pell (m + 1)
    have hpm : 1 <= pell (m + 1) := by
      have := (pow_two_lt_pell m).1; have : 1 <= 2 ^ m := Nat.one_le_pow m 2 (by omega); omega
    have hstep : 2 ^ (m + 2) < pell (m + 3) := by
      unfold pell; rw [Nat.pow_succ, Nat.mul_comm]; omega
    And.intro (Nat.le_of_lt hstep) (fun _ => hstep)

/-- Theorem 4.13 (Li-Ingram-Zhang 2021, pure-`Nat` / `Z[sqrt(2)]`, zero `Real`):
for `n >= 2`, strongly asymmetric NCFs have cardinality `N(n, n) = 2 * n! * P_{n-1}`, satisfying
`N(n, n) * sqrt(2) = n! * ((1 + sqrt(2))^(n-1) - (1 - sqrt(2))^(n-1))` in `Z[sqrt(2)]`,
and strictly exceeding `n! * 2^(n-1)` for all `n >= 4`. -/
theorem thm4_13_strongly_asymmetric {n : Nat} (hn : n >= 2) :
    HasCard {f : BoolFun n // IsNCF f /\ IsStronglyAsymmetric f} (ncfSymCount n n) /\
    ncfSymCount n n = 2 * fact n * pell (n - 1) /\
    ZSqrt2.mul (ZSqrt2.ofNat (ncfSymCount n n)) ZSqrt2.sqrt2 =
      ZSqrt2.mul (ZSqrt2.ofNat (fact n))
        (ZSqrt2.sub (ZSqrt2.pow ZSqrt2.alpha (n - 1)) (ZSqrt2.pow ZSqrt2.beta (n - 1))) /\
    (n >= 4 -> fact n * 2 ^ (n - 1) < ncfSymCount n n) := by
  have heq_sa : Bij {f : BoolFun n // IsNCF f /\ IsStronglyAsymmetric f}
      {f : BoolFun n // IsNCF f /\ IsSSymmetric f n} :=
    bij_subtype_iff fun f => Iff.intro
      (fun p => And.intro p.1 (stronglyAsymmetric_implies_nSymmetric p.2))
      (fun p => And.intro p.1 (match (thm2_1_layer_char hn f).1.mp p.1 with
        | Exists.intro lf hlf => by
          rw [<- hlf]; exact (prop4_10_stronglyAsymmetric_iff lf).mpr (by rw [hlf]; exact p.2)))
  have hcard : HasCard {f : BoolFun n // IsNCF f /\ IsStronglyAsymmetric f} (ncfSymCount n n) :=
    (hasCard_congr heq_sa).mpr (thm4_14_card_all hn (by omega) (Nat.le_refl n))
  have hdiag := ncfSymCount_diag hn
  have halg : ZSqrt2.mul (ZSqrt2.ofNat (ncfSymCount n n)) ZSqrt2.sqrt2 =
      ZSqrt2.mul (ZSqrt2.ofNat (fact n))
        (ZSqrt2.sub (ZSqrt2.pow ZSqrt2.alpha (n - 1)) (ZSqrt2.pow ZSqrt2.beta (n - 1))) := by
    rw [hdiag, zsqrt2_pell_diff (n - 1)]
    unfold ZSqrt2.mul ZSqrt2.ofNat ZSqrt2.sqrt2
    congr 1; simp; simp [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hgt : n >= 4 -> fact n * 2 ^ (n - 1) < ncfSymCount n n := fun hn4 => by
    rw [hdiag]
    have hlt : 2 ^ (n - 2) < pell (n - 1) := by
      have h := (pow_two_lt_pell (n - 2)).2 (by omega)
      rwa [show n - 2 + 1 = n - 1 by omega] at h
    have hfpos : 0 < 2 * fact n := Nat.mul_pos (by omega) (fact_pos n)
    have h1 : 2 * fact n * 2 ^ (n - 2) < 2 * fact n * pell (n - 1) := Nat.mul_lt_mul_of_pos_left hlt hfpos
    have h2 : fact n * 2 ^ (n - 1) = 2 * fact n * 2 ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ (n - 2)) 2,
          Nat.mul_left_comm (fact n) 2, Nat.mul_assoc]
    omega
  exact And.intro hcard (And.intro hdiag (And.intro halg hgt))

/-- Negative control NC7: at `n = 3`, `N(3, 3) = 24 = 3! * 2^(3 - 1)`
(equality holds; strict bound requires `n >= 4`). -/
theorem nc7_thm4_13_n3_equality :
    ncfSymCount 3 3 = 24 /\ fact 3 * 2 ^ (3 - 1) = 24 /\ Not (fact 3 * 2 ^ (3 - 1) < ncfSymCount 3 3) := by
  decide

/-! ## Section 2: Exhaustive Small-`n` Verification (`n = 2..4`, Total `808`) and Unified `LiIZ21Atlas` -/

/-- Machine-checked exact small-`n` counts across `n = 2, 3, 4` (`8 + 64 + 736 = 808` NCFs total). -/
theorem small_n_counts_verified :
    ncfSymCount 2 1 = 4 /\ ncfSymCount 2 2 = 4 /\ totalNCFCount 2 = 8 /\
    ncfSymCount 3 1 = 4 /\ ncfSymCount 3 2 = 36 /\ ncfSymCount 3 3 = 24 /\ totalNCFCount 3 = 64 /\
    ncfSymCount 4 1 = 4 /\ ncfSymCount 4 2 = 108 /\ ncfSymCount 4 3 = 384 /\ ncfSymCount 4 4 = 240 /\
    totalNCFCount 4 = 736 /\ totalNCFCount 2 + totalNCFCount 3 + totalNCFCount 4 = 808 /\
    ncfLayerCount 2 1 = 8 /\ ncfLayerCount 3 1 = 16 /\ ncfLayerCount 3 2 = 48 /\
    ncfLayerCount 4 1 = 32 /\ ncfLayerCount 4 2 = 320 /\ ncfLayerCount 4 3 = 384 := by
  decide

/-- Unified capstone atlas bundling every main theorem, example, and negative control of
Li-Ingram-Zhang (DMTCS 23:3, Article 12, 2021) across all four standalone modules. -/
structure LiIZ21Atlas : Prop where
  -- Theorem 2.1: inline zero-BB `Def 2.1 <=> Eq. (1)` characterization and layer-form uniqueness.
  thm2_1 : forall {n : Nat}, n >= 2 -> forall f : BoolFun n,
    (IsNCF f <-> exists lf : LayerForm n, lf.eval = f) /\
    (forall lf1 lf2 : LayerForm n, lf1.eval = lf2.eval -> lf1 = lf2)
  -- Equation (3): nested product equals XOR sum of prefix products.
  eq3_prefix_xor : forall {n : Nat} (layers : List (Layer n)) (x : Word n),
    evalLayerCore layers x = evalPrefixXorSum layers x
  -- Lemma 3.5 (repaired permutation transport, input XOR shift, output negation duality).
  lem3_5 : forall {n : Nat} (f : BoolFun n) (sigma : Perm n) (beta : Word n),
    cert (notFun f) = cert f /\ cert (permuteFun f sigma) = cert f /\ cert (xorInputFun f beta) = cert f /\
    certVal (notFun f) false = certVal f true /\ certVal (notFun f) true = certVal f false /\
    (forall alpha, certAt (permuteFun f sigma) (permuteWord alpha sigma.symm) = certAt f alpha) /\
    (forall alpha, certAt (xorInputFun f beta) (xorWord alpha beta) = certAt f alpha)
  -- Example 3.4: complete Table 1 verification for `f` and monomial `g`.
  ex3_4 : cert ex3_4_f = 2 /\ certVal ex3_4_f false = 2 /\ certVal ex3_4_f true = 2 /\
    certVal ex3_4_g false = 1 /\ certVal ex3_4_g true = 3 /\ cert ex3_4_g = 3
  -- Negative control NC6: refutation of Lemma 3.5 proof-step slip at `alpha = (0,0,1), sigma = (1 3)`.
  nc6 : let alpha := word3 false false true
    let sigma : Perm 3 := Perm.swap (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega))
    certAt ex3_4_f alpha = 1 /\ certAt (permuteFun ex3_4_f sigma) alpha = 2 /\
    Ne (certAt ex3_4_f alpha) (certAt (permuteFun ex3_4_f sigma) alpha) /\
    certAt (permuteFun ex3_4_f sigma) (permuteWord alpha sigma.symm) = 1
  -- Lemma 3.6: monomial `x_1 * ... * x_n` certificate complexities.
  lem3_6 : forall {n : Nat}, n >= 1 ->
    certVal (conjFun n) false = 1 /\ certVal (conjFun n) true = n /\ cert (conjFun n) = n
  -- Theorem 3.7: explicit formulas for both `C_0(f_r)` and `C_1(f_r)`.
  thm3_7 : forall {n : Nat} (lf : LayerForm n), lf.b = false ->
    certVal lf.eval false = c0Formula lf.layerStructure /\ certVal lf.eval true = c1Formula lf.layerStructure
  -- Corollary 3.8: inline zero-BB `s(f) = C(f) = cMaxFormula lf.layerStructure`.
  cor3_8 : forall {n : Nat} (lf : LayerForm n),
    cert lf.eval = cMaxFormula lf.layerStructure /\ sens lf.eval = cert lf.eval /\
    sens lf.eval = cMaxFormula lf.layerStructure
  -- Example 4.2: 7-variable `3`-symmetric function.
  ex4_2 : IsSSymmetric ex4_2_f 3
  -- 6-variable witness: `6`-symmetric yet fixed by 5-cycle, hence not strongly asymmetric.
  six_var_witness : IsSSymmetric sixVarCycleFun 6 /\ Not (IsPartiallySymmetric sixVarCycleFun) /\
    permuteFun sixVarCycleFun fiveCycle6 = sixVarCycleFun /\ Ne fiveCycle6 (Perm.id 6) /\
    Not (IsStronglyAsymmetric sixVarCycleFun)
  -- Proposition 4.5: symmetric variables of an NCF lie in the same layer with identical canalizing input.
  prop4_5 : forall {n : Nat} (lf : LayerForm n) (i j : Fin n),
    VarEquiv lf.eval i j <-> forall L, Membership.mem lf.layers L -> L i = L j
  -- Proposition 4.7: layer size `>= 3` implies partial symmetry, and `ceil(s/2) <= r <= min (n-1) s`.
  prop4_7 : forall {n : Nat} (lf : LayerForm n),
    ((exists L, Membership.mem lf.layers L /\ 3 <= layerSize L) -> IsPartiallySymmetric lf.eval) /\
    (forall s : Nat, IsSSymmetric lf.eval s -> (s + 1) / 2 <= lf.numLayers /\ lf.numLayers <= min (n - 1) s)
  -- Proposition 4.8: `r <= s <= min (2 * r) n`.
  prop4_8 : forall {n : Nat} (lf : LayerForm n) {s : Nat}, IsSSymmetric lf.eval s ->
    lf.numLayers <= s /\ s <= min (2 * lf.numLayers) n
  -- Proposition 4.9: `(r_1 + 2 * r_2)`-symmetry formula.
  prop4_9 : forall {n : Nat} (lf : LayerForm n),
    symClassCount lf.eval = oneInputLayerCount lf + 2 * twoInputLayerCount lf
  -- Proposition 4.10: strong asymmetry iff `n`-symmetry for NCFs.
  prop4_10 : forall {n : Nat} (lf : LayerForm n), IsStronglyAsymmetric lf.eval <-> IsSSymmetric lf.eval n
  -- Theorem 4.11 (guarded `n >= 2`, inline zero-BB): `n! * 2^(n-1)` strongly asymmetric `(n-1)`-layer NCFs.
  thm4_11 : forall {n : Nat}, n >= 2 ->
    HasCard {f : BoolFun n // exists lf : LayerForm n, lf.eval = f /\ lf.numLayers = n - 1 /\ IsStronglyAsymmetric f}
      (fact n * 2 ^ (n - 1))
  -- Negative control NC8: `n = 1` falsifies unguarded Theorem 4.11 (`2 != 1`, `LayerForm 1` empty).
  nc8 : HasCard {f : BoolFun 1 // IsNCF f /\ IsStronglyAsymmetric f} 2 /\
    Ne 2 (fact 1 * 2 ^ (1 - 1)) /\ (LayerForm 1 -> False)
  -- Proposition 4.12: `N(n, 1) = 4` for `n >= 2`.
  prop4_12 : forall {n : Nat}, n >= 2 ->
    ncfSymCount n 1 = 4 /\ HasCard {f : BoolFun n // IsNCF f /\ IsTotallySymmetric f} 4
  -- Theorem 4.13 (pure-`Nat` / `Z[sqrt(2)]`): exact Pell count, algebraic identity, and `n >= 4` strict bound.
  thm4_13 : forall {n : Nat}, n >= 2 ->
    HasCard {f : BoolFun n // IsNCF f /\ IsStronglyAsymmetric f} (ncfSymCount n n) /\
    ncfSymCount n n = 2 * fact n * pell (n - 1) /\
    ZSqrt2.mul (ZSqrt2.ofNat (ncfSymCount n n)) ZSqrt2.sqrt2 =
      ZSqrt2.mul (ZSqrt2.ofNat (fact n))
        (ZSqrt2.sub (ZSqrt2.pow ZSqrt2.alpha (n - 1)) (ZSqrt2.pow ZSqrt2.beta (n - 1))) /\
    (n >= 4 -> fact n * 2 ^ (n - 1) < ncfSymCount n n)
  -- Negative control NC7: `n = 3` equality `24 = 24`.
  nc7 : ncfSymCount 3 3 = 24 /\ fact 3 * 2 ^ (3 - 1) = 24 /\ Not (fact 3 * 2 ^ (3 - 1) < ncfSymCount 3 3)
  -- Theorem 4.14: exact cardinality `N(n, s)` for all `n >= 2`, `1 <= s <= n`.
  thm4_14 : forall {n s : Nat}, n >= 2 -> 1 <= s -> s <= n ->
    HasCard {f : BoolFun n // IsNCF f /\ IsSSymmetric f s} (ncfSymCount n s)
  -- Equation (4) and total NCF double-counting identity.
  eq4_and_total : forall {n : Nat}, n >= 2 ->
    (forall r, HasCard {f : BoolFun n // exists lf : LayerForm n, lf.eval = f /\ lf.numLayers = r}
      (ncfLayerCount n r)) /\
    ncfLayerCount n (n - 1) = fact n * 2 ^ n /\
    (((List.range (n + 1)).filter (fun s => decide (1 <= s))).map (ncfSymCount n)).sum = totalNCFCount n
  -- Rosenkrantz et al. Corollary 3.3: `N(n, s) >= 1` and existence of non-`s`-symmetric NCFs.
  cor_rosenkrantz : forall {n : Nat}, n >= 2 ->
    (forall s : Nat, 1 <= s -> s <= n -> 1 <= ncfSymCount n s) /\
    (forall s : Nat, exists f : BoolFun n, IsNCF f /\ Not (IsSSymmetric f s))
  -- Small-`n` counts across `n = 2..4` totaling `808` NCFs.
  small_n : totalNCFCount 2 = 8 /\ totalNCFCount 3 = 64 /\ totalNCFCount 4 = 736 /\
    totalNCFCount 2 + totalNCFCount 3 + totalNCFCount 4 = 808

/-- Constructive instantiation of the complete `LiIZ21Atlas`. -/
theorem liIZ21_atlas : LiIZ21Atlas where
  thm2_1 hn f := thm2_1_layer_char hn f
  eq3_prefix_xor layers x := evalLayerCore_eq_prefixXorSum layers x
  lem3_5 f sigma beta := lem3_5_invariance f sigma beta
  ex3_4 := And.intro ex3_4_table1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (And.intro ex3_4_table1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (And.intro ex3_4_table1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (And.intro ex3_4_g_cert.2.2.1 (And.intro ex3_4_g_cert.2.2.2.1 ex3_4_g_cert.2.2.2.2))))
  nc6 := nc6_lem3_5_slip_refuted
  lem3_6 hn := lem3_6_monomial hn
  thm3_7 lf hb := thm3_7_standard lf hb
  cor3_8 lf := cor3_8_cert_and_sens lf
  ex4_2 := ex4_2_three_symmetric.1
  six_var_witness := sixVarCycleFun_witness
  prop4_5 lf i j := prop4_5_same_layer_and_input lf i j
  prop4_7 lf := prop4_7_bounds lf
  prop4_8 lf := fun hs => prop4_8_layer_sym_bounds lf hs
  prop4_9 lf := (prop4_9_symClassCount lf).1
  prop4_10 lf := prop4_10_stronglyAsymmetric_iff lf
  thm4_11 hn := thm4_11_max_layers hn
  nc8 := nc8_thm4_11_n1_fails
  prop4_12 hn := And.intro (prop4_12_totally_symmetric hn).1 (prop4_12_totally_symmetric hn).2.1
  thm4_13 hn := thm4_13_strongly_asymmetric hn
  nc7 := nc7_thm4_13_n3_equality
  thm4_14 hn hs1 hsn := thm4_14_card_all hn hs1 hsn
  eq4_and_total hn := And.intro (eq4_layer_count hn)
    (And.intro (eq4_max_layers hn) (sum_ncfSymCount_eq_totalNCF hn).2)
  cor_rosenkrantz hn := cor_rosenkrantz_3_3 hn
  small_n := And.intro small_n_counts_verified.2.2.1
    (And.intro small_n_counts_verified.2.2.2.2.2.2.1
      (And.intro small_n_counts_verified.2.2.2.2.2.2.2.2.2.2.2.1
        small_n_counts_verified.2.2.2.2.2.2.2.2.2.2.2.2.1))

end PNP.LiIZ21SymmetryAndCountAtlas
