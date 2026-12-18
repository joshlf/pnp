/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DingK06FiniteFieldRankCore

/-!
# Minimal Rank Upper Bounds over Finite Fields (`Theorem 3.1`, `Theorem 3.2`, `Remark 4.1`)

Pure Core Lean 4 formalization (`0` external libraries) of Sections 3 and 4 of Guoli Ding and Andrei Kotlov,
*"On minimal rank over finite fields"* (*Electronic Journal of Linear Algebra*, Vol. 15,
pp. 210-214, July 2006, `doi:10.13001/1081-3810.1231`), building on `PNP.DingK06FiniteFieldRankCore`:

1. **Twin Equivalence, Deletion `(a)-(f)`, and `(*)`:** Decidable twin equivalence (`IsTwin`,
   `IsTrueTwin`, `IsFalseTwin`, `HasTriplet`), vertex deletion `(a)-(f)` under `delVertex`,
   duplication closure `DuplicationClosed` (`(*)`), nonzero diagonal guards, and `(dagger)`.
2. **Theorem 3.1:** Multiplicative bound `4 * n <= (c ^ k + 2) ^ 2`, `k = 0`, `c = 0`,
   non-mixed `c = 1` (`P_3` exclusion), `k = 1` (`n <= 4`), and finite-field specialization.
3. **Theorem 3.2 & Remark 4.1:** Multiplicative `(ddagger)` avoiding `0 / 0`, explicit bound
   `n <= 6 * (2 ^ k + (c - 1) ^ (2 * k))` (`c = 2` and `3 <= c` branches), `k = 1, 2` corollaries,
   and `Remark 4.1` (independent twin bound, `c = 2` clique divisibility by `char(F)`, abstract
   `f(r, c)` tightening, and `q = 2` exponential separation for `k >= 5`).
-/

set_option autoImplicit false

namespace PNP.DingK06

open PNP.Hughes06

/-! ## Section 1: Index Helpers, Twin Equivalence, Deletion `(a)-(f)`, and `(*)` -/

/-- Inverse of `finSuccAbove v` on indices `x != v`. -/
def finPredAbove {n : Nat} (v x : Fin (n + 1)) (hx : Ne x v) : Fin n :=
  if h : x.val < v.val then Fin.mk x.val (by have := v.isLt; omega)
  else Fin.mk (x.val - 1) (by have := x.isLt; have : Ne x.val v.val := fun e => hx (Fin.ext e); omega)

/-- `finSuccAbove v (finPredAbove v x hx) = x`. -/
theorem finSuccAbove_finPredAbove {n : Nat} (v x : Fin (n + 1)) (hx : Ne x v) :
    finSuccAbove v (finPredAbove v x hx) = x := by
  apply Fin.ext; dsimp only [finSuccAbove, finPredAbove]
  have hne : Ne x.val v.val := fun heq => hx (Fin.ext heq)
  by_cases h : x.val < v.val
  . simp [h]
  . have hgt : v.val < x.val := by omega
    simp [h, show Not (x.val - 1 < v.val) by omega]; omega

/-- `finPredAbove v (finSuccAbove v i) _ = i`. -/
theorem finPredAbove_finSuccAbove {n : Nat} (v : Fin (n + 1)) (i : Fin n)
    (hne : Ne (finSuccAbove v i) v) : finPredAbove v (finSuccAbove v i) hne = i := by
  apply Fin.ext; dsimp only [finSuccAbove, finPredAbove]
  by_cases h : i.val < v.val
  . simp [h]
  . simp [h, show Not (i.val + 1 < v.val) by omega]

/-- Every `x != v` in `Fin (n + 1)` lies in the range of `finSuccAbove v`. -/
theorem exists_finSuccAbove_of_ne {n : Nat} (v x : Fin (n + 1)) (hx : Ne x v) :
    exists i : Fin n, finSuccAbove v i = x :=
  Exists.intro (finPredAbove v x hx) (finSuccAbove_finPredAbove v x hx)

/-- `finSuccAbove` at the last index `n` is `Fin.castSucc`. -/
theorem finSuccAbove_last {n : Nat} (i : Fin n) :
    finSuccAbove (Fin.mk n (Nat.lt_succ_self n)) i = Fin.mk i.val (Nat.lt_succ_of_lt i.isLt) := by
  apply Fin.ext; dsimp only [finSuccAbove]; simp [i.isLt]

/-- Twin equivalence on `FinGraph n`: `u` and `v` have identical neighbors in `V \ {u, v}`. -/
def IsTwin {n : Nat} (G : FinGraph n) (u v : Fin n) : Prop :=
  forall w : Fin n, Ne w u -> Ne w v -> G.adj u w = G.adj v w

/-- Computable decidability of `IsTwin G u v`. -/
def decIsTwin {n : Nat} (G : FinGraph n) (u v : Fin n) : Decidable (IsTwin G u v) :=
  if h : (List.finRange n).all (fun w =>
      if w == u then true else if w == v then true else G.adj u w == G.adj v w) then
    isTrue (fun w hwu hwv => by
      have ha := List.all_eq_true.mp h w (List.mem_finRange w)
      have h1 : (w == u) = false := beq_false_of_ne hwu
      have h2 : (w == v) = false := beq_false_of_ne hwv
      simp only [h1, h2, Bool.false_eq_true, ite_false] at ha; exact beq_iff_eq.mp ha)
  else
    isFalse (fun htw => by
      apply h
      refine List.all_eq_true.mpr (fun w _ => ?_)
      by_cases hwu : w = u
      . simp [hwu]
      . by_cases hwv : w = v
        . simp [hwv]
        . have h1 : (w == u) = false := beq_false_of_ne hwu
          have h2 : (w == v) = false := beq_false_of_ne hwv
          simp only [h1, h2, Bool.false_eq_true, ite_false]; exact beq_iff_eq.mpr (htw w hwu hwv))

instance instDecidableIsTwin {n : Nat} (G : FinGraph n) (u v : Fin n) :
    Decidable (IsTwin G u v) :=
  decIsTwin G u v

/-- True (adjacent / clique) twin relation on `G`. -/
def IsTrueTwin {n : Nat} (G : FinGraph n) (u v : Fin n) : Prop :=
  G.adj u v = true /\ IsTwin G u v

/-- False (non-adjacent / independent) twin relation on distinct vertices of `G`. -/
def IsFalseTwin {n : Nat} (G : FinGraph n) (u v : Fin n) : Prop :=
  Ne u v /\ G.adj u v = false /\ IsTwin G u v

/-- Reflexivity of `IsTwin`. -/
theorem isTwin_refl {n : Nat} (G : FinGraph n) (u : Fin n) : IsTwin G u u :=
  fun _ _ _ => rfl

/-- Symmetry of `IsTwin`. -/
theorem isTwin_symm {n : Nat} (G : FinGraph n) {u v : Fin n} (h : IsTwin G u v) : IsTwin G v u :=
  fun w hwv hwu => (h w hwu hwv).symm

/-- Transitivity of `IsTwin`. -/
theorem isTwin_trans {n : Nat} (G : FinGraph n) {u v w : Fin n}
    (huv : IsTwin G u v) (hvw : IsTwin G v w) : IsTwin G u w := by
  intro x hxu hxw
  by_cases hxv : x = v
  . subst hxv
    by_cases huw : u = w
    . subst huw; rfl
    . have h1 : G.adj u x = G.adj x u := G.symm u x
      have h2 : G.adj x u = G.adj w u := hvw u (Ne.symm hxu) huw
      have h3 : G.adj w u = G.adj u w := G.symm w u
      have h4 : G.adj u w = G.adj x w := huv w (Ne.symm huw) (Ne.symm hxw)
      have h5 : G.adj x w = G.adj w x := G.symm x w; rw [h1, h2, h3, h4, h5]
  . exact (huv x hxu hxv).trans (hvw x hxv hxw)

/-- Any triplet of pairwise distinct twin vertices spans a clique or a coclique. -/
theorem isTwin_homog_of_triplet {n : Nat} (G : FinGraph n) {u v w : Fin n}
    (huv_ne : Ne u v) (huw_ne : Ne u w) (hvw_ne : Ne v w)
    (huv : IsTwin G u v) (hvw : IsTwin G v w) :
    G.adj u v = G.adj v w /\ G.adj u v = G.adj u w := by
  have h1 : G.adj u v = G.adj u w := by
    rw [G.symm u v, hvw u huv_ne huw_ne, G.symm w u]
  have h2 : G.adj u w = G.adj v w := huv w (Ne.symm huw_ne) (Ne.symm hvw_ne)
  exact And.intro (h1.trans h2) h1

/-- Twin class of vertex `u` in `G` as a duplicate-free list. -/
def twinClassList {n : Nat} (G : FinGraph n) (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (IsTwin G u v))

/-- Membership in `twinClassList G u` iff `IsTwin G u v`. -/
theorem mem_twinClassList {n : Nat} (G : FinGraph n) (u v : Fin n) :
    Membership.mem (twinClassList G u) v <-> IsTwin G u v := by
  dsimp only [twinClassList]
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

/-- `twinClassList G u` is duplicate-free. -/
theorem nodup_twinClassList {n : Nat} (G : FinGraph n) (u : Fin n) :
    (twinClassList G u).Nodup :=
  nodup_filter _ (List.nodup_finRange n)

/-- Twin vertices have identical `twinClassList`. -/
theorem twinClassList_eq_of_isTwin {n : Nat} (G : FinGraph n) {u v : Fin n} (h : IsTwin G u v) :
    twinClassList G u = twinClassList G v := by
  dsimp only [twinClassList]
  congr 1
  funext w
  apply decide_eq_decide.mpr
  exact Iff.intro (fun huw => isTwin_trans G (isTwin_symm G h) huw) (fun hvw => isTwin_trans G h hvw)

private theorem isTwin_adj_eq_share {n : Nat} (G : FinGraph n) {u a b c : Fin n}
    (ha : IsTwin G u a) (hb : IsTwin G u b) (hc : IsTwin G u c)
    (hab : Ne a b) (hac : Ne a c) : G.adj a b = G.adj a c := by
  by_cases hbc : b = c
  . subst hbc; rfl
  . have h1 : IsTwin G a b := isTwin_trans G (isTwin_symm G ha) hb
    have h2 : IsTwin G b c := isTwin_trans G (isTwin_symm G hb) hc
    exact (isTwin_homog_of_triplet G hab hac hbc h1 h2).2

/-- Every twin class is homogeneous: all distinct pairs in `twinClassList G u` share the same
adjacency boolean `b`. -/
theorem twinClassList_homog {n : Nat} (G : FinGraph n) (u : Fin n) :
    exists b : Bool, forall x y : Fin n,
      Membership.mem (twinClassList G u) x -> Membership.mem (twinClassList G u) y -> Ne x y ->
      G.adj x y = b := by
  by_cases hpair : exists a c : Fin n,
      Membership.mem (twinClassList G u) a /\ Membership.mem (twinClassList G u) c /\ Ne a c
  . let (Exists.intro a (Exists.intro c (And.intro ha (And.intro hc hac)))) := hpair
    refine Exists.intro (G.adj a c) (fun x y hx hy hxy => ?_)
    have htx := (mem_twinClassList G u x).mp hx; have hty := (mem_twinClassList G u y).mp hy
    have hta := (mem_twinClassList G u a).mp ha; have htc := (mem_twinClassList G u c).mp hc
    by_cases hxc : x = c
    . subst hxc
      rw [G.symm a x]; exact isTwin_adj_eq_share G htc hty hta hxy (Ne.symm hac)
    . have h1 : G.adj x y = G.adj x c := isTwin_adj_eq_share G htx hty htc hxy hxc
      have h2 : G.adj c x = G.adj c a := isTwin_adj_eq_share G htc htx hta (Ne.symm hxc) (Ne.symm hac)
      rw [h1, G.symm x c, h2, G.symm c a]
  . exact Exists.intro false (fun x y hx hy hxy =>
      False.elim (hpair (Exists.intro x (Exists.intro y (And.intro hx (And.intro hy hxy))))))


/-- A graph `G` has a triplet iff there exist three pairwise distinct mutually twin vertices. -/
def HasTriplet {n : Nat} (G : FinGraph n) : Prop :=
  exists u v w : Fin n, Ne u v /\ Ne u w /\ Ne v w /\ IsTwin G u v /\ IsTwin G v w

private theorem exists_two_other_of_nodup {alpha_T : Type} [BEq alpha_T] [LawfulBEq alpha_T]
    {L : List alpha_T} (u : alpha_T) (hnd : L.Nodup) (hlen : 3 <= L.length) :
    exists v1 v2 : alpha_T, Ne v1 u /\ Ne v2 u /\ Ne v1 v2 /\ Membership.mem L v1 /\ Membership.mem L v2 := by
  let L1 := L.erase u
  have hL1_len : 2 <= L1.length := by
    by_cases hu : Membership.mem L u
    . have h1 := List.length_erase_of_mem hu
      cases L with
      | nil => cases hu
      | cons _ _ => dsimp only [L1] at h1 |-; simp only [List.length_cons] at h1 hlen; omega
    . rw [show L1 = L from List.erase_of_not_mem hu]; omega
  cases hL1 : L1 with
  | nil => rw [hL1] at hL1_len; simp at hL1_len
  | cons v1 rest =>
      have hL1_nd : L1.Nodup := nodup_erase hnd; rw [hL1] at hL1_len hL1_nd
      cases hrest : rest with
      | nil => rw [hrest] at hL1_len; simp at hL1_len
      | cons v2 _ =>
          rw [hrest, List.nodup_cons] at hL1_nd
          have hv1_in : Membership.mem L1 v1 := by rw [hL1]; exact List.mem_cons_self
          have hw2_in : Membership.mem L1 v2 := by rw [hL1, hrest]; exact List.mem_cons_of_mem _ List.mem_cons_self
          exact Exists.intro v1 (Exists.intro v2 (And.intro (fun h => by subst h; exact not_mem_erase_self hnd hv1_in)
            (And.intro (fun h => by subst h; exact not_mem_erase_self hnd hw2_in)
              (And.intro (fun h => hL1_nd.1 (by rw [h]; exact List.mem_cons_self))
                (And.intro (List.mem_of_mem_erase hv1_in) (List.mem_of_mem_erase hw2_in))))))

/-- `HasTriplet G` holds iff some vertex `u` has twin class of size `>= 3`. -/
theorem hasTriplet_iff_exists_twinClass_ge_three {n : Nat} (G : FinGraph n) :
    HasTriplet G <-> exists u : Fin n, 3 <= (twinClassList G u).length := by
  constructor
  . intro (Exists.intro u (Exists.intro v (Exists.intro w
      (And.intro huv (And.intro huw (And.intro hvw (And.intro htw1 htw2)))))))
    have hnd : ([u, v, w] : List (Fin n)).Nodup := by simp [List.nodup_cons, huv, huw, hvw]
    exact Exists.intro u (length_le_of_nodup_subset hnd (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h
      . rw [h]; exact (mem_twinClassList G u u).mpr (isTwin_refl G u)
      . rw [h]; exact (mem_twinClassList G u v).mpr htw1
      . rw [h]; exact (mem_twinClassList G u w).mpr (isTwin_trans G htw1 htw2)))
  . intro (Exists.intro u hlen)
    let (Exists.intro v (Exists.intro w (And.intro hvu (And.intro hwu
      (And.intro hvw (And.intro hv_in hw_in)))))) :=
      exists_two_other_of_nodup u (nodup_twinClassList G u) hlen
    have htw_uv := (mem_twinClassList G u v).mp hv_in
    exact Exists.intro u (Exists.intro v (Exists.intro w (And.intro (Ne.symm hvu)
      (And.intro (Ne.symm hwu) (And.intro hvw (And.intro htw_uv
        (isTwin_trans G (isTwin_symm G htw_uv) ((mem_twinClassList G u w).mp hw_in))))))))

/-- Maximum twin-class size of `G : FinGraph n` (`0` when `n = 0`). -/
def maxTwinClassSize {n : Nat} (G : FinGraph n) : Nat :=
  (List.finRange n).foldl (fun acc u => Nat.max acc (twinClassList G u).length) 0

private theorem foldl_max_ge_init {alpha_T : Type} (f : alpha_T -> Nat) :
    forall (xs : List alpha_T) (init : Nat),
      init <= xs.foldl (fun acc z => Nat.max acc (f z)) init
  | [], _ => Nat.le_refl _
  | _ :: ys, init => by
      dsimp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) (foldl_max_ge_init f ys _)

private theorem foldl_max_ge_mem {alpha_T : Type} (f : alpha_T -> Nat) :
    forall (xs : List alpha_T) (init : Nat) (x : alpha_T),
      Membership.mem xs x -> f x <= xs.foldl (fun acc y => Nat.max acc (f y)) init
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | y :: ys, init, x, hx => by
      dsimp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      . exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init f ys _)
      . exact foldl_max_ge_mem f ys _ x hx'

private theorem foldl_max_exists_or_init {alpha_T : Type} (f : alpha_T -> Nat) :
    forall (xs : List alpha_T) (init : Nat),
      xs.foldl (fun acc y => Nat.max acc (f y)) init = init \/
      exists x : alpha_T, Membership.mem xs x /\
        xs.foldl (fun acc y => Nat.max acc (f y)) init = f x
  | [], init => Or.inl rfl
  | y :: ys, init => by
      dsimp only [List.foldl_cons]
      cases foldl_max_exists_or_init f ys (Nat.max init (f y)) with
      | inl hinit =>
          by_cases hle : init <= f y
          . have hmax : Nat.max init (f y) = f y := Nat.max_eq_right hle
            rw [hmax] at hinit
            exact Or.inr (Exists.intro y (And.intro List.mem_cons_self (by simpa [hmax] using hinit)))
          . have hmax : Nat.max init (f y) = init := Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_le hle))
            rw [hmax] at hinit; exact Or.inl (by simpa [hmax] using hinit)
      | inr h =>
          let (Exists.intro x (And.intro hx hfx)) := h
          exact Or.inr (Exists.intro x (And.intro (List.mem_cons_of_mem _ hx) hfx))

/-- Every twin class of `G` has length `<= maxTwinClassSize G`. -/
theorem twinClassList_length_le_maxTwinClassSize {n : Nat} (G : FinGraph n) (u : Fin n) :
    (twinClassList G u).length <= maxTwinClassSize G :=
  foldl_max_ge_mem (fun v => (twinClassList G v).length) (List.finRange n) 0 u (List.mem_finRange u)

/-- For `0 < n`, some vertex `v` achieves `(twinClassList G v).length = maxTwinClassSize G`. -/
theorem exists_maxTwinClass {n : Nat} (G : FinGraph (n + 1)) :
    exists v : Fin (n + 1), (twinClassList G v).length = maxTwinClassSize G := by
  rcases foldl_max_exists_or_init (fun u => (twinClassList G u).length) (List.finRange (n + 1)) 0 with h0 | h1
  . have hpos : 1 <= (twinClassList G (Fin.mk 0 (Nat.succ_pos n))).length := by
      have hm := (mem_twinClassList G (Fin.mk 0 (Nat.succ_pos n)) (Fin.mk 0 (Nat.succ_pos n))).mpr
        (isTwin_refl G _)
      cases hcl : twinClassList G (Fin.mk 0 (Nat.succ_pos n)) with
      | nil => rw [hcl] at hm; cases hm
      | cons _ _ => simp
    have hle := twinClassList_length_le_maxTwinClassSize G (Fin.mk 0 (Nat.succ_pos n))
    dsimp only [maxTwinClassSize] at h0 hle
    rw [h0] at hle; omega
  . let (Exists.intro v (And.intro _ hv)) := h1
    exact Exists.intro v hv.symm

/-- `HasTriplet G` iff `3 <= maxTwinClassSize G`. -/
theorem hasTriplet_iff_three_le_maxTwinClassSize {n : Nat} (G : FinGraph n) :
    HasTriplet G <-> 3 <= maxTwinClassSize G := by
  rw [hasTriplet_iff_exists_twinClass_ge_three]
  constructor
  . intro (Exists.intro u hu)
    exact Nat.le_trans hu (twinClassList_length_le_maxTwinClassSize G u)
  . intro hle
    cases n with
    | zero =>
        dsimp only [maxTwinClassSize] at hle
        simp at hle
    | succ n' =>
        let (Exists.intro v hv) := exists_maxTwinClass G
        exact Exists.intro v (by rw [hv]; exact hle)

/-- **Twin Property (a):** Twins in `G` remain twins in `delVertex G v`. -/
theorem twin_delVertex_of_twin {n : Nat} (G : FinGraph (n + 1)) (v : Fin (n + 1)) {i j : Fin n}
    (h : IsTwin G (finSuccAbove v i) (finSuccAbove v j)) :
    IsTwin (delVertex G v) i j := by
  intro w hwi hwj
  have hw1 : Ne (finSuccAbove v w) (finSuccAbove v i) := fun heq => hwi (finSuccAbove_inj v heq)
  have hw2 : Ne (finSuccAbove v w) (finSuccAbove v j) := fun heq => hwj (finSuccAbove_inj v heq)
  exact h (finSuccAbove v w) hw1 hw2

/-- **Twin Property (b):** Twins in `delVertex G v` are twins in `G` iff they agree on `v`. -/
theorem twin_delVertex_iff_adj {n : Nat} (G : FinGraph (n + 1)) (v : Fin (n + 1)) {i j : Fin n}
    (h : IsTwin (delVertex G v) i j) :
    IsTwin G (finSuccAbove v i) (finSuccAbove v j) <->
      G.adj (finSuccAbove v i) v = G.adj (finSuccAbove v j) v := by
  constructor
  . intro htw
    exact htw v (Ne.symm (finSuccAbove_ne v i)) (Ne.symm (finSuccAbove_ne v j))
  . intro hadj w hwi hwj
    by_cases hwv : w = v
    . subst hwv; exact hadj
    . let (Exists.intro w0 hw0) := exists_finSuccAbove_of_ne v w hwv
      subst hw0
      have hw0i : Ne w0 i := fun heq => hwi (congrArg (finSuccAbove v) heq)
      have hw0j : Ne w0 j := fun heq => hwj (congrArg (finSuccAbove v) heq); exact h w0 hw0i hw0j

/-- **Twin Property (b, Splitting Bound):** Any `Nodup` list of pairwise twins in `delVertex G v`
splits into at most two twin classes of `G`, hence has length `<= 2 * maxTwinClassSize G`. -/
private theorem list_filter_part_len {alpha_T : Type} (p : alpha_T -> Bool) :
    forall xs : List alpha_T, xs.length = (xs.filter p).length + (xs.filter (fun x => !(p x))).length
  | [] => rfl
  | x :: xs => by
      have ih := list_filter_part_len p xs; rw [List.filter_cons, List.filter_cons]
      cases hpx : p x <;> simp [List.length_cons] <;> omega

private theorem list_filter_complement_len {alpha_T : Type} (p : alpha_T -> Bool) (xs : List alpha_T) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length :=
  (list_filter_part_len p xs).symm

/-- **Twin Property (b):** Deleting `v` splits any twin class in `G - v` into at most two twin classes of `G`. -/
theorem twin_class_split_bound {n : Nat} (G : FinGraph (n + 1)) (v : Fin (n + 1))
    (L : List (Fin n)) (hnd : L.Nodup) (htw : forall i j, Membership.mem L i -> Membership.mem L j ->
      IsTwin (delVertex G v) i j) :
    L.length <= 2 * maxTwinClassSize G := by
  let p : Fin n -> Bool := fun i => G.adj (finSuccAbove v i) v
  let Lt := L.filter p
  let Lf := L.filter (fun i => !(p i))
  have hpart := list_filter_part_len p L
  have hbound : forall (b : Bool) (Lb : List (Fin n)), Lb.Nodup ->
      (forall i, Membership.mem Lb i -> Membership.mem L i /\ p i = b) ->
      Lb.length <= maxTwinClassSize G := fun b Lb hLb_nd hLb => by
    cases hLb_eq : Lb with
    | nil => exact Nat.zero_le _
    | cons i0 _ =>
        have hi0 : Membership.mem Lb i0 := by rw [hLb_eq]; exact List.mem_cons_self
        have hle1 := length_le_of_nodup_subset (nodup_map_of_inj (fun _ _ h => finSuccAbove_inj v h) hLb_nd)
          (fun x hx => by
            let (Exists.intro i (And.intro hi hx_eq)) := List.mem_map.mp hx; subst hx_eq
            exact (mem_twinClassList G _ _).mpr ((twin_delVertex_iff_adj G v (htw i0 i (hLb i0 hi0).1
              (hLb i hi).1)).mpr ((hLb i0 hi0).2.trans (hLb i hi).2.symm)))
        rw [List.length_map, hLb_eq] at hle1
        exact Nat.le_trans hle1 (twinClassList_length_le_maxTwinClassSize G (finSuccAbove v i0))
  have ht_le := hbound true Lt (nodup_filter p hnd) (fun i hi => List.mem_filter.mp hi)
  have hf_le := hbound false Lf (nodup_filter _ hnd) (fun i hi => by
    have hf := List.mem_filter.mp hi
    cases hadj : p i
    . exact And.intro hf.1 rfl
    . have h2 := hf.2; rw [hadj] at h2; cases h2)
  have hpart' : L.length = Lt.length + Lf.length := hpart
  omega

/-- **Twin Property (c):** If `G` has no distinct twins, then `delVertex G v` has no triplet. -/
theorem no_triplet_delVertex_of_no_twins {n : Nat} (G : FinGraph (n + 1)) (v : Fin (n + 1))
    (hnotw : forall x y : Fin (n + 1), IsTwin G x y -> x = y) :
    Not (HasTriplet (delVertex G v)) := by
  intro (Exists.intro i1 (Exists.intro i2 (Exists.intro i3
    (And.intro h12 (And.intro h13 (And.intro h23 (And.intro htw12 htw23)))))))
  have htw13 : IsTwin (delVertex G v) i1 i3 := isTwin_trans (delVertex G v) htw12 htw23
  cases hb1 : G.adj (finSuccAbove v i1) v <;>
  cases hb2 : G.adj (finSuccAbove v i2) v <;>
  cases hb3 : G.adj (finSuccAbove v i3) v
  . exact h12 (finSuccAbove_inj v (hnotw _ _ ((twin_delVertex_iff_adj G v htw12).mpr (hb1.trans hb2.symm))))
  . exact h12 (finSuccAbove_inj v (hnotw _ _ ((twin_delVertex_iff_adj G v htw12).mpr (hb1.trans hb2.symm))))
  . exact h13 (finSuccAbove_inj v (hnotw _ _ ((twin_delVertex_iff_adj G v htw13).mpr (hb1.trans hb3.symm))))
  . exact h23 (finSuccAbove_inj v (hnotw _ _ ((twin_delVertex_iff_adj G v htw23).mpr (hb2.trans hb3.symm))))
  . exact h23 (finSuccAbove_inj v (hnotw _ _ ((twin_delVertex_iff_adj G v htw23).mpr (hb2.trans hb3.symm))))
  . exact h13 (finSuccAbove_inj v (hnotw _ _ ((twin_delVertex_iff_adj G v htw13).mpr (hb1.trans hb3.symm))))
  . exact h12 (finSuccAbove_inj v (hnotw _ _ ((twin_delVertex_iff_adj G v htw12).mpr (hb1.trans hb2.symm))))
  . exact h12 (finSuccAbove_inj v (hnotw _ _ ((twin_delVertex_iff_adj G v htw12).mpr (hb1.trans hb2.symm))))

/-- **Twin Property (d):** If `v` has a twin `v' != v` in `G`, then any two twins `i, j` in
`delVertex G v` neither of which maps to `v'` are already twins in `G`. -/
theorem twin_delVertex_imp_of_other_twin {n : Nat} (G : FinGraph (n + 1)) {v v' : Fin (n + 1)}
    (hne : Ne v' v) (htw : IsTwin G v v') {i j : Fin n}
    (hij : IsTwin (delVertex G v) i j)
    (hi : Ne (finSuccAbove v i) v') (hj : Ne (finSuccAbove v j) v') :
    IsTwin G (finSuccAbove v i) (finSuccAbove v j) := by
  refine (twin_delVertex_iff_adj G v hij).mpr ?_
  let (Exists.intro w0 hw0) := exists_finSuccAbove_of_ne v v' hne
  have hw0i : Ne w0 i := fun heq => hi (by rw [<- hw0, heq])
  have hw0j : Ne w0 j := fun heq => hj (by rw [<- hw0, heq])
  have hadj_del : G.adj (finSuccAbove v i) v' = G.adj (finSuccAbove v j) v' := by
    rw [<- hw0]; exact hij w0 hw0i hw0j
  have hi_v : G.adj (finSuccAbove v i) v = G.adj (finSuccAbove v i) v' := by
    rw [G.symm _ v, G.symm _ v']; exact htw (finSuccAbove v i) (finSuccAbove_ne v i) hi
  have hj_v : G.adj (finSuccAbove v j) v = G.adj (finSuccAbove v j) v' := by
    rw [G.symm _ v, G.symm _ v']; exact htw (finSuccAbove v j) (finSuccAbove_ne v j) hj
  rw [hi_v, hj_v, hadj_del]

/-- **Twin Property (e):** If `v` has at least two distinct twins in `G` (`3 <= |T(v)|`),
then `IsTwin (delVertex G v) i j <-> IsTwin G (finSuccAbove v i) (finSuccAbove v j)`. -/
theorem twin_delVertex_iff_of_two_twins {n : Nat} (G : FinGraph (n + 1)) {v : Fin (n + 1)}
    (hlen : 3 <= (twinClassList G v).length) (i j : Fin n) :
    IsTwin (delVertex G v) i j <-> IsTwin G (finSuccAbove v i) (finSuccAbove v j) := by
  constructor
  . intro hij
    let (Exists.intro v1 (Exists.intro v2 (And.intro hv1_ne (And.intro hv2_ne
      (And.intro hv12 (And.intro hv1_in hv2_in)))))) :=
      exists_two_other_of_nodup v (nodup_twinClassList G v) hlen
    have htw1 : IsTwin G v v1 := (mem_twinClassList G v v1).mp hv1_in
    have htw2 : IsTwin G v v2 := (mem_twinClassList G v v2).mp hv2_in
    by_cases hi1 : finSuccAbove v i = v1
    . by_cases hj2 : finSuccAbove v j = v2
      . rw [hi1, hj2]; exact isTwin_trans G (isTwin_symm G htw1) htw2
      . exact twin_delVertex_imp_of_other_twin G hv2_ne htw2 hij (by rw [hi1]; exact hv12) hj2
    . by_cases hj1 : finSuccAbove v j = v1
      . by_cases hi2 : finSuccAbove v i = v2
        . rw [hi2, hj1]; exact isTwin_trans G (isTwin_symm G htw2) htw1
        . exact twin_delVertex_imp_of_other_twin G hv2_ne htw2 hij hi2 (by rw [hj1]; exact hv12)
      . exact twin_delVertex_imp_of_other_twin G hv1_ne htw1 hij hi1 hj1
  . exact twin_delVertex_of_twin G v

/-- **Twin Property (f):** If `G : FinGraph (n + 1)` has no triplet, there exists `v` such that
`delVertex G v` has no triplet either. -/
theorem exists_delVertex_no_triplet {n : Nat} (G : FinGraph (n + 1)) (hno : Not (HasTriplet G)) :
    exists v : Fin (n + 1), Not (HasTriplet (delVertex G v)) := by
  by_cases htw : exists x y : Fin (n + 1), Ne x y /\ IsTwin G x y
  . let (Exists.intro v (Exists.intro v' (And.intro hvv' htw_vv'))) := htw
    by_cases hdel_v : HasTriplet (delVertex G v)
    . let (Exists.intro w1 (Exists.intro w2 (Exists.intro w3
        (And.intro h12 (And.intro h13 (And.intro h23 (And.intro htw12 htw23))))))) := hdel_v
      have htw13 : IsTwin (delVertex G v) w1 w3 := isTwin_trans (delVertex G v) htw12 htw23
      have hnot_all : Not (Ne (finSuccAbove v w1) v' /\ Ne (finSuccAbove v w2) v' /\
          Ne (finSuccAbove v w3) v') := fun (And.intro ha1 (And.intro ha2 ha3)) => hno (by
        have ht12 := twin_delVertex_imp_of_other_twin G (Ne.symm hvv') htw_vv' htw12 ha1 ha2
        have ht23 := twin_delVertex_imp_of_other_twin G (Ne.symm hvv') htw_vv' htw23 ha2 ha3
        exact Exists.intro (finSuccAbove v w1) (Exists.intro (finSuccAbove v w2)
          (Exists.intro (finSuccAbove v w3) (And.intro (fun e => h12 (finSuccAbove_inj v e))
            (And.intro (fun e => h13 (finSuccAbove_inj v e))
              (And.intro (fun e => h23 (finSuccAbove_inj v e)) (And.intro ht12 ht23)))))))
      have hpick : exists w_vp u0 u0' : Fin n,
          Ne w_vp u0 /\ Ne w_vp u0' /\ Ne u0 u0' /\ finSuccAbove v w_vp = v' /\
          IsTwin (delVertex G v) w_vp u0 /\ IsTwin (delVertex G v) w_vp u0' := by
        by_cases h1 : finSuccAbove v w1 = v'
        . exact Exists.intro w1 (Exists.intro w2 (Exists.intro w3 (And.intro h12 (And.intro h13
            (And.intro h23 (And.intro h1 (And.intro htw12 htw13)))))))
        . by_cases h2 : finSuccAbove v w2 = v'
          . exact Exists.intro w2 (Exists.intro w1 (Exists.intro w3 (And.intro (Ne.symm h12)
              (And.intro h23 (And.intro h13 (And.intro h2
                (And.intro (isTwin_symm (delVertex G v) htw12) htw23)))))))
          . by_cases h3 : finSuccAbove v w3 = v'
            . exact Exists.intro w3 (Exists.intro w1 (Exists.intro w2 (And.intro (Ne.symm h13)
                (And.intro (Ne.symm h23) (And.intro h12 (And.intro h3
                  (And.intro (isTwin_symm (delVertex G v) htw13) (isTwin_symm (delVertex G v) htw23))))))))
            . exact False.elim (hnot_all (And.intro h1 (And.intro h2 h3)))
      let (Exists.intro w_vp (Exists.intro u0 (Exists.intro u0'
        (And.intro hvu0 (And.intro hvu0' (And.intro hu00' (And.intro hvp_eq (And.intro htv_u0 htv_u0')))))))) := hpick
      let u := finSuccAbove v u0
      let u' := finSuccAbove v u0'
      have hu_v : Ne u v := finSuccAbove_ne v u0; have hu'_v : Ne u' v := finSuccAbove_ne v u0'
      have hu_v' : Ne u v' := fun e => hvu0 (finSuccAbove_inj v (hvp_eq.trans e.symm))
      have hu'_v' : Ne u' v' := fun e => hvu0' (finSuccAbove_inj v (hvp_eq.trans e.symm))
      have hu_u' : Ne u u' := fun e => hu00' (finSuccAbove_inj v e)
      have htw_uu' : IsTwin G u u' :=
        twin_delVertex_imp_of_other_twin G (Ne.symm hvv') htw_vv'
          (isTwin_trans (delVertex G v) (isTwin_symm (delVertex G v) htv_u0) htv_u0') hu_v' hu'_v'
      have hadj_uu' : G.adj v' u' = G.adj u u' := by
        rw [<- hvp_eq]; exact htv_u0 u0' (Ne.symm hvu0') (Ne.symm hu00')
      have hadj_v'u : G.adj v' u = G.adj u' u := by
        rw [<- hvp_eq]; exact htv_u0' u0 (Ne.symm hvu0) hu00'
      have hbad_vv' : G.adj v v' = G.adj u u' -> False := fun hvv'_eq => hno (by
        refine Exists.intro v (Exists.intro v' (Exists.intro u (And.intro hvv'
          (And.intro (Ne.symm hu_v) (And.intro (Ne.symm hu_v') (And.intro htw_vv' (fun z hzv' hzu => ?_)))))))
        by_cases hzv : z = v
        . rw [hzv, G.symm v' v, G.symm u v, hvv'_eq, G.symm u u', <- hadj_v'u, <- htw_vv' u hu_v hu_v']
        . by_cases hzu' : z = u'
          . rw [hzu']; exact hadj_uu'
          . let (Exists.intro z0 hz0) := exists_finSuccAbove_of_ne v z hzv
            rw [<- hz0, <- hvp_eq]
            exact htv_u0 z0 (fun e => hzv' (by rw [<- hz0, e, hvp_eq])) (fun e => hzu (by rw [<- hz0, e])))
      have hno_u'_twin : forall (a b : Fin n), Ne a b -> finSuccAbove u a = u' ->
          Not (IsTwin (delVertex G u) a b) := by
        intro a b hab ha_eq htw_ab
        let x := finSuccAbove u b; have hx_u : Ne x u := finSuccAbove_ne u b
        have hx_u' : Ne x u' := fun e => hab (finSuccAbove_inj u (ha_eq.trans e.symm))
        by_cases hxv : x = v
        . let (Exists.intro wv' hwv') := exists_finSuccAbove_of_ne u v' (Ne.symm hu_v')
          have h1 : G.adj u' v' = G.adj v v' := by
            have := htw_ab wv'
              (fun e => hu'_v' (ha_eq.symm.trans ((congrArg (finSuccAbove u) e).symm.trans hwv')))
              (fun e => hvv' (hwv'.symm.trans ((congrArg (finSuccAbove u) e).trans hxv)).symm)
            dsimp only [delVertex] at this
            change G.adj (finSuccAbove u a) (finSuccAbove u wv') = G.adj x (finSuccAbove u wv') at this
            rwa [ha_eq, hwv', hxv] at this
          exact hbad_vv' (h1.symm.trans (by rw [G.symm u' v']; exact hadj_uu'))
        . let (Exists.intro wv hwv) := exists_finSuccAbove_of_ne u v (Ne.symm hu_v)
          have huv_v : G.adj u' v = G.adj u' v' := by
            rw [G.symm u' v, G.symm u' v']; exact htw_vv' u' hu'_v hu'_v'
          by_cases hxv' : x = v'
          . have h1 : G.adj u' v = G.adj v' v := by
              have := htw_ab wv
                (fun e => hu'_v (ha_eq.symm.trans ((congrArg (finSuccAbove u) e).symm.trans hwv)))
                (fun e => hvv' (hxv'.symm.trans ((congrArg (finSuccAbove u) e).symm.trans hwv)).symm)
              dsimp only [delVertex] at this
              change G.adj (finSuccAbove u a) (finSuccAbove u wv) = G.adj x (finSuccAbove u wv) at this
              rwa [ha_eq, hwv, hxv'] at this
            exact hbad_vv' (by rw [G.symm v v', <- h1, huv_v, G.symm u' v', hadj_uu'])
          . have h1 : G.adj u' v = G.adj x v := by
              have := htw_ab wv
                (fun e => hu'_v (ha_eq.symm.trans ((congrArg (finSuccAbove u) e).symm.trans hwv)))
                (fun e => hxv ((congrArg (finSuccAbove u) e).symm.trans hwv))
              dsimp only [delVertex] at this
              change G.adj (finSuccAbove u a) (finSuccAbove u wv) = G.adj x (finSuccAbove u wv) at this
              rwa [ha_eq, hwv] at this
            let (Exists.intro x0 hx0) := exists_finSuccAbove_of_ne v x hxv
            have h2 : G.adj v' x = G.adj u' x := by
              rw [<- hx0, <- hvp_eq]
              exact htv_u0' x0 (fun e => hxv' (by rw [<- hx0, e, hvp_eq])) (fun e => hx_u' (by rw [<- hx0, e]))
            have h6 : G.adj u' u = G.adj x u := by
              rw [G.symm x u, htw_uu' x hx_u hx_u', <- h2, <- (htw_vv' x hxv hxv'),
                G.symm v x, <- h1, huv_v, G.symm u' v', hadj_uu', G.symm u u']
            have htw_u'x : IsTwin G u' x := by
              rw [<- ha_eq]; exact (twin_delVertex_iff_adj G u htw_ab).mpr (by rw [ha_eq]; exact h6)
            exact hno (Exists.intro u (Exists.intro u' (Exists.intro x (And.intro hu_u'
              (And.intro (Ne.symm hx_u) (And.intro (Ne.symm hx_u') (And.intro htw_uu' htw_u'x)))))))
      refine Exists.intro u (fun (Exists.intro a (Exists.intro b (Exists.intro c
        (And.intro hab (And.intro hac (And.intro hbc (And.intro htwab htwbc))))))) => ?_)
      by_cases ha : finSuccAbove u a = u'
      . exact hno_u'_twin a b hab ha htwab
      . by_cases hb : finSuccAbove u b = u'
        . exact hno_u'_twin b a (Ne.symm hab) hb (isTwin_symm (delVertex G u) htwab)
        . by_cases hc : finSuccAbove u c = u'
          . exact hno_u'_twin c a (Ne.symm hac) hc
              (isTwin_symm (delVertex G u) (isTwin_trans (delVertex G u) htwab htwbc))
          . exact hno (Exists.intro (finSuccAbove u a) (Exists.intro (finSuccAbove u b)
              (Exists.intro (finSuccAbove u c) (And.intro (fun e => hab (finSuccAbove_inj u e))
                (And.intro (fun e => hac (finSuccAbove_inj u e))
                  (And.intro (fun e => hbc (finSuccAbove_inj u e))
                    (And.intro (twin_delVertex_imp_of_other_twin G (Ne.symm hu_u') htw_uu' htwab ha hb)
                      (twin_delVertex_imp_of_other_twin G (Ne.symm hu_u') htw_uu' htwbc hb hc))))))))
    . exact Exists.intro v hdel_v
  . refine Exists.intro (Fin.mk 0 (Nat.succ_pos n)) (no_triplet_delVertex_of_no_twins G _ (fun x y hxy => ?_))
    exact Classical.byContradiction fun hne => htw (Exists.intro x (Exists.intro y (And.intro hne hxy)))

/-- Index clamping map `Fin (n + 1) -> Fin n` sending `n` to `k`. -/
def clampIdx {n : Nat} (k : Fin n) (a : Fin (n + 1)) : Fin n :=
  if h : a.val < n then (Fin.mk a.val h) else k

/-- Appending a duplicate of row and column `k` to an `n x n` matrix `M`. -/
def dupRowCol {F : Type} {n : Nat} (M : Mat F n n) (k : Fin n) : Mat F (n + 1) (n + 1) :=
  fun i j => M (clampIdx k i) (clampIdx k j)

/-- Duplicating row and column `k` preserves symmetry. -/
theorem dupRowCol_symm {F : Type} {n : Nat} (M : Mat F n n) (k : Fin n) (hsym : IsSymmetric M) :
    IsSymmetric (dupRowCol M k) :=
  fun i j => hsym (clampIdx k i) (clampIdx k j)

/-- Duplicating row and column `k` does not increase matrix rank. -/
theorem dupRowCol_matRank_le {F : Type} (K : FieldOps F) {n : Nat} (M : Mat F n n) (k : Fin n) :
    matRank K (dupRowCol M k) <= matRank K M := by
  let B := ((colBasis K M).map (colVec M)).map (fun v i => v (clampIdx k i))
  have hspan : forall j : Fin (n + 1), InSpan K B (colVec (dupRowCol M k) j) := fun j =>
    inSpan_comp K (clampIdx k) ((colBasis_spec K M).2.2 (clampIdx k j))
  have h := matRank_le_spanning_length K (dupRowCol M k) B hspan
  simpa [B, matRank] using h

/-- Deleting the last row and column of `dupRowCol M k` recovers `M`. -/
theorem dupRowCol_submatrix {F : Type} {n : Nat} (M : Mat F n n) (k : Fin n) :
    submatrix (dupRowCol M k) (finSuccAbove (Fin.mk n (Nat.lt_succ_self n)))
      (finSuccAbove (Fin.mk n (Nat.lt_succ_self n))) = M := by
  funext i j
  dsimp only [submatrix, dupRowCol, clampIdx]
  rw [finSuccAbove_last i, finSuccAbove_last j]
  simp [i.isLt, j.isLt]

/-- Row `k` and row `n` of `dupRowCol M k` are identical. -/
theorem dupRowCol_row_eq {F : Type} {n : Nat} (M : Mat F n n) (k : Fin n) :
    rowVec (dupRowCol M k) (finSuccAbove (Fin.mk n (Nat.lt_succ_self n)) k) =
      rowVec (dupRowCol M k) (Fin.mk n (Nat.lt_succ_self n)) := by
  funext j
  dsimp only [rowVec, dupRowCol, clampIdx]
  rw [finSuccAbove_last k]
  simp [k.isLt]

/-- **Property `(*)` (Ding & Kotlov 2006, Section 3):**
`Mk` is closed under duplicating any row and column of a matrix in `Mk`. -/
def DuplicationClosed (Mk : MatClass) : Prop :=
  forall {n : Nat} (e : FieldMatrix n) (k : Fin n), Mk n e ->
    exists j : Fin (n + 1), exists M' : Mat e.F (n + 1) (n + 1), exists hsym' : IsSymmetric M',
      rowVec M' (finSuccAbove j k) = rowVec M' j /\
      submatrix M' (finSuccAbove j) (finSuccAbove j) = e.M /\
      Mk (n + 1) (FieldMatrix.mk e.F e.inst M' hsym')

/-- Fixed-field matrix class `fixedFieldClass K k` satisfies `(*)` (`DuplicationClosed`). -/
theorem fixedFieldClass_duplicationClosed {F : Type} (K : FieldOps F) (k : Nat) :
    DuplicationClosed (fixedFieldClass K k) := by
  intro n e i he
  let (Exists.intro M0 h1) := he
  let (Exists.intro hsym h2) := h1
  let (And.intro hrk he_eq) := h2
  subst he_eq
  refine Exists.intro (Fin.mk n (Nat.lt_succ_self n)) (Exists.intro (dupRowCol M0 i)
    (Exists.intro (dupRowCol_symm M0 i hsym)
      (And.intro (dupRowCol_row_eq M0 i) (And.intro (dupRowCol_submatrix M0 i) ?_))))
  exact Exists.intro (dupRowCol M0 i) (Exists.intro (dupRowCol_symm M0 i hsym)
    (And.intro (Nat.le_trans (dupRowCol_matRank_le K M0 i) hrk) rfl))

private theorem decide_ne_zero_eq_adj {F : Type} (K : FieldOps F) [DecidableEq F] {n : Nat}
    {M : Mat F n n} {H : FinGraph n} (hrep : Represents K M H) {a b : Fin n} (hab : Ne a b) :
    decide (Ne (M a b) K.zero) = H.adj a b := by
  have hiff := represents_adj_true_iff hrep hab
  cases hadj : H.adj a b with
  | true => exact decide_eq_true (hiff.mpr hadj)
  | false =>
      have hnot : Not (Ne (M a b) K.zero) := fun hnz => by
        have ht := hiff.mp hnz; rw [hadj] at ht; cases ht
      exact decide_eq_false hnot

/-- General twin-extension representation theorem: if `M'` extends `M` (representing `H` isomorphic
to `delVertex G v`) by duplicating row/col `iso.toFun u` at `j` where `u` is a twin of `v` in `G`,
and `M (iso.toFun u) (iso.toFun u)` matches `G.adj (finSuccAbove v u) v`, then `M'` represents `G`. -/
theorem twin_extension_represents_of_diag {F : Type} (K : FieldOps F) {n : Nat}
    {G : FinGraph (n + 1)} {H : FinGraph n} (v : Fin (n + 1)) (u : Fin n)
    (htw : IsTwin G (finSuccAbove v u) v) (iso : FinGraphIso (delVertex G v) H)
    {M : Mat F n n} (hrep : Represents K M H)
    {j : Fin (n + 1)} {M' : Mat F (n + 1) (n + 1)} (hsym' : IsSymmetric M')
    (hrow : rowVec M' (finSuccAbove j (iso.toFun u)) = rowVec M' j)
    (hsub : submatrix M' (finSuccAbove j) (finSuccAbove j) = M)
    (hdiag_true : G.adj (finSuccAbove v u) v = true -> Ne (M (iso.toFun u) (iso.toFun u)) K.zero)
    (hdiag_false : G.adj (finSuccAbove v u) v = false -> M (iso.toFun u) (iso.toFun u) = K.zero) :
    RepresentsIso K M' G := by
  letI := K.decEq
  let H' : FinGraph (n + 1) :=
    { adj := fun a b => if a == b then false else decide (Ne (M' a b) K.zero)
      symm := fun a b => by
        by_cases hab : a = b
        . subst hab; simp
        . simp [beq_false_of_ne hab, beq_false_of_ne (Ne.symm hab), hsym' a b]
      loopless := fun a => by simp }
  have hrep' : Represents K M' H' := by
    refine And.intro hsym' (fun a b hab => ?_)
    dsimp only [H']
    simp only [beq_false_of_ne hab, Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
    exact Iff.intro (fun hz hnz => hnz hz) (fun hnnz => Classical.byContradiction fun hnz => hnnz hnz)
  let toFun : Fin (n + 1) -> Fin (n + 1) := fun x =>
    if hx : x = v then j else finSuccAbove j (iso.toFun (finPredAbove v x hx))
  let invFun : Fin (n + 1) -> Fin (n + 1) := fun y =>
    if hy : y = j then v else finSuccAbove v (iso.invFun (finPredAbove j y hy))
  have hleft : forall x, invFun (toFun x) = x := fun x => by
    dsimp only [toFun, invFun]
    by_cases hx : x = v
    . subst hx; simp
    . simp only [eq_false hx, dite_false, eq_false (finSuccAbove_ne j _),
        finPredAbove_finSuccAbove, iso.left_inv, finSuccAbove_finPredAbove]
  have hright : forall y, toFun (invFun y) = y := fun y => by
    dsimp only [invFun, toFun]
    by_cases hy : y = j
    . subst hy; simp
    . simp only [eq_false hy, dite_false, eq_false (finSuccAbove_ne v _),
        finPredAbove_finSuccAbove, iso.right_inv, finSuccAbove_finPredAbove]
  have hM'_sub : forall a b : Fin n, M' (finSuccAbove j a) (finSuccAbove j b) = M a b := fun a b =>
    congrFun (congrFun hsub a) b
  have hM'_j : forall a : Fin n, M' (finSuccAbove j a) j = M (iso.toFun u) a := fun a => by
    rw [hsym' (finSuccAbove j a) j]; have h1 := congrFun hrow (finSuccAbove j a)
    dsimp only [rowVec] at h1
    rw [<- h1, hM'_sub]
  have hmap_v : forall y : Fin (n + 1), H'.adj (toFun v) (toFun y) = G.adj v y := fun y => by
    by_cases hy : y = v
    . subst hy; rw [H'.loopless, G.loopless]
    . have hto_ne : Ne (toFun v) (toFun y) := fun heq => hy (by
        have h := congrArg invFun heq; rwa [hleft, hleft, eq_comm] at h)
      have htox : toFun v = j := by simp [toFun]
      have htoy : toFun y = finSuccAbove j (iso.toFun (finPredAbove v y hy)) := by simp [toFun, hy]
      dsimp only [H']
      simp only [beq_false_of_ne hto_ne, Bool.false_eq_true, ite_false]
      rw [htox, htoy, hsym' j _, hM'_j]
      by_cases hyu : finPredAbove v y hy = u
      . have hy_eq : y = finSuccAbove v u := by rw [<- hyu, finSuccAbove_finPredAbove]
        rw [hyu, hy_eq, G.symm v (finSuccAbove v u)]
        cases hadj : G.adj (finSuccAbove v u) v <;> simp [hadj, hdiag_true, hdiag_false]
      . have hne_iso : Ne (iso.toFun u) (iso.toFun (finPredAbove v y hy)) := fun heq => hyu (by
          have h := congrArg iso.invFun heq; rwa [iso.left_inv, iso.left_inv, eq_comm] at h)
        have hy_ne_u : Ne y (finSuccAbove v u) := fun heq =>
          hyu (by subst heq; exact finPredAbove_finSuccAbove v u (finSuccAbove_ne v u))
        have hadj_H : H.adj (iso.toFun u) (iso.toFun (finPredAbove v y hy)) = G.adj v y := by
          rw [iso.map_adj]; dsimp only [delVertex]; rw [finSuccAbove_finPredAbove]
          exact htw y hy_ne_u hy
        rw [<- hadj_H]; exact decide_ne_zero_eq_adj K hrep hne_iso
  have hmap : forall x y : Fin (n + 1), H'.adj (toFun x) (toFun y) = G.adj x y := fun x y => by
    by_cases hxy : x = y
    . subst hxy; rw [H'.loopless, G.loopless]
    . by_cases hx : x = v
      . subst hx; exact hmap_v y
      . by_cases hy : y = v
        . subst hy; rw [H'.symm, G.symm]; exact hmap_v x
        . have hto_ne : Ne (toFun x) (toFun y) := fun heq => hxy (by
            have h := congrArg invFun heq; rwa [hleft, hleft] at h)
          have htox : toFun x = finSuccAbove j (iso.toFun (finPredAbove v x hx)) := by simp [toFun, hx]
          have htoy : toFun y = finSuccAbove j (iso.toFun (finPredAbove v y hy)) := by simp [toFun, hy]
          dsimp only [H']
          simp only [beq_false_of_ne hto_ne, Bool.false_eq_true, ite_false]; rw [htox, htoy, hM'_sub]
          have hne_iso : Ne (iso.toFun (finPredAbove v x hx)) (iso.toFun (finPredAbove v y hy)) :=
            fun heq => hxy (by
              have h1 := congrArg iso.invFun heq; rw [iso.left_inv, iso.left_inv] at h1
              have h2 := congrArg (finSuccAbove v) h1; rwa [finSuccAbove_finPredAbove, finSuccAbove_finPredAbove] at h2)
          have hadj_H : H.adj (iso.toFun (finPredAbove v x hx)) (iso.toFun (finPredAbove v y hy)) = G.adj x y := by
            rw [iso.map_adj]; dsimp only [delVertex]; rw [finSuccAbove_finPredAbove, finSuccAbove_finPredAbove]
          rw [<- hadj_H]; exact decide_ne_zero_eq_adj K hrep hne_iso
  exact Exists.intro H' (And.intro (Nonempty.intro (FinGraphIso.mk toFun invFun hleft hright hmap)) hrep')

/-- **Clique-Twin Extension Guard (`[DingK06-P2-1]`):** Extending `M` (representing `H ~ G - v`)
across a true (clique) twin `u` of `v` via row-column duplication yields a representation of `G`
under the explicit nonzero diagonal precondition `Ne (M (iso.toFun u) (iso.toFun u)) K.zero`. -/
theorem clique_twin_dup_represents {F : Type} (K : FieldOps F) {n : Nat}
    {G : FinGraph (n + 1)} {H : FinGraph n} (v : Fin (n + 1)) (u : Fin n)
    (htw : IsTrueTwin G (finSuccAbove v u) v) (iso : FinGraphIso (delVertex G v) H)
    {M : Mat F n n} (hrep : Represents K M H)
    {j : Fin (n + 1)} {M' : Mat F (n + 1) (n + 1)} (hsym' : IsSymmetric M')
    (hrow : rowVec M' (finSuccAbove j (iso.toFun u)) = rowVec M' j)
    (hsub : submatrix M' (finSuccAbove j) (finSuccAbove j) = M)
    (hdiag : Ne (M (iso.toFun u) (iso.toFun u)) K.zero) :
    RepresentsIso K M' G :=
  twin_extension_represents_of_diag K v u htw.2 iso hrep hsym' hrow hsub
    (fun _ => hdiag) (fun hf => by rw [htw.1] at hf; cases hf)

/-- **Independent-Twin Extension Guard:** Extending `M` (representing `H ~ G - v`) across a
false (independent) twin `u` of `v` via row-column duplication yields a representation of `G`
when `M (iso.toFun u) (iso.toFun u) = K.zero`. -/
theorem indep_twin_dup_represents {F : Type} (K : FieldOps F) {n : Nat}
    {G : FinGraph (n + 1)} {H : FinGraph n} (v : Fin (n + 1)) (u : Fin n)
    (htw : IsTwin G (finSuccAbove v u) v) (hnadj : G.adj (finSuccAbove v u) v = false)
    (iso : FinGraphIso (delVertex G v) H)
    {M : Mat F n n} (hrep : Represents K M H)
    {j : Fin (n + 1)} {M' : Mat F (n + 1) (n + 1)} (hsym' : IsSymmetric M')
    (hrow : rowVec M' (finSuccAbove j (iso.toFun u)) = rowVec M' j)
    (hsub : submatrix M' (finSuccAbove j) (finSuccAbove j) = M)
    (hdiag : M (iso.toFun u) (iso.toFun u) = K.zero) :
    RepresentsIso K M' G :=
  twin_extension_represents_of_diag K v u htw iso hrep hsym' hrow hsub
    (fun ht => by rw [hnadj] at ht; cases ht) (fun _ => hdiag)

/-- **Clique-Twin Failure Without Nonzero Diagonal (`[DingK06-P2-1]`):** If `M k k = K.zero`,
any row-`k` duplication `M'` places `K.zero` at `(j, finSuccAbove j k)` and therefore cannot
represent an adjacent pair between `j` and `finSuccAbove j k`. -/
theorem clique_twin_dup_fails_of_diag_zero {F : Type} (K : FieldOps F) {n : Nat}
    {M : Mat F n n} (k : Fin n) (hdiag : M k k = K.zero)
    {j : Fin (n + 1)} {M' : Mat F (n + 1) (n + 1)} (hsym' : IsSymmetric M')
    (hrow : rowVec M' (finSuccAbove j k) = rowVec M' j)
    (hsub : submatrix M' (finSuccAbove j) (finSuccAbove j) = M) :
    M' (finSuccAbove j k) j = K.zero := by
  have h1 := congrFun hrow (finSuccAbove j k)
  dsimp only [rowVec] at h1
  have h2 : M' (finSuccAbove j k) (finSuccAbove j k) = M k k :=
    congrFun (congrFun hsub k) k
  rw [hsym', <- h1, h2, hdiag]

/-- **Property `(dagger)` (Ding & Kotlov 2006, Section 3):**
For a `k`-critical graph `G` under `DuplicationClosed Mk` and any representation `M` of
`H ~ delVertex G v`, every twin `u` of `v` in `G` has `M (iso u) (iso u) = 0` when `u, v` are
adjacent (clique twin) and `M (iso u) (iso u) != 0` when `u, v` are non-adjacent (independent
twin). -/
theorem dagger_of_kCritical {Mk : MatClass} (hdup : DuplicationClosed Mk)
    {n : Nat} {G : FinGraph (n + 1)} (hcrit : IsKCritical Mk G) (v : Fin (n + 1))
    {e : FieldMatrix n} (he : Mk n e) {H : FinGraph n}
    (iso : FinGraphIso (delVertex G v) H) (hrep : Represents e.inst e.M H)
    (u : Fin n) (htw : IsTwin G (finSuccAbove v u) v) :
    (G.adj (finSuccAbove v u) v = true -> e.M (iso.toFun u) (iso.toFun u) = e.inst.zero) /\
    (G.adj (finSuccAbove v u) v = false -> Ne (e.M (iso.toFun u) (iso.toFun u)) e.inst.zero) := by
  let (Exists.intro j (Exists.intro M' (Exists.intro hsym' (And.intro hrow (And.intro hsub hmk'))))) :=
    hdup e (iso.toFun u) he
  constructor
  . intro hadj
    exact Classical.byContradiction fun hnz =>
      hcrit.1 (Exists.intro (FieldMatrix.mk e.F e.inst M' hsym')
        (And.intro hmk' (clique_twin_dup_represents e.inst v u (And.intro hadj htw) iso hrep
          hsym' hrow hsub hnz)))
  . intro hnadj hz
    exact hcrit.1 (Exists.intro (FieldMatrix.mk e.F e.inst M' hsym')
      (And.intro hmk' (indep_twin_dup_represents e.inst v u htw hnadj iso hrep
        hsym' hrow hsub hz)))

/-- Under `(dagger)`, vertices in `S` (mapped twins of `v` in `G`) have pairwise distinct rows in
`e.M`. -/
theorem dagger_rows_nodup {Mk : MatClass} (hdup : DuplicationClosed Mk)
    {n : Nat} {G : FinGraph (n + 1)} (hcrit : IsKCritical Mk G) (v : Fin (n + 1))
    {e : FieldMatrix n} (he : Mk n e) {H : FinGraph n}
    (iso : FinGraphIso (delVertex G v) H) (hrep : Represents e.inst e.M H)
    (S : List (Fin n)) (hS_nd : S.Nodup)
    (hS_tw : forall i, Membership.mem S i -> IsTwin G (finSuccAbove v (iso.invFun i)) v) :
    (S.map (rowVec e.M)).Nodup := by
  induction S with
  | nil => exact List.nodup_nil
  | cons i is ih =>
      rw [List.nodup_cons] at hS_nd; rw [List.map_cons, List.nodup_cons]
      refine And.intro (fun hmem => ?_) (ih hS_nd.2 (fun x hx => hS_tw x (List.mem_cons_of_mem _ hx)))
      let (Exists.intro j (And.intro hj hrow_eq)) := List.mem_map.mp hmem
      have hij : Ne i j := fun heq => hS_nd.1 (by rw [heq]; exact hj)
      have hsame : e.M i j = e.M j j := (congrFun hrow_eq j).symm
      have hu_ne : Ne (finSuccAbove v (iso.invFun j)) (finSuccAbove v (iso.invFun i)) := fun heq => hij (by
        have h := congrArg iso.toFun (finSuccAbove_inj v heq); rwa [iso.right_inv, iso.right_inv, eq_comm] at h)
      have hadj_eq : H.adj i j = G.adj (finSuccAbove v (iso.invFun j)) v := by
        have hm := iso.map_adj (iso.invFun i) (iso.invFun j); rw [iso.right_inv, iso.right_inv] at hm
        rw [hm]; dsimp only [delVertex]
        rw [(hS_tw i List.mem_cons_self) _ hu_ne (finSuccAbove_ne v _), G.symm]
      have hdag := dagger_of_kCritical hdup hcrit v he iso hrep (iso.invFun j) (hS_tw j (List.mem_cons_of_mem _ hj))
      rw [iso.right_inv] at hdag
      cases hb : G.adj (finSuccAbove v (iso.invFun j)) v
      . exact hdag.2 hb (hsame.symm.trans ((hrep.2 i j hij).mpr (hadj_eq.trans hb)))
      . exact (represents_adj_true_iff hrep hij).mpr (hadj_eq.trans hb) (hsame.trans (hdag.1 hb))


/-! ## Section 2: `Theorem 3.1` and `[DingK06-P2-1..3]` Edge Cases -/

/-- Complete graph `K_2` on 2 vertices. -/
def graphK2 : FinGraph 2 where
  adj i j := decide (Ne i j)
  symm i j := by
    by_cases hij : i = j
    . subst hij; simp
    . have hji : Ne j i := Ne.symm hij
      simp [hij, hji]
  loopless i := by simp

/-- Empty graph `\overline{K_2}` on 2 vertices. -/
def graphK2Bar : FinGraph 2 where
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

/-- Path graph `P_3` on 3 vertices (`0 - 1 - 2`). -/
def graphP3 : FinGraph 3 where
  adj i j := decide ((i.val = 0 /\ j.val = 1) \/ (i.val = 1 /\ j.val = 0) \/
    (i.val = 1 /\ j.val = 2) \/ (i.val = 2 /\ j.val = 1))
  symm := by decide
  loopless := by decide

/-- Disjoint union `K_2 \cup K_2` on 4 vertices (`0 - 1`, `2 - 3`). -/
def graphK2DisjK2 : FinGraph 4 where
  adj i j := decide ((i.val = 0 /\ j.val = 1) \/ (i.val = 1 /\ j.val = 0) \/
    (i.val = 2 /\ j.val = 3) \/ (i.val = 3 /\ j.val = 2))
  symm := by decide
  loopless := by decide

private theorem inSpan_nil_eq_zero {F : Type} (K : FieldOps F) {m : Nat} {v : Fin m -> F}
    (h : InSpan K [] v) : v = vecZero K m := by
  cases h; rfl

/-- A `3`-vertex path `P_3` cannot be represented by a symmetric matrix of rank `<= 1`
over any field. -/
theorem not_minRankLe_one_graphP3 {F : Type} (K : FieldOps F) :
    Not (MinRankLe K graphP3 1) := by
  intro (Exists.intro M (And.intro hrk hrep))
  have h01 : Ne (M 0 1) K.zero :=
    (represents_adj_true_iff hrep (by decide)).mpr (by decide)
  have h12 : Ne (M 1 2) K.zero :=
    (represents_adj_true_iff hrep (by decide)).mpr (by decide)
  have h02 : M 0 2 = K.zero :=
    (hrep.2 0 2 (by decide)).mpr (by decide)
  have hli1 : LinIndep K [colVec M 1] := by
    refine LinIndep.cons (colVec M 1) [] (fun hsp => ?_) LinIndep.nil
    have h0 := congrFun (inSpan_nil_eq_zero K hsp) 0
    dsimp only [vecZero, colVec] at h0
    exact h01 h0
  have hli2 : LinIndep K [colVec M 2, colVec M 1] := by
    refine LinIndep.cons (colVec M 2) [colVec M 1] (fun hsp => ?_) hli1
    let (Exists.intro a (Exists.intro r (And.intro hr heq))) :=
      (inSpan_cons_iff K (colVec M 1) [] (colVec M 2)).mp hsp
    cases hr
    have hi0 := congrFun heq 0
    dsimp only [vecAdd, vecScale, vecZero, colVec] at hi0
    rw [h02, K.add_zero] at hi0
    have ha0 : a = K.zero := by
      cases (K.mul_eq_zero_iff a (M 0 1)).mp hi0.symm with
      | inl ha => exact ha
      | inr hm => exact False.elim (h01 hm)
    have hi1 := congrFun heq 1
    dsimp only [vecAdd, vecScale, vecZero, colVec] at hi1
    rw [ha0, K.zero_mul, K.zero_add] at hi1; exact h12 hi1
  have hle2 : 2 <= matRank K M := by
    have h := linIndep_cols_length_le_matRank K M [2, 1] (by simpa using hli2)
    simpa using h
  omega

/-- `graphP3` does not belong to `InGraphClass Mk` when every matrix in `Mk` has rank `<= 1`. -/
theorem not_inGraphClass_graphP3_of_rank_le_1 {Mk : MatClass}
    (hrk : forall n e, Mk n e -> matRank e.inst e.M <= 1) :
    Not (InGraphClass Mk graphP3) := by
  intro (Exists.intro e (And.intro he (Exists.intro H (And.intro (Nonempty.intro iso) hrep))))
  have hrepP3 : Represents e.inst (submatrix e.M iso.toFun iso.toFun) graphP3 := by
    refine And.intro (fun i j => e.symm (iso.toFun i) (iso.toFun j)) (fun i j hij => ?_)
    have hne : Ne (iso.toFun i) (iso.toFun j) := fun heq => hij (by
      have h := congrArg iso.invFun heq; rw [iso.left_inv, iso.left_inv] at h; exact h)
    dsimp only [submatrix]
    rw [hrep.2 (iso.toFun i) (iso.toFun j) hne, iso.map_adj]
  have hrkP3 : matRank e.inst (submatrix e.M iso.toFun iso.toFun) <= 1 :=
    Nat.le_trans (matRank_submatrix_le e.inst e.M iso.toFun iso.toFun) (hrk 3 e he)
  exact not_minRankLe_one_graphP3 e.inst
    (Exists.intro (submatrix e.M iso.toFun iso.toFun) (And.intro hrkP3 hrepP3))

/-- Disjoint edges `K_2 \cup K_2` cannot be represented by a symmetric matrix of rank `<= 1`
over any field. -/
theorem not_minRankLe_one_graphK2DisjK2 {F : Type} (K : FieldOps F) :
    Not (MinRankLe K graphK2DisjK2 1) := by
  intro (Exists.intro M (And.intro hrk hrep))
  have h01 : Ne (M 1 0) K.zero :=
    (represents_adj_true_iff hrep (by decide)).mpr (by decide)
  have h23 : Ne (M 3 2) K.zero :=
    (represents_adj_true_iff hrep (by decide)).mpr (by decide)
  have h12 : M 1 2 = K.zero :=
    (hrep.2 1 2 (by decide)).mpr (by decide)
  have hli1 : LinIndep K [colVec M 2] := by
    refine LinIndep.cons (colVec M 2) [] (fun hsp => ?_) LinIndep.nil
    have h3 := congrFun (inSpan_nil_eq_zero K hsp) 3
    dsimp only [vecZero, colVec] at h3
    exact h23 h3
  have hli2 : LinIndep K [colVec M 0, colVec M 2] := by
    refine LinIndep.cons (colVec M 0) [colVec M 2] (fun hsp => ?_) hli1
    let (Exists.intro a (Exists.intro r (And.intro hr heq))) :=
      (inSpan_cons_iff K (colVec M 2) [] (colVec M 0)).mp hsp
    cases hr
    have hi1 := congrFun heq 1
    dsimp only [vecAdd, vecScale, vecZero, colVec] at hi1
    rw [h12, K.mul_zero, K.zero_add] at hi1; exact h01 hi1
  have hle2 : 2 <= matRank K M := by
    have h := linIndep_cols_length_le_matRank K M [0, 2] (by simpa using hli2)
    simpa using h
  omega

/-- `graphK2DisjK2` does not belong to `InGraphClass Mk` when every matrix in `Mk` has rank `<= 1`. -/
theorem not_inGraphClass_graphK2DisjK2_of_rank_le_1 {Mk : MatClass}
    (hrk : forall n e, Mk n e -> matRank e.inst e.M <= 1) :
    Not (InGraphClass Mk graphK2DisjK2) := by
  intro (Exists.intro e (And.intro he (Exists.intro H (And.intro (Nonempty.intro iso) hrep))))
  have hrepK : Represents e.inst (submatrix e.M iso.toFun iso.toFun) graphK2DisjK2 := by
    refine And.intro (fun i j => e.symm (iso.toFun i) (iso.toFun j)) (fun i j hij => ?_)
    have hne : Ne (iso.toFun i) (iso.toFun j) := fun heq => hij (by
      have h := congrArg iso.invFun heq; rw [iso.left_inv, iso.left_inv] at h; exact h)
    dsimp only [submatrix]
    rw [hrep.2 (iso.toFun i) (iso.toFun j) hne, iso.map_adj]
  have hrkK : matRank e.inst (submatrix e.M iso.toFun iso.toFun) <= 1 :=
    Nat.le_trans (matRank_submatrix_le e.inst e.M iso.toFun iso.toFun) (hrk 4 e he)
  exact not_minRankLe_one_graphK2DisjK2 e.inst
    (Exists.intro (submatrix e.M iso.toFun iso.toFun) (And.intro hrkK hrepK))

/-- Any matrix with at most `1` distinct entry has rank `<= 1`. -/
theorem matRank_le_one_of_distinctEntries_le_one {F : Type} (K : FieldOps F) {m n : Nat}
    (M : Mat F m n) (hc : (distinctEntries K M).length <= 1) :
    matRank K M <= 1 := by
  cases m with
  | zero =>
      have hspan : forall j : Fin n, InSpan K [] (colVec M j) := fun j => by
        have hz : colVec M j = vecZero K 0 := funext fun i => Fin.elim0 i; rw [hz]; exact InSpan.nil
      exact Nat.le_trans (matRank_le_spanning_length K M [] hspan) (Nat.le_succ 0)
  | succ m' =>
      cases n with
      | zero =>
          have hspan : forall j : Fin 0, InSpan K [] (colVec M j) := fun j => Fin.elim0 j
          exact Nat.le_trans (matRank_le_spanning_length K M [] hspan) (Nat.le_succ 0)
      | succ n' =>
          let i0 : Fin (m' + 1) := (Fin.mk 0 (Nat.succ_pos m'))
          let j0 : Fin (n' + 1) := (Fin.mk 0 (Nat.succ_pos n'))
          have hmem0 : Membership.mem (distinctEntries K M) (M i0 j0) :=
            mem_distinctEntries K M i0 j0
          have hconst : forall i j, M i j = M i0 j0 := fun i j => by
            have hmem : Membership.mem (distinctEntries K M) (M i j) :=
              mem_distinctEntries K M i j
            cases hd : distinctEntries K M with
            | nil => rw [hd] at hmem; cases hmem
            | cons x xs =>
                cases xs with
                | nil =>
                    rw [hd] at hmem hmem0
                    simp only [List.mem_singleton] at hmem hmem0; rw [hmem, hmem0]
                | cons _ _ =>
                    rw [hd] at hc
                    simp only [List.length_cons] at hc; omega
          have hspan : forall j : Fin (n' + 1), InSpan K [colVec M j0] (colVec M j) := fun j => by
            have hcol : colVec M j = colVec M j0 := funext fun i => (hconst i j).trans (hconst i j0).symm
            rw [hcol]; exact inSpan_of_mem K List.mem_cons_self
          have hle := matRank_le_spanning_length K M [colVec M j0] hspan
          simpa using hle

/-- If `matRank K M >= 2`, then `M` contains at least `2` distinct entries. -/
theorem two_le_distinctEntries_of_two_le_matRank {F : Type} (K : FieldOps F) {m n : Nat}
    (M : Mat F m n) (hrk : 2 <= matRank K M) :
    2 <= (distinctEntries K M).length :=
  Classical.byContradiction fun hlt => by
    have hle1 : (distinctEntries K M).length <= 1 := by omega
    have hrk1 := matRank_le_one_of_distinctEntries_le_one K M hle1; omega

private theorem hasInduced_of_three {n : Nat} {G : FinGraph n} (a b c : Fin n)
    (hab : Ne a b) (hac : Ne a c) (hbc : Ne b c)
    (hab_adj : G.adj a b = true) (hbc_adj : G.adj b c = true) (hac_adj : G.adj a c = false) :
    HasInducedSubgraph G graphP3 := by
  let f : Fin 3 -> Fin n := fun i => if i.val = 0 then a else if i.val = 1 then b else c
  have hinj : forall i j : Fin 3, f i = f j -> i = j := fun i j hij => by
    apply Fin.ext; dsimp only [f] at hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
    by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1 <;>
      simp [hi0, hj0, hi1, hj1] at hij <;>
      first | omega | exact False.elim (hab hij) | exact False.elim (hab hij.symm) |
        exact False.elim (hac hij) | exact False.elim (hac hij.symm) |
        exact False.elim (hbc hij) | exact False.elim (hbc hij.symm)
  have hmap : forall i j : Fin 3, graphP3.adj i j = G.adj (f i) (f j) := fun i j => by
    dsimp only [f, graphP3]
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
    by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1 <;>
      simp [hi0, hj0, hi1, hj1, G.loopless, G.symm, hab_adj, hbc_adj, hac_adj] <;> omega
  exact Exists.intro f (And.intro hinj hmap)

private theorem hasInduced_of_four {n : Nat} {G : FinGraph n} (a b c d : Fin n)
    (hab : Ne a b) (hac : Ne a c) (had : Ne a d) (hbc : Ne b c) (hbd : Ne b d) (hcd : Ne c d)
    (hab_adj : G.adj a b = true) (hcd_adj : G.adj c d = true)
    (hac_adj : G.adj a c = false) (had_adj : G.adj a d = false)
    (hbc_adj : G.adj b c = false) (hbd_adj : G.adj b d = false) :
    HasInducedSubgraph G graphK2DisjK2 := by
  let f : Fin 4 -> Fin n := fun i =>
    if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  have hinj : forall i j : Fin 4, f i = f j -> i = j := fun i j hij => by
    apply Fin.ext; dsimp only [f] at hij
    cases i with | mk iv _ => cases j with | mk jv _ =>
    dsimp only at hij |-
    match iv, jv with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 => exact absurd hij hab | 0, 2 => exact absurd hij hac | 0, 3 => exact absurd hij had
    | 1, 0 => exact absurd hij.symm hab | 1, 2 => exact absurd hij hbc | 1, 3 => exact absurd hij hbd
    | 2, 0 => exact absurd hij.symm hac | 2, 1 => exact absurd hij.symm hbc | 2, 3 => exact absurd hij hcd
    | 3, 0 => exact absurd hij.symm had | 3, 1 => exact absurd hij.symm hbd | 3, 2 => exact absurd hij.symm hcd
    | _ + 4, _ | _, _ + 4 => omega
  have hmap : forall i j : Fin 4, graphK2DisjK2.adj i j = G.adj (f i) (f j) := fun i j => by
    cases i with | mk iv _ => cases j with | mk jv _ =>
    dsimp only [f, graphK2DisjK2]
    match iv, jv with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp [G.loopless]
    | 0, 1 => simp [hab_adj] | 0, 2 => simp [hac_adj] | 0, 3 => simp [had_adj]
    | 1, 0 => simp [G.symm, hab_adj] | 1, 2 => simp [hbc_adj] | 1, 3 => simp [hbd_adj]
    | 2, 0 => simp [G.symm, hac_adj] | 2, 1 => simp [G.symm, hbc_adj] | 2, 3 => simp [hcd_adj]
    | 3, 0 => simp [G.symm, had_adj] | 3, 1 => simp [G.symm, hbd_adj] | 3, 2 => simp [G.symm, hcd_adj]
    | _ + 4, _ | _, _ + 4 => omega
  exact Exists.intro f (And.intro hinj hmap)

/-- In any `{P_3, K_2 \cup K_2}`-free graph `G`, all non-isolated vertices form a clique. -/
theorem nonIsolated_clique_of_no_P3_K2DisjK2 {n : Nat} (G : FinGraph n)
    (hnoP3 : Not (HasInducedSubgraph G graphP3))
    (hno2K2 : Not (HasInducedSubgraph G graphK2DisjK2))
    {u v : Fin n} (huv : Ne u v)
    (hu : exists u' : Fin n, G.adj u u' = true) (hv : exists v' : Fin n, G.adj v v' = true) :
    G.adj u v = true := by
  cases huv_adj : G.adj u v with
  | true => rfl
  | false =>
      exfalso; let (Exists.intro u' hu') := hu; let (Exists.intro v' hv') := hv
      have hu'_u : Ne u' u := fun e => by rw [e, G.loopless] at hu'; cases hu'
      have hv'_v : Ne v' v := fun e => by rw [e, G.loopless] at hv'; cases hv'
      have hu'_v : Ne u' v := fun e => by rw [e, huv_adj] at hu'; cases hu'
      have hv'_u : Ne v' u := fun e => by rw [e, G.symm v u, huv_adj] at hv'; cases hv'
      by_cases huv' : u' = v'
      . subst huv'
        exact hnoP3 (hasInduced_of_three u u' v (Ne.symm hu'_u) huv hu'_v hu' (by rw [G.symm]; exact hv') huv_adj)
      . cases huv'_adj : G.adj u v' with
        | true => exact hnoP3 (hasInduced_of_three u v' v (Ne.symm hv'_u) huv hv'_v
            huv'_adj (by rw [G.symm]; exact hv') huv_adj)
        | false =>
            cases hu'v_adj : G.adj u' v with
            | true => exact hnoP3 (hasInduced_of_three u u' v (Ne.symm hu'_u) huv hu'_v hu' hu'v_adj huv_adj)
            | false =>
                cases hu'v'_adj : G.adj u' v' with
                | true => exact hnoP3 (hasInduced_of_three u u' v' (Ne.symm hu'_u) (Ne.symm hv'_u)
                    huv' hu' hu'v'_adj huv'_adj)
                | false => exact hno2K2 (hasInduced_of_four u u' v v' (Ne.symm hu'_u) huv (Ne.symm hv'_u)
                    hu'_v huv' (Ne.symm hv'_v) hu' hv' huv_adj huv'_adj hu'v_adj hu'v'_adj)

/-- A `{P_3, K_2 \cup K_2}`-free graph on `>= 5` vertices has a twin class of size `>= 3`. -/
theorem exists_twinClass_ge_three_of_no_P3_K2DisjK2 {n : Nat} (G : FinGraph n) (hn : 5 <= n)
    (hnoP3 : Not (HasInducedSubgraph G graphP3))
    (hno2K2 : Not (HasInducedSubgraph G graphK2DisjK2)) :
    3 <= maxTwinClassSize G := by
  let isNonIso : Fin n -> Bool := fun u => (List.finRange n).any (fun w => G.adj u w)
  let nonIso := (List.finRange n).filter isNonIso
  let isoV := (List.finRange n).filter (fun u => !(isNonIso u))
  have hpart : nonIso.length + isoV.length = n := by
    simpa [nonIso, isoV, List.length_finRange] using
      list_filter_complement_len isNonIso (List.finRange n)
  have hiso_spec : forall u, Membership.mem isoV u -> forall w, G.adj u w = false := fun u hu w => by
    cases hadj : G.adj u w with
    | false => rfl
    | true =>
        have ha : isNonIso u = true := List.any_eq_true.mpr (Exists.intro w (And.intro (List.mem_finRange w) hadj))
        have h2 := (List.mem_filter.mp hu).2; rw [ha] at h2; cases h2
  have hnon_spec : forall u, Membership.mem nonIso u -> exists u', G.adj u u' = true := fun u hu => by
    let (Exists.intro w (And.intro _ hw)) := List.any_eq_true.mp (List.mem_filter.mp hu).2
    exact Exists.intro w hw
  by_cases hnon3 : 3 <= nonIso.length
  . cases hnl : nonIso with
    | nil => rw [hnl] at hnon3; simp at hnon3
    | cons u0 _ =>
        have hu0 : Membership.mem nonIso u0 := by rw [hnl]; exact List.mem_cons_self
        have hsub : forall x, Membership.mem nonIso x -> Membership.mem (twinClassList G u0) x :=
          fun x hx => (mem_twinClassList G u0 x).mpr fun w hwu0 hwx => by
            by_cases hwnon : isNonIso w = true
            . have hw_in : Membership.mem nonIso w := List.mem_filter.mpr (And.intro (List.mem_finRange w) hwnon)
              rw [nonIsolated_clique_of_no_P3_K2DisjK2 G hnoP3 hno2K2 (Ne.symm hwu0)
                  (hnon_spec u0 hu0) (hnon_spec w hw_in),
                nonIsolated_clique_of_no_P3_K2DisjK2 G hnoP3 hno2K2 (Ne.symm hwx)
                  (hnon_spec x hx) (hnon_spec w hw_in)]
            . have hw_iso : Membership.mem isoV w := List.mem_filter.mpr (And.intro (List.mem_finRange w) (by
                cases hb : isNonIso w
                . rfl
                . exact False.elim (hwnon hb)))
              rw [G.symm u0 w, G.symm x w, hiso_spec w hw_iso u0, hiso_spec w hw_iso x]
        have hle := length_le_of_nodup_subset (nodup_filter _ (List.nodup_finRange n)) hsub
        exact Nat.le_trans hnon3 (Nat.le_trans hle (twinClassList_length_le_maxTwinClassSize G u0))
  . have hiso3 : 3 <= isoV.length := by omega
    cases hil : isoV with
    | nil => rw [hil] at hiso3; simp at hiso3
    | cons u0 _ =>
        have hu0 : Membership.mem isoV u0 := by rw [hil]; exact List.mem_cons_self
        have hsub : forall x, Membership.mem isoV x -> Membership.mem (twinClassList G u0) x :=
          fun x hx => (mem_twinClassList G u0 x).mpr fun w _ _ => by
            rw [hiso_spec u0 hu0 w, hiso_spec x hx w]
        have hle := length_le_of_nodup_subset (nodup_filter _ (List.nodup_finRange n)) hsub
        exact Nat.le_trans hiso3 (Nat.le_trans hle (twinClassList_length_le_maxTwinClassSize G u0))

private theorem exists_third_vertex {n : Nat} (hn : 3 <= n) (x y : Fin n) :
    exists w : Fin n, Ne w x /\ Ne w y := by
  by_cases hx0 : x.val = 0
  . by_cases hy1 : y.val = 1
    . exact Exists.intro (Fin.mk 2 (by omega))
        (And.intro (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
    . exact Exists.intro (Fin.mk 1 (by omega))
        (And.intro (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          (fun h => hy1 (congrArg Fin.val h).symm))
  . by_cases hy0 : y.val = 0
    . by_cases hx1 : x.val = 1
      . exact Exists.intro (Fin.mk 2 (by omega))
          (And.intro (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
      . exact Exists.intro (Fin.mk 1 (by omega))
          (And.intro (fun h => hx1 (congrArg Fin.val h).symm)
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
    . exact Exists.intro (Fin.mk 0 (by omega))
        (And.intro (fun h => hx0 (congrArg Fin.val h).symm)
          (fun h => hy0 (congrArg Fin.val h).symm))

/-- **`Theorem 3.1` (`k = 0` Case):** Under `DuplicationClosed Mk` and rank `<= 0`, every
`0`-critical graph has at most `2` vertices. -/
theorem thm3_1_k_eq_0 {Mk : MatClass} (hdup : DuplicationClosed Mk)
    (hrk : forall n e, Mk n e -> matRank e.inst e.M <= 0)
    {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) : n <= 2 := Classical.byContradiction fun hlt => by
  have h3 : 3 <= n := Nat.lt_of_not_le hlt
  cases n with
  | zero => omega
  | succ n' =>
      have hn'2 : 2 <= n' := by omega
      have hM0_of : forall (e : FieldMatrix n'), Mk n' e -> forall a b : Fin n', e.M a b = e.inst.zero :=
        fun e he a b => Classical.byContradiction fun hne => by
          have hrk0 := hrk n' _ he
          have hli : LinIndep e.inst [colVec e.M b] := LinIndep.cons _ [] (fun hsp => by
            have ha := congrFun (inSpan_nil_eq_zero e.inst hsp) a
            dsimp only [vecZero, colVec] at ha; exact hne ha) LinIndep.nil
          have hle := linIndep_cols_length_le_matRank e.inst e.M [b] (by simpa using hli)
          simp only [List.length_singleton] at hle; omega
      have hadj_false : forall x y : Fin (n' + 1), G.adj x y = false := fun x y => by
        by_cases hxy : x = y
        . subst hxy; exact G.loopless x
        . let (Exists.intro w (And.intro hwx hwy)) := exists_third_vertex h3 x y
          let (Exists.intro e (And.intro he (Exists.intro H (And.intro (Nonempty.intro iso) hrep)))) :=
            isKCritical_delVertex_in hcrit w
          let x0 := finPredAbove w x (Ne.symm hwx)
          let y0 := finPredAbove w y (Ne.symm hwy)
          have hxy0 : Ne x0 y0 := fun heq => hxy (by
            have h := congrArg (finSuccAbove w) heq; rwa [finSuccAbove_finPredAbove, finSuccAbove_finPredAbove] at h)
          have hiso_ne : Ne (iso.toFun x0) (iso.toFun y0) := fun heq => hxy0 (by
            have h := congrArg iso.invFun heq; rwa [iso.left_inv, iso.left_inv] at h)
          have hH := (hrep.2 (iso.toFun x0) (iso.toFun y0) hiso_ne).mp (hM0_of e he _ _)
          rw [iso.map_adj] at hH; dsimp only [delVertex] at hH
          rwa [finSuccAbove_finPredAbove, finSuccAbove_finPredAbove] at hH
      let v0 : Fin (n' + 1) := Fin.mk 0 (Nat.succ_pos n')
      let u0 : Fin n' := Fin.mk 0 (by omega)
      let (Exists.intro e (And.intro he (Exists.intro H (And.intro (Nonempty.intro iso) hrep)))) :=
        isKCritical_delVertex_in hcrit v0
      let (Exists.intro j (Exists.intro M' (Exists.intro hsym' (And.intro hrow (And.intro hsub hmk'))))) :=
        hdup e (iso.toFun u0) he
      have htw : IsTwin G (finSuccAbove v0 u0) v0 := fun z _ _ => by rw [hadj_false _ z, hadj_false _ z]
      exact hcrit.1 (Exists.intro (FieldMatrix.mk e.F e.inst M' hsym') (And.intro hmk'
        (indep_twin_dup_represents e.inst v0 u0 htw (hadj_false _ _) iso hrep
          hsym' hrow hsub (hM0_of e he _ _))))

/-- **`Theorem 3.1` (`c = 0` Case):** Under `EntryBound 0 Mk`, every `k`-critical graph has
at most `1` vertex (indeed `0` or `1`). -/
theorem thm3_1_c_eq_0 {Mk : MatClass} (hc : EntryBound 0 Mk)
    {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) : n <= 1 := by
  exact Classical.byContradiction fun hlt => by
    have h2 : 2 <= n := Nat.lt_of_not_le hlt
    cases n with
    | zero => omega
    | succ n' =>
        let v0 : Fin (n' + 1) := (Fin.mk 0 (Nat.succ_pos n'))
        let (Exists.intro e (And.intro he _)) := isKCritical_delVertex_in hcrit v0
        have hc0 := hc n' e he
        cases n' with
        | zero => omega
        | succ n'' =>
            have hmem := mem_distinctEntries e.inst e.M (Fin.mk 0 (Nat.succ_pos n''))
              (Fin.mk 0 (Nat.succ_pos n''))
            cases hd : distinctEntries e.inst e.M with
            | nil => rw [hd] at hmem; cases hmem
            | cons _ _ => rw [hd] at hc0; simp at hc0

/-- **`Theorem 3.1` (`c = 1` Non-Mixed Guard `[DingK06-P2-3]`):**
Under `EntryBound 1 Mk`, `DuplicationClosed Mk`, and the non-mixed guard
`Not (InGraphClass Mk graphK2 /\ InGraphClass Mk graphK2Bar)`, every critical graph has
order `n <= 2` (`4 * n <= 8 <= 9 = (1^k + 2)^2`). Without the non-mixed guard, `P_3` (`n = 3`)
is a counterexample. -/
theorem thm3_1_c_eq_1_nonmix {Mk : MatClass} (hc : EntryBound 1 Mk) (hdup : DuplicationClosed Mk)
    (hnonmix : Not (InGraphClass Mk graphK2 /\ InGraphClass Mk graphK2Bar))
    {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) : n <= 2 := Classical.byContradiction fun hlt => by
  have h3 : 3 <= n := Nat.lt_of_not_le hlt
  cases n with
  | zero => omega
  | succ n' =>
      have hn'2 : 2 <= n' := by omega
      have hiso2 : forall (a b : Fin (n' + 1)), Ne a b ->
          (G.adj a b = true -> InGraphClass Mk graphK2) /\
          (G.adj a b = false -> InGraphClass Mk graphK2Bar) := fun a b hab => by
        have hsub : forall (H2 : FinGraph 2),
            (forall i j : Fin 2, i != j -> H2.adj i j = G.adj a b) -> HasProperInducedSubgraph G H2 := fun H2 hH2 => by
          refine And.intro (by omega) (Exists.intro (fun i => if i.val = 0 then a else b) (And.intro ?_ ?_))
          . intro i j hij
            cases i with | mk iv hi => cases j with | mk jv hj =>
            apply Fin.ext; dsimp only at hij
            match iv, jv with
            | 0, 0 | 1, 1 => rfl
            | 0, 1 => exact False.elim (hab hij)
            | 1, 0 => exact False.elim (hab hij.symm)
            | _ + 2, _ | _, _ + 2 => omega
          . intro i j
            cases i with | mk iv hi => cases j with | mk jv hj =>
            dsimp only
            match iv, jv with
            | 0, 0 | 1, 1 => simp [H2.loopless, G.loopless]
            | 0, 1 => exact hH2 0 1 (by decide)
            | 1, 0 => rw [G.symm]; exact hH2 1 0 (by decide)
            | _ + 2, _ | _, _ + 2 => omega
        refine And.intro (fun hadj => hcrit.2 2 graphK2 (hsub graphK2 (fun i j hij => by
          simp [graphK2, bne_iff_ne.mp hij, hadj])))
          (fun hnadj => hcrit.2 2 graphK2Bar (hsub graphK2Bar (fun _ _ _ => hnadj.symm)))
      have hconst_adj : exists b0 : Bool, forall x y : Fin (n' + 1), Ne x y -> G.adj x y = b0 := by
        let a0 : Fin (n' + 1) := Fin.mk 0 (Nat.succ_pos n')
        let a1 : Fin (n' + 1) := Fin.mk 1 (by omega)
        refine Exists.intro (G.adj a0 a1) (fun x y hxy => Classical.byContradiction fun hmatch => ?_)
        have h01_ne : Ne a0 a1 := fun h => by have := congrArg Fin.val h; cases this
        cases hb : G.adj a0 a1 <;> cases hxyb : G.adj x y
        . rw [hb, hxyb] at hmatch; exact hmatch rfl
        . exact hnonmix (And.intro ((hiso2 x y hxy).1 hxyb) ((hiso2 a0 a1 h01_ne).2 hb))
        . exact hnonmix (And.intro ((hiso2 a0 a1 h01_ne).1 hb) ((hiso2 x y hxy).2 hxyb))
        . rw [hb, hxyb] at hmatch; exact hmatch rfl
      let (Exists.intro b0 hb0) := hconst_adj
      let v0 : Fin (n' + 1) := Fin.mk 0 (Nat.succ_pos n')
      let u0 : Fin n' := Fin.mk 0 (by omega)
      let u1 : Fin n' := Fin.mk 1 (by omega)
      have hu01 : Ne u0 u1 := fun h => by have := congrArg Fin.val h; cases this
      let (Exists.intro e (And.intro he (Exists.intro H (And.intro (Nonempty.intro iso) hrep)))) :=
        isKCritical_delVertex_in hcrit v0
      have he_const : forall p q : Fin n', e.M p q = e.M (iso.toFun u0) (iso.toFun u1) := fun p q => by
        have hc1 := hc n' e he; have hpq := mem_distinctEntries e.inst e.M p q
        have h01 := mem_distinctEntries e.inst e.M (iso.toFun u0) (iso.toFun u1)
        cases hd : distinctEntries e.inst e.M with
        | nil => rw [hd] at hpq; cases hpq
        | cons x xs =>
            cases xs with
            | nil => rw [hd] at hpq h01; simp only [List.mem_singleton] at hpq h01; rw [hpq, h01]
            | cons _ _ => rw [hd] at hc1; simp only [List.length_cons] at hc1; omega
      have hiso_ne : Ne (iso.toFun u0) (iso.toFun u1) := fun heq => hu01 (by
        have h := congrArg iso.invFun heq; rwa [iso.left_inv, iso.left_inv] at h)
      have hH01 : H.adj (iso.toFun u0) (iso.toFun u1) = b0 := by
        rw [iso.map_adj]; dsimp only [delVertex]; exact hb0 _ _ (fun heq => hu01 (finSuccAbove_inj v0 heq))
      have htw : IsTwin G (finSuccAbove v0 u0) v0 := fun z hzu hzv => by
        rw [hb0 _ z (Ne.symm hzu), hb0 _ z (Ne.symm hzv)]
      let (Exists.intro j (Exists.intro M' (Exists.intro hsym' (And.intro hrow (And.intro hsub hmk'))))) :=
        hdup e (iso.toFun u0) he
      cases hb0_eq : b0
      . rw [hb0_eq] at hH01
        have hdiag0 : e.M (iso.toFun u0) (iso.toFun u0) = e.inst.zero := by
          rw [he_const (iso.toFun u0) (iso.toFun u0)]; exact (hrep.2 (iso.toFun u0) (iso.toFun u1) hiso_ne).mpr hH01
        exact hcrit.1 (Exists.intro (FieldMatrix.mk e.F e.inst M' hsym') (And.intro hmk'
          (indep_twin_dup_represents e.inst v0 u0 htw ((hb0 _ _ (finSuccAbove_ne v0 u0)).trans hb0_eq)
            iso hrep hsym' hrow hsub hdiag0)))
      . rw [hb0_eq] at hH01
        have hdiag_nz : Ne (e.M (iso.toFun u0) (iso.toFun u0)) e.inst.zero := by
          rw [he_const (iso.toFun u0) (iso.toFun u0)]; exact (represents_adj_true_iff hrep hiso_ne).mpr hH01
        exact hcrit.1 (Exists.intro (FieldMatrix.mk e.F e.inst M' hsym') (And.intro hmk'
          (clique_twin_dup_represents e.inst v0 u0
            (And.intro ((hb0 _ _ (finSuccAbove_ne v0 u0)).trans hb0_eq) htw)
            iso hrep hsym' hrow hsub hdiag_nz)))

private def dedupRows {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    List (Fin m) -> List (Fin m)
  | [] => []
  | i :: is =>
      letI := decEqVec K (m := n)
      let rest := dedupRows K M is
      if Membership.mem (rest.map (rowVec M)) (rowVec M i) then rest else i :: rest

private theorem dedupRows_nodup {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    forall is : List (Fin m), ((dedupRows K M is).map (rowVec M)).Nodup
  | [] => List.nodup_nil
  | i :: is => by
      letI := decEqVec K (m := n)
      dsimp only [dedupRows]
      by_cases hmem : Membership.mem ((dedupRows K M is).map (rowVec M)) (rowVec M i)
      . have hif : (if Membership.mem ((dedupRows K M is).map (rowVec M)) (rowVec M i)
            then dedupRows K M is else i :: dedupRows K M is) = dedupRows K M is := by simp [hmem]
        rw [hif]; exact dedupRows_nodup K M is
      . have hif : (if Membership.mem ((dedupRows K M is).map (rowVec M)) (rowVec M i)
            then dedupRows K M is else i :: dedupRows K M is) =
            i :: dedupRows K M is := by simp [hmem]
        rw [hif, List.map_cons, List.nodup_cons]; exact And.intro hmem (dedupRows_nodup K M is)

private theorem dedupRows_cover {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    forall (is : List (Fin m)) (v : Fin m), Membership.mem is v ->
      exists r, Membership.mem (dedupRows K M is) r /\ rowVec M v = rowVec M r
  | [], _, hv => False.elim (List.not_mem_nil hv)
  | i :: is, v, hv => by
      letI := decEqVec K (m := n)
      dsimp only [dedupRows]
      rcases List.mem_cons.mp hv with rfl | hv'
      . by_cases hmem : Membership.mem ((dedupRows K M is).map (rowVec M)) (rowVec M v)
        . simp only [eq_true hmem, ite_true]
          let (Exists.intro r (And.intro hr heq)) := List.mem_map.mp hmem
          exact Exists.intro r (And.intro hr heq.symm)
        . simp only [eq_false hmem, ite_false]
          exact Exists.intro v (And.intro List.mem_cons_self rfl)
      . let (Exists.intro r (And.intro hr heq)) := dedupRows_cover K M is v hv'
        by_cases hmem : Membership.mem ((dedupRows K M is).map (rowVec M)) (rowVec M i)
        . simp only [eq_true hmem, ite_true]; exact Exists.intro r (And.intro hr heq)
        . simp only [eq_false hmem, ite_false]; exact Exists.intro r (And.intro (List.mem_cons_of_mem _ hr) heq)

private theorem dedupRows_subset {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    forall is : List (Fin m), forall r, Membership.mem (dedupRows K M is) r -> Membership.mem is r
  | [], _, hr => False.elim (List.not_mem_nil hr)
  | i :: is, r, hr => by
      letI := decEqVec K (m := n)
      dsimp only [dedupRows] at hr
      by_cases hmem : Membership.mem ((dedupRows K M is).map (rowVec M)) (rowVec M i)
      . simp only [eq_true hmem, ite_true] at hr
        exact List.mem_cons_of_mem _ (dedupRows_subset K M is r hr)
      . simp only [eq_false hmem, ite_false] at hr
        rcases List.mem_cons.mp hr with rfl | hr'
        . exact List.mem_cons_self
        . exact List.mem_cons_of_mem _ (dedupRows_subset K M is r hr')

private def rowBucket {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (xs : List (Fin m)) (r : Fin m) : List (Fin m) :=
  letI := decEqVec K (m := n)
  xs.filter (fun x => rowVec M x == rowVec M r)

private theorem mem_rowBucket {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (xs : List (Fin m)) (r x : Fin m) :
    Membership.mem (rowBucket K M xs r) x <-> Membership.mem xs x /\ rowVec M x = rowVec M r := by
  letI := decEqVec K (m := n)
  dsimp only [rowBucket]
  rw [List.mem_filter, beq_iff_eq]

private theorem list_filter_sub_len' {alpha_T : Type} (p q : alpha_T -> Bool) :
    forall xs : List alpha_T, ((xs.filter p).filter q).length <= (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := list_filter_sub_len' p q xs; rw [List.filter_cons, List.filter_cons]
      cases hp : p x with
      | true =>
          simp only [ite_true, List.filter_cons]
          cases hq : q x with
          | true => simp only [ite_true, List.length_cons]; exact Nat.succ_le_succ ih
          | false => simp only [Bool.false_eq_true, ite_false]; exact ih
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases hq : q x with
          | true => simp only [ite_true, List.length_cons]; exact Nat.le_trans ih (Nat.le_succ _)
          | false => simp only [Bool.false_eq_true, ite_false]; exact ih

private theorem length_le_sum_rowBuckets {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    forall (rs xs : List (Fin m)),
      (forall x, Membership.mem xs x -> exists r, Membership.mem rs r /\ rowVec M x = rowVec M r) ->
      xs.length <= (rs.map (fun r => (rowBucket K M xs r).length)).sum
  | [], xs, h => by
      cases xs with
      | nil => simp
      | cons x _ =>
          let (Exists.intro _ (And.intro hr _)) := h x List.mem_cons_self
          cases hr
  | r :: rs, xs, h => by
      letI := decEqVec K (m := n)
      simp only [List.map_cons, List.sum_cons]
      let p : Fin m -> Bool := fun x => rowVec M x == rowVec M r
      let rest := xs.filter (fun x => !(p x))
      have hpart : xs.length = (xs.filter p).length + rest.length := list_filter_part_len p xs
      have hrest : forall x, Membership.mem rest x ->
          exists r', Membership.mem rs r' /\ rowVec M x = rowVec M r' := by
        intro x hx
        have hxf := List.mem_filter.mp hx
        let (Exists.intro r' (And.intro hr' hreq)) := h x hxf.1
        rcases List.mem_cons.mp hr' with rfl | hr''
        . exfalso
          have hpt : p x = true := by dsimp only [p]; exact beq_iff_eq.mpr hreq
          have h2 := hxf.2; rw [hpt] at h2
          cases h2
        . exact Exists.intro r' (And.intro hr'' hreq)
      have ih := length_le_sum_rowBuckets K M rs rest hrest
      have hle_sum : (rs.map (fun r' => (rowBucket K M rest r').length)).sum <=
          (rs.map (fun r' => (rowBucket K M xs r').length)).sum := by
        clear ih hrest hpart h
        induction rs with
        | nil => simp
        | cons b bs ihb =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := list_filter_sub_len' (fun x => !(p x)) (fun x => rowVec M x == rowVec M b) xs
            exact Nat.add_le_add h1 ihb
      have hmatch : (xs.filter p).length = (rowBucket K M xs r).length := rfl; omega

private theorem sum_map_le_mul_bound {alpha_T : Type} (f : alpha_T -> Nat) (B : Nat) :
    forall rs : List alpha_T, (forall r, Membership.mem rs r -> f r <= B) ->
      (rs.map f).sum <= rs.length * B
  | [], _ => by simp
  | r :: rs, hf => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hf r List.mem_cons_self
      have h2 := sum_map_le_mul_bound f B rs (fun x hx => hf x (List.mem_cons_of_mem _ hx)); omega

private theorem rowVec_eq_imp_twin {F : Type} (K : FieldOps F) {n : Nat} {M : Mat F n n}
    {H : FinGraph n} (hrep : Represents K M H) {i j : Fin n} (hrow : rowVec M i = rowVec M j) :
    IsTwin H i j := by
  intro w hwi hwj
  have h1 := (hrep.2 i w (Ne.symm hwi))
  have h2 := (hrep.2 j w (Ne.symm hwj))
  have hm : M i w = M j w := congrFun hrow w
  rw [hm] at h1
  cases hiw : H.adj i w <;> cases hjw : H.adj j w
  . rfl
  . have hz : M j w = K.zero := h1.mpr hiw
    have hf := h2.mp hz; rw [hjw] at hf; cases hf
  . have hz : M j w = K.zero := h2.mpr hjw
    have hf := h1.mp hz; rw [hiw] at hf; cases hf
  . rfl

private theorem iso_isTwin {n1 n2 : Nat} {G1 : FinGraph n1} {G2 : FinGraph n2}
    (iso : FinGraphIso G1 G2) {u v : Fin n1} :
    IsTwin G1 u v <-> IsTwin G2 (iso.toFun u) (iso.toFun v) := by
  constructor
  . intro htw w hwu hwv
    have h1 : Ne (iso.invFun w) u := fun heq => hwu (by rw [<- heq, iso.right_inv])
    have h2 : Ne (iso.invFun w) v := fun heq => hwv (by rw [<- heq, iso.right_inv])
    have hadj := htw (iso.invFun w) h1 h2
    rw [<- iso.map_adj u (iso.invFun w), <- iso.map_adj v (iso.invFun w), iso.right_inv] at hadj
    exact hadj
  . intro htw w hwu hwv
    have h1 : Ne (iso.toFun w) (iso.toFun u) := fun heq => hwu (by
      have h := congrArg iso.invFun heq; rw [iso.left_inv, iso.left_inv] at h; exact h)
    have h2 : Ne (iso.toFun w) (iso.toFun v) := fun heq => hwv (by
      have h := congrArg iso.invFun heq; rw [iso.left_inv, iso.left_inv] at h; exact h)
    rw [<- iso.map_adj u w, <- iso.map_adj v w]; exact htw (iso.toFun w) h1 h2

/-- **`Theorem 3.1` (`k = 1, c >= 2` Case):** Every `1`-critical graph under
`DuplicationClosed Mk` and `matRank <= 1` has at most `4` vertices (`4 * n <= 16 <= (c + 2)^2`). -/
theorem thm3_1_k_eq_1_c_ge_2 {Mk : MatClass} (hdup : DuplicationClosed Mk)
    (hrk : forall n e, Mk n e -> matRank e.inst e.M <= 1)
    {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) : n <= 4 := Classical.byContradiction fun hlt => by
  have h5 : 5 <= n := Nat.lt_of_not_le hlt
  have hnoP3 : Not (HasInducedSubgraph G graphP3) := fun hind =>
    not_inGraphClass_graphP3_of_rank_le_1 hrk (hcrit.2 3 graphP3 (And.intro (by omega) hind))
  have hno2K2 : Not (HasInducedSubgraph G graphK2DisjK2) := fun hind =>
    not_inGraphClass_graphK2DisjK2_of_rank_le_1 hrk (hcrit.2 4 graphK2DisjK2 (And.intro (by omega) hind))
  have htw3 := exists_twinClass_ge_three_of_no_P3_K2DisjK2 G h5 hnoP3 hno2K2
  cases n with
  | zero => omega
  | succ n' =>
        let (Exists.intro v hv) := exists_maxTwinClass G
        let (Exists.intro v1 (Exists.intro v2 (And.intro hv1_ne (And.intro hv2_ne
          (And.intro hv12 (And.intro hv1_in hv2_in)))))) :=
          exists_two_other_of_nodup v (nodup_twinClassList G v)
            (by rw [hv]; exact htw3 : 3 <= (twinClassList G v).length)
        have htw1 : IsTwin G v v1 := (mem_twinClassList G v v1).mp hv1_in
        have htw2 : IsTwin G v v2 := (mem_twinClassList G v v2).mp hv2_in
        let u1 := finPredAbove v v1 hv1_ne
        let u2 := finPredAbove v v2 hv2_ne
        have hu12 : Ne u1 u2 := fun heq => hv12 (by
          have h := congrArg (finSuccAbove v) heq; rwa [finSuccAbove_finPredAbove, finSuccAbove_finPredAbove] at h)
        let (Exists.intro e (And.intro he (Exists.intro H (And.intro (Nonempty.intro iso) hrep)))) :=
          isKCritical_delVertex_in hcrit v
        let i1 := iso.toFun u1
        let i2 := iso.toFun u2
        have hi12 : Ne i1 i2 := fun heq => hu12 (by
          have h := congrArg iso.invFun heq; rwa [iso.left_inv, iso.left_inv] at h)
        have hd1 := dagger_of_kCritical hdup hcrit v he iso hrep u1
          (by rw [finSuccAbove_finPredAbove]; exact isTwin_symm G htw1)
        have hd2 := dagger_of_kCritical hdup hcrit v he iso hrep u2
          (by rw [finSuccAbove_finPredAbove]; exact isTwin_symm G htw2)
        have hadj12 : G.adj v1 v2 = G.adj v1 v := by rw [G.symm v1 v2, <- htw2 v1 hv1_ne hv12, G.symm v v1]
        have hH12 : H.adj i1 i2 = G.adj v1 v := by
          rw [iso.map_adj]; dsimp only [delVertex, u1, u2]
          rw [finSuccAbove_finPredAbove, finSuccAbove_finPredAbove, hadj12]
        have hd1_rw : (G.adj v1 v = true -> e.M i1 i1 = e.inst.zero) /\
            (G.adj v1 v = false -> Ne (e.M i1 i1) e.inst.zero) := by simpa [u1, finSuccAbove_finPredAbove, i1] using hd1
        have hd2_rw : (G.adj v2 v = true -> e.M i2 i2 = e.inst.zero) /\
            (G.adj v2 v = false -> Ne (e.M i2 i2) e.inst.zero) := by simpa [u2, finSuccAbove_finPredAbove, i2] using hd2
        have hadj21 : G.adj v2 v = G.adj v1 v :=
          ((isTwin_trans G (isTwin_symm G htw1) htw2) v (Ne.symm hv1_ne) (Ne.symm hv2_ne)).symm
        have hli : LinIndep e.inst [colVec e.M i1, colVec e.M i2] := by
          have hpair : forall a b : Fin n', Ne (e.M b b) e.inst.zero -> e.M a b = e.inst.zero ->
              Ne (e.M a a) e.inst.zero -> LinIndep e.inst [colVec e.M a, colVec e.M b] := by
            intro a b hbb hab haa
            have hlib : LinIndep e.inst [colVec e.M b] := LinIndep.cons _ [] (fun hsp => by
              have h := congrFun (inSpan_nil_eq_zero e.inst hsp) b
              dsimp only [vecZero, colVec] at h; exact hbb h) LinIndep.nil
            refine LinIndep.cons _ [colVec e.M b] (fun hsp => ?_) hlib
            let (Exists.intro c (Exists.intro r (And.intro hr heq))) :=
              (inSpan_cons_iff e.inst (colVec e.M b) [] (colVec e.M a)).mp hsp
            cases hr
            have ha_eq := congrFun heq a
            dsimp only [vecAdd, vecScale, vecZero, colVec] at ha_eq
            rw [hab, e.inst.mul_zero, e.inst.zero_add] at ha_eq; exact haa ha_eq
          cases hb : G.adj v1 v
          . exact hpair i1 i2 (hd2_rw.2 (hadj21.trans hb))
              ((hrep.2 i1 i2 hi12).mpr (hH12.trans hb)) (hd1_rw.2 hb)
          . have hz1 : e.M i1 i1 = e.inst.zero := hd1_rw.1 hb
            have hz2 : e.M i2 i2 = e.inst.zero := hd2_rw.1 (hadj21.trans hb)
            have hnz12 : Ne (e.M i1 i2) e.inst.zero := (represents_adj_true_iff hrep hi12).mpr (hH12.trans hb)
            have hnz21 : Ne (e.M i2 i1) e.inst.zero := fun h => hnz12 ((e.symm i1 i2).trans h)
            have hli2 : LinIndep e.inst [colVec e.M i2] := LinIndep.cons _ [] (fun hsp => by
              have h := congrFun (inSpan_nil_eq_zero e.inst hsp) i1
              dsimp only [vecZero, colVec] at h; exact hnz12 h) LinIndep.nil
            refine LinIndep.cons _ [colVec e.M i2] (fun hsp => ?_) hli2
            let (Exists.intro _ (Exists.intro r (And.intro hr heq))) :=
              (inSpan_cons_iff e.inst (colVec e.M i2) [] (colVec e.M i1)).mp hsp
            cases hr
            have hi2 := congrFun heq i2
            dsimp only [vecAdd, vecScale, vecZero, colVec] at hi2
            rw [hz2, e.inst.mul_zero, e.inst.zero_add] at hi2; exact hnz21 hi2
        have hle2 := linIndep_cols_length_le_matRank e.inst e.M [i1, i2] (by simpa using hli)
        have hrk1 := hrk n' e he
        simp only [List.length_cons, List.length_nil] at hle2; omega

private structure CriticalTripletDecomp {n' : Nat} (G : FinGraph (n' + 1)) (Mk : MatClass) where
  v : Fin (n' + 1)
  t : Nat
  t_eq : (twinClassList G v).length = t
  t_max : maxTwinClassSize G = t
  t_ge_3 : 3 <= t
  e : FieldMatrix n'
  he : Mk n' e
  H : FinGraph n'
  iso : FinGraphIso (delVertex G v) H
  hrep : Represents e.inst e.M H
  S : List (Fin n')
  R : List (Fin n')
  S_nd : S.Nodup
  R_nd : R.Nodup
  S_len : S.length + 1 = t
  R_len : R.length + t = n' + 1
  S_tw : forall i, Membership.mem S i -> IsTwin G (finSuccAbove v (iso.invFun i)) v
  S_rows_nd : (S.map (rowVec e.M)).Nodup
  dR : List (Fin n')
  dR_nd : (dR.map (rowVec e.M)).Nodup
  dR_sub : forall r, Membership.mem dR r -> Membership.mem R r
  dR_cov : forall x, Membership.mem R x -> exists r, Membership.mem dR r /\ rowVec e.M x = rowVec e.M r
  SdR_rows_nd : ((S ++ dR).map (rowVec e.M)).Nodup
  R_le_dR_t : R.length <= dR.length * t
  R_disj_S : forall x, Membership.mem R x -> Not (Membership.mem S x)

private theorem critical_triplet_decomp {Mk : MatClass} (hdup : DuplicationClosed Mk)
    {n' : Nat} {G : FinGraph (n' + 1)} (hcrit : IsKCritical Mk G) (htw3 : 3 <= maxTwinClassSize G) :
    Nonempty (CriticalTripletDecomp G Mk) := by
  let (Exists.intro v hv_max) := exists_maxTwinClass G; dsimp only at hv_max
  let t := maxTwinClassSize G
  let (Exists.intro e (And.intro he (Exists.intro H (And.intro (Nonempty.intro iso) hrep)))) :=
    isKCritical_delVertex_in hcrit v
  let pred : Fin n' -> Bool := fun i => decide (IsTwin G (finSuccAbove v (iso.invFun i)) v)
  let S := (List.finRange n').filter pred
  let R := (List.finRange n').filter (fun i => !(pred i))
  have hS_nd : S.Nodup := nodup_filter _ (List.nodup_finRange n')
  have hR_nd : R.Nodup := nodup_filter _ (List.nodup_finRange n')
  have hSR_len : S.length + R.length = n' := by
    simpa [S, R, List.length_finRange] using list_filter_complement_len pred (List.finRange n')
  have hS_tw : forall i, Membership.mem S i -> IsTwin G (finSuccAbove v (iso.invFun i)) v := fun i hi =>
    of_decide_eq_true (List.mem_filter.mp hi).2
  let fwd : Fin n' -> Fin (n' + 1) := fun i => finSuccAbove v (iso.invFun i)
  have hfwd_inj : forall a b : Fin n', fwd a = fwd b -> a = b := fun a b hab => by
    have h2 := congrArg iso.toFun (finSuccAbove_inj v hab); rwa [iso.right_inv, iso.right_inv] at h2
  have hS_map_sub : forall x, Membership.mem (S.map fwd) x -> Membership.mem ((twinClassList G v).erase v) x := by
    intro x hx; let (Exists.intro i (And.intro hi hx_eq)) := List.mem_map.mp hx; subst hx_eq
    exact (List.mem_erase_of_ne (finSuccAbove_ne v _)).mpr ((mem_twinClassList G v _).mpr (isTwin_symm G (hS_tw i hi)))
  have hC_sub_S : forall x, Membership.mem ((twinClassList G v).erase v) x -> Membership.mem (S.map fwd) x := by
    intro x hx
    have hxv : Ne x v := fun heq => by rw [heq] at hx; exact not_mem_erase_self (nodup_twinClassList G v) hx
    have htw_vx : IsTwin G v x := (mem_twinClassList G v x).mp (List.mem_of_mem_erase hx)
    let i := iso.toFun (finPredAbove v x hxv)
    have hfwd_i : fwd i = x := by dsimp only [fwd, i]; rw [iso.left_inv, finSuccAbove_finPredAbove]
    refine List.mem_map.mpr (Exists.intro i (And.intro (List.mem_filter.mpr
      (And.intro (List.mem_finRange i) (decide_eq_true ?_))) hfwd_i))
    rw [<- hfwd_i] at htw_vx; exact isTwin_symm G htw_vx
  have hS_len1 : S.length = ((twinClassList G v).erase v).length := by
    have h1 := length_le_of_nodup_subset (nodup_map_of_inj hfwd_inj hS_nd) hS_map_sub
    have h2 := length_le_of_nodup_subset (nodup_erase (nodup_twinClassList G v)) hC_sub_S
    rw [List.length_map] at h1 h2; omega
  have hS_len : S.length + 1 = t := by
    have hmem_v : Membership.mem (twinClassList G v) v := (mem_twinClassList G v v).mpr (isTwin_refl G v)
    have her := List.length_erase_of_mem hmem_v
    cases hcl : twinClassList G v with
    | nil => rw [hcl] at hmem_v; cases hmem_v
    | cons _ _ => rw [hcl] at her hv_max hS_len1; simp only [List.length_cons] at her hv_max hS_len1; omega
  have hS_rows_nd : (S.map (rowVec e.M)).Nodup := dagger_rows_nodup hdup hcrit v he iso hrep S hS_nd hS_tw
  let dR := dedupRows e.inst e.M R
  have hdR_nd : (dR.map (rowVec e.M)).Nodup := dedupRows_nodup e.inst e.M R
  have hdR_sub : forall r, Membership.mem dR r -> Membership.mem R r := dedupRows_subset e.inst e.M R
  have hdR_cov : forall x, Membership.mem R x -> exists r, Membership.mem dR r /\ rowVec e.M x = rowVec e.M r :=
    dedupRows_cover e.inst e.M R
  have hv_len3 : 3 <= (twinClassList G v).length := by rw [hv_max]; exact htw3
  have hSdR_nd : ((S ++ dR).map (rowVec e.M)).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr (And.intro hS_rows_nd (And.intro hdR_nd (fun a ha b hb heq => ?_)))
    let (Exists.intro i (And.intro hi ha_eq)) := List.mem_map.mp ha
    let (Exists.intro r (And.intro hr hb_eq)) := List.mem_map.mp hb
    have htw_del : IsTwin (delVertex G v) (iso.invFun i) (iso.invFun r) := by
      refine (iso_isTwin iso).mpr ?_; rw [iso.right_inv, iso.right_inv]
      exact rowVec_eq_imp_twin e.inst hrep (ha_eq.trans (heq.trans hb_eq.symm))
    have htw_G := (twin_delVertex_iff_of_two_twins G hv_len3 (iso.invFun i) (iso.invFun r)).mp htw_del
    have hpf : pred r = true := decide_eq_true (isTwin_trans G (isTwin_symm G htw_G) (hS_tw i hi))
    have hjf := (List.mem_filter.mp (hdR_sub r hr)).2; rw [hpf] at hjf; cases hjf
  have hbucket_le : forall r, Membership.mem dR r -> (rowBucket e.inst e.M R r).length <= t := fun r _ => by
    let B := rowBucket e.inst e.M R r
    have hB_sub : forall x, Membership.mem B x -> Membership.mem (twinClassList G (fwd r)) (fwd x) := fun x hx => by
      have hxb := (mem_rowBucket e.inst e.M R r x).mp hx
      have htw_del : IsTwin (delVertex G v) (iso.invFun r) (iso.invFun x) := by
        refine (iso_isTwin iso).mpr ?_; rw [iso.right_inv, iso.right_inv]
        exact rowVec_eq_imp_twin e.inst hrep hxb.2.symm
      exact (mem_twinClassList G (fwd r) (fwd x)).mpr
        ((twin_delVertex_iff_of_two_twins G hv_len3 (iso.invFun r) (iso.invFun x)).mp htw_del)
    have hB_nd : B.Nodup := nodup_filter _ hR_nd
    have hmap_le := length_le_of_nodup_subset (nodup_map_of_inj hfwd_inj hB_nd) (fun y hy => by
      let (Exists.intro x (And.intro hx hy_eq)) := List.mem_map.mp hy; subst hy_eq; exact hB_sub x hx)
    rw [List.length_map] at hmap_le
    exact Nat.le_trans hmap_le (twinClassList_length_le_maxTwinClassSize G (fwd r))
  have hR_le : R.length <= dR.length * t := Nat.le_trans (length_le_sum_rowBuckets e.inst e.M dR R hdR_cov)
    (sum_map_le_mul_bound (fun r => (rowBucket e.inst e.M R r).length) t dR hbucket_le)
  have hR_disj_S : forall x, Membership.mem R x -> Not (Membership.mem S x) := fun x hxR hxS => by
    have h1 := (List.mem_filter.mp hxS).2; have h2 := (List.mem_filter.mp hxR).2; rw [h1] at h2; cases h2
  exact Nonempty.intro {
    v := v, t := t, t_eq := hv_max, t_max := rfl, t_ge_3 := htw3,
    e := e, he := he, H := H, iso := iso, hrep := hrep, S := S, R := R,
    S_nd := hS_nd, R_nd := hR_nd, S_len := hS_len, R_len := by omega,
    S_tw := hS_tw, S_rows_nd := hS_rows_nd, dR := dR, dR_nd := hdR_nd,
    dR_sub := hdR_sub, dR_cov := hdR_cov, SdR_rows_nd := hSdR_nd, R_le_dR_t := hR_le,
    R_disj_S := hR_disj_S }

/-- Four times product `4 * a * b <= (a + b) ^ 2` in `Nat` (avoiding division in Theorem 3.1). -/
private theorem four_mul_le_sq_add (a b : Nat) : 4 * (a * b) <= (a + b) ^ 2 := by
  by_cases hab : a <= b
  . have hb : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
    have h1 : (a + (a + (b - a))) * (a + (a + (b - a))) =
        4 * (a * (a + (b - a))) + (b - a) * (b - a) := by
      simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm (b - a) a]; omega
    rw [Nat.pow_two, hb, h1]; exact Nat.le_add_right _ _
  . have hba : b <= a := Nat.le_of_lt (Nat.lt_of_not_le hab)
    have ha : a = b + (a - b) := (Nat.add_sub_cancel' hba).symm
    have h1 : ((b + (a - b)) + b) * ((b + (a - b)) + b) =
        4 * ((b + (a - b)) * b) + (a - b) * (a - b) := by
      simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm b (a - b)]; omega
    rw [Nat.pow_two, ha, h1]; exact Nat.le_add_right _ _

private theorem thm3_1_no_triplet_n_le {c k : Nat} {Mk : MatClass}
    (hc : EntryBound c Mk) (hrk : forall n e, Mk n e -> matRank e.inst e.M <= k)
    {n' : Nat} {G : FinGraph (n' + 1)} (hcrit : IsKCritical Mk G) (hno : Not (HasTriplet G)) :
    n' + 1 <= 2 * c ^ k + 1 := by
  let (Exists.intro v hv_no) := exists_delVertex_no_triplet G hno
  let (Exists.intro e (And.intro he (Exists.intro H (And.intro (Nonempty.intro iso) hrep)))) :=
    isKCritical_delVertex_in hcrit v
  let rs := dedupRows e.inst e.M (List.finRange n')
  have hrs_le : rs.length <= c ^ k := Nat.le_trans
    (obs2_1_distinct_rows_le e.inst e.M (hrk n' e he) rs (dedupRows_nodup e.inst e.M (List.finRange n')))
    (Nat.pow_le_pow_left (hc n' e he) k)
  have hbucket_le : forall r, Membership.mem rs r ->
      (rowBucket e.inst e.M (List.finRange n') r).length <= 2 := fun r _ => by
    let B := rowBucket e.inst e.M (List.finRange n') r
    have hB_nd : B.Nodup := nodup_filter _ (List.nodup_finRange n')
    have hB_not_3 : Not (3 <= B.length) := fun h3 => by
      cases hB : B with
      | nil => rw [hB] at h3; simp at h3
      | cons a1 rest =>
          rw [hB] at h3
          let (Exists.intro a2 (Exists.intro a3 (And.intro ha21 (And.intro ha31
            (And.intro ha23 (And.intro ha2_in ha3_in)))))) :=
            exists_two_other_of_nodup a1 (by rw [<- hB]; exact hB_nd) h3
          rw [<- hB] at ha2_in ha3_in
          have hr1_eq := (mem_rowBucket e.inst e.M (List.finRange n') r a1).mp
            (by change Membership.mem B a1; rw [hB]; exact List.mem_cons_self)
          have hr2_eq := (mem_rowBucket e.inst e.M (List.finRange n') r a2).mp ha2_in
          have hr3_eq := (mem_rowBucket e.inst e.M (List.finRange n') r a3).mp ha3_in
          have htw12_d : IsTwin (delVertex G v) (iso.invFun a1) (iso.invFun a2) := by
            refine (iso_isTwin iso).mpr ?_; rw [iso.right_inv, iso.right_inv]
            exact rowVec_eq_imp_twin e.inst hrep (hr1_eq.2.trans hr2_eq.2.symm)
          have htw23_d : IsTwin (delVertex G v) (iso.invFun a2) (iso.invFun a3) := by
            refine (iso_isTwin iso).mpr ?_; rw [iso.right_inv, iso.right_inv]
            exact rowVec_eq_imp_twin e.inst hrep (hr2_eq.2.trans hr3_eq.2.symm)
          have hinj : forall x y : Fin n', Ne x y -> Ne (iso.invFun x) (iso.invFun y) := fun x y hxy heq =>
            hxy (by have h := congrArg iso.toFun heq; rwa [iso.right_inv, iso.right_inv] at h)
          exact hv_no (Exists.intro (iso.invFun a1) (Exists.intro (iso.invFun a2)
            (Exists.intro (iso.invFun a3) (And.intro (hinj a1 a2 (Ne.symm ha21))
              (And.intro (hinj a1 a3 (Ne.symm ha31))
                (And.intro (hinj a2 a3 ha23) (And.intro htw12_d htw23_d)))))))
    have hlt3 : B.length < 3 := Nat.lt_of_not_le hB_not_3
    change B.length <= 2; omega
  have hsum := length_le_sum_rowBuckets e.inst e.M rs (List.finRange n')
    (fun x _ => dedupRows_cover e.inst e.M (List.finRange n') x (List.mem_finRange x))
  have hmul := sum_map_le_mul_bound (fun r => (rowBucket e.inst e.M (List.finRange n') r).length) 2 rs hbucket_le
  rw [List.length_finRange] at hsum
  have hn'_le : n' <= rs.length * 2 := Nat.le_trans hsum hmul
  have h2ck : rs.length * 2 <= 2 * c ^ k := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 2 hrs_le
  omega

/-- **`Theorem 3.1` (`k >= 2, c >= 2` Case):** Every `k`-critical graph under `(*)` satisfies
the multiplicative bound `4 * n <= (c ^ k + 2) ^ 2`. -/
theorem thm3_1_k_ge_2_c_ge_2 {c k : Nat} (hc2 : 2 <= c) (hk2 : 2 <= k) {Mk : MatClass}
    (hc : EntryBound c Mk) (hrk : forall n e, Mk n e -> matRank e.inst e.M <= k)
    (hdup : DuplicationClosed Mk) {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) :
    4 * n <= (c ^ k + 2) ^ 2 := by
  have h4ck : 4 <= c ^ k := Nat.le_trans (Nat.pow_le_pow_left hc2 2) (Nat.pow_le_pow_right (by omega) hk2)
  cases n with
  | zero => exact Nat.zero_le _
  | succ n' =>
      by_cases htrip : HasTriplet G
      . have htw3 : 3 <= maxTwinClassSize G := (hasTriplet_iff_three_le_maxTwinClassSize G).mp htrip
        let (Nonempty.intro D) := critical_triplet_decomp hdup hcrit htw3
        have hobs := obs2_1_distinct_rows_le D.e.inst D.e.M (hrk n' D.e D.he) (D.S ++ D.dR) D.SdR_rows_nd
        rw [List.length_append] at hobs; have hSdR_le : D.S.length + D.dR.length <= c ^ k :=
          Nat.le_trans hobs (Nat.pow_le_pow_left (hc n' D.e D.he) k)
        have hdR_le : D.dR.length <= c ^ k + 1 - D.t := by have := D.S_len; omega
        have hR_le := Nat.le_trans D.R_le_dR_t (Nat.mul_le_mul_right D.t hdR_le)
        have ht_le : D.t <= c ^ k + 1 := by have := D.S_len; omega
        have hn_le : n' + 1 <= D.t * (c ^ k + 2 - D.t) := by
          have hadd : n' + 1 = D.R.length + D.t := D.R_len.symm
          have hmul_sum : (c ^ k + 1 - D.t) * D.t + D.t = (c ^ k + 2 - D.t) * D.t := by
            rw [show c ^ k + 2 - D.t = (c ^ k + 1 - D.t) + 1 by omega, Nat.add_mul, Nat.one_mul]
          rw [hadd, Nat.mul_comm D.t (c ^ k + 2 - D.t), <- hmul_sum]; omega
        have hfour := four_mul_le_sq_add D.t (c ^ k + 2 - D.t)
        rw [show D.t + (c ^ k + 2 - D.t) = c ^ k + 2 by omega] at hfour
        exact Nat.le_trans (Nat.mul_le_mul_left 4 hn_le) hfour
      . have hn_le := thm3_1_no_triplet_n_le hc hrk hcrit htrip
        have hsq : (c ^ k + 2) ^ 2 = c ^ k * c ^ k + 4 * c ^ k + 4 := by
          rw [Nat.pow_two]; simp only [Nat.add_mul, Nat.mul_add]; omega
        have h4mul := Nat.mul_le_mul_right (c ^ k) h4ck; omega

/-- **`Theorem 3.1` (Complete Multiplicative Critical Order Bound, Ding & Kotlov 2006):**
If `Mk` satisfies `(*)`, `EntryBound c Mk`, `matRank <= k`, and the `[DingK06-P2-3]` non-mixed
guard for `c = 1, 1 <= k`, then every `k`-critical graph `G` satisfies
`4 * n <= (c ^ k + 2) ^ 2` (avoiding integer division; equivalently `|G| <= (c^k / 2 + 1)^2`). -/
theorem thm3_1_order_bound {c k : Nat} {Mk : MatClass}
    (hc : EntryBound c Mk) (hrk : forall n e, Mk n e -> matRank e.inst e.M <= k)
    (hdup : DuplicationClosed Mk)
    (hnonmix : c = 1 -> 1 <= k -> Not (InGraphClass Mk graphK2 /\ InGraphClass Mk graphK2Bar))
    {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) :
    4 * n <= (c ^ k + 2) ^ 2 := by
  by_cases hk0 : k = 0
  . subst hk0; have hn2 := thm3_1_k_eq_0 hdup hrk hcrit; rw [Nat.pow_zero]; omega
  . have hk1 : 1 <= k := Nat.pos_of_ne_zero hk0
    by_cases hc0 : c = 0
    . subst hc0; have hn1 := thm3_1_c_eq_0 hc hcrit; rw [Nat.zero_pow hk1]; omega
    . by_cases hc1 : c = 1
      . subst hc1
        have hn2 := thm3_1_c_eq_1_nonmix (by simpa using hc) hdup (hnonmix rfl hk1) hcrit
        rw [Nat.one_pow]; omega
      . have hc2 : 2 <= c := by omega
        by_cases hk1_eq : k = 1
        . subst hk1_eq; have hn4 := thm3_1_k_eq_1_c_ge_2 hdup hrk hcrit; rw [Nat.pow_one]
          have hk1_sq : 16 <= (c + 2) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega : 4 <= c + 2) (by omega : 4 <= c + 2)
          omega
        . exact thm3_1_k_ge_2_c_ge_2 hc2 (by omega : 2 <= k) hc hrk hdup hcrit

private theorem finField_two_le_elems {F : Type} (K : FinField F) : 2 <= K.elems.length := by
  letI := K.decEq
  have hnd : ([K.zero, K.one] : List F).Nodup := by simp [List.nodup_cons, K.zero_ne_one]
  simpa using length_le_of_nodup_subset hnd (fun x _ => K.mem_elems x)

private theorem finField_entryBound {F : Type} (K : FinField F) (k : Nat) :
    EntryBound K.elems.length (fixedFieldClass K.toFieldOps k) :=
  fun _ _ (Exists.intro M0 (Exists.intro _ (And.intro _ he_eq))) => by
    rw [he_eq]; exact distinctEntries_length_le_finField K M0

private theorem finField_rankBound {F : Type} (K : FinField F) (k : Nat) :
    forall m e, fixedFieldClass K.toFieldOps k m e -> matRank e.inst e.M <= k :=
  fun _ _ (Exists.intro _ (Exists.intro _ (And.intro hrk0 he_eq))) => by rw [he_eq]; exact hrk0

/-- **`Theorem 3.1` (Finite-Field Specialization):**
For any finite field `(F, K)` of order `q = K.elems.length` (`2 <= q`) and rank bound `k`,
every `k`-critical graph for `mr_F <= k` has order satisfying `4 * n <= (q ^ k + 2) ^ 2`. -/
theorem thm3_1_finite_field {F : Type} (K : FinField F) (k : Nat)
    {n : Nat} {G : FinGraph n} (hcrit : IsKCritical (fixedFieldClass K.toFieldOps k) G) :
    4 * n <= (K.elems.length ^ k + 2) ^ 2 := by
  have h2q := finField_two_le_elems K
  exact thm3_1_order_bound (finField_entryBound K k) (finField_rankBound K k)
    (fixedFieldClass_duplicationClosed K.toFieldOps k) (fun hq1 => False.elim (by omega)) hcrit


/-! ## Section 3: `Theorem 3.2`, Corollaries `k = 1, 2`, and `Remark 4.1` -/

private theorem submatrix_col_linIndep {F : Type} (K : FieldOps F) {n m : Nat}
    (M : Mat F n n) (emb : Fin m -> Fin n) :
    forall cols : List (Fin m),
      LinIndep K (cols.map (colVec (submatrix M emb emb))) ->
      LinIndep K ((cols.map emb).map (colVec M))
  | [], _ => LinIndep.nil
  | c :: cs, hli => by
      cases hli with
      | cons _ _ hnot hli_cs =>
          refine LinIndep.cons (colVec M (emb c)) ((cs.map emb).map (colVec M)) ?_
            (submatrix_col_linIndep K M emb cs hli_cs)
          intro hsp
          apply hnot
          have hc := inSpan_comp K emb hsp
          have h1 : ((cs.map emb).map (colVec M)).map (fun v i => v (emb i)) =
              cs.map (colVec (submatrix M emb emb)) := by
            rw [List.map_map, List.map_map]; rfl
          have h2 : (fun i => colVec M (emb c) (emb i)) = colVec (submatrix M emb emb) c := rfl
          rw [h1, h2] at hc; exact hc

private theorem prod_replicate_len {alpha_T : Type} :
    forall (k : Nat) (l : List alpha_T), ((List.replicate k l).map List.length).prod = l.length ^ k
  | 0, _ => by simp
  | k + 1, l => by
      rw [List.replicate_succ, List.map_cons, List.prod_cons, prod_replicate_len k l,
        Nat.pow_succ, Nat.mul_comm]

private theorem schema_prod_eq {alpha_T : Type} (a b : Nat) (l1 l2 : List alpha_T) :
    ((List.replicate a l1 ++ List.replicate b l2).map List.length).prod =
      l1.length ^ a * l2.length ^ b := by
  rw [List.map_append, List.prod_append, prod_replicate_len a l1, prod_replicate_len b l2]

private theorem list_map_agree {alpha_T beta_T : Type} (f g : alpha_T -> beta_T) :
    forall xs : List alpha_T, xs.map f = xs.map g -> forall x, Membership.mem xs x -> f x = g x
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | x :: xs, heq, y, hy => by
      simp only [List.map_cons, List.cons.injEq] at heq
      rcases List.mem_cons.mp hy with rfl | hy'
      . exact heq.1
      . exact list_map_agree f g xs heq.2 y hy'

private theorem distinct_rows_schema_le {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (cols1 cols2 : List (Fin n))
    (hspan : forall j : Fin n, InSpan K ((cols1 ++ cols2).map (colVec M)) (colVec M j))
    (alpha1 alpha2 : List F)
    (rows : List (Fin m)) (hnd : (rows.map (rowVec M)).Nodup)
    (ha1 : forall i, Membership.mem rows i -> forall s, Membership.mem cols1 s -> Membership.mem alpha1 (M i s))
    (ha2 : forall i, Membership.mem rows i -> forall s, Membership.mem cols2 s -> Membership.mem alpha2 (M i s)) :
    rows.length <= alpha1.length ^ cols1.length * alpha2.length ^ cols2.length := by
  letI := K.decEq
  letI := decEqVec K (m := n)
  let cols := cols1 ++ cols2
  let proj : Fin m -> List F := fun i => cols.map (fun s => M i s)
  have hinj : forall i1 i2, proj i1 = proj i2 -> rowVec M i1 = rowVec M i2 := fun i1 i2 hp =>
    rowVec_eq_of_agree_on_basis K M cols hspan (list_map_agree (M i1) (M i2) cols hp)
  have hnd_proj : (rows.map proj).Nodup := by
    clear ha1 ha2
    induction rows with
    | nil => simp
    | cons i is ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd |-
        refine And.intro (fun hmem => hnd.1 ?_) (ih hnd.2)
        let (Exists.intro j (And.intro hj hp)) := List.mem_map.mp hmem
        exact List.mem_map.mpr (Exists.intro j (And.intro hj (hinj j i hp)))
  let schemas := List.replicate cols1.length alpha1 ++ List.replicate cols2.length alpha2
  have hfa : forall r, Membership.mem (rows.map proj) r ->
      ListForall2 (fun x xs => Membership.mem xs x) r schemas := fun r hr => by
    let (Exists.intro i (And.intro hi hr_eq)) := List.mem_map.mp hr; subst hr_eq
    have hgo : forall {alpha_L : List F} (cs : List (Fin n)),
        (forall s, Membership.mem cs s -> Membership.mem alpha_L (M i s)) ->
        ListForall2 (fun x xs => Membership.mem xs x) (cs.map (fun s => M i s))
          (List.replicate cs.length alpha_L) := fun cs hcs => by
      induction cs with
      | nil => simp [ListForall2.nil]
      | cons c cs' ihc =>
          simp only [List.map_cons, List.length_cons, List.replicate_succ]
          exact ListForall2.cons (hcs c List.mem_cons_self)
            (ihc (fun x hx => hcs x (List.mem_cons_of_mem _ hx)))
    have hfa_app : forall {as1 as2 : List (List F)} {r1 r2 : List F},
        ListForall2 (fun x xs => Membership.mem xs x) r1 as1 ->
        ListForall2 (fun x xs => Membership.mem xs x) r2 as2 ->
        ListForall2 (fun x xs => Membership.mem xs x) (r1 ++ r2) (as1 ++ as2) := by
      intro _ _ _ _ h1 h2; induction h1 with | nil => exact h2 | cons ha _ ih => exact ListForall2.cons ha ih
    dsimp only [proj, cols, schemas]; rw [List.map_append]
    exact hfa_app (hgo cols1 (ha1 i hi)) (hgo cols2 (ha2 i hi))
  have hle := nodup_forall2_length_le_prod schemas (rows.map proj) hnd_proj hfa
  rwa [List.length_map, schema_prod_eq] at hle

private theorem diag_nz_matRank_eq {F : Type} (K : FieldOps F) {m : Nat} (D : Mat F m m)
    (hdiag : forall i : Fin m, Ne (D i i) K.zero)
    (hoff : forall i j : Fin m, Ne i j -> D i j = K.zero) :
    m <= matRank K D := by
  have hli : forall xs : List (Fin m), xs.Nodup -> LinIndep K (xs.map (colVec D)) := by
    intro xs hnd
    induction xs with
    | nil => exact LinIndep.nil
    | cons j js ih =>
        rw [List.nodup_cons] at hnd; rw [List.map_cons]
        refine LinIndep.cons _ _ (fun hsp => ?_) (ih hnd.2)
        have hzero : forall w, Membership.mem (js.map (colVec D)) w -> w j = K.zero := by
          intro w hw
          let (Exists.intro j' (And.intro hj' hw_eq)) := List.mem_map.mp hw; subst hw_eq
          exact hoff j j' (fun heq => hnd.1 (by rw [heq]; exact hj'))
        have hco : forall {vs : List (Fin m -> F)} {w : Fin m -> F},
            (forall y, Membership.mem vs y -> y j = K.zero) -> InSpan K vs w -> w j = K.zero := by
          intro vs w hy hspw
          induction hspw with
          | nil => rfl
          | cons v vs' a r _ ihr =>
              dsimp only [vecAdd, vecScale]
              rw [hy v List.mem_cons_self, K.mul_zero, K.zero_add]
              exact ihr (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        exact hdiag j (by simpa [colVec] using hco hzero hsp)
  have hle := linIndep_cols_length_le_matRank K D (List.finRange m) (hli (List.finRange m) (List.nodup_finRange m))
  rwa [List.length_finRange] at hle

private theorem nodup_filter_map {alpha_T beta_T : Type} (f : alpha_T -> beta_T) (p : alpha_T -> Bool) :
    forall xs : List alpha_T, (xs.map f).Nodup -> ((xs.filter p).map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      rw [List.map_cons, List.nodup_cons] at hnd; rw [List.filter_cons]
      cases hp : p x with
      | true =>
          simp only [ite_true, List.map_cons, List.nodup_cons]
          refine And.intro (fun hmem => hnd.1 ?_) (nodup_filter_map f p xs hnd.2)
          let (Exists.intro y (And.intro hy hy_eq)) := List.mem_map.mp hmem
          exact List.mem_map.mpr (Exists.intro y (And.intro (List.mem_filter.mp hy).1 hy_eq))
      | false =>
          simp only [Bool.false_eq_true, ite_false]; exact nodup_filter_map f p xs hnd.2

private theorem list_getElem_inj_of_nodup {alpha_T : Type} :
    forall (xs : List alpha_T), xs.Nodup -> forall i j (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj -> i = j
  | [], _, _, _, hi, _, _ => by cases hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, hx, 0, _ + 1, _, _, heq => by
      rw [List.nodup_cons] at hx; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact False.elim (hx.1 (by rw [heq]; exact List.getElem_mem _))
  | _ :: _, hx, _ + 1, 0, _, _, heq => by
      rw [List.nodup_cons] at hx; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact False.elim (hx.1 (by rw [<- heq]; exact List.getElem_mem _))
  | _ :: xs', hx, i' + 1, j' + 1, _, _, heq =>
      congrArg Nat.succ (list_getElem_inj_of_nodup xs' (List.nodup_cons.mp hx).2 i' j' _ _ heq)

/-- **`Theorem 3.2` (Sharpened Multiplicative Equation `(ddagger)`, Ding & Kotlov 2006):**
Under `2 <= c`, `EntryBound c Mk`, `matRank <= k`, and `DuplicationClosed Mk`, every `k`-critical
graph on `n` vertices satisfies either `maxTwinClassSize G <= 2` with `n <= 2 * c ^ k + 1`, or
`3 <= maxTwinClassSize G` with some `r <= k` witnessing
`n <= ((c - 1) ^ r + r + 1) * (c ^ (k - r) * ((c - 1) ^ r + 1) + 1)` (with zero `0 / 0` division). -/
theorem thm3_2_dagger_bound {c k : Nat} (hc2 : 2 <= c) {Mk : MatClass}
    (hc : EntryBound c Mk) (hrk : forall n e, Mk n e -> matRank e.inst e.M <= k)
    (hdup : DuplicationClosed Mk) {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) :
    (maxTwinClassSize G <= 2 /\ n <= 2 * c ^ k + 1) \/
    (3 <= maxTwinClassSize G /\ exists r : Nat, r <= k /\
      n <= ((c - 1) ^ r + r + 1) * (c ^ (k - r) * ((c - 1) ^ r + 1) + 1)) := by
  cases n with
  | zero => exact Or.inl (And.intro (by dsimp only [maxTwinClassSize]; simp) (Nat.zero_le _))
  | succ n' =>
      by_cases htrip : HasTriplet G
      . have htw3 : 3 <= maxTwinClassSize G := (hasTriplet_iff_three_le_maxTwinClassSize G).mp htrip
        refine Or.inr (And.intro htw3 ?_)
        let (Nonempty.intro D) := critical_triplet_decomp hdup hcrit htw3
        letI := D.e.inst.decEq
        let embS : Fin D.S.length -> Fin n' := fun a => D.S[a.val]'a.isLt
        have hembS_inj : forall a b : Fin D.S.length, embS a = embS b -> a = b := fun a b hab =>
          Fin.ext (list_getElem_inj_of_nodup D.S D.S_nd a.val b.val a.isLt b.isLt hab)
        let Dsub : Mat D.e.F D.S.length D.S.length := submatrix D.e.M embS embS
        let r := matRank D.e.inst Dsub
        have hr_le_k : r <= k := Nat.le_trans (matRank_submatrix_le D.e.inst D.e.M embS embS) (hrk n' D.e D.he)
        let colsD := colBasis D.e.inst Dsub
        have hcolsD_len : colsD.length = r := rfl; have hcolsD_spec := colBasis_spec D.e.inst Dsub
        let S_cols := colsD.map embS
        let (Exists.intro extra (And.intro _ (And.intro hex_rk hex_span))) :=
          extendBasis_exists D.e.inst D.e.M S_cols
          (submatrix_col_linIndep D.e.inst D.e.M embS colsD hcolsD_spec.2.1)
        have hex_le : extra.length <= k - r := by
          have hrkM := hrk n' D.e D.he; have hS_len : S_cols.length = r := by simp [S_cols, hcolsD_len]
          omega
        have hS2 : 2 <= D.S.length := by have := D.S_len; have := D.t_ge_3; omega
        let s0 := embS (Fin.mk 0 (by omega)); let s1 := embS (Fin.mk 1 (by omega))
        have hs0_mem : Membership.mem D.S s0 := List.getElem_mem _
        have hs01 : Ne s0 s1 := fun heq => by
          cases (congrArg Fin.val (hembS_inj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) heq))
        let alpha := distinctEntries D.e.inst D.e.M
        let alpha_nz := alpha.filter (fun x => !(x == D.e.inst.zero))
        have halpha_le : alpha.length <= c := hc n' D.e D.he
        have hS_adj_v : forall a : Fin D.S.length, G.adj (finSuccAbove D.v (D.iso.invFun (embS a))) D.v =
            G.adj (finSuccAbove D.v (D.iso.invFun s0)) D.v := fun a =>
          (isTwin_trans G (D.S_tw (embS a) (List.getElem_mem _)) (isTwin_symm G (D.S_tw s0 hs0_mem))) D.v
            (Ne.symm (finSuccAbove_ne D.v _)) (Ne.symm (finSuccAbove_ne D.v _))
        have hH_S_adj : forall a b : Fin D.S.length, Ne a b ->
            D.H.adj (embS a) (embS b) = G.adj (finSuccAbove D.v (D.iso.invFun s0)) D.v := fun a b hab => by
          have heab : Ne (embS a) (embS b) := fun heq => hab (hembS_inj a b heq)
          have heq1 : D.H.adj (embS a) (embS b) = (delVertex G D.v).adj (D.iso.invFun (embS a))
              (D.iso.invFun (embS b)) := by
            have hm := D.iso.map_adj (D.iso.invFun (embS a)) (D.iso.invFun (embS b))
            rwa [D.iso.right_inv, D.iso.right_inv] at hm
          rw [heq1]; dsimp only [delVertex]
          have hne_G : Ne (finSuccAbove D.v (D.iso.invFun (embS b))) (finSuccAbove D.v (D.iso.invFun (embS a))) :=
            fun heq => heab (by
              have h := congrArg D.iso.toFun (finSuccAbove_inj D.v heq)
              rwa [D.iso.right_inv, D.iso.right_inv, eq_comm] at h)
          rw [(D.S_tw (embS a) (List.getElem_mem _)) _ hne_G (finSuccAbove_ne D.v _), G.symm D.v _]
          exact hS_adj_v b
        have h0_mem : Membership.mem alpha D.e.inst.zero := by
          have hdg := dagger_of_kCritical hdup hcrit D.v D.he D.iso D.hrep (D.iso.invFun s0) (D.S_tw s0 hs0_mem)
          rw [D.iso.right_inv] at hdg
          cases hadj : G.adj (finSuccAbove D.v (D.iso.invFun s0)) D.v
          . rw [<- (D.hrep.2 s0 s1 hs01).mpr ((hH_S_adj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))
              (fun h => by cases (congrArg Fin.val h))).trans hadj)]
            exact mem_distinctEntries D.e.inst D.e.M s0 s1
          . rw [<- hdg.1 hadj]; exact mem_distinctEntries D.e.inst D.e.M s0 s0
        have hanz_le : alpha_nz.length <= c - 1 := by
          have hpart := list_filter_part_len (fun x => x == D.e.inst.zero) alpha
          have hpos : 1 <= (alpha.filter (fun x => x == D.e.inst.zero)).length := by
            have hf : Membership.mem (alpha.filter (fun x => x == D.e.inst.zero)) D.e.inst.zero :=
              List.mem_filter.mpr (And.intro h0_mem (beq_self_eq_true _))
            cases hz : alpha.filter (fun x => x == D.e.inst.zero) with
            | nil => rw [hz] at hf; cases hf | cons _ _ => simp
          have hnz_lt : alpha_nz.length + 1 <= c := calc alpha_nz.length + 1
              <= alpha_nz.length + (alpha.filter (fun x => x == D.e.inst.zero)).length := Nat.add_le_add_left hpos _
            _ = alpha.length := (Nat.add_comm _ _).trans hpart.symm
            _ <= c := halpha_le
          omega
        have hM_agree_S : forall x, Membership.mem D.R x -> forall a : Fin D.S.length,
            (D.e.M x (embS a) = D.e.inst.zero <-> D.e.M x s0 = D.e.inst.zero) := fun x hx a => by
          have hxne_a : Ne x (embS a) := fun heq => D.R_disj_S x hx (by rw [heq]; exact List.getElem_mem _)
          have hxne_0 : Ne x s0 := fun heq => D.R_disj_S x hx (by rw [heq]; exact hs0_mem)
          have htw := (iso_isTwin D.iso).mp (twin_delVertex_of_twin G D.v
            (isTwin_trans G (D.S_tw (embS a) (List.getElem_mem _)) (isTwin_symm G (D.S_tw s0 hs0_mem))))
          rw [D.iso.right_inv, D.iso.right_inv] at htw
          have hadj : D.H.adj x (embS a) = D.H.adj x s0 := by
            rw [D.H.symm x (embS a), D.H.symm x s0]; exact htw x hxne_a hxne_0
          rw [D.hrep.2 x (embS a) hxne_a, D.hrep.2 x s0 hxne_0, hadj]
        let dR_zero := D.dR.filter (fun x => D.e.M x s0 == D.e.inst.zero)
        let dR_nz := D.dR.filter (fun x => !(D.e.M x s0 == D.e.inst.zero))
        have hdR_part := list_filter_part_len (fun x => D.e.M x s0 == D.e.inst.zero) D.dR
        have hpow1 := Nat.le_trans (Nat.pow_le_pow_left halpha_le extra.length)
          (Nat.pow_le_pow_right (by omega : 1 <= c) hex_le)
        have hdR0_le : dR_zero.length <= c ^ (k - r) := by
          have hsch := distinct_rows_schema_le D.e.inst D.e.M extra S_cols hex_span alpha [D.e.inst.zero] dR_zero
            (nodup_filter_map (rowVec D.e.M) _ D.dR D.dR_nd) (fun i _ s _ => mem_distinctEntries D.e.inst D.e.M i s)
            (fun i hi s hs => by
              have hf := List.mem_filter.mp hi
              let (Exists.intro a (And.intro _ ha_eq)) := List.mem_map.mp hs; subst ha_eq
              simp [(hM_agree_S i (D.dR_sub i hf.1) a).mpr (beq_iff_eq.mp hf.2)])
          simp only [List.length_singleton, Nat.one_pow, Nat.mul_one] at hsch; exact Nat.le_trans hsch hpow1
        have hdRnz_le : dR_nz.length <= c ^ (k - r) * (c - 1) ^ r := by
          have hsch := distinct_rows_schema_le D.e.inst D.e.M extra S_cols hex_span alpha alpha_nz dR_nz
            (nodup_filter_map (rowVec D.e.M) _ D.dR D.dR_nd) (fun i _ s _ => mem_distinctEntries D.e.inst D.e.M i s)
            (fun i hi s hs => by
              have hf := List.mem_filter.mp hi
              let (Exists.intro a (And.intro _ ha_eq)) := List.mem_map.mp hs; subst ha_eq
              have hnz0 : Ne (D.e.M i s0) D.e.inst.zero := fun hz => by
                have h2 := hf.2; rw [beq_iff_eq.mpr hz] at h2; cases h2
              have hnz : Ne (D.e.M i (embS a)) D.e.inst.zero := fun hz =>
                hnz0 ((hM_agree_S i (D.dR_sub i hf.1) a).mp hz)
              refine List.mem_filter.mpr (And.intro (mem_distinctEntries D.e.inst D.e.M i (embS a)) ?_)
              cases hb : D.e.M i (embS a) == D.e.inst.zero
              . rfl
              . exact False.elim (hnz (beq_iff_eq.mp hb)))
          have hSlen : S_cols.length = r := by simp [S_cols, hcolsD_len]
          exact Nat.le_trans hsch (Nat.mul_le_mul hpow1 (by rw [hSlen]; exact Nat.pow_le_pow_left hanz_le r))
        have hdR_le : D.dR.length <= c ^ (k - r) * ((c - 1) ^ r + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          rw [hdR_part]; have hsum := Nat.add_le_add hdR0_le hdRnz_le
          rw [Nat.add_comm (c ^ (k - r))] at hsum; exact hsum
        have ht_le : D.t <= (c - 1) ^ r + r + 1 := by
          have hS_bound : D.S.length <= (c - 1) ^ r + r := by
            cases hadj0 : G.adj (finSuccAbove D.v (D.iso.invFun s0)) D.v
            . have hD_diag : forall a : Fin D.S.length, Ne (Dsub a a) D.e.inst.zero := fun a => by
                have hda := dagger_of_kCritical hdup hcrit D.v D.he D.iso D.hrep
                  (D.iso.invFun (embS a)) (D.S_tw (embS a) (List.getElem_mem _))
                rw [D.iso.right_inv] at hda; exact hda.2 ((hS_adj_v a).trans hadj0)
              have hD_off : forall a b : Fin D.S.length, Ne a b -> Dsub a b = D.e.inst.zero := fun a b hab =>
                (D.hrep.2 (embS a) (embS b) (fun heq => hab (hembS_inj a b heq))).mpr ((hH_S_adj a b hab).trans hadj0)
              have hSr := diag_nz_matRank_eq D.e.inst Dsub hD_diag hD_off
              dsimp only [r] at *; omega
            . let pCols : Fin D.S.length -> Bool := fun i => decide (Membership.mem colsD i)
              let inCols := (List.finRange D.S.length).filter pCols
              let notInCols := (List.finRange D.S.length).filter (fun i => !(pCols i))
              have hpartS : inCols.length + notInCols.length = D.S.length := by
                simpa [inCols, notInCols, List.length_finRange] using
                  list_filter_complement_len pCols (List.finRange D.S.length)
              have hin_le : inCols.length <= r := by
                have hle := length_le_of_nodup_subset (nodup_filter pCols (List.nodup_finRange D.S.length))
                  (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
                rwa [hcolsD_len] at hle
              have hnot_nd : (notInCols.map (rowVec Dsub)).Nodup := by
                have hinj_row : forall a b : Fin D.S.length, rowVec Dsub a = rowVec Dsub b -> a = b := fun a b hrow =>
                  Classical.byContradiction fun hab => by
                    have hnz_ab : Ne (D.e.M (embS a) (embS b)) D.e.inst.zero :=
                      (represents_adj_true_iff D.hrep (fun heq => hab (hembS_inj a b heq))).mpr
                        ((hH_S_adj a b hab).trans hadj0)
                    have hdb := dagger_of_kCritical hdup hcrit D.v D.he D.iso D.hrep
                      (D.iso.invFun (embS b)) (D.S_tw (embS b) (List.getElem_mem _))
                    rw [D.iso.right_inv] at hdb
                    have hsame := congrFun hrow b; dsimp only [rowVec, Dsub, submatrix] at hsame
                    exact hnz_ab (hsame.trans (hdb.1 ((hS_adj_v b).trans hadj0)))
                exact nodup_map_of_inj hinj_row (nodup_filter _ (List.nodup_finRange D.S.length))
              have hnot_le := distinct_rows_schema_le D.e.inst Dsub [] colsD
                (fun j => by simpa using hcolsD_spec.2.2 j) alpha alpha_nz notInCols hnot_nd
                (fun _ _ _ hs => by cases hs) (fun i hi s hs => by
                  have hnot_mem : Not (Membership.mem colsD i) := fun hmem => by
                    have hf := (List.mem_filter.mp hi).2
                    dsimp only [pCols] at hf; rw [decide_eq_true hmem] at hf; cases hf
                  have his : Ne i s := fun heq => hnot_mem (by rw [heq]; exact hs)
                  have hnz_is : Ne (D.e.M (embS i) (embS s)) D.e.inst.zero :=
                    (represents_adj_true_iff D.hrep (fun heq => his (hembS_inj i s heq))).mpr
                      ((hH_S_adj i s his).trans hadj0)
                  refine List.mem_filter.mpr (And.intro (mem_distinctEntries D.e.inst D.e.M (embS i) (embS s)) ?_)
                  cases hb : D.e.M (embS i) (embS s) == D.e.inst.zero
                  . dsimp only [Dsub, submatrix]; rw [hb]; rfl
                  . exact False.elim (hnz_is (beq_iff_eq.mp hb)))
              simp only [List.length_nil, Nat.pow_zero, Nat.one_mul, hcolsD_len] at hnot_le
              have hnot_le' : notInCols.length <= (c - 1) ^ r := Nat.le_trans hnot_le (Nat.pow_le_pow_left hanz_le r)
              exact by have hsum := Nat.add_le_add hin_le hnot_le'; rw [<- hpartS]; omega
          have := D.S_len; omega
        refine Exists.intro r (And.intro hr_le_k ?_)
        have hn_le1 : n' + 1 <= D.t * (c ^ (k - r) * ((c - 1) ^ r + 1) + 1) := by
          have hadd : n' + 1 = D.R.length + D.t := D.R_len.symm
          have hR_le1 := Nat.le_trans D.R_le_dR_t (Nat.mul_le_mul_right D.t hdR_le)
          rw [hadd, Nat.mul_add, Nat.mul_one, Nat.mul_comm D.t]; omega
        exact Nat.le_trans hn_le1 (Nat.mul_le_mul_right _ ht_le)
      . exact Or.inl (And.intro (Classical.byContradiction fun hlt =>
          htrip ((hasTriplet_iff_three_le_maxTwinClassSize G).mpr (by omega)))
          (thm3_1_no_triplet_n_le hc hrk hcrit htrip))

private theorem add_one_le_pow_two : forall r : Nat, r + 1 <= 2 ^ r
  | 0 => Nat.le_refl 1
  | r + 1 => by
      have ih := add_one_le_pow_two r; have h1 : 1 <= 2 ^ r := Nat.one_le_pow _ _ (by omega)
      rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem thm3_2_c2_arith {k r : Nat} (hr : r <= k) :
    ((2 - 1) ^ r + r + 1) * (2 ^ (k - r) * ((2 - 1) ^ r + 1) + 1) <= 6 * 2 ^ k := by
  rw [show (2 - 1) = 1 from rfl, Nat.one_pow]
  have h1 : 1 + r + 1 <= 2 ^ (r + 1) := by have := add_one_le_pow_two (r + 1); omega
  have h2 : 1 + r + 1 <= 2 * 2 ^ k := Nat.le_trans h1
    (by rw [Nat.pow_succ, Nat.mul_comm _ 2]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hr))
  have h3 : (1 + r + 1) * (2 ^ (k - r) * (1 + 1)) <= 4 * 2 ^ k := calc
      (1 + r + 1) * (2 ^ (k - r) * 2) <= 2 ^ (r + 1) * (2 ^ (k - r) * 2) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (r + 1) * 2 ^ (k - r + 1) := by rw [<- Nat.pow_succ 2 (k - r)]
    _ = 4 * 2 ^ k := by rw [<- Nat.pow_add, show r + 1 + (k - r + 1) = k + 2 by omega, Nat.pow_add, Nat.mul_comm]
  rw [Nat.mul_add, Nat.mul_one]; omega

private theorem thm3_2_c3_arith {c k r : Nat} (hc3 : 3 <= c) (hr : r <= k) :
    ((c - 1) ^ r + r + 1) * (c ^ (k - r) * ((c - 1) ^ r + 1) + 1) <= 6 * (c - 1) ^ (2 * k) := by
  let b := c - 1
  have hb2 : 2 <= b := by omega
  have hcb2 : c <= b ^ 2 := by rw [Nat.pow_two]; have := Nat.mul_le_mul_right b hb2; omega
  have hcpow : c ^ (k - r) <= b ^ (2 * (k - r)) := calc
      c ^ (k - r) <= (b ^ 2) ^ (k - r) := Nat.pow_le_pow_left hcb2 _
    _ = b ^ (2 * (k - r)) := (Nat.pow_mul _ _ _).symm
  have h1le : 1 <= b ^ (2 * k - r) := Nat.one_le_pow _ _ (by omega)
  have hbr : r + 1 <= b ^ r := Nat.le_trans (add_one_le_pow_two r) (Nat.pow_le_pow_left hb2 r)
  have hd : c ^ (k - r) * (b ^ r + 1) + 1 <= 3 * b ^ (2 * k - r) := by
    have hd1 := Nat.mul_le_mul hcpow (by omega : b ^ r + 1 <= 2 * b ^ r)
    have hd2 : b ^ (2 * (k - r)) * (2 * b ^ r) = 2 * b ^ (2 * k - r) := by
      rw [Nat.mul_left_comm, <- Nat.pow_add, show 2 * (k - r) + r = 2 * k - r by omega]
    omega
  calc (b ^ r + r + 1) * (c ^ (k - r) * (b ^ r + 1) + 1)
      <= (2 * b ^ r) * (3 * b ^ (2 * k - r)) := Nat.mul_le_mul (by omega) hd
    _ = 6 * b ^ (2 * k) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (b ^ r) 3, <- Nat.mul_assoc, <- Nat.pow_add,
        show r + (2 * k - r) = 2 * k by omega]

/-- **`Theorem 3.2` (Sharpened `c = 2` and `c >= 3` Branches):**
For `c = 2`, every `Mk`-critical graph has `n <= 6 * 2 ^ k`; for `3 <= c`, `n <= 6 * (c - 1) ^ (2 * k)`. -/
theorem thm3_2_sharp_bound {c k : Nat} (hc2 : 2 <= c) {Mk : MatClass}
    (hc : EntryBound c Mk) (hrk : forall n e, Mk n e -> matRank e.inst e.M <= k)
    (hdup : DuplicationClosed Mk) {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) :
    (c = 2 -> n <= 6 * 2 ^ k) /\ (3 <= c -> n <= 6 * (c - 1) ^ (2 * k)) := by
  have hdag := thm3_2_dagger_bound hc2 hc hrk hdup hcrit
  refine And.intro (fun hc_eq => ?_) (fun hc3 => ?_)
  . subst hc_eq
    cases hdag with
    | inl h => exact Nat.le_trans h.2 (by have h1 : 1 <= 2 ^ k := Nat.one_le_pow _ _ (by omega); omega)
    | inr h => let (Exists.intro r (And.intro hr hn)) := h.2; exact Nat.le_trans hn (thm3_2_c2_arith hr)
  . cases hdag with
    | inl h =>
      have hcb2 : c <= (c - 1) ^ 2 := by
        rw [Nat.pow_two]; have := Nat.mul_le_mul_right (c - 1) (by omega : 2 <= c - 1); omega
      have hcpow : c ^ k <= (c - 1) ^ (2 * k) := calc
          c ^ k <= ((c - 1) ^ 2) ^ k := Nat.pow_le_pow_left hcb2 k
        _ = (c - 1) ^ (2 * k) := (Nat.pow_mul _ _ _).symm
      have h1 : 1 <= (c - 1) ^ (2 * k) := Nat.one_le_pow _ _ (by omega); have := h.2; omega
    | inr h => let (Exists.intro r (And.intro hr hn)) := h.2; exact Nat.le_trans hn (thm3_2_c3_arith hc3 hr)

/-- **`Theorem 3.2` (Explicit Non-Asymptotic Order Bound):** For `2 <= c`, every `Mk`-critical graph
under `EntryBound c Mk`, `matRank <= k`, and `DuplicationClosed Mk` has `n <= 6 * (2 ^ k + (c - 1) ^ (2 * k))`. -/
theorem thm3_2_explicit_bound {c k : Nat} (hc2 : 2 <= c) {Mk : MatClass}
    (hc : EntryBound c Mk) (hrk : forall n e, Mk n e -> matRank e.inst e.M <= k)
    (hdup : DuplicationClosed Mk) {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) :
    n <= 6 * (2 ^ k + (c - 1) ^ (2 * k)) := by
  have hsh := thm3_2_sharp_bound hc2 hc hrk hdup hcrit
  rw [Nat.mul_add]
  by_cases hc_eq : c = 2
  . exact Nat.le_trans (hsh.1 hc_eq) (Nat.le_add_right _ _)
  . exact Nat.le_trans (hsh.2 (by omega)) (Nat.le_add_left _ _)

/-- **`Theorem 3.2` (Finite-Field Specialization):** For any finite field `(F, K)` of order
`q = K.elems.length` (`2 <= q`) and rank `k`, every `k`-critical graph for `mr_F <= k` has
`n <= 6 * (2 ^ k + (q - 1) ^ (2 * k))` (and `q = 2 -> n <= 6 * 2 ^ k`). -/
theorem thm3_2_finite_field {F : Type} (K : FinField F) (k : Nat)
    {n : Nat} {G : FinGraph n} (hcrit : IsKCritical (fixedFieldClass K.toFieldOps k) G) :
    n <= 6 * (2 ^ k + (K.elems.length - 1) ^ (2 * k)) /\ (K.elems.length = 2 -> n <= 6 * 2 ^ k) := by
  have h2q := finField_two_le_elems K
  have hsh := thm3_2_sharp_bound h2q (finField_entryBound K k) (finField_rankBound K k)
    (fixedFieldClass_duplicationClosed K.toFieldOps k) hcrit
  exact And.intro (thm3_2_explicit_bound h2q (finField_entryBound K k) (finField_rankBound K k)
    (fixedFieldClass_duplicationClosed K.toFieldOps k) hcrit) hsh.1

/-- **Corollary (`k = 1`):** Under `DuplicationClosed Mk` and `matRank <= 1`, every `1`-critical graph
has `n <= 4` (and `n <= 2` when `c = 1` without mixing `K_2` and `K_2Bar`). -/
theorem cor_k_eq_1_order_bound {c : Nat} {Mk : MatClass} (hc : EntryBound c Mk)
    (hrk : forall n e, Mk n e -> matRank e.inst e.M <= 1) (hdup : DuplicationClosed Mk)
    (hnonmix : c = 1 -> Not (InGraphClass Mk graphK2 /\ InGraphClass Mk graphK2Bar))
    {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) : n <= 4 := by
  by_cases hc0 : c = 0
  . exact Nat.le_trans (thm3_1_c_eq_0 (by rw [<- hc0]; exact hc) hcrit) (by omega)
  . by_cases hc1 : c = 1
    . exact Nat.le_trans (thm3_1_c_eq_1_nonmix (by rw [<- hc1]; exact hc) hdup (hnonmix hc1) hcrit) (by omega)
    . exact thm3_1_k_eq_1_c_ge_2 hdup hrk hcrit

/-- **Corollary (`k = 2`):** Under `2 <= c`, `DuplicationClosed Mk`, and `matRank <= 2`, every
`2`-critical graph satisfies `4 * n <= (c ^ 2 + 2) ^ 2` and `n <= 6 * (4 + (c - 1) ^ 4)`;
in particular over `GF(2)` (`c = 2`), `n <= 9`. -/
theorem cor_k_eq_2_order_bound {c : Nat} (hc2 : 2 <= c) {Mk : MatClass}
    (hc : EntryBound c Mk) (hrk : forall n e, Mk n e -> matRank e.inst e.M <= 2)
    (hdup : DuplicationClosed Mk) {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) :
    4 * n <= (c ^ 2 + 2) ^ 2 /\ n <= 6 * (4 + (c - 1) ^ 4) /\ (c = 2 -> n <= 9) := by
  have h1 := thm3_1_order_bound hc hrk hdup (fun h => by omega) hcrit
  have h2 := thm3_2_explicit_bound hc2 hc hrk hdup hcrit
  refine And.intro h1 (And.intro (by simpa [show (2 : Nat) ^ 2 = 4 from rfl, show 2 * 2 = 4 from rfl] using h2)
    (fun hc_eq => ?_))
  subst hc_eq; have h1' : 4 * n <= 36 := h1; omega


/-! ## Section 4: `Remark 4.1` (Four Tightening Remarks & Finite-Field Separation) -/

/-- Canonical homomorphism embedding `Nat` into the additive group of `(F, K)`. -/
def natCastField {F : Type} (K : FieldOps F) : Nat -> F
  | 0 => K.zero
  | m + 1 => K.add (natCastField K m) K.one

private theorem inSpan_coord_zero {F : Type} (K : FieldOps F) {n : Nat} (i : Fin n) :
    forall (vs : List (Fin n -> F)), (forall v, Membership.mem vs v -> v i = K.zero) ->
      forall w, InSpan K vs w -> w i = K.zero
  | [], _, w, hw => by rw [inSpan_nil_eq_zero K hw]; rfl
  | v :: vs, hv, w, hw => by
      let (Exists.intro a (Exists.intro r (And.intro hr heq))) := (inSpan_cons_iff K v vs w).mp hw
      have hi := congrFun heq i; dsimp only [vecAdd, vecScale] at hi
      rw [hv v List.mem_cons_self, inSpan_coord_zero K i vs (fun u hu => hv u (List.mem_cons_of_mem _ hu)) r hr,
        K.mul_zero, K.zero_add] at hi
      exact hi

private theorem linIndep_diag_nz {F : Type} (K : FieldOps F) {n : Nat} (M : Mat F n n) :
    forall xs : List (Fin n), xs.Nodup ->
      (forall s, Membership.mem xs s -> Ne (M s s) K.zero) ->
      (forall s t, Membership.mem xs s -> Membership.mem xs t -> Ne s t -> M s t = K.zero) ->
      LinIndep K (xs.map (colVec M))
  | [], _, _, _ => LinIndep.nil
  | j :: js, hnd, hdiag, hoff => by
      rw [List.nodup_cons] at hnd; rw [List.map_cons]
      refine LinIndep.cons _ _ (fun hsp => hdiag j List.mem_cons_self ?_)
        (linIndep_diag_nz K M js hnd.2 (fun s hs => hdiag s (List.mem_cons_of_mem _ hs))
          (fun s t hs ht => hoff s t (List.mem_cons_of_mem _ hs) (List.mem_cons_of_mem _ ht)))
      exact inSpan_coord_zero K j (js.map (colVec M)) (fun v hv => by
        let (Exists.intro s (And.intro hs hvs)) := List.mem_map.mp hv; subst hvs
        exact hoff j s List.mem_cons_self (List.mem_cons_of_mem _ hs) (fun h => hnd.1 (by rw [h]; exact hs)))
        (colVec M j) hsp

/-- **Remark 4.1 (Item 1 -- Independent Twin-Class Bound):** Deleting `v`, any `Nodup` list `S`
of independent twins of `v` has `S.length <= k` (so an independent twin class has size `<= k + 1`),
and at equality `S.length = k`, no two non-neighbors of `v` outside `S` can be adjacent. -/
theorem remark4_1_indep_twin_bound {k : Nat} {Mk : MatClass} (hdup : DuplicationClosed Mk)
    (hrk : forall n e, Mk n e -> matRank e.inst e.M <= k) {n' : Nat} {G : FinGraph (n' + 1)}
    (hcrit : IsKCritical Mk G) (v : Fin (n' + 1)) {e : FieldMatrix n'} (he : Mk n' e)
    {H : FinGraph n'} (iso : FinGraphIso (delVertex G v) H) (hrep : Represents e.inst e.M H)
    (S : List (Fin n')) (hS_nd : S.Nodup)
    (hS : forall s, Membership.mem S s ->
      IsTwin G (finSuccAbove v (iso.invFun s)) v /\ G.adj (finSuccAbove v (iso.invFun s)) v = false) :
    S.length <= k /\ (S.length = k -> forall x y : Fin n', Not (Membership.mem S x) ->
      Not (Membership.mem S y) -> Ne x y ->
      G.adj (finSuccAbove v (iso.invFun x)) v = false ->
      G.adj (finSuccAbove v (iso.invFun y)) v = false -> H.adj x y = false) := by
  have hzero_adj : forall a s, Membership.mem S s -> Ne a s ->
      G.adj (finSuccAbove v (iso.invFun a)) v = false -> e.M a s = e.inst.zero := fun a s hs has ha0 => by
    have h1 : H.adj a s = (delVertex G v).adj (iso.invFun a) (iso.invFun s) := by
      have hm := iso.map_adj (iso.invFun a) (iso.invFun s); rwa [iso.right_inv, iso.right_inv] at hm
    have hne : Ne (finSuccAbove v (iso.invFun a)) (finSuccAbove v (iso.invFun s)) := fun h => has (by
      have h2 := congrArg iso.toFun (finSuccAbove_inj v h); rwa [iso.right_inv, iso.right_inv] at h2)
    have hH : H.adj a s = false := by
      rw [h1]; dsimp only [delVertex]; rw [G.symm, (hS s hs).1 _ hne (finSuccAbove_ne v _), G.symm]; exact ha0
    exact (hrep.2 a s has).mpr hH
  have hS_li : LinIndep e.inst (S.map (colVec e.M)) := linIndep_diag_nz e.inst e.M S hS_nd
    (fun s hs => by
      have hda := dagger_of_kCritical hdup hcrit v he iso hrep (iso.invFun s) (hS s hs).1
      rw [iso.right_inv] at hda; exact hda.2 (hS s hs).2)
    (fun s t hs ht hst => hzero_adj s t ht hst (hS s hs).2)
  refine And.intro (Nat.le_trans (linIndep_cols_length_le_matRank e.inst e.M S hS_li) (hrk n' e he))
    (fun hSk x y hx hy hxy hx0 _ => Classical.byContradiction fun hHad => ?_)
  have hHad' : H.adj x y = true := by cases hb : H.adj x y <;> simp_all
  have hli_y : LinIndep e.inst ((y :: S).map (colVec e.M)) := by
    rw [List.map_cons]
    refine LinIndep.cons _ _ (fun hsp => ?_) hS_li
    have hz_xy := inSpan_coord_zero e.inst x (S.map (colVec e.M)) (fun w hw => by
      let (Exists.intro s (And.intro hs hws)) := List.mem_map.mp hw; subst hws
      exact hzero_adj x s hs (fun h => hx (by rw [h]; exact hs)) hx0) (colVec e.M y) hsp
    exact (represents_adj_true_iff hrep hxy).mpr hHad' hz_xy
  have hle := linIndep_cols_length_le_matRank e.inst e.M (y :: S) hli_y
  have hrkM := hrk n' e he; simp only [List.length_cons] at hle; omega

/-- Symmetric zero-diagonal matrix `a * (J_m - I_m)` over `(F, K)`. -/
def matCliqueZeroDiag {F : Type} (K : FieldOps F) (a : F) (m : Nat) : Mat F m m :=
  fun i j => if i = j then K.zero else a

private theorem inSpan_clique_coord_eq {F : Type} (K : FieldOps F) (a : F) (r : Nat) (i : Fin r) :
    forall rs : List (Fin r), Not (Membership.mem rs i) -> forall w,
      InSpan K (rs.map (fun j : Fin r => rowVec (matCliqueZeroDiag K a (r + 1)) j.succ)) w ->
      w i.succ = w 0
  | [], _, w, hw => by rw [inSpan_nil_eq_zero K hw]; rfl
  | l :: js, hni, w, hw => by
      let (Exists.intro c (Exists.intro w' (And.intro hw' heq))) := (inSpan_cons_iff K _ _ w).mp hw
      have hli : Ne l.succ i.succ := fun h => hni (by rw [Fin.succ_inj.mp h]; exact List.mem_cons_self)
      have h1 := congrFun heq i.succ; have h2 := congrFun heq 0
      dsimp only [vecAdd, vecScale, rowVec, matCliqueZeroDiag] at h1 h2
      simp only [hli, (Fin.succ_ne_zero l), ite_false] at h1 h2
      rw [h1, h2, inSpan_clique_coord_eq K a r i js (fun h => hni (List.mem_cons_of_mem _ h)) w' hw']

private def sumNegRows {F : Type} (K : FieldOps F) (a : F) (r : Nat) : List (Fin r) -> (Fin (r + 1) -> F)
  | [] => vecZero K (r + 1)
  | l :: js => vecAdd K (vecScale K (K.neg K.one) (rowVec (matCliqueZeroDiag K a (r + 1)) l.succ))
      (sumNegRows K a r js)

private theorem inSpan_sumNegRows {F : Type} (K : FieldOps F) (a : F) (r : Nat) :
    forall rs : List (Fin r),
      InSpan K (rs.map (fun j : Fin r => rowVec (matCliqueZeroDiag K a (r + 1)) j.succ)) (sumNegRows K a r rs)
  | [] => by constructor
  | _ :: js => (inSpan_cons_iff K _ _ _).mpr
      (Exists.intro (K.neg K.one) (Exists.intro (sumNegRows K a r js) (And.intro (inSpan_sumNegRows K a r js) rfl)))

/-- **Remark 4.1 (Item 2 -- `q = 2` Clique Diagonal & Characteristic):** Row `0` of `a * (J_{r+1} - I_{r+1})`
(`a != 0`) lies in the span of rows `1..r` iff `natCastField K r = K.zero` (i.e. `char(F) | r`). -/
theorem remark4_1_clique_c2_char {F : Type} (K : FieldOps F) (a : F) (ha : Ne a K.zero) (r : Nat) (hr : 1 <= r) :
    InSpan K ((List.finRange r).map (fun j : Fin r => rowVec (matCliqueZeroDiag K a (r + 1)) j.succ))
      (rowVec (matCliqueZeroDiag K a (r + 1)) 0) <-> natCastField K r = K.zero := by
  let M := matCliqueZeroDiag K a (r + 1)
  have hneg_zero : K.neg K.zero = K.zero := by have h := K.add_neg K.zero; rwa [K.zero_add] at h
  have hadd_mul : forall x y z : F, K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := fun x y z => by
    rw [K.mul_comm, K.left_distrib, K.mul_comm z x, K.mul_comm z y]
  have hcancel : forall u x y : F, K.add u x = K.add u y -> x = y := fun u x y h => by
    have := congrArg (K.add (K.neg u)) h
    rwa [<- K.add_assoc, <- K.add_assoc, K.neg_add, K.zero_add, K.zero_add] at this
  have hneg_mul : forall x y : F, K.neg (K.mul x y) = K.mul (K.neg x) y := fun x y =>
    hcancel (K.mul x y) _ _ (by rw [K.add_neg, <- hadd_mul, K.add_neg, K.zero_mul])
  have hstep : forall m : Nat, K.add (K.mul (K.neg K.one) a) (K.neg (K.mul (natCastField K m) a)) =
      K.neg (K.mul (natCastField K (m + 1)) a) := fun m => by
    rw [<- hneg_mul, K.one_mul, show natCastField K (m + 1) = K.add (natCastField K m) K.one from rfl,
      hadd_mul, K.one_mul]
    exact hcancel (K.add (K.mul (natCastField K m) a) a) _ _ (by
      rw [K.add_neg, K.add_assoc, <- K.add_assoc a, K.add_neg, K.zero_add, K.add_neg])
  constructor
  . intro hsp
    have hgo : forall rs : List (Fin r), rs.Nodup -> forall (m : Nat) (w : Fin (r + 1) -> F),
        InSpan K (rs.map (fun j : Fin r => rowVec M j.succ)) w -> w 0 = K.mul (natCastField K m) a ->
        (forall j, Membership.mem rs j -> w j.succ = K.mul (natCastField K (m + 1)) a) ->
        natCastField K (m + rs.length) = K.zero := by
      intro rs; induction rs with
      | nil =>
          intro _ m w hw hw0 _; rw [inSpan_nil_eq_zero K hw] at hw0
          cases (K.mul_eq_zero_iff (natCastField K m) a).mp hw0.symm with
          | inl hz => exact hz | inr ha0 => exact False.elim (ha ha0)
      | cons l js ih =>
          intro hnd m w hw hw0 hwj; rw [List.nodup_cons] at hnd
          let (Exists.intro c (Exists.intro w' (And.intro hw' heq))) := (inSpan_cons_iff K _ _ w).mp hw
          have hl_eq : w l.succ = w' 0 := by
            have h1 := congrFun heq l.succ; dsimp only [vecAdd, vecScale, rowVec, M, matCliqueZeroDiag] at h1
            simp only [ite_true, K.mul_zero, K.zero_add] at h1
            rw [h1]; exact inSpan_clique_coord_eq K a r l js hnd.1 w' hw'
          have hw'0 : w' 0 = K.mul (natCastField K (m + 1)) a := hl_eq.symm.trans (hwj l List.mem_cons_self)
          have h0_eq : K.mul (natCastField K m) a = K.add (K.mul c a) (K.mul (natCastField K (m + 1)) a) := by
            have h1 := congrFun heq 0; dsimp only [vecAdd, vecScale, rowVec, M, matCliqueZeroDiag] at h1
            simp only [Fin.succ_ne_zero l, ite_false] at h1; rw [hw0, hw'0] at h1; exact h1
          have hw'j : forall j, Membership.mem js j -> w' j.succ = K.mul (natCastField K (m + 2)) a := fun j hj => by
            have h1 := congrFun heq j.succ; dsimp only [vecAdd, vecScale, rowVec, M, matCliqueZeroDiag] at h1
            simp only [show Ne l.succ j.succ from fun h =>
              hnd.1 (by rw [Fin.succ_inj.mp h]; exact hj), ite_false] at h1
            have hm2 : K.add (K.mul c a) (K.mul (natCastField K (m + 2)) a) = K.mul (natCastField K (m + 1)) a := by
              rw [show natCastField K (m + 2) = K.add (natCastField K (m + 1)) K.one from rfl, hadd_mul, K.one_mul,
                <- K.add_assoc, <- h0_eq,
                show natCastField K (m + 1) = K.add (natCastField K m) K.one from rfl, hadd_mul, K.one_mul]
            exact hcancel (K.mul c a) _ _ (h1.symm.trans ((hwj j (List.mem_cons_of_mem _ hj)).trans hm2.symm))
          rw [show m + (l :: js).length = (m + 1) + js.length by simp only [List.length_cons]; omega]
          exact ih hnd.2 (m + 1) w' hw' hw'0 hw'j
    simpa [List.length_finRange] using hgo (List.finRange r) (List.nodup_finRange r) 0 (rowVec M 0) hsp
      (by simp [rowVec, M, matCliqueZeroDiag, natCastField, K.zero_mul])
      (fun j _ => by
        simp [rowVec, M, matCliqueZeroDiag, (Fin.succ_ne_zero j).symm, natCastField, K.zero_add, K.one_mul])
  . intro hchar
    have heval0 : forall rs : List (Fin r), sumNegRows K a r rs 0 = K.neg (K.mul (natCastField K rs.length) a) := by
      intro rs; induction rs with
      | nil => simp [sumNegRows, vecZero, natCastField, K.zero_mul, hneg_zero]
      | cons l js ih =>
          dsimp only [sumNegRows, vecAdd, vecScale, rowVec, matCliqueZeroDiag]
          simp only [eq_false (Fin.succ_ne_zero l), ite_false]; rw [ih]; exact hstep js.length
    have heval_mem : forall rs : List (Fin r), rs.Nodup -> forall i : Fin r, Membership.mem rs i ->
        sumNegRows K a r rs i.succ = K.neg (K.mul (natCastField K (rs.length - 1)) a) := by
      intro rs; induction rs with
      | nil => intro _ _ hi; cases hi
      | cons l js ih =>
          intro hnd i hi; rw [List.nodup_cons] at hnd
          dsimp only [sumNegRows, vecAdd, vecScale, rowVec, matCliqueZeroDiag]
          by_cases hil : l = i
          . subst hil; simp only [ite_true, K.mul_zero, K.zero_add]
            rw [inSpan_clique_coord_eq K a r l js hnd.1 _ (inSpan_sumNegRows K a r js), heval0 js]; rfl
          . have hij : Membership.mem js i := (List.mem_cons.mp hi).resolve_left (Ne.symm hil)
            have hj_pos : 1 <= js.length := by cases js with | nil => cases hij | cons _ _ => simp
            simp only [eq_false (fun h => hil (Fin.succ_inj.mp h)), ite_false]
            rw [ih hnd.2 i hij, show (l :: js).length - 1 = (js.length - 1) + 1 by simp; omega]
            exact hstep (js.length - 1)
    have heq0 : sumNegRows K a r (List.finRange r) = rowVec M 0 := funext fun x => match x with
      | Fin.mk 0 _ => by
          simp [heval0, List.length_finRange, hchar, K.zero_mul, hneg_zero, rowVec, M, matCliqueZeroDiag]
      | Fin.mk (k + 1) hx => by
          have hadd1 : natCastField K r = K.add (natCastField K (r - 1)) K.one := by
            cases r with | zero => omega | succ _ => rfl
          have hneg_r1 : K.neg (natCastField K (r - 1)) = K.one :=
            hcancel (natCastField K (r - 1)) _ _ (by rw [K.add_neg, <- hadd1, hchar])
          rw [show (Fin.mk (k + 1) hx : Fin (r + 1)) = (Fin.mk k (by omega) : Fin r).succ from rfl,
            heval_mem (List.finRange r) (List.nodup_finRange r) (Fin.mk k (by omega)) (List.mem_finRange _),
            List.length_finRange, hneg_mul, hneg_r1, K.one_mul]
          dsimp only [rowVec, M, matCliqueZeroDiag]
          simp only [eq_false ((Fin.succ_ne_zero (Fin.mk k (by omega) : Fin r)).symm), ite_false]
    exact by rw [<- heq0]; exact inSpan_sumNegRows K a r (List.finRange r)

/-- **Remark 4.1 (Item 3 -- General `f(r, c)` Tightening Schema):** Any improved bound `t - 1 <= f r c`
on the maximum twin-class remainder yields `n <= (f r c + 1) * (c ^ (k - r) * ((c - 1) ^ r + 1) + 1)`
whenever `t` and `dR` obey `(ddagger)`'s non-twin factor bound. -/
theorem remark4_1_tight_f_bound (c k r t dR n : Nat) (f : Nat -> Nat -> Nat)
    (ht : t <= f r c + 1) (hdR : dR <= c ^ (k - r) * ((c - 1) ^ r + 1))
    (hn : n <= (dR + 1) * t) :
    n <= (f r c + 1) * (c ^ (k - r) * ((c - 1) ^ r + 1) + 1) :=
  Nat.le_trans hn (by rw [Nat.mul_comm]; exact Nat.mul_le_mul ht (Nat.add_le_add_right hdR 1))

/-- **Remark 4.1 (Item 4 -- `F_q` Exponential-vs-Polynomial Separation at `q = 2`):**
For `k >= 5`, `Theorem 3.2`'s linear-in-`2 ^ k` bound (`6 * 2 ^ k`) strictly beats `Theorem 3.1`'s
quadratic-in-`2 ^ k` bound (`(2 ^ k + 2) ^ 2 / 4`, i.e., `24 * 2 ^ k < (2 ^ k + 2) ^ 2`). -/
theorem remark4_1_fq_growth_separation {k : Nat} (hk : 5 <= k) :
    4 * (6 * 2 ^ k) < (2 ^ k + 2) ^ 2 := by
  have h32 : 32 <= 2 ^ k := Nat.le_trans (by decide : 32 <= 2 ^ 5) (Nat.pow_le_pow_right (by omega) hk)
  have hmul : 20 * 2 ^ k < 2 ^ k * 2 ^ k := by
    have := Nat.mul_le_mul_right (2 ^ k) h32; omega
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

end PNP.DingK06
