/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Roy06TwoSatGraphCore

/-!
# Fault-Tolerant 2-SAT: `delta*-2-SAT in P` and `delta(1, s)` Hardness (`Roy 2006`)

Zero-Mathlib (`ml = 0`, `R = 0`) formalization of Sections 4.1.4 and 4.1.3 of Amitabha Roy,
*"Fault Tolerant Boolean Satisfiability"* (*Journal of Artificial Intelligence Research* **25**,
pp. 503-527, 2006, `doi:10.1613/jair.1914`), building on `PNP.Roy06TwoSatGraphCore`.

## Main Components

1. **All-Degree `delta*-2-SAT in P` (`Section 4.1.4`, `Lemmas 4.13-4.14`, `Theorem 4.15`):**
   - Necessity of no length-2 simple path (`Lemma 4.13`), isolated 2-cycle plus bipartite `(R, B)`
     decomposition and stable set (`Lemma 4.14`), and poly-time decider `checkDeltaStarTwoSatB`.
2. **Hardness of `delta(1, s)-2-SAT` for `s >= 2` (`Section 4.1.3`, `Theorem 4.12`):**
   - Distinct-variable `(s + 1)`-SAT padding from 3-SAT (`pad3SATToDistinct`) and the
     `z_i / alpha_{i, j, k}` implication-chain gadget proving `NP`-completeness of
     `delta(1, s)-2-SAT` for every `s >= 2`.
-/

set_option autoImplicit false

namespace PNP.Roy06

open PNP.MakinoOno12
open PNP.BussK14

/-! ## Section 1: `delta*-2-SAT in P` (`Section 4.1.4`, `Lemmas 4.13-4.14`, `Theorem 4.15`) -/

/-- Absence of any simple path of length `2` in `G(phi)` (`Lemma 4.13`). -/
def NoLen2SimplePath {n : Nat} (phi : TwoCNF n) : Prop :=
  forall l1 l2 l3 : Lit2 n, Not (IsSimpleLen2Path phi l1 l2 l3)

/-- Boolean check for `NoLen2SimplePath phi`. -/
def noLen2SimplePathB {n : Nat} (phi : TwoCNF n) : Bool :=
  (allLits n).all fun l1 =>
    (allLits n).all fun l2 =>
      (allLits n).all fun l3 => !(isSimpleLen2PathB phi l1 l2 l3)

/-- Soundness and completeness of `noLen2SimplePathB`. -/
theorem noLen2SimplePathB_eq_true_iff {n : Nat} (phi : TwoCNF n) :
    noLen2SimplePathB phi = true <-> NoLen2SimplePath phi := by
  dsimp only [noLen2SimplePathB, NoLen2SimplePath]
  simp only [List.all_eq_true]
  constructor
  . intro hall l1 l2 l3 hsp
    have h := hall l1 (mem_allLits l1) l2 (mem_allLits l2) l3 (mem_allLits l3)
    rw [(isSimpleLen2PathB_eq_true_iff phi l1 l2 l3).mpr hsp] at h; cases h
  . intro hnl l1 _ l2 _ l3 _
    cases hb : isSimpleLen2PathB phi l1 l2 l3
    . rfl
    . exact absurd ((isSimpleLen2PathB_eq_true_iff phi l1 l2 l3).mp hb) (hnl l1 l2 l3)

/-- **Lemma 4.13 (`Roy06`, p. 519):** if a non-tautological 2-SAT formula `phi` has a
`delta^2(1, 1)`-model (in particular, a `delta*`-model), then `G(phi)` contains no simple
path of length `2`. -/
theorem lemma4_13_no_len2_simple_path {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut)
    {X : BoolVec n} (hd2 : IsDeltaK 1 1 2 (modOfTwo phi) X) :
    NoLen2SimplePath phi := by
  have hd1 : IsDelta11Model (modOfTwo phi) X :=
    (isDelta11Model_iff_deltaRS (modOfTwo phi) X).mpr ((isDeltaK_one_iff 1 1 _ X).mp hd2.1)
  have hnc : NoContraPath phi := lemma4_2_no_contra_path phi (Exists.intro X hd1)
  intro l1 l2 l3 hsp
  have hl1F : l1.eval X = false := (((lemma4_3_char hnt hnc X).mp hd1).2.1 l1 l2 l3 hsp).1
  match hd2.2 (singleMask l1.var) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
  | Exists.intro R (And.intro hR (And.intro hdisj hY)) =>
    have hYd1 : IsDelta11Model (modOfTwo phi) (flipMask (flipMask X (singleMask l1.var)) R) :=
      (isDelta11Model_iff_deltaRS _ _).mpr ((isDeltaK_one_iff 1 1 _ _).mp hY)
    have hl1F' : l1.eval (flipMask (flipMask X (singleMask l1.var)) R) = false :=
      (((lemma4_3_char hnt hnc _).mp hYd1).2.1 l1 l2 l3 hsp).1
    have hkeep := (disjointMask_iff_kept_flipped X (singleMask l1.var) R).mp hdisj
      l1.var (by simp [singleMask])
    have hl1T' : l1.eval (flipMask (flipMask X (singleMask l1.var)) R) = true := by
      cases l1 with
      | mk v p =>
        dsimp only [Lit2.eval] at hl1F
        dsimp only [Lit2.eval]
        dsimp only at hkeep
        rw [hkeep]
        cases p <;> cases hXv : X v <;> (try rw [hXv] at hl1F) <;>
          (try simp at hl1F) <;> simp
    rw [hl1T'] at hl1F'; cases hl1F'

/-- Unique 2-cycle partner of `l` in `G(phi)`, if one exists. -/
def twoCyclePartnerB {n : Nat} (phi : TwoCNF n) (l : Lit2 n) : Option (Lit2 n) :=
  (allLits n).find? (fun w => (w != l) && hasEdgeB phi l w && hasEdgeB phi w l)

private theorem twoCycle_unique_neighbor {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut)
    (hnc : NoContraPath phi) (hnl2 : NoLen2SimplePath phi)
    {u v : Lit2 n} (huv1 : HasEdge phi u v) (huv2 : HasEdge phi v u) :
    (forall w : Lit2 n, HasEdge phi u w -> w = v) /\
      (forall w : Lit2 n, HasEdge phi w u -> w = v) := by
  have huv_ne : Not (u = v.neg) := fun h => hnc v.neg
    (Reach.step (by rw [h.symm]; exact huv1) (by rw [Lit2.neg_neg]; exact Reach.refl v))
  have hvu_var : Not (v.var = u.var) := Ne.symm (hasEdge_var_ne_of_nonTaut hnt huv1 huv_ne)
  constructor
  . intro w huw
    apply Classical.byContradiction
    intro hne
    have huw_ne : Not (u = w.neg) := fun h => hnc w.neg
      (Reach.step (by rw [h.symm]; exact huw) (by rw [Lit2.neg_neg]; exact Reach.refl w))
    have huw_var : Not (u.var = w.var) := hasEdge_var_ne_of_nonTaut hnt huw huw_ne
    have hvw_var : Not (v.var = w.var) := fun h => by
      cases Lit2.var_eq_iff.mp h with
      | inl heq => exact hne heq.symm
      | inr hneg =>
        exact hnc v (Reach.step huv2 (Reach.step huw (by rw [hneg, Lit2.neg_neg]; exact Reach.refl w)))
    exact hnl2 v u w (And.intro huv2 (And.intro huw (And.intro hvu_var (And.intro huw_var hvw_var))))
  . intro w hwu
    apply Classical.byContradiction
    intro hne
    have hwu_ne : Not (w = u.neg) := fun h => hnc u.neg
      (Reach.step (by rw [h.symm]; exact hwu) (by rw [Lit2.neg_neg]; exact Reach.refl u))
    have hwu_var : Not (w.var = u.var) := hasEdge_var_ne_of_nonTaut hnt hwu hwu_ne
    have hwv_var : Not (w.var = v.var) := fun h => by
      cases Lit2.var_eq_iff.mp h with
      | inl heq => exact hne heq
      | inr hneg =>
        exact hnc w (Reach.step hwu (Reach.step huv1 (by rw [hneg, Lit2.neg_neg]; exact Reach.refl v)))
    exact hnl2 w u v (And.intro hwu (And.intro huv1
      (And.intro hwu_var (And.intro (Ne.symm hvu_var) hwv_var))))

private theorem twoCyclePartnerB_eq_some_iff {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut)
    (hnc : NoContraPath phi) (hnl2 : NoLen2SimplePath phi) (u v : Lit2 n) :
    twoCyclePartnerB phi u = some v <-> (HasEdge phi u v /\ HasEdge phi v u) := by
  constructor
  . intro hs
    have hf := List.find?_some hs
    simp only [Bool.and_eq_true] at hf
    exact And.intro hf.1.2 hf.2
  . intro hed
    have hne : Not (v = u) := fun h => by
      rw [h] at hed
      have hv := hasEdge_var_ne_of_nonTaut hnt hed.1 (fun h2 =>
        hnc u (Reach.step hed.1 (by rw [h2.symm]; exact Reach.refl u)))
      exact hv rfl
    cases hfp : twoCyclePartnerB phi u with
    | none =>
      have hnone := List.find?_eq_none.mp hfp v (mem_allLits v)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hnone
      exact absurd (And.intro (And.intro hne hed.1) hed.2) hnone
    | some w =>
      have hw := List.find?_some hfp
      simp only [Bool.and_eq_true] at hw
      have hw_eq := (twoCycle_unique_neighbor hnt hnc hnl2 hed.1 hed.2).1 w hw.1.2
      rw [hw_eq]

private theorem not_twoCycle_bipartite {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut)
    (hnc : NoContraPath phi) (hnl2 : NoLen2SimplePath phi)
    {l : Lit2 n} (htc : twoCyclePartnerB phi l = none)
    (hin : HasInEdge phi l) (hout : HasOutEdge phi l) : False := by
  match hasInEdge_iff.mp hin, hasOutEdge_iff.mp hout with
  | Exists.intro a ha, Exists.intro b hb =>
    have hal_ne : Not (a = l.neg) := fun h => hnc l.neg
      (Reach.step (by rw [h.symm]; exact ha) (by rw [Lit2.neg_neg]; exact Reach.refl l))
    have hlb_ne : Not (l = b.neg) := fun h => hnc b.neg
      (Reach.step (by rw [h.symm]; exact hb) (by rw [Lit2.neg_neg]; exact Reach.refl b))
    have hva : Not (a.var = l.var) := hasEdge_var_ne_of_nonTaut hnt ha hal_ne
    have hvb : Not (l.var = b.var) := hasEdge_var_ne_of_nonTaut hnt hb hlb_ne
    have hab : Not (a.var = b.var) := fun h => by
      cases Lit2.var_eq_iff.mp h with
      | inl heq =>
        rw [heq] at ha
        have hsome := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 l b).mpr (And.intro hb ha)
        rw [htc] at hsome; cases hsome
      | inr hneg =>
        exact hnc a (Reach.step ha (Reach.step hb (by rw [hneg, Lit2.neg_neg]; exact Reach.refl b)))
    exact hnl2 a l b (And.intro ha (And.intro hb (And.intro hva (And.intro hvb hab))))

/-- Canonical `delta*(1, 1)`-model witness `Y0` constructed for any `2-SAT` formula passing
`Lemma 4.1`, `Lemma 4.2`, and `Lemma 4.13`. -/
def deltaStarTwoWitness {n : Nat} (phi : TwoCNF n) : BoolVec n :=
  fun x =>
    let px : Lit2 n := { var := x, pos := true }
    match twoCyclePartnerB phi px with
    | some w => if x.val < w.var.val then false else !(w.pos)
    | none => if activeSourceB phi px then false else true

/-- Explicit stable set `C` containing `deltaStarTwoWitness phi` (`Lemma 4.14`):
every 2-cycle maintains equal truth values on its twin pair, and at most one non-2-cycle
active source literal in `R` is set `true` (equivalently at most one sink in `B` is `false`). -/
def deltaStarTwoStableSet {n : Nat} (phi : TwoCNF n) : ModelSet n :=
  fun Y =>
    (forall u v : Lit2 n, HasEdge phi u v -> HasEdge phi v u -> u.eval Y = v.eval Y) /\
    ((allLits n).countP (fun l => activeSourceB phi l && l.eval Y) <= 1)

private theorem twoCyclePartnerB_symm {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut)
    (hnc : NoContraPath phi) (hnl2 : NoLen2SimplePath phi) {x : Fin n} {w : Lit2 n}
    (hs : twoCyclePartnerB phi { var := x, pos := true } = some w) :
    Not (w.var = x) /\
      twoCyclePartnerB phi { var := w.var, pos := true } =
        some { var := x, pos := w.pos } := by
  have hed := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 _ w).mp hs
  have hne_neg : Not ({ var := x, pos := true } = w.neg) := fun h =>
    hnc w.neg (Reach.step (by rw [h.symm]; exact hed.1) (by rw [Lit2.neg_neg]; exact Reach.refl w))
  have hne_var : Not (x = w.var) := hasEdge_var_ne_of_nonTaut hnt hed.1 hne_neg
  refine And.intro (Ne.symm hne_var) ?_
  cases hw : w with
  | mk y pw =>
    rw [hw] at hed
    cases pw
    . have hed' : HasEdge phi { var := y, pos := true } { var := x, pos := false } /\
          HasEdge phi { var := x, pos := false } { var := y, pos := true } := by
        have h1 : HasEdge phi ({ var := y, pos := false } : Lit2 n).neg
            ({ var := x, pos := true } : Lit2 n).neg := hasEdge_contrapositive.mp hed.1
        have h2 : HasEdge phi ({ var := x, pos := true } : Lit2 n).neg
            ({ var := y, pos := false } : Lit2 n).neg := hasEdge_contrapositive.mp hed.2
        exact And.intro h1 h2
      exact (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 _ _).mpr hed'
    . have hed' : HasEdge phi { var := y, pos := true } { var := x, pos := true } /\
          HasEdge phi { var := x, pos := true } { var := y, pos := true } :=
        And.intro hed.2 hed.1
      exact (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 _ _).mpr hed'

private theorem twoCycle_eval_witness {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut)
    (hnc : NoContraPath phi) (hnl2 : NoLen2SimplePath phi) {u v : Lit2 n}
    (h1 : HasEdge phi u v) (h2 : HasEdge phi v u) :
    u.eval (deltaStarTwoWitness phi) = v.eval (deltaStarTwoWitness phi) := by
  have heq_pos : forall a b : Lit2 n, HasEdge phi a b -> HasEdge phi b a ->
      a.pos = true -> a.eval (deltaStarTwoWitness phi) = b.eval (deltaStarTwoWitness phi) := by
    intro a b ha1 ha2 hap
    have ha_eq : a = { var := a.var, pos := true } := Lit2.ext rfl hap
    have hs1 : twoCyclePartnerB phi { var := a.var, pos := true } = some b :=
      (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 _ _).mpr (by rw [ha_eq.symm]; exact And.intro ha1 ha2)
    have hsym := twoCyclePartnerB_symm hnt hnc hnl2 hs1
    have hne : Not (b.var = a.var) := hsym.1
    have hs2 := hsym.2
    dsimp only [Lit2.eval, deltaStarTwoWitness]
    simp only [hap, ite_true, hs1, hs2]
    by_cases hlt : a.var.val < b.var.val
    . have hnlt : Not (b.var.val < a.var.val) := by omega
      simp only [hlt, ite_true, hnlt, ite_false]
      cases b.pos <;> simp
    . have hlt2 : b.var.val < a.var.val := by
        have hnv : Not (a.var.val = b.var.val) := fun h => hne (Fin.ext h.symm)
        omega
      simp only [hlt, ite_false, hlt2, ite_true]
      cases b.pos <;> simp
  cases hu : u.pos
  . have hv_neg : HasEdge phi u.neg v.neg /\ HasEdge phi v.neg u.neg :=
      And.intro (hasEdge_contrapositive.mp h2) (hasEdge_contrapositive.mp h1)
    have hpos := heq_pos u.neg v.neg hv_neg.1 hv_neg.2 (by simp [hu])
    simp only [Lit2.eval_neg] at hpos
    cases hu' : u.eval (deltaStarTwoWitness phi) <;> cases hv' : v.eval (deltaStarTwoWitness phi)
    . rfl
    . rw [hu', hv'] at hpos; cases hpos
    . rw [hu', hv'] at hpos; cases hpos
    . rfl
  . exact heq_pos u v h1 h2 hu

private theorem twoCyclePartnerB_none_of_activeSource {n : Nat} {phi : TwoCNF n}
    (hnt : phi.NonTaut) (hnc : NoContraPath phi) (hnl2 : NoLen2SimplePath phi)
    {l : Lit2 n} (hs : ActiveSource phi l) :
    twoCyclePartnerB phi { var := l.var, pos := true } = none := by
  cases htc : twoCyclePartnerB phi { var := l.var, pos := true } with
  | none => rfl
  | some w =>
    exfalso
    have hed := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 _ w).mp htc
    dsimp only [ActiveSource, activeSourceB] at hs
    rw [Bool.and_eq_true] at hs
    have hni : Not (HasInEdge phi l) := fun h => by
      dsimp only [HasInEdge] at h; rw [h] at hs; cases hs.2
    cases hlp : l.pos
    . have hln : l.neg = { var := l.var, pos := true } := Lit2.ext rfl (by simp [hlp])
      have hi : HasInEdge phi l := hasInEdge_iff.mpr (Exists.intro w.neg
        (by have h := hasEdge_contrapositive.mp hed.1; rw [hln.symm, Lit2.neg_neg] at h; exact h))
      exact hni hi
    . have hl : l = { var := l.var, pos := true } := Lit2.ext rfl hlp
      have hi : HasInEdge phi l := hasInEdge_iff.mpr (Exists.intro w (by rw [hl]; exact hed.2))
      exact hni hi

private theorem activeSource_eval_witness {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut)
    (hnc : NoContraPath phi) (hnl2 : NoLen2SimplePath phi) {l : Lit2 n}
    (hs : ActiveSource phi l) :
    l.eval (deltaStarTwoWitness phi) = false := by
  have htc := twoCyclePartnerB_none_of_activeSource hnt hnc hnl2 hs
  dsimp only [Lit2.eval, deltaStarTwoWitness]
  rw [htc]
  dsimp only
  cases hlp : l.pos
  . have hns : Not (ActiveSource phi { var := l.var, pos := true }) := fun ht =>
      not_activeSink_both (activeSource_iff_activeSink_neg.mp ht)
        (by have hl : l.neg = { var := l.var, pos := true } := Lit2.ext rfl (by simp [hlp])
            rw [hl.symm, Lit2.neg_neg]; exact activeSource_iff_activeSink_neg.mp hs)
    have hf : activeSourceB phi { var := l.var, pos := true } = false := by
      cases hb : activeSourceB phi { var := l.var, pos := true }
      . rfl
      . exact absurd hb hns
    simp [hf]
  . have hl : l = { var := l.var, pos := true } := Lit2.ext rfl hlp
    have ht : activeSourceB phi { var := l.var, pos := true } = true := by
      rw [hl.symm]; exact hs
    simp [ht]

private theorem Lit2.var_eq_pos_iff {n : Nat} {a : Lit2 n} {v : Fin n}
    (h : a.var = v) : a = { var := v, pos := true } \/ a = { var := v, pos := false } := by
  have h' : a.var = ({ var := v, pos := true } : Lit2 n).var := h
  exact Lit2.var_eq_iff.mp h'

private theorem activeSource_unique_var {n : Nat} {phi : TwoCNF n} {a b : Lit2 n}
    (ha : ActiveSource phi a) (hb : ActiveSource phi b) (hv : a.var = b.var) : a = b := by
  cases Lit2.var_eq_iff.mp hv with
  | inl h => exact h
  | inr h =>
    have ha' := activeSource_iff_activeSink_neg.mp ha
    have hb' := activeSource_iff_activeSink_neg.mp hb
    rw [h, Lit2.neg_neg] at ha'
    exact absurd ha' (fun h1 => not_activeSink_both h1 hb')

private theorem countP_le_one_of_pairwise_false {alpha : Type} (p : alpha -> Bool) :
    forall l : List alpha,
      l.Nodup ->
      (forall a b : alpha, Membership.mem l a -> Membership.mem l b ->
        p a = true -> p b = true -> a = b) ->
      l.countP p <= 1
  | [], _, _ => by simp
  | x :: xs, hnd, huniq => by
    have hcons := List.nodup_cons.mp hnd
    have ih := countP_le_one_of_pairwise_false p xs hcons.2 (fun a b ha hb =>
      huniq a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
    rw [List.countP_cons]
    cases hx : p x
    . simp; exact ih
    . simp only [ite_true]
      have hxs0 : xs.countP p = 0 := List.countP_eq_zero.mpr (fun y hy hpy => by
        have heq := huniq x y (List.mem_cons_self ..) (List.mem_cons_of_mem _ hy) hx hpy
        rw [heq.symm] at hy; exact hcons.1 hy)
      rw [hxs0]; simp

private theorem countP_ge_two_of_two_mem {alpha : Type} [DecidableEq alpha] (p : alpha -> Bool)
    (l : List alpha) {a b : alpha} (hne : Not (a = b))
    (ha : Membership.mem l a) (hb : Membership.mem l b)
    (hpa : p a = true) (hpb : p b = true) :
    2 <= l.countP p := by
  rw [List.countP_eq_length_filter]
  have hsub : forall x : alpha, Membership.mem [a, b] x -> Membership.mem (l.filter p) x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    cases hx with
    | inl h => subst h; exact List.mem_filter.mpr (And.intro ha hpa)
    | inr h => subst h; exact List.mem_filter.mpr (And.intro hb hpb)
  have hnd : ([a, b] : List alpha).Nodup :=
    List.nodup_cons.mpr (And.intro (by simp [hne])
      (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)))
  exact nodup_length_le_of_subset hnd hsub

private theorem countP_inc_one {alpha : Type} [DecidableEq alpha] (p q : alpha -> Bool)
    {a : alpha} :
    forall l : List alpha, l.Nodup -> Membership.mem l a ->
      p a = false -> q a = true ->
      (forall x : alpha, Not (x = a) -> q x = p x) ->
      l.countP q = l.countP p + 1
  | [], _, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: xs, hnd, ha, hpa, hqa, hrest => by
    have hcons := List.nodup_cons.mp hnd
    rw [List.countP_cons, List.countP_cons]
    by_cases hxa : x = a
    . subst hxa
      have hcongr : xs.countP q = xs.countP p :=
        countP_congr (fun y hy => hrest y (fun h => hcons.1 (by rw [h.symm]; exact hy)))
      simp [hpa, hqa, hcongr]
    . have hax : Membership.mem xs a := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      have ih := countP_inc_one p q xs hcons.2 hax hpa hqa hrest
      rw [hrest x hxa, ih]; cases p x <;> simp <;> omega

private theorem countP_dec_one {alpha : Type} [DecidableEq alpha] (p q : alpha -> Bool)
    {b : alpha} :
    forall l : List alpha, l.Nodup -> Membership.mem l b ->
      p b = true -> q b = false ->
      (forall x : alpha, Not (x = b) -> q x = p x) ->
      l.countP q + 1 = l.countP p
  | [], _, hb, _, _, _ => absurd hb List.not_mem_nil
  | x :: xs, hnd, hb, hpb, hqb, hrest => by
    have hcons := List.nodup_cons.mp hnd
    rw [List.countP_cons, List.countP_cons]
    by_cases hxb : x = b
    . subst hxb
      have hcongr : xs.countP q = xs.countP p :=
        countP_congr (fun y hy => hrest y (fun h => hcons.1 (by rw [h.symm]; exact hy)))
      simp [hpb, hqb, hcongr]
    . have hbx : Membership.mem xs b := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
      have ih := countP_dec_one p q xs hcons.2 hbx hpb hqb hrest
      rw [hrest x hxb]; cases p x <;> simp <;> omega

private theorem countP_swap_two {alpha : Type} [DecidableEq alpha] (p q : alpha -> Bool)
    {a b : alpha} (hne : Not (a = b)) (l : List alpha) (hnd : l.Nodup)
    (ha : Membership.mem l a) (hb : Membership.mem l b)
    (hpa : p a = false) (hpb : p b = true)
    (hqa : q a = true) (hqb : q b = false)
    (hrest : forall x : alpha, Not (x = a) -> Not (x = b) -> q x = p x) :
    l.countP q = l.countP p := by
  let mid : alpha -> Bool := fun x => if x = a then true else p x
  have h1 : l.countP mid = l.countP p + 1 :=
    countP_inc_one p mid l hnd ha hpa (by simp [mid]) (fun x hxa => by simp [mid, hxa])
  have h2 : l.countP q + 1 = l.countP mid :=
    countP_dec_one mid q l hnd hb (by simp [mid, Ne.symm hne, hpb]) hqb (fun x hxb => by
      by_cases hxa : x = a
      . subst hxa; simp [mid, hqa]
      . simp [mid, hxa, hrest x hxa hxb])
  omega

/-- **Lemma 4.14 (`Roy06`, p. 520):** whenever a non-tautological 2-SAT formula `phi` satisfies
`NoContraPath phi` and `NoLen2SimplePath phi`, its non-2-cycle active subgraph decomposes into
bipartite source/sink sets `R` and `B`, `deltaStarTwoStableSet phi` is a stable set of models
for `phi`, and `deltaStarTwoWitness phi` is a `delta*(1, 1)`-model of `phi`. -/
theorem lemma4_14_bipartition_and_stableSet {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut)
    (hnc : NoContraPath phi) (hnl2 : NoLen2SimplePath phi) :
    (forall l : Lit2 n, IsActiveVar phi l.var -> twoCyclePartnerB phi l = none ->
      (ActiveSource phi l \/ ActiveSink phi l) /\
        (ActiveSource phi l <-> ActiveSink phi l.neg)) /\
    IsStableSet 1 1 (modOfTwo phi) (deltaStarTwoStableSet phi) /\
    deltaStarTwoStableSet phi (deltaStarTwoWitness phi) /\
    IsDeltaStar 1 1 (modOfTwo phi) (deltaStarTwoWitness phi) := by
  have hbip : forall l : Lit2 n, IsActiveVar phi l.var -> twoCyclePartnerB phi l = none ->
      (ActiveSource phi l \/ ActiveSink phi l) /\
        (ActiveSource phi l <-> ActiveSink phi l.neg) := by
    intro l ha htc
    refine And.intro ?_ activeSource_iff_activeSink_neg
    cases hasInOrOutEdge_of_isActiveVar ha with
    | inl hin =>
      right
      dsimp only [ActiveSink, activeSinkB]
      rw [Bool.and_eq_true]
      refine And.intro ha ?_
      cases ho : hasOutEdgeB phi l
      . rfl
      . exact absurd ho (fun h => not_twoCycle_bipartite hnt hnc hnl2 htc hin h)
    | inr hout =>
      left
      dsimp only [ActiveSource, activeSourceB]
      rw [Bool.and_eq_true]
      refine And.intro ha ?_
      cases hi : hasInEdgeB phi l
      . rfl
      . exact absurd hi (fun h => not_twoCycle_bipartite hnt hnc hnl2 htc h hout)
  have hmod : forall Y : BoolVec n, deltaStarTwoStableSet phi Y -> phi.eval Y = true := by
    intro Y hY
    dsimp only [TwoCNF.eval]
    rw [List.all_eq_true]
    intro c hc
    have he1 : HasEdge phi c.l1.neg c.l2 :=
      hasEdge_iff.mpr (Exists.intro c (And.intro hc (Or.inl (And.intro rfl rfl))))
    have he2 : HasEdge phi c.l2.neg c.l1 :=
      hasEdge_iff.mpr (Exists.intro c (And.intro hc (Or.inr (And.intro rfl rfl))))
    have hcv := clause_var_ne_of_nonTaut_noContra hnt hnc hc
    cases htc1 : twoCyclePartnerB phi c.l1.neg with
    | some w =>
      have hed := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 _ w).mp htc1
      have hw_eq := (twoCycle_unique_neighbor hnt hnc hnl2 hed.1 hed.2).1 c.l2 he1
      rw [hw_eq.symm] at hed
      have heq := hY.1 c.l1.neg c.l2 hed.1 hed.2
      dsimp only [Clause2.eval]
      rw [Lit2.eval_neg] at heq
      cases h1 : c.l1.eval Y <;> cases h2 : c.l2.eval Y
      . rw [h1, h2] at heq; cases heq
      . simp
      . simp
      . simp
    | none =>
      have htc2 : twoCyclePartnerB phi c.l2.neg = none := by
        cases htc2' : twoCyclePartnerB phi c.l2.neg with
        | none => rfl
        | some w =>
          have hed := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 _ w).mp htc2'
          have hw_eq := (twoCycle_unique_neighbor hnt hnc hnl2 hed.1 hed.2).1 c.l1 he2
          rw [hw_eq.symm] at hed
          have h12 : HasEdge phi c.l2 c.l1.neg := by
            simpa using hasEdge_contrapositive.mp hed.2
          have hsome := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 c.l1.neg c.l2).mpr
            (And.intro he1 h12)
          rw [htc1] at hsome; cases hsome
      have ha1 : IsActiveVar phi c.l1.neg.var := (isActiveVar_of_hasEdge he1).1
      have ha2 : IsActiveVar phi c.l2.neg.var := (isActiveVar_of_hasEdge he2).1
      have hs1 : ActiveSource phi c.l1.neg := by
        cases (hbip c.l1.neg ha1 htc1).1 with
        | inl hs => exact hs
        | inr hsk =>
          exfalso; exact not_activeSink_of_hasOutEdge
            (hasOutEdge_iff.mpr (Exists.intro c.l2 he1)) hsk
      have hs2 : ActiveSource phi c.l2.neg := by
        cases (hbip c.l2.neg ha2 htc2).1 with
        | inl hs => exact hs
        | inr hsk =>
          exfalso; exact not_activeSink_of_hasOutEdge
            (hasOutEdge_iff.mpr (Exists.intro c.l1 he2)) hsk
      cases hce : c.eval Y
      . exfalso
        dsimp only [Clause2.eval] at hce
        rw [Bool.or_eq_false_iff] at hce
        have hne : Not (c.l1.neg = c.l2.neg) := fun h => hcv (by simpa using congrArg Lit2.var h)
        have hge := countP_ge_two_of_two_mem (fun l => activeSourceB phi l && l.eval Y)
          (allLits n) hne (mem_allLits c.l1.neg) (mem_allLits c.l2.neg)
          ((Bool.and_eq_true _ _).mpr (And.intro hs1 (by simp [Lit2.eval_neg, hce.1])))
          ((Bool.and_eq_true _ _).mpr (And.intro hs2 (by simp [Lit2.eval_neg, hce.2])))
        have hle := hY.2
        omega
      . rfl
  have hst : IsStableSet 1 1 (modOfTwo phi) (deltaStarTwoStableSet phi) := by
    refine And.intro hmod (fun Y hY B hB => ?_)
    cases (countFin_le_one_iff B).mp hB with
    | inl hB0 =>
      subst hB0
      exact Exists.intro (emptyMask n) (And.intro (by simp)
        (And.intro (disjointMask_empty_left _) (by simpa using hY)))
    | inr hBv =>
      cases hBv with
      | intro v hv =>
        subst hv
        by_cases hact : isActiveVarB phi v = true
        . cases htc : twoCyclePartnerB phi { var := v, pos := true } with
          | some w =>
            have hsym := twoCyclePartnerB_symm hnt hnc hnl2 htc
            have hwv : Not (w.var = v) := hsym.1
            have hed := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 _ w).mp htc
            let Z := flipMask (flipMask Y (singleMask v)) (singleMask w.var)
            refine Exists.intro (singleMask w.var) (And.intro
              (by rw [countFin_singleMask]; exact Nat.le_refl 1)
              (And.intro ((disjointMask_single_iff v w.var).mpr (bne_iff_ne.mpr hwv)) ?_))
            have hZ_same : forall x : Fin n, Not (x = v) -> Not (x = w.var) -> Z x = Y x :=
              fun x hxv hxw => by
                dsimp only [Z, flipMask, singleMask]
                simp [hxv, hxw]
            have hZ_v : Z v = !(Y v) := by
              dsimp only [Z, flipMask, singleMask]
              simp [Ne.symm hwv]
            have hZ_w : Z w.var = !(Y w.var) := by
              dsimp only [Z, flipMask, singleMask]
              simp [hwv]
            refine And.intro ?_ ?_
            . have hpw_v : forall u z : Lit2 n, HasEdge phi u z -> HasEdge phi z u ->
                  u.var = v -> z.var = w.var := fun u z huz1 huz2 huv => by
                cases Lit2.var_eq_pos_iff huv with
                | inl hue =>
                  rw [hue] at huz1
                  rw [(twoCycle_unique_neighbor hnt hnc hnl2 hed.1 hed.2).1 z huz1]
                | inr hun =>
                  have he1 : HasEdge phi { var := v, pos := true } z.neg := by
                    have h := hasEdge_contrapositive.mp huz2
                    have hneg : u.neg = { var := v, pos := true } := by rw [hun]; rfl
                    rw [hneg] at h; exact h
                  have hzn := (twoCycle_unique_neighbor hnt hnc hnl2 hed.1 hed.2).1 z.neg he1
                  simpa using congrArg Lit2.var hzn
              have hpw_w : forall u z : Lit2 n, HasEdge phi u z -> HasEdge phi z u ->
                  u.var = w.var -> z.var = v := fun u z huz1 huz2 huw => by
                have hed_w := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 _ _).mp hsym.2
                cases Lit2.var_eq_pos_iff huw with
                | inl hue =>
                  rw [hue] at huz1
                  rw [(twoCycle_unique_neighbor hnt hnc hnl2 hed_w.1 hed_w.2).1 z huz1]
                | inr hun =>
                  have he1 : HasEdge phi { var := w.var, pos := true } z.neg := by
                    have h := hasEdge_contrapositive.mp huz2
                    have hneg : u.neg = { var := w.var, pos := true } := by rw [hun]; rfl
                    rw [hneg] at h; exact h
                  have hzn := (twoCycle_unique_neighbor hnt hnc hnl2 hed_w.1 hed_w.2).1 z.neg he1
                  simpa using congrArg Lit2.var hzn
              intro a b hab hba
              by_cases hav : a.var = v
              . have hbv := hpw_v a b hab hba hav
                have ha_eval : a.eval Z = !(a.eval Y) := by
                  cases a with | mk av ap =>
                    dsimp only at hav; subst hav
                    dsimp only [Lit2.eval]; rw [hZ_v]; cases ap <;> rfl
                have hb_eval : b.eval Z = !(b.eval Y) := by
                  cases b with | mk bv bp =>
                    dsimp only at hbv; subst hbv
                    dsimp only [Lit2.eval]; rw [hZ_w]; cases bp <;> rfl
                rw [ha_eval, hb_eval, hY.1 a b hab hba]
              . by_cases haw : a.var = w.var
                . have hbv := hpw_w a b hab hba haw
                  have ha_eval : a.eval Z = !(a.eval Y) := by
                    cases a with | mk av ap =>
                      dsimp only at haw; subst haw
                      dsimp only [Lit2.eval]; rw [hZ_w]; cases ap <;> rfl
                  have hb_eval : b.eval Z = !(b.eval Y) := by
                    cases b with | mk bv bp =>
                      dsimp only at hbv; subst hbv
                      dsimp only [Lit2.eval]; rw [hZ_v]; cases bp <;> rfl
                  rw [ha_eval, hb_eval, hY.1 a b hab hba]
                . have hbv : Not (b.var = v) := fun hb => haw (hpw_v b a hba hab hb)
                  have hbw : Not (b.var = w.var) := fun hb => hav (hpw_w b a hba hab hb)
                  have ha_eval : a.eval Z = a.eval Y := by
                    cases a with | mk av ap => dsimp only [Lit2.eval]; rw [hZ_same av hav haw]
                  have hb_eval : b.eval Z = b.eval Y := by
                    cases b with | mk bv bp => dsimp only [Lit2.eval]; rw [hZ_same bv hbv hbw]
                  rw [ha_eval, hb_eval, hY.1 a b hab hba]
            . have hcongr : (allLits n).countP (fun l => activeSourceB phi l && l.eval Z) =
                  (allLits n).countP (fun l => activeSourceB phi l && l.eval Y) := by
                refine countP_congr (fun l _ => ?_)
                by_cases hlv : l.var = v
                . have hf : activeSourceB phi l = false := by
                    cases hb : activeSourceB phi l
                    . rfl
                    . exfalso
                      have htc' := twoCyclePartnerB_none_of_activeSource hnt hnc hnl2 hb
                      rw [hlv, htc] at htc'; cases htc'
                  simp [hf]
                . by_cases hlw : l.var = w.var
                  . have htc_w := hsym.2
                    have hf : activeSourceB phi l = false := by
                      cases hb : activeSourceB phi l
                      . rfl
                      . exfalso
                        have htc' := twoCyclePartnerB_none_of_activeSource hnt hnc hnl2 hb
                        rw [hlw, htc_w] at htc'; cases htc'
                    simp [hf]
                  . cases l with | mk lv lp => dsimp only [Lit2.eval]; rw [hZ_same lv hlv hlw]
              rw [hcongr]; exact hY.2
          | none =>
            have htc_f : twoCyclePartnerB phi { var := v, pos := false } = none := by
              cases htc' : twoCyclePartnerB phi { var := v, pos := false } with
              | none => rfl
              | some w =>
                exfalso
                have hed := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 _ w).mp htc'
                have h1 := hasEdge_contrapositive.mp hed.1
                have h2 := hasEdge_contrapositive.mp hed.2
                have hsome := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2
                  { var := v, pos := true } w.neg).mpr (And.intro h2 h1)
                rw [htc] at hsome; cases hsome
            have hex_src : Exists fun lv : Lit2 n => lv.var = v /\ ActiveSource phi lv := by
              cases (hbip { var := v, pos := true } hact htc).1 with
              | inl hs => exact Exists.intro { var := v, pos := true } (And.intro rfl hs)
              | inr hsk =>
                exact Exists.intro { var := v, pos := false } (And.intro rfl
                  (activeSource_iff_activeSink_neg.mpr hsk))
            cases hex_src with
            | intro lv hlv =>
              have hlv_var := hlv.1
              have hlv_src := hlv.2
              let Y' := flipMask Y (singleMask v)
              by_cases hY' : (allLits n).countP (fun l => activeSourceB phi l && l.eval Y') <= 1
              . refine Exists.intro (emptyMask n) (And.intro (by simp)
                  (And.intro (disjointMask_empty_right _) ?_))
                rw [flipMask_emptyMask]
                refine And.intro ?_ hY'
                intro a b hab hba
                have hav : Not (a.var = v) := fun h => by
                  have hed : twoCyclePartnerB phi a = some b :=
                    (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 a b).mpr (And.intro hab hba)
                  have htc' := twoCyclePartnerB_none_of_activeSource hnt hnc hnl2 hlv_src
                  rw [hlv_var] at htc'
                  cases Lit2.var_eq_pos_iff h with
                  | inl hae => rw [hae, htc'] at hed; cases hed
                  | inr han =>
                    have htc'' : twoCyclePartnerB phi { var := v, pos := false } = some b := by
                      rw [han.symm]; exact hed
                    rw [htc_f] at htc''; cases htc''
                have hbv : Not (b.var = v) := fun h => by
                  have hed : twoCyclePartnerB phi b = some a :=
                    (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 b a).mpr (And.intro hba hab)
                  have htc' := twoCyclePartnerB_none_of_activeSource hnt hnc hnl2 hlv_src
                  rw [hlv_var] at htc'
                  cases Lit2.var_eq_pos_iff h with
                  | inl hbe => rw [hbe, htc'] at hed; cases hed
                  | inr hbn =>
                    have htc'' : twoCyclePartnerB phi { var := v, pos := false } = some a := by
                      rw [hbn.symm]; exact hed
                    rw [htc_f] at htc''; cases htc''
                rw [Lit2.eval_flipMask_single_ne (Ne.symm hav),
                    Lit2.eval_flipMask_single_ne (Ne.symm hbv)]
                exact hY.1 a b hab hba
              . have hlvY : lv.eval Y = false := by
                  cases hlvE : lv.eval Y
                  . rfl
                  . exfalso; apply hY'
                    have hle : (allLits n).countP (fun l => activeSourceB phi l && l.eval Y') <=
                        (allLits n).countP (fun l => activeSourceB phi l && l.eval Y) := by
                      apply countP_mono
                      intro l hl
                      rw [Bool.and_eq_true] at hl
                      rw [Bool.and_eq_true]
                      refine And.intro hl.1 ?_
                      by_cases hlv' : l.var = v
                      . have hleq := activeSource_unique_var hl.1 hlv_src (hlv'.trans hlv_var.symm)
                        rw [hleq] at hl
                        have hs := hl.2
                        dsimp only [Y'] at hs
                        rw [hlv_var.symm, Lit2.eval_flipMask_single_same, hlvE] at hs; cases hs
                      . dsimp only [Y'] at hl
                        rw [Lit2.eval_flipMask_single_ne (Ne.symm hlv')] at hl
                        exact hl.2
                    exact Nat.le_trans hle hY.2
                have hex_one : Exists fun l0 : Lit2 n =>
                    activeSourceB phi l0 = true /\ l0.eval Y = true := by
                  apply Classical.byContradiction
                  intro hnone
                  apply hY'
                  refine countP_le_one_of_pairwise_false _ (allLits n) (nodup_allLits n) ?_
                  intro a b _ _ ha hb
                  rw [Bool.and_eq_true] at ha hb
                  have hav : a.var = v := by
                    apply Classical.byContradiction
                    intro hne
                    apply hnone
                    refine Exists.intro a (And.intro ha.1 ?_)
                    dsimp only [Y'] at ha
                    rw [Lit2.eval_flipMask_single_ne (Ne.symm hne)] at ha; exact ha.2
                  have hbv : b.var = v := by
                    apply Classical.byContradiction
                    intro hne
                    apply hnone
                    refine Exists.intro b (And.intro hb.1 ?_)
                    dsimp only [Y'] at hb
                    rw [Lit2.eval_flipMask_single_ne (Ne.symm hne)] at hb; exact hb.2
                  exact activeSource_unique_var ha.1 hb.1 (hav.trans hbv.symm)
                match hex_one with
                | Exists.intro l0 (And.intro hl0_src hl0_Y) =>
                  have hl0_ne : Not (l0.var = v) := fun h => by
                    have hleq := activeSource_unique_var hl0_src hlv_src (h.trans hlv_var.symm)
                    rw [hleq, hlvY] at hl0_Y; cases hl0_Y
                  have htc_0 : twoCyclePartnerB phi { var := l0.var, pos := true } = none :=
                    twoCyclePartnerB_none_of_activeSource hnt hnc hnl2 hl0_src
                  have htc_0f : twoCyclePartnerB phi { var := l0.var, pos := false } = none := by
                    cases htc' : twoCyclePartnerB phi { var := l0.var, pos := false } with
                    | none => rfl
                    | some w =>
                      exfalso
                      have hed := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 _ w).mp htc'
                      have h1 := hasEdge_contrapositive.mp hed.1
                      have h2 := hasEdge_contrapositive.mp hed.2
                      have hsome := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2
                        { var := l0.var, pos := true } w.neg).mpr (And.intro h2 h1)
                      rw [htc_0] at hsome; cases hsome
                  let Z := flipMask Y' (singleMask l0.var)
                  refine Exists.intro (singleMask l0.var) (And.intro
                    (by rw [countFin_singleMask]; exact Nat.le_refl 1)
                    (And.intro ((disjointMask_single_iff v l0.var).mpr
                      (bne_iff_ne.mpr hl0_ne)) ?_))
                  refine And.intro ?_ ?_
                  . intro a b hab hba
                    have hnot : forall u w : Lit2 n, HasEdge phi u w -> HasEdge phi w u ->
                        Not (u.var = v) /\ Not (u.var = l0.var) := fun u w hu1 hu2 => by
                      constructor
                      . intro hu
                        have hed := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 u w).mpr
                          (And.intro hu1 hu2)
                        cases Lit2.var_eq_pos_iff hu with
                        | inl h => rw [h, htc] at hed; cases hed
                        | inr h =>
                          have hed' : twoCyclePartnerB phi { var := v, pos := false } = some w := by
                            rw [h.symm]; exact hed
                          rw [htc_f] at hed'; cases hed'
                      . intro hu
                        have hed := (twoCyclePartnerB_eq_some_iff hnt hnc hnl2 u w).mpr
                          (And.intro hu1 hu2)
                        cases Lit2.var_eq_pos_iff hu with
                        | inl h => rw [h, htc_0] at hed; cases hed
                        | inr h =>
                          have hed' : twoCyclePartnerB phi { var := l0.var, pos := false } =
                              some w := by
                            rw [h.symm]; exact hed
                          rw [htc_0f] at hed'; cases hed'
                    have ha_n := hnot a b hab hba
                    have hb_n := hnot b a hba hab
                    have hZa : a.eval Z = a.eval Y := by
                      dsimp only [Z, Y']
                      rw [Lit2.eval_flipMask_single_ne (Ne.symm ha_n.2),
                          Lit2.eval_flipMask_single_ne (Ne.symm ha_n.1)]
                    have hZb : b.eval Z = b.eval Y := by
                      dsimp only [Z, Y']
                      rw [Lit2.eval_flipMask_single_ne (Ne.symm hb_n.2),
                          Lit2.eval_flipMask_single_ne (Ne.symm hb_n.1)]
                    rw [hZa, hZb, hY.1 a b hab hba]
                  . have hswap := countP_swap_two
                        (fun l => activeSourceB phi l && l.eval Y)
                        (fun l => activeSourceB phi l && l.eval Z)
                        (fun h => hl0_ne (by rw [h.symm, hlv_var]))
                        (allLits n) (nodup_allLits n) (mem_allLits lv) (mem_allLits l0)
                        (by simp [hlvY]) (by simp [hl0_src, hl0_Y])
                        (by dsimp only [Z, Y']
                            rw [Lit2.eval_flipMask_single_ne (by rw [hlv_var]; exact hl0_ne),
                                hlv_var.symm, Lit2.eval_flipMask_single_same, hlvY]
                            exact (Bool.and_eq_true _ _).mpr (And.intro hlv_src rfl))
                        (by simp [Z, Y', Lit2.eval_flipMask_single_same,
                            Lit2.eval_flipMask_single_ne (Ne.symm hl0_ne), hl0_Y])
                        (fun x hxa hxb => by
                          by_cases hxv : x.var = v
                          . have hf : activeSourceB phi x = false := by
                              cases hb : activeSourceB phi x
                              . rfl
                              . exfalso; exact hxa (activeSource_unique_var hb hlv_src
                                  (hxv.trans hlv_var.symm))
                            simp [hf]
                          . by_cases hxl0 : x.var = l0.var
                            . have hf : activeSourceB phi x = false := by
                                cases hb : activeSourceB phi x
                                . rfl
                                . exfalso; exact hxb (activeSource_unique_var hb hl0_src hxl0)
                              simp [hf]
                            . simp [Z, Y', Lit2.eval_flipMask_single_ne (Ne.symm hxl0),
                                Lit2.eval_flipMask_single_ne (Ne.symm hxv)])
                    rw [hswap]; exact hY.2
        . refine Exists.intro (emptyMask n) (And.intro (by simp)
            (And.intro (disjointMask_empty_right _) ?_))
          rw [flipMask_emptyMask]
          have hinact : forall a : Lit2 n, a.var = v ->
              Not (HasInEdge phi a) /\ Not (HasOutEdge phi a) := fun a ha => by
            have hna : Not (IsActiveVar phi a.var) := fun h => by
              dsimp only [IsActiveVar] at h; rw [ha] at h; exact absurd h hact
            constructor
            . intro hi; match hasInEdge_iff.mp hi with
              | Exists.intro u hu => exact hna (isActiveVar_of_hasEdge hu).2
            . intro ho; match hasOutEdge_iff.mp ho with
              | Exists.intro w hw => exact hna (isActiveVar_of_hasEdge hw).1
          refine And.intro ?_ ?_
          . intro a b hab hba
            have ha_nv : Not (a.var = v) := fun h => (hinact a h).2
              (hasOutEdge_iff.mpr (Exists.intro b hab))
            have hb_nv : Not (b.var = v) := fun h => (hinact b h).2
              (hasOutEdge_iff.mpr (Exists.intro a hba))
            rw [Lit2.eval_flipMask_single_ne (Ne.symm ha_nv),
                Lit2.eval_flipMask_single_ne (Ne.symm hb_nv)]
            exact hY.1 a b hab hba
          . have hcongr : (allLits n).countP
                (fun l => activeSourceB phi l && l.eval (flipMask Y (singleMask v))) =
                (allLits n).countP (fun l => activeSourceB phi l && l.eval Y) := by
              refine countP_congr (fun l _ => ?_)
              by_cases hlv : l.var = v
              . have hf : activeSourceB phi l = false := by
                  dsimp only [activeSourceB]; rw [hlv]
                  cases hb : isActiveVarB phi v
                  . rfl
                  . exact absurd hb hact
                simp [hf]
              . simp [Lit2.eval_flipMask_single_ne (Ne.symm hlv)]
            rw [hcongr]; exact hY.2
  have hY0 : deltaStarTwoStableSet phi (deltaStarTwoWitness phi) := by
    refine And.intro (fun u v h1 h2 => twoCycle_eval_witness hnt hnc hnl2 h1 h2) ?_
    have h0 : (allLits n).countP (fun l =>
        activeSourceB phi l && l.eval (deltaStarTwoWitness phi)) = 0 :=
      List.countP_eq_zero.mpr (fun l _ h => by
        rw [Bool.and_eq_true] at h
        have hf := activeSource_eval_witness hnt hnc hnl2 h.1
        rw [hf] at h; cases h.2)
    rw [h0]; exact Nat.zero_le 1
  have hstar : IsDeltaStar 1 1 (modOfTwo phi) (deltaStarTwoWitness phi) :=
    (isDeltaStar_iff_exists_stableSet (modOfTwo phi) (deltaStarTwoWitness phi)).mpr
      (Exists.intro (deltaStarTwoStableSet phi) (And.intro hst hY0))
  exact And.intro hbip (And.intro hst (And.intro hY0 hstar))

/-- Polynomial-time (`O(n^3)`) Boolean decision procedure for `delta*-2-SAT` (`Theorem 4.15`). -/
def checkDeltaStarTwoSatB {n : Nat} (phi : TwoCNF n) : Bool :=
  noMutualContraB phi && noContraPathB phi && noLen2SimplePathB phi

/-- Constructive `delta*-2-SAT` solver returning `deltaStarTwoWitness phi` whenever a
`delta*`-model exists. -/
def findDeltaStarTwoSat {n : Nat} (phi : TwoCNF n) : Option (BoolVec n) :=
  if checkDeltaStarTwoSatB phi then some (deltaStarTwoWitness phi) else none

/-- **Theorem 4.15 (`Roy06`, p. 520):** for every non-tautological 2-SAT formula `phi`,
`delta*-2-SAT` belongs to `P`, constructively decided by `checkDeltaStarTwoSatB phi` and
witnessed by `findDeltaStarTwoSat phi`. -/
theorem theorem4_15_deltaStar_twoSat_in_P {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut) :
    (checkDeltaStarTwoSatB phi = true <->
      Exists fun X : BoolVec n => IsDeltaStar 1 1 (modOfTwo phi) X) /\
    (forall X : BoolVec n, findDeltaStarTwoSat phi = some X ->
      IsDeltaStar 1 1 (modOfTwo phi) X) := by
  have hiff : checkDeltaStarTwoSatB phi = true <->
      Exists fun X : BoolVec n => IsDeltaStar 1 1 (modOfTwo phi) X := by
    constructor
    . intro hchk
      dsimp only [checkDeltaStarTwoSatB] at hchk
      rw [Bool.and_eq_true, Bool.and_eq_true] at hchk
      have hnc := (noContraPathB_eq_true_iff phi).mp hchk.1.2
      have hnl2 := (noLen2SimplePathB_eq_true_iff phi).mp hchk.2
      exact Exists.intro (deltaStarTwoWitness phi)
        (lemma4_14_bipartition_and_stableSet hnt hnc hnl2).2.2.2
    . intro hstar
      cases hstar with
      | intro X hX =>
        have hd1 : IsDelta11Model (modOfTwo phi) X :=
          (isDelta11Model_iff_deltaRS (modOfTwo phi) X).mpr ((isDeltaK_one_iff 1 1 _ X).mp (hX 1))
        have hnm := (lemma4_1_twoSat_iff phi).mp (Exists.intro X hd1.1)
        have hnc := lemma4_2_no_contra_path phi (Exists.intro X hd1)
        have hnl2 := lemma4_13_no_len2_simple_path hnt (hX 2)
        dsimp only [checkDeltaStarTwoSatB]
        rw [Bool.and_eq_true, Bool.and_eq_true]
        exact And.intro (And.intro ((noMutualContraB_eq_true_iff phi).mpr hnm)
          ((noContraPathB_eq_true_iff phi).mpr hnc))
          ((noLen2SimplePathB_eq_true_iff phi).mpr hnl2)
  refine And.intro hiff (fun X hfind => ?_)
  dsimp only [findDeltaStarTwoSat] at hfind
  by_cases hc : checkDeltaStarTwoSatB phi = true
  . simp only [hc, ite_true, Option.some.injEq] at hfind
    rw [hfind.symm]
    dsimp only [checkDeltaStarTwoSatB] at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact (lemma4_14_bipartition_and_stableSet hnt
      ((noContraPathB_eq_true_iff phi).mp hc.1.2)
      ((noLen2SimplePathB_eq_true_iff phi).mp hc.2)).2.2.2
  . simp only [hc] at hfind; cases hfind

/-! ## Section 2: `NP`-Completeness of `delta(1, s)-2-SAT` for `s >= 2` (`Section 4.1.3`, `Theorem 4.12`) -/

/-- A `k`-literal clause over `Fin n` with `k` pairwise distinct variable indices (`[Roy06-P2-2]`). -/
structure DistinctKClause (n k : Nat) where
  lits : Fin k -> Lit2 n
  distinct : forall j1 j2 : Fin k, Not (j1 = j2) -> Not ((lits j1).var = (lits j2).var)

/-- Boolean evaluation of a distinct-variable `k`-clause. -/
def DistinctKClause.eval {n k : Nat} (c : DistinctKClause n k) (X : BoolVec n) : Bool :=
  (List.finRange k).any (fun j => (c.lits j).eval X)

/-- A distinct-variable `k`-CNF formula. -/
abbrev DistinctKCNF (n k : Nat) := List (DistinctKClause n k)

/-- Boolean evaluation of a distinct-variable `k`-CNF formula. -/
def DistinctKCNF.eval {n k : Nat} (T : DistinctKCNF n k) (X : BoolVec n) : Bool :=
  T.all (fun c => c.eval X)

/-- Satisfiability of a distinct-variable `k`-CNF formula. -/
def IsSatDistinctK {n k : Nat} (T : DistinctKCNF n k) : Prop :=
  Exists fun X : BoolVec n => T.eval X = true

private def liftLitAdd {n : Nat} (pad : Nat) (l : Lit2 n) : Lit2 (n + pad) :=
  { var := Fin.mk l.var.val (by omega), pos := l.pos }

private def padClause {n : Nat} (s : Nat) (hs : 2 <= s)
    (c : DistinctKClause n 3) (eps : BoolVec (s - 2)) :
    DistinctKClause (n + (s - 2)) (s + 1) where
  lits j :=
    if hj : j.val < 3 then
      liftLitAdd (s - 2) (c.lits (Fin.mk j.val hj))
    else
      { var := Fin.mk (n + (j.val - 3)) (by have := j.isLt; omega),
        pos := eps (Fin.mk (j.val - 3) (by have := j.isLt; omega)) }
  distinct j1 j2 hne := by
    by_cases h1 : j1.val < 3 <;> by_cases h2 : j2.val < 3
    . simp only [h1, dite_true, h2]
      intro hv
      have hv' : (c.lits (Fin.mk j1.val h1)).var = (c.lits (Fin.mk j2.val h2)).var :=
        Fin.ext (by have := congrArg Fin.val hv; dsimp only [liftLitAdd] at this; exact this)
      exact c.distinct (Fin.mk j1.val h1) (Fin.mk j2.val h2)
        (fun heq => hne (Fin.ext (congrArg (fun x : Fin 3 => x.val) heq))) hv'
    . simp only [h1, dite_true, h2, dite_false]
      intro hv
      have hlt := (c.lits (Fin.mk j1.val h1)).var.isLt
      have heqv := congrArg Fin.val hv
      dsimp only [liftLitAdd] at heqv
      omega
    . simp only [h1, dite_false, h2, dite_true]
      intro hv
      have hlt := (c.lits (Fin.mk j2.val h2)).var.isLt
      have heqv := congrArg Fin.val hv
      dsimp only [liftLitAdd] at heqv
      omega
    . simp only [h1, dite_false, h2]
      intro hv
      have heqv := congrArg Fin.val hv
      dsimp only at heqv
      exact hne (Fin.ext (by omega))

/-- Polynomial-time padding reduction (for fixed `s >= 2`, factor `2 ^ (s - 2)`) from
distinct-variable `3`-SAT to distinct-variable `(s + 1)`-SAT (`[Roy06-P2-2]`). -/
def pad3SATToDistinct {n : Nat} (s : Nat) (hs : 2 <= s) (T : DistinctKCNF n 3) :
    DistinctKCNF (n + (s - 2)) (s + 1) :=
  T.flatMap fun c => (allBoolVecs (s - 2)).map (padClause s hs c)

/-- Exact satisfiability equivalence for `pad3SATToDistinct`. -/
theorem pad3SATToDistinct_sat_iff {n : Nat} (s : Nat) (hs : 2 <= s) (T : DistinctKCNF n 3) :
    IsSatDistinctK T <-> IsSatDistinctK (pad3SATToDistinct s hs T) := by
  constructor
  . intro hsat
    cases hsat with
    | intro X hX =>
      let Y : BoolVec (n + (s - 2)) :=
        fun z => if hz : z.val < n then X (Fin.mk z.val hz) else false
      refine Exists.intro Y ?_
      dsimp only [pad3SATToDistinct, DistinctKCNF.eval]
      rw [List.all_eq_true]
      intro c' hc'
      match List.mem_flatMap.mp hc' with
      | Exists.intro c (And.intro hc hm) =>
        match List.mem_map.mp hm with
        | Exists.intro eps (And.intro _ heqc') =>
          subst heqc'
          have hcX := List.all_eq_true.mp hX c hc
          dsimp only [DistinctKClause.eval] at hcX
          dsimp only [DistinctKClause.eval]
          match List.any_eq_true.mp hcX with
          | Exists.intro j (And.intro _ hj) =>
            refine List.any_eq_true.mpr (Exists.intro (Fin.mk j.val (by have := j.isLt; omega))
              (And.intro (List.mem_finRange _) ?_))
            have hj3 : j.val < 3 := j.isLt
            dsimp only [padClause]
            simp only [hj3, dite_true]
            cases hlit : c.lits j with
            | mk v p =>
              dsimp only [liftLitAdd, Lit2.eval, Y]
              have hvn : v.val < n := v.isLt
              simp only [hvn, dite_true]
              rw [hlit] at hj
              cases p <;> simpa [Lit2.eval] using hj
  . intro hsat
    cases hsat with
    | intro Y hY =>
      let X : BoolVec n := fun i => Y (Fin.mk i.val (by omega))
      let eps : BoolVec (s - 2) := fun t => !(Y (Fin.mk (n + t.val) (by omega)))
      refine Exists.intro X ?_
      dsimp only [DistinctKCNF.eval]
      rw [List.all_eq_true]
      intro c hc
      have hmem : Membership.mem (pad3SATToDistinct s hs T) (padClause s hs c eps) :=
        List.mem_flatMap.mpr (Exists.intro c (And.intro hc
          (List.mem_map.mpr (Exists.intro eps (And.intro (mem_allBoolVecs eps) rfl)))))
      have hpc := List.all_eq_true.mp hY _ hmem
      dsimp only [DistinctKClause.eval] at hpc
      dsimp only [DistinctKClause.eval]
      match List.any_eq_true.mp hpc with
      | Exists.intro j (And.intro _ hj) =>
        by_cases hj3 : j.val < 3
        . refine List.any_eq_true.mpr (Exists.intro (Fin.mk j.val hj3)
            (And.intro (List.mem_finRange _) ?_))
          dsimp only [padClause] at hj
          simp only [hj3, dite_true] at hj
          cases hlit : c.lits (Fin.mk j.val hj3) with
          | mk v p =>
            rw [hlit] at hj
            dsimp only [liftLitAdd, Lit2.eval] at hj
            dsimp only [Lit2.eval, X]
            cases p <;> simpa [Lit2.eval] using hj
        . exfalso
          dsimp only [padClause] at hj
          simp only [hj3, dite_false, Lit2.eval, eps] at hj
          cases Y (Fin.mk (n + (j.val - 3)) (by have := j.isLt; omega)) <;> simp at hj

/-- Total number of variables in the `Theorem 4.12` `2-SAT` reduction gadget. -/
def thm412Vars (n m s : Nat) : Nat :=
  n + m * (1 + (s + 1) * s)

private def t412Orig {n m s : Nat} (x : Fin n) : Fin (thm412Vars n m s) :=
  Fin.mk x.val (by dsimp only [thm412Vars]; omega)

private def t412Z {n m s : Nat} (i : Fin m) : Fin (thm412Vars n m s) :=
  Fin.mk (n + i.val * (1 + (s + 1) * s)) (by
    dsimp only [thm412Vars]
    have hi := i.isLt
    have hmul : i.val * (1 + (s + 1) * s) + (1 + (s + 1) * s) <= m * (1 + (s + 1) * s) := by
      have h1 : (i.val + 1) * (1 + (s + 1) * s) <= m * (1 + (s + 1) * s) :=
        Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    omega)

private def t412Alpha {n m s : Nat} (i : Fin m) (j : Fin (s + 1)) (k : Fin s) :
    Fin (thm412Vars n m s) :=
  Fin.mk (n + i.val * (1 + (s + 1) * s) + 1 + j.val * s + k.val) (by
    dsimp only [thm412Vars]
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have hjk : j.val * s + k.val + 1 <= (s + 1) * s := by
      have hjs : (j.val + 1) * s <= (s + 1) * s := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at hjs
      omega
    have hmul : (i.val + 1) * (1 + (s + 1) * s) <= m * (1 + (s + 1) * s) :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega)

private theorem t412_block_inj {stride i1 r1 i2 r2 : Nat} (hr1 : r1 < stride) (hr2 : r2 < stride)
    (heq : i1 * stride + r1 = i2 * stride + r2) : i1 = i2 /\ r1 = r2 := by
  have hlt : Not (i1 < i2) /\ Not (i2 < i1) := by
    constructor
    . intro h
      have h1 : (i1 + 1) * stride <= i2 * stride := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    . intro h
      have h1 : (i2 + 1) * stride <= i1 * stride := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hi : i1 = i2 := by omega
  subst hi
  exact And.intro rfl (by omega)

private theorem t412Orig_inj {n m s : Nat} {x1 x2 : Fin n}
    (h : t412Orig (m := m) (s := s) x1 = t412Orig x2) : x1 = x2 :=
  Fin.ext (by have hv := congrArg Fin.val h; exact hv)

private theorem t412Orig_ne_Z {n m s : Nat} (x : Fin n) (i : Fin m) :
    Not (t412Orig (m := m) (s := s) x = t412Z i) := by
  intro h; have hv := congrArg Fin.val h; dsimp only [t412Orig, t412Z] at hv
  have hx := x.isLt; omega

private theorem t412Orig_ne_Alpha {n m s : Nat} (x : Fin n) (i : Fin m) (j : Fin (s + 1))
    (k : Fin s) : Not (t412Orig (m := m) (s := s) x = t412Alpha i j k) := by
  intro h; have hv := congrArg Fin.val h; dsimp only [t412Orig, t412Alpha] at hv
  have hx := x.isLt; omega

private theorem t412Z_ne_Alpha {n m s : Nat} (i1 i2 : Fin m) (j : Fin (s + 1)) (k : Fin s) :
    Not (t412Z (n := n) i1 = t412Alpha i2 j k) := by
  intro h; have hv := congrArg Fin.val h; dsimp only [t412Z, t412Alpha] at hv
  have hj := j.isLt; have hk := k.isLt
  have hlt1 : 0 < 1 + (s + 1) * s := by omega
  have hlt2 : 1 + j.val * s + k.val < 1 + (s + 1) * s := by
    have hjs : (j.val + 1) * s <= (s + 1) * s := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at hjs
    omega
  have heq : i1.val * (1 + (s + 1) * s) + 0 =
      i2.val * (1 + (s + 1) * s) + (1 + j.val * s + k.val) := by omega
  have h0 := (t412_block_inj hlt1 hlt2 heq).2
  omega

private theorem t412Z_inj {n m s : Nat} {i1 i2 : Fin m}
    (h : t412Z (n := n) (s := s) i1 = t412Z i2) : i1 = i2 := by
  have hv := congrArg Fin.val h; dsimp only [t412Z] at hv
  have hlt : 0 < 1 + (s + 1) * s := by omega
  have heq : i1.val * (1 + (s + 1) * s) + 0 = i2.val * (1 + (s + 1) * s) + 0 := by omega
  exact Fin.ext (t412_block_inj hlt hlt heq).1

private theorem t412Alpha_inj {n m s : Nat} {i1 i2 : Fin m} {j1 j2 : Fin (s + 1)}
    {k1 k2 : Fin s}
    (h : t412Alpha (n := n) i1 j1 k1 = t412Alpha i2 j2 k2) :
    i1 = i2 /\ j1 = j2 /\ k1 = k2 := by
  have hv := congrArg Fin.val h; dsimp only [t412Alpha] at hv
  have hj1 := j1.isLt; have hj2 := j2.isLt
  have hk1 := k1.isLt; have hk2 := k2.isLt
  have h1 : 1 + j1.val * s + k1.val < 1 + (s + 1) * s := by
    have hjs : (j1.val + 1) * s <= (s + 1) * s := Nat.mul_le_mul_right _ hj1
    rw [Nat.add_mul, Nat.one_mul] at hjs; omega
  have h2 : 1 + j2.val * s + k2.val < 1 + (s + 1) * s := by
    have hjs : (j2.val + 1) * s <= (s + 1) * s := Nat.mul_le_mul_right _ hj2
    rw [Nat.add_mul, Nat.one_mul] at hjs; omega
  have heq1 : i1.val * (1 + (s + 1) * s) + (1 + j1.val * s + k1.val) =
      i2.val * (1 + (s + 1) * s) + (1 + j2.val * s + k2.val) := by omega
  have hb1 := t412_block_inj h1 h2 heq1
  have hrem' : j1.val * s + k1.val = j2.val * s + k2.val := by
    have ha := hb1.2
    rw [Nat.add_assoc] at ha
    have hb : (1 + j1.val * s) + k1.val = 1 + (j1.val * s + k1.val) := by omega
    have hc : (1 + j2.val * s) + k2.val = 1 + (j2.val * s + k2.val) := by omega
    omega
  have hb2 := t412_block_inj hk1 hk2 hrem'
  exact And.intro (Fin.ext hb1.1) (And.intro (Fin.ext hb2.1) (Fin.ext hb2.2))

private def t412LiftLit {n m s : Nat} (l : Lit2 n) : Lit2 (thm412Vars n m s) :=
  { var := t412Orig l.var, pos := l.pos }

private def t412Impl {N : Nat} (a b : Lit2 N) : Clause2 N :=
  { l1 := a.neg, l2 := b }

/-- Polynomial-time reduction from distinct-variable `(s + 1)`-SAT (`s >= 2`) to `2-SAT`
via the `Equation (4.1)` gadget (`Theorem 4.12`, `[Roy06-P2-2]`). -/
def reduceDistinctKToTwoSAT {n : Nat} (s : Nat) (hs : 2 <= s)
    (T : DistinctKCNF n (s + 1)) : TwoCNF (thm412Vars n T.length s) :=
  (List.finRange T.length).flatMap fun i =>
    let ci := T.get i
    let zi : Lit2 (thm412Vars n T.length s) := { var := t412Z i, pos := true }
    let zClauses : TwoCNF (thm412Vars n T.length s) :=
      (List.finRange (s + 1)).map fun j => t412Impl zi (t412LiftLit (ci.lits j))
    let entryClauses : TwoCNF (thm412Vars n T.length s) :=
      (List.finRange (s + 1)).map fun j =>
        t412Impl (t412LiftLit (ci.lits j))
          { var := t412Alpha i j (Fin.mk 0 (by omega)), pos := true }
    let chainClauses : TwoCNF (thm412Vars n T.length s) :=
      (List.finRange (s + 1)).flatMap fun j =>
        (List.finRange (s - 1)).map fun k =>
          t412Impl { var := t412Alpha i j (Fin.mk k.val (by have := k.isLt; omega)), pos := true }
            { var := t412Alpha i j (Fin.mk (k.val + 1) (by have := k.isLt; omega)), pos := true }
    zClauses ++ entryClauses ++ chainClauses

/-- Every clause produced by `reduceDistinctKToTwoSAT` is non-tautological. -/
theorem reduceDistinctKToTwoSAT_nonTaut {n : Nat} (s : Nat) (hs : 2 <= s)
    (T : DistinctKCNF n (s + 1)) :
    (reduceDistinctKToTwoSAT s hs T).NonTaut := by
  intro c hc
  dsimp only [reduceDistinctKToTwoSAT] at hc
  match List.mem_flatMap.mp hc with
  | Exists.intro i (And.intro _ hc1) =>
    simp only [List.mem_append] at hc1
    rcases hc1 with (hz | he) | hch
    . match List.mem_map.mp hz with
      | Exists.intro j (And.intro _ heqc) =>
        subst heqc; intro heq
        have hv := congrArg Lit2.var heq
        dsimp only [t412Impl, Lit2.neg, t412LiftLit] at hv
        exact t412Orig_ne_Z _ i hv.symm
    . match List.mem_map.mp he with
      | Exists.intro j (And.intro _ heqc) =>
        subst heqc; intro heq
        have hv := congrArg Lit2.var heq
        dsimp only [t412Impl, Lit2.neg, t412LiftLit] at hv
        exact t412Orig_ne_Alpha _ i j _ hv
    . match List.mem_flatMap.mp hch with
      | Exists.intro j (And.intro _ hj) =>
        match List.mem_map.mp hj with
        | Exists.intro k (And.intro _ heqc) =>
          subst heqc; intro heq
          have hv := congrArg Lit2.var heq
          dsimp only [t412Impl, Lit2.neg] at hv
          have hk := (t412Alpha_inj hv).2.2
          have hkv := congrArg Fin.val hk
          simp at hkv

private theorem t412_fin_cases {n m s : Nat} (b : Fin (thm412Vars n m s)) :
    (Exists fun x : Fin n => b = t412Orig x) \/
    (Exists fun i : Fin m => b = t412Z i) \/
    (Exists fun i : Fin m => Exists fun j : Fin (s + 1) => Exists fun k : Fin s =>
      b = t412Alpha i j k) := by
  by_cases hlt : b.val < n
  . exact Or.inl (Exists.intro (Fin.mk b.val hlt) (Fin.ext rfl))
  . have hs_pos : 0 < 1 + (s + 1) * s := by omega
    let off := b.val - n
    have hb_lt := b.isLt
    dsimp only [thm412Vars] at hb_lt
    have hoff_lt : off < m * (1 + (s + 1) * s) := by omega
    let stride := 1 + (s + 1) * s
    have hi_lt : off / stride < m := (Nat.div_lt_iff_lt_mul hs_pos).mpr hoff_lt
    let i : Fin m := Fin.mk (off / stride) hi_lt
    let r := off % stride
    have hr_lt : r < stride := Nat.mod_lt off hs_pos
    have hdiv : off = i.val * (1 + (s + 1) * s) + r := by
      have h := (Nat.div_add_mod off stride).symm
      rw [Nat.mul_comm] at h; exact h
    by_cases hr0 : r = 0
    . right; left
      refine Exists.intro i (Fin.ext ?_)
      dsimp only [t412Z]; dsimp only [off] at hdiv; omega
    . right; right
      have hs0 : 0 < s := by
        cases s with
        | zero => simp [stride] at hr_lt; omega
        | succ s' => exact Nat.zero_lt_succ s'
      let r' := r - 1
      have hr'_lt : r' < (s + 1) * s := by dsimp only [stride] at hr_lt; omega
      let j : Fin (s + 1) := Fin.mk (r' / s) ((Nat.div_lt_iff_lt_mul hs0).mpr hr'_lt)
      let k : Fin s := Fin.mk (r' % s) (Nat.mod_lt r' hs0)
      have hjk : r - 1 = j.val * s + k.val := by
        have h := (Nat.div_add_mod r' s).symm
        rw [Nat.mul_comm] at h; exact h
      refine Exists.intro i (Exists.intro j (Exists.intro k (Fin.ext ?_)))
      dsimp only [t412Alpha]; dsimp only [off] at hdiv; omega

private theorem t412Impl_eval_true {N : Nat} (a b : Lit2 N) (Z : BoolVec N) :
    (t412Impl a b).eval Z = true <-> (a.eval Z = true -> b.eval Z = true) := by
  dsimp only [Clause2.eval, t412Impl]
  rw [Bool.or_eq_true, Lit2.eval_neg]
  cases a.eval Z <;> cases b.eval Z <;> simp

private theorem t412_eval_iff {n : Nat} (s : Nat) (hs : 2 <= s) (T : DistinctKCNF n (s + 1))
    (Z : BoolVec (thm412Vars n T.length s)) :
    (reduceDistinctKToTwoSAT s hs T).eval Z = true <->
      forall (i : Fin T.length) (j : Fin (s + 1)),
        (Z (t412Z i) = true -> (t412LiftLit ((T.get i).lits j)).eval Z = true) /\
        ((t412LiftLit ((T.get i).lits j)).eval Z = true ->
          Z (t412Alpha i j (Fin.mk 0 (by omega))) = true) /\
        (forall k : Fin (s - 1),
          Z (t412Alpha i j (Fin.mk k.val (by have := k.isLt; omega))) = true ->
          Z (t412Alpha i j (Fin.mk (k.val + 1) (by have := k.isLt; omega))) = true) := by
  dsimp only [reduceDistinctKToTwoSAT, TwoCNF.eval]
  rw [List.all_eq_true]
  constructor
  . intro hall i j
    have hz := (t412Impl_eval_true _ _ Z).mp (hall _ (List.mem_flatMap.mpr (Exists.intro i
      (And.intro (List.mem_finRange i) (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr (Exists.intro j (And.intro (List.mem_finRange j) rfl)))))))))
    have he := (t412Impl_eval_true _ _ Z).mp (hall _ (List.mem_flatMap.mpr (Exists.intro i
      (And.intro (List.mem_finRange i) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr (Exists.intro j (And.intro (List.mem_finRange j) rfl)))))))))
    refine And.intro (fun h => hz (by simp [Lit2.eval, h]))
      (And.intro (fun h => by simpa [Lit2.eval] using he h) (fun k hk => ?_))
    have hch := (t412Impl_eval_true _ _ Z).mp (hall _ (List.mem_flatMap.mpr (Exists.intro i
      (And.intro (List.mem_finRange i) (List.mem_append_right _ (List.mem_flatMap.mpr
        (Exists.intro j (And.intro (List.mem_finRange j)
          (List.mem_map.mpr (Exists.intro k (And.intro (List.mem_finRange k) rfl)))))))))))
    simpa [Lit2.eval] using hch (by simpa [Lit2.eval] using hk)
  . intro hprop c hc
    match List.mem_flatMap.mp hc with
    | Exists.intro i (And.intro _ hc1) =>
      simp only [List.mem_append] at hc1
      rcases hc1 with (hz | he) | hch
      . match List.mem_map.mp hz with
        | Exists.intro j (And.intro _ heqc) =>
          subst heqc; exact (t412Impl_eval_true _ _ Z).mpr (fun h =>
            (hprop i j).1 (by simpa [Lit2.eval] using h))
      . match List.mem_map.mp he with
        | Exists.intro j (And.intro _ heqc) =>
          subst heqc; exact (t412Impl_eval_true _ _ Z).mpr (fun h => by
            simpa [Lit2.eval] using (hprop i j).2.1 h)
      . match List.mem_flatMap.mp hch with
        | Exists.intro j (And.intro _ hj) =>
          match List.mem_map.mp hj with
          | Exists.intro k (And.intro _ heqc) =>
            subst heqc; exact (t412Impl_eval_true _ _ Z).mpr (fun h => by
              simpa [Lit2.eval] using (hprop i j).2.2 k (by simpa [Lit2.eval] using h))

private theorem t412_orig_contains_ne_Z {n m s : Nat} (L : List (Fin n)) (i : Fin m) :
    (L.map (t412Orig (m := m) (s := s))).contains (t412Z i) = false := by
  cases hc : (L.map (t412Orig (m := m) (s := s))).contains (t412Z i)
  . rfl
  . match List.mem_map.mp (contains_true_iff_mem.mp hc) with
    | Exists.intro _ (And.intro _ heq) => exact absurd heq (t412Orig_ne_Z _ i)

private theorem t412_orig_contains_ne_Alpha {n m s : Nat} (L : List (Fin n))
    (i : Fin m) (j : Fin (s + 1)) (k : Fin s) :
    (L.map (t412Orig (m := m) (s := s))).contains (t412Alpha i j k) = false := by
  cases hc : (L.map (t412Orig (m := m) (s := s))).contains (t412Alpha i j k)
  . rfl
  . match List.mem_map.mp (contains_true_iff_mem.mp hc) with
    | Exists.intro _ (And.intro _ heq) => exact absurd heq (t412Orig_ne_Alpha _ i j k)

/-- **Theorem 4.12 (`Roy06`, p. 518, `[Roy06-P2-2]` repaired):** for every fixed `s >= 2`,
`delta(1, s)-2-SAT` is `NP`-complete: `checkDeltaRSBool 1 s` verifies `delta(1, s)`-models
in polynomial time, and distinct-variable `(s + 1)`-SAT Karp-reduces to non-tautological `2-SAT`
via `reduceDistinctKToTwoSAT s hs` (which composes with `pad3SATToDistinct s hs` from 3-SAT). -/
theorem theorem4_12_delta1s_2SAT_NP_complete {n : Nat} (s : Nat) (hs : 2 <= s)
    (T : DistinctKCNF n (s + 1)) :
    (forall (phi : TwoCNF n) (X : BoolVec n),
      checkDeltaRSBool 1 s phi.eval X = true <-> IsDeltaRSModel 1 s (modOfTwo phi) X) /\
    (reduceDistinctKToTwoSAT s hs T).NonTaut /\
    (IsSatDistinctK T <-> Exists fun Y : BoolVec (thm412Vars n T.length s) =>
      IsDeltaRSModel 1 s (modOfTwo (reduceDistinctKToTwoSAT s hs T)) Y) := by
  let T' := reduceDistinctKToTwoSAT s hs T
  let N := thm412Vars n T.length s
  refine And.intro (fun phi X => checkDeltaRSBool_eq_true_iff 1 s phi.eval X)
    (And.intro (reduceDistinctKToTwoSAT_nonTaut s hs T) (Iff.intro ?_ ?_))
  . intro hsat
    cases hsat with
    | intro X hX =>
      let Y : BoolVec N := fun z =>
        if hz : z.val < n then X (Fin.mk z.val hz)
        else if (z.val - n) % (1 + (s + 1) * s) = 0 then false else true
      have hY_orig : forall x : Fin n, Y (t412Orig x) = X x := fun x => by
        dsimp only [Y, t412Orig]; simp [x.isLt]
      have hY_Z : forall i : Fin T.length, Y (t412Z i) = false := fun i => by
        have hlt : Not ((t412Z (n := n) (s := s) i).val < n) := by dsimp only [t412Z]; omega
        dsimp only [Y, t412Z] at hlt
        dsimp only [Y, t412Z]
        simp [hlt]
      have hY_alpha : forall i j k, Y (t412Alpha (n := n) i j k) = true := fun i j k => by
        have hlt : Not ((t412Alpha (n := n) i j k).val < n) := by dsimp only [t412Alpha]; omega
        have hrem_lt : 1 + j.val * s + k.val < 1 + (s + 1) * s := by
          have hj := j.isLt; have hk := k.isLt
          have hjs : (j.val + 1) * s <= (s + 1) * s := Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, Nat.one_mul] at hjs; omega
        have hmod : ((t412Alpha (n := n) i j k).val - n) % (1 + (s + 1) * s) =
            1 + j.val * s + k.val := by
          dsimp only [t412Alpha]
          have hsub : n + i.val * (1 + (s + 1) * s) + 1 + j.val * s + k.val - n =
              (1 + j.val * s + k.val) + (1 + (s + 1) * s) * i.val := by
            rw [Nat.mul_comm i.val]; omega
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
        dsimp only [Y]; simp [hlt, hmod]
      have hY_mod : T'.eval Y = true := (t412_eval_iff s hs T Y).mpr (fun i j =>
        And.intro (fun h => by rw [hY_Z] at h; cases h)
          (And.intro (fun _ => hY_alpha i j _) (fun _ _ => hY_alpha i j _)))
      refine Exists.intro Y (And.intro hY_mod (fun B hB => ?_))
      cases (countFin_le_one_iff B).mp hB with
      | inl hB0 =>
        subst hB0
        exact Exists.intro (emptyMask N)
          (And.intro (by rw [countFin_emptyMask]; exact Nat.zero_le s)
            (And.intro (disjointMask_empty_left _) (by
              dsimp only [modOfTwo]
              rw [flipMask_emptyMask, flipMask_emptyMask]
              exact hY_mod)))
      | inr hBb =>
        cases hBb with
        | intro b hb =>
          subst hb
          rcases t412_fin_cases b with hbx | hbi | hba
          . cases hbx with
            | intro x hbx =>
              refine Exists.intro (emptyMask N)
                (And.intro (by rw [countFin_emptyMask]; exact Nat.zero_le s)
                  (And.intro (disjointMask_empty_right _) ?_))
              rw [flipMask_emptyMask]
              refine (t412_eval_iff s hs T _).mpr (fun i j => And.intro
                (fun h => by
                  have hne : Not (t412Z (n := n) (s := s) i = t412Orig x) :=
                    fun h2 => t412Orig_ne_Z x i h2.symm
                  dsimp only [flipMask, singleMask] at h
                  rw [hbx, decide_eq_false hne, Bool.xor_false, hY_Z] at h; cases h)
                (And.intro
                  (fun _ => by
                    have hne : Not (t412Alpha (n := n) i j (Fin.mk 0 (by omega)) =
                        t412Orig x) := fun h2 => t412Orig_ne_Alpha x i j _ h2.symm
                    dsimp only [flipMask, singleMask]
                    rw [hbx, decide_eq_false hne, Bool.xor_false, hY_alpha])
                  (fun k _ => by
                    have hne : Not (t412Alpha (n := n) i j (Fin.mk (k.val + 1)
                        (by have := k.isLt; omega)) = t412Orig x) :=
                      fun h2 => t412Orig_ne_Alpha x i j _ h2.symm
                    dsimp only [flipMask, singleMask]
                    rw [hbx, decide_eq_false hne, Bool.xor_false, hY_alpha])))
          . cases hbi with
            | intro i hbi =>
              let ci := T.get i
              let L0 : List (Fin n) :=
                ((List.finRange (s + 1)).filter (fun j => !(ci.lits j).eval X)).map
                  (fun j => (ci.lits j).var)
              let L : List (Fin N) := L0.map t412Orig
              have hL_nd : L.Nodup := by
                apply nodup_map_of_inj (fun a b hab => t412Orig_inj hab)
                apply nodup_map_of_inj
                . intro a b hab
                  exact Classical.byContradiction (fun hne => ci.distinct a b hne hab)
                . exact (List.nodup_finRange _).filter _
              have hL_len : L.length <= s := by
                have hci := List.all_eq_true.mp hX ci (List.get_mem T i)
                match List.any_eq_true.mp hci with
                | Exists.intro j0 (And.intro _ hj0) =>
                  have hlt := nodup_length_lt_of_ssubset
                    ((List.nodup_finRange (s + 1)).filter (fun j => !(ci.lits j).eval X))
                    (fun z _ => List.mem_finRange z) (List.mem_finRange j0)
                    (fun hm => by have hf := (List.mem_filter.mp hm).2; rw [hj0] at hf; cases hf)
                  rw [List.length_finRange] at hlt
                  dsimp only [L, L0]; rw [List.length_map, List.length_map]; omega
              let R : BoolMask N := fun z => L.contains z
              let Z := flipMask (flipMask Y (singleMask b)) R
              refine Exists.intro R (And.intro (by rw [countFin_contains_nodup hL_nd]; exact hL_len)
                (And.intro (fun z hz => by
                  have hzb : z = b := of_decide_eq_true hz
                  subst hzb; rw [hbi]; exact t412_orig_contains_ne_Z L0 i) ?_))
              refine (t412_eval_iff s hs T Z).mpr (fun i' j' => And.intro ?_ (And.intro ?_ ?_))
              . intro hzi'
                by_cases hii' : i' = i
                . have hflip : R (t412Orig (ci.lits j').var) = !((ci.lits j').eval X) := by
                    dsimp only [R, L, L0]
                    cases hjX : (ci.lits j').eval X
                    . exact contains_true_iff_mem.mpr (List.mem_map.mpr (Exists.intro (ci.lits j').var
                        (And.intro (List.mem_map.mpr (Exists.intro j' (And.intro
                          (List.mem_filter.mpr (And.intro (List.mem_finRange j')
                            (by simp [hjX]))) rfl))) rfl)))
                    . cases hc : ((L0.map (t412Orig (m := T.length) (s := s))).contains
                          (t412Orig (ci.lits j').var))
                      . rfl
                      . match List.mem_map.mp (contains_true_iff_mem.mp hc) with
                        | Exists.intro v (And.intro hv heqv) =>
                          have hveq : v = (ci.lits j').var := t412Orig_inj heqv
                          subst hveq
                          match List.mem_map.mp hv with
                          | Exists.intro j2 (And.intro hj2m heq2) =>
                            have heq_j : j2 = j' := Classical.byContradiction (fun hne =>
                              ci.distinct j2 j' hne heq2)
                            rw [heq_j] at hj2m
                            have hf := (List.mem_filter.mp hj2m).2; rw [hjX] at hf; cases hf
                  have hZi : Z (t412Orig (ci.lits j').var) =
                      xor (X (ci.lits j').var) (!((ci.lits j').eval X)) := by
                    dsimp only [Z, flipMask, singleMask]
                    rw [hbi, decide_eq_false (t412Orig_ne_Z _ i), Bool.xor_false, hY_orig, hflip]
                  rw [hii']
                  cases hlit : ci.lits j' with
                  | mk vx px =>
                    dsimp only [t412LiftLit, Lit2.eval]
                    rw [hlit] at hZi; dsimp only [Lit2.eval] at hZi; rw [hZi]
                    cases px <;> cases X vx <;> rfl
                . exfalso
                  have hne_z : Not (t412Z (n := n) (s := s) i' = b) := fun h =>
                    hii' (t412Z_inj (h.trans hbi))
                  dsimp only [Z, flipMask, singleMask, R, L] at hzi'
                  rw [decide_eq_false hne_z, Bool.xor_false, t412_orig_contains_ne_Z L0 i',
                      Bool.xor_false, hY_Z] at hzi'
                  cases hzi'
              . intro _
                dsimp only [Z, flipMask, singleMask, R, L]
                rw [hbi, decide_eq_false (Ne.symm (t412Z_ne_Alpha i i' j' _)),
                    Bool.xor_false, t412_orig_contains_ne_Alpha L0 i' j' _, Bool.xor_false,
                    hY_alpha]
              . intro k' _
                dsimp only [Z, flipMask, singleMask, R, L]
                rw [hbi, decide_eq_false (Ne.symm (t412Z_ne_Alpha i i' j' _)),
                    Bool.xor_false, t412_orig_contains_ne_Alpha L0 i' j' _, Bool.xor_false,
                    hY_alpha]
          . refine Exists.elim hba (fun i h1 => Exists.elim h1 (fun j h2 => Exists.elim h2 (fun k hb_eq => ?_)))
            clear hba h1 h2
            let ci := T.get i
            let pref : List (Fin N) :=
              ((List.finRange s).filter (fun k' => decide (k'.val < k.val))).map
                (fun k' => t412Alpha (n := n) i j k')
            let tail : List (Fin N) :=
              if (ci.lits j).eval X then [t412Orig (m := T.length) (s := s) (ci.lits j).var] else []
            let L : List (Fin N) := pref ++ tail
            have hL_nd : L.Nodup := by
              have hp_nd : pref.Nodup := nodup_map_of_inj (fun a b hab => (t412Alpha_inj hab).2.2)
                ((List.nodup_finRange s).filter _)
              have ht_nd : tail.Nodup := by
                dsimp only [tail]; cases (ci.lits j).eval X
                . exact List.nodup_nil
                . exact List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)
              refine List.nodup_append.mpr (And.intro hp_nd (And.intro ht_nd ?_))
              intro x hx y hy heq
              subst heq
              match List.mem_map.mp hx with
              | Exists.intro k' (And.intro _ heqk) =>
                dsimp only [tail] at hy
                cases hcx : (ci.lits j).eval X
                . rw [hcx] at hy; exact absurd hy List.not_mem_nil
                . rw [hcx] at hy
                  have hy' : x = t412Orig (ci.lits j).var := by simpa using hy
                  exact absurd (hy'.symm.trans heqk.symm) (t412Orig_ne_Alpha _ i j k')
            have hL_len : L.length <= s := by
              have hlt := nodup_length_lt_of_ssubset
                ((List.nodup_finRange s).filter (fun k' => decide (k'.val < k.val)))
                (fun z _ => List.mem_finRange z) (List.mem_finRange k)
                (fun hm => by have hf := (List.mem_filter.mp hm).2; simp at hf)
              rw [List.length_finRange] at hlt
              have hp_len : pref.length <= s - 1 := by
                dsimp only [pref]; rw [List.length_map]; omega
              have ht_len : tail.length <= 1 := by
                dsimp only [tail]; cases (ci.lits j).eval X <;> simp
              dsimp only [L]; rw [List.length_append]; omega
            let R : BoolMask N := fun z => L.contains z
            let Z := flipMask (flipMask Y (singleMask b)) R
            refine Exists.intro R (And.intro (by rw [countFin_contains_nodup hL_nd]; exact hL_len)
              (And.intro ?_ ?_))
            . intro z hz
              have hzb : z = b := of_decide_eq_true hz
              subst hzb; rw [hb_eq]
              cases hRc : R (t412Alpha i j k)
              . rfl
              . rcases List.mem_append.mp (contains_true_iff_mem.mp hRc) with hp | ht
                . match List.mem_map.mp hp with
                  | Exists.intro k' (And.intro hk'm heqk) =>
                    have hk' := (t412Alpha_inj heqk).2.2
                    have hkf := (List.mem_filter.mp hk'm).2
                    rw [hk'] at hkf; simp at hkf
                . dsimp only [tail] at ht
                  cases hcx : (ci.lits j).eval X
                  . rw [hcx] at ht; cases ht
                  . rw [hcx] at ht
                    have hteq : t412Alpha i j k = t412Orig (ci.lits j).var := by simpa using ht
                    exact absurd hteq.symm (t412Orig_ne_Alpha _ i j k)
            . refine (t412_eval_iff s hs T Z).mpr (fun i' j' => And.intro ?_ (And.intro ?_ ?_))
              . intro hzi'
                exfalso
                have hR_z : R (t412Z i') = false := by
                  cases hRc : R (t412Z i')
                  . rfl
                  . rcases List.mem_append.mp (contains_true_iff_mem.mp hRc) with hp | ht
                    . match List.mem_map.mp hp with
                      | Exists.intro k' (And.intro _ heq) =>
                        exact absurd heq.symm (t412Z_ne_Alpha i' i j k')
                    . dsimp only [tail] at ht
                      cases hcx : (ci.lits j).eval X
                      . rw [hcx] at ht; cases ht
                      . rw [hcx] at ht
                        have hteq : t412Z (s := s) i' = t412Orig (m := T.length) (s := s) (ci.lits j).var := by
                          simpa using ht
                        exact absurd hteq.symm (t412Orig_ne_Z _ i')
                dsimp only [Z, flipMask, singleMask] at hzi'
                rw [hb_eq, decide_eq_false (t412Z_ne_Alpha i' i j k),
                    Bool.xor_false, hR_z, Bool.xor_false, hY_Z] at hzi'
                cases hzi'
              . intro hl'
                by_cases hsame : i' = i /\ j' = j
                . exfalso
                  rw [hsame.1, hsame.2] at hl'
                  have hl_orig : (t412LiftLit (ci.lits j)).eval Z = false := by
                    have hne_b : Not (t412Orig (ci.lits j).var = b) := fun h =>
                      t412Orig_ne_Alpha _ i j k (h.trans hb_eq)
                    have hR_o : R (t412Orig (ci.lits j).var) = (ci.lits j).eval X := by
                      dsimp only [R, L]
                      cases hcx : (ci.lits j).eval X
                      . cases hc : L.contains (t412Orig (ci.lits j).var)
                        . rfl
                        . rcases List.mem_append.mp (contains_true_iff_mem.mp hc) with hp | ht
                          . match List.mem_map.mp hp with
                            | Exists.intro k' (And.intro _ heq) =>
                              exact absurd heq.symm (t412Orig_ne_Alpha _ i j k')
                          . dsimp only [tail] at ht; rw [hcx] at ht; cases ht
                      . exact contains_true_iff_mem.mpr (List.mem_append_right _
                          (by dsimp only [tail]; rw [hcx]; exact List.mem_cons_self ..))
                    have hZo : Z (t412Orig (ci.lits j).var) =
                        xor (X (ci.lits j).var) ((ci.lits j).eval X) := by
                      dsimp only [Z, flipMask, singleMask]
                      rw [decide_eq_false hne_b, Bool.xor_false, hY_orig, hR_o]
                    cases hlit : ci.lits j with
                    | mk vx px =>
                      rw [hlit] at hZo
                      dsimp only [t412LiftLit, Lit2.eval] at hl'
                      dsimp only [t412LiftLit, Lit2.eval]
                      dsimp only [Lit2.eval] at hZo
                      rw [hZo]
                      cases px <;> cases X vx <;> rfl
                  rw [hl_orig] at hl'; cases hl'
                . have hne_b : Not (t412Alpha i' j' (Fin.mk 0 (by omega)) = b) := fun h => by
                    have heq := t412Alpha_inj (h.trans hb_eq); exact hsame (And.intro heq.1 heq.2.1)
                  have hR_a : R (t412Alpha i' j' (Fin.mk 0 (by omega))) = false := by
                    cases hRc : R (t412Alpha i' j' (Fin.mk 0 (by omega)))
                    . rfl
                    . rcases List.mem_append.mp (contains_true_iff_mem.mp hRc) with hp | ht
                      . match List.mem_map.mp hp with
                        | Exists.intro k' (And.intro _ heq) =>
                          have heq' := t412Alpha_inj heq
                          exact absurd (And.intro heq'.1.symm heq'.2.1.symm) hsame
                      . dsimp only [tail] at ht
                        cases hcx : (ci.lits j).eval X
                        . rw [hcx] at ht; cases ht
                        . rw [hcx] at ht
                          have hteq : t412Alpha i' j' (Fin.mk 0 (by omega)) =
                              t412Orig (ci.lits j).var := by simpa using ht
                          exact absurd hteq.symm (t412Orig_ne_Alpha _ i' j' _)
                  dsimp only [Z, flipMask, singleMask]
                  rw [decide_eq_false hne_b, Bool.xor_false, hR_a, Bool.xor_false, hY_alpha]
              . intro k' hk'
                by_cases hsame : i' = i /\ j' = j
                . rw [hsame.1, hsame.2] at hk'
                  rw [hsame.1, hsame.2]
                  have hk_lt : k.val < k'.val := Classical.byContradiction (fun hle => by
                    have hle' : k'.val <= k.val := by omega
                    have hZ_f : Z (t412Alpha i j (Fin.mk k'.val
                        (by have := k'.isLt; omega))) = false := by
                      by_cases hkeq : k'.val = k.val
                      . have hkeq' : Fin.mk k'.val (by have := k'.isLt; omega) = k := Fin.ext hkeq
                        have hRb : R b = false := by
                          rw [hb_eq]
                          cases hRc : R (t412Alpha i j k)
                          . rfl
                          . rcases List.mem_append.mp (contains_true_iff_mem.mp hRc) with hp | ht
                            . match List.mem_map.mp hp with
                              | Exists.intro k2 (And.intro hk2m heqk) =>
                                have hk2 := (t412Alpha_inj heqk).2.2
                                have hkf := (List.mem_filter.mp hk2m).2
                                rw [hk2] at hkf; simp at hkf
                            . dsimp only [tail] at ht
                              cases hcx : (ci.lits j).eval X
                              . rw [hcx] at ht; cases ht
                              . rw [hcx] at ht
                                have hteq : t412Alpha i j k = t412Orig (ci.lits j).var := by
                                  simpa using ht
                                exact absurd hteq.symm (t412Orig_ne_Alpha _ i j k)
                        dsimp only [Z, flipMask, singleMask]
                        rw [hkeq', hb_eq.symm, decide_eq_true rfl, hRb, hb_eq, hY_alpha]; rfl
                      . have hk_strict : k'.val < k.val := by omega
                        let kfin : Fin s := Fin.mk k'.val (by have := k'.isLt; omega)
                        have hne_b : Not (t412Alpha i j kfin = b) := fun h => by
                          rw [hb_eq] at h
                          have hkv := congrArg Fin.val (t412Alpha_inj h).2.2
                          exact hkeq hkv
                        have hR_t : R (t412Alpha i j kfin) = true :=
                          contains_true_iff_mem.mpr (List.mem_append_left _ (List.mem_map.mpr
                            (Exists.intro kfin (And.intro (List.mem_filter.mpr
                              (And.intro (List.mem_finRange kfin) (by simp [kfin, hk_strict]))) rfl))))
                        dsimp only [Z, flipMask, singleMask]
                        rw [decide_eq_false hne_b, Bool.xor_false, hR_t, hY_alpha]; rfl
                    rw [hZ_f] at hk'; cases hk')
                  let k1 : Fin s := Fin.mk (k'.val + 1) (by have := k'.isLt; omega)
                  have hne_b : Not (t412Alpha i j k1 = b) := fun h => by
                    rw [hb_eq] at h
                    have hkv := congrArg Fin.val (t412Alpha_inj h).2.2
                    dsimp only [k1] at hkv; omega
                  have hR_f : R (t412Alpha i j k1) = false := by
                    cases hRc : R (t412Alpha i j k1)
                    . rfl
                    . rcases List.mem_append.mp (contains_true_iff_mem.mp hRc) with hp | ht
                      . match List.mem_map.mp hp with
                        | Exists.intro k2 (And.intro hk2m heqk) =>
                          have hk2 := congrArg Fin.val (t412Alpha_inj heqk).2.2
                          have hkf := (List.mem_filter.mp hk2m).2
                          have hlt2 : k2.val < k.val := by simpa using hkf
                          dsimp only [k1] at hk2; omega
                      . dsimp only [tail] at ht
                        cases hcx : (ci.lits j).eval X
                        . rw [hcx] at ht; cases ht
                        . rw [hcx] at ht
                          have hteq : t412Alpha i j k1 = t412Orig (ci.lits j).var := by
                            simpa using ht
                          exact absurd hteq.symm (t412Orig_ne_Alpha _ i j k1)
                  dsimp only [Z, flipMask, singleMask]
                  rw [decide_eq_false hne_b, Bool.xor_false, hR_f, Bool.xor_false, hY_alpha]
                . let k1 : Fin s := Fin.mk (k'.val + 1) (by have := k'.isLt; omega)
                  have hne_b : Not (t412Alpha i' j' k1 = b) := fun h => by
                    have heq := t412Alpha_inj (h.trans hb_eq); exact hsame (And.intro heq.1 heq.2.1)
                  have hR_f : R (t412Alpha i' j' k1) = false := by
                    cases hRc : R (t412Alpha i' j' k1)
                    . rfl
                    . rcases List.mem_append.mp (contains_true_iff_mem.mp hRc) with hp | ht
                      . match List.mem_map.mp hp with
                        | Exists.intro k2 (And.intro _ heq) =>
                          have heq' := t412Alpha_inj heq
                          exact absurd (And.intro heq'.1.symm heq'.2.1.symm) hsame
                      . dsimp only [tail] at ht
                        cases hcx : (ci.lits j).eval X
                        . rw [hcx] at ht; cases ht
                        . rw [hcx] at ht
                          have hteq : t412Alpha i' j' k1 = t412Orig (ci.lits j).var := by
                            simpa using ht
                          exact absurd hteq.symm (t412Orig_ne_Alpha _ i' j' k1)
                  dsimp only [Z, flipMask, singleMask]
                  rw [decide_eq_false hne_b, Bool.xor_false, hR_f, Bool.xor_false, hY_alpha]
  . intro hd
    cases hd with
    | intro Y hY =>
      have hprop := (t412_eval_iff s hs T Y).mp hY.1
      let X : BoolVec n := fun x => Y (t412Orig x)
      refine Exists.intro X ?_
      dsimp only [DistinctKCNF.eval]
      rw [List.all_eq_true]
      intro c hc
      match List.mem_iff_get.mp hc with
      | Exists.intro i heqc =>
        subst heqc
        have hziF : Y (t412Z i) = false := by
          cases hzi : Y (t412Z i)
          . rfl
          . exfalso
            let j0 : Fin (s + 1) := Fin.mk 0 (by omega)
            have hl0 : (t412LiftLit ((T.get i).lits j0)).eval Y = true := (hprop i j0).1 hzi
            have ha0 : Y (t412Alpha i j0 (Fin.mk 0 (by omega))) = true := (hprop i j0).2.1 hl0
            have ha_all : forall t : Nat, forall ht : t < s,
                Y (t412Alpha i j0 (Fin.mk t ht)) = true := by
              intro t
              induction t with
              | zero => intro _; exact ha0
              | succ t' ih =>
                intro ht
                have ht' : t' < s := by omega
                have hts : t' < s - 1 := by omega
                exact (hprop i j0).2.2 (Fin.mk t' hts) (ih ht')
            let b : Fin N := t412Alpha i j0 (Fin.mk (s - 1) (by omega))
            match hY.2 (singleMask b) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
            | Exists.intro R (And.intro hRle (And.intro hdisj hMR)) =>
              let Z := flipMask (flipMask Y (singleMask b)) R
              have hZp := (t412_eval_iff s hs T Z).mp hMR
              have hZb : Z b = false := by
                have hk := (disjointMask_iff_kept_flipped Y (singleMask b) R).mp hdisj
                  b (by simp [singleMask])
                dsimp only [Z]; rw [hk, ha_all (s - 1) (by omega)]; rfl
              have hZa_false : forall t : Nat, forall ht : t < s,
                  Z (t412Alpha i j0 (Fin.mk t ht)) = false := by
                intro t ht
                have hback : forall d : Nat, t + d = s - 1 ->
                    Z (t412Alpha i j0 (Fin.mk t ht)) = false := by
                  intro d
                  induction d generalizing t with
                  | zero =>
                    intro hd0
                    have heq : Fin.mk t ht = Fin.mk (s - 1) (by omega) := Fin.ext (by omega)
                    rw [heq]; exact hZb
                  | succ d' ih =>
                    intro hd1
                    have hts : t < s - 1 := by omega
                    have ht1 : t + 1 < s := by omega
                    have hnext := ih (t + 1) ht1 (by omega)
                    cases hcur : Z (t412Alpha i j0 (Fin.mk t ht))
                    . rfl
                    . have h2 := (hZp i j0).2.2 (Fin.mk t hts) hcur
                      rw [h2] at hnext; cases hnext
                exact hback ((s - 1) - t) (by omega)
              have hZl0 : (t412LiftLit ((T.get i).lits j0)).eval Z = false := by
                cases hv : (t412LiftLit ((T.get i).lits j0)).eval Z
                . rfl
                . have h2 := (hZp i j0).2.1 hv
                  rw [hZa_false 0 (by omega)] at h2; cases h2
              have hZz : Z (t412Z i) = false := by
                cases hz : Z (t412Z i)
                . rfl
                . have h2 := (hZp i j0).1 hz
                  rw [hZl0] at h2; cases h2
              have hR_flip : forall z : Fin N, Not (z = b) -> Z z = !(Y z) -> R z = true :=
                fun z hne hdiff => by
                  dsimp only [Z, flipMask, singleMask] at hdiff
                  rw [decide_eq_false hne, Bool.xor_false] at hdiff
                  cases hRz : R z
                  . rw [hRz] at hdiff; cases Y z <;> simp at hdiff
                  . rfl
              let Lf : List (Fin N) :=
                t412Z i :: t412Orig ((T.get i).lits j0).var ::
                  ((List.finRange (s - 1)).map (fun k => t412Alpha i j0 (Fin.mk k.val (by have := k.isLt; omega))))
              have hLf_nd : Lf.Nodup := by
                refine List.nodup_cons.mpr (And.intro ?_ (List.nodup_cons.mpr (And.intro ?_ ?_)))
                . intro hm
                  cases List.mem_cons.mp hm with
                  | inl h => exact t412Orig_ne_Z _ i h.symm
                  | inr hm2 =>
                    match List.mem_map.mp hm2 with
                    | Exists.intro k (And.intro _ heq) => exact t412Z_ne_Alpha i i j0 _ heq.symm
                . intro hm
                  match List.mem_map.mp hm with
                  | Exists.intro k (And.intro _ heq) => exact t412Orig_ne_Alpha _ i j0 _ heq.symm
                . exact nodup_map_of_inj
                    (f := fun k : Fin (s - 1) => t412Alpha i j0 (Fin.mk k.val (by have := k.isLt; omega)))
                    (fun a b hab => Fin.ext (by
                      have h := congrArg Fin.val (t412Alpha_inj hab).2.2
                      exact h))
                    (List.nodup_finRange (s - 1))
              have hLf_len : Lf.length = s + 1 := by
                dsimp only [Lf]; simp [List.length_map, List.length_finRange]; omega
              have hLf_sub : forall z : Fin N, Membership.mem Lf z -> R z = true := by
                intro z hz
                cases List.mem_cons.mp hz with
                | inl heq =>
                  subst heq
                  exact hR_flip (t412Z i) (t412Z_ne_Alpha i i j0 _) (by rw [hZz, hzi]; rfl)
                | inr hz2 =>
                  cases List.mem_cons.mp hz2 with
                  | inl heq =>
                    subst heq
                    have hne : Not (t412Orig ((T.get i).lits j0).var = b) := t412Orig_ne_Alpha _ i j0 _
                    have hdiff : Z (t412Orig ((T.get i).lits j0).var) =
                        !(Y (t412Orig ((T.get i).lits j0).var)) := by
                      cases hlit : (T.get i).lits j0 with
                      | mk vx px =>
                        rw [hlit] at hl0 hZl0
                        dsimp only [t412LiftLit, Lit2.eval] at hl0 hZl0
                        cases px <;> cases hYv : Y (t412Orig vx) <;> cases hZv : Z (t412Orig vx) <;>
                          (try rw [hYv] at hl0) <;> (try rw [hZv] at hZl0) <;>
                          (try simp at hl0) <;> (try simp at hZl0) <;> simp
                    exact hR_flip _ hne hdiff
                  | inr hm =>
                    match List.mem_map.mp hm with
                    | Exists.intro k (And.intro _ heq) =>
                      subst heq
                      have hne : Not (t412Alpha i j0 (Fin.mk k.val (by have := k.isLt; omega)) = b) :=
                        fun h => by
                          dsimp only [b] at h
                          have hkv := congrArg Fin.val (t412Alpha_inj h).2.2
                          dsimp only at hkv
                          have hklt := k.isLt; omega
                      exact hR_flip _ hne (by
                        rw [hZa_false k.val (by have := k.isLt; omega),
                            ha_all k.val (by have := k.isLt; omega)]; rfl)
              have hcard := nodup_length_le_of_subset hLf_nd (fun z hz =>
                List.mem_filter.mpr (And.intro (List.mem_finRange z) (hLf_sub z hz)))
              dsimp only [N] at hcard
              dsimp only [countFin] at hRle
              rw [List.countP_eq_length_filter] at hRle
              omega
        have hex_j : Exists fun j : Fin (s + 1) => ((T.get i).lits j).eval X = true :=
          Classical.byContradiction (fun hnone => by
          let b : Fin N := t412Z i
          match hY.2 (singleMask b) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
          | Exists.intro R (And.intro hRle (And.intro hdisj hMR)) =>
            let Z := flipMask (flipMask Y (singleMask b)) R
            have hZp := (t412_eval_iff s hs T Z).mp hMR
            have hZb : Z (t412Z i) = true := by
              have hk := (disjointMask_iff_kept_flipped Y (singleMask b) R).mp hdisj
                b (by simp [singleMask])
              dsimp only [Z]; rw [hk, hziF]; rfl
            let Lf : List (Fin N) :=
              (List.finRange (s + 1)).map (fun j => t412Orig ((T.get i).lits j).var)
            have hLf_nd : Lf.Nodup := nodup_map_of_inj (fun a b hab =>
              Classical.byContradiction (fun hne =>
                (T.get i).distinct a b hne (t412Orig_inj hab)))
              (List.nodup_finRange (s + 1))
            have hLf_len : Lf.length = s + 1 := by
              dsimp only [Lf]; rw [List.length_map, List.length_finRange]
            have hLf_sub : forall z : Fin N, Membership.mem Lf z -> R z = true := by
              intro z hz
              match List.mem_map.mp hz with
              | Exists.intro j (And.intro _ heq) =>
                subst heq
                have hjY : ((T.get i).lits j).eval X = false := by
                  cases hb : ((T.get i).lits j).eval X
                  . rfl
                  . exact absurd (Exists.intro j hb) hnone
                have hjZ := (hZp i j).1 hZb
                have hne_b : Not (t412Orig ((T.get i).lits j).var = b) := t412Orig_ne_Z _ i
                dsimp only [Z, flipMask, singleMask] at hjZ
                cases hlit : (T.get i).lits j with
                | mk vx px =>
                  rw [hlit] at hjY hne_b
                  dsimp only [Lit2.eval, X] at hjY
                  dsimp only [t412LiftLit, Lit2.eval, Z, flipMask, singleMask] at hjZ
                  rw [hlit, decide_eq_false hne_b, Bool.xor_false] at hjZ
                  cases hRz : R (t412Orig vx)
                  . rw [hRz] at hjZ
                    cases px <;> cases hYv : Y (t412Orig vx) <;>
                      (try rw [hYv] at hjY hjZ) <;>
                      (try simp at hjY) <;> (try simp at hjZ) <;> simp
                  . rfl
            have hcard := nodup_length_le_of_subset hLf_nd (fun z hz =>
              List.mem_filter.mpr (And.intro (List.mem_finRange z) (hLf_sub z hz)))
            dsimp only [N] at hcard
            dsimp only [countFin] at hRle
            rw [List.countP_eq_length_filter] at hRle
            omega)
        match hex_j with
        | Exists.intro j hj =>
          exact List.any_eq_true.mpr (Exists.intro j (And.intro (List.mem_finRange j) hj))

end PNP.Roy06
