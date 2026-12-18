/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Minamide16StackSignatureAndIndexedSemiringCore
import PNP.Minamide16WeightStructureCore

/-!
# Indexed WPDS Saturation, Termination, and Regular Reachability (Minamide 2016, Sections 4-5)

Zero-Mathlib formalization of Sections 4 and 5 (Subsections 5.1-5.3) of Yasuhiko Minamide,
*"Weighted Pushdown Systems with Indexed Weight Domains"* (*Logical Methods in Computer Science*,
Vol. 12(2:9):1-27, 2016, `doi:10.2168/lmcs-12(2:9)2016`, `arXiv:1603.07790`).

## Main Components

1. **Indexed Weighted Automata (`Definition 4.4`):** `IndexedWAut`, path relation `AutTrans`,
   computable word evaluation `evalAut`, finite joins `FinJoinOf`, and `IsIndexedLUB` equivalence.
2. **Weighted Pushdown Systems (`Definition 5.1`, `Proposition 5.4`):** `IndexedWPDS`,
   signature transitions `WPDSStep`, `w / eps` inductive normal form `WPDSStepWord`,
   configuration transitions `WPDSConfigStep`, and `Proposition 5.4`.
3. **Local Boundedness and Guarded `pre*` Saturation (`Definition 5.5`, `Theorem 5.6`,
   `Lemmas 5.8-5.9`):** Well-founded strict automaton improvement order `AutStrictLtOn`,
   guarded saturation steps, deterministic computable `satRun` and fuel-bounded `satFuel`,
   repaired total-weight corollary, and explicit 4-state `Bool x Bool` single-path witness.
4. **Regular Target Reachability (`Section 5.3`) and `Example 5.7` (`P_ex` Height Witness):**
   Combined automaton-WPDS reduction for `delta_{P, A}` and kernel-verified height-6 witness for
   Figure 1 `P_ex` over `heightIndexedSemiring`.
-/

set_option autoImplicit false

namespace PNP.Minamide16

open PNP.Baudru21

/-! ## Section 1: Finite Joins, Least Upper Bounds, and Indexed Weighted Automata (`Def 4.4`) -/

/-- Sum of a list of weights in `S.D m`. -/
def listAdd {M : Type} [MonoidStr M] (S : IndexedSemiring M) (m : M) : List (S.D m) -> S.D m
  | [] => S.zero m
  | x :: xs => S.add x (listAdd S m xs)

/-- `listAdd` distributes over list append. -/
theorem listAdd_append {M : Type} [MonoidStr M] (S : IndexedSemiring M) (m : M) :
    forall xs ys : List (S.D m), listAdd S m (xs ++ ys) = S.add (listAdd S m xs) (listAdd S m ys)
  | [], ys => (S.zero_add (listAdd S m ys)).symm
  | x :: xs, ys => by simp only [List.cons_append, listAdd, listAdd_append S m xs ys, S.add_assoc]

/-- Left multiplication distributes over `listAdd`. -/
theorem listAdd_map_mul_left {M : Type} [MonoidStr M] (S : IndexedSemiring M) {m1 m2 : M} (a : S.D m1) :
    forall xs : List (S.D m2), S.mul a (listAdd S m2 xs) = listAdd S (MonoidStr.mul m1 m2) (xs.map (S.mul a))
  | [] => S.mul_zero a
  | x :: xs => by simp only [listAdd, List.map_cons, S.left_distrib, listAdd_map_mul_left S a xs]

/-- Right multiplication distributes over `listAdd`. -/
theorem listAdd_map_mul_right {M : Type} [MonoidStr M] (S : IndexedSemiring M) {m1 m2 : M} (b : S.D m2) :
    forall xs : List (S.D m1),
      S.mul (listAdd S m1 xs) b = listAdd S (MonoidStr.mul m1 m2) (xs.map (fun x => S.mul x b))
  | [] => S.zero_mul b
  | x :: xs => by simp only [listAdd, List.map_cons, S.right_distrib, listAdd_map_mul_right S b xs]

/-- Transport commutes with `listAdd`. -/
theorem castD_listAdd {M : Type} [MonoidStr M] (S : IndexedSemiring M) {m1 m2 : M} (h : m1 = m2) :
    forall xs : List (S.D m1), castD S.D h (listAdd S m1 xs) = listAdd S m2 (xs.map (castD S.D h)) := by
  cases h; intro xs; induction xs with
  | nil => rfl
  | cons x xs ih => simp only [listAdd, List.map_cons, castD_rfl]; rw [castD_rfl] at ih; rw [ih]

private theorem castD_mul_assoc {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    {m1 m2 m3 r : M} (hL : MonoidStr.mul m1 (MonoidStr.mul m2 m3) = r)
    (hR : MonoidStr.mul (MonoidStr.mul m1 m2) m3 = r) (a : S.D m1) (b : S.D m2) (c : S.D m3) :
    castD S.D hL (S.mul a (S.mul b c)) = castD S.D hR (S.mul (S.mul a b) c) := by
  rw [<- S.mul_assoc a b c, castD_trans]

private theorem castD_one_mul {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    {m r : M} (h : MonoidStr.mul MonoidStr.one m = r) (hm : m = r) (a : S.D m) :
    castD S.D h (S.mul S.one a) = castD S.D hm a := by
  rw [(castD_eq_iff S.D (MonoidStr.one_mul m)).mp (S.one_mul a), castD_trans]

private theorem castD_mul_one {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    {m r : M} (h : MonoidStr.mul m MonoidStr.one = r) (hm : m = r) (a : S.D m) :
    castD S.D h (S.mul a S.one) = castD S.D hm a := by
  rw [(castD_eq_iff S.D (MonoidStr.mul_one m)).mp (S.mul_one a), castD_trans]

private theorem castD_const {M D : Type} {m1 m2 : M} (h : m1 = m2) (x : D) :
    castD (fun _ => D) h x = x := by
  cases h; rfl

/-- Every element of `ls` is below `listAdd S m ls` in an idempotent indexed semiring. -/
theorem ile_listAdd_of_mem {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M) :
    forall (ls : List (S.D m)) {x : S.D m}, Membership.mem ls x -> ile S x (listAdd S.toIndexedSemiring m ls)
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    simp only [listAdd]
    rcases List.mem_cons.mp h with rfl | hy
    . exact ile_add_left S _ _
    . exact ile_trans S (ile_listAdd_of_mem S m ys hy) (ile_add_right S _ _)

/-- A uniform upper bound on `ls` bounds `listAdd S m ls`. -/
theorem listAdd_ile {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M) (u : S.D m) :
    forall ls : List (S.D m), (forall x, Membership.mem ls x -> ile S x u) -> ile S (listAdd S.toIndexedSemiring m ls) u
  | [], _ => zero_ile S u
  | x :: xs, h => by
    simp only [listAdd]
    exact (add_ile_iff S).mpr (And.intro (h x (List.mem_cons_self ..))
      (listAdd_ile S m u xs (fun y hy => h y (List.mem_cons_of_mem _ hy))))

/-- Pointwise addition of two `finSum` calls. -/
theorem finSum_add {alpha M : Type} [MonoidStr M] (S : IndexedSemiring M) (m : M) (f g : alpha -> S.D m) :
    forall xs : List alpha, finSum S m xs (fun x => S.add (f x) (g x)) = S.add (finSum S m xs f) (finSum S m xs g)
  | [] => (S.zero_add (S.zero m)).symm
  | x :: xs => by
    simp only [finSum, finSum_add S m f g xs]; rw [S.add_assoc, S.add_assoc]; congr 1
    rw [<- S.add_assoc (g x), S.add_comm (g x) (finSum S m xs f), S.add_assoc]

/-- `finSum` of constant `zero` equals `zero`. -/
theorem finSum_zero {alpha M : Type} [MonoidStr M] (S : IndexedSemiring M) (m : M) :
    forall xs : List alpha, finSum S m xs (fun _ => S.zero m) = S.zero m
  | [] => rfl
  | _ :: xs => by simp only [finSum, finSum_zero S m xs, S.zero_add]

/-- Extensional congruence for `finSum`. -/
theorem finSum_congr {alpha M : Type} [MonoidStr M] (S : IndexedSemiring M) (m : M) {f g : alpha -> S.D m} :
    forall xs : List alpha, (forall x, Membership.mem xs x -> f x = g x) -> finSum S m xs f = finSum S m xs g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [finSum]
    rw [h x (List.mem_cons_self ..), finSum_congr S m xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Swapping the order of two finite sums. -/
theorem finSum_comm {alpha beta M : Type} [MonoidStr M] (S : IndexedSemiring M) (m : M)
    (f : alpha -> beta -> S.D m) (ys : List beta) :
    forall xs : List alpha,
      finSum S m xs (fun x => finSum S m ys (fun y => f x y)) =
        finSum S m ys (fun y => finSum S m xs (fun x => f x y))
  | [] => (finSum_zero S m ys).symm
  | x :: xs => by simp only [finSum, finSum_comm S m f ys xs, finSum_add]

/-- A finite sum where all entries other than `x` equal `zero` collapses to `f x`. -/
theorem finSum_eq_single {alpha M : Type} [MonoidStr M]
    (S : IdempotentIndexedSemiring M) (m : M) (f : alpha -> S.D m) (xs : List alpha) (x : alpha)
    (hmem : Membership.mem xs x) (hzero : forall y, Membership.mem xs y -> Not (y = x) -> f y = S.zero m) :
    finSum S.toIndexedSemiring m xs f = f x := by
  refine ile_antisymm S (finSum_ile S m f (f x) xs (fun y hy => ?_)) (ile_finSum_of_mem S m f xs hmem)
  by_cases hyx : y = x
  . subst hyx; exact ile_refl S _
  . rw [hzero y hy hyx]; exact zero_ile S _

/-- Least upper bound predicate in `S.D m` with respect to `ile S`. -/
def IsIndexedLUB {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    (Pred : S.D m -> Prop) (u : S.D m) : Prop :=
  (forall a, Pred a -> ile S a u) /\ (forall b, (forall a, Pred a -> ile S a b) -> ile S u b)

/-- Least upper bounds in `S.D m` are unique. -/
theorem isIndexedLUB_unique {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    {Pred : S.D m -> Prop} {u1 u2 : S.D m} (h1 : IsIndexedLUB S m Pred u1) (h2 : IsIndexedLUB S m Pred u2) :
    u1 = u2 := ile_antisymm S (h1.2 u2 h2.1) (h2.2 u1 h1.1)

/-- Transporting `IsIndexedLUB` across equivalent predicates. -/
theorem isIndexedLUB_congr {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    {P1 P2 : S.D m -> Prop} (heq : forall a, P1 a <-> P2 a) {u : S.D m} (h : IsIndexedLUB S m P1 u) :
    IsIndexedLUB S m P2 u :=
  And.intro (fun a ha => h.1 a ((heq a).mpr ha)) (fun b hb => h.2 b (fun a ha => hb a ((heq a).mp ha)))

/-- Computable witness that `u` is a finite sum of weights satisfying `Pred`. -/
def FinJoinOf {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    (Pred : S.D m -> Prop) (u : S.D m) : Prop :=
  Exists fun ls : List (S.D m) => (forall a, Membership.mem ls a -> Pred a) /\ u = listAdd S.toIndexedSemiring m ls

/-- Any upper bound of `Pred` that is also a finite join of `Pred` is the exact `IsIndexedLUB`. -/
theorem isIndexedLUB_of_ub_and_finJoinOf {M : Type} [MonoidStr M]
    (S : IdempotentIndexedSemiring M) (m : M) {Pred : S.D m -> Prop} {u : S.D m}
    (hub : forall a, Pred a -> ile S a u) (hfj : FinJoinOf S m Pred u) : IsIndexedLUB S m Pred u := by
  refine And.intro hub (fun b hb => ?_)
  match hfj with
  | Exists.intro ls (And.intro hls heq) => rw [heq]; exact listAdd_ile S m b ls (fun a ha => hb a (hls a ha))

/-- `zero m` is a `FinJoinOf` of any predicate. -/
theorem finJoinOf_zero {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    (Pred : S.D m -> Prop) : FinJoinOf S m Pred (S.zero m) :=
  Exists.intro [] (And.intro (fun _ h => nomatch h) rfl)

/-- A single element satisfying `Pred` is a `FinJoinOf` of `Pred`. -/
theorem finJoinOf_single {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    {Pred : S.D m -> Prop} {a : S.D m} (ha : Pred a) : FinJoinOf S m Pred a :=
  Exists.intro [a] (And.intro (fun _ hx => by rcases List.mem_cons.mp hx with rfl | hn; exact ha; exact nomatch hn)
    (S.add_zero a).symm)

/-- Binary sums preserve `FinJoinOf`. -/
theorem finJoinOf_add {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    {Pred : S.D m -> Prop} {a b : S.D m} (ha : FinJoinOf S m Pred a) (hb : FinJoinOf S m Pred b) :
    FinJoinOf S m Pred (S.add a b) := by
  match ha, hb with
  | Exists.intro ls1 (And.intro h1 heq1), Exists.intro ls2 (And.intro h2 heq2) =>
    refine Exists.intro (ls1 ++ ls2) (And.intro (fun x hx => ?_) ?_)
    . rcases List.mem_append.mp hx with hx1 | hx2; exact h1 x hx1; exact h2 x hx2
    . rw [listAdd_append, <- heq1, <- heq2]

/-- Finite sums preserve `FinJoinOf`. -/
theorem finJoinOf_finSum {alpha M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    (Pred : S.D m -> Prop) (f : alpha -> S.D m) :
    forall xs : List alpha, (forall x, Membership.mem xs x -> FinJoinOf S m Pred (f x)) ->
      FinJoinOf S m Pred (finSum S.toIndexedSemiring m xs f)
  | [], _ => finJoinOf_zero S m Pred
  | x :: xs, h => finJoinOf_add S m (h x (List.mem_cons_self ..))
      (finJoinOf_finSum S m Pred f xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Monotonicity of `FinJoinOf` under predicate implication. -/
theorem finJoinOf_mono {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    {P1 P2 : S.D m -> Prop} (himp : forall a, P1 a -> P2 a) {u : S.D m}
    (h : FinJoinOf S m P1 u) : FinJoinOf S m P2 u := by
  match h with
  | Exists.intro ls (And.intro hls heq) => exact Exists.intro ls (And.intro (fun a ha => himp a (hls a ha)) heq)

private def listProdMul {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    {m1 m2 : M} : List (S.D m1) -> List (S.D m2) -> List (S.D (MonoidStr.mul m1 m2))
  | [], _ => []
  | a :: xs, ys => ys.map (S.mul a) ++ listProdMul S xs ys

private theorem listAdd_listProdMul {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    {m1 m2 : M} (ys : List (S.D m2)) :
    forall xs : List (S.D m1),
      listAdd S (MonoidStr.mul m1 m2) (listProdMul S xs ys) =
        S.mul (listAdd S m1 xs) (listAdd S m2 ys)
  | [] => (S.zero_mul _).symm
  | x :: xs => by
    simp only [listProdMul, listAdd_append, listAdd, S.right_distrib,
      <- listAdd_map_mul_left S x ys, <- listAdd_listProdMul S ys xs]

private theorem mem_listProdMul {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    {m1 m2 : M} {ys : List (S.D m2)} :
    forall {xs : List (S.D m1)} {c : S.D (MonoidStr.mul m1 m2)},
      Membership.mem (listProdMul S xs ys) c ->
      Exists fun a => Exists fun b =>
        Membership.mem xs a /\ Membership.mem ys b /\ c = S.mul a b
  | [], _, h => nomatch h
  | x :: xs, c, h => by
    simp only [listProdMul, List.mem_append, List.mem_map] at h
    rcases h with hex | htail
    . match hex with
      | Exists.intro b (And.intro hb heq) =>
        exact Exists.intro x (Exists.intro b (And.intro (List.mem_cons_self ..)
          (And.intro hb heq.symm)))
    . match mem_listProdMul S htail with
      | Exists.intro a (Exists.intro b (And.intro ha (And.intro hb heq))) =>
        exact Exists.intro a (Exists.intro b (And.intro (List.mem_cons_of_mem _ ha)
          (And.intro hb heq)))

/-- Indexed multiplication preserves `FinJoinOf`. -/
theorem finJoinOf_mul {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M)
    {m1 m2 : M} {P1 : S.D m1 -> Prop} {P2 : S.D m2 -> Prop} {a : S.D m1} {b : S.D m2}
    (ha : FinJoinOf S m1 P1 a) (hb : FinJoinOf S m2 P2 b) :
    FinJoinOf S (MonoidStr.mul m1 m2)
      (fun c => Exists fun x => Exists fun y => P1 x /\ P2 y /\ c = S.mul x y)
      (S.mul a b) := by
  match ha, hb with
  | Exists.intro xs (And.intro hxs heqa), Exists.intro ys (And.intro hys heqb) =>
    refine Exists.intro (listProdMul S.toIndexedSemiring xs ys) (And.intro (fun c hc => ?_) ?_)
    . match mem_listProdMul S.toIndexedSemiring hc with
      | Exists.intro x (Exists.intro y (And.intro hx (And.intro hy hceq))) =>
        exact Exists.intro x (Exists.intro y (And.intro (hxs x hx) (And.intro (hys y hy) hceq)))
    . rw [heqa, heqb, listAdd_listProdMul]

/-- Mapping a predicate along `castD` preserves `FinJoinOf`. -/
theorem finJoinOf_castD {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M)
    {m1 m2 : M} (h : m1 = m2) {P1 : S.D m1 -> Prop} {P2 : S.D m2 -> Prop}
    (hmap : forall x, P1 x -> P2 (castD S.D h x)) {u : S.D m1}
    (hfj : FinJoinOf S m1 P1 u) : FinJoinOf S m2 P2 (castD S.D h u) := by
  subst h
  exact finJoinOf_mono S m1 (fun x hx => by simpa [castD_rfl] using hmap x hx) hfj

/-- Left multiplication preserves `FinJoinOf` with mapped predicate. -/
theorem finJoinOf_mul_left {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M)
    {m1 m2 : M} (a : S.D m1) {Pred : S.D m2 -> Prop} {b : S.D m2}
    (hb : FinJoinOf S m2 Pred b) :
    FinJoinOf S (MonoidStr.mul m1 m2)
      (fun c => Exists fun y => Pred y /\ c = S.mul a y) (S.mul a b) := by
  refine finJoinOf_mono S (MonoidStr.mul m1 m2) ?_
    (finJoinOf_mul S (finJoinOf_single S m1 (a := a) rfl) hb)
  intro c hc
  match hc with
  | Exists.intro x (Exists.intro y (And.intro hx (And.intro hy hceq))) =>
    rw [<- hx] at hceq
    exact Exists.intro y (And.intro hy hceq)

/-- Weighted automaton over an indexed semiring `S` on `List Gamma` (**Definition 4.4**). -/
structure IndexedWAut {Gamma : Type} (S : IdempotentIndexedSemiring (List Gamma)) (Q : Type) where
  -- Weight assigned to single-symbol transition `(q, g, q')`.
  edge : Q -> (g : Gamma) -> Q -> S.D [g]

/-- Inductive multi-step transition relation `q --(w | a)-->_A q'` (**Definition 4.4**). -/
inductive AutTrans {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    (A : IndexedWAut S Q) : Q -> (w : List Gamma) -> Q -> S.D w -> Prop where
  | nil (q : Q) : AutTrans A q [] q S.one
  | single (q q' : Q) (g : Gamma) : AutTrans A q [g] q' (A.edge q g q')
  | concat {q q'' q' : Q} {w1 w2 : List Gamma} {a1 : S.D w1} {a2 : S.D w2} :
      AutTrans A q w1 q'' a1 -> AutTrans A q'' w2 q' a2 ->
      AutTrans A q (w1 ++ w2) q' (S.mul a1 a2)

/-- Empty-word transitions force state equality and weight `S.one`. -/
theorem autTrans_nil_inv {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    {A : IndexedWAut S Q} {q q' : Q} {w : List Gamma} {a : S.D w}
    (ht : AutTrans A q w q' a) (hw : w = []) :
    q = q' /\ castD S.D hw a = S.one := by
  induction ht with
  | nil p => exact And.intro rfl rfl
  | single _ _ _ => cases hw
  | concat h1 h2 ih1 ih2 =>
    have hnil := List.append_eq_nil_iff.mp hw
    match ih1 hnil.1, ih2 hnil.2 with
    | And.intro hq1 ha1, And.intro hq2 ha2 =>
      refine And.intro (hq1.trans hq2) ?_
      have hw1 := hnil.1; have hw2 := hnil.2
      subst hw1; subst hw2
      simp only [castD_rfl] at ha1 ha2 |-
      rw [ha1, ha2]
      exact S.one_mul S.one

/-- Single-symbol transitions have weight equal to the single edge weight. -/
theorem autTrans_single_inv {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    {A : IndexedWAut S Q} {q q' : Q} {w : List Gamma} {a : S.D w}
    (ht : AutTrans A q w q' a) :
    forall g : Gamma, forall hw : w = [g], castD S.D hw a = A.edge q g q' := by
  induction ht with
  | nil _ => intro _ hw; cases hw
  | single p p' g0 =>
    intro g hw
    injection hw with hg
    subst hg
    rfl
  | concat h1 h2 ih1 ih2 =>
    rename_i qm u1 u2 b1 b2
    intro g hw
    cases u1 with
    | nil =>
      match autTrans_nil_inv h1 rfl with
      | And.intro hq hb1 =>
        subst hq
        simp only [castD_rfl] at hb1
        have hw' : u2 = [g] := by simpa using hw
        have hb2 := ih2 g hw'
        subst hw'
        simp only [castD_rfl] at hb2 |-
        rw [hb1, hb2]
        exact (castD_rfl S.D _).symm.trans ((castD_irrel S.D _ rfl _).symm.trans (S.one_mul _))
    | cons x u1' =>
      cases u1' with
      | nil =>
        injection hw with hx hu2
        have hx' : x = g := hx
        have hu2' : u2 = [] := hu2
        subst hx'; subst hu2'
        match autTrans_nil_inv h2 rfl with
        | And.intro hq hb2 =>
          subst hq
          simp only [castD_rfl] at hb2
          have hb1 := ih1 x rfl
          simp only [castD_rfl] at hb1 |-
          rw [hb1, hb2]
          exact (castD_rfl S.D _).symm.trans ((castD_irrel S.D _ rfl _).symm.trans (S.mul_one _))
      | cons _ _ =>
        injection hw with _ hnil
        cases hnil

/-- Splitting any `AutTrans` along `w1 ++ w2` at the exact boundary. -/
theorem autTrans_split_append {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)}
    {Q : Type} {A : IndexedWAut S Q} {q q' : Q} {w : List Gamma} {a : S.D w}
    (ht : AutTrans A q w q' a) :
    forall (w1 w2 : List Gamma) (hw : w = w1 ++ w2),
      Exists fun q'' : Q => Exists fun a1 : S.D w1 => Exists fun a2 : S.D w2 =>
        AutTrans A q w1 q'' a1 /\ AutTrans A q'' w2 q' a2 /\
        castD S.D hw a = S.mul a1 a2 := by
  induction ht with
  | nil p =>
    intro w1 w2 hw
    have hnil := List.append_eq_nil_iff.mp hw.symm
    cases hnil with | intro h1 h2 =>
    subst h1; subst h2
    exact Exists.intro p (Exists.intro S.one (Exists.intro S.one
      (And.intro (AutTrans.nil p) (And.intro (AutTrans.nil p) (S.one_mul S.one).symm))))
  | single p p' g =>
    intro w1 w2 hw
    cases w1 with
    | nil =>
      cases w2 with
      | nil => cases hw
      | cons g2 w2' =>
        injection hw with hg hw2'
        subst hg; subst hw2'
        exact Exists.intro p (Exists.intro S.one (Exists.intro (A.edge p g p')
          (And.intro (AutTrans.nil p) (And.intro (AutTrans.single p p' g)
            (S.one_mul (A.edge p g p')).symm))))
    | cons g1 w1' =>
      cases w1' with
      | nil =>
        injection hw with hg hw2
        subst hg
        have hw2' : w2 = [] := hw2.symm
        subst hw2'
        exact Exists.intro p' (Exists.intro (A.edge p g p') (Exists.intro S.one
          (And.intro (AutTrans.single p p' g) (And.intro (AutTrans.nil p')
            (S.mul_one (A.edge p g p')).symm))))
      | cons _ _ => cases hw
  | concat h1 h2 ih1 ih2 =>
    rename_i q0 qm qf u1 u2 b1 b2
    intro w1 w2 hw
    rcases list_prefix_dichotomy hw with _hl | _hr
    . cases _hl with | intro r _hr =>
      cases _hr with | intro hw1 hu2 =>
      subst hw1
      match ih2 r w2 hu2 with
      | Exists.intro qmid (Exists.intro c1 (Exists.intro c2 (And.intro hc1 (And.intro hc2 hceq)))) =>
        refine Exists.intro qmid (Exists.intro (S.mul b1 c1) (Exists.intro c2
          (And.intro (AutTrans.concat h1 hc1) (And.intro hc2 ?_))))
        have hce : b2 = castD S.D hu2.symm (S.mul c1 c2) :=
          (castD_eq_iff S.D hu2).mp hceq
        rw [hce, S.mul_castD_right, castD_trans]
        exact castD_mul_assoc S.toIndexedSemiring _ rfl b1 c1 c2
    . cases _hr with | intro r _hr =>
      cases _hr with | intro hu1 hw2 =>
      subst hw2
      match ih1 w1 r hu1 with
      | Exists.intro qmid (Exists.intro c1 (Exists.intro c2 (And.intro hc1 (And.intro hc2 hceq)))) =>
        refine Exists.intro qmid (Exists.intro c1 (Exists.intro (S.mul c2 b2)
          (And.intro hc1 (And.intro (AutTrans.concat hc2 h2) ?_))))
        have hce : b1 = castD S.D hu1.symm (S.mul c1 c2) :=
          (castD_eq_iff S.D hu1).mp hceq
        rw [hce, S.mul_castD_left, castD_trans]
        exact (castD_mul_assoc S.toIndexedSemiring rfl _ c1 c2 b2).symm.trans
          (castD_rfl S.D (S.mul c1 (S.mul c2 b2)))

/-- Computable total weight `delta_A(q, w, q')` summed over all `w`-paths in `A`. -/
def evalAut {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    [FinAlpha Q] [DecidableEq Q] (A : IndexedWAut S Q) :
    Q -> (w : List Gamma) -> Q -> S.D w
  | q, [], q' => if q = q' then S.one else S.zero []
  | q, g :: w, q' =>
    finSum S.toIndexedSemiring (g :: w) (FinAlpha.univ : List Q) (fun q'' =>
      S.mul (A.edge q g q'') (evalAut A q'' w q'))

/-- Evaluation on the empty word. -/
theorem evalAut_nil {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    [FinAlpha Q] [DecidableEq Q] (A : IndexedWAut S Q) (q q' : Q) :
    evalAut A q [] q' = if q = q' then S.one else S.zero [] := rfl

/-- Evaluation on a single symbol equals `A.edge q g q'`. -/
theorem evalAut_single {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    [FinAlpha Q] [DecidableEq Q] (A : IndexedWAut S Q) (q q' : Q) (g : Gamma) :
    evalAut A q [g] q' = A.edge q g q' := by
  dsimp only [evalAut]
  rw [finSum_eq_single S [g] _ FinAlpha.univ q' (FinAlpha.mem_univ q') (fun y _ hne => by
    have hy : (if y = q' then S.one else S.zero []) = S.zero [] := by simp [hne]
    rw [hy, S.mul_zero]
    rfl)]
  have hq : (if q' = q' then S.one else S.zero []) = S.one := by simp
  rw [hq]
  have hm := S.mul_one (A.edge q g q')
  rw [castD_irrel S.D _ rfl] at hm
  exact hm

/-- Word concatenation decomposition of `evalAut`. -/
theorem evalAut_append {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    [FinAlpha Q] [DecidableEq Q] (A : IndexedWAut S Q) :
    forall (w1 w2 : List Gamma) (q q' : Q),
      evalAut A q (w1 ++ w2) q' =
        finSum S.toIndexedSemiring (w1 ++ w2) (FinAlpha.univ : List Q) (fun q'' =>
          S.mul (evalAut A q w1 q'') (evalAut A q'' w2 q'))
  | [], w2, q, q' => by
    dsimp only [List.nil_append]
    symm
    have hsum := finSum_eq_single S w2
      (fun q'' => S.mul (evalAut A q [] q'') (evalAut A q'' w2 q'))
      FinAlpha.univ q (FinAlpha.mem_univ q) (fun y _ hne => by
        have hy : evalAut A q [] y = S.zero [] := by simp [evalAut, Ne.symm hne]
        rw [hy]
        exact S.zero_mul (evalAut A y w2 q'))
    rw [hsum]
    have hq : evalAut A q [] q = S.one := by simp [evalAut]
    rw [hq]
    have h1 := S.one_mul (evalAut A q w2 q')
    rw [castD_irrel S.D _ rfl] at h1
    exact h1
  | g :: u, w2, q, q' => by
    dsimp only [List.cons_append, evalAut]
    have hcongr :
        finSum S.toIndexedSemiring (g :: (u ++ w2)) (FinAlpha.univ : List Q)
          (fun r => S.mul (A.edge q g r) (evalAut A r (u ++ w2) q')) =
        finSum S.toIndexedSemiring (g :: (u ++ w2)) (FinAlpha.univ : List Q)
          (fun r => finSum S.toIndexedSemiring (g :: (u ++ w2)) (FinAlpha.univ : List Q)
            (fun q'' => S.mul (S.mul (A.edge q g r) (evalAut A r u q''))
              (evalAut A q'' w2 q'))) := by
      refine finSum_congr S.toIndexedSemiring (g :: (u ++ w2)) FinAlpha.univ (fun r _ => ?_)
      rw [evalAut_append A u w2 r q']
      change S.mul (A.edge q g r) (finSum S.toIndexedSemiring (u ++ w2) FinAlpha.univ _) = _
      rw [mul_finSum_left]
      refine finSum_congr S.toIndexedSemiring (g :: (u ++ w2)) FinAlpha.univ (fun q'' _ => ?_)
      have hass := (S.mul_assoc (A.edge q g r) (evalAut A r u q'') (evalAut A q'' w2 q')).symm
      rw [castD_irrel S.D _ rfl] at hass
      exact hass
    rw [hcongr, finSum_comm]
    refine finSum_congr S.toIndexedSemiring (g :: (u ++ w2)) FinAlpha.univ (fun q'' _ => ?_)
    exact (mul_finSum_right S.toIndexedSemiring
      (fun r => S.mul (A.edge q g r) (evalAut A r u q'')) (evalAut A q'' w2 q') FinAlpha.univ).symm

/-- Every `AutTrans` weight lies below `evalAut`. -/
theorem autTrans_le_evalAut {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    [FinAlpha Q] [DecidableEq Q] (A : IndexedWAut S Q) {q q' : Q} {w : List Gamma} {a : S.D w}
    (ht : AutTrans A q w q' a) : ile S a (evalAut A q w q') := by
  induction ht with
  | nil p =>
    have hq : (if p = p then S.one else S.zero []) = S.one := by simp
    rw [evalAut_nil, hq]
    exact ile_refl S S.one
  | single p p' g =>
    rw [evalAut_single]
    exact ile_refl S (A.edge p g p')
  | concat h1 h2 ih1 ih2 =>
    rename_i p pm pf u1 u2 b1 b2
    rw [evalAut_append]
    exact ile_trans S (mul_ile_mul S ih1 ih2)
      (ile_finSum_of_mem S (u1 ++ u2)
        (fun q'' => S.mul (evalAut A p u1 q'') (evalAut A q'' u2 pf))
        FinAlpha.univ (FinAlpha.mem_univ pm))

/-- `evalAut` is a finite sum of `AutTrans` derivation weights. -/
theorem evalAut_finJoinOf {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    [FinAlpha Q] [DecidableEq Q] (A : IndexedWAut S Q) :
    forall (w : List Gamma) (q q' : Q),
      FinJoinOf S w (AutTrans A q w q') (evalAut A q w q')
  | [], q, q' => by
    dsimp only [evalAut]
    by_cases h : q = q'
    . subst h
      have hq : (if q = q then S.one else S.zero []) = S.one := by simp
      rw [hq]
      exact finJoinOf_single S [] (AutTrans.nil q)
    . have hq : (if q = q' then S.one else S.zero []) = S.zero [] := by simp [h]
      rw [hq]
      exact finJoinOf_zero S [] _
  | g :: u, q, q' => by
    dsimp only [evalAut]
    refine finJoinOf_finSum S (g :: u) (AutTrans A q (g :: u) q') _ FinAlpha.univ (fun q'' _ => ?_)
    have ih := evalAut_finJoinOf A u q'' q'
    refine finJoinOf_mono S (g :: u) ?_
      (finJoinOf_mul_left S (A.edge q g q'') ih)
    intro c hc
    match hc with
    | Exists.intro y (And.intro hy hceq) =>
      rw [hceq]
      exact AutTrans.concat (AutTrans.single q q'' g) hy

/-- `evalAut A q w q'` is the exact `IsIndexedLUB` of `{ a | AutTrans A q w q' a }`. -/
theorem evalAut_isLUB {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    [FinAlpha Q] [DecidableEq Q] (A : IndexedWAut S Q) (q q' : Q) (w : List Gamma) :
    IsIndexedLUB S w (AutTrans A q w q') (evalAut A q w q') :=
  isIndexedLUB_of_ub_and_finJoinOf S w (fun _ ht => autTrans_le_evalAut A ht)
    (evalAut_finJoinOf A w q q')

/-- Edgewise monotonicity of `IndexedWAut` lifts to `evalAut`. -/
theorem evalAut_mono {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    [FinAlpha Q] [DecidableEq Q] {A1 A2 : IndexedWAut S Q}
    (hle : forall q g q', ile S (A1.edge q g q') (A2.edge q g q')) :
    forall (w : List Gamma) (q q' : Q), ile S (evalAut A1 q w q') (evalAut A2 q w q')
  | [], q, q' => by dsimp only [evalAut]; exact ile_refl S _
  | g :: u, q, q' => by
    dsimp only [evalAut]
    refine finSum_ile S (g :: u) (fun q'' => S.mul (A1.edge q g q'') (evalAut A1 q'' u q'))
      _ FinAlpha.univ (fun q'' hmem => ?_)
    exact ile_trans S (mul_ile_mul S (hle q g q'') (evalAut_mono hle u q'' q'))
      (ile_finSum_of_mem S (g :: u)
        (fun r => S.mul (A2.edge q g r) (evalAut A2 r u q')) FinAlpha.univ hmem)

/-! ## Section 2: Weighted Pushdown Systems and `Proposition 5.4` (`Section 5.1`) -/

/-- A single weighted pushdown rule `p --(pop | weight)--> (dst, push)` (**Definition 5.1**). -/
structure WPDSRule {Gamma : Type} [DecidableEq Gamma]
    (P : Type) (S : IndexedSemiring (StackSig Gamma)) where
  -- Source control state.
  src : P
  -- Stack symbol popped from top of stack.
  pop : Gamma
  -- Target control state.
  dst : P
  -- Word pushed onto the stack.
  push : List Gamma
  -- Rule weight indexed by `[pop] / push`.
  weight : S.D (.proper [pop] push)

/-- Weighted pushdown system over an indexed semiring `S` on `StackSig Gamma` (**Definition 5.1**). -/
structure IndexedWPDS {Gamma : Type} [DecidableEq Gamma]
    (S : IndexedSemiring (StackSig Gamma)) where
  -- Finite control state type.
  P : Type
  [finP : FinAlpha P]
  [decP : DecidableEq P]
  -- Finite list of transition rules.
  rules : List (WPDSRule P S)

attribute [instance] IndexedWPDS.finP IndexedWPDS.decP

/-- Inductive stack-signature transition relation `p --(s | a)-->_P p'` (**Section 5.1**). -/
inductive WPDSStep {Gamma : Type} [DecidableEq Gamma]
    {S : IndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S) :
    P.P -> (s : StackSig Gamma) -> S.D s -> P.P -> Prop where
  | one (p : P.P) : WPDSStep P p (.proper [] []) S.one p
  | rule {r : WPDSRule P.P S} (hm : Membership.mem P.rules r) :
      WPDSStep P r.src (.proper [r.pop] r.push) r.weight r.dst
  | trans {p p'' p' : P.P} {s1 s2 : StackSig Gamma} {a1 : S.D s1} {a2 : S.D s2} :
      WPDSStep P p s1 a1 p'' -> WPDSStep P p'' s2 a2 p' ->
      Not (sigMul s1 s2 = .top) ->
      WPDSStep P p (sigMul s1 s2) (S.mul a1 a2) p'

/-- Pop-only inductive normal form for `p --(w / eps | a)-->_P p'` (`Section 5.2`). -/
inductive WPDSStepWord {Gamma : Type} [DecidableEq Gamma]
    {S : IndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S) :
    P.P -> (w : List Gamma) -> S.D (.proper w []) -> P.P -> Prop where
  | one (p : P.P) : WPDSStepWord P p [] S.one p
  | cons {r : WPDSRule P.P S} {w : List Gamma} {p' : P.P} {a2 : S.D (.proper (r.push ++ w) [])} :
      Membership.mem P.rules r ->
      WPDSStepWord P r.dst (r.push ++ w) a2 p' ->
      WPDSStepWord P r.src (r.pop :: w)
        (castD S.D (sigMul_proper_right (w1 := [r.pop]) (w1' := r.push)
          (w2 := r.push ++ w) (w2' := []) (r := w) rfl) (S.mul r.weight a2)) p'

/-- Transport a `WPDSStep` across an index equality. -/
theorem wpdsStep_castD {Gamma : Type} [DecidableEq Gamma]
    {S : IndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S}
    {p p' : P.P} {s1 s2 : StackSig Gamma} (h : s1 = s2) {a : S.D s1}
    (hs : WPDSStep P p s1 a p') : WPDSStep P p s2 (castD S.D h a) p' := by
  subst h; exact hs

/-- Transport a `WPDSStepWord` across a word equality. -/
theorem wpdsStepWord_castD {Gamma : Type} [DecidableEq Gamma]
    {S : IndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S}
    {p p' : P.P} {w1 w2 : List Gamma} (h : w1 = w2) {a : S.D (.proper w1 [])}
    (hs : WPDSStepWord P p w1 a p') :
    WPDSStepWord P p w2 (castD S.D (congrArg (fun x => StackSig.proper x []) h) a) p' := by
  subst h; exact hs

/-- Every `WPDSStepWord` derivation yields a `WPDSStep` at `.proper w []`. -/
theorem wpdsStepWord_to_wpdsStep {Gamma : Type} [DecidableEq Gamma]
    {S : IndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S}
    {p p' : P.P} {w : List Gamma} {a : S.D (.proper w [])}
    (hw : WPDSStepWord P p w a p') : WPDSStep P p (.proper w []) a p' := by
  induction hw with
  | one q => exact WPDSStep.one q
  | cons hm hrest ih =>
    rename_i r tail q' a2
    have hmul : sigMul (.proper [r.pop] r.push) (.proper (r.push ++ tail) []) =
        .proper (r.pop :: tail) [] :=
      sigMul_proper_right (w1 := [r.pop]) (w1' := r.push)
        (w2 := r.push ++ tail) (w2' := []) (r := tail) rfl
    have hne : Not (sigMul (.proper [r.pop] r.push) (.proper (r.push ++ tail) []) = .top) := by
      rw [hmul]; intro h; cases h
    exact wpdsStep_castD hmul (WPDSStep.trans (WPDSStep.rule hm) ih hne)

private theorem wpdsStep_prepend_word {Gamma : Type} [DecidableEq Gamma]
    {S : IndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S}
    {p p'' : P.P} {s : StackSig Gamma} {a1 : S.D s}
    (hs : WPDSStep P p s a1 p'') :
    forall (u1 u1' : List Gamma) (heq : s = .proper u1 u1')
      (w' : List Gamma) (a2 : S.D (.proper (u1' ++ w') [])) (p' : P.P),
      WPDSStepWord P p'' (u1' ++ w') a2 p' ->
      WPDSStepWord P p (u1 ++ w')
        (castD S.D (sigMul_proper_right (w1 := u1) (w1' := u1')
          (w2 := u1' ++ w') (w2' := []) (r := w') rfl)
          (S.mul (castD S.D heq a1) a2)) p' := by
  induction hs with
  | one q =>
    intro u1 u1' heq w' a2 p' hw2
    injection heq with hu1 hu1'
    subst hu1; subst hu1'
    simp only [List.nil_append, castD_rfl] at hw2 |-
    have h1 := castD_one_mul S
      (sigMul_proper_right (w1 := ([] : List Gamma)) (w1' := [])
        (w2 := w') (w2' := []) (r := w') rfl) rfl a2
    rw [castD_rfl] at h1
    rw [h1]
    exact hw2
  | rule hm =>
    intro u1 u1' heq w' a2 p' hw2
    injection heq with hu1 hu1'
    subst hu1; subst hu1'
    simp only [castD_rfl]
    exact WPDSStepWord.cons hm hw2
  | trans h1 h2 hne ih1 ih2 =>
    rename_i q0 qm qf s1 s2 b1 b2
    intro u1 u1' heq w' a2 p' hw2
    have hne' : Not (sigMul s1 s2 = .top) := hne
    have hcmp := (sigMul_ne_top_iff s1 s2).mp hne'
    cases s1 with | top => cases hcmp | proper v1 v1' =>
    cases s2 with | top => cases hcmp | proper v2 v2' =>
    rcases hcmp with _hl | _hr
    . cases _hl with | intro r hr =>
      have hmul : sigMul (.proper v1 v1') (.proper v2 v2') = .proper v1 (v2' ++ r) :=
        sigMul_proper_left hr
      have heq' : StackSig.proper v1 (v2' ++ r) = .proper u1 u1' := hmul.symm.trans heq
      injection heq' with hv1 htail
      subst hv1; subst htail
      have htail' : v2 ++ (r ++ w') = v1' ++ w' := by
        rw [hr, List.append_assoc]
      have hw2' := wpdsStepWord_castD (List.append_assoc v2' r w') hw2
      have step2 := ih2 v2 v2' rfl (r ++ w') _ p' hw2'
      simp only [castD_rfl] at step2
      have step1 := ih1 v1 v1' rfl w' _ p' (wpdsStepWord_castD htail' step2)
      simp only [castD_rfl] at step1
      have hcast :
          castD S.D (sigMul_proper_right (w1 := v1) (w1' := v1')
            (w2 := v1' ++ w') (w2' := []) (r := w') rfl)
            (S.mul b1 (castD S.D (congrArg (fun x => StackSig.proper x []) htail')
              (castD S.D (sigMul_proper_right (w1 := v2) (w1' := v2')
                (w2 := v2' ++ (r ++ w')) (w2' := []) (r := r ++ w') rfl)
                (S.mul b2 (castD S.D (congrArg (fun x => StackSig.proper x [])
                  (List.append_assoc v2' r w')) a2))))) =
          castD S.D (sigMul_proper_right (w1 := v1) (w1' := v2' ++ r)
            (w2 := v2' ++ r ++ w') (w2' := []) (r := w') rfl)
            (S.mul (castD S.D heq (S.mul b1 b2)) a2) := by
        simp only [S.mul_castD_right, S.mul_castD_left, castD_trans]; exact castD_mul_assoc S _ _ b1 b2 a2
      rw [hcast] at step1; exact step1
    . cases _hr with | intro r hr =>
      have hmul : sigMul (.proper v1 v1') (.proper v2 v2') = .proper (v1 ++ r) v2' := sigMul_proper_right hr
      have heq' : StackSig.proper (v1 ++ r) v2' = .proper u1 u1' := hmul.symm.trans heq
      injection heq' with hfront hv2'; subst hv2'
      have step2 := ih2 v2 v2' rfl w' a2 p' hw2
      simp only [castD_rfl] at step2
      have htail' : v2 ++ w' = v1' ++ (r ++ w') := by rw [hr, List.append_assoc]
      have step1 := ih1 v1 v1' rfl (r ++ w') _ p' (wpdsStepWord_castD htail' step2)
      simp only [castD_rfl] at step1
      have hfront2 : v1 ++ (r ++ w') = u1 ++ w' := by rw [<- hfront, List.append_assoc]
      have step1' := wpdsStepWord_castD hfront2 step1
      have hcast :
          castD S.D (congrArg (fun x => StackSig.proper x []) hfront2)
            (castD S.D (sigMul_proper_right (w1 := v1) (w1' := v1')
              (w2 := v1' ++ (r ++ w')) (w2' := []) (r := r ++ w') rfl)
              (S.mul b1 (castD S.D (congrArg (fun x => StackSig.proper x []) htail')
                (castD S.D (sigMul_proper_right (w1 := v2) (w1' := v2')
                  (w2 := v2' ++ w') (w2' := []) (r := w') rfl) (S.mul b2 a2))))) =
          castD S.D (sigMul_proper_right (w1 := u1) (w1' := v2')
            (w2 := v2' ++ w') (w2' := []) (r := w') rfl)
            (S.mul (castD S.D heq (S.mul b1 b2)) a2) := by
        simp only [S.mul_castD_right, S.mul_castD_left, castD_trans]; exact castD_mul_assoc S _ _ b1 b2 a2
      rw [hcast] at step1'; exact step1'

/-- Equivalence between `WPDSStep` at `w / eps` and `WPDSStepWord`. -/
theorem wpdsStep_word_iff {Gamma : Type} [DecidableEq Gamma]
    {S : IndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S}
    {p p' : P.P} {w : List Gamma} {a : S.D (.proper w [])} :
    WPDSStep P p (.proper w []) a p' <-> WPDSStepWord P p w a p' := by
  refine Iff.intro (fun h => ?_) wpdsStepWord_to_wpdsStep
  have h1 := wpdsStep_prepend_word h w [] rfl [] S.one p' (WPDSStepWord.one p')
  simp only [castD_rfl] at h1
  have h2 := wpdsStepWord_castD (List.append_nil w) h1
  rw [castD_trans, castD_mul_one S _ rfl a, castD_rfl] at h2
  exact h2

/-- Configuration transition relation `<p, w> --(a)-->_P <p', w'>` (**Section 5.1**). -/
inductive WPDSConfigStep {Gamma : Type} [DecidableEq Gamma]
    {S : ConvIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring) :
    P.P -> (w : List Gamma) -> P.P -> (w' : List Gamma) -> S.D (.proper w w') -> Prop where
  | refl (p : P.P) (w : List Gamma) :
      WPDSConfigStep P p w p w (S.ext (sigLe_proper_append [] [] w) S.one)
  | step {r : WPDSRule P.P S.toIndexedSemiring} (hm : Membership.mem P.rules r) (w' : List Gamma) :
      WPDSConfigStep P r.src (r.pop :: w') r.dst (r.push ++ w')
        (S.ext (sigLe_proper_append [r.pop] r.push w') r.weight)
  | trans {p p'' p' : P.P} {w w'' w' : List Gamma}
      {a1 : S.D (.proper w w'')} {a2 : S.D (.proper w'' w')} :
      WPDSConfigStep P p w p'' w'' a1 -> WPDSConfigStep P p'' w'' p' w' a2 ->
      WPDSConfigStep P p w p' w' (castD S.D (sigMul_proper_strict w w'' w') (S.mul a1 a2))

/-- **Proposition 5.4 (`prop:conv`, forward):** Every configuration transition lifts from a
`WPDSStep` at some signature `s <= w / w'`. -/
theorem prop_5_4_forward {Gamma : Type} [DecidableEq Gamma]
    {S : ConvIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {p p' : P.P} {w w' : List Gamma} {a : S.D (.proper w w')}
    (hc : WPDSConfigStep P p w p' w' a) :
    Exists fun s : StackSig Gamma => Exists fun hle : sigLe s (.proper w w') =>
      Exists fun a' : S.D s =>
        WPDSStep P p s a' p' /\ a = S.ext hle a' := by
  induction hc with
  | refl q u =>
    exact Exists.intro (.proper [] []) (Exists.intro (sigLe_proper_append [] [] u)
      (Exists.intro S.one (And.intro (WPDSStep.one q) rfl)))
  | step hm tail =>
    rename_i r
    exact Exists.intro (.proper [r.pop] r.push) (Exists.intro (sigLe_proper_append _ _ tail)
      (Exists.intro r.weight (And.intro (WPDSStep.rule hm) rfl)))
  | trans h1 h2 ih1 ih2 =>
    rename_i q0 qm qf u u'' u' b1 b2
    match ih1, ih2 with
    | Exists.intro s1 (Exists.intro hle1 (Exists.intro a1' (And.intro hs1 heq1))),
      Exists.intro s2 (Exists.intro hle2 (Exists.intro a2' (And.intro hs2 heq2))) =>
      have hle1' : OrderedMonoid.le s1 (.proper u u'') := hle1
      have hle2' : OrderedMonoid.le s2 (.proper u'' u') := hle2
      have hle_mul : sigLe (sigMul s1 s2) (.proper u u') :=
        sigLe_trans (sigMul_le_sigMul hle1 hle2) (by rw [sigMul_proper_strict u u'' u']; exact sigLe_refl _)
      have hne : Not (sigMul s1 s2 = .top) := fun ht => by rw [ht] at hle_mul; exact False.elim hle_mul
      refine Exists.intro (sigMul s1 s2) (Exists.intro hle_mul
        (Exists.intro (S.mul a1' a2') (And.intro (WPDSStep.trans hs1 hs2 hne) ?_)))
      have hexm := S.ext_mul hle1' hle2' a1' a2'
      rw [<- heq1, <- heq2] at hexm
      have hcon := S.ext_congr rfl (sigMul_proper_strict u u'' u')
        (OrderedMonoid.mul_le_mul hle1' hle2') hle_mul (S.mul a1' a2')
      simp only [castD_rfl] at hcon; rw [<- hcon, hexm]

/-- **Proposition 5.4 (`prop:conv`, backward):** Every `WPDSStep` at `s <= w / w'` projects
to a configuration transition. -/
theorem prop_5_4_backward {Gamma : Type} [DecidableEq Gamma]
    {S : ConvIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {p p' : P.P} {s : StackSig Gamma} {a' : S.D s} (hs : WPDSStep P p s a' p') :
    forall {w w' : List Gamma} (hle : sigLe s (.proper w w')),
      WPDSConfigStep P p w p' w' (S.ext hle a') := by
  induction hs with
  | one q =>
    intro w w' hle
    have hle' : OrderedMonoid.le (StackSig.proper ([] : List Gamma) []) (StackSig.proper w w') := hle
    cases hle with | intro r hr =>
    have heqw : w = w' := by rw [hr.1, hr.2]
    subst heqw
    have hcon := S.ext_congr rfl rfl hle' (sigLe_proper_append [] [] w) S.one
    rw [castD_rfl, castD_rfl] at hcon; rw [hcon]; exact WPDSConfigStep.refl q w
  | rule hm =>
    rename_i r; intro w w' hle
    have hle' : OrderedMonoid.le (StackSig.proper [r.pop] r.push) (StackSig.proper w w') := hle
    cases hle with | intro suf hsuf =>
    cases hsuf with | intro hw hw' =>
    subst hw; subst hw'
    have hcon := S.ext_congr rfl rfl hle' (sigLe_proper_append [r.pop] r.push suf) r.weight
    rw [castD_rfl, castD_rfl] at hcon; rw [hcon]; exact WPDSConfigStep.step hm suf
  | trans h1 h2 hne ih1 ih2 =>
    rename_i q0 qm qf s1 s2 a1 a2; intro w w' hle
    have hcmp := (sigMul_ne_top_iff s1 s2).mp hne
    cases s1 with | top => cases hcmp | proper u1 u1' =>
    cases s2 with | top => cases hcmp | proper u2 u2' =>
    rcases hcmp with _hl | _hr
    . cases _hl with | intro r hr =>
      have hmul : sigMul (.proper u1 u1') (.proper u2 u2') = .proper u1 (u2' ++ r) := sigMul_proper_left hr
      have hle' : sigLe (.proper u1 (u2' ++ r)) (.proper w w') := by rw [<- hmul]; exact hle
      cases hle' with | intro suf hsuf =>
      let w'' := (u2 ++ r) ++ suf
      have h1le : sigLe (.proper u1 u1') (.proper w w'') :=
        Exists.intro suf (And.intro hsuf.1 (by dsimp only [w'']; rw [hr]))
      have h2le : sigLe (.proper u2 u2') (.proper w'' w') :=
        Exists.intro (r ++ suf) (And.intro (by dsimp only [w'']; rw [List.append_assoc])
          (by rw [hsuf.2, List.append_assoc]))
      have hcon := S.ext_congr rfl (sigMul_proper_strict w w'' w')
        (OrderedMonoid.mul_le_mul h1le h2le) hle (S.mul a1 a2)
      simp only [castD_rfl] at hcon; rw [<- hcon, S.ext_mul h1le h2le a1 a2]
      exact WPDSConfigStep.trans (ih1 h1le) (ih2 h2le)
    . cases _hr with | intro r hr =>
      have hmul : sigMul (.proper u1 u1') (.proper u2 u2') = .proper (u1 ++ r) u2' := sigMul_proper_right hr
      have hle' : sigLe (.proper (u1 ++ r) u2') (.proper w w') := by rw [<- hmul]; exact hle
      cases hle' with | intro suf hsuf =>
      let w'' := u2 ++ suf
      have h1le : sigLe (.proper u1 u1') (.proper w w'') :=
        Exists.intro (r ++ suf) (And.intro (by rw [hsuf.1, List.append_assoc])
          (by dsimp only [w'']; rw [hr, List.append_assoc]))
      have h2le : sigLe (.proper u2 u2') (.proper w'' w') := Exists.intro suf (And.intro rfl hsuf.2)
      have hcon := S.ext_congr rfl (sigMul_proper_strict w w'' w')
        (OrderedMonoid.mul_le_mul h1le h2le) hle (S.mul a1 a2)
      simp only [castD_rfl] at hcon; rw [<- hcon, S.ext_mul h1le h2le a1 a2]
      exact WPDSConfigStep.trans (ih1 h1le) (ih2 h2le)

/-- Empty-stack specialization of **Proposition 5.4**: `<p, w> --(a)--> <p', eps>` iff
`p --(w / eps | a)--> p'`. -/
theorem prop_5_4_empty_stack {Gamma : Type} [DecidableEq Gamma]
    {S : ConvIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {p p' : P.P} {w : List Gamma} {a : S.D (.proper w [])} :
    WPDSConfigStep P p w p' [] a <-> WPDSStep P p (.proper w []) a p' := by
  refine Iff.intro (fun hc => ?_) (fun hs => ?_)
  . match prop_5_4_forward hc with
    | Exists.intro s (Exists.intro hle (Exists.intro a' (And.intro hs heq))) =>
      cases s with
      | top => exact False.elim hle
      | proper u1 u2 =>
        have hle' : OrderedMonoid.le (StackSig.proper u1 u2) (StackSig.proper w []) := hle
        cases hle with | intro r hr =>
        have hnil := List.append_eq_nil_iff.mp hr.2.symm
        cases hnil with | intro hu2 hr0 =>
        subst hu2; subst hr0
        have hu1 : w = u1 := by simpa using hr.1
        subst hu1
        have hcon : S.ext hle' a' = a' := S.ext_refl a'
        rw [heq, hcon]
        exact hs
  . have hle_refl : OrderedMonoid.le (StackSig.proper w []) (StackSig.proper w []) :=
      OrderedMonoid.le_refl (StackSig.proper w [])
    have h1 := prop_5_4_backward hs hle_refl
    rw [S.ext_refl] at h1
    exact h1

/-! ## Section 3: Local Boundedness, Guarded Saturation, and `Theorem 5.6` (`Section 5.2`) -/

/-- Strict ascending relation `a < b` in `S.D m`. -/
def StrictILt {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    (a b : S.D m) : Prop :=
  ile S a b /\ Not (a = b)

/-- Local boundedness (**Definition 5.5**): every fiber `D_{g / eps}` admits no infinite
strictly ascending chain (`WellFounded` strict predecessor order on `D_{g / eps}`). -/
def LocallyBounded {Gamma : Type} [DecidableEq Gamma]
    (S : IdempotentIndexedSemiring (StackSig Gamma)) : Prop :=
  forall g : Gamma,
    WellFounded (fun b a : S.D (.proper [g] []) => StrictILt S (.proper [g] []) a b)

/-- Any descending `Nat` rank function witnesses `LocallyBounded`. -/
theorem locallyBounded_of_rank {Gamma : Type} [DecidableEq Gamma]
    (S : IdempotentIndexedSemiring (StackSig Gamma))
    (rank : (g : Gamma) -> S.D (.proper [g] []) -> Nat)
    (hdec : forall g (a b : S.D (.proper [g] [])),
      StrictILt S (.proper [g] []) a b -> rank g b < rank g a) :
    LocallyBounded S := by
  intro g
  exact Subrelation.wf (fun {b a} h => hdec g a b h) (InvImage.wf (rank g) Nat.lt_wfRel.wf)

/-- Automaton weight family over `List Gamma` for WPDS saturation. -/
abbrev WAut {Gamma : Type} [DecidableEq Gamma]
    (S : IdempotentIndexedSemiring (StackSig Gamma)) (P : Type) : Type :=
  IndexedWAut (restrictToWords S) P

/-- Pointwise partial order on `WAut`. -/
def AutLe {Gamma P : Type} [DecidableEq Gamma]
    (S : IdempotentIndexedSemiring (StackSig Gamma)) (A1 A2 : WAut S P) : Prop :=
  forall p g p', ile S (A1.edge p g p') (A2.edge p g p')

/-- Equality of `WAut` edges outside a finite key list. -/
def AutOutsideEq {Gamma P : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)}
    (keys : List (Prod P (Prod Gamma P))) (A1 A2 : WAut S P) : Prop :=
  forall p g p', Not (Membership.mem keys (p, g, p')) -> A1.edge p g p' = A2.edge p g p'

/-- Strict automaton improvement restricted to `keys`. -/
def AutStrictLtOn {Gamma P : Type} [DecidableEq Gamma]
    (keys : List (Prod P (Prod Gamma P))) (S : IdempotentIndexedSemiring (StackSig Gamma))
    (A1 A2 : WAut S P) : Prop :=
  AutLe S A1 A2 /\ AutOutsideEq keys A1 A2 /\
    Exists fun k : Prod P (Prod Gamma P) =>
      Membership.mem keys k /\ Not (A1.edge k.1 k.2.1 k.2.2 = A2.edge k.1 k.2.1 k.2.2)

/-- Nested `Acc` induction proving `AutStrictLtOn keys` is well-founded whenever `S` is
locally bounded (`0`-Mathlib, `0`-choice). -/
theorem wf_autStrictLtOn {Gamma P : Type} [DecidableEq Gamma] [DecidableEq P]
    (S : IdempotentIndexedSemiring (StackSig Gamma)) (hlb : LocallyBounded S) :
    forall keys : List (Prod P (Prod Gamma P)),
      WellFounded (fun A2 A1 : WAut S P => AutStrictLtOn keys S A1 A2)
  | [] => WellFounded.intro (fun A => Acc.intro A (fun _ h => by
      match h.2.2 with | Exists.intro k (And.intro hk _) => exact nomatch hk))
  | (p0, g0, p0') :: rest => by
    have ih := wf_autStrictLtOn S hlb rest
    refine WellFounded.intro (fun A => ?_)
    have houter : forall (v : S.D (.proper [g0] [])) (A : WAut S P),
        A.edge p0 g0 p0' = v ->
        Acc (fun A2 A1 => AutStrictLtOn ((p0, g0, p0') :: rest) S A1 A2) A := by
      intro v
      induction v using (hlb g0).induction with
      | h v ihv =>
        intro A hAv
        induction A using ih.induction with
        | h A ihA =>
          refine Acc.intro A (fun A' hlt => ?_)
          by_cases hchg : A.edge p0 g0 p0' = A'.edge p0 g0 p0'
          . have hrest : AutStrictLtOn rest S A A' := by
              refine And.intro hlt.1 (And.intro (fun p g p' hnot => ?_) ?_)
              . by_cases hkey : (p, g, p') = (p0, g0, p0')
                . injection hkey with hp hgp; injection hgp with hg hp'; subst hp; subst hg; subst hp'; exact hchg
                . exact hlt.2.1 p g p' (fun hmem => by
                    rcases List.mem_cons.mp hmem with heq | hmem_rest; exact hkey heq; exact hnot hmem_rest)
              . match hlt.2.2 with
                | Exists.intro k (And.intro hk hne) =>
                  rcases List.mem_cons.mp hk with heq | hkrest
                  . rw [heq] at hne; exact False.elim (hne hchg)
                  . exact Exists.intro k (And.intro hkrest hne)
            exact ihA A' hrest (hAv.symm.trans hchg |>.symm)
          . exact ihv (A'.edge p0 g0 p0') (by rw [<- hAv]; exact And.intro (hlt.1 p0 g0 p0') hchg) A' rfl
    exact houter (A.edge p0 g0 p0') A rfl

/-- Initial empty weighted automaton `A_0` (`E_0(p, g, p') = 0_{g / eps}`). -/
def initAut {Gamma : Type} [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma)) (P : Type) :
    WAut S P where edge _ g _ := S.zero (.proper [g] [])

/-- Single-edge update of `A` adding `cand` to `(p0, g0, p0')`. -/
def autUpdate {Gamma P : Type} [DecidableEq Gamma] [DecidableEq P]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (A : WAut S P) (p0 : P) (g0 : Gamma) (p0' : P)
    (cand : S.D (.proper [g0] [])) : WAut S P where
  edge p g p' := if h : p = p0 /\ g = g0 /\ p' = p0' then
      S.add (castD (fun x => S.D (.proper [x] [])) h.2.1.symm cand) (A.edge p g p') else A.edge p g p'

/-- Explicit key list `(r.src, r.pop, p'')` covering all updatable edges of `P`. -/
def wpdsKeys {Gamma : Type} [DecidableEq Gamma] {S : IndexedSemiring (StackSig Gamma)}
    (P : IndexedWPDS S) : List (Prod P.P (Prod Gamma P.P)) :=
  (P.rules.map (fun r => (FinAlpha.univ : List P.P).map (fun p'' => (r.src, r.pop, p'')))).flatten

private theorem mem_wpdsKeys {Gamma : Type} [DecidableEq Gamma] {S : IndexedSemiring (StackSig Gamma)}
    {P : IndexedWPDS S} {r : WPDSRule P.P S} (hr : Membership.mem P.rules r) (p'' : P.P) :
    Membership.mem (wpdsKeys P) (r.src, r.pop, p'') :=
  List.mem_flatten.mpr (Exists.intro ((FinAlpha.univ : List P.P).map (fun q => (r.src, r.pop, q)))
    (And.intro (List.mem_map.mpr (Exists.intro r (And.intro hr rfl)))
      (List.mem_map.mpr (Exists.intro p'' (And.intro (FinAlpha.mem_univ p'') rfl)))))

/-- Guarded single-path saturation step (**Section 5.2**, `[Min16-E2]`): updates only when the
new weight strictly increases the current edge. -/
inductive SatStep {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring) :
    WAut S P.P -> WAut S P.P -> Prop where
  | mk {A : WAut S P.P} {r : WPDSRule P.P S.toIndexedSemiring}
      (hr : Membership.mem P.rules r) (p'' : P.P) {a2 : S.D (.proper r.push [])}
      (ht : AutTrans A r.dst r.push p'' a2)
      (hinc : Not (ile S
        (castD S.D (sigMul_proper_strict [r.pop] r.push []) (S.mul r.weight a2))
        (A.edge r.src r.pop p''))) :
      SatStep P A (autUpdate A r.src r.pop p''
        (castD S.D (sigMul_proper_strict [r.pop] r.push []) (S.mul r.weight a2)))

/-- Multi-step guarded saturation reachability from `A_0`. -/
inductive SatReach {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring) :
    WAut S P.P -> Prop where
  | base : SatReach P (initAut S P.P)
  | step {A A' : WAut S P.P} : SatReach P A -> SatStep P A A' -> SatReach P A'

/-- Saturation condition on `A`: every rule application is already absorbed by `A.edge`. -/
def Saturated {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring)
    (A : WAut S P.P) : Prop :=
  forall {r : WPDSRule P.P S.toIndexedSemiring},
    Membership.mem P.rules r -> forall (p'' : P.P) {a2 : S.D (.proper r.push [])},
      AutTrans A r.dst r.push p'' a2 ->
      ile S (castD S.D (sigMul_proper_strict [r.pop] r.push []) (S.mul r.weight a2))
        (A.edge r.src r.pop p'')

private theorem autUpdate_edge_self {Gamma P : Type} [DecidableEq Gamma] [DecidableEq P]
    {S : IdempotentIndexedSemiring (StackSig Gamma)}
    (A : WAut S P) (p0 : P) (g0 : Gamma) (p0' : P) (cand : S.D (.proper [g0] [])) :
    (autUpdate A p0 g0 p0' cand).edge p0 g0 p0' = S.add cand (A.edge p0 g0 p0') := by
  dsimp only [autUpdate, restrictToWords]
  have h : p0 = p0 /\ g0 = g0 /\ p0' = p0' := And.intro rfl (And.intro rfl rfl)
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rfl

private theorem autUpdate_edge_ne {Gamma P : Type} [DecidableEq Gamma] [DecidableEq P]
    {S : IdempotentIndexedSemiring (StackSig Gamma)}
    (A : WAut S P) {p0 p : P} {g0 g : Gamma} {p0' p' : P}
    (cand : S.D (.proper [g0] [])) (hne : Not (p = p0 /\ g = g0 /\ p' = p0')) :
    (autUpdate A p0 g0 p0' cand).edge p g p' = A.edge p g p' := by
  dsimp only [autUpdate, restrictToWords]
  rw [dite_eq_right_of_eq_false (eq_false hne)]

private theorem autUpdate_le {Gamma P : Type} [DecidableEq Gamma] [DecidableEq P]
    (S : IdempotentIndexedSemiring (StackSig Gamma))
    (A : WAut S P) (p0 : P) (g0 : Gamma) (p0' : P) (cand : S.D (.proper [g0] [])) :
    AutLe S A (autUpdate A p0 g0 p0' cand) := by
  intro p g p'
  by_cases h : p = p0 /\ g = g0 /\ p' = p0'
  . cases h with | intro hp hgp =>
    cases hgp with | intro hg hp' =>
    subst hp; subst hg; subst hp'
    rw [autUpdate_edge_self]
    exact ile_add_right S cand (A.edge p g p')
  . rw [autUpdate_edge_ne A cand h]
    exact ile_refl S _

private theorem autUpdate_strictLtOn {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring)
    (A : WAut S P.P) (p0 : P.P) (g0 : Gamma) (p0' : P.P) (cand : S.D (.proper [g0] []))
    (hmem : Membership.mem (wpdsKeys P) (p0, g0, p0'))
    (hinc : Not (ile S cand (A.edge p0 g0 p0'))) :
    AutStrictLtOn (wpdsKeys P) S A (autUpdate A p0 g0 p0' cand) := by
  refine And.intro (autUpdate_le S A p0 g0 p0' cand) (And.intro ?_ ?_)
  . intro p g p' hnot
    refine (autUpdate_edge_ne A cand (fun h => hnot ?_)).symm
    cases h with | intro hp hgp =>
    cases hgp with | intro hg hp' =>
    subst hp; subst hg; subst hp'
    exact hmem
  . refine Exists.intro (p0, g0, p0') (And.intro hmem (fun heq => hinc ?_))
    dsimp only at heq
    have heq' : (autUpdate A p0 g0 p0' cand).edge p0 g0 p0' = S.add cand (A.edge p0 g0 p0') :=
      autUpdate_edge_self A p0 g0 p0' cand
    rw [heq'] at heq
    exact (add_ile_iff S).mp (by rw [heq]; exact ile_refl S _) |>.1

/-- Every guarded saturation step strictly advances in `AutStrictLtOn (wpdsKeys P)`. -/
theorem satStep_strictLtOn {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {A A' : WAut S P.P} (hs : SatStep P A A') :
    AutStrictLtOn (wpdsKeys P) S A A' := by
  cases hs with
  | mk hr p'' ht hinc =>
    exact autUpdate_strictLtOn P A _ _ _ _ (mem_wpdsKeys hr p'') hinc

/-- **Theorem 5.6 (Termination):** Under `LocallyBounded S`, guarded saturation admits no
infinite transition sequences. -/
theorem satStep_wf {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (hlb : LocallyBounded S)
    (P : IndexedWPDS S.toIndexedSemiring) :
    WellFounded (fun A' A : WAut S P.P => SatStep P A A') :=
  Subrelation.wf satStep_strictLtOn (wf_autStrictLtOn S hlb (wpdsKeys P))

/-- Invariant asserting every automaton edge is a finite join of `WPDSStep` derivations. -/
def EdgeSubWPDSSum {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring)
    (A : WAut S P.P) : Prop :=
  forall p g p',
    FinJoinOf S (.proper [g] []) (fun a => WPDSStep P p (.proper [g] []) a p') (A.edge p g p')

/-- Every `AutTrans` weight in `A` is a finite join of `WPDSStep` derivations when
`EdgeSubWPDSSum P A` holds. -/
theorem finJoinOf_autTrans_of_edgeSub {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {A : WAut S P.P} (hed : EdgeSubWPDSSum P A)
    {q q' : P.P} {w : List Gamma} {a : (restrictToWords S).D w}
    (ht : AutTrans A q w q' a) :
    FinJoinOf S (.proper w []) (fun b => WPDSStep P q (.proper w []) b q') a := by
  induction ht with
  | nil p => exact finJoinOf_single S (.proper [] []) (WPDSStep.one p)
  | single p p' g => exact hed p g p'
  | concat h1 h2 ih1 ih2 =>
    rename_i p pm pf u1 u2 b1 b2
    have hmul : FinJoinOf S (sigMul (.proper u1 []) (.proper u2 []))
        (fun c => Exists fun x => Exists fun y =>
          WPDSStep P p (.proper u1 []) x pm /\
          WPDSStep P pm (.proper u2 []) y pf /\
          c = S.mul x y)
        (S.mul b1 b2) :=
      finJoinOf_mul S ih1 ih2
    have hne : Not (sigMul (.proper u1 []) (.proper u2 []) = .top) := by
      rw [sigMul_word_word u1 u2]; intro h; cases h
    refine finJoinOf_castD S (sigMul_word_word u1 u2) ?_ hmul
    intro c hc
    match hc with
    | Exists.intro x (Exists.intro y (And.intro hx (And.intro hy hceq))) =>
      rw [hceq]
      exact wpdsStep_castD (sigMul_word_word u1 u2) (WPDSStep.trans hx hy hne)

/-- Initial automaton `A_0` satisfies `EdgeSubWPDSSum`. -/
theorem initAut_edgeSubWPDSSum {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring) :
    EdgeSubWPDSSum P (initAut S P.P) :=
  fun _ _ _ => finJoinOf_zero S _ _

private theorem edgeSubWPDSSum_autUpdate {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {A : WAut S P.P} (hed : EdgeSubWPDSSum P A)
    {r : WPDSRule P.P S.toIndexedSemiring} (hr : Membership.mem P.rules r)
    (p'' : P.P) {a2 : S.D (.proper r.push [])}
    (hfj2 : FinJoinOf S (.proper r.push []) (fun b => WPDSStep P r.dst (.proper r.push []) b p'') a2) :
    EdgeSubWPDSSum P (autUpdate A r.src r.pop p''
      (castD S.D (sigMul_proper_strict [r.pop] r.push []) (S.mul r.weight a2))) := by
  intro p g p'
  by_cases h : p = r.src /\ g = r.pop /\ p' = p''
  . cases h with | intro hp hgp =>
    cases hgp with | intro hg hp' =>
    subst hp; subst hg; subst hp'
    rw [autUpdate_edge_self]
    have hmul : FinJoinOf S (sigMul (.proper [r.pop] r.push) (.proper r.push []))
        (fun c => Exists fun y =>
          WPDSStep P r.dst (.proper r.push []) y p' /\ c = S.mul r.weight y)
        (S.mul r.weight a2) :=
      finJoinOf_mul_left S r.weight hfj2
    have hne : Not (sigMul (.proper [r.pop] r.push) (.proper r.push []) = .top) := by
      rw [sigMul_proper_strict]; intro hc; cases hc
    have hcand : FinJoinOf S (.proper [r.pop] [])
        (fun c => WPDSStep P r.src (.proper [r.pop] []) c p')
        (castD S.D (sigMul_proper_strict [r.pop] r.push []) (S.mul r.weight a2)) := by
      refine finJoinOf_castD S (sigMul_proper_strict [r.pop] r.push []) ?_ hmul
      intro c hc
      match hc with
      | Exists.intro y (And.intro hy hceq) =>
        rw [hceq]
        exact wpdsStep_castD (sigMul_proper_strict [r.pop] r.push [])
          (WPDSStep.trans (WPDSStep.rule hr) hy hne)
    exact finJoinOf_add S (.proper [r.pop] []) hcand (hed r.src r.pop p')
  . rw [autUpdate_edge_ne A _ h]
    exact hed p g p'

/-- **Lemma 5.9 (Finite-Join Soundness):** Every automaton reachable from `A_0` by guarded
saturation steps has edge weights representable as finite joins of `WPDSStep` derivations. -/
theorem lemma_5_9_finJoinOf {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {A : WAut S P.P} (hreach : SatReach P A) : EdgeSubWPDSSum P A := by
  induction hreach with
  | base => exact initAut_edgeSubWPDSSum P
  | step _ hstep ih =>
    cases hstep with
    | mk hr p'' ht _ =>
      exact edgeSubWPDSSum_autUpdate ih hr p'' (finJoinOf_autTrans_of_edgeSub ih ht)

/-- **Lemma 5.9 (Upper-Bound Form):** Every edge weight of an automaton reachable by saturation
is below every uniform upper bound of `WPDSStep P p ([g] / eps) _ p'`. -/
theorem lemma_5_9_ub {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {A : WAut S P.P} (hreach : SatReach P A)
    (p p' : P.P) (g : Gamma) (u : S.D (.proper [g] []))
    (hub : forall a, WPDSStep P p (.proper [g] []) a p' -> ile S a u) :
    ile S (A.edge p g p') u := by
  match lemma_5_9_finJoinOf hreach p g p' with
  | Exists.intro ls (And.intro hls heq) =>
    rw [heq]
    exact listAdd_ile S (.proper [g] []) u ls (fun a ha => hub a (hls a ha))

private theorem mul_assoc_word_cast {Gamma : Type} [DecidableEq Gamma]
    (S : IndexedSemiring (StackSig Gamma)) (g : Gamma) (psh w2 : List Gamma)
    (w0 : S.D (.proper [g] psh)) (a1 : S.D (.proper psh [])) (a2 : S.D (.proper w2 [])) :
    castD S.D (sigMul_proper_right (w1 := [g]) (w1' := psh)
        (w2 := psh ++ w2) (w2' := []) (r := w2) rfl)
      (S.mul w0 (castD S.D (sigMul_word_word psh w2) (S.mul a1 a2))) =
    castD S.D (sigMul_word_word [g] w2)
      (S.mul (castD S.D (sigMul_proper_strict [g] psh []) (S.mul w0 a1)) a2) := by
  rw [S.mul_castD_right, S.mul_castD_left, castD_trans, castD_trans]
  exact castD_mul_assoc S _ _ w0 a1 a2

/-- **Lemma 5.8:** In any saturated automaton `A`, every WPDS derivation `p --(w / eps | a)--> p'`
is dominated by some single path `p --(w | a')-->_A p'`, using the exact word-restricted
multiplication `otimes_{g/eps, w2/eps}`. -/
theorem lemma_5_8_autTrans {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {A : WAut S P.P} (hsat : Saturated P A) :
    forall {p p' : P.P} {w : List Gamma} {a : S.D (.proper w [])},
      WPDSStepWord P p w a p' ->
      Exists fun a' : S.D (.proper w []) => AutTrans A p w p' a' /\ ile S a a' := by
  intro p p' w a hstep
  induction hstep with
  | one q =>
    exact Exists.intro S.one (And.intro (AutTrans.nil q) (ile_refl S S.one))
  | cons hm hrest ih =>
    rename_i r w2 pf a2
    match ih with
    | Exists.intro a3' (And.intro ht3 hle3) =>
      match autTrans_split_append ht3 r.push w2 rfl with
      | Exists.intro p''' (Exists.intro a1' (Exists.intro a2'
          (And.intro ht1 (And.intro ht2 ha3eq)))) =>
        have ha3eq' : a3' = (restrictToWords S).mul a1' a2' := ha3eq
        let lhs : S.D (.proper [r.pop] []) :=
          castD S.D (sigMul_proper_strict [r.pop] r.push []) (S.mul r.weight a1')
        have hsat_step : ile S lhs (A.edge r.src r.pop p''') := hsat hm p''' ht1
        let a' : S.D (.proper (r.pop :: w2) []) :=
          (restrictToWords S).mul (A.edge r.src r.pop p''') a2'
        have ht_res : AutTrans A r.src (r.pop :: w2) pf a' :=
          AutTrans.concat (AutTrans.single r.src p''' r.pop) ht2
        refine Exists.intro a' (And.intro ht_res ?_)
        have h1 : ile S
            (castD S.D (sigMul_proper_right (w1 := [r.pop]) (w1' := r.push)
              (w2 := r.push ++ w2) (w2' := []) (r := w2) rfl) (S.mul r.weight a2))
            (castD S.D (sigMul_proper_right (w1 := [r.pop]) (w1' := r.push)
              (w2 := r.push ++ w2) (w2' := []) (r := w2) rfl) (S.mul r.weight a3')) :=
          castD_ile S _ (mul_ile_right S r.weight hle3)
        have h2 :
            castD S.D (sigMul_proper_right (w1 := [r.pop]) (w1' := r.push)
              (w2 := r.push ++ w2) (w2' := []) (r := w2) rfl) (S.mul r.weight a3') =
            castD S.D (sigMul_word_word [r.pop] w2) (S.mul lhs a2') := by
          rw [ha3eq']
          exact mul_assoc_word_cast S.toIndexedSemiring r.pop r.push w2 r.weight a1' a2'
        have h3 : ile S (castD S.D (sigMul_word_word [r.pop] w2) (S.mul lhs a2')) a' :=
          castD_ile S _ (mul_ile_left S hsat_step a2')
        rw [h2] at h1
        exact ile_trans S h1 h3

/-- **Lemma 5.8 (Total-Weight Form):** Every `WPDSStep` at `w / eps` lies below `evalAut A p w p'`
for any saturated automaton `A`. -/
theorem lemma_5_8_evalAut {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {A : WAut S P.P} (hsat : Saturated P A)
    {p p' : P.P} {w : List Gamma} {a : S.D (.proper w [])}
    (hs : WPDSStep P p (.proper w []) a p') :
    ile S a (evalAut A p w p') := by
  match lemma_5_8_autTrans hsat (wpdsStep_word_iff.mp hs) with
  | Exists.intro a' (And.intro ht hle) =>
    exact ile_trans S hle (autTrans_le_evalAut A ht)

/-- **Theorem 5.6 (Saturation Correctness):** Any saturated automaton `A` with `EdgeSubWPDSSum P A`
(e.g., reachable via `SatReach P A`) computes the exact least upper bound `delta_P(p, g, p')` on
every single-symbol edge `A.edge p g p'` and satisfies `AutTrans A p [g] p' (A.edge p g p')`. -/
theorem theorem_5_6_of_edgeSub {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {A : WAut S P.P} (hed : EdgeSubWPDSSum P A) (hsat : Saturated P A)
    (p p' : P.P) (g : Gamma) :
    AutTrans A p [g] p' (A.edge p g p') /\
    IsIndexedLUB S (.proper [g] []) (fun a => WPDSStep P p (.proper [g] []) a p')
      (A.edge p g p') := by
  refine And.intro (AutTrans.single p p' g) ?_
  refine isIndexedLUB_of_ub_and_finJoinOf S (.proper [g] []) (fun a ha => ?_) (hed p g p')
  have hle := lemma_5_8_evalAut hsat ha
  rw [evalAut_single] at hle
  exact hle

private theorem finJoinOf_listAdd_bind {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M)
    (m : M) {P1 P2 : S.D m -> Prop} (h2 : forall a, P1 a -> FinJoinOf S m P2 a) :
    forall ls : List (S.D m), (forall a, Membership.mem ls a -> P1 a) ->
      FinJoinOf S m P2 (listAdd S.toIndexedSemiring m ls)
  | [], _ => finJoinOf_zero S m P2
  | x :: xs, hls => by
    simp only [listAdd]
    exact finJoinOf_add S m (h2 x (hls x (List.mem_cons_self ..)))
      (finJoinOf_listAdd_bind S m h2 xs (fun y hy => hls y (List.mem_cons_of_mem _ hy)))

/-- Transitivity / flattening for `FinJoinOf`. -/
theorem finJoinOf_bind {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    {P1 P2 : S.D m -> Prop} {u : S.D m}
    (h1 : FinJoinOf S m P1 u)
    (h2 : forall a, P1 a -> FinJoinOf S m P2 a) :
    FinJoinOf S m P2 u := by
  match h1 with
  | Exists.intro ls (And.intro hls heq) =>
    rw [heq]
    exact finJoinOf_listAdd_bind S m h2 ls hls

private theorem listAdd_restrictToWords {Gamma : Type} [DecidableEq Gamma]
    (S : IdempotentIndexedSemiring (StackSig Gamma)) (w : List Gamma) :
    forall ls : List (S.D (.proper w [])),
      listAdd (restrictToWords S).toIndexedSemiring w ls =
        listAdd S.toIndexedSemiring (.proper w []) ls
  | [] => rfl
  | x :: xs => by
    change S.add x (listAdd (restrictToWords S).toIndexedSemiring w xs) =
      S.add x (listAdd S.toIndexedSemiring (.proper w []) xs)
    rw [listAdd_restrictToWords S w xs]

private theorem evalAut_finJoinOf_sig {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : Type} [FinAlpha P] [DecidableEq P]
    (A : WAut S P) (w : List Gamma) (p p' : P) :
    FinJoinOf S (.proper w []) (AutTrans A p w p') (evalAut A p w p') :=
  match evalAut_finJoinOf A w p p' with
  | Exists.intro ls hls =>
    Exists.intro ls (And.intro (fun a ha => hls.1 a ha) (hls.2.trans (listAdd_restrictToWords S w ls)))

/-- **Repaired `[Min16-E1]` Total-Weight Corollary:** For any word `w : List Gamma`,
`evalAut A p w p'` (`delta_A(p, w, p')`) equals the exact least upper bound `delta_P(p, w, p')`
of all derivations `WPDSStep P p (.proper w []) a p'`, coinciding with the `AutTrans` LUB. -/
theorem repaired_min16_e1_total_weight_corollary {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {A : WAut S P.P} (hed : EdgeSubWPDSSum P A) (hsat : Saturated P A)
    (p p' : P.P) (w : List Gamma) :
    IsIndexedLUB S (.proper w []) (fun a => WPDSStep P p (.proper w []) a p') (evalAut A p w p') /\
    IsIndexedLUB (restrictToWords S) w (AutTrans A p w p') (evalAut A p w p') := by
  refine And.intro ?_ (evalAut_isLUB A p p' w)
  refine isIndexedLUB_of_ub_and_finJoinOf S (.proper w [])
    (fun a ha => lemma_5_8_evalAut hsat ha) ?_
  exact finJoinOf_bind S (.proper w []) (evalAut_finJoinOf_sig A w p p')
    (fun _ ht => finJoinOf_autTrans_of_edgeSub hed ht)

private def wpdsPairs {Gamma : Type} [DecidableEq Gamma]
    {S : IndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S) :
    List (Prod (WPDSRule P.P S) P.P) :=
  (P.rules.map (fun r => (FinAlpha.univ : List P.P).map (fun p'' => (r, p'')))).flatten

private theorem mem_wpdsPairs {Gamma : Type} [DecidableEq Gamma]
    {S : IndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S} {r : WPDSRule P.P S} {p'' : P.P} :
    Membership.mem (wpdsPairs P) (r, p'') <-> Membership.mem P.rules r := by
  refine Iff.intro (fun h => ?_) (fun hr => List.mem_flatten.mpr (Exists.intro
    ((FinAlpha.univ : List P.P).map (fun q => (r, q)))
    (And.intro (List.mem_map.mpr (Exists.intro r (And.intro hr rfl)))
      (List.mem_map.mpr (Exists.intro p'' (And.intro (FinAlpha.mem_univ p'') rfl))))))
  match List.mem_flatten.mp h with
  | Exists.intro l (And.intro hl1 hl2) =>
    match List.mem_map.mp hl1 with
    | Exists.intro r' (And.intro hr' hleq) =>
      subst hleq
      match List.mem_map.mp hl2 with
      | Exists.intro _ (And.intro _ heq) => injection heq with hrr _; subst hrr; exact hr'

private def satStepList {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring)
    (dec : forall g : Gamma, DecidableEq (S.D (.proper [g] [])))
    (A : WAut S P.P) : List (Prod (WPDSRule P.P S.toIndexedSemiring) P.P) -> Option (WAut S P.P)
  | [] => none
  | (r, p'') :: rest =>
    let cand : S.D (.proper [r.pop] []) :=
      castD S.D (sigMul_proper_strict [r.pop] r.push [])
        (S.mul r.weight (evalAut A r.dst r.push p''))
    let old : S.D (.proper [r.pop] []) := A.edge r.src r.pop p''
    letI := dec r.pop
    if S.add cand old = old then satStepList P dec A rest
    else some (autUpdate A r.src r.pop p'' cand)

/-- Single deterministic guarded saturation step searching `P.rules` and `P.P`. -/
def satStepCompute {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring)
    (dec : forall g : Gamma, DecidableEq (S.D (.proper [g] [])))
    (A : WAut S P.P) : Option (WAut S P.P) :=
  satStepList P dec A (wpdsPairs P)

private theorem satStepList_some_spec {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {dec : forall g : Gamma, DecidableEq (S.D (.proper [g] []))}
    {A A' : WAut S P.P} :
    forall ps : List (Prod (WPDSRule P.P S.toIndexedSemiring) P.P),
      (forall r p'', Membership.mem ps (r, p'') -> Membership.mem P.rules r) ->
      satStepList P dec A ps = some A' ->
      AutStrictLtOn (wpdsKeys P) S A A' /\ (EdgeSubWPDSSum P A -> EdgeSubWPDSSum P A')
  | [], _, h => by cases h
  | (r, p'') :: rest, hsub, h => by
    dsimp only [satStepList] at h
    split at h
    . exact satStepList_some_spec rest (fun x q hx => hsub x q (List.mem_cons_of_mem _ hx)) h
    . rename_i hne
      injection h with hA
      subst hA
      have hr := hsub r p'' (List.mem_cons_self ..)
      refine And.intro (autUpdate_strictLtOn P A r.src r.pop p'' _ (mem_wpdsKeys hr p'') hne)
        (fun hed => ?_)
      have hfj : FinJoinOf S (.proper r.push [])
          (fun b => WPDSStep P r.dst (.proper r.push []) b p'')
          (evalAut A r.dst r.push p'') :=
        finJoinOf_bind S (.proper r.push []) (evalAut_finJoinOf_sig A r.push r.dst p'')
          (fun _ ht => finJoinOf_autTrans_of_edgeSub hed ht)
      exact edgeSubWPDSSum_autUpdate hed hr p'' hfj

private theorem satStepList_none_spec {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {dec : forall g : Gamma, DecidableEq (S.D (.proper [g] []))}
    {A : WAut S P.P} :
    forall ps : List (Prod (WPDSRule P.P S.toIndexedSemiring) P.P),
      satStepList P dec A ps = none ->
      forall r p'', Membership.mem ps (r, p'') ->
        ile S (castD S.D (sigMul_proper_strict [r.pop] r.push [])
          (S.mul r.weight (evalAut A r.dst r.push p''))) (A.edge r.src r.pop p'')
  | [], _, _, _, hm => nomatch hm
  | (r, p'') :: rest, h, x, q, hm => by
    dsimp only [satStepList] at h
    split at h
    . rename_i heq
      rcases List.mem_cons.mp hm with heqp | htail
      . injection heqp with hr hp
        subst hr; subst hp
        exact heq
      . exact satStepList_none_spec rest h x q htail
    . cases h

/-- When `satStepCompute` yields `some A'`, `A'` strictly advances and preserves `EdgeSubWPDSSum`. -/
theorem satStepCompute_some_spec {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {dec : forall g : Gamma, DecidableEq (S.D (.proper [g] []))}
    {A A' : WAut S P.P} (h : satStepCompute P dec A = some A') :
    AutStrictLtOn (wpdsKeys P) S A A' /\ (EdgeSubWPDSSum P A -> EdgeSubWPDSSum P A') :=
  satStepList_some_spec (wpdsPairs P) (fun _ _ hm => (mem_wpdsPairs (P := P)).mp hm) h

/-- When `satStepCompute` yields `none`, `A` is `Saturated P A`. -/
theorem satStepCompute_none_saturated {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {dec : forall g : Gamma, DecidableEq (S.D (.proper [g] []))}
    {A : WAut S P.P} (h : satStepCompute P dec A = none) : Saturated P A := by
  intro r hr p'' a2 ht
  have h1 := satStepList_none_spec (wpdsPairs P) h r p'' ((mem_wpdsPairs (P := P)).mpr hr)
  have h2 := castD_ile S (sigMul_proper_strict [r.pop] r.push [])
    (mul_ile_right S r.weight (autTrans_le_evalAut A ht))
  exact ile_trans S h2 h1

private def satFromAcc {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring)
    (dec : forall g : Gamma, DecidableEq (S.D (.proper [g] [])))
    (hlb : LocallyBounded S) (A : WAut S P.P) (hed : EdgeSubWPDSSum P A) :
    { A' : WAut S P.P // EdgeSubWPDSSum P A' /\ Saturated P A' } :=
  @Acc.rec (WAut S P.P) (fun A' A => AutStrictLtOn (wpdsKeys P) S A A')
    (fun cur _ => EdgeSubWPDSSum P cur ->
      { A' : WAut S P.P // EdgeSubWPDSSum P A' /\ Saturated P A' })
    (fun cur _ ih hcur =>
      match h : satStepCompute P dec cur with
      | none => Subtype.mk cur (And.intro hcur (satStepCompute_none_saturated h))
      | some nxt =>
        let hs := satStepCompute_some_spec h
        ih nxt hs.1 (hs.2 hcur))
    A ((wf_autStrictLtOn S hlb (wpdsKeys P)).apply A) hed

/-- Total computable `pre*` saturation function (**Theorem 5.6**) guaranteed to terminate for
any locally bounded indexed semiring `S`. -/
def satRun {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring)
    (dec : forall g : Gamma, DecidableEq (S.D (.proper [g] [])))
    (hlb : LocallyBounded S) : WAut S P.P :=
  (satFromAcc P dec hlb (initAut S P.P) (initAut_edgeSubWPDSSum P)).1

/-- **Theorem 5.6 (Complete Correctness of `satRun`):** `satRun P dec hlb` satisfies both
`Theorem 5.6` on single symbols and the repaired `[Min16-E1]` total-weight corollary on
all words `w : List Gamma`. -/
theorem satRun_spec {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring)
    (dec : forall g : Gamma, DecidableEq (S.D (.proper [g] [])))
    (hlb : LocallyBounded S) :
    EdgeSubWPDSSum P (satRun P dec hlb) /\ Saturated P (satRun P dec hlb) :=
  (satFromAcc P dec hlb (initAut S P.P) (initAut_edgeSubWPDSSum P)).2

/-- Fuel-bounded executable saturation loop for transparent kernel evaluation. -/
def satFuelLoop {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring)
    (dec : forall g : Gamma, DecidableEq (S.D (.proper [g] []))) :
    Nat -> WAut S P.P -> Option (WAut S P.P)
  | 0, _ => none
  | n + 1, A =>
    match satStepCompute P dec A with
    | none => some A
    | some A' => satFuelLoop P dec n A'

/-- Executable `satFuel` starting from `A_0`. -/
def satFuel {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} (P : IndexedWPDS S.toIndexedSemiring)
    (dec : forall g : Gamma, DecidableEq (S.D (.proper [g] []))) (fuel : Nat) :
    Option (WAut S P.P) :=
  satFuelLoop P dec fuel (initAut S P.P)

private theorem satFuelLoop_spec {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {dec : forall g : Gamma, DecidableEq (S.D (.proper [g] []))} :
    forall (fuel : Nat) {A A' : WAut S P.P},
      EdgeSubWPDSSum P A -> satFuelLoop P dec fuel A = some A' ->
      EdgeSubWPDSSum P A' /\ Saturated P A'
  | 0, _, _, _, h => by cases h
  | n + 1, A, A', hed, h => by
    dsimp only [satFuelLoop] at h
    cases hst : satStepCompute P dec A with
    | none =>
      rw [hst] at h
      injection h with hEq
      subst hEq
      exact And.intro hed (satStepCompute_none_saturated hst)
    | some B =>
      rw [hst] at h
      exact satFuelLoop_spec n ((satStepCompute_some_spec hst).2 hed) h

/-- Soundness of fuel-bounded saturation: any `some A` result satisfies `EdgeSubWPDSSum` and
`Saturated`, hence **Theorem 5.6** and the repaired `[Min16-E1]` corollary. -/
theorem satFuel_spec {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {dec : forall g : Gamma, DecidableEq (S.D (.proper [g] []))}
    {fuel : Nat} {A : WAut S P.P} (h : satFuel P dec fuel = some A) :
    EdgeSubWPDSSum P A /\ Saturated P A :=
  satFuelLoop_spec fuel (initAut_edgeSubWPDSSum P) h

/-! ## Section 4: `[Min16-E1]` Single-Path Counterexample (`Bool x Bool`) -/

/-- Non-totally-ordered join semilattice `(2^{a, b}, cup, cap)` modeled as `Bool x Bool` with
componentwise `(||)` addition and `(&&)` multiplication, indexed trivially over `StackSig Unit`. -/
def pairSemiring : IdempotentIndexedSemiring (StackSig Unit) where
  D _ := Prod Bool Bool
  add x y := (x.1 || y.1, x.2 || y.2)
  zero _ := (false, false)
  mul x y := (x.1 && y.1, x.2 && y.2)
  one := (true, true)
  add_assoc a b c := Prod.ext (Bool.or_assoc a.1 b.1 c.1) (Bool.or_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (Bool.false_or a.1) (Bool.false_or a.2)
  add_zero a := Prod.ext (Bool.or_false a.1) (Bool.or_false a.2)
  add_comm a b := Prod.ext (Bool.or_comm a.1 b.1) (Bool.or_comm a.2 b.2)
  add_idem a := Prod.ext (Bool.or_self a.1) (Bool.or_self a.2)
  mul_assoc a b c := by
    rw [castD_const]
    exact Prod.ext (Bool.and_assoc a.1 b.1 c.1) (Bool.and_assoc a.2 b.2 c.2)
  one_mul a := by rw [castD_const]; exact Prod.ext (Bool.true_and a.1) (Bool.true_and a.2)
  mul_one a := by rw [castD_const]; exact Prod.ext (Bool.and_true a.1) (Bool.and_true a.2)
  left_distrib a b c := Prod.ext (Bool.and_or_distrib_left a.1 b.1 c.1)
    (Bool.and_or_distrib_left a.2 b.2 c.2)
  right_distrib a b c := Prod.ext (Bool.and_or_distrib_right a.1 b.1 c.1)
    (Bool.and_or_distrib_right a.2 b.2 c.2)
  zero_mul b := Prod.ext (Bool.false_and b.1) (Bool.false_and b.2)
  mul_zero a := Prod.ext (Bool.and_false a.1) (Bool.and_false a.2)

private def pairRank (_ : Unit) (x : Prod Bool Bool) : Nat :=
  2 - ((if x.1 then 1 else 0) + (if x.2 then 1 else 0))

/-- `pairSemiring` is locally bounded (`0`-choice). -/
theorem pairSemiring_locallyBounded : LocallyBounded pairSemiring := by
  refine locallyBounded_of_rank pairSemiring pairRank (fun g a b h => ?_)
  cases g; cases h with | intro hle hne =>
  have h1 : (a.1 || b.1) = b.1 := congrArg Prod.fst hle
  have h2 : (a.2 || b.2) = b.2 := congrArg Prod.snd hle
  cases a with | mk a1 a2 => cases b with | mk b1 b2 =>
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    first | exact False.elim (Bool.noConfusion h1) | exact False.elim (Bool.noConfusion h2)
          | exact False.elim (hne rfl) | exact by decide

/-- Four-state WPDS witnessing `[Min16-E1]`: two disjoint length-2 paths carry `{a}` and `{b}`,
so `delta_P(0, gg, 3) = (true, true)` while every single `AutTrans` path carries at most one bit. -/
def ceWPDS : IndexedWPDS pairSemiring.toIndexedSemiring where
  P := Fin 4
  rules :=
    [ WPDSRule.mk 0 () 1 [] (true, false), WPDSRule.mk 1 () 3 [] (true, false)
    , WPDSRule.mk 0 () 2 [] (false, true), WPDSRule.mk 2 () 3 [] (false, true) ]

private def pairDec (_ : Unit) : DecidableEq (pairSemiring.D (.proper [()] [])) :=
  inferInstanceAs (DecidableEq (Prod Bool Bool))

/-- Saturated automaton for `ceWPDS` computed in 6 steps. -/
def ceAut : WAut pairSemiring (Fin 4) :=
  (satFuel ceWPDS pairDec 8).getD (initAut pairSemiring (Fin 4))

/-- Kernel-verified `[Min16-E1]` refutation: `evalAut ceAut 0 [(), ()] 3 = (true, true)` is the
exact `IsIndexedLUB` of `WPDSStep ceWPDS`, yet NO single path `AutTrans ceAut 0 [(), ()] 3 a`
achieves `(true, true)`. -/
theorem min16_e1_single_path_counterexample :
    satFuel ceWPDS pairDec 8 = some ceAut /\
    evalAut ceAut (0 : Fin 4) [(), ()] (3 : Fin 4) = (true, true) /\
    IsIndexedLUB pairSemiring (.proper [(), ()] [])
      (fun a => WPDSStep ceWPDS (0 : Fin 4) (.proper [(), ()] []) a (3 : Fin 4)) (true, true) /\
    (forall a, AutTrans ceAut (0 : Fin 4) [(), ()] (3 : Fin 4) a -> Not (a = (true, true))) := by
  have hsat_eq : satFuel ceWPDS pairDec 8 = some ceAut := rfl
  have heval_eq : (evalAut ceAut (0 : Fin 4) [(), ()] (3 : Fin 4) :
      pairSemiring.D (.proper [(), ()] [])) = (true, true) := rfl
  have hspec := satFuel_spec hsat_eq
  have hcor := (repaired_min16_e1_total_weight_corollary hspec.1 hspec.2 (0 : Fin 4) (3 : Fin 4) [(), ()]).1
  have hcor' : IsIndexedLUB pairSemiring (.proper [(), ()] [])
      (fun a => WPDSStep ceWPDS (0 : Fin 4) (.proper [(), ()] []) a (3 : Fin 4)) (true, true) := by
    rw [<- heval_eq]; exact hcor
  refine And.intro hsat_eq (And.intro heval_eq (And.intro hcor' ?_))
  intro a ht heq
  match autTrans_split_append ht [()] [()] rfl with
  | Exists.intro qmid (Exists.intro a1 (Exists.intro a2 (And.intro ht1 (And.intro ht2 hmul)))) =>
    rw [castD_rfl] at hmul
    have ha1 := autTrans_single_inv ht1 () rfl
    have ha2 := autTrans_single_inv ht2 () rfl
    rw [castD_rfl] at ha1 ha2
    rw [ha1, ha2] at hmul
    rw [hmul] at heq
    have hcheck :
        (FinAlpha.univ : List (Fin 4)).all (fun q =>
          let pr := ((ceAut.edge 0 () q).1 && (ceAut.edge q () 3).1,
                     (ceAut.edge 0 () q).2 && (ceAut.edge q () 3).2)
          bne pr (true, true)) = true := rfl
    have hq := bne_iff_ne.mp ((List.all_eq_true.mp hcheck) qmid (FinAlpha.mem_univ qmid))
    exact hq (heq : ((ceAut.edge 0 () qmid).1 && (ceAut.edge qmid () 3).1,
      (ceAut.edge 0 () qmid).2 && (ceAut.edge qmid () 3).2) = (true, true))

/-! ## Section 5: Reachability to a Regular Set of Configurations (`Section 5.3`) -/

/-- Term predicate defining `delta_{P, A}(p, w, p')` (**Section 5.3**). -/
def RegTargetTerm {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {Q_A : Type}
    (P : IndexedWPDS S.toIndexedSemiring) (A : IndexedWAut (restrictToWords S) Q_A)
    (q0 : Q_A) (isFinal : Q_A -> Bool) (p : P.P) (w : List Gamma) (p' : P.P)
    (c : S.D (.proper w [])) : Prop :=
  Exists fun q : Q_A => Exists fun s : StackSig Gamma => Exists fun w' : List Gamma =>
    Exists fun a : S.D s => Exists fun a' : S.D (.proper w' []) =>
      isFinal q = true /\ WPDSStep P p s a p' /\ AutTrans A q0 w' q a' /\
      Exists fun hmul : sigMul s (.proper w' []) = .proper w [] =>
        c = castD S.D hmul (S.mul a a')

/-- Equivalence `sigMul s (.proper w' []) = .proper w [] <-> sigLe s (.proper w w')`. -/
theorem sigMul_word_eq_iff {Gamma : Type} [DecidableEq Gamma]
    (s : StackSig Gamma) (w w' : List Gamma) :
    sigMul s (.proper w' []) = .proper w [] <-> sigLe s (.proper w w') := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . cases s with
    | top => rw [sigMul_top_left] at h; cases h
    | proper u1 u2 =>
      have hne : Not (sigMul (.proper u1 u2) (.proper w' []) = .top) := by
        rw [h]; intro ht; cases ht
      rcases (sigMul_ne_top_iff (.proper u1 u2) (.proper w' [])).mp hne with _hl | _hr
      . cases _hl with | intro r hr =>
        rw [sigMul_proper_left hr] at h
        injection h with hu1 hnil
        have hr0 : r = [] := (List.nil_append r).symm.trans hnil
        subst hu1; subst hr0
        rw [hr, List.append_nil]
        exact sigLe_refl _
      . cases _hr with | intro r hr =>
        rw [sigMul_proper_right hr] at h
        injection h with hw _
        exact Exists.intro r (And.intro hw.symm hr)
  . cases s with
    | top => exact False.elim h
    | proper u1 u2 =>
      cases h with | intro r hr =>
      rw [hr.1, hr.2]
      exact sigMul_proper_right (w1 := u1) (w1' := u2) (w2 := u2 ++ r) (w2' := []) (r := r) rfl

/-- Exact correspondence between signature-level `RegTargetTerm` and configuration-level
transitions `WPDSConfigStep` (**Section 5.3**, explicitly applying **Definition 5.2 (4) and (1)**
rather than (3)). -/
theorem regTargetTerm_iff_config {Gamma : Type} [DecidableEq Gamma]
    {S : ConvIndexedSemiring (StackSig Gamma)} {Q_A : Type}
    (P : IndexedWPDS S.toIndexedSemiring)
    (A : IndexedWAut (restrictToWords S.toIdempotentIndexedSemiring) Q_A)
    (q0 : Q_A) (isFinal : Q_A -> Bool) (p : P.P) (w : List Gamma) (p' : P.P)
    (c : S.D (.proper w [])) :
    RegTargetTerm P A q0 isFinal p w p' c <->
      Exists fun q : Q_A => Exists fun w' : List Gamma =>
        Exists fun b : S.D (.proper w w') => Exists fun a' : S.D (.proper w' []) =>
          isFinal q = true /\ WPDSConfigStep P p w p' w' b /\ AutTrans A q0 w' q a' /\
          c = castD S.D (sigMul_proper_strict w w' []) (S.mul b a') := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . match h with
    | Exists.intro q (Exists.intro s (Exists.intro w' (Exists.intro a (Exists.intro a'
        (And.intro hf (And.intro hs (And.intro ha (Exists.intro hmul heq)))))))) =>
      have hle := (sigMul_word_eq_iff s w w').mp hmul
      refine Exists.intro q (Exists.intro w' (Exists.intro (S.ext hle a) (Exists.intro a'
        (And.intro hf (And.intro (prop_5_4_backward hs hle) (And.intro ha ?_))))))
      have hexm := S.ext_mul hle (OrderedMonoid.le_refl (StackSig.proper w' [])) a a'
      rw [S.ext_refl] at hexm
      have hcon := S.ext_congr hmul (sigMul_proper_strict w w' [])
        (OrderedMonoid.mul_le_mul hle (OrderedMonoid.le_refl (StackSig.proper w' [])))
        (OrderedMonoid.le_refl (StackSig.proper w [])) (S.mul a a')
      rw [S.ext_refl] at hcon; rw [heq, <- hcon, hexm]
  . match h with
    | Exists.intro q (Exists.intro w' (Exists.intro b (Exists.intro a'
        (And.intro hf (And.intro hc (And.intro ha heq)))))) =>
      match prop_5_4_forward hc with
      | Exists.intro s (Exists.intro hle (Exists.intro a (And.intro hs hbe))) =>
        have hmul := (sigMul_word_eq_iff s w w').mpr hle
        refine Exists.intro q (Exists.intro s (Exists.intro w' (Exists.intro a (Exists.intro a'
          (And.intro hf (And.intro hs (And.intro ha (Exists.intro hmul ?_))))))))
        have hexm := S.ext_mul hle (OrderedMonoid.le_refl (StackSig.proper w' [])) a a'
        rw [<- hbe, S.ext_refl] at hexm
        have hcon := S.ext_congr hmul (sigMul_proper_strict w w' [])
          (OrderedMonoid.mul_le_mul hle (OrderedMonoid.le_refl (StackSig.proper w' [])))
          (OrderedMonoid.le_refl (StackSig.proper w [])) (S.mul a a')
        rw [S.ext_refl] at hcon; rw [heq, <- hexm, hcon]

/-- Combined state map identifying `q0 : Q_A` with `Sum.inl p'`. -/
def combState {P Q_A : Type} [DecidableEq Q_A] (p' : P) (q0 q : Q_A) : Sum P Q_A :=
  if q = q0 then Sum.inl p' else Sum.inr q

private def combAutRules {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P Q_A : Type} [DecidableEq Q_A]
    (p' : P) (A : IndexedWAut (restrictToWords S) Q_A) (q0 : Q_A) :
    List (Prod Q_A (Prod Gamma Q_A)) -> List (WPDSRule (Sum P Q_A) S.toIndexedSemiring)
  | [] => []
  | (q1, g, q2) :: rest =>
    if q2 = q0 then combAutRules p' A q0 rest
    else WPDSRule.mk (combState p' q0 q1) g (Sum.inr q2) [] (A.edge q1 g q2) :: combAutRules p' A q0 rest

/-- Combined WPDS joining `P` and `A` with `p'` identified with `q0` (**Section 5.3**). -/
def combinedWPDS {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)}
    (P : IndexedWPDS S.toIndexedSemiring) (p' : P.P) {Q_A : Type} [FinAlpha Q_A] [DecidableEq Q_A]
    (A : IndexedWAut (restrictToWords S) Q_A) (q0 : Q_A) : IndexedWPDS S.toIndexedSemiring where
  P := Sum P.P Q_A
  rules := P.rules.map (fun r => WPDSRule.mk (Sum.inl r.src) r.pop (Sum.inl r.dst) r.push r.weight) ++
    combAutRules p' A q0 FinAlpha.univ

private theorem mem_combAutRules {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P Q_A : Type} [DecidableEq Q_A]
    (p' : P) (A : IndexedWAut (restrictToWords S) Q_A) (q0 : Q_A) :
    forall (ts : List (Prod Q_A (Prod Gamma Q_A))) {r : WPDSRule (Sum P Q_A) S.toIndexedSemiring},
      Membership.mem (combAutRules p' A q0 ts) r ->
      Exists fun q1 => Exists fun g => Exists fun q2 =>
        Not (q2 = q0) /\ r = WPDSRule.mk (combState p' q0 q1) g (Sum.inr q2) [] (A.edge q1 g q2)
  | [], _, h => nomatch h
  | (q1, g, q2) :: rest, r, h => by
    dsimp only [combAutRules] at h
    by_cases hq : q2 = q0
    . simp only [hq, ite_true] at h; exact mem_combAutRules p' A q0 rest h
    . simp only [hq, ite_false] at h
      rcases List.mem_cons.mp h with rfl | htail
      . exact Exists.intro q1 (Exists.intro g (Exists.intro q2 (And.intro hq rfl)))
      . exact mem_combAutRules p' A q0 rest htail

private theorem mem_combAutRules_of_ne {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P Q_A : Type} [DecidableEq Q_A]
    (p' : P) (A : IndexedWAut (restrictToWords S) Q_A) (q0 : Q_A) :
    forall (ts : List (Prod Q_A (Prod Gamma Q_A))) {q1 : Q_A} {g : Gamma} {q2 : Q_A},
      Membership.mem ts (q1, g, q2) -> Not (q2 = q0) ->
      Membership.mem (combAutRules p' A q0 ts)
        (WPDSRule.mk (combState p' q0 q1) g (Sum.inr q2) [] (A.edge q1 g q2))
  | [], _, _, _, hm, _ => nomatch hm
  | (a, b, c) :: rest, q1, g, q2, hm, hne => by
    dsimp only [combAutRules]
    rcases List.mem_cons.mp hm with heq | htail
    . injection heq with ha hbc; injection hbc with hb hc; subst ha; subst hb; subst hc
      simp only [hne, ite_false]; exact List.mem_cons_self ..
    . by_cases hc : c = q0
      . simp only [hc, ite_true]; exact mem_combAutRules_of_ne p' A q0 rest htail hne
      . simp only [hc, ite_false]; exact List.mem_cons_of_mem _ (mem_combAutRules_of_ne p' A q0 rest htail hne)

private theorem mem_combinedWPDS_cases {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {p' : P.P} {Q_A : Type} [FinAlpha Q_A] [DecidableEq Q_A]
    {A : IndexedWAut (restrictToWords S) Q_A} {q0 : Q_A}
    {r : WPDSRule (Sum P.P Q_A) S.toIndexedSemiring}
    (hm : Membership.mem (combinedWPDS P p' A q0).rules r) :
    (Exists fun rp : WPDSRule P.P S.toIndexedSemiring =>
      Membership.mem P.rules rp /\
      r = WPDSRule.mk (Sum.inl rp.src) rp.pop (Sum.inl rp.dst) rp.push rp.weight) \/
    (Exists fun q1 => Exists fun g => Exists fun q2 =>
      Not (q2 = q0) /\ r = WPDSRule.mk (combState p' q0 q1) g (Sum.inr q2) [] (A.edge q1 g q2)) := by
  dsimp only [combinedWPDS] at hm
  rcases List.mem_append.mp hm with hm1 | hm2
  . match List.mem_map.mp hm1 with
    | Exists.intro rp (And.intro hrp heq) => exact Or.inl (Exists.intro rp (And.intro hrp heq.symm))
  . exact Or.inr (mem_combAutRules p' A q0 FinAlpha.univ hm2)

private theorem comb_inr_inl_false {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {p' : P.P} {Q_A : Type} [FinAlpha Q_A] [DecidableEq Q_A]
    {A : IndexedWAut (restrictToWords S) Q_A} {q0 : Q_A}
    {u1 u2 : Sum P.P Q_A} {s : StackSig Gamma} {a : S.D s}
    (hs : WPDSStep (combinedWPDS P p' A q0) u1 s a u2) :
    forall q p2, u1 = Sum.inr q -> u2 = Sum.inl p2 -> False :=
  @WPDSStep.rec _ _ _ (combinedWPDS P p' A q0)
    (fun u1 _ _ u2 _ => forall q p2, u1 = Sum.inr q -> u2 = Sum.inl p2 -> False)
    (fun _ q p2 h1 h2 => by rw [h1] at h2; cases h2)
    (fun {r} hm q p2 h1 h2 => by
      rcases mem_combinedWPDS_cases hm with hP | hA
      . match hP with | Exists.intro _ (And.intro _ heq) => rw [heq] at h1; cases h1
      . match hA with
        | Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro _ heq))) => rw [heq] at h2; cases h2)
    (fun {u0 um uf _ _ _ _} _ _ _ ih1 ih2 q p2 h1 h2 => by
      cases um with | inl pm => exact ih1 q pm h1 rfl | inr qm => exact ih2 qm p2 rfl h2)
    _ _ _ _ hs

private theorem comb_inl_inl_forward {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {p' : P.P} {Q_A : Type} [FinAlpha Q_A] [DecidableEq Q_A]
    {A : IndexedWAut (restrictToWords S) Q_A} {q0 : Q_A}
    {u1 u2 : Sum P.P Q_A} {s : StackSig Gamma} {a : S.D s}
    (hs : WPDSStep (combinedWPDS P p' A q0) u1 s a u2) :
    forall p1 p2, u1 = Sum.inl p1 -> u2 = Sum.inl p2 -> WPDSStep P p1 s a p2 :=
  @WPDSStep.rec _ _ _ (combinedWPDS P p' A q0)
    (fun u1 s a u2 _ => forall p1 p2, u1 = Sum.inl p1 -> u2 = Sum.inl p2 -> WPDSStep P p1 s a p2)
    (fun _ p1 p2 h1 h2 => by rw [h1] at h2; injection h2 with hp; subst hp; exact WPDSStep.one p1)
    (fun {r} hm p1 p2 h1 h2 => by
      rcases mem_combinedWPDS_cases hm with hP | hA
      . match hP with
        | Exists.intro rp (And.intro hrp heq) =>
          subst heq; injection h1 with hsrc; injection h2 with hdst; subst hsrc; subst hdst; exact WPDSStep.rule hrp
      . match hA with
        | Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro _ heq))) => rw [heq] at h2; cases h2)
    (fun {u0 um uf _ _ _ _} _ h2 hne ih1 ih2 p1 p2 ha hb => by
      cases um with
      | inl pm => exact WPDSStep.trans (ih1 p1 pm ha rfl) (ih2 pm p2 rfl hb) hne
      | inr qm => exact False.elim (comb_inr_inl_false h2 qm p2 rfl hb))
    _ _ _ _ hs

private theorem comb_inl_inl_backward {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {p' : P.P} {Q_A : Type} [FinAlpha Q_A] [DecidableEq Q_A]
    {A : IndexedWAut (restrictToWords S) Q_A} {q0 : Q_A}
    {p1 p2 : P.P} {s : StackSig Gamma} {a : S.D s} (hs : WPDSStep P p1 s a p2) :
    WPDSStep (combinedWPDS P p' A q0) (Sum.inl p1) s a (Sum.inl p2) := by
  induction hs with
  | one q => exact @WPDSStep.one _ _ _ (combinedWPDS P p' A q0) (Sum.inl q)
  | rule hm =>
    rename_i rp
    have hmem : Membership.mem (combinedWPDS P p' A q0).rules
        (WPDSRule.mk (Sum.inl rp.src) rp.pop (Sum.inl rp.dst) rp.push rp.weight) := by
      dsimp only [combinedWPDS]
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr (Exists.intro rp (And.intro hm rfl))))
    exact @WPDSStep.rule _ _ _ (combinedWPDS P p' A q0) _ hmem
  | trans _ _ hne ih1 ih2 => exact @WPDSStep.trans _ _ _ (combinedWPDS P p' A q0) _ _ _ _ _ _ _ ih1 ih2 hne

private theorem comb_inr_inr_to_autTrans {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {p' : P.P} {Q_A : Type} [FinAlpha Q_A] [DecidableEq Q_A]
    {A : IndexedWAut (restrictToWords S) Q_A} {q0 : Q_A}
    {u1 u2 : Sum P.P Q_A} {w : List Gamma} {a : S.D (.proper w [])}
    (hw : WPDSStepWord (combinedWPDS P p' A q0) u1 w a u2) :
    forall q1 q2, u1 = Sum.inr q1 -> u2 = Sum.inr q2 -> AutTrans A q1 w q2 a :=
  @WPDSStepWord.rec _ _ _ (combinedWPDS P p' A q0)
    (fun u1 w a u2 _ => forall q1 q2, u1 = Sum.inr q1 -> u2 = Sum.inr q2 -> AutTrans A q1 w q2 a)
    (fun _ q1 q2 h1 h2 => by rw [h1] at h2; injection h2 with hq; subst hq; exact AutTrans.nil q1)
    (fun {r tail qf a2} hm _ ih q1 q2 h1 h2 => by
      rcases mem_combinedWPDS_cases hm with hP | hA
      . match hP with | Exists.intro _ (And.intro _ heq) => rw [heq] at h1; cases h1
      . match hA with
        | Exists.intro u1 (Exists.intro g (Exists.intro u2 (And.intro _ heq))) =>
          subst heq; dsimp only at h1
          have hq1 : u1 = q1 := by
            by_cases hu : u1 = q0
            . simp [combState, hu] at h1
            . simp [combState, hu] at h1; injection h1
          subst hq1
          have hcat := AutTrans.concat (AutTrans.single u1 u2 g) (ih u2 q2 rfl h2)
          have heq_mul : (restrictToWords S).mul (A.edge u1 g u2) a2 =
              castD S.D (sigMul_proper_right (w1 := [g]) (w1' := ([] : List Gamma))
                (w2 := [] ++ tail) (w2' := []) (r := tail) rfl) (S.mul (A.edge u1 g u2) a2) :=
            castD_irrel S.D _ _ _
          change AutTrans A u1 (g :: tail) q2 _; rw [<- heq_mul]; exact hcat)
    _ _ _ _ hw

private theorem wpds_prepend_rule_word_right {Gamma : Type} [DecidableEq Gamma]
    {S : IndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S}
    {r : WPDSRule P.P S} (hr : Membership.mem P.rules r)
    {s : StackSig Gamma} {a1 : S.D s} {p' : P.P}
    (hs : WPDSStep P r.dst s a1 p') {w' tail : List Gamma}
    (hmul : sigMul s (.proper w' []) = .proper (r.push ++ tail) []) :
    Exists fun _hne : Not (sigMul (.proper [r.pop] r.push) s = .top) =>
      Exists fun _hmul2 : sigMul (sigMul (.proper [r.pop] r.push) s) (.proper w' []) =
          .proper (r.pop :: tail) [] =>
        WPDSStep P r.src (sigMul (.proper [r.pop] r.push) s) (S.mul r.weight a1) p' := by
  have hcompat : Compat (.proper [r.pop] r.push) s := by
    cases s with
    | top => rw [sigMul_top_left] at hmul; cases hmul
    | proper u1 u2 =>
      have hne1 : Not (sigMul (.proper u1 u2) (.proper w' []) = .top) := by rw [hmul]; intro ht; cases ht
      rcases (sigMul_ne_top_iff (.proper u1 u2) (.proper w' [])).mp hne1 with _hl | _hr
      . cases _hl with | intro d hd =>
        rw [sigMul_proper_left hd] at hmul; injection hmul with hu1 _; subst hu1
        exact Or.inr (Exists.intro tail rfl)
      . cases _hr with | intro d hd =>
        rw [sigMul_proper_right hd] at hmul; injection hmul with hpre _
        rcases list_prefix_dichotomy hpre with _hl2 | _hr2
        . cases _hl2 with | intro t ht => exact Or.inl (Exists.intro t ht.1)
        . cases _hr2 with | intro t ht => exact Or.inr (Exists.intro t ht.1)
  have hne := (sigMul_ne_top_iff (.proper [r.pop] r.push) s).mpr hcompat
  have hmul2 : sigMul (sigMul (.proper [r.pop] r.push) s) (.proper w' []) = .proper (r.pop :: tail) [] := by
    rw [sigMul_assoc, hmul]
    exact sigMul_proper_right (w1 := [r.pop]) (w1' := r.push) (w2 := r.push ++ tail) (w2' := []) (r := tail) rfl
  exact Exists.intro hne (Exists.intro hmul2 (WPDSStep.trans (WPDSStep.rule hr) hs hne))

private theorem comb_inl_inr_decomp {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {p' : P.P} {Q_A : Type} [FinAlpha Q_A] [DecidableEq Q_A]
    {A : IndexedWAut (restrictToWords S) Q_A} {q0 : Q_A}
    {u1 u2 : Sum P.P Q_A} {w : List Gamma} {c : S.D (.proper w [])}
    (hw : WPDSStepWord (combinedWPDS P p' A q0) u1 w c u2) :
    forall (p : P.P) (qf : Q_A), u1 = Sum.inl p -> u2 = Sum.inr qf ->
      Exists fun s : StackSig Gamma => Exists fun w' : List Gamma =>
        Exists fun a : S.D s => Exists fun a' : S.D (.proper w' []) =>
          WPDSStep P p s a p' /\ AutTrans A q0 w' qf a' /\
          Exists fun hmul : sigMul s (.proper w' []) = .proper w [] => c = castD S.D hmul (S.mul a a') :=
  @WPDSStepWord.rec _ _ _ (combinedWPDS P p' A q0)
    (fun u1 w c u2 _ => forall (p : P.P) (qf : Q_A), u1 = Sum.inl p -> u2 = Sum.inr qf ->
      Exists fun s : StackSig Gamma => Exists fun w' : List Gamma =>
        Exists fun a : S.D s => Exists fun a' : S.D (.proper w' []) =>
          WPDSStep P p s a p' /\ AutTrans A q0 w' qf a' /\
          Exists fun hmul : sigMul s (.proper w' []) = .proper w [] => c = castD S.D hmul (S.mul a a'))
    (fun _ p qf h1 h2 => by rw [h1] at h2; cases h2)
    (fun {r tail _ a2} hm hrest ih p qf h1 h2 => by
      rcases mem_combinedWPDS_cases hm with hP | hA
      . match hP with
        | Exists.intro rp (And.intro hrp heq) =>
          subst heq; dsimp only at h1; injection h1 with hp; subst hp
          match ih rp.dst qf rfl h2 with
          | Exists.intro s1 (Exists.intro w' (Exists.intro a1 (Exists.intro a'
              (And.intro hs1 (And.intro ha' (Exists.intro hmul1 heq2)))))) =>
            match wpds_prepend_rule_word_right hrp hs1 hmul1 with
            | Exists.intro _hne (Exists.intro hmul2 hstep) =>
              refine Exists.intro (sigMul (.proper [rp.pop] rp.push) s1) (Exists.intro w'
                (Exists.intro (S.mul rp.weight a1) (Exists.intro a'
                  (And.intro hstep (And.intro ha' (Exists.intro hmul2 ?_))))))
              rw [heq2, S.mul_castD_right, castD_trans]; exact castD_mul_assoc S.toIndexedSemiring _ _ rp.weight a1 a'
      . match hA with
        | Exists.intro q1 (Exists.intro g (Exists.intro q2 (And.intro _ heq))) =>
          subst heq; dsimp only at h1
          have hq1 : q1 = q0 := by by_cases hq : q1 = q0; exact hq; simp [combState, hq] at h1
          subst q1
          have hp : p = p' := by
            have hst : combState p' q0 q0 = Sum.inl p' := by dsimp only [combState]; split; rfl; contradiction
            rw [hst] at h1; injection h1 with heqp; exact heqp.symm
          subst p
          have ha_tail := comb_inr_inr_to_autTrans hrest q2 qf rfl h2
          let a' : S.D (.proper (g :: tail) []) := (restrictToWords S).mul (A.edge q0 g q2) a2
          have hmul : sigMul (.proper [] []) (.proper (g :: tail) []) = .proper (g :: tail) [] := sigMul_one_left _
          refine Exists.intro (.proper [] []) (Exists.intro (g :: tail) (Exists.intro S.one (Exists.intro a'
            (And.intro (WPDSStep.one p')
              (And.intro (AutTrans.concat (AutTrans.single q0 q2 g) ha_tail) (Exists.intro hmul ?_))))))
          have ha_eq : a' = castD S.D (sigMul_proper_right (w1 := [g]) (w1' := ([] : List Gamma))
              (w2 := [] ++ tail) (w2' := []) (r := tail) rfl) (S.mul (A.edge q0 g q2) a2) :=
            castD_irrel S.D _ _ _
          rw [castD_one_mul S.toIndexedSemiring hmul rfl a', castD_rfl, ha_eq])
    _ _ _ _ hw

private theorem autTrans_to_comb {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : IndexedWPDS S.toIndexedSemiring}
    {p' : P.P} {Q_A : Type} [FinAlpha Q_A] [DecidableEq Q_A]
    {A : IndexedWAut (restrictToWords S) Q_A} {q0 : Q_A}
    (hno_in : forall q g, A.edge q g q0 = S.zero (.proper [g] []))
    {q1 q2 : Q_A} {w : List Gamma} {a : (restrictToWords S).D w} (ht : AutTrans A q1 w q2 a) :
    a = S.zero (.proper w []) \/
    WPDSStep (combinedWPDS P p' A q0) (combState p' q0 q1) (.proper w []) a (combState p' q0 q2) := by
  induction ht with
  | nil q => exact Or.inr (@WPDSStep.one _ _ _ (combinedWPDS P p' A q0) (combState p' q0 q))
  | single q1 q2 g =>
    by_cases hq2 : q2 = q0
    . subst hq2; exact Or.inl (hno_in q1 g)
    . have hmem : Membership.mem (combinedWPDS P p' A q0).rules
          (WPDSRule.mk (combState p' q0 q1) g (Sum.inr q2) [] (A.edge q1 g q2)) := by
        dsimp only [combinedWPDS]
        exact List.mem_append.mpr (Or.inr
          (mem_combAutRules_of_ne p' A q0 FinAlpha.univ (FinAlpha.mem_univ (q1, g, q2)) hq2))
      have hst : combState p' q0 q2 = Sum.inr q2 := by dsimp only [combState]; split; contradiction; rfl
      rw [hst]; exact Or.inr (@WPDSStep.rule _ _ _ (combinedWPDS P p' A q0) _ hmem)
  | concat h1 h2 ih1 ih2 =>
    rename_i u1 u2 b1 b2
    let b1' : S.D (.proper u1 []) := b1; let b2' : S.D (.proper u2 []) := b2
    rcases ih1 with hz1 | hs1
    . left; change castD S.D (sigMul_word_word u1 u2) (S.mul b1' b2') = S.zero (.proper (u1 ++ u2) [])
      have hz1' : b1' = S.zero (.proper u1 []) := hz1
      rw [hz1', S.zero_mul]; exact S.castD_zero (sigMul_word_word u1 u2)
    . rcases ih2 with hz2 | hs2
      . left; change castD S.D (sigMul_word_word u1 u2) (S.mul b1' b2') = S.zero (.proper (u1 ++ u2) [])
        have hz2' : b2' = S.zero (.proper u2 []) := hz2
        rw [hz2', S.mul_zero]; exact S.castD_zero (sigMul_word_word u1 u2)
      . right
        have hne : Not (sigMul (.proper u1 []) (.proper u2 []) = .top) := by
          rw [sigMul_word_word u1 u2]; intro h; cases h
        exact wpdsStep_castD (sigMul_word_word u1 u2)
          (@WPDSStep.trans _ _ _ (combinedWPDS P p' A q0) _ _ _ _ _ _ _ hs1 hs2 hne)

private theorem ite_evalAut_true {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : Type} [FinAlpha P] [DecidableEq P]
    (A : WAut S P) (p : P) (w : List Gamma) (p' : P) {b : Bool} (hb : b = true) :
    (if b then (evalAut A p w p' : S.D (.proper w [])) else S.zero (.proper w [])) =
      (evalAut A p w p' : S.D (.proper w [])) := by cases hb; rfl

private theorem ite_evalAut_false {Gamma : Type} [DecidableEq Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)} {P : Type} [FinAlpha P] [DecidableEq P]
    (A : WAut S P) (p : P) (w : List Gamma) (p' : P) {b : Bool} (hb : b = false) :
    (if b then (evalAut A p w p' : S.D (.proper w [])) else S.zero (.proper w [])) =
      S.zero (.proper w []) := by cases hb; rfl

private theorem ile_eq_right {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) {m : M}
    {a b c : S.D m} (h : ile S a b) (heq : b = c) : ile S a c := by subst heq; exact h

private theorem finJoinOf_eq {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) (m : M)
    {Pred : S.D m -> Prop} {u1 u2 : S.D m} (heq : u1 = u2) (h : FinJoinOf S m Pred u1) :
    FinJoinOf S m Pred u2 := by subst heq; exact h

/-- **Section 5.3 (`delta_{P, A}`):** Evaluating the saturated combined automaton `A_comb` of
`combinedWPDS P p' A q0` and summing over final states of `A` yields the exact `IsIndexedLUB`
of `RegTargetTerm P A q0 isFinal p w p'`. -/
theorem section_5_3_regular_reachability {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {S : IdempotentIndexedSemiring (StackSig Gamma)}
    (P : IndexedWPDS S.toIndexedSemiring) (p' : P.P)
    {Q_A : Type} [FinAlpha Q_A] [DecidableEq Q_A]
    (A : IndexedWAut (restrictToWords S) Q_A) (q0 : Q_A) (isFinal : Q_A -> Bool)
    (hno_in : forall q g, A.edge q g q0 = S.zero (.proper [g] []))
    {A_comb : WAut S (Sum P.P Q_A)}
    (hed : EdgeSubWPDSSum (combinedWPDS P p' A q0) A_comb)
    (hsat : Saturated (combinedWPDS P p' A q0) A_comb) (p : P.P) (w : List Gamma) :
    IsIndexedLUB S (.proper w []) (RegTargetTerm P A q0 isFinal p w p')
      (finSum S.toIndexedSemiring (.proper w []) (FinAlpha.univ : List Q_A)
        (fun q => if isFinal q then evalAut A_comb (Sum.inl p) w (combState p' q0 q)
                  else S.zero (.proper w []))) := by
  refine isIndexedLUB_of_ub_and_finJoinOf S (.proper w []) ?_ ?_
  . intro c hc
    match hc with
    | Exists.intro q (Exists.intro s (Exists.intro w' (Exists.intro a (Exists.intro a'
        (And.intro hf (And.intro hs (And.intro ha (Exists.intro hmul heq)))))))) =>
      have hterm : ile S c (evalAut A_comb (Sum.inl p) w (combState p' q0 q)) := by
        rcases autTrans_to_comb hno_in ha with hz | ha_step
        . rw [heq, hz, S.mul_zero]
          have hcz : castD S.D hmul (S.zero (MonoidStr.mul s (.proper w' []))) =
              S.zero (.proper w []) := S.castD_zero hmul
          rw [hcz]; exact zero_ile S _
        . have hst0 : combState p' q0 q0 = Sum.inl p' := by dsimp only [combState]; split; rfl; contradiction
          rw [hst0] at ha_step
          have hne : Not (sigMul s (.proper w' []) = .top) := by rw [hmul]; intro h; cases h
          have hstep := wpdsStep_castD hmul (WPDSStep.trans (comb_inl_inl_backward hs) ha_step hne)
          rw [<- heq] at hstep; exact lemma_5_8_evalAut hsat hstep
      let f : Q_A -> S.D (.proper w []) := fun r =>
        if isFinal r then evalAut A_comb (Sum.inl p) w (combState p' q0 r) else S.zero (.proper w [])
      exact ile_trans S (ile_eq_right S hterm (ite_evalAut_true A_comb (Sum.inl p) w (combState p' q0 q) hf).symm)
        (ile_finSum_of_mem S (.proper w []) f FinAlpha.univ (FinAlpha.mem_univ q))
  . refine finJoinOf_finSum S (.proper w []) (RegTargetTerm P A q0 isFinal p w p')
      (fun q => if isFinal q then evalAut A_comb (Sum.inl p) w (combState p' q0 q)
                else S.zero (.proper w [])) FinAlpha.univ (fun q _ => ?_)
    by_cases hfq : isFinal q = true
    . refine finJoinOf_eq S (.proper w [])
        (ite_evalAut_true A_comb (Sum.inl p) w (combState p' q0 q) hfq).symm ?_
      have hfj_comb : FinJoinOf S (.proper w [])
          (fun c => WPDSStep (combinedWPDS P p' A q0) (Sum.inl p) (.proper w []) c (combState p' q0 q))
          (evalAut A_comb (Sum.inl p) w (combState p' q0 q)) :=
        finJoinOf_bind S (.proper w []) (evalAut_finJoinOf_sig A_comb w (Sum.inl p) (combState p' q0 q))
          (fun _ ht => finJoinOf_autTrans_of_edgeSub hed ht)
      refine finJoinOf_mono S (.proper w []) (fun c hc => ?_) hfj_comb
      by_cases hq0 : q = q0
      . subst hq0
        have hst : combState p' q q = Sum.inl p' := by dsimp only [combState]; split; rfl; contradiction
        rw [hst] at hc
        refine Exists.intro q (Exists.intro (.proper w []) (Exists.intro []
          (Exists.intro c (Exists.intro S.one
            (And.intro hfq (And.intro (comb_inl_inl_forward hc p p' rfl rfl)
              (And.intro (AutTrans.nil q) (Exists.intro (sigMul_one_right _) ?_))))))))
        exact (castD_rfl S.D c).symm.trans (castD_mul_one S.toIndexedSemiring (sigMul_one_right _) rfl c).symm
      . have hst : combState p' q0 q = Sum.inr q := by dsimp only [combState]; split; contradiction; rfl
        rw [hst] at hc
        match comb_inl_inr_decomp (wpdsStep_word_iff.mp hc) p q rfl rfl with
        | Exists.intro s (Exists.intro w' (Exists.intro a (Exists.intro a'
            (And.intro hs (And.intro ha (Exists.intro hmul heq)))))) =>
          exact Exists.intro q (Exists.intro s (Exists.intro w' (Exists.intro a (Exists.intro a'
            (And.intro hfq (And.intro hs (And.intro ha (Exists.intro hmul heq))))))))
    . have hfqf : isFinal q = false := Bool.eq_false_iff.mpr hfq
      exact finJoinOf_eq S (.proper w [])
        (ite_evalAut_false A_comb (Sum.inl p) w (combState p' q0 q) hfqf).symm
        (finJoinOf_zero S (.proper w []) _)

/-! ## Section 6: `Example 5.7` Figure 1 `P_ex` Height-6 Witness -/

/-- `heightIndexedSemiring Gamma` is locally bounded (`0`-choice). -/
theorem heightIndexedSemiring_locallyBounded (Gamma : Type) [DecidableEq Gamma] :
    LocallyBounded (heightIndexedSemiring Gamma).toIdempotentIndexedSemiring := by
  intro g
  have hsome : forall (k : Nat) (hinv : [g].length <= k /\ ([] : List Gamma).length <= k),
      Acc (fun b a : (heightIndexedSemiring Gamma).D (.proper [g] []) =>
        StrictILt (heightIndexedSemiring Gamma).toIdempotentIndexedSemiring (.proper [g] []) a b)
        (HeightDom.mkSome ([g], []) k hinv.1 hinv.2) := by
    intro k; induction k using Nat.lt_wfRel.wf.induction with
    | h k ih =>
      intro hinv
      refine Acc.intro (HeightDom.mkSome ([g], []) k hinv.1 hinv.2) (fun b hlt => ?_)
      cases hlt with | intro hle hne => cases b with | mk vb hvb =>
      cases vb with
      | none =>
        have hs : (heightIndexedSemiring Gamma).toIdempotentIndexedSemiring.add (m := .proper [g] [])
            (HeightDom.mkSome ([g], []) k hinv.1 hinv.2) (Subtype.mk none hvb) =
            HeightDom.mkSome ([g], []) k hinv.1 hinv.2 := HeightDom.ext_val rfl
        exact False.elim (hne (hs.symm.trans hle))
      | some k' =>
        have hmin : min k k' = k' := by have hs := congrArg Subtype.val hle; injection hs
        have hk'le : k' <= k := by rw [<- hmin]; exact Nat.min_le_left k k'
        have hk'ne : Not (k' = k) := fun heqk => hne (HeightDom.ext_val (congrArg some heqk.symm))
        exact ih k' (Nat.lt_of_le_of_ne hk'le hk'ne) hvb
  refine WellFounded.intro (fun a => ?_)
  cases a with | mk va hva =>
  cases va with
  | some k => exact hsome k hva
  | none =>
    refine Acc.intro (Subtype.mk none hva) (fun b hlt => ?_)
    cases hlt with | intro _ hne => cases b with | mk vb hvb =>
    cases vb with | none => exact False.elim (hne rfl) | some k => exact hsome k hvb

/-- Figure 1(a) pushdown system `P_ex` (**Example 5.7**) over `heightIndexedSemiring Unit`,
incorporating the corrected push rule `(p0, g, p1, g^3, 3)`. -/
def pexWPDS : IndexedWPDS (heightIndexedSemiring Unit).toIndexedSemiring where
  P := Fin 4
  rules :=
    [ WPDSRule.mk 0 () 1 [(), (), ()] (HeightDom.mkSome ([()], [(), (), ()]) 3 (by decide) (by decide))
    , WPDSRule.mk 1 () 1 [(), (), (), ()] (HeightDom.mkSome ([()], [(), (), (), ()]) 4 (by decide) (by decide))
    , WPDSRule.mk 1 () 2 [] (HeightDom.mkSome ([()], []) 1 (by decide) (by decide))
    , WPDSRule.mk 2 () 3 [] (HeightDom.mkSome ([()], []) 1 (by decide) (by decide))
    , WPDSRule.mk 3 () 2 [] (HeightDom.mkSome ([()], []) 1 (by decide) (by decide)) ]

private def heightDec (g : Unit) :
    DecidableEq ((heightIndexedSemiring Unit).toIdempotentIndexedSemiring.D (.proper [g] [])) :=
  fun x y => if h : x.1 = y.1 then isTrue (HeightDom.ext_val h) else isFalse (fun heq => h (congrArg Subtype.val heq))

/-- Executable saturation result `A_{pre*}` for `P_ex` (`Figure 1(b)`). -/
def pexAut : WAut (heightIndexedSemiring Unit).toIdempotentIndexedSemiring (Fin 4) :=
  (satFuel pexWPDS heightDec 8).getD (initAut (heightIndexedSemiring Unit).toIdempotentIndexedSemiring (Fin 4))

private theorem height_add_val {Gamma : Type} [DecidableEq Gamma] {g : Gamma}
    (x y : (heightIndexedSemiring Gamma).D (.proper [g] [])) :
    ((heightIndexedSemiring Gamma).add x y).1 =
      match x.1, y.1 with | none, v => v | some a, none => some a | some a, some b => some (min a b) := by
  cases x with | mk vx _ => cases y with | mk vy _ => cases vx <;> cases vy <;> rfl

private theorem height_listAdd_eq_some {Gamma : Type} [DecidableEq Gamma] (g : Gamma) (k : Nat) :
    forall ls : List ((heightIndexedSemiring Gamma).D (.proper [g] [])),
      (listAdd (heightIndexedSemiring Gamma).toIndexedSemiring (.proper [g] []) ls).1 = some k ->
      Exists fun a => Membership.mem ls a /\ a.1 = some k
  | [], h => by cases h
  | x :: xs, h => by
    dsimp only [listAdd] at h; rw [height_add_val] at h
    cases hx : x.1 with
    | none =>
      rw [hx] at h
      match height_listAdd_eq_some g k xs h with
      | Exists.intro a (And.intro ha hval) => exact Exists.intro a (And.intro (List.mem_cons_of_mem _ ha) hval)
    | some kx =>
      cases hxs : (listAdd (heightIndexedSemiring Gamma).toIndexedSemiring (.proper [g] []) xs).1 with
      | none =>
        rw [hx, hxs] at h; injection h with hk
        exact Exists.intro x (And.intro (List.mem_cons_self ..) (by rw [hx, hk]))
      | some kxs =>
        rw [hx, hxs] at h; injection h with hmin
        by_cases hkx : kx <= kxs
        . rw [Nat.min_eq_left hkx] at hmin; exact Exists.intro x (And.intro (List.mem_cons_self ..) (by rw [hx, hmin]))
        . rw [Nat.min_eq_right (Nat.le_of_not_ge hkx)] at hmin
          match height_listAdd_eq_some g k xs (hxs.trans (congrArg some hmin)) with
          | Exists.intro a (And.intro ha hval) => exact Exists.intro a (And.intro (List.mem_cons_of_mem _ ha) hval)

/-- Kernel-verified **Example 5.7** (`Figure 1(b)`): `satFuel` terminates in 8 steps, reproduces
all 6 edges (`1->2:1`, `2->3:1`, `3->2:1`, `1->3:4`, `0->2:3`, `0->3:6`), and **Theorem 5.6**
certifies that `6` is the exact minimum maximum stack height from `<p0, gamma>` to `<p3, eps>`. -/
theorem example_5_7_pex_height_6_witness :
    satFuel pexWPDS heightDec 8 = some pexAut /\
    (pexAut.edge (1 : Fin 4) () (2 : Fin 4)).1 = some 1 /\
    (pexAut.edge (2 : Fin 4) () (3 : Fin 4)).1 = some 1 /\
    (pexAut.edge (3 : Fin 4) () (2 : Fin 4)).1 = some 1 /\
    (pexAut.edge (1 : Fin 4) () (3 : Fin 4)).1 = some 4 /\
    (pexAut.edge (0 : Fin 4) () (2 : Fin 4)).1 = some 3 /\
    (pexAut.edge (0 : Fin 4) () (3 : Fin 4)).1 = some 6 /\
    IsIndexedLUB (heightIndexedSemiring Unit).toIdempotentIndexedSemiring (.proper [()] [])
      (fun a => WPDSStep pexWPDS (0 : Fin 4) (.proper [()] []) a (3 : Fin 4))
      (pexAut.edge (0 : Fin 4) () (3 : Fin 4)) /\
    (Exists fun a => WPDSStep pexWPDS (0 : Fin 4) (.proper [()] []) a (3 : Fin 4) /\ a.1 = some 6) := by
  have hsat_eq : satFuel pexWPDS heightDec 8 = some pexAut := rfl
  have h12 : (pexAut.edge (1 : Fin 4) () (2 : Fin 4)).1 = some 1 := rfl
  have h23 : (pexAut.edge (2 : Fin 4) () (3 : Fin 4)).1 = some 1 := rfl
  have h32 : (pexAut.edge (3 : Fin 4) () (2 : Fin 4)).1 = some 1 := rfl
  have h13 : (pexAut.edge (1 : Fin 4) () (3 : Fin 4)).1 = some 4 := rfl
  have h02 : (pexAut.edge (0 : Fin 4) () (2 : Fin 4)).1 = some 3 := rfl
  have h03 : (pexAut.edge (0 : Fin 4) () (3 : Fin 4)).1 = some 6 := rfl
  have hspec := satFuel_spec hsat_eq
  have hthm := (theorem_5_6_of_edgeSub hspec.1 hspec.2 (0 : Fin 4) (3 : Fin 4) ()).2
  refine And.intro hsat_eq (And.intro h12 (And.intro h23 (And.intro h32
    (And.intro h13 (And.intro h02 (And.intro h03 (And.intro hthm ?_)))))))
  match hspec.1 (0 : Fin 4) () (3 : Fin 4) with
  | Exists.intro ls (And.intro hls heq) =>
    match height_listAdd_eq_some () 6 ls (by rw [<- heq, h03]) with
    | Exists.intro a (And.intro ha hval_a) => exact Exists.intro a (And.intro (hls a ha) hval_a)

end PNP.Minamide16

