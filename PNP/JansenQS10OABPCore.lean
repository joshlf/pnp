/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore

/-!
# Ordered Algebraic Branching Programs and Read-Preserving `pi`-Obliviousification

This module lays the core graph-theoretic and algebraic foundation for Maurice Jansen, Youming
Qiao, and Jayalal Sarma M.N., *"Bounding the Width of Ordered Algebraic Branching Programs"*
(FSTTCS 2010, LIPIcs Vol. 8, pp. 296-307; full version arXiv:1002.1496v1, Section 2):

1. **Layered Commutative Algebraic Branching Programs (`Section 1`):**
   - Defines edge labels `ABPLabel F n` (`var` or `const`), multigraph edges `ABPEdge F n s`,
     strictly layered programs `OrderedABP F n`, size, width, per-variable read count, maximum
     read, path reachability `HasPath`, `pi`-ordering `IsPiOrdered`, strict `pi`-obliviousness
     `IsPiOblivious`, unified edge-filtered path evaluation `evalStepsFilt`, `evalSteps`,
     `evalSub`, `evalPoly`, first/last transition edge decompositions, variable support
     `DependsOnlyOn`, constant reachability `constReach`, variable renaming `renameVars`, and
     prefix variable-zeroing restriction `restrictPrefix`.
2. **Read-Preserving `pi`-Obliviousification (`Section 2`, Lemma 2):**
   - Precomputes constant-path reachability `constReach` and constructs `obliviousify A pi` using
     a two-state intermediate layer (`mid_ready` and `mid_fresh`) preventing constant-path
     double-counting, together with an explicit `n = 0` constant guard.
   - Proves exact polynomial preservation (`obliviousify_evalPoly`), exact per-variable and
     maximum read preservation (`obliviousify_readCount`, `obliviousify_maxRead`), strict
     `pi`-obliviousness (`obliviousify_isPiOblivious`), width `<= 2 * A.numVerts`
     (`obliviousify_width_le`), and size `<= 3 * n * A.numVerts + 2` (`obliviousify_size_le`).
-/

set_option autoImplicit false

namespace PNP.JansenQS10OABPCore

open PNP.Nisan91NonCommABPCore

/-! ## Section 1: Layered Algebraic Branching Programs and Unified Filtered Evaluation -/

section ABPDefinitions

/-- Edge label of a commutative algebraic branching program: either a variable `x_v` or a scalar
constant from `F`. -/
inductive ABPLabel (F : Type*) (n : Nat) : Type _ where
  | var (v : Fin n) : ABPLabel F n
  | const (c : F) : ABPLabel F n

/-- Polynomial represented by a single edge label in `MvPolynomial (Fin n) F`. -/
noncomputable def ABPLabel.toPoly {F : Type*} [CommSemiring F] {n : Nat} :
    ABPLabel F n -> MvPolynomial (Fin n) F
  | .var v => MvPolynomial.X v
  | .const c => MvPolynomial.C c

/-- Boolean test checking whether an edge label is the specific variable `i : Fin n`. -/
def ABPLabel.isVar {F : Type*} {n : Nat} (i : Fin n) : ABPLabel F n -> Bool
  | .var j => decide (j = i)
  | .const _ => false

/-- Boolean test checking whether an edge label is a constant. -/
def ABPLabel.isConst {F : Type*} {n : Nat} : ABPLabel F n -> Bool
  | .var _ => false
  | .const _ => true

/-- Directed edge in a multigraph algebraic branching program on `numVerts` vertices. -/
structure ABPEdge (F : Type*) (n numVerts : Nat) : Type _ where
  src : Fin numVerts
  dst : Fin numVerts
  label : ABPLabel F n

/-- A strictly layered algebraic branching program `A = (G, w, s, t)` over `n` variables and
coefficient ring `F`, supporting parallel edges and constant-labeled edges. -/
structure OrderedABP (F : Type*) (n : Nat) : Type _ where
  numVerts : Nat
  depth : Nat
  src : Fin numVerts
  sink : Fin numVerts
  level : Fin numVerts -> Nat
  edges : List (ABPEdge F n numVerts)
  level_src : level src = 0
  level_sink : level sink = depth
  level_le : forall v : Fin numVerts, level v <= depth
  src_unique : forall v : Fin numVerts, level v = 0 -> v = src
  sink_unique : forall v : Fin numVerts, level v = depth -> v = sink
  edge_layered : forall e : ABPEdge F n numVerts,
    Membership.mem edges e -> level e.src + 1 = level e.dst

/-- Size of an ABP: total number of vertices `|V|`. -/
def OrderedABP.size {F : Type*} {n : Nat} (A : OrderedABP F n) : Nat := A.numVerts

/-- Number of vertices at level `ell` in `A`. -/
def OrderedABP.levelCard {F : Type*} {n : Nat} (A : OrderedABP F n) (ell : Nat) : Nat :=
  (Finset.univ.filter (fun v : Fin A.numVerts => A.level v = ell)).card

/-- Width of an ABP: maximum level cardinality across levels `0 .. A.depth`. -/
def OrderedABP.width {F : Type*} {n : Nat} (A : OrderedABP F n) : Nat :=
  (List.range (A.depth + 1)).foldr (fun ell acc => max (A.levelCard ell) acc) 0

/-- Helper lemma: `foldr max` upper-bounds every element of a list. -/
theorem le_foldr_max {alpha : Type*} (f : alpha -> Nat) (l : List alpha) (init : Nat)
    (a : alpha) (ha : Membership.mem l a) :
    f a <= l.foldr (fun x acc => max (f x) acc) init := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons hd tl ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | htl
      . exact Nat.le_max_left _ _
      . exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

/-- Helper lemma: `foldr max` is bounded above by `B` whenever `init <= B` and every element
satisfies `f a <= B`. -/
theorem foldr_max_le {alpha : Type*} (f : alpha -> Nat) (l : List alpha) (init B : Nat)
    (hinit : init <= B) (hl : forall a, Membership.mem l a -> f a <= B) :
    l.foldr (fun x acc => max (f x) acc) init <= B := by
  induction l with
  | nil => exact hinit
  | cons hd tl ih =>
      simp only [List.foldr_cons]
      exact Nat.max_le.mpr (And.intro (hl hd (List.mem_cons_self ..))
        (ih (fun a ha => hl a (List.mem_cons_of_mem hd ha))))

/-- Every level `ell <= A.depth` has cardinality at most `A.width`. -/
theorem OrderedABP.levelCard_le_width {F : Type*} {n : Nat} (A : OrderedABP F n)
    (ell : Nat) (hell : ell <= A.depth) : A.levelCard ell <= A.width :=
  le_foldr_max A.levelCard (List.range (A.depth + 1)) 0 ell
    (List.mem_range.mpr (Nat.lt_succ_of_le hell))

/-- If every level `ell <= A.depth` has cardinality at most `W`, then `A.width <= W`. -/
theorem OrderedABP.width_le_of_forall {F : Type*} {n : Nat} (A : OrderedABP F n) (W : Nat)
    (hW : forall ell : Nat, ell <= A.depth -> A.levelCard ell <= W) : A.width <= W :=
  foldr_max_le A.levelCard (List.range (A.depth + 1)) 0 W (Nat.zero_le W)
    (fun ell hell => hW ell (Nat.lt_succ_iff.mp (List.mem_range.mp hell)))

/-- Number of edges in `A` labeled by variable `i : Fin n`. -/
def OrderedABP.readCount {F : Type*} {n : Nat} (A : OrderedABP F n) (i : Fin n) : Nat :=
  (A.edges.filter (fun e => e.label.isVar i)).length

/-- Maximum per-variable read count across all `n` variables. -/
def OrderedABP.maxRead {F : Type*} {n : Nat} (A : OrderedABP F n) : Nat :=
  (List.finRange n).foldr (fun i acc => max (A.readCount i) acc) 0

/-- Every variable `i : Fin n` satisfies `A.readCount i <= A.maxRead`. -/
theorem OrderedABP.readCount_le_maxRead {F : Type*} {n : Nat} (A : OrderedABP F n)
    (i : Fin n) : A.readCount i <= A.maxRead :=
  le_foldr_max A.readCount (List.finRange n) 0 i (List.mem_finRange i)

/-- Predicate asserting that `A` is a read-`r` ABP (`R_r`-ABP). -/
def OrderedABP.IsReadR {F : Type*} {n : Nat} (A : OrderedABP F n) (r : Nat) : Prop :=
  forall i : Fin n, A.readCount i <= r

/-- `A.IsReadR r` is equivalent to `A.maxRead <= r`. -/
theorem OrderedABP.isReadR_iff_maxRead_le {F : Type*} {n : Nat} (A : OrderedABP F n) (r : Nat) :
    A.IsReadR r <-> A.maxRead <= r :=
  Iff.intro
    (fun hr => foldr_max_le A.readCount (List.finRange n) 0 r (Nat.zero_le r) (fun i _ => hr i))
    (fun hmax i => Nat.le_trans (A.readCount_le_maxRead i) hmax)

/-- Reflexive-transitive directed reachability in an `OrderedABP`. -/
inductive OrderedABP.HasPath {F : Type*} {n : Nat} (A : OrderedABP F n) :
    Fin A.numVerts -> Fin A.numVerts -> Prop where
  | refl (u : Fin A.numVerts) : OrderedABP.HasPath A u u
  | step {u v w : Fin A.numVerts} (e : ABPEdge F n A.numVerts)
      (he : Membership.mem A.edges e) (hsrc : e.src = u) (hdst : e.dst = v)
      (hp : OrderedABP.HasPath A v w) : OrderedABP.HasPath A u w

/-- Transitivity of directed reachability in an `OrderedABP`. -/
theorem OrderedABP.HasPath.trans {F : Type*} {n : Nat} {A : OrderedABP F n}
    {u v w : Fin A.numVerts} (h1 : A.HasPath u v) (h2 : A.HasPath v w) : A.HasPath u w := by
  induction h1 with
  | refl _ => exact h2
  | step e he hsrc hdst _ ih => exact OrderedABP.HasPath.step e he hsrc hdst (ih h2)

/-- Directed reachability respects level monotonicity. -/
theorem OrderedABP.HasPath.level_le {F : Type*} {n : Nat} {A : OrderedABP F n}
    {u v : Fin A.numVerts} (h : A.HasPath u v) : A.level u <= A.level v := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step e he hsrc hdst _ ih =>
      subst hsrc
      subst hdst
      have hlay := A.edge_layered e he
      omega

/-- Definition 3 (Jansen-Qiao-Sarma 2010): `A` is `pi`-ordered if whenever variable `x_i` can
precede variable `x_j` along a directed path in `A`, we have `(pi i).val < (pi j).val`. -/
def OrderedABP.IsPiOrdered {F : Type*} {n : Nat} (A : OrderedABP F n)
    (pi : Equiv.Perm (Fin n)) : Prop :=
  forall e1 e2 : ABPEdge F n A.numVerts,
    Membership.mem A.edges e1 ->
    Membership.mem A.edges e2 ->
    forall i j : Fin n,
      e1.label = .var i ->
      e2.label = .var j ->
      A.HasPath e1.dst e2.src ->
      (pi i).val < (pi j).val

/-- Strict `pi`-obliviousness: every variable appears at a unique layer and strictly earlier
variables in the `pi`-order appear at strictly smaller layers. -/
def OrderedABP.IsPiOblivious {F : Type*} {n : Nat} (A : OrderedABP F n)
    (pi : Equiv.Perm (Fin n)) : Prop :=
  forall e1 e2 : ABPEdge F n A.numVerts,
    Membership.mem A.edges e1 ->
    Membership.mem A.edges e2 ->
    forall i j : Fin n,
      e1.label = .var i ->
      e2.label = .var j ->
      ((pi i).val < (pi j).val -> A.level e1.src < A.level e2.src) /\
      (i = j -> A.level e1.src = A.level e2.src)

/-- Every `pi`-oblivious ABP is `pi`-ordered. -/
theorem OrderedABP.IsPiOblivious.isPiOrdered {F : Type*} {n : Nat} {A : OrderedABP F n}
    {pi : Equiv.Perm (Fin n)} (h : A.IsPiOblivious pi) : A.IsPiOrdered pi := by
  intro e1 e2 he1 he2 i j hi hj hpath
  have hstep : A.level e1.src + 1 = A.level e1.dst := A.edge_layered e1 he1
  have hle : A.level e1.dst <= A.level e2.src := hpath.level_le
  have hlt : A.level e1.src < A.level e2.src := by omega
  by_cases hcmp : (pi i).val < (pi j).val
  . exact hcmp
  . by_cases heq : (pi i).val = (pi j).val
    . have hij : i = j := pi.injective (Fin.ext heq)
      have hl := (h e1 e2 he1 he2 i j hi hj).2 hij
      omega
    . have hgt : (pi j).val < (pi i).val := by omega
      have hl := (h e2 e1 he2 he1 j i hj hi).1 hgt
      omega

/-- Helper: mapping a list by a function that is identically zero on all elements sums to `0`. -/
theorem list_sum_map_eq_zero {alpha beta : Type*} [AddCommMonoid beta]
    (l : List alpha) (f : alpha -> beta) (hf : forall x, Membership.mem l x -> f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, hf a (List.mem_cons_self ..), zero_add]
      exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx))

/-- Helper: `(l.map f).sum * c = (l.map (fun x => f x * c)).sum`. -/
theorem list_sum_map_mul {alpha R : Type*} [Semiring R]
    (l : List alpha) (f : alpha -> R) (c : R) :
    (l.map f).sum * c = (l.map (fun x => f x * c)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

/-- Helper: `c * (l.map f).sum = (l.map (fun x => c * f x)).sum`. -/
theorem mul_list_sum_map {alpha R : Type*} [Semiring R]
    (c : R) (l : List alpha) (f : alpha -> R) :
    c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- Helper: swapping a `Finset.sum` and a `List.sum` over mapped terms. -/
theorem finset_sum_list_sum_map {alpha iota R : Type*} [AddCommMonoid R]
    (s : Finset iota) (l : List alpha) (f : iota -> alpha -> R) :
    Finset.sum s (fun i => (l.map (fun x => f i x)).sum) =
      (l.map (fun x => Finset.sum s (fun i => f i x))).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- Helper: adding two mapped list sums equals the mapped sum of pointwise sums. -/
theorem list_sum_map_add {alpha R : Type*} [AddCommMonoid R]
    (l : List alpha) (f g : alpha -> R) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel_nf

/-- Helper: pointwise congruence for `(l.map f).sum`. -/
theorem list_sum_map_congr {alpha R : Type*} [AddCommMonoid R]
    (l : List alpha) (f g : alpha -> R)
    (h : forall x, Membership.mem l x -> f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Helper: swapping two nested mapped list sums. -/
theorem list_sum_map_swap {alpha beta R : Type*} [AddCommMonoid R]
    (l1 : List alpha) (l2 : List beta) (f : alpha -> beta -> R) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
      (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      symm
      exact list_sum_map_eq_zero l2 _ (fun _ _ => rfl)
  | cons a tl1 ih =>
      simp only [List.map_cons, List.sum_cons, ih, <- list_sum_map_add]

/-- Helper: mapping and summing after `List.filterMap`. -/
theorem list_sum_map_filterMap {alpha beta R : Type*} [AddCommMonoid R]
    (l : List alpha) (g : alpha -> Option beta) (f : beta -> R) :
    ((l.filterMap g).map f).sum =
      (l.map (fun a => match g a with | some b => f b | none => 0)).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases g a with
      | none => simp [ih]
      | some b => simp [ih]

/-- Helper: `((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum`. -/
theorem list_sum_map_flatMap {alpha beta R : Type*} [AddCommMonoid R]
    (l : List alpha) (g : alpha -> List beta) (f : beta -> R) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Helper: `((List.finRange m).map f).sum = Finset.sum Finset.univ f`. -/
theorem list_sum_map_finRange {R : Type*} [AddCommMonoid R] (m : Nat) (f : Fin m -> R) :
    ((List.finRange m).map f).sum = Finset.sum Finset.univ f :=
  (Fin.sum_univ_def f).symm

/-- Unified edge-filtered `t`-step path sum in `A` using only edges satisfying `p`. -/
noncomputable def OrderedABP.evalStepsFilt {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (p : ABPEdge F n A.numVerts -> Bool) :
    Nat -> Fin A.numVerts -> Fin A.numVerts -> MvPolynomial (Fin n) F
  | 0, u, v => if u = v then 1 else 0
  | t + 1, u, v =>
      (A.edges.map (fun e =>
        if e.src = u then
          if p e then e.label.toPoly * A.evalStepsFilt p t e.dst v else 0
        else 0)).sum

/-- Total edge-filtered path sum from `u` to `v`. -/
noncomputable def OrderedABP.evalSubFilt {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (p : ABPEdge F n A.numVerts -> Bool)
    (u v : Fin A.numVerts) : MvPolynomial (Fin n) F :=
  if A.level u <= A.level v then A.evalStepsFilt p (A.level v - A.level u) u v else 0

/-- Sum of polynomial weights of all `t`-step paths in `A` from `u` to `v`. -/
noncomputable def OrderedABP.evalSteps {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) :
    Nat -> Fin A.numVerts -> Fin A.numVerts -> MvPolynomial (Fin n) F :=
  A.evalStepsFilt (fun _ => true)

/-- Polynomial computed by the subprogram of `A` from vertex `u` to vertex `v`. -/
noncomputable def OrderedABP.evalSub {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (u v : Fin A.numVerts) : MvPolynomial (Fin n) F :=
  A.evalSubFilt (fun _ => true) u v

/-- Polynomial computed by the entire ABP `A` (from `A.src` to `A.sink`). -/
noncomputable def OrderedABP.evalPoly {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) : MvPolynomial (Fin n) F :=
  A.evalSteps A.depth A.src A.sink

/-- `evalPoly` agrees with `evalSub A.src A.sink`. -/
theorem OrderedABP.evalPoly_eq_evalSub {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) : A.evalPoly = A.evalSub A.src A.sink := by
  simp only [OrderedABP.evalPoly, OrderedABP.evalSub, OrderedABP.evalSubFilt,
    OrderedABP.evalSteps, A.level_src, A.level_sink, Nat.zero_le, Nat.sub_zero, ite_true]

/-- Because `A` is strictly layered, `evalStepsFilt p t u v = 0` unless `level u + t = level v`. -/
theorem OrderedABP.evalStepsFilt_eq_zero_of_level_ne {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (p : ABPEdge F n A.numVerts -> Bool) (t : Nat) :
    forall u v : Fin A.numVerts, Ne (A.level u + t) (A.level v) ->
      A.evalStepsFilt p t u v = 0 := by
  induction t with
  | zero =>
      intro u v hne
      simp only [OrderedABP.evalStepsFilt]
      by_cases huv : u = v
      . subst huv; exact False.elim (hne (Nat.add_zero _))
      . simp [huv]
  | succ t ih =>
      intro u v hne
      simp only [OrderedABP.evalStepsFilt]
      apply list_sum_map_eq_zero
      intro e he
      by_cases hsrc : e.src = u
      . have hlay := A.edge_layered e he
        have hne' : Ne (A.level e.dst + t) (A.level v) := by rw [<- hlay, hsrc]; omega
        cases p e
        . simp [hsrc]
        . simp [hsrc, ih e.dst v hne']
      . simp [hsrc]

/-- Chapman-Kolmogorov composition law for `evalStepsFilt`. -/
theorem OrderedABP.evalStepsFilt_add {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (p : ABPEdge F n A.numVerts -> Bool) (t1 t2 : Nat) :
    forall u w : Fin A.numVerts,
      A.evalStepsFilt p (t1 + t2) u w =
        Finset.sum Finset.univ (fun v : Fin A.numVerts =>
          A.evalStepsFilt p t1 u v * A.evalStepsFilt p t2 v w) := by
  induction t1 with
  | zero =>
      intro u w
      simp only [Nat.zero_add, OrderedABP.evalStepsFilt]
      rw [Finset.sum_eq_single u]
      . simp
      . intro v _ hvu
        have huv : Ne u v := fun h => hvu h.symm
        simp [huv]
      . intro hnot; exact False.elim (hnot (Finset.mem_univ u))
  | succ t1 ih =>
      intro u w
      have hsucc : t1 + 1 + t2 = (t1 + t2) + 1 := by omega
      rw [hsucc]
      simp only [OrderedABP.evalStepsFilt]
      trans (A.edges.map (fun e =>
        Finset.sum Finset.univ (fun v : Fin A.numVerts =>
          (if e.src = u then
            if p e then e.label.toPoly * A.evalStepsFilt p t1 e.dst v else 0
          else 0) * A.evalStepsFilt p t2 v w))).sum
      . apply list_sum_map_congr
        intro e _
        by_cases hsrc : e.src = u
        . cases p e
          . simp [hsrc]
          . simp only [hsrc, ite_true, ih e.dst w, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v _
            ring
        . simp [hsrc]
      . rw [<- finset_sum_list_sum_map]
        apply Finset.sum_congr rfl
        intro v _
        rw [list_sum_map_mul]

/-- One-step incoming evaluation recurrence for `evalSteps (t + 1) u v`. -/
theorem OrderedABP.evalSteps_succ_right {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (t : Nat) (u v : Fin A.numVerts) :
    A.evalSteps (t + 1) u v =
      (A.edges.map (fun e =>
        if e.dst = v then A.evalSteps t u e.src * e.label.toPoly else 0)).sum := by
  rw [OrderedABP.evalSteps, A.evalStepsFilt_add (fun _ => true) t 1 u v]
  trans Finset.sum Finset.univ (fun w : Fin A.numVerts =>
      (A.edges.map (fun e =>
        if e.src = w then
          if e.dst = v then A.evalSteps t u w * e.label.toPoly else 0
        else 0)).sum)
  . apply Finset.sum_congr rfl
    intro w _
    have h1 : A.evalStepsFilt (fun _ => true) 1 w v =
        (A.edges.map (fun e =>
          if e.src = w then if e.dst = v then e.label.toPoly else 0 else 0)).sum := by
      simp only [OrderedABP.evalStepsFilt]
      apply list_sum_map_congr
      intro e _
      by_cases hsrc : e.src = w
      . by_cases hdst : e.dst = v
        . simp [hsrc, hdst]
        . simp [hsrc, hdst]
      . simp [hsrc]
    rw [h1, mul_list_sum_map]
    apply list_sum_map_congr
    intro e _
    by_cases hsrc : e.src = w
    . by_cases hdst : e.dst = v
      . simp [hsrc, hdst, OrderedABP.evalSteps]
      . simp [hsrc, hdst]
    . simp [hsrc]
  . rw [finset_sum_list_sum_map]
    apply list_sum_map_congr
    intro e _
    rw [Finset.sum_eq_single e.src]
    . by_cases hdst : e.dst = v
      . simp [hdst, OrderedABP.evalSteps]
      . simp [hdst]
    . intro w _ hw
      have hne : Ne e.src w := fun h => hw h.symm
      simp [hne]
    . intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Unified first-transition edge decomposition: for any two edge predicates `p, q` with
`q e -> p e`, every `p`-path of length `t` either uses only `q`-edges or splits uniquely at its
first edge in `diff e := p e && !q e`. -/
theorem OrderedABP.evalStepsFilt_first_split {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (p q : ABPEdge F n A.numVerts -> Bool)
    (hqp : forall e, q e = true -> p e = true) (t : Nat) :
    forall u v : Fin A.numVerts,
      A.evalStepsFilt p t u v =
        A.evalStepsFilt q t u v +
        (A.edges.map (fun e =>
          if (p e && !(q e)) then
            Finset.sum (Finset.range t) (fun t1 =>
              A.evalStepsFilt q t1 u e.src * e.label.toPoly *
              A.evalStepsFilt p (t - 1 - t1) e.dst v)
          else 0)).sum := by
  let d := fun e => p e && !(q e)
  induction t with
  | zero =>
      intro u v
      simp only [OrderedABP.evalStepsFilt, Finset.range_zero, Finset.sum_empty]
      have hz : (A.edges.map (fun e => if d e then (0 : MvPolynomial (Fin n) F) else 0)).sum = 0 :=
        list_sum_map_eq_zero _ _ (fun e _ => by cases d e <;> rfl)
      rw [hz, add_zero]
  | succ t ih =>
      intro u v
      have hterm : forall e : ABPEdge F n A.numVerts,
          (if e.src = u then if p e then e.label.toPoly * A.evalStepsFilt p t e.dst v else 0
            else 0) =
          (if e.src = u then if q e then e.label.toPoly * A.evalStepsFilt q t e.dst v else 0
            else 0) +
          (if e.src = u then
            if q e then
              e.label.toPoly * (A.edges.map (fun e2 =>
                if d e2 then
                  Finset.sum (Finset.range t) (fun t1 =>
                    A.evalStepsFilt q t1 e.dst e2.src * e2.label.toPoly *
                    A.evalStepsFilt p (t - 1 - t1) e2.dst v)
                else 0)).sum
            else 0
          else 0) +
          (if e.src = u then
            if d e then e.label.toPoly * A.evalStepsFilt p t e.dst v else 0
          else 0) := by
        intro e
        by_cases hsrc : e.src = u
        . cases hqe : q e
          . cases hpe : p e
            . simp [hsrc, d, hqe, hpe]
            . simp [hsrc, d, hqe, hpe]
          . have hpe := hqp e hqe
            simp [hsrc, d, hqe, hpe, ih e.dst v, mul_add]
        . simp [hsrc]
      calc A.evalStepsFilt p (t + 1) u v
          = A.evalStepsFilt q (t + 1) u v +
            ((A.edges.map (fun e =>
              if e.src = u then
                if q e then
                  e.label.toPoly * (A.edges.map (fun e2 =>
                    if d e2 then
                      Finset.sum (Finset.range t) (fun t1 =>
                        A.evalStepsFilt q t1 e.dst e2.src * e2.label.toPoly *
                        A.evalStepsFilt p (t - 1 - t1) e2.dst v)
                    else 0)).sum
                else 0
              else 0)).sum +
            (A.edges.map (fun e =>
              if e.src = u then
                if d e then e.label.toPoly * A.evalStepsFilt p t e.dst v else 0
              else 0)).sum) := by
            simp only [OrderedABP.evalStepsFilt]
            rw [list_sum_map_congr A.edges _ _ (fun e _ => hterm e),
              list_sum_map_add, list_sum_map_add, add_assoc]
        _ = A.evalStepsFilt q (t + 1) u v +
            (A.edges.map (fun e2 =>
              if d e2 then
                Finset.sum (Finset.range (t + 1)) (fun t1 =>
                  A.evalStepsFilt q t1 u e2.src * e2.label.toPoly *
                  A.evalStepsFilt p (t + 1 - 1 - t1) e2.dst v)
              else 0)).sum := by
            congr 1
            have hswap : (A.edges.map (fun e =>
                if e.src = u then
                  if q e then
                    e.label.toPoly * (A.edges.map (fun e2 =>
                      if d e2 then
                        Finset.sum (Finset.range t) (fun t1 =>
                          A.evalStepsFilt q t1 e.dst e2.src * e2.label.toPoly *
                          A.evalStepsFilt p (t - 1 - t1) e2.dst v)
                      else 0)).sum
                  else 0
                else 0)).sum =
              (A.edges.map (fun e2 =>
                if d e2 then
                  Finset.sum (Finset.range t) (fun t1 =>
                    A.evalStepsFilt q (t1 + 1) u e2.src * e2.label.toPoly *
                    A.evalStepsFilt p (t - 1 - t1) e2.dst v)
                else 0)).sum := by
              trans (A.edges.map (fun e => (A.edges.map (fun e2 =>
                  if e.src = u then if q e then if d e2 then
                    e.label.toPoly * Finset.sum (Finset.range t) (fun t1 =>
                      A.evalStepsFilt q t1 e.dst e2.src * e2.label.toPoly *
                      A.evalStepsFilt p (t - 1 - t1) e2.dst v)
                  else 0 else 0 else 0)).sum)).sum
              . apply list_sum_map_congr
                intro e _
                by_cases hsrc : e.src = u
                . cases hqe : q e
                  . simp only [hsrc, Bool.false_eq_true, ite_true, ite_false]
                    symm; exact list_sum_map_eq_zero _ _ (fun _ _ => rfl)
                  . simp only [hsrc, ite_true, mul_list_sum_map]
                    apply list_sum_map_congr
                    intro e2 _
                    cases d e2 <;> simp
                . simp only [hsrc, ite_false]
                  symm; exact list_sum_map_eq_zero _ _ (fun _ _ => rfl)
              . rw [list_sum_map_swap]
                apply list_sum_map_congr
                intro e2 _
                cases hde2 : d e2
                . simp only [Bool.false_eq_true, ite_false]
                  exact list_sum_map_eq_zero _ _ (fun e _ => by
                    by_cases hsrc : e.src = u
                    . cases q e <;> simp [hsrc]
                    . simp [hsrc])
                . simp only [ite_true]
                  trans (A.edges.map (fun e =>
                      Finset.sum (Finset.range t) (fun t1 =>
                        (if e.src = u then
                          if q e then e.label.toPoly * A.evalStepsFilt q t1 e.dst e2.src else 0
                        else 0) *
                        e2.label.toPoly * A.evalStepsFilt p (t - 1 - t1) e2.dst v))).sum
                  . apply list_sum_map_congr
                    intro e _
                    by_cases hsrc : e.src = u
                    . cases hqe : q e
                      . simp [hsrc]
                      . simp only [hsrc, ite_true, Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro t1 _; ring
                    . simp [hsrc]
                  . rw [<- finset_sum_list_sum_map]
                    apply Finset.sum_congr rfl
                    intro t1 _
                    rw [<- list_sum_map_mul, <- list_sum_map_mul]
                    rfl
            rw [hswap, <- list_sum_map_add]
            apply list_sum_map_congr
            intro e2 _
            cases hde2 : d e2
            . by_cases hsrc : e2.src = u <;> simp [hsrc]
            . simp only [ite_true]
              rw [Finset.sum_range_succ']
              have hsub : forall t1 : Nat, t + 1 - 1 - (t1 + 1) = t - 1 - t1 := fun t1 => by omega
              have hcongr : Finset.sum (Finset.range t) (fun t1 =>
                  A.evalStepsFilt q (t1 + 1) u e2.src * e2.label.toPoly *
                  A.evalStepsFilt p (t + 1 - 1 - (t1 + 1)) e2.dst v) =
                Finset.sum (Finset.range t) (fun t1 =>
                  A.evalStepsFilt q (t1 + 1) u e2.src * e2.label.toPoly *
                  A.evalStepsFilt p (t - 1 - t1) e2.dst v) :=
                Finset.sum_congr rfl (fun t1 _ => by rw [hsub t1])
              rw [hcongr]
              have h0step : A.evalStepsFilt q 0 u e2.src * e2.label.toPoly *
                  A.evalStepsFilt p (t + 1 - 1 - 0) e2.dst v =
                  if e2.src = u then e2.label.toPoly * A.evalStepsFilt p t e2.dst v else 0 := by
                simp only [OrderedABP.evalStepsFilt, Nat.add_sub_cancel, Nat.sub_zero]
                by_cases hsrc : e2.src = u
                . subst hsrc; simp
                . have hu : Ne u e2.src := fun h => hsrc h.symm; simp [hsrc, hu]
              rw [h0step]

/-- Unified last-transition edge decomposition: for `q e -> p e`, every `p`-path of length `t`
either uses only `q`-edges or splits uniquely at its last edge in `diff e := p e && !q e`. -/
theorem OrderedABP.evalStepsFilt_last_split {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (p q : ABPEdge F n A.numVerts -> Bool)
    (hqp : forall e, q e = true -> p e = true) (t : Nat) :
    forall u v : Fin A.numVerts,
      A.evalStepsFilt p t u v =
        A.evalStepsFilt q t u v +
        (A.edges.map (fun e =>
          if (p e && !(q e)) then
            Finset.sum (Finset.range t) (fun t1 =>
              A.evalStepsFilt p t1 u e.src * e.label.toPoly *
              A.evalStepsFilt q (t - 1 - t1) e.dst v)
          else 0)).sum := by
  let d := fun e => p e && !(q e)
  induction t with
  | zero =>
      intro u v
      simp only [OrderedABP.evalStepsFilt, Finset.range_zero, Finset.sum_empty]
      have hz : (A.edges.map (fun e => if d e then (0 : MvPolynomial (Fin n) F) else 0)).sum = 0 :=
        list_sum_map_eq_zero _ _ (fun e _ => by cases d e <;> rfl)
      rw [hz, add_zero]
  | succ t ih =>
      intro u v
      have hterm : forall e : ABPEdge F n A.numVerts,
          (if e.src = u then if p e then e.label.toPoly * A.evalStepsFilt p t e.dst v else 0
            else 0) =
          (if e.src = u then if q e then e.label.toPoly * A.evalStepsFilt q t e.dst v else 0
            else 0) +
          (if e.src = u then
            if p e then
              e.label.toPoly * (A.edges.map (fun e2 =>
                if d e2 then
                  Finset.sum (Finset.range t) (fun t1 =>
                    A.evalStepsFilt p t1 e.dst e2.src * e2.label.toPoly *
                    A.evalStepsFilt q (t - 1 - t1) e2.dst v)
                else 0)).sum
            else 0
          else 0) +
          (if e.src = u then
            if d e then e.label.toPoly * A.evalStepsFilt q t e.dst v else 0
          else 0) := by
        intro e
        by_cases hsrc : e.src = u
        . cases hqe : q e
          . cases hpe : p e
            . simp [hsrc, d, hqe, hpe]
            . simp [hsrc, d, hqe, hpe, ih e.dst v, mul_add, add_comm]
          . have hpe := hqp e hqe
            simp [hsrc, d, hqe, hpe, ih e.dst v, mul_add]
        . simp [hsrc]
      calc A.evalStepsFilt p (t + 1) u v
          = A.evalStepsFilt q (t + 1) u v +
            ((A.edges.map (fun e =>
              if e.src = u then
                if p e then
                  e.label.toPoly * (A.edges.map (fun e2 =>
                    if d e2 then
                      Finset.sum (Finset.range t) (fun t1 =>
                        A.evalStepsFilt p t1 e.dst e2.src * e2.label.toPoly *
                        A.evalStepsFilt q (t - 1 - t1) e2.dst v)
                    else 0)).sum
                else 0
              else 0)).sum +
            (A.edges.map (fun e =>
              if e.src = u then
                if d e then e.label.toPoly * A.evalStepsFilt q t e.dst v else 0
              else 0)).sum) := by
            simp only [OrderedABP.evalStepsFilt]
            rw [list_sum_map_congr A.edges _ _ (fun e _ => hterm e),
              list_sum_map_add, list_sum_map_add, add_assoc]
        _ = A.evalStepsFilt q (t + 1) u v +
            (A.edges.map (fun e2 =>
              if d e2 then
                Finset.sum (Finset.range (t + 1)) (fun t1 =>
                  A.evalStepsFilt p t1 u e2.src * e2.label.toPoly *
                  A.evalStepsFilt q (t + 1 - 1 - t1) e2.dst v)
              else 0)).sum := by
            congr 1
            have hswap : (A.edges.map (fun e =>
                if e.src = u then
                  if p e then
                    e.label.toPoly * (A.edges.map (fun e2 =>
                      if d e2 then
                        Finset.sum (Finset.range t) (fun t1 =>
                          A.evalStepsFilt p t1 e.dst e2.src * e2.label.toPoly *
                          A.evalStepsFilt q (t - 1 - t1) e2.dst v)
                      else 0)).sum
                  else 0
                else 0)).sum =
              (A.edges.map (fun e2 =>
                if d e2 then
                  Finset.sum (Finset.range t) (fun t1 =>
                    A.evalStepsFilt p (t1 + 1) u e2.src * e2.label.toPoly *
                    A.evalStepsFilt q (t - 1 - t1) e2.dst v)
                else 0)).sum := by
              trans (A.edges.map (fun e => (A.edges.map (fun e2 =>
                  if e.src = u then if p e then if d e2 then
                    e.label.toPoly * Finset.sum (Finset.range t) (fun t1 =>
                      A.evalStepsFilt p t1 e.dst e2.src * e2.label.toPoly *
                      A.evalStepsFilt q (t - 1 - t1) e2.dst v)
                  else 0 else 0 else 0)).sum)).sum
              . apply list_sum_map_congr
                intro e _
                by_cases hsrc : e.src = u
                . cases hpe : p e
                  . simp only [hsrc, Bool.false_eq_true, ite_true, ite_false]
                    symm; exact list_sum_map_eq_zero _ _ (fun _ _ => rfl)
                  . simp only [hsrc, ite_true, mul_list_sum_map]
                    apply list_sum_map_congr
                    intro e2 _
                    cases d e2 <;> simp
                . simp only [hsrc, ite_false]
                  symm; exact list_sum_map_eq_zero _ _ (fun _ _ => rfl)
              . rw [list_sum_map_swap]
                apply list_sum_map_congr
                intro e2 _
                cases hde2 : d e2
                . simp only [Bool.false_eq_true, ite_false]
                  exact list_sum_map_eq_zero _ _ (fun e _ => by
                    by_cases hsrc : e.src = u
                    . cases p e <;> simp [hsrc]
                    . simp [hsrc])
                . simp only [ite_true]
                  trans (A.edges.map (fun e =>
                      Finset.sum (Finset.range t) (fun t1 =>
                        (if e.src = u then
                          if p e then e.label.toPoly * A.evalStepsFilt p t1 e.dst e2.src else 0
                        else 0) *
                        e2.label.toPoly * A.evalStepsFilt q (t - 1 - t1) e2.dst v))).sum
                  . apply list_sum_map_congr
                    intro e _
                    by_cases hsrc : e.src = u
                    . cases hpe : p e
                      . simp [hsrc]
                      . simp only [hsrc, ite_true, Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro t1 _; ring
                    . simp [hsrc]
                  . rw [<- finset_sum_list_sum_map]
                    apply Finset.sum_congr rfl
                    intro t1 _
                    rw [<- list_sum_map_mul, <- list_sum_map_mul]
                    rfl
            rw [hswap, <- list_sum_map_add]
            apply list_sum_map_congr
            intro e2 _
            cases hde2 : d e2
            . by_cases hsrc : e2.src = u <;> simp [hsrc]
            . simp only [ite_true]
              rw [Finset.sum_range_succ']
              have hsub : forall t1 : Nat, t + 1 - 1 - (t1 + 1) = t - 1 - t1 := fun t1 => by omega
              have hcongr : Finset.sum (Finset.range t) (fun t1 =>
                  A.evalStepsFilt p (t1 + 1) u e2.src * e2.label.toPoly *
                  A.evalStepsFilt q (t + 1 - 1 - (t1 + 1)) e2.dst v) =
                Finset.sum (Finset.range t) (fun t1 =>
                  A.evalStepsFilt p (t1 + 1) u e2.src * e2.label.toPoly *
                  A.evalStepsFilt q (t - 1 - t1) e2.dst v) :=
                Finset.sum_congr rfl (fun t1 _ => by rw [hsub t1])
              rw [hcongr]
              have h0step : A.evalStepsFilt p 0 u e2.src * e2.label.toPoly *
                  A.evalStepsFilt q (t + 1 - 1 - 0) e2.dst v =
                  if e2.src = u then e2.label.toPoly * A.evalStepsFilt q t e2.dst v else 0 := by
                simp only [OrderedABP.evalStepsFilt, Nat.add_sub_cancel, Nat.sub_zero]
                by_cases hsrc : e2.src = u
                . subst hsrc; simp
                . have hu : Ne u e2.src := fun h => hsrc h.symm; simp [hsrc, hu]
              rw [h0step]

/-- Collapsed single-sum version of `evalStepsFilt_first_split` from `A.src` to any vertex `v`. -/
theorem OrderedABP.evalSubFilt_first_split {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (p q : ABPEdge F n A.numVerts -> Bool)
    (hqp : forall e, q e = true -> p e = true) (v : Fin A.numVerts) :
    A.evalSubFilt p A.src v =
      A.evalSubFilt q A.src v +
      (A.edges.map (fun e =>
        if (p e && !(q e)) then
          A.evalSubFilt q A.src e.src * e.label.toPoly * A.evalSubFilt p e.dst v
        else 0)).sum := by
  simp only [OrderedABP.evalSubFilt, A.level_src, Nat.zero_le, ite_true, Nat.sub_zero]
  rw [A.evalStepsFilt_first_split p q hqp (A.level v) A.src v]
  congr 1
  apply list_sum_map_congr
  intro e he
  have hlay := A.edge_layered e he
  cases hd : (p e && !(q e))
  . simp
  . simp only [ite_true]
    by_cases hdst_le : A.level e.dst <= A.level v
    . have hsrc_lt : A.level e.src < A.level v := by omega
      rw [Finset.sum_eq_single (A.level e.src)]
      . have hsub : A.level v - 1 - A.level e.src = A.level v - A.level e.dst := by omega
        simp [hdst_le, hsub]
      . intro t1 _ hne
        have hz := A.evalStepsFilt_eq_zero_of_level_ne q t1 A.src e.src
          (by rw [A.level_src, Nat.zero_add]; exact hne)
        simp [hz]
      . intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hsrc_lt))
    . simp only [hdst_le, ite_false, mul_zero]
      apply Finset.sum_eq_zero
      intro t1 ht1
      have ht1_lt : t1 < A.level v := Finset.mem_range.mp ht1
      have hne : Ne (A.level A.src + t1) (A.level e.src) := by rw [A.level_src]; omega
      rw [A.evalStepsFilt_eq_zero_of_level_ne q t1 A.src e.src hne]
      simp

/-- Collapsed single-sum version of `evalStepsFilt_last_split` from `A.src` to any vertex `v`. -/
theorem OrderedABP.evalSubFilt_last_split {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (p q : ABPEdge F n A.numVerts -> Bool)
    (hqp : forall e, q e = true -> p e = true) (v : Fin A.numVerts) :
    A.evalSubFilt p A.src v =
      A.evalSubFilt q A.src v +
      (A.edges.map (fun e =>
        if (p e && !(q e)) then
          A.evalSubFilt p A.src e.src * e.label.toPoly * A.evalSubFilt q e.dst v
        else 0)).sum := by
  simp only [OrderedABP.evalSubFilt, A.level_src, Nat.zero_le, ite_true, Nat.sub_zero]
  rw [A.evalStepsFilt_last_split p q hqp (A.level v) A.src v]
  congr 1
  apply list_sum_map_congr
  intro e he
  have hlay := A.edge_layered e he
  cases hd : (p e && !(q e))
  . simp
  . simp only [ite_true]
    by_cases hdst_le : A.level e.dst <= A.level v
    . have hsrc_lt : A.level e.src < A.level v := by omega
      rw [Finset.sum_eq_single (A.level e.src)]
      . have hsub : A.level v - 1 - A.level e.src = A.level v - A.level e.dst := by omega
        simp [hdst_le, hsub]
      . intro t1 _ hne
        have hz := A.evalStepsFilt_eq_zero_of_level_ne p t1 A.src e.src
          (by rw [A.level_src, Nat.zero_add]; exact hne)
        simp [hz]
      . intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hsrc_lt))
    . simp only [hdst_le, ite_false, mul_zero]
      apply Finset.sum_eq_zero
      intro t1 ht1
      have ht1_lt : t1 < A.level v := Finset.mem_range.mp ht1
      have hne : Ne (A.level A.src + t1) (A.level e.src) := by rw [A.level_src]; omega
      rw [A.evalStepsFilt_eq_zero_of_level_ne p t1 A.src e.src hne]
      simp

/-- Level-cut factorization: for any cut level `ell <= A.depth`, `A.evalPoly` splits across
vertices at level `ell`. -/
theorem OrderedABP.evalPoly_level_split {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (ell : Nat) (hell : ell <= A.depth) :
    A.evalPoly =
      Finset.sum (Finset.univ.filter (fun v : Fin A.numVerts => A.level v = ell))
        (fun v => A.evalSub A.src v * A.evalSub v A.sink) := by
  have hd : A.depth = ell + (A.depth - ell) := by omega
  rw [OrderedABP.evalPoly, OrderedABP.evalSteps, hd, A.evalStepsFilt_add]
  symm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : A.level v = ell
  . have h1 : A.evalSub A.src v = A.evalStepsFilt (fun _ => true) ell A.src v := by
      simp [OrderedABP.evalSub, OrderedABP.evalSubFilt, A.level_src, hv]
    have h2 : A.evalSub v A.sink = A.evalStepsFilt (fun _ => true) (A.depth - ell) v A.sink := by
      simp [OrderedABP.evalSub, OrderedABP.evalSubFilt, A.level_sink, hv, hell]
    simp [hv, h1, h2]
  . have hzero : A.evalStepsFilt (fun _ => true) ell A.src v = 0 := by
      apply A.evalStepsFilt_eq_zero_of_level_ne
      rw [A.level_src, Nat.zero_add]
      exact fun heq => hv heq.symm
    simp [hv, hzero]

/-- Edge-layer split: for any layer `ell < A.depth`, `A.evalPoly` equals the sum over edges
leaving level `ell` of `evalSub src e.src * e.label.toPoly * evalSub e.dst sink`. -/
theorem OrderedABP.evalPoly_edge_split {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (ell : Nat) (hell : ell < A.depth) :
    A.evalPoly =
      (A.edges.map (fun e =>
        if A.level e.src = ell then
          A.evalSub A.src e.src * e.label.toPoly * A.evalSub e.dst A.sink
        else 0)).sum := by
  have hd : A.depth = ell + (1 + (A.depth - (ell + 1))) := by omega
  rw [OrderedABP.evalPoly, OrderedABP.evalSteps, hd, A.evalStepsFilt_add]
  trans Finset.sum Finset.univ (fun u : Fin A.numVerts =>
      (A.edges.map (fun e =>
        if e.src = u then
          A.evalStepsFilt (fun _ => true) ell A.src u *
            (e.label.toPoly * A.evalStepsFilt (fun _ => true) (A.depth - (ell + 1)) e.dst A.sink)
        else 0)).sum)
  . apply Finset.sum_congr rfl
    intro u _
    have h1 : 1 + (A.depth - (ell + 1)) = (A.depth - (ell + 1)) + 1 := by omega
    rw [h1]
    simp only [OrderedABP.evalStepsFilt, ite_true, mul_list_sum_map]
    apply list_sum_map_congr
    intro e _
    by_cases hsrc : e.src = u <;> simp [hsrc]
  . rw [finset_sum_list_sum_map]
    apply list_sum_map_congr
    intro e he
    rw [Finset.sum_eq_single e.src]
    . have hlay := A.edge_layered e he
      by_cases hl : A.level e.src = ell
      . have h1 : A.evalSub A.src e.src = A.evalStepsFilt (fun _ => true) ell A.src e.src := by
          simp [OrderedABP.evalSub, OrderedABP.evalSubFilt, A.level_src, hl]
        have hdst_le : A.level e.dst <= A.depth := A.level_le e.dst
        have hdst_eq : A.level e.dst = ell + 1 := by rw [<- hlay, hl]
        have h2 : A.evalSub e.dst A.sink =
            A.evalStepsFilt (fun _ => true) (A.depth - (ell + 1)) e.dst A.sink := by
          simp [OrderedABP.evalSub, OrderedABP.evalSubFilt, A.level_sink, hdst_eq, hell]
        simp [hl, h1, h2, mul_assoc]
      . have hz := A.evalStepsFilt_eq_zero_of_level_ne (fun _ => true) ell A.src e.src
          (by rw [A.level_src, Nat.zero_add]; exact fun h => hl h.symm)
        simp [hl, hz]
    . intro u _ hu
      have hne : Ne e.src u := fun h => hu h.symm
      simp [hne]
    . intro hnot; exact False.elim (hnot (Finset.mem_univ e.src))

/-- Predicate asserting that every monomial of `p : MvPolynomial (Fin n) F` uses only variables
satisfying `P : Fin n -> Prop`. -/
def DependsOnlyOn {F : Type*} [CommSemiring F] {n : Nat} (P : Fin n -> Prop)
    (p : MvPolynomial (Fin n) F) : Prop :=
  forall d : Finsupp (Fin n) Nat,
    Ne (p.coeff d) 0 -> forall v : Fin n, Ne (d v) 0 -> P v

/-- `0` depends only on any variable predicate `P`. -/
theorem dependsOnlyOn_zero {F : Type*} [CommSemiring F] {n : Nat} (P : Fin n -> Prop) :
    DependsOnlyOn P (0 : MvPolynomial (Fin n) F) := by
  intro d hd
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hd
  exact False.elim (hd rfl)

/-- Every constant polynomial `C c` depends only on any variable predicate `P`. -/
theorem dependsOnlyOn_C {F : Type*} [CommSemiring F] {n : Nat} (P : Fin n -> Prop) (c : F) :
    DependsOnlyOn P (MvPolynomial.C c : MvPolynomial (Fin n) F) := by
  intro d hd v hv
  rw [MvPolynomial.coeff_C] at hd
  by_cases h0 : d = 0
  . subst h0; exact False.elim (hv rfl)
  . have h0' : Ne (0 : Finsupp (Fin n) Nat) d := fun h => h0 h.symm
    exact False.elim (hd (by simp [h0']))

/-- `1` depends only on any variable predicate `P`. -/
theorem dependsOnlyOn_one {F : Type*} [CommSemiring F] {n : Nat} (P : Fin n -> Prop) :
    DependsOnlyOn P (1 : MvPolynomial (Fin n) F) := by
  rw [<- map_one MvPolynomial.C]
  exact dependsOnlyOn_C P 1

/-- `X v` depends only on `P` whenever `P v` holds. -/
theorem dependsOnlyOn_X {F : Type*} [CommSemiring F] {n : Nat} {P : Fin n -> Prop}
    {v : Fin n} (hv : P v) : DependsOnlyOn P (MvPolynomial.X v : MvPolynomial (Fin n) F) := by
  intro d hd w hw
  rw [MvPolynomial.coeff_X] at hd
  by_cases hdeq : Finsupp.single v 1 = d
  . rw [<- hdeq, Finsupp.single_apply] at hw
    by_cases hvw : v = w
    . subst hvw; exact hv
    . exact False.elim (hw (by simp [hvw]))
  . exact False.elim (hd (by simp [hdeq]))

/-- `DependsOnlyOn P` is closed under addition. -/
theorem dependsOnlyOn_add {F : Type*} [CommSemiring F] {n : Nat} {P : Fin n -> Prop}
    {p q : MvPolynomial (Fin n) F} (hp : DependsOnlyOn P p) (hq : DependsOnlyOn P q) :
    DependsOnlyOn P (p + q) := by
  intro d hd v hv
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
  by_cases hpc : p.coeff d = 0
  . have hqc : Ne (q.coeff d) 0 := fun hq0 => hd (by simp [hpc, hq0])
    exact hq d hqc v hv
  . exact hp d hpc v hv

/-- `DependsOnlyOn P` is closed under multiplication. -/
theorem dependsOnlyOn_mul {F : Type*} [CommSemiring F] {n : Nat} {P : Fin n -> Prop}
    {p q : MvPolynomial (Fin n) F} (hp : DependsOnlyOn P p) (hq : DependsOnlyOn P q) :
    DependsOnlyOn P (p * q) := by
  intro d hd v hv
  rw [MvPolynomial.coeff_mul] at hd
  have hex : exists x : Prod (Finsupp (Fin n) Nat) (Finsupp (Fin n) Nat),
      Membership.mem (Finset.antidiagonal d) x /\ Ne (p.coeff x.1 * q.coeff x.2) 0 := by
    by_cases hAll : forall x, Membership.mem (Finset.antidiagonal d) x ->
        p.coeff x.1 * q.coeff x.2 = 0
    . exact False.elim (hd (Finset.sum_eq_zero hAll))
    . cases Classical.not_forall.mp hAll with
      | intro x hx => exact Exists.intro x (Classical.not_imp.mp hx)
  cases hex with
  | intro pair hpair =>
      have hadd : pair.1 + pair.2 = d := Finset.mem_antidiagonal.mp hpair.1
      have hp1 : Ne (p.coeff pair.1) 0 := fun h => hpair.2 (by simp [h])
      have hq2 : Ne (q.coeff pair.2) 0 := fun h => hpair.2 (by simp [h])
      have hsum : pair.1 v + pair.2 v = d v := by rw [<- hadd]; rfl
      by_cases hv1 : pair.1 v = 0
      . exact hq pair.2 hq2 v (by omega)
      . exact hp pair.1 hp1 v hv1

/-- `DependsOnlyOn P` is closed under list sums. -/
theorem dependsOnlyOn_list_sum_map {alpha F : Type*} [CommSemiring F] {n : Nat}
    {P : Fin n -> Prop} (l : List alpha) (f : alpha -> MvPolynomial (Fin n) F)
    (hf : forall a, Membership.mem l a -> DependsOnlyOn P (f a)) :
    DependsOnlyOn P (l.map f).sum := by
  induction l with
  | nil => exact dependsOnlyOn_zero P
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact dependsOnlyOn_add (hf a (List.mem_cons_self ..))
        (ih (fun x hx => hf x (List.mem_cons_of_mem a hx)))

/-- `DependsOnlyOn P` is closed under `Finset.sum`. -/
theorem dependsOnlyOn_finset_sum {iota F : Type*} [CommSemiring F] {n : Nat}
    {P : Fin n -> Prop} (s : Finset iota) (f : iota -> MvPolynomial (Fin n) F)
    (hf : forall i, Membership.mem s i -> DependsOnlyOn P (f i)) :
    DependsOnlyOn P (Finset.sum s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact dependsOnlyOn_zero P
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact dependsOnlyOn_add (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- `DependsOnlyOn P` is closed under `Finset.prod`. -/
theorem dependsOnlyOn_finset_prod {iota F : Type*} [CommSemiring F] {n : Nat}
    {P : Fin n -> Prop} (s : Finset iota) (f : iota -> MvPolynomial (Fin n) F)
    (hf : forall i, Membership.mem s i -> DependsOnlyOn P (f i)) :
    DependsOnlyOn P (Finset.prod s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact dependsOnlyOn_one P
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact dependsOnlyOn_mul (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Monotonicity of `DependsOnlyOn` under weakening of the variable predicate. -/
theorem dependsOnlyOn_mono {F : Type*} [CommSemiring F] {n : Nat} {P Q : Fin n -> Prop}
    {p : MvPolynomial (Fin n) F} (hPQ : forall v, P v -> Q v) (hp : DependsOnlyOn P p) :
    DependsOnlyOn Q p := fun d hd v hv => hPQ v (hp d hd v hv)

/-- Partial derivative with respect to `y` vanishes whenever `p` does not depend on `y`. -/
theorem pderiv_eq_zero_of_dependsOnlyOn {F : Type*} [CommSemiring F] {n : Nat}
    {P : Fin n -> Prop} {p : MvPolynomial (Fin n) F} {y : Fin n}
    (hp : DependsOnlyOn P p) (hy : Not (P y)) : MvPolynomial.pderiv y p = 0 := by
  ext d
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hc : p.coeff (d + Finsupp.single y 1) = 0 := by
    by_cases hnz : p.coeff (d + Finsupp.single y 1) = 0
    . exact hnz
    . exact False.elim (hy (hp (d + Finsupp.single y 1) hnz y (by simp)))
  rw [hc, zero_mul]

/-- Constant-only step reachability: sum of weights of `t`-step constant-edge paths from `u` to `v`. -/
def OrderedABP.constSteps {F : Type*} [CommSemiring F] {n : Nat} (A : OrderedABP F n) :
    Nat -> Fin A.numVerts -> Fin A.numVerts -> F
  | 0, u, v => if u = v then 1 else 0
  | t + 1, u, v =>
      (A.edges.map (fun e =>
        if e.src = u then
          match e.label with
          | .const c => c * A.constSteps t e.dst v
          | .var _ => 0
        else 0)).sum

/-- Total constant-path weight matrix `C[u][v]` between vertices `u` and `v` in `A`. -/
def OrderedABP.constReach {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (u v : Fin A.numVerts) : F :=
  if A.level u <= A.level v then A.constSteps (A.level v - A.level u) u v else 0

/-- Filtering `evalStepsFilt` to constant edges gives `C (constSteps)`. -/
theorem OrderedABP.evalStepsFilt_const {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (t : Nat) :
    forall u v : Fin A.numVerts,
      A.evalStepsFilt (fun e => e.label.isConst) t u v = MvPolynomial.C (A.constSteps t u v) := by
  induction t with
  | zero =>
      intro u v
      simp only [OrderedABP.evalStepsFilt, OrderedABP.constSteps]
      by_cases huv : u = v <;> simp [huv]
  | succ t ih =>
      intro u v
      simp only [OrderedABP.evalStepsFilt, OrderedABP.constSteps, map_list_sum, List.map_map]
      apply list_sum_map_congr
      intro e _
      simp only [Function.comp_apply]
      cases e with
      | mk src dst lab =>
          by_cases hsrc : src = u
          . cases lab with
            | const c =>
                rw [ih dst v]
                simp [hsrc, ABPLabel.isConst, ABPLabel.toPoly]
            | var _ =>
                simp [hsrc, ABPLabel.isConst]
          . simp [hsrc]

/-- Filtering `evalSubFilt` to constant edges gives `C (constReach)`. -/
theorem OrderedABP.evalSubFilt_const {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (u v : Fin A.numVerts) :
    A.evalSubFilt (fun e => e.label.isConst) u v = MvPolynomial.C (A.constReach u v) := by
  simp only [OrderedABP.evalSubFilt, OrderedABP.constReach]
  by_cases hle : A.level u <= A.level v
  . simp [hle, A.evalStepsFilt_const]
  . simp [hle]

/-- Renaming variables of an `OrderedABP` by a permutation `sigma : Equiv.Perm (Fin n)`. -/
def OrderedABP.renameVars {F : Type*} {n : Nat} (A : OrderedABP F n)
    (sigma : Equiv.Perm (Fin n)) : OrderedABP F n where
  numVerts := A.numVerts
  depth := A.depth
  src := A.src
  sink := A.sink
  level := A.level
  edges := A.edges.map (fun e =>
    { src := e.src
      dst := e.dst
      label := match e.label with
        | .var v => .var (sigma v)
        | .const c => .const c })
  level_src := A.level_src
  level_sink := A.level_sink
  level_le := A.level_le
  src_unique := A.src_unique
  sink_unique := A.sink_unique
  edge_layered := by
    intro e he
    cases List.mem_map.mp he with
    | intro e0 he0 =>
        rw [<- he0.2]
        exact A.edge_layered e0 he0.1

/-- Generic transport of `HasPath` along any edge-preserving map between ABPs on the same vertex
count. -/
theorem OrderedABP.HasPath.of_edge_map {F : Type*} {n1 n2 : Nat}
    {A1 : OrderedABP F n1} {A2 : OrderedABP F n2}
    (hV : A1.numVerts = A2.numVerts)
    (hE : forall e1, Membership.mem A1.edges e1 ->
      exists e2, Membership.mem A2.edges e2 /\
        e2.src = Fin.cast hV e1.src /\ e2.dst = Fin.cast hV e1.dst)
    {u v : Fin A1.numVerts} (h : A1.HasPath u v) :
    A2.HasPath (Fin.cast hV u) (Fin.cast hV v) := by
  induction h with
  | refl _ => exact OrderedABP.HasPath.refl _
  | step e1 he1 hsrc hdst _ ih =>
      cases hE e1 he1 with
      | intro e2 h2 =>
          exact OrderedABP.HasPath.step e2 h2.1
            (by rw [h2.2.1, hsrc]) (by rw [h2.2.2, hdst]) ih

/-- Reachability is unchanged by `renameVars`. -/
theorem OrderedABP.renameVars_hasPath {F : Type*} {n : Nat} (A : OrderedABP F n)
    (sigma : Equiv.Perm (Fin n)) {u v : Fin A.numVerts} :
    (A.renameVars sigma).HasPath u v <-> A.HasPath u v := by
  constructor
  . intro h
    exact OrderedABP.HasPath.of_edge_map (A1 := A.renameVars sigma) (A2 := A) rfl (fun e he => by
      cases List.mem_map.mp he with
      | intro e0 h0 =>
          exact Exists.intro e0 (And.intro h0.1 (And.intro
            (by rw [<- h0.2]; rfl) (by rw [<- h0.2]; rfl)))) h
  . intro h
    exact OrderedABP.HasPath.of_edge_map (A1 := A) (A2 := A.renameVars sigma) rfl (fun e0 he0 =>
      Exists.intro _ (And.intro (List.mem_map_of_mem he0) (And.intro rfl rfl))) h

/-- If `A` is `pi`-ordered, then `A.renameVars pi` is `Equiv.refl (Fin n)`-ordered. -/
theorem OrderedABP.renameVars_isPiOrdered {F : Type*} {n : Nat} (A : OrderedABP F n)
    (pi : Equiv.Perm (Fin n)) (hord : A.IsPiOrdered pi) :
    (A.renameVars pi).IsPiOrdered (Equiv.refl (Fin n)) := by
  intro e1 e2 he1 he2 i j hi hj hpath
  cases List.mem_map.mp he1 with
  | intro e10 h1 =>
      cases List.mem_map.mp he2 with
      | intro e20 h2 =>
          have hdst1 : e10.dst = e1.dst := by rw [<- h1.2]
          have hsrc2 : e20.src = e2.src := by rw [<- h2.2]
          have hpath0 : A.HasPath e10.dst e20.src := by
            rw [hdst1, hsrc2]
            exact (A.renameVars_hasPath pi).mp hpath
          rw [<- h1.2] at hi
          rw [<- h2.2] at hj
          cases hl1 : e10.label with
          | const _ => simp [hl1] at hi
          | var v1 =>
              cases hl2 : e20.label with
              | const _ => simp [hl2] at hj
              | var v2 =>
                  simp only [hl1] at hi
                  simp only [hl2] at hj
                  injection hi with hi'
                  injection hj with hj'
                  subst hi'
                  subst hj'
                  exact hord e10 e20 h1.1 h2.1 v1 v2 hl1 hl2 hpath0

/-- Read count of `A.renameVars sigma` at `sigma i` equals `A.readCount i`. -/
theorem OrderedABP.renameVars_readCount {F : Type*} {n : Nat} (A : OrderedABP F n)
    (sigma : Equiv.Perm (Fin n)) (i : Fin n) :
    (A.renameVars sigma).readCount (sigma i) = A.readCount i := by
  simp only [OrderedABP.readCount, OrderedABP.renameVars, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [Function.comp_apply]
  cases e.label with
  | const _ => rfl
  | var v =>
      simp only [ABPLabel.isVar]
      exact decide_eq_decide.mpr (sigma.injective.eq_iff)

/-- `renameVars` evaluates `evalPoly` to `MvPolynomial.rename sigma A.evalPoly`. -/
theorem OrderedABP.renameVars_evalPoly {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (sigma : Equiv.Perm (Fin n)) :
    (A.renameVars sigma).evalPoly = MvPolynomial.rename sigma A.evalPoly := by
  have hsteps : forall t (u v : Fin A.numVerts),
      (A.renameVars sigma).evalSteps t u v = MvPolynomial.rename sigma (A.evalSteps t u v) := by
    intro t
    induction t with
    | zero =>
        intro u v
        simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt]
        by_cases huv : u = v
        . change (if u = v then (1 : MvPolynomial (Fin n) F) else 0) =
            MvPolynomial.rename sigma (if u = v then 1 else 0)
          simp only [huv, ite_true, map_one]
        . change (if u = v then (1 : MvPolynomial (Fin n) F) else 0) =
            MvPolynomial.rename sigma (if u = v then 1 else 0)
          simp only [huv, ite_false, map_zero]
    | succ t ih =>
        intro u v
        have hL : (A.renameVars sigma).evalSteps (t + 1) u v =
            ((A.renameVars sigma).edges.map (fun e =>
              if e.src = u then e.label.toPoly * (A.renameVars sigma).evalSteps t e.dst v
              else 0)).sum := by
          change ((A.renameVars sigma).edges.map (fun e =>
            if e.src = u then
              if true = true then e.label.toPoly * (A.renameVars sigma).evalSteps t e.dst v else 0
            else 0)).sum = _
          simp
        have hR : A.evalSteps (t + 1) u v =
            (A.edges.map (fun e =>
              if e.src = u then e.label.toPoly * A.evalSteps t e.dst v else 0)).sum := by
          simp [OrderedABP.evalSteps, OrderedABP.evalStepsFilt]
        have hE : (A.renameVars sigma).edges = A.edges.map (fun e =>
            { src := e.src
              dst := e.dst
              label := match e.label with
                | .var w => .var (sigma w)
                | .const c => .const c }) := rfl
        rw [hL, hR, hE, List.map_map, map_list_sum, List.map_map]
        apply list_sum_map_congr
        intro e _
        dsimp only [Function.comp_apply]
        by_cases hsrc : e.src = u
        . simp only [hsrc, ite_true, map_mul, ih e.dst v]
          cases e.label with
          | var w => simp [ABPLabel.toPoly]
          | const c => simp [ABPLabel.toPoly]
        . simp [hsrc]
  exact hsteps A.depth A.src A.sink

/-- Zeroing out trailing variables `m .. n - 1` (`m <= n`) in an `OrderedABP F n` by dropping
all edges labeled by variables with index `>= m`. -/
def OrderedABP.restrictPrefix {F : Type*} {n m : Nat} (_hmn : m <= n)
    (A : OrderedABP F n) : OrderedABP F m where
  numVerts := A.numVerts
  depth := A.depth
  src := A.src
  sink := A.sink
  level := A.level
  edges := A.edges.filterMap (fun e =>
    match e.label with
    | .const c => some { src := e.src, dst := e.dst, label := .const c }
    | .var v =>
        if hv : v.val < m then
          some { src := e.src, dst := e.dst, label := .var (Fin.mk v.val hv) }
        else none)
  level_src := A.level_src
  level_sink := A.level_sink
  level_le := A.level_le
  src_unique := A.src_unique
  sink_unique := A.sink_unique
  edge_layered := by
    intro e he
    cases List.mem_filterMap.mp he with
    | intro e0 h0 =>
        have hopt := h0.2
        cases hl : e0.label with
        | const c =>
            simp only [hl, Option.some.injEq] at hopt
            rw [<- hopt]; exact A.edge_layered e0 h0.1
        | var v =>
            simp only [hl] at hopt
            by_cases hv : v.val < m
            . simp only [hv, dite_true, Option.some.injEq] at hopt
              rw [<- hopt]; exact A.edge_layered e0 h0.1
            . simp [hv] at hopt

/-- Reachability in `restrictPrefix` implies reachability in `A`. -/
theorem OrderedABP.restrictPrefix_hasPath {F : Type*} {n m : Nat} (hmn : m <= n)
    (A : OrderedABP F n) {u v : Fin A.numVerts}
    (h : (A.restrictPrefix hmn).HasPath u v) : A.HasPath u v :=
  OrderedABP.HasPath.of_edge_map (A1 := A.restrictPrefix hmn) (A2 := A) rfl (fun e he => by
    cases List.mem_filterMap.mp he with
    | intro e0 h0 =>
        have hopt := h0.2
        cases hl : e0.label with
        | const _ =>
            simp only [hl] at hopt
            cases hopt
            exact Exists.intro e0 (And.intro h0.1 (And.intro rfl rfl))
        | var w =>
            simp only [hl] at hopt
            by_cases hw : w.val < m
            . simp only [hw, dite_true] at hopt
              cases hopt
              exact Exists.intro e0 (And.intro h0.1 (And.intro rfl rfl))
            . simp [hw] at hopt) h

/-- `restrictPrefix` preserves identity variable ordering. -/
theorem OrderedABP.restrictPrefix_isPiOrdered {F : Type*} {n m : Nat} (hmn : m <= n)
    (A : OrderedABP F n) (hord : A.IsPiOrdered (Equiv.refl (Fin n))) :
    (A.restrictPrefix hmn).IsPiOrdered (Equiv.refl (Fin m)) := by
  intro e1 e2 he1 he2 i j hi hj hpath
  have hpath0 := A.restrictPrefix_hasPath hmn hpath
  cases List.mem_filterMap.mp he1 with
  | intro e10 h1 =>
      cases List.mem_filterMap.mp he2 with
      | intro e20 h2 =>
          have hopt1 := h1.2
          have hopt2 := h2.2
          cases hl1 : e10.label with
          | const _ =>
              simp only [hl1] at hopt1
              cases hopt1; cases hi
          | var v1 =>
              simp only [hl1] at hopt1
              by_cases hv1 : v1.val < m
              . simp only [hv1, dite_true] at hopt1
                cases hopt1
                cases hl2 : e20.label with
                | const _ =>
                    simp only [hl2] at hopt2
                    cases hopt2; cases hj
                | var v2 =>
                    simp only [hl2] at hopt2
                    by_cases hv2 : v2.val < m
                    . simp only [hv2, dite_true] at hopt2
                      cases hopt2
                      cases hi
                      cases hj
                      exact hord e10 e20 h1.1 h2.1 v1 v2 hl1 hl2 hpath0
                    . simp [hv2] at hopt2
              . simp [hv1] at hopt1

/-- `restrictPrefix` preserves per-variable read count on prefix variables. -/
theorem OrderedABP.restrictPrefix_readCount {F : Type*} {n m : Nat} (hmn : m <= n)
    (A : OrderedABP F n) (i : Fin m) :
    (A.restrictPrefix hmn).readCount i = A.readCount (Fin.castLE hmn i) := by
  simp only [OrderedABP.readCount, OrderedABP.restrictPrefix]
  induction A.edges with
  | nil => rfl
  | cons e tl ih =>
      rw [List.filterMap_cons]
      cases e with
      | mk src dst lab =>
          cases lab with
          | const c =>
              dsimp only
              have hp1 : ABPLabel.isVar i (ABPLabel.const c) = false := rfl
              have hp2 : ABPLabel.isVar (Fin.castLE hmn i) (ABPLabel.const c) = false := rfl
              rw [List.filter_cons, List.filter_cons]
              simp only [hp1, hp2, Bool.false_eq_true, ite_false]
              exact ih
          | var v =>
              dsimp only
              by_cases hv : v.val < m
              . simp only [hv, dite_true]
                rw [List.filter_cons, List.filter_cons]
                by_cases heq : v.val = i.val
                . have h1 : Fin.mk v.val hv = i := Fin.ext heq
                  have h2 : v = Fin.castLE hmn i := Fin.ext heq
                  have hp1 : ABPLabel.isVar i (ABPLabel.var (Fin.mk v.val hv) : ABPLabel F m) = true := by
                    simp [ABPLabel.isVar, h1]
                  have hp2 : ABPLabel.isVar (Fin.castLE hmn i) (ABPLabel.var v : ABPLabel F n) = true := by
                    simp [ABPLabel.isVar, h2]
                  simp only [hp1, hp2, ite_true, List.length_cons, ih]
                . have hp1 : ABPLabel.isVar i (ABPLabel.var (Fin.mk v.val hv) : ABPLabel F m) = false := by
                    have hne : Ne (Fin.mk v.val hv) i := fun h => heq (congrArg Fin.val h)
                    simp [ABPLabel.isVar, hne]
                  have hp2 : ABPLabel.isVar (Fin.castLE hmn i) (ABPLabel.var v : ABPLabel F n) = false := by
                    have hne : Ne v (Fin.castLE hmn i) := fun h => heq (congrArg Fin.val h)
                    simp [ABPLabel.isVar, hne]
                  simp only [hp1, hp2, Bool.false_eq_true, ite_false]
                  exact ih
              . simp only [hv, dite_false]
                rw [List.filter_cons]
                have hne : Ne v (Fin.castLE hmn i) := fun heq =>
                  hv (by rw [congrArg Fin.val heq]; exact i.isLt)
                have hp2 : ABPLabel.isVar (Fin.castLE hmn i) (ABPLabel.var v : ABPLabel F n) = false := by
                  simp [ABPLabel.isVar, hne]
                simp only [hp2, Bool.false_eq_true, ite_false]
                exact ih

/-- `restrictPrefix` evaluates `evalPoly` to the prefix variable-zeroing specialization of `A`. -/
theorem OrderedABP.restrictPrefix_evalPoly {F : Type*} [CommSemiring F] {n m : Nat}
    (hmn : m <= n) (A : OrderedABP F n) :
    (A.restrictPrefix hmn).evalPoly =
      MvPolynomial.aeval
        (fun w : Fin n => if hw : w.val < m then (MvPolynomial.X (Fin.mk w.val hw) : MvPolynomial (Fin m) F) else 0)
        A.evalPoly := by
  have hsteps : forall t (u v : Fin A.numVerts),
      (A.restrictPrefix hmn).evalSteps t u v =
        MvPolynomial.aeval
          (fun w : Fin n => if hw : w.val < m then (MvPolynomial.X (Fin.mk w.val hw) : MvPolynomial (Fin m) F) else 0)
          (A.evalSteps t u v) := by
    intro t
    induction t with
    | zero =>
        intro u v
        simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt]
        by_cases huv : u = v
        . change (if u = v then (1 : MvPolynomial (Fin m) F) else 0) =
            MvPolynomial.aeval
              (fun w : Fin n => if hw : w.val < m then
                (MvPolynomial.X (Fin.mk w.val hw) : MvPolynomial (Fin m) F) else 0)
              (if u = v then 1 else 0)
          simp only [huv, ite_true, map_one]
        . change (if u = v then (1 : MvPolynomial (Fin m) F) else 0) =
            MvPolynomial.aeval
              (fun w : Fin n => if hw : w.val < m then
                (MvPolynomial.X (Fin.mk w.val hw) : MvPolynomial (Fin m) F) else 0)
              (if u = v then 1 else 0)
          simp only [huv, ite_false, map_zero]
    | succ t ih =>
        intro u v
        have hL : (A.restrictPrefix hmn).evalSteps (t + 1) u v =
            ((A.restrictPrefix hmn).edges.map (fun e =>
              if e.src = u then e.label.toPoly * (A.restrictPrefix hmn).evalSteps t e.dst v
              else 0)).sum := by
          change ((A.restrictPrefix hmn).edges.map (fun e =>
            if e.src = u then
              if true = true then e.label.toPoly * (A.restrictPrefix hmn).evalSteps t e.dst v else 0
            else 0)).sum = _
          simp
        have hR : A.evalSteps (t + 1) u v =
            (A.edges.map (fun e =>
              if e.src = u then e.label.toPoly * A.evalSteps t e.dst v else 0)).sum := by
          simp [OrderedABP.evalSteps, OrderedABP.evalStepsFilt]
        have hE : (A.restrictPrefix hmn).edges = A.edges.filterMap (fun e =>
            match e.label with
            | .const c => some { src := e.src, dst := e.dst, label := .const c }
            | .var w =>
                if hw : w.val < m then
                  some { src := e.src, dst := e.dst, label := .var (Fin.mk w.val hw) }
                else none) := rfl
        rw [hL, hR, hE, list_sum_map_filterMap, map_list_sum, List.map_map]
        apply list_sum_map_congr
        intro e _
        dsimp only [Function.comp_apply]
        cases e with
        | mk src dst lab =>
            by_cases hsrc : src = u
            . cases lab with
              | const c =>
                  simp only [hsrc, ite_true, ABPLabel.toPoly, map_mul,
                    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ih dst v]
              | var w =>
                  by_cases hw : w.val < m
                  . simp only [hsrc, hw, dite_true, ite_true, ABPLabel.toPoly, map_mul,
                      MvPolynomial.aeval_X, ih dst v]
                  . simp only [hsrc, hw, dite_false, ite_true, ABPLabel.toPoly, map_mul,
                      MvPolynomial.aeval_X, zero_mul]
            . cases lab with
              | const _ => simp [hsrc]
              | var w => by_cases hw : w.val < m <;> simp [hsrc, hw]
  exact hsteps A.depth A.src A.sink

end ABPDefinitions

/-! ## Section 2: Read-Preserving `pi`-Obliviousification (Lemma 2) -/

section Obliviousification

/-- Edge predicate keeping constants and variables `i` with `(pi i).val < k`. -/
def edgeAllowed {F : Type*} {n s : Nat} (pi : Equiv.Perm (Fin n)) (k : Nat)
    (e : ABPEdge F n s) : Bool :=
  match e.label with
  | .const _ => true
  | .var i => decide ((pi i).val < k)

/-- If no variable with `pi`-rank `< k + 1` is reachable from `w`, then `evalStepsFilt` for
`edgeAllowed pi (k + 1)` from `w` agrees with `C (constSteps)`. -/
theorem OrderedABP.evalStepsFilt_eq_const_of_no_var {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (k t : Nat) :
    forall w v : Fin A.numVerts,
      (forall w' e j, A.HasPath w w' -> Membership.mem A.edges e -> e.src = w' ->
        e.label = .var j -> (pi j).val < k + 1 -> False) ->
      A.evalStepsFilt (edgeAllowed pi (k + 1)) t w v = MvPolynomial.C (A.constSteps t w v) := by
  induction t with
  | zero =>
      intro w v _
      simp only [OrderedABP.evalStepsFilt, OrderedABP.constSteps]
      by_cases hwv : w = v <;> simp [hwv]
  | succ t ih =>
      intro w v hno
      simp only [OrderedABP.evalStepsFilt, OrderedABP.constSteps, map_list_sum, List.map_map]
      apply list_sum_map_congr
      intro e he
      simp only [Function.comp_apply]
      by_cases hsrc : e.src = w
      . cases hl : e.label with
        | const c =>
            have hno' : forall w' e' j, A.HasPath e.dst w' -> Membership.mem A.edges e' ->
                e'.src = w' -> e'.label = .var j -> (pi j).val < k + 1 -> False :=
              fun w' e' j hp => hno w' e' j (OrderedABP.HasPath.step e he hsrc rfl hp)
            simp [hsrc, edgeAllowed, hl, ABPLabel.toPoly, ih e.dst v hno']
        | var j =>
            by_cases hlt : (pi j).val < k + 1
            . exact False.elim (hno w e j (OrderedABP.HasPath.refl w) he hsrc hl hlt)
            . simp [hsrc, edgeAllowed, hl, hlt]
      . simp [hsrc]

/-- One-variable-step recurrence for `evalSubFilt (edgeAllowed pi k)` in a `pi`-OABP. -/
theorem OrderedABP.evalSubFilt_allowed_succ {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hord : A.IsPiOrdered pi)
    (k : Nat) (hk : k < n) (v : Fin A.numVerts) :
    A.evalSubFilt (edgeAllowed pi (k + 1)) A.src v =
      A.evalSubFilt (edgeAllowed pi k) A.src v +
      (A.edges.map (fun e =>
        if e.label.isVar (pi.symm (Fin.mk k hk)) then
          A.evalSubFilt (edgeAllowed pi k) A.src e.src *
          MvPolynomial.X (pi.symm (Fin.mk k hk)) *
          MvPolynomial.C (A.constReach e.dst v)
        else 0)).sum := by
  have hqp : forall e : ABPEdge F n A.numVerts,
      edgeAllowed pi k e = true -> edgeAllowed pi (k + 1) e = true := by
    intro e he
    cases hl : e.label with
    | const _ => simp [edgeAllowed, hl]
    | var i =>
        simp only [edgeAllowed, hl, decide_eq_true_eq] at he
        simp only [edgeAllowed, hl, decide_eq_true_eq]
        exact Nat.lt_succ_of_lt he
  rw [A.evalSubFilt_first_split (edgeAllowed pi (k + 1)) (edgeAllowed pi k) hqp v]
  congr 1
  apply list_sum_map_congr
  intro e he
  let xk := pi.symm (Fin.mk k hk)
  have hpi_xk : (pi xk).val = k := by simp [xk]
  cases hl : e.label with
  | const _ => simp [edgeAllowed, ABPLabel.isVar, hl]
  | var i =>
      by_cases hix : i = xk
      . subst hix
        have h1 : edgeAllowed pi (k + 1) e = true := by simp [edgeAllowed, hl, hpi_xk]
        have h2 : edgeAllowed pi k e = false := by simp [edgeAllowed, hl, hpi_xk]
        have hconst : A.evalSubFilt (edgeAllowed pi (k + 1)) e.dst v =
            MvPolynomial.C (A.constReach e.dst v) := by
          simp only [OrderedABP.evalSubFilt, OrderedABP.constReach]
          by_cases hle : A.level e.dst <= A.level v
          . simp only [hle, ite_true]
            apply A.evalStepsFilt_eq_const_of_no_var pi k
            intro w' e' j hp he' hsrc' hl' hlt'
            have hlt_ord := hord e e' he he' xk j hl hl' (by rw [hsrc']; exact hp)
            omega
          . simp [hle]
        simp [h1, h2, ABPLabel.isVar, ABPLabel.toPoly, hconst, xk]
      . have hne_k : Ne (pi i).val k := fun heq =>
          hix (pi.injective (Fin.ext (by rw [heq, hpi_xk])))
        have hdt : (edgeAllowed pi (k + 1) e && !(edgeAllowed pi k e)) = false := by
          simp only [edgeAllowed, hl, Bool.and_eq_false_iff, Bool.not_eq_false',
            decide_eq_false_iff_not, decide_eq_true_eq]
          by_cases hlt : (pi i).val < k
          . exact Or.inr hlt
          . exact Or.inl (by omega)
        have hne_xk : Ne i (pi.symm (Fin.mk k hk)) := hix
        simp [hdt, ABPLabel.isVar, hne_xk]

/-- Vertex index `(ready, k, v)` in `obliviousify` for `n >= 1`. -/
def oblivReadyIdx (n s k v : Nat) (hk : k < n) (hv : v < s) : Fin (3 * n * s + 2) :=
  Fin.mk (1 + 3 * k * s + v) (by
    have h1 : 3 * k * s + 3 * s = 3 * (k + 1) * s := by ring
    have h2 : 3 * (k + 1) * s <= 3 * n * s :=
      Nat.mul_le_mul_right s (Nat.mul_le_mul_left 3 hk)
    omega)

/-- Vertex index `(mid_ready, k, v)` in `obliviousify` for `n >= 1`. -/
def oblivMidReadyIdx (n s k v : Nat) (hk : k < n) (hv : v < s) : Fin (3 * n * s + 2) :=
  Fin.mk (1 + 3 * k * s + s + v) (by
    have h1 : 3 * k * s + 3 * s = 3 * (k + 1) * s := by ring
    have h2 : 3 * (k + 1) * s <= 3 * n * s :=
      Nat.mul_le_mul_right s (Nat.mul_le_mul_left 3 hk)
    omega)

/-- Vertex index `(mid_fresh, k, v)` in `obliviousify` for `n >= 1`. -/
def oblivMidFreshIdx (n s k v : Nat) (hk : k < n) (hv : v < s) : Fin (3 * n * s + 2) :=
  Fin.mk (1 + 3 * k * s + 2 * s + v) (by
    have h1 : 3 * k * s + 3 * s = 3 * (k + 1) * s := by ring
    have h2 : 3 * (k + 1) * s <= 3 * n * s :=
      Nat.mul_le_mul_right s (Nat.mul_le_mul_left 3 hk)
    omega)

/-- Level assignment for `obliviousify` when `n >= 1`. -/
def oblivLevel (n s : Nat) (v : Fin (3 * n * s + 2)) : Nat :=
  if v.val = 0 then 0
  else if v.val = 3 * n * s + 1 then 2 * n + 1
  else
    let q := (v.val - 1) / (3 * s)
    let r := (v.val - 1) % (3 * s)
    if r < s then 2 * q + 1 else 2 * q + 2

/-- Level of `oblivReadyIdx n s k v` is `2 * k + 1`. -/
theorem oblivLevel_ready (n s k v : Nat) (hk : k < n) (hv : v < s) :
    oblivLevel n s (oblivReadyIdx n s k v hk hv) = 2 * k + 1 := by
  have h1 : 3 * k * s + 3 * s = 3 * (k + 1) * s := by ring
  have h2 : 3 * (k + 1) * s <= 3 * n * s :=
    Nat.mul_le_mul_right s (Nat.mul_le_mul_left 3 hk)
  have hne0 : Ne (1 + 3 * k * s + v) 0 := by omega
  have hneS : Ne (1 + 3 * k * s + v) (3 * n * s + 1) := by omega
  have hsub : 1 + 3 * k * s + v - 1 = v + (3 * s) * k := by ring_nf; omega
  have h3s : 0 < 3 * s := by omega
  have hq : (v + (3 * s) * k) / (3 * s) = k := by
    rw [Nat.add_mul_div_left _ _ h3s, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hr : (v + (3 * s) * k) % (3 * s) = v := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp only [oblivLevel, oblivReadyIdx, hne0, hneS, ite_false, hsub, hq, hr, hv, ite_true]

/-- Level of `oblivMidReadyIdx n s k v` is `2 * k + 2`. -/
theorem oblivLevel_midReady (n s k v : Nat) (hk : k < n) (hv : v < s) :
    oblivLevel n s (oblivMidReadyIdx n s k v hk hv) = 2 * k + 2 := by
  have h1 : 3 * k * s + 3 * s = 3 * (k + 1) * s := by ring
  have h2 : 3 * (k + 1) * s <= 3 * n * s :=
    Nat.mul_le_mul_right s (Nat.mul_le_mul_left 3 hk)
  have hne0 : Ne (1 + 3 * k * s + s + v) 0 := by omega
  have hneS : Ne (1 + 3 * k * s + s + v) (3 * n * s + 1) := by omega
  have hsub : 1 + 3 * k * s + s + v - 1 = (s + v) + (3 * s) * k := by ring_nf; omega
  have h3s : 0 < 3 * s := by omega
  have hq : ((s + v) + (3 * s) * k) / (3 * s) = k := by
    rw [Nat.add_mul_div_left _ _ h3s, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hr : ((s + v) + (3 * s) * k) % (3 * s) = s + v := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hnotlt : Not (s + v < s) := by omega
  simp only [oblivLevel, oblivMidReadyIdx, hne0, hneS, ite_false, hsub, hq, hr, hnotlt]

/-- Level of `oblivMidFreshIdx n s k v` is `2 * k + 2`. -/
theorem oblivLevel_midFresh (n s k v : Nat) (hk : k < n) (hv : v < s) :
    oblivLevel n s (oblivMidFreshIdx n s k v hk hv) = 2 * k + 2 := by
  have h1 : 3 * k * s + 3 * s = 3 * (k + 1) * s := by ring
  have h2 : 3 * (k + 1) * s <= 3 * n * s :=
    Nat.mul_le_mul_right s (Nat.mul_le_mul_left 3 hk)
  have hne0 : Ne (1 + 3 * k * s + 2 * s + v) 0 := by omega
  have hneS : Ne (1 + 3 * k * s + 2 * s + v) (3 * n * s + 1) := by omega
  have hsub : 1 + 3 * k * s + 2 * s + v - 1 = (2 * s + v) + (3 * s) * k := by ring_nf; omega
  have h3s : 0 < 3 * s := by omega
  have hq : ((2 * s + v) + (3 * s) * k) / (3 * s) = k := by
    rw [Nat.add_mul_div_left _ _ h3s, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hr : ((2 * s + v) + (3 * s) * k) % (3 * s) = 2 * s + v := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hnotlt : Not (2 * s + v < s) := by omega
  simp only [oblivLevel, oblivMidFreshIdx, hne0, hneS, ite_false, hsub, hq, hr, hnotlt]

/-- Modular edge sub-lists of `obliviousify`: initialization layer `src -> ready 0`. -/
def oblivInitEdges {F : Type*} [CommSemiring F] {n : Nat} (hn : 0 < n)
    (A : OrderedABP F n) : List (ABPEdge F n (3 * n * A.numVerts + 2)) :=
  (List.finRange A.numVerts).map (fun v =>
    { src := Fin.mk 0 (Nat.zero_lt_succ _)
      dst := oblivReadyIdx n A.numVerts 0 v.val hn v.isLt
      label := .const (A.constReach A.src v) })

/-- Bypass constant-1 edges `(ready, k, v) -> (mid_ready, k, v)`. -/
def oblivBypassEdges {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (k : Fin n) : List (ABPEdge F n (3 * n * A.numVerts + 2)) :=
  (List.finRange A.numVerts).map (fun v =>
    { src := oblivReadyIdx n A.numVerts k.val v.val k.isLt v.isLt
      dst := oblivMidReadyIdx n A.numVerts k.val v.val k.isLt v.isLt
      label := .const 1 })

/-- Variable edges `(ready, k, e.src) -> (mid_fresh, k, e.dst)` for `var (pi.symm k)` edges of `A`. -/
def oblivVarEdges {F : Type*} {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (k : Fin n) :
    List (ABPEdge F n (3 * n * A.numVerts + 2)) :=
  let xk := pi.symm k
  (A.edges.filter (fun e => e.label.isVar xk)).map (fun e =>
    { src := oblivReadyIdx n A.numVerts k.val e.src.val k.isLt e.src.isLt
      dst := oblivMidFreshIdx n A.numVerts k.val e.dst.val k.isLt e.dst.isLt
      label := .var xk })

/-- Closing constant layer after step `k`: either into `(ready, k + 1, _)` or into `sink_B`. -/
def oblivCloseEdges {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (k : Fin n) : List (ABPEdge F n (3 * n * A.numVerts + 2)) :=
  let s := A.numVerts
  if hk1 : k.val + 1 < n then
    (List.finRange s).map (fun v =>
      { src := oblivMidReadyIdx n s k.val v.val k.isLt v.isLt
        dst := oblivReadyIdx n s (k.val + 1) v.val hk1 v.isLt
        label := .const 1 }) ++
    (List.finRange s).flatMap (fun w =>
      (List.finRange s).map (fun v =>
        { src := oblivMidFreshIdx n s k.val w.val k.isLt w.isLt
          dst := oblivReadyIdx n s (k.val + 1) v.val hk1 v.isLt
          label := .const (A.constReach w v) }))
  else
    [{ src := oblivMidReadyIdx n s k.val A.sink.val k.isLt A.sink.isLt
       dst := Fin.mk (3 * n * s + 1) (Nat.lt_succ_self _)
       label := .const 1 }] ++
    (List.finRange s).map (fun w =>
      { src := oblivMidFreshIdx n s k.val w.val k.isLt w.isLt
        dst := Fin.mk (3 * n * s + 1) (Nat.lt_succ_self _)
        label := .const (A.constReach w A.sink) })

/-- Full edge list for `obliviousify` when `0 < n`. -/
def oblivEdgesPos {F : Type*} [CommSemiring F] {n : Nat} (hn : 0 < n)
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) :
    List (ABPEdge F n (3 * n * A.numVerts + 2)) :=
  oblivInitEdges hn A ++
  (List.finRange n).flatMap (fun k =>
    oblivBypassEdges A k ++ oblivVarEdges A pi k ++ oblivCloseEdges A k)

/-- Positive-variable (`0 < n`) `pi`-obliviousification with definitional vertex count
`3 * n * A.numVerts + 2` and two-state `mid_ready`/`mid_fresh` bypass. -/
def obliviousifyPos {F : Type*} [CommSemiring F] {n : Nat} (hn : 0 < n)
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) : OrderedABP F n :=
  let s := A.numVerts
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) A.src.isLt
  { numVerts := 3 * n * s + 2
    depth := 2 * n + 1
    src := Fin.mk 0 (Nat.zero_lt_succ _)
    sink := Fin.mk (3 * n * s + 1) (Nat.lt_succ_self _)
    level := oblivLevel n s
    edges := oblivEdgesPos hn A pi
    level_src := by simp [oblivLevel]
    level_sink := by
      simp [oblivLevel]
    level_le := by
      intro v
      simp only [oblivLevel]
      by_cases h0 : v.val = 0
      . simp [h0]
      . by_cases hS : v.val = 3 * n * s + 1
        . simp [hS]
        . simp only [h0, hS, ite_false]
          have hlt : v.val - 1 < n * (3 * s) := by
            have hmul : n * (3 * s) = 3 * n * s := by ring
            omega
          have hq : (v.val - 1) / (3 * s) < n :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < 3 * s)).mpr hlt
          by_cases hr : (v.val - 1) % (3 * s) < s
          . simp only [hr, ite_true]; omega
          . simp only [hr, ite_false]; omega
    src_unique := by
      intro v hv
      apply Fin.ext
      by_cases h0 : v.val = 0
      . exact h0
      . by_cases hS : v.val = 3 * n * s + 1
        . simp [oblivLevel, hS] at hv
        . simp only [oblivLevel, h0, hS, ite_false] at hv
          by_cases hr : (v.val - 1) % (3 * s) < s
          . simp only [hr, ite_true] at hv; omega
          . simp only [hr, ite_false] at hv; omega
    sink_unique := by
      intro v hv
      apply Fin.ext
      by_cases hS : v.val = 3 * n * s + 1
      . exact hS
      . by_cases h0 : v.val = 0
        . simp [oblivLevel, h0] at hv
        . simp only [oblivLevel, h0, hS, ite_false] at hv
          have hlt : v.val - 1 < n * (3 * s) := by
            have hmul : n * (3 * s) = 3 * n * s := by ring
            omega
          have hq : (v.val - 1) / (3 * s) < n :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < 3 * s)).mpr hlt
          by_cases hr : (v.val - 1) % (3 * s) < s
          . simp only [hr, ite_true] at hv; omega
          . simp only [hr, ite_false] at hv; omega
    edge_layered := by
      intro e he
      simp only [oblivEdgesPos, List.mem_append, List.mem_flatMap] at he
      rcases he with hinit | hstep
      . simp only [oblivInitEdges, List.mem_map] at hinit
        cases hinit with | intro v hv =>
          rw [<- hv.2]
          dsimp only [s]
          rw [oblivLevel_ready n A.numVerts 0 v.val hn v.isLt]
          simp [oblivLevel]
      . cases hstep with
        | intro k hk =>
            rcases hk.2 with (hb | hvar) | hcl
            . simp only [oblivBypassEdges, List.mem_map] at hb
              cases hb with | intro v hv =>
                rw [<- hv.2]; dsimp only [s]; simp [oblivLevel_ready, oblivLevel_midReady]
            . simp only [oblivVarEdges, List.mem_map] at hvar
              cases hvar with | intro e0 he0 =>
                rw [<- he0.2]; dsimp only [s]; simp [oblivLevel_ready, oblivLevel_midFresh]
            . simp only [oblivCloseEdges] at hcl
              by_cases hk1 : k.val + 1 < n
              . simp only [hk1, dite_true, List.mem_append, List.mem_map,
                  List.mem_flatMap] at hcl
                rcases hcl with hp | hc
                . cases hp with | intro v hv =>
                    rw [<- hv.2]; dsimp only [s]; rw [oblivLevel_midReady, oblivLevel_ready]; omega
                . cases hc with | intro w hw =>
                    cases hw.2 with | intro v hv =>
                      rw [<- hv.2]; dsimp only [s]; rw [oblivLevel_midFresh, oblivLevel_ready]; omega
              . simp only [hk1, dite_false, List.mem_append, List.mem_singleton,
                  List.mem_map] at hcl
                have hkn : k.val + 1 = n := by omega
                rcases hcl with rfl | hc
                . dsimp only [s]; rw [oblivLevel_midReady]; simp [oblivLevel]; omega
                . cases hc with | intro w hw =>
                    rw [<- hw.2]; dsimp only [s]; rw [oblivLevel_midFresh]; simp [oblivLevel]; omega }

/-- Read-preserving `pi`-obliviousification `obliviousify A pi` (Lemma 2), with explicit `n = 0`
constant guard and two-state `mid_ready`/`mid_fresh` bypass preventing constant-path
double-counting. -/
def obliviousify {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) : OrderedABP F n :=
  if hn : 0 < n then
    obliviousifyPos hn A pi
  else
    { numVerts := 2
      depth := 1
      src := Fin.mk 0 (by decide)
      sink := Fin.mk 1 (by decide)
      level := fun v => v.val
      edges := [{ src := Fin.mk 0 (by decide)
                  dst := Fin.mk 1 (by decide)
                  label := .const (A.constReach A.src A.sink) }]
      level_src := rfl
      level_sink := rfl
      level_le := fun v => Nat.le_of_lt_succ v.isLt
      src_unique := fun v hv => Fin.ext hv
      sink_unique := fun v hv => Fin.ext hv
      edge_layered := by intro e he; rcases List.mem_singleton.mp he with rfl; rfl }

/-- Unfolding `obliviousify` in the positive-variable regime `0 < n`. -/
theorem obliviousify_of_pos {F : Type*} [CommSemiring F] {n : Nat} (hn : 0 < n)
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) :
    obliviousify A pi = obliviousifyPos hn A pi := by
  unfold obliviousify
  simp [hn]

/-- Unfolding `obliviousify` in the zero-variable regime `Not (0 < n)`. -/
theorem obliviousify_of_not_pos {F : Type*} [CommSemiring F] {n : Nat} (hn : Not (0 < n))
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) :
    obliviousify A pi =
      { numVerts := 2
        depth := 1
        src := Fin.mk 0 (by decide)
        sink := Fin.mk 1 (by decide)
        level := fun v => v.val
        edges := [{ src := Fin.mk 0 (by decide)
                    dst := Fin.mk 1 (by decide)
                    label := .const (A.constReach A.src A.sink) }]
        level_src := rfl
        level_sink := rfl
        level_le := fun v => Nat.le_of_lt_succ v.isLt
        src_unique := fun v hv => Fin.ext hv
        sink_unique := fun v hv => Fin.ext hv
        edge_layered := by intro e he; rcases List.mem_singleton.mp he with rfl; rfl } := by
  unfold obliviousify
  simp [hn]

/-- `obliviousify A pi` is strictly `pi`-oblivious. -/
theorem obliviousify_isPiOblivious {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) :
    (obliviousify A pi).IsPiOblivious pi := by
  have hlay : forall e, Membership.mem (obliviousify A pi).edges e ->
      forall i : Fin n, e.label = .var i ->
        (obliviousify A pi).level e.src = 2 * (pi i).val + 1 := by
    by_cases hn : 0 < n
    . rw [obliviousify_of_pos hn]
      intro e he i hi
      have hlayPos : forall (e : ABPEdge F n (3 * n * A.numVerts + 2)),
          Membership.mem (oblivEdgesPos hn A pi) e ->
          e.label = .var i ->
          oblivLevel n A.numVerts e.src = 2 * (pi i).val + 1 := by
        intro e0 he0 hi0
        simp only [oblivEdgesPos, List.mem_append, List.mem_flatMap] at he0
        rcases he0 with hinit | hstep
        . simp only [oblivInitEdges, List.mem_map] at hinit
          cases hinit with | intro v hv => rw [<- hv.2] at hi0; cases hi0
        . cases hstep with
          | intro k hk =>
              rcases hk.2 with (hb | hvar) | hcl
              . simp only [oblivBypassEdges, List.mem_map] at hb
                cases hb with | intro v hv => rw [<- hv.2] at hi0; cases hi0
              . simp only [oblivVarEdges, List.mem_map] at hvar
                cases hvar with
                | intro e1 he1 =>
                    rw [<- he1.2] at hi0
                    rw [<- he1.2]
                    simp only at hi0
                    injection hi0 with hki
                    have hpi : pi i = k := by rw [<- hki, Equiv.apply_symm_apply]
                    rw [hpi]
                    exact oblivLevel_ready n A.numVerts k.val e1.src.val k.isLt e1.src.isLt
              . simp only [oblivCloseEdges] at hcl
                by_cases hk1 : k.val + 1 < n
                . simp only [hk1, dite_true, List.mem_append, List.mem_map, List.mem_flatMap] at hcl
                  rcases hcl with hp | hc
                  . cases hp with | intro v hv => rw [<- hv.2] at hi0; cases hi0
                  . cases hc with | intro w hw =>
                      cases hw.2 with | intro v hv => rw [<- hv.2] at hi0; cases hi0
                . simp only [hk1, dite_false, List.mem_append, List.mem_singleton, List.mem_map] at hcl
                  rcases hcl with rfl | hc
                  . cases hi0
                  . cases hc with | intro w hw => rw [<- hw.2] at hi0; cases hi0
      exact hlayPos e he hi
    . intro _ _ i _
      exact False.elim (hn (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))
  intro e1 e2 he1 he2 i j hi hj
  have h1 := hlay e1 he1 i hi
  have h2 := hlay e2 he2 j hj
  exact And.intro (fun hlt => by omega) (fun heq => by subst heq; omega)

/-- Size bound of `obliviousify A pi`: `size <= 3 * n * A.numVerts + 2`. -/
theorem obliviousify_size_le {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) :
    (obliviousify A pi).size <= 3 * n * A.numVerts + 2 := by
  by_cases hn : 0 < n
  . rw [obliviousify_of_pos hn]; simp [obliviousifyPos, OrderedABP.size]
  . simp [obliviousify, hn, OrderedABP.size]

/-- Width bound of `obliviousify A pi`: every level has at most `2 * A.numVerts` vertices. -/
theorem obliviousify_width_le {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) :
    (obliviousify A pi).width <= 2 * A.numVerts := by
  have hs : 1 <= A.numVerts := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) A.src.isLt)
  apply OrderedABP.width_le_of_forall
  intro ell hell
  by_cases hn : 0 < n
  . rw [obliviousify_of_pos hn] at hell
    rw [obliviousify_of_pos hn]
    simp only [obliviousifyPos] at hell
    simp only [obliviousifyPos, OrderedABP.levelCard]
    let s := A.numVerts
    by_cases h0 : ell = 0
    . subst h0
      have hsub : Finset.univ.filter (fun v : Fin (3 * n * s + 2) => oblivLevel n s v = 0) <=
          {Fin.mk 0 (Nat.zero_lt_succ _)} := by
        intro v hv
        rw [Finset.mem_singleton]
        have hv0 := (Finset.mem_filter.mp hv).2
        apply Fin.ext
        by_cases hvv : v.val = 0
        . exact hvv
        . by_cases hvS : v.val = 3 * n * s + 1
          . simp [oblivLevel, hvS] at hv0
          . simp only [oblivLevel, hvv, hvS, ite_false] at hv0
            by_cases hr : (v.val - 1) % (3 * s) < s
            . simp only [hr, ite_true] at hv0; omega
            . simp only [hr, ite_false] at hv0; omega
      calc (Finset.univ.filter (fun v : Fin (3 * n * s + 2) => oblivLevel n s v = 0)).card
          <= ({Fin.mk 0 (Nat.zero_lt_succ _)} : Finset (Fin (3 * n * s + 2))).card :=
            Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ <= 2 * s := by omega
    . by_cases htop : ell = 2 * n + 1
      . subst htop
        have hsub : Finset.univ.filter (fun v : Fin (3 * n * s + 2) =>
              oblivLevel n s v = 2 * n + 1) <=
            {Fin.mk (3 * n * s + 1) (Nat.lt_succ_self _)} := by
          intro v hv
          rw [Finset.mem_singleton]
          have hv1 := (Finset.mem_filter.mp hv).2
          apply Fin.ext
          by_cases hvS : v.val = 3 * n * s + 1
          . exact hvS
          . by_cases hvv : v.val = 0
            . simp [oblivLevel, hvv] at hv1
            . simp only [oblivLevel, hvv, hvS, ite_false] at hv1
              have hlt : v.val - 1 < n * (3 * s) := by
                have hmul : n * (3 * s) = 3 * n * s := by ring
                omega
              have hq : (v.val - 1) / (3 * s) < n :=
                (Nat.div_lt_iff_lt_mul (by omega : 0 < 3 * s)).mpr hlt
              by_cases hr : (v.val - 1) % (3 * s) < s
              . simp only [hr, ite_true] at hv1; omega
              . simp only [hr, ite_false] at hv1; omega
        calc (Finset.univ.filter (fun v : Fin (3 * n * s + 2) =>
                oblivLevel n s v = 2 * n + 1)).card
            <= ({Fin.mk (3 * n * s + 1) (Nat.lt_succ_self _)} :
                Finset (Fin (3 * n * s + 2))).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
          _ <= 2 * s := by omega
      . let k := (ell - 1) / 2
        have hk : k < n := by omega
        by_cases hpar : ell % 2 = 1
        . let S : Finset (Fin (3 * n * s + 2)) :=
            Finset.univ.image (fun v : Fin s => oblivReadyIdx n s k v.val hk v.isLt)
          have hsub : Finset.univ.filter (fun v : Fin (3 * n * s + 2) =>
                oblivLevel n s v = ell) <= S := by
            intro v hv
            have hvl := (Finset.mem_filter.mp hv).2
            have hvv : Ne v.val 0 := fun hz => by simp [oblivLevel, hz] at hvl; exact h0 hvl.symm
            have hvS : Ne v.val (3 * n * s + 1) := fun htop' => by
              simp [oblivLevel, htop'] at hvl; exact htop hvl.symm
            simp only [oblivLevel, hvv, hvS, ite_false] at hvl
            by_cases hr : (v.val - 1) % (3 * s) < s
            . simp only [hr, ite_true] at hvl
              have hq : (v.val - 1) / (3 * s) = k := by omega
              rw [Finset.mem_image]
              refine Exists.intro (Fin.mk ((v.val - 1) % (3 * s)) hr)
                (And.intro (Finset.mem_univ _) ?_)
              apply Fin.ext
              simp only [oblivReadyIdx]
              have hdiv := Nat.div_add_mod (v.val - 1) (3 * s)
              rw [hq] at hdiv
              have hmul : 3 * s * k = 3 * k * s := by ring
              omega
            . simp only [hr, ite_false] at hvl; omega
          calc (Finset.univ.filter (fun v : Fin (3 * n * s + 2) => oblivLevel n s v = ell)).card
              <= S.card := Finset.card_le_card hsub
            _ <= (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
            _ = s := Fintype.card_fin s
            _ <= 2 * s := by omega
        . let S1 : Finset (Fin (3 * n * s + 2)) :=
            Finset.univ.image (fun v : Fin s => oblivMidReadyIdx n s k v.val hk v.isLt)
          let S2 : Finset (Fin (3 * n * s + 2)) :=
            Finset.univ.image (fun v : Fin s => oblivMidFreshIdx n s k v.val hk v.isLt)
          have hsub : Finset.univ.filter (fun v : Fin (3 * n * s + 2) =>
                oblivLevel n s v = ell) <= Union.union S1 S2 := by
            intro v hv
            have hvl := (Finset.mem_filter.mp hv).2
            have hvv : Ne v.val 0 := fun hz => by simp [oblivLevel, hz] at hvl; exact h0 hvl.symm
            have hvS : Ne v.val (3 * n * s + 1) := fun htop' => by
              simp [oblivLevel, htop'] at hvl; exact htop hvl.symm
            simp only [oblivLevel, hvv, hvS, ite_false] at hvl
            by_cases hr : (v.val - 1) % (3 * s) < s
            . simp only [hr, ite_true] at hvl; omega
            . simp only [hr, ite_false] at hvl
              have hq : (v.val - 1) / (3 * s) = k := by omega
              have hmod_lt : (v.val - 1) % (3 * s) < 3 * s := Nat.mod_lt _ (by omega)
              have hdiv := Nat.div_add_mod (v.val - 1) (3 * s)
              rw [hq] at hdiv
              have hmul : 3 * s * k = 3 * k * s := by ring
              by_cases hr2 : (v.val - 1) % (3 * s) < 2 * s
              . apply Finset.mem_union_left
                rw [Finset.mem_image]
                refine Exists.intro (Fin.mk ((v.val - 1) % (3 * s) - s) (by omega))
                  (And.intro (Finset.mem_univ _) ?_)
                apply Fin.ext; simp only [oblivMidReadyIdx]; omega
              . apply Finset.mem_union_right
                rw [Finset.mem_image]
                refine Exists.intro (Fin.mk ((v.val - 1) % (3 * s) - 2 * s) (by omega))
                  (And.intro (Finset.mem_univ _) ?_)
                apply Fin.ext; simp only [oblivMidFreshIdx]; omega
          calc (Finset.univ.filter (fun v : Fin (3 * n * s + 2) => oblivLevel n s v = ell)).card
              <= (Union.union S1 S2).card := Finset.card_le_card hsub
            _ <= S1.card + S2.card := Finset.card_union_le S1 S2
            _ <= s + s := Nat.add_le_add
                (Nat.le_trans Finset.card_image_le (le_of_eq (Fintype.card_fin s)))
                (Nat.le_trans Finset.card_image_le (le_of_eq (Fintype.card_fin s)))
            _ = 2 * s := by omega
  . rw [obliviousify_of_not_pos hn] at hell
    rw [obliviousify_of_not_pos hn]
    simp only [OrderedABP.levelCard]
    have hsub : Finset.univ.filter (fun v : Fin 2 => v.val = ell) <=
        {Fin.mk ell (Nat.lt_succ_of_le hell)} := by
      intro v hv; rw [Finset.mem_singleton]; exact Fin.ext (Finset.mem_filter.mp hv).2
    calc (Finset.univ.filter (fun v : Fin 2 => v.val = ell)).card
        <= ({Fin.mk ell (Nat.lt_succ_of_le hell)} : Finset (Fin 2)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ <= 2 * A.numVerts := by omega

/-- Helper: filtering a list of constant-labeled edges for a variable yields `[]`. -/
theorem filter_isVar_map_const {alpha F : Type*} {n s : Nat} (i : Fin n)
    (l : List alpha) (srcF dstF : alpha -> Fin s) (cF : alpha -> F) :
    (l.map (fun a => ({ src := srcF a, dst := dstF a, label := .const (cF a) } :
      ABPEdge F n s))).filter (fun e => e.label.isVar i) = [] := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [ABPLabel.isVar]

/-- Helper: length of filtering a `flatMap` equals the sum of filtered lengths. -/
theorem length_filter_flatMap {alpha beta : Type*} (l : List alpha) (g : alpha -> List beta)
    (p : beta -> Bool) :
    ((l.flatMap g).filter p).length = (l.map (fun a => ((g a).filter p).length)).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.filter_append, List.length_append, ih]

/-- Exact read-count preservation of `obliviousify A pi` (Lemma 2). -/
theorem obliviousify_readCount {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (i : Fin n) :
    (obliviousify A pi).readCount i = A.readCount i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [obliviousify_of_pos hn]
  simp only [obliviousifyPos, OrderedABP.readCount, oblivEdgesPos,
    List.filter_append, List.length_append]
  have hinit0 : ((oblivInitEdges hn A).filter (fun e => e.label.isVar i)).length = 0 := by
    rw [oblivInitEdges, filter_isVar_map_const]; rfl
  rw [hinit0, Nat.zero_add, length_filter_flatMap]
  have hsingle : forall k : Fin n,
      (((oblivBypassEdges A k ++ oblivVarEdges A pi k ++ oblivCloseEdges A k).filter
        (fun e => e.label.isVar i)).length) =
      if k = pi i then (A.edges.filter (fun e => e.label.isVar i)).length else 0 := by
    intro k
    simp only [List.filter_append, List.length_append]
    have hb0 : ((oblivBypassEdges A k).filter (fun e => e.label.isVar i)).length = 0 := by
      rw [oblivBypassEdges, filter_isVar_map_const]; rfl
    have hc0 : ((oblivCloseEdges A k).filter (fun e => e.label.isVar i)).length = 0 := by
      simp only [oblivCloseEdges]
      by_cases hk1 : k.val + 1 < n
      . simp only [hk1, dite_true, List.filter_append, List.length_append]
        rw [filter_isVar_map_const, List.length_nil, Nat.zero_add, length_filter_flatMap]
        exact list_sum_map_eq_zero _ _ (fun _ _ => by rw [filter_isVar_map_const]; rfl)
      . simp only [hk1, dite_false, List.filter_append, List.length_append]
        rw [filter_isVar_map_const, List.length_nil, Nat.add_zero]
        simp [ABPLabel.isVar]
    rw [hb0, hc0, Nat.zero_add, Nat.add_zero, oblivVarEdges, List.filter_map, List.length_map]
    by_cases hkeq : k = pi i
    . subst hkeq
      simp only [Equiv.symm_apply_apply, ite_true]
      congr 1
      apply List.filter_eq_self.mpr
      intro e _
      simp [ABPLabel.isVar]
    . have hne : Ne (pi.symm k) i := fun h => hkeq (by rw [<- h, Equiv.apply_symm_apply])
      simp only [hkeq, ite_false]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e _
      simp [ABPLabel.isVar, hne]
  rw [list_sum_map_congr (List.finRange n) _ _ (fun k _ => hsingle k), list_sum_map_finRange]
  rw [Finset.sum_eq_single (pi i)]
  . simp
  . intro k _ hk; simp [hk]
  . intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Exact maximum-read preservation of `obliviousify A pi`. -/
theorem obliviousify_maxRead {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) :
    (obliviousify A pi).maxRead = A.maxRead := by
  simp only [OrderedABP.maxRead]
  congr 1
  funext i acc
  rw [obliviousify_readCount]

/-- Helper for `obliviousify_evalPoly`: incoming sum vanishes on any edge list none of whose
targets equal `dst`. -/
theorem incoming_sum_eq_zero_of_ne {F : Type*} [CommSemiring F] {n s : Nat}
    (l : List (ABPEdge F n s)) (v : Fin s) (f : ABPEdge F n s -> MvPolynomial (Fin n) F)
    (hne : forall e, Membership.mem l e -> Ne e.dst v) :
    (l.map (fun e => if e.dst = v then f e else 0)).sum = 0 :=
  list_sum_map_eq_zero l _ (fun e he => by simp [hne e he])

/-- Exact polynomial preservation of `obliviousify A pi` (Lemma 2). -/
theorem obliviousify_evalPoly {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hord : A.IsPiOrdered pi) :
    (obliviousify A pi).evalPoly = A.evalPoly := by
  by_cases hn : 0 < n
  . rw [obliviousify_of_pos hn]
    let evalB : Nat -> Fin (3 * n * A.numVerts + 2) -> MvPolynomial (Fin n) F :=
      fun t v => (obliviousifyPos hn A pi).evalSteps t (obliviousifyPos hn A pi).src v
    let sinkB : Fin (3 * n * A.numVerts + 2) := Fin.mk (3 * n * A.numVerts + 1) (Nat.lt_succ_self _)
    have hB_succ : forall (t : Nat) (v : Fin (3 * n * A.numVerts + 2)),
        evalB (t + 1) v =
          ((oblivInitEdges hn A).map (fun e =>
            if e.dst = v then evalB t e.src * e.label.toPoly else 0)).sum +
          (((List.finRange n).flatMap (fun k =>
            oblivBypassEdges A k ++ oblivVarEdges A pi k ++ oblivCloseEdges A k)).map (fun e =>
              if e.dst = v then evalB t e.src * e.label.toPoly else 0)).sum := by
      intro t v
      have h1 := (obliviousifyPos hn A pi).evalSteps_succ_right t (obliviousifyPos hn A pi).src v
      change evalB (t + 1) v =
        ((oblivInitEdges hn A ++ (List.finRange n).flatMap (fun k =>
          oblivBypassEdges A k ++ oblivVarEdges A pi k ++ oblivCloseEdges A k)).map
          (fun e => if e.dst = v then evalB t e.src * e.label.toPoly else 0)).sum at h1
      rw [h1, List.map_append, List.sum_append]
    -- Target-level characterizations for each modular edge sub-list of `oblivEdgesPos`:
    have hinit_lvl : forall e, Membership.mem (oblivInitEdges hn A) e ->
        oblivLevel n A.numVerts e.dst = 1 := by
      intro e he
      cases List.mem_map.mp he with
      | intro v hv => rw [<- hv.2]; exact oblivLevel_ready n A.numVerts 0 v.val hn v.isLt
    have hbypass_lvl : forall k e, Membership.mem (oblivBypassEdges A k) e ->
        oblivLevel n A.numVerts e.dst = 2 * k.val + 2 /\
          (e.dst.val - 1) % (3 * A.numVerts) < 2 * A.numVerts := by
      intro k e he
      cases List.mem_map.mp he with
      | intro v hv =>
          rw [<- hv.2]
          refine And.intro (oblivLevel_midReady n A.numVerts k.val v.val k.isLt v.isLt) ?_
          have hsub : 1 + 3 * k.val * A.numVerts + A.numVerts + v.val - 1 =
              (A.numVerts + v.val) + (3 * A.numVerts) * k.val := by ring_nf; omega
          simp only [oblivMidReadyIdx]
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          omega
    have hvar_lvl : forall k e, Membership.mem (oblivVarEdges A pi k) e ->
        oblivLevel n A.numVerts e.dst = 2 * k.val + 2 /\
          2 * A.numVerts <= (e.dst.val - 1) % (3 * A.numVerts) := by
      intro k e he
      cases List.mem_map.mp he with
      | intro e0 he0 =>
          rw [<- he0.2]
          refine And.intro (oblivLevel_midFresh n A.numVerts k.val e0.dst.val k.isLt e0.dst.isLt) ?_
          have hsub : 1 + 3 * k.val * A.numVerts + 2 * A.numVerts + e0.dst.val - 1 =
              (2 * A.numVerts + e0.dst.val) + (3 * A.numVerts) * k.val := by ring_nf; omega
          simp only [oblivMidFreshIdx]
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          omega
    have hclose_lvl : forall k e, Membership.mem (oblivCloseEdges A k) e ->
        oblivLevel n A.numVerts e.dst = 2 * k.val + 3 := by
      intro k e he
      simp only [oblivCloseEdges] at he
      by_cases hk1 : k.val + 1 < n
      . simp only [hk1, dite_true, List.mem_append, List.mem_map, List.mem_flatMap] at he
        rcases he with hp | hc
        . cases hp with | intro v hv =>
            rw [<- hv.2, oblivLevel_ready]; omega
        . cases hc with | intro w hw =>
            cases hw.2 with | intro v hv =>
              rw [<- hv.2, oblivLevel_ready]; omega
      . simp only [hk1, dite_false, List.mem_append, List.mem_singleton, List.mem_map] at he
        have hkn : k.val + 1 = n := by omega
        rcases he with rfl | hc
        . simp [oblivLevel]; omega
        . cases hc with | intro w hw =>
            rw [<- hw.2]; simp [oblivLevel]; omega
    have hne_of_lvl : forall (u v : Fin (3 * n * A.numVerts + 2)),
        Ne (oblivLevel n A.numVerts u) (oblivLevel n A.numVerts v) -> Ne u v :=
      fun _ _ hne heq => hne (congrArg (oblivLevel n A.numVerts) heq)
    -- Step-k mid invariants from step-k ready invariant:
    have hmid_step : forall (k : Nat) (hk : k < n),
        (forall v : Fin A.numVerts,
          evalB (2 * k + 1) (oblivReadyIdx n A.numVerts k v.val hk v.isLt) =
            A.evalSubFilt (edgeAllowed pi k) A.src v) ->
        (forall v : Fin A.numVerts,
          evalB (2 * k + 2) (oblivMidReadyIdx n A.numVerts k v.val hk v.isLt) =
            A.evalSubFilt (edgeAllowed pi k) A.src v) /\
        (forall w : Fin A.numVerts,
          evalB (2 * k + 2) (oblivMidFreshIdx n A.numVerts k w.val hk w.isLt) =
            (A.edges.map (fun e =>
              if e.label.isVar (pi.symm (Fin.mk k hk)) then
                if e.dst = w then
                  A.evalSubFilt (edgeAllowed pi k) A.src e.src *
                    MvPolynomial.X (pi.symm (Fin.mk k hk))
                else 0
              else 0)).sum) := by
      intro k hk hready
      constructor
      . intro v
        let tgt := oblivMidReadyIdx n A.numVerts k v.val hk v.isLt
        have htgt_lvl : oblivLevel n A.numVerts tgt = 2 * k + 2 :=
          oblivLevel_midReady n A.numVerts k v.val hk v.isLt
        have htgt_mod : (tgt.val - 1) % (3 * A.numVerts) < 2 * A.numVerts := by
          have hsub : 1 + 3 * k * A.numVerts + A.numVerts + v.val - 1 =
              (A.numVerts + v.val) + (3 * A.numVerts) * k := by ring_nf; omega
          simp only [tgt, oblivMidReadyIdx]
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hB_succ (2 * k + 1) tgt]
        rw [incoming_sum_eq_zero_of_ne _ tgt _ (fun e he =>
          hne_of_lvl _ _ (by rw [hinit_lvl e he, htgt_lvl]; omega)), zero_add]
        rw [list_sum_map_flatMap, list_sum_map_finRange, Finset.sum_eq_single (Fin.mk k hk)]
        . simp only [List.map_append, List.sum_append]
          rw [incoming_sum_eq_zero_of_ne (oblivVarEdges A pi _) tgt _ (fun e he => fun heq => by
            have hge := (hvar_lvl _ e he).2; rw [heq] at hge; omega)]
          rw [incoming_sum_eq_zero_of_ne (oblivCloseEdges A _) tgt _ (fun e he =>
            hne_of_lvl _ _ (by rw [hclose_lvl _ e he, htgt_lvl]; omega))]
          rw [add_zero, add_zero, oblivBypassEdges, List.map_map, list_sum_map_finRange]
          simp only [Function.comp_def]
          rw [Finset.sum_eq_single v]
          . simp [tgt, ABPLabel.toPoly, hready v]
          . intro v0 _ hv0
            have hne : Ne (oblivMidReadyIdx n A.numVerts k v0.val hk v0.isLt) tgt := fun heq => by
              have hval := congrArg Fin.val heq
              simp only [tgt, oblivMidReadyIdx] at hval
              exact hv0 (Fin.ext (by omega))
            simp [hne]
          . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        . intro k' _ hk'
          have hkne : Ne k'.val k := fun h => hk' (Fin.ext h)
          simp only [List.map_append, List.sum_append]
          rw [incoming_sum_eq_zero_of_ne (oblivBypassEdges A k') tgt _ (fun e he =>
            hne_of_lvl _ _ (by rw [(hbypass_lvl k' e he).1, htgt_lvl]; omega))]
          rw [incoming_sum_eq_zero_of_ne (oblivVarEdges A pi k') tgt _ (fun e he =>
            hne_of_lvl _ _ (by rw [(hvar_lvl k' e he).1, htgt_lvl]; omega))]
          rw [incoming_sum_eq_zero_of_ne (oblivCloseEdges A k') tgt _ (fun e he =>
            hne_of_lvl _ _ (by rw [hclose_lvl k' e he, htgt_lvl]; omega))]
          simp
        . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      . intro w
        let tgt := oblivMidFreshIdx n A.numVerts k w.val hk w.isLt
        have htgt_lvl : oblivLevel n A.numVerts tgt = 2 * k + 2 :=
          oblivLevel_midFresh n A.numVerts k w.val hk w.isLt
        have htgt_mod : 2 * A.numVerts <= (tgt.val - 1) % (3 * A.numVerts) := by
          have hsub : 1 + 3 * k * A.numVerts + 2 * A.numVerts + w.val - 1 =
              (2 * A.numVerts + w.val) + (3 * A.numVerts) * k := by ring_nf; omega
          simp only [tgt, oblivMidFreshIdx]
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hB_succ (2 * k + 1) tgt]
        rw [incoming_sum_eq_zero_of_ne _ tgt _ (fun e he =>
          hne_of_lvl _ _ (by rw [hinit_lvl e he, htgt_lvl]; omega)), zero_add]
        rw [list_sum_map_flatMap, list_sum_map_finRange, Finset.sum_eq_single (Fin.mk k hk)]
        . simp only [List.map_append, List.sum_append]
          rw [incoming_sum_eq_zero_of_ne (oblivBypassEdges A _) tgt _ (fun e he => fun heq => by
            have hlt := (hbypass_lvl _ e he).2; rw [heq] at hlt; omega)]
          rw [incoming_sum_eq_zero_of_ne (oblivCloseEdges A _) tgt _ (fun e he =>
            hne_of_lvl _ _ (by rw [hclose_lvl _ e he, htgt_lvl]; omega))]
          rw [zero_add, add_zero, oblivVarEdges, List.map_map]
          induction A.edges with
          | nil => rfl
          | cons e tl ihe =>
              rw [List.filter_cons, List.map_cons, List.sum_cons]
              by_cases his : e.label.isVar (pi.symm (Fin.mk k hk)) = true
              . rw [his]
                simp only [ite_true]
                rw [List.map_cons, List.sum_cons, ihe]
                congr 1
                dsimp only [Function.comp_apply]
                simp only [ABPLabel.toPoly, hready e.src]
                have hiff : oblivMidFreshIdx n A.numVerts k e.dst.val hk e.dst.isLt = tgt <->
                    e.dst = w := by
                  constructor
                  . intro heq
                    have hval := congrArg Fin.val heq
                    simp only [tgt, oblivMidFreshIdx] at hval
                    exact Fin.ext (by omega)
                  . intro heq; subst heq; rfl
                by_cases hdw : e.dst = w
                . simp [tgt, hdw]
                . have hne_t : Ne (oblivMidFreshIdx n A.numVerts k e.dst.val hk e.dst.isLt) tgt :=
                    fun h => hdw (hiff.mp h)
                  simp [hne_t, hdw]
              . have hisf : e.label.isVar (pi.symm (Fin.mk k hk)) = false :=
                  Bool.eq_false_iff.mpr his
                rw [hisf]
                simp only [Bool.false_eq_true, ite_false, zero_add]
                exact ihe
        . intro k' _ hk'
          have hkne : Ne k'.val k := fun h => hk' (Fin.ext h)
          simp only [List.map_append, List.sum_append]
          rw [incoming_sum_eq_zero_of_ne (oblivBypassEdges A k') tgt _ (fun e he =>
            hne_of_lvl _ _ (by rw [(hbypass_lvl k' e he).1, htgt_lvl]; omega))]
          rw [incoming_sum_eq_zero_of_ne (oblivVarEdges A pi k') tgt _ (fun e he =>
            hne_of_lvl _ _ (by rw [(hvar_lvl k' e he).1, htgt_lvl]; omega))]
          rw [incoming_sum_eq_zero_of_ne (oblivCloseEdges A k') tgt _ (fun e he =>
            hne_of_lvl _ _ (by rw [hclose_lvl k' e he, htgt_lvl]; omega))]
          simp
        . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    -- Ready invariant by induction on `k < n`:
    have hready_all : forall (k : Nat) (hk : k < n) (v : Fin A.numVerts),
        evalB (2 * k + 1) (oblivReadyIdx n A.numVerts k v.val hk v.isLt) =
          A.evalSubFilt (edgeAllowed pi k) A.src v := by
      intro k
      induction k with
      | zero =>
          intro hk v
          let tgt := oblivReadyIdx n A.numVerts 0 v.val hk v.isLt
          have htgt_lvl : oblivLevel n A.numVerts tgt = 1 :=
            oblivLevel_ready n A.numVerts 0 v.val hk v.isLt
          have h0_const : edgeAllowed pi 0 = fun e : ABPEdge F n A.numVerts => e.label.isConst := by
            funext e
            cases e with
            | mk _ _ lab => cases lab <;> simp [edgeAllowed, ABPLabel.isConst]
          rw [h0_const, A.evalSubFilt_const, hB_succ 0 tgt]
          rw [list_sum_map_flatMap]
          rw [list_sum_map_eq_zero (List.finRange n) _ (fun k' _ => by
            simp only [List.map_append, List.sum_append]
            rw [incoming_sum_eq_zero_of_ne (oblivBypassEdges A k') tgt _ (fun e he =>
              hne_of_lvl _ _ (by rw [(hbypass_lvl k' e he).1, htgt_lvl]; omega))]
            rw [incoming_sum_eq_zero_of_ne (oblivVarEdges A pi k') tgt _ (fun e he =>
              hne_of_lvl _ _ (by rw [(hvar_lvl k' e he).1, htgt_lvl]; omega))]
            rw [incoming_sum_eq_zero_of_ne (oblivCloseEdges A k') tgt _ (fun e he =>
              hne_of_lvl _ _ (by rw [hclose_lvl k' e he, htgt_lvl]; omega))]
            simp), add_zero]
          rw [oblivInitEdges, List.map_map, list_sum_map_finRange]
          simp only [Function.comp_def]
          rw [Finset.sum_eq_single v]
          . have he0 : evalB 0 (0 : Fin (3 * n * A.numVerts + 2)) = 1 := by
              change (if (Fin.mk 0 (Nat.zero_lt_succ _) : Fin (3 * n * A.numVerts + 2)) = 0 then
                (1 : MvPolynomial (Fin n) F) else 0) = 1
              simp
            simp [tgt, he0, ABPLabel.toPoly]
          . intro v0 _ hv0
            have hne : Ne (oblivReadyIdx n A.numVerts 0 v0.val hn v0.isLt) tgt := fun heq => by
              have hval := congrArg Fin.val heq
              simp only [tgt, oblivReadyIdx] at hval
              exact hv0 (Fin.ext (by omega))
            simp [hne]
          . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      | succ k ihk =>
          intro hk1 v
          have hk : k < n := Nat.lt_of_succ_lt hk1
          have hmid := hmid_step k hk (ihk hk)
          let tgt := oblivReadyIdx n A.numVerts (k + 1) v.val hk1 v.isLt
          have htgt_lvl : oblivLevel n A.numVerts tgt = 2 * k + 3 := by
            rw [oblivLevel_ready]; omega
          have h2k : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
          rw [h2k, hB_succ (2 * k + 2) tgt]
          rw [incoming_sum_eq_zero_of_ne _ tgt _ (fun e he =>
            hne_of_lvl _ _ (by rw [hinit_lvl e he, htgt_lvl]; omega)), zero_add]
          rw [list_sum_map_flatMap, list_sum_map_finRange, Finset.sum_eq_single (Fin.mk k hk)]
          . simp only [List.map_append, List.sum_append]
            rw [incoming_sum_eq_zero_of_ne (oblivBypassEdges A _) tgt _ (fun e he =>
              hne_of_lvl _ _ (by rw [(hbypass_lvl _ e he).1, htgt_lvl]; omega))]
            rw [incoming_sum_eq_zero_of_ne (oblivVarEdges A pi _) tgt _ (fun e he =>
              hne_of_lvl _ _ (by rw [(hvar_lvl _ e he).1, htgt_lvl]; omega))]
            rw [zero_add, zero_add]
            simp only [oblivCloseEdges, hk1, dite_true, List.map_append, List.sum_append,
              List.map_map, list_sum_map_flatMap, list_sum_map_finRange, Function.comp_def]
            have hpass : Finset.sum Finset.univ (fun v0 : Fin A.numVerts =>
                if oblivReadyIdx n A.numVerts (k + 1) v0.val hk1 v0.isLt = tgt then
                  evalB (2 * k + 2) (oblivMidReadyIdx n A.numVerts k v0.val hk v0.isLt) *
                    (ABPLabel.const (1 : F)).toPoly
                else 0) = A.evalSubFilt (edgeAllowed pi k) A.src v := by
              rw [Finset.sum_eq_single v]
              . simp [tgt, ABPLabel.toPoly, hmid.1 v]
              . intro v0 _ hv0
                have hne : Ne (oblivReadyIdx n A.numVerts (k + 1) v0.val hk1 v0.isLt) tgt :=
                  fun heq => by
                    have hval := congrArg Fin.val heq
                    simp only [tgt, oblivReadyIdx] at hval
                    exact hv0 (Fin.ext (by omega))
                simp [hne]
              . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
            have hconst : Finset.sum Finset.univ (fun w0 : Fin A.numVerts =>
                Finset.sum Finset.univ (fun v0 : Fin A.numVerts =>
                  if oblivReadyIdx n A.numVerts (k + 1) v0.val hk1 v0.isLt = tgt then
                    evalB (2 * k + 2) (oblivMidFreshIdx n A.numVerts k w0.val hk w0.isLt) *
                      (ABPLabel.const (A.constReach w0 v0)).toPoly
                  else 0)) =
                (A.edges.map (fun e =>
                  if e.label.isVar (pi.symm (Fin.mk k hk)) then
                    A.evalSubFilt (edgeAllowed pi k) A.src e.src *
                    MvPolynomial.X (pi.symm (Fin.mk k hk)) *
                    MvPolynomial.C (A.constReach e.dst v)
                  else 0)).sum := by
              trans Finset.sum Finset.univ (fun w0 : Fin A.numVerts =>
                  (A.edges.map (fun e =>
                    if e.label.isVar (pi.symm (Fin.mk k hk)) then
                      if e.dst = w0 then
                        A.evalSubFilt (edgeAllowed pi k) A.src e.src *
                        MvPolynomial.X (pi.symm (Fin.mk k hk)) *
                        MvPolynomial.C (A.constReach w0 v)
                      else 0
                    else 0)).sum)
              . apply Finset.sum_congr rfl
                intro w0 _
                rw [Finset.sum_eq_single v]
                . simp only [tgt, ite_true, ABPLabel.toPoly, hmid.2 w0, list_sum_map_mul]
                  apply list_sum_map_congr
                  intro e _
                  cases e.label.isVar (pi.symm (Fin.mk k hk))
                  . simp
                  . by_cases hdw : e.dst = w0 <;> simp [hdw]
                . intro v0 _ hv0
                  have hne : Ne (oblivReadyIdx n A.numVerts (k + 1) v0.val hk1 v0.isLt) tgt :=
                    fun heq => by
                      have hval := congrArg Fin.val heq
                      simp only [tgt, oblivReadyIdx] at hval
                      exact hv0 (Fin.ext (by omega))
                  simp [hne]
                . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
              . rw [finset_sum_list_sum_map]
                apply list_sum_map_congr
                intro e _
                cases e.label.isVar (pi.symm (Fin.mk k hk))
                . simp
                . simp only [ite_true]
                  rw [Finset.sum_eq_single e.dst]
                  . simp
                  . intro w0 _ hw0
                    have hne : Ne e.dst w0 := fun h => hw0 h.symm
                    simp [hne]
                  . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
            rw [hpass, hconst, <- A.evalSubFilt_allowed_succ pi hord k hk v]
          . intro k' _ hk'
            have hkne : Ne k'.val k := fun h => hk' (Fin.ext h)
            simp only [List.map_append, List.sum_append]
            rw [incoming_sum_eq_zero_of_ne (oblivBypassEdges A k') tgt _ (fun e he =>
              hne_of_lvl _ _ (by rw [(hbypass_lvl k' e he).1, htgt_lvl]; omega))]
            rw [incoming_sum_eq_zero_of_ne (oblivVarEdges A pi k') tgt _ (fun e he =>
              hne_of_lvl _ _ (by rw [(hvar_lvl k' e he).1, htgt_lvl]; omega))]
            rw [incoming_sum_eq_zero_of_ne (oblivCloseEdges A k') tgt _ (fun e he =>
              hne_of_lvl _ _ (by rw [hclose_lvl k' e he, htgt_lvl]; omega))]
            simp
          . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    -- Final sink layer `k = n - 1`:
    let kLast := n - 1
    have hkLast : kLast < n := by omega
    have hkLast_eq : kLast + 1 = n := by omega
    have hmidLast := hmid_step kLast hkLast (hready_all kLast hkLast)
    have hsink_lvl : oblivLevel n A.numVerts sinkB = 2 * kLast + 3 := by
      simp [sinkB, oblivLevel]; omega
    have hevalB_top : (obliviousifyPos hn A pi).evalPoly = evalB ((2 * kLast + 2) + 1) sinkB := by
      have hdepth_eq : 2 * n + 1 = (2 * kLast + 2) + 1 := by omega
      change evalB (2 * n + 1) sinkB = evalB ((2 * kLast + 2) + 1) sinkB
      rw [hdepth_eq]
    rw [hevalB_top, hB_succ (2 * kLast + 2) sinkB]
    rw [incoming_sum_eq_zero_of_ne _ sinkB _ (fun e he =>
      hne_of_lvl _ _ (by rw [hinit_lvl e he, hsink_lvl]; omega)), zero_add]
    rw [list_sum_map_flatMap, list_sum_map_finRange, Finset.sum_eq_single (Fin.mk kLast hkLast)]
    . have hnotlt : Not (kLast + 1 < n) := by omega
      simp only [List.map_append, List.sum_append]
      rw [incoming_sum_eq_zero_of_ne (oblivBypassEdges A _) sinkB _ (fun e he =>
        hne_of_lvl _ _ (by rw [(hbypass_lvl _ e he).1, hsink_lvl]; omega))]
      rw [incoming_sum_eq_zero_of_ne (oblivVarEdges A pi _) sinkB _ (fun e he =>
        hne_of_lvl _ _ (by rw [(hvar_lvl _ e he).1, hsink_lvl]; omega))]
      rw [zero_add, zero_add]
      simp only [oblivCloseEdges, hnotlt, dite_false, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map,
        Function.comp_def, sinkB, ite_true, add_zero, ABPLabel.toPoly, map_one, mul_one,
        hmidLast.1 A.sink]
      have hconstSink : ((List.finRange A.numVerts).map (fun w0 =>
          evalB (2 * kLast + 2) (oblivMidFreshIdx n A.numVerts kLast w0.val hkLast w0.isLt) *
            MvPolynomial.C (A.constReach w0 A.sink))).sum =
          (A.edges.map (fun e =>
            if e.label.isVar (pi.symm (Fin.mk kLast hkLast)) then
              A.evalSubFilt (edgeAllowed pi kLast) A.src e.src *
              MvPolynomial.X (pi.symm (Fin.mk kLast hkLast)) *
              MvPolynomial.C (A.constReach e.dst A.sink)
            else 0)).sum := by
        rw [list_sum_map_finRange]
        trans Finset.sum Finset.univ (fun w0 : Fin A.numVerts =>
            (A.edges.map (fun e =>
              if e.label.isVar (pi.symm (Fin.mk kLast hkLast)) then
                if e.dst = w0 then
                  A.evalSubFilt (edgeAllowed pi kLast) A.src e.src *
                  MvPolynomial.X (pi.symm (Fin.mk kLast hkLast)) *
                  MvPolynomial.C (A.constReach w0 A.sink)
                else 0
              else 0)).sum)
        . apply Finset.sum_congr rfl
          intro w0 _
          rw [hmidLast.2 w0, list_sum_map_mul]
          apply list_sum_map_congr
          intro e _
          cases e.label.isVar (pi.symm (Fin.mk kLast hkLast))
          . simp
          . by_cases hdw : e.dst = w0 <;> simp [hdw]
        . rw [finset_sum_list_sum_map]
          apply list_sum_map_congr
          intro e _
          cases e.label.isVar (pi.symm (Fin.mk kLast hkLast))
          . simp
          . simp only [ite_true]
            rw [Finset.sum_eq_single e.dst]
            . simp
            . intro w0 _ hw0
              have hne : Ne e.dst w0 := fun h => hw0 h.symm
              simp [hne]
            . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hconstSink, <- A.evalSubFilt_allowed_succ pi hord kLast hkLast A.sink, hkLast_eq]
      have hall : edgeAllowed pi n = fun _ : ABPEdge F n A.numVerts => true := by
        funext e
        cases e with
        | mk _ _ lab => cases lab with
          | const _ => rfl
          | var i => simp [edgeAllowed, (pi i).isLt]
      rw [hall]
      exact A.evalPoly_eq_evalSub.symm
    . intro k' _ hk'
      have hkne : Ne k'.val kLast := fun h => hk' (Fin.ext h)
      simp only [List.map_append, List.sum_append]
      rw [incoming_sum_eq_zero_of_ne (oblivBypassEdges A k') sinkB _ (fun e he =>
        hne_of_lvl _ _ (by rw [(hbypass_lvl k' e he).1, hsink_lvl]; omega))]
      rw [incoming_sum_eq_zero_of_ne (oblivVarEdges A pi k') sinkB _ (fun e he =>
        hne_of_lvl _ _ (by rw [(hvar_lvl k' e he).1, hsink_lvl]; omega))]
      rw [incoming_sum_eq_zero_of_ne (oblivCloseEdges A k') sinkB _ (fun e he =>
        hne_of_lvl _ _ (by rw [hclose_lvl k' e he, hsink_lvl]; omega))]
      simp
    . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  . have hn0 : n = 0 := by omega
    subst hn0
    have hconst : A.evalPoly = MvPolynomial.C (A.constReach A.src A.sink) := by
      have hall : (fun _ : ABPEdge F 0 A.numVerts => true) = (fun e => e.label.isConst) := by
        funext e
        cases e.label with
        | const _ => rfl
        | var v => exact Fin.elim0 v
      rw [A.evalPoly_eq_evalSub, OrderedABP.evalSub, hall, A.evalSubFilt_const]
    rw [hconst]
    simp [obliviousify, OrderedABP.evalPoly, OrderedABP.evalSteps, OrderedABP.evalStepsFilt,
      ABPLabel.toPoly]

end Obliviousification


end PNP.JansenQS10OABPCore
