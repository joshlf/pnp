/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Praveen20TransitionTrackingCore

/-!
# Dependency Trees, Finite Combinators, and Extension Invariance (Praveen 2020)

Formalizes the finite-enumeration combinators and the first half of Section 4.3 / Appendix C.3
(`Definitions 21-24` and `Lemma 25`) of:
- M. Praveen, *"What You Must Remember When Transforming Datawords"*, *FSTTCS 2020* (*LIPIcs*
  Vol. 182, pp. 55:1-55:14, `doi:10.4230/LIPIcs.FSTTCS.2020.55`) and full version
  `arXiv:2005.02596v2`.

## Main Contents

1. **Zero-Mathlib Finite-Enumeration Combinators:**
   - `FiniteAlpha` instances for `Bool`, `Fin n`, `Option`, `Prod`, `Sum`, finite functions
     `Fin n -> alpha`, bounded-length lists, and decidable subtypes, plus `DecidableEq` on
     finite functions `Fin n -> alpha`.
2. **Node-ID Dependency Trees and Extension (`Definitions 21-24`, `Lemma 25`):**
   - `DTree K B` indexed by explicit node IDs `Fin (3 * K + 1)` so shortening bypasses
     single-child internal nodes without path-name collisions and guarantees depth `<= K`
     (`<= K + 1` nodes) even at `K = 1`.
   - `urDTree` (`Definition 22`), `DTreeComplete` (`Definition 23`), copylessness of unrolling
     (`count_urDTree_blocks_le_one`), `extendDTree` (`Definition 24`, `extendDTree_wf_and_ur`),
     transparent non-right skeleton extraction (`skelOfAll`, `skelOfAll_wf_and_concretize`), and
     `lemma25_extend_complete`.
-/

set_option autoImplicit false

namespace PNP.Praveen20

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Zero-Mathlib Finite-Enumeration Combinators -/

section FiniteCombinators

/-- Prepend a head value `a` onto a finite function `g : Fin n -> alpha`. -/
def finCons {n : Nat} {alpha : Type} (a : alpha) (g : Fin n -> alpha) : Fin (n + 1) -> alpha :=
  fun i => match i with
    | Fin.mk 0 _ => a
    | Fin.mk (k + 1) hk => g (Fin.mk k (Nat.lt_of_succ_lt_succ hk))

/-- Tail of a finite function `f : Fin (n + 1) -> alpha`. -/
def finTail {n : Nat} {alpha : Type} (f : Fin (n + 1) -> alpha) : Fin n -> alpha :=
  fun k => f (Fin.mk (k.val + 1) (Nat.succ_lt_succ k.isLt))

/-- Reconstructing `f : Fin (n + 1) -> alpha` from its head and tail. -/
theorem finCons_eta {n : Nat} {alpha : Type} (f : Fin (n + 1) -> alpha) :
    finCons (f (Fin.mk 0 (Nat.zero_lt_succ n))) (finTail f) = f := by
  funext i
  cases i with | mk v hv =>
  cases v with
  | zero => rfl
  | succ k => rfl

/-- Injectivity of `finCons`. -/
theorem finCons_inj {n : Nat} {alpha : Type} {a1 a2 : alpha} {g1 g2 : Fin n -> alpha}
    (h : finCons a1 g1 = finCons a2 g2) : a1 = a2 /\ g1 = g2 := by
  constructor
  . exact congrFun h (Fin.mk 0 (Nat.zero_lt_succ n))
  . funext k
    exact congrFun h (Fin.mk (k.val + 1) (Nat.succ_lt_succ k.isLt))

-- Decidable equality on functions out of `Fin n`.
instance instDecidableEqFinFun {n : Nat} {alpha : Type} [DecidableEq alpha] :
    DecidableEq (Fin n -> alpha) := fun f g =>
  if h : (List.finRange n).all (fun i => decide (f i = g i)) = true then
    isTrue (by
      funext i
      have hi := List.all_eq_true.mp h i (List.mem_finRange i)
      exact decide_eq_true_eq.mp hi)
  else
    isFalse (fun heq => by
      apply h
      refine List.all_eq_true.mpr (fun i _ => ?_)
      simp [heq])

-- `FiniteAlpha` instance for `Bool`.
instance instFiniteAlphaBool : FiniteAlpha Bool where
  elems := [false, true]
  elems_nodup := by decide
  mem_elems := fun b => by cases b <;> simp [LMem]

-- `FiniteAlpha` instance for `Fin n`.
instance instFiniteAlphaFin (n : Nat) : FiniteAlpha (Fin n) where
  elems := List.finRange n
  elems_nodup := List.nodup_finRange n
  mem_elems := List.mem_finRange

-- `FiniteAlpha` instance for `Option alpha`.
instance instFiniteAlphaOption {alpha : Type} [FiniteAlpha alpha] : FiniteAlpha (Option alpha) where
  elems := none :: (FiniteAlpha.elems (alpha := alpha)).map some
  elems_nodup := by
    refine List.nodup_cons.mpr (And.intro ?_ ?_)
    . intro hm
      cases List.mem_map.mp hm with | intro _ hx => cases hx.2
    . exact nodup_map_of_inj_on some _ FiniteAlpha.elems_nodup (fun _ _ _ _ h => Option.some.inj h)
  mem_elems := fun o => by
    cases o with
    | none => exact List.mem_cons_self ..
    | some a =>
        exact List.mem_cons_of_mem _
          (List.mem_map.mpr (Exists.intro a (And.intro (FiniteAlpha.mem_elems a) rfl)))

-- `FiniteAlpha` instance for `Prod alpha beta`.
instance instFiniteAlphaProd {alpha beta : Type} [FiniteAlpha alpha] [FiniteAlpha beta] :
    FiniteAlpha (Prod alpha beta) where
  elems := (FiniteAlpha.elems (alpha := alpha)).flatMap (fun a =>
    (FiniteAlpha.elems (alpha := beta)).map (fun b => (a, b)))
  elems_nodup := by
    refine nodup_flatMap_of_disjoint FiniteAlpha.elems_nodup (fun a _ => ?_) ?_
    . exact nodup_map_of_inj_on _ _ FiniteAlpha.elems_nodup
        (fun _ _ _ _ h => (Prod.mk.inj h).2)
    . intro a1 a2 p _ _ hne hm1 hm2
      cases List.mem_map.mp hm1 with | intro b1 hb1 =>
      cases List.mem_map.mp hm2 with | intro b2 hb2 =>
      exact hne (Prod.mk.inj (hb1.2.trans hb2.2.symm)).1
  mem_elems := fun p => by
    cases p with | mk a b =>
    simp only [LMem, List.mem_flatMap, List.mem_map]
    exact Exists.intro a (And.intro (FiniteAlpha.mem_elems a)
      (Exists.intro b (And.intro (FiniteAlpha.mem_elems b) rfl)))

-- `FiniteAlpha` instance for `Sum alpha beta`.
instance instFiniteAlphaSum {alpha beta : Type} [FiniteAlpha alpha] [FiniteAlpha beta] :
    FiniteAlpha (Sum alpha beta) where
  elems := (FiniteAlpha.elems (alpha := alpha)).map Sum.inl ++
    (FiniteAlpha.elems (alpha := beta)).map Sum.inr
  elems_nodup := by
    refine List.nodup_append.mpr (And.intro ?_ (And.intro ?_ ?_))
    . exact nodup_map_of_inj_on Sum.inl _ FiniteAlpha.elems_nodup (fun _ _ _ _ h => Sum.inl.inj h)
    . exact nodup_map_of_inj_on Sum.inr _ FiniteAlpha.elems_nodup (fun _ _ _ _ h => Sum.inr.inj h)
    . intro x hx y hy heq
      cases List.mem_map.mp hx with | intro a ha =>
      cases List.mem_map.mp hy with | intro b hb =>
      rw [<- ha.2, <- hb.2] at heq; cases heq
  mem_elems := fun s => by
    cases s with
    | inl a =>
        exact List.mem_append.mpr
          (Or.inl (List.mem_map.mpr (Exists.intro a (And.intro (FiniteAlpha.mem_elems a) rfl))))
    | inr b =>
        exact List.mem_append.mpr
          (Or.inr (List.mem_map.mpr (Exists.intro b (And.intro (FiniteAlpha.mem_elems b) rfl))))

/-- Enumerate all functions `Fin n -> alpha` using a complete duplicate-free list `xs`. -/
def allFinFuns {alpha : Type} (xs : List alpha) : (n : Nat) -> List (Fin n -> alpha)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allFinFuns xs n).flatMap (fun g => xs.map (fun a => finCons a g))

/-- `allFinFuns xs n` has no duplicates whenever `xs.Nodup`. -/
theorem allFinFuns_nodup {alpha : Type} {xs : List alpha} (hnd : xs.Nodup) :
    forall n : Nat, (allFinFuns xs n).Nodup
  | 0 => List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)
  | n + 1 => by
      refine nodup_flatMap_of_disjoint (allFinFuns_nodup hnd n) (fun g _ => ?_) ?_
      . exact nodup_map_of_inj_on _ _ hnd (fun _ _ _ _ h => (finCons_inj h).1)
      . intro g1 g2 f _ _ hne hm1 hm2
        cases List.mem_map.mp hm1 with | intro a1 ha1 =>
        cases List.mem_map.mp hm2 with | intro a2 ha2 =>
        exact hne (finCons_inj (ha1.2.trans ha2.2.symm)).2

/-- Every function `f : Fin n -> alpha` belongs to `allFinFuns xs n` when `xs` covers `alpha`. -/
theorem mem_allFinFuns {alpha : Type} {xs : List alpha} (hcov : forall a : alpha, LMem a xs) :
    forall (n : Nat) (f : Fin n -> alpha), LMem f (allFinFuns xs n)
  | 0, f => by
      simp only [allFinFuns, LMem, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | n + 1, f => by
      simp only [allFinFuns, LMem, List.mem_flatMap, List.mem_map]
      refine Exists.intro (finTail f) (And.intro (mem_allFinFuns hcov n (finTail f)) ?_)
      exact Exists.intro (f (Fin.mk 0 (Nat.zero_lt_succ n)))
        (And.intro (hcov _) (finCons_eta f))

-- `FiniteAlpha` instance for finite functions `Fin n -> alpha`.
instance instFiniteAlphaFinFun {n : Nat} {alpha : Type} [FiniteAlpha alpha] :
    FiniteAlpha (Fin n -> alpha) where
  elems := allFinFuns (FiniteAlpha.elems (alpha := alpha)) n
  elems_nodup := allFinFuns_nodup FiniteAlpha.elems_nodup n
  mem_elems := mem_allFinFuns FiniteAlpha.mem_elems n

/-- Enumerate all lists of length `<= L` over `xs`. -/
def allBoundedLists {alpha : Type} (xs : List alpha) :
    (L : Nat) -> List { ys : List alpha // ys.length <= L }
  | 0 => [Subtype.mk [] (Nat.le_refl 0)]
  | L + 1 =>
      Subtype.mk [] (Nat.zero_le (L + 1)) ::
        (allBoundedLists xs L).flatMap (fun s =>
          xs.map (fun a => Subtype.mk (a :: s.val) (Nat.succ_le_succ s.property)))

/-- `allBoundedLists xs L` has no duplicates whenever `xs.Nodup`. -/
theorem allBoundedLists_nodup {alpha : Type} {xs : List alpha} (hnd : xs.Nodup) :
    forall L : Nat, (allBoundedLists xs L).Nodup
  | 0 => List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)
  | L + 1 => by
      simp only [allBoundedLists]
      refine List.nodup_cons.mpr (And.intro ?_ ?_)
      . intro hm
        simp only [List.mem_flatMap, List.mem_map] at hm
        cases hm with | intro s hs =>
        cases hs.2 with | intro a ha =>
        have hv := congrArg Subtype.val ha.2
        cases hv
      . refine nodup_flatMap_of_disjoint (allBoundedLists_nodup hnd L) (fun s _ => ?_) ?_
        . refine nodup_map_of_inj_on _ _ hnd (fun a1 a2 _ _ h => ?_)
          have hv := congrArg Subtype.val h
          exact (List.cons.inj hv).1
        . intro s1 s2 y _ _ hne hm1 hm2
          cases List.mem_map.mp hm1 with | intro a1 ha1 =>
          cases List.mem_map.mp hm2 with | intro a2 ha2 =>
          have hv := congrArg Subtype.val (ha1.2.trans ha2.2.symm)
          exact hne (Subtype.ext (List.cons.inj hv).2)

/-- Every bounded list belongs to `allBoundedLists xs L` when `xs` covers `alpha`. -/
theorem mem_allBoundedLists {alpha : Type} {xs : List alpha} (hcov : forall a : alpha, LMem a xs) :
    forall (L : Nat) (s : { ys : List alpha // ys.length <= L }), LMem s (allBoundedLists xs L)
  | 0, Subtype.mk [] _ => by simp [allBoundedLists, LMem]
  | 0, Subtype.mk (_ :: _) h => by simp at h
  | L + 1, Subtype.mk [] _ => by simp [allBoundedLists, LMem]
  | L + 1, Subtype.mk (a :: ys) h => by
      simp only [allBoundedLists, LMem, List.mem_cons, List.mem_flatMap, List.mem_map]
      refine Or.inr (Exists.intro (Subtype.mk ys (Nat.le_of_succ_le_succ h))
        (And.intro (mem_allBoundedLists hcov L _) ?_))
      exact Exists.intro a (And.intro (hcov a) rfl)

-- `FiniteAlpha` instance for bounded-length lists `{ ys : List alpha // ys.length <= L }`.
instance instFiniteAlphaBoundedList {alpha : Type} {L : Nat} [FiniteAlpha alpha] :
    FiniteAlpha { ys : List alpha // ys.length <= L } where
  elems := allBoundedLists (FiniteAlpha.elems (alpha := alpha)) L
  elems_nodup := allBoundedLists_nodup FiniteAlpha.elems_nodup L
  mem_elems := mem_allBoundedLists FiniteAlpha.mem_elems L

/-- Construct a `FiniteAlpha` instance on a decidable Boolean subtype `{ x : alpha // p x = true }`. -/
@[instance_reducible] def finiteAlphaSubtype {alpha : Type} [FiniteAlpha alpha] (p : alpha -> Bool) :
    FiniteAlpha { x : alpha // p x = true } where
  elems := (FiniteAlpha.elems (alpha := alpha)).filterMap (fun a =>
    if h : p a = true then some (Subtype.mk a h) else none)
  elems_nodup := by
    suffices h : forall xs : List alpha, xs.Nodup ->
        (xs.filterMap (fun a => if h : p a = true then some (Subtype.mk a h) else none)).Nodup from
      h FiniteAlpha.elems FiniteAlpha.elems_nodup
    intro xs hxs
    induction xs with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
        have hnd := List.nodup_cons.mp hxs
        simp only [List.filterMap_cons]
        by_cases hp : p a = true
        . simp only [hp, dite_true]
          refine List.nodup_cons.mpr (And.intro ?_ (ih hnd.2))
          intro hm
          cases List.mem_filterMap.mp hm with | intro b hb =>
          by_cases hpb : p b = true
          . simp only [hpb, dite_true, Option.some.injEq] at hb
            have hv : b = a := congrArg Subtype.val hb.2
            exact hnd.1 (by rw [<- hv]; exact hb.1)
          . simp only [hpb] at hb; cases hb.2
        . simp only [hp]; exact ih hnd.2
  mem_elems := fun s => by
    simp only [LMem, List.mem_filterMap]
    refine Exists.intro s.val (And.intro (FiniteAlpha.mem_elems s.val) ?_)
    simp only [s.property, dite_true]

/-- Transport `FiniteAlpha` along an injective surjection (bijection) `toFun` / `invFun`. -/
@[instance_reducible] def finiteAlphaOfBij {alpha beta : Type} [FiniteAlpha alpha]
    (toFun : alpha -> beta) (invFun : beta -> alpha)
    (hleft : forall a, invFun (toFun a) = a) (hright : forall b, toFun (invFun b) = b) :
    FiniteAlpha beta where
  elems := (FiniteAlpha.elems (alpha := alpha)).map toFun
  elems_nodup := nodup_map_of_inj_on toFun _ FiniteAlpha.elems_nodup (fun x y _ _ h => by
    have := congrArg invFun h; rwa [hleft, hleft] at this)
  mem_elems := fun b =>
    List.mem_map.mpr (Exists.intro (invFun b) (And.intro (FiniteAlpha.mem_elems _) (hright b)))

end FiniteCombinators

/-! ## Section 2: Node-ID Dependency Trees (`Definitions 21-28`, `Lemmas 25, 27, 30`, `Prop 29`) -/

section DependencyTrees

/-- Data word variable identifier `(nid, slot)` in `Construction 31`, using explicit node IDs
    `Fin (3 * K + 1)` and per-node slots `Fin (B * B + B)`. -/
abbrev DVar (K B : Nat) : Type := Prod (Fin (3 * K + 1)) (Fin (B * B + B))

/-- Atom inside a dependency tree block description `bl(u, i)`: either a data word variable
    `DVar K B` or a parent block reference `P_j` (`j : Fin B`). -/
inductive DAtom (K B : Nat) : Type where
  -- Data word variable `(nid, slot)`.
  | var (x : DVar K B)
  -- Parent left-block reference `P_j`.
  | pref (j : Fin B)
  deriving DecidableEq, Repr

-- `FiniteAlpha` instance for `DAtom K B`.
instance instFiniteAlphaDAtom (K B : Nat) : FiniteAlpha (DAtom K B) :=
  finiteAlphaOfBij
    (fun s : Sum (DVar K B) (Fin B) => match s with | .inl x => .var x | .inr j => .pref j)
    (fun a : DAtom K B => match a with | .var x => .inl x | .pref j => .inr j)
    (fun s => by cases s <;> rfl)
    (fun a => by cases a <;> rfl)

/-- Canonical root node ID (`0 : Fin (3 * K + 1)`). -/
def rootNode (K : Nat) : Fin (3 * K + 1) := Fin.mk 0 (Nat.zero_lt_succ (3 * K))

/-- Dependency tree `T` (`Definition 21`) represented as a parent-pointer table on explicit
    node IDs `Fin (3 * K + 1)`. -/
structure DTree (K B : Nat) where
  -- Whether node ID `u` is currently present in `T`.
  active : Fin (3 * K + 1) -> Bool
  -- Parent pointer (`none` for root and inactive IDs).
  parent : Fin (3 * K + 1) -> Option (Fin (3 * K + 1))
  -- Suffix-class label for leaf nodes (`none` for root, internal, and inactive nodes).
  leafCls : Fin (3 * K + 1) -> Option (Fin K)
  -- Block description `bl(u, i)` for each node `u` and block index `i : Fin B`.
  bl : Fin (3 * K + 1) -> Fin B -> List (DAtom K B)

/-- Trivial initial dependency tree `T_bot` containing only the root node `0`. -/
def emptyDTree (K B : Nat) : DTree K B where
  active := fun u => u == rootNode K
  parent := fun _ => none
  leafCls := fun _ => none
  bl := fun _ _ => []

/-- Check whether `u` reaches `rootNode K` within at most `n` parent steps. -/
def reachesRoot {K : Nat} (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1))) :
    Nat -> Fin (3 * K + 1) -> Bool
  | 0, u => u == rootNode K
  | n + 1, u =>
      if u == rootNode K then true
      else match par u with
        | none => false
        | some p => reachesRoot par n p

/-- Monotonicity of `reachesRoot` in the step budget `n`. -/
theorem reachesRoot_mono {K : Nat} (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1)))
    {n m : Nat} (hle : n <= m) {u : Fin (3 * K + 1)} (h : reachesRoot par n u = true) :
    reachesRoot par m u = true := by
  induction n generalizing m u with
  | zero =>
      have hu : u = rootNode K := beq_iff_eq.mp h
      subst hu
      cases m with
      | zero => exact h
      | succ m' => simp [reachesRoot]
  | succ n ih =>
      cases m with
      | zero => omega
      | succ m' =>
          simp only [reachesRoot] at h
          simp only [reachesRoot]
          by_cases hu : (u == rootNode K) = true
          . simp [hu]
          . simp only [hu, Bool.false_eq_true, ite_false] at h
            simp only [hu, Bool.false_eq_true, ite_false]
            cases hp : par u with
            | none => rw [hp] at h; cases h
            | some p =>
                rw [hp] at h
                exact ih (Nat.le_of_succ_le_succ hle) h

/-- Active children of node `u` in `T`. -/
def dtreeChildren {K B : Nat} (T : DTree K B) (u : Fin (3 * K + 1)) : List (Fin (3 * K + 1)) :=
  (List.finRange (3 * K + 1)).filter (fun v => T.active v && (T.parent v == some u))

/-- Active nodes of `T`. -/
def dtreeActiveNodes {K B : Nat} (T : DTree K B) : List (Fin (3 * K + 1)) :=
  (List.finRange (3 * K + 1)).filter (fun v => T.active v)

/-- Count occurrences of variable `x` in one atom list `mu`. -/
def countDVar {K B : Nat} (x : DVar K B) (mu : List (DAtom K B)) : Nat :=
  (mu.filter (fun a => match a with | .var y => y == x | .pref _ => false)).length

/-- Count occurrences of parent reference `j` in one atom list `mu`. -/
def countDPref {K B : Nat} (j : Fin B) (mu : List (DAtom K B)) : Nat :=
  (mu.filter (fun a => match a with | .pref k => k == j | .var _ => false)).length

/-- Total occurrences of variable `x` across all block descriptions of node `u`. -/
def countDVarNode {K B : Nat} (x : DVar K B) (blU : Fin B -> List (DAtom K B)) : Nat :=
  (List.finRange B).foldl (fun acc i => acc + countDVar x (blU i)) 0

/-- Total occurrences of parent reference `j` across all block descriptions of node `u`. -/
def countDPrefNode {K B : Nat} (j : Fin B) (blU : Fin B -> List (DAtom K B)) : Nat :=
  (List.finRange B).foldl (fun acc i => acc + countDPref j (blU i)) 0

/-- Total occurrences of variable `x` globally across all active nodes and block indices of `T`. -/
def countDVarTree {K B : Nat} (T : DTree K B) (x : DVar K B) : Nat :=
  (List.finRange (3 * K + 1)).foldl
    (fun acc u => acc + if T.active u then countDVarNode x (T.bl u) else 0) 0

/-- Check whether `T` is the trivial empty tree (`active u <-> u = root`, all fields empty). -/
def isEmptyDTree {K B : Nat} (T : DTree K B) : Prop :=
  T.active (rootNode K) = true /\
  (forall u, Not (u = rootNode K) -> T.active u = false) /\
  (forall u, T.parent u = none /\ T.leafCls u = none /\ forall i, T.bl u i = [])

/-- Well-formedness invariant `DTreeWF` for intermediate and reduced dependency trees. -/
def DTreeWF {K B : Nat} (T : DTree K B) : Prop :=
  T.active (rootNode K) = true /\
  T.parent (rootNode K) = none /\
  T.leafCls (rootNode K) = none /\
  (forall i, T.bl (rootNode K) i = []) /\
  (forall u, T.active u = false ->
    T.parent u = none /\ T.leafCls u = none /\ forall i, T.bl u i = []) /\
  (forall u, T.active u = true -> Not (u = rootNode K) ->
    Exists fun p => T.parent u = some p /\ T.active p = true) /\
  (forall u, T.active u = true -> reachesRoot T.parent (3 * K) u = true) /\
  (isEmptyDTree T \/
    ((forall c : Fin K, Exists fun u => T.active u = true /\ T.leafCls u = some c /\
        forall v, T.active v = true -> T.leafCls v = some c -> v = u) /\
     (forall u, T.active u = true -> Not (u = rootNode K) ->
        ((T.leafCls u).isSome = true <-> dtreeChildren T u = [])))) /\
  (forall x : DVar K B, countDVarTree T x <= 1) /\
  (forall u, T.active u = true -> forall j : Fin B, countDPrefNode j (T.bl u) <= 1)

/-- Reduced dependency tree predicate (`Definition 21` with node-ID depth bound `<= K`). -/
def IsReducedDTree {K B : Nat} (T : DTree K B) : Prop :=
  DTreeWF T /\
  (dtreeActiveNodes T).length <= 2 * K /\
  (forall u, T.active u = true -> reachesRoot T.parent K u = true) /\
  (forall u i a, LMem a (T.bl u i) ->
    match a with | .var x => x.1 = u | .pref _ => True) /\
  (forall u i, (T.bl u i).length <= 2 * B + 1)

/-- Fuel-bounded unrolling `ur` (`Definition 22`) of an atom list from node `u`. -/
def urFuel {K B : Nat} (T : DTree K B) : Nat -> Fin (3 * K + 1) -> List (DAtom K B) -> List (DVar K B)
  | 0, _, mu => mu.filterMap (fun a => match a with | .var x => some x | .pref _ => none)
  | n + 1, u, mu =>
      mu.flatMap (fun a => match a with
        | .var x => [x]
        | .pref j =>
            match T.parent u with
            | none => []
            | some p => urFuel T n p (T.bl p j))

/-- Unrolling function `ur(u, mu)` (`Definition 22`) with sufficient fuel `3 * K + 1`. -/
def urDTree {K B : Nat} (T : DTree K B) (u : Fin (3 * K + 1)) (mu : List (DAtom K B)) :
    List (DVar K B) :=
  urFuel T (3 * K + 1) u mu

/-- `urFuel` distributes over list append. -/
theorem urFuel_append {K B : Nat} (T : DTree K B) (n : Nat) (u : Fin (3 * K + 1))
    (mu1 mu2 : List (DAtom K B)) :
    urFuel T n u (mu1 ++ mu2) = urFuel T n u mu1 ++ urFuel T n u mu2 := by
  cases n with
  | zero => simp [urFuel, List.filterMap_append]
  | succ n => simp [urFuel, List.flatMap_append]

/-- Once `n` exceeds the distance from `u` to the root (`reachesRoot T.parent d u = true`),
    `urFuel T n u mu` is independent of `n`. -/
theorem urFuel_eq_of_reachesRoot {K B : Nat} (T : DTree K B)
    (hroot : T.parent (rootNode K) = none) :
    forall (d : Nat) (u : Fin (3 * K + 1)), reachesRoot T.parent d u = true ->
      forall (n1 n2 : Nat), d < n1 -> d < n2 ->
      forall mu : List (DAtom K B), urFuel T n1 u mu = urFuel T n2 u mu := by
  intro d
  induction d with
  | zero =>
      intro u hu n1 n2 hn1 hn2 mu
      have hru : u = rootNode K := beq_iff_eq.mp hu
      subst hru
      cases n1 with
      | zero => omega
      | succ k1 =>
          cases n2 with
          | zero => omega
          | succ k2 =>
              simp only [urFuel, hroot]
  | succ d ih =>
      intro u hu n1 n2 hn1 hn2 mu
      cases n1 with
      | zero => omega
      | succ k1 =>
          cases n2 with
          | zero => omega
          | succ k2 =>
              simp only [reachesRoot] at hu
              by_cases hru : (u == rootNode K) = true
              . have heq : u = rootNode K := beq_iff_eq.mp hru
                subst heq
                simp only [urFuel, hroot]
              . simp only [hru, Bool.false_eq_true, ite_false] at hu
                cases hp : T.parent u with
                | none => rw [hp] at hu; cases hu
                | some p =>
                    rw [hp] at hu
                    simp only [urFuel, hp]
                    congr 1; funext a
                    cases a with
                    | var x => rfl
                    | pref j => exact ih p hu k1 k2 (by omega) (by omega) (T.bl p j)

/-- Unrolling a single variable atom yields `[x]`. -/
theorem urDTree_var {K B : Nat} (T : DTree K B) (u : Fin (3 * K + 1)) (x : DVar K B) :
    urDTree T u [.var x] = [x] := by
  simp [urDTree, urFuel]

/-- Unrolling distributes over append. -/
theorem urDTree_append {K B : Nat} (T : DTree K B) (u : Fin (3 * K + 1))
    (mu1 mu2 : List (DAtom K B)) :
    urDTree T u (mu1 ++ mu2) = urDTree T u mu1 ++ urDTree T u mu2 :=
  urFuel_append T (3 * K + 1) u mu1 mu2

/-- Unrolling a parent reference `P_j` from `u` with `T.parent u = some p` and bounded root
    distance equals `urDTree T p (T.bl p j)`. -/
theorem urDTree_pref {K B : Nat} (T : DTree K B)
    (hroot : T.parent (rootNode K) = none)
    {u p : Fin (3 * K + 1)} (hp : T.parent u = some p)
    (hreach : reachesRoot T.parent (3 * K) u = true) (j : Fin B) :
    urDTree T u [.pref j] = urDTree T p (T.bl p j) := by
  have hne_r : Not (u = rootNode K) := fun h => by rw [h, hroot] at hp; cases hp
  have hreach_p : reachesRoot T.parent (3 * K - 1) p = true := by
    cases h3 : 3 * K with
    | zero =>
        rw [h3] at hreach
        exact absurd (beq_iff_eq.mp hreach) hne_r
    | succ m =>
        rw [h3] at hreach
        simp only [reachesRoot, beq_eq_false_iff_ne.mpr hne_r, Bool.false_eq_true, ite_false, hp] at hreach
        simpa [h3] using hreach
  unfold urDTree
  simp only [urFuel, hp, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hlt1 : 3 * K - 1 < 3 * K := by
    cases h3 : 3 * K with
    | zero =>
        rw [h3] at hreach
        exact absurd (beq_iff_eq.mp hreach) hne_r
    | succ m => omega
  exact urFuel_eq_of_reachesRoot T hroot (3 * K - 1) p hreach_p (3 * K) (3 * K + 1) hlt1 (by omega) _

/-- Evaluate a sequence of data word variables under a valuation `val`. -/
def evalDVars {X Gamma D : Type} (valVar : X -> OriginWord Gamma D)
    (xs : List X) : OriginWord Gamma D :=
  (xs.map valVar).flatten

/-- `evalDVars` distributes over append. -/
theorem evalDVars_append {X Gamma D : Type} (valVar : X -> OriginWord Gamma D)
    (xs ys : List X) :
    evalDVars valVar (xs ++ ys) = evalDVars valVar xs ++ evalDVars valVar ys := by
  simp [evalDVars, List.map_append, List.flatten_append]

/-- `Definition 23` (Completeness of `(T, valVar)` for a prefix `u`): for `u = []`, `T` is empty;
    for `u != []`, every suffix class `c : Fin K` has a leaf `theta` in `T` whose unrolled block
    descriptions evaluate to the left blocks of `f(u | E(u)^{-1}(CS.reps[c])_bar)`. -/
def DTreeComplete {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (B : Nat)
    (T : DTree CS.reps.length B) (valVar : DVar CS.reps.length B -> OriginWord Gamma D)
    (u : Dataword Sigma D) : Prop :=
  DTreeWF T /\
  ((u = [] /\ isEmptyDTree T) \/
   (Not (u = []) /\
     forall c : Fin CS.reps.length, Exists fun theta : Fin (3 * CS.reps.length + 1) =>
       T.active theta = true /\ T.leafCls theta = some c /\
       forall i : Fin B,
         evalDVars valVar (urDTree T theta (T.bl theta i)) =
           (concreteOriginBlocks (fOutR f u (permWord (E.perm u).symm CS.reps[c]))).getD i.val []))

/-- Helper: `foldl` linear-accumulation identity. -/
theorem foldl_add_init {alpha : Type} (g : alpha -> Nat) (xs : List alpha) (init : Nat) :
    xs.foldl (fun acc a => acc + g a) init = init + xs.foldl (fun acc a => acc + g a) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + g a), ih (g a), Nat.add_assoc]

/-- Helper: if `g a <= h a` for all `a in xs`, then their `foldl` sums compare. -/
theorem foldl_add_le {alpha : Type} (g h : alpha -> Nat) (xs : List alpha)
    (hle : forall a, LMem a xs -> g a <= h a) :
    xs.foldl (fun acc a => acc + g a) 0 <= xs.foldl (fun acc a => acc + h a) 0 := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init g xs (g a), foldl_add_init h xs (h a)]
      exact Nat.add_le_add (hle a (List.mem_cons_self ..))
        (ih (fun b hb => hle b (List.mem_cons_of_mem _ hb)))

/-- Helper: `foldl` of a pointwise sum equals sum of `foldl`s. -/
theorem foldl_add_distrib {alpha : Type} (g h : alpha -> Nat) (xs : List alpha) :
    xs.foldl (fun acc a => acc + (g a + h a)) 0 =
      xs.foldl (fun acc a => acc + g a) 0 + xs.foldl (fun acc a => acc + h a) 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init (fun x => g x + h x) xs (g a + h a),
          foldl_add_init g xs (g a), foldl_add_init h xs (h a), ih]
      omega

/-- Helper: `foldl` of a constant multiple `c * g a` equals `c * foldl g`. -/
theorem foldl_add_mul_left {alpha : Type} (c : Nat) (g : alpha -> Nat) (xs : List alpha) :
    xs.foldl (fun acc a => acc + c * g a) 0 = c * xs.foldl (fun acc a => acc + g a) 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init (fun x => c * g x) xs (c * g a), foldl_add_init g xs (g a), ih, Nat.mul_add]

/-- Helper: `foldl` of indicator `if a = a0 then k else 0` over a `Nodup` list containing `a0`. -/
theorem foldl_add_ite_eq {alpha : Type} [DecidableEq alpha] (a0 : alpha) (k : Nat) :
    forall xs : List alpha, xs.Nodup ->
      xs.foldl (fun acc a => acc + if a = a0 then k else 0) 0 = if LMem a0 xs then k else 0
  | [], _ => by simp [LMem]
  | a :: xs, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      have ih := foldl_add_ite_eq a0 k xs hnd'.2
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init (fun x => if x = a0 then k else 0) xs _, ih]
      by_cases ha : a = a0
      . subst ha
        simp only [ite_true, LMem, List.mem_cons, true_or]
        have hnot : Not (LMem a xs) := hnd'.1
        simp [hnot]
      . have hne : Not (a0 = a) := fun h => ha h.symm
        simp only [ha, ite_false, Nat.zero_add, LMem, List.mem_cons, hne, false_or]

/-- Helper: changing one entry of a `foldl` sum on a `Nodup` list adjusts by the difference. -/
theorem foldl_add_update {alpha : Type} [DecidableEq alpha] (xs : List alpha) (hnd : xs.Nodup)
    (a0 : alpha) (ha0 : LMem a0 xs) (g : alpha -> Nat) (newVal : Nat) :
    xs.foldl (fun acc a => acc + if a = a0 then newVal else g a) 0 + g a0 =
      xs.foldl (fun acc a => acc + g a) 0 + newVal := by
  induction xs with
  | nil => cases ha0
  | cons a xs ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init (fun x => if x = a0 then newVal else g x) xs _, foldl_add_init g xs _]
      rcases List.mem_cons.mp ha0 with rfl | htail
      . have hcongr : xs.foldl (fun acc x => acc + if x = a0 then newVal else g x) 0 =
            xs.foldl (fun acc x => acc + g x) 0 := by
          clear ih
          have aux : forall ys : List alpha, Not (LMem a0 ys) ->
              ys.foldl (fun acc x => acc + if x = a0 then newVal else g x) 0 =
                ys.foldl (fun acc x => acc + g x) 0 := by
            intro ys hys
            induction ys with
            | nil => rfl
            | cons y ys ihy =>
                have hne : Not (y = a0) := fun h => hys (by rw [h]; exact List.mem_cons_self ..)
                simp only [List.foldl_cons, Nat.zero_add, hne, ite_false]
                rw [foldl_add_init (fun x => if x = a0 then newVal else g x) ys _,
                    foldl_add_init g ys _, ihy (fun hm => hys (List.mem_cons_of_mem _ hm))]
          exact aux xs hnd'.1
        simp only [ite_true, hcongr]
        omega
      . have hne : Not (a = a0) := fun h => hnd'.1 (by rw [h]; exact htail)
        simp only [hne, ite_false]
        have hrec := ih hnd'.2 htail
        omega

/-- Helper: `foldl` of `0` over any list is `0`. -/
theorem foldl_add_zero {alpha : Type} (xs : List alpha) :
    xs.foldl (fun acc (_ : alpha) => acc + 0) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simpa [List.foldl_cons] using ih

/-- Helper: `countDVar` distributes over append. -/
theorem countDVar_append {K B : Nat} (x : DVar K B) (mu1 mu2 : List (DAtom K B)) :
    countDVar x (mu1 ++ mu2) = countDVar x mu1 + countDVar x mu2 := by
  simp [countDVar, List.filter_append, List.length_append]

/-- Helper: `countDPref` distributes over append. -/
theorem countDPref_append {K B : Nat} (j : Fin B) (mu1 mu2 : List (DAtom K B)) :
    countDPref j (mu1 ++ mu2) = countDPref j mu1 + countDPref j mu2 := by
  simp [countDPref, List.filter_append, List.length_append]

/-- Helper: every element of a `foldl` sum is bounded by the total sum. -/
theorem le_foldl_add {alpha : Type} (g : alpha -> Nat) (xs : List alpha)
    {a : alpha} (ha : LMem a xs) :
    g a <= xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => cases ha
  | cons y ys ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init g ys (g y)]
      rcases List.mem_cons.mp ha with rfl | htail
      . exact Nat.le_add_right _ _
      . exact Nat.le_trans (ih htail) (Nat.le_add_left _ _)

/-- Helper: count of `x` in `urFuel T n u mu` is bounded by `countDVar x mu` plus the counts
    in parent blocks of `u`, ensuring copyless unrolling on `DTreeWF` trees. -/
theorem count_urFuel_le {K B : Nat} (T : DTree K B) (x : DVar K B) :
    forall (n : Nat) (u : Fin (3 * K + 1)) (mu : List (DAtom K B)),
      (forall k : Fin B, countDPref k mu <= 1) ->
      ((urFuel T n u mu).filter (fun y => y == x)).length <=
        countDVar x mu +
          (match T.parent u with
           | none => 0
           | some p =>
               (List.finRange B).foldl (fun acc j =>
                 acc + ((urFuel T (n - 1) p (T.bl p j)).filter (fun y => y == x)).length) 0) := by
  intro n u mu hpmu
  cases n with
  | zero =>
      suffices h : ((mu.filterMap (fun a => match a with | .var y => some y | .pref _ => none)).filter
          (fun y => y == x)).length <= countDVar x mu from Nat.le_trans h (Nat.le_add_right _ _)
      clear hpmu
      induction mu with
      | nil => exact Nat.le_refl 0
      | cons a rest ih =>
          cases a with
          | var y =>
              simp only [countDVar] at ih
              simp only [List.filterMap_cons, List.filter_cons, countDVar]
              by_cases hy : (y == x) = true <;> simp [hy] <;> omega
          | pref j =>
              simp only [List.filterMap_cons, countDVar, List.filter_cons]
              exact ih
  | succ n =>
      simp only [urFuel, Nat.add_sub_cancel]
      let term : Fin B -> Nat := fun j =>
        match T.parent u with
        | none => 0
        | some p => ((urFuel T n p (T.bl p j)).filter (fun y => y == x)).length
      have hflat : forall ms : List (DAtom K B),
          ((ms.flatMap (fun a => match a with
            | .var y => [y]
            | .pref j => match T.parent u with | none => [] | some p => urFuel T n p (T.bl p j))).filter
            (fun y => y == x)).length =
          countDVar x ms +
            (List.finRange B).foldl (fun acc j => acc + countDPref j ms * term j) 0 := by
        intro ms
        induction ms with
        | nil =>
            simp only [List.flatMap_nil, List.filter_nil, List.length_nil, countDVar, Nat.zero_add]
            have hrew : (fun acc (j : Fin B) => acc + countDPref (K := K) j [] * term j) =
                (fun acc (_ : Fin B) => acc + 0) := by
              funext acc j; simp [countDPref]
            rw [hrew, foldl_add_zero]
        | cons a rest ihr =>
            simp only [List.flatMap_cons, List.filter_append, List.length_append, ihr]
            cases a with
            | var y =>
                have hcp : forall j : Fin B, countDPref j (.var y :: rest) = countDPref j rest :=
                  fun j => rfl
                simp only [hcp, countDVar, List.filter_cons]
                by_cases hy : (y == x) = true <;> simp [hy] <;> omega
            | pref k =>
                have hcv : countDVar x (.pref k :: rest) = countDVar x rest := rfl
                have hcp : forall j : Fin B,
                    countDPref j (.pref k :: rest) = (if j = k then 1 else 0) + countDPref j rest := by
                  intro j
                  simp only [countDPref, List.filter_cons]
                  by_cases hjk : j = k
                  . subst hjk; simp; omega
                  . have hkj : (k == j) = false := beq_eq_false_iff_ne.mpr (fun h => hjk h.symm)
                    simp [hjk, hkj]
                have hsum : (List.finRange B).foldl (fun acc j => acc + countDPref j (.pref k :: rest) * term j) 0 =
                    term k + (List.finRange B).foldl (fun acc j => acc + countDPref j rest * term j) 0 := by
                  have hrew : (fun acc (j : Fin B) => acc + countDPref j (.pref k :: rest) * term j) =
                      (fun acc j => acc + ((if j = k then term k else 0) + countDPref j rest * term j)) := by
                    funext acc j; rw [hcp j, Nat.add_mul]
                    by_cases hjk : j = k
                    . subst hjk; simp
                    . simp [hjk]
                  rw [hrew, foldl_add_distrib, foldl_add_ite_eq k (term k) (List.finRange B) (List.nodup_finRange B)]
                  simp [LMem, List.mem_finRange]
                have hterm_k :
                    ((match T.parent u with
                      | none => []
                      | some p => urFuel T n p (T.bl p k)).filter (fun y => y == x)).length = term k := by
                  cases hp : T.parent u <;> simp [term, hp]
                rw [hterm_k, hcv, hsum]
                omega
      rw [hflat mu]
      cases hp : T.parent u with
      | none =>
          have hrew : (fun acc (j : Fin B) => acc + countDPref j mu * term j) =
              (fun acc (_ : Fin B) => acc + 0) := by
            funext acc j; simp [term, hp]
          rw [hrew, foldl_add_zero]
          exact Nat.le_refl _
      | some p =>
          refine Nat.add_le_add_left ?_ _
          refine foldl_add_le _ _ (List.finRange B) (fun j _ => ?_)
          have hle := hpmu j
          have htj : term j = ((urFuel T n p (T.bl p j)).filter (fun y => y == x)).length := by
            simp [term, hp]
          rw [htj]
          exact Nat.le_trans (Nat.mul_le_mul_right _ hle) (by omega)

/-- Path of nodes walking parent pointers from `u` toward `rootNode K` for at most `n` steps. -/
def pathToRoot {K : Nat} (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1))) :
    Nat -> Fin (3 * K + 1) -> List (Fin (3 * K + 1))
  | 0, u => [u]
  | n + 1, u =>
      if u == rootNode K then [u]
      else match par u with
        | none => [u]
        | some p => u :: pathToRoot par n p

/-- `pathToRoot` stabilizes once `n >= d` where `reachesRoot par d u = true`. -/
theorem pathToRoot_eq_of_reachesRoot {K : Nat}
    (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1))) :
    forall (d : Nat) (u : Fin (3 * K + 1)), reachesRoot par d u = true ->
      forall n : Nat, d <= n -> pathToRoot par n u = pathToRoot par d u := by
  intro d
  induction d with
  | zero =>
      intro u hu n _
      have hru : u = rootNode K := beq_iff_eq.mp hu
      subst hru
      cases n <;> simp [pathToRoot]
  | succ d ih =>
      intro u hu n hn
      cases n with
      | zero => omega
      | succ n' =>
          simp only [reachesRoot] at hu
          simp only [pathToRoot]
          by_cases hru : (u == rootNode K) = true
          . simp [hru]
          . simp only [hru, Bool.false_eq_true, ite_false] at hu
            simp only [hru, Bool.false_eq_true, ite_false]
            cases hp : par u with
            | none => simp [hp] at hu
            | some p =>
                rw [hp] at hu
                exact congrArg (List.cons u) (ih p hu n' (Nat.le_of_succ_le_succ hn))

/-- Every node on `pathToRoot par d u` has strictly smaller `pathToRoot` length after moving to
    its parent, so `pathToRoot par d u` is duplicate-free when `reachesRoot par d u = true`. -/
theorem pathToRoot_nodup_and_len {K : Nat}
    (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1))) :
    forall (d : Nat) (u : Fin (3 * K + 1)), reachesRoot par d u = true ->
      (pathToRoot par d u).Nodup /\
      (forall w, LMem w (pathToRoot par d u) ->
        reachesRoot par d w = true /\ (pathToRoot par d w).length <= (pathToRoot par d u).length) /\
      (pathToRoot par d u).length <= d + 1 := by
  intro d
  induction d with
  | zero =>
      intro u hu
      have hru : u = rootNode K := beq_iff_eq.mp hu
      subst hru
      refine And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
        (And.intro ?_ (Nat.le_refl 1))
      intro w hw
      simp only [pathToRoot, LMem, List.mem_singleton] at hw
      subst hw
      exact And.intro hu (Nat.le_refl 1)
  | succ d ih =>
      intro u hu
      by_cases hru : (u == rootNode K) = true
      . have heq : u = rootNode K := beq_iff_eq.mp hru
        subst heq
        have hpath : pathToRoot par (d + 1) (rootNode K) = [rootNode K] := by simp [pathToRoot]
        rw [hpath]
        refine And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
          (And.intro ?_ (by simp))
        intro w hw
        simp only [LMem, List.mem_singleton] at hw
        subst hw
        exact And.intro hu (by simp [pathToRoot])
      . simp only [reachesRoot, hru, Bool.false_eq_true, ite_false] at hu
        cases hp : par u with
        | none => rw [hp] at hu; cases hu
        | some p =>
            rw [hp] at hu
            have ihp := ih p hu
            have hpath_u : pathToRoot par (d + 1) u = u :: pathToRoot par d p := by
              simp [pathToRoot, hru, hp]
            have hstab_p : pathToRoot par (d + 1) p = pathToRoot par d p :=
              pathToRoot_eq_of_reachesRoot par d p hu (d + 1) (Nat.le_succ d)
            have hu_not_mem : Not (LMem u (pathToRoot par d p)) := by
              intro hmem
              have hw := ihp.2.1 u hmem
              have hstab_u : pathToRoot par (d + 1) u = pathToRoot par d u :=
                pathToRoot_eq_of_reachesRoot par d u hw.1 (d + 1) (Nat.le_succ d)
              have hlen_u : (pathToRoot par (d + 1) u).length = (pathToRoot par d p).length + 1 := by
                rw [hpath_u]; rfl
              rw [hstab_u] at hlen_u
              omega
            refine And.intro ?_ (And.intro ?_ ?_)
            . rw [hpath_u]; exact List.nodup_cons.mpr (And.intro hu_not_mem ihp.1)
            . intro w hw
              rw [hpath_u] at hw
              rcases List.mem_cons.mp hw with rfl | htail
              . exact And.intro (by simp [reachesRoot, hru, hp, hu]) (Nat.le_refl _)
              . have hwp := ihp.2.1 w htail
                have hstab_w : pathToRoot par (d + 1) w = pathToRoot par d w :=
                  pathToRoot_eq_of_reachesRoot par d w hwp.1 (d + 1) (Nat.le_succ d)
                refine And.intro (reachesRoot_mono par (Nat.le_succ d) hwp.1) ?_
                rw [hstab_w, hpath_u]
                simp only [List.length_cons]
                omega
            . rw [hpath_u]; simp only [List.length_cons]; omega

/-- `pathToRoot par d u` reaches `rootNode K` in at most `(pathToRoot par d u).length - 1` steps. -/
theorem reachesRoot_of_pathToRoot_len {K : Nat}
    (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1))) :
    forall (d : Nat) (u : Fin (3 * K + 1)), reachesRoot par d u = true ->
      reachesRoot par ((pathToRoot par d u).length - 1) u = true := by
  intro d
  induction d with
  | zero =>
      intro u hu
      have hru : u = rootNode K := beq_iff_eq.mp hu
      subst hru; simp [pathToRoot, reachesRoot]
  | succ d ih =>
      intro u hu
      by_cases hru : (u == rootNode K) = true
      . have heq : u = rootNode K := beq_iff_eq.mp hru
        subst heq; simp [pathToRoot, reachesRoot]
      . simp only [reachesRoot, hru, Bool.false_eq_true, ite_false] at hu
        cases hp : par u with
        | none => rw [hp] at hu; cases hu
        | some p =>
            rw [hp] at hu
            have hpath : pathToRoot par (d + 1) u = u :: pathToRoot par d p := by
              simp [pathToRoot, hru, hp]
            have hpos : 0 < (pathToRoot par d p).length := by
              cases d with
              | zero => simp [pathToRoot]
              | succ d' =>
                  simp only [pathToRoot]
                  by_cases hp0 : (p == rootNode K) = true
                  . simp [hp0]
                  . simp only [hp0, Bool.false_eq_true, ite_false]
                    cases par p <;> simp
            have hih := ih p hu
            have hsub : (pathToRoot par (d + 1) u).length - 1 = ((pathToRoot par d p).length - 1) + 1 := by
              rw [hpath]; simp only [List.length_cons]; omega
            rw [hsub]
            simp only [reachesRoot, hru, Bool.false_eq_true, ite_false, hp]
            exact hih

/-- Helper: sum over a `Nodup` sublist of `Fin m` is bounded by the sum over `List.finRange m`. -/
theorem foldl_add_nodup_sublist_le {m : Nat} (g : Fin m -> Nat) :
    forall xs : List (Fin m), xs.Nodup ->
      xs.foldl (fun acc v => acc + g v) 0 <= (List.finRange m).foldl (fun acc v => acc + g v) 0 := by
  have aux : forall (xs ys : List (Fin m)), xs.Nodup -> ys.Nodup ->
      (forall v, LMem v xs -> LMem v ys) ->
      xs.foldl (fun acc v => acc + g v) 0 <= ys.foldl (fun acc v => acc + g v) 0 := by
    intro xs
    induction xs with
    | nil => intro ys _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
        intro ys hnx hny hsub
        have hnx' := List.nodup_cons.mp hnx
        have hx_mem : LMem x ys := hsub x (List.mem_cons_self ..)
        have hrec := ih (ys.erase x) hnx'.2 (List.Nodup.erase x hny) (fun v hv => by
          have hne : Not (v = x) := fun h => hnx'.1 (by rw [<- h]; exact hv)
          exact (List.mem_erase_of_ne hne).mpr (hsub v (List.mem_cons_of_mem _ hv)))
        have hy_split : ys.foldl (fun acc v => acc + g v) 0 =
            g x + (ys.erase x).foldl (fun acc v => acc + g v) 0 := by
          clear ih hrec hnx hnx' hsub
          induction ys with
          | nil => cases hx_mem
          | cons y ys ihy =>
              have hny' := List.nodup_cons.mp hny
              simp only [List.foldl_cons, Nat.zero_add]
              rw [foldl_add_init g ys (g y)]
              rcases List.mem_cons.mp hx_mem with rfl | htail
              . simp only [List.erase_cons_head]
              . have hne : Not (y = x) := fun h => hny'.1 (by rw [h]; exact htail)
                have hbeq : (y == x) = false := beq_eq_false_iff_ne.mpr hne
                simp only [List.erase_cons, hbeq, Bool.false_eq_true, ite_false,
                  List.foldl_cons, Nat.zero_add]
                rw [foldl_add_init g (ys.erase x) (g y), ihy hny'.2 htail]
                omega
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_init g xs (g x), hy_split]
        exact Nat.add_le_add_left hrec (g x)
  intro xs hnd
  exact aux xs (List.finRange m) hnd (List.nodup_finRange m) (fun v _ => List.mem_finRange v)

/-- Unrolling all `B` blocks at any active node `u` of a `DTreeWF` tree uses each variable `x`
    at most once (copylessness of output unrolling in `Construction 31`). -/
theorem count_urDTree_blocks_le_one {K B : Nat} {T : DTree K B} (hwf : DTreeWF T)
    {u : Fin (3 * K + 1)} (hu : T.active u = true) (x : DVar K B) :
    (((List.finRange B).flatMap (fun i => urDTree T u (T.bl u i))).filter (fun y => y == x)).length <= 1 := by
  have hflat_len : forall (bs : List (Fin B)) (f : Fin B -> List (DVar K B)),
      ((bs.flatMap f).filter (fun y => y == x)).length =
        bs.foldl (fun acc i => acc + ((f i).filter (fun y => y == x)).length) 0 := by
    intro bs f
    induction bs with
    | nil => rfl
    | cons b bs ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.foldl_cons,
          Nat.zero_add, ih]
        rw [foldl_add_init (fun i => ((f i).filter (fun y => y == x)).length) bs
          ((f b).filter (fun y => y == x)).length]
  rw [hflat_len]
  have hbound : forall (d : Nat) (v : Fin (3 * K + 1)),
      T.active v = true -> reachesRoot T.parent d v = true ->
      forall n : Nat, d < n ->
        (List.finRange B).foldl (fun acc i => acc + ((urFuel T n v (T.bl v i)).filter (fun y => y == x)).length) 0 <=
          (pathToRoot T.parent d v).foldl
            (fun acc w => acc + if T.active w then countDVarNode x (T.bl w) else 0) 0 := by
    intro d
    induction d with
    | zero =>
        intro v hv hrv n hn
        have hroot : v = rootNode K := beq_iff_eq.mp hrv
        subst hroot
        have hzero : (List.finRange B).foldl (fun acc i =>
            acc + ((urFuel T n (rootNode K) (T.bl (rootNode K) i)).filter (fun y => y == x)).length) 0 = 0 := by
          have hrew : (fun acc (i : Fin B) =>
              acc + ((urFuel T n (rootNode K) (T.bl (rootNode K) i)).filter (fun y => y == x)).length) =
              (fun acc (_ : Fin B) => acc + 0) := by
            funext acc i
            rw [hwf.2.2.2.1 i]
            cases n <;> simp [urFuel]
          rw [hrew, foldl_add_zero]
        rw [hzero]; exact Nat.zero_le _
    | succ d ih =>
        intro v hv hrv n hn
        by_cases hroot : (v == rootNode K) = true
        . have heq : v = rootNode K := beq_iff_eq.mp hroot
          subst heq
          have hzero : (List.finRange B).foldl (fun acc i =>
              acc + ((urFuel T n (rootNode K) (T.bl (rootNode K) i)).filter (fun y => y == x)).length) 0 = 0 := by
            have hrew : (fun acc (i : Fin B) =>
                acc + ((urFuel T n (rootNode K) (T.bl (rootNode K) i)).filter (fun y => y == x)).length) =
                (fun acc (_ : Fin B) => acc + 0) := by
              funext acc i
              rw [hwf.2.2.2.1 i]
              cases n <;> simp [urFuel]
            rw [hrew, foldl_add_zero]
          rw [hzero]; exact Nat.zero_le _
        . simp only [reachesRoot, hroot, Bool.false_eq_true, ite_false] at hrv
          cases hp : T.parent v with
          | none => rw [hp] at hrv; cases hrv
          | some p =>
              rw [hp] at hrv
              have hact_p : T.active p = true := by
                have hne : Not (v = rootNode K) := fun h => hroot (beq_iff_eq.mpr h)
                cases hwf.2.2.2.2.2.1 v hv hne with | intro p' hp' =>
                rw [hp] at hp'; cases Option.some.inj hp'.1; exact hp'.2
              have hpath : pathToRoot T.parent (d + 1) v = v :: pathToRoot T.parent d p := by
                simp [pathToRoot, hroot, hp]
              cases n with
              | zero => omega
              | succ n' =>
                  let pTerm : Fin B -> Nat := fun j =>
                    ((urFuel T n' p (T.bl p j)).filter (fun y => y == x)).length
                  have hstep_i : forall i : Fin B,
                      ((urFuel T (n' + 1) v (T.bl v i)).filter (fun y => y == x)).length =
                        countDVar x (T.bl v i) +
                          (List.finRange B).foldl (fun acc j => acc + countDPref j (T.bl v i) * pTerm j) 0 := by
                    intro i
                    suffices hms : forall ms : List (DAtom K B),
                        ((urFuel T (n' + 1) v ms).filter (fun y => y == x)).length =
                          countDVar x ms +
                            (List.finRange B).foldl (fun acc j => acc + countDPref j ms * pTerm j) 0 from
                      hms (T.bl v i)
                    intro ms
                    induction ms with
                    | nil =>
                        simp only [urFuel, List.flatMap_nil, List.filter_nil, List.length_nil,
                          countDVar, Nat.zero_add]
                        have hrew : (fun acc (j : Fin B) => acc + countDPref (K := K) j [] * pTerm j) =
                            (fun acc (_ : Fin B) => acc + 0) := by
                          funext acc j; simp [countDPref]
                        rw [hrew, foldl_add_zero]
                    | cons a rest ihr =>
                        simp only [urFuel, List.flatMap_cons, List.filter_append, List.length_append]
                        simp only [urFuel] at ihr
                        rw [ihr]
                        cases a with
                        | var y =>
                            have hcp : forall j : Fin B, countDPref j (.var y :: rest) = countDPref j rest :=
                              fun _ => rfl
                            simp only [hcp, countDVar, List.filter_cons]
                            by_cases hy : (y == x) = true <;> simp [hy] <;> omega
                        | pref k =>
                            have hcv : countDVar x (.pref k :: rest) = countDVar x rest := rfl
                            have hcp : forall j : Fin B,
                                countDPref j (.pref k :: rest) = (if j = k then 1 else 0) + countDPref j rest := by
                              intro j
                              simp only [countDPref, List.filter_cons]
                              by_cases hjk : j = k
                              . subst hjk; simp; omega
                              . have hkj : (k == j) = false := beq_eq_false_iff_ne.mpr (fun h => hjk h.symm)
                                simp [hjk, hkj]
                            have hsum : (List.finRange B).foldl (fun acc j =>
                                acc + countDPref j (.pref k :: rest) * pTerm j) 0 =
                                pTerm k + (List.finRange B).foldl
                                  (fun acc j => acc + countDPref j rest * pTerm j) 0 := by
                              have hrew : (fun acc (j : Fin B) =>
                                  acc + countDPref j (.pref k :: rest) * pTerm j) =
                                  (fun acc j => acc +
                                    ((if j = k then pTerm k else 0) + countDPref j rest * pTerm j)) := by
                                funext acc j; rw [hcp j, Nat.add_mul]
                                by_cases hjk : j = k
                                . subst hjk; simp
                                . simp [hjk]
                              rw [hrew, foldl_add_distrib,
                                foldl_add_ite_eq k (pTerm k) (List.finRange B) (List.nodup_finRange B)]
                              simp [LMem, List.mem_finRange]
                            rw [hp, hcv, hsum]
                            change pTerm k + (countDVar x rest + _) = _
                            omega
                  have hrew_sum : (fun acc (i : Fin B) =>
                      acc + ((urFuel T (n' + 1) v (T.bl v i)).filter (fun y => y == x)).length) =
                      (fun acc i => acc + (countDVar x (T.bl v i) +
                        (List.finRange B).foldl (fun acc2 j => acc2 + countDPref j (T.bl v i) * pTerm j) 0)) := by
                    funext acc i; rw [hstep_i i]
                  rw [hrew_sum, foldl_add_distrib]
                  have hswap : forall (is js : List (Fin B)),
                      is.foldl (fun acc i => acc + js.foldl
                        (fun acc2 j => acc2 + countDPref j (T.bl v i) * pTerm j) 0) 0 =
                      js.foldl (fun acc2 j => acc2 + is.foldl
                        (fun acc i => acc + countDPref j (T.bl v i)) 0 * pTerm j) 0 := by
                    intro is js
                    induction is with
                    | nil =>
                        simp only [List.foldl_nil]
                        have hrew : (fun acc2 (j : Fin B) => acc2 + 0 * pTerm j) =
                            (fun acc2 (_ : Fin B) => acc2 + 0) := by
                          funext acc2 j; simp
                        rw [hrew, foldl_add_zero]
                    | cons i0 is ihis =>
                        simp only [List.foldl_cons, Nat.zero_add]
                        rw [foldl_add_init (fun i => js.foldl
                          (fun acc2 j => acc2 + countDPref j (T.bl v i) * pTerm j) 0) is _, ihis]
                        have hrew2 : (fun acc2 (j : Fin B) =>
                            acc2 + is.foldl (fun acc i => acc + countDPref j (T.bl v i))
                              (countDPref j (T.bl v i0)) * pTerm j) =
                            (fun acc2 j => acc2 + (countDPref j (T.bl v i0) * pTerm j +
                              is.foldl (fun acc i => acc + countDPref j (T.bl v i)) 0 * pTerm j)) := by
                          funext acc2 j
                          rw [foldl_add_init (fun i => countDPref j (T.bl v i)) is _, Nat.add_mul]
                        rw [hrew2, foldl_add_distrib]
                  rw [hswap (List.finRange B) (List.finRange B)]
                  have hp_le : (List.finRange B).foldl
                      (fun acc2 j => acc2 + countDPrefNode j (T.bl v) * pTerm j) 0 <=
                      (List.finRange B).foldl (fun acc2 j => acc2 + pTerm j) 0 := by
                    refine foldl_add_le _ _ (List.finRange B) (fun j _ => ?_)
                    have h1 := hwf.2.2.2.2.2.2.2.2.2 v hv j
                    exact Nat.le_trans (Nat.mul_le_mul_right _ h1) (by omega)
                  have hihp := ih p hact_p hrv n' (by omega)
                  rw [hpath, List.foldl_cons, Nat.zero_add, hv]
                  simp only [ite_true]
                  rw [foldl_add_init (fun w => if T.active w then countDVarNode x (T.bl w) else 0)
                    (pathToRoot T.parent d p) _]
                  exact Nat.add_le_add_left (Nat.le_trans hp_le hihp) _
  have hreach := hwf.2.2.2.2.2.2.1 u hu
  have h1 := hbound (3 * K) u hu hreach (3 * K + 1) (Nat.lt_succ_self _)
  have hnd := (pathToRoot_nodup_and_len T.parent (3 * K) u hreach).1
  have h2 := foldl_add_nodup_sublist_le
    (fun w => if T.active w then countDVarNode x (T.bl w) else 0)
    (pathToRoot T.parent (3 * K) u) hnd
  exact Nat.le_trans h1 (Nat.le_trans h2 (hwf.2.2.2.2.2.2.2.2.1 x))

/-- List of inactive node IDs in `T`. -/
def dtreeInactiveNodes {K B : Nat} (T : DTree K B) : List (Fin (3 * K + 1)) :=
  (List.finRange (3 * K + 1)).filter (fun v => !T.active v)

/-- Active and inactive node counts sum to `3 * K + 1`. -/
theorem active_add_inactive_length {K B : Nat} (T : DTree K B) :
    (dtreeActiveNodes T).length + (dtreeInactiveNodes T).length = 3 * K + 1 := by
  unfold dtreeActiveNodes dtreeInactiveNodes
  have aux : forall (xs : List (Fin (3 * K + 1))),
      (xs.filter (fun v => T.active v)).length + (xs.filter (fun v => !T.active v)).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases T.active a <;> simp <;> omega
  simpa [List.length_finRange] using aux (List.finRange (3 * K + 1))

/-- Check whether `u` appears in `pathToRoot par (3 * K) v` (i.e., `u` is an ancestor of `v`). -/
def isAncestorB {K : Nat} (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1)))
    (u v : Fin (3 * K + 1)) : Bool :=
  memListB u (pathToRoot par (3 * K) v)

/-- Convert a non-right skeleton block into a `DAtom K B` list at leaf node `theta`. -/
def skelBlockToDAtoms {K B : Nat} (hB : 0 < B) (theta : Fin (3 * K + 1))
    (blk : List NonRightSym) : List (DAtom K B) :=
  blk.map (fun sym => match sym with
    | .left j => if hj : j < B then .pref (Fin.mk j hj) else .pref (Fin.mk 0 hB)
    | .middle k =>
        if hk : k < B * B + B then .var (theta, Fin.mk k hk)
        else .var (theta, Fin.mk 0 (Nat.lt_of_lt_of_le hB (Nat.le_add_left B (B * B)))))

/-- Allocate `K` fresh inactive node IDs from `T` when `(dtreeActiveNodes T).length <= 2 * K`. -/
def allocNewLeafId {K B : Nat} (T : DTree K B) (c : Fin K) : Fin (3 * K + 1) :=
  (dtreeInactiveNodes T).getD c.val (rootNode K)

/-- `allocNewLeafId` returns distinct inactive node IDs when `(dtreeActiveNodes T).length <= 2 * K`. -/
theorem allocNewLeafId_spec {K B : Nat} {T : DTree K B}
    (hle : (dtreeActiveNodes T).length <= 2 * K) :
    (forall c : Fin K, T.active (allocNewLeafId T c) = false) /\
    (forall c1 c2 : Fin K, allocNewLeafId T c1 = allocNewLeafId T c2 -> c1 = c2) := by
  have hsum := active_add_inactive_length T
  have hinact : K < (dtreeInactiveNodes T).length := by omega
  have hnd : (dtreeInactiveNodes T).Nodup := (List.nodup_finRange (3 * K + 1)).filter _
  have hget : forall c : Fin K, allocNewLeafId T c = (dtreeInactiveNodes T)[c.val]'(by omega) := by
    intro c
    simp only [allocNewLeafId, List.getD, List.getElem?_eq_getElem (by omega : c.val < (dtreeInactiveNodes T).length),
      Option.getD_some]
  constructor
  . intro c
    rw [hget c]
    have hm := List.getElem_mem (by omega : c.val < (dtreeInactiveNodes T).length)
    have hf := (List.mem_filter.mp hm).2
    simpa [Bool.not_eq_true'] using hf
  . intro c1 c2 heq
    rw [hget c1, hget c2] at heq
    have hval := getElem_inj_of_nodup hnd (by omega) (by omega) heq
    exact Fin.ext hval

/-- Locate the unique leaf node for suffix class `c : Fin K` in `T` (defaults to `rootNode K`). -/
def findLeafOfCls {K B : Nat} (T : DTree K B) (c : Fin K) : Fin (3 * K + 1) :=
  match (List.finRange (3 * K + 1)).find? (fun u => T.active u && (T.leafCls u == some c)) with
  | some u => u
  | none => rootNode K

/-- On a nonempty `DTreeWF` tree, `findLeafOfCls T c` returns the unique active leaf labeled `c`. -/
theorem findLeafOfCls_spec {K B : Nat} {T : DTree K B} (hwf : DTreeWF T)
    (hne : Not (isEmptyDTree T)) (c : Fin K) :
    T.active (findLeafOfCls T c) = true /\ T.leafCls (findLeafOfCls T c) = some c /\
    forall v, T.active v = true -> T.leafCls v = some c -> v = findLeafOfCls T c := by
  have hleaves := hwf.2.2.2.2.2.2.2.1.resolve_left hne
  cases hleaves.1 c with | intro u hu =>
  unfold findLeafOfCls
  cases hf : (List.finRange (3 * K + 1)).find? (fun v => T.active v && (T.leafCls v == some c)) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf u (List.mem_finRange u)
      simp [hu.1, hu.2.1] at hnone
  | some w =>
      have hpred := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      have hwu : w = u := hu.2.2 w hpred.1 hpred.2
      subst hwu
      exact hu

/-- `Definition 24` (`extendDTree`): attach `K` fresh leaves (one per suffix class `c : Fin K`)
    with given parent-class map `parCls` and skeletons `skel`, then prune dead internal nodes. -/
def extendDTree {K B : Nat} (hB : 0 < B) (T : DTree K B) (isEmpty : Bool)
    (parCls : Fin K -> Fin K) (skel : Fin K -> List (List NonRightSym)) : DTree K B :=
  let newId : Fin K -> Fin (3 * K + 1) := allocNewLeafId T
  let newPar : Fin K -> Fin (3 * K + 1) := fun c =>
    if isEmpty then rootNode K else findLeafOfCls T (parCls c)
  let rawPar : Fin (3 * K + 1) -> Option (Fin (3 * K + 1)) := fun u =>
    match (List.finRange K).find? (fun c => newId c == u) with
    | some c => some (newPar c)
    | none => if T.active u then T.parent u else none
  let alive : Fin (3 * K + 1) -> Bool := fun u =>
    (u == rootNode K) || (List.finRange K).any (fun c => isAncestorB rawPar u (newId c))
  { active := alive
    parent := fun u => if alive u then rawPar u else none
    leafCls := fun u =>
      if alive u then (List.finRange K).find? (fun c => newId c == u) else none
    bl := fun u i =>
      if alive u then
        match (List.finRange K).find? (fun c => newId c == u) with
        | some c => skelBlockToDAtoms hB u ((skel c).getD i.val [])
        | none => T.bl u i
      else [] }

/-- Well-formedness condition on a non-right skeleton family `skel : Fin K -> List (List NonRightSym)`
    for block bound `B`: at most `B` blocks, all indices `< B`, and each `.left j` / `.middle k`
    occurring at most once across all blocks of `skel c`. -/
def SkelWF {K : Nat} (B : Nat) (skel : Fin K -> List (List NonRightSym)) : Prop :=
  forall c : Fin K,
    (skel c).length <= B /\
    (forall blk sym, LMem blk (skel c) -> LMem sym blk ->
      match sym with | .left j => j < B | .middle k => k < B) /\
    (forall j : Nat,
      ((List.finRange B).foldl (fun acc i =>
        acc + (((skel c).getD i.val []).filter (fun s => s == .left j)).length) 0) <= 1) /\
    (forall k : Nat,
      ((List.finRange B).foldl (fun acc i =>
        acc + (((skel c).getD i.val []).filter (fun s => s == .middle k)).length) 0) <= 1)

-- Helper: `List.find? (fun c => newId c == newId c0)` on `List.finRange K` returns `some c0`
-- whenever `newId` is injective.
private theorem find?_finRange_inj {K : Nat} {alpha : Type} [DecidableEq alpha]
    {f : Fin K -> alpha} (hinj : forall c1 c2, f c1 = f c2 -> c1 = c2) (c0 : Fin K) :
    (List.finRange K).find? (fun c => f c == f c0) = some c0 := by
  cases hf : (List.finRange K).find? (fun c => f c == f c0) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf c0 (List.mem_finRange c0)
      simp at hnone
  | some c =>
      have hpred : (f c == f c0) = true := List.find?_some (p := fun c => f c == f c0) hf
      exact congrArg some (hinj c c0 (beq_iff_eq.mp hpred))

-- Helper: `List.find? (fun c => newId c == u)` returns `none` when `u` is outside the image.
private theorem find?_finRange_none {K : Nat} {alpha : Type} [DecidableEq alpha]
    {f : Fin K -> alpha} {u : alpha} (hnot : forall c : Fin K, Not (f c = u)) :
    (List.finRange K).find? (fun c => f c == u) = none := by
  refine List.find?_eq_none.mpr (fun c _ => ?_)
  simp [beq_eq_false_iff_ne.mpr (hnot c)]

-- Helper: `pathToRoot` agrees for two parent maps that agree on every node along the path.
private theorem pathToRoot_congr {K : Nat}
    (par1 par2 : Fin (3 * K + 1) -> Option (Fin (3 * K + 1))) :
    forall (n : Nat) (u : Fin (3 * K + 1)),
      (forall w, LMem w (pathToRoot par1 n u) -> par2 w = par1 w) ->
      pathToRoot par2 n u = pathToRoot par1 n u /\
      reachesRoot par2 n u = reachesRoot par1 n u := by
  intro n
  induction n with
  | zero =>
      intro u _
      exact And.intro rfl rfl
  | succ n ih =>
      intro u hagree
      simp only [pathToRoot, reachesRoot]
      by_cases hru : (u == rootNode K) = true
      . simp [hru]
      . simp only [hru, Bool.false_eq_true, ite_false]
        have hu_mem : LMem u (pathToRoot par1 (n + 1) u) := by
          simp only [pathToRoot, hru, Bool.false_eq_true, ite_false]
          cases par1 u <;> exact List.mem_cons_self ..
        rw [hagree u hu_mem]
        cases hp : par1 u with
        | none => exact And.intro rfl rfl
        | some p =>
            have htail := ih p (fun w hw => hagree w (by
              simp only [pathToRoot, hru, Bool.false_eq_true, ite_false, hp]
              exact List.mem_cons_of_mem u hw))
            exact And.intro (congrArg (List.cons u) htail.1) htail.2

-- Helper: every node in `pathToRoot T.parent d u` is active in `T` when `DTreeWF T` and `T.active u`.
private theorem pathToRoot_active_of_wf {K B : Nat} {T : DTree K B} (hwf : DTreeWF T) :
    forall (d : Nat) (u : Fin (3 * K + 1)), T.active u = true ->
      forall w, LMem w (pathToRoot T.parent d u) -> T.active w = true := by
  intro d
  induction d with
  | zero =>
      intro u hu w hw
      simp only [pathToRoot, LMem, List.mem_singleton] at hw
      rw [hw]; exact hu
  | succ d ih =>
      intro u hu w hw
      simp only [pathToRoot] at hw
      by_cases hru : (u == rootNode K) = true
      . simp only [hru, ite_true, LMem, List.mem_singleton] at hw
        rw [hw]; exact hu
      . simp only [hru, Bool.false_eq_true, ite_false] at hw
        have hne : Not (u = rootNode K) := fun h => hru (beq_iff_eq.mpr h)
        cases hwf.2.2.2.2.2.1 u hu hne with | intro p hp =>
        rw [hp.1] at hw
        rcases List.mem_cons.mp hw with rfl | htail
        . exact hu
        . exact ih p hp.2 w htail

-- Helper: every node in `pathToRoot par d u` has its parent (if `!= rootNode K`) also in `pathToRoot par d u`.
private theorem pathToRoot_closed_parent {K : Nat}
    (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1))) :
    forall (d : Nat) (u : Fin (3 * K + 1)), reachesRoot par d u = true ->
      forall w, LMem w (pathToRoot par d u) -> Not (w = rootNode K) ->
        Exists fun p => par w = some p /\ LMem p (pathToRoot par d u) := by
  intro d
  induction d with
  | zero =>
      intro u hu w hw hne
      have hru : u = rootNode K := beq_iff_eq.mp hu
      subst hru
      simp only [pathToRoot, LMem, List.mem_singleton] at hw
      exact absurd hw hne
  | succ d ih =>
      intro u hu w hw hne
      by_cases hru : (u == rootNode K) = true
      . have heq : u = rootNode K := beq_iff_eq.mp hru
        subst heq
        simp only [pathToRoot, beq_self_eq_true, ite_true, LMem, List.mem_singleton] at hw
        exact absurd hw hne
      . simp only [reachesRoot, hru, Bool.false_eq_true, ite_false] at hu
        cases hp : par u with
        | none => rw [hp] at hu; cases hu
        | some p =>
            rw [hp] at hu
            have hpath : pathToRoot par (d + 1) u = u :: pathToRoot par d p := by
              simp [pathToRoot, hru, hp]
            rw [hpath] at hw
            rcases List.mem_cons.mp hw with rfl | htail
            . refine Exists.intro p (And.intro hp ?_)
              rw [hpath]
              have hp_mem : LMem p (pathToRoot par d p) := by
                cases d with
                | zero => exact List.mem_cons_self ..
                | succ d' =>
                    simp only [pathToRoot]
                    by_cases hrp : (p == rootNode K) = true
                    . simp [hrp, LMem]
                    . simp only [hrp, Bool.false_eq_true, ite_false]
                      cases par p <;> exact List.mem_cons_self ..
              exact List.mem_cons_of_mem w hp_mem
            . cases ih p hu w htail hne with | intro q hq =>
              exact Exists.intro q (And.intro hq.1 (by rw [hpath]; exact List.mem_cons_of_mem u hq.2))

-- Helper: any non-head node `w` in `pathToRoot par d u` has an immediate child in `pathToRoot par d u`.
private theorem pathToRoot_has_child_of_ne_head {K : Nat}
    (par : Fin (3 * K + 1) -> Option (Fin (3 * K + 1))) :
    forall (d : Nat) (u : Fin (3 * K + 1)), reachesRoot par d u = true ->
      forall w, LMem w (pathToRoot par d u) -> Not (w = u) ->
        Exists fun ch => LMem ch (pathToRoot par d u) /\ par ch = some w := by
  intro d
  induction d with
  | zero =>
      intro u _ w hw hne
      simp only [pathToRoot, LMem, List.mem_singleton] at hw
      exact absurd hw hne
  | succ d ih =>
      intro u hu w hw hne
      by_cases hru : (u == rootNode K) = true
      . simp only [pathToRoot, hru, ite_true, LMem, List.mem_singleton] at hw
        exact absurd hw hne
      . simp only [reachesRoot, hru, Bool.false_eq_true, ite_false] at hu
        cases hp : par u with
        | none => rw [hp] at hu; cases hu
        | some p =>
            rw [hp] at hu
            have hpath : pathToRoot par (d + 1) u = u :: pathToRoot par d p := by
              simp [pathToRoot, hru, hp]
            rw [hpath] at hw
            rcases List.mem_cons.mp hw with rfl | htail
            . exact absurd rfl hne
            . by_cases hwp : w = p
              . subst hwp
                exact Exists.intro u (And.intro (by rw [hpath]; exact List.mem_cons_self ..) hp)
              . cases ih p hu w htail hwp with | intro ch hch =>
                exact Exists.intro ch (And.intro (by rw [hpath]; exact List.mem_cons_of_mem u hch.1) hch.2)

-- Helper: `skelBlockToDAtoms` variable count matches `.middle` count for `theta` and `0` elsewhere.
private theorem countDVar_skelBlock {K B : Nat} (hB : 0 < B) (theta : Fin (3 * K + 1))
    (blk : List NonRightSym)
    (hbound : forall sym, LMem sym blk -> match sym with | .left j => j < B | .middle k => k < B)
    (x : DVar K B) :
    countDVar x (skelBlockToDAtoms (K := K) hB theta blk) =
      if x.1 = theta then (blk.filter (fun s => s == .middle x.2.val)).length else 0 := by
  induction blk with
  | nil => simp [skelBlockToDAtoms, countDVar]
  | cons sym rest ih =>
      have hsym := hbound sym (List.mem_cons_self ..)
      have ih' := ih (fun s hs => hbound s (List.mem_cons_of_mem _ hs))
      simp only [skelBlockToDAtoms, List.map_cons, countDVar, List.filter_cons]
      simp only [skelBlockToDAtoms, countDVar] at ih'
      cases sym with
      | left j =>
          dsimp only at hsym
          have hne : (NonRightSym.left j == NonRightSym.middle x.2.val) = false :=
            beq_eq_false_iff_ne.mpr (fun h => by cases h)
          simp only [hsym, dite_true, hne, Bool.false_eq_true, ite_false]
          exact ih'
      | middle k =>
          dsimp only at hsym
          have hk : k < B * B + B := Nat.lt_of_lt_of_le hsym (Nat.le_add_left B (B * B))
          simp only [hk, dite_true]
          by_cases hxt : x.1 = theta
          . by_cases hxk : k = x.2.val
            . have hpair : ((theta, Fin.mk k hk) == x) = true := by
                cases x with | mk x1 x2 =>
                dsimp only at hxt hxk
                have h2 : Fin.mk k hk = x2 := Fin.ext hxk
                simp [hxt, h2]
              have hmid : (NonRightSym.middle k == NonRightSym.middle x.2.val) = true := by
                simp [hxk]
              simp only [hxt, ite_true, hpair, hmid, List.length_cons]
              rw [ih']; simp [hxt]
            . have hpair : ((theta, Fin.mk k hk) == x) = false :=
                beq_eq_false_iff_ne.mpr (fun h => hxk (congrArg (fun p : DVar K B => p.2.val) h))
              have hmid : (NonRightSym.middle k == NonRightSym.middle x.2.val) = false :=
                beq_eq_false_iff_ne.mpr (fun h => hxk (NonRightSym.middle.inj h))
              simp only [hxt, ite_true, hpair, hmid, Bool.false_eq_true, ite_false]
              rw [ih']; simp [hxt]
          . have hpair : ((theta, Fin.mk k hk) == x) = false :=
              beq_eq_false_iff_ne.mpr (fun h => hxt (congrArg Prod.fst h).symm)
            simp only [hxt, ite_false, hpair, Bool.false_eq_true]
            rw [ih']; simp [hxt]

-- Helper: `skelBlockToDAtoms` parent-reference count matches `.left` count.
private theorem countDPref_skelBlock {K B : Nat} (hB : 0 < B) (theta : Fin (3 * K + 1))
    (blk : List NonRightSym)
    (hbound : forall sym, LMem sym blk -> match sym with | .left j => j < B | .middle k => k < B)
    (j : Fin B) :
    countDPref j (skelBlockToDAtoms (K := K) hB theta blk) =
      (blk.filter (fun s => s == .left j.val)).length := by
  induction blk with
  | nil => simp [skelBlockToDAtoms, countDPref]
  | cons sym rest ih =>
      have hsym := hbound sym (List.mem_cons_self ..)
      have ih' := ih (fun s hs => hbound s (List.mem_cons_of_mem _ hs))
      simp only [skelBlockToDAtoms, List.map_cons, countDPref, List.filter_cons]
      simp only [skelBlockToDAtoms, countDPref] at ih'
      cases sym with
      | middle k =>
          dsimp only at hsym
          have hk : k < B * B + B := Nat.lt_of_lt_of_le hsym (Nat.le_add_left B (B * B))
          have hne : (NonRightSym.middle k == NonRightSym.left j.val) = false :=
            beq_eq_false_iff_ne.mpr (fun h => by cases h)
          simp only [hk, dite_true, hne, Bool.false_eq_true, ite_false]
          exact ih'
      | left j0 =>
          dsimp only at hsym
          simp only [hsym, dite_true]
          by_cases hjj : j0 = j.val
          . have hf : (Fin.mk j0 hsym == j) = true := beq_iff_eq.mpr (Fin.ext hjj)
            have hl : (NonRightSym.left j0 == NonRightSym.left j.val) = true := by simp [hjj]
            simp only [hf, hl, ite_true, List.length_cons]
            exact congrArg Nat.succ ih'
          . have hf : (Fin.mk j0 hsym == j) = false :=
              beq_eq_false_iff_ne.mpr (fun h => hjj (congrArg Fin.val h))
            have hl : (NonRightSym.left j0 == NonRightSym.left j.val) = false :=
              beq_eq_false_iff_ne.mpr (fun h => hjj (NonRightSym.left.inj h))
            simp only [hf, hl, Bool.false_eq_true, ite_false]
            exact ih'

/-- `extendDTree` preserves `DTreeWF`, preserves unrolling on surviving old nodes, and realizes
    the skeleton blocks at each new leaf `allocNewLeafId T c`. -/
theorem extendDTree_wf_and_ur {K B : Nat} (hK : 0 < K) (hB : 0 < B)
    {T : DTree K B} (hred : IsReducedDTree T)
    {isEmpty : Bool} (hemp : isEmpty = true <-> isEmptyDTree T)
    (parCls : Fin K -> Fin K) (skel : Fin K -> List (List NonRightSym)) (hskel : SkelWF B skel) :
    let T1 := extendDTree hB T isEmpty parCls skel
    DTreeWF T1 /\
    Not (isEmptyDTree T1) /\
    (forall c : Fin K, T1.active (allocNewLeafId T c) = true /\
      T1.leafCls (allocNewLeafId T c) = some c /\
      T1.parent (allocNewLeafId T c) =
        some (if isEmpty then rootNode K else findLeafOfCls T (parCls c))) /\
    (forall u, T.active u = true -> T1.active u = true ->
      forall i : Fin B, urDTree T1 u (T1.bl u i) = urDTree T u (T.bl u i)) /\
    (forall c : Fin K, forall i : Fin B,
      urDTree T1 (allocNewLeafId T c) (T1.bl (allocNewLeafId T c) i) =
        ((skel c).getD i.val []).flatMap (fun sym => match sym with
          | .left j =>
              if isEmpty then []
              else if hj : j < B then
                urDTree T (findLeafOfCls T (parCls c)) (T.bl (findLeafOfCls T (parCls c)) (Fin.mk j hj))
              else []
          | .middle k =>
              if hk : k < B * B + B then [(allocNewLeafId T c, Fin.mk k hk)] else [])) := by
  intro T1
  have hwf := hred.1
  have halloc := allocNewLeafId_spec hred.2.1
  let newId := allocNewLeafId T
  let newPar : Fin K -> Fin (3 * K + 1) := fun c =>
    if isEmpty then rootNode K else findLeafOfCls T (parCls c)
  let rawPar : Fin (3 * K + 1) -> Option (Fin (3 * K + 1)) := fun u =>
    match (List.finRange K).find? (fun c => newId c == u) with
    | some c => some (newPar c)
    | none => if T.active u then T.parent u else none
  have hnew_ne_old : forall (c : Fin K) (u : Fin (3 * K + 1)), T.active u = true -> Not (newId c = u) :=
    fun c u hu heq => by
      have h0 : T.active (newId c) = false := halloc.1 c
      rw [heq, hu] at h0; cases h0
  have hnew_ne_root : forall c : Fin K, Not (newId c = rootNode K) :=
    fun c => hnew_ne_old c (rootNode K) hwf.1
  have hnewPar_active : forall c : Fin K, T.active (newPar c) = true := by
    intro c
    by_cases he : isEmpty = true
    . simp only [newPar, he, ite_true]; exact hwf.1
    . simp only [newPar, he]
      exact (findLeafOfCls_spec hwf (fun hm => he (hemp.mpr hm)) (parCls c)).1
  have hrawPar_old : forall u, T.active u = true -> rawPar u = T.parent u := by
    intro u hu
    simp only [rawPar, find?_finRange_none (fun c => hnew_ne_old c u hu), hu, ite_true]
  have hrawPar_new : forall c : Fin K, rawPar (newId c) = some (newPar c) := by
    intro c
    have hf : (List.finRange K).find? (fun c' => newId c' == newId c) = some c :=
      find?_finRange_inj halloc.2 c
    simp only [rawPar, hf]
  have hpath_old : forall (d : Nat) (u : Fin (3 * K + 1)), T.active u = true ->
      pathToRoot rawPar d u = pathToRoot T.parent d u /\
      reachesRoot rawPar d u = reachesRoot T.parent d u := by
    intro d u hu
    refine pathToRoot_congr T.parent rawPar d u (fun w hw => ?_)
    exact hrawPar_old w (pathToRoot_active_of_wf hwf d u hu w hw)
  have hreach_new : forall c : Fin K, reachesRoot rawPar (3 * K) (newId c) = true /\
      pathToRoot rawPar (3 * K) (newId c) = newId c :: pathToRoot T.parent (3 * K - 1) (newPar c) := by
    intro c
    have hK_le : K <= 3 * K - 1 := by omega
    have hpar_r : reachesRoot T.parent (3 * K - 1) (newPar c) = true :=
      reachesRoot_mono T.parent hK_le (hred.2.2.1 (newPar c) (hnewPar_active c))
    have hpar_raw := hpath_old (3 * K - 1) (newPar c) (hnewPar_active c)
    have h3 : 3 * K = (3 * K - 1) + 1 := by omega
    have hne_r : (newId c == rootNode K) = false := beq_eq_false_iff_ne.mpr (hnew_ne_root c)
    constructor
    . rw [congrArg (fun m => reachesRoot rawPar m (newId c)) h3]
      simp only [reachesRoot, hne_r, Bool.false_eq_true, ite_false, hrawPar_new c, hpar_raw.2]
      exact hpar_r
    . rw [congrArg (fun m => pathToRoot rawPar m (newId c)) h3]
      simp only [pathToRoot, hne_r, Bool.false_eq_true, ite_false, hrawPar_new c]
      exact congrArg (List.cons (newId c)) hpar_raw.1
  have halive_iff : forall u, T1.active u = true <->
      (u = rootNode K \/ Exists fun c : Fin K => LMem u (pathToRoot rawPar (3 * K) (newId c))) := by
    intro u
    simp only [T1, extendDTree, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, isAncestorB,
      memListB_eq_true_iff]
    constructor
    . intro h
      rcases h with rfl | hc
      . exact Or.inl rfl
      . cases hc with | intro c hc => exact Or.inr (Exists.intro c hc.2)
    . intro h
      rcases h with rfl | hc
      . exact Or.inl rfl
      . cases hc with | intro c hc => exact Or.inr (Exists.intro c (And.intro (List.mem_finRange c) hc))
  have halive_new : forall c : Fin K, T1.active (newId c) = true := by
    intro c
    refine (halive_iff (newId c)).mpr (Or.inr (Exists.intro c ?_))
    rw [(hreach_new c).2]; exact List.mem_cons_self ..
  have halive_parent : forall u, T1.active u = true -> Not (u = rootNode K) ->
      Exists fun p => rawPar u = some p /\ T1.active p = true /\ T.active p = true := by
    intro u hu hne
    rcases (halive_iff u).mp hu with hru | hc
    . exact absurd hru hne
    . cases hc with | intro c hc =>
      cases pathToRoot_closed_parent rawPar (3 * K) (newId c) (hreach_new c).1 u hc hne with
      | intro p hp =>
          have hp_alive : T1.active p = true :=
            (halive_iff p).mpr (Or.inr (Exists.intro c hp.2))
          have hp_old : T.active p = true := by
            rw [(hreach_new c).2] at hc hp
            rcases List.mem_cons.mp hc with rfl | htail
            . rw [hrawPar_new c] at hp
              cases Option.some.inj hp.1; exact hnewPar_active c
            . have hu_old : T.active u = true :=
                pathToRoot_active_of_wf hwf (3 * K - 1) (newPar c) (hnewPar_active c) u htail
              rw [hrawPar_old u hu_old] at hp
              cases hwf.2.2.2.2.2.1 u hu_old hne with | intro p' hp' =>
              rw [hp.1] at hp'; cases Option.some.inj hp'.1; exact hp'.2
          exact Exists.intro p (And.intro hp.1 (And.intro hp_alive hp_old))
  have hT1_par_eq_raw : forall u, T1.active u = true -> T1.parent u = rawPar u := by
    intro u hu
    dsimp only [T1, extendDTree] at hu
    dsimp only [T1, extendDTree]
    simp [hu, rawPar, newId, newPar]
  have hT1_leaf_eq : forall u, T1.active u = true ->
      T1.leafCls u = (List.finRange K).find? (fun c => newId c == u) := by
    intro u hu
    dsimp only [T1, extendDTree] at hu
    dsimp only [T1, extendDTree]
    simp [hu, newId]
  have hT1_bl_eq : forall u i, T1.active u = true ->
      T1.bl u i =
        match (List.finRange K).find? (fun c => newId c == u) with
        | some c => skelBlockToDAtoms hB u ((skel c).getD i.val [])
        | none => T.bl u i := by
    intro u i hu
    dsimp only [T1, extendDTree] at hu
    dsimp only [T1, extendDTree]
    simp [hu, newId]
  have hT1_inact : forall u, T1.active u = false ->
      T1.parent u = none /\ T1.leafCls u = none /\ forall i, T1.bl u i = [] := by
    intro u hu
    dsimp only [T1, extendDTree] at hu
    dsimp only [T1, extendDTree]
    simp [hu]
  have hT1_path_eq : forall (d : Nat) (u : Fin (3 * K + 1)),
      T1.active u = true -> reachesRoot rawPar d u = true ->
      pathToRoot T1.parent d u = pathToRoot rawPar d u /\
      reachesRoot T1.parent d u = true := by
    intro d u hu hr
    have hcongr := pathToRoot_congr rawPar T1.parent d u (fun w hw => by
      have hw_alive : T1.active w = true := by
        rcases (halive_iff u).mp hu with rfl | hc
        . have h0 : pathToRoot rawPar d (rootNode K) = [rootNode K] := by
            cases d <;> simp [pathToRoot]
          rw [h0] at hw
          simp only [LMem, List.mem_singleton] at hw
          rw [hw]; exact hu
        . cases hc with | intro c hc =>
          have hsub : forall (m : Nat) (v : Fin (3 * K + 1)),
              reachesRoot rawPar m v = true ->
              LMem v (pathToRoot rawPar (3 * K) (newId c)) ->
              forall z, LMem z (pathToRoot rawPar m v) ->
                LMem z (pathToRoot rawPar (3 * K) (newId c)) := by
            intro m
            induction m with
            | zero =>
                intro v _ hv z hz
                simp only [pathToRoot, LMem, List.mem_singleton] at hz
                rw [hz]; exact hv
            | succ m ihm =>
                intro v hmv hv z hz
                by_cases hrv : (v == rootNode K) = true
                . simp only [pathToRoot, hrv, ite_true, LMem, List.mem_singleton] at hz
                  rw [hz]; exact hv
                . simp only [reachesRoot, hrv, Bool.false_eq_true, ite_false] at hmv
                  cases hp : rawPar v with
                  | none => rw [hp] at hmv; cases hmv
                  | some p =>
                      rw [hp] at hmv
                      have hne_v : Not (v = rootNode K) := fun h => hrv (beq_iff_eq.mpr h)
                      cases pathToRoot_closed_parent rawPar (3 * K) (newId c) (hreach_new c).1 v hv hne_v with
                      | intro p' hp' =>
                          rw [hp] at hp'
                          cases Option.some.inj hp'.1
                          simp only [pathToRoot, hrv, Bool.false_eq_true, ite_false, hp] at hz
                          rcases List.mem_cons.mp hz with rfl | hzt
                          . exact hv
                          . exact ihm p hmv hp'.2 z hzt
          exact (halive_iff w).mpr (Or.inr (Exists.intro c (hsub d u hr hc w hw)))
      exact hT1_par_eq_raw w hw_alive)
    exact And.intro hcongr.1 (hcongr.2.trans hr)
  have hT1_reach : forall u, T1.active u = true -> reachesRoot T1.parent (3 * K) u = true := by
    intro u hu
    rcases (halive_iff u).mp hu with rfl | hc
    . have h3 : 3 * K = (3 * K - 1) + 1 := by omega
      rw [congrArg (fun m => reachesRoot T1.parent m (rootNode K)) h3]
      simp [reachesRoot]
    . cases hc with | intro c hc =>
      have hr := ((pathToRoot_nodup_and_len rawPar (3 * K) (newId c) (hreach_new c).1).2.1 u hc).1
      exact (hT1_path_eq (3 * K) u hu hr).2
  have hleaf_new : forall u, T1.active u = true ->
      forall c : Fin K, T1.leafCls u = some c <-> u = newId c := by
    intro u hu c
    rw [hT1_leaf_eq u hu]
    constructor
    . intro hf
      have hpred : (newId c == u) = true := List.find?_some (p := fun c => newId c == u) hf
      exact (beq_iff_eq.mp hpred).symm
    . intro heq; subst heq; exact find?_finRange_inj halloc.2 c
  have hchildren_new : forall c : Fin K, dtreeChildren T1 (newId c) = [] := by
    intro c
    refine List.filter_eq_nil_iff.mpr (fun v _ => ?_)
    simp only [Bool.and_eq_true, beq_iff_eq]
    intro h
    have hv_ne : Not (v = rootNode K) := by
      intro hvr; subst hvr
      have hp0 : T1.parent (rootNode K) = none := by
        rw [hT1_par_eq_raw _ ((halive_iff _).mpr (Or.inl rfl)), hrawPar_old _ hwf.1, hwf.2.1]
      rw [hp0] at h; cases h.2
    cases halive_parent v h.1 hv_ne with | intro p hp =>
    rw [hT1_par_eq_raw v h.1, hp.1] at h
    have hp_eq : p = newId c := Option.some.inj h.2
    exact hnew_ne_old c p hp.2.2 hp_eq.symm
  have hchildren_old_nonempty : forall u, T1.active u = true -> Not (u = rootNode K) ->
      (forall c : Fin K, Not (u = newId c)) -> Not (dtreeChildren T1 u = []) := by
    intro u hu hne hnotnew hempty
    rcases (halive_iff u).mp hu with hru | hc
    . exact hne hru
    . cases hc with | intro c hc =>
      cases pathToRoot_has_child_of_ne_head rawPar (3 * K) (newId c) (hreach_new c).1 u hc (hnotnew c) with
      | intro ch hch =>
          have hch_alive : T1.active ch = true := (halive_iff ch).mpr (Or.inr (Exists.intro c hch.1))
          have hmem := List.filter_eq_nil_iff.mp hempty ch (List.mem_finRange ch)
          apply hmem
          simp [hch_alive, hT1_par_eq_raw ch hch_alive, hch.2]
  have hT1_old_act : forall u, T1.active u = true -> (forall c : Fin K, Not (u = newId c)) -> T.active u = true := by
    intro u hu hnotnew
    rcases (halive_iff u).mp hu with rfl | hc
    . exact hwf.1
    . cases hc with | intro c hc =>
      rw [(hreach_new c).2] at hc
      rcases List.mem_cons.mp hc with huc | htail
      . exact absurd huc (hnotnew c)
      . exact pathToRoot_active_of_wf hwf (3 * K - 1) (newPar c) (hnewPar_active c) u htail
  have hbl_old : forall u i, T1.active u = true -> (forall c : Fin K, Not (u = newId c)) ->
      T1.bl u i = T.bl u i := by
    intro u i hu hnotnew
    rw [hT1_bl_eq u i hu, find?_finRange_none (fun c h => hnotnew c h.symm)]
  have hbl_new : forall c i, T1.bl (newId c) i = skelBlockToDAtoms hB (newId c) ((skel c).getD i.val []) := by
    intro c i
    rw [hT1_bl_eq (newId c) i (halive_new c), find?_finRange_inj halloc.2 c]
  have hT1_wf : DTreeWF T1 := by
    have hact_r : T1.active (rootNode K) = true := (halive_iff _).mpr (Or.inl rfl)
    have hpar_r : T1.parent (rootNode K) = none := by
      rw [hT1_par_eq_raw _ hact_r, hrawPar_old _ hwf.1, hwf.2.1]
    have hleaf_r : T1.leafCls (rootNode K) = none := by
      rw [hT1_leaf_eq _ hact_r, find?_finRange_none hnew_ne_root]
    have hbl_r : forall i, T1.bl (rootNode K) i = [] := by
      intro i
      rw [hbl_old (rootNode K) i hact_r (fun c h => hnew_ne_root c h.symm)]
      exact hwf.2.2.2.1 i
    refine And.intro hact_r (And.intro hpar_r (And.intro hleaf_r (And.intro hbl_r
      (And.intro hT1_inact (And.intro ?_ (And.intro hT1_reach (And.intro ?_ (And.intro ?_ ?_))))))))
    . intro u hu hne
      cases halive_parent u hu hne with | intro p hp =>
      exact Exists.intro p (And.intro (by rw [hT1_par_eq_raw u hu]; exact hp.1) hp.2.1)
    . refine Or.inr (And.intro ?_ ?_)
      . intro c
        exact Exists.intro (newId c) (And.intro (halive_new c) (And.intro
          ((hleaf_new (newId c) (halive_new c) c).mpr rfl)
          (fun v hv hlc => (hleaf_new v hv c).mp hlc)))
      . intro u hu hne
        by_cases hex : Exists fun c : Fin K => u = newId c
        . cases hex with | intro c hc =>
          subst hc
          have hlc := (hleaf_new (newId c) hu c).mpr rfl
          exact Iff.intro (fun _ => hchildren_new c) (fun _ => by simp [hlc])
        . have hnotnew : forall c : Fin K, Not (u = newId c) := fun c h => hex (Exists.intro c h)
          have hlc_none : T1.leafCls u = none := by
            rw [hT1_leaf_eq u hu, find?_finRange_none (fun c h => hnotnew c h.symm)]
          have hch_ne := hchildren_old_nonempty u hu hne hnotnew
          exact Iff.intro (fun h => by simp [hlc_none] at h) (fun h => absurd h hch_ne)
    . intro x
      by_cases hxnew : Exists fun c : Fin K => x.1 = newId c
      . cases hxnew with | intro c hc =>
        have hterm_eq : forall u : Fin (3 * K + 1),
            (if T1.active u then countDVarNode x (T1.bl u) else 0) =
              if u = newId c then countDVarNode x (T1.bl (newId c)) else 0 := by
          intro u
          by_cases huc : u = newId c
          . subst huc; simp [halive_new c]
          . simp only [huc, ite_false]
            by_cases hua : T1.active u = true
            . simp only [hua, ite_true]
              have hzero_i : forall i : Fin B, countDVar x (T1.bl u i) = 0 := by
                intro i
                by_cases hu_other : Exists fun c' : Fin K => u = newId c'
                . cases hu_other with | intro c' hc' =>
                  subst hc'
                  rw [hbl_new c' i, countDVar_skelBlock hB (newId c') _ (fun sym hs => by
                    by_cases hi : i.val < (skel c').length
                    . simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at hs
                      exact (hskel c').2.1 _ sym (List.getElem_mem hi) hs
                    . simp only [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hi), Option.getD_none] at hs
                      cases hs)]
                  have hne_x : Not (x.1 = newId c') := fun h => huc (hc.symm.trans h).symm
                  simp [hne_x]
                . have hnot_u : forall c' : Fin K, Not (u = newId c') := fun c' h => hu_other (Exists.intro c' h)
                  rw [hbl_old u i hua hnot_u]
                  refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr (fun a ha => ?_))
                  cases a with
                  | pref _ => simp
                  | var y =>
                      have hy := hred.2.2.2.1 u i (.var y) ha
                      dsimp only at hy
                      have hne_yx : Not (y = x) := fun h => by
                        have h1 : u = newId c := hy.symm.trans ((congrArg Prod.fst h).trans hc)
                        exact huc h1
                      simp [hne_yx]
              unfold countDVarNode
              have hrew : (fun acc (i : Fin B) => acc + countDVar x (T1.bl u i)) =
                  (fun acc (_ : Fin B) => acc + 0) := by funext acc i; rw [hzero_i i]
              rw [hrew, foldl_add_zero]
            . simp [hua]
        unfold countDVarTree
        have hrew : (fun acc (u : Fin (3 * K + 1)) => acc + if T1.active u then countDVarNode x (T1.bl u) else 0) =
            (fun acc u => acc + if u = newId c then countDVarNode x (T1.bl (newId c)) else 0) := by
          funext acc u; rw [hterm_eq u]
        rw [hrew, foldl_add_ite_eq (newId c) _ (List.finRange (3 * K + 1)) (List.nodup_finRange _)]
        simp only [LMem, List.mem_finRange, ite_true]
        unfold countDVarNode
        have hrew_b : (fun acc (i : Fin B) => acc + countDVar x (T1.bl (newId c) i)) =
            (fun acc i => acc + (((skel c).getD i.val []).filter (fun s => s == .middle x.2.val)).length) := by
          funext acc i
          rw [hbl_new c i, countDVar_skelBlock hB (newId c) _ (fun sym hs => by
            by_cases hi : i.val < (skel c).length
            . simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at hs
              exact (hskel c).2.1 _ sym (List.getElem_mem hi) hs
            . simp only [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hi), Option.getD_none] at hs
              cases hs)]
          simp [hc]
        rw [hrew_b]
        exact (hskel c).2.2.2 x.2.val
      . have hnot_x : forall c : Fin K, Not (x.1 = newId c) := fun c h => hxnew (Exists.intro c h)
        have hle_u : forall u : Fin (3 * K + 1),
            (if T1.active u then countDVarNode x (T1.bl u) else 0) <=
              if T.active u then countDVarNode x (T.bl u) else 0 := by
          intro u
          by_cases hua : T1.active u = true
          . simp only [hua, ite_true]
            by_cases hu_new : Exists fun c : Fin K => u = newId c
            . cases hu_new with | intro c hc =>
              subst hc
              have hzero : countDVarNode x (T1.bl (newId c)) = 0 := by
                unfold countDVarNode
                have hrew : (fun acc (i : Fin B) => acc + countDVar x (T1.bl (newId c) i)) =
                    (fun acc (_ : Fin B) => acc + 0) := by
                  funext acc i
                  rw [hbl_new c i, countDVar_skelBlock hB (newId c) _ (fun sym hs => by
                    by_cases hi : i.val < (skel c).length
                    . simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at hs
                      exact (hskel c).2.1 _ sym (List.getElem_mem hi) hs
                    . simp only [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hi), Option.getD_none] at hs
                      cases hs)]
                  simp [hnot_x c]
                rw [hrew, foldl_add_zero]
              rw [hzero]; exact Nat.zero_le _
            . have hnot_u : forall c : Fin K, Not (u = newId c) := fun c h => hu_new (Exists.intro c h)
              have hu_old := hT1_old_act u hua hnot_u
              simp only [hu_old, ite_true]
              have hbl_eq : T1.bl u = T.bl u := funext (fun i => hbl_old u i hua hnot_u)
              rw [hbl_eq]; exact Nat.le_refl _
          . simp only [hua, Bool.false_eq_true, ite_false]; exact Nat.zero_le _
        exact Nat.le_trans (foldl_add_le _ _ (List.finRange (3 * K + 1)) (fun u _ => hle_u u))
          (hwf.2.2.2.2.2.2.2.2.1 x)
    . intro u hu j
      by_cases hu_new : Exists fun c : Fin K => u = newId c
      . cases hu_new with | intro c hc =>
        subst hc
        unfold countDPrefNode
        have hrew : (fun acc (i : Fin B) => acc + countDPref j (T1.bl (newId c) i)) =
            (fun acc i => acc + (((skel c).getD i.val []).filter (fun s => s == .left j.val)).length) := by
          funext acc i
          rw [hbl_new c i, countDPref_skelBlock hB (newId c) _ (fun sym hs => by
            by_cases hi : i.val < (skel c).length
            . simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at hs
              exact (hskel c).2.1 _ sym (List.getElem_mem hi) hs
            . simp only [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hi), Option.getD_none] at hs
              cases hs)]
        rw [hrew]
        exact (hskel c).2.2.1 j.val
      . have hnot_u : forall c : Fin K, Not (u = newId c) := fun c h => hu_new (Exists.intro c h)
        have hu_old := hT1_old_act u hu hnot_u
        have hbl_eq : T1.bl u = T.bl u := funext (fun i => hbl_old u i hu hnot_u)
        rw [hbl_eq]
        exact hwf.2.2.2.2.2.2.2.2.2 u hu_old j
  have hT1_ne : Not (isEmptyDTree T1) := by
    intro h
    let c0 : Fin K := Fin.mk 0 hK
    have ha := halive_new c0
    rw [h.2.1 (newId c0) (hnew_ne_root c0)] at ha
    cases ha
  have hur_old : forall u, T.active u = true -> T1.active u = true ->
      forall i : Fin B, urDTree T1 u (T1.bl u i) = urDTree T u (T.bl u i) := by
    have haux : forall (d : Nat) (u : Fin (3 * K + 1)),
        T.active u = true -> T1.active u = true -> reachesRoot T.parent d u = true ->
        forall (n : Nat), d < n -> forall mu : List (DAtom K B),
          urFuel T1 n u mu = urFuel T n u mu := by
      intro d
      induction d with
      | zero =>
          intro u _ _ hru n hn mu
          have heq : u = rootNode K := beq_iff_eq.mp hru
          subst heq
          cases n with
          | zero => omega
          | succ n' => simp only [urFuel, hT1_wf.2.1, hwf.2.1]
      | succ d ih =>
          intro u hu hu1 hru n hn mu
          cases n with
          | zero => omega
          | succ n' =>
              by_cases hr : (u == rootNode K) = true
              . have heq : u = rootNode K := beq_iff_eq.mp hr
                subst heq; simp only [urFuel, hT1_wf.2.1, hwf.2.1]
              . have hne : Not (u = rootNode K) := fun h => hr (beq_iff_eq.mpr h)
                cases halive_parent u hu1 hne with | intro p hp =>
                have hpar_T : T.parent u = some p := by
                  rw [<- hrawPar_old u hu]; exact hp.1
                have hpar_T1 : T1.parent u = some p := by
                  rw [hT1_par_eq_raw u hu1]; exact hp.1
                simp only [reachesRoot, hr, Bool.false_eq_true, ite_false, hpar_T] at hru
                simp only [urFuel, hpar_T1, hpar_T]
                congr 1; funext a
                cases a with
                | var x => rfl
                | pref j =>
                    dsimp only
                    rw [hbl_old p j hp.2.1 (fun c h => hnew_ne_old c p hp.2.2 h.symm)]
                    exact ih p hp.2.2 hp.2.1 hru n' (by omega) (T.bl p j)
    intro u hu hu1 i
    rw [hbl_old u i hu1 (fun c h => hnew_ne_old c u hu h.symm)]
    exact haux (3 * K) u hu hu1 (hwf.2.2.2.2.2.2.1 u hu) (3 * K + 1) (Nat.lt_succ_self _) (T.bl u i)
  refine And.intro hT1_wf (And.intro hT1_ne (And.intro ?_ (And.intro hur_old ?_)))
  . intro c
    refine And.intro (halive_new c) (And.intro ((hleaf_new (newId c) (halive_new c) c).mpr rfl) ?_)
    rw [hT1_par_eq_raw (newId c) (halive_new c), hrawPar_new c]
  . intro c i
    rw [hbl_new c i]
    have hpar_c : T1.parent (newId c) = some (newPar c) := by
      rw [hT1_par_eq_raw (newId c) (halive_new c), hrawPar_new c]
    have hpar_alive : T1.active (newPar c) = true := by
      cases halive_parent (newId c) (halive_new c) (hnew_ne_root c) with | intro p hp =>
      rw [hrawPar_new c] at hp
      cases Option.some.inj hp.1; exact hp.2.1
    have hreach_c : reachesRoot T1.parent (3 * K) (newId c) = true := hT1_reach (newId c) (halive_new c)
    have hblk_bound : forall sym, LMem sym ((skel c).getD i.val []) ->
        match sym with | .left j => j < B | .middle k => k < B := fun sym hs => by
      by_cases hi : i.val < (skel c).length
      . simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at hs
        exact (hskel c).2.1 _ sym (List.getElem_mem hi) hs
      . simp only [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hi), Option.getD_none] at hs
        cases hs
    suffices hms : forall ms : List NonRightSym,
        (forall sym, LMem sym ms -> match sym with | .left j => j < B | .middle k => k < B) ->
        urDTree T1 (newId c) (skelBlockToDAtoms hB (newId c) ms) =
          ms.flatMap (fun sym => match sym with
            | .left j =>
                if isEmpty then []
                else if hj : j < B then
                  urDTree T (findLeafOfCls T (parCls c)) (T.bl (findLeafOfCls T (parCls c)) (Fin.mk j hj))
                else []
            | .middle k =>
                if hk : k < B * B + B then [(newId c, Fin.mk k hk)] else []) from
      hms ((skel c).getD i.val []) hblk_bound
    intro ms hms
    induction ms with
    | nil => simp [skelBlockToDAtoms, urDTree, urFuel]
    | cons sym rest ih =>
        have hsym := hms sym (List.mem_cons_self ..)
        have ih' := ih (fun s hs => hms s (List.mem_cons_of_mem _ hs))
        have hcons : skelBlockToDAtoms hB (newId c) (sym :: rest) =
            skelBlockToDAtoms hB (newId c) [sym] ++ skelBlockToDAtoms hB (newId c) rest := rfl
        rw [hcons, urDTree_append, ih']
        simp only [List.flatMap_cons]
        congr 1
        cases sym with
        | middle k =>
            dsimp only at hsym
            have hk : k < B * B + B := Nat.lt_of_lt_of_le hsym (Nat.le_add_left B (B * B))
            simp [skelBlockToDAtoms, hk, urDTree_var]
        | left j =>
            dsimp only at hsym
            simp only [skelBlockToDAtoms, List.map_cons, List.map_nil, hsym, dite_true]
            rw [urDTree_pref T1 hT1_wf.2.1 hpar_c hreach_c (Fin.mk j hsym)]
            rw [hur_old (newPar c) (hnewPar_active c) hpar_alive (Fin.mk j hsym)]
            by_cases he : isEmpty = true
            . simp only [he, ite_true, newPar, hwf.2.2.2.1]
              simp [urDTree, urFuel]
            . simp only [he, Bool.false_eq_true, ite_false, newPar]

-- Helper: check whether a `FactoredAtom` is `.abstract target`.
private def isAbsTarget {Gamma D : Type} (target : AbsOrigin) : FactoredAtom Gamma D -> Bool
  | .abstract a => a == target
  | .concrete _ _ _ => false

-- Helper: number one non-right run of factored atoms sequentially from `(lIdx, mIdx)`.
private def numberRunAux {Gamma D : Type} (lIdx mIdx : Nat) :
    List (FactoredAtom Gamma D) -> Prod (List NonRightSym) (Prod Nat Nat)
  | [] => ([], (lIdx, mIdx))
  | a :: rest =>
      match a with
      | .abstract .left =>
          let r := numberRunAux (lIdx + 1) mIdx rest
          (.left lIdx :: r.1, r.2)
      | .abstract .middle =>
          let r := numberRunAux lIdx (mIdx + 1) rest
          (.middle mIdx :: r.1, r.2)
      | _ => numberRunAux lIdx mIdx rest

-- Helper: number all non-right runs sequentially starting from `(lIdx, mIdx)`.
private def numberRunsAux {Gamma D : Type} (lIdx mIdx : Nat) :
    List (List (FactoredAtom Gamma D)) -> List (List NonRightSym)
  | [] => []
  | run :: runs =>
      let res := numberRunAux lIdx mIdx run
      res.1 :: numberRunsAux res.2.1 res.2.2 runs

/-- Transparent non-right skeleton extractor on `fOutAll` factored outputs. -/
def skelOfAll {Gamma D : Type} (xs : List (FactoredAtom Gamma D)) : List (List NonRightSym) :=
  numberRunsAux 0 0 (maximalRuns (fun a => match a with | .abstract .right => false | _ => true) xs)

-- Helper: region tag (`left`/`middle`/`right`) of an origin `o` under lengths `(nL, nM)`.
private def originRegionOf (nL nM o : Nat) : AbsOrigin :=
  if o <= nL then .left else if o <= nL + nM then .middle else .right

-- Helper: collapse an `OriginWord` into adjacent maximal same-region blocks.
private def collapseByRegion {Gamma D : Type} (nL nM : Nat) :
    OriginWord Gamma D -> List (Prod AbsOrigin (OriginWord Gamma D))
  | [] => []
  | t :: ts =>
      let r := originRegionOf nL nM t.2.2
      match collapseByRegion nL nM ts with
      | [] => [(r, [t])]
      | (r', blk) :: rest =>
          if r = r' then (r', t :: blk) :: rest else (r, [t]) :: (r', blk) :: rest

-- Helper: `collapseByRegion` on a nonempty word is never empty.
private theorem collapseByRegion_cons_ne_nil {Gamma D : Type} (nL nM : Nat)
    (t : OriginTriple Gamma D) (ts : OriginWord Gamma D) :
    Not (collapseByRegion nL nM (t :: ts) = []) := by
  intro h
  simp only [collapseByRegion] at h
  cases hts : collapseByRegion nL nM ts with
  | nil => rw [hts] at h; cases h
  | cons hd _ =>
      cases hd with | mk r' blk =>
      rw [hts] at h
      by_cases he : originRegionOf nL nM t.2.2 = r' <;> simp [he] at h

-- Helper: `maximalRuns p (x :: xs)` is never empty when `p x = true`.
private theorem maximalRuns_cons_ne_nil {alpha : Type} (p : alpha -> Bool)
    (x : alpha) (xs : List alpha) (hpx : p x = true) :
    Not (maximalRuns p (x :: xs) = []) := by
  intro h
  simp only [maximalRuns, hpx, ite_true] at h
  cases xs with
  | nil => cases h
  | cons y ys =>
      by_cases hpy : p y = true
      . simp only [hpy, ite_true] at h
        cases hmr : maximalRuns p (y :: ys) with
        | nil => rw [hmr] at h; cases h
        | cons _ _ => rw [hmr] at h; cases h
      . simp [hpy] at h

-- Helper: single-step unfolding of `maximalRuns p (x :: y :: ys)` without unfolding the tail.
private theorem maximalRuns_cons_cons {alpha : Type} (p : alpha -> Bool)
    (x y : alpha) (ys : List alpha) :
    maximalRuns p (x :: y :: ys) =
      if p x then
        if p y then
          match maximalRuns p (y :: ys) with
          | [] => [[x]]
          | r :: rs => (x :: r) :: rs
        else [x] :: maximalRuns p (y :: ys)
      else maximalRuns p (y :: ys) := by
  by_cases hpx : p x = true
  . by_cases hpy : p y = true
    . simp only [hpx, hpy, ite_true]
      conv => lhs; unfold maximalRuns
      simp only [hpx, hpy, ite_true]
      rfl
    . have htail : maximalRuns p (y :: ys) = maximalRuns p ys := by
        conv => lhs; unfold maximalRuns
        simp only [hpy, Bool.false_eq_true, ite_false]
      conv => lhs; unfold maximalRuns
      simp only [hpx, hpy, ite_true, Bool.false_eq_true, ite_false, htail]
  . simp only [hpx, Bool.false_eq_true, ite_false]
    conv => lhs; unfold maximalRuns
    simp only [hpx, Bool.false_eq_true, ite_false]

-- Helper: every element of every block in `maximalRuns p xs` satisfies `p`.
private theorem maximalRuns_mem_pred {alpha : Type} (p : alpha -> Bool) :
    forall (xs : List alpha) (blk : List alpha),
      LMem blk (maximalRuns p xs) -> forall x, LMem x blk -> p x = true
  | [], _, h => by cases h
  | [x], blk, hblk => by
      intro a ha
      by_cases hpx : p x = true
      . simp only [maximalRuns, hpx, ite_true, LMem, List.mem_singleton] at hblk
        rw [hblk] at ha; simp only [LMem, List.mem_singleton] at ha; rw [ha]; exact hpx
      . simp only [maximalRuns, hpx, Bool.false_eq_true, ite_false] at hblk; cases hblk
  | x :: y :: ys, blk, hblk => by
      intro a ha
      have ih := maximalRuns_mem_pred p (y :: ys)
      rw [maximalRuns_cons_cons] at hblk
      by_cases hpx : p x = true
      . simp only [hpx, ite_true] at hblk
        by_cases hpy : p y = true
        . simp only [hpy, ite_true] at hblk
          cases hmr : maximalRuns p (y :: ys) with
          | nil => exact absurd hmr (maximalRuns_cons_ne_nil p y ys hpy)
          | cons r rs =>
              rw [hmr] at hblk
              rcases List.mem_cons.mp hblk with rfl | hb'
              . rcases List.mem_cons.mp ha with rfl | ha'
                . exact hpx
                . exact ih r (by rw [hmr]; exact List.mem_cons_self ..) a ha'
              . exact ih blk (by rw [hmr]; exact List.mem_cons_of_mem _ hb') a ha
        . simp only [hpy, Bool.false_eq_true, ite_false] at hblk
          rcases List.mem_cons.mp hblk with rfl | hb'
          . simp only [LMem, List.mem_singleton] at ha; rw [ha]; exact hpx
          . exact ih blk hb' a ha
      . simp only [hpx, Bool.false_eq_true, ite_false] at hblk
        exact ih blk hblk a ha

-- Helper: `fOutAll` equals mapping `.abstract Prod.fst` over `collapseByRegion`.
private theorem fOutAll_eq_collapseByRegion {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u v w : Dataword Sigma D) :
    fOutAll f u v w = (collapseByRegion u.length v.length (f.run (u ++ v ++ w))).map
      (fun p => FactoredAtom.abstract p.1) := by
  unfold fOutAll factorOut3
  suffices h : forall out : OriginWord Gamma D,
      collapseAbstract (out.map (maskAtom3 true true true u.length v.length)) =
        (collapseByRegion u.length v.length out).map (fun p => FactoredAtom.abstract p.1) from
    h (f.run (u ++ v ++ w))
  intro out
  induction out with
  | nil => rfl
  | cons t ts ih =>
      have hmask : maskAtom3 (Gamma := Gamma) (D := D) true true true u.length v.length t =
          .abstract (originRegionOf u.length v.length t.2.2) := by
        unfold maskAtom3 originRegionOf
        by_cases h1 : t.2.2 <= u.length
        . simp [h1]
        . by_cases h2 : t.2.2 <= u.length + v.length <;> simp [h1, h2]
      simp only [List.map_cons, collapseAbstract, ih, hmask, collapseByRegion]
      cases hcr : collapseByRegion u.length v.length ts with
      | nil => simp [consCollapse]
      | cons hd rest =>
          cases hd with | mk r' blk =>
          simp only [List.map_cons, consCollapse]
          by_cases heq : originRegionOf u.length v.length t.2.2 = r'
          . subst heq; simp
          . simp [heq]

-- Helper: filtering `collapseByRegion` for a single target `AbsOrigin` equals `maximalRuns`.
private theorem collapseByRegion_filterMap_eq {Gamma D : Type} (nL nM : Nat)
    (target : AbsOrigin) (out : OriginWord Gamma D) :
    (collapseByRegion nL nM out).filterMap (fun p => if p.1 = target then some p.2 else none) =
      maximalRuns (fun t => originRegionOf nL nM t.2.2 == target) out := by
  have haux : forall os : OriginWord Gamma D,
      (collapseByRegion nL nM os).filterMap (fun p => if p.1 = target then some p.2 else none) =
        maximalRuns (fun t => originRegionOf nL nM t.2.2 == target) os /\
      (forall p rest, collapseByRegion nL nM os = p :: rest ->
        match os with | [] => False | t :: _ => p.1 = originRegionOf nL nM t.2.2) := by
    intro os
    induction os with
    | nil => exact And.intro rfl (fun _ _ h => by cases h)
    | cons t ts ih =>
        cases hts : collapseByRegion nL nM ts with
        | nil =>
            have hnil : ts = [] := by
              cases ts with
              | nil => rfl
              | cons t2 ts2 => exact absurd hts (collapseByRegion_cons_ne_nil nL nM t2 ts2)
            subst hnil
            constructor
            . simp only [collapseByRegion, List.filterMap_cons, List.filterMap_nil, maximalRuns]
              by_cases h1 : originRegionOf nL nM t.2.2 = target
              . simp [h1]
              . simp [h1, beq_eq_false_iff_ne.mpr h1]
            . intro p rest hcr
              simp only [collapseByRegion, List.cons.injEq] at hcr
              rw [<- hcr.1]
        | cons hd rest =>
            cases hd with | mk r' blk =>
            have hts_ne : Exists fun t2 => Exists fun ts2 => ts = t2 :: ts2 := by
              cases ts with
              | nil => simp [collapseByRegion] at hts
              | cons t2 ts2 => exact Exists.intro t2 (Exists.intro ts2 rfl)
            cases hts_ne with | intro t2 ht2 =>
            cases ht2 with | intro ts2 hts_eq =>
            have hr' : r' = originRegionOf nL nM t2.2.2 := by
              have h0 := ih.2 (r', blk) rest hts
              simpa [hts_eq] using h0
            have ih1 := ih.1
            rw [hts] at ih1
            constructor
            . simp only [collapseByRegion, hts]
              rw [hts_eq, maximalRuns_cons_cons, <- hts_eq, <- ih1]
              by_cases h1 : originRegionOf nL nM t.2.2 = target
              . by_cases h2 : originRegionOf nL nM t2.2.2 = target
                . have hrr : originRegionOf nL nM t.2.2 = r' := h1.trans (h2.symm.trans hr'.symm)
                  have hr't : r' = target := hr'.trans h2
                  simp [hrr, hr't, h2]
                . have hr'nt : Not (r' = target) := fun e => h2 (hr'.symm.trans e)
                  simp [h1, hr'nt, Ne.symm hr'nt, beq_eq_false_iff_ne.mpr h2]
              . by_cases hrr : originRegionOf nL nM t.2.2 = r'
                . have hr'nt : Not (r' = target) := fun e => h1 (hrr.trans e)
                  simp [hrr, hr'nt]
                . simp [hrr, h1, beq_eq_false_iff_ne.mpr h1]
            . intro p rest2 hcr
              simp only [collapseByRegion, hts] at hcr
              by_cases hrr : originRegionOf nL nM t.2.2 = r'
              . simp only [hrr, ite_true, List.cons.injEq] at hcr
                rw [<- hcr.1, <- hrr]
              . simp only [hrr, ite_false, List.cons.injEq] at hcr
                rw [<- hcr.1]
  exact (haux out).1

-- Helper: non-right maximal runs of `collapseByRegion` flatten to `maximalRuns (o <= nL + nM)`.
private theorem collapseByRegion_nonRight_eq {Gamma D : Type} (nL nM : Nat)
    (out : OriginWord Gamma D) :
    (maximalRuns (fun p : Prod AbsOrigin (OriginWord Gamma D) => decide (Not (p.1 = .right)))
      (collapseByRegion nL nM out)).map (List.flatMap Prod.snd) =
      maximalRuns (fun t => decide (t.2.2 <= nL + nM)) out := by
  have hreg_nr : forall o : Nat, Not (originRegionOf nL nM o = .right) <-> o <= nL + nM := by
    intro o; unfold originRegionOf
    by_cases h1 : o <= nL
    . simp [h1]; omega
    . by_cases h2 : o <= nL + nM <;> simp [h1, h2]
  have haux : forall os : OriginWord Gamma D,
      (maximalRuns (fun p : Prod AbsOrigin (OriginWord Gamma D) => decide (Not (p.1 = .right)))
        (collapseByRegion nL nM os)).map (List.flatMap Prod.snd) =
        maximalRuns (fun t => decide (t.2.2 <= nL + nM)) os /\
      (forall p rest, collapseByRegion nL nM os = p :: rest ->
        match os with | [] => False | t :: _ => p.1 = originRegionOf nL nM t.2.2) := by
    intro os
    induction os with
    | nil => exact And.intro rfl (fun _ _ h => by cases h)
    | cons t ts ih =>
        cases hts : collapseByRegion nL nM ts with
        | nil =>
            have hnil : ts = [] := by
              cases ts with
              | nil => rfl
              | cons t2 ts2 => exact absurd hts (collapseByRegion_cons_ne_nil nL nM t2 ts2)
            subst hnil
            constructor
            . simp only [collapseByRegion, maximalRuns]
              by_cases h1 : t.2.2 <= nL + nM
              . have hnr := (hreg_nr t.2.2).mpr h1; simp [h1, hnr]
              . have hnr : Not (Not (originRegionOf nL nM t.2.2 = .right)) := fun e => h1 ((hreg_nr t.2.2).mp e)
                simp [h1, hnr]
            . intro p rest hcr
              simp only [collapseByRegion, List.cons.injEq] at hcr; rw [<- hcr.1]
        | cons hd rest =>
            cases hd with | mk r' blk =>
            have hts_ne : Exists fun t2 => Exists fun ts2 => ts = t2 :: ts2 := by
              cases ts with
              | nil => simp [collapseByRegion] at hts
              | cons t2 ts2 => exact Exists.intro t2 (Exists.intro ts2 rfl)
            cases hts_ne with | intro t2 ht2 =>
            cases ht2 with | intro ts2 hts_eq =>
            have hr' : r' = originRegionOf nL nM t2.2.2 := by
              have h0 := ih.2 (r', blk) rest hts; simpa [hts_eq] using h0
            have ih1 := ih.1; rw [hts] at ih1
            constructor
            . simp only [collapseByRegion, hts]
              rw [hts_eq, maximalRuns_cons_cons, <- hts_eq, <- ih1]
              by_cases h1 : t.2.2 <= nL + nM
              . have hnr1 := (hreg_nr t.2.2).mpr h1
                by_cases h2 : t2.2.2 <= nL + nM
                . have hnr2 : Not (r' = .right) := by rw [hr']; exact (hreg_nr t2.2.2).mpr h2
                  simp only [decide_eq_true h1, decide_eq_true h2, ite_true]
                  by_cases hrr : originRegionOf nL nM t.2.2 = r'
                  . simp only [hrr, ite_true]
                    cases rest with
                    | nil => simp [maximalRuns, decide_eq_true hnr2]
                    | cons r2 rs2 =>
                        rw [maximalRuns_cons_cons, maximalRuns_cons_cons]
                        simp only [decide_eq_true hnr2, ite_true]
                        by_cases hnr3 : Not (r2.1 = .right)
                        . simp only [decide_eq_true hnr3, ite_true]
                          cases maximalRuns (fun p : Prod AbsOrigin (OriginWord Gamma D) =>
                              decide (Not (p.1 = .right))) (r2 :: rs2) <;> simp
                        . simp [hnr3]
                  . simp only [hrr, ite_false]
                    rw [maximalRuns_cons_cons]
                    simp only [decide_eq_true hnr1, decide_eq_true hnr2, ite_true]
                    cases hmr : maximalRuns (fun p : Prod AbsOrigin (OriginWord Gamma D) =>
                        decide (Not (p.1 = .right))) ((r', blk) :: rest) with
                    | nil => exact absurd hmr (maximalRuns_cons_ne_nil _ (r', blk) rest (decide_eq_true hnr2))
                    | cons m ms => simp
                . have hr'r : r' = .right := by
                    rw [hr']
                    cases h0 : originRegionOf nL nM t2.2.2 with
                    | right => rfl
                    | left => exfalso; exact h2 ((hreg_nr t2.2.2).mp (by rw [h0]; intro e; cases e))
                    | middle => exfalso; exact h2 ((hreg_nr t2.2.2).mp (by rw [h0]; intro e; cases e))
                  have hne_rr : Not (originRegionOf nL nM t.2.2 = r') := fun e => hnr1 (e.trans hr'r)
                  simp only [decide_eq_true h1, decide_eq_false h2, ite_true, Bool.false_eq_true, ite_false,
                    hne_rr, ite_false]
                  rw [maximalRuns_cons_cons]
                  simp [hnr1, hr'r]
              . have htr : originRegionOf nL nM t.2.2 = .right := by
                  cases h0 : originRegionOf nL nM t.2.2 with
                  | right => rfl
                  | left => exfalso; exact h1 ((hreg_nr t.2.2).mp (by rw [h0]; intro e; cases e))
                  | middle => exfalso; exact h1 ((hreg_nr t.2.2).mp (by rw [h0]; intro e; cases e))
                simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
                by_cases hrr : originRegionOf nL nM t.2.2 = r'
                . have hr'r : r' = .right := hrr.symm.trans htr
                  simp only [hrr, ite_true]
                  cases rest with
                  | nil => simp [maximalRuns, hr'r]
                  | cons r2 rs2 =>
                      rw [maximalRuns_cons_cons, maximalRuns_cons_cons]
                      simp [hr'r]
                . simp only [hrr, ite_false]
                  rw [maximalRuns_cons_cons]
                  simp [htr]
            . intro p rest2 hcr
              simp only [collapseByRegion, hts] at hcr
              by_cases hrr : originRegionOf nL nM t.2.2 = r'
              . simp only [hrr, ite_true, List.cons.injEq] at hcr; rw [<- hcr.1, <- hrr]
              . simp only [hrr, ite_false, List.cons.injEq] at hcr; rw [<- hcr.1]
  exact (haux out).1

-- Helper: `numberRunAux` counts, bounds, uniqueness, and concretization.
private theorem numberRunAux_spec {Gamma D : Type} :
    forall (run : List (FactoredAtom Gamma D)) (l0 m0 : Nat),
      let res := numberRunAux l0 m0 run
      l0 <= res.2.1 /\ m0 <= res.2.2 /\
      res.2.1 = l0 + (run.filter (isAbsTarget .left)).length /\
      res.2.2 = m0 + (run.filter (isAbsTarget .middle)).length /\
      (forall sym, LMem sym res.1 ->
        match sym with
        | .left j => l0 <= j /\ j < res.2.1
        | .middle k => m0 <= k /\ k < res.2.2) /\
      (forall j, (res.1.filter (fun s => s == .left j)).length =
        if l0 <= j /\ j < res.2.1 then 1 else 0) /\
      (forall k, (res.1.filter (fun s => s == .middle k)).length =
        if m0 <= k /\ k < res.2.2 then 1 else 0) := by
  intro run
  induction run with
  | nil =>
      intro l0 m0
      refine And.intro (Nat.le_refl _) (And.intro (Nat.le_refl _) (And.intro rfl (And.intro rfl
        (And.intro (fun _ h => by cases h) (And.intro ?_ ?_)))))
      . intro j
        have hnot : Not (l0 <= j /\ j < l0) := by omega
        simp [numberRunAux, hnot]
      . intro k
        have hnot : Not (m0 <= k /\ k < m0) := by omega
        simp [numberRunAux, hnot]
  | cons a rest ih =>
      intro l0 m0
      cases a with
      | concrete g d o =>
          dsimp only
          simp only [numberRunAux, List.filter_cons, isAbsTarget, Bool.false_eq_true, ite_false]
          exact ih l0 m0
      | abstract ab =>
          cases ab with
          | right =>
              dsimp only
              simp only [numberRunAux, List.filter_cons, isAbsTarget]
              exact ih l0 m0
          | left =>
              have h := ih (l0 + 1) m0; dsimp only at h
              refine And.intro (by simp only [numberRunAux]; omega)
                (And.intro h.2.1 (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
              . simp only [numberRunAux, List.filter_cons, isAbsTarget, beq_self_eq_true, ite_true, List.length_cons]
                omega
              . simp only [numberRunAux, List.filter_cons, isAbsTarget]
                exact h.2.2.2.1
              . intro sym hsym
                simp only [numberRunAux, LMem, List.mem_cons] at hsym
                rcases hsym with rfl | htail
                . exact And.intro (Nat.le_refl _) (by simp only [numberRunAux]; omega)
                . have ht := h.2.2.2.2.1 sym htail
                  cases sym with
                  | left j => exact And.intro (by omega) ht.2
                  | middle k => exact ht
              . intro j
                simp only [numberRunAux, List.filter_cons]
                by_cases hjl : j = l0
                . subst hjl
                  simp only [beq_self_eq_true, ite_true, List.length_cons, h.2.2.2.2.2.1 j]
                  have hlt : Not (j + 1 <= j /\ j < (numberRunAux (j + 1) m0 rest).2.1) := by omega
                  have hin : j <= j /\ j < (numberRunAux (j + 1) m0 rest).2.1 := by omega
                  simp only [eq_false hlt, ite_false, eq_true hin, ite_true]
                . have hne : (NonRightSym.left l0 == NonRightSym.left j) = false :=
                    beq_eq_false_iff_ne.mpr (fun e => hjl (NonRightSym.left.inj e).symm)
                  simp only [hne, Bool.false_eq_true, ite_false, h.2.2.2.2.2.1 j]
                  by_cases hr : l0 + 1 <= j /\ j < (numberRunAux (l0 + 1) m0 rest).2.1
                  . have hr' : l0 <= j /\ j < (numberRunAux (l0 + 1) m0 rest).2.1 := by omega
                    simp only [eq_true hr, eq_true hr', ite_true]
                  . have hr' : Not (l0 <= j /\ j < (numberRunAux (l0 + 1) m0 rest).2.1) := by omega
                    simp only [eq_false hr, eq_false hr', ite_false]
              . intro k
                have hne : (NonRightSym.left l0 == NonRightSym.middle k) = false :=
                  beq_eq_false_iff_ne.mpr (fun e => by cases e)
                simp only [numberRunAux, List.filter_cons, hne, Bool.false_eq_true, ite_false]
                exact h.2.2.2.2.2.2 k
          | middle =>
              have h := ih l0 (m0 + 1); dsimp only at h
              refine And.intro h.1 (And.intro (by simp only [numberRunAux]; omega)
                (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
              . simp only [numberRunAux, List.filter_cons, isAbsTarget]
                exact h.2.2.1
              . simp only [numberRunAux, List.filter_cons, isAbsTarget, beq_self_eq_true, ite_true, List.length_cons]
                omega
              . intro sym hsym
                simp only [numberRunAux, LMem, List.mem_cons] at hsym
                rcases hsym with rfl | htail
                . exact And.intro (Nat.le_refl _) (by simp only [numberRunAux]; omega)
                . have ht := h.2.2.2.2.1 sym htail
                  cases sym with
                  | left j => exact ht
                  | middle k => exact And.intro (by omega) ht.2
              . intro j
                have hne : (NonRightSym.middle m0 == NonRightSym.left j) = false :=
                  beq_eq_false_iff_ne.mpr (fun e => by cases e)
                simp only [numberRunAux, List.filter_cons, hne, Bool.false_eq_true, ite_false]
                exact h.2.2.2.2.2.1 j
              . intro k
                simp only [numberRunAux, List.filter_cons]
                by_cases hkm : k = m0
                . subst hkm
                  simp only [beq_self_eq_true, ite_true, List.length_cons, h.2.2.2.2.2.2 k]
                  have hlt : Not (k + 1 <= k /\ k < (numberRunAux l0 (k + 1) rest).2.2) := by omega
                  have hin : k <= k /\ k < (numberRunAux l0 (k + 1) rest).2.2 := by omega
                  simp only [eq_false hlt, ite_false, eq_true hin, ite_true]
                . have hne : (NonRightSym.middle m0 == NonRightSym.middle k) = false :=
                    beq_eq_false_iff_ne.mpr (fun e => hkm (NonRightSym.middle.inj e).symm)
                  simp only [hne, Bool.false_eq_true, ite_false, h.2.2.2.2.2.2 k]
                  by_cases hr : m0 + 1 <= k /\ k < (numberRunAux l0 (m0 + 1) rest).2.2
                  . have hr' : m0 <= k /\ k < (numberRunAux l0 (m0 + 1) rest).2.2 := by omega
                    simp only [eq_true hr, eq_true hr', ite_true]
                  . have hr' : Not (m0 <= k /\ k < (numberRunAux l0 (m0 + 1) rest).2.2) := by omega
                    simp only [eq_false hr, eq_false hr', ite_false]

-- Helper: `numberRunsAux` uniqueness, length, and bounds across all runs.
private theorem numberRunsAux_spec {Gamma D : Type} :
    forall (runs : List (List (FactoredAtom Gamma D))) (l0 m0 : Nat),
      let sk := numberRunsAux l0 m0 runs
      let totL := l0 + (runs.flatten.filter (isAbsTarget .left)).length
      let totM := m0 + (runs.flatten.filter (isAbsTarget .middle)).length
      sk.length = runs.length /\
      (forall blk sym, LMem blk sk -> LMem sym blk ->
        match sym with | .left j => l0 <= j /\ j < totL | .middle k => m0 <= k /\ k < totM) /\
      (forall j, (sk.flatten.filter (fun s => s == .left j)).length =
        if l0 <= j /\ j < totL then 1 else 0) /\
      (forall k, (sk.flatten.filter (fun s => s == .middle k)).length =
        if m0 <= k /\ k < totM then 1 else 0) := by
  intro runs
  induction runs with
  | nil =>
      intro l0 m0
      refine And.intro rfl (And.intro (fun _ _ h => by cases h) (And.intro ?_ ?_))
      . intro j
        have hnot : Not (l0 <= j /\ j < l0) := by omega
        simp [numberRunsAux, hnot]
      . intro k
        have hnot : Not (m0 <= k /\ k < m0) := by omega
        simp [numberRunsAux, hnot]
  | cons run runs ih =>
      intro l0 m0
      have h1 := numberRunAux_spec run l0 m0; dsimp only at h1
      have h2 := ih (numberRunAux l0 m0 run).2.1 (numberRunAux l0 m0 run).2.2; dsimp only at h2
      have htotL : (numberRunAux l0 m0 run).2.1 + (runs.flatten.filter (isAbsTarget .left)).length =
          l0 + ((run :: runs).flatten.filter (isAbsTarget .left)).length := by
        simp only [List.flatten_cons, List.filter_append, List.length_append]
        have := h1.2.2.1; omega
      have htotM : (numberRunAux l0 m0 run).2.2 + (runs.flatten.filter (isAbsTarget .middle)).length =
          m0 + ((run :: runs).flatten.filter (isAbsTarget .middle)).length := by
        simp only [List.flatten_cons, List.filter_append, List.length_append]
        have := h1.2.2.2.1; omega
      refine And.intro (by simp only [numberRunsAux, List.length_cons, h2.1]) (And.intro ?_ (And.intro ?_ ?_))
      . intro blk sym hblk hsym
        simp only [numberRunsAux, LMem, List.mem_cons] at hblk
        rcases hblk with rfl | htail
        . have hb := h1.2.2.2.2.1 sym hsym
          cases sym with
          | left j => exact And.intro hb.1 (by omega)
          | middle k => exact And.intro hb.1 (by omega)
        . have hb := h2.2.1 blk sym htail hsym
          cases sym with
          | left j => exact And.intro (by omega) (by omega)
          | middle k => exact And.intro (by omega) (by omega)
      . intro j
        rw [<- htotL]
        simp only [numberRunsAux, List.flatten_cons, List.filter_append, List.length_append]
        rw [h1.2.2.2.2.2.1 j, h2.2.2.1 j]
        by_cases h1r : l0 <= j /\ j < (numberRunAux l0 m0 run).2.1
        . have h2r : Not ((numberRunAux l0 m0 run).2.1 <= j /\
              j < (numberRunAux l0 m0 run).2.1 + (runs.flatten.filter (isAbsTarget .left)).length) := by omega
          have htot : l0 <= j /\
              j < (numberRunAux l0 m0 run).2.1 + (runs.flatten.filter (isAbsTarget .left)).length := by omega
          simp only [eq_true h1r, ite_true, eq_false h2r, ite_false, eq_true htot]
        . by_cases h2r : (numberRunAux l0 m0 run).2.1 <= j /\
              j < (numberRunAux l0 m0 run).2.1 + (runs.flatten.filter (isAbsTarget .left)).length
          . have htot : l0 <= j /\
                j < (numberRunAux l0 m0 run).2.1 + (runs.flatten.filter (isAbsTarget .left)).length := by omega
            simp only [eq_false h1r, ite_false, eq_true h2r, ite_true, eq_true htot, Nat.zero_add]
          . have htot : Not (l0 <= j /\
                j < (numberRunAux l0 m0 run).2.1 + (runs.flatten.filter (isAbsTarget .left)).length) := by omega
            simp only [eq_false h1r, ite_false, eq_false h2r, eq_false htot]
      . intro k
        rw [<- htotM]
        simp only [numberRunsAux, List.flatten_cons, List.filter_append, List.length_append]
        rw [h1.2.2.2.2.2.2 k, h2.2.2.2 k]
        by_cases h1r : m0 <= k /\ k < (numberRunAux l0 m0 run).2.2
        . have h2r : Not ((numberRunAux l0 m0 run).2.2 <= k /\
              k < (numberRunAux l0 m0 run).2.2 + (runs.flatten.filter (isAbsTarget .middle)).length) := by omega
          have htot : m0 <= k /\
              k < (numberRunAux l0 m0 run).2.2 + (runs.flatten.filter (isAbsTarget .middle)).length := by omega
          simp only [eq_true h1r, ite_true, eq_false h2r, ite_false, eq_true htot]
        . by_cases h2r : (numberRunAux l0 m0 run).2.2 <= k /\
              k < (numberRunAux l0 m0 run).2.2 + (runs.flatten.filter (isAbsTarget .middle)).length
          . have htot : m0 <= k /\
                k < (numberRunAux l0 m0 run).2.2 + (runs.flatten.filter (isAbsTarget .middle)).length := by omega
            simp only [eq_false h1r, ite_false, eq_true h2r, ite_true, eq_true htot, Nat.zero_add]
          . have htot : Not (m0 <= k /\
                k < (numberRunAux l0 m0 run).2.2 + (runs.flatten.filter (isAbsTarget .middle)).length) := by omega
            simp only [eq_false h1r, ite_false, eq_false h2r, eq_false htot]

-- Helper: concretizing `numberRunAux` over a run of `collapseByRegion` groups yields `run.flatMap Prod.snd`.
private theorem numberRunAux_concretize {Gamma D : Type}
    (leftBlks midBlks : List (OriginWord Gamma D)) :
    forall (run : List (Prod AbsOrigin (OriginWord Gamma D))) (l0 m0 : Nat),
      (forall p, LMem p run -> p.1 = .left \/ p.1 = .middle) ->
      (forall k (hk : k < (run.filterMap (fun p => if p.1 = .left then some p.2 else none)).length),
        leftBlks.getD (l0 + k) [] =
          (run.filterMap (fun p => if p.1 = .left then some p.2 else none))[k]'hk) ->
      (forall k (hk : k < (run.filterMap (fun p => if p.1 = .middle then some p.2 else none)).length),
        midBlks.getD (m0 + k) [] =
          (run.filterMap (fun p => if p.1 = .middle then some p.2 else none))[k]'hk) ->
      let res := numberRunAux l0 m0 (run.map (fun p => FactoredAtom.abstract (Gamma := Gamma) (D := D) p.1))
      res.2.1 = l0 + (run.filterMap (fun p => if p.1 = .left then some p.2 else none)).length /\
      res.2.2 = m0 + (run.filterMap (fun p => if p.1 = .middle then some p.2 else none)).length /\
      res.1.flatMap (fun sym => match sym with | .left j => leftBlks.getD j [] | .middle k => midBlks.getD k []) =
        run.flatMap Prod.snd := by
  intro run
  induction run with
  | nil => intro l0 m0 _ _ _; exact And.intro rfl (And.intro rfl rfl)
  | cons p ps ih =>
      intro l0 m0 htag hl hm
      have hp := htag p (List.mem_cons_self ..)
      have htag' : forall q, LMem q ps -> q.1 = .left \/ q.1 = .middle :=
        fun q hq => htag q (List.mem_cons_of_mem _ hq)
      rcases hp with hpl | hpm
      . have hrec := ih (l0 + 1) m0 htag'
          (fun k hk => by
            have hk' : k + 1 < ((p :: ps).filterMap (fun q => if q.1 = .left then some q.2 else none)).length := by
              simp only [List.filterMap_cons, hpl, ite_true, List.length_cons]; omega
            have h0 := hl (k + 1) hk'
            simp only [List.filterMap_cons, hpl, ite_true, List.getElem_cons_succ] at h0
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using h0)
          (fun k hk => by
            have hne : Not (p.1 = .middle) := by rw [hpl]; intro e; cases e
            have hk' : k < ((p :: ps).filterMap (fun q => if q.1 = .middle then some q.2 else none)).length := by
              simp only [List.filterMap_cons, hne, ite_false]; exact hk
            have h0 := hm k hk'
            simp only [List.filterMap_cons, hne, ite_false] at h0
            exact h0)
        dsimp only at hrec
        have hne : Not (p.1 = .middle) := by rw [hpl]; intro e; cases e
        have h0 : leftBlks.getD l0 [] = p.2 := by
          have hk0 : 0 < ((p :: ps).filterMap (fun q => if q.1 = .left then some q.2 else none)).length := by
            simp [hpl]
          simpa [List.filterMap_cons, hpl] using hl 0 hk0
        simp only [List.map_cons, hpl, numberRunAux, List.filterMap_cons, ite_true,
          List.length_cons, List.flatMap_cons, h0]
        have hlm : Not (AbsOrigin.left = .middle) := fun e => by cases e
        simp only [eq_false hlm, ite_false]
        exact And.intro (by omega) (And.intro hrec.2.1 (congrArg (fun x => p.2 ++ x) hrec.2.2))
      . have hrec := ih l0 (m0 + 1) htag'
          (fun k hk => by
            have hne : Not (p.1 = .left) := by rw [hpm]; intro e; cases e
            have hk' : k < ((p :: ps).filterMap (fun q => if q.1 = .left then some q.2 else none)).length := by
              simp only [List.filterMap_cons, hne, ite_false]; exact hk
            have h0 := hl k hk'
            simp only [List.filterMap_cons, hne, ite_false] at h0
            exact h0)
          (fun k hk => by
            have hk' : k + 1 < ((p :: ps).filterMap (fun q => if q.1 = .middle then some q.2 else none)).length := by
              simp only [List.filterMap_cons, hpm, ite_true, List.length_cons]; omega
            have h0 := hm (k + 1) hk'
            simp only [List.filterMap_cons, hpm, ite_true, List.getElem_cons_succ] at h0
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using h0)
        dsimp only at hrec
        have h0 : midBlks.getD m0 [] = p.2 := by
          have hk0 : 0 < ((p :: ps).filterMap (fun q => if q.1 = .middle then some q.2 else none)).length := by
            simp [hpm]
          simpa [List.filterMap_cons, hpm] using hm 0 hk0
        simp only [List.map_cons, hpm, numberRunAux, List.filterMap_cons, ite_true,
          List.length_cons, List.flatMap_cons, h0]
        have hml : Not (AbsOrigin.middle = .left) := fun e => by cases e
        simp only [eq_false hml, ite_false]
        exact And.intro hrec.1 (And.intro (by omega) (congrArg (fun x => p.2 ++ x) hrec.2.2))

-- Helper: `maximalRuns p xs` preserves filterMap when `g x = some _ -> p x = true`.
private theorem maximalRuns_flatMap_filterMap {alpha beta : Type} (p : alpha -> Bool)
    (g : alpha -> Option beta) (hg : forall x b, g x = some b -> p x = true) :
    forall xs : List alpha,
      (maximalRuns p xs).flatMap (List.filterMap g) = xs.filterMap g
  | [] => rfl
  | [x] => by
      by_cases hpx : p x = true
      . simp [maximalRuns, hpx]
      . simp only [maximalRuns, hpx, Bool.false_eq_true, ite_false, List.flatMap_nil, List.filterMap_cons]
        cases hgx : g x with
        | none => rfl
        | some b => exact absurd (hg x b hgx) hpx
  | x :: y :: ys => by
      have ih := maximalRuns_flatMap_filterMap p g hg (y :: ys)
      rw [maximalRuns_cons_cons]
      by_cases hpx : p x = true
      . simp only [hpx, ite_true]
        by_cases hpy : p y = true
        . simp only [hpy, ite_true]
          cases hmr : maximalRuns p (y :: ys) with
          | nil => exact absurd hmr (maximalRuns_cons_ne_nil p y ys hpy)
          | cons r rs =>
              rw [hmr] at ih
              simp only [List.flatMap_cons, List.filterMap_cons] at ih
              simp only [List.flatMap_cons, List.filterMap_cons]
              cases g x with
              | none => exact ih
              | some b => exact congrArg (List.cons b) ih
        . simp only [hpy, Bool.false_eq_true, ite_false, List.flatMap_cons, List.filterMap_cons, ih]
          cases g x <;> simp
      . simp only [hpx, Bool.false_eq_true, ite_false, List.filterMap_cons]
        cases hgx : g x with
        | none => exact ih
        | some b => exact absurd (hg x b hgx) hpx

-- Helper: `concreteOriginBlocks` of `fOutR f u w` equals `maximalRuns (t.2.2 <= u.length)`.
private theorem concreteOriginBlocks_fOutR_eq {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u w : Dataword Sigma D) :
    concreteOriginBlocks (fOutR f u w) =
      maximalRuns (fun t => decide (t.2.2 <= u.length)) (f.run (u ++ w)) := by
  unfold concreteOriginBlocks fOutR factorOut2 factorOut3
  rw [concreteFactoredBlocks_collapseAbstract]
  unfold concreteFactoredBlocks
  rw [maximalRuns_map (fun t : OriginTriple Gamma D => decide (t.2.2 <= u.length))
    _
    (maskAtom3 false false true u.length 0)
    (fun t => by
      unfold maskAtom3
      by_cases h1 : t.2.2 <= u.length
      . simp [h1]; rfl
      . simp [h1]; rfl),
    List.map_map]
  suffices h : List.map (Function.comp factoredToOriginWord (List.map (maskAtom3 false false true u.length 0)))
      (maximalRuns (fun t => decide (t.2.2 <= u.length)) (f.run (u ++ w))) =
      List.map id (maximalRuns (fun t => decide (t.2.2 <= u.length)) (f.run (u ++ w))) by
    simpa using h
  refine List.map_congr_left (fun blk hblk => ?_)
  have hall := maximalRuns_mem_pred (fun t : OriginTriple Gamma D => decide (t.2.2 <= u.length))
    (f.run (u ++ w)) blk hblk
  clear hblk
  induction blk with
  | nil => rfl
  | cons t ts ih =>
      have ht := decide_eq_true_eq.mp (hall t (List.mem_cons_self ..))
      have ih' := ih (fun t' ht' => hall t' (List.mem_cons_of_mem _ ht'))
      simp only [Function.comp_def, factoredToOriginWord, List.map_cons, maskAtom3, ht, ite_true,
        Bool.false_eq_true, ite_false, List.filterMap_cons]
      change (t.1, t.2.1, t.2.2) :: _ = t :: id ts
      exact congrArg (List.cons t) ih'

-- Helper: `concreteOriginBlocks` of `fOutMid f u v w` equals `maximalRuns (u.length < o /\ o <= u.length + v.length)`.
private theorem concreteOriginBlocks_fOutMid_eq {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u v w : Dataword Sigma D) :
    concreteOriginBlocks (fOutMid f u v w) =
      maximalRuns (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length))
        (f.run (u ++ v ++ w)) := by
  unfold concreteOriginBlocks fOutMid factorOut3
  rw [concreteFactoredBlocks_collapseAbstract]
  unfold concreteFactoredBlocks
  rw [maximalRuns_map (fun t : OriginTriple Gamma D => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length))
    _
    (maskAtom3 true false true u.length v.length)
    (fun t => by
      unfold maskAtom3
      by_cases h1 : t.2.2 <= u.length
      . simp [h1, show Not (u.length < t.2.2) by omega]; rfl
      . by_cases h2 : t.2.2 <= u.length + v.length <;> simp [h1, h2, show u.length < t.2.2 by omega] <;> rfl),
    List.map_map]
  suffices h : List.map (Function.comp factoredToOriginWord (List.map (maskAtom3 true false true u.length v.length)))
      (maximalRuns (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length)) (f.run (u ++ v ++ w))) =
      List.map id (maximalRuns (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length))
        (f.run (u ++ v ++ w))) by
    simpa using h
  refine List.map_congr_left (fun blk hblk => ?_)
  have hall := maximalRuns_mem_pred
    (fun t : OriginTriple Gamma D => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length))
    (f.run (u ++ v ++ w)) blk hblk
  clear hblk
  induction blk with
  | nil => rfl
  | cons t ts ih =>
      have ht := decide_eq_true_eq.mp (hall t (List.mem_cons_self ..))
      have ih' := ih (fun t' ht' => hall t' (List.mem_cons_of_mem _ ht'))
      have hn1 : Not (t.2.2 <= u.length) := by omega
      simp only [Function.comp_def, factoredToOriginWord, List.map_cons, maskAtom3, hn1, ite_false,
        ht.2, ite_true, Bool.false_eq_true, List.filterMap_cons]
      change (t.1, t.2.1, t.2.2) :: _ = t :: id ts
      exact congrArg (List.cons t) ih'

/-- `skelOfAll` satisfies the `Proposition 17` concretization identity directly on `fOutAll`. -/
theorem skelOfAll_concretize {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u v w : Dataword Sigma D) :
    concretizeBlocks (skelOfAll (fOutAll f u v w))
      (concreteOriginBlocks (fOutR f u (v ++ w)))
      (concreteOriginBlocks (fOutMid f u v w)) =
    concreteOriginBlocks (fOutR f (u ++ v) w) := by
  let out := f.run (u ++ v ++ w)
  let grps := collapseByRegion u.length v.length out
  have hL : concreteOriginBlocks (fOutR f u (v ++ w)) =
      grps.filterMap (fun p => if p.1 = .left then some p.2 else none) := by
    rw [concreteOriginBlocks_fOutR_eq, <- List.append_assoc, collapseByRegion_filterMap_eq]
    congr 1; funext t; unfold originRegionOf
    by_cases h1 : t.2.2 <= u.length
    . simp [h1]
    . by_cases h2 : t.2.2 <= u.length + v.length <;> simp [h1, h2]
  have hM : concreteOriginBlocks (fOutMid f u v w) =
      grps.filterMap (fun p => if p.1 = .middle then some p.2 else none) := by
    rw [concreteOriginBlocks_fOutMid_eq, collapseByRegion_filterMap_eq]
    congr 1; funext t; unfold originRegionOf
    by_cases h1 : t.2.2 <= u.length
    . simp [h1, show Not (u.length < t.2.2) by omega]
    . by_cases h2 : t.2.2 <= u.length + v.length <;> simp [h1, h2, show u.length < t.2.2 by omega]
  have hR : concreteOriginBlocks (fOutR f (u ++ v) w) =
      (maximalRuns (fun p : Prod AbsOrigin (OriginWord Gamma D) => decide (Not (p.1 = .right))) grps).map
        (List.flatMap Prod.snd) := by
    rw [concreteOriginBlocks_fOutR_eq, collapseByRegion_nonRight_eq]
    simp only [List.length_append]; rfl
  rw [hL, hM, hR]
  unfold skelOfAll
  rw [fOutAll_eq_collapseByRegion]
  have hmr_map := maximalRuns_map
    (fun p : Prod AbsOrigin (OriginWord Gamma D) => decide (Not (p.1 = .right)))
    (fun a : FactoredAtom Gamma D => match a with | .abstract .right => false | _ => true)
    (fun p => FactoredAtom.abstract p.1)
    (fun p => by cases p.1 <;> rfl) grps
  rw [hmr_map]
  let runs := maximalRuns (fun p : Prod AbsOrigin (OriginWord Gamma D) => decide (Not (p.1 = .right))) grps
  have hruns_tag : forall r, LMem r runs -> forall p, LMem p r -> p.1 = .left \/ p.1 = .middle := by
    intro r hr p hp
    have hnr := decide_eq_true_eq.mp (maximalRuns_mem_pred _ grps r hr p hp)
    cases h0 : p.1 with
    | left => exact Or.inl rfl
    | middle => exact Or.inr rfl
    | right => exact absurd h0 hnr
  have hflatL : runs.flatMap (List.filterMap (fun p => if p.1 = .left then some p.2 else none)) =
      grps.filterMap (fun p => if p.1 = .left then some p.2 else none) :=
    maximalRuns_flatMap_filterMap _ _ (fun p b hb => by
      by_cases h1 : p.1 = .left
      . simp [h1]
      . simp [h1] at hb) grps
  have hflatM : runs.flatMap (List.filterMap (fun p => if p.1 = .middle then some p.2 else none)) =
      grps.filterMap (fun p => if p.1 = .middle then some p.2 else none) :=
    maximalRuns_flatMap_filterMap _ _ (fun p b hb => by
      by_cases h1 : p.1 = .middle
      . simp [h1]
      . simp [h1] at hb) grps
  let leftBlks := grps.filterMap (fun p => if p.1 = .left then some p.2 else none)
  let midBlks := grps.filterMap (fun p => if p.1 = .middle then some p.2 else none)
  suffices hgen : forall (rs : List (List (Prod AbsOrigin (OriginWord Gamma D)))) (l0 m0 : Nat),
      (forall r, LMem r rs -> forall p, LMem p r -> p.1 = .left \/ p.1 = .middle) ->
      (forall k (hk : k < (rs.flatMap (List.filterMap (fun p => if p.1 = .left then some p.2 else none))).length),
        leftBlks.getD (l0 + k) [] =
          (rs.flatMap (List.filterMap (fun p => if p.1 = .left then some p.2 else none)))[k]'hk) ->
      (forall k (hk : k < (rs.flatMap (List.filterMap (fun p => if p.1 = .middle then some p.2 else none))).length),
        midBlks.getD (m0 + k) [] =
          (rs.flatMap (List.filterMap (fun p => if p.1 = .middle then some p.2 else none)))[k]'hk) ->
      concretizeBlocks (numberRunsAux l0 m0 (rs.map (List.map (fun p => FactoredAtom.abstract p.1))))
        leftBlks midBlks = rs.map (List.flatMap Prod.snd) by
    refine hgen runs 0 0 hruns_tag (fun k hk => ?_) (fun k hk => ?_)
    . have hk' : k < leftBlks.length := by dsimp only [leftBlks]; rw [<- hflatL]; exact hk
      simp only [Nat.zero_add, List.getD, List.getElem?_eq_getElem hk', Option.getD_some]
      congr 1; exact hflatL.symm
    . have hk' : k < midBlks.length := by dsimp only [midBlks]; rw [<- hflatM]; exact hk
      simp only [Nat.zero_add, List.getD, List.getElem?_eq_getElem hk', Option.getD_some]
      congr 1; exact hflatM.symm
  intro rs
  induction rs with
  | nil => intro _ _ _ _ _; rfl
  | cons r rs ih =>
      intro l0 m0 htag hl hm
      have h1 := numberRunAux_concretize leftBlks midBlks r l0 m0
        (htag r (List.mem_cons_self ..))
        (fun k hk => by
          have hk' : k < ((r :: rs).flatMap (List.filterMap
              (fun p => if p.1 = .left then some p.2 else none))).length := by
            simp only [List.flatMap_cons, List.length_append]; omega
          have h0 := hl k hk'
          simp only [List.flatMap_cons, List.getElem_append_left hk] at h0
          exact h0)
        (fun k hk => by
          have hk' : k < ((r :: rs).flatMap (List.filterMap
              (fun p => if p.1 = .middle then some p.2 else none))).length := by
            simp only [List.flatMap_cons, List.length_append]; omega
          have h0 := hm k hk'
          simp only [List.flatMap_cons, List.getElem_append_left hk] at h0
          exact h0)
      dsimp only at h1
      let res := numberRunAux l0 m0 (r.map (fun p => FactoredAtom.abstract (Gamma := Gamma) (D := D) p.1))
      have h2 := ih res.2.1 res.2.2 (fun r' hr' => htag r' (List.mem_cons_of_mem _ hr'))
        (fun k hk => by
          let nL := (r.filterMap (fun p => if p.1 = .left then some p.2 else none)).length
          have hk' : nL + k < ((r :: rs).flatMap (List.filterMap
              (fun p => if p.1 = .left then some p.2 else none))).length := by
            simp only [List.flatMap_cons, List.length_append]; omega
          have h0 := hl (nL + k) hk'
          simp only [List.flatMap_cons, List.getElem_append_right (Nat.le_add_right nL k)] at h0
          dsimp only [nL] at h0
          simp only [Nat.add_sub_cancel_left] at h0
          rw [h1.1, Nat.add_assoc]; exact h0)
        (fun k hk => by
          let nM := (r.filterMap (fun p => if p.1 = .middle then some p.2 else none)).length
          have hk' : nM + k < ((r :: rs).flatMap (List.filterMap
              (fun p => if p.1 = .middle then some p.2 else none))).length := by
            simp only [List.flatMap_cons, List.length_append]; omega
          have h0 := hm (nM + k) hk'
          simp only [List.flatMap_cons, List.getElem_append_right (Nat.le_add_right nM k)] at h0
          dsimp only [nM] at h0
          simp only [Nat.add_sub_cancel_left] at h0
          rw [h1.2.1, Nat.add_assoc]; exact h0)
      unfold concretizeBlocks
      simp only [List.map_cons, numberRunsAux]
      exact congr (congrArg List.cons h1.2.2) h2

/-- `skelOfAll` satisfies the `SkelWF B` bounds whenever left and middle block counts are `<= B`. -/
theorem skelOfAll_wf_single {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u v w : Dataword Sigma D) (B : Nat)
    (hL : (concreteFactoredBlocks (fOutR f u (v ++ w))).length <= B)
    (hM : (concreteFactoredBlocks (fOutMid f u v w)).length <= B)
    (hLuv : (concreteFactoredBlocks (fOutR f (u ++ v) w)).length <= B) :
    let sk := skelOfAll (fOutAll f u v w)
    sk.length <= B /\
    (forall blk sym, LMem blk sk -> LMem sym blk ->
      match sym with | .left j => j < B | .middle k => k < B) /\
    (forall j : Nat,
      ((List.finRange B).foldl (fun acc i =>
        acc + ((sk.getD i.val []).filter (fun s => s == .left j)).length) 0) <= 1) /\
    (forall k : Nat,
      ((List.finRange B).foldl (fun acc i =>
        acc + ((sk.getD i.val []).filter (fun s => s == .middle k)).length) 0) <= 1) := by
  intro sk
  have hlen_sk : sk.length <= B := by
    have hc := congrArg List.length (skelOfAll_concretize f u v w)
    simp only [concretizeBlocks, List.length_map, concreteOriginBlocks] at hc
    rw [hc]; exact hLuv
  let pNR : FactoredAtom Gamma D -> Bool := fun a => match a with | .abstract .right => false | _ => true
  let runs := maximalRuns pNR (fOutAll f u v w)
  have hspec := numberRunsAux_spec runs 0 0; dsimp only at hspec
  simp only [Nat.zero_add] at hspec
  have hflat_le : forall (target : AbsOrigin),
      (runs.flatten.filter (isAbsTarget target)).length <=
        ((fOutAll f u v w).filter (isAbsTarget target)).length := by
    intro target
    suffices haux : forall xs : List (FactoredAtom Gamma D),
        ((maximalRuns pNR xs).flatten.filter (isAbsTarget target)).length <=
          (xs.filter (isAbsTarget target)).length from haux (fOutAll f u v w)
    intro xs
    have step : forall (a : FactoredAtom Gamma D) (l1 l2 : List (FactoredAtom Gamma D)),
        (l1.filter (isAbsTarget target)).length <= (l2.filter (isAbsTarget target)).length ->
        ((a :: l1).filter (isAbsTarget target)).length <= ((a :: l2).filter (isAbsTarget target)).length := by
      intro a l1 l2 h
      by_cases ha : isAbsTarget target a = true
      . simp only [List.filter_cons, ha, ite_true, List.length_cons]; omega
      . simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false]; exact h
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        cases xs with
        | nil =>
            by_cases hpx : pNR x = true
            . simp only [maximalRuns, hpx, ite_true, List.flatten_cons, List.flatten_nil, List.append_nil]
              exact Nat.le_refl _
            . simp only [maximalRuns, hpx, Bool.false_eq_true, ite_false, List.flatten_nil, List.filter_nil,
                List.length_nil]
              exact Nat.zero_le _
        | cons y ys =>
            rw [maximalRuns_cons_cons]
            by_cases hpx : pNR x = true
            . simp only [hpx, ite_true]
              by_cases hpy : pNR y = true
              . simp only [hpy, ite_true]
                cases hmr : maximalRuns pNR (y :: ys) with
                | nil => exact absurd hmr (maximalRuns_cons_ne_nil pNR y ys hpy)
                | cons r rs =>
                    rw [hmr] at ih
                    simp only [List.flatten_cons] at ih
                    simp only [List.flatten_cons, List.cons_append]
                    exact step x (r ++ rs.flatten) (y :: ys) ih
              . simp only [hpy, Bool.false_eq_true, ite_false, List.flatten_cons, List.singleton_append]
                exact step x (maximalRuns pNR (y :: ys)).flatten (y :: ys) ih
            . simp only [hpx, Bool.false_eq_true, ite_false]
              refine Nat.le_trans ih ?_
              by_cases hx : isAbsTarget target x = true
              . simp only [List.filter_cons, hx, ite_true, List.length_cons]; omega
              . simp only [List.filter_cons, hx, Bool.false_eq_true, ite_false]; exact Nat.le_refl _
  have hcnt_eq : forall target : AbsOrigin,
      ((fOutAll f u v w).filter (isAbsTarget target)).length =
        ((collapseByRegion u.length v.length (f.run (u ++ v ++ w))).filterMap
          (fun p => if p.1 = target then some p.2 else none)).length := by
    intro target
    rw [fOutAll_eq_collapseByRegion, List.filter_map, List.length_map]
    have hcomp : Function.comp (isAbsTarget (Gamma := Gamma) (D := D) target)
        (fun p : Prod AbsOrigin (OriginWord Gamma D) => FactoredAtom.abstract p.1) =
        fun p => p.1 == target := rfl
    rw [hcomp]
    generalize collapseByRegion u.length v.length (f.run (u ++ v ++ w)) = gs
    induction gs with
    | nil => rfl
    | cons p ps ih =>
        rw [List.filter_cons, List.filterMap_cons]
        by_cases hp : p.1 = target
        . simp only [hp, beq_self_eq_true, ite_true, List.length_cons, ih]
        . simp only [hp, beq_eq_false_iff_ne.mpr hp, Bool.false_eq_true, ite_false, ih]
  have hcntL_le : ((fOutAll f u v w).filter (isAbsTarget .left)).length <= B := by
    rw [hcnt_eq .left, collapseByRegion_filterMap_eq]
    have h1 : maximalRuns (fun t : OriginTriple Gamma D => originRegionOf u.length v.length t.2.2 == .left)
        (f.run (u ++ v ++ w)) = concreteOriginBlocks (fOutR f u (v ++ w)) := by
      rw [concreteOriginBlocks_fOutR_eq, <- List.append_assoc]
      congr 1; funext t; unfold originRegionOf
      by_cases h1 : t.2.2 <= u.length
      . simp [h1]
      . by_cases h2 : t.2.2 <= u.length + v.length <;> simp [h1, h2]
    rw [h1]; simp only [concreteOriginBlocks, List.length_map]; exact hL
  have hcntM_le : ((fOutAll f u v w).filter (isAbsTarget .middle)).length <= B := by
    rw [hcnt_eq .middle, collapseByRegion_filterMap_eq]
    have h1 : maximalRuns (fun t : OriginTriple Gamma D => originRegionOf u.length v.length t.2.2 == .middle)
        (f.run (u ++ v ++ w)) = concreteOriginBlocks (fOutMid f u v w) := by
      rw [concreteOriginBlocks_fOutMid_eq]
      congr 1; funext t; unfold originRegionOf
      by_cases h1 : t.2.2 <= u.length
      . simp [h1, show Not (u.length < t.2.2) by omega]
      . by_cases h2 : t.2.2 <= u.length + v.length <;> simp [h1, h2, show u.length < t.2.2 by omega]
    rw [h1]; simp only [concreteOriginBlocks, List.length_map]; exact hM
  have hfold_le_flat : forall (pred : NonRightSym -> Bool),
      ((List.finRange B).foldl (fun acc i => acc + ((sk.getD i.val []).filter pred).length) 0) <=
        (sk.flatten.filter pred).length := by
    intro pred
    have haux : forall (n : Nat) (xs : List (List NonRightSym)),
        ((List.finRange n).foldl (fun acc i => acc + ((xs.getD i.val []).filter pred).length) 0) <=
          (xs.flatten.filter pred).length := by
      intro n
      induction n with
      | zero => intro xs; exact Nat.zero_le _
      | succ n ih =>
          intro xs
          cases xs with
          | nil =>
              have hrew : (fun acc (i : Fin (n + 1)) =>
                  acc + (([].getD i.val ([] : List NonRightSym)).filter pred).length) =
                  (fun acc (_ : Fin (n + 1)) => acc + 0) := by
                funext acc i; simp [List.getD]
              rw [hrew, foldl_add_zero]; exact Nat.zero_le _
          | cons hd tl =>
              rw [List.finRange_succ, List.foldl_cons, Nat.zero_add]
              rw [foldl_add_init (fun i : Fin (n + 1) => (((hd :: tl).getD i.val []).filter pred).length) _ _]
              have hmap_fold : ((List.finRange n).map Fin.succ).foldl
                  (fun acc i => acc + (((hd :: tl).getD i.val []).filter pred).length) 0 =
                  (List.finRange n).foldl (fun acc i => acc + ((tl.getD i.val []).filter pred).length) 0 := by
                rw [List.foldl_map]; rfl
              rw [hmap_fold]
              simp only [List.getD, Fin.val_zero, List.getElem?_cons_zero, Option.getD_some,
                List.flatten_cons, List.filter_append, List.length_append]
              exact Nat.add_le_add_left (ih tl) _
    exact haux B sk
  refine And.intro hlen_sk (And.intro ?_ (And.intro ?_ ?_))
  . intro blk sym hblk hsym
    have hb := hspec.2.1 blk sym hblk hsym
    cases sym with
    | left j => exact Nat.lt_of_lt_of_le hb.2 (Nat.le_trans (hflat_le .left) hcntL_le)
    | middle k => exact Nat.lt_of_lt_of_le hb.2 (Nat.le_trans (hflat_le .middle) hcntM_le)
  . intro j
    refine Nat.le_trans (hfold_le_flat (fun s => s == .left j)) ?_
    change ((numberRunsAux 0 0 runs).flatten.filter (fun s => s == .left j)).length <= 1
    rw [hspec.2.2.1 j]
    split <;> omega
  . intro k
    refine Nat.le_trans (hfold_le_flat (fun s => s == .middle k)) ?_
    change ((numberRunsAux 0 0 runs).flatten.filter (fun s => s == .middle k)).length <= 1
    rw [hspec.2.2.2 k]
    split <;> omega

/-- `Lemma 25` (Extension completeness): extending a reduced complete `(T, valVar)` for `u`
    along `(sigma, d)` using canonical parent classes `parCls`, canonical skeletons `skel`, and
    extended valuation `valVar'` yields a `DTreeComplete` pair for `u ++ [(sigma, d)]`. -/
theorem lemma25_extend_complete {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (B : Nat) (hB : 0 < B)
    {T : DTree CS.reps.length B} (hred : IsReducedDTree T)
    {valVar valVar' : DVar CS.reps.length B -> OriginWord Gamma D}
    {u : Dataword Sigma D} (hcomp : DTreeComplete E CS B T valVar u)
    (sigma : Sigma) (d : D)
    {isEmpty : Bool} (hemp : isEmpty = true <-> isEmptyDTree T)
    (parCls : Fin CS.reps.length -> Fin CS.reps.length)
    (skel : Fin CS.reps.length -> List (List NonRightSym)) (hskel : SkelWF B skel)
    (hskel_eq : forall c : Fin CS.reps.length,
      skel c = skelOfAll (fOutAll f u [(sigma, d)]
        (permWord (E.perm (u ++ [(sigma, d)])).symm CS.reps[c])))
    (hpar_eq : Not (u = []) -> forall c : Fin CS.reps.length,
      concreteOriginBlocks (fOutR f u ([(sigma, d)] ++
        permWord (E.perm (u ++ [(sigma, d)])).symm CS.reps[c])) =
      concreteOriginBlocks (fOutR f u (permWord (E.perm u).symm CS.reps[parCls c])))
    (hval_old : forall u0, T.active u0 = true -> forall s : Fin (B * B + B),
      valVar' (u0, s) = valVar (u0, s))
    (hval_new : forall (c : Fin CS.reps.length) (k : Nat) (hk : k < B * B + B),
      valVar' (allocNewLeafId T c, Fin.mk k hk) =
        (concreteOriginBlocks (fOutMid f u [(sigma, d)]
          (permWord (E.perm (u ++ [(sigma, d)])).symm CS.reps[c]))).getD k []) :
    DTreeComplete E CS B (extendDTree hB T isEmpty parCls skel) valVar' (u ++ [(sigma, d)]) := by
  have hK : 0 < CS.reps.length := CS.nonempty
  have hext := extendDTree_wf_and_ur hK hB hred hemp parCls skel hskel
  dsimp only at hext
  refine And.intro hext.1 (Or.inr (And.intro (by simp) ?_))
  intro c
  refine Exists.intro (allocNewLeafId T c) (And.intro (hext.2.2.1 c).1 (And.intro (hext.2.2.1 c).2.1 ?_))
  intro i
  rw [hext.2.2.2.2 c i]
  let w := permWord (E.perm (u ++ [(sigma, d)])).symm CS.reps[c]
  have hprop := skelOfAll_concretize f u [(sigma, d)] w
  rw [<- hskel_eq c] at hprop
  have hget_rhs : (concreteOriginBlocks (fOutR f (u ++ [(sigma, d)]) w)).getD i.val [] =
      ((skel c).getD i.val []).flatMap (fun sym => match sym with
        | .left j => (concreteOriginBlocks (fOutR f u ([(sigma, d)] ++ w))).getD j []
        | .middle k => (concreteOriginBlocks (fOutMid f u [(sigma, d)] w)).getD k []) := by
    rw [<- hprop]
    unfold concretizeBlocks
    let g : List NonRightSym -> OriginWord Gamma D := fun blk => blk.flatMap (fun sym => match sym with
      | .left j => (concreteOriginBlocks (fOutR f u ([(sigma, d)] ++ w))).getD j []
      | .middle k => (concreteOriginBlocks (fOutMid f u [(sigma, d)] w)).getD k [])
    change ((skel c).map g).getD i.val [] = g ((skel c).getD i.val [])
    by_cases hi : i.val < (skel c).length
    . have h1 : ((skel c).map g)[i.val]? = some (g (skel c)[i.val]) := by
        rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hi), List.getElem_map]
      have h2 : (skel c)[i.val]? = some ((skel c)[i.val]) := List.getElem?_eq_getElem hi
      simp only [List.getD, h1, h2, Option.getD_some]
    . have h1 : ((skel c).map g)[i.val]? = none :=
        List.getElem?_eq_none (by rw [List.length_map]; exact Nat.not_lt.mp hi)
      have h2 : (skel c)[i.val]? = none := List.getElem?_eq_none (Nat.not_lt.mp hi)
      simp only [List.getD, h1, h2, Option.getD_none]; rfl
  rw [hget_rhs]
  have hval_ur_old : forall (u0 : Fin (3 * CS.reps.length + 1)) (j : Fin B),
      T.active u0 = true ->
      evalDVars valVar' (urDTree T u0 (T.bl u0 j)) = evalDVars valVar (urDTree T u0 (T.bl u0 j)) := by
    intro u0 j hu0
    unfold evalDVars
    congr 1
    refine List.map_congr_left (fun x hx => ?_)
    have hmem_act : forall (n : Nat) (v : Fin (3 * CS.reps.length + 1)) (mu : List (DAtom CS.reps.length B)),
        T.active v = true ->
        (forall a, LMem a mu -> match a with | .var y => T.active y.1 = true | .pref _ => True) ->
        forall y, LMem y (urFuel T n v mu) -> T.active y.1 = true := by
      intro n
      induction n with
      | zero =>
          intro v mu _ hmu y hy
          cases List.mem_filterMap.mp hy with | intro a ha =>
          cases a with
          | pref _ => cases ha.2
          | var z =>
              have hzy := Option.some.inj ha.2
              rw [<- hzy]; exact hmu (.var z) ha.1
      | succ n ihn =>
          intro v mu hv hmu y hy
          cases List.mem_flatMap.mp hy with | intro a ha =>
          cases a with
          | var z =>
              simp only [List.mem_singleton] at ha
              rw [ha.2]; exact hmu (.var z) ha.1
          | pref j0 =>
              cases hp : T.parent v with
              | none => rw [hp] at ha; cases ha.2
              | some p =>
                  rw [hp] at ha
                  have hne_v : Not (v = rootNode CS.reps.length) := fun h => by
                    rw [h, hred.1.2.1] at hp; cases hp
                  have hp_act : T.active p = true := by
                    cases hred.1.2.2.2.2.2.1 v hv hne_v with | intro p' hp' =>
                    rw [hp] at hp'; cases Option.some.inj hp'.1; exact hp'.2
                  exact ihn p (T.bl p j0) hp_act (fun a' ha' => by
                    have hl := hred.2.2.2.1 p j0 a' ha'
                    cases a' with
                    | var z => dsimp only at hl; dsimp only; rw [hl]; exact hp_act
                    | pref _ => exact trivial) y ha.2
    have hact_x : T.active x.1 = true :=
      hmem_act (3 * CS.reps.length + 1) u0 (T.bl u0 j) hu0 (fun a ha => by
        have hl := hred.2.2.2.1 u0 j a ha
        cases a with
        | var z => dsimp only at hl; dsimp only; rw [hl]; exact hu0
        | pref _ => exact trivial) x hx
    exact hval_old x.1 hact_x x.2
  have hblk_b : forall sym, LMem sym ((skel c).getD i.val []) ->
      match sym with | .left j => j < B | .middle k => k < B := fun sym hs => by
    by_cases hi : i.val < (skel c).length
    . simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at hs
      exact (hskel c).2.1 _ sym (List.getElem_mem hi) hs
    . simp only [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hi), Option.getD_none] at hs
      cases hs
  suffices hms : forall ms : List NonRightSym,
      (forall sym, LMem sym ms -> match sym with | .left j => j < B | .middle k => k < B) ->
      evalDVars valVar' (ms.flatMap (fun sym => match sym with
        | .left j =>
            if isEmpty then []
            else if hj : j < B then
              urDTree T (findLeafOfCls T (parCls c)) (T.bl (findLeafOfCls T (parCls c)) (Fin.mk j hj))
            else []
        | .middle k =>
            if hk : k < B * B + B then [(allocNewLeafId T c, Fin.mk k hk)] else [])) =
      ms.flatMap (fun sym => match sym with
        | .left j => (concreteOriginBlocks (fOutR f u ([(sigma, d)] ++ w))).getD j []
        | .middle k => (concreteOriginBlocks (fOutMid f u [(sigma, d)] w)).getD k []) from
    hms ((skel c).getD i.val []) hblk_b
  intro ms hms
  induction ms with
  | nil => rfl
  | cons sym rest ih =>
      have hsym := hms sym (List.mem_cons_self ..)
      have ih' := ih (fun s hs => hms s (List.mem_cons_of_mem _ hs))
      simp only [List.flatMap_cons, evalDVars_append, ih']
      congr 1
      cases sym with
      | middle k =>
          dsimp only at hsym
          have hk : k < B * B + B := Nat.lt_of_lt_of_le hsym (Nat.le_add_left B (B * B))
          simp only [hk, dite_true, evalDVars, List.map_cons, List.map_nil, List.flatten_cons,
            List.flatten_nil, List.append_nil]
          exact hval_new c k hk
      | left j =>
          dsimp only at hsym
          rcases hcomp.2 with hnil | hne
          . have he : isEmpty = true := hemp.mpr hnil.2
            simp only [he, ite_true, evalDVars, List.map_nil, List.flatten_nil]
            have hu_nil : u = [] := hnil.1
            subst hu_nil
            have hnil_blocks : concreteOriginBlocks (fOutR f [] ([(sigma, d)] ++ w)) = [] := by
              rw [concreteOriginBlocks_fOutR_eq]
              have hzero : forall ts : OriginWord Gamma D,
                  (forall t, LMem t ts -> 1 <= t.2.2) ->
                  maximalRuns (fun t => decide (t.2.2 <= 0)) ts = [] := by
                intro ts hts
                induction ts with
                | nil => rfl
                | cons t rest iht =>
                    have h1 := hts t (List.mem_cons_self ..)
                    have hnot : Not (t.2.2 <= 0) := by omega
                    simp only [maximalRuns, decide_eq_false hnot, Bool.false_eq_true, ite_false]
                    exact iht (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
              exact hzero (f.run ([] ++ ([(sigma, d)] ++ w))) (fun t ht =>
                (f.origins_valid _ t.1 t.2.1 t.2.2 ht).1)
            rw [hnil_blocks]; simp [List.getD]
          . have hne_T : Not (isEmptyDTree T) := by
              intro hte
              cases hne.2 (Fin.mk 0 hK) with | intro th hth =>
              have hlc := hte.2.2 th
              rw [hth.2.1] at hlc; cases hlc.2.1
            have he : isEmpty = false := Bool.eq_false_iff.mpr (fun h => hne_T (hemp.mp h))
            simp only [he, Bool.false_eq_true, ite_false, hsym, dite_true]
            have hfl := findLeafOfCls_spec hred.1 hne_T (parCls c)
            rw [hval_ur_old _ (Fin.mk j hsym) hfl.1]
            cases hne.2 (parCls c) with | intro th hth =>
            have htheq : th = findLeafOfCls T (parCls c) := hfl.2.2 th hth.1 hth.2.1
            subst htheq
            rw [hth.2.2 (Fin.mk j hsym), hpar_eq hne.1 c]

end DependencyTrees

end PNP.Praveen20
