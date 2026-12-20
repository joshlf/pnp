/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Asynchronous Shared-Memory MWMR Renaming Model Core (Helmi-Higham-Woelfel 2014/2016)

This module establishes the self-contained, zero-Mathlib foundational model for asynchronous
shared-memory adaptive renaming using multi-writer multi-reader (MWMR) atomic registers,
following Section 2 (Preliminaries) of:

- Maryam Helmi, Lisa Higham, and Philipp Woelfel,
  *"Space Bounds for Adaptive Renaming"*,
  *DISC 2014* (`doi:10.1007/978-3-662-45174-8_21`), full version `arXiv:1603.04067v6`.

## Main Components

1. **Pure-`Nat` Finite Set, Ranking, and Pigeonhole Toolkit (Section 1):**
   - Strictly sorted canonical `Nat` finite sets (`NatSet`) with extensional equality, union,
     insertion, rank (`rank`), and smallest absent positive integer (`minAbsentPos`).
   - General `List.Nodup` subset cardinality, pigeonhole bounds with forbidden-name sets
     (`pigeonhole_nat_range_forbid`), injection cardinality bounds, and bucket averaging
     (`exists_mem_lt_of_sum_lt`).
2. **Asynchronous MWMR Shared-Memory Execution Model (Section 2):**
   - `ProcPhase` (`idle`, `inGetName`, `ownsName`, `inRelName`), `StepAction` (`invokeGetName`,
     `invokeRelName`, `readReg`, `writeReg`, `halt`), `SharedMemAlg`, and `Config`.
   - Total schedule execution `exec` over `List (Prod (Fin n) Choice)`, supporting both
     randomized / non-deterministic algorithms (arbitrary `Choice`) and deterministic
     algorithms (`Choice = Unit`).
3. **Adaptive Renaming Specifications and Progress Conditions (Section 3):**
   - Participation counts (`numParticipants`, `maxParticipants`), quiescent and quiet
     configurations, one-shot vs. long-lived algorithms, `b`-bounded `f`-adaptive renaming
     (`IsRenamingSpec`), non-deterministic solo-termination (`IsSoloTerminatingGetName`,
     `IsSoloTerminatingRelName`), obstruction-freedom, and uniform step-bounded wait-freedom.
4. **Covering, Indistinguishability, Block-Write, and Stopping Lemmas (Section 4):**
   - Configuration indistinguishability (`IndistTo`), silent-prefix erasure (`noWrite_indist`),
     exact covering (`ExactCover`) with register-count bound (`coversSet_card_le_m`),
     block-write obliteration (`blockWrite_obliterate`), and the universal solo-stopping lemma
     (`soloStopBeforeNewWrite`).
-/

set_option autoImplicit false

namespace PNP.HelmiHW16RenamingModelCore

/-! ## Section 1: Pure-`Nat` Finite Set, Ranking, and Pigeonhole Toolkit -/

/-- Check whether a list of natural numbers is strictly increasing. -/
def isSortedLT : List Nat -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b /\ isSortedLT (b :: rest)

/-- Every element in the tail of a strictly sorted list is strictly greater than the head. -/
theorem isSortedLT_head_lt {a : Nat} {xs : List Nat} (h : isSortedLT (a :: xs)) :
    forall x, Membership.mem xs x -> a < x := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact Nat.lt_trans h.1 (ih h.2 x hmem)

/-- The tail of a strictly sorted list is strictly sorted. -/
theorem isSortedLT_tail {a : Nat} {xs : List Nat} (h : isSortedLT (a :: xs)) :
    isSortedLT xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

/-- A strictly sorted list of natural numbers has no duplicate elements. -/
theorem isSortedLT_nodup {xs : List Nat} (h : isSortedLT xs) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    refine List.nodup_cons.mpr (And.intro ?_ (ih (isSortedLT_tail h)))
    intro hmem
    exact Nat.lt_irrefl a (isSortedLT_head_lt h a hmem)

/-- Two strictly sorted lists with the same membership predicate are structurally equal. -/
theorem isSortedLT_ext {xs ys : List Nat} (hx : isSortedLT xs) (hy : isSortedLT ys)
    (heq : forall z, Membership.mem xs z <-> Membership.mem ys z) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      have hb : Membership.mem ([] : List Nat) b := (heq b).mpr List.mem_cons_self
      cases hb
  | cons a as ih =>
    cases ys with
    | nil =>
      have ha : Membership.mem ([] : List Nat) a := (heq a).mp List.mem_cons_self
      cases ha
    | cons b bs =>
      have hab : a = b := by
        have ha_in : Membership.mem (b :: bs) a := (heq a).mp List.mem_cons_self
        have hb_in : Membership.mem (a :: as) b := (heq b).mpr List.mem_cons_self
        cases ha_in with
        | head => rfl
        | tail _ h1 =>
          have hba : b < a := isSortedLT_head_lt hy a h1
          cases hb_in with
          | head => rfl
          | tail _ h2 =>
            have hab' : a < b := isSortedLT_head_lt hx b h2
            omega
      subst hab
      congr 1
      apply ih (isSortedLT_tail hx) (isSortedLT_tail hy)
      intro z
      constructor
      . intro hza
        cases (heq z).mp (List.mem_cons_of_mem a hza) with
        | head => have hlt := isSortedLT_head_lt hx a hza; omega
        | tail _ hmem => exact hmem
      . intro hzb
        cases (heq z).mpr (List.mem_cons_of_mem a hzb) with
        | head => have hlt := isSortedLT_head_lt hy a hzb; omega
        | tail _ hmem => exact hmem

/-- Insert a natural number into a strictly sorted list, preserving strict sortedness. -/
def sortedInsert (x : Nat) : List Nat -> List Nat
  | [] => [x]
  | a :: rest =>
    if x < a then x :: a :: rest
    else if x = a then a :: rest
    else a :: sortedInsert x rest

/-- Membership characterization for `sortedInsert`. -/
theorem mem_sortedInsert (x y : Nat) (xs : List Nat) :
    Membership.mem (sortedInsert x xs) y <-> y = x \/ Membership.mem xs y := by
  induction xs with
  | nil => simp [sortedInsert]
  | cons a rest ih =>
    by_cases hlt : x < a
    . simp [sortedInsert, hlt]
    . by_cases heq : x = a
      . subst heq
        simp only [sortedInsert, Nat.lt_irrefl, ite_false, ite_true, List.mem_cons]
        constructor
        . intro h
          cases h with
          | inl h1 => exact Or.inl h1
          | inr h2 => exact Or.inr (Or.inr h2)
        . intro h
          cases h with
          | inl h1 => exact Or.inl h1
          | inr h2 => exact h2
      . simp only [sortedInsert, hlt, heq, ite_false, List.mem_cons, ih]
        constructor
        . intro h
          cases h with
          | inl h1 => exact Or.inr (Or.inl h1)
          | inr h2 =>
            cases h2 with
            | inl h3 => exact Or.inl h3
            | inr h4 => exact Or.inr (Or.inr h4)
        . intro h
          cases h with
          | inl h1 => exact Or.inr (Or.inl h1)
          | inr h2 =>
            cases h2 with
            | inl h3 => exact Or.inl h3
            | inr h4 => exact Or.inr (Or.inr h4)

/-- `sortedInsert` preserves `isSortedLT`. -/
theorem isSortedLT_sortedInsert (x : Nat) {xs : List Nat} (h : isSortedLT xs) :
    isSortedLT (sortedInsert x xs) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    by_cases hlt : x < a
    . simp only [sortedInsert, hlt, ite_true]
      exact And.intro hlt h
    . by_cases heq : x = a
      . subst heq
        simp only [sortedInsert, Nat.lt_irrefl, ite_false, ite_true]
        exact h
      . simp only [sortedInsert, hlt, heq, ite_false]
        have hax : a < x := by omega
        have htail : isSortedLT (sortedInsert x rest) := ih (isSortedLT_tail h)
        cases hrest : sortedInsert x rest with
        | nil =>
          have hmem : Membership.mem (sortedInsert x rest) x :=
            (mem_sortedInsert x x rest).mpr (Or.inl rfl)
          rw [hrest] at hmem
          cases hmem
        | cons b bs =>
          refine And.intro ?_ ?_
          . have hb : Membership.mem (sortedInsert x rest) b := by
              rw [hrest]; exact List.mem_cons_self
            cases (mem_sortedInsert x b rest).mp hb with
            | inl hbx => rw [hbx]; exact hax
            | inr hb_rest => exact isSortedLT_head_lt h b hb_rest
          . rw [hrest] at htail
            exact htail

/-- Union of two strictly sorted lists of natural numbers. -/
def sortedUnion (xs ys : List Nat) : List Nat :=
  xs.foldr sortedInsert ys

/-- Membership characterization for `sortedUnion`. -/
theorem mem_sortedUnion (z : Nat) (xs ys : List Nat) :
    Membership.mem (sortedUnion xs ys) z <-> Membership.mem xs z \/ Membership.mem ys z := by
  induction xs with
  | nil => simp [sortedUnion]
  | cons a rest ih =>
    simp only [sortedUnion, List.foldr_cons]
    rw [mem_sortedInsert]
    rw [show rest.foldr sortedInsert ys = sortedUnion rest ys from rfl]
    rw [ih]
    simp only [List.mem_cons]
    constructor
    . intro h
      cases h with
      | inl h1 => exact Or.inl (Or.inl h1)
      | inr h2 =>
        cases h2 with
        | inl h3 => exact Or.inl (Or.inr h3)
        | inr h4 => exact Or.inr h4
    . intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl h2 => exact Or.inl h2
        | inr h3 => exact Or.inr (Or.inl h3)
      | inr h4 => exact Or.inr (Or.inr h4)

/-- `sortedUnion` preserves `isSortedLT`. -/
theorem isSortedLT_sortedUnion (xs : List Nat) {ys : List Nat} (hy : isSortedLT ys) :
    isSortedLT (sortedUnion xs ys) := by
  induction xs with
  | nil => exact hy
  | cons a _ ih => exact isSortedLT_sortedInsert a ih

/-- Canonical strictly-sorted finite set of natural numbers (`0`-Mathlib). -/
structure NatSet where
  -- Underlying strictly increasing list of elements.
  elems : List Nat
  -- Proof that `elems` is strictly increasing.
  sorted : isSortedLT elems

instance : DecidableEq NatSet := fun a b =>
  match decEq a.elems b.elems with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (by cases heq; rfl))

/-- Empty `NatSet`. -/
def NatSet.empty : NatSet := NatSet.mk [] trivial

/-- Singleton `NatSet`. -/
def NatSet.singleton (x : Nat) : NatSet := NatSet.mk [x] trivial

/-- Membership predicate on `NatSet`. -/
def NatSet.mem (x : Nat) (s : NatSet) : Prop := Membership.mem s.elems x

/-- Decidable membership test on `NatSet`. -/
def NatSet.contains (x : Nat) (s : NatSet) : Bool := s.elems.contains x

/-- Cardinality of a `NatSet`. -/
def NatSet.card (s : NatSet) : Nat := s.elems.length

/-- Insert an element into a `NatSet`. -/
def NatSet.insert (x : Nat) (s : NatSet) : NatSet :=
  NatSet.mk (sortedInsert x s.elems) (isSortedLT_sortedInsert x s.sorted)

/-- Union of two `NatSet`s. -/
def NatSet.union (s t : NatSet) : NatSet :=
  NatSet.mk (sortedUnion s.elems t.elems) (isSortedLT_sortedUnion s.elems t.sorted)

/-- Subset relation on `NatSet`. -/
def NatSet.subset (s t : NatSet) : Prop := forall x, s.mem x -> t.mem x

/-- Extensionality for `NatSet`: equal membership implies structural equality. -/
theorem NatSet.ext {s t : NatSet} (h : forall x, s.mem x <-> t.mem x) : s = t := by
  cases s with
  | mk es hs =>
    cases t with
    | mk et ht =>
      have heq := isSortedLT_ext hs ht h
      cases heq
      rfl

/-- Underlying elements of a `NatSet` have no duplicates. -/
theorem NatSet.nodup (s : NatSet) : s.elems.Nodup := isSortedLT_nodup s.sorted

/-- Membership in `NatSet.empty` is false. -/
@[simp]
theorem NatSet.not_mem_empty (x : Nat) : Not (NatSet.empty.mem x) := by
  intro h; cases h

/-- Membership in `NatSet.singleton`. -/
@[simp]
theorem NatSet.mem_singleton (x y : Nat) : (NatSet.singleton x).mem y <-> y = x := by
  simp [NatSet.mem, NatSet.singleton]

/-- Membership in `NatSet.insert`. -/
@[simp]
theorem NatSet.mem_insert (x y : Nat) (s : NatSet) :
    (s.insert x).mem y <-> y = x \/ s.mem y :=
  mem_sortedInsert x y s.elems

/-- Membership in `NatSet.union`. -/
@[simp]
theorem NatSet.mem_union (z : Nat) (s t : NatSet) :
    (s.union t).mem z <-> s.mem z \/ t.mem z :=
  mem_sortedUnion z s.elems t.elems

/-- `NatSet.contains` agrees with `NatSet.mem`. -/
theorem NatSet.contains_eq_true (x : Nat) (s : NatSet) :
    s.contains x = true <-> s.mem x := by
  simp [NatSet.contains, NatSet.mem]

/-- Rank of `id` in `s`: the count of elements `y` in `s` with `y <= id`. -/
def NatSet.rank (id : Nat) (s : NatSet) : Nat :=
  (s.elems.filter (fun y => decide (y <= id))).length

/-- Helper: length of a filtered list is at most the original length. -/
theorem length_filter_le {alpha : Type} (p : alpha -> Bool) (xs : List alpha) :
    (xs.filter p).length <= xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    cases hpa : p a
    . simp [hpa]
      exact Nat.le_trans ih (Nat.le_succ _)
    . simp [hpa]
      exact ih

/-- Helper: if `p x = true` and `x` is in `xs`, then `(xs.filter p).length >= 1`. -/
theorem length_filter_pos {alpha : Type} (p : alpha -> Bool) {xs : List alpha} {x : alpha}
    (hmem : Membership.mem xs x) (hp : p x = true) : 1 <= (xs.filter p).length := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    cases hmem with
    | head =>
      simp [hp]
    | tail _ hmem' =>
      cases hpa : p a
      . simp [hpa]
        exact ih hmem'
      . simp [hpa]

/-- Helper: monotone predicate comparison on filtered list lengths. -/
theorem length_filter_mono {alpha : Type} {p q : alpha -> Bool} (xs : List alpha)
    (hpq : forall x, p x = true -> q x = true) :
    (xs.filter p).length <= (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    cases hpa : p a
    . cases hqa : q a
      . simp [hpa, hqa]; exact ih
      . simp [hpa, hqa]; exact Nat.le_trans ih (Nat.le_succ _)
    . have hqa : q a = true := hpq a hpa
      simp [hpa, hqa]
      exact ih

/-- Helper: filtering by `<= a` vs `<= b` when `a < b` and `b` is in `xs` strictly increases
the count. -/
theorem length_filter_lt_of_lt {xs : List Nat} {a b : Nat} (hab : a < b)
    (hb : Membership.mem xs b) :
    (xs.filter (fun y => decide (y <= a))).length <
    (xs.filter (fun y => decide (y <= b))).length := by
  induction xs with
  | nil => cases hb
  | cons x rest ih =>
    cases hb with
    | head =>
      have h1 : decide (b <= a) = false := by simp; omega
      have h2 : decide (b <= b) = true := by simp
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ite_false, ite_true, List.length_cons]
      have hle : (rest.filter (fun y => decide (y <= a))).length <=
          (rest.filter (fun y => decide (y <= b))).length :=
        length_filter_mono rest (fun y hy => by
          have hy' : y <= a := of_decide_eq_true hy
          exact decide_eq_true (Nat.le_trans hy' (Nat.le_of_lt hab)))
      omega
    | tail _ hb' =>
      have ih' := ih hb'
      by_cases hxa : x <= a
      . have hxb : x <= b := Nat.le_trans hxa (Nat.le_of_lt hab)
        simp [hxa, hxb]
        exact ih'
      . by_cases hxb : x <= b
        . simp [hxa, hxb]
          omega
        . simp [hxa, hxb]
          exact ih'

/-- If `p` belongs to `s`, then `1 <= s.rank p <= s.card`. -/
theorem NatSet.rank_bounds {p : Nat} {s : NatSet} (h : s.mem p) :
    1 <= s.rank p /\ s.rank p <= s.card := by
  constructor
  . exact length_filter_pos (fun y => decide (y <= p)) h (by simp)
  . exact length_filter_le _ _

/-- Distinct members of a `NatSet` receive distinct ranks. -/
theorem NatSet.rank_injective {p q : Nat} {s : NatSet} (hp : s.mem p) (hq : s.mem q)
    (hne : Not (p = q)) : Not (s.rank p = s.rank q) := by
  have hlt_or : p < q \/ q < p := by omega
  cases hlt_or with
  | inl hlt =>
    have hrank := length_filter_lt_of_lt hlt hq
    unfold NatSet.rank; omega
  | inr hlt =>
    have hrank := length_filter_lt_of_lt hlt hp
    unfold NatSet.rank; omega

/-- Helper loop finding the smallest positive integer starting at `k` not in `xs`. -/
def findMinAbsentAux (xs : List Nat) (k : Nat) : Nat -> Nat
  | 0 => k
  | fuel + 1 =>
    if xs.contains k then findMinAbsentAux xs (k + 1) fuel
    else k

/-- Smallest positive integer `>= 1` not appearing in `xs`. -/
def minAbsentPos (xs : List Nat) : Nat :=
  findMinAbsentAux xs 1 (xs.length + 1)

/-- Helper: `findMinAbsentAux` always returns a value `>= k` and `<= k + fuel`. -/
theorem findMinAbsentAux_bounds (xs : List Nat) (k fuel : Nat) :
    k <= findMinAbsentAux xs k fuel /\ findMinAbsentAux xs k fuel <= k + fuel := by
  induction fuel generalizing k with
  | zero => simp [findMinAbsentAux]
  | succ f ih =>
    simp only [findMinAbsentAux]
    cases hc : xs.contains k with
    | true =>
      simp only [ite_true]
      have h := ih (k + 1)
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      omega

/-- Helper: removing `k` from `[k, k + f + 1)` strictly drops the filter count when `k` is in `xs`. -/
theorem filter_interval_step {xs : List Nat} {k f : Nat} (hk : Membership.mem xs k) :
    (xs.filter (fun y => decide (k + 1 <= y /\ y < k + 1 + f))).length + 1 <=
    (xs.filter (fun y => decide (k <= y /\ y < k + (f + 1)))).length := by
  induction xs with
  | nil => cases hk
  | cons a rest ihr =>
    cases hk with
    | head =>
      have h1 : decide (k + 1 <= k /\ k < k + 1 + f) = false := by simp; omega
      have h2 : decide (k <= k /\ k < k + (f + 1)) = true := by simp
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ite_false, ite_true, List.length_cons]
      have hle := length_filter_mono rest (p := fun y => decide (k + 1 <= y /\ y < k + 1 + f))
        (q := fun y => decide (k <= y /\ y < k + (f + 1))) (fun y hy => by
          have hy' := of_decide_eq_true hy
          exact decide_eq_true (by omega))
      omega
    | tail _ hmem' =>
      have hrec := ihr hmem'
      by_cases ha1 : k + 1 <= a /\ a < k + 1 + f
      . have ha2 : k <= a /\ a < k + (f + 1) := by omega
        have hb1 : decide (k + 1 <= a /\ a < k + 1 + f) = true := decide_eq_true ha1
        have hb2 : decide (k <= a /\ a < k + (f + 1)) = true := decide_eq_true ha2
        simp only [List.filter_cons, hb1, hb2, ite_true, List.length_cons]
        omega
      . by_cases ha2 : k <= a /\ a < k + (f + 1)
        . have hb1 : decide (k + 1 <= a /\ a < k + 1 + f) = false := decide_eq_false ha1
          have hb2 : decide (k <= a /\ a < k + (f + 1)) = true := decide_eq_true ha2
          simp only [List.filter_cons, hb1, hb2, Bool.false_eq_true, ite_false, ite_true,
            List.length_cons]
          omega
        . have hb1 : decide (k + 1 <= a /\ a < k + 1 + f) = false := decide_eq_false ha1
          have hb2 : decide (k <= a /\ a < k + (f + 1)) = false := decide_eq_false ha2
          simp only [List.filter_cons, hb1, hb2, Bool.false_eq_true, ite_false]
          exact hrec

/-- Helper: if `xs` contains fewer than `fuel` elements in `[k, k + fuel)`, then
`findMinAbsentAux xs k fuel` is strictly below `k + fuel` and not in `xs`. -/
theorem findMinAbsentAux_spec_lt (xs : List Nat) (k fuel : Nat)
    (hfuel : (xs.filter (fun y => decide (k <= y /\ y < k + fuel))).length < fuel) :
    findMinAbsentAux xs k fuel < k + fuel /\
    Not (Membership.mem xs (findMinAbsentAux xs k fuel)) := by
  induction fuel generalizing k with
  | zero => omega
  | succ f ih =>
    simp only [findMinAbsentAux]
    cases hc : xs.contains k with
    | true =>
      simp only [ite_true]
      have hk_mem : Membership.mem xs k := List.contains_iff_mem.mp hc
      have hsub := filter_interval_step (f := f) hk_mem
      have hrec := ih (k + 1) (by omega)
      exact And.intro (by omega) hrec.2
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine And.intro (by omega) ?_
      intro hmem
      have ht : xs.contains k = true := List.contains_iff_mem.mpr hmem
      rw [hc] at ht; cases ht

/-- `minAbsentPos xs` is at least `1`, at most `xs.length + 1`, and not a member of `xs`. -/
theorem minAbsentPos_spec (xs : List Nat) :
    1 <= minAbsentPos xs /\
    minAbsentPos xs <= xs.length + 1 /\
    Not (Membership.mem xs (minAbsentPos xs)) := by
  have hb := findMinAbsentAux_bounds xs 1 (xs.length + 1)
  have hlt := findMinAbsentAux_spec_lt xs 1 (xs.length + 1) (by
    have hle := length_filter_le (fun y => decide (1 <= y /\ y < 1 + (xs.length + 1))) xs
    omega)
  unfold minAbsentPos
  exact And.intro hb.1 (And.intro (by omega) hlt.2)

/-- Every positive integer strictly below `minAbsentPos xs` is a member of `xs`. -/
theorem mem_of_lt_minAbsentPos {xs : List Nat} {j : Nat}
    (hj1 : 1 <= j) (hj2 : j < minAbsentPos xs) : Membership.mem xs j := by
  suffices hgen : forall (k fuel : Nat),
      k <= j -> j < findMinAbsentAux xs k fuel -> Membership.mem xs j by
    exact hgen 1 (xs.length + 1) hj1 hj2
  intro k fuel
  induction fuel generalizing k with
  | zero =>
    intro h1 h2
    simp only [findMinAbsentAux] at h2
    omega
  | succ f ih =>
    intro h1 h2
    simp only [findMinAbsentAux] at h2
    cases hc : xs.contains k with
    | true =>
      simp only [hc, ite_true] at h2
      by_cases hjk : j = k
      . subst hjk
        exact List.contains_iff_mem.mp hc
      . exact ih (k + 1) (by omega) h2
    | false =>
      simp only [hc, Bool.false_eq_true, ite_false] at h2
      omega

/-- `minAbsentPos` depends only on the membership set of `xs`, not order or duplicates. -/
theorem minAbsentPos_ext {xs ys : List Nat}
    (h : forall z, Membership.mem xs z <-> Membership.mem ys z) :
    minAbsentPos xs = minAbsentPos ys := by
  have hx := minAbsentPos_spec xs
  have hy := minAbsentPos_spec ys
  by_cases hlt : minAbsentPos xs < minAbsentPos ys
  . have hmem : Membership.mem ys (minAbsentPos xs) := mem_of_lt_minAbsentPos hx.1 hlt
    exact False.elim (hx.2.2 ((h _).mpr hmem))
  . by_cases hgt : minAbsentPos ys < minAbsentPos xs
    . have hmem : Membership.mem xs (minAbsentPos ys) := mem_of_lt_minAbsentPos hy.1 hgt
      exact False.elim (hy.2.2 ((h _).mp hmem))
    . omega

/-- If `xs` has no duplicates and every element of `xs` belongs to `ys`, then
`xs.length <= ys.length`. -/
theorem nodup_subset_length_le {alpha : Type} [DecidableEq alpha] {xs ys : List alpha}
    (hnd : xs.Nodup) (hsub : forall x, Membership.mem xs x -> Membership.mem ys x) :
    xs.length <= ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    have hcons := List.nodup_cons.mp hnd
    have ha : Membership.mem ys a := hsub a List.mem_cons_self
    have hrest_sub : forall x, Membership.mem rest x -> Membership.mem (ys.erase a) x := by
      intro x hx
      have hne : Not (x = a) := fun h => by subst h; exact hcons.1 hx
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hcons.2 hrest_sub
    have herase : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- If `xs` and `ys` have no duplicates, `xs` is a subset of `ys`, and `xs.length = ys.length`,
then `ys` is a subset of `xs`. -/
theorem nodup_subset_eq_of_length_eq {alpha : Type} [DecidableEq alpha] {xs ys : List alpha}
    (hx : xs.Nodup) (_hy : ys.Nodup)
    (hsub : forall x, Membership.mem xs x -> Membership.mem ys x)
    (hlen : xs.length = ys.length) :
    forall y, Membership.mem ys y -> Membership.mem xs y := by
  intro y hy_mem
  by_cases hmem : Membership.mem xs y
  . exact hmem
  . exfalso
    have hnd' : (y :: xs).Nodup := List.nodup_cons.mpr (And.intro hmem hx)
    have hsub' : forall z, Membership.mem (y :: xs) z -> Membership.mem ys z := by
      intro z hz
      cases hz with
      | head => exact hy_mem
      | tail _ hz' => exact hsub z hz'
    have hle := nodup_subset_length_le hnd' hsub'
    simp only [List.length_cons] at hle
    omega

/-- Cardinality of a `NatSet` subset is at most the superset's cardinality. -/
theorem NatSet.card_le_of_subset {s t : NatSet} (h : s.subset t) : s.card <= t.card :=
  nodup_subset_length_le s.nodup h

/-- Two `NatSet`s with `s.subset t` and `s.card = t.card` are equal. -/
theorem NatSet.eq_of_subset_of_card_eq {s t : NatSet} (h : s.subset t) (hc : s.card = t.card) :
    s = t := by
  apply NatSet.ext
  intro x
  constructor
  . exact h x
  . exact nodup_subset_eq_of_length_eq s.nodup t.nodup h hc x

/-- If `f : alpha -> beta` maps a `Nodup` list `xs` injectively into `ys`, then
`xs.length <= ys.length`. -/
theorem nodup_card_le_of_inj {alpha beta : Type} [DecidableEq beta]
    {xs : List alpha} {ys : List beta} (f : alpha -> beta)
    (hnd : xs.Nodup)
    (himg : forall x, Membership.mem xs x -> Membership.mem ys (f x))
    (hinj : forall x y, Membership.mem xs x -> Membership.mem xs y -> f x = f y -> x = y) :
    xs.length <= ys.length := by
  have hmap_nd : (xs.map f).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons a rest ih =>
      have hc := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr (And.intro ?_ ?_)
      . intro hmem
        cases List.mem_map.mp hmem with
        | intro b hb =>
          have heq := hinj b a (List.mem_cons_of_mem a hb.1) List.mem_cons_self hb.2
          subst heq
          exact hc.1 hb.1
      . apply ih hc.2
        . intro x hx; exact himg x (List.mem_cons_of_mem a hx)
        . intro x y hx hy hxy
          exact hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hxy
  have hle := nodup_subset_length_le hmap_nd (fun z hz => by
    cases List.mem_map.mp hz with
    | intro x hx => rw [<- hx.2]; exact himg x hx.1)
  rw [List.length_map] at hle
  exact hle

/-- Every `Nodup` list of elements of `Fin k` has length at most `k`. -/
theorem nodup_fin_length_le {k : Nat} {xs : List (Fin k)} (hnd : xs.Nodup) : xs.length <= k := by
  have hle := nodup_subset_length_le hnd (fun x _ => List.mem_finRange x)
  rw [List.length_finRange] at hle
  exact hle

/-- Canonical enumeration of `{1, ..., B}`. -/
def posRange (B : Nat) : List Nat :=
  (List.range B).map (fun i => i + 1)

/-- Membership in `posRange B` is equivalent to `1 <= x /\ x <= B`. -/
theorem mem_posRange {B x : Nat} : Membership.mem (posRange B) x <-> 1 <= x /\ x <= B := by
  simp only [posRange, List.mem_map, List.mem_range]
  constructor
  . intro h
    cases h with
    | intro i hi => omega
  . intro h
    refine Exists.intro (x - 1) (And.intro ?_ ?_) <;> omega

/-- Length of `posRange B` is `B`. -/
@[simp]
theorem length_posRange (B : Nat) : (posRange B).length = B := by
  simp [posRange]

/-- Pigeonhole principle with forbidden set: if a `Nodup` list `P` maps injectively via `f` into
`{1, ..., B} \ U`, where `U` is a `Nodup` list of elements in `{1, ..., B}`, then
`P.length + U.length <= B`. -/
theorem pigeonhole_nat_range_forbid {alpha : Type} {P : List alpha} {U : List Nat} {B : Nat}
    (f : alpha -> Nat)
    (hP : P.Nodup) (hU : U.Nodup)
    (hU_range : forall u, Membership.mem U u -> 1 <= u /\ u <= B)
    (hf_range : forall p, Membership.mem P p -> 1 <= f p /\ f p <= B)
    (hf_disj : forall p, Membership.mem P p -> Not (Membership.mem U (f p)))
    (hf_inj : forall p q, Membership.mem P p -> Membership.mem P q -> f p = f q -> p = q) :
    P.length + U.length <= B := by
  have hmap_nd : (P.map f).Nodup := by
    induction P with
    | nil => exact List.nodup_nil
    | cons a rest ih =>
      have hc := List.nodup_cons.mp hP
      refine List.nodup_cons.mpr (And.intro ?_ ?_)
      . intro hmem
        cases List.mem_map.mp hmem with
        | intro b hb =>
          have heq := hf_inj b a (List.mem_cons_of_mem a hb.1) List.mem_cons_self hb.2
          subst heq
          exact hc.1 hb.1
      . apply ih hc.2
        . intro p hp; exact hf_range p (List.mem_cons_of_mem a hp)
        . intro p hp; exact hf_disj p (List.mem_cons_of_mem a hp)
        . intro p q hp hq hpq
          exact hf_inj p q (List.mem_cons_of_mem a hp) (List.mem_cons_of_mem a hq) hpq
  have happ_nd : (P.map f ++ U).Nodup := by
    refine List.nodup_append.mpr (And.intro hmap_nd (And.intro hU ?_))
    intro x hx y hy hxy
    subst hxy
    cases List.mem_map.mp hx with
    | intro p hp =>
      rw [<- hp.2] at hy
      exact hf_disj p hp.1 hy
  have hsub : forall z, Membership.mem (P.map f ++ U) z -> Membership.mem (posRange B) z := by
    intro z hz
    cases List.mem_append.mp hz with
    | inl hz1 =>
      cases List.mem_map.mp hz1 with
      | intro p hp =>
        rw [<- hp.2]
        exact mem_posRange.mpr (hf_range p hp.1)
    | inr hz2 => exact mem_posRange.mpr (hU_range z hz2)
  have hle := nodup_subset_length_le happ_nd hsub
  rw [List.length_append, List.length_map, length_posRange] at hle
  exact hle

/-- Special case of `pigeonhole_nat_range_forbid` with no forbidden set. -/
theorem pigeonhole_nat_range {alpha : Type} {P : List alpha} {B : Nat} (f : alpha -> Nat)
    (hP : P.Nodup)
    (hf_range : forall p, Membership.mem P p -> 1 <= f p /\ f p <= B)
    (hf_inj : forall p q, Membership.mem P p -> Membership.mem P q -> f p = f q -> p = q) :
    P.length <= B := by
  have h := pigeonhole_nat_range_forbid (U := []) f hP List.nodup_nil
    (fun _ hu => by cases hu) hf_range (fun _ _ h => by cases h) hf_inj
  simp only [List.length_nil, Nat.add_zero] at h
  exact h

/-- Bucket averaging / pigeonhole on sums: if `xs` is non-empty and the sum of `w` over `xs` is
strictly less than `xs.length * K`, then some `x` in `xs` satisfies `w x < K`. -/
theorem exists_mem_lt_of_sum_lt {alpha : Type} {xs : List alpha} {w : alpha -> Nat} {K : Nat}
    (hne : Not (xs = [])) (hsum : (xs.map w).sum < xs.length * K) :
    Exists fun x => Membership.mem xs x /\ w x < K := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    by_cases ha : w a < K
    . exact Exists.intro a (And.intro List.mem_cons_self ha)
    . cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.length_cons, List.length_nil] at hsum
        omega
      | cons b bs =>
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
        have hrest_sum : ((b :: bs).map w).sum < (b :: bs).length * K := by
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hmul : ((b :: bs).length + 1) * K = (b :: bs).length * K + K := by
            rw [Nat.add_mul, Nat.one_mul]
          simp only [List.length_cons] at hmul
          omega
        cases ih (by intro h; cases h) hrest_sum with
        | intro x hx => exact Exists.intro x (And.intro (List.mem_cons_of_mem a hx.1) hx.2)

/-- Deduplicate a list while preserving membership. -/
def dedupList {alpha : Type} [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | a :: rest =>
    let r := dedupList rest
    if Membership.mem r a then r else a :: r

/-- Membership in `dedupList` equals membership in the original list. -/
theorem mem_dedupList {alpha : Type} [DecidableEq alpha] {xs : List alpha} {x : alpha} :
    Membership.mem (dedupList xs) x <-> Membership.mem xs x := by
  induction xs with
  | nil => simp [dedupList]
  | cons a rest ih =>
    simp only [dedupList]
    by_cases ha : Membership.mem (dedupList rest) a
    . simp only [ha, ite_true, ih, List.mem_cons]
      constructor
      . intro h; exact Or.inr h
      . intro h
        cases h with
        | inl h1 => subst h1; exact ih.mp ha
        | inr h2 => exact h2
    . simp only [ha, ite_false, List.mem_cons, ih]

/-- `dedupList` produces a `Nodup` list. -/
theorem nodup_dedupList {alpha : Type} [DecidableEq alpha] (xs : List alpha) :
    (dedupList xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [dedupList]
    by_cases ha : Membership.mem (dedupList rest) a
    . simp only [ha, ite_true]; exact ih
    . simp only [ha, ite_false]; exact List.nodup_cons.mpr (And.intro ha ih)

/-- Length of `dedupList` is at most the original length. -/
theorem length_dedupList_le {alpha : Type} [DecidableEq alpha] (xs : List alpha) :
    (dedupList xs).length <= xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [dedupList, List.length_cons]
    by_cases ha : Membership.mem (dedupList rest) a
    . simp only [ha, ite_true]; omega
    . simp only [ha, ite_false, List.length_cons]; omega

/-- Extract a sublist of exact length `k` from any list with `k <= xs.length`. -/
theorem take_nodup_length {alpha : Type} {xs : List alpha} {k : Nat}
    (hnd : xs.Nodup) (hk : k <= xs.length) :
    (xs.take k).Nodup /\ (xs.take k).length = k /\
    (forall x, Membership.mem (xs.take k) x -> Membership.mem xs x) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . exact hnd.sublist (List.take_sublist k xs)
  . rw [List.length_take]; omega
  . intro x hx; exact List.mem_of_mem_take hx

/-- Partition `Fin n` by a decidable predicate: filtered counts sum to `n`. -/
theorem fin_partition_card {n : Nat} (p : Fin n -> Bool) :
    ((List.finRange n).filter p).length +
    ((List.finRange n).filter (fun i => !p i)).length = n := by
  have hgen : forall (xs : List (Fin n)),
      (xs.filter p).length + (xs.filter (fun i => !p i)).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      cases hpa : p a
      . simp [hpa]; omega
      . simp [hpa]; omega
  have h := hgen (List.finRange n)
  rw [List.length_finRange] at h
  exact h

/-- Disjoint `Nodup` lists of `Fin n` have lengths summing to at most `n`. -/
theorem disjoint_fin_lengths_le {n : Nat} {xs ys : List (Fin n)}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hdisj : forall p, Membership.mem xs p -> Not (Membership.mem ys p)) :
    xs.length + ys.length <= n := by
  have happ : (xs ++ ys).Nodup := List.nodup_append.mpr
    (And.intro hx (And.intro hy (fun a ha b hb hab => by subst hab; exact hdisj a ha hb)))
  have hle := nodup_fin_length_le happ
  rw [List.length_append] at hle
  exact hle

/-- If a `Nodup` list `xs` in `Fin n` has length `< n`, there exists `p : Fin n` not in `xs`. -/
theorem exists_not_mem_of_length_lt {n : Nat} {xs : List (Fin n)}
    (_hnd : xs.Nodup) (hlt : xs.length < n) :
    Exists fun p : Fin n => Not (Membership.mem xs p) := by
  have hcompl : ((List.finRange n).filter (fun p => !decide (Membership.mem xs p))).length > 0 := by
    have hsum := fin_partition_card (fun p : Fin n => decide (Membership.mem xs p))
    have hfilt_le :
        ((List.finRange n).filter (fun p => decide (Membership.mem xs p))).length <= xs.length := by
      apply nodup_subset_length_le
      . exact (List.nodup_finRange n).filter _
      . intro p hp
        exact of_decide_eq_true (List.mem_filter.mp hp).2
    omega
  cases hlist : (List.finRange n).filter (fun p => !decide (Membership.mem xs p)) with
  | nil => rw [hlist] at hcompl; cases hcompl
  | cons p _ =>
    refine Exists.intro p ?_
    have hp : Membership.mem ((List.finRange n).filter (fun q => !decide (Membership.mem xs q))) p := by
      rw [hlist]; exact List.mem_cons_self
    have hcond := (List.mem_filter.mp hp).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hcond
    exact hcond

/-! ## Section 2: Asynchronous MWMR Shared-Memory Execution Model -/

/-- Operational lifecycle phase of a process in a renaming object (Section 2, Preliminaries). -/
inductive ProcPhase where
  -- Process is idle (has not started `getName()`, or has completed `relName()`).
  | idle
  -- Process is currently executing `getName()` and has not yet returned a name.
  | inGetName
  -- Process has returned name `x` from `getName()` and has not yet invoked `relName()`.
  | ownsName (x : Nat)
  -- Process is currently executing `relName()` and has not yet returned to `idle`.
  | inRelName
  deriving DecidableEq, Repr

/-- Whether a process phase counts as participating (`phase != idle`). -/
def ProcPhase.participates : ProcPhase -> Bool
  | .idle => false
  | _ => true

/-- Extract the owned name if the process is in phase `ownsName x`. -/
def ProcPhase.ownedName? : ProcPhase -> Option Nat
  | .ownsName x => some x
  | _ => none

/-- Next atomic shared-memory or method-invocation step poised by a process. -/
inductive StepAction (m : Nat) (State Val Choice : Type) where
  -- Invoke `getName()`, transitioning local state based on random outcome `Choice`.
  | invokeGetName (next : Choice -> State)
  -- Invoke `relName()`, transitioning local state based on random outcome `Choice`.
  | invokeRelName (next : Choice -> State)
  -- Atomically read MWMR register `r`, transitioning based on read value and `Choice`.
  | readReg (r : Fin m) (next : Val -> Choice -> State)
  -- Atomically write `v` to MWMR register `r`, transitioning based on `Choice`.
  | writeReg (r : Fin m) (v : Val) (next : Choice -> State)
  -- Halted no-op (e.g., after a process completes one-shot `getName()`).
  | halt

/-- An asynchronous shared-memory MWMR register algorithm for `n` processes and `m` registers.
Deterministic algorithms instantiate `Choice := Unit`; non-deterministic/randomized algorithms
instantiate `Choice` with their per-step local choice outcomes. -/
structure SharedMemAlg (n m : Nat) (State Val Choice : Type) where
  -- Initial local state of each process `p : Fin n`.
  initState : Fin n -> State
  -- Initial value stored in each shared register `r : Fin m`.
  initReg : Fin m -> Val
  -- Operational renaming phase determined by a process's local state.
  phase : State -> ProcPhase
  -- Next atomic action poised by process `p` in local state `s`.
  action : Fin n -> State -> StepAction m State Val Choice
  -- Every process begins in the `idle` phase.
  init_idle : forall p, phase (initState p) = ProcPhase.idle
  -- In the `idle` phase, a process is poised to invoke `getName()`.
  idle_action : forall p s, phase s = ProcPhase.idle ->
    Exists fun next => action p s = StepAction.invokeGetName next
  -- Invoking `getName()` enters `inGetName` or immediately returns `ownsName x`.
  invokeGetName_phase : forall p s next tau,
    action p s = StepAction.invokeGetName next ->
    phase (next tau) = ProcPhase.inGetName \/
    Exists fun x => phase (next tau) = ProcPhase.ownsName x
  -- While in `inGetName`, the next step is a shared register read or write.
  inGetName_action : forall p s, phase s = ProcPhase.inGetName ->
    (Exists fun r => Exists fun next => action p s = StepAction.readReg r next) \/
    (Exists fun r => Exists fun v => Exists fun next => action p s = StepAction.writeReg r v next)
  -- A read during `inGetName` stays in `inGetName` or completes `getName()` with `ownsName x`.
  inGetName_read_phase : forall p s r next v tau,
    phase s = ProcPhase.inGetName -> action p s = StepAction.readReg r next ->
    phase (next v tau) = ProcPhase.inGetName \/
    Exists fun x => phase (next v tau) = ProcPhase.ownsName x
  -- A write during `inGetName` stays in `inGetName` or completes `getName()` with `ownsName x`.
  inGetName_write_phase : forall p s r v next tau,
    phase s = ProcPhase.inGetName -> action p s = StepAction.writeReg r v next ->
    phase (next tau) = ProcPhase.inGetName \/
    Exists fun x => phase (next tau) = ProcPhase.ownsName x
  -- While owning a name, a process either halts (one-shot) or invokes `relName()` (long-lived).
  ownsName_action : forall p s x, phase s = ProcPhase.ownsName x ->
    action p s = StepAction.halt \/ Exists fun next => action p s = StepAction.invokeRelName next
  -- Invoking `relName()` enters `inRelName` or immediately returns to `idle`.
  invokeRelName_phase : forall p s next tau,
    action p s = StepAction.invokeRelName next ->
    phase (next tau) = ProcPhase.inRelName \/ phase (next tau) = ProcPhase.idle
  -- While in `inRelName`, the next step is a shared register read or write.
  inRelName_action : forall p s, phase s = ProcPhase.inRelName ->
    (Exists fun r => Exists fun next => action p s = StepAction.readReg r next) \/
    (Exists fun r => Exists fun v => Exists fun next => action p s = StepAction.writeReg r v next)
  -- A read during `inRelName` stays in `inRelName` or completes `relName()` to `idle`.
  inRelName_read_phase : forall p s r next v tau,
    phase s = ProcPhase.inRelName -> action p s = StepAction.readReg r next ->
    phase (next v tau) = ProcPhase.inRelName \/ phase (next v tau) = ProcPhase.idle
  -- A write during `inRelName` stays in `inRelName` or completes `relName()` to `idle`.
  inRelName_write_phase : forall p s r v next tau,
    phase s = ProcPhase.inRelName -> action p s = StepAction.writeReg r v next ->
    phase (next tau) = ProcPhase.inRelName \/ phase (next tau) = ProcPhase.idle

/-- A global system configuration consisting of local process states and shared register values. -/
structure Config (n m : Nat) (State Val : Type) where
  -- Local state of each process `p : Fin n`.
  proc : Fin n -> State
  -- Value of each shared MWMR register `r : Fin m`.
  reg : Fin m -> Val

/-- Functional point update on a finite domain. -/
def updateFn {alpha beta : Type} [DecidableEq alpha] (f : alpha -> beta) (k : alpha) (v : beta) :
    alpha -> beta :=
  fun x => if x = k then v else f x

/-- Evaluating `updateFn` at the updated key returns the new value. -/
@[simp]
theorem updateFn_same {alpha beta : Type} [DecidableEq alpha]
    (f : alpha -> beta) (k : alpha) (v : beta) :
    updateFn f k v k = v := by
  simp [updateFn]

/-- Evaluating `updateFn` at a distinct key returns the original value. -/
@[simp]
theorem updateFn_other {alpha beta : Type} [DecidableEq alpha]
    (f : alpha -> beta) {k x : alpha} (v : beta) (hne : Not (x = k)) :
    updateFn f k v x = f x := by
  simp [updateFn, hne]

/-- Initial configuration `C*` of algorithm `A`. -/
def initCfg {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) : Config n m State Val :=
  Config.mk A.initState A.initReg

/-- A single scheduled step `(p, tau)` consisting of a process identifier and local choice outcome. -/
abbrev Step (n : Nat) (Choice : Type) := Prod (Fin n) Choice

/-- A finite schedule is a list of scheduled steps. -/
abbrev Schedule (n : Nat) (Choice : Type) := List (Step n Choice)

/-- Execute a single atomic step `(p, tau)` from configuration `C`. -/
def stepCfg {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (st : Step n Choice) : Config n m State Val :=
  let p := st.1
  let tau := st.2
  match A.action p (C.proc p) with
  | .invokeGetName next => Config.mk (updateFn C.proc p (next tau)) C.reg
  | .invokeRelName next => Config.mk (updateFn C.proc p (next tau)) C.reg
  | .readReg r next => Config.mk (updateFn C.proc p (next (C.reg r) tau)) C.reg
  | .writeReg r v next => Config.mk (updateFn C.proc p (next tau)) (updateFn C.reg r v)
  | .halt => C

/-- Execute a finite schedule `sigma` starting from configuration `C`. -/
def exec {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) :
    Config n m State Val -> Schedule n Choice -> Config n m State Val
  | C, [] => C
  | C, st :: rest => exec A (stepCfg A C st) rest

/-- Executing the empty schedule is the identity. -/
@[simp]
theorem exec_nil {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val) :
    exec A C [] = C := rfl

/-- Executing a one-step cons schedule unfolds to `stepCfg`. -/
@[simp]
theorem exec_cons {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (st : Step n Choice) (rest : Schedule n Choice) :
    exec A C (st :: rest) = exec A (stepCfg A C st) rest := rfl

/-- Schedule concatenation composes executions sequentially. -/
theorem exec_append {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (s1 s2 : Schedule n Choice) :
    exec A C (s1 ++ s2) = exec A (exec A C s1) s2 := by
  induction s1 generalizing C with
  | nil => rfl
  | cons st _ ih => exact ih (stepCfg A C st)

/-- Reachability from the initial configuration `initCfg A`. -/
def Reachable {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val) : Prop :=
  Exists fun sigma => exec A (initCfg A) sigma = C

/-- The initial configuration is reachable via the empty schedule. -/
theorem reachable_init {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) : Reachable A (initCfg A) :=
  Exists.intro [] rfl

/-- Extending a reachable configuration by any schedule preserves reachability. -/
theorem reachable_exec {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {C : Config n m State Val}
    (hC : Reachable A C) (sigma : Schedule n Choice) : Reachable A (exec A C sigma) := by
  cases hC with
  | intro pre hpre =>
    subst hpre
    exact Exists.intro (pre ++ sigma) (exec_append A (initCfg A) pre sigma)

/-- A schedule is `P`-only if every stepping process belongs to `P`. -/
def IsSetOnly {n : Nat} {Choice : Type} (P : Fin n -> Prop) (sigma : Schedule n Choice) : Prop :=
  forall st, Membership.mem sigma st -> P st.1

/-- A schedule is `p`-only if every step is taken by process `p`. -/
def IsProcOnly {n : Nat} {Choice : Type} (p : Fin n) (sigma : Schedule n Choice) : Prop :=
  IsSetOnly (fun q => q = p) sigma

/-- The empty schedule is `P`-only for every predicate `P`. -/
theorem isSetOnly_nil {n : Nat} {Choice : Type} (P : Fin n -> Prop) :
    IsSetOnly (Choice := Choice) P [] := by
  intro _ h; cases h

/-- Concatenation of two `P`-only schedules is `P`-only. -/
theorem isSetOnly_append {n : Nat} {Choice : Type} {P : Fin n -> Prop}
    {s1 s2 : Schedule n Choice} (h1 : IsSetOnly P s1) (h2 : IsSetOnly P s2) :
    IsSetOnly P (s1 ++ s2) := by
  intro st hst
  cases List.mem_append.mp hst with
  | inl hm1 => exact h1 st hm1
  | inr hm2 => exact h2 st hm2

/-- Monotonicity of `IsSetOnly` in the process predicate. -/
theorem isSetOnly_mono {n : Nat} {Choice : Type} {P Q : Fin n -> Prop}
    {sigma : Schedule n Choice} (h : IsSetOnly P sigma) (hPQ : forall p, P p -> Q p) :
    IsSetOnly Q sigma :=
  fun st hst => hPQ st.1 (h st hst)

/-- Deduplicated list of processes appearing in schedule `sigma`. -/
def procsOf {n : Nat} {Choice : Type} (sigma : Schedule n Choice) : List (Fin n) :=
  dedupList (sigma.map Prod.fst)

/-- Membership in `procsOf sigma`. -/
theorem mem_procsOf {n : Nat} {Choice : Type} {sigma : Schedule n Choice} {p : Fin n} :
    Membership.mem (procsOf sigma) p <-> Exists fun st => Membership.mem sigma st /\ st.1 = p := by
  rw [procsOf, mem_dedupList, List.mem_map]

/-- `procsOf sigma` has no duplicates. -/
theorem nodup_procsOf {n : Nat} {Choice : Type} (sigma : Schedule n Choice) :
    (procsOf sigma).Nodup :=
  nodup_dedupList _

/-- A single step by `st.1` leaves the local state of every other process unchanged. -/
theorem stepCfg_proc_other {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (st : Step n Choice) {q : Fin n} (hne : Not (q = st.1)) :
    (stepCfg A C st).proc q = C.proc q := by
  simp only [stepCfg]
  cases A.action st.1 (C.proc st.1) <;> simp [hne]

/-- A schedule in which process `q` does not appear leaves `q`'s local state unchanged. -/
theorem exec_proc_unaffected {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    {sigma : Schedule n Choice} {q : Fin n}
    (hnot : forall st, Membership.mem sigma st -> Not (st.1 = q)) :
    (exec A C sigma).proc q = C.proc q := by
  induction sigma generalizing C with
  | nil => rfl
  | cons st rest ih =>
    have hq : Not (q = st.1) := fun heq => hnot st List.mem_cons_self heq.symm
    rw [exec_cons, ih (stepCfg A C st) (fun s hs => hnot s (List.mem_cons_of_mem st hs))]
    exact stepCfg_proc_other A C st hq

/-! ## Section 3: Adaptive Renaming Specifications and Progress Conditions -/

/-- Whether process `p` participates in configuration `C` (`phase != idle`). -/
def participates {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val) (p : Fin n) : Bool :=
  (A.phase (C.proc p)).participates

/-- Whether process `p` owns name `x` in configuration `C`. -/
def OwnsName {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val) (p : Fin n) (x : Nat) : Prop :=
  A.phase (C.proc p) = ProcPhase.ownsName x

/-- Whether process `p` is idle (startable) in configuration `C`. -/
def IsIdle {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val) (p : Fin n) : Prop :=
  A.phase (C.proc p) = ProcPhase.idle

/-- A configuration is quiescent if every process is idle. -/
def IsQuiescent {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val) : Prop :=
  forall p : Fin n, IsIdle A C p

/-- A configuration is quiet if every process is either idle (startable) or owns a name. -/
def IsQuiet {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val) : Prop :=
  forall p : Fin n, IsIdle A C p \/ Exists fun x => OwnsName A C p x

/-- Number of processes participating in configuration `C`. -/
def numParticipants {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val) : Nat :=
  ((List.finRange n).filter (fun p => participates A C p)).length

/-- Maximum number of participants across all configurations visited by execution `(C; sigma)`. -/
def maxParticipants {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) :
    Config n m State Val -> Schedule n Choice -> Nat
  | C, [] => numParticipants A C
  | C, st :: rest => Nat.max (numParticipants A C) (maxParticipants A (stepCfg A C st) rest)

/-- `maxParticipants` is at least the initial configuration's participant count. -/
theorem numParticipants_le_maxParticipants {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val) (sigma : Schedule n Choice) :
    numParticipants A C <= maxParticipants A C sigma := by
  cases sigma with
  | nil => exact Nat.le_refl _
  | cons _ _ => exact Nat.le_max_left _ _

/-- `maxParticipants` is bounded above by the size of any list containing every process
that ever participates during `(C; sigma)`. -/
theorem maxParticipants_le_of_bound {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (sigma : Schedule n Choice) (S : List (Fin n))
    (hC : forall p, participates A C p = true -> Membership.mem S p)
    (hS : IsSetOnly (fun p => Membership.mem S p) sigma) :
    maxParticipants A C sigma <= S.length := by
  induction sigma generalizing C with
  | nil =>
    simp only [maxParticipants, numParticipants]
    apply nodup_subset_length_le ((List.nodup_finRange n).filter _)
    intro p hp
    exact hC p (List.mem_filter.mp hp).2
  | cons st rest ih =>
    simp only [maxParticipants]
    apply Nat.max_le.mpr
    constructor
    . simp only [numParticipants]
      apply nodup_subset_length_le ((List.nodup_finRange n).filter _)
      intro p hp
      exact hC p (List.mem_filter.mp hp).2
    . apply ih (stepCfg A C st)
      . intro p hp
        by_cases heq : p = st.1
        . subst heq; exact hS st List.mem_cons_self
        . have hproc := stepCfg_proc_other A C st heq
          apply hC p
          simp only [participates, hproc] at hp
          exact hp
      . intro s hs
        exact hS s (List.mem_cons_of_mem st hs)

/-- `IsOneShot A` holds when processes halt once they own a name (no `relName()`). -/
def IsOneShot {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) : Prop :=
  forall p s x, A.phase s = ProcPhase.ownsName x -> A.action p s = StepAction.halt

/-- `IsLongLived A` holds when processes can invoke `relName()` after owning a name. -/
def IsLongLived {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) : Prop :=
  forall p s x, A.phase s = ProcPhase.ownsName x ->
    Exists fun next => A.action p s = StepAction.invokeRelName next

/-- No process ever enters `inRelName` in a reachable configuration of a one-shot algorithm. -/
theorem oneShot_no_inRelName {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (hos : IsOneShot A)
    {C : Config n m State Val} (hC : Reachable A C) (p : Fin n) :
    Not (A.phase (C.proc p) = ProcPhase.inRelName) := by
  have hstep : forall (D : Config n m State Val) (st : Step n Choice),
      (forall q, Not (A.phase (D.proc q) = ProcPhase.inRelName)) ->
      forall q, Not (A.phase ((stepCfg A D st).proc q) = ProcPhase.inRelName) := by
    intro D st hD q
    by_cases hne : Not (q = st.1)
    . rw [stepCfg_proc_other A D st hne]; exact hD q
    . have heq : q = st.1 := Classical.byContradiction (fun h => hne h)
      subst heq
      have hpre := hD st.1
      cases hph : A.phase (D.proc st.1) with
      | idle =>
        cases A.idle_action st.1 _ hph with
        | intro next hact =>
          dsimp only [stepCfg]
          rw [hact]
          simp only [updateFn_same]
          cases A.invokeGetName_phase st.1 _ next st.2 hact with
          | inl h1 => rw [h1]; intro h; cases h
          | inr h2 => cases h2 with | intro _ hx => rw [hx]; intro h; cases h
      | inGetName =>
        cases A.inGetName_action st.1 _ hph with
        | inl hr =>
          cases hr with
          | intro r hr1 =>
            cases hr1 with
            | intro next hact =>
              dsimp only [stepCfg]
              rw [hact]
              simp only [updateFn_same]
              cases A.inGetName_read_phase st.1 _ r next _ st.2 hph hact with
              | inl h1 => rw [h1]; intro h; cases h
              | inr h2 => cases h2 with | intro _ hx => rw [hx]; intro h; cases h
        | inr hw =>
          cases hw with
          | intro r hw1 =>
            cases hw1 with
            | intro v hw2 =>
              cases hw2 with
              | intro next hact =>
                dsimp only [stepCfg]
                rw [hact]
                simp only [updateFn_same]
                cases A.inGetName_write_phase st.1 _ r v next st.2 hph hact with
                | inl h1 => rw [h1]; intro h; cases h
                | inr h2 => cases h2 with | intro _ hx => rw [hx]; intro h; cases h
      | ownsName x =>
        have hact := hos st.1 _ x hph
        dsimp only [stepCfg]
        rw [hact, hph]
        intro h; cases h
      | inRelName => exact False.elim (hpre hph)
  have hexec : forall (s : Schedule n Choice) (D : Config n m State Val),
      (forall q, Not (A.phase (D.proc q) = ProcPhase.inRelName)) ->
      forall q, Not (A.phase ((exec A D s).proc q) = ProcPhase.inRelName) := by
    intro s
    induction s with
    | nil => intro D hD q; exact hD q
    | cons st rest ih => intro D hD q; exact ih (stepCfg A D st) (hstep D st hD) q
  cases hC with
  | intro sigma hsig =>
    subst hsig
    exact hexec sigma (initCfg A) (fun q => by
      simp only [initCfg, A.init_idle q]; intro h; cases h) p

/-- In a one-shot algorithm, owned names persist forever. -/
theorem oneShot_ownsName_persist {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (hos : IsOneShot A)
    (C : Config n m State Val) (sigma : Schedule n Choice) (p : Fin n) (x : Nat)
    (howns : OwnsName A C p x) :
    OwnsName A (exec A C sigma) p x := by
  induction sigma generalizing C with
  | nil => exact howns
  | cons st _ ih =>
    apply ih
    by_cases hne : Not (p = st.1)
    . unfold OwnsName
      rw [stepCfg_proc_other A C st hne]
      exact howns
    . have heq : p = st.1 := Classical.byContradiction (fun h => hne h)
      have hact := hos st.1 (C.proc st.1) x (by rw [<- heq]; exact howns)
      unfold OwnsName
      dsimp only [stepCfg]
      rw [hact]
      exact howns

/-- Predicating that `(C_start; sigma)` executes a single complete `getName()` call of process `p`
returning name `x`: `p` is idle in `C_start`, the first step is by `p`, `p` stays in `inGetName`
on all strict non-empty prefixes, and `p` owns `x` at the end of `sigma`. -/
def SingleGetNameExec {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C_start : Config n m State Val)
    (sigma : Schedule n Choice) (p : Fin n) (x : Nat) : Prop :=
  IsIdle A C_start p /\
  (Exists fun st => Exists fun rest => sigma = st :: rest /\ st.1 = p /\
    OwnsName A (exec A C_start sigma) p x /\
    (forall s1 s2, rest = s1 ++ s2 -> Not (s2 = []) ->
      A.phase ((exec A (stepCfg A C_start st) s1).proc p) = ProcPhase.inGetName))

/-- Core specification of `b`-bounded `f`-adaptive renaming (Section 2, Preliminaries).
1. Uniqueness: no two distinct processes own the same name in any reachable configuration.
2. Positivity: every owned name is at least `1`.
3. `b`-bounded `f`-adaptivity: whenever `p` completes a `getName()` call from a reachable
   configuration with at most `k <= b` participants during the call, the returned name lies
   in `{1, ..., f k}`. -/
structure IsRenamingSpec {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (b : Nat) (f : Nat -> Nat) : Prop where
  -- No two distinct processes simultaneously own the same name in any reachable configuration.
  unique_names : forall C p q x y, Reachable A C ->
    OwnsName A C p x -> OwnsName A C q y -> Not (p = q) -> Not (x = y)
  -- Every name owned in a reachable configuration is positive (`>= 1`).
  pos_names : forall C p x, Reachable A C -> OwnsName A C p x -> 1 <= x
  -- If `k <= b` processes participate during `p`'s `getName()`, the returned name is `<= f k`.
  adaptive_names : forall C_start sigma p x, Reachable A C_start ->
    SingleGetNameExec A C_start sigma p x ->
    maxParticipants A C_start sigma <= b ->
    x <= f (maxParticipants A C_start sigma)

/-- Non-deterministic solo-termination for `getName()` (Section 2, Preliminaries):
from any reachable configuration where `p` is `idle` or `inGetName`, there is a finite `p`-only
schedule completing `p`'s `getName()`. -/
def IsSoloTerminatingGetName {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) : Prop :=
  forall C p, Reachable A C ->
    (IsIdle A C p \/ A.phase (C.proc p) = ProcPhase.inGetName) ->
    Exists fun sigma => Exists fun x =>
      IsProcOnly p sigma /\ OwnsName A (exec A C sigma) p x

/-- Non-deterministic solo-termination for `relName()` (long-lived renaming):
from any reachable configuration where `p` owns a name or is `inRelName`, there is a finite
`p`-only schedule returning `p` to `idle`. -/
def IsSoloTerminatingRelName {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) : Prop :=
  forall C p, Reachable A C ->
    ((Exists fun x => OwnsName A C p x) \/ A.phase (C.proc p) = ProcPhase.inRelName) ->
    Exists fun sigma => IsProcOnly p sigma /\ IsIdle A (exec A C sigma) p

/-- Obstruction-free `getName()` for deterministic algorithms (`Choice = Unit`):
from any reachable configuration, `p` terminates within finitely many solo steps. -/
def IsObstructionFreeGetName {n m : Nat} {State Val : Type}
    (A : SharedMemAlg n m State Val Unit) : Prop :=
  forall C p, Reachable A C ->
    (IsIdle A C p \/ A.phase (C.proc p) = ProcPhase.inGetName) ->
    Exists fun k : Nat => Exists fun x : Nat =>
      OwnsName A (exec A C (List.replicate k (p, ()))) p x

/-- Uniform step-bounded wait-freedom for deterministic one-shot `getName()` (`Choice = Unit`):
every process takes at most `B` steps before owning a name in any schedule from `initCfg A`. -/
def IsStepBoundedWaitFree {n m : Nat} {State Val : Type}
    (A : SharedMemAlg n m State Val Unit) (B : Nat) : Prop :=
  forall (sigma : Schedule n Unit) (p : Fin n),
    let pSteps := (sigma.filter (fun st => decide (st.1 = p))).length
    B < pSteps -> Exists fun x => OwnsName A (exec A (initCfg A) sigma) p x

/-- Step-bounded wait-freedom implies obstruction-freedom for deterministic one-shot algorithms. -/
theorem stepBoundedWaitFree_imp_obsFree {n m : Nat} {State Val : Type}
    (A : SharedMemAlg n m State Val Unit) (B : Nat)
    (hwf : IsStepBoundedWaitFree A B) : IsObstructionFreeGetName A := by
  intro C p hC _
  cases hC with
  | intro pre hpre =>
    subst hpre
    refine Exists.intro (B + 1) ?_
    have hcount : (((pre ++ List.replicate (B + 1) (p, ())).filter
        (fun st => decide (st.1 = p))).length) > B := by
      rw [List.filter_append, List.length_append]
      have hrep : forall k : Nat, ((List.replicate k (p, ())).filter
          (fun st : Step n Unit => decide (st.1 = p))).length = k := by
        intro k
        induction k with
        | zero => rfl
        | succ m _ => simp [List.replicate_succ]
      rw [hrep (B + 1)]
      omega
    cases hwf (pre ++ List.replicate (B + 1) (p, ())) p hcount with
    | intro x hx =>
      rw [exec_append] at hx
      exact Exists.intro x hx

/-- Obstruction-freedom implies non-deterministic solo-termination for `getName()`. -/
theorem obsFree_imp_soloTerminating {n m : Nat} {State Val : Type}
    (A : SharedMemAlg n m State Val Unit)
    (hof : IsObstructionFreeGetName A) : IsSoloTerminatingGetName A := by
  intro C p hC hph
  cases hof C p hC hph with
  | intro k hk =>
    cases hk with
    | intro x hx =>
      refine Exists.intro (List.replicate k (p, ())) (Exists.intro x (And.intro ?_ hx))
      intro st hst
      have heq := List.eq_of_mem_replicate hst
      rw [heq]

/-- Monotonicity of participation in reachable one-shot configurations. -/
theorem oneShot_participates_reachable_step {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (hos : IsOneShot A)
    {C : Config n m State Val} (hC : Reachable A C) (st : Step n Choice) (p : Fin n)
    (hp : participates A C p = true) :
    participates A (stepCfg A C st) p = true := by
  by_cases hne : Not (p = st.1)
  . have hproc := stepCfg_proc_other A C st hne
    simp only [participates, hproc]
    exact hp
  . have heq : p = st.1 := Classical.byContradiction (fun h => hne h)
    subst heq
    cases hph : A.phase (C.proc st.1) with
    | idle =>
      simp only [participates, hph, ProcPhase.participates] at hp
      cases hp
    | inGetName =>
      cases A.inGetName_action st.1 (C.proc st.1) hph with
      | inl hr =>
        cases hr with
        | intro r hr1 =>
          cases hr1 with
          | intro next hact =>
            unfold participates; dsimp only [stepCfg]; rw [hact]; simp only [updateFn_same]
            cases A.inGetName_read_phase st.1 (C.proc st.1) r next (C.reg r) st.2 hph hact with
            | inl h1 => rw [h1]; rfl
            | inr h2 => cases h2 with | intro _ hx => rw [hx]; rfl
      | inr hw =>
        cases hw with
        | intro r hw1 =>
          cases hw1 with
          | intro v hw2 =>
            cases hw2 with
            | intro next hact =>
              unfold participates; dsimp only [stepCfg]; rw [hact]; simp only [updateFn_same]
              cases A.inGetName_write_phase st.1 (C.proc st.1) r v next st.2 hph hact with
              | inl h1 => rw [h1]; rfl
              | inr h2 => cases h2 with | intro _ hx => rw [hx]; rfl
    | ownsName x =>
      have hact := hos st.1 (C.proc st.1) x hph
      unfold participates; dsimp only [stepCfg]; rw [hact, hph]; rfl
    | inRelName =>
      exact False.elim (oneShot_no_inRelName A hos hC st.1 hph)

/-- Participation persists along any schedule from a reachable one-shot configuration. -/
theorem oneShot_participates_exec {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (hos : IsOneShot A)
    {C : Config n m State Val} (hC : Reachable A C) (sigma : Schedule n Choice) (p : Fin n)
    (hp : participates A C p = true) :
    participates A (exec A C sigma) p = true := by
  induction sigma generalizing C with
  | nil => exact hp
  | cons st _ ih =>
    apply ih (reachable_exec A hC [st])
    exact oneShot_participates_reachable_step A hos hC st p hp

/-- In a reachable one-shot configuration, `numParticipants` is non-decreasing along any
execution. -/
theorem oneShot_numParticipants_mono {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (hos : IsOneShot A)
    {C : Config n m State Val} (hC : Reachable A C) (sigma : Schedule n Choice) :
    numParticipants A C <= numParticipants A (exec A C sigma) := by
  unfold numParticipants
  apply nodup_subset_length_le ((List.nodup_finRange n).filter _)
  intro p hp
  have hp' := List.mem_filter.mp hp
  exact List.mem_filter.mpr (And.intro hp'.1 (oneShot_participates_exec A hos hC sigma p hp'.2))

/-- For one-shot algorithms, `maxParticipants` equals the final `numParticipants`. -/
theorem oneShot_maxParticipants_eq_end {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (hos : IsOneShot A)
    {C : Config n m State Val} (hC : Reachable A C) (sigma : Schedule n Choice) :
    maxParticipants A C sigma = numParticipants A (exec A C sigma) := by
  induction sigma generalizing C with
  | nil => rfl
  | cons st rest ih =>
    have hreach1 : Reachable A (stepCfg A C st) := reachable_exec A hC [st]
    rw [maxParticipants, ih hreach1]
    have hle : numParticipants A C <= numParticipants A (exec A (stepCfg A C st) rest) :=
      oneShot_numParticipants_mono A hos hC (st :: rest)
    exact Nat.max_eq_right hle

/-- Every owned name in a reachable execution of a one-shot `n`-bounded `f`-adaptive renaming
algorithm (with `f` non-decreasing) is at most `f (numParticipants A C)`. -/
theorem oneShot_adaptive_at_end {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (f : Nat -> Nat)
    (hos : IsOneShot A) (hspec : IsRenamingSpec A n f)
    (hmono : forall a b, a <= b -> f a <= f b)
    {C : Config n m State Val} (hC : Reachable A C) {p : Fin n} {x : Nat}
    (howns : OwnsName A C p x) :
    1 <= x /\ x <= f (numParticipants A C) := by
  refine And.intro (hspec.pos_names C p x hC howns) ?_
  cases hC with
  | intro sigma hsig =>
    subst hsig
    suffices hsplit : Exists fun pre => Exists fun mid => Exists fun post =>
        sigma = pre ++ mid ++ post /\
        SingleGetNameExec A (exec A (initCfg A) pre) mid p x by
      cases hsplit with
      | intro pre h1 =>
        cases h1 with
        | intro mid h2 =>
          cases h2 with
          | intro post h3 =>
            have hpre_reach : Reachable A (exec A (initCfg A) pre) := Exists.intro pre rfl
            have hmax_eq := oneShot_maxParticipants_eq_end A hos hpre_reach mid
            have hle_n : maxParticipants A (exec A (initCfg A) pre) mid <= n := by
              rw [hmax_eq]
              unfold numParticipants
              have hsub := length_filter_le
                (fun q => participates A (exec A (exec A (initCfg A) pre) mid) q)
                (List.finRange n)
              rw [List.length_finRange] at hsub
              exact hsub
            have hfx := hspec.adaptive_names (exec A (initCfg A) pre) mid p x hpre_reach h3.2 hle_n
            have hnum_le : numParticipants A (exec A (exec A (initCfg A) pre) mid) <=
                numParticipants A (exec A (initCfg A) sigma) := by
              rw [h3.1, exec_append, exec_append]
              exact oneShot_numParticipants_mono A hos (reachable_exec A hpre_reach mid) post
            rw [hmax_eq] at hfx
            exact Nat.le_trans hfx (hmono _ _ hnum_le)
    have hnot_init : Not (OwnsName A (initCfg A) p x) := by
      intro h
      have hi := A.init_idle p
      simp only [OwnsName, initCfg] at h
      rw [hi] at h; cases h
    have hfirst_owns : Exists fun pre2 => Exists fun post =>
        sigma = pre2 ++ post /\
        OwnsName A (exec A (initCfg A) pre2) p x /\
        (forall s1 s2, pre2 = s1 ++ s2 -> Not (s2 = []) ->
          Not (Exists fun y => OwnsName A (exec A (initCfg A) s1) p y)) := by
      have hgen : forall (C0 : Config n m State Val) (tau : Schedule n Choice),
          Not (Exists fun y => OwnsName A C0 p y) ->
          OwnsName A (exec A C0 tau) p x ->
          Exists fun pre2 => Exists fun post =>
            tau = pre2 ++ post /\
            OwnsName A (exec A C0 pre2) p x /\
            (forall s1 s2, pre2 = s1 ++ s2 -> Not (s2 = []) ->
              Not (Exists fun y => OwnsName A (exec A C0 s1) p y)) := by
        intro C0 tau
        induction tau generalizing C0 with
        | nil => intro hno ho; exact False.elim (hno (Exists.intro x ho))
        | cons st rest ih =>
          intro hno ho
          by_cases hstep_own : Exists fun y => OwnsName A (stepCfg A C0 st) p y
          . cases hstep_own with
            | intro y hy =>
              have hyx : y = x := by
                have hp := oneShot_ownsName_persist A hos (stepCfg A C0 st) rest p y hy
                simp only [OwnsName, exec_cons] at hp ho
                rw [hp] at ho
                injection ho
              subst hyx
              refine Exists.intro [st] (Exists.intro rest (And.intro rfl (And.intro hy ?_)))
              intro s1 s2 hsp hs2
              cases s1 with
              | nil => exact hno
              | cons _ s1r =>
                injection hsp with _ htl
                have hs2nil : s2 = [] := by
                  cases s1r with
                  | nil => exact htl.symm
                  | cons _ _ => cases htl
                exact False.elim (hs2 hs2nil)
          . cases ih (stepCfg A C0 st) hstep_own ho with
            | intro pre2 h1 =>
              cases h1 with
              | intro post h2 =>
                refine Exists.intro (st :: pre2) (Exists.intro post
                  (And.intro (by simp [h2.1]) (And.intro h2.2.1 ?_)))
                intro s1 s2 hsp hs2
                cases s1 with
                | nil => exact hno
                | cons a s1r =>
                  injection hsp with ha htl
                  subst ha
                  exact h2.2.2 s1r s2 htl hs2
      exact hgen (initCfg A) sigma (fun h => by
        cases h with
        | intro y hy =>
          have hi := A.init_idle p
          simp only [OwnsName, initCfg] at hy
          rw [hi] at hy; cases hy) howns
    cases hfirst_owns with
    | intro pre2 hfo1 =>
      cases hfo1 with
      | intro post hfo2 =>
        have hsig1 := hfo2.1
        have howns2 := hfo2.2.1
        have hno_early := hfo2.2.2
        have hnot_idle2 : Not (IsIdle A (exec A (initCfg A) pre2) p) := by
          intro hi
          simp only [IsIdle, OwnsName] at hi howns2
          rw [hi] at howns2; cases howns2
        have hfind : forall (C0 : Config n m State Val) (tau : Schedule n Choice),
            Reachable A C0 -> IsIdle A C0 p -> Not (IsIdle A (exec A C0 tau) p) ->
            Exists fun pre => Exists fun st => Exists fun rest =>
              tau = pre ++ st :: rest /\ IsIdle A (exec A C0 pre) p /\ st.1 = p /\
              Not (IsIdle A (stepCfg A (exec A C0 pre) st) p) := by
          intro C0 tau
          induction tau generalizing C0 with
          | nil => intro _ hi hni; exact False.elim (hni hi)
          | cons st rest ih =>
            intro hC0 hi hni
            by_cases hst_idle : IsIdle A (stepCfg A C0 st) p
            . cases ih (stepCfg A C0 st) (reachable_exec A hC0 [st]) hst_idle hni with
              | intro pre h1 =>
                cases h1 with
                | intro st' h2 =>
                  cases h2 with
                  | intro rest' h3 =>
                    exact Exists.intro (st :: pre) (Exists.intro st' (Exists.intro rest'
                      (And.intro (by simp [h3.1]) h3.2)))
            . have hstp : st.1 = p := by
                by_cases hne : Not (p = st.1)
                . exfalso; apply hst_idle; unfold IsIdle
                  rw [stepCfg_proc_other A C0 st hne]; exact hi
                . exact (Classical.byContradiction (fun h => hne h)).symm
              exact Exists.intro [] (Exists.intro st (Exists.intro rest
                (And.intro rfl (And.intro hi (And.intro hstp hst_idle)))))
        cases hfind (initCfg A) pre2 (reachable_init A) (A.init_idle p) hnot_idle2 with
        | intro pre hfp1 =>
          cases hfp1 with
          | intro st hfp2 =>
            cases hfp2 with
            | intro mid_rest hfp3 =>
              have hpre2 := hfp3.1
              have hpre_idle := hfp3.2.1
              have hst_p := hfp3.2.2.1
              have hst_ni := hfp3.2.2.2
              refine Exists.intro pre (Exists.intro (st :: mid_rest) (Exists.intro post
                (And.intro (by rw [hsig1, hpre2]) (And.intro hpre_idle
                  (Exists.intro st (Exists.intro mid_rest
                    (And.intro rfl (And.intro hst_p (And.intro ?_ ?_)))))))))
              . rw [<- exec_append, <- hpre2]; exact howns2
              . intro s1 s2 hmid hs2
                have hC1_reach : Reachable A
                    (exec A (stepCfg A (exec A (initCfg A) pre) st) s1) := by
                  rw [<- exec_cons, <- exec_append]
                  exact Exists.intro (pre ++ st :: s1) rfl
                have hpart_st : participates A (stepCfg A (exec A (initCfg A) pre) st) p = true := by
                  unfold participates
                  cases hph : A.phase ((stepCfg A (exec A (initCfg A) pre) st).proc p) with
                  | idle => exact False.elim (hst_ni hph)
                  | inGetName => rfl
                  | ownsName _ => rfl
                  | inRelName => rfl
                have hpart_s1 := oneShot_participates_exec A hos
                  (reachable_exec A (Exists.intro pre rfl) [st]) s1 p hpart_st
                simp only [exec_cons, exec_nil] at hpart_s1
                have hno_rel := oneShot_no_inRelName A hos hC1_reach p
                have hno_own : Not (Exists fun y =>
                    OwnsName A (exec A (stepCfg A (exec A (initCfg A) pre) st) s1) p y) := by
                  have hsplit2 : pre2 = (pre ++ st :: s1) ++ s2 := by
                    rw [hpre2, hmid]; simp [List.append_assoc]
                  have hne_own := hno_early (pre ++ st :: s1) s2 hsplit2 hs2
                  rw [exec_append, exec_cons] at hne_own
                  exact hne_own
                cases hph : A.phase ((exec A (stepCfg A (exec A (initCfg A) pre) st) s1).proc p) with
                | idle =>
                  simp only [participates, hph, ProcPhase.participates] at hpart_s1
                  cases hpart_s1
                | inGetName => rfl
                | ownsName y => exact False.elim (hno_own (Exists.intro y hph))
                | inRelName => exact False.elim (hno_rel hph)

/-! ## Section 4: Covering, Indistinguishability, Block-Write, and Stopping Lemmas -/

/-- Two configurations `C1` and `C2` are indistinguishable to process set `P` if every process
in `P` has the same local state and every shared register holds the same value. -/
def IndistTo {n m : Nat} {State Val : Type}
    (P : Fin n -> Prop) (C1 C2 : Config n m State Val) : Prop :=
  (forall p, P p -> C1.proc p = C2.proc p) /\ (forall r, C1.reg r = C2.reg r)

/-- Reflexivity of `IndistTo`. -/
theorem indistTo_refl {n m : Nat} {State Val : Type}
    (P : Fin n -> Prop) (C : Config n m State Val) : IndistTo P C C :=
  And.intro (fun _ _ => rfl) (fun _ => rfl)

/-- Symmetry of `IndistTo`. -/
theorem indistTo_symm {n m : Nat} {State Val : Type} {P : Fin n -> Prop}
    {C1 C2 : Config n m State Val} (h : IndistTo P C1 C2) : IndistTo P C2 C1 :=
  And.intro (fun p hp => (h.1 p hp).symm) (fun r => (h.2 r).symm)

/-- Transitivity of `IndistTo`. -/
theorem indistTo_trans {n m : Nat} {State Val : Type} {P : Fin n -> Prop}
    {C1 C2 C3 : Config n m State Val} (h12 : IndistTo P C1 C2) (h23 : IndistTo P C2 C3) :
    IndistTo P C1 C3 :=
  And.intro (fun p hp => (h12.1 p hp).trans (h23.1 p hp)) (fun r => (h12.2 r).trans (h23.2 r))

/-- Antitonicity of `IndistTo` in the process set `P`. -/
theorem indistTo_mono {n m : Nat} {State Val : Type} {P Q : Fin n -> Prop}
    {C1 C2 : Config n m State Val} (h : IndistTo Q C1 C2) (hPQ : forall p, P p -> Q p) :
    IndistTo P C1 C2 :=
  And.intro (fun p hp => h.1 p (hPQ p hp)) h.2

/-- Indistinguishability to `P` is preserved by any `P`-only step (Preliminaries). -/
theorem indist_step_of_mem {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {P : Fin n -> Prop}
    {C1 C2 : Config n m State Val} (h : IndistTo P C1 C2)
    (st : Step n Choice) (hst : P st.1) :
    IndistTo P (stepCfg A C1 st) (stepCfg A C2 st) := by
  have hproc_st : C1.proc st.1 = C2.proc st.1 := h.1 st.1 hst
  have hreg_eq : C1.reg = C2.reg := funext h.2
  dsimp only [stepCfg]
  rw [hproc_st, hreg_eq]
  cases A.action st.1 (C2.proc st.1) with
  | invokeGetName next =>
    refine And.intro (fun q hq => ?_) (fun _ => rfl)
    by_cases heq : q = st.1
    . subst heq; simp
    . simp [heq, h.1 q hq]
  | invokeRelName next =>
    refine And.intro (fun q hq => ?_) (fun _ => rfl)
    by_cases heq : q = st.1
    . subst heq; simp
    . simp [heq, h.1 q hq]
  | readReg r next =>
    refine And.intro (fun q hq => ?_) (fun _ => rfl)
    by_cases heq : q = st.1
    . subst heq; simp
    . simp [heq, h.1 q hq]
  | writeReg r v next =>
    refine And.intro (fun q hq => ?_) (fun _ => rfl)
    by_cases heq : q = st.1
    . subst heq; simp
    . simp [heq, h.1 q hq]
  | halt =>
    exact And.intro h.1 h.2

/-- Indistinguishability to `P` is preserved by any `P`-only schedule (Preliminaries). -/
theorem indist_exec_of_setOnly {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {P : Fin n -> Prop}
    {C1 C2 : Config n m State Val} (h : IndistTo P C1 C2)
    {sigma : Schedule n Choice} (hP : IsSetOnly P sigma) :
    IndistTo P (exec A C1 sigma) (exec A C2 sigma) := by
  induction sigma generalizing C1 C2 with
  | nil => exact h
  | cons st _ ih =>
    apply ih (indist_step_of_mem A h st (hP st List.mem_cons_self))
    intro s hs
    exact hP s (List.mem_cons_of_mem st hs)

/-- Whether a step `st` from `C` writes to register `r`. -/
def StepWritesReg {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (st : Step n Choice) (r : Fin m) : Prop :=
  Exists fun v => Exists fun next => A.action st.1 (C.proc st.1) = StepAction.writeReg r v next

/-- Process `p` covers register `r` in configuration `C` if `p` writes to `r` in its next step. -/
def Covers {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (p : Fin n) (r : Fin m) : Prop :=
  Exists fun v => Exists fun next => A.action p (C.proc p) = StepAction.writeReg r v next

/-- A process covers at most one register in any configuration. -/
theorem covers_unique_reg {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    {p : Fin n} {r1 r2 : Fin m} (h1 : Covers A C p r1) (h2 : Covers A C p r2) : r1 = r2 := by
  cases h1 with
  | intro _ h1' =>
    cases h1' with
    | intro _ ha1 =>
      cases h2 with
      | intro _ h2' =>
        cases h2' with
        | intro _ ha2 =>
          rw [ha1] at ha2
          injection ha2

/-- Process set `P` covers register set `R` in configuration `C`. -/
def CoversSet {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (P : List (Fin n)) (R : List (Fin m)) : Prop :=
  forall r, Membership.mem R r -> Exists fun p => Membership.mem P p /\ Covers A C p r

/-- Process set `P` exactly covers register set `R` in configuration `C`. -/
def ExactCover {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (P : List (Fin n)) (R : List (Fin m)) : Prop :=
  P.Nodup /\ R.Nodup /\ P.length = R.length /\ CoversSet A C P R

/-- If `R` is a `Nodup` list of covered registers, then `R.length <= m`. -/
theorem coversSet_card_le_m {n m : Nat} {State Val Choice : Type}
    {A : SharedMemAlg n m State Val Choice} {C : Config n m State Val}
    {P : List (Fin n)} {R : List (Fin m)} (_hcov : CoversSet A C P R) (hR : R.Nodup) :
    R.length <= m :=
  nodup_fin_length_le hR

/-- Mapping an injective function over a `Nodup` list preserves `Nodup`. -/
theorem nodup_map_of_inj {alpha beta : Type} {xs : List alpha} (f : alpha -> beta)
    (hnd : xs.Nodup) (hinj : forall a b, f a = f b -> a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have hc := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr (And.intro ?_ (ih hc.2))
    intro hmem
    cases List.mem_map.mp hmem with
    | intro b hb =>
      have hab := hinj b a hb.2
      subst hab
      exact hc.1 hb.1

/-- Mapping `Subtype.val` over `attachWith` recovers the original list. -/
theorem map_val_attachWith_eq {alpha : Type} {p : alpha -> Prop} (ys : List alpha)
    (hp : forall x, Membership.mem ys x -> p x) :
    (ys.attachWith p hp).map Subtype.val = ys := by
  induction ys with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.attachWith]
    exact congrArg (List.cons a) (ih _)

/-- `List.attach` preserves `Nodup`. -/
theorem nodup_attach_of_nodup {alpha : Type} {xs : List alpha} (hnd : xs.Nodup) :
    xs.attach.Nodup := by
  have hgen : forall {p : alpha -> Prop} (ys : List alpha)
      (hp : forall x, Membership.mem ys x -> p x),
      ys.Nodup -> (ys.attachWith p hp).Nodup := by
    intro p ys
    induction ys with
    | nil => intro _ _; exact List.nodup_nil
    | cons a rest ih =>
      intro hp hnd'
      have hc := List.nodup_cons.mp hnd'
      refine List.nodup_cons.mpr (And.intro ?_ (ih _ hc.2))
      intro hmem
      have hmem_map : Membership.mem ((rest.attachWith p _).map Subtype.val) a :=
        List.mem_map.mpr (Exists.intro (Subtype.mk a (hp a List.mem_cons_self)) (And.intro hmem rfl))
      rw [map_val_attachWith_eq] at hmem_map
      exact hc.1 hmem_map
  exact hgen xs (fun _ h => h) hnd

/-- In an exact cover `(P, R)`, every `p` in `P` covers a unique `r` in `R`, and distinct
processes in `P` cover distinct registers. -/
theorem exactCover_each_covers {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    {P : List (Fin n)} {R : List (Fin m)} (hex : ExactCover A C P R) :
    (forall p, Membership.mem P p -> Exists fun r => Membership.mem R r /\ Covers A C p r) /\
    (forall p q r, Membership.mem P p -> Membership.mem P q ->
      Covers A C p r -> Covers A C q r -> p = q) := by
  have hP := hex.1
  have hR := hex.2.1
  have hlen := hex.2.2.1
  have hcov := hex.2.2.2
  let w : { r : Fin m // Membership.mem R r } -> Fin n :=
    fun r => Classical.choose (hcov r.1 r.2)
  have hw_mem : forall r : { r : Fin m // Membership.mem R r }, Membership.mem P (w r) :=
    fun r => (Classical.choose_spec (hcov r.1 r.2)).1
  have hw_cov : forall r : { r : Fin m // Membership.mem R r }, Covers A C (w r) r.1 :=
    fun r => (Classical.choose_spec (hcov r.1 r.2)).2
  let img := R.attach.map w
  have himg_nd : img.Nodup := by
    apply nodup_map_of_inj w (nodup_attach_of_nodup hR)
    intro a b hab
    have h1 := hw_cov a
    have h2 := hw_cov b
    rw [hab] at h1
    exact Subtype.ext (covers_unique_reg A C h1 h2)
  have himg_sub : forall p, Membership.mem img p -> Membership.mem P p := by
    intro p hp
    cases List.mem_map.mp hp with
    | intro r hr => rw [<- hr.2]; exact hw_mem r
  have himg_len : img.length = P.length := by
    simp only [img, List.length_map, List.length_attach, hlen]
  have hP_in_img : forall p, Membership.mem P p -> Membership.mem img p :=
    nodup_subset_eq_of_length_eq himg_nd hP himg_sub himg_len
  refine And.intro ?_ ?_
  . intro p hp
    cases List.mem_map.mp (hP_in_img p hp) with
    | intro r hr =>
      refine Exists.intro r.1 (And.intro r.2 ?_)
      rw [<- hr.2]
      exact hw_cov r
  . intro p q r hp hq hpr hqr
    cases List.mem_map.mp (hP_in_img p hp) with
    | intro rp hrp =>
      cases List.mem_map.mp (hP_in_img q hq) with
      | intro rq hrq =>
        have hcov_p : Covers A C p rp.1 := by rw [<- hrp.2]; exact hw_cov rp
        have hcov_q : Covers A C q rq.1 := by rw [<- hrq.2]; exact hw_cov rq
        have hr1 : rp.1 = r := covers_unique_reg A C hcov_p hpr
        have hr2 : rq.1 = r := covers_unique_reg A C hcov_q hqr
        have hrpq : rp = rq := Subtype.ext (hr1.trans hr2.symm)
        rw [<- hrp.2, <- hrq.2, hrpq]

/-- Predicate that a schedule `sigma` performs writes only to registers in `L` starting from `C`. -/
def WritesOnlyIn {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (L : List (Fin m)) :
    Config n m State Val -> Schedule n Choice -> Prop
  | _, [] => True
  | C, st :: rest =>
    (forall r, StepWritesReg A C st r -> Membership.mem L r) /\
    WritesOnlyIn A L (stepCfg A C st) rest

/-- Concatenation preserves `WritesOnlyIn`. -/
theorem writesOnlyIn_append {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {L : List (Fin m)}
    {C : Config n m State Val} {s1 s2 : Schedule n Choice}
    (h1 : WritesOnlyIn A L C s1) (h2 : WritesOnlyIn A L (exec A C s1) s2) :
    WritesOnlyIn A L C (s1 ++ s2) := by
  induction s1 generalizing C with
  | nil => exact h2
  | cons _ _ ih => exact And.intro h1.1 (ih h1.2 h2)

/-- If `sigma` writes only to registers in `L`, every register outside `L` retains its value. -/
theorem exec_reg_outside_writesOnlyIn {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {L : List (Fin m)}
    {C : Config n m State Val} {sigma : Schedule n Choice}
    (hw : WritesOnlyIn A L C sigma) {r : Fin m} (hr : Not (Membership.mem L r)) :
    (exec A C sigma).reg r = C.reg r := by
  induction sigma generalizing C with
  | nil => rfl
  | cons st _ ih =>
    rw [exec_cons, ih hw.2]
    simp only [stepCfg]
    cases hact : A.action st.1 (C.proc st.1) with
    | invokeGetName _ => rfl
    | invokeRelName _ => rfl
    | readReg _ _ => rfl
    | writeReg r' v next =>
      have hr' : Membership.mem L r' := hw.1 r' (Exists.intro v (Exists.intro next hact))
      have hne : Not (r = r') := fun heq => by subst heq; exact hr hr'
      exact updateFn_other C.reg v hne
    | halt => rfl

/-- Silent-prefix erasure: if `sigma` is `Q`-only and performs no writes (`WritesOnlyIn A []`),
then `exec A C sigma` is indistinguishable from `C` to all processes outside `Q`. -/
theorem noWrite_indist {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) {Q : Fin n -> Prop}
    {C : Config n m State Val} {sigma : Schedule n Choice}
    (hQ : IsSetOnly Q sigma) (hnw : WritesOnlyIn A [] C sigma) :
    IndistTo (fun p => Not (Q p)) (exec A C sigma) C := by
  refine And.intro (fun p hp => ?_) (fun r => ?_)
  . exact exec_proc_unaffected A C (fun st hst heq => by subst heq; exact hp (hQ st hst))
  . exact exec_reg_outside_writesOnlyIn A hnw (fun h => by cases h)

/-- Block-write schedule by process list `P` using choice `tau0`. -/
def blockWriteSched {n : Nat} {Choice : Type} (P : List (Fin n)) (tau0 : Choice) :
    Schedule n Choice :=
  P.map (fun p => (p, tau0))

/-- `blockWriteSched P tau0` is `P`-only. -/
theorem blockWriteSched_setOnly {n : Nat} {Choice : Type} (P : List (Fin n)) (tau0 : Choice) :
    IsSetOnly (fun p => Membership.mem P p) (blockWriteSched P tau0) := by
  intro st hst
  cases List.mem_map.mp hst with
  | intro p hp => rw [<- hp.2]; exact hp.1

/-- Block-write obliteration lemma (Preliminaries): if `P` exactly covers `L` in `C1`, and `C2`
agrees with `C1` on all processes in `P` and on all registers outside `L`, then after executing
`blockWriteSched P tau0` from both `C1` and `C2`, the resulting configurations agree on ALL
registers and on ALL processes where `C1` and `C2` agreed. -/
theorem blockWrite_obliterate {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    {C1 C2 : Config n m State Val} {P : List (Fin n)} {L : List (Fin m)}
    (tau0 : Choice)
    (hex : ExactCover A C1 P L)
    (hP_eq : forall p, Membership.mem P p -> C1.proc p = C2.proc p)
    (hreg_out : forall r, Not (Membership.mem L r) -> C1.reg r = C2.reg r) :
    IndistTo (fun q => C1.proc q = C2.proc q)
      (exec A C1 (blockWriteSched P tau0))
      (exec A C2 (blockWriteSched P tau0)) := by
  have hcov_all := (exactCover_each_covers A C1 hex).1
  have hcov_inj := (exactCover_each_covers A C1 hex).2
  have hgen : forall (S : List (Fin n)) (D1 D2 : Config n m State Val),
      S.Nodup ->
      (forall p, Membership.mem S p -> Exists fun r => Covers A D1 p r) ->
      (forall p, Membership.mem S p -> D1.proc p = D2.proc p) ->
      (forall p q r, Membership.mem S p -> Membership.mem S q ->
        Covers A D1 p r -> Covers A D1 q r -> p = q) ->
      (forall q, D1.proc q = D2.proc q ->
        (exec A D1 (blockWriteSched S tau0)).proc q =
        (exec A D2 (blockWriteSched S tau0)).proc q) /\
      (forall r, (D1.reg r = D2.reg r \/ Exists fun p => Membership.mem S p /\ Covers A D1 p r) ->
        (exec A D1 (blockWriteSched S tau0)).reg r =
        (exec A D2 (blockWriteSched S tau0)).reg r) := by
    intro S
    induction S with
    | nil =>
      intro D1 D2 _ _ _ _
      refine And.intro (fun q hq => hq) (fun r hr => ?_)
      cases hr with
      | inl heq => exact heq
      | inr h => cases h with | intro _ hp => cases hp.1
    | cons a rest ih =>
      intro D1 D2 hnd hcov hpeq hinj
      have hc := List.nodup_cons.mp hnd
      cases hcov a List.mem_cons_self with
      | intro ra hra_cov =>
        cases hra_cov with
        | intro va hva =>
          cases hva with
          | intro nexta ha_act =>
            have ha_eq : D1.proc a = D2.proc a := hpeq a List.mem_cons_self
            have hstep1 : stepCfg A D1 (a, tau0) =
                Config.mk (updateFn D1.proc a (nexta tau0)) (updateFn D1.reg ra va) := by
              simp [stepCfg, ha_act]
            have hstep2 : stepCfg A D2 (a, tau0) =
                Config.mk (updateFn D2.proc a (nexta tau0)) (updateFn D2.reg ra va) := by
              simp [stepCfg, <- ha_eq, ha_act]
            have hrest_proc1 : forall p, Membership.mem rest p ->
                (stepCfg A D1 (a, tau0)).proc p = D1.proc p := by
              intro p hp
              have hne : Not (p = a) := fun h => by subst h; exact hc.1 hp
              rw [hstep1]; exact updateFn_other D1.proc _ hne
            have hrest_proc2 : forall p, Membership.mem rest p ->
                (stepCfg A D2 (a, tau0)).proc p = D2.proc p := by
              intro p hp
              have hne : Not (p = a) := fun h => by subst h; exact hc.1 hp
              rw [hstep2]; exact updateFn_other D2.proc _ hne
            have hrec := ih (stepCfg A D1 (a, tau0)) (stepCfg A D2 (a, tau0)) hc.2
              (fun p hp => by
                cases hcov p (List.mem_cons_of_mem a hp) with
                | intro r hr =>
                  refine Exists.intro r ?_
                  unfold Covers at hr |-
                  rw [hrest_proc1 p hp]; exact hr)
              (fun p hp => by
                rw [hrest_proc1 p hp, hrest_proc2 p hp]
                exact hpeq p (List.mem_cons_of_mem a hp))
              (fun p q r hp hq hpr hqr => by
                unfold Covers at hpr hqr
                rw [hrest_proc1 p hp] at hpr
                rw [hrest_proc1 q hq] at hqr
                exact hinj p q r (List.mem_cons_of_mem a hp) (List.mem_cons_of_mem a hq) hpr hqr)
            simp only [blockWriteSched, List.map_cons, exec_cons]
            refine And.intro (fun q hq => ?_) (fun r hr => ?_)
            . apply hrec.1 q
              by_cases hqa : q = a
              . subst hqa; rw [hstep1, hstep2]; simp
              . simp [hstep1, hstep2, hqa, hq]
            . apply hrec.2 r
              by_cases hra : r = ra
              . subst hra; left; rw [hstep1, hstep2]; simp
              . cases hr with
                | inl heq =>
                  left
                  simp [hstep1, hstep2, hra, heq]
                | inr h =>
                  cases h with
                  | intro p hp =>
                    cases hp.1 with
                    | head =>
                      have hr_eq := covers_unique_reg A D1 hp.2
                        (Exists.intro va (Exists.intro nexta ha_act))
                      exact False.elim (hra hr_eq)
                    | tail _ hpre =>
                      right
                      refine Exists.intro p (And.intro hpre ?_)
                      unfold Covers; rw [hrest_proc1 p hpre]; exact hp.2
  have hres := hgen P C1 C2 hex.1
    (fun p hp => by
      cases hcov_all p hp with
      | intro r hr => exact Exists.intro r hr.2)
    hP_eq hcov_inj
  refine And.intro hres.1 (fun r => hres.2 r ?_)
  by_cases hrL : Membership.mem L r
  . right; exact hex.2.2.2 r hrL
  . left; exact hreg_out r hrL

/-- Universal solo-stopping lemma (used in both Section 3 and Section 4 lower bounds):
given a `p`-only schedule `sigma` from `C` completing `p`'s `getName()` (where `p` starts `idle`
or `inGetName`) and a register set `L`, there exists a prefix `gamma` of `sigma` such that:
- `gamma` is `p`-only and writes only to registers in `L`, and
- either (1) `p` owns a name `y` in `exec A C gamma` (without having entered `relName`), OR
- (2) in `exec A C gamma`, `p` is in `inGetName` and covers some register `r` not in `L`. -/
theorem soloStopBeforeNewWrite {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (p : Fin n) (L : List (Fin m)) (sigma : Schedule n Choice) (x : Nat)
    (hstart : IsIdle A C p \/ A.phase (C.proc p) = ProcPhase.inGetName)
    (honly : IsProcOnly p sigma)
    (howns : OwnsName A (exec A C sigma) p x) :
    Exists fun gamma =>
      IsProcOnly p gamma /\
      WritesOnlyIn A L C gamma /\
      ((Exists fun y => OwnsName A (exec A C gamma) p y) \/
       (A.phase ((exec A C gamma).proc p) = ProcPhase.inGetName /\
        Exists fun r => Not (Membership.mem L r) /\ Covers A (exec A C gamma) p r)) := by
  induction sigma generalizing C with
  | nil =>
    exfalso
    cases hstart with
    | inl hi => simp only [IsIdle, OwnsName, exec_nil] at hi howns; rw [hi] at howns; cases howns
    | inr hin => simp only [OwnsName, exec_nil] at howns; rw [hin] at howns; cases howns
  | cons st rest ih =>
    have hstp : st.1 = p := honly st List.mem_cons_self
    have hrest_only : IsProcOnly p rest := fun s hs => honly s (List.mem_cons_of_mem st hs)
    by_cases hw_out : Exists fun r => Not (Membership.mem L r) /\ StepWritesReg A C st r
    . cases hw_out with
      | intro r hr =>
        cases hr.2 with
        | intro v hv =>
          cases hv with
          | intro next hact =>
            rw [hstp] at hact
            have hin : A.phase (C.proc p) = ProcPhase.inGetName := by
              cases hstart with
              | inl hi =>
                cases A.idle_action p (C.proc p) hi with
                | intro _ ha0 => rw [ha0] at hact; cases hact
              | inr hin => exact hin
            exact Exists.intro [] (And.intro (isSetOnly_nil _) (And.intro trivial
              (Or.inr (And.intro hin (Exists.intro r (And.intro hr.1
                (Exists.intro v (Exists.intro next hact))))))))
    . have hst_in : forall r, StepWritesReg A C st r -> Membership.mem L r := by
        intro r hwr
        exact Classical.byContradiction (fun hnot => hw_out (Exists.intro r (And.intro hnot hwr)))
      have hnext_ph : A.phase ((stepCfg A C st).proc p) = ProcPhase.inGetName \/
          Exists fun y => OwnsName A (stepCfg A C st) p y := by
        cases hstart with
        | inl hi =>
          cases A.idle_action p (C.proc p) hi with
          | intro next hact =>
            simp only [OwnsName, stepCfg, hstp, hact, updateFn_same]
            exact A.invokeGetName_phase p (C.proc p) next st.2 hact
        | inr hin =>
          cases A.inGetName_action p (C.proc p) hin with
          | inl hr =>
            cases hr with
            | intro r hr1 =>
              cases hr1 with
              | intro next hact =>
                simp only [OwnsName, stepCfg, hstp, hact, updateFn_same]
                exact A.inGetName_read_phase p (C.proc p) r next (C.reg r) st.2 hin hact
          | inr hw =>
            cases hw with
            | intro r hw1 =>
              cases hw1 with
              | intro v hw2 =>
                cases hw2 with
                | intro next hact =>
                  simp only [OwnsName, stepCfg, hstp, hact, updateFn_same]
                  exact A.inGetName_write_phase p (C.proc p) r v next st.2 hin hact
      cases hnext_ph with
      | inl hin' =>
        cases ih (stepCfg A C st) (Or.inr hin') hrest_only howns with
        | intro gamma hgam =>
          refine Exists.intro (st :: gamma)
            (And.intro ?_ (And.intro (And.intro hst_in hgam.2.1) hgam.2.2))
          intro s hs
          cases hs with
          | head => exact hstp
          | tail _ hs' => exact hgam.1 s hs'
      | inr hy =>
        refine Exists.intro [st] (And.intro ?_ (And.intro (And.intro hst_in trivial) (Or.inl hy)))
        intro s hs
        cases hs with
        | head => exact hstp
        | tail _ hs' => cases hs'

/-- Existence of a single-call `getName()` completion schedule for a `p`-only solo-terminating run
starting from `idle`: extracts the minimal prefix ending at `ownsName y`. -/
theorem soloCompleteGetName_single {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (C : Config n m State Val)
    (p : Fin n) (sigma : Schedule n Choice) (x : Nat)
    (hidle : IsIdle A C p) (honly : IsProcOnly p sigma)
    (howns : OwnsName A (exec A C sigma) p x) :
    Exists fun gamma => Exists fun y =>
      IsProcOnly p gamma /\ SingleGetNameExec A C gamma p y := by
  cases sigma with
  | nil =>
    simp only [IsIdle, OwnsName, exec_nil] at hidle howns
    rw [hidle] at howns; cases howns
  | cons st rest =>
    have hstp : st.1 = p := honly st List.mem_cons_self
    have hrest_only : IsProcOnly p rest := fun s hs => honly s (List.mem_cons_of_mem st hs)
    cases A.idle_action p (C.proc p) hidle with
    | intro next0 hact0 =>
      have hstep_ph : A.phase ((stepCfg A C st).proc p) = ProcPhase.inGetName \/
          Exists fun y => OwnsName A (stepCfg A C st) p y := by
        simp only [OwnsName, stepCfg, hstp, hact0, updateFn_same]
        exact A.invokeGetName_phase p (C.proc p) next0 st.2 hact0
      cases hstep_ph with
      | inl hin =>
        suffices hmin : forall (D : Config n m State Val) (tau : Schedule n Choice),
            A.phase (D.proc p) = ProcPhase.inGetName ->
            IsProcOnly p tau ->
            OwnsName A (exec A D tau) p x ->
            Exists fun pre => Exists fun y =>
              IsProcOnly p pre /\
              OwnsName A (exec A D pre) p y /\
              (forall s1 s2, pre = s1 ++ s2 -> Not (s2 = []) ->
                A.phase ((exec A D s1).proc p) = ProcPhase.inGetName) by
          cases hmin (stepCfg A C st) rest hin hrest_only howns with
          | intro pre hpre1 =>
            cases hpre1 with
            | intro y hy =>
              refine Exists.intro (st :: pre) (Exists.intro y (And.intro ?_
                (And.intro hidle (Exists.intro st (Exists.intro pre
                  (And.intro rfl (And.intro hstp hy.2)))))))
              intro s hs
              cases hs with
              | head => exact hstp
              | tail _ hs' => exact hy.1 s hs'
        intro D tau
        induction tau generalizing D with
        | nil =>
          intro hinD _ hownsD
          simp only [OwnsName, exec_nil] at hownsD
          rw [hinD] at hownsD; cases hownsD
        | cons s1 rs1 ihr =>
          intro hinD hoD hownsD
          have hs1p : s1.1 = p := hoD s1 List.mem_cons_self
          have hrs1o : IsProcOnly p rs1 := fun s hs => hoD s (List.mem_cons_of_mem s1 hs)
          have hph1 : A.phase ((stepCfg A D s1).proc p) = ProcPhase.inGetName \/
              Exists fun y => OwnsName A (stepCfg A D s1) p y := by
            cases A.inGetName_action p (D.proc p) hinD with
            | inl hr =>
              cases hr with
              | intro r hr1 =>
                cases hr1 with
                | intro next ha =>
                  simp only [OwnsName, stepCfg, hs1p, ha, updateFn_same]
                  exact A.inGetName_read_phase p (D.proc p) r next (D.reg r) s1.2 hinD ha
            | inr hw =>
              cases hw with
              | intro r hw1 =>
                cases hw1 with
                | intro v hw2 =>
                  cases hw2 with
                  | intro next ha =>
                    simp only [OwnsName, stepCfg, hs1p, ha, updateFn_same]
                    exact A.inGetName_write_phase p (D.proc p) r v next s1.2 hinD ha
          cases hph1 with
          | inl hin1 =>
            cases ihr (stepCfg A D s1) hin1 hrs1o hownsD with
            | intro pre hpre1 =>
              cases hpre1 with
              | intro y hy =>
                refine Exists.intro (s1 :: pre) (Exists.intro y
                  (And.intro ?_ (And.intro hy.2.1 ?_)))
                . intro s hs
                  cases hs with
                  | head => exact hs1p
                  | tail _ hs' => exact hy.1 s hs'
                . intro a b hab hb
                  cases a with
                  | nil => exact hinD
                  | cons a0 as0 =>
                    injection hab with ha0 htail
                    subst ha0
                    exact hy.2.2 as0 b htail hb
          | inr hy =>
            cases hy with
            | intro y hy1 =>
              refine Exists.intro [s1] (Exists.intro y (And.intro ?_ (And.intro hy1 ?_)))
              . intro s hs
                cases hs with
                | head => exact hs1p
                | tail _ hs' => cases hs'
              . intro a b hab hb
                cases a with
                | nil => exact hinD
                | cons _ as0 =>
                  injection hab with _ htail
                  have hbnil : b = [] := by
                    cases as0 with
                    | nil => exact htail.symm
                    | cons _ _ => cases htail
                  exact False.elim (hb hbnil)
      | inr hy =>
        cases hy with
        | intro y hy1 =>
          refine Exists.intro [st] (Exists.intro y (And.intro ?_
            (And.intro hidle (Exists.intro st (Exists.intro []
              (And.intro rfl (And.intro hstp (And.intro hy1 ?_))))))))
          . intro s hs
            cases hs with
            | head => exact hstp
            | tail _ hs' => cases hs'
          . intro s1 s2 hnil hs2
            have hs2nil : s2 = [] := by
              cases s1 with
              | nil => exact hnil.symm
              | cons _ _ => cases hnil
            exact False.elim (hs2 hs2nil)

/-- Batch solo-completion of a `Nodup` list of processes `P` into `ownsName` (for processes
starting in `idle`, `inGetName`, or `ownsName`), returning a `P`-only schedule after which
every `p` in `P` owns a name. -/
theorem batchSoloCompleteGetName {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hsolo : IsSoloTerminatingGetName A)
    {C : Config n m State Val} (hC : Reachable A C)
    (P : List (Fin n)) (hP : P.Nodup)
    (hready : forall p, Membership.mem P p ->
      IsIdle A C p \/ A.phase (C.proc p) = ProcPhase.inGetName \/
      Exists fun x => OwnsName A C p x) :
    Exists fun sigma =>
      IsSetOnly (fun p => Membership.mem P p) sigma /\
      forall p, Membership.mem P p -> Exists fun x => OwnsName A (exec A C sigma) p x := by
  induction P generalizing C with
  | nil =>
    exact Exists.intro [] (And.intro (isSetOnly_nil _) (fun _ h => by cases h))
  | cons a rest ih =>
    have hc := List.nodup_cons.mp hP
    have ha_step : Exists fun s_a =>
        IsProcOnly a s_a /\ Exists fun x => OwnsName A (exec A C s_a) a x := by
      cases hready a List.mem_cons_self with
      | inl hi =>
        cases hsolo C a hC (Or.inl hi) with
        | intro s_a hsa =>
          cases hsa with
          | intro x hx => exact Exists.intro s_a (And.intro hx.1 (Exists.intro x hx.2))
      | inr h2 =>
        cases h2 with
        | inl hin =>
          cases hsolo C a hC (Or.inr hin) with
          | intro s_a hsa =>
            cases hsa with
            | intro x hx => exact Exists.intro s_a (And.intro hx.1 (Exists.intro x hx.2))
        | inr hown =>
          exact Exists.intro [] (And.intro (isSetOnly_nil _) hown)
    cases ha_step with
    | intro s_a hsa =>
      cases hsa.2 with
      | intro xa hxa =>
        have hC1 : Reachable A (exec A C s_a) := reachable_exec A hC s_a
        have hrest_ready : forall p, Membership.mem rest p ->
            IsIdle A (exec A C s_a) p \/
            A.phase ((exec A C s_a).proc p) = ProcPhase.inGetName \/
            Exists fun x => OwnsName A (exec A C s_a) p x := by
          intro p hp
          have hne : Not (p = a) := fun h => by subst h; exact hc.1 hp
          have hproc : (exec A C s_a).proc p = C.proc p :=
            exec_proc_unaffected A C (fun st hst heq => hne (heq.symm.trans (hsa.1 st hst)))
          simp only [IsIdle, OwnsName, hproc]
          exact hready p (List.mem_cons_of_mem a hp)
        cases ih hC1 hc.2 hrest_ready with
        | intro s_r hsr =>
          refine Exists.intro (s_a ++ s_r) (And.intro (isSetOnly_append
            (isSetOnly_mono hsa.1 (fun _ h => by subst h; exact List.mem_cons_self))
            (isSetOnly_mono hsr.1 (fun _ h => List.mem_cons_of_mem a h))) ?_)
          intro p hp
          rw [exec_append]
          cases hp with
          | head =>
            have hproc : (exec A (exec A C s_a) s_r).proc a = (exec A C s_a).proc a :=
              exec_proc_unaffected A (exec A C s_a)
                (fun st hst heq => by have hm := hsr.1 st hst; rw [heq] at hm; exact hc.1 hm)
            refine Exists.intro xa ?_
            unfold OwnsName; rw [hproc]; exact hxa
          | tail _ hp' => exact hsr.2 p hp'

/-- Batch solo-completion of a `Nodup` list of processes `P` through `getName()` and `relName()`
to `idle` (used in Section 3 long-lived lower bound Lemma 3.2). -/
theorem batchSoloToIdle {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hget : IsSoloTerminatingGetName A)
    (hrel : IsSoloTerminatingRelName A)
    {C : Config n m State Val} (hC : Reachable A C)
    (P : List (Fin n)) (hP : P.Nodup) :
    Exists fun sigma =>
      IsSetOnly (fun p => Membership.mem P p) sigma /\
      forall p, Membership.mem P p -> IsIdle A (exec A C sigma) p := by
  induction P generalizing C with
  | nil =>
    exact Exists.intro [] (And.intro (isSetOnly_nil _) (fun _ h => by cases h))
  | cons a rest ih =>
    have hc := List.nodup_cons.mp hP
    have ha_idle : Exists fun s_a => IsProcOnly a s_a /\ IsIdle A (exec A C s_a) a := by
      cases hph : A.phase (C.proc a) with
      | idle => exact Exists.intro [] (And.intro (isSetOnly_nil _) hph)
      | inGetName =>
        cases hget C a hC (Or.inr hph) with
        | intro s1 hs1 =>
          cases hs1 with
          | intro x hx1 =>
            cases hrel (exec A C s1) a (reachable_exec A hC s1) (Or.inl (Exists.intro x hx1.2)) with
            | intro s2 hs2 =>
              refine Exists.intro (s1 ++ s2) (And.intro (isSetOnly_append hx1.1 hs2.1) ?_)
              rw [exec_append]; exact hs2.2
      | ownsName x => exact hrel C a hC (Or.inl (Exists.intro x hph))
      | inRelName => exact hrel C a hC (Or.inr hph)
    cases ha_idle with
    | intro s_a hsa =>
      cases ih (reachable_exec A hC s_a) hc.2 with
      | intro s_r hsr =>
        refine Exists.intro (s_a ++ s_r) (And.intro (isSetOnly_append
          (isSetOnly_mono hsa.1 (fun _ h => by subst h; exact List.mem_cons_self))
          (isSetOnly_mono hsr.1 (fun _ h => List.mem_cons_of_mem a h))) ?_)
        intro p hp
        rw [exec_append]
        cases hp with
        | head =>
          have hproc : (exec A (exec A C s_a) s_r).proc a = (exec A C s_a).proc a :=
            exec_proc_unaffected A (exec A C s_a)
              (fun st hst heq => by have hm := hsr.1 st hst; rw [heq] at hm; exact hc.1 hm)
          unfold IsIdle; rw [hproc]; exact hsa.2
        | tail _ hp' => exact hsr.2 p hp'

end PNP.HelmiHW16RenamingModelCore
