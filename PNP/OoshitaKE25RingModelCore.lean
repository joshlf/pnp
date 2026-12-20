/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Crash-Tolerant Ring Exploration: LCM Robot Model, Views, and Small-Team Impossibility

This module establishes the foundational discrete Look-Compute-Move (LCM) system model and base
impossibility results for:
- Fukuhito Ooshita, Naoki Kitamura, Ryota Eguchi, Michiko Inoue, Hirotsugu Kakugawa, Sayaka Kamei,
  Masahiro Shibata, and Yuichi Sudo, *"Crash-Tolerant Perpetual Exploration with Myopic Luminous
  Robots on Rings"*, *OPODIS 2024*, LIPIcs Vol. 324, Art. 12, pp. 12:1-12:16
  (`doi:10.4230/LIPIcs.OPODIS.2024.12`).

## Main Contents

1. **Constructive List, Pigeonhole, and Finite-Aggregate Helpers (Section 1):**
   - Pure list membership, duplicate-free lists (`NoDup`), length bounds (`noDup_length_le`),
     pigeonhole gap lemma (`exists_ge_of_sumList_ge`), and list maximum bounds (`listMax`).
2. **One-Dimensional Ring and Infinite-Line Topologies (Section 2):**
   - `Track`, `walk`, `ringTrack` (`Fin n` for `n >= 1`), and `lineTrack` (`Int`), together with
     distance and modular shift lemmas.
3. **Color Multisets, Unoriented Views, and Oblivious-Light Algorithms (Section 3):**
   - `ColorBag`, recursive `countAt`, `View Col phi`, orientation reversal `View.rev`, symmetry
     predicate `View.IsSymmetric`, `MoveDir`, and unoriented deterministic algorithms `Algo`.
4. **FSYNC, SSYNC, and ASYNC Execution Semantics and Perpetual Exploration (Section 4):**
   - `Phase`, `Config`, `FsyncStep`, `SsyncStep`, `AsyncStep`, fair executions (`FairFsyncExec`,
     `FairSsyncExec`, `FairAsyncExec`), embedding lemmas (`fsync_implies_ssync`, `ssync_to_async`),
     and `PerpetualExploration` (`Definition 1`).
5. **Base Impossibility Results (Section 5):**
   - `thm2_fsync_impossibility`: fewer than `f + 2` robots cannot achieve perpetual exploration
     on sufficiently large rings in `FSYNC` (and `SSYNC`/`ASYNC`).
   - `lem12_one_robot_line`: one robot on an infinite line visits at most `2` nodes in
     `FSYNC`, `SSYNC`, and `ASYNC`.
   - `lem13_two_robots_phi1_line`: two robots with visibility `phi = 1` on an infinite line
     visit at most `5` nodes in `SSYNC` and `ASYNC`.
-/

set_option autoImplicit false

namespace PNP.OoshitaKE25

/-! ## Section 1: Constructive List, Pigeonhole, and Aggregate Utilities -/

/-- Pure ASCII list membership predicate equivalent to `Membership.mem`. -/
abbrev MemL {alpha : Type} (x : alpha) (xs : List alpha) : Prop :=
  Membership.mem xs x

/-- Pure ASCII list non-membership predicate. -/
abbrev NotMemL {alpha : Type} (x : alpha) (xs : List alpha) : Prop :=
  Not (Membership.mem xs x)

/-- Rewrites an `if-then-else` expression to its true branch under a true guard. -/
theorem ite_eq_left {alpha : Type} {p : Prop} [h : Decidable p] {a b : alpha} (hp : p) :
    (if p then a else b) = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd hp hnp

/-- Rewrites an `if-then-else` expression to its false branch under a false guard. -/
theorem ite_eq_right {alpha : Type} {p : Prop} [h : Decidable p] {a b : alpha} (hnp : Not p) :
    (if p then a else b) = b := by
  cases h with
  | isTrue hp => exact absurd hp hnp
  | isFalse _ => rfl

/-- Duplicate-free predicate on lists. -/
inductive NoDup {alpha : Type} : List alpha -> Prop where
  | nil : NoDup []
  | cons {x : alpha} {xs : List alpha} : NotMemL x xs -> NoDup xs -> NoDup (x :: xs)

/-- Removes at most one occurrence of `x` from a list. -/
def eraseOne {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> List alpha
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseOne x ys

/-- Membership in `eraseOne x ys` implies membership in `ys`. -/
theorem mem_eraseOne_of_mem {alpha : Type} [DecidableEq alpha] {x z : alpha} :
    forall {ys : List alpha}, MemL z (eraseOne x ys) -> MemL z ys := by
  intro ys h
  induction ys with
  | nil => simp [eraseOne] at h
  | cons y ys ih =>
    simp only [eraseOne] at h
    by_cases hy : y = x
    . rw [ite_eq_left hy] at h
      exact List.mem_cons_of_mem y h
    . rw [ite_eq_right hy] at h
      cases List.mem_cons.mp h with
      | inl hzy => rw [hzy]; exact List.mem_cons_self
      | inr hz => exact List.mem_cons_of_mem y (ih hz)

/-- Every element of `ys` distinct from `x` remains in `eraseOne x ys`. -/
theorem mem_eraseOne_ne {alpha : Type} [DecidableEq alpha] {x z : alpha} (hne : Not (z = x)) :
    forall {ys : List alpha}, MemL z ys -> MemL z (eraseOne x ys) := by
  intro ys h
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    simp only [eraseOne]
    by_cases hy : y = x
    . rw [ite_eq_left hy]
      cases List.mem_cons.mp h with
      | inl hzy => exact absurd (hzy.trans hy) hne
      | inr hz => exact hz
    . rw [ite_eq_right hy]
      cases List.mem_cons.mp h with
      | inl hzy => rw [hzy]; exact List.mem_cons_self
      | inr hz => exact List.mem_cons_of_mem y (ih hz)

/-- Removing a present element reduces list length by `1`. -/
theorem length_eraseOne_of_mem {alpha : Type} [DecidableEq alpha] {x : alpha} :
    forall {ys : List alpha}, MemL x ys -> (eraseOne x ys).length + 1 = ys.length := by
  intro ys h
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    simp only [eraseOne]
    by_cases hy : y = x
    . rw [ite_eq_left hy]
      simp [List.length_cons]
    . rw [ite_eq_right hy]
      cases List.mem_cons.mp h with
      | inl hxy => exact absurd hxy.symm hy
      | inr hx =>
        have ih' := ih hx
        simp only [List.length_cons]
        omega

/-- Constructive length bound: a duplicate-free list contained in `ys` has length at most
`ys.length`. -/
theorem noDup_length_le {alpha : Type} [DecidableEq alpha] :
    forall (xs ys : List alpha), NoDup xs -> (forall z, MemL z xs -> MemL z ys) ->
      xs.length <= ys.length := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _
    exact Nat.zero_le _
  | cons x xs ih =>
    intro ys hnd hsub
    cases hnd with
    | cons hnot hnd_xs =>
      have hx : MemL x ys := hsub x List.mem_cons_self
      have hlen : (eraseOne x ys).length + 1 = ys.length := length_eraseOne_of_mem hx
      have hsub' : forall z, MemL z xs -> MemL z (eraseOne x ys) := by
        intro z hz
        have hne : Not (z = x) := fun hzx => hnot (by rw [hzx] at hz; exact hz)
        exact mem_eraseOne_ne hne (hsub z (List.mem_cons_of_mem x hz))
      have hle := ih (eraseOne x ys) hnd_xs hsub'
      simp only [List.length_cons]
      omega

/-- Maximum of a list of natural numbers, defaulting to `0` on the empty list. -/
def listMax : List Nat -> Nat
  | [] => 0
  | x :: xs => Nat.max x (listMax xs)

/-- Every member of a list is bounded above by `listMax`. -/
theorem le_listMax {x : Nat} : forall {xs : List Nat}, MemL x xs -> x <= listMax xs := by
  intro xs h
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [listMax]
    cases List.mem_cons.mp h with
    | inl hxy =>
      rw [hxy]
      exact Nat.le_max_left y (listMax ys)
    | inr hmem =>
      exact Nat.le_trans (ih hmem) (Nat.le_max_right y (listMax ys))

/-- Sum of a list of natural numbers. -/
def sumList : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Pigeonhole principle for list sums: if a nonempty list of `Nat`s has sum at least
`xs.length * c`, some element is at least `c`. -/
theorem exists_ge_of_sumList_ge (c : Nat) :
    forall (xs : List Nat), 0 < xs.length -> xs.length * c <= sumList xs ->
      exists x, MemL x xs /\ c <= x := by
  intro xs
  induction xs with
  | nil =>
    intro hlen _
    cases hlen
  | cons y ys ih =>
    intro _ hsum
    cases ys with
    | nil =>
      refine Exists.intro y (And.intro List.mem_cons_self ?_)
      simp only [List.length_cons, List.length_nil, sumList] at hsum
      omega
    | cons z zs =>
      by_cases hy : c <= y
      . exact Exists.intro y (And.intro List.mem_cons_self hy)
      . have hlen_pos : 0 < (z :: zs).length := by simp
        have hmul : (y :: z :: zs).length * c = (z :: zs).length * c + c := by
          simp only [List.length_cons, Nat.succ_mul]
        have hsum' : (z :: zs).length * c <= sumList (z :: zs) := by
          simp only [sumList] at hsum |-
          omega
        cases ih hlen_pos hsum' with
        | intro x hx =>
          exact Exists.intro x (And.intro (List.mem_cons_of_mem y hx.1) hx.2)

/-- Constructive deduplication of a list preserving membership. -/
def dedup {alpha : Type} [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | x :: xs =>
    let rest := dedup xs
    if MemL x rest then rest else x :: rest

/-- `dedup xs` has no duplicates. -/
theorem noDup_dedup {alpha : Type} [DecidableEq alpha] (xs : List alpha) :
    NoDup (dedup xs) := by
  induction xs with
  | nil => exact NoDup.nil
  | cons x xs ih =>
    simp only [dedup]
    by_cases hx : MemL x (dedup xs)
    . rw [ite_eq_left hx]
      exact ih
    . rw [ite_eq_right hx]
      exact NoDup.cons hx ih

/-- Membership in `dedup xs` is equivalent to membership in `xs`. -/
theorem mem_dedup_iff {alpha : Type} [DecidableEq alpha] (xs : List alpha) (z : alpha) :
    MemL z (dedup xs) <-> MemL z xs := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]
    by_cases hx : MemL x (dedup xs)
    . rw [ite_eq_left hx]
      constructor
      . intro hz; exact List.mem_cons_of_mem x (ih.mp hz)
      . intro hz
        cases List.mem_cons.mp hz with
        | inl hzx => rw [hzx]; exact hx
        | inr hzs => exact ih.mpr hzs
    . rw [ite_eq_right hx]
      constructor
      . intro hz
        cases List.mem_cons.mp hz with
        | inl hzx => rw [hzx]; exact List.mem_cons_self
        | inr hzs => exact List.mem_cons_of_mem x (ih.mp hzs)
      . intro hz
        cases List.mem_cons.mp hz with
        | inl hzx => rw [hzx]; exact List.mem_cons_self
        | inr hzs => exact List.mem_cons_of_mem x (ih.mpr hzs)

/-- `dedup xs` has length at most `xs.length`. -/
theorem length_dedup_le {alpha : Type} [DecidableEq alpha] (xs : List alpha) :
    (dedup xs).length <= xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [dedup]
    by_cases hx : MemL x (dedup xs)
    . rw [ite_eq_left hx]
      exact Nat.le_trans ih (Nat.le_succ _)
    . rw [ite_eq_right hx]
      exact Nat.succ_le_succ ih

/-- Constructs a list `[0, ..., k - 1]` of `Fin k`. -/
def allFinAux : (k n : Nat) -> k <= n -> List (Fin n)
  | 0, _, _ => []
  | k + 1, n, hk => Fin.mk k hk :: allFinAux k n (Nat.le_of_succ_le hk)

/-- Every `i : Fin n` belongs to `allFinAux k n hk` when `i.val < k`. -/
theorem mem_allFinAux {n : Nat} :
    forall (k : Nat) (hk : k <= n) (i : Fin n), i.val < k -> MemL i (allFinAux k n hk) := by
  intro k
  induction k with
  | zero =>
    intro _ i hi
    omega
  | succ k ih =>
    intro hk i hi
    simp only [allFinAux]
    by_cases heq : i.val = k
    . have hieq : i = Fin.mk k hk := Fin.ext heq
      rw [hieq]
      exact List.mem_cons_self
    . exact List.mem_cons_of_mem _ (ih (Nat.le_of_succ_le hk) i (by omega))

/-- Complete list of all elements of `Fin n`. -/
def allFin (n : Nat) : List (Fin n) :=
  allFinAux n n (Nat.le_refl n)

/-- Every `i : Fin n` belongs to `allFin n`. -/
theorem mem_allFin {n : Nat} (i : Fin n) : MemL i (allFin n) :=
  mem_allFinAux n (Nat.le_refl n) i i.isLt

/-- Length of `allFinAux k n hk` equals `k`. -/
theorem length_allFinAux {n : Nat} :
    forall (k : Nat) (hk : k <= n), (allFinAux k n hk).length = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [allFinAux, List.length_cons]
    rw [ih (Nat.le_of_succ_le hk)]

/-- Length of `allFin n` equals `n`. -/
theorem length_allFin (n : Nat) : (allFin n).length = n :=
  length_allFinAux n (Nat.le_refl n)

/-! ## Section 2: One-Dimensional Ring and Infinite-Line Topologies -/

/-- A one-dimensional locally linear graph (`Ring n` or infinite `Line`), where each node has
two opposite neighbors selected by `Bool` (`true` = forward, `false` = backward). -/
structure Track where
  -- Node type of the graph.
  Pos : Type
  -- Decidable equality on nodes.
  decEq : DecidableEq Pos
  -- Moves one step along the selected local orientation (`true` or `false`).
  move : Pos -> Bool -> Pos
  -- Moving backward undoes moving forward.
  move_true_false : forall p, move (move p true) false = p
  -- Moving forward undoes moving backward.
  move_false_true : forall p, move (move p false) true = p

attribute [instance] Track.decEq

/-- Stepping `k` edges from `p` along direction `dir` on `T : Track`. -/
def walk (T : Track) (p : T.Pos) (dir : Bool) : Nat -> T.Pos
  | 0 => p
  | k + 1 => T.move (walk T p dir k) dir

/-- Moving along `dir` then along `!dir` cancels on any `Track`. -/
theorem track_move_cancel (T : Track) (p : T.Pos) (dir : Bool) :
    T.move (T.move p dir) (!dir) = p := by
  cases dir with
  | true => exact T.move_true_false p
  | false => exact T.move_false_true p

/-- Moving along `T` by `a + b` steps equals walking `a` steps then `b` steps. -/
theorem walk_add (T : Track) (p : T.Pos) (dir : Bool) (a b : Nat) :
    walk T p dir (a + b) = walk T (walk T p dir a) dir b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change T.move (walk T p dir (a + b)) dir = T.move (walk T (walk T p dir a) dir b) dir
    rw [ih]

/-- Step function on an `n`-node ring (`Fin n`) for `0 < n`. -/
def ringMove (n : Nat) (hn : 0 < n) (p : Fin n) (dir : Bool) : Fin n :=
  match dir with
  | true => Fin.mk ((p.val + 1) % n) (Nat.mod_lt _ hn)
  | false => Fin.mk ((p.val + n - 1) % n) (Nat.mod_lt _ hn)

/-- Moving forward then backward on `Fin n` returns to the starting node. -/
theorem ringMove_true_false (n : Nat) (hn : 0 < n) (p : Fin n) :
    ringMove n hn (ringMove n hn p true) false = p := by
  apply Fin.ext
  change (((p.val + 1) % n + n - 1) % n) = p.val
  have hp := p.isLt
  by_cases h : p.val + 1 < n
  . have h1 : (p.val + 1) % n = p.val + 1 := Nat.mod_eq_of_lt h
    rw [h1]
    have h2 : p.val + 1 + n - 1 = p.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  . have hEq : p.val + 1 = n := by omega
    rw [hEq, Nat.mod_self]
    have h2 : 0 + n - 1 = n - 1 := by omega
    rw [h2, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Moving backward then forward on `Fin n` returns to the starting node. -/
theorem ringMove_false_true (n : Nat) (hn : 0 < n) (p : Fin n) :
    ringMove n hn (ringMove n hn p false) true = p := by
  apply Fin.ext
  change (((p.val + n - 1) % n + 1) % n) = p.val
  have hp := p.isLt
  by_cases h0 : p.val = 0
  . rw [h0]
    have hlt : 0 + n - 1 < n := by omega
    have h1 : (0 + n - 1) % n = n - 1 := by
      rw [Nat.mod_eq_of_lt hlt]
      omega
    rw [h1]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  . have hge : p.val + n - 1 = n + (p.val - 1) := by omega
    rw [hge, Nat.add_mod_left]
    have hltp : p.val - 1 < n := by omega
    rw [Nat.mod_eq_of_lt hltp]
    have hback : p.val - 1 + 1 = p.val := by omega
    rw [hback, Nat.mod_eq_of_lt hp]

/-- Undirected `n`-node ring topology (`0 < n`) with nodes `Fin n`. -/
@[reducible] def ringTrack (n : Nat) (hn : 0 < n) : Track where
  Pos := Fin n
  decEq := inferInstance
  move := ringMove n hn
  move_true_false := ringMove_true_false n hn
  move_false_true := ringMove_false_true n hn

/-- Step function on the infinite line (`Int`). -/
def lineMove (p : Int) (dir : Bool) : Int :=
  match dir with
  | true => p + 1
  | false => p - 1

/-- Infinite line topology with nodes `Int`. -/
@[reducible] def lineTrack : Track where
  Pos := Int
  decEq := inferInstance
  move := lineMove
  move_true_false := fun p => by simp [lineMove]
  move_false_true := fun p => by simp [lineMove]

/-- Forward walk on `lineTrack` adds `k` to the integer coordinate. -/
theorem lineWalk_true (p : Int) (k : Nat) :
    walk lineTrack p true k = p + (k : Int) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    change lineMove (walk lineTrack p true k) true = p + ((k + 1 : Nat) : Int)
    rw [ih, lineMove]
    omega

/-- Backward walk on `lineTrack` subtracts `k` from the integer coordinate. -/
theorem lineWalk_false (p : Int) (k : Nat) :
    walk lineTrack p false k = p - (k : Int) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    change lineMove (walk lineTrack p false k) false = p - ((k + 1 : Nat) : Int)
    rw [ih, lineMove]
    omega

private theorem line_ne_add_pos (x : Int) (k : Nat) (hk : 0 < k) :
    Not (x = x + (k : Int)) := by
  omega

private theorem line_ne_sub_pos (x : Int) (k : Nat) (hk : 0 < k) :
    Not (x = x - (k : Int)) := by
  omega

/-- Forward walk on `ringTrack n` shifts by `k` modulo `n`. -/
theorem ringWalk_true (n : Nat) (hn : 0 < n) (p : Fin n) (k : Nat) :
    (walk (ringTrack n hn) p true k).val = (p.val + k) % n := by
  induction k with
  | zero =>
    simp [walk]
    exact (Nat.mod_eq_of_lt p.isLt).symm
  | succ k ih =>
    change ((walk (ringTrack n hn) p true k).val + 1) % n = (p.val + (k + 1)) % n
    rw [ih, Nat.add_mod, Nat.mod_mod, <- Nat.add_mod, Nat.add_assoc]

/-- Backward walk on `ringTrack n` shifts backward by `k` modulo `n`. -/
theorem ringWalk_false (n : Nat) (hn : 0 < n) (p : Fin n) (k : Nat) :
    (walk (ringTrack n hn) p false k).val = (p.val + (n - k % n)) % n := by
  induction k with
  | zero =>
    simp only [walk]
    rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  | succ k ih =>
    change ((walk (ringTrack n hn) p false k).val + n - 1) % n =
      (p.val + (n - (k + 1) % n)) % n
    rw [ih]
    have hm : k % n < n := Nat.mod_lt _ hn
    have hlt1 : (p.val + (n - k % n)) % n < n := Nat.mod_lt _ hn
    have heq1 : ((p.val + (n - k % n)) % n + n - 1) % n =
        ((p.val + (n - k % n)) % n + (n - 1)) % n := by
      congr 1; omega
    rw [heq1, Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
    by_cases hn1 : n = 1
    . subst hn1
      simp [Nat.mod_one]
    . by_cases hwrap : k % n + 1 < n
      . have hmod : (k + 1) % n = k % n + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
          exact Nat.mod_eq_of_lt hwrap
        rw [hmod]
        have hsub : n - k % n + (n - 1) = (n - (k % n + 1)) + n := by omega
        rw [Nat.add_assoc, hsub, <- Nat.add_assoc, Nat.add_mod_right]
      . have hkm : k % n + 1 = n := by omega
        have hmod : (k + 1) % n = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), hkm, Nat.mod_self]
        rw [hmod, Nat.sub_zero]
        have hsub : n - k % n + (n - 1) = n := by omega
        rw [Nat.add_assoc, hsub]

/-- Shortest path distance on an `n`-node ring. -/
def ringDist (n : Nat) (u v : Fin n) : Nat :=
  Nat.min ((u.val + n - v.val) % n) ((v.val + n - u.val) % n)

/-- Distance on the infinite line. -/
def lineDist (u v : Int) : Nat :=
  Int.natAbs (u - v)

/-! ## Section 3: Color Multisets, Unoriented Views, and Algorithms -/

/-- Multiset of robot colors at a node, represented extensionally as multiplicity. -/
abbrev ColorBag (Col : Type) : Type := Col -> Nat

/-- Empty multiset of colors. -/
def emptyBag {Col : Type} : ColorBag Col :=
  fun _ => 0

/-- Recursive count of robots at node `p` carrying color `c` among indices `< k`. -/
def countAtAux {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (R : Nat) (pos : Fin R -> Pos) (col : Fin R -> Col) (p : Pos) (c : Col) :
    (k : Nat) -> k <= R -> Nat
  | 0, _ => 0
  | k + 1, hk =>
    let rest := countAtAux R pos col p c k (Nat.le_of_succ_le hk)
    let idx : Fin R := Fin.mk k hk
    if pos idx = p /\ col idx = c then rest + 1 else rest

/-- Multiset of colors of robots located at node `p`. -/
def countAt {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (R : Nat) (pos : Fin R -> Pos) (col : Fin R -> Col) (p : Pos) : ColorBag Col :=
  fun c => countAtAux R pos col p c R (Nat.le_refl R)

/-- Auxiliary characterization: `0 < countAtAux ... k hk` iff some `i < k` sits at `p` with `c`. -/
theorem countAtAux_pos_iff {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (R : Nat) (pos : Fin R -> Pos) (col : Fin R -> Col) (p : Pos) (c : Col) :
    forall (k : Nat) (hk : k <= R),
      0 < countAtAux R pos col p c k hk <-> exists i : Fin R, i.val < k /\ pos i = p /\ col i = c := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [countAtAux]
  | succ k ih =>
    intro hk
    simp only [countAtAux]
    by_cases hhit : pos (Fin.mk k hk) = p /\ col (Fin.mk k hk) = c
    . rw [ite_eq_left hhit]
      constructor
      . intro _
        exact Exists.intro (Fin.mk k hk) (And.intro (Nat.lt_succ_self k) (And.intro hhit.1 hhit.2))
      . intro _
        exact Nat.zero_lt_succ _
    . rw [ite_eq_right hhit]
      rw [ih (Nat.le_of_succ_le hk)]
      constructor
      . intro h; cases h with
        | intro i hi =>
          exact Exists.intro i (And.intro (Nat.lt_trans hi.1 (Nat.lt_succ_self k)) hi.2)
      . intro h; cases h with
        | intro i hi =>
          by_cases heq : i.val = k
          . have hieq : i = Fin.mk k hk := Fin.ext heq
            rw [hieq] at hi
            exact absurd hi.2 hhit
          . exact Exists.intro i (And.intro (by omega) hi.2)

/-- Color `c` has positive multiplicity at `p` iff some robot at `p` has color `c`. -/
theorem countAt_pos_iff {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (R : Nat) (pos : Fin R -> Pos) (col : Fin R -> Col) (p : Pos) (c : Col) :
    0 < countAt R pos col p c <-> exists i : Fin R, pos i = p /\ col i = c := by
  rw [countAt, countAtAux_pos_iff]
  constructor
  . intro h; cases h with | intro i hi => exact Exists.intro i hi.2
  . intro h; cases h with | intro i hi => exact Exists.intro i (And.intro i.isLt hi)

/-- `countAtAux` agrees on two configurations that agree on all robots touching node `p`. -/
theorem countAtAux_congr {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (R : Nat) (pos1 pos2 : Fin R -> Pos) (col1 col2 : Fin R -> Col) (p : Pos) (c : Col)
    (hag : forall i : Fin R, (pos1 i = p \/ pos2 i = p) -> pos1 i = pos2 i /\ col1 i = col2 i) :
    forall (k : Nat) (hk : k <= R),
      countAtAux R pos1 col1 p c k hk = countAtAux R pos2 col2 p c k hk := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [countAtAux]
    rw [ih (Nat.le_of_succ_le hk)]
    by_cases h1 : pos1 (Fin.mk k hk) = p
    . have hpc := hag (Fin.mk k hk) (Or.inl h1)
      rw [hpc.1, hpc.2]
    . by_cases h2 : pos2 (Fin.mk k hk) = p
      . have hpc := hag (Fin.mk k hk) (Or.inr h2)
        rw [hpc.1, hpc.2]
      . simp [h1, h2]

/-- `countAt` depends only on robots located at `p`. -/
theorem countAt_congr {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (R : Nat) (pos1 pos2 : Fin R -> Pos) (col1 col2 : Fin R -> Col) (p : Pos)
    (hag : forall i : Fin R, (pos1 i = p \/ pos2 i = p) -> pos1 i = pos2 i /\ col1 i = col2 i) :
    countAt R pos1 col1 p = countAt R pos2 col2 p := by
  funext c
  exact countAtAux_congr R pos1 pos2 col1 col2 p c hag R (Nat.le_refl R)

/-- `countAt` vanishes for any color not carried by any robot in the configuration. -/
theorem countAtAux_zero_of_ne {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (R : Nat) (pos : Fin R -> Pos) (col : Fin R -> Col) (p : Pos) (c : Col)
    (hne : forall i : Fin R, Not (col i = c)) :
    forall (k : Nat) (hk : k <= R), countAtAux R pos col p c k hk = 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [countAtAux]
    have hnot : Not (pos (Fin.mk k hk) = p /\ col (Fin.mk k hk) = c) := fun h =>
      hne (Fin.mk k hk) h.2
    rw [ite_eq_right hnot]
    exact ih (Nat.le_of_succ_le hk)

/-- Sum of `countAtAux` over `k` bounded by `k`. -/
theorem countAtAux_le {Pos Col : Type} [DecidableEq Pos] [DecidableEq Col]
    (R : Nat) (pos : Fin R -> Pos) (col : Fin R -> Col) (p : Pos) (c : Col) :
    forall (k : Nat) (hk : k <= R), countAtAux R pos col p c k hk <= k := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
    intro hk
    simp only [countAtAux]
    by_cases hhit : pos (Fin.mk k hk) = p /\ col (Fin.mk k hk) = c
    . rw [ite_eq_left hhit]
      exact Nat.succ_le_succ (ih (Nat.le_of_succ_le hk))
    . rw [ite_eq_right hhit]
      exact Nat.le_trans (ih (Nat.le_of_succ_le hk)) (Nat.le_succ k)

/-- A distance-`phi` oriented snapshot observed by a robot. -/
structure View (Col : Type) (phi : Nat) where
  -- Color of the observing robot itself.
  selfCol : Col
  -- Color multiset at the robot's current node.
  here : ColorBag Col
  -- Color multisets at distances `1 .. phi` in the backward direction (`k` = distance `k + 1`).
  left : Fin phi -> ColorBag Col
  -- Color multisets at distances `1 .. phi` in the forward direction (`k` = distance `k + 1`).
  right : Fin phi -> ColorBag Col

/-- Reverses a `View` by swapping its forward and backward neighborhoods. -/
def View.rev {Col : Type} {phi : Nat} (v : View Col phi) : View Col phi :=
  { selfCol := v.selfCol, here := v.here, left := v.right, right := v.left }

/-- Reversing a `View` twice returns the original `View`. -/
theorem View.rev_rev {Col : Type} {phi : Nat} (v : View Col phi) : v.rev.rev = v := by
  cases v
  rfl

/-- A view is symmetric when its forward and backward distance-`phi` neighborhoods are identical. -/
def View.IsSymmetric {Col : Type} {phi : Nat} (v : View Col phi) : Prop :=
  v.left = v.right

/-- Extracts the distance-`phi` view of robot `r` oriented along `dir` on topology `T`. -/
def viewAt {Col : Type} [DecidableEq Col] (T : Track) (phi R : Nat)
    (pos : Fin R -> T.Pos) (col : Fin R -> Col) (r : Fin R) (dir : Bool) : View Col phi :=
  { selfCol := col r
    here := countAt R pos col (pos r)
    left := fun k => countAt R pos col (walk T (pos r) (!dir) (k.val + 1))
    right := fun k => countAt R pos col (walk T (pos r) dir (k.val + 1)) }

/-- Flipping the local orientation reverses the extracted view. -/
theorem viewAt_rev {Col : Type} [DecidableEq Col] (T : Track) (phi R : Nat)
    (pos : Fin R -> T.Pos) (col : Fin R -> Col) (r : Fin R) (dir : Bool) :
    (viewAt T phi R pos col r dir).rev = viewAt T phi R pos col r (!dir) := by
  cases dir <;> rfl

/-- Decidable check for whether `viewAt` is symmetric, using only the colors present in `{col i}`. -/
def isSymViewAux {Col : Type} [DecidableEq Col] {phi R : Nat} (col : Fin R -> Col)
    (v : View Col phi) : (k : Nat) -> k <= phi -> Bool
  | 0, _ => true
  | k + 1, hk =>
    let fk : Fin phi := Fin.mk k hk
    let rowEq := (allFin R).all fun i => decide (v.left fk (col i) = v.right fk (col i))
    rowEq && isSymViewAux col v k (Nat.le_of_succ_le hk)

/-- Soundness and completeness of `isSymViewAux` on `viewAt`. -/
theorem isSymViewAux_iff {Col : Type} [DecidableEq Col] (T : Track) (phi R : Nat)
    (pos : Fin R -> T.Pos) (col : Fin R -> Col) (r : Fin R) (dir : Bool) :
    forall (k : Nat) (hk : k <= phi),
      isSymViewAux col (viewAt T phi R pos col r dir) k hk = true <->
        forall j : Fin phi, j.val < k ->
          (viewAt T phi R pos col r dir).left j = (viewAt T phi R pos col r dir).right j := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [isSymViewAux]
    constructor
    . intro _ j hj; omega
    . intro _; trivial
  | succ k ih =>
    intro hk
    simp only [isSymViewAux, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    rw [ih (Nat.le_of_succ_le hk)]
    constructor
    . intro h j hj
      by_cases heq : j.val = k
      . have hjf : j = Fin.mk k hk := Fin.ext heq
        rw [hjf]
        funext c
        by_cases hmem : exists i : Fin R, col i = c
        . cases hmem with
          | intro i hi =>
            rw [<- hi]
            exact h.1 i (mem_allFin i)
        . have hne : forall i : Fin R, Not (col i = c) := fun i hc => hmem (Exists.intro i hc)
          simp only [viewAt, countAt]
          rw [countAtAux_zero_of_ne _ _ _ _ _ hne, countAtAux_zero_of_ne _ _ _ _ _ hne]
      . exact h.2 j (by omega)
    . intro hall
      refine And.intro ?_ ?_
      . intro i _
        have hcol := hall (Fin.mk k hk) (Nat.lt_succ_self k)
        exact congrFun hcol (col i)
      . intro j hj
        exact hall j (Nat.lt_trans hj (Nat.lt_succ_self k))

/-- Computable symmetry check for `viewAt`. -/
def isSymView {Col : Type} [DecidableEq Col] (T : Track) (phi R : Nat)
    (pos : Fin R -> T.Pos) (col : Fin R -> Col) (r : Fin R) (dir : Bool) : Bool :=
  isSymViewAux col (viewAt T phi R pos col r dir) phi (Nat.le_refl phi)

/-- `isSymView = true` iff `viewAt` is symmetric. -/
theorem isSymView_iff {Col : Type} [DecidableEq Col] (T : Track) (phi R : Nat)
    (pos : Fin R -> T.Pos) (col : Fin R -> Col) (r : Fin R) (dir : Bool) :
    isSymView T phi R pos col r dir = true <-> (viewAt T phi R pos col r dir).IsSymmetric := by
  rw [isSymView, isSymViewAux_iff]
  constructor
  . intro h
    funext j
    exact h j j.isLt
  . intro h j _
    exact congrFun h j

/-- Local movement decision returned by a robot's Compute phase. -/
inductive MoveDir where
  | stay
  | fwd
  | bwd
  deriving DecidableEq, Repr

/-- Reverses `fwd` and `bwd` while leaving `stay` unchanged. -/
def MoveDir.flip : MoveDir -> MoveDir
  | .stay => .stay
  | .fwd => .bwd
  | .bwd => .fwd

/-- Flipping `MoveDir` twice is the identity. -/
theorem MoveDir.flip_flip (m : MoveDir) : m.flip.flip = m := by
  cases m <;> rfl

/-- Deterministic oblivious-light robot algorithm on unoriented rings/lines.
On asymmetric views, reversing the view preserves the output color and flips the move direction. -/
structure Algo (Col : Type) (phi : Nat) where
  -- Deterministic Compute function mapping a `View` to `(nextColor, moveDir)`.
  decide : View Col phi -> Prod Col MoveDir
  -- Unoriented equivariance on asymmetric snapshots.
  equivariant : forall v,
    (decide v).1 = (decide v.rev).1 /\ (Not (v.left = v.right) -> (decide v.rev).2 = (decide v).2.flip)

/-- Operational movement semantics: on symmetric views, any non-stay move may follow an
arbitrary scheduler-chosen direction `b : Bool`; on asymmetric views, `fwd`/`bwd` follow
`dir` / `!dir`. -/
def MoveOutcome (T : Track) {Col : Type} {phi : Nat}
    (p : T.Pos) (dir : Bool) (v : View Col phi) (m : MoveDir) (p' : T.Pos) : Prop :=
  match m with
  | .stay => p' = p
  | .fwd => (v.left = v.right /\ exists b : Bool, p' = T.move p b) \/
            (Not (v.left = v.right) /\ p' = T.move p dir)
  | .bwd => (v.left = v.right /\ exists b : Bool, p' = T.move p b) \/
            (Not (v.left = v.right) /\ p' = T.move p (!dir))

/-- Under an equivariant algorithm, flipping the local orientation yields an identical
`MoveOutcome` relation. -/
theorem moveOutcome_rev {T : Track} {Col : Type} {phi : Nat} (alg : Algo Col phi)
    (p : T.Pos) (dir : Bool) (v : View Col phi) (p' : T.Pos) :
    MoveOutcome T p (!dir) v.rev (alg.decide v.rev).2 p' ->
      MoveOutcome T p dir v (alg.decide v).2 p' := by
  intro h
  by_cases hsym : v.left = v.right
  . have hrev : v.rev = v := by
      cases v with
      | mk sc he le ri =>
        simp only [View.rev]
        simp only at hsym
        rw [hsym]
    rw [hrev] at h
    cases hm : (alg.decide v).2 with
    | stay =>
      rw [hm] at h
      simpa [MoveOutcome, hm] using h
    | fwd =>
      rw [hm] at h
      cases h with
      | inl hl => exact Or.inl (And.intro hsym hl.2)
      | inr hr => exact absurd hsym hr.1
    | bwd =>
      rw [hm] at h
      cases h with
      | inl hl => exact Or.inl (And.intro hsym hl.2)
      | inr hr => exact absurd hsym hr.1
  . have hflip := (alg.equivariant v).2 hsym
    have hsym_rev : Not (v.rev.left = v.rev.right) := by
      intro heq
      apply hsym
      exact heq.symm
    cases hm : (alg.decide v).2 with
    | stay =>
      rw [hm, MoveDir.flip] at hflip
      rw [hflip, MoveOutcome] at h
      simpa [MoveOutcome, hm] using h
    | fwd =>
      rw [hm, MoveDir.flip] at hflip
      rw [hflip, MoveOutcome] at h
      cases h with
      | inl hl => exact absurd hl.1 hsym_rev
      | inr hr =>
        refine Or.inr (And.intro hsym ?_)
        simpa using hr.2
    | bwd =>
      rw [hm, MoveDir.flip] at hflip
      rw [hflip, MoveOutcome] at h
      cases h with
      | inl hl => exact absurd hl.1 hsym_rev
      | inr hr =>
        refine Or.inr (And.intro hsym ?_)
        simpa using hr.2

/-! ## Section 4: FSYNC, SSYNC, and ASYNC Execution Semantics -/

/-- LCM phase of a robot in the asynchronous model. -/
inductive Phase where
  | look
  | compute
  | move
  deriving DecidableEq, Repr

/-- Full system configuration of `R` robots on topology `T` with visibility `phi` and colors
`Col`. -/
structure Config (T : Track) (Col : Type) (phi R : Nat) where
  -- Current node occupied by each robot.
  pos : Fin R -> T.Pos
  -- Current light color of each robot.
  col : Fin R -> Col
  -- Whether each robot has crashed.
  crashed : Fin R -> Bool
  -- Current LCM phase of each robot (`look` at all `FSYNC`/`SSYNC` boundaries).
  phase : Fin R -> Phase
  -- Local orientation used in the most recent `Look` phase.
  snapDir : Fin R -> Bool
  -- Snapshot captured during the most recent `Look` phase.
  snapView : Fin R -> View Col phi
  -- Color queued by the most recent `Compute` phase.
  nextCol : Fin R -> Col
  -- Movement queued by the most recent `Compute` phase.
  nextMove : Fin R -> MoveDir

/-- Auxiliary recursive count of crashed robots with index `< k`. -/
def numCrashedAux {R : Nat}
    (crashed : Fin R -> Bool) : (k : Nat) -> k <= R -> Nat
  | 0, _ => 0
  | k + 1, hk =>
    let rest := numCrashedAux crashed k (Nat.le_of_succ_le hk)
    if crashed (Fin.mk k hk) = true then rest + 1 else rest

/-- Total number of crashed robots in `cfg`. -/
def numCrashed {T : Track} {Col : Type} {phi R : Nat} (cfg : Config T Col phi R) : Nat :=
  numCrashedAux cfg.crashed R (Nat.le_refl R)

/-- `numCrashed` is bounded above by `R`. -/
theorem numCrashedAux_le {R : Nat} (crashed : Fin R -> Bool) :
    forall (k : Nat) (hk : k <= R), numCrashedAux crashed k hk <= k := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
    intro hk
    simp only [numCrashedAux]
    by_cases hc : crashed (Fin.mk k hk) = true
    . rw [ite_eq_left hc]
      exact Nat.succ_le_succ (ih (Nat.le_of_succ_le hk))
    . rw [ite_eq_right hc]
      exact Nat.le_trans (ih (Nat.le_of_succ_le hk)) (Nat.le_succ k)

/-- If every robot is non-crashed, `numCrashed` is `0`. -/
theorem numCrashedAux_zero {R : Nat} (crashed : Fin R -> Bool)
    (hnone : forall r, crashed r = false) :
    forall (k : Nat) (hk : k <= R), numCrashedAux crashed k hk = 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [numCrashedAux]
    have hnot : Not (crashed (Fin.mk k hk) = true) := by rw [hnone]; decide
    rw [ite_eq_right hnot]
    exact ih (Nat.le_of_succ_le hk)

/-- One instant in the `ASYNC` model with activation mask `act` and crash budget `f`.
Notice that `Look` snapshots `cfg` before any concurrent `Compute` or `Move` takes effect. -/
structure AsyncStep (T : Track) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (alg : Algo Col phi) (f : Nat) (act : Fin R -> Bool)
    (cfg cfg' : Config T Col phi R) : Prop where
  -- Crashed robots remain crashed forever.
  crashed_mono : forall r, cfg.crashed r = true -> cfg'.crashed r = true
  -- At most `f` robots crash.
  crashed_bound : numCrashed cfg' <= f
  -- Whenever at least one non-crashed robot remains, at least one is activated.
  act_nonempty : (exists r, cfg'.crashed r = false) -> exists r, cfg'.crashed r = false /\ act r = true
  -- Per-robot phase transition invariant.
  step_rule : forall r,
    if cfg'.crashed r = true \/ act r = false then
      cfg'.pos r = cfg.pos r /\
      cfg'.col r = cfg.col r /\
      cfg'.phase r = cfg.phase r /\
      cfg'.snapDir r = cfg.snapDir r /\
      cfg'.snapView r = cfg.snapView r /\
      cfg'.nextCol r = cfg.nextCol r /\
      cfg'.nextMove r = cfg.nextMove r
    else
      match cfg.phase r with
      | .look =>
          cfg'.pos r = cfg.pos r /\
          cfg'.col r = cfg.col r /\
          cfg'.phase r = .compute /\
          cfg'.snapView r = viewAt T phi R cfg.pos cfg.col r (cfg'.snapDir r) /\
          cfg'.nextCol r = cfg.nextCol r /\
          cfg'.nextMove r = cfg.nextMove r
      | .compute =>
          let res := alg.decide (cfg.snapView r)
          cfg'.pos r = cfg.pos r /\
          cfg'.col r = res.1 /\
          cfg'.phase r = .move /\
          cfg'.snapDir r = cfg.snapDir r /\
          cfg'.snapView r = cfg.snapView r /\
          cfg'.nextCol r = res.1 /\
          cfg'.nextMove r = res.2
      | .move =>
          MoveOutcome T (cfg.pos r) (cfg.snapDir r) (cfg.snapView r) (cfg.nextMove r) (cfg'.pos r) /\
          cfg'.col r = cfg.col r /\
          cfg'.phase r = .look /\
          cfg'.snapDir r = cfg.snapDir r /\
          cfg'.snapView r = cfg.snapView r /\
          cfg'.nextCol r = cfg.nextCol r /\
          cfg'.nextMove r = cfg.nextMove r

/-- One cycle in the `SSYNC` model with activation mask `act` and crash budget `f`. -/
structure SsyncStep (T : Track) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (alg : Algo Col phi) (f : Nat) (act : Fin R -> Bool)
    (cfg cfg' : Config T Col phi R) : Prop where
  -- Both endpoints sit at `look` phase boundaries.
  all_look : forall r, cfg.phase r = .look /\ cfg'.phase r = .look
  -- Crashed robots remain crashed forever.
  crashed_mono : forall r, cfg.crashed r = true -> cfg'.crashed r = true
  -- At most `f` robots crash.
  crashed_bound : numCrashed cfg' <= f
  -- Whenever a correct robot exists, at least one is activated.
  act_nonempty : (exists r, cfg'.crashed r = false) -> exists r, cfg'.crashed r = false /\ act r = true
  -- Every activated correct robot runs `Look`, `Compute`, and `Move` atomically.
  step_rule : forall r,
    if cfg'.crashed r = true \/ act r = false then
      cfg'.pos r = cfg.pos r /\ cfg'.col r = cfg.col r
    else
      exists d : Bool,
        let v := viewAt T phi R cfg.pos cfg.col r d
        let res := alg.decide v
        cfg'.col r = res.1 /\ MoveOutcome T (cfg.pos r) d v res.2 (cfg'.pos r)

/-- One cycle in the `FSYNC` model: every non-crashed robot activates at every instant. -/
def FsyncStep (T : Track) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (alg : Algo Col phi) (f : Nat) (cfg cfg' : Config T Col phi R) : Prop :=
  SsyncStep T alg f (fun _ => true) cfg cfg'

/-- Every `FSYNC` step is an `SSYNC` step. -/
theorem fsync_implies_ssync {T : Track} {Col : Type} [DecidableEq Col] {phi R : Nat}
    {alg : Algo Col phi} {f : Nat} {cfg cfg' : Config T Col phi R}
    (h : FsyncStep T alg f cfg cfg') :
    exists act, SsyncStep T alg f act cfg cfg' :=
  Exists.intro (fun _ => true) h

/-- Every `SSYNC` step expands into three `ASYNC` steps (`Look`, `Compute`, `Move`) with
intermediate positions equal to `cfg.pos`. -/
theorem ssync_to_async {T : Track} {Col : Type} [DecidableEq Col] {phi R : Nat}
    {alg : Algo Col phi} {f : Nat} {act : Fin R -> Bool}
    {cfg cfg' : Config T Col phi R} (h : SsyncStep T alg f act cfg cfg') :
    exists cfg1 cfg2 cfg3 : Config T Col phi R,
      AsyncStep T alg f act cfg cfg1 /\
      AsyncStep T alg f act cfg1 cfg2 /\
      AsyncStep T alg f act cfg2 cfg3 /\
      cfg1.pos = cfg.pos /\ cfg2.pos = cfg.pos /\
      cfg3.pos = cfg'.pos /\ cfg3.col = cfg'.col /\
      cfg3.crashed = cfg'.crashed /\ (forall r, cfg3.phase r = .look) := by
  have hchoice : forall r,
      exists d : Bool,
        cfg'.crashed r = false -> act r = true ->
          let v := viewAt T phi R cfg.pos cfg.col r d
          let res := alg.decide v
          cfg'.col r = res.1 /\ MoveOutcome T (cfg.pos r) d v res.2 (cfg'.pos r) := by
    intro r
    by_cases hc : cfg'.crashed r = false
    . by_cases ha : act r = true
      . have hr := h.step_rule r
        have hnot : Not (cfg'.crashed r = true \/ act r = false) := by
          intro hor
          cases hor with
          | inl h1 => rw [h1] at hc; cases hc
          | inr h2 => rw [h2] at ha; cases ha
        rw [ite_eq_right hnot] at hr
        cases hr with
        | intro d hd =>
          exact Exists.intro d (fun _ _ => hd)
      . exact Exists.intro true (fun _ h2 => absurd h2 ha)
    . exact Exists.intro true (fun h1 => absurd h1 hc)
  let dirFn : Fin R -> Bool := fun r => Classical.choose (hchoice r)
  let cfg1 : Config T Col phi R :=
    { pos := cfg.pos
      col := cfg.col
      crashed := cfg'.crashed
      phase := fun r => if cfg'.crashed r = true \/ act r = false then cfg.phase r else .compute
      snapDir := fun r => if cfg'.crashed r = true \/ act r = false then cfg.snapDir r else dirFn r
      snapView := fun r =>
        if cfg'.crashed r = true \/ act r = false then cfg.snapView r
        else viewAt T phi R cfg.pos cfg.col r (dirFn r)
      nextCol := cfg.nextCol
      nextMove := cfg.nextMove }
  let cfg2 : Config T Col phi R :=
    { pos := cfg.pos
      col := cfg'.col
      crashed := cfg'.crashed
      phase := fun r => if cfg'.crashed r = true \/ act r = false then cfg.phase r else .move
      snapDir := cfg1.snapDir
      snapView := cfg1.snapView
      nextCol := fun r =>
        if cfg'.crashed r = true \/ act r = false then cfg.nextCol r
        else (alg.decide (cfg1.snapView r)).1
      nextMove := fun r =>
        if cfg'.crashed r = true \/ act r = false then cfg.nextMove r
        else (alg.decide (cfg1.snapView r)).2 }
  let cfg3 : Config T Col phi R :=
    { pos := cfg'.pos
      col := cfg'.col
      crashed := cfg'.crashed
      phase := fun _ => .look
      snapDir := cfg2.snapDir
      snapView := cfg2.snapView
      nextCol := cfg2.nextCol
      nextMove := cfg2.nextMove }
  have hs1 : AsyncStep T alg f act cfg cfg1 := by
    refine AsyncStep.mk h.crashed_mono h.crashed_bound h.act_nonempty ?_
    intro r
    by_cases hskip : cfg'.crashed r = true \/ act r = false
    . rw [ite_eq_left hskip]
      simp [cfg1, hskip]
    . rw [ite_eq_right hskip, (h.all_look r).1]
      simp [cfg1, hskip]
  have hs2 : AsyncStep T alg f act cfg1 cfg2 := by
    refine AsyncStep.mk (fun _ hr => hr) h.crashed_bound h.act_nonempty ?_
    intro r
    by_cases hskip : cfg'.crashed r = true \/ act r = false
    . rw [ite_eq_left hskip]
      have hpos := (h.step_rule r)
      rw [ite_eq_left hskip] at hpos
      simp [cfg1, cfg2, hskip, hpos.2]
    . rw [ite_eq_right hskip]
      have hph1 : cfg1.phase r = .compute := by simp [cfg1, hskip]
      rw [hph1]
      have hc0 : cfg'.crashed r = false := by
        cases hc : cfg'.crashed r <;> simp_all
      have ha0 : act r = true := by
        cases ha : act r <;> simp_all
      have hspec := Classical.choose_spec (hchoice r) hc0 ha0
      simp only [cfg1, cfg2, hskip]
      simpa [dirFn] using hspec.1
  have hs3 : AsyncStep T alg f act cfg2 cfg3 := by
    refine AsyncStep.mk (fun _ hr => hr) h.crashed_bound h.act_nonempty ?_
    intro r
    by_cases hskip : cfg'.crashed r = true \/ act r = false
    . rw [ite_eq_left hskip]
      have hpos := (h.step_rule r)
      rw [ite_eq_left hskip] at hpos
      refine And.intro hpos.1 (And.intro rfl (And.intro ((h.all_look r).1.symm.trans ?_)
        (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))
      simp [cfg2, hskip]
    . rw [ite_eq_right hskip]
      have hph2 : cfg2.phase r = .move := by simp [cfg2, hskip]
      rw [hph2]
      have hc0 : cfg'.crashed r = false := by
        cases hc : cfg'.crashed r <;> simp_all
      have ha0 : act r = true := by
        cases ha : act r <;> simp_all
      have hspec := Classical.choose_spec (hchoice r) hc0 ha0
      refine And.intro ?_ (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))
      simpa [cfg1, cfg2, hskip, dirFn] using hspec.2
  exact Exists.intro cfg1 (Exists.intro cfg2 (Exists.intro cfg3 (And.intro hs1 (And.intro hs2
    (And.intro hs3 (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
      (fun _ => rfl)))))))))))

/-- Execution model selector (`FSYNC`, `SSYNC`, `ASYNC`). -/
inductive ExecModel where
  | fsync
  | ssync
  | async
  deriving DecidableEq, Repr

/-- Fair `FSYNC` execution starting from `cfg0`. -/
structure FairFsyncExec (T : Track) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (alg : Algo Col phi) (f : Nat) (cfg0 : Config T Col phi R) where
  -- Sequence of system configurations.
  cfg : Nat -> Config T Col phi R
  -- Initial configuration equality.
  init : cfg 0 = cfg0
  -- Every transition satisfies `FsyncStep`.
  steps : forall t, FsyncStep T alg f (cfg t) (cfg (t + 1))

/-- Fair `SSYNC` execution starting from `cfg0`. -/
structure FairSsyncExec (T : Track) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (alg : Algo Col phi) (f : Nat) (cfg0 : Config T Col phi R) where
  -- Sequence of system configurations.
  cfg : Nat -> Config T Col phi R
  -- Activation mask chosen at each instant.
  act : Nat -> Fin R -> Bool
  -- Initial configuration equality.
  init : cfg 0 = cfg0
  -- Every transition satisfies `SsyncStep`.
  steps : forall t, SsyncStep T alg f (act t) (cfg t) (cfg (t + 1))
  -- Scheduler fairness: each robot is activated (or crashes) infinitely often.
  fair : forall r t0, exists t, t >= t0 /\ (act t r = true \/ (cfg (t + 1)).crashed r = true)

/-- Fair `ASYNC` execution starting from `cfg0`. -/
structure FairAsyncExec (T : Track) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (alg : Algo Col phi) (f : Nat) (cfg0 : Config T Col phi R) where
  -- Sequence of system configurations.
  cfg : Nat -> Config T Col phi R
  -- Activation mask chosen at each instant.
  act : Nat -> Fin R -> Bool
  -- Initial configuration equality.
  init : cfg 0 = cfg0
  -- Every transition satisfies `AsyncStep`.
  steps : forall t, AsyncStep T alg f (act t) (cfg t) (cfg (t + 1))
  -- Scheduler fairness: each robot is activated (or crashes) infinitely often.
  fair : forall r t0, exists t, t >= t0 /\ (act t r = true \/ (cfg (t + 1)).crashed r = true)

/-- Uniform notion of fair execution parameterized by `ExecModel`. -/
def FairModelExec (T : Track) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (m : ExecModel) (alg : Algo Col phi) (f : Nat) (cfg0 : Config T Col phi R)
    (posAt : Nat -> Fin R -> T.Pos) : Prop :=
  match m with
  | .fsync => exists e : FairFsyncExec T alg f cfg0, forall t, posAt t = (e.cfg t).pos
  | .ssync => exists e : FairSsyncExec T alg f cfg0, forall t, posAt t = (e.cfg t).pos
  | .async => exists e : FairAsyncExec T alg f cfg0, forall t, posAt t = (e.cfg t).pos

/-- **Definition 1 (Perpetual Exploration):** every node is visited by at least one robot
infinitely often. -/
def PerpetualExploration {T : Track} {R : Nat} (posAt : Nat -> Fin R -> T.Pos) : Prop :=
  forall (v : T.Pos) (t0 : Nat), exists t, t >= t0 /\ exists r : Fin R, posAt t r = v

/-- An algorithm solves perpetual exploration from `cfg0` in model `m` with `<= f` crashes
if every fair execution from `cfg0` achieves perpetual exploration. -/
def SolvesFrom (T : Track) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (m : ExecModel) (alg : Algo Col phi) (f : Nat) (cfg0 : Config T Col phi R) : Prop :=
  (forall r, cfg0.crashed r = false) /\
  (forall r, cfg0.phase r = .look) /\
  forall posAt, FairModelExec T m alg f cfg0 posAt -> PerpetualExploration posAt

/-- Finite-visit bound on the infinite line (`Int`): at most `B` distinct nodes are ever
occupied across all instants `t` and robots `r`. -/
def BoundedVisitedLine {R : Nat} (B : Nat) (posAt : Nat -> Fin R -> Int) : Prop :=
  exists nodes : List Int, nodes.length <= B /\ forall t r, MemL (posAt t r) nodes

private structure SsyncBlock (T : Track) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (alg : Algo Col phi) (f : Nat) (act : Fin R -> Bool)
    (pStart pNext : Fin R -> T.Pos) (cStart cNext : Fin R -> Col)
    (crStart crNext : Fin R -> Bool) where
  s0 : Config T Col phi R
  s1 : Config T Col phi R
  s2 : Config T Col phi R
  s3 : Config T Col phi R
  hs0_pos : s0.pos = pStart
  hs0_col : s0.col = cStart
  hs0_cr : s0.crashed = crStart
  hs0_ph : forall r, s0.phase r = .look
  step1 : AsyncStep T alg f act s0 s1
  step2 : AsyncStep T alg f act s1 s2
  step3 : AsyncStep T alg f act s2 s3
  hs1_pos : s1.pos = pStart
  hs2_pos : s2.pos = pStart
  hs3_pos : s3.pos = pNext
  hs3_col : s3.col = cNext
  hs3_cr : s3.crashed = crNext
  hs3_ph : forall r, s3.phase r = .look

private noncomputable def buildSsyncBlockAux {T : Track} {Col : Type} [DecidableEq Col]
    {phi R : Nat} {alg : Algo Col phi} {f : Nat} {cfg0 : Config T Col phi R}
    (e : FairSsyncExec T alg f cfg0) (t : Nat) (cur : Config T Col phi R)
    (hpos : cur.pos = (e.cfg t).pos) (hcol : cur.col = (e.cfg t).col)
    (hcr : cur.crashed = (e.cfg t).crashed) (hph : forall r, cur.phase r = .look) :
    SsyncBlock T alg f (e.act t) (e.cfg t).pos (e.cfg (t + 1)).pos
      (e.cfg t).col (e.cfg (t + 1)).col (e.cfg t).crashed (e.cfg (t + 1)).crashed :=
  let hs : SsyncStep T alg f (e.act t) cur (e.cfg (t + 1)) := by
    have orig := e.steps t
    refine SsyncStep.mk (fun r => And.intro (hph r) (orig.all_look r).2)
      ?_ orig.crashed_bound orig.act_nonempty ?_
    . intro r hr
      rw [hcr] at hr
      exact orig.crashed_mono r hr
    . intro r
      have hrule := orig.step_rule r
      rw [hpos, hcol]
      exact hrule
  let hex := ssync_to_async hs
  let c1 := Classical.choose hex
  have h1 := Classical.choose_spec hex
  let c2 := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let c3 := Classical.choose h2
  have h3 := Classical.choose_spec h2
  { s0 := cur
    s1 := c1
    s2 := c2
    s3 := c3
    hs0_pos := hpos
    hs0_col := hcol
    hs0_cr := hcr
    hs0_ph := hph
    step1 := h3.1
    step2 := h3.2.1
    step3 := h3.2.2.1
    hs1_pos := h3.2.2.2.1.trans hpos
    hs2_pos := h3.2.2.2.2.1.trans hpos
    hs3_pos := h3.2.2.2.2.2.1
    hs3_col := h3.2.2.2.2.2.2.1
    hs3_cr := h3.2.2.2.2.2.2.2.1
    hs3_ph := h3.2.2.2.2.2.2.2.2 }

private noncomputable def ssyncBlockSeq {T : Track} {Col : Type} [DecidableEq Col]
    {phi R : Nat} {alg : Algo Col phi} {f : Nat} {cfg0 : Config T Col phi R}
    (e : FairSsyncExec T alg f cfg0) :
    (t : Nat) -> SsyncBlock T alg f (e.act t) (e.cfg t).pos (e.cfg (t + 1)).pos
      (e.cfg t).col (e.cfg (t + 1)).col (e.cfg t).crashed (e.cfg (t + 1)).crashed
  | 0 =>
    buildSsyncBlockAux e 0 cfg0
      (by rw [e.init]) (by rw [e.init]) (by rw [e.init])
      (fun r => by have h0 := ((e.steps 0).all_look r).1; rw [e.init] at h0; exact h0)
  | t + 1 =>
    let prev := ssyncBlockSeq e t
    buildSsyncBlockAux e (t + 1) prev.s3 prev.hs3_pos prev.hs3_col prev.hs3_cr prev.hs3_ph

/-- Lifts any fair `SSYNC` execution to a fair `ASYNC` execution visiting the exact same
positions (`3 * t`, `3 * t + 1`, `3 * t + 2` all agree with `(e.cfg t).pos`). -/
theorem fairSsync_to_fairAsync {T : Track} {Col : Type} [DecidableEq Col] {phi R : Nat}
    {alg : Algo Col phi} {f : Nat} {cfg0 : Config T Col phi R}
    (e : FairSsyncExec T alg f cfg0) :
    exists ea : FairAsyncExec T alg f cfg0,
      forall t,
        (ea.cfg (3 * t)).pos = (e.cfg t).pos /\
        (ea.cfg (3 * t + 1)).pos = (e.cfg t).pos /\
        (ea.cfg (3 * t + 2)).pos = (e.cfg t).pos := by
  let seq : Nat -> Config T Col phi R := fun k =>
    match k % 3 with
    | 0 => (ssyncBlockSeq e (k / 3)).s0
    | 1 => (ssyncBlockSeq e (k / 3)).s1
    | _ => (ssyncBlockSeq e (k / 3)).s2
  let actSeq : Nat -> Fin R -> Bool := fun k => e.act (k / 3)
  have hseq_init : seq 0 = cfg0 := by
    simp [seq, ssyncBlockSeq, buildSsyncBlockAux]
  have hseq_steps : forall k, AsyncStep T alg f (actSeq k) (seq k) (seq (k + 1)) := by
    intro k
    have hrem : k % 3 = 0 \/ k % 3 = 1 \/ k % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    . have hq1 : (k + 1) / 3 = k / 3 := by omega
      have hq2 : (k + 1) % 3 = 1 := by omega
      simp only [seq, actSeq]
      rw [h0, hq1, hq2]
      exact (ssyncBlockSeq e (k / 3)).step1
    . have hq1 : (k + 1) / 3 = k / 3 := by omega
      have hq2 : (k + 1) % 3 = 2 := by omega
      simp only [seq, actSeq]
      rw [h1, hq1, hq2]
      exact (ssyncBlockSeq e (k / 3)).step2
    . have hq1 : (k + 1) / 3 = k / 3 + 1 := by omega
      have hq2 : (k + 1) % 3 = 0 := by omega
      simp only [seq, actSeq]
      rw [h2, hq1, hq2]
      exact (ssyncBlockSeq e (k / 3)).step3
  have hseq_fair : forall r t0, exists k, k >= t0 /\
      (actSeq k r = true \/ (seq (k + 1)).crashed r = true) := by
    intro r t0
    cases e.fair r t0 with
    | intro t hfair =>
      refine Exists.intro (3 * t + 2) (And.intro (by omega) ?_)
      have hq1 : (3 * t + 2) / 3 = t := by omega
      have hq2 : (3 * t + 2 + 1) / 3 = t + 1 := by omega
      have hq3 : (3 * t + 2 + 1) % 3 = 0 := by omega
      simp only [actSeq, seq]
      rw [hq1, hq2, hq3]
      cases hfair.2 with
      | inl ha => exact Or.inl ha
      | inr hcr =>
        right
        change (ssyncBlockSeq e (t + 1)).s0.crashed r = true
        rw [(ssyncBlockSeq e (t + 1)).hs0_cr]
        exact hcr
  refine Exists.intro (FairAsyncExec.mk seq actSeq hseq_init hseq_steps hseq_fair) ?_
  intro t
  have h0a : (3 * t) / 3 = t := by omega
  have h0b : (3 * t) % 3 = 0 := by omega
  have h1a : (3 * t + 1) / 3 = t := by omega
  have h1b : (3 * t + 1) % 3 = 1 := by omega
  have h2a : (3 * t + 2) / 3 = t := by omega
  have h2b : (3 * t + 2) % 3 = 2 := by omega
  refine And.intro ?_ (And.intro ?_ ?_)
  . simp only [seq]; rw [h0a, h0b]; exact (ssyncBlockSeq e t).hs0_pos
  . simp only [seq]; rw [h1a, h1b]; exact (ssyncBlockSeq e t).hs1_pos
  . simp only [seq]; rw [h2a, h2b]; exact (ssyncBlockSeq e t).hs2_pos

/-- Constructive one-step transition builder for `FSYNC` and `SSYNC` executions. -/
def buildSyncStep {T : Track} {Col : Type} [DecidableEq Col] {phi R : Nat}
    (alg : Algo Col phi) (f : Nat) (cfg : Config T Col phi R)
    (cr' : Fin R -> Bool) (act : Fin R -> Bool) (symDir : Fin R -> Bool)
    (hph : forall r, cfg.phase r = .look)
    (hmono : forall r, cfg.crashed r = true -> cr' r = true)
    (hbound : numCrashedAux cr' R (Nat.le_refl R) <= f)
    (hne : (exists r, cr' r = false) -> exists r, cr' r = false /\ act r = true) :
    { cfg' : Config T Col phi R // SsyncStep T alg f act cfg cfg' /\
      cfg'.crashed = cr' /\ (forall r, cfg'.phase r = .look) } :=
  let nextPos : Fin R -> T.Pos := fun r =>
    if cr' r = true \/ act r = false then cfg.pos r
    else
      let v := viewAt T phi R cfg.pos cfg.col r true
      match (alg.decide v).2 with
      | .stay => cfg.pos r
      | .fwd =>
        if isSymView T phi R cfg.pos cfg.col r true then T.move (cfg.pos r) (symDir r)
        else T.move (cfg.pos r) true
      | .bwd =>
        if isSymView T phi R cfg.pos cfg.col r true then T.move (cfg.pos r) (symDir r)
        else T.move (cfg.pos r) false
  let nextCol : Fin R -> Col := fun r =>
    if cr' r = true \/ act r = false then cfg.col r
    else (alg.decide (viewAt T phi R cfg.pos cfg.col r true)).1
  let cfg' : Config T Col phi R :=
    { pos := nextPos
      col := nextCol
      crashed := cr'
      phase := fun _ => .look
      snapDir := cfg.snapDir
      snapView := cfg.snapView
      nextCol := cfg.nextCol
      nextMove := cfg.nextMove }
  have hstep : SsyncStep T alg f act cfg cfg' := by
    refine SsyncStep.mk (fun r => And.intro (hph r) rfl)
      hmono hbound hne ?_
    intro r
    by_cases hskip : cr' r = true \/ act r = false
    . dsimp only [cfg']
      rw [ite_eq_left hskip]
      dsimp only [nextPos, nextCol]
      rw [ite_eq_left hskip, ite_eq_left hskip]
      exact And.intro rfl rfl
    . dsimp only [cfg']
      rw [ite_eq_right hskip]
      refine Exists.intro true (And.intro ?_ ?_)
      . dsimp only [nextCol]
        rw [ite_eq_right hskip]
      . dsimp only [nextPos]
        rw [ite_eq_right hskip]
        cases hdec : (alg.decide (viewAt T phi R cfg.pos cfg.col r true)).2 with
        | stay => rfl
        | fwd =>
          simp only [MoveOutcome]
          by_cases hsym : isSymView T phi R cfg.pos cfg.col r true = true
          . rw [ite_eq_left hsym]
            exact Or.inl (And.intro ((isSymView_iff T phi R cfg.pos cfg.col r true).mp hsym)
              (Exists.intro (symDir r) rfl))
          . rw [ite_eq_right hsym]
            have hnsym : Not ((viewAt T phi R cfg.pos cfg.col r true).left =
                (viewAt T phi R cfg.pos cfg.col r true).right) := fun heq =>
              hsym ((isSymView_iff T phi R cfg.pos cfg.col r true).mpr heq)
            exact Or.inr (And.intro hnsym rfl)
        | bwd =>
          simp only [MoveOutcome]
          by_cases hsym : isSymView T phi R cfg.pos cfg.col r true = true
          . rw [ite_eq_left hsym]
            exact Or.inl (And.intro ((isSymView_iff T phi R cfg.pos cfg.col r true).mp hsym)
              (Exists.intro (symDir r) rfl))
          . rw [ite_eq_right hsym]
            have hnsym : Not ((viewAt T phi R cfg.pos cfg.col r true).left =
                (viewAt T phi R cfg.pos cfg.col r true).right) := fun heq =>
              hsym ((isSymView_iff T phi R cfg.pos cfg.col r true).mpr heq)
            exact Or.inr (And.intro hnsym rfl)
  Subtype.mk cfg' (And.intro hstep (And.intro rfl (fun _ => rfl)))

/-- Position of a skipped robot under `buildSyncStep`. -/
theorem buildSyncStep_pos_skip {T : Track} {Col : Type} [DecidableEq Col] {phi R : Nat}
    {alg : Algo Col phi} {f : Nat} {cfg : Config T Col phi R}
    {cr' : Fin R -> Bool} {act : Fin R -> Bool} {symDir : Fin R -> Bool}
    {hph : forall r, cfg.phase r = .look}
    {hmono : forall r, cfg.crashed r = true -> cr' r = true}
    {hbound : numCrashedAux cr' R (Nat.le_refl R) <= f}
    {hne : (exists r, cr' r = false) -> exists r, cr' r = false /\ act r = true}
    (r : Fin R) (hskip : cr' r = true \/ act r = false) :
    (buildSyncStep alg f cfg cr' act symDir hph hmono hbound hne).1.pos r = cfg.pos r := by
  dsimp only [buildSyncStep]
  exact ite_eq_left hskip

/-- Position of an active robot with symmetric view under `buildSyncStep`. -/
theorem buildSyncStep_pos_sym {T : Track} {Col : Type} [DecidableEq Col] {phi R : Nat}
    {alg : Algo Col phi} {f : Nat} {cfg : Config T Col phi R}
    {cr' : Fin R -> Bool} {act : Fin R -> Bool} {symDir : Fin R -> Bool}
    {hph : forall r, cfg.phase r = .look}
    {hmono : forall r, cfg.crashed r = true -> cr' r = true}
    {hbound : numCrashedAux cr' R (Nat.le_refl R) <= f}
    {hne : (exists r, cr' r = false) -> exists r, cr' r = false /\ act r = true}
    (r : Fin R) (hcr : cr' r = false) (ha : act r = true)
    (hsym : (viewAt T phi R cfg.pos cfg.col r true).IsSymmetric) :
    (buildSyncStep alg f cfg cr' act symDir hph hmono hbound hne).1.pos r =
      match (alg.decide (viewAt T phi R cfg.pos cfg.col r true)).2 with
      | .stay => cfg.pos r
      | .fwd => T.move (cfg.pos r) (symDir r)
      | .bwd => T.move (cfg.pos r) (symDir r) := by
  have hkeep : Not (cr' r = true \/ act r = false) := by
    intro h; cases h with
    | inl h1 => rw [h1] at hcr; cases hcr
    | inr h2 => rw [h2] at ha; cases ha
  have hs : isSymView T phi R cfg.pos cfg.col r true = true :=
    (isSymView_iff T phi R cfg.pos cfg.col r true).mpr hsym
  dsimp only [buildSyncStep]
  rw [ite_eq_right hkeep]
  cases (alg.decide (viewAt T phi R cfg.pos cfg.col r true)).2 <;> simp [hs]

/-- Position of an active robot with asymmetric view under `buildSyncStep`. -/
theorem buildSyncStep_pos_asym {T : Track} {Col : Type} [DecidableEq Col] {phi R : Nat}
    {alg : Algo Col phi} {f : Nat} {cfg : Config T Col phi R}
    {cr' : Fin R -> Bool} {act : Fin R -> Bool} {symDir : Fin R -> Bool}
    {hph : forall r, cfg.phase r = .look}
    {hmono : forall r, cfg.crashed r = true -> cr' r = true}
    {hbound : numCrashedAux cr' R (Nat.le_refl R) <= f}
    {hne : (exists r, cr' r = false) -> exists r, cr' r = false /\ act r = true}
    (r : Fin R) (hcr : cr' r = false) (ha : act r = true)
    (hasym : Not (viewAt T phi R cfg.pos cfg.col r true).IsSymmetric) :
    (buildSyncStep alg f cfg cr' act symDir hph hmono hbound hne).1.pos r =
      match (alg.decide (viewAt T phi R cfg.pos cfg.col r true)).2 with
      | .stay => cfg.pos r
      | .fwd => T.move (cfg.pos r) true
      | .bwd => T.move (cfg.pos r) false := by
  have hkeep : Not (cr' r = true \/ act r = false) := by
    intro h; cases h with
    | inl h1 => rw [h1] at hcr; cases hcr
    | inr h2 => rw [h2] at ha; cases ha
  have hns : Not (isSymView T phi R cfg.pos cfg.col r true = true) := fun ht =>
    hasym ((isSymView_iff T phi R cfg.pos cfg.col r true).mp ht)
  dsimp only [buildSyncStep]
  rw [ite_eq_right hkeep]
  have hns_f : isSymView T phi R cfg.pos cfg.col r true = false := by
    cases hb : isSymView T phi R cfg.pos cfg.col r true
    . rfl
    . exact absurd hb hns
  cases (alg.decide (viewAt T phi R cfg.pos cfg.col r true)).2 <;> simp [hns_f]

/-- If no robot occupies `p`, then `countAt` at `p` is `0`. -/
private theorem countAt_eq_zero_of_ne {Pos : Type} {Col : Type} [DecidableEq Pos] [DecidableEq Col]
    {R : Nat} (pos : Fin R -> Pos) (col : Fin R -> Col) (p : Pos) (c : Col)
    (hnone : forall i : Fin R, Not (pos i = p)) : countAt R pos col p c = 0 := by
  suffices h : forall (k : Nat) (hk : k <= R), countAtAux R pos col p c k hk = 0 from
    h R (Nat.le_refl R)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [countAtAux]
    have hnot : Not (pos (Fin.mk k hk) = p /\ col (Fin.mk k hk) = c) := fun h =>
      hnone (Fin.mk k hk) h.1
    rw [ite_eq_right hnot]
    exact ih (Nat.le_of_succ_le hk)

/-- A robot whose distance-`phi` neighborhood contains zero robots on either side has a
symmetric view. -/
theorem viewAt_sym_of_empty_nbrs {Col : Type} [DecidableEq Col] (T : Track) (phi R : Nat)
    (pos : Fin R -> T.Pos) (col : Fin R -> Col) (r : Fin R) (dir : Bool)
    (hL : forall j : Fin phi, forall i : Fin R, Not (pos i = walk T (pos r) (!dir) (j.val + 1)))
    (hR : forall j : Fin phi, forall i : Fin R, Not (pos i = walk T (pos r) dir (j.val + 1))) :
    (viewAt T phi R pos col r dir).IsSymmetric := by
  funext j c
  simp only [viewAt]
  rw [countAt_eq_zero_of_ne pos col _ c (hL j), countAt_eq_zero_of_ne pos col _ c (hR j)]

/-! ## Section 5: Base Impossibility Theorems (`Theorem 2`, `Lemma 12`, `Lemma 13`) -/

/-- `allFin n` is duplicate-free. -/
private theorem noDup_allFin (n : Nat) : NoDup (allFin n) := by
  have hlt : forall (j : Nat) (hj : j <= n) (x : Fin n),
      MemL x (allFinAux j n hj) -> x.val < j := by
    intro j
    induction j with
    | zero => intro _ x hx; cases hx
    | succ j ihj =>
      intro hj x hx
      simp only [allFinAux] at hx
      cases List.mem_cons.mp hx with
      | inl hxe => rw [hxe]; exact Nat.lt_succ_self j
      | inr hxs => exact Nat.lt_trans (ihj (Nat.le_of_succ_le hj) x hxs) (Nat.lt_succ_self j)
  have hnd : forall (m : Nat) (hm : m <= n), NoDup (allFinAux m n hm) := by
    intro m
    induction m with
    | zero => intro _; exact NoDup.nil
    | succ m ihm =>
      intro hm
      refine NoDup.cons (fun hm' => ?_) (ihm (Nat.le_of_succ_le hm))
      have hb := hlt m (Nat.le_of_succ_le hm) (Fin.mk m hm) hm'
      exact Nat.lt_irrefl m hb
  exact hnd n (Nat.le_refl n)

/-- Auxiliary: `numCrashedAux` of `decide (Not (r = rc))` is at most `R - 1`. -/
private theorem numCrashed_ne_le {R : Nat} (rc : Fin R) :
    forall (k : Nat) (hk : k <= R),
      numCrashedAux (fun r => decide (Not (r = rc))) k hk <=
        if rc.val < k then k - 1 else k := by
  intro k
  induction k with
  | zero => intro _; simp [numCrashedAux]
  | succ k ih =>
    intro hk
    simp only [numCrashedAux]
    by_cases heq : k = rc.val
    . have hfalse : Not (decide (Not (Fin.mk k hk = rc)) = true) := fun h =>
        of_decide_eq_true h (Fin.ext heq)
      rw [ite_eq_right hfalse]
      have h1 : rc.val < k + 1 := by omega
      have h2 : Not (rc.val < k) := by omega
      have ih' := ih (Nat.le_of_succ_le hk)
      rw [ite_eq_right h2] at ih'
      rw [ite_eq_left h1]
      omega
    . have htrue : decide (Not (Fin.mk k hk = rc)) = true :=
        decide_eq_true (fun h => heq (congrArg Fin.val h))
      rw [ite_eq_left htrue]
      have ih' := ih (Nat.le_of_succ_le hk)
      by_cases hlt : rc.val < k
      . have hlt1 : rc.val < k + 1 := by omega
        rw [ite_eq_left hlt] at ih'
        rw [ite_eq_left hlt1]
        omega
      . have hlt1 : Not (rc.val < k + 1) := by omega
        rw [ite_eq_right hlt] at ih'
        rw [ite_eq_right hlt1]
        omega

/-- Finding a block `k < f + 1` of size `B` in `Fin n` free of a list of at most `f` positions. -/
private theorem exists_free_block {n B f : Nat} (_hB : 0 < B) (_hbig : (f + 1) * B <= n)
    (bad : List (Fin n)) (hlen : bad.length <= f) :
    exists k : Fin (f + 1), forall p, MemL p bad ->
      Not (k.val * B <= p.val /\ p.val < (k.val + 1) * B) := by
  let blocks : List (Fin (f + 1)) := bad.filterMap fun p =>
    if h : p.val / B < f + 1 then some (Fin.mk (p.val / B) h) else none
  have hblocks_len : blocks.length <= f :=
    Nat.le_trans (List.length_filterMap_le _ _) hlen
  have hex : exists k : Fin (f + 1), NotMemL k (dedup blocks) := by
    cases hfind : (allFin (f + 1)).find? (fun k => !decide (MemL k (dedup blocks))) with
    | some k =>
      have hk := List.find?_some hfind
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
      exact Exists.intro k hk
    | none =>
      have hnone : forall k : Fin (f + 1), MemL k (dedup blocks) := by
        intro k
        have hk := List.find?_eq_none.mp hfind k (mem_allFin k)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
        by_cases hm : MemL k (dedup blocks)
        . exact hm
        . exact absurd hm hk
      have hle := noDup_length_le (allFin (f + 1)) (dedup blocks) (noDup_allFin (f + 1))
        (fun z _ => hnone z)
      rw [length_allFin] at hle
      have hdl := length_dedup_le blocks
      omega
  cases hex with
  | intro k hk =>
    refine Exists.intro k (fun p hp hrange => ?_)
    have hdiv : p.val / B = k.val := Nat.div_eq_of_lt_le hrange.1 (by omega)
    have hlt : p.val / B < f + 1 := by rw [hdiv]; exact k.isLt
    have hmem_blocks : MemL k blocks := by
      refine List.mem_filterMap.mpr (Exists.intro p (And.intro hp ?_))
      rw [dite_eq_left hlt]
      congr 1
      exact Fin.ext hdiv
    exact hk ((mem_dedup_iff blocks k).mpr hmem_blocks)

/-- **Theorem 2:** In `FSYNC` (and `SSYNC`/`ASYNC`), fewer than `f + 2` robots cannot achieve
perpetual exploration on sufficiently large rings (`n >= (f + 1) * (2 * phi + 3)` and `n >= 3`,
`1 <= phi`) when at most `f` robots crash. -/
theorem thm2_fsync_impossibility (n phi R f : Nat) (hn : 3 <= n) (hphi : 1 <= phi)
    (hbig : (f + 1) * (2 * phi + 3) <= n) (hR : R < f + 2)
    {Col : Type} [DecidableEq Col] (alg : Algo Col phi)
    (cfg0 : Config (ringTrack n (by omega)) Col phi R) :
    Not (SolvesFrom (ringTrack n (by omega)) .fsync alg f cfg0) := by
  intro hsol
  have hnc0 := hsol.1
  have hph0 := hsol.2.1
  have hperp := hsol.2.2
  let T := ringTrack n (by omega)
  by_cases hR0 : R = 0
  . subst hR0
    let ex : FairFsyncExec T alg f cfg0 :=
      { cfg := fun _ => cfg0
        init := rfl
        steps := fun _ =>
          SsyncStep.mk (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
            (by simp [numCrashed, numCrashedAux]) (fun h => Fin.elim0 h.choose)
            (fun r => Fin.elim0 r) }
    have hp := hperp (fun t => (ex.cfg t).pos) (Exists.intro ex (fun _ => rfl))
    cases hp (Fin.mk 0 (by omega)) 0 with
    | intro _ ht => exact Fin.elim0 ht.2.choose
  . have hRpos : 0 < R := Nat.pos_of_ne_zero hR0
    let rc : Fin R := Fin.mk 0 hRpos
    let cr1 : Fin R -> Bool := fun r => decide (Not (r = rc))
    have hcr_bound : numCrashedAux cr1 R (Nat.le_refl R) <= f := by
      change numCrashedAux (fun r => decide (Not (r = rc))) R (Nat.le_refl R) <= f
      have h1 := numCrashed_ne_le rc R (Nat.le_refl R)
      rw [ite_eq_left rc.isLt] at h1
      omega
    have hne1 : (exists r, cr1 r = false) -> exists r, cr1 r = false /\ true = true :=
      fun _ => Exists.intro rc (And.intro (by simp [cr1]) rfl)
    have step1 := buildSyncStep alg f cfg0 cr1 (fun _ => true) (fun _ => true) hph0
      (fun r h => by rw [hnc0 r] at h; cases h) hcr_bound hne1
    let cfg1 := step1.1
    let badList : List (Fin n) :=
      ((allFin R).filter fun r => decide (Not (r = rc))).map cfg1.pos
    have hbad_len : badList.length <= f := by
      have hnd : NoDup ((allFin R).filter fun r => decide (Not (r = rc))) := by
        have filter_nd : forall (p : Fin R -> Bool) (xs : List (Fin R)),
            NoDup xs -> NoDup (xs.filter p) := by
          intro p xs h
          induction h with
          | nil => exact NoDup.nil
          | @cons x xs hnot _ ih =>
            simp only [List.filter_cons]
            cases p x with
            | true => exact NoDup.cons (fun hm => hnot (List.mem_filter.mp hm).1) ih
            | false => exact ih
        exact filter_nd _ _ (noDup_allFin R)
      have hdrop : NotMemL rc ((allFin R).filter fun r => decide (Not (r = rc))) := by
        intro hm
        have h2 := (List.mem_filter.mp hm).2
        simp at h2
      have hle := noDup_length_le ((allFin R).filter fun r => decide (Not (r = rc)))
        (eraseOne rc (allFin R)) hnd (fun z hz =>
          mem_eraseOne_ne (fun heq => by subst heq; exact hdrop hz) (List.mem_filter.mp hz).1)
      have hlen_er := length_eraseOne_of_mem (mem_allFin rc)
      rw [length_allFin] at hlen_er
      rw [List.length_map]
      omega
    cases exists_free_block (by omega : 0 < 2 * phi + 3) hbig badList hbad_len with
    | intro blk hblk =>
    have hblk_mul : (blk.val + 1) * (2 * phi + 3) = blk.val * (2 * phi + 3) + (2 * phi + 3) :=
      Nat.succ_mul _ _
    have hblk_bound : (blk.val + 1) * (2 * phi + 3) <= n :=
      Nat.le_trans (Nat.mul_le_mul_right _ blk.isLt) hbig
    have hblk_free : forall r, Not (r = rc) ->
        Not (blk.val * (2 * phi + 3) <= (cfg1.pos r).val /\
          (cfg1.pos r).val < (blk.val + 1) * (2 * phi + 3)) := by
      intro r hne
      have hmem : MemL (cfg1.pos r) badList :=
        List.mem_map_of_mem (List.mem_filter.mpr (And.intro (mem_allFin r) (decide_eq_true hne)))
      exact hblk (cfg1.pos r) hmem
    let vMid : Fin n := Fin.mk (blk.val * (2 * phi + 3) + phi + 1) (by omega)
    let vNext : Fin n := Fin.mk (blk.val * (2 * phi + 3) + phi + 2) (by omega)
    let vOut : Fin n := Fin.mk (blk.val * (2 * phi + 3)) (by omega)
    have hvM : vMid.val = blk.val * (2 * phi + 3) + phi + 1 := rfl
    have hvN : vNext.val = blk.val * (2 * phi + 3) + phi + 2 := rfl
    have hvO : vOut.val = blk.val * (2 * phi + 3) := rfl
    have hvnext_fwd : T.move vMid true = vNext := by
      apply Fin.ext
      change (vMid.val + 1) % n = vNext.val
      have hsum : vMid.val + 1 = vNext.val := rfl
      rw [hsum, Nat.mod_eq_of_lt (by omega)]
    have hvnext_bwd : T.move vNext false = vMid := by
      rw [<- hvnext_fwd]
      exact T.move_true_false vMid
    let tailStep (prev : Config T Col phi R)
        (hcrp : prev.crashed = cr1) (hphp : forall r, prev.phase r = .look) :=
      buildSyncStep alg f prev cr1 (fun _ => true)
        (fun r => decide (prev.pos r = vMid)) hphp
        (fun r h => by rw [hcrp] at h; exact h) hcr_bound hne1
    let tailCfg : Nat ->
        { c : Config T Col phi R // c.crashed = cr1 /\ (forall r, c.phase r = .look) /\
          (forall r, Not (r = rc) -> c.pos r = cfg1.pos r) } :=
      Nat.rec
        (Subtype.mk cfg1 (And.intro step1.2.2.1 (And.intro step1.2.2.2 (fun _ _ => rfl))))
        (fun _ prev =>
          let next := tailStep prev.1 prev.2.1 prev.2.2.1
          Subtype.mk next.1 (And.intro next.2.2.1 (And.intro next.2.2.2 (fun r hne => by
            rw [buildSyncStep_pos_skip r (Or.inl (decide_eq_true hne))]
            exact prev.2.2.2 r hne))))
    let seq : Nat -> Config T Col phi R := fun t =>
      match t with
      | 0 => cfg0
      | k + 1 => (tailCfg k).1
    have hsteps : forall t, FsyncStep T alg f (seq t) (seq (t + 1)) := by
      intro t
      cases t with
      | zero => exact step1.2.1
      | succ k =>
        exact (tailStep (tailCfg k).1 (tailCfg k).2.1 (tailCfg k).2.2.1).2.1
    have hp := hperp (fun t => (seq t).pos)
      (Exists.intro (FairFsyncExec.mk seq rfl hsteps) (fun _ => rfl))
    have sym_in_mid_next : forall k,
        ((tailCfg k).1.pos rc = vMid \/ (tailCfg k).1.pos rc = vNext) ->
        (viewAt T phi R (tailCfg k).1.pos (tailCfg k).1.col rc true).IsSymmetric := by
      intro k hrc_pos
      apply viewAt_sym_of_empty_nbrs
      . intro j i hi
        have hlt_j : j.val + 1 <= phi := j.isLt
        have hw_false : forall (v : Fin n), v = vMid \/ v = vNext ->
            (walk T v false (j.val + 1)).val = v.val - (j.val + 1) := by
          intro v hv
          have hsub_le : j.val + 1 <= v.val := by
            rcases hv with rfl | rfl
            . rw [hvM]; omega
            . rw [hvN]; omega
          have hw := ringWalk_false n (by omega) v (j.val + 1)
          have hmodj : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          change (walk (ringTrack n (by omega)) v false (j.val + 1)).val = _
          rw [hw, hmodj]
          have h1 : v.val + (n - (j.val + 1)) = n + (v.val - (j.val + 1)) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hval : (walk T ((tailCfg k).1.pos rc) (!true) (j.val + 1)).val =
            ((tailCfg k).1.pos rc).val - (j.val + 1) :=
          hw_false ((tailCfg k).1.pos rc) hrc_pos
        by_cases hirc : i = rc
        . rw [hirc] at hi
          have hveq := congrArg Fin.val hi
          rw [hval] at hveq
          rcases hrc_pos with h1 | h1 <;> rw [h1] at hveq
          . rw [hvM] at hveq; omega
          . rw [hvN] at hveq; omega
        . rw [(tailCfg k).2.2.2 i hirc] at hi
          have hveq := congrArg Fin.val hi
          rw [hval] at hveq
          rcases hrc_pos with h1 | h1 <;> rw [h1] at hveq
          . exact hblk_free i hirc (And.intro (by rw [hveq, hvM]; omega) (by rw [hveq, hvM]; omega))
          . exact hblk_free i hirc (And.intro (by rw [hveq, hvN]; omega) (by rw [hveq, hvN]; omega))
      . intro j i hi
        have hlt_j : j.val + 1 <= phi := j.isLt
        have hw_true : forall (v : Fin n), v = vMid \/ v = vNext ->
            (walk T v true (j.val + 1)).val = v.val + (j.val + 1) := by
          intro v hv
          have hw := ringWalk_true n (by omega) v (j.val + 1)
          have hlt_s : v.val + (j.val + 1) < n := by
            rcases hv with rfl | rfl
            . rw [hvM]; omega
            . rw [hvN]; omega
          change (walk (ringTrack n (by omega)) v true (j.val + 1)).val = _
          rw [hw, Nat.mod_eq_of_lt hlt_s]
        have hval : (walk T ((tailCfg k).1.pos rc) true (j.val + 1)).val =
            ((tailCfg k).1.pos rc).val + (j.val + 1) :=
          hw_true ((tailCfg k).1.pos rc) hrc_pos
        by_cases hirc : i = rc
        . rw [hirc] at hi
          have hveq := congrArg Fin.val hi
          rw [hval] at hveq
          rcases hrc_pos with h1 | h1 <;> rw [h1] at hveq
          . rw [hvM] at hveq; omega
          . rw [hvN] at hveq; omega
        . rw [(tailCfg k).2.2.2 i hirc] at hi
          have hveq := congrArg Fin.val hi
          rw [hval] at hveq
          rcases hrc_pos with h1 | h1 <;> rw [h1] at hveq
          . exact hblk_free i hirc (And.intro (by rw [hveq, hvM]; omega) (by rw [hveq, hvM]; omega))
          . exact hblk_free i hirc (And.intro (by rw [hveq, hvN]; omega) (by rw [hveq, hvN]; omega))
    have htrap : forall k, ((tailCfg k).1.pos rc = vMid \/ (tailCfg k).1.pos rc = vNext) ->
        ((tailCfg (k + 1)).1.pos rc = vMid \/ (tailCfg (k + 1)).1.pos rc = vNext) := by
      intro k hk
      have hsym := sym_in_mid_next k hk
      have hcr_rc : cr1 rc = false := by simp [cr1]
      change (tailStep (tailCfg k).1 (tailCfg k).2.1 (tailCfg k).2.2.1).1.pos rc = vMid \/ _
      rw [buildSyncStep_pos_sym rc hcr_rc rfl hsym]
      rcases hk with hmid | hnxt
      . have hdec : decide ((tailCfg k).1.pos rc = vMid) = true := decide_eq_true hmid
        cases (alg.decide (viewAt T phi R (tailCfg k).1.pos (tailCfg k).1.col rc true)).2 with
        | stay => exact Or.inl hmid
        | fwd => right; rw [hdec, hmid, hvnext_fwd]
        | bwd => right; rw [hdec, hmid, hvnext_fwd]
      . have hne : Not (vNext = vMid) := by
          intro h; have hv := congrArg Fin.val h; rw [hvM, hvN] at hv; omega
        have hdec : decide ((tailCfg k).1.pos rc = vMid) = false := by
          rw [hnxt]; exact decide_eq_false hne
        cases (alg.decide (viewAt T phi R (tailCfg k).1.pos (tailCfg k).1.col rc true)).2 with
        | stay => exact Or.inr hnxt
        | fwd => left; rw [hdec, hnxt, hvnext_bwd]
        | bwd => left; rw [hdec, hnxt, hvnext_bwd]
    cases hp vMid 1 with
    | intro t1 h1 =>
      have ht1 := h1.1
      cases h1.2 with
      | intro r1 hr1 =>
        have hk1_ex : exists k1, t1 = k1 + 1 := Exists.intro (t1 - 1) (by omega)
        cases hk1_ex with
        | intro k1 hk1 =>
          subst hk1
          change (tailCfg k1).1.pos r1 = vMid at hr1
          have hr1_rc : r1 = rc := by
            by_cases h : r1 = rc
            . exact h
            . exfalso
              rw [(tailCfg k1).2.2.2 r1 h] at hr1
              exact hblk_free r1 h (And.intro (by rw [hr1, hvM]; omega) (by rw [hr1, hvM]; omega))
          rw [hr1_rc] at hr1
          have htrap_all : forall j,
              (tailCfg (k1 + j)).1.pos rc = vMid \/ (tailCfg (k1 + j)).1.pos rc = vNext := by
            intro j
            induction j with
            | zero => exact Or.inl hr1
            | succ j ih => exact htrap (k1 + j) ih
          cases hp vOut (k1 + 1) with
          | intro t2 h2 =>
            have ht2 := h2.1
            cases h2.2 with
            | intro r2 hr2 =>
              have hk2_ex : exists j, t2 = (k1 + j) + 1 :=
                Exists.intro (t2 - (k1 + 1)) (by omega)
              cases hk2_ex with
              | intro j hj =>
                subst hj
                change (tailCfg (k1 + j)).1.pos r2 = vOut at hr2
                by_cases hr2_rc : r2 = rc
                . rw [hr2_rc] at hr2
                  rcases htrap_all j with hmid | hnxt
                  . rw [hmid] at hr2; have hv := congrArg Fin.val hr2; rw [hvM, hvO] at hv; omega
                  . rw [hnxt] at hr2; have hv := congrArg Fin.val hr2; rw [hvN, hvO] at hv; omega
                . rw [(tailCfg (k1 + j)).2.2.2 r2 hr2_rc] at hr2
                  exact hblk_free r2 hr2_rc
                    (And.intro (by rw [hr2, hvO]; omega) (by rw [hr2, hvO]; omega))

/-- **Lemma 12:** On the infinite line, a single robot visits at most `2` nodes in `FSYNC`,
`SSYNC`, and `ASYNC`, regardless of the number of colors. -/
theorem lem12_one_robot_line (phi : Nat) (m : ExecModel)
    {Col : Type} [DecidableEq Col] (alg : Algo Col phi)
    (cfg0 : Config lineTrack Col phi 1)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look) :
    exists posAt, FairModelExec lineTrack m alg 0 cfg0 posAt /\ BoundedVisitedLine 2 posAt := by
  let x0 : Int := cfg0.pos 0
  have hsym1 : forall (pos : Fin 1 -> Int) (col : Fin 1 -> Col),
      (viewAt lineTrack phi 1 pos col 0 true).IsSymmetric := by
    intro pos col
    apply viewAt_sym_of_empty_nbrs
    . intro j i
      have hi : i = 0 := Fin.ext (by omega)
      rw [hi, Bool.not_true, lineWalk_false]
      exact line_ne_sub_pos (pos 0) (j.val + 1) (Nat.succ_pos _)
    . intro j i
      have hi : i = 0 := Fin.ext (by omega)
      rw [hi, lineWalk_true]
      exact line_ne_add_pos (pos 0) (j.val + 1) (Nat.succ_pos _)
  let stepFn (prev : Config lineTrack Col phi 1)
      (hcrp : prev.crashed = (fun _ => false)) (hphp : forall r, prev.phase r = .look) :=
    buildSyncStep alg 0 prev (fun _ => false) (fun _ => true)
      (fun _ => decide (prev.pos 0 = x0)) hphp
      (fun r h => by rw [hcrp] at h; cases h)
      (by rw [numCrashedAux_zero _ (fun _ => rfl)]; exact Nat.le_refl 0)
      (fun _ => Exists.intro 0 (And.intro rfl rfl))
  let seq : Nat ->
      { c : Config lineTrack Col phi 1 // c.crashed = (fun _ => false) /\
        (forall r, c.phase r = .look) /\ (c.pos 0 = x0 \/ c.pos 0 = x0 + 1) } :=
    Nat.rec
      (Subtype.mk cfg0 (And.intro (funext (fun r => hnc r)) (And.intro hph (Or.inl rfl))))
      (fun _ prev =>
        let step := stepFn prev.1 prev.2.1 prev.2.2.1
        Subtype.mk step.1 (And.intro step.2.2.1 (And.intro step.2.2.2 (by
          change step.1.pos 0 = x0 \/ step.1.pos 0 = x0 + 1
          rw [buildSyncStep_pos_sym 0 rfl rfl (hsym1 prev.1.pos prev.1.col)]
          rcases prev.2.2.2 with h0 | h1
          . have hdec : decide (prev.1.pos 0 = x0) = true := decide_eq_true h0
            cases (alg.decide (viewAt lineTrack phi 1 prev.1.pos prev.1.col 0 true)).2 with
            | stay => exact Or.inl h0
            | fwd => right; rw [hdec, h0]; rfl
            | bwd => right; rw [hdec, h0]; rfl
          . have hne : Not (x0 + 1 = x0) := by omega
            have hdec : decide (prev.1.pos 0 = x0) = false := by
              rw [h1]; exact decide_eq_false hne
            cases (alg.decide (viewAt lineTrack phi 1 prev.1.pos prev.1.col 0 true)).2 with
            | stay => exact Or.inr h1
            | fwd => left; rw [hdec, h1]; change x0 + 1 - 1 = x0; omega
            | bwd => left; rw [hdec, h1]; change x0 + 1 - 1 = x0; omega))))
  let ef : FairFsyncExec lineTrack alg 0 cfg0 :=
    { cfg := fun t => (seq t).1
      init := rfl
      steps := fun t => (stepFn (seq t).1 (seq t).2.1 (seq t).2.2.1).2.1 }
  let es : FairSsyncExec lineTrack alg 0 cfg0 :=
    { cfg := ef.cfg, act := fun _ _ => true, init := ef.init, steps := ef.steps,
      fair := fun _ t0 => Exists.intro t0 (And.intro (Nat.le_refl t0) (Or.inl rfl)) }
  have hbound_s : forall t r, MemL ((ef.cfg t).pos r) [x0, x0 + 1] := by
    intro t r
    have hr : r = 0 := Fin.ext (by omega)
    rw [hr]
    rcases (seq t).2.2.2 with h0 | h1
    . rw [h0]; exact List.mem_cons_self
    . rw [h1]; exact List.mem_cons_of_mem x0 List.mem_cons_self
  cases m with
  | fsync =>
    exact Exists.intro (fun t => (ef.cfg t).pos)
      (And.intro (Exists.intro ef (fun _ => rfl))
        (Exists.intro [x0, x0 + 1] (And.intro (Nat.le_refl 2) hbound_s)))
  | ssync =>
    exact Exists.intro (fun t => (es.cfg t).pos)
      (And.intro (Exists.intro es (fun _ => rfl))
        (Exists.intro [x0, x0 + 1] (And.intro (Nat.le_refl 2) hbound_s)))
  | async =>
    cases fairSsync_to_fairAsync es with
    | intro ea hea =>
      refine Exists.intro (fun t => (ea.cfg t).pos)
        (And.intro (Exists.intro ea (fun _ => rfl))
          (Exists.intro [x0, x0 + 1] (And.intro (Nat.le_refl 2) ?_)))
      intro k r
      have hmod : k = 3 * (k / 3) \/ k = 3 * (k / 3) + 1 \/ k = 3 * (k / 3) + 2 := by omega
      rcases hmod with h0 | h1 | h2
      . rw [h0]; dsimp only; rw [(hea (k / 3)).1]; exact hbound_s (k / 3) r
      . rw [h1]; dsimp only; rw [(hea (k / 3)).2.1]; exact hbound_s (k / 3) r
      . rw [h2]; dsimp only; rw [(hea (k / 3)).2.2]; exact hbound_s (k / 3) r

/-- Separation regime for `Lemma 13`: clustered inside `[a, a + 1]`, separated left, or separated right. -/
private inductive TwoSepMode where | clus | sepL | sepR deriving DecidableEq

/-- Separated `2`-robot invariant on `Int`: one robot in `{lo - 1, lo}` and one in `{hi, hi + 1}`. -/
private def sepInv (lo hi p0 p1 : Int) : Prop :=
  ((p0 = lo - 1 \/ p0 = lo) /\ (p1 = hi \/ p1 = hi + 1)) \/
  ((p1 = lo - 1 \/ p1 = lo) /\ (p0 = hi \/ p0 = hi + 1))

private theorem sepInv_sym {Col : Type} [DecidableEq Col] (lo hi : Int) (hgap : lo + 2 <= hi)
    (pos : Fin 2 -> Int) (col : Fin 2 -> Col) (hsep : sepInv lo hi (pos 0) (pos 1)) (r : Fin 2) :
    (viewAt lineTrack 1 2 pos col r true).IsSymmetric := by
  have hdist : pos 0 + 2 <= pos 1 \/ pos 1 + 2 <= pos 0 := by
    rcases hsep with h | h
    . rcases h.1 with h0 | h0 <;> rcases h.2 with h1 | h1 <;> (left; omega)
    . rcases h.1 with h1 | h1 <;> rcases h.2 with h0 | h0 <;> (right; omega)
  apply viewAt_sym_of_empty_nbrs
  . intro j i
    have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    rw [Bool.not_true, lineWalk_false, hj]
    have h1 : ((0 + 1 : Nat) : Int) = 1 := rfl
    rw [h1]
    have hr : r = 0 \/ r = 1 := by omega
    have hi2 : i = 0 \/ i = 1 := by omega
    rcases hr with rfl | rfl <;> rcases hi2 with rfl | rfl
    . exact line_ne_sub_pos (pos 0) 1 (Nat.succ_pos 0)
    . change Not ((pos 1 : Int) = (pos 0 : Int) - 1); rcases hdist with hd | hd <;> omega
    . change Not ((pos 0 : Int) = (pos 1 : Int) - 1); rcases hdist with hd | hd <;> omega
    . exact line_ne_sub_pos (pos 1) 1 (Nat.succ_pos 0)
  . intro j i
    have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    rw [lineWalk_true, hj]
    have h1 : ((0 + 1 : Nat) : Int) = 1 := rfl
    rw [h1]
    have hr : r = 0 \/ r = 1 := by omega
    have hi2 : i = 0 \/ i = 1 := by omega
    rcases hr with rfl | rfl <;> rcases hi2 with rfl | rfl
    . exact line_ne_add_pos (pos 0) 1 (Nat.succ_pos 0)
    . change Not ((pos 1 : Int) = (pos 0 : Int) + 1); rcases hdist with hd | hd <;> omega
    . change Not ((pos 0 : Int) = (pos 1 : Int) + 1); rcases hdist with hd | hd <;> omega
    . exact line_ne_add_pos (pos 1) 1 (Nat.succ_pos 0)

private theorem collocated_sym {Col : Type} [DecidableEq Col]
    (pos : Fin 2 -> Int) (col : Fin 2 -> Col) (heq : pos 0 = pos 1) (r : Fin 2) :
    (viewAt lineTrack 1 2 pos col r true).IsSymmetric := by
  apply viewAt_sym_of_empty_nbrs
  . intro j i
    have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    rw [Bool.not_true, lineWalk_false, hj]
    have h1 : ((0 + 1 : Nat) : Int) = 1 := rfl
    rw [h1]
    have hr : r = 0 \/ r = 1 := by omega
    have hi2 : i = 0 \/ i = 1 := by omega
    rcases hr with rfl | rfl <;> rcases hi2 with rfl | rfl
    . exact line_ne_sub_pos (pos 0) 1 (Nat.succ_pos 0)
    . rw [heq]; exact line_ne_sub_pos (pos 1) 1 (Nat.succ_pos 0)
    . rw [heq]; exact line_ne_sub_pos (pos 1) 1 (Nat.succ_pos 0)
    . exact line_ne_sub_pos (pos 1) 1 (Nat.succ_pos 0)
  . intro j i
    have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    rw [lineWalk_true, hj]
    have h1 : ((0 + 1 : Nat) : Int) = 1 := rfl
    rw [h1]
    have hr : r = 0 \/ r = 1 := by omega
    have hi2 : i = 0 \/ i = 1 := by omega
    rcases hr with rfl | rfl <;> rcases hi2 with rfl | rfl
    . exact line_ne_add_pos (pos 0) 1 (Nat.succ_pos 0)
    . rw [heq]; exact line_ne_add_pos (pos 1) 1 (Nat.succ_pos 0)
    . rw [heq]; exact line_ne_add_pos (pos 1) 1 (Nat.succ_pos 0)
    . exact line_ne_add_pos (pos 1) 1 (Nat.succ_pos 0)

private theorem adj_asym {Col : Type} [DecidableEq Col] (pos : Fin 2 -> Int) (col : Fin 2 -> Col)
    (a : Int) (rL rR : Fin 2) (hL : pos rL = a) (hR : pos rR = a + 1) (hne : Not (rL = rR)) :
    (Not (viewAt lineTrack 1 2 pos col rL true).IsSymmetric) /\
    (Not (viewAt lineTrack 1 2 pos col rR true).IsSymmetric) := by
  have hother : forall i : Fin 2, i = rL \/ i = rR := by
    have hr1 : rL = 0 \/ rL = 1 := by omega
    have hr2 : rR = 0 \/ rR = 1 := by omega
    intro i; have hi : i = 0 \/ i = 1 := by omega
    rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;> rcases hi with rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne
  constructor
  . intro heq
    have hc := congrFun (congrFun heq 0) (col rR)
    change countAt 2 pos col (walk lineTrack (pos rL) false 1) (col rR) =
        countAt 2 pos col (walk lineTrack (pos rL) true 1) (col rR) at hc
    have hl0 : countAt 2 pos col (walk lineTrack (pos rL) false 1) (col rR) = 0 := by
      apply countAt_eq_zero_of_ne (Pos := Int)
      intro i; rw [hL, lineWalk_false]
      rcases hother i with rfl | rfl <;> omega
    have hrp : 0 < countAt 2 pos col (walk lineTrack (pos rL) true 1) (col rR) :=
      (countAt_pos_iff _ _ _ _ _).mpr
        (Exists.intro rR (And.intro (by rw [hL, lineWalk_true, hR]; omega) rfl))
    rw [hl0] at hc; omega
  . intro heq
    have hc := congrFun (congrFun heq 0) (col rL)
    change countAt 2 pos col (walk lineTrack (pos rR) false 1) (col rL) =
        countAt 2 pos col (walk lineTrack (pos rR) true 1) (col rL) at hc
    have hr0 : countAt 2 pos col (walk lineTrack (pos rR) true 1) (col rL) = 0 := by
      apply countAt_eq_zero_of_ne (Pos := Int)
      intro i; rw [hR, lineWalk_true]
      rcases hother i with rfl | rfl <;> omega
    have hlp : 0 < countAt 2 pos col (walk lineTrack (pos rR) false 1) (col rL) :=
      (countAt_pos_iff _ _ _ _ _).mpr
        (Exists.intro rL (And.intro (by rw [hR, lineWalk_false, hL]; omega) rfl))
    rw [hr0] at hc; omega

private def sepNextStep {Col : Type} [DecidableEq Col] (alg : Algo Col 1)
    (lo hi : Int) (hgap : lo + 2 <= hi) (cfg : Config lineTrack Col 1 2)
    (hnc : cfg.crashed = (fun _ => false)) (hph : forall r, cfg.phase r = .look)
    (hsep : sepInv lo hi (cfg.pos 0) (cfg.pos 1)) :
    { cfg' : Config lineTrack Col 1 2 //
      SsyncStep lineTrack alg 0 (fun _ => true) cfg cfg' /\
      cfg'.crashed = (fun _ => false) /\ (forall r, cfg'.phase r = .look) /\
      sepInv lo hi (cfg'.pos 0) (cfg'.pos 1) } :=
  let symDir : Fin 2 -> Bool := fun r =>
    if cfg.pos r = lo - 1 then true
    else if cfg.pos r = lo then false
    else if cfg.pos r = hi then true
    else false
  let step := buildSyncStep alg 0 cfg (fun _ => false) (fun _ => true) symDir hph
    (fun r h => by rw [hnc] at h; cases h)
    (by rw [numCrashedAux_zero _ (fun _ => rfl)]; exact Nat.le_refl 0)
    (fun _ => Exists.intro 0 (And.intro rfl rfl))
  Subtype.mk step.1 (And.intro step.2.1 (And.intro step.2.2.1 (And.intro step.2.2.2 (by
    have hstay : forall r,
        ((cfg.pos r = lo - 1 \/ cfg.pos r = lo) -> (step.1.pos r = lo - 1 \/ step.1.pos r = lo)) /\
        ((cfg.pos r = hi \/ cfg.pos r = hi + 1) -> (step.1.pos r = hi \/ step.1.pos r = hi + 1)) := by
      intro r
      have hsym := sepInv_sym lo hi hgap cfg.pos cfg.col hsep r
      have hpos_r : step.1.pos r =
          match (alg.decide (viewAt lineTrack 1 2 cfg.pos cfg.col r true)).2 with
          | .stay => cfg.pos r
          | .fwd => lineTrack.move (cfg.pos r) (symDir r)
          | .bwd => lineTrack.move (cfg.pos r) (symDir r) :=
        buildSyncStep_pos_sym r rfl rfl hsym
      constructor
      . intro hr
        rcases hr with h1 | h2
        . have hsd : symDir r = true := by simp [symDir, h1]
          cases hm : (alg.decide (viewAt lineTrack 1 2 cfg.pos cfg.col r true)).2 with
          | stay => left; change _ = lo - 1; rw [hpos_r, hm, h1]
          | fwd => right; change _ = lo; rw [hpos_r, hm, hsd, h1]; simp [lineTrack, lineMove]
          | bwd => right; change _ = lo; rw [hpos_r, hm, hsd, h1]; simp [lineTrack, lineMove]
        . have hne : Not (lo = lo - 1) := by omega
          have hsd : symDir r = false := by simp [symDir, h2, hne]
          cases hm : (alg.decide (viewAt lineTrack 1 2 cfg.pos cfg.col r true)).2 with
          | stay => right; change _ = lo; rw [hpos_r, hm, h2]
          | fwd => left; change _ = lo - 1; rw [hpos_r, hm, hsd, h2]; rfl
          | bwd => left; change _ = lo - 1; rw [hpos_r, hm, hsd, h2]; rfl
      . intro hr
        rcases hr with h1 | h2
        . have hne1 : Not (hi = lo - 1) := by omega
          have hne2 : Not (hi = lo) := by omega
          have hsd : symDir r = true := by simp [symDir, h1, hne1, hne2]
          cases hm : (alg.decide (viewAt lineTrack 1 2 cfg.pos cfg.col r true)).2 with
          | stay => left; change _ = hi; rw [hpos_r, hm, h1]
          | fwd => right; change _ = hi + 1; rw [hpos_r, hm, hsd, h1]; rfl
          | bwd => right; change _ = hi + 1; rw [hpos_r, hm, hsd, h1]; rfl
        . have hne1 : Not (hi + 1 = lo - 1) := by omega
          have hne2 : Not (hi + 1 = lo) := by omega
          have hne3 : Not (hi + 1 = hi) := by omega
          have hsd : symDir r = false := by simp [symDir, h2, hne1, hne2, hne3]
          cases hm : (alg.decide (viewAt lineTrack 1 2 cfg.pos cfg.col r true)).2 with
          | stay => right; change _ = hi + 1; rw [hpos_r, hm, h2]
          | fwd => left; change _ = hi; rw [hpos_r, hm, hsd, h2]; simp [lineTrack, lineMove]
          | bwd => left; change _ = hi; rw [hpos_r, hm, hsd, h2]; simp [lineTrack, lineMove]
    rcases hsep with h | h
    . exact Or.inl (And.intro ((hstay 0).1 h.1) ((hstay 1).2 h.2))
    . exact Or.inr (And.intro ((hstay 1).1 h.1) ((hstay 0).2 h.2))))))

/-- Invariant for the `2`-robot cluster regime on `Int` around anchor `a`. -/
private def clusInv {Col : Type} (a : Int) (mode : TwoSepMode) (c : Config lineTrack Col 1 2) : Prop :=
  match mode with
  | .clus => (c.pos 0 = a \/ c.pos 0 = a + 1) /\ (c.pos 1 = a \/ c.pos 1 = a + 1)
  | .sepL => sepInv (a - 1) (a + 1) (c.pos 0) (c.pos 1)
  | .sepR => sepInv a (a + 2) (c.pos 0) (c.pos 1)

private structure ClusStepOut {Col : Type} [DecidableEq Col] (alg : Algo Col 1)
    (a : Int) (mode : TwoSepMode) (c : Config lineTrack Col 1 2) where
  nextMode : TwoSepMode
  act : Fin 2 -> Bool
  cfg' : Config lineTrack Col 1 2
  step : SsyncStep lineTrack alg 0 act c cfg'
  nc' : cfg'.crashed = (fun _ => false)
  ph' : forall r, cfg'.phase r = .look
  inv' : clusInv a nextMode cfg'
  keepL : mode = .sepL -> nextMode = .sepL
  keepR : mode = .sepR -> nextMode = .sepR
  clusAll : nextMode = .clus -> act = fun _ => true

private def clusStepFn {Col : Type} [DecidableEq Col] (alg : Algo Col 1)
    (a : Int) (mode : TwoSepMode) (c : Config lineTrack Col 1 2)
    (hc : c.crashed = (fun _ => false)) (hp : forall r, c.phase r = .look)
    (hinv : clusInv a mode c) : ClusStepOut alg a mode c :=
  match mode with
  | .sepL =>
    let s := sepNextStep alg (a - 1) (a + 1) (by omega) c hc hp hinv
    { nextMode := .sepL, act := fun _ => true, cfg' := s.1,
      step := s.2.1, nc' := s.2.2.1, ph' := s.2.2.2.1, inv' := s.2.2.2.2,
      keepL := fun _ => rfl, keepR := fun h => (TwoSepMode.noConfusion h),
      clusAll := fun h => (TwoSepMode.noConfusion h) }
  | .sepR =>
    let s := sepNextStep alg a (a + 2) (by omega) c hc hp hinv
    { nextMode := .sepR, act := fun _ => true, cfg' := s.1,
      step := s.2.1, nc' := s.2.2.1, ph' := s.2.2.2.1, inv' := s.2.2.2.2,
      keepL := fun h => (TwoSepMode.noConfusion h), keepR := fun _ => rfl,
      clusAll := fun h => (TwoSepMode.noConfusion h) }
  | .clus =>
    if hcolloc : c.pos 0 = c.pos 1 then
      let m0 := (alg.decide (viewAt lineTrack 1 2 c.pos c.col 0 true)).2
      let m1 := (alg.decide (viewAt lineTrack 1 2 c.pos c.col 1 true)).2
      let bothMove := decide (Not (m0 = .stay) /\ Not (m1 = .stay))
      let isTop := decide (c.pos 0 = a + 1)
      let nextMode :=
        if bothMove = true then (if isTop = true then TwoSepMode.sepR else TwoSepMode.sepL)
        else TwoSepMode.clus
      let symDir : Fin 2 -> Bool := fun r =>
        if bothMove = true then (if r = 0 then false else true) else !isTop
      let s := buildSyncStep alg 0 c (fun _ => false) (fun _ => true) symDir hp
        (fun r h => by rw [hc] at h; cases h)
        (by rw [numCrashedAux_zero _ (fun _ => rfl)]; exact Nat.le_refl 0)
        (fun _ => Exists.intro 0 (And.intro rfl rfl))
      { nextMode := nextMode, act := fun _ => true, cfg' := s.1,
        step := s.2.1, nc' := s.2.2.1, ph' := s.2.2.2,
        inv' := by
          have hsym0 := collocated_sym c.pos c.col hcolloc 0
          have hsym1 := collocated_sym c.pos c.col hcolloc 1
          have hp0 : s.1.pos 0 =
              match m0 with
              | .stay => c.pos 0
              | .fwd => lineTrack.move (c.pos 0) (symDir 0)
              | .bwd => lineTrack.move (c.pos 0) (symDir 0) :=
            buildSyncStep_pos_sym 0 rfl rfl hsym0
          have hp1 : s.1.pos 1 =
              match m1 with
              | .stay => c.pos 1
              | .fwd => lineTrack.move (c.pos 1) (symDir 1)
              | .bwd => lineTrack.move (c.pos 1) (symDir 1) :=
            buildSyncStep_pos_sym 1 rfl rfl hsym1
          have hcx0 : c.pos 0 = a \/ c.pos 0 = a + 1 := hinv.1
          by_cases hbm : Not (m0 = .stay) /\ Not (m1 = .stay)
          . have hbt : bothMove = true := decide_eq_true hbm
            by_cases htop : c.pos 0 = a + 1
            . have htt : isTop = true := decide_eq_true htop
              have hnm : nextMode = .sepR := by simp [nextMode, hbt, htt]
              rw [hnm]
              have h0a : s.1.pos 0 = a := by
                have hsd : symDir 0 = false := by simp [symDir, hbt]
                cases hm0 : m0 with
                | stay => exact absurd hm0 hbm.1
                | fwd => change _ = a; rw [hp0, hm0, hsd, htop]; simp [lineTrack, lineMove]
                | bwd => change _ = a; rw [hp0, hm0, hsd, htop]; simp [lineTrack, lineMove]
              have h1a : s.1.pos 1 = a + 2 := by
                have hsd : symDir 1 = true := by simp [symDir, hbt]
                have hc1t : c.pos 1 = a + 1 := hcolloc.symm.trans htop
                cases hm1 : m1 with
                | stay => exact absurd hm1 hbm.2
                | fwd => change _ = a + 2; rw [hp1, hm1, hsd, hc1t]; simp [lineTrack, lineMove]; omega
                | bwd => change _ = a + 2; rw [hp1, hm1, hsd, hc1t]; simp [lineTrack, lineMove]; omega
              exact Or.inl (And.intro (Or.inr h0a) (Or.inl h1a))
            . have hbot : c.pos 0 = a := by
                rcases hcx0 with h | h <;> first | exact h | exact absurd h htop
              have htf : isTop = false := decide_eq_false htop
              have hnm : nextMode = .sepL := by simp [nextMode, hbt, htf]
              rw [hnm]
              have h0a : s.1.pos 0 = a - 1 := by
                have hsd : symDir 0 = false := by simp [symDir, hbt]
                cases hm0 : m0 with
                | stay => exact absurd hm0 hbm.1
                | fwd => change _ = a - 1; rw [hp0, hm0, hsd, hbot]; rfl
                | bwd => change _ = a - 1; rw [hp0, hm0, hsd, hbot]; rfl
              have h1a : s.1.pos 1 = a + 1 := by
                have hsd : symDir 1 = true := by simp [symDir, hbt]
                have hc1b : c.pos 1 = a := hcolloc.symm.trans hbot
                cases hm1 : m1 with
                | stay => exact absurd hm1 hbm.2
                | fwd => change _ = a + 1; rw [hp1, hm1, hsd, hc1b]; rfl
                | bwd => change _ = a + 1; rw [hp1, hm1, hsd, hc1b]; rfl
              exact Or.inl (And.intro (Or.inr (by omega)) (Or.inl h1a))
          . have hbf : bothMove = false := decide_eq_false hbm
            have hnm : nextMode = .clus := by simp [nextMode, hbf]
            rw [hnm]
            by_cases htop : c.pos 0 = a + 1
            . have htt : isTop = true := decide_eq_true htop
              have hsd0 : symDir 0 = false := by simp [symDir, hbf, htt]
              have hsd1 : symDir 1 = false := by simp [symDir, hbf, htt]
              have hc1t : c.pos 1 = a + 1 := hcolloc.symm.trans htop
              constructor
              . cases hm0 : m0
                . right; change _ = a + 1; rw [hp0, hm0]; exact htop
                . left; change _ = a; rw [hp0, hm0, hsd0, htop]; simp [lineTrack, lineMove]
                . left; change _ = a; rw [hp0, hm0, hsd0, htop]; simp [lineTrack, lineMove]
              . cases hm1 : m1
                . right; change _ = a + 1; rw [hp1, hm1]; exact hc1t
                . left; change _ = a; rw [hp1, hm1, hsd1, hc1t]; simp [lineTrack, lineMove]
                . left; change _ = a; rw [hp1, hm1, hsd1, hc1t]; simp [lineTrack, lineMove]
            . have hbot : c.pos 0 = a := by
                rcases hcx0 with h | h <;> first | exact h | exact absurd h htop
              have htf : isTop = false := decide_eq_false htop
              have hsd0 : symDir 0 = true := by simp [symDir, hbf, htf]
              have hsd1 : symDir 1 = true := by simp [symDir, hbf, htf]
              have hc1b : c.pos 1 = a := hcolloc.symm.trans hbot
              constructor
              . cases hm0 : m0
                . left; change _ = a; rw [hp0, hm0]; exact hbot
                . right; change _ = a + 1; rw [hp0, hm0, hsd0, hbot]; rfl
                . right; change _ = a + 1; rw [hp0, hm0, hsd0, hbot]; rfl
              . cases hm1 : m1
                . left; change _ = a; rw [hp1, hm1]; exact hc1b
                . right; change _ = a + 1; rw [hp1, hm1, hsd1, hc1b]; rfl
                . right; change _ = a + 1; rw [hp1, hm1, hsd1, hc1b]; rfl,
        keepL := fun h => by cases h
        keepR := fun h => by cases h
        clusAll := fun _ => rfl }
    else
      let rL : Fin 2 := if c.pos 0 = a then 0 else 1
      let rR : Fin 2 := if c.pos 0 = a then 1 else 0
      have hLrL : c.pos rL = a /\ c.pos rR = a + 1 /\ Not (rL = rR) := by
        by_cases h0a : c.pos 0 = a
        . have h1a : c.pos 1 = a + 1 := by
            rcases hinv.2 with h1 | h1
            . exact absurd (h0a.trans h1.symm) hcolloc
            . exact h1
          exact And.intro (by simp [rL, h0a]) (And.intro (by simp [rR, h0a, h1a])
            (by simp [rL, rR, h0a]))
        . have h0b : c.pos 0 = a + 1 := by
            rcases hinv.1 with h0 | h0
            . exact absurd h0 h0a
            . exact h0
          have h1a : c.pos 1 = a := by
            rcases hinv.2 with h1 | h1
            . exact h1
            . exact absurd (h0b.trans h1.symm) hcolloc
          exact And.intro (by dsimp only [rL]; rw [ite_eq_right h0a]; exact h1a)
            (And.intro (by dsimp only [rR]; rw [ite_eq_right h0a]; exact h0b)
              (by dsimp only [rL, rR]; rw [ite_eq_right h0a, ite_eq_right h0a]; decide))
      have hasym := adj_asym c.pos c.col a rL rR hLrL.1 hLrL.2.1 hLrL.2.2
      let mL := (alg.decide (viewAt lineTrack 1 2 c.pos c.col rL true)).2
      let mR := (alg.decide (viewAt lineTrack 1 2 c.pos c.col rR true)).2
      if hmL : mL = .bwd then
        let act1 : Fin 2 -> Bool := fun r => decide (r = rL)
        let s := buildSyncStep alg 0 c (fun _ => false) act1 (fun _ => true) hp
          (fun r h => by rw [hc] at h; cases h)
          (by rw [numCrashedAux_zero _ (fun _ => rfl)]; exact Nat.le_refl 0)
          (fun _ => Exists.intro rL (And.intro rfl (decide_eq_true rfl)))
        { nextMode := .sepL, act := act1, cfg' := s.1,
          step := s.2.1, nc' := s.2.2.1, ph' := s.2.2.2,
          inv' := by
            have hactL : act1 rL = true := decide_eq_true rfl
            have hposL : s.1.pos rL =
                match (alg.decide (viewAt lineTrack 1 2 c.pos c.col rL true)).2 with
                | .stay => c.pos rL
                | .fwd => lineTrack.move (c.pos rL) true
                | .bwd => lineTrack.move (c.pos rL) false := by
              dsimp only [s]
              exact buildSyncStep_pos_asym (cr' := fun _ => false) (act := act1)
                (symDir := fun _ => true) rL rfl hactL hasym.1
            have hpL : s.1.pos rL = a - 1 := by
              have hmL' : (alg.decide (viewAt lineTrack 1 2 c.pos c.col rL true)).2 = .bwd := hmL
              rw [hposL, hmL', hLrL.1]; rfl
            have hpR : s.1.pos rR = a + 1 := by
              rw [buildSyncStep_pos_skip rR (Or.inr (decide_eq_false (Ne.symm hLrL.2.2)))]
              exact hLrL.2.1
            change sepInv (a - 1) (a + 1) (s.1.pos 0) (s.1.pos 1)
            have h01 : rL = 0 /\ rR = 1 \/ rL = 1 /\ rR = 0 := by have := hLrL.2.2; omega
            rcases h01 with h | h
            . rw [h.1] at hpL; rw [h.2] at hpR
              exact Or.inl (And.intro (Or.inr hpL) (Or.inl hpR))
            . rw [h.1] at hpL; rw [h.2] at hpR
              exact Or.inr (And.intro (Or.inr hpL) (Or.inl hpR)),
          keepL := fun h => by cases h
          keepR := fun h => by cases h
          clusAll := fun h => by cases h }
      else if hmR : mR = .fwd then
        let act1 : Fin 2 -> Bool := fun r => decide (r = rR)
        let s := buildSyncStep alg 0 c (fun _ => false) act1 (fun _ => true) hp
          (fun r h => by rw [hc] at h; cases h)
          (by rw [numCrashedAux_zero _ (fun _ => rfl)]; exact Nat.le_refl 0)
          (fun _ => Exists.intro rR (And.intro rfl (decide_eq_true rfl)))
        { nextMode := .sepR, act := act1, cfg' := s.1,
          step := s.2.1, nc' := s.2.2.1, ph' := s.2.2.2,
          inv' := by
            have hactR : act1 rR = true := decide_eq_true rfl
            have hposR : s.1.pos rR =
                match (alg.decide (viewAt lineTrack 1 2 c.pos c.col rR true)).2 with
                | .stay => c.pos rR
                | .fwd => lineTrack.move (c.pos rR) true
                | .bwd => lineTrack.move (c.pos rR) false := by
              dsimp only [s]
              exact buildSyncStep_pos_asym (cr' := fun _ => false) (act := act1)
                (symDir := fun _ => true) rR rfl hactR hasym.2
            have hpR : s.1.pos rR = a + 2 := by
              have hmR' : (alg.decide (viewAt lineTrack 1 2 c.pos c.col rR true)).2 = .fwd := hmR
              rw [hposR, hmR', hLrL.2.1]; simp [lineTrack, lineMove]; omega
            have hpL : s.1.pos rL = a := by
              rw [buildSyncStep_pos_skip rL (Or.inr (decide_eq_false hLrL.2.2))]
              exact hLrL.1
            change sepInv a (a + 2) (s.1.pos 0) (s.1.pos 1)
            have h01 : rL = 0 /\ rR = 1 \/ rL = 1 /\ rR = 0 := by have := hLrL.2.2; omega
            rcases h01 with h | h
            . rw [h.1] at hpL; rw [h.2] at hpR
              exact Or.inl (And.intro (Or.inr hpL) (Or.inl hpR))
            . rw [h.1] at hpL; rw [h.2] at hpR
              exact Or.inr (And.intro (Or.inr hpL) (Or.inl hpR)),
          keepL := fun h => by cases h
          keepR := fun h => by cases h
          clusAll := fun h => by cases h }
      else
        let s := buildSyncStep alg 0 c (fun _ => false) (fun _ => true) (fun _ => true) hp
          (fun r h => by rw [hc] at h; cases h)
          (by rw [numCrashedAux_zero _ (fun _ => rfl)]; exact Nat.le_refl 0)
          (fun _ => Exists.intro 0 (And.intro rfl rfl))
        { nextMode := .clus, act := fun _ => true, cfg' := s.1,
          step := s.2.1, nc' := s.2.2.1, ph' := s.2.2.2,
          inv' := by
            have hposL : s.1.pos rL =
                match (alg.decide (viewAt lineTrack 1 2 c.pos c.col rL true)).2 with
                | .stay => c.pos rL
                | .fwd => lineTrack.move (c.pos rL) true
                | .bwd => lineTrack.move (c.pos rL) false := by
              dsimp only [s]
              exact buildSyncStep_pos_asym (cr' := fun _ => false) (act := fun _ => true)
                (symDir := fun _ => true) rL rfl rfl hasym.1
            have hposR : s.1.pos rR =
                match (alg.decide (viewAt lineTrack 1 2 c.pos c.col rR true)).2 with
                | .stay => c.pos rR
                | .fwd => lineTrack.move (c.pos rR) true
                | .bwd => lineTrack.move (c.pos rR) false := by
              dsimp only [s]
              exact buildSyncStep_pos_asym (cr' := fun _ => false) (act := fun _ => true)
                (symDir := fun _ => true) rR rfl rfl hasym.2
            have hstayL : s.1.pos rL = a \/ s.1.pos rL = a + 1 := by
              cases hm' : mL with
              | stay =>
                dsimp only [mL] at hm'
                left; change _ = a; rw [hposL, hm', hLrL.1]
              | fwd =>
                dsimp only [mL] at hm'
                right; change _ = a + 1; rw [hposL, hm', hLrL.1]; rfl
              | bwd => exact absurd hm' hmL
            have hstayR : s.1.pos rR = a \/ s.1.pos rR = a + 1 := by
              cases hm' : mR with
              | stay =>
                dsimp only [mR] at hm'
                right; change _ = a + 1; rw [hposR, hm', hLrL.2.1]
              | fwd => exact absurd hm' hmR
              | bwd =>
                dsimp only [mR] at hm'
                left; change _ = a; rw [hposR, hm', hLrL.2.1]; simp [lineTrack, lineMove]
            have h01 : rL = 0 /\ rR = 1 \/ rL = 1 /\ rR = 0 := by have := hLrL.2.2; omega
            rcases h01 with h | h
            . rw [h.1] at hstayL; rw [h.2] at hstayR
              exact And.intro hstayL hstayR
            . rw [h.1] at hstayL; rw [h.2] at hstayR
              exact And.intro hstayR hstayL,
          keepL := fun h => by cases h
          keepR := fun h => by cases h
          clusAll := fun _ => rfl }

private theorem clusStepFn_sep_act {Col : Type} [DecidableEq Col] (alg : Algo Col 1)
    (a : Int) (mode : TwoSepMode) (c : Config lineTrack Col 1 2)
    (hc : c.crashed = (fun _ => false)) (hp : forall r, c.phase r = .look)
    (hinv : clusInv a mode c) (hsep : mode = .sepL \/ mode = .sepR) :
    (clusStepFn alg a mode c hc hp hinv).act = fun _ => true := by
  cases mode with
  | clus => cases hsep with | inl h => cases h | inr h => cases h
  | sepL => rfl
  | sepR => rfl

private theorem int_eq_or_succ_of_le (p0 p1 : Int) (hle : p0 <= p1) (hnot : Not (p0 + 2 <= p1)) :
    p1 = p0 \/ p1 = p0 + 1 := by
  omega

private theorem int_eq_succ_of_not_le (p0 p1 : Int) (hnle : Not (p0 <= p1)) (hnot : Not (p1 + 2 <= p0)) :
    p0 = p1 + 1 := by
  omega

/-- **Lemma 13:** On the infinite line with visibility `phi = 1`, two robots visit at most `5`
nodes in `SSYNC` and `ASYNC`, regardless of the number of colors. -/
theorem lem13_two_robots_phi1_line (m : ExecModel) (hm : m = .ssync \/ m = .async)
    {Col : Type} [DecidableEq Col] (alg : Algo Col 1)
    (cfg0 : Config lineTrack Col 1 2)
    (hnc : forall r, cfg0.crashed r = false) (hph : forall r, cfg0.phase r = .look) :
    exists posAt, FairModelExec lineTrack m alg 0 cfg0 posAt /\ BoundedVisitedLine 5 posAt := by
  let xL : Int := if cfg0.pos 0 <= cfg0.pos 1 then cfg0.pos 0 else cfg0.pos 1
  let xR : Int := if cfg0.pos 0 <= cfg0.pos 1 then cfg0.pos 1 else cfg0.pos 0
  have buildExec : exists es : FairSsyncExec lineTrack alg 0 cfg0,
      exists nodes : List Int, nodes.length <= 5 /\ forall t r, MemL ((es.cfg t).pos r) nodes := by
    by_cases hgap0 : xL + 2 <= xR
    . have hsep0 : sepInv xL xR (cfg0.pos 0) (cfg0.pos 1) := by
        by_cases h : cfg0.pos 0 <= cfg0.pos 1
        . left; simp [xL, xR, h]
        . right; simp [xL, xR, h]
      let seqSep : Nat ->
          { c : Config lineTrack Col 1 2 // c.crashed = (fun _ => false) /\
            (forall r, c.phase r = .look) /\ sepInv xL xR (c.pos 0) (c.pos 1) } :=
        Nat.rec
          (Subtype.mk cfg0 (And.intro (funext (fun r => hnc r)) (And.intro hph hsep0)))
          (fun _ prev =>
            let s := sepNextStep alg xL xR hgap0 prev.1 prev.2.1 prev.2.2.1 prev.2.2.2
            Subtype.mk s.1 (And.intro s.2.2.1 (And.intro s.2.2.2.1 s.2.2.2.2)))
      let es : FairSsyncExec lineTrack alg 0 cfg0 :=
        { cfg := fun t => (seqSep t).1, act := fun _ _ => true, init := rfl,
          steps := fun t => (sepNextStep alg xL xR hgap0 (seqSep t).1 (seqSep t).2.1
            (seqSep t).2.2.1 (seqSep t).2.2.2).2.1,
          fair := fun _ t0 => Exists.intro t0 (And.intro (Nat.le_refl t0) (Or.inl rfl)) }
      refine Exists.intro es (Exists.intro [xL - 1, xL, xR, xR + 1] (And.intro (by simp) ?_))
      intro t r
      have hinv := (seqSep t).2.2.2
      have hr : r = 0 \/ r = 1 := by omega
      rcases hr with rfl | rfl <;> rcases hinv with h | h
      . rcases h.1 with h0 | h0 <;> rw [h0] <;> simp
      . rcases h.2 with h0 | h0 <;> rw [h0] <;> simp
      . rcases h.2 with h1 | h1 <;> rw [h1] <;> simp
      . rcases h.1 with h1 | h1 <;> rw [h1] <;> simp
    . let a : Int := xL
      have hclus0 : (cfg0.pos 0 = a \/ cfg0.pos 0 = a + 1) /\
          (cfg0.pos 1 = a \/ cfg0.pos 1 = a + 1) := by
        by_cases h : cfg0.pos 0 <= cfg0.pos 1
        . have hgap1 : Not ((cfg0.pos 0 : Int) + 2 <= (cfg0.pos 1 : Int)) := by
            dsimp only [xL, xR] at hgap0
            rw [ite_eq_left h, ite_eq_left h] at hgap0
            exact hgap0
          have ha : a = cfg0.pos 0 := by dsimp only [a, xL]; rw [ite_eq_left h]
          rw [ha]
          exact And.intro (Or.inl rfl) (int_eq_or_succ_of_le (cfg0.pos 0) (cfg0.pos 1) h hgap1)
        . have hgap1 : Not ((cfg0.pos 1 : Int) + 2 <= (cfg0.pos 0 : Int)) := by
            dsimp only [xL, xR] at hgap0
            rw [ite_eq_right h, ite_eq_right h] at hgap0
            exact hgap0
          have ha : a = cfg0.pos 1 := by dsimp only [a, xL]; rw [ite_eq_right h]
          rw [ha]
          exact And.intro (Or.inr (int_eq_succ_of_not_le (cfg0.pos 0) (cfg0.pos 1) h hgap1)) (Or.inl rfl)
      let trace : Nat ->
          { st : Prod TwoSepMode (Config lineTrack Col 1 2) //
            st.2.crashed = (fun _ => false) /\ (forall r, st.2.phase r = .look) /\
            clusInv a st.1 st.2 } :=
        Nat.rec
          (Subtype.mk (.clus, cfg0)
            (And.intro (funext (fun r => hnc r)) (And.intro hph hclus0)))
          (fun _ prev =>
            let out := clusStepFn alg a prev.1.1 prev.1.2 prev.2.1 prev.2.2.1 prev.2.2.2
            Subtype.mk (out.nextMode, out.cfg')
              (And.intro out.nc' (And.intro out.ph' out.inv')))
      let stepOut := fun t =>
        clusStepFn alg a (trace t).1.1 (trace t).1.2 (trace t).2.1 (trace t).2.2.1 (trace t).2.2.2
      let es : FairSsyncExec lineTrack alg 0 cfg0 :=
        { cfg := fun t => (trace t).1.2
          act := fun t => (stepOut t).act
          init := rfl
          steps := fun t => (stepOut t).step
          fair := fun r t0 => by
            by_cases hc : (stepOut (t0 + 1)).nextMode = .clus
            . refine Exists.intro (t0 + 1) (And.intro (by omega) (Or.inl ?_))
              rw [(stepOut (t0 + 1)).clusAll hc]
            . have hsep_mode : (trace (t0 + 2)).1.1 = .sepL \/ (trace (t0 + 2)).1.1 = .sepR := by
                have hc0 : (trace (t0 + 2)).1.1 = (stepOut (t0 + 1)).nextMode := rfl
                cases hm' : (stepOut (t0 + 1)).nextMode with
                | clus => exact absurd hm' hc
                | sepL => exact Or.inl (hc0.trans hm')
                | sepR => exact Or.inr (hc0.trans hm')
              refine Exists.intro (t0 + 2) (And.intro (by omega) (Or.inl ?_))
              have hact_eq := clusStepFn_sep_act alg a (trace (t0 + 2)).1.1 (trace (t0 + 2)).1.2
                (trace (t0 + 2)).2.1 (trace (t0 + 2)).2.2.1 (trace (t0 + 2)).2.2.2 hsep_mode
              exact congrFun hact_eq r }
      have sepL_absorb : forall k, (trace k).1.1 = .sepL ->
          forall j, (trace (k + j)).1.1 = .sepL := by
        intro k hk j
        induction j with
        | zero => exact hk
        | succ j ih => exact (stepOut (k + j)).keepL ih
      have sepR_absorb : forall k, (trace k).1.1 = .sepR ->
          forall j, (trace (k + j)).1.1 = .sepR := by
        intro k hk j
        induction j with
        | zero => exact hk
        | succ j ih => exact (stepOut (k + j)).keepR ih
      by_cases hasL : exists k, (trace k).1.1 = .sepL
      . refine Exists.intro es
          (Exists.intro [a - 2, a - 1, a, a + 1, a + 2] (And.intro (by simp) ?_))
        intro t r
        have hnotR : Not ((trace t).1.1 = .sepR) := by
          intro hr
          cases hasL with
          | intro k hk =>
            by_cases hkt : k <= t
            . have heq := sepL_absorb k hk (t - k)
              have hadd : k + (t - k) = t := by omega
              rw [<- hadd, heq] at hr; cases hr
            . have heq := sepR_absorb t hr (k - t)
              have hadd : t + (k - t) = k := by omega
              rw [<- hadd, heq] at hk; cases hk
        have hinv := (trace t).2.2.2
        have hrr : r = 0 \/ r = 1 := by omega
        cases hm_t : (trace t).1.1 with
        | clus =>
          rw [hm_t] at hinv
          rcases hrr with rfl | rfl
          . rcases hinv.1 with h | h <;> rw [h] <;> simp
          . rcases hinv.2 with h | h <;> rw [h] <;> simp
        | sepL =>
          rw [hm_t] at hinv
          change sepInv (a - 1) (a + 1) ((trace t).1.2.pos 0) ((trace t).1.2.pos 1) at hinv
          rcases hrr with rfl | rfl <;> rcases hinv with h | h
          . rcases h.1 with h0 | h0 <;> change MemL ((trace t).1.2.pos 0) _ <;> rw [h0] <;>
              first | (simp; done) | (simp; left; omega)
          . rcases h.2 with h0 | h0 <;> change MemL ((trace t).1.2.pos 0) _ <;> rw [h0] <;>
              first | (simp; done) | (simp; right; right; right; right; omega)
          . rcases h.2 with h1 | h1 <;> change MemL ((trace t).1.2.pos 1) _ <;> rw [h1] <;>
              first | (simp; done) | (simp; right; right; right; right; omega)
          . rcases h.1 with h1 | h1 <;> change MemL ((trace t).1.2.pos 1) _ <;> rw [h1] <;>
              first | (simp; done) | (simp; left; omega)
        | sepR => exact absurd hm_t hnotR
      . refine Exists.intro es
          (Exists.intro [a - 1, a, a + 1, a + 2, a + 3] (And.intro (by simp) ?_))
        intro t r
        have hnotL : Not ((trace t).1.1 = .sepL) := fun hl => hasL (Exists.intro t hl)
        have hinv := (trace t).2.2.2
        have hrr : r = 0 \/ r = 1 := by omega
        cases hm_t : (trace t).1.1 with
        | clus =>
          rw [hm_t] at hinv
          rcases hrr with rfl | rfl
          . rcases hinv.1 with h | h <;> rw [h] <;> simp
          . rcases hinv.2 with h | h <;> rw [h] <;> simp
        | sepL => exact absurd hm_t hnotL
        | sepR =>
          rw [hm_t] at hinv
          change sepInv a (a + 2) ((trace t).1.2.pos 0) ((trace t).1.2.pos 1) at hinv
          rcases hrr with rfl | rfl <;> rcases hinv with h | h
          . rcases h.1 with h0 | h0 <;> change MemL ((trace t).1.2.pos 0) _ <;> rw [h0] <;>
              first | (simp; done) | (simp; right; right; right; right; omega)
          . rcases h.2 with h0 | h0 <;> change MemL ((trace t).1.2.pos 0) _ <;> rw [h0] <;>
              first | (simp; done) | (simp; right; right; right; right; omega)
          . rcases h.2 with h1 | h1 <;> change MemL ((trace t).1.2.pos 1) _ <;> rw [h1] <;>
              first | (simp; done) | (simp; right; right; right; right; omega)
          . rcases h.1 with h1 | h1 <;> change MemL ((trace t).1.2.pos 1) _ <;> rw [h1] <;>
              first | (simp; done) | (simp; right; right; right; right; omega)
  cases buildExec with
  | intro es hex =>
    cases hex with
    | intro nodes hnm =>
      have hlen := hnm.1
      have hmem := hnm.2
      rcases hm with rfl | rfl
      . exact Exists.intro (fun t => (es.cfg t).pos)
          (And.intro (Exists.intro es (fun _ => rfl))
            (Exists.intro nodes (And.intro hlen hmem)))
      . cases fairSsync_to_fairAsync es with
        | intro ea hea =>
          refine Exists.intro (fun t => (ea.cfg t).pos)
            (And.intro (Exists.intro ea (fun _ => rfl))
              (Exists.intro nodes (And.intro hlen ?_)))
          intro k r
          have hmod : k = 3 * (k / 3) \/ k = 3 * (k / 3) + 1 \/ k = 3 * (k / 3) + 2 := by omega
          rcases hmod with h0 | h1 | h2
          . rw [h0]; dsimp only; rw [(hea (k / 3)).1]; exact hmem (k / 3) r
          . rw [h1]; dsimp only; rw [(hea (k / 3)).2.1]; exact hmem (k / 3) r
          . rw [h2]; dsimp only; rw [(hea (k / 3)).2.2]; exact hmem (k / 3) r

end PNP.OoshitaKE25
