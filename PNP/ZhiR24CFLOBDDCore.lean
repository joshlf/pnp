/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Logic.Equiv.Defs
import PNP.Bryant86OBDDCore

/-!
# CFLOBDD Core Structure, Structural Invariants, and Matched-Path Semantics (`ZhiR24`)

This module formalizes Context-Free-Language Ordered Binary Decision Diagrams (CFLOBDDs)
following Xusheng Zhi and Thomas Reps, *"Polynomial Bounds of CFLOBDDs against BDDs"*
(*ACM TOPLAS* 47(1), 2025, `doi:10.1145/3716313` / `arXiv:2406.01525v2`), Sections 2.2–2.3 and
Appendix A:

1. **Proto-CFLOBDDs (`MockProto`) and `CFLOBDD k α`:**
   - Inductive `Type 0` representation (`dc`, `fork` at level `0`; `node` with `numMiddle`,
     `numExits`, `aCallee`, `aReturn`, `bConns` at level `l + 1`), indexed by level via
     `IsProtoCFLOBDD l p`.
   - Full **Definition A.1** structural invariants `(1)`, `(2a)`, `(2b)` (global left-to-right
     compact extension without requiring local sorting of individual B-return tuples), `(4)`,
     `(5)`, and `(6)`, plus executable Boolean checkers (`isProtoCFLOBDDBool`, `isCFLOBDDBool`).
   - Hash-consed grouping deduplication (`collectSubProtos`, enforcing Invariant `(3)`) and exact
     counts `numGroupings`, `numVertices`, `numEdges`, and `numBReturnEdges`.
2. **Recursive and Operational Matched-Path Semantics:**
   - `evalProto` and `evalCFLOBDD` interpreting `2 ^ k` Boolean variables via balanced halving,
     plus `evalProto_surjective`.
   - Call-stack operational state machine (`CallFrame`, `NodePos`, `MatchedState`, `matchedStep`)
     modeling the **Matched-Path Principle** and **Contextual-Interpretation Principle** (§2.2),
     proving path-length recurrence `L(l) = 5 * 2^l - 4` (Eq. (1)) and variable-count identity
     `Var(l) = 2^l` (Eq. (2)).
   - Prefix reachability `reachProto` and operational Definition 4.2 reachability
     `MatchedReachEntry`, linked via the `bitsReadBefore` invariant and Theorem 4.3(a).
-/

set_option autoImplicit false

namespace PNP.ZhiR24CFLOBDDCore

/-! ## Section 1: Balanced Half-Splitting & Prefix/Suffix Assignment Manipulation -/

/-- Extracts the first `2 ^ l` variables from a `2 ^ (l + 1)`-variable Boolean assignment. -/
def leftHalf {l : Nat} (x : Fin (2 ^ (l + 1)) → Bool) : Fin (2 ^ l) → Bool :=
  fun i => x ⟨i.val, by have hi : i.val < 2 ^ l := i.isLt; have hp := Nat.pow_succ 2 l; omega⟩

/-- Extracts the second `2 ^ l` variables from a `2 ^ (l + 1)`-variable Boolean assignment. -/
def rightHalf {l : Nat} (x : Fin (2 ^ (l + 1)) → Bool) : Fin (2 ^ l) → Bool :=
  fun i => x ⟨2 ^ l + i.val, by have hi : i.val < 2 ^ l := i.isLt; have hp := Nat.pow_succ 2 l; omega⟩

/-- Concatenates two `2 ^ l`-variable assignments into a `2 ^ (l + 1)`-variable assignment. -/
def joinHalves {l : Nat} (xL xR : Fin (2 ^ l) → Bool) : Fin (2 ^ (l + 1)) → Bool :=
  fun j =>
    if h : j.val < 2 ^ l then
      xL ⟨j.val, h⟩
    else
      xR ⟨j.val - 2 ^ l, by
        have hj : j.val < 2 ^ (l + 1) := j.isLt
        have hp := Nat.pow_succ 2 l
        omega⟩

/-- Left half of `joinHalves xL xR` recovers `xL`. -/
@[simp] theorem leftHalf_joinHalves {l : Nat} (xL xR : Fin (2 ^ l) → Bool) :
    leftHalf (joinHalves xL xR) = xL := by
  funext i
  simp [leftHalf, joinHalves, i.isLt]

/-- Right half of `joinHalves xL xR` recovers `xR`. -/
@[simp] theorem rightHalf_joinHalves {l : Nat} (xL xR : Fin (2 ^ l) → Bool) :
    rightHalf (joinHalves xL xR) = xR := by
  funext i
  have hge : ¬ (2 ^ l + i.val < 2 ^ l) := by omega
  simp [rightHalf, joinHalves, hge]

/-- Joining `leftHalf x` and `rightHalf x` recovers `x`. -/
@[simp] theorem joinHalves_left_right {l : Nat} (x : Fin (2 ^ (l + 1)) → Bool) :
    joinHalves (leftHalf x) (rightHalf x) = x := by
  funext j
  by_cases h : j.val < 2 ^ l
  · simp [joinHalves, leftHalf, h]
  · simp [joinHalves, rightHalf, h, show 2 ^ l + (j.val - 2 ^ l) = j.val by omega]

/-- Concatenates a prefix assignment `α : Fin d → Bool` and suffix `β : Fin (n - d) → Bool`. -/
def joinAssign {n d : Nat} (_hd : d ≤ n) (α : Fin d → Bool) (β : Fin (n - d) → Bool) :
    Fin n → Bool :=
  fun i =>
    if h : i.val < d then
      α ⟨i.val, h⟩
    else
      β ⟨i.val - d, by have hi := i.isLt; omega⟩

/-- Extracts the `d`-bit prefix of an `n`-bit assignment (`d ≤ n`). -/
def takePrefix {n d : Nat} (hd : d ≤ n) (x : Fin n → Bool) : Fin d → Bool :=
  fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩

/-- Extracts a `w`-bit slice starting at offset `j` from an `n`-bit assignment (`j + w ≤ n`). -/
def sliceAssign {n j w : Nat} (hjw : j + w ≤ n) (x : Fin n → Bool) : Fin w → Bool :=
  fun i => x ⟨j + i.val, by have hi := i.isLt; omega⟩

/-- Overwrites the `w`-bit window `[j, j + w)` of `x` with `y` (`j + w ≤ n`). -/
def spliceAssign {n j w : Nat} (_hjw : j + w ≤ n) (x : Fin n → Bool) (y : Fin w → Bool) :
    Fin n → Bool :=
  fun i =>
    if _h1 : j ≤ i.val then
      if _h2 : i.val < j + w then
        y ⟨i.val - j, by omega⟩
      else
        x i
    else
      x i

/-- Taking the slice of `spliceAssign` recovers `y`. -/
@[simp] theorem sliceAssign_spliceAssign {n j w : Nat} (hjw : j + w ≤ n)
    (x : Fin n → Bool) (y : Fin w → Bool) :
    sliceAssign hjw (spliceAssign hjw x y) = y := by
  funext i
  have h1 : j ≤ j + i.val := by omega
  have h2 : j + i.val < j + w := by have hi := i.isLt; omega
  simp [sliceAssign, spliceAssign, h1, h2]

/-- `spliceAssign` leaves all indices `< j` unchanged. -/
theorem spliceAssign_lt {n j w : Nat} (hjw : j + w ≤ n) (x : Fin n → Bool) (y : Fin w → Bool)
    {i : Fin n} (hi : i.val < j) :
    spliceAssign hjw x y i = x i := by
  have hnot : ¬ j ≤ i.val := by omega
  simp [spliceAssign, hnot]

/-- `spliceAssign` leaves all indices `≥ j + w` unchanged. -/
theorem spliceAssign_ge {n j w : Nat} (hjw : j + w ≤ n) (x : Fin n → Bool) (y : Fin w → Bool)
    {i : Fin n} (hi : j + w ≤ i.val) :
    spliceAssign hjw x y i = x i := by
  have hnot : ¬ i.val < j + w := by omega
  by_cases h1 : j ≤ i.val
  · simp [spliceAssign, h1, hnot]
  · simp [spliceAssign, h1]

/-! ## Section 2: `MockProto`, `CFLOBDD`, and Definition A.1 Structural Invariants -/

/-- A mock-proto-CFLOBDD grouping (Definitions 2.2 and 2.3):
- Level `0`: either a don't-care grouping `dc` (1 exit) or a fork grouping `fork` (2 exits).
- Level `l + 1`: a `node` grouping with `numMiddle` middle vertices, `numExits` exit vertices,
  an A-callee `aCallee` with return tuple `aReturn`, and a list `bConns` of `(bCallee, bReturn)`
  B-connections. -/
inductive MockProto : Type where
  | dc : MockProto
  | fork : MockProto
  | node (numMiddle numExits : Nat) (aCallee : MockProto)
      (aReturn : List Nat) (bConns : List (MockProto × List Nat)) : MockProto
  deriving Repr

mutual
  /-- Structural decidable equality on `MockProto`. -/
  def MockProto.decEq : (p q : MockProto) → Decidable (p = q)
    | .dc, .dc => isTrue rfl
    | .dc, .fork => isFalse (by intro h; cases h)
    | .dc, .node _ _ _ _ _ => isFalse (by intro h; cases h)
    | .fork, .dc => isFalse (by intro h; cases h)
    | .fork, .fork => isTrue rfl
    | .fork, .node _ _ _ _ _ => isFalse (by intro h; cases h)
    | .node _ _ _ _ _, .dc => isFalse (by intro h; cases h)
    | .node _ _ _ _ _, .fork => isFalse (by intro h; cases h)
    | .node m₁ e₁ a₁ r₁ b₁, .node m₂ e₂ a₂ r₂ b₂ =>
      if hm : m₁ = m₂ then
        if he : e₁ = e₂ then
          match MockProto.decEq a₁ a₂ with
          | isTrue ha =>
            if hr : r₁ = r₂ then
              match MockProto.decEqBConns b₁ b₂ with
              | isTrue hb => isTrue (by subst hm he ha hr hb; rfl)
              | isFalse hb => isFalse (by intro h; cases h; exact hb rfl)
            else isFalse (by intro h; cases h; exact hr rfl)
          | isFalse ha => isFalse (by intro h; cases h; exact ha rfl)
        else isFalse (by intro h; cases h; exact he rfl)
      else isFalse (by intro h; cases h; exact hm rfl)

  /-- Structural decidable equality on `List (MockProto × List Nat)`. -/
  def MockProto.decEqBConns : (xs ys : List (MockProto × List Nat)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | (p₁, r₁) :: xs, (p₂, r₂) :: ys =>
      match MockProto.decEq p₁ p₂ with
      | isTrue hp =>
        if hr : r₁ = r₂ then
          match MockProto.decEqBConns xs ys with
          | isTrue hxy => isTrue (by subst hp hr hxy; rfl)
          | isFalse hxy => isFalse (by intro h; cases h; exact hxy rfl)
        else isFalse (by intro h; cases h; exact hr rfl)
      | isFalse hp => isFalse (by intro h; cases h; exact hp rfl)
end

instance : DecidableEq MockProto := MockProto.decEq

/-- Number of exit vertices of a `MockProto` grouping. -/
def MockProto.numExits : MockProto → Nat
  | .dc => 1
  | .fork => 2
  | .node _ numExits _ _ _ => numExits

/-- Number of middle vertices of a `MockProto` grouping. -/
def MockProto.numMiddle : MockProto → Nat
  | .dc => 0
  | .fork => 0
  | .node numMiddle _ _ _ _ => numMiddle

/-- Checks Definition A.1 Invariant (2a) and (2b) for one B-return tuple `rt` relative to the
compact frontier `next` (representing the set `{0, ..., next - 1}` of previously seen exits).
Requires `rt.length = bExits`, `rt.Nodup`, and that the subsequence of entries `≥ next` is
exactly `[next, next + 1, ..., next + r - 1]`. -/
def bReturnCompactStep (next bExits : Nat) (rt : List Nat) : Option Nat :=
  if rt.length == bExits && rt.Nodup then
    let fresh := rt.filter (fun x => decide (next ≤ x))
    if fresh == List.range' next fresh.length then
      some (next + fresh.length)
    else
      none
  else
    none

/-- Sequentially validates all B-return tuples against Definition A.1 Invariant (2a)-(2b),
returning the final compact frontier (which equals the total number of reachable exit indices). -/
def scanBConns (next : Nat) : List (MockProto × List Nat) → Option Nat
  | [] => some next
  | (b, rt) :: rest =>
    match bReturnCompactStep next b.numExits rt with
    | some next' => scanBConns next' rest
    | none => none

/-- Definition A.1 Structural Invariants (1), (2a), (2b), and (4) at level `l` on `MockProto`.
Invariant (3) (no separate instances of equal proto-CFLOBDDs) holds automatically when counting
distinct sub-proto-CFLOBDDs via `collectSubProtos`. -/
def IsProtoCFLOBDD : Nat → MockProto → Prop
  | 0, .dc => True
  | 0, .fork => True
  | l + 1, .node numMiddle numExits aCallee aReturn bConns =>
    IsProtoCFLOBDD l aCallee ∧
    (∀ c ∈ bConns, IsProtoCFLOBDD l c.1) ∧
    1 ≤ numExits ∧
    numMiddle = aCallee.numExits ∧
    aReturn = List.range numMiddle ∧
    bConns.length = numMiddle ∧
    scanBConns 0 bConns = some numExits ∧
    bConns.Nodup
  | _, _ => False

/-- Executable Boolean decision procedure for `IsProtoCFLOBDD`. -/
def isProtoCFLOBDDBool : Nat → MockProto → Bool
  | 0, .dc => true
  | 0, .fork => true
  | l + 1, .node numMiddle numExits aCallee aReturn bConns =>
    isProtoCFLOBDDBool l aCallee &&
    bConns.all (fun c => isProtoCFLOBDDBool l c.1) &&
    decide (1 ≤ numExits) &&
    decide (numMiddle = aCallee.numExits) &&
    decide (aReturn = List.range numMiddle) &&
    decide (bConns.length = numMiddle) &&
    decide (scanBConns 0 bConns = some numExits) &&
    decide bConns.Nodup
  | _, _ => false

/-- Helper equivalence for `List.all` on `bConns` checking `isProtoCFLOBDDBool`. -/
theorem all_isProtoCFLOBDDBool_iff {l : Nat}
    (ih : ∀ c : MockProto, isProtoCFLOBDDBool l c = true ↔ IsProtoCFLOBDD l c)
    (bConns : List (MockProto × List Nat)) :
    bConns.all (fun c => isProtoCFLOBDDBool l c.1) = true ↔
      ∀ c ∈ bConns, IsProtoCFLOBDD l c.1 := by
  rw [List.all_eq_true]
  exact ⟨fun h c hc => (ih c.1).mp (h c hc), fun h c hc => (ih c.1).mpr (h c hc)⟩

/-- `isProtoCFLOBDDBool l p = true` iff `IsProtoCFLOBDD l p`. -/
theorem isProtoCFLOBDDBool_iff :
    ∀ (l : Nat) (p : MockProto), isProtoCFLOBDDBool l p = true ↔ IsProtoCFLOBDD l p
  | 0, .dc => by simp [isProtoCFLOBDDBool, IsProtoCFLOBDD]
  | 0, .fork => by simp [isProtoCFLOBDDBool, IsProtoCFLOBDD]
  | 0, .node _ _ _ _ _ => by simp [isProtoCFLOBDDBool, IsProtoCFLOBDD]
  | l + 1, .dc => by simp [isProtoCFLOBDDBool, IsProtoCFLOBDD]
  | l + 1, .fork => by simp [isProtoCFLOBDDBool, IsProtoCFLOBDD]
  | l + 1, .node numMiddle numExits aCallee aReturn bConns => by
    unfold isProtoCFLOBDDBool IsProtoCFLOBDD
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    rw [isProtoCFLOBDDBool_iff l aCallee,
      all_isProtoCFLOBDDBool_iff (fun c => isProtoCFLOBDDBool_iff l c) bConns]

instance (l : Nat) (p : MockProto) : Decidable (IsProtoCFLOBDD l p) :=
  decidable_of_iff (isProtoCFLOBDDBool l p = true) (isProtoCFLOBDDBool_iff l p)

/-- Every valid proto-CFLOBDD has at least one exit vertex (`1 ≤ p.numExits`). -/
theorem IsProtoCFLOBDD.numExits_pos {l : Nat} {p : MockProto} (hp : IsProtoCFLOBDD l p) :
    1 ≤ p.numExits := by
  cases l with
  | zero =>
    cases p with
    | dc => exact Nat.le_refl 1
    | fork => decide
    | node => exact False.elim hp
  | succ l' =>
    cases p with
    | dc => exact False.elim hp
    | fork => exact False.elim hp
    | node _ _ _ _ _ => exact hp.2.2.1

/-- Evaluates a level-`l` `MockProto` on `2 ^ l` Boolean inputs, returning the exit index. -/
def evalProto : (l : Nat) → MockProto → (Fin (2 ^ l) → Bool) → Nat
  | 0, .dc, _ => 0
  | 0, .fork, x => if x ⟨0, by decide⟩ then 1 else 0
  | l + 1, .node _ _ aCallee _ bConns, x =>
    let mid := evalProto l aCallee (leftHalf x)
    match bConns[mid]? with
    | some (bCallee, bRet) =>
      let bExit := evalProto l bCallee (rightHalf x)
      bRet[bExit]?.getD 0
    | none => 0
  | _, _, _ => 0

/-- Helper: `bReturnCompactStep` increases `next` monotonically and yields elements `< next'`. -/
theorem bReturnCompactStep_spec {next next' bExits : Nat} {rt : List Nat}
    (h : bReturnCompactStep next bExits rt = some next') :
    next ≤ next' ∧
    rt.length = bExits ∧
    rt.Nodup ∧
    rt.filter (fun x => decide (next ≤ x)) = List.range' next (next' - next) ∧
    (∀ x ∈ rt, x < next') ∧
    (∀ y, next ≤ y → y < next' → y ∈ rt) := by
  unfold bReturnCompactStep at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  split_ifs at h with h1 h2
  · cases h
    rcases h1 with ⟨hlen, hnodup⟩
    set fresh := rt.filter (fun x => decide (next ≤ x))
    have hsub : next + fresh.length - next = fresh.length := by omega
    refine ⟨by omega, hlen, hnodup, ?_, ?_, ?_⟩
    · rw [hsub]; exact h2
    · intro x hx
      by_cases hle : next ≤ x
      · have hmem : x ∈ fresh := List.mem_filter.mpr ⟨hx, decide_eq_true hle⟩
        rw [h2, List.mem_range'_1] at hmem
        omega
      · omega
    · intro y hy1 hy2
      have hmem : y ∈ List.range' next fresh.length := by
        rw [List.mem_range'_1]
        exact ⟨hy1, by omega⟩
      rw [← h2] at hmem
      exact (List.mem_filter.mp hmem).1

/-- Helper: `scanBConns` monotonicity and in-bounds / surjectivity properties across a B-list. -/
theorem scanBConns_spec :
    ∀ (conns : List (MockProto × List Nat)) (next nextFinal : Nat),
      scanBConns next conns = some nextFinal →
      next ≤ nextFinal ∧
      (∀ (j : Nat) (hj : j < conns.length),
        let c := conns[j]
        c.2.length = c.1.numExits ∧
        c.2.Nodup ∧
        (∀ x ∈ c.2, x < nextFinal)) ∧
      (∀ y, next ≤ y → y < nextFinal → ∃ (j : Nat) (_hj : j < conns.length), y ∈ conns[j].2)
  | [], next, nextFinal, h => by
    simp only [scanBConns, Option.some.injEq] at h
    subst h
    exact ⟨Nat.le_refl _, fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun y h1 h2 => by omega⟩
  | (b, rt) :: rest, next, nextFinal, h => by
    unfold scanBConns at h
    cases hstep : bReturnCompactStep next b.numExits rt with
    | none => rw [hstep] at h; cases h
    | some next' =>
      rw [hstep] at h
      have hs := bReturnCompactStep_spec hstep
      have ih := scanBConns_spec rest next' nextFinal h
      refine ⟨Nat.le_trans hs.1 ih.1, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          refine ⟨hs.2.1, hs.2.2.1, fun x hx => Nat.lt_of_lt_of_le (hs.2.2.2.2.1 x hx) ih.1⟩
        | succ j' =>
          exact ih.2.1 j' (Nat.succ_lt_succ_iff.mp hj)
      · intro y hy1 hy2
        by_cases hlt : y < next'
        · exact ⟨0, Nat.zero_lt_succ _, hs.2.2.2.2.2 y hy1 hlt⟩
        · obtain ⟨j', hj', hmem⟩ := ih.2.2 y (by omega) hy2
          exact ⟨j' + 1, Nat.succ_lt_succ hj', hmem⟩

/-- Prefix frontier at index `j` during `scanBConns`, giving exact local bounds for Invariant (2b). -/
def scanPrefixFrontier (next : Nat) : List (MockProto × List Nat) → Nat → Nat
  | [], _ => next
  | _, 0 => next
  | (b, rt) :: rest, j + 1 =>
    match bReturnCompactStep next b.numExits rt with
    | some next' => scanPrefixFrontier next' rest j
    | none => next

/-- Detailed local frontier invariant at every index `j < conns.length` of `scanBConns`. -/
theorem scanPrefixFrontier_spec :
    ∀ (conns : List (MockProto × List Nat)) (next nextFinal : Nat)
      (_hscan : scanBConns next conns = some nextFinal) (j : Nat) (hj : j < conns.length),
      let n_j := scanPrefixFrontier next conns j
      let n_next := scanPrefixFrontier next conns (j + 1)
      let rt := conns[j].2
      next ≤ n_j ∧
      n_j ≤ n_next ∧
      n_next ≤ nextFinal ∧
      rt.length = conns[j].1.numExits ∧
      rt.Nodup ∧
      rt.filter (fun x => decide (n_j ≤ x)) = List.range' n_j (n_next - n_j) ∧
      (∀ x ∈ rt, x < n_next) ∧
      (∀ y, next ≤ y → y < n_j →
        ∃ (j' : Nat) (hj' : j' < j), y ∈ (conns[j']'(Nat.lt_trans hj' hj)).2) ∧
      (∀ y, n_j ≤ y → y < n_next → y ∈ rt)
  | [], _, _, _, _, hj => by cases hj
  | (b, rt) :: rest, next, nextFinal, hscan, j, hj => by
    unfold scanBConns at hscan
    cases hstep : bReturnCompactStep next b.numExits rt with
    | none => rw [hstep] at hscan; cases hscan
    | some next' =>
      rw [hstep] at hscan
      have hs := bReturnCompactStep_spec hstep
      have hrest := scanBConns_spec rest next' nextFinal hscan
      cases j with
      | zero =>
        cases rest with
        | nil =>
          simp only [scanPrefixFrontier, hstep]
          simp only [scanBConns, Option.some.injEq] at hscan
          subst hscan
          refine ⟨Nat.le_refl _, hs.1, Nat.le_refl _, hs.2.1, hs.2.2.1, hs.2.2.2.1,
            hs.2.2.2.2.1, fun y hy1 hy2 => by omega, hs.2.2.2.2.2⟩
        | cons hd tl =>
          simp only [scanPrefixFrontier, hstep]
          refine ⟨Nat.le_refl _, hs.1, hrest.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
            hs.2.2.2.2.1, fun y hy1 hy2 => by omega, hs.2.2.2.2.2⟩
      | succ j' =>
        have ih := scanPrefixFrontier_spec rest next' nextFinal hscan j' (Nat.succ_lt_succ_iff.mp hj)
        simp only [scanPrefixFrontier, hstep] at ih ⊢
        refine ⟨Nat.le_trans hs.1 ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1,
          ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1, ?_, ih.2.2.2.2.2.2.2.2⟩
        intro y hy1 hy2
        by_cases hlt : y < next'
        · exact ⟨0, Nat.zero_lt_succ _, hs.2.2.2.2.2 y hy1 hlt⟩
        · obtain ⟨j'', hj'', hmem⟩ := ih.2.2.2.2.2.2.2.1 y (by omega) hy2
          exact ⟨j'' + 1, Nat.succ_lt_succ hj'', hmem⟩

/-- Evaluation of a valid `MockProto` at level `l` always returns an exit index `< p.numExits`. -/
theorem evalProto_lt :
    ∀ {l : Nat} {p : MockProto} (_hp : IsProtoCFLOBDD l p) (x : Fin (2 ^ l) → Bool),
      evalProto l p x < p.numExits
  | 0, .dc, _, _ => Nat.zero_lt_one
  | 0, .fork, _, x => by
    unfold evalProto MockProto.numExits
    cases x ⟨0, by decide⟩ <;> decide
  | 0, .node _ _ _ _ _, hp, _ => False.elim hp
  | _ + 1, .dc, hp, _ => False.elim hp
  | _ + 1, .fork, hp, _ => False.elim hp
  | l + 1, .node numMiddle numExits aCallee aReturn bConns, hp, x => by
    rcases hp with ⟨ha, hb, hpos, hmid, _, hlen, hscan, _⟩
    have hmid_lt : evalProto l aCallee (leftHalf x) < bConns.length := by
      rw [hlen, hmid]
      exact evalProto_lt ha (leftHalf x)
    unfold evalProto
    dsimp only
    rw [List.getElem?_eq_getElem hmid_lt]
    cases hpair : bConns[evalProto l aCallee (leftHalf x)] with
    | mk bCallee bRet =>
      dsimp only
      have hc := (scanBConns_spec bConns 0 numExits hscan).2.1
        (evalProto l aCallee (leftHalf x)) hmid_lt
      rw [hpair] at hc
      dsimp only at hc
      have hb_valid : IsProtoCFLOBDD l bCallee := by
        have hmem : (bCallee, bRet) ∈ bConns := hpair ▸ List.getElem_mem hmid_lt
        exact hb (bCallee, bRet) hmem
      have hexit_lt : evalProto l bCallee (rightHalf x) < bRet.length := by
        rw [hc.1]
        exact evalProto_lt hb_valid (rightHalf x)
      rw [List.getElem?_eq_getElem hexit_lt]
      exact hc.2.2 bRet[evalProto l bCallee (rightHalf x)] (List.getElem_mem hexit_lt)

/-- Evaluation of every valid `MockProto` at level `l` is surjective onto `Fin p.numExits`. -/
theorem evalProto_surjective :
    ∀ {l : Nat} {p : MockProto} (_hp : IsProtoCFLOBDD l p) (e : Nat) (_he : e < p.numExits),
      ∃ x : Fin (2 ^ l) → Bool, evalProto l p x = e
  | 0, .dc, _, e, he => by
    have he0 : e = 0 := by simp [MockProto.numExits] at he; omega
    subst he0
    exact ⟨fun _ => false, rfl⟩
  | 0, .fork, _, e, he => by
    have he2 : e < 2 := by simpa [MockProto.numExits] using he
    match e with
    | 0 => exact ⟨fun _ => false, rfl⟩
    | 1 => exact ⟨fun _ => true, rfl⟩
    | _ + 2 => omega
  | 0, .node _ _ _ _ _, hp, _, _ => False.elim hp
  | _ + 1, .dc, hp, _, _ => False.elim hp
  | _ + 1, .fork, hp, _, _ => False.elim hp
  | l + 1, .node numMiddle numExits aCallee aReturn bConns, hp, e, he => by
    rcases hp with ⟨ha, hb, hpos, hmid, _, hlen, hscan, _⟩
    have hsc := scanBConns_spec bConns 0 numExits hscan
    obtain ⟨j, hj, hmem⟩ := hsc.2.2 e (Nat.zero_le e) he
    have hj_a : j < aCallee.numExits := by omega
    obtain ⟨xL, hxL⟩ := evalProto_surjective ha j hj_a
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    have hb_valid : IsProtoCFLOBDD l bConns[j].1 := hb bConns[j] (List.getElem_mem hj)
    have hidx_b : idx < bConns[j].1.numExits := by
      have hc := hsc.2.1 j hj
      omega
    obtain ⟨xR, hxR⟩ := evalProto_surjective hb_valid idx hidx_b
    refine ⟨joinHalves xL xR, ?_⟩
    unfold evalProto
    dsimp only
    rw [leftHalf_joinHalves, rightHalf_joinHalves, hxL, List.getElem?_eq_getElem hj]
    dsimp only
    rw [hxR, List.getElem?_eq_getElem hidx]
    exact hget

/-- A full `k`-level CFLOBDD (Definitions 2.2 and A.1) over value domain `α`:
the level-`k` outermost proto-CFLOBDD together with its `valTuple : List α`. -/
structure CFLOBDD (k : Nat) (α : Type) where
  -- Outermost level-`k` proto-CFLOBDD grouping.
  proto : MockProto
  -- Terminal value tuple mapping each exit vertex of `proto` to a value in `α`.
  valTuple : List α
  deriving DecidableEq, Repr

/-- Definition A.1 Structural Invariants (5) and (6) on a `CFLOBDD k α`:
`C.proto` is a valid level-`k` proto-CFLOBDD, and `C.valTuple` maps each exit vertex injectively
(`Nodup`) to a terminal value. -/
def IsCFLOBDD {k : Nat} {α : Type} (C : CFLOBDD k α) : Prop :=
  IsProtoCFLOBDD k C.proto ∧
  C.valTuple.length = C.proto.numExits ∧
  C.valTuple.Nodup

/-- Executable Boolean decision procedure for `IsCFLOBDD`. -/
def isCFLOBDDBool {k : Nat} {α : Type} [DecidableEq α] (C : CFLOBDD k α) : Bool :=
  isProtoCFLOBDDBool k C.proto &&
  decide (C.valTuple.length = C.proto.numExits) &&
  decide C.valTuple.Nodup

/-- `isCFLOBDDBool C = true` iff `IsCFLOBDD C`. -/
theorem isCFLOBDDBool_iff {k : Nat} {α : Type} [DecidableEq α] (C : CFLOBDD k α) :
    isCFLOBDDBool C = true ↔ IsCFLOBDD C := by
  unfold isCFLOBDDBool IsCFLOBDD
  simp only [Bool.and_eq_true, decide_eq_true_eq, isProtoCFLOBDDBool_iff, and_assoc]

instance {k : Nat} {α : Type} [DecidableEq α] (C : CFLOBDD k α) : Decidable (IsCFLOBDD C) :=
  decidable_of_iff (isCFLOBDDBool C = true) (isCFLOBDDBool_iff C)

/-- Evaluates a `CFLOBDD k α` on an assignment to `2 ^ k` Boolean variables. -/
def evalCFLOBDD {k : Nat} {α : Type} [Inhabited α] (C : CFLOBDD k α)
    (x : Fin (2 ^ k) → Bool) : α :=
  C.valTuple[evalProto k C.proto x]?.getD default

/-- Evaluates a `CFLOBDD k α` under an explicit variable ordering `π : Equiv.Perm (Fin (2 ^ k))`,
interpreting the `i`-th variable `π i` in the `i`-th position of `C`. -/
def evalWithOrder {k : Nat} {α : Type} [Inhabited α] (π : Equiv.Perm (Fin (2 ^ k)))
    (C : CFLOBDD k α) (x : Fin (2 ^ k) → Bool) : α :=
  evalCFLOBDD C (x ∘ π)

/-! ## Section 3: Sub-Groupings (Invariant (3)) & Size Metrics (`|G|`, `|V|`, `|E|`) -/

/-- Collects all unique level-`j` sub-proto-CFLOBDDs reachable inside a level-`l` grouping `p`,
deduplicated per Definition A.1 Invariant (3) (hash-consing). -/
def collectSubProtos : Nat → MockProto → Nat → List MockProto
  | 0, p, 0 => [p]
  | 0, _, _ + 1 => []
  | l + 1, p, j =>
    if j = l + 1 then
      [p]
    else
      match p with
      | .node _ _ aCallee _ bConns =>
        (collectSubProtos l aCallee j ++
          bConns.flatMap (fun c => collectSubProtos l c.1 j)).dedup
      | _ => []

/-- Every list returned by `collectSubProtos` is duplicate-free. -/
theorem collectSubProtos_nodup :
    ∀ (l : Nat) (p : MockProto) (j : Nat), (collectSubProtos l p j).Nodup
  | 0, _, 0 => List.nodup_singleton _
  | 0, _, _ + 1 => List.nodup_nil
  | l + 1, p, j => by
    unfold collectSubProtos
    split_ifs with h
    · exact List.nodup_singleton _
    · cases p with
      | node _ _ aCallee _ bConns => exact List.nodup_dedup _
      | _ => exact List.nodup_nil

/-- Membership in `collectSubProtos` above the root level `l` is impossible (`[]`). -/
theorem collectSubProtos_gt :
    ∀ (l : Nat) (p : MockProto) {j : Nat}, l < j → collectSubProtos l p j = []
  | 0, _, _ + 1, _ => rfl
  | l + 1, p, j, hlt => by
    unfold collectSubProtos
    have hne : j ≠ l + 1 := by omega
    simp only [hne, ↓reduceIte]
    cases p with
    | dc => rfl
    | fork => rfl
    | node _ _ aCallee _ bConns =>
      dsimp only
      have hl_lt : l < j := by omega
      rw [collectSubProtos_gt l aCallee hl_lt]
      have hflat : bConns.flatMap (fun c => collectSubProtos l c.1 j) = [] := by
        induction bConns with
        | nil => rfl
        | cons c cs ih => simp [collectSubProtos_gt l c.1 hl_lt, ih]
      simp [hflat]

/-- Root grouping `p` belongs to `collectSubProtos l p l`. -/
theorem mem_collectSubProtos_self :
    ∀ (l : Nat) (p : MockProto), p ∈ collectSubProtos l p l
  | 0, _ => List.mem_singleton.mpr rfl
  | _ + 1, _ => by simp [collectSubProtos]

/-- At the root level `l`, `collectSubProtos l p l` is `[p]`. -/
theorem collectSubProtos_self (l : Nat) (p : MockProto) : collectSubProtos l p l = [p] := by
  cases l <;> simp [collectSubProtos]

/-- Every sub-grouping collected from a valid proto-CFLOBDD is itself valid at its level. -/
theorem mem_collectSubProtos_valid :
    ∀ {l : Nat} {p : MockProto}, IsProtoCFLOBDD l p →
      ∀ {j : Nat} {g : MockProto}, g ∈ collectSubProtos l p j → IsProtoCFLOBDD j g
  | 0, p, hp, 0, g, hg => by
    simp only [collectSubProtos, List.mem_singleton] at hg
    exact hg ▸ hp
  | 0, _, _, _ + 1, _, hg => by simp [collectSubProtos] at hg
  | l + 1, p, hp, j, g, hg => by
    unfold collectSubProtos at hg
    by_cases h : j = l + 1
    · subst h
      simp only [↓reduceIte, List.mem_singleton] at hg
      exact hg ▸ hp
    · simp only [h, ↓reduceIte] at hg
      cases p with
      | dc => exact False.elim hp
      | fork => exact False.elim hp
      | node _ _ aCallee _ bConns =>
        simp only [List.mem_dedup, List.mem_append, List.mem_flatMap] at hg
        rcases hp with ⟨ha, hb, _⟩
        rcases hg with hg | ⟨c, hc, hgc⟩
        · exact mem_collectSubProtos_valid ha hg
        · exact mem_collectSubProtos_valid (hb c hc) hgc

/-- At level `0`, any `collectSubProtos l p 0` of a valid grouping has length at most `2`. -/
theorem collectSubProtos_zero_length_le {l : Nat} {p : MockProto} (hp : IsProtoCFLOBDD l p) :
    (collectSubProtos l p 0).length ≤ 2 := by
  have hsub : collectSubProtos l p 0 ⊆ [.dc, .fork] := by
    intro g hg
    have hv := mem_collectSubProtos_valid hp hg
    cases g with
    | dc => simp
    | fork => simp
    | node => exact False.elim hv
  have hnodup := collectSubProtos_nodup l p 0
  calc (collectSubProtos l p 0).length
      = (collectSubProtos l p 0).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ ([MockProto.dc, MockProto.fork] : List MockProto).toFinset.card := by
        apply Finset.card_le_card
        intro g hg
        exact List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hg))
    _ ≤ 2 := by decide

/-- Sub-groupings of `aCallee` belong to `collectSubProtos` of the parent node (`j ≤ l`). -/
theorem mem_collectSubProtos_aCallee {l m e : Nat} {a : MockProto} {r : List Nat}
    {bs : List (MockProto × List Nat)} {j : Nat} (hj : j ≤ l) {g : MockProto}
    (hg : g ∈ collectSubProtos l a j) :
    g ∈ collectSubProtos (l + 1) (MockProto.node m e a r bs) j := by
  unfold collectSubProtos
  have hne : j ≠ l + 1 := by omega
  simp only [hne, ↓reduceIte, List.mem_dedup, List.mem_append]
  exact Or.inl hg

/-- Sub-groupings of any B-callee belong to `collectSubProtos` of the parent node (`j ≤ l`). -/
theorem mem_collectSubProtos_bCallee {l m e : Nat} {a : MockProto} {r : List Nat}
    {bs : List (MockProto × List Nat)} {c : MockProto × List Nat} (hc : c ∈ bs)
    {j : Nat} (hj : j ≤ l) {g : MockProto} (hg : g ∈ collectSubProtos l c.1 j) :
    g ∈ collectSubProtos (l + 1) (MockProto.node m e a r bs) j := by
  unfold collectSubProtos
  have hne : j ≠ l + 1 := by omega
  simp only [hne, ↓reduceIte, List.mem_dedup, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨c, hc, hg⟩

/-- Unfolding characterization of membership in `collectSubProtos` of a level-`(l + 1)` node. -/
theorem mem_collectSubProtos_node_iff {l m e : Nat} {a : MockProto} {r : List Nat}
    {bs : List (MockProto × List Nat)} {j : Nat} (hj : j ≤ l) {g : MockProto} :
    g ∈ collectSubProtos (l + 1) (MockProto.node m e a r bs) j ↔
      g ∈ collectSubProtos l a j ∨ ∃ c ∈ bs, g ∈ collectSubProtos l c.1 j := by
  have hne : j ≠ l + 1 := by omega
  conv_lhs => unfold collectSubProtos
  simp only [hne, ↓reduceIte, List.mem_dedup, List.mem_append, List.mem_flatMap]

/-- Distinct groupings at level `j` in a `CFLOBDD k α`. -/
def groupingsAt {k : Nat} {α : Type} (C : CFLOBDD k α) (j : Nat) : List MockProto :=
  collectSubProtos k C.proto j

/-- Total vertex count inside one grouping `g`: `1` entry + `numMiddle` + `numExits`. -/
def groupingVertices (g : MockProto) : Nat :=
  1 + g.numMiddle + g.numExits

/-- B-return edge count inside one grouping `g` (`0` at level `0`, sum of `rt.length` at level `≥ 1`). -/
def numBReturnEdges : MockProto → Nat
  | .dc => 0
  | .fork => 0
  | .node _ _ _ _ bConns => (bConns.map (fun c => c.2.length)).sum

/-- Total edge count assigned to one grouping `g`:
at level `0`, `1` edge for `dc` and `2` for `fork`; at level `≥ 1`, `1` A-call edge,
`numMiddle` A-return edges, `numMiddle` B-call edges, and `numBReturnEdges g` B-return edges. -/
def groupingEdges : MockProto → Nat
  | .dc => 1
  | .fork => 2
  | g@(.node _ _ _ _ _) => 1 + g.numMiddle + g.numMiddle + numBReturnEdges g

/-- Total number of distinct groupings `|G(C)|` across levels `0 .. k`. -/
def numGroupings {k : Nat} {α : Type} (C : CFLOBDD k α) : Nat :=
  ∑ j ∈ Finset.range (k + 1), (groupingsAt C j).length

/-- Total number of vertices `|V(C)|` across all distinct groupings of `C`. -/
def numVertices {k : Nat} {α : Type} (C : CFLOBDD k α) : Nat :=
  ∑ j ∈ Finset.range (k + 1), ((groupingsAt C j).map groupingVertices).sum

/-- Total number of edges `|E(C)|` across all distinct groupings of `C`. -/
def numEdges {k : Nat} {α : Type} (C : CFLOBDD k α) : Nat :=
  ∑ j ∈ Finset.range (k + 1), ((groupingsAt C j).map groupingEdges).sum

/-- `numBReturnEdges g` is bounded by `groupingEdges g`. -/
theorem numBReturnEdges_le_groupingEdges :
    ∀ (g : MockProto), numBReturnEdges g ≤ groupingEdges g
  | .dc => Nat.zero_le 1
  | .fork => Nat.zero_le 2
  | .node _ _ _ _ _ => by simp only [groupingEdges]; omega

/-- Sum of `List.sum (xs.map f)` bounded by `xs.length * C` when `∀ x ∈ xs, f x ≤ C`. -/
theorem list_map_sum_le_length_mul {β : Type} (f : β → Nat) (C : Nat) :
    ∀ (xs : List β), (∀ x ∈ xs, f x ≤ C) → (xs.map f).sum ≤ xs.length * C
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs := list_map_sum_le_length_mul f C xs (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Sum of `List.sum (xs.map f)` bounded by `List.sum (xs.map g)` when `∀ x ∈ xs, f x ≤ g x`. -/
theorem list_map_sum_le_sum {β : Type} (f g : β → Nat) :
    ∀ (xs : List β), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs := list_map_sum_le_sum f g xs (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Level-0 groupings of any valid `CFLOBDD` contribute at most `2` groupings, `5` vertices, and
`3` edges. -/
theorem level0_metrics_le {k : Nat} {α : Type} {C : CFLOBDD k α} (hC : IsCFLOBDD C) :
    (groupingsAt C 0).length ≤ 2 ∧
    ((groupingsAt C 0).map groupingVertices).sum ≤ 5 ∧
    ((groupingsAt C 0).map groupingEdges).sum ≤ 3 := by
  have hnodup : (groupingsAt C 0).Nodup := collectSubProtos_nodup k C.proto 0
  have hlen : (groupingsAt C 0).length ≤ 2 := collectSubProtos_zero_length_le hC.1
  have hmem : ∀ g ∈ groupingsAt C 0, g = .dc ∨ g = .fork := by
    intro g hg
    have hv := mem_collectSubProtos_valid hC.1 hg
    cases g with
    | dc => exact Or.inl rfl
    | fork => exact Or.inr rfl
    | node => exact False.elim hv
  have hpair : ∀ (f : MockProto → Nat), (xs : List MockProto) → xs.Nodup →
      (∀ g ∈ xs, g = .dc ∨ g = .fork) → (xs.map f).sum ≤ f .dc + f .fork := by
    intro f xs hn hm
    match xs with
    | [] => simp
    | [x] =>
      rcases hm x (by simp) with rfl | rfl <;> simp
    | [x, y] =>
      simp only [List.nodup_cons, List.mem_singleton] at hn
      rcases hm x (by simp) with rfl | rfl <;> rcases hm y (by simp) with rfl | rfl
      · exact False.elim (hn.1 rfl)
      · simp
      · simp; omega
      · exact False.elim (hn.1 rfl)
    | x :: y :: z :: _ =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn
      rcases hm x (by simp) with rfl | rfl <;>
        rcases hm y (by simp) with rfl | rfl <;>
        rcases hm z (by simp) with rfl | rfl <;>
        simp_all
  refine ⟨hlen, ?_, ?_⟩
  · have h := hpair groupingVertices (groupingsAt C 0) hnodup hmem
    have hval : groupingVertices .dc + groupingVertices .fork = 5 := by decide
    omega
  · have h := hpair groupingEdges (groupingsAt C 0) hnodup hmem
    have hval : groupingEdges .dc + groupingEdges .fork = 3 := by decide
    omega

/-! ## Section 4: Matched-Path Stack Semantics (§2.2) & Prefix Reachability (`reachProto`) -/

/-- A pending call frame connecting a caller at level `callerLevel` (`≥ 1`) to a callee at
level `callerLevel - 1`. -/
structure CallFrame where
  -- Level of the caller grouping (`≥ 1`).
  callerLevel : Nat
  -- Caller grouping.
  parent : MockProto
  -- `false` inside the A-connection; `true` inside a B-connection.
  isB : Bool
  -- Middle vertex index when `isB = true`.
  midIdx : Nat
  deriving DecidableEq, Repr

/-- Vertex position inside a grouping. -/
inductive NodePos : Type where
  | entry : NodePos
  | middle (m : Nat) : NodePos
  | exit (e : Nat) : NodePos
  deriving DecidableEq, Repr

/-- Operational execution state inside a level-`k` CFLOBDD matched path (§2.2 (a)–(c)). -/
structure MatchedState where
  -- Current grouping level (`≤ k`).
  level : Nat
  -- Call stack of enclosing caller frames (head is closest caller at `level + 1`).
  stack : List CallFrame
  -- Current grouping at `level`.
  cur : MockProto
  -- Vertex kind inside `cur`.
  pos : NodePos
  deriving DecidableEq, Repr

/-- Exact number of variables read before reaching a call stack (`2 ^ (f.callerLevel - 1)` for
each `isB = true` frame). -/
def stackBitsBefore : List CallFrame → Nat
  | [] => 0
  | f :: rest =>
    stackBitsBefore rest + (if f.isB then 2 ^ (f.callerLevel - 1) else 0)

/-- Exact number of variables read before reaching `st : MatchedState`. -/
def bitsReadBefore (st : MatchedState) : Nat :=
  let locBits :=
    match st.pos with
    | .entry => 0
    | .middle _ => 2 ^ (st.level - 1)
    | .exit _ => 2 ^ st.level
  stackBitsBefore st.stack + locBits

/-- Well-formedness of a call stack connecting root level `k` down to `level`. -/
def ValidStack (k : Nat) : Nat → List CallFrame → Prop
  | lvl, [] => lvl = k
  | lvl, f :: rest => f.callerLevel = lvl + 1 ∧ ValidStack k (lvl + 1) rest

/-- Every valid stack satisfies `stackBitsBefore s + 2 ^ lvl ≤ 2 ^ k`. -/
theorem stackBitsBefore_lt :
    ∀ {k lvl : Nat} {s : List CallFrame}, ValidStack k lvl s →
      stackBitsBefore s + 2 ^ lvl ≤ 2 ^ k
  | _, _, [], h => by subst h; simp [stackBitsBefore]
  | k, lvl, f :: rest, ⟨hf, hrest⟩ => by
    have ih := stackBitsBefore_lt hrest
    rw [Nat.pow_succ] at ih
    unfold stackBitsBefore
    rw [hf, Nat.add_sub_cancel]
    by_cases hb : f.isB = true
    · simp only [hb, ↓reduceIte]; omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < 2 ^ lvl := Nat.two_pow_pos lvl
      omega

/-- At any `.entry` state on a valid stack, `lvl ≤ k`, `bitsReadBefore < 2 ^ k`, and `2 ^ lvl`
divides `bitsReadBefore`. -/
theorem bitsReadBefore_entry_spec {k : Nat} (st : MatchedState)
    (hstk : ValidStack k st.level st.stack) (hpos : st.pos = NodePos.entry) :
    st.level ≤ k ∧ bitsReadBefore st < 2 ^ k ∧ 2 ^ st.level ∣ bitsReadBefore st := by
  have hle_and_dvd : ∀ {lvl : Nat} {s : List CallFrame}, ValidStack k lvl s →
      lvl ≤ k ∧ 2 ^ lvl ∣ stackBitsBefore s := by
    intro lvl s hs
    induction s generalizing lvl with
    | nil => subst hs; exact ⟨le_rfl, Nat.dvd_zero _⟩
    | cons f rest ih =>
      rcases hs with ⟨hf, hrest⟩
      obtain ⟨hlk, hdvd⟩ := ih hrest
      refine ⟨Nat.le_of_succ_le hlk, ?_⟩
      unfold stackBitsBefore
      rw [hf, Nat.add_sub_cancel]
      have hd1 : 2 ^ lvl ∣ stackBitsBefore rest :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hdvd
      by_cases hb : f.isB = true
      · simp only [hb, ↓reduceIte]
        exact Nat.dvd_add hd1 (Nat.dvd_refl _)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hd1
  obtain ⟨hlk, hdvd⟩ := hle_and_dvd hstk
  have hs := stackBitsBefore_lt hstk
  have htwo : 0 < 2 ^ st.level := Nat.two_pow_pos st.level
  have hbits : bitsReadBefore st = stackBitsBefore st.stack := by
    unfold bitsReadBefore
    rw [hpos]
    simp
  rw [hbits]
  exact ⟨hlk, by omega, hdvd⟩

/-- Single matched-path call step (rule (a) `l > 0` or rule (b), reading `0` variables). -/
def matchedCallStep (st : MatchedState) : Option MatchedState :=
  match st.level, st.cur, st.pos with
  | l + 1, .node _ _ aCallee _ _, .entry =>
    some ⟨l, ⟨l + 1, st.cur, false, 0⟩ :: st.stack, aCallee, NodePos.entry⟩
  | l + 1, .node _ _ _ _ bConns, .middle m =>
    match bConns[m]? with
    | some (bCallee, _) =>
      some ⟨l, ⟨l + 1, st.cur, true, m⟩ :: st.stack, bCallee, NodePos.entry⟩
    | none => none
  | _, _, _ => none

/-- Single matched-path return step (rule (c) `l < k`, reading `0` variables). -/
def matchedReturnStep (st : MatchedState) : Option MatchedState :=
  match st.stack, st.pos with
  | f :: rest, .exit e =>
    if f.callerLevel = st.level + 1 then
      match f.parent with
      | .node _ _ _ aReturn bConns =>
        if !f.isB then
          some ⟨st.level + 1, rest, f.parent, NodePos.middle (aReturn[e]?.getD e)⟩
        else
          match bConns[f.midIdx]? with
          | some (_, bRet) =>
            match bRet[e]? with
            | some e' => some ⟨st.level + 1, rest, f.parent, NodePos.exit e'⟩
            | none => none
          | none => none
      | _ => none
    else
      none
  | _, _ => none

/-- Single matched-path variable-read step at level `0` (rule (a) `l = 0`, consuming `1` bit). -/
def matchedReadStep (b : Bool) (st : MatchedState) : Option MatchedState :=
  match st.level, st.cur, st.pos with
  | 0, .dc, .entry => some ⟨0, st.stack, .dc, NodePos.exit 0⟩
  | 0, .fork, .entry => some ⟨0, st.stack, .fork, NodePos.exit (if b then 1 else 0)⟩
  | _, _, _ => none

/-- Single general matched-path step consuming a prefix of the remaining input bits `bits`. -/
def matchedStep (st : MatchedState) (bits : List Bool) : Option (MatchedState × List Bool) :=
  match st.level, st.pos with
  | 0, .entry =>
    match bits with
    | b :: rest => (matchedReadStep b st).map (fun st' => (st', rest))
    | [] => none
  | _ + 1, .entry => (matchedCallStep st).map (fun st' => (st', bits))
  | _ + 1, .middle _ => (matchedCallStep st).map (fun st' => (st', bits))
  | _, .exit _ => (matchedReturnStep st).map (fun st' => (st', bits))
  | _, _ => none

/-- Exact matched-path edge length `L(l) = 5 * 2 ^ l - 4` from Eq. (1) (§2.2). -/
def matchedPathLen (l : Nat) : Nat := 5 * 2 ^ l - 4

/-- `matchedPathLen` satisfies the paper's recurrence Eq. (1): `L(0) = 1` and
`L(l + 1) = 2 * L(l) + 4`. -/
theorem matchedPathLen_recurrence (l : Nat) :
    matchedPathLen 0 = 1 ∧ matchedPathLen (l + 1) = 2 * matchedPathLen l + 4 := by
  refine ⟨rfl, ?_⟩
  unfold matchedPathLen
  have hpow : 1 ≤ 2 ^ l := Nat.two_pow_pos l
  rw [Nat.pow_succ]
  omega

/-- Iterated execution of `matchedStep` for `steps` steps. -/
def matchedRun : Nat → MatchedState → List Bool → Option (MatchedState × List Bool)
  | 0, st, bits => some (st, bits)
  | steps + 1, st, bits =>
    match matchedStep st bits with
    | some (st', bits') => matchedRun steps st' bits'
    | none => none

/-- Composition of `matchedRun` across sequential step counts. -/
theorem matchedRun_add :
    ∀ (s₁ s₂ : Nat) (st st₁ : MatchedState) (b b₁ : List Bool),
      matchedRun s₁ st b = some (st₁, b₁) →
      matchedRun (s₁ + s₂) st b = matchedRun s₂ st₁ b₁
  | 0, _, st, st₁, b, b₁, h => by
    simp only [matchedRun, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | s₁ + 1, s₂, st, st₁, b, b₁, h => by
    have hstep : ∃ st' b', matchedStep st b = some (st', b') ∧
        matchedRun s₁ st' b' = some (st₁, b₁) := by
      unfold matchedRun at h
      cases hm : matchedStep st b with
      | none => rw [hm] at h; cases h
      | some p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩
    obtain ⟨st', b', h1, h2⟩ := hstep
    rw [Nat.add_right_comm, matchedRun, h1]
    exact matchedRun_add s₁ s₂ st' st₁ b' b₁ h2

/-- Multi-step operational traversal of a valid level-`l` grouping inside any stack `s`
interprets `2 ^ l` variables (`Var(l) = 2 ^ l`, Eq. (2)), takes exact length `5 * 2 ^ l - 4`
(Eq. (1)), and returns to `exit (evalProto l cur x)`. -/
theorem matchedRun_evalProto :
    ∀ (l : Nat) (s : List CallFrame) (cur : MockProto),
      IsProtoCFLOBDD l cur →
      ∀ (x : Fin (2 ^ l) → Bool) (tail : List Bool),
        matchedRun (matchedPathLen l) ⟨l, s, cur, NodePos.entry⟩
          (List.ofFn x ++ tail) =
        some (⟨l, s, cur, NodePos.exit (evalProto l cur x)⟩, tail)
  | 0, s, .dc, _, x, tail => by
    have hx : List.ofFn x = [x ⟨0, by decide⟩] := List.ofFn_succ
    rw [hx]
    rfl
  | 0, s, .fork, _, x, tail => by
    have hx : List.ofFn x = [x ⟨0, by decide⟩] := List.ofFn_succ
    rw [hx]
    rfl
  | 0, _, .node _ _ _ _ _, hcur, _, _ => False.elim hcur
  | _ + 1, _, .dc, hcur, _, _ => False.elim hcur
  | _ + 1, _, .fork, hcur, _, _ => False.elim hcur
  | l + 1, s, .node numMiddle numExits aCallee aReturn bConns, hcur, x, tail => by
    rcases hcur with ⟨ha, hb, hpos, hmid, haRet, hlen, hscan, _⟩
    have hpow_split : List.ofFn x = List.ofFn (leftHalf x) ++ List.ofFn (rightHalf x) := by
      apply List.ext_getElem
      · have h1 : (List.ofFn x).length = 2 ^ (l + 1) := List.length_ofFn
        have h2 : (List.ofFn (leftHalf x)).length = 2 ^ l := List.length_ofFn
        have h3 : (List.ofFn (rightHalf x)).length = 2 ^ l := List.length_ofFn
        have hpow := Nat.pow_succ 2 l
        rw [List.length_append, h1, h2, h3, hpow]; omega
      · intro i hi1 hi2
        have h1 : (List.ofFn x).length = 2 ^ (l + 1) := List.length_ofFn
        by_cases hlt : i < 2 ^ l
        · have hlt' : i < (List.ofFn (leftHalf x)).length := by rw [List.length_ofFn]; exact hlt
          simp [List.getElem_append_left hlt', leftHalf]
        · have hge' : (List.ofFn (leftHalf x)).length ≤ i := by
            rw [List.length_ofFn]; omega
          rw [List.getElem_append_right hge']
          simp [List.length_ofFn, rightHalf, show 2 ^ l + (i - 2 ^ l) = i by omega]
    rw [hpow_split, List.append_assoc]
    have hlen_rec := (matchedPathLen_recurrence l).2
    have h_step1 : matchedStep ⟨l + 1, s,
          MockProto.node numMiddle numExits aCallee aReturn bConns, NodePos.entry⟩
        (List.ofFn (leftHalf x) ++ (List.ofFn (rightHalf x) ++ tail)) =
        some (⟨l, ⟨l + 1, MockProto.node numMiddle numExits aCallee aReturn bConns, false, 0⟩ :: s,
          aCallee, NodePos.entry⟩,
          List.ofFn (leftHalf x) ++ (List.ofFn (rightHalf x) ++ tail)) := by
      simp [matchedStep, matchedCallStep]
    have h_a := matchedRun_evalProto l
      (⟨l + 1, MockProto.node numMiddle numExits aCallee aReturn bConns, false, 0⟩ :: s)
      aCallee ha (leftHalf x) (List.ofFn (rightHalf x) ++ tail)
    set mid := evalProto l aCallee (leftHalf x)
    have hmid_lt_m : mid < numMiddle := hmid ▸ evalProto_lt ha (leftHalf x)
    have hmid_lt_b : mid < bConns.length := hlen.symm ▸ hmid_lt_m
    have h_ret1 : matchedStep ⟨l, ⟨l + 1,
          MockProto.node numMiddle numExits aCallee aReturn bConns, false, 0⟩ :: s,
          aCallee, NodePos.exit mid⟩
        (List.ofFn (rightHalf x) ++ tail) =
        some (⟨l + 1, s, MockProto.node numMiddle numExits aCallee aReturn bConns,
          NodePos.middle mid⟩, List.ofFn (rightHalf x) ++ tail) := by
      simp only [matchedStep, matchedReturnStep, ↓reduceIte, Bool.not_false, Option.map_some]
      have haret_mid : aReturn[mid]? = some mid := by
        rw [haRet, List.getElem?_range hmid_lt_m]
      simp [haret_mid]
    have hget_b : bConns[mid]? = some bConns[mid] := List.getElem?_eq_getElem hmid_lt_b
    cases hpair : bConns[mid] with
    | mk bCallee bRet =>
      have hb_valid : IsProtoCFLOBDD l bCallee :=
        hb (bCallee, bRet) (hpair ▸ List.getElem_mem hmid_lt_b)
      have hc := (scanBConns_spec bConns 0 numExits hscan).2.1 mid hmid_lt_b
      rw [hpair] at hc
      dsimp only at hc
      have h_call2 : matchedStep ⟨l + 1, s,
            MockProto.node numMiddle numExits aCallee aReturn bConns, NodePos.middle mid⟩
          (List.ofFn (rightHalf x) ++ tail) =
          some (⟨l, ⟨l + 1, MockProto.node numMiddle numExits aCallee aReturn bConns, true, mid⟩ :: s,
            bCallee, NodePos.entry⟩,
            List.ofFn (rightHalf x) ++ tail) := by
        simp [matchedStep, matchedCallStep, hget_b, hpair]
      have h_b := matchedRun_evalProto l
        (⟨l + 1, MockProto.node numMiddle numExits aCallee aReturn bConns, true, mid⟩ :: s)
        bCallee hb_valid (rightHalf x) tail
      set bExit := evalProto l bCallee (rightHalf x)
      have hbExit_lt : bExit < bRet.length := hc.1.symm ▸ evalProto_lt hb_valid (rightHalf x)
      have h_ret2 : matchedStep ⟨l,
            ⟨l + 1, MockProto.node numMiddle numExits aCallee aReturn bConns, true, mid⟩ :: s,
            bCallee, NodePos.exit bExit⟩ tail =
          some (⟨l + 1, s, MockProto.node numMiddle numExits aCallee aReturn bConns,
            NodePos.exit bRet[bExit]⟩, tail) := by
        simp only [matchedStep, matchedReturnStep, ↓reduceIte, Bool.not_true,
          Bool.false_eq_true, hget_b, hpair, List.getElem?_eq_getElem hbExit_lt, Option.map_some]
      have heval_eq : evalProto (l + 1)
          (MockProto.node numMiddle numExits aCallee aReturn bConns) x = bRet[bExit] := by
        unfold evalProto
        change (match bConns[mid]? with
          | some (bC, bR) => (bR[evalProto l bC (rightHalf x)]?).getD 0
          | none => 0) = bRet[bExit]
        rw [hget_b, hpair]
        dsimp only
        rw [List.getElem?_eq_getElem hbExit_lt]
        rfl
      have hlen_decomp : 2 * matchedPathLen l + 4 =
          (matchedPathLen l + ((matchedPathLen l + 1) + 1 + 1)) + 1 := by omega
      rw [heval_eq, hlen_rec, hlen_decomp]
      rw [matchedRun, h_step1]; dsimp only
      rw [matchedRun_add (matchedPathLen l) _ _ _ _ _ h_a]
      rw [matchedRun, h_ret1]; dsimp only
      rw [matchedRun, h_call2]; dsimp only
      rw [matchedRun_add (matchedPathLen l) 1 _ _ _ _ h_b]
      rw [matchedRun, h_ret2]
      rfl

/-- Operational Definition 4.2 prefix reachability: starting at the root entry of a level-`k`
grouping `root`, interpreting `j` variables `α : Fin j → Bool`, followed by `≥ 0` return steps
and `≥ 0` call steps, reaches the entry vertex of level-`l` grouping `g`. -/
def MatchedReachEntry (k : Nat) (root : MockProto) (l j : Nat)
    (α : Fin j → Bool) (g : MockProto) : Prop :=
  ∃ (s₁ s₂ : MatchedState) (steps : Nat) (s : List CallFrame),
    matchedRun steps ⟨k, [], root, NodePos.entry⟩ (List.ofFn α) = some (s₁, []) ∧
    Relation.ReflTransGen (fun a b => matchedReturnStep a = some b) s₁ s₂ ∧
    Relation.ReflTransGen (fun a b => matchedCallStep a = some b) s₂ ⟨l, s, g, NodePos.entry⟩

/-- Pure recursive formulation of reaching the level-`l` sub-proto-CFLOBDD inside a level-`k`
grouping `p` after reading `j` variables (`2 ^ l ∣ j`, `j < 2 ^ k`) according to `x`. -/
def reachProtoAt : (k : Nat) → MockProto → Nat → Nat → (Fin (2 ^ k) → Bool) → Option MockProto
  | k, p, l, j, x =>
    if k = l then
      if j = 0 then some p else none
    else
      match k, p with
      | 0, _ => none
      | k' + 1, .node _ _ aCallee _ bConns =>
        if j < 2 ^ k' then
          reachProtoAt k' aCallee l j (leftHalf x)
        else
          let mid := evalProto k' aCallee (leftHalf x)
          match bConns[mid]? with
          | some (bCallee, _) => reachProtoAt k' bCallee l (j - 2 ^ k') (rightHalf x)
          | none => none
      | _ + 1, _ => none

/-- `reachProtoAt` succeeds with a valid sub-grouping whenever `IsProtoCFLOBDD k p`, `l ≤ k`,
`j < 2 ^ k`, and `2 ^ l ∣ j`. -/
theorem reachProtoAt_isSome :
    ∀ {k : Nat} {p : MockProto} (_hp : IsProtoCFLOBDD k p) {l j : Nat}
      (_hlk : l ≤ k) (_hj : j < 2 ^ k) (_hdvd : 2 ^ l ∣ j) (x : Fin (2 ^ k) → Bool),
      ∃ g : MockProto, reachProtoAt k p l j x = some g ∧ g ∈ collectSubProtos k p l
  | k, p, hp, l, j, hlk, hj, hdvd, x => by
    by_cases hkl : k = l
    · subst hkl
      have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hj
      subst hj0
      refine ⟨p, ?_, mem_collectSubProtos_self k p⟩
      rw [reachProtoAt.eq_def]; simp
    · have hlt : l < k := Nat.lt_of_le_of_ne hlk (Ne.symm hkl)
      cases k with
      | zero => omega
      | succ k' =>
        cases p with
        | dc => exact False.elim hp
        | fork => exact False.elim hp
        | node m e aCallee aReturn bConns =>
          rcases hp with ⟨ha, hb, hpos, hmid, _, hlen, _, _⟩
          have hlk' : l ≤ k' := Nat.lt_succ_iff.mp hlt
          by_cases hhalf : j < 2 ^ k'
          · obtain ⟨g, hg, hmem⟩ := reachProtoAt_isSome ha hlk' hhalf hdvd (leftHalf x)
            refine ⟨g, ?_, mem_collectSubProtos_aCallee hlk' hmem⟩
            unfold reachProtoAt
            simp only [hkl, ↓reduceIte, hhalf]
            exact hg
          · have hge : 2 ^ k' ≤ j := Nat.le_of_not_lt hhalf
            have hj' : j - 2 ^ k' < 2 ^ k' := by rw [Nat.pow_succ] at hj; omega
            have hdvd_pow : 2 ^ l ∣ 2 ^ k' := Nat.pow_dvd_pow 2 hlk'
            have hdvd' : 2 ^ l ∣ j - 2 ^ k' := Nat.dvd_sub hdvd hdvd_pow
            set mid := evalProto k' aCallee (leftHalf x)
            have hmid_lt : mid < bConns.length := by
              rw [hlen, hmid]
              exact evalProto_lt ha (leftHalf x)
            have hget : bConns[mid]? = some bConns[mid] := List.getElem?_eq_getElem hmid_lt
            have hb_valid : IsProtoCFLOBDD k' bConns[mid].1 :=
              hb bConns[mid] (List.getElem_mem hmid_lt)
            obtain ⟨g, hg, hmem⟩ := reachProtoAt_isSome hb_valid hlk' hj' hdvd' (rightHalf x)
            refine ⟨g, ?_, mem_collectSubProtos_bCallee (List.getElem_mem hmid_lt) hlk' hmem⟩
            unfold reachProtoAt
            simp only [hkl, ↓reduceIte, hhalf]
            change (match bConns[mid]? with
              | some (bCallee, _) => reachProtoAt k' bCallee l (j - 2 ^ k') (rightHalf x)
              | none => none) = some g
            rw [hget]
            exact hg

/-- `reachProtoAt` depends only on the first `j` bits of `x`. -/
theorem reachProtoAt_eq_of_agree_lt :
    ∀ (k : Nat) (p : MockProto) (l j : Nat) (x y : Fin (2 ^ k) → Bool),
      (∀ i : Fin (2 ^ k), i.val < j → x i = y i) →
      reachProtoAt k p l j x = reachProtoAt k p l j y
  | k, p, l, j, x, y, hagree => by
    by_cases hkl : k = l
    · subst hkl
      rw [reachProtoAt.eq_def, reachProtoAt.eq_def]; simp
    · cases k with
      | zero => unfold reachProtoAt; simp [hkl]
      | succ k' =>
        cases p with
        | dc => unfold reachProtoAt; simp [hkl]
        | fork => unfold reachProtoAt; simp [hkl]
        | node m e aCallee aReturn bConns =>
          unfold reachProtoAt
          simp only [hkl, ↓reduceIte]
          by_cases hhalf : j < 2 ^ k'
          · simp only [hhalf, ↓reduceIte]
            exact reachProtoAt_eq_of_agree_lt k' aCallee l j (leftHalf x) (leftHalf y)
              (fun i hi => hagree ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩ hi)
          · simp only [hhalf, ↓reduceIte]
            have hleft : leftHalf x = leftHalf y := by
              funext i
              exact hagree ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
                (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hhalf))
            rw [hleft]
            set mid := evalProto k' aCallee (leftHalf y)
            cases bConns[mid]? with
            | none => rfl
            | some c =>
              exact reachProtoAt_eq_of_agree_lt k' c.1 l (j - 2 ^ k') (rightHalf x) (rightHalf y)
                (fun i hi => by
                  apply hagree ⟨2 ^ k' + i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
                  dsimp only at hi ⊢; omega)

/-- Every valid sub-grouping `g ∈ collectSubProtos k p l` is reached by `reachProtoAt` at some
multiple `j` of `2 ^ l` (`j < 2 ^ k`) (Theorem 4.3(a)). -/
theorem exists_reachProtoAt_of_mem_collectSubProtos :
    ∀ {k : Nat} {p : MockProto} (_hp : IsProtoCFLOBDD k p) {l : Nat} {g : MockProto},
      g ∈ collectSubProtos k p l →
      ∃ (j : Nat) (x : Fin (2 ^ k) → Bool),
        j < 2 ^ k ∧ 2 ^ l ∣ j ∧ reachProtoAt k p l j x = some g
  | k, p, hp, l, g, hg => by
    by_cases hlt : k < l
    · rw [collectSubProtos_gt k p hlt] at hg; cases hg
    · by_cases hkl : k = l
      · subst hkl
        rw [collectSubProtos_self, List.mem_singleton] at hg
        subst hg
        exact ⟨0, fun _ => false, Nat.two_pow_pos k, Nat.dvd_zero _, by
          rw [reachProtoAt.eq_def]; simp⟩
      · have hlk' : l < k := by omega
        cases k with
        | zero => omega
        | succ k' =>
          cases p with
          | dc => exact False.elim hp
          | fork => exact False.elim hp
          | node m e aCallee aReturn bConns =>
            have hle : l ≤ k' := Nat.lt_succ_iff.mp hlk'
            rcases hp with ⟨ha, hb, _, hmid, _, hlen, _, _⟩
            rw [mem_collectSubProtos_node_iff hle] at hg
            rcases hg with hA | ⟨c, hc, hB⟩
            · obtain ⟨j, xL, hj, hdvd, hreach⟩ :=
                exists_reachProtoAt_of_mem_collectSubProtos ha hA
              refine ⟨j, joinHalves xL (fun _ => false), by rw [Nat.pow_succ]; omega, hdvd, ?_⟩
              unfold reachProtoAt
              simp only [hkl, ↓reduceIte, hj, leftHalf_joinHalves]
              exact hreach
            · obtain ⟨mid, hmid_lt, hget⟩ := List.getElem_of_mem hc
              have hmid_a : mid < aCallee.numExits := by omega
              obtain ⟨xL, hxL⟩ := evalProto_surjective ha mid hmid_a
              have hb_valid : IsProtoCFLOBDD k' c.1 := hb c hc
              obtain ⟨j', xR, hj', hdvd', hreach⟩ :=
                exists_reachProtoAt_of_mem_collectSubProtos hb_valid hB
              refine ⟨2 ^ k' + j', joinHalves xL xR, by rw [Nat.pow_succ]; omega, ?_, ?_⟩
              · exact Nat.dvd_add (Nat.pow_dvd_pow 2 hle) hdvd'
              · unfold reachProtoAt
                have hnot : ¬ (2 ^ k' + j' < 2 ^ k') := by omega
                simp only [hkl, ↓reduceIte, hnot, leftHalf_joinHalves,
                  rightHalf_joinHalves, hxL, List.getElem?_eq_getElem hmid_lt, hget,
                  show 2 ^ k' + j' - 2 ^ k' = j' by omega]
                exact hreach

/-- Helper: `reachProtoAt k p l j x = some g` guarantees `IsProtoCFLOBDD l g` when `IsProtoCFLOBDD k p`. -/
theorem valid_of_reachProtoAt :
    ∀ {k : Nat} {p : MockProto} (_hp : IsProtoCFLOBDD k p) {l j : Nat}
      (x : Fin (2 ^ k) → Bool) {g : MockProto},
      reachProtoAt k p l j x = some g → IsProtoCFLOBDD l g ∧ l ≤ k ∧ j < 2 ^ k ∧ 2 ^ l ∣ j
  | k, p, hp, l, j, x, g, hr => by
    by_cases hkl : k = l
    · subst hkl
      unfold reachProtoAt at hr
      simp only [↓reduceIte] at hr
      split_ifs at hr with hj0
      · subst hj0; cases hr; exact ⟨hp, le_rfl, Nat.two_pow_pos k, Nat.dvd_zero _⟩
    · cases k with
      | zero => unfold reachProtoAt at hr; simp [hkl] at hr
      | succ k' =>
        cases p with
        | dc => exact False.elim hp
        | fork => exact False.elim hp
        | node _ _ aCallee _ bConns =>
          rcases hp with ⟨ha, hb, _, hmid, _, hlen, _, _⟩
          unfold reachProtoAt at hr
          simp only [hkl, ↓reduceIte] at hr
          by_cases hhalf : j < 2 ^ k'
          · simp only [hhalf, ↓reduceIte] at hr
            obtain ⟨hg, hlk', hj', hdvd'⟩ := valid_of_reachProtoAt ha (leftHalf x) hr
            exact ⟨hg, Nat.le_succ_of_le hlk', by rw [Nat.pow_succ]; omega, hdvd'⟩
          · simp only [hhalf, ↓reduceIte] at hr
            set mid := evalProto k' aCallee (leftHalf x)
            have hmid_lt : mid < bConns.length := by
              rw [hlen, hmid]; exact evalProto_lt ha (leftHalf x)
            have hget : bConns[mid]? = some bConns[mid] := List.getElem?_eq_getElem hmid_lt
            rw [hget] at hr
            have hb_valid : IsProtoCFLOBDD k' bConns[mid].1 :=
              hb bConns[mid] (List.getElem_mem hmid_lt)
            obtain ⟨hg, hlk', hj', hdvd'⟩ := valid_of_reachProtoAt hb_valid (rightHalf x) hr
            refine ⟨hg, Nat.le_succ_of_le hlk', by rw [Nat.pow_succ]; omega, ?_⟩
            have hdvd_pow : 2 ^ l ∣ 2 ^ k' := Nat.pow_dvd_pow 2 hlk'
            have : j = 2 ^ k' + (j - 2 ^ k') := by omega
            rw [this]
            exact Nat.dvd_add hdvd_pow hdvd'

/-- Operational soundness of `reachProtoAt`: when `reachProtoAt k p l j x = some g`, the
first `j` bits of `x` reach `⟨l, s, g, .entry⟩` via Definition 4.2 (`MatchedReachEntry`). -/
theorem matchedReachEntry_of_reachProtoAt :
    ∀ {k : Nat} {p : MockProto} (hp : IsProtoCFLOBDD k p) {l j : Nat}
      (x : Fin (2 ^ k) → Bool) {g : MockProto}
      (hr : reachProtoAt k p l j x = some g),
      ∀ (s_top : List CallFrame),
        ∃ (s₁ s₂ : MatchedState) (steps : Nat) (s : List CallFrame),
          matchedRun steps ⟨k, s_top, p, NodePos.entry⟩
            (List.ofFn (fun i : Fin j => x ⟨i.val, Nat.lt_trans i.isLt
              (valid_of_reachProtoAt hp x hr).2.2.1⟩)) = some (s₁, []) ∧
          Relation.ReflTransGen (fun a b => matchedReturnStep a = some b) s₁ s₂ ∧
          Relation.ReflTransGen (fun a b => matchedCallStep a = some b) s₂
            ⟨l, s, g, NodePos.entry⟩
  | k, p, hp, l, j, x, g, hr, s_top => by
    by_cases hkl : k = l
    · subst hkl
      have hj0 : j = 0 := (Nat.eq_zero_of_dvd_of_lt (valid_of_reachProtoAt hp x hr).2.2.2
        (valid_of_reachProtoAt hp x hr).2.2.1)
      subst hj0
      unfold reachProtoAt at hr
      simp only [↓reduceIte, Option.some.injEq] at hr
      subst hr
      refine ⟨⟨k, s_top, p, NodePos.entry⟩, ⟨k, s_top, p, NodePos.entry⟩, 0, s_top, ?_,
        Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      simp [matchedRun]
    · have hvalid := valid_of_reachProtoAt hp x hr
      have hlt : l < k := Nat.lt_of_le_of_ne hvalid.2.1 (Ne.symm hkl)
      cases k with
      | zero => omega
      | succ k' =>
        cases p with
        | dc => exact False.elim hp
        | fork => exact False.elim hp
        | node numMiddle numExits aCallee aReturn bConns =>
          rcases hp with ⟨ha, hb, hpos, hmid, haRet, hlen, hscan, hnodup⟩
          have hp_full : IsProtoCFLOBDD (k' + 1)
              (MockProto.node numMiddle numExits aCallee aReturn bConns) :=
            ⟨ha, hb, hpos, hmid, haRet, hlen, hscan, hnodup⟩
          by_cases hhalf : j < 2 ^ k'
          · have hr' : reachProtoAt k' aCallee l j (leftHalf x) = some g := by
              rw [reachProtoAt.eq_def] at hr
              simp only [hkl, ↓reduceIte, hhalf] at hr
              exact hr
            obtain ⟨s₁, s₂, steps, s, hrun, hret, hcall⟩ :=
              matchedReachEntry_of_reachProtoAt ha (leftHalf x) hr'
                (⟨k' + 1, MockProto.node numMiddle numExits aCallee aReturn bConns, false, 0⟩ :: s_top)
            have hstep1 : matchedStep ⟨k' + 1, s_top,
                MockProto.node numMiddle numExits aCallee aReturn bConns, NodePos.entry⟩
                (List.ofFn (fun i : Fin j => x ⟨i.val, Nat.lt_trans i.isLt hvalid.2.2.1⟩)) =
                some (⟨k', ⟨k' + 1, MockProto.node numMiddle numExits aCallee aReturn bConns,
                  false, 0⟩ :: s_top, aCallee, NodePos.entry⟩,
                  List.ofFn (fun i : Fin j => x ⟨i.val, Nat.lt_trans i.isLt hvalid.2.2.1⟩)) := by
              simp [matchedStep, matchedCallStep]
            have hofFn : List.ofFn (fun i : Fin j => leftHalf x ⟨i.val,
                  Nat.lt_trans i.isLt (valid_of_reachProtoAt ha (leftHalf x) hr').2.2.1⟩) =
                List.ofFn (fun i : Fin j => x ⟨i.val, Nat.lt_trans i.isLt hvalid.2.2.1⟩) := rfl
            rw [hofFn] at hrun
            refine ⟨s₁, s₂, steps + 1, s, ?_, hret, hcall⟩
            rw [matchedRun, hstep1]
            exact hrun
          · have hge : 2 ^ k' ≤ j := Nat.le_of_not_lt hhalf
            set mid := evalProto k' aCallee (leftHalf x)
            have hmid_lt_m : mid < numMiddle := hmid ▸ evalProto_lt ha (leftHalf x)
            have hmid_lt_b : mid < bConns.length := hlen.symm ▸ hmid_lt_m
            have hget : bConns[mid]? = some bConns[mid] := List.getElem?_eq_getElem hmid_lt_b
            have hr' : reachProtoAt k' bConns[mid].1 l (j - 2 ^ k') (rightHalf x) = some g := by
              rw [reachProtoAt.eq_def] at hr
              simp only [hkl, ↓reduceIte, hhalf] at hr
              change (match bConns[mid]? with
                | some (bCallee, _) => reachProtoAt k' bCallee l (j - 2 ^ k') (rightHalf x)
                | none => none) = some g at hr
              rwa [hget] at hr
            have hb_valid : IsProtoCFLOBDD k' bConns[mid].1 :=
              hb bConns[mid] (List.getElem_mem hmid_lt_b)
            obtain ⟨s₁, s₂, stepsR, sR, hrunR, hretR, hcallR⟩ :=
              matchedReachEntry_of_reachProtoAt hb_valid (rightHalf x) hr'
                (⟨k' + 1, MockProto.node numMiddle numExits aCallee aReturn bConns, true, mid⟩ :: s_top)
            have hsplit : List.ofFn (fun i : Fin j => x ⟨i.val, Nat.lt_trans i.isLt hvalid.2.2.1⟩) =
                List.ofFn (leftHalf x) ++
                List.ofFn (fun i : Fin (j - 2 ^ k') => rightHalf x ⟨i.val,
                  Nat.lt_trans i.isLt (valid_of_reachProtoAt hb_valid (rightHalf x) hr').2.2.1⟩) := by
              apply List.ext_getElem
              · simp only [List.length_append, List.length_ofFn]; omega
              · intro i hi1 hi2
                rw [List.length_ofFn] at hi1
                by_cases hlt_i : i < 2 ^ k'
                · have hlt' : i < (List.ofFn (leftHalf x)).length := by
                    rw [List.length_ofFn]; exact hlt_i
                  simp [List.getElem_append_left hlt', leftHalf]
                · have hge' : (List.ofFn (leftHalf x)).length ≤ i := by
                    rw [List.length_ofFn]; omega
                  rw [List.getElem_append_right hge']
                  simp [List.length_ofFn, rightHalf, show 2 ^ k' + (i - 2 ^ k') = i by omega]
            have hstep1 : matchedStep ⟨k' + 1, s_top,
                MockProto.node numMiddle numExits aCallee aReturn bConns, NodePos.entry⟩
                (List.ofFn (fun i : Fin j => x ⟨i.val, Nat.lt_trans i.isLt hvalid.2.2.1⟩)) =
                some (⟨k', ⟨k' + 1, MockProto.node numMiddle numExits aCallee aReturn bConns,
                  false, 0⟩ :: s_top, aCallee, NodePos.entry⟩,
                  List.ofFn (fun i : Fin j => x ⟨i.val, Nat.lt_trans i.isLt hvalid.2.2.1⟩)) := by
              simp [matchedStep, matchedCallStep]
            have h_a := matchedRun_evalProto k'
              (⟨k' + 1, MockProto.node numMiddle numExits aCallee aReturn bConns, false, 0⟩ :: s_top)
              aCallee ha (leftHalf x)
              (List.ofFn (fun i : Fin (j - 2 ^ k') => rightHalf x ⟨i.val,
                Nat.lt_trans i.isLt (valid_of_reachProtoAt hb_valid (rightHalf x) hr').2.2.1⟩))
            have h_ret1 : matchedStep ⟨k',
                ⟨k' + 1, MockProto.node numMiddle numExits aCallee aReturn bConns, false, 0⟩ :: s_top,
                aCallee, NodePos.exit mid⟩
                (List.ofFn (fun i : Fin (j - 2 ^ k') => rightHalf x ⟨i.val,
                  Nat.lt_trans i.isLt (valid_of_reachProtoAt hb_valid (rightHalf x) hr').2.2.1⟩)) =
                some (⟨k' + 1, s_top,
                  MockProto.node numMiddle numExits aCallee aReturn bConns, NodePos.middle mid⟩,
                  List.ofFn (fun i : Fin (j - 2 ^ k') => rightHalf x ⟨i.val,
                    Nat.lt_trans i.isLt (valid_of_reachProtoAt hb_valid (rightHalf x) hr').2.2.1⟩)) := by
              simp only [matchedStep, matchedReturnStep, ↓reduceIte,
                Bool.not_false, Option.map_some]
              have haret_mid : aReturn[mid]? = some mid := by
                rw [haRet, List.getElem?_range hmid_lt_m]
              simp [haret_mid]
            have h_call2 : matchedStep ⟨k' + 1, s_top,
                MockProto.node numMiddle numExits aCallee aReturn bConns, NodePos.middle mid⟩
                (List.ofFn (fun i : Fin (j - 2 ^ k') => rightHalf x ⟨i.val,
                  Nat.lt_trans i.isLt (valid_of_reachProtoAt hb_valid (rightHalf x) hr').2.2.1⟩)) =
                some (⟨k',
                  ⟨k' + 1, MockProto.node numMiddle numExits aCallee aReturn bConns, true, mid⟩ :: s_top,
                  bConns[mid].1, NodePos.entry⟩,
                  List.ofFn (fun i : Fin (j - 2 ^ k') => rightHalf x ⟨i.val,
                    Nat.lt_trans i.isLt (valid_of_reachProtoAt hb_valid (rightHalf x) hr').2.2.1⟩)) := by
              simp only [matchedStep, matchedCallStep]
              rw [hget]
              rfl
            refine ⟨s₁, s₂, (matchedPathLen k' + (stepsR + 1 + 1)) + 1, sR, ?_, hretR, hcallR⟩
            rw [matchedRun, hstep1]; dsimp only
            rw [hsplit, matchedRun_add (matchedPathLen k') _ _ _ _ _ h_a]
            rw [matchedRun, h_ret1]; dsimp only
            rw [matchedRun, h_call2]; dsimp only
            exact hrunR

/-- Evaluation of a parent node at an interior `reachProtoAt` slice preserves the outer output when
two assignments share the prefix `[0, j)` and suffix `[j + 2 ^ l, 2 ^ k)` and evaluate `g`
to the same exit vertex. -/
theorem evalProto_congr_reachProtoAt :
    ∀ {k : Nat} {p : MockProto} (_hp : IsProtoCFLOBDD k p) {l j : Nat}
      (_hlk : l ≤ k) (_hj : j < 2 ^ k) (_hdvd : 2 ^ l ∣ j)
      {x₁ x₂ : Fin (2 ^ k) → Bool} {g : MockProto}
      (_hreach : reachProtoAt k p l j x₁ = some g)
      (_hpre : ∀ i : Fin (2 ^ k), i.val < j → x₁ i = x₂ i)
      (_hsuf : ∀ i : Fin (2 ^ k), j + 2 ^ l ≤ i.val → x₁ i = x₂ i)
      (_hslice : ∀ (hjw : j + 2 ^ l ≤ 2 ^ k),
        evalProto l g (sliceAssign hjw x₁) = evalProto l g (sliceAssign hjw x₂)),
      evalProto k p x₁ = evalProto k p x₂
  | k, p, hp, l, j, hlk, hj, hdvd, x₁, x₂, g, hreach, hpre, hsuf, hslice => by
    by_cases hkl : k = l
    · subst hkl
      have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hj
      subst hj0
      rw [reachProtoAt.eq_def] at hreach
      simp only [↓reduceIte, Option.some.injEq] at hreach
      subst hreach
      have hjw : 0 + 2 ^ k ≤ 2 ^ k := by omega
      have h1 : sliceAssign hjw x₁ = x₁ := by funext i; simp [sliceAssign]
      have h2 : sliceAssign hjw x₂ = x₂ := by funext i; simp [sliceAssign]
      have hm := hslice hjw
      rwa [h1, h2] at hm
    · have hlt : l < k := Nat.lt_of_le_of_ne hlk (Ne.symm hkl)
      cases k with
      | zero => omega
      | succ k' =>
        cases p with
        | dc => exact False.elim hp
        | fork => exact False.elim hp
        | node m e aCallee aReturn bConns =>
          rcases hp with ⟨ha, hb, _, hae, _, hlen, _, _⟩
          have hlk' : l ≤ k' := Nat.lt_succ_iff.mp hlt
          by_cases hhalf : j < 2 ^ k'
          · have hjw' : j + 2 ^ l ≤ 2 ^ k' := by
              have hdvd_k' : 2 ^ l ∣ 2 ^ k' := Nat.pow_dvd_pow 2 hlk'
              obtain ⟨q, hq⟩ := hdvd
              obtain ⟨Q, hQ⟩ := hdvd_k'
              rw [hq, hQ] at hhalf
              have hqlt : q < Q := Nat.lt_of_mul_lt_mul_left hhalf
              have hstep : 2 ^ l * (q + 1) ≤ 2 ^ l * Q := Nat.mul_le_mul_left _ hqlt
              rw [hq, hQ, ← Nat.mul_succ]
              exact hstep
            have hr' : reachProtoAt k' aCallee l j (leftHalf x₁) = some g := by
              rw [reachProtoAt.eq_def] at hreach
              simp only [hkl, ↓reduceIte, hhalf] at hreach
              exact hreach
            have ha_eq : evalProto k' aCallee (leftHalf x₁) =
                evalProto k' aCallee (leftHalf x₂) := by
              refine evalProto_congr_reachProtoAt ha hlk' hhalf hdvd hr'
                (fun i hi => hpre ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
                  (by dsimp only; exact hi))
                (fun i hi => hsuf ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
                  (by dsimp only; exact hi))
                (fun _ => ?_)
              have hjw : j + 2 ^ l ≤ 2 ^ (k' + 1) := by rw [Nat.pow_succ]; omega
              have hs1 : sliceAssign hjw' (leftHalf x₁) = sliceAssign hjw x₁ := by
                funext i; simp [sliceAssign, leftHalf]
              have hs2 : sliceAssign hjw' (leftHalf x₂) = sliceAssign hjw x₂ := by
                funext i; simp [sliceAssign, leftHalf]
              rw [hs1, hs2]
              exact hslice hjw
            have hright : rightHalf x₁ = rightHalf x₂ := by
              funext i
              exact hsuf ⟨2 ^ k' + i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
                (by dsimp only; omega)
            unfold evalProto
            rw [ha_eq, hright]
          · have hge : 2 ^ k' ≤ j := Nat.le_of_not_lt hhalf
            have hj' : j - 2 ^ k' < 2 ^ k' := by rw [Nat.pow_succ] at hj; omega
            have hdvd_pow : 2 ^ l ∣ 2 ^ k' := Nat.pow_dvd_pow 2 hlk'
            have hdvd' : 2 ^ l ∣ j - 2 ^ k' := Nat.dvd_sub hdvd hdvd_pow
            have hleft : leftHalf x₁ = leftHalf x₂ := by
              funext i
              exact hpre ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
                (by dsimp only; omega)
            set mid := evalProto k' aCallee (leftHalf x₁)
            have hmid_lt : mid < bConns.length := by
              rw [hlen, hae]; exact evalProto_lt ha (leftHalf x₁)
            have hget : bConns[mid]? = some bConns[mid] := List.getElem?_eq_getElem hmid_lt
            have hr' : reachProtoAt k' bConns[mid].1 l (j - 2 ^ k') (rightHalf x₁) = some g := by
              rw [reachProtoAt.eq_def] at hreach
              simp only [hkl, ↓reduceIte, hhalf] at hreach
              change (match bConns[mid]? with
                | some (bCallee, _) => reachProtoAt k' bCallee l (j - 2 ^ k') (rightHalf x₁)
                | none => none) = some g at hreach
              rwa [hget] at hreach
            have hb_valid : IsProtoCFLOBDD k' bConns[mid].1 :=
              hb bConns[mid] (List.getElem_mem hmid_lt)
            have hb_eq : evalProto k' bConns[mid].1 (rightHalf x₁) =
                evalProto k' bConns[mid].1 (rightHalf x₂) := by
              refine evalProto_congr_reachProtoAt hb_valid hlk' hj' hdvd' hr'
                (fun i hi => hpre ⟨2 ^ k' + i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
                  (by dsimp only at hi ⊢; omega))
                (fun i hi => hsuf ⟨2 ^ k' + i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
                  (by dsimp only at hi ⊢; omega))
                (fun hjw' => ?_)
              have hjw : j + 2 ^ l ≤ 2 ^ (k' + 1) := by rw [Nat.pow_succ]; omega
              have hs1 : sliceAssign hjw' (rightHalf x₁) = sliceAssign hjw x₁ := by
                funext i
                simp only [sliceAssign, rightHalf]
                exact congrArg x₁ (Fin.ext (by dsimp only; omega))
              have hs2 : sliceAssign hjw' (rightHalf x₂) = sliceAssign hjw x₂ := by
                funext i
                simp only [sliceAssign, rightHalf]
                exact congrArg x₂ (Fin.ext (by dsimp only; omega))
              rw [hs1, hs2]
              exact hslice hjw
            unfold evalProto
            change (match bConns[evalProto k' aCallee (leftHalf x₁)]? with
              | some (bCallee, bRet) => bRet[evalProto k' bCallee (rightHalf x₁)]?.getD 0
              | none => 0) =
              (match bConns[evalProto k' aCallee (leftHalf x₂)]? with
              | some (bCallee, bRet) => bRet[evalProto k' bCallee (rightHalf x₂)]?.getD 0
              | none => 0)
            rw [← hleft, hget]
            cases hpair : bConns[mid] with
            | mk bC bR =>
              dsimp only
              rw [hpair] at hb_eq
              rw [hb_eq]

/-- Helper: in a valid `node`, two distinct middle vertices cannot induce identical exit mappings
across all `rightHalf` inputs (Invariants (1), (2a), (2b), (4)). -/
theorem evalProto_middle_distinguish {l m e : Nat} {aCallee : MockProto}
    {aReturn : List Nat} {bConns : List (MockProto × List Nat)}
    (hp : IsProtoCFLOBDD (l + 1) (MockProto.node m e aCallee aReturn bConns))
    (h_sub : ∀ {q₁ q₂ : MockProto},
      IsProtoCFLOBDD l q₁ → IsProtoCFLOBDD l q₂ →
      (∀ y₁ y₂, evalProto l q₁ y₁ = evalProto l q₁ y₂ ↔ evalProto l q₂ y₁ = evalProto l q₂ y₂) →
      evalProto l q₁ = evalProto l q₂ ∧ q₁ = q₂)
    {m₁ m₂ : Nat} (hm₁ : m₁ < m) (hm₂ : m₂ < m) (hne : m₁ ≠ m₂) :
    ∃ xR : Fin (2 ^ l) → Bool,
      let c₁ := bConns[m₁]'(by rw [hp.2.2.2.2.2.1]; exact hm₁)
      let c₂ := bConns[m₂]'(by rw [hp.2.2.2.2.2.1]; exact hm₂)
      c₁.2[evalProto l c₁.1 xR]?.getD 0 ≠ c₂.2[evalProto l c₂.1 xR]?.getD 0 := by
  rcases hp with ⟨ha, hb, _, _, _, hlen, hscan, hnodup⟩
  have hm₁' : m₁ < bConns.length := hlen ▸ hm₁
  have hm₂' : m₂ < bConns.length := hlen ▸ hm₂
  set c₁ := bConns[m₁]'hm₁'
  set c₂ := bConns[m₂]'hm₂'
  have hc₁_valid : IsProtoCFLOBDD l c₁.1 := hb c₁ (List.getElem_mem hm₁')
  have hc₂_valid : IsProtoCFLOBDD l c₂.1 := hb c₂ (List.getElem_mem hm₂')
  have hsc₁ := (scanBConns_spec bConns 0 e hscan).2.1 m₁ hm₁'
  have hsc₂ := (scanBConns_spec bConns 0 e hscan).2.1 m₂ hm₂'
  by_contra hall
  have hall' : ∀ xR : Fin (2 ^ l) → Bool,
      c₁.2[evalProto l c₁.1 xR]?.getD 0 = c₂.2[evalProto l c₂.1 xR]?.getD 0 :=
    fun xR => Classical.byContradiction fun hne => hall ⟨xR, hne⟩
  have hpart : ∀ y₁ y₂ : Fin (2 ^ l) → Bool,
      evalProto l c₁.1 y₁ = evalProto l c₁.1 y₂ ↔ evalProto l c₂.1 y₁ = evalProto l c₂.1 y₂ := by
    intro y₁ y₂
    have hy1_lt₁ : evalProto l c₁.1 y₁ < c₁.2.length :=
      hsc₁.1.symm ▸ evalProto_lt hc₁_valid y₁
    have hy2_lt₁ : evalProto l c₁.1 y₂ < c₁.2.length :=
      hsc₁.1.symm ▸ evalProto_lt hc₁_valid y₂
    have hy1_lt₂ : evalProto l c₂.1 y₁ < c₂.2.length :=
      hsc₂.1.symm ▸ evalProto_lt hc₂_valid y₁
    have hy2_lt₂ : evalProto l c₂.1 y₂ < c₂.2.length :=
      hsc₂.1.symm ▸ evalProto_lt hc₂_valid y₂
    have he1 := hall' y₁
    have he2 := hall' y₂
    simp only [List.getElem?_eq_getElem hy1_lt₁, List.getElem?_eq_getElem hy1_lt₂,
      Option.getD_some] at he1
    simp only [List.getElem?_eq_getElem hy2_lt₁, List.getElem?_eq_getElem hy2_lt₂,
      Option.getD_some] at he2
    have hinj₁ := List.nodup_iff_injective_getElem.mp hsc₁.2.1
    have hinj₂ := List.nodup_iff_injective_getElem.mp hsc₂.2.1
    constructor
    · intro h
      have hrt : c₂.2[evalProto l c₂.1 y₁]'hy1_lt₂ = c₂.2[evalProto l c₂.1 y₂]'hy2_lt₂ := by
        rw [← he1, ← he2]
        simp only [h]
      exact congrArg Fin.val (hinj₂ (a₁ := ⟨_, hy1_lt₂⟩) (a₂ := ⟨_, hy2_lt₂⟩) hrt)
    · intro h
      have hrt : c₁.2[evalProto l c₁.1 y₁]'hy1_lt₁ = c₁.2[evalProto l c₁.1 y₂]'hy2_lt₁ := by
        rw [he1, he2]
        simp only [h]
      exact congrArg Fin.val (hinj₁ (a₁ := ⟨_, hy1_lt₁⟩) (a₂ := ⟨_, hy2_lt₁⟩) hrt)
  obtain ⟨heval_eq, hproto_eq⟩ := h_sub hc₁_valid hc₂_valid hpart
  have hrt_eq : c₁.2 = c₂.2 := by
    apply List.ext_getElem
    · rw [hsc₁.1, hsc₂.1, hproto_eq]
    · intro idx hi1 hi2
      have hidx_c1 : idx < c₁.1.numExits := hsc₁.1 ▸ hi1
      obtain ⟨xR, hxR⟩ := evalProto_surjective hc₁_valid idx hidx_c1
      have he := hall' xR
      have hxR₂ : evalProto l c₂.1 xR = idx := by rw [← heval_eq, hxR]
      have h1 : c₁.2[evalProto l c₁.1 xR]? = some c₁.2[idx] := by
        rw [hxR, List.getElem?_eq_getElem hi1]
      have h2 : c₂.2[evalProto l c₂.1 xR]? = some c₂.2[idx] := by
        rw [hxR₂, List.getElem?_eq_getElem hi2]
      rw [h1, h2] at he
      exact he
  have hpair_eq : c₁ = c₂ := Prod.ext hproto_eq hrt_eq
  have hinj_b := List.nodup_iff_injective_getElem.mp hnodup
  exact hne (congrArg Fin.val (hinj_b (a₁ := ⟨m₁, hm₁'⟩) (a₂ := ⟨m₂, hm₂'⟩) hpair_eq))

/-- Distinguishing suffix theorem along an interior `reachProtoAt` slice: if `evalProto l g`
sends two slices (with matching `[0, j)` prefixes) to distinct exit vertices of `g`, there exists
an assignment extension agreeing on `[0, j + 2 ^ l)` that produces distinct top-level `evalProto k p`
exit vertices. -/
theorem evalProto_distinguish_reachProtoAt
    (h_can : ∀ {l' : Nat} {q₁ q₂ : MockProto},
      IsProtoCFLOBDD l' q₁ → IsProtoCFLOBDD l' q₂ →
      (∀ y₁ y₂, evalProto l' q₁ y₁ = evalProto l' q₁ y₂ ↔
        evalProto l' q₂ y₁ = evalProto l' q₂ y₂) →
      evalProto l' q₁ = evalProto l' q₂ ∧ q₁ = q₂) :
    ∀ {k : Nat} {p : MockProto} (_hp : IsProtoCFLOBDD k p) {l j : Nat}
      (_hlk : l ≤ k) (_hj : j < 2 ^ k) (_hdvd : 2 ^ l ∣ j)
      {x₁ x₂ : Fin (2 ^ k) → Bool} {g : MockProto}
      (_hreach : reachProtoAt k p l j x₁ = some g)
      (_hpre : ∀ i : Fin (2 ^ k), i.val < j → x₁ i = x₂ i)
      (hjw : j + 2 ^ l ≤ 2 ^ k),
      evalProto l g (sliceAssign hjw x₁) ≠ evalProto l g (sliceAssign hjw x₂) →
      ∃ β : Fin (2 ^ k - (j + 2 ^ l)) → Bool,
        let z₁ : Fin (2 ^ k) → Bool := fun i =>
          if h : i.val < j + 2 ^ l then x₁ i else β ⟨i.val - (j + 2 ^ l), by omega⟩
        let z₂ : Fin (2 ^ k) → Bool := fun i =>
          if h : i.val < j + 2 ^ l then x₂ i else β ⟨i.val - (j + 2 ^ l), by omega⟩
        evalProto k p z₁ ≠ evalProto k p z₂
  | k, p, hp, l, j, hlk, hj, hdvd, x₁, x₂, g, hreach, hpre, hjw, hneq => by
    by_cases hkl : k = l
    · subst hkl
      have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hj
      subst hj0
      rw [reachProtoAt.eq_def] at hreach
      simp only [↓reduceIte, Option.some.injEq] at hreach
      subst hreach
      refine ⟨fun i => Fin.elim0 ⟨i.val, by have := i.isLt; omega⟩, ?_⟩
      dsimp only
      intro heq
      apply hneq
      have hz₁ : (fun i : Fin (2 ^ k) =>
          if h : i.val < 0 + 2 ^ k then x₁ i
          else Fin.elim0 ⟨i.val - (0 + 2 ^ k), by have := i.isLt; omega⟩) = x₁ := by
        funext i; simp [i.isLt]
      have hz₂ : (fun i : Fin (2 ^ k) =>
          if h : i.val < 0 + 2 ^ k then x₂ i
          else Fin.elim0 ⟨i.val - (0 + 2 ^ k), by have := i.isLt; omega⟩) = x₂ := by
        funext i; simp [i.isLt]
      rw [hz₁, hz₂] at heq
      have hs1 : sliceAssign hjw x₁ = x₁ := by funext i; simp [sliceAssign]
      have hs2 : sliceAssign hjw x₂ = x₂ := by funext i; simp [sliceAssign]
      rw [hs1, hs2]
      exact heq
    · have hlt : l < k := Nat.lt_of_le_of_ne hlk (Ne.symm hkl)
      cases k with
      | zero => omega
      | succ k' =>
        cases p with
        | dc => exact False.elim hp
        | fork => exact False.elim hp
        | node m e aCallee aReturn bConns =>
          rcases hp with ⟨ha, hb, hpos, hmid, haRet, hlen, hscan, hnodup⟩
          have hlk' : l ≤ k' := Nat.lt_succ_iff.mp hlt
          by_cases hhalf : j < 2 ^ k'
          · have hjw' : j + 2 ^ l ≤ 2 ^ k' := by
              have hdvd_k' : 2 ^ l ∣ 2 ^ k' := Nat.pow_dvd_pow 2 hlk'
              obtain ⟨q, hq⟩ := hdvd
              obtain ⟨Q, hQ⟩ := hdvd_k'
              rw [hq, hQ] at hhalf
              have hqlt : q < Q := Nat.lt_of_mul_lt_mul_left hhalf
              have hstep : 2 ^ l * (q + 1) ≤ 2 ^ l * Q := Nat.mul_le_mul_left _ hqlt
              rw [hq, hQ, ← Nat.mul_succ]
              exact hstep
            have hr' : reachProtoAt k' aCallee l j (leftHalf x₁) = some g := by
              rw [reachProtoAt.eq_def] at hreach
              simp only [hkl, ↓reduceIte, hhalf] at hreach
              exact hreach
            have hs1 : sliceAssign hjw' (leftHalf x₁) = sliceAssign hjw x₁ := by
              funext i; simp [sliceAssign, leftHalf]
            have hs2 : sliceAssign hjw' (leftHalf x₂) = sliceAssign hjw x₂ := by
              funext i; simp [sliceAssign, leftHalf]
            have hneq' : evalProto l g (sliceAssign hjw' (leftHalf x₁)) ≠
                evalProto l g (sliceAssign hjw' (leftHalf x₂)) := by
              rw [hs1, hs2]; exact hneq
            obtain ⟨βL, hβL⟩ := evalProto_distinguish_reachProtoAt h_can ha hlk' hhalf hdvd hr'
              (fun i hi => by
                dsimp only [leftHalf]
                exact hpre ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
                  (by dsimp only; exact hi))
              hjw' hneq'
            let zL₁ : Fin (2 ^ k') → Bool := fun i =>
              if h : i.val < j + 2 ^ l then leftHalf x₁ i
              else βL ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩
            let zL₂ : Fin (2 ^ k') → Bool := fun i =>
              if h : i.val < j + 2 ^ l then leftHalf x₂ i
              else βL ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩
            have hm₁_lt : evalProto k' aCallee zL₁ < m := hmid ▸ evalProto_lt ha zL₁
            have hm₂_lt : evalProto k' aCallee zL₂ < m := hmid ▸ evalProto_lt ha zL₂
            obtain ⟨xR, hxR⟩ := evalProto_middle_distinguish
              ⟨ha, hb, hpos, hmid, haRet, hlen, hscan, hnodup⟩
              h_can hm₁_lt hm₂_lt hβL
            let β : Fin (2 ^ (k' + 1) - (j + 2 ^ l)) → Bool := fun i =>
              if h : j + 2 ^ l + i.val < 2 ^ k' then
                βL ⟨j + 2 ^ l + i.val - (j + 2 ^ l), by omega⟩
              else
                xR ⟨j + 2 ^ l + i.val - 2 ^ k', by
                  have hi : i.val < 2 ^ (k' + 1) - (j + 2 ^ l) := i.isLt
                  have hpow := Nat.pow_succ 2 k'
                  omega⟩
            refine ⟨β, ?_⟩
            have hL1 : leftHalf (fun i : Fin (2 ^ (k' + 1)) =>
                if h : i.val < j + 2 ^ l then x₁ i
                else β ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩) = zL₁ := by
              funext i
              by_cases h : i.val < j + 2 ^ l
              · simp [leftHalf, zL₁, h]
              · simp [leftHalf, zL₁, h, β, i.isLt,
                  show j + 2 ^ l + (i.val - (j + 2 ^ l)) = i.val by omega]
            have hL2 : leftHalf (fun i : Fin (2 ^ (k' + 1)) =>
                if h : i.val < j + 2 ^ l then x₂ i
                else β ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩) = zL₂ := by
              funext i
              by_cases h : i.val < j + 2 ^ l
              · simp [leftHalf, zL₂, h]
              · simp [leftHalf, zL₂, h, β, i.isLt,
                  show j + 2 ^ l + (i.val - (j + 2 ^ l)) = i.val by omega]
            have hR1 : rightHalf (fun i : Fin (2 ^ (k' + 1)) =>
                if h : i.val < j + 2 ^ l then x₁ i
                else β ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩) = xR := by
              funext i
              have hge1 : ¬ (2 ^ k' + i.val < j + 2 ^ l) := by omega
              have hge2 : ¬ (j + 2 ^ l + (2 ^ k' + i.val - (j + 2 ^ l)) < 2 ^ k') := by omega
              simp [rightHalf, hge1, β, hge2,
                show j + 2 ^ l + (2 ^ k' + i.val - (j + 2 ^ l)) - 2 ^ k' = i.val by omega]
            have hR2 : rightHalf (fun i : Fin (2 ^ (k' + 1)) =>
                if h : i.val < j + 2 ^ l then x₂ i
                else β ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩) = xR := by
              funext i
              have hge1 : ¬ (2 ^ k' + i.val < j + 2 ^ l) := by omega
              have hge2 : ¬ (j + 2 ^ l + (2 ^ k' + i.val - (j + 2 ^ l)) < 2 ^ k') := by omega
              simp [rightHalf, hge1, β, hge2,
                show j + 2 ^ l + (2 ^ k' + i.val - (j + 2 ^ l)) - 2 ^ k' = i.val by omega]
            dsimp only
            unfold evalProto
            rw [hL1, hL2, hR1, hR2]
            dsimp only
            have h1b : evalProto k' aCallee zL₁ < bConns.length := hlen ▸ hm₁_lt
            have h2b : evalProto k' aCallee zL₂ < bConns.length := hlen ▸ hm₂_lt
            rw [List.getElem?_eq_getElem h1b, List.getElem?_eq_getElem h2b]
            exact hxR
          · have hge : 2 ^ k' ≤ j := Nat.le_of_not_lt hhalf
            have hj' : j - 2 ^ k' < 2 ^ k' := by rw [Nat.pow_succ] at hj; omega
            have hdvd_pow : 2 ^ l ∣ 2 ^ k' := Nat.pow_dvd_pow 2 hlk'
            have hdvd' : 2 ^ l ∣ j - 2 ^ k' := Nat.dvd_sub hdvd hdvd_pow
            have hjw' : j - 2 ^ k' + 2 ^ l ≤ 2 ^ k' := by rw [Nat.pow_succ] at hjw; omega
            set mid := evalProto k' aCallee (leftHalf x₁)
            have hmid_lt : mid < bConns.length := by
              rw [hlen, hmid]; exact evalProto_lt ha (leftHalf x₁)
            have hget : bConns[mid]? = some bConns[mid] := List.getElem?_eq_getElem hmid_lt
            have hr' : reachProtoAt k' bConns[mid].1 l (j - 2 ^ k') (rightHalf x₁) = some g := by
              rw [reachProtoAt.eq_def] at hreach
              simp only [hkl, ↓reduceIte, hhalf] at hreach
              change (match bConns[mid]? with
                | some (bCallee, _) => reachProtoAt k' bCallee l (j - 2 ^ k') (rightHalf x₁)
                | none => none) = some g at hreach
              rwa [hget] at hreach
            have hb_valid : IsProtoCFLOBDD k' bConns[mid].1 :=
              hb bConns[mid] (List.getElem_mem hmid_lt)
            have hs1 : sliceAssign hjw' (rightHalf x₁) = sliceAssign hjw x₁ := by
              funext i
              simp only [sliceAssign, rightHalf]
              exact congrArg x₁ (Fin.ext (by dsimp only; omega))
            have hs2 : sliceAssign hjw' (rightHalf x₂) = sliceAssign hjw x₂ := by
              funext i
              simp only [sliceAssign, rightHalf]
              exact congrArg x₂ (Fin.ext (by dsimp only; omega))
            have hneq' : evalProto l g (sliceAssign hjw' (rightHalf x₁)) ≠
                evalProto l g (sliceAssign hjw' (rightHalf x₂)) := by
              rw [hs1, hs2]; exact hneq
            obtain ⟨βR, hβR⟩ := evalProto_distinguish_reachProtoAt h_can hb_valid hlk' hj' hdvd' hr'
              (fun i hi => by
                dsimp only [rightHalf]
                exact hpre ⟨2 ^ k' + i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
                  (by dsimp only at hi ⊢; omega))
              hjw' hneq'
            let β : Fin (2 ^ (k' + 1) - (j + 2 ^ l)) → Bool := fun i =>
              βR ⟨i.val, by
                have hi : i.val < 2 ^ (k' + 1) - (j + 2 ^ l) := i.isLt
                have hpow := Nat.pow_succ 2 k'
                omega⟩
            refine ⟨β, ?_⟩
            have hleft : leftHalf x₁ = leftHalf x₂ := by
              funext i
              exact hpre ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
                (by dsimp only; omega)
            have hL1 : leftHalf (fun i : Fin (2 ^ (k' + 1)) =>
                if h : i.val < j + 2 ^ l then x₁ i
                else β ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩) = leftHalf x₁ := by
              funext i
              have hlt_i : i.val < j + 2 ^ l := by have := i.isLt; omega
              simp [leftHalf, hlt_i]
            have hL2 : leftHalf (fun i : Fin (2 ^ (k' + 1)) =>
                if h : i.val < j + 2 ^ l then x₂ i
                else β ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩) = leftHalf x₁ := by
              funext i
              have hlt_i : i.val < j + 2 ^ l := by have := i.isLt; omega
              simp only [leftHalf, hlt_i, ↓reduceDIte]
              exact (congrFun hleft i).symm
            have hR1 : rightHalf (fun i : Fin (2 ^ (k' + 1)) =>
                if h : i.val < j + 2 ^ l then x₁ i
                else β ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩) =
                (fun i : Fin (2 ^ k') =>
                  if h : i.val < j - 2 ^ k' + 2 ^ l then rightHalf x₁ i
                  else βR ⟨i.val - (j - 2 ^ k' + 2 ^ l), by have := i.isLt; omega⟩) := by
              funext i
              by_cases hi : i.val < j - 2 ^ k' + 2 ^ l
              · have hi' : 2 ^ k' + i.val < j + 2 ^ l := by omega
                simp [rightHalf, hi, hi']
              · have hi' : ¬ (2 ^ k' + i.val < j + 2 ^ l) := by omega
                simp only [rightHalf, hi, hi', ↓reduceDIte, β]
                exact congrArg βR (Fin.ext (by dsimp only; omega))
            have hR2 : rightHalf (fun i : Fin (2 ^ (k' + 1)) =>
                if h : i.val < j + 2 ^ l then x₂ i
                else β ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩) =
                (fun i : Fin (2 ^ k') =>
                  if h : i.val < j - 2 ^ k' + 2 ^ l then rightHalf x₂ i
                  else βR ⟨i.val - (j - 2 ^ k' + 2 ^ l), by have := i.isLt; omega⟩) := by
              funext i
              by_cases hi : i.val < j - 2 ^ k' + 2 ^ l
              · have hi' : 2 ^ k' + i.val < j + 2 ^ l := by omega
                simp [rightHalf, hi, hi']
              · have hi' : ¬ (2 ^ k' + i.val < j + 2 ^ l) := by omega
                simp only [rightHalf, hi, hi', ↓reduceDIte, β]
                exact congrArg βR (Fin.ext (by dsimp only; omega))
            dsimp only
            unfold evalProto
            rw [hL1, hL2]
            change (match bConns[mid]? with
              | some (bC, bR) => bR[evalProto k' bC _]?.getD 0
              | none => 0) ≠
              (match bConns[mid]? with
              | some (bC, bR) => bR[evalProto k' bC _]?.getD 0
              | none => 0)
            rw [hget]
            dsimp only
            rw [hR1, hR2]
            have hsc := (scanBConns_spec bConns 0 e hscan).2.1 mid hmid_lt
            have hb_lt1 : evalProto k' bConns[mid].1 (fun i : Fin (2 ^ k') =>
                if h : i.val < j - 2 ^ k' + 2 ^ l then rightHalf x₁ i
                else βR ⟨i.val - (j - 2 ^ k' + 2 ^ l), by have := i.isLt; omega⟩) <
                bConns[mid].2.length :=
              hsc.1.symm ▸ evalProto_lt hb_valid _
            have hb_lt2 : evalProto k' bConns[mid].1 (fun i : Fin (2 ^ k') =>
                if h : i.val < j - 2 ^ k' + 2 ^ l then rightHalf x₂ i
                else βR ⟨i.val - (j - 2 ^ k' + 2 ^ l), by have := i.isLt; omega⟩) <
                bConns[mid].2.length :=
              hsc.1.symm ▸ evalProto_lt hb_valid _
            rw [List.getElem?_eq_getElem hb_lt1, List.getElem?_eq_getElem hb_lt2]
            intro heq
            have hinj := List.nodup_iff_injective_getElem.mp hsc.2.1
            exact hβR (congrArg Fin.val (hinj (a₁ := ⟨_, hb_lt1⟩) (a₂ := ⟨_, hb_lt2⟩) heq))

end PNP.ZhiR24CFLOBDDCore
