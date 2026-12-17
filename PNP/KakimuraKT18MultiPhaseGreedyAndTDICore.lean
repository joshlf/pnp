/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore
import PNP.KakimuraKT18BBranchingSparsityCore

/-!
# Multi-Phase Greedy Algorithm `algBB`, Inductive TDI Dual Lifting, and Theorem 7

This module formalizes Section 3 of Naonori Kakimura, Naoyuki Kamiyama, and Kenjiro Takazawa,
*"The b-branching problem in digraphs"* (`arXiv:1802.02381v1`, *MFCS 2018* LIPIcs 117:12,
*DAM* 283 (2020)), incorporating two constructive repairs to the published proof:

1. **Vertex-Wise Greedy `M_in` Selection (`Section 1`):** Descending insertion sort `sortDesc`,
   greedy selection `greedyArcs`, threshold `greedyAlpha`, and `greedy_vertex_sum_eq`.
2. **Single-Component Contraction (`Section 2`):** Representative-vertex contraction `contractDigraph`
   on `Fin n` with strict arc-count descent `D'.m < D.m` (uniformly covering self-loops and parallel
   arcs) and positive reduced-weight filtering `keptArcList` (repairing negative reduced weights).
3. **Constructive `algBB` & Backward-Pass Inductive Dual Lifting (`Section 3`):** Replaces the
   published forward-pass `p^*(X)` construction (which can yield negative vertex duals under nested
   contractions) with backward-pass pushforward lifting `liftDual`, certifying `AlgBBSpec` (`algBB_correct`).
4. **Theorem 7 (`Section 4`):** Total Dual Integrality (`theorem7_tdi`), rational LP maximization
   attained at a `b`-branching (`theorem7_rat_max_attained_at_bBranching`), integer-point
   characterization (`theorem7_integer_points_iff`), and exposed-vertex integrality.
-/

set_option autoImplicit false

namespace PNP.KakimuraKT18

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_congr ratListSum_add ratListSum_mul_left ratListSum_le_ratListSum)

/-! ## Section 1: Descending Sort and Vertex-Wise Greedy `M_in` Selection -/

/-- Insert an element `x` into a descending-sorted list according to integer weight `w`. -/
def insertDesc {α : Type} (w : α → Int) (x : α) : List α → List α
  | [] => [x] | y :: ys => if w y ≤ w x then x :: y :: ys else y :: insertDesc w x ys
/-- Sort a list in descending order of integer weight `w`. -/
def sortDesc {α : Type} (w : α → Int) : List α → List α
  | [] => [] | x :: xs => insertDesc w x (sortDesc w xs)
private theorem mem_insertDesc {α : Type} (w : α → Int) (x z : α) (l : List α) :
    z ∈ insertDesc w x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
      unfold insertDesc; by_cases h : w y ≤ w x; simp [h]
      simp only [h, ↓reduceIte, List.mem_cons, ih]; constructor <;> (rintro (rfl | rfl | hys) <;> simp [*])
/-- Membership is preserved by `sortDesc`. -/
theorem mem_sortDesc {α : Type} (w : α → Int) (z : α) (l : List α) : z ∈ sortDesc w l ↔ z ∈ l := by
  induction l with | nil => simp [sortDesc] | cons x xs ih => simp [sortDesc, mem_insertDesc, ih]
private theorem nodup_insertDesc {α : Type} (w : α → Int) {x : α} {l : List α}
    (hx : x ∉ l) (hnd : l.Nodup) : (insertDesc w x l).Nodup := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
      have hnd' := List.nodup_cons.mp hnd; unfold insertDesc; by_cases h : w y ≤ w x
      · simp only [h, ↓reduceIte, List.nodup_cons]; exact ⟨hx, hnd'⟩
      · simp only [h, ↓reduceIte, List.nodup_cons]
        refine ⟨fun hm => ?_, ih (fun hm => hx (List.mem_cons_of_mem y hm)) hnd'.2⟩
        rcases (mem_insertDesc w x y ys).mp hm with rfl | hys; exact hx List.mem_cons_self; exact hnd'.1 hys
/-- `sortDesc` preserves `Nodup`. -/
theorem nodup_sortDesc {α : Type} (w : α → Int) {l : List α} (hnd : l.Nodup) : (sortDesc w l).Nodup := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      exact nodup_insertDesc w (fun hm => hnd.1 ((mem_sortDesc w x xs).mp hm)) (ih hnd.2)
private theorem pairwise_insertDesc {α : Type} (w : α → Int) (x : α) {l : List α}
    (hp : l.Pairwise (fun a b => w b ≤ w a)) : (insertDesc w x l).Pairwise (fun a b => w b ≤ w a) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
      have hp' := List.pairwise_cons.mp hp; unfold insertDesc; by_cases h : w y ≤ w x
      · simp only [h, ↓reduceIte, List.pairwise_cons]
        exact ⟨fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hys; exact h; exact Int.le_trans (hp'.1 z hys) h, hp'⟩
      · simp only [h, ↓reduceIte, List.pairwise_cons]
        exact ⟨fun z hz => by rw [mem_insertDesc] at hz; rcases hz with rfl | hys; omega; exact hp'.1 z hys, ih hp'.2⟩
/-- `sortDesc w l` is pairwise non-increasing in `w`. -/
theorem pairwise_sortDesc {α : Type} (w : α → Int) (l : List α) : (sortDesc w l).Pairwise (fun a b => w b ≤ w a) := by
  induction l with | nil => simp [sortDesc] | cons x xs ih => exact pairwise_insertDesc w x ih
/-- Maximum of `0` and all values `f x` for `x in l`. -/
def listMax0 {α : Type} : List α → (α → Int) → Int
  | [], _ => 0 | x :: l, f => max (f x) (listMax0 l f)
/-- `0 <= listMax0 l f` unconditionally. -/
theorem listMax0_nonneg {α : Type} (l : List α) (f : α → Int) : 0 ≤ listMax0 l f := by
  induction l with | nil => exact Int.le_refl 0 | cons x l ih => unfold listMax0; omega
/-- Every member `a in l` satisfies `f a <= listMax0 l f`. -/
theorem le_listMax0_of_mem {α : Type} {l : List α} {a : α} (ha : a ∈ l) (f : α → Int) : f a ≤ listMax0 l f := by
  induction l with
  | nil => cases ha
  | cons x l ih => unfold listMax0; rcases List.mem_cons.mp ha with rfl | hl; omega; have := ih hl; omega
/-- Upper bound on `listMax0 l f` from a nonnegative pointwise upper bound `M`. -/
theorem listMax0_le {α : Type} {l : List α} {f : α → Int} {M : Int} (hM : 0 ≤ M)
    (h : ∀ x ∈ l, f x ≤ M) : listMax0 l f ≤ M := by
  induction l with | nil => exact hM | cons x l ih =>
    unfold listMax0; have := h x List.mem_cons_self; have := ih fun y hy => h y (List.mem_cons_of_mem x hy); omega
/-- Maximum incoming arc weight at vertex `v` (clamped below at `0`). -/
def maxInWeight {n : Nat} (D : Digraph n) (w : Fin D.m → Int) (v : Fin n) : Int :=
  listMax0 (List.finRange D.m) (fun a => if D.dst a == v then w a else 0)
/-- Positive-weight arcs entering vertex `v`, sorted descending by `w`. -/
def posInSorted {n : Nat} (D : Digraph n) (w : Fin D.m → Int) (v : Fin n) : List (Fin D.m) :=
  sortDesc w ((List.finRange D.m).filter (fun a => (D.dst a == v) && decide (0 < w a)))
/-- Greedy top-`b(v)` positive arcs entering vertex `v`. -/
def pickedIn {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int) (v : Fin n) : List (Fin D.m) :=
  (posInSorted D w v).take (b v)
/-- Greedy `M_in`-independent arc set `F` selecting up to `b(v)` heaviest positive arcs per `v`. -/
def greedyArcs {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int) : Fin D.m → Bool :=
  fun a => decide (a ∈ pickedIn D b w (D.dst a))
/-- Greedy vertex threshold `alpha(v)`: weight of the `b(v)`-th picked arc if full, else `0`. -/
def greedyAlpha {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int) (v : Fin n) : Int :=
  if (pickedIn D b w v).length == b v then
    match (pickedIn D b w v).getLast? with | some a => w a | none => 0
  else 0
/-- Witness for the `b(v)`-th picked arc at vertex `v` (`none` if `pickedIn` is empty). -/
def greedyAlphaArc? {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int) (v : Fin n) : Option (Fin D.m) :=
  (pickedIn D b w v).getLast?
private theorem mem_posInSorted {n : Nat} (D : Digraph n) (w : Fin D.m → Int) (v : Fin n) (a : Fin D.m) :
    a ∈ posInSorted D w v ↔ D.dst a = v ∧ 0 < w a := by
  unfold posInSorted; rw [mem_sortDesc, List.mem_filter]; simp [List.mem_finRange]
private theorem pickedIn_subset_posIn {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int) (v : Fin n)
    {a : Fin D.m} (ha : a ∈ pickedIn D b w v) : D.dst a = v ∧ 0 < w a :=
  (mem_posInSorted D w v a).mp (List.mem_of_mem_take ha)

private theorem natListSum_mem_eq_length {α : Type} [DecidableEq α]
    {univ l : List α} (hndU : univ.Nodup) (hndL : l.Nodup) (hsub : ∀ x ∈ l, x ∈ univ) :
    natListSum univ (fun x => if decide (x ∈ l) then 1 else 0) = l.length := by
  induction l generalizing univ with
  | nil => simp [natListSum_zero]
  | cons a l ih =>
      rw [List.nodup_cons] at hndL; rw [natListSum_split_mem hndU _ (hsub a List.mem_cons_self)]
      have h1 : (if decide (a ∈ a :: l) then 1 else 0) = 1 := by simp
      have htail : natListSum univ (fun x => if x = a then 0 else if decide (x ∈ a :: l) then 1 else 0) =
          natListSum univ (fun x => if decide (x ∈ l) then 1 else 0) :=
        natListSum_congr fun x _ => by by_cases hxa : x = a; subst hxa; simp [hndL.1]; simp [hxa]
      rw [h1, htail, ih hndU hndL.2 fun y hy => hsub y (List.mem_cons_of_mem a hy), List.length_cons]; omega

/-- Exact vertex indegree of `greedyArcs D b w` equals `(pickedIn D b w v).length`. -/
theorem dIn_greedyArcs {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int)
    (v : Fin n) : dIn D (greedyArcs D b w) v = (pickedIn D b w v).length := by
  have heq : dIn D (greedyArcs D b w) v =
      natListSum (List.finRange D.m) (fun a => if decide (a ∈ pickedIn D b w v) then 1 else 0) :=
    natListSum_congr fun a _ => by
      by_cases hdv : D.dst a = v
      · subst hdv; simp [greedyArcs]
      · have hnot : a ∉ pickedIn D b w v := fun hm => hdv (pickedIn_subset_posIn D b w v hm).1
        simp [beq_false_of_ne hdv, hnot]
  rw [heq]; exact natListSum_mem_eq_length (List.nodup_finRange D.m)
    ((nodup_sortDesc w ((List.nodup_finRange D.m).filter _)).take) (fun a _ => List.mem_finRange a)

/-- `greedyArcs D b w` is always independent in `M_in`. -/
theorem greedyArcs_inIndep {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int) :
    IsInIndep D b (greedyArcs D b w) := fun v => by
  rw [dIn_greedyArcs, pickedIn]; exact List.length_take_le (b v) (posInSorted D w v)

/-- Every arc selected by `greedyArcs D b w` has strictly positive weight `0 < w a`. -/
theorem greedyArcs_pos {n : Nat} {D : Digraph n} {b : Fin n → Nat} {w : Fin D.m → Int}
    {a : Fin D.m} (h : greedyArcs D b w a = true) : 0 < w a :=
  (pickedIn_subset_posIn D b w (D.dst a) (by simpa [greedyArcs] using h)).2

/-- `0 <= greedyAlpha D b w v` for every vertex `v`. -/
theorem greedyAlpha_nonneg {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int)
    (v : Fin n) : 0 ≤ greedyAlpha D b w v := by
  unfold greedyAlpha; split
  · cases hlast : (pickedIn D b w v).getLast? with
    | none => exact Int.le_refl 0
    | some a => simp only; have := (pickedIn_subset_posIn D b w v (List.mem_of_getLast? hlast)).2; omega
  · exact Int.le_refl 0

private theorem pairwise_getLast_le {α : Type} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) {a x : α} (hlast : l.getLast? = some a) (hx : x ∈ l) (hne : x ≠ a) : R x a := by
  induction l with
  | nil => simp at hlast
  | cons y ys ih =>
      rw [List.pairwise_cons] at hp; cases ys with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          rcases List.mem_cons.mp hx with rfl | hm; exact False.elim (hne hlast); cases hm
      | cons z zs =>
          have hlast' : (z :: zs).getLast? = some a := by simpa [List.getLast?_cons_cons] using hlast
          rcases List.mem_cons.mp hx with rfl | hm
          · exact hp.1 a (List.mem_of_getLast? hlast')
          · exact ih hp.2 hlast' hm

/-- Every picked arc `a` satisfies `greedyAlpha D b w (D.dst a) <= w a`. -/
theorem greedyAlpha_le_picked {n : Nat} {D : Digraph n} {b : Fin n → Nat} {w : Fin D.m → Int}
    {a : Fin D.m} (h : greedyArcs D b w a = true) : greedyAlpha D b w (D.dst a) ≤ w a := by
  have hm : a ∈ pickedIn D b w (D.dst a) := by simpa [greedyArcs] using h
  have hpos := (pickedIn_subset_posIn D b w (D.dst a) hm).2; unfold greedyAlpha; split
  · cases hlast : (pickedIn D b w (D.dst a)).getLast? with
    | none => simp only; omega
    | some amin =>
        simp only; by_cases heq : a = amin
        · subst heq; exact Int.le_refl _
        · exact pairwise_getLast_le ((pairwise_sortDesc w _).take) hlast hm heq
  · omega

/-- Under `PosCap n b`, every unpicked arc satisfies `w a <= greedyAlpha D b w (D.dst a)`. -/
theorem greedyAlpha_ge_unpicked {n : Nat} {D : Digraph n} {b : Fin n → Nat} (hb : PosCap n b)
    {w : Fin D.m → Int} {a : Fin D.m} (h : greedyArcs D b w a = false) : w a ≤ greedyAlpha D b w (D.dst a) := by
  by_cases hpos : 0 < w a
  · have hmem : a ∈ posInSorted D w (D.dst a) := (mem_posInSorted D w (D.dst a) a).mpr ⟨rfl, hpos⟩
    have hnot : a ∉ pickedIn D b w (D.dst a) := by simpa [greedyArcs] using h
    have hsplit : pickedIn D b w (D.dst a) ++ (posInSorted D w (D.dst a)).drop (b (D.dst a)) =
        posInSorted D w (D.dst a) := List.take_append_drop (b (D.dst a)) _
    have hdrop : a ∈ (posInSorted D w (D.dst a)).drop (b (D.dst a)) := by
      rw [← hsplit, List.mem_append] at hmem; exact hmem.resolve_left hnot
    have hge_len : b (D.dst a) < (posInSorted D w (D.dst a)).length := by
      by_cases hlt : b (D.dst a) < (posInSorted D w (D.dst a)).length; exact hlt
      exfalso; rw [List.drop_eq_nil_of_le (by omega)] at hdrop; cases hdrop
    have hlen : (pickedIn D b w (D.dst a)).length = b (D.dst a) := by unfold pickedIn; rw [List.length_take]; omega
    unfold greedyAlpha; simp only [hlen, beq_self_eq_true, ↓reduceIte]
    cases hlast : (pickedIn D b w (D.dst a)).getLast? with
    | none =>
        have heq0 := List.getLast?_eq_none_iff.mp hlast; have := hb (D.dst a)
        rw [heq0] at hlen; simp at hlen; omega
    | some amin =>
        have hpw : (pickedIn D b w (D.dst a) ++ (posInSorted D w (D.dst a)).drop (b (D.dst a))).Pairwise
            (fun x y => w y ≤ w x) := by rw [hsplit]; exact pairwise_sortDesc w _
        exact (List.pairwise_append.mp hpw).2.2 amin (List.mem_of_getLast? hlast) a hdrop
  · have := greedyAlpha_nonneg D b w (D.dst a); omega

/-- When `dIn D (greedyArcs D b w) v = b v` and `PosCap n b`, `greedyAlphaArc?` returns an arc in
`delta_F^-(v)` achieving weight `greedyAlpha D b w v`. -/
theorem greedyAlphaArc?_spec {n : Nat} {D : Digraph n} {b : Fin n → Nat} (hb : PosCap n b)
    (w : Fin D.m → Int) (v : Fin n) (hfull : dIn D (greedyArcs D b w) v = b v) :
    ∃ a : Fin D.m, greedyAlphaArc? D b w v = some a ∧
      greedyArcs D b w a = true ∧ D.dst a = v ∧ w a = greedyAlpha D b w v := by
  have hlen : (pickedIn D b w v).length = b v := by rw [← dIn_greedyArcs D b w v, hfull]
  have hbpos := hb v; cases hlast : (pickedIn D b w v).getLast? with
  | none => have heq0 := List.getLast?_eq_none_iff.mp hlast; rw [heq0] at hlen; simp at hlen; omega
  | some a =>
      have hm := List.mem_of_getLast? hlast; have hdst := (pickedIn_subset_posIn D b w v hm).1
      exact ⟨a, hlast, by simp [greedyArcs, hdst, hm], hdst, by unfold greedyAlpha; simp [hlen, hlast]⟩

/-- `greedyAlpha D b w v <= maxInWeight D w v` for every vertex `v`. -/
theorem greedyAlpha_le_maxIn {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int)
    (v : Fin n) : greedyAlpha D b w v ≤ maxInWeight D w v := by
  unfold greedyAlpha; split
  · cases hlast : (pickedIn D b w v).getLast? with
    | none => exact listMax0_nonneg _ _
    | some a =>
        have hdst := (pickedIn_subset_posIn D b w v (List.mem_of_getLast? hlast)).1
        simpa [maxInWeight, hdst] using
          le_listMax0_of_mem (List.mem_finRange a) (fun e => if D.dst e == v then w e else 0)
  · exact listMax0_nonneg _ _

/-- Master greedy per-vertex identity:
`sum_{a in F, dst a = v} w(a) = b(v) * alpha(v) + sum_{dst a = v} max(0, w(a) - alpha(v))`. -/
theorem greedy_vertex_sum_eq {n : Nat} {D : Digraph n} {b : Fin n → Nat} (hb : PosCap n b)
    (w : Fin D.m → Int) (v : Fin n) :
    intListSum (List.finRange D.m) (fun a => if greedyArcs D b w a && (D.dst a == v) then w a else 0) =
      (b v : Int) * greedyAlpha D b w v +
      intListSum (List.finRange D.m)
        (fun a => if D.dst a == v then max 0 (w a - greedyAlpha D b w v) else 0) := by
  by_cases hfull : dIn D (greedyArcs D b w) v = b v
  · have hsum_diff :
        intListSum (List.finRange D.m) (fun a => if D.dst a == v then max 0 (w a - greedyAlpha D b w v) else 0) =
        intListSum (List.finRange D.m)
          (fun a => if greedyArcs D b w a && (D.dst a == v) then w a - greedyAlpha D b w v else 0) :=
      intListSum_congr fun a _ => by
        cases hdv : (D.dst a == v) with
        | false => simp
        | true =>
            have hdst : D.dst a = v := by simpa using hdv
            cases hFa : greedyArcs D b w a with
            | true =>
                have hge := greedyAlpha_le_picked hFa; rw [hdst] at hge
                simp only [Bool.true_and, ↓reduceIte]; omega
            | false =>
                have hle := greedyAlpha_ge_unpicked hb hFa; rw [hdst] at hle
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
    have hsplit : intListSum (List.finRange D.m)
          (fun a => if greedyArcs D b w a && (D.dst a == v) then w a - greedyAlpha D b w v else 0) =
        intListSum (List.finRange D.m) (fun a => if greedyArcs D b w a && (D.dst a == v) then w a else 0) -
        intListSum (List.finRange D.m)
          (fun a => if greedyArcs D b w a && (D.dst a == v) then greedyAlpha D b w v else 0) := by
      rw [← intListSum_sub]
      exact intListSum_congr fun a _ => by cases greedyArcs D b w a <;> cases (D.dst a == v) <;> simp
    have hconst : intListSum (List.finRange D.m)
          (fun a => if greedyArcs D b w a && (D.dst a == v) then greedyAlpha D b w v else 0) =
        (b v : Int) * greedyAlpha D b w v := by
      have h1 : intListSum (List.finRange D.m)
            (fun a => if greedyArcs D b w a && (D.dst a == v) then greedyAlpha D b w v else 0) =
          intListSum (List.finRange D.m) (fun a =>
            ((if greedyArcs D b w a && (D.dst a == v) then 1 else 0 : Nat) : Int) * greedyAlpha D b w v) :=
        intListSum_congr fun a _ => by cases greedyArcs D b w a <;> cases (D.dst a == v) <;> simp
      rw [h1, ← intListSum_mul_right, ← intListSum_natCast]
      change ((dIn D (greedyArcs D b w) v : Nat) : Int) * greedyAlpha D b w v = _; rw [hfull]
    rw [hsum_diff, hsplit, hconst]; omega
  · have hlen_ne : (pickedIn D b w v).length ≠ b v := by rwa [← dIn_greedyArcs D b w v]
    have hα0 : greedyAlpha D b w v = 0 := by unfold greedyAlpha; simp [beq_false_of_ne hlen_ne]
    rw [hα0, Int.mul_zero, Int.zero_add]
    exact intListSum_congr fun a _ => by
      cases hdv : (D.dst a == v) with
      | false => simp
      | true =>
          have hdst : D.dst a = v := by simpa using hdv
          cases hFa : greedyArcs D b w a with
          | true => have := greedyArcs_pos hFa; simp only [Bool.true_and, ↓reduceIte]; omega
          | false =>
              have hle := greedyAlpha_ge_unpicked hb hFa; rw [hdst, hα0] at hle
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega

private theorem intListSum_group_by_dst {n : Nat} (D : Digraph n) (f : Fin D.m → Fin n → Int) :
    intListSum (List.finRange D.m) (fun a => f a (D.dst a)) =
      intListSum (List.finRange n) (fun v =>
        intListSum (List.finRange D.m) (fun a => if D.dst a == v then f a v else 0)) := by
  rw [intListSum_swap]
  exact intListSum_congr fun a _ => by
    rw [intListSum_eq_single (List.nodup_finRange n) (List.mem_finRange (D.dst a))]
    · simp
    · intro v _ hne; simp [beq_false_of_ne (Ne.symm hne)]

/-! ## Section 2: Minimum-Weight Arc in `F[X]` and Single-Component Contraction -/

private theorem natListSum_reindex_inj {α β : Type} [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (φ : α → β) (f : α → Nat) (g : β → Nat)
    (hmem : ∀ a ∈ l₁, φ a ∈ l₂)
    (hinj : ∀ a₁ ∈ l₁, ∀ a₂ ∈ l₁, φ a₁ = φ a₂ → a₁ = a₂)
    (heq : ∀ a ∈ l₁, f a = g (φ a))
    (hout : ∀ b ∈ l₂, (∀ a ∈ l₁, φ a ≠ b) → g b = 0) :
    natListSum l₁ f = natListSum l₂ g := by
  have h := intListSum_reindex_inj hnd₁ hnd₂ φ (fun a => (f a : Int)) (fun b => (g b : Int))
    hmem hinj (fun a ha => congrArg Nat.cast (heq a ha))
    (fun b hb hnot => by rw [hout b hb hnot]; rfl)
  rw [← intListSum_natCast, ← intListSum_natCast] at h
  exact Int.ofNat.inj h

/-- Find the first vertex belonging to bitmask `X`. -/
def firstVertInMask {n : Nat} (X : Mask n) : Option (Fin n) :=
  (List.finRange n).find? (fun v => memMask X v)

/-- If `nonemptyMask X = true`, `firstVertInMask X` returns some `r` with `memMask X r = true`. -/
theorem firstVertInMask_spec {n : Nat} {X : Mask n} (hne : nonemptyMask X = true) :
    ∃ r : Fin n, firstVertInMask X = some r ∧ memMask X r = true := by
  cases hf : firstVertInMask X with
  | some r => exact ⟨r, rfl, by simpa [firstVertInMask] using List.find?_some hf⟩
  | none =>
      obtain ⟨v, hv⟩ := (nonemptyMask_iff X).mp hne
      exact False.elim (List.find?_eq_none.mp hf v (List.mem_finRange v) hv)

/-- Find an arc `a_X in F[X]` minimizing `w` by sorting `F[X]` in descending `-w` order. -/
def findMinCompArc {n : Nat} (D : Digraph n) (w : Fin D.m → Int)
    (F : Fin D.m → Bool) (X : Mask n) : Option (Fin D.m) :=
  (sortDesc (fun a => -w a) ((List.finRange D.m).filter
    (fun a => F a && memMask X (D.src a) && memMask X (D.dst a)))).head?

/-- Specification of `findMinCompArc`: whenever `1 <= |F[X]|`, it returns an arc `a_X in F[X]`
minimizing `w` across `F[X]`. -/
theorem findMinCompArc_spec {n : Nat} {D : Digraph n} (w : Fin D.m → Int)
    {F : Fin D.m → Bool} {X : Mask n} (hpos : 1 ≤ inducedCount D F (memMask X)) :
    ∃ aX : Fin D.m, findMinCompArc D w F X = some aX ∧
      F aX = true ∧ memMask X (D.src aX) = true ∧ memMask X (D.dst aX) = true ∧
      ∀ e : Fin D.m, F e = true → memMask X (D.src e) = true → memMask X (D.dst e) = true →
        w aX ≤ w e := by
  let l := sortDesc (fun a => -w a) ((List.finRange D.m).filter
    (fun a => F a && memMask X (D.src a) && memMask X (D.dst a)))
  cases hl : l with
  | nil =>
      exfalso
      have hz : inducedCount D F (memMask X) = 0 := natListSum_eq_zero_of_forall fun a _ => by
        cases hc : (F a && memMask X (D.src a) && memMask X (D.dst a)) with
        | false => rfl
        | true =>
            have hm : a ∈ l := (mem_sortDesc _ a _).mpr (List.mem_filter.mpr ⟨List.mem_finRange a, hc⟩)
            rw [hl] at hm; cases hm
      omega
  | cons aX rest =>
      have haX_in := (List.mem_filter.mp ((mem_sortDesc _ aX _).mp (hl ▸ List.mem_cons_self))).2
      simp only [Bool.and_eq_true] at haX_in
      have hpw : (aX :: rest).Pairwise (fun x y => -w y ≤ -w x) := hl ▸ pairwise_sortDesc (fun a => -w a) _
      refine ⟨aX, by simp [findMinCompArc, l, hl], haX_in.1.1, haX_in.1.2, haX_in.2, fun e hFe hs hd => ?_⟩
      have he_mem : e ∈ aX :: rest := hl ▸ (mem_sortDesc _ e _).mpr
        (List.mem_filter.mpr ⟨List.mem_finRange e, by simp [hFe, hs, hd]⟩)
      rcases List.mem_cons.mp he_mem with rfl | hrest
      · exact Int.le_refl _
      · have := (List.pairwise_cons.mp hpw).1 e hrest; omega

/-- Vertex contraction map collapsing all vertices of `X` onto representative `r in X`. -/
def contractVert {n : Nat} (X : Mask n) (r : Fin n) (v : Fin n) : Fin n :=
  if memMask X v then r else v
private theorem contractVert_eq_r_iff {n : Nat} {X : Mask n} {r : Fin n} (hr : memMask X r = true)
    (v : Fin n) : contractVert X r v = r ↔ memMask X v = true := by
  unfold contractVert; cases hx : memMask X v with
  | true => simp | false => simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; intro h; rw [h, hr] at hx; cases hx
private theorem contractVert_eq_out_iff {n : Nat} {X : Mask n} {r : Fin n} (hr : memMask X r = true)
    {z : Fin n} (hz : memMask X z = false) (v : Fin n) : contractVert X r v = z ↔ v = z := by
  unfold contractVert; cases hx : memMask X v with
  | false => simp
  | true => simp only [↓reduceIte]; constructor <;> intro h; rw [← h, hr] at hz; cases hz; rw [h, hz] at hx; cases hx
/-- Contracted capacities `b'(v) = 1` for `v in X` and `b'(z) = b(z)` for `z notin X`. -/
def contractCap {n : Nat} (b : Fin n → Nat) (X : Mask n) : Fin n → Nat :=
  fun v => if memMask X v then 1 else b v
/-- Reduced arc weight after contracting `X` (Step 4): `w(a) - alpha(dst a) + theta` on `delta^-(X)`,
unchanged outside `A[X]`. -/
def reducedWeight {n : Nat} (D : Digraph n) (w : Fin D.m → Int)
    (alpha : Fin n → Int) (theta : Int) (X : Mask n) (a : Fin D.m) : Int :=
  if !memMask X (D.src a) && memMask X (D.dst a) then w a - alpha (D.dst a) + theta else w a
/-- Filtered arc list for the contracted digraph keeping only `a notin A[X]` with `0 < reducedWeight`. -/
def keptArcList {n : Nat} (D : Digraph n) (w : Fin D.m → Int)
    (alpha : Fin n → Int) (theta : Int) (X : Mask n) : List (Fin D.m) :=
  (List.finRange D.m).filter fun a =>
    !(memMask X (D.src a) && memMask X (D.dst a)) && decide (0 < reducedWeight D w alpha theta X a)
/-- Contracted multidigraph `D'` on `Fin n` with arcs indexed by `keptArcList`. -/
def contractDigraph {n : Nat} (D : Digraph n) (w : Fin D.m → Int)
    (alpha : Fin n → Int) (theta : Int) (X : Mask n) (r : Fin n) : Digraph n :=
  let kept := keptArcList D w alpha theta X
  { m := kept.length
    src := fun i => contractVert X r (D.src (kept[i.val]'i.isLt))
    dst := fun i => contractVert X r (D.dst (kept[i.val]'i.isLt)) }
/-- Original arc `psi(i) in A` corresponding to contracted arc `i` in `contractDigraph`. -/
def contractPsi {n : Nat} (D : Digraph n) (w : Fin D.m → Int) (alpha : Fin n → Int) (theta : Int)
    (X : Mask n) (r : Fin n) (i : Fin (contractDigraph D w alpha theta X r).m) : Fin D.m :=
  (keptArcList D w alpha theta X)[i.val]'i.isLt
/-- Contracted arc weights `w'(i) = reducedWeight(psi(i)) > 0`. -/
def contractWeight {n : Nat} (D : Digraph n) (w : Fin D.m → Int) (alpha : Fin n → Int) (theta : Int)
    (X : Mask n) (r : Fin n) (i : Fin (contractDigraph D w alpha theta X r).m) : Int :=
  reducedWeight D w alpha theta X (contractPsi D w alpha theta X r i)
private theorem length_filter_lt_of_false {α : Type} {l : List α} {p : α → Bool}
    {a : α} (ha : a ∈ l) (hfa : p a = false) : (l.filter p).length < l.length := by
  induction l with | nil => cases ha | cons x l ih =>
    simp only [List.filter_cons, List.length_cons]; rcases List.mem_cons.mp ha with rfl | hl
    · simp only [hfa, Bool.false_eq_true, ↓reduceIte]; have := List.length_filter_le p l; omega
    · have := ih hl; cases p x with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | true => simp only [↓reduceIte, List.length_cons]; omega
private theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with | nil => simp at hi | cons x l ih =>
    rw [List.nodup_cons] at hnd; cases i with
    | zero => cases j with | zero => rfl | succ j =>
        exfalso; apply hnd.1; have hj' : j < l.length := by simpa using hj
        have hxe : x = l[j]'hj' := by simpa using heq
        rw [hxe]; exact List.getElem_mem hj'
    | succ i => cases j with
      | zero =>
          exfalso; apply hnd.1; have hi' : i < l.length := by simpa using hi
          have hxe : l[i]'hi' = x := by simpa using heq
          rw [← hxe]; exact List.getElem_mem hi'
      | succ j => have := ih hnd.2 (by simpa using hi) (by simpa using hj) (by simpa using heq); omega
/-- Strict arc-count descent `(contractDigraph ...).m < D.m` whenever `A[X]` is nonempty. -/
theorem contractDigraph_m_lt {n : Nat} (D : Digraph n) (w : Fin D.m → Int)
    (alpha : Fin n → Int) (theta : Int) (X : Mask n) (r : Fin n)
    {aX : Fin D.m} (hs : memMask X (D.src aX) = true) (hd : memMask X (D.dst aX) = true) :
    (contractDigraph D w alpha theta X r).m < D.m := by
  unfold contractDigraph keptArcList; dsimp only
  simpa [List.length_finRange] using length_filter_lt_of_false (a := aX) (List.mem_finRange aX)
    (p := fun a => !(memMask X (D.src a) && memMask X (D.dst a)) &&
      decide (0 < reducedWeight D w alpha theta X a)) (by simp [hs, hd])
/-- `contractPsi` is injective because `keptArcList` is a `Nodup` filter of `List.finRange D.m`. -/
theorem contractPsi_inj {n : Nat} (D : Digraph n) (w : Fin D.m → Int)
    (alpha : Fin n → Int) (theta : Int) (X : Mask n) (r : Fin n)
    {i j : Fin (contractDigraph D w alpha theta X r).m}
    (h : contractPsi D w alpha theta X r i = contractPsi D w alpha theta X r j) : i = j :=
  Fin.ext (nodup_getElem_inj ((List.nodup_finRange D.m).filter _) i.isLt j.isLt h)
/-- Every contracted arc lies outside `A[X]` and has strictly positive reduced weight. -/
theorem contractPsi_props {n : Nat} (D : Digraph n) (w : Fin D.m → Int)
    (alpha : Fin n → Int) (theta : Int) (X : Mask n) (r : Fin n)
    (i : Fin (contractDigraph D w alpha theta X r).m) :
    (memMask X (D.src (contractPsi D w alpha theta X r i)) &&
      memMask X (D.dst (contractPsi D w alpha theta X r i))) = false ∧
    0 < contractWeight D w alpha theta X r i := by
  have hm := (List.mem_filter.mp (List.getElem_mem i.isLt)).2
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm; exact hm
/-- Inverse lookup: any original arc outside `A[X]` with positive reduced weight appears as `contractPsi i`. -/
theorem exists_contractPsi_of_kept {n : Nat} (D : Digraph n) (w : Fin D.m → Int)
    (alpha : Fin n → Int) (theta : Int) (X : Mask n) (r : Fin n)
    {a : Fin D.m} (hout : (memMask X (D.src a) && memMask X (D.dst a)) = false)
    (hpos : 0 < reducedWeight D w alpha theta X a) :
    ∃ i : Fin (contractDigraph D w alpha theta X r).m, contractPsi D w alpha theta X r i = a := by
  have hm : a ∈ keptArcList D w alpha theta X := List.mem_filter.mpr ⟨List.mem_finRange a, by simp [hout, hpos]⟩
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hm; exact ⟨⟨k, hk⟩, hget⟩

/-! ## Section 3: Constructive `algBB` and Pushforward Inductive Integral Dual Lifting -/
/-- Expand a contracted mask `S'` back to `V`: if `r in S'`, include all of `X`. -/
def expandMask {n : Nat} (X : Mask n) (r : Fin n) (S' : Mask n) : Mask n :=
  ofPred fun v => if memMask S' r then memMask S' v || memMask X v else memMask S' v
/-- Dual vertex potential `pot(v) = pv(v) + sum_{S ni v} pS(S)`. -/
def dualPot {n : Nat} (pv : Fin n → Int) (pS : Mask n → Int) (v : Fin n) : Int :=
  pv v + intListSum (List.finRange (2 ^ n)) (fun S => if memMask S v then pS S else 0)
/-- Integer primal weight `sum_{a in F} w(a)`. -/
def intPrimalObj {n : Nat} (D : Digraph n) (w : Fin D.m → Int) (F : Fin D.m → Bool) : Int :=
  intListSum (List.finRange D.m) (fun a => if F a then w a else 0)
/-- Integer dual objective matching `(23)`. -/
def intDualObj {n : Nat} (D : Digraph n) (b : Fin n → Nat)
    (pv : Fin n → Int) (pS : Mask n → Int) (q : Fin D.m → Int) : Int :=
  intListSum (List.finRange n) (fun v => (b v : Int) * pv v) +
  intListSum (List.finRange (2 ^ n))
    (fun S => if nonemptyMask S then ((capSum b (memMask S) : Int) - 1) * pS S else 0) +
  intListSum (List.finRange D.m) q
/-- Output bundle of `algBB`: a `b`-branching `F` and an integral dual triple `(pv, pS, q)`. -/
structure AlgBBResult {n : Nat} (D : Digraph n) where
  -- Selected `b`-branching arc set.
  F : Fin D.m → Bool
  -- Integral vertex dual variables `p(v)`.
  pv : Fin n → Int
  -- Integral subset dual variables `p(X)`.
  pS : Mask n → Int
  -- Integral arc dual variables `q(a)`.
  q : Fin D.m → Int
/-- Locate the unique (if any) contracted arc `i in F'` entering supernode `r`. -/
def findEnteringSupernode {n : Nat} (D' : Digraph n) (F' : Fin D'.m → Bool) (r : Fin n) : Option (Fin D'.m) :=
  (List.finRange D'.m).find? (fun i => F' i && (D'.dst i == r))
/-- Expand contracted branching `F'` back to `D` (Step 6, repairing the `alpha(Psi(a'), F)` reference). -/
def expandBranching {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int)
    (X : Mask n) (r : Fin n) (aX : Fin D.m)
    (F' : Fin (contractDigraph D w (greedyAlpha D b w) (w aX) X r).m → Bool) : Fin D.m → Bool :=
  let D' := contractDigraph D w (greedyAlpha D b w) (w aX) X r
  let dropped : Fin D.m := match findEnteringSupernode D' F' r with
    | some i0 => (greedyAlphaArc? D b w (D.dst (contractPsi D w (greedyAlpha D b w) (w aX) X r i0))).getD aX
    | none => aX
  fun a =>
    if memMask X (D.src a) && memMask X (D.dst a) then greedyArcs D b w a && (a != dropped)
    else (List.finRange D'.m).any (fun i => F' i && (contractPsi D w (greedyAlpha D b w) (w aX) X r i == a))
/-- Backward-pass inductive integral dual lifting via exact pushforward along `expandMask` and `contractPsi`. -/
def liftDual {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int)
    (X : Mask n) (r : Fin n) (aX : Fin D.m)
    (res' : AlgBBResult (contractDigraph D w (greedyAlpha D b w) (w aX) X r)) :
    (Fin n → Int) × (Mask n → Int) × (Fin D.m → Int) :=
  let D' := contractDigraph D w (greedyAlpha D b w) (w aX) X r
  let pv : Fin n → Int := fun v => if memMask X v then greedyAlpha D b w v - w aX + res'.pv r else res'.pv v
  let pS : Mask n → Int := fun S =>
    (if S == X then w aX - dualPot res'.pv res'.pS r else 0) +
    intListSum (List.finRange (2 ^ n)) (fun S' => if expandMask X r S' == S then res'.pS S' else 0)
  let q : Fin D.m → Int := fun a =>
    if memMask X (D.src a) && memMask X (D.dst a) then max 0 (w a - greedyAlpha D b w (D.dst a))
    else intListSum (List.finRange D'.m)
      (fun i => if contractPsi D w (greedyAlpha D b w) (w aX) X r i == a then res'.q i else 0)
  (pv, pS, q)
/-- Constructive multi-phase greedy algorithm `Algorithm bB` with repaired positive-arc
filtering and backward-pass inductive integral dual lifting. -/
def algBB {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int) : AlgBBResult D :=
  match findTightStrongComponent D b (greedyArcs D b w) with
  | none =>
      { F := greedyArcs D b w, pv := greedyAlpha D b w,
        pS := fun _ => 0, q := fun a => max 0 (w a - greedyAlpha D b w (D.dst a)) }
  | some X =>
      match firstVertInMask X, findMinCompArc D w (greedyArcs D b w) X with
      | some r, some aX =>
          let D' := contractDigraph D w (greedyAlpha D b w) (w aX) X r
          if _hlt : D'.m < D.m then
            let res' := algBB D' (contractCap b X) (contractWeight D w (greedyAlpha D b w) (w aX) X r)
            let (pv, pS, q) := liftDual D b w X r aX res'
            { F := expandBranching D b w X r aX res'.F, pv := pv, pS := pS, q := q }
          else { F := greedyArcs D b w, pv := greedyAlpha D b w,
                 pS := fun _ => 0, q := fun a => max 0 (w a - greedyAlpha D b w (D.dst a)) }
      | _, _ => { F := greedyArcs D b w, pv := greedyAlpha D b w,
                  pS := fun _ => 0, q := fun a => max 0 (w a - greedyAlpha D b w (D.dst a)) }
termination_by D.m

/-- Full inductive specification satisfied by `algBB D b w` under `PosCap n b`. -/
structure AlgBBSpec {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int)
    (res : AlgBBResult D) : Prop where
  -- Output `F` is a valid `b`-branching.
  is_bb : IsBBranching D b res.F
  -- Nonnegativity of integral vertex duals `pv(v) >= 0`.
  pv_nonneg : ∀ v : Fin n, 0 ≤ res.pv v
  -- Nonnegativity of integral set duals `pS(S) >= 0`.
  pS_nonneg : ∀ S : Mask n, 0 ≤ res.pS S
  -- Empty-set dual vanishes `pS(emptyset) = 0`.
  pS_empty : res.pS (emptyMask n) = 0
  -- Nonnegativity of integral arc duals `q(a) >= 0`.
  q_nonneg : ∀ a : Fin D.m, 0 ≤ res.q a
  -- Dual covering inequality `(24)` over `Int`.
  arc_cov : ∀ a : Fin D.m,
    w a ≤ res.pv (D.dst a) +
      intListSum (List.finRange (2 ^ n))
        (fun S => if memMask S (D.src a) && memMask S (D.dst a) then res.pS S else 0) + res.q a
  -- Exact strong duality: zero primal-dual gap over `Int`.
  zero_gap : intPrimalObj D w res.F = intDualObj D b res.pv res.pS res.q
  -- Inductive upper-bound invariant `pot(v) <= maxInWeight D w v`.
  pot_le : ∀ v : Fin n, dualPot res.pv res.pS v ≤ maxInWeight D w v

private theorem base_algBBSpec {n : Nat} (D : Digraph n) {b : Fin n → Nat} (hb : PosCap n b)
    (w : Fin D.m → Int) (hsp : IsSparsityIndep D b (greedyArcs D b w)) :
    AlgBBSpec D b w
      { F := greedyArcs D b w, pv := greedyAlpha D b w,
        pS := fun _ => 0, q := fun a => max 0 (w a - greedyAlpha D b w (D.dst a)) } := by
  refine ⟨⟨greedyArcs_inIndep D b w, hsp⟩, greedyAlpha_nonneg D b w,
    fun _ => Int.le_refl 0, rfl, fun _ => by dsimp only; omega, ?_, ?_, ?_⟩
  · intro a; dsimp only
    have hz : intListSum (List.finRange (2 ^ n))
        (fun S => if memMask S (D.src a) && memMask S (D.dst a) then (0 : Int) else 0) = 0 :=
      intListSum_eq_zero_of_forall fun _ _ => by split <;> rfl
    rw [hz]; omega
  · unfold intPrimalObj intDualObj; dsimp only
    have hset0 : intListSum (List.finRange (2 ^ n))
        (fun S => if nonemptyMask S then ((capSum b (memMask S) : Int) - 1) * (0 : Int) else 0) = 0 :=
      intListSum_eq_zero_of_forall fun _ _ => by split <;> simp
    rw [hset0, Int.add_zero,
      intListSum_group_by_dst D (fun a _ => if greedyArcs D b w a then w a else 0),
      intListSum_group_by_dst D (fun a v => max 0 (w a - greedyAlpha D b w v)), ← intListSum_add]
    exact intListSum_congr fun v _ => by
      have hrew : intListSum (List.finRange D.m)
            (fun a => if D.dst a == v then if greedyArcs D b w a then w a else 0 else 0) =
          intListSum (List.finRange D.m) (fun a => if greedyArcs D b w a && (D.dst a == v) then w a else 0) :=
        intListSum_congr fun a _ => by cases greedyArcs D b w a <;> cases (D.dst a == v) <;> rfl
      rw [hrew, greedy_vertex_sum_eq hb w v]
  · intro v; unfold dualPot; dsimp only
    have hz : intListSum (List.finRange (2 ^ n)) (fun S => if memMask S v then (0 : Int) else 0) = 0 :=
      intListSum_eq_zero_of_forall fun _ _ => by split <;> rfl
    rw [hz, Int.add_zero]; exact greedyAlpha_le_maxIn D b w v

private theorem pushforward_sum_eq {α β : Type} [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (hnd₂ : l₂.Nodup) (φ : α → β) (hmem : ∀ a ∈ l₁, φ a ∈ l₂)
    (p : α → Int) (g : β → Int) :
    intListSum l₂ (fun b => g b * intListSum l₁ (fun a => if φ a == b then p a else 0)) =
      intListSum l₁ (fun a => g (φ a) * p a) := by
  have h1 : intListSum l₂ (fun b => g b * intListSum l₁ (fun a => if φ a == b then p a else 0)) =
      intListSum l₂ (fun b => intListSum l₁ (fun a => if φ a == b then g b * p a else 0)) :=
    intListSum_congr fun b _ => by
      rw [intListSum_mul_left]; exact intListSum_congr fun a _ => by cases (φ a == b) <;> simp
  rw [h1, intListSum_swap]; exact intListSum_congr fun a ha => by
    rw [intListSum_eq_single hnd₂ (hmem a ha)]; simp; intro b _ hne; simp [beq_false_of_ne (Ne.symm hne)]

private theorem ite_nonneg_zero {P : Prop} [Decidable P] {x : Int} (hx : 0 ≤ x) :
    0 ≤ if P then x else 0 := by split; exact hx; exact Int.le_refl 0

private theorem capSum_expandMask_clean {n : Nat} (b : Fin n → Nat) {X : Mask n} {r : Fin n}
    (hr : memMask X r = true) {S' : Mask n}
    (hc : ∀ y : Fin n, memMask X y = true → y ≠ r → memMask S' y = false) :
    ((capSum b (memMask (expandMask X r S')) : Int) - 1) =
      ((capSum (contractCap b X) (memMask S') : Int) - 1) +
      if memMask S' r then ((capSum b (memMask X) : Int) - 1) else 0 := by
  cases hSr : memMask S' r with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      have hcap : capSum b (memMask (expandMask X r S')) = capSum (contractCap b X) (memMask S') :=
        natListSum_congr fun v _ => by
          simp only [expandMask, memMask_ofPred, hSr, Bool.false_eq_true, ↓reduceIte]
          by_cases hvr : v = r
          · subst hvr; simp [hSr]
          · cases hXv : memMask X v with | false => simp [contractCap, hXv] | true => simp [hc v hXv hvr]
      rw [hcap]
  | true =>
      simp only [↓reduceIte]
      have h1 : capSum (contractCap b X) (memMask S') =
          1 + natListSum (List.finRange n) (fun v => if !memMask X v && memMask S' v then b v else 0) := by
        unfold capSum; rw [natListSum_split_mem (List.nodup_finRange n) _ (List.mem_finRange r)]
        simp only [hSr, ↓reduceIte, contractCap, hr]; congr 1
        exact natListSum_congr fun v _ => by
          by_cases hvr : v = r
          · subst hvr; simp [hr]
          · cases hXv : memMask X v with | false => simp [hvr] | true => simp [hvr, hc v hXv hvr]
      have h2 : capSum b (memMask (expandMask X r S')) = capSum b (memMask X) +
          natListSum (List.finRange n) (fun v => if !memMask X v && memMask S' v then b v else 0) := by
        unfold capSum; rw [← natListSum_add]
        exact natListSum_congr fun v _ => by
          simp only [expandMask, memMask_ofPred, hSr, ↓reduceIte]; cases memMask X v <;> cases memMask S' v <;> simp
      omega

private theorem algBB_ind_step {n : Nat} (D : Digraph n) {b : Fin n → Nat} (hb : PosCap n b)
    (w : Fin D.m → Int) {X : Mask n} (hsc : IsStrongComponent D (greedyArcs D b w) (memMask X))
    (htight : inducedCount D (greedyArcs D b w) (memMask X) = capSum b (memMask X))
    (hcirc : IsSparsityCircuit D b (inducedSub D (greedyArcs D b w) (memMask X)))
    {r : Fin n} (hr_mem : memMask X r = true) {aX : Fin D.m} (haX_F0 : greedyArcs D b w aX = true)
    (haX_src : memMask X (D.src aX) = true) (haX_dst : memMask X (D.dst aX) = true)
    (haX_min : ∀ e, greedyArcs D b w e = true → memMask X (D.src e) = true →
      memMask X (D.dst e) = true → w aX ≤ w e)
    (res' : AlgBBResult (contractDigraph D w (greedyAlpha D b w) (w aX) X r))
    (hspec' : AlgBBSpec (contractDigraph D w (greedyAlpha D b w) (w aX) X r) (contractCap b X)
      (contractWeight D w (greedyAlpha D b w) (w aX) X r) res') :
    let (pv, pS, q) := liftDual D b w X r aX res'
    AlgBBSpec D b w { F := expandBranching D b w X r aX res'.F, pv := pv, pS := pS, q := q } := by
  let D' := contractDigraph D w (greedyAlpha D b w) (w aX) X r
  let b' := contractCap b X; let w' := contractWeight D w (greedyAlpha D b w) (w aX) X r
  let ψ := contractPsi D w (greedyAlpha D b w) (w aX) X r
  change AlgBBSpec D' b' w' res' at hspec'
  let F := expandBranching D b w X r aX res'.F
  let pv := (liftDual D b w X r aX res').1
  let pS := (liftDual D b w X r aX res').2.1
  let q := (liftDual D b w X r aX res').2.2
  let dropped : Fin D.m := match findEnteringSupernode D' res'.F r with
    | some i0 => (greedyAlphaArc? D b w (D.dst (ψ i0))).getD aX | none => aX
  have hneX : nonemptyMask X = true := (nonemptyMask_iff X).mpr hsc.1
  obtain ⟨hcut0, hsat, _, _⟩ := lemma6_circuit_and_props hb (greedyArcs_inIndep D b w) hsc htight
  have hθ_pos : 0 < w aX := greedyArcs_pos haX_F0
  have hD'_src : ∀ i : Fin D'.m, D'.src i = contractVert X r (D.src (ψ i)) := fun _ => rfl
  have hD'_dst : ∀ i : Fin D'.m, D'.dst i = contractVert X r (D.dst (ψ i)) := fun _ => rfl
  have hdst_r : ∀ i : Fin D'.m, D'.dst i = r ↔ memMask X (D.dst (ψ i)) = true :=
    fun i => contractVert_eq_r_iff hr_mem (D.dst (ψ i))
  have hψ_out : ∀ i : Fin D'.m, (memMask X (D.src (ψ i)) && memMask X (D.dst (ψ i))) = false :=
    fun i => (contractPsi_props D w _ _ X r i).1
  have hψ_inj : ∀ {i j : Fin D'.m}, ψ i = ψ j → i = j := fun h => contractPsi_inj D w _ _ X r h
  have hθ_le_α : ∀ y : Fin n, memMask X y = true → w aX ≤ greedyAlpha D b w y := fun y hy => by
    obtain ⟨amin, _, hFm, hdm, hwm⟩ := greedyAlphaArc?_spec hb w y (hsat y hy)
    rw [← hwm]; exact haX_min amin hFm (no_arc_entering_of_cutIn_zero hcut0 amin hFm (hdm ▸ hy)) (hdm ▸ hy)
  have hmax_r : maxInWeight D' w' r ≤ w aX := by
    apply listMax0_le (by omega); intro i _
    cases hdi : (D'.dst i == r) with | false => simp; omega | true =>
      simp only [↓reduceIte]; have hdstX := (hdst_r i).mp (by simpa using hdi)
      have hsrcX : memMask X (D.src (ψ i)) = false := by
        have ho := hψ_out i; cases hs : memMask X (D.src (ψ i)) with | false => rfl | true => simp [hs, hdstX] at ho
      have hnotF0 : greedyArcs D b w (ψ i) = false := by
        cases hFa : greedyArcs D b w (ψ i) with | false => rfl | true =>
          have := no_arc_entering_of_cutIn_zero hcut0 (ψ i) hFa hdstX; rw [hsrcX] at this; cases this
      have hwle := greedyAlpha_ge_unpicked hb hnotF0
      change reducedWeight D w (greedyAlpha D b w) (w aX) X (ψ i) ≤ w aX
      unfold reducedWeight; simp only [hsrcX, Bool.not_false, hdstX, Bool.and_self, ↓reduceIte]; omega
  have hmax_iso : ∀ y : Fin n, memMask X y = true → y ≠ r → maxInWeight D' w' y = 0 := fun y hy hne => by
    have hle0 : maxInWeight D' w' y ≤ 0 := listMax0_le (Int.le_refl 0) fun i _ => by
      have hnd : D'.dst i ≠ y := by
        rw [hD'_dst i]; unfold contractVert; cases hx : memMask X (D.dst (ψ i)) with
        | true => simp [Ne.symm hne]
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; intro h; rw [h, hy] at hx; cases hx
      simp [beq_false_of_ne hnd]
    have hnn := listMax0_nonneg (List.finRange D'.m) (fun i => if D'.dst i == y then w' i else 0)
    change 0 ≤ maxInWeight D' w' y at hnn; omega
  have hmax_out : ∀ z : Fin n, memMask X z = false → maxInWeight D' w' z ≤ maxInWeight D w z :=
    fun z hz => listMax0_le (listMax0_nonneg _ _) fun i _ => by
      cases hdi : (D'.dst i == z) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact listMax0_nonneg _ _
      | true =>
          simp only [↓reduceIte]
          have ha_dst := (contractVert_eq_out_iff hr_mem hz _).mp (by rw [← hD'_dst i]; simpa using hdi)
          have hw_eq : w' i = w (ψ i) := by
            change reducedWeight D w _ _ X (ψ i) = w (ψ i); unfold reducedWeight; simp [ha_dst, hz]
          rw [hw_eq]; simpa [maxInWeight, ha_dst] using
            le_listMax0_of_mem (List.mem_finRange (ψ i)) (fun e => if D.dst e == z then w e else 0)
  have hpv'_iso : ∀ y, memMask X y = true → y ≠ r → res'.pv y = 0 := fun y hy hne => by
    have hpot := hspec'.pot_le y; rw [hmax_iso y hy hne] at hpot; unfold dualPot at hpot
    have hsnn : 0 ≤ intListSum (List.finRange (2 ^ n)) (fun S => if memMask S y then res'.pS S else 0) :=
      intListSum_nonneg fun S _ => ite_nonneg_zero (hspec'.pS_nonneg S)
    have := hspec'.pv_nonneg y; omega
  have hpS'_clean : ∀ S', res'.pS S' ≠ 0 → ∀ y, memMask X y = true → y ≠ r → memMask S' y = false :=
    fun S' hnz y hy hne => by
      cases hSy : memMask S' y with | false => rfl | true =>
        exfalso; apply hnz; have hpot := hspec'.pot_le y; rw [hmax_iso y hy hne] at hpot; unfold dualPot at hpot
        rw [intListSum_split_mem (List.nodup_finRange (2 ^ n)) _ (List.mem_finRange S')] at hpot
        simp only [hSy, ↓reduceIte] at hpot
        have hrest : 0 ≤ intListSum (List.finRange (2 ^ n))
            (fun T => if T = S' then 0 else if memMask T y then res'.pS T else 0) :=
          intListSum_nonneg fun T _ => by by_cases hT : T = S' <;> simp [hT, ite_nonneg_zero, hspec'.pS_nonneg T]
        have := hspec'.pv_nonneg y; have := hspec'.pS_nonneg S'; omega
  have hΛ_le : dualPot res'.pv res'.pS r ≤ w aX := Int.le_trans (hspec'.pot_le r) hmax_r
  have hunique_enter : ∀ i₁ i₂ : Fin D'.m,
      res'.F i₁ = true → D'.dst i₁ = r → res'.F i₂ = true → D'.dst i₂ = r → i₁ = i₂ := by
    intro i₁ i₂ h1 hd1 h2 hd2; by_cases hne : i₁ = i₂; exact hne; exfalso
    have hdin := hspec'.is_bb.1 r; have hbr : b' r = 1 := by simp [b', contractCap, hr_mem]
    unfold dIn at hdin; rw [natListSum_split_mem (List.nodup_finRange D'.m) _ (List.mem_finRange i₁)] at hdin
    have ht1 : (if res'.F i₁ && (D'.dst i₁ == r) then 1 else 0) = 1 := by simp [h1, hd1]
    have ht2 := le_natListSum_of_mem (List.mem_finRange i₂)
      (fun a => if a = i₁ then 0 else if res'.F a && (D'.dst a == r) then 1 else 0)
    simp only [Ne.symm hne, ↓reduceIte, h2, hd2, beq_self_eq_true, Bool.and_self] at ht2; omega
  have hdropped_in : greedyArcs D b w dropped = true ∧
      memMask X (D.src dropped) = true ∧ memMask X (D.dst dropped) = true := by
    dsimp only [dropped]; cases hfe : findEnteringSupernode D' res'.F r with
    | none => exact ⟨haX_F0, haX_src, haX_dst⟩
    | some i0 =>
        have hi0 := List.find?_some hfe; simp only [Bool.and_eq_true, beq_iff_eq] at hi0
        have hdst0X := (hdst_r i0).mp hi0.2
        obtain ⟨amin, hga, hFm, hdm, _⟩ := greedyAlphaArc?_spec hb w (D.dst (ψ i0)) (hsat _ hdst0X)
        dsimp only; rw [hga]; simp only [Option.getD_some]
        exact ⟨hFm, no_arc_entering_of_cutIn_zero hcut0 amin hFm (hdm ▸ hdst0X), hdm ▸ hdst0X⟩
  have hF_inX : ∀ a, memMask X (D.src a) = true → memMask X (D.dst a) = true →
      F a = (greedyArcs D b w a && (a != dropped)) := fun a hs hd => by
    simp [F, expandBranching, hs, hd, dropped, D', ψ]
  have hF_psi : ∀ i : Fin D'.m, F (ψ i) = res'.F i := fun i => by
    have ho := hψ_out i; simp only [F, expandBranching, ho, Bool.false_eq_true, ↓reduceIte]
    cases hFi : res'.F i with
    | true => simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]; exact ⟨i, List.mem_finRange i, hFi, rfl⟩
    | false =>
        rw [Bool.eq_false_iff]; intro hany; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
        obtain ⟨j, _, hFj, heq⟩ := hany; rw [hψ_inj heq] at hFj; rw [hFi] at hFj; cases hFj
  have hF_out0 : ∀ a, (memMask X (D.src a) && memMask X (D.dst a)) = false →
      (∀ i ∈ List.finRange D'.m, ψ i ≠ a) → F a = false := fun a ho hnot => by
    simp only [F, expandBranching, ho, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.eq_false_iff]; intro hany; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
    obtain ⟨i, hi, _, heq⟩ := hany; exact hnot i hi heq
  -- 1. Prove `IsInIndep D b F`.
  have hF_in : IsInIndep D b F := fun v => by
    cases hXv : memMask X v with
    | false =>
        have hdin_eq : dIn D' res'.F v = dIn D F v :=
          natListSum_reindex_inj (List.nodup_finRange D'.m) (List.nodup_finRange D.m)
            ψ _ _ (fun _ _ => List.mem_finRange _) (fun _ _ _ _ h => hψ_inj h)
            (fun i _ => by
              rw [hF_psi i]; have hiff := contractVert_eq_out_iff hr_mem hXv (D.dst (ψ i))
              by_cases hd : D.dst (ψ i) = v
              · have hcv := hiff.mpr hd; rw [hD'_dst i, hcv, hd]
              · have hnd : D'.dst i ≠ v := fun h => hd (hiff.mp (hD'_dst i ▸ h))
                simp [beq_false_of_ne hd, beq_false_of_ne hnd])
            (fun a _ hnot => by cases hdv : (D.dst a == v) with | false => simp | true =>
              have hda : D.dst a = v := by simpa using hdv
              simp [hF_out0 a (by simp [hda, hXv]) hnot])
        have hb'_eq : b' v = b v := by simp [b', contractCap, hXv]
        have := hspec'.is_bb.1 v; omega
    | true =>
        let gIn : Fin D.m → Nat := fun a => if memMask X (D.src a) && F a && (D.dst a == v) then 1 else 0
        let gOut : Fin D.m → Nat := fun a => if !memMask X (D.src a) && F a && (D.dst a == v) then 1 else 0
        let gOut' : Fin D'.m → Nat := fun i => if res'.F i && (D.dst (ψ i) == v) then 1 else 0
        have hsplit : dIn D F v = natListSum (List.finRange D.m) gIn + natListSum (List.finRange D.m) gOut := by
          unfold dIn; rw [← natListSum_add]
          exact natListSum_congr fun a _ => by
            simp only [gIn, gOut]; cases memMask X (D.src a) <;> cases F a <;> cases (D.dst a == v) <;> rfl
        have hin_part : natListSum (List.finRange D.m) gIn + (if D.dst dropped == v then 1 else 0) = b v := by
          have hF0v : dIn D (greedyArcs D b w) v = b v := hsat v hXv
          have hF0_in : dIn D (greedyArcs D b w) v = natListSum (List.finRange D.m)
              (fun a => if memMask X (D.src a) && greedyArcs D b w a && (D.dst a == v) then 1 else 0) :=
            natListSum_congr fun a _ => by cases hdv : (D.dst a == v) with | false => simp | true =>
              have hda : D.dst a = v := by simpa using hdv
              cases hFa : greedyArcs D b w a with
              | false => simp | true => simp [no_arc_entering_of_cutIn_zero hcut0 a hFa (hda ▸ hXv)]
          rw [hF0_in, natListSum_split_mem (List.nodup_finRange D.m) _ (List.mem_finRange dropped)] at hF0v
          have hdt : (if memMask X (D.src dropped) && greedyArcs D b w dropped && (D.dst dropped == v) then 1 else 0) =
              if D.dst dropped == v then 1 else 0 := by simp [hdropped_in.1, hdropped_in.2.1]
          have hrest : natListSum (List.finRange D.m) gIn = natListSum (List.finRange D.m) (fun a =>
              if a = dropped then 0
              else if memMask X (D.src a) && greedyArcs D b w a && (D.dst a == v) then 1 else 0) :=
            natListSum_congr fun a _ => by
              simp only [gIn]; cases hdv : (D.dst a == v) with
              | false => by_cases ha : a = dropped <;> simp [ha]
              | true =>
                  have hda : D.dst a = v := by simpa using hdv
                  cases hs : memMask X (D.src a) with
                  | false => by_cases ha : a = dropped <;> simp [ha]
                  | true =>
                      rw [hF_inX a hs (hda ▸ hXv)]
                      by_cases ha : a = dropped <;> simp [ha, bne_iff_ne]
          omega
        have hout_part : natListSum (List.finRange D.m) gOut ≤ (if D.dst dropped == v then 1 else 0) := by
          have hre : natListSum (List.finRange D'.m) gOut' = natListSum (List.finRange D.m) gOut :=
            natListSum_reindex_inj (List.nodup_finRange D'.m) (List.nodup_finRange D.m)
              ψ _ _ (fun _ _ => List.mem_finRange _) (fun _ _ _ _ h => hψ_inj h)
              (fun i _ => by simp only [gOut', gOut]; rw [hF_psi i]; cases hdv : (D.dst (ψ i) == v) with
                | false => simp
                | true =>
                    have hda : D.dst (ψ i) = v := by simpa using hdv
                    have hs : memMask X (D.src (ψ i)) = false := by
                      have ho := hψ_out i; cases h1 : memMask X (D.src (ψ i)) with
                      | false => rfl | true => simp [h1, hda, hXv] at ho
                    simp [hs])
              (fun a _ hnot => by
                simp only [gOut]; cases hs : memMask X (D.src a) with
                | true => simp | false => simp [hF_out0 a (by simp [hs]) hnot])
          rw [← hre]; cases hfe : findEnteringSupernode D' res'.F r with
          | none =>
              have hz : natListSum (List.finRange D'.m) gOut' = 0 :=
                natListSum_eq_zero_of_forall fun i _ => by
                  simp only [gOut']; cases hFi : res'.F i with | false => simp | true =>
                    cases hdv : (D.dst (ψ i) == v) with | false => simp | true =>
                      have hda : D.dst (ψ i) = v := by simpa using hdv
                      have hdr := (hdst_r i).mpr (hda ▸ hXv)
                      have := List.find?_eq_none.mp hfe i (List.mem_finRange i); simp [hFi, hdr] at this
              omega
          | some i0 =>
              have hi0 := List.find?_some hfe; simp only [Bool.and_eq_true, beq_iff_eq] at hi0
              obtain ⟨amin, hga, _, hdm, _⟩ := greedyAlphaArc?_spec hb w (D.dst (ψ i0)) (hsat _ ((hdst_r i0).mp hi0.2))
              have hdrop_dst : D.dst dropped = D.dst (ψ i0) := by simp [dropped, hfe, hga, hdm]
              rw [natListSum_eq_single (List.nodup_finRange D'.m) (List.mem_finRange i0)]
              · simp only [gOut']; rw [← hdrop_dst]; cases (D.dst dropped == v) <;> cases res'.F i0 <;> simp
              · intro i _ hne; simp only [gOut']; cases hFi : res'.F i with | false => simp | true =>
                  cases hdv : (D.dst (ψ i) == v) with | false => simp | true =>
                    have hda : D.dst (ψ i) = v := by simpa using hdv
                    exact False.elim (hne (hunique_enter i i0 hFi ((hdst_r i).mpr (hda ▸ hXv)) hi0.1 hi0.2))
        omega
  -- 2. Prove `IsSparsityIndep D b F`.
  have hF_sp : IsSparsityIndep D b F := fun Y ⟨y0, hy0⟩ => by
    let fIn : Fin D.m → Nat :=
      fun a => if (memMask X (D.src a) && memMask X (D.dst a)) && F a && Y (D.src a) && Y (D.dst a) then 1 else 0
    let fOut : Fin D.m → Nat :=
      fun a => if !(memMask X (D.src a) && memMask X (D.dst a)) && F a && Y (D.src a) && Y (D.dst a) then 1 else 0
    let fOut' : Fin D'.m → Nat := fun i => if res'.F i && Y (D.src (ψ i)) && Y (D.dst (ψ i)) then 1 else 0
    have hsplit : inducedCount D F Y = natListSum (List.finRange D.m) fIn + natListSum (List.finRange D.m) fOut := by
      unfold inducedCount; rw [← natListSum_add]; exact natListSum_congr fun a _ => by
        simp only [fIn, fOut]; cases (memMask X (D.src a) && memMask X (D.dst a)) <;>
          cases F a <;> cases Y (D.src a) <;> cases Y (D.dst a) <;> rfl
    have hout_re : natListSum (List.finRange D'.m) fOut' = natListSum (List.finRange D.m) fOut :=
      natListSum_reindex_inj (List.nodup_finRange D'.m) (List.nodup_finRange D.m)
        ψ _ _ (fun _ _ => List.mem_finRange _) (fun _ _ _ _ h => hψ_inj h)
        (fun i _ => by simp only [fOut', fOut]; rw [hψ_out i, hF_psi i]; simp)
        (fun a _ hnot => by
          simp only [fOut]; cases ho : (memMask X (D.src a) && memMask X (D.dst a)) with
          | true => simp | false => simp [hF_out0 a ho hnot])
    by_cases hYX : ∃ v, Y v = true ∧ memMask X v = true
    · obtain ⟨vX, hvY, hvX⟩ := hYX
      let Yin : Fin n → Bool := fun v => Y v && memMask X v
      let Yout : Fin n → Bool := fun v => Y v && !memMask X v
      let Y' : Fin n → Bool := fun v => Yout v || (v == r)
      have hin_le : natListSum (List.finRange D.m) fIn + 1 ≤ capSum b Yin := by
        have h1 := hcirc.2 dropped (by simp [inducedSub, hdropped_in.1, hdropped_in.2.1, hdropped_in.2.2]) Yin
          ⟨vX, by simp [Yin, hvY, hvX]⟩
        have hle : natListSum (List.finRange D.m) fIn ≤ inducedCount D (fun e => if e = dropped then false else
            inducedSub D (greedyArcs D b w) (memMask X) e) Yin :=
          natListSum_le fun a _ => by cases hs : memMask X (D.src a) with | false => simp [fIn, hs] | true =>
            cases hd : memMask X (D.dst a) with | false => simp [fIn, hd] | true =>
              simp only [fIn]; rw [hF_inX a hs hd]
              by_cases ha : a = dropped <;> simp [ha, bne_iff_ne, inducedSub, Yin, hs, hd] <;>
                cases greedyArcs D b w a <;> cases Y (D.src a) <;> cases Y (D.dst a) <;> simp
        omega
      have hout_le : natListSum (List.finRange D'.m) fOut' ≤ inducedCount D' res'.F Y' :=
        natListSum_le fun i _ => by
          simp only [fOut']; cases res'.F i <;> cases hYs : Y (D.src (ψ i)) <;> cases hYd : Y (D.dst (ψ i)) <;> simp
          have h1 : Y' (D'.src i) = true := by
            rw [hD'_src i]; unfold Y' Yout contractVert; cases hx : memMask X (D.src (ψ i)) <;> simp [hYs, hx]
          have h2 : Y' (D'.dst i) = true := by
            rw [hD'_dst i]; unfold Y' Yout contractVert; cases hx : memMask X (D.dst (ψ i)) <;> simp [hYd, hx]
          simp [h1, h2]
      have hsp' := hspec'.is_bb.2 Y' ⟨r, by simp [Y']⟩
      have hcapY' : capSum b' Y' = capSum b Yout + 1 := by
        unfold capSum; rw [natListSum_split_mem (List.nodup_finRange n) _ (List.mem_finRange r)]
        have hrY' : Y' r = true := by simp [Y']
        have hbr : b' r = 1 := by simp [b', contractCap, hr_mem]
        simp only [hrY', ↓reduceIte, hbr]
        have hrest : natListSum (List.finRange n) (fun v => if v = r then 0 else if Y' v then b' v else 0) =
            natListSum (List.finRange n) (fun v => if Yout v then b v else 0) :=
          natListSum_congr fun v _ => by
            by_cases hvr : v = r
            · subst hvr; simp [Yout, hr_mem]
            · cases hXv : memMask X v <;> simp [hvr, Y', Yout, b', contractCap, hXv]
        rw [hrest]; omega
      have hcap_sum : capSum b Yin + capSum b Yout = capSum b Y := by
        unfold capSum; rw [← natListSum_add]
        exact natListSum_congr fun v _ => by cases hYv : Y v <;> cases hXv : memMask X v <;> simp [Yin, Yout, hYv, hXv]
      omega
    · have hdisj : ∀ v, Y v = true → memMask X v = false := fun v hv => by
        cases hx : memMask X v with | false => rfl | true => exact False.elim (hYX ⟨v, hv, hx⟩)
      have hin0 : natListSum (List.finRange D.m) fIn = 0 :=
        natListSum_eq_zero_of_forall fun a _ => by
          cases hYs : Y (D.src a) with | false => simp [fIn, hYs] | true => simp [fIn, hdisj _ hYs]
      have hout_eq : natListSum (List.finRange D'.m) fOut' = inducedCount D' res'.F Y :=
        natListSum_congr fun i _ => by
          have hpt : ∀ u : Fin n, Y (contractVert X r u) = Y u := fun u => by
            unfold contractVert; cases hx : memMask X u with | false => rfl | true =>
              cases hYr : Y r with
              | true => exact False.elim (by have := hdisj r hYr; rw [hr_mem] at this; cases this)
              | false => cases hYu : Y u with
                | false => simp [hYr] | true => exact False.elim (by have := hdisj u hYu; rw [hx] at this; cases this)
          simp only [fOut']; rw [hD'_src i, hD'_dst i, hpt, hpt]
      have hcap_eq : capSum b' Y = capSum b Y := natListSum_congr fun v _ => by
        cases hYv : Y v with | false => simp | true => simp [b', contractCap, hdisj v hYv]
      have := hspec'.is_bb.2 Y ⟨y0, hy0⟩; omega
  -- 3. Dual nonnegativity, empty-set vanishing, and pushforward sum identity.
  have hpv_nn : ∀ v, 0 ≤ pv v := fun v => by
    cases hx : memMask X v with
    | false => simp only [pv, liftDual, hx, Bool.false_eq_true, ↓reduceIte]; exact hspec'.pv_nonneg v
    | true => simp only [pv, liftDual, hx, ↓reduceIte]; have := hθ_le_α v hx; have := hspec'.pv_nonneg r; omega
  have hpS_nn : ∀ S, 0 ≤ pS S := fun S => by
    simp only [pS, liftDual]
    have h1 : 0 ≤ (if S == X then w aX - dualPot res'.pv res'.pS r else 0) := ite_nonneg_zero (by omega)
    have h2 : 0 ≤ intListSum (List.finRange (2 ^ n)) (fun S' => if expandMask X r S' == S then res'.pS S' else 0) :=
      intListSum_nonneg fun S' _ => ite_nonneg_zero (hspec'.pS_nonneg S')
    omega
  have hpS_emp : pS (emptyMask n) = 0 := by
    simp only [pS, liftDual]
    have hne_emp : (emptyMask n == X) = false :=
      beq_false_of_ne fun h => by rw [← h, nonemptyMask_empty] at hneX; cases hneX
    simp only [hne_emp, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    apply intListSum_eq_zero_of_forall; intro S' _
    cases heq : (expandMask X r S' == emptyMask n) with | false => rfl | true =>
      have hE : expandMask X r S' = emptyMask n := by simpa using heq
      have hSr : memMask S' r = false := by
        have := congrArg (fun M => memMask M r) hE; simp only [expandMask, memMask_ofPred, memMask_empty] at this
        cases h1 : memMask S' r with | false => rfl | true => simp [h1, hr_mem] at this
      have hS0 : S' = emptyMask n := maskExt fun v => by
        simpa [expandMask, memMask_ofPred, hSr] using congrArg (fun M => memMask M v) hE
      simp [hS0, hspec'.pS_empty]
  have hq_nn : ∀ a, 0 ≤ q a := fun a => by
    simp only [q, liftDual]; split; omega; exact intListSum_nonneg fun i _ => ite_nonneg_zero (hspec'.q_nonneg i)
  have hpS_sum : ∀ g : Mask n → Int, intListSum (List.finRange (2 ^ n)) (fun S => g S * pS S) =
      g X * (w aX - dualPot res'.pv res'.pS r) +
      intListSum (List.finRange (2 ^ n)) (fun S' => g (expandMask X r S') * res'.pS S') := fun g => by
    have hsplit : intListSum (List.finRange (2 ^ n)) (fun S => g S * pS S) =
        intListSum (List.finRange (2 ^ n)) (fun S => g S * (if S == X then w aX - dualPot res'.pv res'.pS r else 0)) +
        intListSum (List.finRange (2 ^ n)) (fun S => g S *
          intListSum (List.finRange (2 ^ n)) (fun S' => if expandMask X r S' == S then res'.pS S' else 0)) := by
      rw [← intListSum_add]; exact intListSum_congr fun S _ => by simp only [pS, liftDual, Int.mul_add]
    rw [hsplit, pushforward_sum_eq (List.nodup_finRange (2 ^ n)) (expandMask X r) (fun _ _ => List.mem_finRange _)]
    congr 1; rw [intListSum_eq_single (List.nodup_finRange (2 ^ n)) (List.mem_finRange X)]
    · simp
    · intro S _ hne; simp [beq_false_of_ne hne]
  -- 4. Potential upper-bound invariant `pot_le`.
  have hpot_le : ∀ v : Fin n, dualPot pv pS v ≤ maxInWeight D w v := fun v => by
    unfold dualPot
    have h1 : intListSum (List.finRange (2 ^ n)) (fun S => if memMask S v then pS S else 0) =
        intListSum (List.finRange (2 ^ n)) (fun S => (if memMask S v then 1 else 0) * pS S) :=
      intListSum_congr fun S _ => by cases memMask S v <;> simp
    rw [h1, hpS_sum]; cases hXv : memMask X v with
    | true =>
        have hS' : intListSum (List.finRange (2 ^ n))
              (fun S' => (if memMask (expandMask X r S') v then 1 else 0) * res'.pS S') =
            intListSum (List.finRange (2 ^ n)) (fun S' => if memMask S' r then res'.pS S' else 0) :=
          intListSum_congr fun S' _ => by
            by_cases hz : res'.pS S' = 0
            · simp [hz]
            · simp only [expandMask, memMask_ofPred]; cases hSr : memMask S' r with
              | true => simp [hXv]
              | false => by_cases hvr : v = r; subst hvr; simp [hSr]; simp [hpS'_clean S' hz v hXv hvr]
        rw [hS']; have hpvv : pv v = greedyAlpha D b w v - w aX + res'.pv r := by simp [pv, liftDual, hXv]
        have := greedyAlpha_le_maxIn D b w v; simp only [↓reduceIte, Int.one_mul, hpvv]; unfold dualPot; omega
    | false =>
        have hS' : intListSum (List.finRange (2 ^ n))
              (fun S' => (if memMask (expandMask X r S') v then 1 else 0) * res'.pS S') =
            intListSum (List.finRange (2 ^ n)) (fun S' => if memMask S' v then res'.pS S' else 0) :=
          intListSum_congr fun S' _ => by
            simp only [expandMask, memMask_ofPred, hXv, Bool.or_false]
            cases memMask S' r <;> cases memMask S' v <;> simp
        rw [hS']; have hpvv : pv v = res'.pv v := by simp [pv, liftDual, hXv]
        have hle1 := hspec'.pot_le v; unfold dualPot at hle1; have := hmax_out v hXv
        simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add, hpvv]; omega
  -- 5. Dual covering `(24)` for all arcs.
  have hq_psi : ∀ i : Fin D'.m, q (ψ i) = res'.q i := fun i => by
    have ho := hψ_out i; simp only [q, liftDual, ho, Bool.false_eq_true, ↓reduceIte]
    rw [intListSum_eq_single (List.nodup_finRange D'.m) (List.mem_finRange i)]
    · simp [ψ]
    · intro j _ hne; have hneψ : contractPsi D w (greedyAlpha D b w) (w aX) X r j ≠ ψ i := fun h => hne (hψ_inj h)
      simp [beq_false_of_ne hneψ]
  have harc_cov : ∀ a : Fin D.m, w a ≤ pv (D.dst a) + intListSum (List.finRange (2 ^ n))
      (fun S => if memMask S (D.src a) && memMask S (D.dst a) then pS S else 0) + q a := fun a => by
    let hit : Mask n → Bool := fun S => memMask S (D.src a) && memMask S (D.dst a)
    let hit' : Mask n → Bool := fun S' =>
      memMask S' (contractVert X r (D.src a)) && memMask S' (contractVert X r (D.dst a))
    have h1 : intListSum (List.finRange (2 ^ n)) (fun S => if hit S then pS S else 0) =
        intListSum (List.finRange (2 ^ n)) (fun S => (if hit S then 1 else 0) * pS S) :=
      intListSum_congr fun S _ => by cases hit S <;> simp
    change w a ≤ pv (D.dst a) + intListSum (List.finRange (2 ^ n)) (fun S => if hit S then pS S else 0) + q a
    rw [h1, hpS_sum]
    have hS'_eq : intListSum (List.finRange (2 ^ n))
          (fun S' => (if hit (expandMask X r S') then 1 else 0) * res'.pS S') =
        intListSum (List.finRange (2 ^ n)) (fun S' => if hit' S' then res'.pS S' else 0) :=
      intListSum_congr fun S' _ => by
        by_cases hz : res'.pS S' = 0
        · simp [hz]
        · have hpt : ∀ u : Fin n, memMask (expandMask X r S') u = memMask S' (contractVert X r u) := fun u => by
            simp only [expandMask, memMask_ofPred, contractVert]; cases hXu : memMask X u with
            | false => cases memMask S' r <;> simp
            | true => cases hSr : memMask S' r with
              | true => simp [hSr]
              | false => by_cases hur : u = r; subst hur; simp [hSr]; simp [hpS'_clean S' hz u hXu hur, hSr]
          simp only [hit, hit', hpt]
          by_cases hc : (memMask S' (contractVert X r (D.src a)) && memMask S' (contractVert X r (D.dst a))) = true <;>
            simp [hc]
    rw [hS'_eq]
    have hsnn : 0 ≤ intListSum (List.finRange (2 ^ n)) (fun S' => if hit' S' then res'.pS S' else 0) :=
      intListSum_nonneg fun S' _ => ite_nonneg_zero (hspec'.pS_nonneg S')
    cases hd : memMask X (D.dst a) with
    | false =>
        have hout : (memMask X (D.src a) && memMask X (D.dst a)) = false := by simp [hd]
        simp only [hit, hd, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add]
        by_cases hpos : 0 < w a
        · have hrw : reducedWeight D w (greedyAlpha D b w) (w aX) X a = w a := by unfold reducedWeight; simp [hd]
          obtain ⟨i, hi⟩ := exists_contractPsi_of_kept D w (greedyAlpha D b w) (w aX) X r hout (hrw ▸ hpos)
          change ψ i = a at hi; have hcov' := hspec'.arc_cov i
          have hpva' : pv (D.dst a) = res'.pv (contractVert X r (D.dst a)) := by simp [pv, liftDual, contractVert, hd]
          have hwi : w' i = w a := by change reducedWeight D w _ _ X (ψ i) = _; rw [hi, hrw]
          rw [hwi, hD'_src i, hD'_dst i, hi] at hcov'; rw [hpva', ← hi, hq_psi i, hi]; exact hcov'
        · have := hpv_nn (D.dst a); have := hq_nn a; omega
    | true =>
        have hpva : pv (D.dst a) = greedyAlpha D b w (D.dst a) - w aX + res'.pv r := by simp [pv, liftDual, hd]
        cases hs : memMask X (D.src a) with
        | false =>
            have hout : (memMask X (D.src a) && memMask X (D.dst a)) = false := by simp [hs]
            have hrw : reducedWeight D w (greedyAlpha D b w) (w aX) X a = w a - greedyAlpha D b w (D.dst a) + w aX := by
              unfold reducedWeight; simp [hs, hd]
            simp only [hit, hs, hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add, hpva]
            by_cases hpos : 0 < w a - greedyAlpha D b w (D.dst a) + w aX
            · obtain ⟨i, hi⟩ := exists_contractPsi_of_kept D w (greedyAlpha D b w) (w aX) X r hout (hrw ▸ hpos)
              change ψ i = a at hi; have hcov' := hspec'.arc_cov i
              have hdd' : contractVert X r (D.dst a) = r := by unfold contractVert; simp [hd]
              have hwi : w' i = w a - greedyAlpha D b w (D.dst a) + w aX := by
                change reducedWeight D w _ _ X (ψ i) = _; rw [hi, hrw]
              rw [hwi, hD'_src i, hD'_dst i, hi, hdd'] at hcov'
              have hcov2 : w a - greedyAlpha D b w (D.dst a) + w aX ≤ res'.pv r +
                  intListSum (List.finRange (2 ^ n)) (fun S' => if hit' S' then res'.pS S' else 0) + q a := by
                simp only [hit', hdd']; rw [← hi, hq_psi i, hi]; exact hcov'
              omega
            · have := hspec'.pv_nonneg r; have := hq_nn a; omega
        | true =>
            have hqa : q a = max 0 (w a - greedyAlpha D b w (D.dst a)) := by simp [q, liftDual, hs, hd]
            have hcs : contractVert X r (D.src a) = r := by simp [contractVert, hs]
            have hcd : contractVert X r (D.dst a) = r := by simp [contractVert, hd]
            have hsumr : intListSum (List.finRange (2 ^ n)) (fun S' => if hit' S' then res'.pS S' else 0) =
                intListSum (List.finRange (2 ^ n)) (fun S' => if memMask S' r then res'.pS S' else 0) :=
              intListSum_congr fun S' _ => by simp only [hit', hcs, hcd]; cases memMask S' r <;> simp
            rw [hsumr]; simp only [hit, hs, hd, Bool.and_self, ↓reduceIte, Int.one_mul, hpva, hqa]
            unfold dualPot; omega
  -- 6. Zero duality gap (`intPrimalObj D w F = intDualObj D b pv pS q`).
  let qIn : Fin D.m → Int := fun a =>
    if memMask X (D.src a) && memMask X (D.dst a) then max 0 (w a - greedyAlpha D b w (D.dst a)) else 0
  have hF0X_sum : intPrimalObj D w (inducedSub D (greedyArcs D b w) (memMask X)) =
      intListSum (List.finRange n) (fun v => if memMask X v then (b v : Int) * greedyAlpha D b w v else 0) +
      intListSum (List.finRange D.m) qIn := by
    have h1 : intPrimalObj D w (inducedSub D (greedyArcs D b w) (memMask X)) = intListSum (List.finRange n) (fun v =>
        if memMask X v then intListSum (List.finRange D.m)
          (fun a => if greedyArcs D b w a && (D.dst a == v) then w a else 0) else 0) := by
      have hg := intListSum_group_by_dst D (fun a v => if memMask X v && greedyArcs D b w a then w a else 0)
      have hl : intPrimalObj D w (inducedSub D (greedyArcs D b w) (memMask X)) =
          intListSum (List.finRange D.m) (fun a => if memMask X (D.dst a) && greedyArcs D b w a then w a else 0) :=
        intListSum_congr fun a _ => by cases hFa : greedyArcs D b w a with
          | false => simp [inducedSub, hFa]
          | true => cases hd : memMask X (D.dst a) with
            | false => simp [inducedSub, hFa, hd]
            | true => simp [inducedSub, hFa, hd, no_arc_entering_of_cutIn_zero hcut0 a hFa hd]
      rw [hl, hg]; exact intListSum_congr fun v _ => by cases memMask X v with
        | false => simp [intListSum_zero]
        | true => exact intListSum_congr fun a _ => by cases greedyArcs D b w a <;> cases (D.dst a == v) <;> rfl
    have h2 : intListSum (List.finRange D.m) qIn = intListSum (List.finRange n) (fun v =>
        if memMask X v then intListSum (List.finRange D.m)
          (fun a => if D.dst a == v then max 0 (w a - greedyAlpha D b w v) else 0) else 0) := by
      have hg := intListSum_group_by_dst D (fun a v => if memMask X v then max 0 (w a - greedyAlpha D b w v) else 0)
      have hl : intListSum (List.finRange D.m) qIn = intListSum (List.finRange D.m)
          (fun a => if memMask X (D.dst a) then max 0 (w a - greedyAlpha D b w (D.dst a)) else 0) :=
        intListSum_congr fun a _ => by simp only [qIn]; cases hd : memMask X (D.dst a) with | false => simp | true =>
          cases hs : memMask X (D.src a) with | true => simp | false =>
            have hnotF : greedyArcs D b w a = false := by cases hFa : greedyArcs D b w a with | false => rfl | true =>
              have := no_arc_entering_of_cutIn_zero hcut0 a hFa hd; rw [hs] at this; cases this
            have := greedyAlpha_ge_unpicked hb hnotF; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
      rw [hl, hg]; exact intListSum_congr fun v _ => by
        cases memMask X v with | false => simp [intListSum_zero] | true => simp
    rw [h1, h2, ← intListSum_add]; exact intListSum_congr fun v _ => by
      cases memMask X v with | false => simp | true => simp only [↓reduceIte]; exact greedy_vertex_sum_eq hb w v
  have hprimal_step : intPrimalObj D w F =
      intPrimalObj D' w' res'.F + intPrimalObj D w (inducedSub D (greedyArcs D b w) (memMask X)) - w aX := by
    let wIn : Fin D.m → Int := fun a => if memMask X (D.src a) && memMask X (D.dst a) then if F a then w a else 0 else 0
    let wOut : Fin D.m → Int :=
      fun a => if !(memMask X (D.src a) && memMask X (D.dst a)) then if F a then w a else 0 else 0
    have hsplit : intPrimalObj D w F = intListSum (List.finRange D.m) wIn + intListSum (List.finRange D.m) wOut := by
      unfold intPrimalObj; rw [← intListSum_add]
      exact intListSum_congr fun a _ => by
        simp only [wIn, wOut]; cases (memMask X (D.src a) && memMask X (D.dst a)) <;> simp
    have hin_eq : intListSum (List.finRange D.m) wIn =
        intPrimalObj D w (inducedSub D (greedyArcs D b w) (memMask X)) - w dropped := by
      unfold intPrimalObj
      rw [intListSum_split_mem (List.nodup_finRange D.m)
        (fun a => if inducedSub D (greedyArcs D b w) (memMask X) a then w a else 0) (List.mem_finRange dropped)]
      have hd_sub : inducedSub D (greedyArcs D b w) (memMask X) dropped = true := by
        simp [inducedSub, hdropped_in.1, hdropped_in.2.1, hdropped_in.2.2]
      simp only [hd_sub, ↓reduceIte]
      have hrest : intListSum (List.finRange D.m) wIn = intListSum (List.finRange D.m) (fun a =>
          if a = dropped then 0 else if inducedSub D (greedyArcs D b w) (memMask X) a then w a else 0) :=
        intListSum_congr fun a _ => by
          simp only [wIn]; cases hs : memMask X (D.src a) <;> cases hd : memMask X (D.dst a)
          · by_cases ha : a = dropped <;> simp [ha, inducedSub, hs, hd]
          · by_cases ha : a = dropped <;> simp [ha, inducedSub, hs, hd]
          · by_cases ha : a = dropped <;> simp [ha, inducedSub, hs, hd]
          · rw [hF_inX a hs hd]; by_cases ha : a = dropped <;> simp [ha, bne_iff_ne, inducedSub, hs, hd]
      omega
    have hout_eq : intListSum (List.finRange D.m) wOut =
        intListSum (List.finRange D'.m) (fun i => if res'.F i then w (ψ i) else 0) := by
      symm; exact intListSum_reindex_inj (List.nodup_finRange D'.m) (List.nodup_finRange D.m)
        ψ _ _ (fun _ _ => List.mem_finRange _) (fun _ _ _ _ h => hψ_inj h)
        (fun i _ => by simp only [wOut]; rw [hψ_out i, hF_psi i]; simp)
        (fun a _ hnot => by
          simp only [wOut]; cases ho : (memMask X (D.src a) && memMask X (D.dst a)) with
          | true => simp | false => simp [hF_out0 a ho hnot])
    have hdiff_out : intListSum (List.finRange D'.m) (fun i => if res'.F i then w (ψ i) else 0) =
        intPrimalObj D' w' res'.F + w dropped - w aX := by
      cases hfe : findEnteringSupernode D' res'.F r with
      | none =>
          have hdrop_eq : dropped = aX := by simp [dropped, hfe]
          rw [hdrop_eq]
          have hsame : intListSum (List.finRange D'.m) (fun i => if res'.F i then w (ψ i) else 0) =
              intPrimalObj D' w' res'.F := intListSum_congr fun i _ => by cases hFi : res'.F i with
            | false => rfl
            | true =>
                have hnd : D'.dst i ≠ r := fun h => by
                  have := List.find?_eq_none.mp hfe i (List.mem_finRange i); simp [hFi, h] at this
                have hnotX : memMask X (D.dst (ψ i)) = false := by cases hx : memMask X (D.dst (ψ i)) with
                  | false => rfl | true => exact False.elim (hnd ((hdst_r i).mpr hx))
                change w (ψ i) = reducedWeight D w _ _ X (ψ i); unfold reducedWeight; simp [hnotX]
          rw [hsame]; omega
      | some i0 =>
          have hi0 := List.find?_some hfe; simp only [Bool.and_eq_true, beq_iff_eq] at hi0
          have hdst0X := (hdst_r i0).mp hi0.2
          obtain ⟨amin, hga, _, _, hwm⟩ := greedyAlphaArc?_spec hb w (D.dst (ψ i0)) (hsat _ hdst0X)
          have hdrop_w : w dropped = greedyAlpha D b w (D.dst (ψ i0)) := by simp [dropped, hfe, hga, hwm]
          have hsrc0X : memMask X (D.src (ψ i0)) = false := by
            have ho := hψ_out i0; cases hx : memMask X (D.src (ψ i0)) with
            | false => rfl | true => simp [hx, hdst0X] at ho
          have hwi0 : w' i0 = w (ψ i0) - greedyAlpha D b w (D.dst (ψ i0)) + w aX := by
            change reducedWeight D w _ _ X (ψ i0) = _; unfold reducedWeight; simp [hsrc0X, hdst0X]
          unfold intPrimalObj
          rw [intListSum_split_mem (List.nodup_finRange D'.m)
                (fun i => if res'.F i then w (ψ i) else 0) (List.mem_finRange i0),
              intListSum_split_mem (List.nodup_finRange D'.m)
                (fun i => if res'.F i then w' i else 0) (List.mem_finRange i0)]
          have hrest : intListSum (List.finRange D'.m)
                (fun i => if i = i0 then 0 else if res'.F i then w (ψ i) else 0) =
              intListSum (List.finRange D'.m) (fun i => if i = i0 then 0 else if res'.F i then w' i else 0) :=
            intListSum_congr fun i _ => by
              by_cases hii : i = i0; simp [hii]; simp only [hii, ↓reduceIte]
              cases hFi : res'.F i with | false => rfl | true =>
                have hnd : D'.dst i ≠ r := fun h => hii (hunique_enter i i0 hFi h hi0.1 hi0.2)
                have hnotX : memMask X (D.dst (ψ i)) = false := by cases hx : memMask X (D.dst (ψ i)) with
                  | false => rfl | true => exact False.elim (hnd ((hdst_r i).mpr hx))
                change w (ψ i) = reducedWeight D w _ _ X (ψ i); unfold reducedWeight; simp [hnotX]
          simp only [hi0.1, ↓reduceIte, hrest]; omega
    omega
  have hdual_step : intDualObj D b pv pS q = intDualObj D' b' res'.pv res'.pS res'.q +
      intPrimalObj D w (inducedSub D (greedyArcs D b w) (memMask X)) - w aX := by
    unfold intDualObj
    have hv_diff : intListSum (List.finRange n) (fun v => (b v : Int) * pv v) -
        intListSum (List.finRange n) (fun v => (b' v : Int) * res'.pv v) =
        intListSum (List.finRange n) (fun v => if memMask X v then (b v : Int) * greedyAlpha D b w v else 0) -
        (capSum b (memMask X) : Int) * w aX + ((capSum b (memMask X) : Int) - 1) * res'.pv r := by
      let dV : Fin n → Int := fun v => if memMask X v then (b v : Int) * (greedyAlpha D b w v - w aX + res'.pv r) else 0
      have h1 : intListSum (List.finRange n) (fun v => (b v : Int) * pv v) -
          intListSum (List.finRange n) (fun v => (b' v : Int) * res'.pv v) =
          intListSum (List.finRange n) dV - res'.pv r := by
        rw [← intListSum_sub]
        have hsr1 := intListSum_split_mem (List.nodup_finRange n)
          (fun v => (b v : Int) * pv v - (b' v : Int) * res'.pv v) (List.mem_finRange r)
        have hsr2 := intListSum_split_mem (List.nodup_finRange n) dV (List.mem_finRange r)
        have hr_eq : (b r : Int) * pv r - (b' r : Int) * res'.pv r = dV r - res'.pv r := by
          simp [dV, pv, liftDual, b', contractCap, hr_mem]
        have hrest : intListSum (List.finRange n)
              (fun v => if v = r then 0 else (b v : Int) * pv v - (b' v : Int) * res'.pv v) =
            intListSum (List.finRange n) (fun v => if v = r then 0 else dV v) :=
          intListSum_congr fun v _ => by
            by_cases hvr : v = r; simp [hvr]
            cases hXv : memMask X v with
            | false => simp [dV, hvr, pv, liftDual, b', contractCap, hXv]
            | true => simp [dV, hvr, pv, liftDual, b', contractCap, hXv, hpv'_iso v hXv hvr]
        omega
      have h2 : intListSum (List.finRange n) dV =
          intListSum (List.finRange n) (fun v => if memMask X v then (b v : Int) * greedyAlpha D b w v else 0) -
          (capSum b (memMask X) : Int) * w aX + (capSum b (memMask X) : Int) * res'.pv r := by
        have hcap_mul : ∀ c : Int, (capSum b (memMask X) : Int) * c =
            intListSum (List.finRange n) (fun v => if memMask X v then (b v : Int) * c else 0) := fun c => by
          unfold capSum; rw [intListSum_natCast, intListSum_mul_right]
          exact intListSum_congr fun v _ => by cases memMask X v <;> simp
        rw [hcap_mul (w aX), hcap_mul (res'.pv r), ← intListSum_sub, ← intListSum_add]
        exact intListSum_congr fun v _ => by
          cases hXv : memMask X v with | false => simp [dV, hXv] | true => simp [dV, hXv, Int.mul_add, Int.mul_sub]
      rw [h1, h2, Int.sub_mul, Int.one_mul]; omega
    let cS : Mask n → Int := fun S => if nonemptyMask S then ((capSum b (memMask S) : Int) - 1) * pS S else 0
    let cS' : Mask n → Int := fun S' => if nonemptyMask S' then ((capSum b' (memMask S') : Int) - 1) * res'.pS S' else 0
    let cR : Mask n → Int := fun S' => if memMask S' r then res'.pS S' else 0
    have hS_diff : intListSum (List.finRange (2 ^ n)) cS - intListSum (List.finRange (2 ^ n)) cS' =
        ((capSum b (memMask X) : Int) - 1) * (w aX - res'.pv r) := by
      have hrew : intListSum (List.finRange (2 ^ n)) cS = intListSum (List.finRange (2 ^ n))
          (fun S => (if nonemptyMask S then ((capSum b (memMask S) : Int) - 1) else 0) * pS S) :=
        intListSum_congr fun S _ => by simp only [cS]; cases nonemptyMask S <;> simp
      rw [hrew, hpS_sum]; simp only [hneX, ↓reduceIte]
      have hS'_split : intListSum (List.finRange (2 ^ n)) (fun S' =>
            (if nonemptyMask (expandMask X r S') then ((capSum b (memMask (expandMask X r S')) : Int) - 1) else 0) *
              res'.pS S') =
          intListSum (List.finRange (2 ^ n)) cS' +
          ((capSum b (memMask X) : Int) - 1) * intListSum (List.finRange (2 ^ n)) cR := by
        rw [intListSum_mul_left, ← intListSum_add]; exact intListSum_congr fun S' _ => by
          by_cases hz : res'.pS S' = 0; simp [cS', cR, hz]
          cases hne' : nonemptyMask S' with
          | false =>
              have hS0 : S' = emptyMask n := (eq_emptyMask_iff S').mpr fun v => by
                cases hv : memMask S' v with
                | false => rfl | true => have h1 := (nonemptyMask_iff S').mpr ⟨v, hv⟩; rw [hne'] at h1; cases h1
              exact False.elim (hz (hS0 ▸ hspec'.pS_empty))
          | true =>
              have hne_exp : nonemptyMask (expandMask X r S') = true := by
                obtain ⟨v, hv⟩ := (nonemptyMask_iff S').mp hne'
                exact (nonemptyMask_iff _).mpr ⟨v, by simp [expandMask, memMask_ofPred, hv]⟩
              simp only [cS', cR, hne', hne_exp, ↓reduceIte]
              rw [capSum_expandMask_clean b hr_mem (hpS'_clean S' hz)]
              cases memMask S' r <;> simp [Int.add_mul, b']
      rw [hS'_split]; unfold dualPot
      have h1 : w aX - (res'.pv r + intListSum (List.finRange (2 ^ n)) cR) =
          (w aX - res'.pv r) - intListSum (List.finRange (2 ^ n)) cR := by omega
      change ((capSum b (memMask X) : Int) - 1) * (w aX - (res'.pv r + intListSum (List.finRange (2 ^ n)) cR)) +
        (intListSum (List.finRange (2 ^ n)) cS' +
          ((capSum b (memMask X) : Int) - 1) * intListSum (List.finRange (2 ^ n)) cR) -
        intListSum (List.finRange (2 ^ n)) cS' = _
      rw [h1, Int.mul_sub]; omega
    have hq_diff : intListSum (List.finRange D.m) q - intListSum (List.finRange D'.m) res'.q =
        intListSum (List.finRange D.m) qIn := by
      have hq_split : intListSum (List.finRange D.m) q = intListSum (List.finRange D.m) qIn +
          intListSum (List.finRange D.m) (fun a => (if !(memMask X (D.src a) && memMask X (D.dst a)) then 1 else 0) *
            intListSum (List.finRange D'.m) (fun i => if ψ i == a then res'.q i else 0)) := by
        rw [← intListSum_add]; exact intListSum_congr fun a _ => by
          simp only [q, qIn, liftDual]; cases (memMask X (D.src a) && memMask X (D.dst a)) <;> simp [D', ψ]
      rw [hq_split, pushforward_sum_eq (List.nodup_finRange D.m) ψ (fun _ _ => List.mem_finRange _)]
      have hq_out : intListSum (List.finRange D'.m)
            (fun i => (if !(memMask X (D.src (ψ i)) && memMask X (D.dst (ψ i))) then 1 else 0) * res'.q i) =
          intListSum (List.finRange D'.m) res'.q := intListSum_congr fun i _ => by simp [hψ_out i]
      rw [hq_out]; omega
    have hmul_cancel : ((capSum b (memMask X) : Int) - 1) * (w aX - res'.pv r) =
        (capSum b (memMask X) : Int) * w aX - w aX - ((capSum b (memMask X) : Int) - 1) * res'.pv r := by
      rw [Int.mul_sub, Int.sub_mul, Int.one_mul]
    change (intListSum (List.finRange n) (fun v => (b v : Int) * pv v) + intListSum (List.finRange (2 ^ n)) cS +
        intListSum (List.finRange D.m) q) =
      (intListSum (List.finRange n) (fun v => (b' v : Int) * res'.pv v) + intListSum (List.finRange (2 ^ n)) cS' +
        intListSum (List.finRange D'.m) res'.q) +
      intPrimalObj D w (inducedSub D (greedyArcs D b w) (memMask X)) - w aX
    omega
  exact ⟨⟨hF_in, hF_sp⟩, hpv_nn, hpS_nn, hpS_emp, hq_nn, harc_cov,
    by change intPrimalObj D w F = intDualObj D b pv pS q; rw [hprimal_step, hdual_step, hspec'.zero_gap], hpot_le⟩

/-- Core inductive theorem certifying `AlgBBSpec` for `algBB D b w` under `PosCap n b`. -/
theorem algBB_correct {n : Nat} (D : Digraph n) {b : Fin n → Nat} (hb : PosCap n b)
    (w : Fin D.m → Int) : AlgBBSpec D b w (algBB D b w) := by
  suffices hmain : ∀ m (D : Digraph n) (_hm : D.m = m) (b : Fin n → Nat) (_hb : PosCap n b)
      (w : Fin D.m → Int), AlgBBSpec D b w (algBB D b w) from hmain D.m D rfl b hb w
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
      intro D hm b hb w; rw [algBB.eq_def]; dsimp only
      cases hfind : findTightStrongComponent D b (greedyArcs D b w) with
      | none => exact base_algBBSpec D hb w (findTightStrongComponent_none hfind)
      | some X =>
          dsimp only
          obtain ⟨hsc, htight, hcirc⟩ := findTightStrongComponent_some hb (greedyArcs_inIndep D b w) hfind
          obtain ⟨r, hr_find, hr_mem⟩ := firstVertInMask_spec ((nonemptyMask_iff X).mpr hsc.1)
          have hcap_pos : 1 ≤ inducedCount D (greedyArcs D b w) (memMask X) := by
            rw [htight]; exact capSum_pos_of_nonempty hb hr_mem
          obtain ⟨aX, haX_find, haX_F0, haX_src, haX_dst, haX_min⟩ := findMinCompArc_spec w hcap_pos
          rw [hr_find, haX_find]; dsimp only
          have hlt := contractDigraph_m_lt D w (greedyAlpha D b w) (w aX) X r haX_src haX_dst
          simp only [hlt, ↓reduceDIte]
          have hb' : PosCap n (contractCap b X) := fun v => by
            unfold contractCap; cases memMask X v with | false => exact hb v | true => exact Nat.le_refl 1
          exact algBB_ind_step D hb w hsc htight hcirc hr_mem haX_F0 haX_src haX_dst haX_min _
            (ih _ (hm ▸ hlt) _ rfl _ hb' _)

/-! ## Section 4: Theorem 7 (Total Dual Integrality and Polytope Characterization) -/

private theorem intPrimalObj_cast_rat {n : Nat} (D : Digraph n) (w : Fin D.m → Int) (F : Fin D.m → Bool) :
    ((intPrimalObj D w F : Int) : Rat) = primalObj D (fun a => (w a : Rat)) (charVec F) := by
  unfold intPrimalObj primalObj; rw [ratListSum_intCast]
  exact ratListSum_congr fun a _ => by cases hFa : F a <;> simp [charVec, hFa, Rat.mul_one, Rat.mul_zero]
private theorem intDualObj_cast_rat {n : Nat} (D : Digraph n) (b : Fin n → Nat)
    (pv : Fin n → Int) (pS : Mask n → Int) (q : Fin D.m → Int) :
    ((intDualObj D b pv pS q : Int) : Rat) =
      dualObj D b (fun v => (pv v : Rat)) (fun S => (pS S : Rat)) (fun a => (q a : Rat)) := by
  unfold intDualObj dualObj
  rw [Rat.intCast_add, Rat.intCast_add, ratListSum_intCast, ratListSum_intCast, ratListSum_intCast]
  congr 1; congr 1
  · exact ratListSum_congr fun v _ => by rw [Rat.intCast_mul, Rat.intCast_natCast]
  · exact ratListSum_congr fun S _ => by
      cases nonemptyMask S with | false => rfl | true => simp [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_natCast]
/-- **Theorem 7 (Total Dual Integrality of `(20)-(22)`):** For every digraph `D`, positive `b`,
and integer weight vector `w : Fin D.m -> Int`, `algBB` produces a `b`-branching `F` and integral
dual `(pv, pS, q)` achieving zero duality gap, hence simultaneously optimal over all rational
solutions of `(19)-(22)` and `(23)-(26)`. -/
theorem theorem7_tdi {n : Nat} (D : Digraph n) {b : Fin n → Nat} (hb : PosCap n b) (w : Fin D.m → Int) :
    let res := algBB D b w
    let wr : Fin D.m → Rat := fun a => (w a : Rat)
    let pvr : Fin n → Rat := fun v => (res.pv v : Rat)
    let pSr : Mask n → Rat := fun S => (res.pS S : Rat)
    let qr : Fin D.m → Rat := fun a => (res.q a : Rat)
    IsBBranching D b res.F ∧ PrimalFeasible D b (charVec res.F) ∧ DualFeasible D wr pvr pSr qr ∧
    primalObj D wr (charVec res.F) = dualObj D b pvr pSr qr ∧
    (∀ x, PrimalFeasible D b x → primalObj D wr x ≤ primalObj D wr (charVec res.F)) ∧
    (∀ pv' pS' q', DualFeasible D wr pv' pS' q' → dualObj D b pvr pSr qr ≤ dualObj D b pv' pS' q') := by
  have hs := algBB_correct D hb w
  have hp : PrimalFeasible D b (charVec (algBB D b w).F) := bBranching_to_primalFeasible hs.is_bb
  have hd : DualFeasible D (fun a => (w a : Rat)) (fun v => ((algBB D b w).pv v : Rat))
      (fun S => ((algBB D b w).pS S : Rat)) (fun a => ((algBB D b w).q a : Rat)) := by
    refine ⟨fun v => Rat.intCast_le_intCast.mpr (hs.pv_nonneg v),
      fun S => Rat.intCast_le_intCast.mpr (hs.pS_nonneg S), by rw [hs.pS_empty]; rfl,
      fun a => Rat.intCast_le_intCast.mpr (hs.q_nonneg a), fun a => ?_⟩
    have hcov := Rat.intCast_le_intCast.mpr (hs.arc_cov a)
    rw [Rat.intCast_add, Rat.intCast_add, ratListSum_intCast] at hcov
    have hsum : ratListSum (List.finRange (2 ^ n))
        (fun S => ((if memMask S (D.src a) && memMask S (D.dst a) then (algBB D b w).pS S else 0 : Int) : Rat)) =
        ratListSum (List.finRange (2 ^ n))
        (fun S => if memMask S (D.src a) && memMask S (D.dst a) then ((algBB D b w).pS S : Rat) else 0) :=
      ratListSum_congr fun S _ => by cases (memMask S (D.src a) && memMask S (D.dst a)) <;> rfl
    rwa [hsum] at hcov
  have hgap : primalObj D (fun a => (w a : Rat)) (charVec (algBB D b w).F) =
      dualObj D b (fun v => ((algBB D b w).pv v : Rat)) (fun S => ((algBB D b w).pS S : Rat))
        (fun a => ((algBB D b w).q a : Rat)) := by rw [← intPrimalObj_cast_rat, ← intDualObj_cast_rat, hs.zero_gap]
  obtain ⟨hoptP, hoptD⟩ := optimality_of_zero_gap hp hd hgap
  exact ⟨hs.is_bb, hp, hd, hgap, hoptP, hoptD⟩
/-- Product of all denominators of a rational vector on `Fin m` (always strictly positive). -/
def commonDenom {m : Nat} (w : Fin m → Rat) : Nat := (List.finRange m).foldr (fun a acc => (w a).den * acc) 1
private theorem commonDenom_pos_aux {α : Type} (l : List α) (f : α → Rat) :
    0 < l.foldr (fun a acc => (f a).den * acc) 1 := by
  induction l with | nil => simp | cons a l ih => simp only [List.foldr_cons]; exact Nat.mul_pos (f a).den_pos ih
private theorem dvd_commonDenom_aux {α : Type} {l : List α} (f : α → Rat) {a : α} (ha : a ∈ l) :
    (f a).den ∣ l.foldr (fun x acc => (f x).den * acc) 1 := by
  induction l with | nil => cases ha | cons x l ih =>
    simp only [List.foldr_cons]; rcases List.mem_cons.mp ha with rfl | hl
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih hl) _
/-- `commonDenom w` is strictly positive for every rational vector `w`. -/
theorem commonDenom_pos {m : Nat} (w : Fin m → Rat) : 0 < commonDenom w :=
  commonDenom_pos_aux (List.finRange m) w

/-- Clearing denominators: `commonDenom w * w a` is an integer cast to `Rat`. -/
theorem mul_commonDenom_eq_int {m : Nat} (w : Fin m → Rat) (a : Fin m) :
    ((commonDenom w : Nat) : Rat) * w a =
      (((w a).num * ((commonDenom w / (w a).den : Nat) : Int) : Int) : Rat) := by
  have hdvd : (w a).den ∣ commonDenom w := dvd_commonDenom_aux w (List.mem_finRange a)
  have hq : commonDenom w = (w a).den * (commonDenom w / (w a).den) := (Nat.mul_div_cancel' hdvd).symm
  have hden_ne : (((w a).den : Int) : Rat) ≠ 0 := fun h => by
    rw [Rat.intCast_natCast] at h; exact (w a).den_nz (Rat.natCast_inj.mp h)
  have hrat : w a = ((w a).num : Rat) / (((w a).den : Int) : Rat) := by
    rw [← Rat.divInt_eq_div]; exact (Rat.num_divInt_den (w a)).symm
  have hden_mul : (((w a).den : Nat) : Rat) * w a = ((w a).num : Rat) := by
    calc (((w a).den : Nat) : Rat) * w a
        = (((w a).den : Int) : Rat) * (((w a).num : Rat) / (((w a).den : Int) : Rat)) := by
            rw [Rat.intCast_natCast]; exact congrArg _ hrat
      _ = ((w a).num : Rat) := by
            rw [Rat.div_def, Rat.mul_comm ((w a).num : Rat), ← Rat.mul_assoc,
              Rat.mul_inv_cancel _ hden_ne, Rat.one_mul]
  calc ((commonDenom w : Nat) : Rat) * w a
      = ((commonDenom w / (w a).den : Nat) : Rat) * ((((w a).den : Nat) : Rat) * w a) := by
          conv => lhs; rw [hq, Rat.natCast_mul]
          rw [Rat.mul_comm (((w a).den : Nat) : Rat), Rat.mul_assoc]
    _ = (((w a).num * ((commonDenom w / (w a).den : Nat) : Int) : Int) : Rat) := by
          rw [hden_mul, Rat.mul_comm, Rat.intCast_mul, Rat.intCast_natCast]

/-- **Theorem 7 (Rational Maximization over `P_b`):** For EVERY rational objective `w : Fin D.m -> Rat`,
the maximum over `P_b` (`PrimalFeasible D b`) is attained at a `b`-branching characteristic vector. -/
theorem theorem7_rat_max_attained_at_bBranching {n : Nat} (D : Digraph n)
    {b : Fin n → Nat} (hb : PosCap n b) (w : Fin D.m → Rat) :
    ∃ F : Fin D.m → Bool, IsBBranching D b F ∧
      ∀ x : Fin D.m → Rat, PrimalFeasible D b x → primalObj D w x ≤ primalObj D w (charVec F) := by
  let M : Nat := commonDenom w
  have hMpos : 0 < M := commonDenom_pos_aux (List.finRange D.m) w
  let wInt : Fin D.m → Int := fun a => (w a).num * ((M / (w a).den : Nat) : Int)
  obtain ⟨hBB, _, _, _, hopt, _⟩ := theorem7_tdi D hb wInt
  refine ⟨(algBB D b wInt).F, hBB, fun x hx => ?_⟩
  have hscale : ∀ y : Fin D.m → Rat,
      ((M : Nat) : Rat) * primalObj D w y = primalObj D (fun a => (wInt a : Rat)) y := fun y => by
    unfold primalObj; rw [ratListSum_mul_left]
    exact ratListSum_congr fun a _ => by rw [← Rat.mul_assoc, mul_commonDenom_eq_int w a]
  have hle_scaled : ((M : Nat) : Rat) * primalObj D w x ≤
      ((M : Nat) : Rat) * primalObj D w (charVec (algBB D b wInt).F) := by
    rw [hscale x, hscale (charVec (algBB D b wInt).F)]; exact hopt x hx
  have hM_rat_pos : (0 : Rat) < ((M : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hMpos
  have hinv_pos : (0 : Rat) ≤ ((M : Nat) : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hM_rat_pos)
  have hM_ne : ((M : Nat) : Rat) ≠ 0 := Rat.ne_of_gt hM_rat_pos
  have hmul := Rat.mul_le_mul_of_nonneg_left hle_scaled hinv_pos
  simpa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hM_ne, Rat.one_mul] using hmul

/-- **Theorem 7 (Integer Points of `P_b`):** An integer vector `z : Fin D.m -> Int` satisfies
`(20)-(22)` iff it is the characteristic vector of a `b`-branching. -/
theorem theorem7_integer_points_iff {n : Nat} (D : Digraph n) (b : Fin n → Nat)
    (z : Fin D.m → Int) :
    PrimalFeasible D b (fun a => (z a : Rat)) ↔
      ∃ F : Fin D.m → Bool, IsBBranching D b F ∧ ∀ a : Fin D.m, (z a : Rat) = charVec F a := by
  constructor
  · intro hp
    let F : Fin D.m → Bool := fun a => decide (z a = 1)
    have h01 : ∀ a : Fin D.m, z a = 0 ∨ z a = 1 := fun a => by
      have h0 : (0 : Int) ≤ z a := Rat.intCast_le_intCast.mp (hp.x_nonneg a)
      have h1 : z a ≤ (1 : Int) := Rat.intCast_le_intCast.mp (hp.x_le_one a)
      omega
    have hchar : ∀ a : Fin D.m, (z a : Rat) = charVec F a := fun a => by
      rcases h01 a with h | h <;> simp [F, charVec, h]
    refine ⟨F, ⟨fun v => ?_, fun X ⟨v0, hv0⟩ => ?_⟩, hchar⟩
    · have hb_r := hp.in_bound v
      have heq : ratListSum (List.finRange D.m) (fun a => if D.dst a == v then (z a : Rat) else 0) =
          ((dIn D F v : Nat) : Rat) := by
        rw [dIn, ratListSum_natCast_local]
        exact ratListSum_congr fun a _ => by
          rw [hchar a]; cases hFa : F a <;> cases (D.dst a == v) <;> simp [charVec, hFa]
      rw [heq] at hb_r; exact Rat.natCast_le_natCast.mp hb_r
    · let S := ofPred X
      have hneS : nonemptyMask S = true := (nonemptyMask_iff S).mpr ⟨v0, by simp [S, hv0]⟩
      have hsp_r := hp.sp_bound S hneS
      have hmem : memMask S = X := funext fun w => memMask_ofPred X w
      have heq : ratListSum (List.finRange D.m)
            (fun a => if memMask S (D.src a) && memMask S (D.dst a) then (z a : Rat) else 0) =
          ((inducedCount D F X : Nat) : Rat) := by
        rw [hmem, inducedCount, ratListSum_natCast_local]
        exact ratListSum_congr fun a _ => by
          rw [hchar a]; cases hFa : F a <;> cases X (D.src a) <;> cases X (D.dst a) <;> simp [charVec, hFa]
      rw [heq, hmem] at hsp_r
      have h1 := Rat.add_le_add_right (c := (1 : Rat)).mpr hsp_r
      have h2 : ((inducedCount D F X + 1 : Nat) : Rat) ≤ ((capSum b X : Nat) : Rat) := by
        rw [Rat.natCast_add]; simpa [Rat.sub_add_cancel] using h1
      exact Rat.natCast_le_natCast.mp h2
  · rintro ⟨F, hBB, hchar⟩
    have hfun : (fun a => (z a : Rat)) = charVec F := funext hchar
    rw [hfun]; exact bBranching_to_primalFeasible hBB

/-- **Theorem 7 (Exposed Vertices of `P_b`):** Any rational point `x in P_b` uniquely maximizing
some rational linear objective `w` is a `b`-branching characteristic vector `charVec F`. -/
theorem theorem7_exposed_vertex_is_bBranching {n : Nat} (D : Digraph n)
    {b : Fin n → Nat} (hb : PosCap n b) {x : Fin D.m → Rat} (hx : PrimalFeasible D b x)
    (w : Fin D.m → Rat)
    (huniq : ∀ y : Fin D.m → Rat, PrimalFeasible D b y → y ≠ x → primalObj D w y < primalObj D w x) :
    ∃ F : Fin D.m → Bool, IsBBranching D b F ∧ x = charVec F := by
  obtain ⟨F, hBB, hmax⟩ := theorem7_rat_max_attained_at_bBranching D hb w
  by_cases heq : charVec F = x
  · exact ⟨F, hBB, heq.symm⟩
  · exfalso; exact Rat.not_le.mpr (huniq (charVec F) (bBranching_to_primalFeasible hBB) heq) (hmax x hx)

end PNP.KakimuraKT18
