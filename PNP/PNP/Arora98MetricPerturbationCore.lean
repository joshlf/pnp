/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arora (1998) Euclidean TSP PTAS — Metric, Shortcutting, Eulerian Circuits, & Grid Perturbation

Formalizes the foundational planar Euclidean geometry, tour shortcutting, Hierholzer Eulerian
circuit extraction, bounding-box diameter lower bound (`OPT ≥ 2 · diam`), and grid-rounding
perturbation lemma of Sanjeev Arora, *"Polynomial time approximation schemes for Euclidean
traveling salesman and other geometric problems"*, *Journal of the ACM* **45**(5):753–782
(September 1998), `doi:10.1145/290179.290180`.

## Contents

1. **Planar Euclidean Metric (`Pt`, `euclidDist`, `l1Dist`, `linfDist`):**
   Symmetry, nonnegativity, definiteness, Cauchy–Schwarz triangle inequality, exact
   `L_∞ ≤ L_2 ≤ L_1 ≤ √2 · L_2` norm equivalences, translation and nonnegative scaling invariance,
   and unit separation (`≥ 1`) of distinct integer grid points.
2. **Polygonal Walks, Shortcutting, & Hierholzer Eulerian Circuit Theorem:**
   Open and closed polygonal walk lengths (`pathLen`, `closedWalkLen`, `closedWalkL1Len`),
   sublist monotonicity, cyclic rotation invariance, shortcutting of any closed walk visiting
   `P : Fin n → Pt` to a permutation tour `σ : Equiv.Perm (Fin n)` of length `≤ closedWalkLen w`
   (`exists_tour_of_closedWalk`), and a self-contained proof of Hierholzer's theorem
   (`exists_eulerian_closedWalk`, `eulerian_shortcut_le`) turning any connected even-degree
   multigraph into a closed walk and simple tour of no greater length.
3. **Optimal Tour Length, Diameter Lower Bound, & Perturbation Lemma:**
   Exact minimum tour length `optTourLen P`, bounding box and diameter `diam P`, proof of
   `2 * diam P ≤ optTourLen P` (`opt_ge_two_diam`), tour stability under point perturbations
   (`optTourLen_perturb_bound`), and Arora's Perturbation Lemma (`arora98_perturbation_lemma`):
   rescaling and snapping `n` points onto a `{0, ..., L - 1}²` integer grid with power-of-two
   side `L = 2^k = O(n / ε)` moves each point by at most `ε · OPT / (4 n)` and changes `OPT`
   by at most `(ε / 2) · OPT`.
-/

namespace PNP.Arora98MetricPerturbationCore

open scoped BigOperators

/-! ## Section 1: Planar Euclidean Points and Metric Equivalences -/

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Pt := ℝ × ℝ

/-- Euclidean (`L₂`) distance between two planar points. -/
noncomputable def euclidDist (p q : Pt) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Manhattan (`L₁`) distance between two planar points. -/
def l1Dist (p q : Pt) : ℝ :=
  |p.1 - q.1| + |p.2 - q.2|

/-- Chebyshev (`L_∞`) distance between two planar points. -/
def linfDist (p q : Pt) : ℝ :=
  max |p.1 - q.1| |p.2 - q.2|

/-- Euclidean distance is always nonnegative. -/
theorem euclidDist_nonneg (p q : Pt) : 0 ≤ euclidDist p q :=
  Real.sqrt_nonneg _

/-- Euclidean distance from a point to itself is zero. -/
@[simp]
theorem euclidDist_self (p : Pt) : euclidDist p p = 0 := by
  simp [euclidDist]

/-- Euclidean distance is symmetric. -/
theorem euclidDist_symm (p q : Pt) : euclidDist p q = euclidDist q p := by
  unfold euclidDist
  congr 1
  ring

/-- Euclidean distance vanishes if and only if the two points coincide. -/
theorem euclidDist_eq_zero_iff (p q : Pt) : euclidDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hsq : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 0 := by
      have h0 : 0 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by positivity
      exact (Real.sqrt_eq_zero h0).mp h
    have hx : p.1 - q.1 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have hy : p.2 - q.2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)
  · rintro rfl
    exact euclidDist_self p

/-- Triangle inequality for planar Euclidean distance, proved via 2D Cauchy–Schwarz. -/
theorem euclidDist_triangle (p q r : Pt) :
    euclidDist p r ≤ euclidDist p q + euclidDist q r := by
  unfold euclidDist
  set a := p.1 - q.1
  set b := p.2 - q.2
  set c := q.1 - r.1
  set d := q.2 - r.2
  have hpr1 : p.1 - r.1 = a + c := by simp [a, c]
  have hpr2 : p.2 - r.2 = b + d := by simp [b, d]
  rw [hpr1, hpr2]
  have hcs : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
    have hsq : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (a * d - b * c)]
    have h1 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    have h2 : 0 ≤ c ^ 2 + d ^ 2 := by positivity
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le hsq
  have hsum_nonneg : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by positivity
  rw [Real.sqrt_le_left hsum_nonneg]
  have ha : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hc : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

/-- Horizontal coordinate difference is bounded by Euclidean distance. -/
theorem abs_fst_le_euclidDist (p q : Pt) : |p.1 - q.1| ≤ euclidDist p q := by
  unfold euclidDist
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.2 - q.2)])

/-- Vertical coordinate difference is bounded by Euclidean distance. -/
theorem abs_snd_le_euclidDist (p q : Pt) : |p.2 - q.2| ≤ euclidDist p q := by
  unfold euclidDist
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.1 - q.1)])

/-- Chebyshev (`L_∞`) distance is bounded above by Euclidean distance. -/
theorem linfDist_le_euclidDist (p q : Pt) : linfDist p q ≤ euclidDist p q :=
  max_le (abs_fst_le_euclidDist p q) (abs_snd_le_euclidDist p q)

/-- Euclidean distance is bounded above by Manhattan (`L₁`) distance. -/
theorem euclidDist_le_l1Dist (p q : Pt) : euclidDist p q ≤ l1Dist p q := by
  unfold euclidDist l1Dist
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : |p.1 - q.1| ^ 2 = (p.1 - q.1) ^ 2 := sq_abs _
  have h2 : |p.2 - q.2| ^ 2 = (p.2 - q.2) ^ 2 := sq_abs _
  have h3 : 0 ≤ |p.1 - q.1| * |p.2 - q.2| := by positivity
  nlinarith

/-- Manhattan (`L₁`) distance is at most `√2` times Euclidean distance. -/
theorem l1Dist_le_sqrt_two_mul_euclidDist (p q : Pt) :
    l1Dist p q ≤ Real.sqrt 2 * euclidDist p q := by
  unfold euclidDist l1Dist
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.le_sqrt_of_sq_le
  have h1 : |p.1 - q.1| ^ 2 = (p.1 - q.1) ^ 2 := sq_abs _
  have h2 : |p.2 - q.2| ^ 2 = (p.2 - q.2) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (|p.1 - q.1| - |p.2 - q.2|)]

/-- Manhattan distance is nonnegative. -/
theorem l1Dist_nonneg (p q : Pt) : 0 ≤ l1Dist p q := by
  unfold l1Dist; positivity

/-- Manhattan distance is symmetric. -/
theorem l1Dist_symm (p q : Pt) : l1Dist p q = l1Dist q p := by
  unfold l1Dist
  rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]

/-- Scaling planar points by `c ≥ 0` scales Euclidean distance by `c`. -/
theorem euclidDist_scale (c : ℝ) (hc : 0 ≤ c) (p q : Pt) :
    euclidDist (c * p.1, c * p.2) (c * q.1, c * q.2) = c * euclidDist p q := by
  unfold euclidDist
  have h : (c * p.1 - c * q.1) ^ 2 + (c * p.2 - c * q.2) ^ 2 =
      c ^ 2 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Translating planar points by a fixed vector preserves Euclidean distance. -/
theorem euclidDist_translate (t p q : Pt) :
    euclidDist (p.1 + t.1, p.2 + t.2) (q.1 + t.1, q.2 + t.2) = euclidDist p q := by
  unfold euclidDist
  congr 1
  ring

/-- Any two distinct integer lattice points in `ℤ²` are at Euclidean distance at least `1`. -/
theorem euclidDist_int_ge_one (x₁ y₁ x₂ y₂ : ℤ)
    (hne : ((x₁ : ℝ), (y₁ : ℝ)) ≠ ((x₂ : ℝ), (y₂ : ℝ))) :
    1 ≤ euclidDist ((x₁ : ℝ), (y₁ : ℝ)) ((x₂ : ℝ), (y₂ : ℝ)) := by
  have hne_int : x₁ ≠ x₂ ∨ y₁ ≠ y₂ := by
    by_contra h
    push Not at h
    apply hne
    rw [h.1, h.2]
  rcases hne_int with hx | hy
  · have h1 : (1 : ℝ) ≤ |(x₁ : ℝ) - (x₂ : ℝ)| := by
      have : (1 : ℤ) ≤ |x₁ - x₂| := Int.one_le_abs (sub_ne_zero.mpr hx)
      exact_mod_cast this
    exact le_trans h1 (abs_fst_le_euclidDist ((x₁ : ℝ), (y₁ : ℝ)) ((x₂ : ℝ), (y₂ : ℝ)))
  · have h1 : (1 : ℝ) ≤ |(y₁ : ℝ) - (y₂ : ℝ)| := by
      have : (1 : ℤ) ≤ |y₁ - y₂| := Int.one_le_abs (sub_ne_zero.mpr hy)
      exact_mod_cast this
    exact le_trans h1 (abs_snd_le_euclidDist ((x₁ : ℝ), (y₁ : ℝ)) ((x₂ : ℝ), (y₂ : ℝ)))

/-! ## Section 2: Polygonal Walks, Sublist Shortcutting, and Tours -/

/-- Total Euclidean length of an open polygonal walk `[v₀, v₁, ..., v_{m-1}]`. -/
noncomputable def pathLen : List Pt → ℝ
  | [] => 0
  | [_] => 0
  | p :: q :: rest => euclidDist p q + pathLen (q :: rest)

/-- Total Manhattan (`L₁`) length of an open polygonal walk. -/
def pathL1Len : List Pt → ℝ
  | [] => 0
  | [_] => 0
  | p :: q :: rest => l1Dist p q + pathL1Len (q :: rest)

/-- Total Euclidean length of a closed polygonal walk (returning from the last point to the first). -/
noncomputable def closedWalkLen : List Pt → ℝ
  | [] => 0
  | p :: rest => pathLen (p :: rest ++ [p])

/-- Total Manhattan (`L₁`) length of a closed polygonal walk. -/
def closedWalkL1Len : List Pt → ℝ
  | [] => 0
  | p :: rest => pathL1Len (p :: rest ++ [p])

/-- Open polygonal path length is nonnegative. -/
theorem pathLen_nonneg : ∀ w : List Pt, 0 ≤ pathLen w
  | [] => le_refl 0
  | [_] => le_refl 0
  | p :: q :: rest => add_nonneg (euclidDist_nonneg p q) (pathLen_nonneg (q :: rest))

/-- Closed polygonal walk length is nonnegative. -/
theorem closedWalkLen_nonneg : ∀ w : List Pt, 0 ≤ closedWalkLen w
  | [] => le_refl 0
  | p :: rest => pathLen_nonneg (p :: rest ++ [p])

/-- Open path Euclidean length is bounded above by its `L₁` length. -/
theorem pathLen_le_pathL1Len : ∀ w : List Pt, pathLen w ≤ pathL1Len w
  | [] => le_refl 0
  | [_] => le_refl 0
  | p :: q :: rest =>
      add_le_add (euclidDist_le_l1Dist p q) (pathLen_le_pathL1Len (q :: rest))

/-- Open path `L₁` length is at most `√2` times its Euclidean length. -/
theorem pathL1Len_le_sqrt_two_mul_pathLen :
    ∀ w : List Pt, pathL1Len w ≤ Real.sqrt 2 * pathLen w
  | [] => by simp [pathL1Len, pathLen]
  | [_] => by simp [pathL1Len, pathLen]
  | p :: q :: rest => by
      simp only [pathL1Len, pathLen, mul_add]
      exact add_le_add (l1Dist_le_sqrt_two_mul_euclidDist p q)
        (pathL1Len_le_sqrt_two_mul_pathLen (q :: rest))

/-- Closed walk Euclidean length is bounded above by its `L₁` length. -/
theorem closedWalkLen_le_closedWalkL1Len :
    ∀ w : List Pt, closedWalkLen w ≤ closedWalkL1Len w
  | [] => le_refl 0
  | p :: rest => pathLen_le_pathL1Len (p :: rest ++ [p])

/-- Closed walk `L₁` length is at most `√2` times its Euclidean length. -/
theorem closedWalkL1Len_le_sqrt_two_mul_closedWalkLen :
    ∀ w : List Pt, closedWalkL1Len w ≤ Real.sqrt 2 * closedWalkLen w
  | [] => by simp [closedWalkL1Len, closedWalkLen]
  | p :: rest => pathL1Len_le_sqrt_two_mul_pathLen (p :: rest ++ [p])

/-- Concatenating two open paths that share an endpoint adds their lengths. -/
theorem pathLen_append_cons (u : List Pt) (x : Pt) (v : List Pt) :
    pathLen (u ++ x :: v) = pathLen (u ++ [x]) + pathLen (x :: v) := by
  induction u with
  | nil => simp [pathLen]
  | cons a rest ih =>
      cases rest with
      | nil => simp [pathLen]
      | cons b rest' =>
          simp only [List.cons_append, pathLen] at ih ⊢
          linarith

private theorem list_exists_concat_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ init last, l = init ++ [last] := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton xs x _ => exact ⟨xs, x, rfl⟩

/-- Reversing an open path preserves its Euclidean length. -/
theorem pathLen_reverse (w : List Pt) : pathLen w.reverse = pathLen w := by
  induction w with
  | nil => simp [pathLen]
  | cons a rest ih =>
      cases rest with
      | nil => simp [pathLen]
      | cons b rest' =>
          have h1 : (a :: b :: rest').reverse = (b :: rest').reverse ++ [a] := by simp
          rw [h1]
          have hne : (b :: rest').reverse ≠ [] := by simp
          obtain ⟨init, last, hsplit⟩ := list_exists_concat_of_ne_nil hne
          have hlast : last = b := by
            have := congrArg List.reverse hsplit
            simp at this
            exact this.1.symm
          rw [hlast] at hsplit
          have h2 : (init ++ [b]) ++ [a] = init ++ b :: [a] := by simp
          rw [hsplit, h2, pathLen_append_cons]
          rw [← hsplit, ih]
          simp [pathLen, euclidDist_symm]
          ring

/-- Any element `q` in a path starting at `p` satisfies `euclidDist p q ≤ pathLen`. -/
theorem euclidDist_le_pathLen_of_mem {p q : Pt} {rest : List Pt} (hq : q ∈ p :: rest) :
    euclidDist p q ≤ pathLen (p :: rest) := by
  induction rest generalizing p with
  | nil =>
      simp at hq
      subst hq
      simp [pathLen]
  | cons r rs ih =>
      rcases List.mem_cons.mp hq with hqp | hr
      · subst hqp
        simpa using pathLen_nonneg (q :: r :: rs)
      · have hstep := ih hr
        have htri := euclidDist_triangle p r q
        simp only [pathLen]
        linarith

/-- Direct distance between the first and last endpoints of a path is at most `pathLen`. -/
theorem euclidDist_head_last_le_pathLen (p : Pt) (rest : List Pt) :
    euclidDist p ((p :: rest).getLast (List.cons_ne_nil p rest)) ≤ pathLen (p :: rest) :=
  euclidDist_le_pathLen_of_mem (List.getLast_mem _)

/-- Distance between the endpoints of `p :: mid ++ [q]` is at most its path length. -/
theorem euclidDist_le_pathLen_append (p q : Pt) (mid : List Pt) :
    euclidDist p q ≤ pathLen (p :: mid ++ [q]) := by
  apply euclidDist_le_pathLen_of_mem
  simp

/-- Cyclic rotation preserves closed walk length. -/
theorem closedWalkLen_append_comm (u v : List Pt) :
    closedWalkLen (u ++ v) = closedWalkLen (v ++ u) := by
  cases u with
  | nil => simp
  | cons a u' =>
      cases v with
      | nil => simp
      | cons b v' =>
          simp only [List.cons_append, closedWalkLen]
          have h1 : a :: (u' ++ b :: v' ++ [a]) = (a :: u') ++ b :: (v' ++ [a]) := by simp
          have h2 : b :: (v' ++ a :: u' ++ [b]) = (b :: v') ++ a :: (u' ++ [b]) := by simp
          rw [h1, h2, pathLen_append_cons (a :: u') b (v' ++ [a]),
              pathLen_append_cons (b :: v') a (u' ++ [b])]
          have h3 : (a :: u') ++ [b] = a :: (u' ++ [b]) := rfl
          have h4 : (b :: v') ++ [a] = b :: (v' ++ [a]) := rfl
          rw [h3, h4]
          ring

/-- Dropping a prefix or suffix never increases open path length (`pathLen_sublist_le` helper). -/
theorem pathLen_le_pathLen_cons (a : Pt) (w : List Pt) : pathLen w ≤ pathLen (a :: w) := by
  cases w with
  | nil => simp [pathLen]
  | cons b rest =>
      simp only [pathLen]
      linarith [euclidDist_nonneg a b]

/-- Open path length is monotone under sublists (triangle-inequality shortcutting). -/
theorem pathLen_sublist_le {v u : List Pt} (h : List.Sublist u v) : pathLen u ≤ pathLen v := by
  have hmain : ∀ (n : ℕ) (v u : List Pt), v.length ≤ n → List.Sublist u v → pathLen u ≤ pathLen v := by
    intro n
    induction n with
    | zero =>
        intro v u hlen hsub
        have hv : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hv
        cases hsub
        exact le_refl 0
    | succ n ih =>
        intro v u hlen hsub
        match hsub with
        | .slnil => exact le_refl 0
        | .cons a h' =>
            simp only [List.length_cons] at hlen
            exact le_trans (ih _ _ (by omega) h') (pathLen_le_pathLen_cons a _)
        | @List.Sublist.cons_cons _ l₁ l₂ a h' =>
            cases l₁ with
            | nil => exact pathLen_nonneg (a :: l₂)
            | cons b rest =>
                have hsplit : ∃ pre suf, l₂ = pre ++ b :: suf ∧ List.Sublist rest suf := by
                  clear hlen ih
                  induction l₂ with
                  | nil => cases h'
                  | cons x xs ihx =>
                      cases h' with
                      | cons _ h'' =>
                          obtain ⟨pre, suf, heq, hs⟩ := ihx h''
                          exact ⟨x :: pre, suf, by simp [heq], hs⟩
                      | cons_cons _ h'' =>
                          exact ⟨[], xs, rfl, h''⟩
                obtain ⟨pre, suf, rfl, hrest⟩ := hsplit
                have heq : a :: (pre ++ b :: suf) = (a :: pre) ++ b :: suf := rfl
                rw [heq, pathLen_append_cons]
                have hdist : euclidDist a b ≤ pathLen ((a :: pre) ++ [b]) :=
                  euclidDist_le_pathLen_append a b pre
                simp only [List.length_cons, List.length_append] at hlen
                have htail : pathLen (b :: rest) ≤ pathLen (b :: suf) :=
                  ih (b :: suf) (b :: rest) (by simp; omega) (List.Sublist.cons_cons b hrest)
                simp only [pathLen]
                linarith
  exact hmain v.length v u (le_refl _) h

/-- Any nonempty sublist of a closed walk has closed walk length at most the original. -/
theorem closedWalkLen_sublist_le {u v : List Pt} (h : List.Sublist u v) :
    closedWalkLen u ≤ closedWalkLen v := by
  cases u with
  | nil => exact closedWalkLen_nonneg v
  | cons a rest =>
      have hsplit : ∃ pre suf, v = pre ++ a :: suf ∧ List.Sublist rest suf := by
        induction v with
        | nil => cases h
        | cons x xs ih =>
            cases h with
            | cons _ h' =>
                obtain ⟨pre, suf, rfl, hs⟩ := ih h'
                exact ⟨x :: pre, suf, rfl, hs⟩
            | cons_cons _ h' =>
                exact ⟨[], xs, rfl, h'⟩
      obtain ⟨pre, suf, rfl, hrest⟩ := hsplit
      rw [closedWalkLen_append_comm pre (a :: suf)]
      simp only [List.cons_append, closedWalkLen]
      apply pathLen_sublist_le
      have hsub1 : List.Sublist (a :: rest) (a :: (suf ++ pre)) :=
        List.Sublist.cons_cons a (List.Sublist.trans hrest (List.sublist_append_left suf pre))
      exact List.Sublist.append hsub1 (List.Sublist.refl [a])

/-- Any two points visited by a closed walk satisfy `2 * euclidDist p q ≤ closedWalkLen w`. -/
theorem two_mul_euclidDist_le_closedWalkLen {w : List Pt} {p q : Pt}
    (hp : p ∈ w) (hq : q ∈ w) :
    2 * euclidDist p q ≤ closedWalkLen w := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hp
  rw [closedWalkLen_append_comm pre (p :: suf)]
  have hq' : q ∈ p :: (suf ++ pre) := by
    have : q ∈ pre ++ p :: suf := hq
    simp only [List.mem_append, List.mem_cons] at this ⊢
    tauto
  rcases List.mem_cons.mp hq' with rfl | hqs
  · simp [euclidDist_self, closedWalkLen_nonneg]
  · obtain ⟨m1, m2, hm⟩ := List.append_of_mem hqs
    have hsub : List.Sublist [p, q] (p :: (suf ++ pre)) := by
      rw [hm]
      exact List.Sublist.cons_cons p
        (List.Sublist.trans (List.Sublist.cons_cons q (List.nil_sublist m2))
          (List.sublist_append_right m1 (q :: m2)))
    have hle := closedWalkLen_sublist_le hsub
    have h2 : closedWalkLen [p, q] = 2 * euclidDist p q := by
      simp [closedWalkLen, pathLen, euclidDist_symm]
      ring
    have hcons : p :: suf ++ pre = p :: (suf ++ pre) := rfl
    rw [hcons]
    linarith

/-- Inserting a duplicate of an adjacent point does not change open path length. -/
theorem pathLen_cons_dup (a : Pt) (rest : List Pt) :
    pathLen (a :: a :: rest) = pathLen (a :: rest) := by
  simp [pathLen, euclidDist_self]

/-- Nondecreasing index sequences into a list `w` have open path length at most the spanned slice. -/
theorem pathLen_map_get_le_of_sorted (w : List Pt) :
    ∀ (ks : List (Fin w.length)),
      ks.Pairwise (fun i j => i.val ≤ j.val) →
      match ks with
      | [] => True
      | k₀ :: _ =>
          pathLen (ks.map (fun i => w[i.val])) ≤
            pathLen (w.drop k₀.val) := by
  intro ks hsort
  induction ks with
  | nil => trivial
  | cons k₀ ks' ih =>
      cases ks' with
      | nil =>
          simp only [List.map_cons, List.map_nil, pathLen]
          exact pathLen_nonneg _
      | cons k₁ ks'' =>
          have h01 : k₀.val ≤ k₁.val := (List.pairwise_cons.mp hsort).1 k₁ (by simp)
          have hsort' : (k₁ :: ks'').Pairwise (fun i j => i.val ≤ j.val) :=
            (List.pairwise_cons.mp hsort).2
          have ih' := ih hsort'
          simp only [List.map_cons, pathLen] at ih' ⊢
          have hdrop : w.drop k₀.val =
              (w.drop k₀.val).take (k₁.val - k₀.val) ++ w.drop k₁.val := by
            have hsum : k₀.val + (k₁.val - k₀.val) = k₁.val := by omega
            calc
              w.drop k₀.val
                  = (w.drop k₀.val).take (k₁.val - k₀.val) ++
                      (w.drop k₀.val).drop (k₁.val - k₀.val) :=
                    (List.take_append_drop _ _).symm
              _ = (w.drop k₀.val).take (k₁.val - k₀.val) ++ w.drop k₁.val := by
                    rw [List.drop_drop, hsum]
          have hne1 : w.drop k₁.val = w[k₁.val] :: w.drop (k₁.val + 1) :=
            List.drop_eq_getElem_cons k₁.isLt
          rw [hdrop, hne1, pathLen_append_cons]
          have hdist : euclidDist w[k₀.val] w[k₁.val] ≤
              pathLen ((w.drop k₀.val).take (k₁.val - k₀.val) ++ [w[k₁.val]]) := by
            by_cases heq : k₀.val = k₁.val
            · simp [heq, euclidDist_self, pathLen]
            · have hne0 : (w.drop k₀.val).take (k₁.val - k₀.val) =
                  w[k₀.val] :: ((w.drop (k₀.val + 1)).take (k₁.val - k₀.val - 1)) := by
                cases hdiff : k₁.val - k₀.val with
                | zero => omega
                | succ d =>
                    simp only [Nat.add_sub_cancel]
                    rw [List.drop_eq_getElem_cons k₀.isLt, List.take_succ_cons]
              rw [hne0]
              exact euclidDist_le_pathLen_append w[k₀.val] w[k₁.val] _
          rw [← hne1]
          linarith

/-- Nondecreasing index sequences into a nonempty closed walk `w` shortcut to length `≤ closedWalkLen w`. -/
theorem closedWalkLen_map_get_le_of_sorted (w : List Pt) (ks : List (Fin w.length))
    (hsort : ks.Pairwise (fun i j => i.val ≤ j.val)) :
    closedWalkLen (ks.map (fun i => w[i.val])) ≤ closedWalkLen w := by
  cases ks with
  | nil => exact closedWalkLen_nonneg w
  | cons k₀ ks' =>
      have hw_ne : w ≠ [] := by
        intro h; subst h; exact Fin.elim0 k₀
      have hrot : w = w.take k₀.val ++ w.drop k₀.val := (List.take_append_drop k₀.val w).symm
      have hw_rot : closedWalkLen w = closedWalkLen (w.drop k₀.val ++ w.take k₀.val) := by
        conv_lhs => rw [hrot]
        exact closedWalkLen_append_comm (w.take k₀.val) (w.drop k₀.val)
      rw [hw_rot]
      have hdrop_ne : w.drop k₀.val = w[k₀.val] :: w.drop (k₀.val + 1) :=
        List.drop_eq_getElem_cons k₀.isLt
      have hclose_eq : closedWalkLen (w.drop k₀.val ++ w.take k₀.val) =
          pathLen (w.drop k₀.val ++ w.take k₀.val ++ [w[k₀.val]]) := by
        rw [hdrop_ne]
        simp only [List.cons_append, closedWalkLen, List.append_assoc]
      rw [hclose_eq]
      simp only [List.map_cons, closedWalkLen]
      let kLast : Fin w.length := (k₀ :: ks').getLast (List.cons_ne_nil _ _)
      have hlast_ge : k₀.val ≤ kLast.val := by
        by_cases hnil : ks' = []
        · subst hnil; simp [kLast]
        · have hmem : kLast ∈ ks' := by
            simp only [kLast, List.getLast_cons hnil]
            exact List.getLast_mem hnil
          exact (List.pairwise_cons.mp hsort).1 kLast hmem
      have hsplit_rhs : w.drop k₀.val ++ w.take k₀.val ++ [w[k₀.val]] =
          (w.drop k₀.val).take (kLast.val - k₀.val) ++
            w[kLast.val] :: (w.drop (kLast.val + 1) ++ w.take k₀.val ++ [w[k₀.val]]) := by
        have h1 : w.drop k₀.val =
            (w.drop k₀.val).take (kLast.val - k₀.val) ++ w.drop kLast.val := by
          have hsum : k₀.val + (kLast.val - k₀.val) = kLast.val := by omega
          calc
            w.drop k₀.val
                = (w.drop k₀.val).take (kLast.val - k₀.val) ++
                    (w.drop k₀.val).drop (kLast.val - k₀.val) :=
                  (List.take_append_drop _ _).symm
            _ = (w.drop k₀.val).take (kLast.val - k₀.val) ++ w.drop kLast.val := by
                  rw [List.drop_drop, hsum]
        conv_lhs => rw [h1]
        simp only [List.append_assoc]
        congr 1
        rw [List.drop_eq_getElem_cons kLast.isLt]
        rfl
      rw [hsplit_rhs, pathLen_append_cons ((w.drop k₀.val).take (kLast.val - k₀.val))]
      have hlhs : w[k₀.val] :: ks'.map (fun i => w[i.val]) ++ [w[k₀.val]] =
          (k₀ :: ks').map (fun i => w[i.val]) ++ [w[k₀.val]] := rfl
      rw [hlhs]
      have hmap_ne : ((k₀ :: ks').map (fun i => w[i.val])) ≠ [] := by simp
      obtain ⟨init, lastPt, hinit⟩ := list_exists_concat_of_ne_nil hmap_ne
      have hlast_eq : lastPt = w[kLast.val] := by
        have h1 : ((k₀ :: ks').map (fun i => w[i.val])).getLast hmap_ne =
            (init ++ [lastPt]).getLast (by simp) := by
          congr 1
        rw [List.getLast_append_singleton] at h1
        rw [← h1, List.getLast_map]
      rw [hlast_eq] at hinit
      have hlhs2 : (init ++ [w[kLast.val]]) ++ [w[k₀.val]] = init ++ w[kLast.val] :: [w[k₀.val]] := by
        simp
      rw [hinit, hlhs2, pathLen_append_cons, ← hinit]
      have hwrap : pathLen [w[kLast.val], w[k₀.val]] ≤
          pathLen (w[kLast.val] :: (w.drop (kLast.val + 1) ++ w.take k₀.val ++ [w[k₀.val]])) := by
        simp only [pathLen, add_zero]
        exact euclidDist_le_pathLen_append w[kLast.val] w[k₀.val] _
      have hpref_eq : (w.drop k₀.val).take (kLast.val - k₀.val) ++ [w[kLast.val]] =
          (w.take (kLast.val + 1)).drop k₀.val := by
        have h1 : w.take (kLast.val + 1) = w.take kLast.val ++ [w[kLast.val]] :=
          List.take_succ_eq_append_getElem kLast.isLt
        rw [h1, List.drop_append_of_le_length (by simp; omega)]
        congr 1
        rw [List.drop_take]
      rw [hpref_eq]
      let w' : List Pt := w.take (kLast.val + 1)
      have hw'_len : w'.length = kLast.val + 1 := by
        simp [w', List.length_take]
      have hle_last : ∀ k ∈ k₀ :: ks', k.val ≤ kLast.val := by
        have haux : ∀ (l : List (Fin w.length)) (hl : l ≠ []),
            l.Pairwise (fun i j => i.val ≤ j.val) →
            ∀ k ∈ l, k.val ≤ (l.getLast hl).val := by
          intro l
          induction l with
          | nil => intro hl; exact absurd rfl hl
          | cons a as iha =>
              intro _ hs k hk
              cases as with
              | nil => simp at hk; subst hk; simp
              | cons b bs =>
                  rcases List.mem_cons.mp hk with rfl | hkb
                  · have hmem : (b :: bs).getLast (List.cons_ne_nil _ _) ∈ b :: bs :=
                      List.getLast_mem _
                    exact (List.pairwise_cons.mp hs).1 _ hmem
                  · exact iha (List.cons_ne_nil _ _) (List.pairwise_cons.mp hs).2 k hkb
        exact haux (k₀ :: ks') (List.cons_ne_nil _ _) hsort
      let ks'_fin : List (Fin w'.length) :=
        (k₀ :: ks').attach.map (fun ⟨k, hk⟩ =>
          ⟨k.val, by rw [hw'_len]; exact Nat.lt_succ_of_le (hle_last k hk)⟩)
      have hmap_eq : ks'_fin.map (fun i => w'[i.val]) = (k₀ :: ks').map (fun i => w[i.val]) := by
        have haux : ∀ (l : List (Fin w.length)) (hl : ∀ k ∈ l, k.val < w'.length),
            (l.attach.map (fun ⟨k, hk⟩ => (⟨k.val, hl k hk⟩ : Fin w'.length))).map
              (fun i => w'[i.val]) = l.map (fun i => w[i.val]) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons x xs ihl =>
              simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
              congr 1
              · exact List.getElem_take
              · simpa only [List.map_map, Function.comp_def] using
                  ihl (fun k hk => hl k (List.mem_cons_of_mem x hk))
        exact haux (k₀ :: ks') (fun k hk => by rw [hw'_len]; exact Nat.lt_succ_of_le (hle_last k hk))
      have hsort_fin : ks'_fin.Pairwise (fun i j => i.val ≤ j.val) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hsort_get := List.pairwise_iff_getElem.mp hsort i j
          (by simpa [ks'_fin] using hi) (by simpa [ks'_fin] using hj) hij
        simp only [ks'_fin, List.getElem_map, List.getElem_attach]
        exact hsort_get
      have hmain := pathLen_map_get_le_of_sorted w' ks'_fin hsort_fin
      have hks_cons : ∃ rest', ks'_fin = ⟨k₀.val, by rw [hw'_len]; omega⟩ :: rest' := by
        refine ⟨ks'.attach.map (fun ⟨k, hk⟩ =>
          ⟨k.val, by rw [hw'_len]; exact Nat.lt_succ_of_le (hle_last k (List.mem_cons_of_mem _ hk))⟩), ?_⟩
        simp [ks'_fin, List.attach_cons, List.map_map, Function.comp_def]
      obtain ⟨rest', hrest'⟩ := hks_cons
      rw [hrest'] at hmain
      dsimp only at hmain
      rw [← hrest', hmap_eq] at hmain
      linarith

/-- A Hamiltonian tour on `n` points is a permutation `σ : Equiv.Perm (Fin n)`. -/
abbrev Tour (n : ℕ) := Equiv.Perm (Fin n)

/-- The cyclic sequence of points visited by a permutation tour `σ`. -/
def tourPts {n : ℕ} (P : Fin n → Pt) (σ : Tour n) : List Pt :=
  (List.finRange n).map (fun i => P (σ i))

/-- Euclidean length of a permutation tour `σ` on point set `P`. -/
noncomputable def tourLen {n : ℕ} (P : Fin n → Pt) (σ : Tour n) : ℝ :=
  closedWalkLen (tourPts P σ)

/-- Manhattan (`L₁`) length of a permutation tour `σ` on point set `P`. -/
def tourL1Len {n : ℕ} (P : Fin n → Pt) (σ : Tour n) : ℝ :=
  closedWalkL1Len (tourPts P σ)

/-- A closed walk visits all points of `P : Fin n → Pt`. -/
def VisitsAll {n : ℕ} (P : Fin n → Pt) (w : List Pt) : Prop :=
  ∀ i : Fin n, P i ∈ w

/-- Tour length is always nonnegative. -/
theorem tourLen_nonneg {n : ℕ} (P : Fin n → Pt) (σ : Tour n) : 0 ≤ tourLen P σ :=
  closedWalkLen_nonneg _

/-- Tour Euclidean length is at most its `L₁` length. -/
theorem tourLen_le_tourL1Len {n : ℕ} (P : Fin n → Pt) (σ : Tour n) :
    tourLen P σ ≤ tourL1Len P σ :=
  closedWalkLen_le_closedWalkL1Len _

/-- Tour `L₁` length is at most `√2` times its Euclidean length. -/
theorem tourL1Len_le_sqrt_two_mul_tourLen {n : ℕ} (P : Fin n → Pt) (σ : Tour n) :
    tourL1Len P σ ≤ Real.sqrt 2 * tourLen P σ :=
  closedWalkL1Len_le_sqrt_two_mul_closedWalkLen _

/-- Every point `P i` appears in `tourPts P σ`. -/
theorem mem_tourPts {n : ℕ} (P : Fin n → Pt) (σ : Tour n) (i : Fin n) :
    P i ∈ tourPts P σ := by
  unfold tourPts
  rw [List.mem_map]
  exact ⟨σ.symm i, List.mem_finRange _, by simp⟩

/-- **Triangle-Inequality Shortcutting (`exists_tour_of_closedWalk`):**
Any closed polygonal walk `w` visiting every point of `P : Fin n → Pt` can be shortcut to a
simple permutation tour `σ : Tour n` of length `≤ closedWalkLen w`. -/
theorem exists_tour_of_closedWalk {n : ℕ} (P : Fin n → Pt) (w : List Pt)
    (hvis : VisitsAll P w) :
    ∃ σ : Tour n, tourLen P σ ≤ closedWalkLen w := by
  classical
  -- Choose for each `i : Fin n` an index `idx i : Fin w.length` with `w[idx i] = P i`
  have hidx_ex : ∀ i : Fin n, ∃ k : Fin w.length, w[k.val] = P i := by
    intro i
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hvis i)
    exact ⟨⟨k, hk⟩, hget⟩
  choose idx hidx using hidx_ex
  -- Sort `Fin n` by `idx` using `Tuple.sort`
  let σ : Tour n := Tuple.sort (fun i : Fin n => (idx i).val)
  have hmono : Monotone (fun j : Fin n => (idx (σ j)).val) :=
    Tuple.monotone_sort (fun i : Fin n => (idx i).val)
  let ks : List (Fin w.length) := (List.finRange n).map (fun j => idx (σ j))
  have hsort : ks.Pairwise (fun a b => a.val ≤ b.val) := by
    simp only [ks, List.pairwise_map]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hmono (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hpts : ks.map (fun k => w[k.val]) = tourPts P σ := by
    simp only [ks, tourPts, List.map_map, Function.comp_def, hidx]
  refine ⟨σ, ?_⟩
  unfold tourLen
  rw [← hpts]
  exact closedWalkLen_map_get_le_of_sorted w ks hsort

/-! ## Section 3: Eulerian Multigraphs and Hierholzer's Circuit Theorem -/

/-- Degree of vertex `x` in an undirected edge list `E` (self-loops contribute `2`). -/
def edgeDegree {α : Type*} [DecidableEq α] (E : List (α × α)) (x : α) : ℕ :=
  E.foldl (fun acc e => acc + (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0)) 0

/-- Helper: `edgeDegree` over `cons`. -/
theorem edgeDegree_cons {α : Type*} [DecidableEq α] (e : α × α) (E : List (α × α)) (x : α) :
    edgeDegree (e :: E) x =
      (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0) + edgeDegree E x := by
  unfold edgeDegree
  have hfold : ∀ (l : List (α × α)) (init : ℕ),
      l.foldl (fun acc e => acc + (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0)) init =
        init + l.foldl (fun acc e => acc + (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0)) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a as ih =>
        intro init
        simp only [List.foldl_cons, zero_add]
        rw [ih, ih ((if a.1 = x then 1 else 0) + (if a.2 = x then 1 else 0))]
        omega
  simp only [List.foldl_cons, zero_add]
  rw [hfold E]

/-- `edgeDegree` is additive over list concatenation. -/
theorem edgeDegree_append {α : Type*} [DecidableEq α] (E₁ E₂ : List (α × α)) (x : α) :
    edgeDegree (E₁ ++ E₂) x = edgeDegree E₁ x + edgeDegree E₂ x := by
  induction E₁ with
  | nil => simp [edgeDegree]
  | cons e es ih =>
      simp only [List.cons_append, edgeDegree_cons, ih]
      omega

/-- Total Euclidean length of an edge list under a coordinate map `coord : α → Pt`. -/
noncomputable def edgeListLen {α : Type*} (coord : α → Pt) (E : List (α × α)) : ℝ :=
  (E.map (fun e => euclidDist (coord e.1) (coord e.2))).sum

/-- `edgeListLen` is nonnegative. -/
theorem edgeListLen_nonneg {α : Type*} (coord : α → Pt) (E : List (α × α)) :
    0 ≤ edgeListLen coord E := by
  induction E with
  | nil => simp [edgeListLen]
  | cons e es ih =>
      simp only [edgeListLen, List.map_cons, List.sum_cons] at ih ⊢
      linarith [euclidDist_nonneg (coord e.1) (coord e.2)]

/-- `edgeListLen` is additive over list concatenation. -/
theorem edgeListLen_append {α : Type*} (coord : α → Pt) (E₁ E₂ : List (α × α)) :
    edgeListLen coord (E₁ ++ E₂) = edgeListLen coord E₁ + edgeListLen coord E₂ := by
  simp [edgeListLen, List.map_append, List.sum_append]

/-- Every vertex has even degree in `E`. -/
def IsEulerian {α : Type*} [DecidableEq α] (E : List (α × α)) : Prop :=
  ∀ x : α, Even (edgeDegree E x)

/-- Vertex `x` is incident to at least one edge in `E`. -/
def Incident {α : Type*} (E : List (α × α)) (x : α) : Prop :=
  ∃ e ∈ E, e.1 = x ∨ e.2 = x

/-- Positive degree is equivalent to incidence. -/
theorem edgeDegree_pos_iff_incident {α : Type*} [DecidableEq α] (E : List (α × α)) (x : α) :
    0 < edgeDegree E x ↔ Incident E x := by
  induction E with
  | nil => simp [edgeDegree, Incident]
  | cons e es ih =>
      rw [edgeDegree_cons]
      constructor
      · intro h
        by_cases h1 : e.1 = x
        · exact ⟨e, by simp, Or.inl h1⟩
        · by_cases h2 : e.2 = x
          · exact ⟨e, by simp, Or.inr h2⟩
          · simp [h1, h2] at h
            obtain ⟨e', he', hx⟩ := ih.mp h
            exact ⟨e', List.mem_cons_of_mem e he', hx⟩
      · rintro ⟨e', he', hx⟩
        rcases List.mem_cons.mp he' with rfl | hes
        · rcases hx with h1 | h2
          · simp [h1]
          · simp [h2]
        · have := ih.mpr ⟨e', hes, hx⟩
          omega

/-- Undirected reachability in an edge list `E`. -/
inductive EdgeReach {α : Type*} (E : List (α × α)) : α → α → Prop
  | refl (x : α) : EdgeReach E x x
  | step {x y z : α} (e : α × α) (he : e ∈ E)
      (hxy : (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x))
      (hyz : EdgeReach E y z) : EdgeReach E x z

/-- Transitivity of `EdgeReach`. -/
theorem EdgeReach.trans {α : Type*} {E : List (α × α)} {x y z : α}
    (h1 : EdgeReach E x y) (h2 : EdgeReach E y z) : EdgeReach E x z := by
  induction h1 with
  | refl => exact h2
  | step e he hxy _ ih => exact EdgeReach.step e he hxy (ih h2)

/-- Symmetry of `EdgeReach`. -/
theorem EdgeReach.symm {α : Type*} {E : List (α × α)} {x y : α}
    (h : EdgeReach E x y) : EdgeReach E y x := by
  induction h with
  | refl => exact EdgeReach.refl _
  | step e he hxy _ ih =>
      exact ih.trans (EdgeReach.step e he hxy.symm (EdgeReach.refl _))

/-- All incident vertices of `E` lie in a single connected component. -/
def IsConnectedEdges {α : Type*} (E : List (α × α)) : Prop :=
  ∀ x y : α, Incident E x → Incident E y → EdgeReach E x y

/-- Remove one edge incident to `x` from `E`, returning the neighbor `y` and remaining edges. -/
private def popIncidentEdge {α : Type*} [DecidableEq α] (x : α) :
    List (α × α) → Option (α × List (α × α))
  | [] => none
  | e :: es =>
      if e.1 = x then some (e.2, es)
      else if e.2 = x then some (e.1, es)
      else (popIncidentEdge x es).map (fun p => (p.1, e :: p.2))

private theorem popIncidentEdge_some {α : Type*} [DecidableEq α] {x y : α}
    {E E' : List (α × α)} (h : popIncidentEdge x E = some (y, E')) :
    E'.length + 1 = E.length ∧
      (∀ z, edgeDegree E z =
        (if x = z then 1 else 0) + (if y = z then 1 else 0) + edgeDegree E' z) ∧
      (∀ coord : α → Pt,
        edgeListLen coord E = euclidDist (coord x) (coord y) + edgeListLen coord E') ∧
      (∀ e ∈ E', e ∈ E) ∧
      (∃ e ∈ E, (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x)) := by
  induction E generalizing E' with
  | nil => simp [popIncidentEdge] at h
  | cons e es ih =>
      unfold popIncidentEdge at h
      by_cases h1 : e.1 = x
      · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp, ?_, ?_, fun e' he' => List.mem_cons_of_mem e he',
          ⟨e, by simp, Or.inl ⟨h1, rfl⟩⟩⟩
        · intro z; rw [edgeDegree_cons, h1]
        · intro coord; simp [edgeListLen, h1]
      · by_cases h2 : e.2 = x
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by simp, ?_, ?_, fun e' he' => List.mem_cons_of_mem e he',
            ⟨e, by simp, Or.inr ⟨rfl, h2⟩⟩⟩
          · intro z; rw [edgeDegree_cons, h2]; omega
          · intro coord; simp [edgeListLen, h2, euclidDist_symm]
        · simp only [h1, h2, ↓reduceIte, Option.map_eq_some_iff] at h
          obtain ⟨⟨y', es'⟩, hpop, heq⟩ := h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨hlen, hdeg, hcost, hsub, hex⟩ := ih hpop
          refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
          · intro z
            rw [edgeDegree_cons, edgeDegree_cons, hdeg z]
            omega
          · intro coord
            simp only [edgeListLen, List.map_cons, List.sum_cons] at hcost ⊢
            have hc := hcost coord
            linarith
          · intro e' he'
            rcases List.mem_cons.mp he' with rfl | hes'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem e (hsub e' hes')
          · obtain ⟨e0, he0, h0⟩ := hex
            exact ⟨e0, List.mem_cons_of_mem e he0, h0⟩

private theorem popIncidentEdge_of_pos {α : Type*} [DecidableEq α] {x : α} {E : List (α × α)}
    (h : 0 < edgeDegree E x) :
    ∃ y E', popIncidentEdge x E = some (y, E') := by
  induction E with
  | nil => simp [edgeDegree] at h
  | cons e es ih =>
      unfold popIncidentEdge
      by_cases h1 : e.1 = x
      · exact ⟨e.2, es, by simp [h1]⟩
      · by_cases h2 : e.2 = x
        · exact ⟨e.1, es, by simp [h1, h2]⟩
        · rw [edgeDegree_cons] at h
          simp [h1, h2] at h
          obtain ⟨y, es', hpop⟩ := ih h
          exact ⟨y, e :: es', by simp [h1, h2, hpop]⟩

/-- Splicing two closed walks that share a common vertex `y` adds their closed walk lengths. -/
theorem splice_closedWalks {α : Type*} (coord : α → Pt)
    {w₁ w₂ : List α} {y : α} (hy₁ : y ∈ w₁) (hy₂ : y ∈ w₂) :
    ∃ w : List α,
      w ≠ [] ∧
      (∀ v, v ∈ w ↔ v ∈ w₁ ∨ v ∈ w₂) ∧
      closedWalkLen (w.map coord) =
        closedWalkLen (w₁.map coord) + closedWalkLen (w₂.map coord) := by
  obtain ⟨p1, s1, rfl⟩ := List.append_of_mem hy₁
  obtain ⟨p2, s2, rfl⟩ := List.append_of_mem hy₂
  let r1 := y :: s1 ++ p1
  let r2 := y :: s2 ++ p2
  refine ⟨r1 ++ r2, by simp [r1], ?_, ?_⟩
  · intro v
    simp only [r1, r2, List.mem_append, List.mem_cons]
    tauto
  · have h1 : closedWalkLen ((p1 ++ y :: s1).map coord) = closedWalkLen (r1.map coord) := by
      simp only [r1, List.map_append, List.map_cons]
      exact closedWalkLen_append_comm (p1.map coord) (coord y :: s1.map coord)
    have h2 : closedWalkLen ((p2 ++ y :: s2).map coord) = closedWalkLen (r2.map coord) := by
      simp only [r2, List.map_append, List.map_cons]
      exact closedWalkLen_append_comm (p2.map coord) (coord y :: s2.map coord)
    rw [h1, h2]
    simp only [r1, r2, List.map_append, List.map_cons, closedWalkLen, List.cons_append]
    have hspL :
        coord y :: ((s1.map coord ++ p1.map coord) ++ coord y :: (s2.map coord ++ p2.map coord) ++ [coord y]) =
        (coord y :: (s1.map coord ++ p1.map coord)) ++
          coord y :: (s2.map coord ++ p2.map coord ++ [coord y]) := by
      simp [List.append_assoc]
    rw [hspL, pathLen_append_cons]
    simp [List.append_assoc]

/-- **Hierholzer's Eulerian Circuit Theorem (`exists_eulerian_closedWalk`):**
Every nonempty connected even-degree multigraph `E` admits a closed walk visiting all incident
vertices whose Euclidean length equals `edgeListLen coord E`. -/
theorem exists_eulerian_closedWalk {α : Type*} [DecidableEq α] (coord : α → Pt)
    (E : List (α × α)) (hne : E ≠ []) (hE : IsEulerian E) (hconn : IsConnectedEdges E) :
    ∃ w : List α,
      w ≠ [] ∧
      (∀ x, Incident E x → x ∈ w) ∧
      closedWalkLen (w.map coord) = edgeListLen coord E := by
  have hextract_cov : ∀ (F : List (α × α)) (x : α),
      IsEulerian F → Incident F x →
      ∃ (cyc : List α) (F' : List (α × α)),
        cyc ≠ [] ∧ x ∈ cyc ∧
        F'.length < F.length ∧
        IsEulerian F' ∧
        (∀ e ∈ F', e ∈ F) ∧
        (∀ e ∈ F, e ∈ F' ∨ (e.1 ∈ cyc ∧ e.2 ∈ cyc)) ∧
        (∀ v ∈ cyc, Incident F v) ∧
        closedWalkLen (cyc.map coord) + edgeListLen coord F' = edgeListLen coord F := by
    intro F x hF hxF
    -- Helper: `popIncidentEdge` removes only one edge `(x, y)` (up to flip)!
    have hpop_cov : ∀ (u v : α) (L L' : List (α × α)),
        popIncidentEdge u L = some (v, L') →
        ∀ e ∈ L, e ∈ L' ∨ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)) := by
      intro u v L
      induction L with
      | nil => intro L' h; simp [popIncidentEdge] at h
      | cons a as ihl =>
          intro L' h e he
          unfold popIncidentEdge at h
          by_cases h1 : a.1 = u
          · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rcases List.mem_cons.mp he with rfl | has
            · exact Or.inr (Or.inl ⟨h1, rfl⟩)
            · exact Or.inl has
          · by_cases h2 : a.2 = u
            · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              rcases List.mem_cons.mp he with rfl | has
              · exact Or.inr (Or.inr ⟨rfl, h2⟩)
              · exact Or.inl has
            · simp only [h1, h2, ↓reduceIte, Option.map_eq_some_iff] at h
              obtain ⟨⟨v', as'⟩, hpop, heq⟩ := h
              simp only [Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              rcases List.mem_cons.mp he with rfl | has
              · exact Or.inl List.mem_cons_self
              · rcases ihl as' hpop e has with hin | hpair
                · exact Or.inl (List.mem_cons_of_mem a hin)
                · exact Or.inr hpair
    have hloop : ∀ (n : ℕ) (y : α) (trail : List α) (rem : List (α × α)),
        rem.length ≤ n →
        rem.length < F.length →
        trail ≠ [] →
        trail.head? = some x →
        trail.getLast? = some y →
        (x = y → 1 < trail.length) →
        (∀ v ∈ trail, Incident F v) →
        (∀ e ∈ rem, e ∈ F) →
        (∀ e ∈ F, e ∈ rem ∨ (e.1 ∈ trail ∧ e.2 ∈ trail)) →
        (∀ z, Even (edgeDegree rem z + (if x = z then 1 else 0) + (if y = z then 1 else 0))) →
        pathLen (trail.map coord) + edgeListLen coord rem = edgeListLen coord F →
        ∃ (cyc : List α) (F' : List (α × α)),
          cyc ≠ [] ∧ x ∈ cyc ∧
          F'.length < F.length ∧
          IsEulerian F' ∧
          (∀ e ∈ F', e ∈ F) ∧
          (∀ e ∈ F, e ∈ F' ∨ (e.1 ∈ cyc ∧ e.2 ∈ cyc)) ∧
          (∀ v ∈ cyc, Incident F v) ∧
          closedWalkLen (cyc.map coord) + edgeListLen coord F' = edgeListLen coord F := by
      intro n
      induction n with
      | zero =>
          intro y trail rem hlen hlt hne hhead hlast hgt hinc hsub hcov hpar hcost
          have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
          subst hnil
          have hxy : y = x := by
            by_contra hne_xy
            have hp := hpar x
            have hxy' : ¬ (y = x) := hne_xy
            simp [edgeDegree, hxy'] at hp
          subst y
          obtain ⟨init, last, hsplit⟩ := list_exists_concat_of_ne_nil hne
          have hlast_eq : last = x := by
            rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
            simpa using hlast
          rw [hlast_eq] at hsplit
          have hinit_ne : init ≠ [] := by
            intro h0
            have h1 := hgt rfl
            rw [hsplit, h0] at h1
            simp at h1
          have hinit_head : init.head? = some x := by
            rw [hsplit] at hhead
            cases init with | nil => exact absurd rfl hinit_ne | cons a as => simpa using hhead
          have hx_in : x ∈ init := by
            cases init with
            | nil => exact absurd rfl hinit_ne
            | cons a as => simp at hinit_head; subst hinit_head; simp
          have hmem_init : ∀ v ∈ trail, v ∈ init := by
            intro v hv
            rw [hsplit] at hv
            rcases List.mem_append.mp hv with h1 | h2
            · exact h1
            · simp at h2; subst h2; exact hx_in
          refine ⟨init, [], hinit_ne, hx_in, hlt,
            fun z => by simp [edgeDegree], fun _ h => absurd h (by simp), ?_, ?_, ?_⟩
          · intro e he
            rcases hcov e he with h1 | ⟨h1, h2⟩
            · simp at h1
            · exact Or.inr ⟨hmem_init _ h1, hmem_init _ h2⟩
          · intro v hv; exact hinc v (by rw [hsplit]; exact List.mem_append_left _ hv)
          · cases init with
            | nil => exact absurd rfl hinit_ne
            | cons a as =>
                simp at hinit_head; subst hinit_head
                rw [hsplit] at hcost
                simpa [closedWalkLen, edgeListLen] using hcost
      | succ n ih =>
          intro y trail rem hlen hlt hne hhead hlast hgt hinc hsub hcov hpar hcost
          by_cases hxy : y = x
          · subst y
            obtain ⟨init, last, hsplit⟩ := list_exists_concat_of_ne_nil hne
            have hlast_eq : last = x := by
              rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
              simpa using hlast
            rw [hlast_eq] at hsplit
            have hinit_ne : init ≠ [] := by
              intro h0
              have h1 := hgt rfl
              rw [hsplit, h0] at h1
              simp at h1
            have hinit_head : init.head? = some x := by
              rw [hsplit] at hhead
              cases init with | nil => exact absurd rfl hinit_ne | cons a as => simpa using hhead
            have hx_in : x ∈ init := by
              cases init with
              | nil => exact absurd rfl hinit_ne
              | cons a as => simp at hinit_head; subst hinit_head; simp
            have hmem_init : ∀ v ∈ trail, v ∈ init := by
              intro v hv
              rw [hsplit] at hv
              rcases List.mem_append.mp hv with h1 | h2
              · exact h1
              · simp at h2; subst h2; exact hx_in
            have hrem_eul : IsEulerian rem := by
              intro z
              have hp := hpar z
              by_cases hxz : x = z
              · simp only [hxz, ↓reduceIte] at hp; obtain ⟨k, hk⟩ := hp; exact ⟨k - 1, by omega⟩
              · simpa [hxz] using hp
            refine ⟨init, rem, hinit_ne, hx_in, hlt, hrem_eul, hsub, ?_, ?_, ?_⟩
            · intro e he
              rcases hcov e he with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨hmem_init _ h1, hmem_init _ h2⟩
            · intro v hv; exact hinc v (by rw [hsplit]; exact List.mem_append_left _ hv)
            · cases init with
              | nil => exact absurd rfl hinit_ne
              | cons a as =>
                  simp at hinit_head; subst hinit_head
                  rw [hsplit] at hcost
                  simpa [closedWalkLen] using hcost
          · have hdeg_pos : 0 < edgeDegree rem y := by
              have hp := hpar y
              have hxy' : ¬ (x = y) := Ne.symm hxy
              simp only [hxy', ↓reduceIte] at hp
              rcases Nat.eq_zero_or_pos (edgeDegree rem y) with h0 | hpos
              · simp [h0] at hp
              · exact hpos
            obtain ⟨z, rem', hpop⟩ := popIncidentEdge_of_pos hdeg_pos
            obtain ⟨hlen', hdeg', hcost', hsub', ⟨e0, he0, h0⟩⟩ := popIncidentEdge_some hpop
            have hz_inc : Incident F z := by
              refine ⟨e0, hsub e0 he0, ?_⟩
              rcases h0 with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Or.inr h2
              · exact Or.inl h1
            have hy_in : y ∈ trail := List.mem_of_getLast? hlast
            apply ih z (trail ++ [z]) rem' (by omega) (by omega) (by simp)
            · cases trail with | nil => exact absurd rfl hne | cons a as => simpa using hhead
            · simp
            · intro _; simp; have := List.length_pos_of_ne_nil hne; omega
            · intro v hv
              rcases List.mem_append.mp hv with hv1 | hv2
              · exact hinc v hv1
              · simp at hv2; subst hv2; exact hz_inc
            · intro e he; exact hsub e (hsub' e he)
            · intro e he
              rcases hcov e he with hrem_e | ⟨h1, h2⟩
              · rcases hpop_cov y z rem rem' hpop e hrem_e with hin' | hpair
                · exact Or.inl hin'
                · right
                  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨List.mem_append_left _ hy_in, by simp⟩
                  · exact ⟨by simp, List.mem_append_left _ hy_in⟩
              · exact Or.inr ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩
            · intro v
              have hp := hpar v
              have hd := hdeg' v
              rw [hd] at hp
              obtain ⟨k, hk⟩ := hp
              by_cases hyv : y = v
              · refine ⟨k - 1, ?_⟩; split_ifs at hk ⊢ <;> omega
              · refine ⟨k, ?_⟩; split_ifs at hk ⊢ <;> omega
            · have hsplit_tr : ∃ init, trail = init ++ [y] := by
                obtain ⟨init, last, hsp⟩ := list_exists_concat_of_ne_nil hne
                have : last = y := by
                  rw [hsp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
                  simpa using hlast
                subst this; exact ⟨init, hsp⟩
              obtain ⟨init, htr⟩ := hsplit_tr
              have hstep_cost : pathLen ((trail ++ [z]).map coord) =
                  pathLen (trail.map coord) + euclidDist (coord y) (coord z) := by
                rw [htr]
                have h1 : ((init ++ [y]) ++ [z]).map coord =
                    init.map coord ++ coord y :: [coord z] := by simp
                rw [h1, pathLen_append_cons]
                simp [pathLen]
              rw [hstep_cost]
              linarith [hcost' coord]
    have hdegx : 0 < edgeDegree F x := (edgeDegree_pos_iff_incident F x).mpr hxF
    obtain ⟨y, rem, hpop⟩ := popIncidentEdge_of_pos hdegx
    obtain ⟨hlen, hdeg, hcost, hsub, ⟨e0, he0, h0⟩⟩ := popIncidentEdge_some hpop
    have hy_inc : Incident F y := by
      refine ⟨e0, he0, ?_⟩
      rcases h0 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl h1
    apply hloop rem.length y [x, y] rem (le_refl _) (by omega) (by simp) rfl rfl (by simp)
    · intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
    · exact hsub
    · intro e he
      rcases hpop_cov x y F rem hpop e he with hin | hpair
      · exact Or.inl hin
      · right
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · intro z
      have hp := hF z
      rw [hdeg z] at hp
      obtain ⟨k, hk⟩ := hp
      exact ⟨k, by omega⟩
    · simp [pathLen, hcost coord]
  -- Now finish Hierholzer by strong induction splicing cycles from `rem` into `w`!
  have hsplice_final : ∀ (n : ℕ) (w : List α) (rem : List (α × α)),
      rem.length ≤ n →
      w ≠ [] →
      IsEulerian rem →
      (∀ e ∈ rem, e ∈ E) →
      (∀ e ∈ E, e ∈ rem ∨ (e.1 ∈ w ∧ e.2 ∈ w)) →
      (∀ v ∈ w, Incident E v) →
      closedWalkLen (w.map coord) + edgeListLen coord rem = edgeListLen coord E →
      ∃ w' : List α,
        w' ≠ [] ∧
        (∀ x, Incident E x → x ∈ w') ∧
        closedWalkLen (w'.map coord) = edgeListLen coord E := by
    intro n
    induction n with
    | zero =>
        intro w rem hlen hw _ _ hcov _ hcost
        have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hnil
        refine ⟨w, hw, ?_, ?_⟩
        · intro x ⟨e, he, hx⟩
          rcases hcov e he with h1 | ⟨h1, h2⟩
          · simp at h1
          · rcases hx with rfl | rfl <;> assumption
        · simpa [edgeListLen] using hcost
    | succ n ih =>
        intro w rem hlen hw hrem hsub hcov hw_inc hcost
        cases hrem_nil : rem with
        | nil =>
            refine ⟨w, hw, ?_, ?_⟩
            · intro x ⟨e, he, hx⟩
              rcases hcov e he with h1 | ⟨h1, h2⟩
              · rw [hrem_nil] at h1; simp at h1
              · rcases hx with rfl | rfl <;> assumption
            · rw [hrem_nil] at hcost
              simpa [edgeListLen] using hcost
        | cons e0 es0 =>
            have htouch : ∃ y ∈ w, Incident rem y := by
              by_contra hno
              push Not at hno
              obtain ⟨a, ha_rest, hw_eq⟩ := List.exists_cons_of_ne_nil hw
              have ha_in : a ∈ w := by rw [hw_eq]; simp
              have ha_inc : Incident E a := hw_inc a ha_in
              have hb_rem : Incident rem e0.1 := ⟨e0, by rw [hrem_nil]; simp, Or.inl rfl⟩
              have hb_inc : Incident E e0.1 := ⟨e0, hsub e0 (by rw [hrem_nil]; simp), Or.inl rfl⟩
              have hreach : EdgeReach E a e0.1 := hconn a e0.1 ha_inc hb_inc
              have hstay : ∀ {u v : α}, EdgeReach E u v → u ∈ w → v ∈ w := by
                intro u v hr
                induction hr with
                | refl => intro hu; exact hu
                | @step x y z e he hxy _ ihr =>
                    intro hx
                    rcases hcov e he with hrem_e | ⟨h1, h2⟩
                    · exfalso
                      apply hno x hx
                      refine ⟨e, hrem_e, ?_⟩
                      rcases hxy with ⟨rfl, _⟩ | ⟨_, rfl⟩
                      · exact Or.inl rfl
                      · exact Or.inr rfl
                    · apply ihr
                      rcases hxy with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
              exact hno e0.1 (hstay hreach ha_in) hb_rem
            obtain ⟨y, hy_w, hy_rem⟩ := htouch
            obtain ⟨cyc, rem', hcyc_ne, hy_cyc, hlen', hrem'_eul, hsub', hcov', hcyc_inc, hcost'⟩ :=
              hextract_cov rem y hrem hy_rem
            obtain ⟨w_new, hw_new_ne, hw_new_mem, hw_new_cost⟩ :=
              splice_closedWalks coord hy_w hy_cyc
            apply ih w_new rem' (by omega) hw_new_ne hrem'_eul
              (fun e he => hsub e (hsub' e he))
            · intro e he
              rcases hcov e he with hrem_e | ⟨h1, h2⟩
              · rcases hcov' e hrem_e with hrem'_e | ⟨h1, h2⟩
                · exact Or.inl hrem'_e
                · exact Or.inr ⟨(hw_new_mem _).mpr (Or.inr h1), (hw_new_mem _).mpr (Or.inr h2)⟩
              · exact Or.inr ⟨(hw_new_mem _).mpr (Or.inl h1), (hw_new_mem _).mpr (Or.inl h2)⟩
            · intro v hv
              rcases (hw_new_mem v).mp hv with h1 | h2
              · exact hw_inc v h1
              · obtain ⟨e, he, hve⟩ := hcyc_inc v h2
                exact ⟨e, hsub e he, hve⟩
            · linarith
  -- Extract the first cycle from the first edge of `E` and splice the rest!
  obtain ⟨e0, es0, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx0 : Incident (e0 :: es0) e0.1 := ⟨e0, by simp, Or.inl rfl⟩
  obtain ⟨cyc, rem, hcyc_ne, _, _, hrem_eul, hsub, hcov, hcyc_inc, hcost⟩ :=
    hextract_cov (e0 :: es0) e0.1 hE hx0
  exact hsplice_final rem.length cyc rem (le_refl _) hcyc_ne hrem_eul hsub hcov hcyc_inc hcost

/-- **Eulerian Multigraph Shortcutting (`eulerian_shortcut_le`):**
Any nonempty connected Eulerian multigraph `E` whose incident vertices cover every `P i`
shortcuts to a simple permutation tour `σ : Tour n` with `tourLen P σ ≤ edgeListLen coord E`. -/
theorem eulerian_shortcut_le {α : Type*} [DecidableEq α] {n : ℕ}
    (P : Fin n → Pt) (coord : α → Pt) (E : List (α × α))
    (hne : E ≠ []) (hE : IsEulerian E) (hconn : IsConnectedEdges E)
    (hcover : ∀ i : Fin n, ∃ x : α, Incident E x ∧ coord x = P i) :
    ∃ σ : Tour n, tourLen P σ ≤ edgeListLen coord E := by
  obtain ⟨w, _, hw_inc, hw_len⟩ := exists_eulerian_closedWalk coord E hne hE hconn
  have hvis : VisitsAll P (w.map coord) := by
    intro i
    obtain ⟨x, hx_inc, hx_eq⟩ := hcover i
    rw [List.mem_map]
    exact ⟨x, hw_inc x hx_inc, hx_eq⟩
  obtain ⟨σ, hle⟩ := exists_tour_of_closedWalk P (w.map coord) hvis
  exact ⟨σ, by linarith⟩

/-! ## Section 4: Optimal Tour Length, Bounding Box, and `OPT ≥ 2 · diam` -/

/-- Exact optimal Euclidean tour length `OPT(P)` over all permutation tours `Equiv.Perm (Fin n)`. -/
noncomputable def optTourLen {n : ℕ} (P : Fin n → Pt) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun σ : Tour n => tourLen P σ)

/-- Optimal tour length is at most the length of any tour `σ`. -/
theorem optTourLen_le {n : ℕ} (P : Fin n → Pt) (σ : Tour n) :
    optTourLen P ≤ tourLen P σ :=
  Finset.inf'_le (fun σ : Tour n => tourLen P σ) (Finset.mem_univ σ)

/-- There exists a permutation tour `σ` achieving the exact optimal length `optTourLen P`. -/
theorem exists_opt_tour {n : ℕ} (P : Fin n → Pt) :
    ∃ σ : Tour n, tourLen P σ = optTourLen P := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Tour n => tourLen P σ)
  exact ⟨σ, hσ.symm⟩

/-- Characterization of lower bounds on `optTourLen P`. -/
theorem le_optTourLen_iff {n : ℕ} (P : Fin n → Pt) (c : ℝ) :
    c ≤ optTourLen P ↔ ∀ σ : Tour n, c ≤ tourLen P σ := by
  unfold optTourLen
  simp [Finset.le_inf'_iff]

/-- Optimal tour length is always nonnegative. -/
theorem optTourLen_nonneg {n : ℕ} (P : Fin n → Pt) : 0 ≤ optTourLen P :=
  (le_optTourLen_iff P 0).mpr (fun σ => tourLen_nonneg P σ)

/-- Diameter of a nonempty finite point set `P : Fin n → Pt` (`n ≥ 1`). -/
noncomputable def diam {n : ℕ} (hn : 0 < n) (P : Fin n → Pt) : ℝ :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n => euclidDist (P p.1) (P p.2))

/-- Pairwise Euclidean distance is bounded above by `diam`. -/
theorem euclidDist_le_diam {n : ℕ} (hn : 0 < n) (P : Fin n → Pt) (i j : Fin n) :
    euclidDist (P i) (P j) ≤ diam hn P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.le_sup' (fun p : Fin n × Fin n => euclidDist (P p.1) (P p.2))
    (Finset.mem_univ (i, j))

/-- Diameter is nonnegative. -/
theorem diam_nonneg {n : ℕ} (hn : 0 < n) (P : Fin n → Pt) : 0 ≤ diam hn P := by
  have h := euclidDist_le_diam hn P ⟨0, hn⟩ ⟨0, hn⟩
  simpa using h

/-- Axis-aligned bounding box of a nonempty finite point set. -/
structure BBox where
  -- Minimum x-coordinate.
  xmin : ℝ
  -- Maximum x-coordinate.
  xmax : ℝ
  -- Minimum y-coordinate.
  ymin : ℝ
  -- Maximum y-coordinate.
  ymax : ℝ

/-- Concrete bounding box of a nonempty point set `P : Fin n → Pt`. -/
noncomputable def boundingBox {n : ℕ} (hn : 0 < n) (P : Fin n → Pt) : BBox :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  { xmin := Finset.univ.inf' Finset.univ_nonempty (fun i => (P i).1)
    xmax := Finset.univ.sup' Finset.univ_nonempty (fun i => (P i).1)
    ymin := Finset.univ.inf' Finset.univ_nonempty (fun i => (P i).2)
    ymax := Finset.univ.sup' Finset.univ_nonempty (fun i => (P i).2) }

/-- Side length of the smallest square enclosing `boundingBox hn P`. -/
noncomputable def bboxSide {n : ℕ} (hn : 0 < n) (P : Fin n → Pt) : ℝ :=
  let bb := boundingBox hn P
  max (bb.xmax - bb.xmin) (bb.ymax - bb.ymin)

/-- Every point `P i` lies inside `boundingBox hn P`. -/
theorem mem_boundingBox {n : ℕ} (hn : 0 < n) (P : Fin n → Pt) (i : Fin n) :
    (boundingBox hn P).xmin ≤ (P i).1 ∧ (P i).1 ≤ (boundingBox hn P).xmax ∧
    (boundingBox hn P).ymin ≤ (P i).2 ∧ (P i).2 ≤ (boundingBox hn P).ymax := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨Finset.inf'_le (fun j => (P j).1) (Finset.mem_univ i),
          Finset.le_sup' (fun j => (P j).1) (Finset.mem_univ i),
          Finset.inf'_le (fun j => (P j).2) (Finset.mem_univ i),
          Finset.le_sup' (fun j => (P j).2) (Finset.mem_univ i)⟩

/-- Bounding-box side length is at most the Euclidean diameter. -/
theorem bboxSide_le_diam {n : ℕ} (hn : 0 < n) (P : Fin n → Pt) :
    bboxSide hn P ≤ diam hn P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold bboxSide
  apply max_le
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => (P k).1)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k => (P k).1)
    have hle : (boundingBox hn P).xmax - (boundingBox hn P).xmin ≤ |(P i).1 - (P j).1| := by
      simp only [boundingBox]
      rw [← hi, ← hj]
      exact le_abs_self _
    exact le_trans hle (le_trans (abs_fst_le_euclidDist (P i) (P j)) (euclidDist_le_diam hn P i j))
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => (P k).2)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k => (P k).2)
    have hle : (boundingBox hn P).ymax - (boundingBox hn P).ymin ≤ |(P i).2 - (P j).2| := by
      simp only [boundingBox]
      rw [← hi, ← hj]
      exact le_abs_self _
    exact le_trans hle (le_trans (abs_snd_le_euclidDist (P i) (P j)) (euclidDist_le_diam hn P i j))

/-- Euclidean diameter is at most `√2` times the bounding-box side length. -/
theorem diam_le_sqrt_two_mul_bboxSide {n : ℕ} (hn : 0 < n) (P : Fin n → Pt) :
    diam hn P ≤ Real.sqrt 2 * bboxSide hn P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold diam
  rw [Finset.sup'_le_iff]
  rintro ⟨i, j⟩ _
  have hi := mem_boundingBox hn P i
  have hj := mem_boundingBox hn P j
  have hx : |(P i).1 - (P j).1| ≤ bboxSide hn P := by
    rw [abs_le]
    have h1 : (boundingBox hn P).xmax - (boundingBox hn P).xmin ≤ bboxSide hn P := le_max_left _ _
    constructor <;> linarith
  have hy : |(P i).2 - (P j).2| ≤ bboxSide hn P := by
    rw [abs_le]
    have h2 : (boundingBox hn P).ymax - (boundingBox hn P).ymin ≤ bboxSide hn P := le_max_right _ _
    constructor <;> linarith
  have hside_nonneg : 0 ≤ bboxSide hn P := le_trans (abs_nonneg _) hx
  unfold euclidDist
  have hsq : ((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2 ≤ 2 * (bboxSide hn P) ^ 2 := by
    have hx2 : ((P i).1 - (P j).1) ^ 2 ≤ (bboxSide hn P) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy2 : ((P i).2 - (P j).2) ^ 2 ≤ (bboxSide hn P) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    linarith
  calc
    Real.sqrt (((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2)
        ≤ Real.sqrt (2 * (bboxSide hn P) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * Real.sqrt ((bboxSide hn P) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * bboxSide hn P := by rw [Real.sqrt_sq hside_nonneg]

/-- **Diameter Lower Bound (`opt_ge_two_diam`):**
Every optimal Euclidean tour on `P : Fin n → Pt` (`n ≥ 1`) has length at least `2 · diam(P)`. -/
theorem opt_ge_two_diam {n : ℕ} (hn : 0 < n) (P : Fin n → Pt) :
    2 * diam hn P ≤ optTourLen P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [le_optTourLen_iff]
  intro σ
  obtain ⟨⟨i, j⟩, _, hij⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Fin n × Fin n => euclidDist (P p.1) (P p.2))
  have hdiam : diam hn P = euclidDist (P i) (P j) := hij
  rw [hdiam]
  exact two_mul_euclidDist_le_closedWalkLen (mem_tourPts P σ i) (mem_tourPts P σ j)

/-- Bounding-box side length satisfies `2 · bboxSide ≤ OPT`. -/
theorem two_mul_bboxSide_le_opt {n : ℕ} (hn : 0 < n) (P : Fin n → Pt) :
    2 * bboxSide hn P ≤ optTourLen P :=
  le_trans (by linarith [bboxSide_le_diam hn P]) (opt_ge_two_diam hn P)

/-- Positive diameter implies positive bounding-box side length. -/
theorem bboxSide_pos_of_diam_pos {n : ℕ} (hn : 0 < n) {P : Fin n → Pt}
    (hd : 0 < diam hn P) : 0 < bboxSide hn P := by
  have h := diam_le_sqrt_two_mul_bboxSide hn P
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-! ## Section 5: Tour Stability and Arora's Perturbation / Grid-Rounding Lemma -/

/-- Distance difference on one edge under vertex perturbation `≤ δ` is at most `2 * δ`. -/
theorem abs_euclidDist_sub_le {p₁ p₂ q₁ q₂ : Pt} {δ : ℝ}
    (h1 : euclidDist p₁ q₁ ≤ δ) (h2 : euclidDist p₂ q₂ ≤ δ) :
    |euclidDist p₁ p₂ - euclidDist q₁ q₂| ≤ 2 * δ := by
  rw [abs_le]
  constructor
  · have ht1 := euclidDist_triangle q₁ p₁ p₂
    have ht2 := euclidDist_triangle q₁ p₂ q₂
    rw [euclidDist_symm q₁ p₁] at ht1
    linarith
  · have ht1 := euclidDist_triangle p₁ q₁ q₂
    have ht2 := euclidDist_triangle p₁ q₂ p₂
    rw [euclidDist_symm q₂ p₂] at ht2
    linarith

/-- Perturbing every vertex of an open path by `≤ δ` shifts `pathLen` by `≤ 2 * (len - 1) * δ`. -/
theorem abs_pathLen_sub_le : ∀ {u v : List Pt} {δ : ℝ},
    List.Forall₂ (fun p q => euclidDist p q ≤ δ) u v →
    0 ≤ δ →
    |pathLen u - pathLen v| ≤ 2 * ((u.length - 1 : ℕ) : ℝ) * δ := by
  intro u v δ h hδ
  induction h with
  | nil => simp [pathLen]
  | @cons a b l₁ l₂ hab hrest ih =>
      cases hrest with
      | nil => simp [pathLen]
      | @cons c d r₁ r₂ hcd hr =>
          simp only [pathLen, List.length_cons] at ih ⊢
          have h1 := abs_euclidDist_sub_le hab hcd
          have htri : |(euclidDist a c + pathLen (c :: r₁)) -
              (euclidDist b d + pathLen (d :: r₂))| ≤
              |euclidDist a c - euclidDist b d| + |pathLen (c :: r₁) - pathLen (d :: r₂)| := by
            have : (euclidDist a c + pathLen (c :: r₁)) - (euclidDist b d + pathLen (d :: r₂)) =
                (euclidDist a c - euclidDist b d) + (pathLen (c :: r₁) - pathLen (d :: r₂)) := by
              ring
            rw [this]
            exact abs_add_le _ _
          have hcast : ((r₁.length + 1 : ℕ) : ℝ) = ((r₁.length : ℕ) : ℝ) + 1 := by push_cast; ring
          have hlen1 : (r₁.length + 1 + 1 - 1 : ℕ) = r₁.length + 1 := by omega
          have hlen2 : (r₁.length + 1 - 1 : ℕ) = r₁.length := by omega
          rw [hlen1, hcast]
          rw [hlen2] at ih
          linarith

/-- Perturbing every point `P i` to `Q i` by at most `δ` changes `tourLen P σ` by at most `2 * n * δ`. -/
theorem abs_tourLen_sub_le {n : ℕ} {P Q : Fin n → Pt} {δ : ℝ}
    (hδ : 0 ≤ δ) (hPQ : ∀ i : Fin n, euclidDist (P i) (Q i) ≤ δ) (σ : Tour n) :
    |tourLen P σ - tourLen Q σ| ≤ 2 * (n : ℝ) * δ := by
  unfold tourLen tourPts
  cases n with
  | zero => simp [closedWalkLen]
  | succ m =>
      have hne : (List.finRange (m + 1)) ≠ [] := by simp
      obtain ⟨i₀, rest, hfr⟩ := List.exists_cons_of_ne_nil hne
      rw [hfr]
      simp only [List.map_cons, closedWalkLen]
      have hfa : List.Forall₂ (fun p q => euclidDist p q ≤ δ)
          (P (σ i₀) :: rest.map (fun i => P (σ i)) ++ [P (σ i₀)])
          (Q (σ i₀) :: rest.map (fun i => Q (σ i)) ++ [Q (σ i₀)]) := by
        have hmap : ∀ l : List (Fin (m + 1)),
            List.Forall₂ (fun p q => euclidDist p q ≤ δ)
              (l.map (fun i => P (σ i))) (l.map (fun i => Q (σ i))) := by
          intro l
          induction l with
          | nil => exact List.Forall₂.nil
          | cons x xs ih => exact List.Forall₂.cons (hPQ (σ x)) ih
        have heq1 : P (σ i₀) :: rest.map (fun i => P (σ i)) ++ [P (σ i₀)] =
            (i₀ :: rest ++ [i₀]).map (fun i => P (σ i)) := by simp
        have heq2 : Q (σ i₀) :: rest.map (fun i => Q (σ i)) ++ [Q (σ i₀)] =
            (i₀ :: rest ++ [i₀]).map (fun i => Q (σ i)) := by simp
        rw [heq1, heq2]
        exact hmap (i₀ :: rest ++ [i₀])
      have hle := abs_pathLen_sub_le hfa hδ
      have hlen : (P (σ i₀) :: rest.map (fun i => P (σ i)) ++ [P (σ i₀)]).length - 1 = m + 1 := by
        have hfr_len : (i₀ :: rest).length = m + 1 := by
          rw [← hfr]; exact List.length_finRange
        simp only [List.length_cons, List.length_append, List.length_map, List.length_nil] at hfr_len ⊢
        omega
      rw [hlen] at hle
      exact hle

/-- **Optimal Tour Perturbation Stability (`optTourLen_perturb_bound`):**
If `euclidDist (P i) (Q i) ≤ δ` for all `i : Fin n`, then `|optTourLen P - optTourLen Q| ≤ 2 * n * δ`. -/
theorem optTourLen_perturb_bound {n : ℕ} {P Q : Fin n → Pt} {δ : ℝ}
    (hδ : 0 ≤ δ) (hPQ : ∀ i : Fin n, euclidDist (P i) (Q i) ≤ δ) :
    |optTourLen P - optTourLen Q| ≤ 2 * (n : ℝ) * δ := by
  rw [abs_le]
  constructor
  · obtain ⟨σ, hσ⟩ := exists_opt_tour P
    have hQ : optTourLen Q ≤ tourLen Q σ := optTourLen_le Q σ
    have hdiff := (abs_le.mp (abs_tourLen_sub_le hδ hPQ σ)).1
    linarith
  · obtain ⟨σ, hσ⟩ := exists_opt_tour Q
    have hP : optTourLen P ≤ tourLen P σ := optTourLen_le P σ
    have hdiff := (abs_le.mp (abs_tourLen_sub_le hδ hPQ σ)).2
    linarith

/-- Scaling and translating all points transforms open path length by `c`. -/
theorem pathLen_affine (c : ℝ) (hc : 0 ≤ c) (t : Pt) (w : List Pt) :
    pathLen (w.map (fun p => (c * (p.1 + t.1), c * (p.2 + t.2)))) = c * pathLen w := by
  induction w with
  | nil => simp [pathLen]
  | cons a rest ih =>
      cases rest with
      | nil => simp [pathLen]
      | cons b rest' =>
          simp only [List.map_cons, pathLen] at ih ⊢
          have hd : euclidDist (c * (a.1 + t.1), c * (a.2 + t.2))
              (c * (b.1 + t.1), c * (b.2 + t.2)) = c * euclidDist a b := by
            rw [euclidDist_scale c hc (a.1 + t.1, a.2 + t.2) (b.1 + t.1, b.2 + t.2),
                euclidDist_translate t a b]
          rw [hd, ih]
          ring

/-- Scaling and translating all points transforms tour length by `c`. -/
theorem tourLen_affine {n : ℕ} (c : ℝ) (hc : 0 ≤ c) (t : Pt) (P : Fin n → Pt) (σ : Tour n) :
    tourLen (fun i => (c * ((P i).1 + t.1), c * ((P i).2 + t.2))) σ = c * tourLen P σ := by
  unfold tourLen tourPts
  cases n with
  | zero => simp [closedWalkLen]
  | succ m =>
      have hne : (List.finRange (m + 1)) ≠ [] := by simp
      obtain ⟨i₀, rest, hfr⟩ := List.exists_cons_of_ne_nil hne
      rw [hfr]
      simp only [List.map_cons, closedWalkLen]
      have h1 :
          (c * ((P (σ i₀)).1 + t.1), c * ((P (σ i₀)).2 + t.2)) ::
            List.map (fun i => (c * ((P (σ i)).1 + t.1), c * ((P (σ i)).2 + t.2))) rest ++
            [(c * ((P (σ i₀)).1 + t.1), c * ((P (σ i₀)).2 + t.2))] =
          (P (σ i₀) :: List.map (fun i => P (σ i)) rest ++ [P (σ i₀)]).map
            (fun p => (c * (p.1 + t.1), c * (p.2 + t.2))) := by
        simp [List.map_map, Function.comp_def]
      rw [h1, pathLen_affine c hc t]

/-- Scaling and translating all points transforms `optTourLen` by `c`. -/
theorem optTourLen_affine {n : ℕ} (c : ℝ) (hc : 0 ≤ c) (t : Pt) (P : Fin n → Pt) :
    optTourLen (fun i => (c * ((P i).1 + t.1), c * ((P i).2 + t.2))) = c * optTourLen P := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_opt_tour P
    calc
      optTourLen (fun i => (c * ((P i).1 + t.1), c * ((P i).2 + t.2)))
          ≤ tourLen (fun i => (c * ((P i).1 + t.1), c * ((P i).2 + t.2))) σ := optTourLen_le _ σ
      _ = c * tourLen P σ := tourLen_affine c hc t P σ
      _ = c * optTourLen P := by rw [hσ]
  · rw [le_optTourLen_iff]
    intro σ
    rw [tourLen_affine c hc t P σ]
    exact mul_le_mul_of_nonneg_left (optTourLen_le P σ) hc

/-- Predicate asserting that every point of `Q` lies on the integer grid `{0, ..., L - 1}²`. -/
def IsGridInstance {n : ℕ} (L : ℕ) (Q : Fin n → Pt) : Prop :=
  ∀ i : Fin n, ∃ gx gy : ℕ, gx < L ∧ gy < L ∧ Q i = ((gx : ℝ), (gy : ℝ))

/-- Distinct points of a grid instance have pairwise Euclidean distance at least `1`. -/
theorem gridInstance_sep_ge_one {n L : ℕ} {Q : Fin n → Pt} (hQ : IsGridInstance L Q)
    {i j : Fin n} (hne : Q i ≠ Q j) : 1 ≤ euclidDist (Q i) (Q j) := by
  obtain ⟨gx₁, gy₁, _, _, hi⟩ := hQ i
  obtain ⟨gx₂, gy₂, _, _, hj⟩ := hQ j
  rw [hi, hj] at hne ⊢
  exact euclidDist_int_ge_one (gx₁ : ℤ) (gy₁ : ℤ) (gx₂ : ℤ) (gy₂ : ℤ) (by simpa using hne)

/-- Smallest exponent `k ≥ 1` with `M ≤ 2 ^ k`, bounding `2 ^ k ≤ max 2 (2 * M)`. -/
def nextPow2Exp (M : ℕ) : ℕ :=
  max 1 (Nat.clog 2 M)

/-- `2 ^ (nextPow2Exp M)` is at least `M` and at least `2`. -/
theorem le_two_pow_nextPow2Exp (M : ℕ) :
    M ≤ 2 ^ nextPow2Exp M ∧ 2 ≤ 2 ^ nextPow2Exp M := by
  constructor
  · have h1 : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by decide) M
    have h2 : Nat.clog 2 M ≤ nextPow2Exp M := le_max_right 1 _
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) h2)
  · have h1 : 1 ≤ nextPow2Exp M := le_max_left 1 _
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)

/-- Explicit upper bound `2 ^ (nextPow2Exp M) ≤ max 2 (2 * M)`. -/
theorem two_pow_nextPow2Exp_le (M : ℕ) :
    2 ^ nextPow2Exp M ≤ max 2 (2 * M) := by
  unfold nextPow2Exp
  by_cases hM : M ≤ 2
  · have hclog : Nat.clog 2 M ≤ 1 := by
      have : Nat.clog 2 M ≤ Nat.clog 2 2 := Nat.clog_mono_right 2 hM
      exact le_trans this (by decide)
    have hmax : max 1 (Nat.clog 2 M) = 1 := max_eq_left hclog
    rw [hmax]
    exact le_max_left 2 _
  · push Not at hM
    have hclog_ge : 1 ≤ Nat.clog 2 M := by
      have h1 : Nat.clog 2 2 ≤ Nat.clog 2 M := Nat.clog_mono_right 2 (by omega)
      exact le_trans (by decide) h1
    rw [max_eq_right hclog_ge]
    have hlt : 2 ^ (Nat.clog 2 M - 1) < M :=
      Nat.pow_pred_clog_lt_self (by decide) (by omega)
    have hpow : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hclog_ge, Nat.pow_succ]
      ring
    rw [hpow]
    exact le_trans (by omega : 2 * 2 ^ (Nat.clog 2 M - 1) ≤ 2 * M) (le_max_right 2 _)

/-- **Arora's Perturbation / Grid-Rounding Lemma (`arora98_perturbation_lemma`):**
Given `P : Fin n → Pt` (`n ≥ 2`) with positive diameter and any `ε > 0`, rescaling and snapping
every point onto an integer grid `{0, ..., L - 1}²` of power-of-two side `L = 2 ^ k = O(n / ε)`
moves each point by at most `ε · OPT / (4 n)`, changes `OPT` by at most `(ε / 2) · OPT`,
separates distinct grid cells by Euclidean distance `≥ 1`, and preserves exact scaling for all
tours. -/
theorem arora98_perturbation_lemma {n : ℕ} (hn : 2 ≤ n) (P : Fin n → Pt)
    (hdiam : 0 < diam (by omega : 0 < n) P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (α : ℝ) (P_grid P_snap : Fin n → Pt),
      1 ≤ k ∧
      2 ^ k ≤ max 4 (4 * Nat.ceil (4 * Real.sqrt 2 * (n : ℝ) / ε)) ∧
      0 < α ∧
      IsGridInstance (2 ^ k) P_grid ∧
      (∀ i : Fin n, euclidDist (P i) (P_snap i) ≤ ε * optTourLen P / (4 * (n : ℝ))) ∧
      |optTourLen P_snap - optTourLen P| ≤ (ε / 2) * optTourLen P ∧
      (∀ σ : Tour n, tourLen P_grid σ = α * tourLen P_snap σ) ∧
      optTourLen P_grid = α * optTourLen P_snap ∧
      (∀ i j : Fin n, P_grid i ≠ P_grid j → 1 ≤ euclidDist (P_grid i) (P_grid j)) := by
  have hn_pos : 0 < n := by omega
  have hS_pos : 0 < bboxSide hn_pos P := bboxSide_pos_of_diam_pos hn_pos hdiam
  let M : ℕ := Nat.ceil (4 * Real.sqrt 2 * (n : ℝ) / ε)
  let k₀ : ℕ := nextPow2Exp M
  let k : ℕ := k₀ + 1
  have hk_ge : 1 ≤ k := by omega
  have h2k_bound : 2 ^ k ≤ max 4 (4 * M) := by
    have hle : 2 ^ k₀ ≤ max 2 (2 * M) := two_pow_nextPow2Exp_le M
    have hpow : 2 ^ k = 2 * 2 ^ k₀ := by simp [k, Nat.pow_succ]; ring
    rw [hpow]
    rcases le_max_iff.mp hle with h1 | h2
    · exact le_trans (by omega) (le_max_left 4 _)
    · exact le_trans (by omega) (le_max_right 4 _)
  have hM_le : (M : ℝ) ≤ (2 ^ k₀ : ℝ) := by
    exact_mod_cast (le_two_pow_nextPow2Exp M).1
  have h2k0_ge2 : (2 : ℝ) ≤ (2 ^ k₀ : ℝ) := by
    exact_mod_cast (le_two_pow_nextPow2Exp M).2
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  let S : ℝ := bboxSide hn_pos P
  let bb := boundingBox hn_pos P
  -- Scale by `α = (2 ^ k₀ : ℝ) / S`, mapping `boundingBox` into `[0, 2^k₀]² ⊂ [0, 2^k - 1]²`!
  let α : ℝ := (2 ^ k₀ : ℝ) / S
  have hα_pos : 0 < α := div_pos (by linarith) hS_pos
  -- Snap to integer coordinates `(⌊α * (x - xmin)⌋, ⌊α * (y - ymin)⌋)`
  let gxNat : Fin n → ℕ := fun i => Nat.floor (α * ((P i).1 - bb.xmin))
  let gyNat : Fin n → ℕ := fun i => Nat.floor (α * ((P i).2 - bb.ymin))
  let P_grid : Fin n → Pt := fun i => ((gxNat i : ℝ), (gyNat i : ℝ))
  let P_snap : Fin n → Pt := fun i =>
    ((gxNat i : ℝ) / α + bb.xmin, (gyNat i : ℝ) / α + bb.ymin)
  have hgrid : IsGridInstance (2 ^ k) P_grid := by
    intro i
    refine ⟨gxNat i, gyNat i, ?_, ?_, rfl⟩
    · have hi := mem_boundingBox hn_pos P i
      have hdiff_le : (P i).1 - bb.xmin ≤ S := by
        have h1 : bb.xmax - bb.xmin ≤ S := le_max_left _ _
        linarith
      have hval_le : α * ((P i).1 - bb.xmin) ≤ (2 ^ k₀ : ℝ) := by
        calc
          α * ((P i).1 - bb.xmin) ≤ α * S := mul_le_mul_of_nonneg_left hdiff_le (le_of_lt hα_pos)
          _ = (2 ^ k₀ : ℝ) := by simp only [α]; exact div_mul_cancel₀ _ (ne_of_gt hS_pos)
      have hfl : gxNat i ≤ 2 ^ k₀ := by
        exact Nat.floor_le_of_le (by exact_mod_cast hval_le)
      have hlt : 2 ^ k₀ < 2 ^ k := by
        have h1 : 0 < 2 ^ k₀ := by positivity
        simp only [k, Nat.pow_succ]; omega
      omega
    · have hi := mem_boundingBox hn_pos P i
      have hdiff_le : (P i).2 - bb.ymin ≤ S := by
        have h1 : bb.ymax - bb.ymin ≤ S := le_max_right _ _
        linarith
      have hval_le : α * ((P i).2 - bb.ymin) ≤ (2 ^ k₀ : ℝ) := by
        calc
          α * ((P i).2 - bb.ymin) ≤ α * S := mul_le_mul_of_nonneg_left hdiff_le (le_of_lt hα_pos)
          _ = (2 ^ k₀ : ℝ) := by simp only [α]; exact div_mul_cancel₀ _ (ne_of_gt hS_pos)
      have hfl : gyNat i ≤ 2 ^ k₀ := by
        exact Nat.floor_le_of_le (by exact_mod_cast hval_le)
      have hlt : 2 ^ k₀ < 2 ^ k := by
        have h1 : 0 < 2 ^ k₀ := by positivity
        simp only [k, Nat.pow_succ]; omega
      omega
  have hmove : ∀ i : Fin n, euclidDist (P i) (P_snap i) ≤ ε * optTourLen P / (4 * (n : ℝ)) := by
    intro i
    have hi := mem_boundingBox hn_pos P i
    have hx_nonneg : 0 ≤ α * ((P i).1 - bb.xmin) := mul_nonneg (le_of_lt hα_pos) (by linarith)
    have hy_nonneg : 0 ≤ α * ((P i).2 - bb.ymin) := mul_nonneg (le_of_lt hα_pos) (by linarith)
    have hfx_le : (gxNat i : ℝ) ≤ α * ((P i).1 - bb.xmin) := Nat.floor_le hx_nonneg
    have hfx_lt : α * ((P i).1 - bb.xmin) < (gxNat i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfy_le : (gyNat i : ℝ) ≤ α * ((P i).2 - bb.ymin) := Nat.floor_le hy_nonneg
    have hfy_lt : α * ((P i).2 - bb.ymin) < (gyNat i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdx : |(P i).1 - (P_snap i).1| ≤ 1 / α := by
      have heq : (P i).1 - (P_snap i).1 = (α * ((P i).1 - bb.xmin) - (gxNat i : ℝ)) / α := by
        simp only [P_snap]
        field_simp [ne_of_gt hα_pos]
        ring
      rw [heq, abs_div, abs_of_pos hα_pos, abs_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hα_pos)
    have hdy : |(P i).2 - (P_snap i).2| ≤ 1 / α := by
      have heq : (P i).2 - (P_snap i).2 = (α * ((P i).2 - bb.ymin) - (gyNat i : ℝ)) / α := by
        simp only [P_snap]
        field_simp [ne_of_gt hα_pos]
        ring
      rw [heq, abs_div, abs_of_pos hα_pos, abs_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hα_pos)
    have hdist_le : euclidDist (P i) (P_snap i) ≤ Real.sqrt 2 / α := by
      unfold euclidDist
      have hsq : ((P i).1 - (P_snap i).1) ^ 2 + ((P i).2 - (P_snap i).2) ^ 2 ≤
          2 * (1 / α) ^ 2 := by
        have hx2 : ((P i).1 - (P_snap i).1) ^ 2 ≤ (1 / α) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
        have hy2 : ((P i).2 - (P_snap i).2) ^ 2 ≤ (1 / α) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
        linarith
      calc
        Real.sqrt (((P i).1 - (P_snap i).1) ^ 2 + ((P i).2 - (P_snap i).2) ^ 2)
            ≤ Real.sqrt (2 * (1 / α) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * Real.sqrt ((1 / α) ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * (1 / α) := by rw [Real.sqrt_sq (by positivity)]
        _ = Real.sqrt 2 / α := by ring
    have hopt_ge : 2 * S ≤ optTourLen P := two_mul_bboxSide_le_opt hn_pos P
    have hceil_le : 4 * Real.sqrt 2 * (n : ℝ) / ε ≤ (2 ^ k₀ : ℝ) :=
      le_trans (Nat.le_ceil _) hM_le
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hbound : Real.sqrt 2 / α ≤ ε * optTourLen P / (4 * (n : ℝ)) := by
      have h1 : Real.sqrt 2 / α = Real.sqrt 2 * S / (2 ^ k₀ : ℝ) := by
        simp only [α]
        field_simp [ne_of_gt hS_pos]
      rw [h1]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 4 * Real.sqrt 2 * (n : ℝ) ≤ ε * (2 ^ k₀ : ℝ) := by
        have h2' : 4 * Real.sqrt 2 * (n : ℝ) ≤ (2 ^ k₀ : ℝ) * ε := (div_le_iff₀ hε).mp hceil_le
        linarith
      calc
        Real.sqrt 2 * S * (4 * (n : ℝ)) = (4 * Real.sqrt 2 * (n : ℝ)) * S := by ring
        _ ≤ (ε * (2 ^ k₀ : ℝ)) * S := mul_le_mul_of_nonneg_right h2 (le_of_lt hS_pos)
        _ = (ε * S) * (2 ^ k₀ : ℝ) := by ring
        _ ≤ (ε * optTourLen P) * (2 ^ k₀ : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε)
    exact le_trans hdist_le hbound
  have hopt_diff : |optTourLen P_snap - optTourLen P| ≤ (ε / 2) * optTourLen P := by
    have hδ_nonneg : 0 ≤ ε * optTourLen P / (4 * (n : ℝ)) :=
      div_nonneg (mul_nonneg (le_of_lt hε) (optTourLen_nonneg P)) (by positivity)
    have hstab := optTourLen_perturb_bound hδ_nonneg (fun i => by
      rw [euclidDist_symm]; exact hmove i)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have heq : 2 * (n : ℝ) * (ε * optTourLen P / (4 * (n : ℝ))) = (ε / 2) * optTourLen P := by
      field_simp [hn_ne]
      ring
    linarith
  have hgrid_eq : P_grid = fun i =>
      (α * ((P_snap i).1 + (-bb.xmin)), α * ((P_snap i).2 + (-bb.ymin))) := by
    funext i
    simp only [P_grid, P_snap]
    ext <;> field_simp [ne_of_gt hα_pos] <;> ring
  refine ⟨k, α, P_grid, P_snap, hk_ge, h2k_bound, hα_pos, hgrid, hmove, hopt_diff, ?_, ?_, ?_⟩
  · intro σ
    rw [hgrid_eq]
    exact tourLen_affine α (le_of_lt hα_pos) (-bb.xmin, -bb.ymin) P_snap σ
  · rw [hgrid_eq]
    exact optTourLen_affine α (le_of_lt hα_pos) (-bb.xmin, -bb.ymin) P_snap
  · intro i j hne
    exact gridInstance_sep_ge_one hgrid hne

end PNP.Arora98MetricPerturbationCore
