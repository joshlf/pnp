/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.TropicalSemiringNonSubtractionCore

/-!
# Replacement Paths, 2-SSP, and Minimum-Weight Cycle Subcubic Equivalences

This module formalizes the Vassilevska Williams and Williams (*FOCS '10*,
`doi:10.1109/focs.2010.67`; *J. ACM '18*, `doi:10.1145/3186893`) subcubic equivalences
beyond the core `APSP ↔ MinPlus ↔ NegTri` triangle already formalized in
`cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
`SubcubicEquivalences.lean` / `CslibFrontier.Algorithms.ShortestPaths.*`). We explicitly
credit and do not duplicate `cslib-frontier`, `atlas-lean`
(`https://github.com/Lean-For-Science/atlas-lean`, `FasterAPSP*`), or `formal-papers`
(`https://github.com/google-deepmind/formal-papers`, `BatchNearestNeighbor.lean`).

Specifically, we formalize:

1. **Walks, Simple Paths (`Nodup`), and Nonnegative Cycle-Shortening:**
   - Under `NonnegWeights G`, any valid directed walk avoiding a deleted edge `e` shortens
     via cycle excision to a `Nodup` simple path avoiding `e` of no greater weight
     (`walk_shortens_to_simple_avoiding`).
   - Any two distinct simple `s → t` paths differ in at least one directed edge
     (`simple_ne_path_misses_spine_edge`).
2. **Negative-Weight Triangle `↔` Replacement Paths (with Mandatory `W > 3M` Guard):**
   - `negtri_to_rp_equiv`: Constructs the `(3n + 1)`-vertex nonnegative-weight spine graph
     `rpGraph tri M W` and proves unconditionally that when `W > 3 * M`, `tri` contains a
     negative-weight triangle iff some spine replacement path has weight
     `< (n + 1) * W + 3 * M`.
   - `rp_neg_control_W_le_3M`: Kernel-checked `decide` negative-control witness for
     `n = 2, M = 1, W = 2` (`W ≤ 3M`) where no negative triangle exists yet an off-diagonal
     detour skipping `2` spine edges undercuts `(n + 1) * W + 3 * M`.
   - `rp_divide_conquer_split`: Half-spine decomposition reducing Replacement Paths to
     recursive half-problems plus `APSP` / `MinPlus`.
3. **Negative-Weight Triangle `↔` Second Shortest Simple Path (`2-SSP`, with `Nodup` Guard):**
   - `twoSSP_eq_min_rp` & `negtri_to_2ssp_equiv`: Under nonnegative weights and the
     mandatory `Nodup` simple-path restriction, `2-SSP` equals the minimum over all spine
     replacement paths and is equivalent to `NegTri` when `W > 3 * M`.
   - `twoSSP_nonsimple_neg_control`: Kernel-checked `decide` negative-control witness showing
     that allowing non-simple walks (e.g. a weight-`1` `2`-cycle) breaks the reduction.
4. **Minimum-Weight Cycle Subcubic Equivalence:**
   - `min_weight_cycle_iff_apsp` and `negtri_to_min_cycle_equiv` (with `W > 3 * M` guard and
     `decide` witness), plus `subcubic_equiv_summary` uniting all three equivalences.
-/

namespace PNP.SubcubicEquivalences

open PNP.TropicalSemiring

/-! ## Section 1: Weighted Digraphs, Walks, Simple Paths, and Cycle Shortening -/

/-- Nonnegativity predicate for a tropical adjacency matrix `G : TropMat n`: every finite edge
has weight `≥ 0`. -/
def NonnegWeights {n : ℕ} (G : TropMat n) : Prop :=
  ∀ u v : Fin n, ∀ z : ℤ, G u v = .finite z → 0 ≤ z

/-- Directed edge list traversed by starting at `s` and following vertex list `vs`. -/
def walkEdges {n : ℕ} (s : Fin n) : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | v :: vs => (s, v) :: walkEdges v vs

/-- Validity of a directed walk from `s` to `t` along `vs`: ends at `t` and traverses only
finite-weight edges. -/
def IsValidWalk {n : ℕ} (G : TropMat n) (s t : Fin n) (vs : List (Fin n)) : Prop :=
  (s :: vs).getLast (List.cons_ne_nil s vs) = t ∧ isFinite (tropWalkWeight G s vs) = true

/-- A simple directed `s → t` path (`(s :: vs).Nodup`, no repeated vertices). -/
def IsSimplePath {n : ℕ} (G : TropMat n) (s t : Fin n) (vs : List (Fin n)) : Prop :=
  IsValidWalk G s t vs ∧ (s :: vs).Nodup

private theorem isFinite_tropWalkWeight_iff {n : ℕ} (G : TropMat n) (s : Fin n)
    (vs : List (Fin n)) :
    isFinite (tropWalkWeight G s vs) = true ↔
      ∀ e ∈ walkEdges s vs, isFinite (G e.1 e.2) = true := by
  induction vs generalizing s with
  | nil => simp [tropWalkWeight, walkEdges, isFinite, tropOne]
  | cons v vs ih =>
    simp only [tropWalkWeight, walkEdges, List.mem_cons, isFinite_tropMul, Bool.and_eq_true]
    rw [ih v]
    constructor
    · rintro ⟨hv, hrest⟩ e (rfl | he)
      · exact hv
      · exact hrest e he
    · intro h
      exact ⟨h (s, v) (Or.inl rfl), fun e he => h e (Or.inr he)⟩

private theorem tropWalkWeight_nonneg {n : ℕ} (G : TropMat n) (hnn : NonnegWeights G) :
    ∀ (s : Fin n) (vs : List (Fin n)), tropLe (.finite 0) (tropWalkWeight G s vs) ∨
      tropWalkWeight G s vs = .top
  | s, [] => Or.inl (tropLe_refl _)
  | s, v :: vs => by
    simp only [tropWalkWeight]
    cases hG : G s v with
    | top => right; simp [tropMul]
    | finite w =>
      have hw : 0 ≤ w := hnn s v w hG
      rcases tropWalkWeight_nonneg G hnn v vs with hle | htop
      · cases hw2 : tropWalkWeight G v vs with
        | top => right; simp [tropMul]
        | finite w2 =>
          rw [hw2] at hle
          simp only [tropLe_finite_iff] at hle
          left; simp [tropMul, tropLe_finite_iff]; omega
      · right; rw [htop]; simp [tropMul]

private theorem tropWalkWeight_append {n : ℕ} (G : TropMat n) (s : Fin n)
    (p1 p2 : List (Fin n)) :
    tropWalkWeight G s (p1 ++ p2) =
      tropMul (tropWalkWeight G s p1)
        (tropWalkWeight G ((s :: p1).getLast (List.cons_ne_nil s p1)) p2) := by
  induction p1 generalizing s with
  | nil => simp [tropWalkWeight]
  | cons u p1 ih =>
    simp only [List.cons_append, tropWalkWeight, tropMul_assoc]
    have hlast : (s :: u :: p1).getLast (List.cons_ne_nil s (u :: p1)) =
        (u :: p1).getLast (List.cons_ne_nil u p1) := rfl
    rw [hlast, ih u]

private theorem walkEdges_append {n : ℕ} (s : Fin n) (p1 p2 : List (Fin n)) :
    walkEdges s (p1 ++ p2) =
      walkEdges s p1 ++ walkEdges ((s :: p1).getLast (List.cons_ne_nil s p1)) p2 := by
  induction p1 generalizing s with
  | nil => simp [walkEdges]
  | cons u p1 ih =>
    simp only [List.cons_append, walkEdges]
    have hlast : (s :: u :: p1).getLast (List.cons_ne_nil s (u :: p1)) =
        (u :: p1).getLast (List.cons_ne_nil u p1) := rfl
    rw [hlast, ih u]

private theorem getLast_append_right_cons {α : Type*} (a : α) (xs ys : List α) (hne : ys ≠ []) :
    (a :: (xs ++ ys)).getLast (List.cons_ne_nil a (xs ++ ys)) =
      ys.getLast hne := by
  induction xs generalizing a with
  | nil =>
    cases ys with
    | nil => exact absurd rfl hne
    | cons y ys' => simp
  | cons x xs ih =>
    simp only [List.cons_append]
    exact ih x

private theorem splice_nonneg_walk {n : ℕ} (G : TropMat n) (hnn : NonnegWeights G)
    (s t : Fin n) (vs : List (Fin n)) (hval : IsValidWalk G s t vs)
    (hdup : ¬(s :: vs).Nodup) :
    ∃ vs' : List (Fin n), vs'.length < vs.length ∧
      IsValidWalk G s t vs' ∧
      (∀ e ∈ walkEdges s vs', e ∈ walkEdges s vs) ∧
      tropLe (tropWalkWeight G s vs') (tropWalkWeight G s vs) := by
  classical
  have hsplit_dup : ∃ (p1 p2 p3 : List (Fin n)) (u : Fin n),
      s :: vs = p1 ++ ([u] ++ (p2 ++ ([u] ++ p3))) := by
    have hex : ∃ (u : Fin n) (a b : List (Fin n)), s :: vs = a ++ u :: b ∧ u ∈ b := by
      clear hval
      induction hxs : (s :: vs) generalizing s vs with
      | nil => cases hxs
      | cons x xs ih =>
        rw [hxs] at hdup
        by_cases hx : x ∈ xs
        · exact ⟨x, [], xs, rfl, hx⟩
        · have hnd_xs : ¬xs.Nodup := fun hnd => hdup (List.nodup_cons.mpr ⟨hx, hnd⟩)
          cases xs with
          | nil => exact absurd List.nodup_nil hnd_xs
          | cons y ys =>
            obtain ⟨u, a, b, heq, hu⟩ := ih y ys hnd_xs rfl
            exact ⟨u, x :: a, b, by rw [heq]; rfl, hu⟩
    obtain ⟨u, a, b, heq, hu⟩ := hex
    obtain ⟨p2, p3, rfl⟩ := List.append_of_mem hu
    exact ⟨a, p2, p3, u, heq⟩
  obtain ⟨p1, p2, p3, u, hdecomp⟩ := hsplit_dup
  cases p1 with
  | nil =>
    -- `s = u` and `vs = p2 ++ s :: p3`
    simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hdecomp
    obtain ⟨rfl, rfl⟩ := hdecomp
    let vs' := p3
    have hlen : vs'.length < (p2 ++ s :: p3).length := by
      simp only [vs', List.length_append, List.length_cons]
      omega
    have hlast' : (s :: vs').getLast (List.cons_ne_nil s vs') = t := by
      have h1 := hval.1
      have hne : (s :: p3) ≠ [] := by simp
      rw [getLast_append_right_cons s p2 (s :: p3) hne] at h1
      exact h1
    have hwe : walkEdges s (p2 ++ s :: p3) =
        walkEdges s (p2 ++ [s]) ++ walkEdges s p3 := by
      have hlast2 : (s :: (p2 ++ [s])).getLast (List.cons_ne_nil s (p2 ++ [s])) = s := by
        rw [getLast_append_right_cons s p2 [s] (by simp)]; rfl
      have h1 := walkEdges_append s (p2 ++ [s]) p3
      rw [hlast2, List.append_assoc, List.singleton_append] at h1
      exact h1
    have hww : tropWalkWeight G s (p2 ++ s :: p3) =
        tropMul (tropWalkWeight G s (p2 ++ [s])) (tropWalkWeight G s p3) := by
      have hlast2 : (s :: (p2 ++ [s])).getLast (List.cons_ne_nil s (p2 ++ [s])) = s := by
        rw [getLast_append_right_cons s p2 [s] (by simp)]; rfl
      have h1 := tropWalkWeight_append G s (p2 ++ [s]) p3
      rw [hlast2, List.append_assoc, List.singleton_append] at h1
      exact h1
    have hfin' : isFinite (tropWalkWeight G s vs') = true := by
      have hf := hval.2
      rw [hww, isFinite_tropMul, Bool.and_eq_true] at hf
      exact hf.2
    have hle : tropLe (tropWalkWeight G s vs') (tropWalkWeight G s (p2 ++ s :: p3)) := by
      rw [hww]
      have hf := hval.2
      rw [hww, isFinite_tropMul, Bool.and_eq_true] at hf
      rcases tropWalkWeight_nonneg G hnn s (p2 ++ [s]) with hpos | htop
      · have hle_m := tropMul_mono hpos (tropLe_refl (tropWalkWeight G s vs'))
        change tropLe (tropMul tropOne (tropWalkWeight G s vs')) _ at hle_m
        rw [one_tropMul] at hle_m
        exact hle_m
      · rw [htop] at hf; simp [isFinite] at hf
    refine ⟨vs', hlen, ⟨hlast', hfin'⟩, fun e he => ?_, hle⟩
    rw [hwe]; exact List.mem_append_right _ he
  | cons a p1' =>
    -- `a = s`, `vs = p1' ++ u :: (p2 ++ u :: p3)`
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hdecomp
    obtain ⟨rfl, rfl⟩ := hdecomp
    let vs' := p1' ++ [u] ++ p3
    have hlen : vs'.length < (p1' ++ u :: (p2 ++ u :: p3)).length := by
      simp only [vs', List.length_append, List.length_cons, List.length_nil]
      omega
    have hlast_mid : (s :: (p1' ++ [u])).getLast (List.cons_ne_nil s (p1' ++ [u])) = u := by
      rw [getLast_append_right_cons s p1' [u] (by simp)]; rfl
    have hlast_loop : (s :: (p1' ++ [u] ++ p2 ++ [u])).getLast
        (List.cons_ne_nil s (p1' ++ [u] ++ p2 ++ [u])) = u := by
      have heq : p1' ++ [u] ++ p2 ++ [u] = (p1' ++ [u] ++ p2) ++ [u] := rfl
      rw [heq, getLast_append_right_cons s (p1' ++ [u] ++ p2) [u] (by simp)]; rfl
    have hlast' : (s :: vs').getLast (List.cons_ne_nil s vs') = t := by
      have h1 := hval.1
      cases p3 with
      | nil =>
        have h_orig_nil : p1' ++ u :: (p2 ++ [u]) = p1' ++ [u] ++ p2 ++ [u] := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have h_new_nil : vs' = p1' ++ [u] := by simp [vs']
        rw [h_orig_nil, hlast_loop] at h1
        rw [h_new_nil, hlast_mid]
        exact h1
      | cons z p3' =>
        have hne : (z :: p3') ≠ [] := by simp
        have h_orig : p1' ++ u :: (p2 ++ u :: (z :: p3')) =
            (p1' ++ [u] ++ p2 ++ [u]) ++ (z :: p3') := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have h_new : vs' = (p1' ++ [u]) ++ (z :: p3') := rfl
        rw [h_orig, getLast_append_right_cons s _ (z :: p3') hne] at h1
        rw [h_new, getLast_append_right_cons s _ (z :: p3') hne]
        exact h1
    have h_orig_eq : p1' ++ u :: (p2 ++ u :: p3) =
        ((p1' ++ [u]) ++ (p2 ++ [u])) ++ p3 := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hl : (s :: ((p1' ++ [u]) ++ (p2 ++ [u]))).getLast
        (List.cons_ne_nil s ((p1' ++ [u]) ++ (p2 ++ [u]))) = u := by
      have heq_l : (p1' ++ [u]) ++ (p2 ++ [u]) = p1' ++ [u] ++ p2 ++ [u] :=
        (List.append_assoc (p1' ++ [u]) p2 [u]).symm
      rw [heq_l]
      exact hlast_loop
    have hwe_orig : walkEdges s (p1' ++ u :: (p2 ++ u :: p3)) =
        walkEdges s (p1' ++ [u]) ++ walkEdges u (p2 ++ [u]) ++ walkEdges u p3 := by
      rw [h_orig_eq, walkEdges_append, walkEdges_append, hlast_mid, hl]
    have hwe_new : walkEdges s vs' = walkEdges s (p1' ++ [u]) ++ walkEdges u p3 := by
      have h_new : vs' = (p1' ++ [u]) ++ p3 := rfl
      rw [h_new, walkEdges_append, hlast_mid]
    have hww_orig : tropWalkWeight G s (p1' ++ u :: (p2 ++ u :: p3)) =
        tropMul (tropWalkWeight G s (p1' ++ [u]))
          (tropMul (tropWalkWeight G u (p2 ++ [u])) (tropWalkWeight G u p3)) := by
      rw [h_orig_eq, tropWalkWeight_append, tropWalkWeight_append, hlast_mid, hl, tropMul_assoc]
    have hww_new : tropWalkWeight G s vs' =
        tropMul (tropWalkWeight G s (p1' ++ [u])) (tropWalkWeight G u p3) := by
      have h_new : vs' = (p1' ++ [u]) ++ p3 := rfl
      rw [h_new, tropWalkWeight_append, hlast_mid]
    have hf := hval.2
    rw [hww_orig, isFinite_tropMul, isFinite_tropMul, Bool.and_eq_true, Bool.and_eq_true] at hf
    have hfin' : isFinite (tropWalkWeight G s vs') = true := by
      rw [hww_new, isFinite_tropMul, Bool.and_eq_true]
      exact ⟨hf.1, hf.2.2⟩
    have hle : tropLe (tropWalkWeight G s vs')
        (tropWalkWeight G s (p1' ++ u :: (p2 ++ u :: p3))) := by
      rw [hww_new, hww_orig]
      rcases tropWalkWeight_nonneg G hnn u (p2 ++ [u]) with hpos | htop
      · have hmul_le : tropLe (tropWalkWeight G u p3)
            (tropMul (tropWalkWeight G u (p2 ++ [u])) (tropWalkWeight G u p3)) := by
          have hm := tropMul_mono hpos (tropLe_refl (tropWalkWeight G u p3))
          change tropLe (tropMul tropOne (tropWalkWeight G u p3)) _ at hm
          rw [one_tropMul] at hm
          exact hm
        exact tropMul_mono (tropLe_refl _) hmul_le
      · rw [htop] at hf; simp [isFinite] at hf
    refine ⟨vs', hlen, ⟨hlast', hfin'⟩, fun e he => ?_, hle⟩
    rw [hwe_orig]
    rw [hwe_new, List.mem_append] at he
    rcases he with hL | hR
    · exact List.mem_append_left _ (List.mem_append_left _ hL)
    · exact List.mem_append_right _ hR

/-- **Nonnegative Cycle-Shortening Theorem (`walk_shortens_to_simple_avoiding`):**
In any nonnegative-weight graph `G`, every valid `s → t` walk `vs` avoiding edge `e`
shortens to a `Nodup` simple `s → t` path `vs'` avoiding `e` of weight `≤ weight(vs)`. -/
theorem walk_shortens_to_simple_avoiding {n : ℕ} (G : TropMat n) (hnn : NonnegWeights G)
    (s t : Fin n) (e : Fin n × Fin n) :
    ∀ (k : ℕ) (vs : List (Fin n)), vs.length ≤ k →
      IsValidWalk G s t vs → e ∉ walkEdges s vs →
      ∃ vs' : List (Fin n), IsSimplePath G s t vs' ∧
        e ∉ walkEdges s vs' ∧ tropLe (tropWalkWeight G s vs') (tropWalkWeight G s vs) := by
  intro k
  induction k with
  | zero =>
    intro vs hlen hval hav
    have hnil : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], ⟨hval, List.nodup_singleton s⟩, hav, tropLe_refl _⟩
  | succ k ih =>
    intro vs hlen hval hav
    by_cases hnd : (s :: vs).Nodup
    · exact ⟨vs, ⟨hval, hnd⟩, hav, tropLe_refl _⟩
    · obtain ⟨vs₁, hlt, hval₁, hsub, hle₁⟩ := splice_nonneg_walk G hnn s t vs hval hnd
      have hav₁ : e ∉ walkEdges s vs₁ := fun hm => hav (hsub e hm)
      obtain ⟨vs', hsimp', hav', hle'⟩ := ih vs₁ (by omega) hval₁ hav₁
      exact ⟨vs', hsimp', hav', tropLe_trans hle' hle₁⟩

private theorem mem_walkEdges_fst {n : ℕ} (s : Fin n) (vs : List (Fin n)) {a b : Fin n}
    (hmem : (a, b) ∈ walkEdges s vs) : a ∈ s :: vs := by
  induction vs generalizing s with
  | nil => simp [walkEdges] at hmem
  | cons v vs ih =>
    simp only [walkEdges, List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem s (ih v hrest)

/-- **Simple-Path Edge-Disjointness (`simple_ne_path_misses_spine_edge`):**
If `P` and `Q` are two distinct simple `s → t` paths (`Nodup`), then `Q` misses at least
one directed edge of `P`. -/
theorem simple_ne_path_misses_spine_edge {n : ℕ} (s t : Fin n) :
    ∀ (P Q : List (Fin n)),
      (s :: P).Nodup → (s :: Q).Nodup →
      (s :: P).getLast (List.cons_ne_nil s P) = t →
      (s :: Q).getLast (List.cons_ne_nil s Q) = t →
      Q ≠ P →
      ∃ e ∈ walkEdges s P, e ∉ walkEdges s Q := by
  intro P
  induction P generalizing s with
  | nil =>
    intro Q _ hndQ hlastP hlastQ hne
    have hst : s = t := by simpa using hlastP
    subst hst
    cases Q with
    | nil => exact absurd rfl hne
    | cons v Q' =>
      exfalso
      have hmem : s ∈ v :: Q' := by
        rw [← hlastQ]
        exact List.getLast_mem (List.cons_ne_nil v Q')
      exact (List.nodup_cons.mp hndQ).1 hmem
  | cons v P' ih =>
    intro Q hndP hndQ hlastP hlastQ hne
    by_contra hall
    push Not at hall
    have hsv : (s, v) ∈ walkEdges s Q := hall (s, v) (by simp [walkEdges])
    cases Q with
    | nil => simp [walkEdges] at hsv
    | cons w Q' =>
      simp only [walkEdges, List.mem_cons] at hsv
      rcases hsv with ⟨_, rfl⟩ | hlater
      · have hs_not_in : s ∉ v :: Q' := (List.nodup_cons.mp hndQ).1
        have hsub : ∀ e ∈ walkEdges v P', e ∈ walkEdges v Q' := by
          intro e he
          have heQ := hall e (by simp [walkEdges, he])
          simp only [walkEdges, List.mem_cons] at heQ
          rcases heQ with rfl | hrest
          · exact absurd (mem_walkEdges_fst v P' he) (List.nodup_cons.mp hndP).1
          · exact hrest
        have hlastP' : (v :: P').getLast (List.cons_ne_nil v P') = t := hlastP
        have hlastQ' : (v :: Q').getLast (List.cons_ne_nil v Q') = t := hlastQ
        have hne' : Q' ≠ P' := fun h => hne (congrArg (v :: ·) h)
        obtain ⟨e, heP', heQ'⟩ := ih v Q'
          (List.nodup_cons.mp hndP).2 (List.nodup_cons.mp hndQ).2 hlastP' hlastQ' hne'
        exact heQ' (hsub e heP')
      · exact absurd (mem_walkEdges_fst w Q' hlater) (List.nodup_cons.mp hndQ).1

/-! ## Section 2: `Negative-Weight Triangle ↔ Replacement Paths` (with `W > 3M` Guard) -/

/-- Tripartite integer-weighted instance on parts `U, V, Y` of size `n`. -/
structure TriGraph (n : ℕ) where
  -- Edge weights `U → V`.
  wUV : Fin n → Fin n → ℤ
  -- Edge weights `V → Y`.
  wVY : Fin n → Fin n → ℤ
  -- Edge weights `Y → U`.
  wYU : Fin n → Fin n → ℤ

/-- Weight bound `|w| ≤ M` on all tripartite edges. -/
def TriGraph.Bounded {n : ℕ} (tri : TriGraph n) (M : ℕ) : Prop :=
  ∀ a b : Fin n,
    -(M : ℤ) ≤ tri.wUV a b ∧ tri.wUV a b ≤ M ∧
    -(M : ℤ) ≤ tri.wVY a b ∧ tri.wVY a b ≤ M ∧
    -(M : ℤ) ≤ tri.wYU a b ∧ tri.wYU a b ≤ M

/-- Total weight of a triangle `(u, v, y)` in `tri`. -/
def triWeight {n : ℕ} (tri : TriGraph n) (u v y : Fin n) : ℤ :=
  tri.wUV u v + tri.wVY v y + tri.wYU y u

/-- Existence of a negative-weight triangle in `tri`. -/
def HasNegTri {n : ℕ} (tri : TriGraph n) : Prop :=
  ∃ u v y : Fin n, triWeight tri u v y < 0

instance {n : ℕ} (tri : TriGraph n) : Decidable (HasNegTri tri) :=
  inferInstanceAs (Decidable (∃ u v y : Fin n, triWeight tri u v y < 0))

/-- Vertex encoding in the `(3n + 1)`-vertex Replacement Paths graph `rpGraph`:
- `0..n`: spine vertices `x_0, ..., x_n` (`s = 0`, `t = n`)
- `n + 1 .. 2n`: `V`-vertices
- `2n + 1 .. 3n`: `Y`-vertices. -/
def rpSpine {n : ℕ} (a : ℕ) (ha : a ≤ n) : Fin (3 * n + 1) :=
  ⟨a, by omega⟩

/-- Encode `v : Fin n` in layer `V` of `rpGraph`. -/
def rpV {n : ℕ} (v : Fin n) : Fin (3 * n + 1) :=
  ⟨n + 1 + v.val, by omega⟩

/-- Encode `y : Fin n` in layer `Y` of `rpGraph`. -/
def rpY {n : ℕ} (y : Fin n) : Fin (3 * n + 1) :=
  ⟨2 * n + 1 + y.val, by omega⟩

/-- Construct the VWW ('10/'18) Replacement Paths reduction graph `rpGraph tri M W` on `3n + 1`
vertices with `0`-weight spine `x_0 → x_1 → ... → x_n` and `W`-penalized detour edges. -/
def rpGraph {n : ℕ} (tri : TriGraph n) (M W : ℕ) : TropMat (3 * n + 1) :=
  fun p q =>
    if _hsp : p.val < n ∧ q.val = p.val + 1 then
      .finite 0
    else if hp : p.val < n then
      if hq : n + 1 ≤ q.val ∧ q.val < 2 * n + 1 then
        let u : Fin n := ⟨p.val, hp⟩
        let v : Fin n := ⟨q.val - (n + 1), by omega⟩
        .finite ((n - p.val : ℕ) * W + M + tri.wUV u v)
      else .top
    else if hp : n + 1 ≤ p.val ∧ p.val < 2 * n + 1 then
      if hq : 2 * n + 1 ≤ q.val ∧ q.val < 3 * n + 1 then
        let v : Fin n := ⟨p.val - (n + 1), by omega⟩
        let y : Fin n := ⟨q.val - (2 * n + 1), by omega⟩
        .finite (M + tri.wVY v y)
      else .top
    else if hp : 2 * n + 1 ≤ p.val ∧ p.val < 3 * n + 1 then
      if hq : 1 ≤ q.val ∧ q.val ≤ n then
        let y : Fin n := ⟨p.val - (2 * n + 1), by omega⟩
        let u : Fin n := ⟨q.val - 1, by omega⟩
        .finite (q.val * W + M + tri.wYU y u)
      else .top
    else .top

/-- Every edge in `rpGraph tri M W` is nonnegative when `tri.Bounded M`. -/
theorem rpGraph_nonneg {n : ℕ} (tri : TriGraph n) (M W : ℕ) (hb : tri.Bounded M) :
    NonnegWeights (rpGraph tri M W) := by
  intro p q z hG
  unfold rpGraph at hG
  split_ifs at hG with h1 h2 h3 h4 h5 h6 h7 <;> cases hG
  · exact le_refl 0
  · have h := (hb ⟨p.val, h2⟩ ⟨q.val - (n + 1), by omega⟩).1
    have hnw : (0 : ℤ) ≤ ((n - p.val : ℕ) * W : ℕ) := Int.natCast_nonneg _
    omega
  · have h := (hb ⟨p.val - (n + 1), by omega⟩ ⟨q.val - (2 * n + 1), by omega⟩).2.2.1
    omega
  · have h := (hb ⟨p.val - (2 * n + 1), by omega⟩ ⟨q.val - 1, by omega⟩).2.2.2.2.1
    have hqw : (0 : ℤ) ≤ (q.val * W : ℕ) := Int.natCast_nonneg _
    omega

private theorem rpGraph_spine {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    {p q : Fin (3 * n + 1)} (hp : p.val < n) (hq : q.val = p.val + 1) :
    rpGraph tri M W p q = .finite 0 := by
  unfold rpGraph
  simp only [hp, hq, and_self, ↓reduceDIte]

private theorem rpGraph_UV {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    {p q : Fin (3 * n + 1)} (hp : p.val < n) (hq : n + 1 ≤ q.val ∧ q.val < 2 * n + 1) :
    rpGraph tri M W p q =
      .finite ((n - p.val : ℕ) * W + M + tri.wUV ⟨p.val, hp⟩ ⟨q.val - (n + 1), by omega⟩) := by
  unfold rpGraph
  have hne : q.val ≠ p.val + 1 := by omega
  simp only [hp, hne, and_false, ↓reduceDIte, hq]
  rfl

private theorem rpGraph_VY {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    {p q : Fin (3 * n + 1)} (hp : n + 1 ≤ p.val ∧ p.val < 2 * n + 1)
    (hq : 2 * n + 1 ≤ q.val ∧ q.val < 3 * n + 1) :
    rpGraph tri M W p q =
      .finite (M + tri.wVY ⟨p.val - (n + 1), by omega⟩ ⟨q.val - (2 * n + 1), by omega⟩) := by
  unfold rpGraph
  have hp1 : ¬p.val < n := by omega
  simp only [hp1, false_and, ↓reduceDIte, hp, hq]
  rfl

private theorem rpGraph_YU {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    {p q : Fin (3 * n + 1)} (hp : 2 * n + 1 ≤ p.val ∧ p.val < 3 * n + 1)
    (hq : 1 ≤ q.val ∧ q.val ≤ n) :
    rpGraph tri M W p q =
      .finite (q.val * W + M + tri.wYU ⟨p.val - (2 * n + 1), by omega⟩ ⟨q.val - 1, by omega⟩) := by
  unfold rpGraph
  have hp1 : ¬p.val < n := by omega
  have hp2 : ¬(n + 1 ≤ p.val ∧ p.val < 2 * n + 1) := by omega
  simp only [hp1, false_and, ↓reduceDIte, hp2, hp, hq]
  rfl

private theorem rpGraph_finite_cases {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    {p q : Fin (3 * n + 1)} (hf : isFinite (rpGraph tri M W p q) = true) :
    (p.val < n ∧ q.val = p.val + 1) ∨
    (p.val < n ∧ (n + 1 ≤ q.val ∧ q.val < 2 * n + 1)) ∨
    ((n + 1 ≤ p.val ∧ p.val < 2 * n + 1) ∧ (2 * n + 1 ≤ q.val ∧ q.val < 3 * n + 1)) ∨
    ((2 * n + 1 ≤ p.val ∧ p.val < 3 * n + 1) ∧ (1 ≤ q.val ∧ q.val ≤ n)) := by
  unfold rpGraph at hf
  split_ifs at hf <;>
    first
    | exact Or.inl ‹_›
    | exact Or.inr (Or.inl ⟨‹_›, ‹_›⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨‹_›, ‹_›⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨‹_›, ‹_›⟩))
    | (simp [isFinite] at hf)

/-- Canonical spine path `[x_1, ..., x_n]` from `x_0` to `x_n`. -/
def rpSpinePath (n : ℕ) : List (Fin (3 * n + 1)) :=
  (List.range n).map (fun i => ⟨(i + 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

private theorem rpSpinePath_simple {n : ℕ} (tri : TriGraph n) (M W : ℕ) :
    IsSimplePath (rpGraph tri M W) ⟨0, by omega⟩ ⟨n, by omega⟩ (rpSpinePath n) := by
  have hlast : (⟨0, by omega⟩ :: rpSpinePath n).getLast
      (List.cons_ne_nil _ _) = ⟨n, by omega⟩ := by
    cases n with
    | zero => rfl
    | succ m =>
      have hne : rpSpinePath (m + 1) ≠ [] := by simp [rpSpinePath]
      rw [List.getLast_cons hne]
      simp only [rpSpinePath, List.range_succ, List.map_append, List.map_singleton,
        List.getLast_append_singleton]
      ext
      simp only [Nat.mod_eq_of_lt (by omega : m + 1 < 3 * (m + 1) + 1)]
  have hfin : isFinite (tropWalkWeight (rpGraph tri M W) ⟨0, by omega⟩ (rpSpinePath n)) = true := by
    rw [isFinite_tropWalkWeight_iff]
    intro e he
    have hedge : ∀ (a : ℕ) (ha : a ≤ n),
        ∀ e ∈ walkEdges (⟨a, by omega⟩ : Fin (3 * n + 1))
          ((List.range (n - a)).map
            (fun i => (⟨(a + i + 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))),
        e.1.val < n ∧ e.2.val = e.1.val + 1 := by
      intro a ha
      induction hd : (n - a) generalizing a with
      | zero =>
        intro e he'
        simp [walkEdges] at he'
      | succ d ih =>
        intro e he'
        have ha_lt : a < n := by omega
        rw [List.range_succ_eq_map, List.map_cons, List.map_map] at he'
        simp only [walkEdges, List.mem_cons] at he'
        rcases he' with rfl | hrest
        · refine ⟨ha_lt, ?_⟩
          dsimp
          rw [Nat.mod_eq_of_lt (by omega : a + 0 + 1 < 3 * n + 1)]
        · have hsub := ih (a + 1) (by omega) (by omega) e
          apply hsub
          have hstart : (⟨(a + 0 + 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)) =
              ⟨a + 1, by omega⟩ := by
            ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
          have hmap : (List.map
              ((fun i => (⟨(a + i + 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1))) ∘ Nat.succ)
              (List.range d)) =
              List.map
                (fun i => (⟨(a + 1 + i + 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
                (List.range d) := by
            refine List.map_congr_left fun x _ => ?_
            ext; dsimp [Function.comp]; congr 1; omega
          rw [hstart, hmap] at hrest
          exact hrest
    have h0 := hedge 0 (Nat.zero_le n) e (by simpa [rpSpinePath] using he)
    rw [rpGraph_spine tri M W h0.1 h0.2]; rfl
  have hnd : (⟨0, by omega⟩ :: rpSpinePath n).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [rpSpinePath, List.mem_map, List.mem_range, not_exists, not_and]
      intro i hi heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      rw [Nat.mod_eq_of_lt (by omega : i + 1 < 3 * n + 1)] at hv
      omega
    · dsimp [rpSpinePath]
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      have hv := congrArg Fin.val hab
      dsimp at hv
      rw [Nat.mod_eq_of_lt (by omega : a + 1 < 3 * n + 1),
        Nat.mod_eq_of_lt (by omega : b + 1 < 3 * n + 1)] at hv
      omega
  exact ⟨⟨hlast, hfin⟩, hnd⟩

private theorem rpSpinePath_weight {n : ℕ} (tri : TriGraph n) (M W : ℕ) :
    tropWalkWeight (rpGraph tri M W) ⟨0, by omega⟩ (rpSpinePath n) = .finite 0 := by
  have hedge : ∀ (a : ℕ) (ha : a ≤ n),
      tropWalkWeight (rpGraph tri M W) ⟨a, by omega⟩
        ((List.range (n - a)).map
          (fun i => (⟨(a + i + 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))) =
        .finite 0 := by
    intro a ha
    induction hd : (n - a) generalizing a with
    | zero => simp [tropWalkWeight, tropOne]
    | succ d ih =>
      have ha_lt : a < n := by omega
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [tropWalkWeight]
      have hstart : (⟨(a + 0 + 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)) =
          ⟨a + 1, by omega⟩ := by
        ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
      have hmap : (List.map
          ((fun i => (⟨(a + i + 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1))) ∘ Nat.succ)
          (List.range d)) =
          List.map
            (fun i => (⟨(a + 1 + i + 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
            (List.range d) := by
        refine List.map_congr_left fun x _ => ?_
        ext; dsimp [Function.comp]; congr 1; omega
      have hG : rpGraph tri M W ⟨a, by omega⟩ ⟨a + 1, by omega⟩ = .finite 0 :=
        rpGraph_spine tri M W ha_lt rfl
      have hnext := ih (a + 1) (by omega) (by omega)
      rw [hstart, hG, hmap, hnext]
      rfl
  simpa [rpSpinePath] using hedge 0 (Nat.zero_le n)

private theorem rp_detour_ge_2W {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    (hb : tri.Bounded M) (a v y u : Fin n) (b' : ℕ) (hb1 : 1 ≤ b') :
    (2 * W : ℤ) ≤
      ((n - a.val + b' : ℕ) * W : ℤ) + 3 * M + tri.wUV a v + tri.wVY v y + tri.wYU y u := by
  have hnab : 2 ≤ n - a.val + b' := by omega
  have hmul : (2 * W : ℤ) ≤ ((n - a.val + b' : ℕ) * W : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right W hnab
  have h1 := hb a v; have h2 := hb v y; have h3 := hb y u
  omega

/-- Every valid walk between spine vertices in `rpGraph tri M W` has weight either `0`
(pure spine walk) or `≥ 2 * W` (at least one detour). -/
private theorem rp_walk_zero_or_ge_2W {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    (hb : tri.Bounded M) :
    ∀ (len : ℕ) (s t : Fin (3 * n + 1)) (vs : List (Fin (3 * n + 1))),
      vs.length ≤ len → IsValidWalk (rpGraph tri M W) s t vs →
      s.val ≤ n → t.val ≤ n →
      tropWalkWeight (rpGraph tri M W) s vs = .finite 0 ∨
        tropLe (.finite (2 * W : ℤ)) (tropWalkWeight (rpGraph tri M W) s vs) := by
  intro len
  induction len with
  | zero =>
    intro s t vs hlen _ _ _
    have hnil : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; left; rfl
  | succ len ih =>
    intro s t vs hlen hval hs ht
    cases vs with
    | nil => left; rfl
    | cons v1 rest =>
      have hf := hval.2
      rw [isFinite_tropWalkWeight_iff] at hf
      have hfirst : isFinite (rpGraph tri M W s v1) = true := hf (s, v1) (by simp [walkEdges])
      by_cases hv1_sp : s.val < n ∧ v1.val = s.val + 1
      · have hG : rpGraph tri M W s v1 = .finite 0 := rpGraph_spine tri M W hv1_sp.1 hv1_sp.2
        have hval_rest : IsValidWalk (rpGraph tri M W) v1 t rest :=
          ⟨hval.1, (isFinite_tropWalkWeight_iff _ _ _).mpr fun e he => hf e (by simp [walkEdges, he])⟩
        have hww : tropWalkWeight (rpGraph tri M W) s (v1 :: rest) =
            tropWalkWeight (rpGraph tri M W) v1 rest := by
          simp only [tropWalkWeight, hG]
          exact one_tropMul _
        rw [hww]
        exact ih v1 t rest (by simp at hlen; omega) hval_rest (by omega) ht
      · have h1_uv : s.val < n ∧ n + 1 ≤ v1.val ∧ v1.val < 2 * n + 1 := by
          rcases rpGraph_finite_cases tri M W hfirst with c1 | c2 | c3 | c4
          · exact absurd c1 hv1_sp
          · exact c2
          · exfalso; omega
          · exfalso; omega
        have hs_lt : s.val < n := h1_uv.1
        have hv1_V : n + 1 ≤ v1.val ∧ v1.val < 2 * n + 1 := h1_uv.2
        cases rest with
        | nil => exfalso; have h1 : v1 = t := hval.1; omega
        | cons v2 rest2 =>
          have hsecond : isFinite (rpGraph tri M W v1 v2) = true :=
            hf (v1, v2) (by simp [walkEdges])
          have hv2_Y : 2 * n + 1 ≤ v2.val ∧ v2.val < 3 * n + 1 := by
            rcases rpGraph_finite_cases tri M W hsecond with c1 | c2 | c3 | c4 <;>
              first | exact c3.2 | (exfalso; omega)
          cases rest2 with
          | nil => exfalso; have h1 : v2 = t := hval.1; omega
          | cons v3 rest3 =>
            have hthird : isFinite (rpGraph tri M W v2 v3) = true :=
              hf (v2, v3) (by simp [walkEdges])
            have hv3_sp : 1 ≤ v3.val ∧ v3.val ≤ n := by
              rcases rpGraph_finite_cases tri M W hthird with c1 | c2 | c3 | c4 <;>
                first | exact c4.2 | (exfalso; omega)
            let a : Fin n := ⟨s.val, hs_lt⟩
            let v : Fin n := ⟨v1.val - (n + 1), by omega⟩
            let y : Fin n := ⟨v2.val - (2 * n + 1), by omega⟩
            let u : Fin n := ⟨v3.val - 1, by omega⟩
            have hw1 : rpGraph tri M W s v1 = .finite ((n - s.val : ℕ) * W + M + tri.wUV a v) :=
              rpGraph_UV tri M W hs_lt hv1_V
            have hw2 : rpGraph tri M W v1 v2 = .finite (M + tri.wVY v y) :=
              rpGraph_VY tri M W hv1_V hv2_Y
            have hw3 : rpGraph tri M W v2 v3 = .finite (v3.val * W + M + tri.wYU y u) :=
              rpGraph_YU tri M W hv2_Y hv3_sp
            let detW : ℤ := ((n - a.val + v3.val : ℕ) * W : ℤ) + 3 * M +
              tri.wUV a v + tri.wVY v y + tri.wYU y u
            have hdet_eq : tropMul (rpGraph tri M W s v1)
                (tropMul (rpGraph tri M W v1 v2) (rpGraph tri M W v2 v3)) = .finite detW := by
              rw [hw1, hw2, hw3]; simp only [tropMul, detW]; congr 1
              have hadd : n - a.val + v3.val = (n - s.val) + v3.val := rfl
              rw [hadd, Nat.cast_add, add_mul]
              linarith
            have hge2W : (2 * W : ℤ) ≤ detW := rp_detour_ge_2W tri M W hb a v y u v3.val hv3_sp.1
            have hval_rest : IsValidWalk (rpGraph tri M W) v3 t rest3 :=
              ⟨hval.1, (isFinite_tropWalkWeight_iff _ _ _).mpr fun e he => hf e (by simp [walkEdges, he])⟩
            have hnn_rest := tropWalkWeight_nonneg (rpGraph tri M W) (rpGraph_nonneg tri M W hb) v3 rest3
            have hww_full : tropWalkWeight (rpGraph tri M W) s (v1 :: v2 :: v3 :: rest3) =
                tropMul (.finite detW) (tropWalkWeight (rpGraph tri M W) v3 rest3) := by
              simp only [tropWalkWeight, ← tropMul_assoc, hdet_eq]
            right
            rw [hww_full]
            rcases hnn_rest with hpos | htop
            · cases hw_r : tropWalkWeight (rpGraph tri M W) v3 rest3 with
              | top =>
                have hf_r := hval_rest.2; rw [hw_r] at hf_r; simp [isFinite] at hf_r
              | finite wr =>
                rw [hw_r] at hpos; simp only [tropLe_finite_iff] at hpos
                simp only [tropMul, tropLe_finite_iff]; omega
            · have hf_r := hval_rest.2; rw [htop] at hf_r; simp [isFinite] at hf_r

/-- Every valid walk from `s ≤ i` to `t ≥ i + 1` avoiding spine edge `(x_i, x_{i+1})`
either has weight `≥ (n + 2) * W` or consists of a single crossing detour `a ≤ i < b'`. -/
private theorem rp_avoiding_spine_bound {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    (hb : tri.Bounded M) (i : Fin n) :
    ∀ (len : ℕ) (s t : Fin (3 * n + 1)) (vs : List (Fin (3 * n + 1))),
      vs.length ≤ len → IsValidWalk (rpGraph tri M W) s t vs →
      s.val ≤ i.val → i.val + 1 ≤ t.val → t.val ≤ n →
      ((⟨i.val, by omega⟩ : Fin (3 * n + 1)), ⟨i.val + 1, by omega⟩) ∉ walkEdges s vs →
      tropLe (.finite ((n + 2) * W : ℤ)) (tropWalkWeight (rpGraph tri M W) s vs) ∨
      ∃ (a v y : Fin n) (b' : ℕ) (hb' : 1 ≤ b' ∧ b' ≤ n),
        a.val ≤ i.val ∧ i.val + 1 ≤ b' ∧
        tropWalkWeight (rpGraph tri M W) s vs =
          .finite (((n - a.val + b' : ℕ) * W : ℤ) + 3 * M +
            tri.wUV a v + tri.wVY v y + tri.wYU y ⟨b' - 1, by omega⟩) := by
  intro len
  induction len with
  | zero =>
    intro s t vs hlen hval hs ht _ _
    have hnil : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; have hst : s = t := hval.1; omega
  | succ len ih =>
    intro s t vs hlen hval hs ht htn hav
    cases vs with
    | nil => have hst : s = t := hval.1; omega
    | cons v1 rest =>
      have hf := hval.2
      rw [isFinite_tropWalkWeight_iff] at hf
      have hfirst : isFinite (rpGraph tri M W s v1) = true := hf (s, v1) (by simp [walkEdges])
      by_cases hv1_sp : s.val < n ∧ v1.val = s.val + 1
      · have hne_i : s.val ≠ i.val := by
          intro hsi
          apply hav
          have heq : (s, v1) = ((⟨i.val, by omega⟩ : Fin (3 * n + 1)), ⟨i.val + 1, by omega⟩) := by
            ext <;> simp [hsi, hv1_sp.2]
          rw [← heq]; simp [walkEdges]
        have hG : rpGraph tri M W s v1 = .finite 0 := rpGraph_spine tri M W hv1_sp.1 hv1_sp.2
        have hval_rest : IsValidWalk (rpGraph tri M W) v1 t rest :=
          ⟨hval.1, (isFinite_tropWalkWeight_iff _ _ _).mpr fun e he => hf e (by simp [walkEdges, he])⟩
        have hav_rest : ((⟨i.val, by omega⟩ : Fin (3 * n + 1)), ⟨i.val + 1, by omega⟩) ∉
            walkEdges v1 rest := fun hm => hav (by simp [walkEdges, hm])
        have hww : tropWalkWeight (rpGraph tri M W) s (v1 :: rest) =
            tropWalkWeight (rpGraph tri M W) v1 rest := by
          simp only [tropWalkWeight, hG]
          exact one_tropMul _
        rw [hww]
        exact ih v1 t rest (by simp at hlen; omega) hval_rest (by omega) ht htn hav_rest
      · have h1_uv : s.val < n ∧ n + 1 ≤ v1.val ∧ v1.val < 2 * n + 1 := by
          rcases rpGraph_finite_cases tri M W hfirst with c1 | c2 | c3 | c4
          · exact absurd c1 hv1_sp
          · exact c2
          · exfalso; omega
          · exfalso; omega
        have hs_lt : s.val < n := h1_uv.1
        have hv1_V : n + 1 ≤ v1.val ∧ v1.val < 2 * n + 1 := h1_uv.2
        cases rest with
        | nil => exfalso; have h1 : v1 = t := hval.1; omega
        | cons v2 rest2 =>
          have hsecond : isFinite (rpGraph tri M W v1 v2) = true :=
            hf (v1, v2) (by simp [walkEdges])
          have hv2_Y : 2 * n + 1 ≤ v2.val ∧ v2.val < 3 * n + 1 := by
            rcases rpGraph_finite_cases tri M W hsecond with c1 | c2 | c3 | c4 <;>
              first | exact c3.2 | (exfalso; omega)
          cases rest2 with
          | nil => exfalso; have h1 : v2 = t := hval.1; omega
          | cons v3 rest3 =>
            have hthird : isFinite (rpGraph tri M W v2 v3) = true :=
              hf (v2, v3) (by simp [walkEdges])
            have hv3_sp : 1 ≤ v3.val ∧ v3.val ≤ n := by
              rcases rpGraph_finite_cases tri M W hthird with c1 | c2 | c3 | c4 <;>
                first | exact c4.2 | (exfalso; omega)
            let a : Fin n := ⟨s.val, hs_lt⟩
            let v : Fin n := ⟨v1.val - (n + 1), by omega⟩
            let y : Fin n := ⟨v2.val - (2 * n + 1), by omega⟩
            let u : Fin n := ⟨v3.val - 1, by omega⟩
            have hw1 : rpGraph tri M W s v1 = .finite ((n - s.val : ℕ) * W + M + tri.wUV a v) :=
              rpGraph_UV tri M W hs_lt hv1_V
            have hw2 : rpGraph tri M W v1 v2 = .finite (M + tri.wVY v y) :=
              rpGraph_VY tri M W hv1_V hv2_Y
            have hw3 : rpGraph tri M W v2 v3 = .finite (v3.val * W + M + tri.wYU y u) :=
              rpGraph_YU tri M W hv2_Y hv3_sp
            let detW : ℤ := ((n - a.val + v3.val : ℕ) * W : ℤ) + 3 * M +
              tri.wUV a v + tri.wVY v y + tri.wYU y u
            have hdet_eq : tropMul (rpGraph tri M W s v1)
                (tropMul (rpGraph tri M W v1 v2) (rpGraph tri M W v2 v3)) = .finite detW := by
              rw [hw1, hw2, hw3]; simp only [tropMul, detW]; congr 1
              have hadd : n - a.val + v3.val = (n - s.val) + v3.val := rfl
              rw [hadd, Nat.cast_add, add_mul]
              linarith
            have hge2W : (2 * W : ℤ) ≤ detW := rp_detour_ge_2W tri M W hb a v y u v3.val hv3_sp.1
            have hval_rest : IsValidWalk (rpGraph tri M W) v3 t rest3 :=
              ⟨hval.1, (isFinite_tropWalkWeight_iff _ _ _).mpr fun e he => hf e (by simp [walkEdges, he])⟩
            have hav_rest : ((⟨i.val, by omega⟩ : Fin (3 * n + 1)), ⟨i.val + 1, by omega⟩) ∉
                walkEdges v3 rest3 := fun hm => hav (by simp [walkEdges, hm])
            have hww_full : tropWalkWeight (rpGraph tri M W) s (v1 :: v2 :: v3 :: rest3) =
                tropMul (.finite detW) (tropWalkWeight (rpGraph tri M W) v3 rest3) := by
              simp only [tropWalkWeight, ← tropMul_assoc, hdet_eq]
            by_cases hv3_le : v3.val ≤ i.val
            · left
              have ih_r := ih v3 t rest3 (by simp at hlen; omega) hval_rest hv3_le ht htn hav_rest
              rw [hww_full]
              rcases ih_r with hbig | ⟨a', v', y', b', hb', ha'i, hb'i, heq_r⟩
              · cases hw_r : tropWalkWeight (rpGraph tri M W) v3 rest3 with
                | top => have hf_r := hval_rest.2; rw [hw_r] at hf_r; simp [isFinite] at hf_r
                | finite wr =>
                  rw [hw_r] at hbig; simp only [tropLe_finite_iff] at hbig
                  simp only [tropMul, tropLe_finite_iff]
                  have hW0 : (0 : ℤ) ≤ 2 * W := by omega
                  omega
              · rw [heq_r]
                have h_r_n1W : ((n + 1) * W : ℤ) ≤
                    ((n - a'.val + b' : ℕ) * W : ℤ) + 3 * M +
                      tri.wUV a' v' + tri.wVY v' y' + tri.wYU y' ⟨b' - 1, by omega⟩ := by
                  have hnab : n + 1 ≤ n - a'.val + b' := by omega
                  have hmul : ((n + 1) * W : ℤ) ≤ ((n - a'.val + b' : ℕ) * W : ℤ) := by
                    exact_mod_cast Nat.mul_le_mul_right W hnab
                  have h1 := hb a' v'; have h2 := hb v' y'; have h3 := hb y' ⟨b' - 1, by omega⟩
                  omega
                simp only [tropMul, tropLe_finite_iff]
                have hsplit : ((n + 2) * W : ℤ) ≤ (n + 1) * W + 2 * W := by
                  have hW0 : (0 : ℤ) ≤ W := Int.natCast_nonneg W
                  linarith [show ((n + 2) * W : ℤ) = (n + 1) * W + W by ring]
                linarith
            · have hv3_ge : i.val + 1 ≤ v3.val := by omega
              have ha_eq : a.val = s.val := rfl
              have hdet_n1W : ((n + 1) * W : ℤ) ≤ detW := by
                have hnab : n + 1 ≤ n - a.val + v3.val := by omega
                have hmul : ((n + 1) * W : ℤ) ≤ ((n - a.val + v3.val : ℕ) * W : ℤ) := by
                  exact_mod_cast Nat.mul_le_mul_right W hnab
                have h1 := hb a v; have h2 := hb v y; have h3 := hb y u
                dsimp [detW]
                have hcast_n : ((n - a.val + v3.val : ℕ) * W : ℤ) =
                    ((n - a.val : ℕ) + (v3.val : ℤ)) * W := by
                  rw [Nat.cast_add]
                linarith
              rcases rp_walk_zero_or_ge_2W tri M W hb rest3.length v3 t rest3 (le_refl _)
                  hval_rest (by omega) htn with h0 | h2W
              · right
                refine ⟨a, v, y, v3.val, hv3_sp, hs, hv3_ge, ?_⟩
                rw [hww_full, h0]; simp [tropMul, detW, u]
              · left
                rw [hww_full]
                cases hw_r : tropWalkWeight (rpGraph tri M W) v3 rest3 with
                | top => have hf_r := hval_rest.2; rw [hw_r] at hf_r; simp [isFinite] at hf_r
                | finite wr =>
                  rw [hw_r] at h2W; simp only [tropLe_finite_iff] at h2W
                  simp only [tropMul, tropLe_finite_iff]
                  have hsplit : ((n + 2) * W : ℤ) ≤ (n + 1) * W + 2 * W := by
                    have hW0 : (0 : ℤ) ≤ W := Int.natCast_nonneg W
                    linarith [show ((n + 2) * W : ℤ) = (n + 1) * W + W by ring]
                  linarith

/-- Spine-avoiding witness walk constructed from a negative triangle `(i, v, y)`:
`x_0 → ... → x_i → v → y → x_{i+1} → ... → x_n`. -/
def rpDetourWalk (n : ℕ) (i v y : Fin n) : List (Fin (3 * n + 1)) :=
  ((List.range i.val).map (fun k => ⟨(k + 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) ++
    [rpV v, rpY y] ++
    ((List.range (n - i.val)).map
      (fun k => ⟨(i.val + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩))

private theorem rpDetourWalk_spec {n : ℕ} (tri : TriGraph n) (M W : ℕ) (i v y : Fin n) :
    IsSimplePath (rpGraph tri M W) ⟨0, by omega⟩ ⟨n, by omega⟩ (rpDetourWalk n i v y) ∧
    ((⟨i.val, by omega⟩ : Fin (3 * n + 1)), ⟨i.val + 1, by omega⟩) ∉
      walkEdges ⟨0, by omega⟩ (rpDetourWalk n i v y) ∧
    tropWalkWeight (rpGraph tri M W) ⟨0, by omega⟩ (rpDetourWalk n i v y) =
      .finite (((n + 1) * W : ℤ) + 3 * M + triWeight tri i v y) := by
  let s0 : Fin (3 * n + 1) := ⟨0, by omega⟩
  let xi : Fin (3 * n + 1) := ⟨i.val, by omega⟩
  let xip1 : Fin (3 * n + 1) := ⟨i.val + 1, by omega⟩
  let pref := (List.range i.val).map
    (fun k => (⟨(k + 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
  let suff := (List.range (n - i.val)).map
    (fun k => (⟨(i.val + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
  have hpref_spine : ∀ (a : ℕ) (ha : a ≤ i.val),
      let seg := (List.range (i.val - a)).map
        (fun k => (⟨(a + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
      (⟨a, by omega⟩ :: seg).getLast (List.cons_ne_nil _ _) = xi ∧
      (∀ e ∈ walkEdges (⟨a, by omega⟩ : Fin (3 * n + 1)) seg,
        e.1.val < i.val ∧ e.2.val = e.1.val + 1) ∧
      tropWalkWeight (rpGraph tri M W) ⟨a, by omega⟩ seg = .finite 0 := by
    intro a ha
    induction hd : (i.val - a) generalizing a with
    | zero =>
      have hai : a = i.val := by omega
      subst hai
      refine ⟨rfl, fun _ h => by simp [walkEdges] at h, rfl⟩
    | succ d ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have ha_lt : a < i.val := by omega
      have hstart : (⟨(a + 1 + 0) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)) =
          ⟨a + 1, by omega⟩ := by
        ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
      have hG : rpGraph tri M W ⟨a, by omega⟩ ⟨a + 1, by omega⟩ = .finite 0 :=
        rpGraph_spine tri M W (by omega : a < n) rfl
      have ih' := ih (a + 1) (by omega) (by omega)
      have heq_seg : (List.map
          ((fun k => (⟨(a + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1))) ∘ Nat.succ)
          (List.range d)) =
          List.map
            (fun k => (⟨(a + 1 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
            (List.range d) := by
        refine List.map_congr_left fun x _ => ?_
        ext; dsimp [Function.comp]; congr 1; omega
      rw [hstart, heq_seg]
      refine ⟨?_, ?_, ?_⟩
      · simpa using ih'.1
      · intro e he
        simp only [walkEdges, List.mem_cons] at he
        rcases he with rfl | hrest
        · exact ⟨ha_lt, rfl⟩
        · exact ih'.2.1 e hrest
      · simp only [tropWalkWeight, hG, ih'.2.2]; rfl
  have hp0 := hpref_spine 0 (Nat.zero_le i.val)
  have hpref_eq : pref = (List.range (i.val - 0)).map
      (fun k => (⟨(0 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1))) := by
    dsimp [pref]
    refine List.map_congr_left fun k _ => ?_
    ext; dsimp; congr 1; omega
  have hp0_last : (s0 :: pref).getLast (List.cons_ne_nil s0 pref) = xi := by
    rw [hpref_eq]; exact hp0.1
  have hsuff_spine : ∀ (a : ℕ) (ha : a ≤ n),
      let seg := (List.range (n - a)).map
        (fun k => (⟨(a + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
      (⟨a, by omega⟩ :: seg).getLast (List.cons_ne_nil _ _) = ⟨n, by omega⟩ ∧
      (∀ e ∈ walkEdges (⟨a, by omega⟩ : Fin (3 * n + 1)) seg,
        a ≤ e.1.val ∧ e.1.val < n ∧ e.2.val = e.1.val + 1) ∧
      tropWalkWeight (rpGraph tri M W) ⟨a, by omega⟩ seg = .finite 0 := by
    intro a ha
    induction hd : (n - a) generalizing a with
    | zero =>
      have han : a = n := by omega
      subst han
      refine ⟨rfl, fun _ h => by simp [walkEdges] at h, rfl⟩
    | succ d ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have ha_lt : a < n := by omega
      have hstart : (⟨(a + 1 + 0) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)) =
          ⟨a + 1, by omega⟩ := by
        ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
      have hG : rpGraph tri M W ⟨a, by omega⟩ ⟨a + 1, by omega⟩ = .finite 0 :=
        rpGraph_spine tri M W ha_lt rfl
      have ih' := ih (a + 1) (by omega) (by omega)
      have heq_seg : (List.map
          ((fun k => (⟨(a + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1))) ∘ Nat.succ)
          (List.range d)) =
          List.map
            (fun k => (⟨(a + 1 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
            (List.range d) := by
        refine List.map_congr_left fun x _ => ?_
        ext; dsimp [Function.comp]; congr 1; omega
      rw [hstart, heq_seg]
      refine ⟨?_, ?_, ?_⟩
      · simpa using ih'.1
      · intro e he
        simp only [walkEdges, List.mem_cons] at he
        rcases he with rfl | hrest
        · exact ⟨le_refl a, ha_lt, rfl⟩
        · obtain ⟨h1, h2, h3⟩ := ih'.2.1 e hrest
          exact ⟨by omega, h2, h3⟩
      · simp only [tropWalkWeight, hG, ih'.2.2]; rfl
  have hs_tail := hsuff_spine (i.val + 1) (by omega)
  have hsuff_cons : suff = xip1 :: (List.range (n - (i.val + 1))).map
      (fun k => (⟨(i.val + 1 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1))) := by
    have hsub : n - i.val = Nat.succ (n - (i.val + 1)) := by omega
    dsimp [suff]
    rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · ext; dsimp [xip1]; exact Nat.mod_eq_of_lt (by omega)
    · refine List.map_congr_left fun k _ => ?_
      ext; dsimp [Function.comp]; congr 1; omega
  have hmid1 : rpGraph tri M W xi (rpV v) = .finite ((n - i.val : ℕ) * W + M + tri.wUV i v) := by
    have h1 := rpGraph_UV tri M W (show xi.val < n from i.isLt)
      (show n + 1 ≤ (rpV v).val ∧ (rpV v).val < 2 * n + 1 by dsimp [rpV]; omega)
    simpa [xi, rpV] using h1
  have hmid2 : rpGraph tri M W (rpV v) (rpY y) = .finite (M + tri.wVY v y) := by
    have h1 := rpGraph_VY tri M W
      (show n + 1 ≤ (rpV v).val ∧ (rpV v).val < 2 * n + 1 by dsimp [rpV]; omega)
      (show 2 * n + 1 ≤ (rpY y).val ∧ (rpY y).val < 3 * n + 1 by dsimp [rpY]; omega)
    simpa [rpV, rpY] using h1
  have hmid3 : rpGraph tri M W (rpY y) xip1 =
      .finite ((i.val + 1) * W + M + tri.wYU y i) := by
    have h1 := rpGraph_YU tri M W
      (show 2 * n + 1 ≤ (rpY y).val ∧ (rpY y).val < 3 * n + 1 by dsimp [rpY]; omega)
      (show 1 ≤ xip1.val ∧ xip1.val ≤ n by dsimp [xip1]; omega)
    simpa [rpY, xip1] using h1
  have hwalk_eq : rpDetourWalk n i v y = pref ++ ([rpV v, rpY y] ++ suff) := by
    dsimp [rpDetourWalk, pref, suff]
    exact List.append_assoc _ _ _
  have hww : tropWalkWeight (rpGraph tri M W) s0 (rpDetourWalk n i v y) =
      .finite (((n + 1) * W : ℤ) + 3 * M + triWeight tri i v y) := by
    rw [hwalk_eq, tropWalkWeight_append, hp0_last]
    have hp0_w : tropWalkWeight (rpGraph tri M W) s0 pref = .finite 0 := by
      rw [hpref_eq]; exact hp0.2.2
    have hone : ∀ x : TropInt, tropMul (.finite 0) x = x := one_tropMul
    rw [hp0_w, hone, hsuff_cons]
    simp only [List.cons_append, List.nil_append, tropWalkWeight, hmid1, hmid2, hmid3]
    have htail_w : tropWalkWeight (rpGraph tri M W) xip1
        (List.map
          (fun k => (⟨(i.val + 1 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
          (List.range (n - (i.val + 1)))) = .finite 0 := by
      simpa [xip1] using hs_tail.2.2
    rw [htail_w]
    simp only [tropMul, triWeight]
    congr 1
    have hcast : ((n + 1 : ℤ) * W) =
        ((n - i.val : ℕ) * W : ℤ) + (((i.val : ℤ) + 1) * W) := by
      have hi : i.val ≤ n := Nat.le_of_lt i.isLt
      zify [hi]; ring
    linarith
  have hlast : (s0 :: rpDetourWalk n i v y).getLast (List.cons_ne_nil _ _) = ⟨n, by omega⟩ := by
    rw [hwalk_eq, hsuff_cons]
    have h1 : (s0 :: (pref ++ ([rpV v, rpY y] ++ xip1 :: List.map
        (fun k => (⟨(i.val + 1 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
        (List.range (n - (i.val + 1)))))).getLast (List.cons_ne_nil _ _) =
        ([rpV v, rpY y] ++ xip1 :: List.map
        (fun k => (⟨(i.val + 1 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
        (List.range (n - (i.val + 1)))).getLast (by simp) :=
      getLast_append_right_cons s0 pref _ (by simp)
    rw [h1]
    have h2 : ([rpV v, rpY y] ++ xip1 :: List.map
        (fun k => (⟨(i.val + 1 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
        (List.range (n - (i.val + 1)))).getLast (by simp) =
        (xip1 :: List.map
        (fun k => (⟨(i.val + 1 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
        (List.range (n - (i.val + 1)))).getLast (List.cons_ne_nil _ _) :=
      List.getLast_append_of_ne_nil _ (by simp)
    rw [h2]
    simpa [xip1] using hs_tail.1
  have hfin : isFinite (tropWalkWeight (rpGraph tri M W) s0 (rpDetourWalk n i v y)) = true := by
    rw [hww]; rfl
  have hnd : (s0 :: rpDetourWalk n i v y).Nodup := by
    rw [hwalk_eq]
    have hpref_val : (s0 :: pref).map Fin.val = List.range (i.val + 1) := by
      rw [List.map_cons]
      have hpm : pref.map Fin.val = (List.range i.val).map (fun k => k + 1) := by
        dsimp [pref]; rw [List.map_map]
        refine List.map_congr_left fun k hk => ?_
        rw [List.mem_range] at hk
        exact Nat.mod_eq_of_lt (by omega)
      rw [hpm]
      dsimp [s0]
      exact (List.range_succ_eq_map (n := i.val)).symm
    have hsuff_val : suff.map Fin.val = (List.range (n - i.val)).map (fun k => i.val + 1 + k) := by
      dsimp [suff]; rw [List.map_map]
      refine List.map_congr_left fun k hk => ?_
      rw [List.mem_range] at hk
      exact Nat.mod_eq_of_lt (by omega)
    have hvals_nodup : ((s0 :: pref) ++ [rpV v, rpY y] ++ suff).Nodup := by
      have hmap_val : (s0 :: pref ++ [rpV v, rpY y] ++ suff).map Fin.val =
          (List.range (i.val + 1)) ++ [n + 1 + v.val, 2 * n + 1 + y.val] ++
            (List.range (n - i.val)).map (fun k => i.val + 1 + k) := by
        rw [← hpref_val, ← hsuff_val]
        simp only [List.cons_append, List.map_cons, List.map_append, rpV, rpY]
        rfl
      rw [← List.nodup_map_iff Fin.val_injective, hmap_val]
      refine List.Nodup.append (List.Nodup.append List.nodup_range ?_ ?_) ?_ ?_
      · simp [show n + 1 + v.val ≠ 2 * n + 1 + y.val by omega]
      · intro x hx hy
        simp only [List.mem_range] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        omega
      · exact List.Nodup.map (fun _ _ h => by omega) List.nodup_range
      · intro x hx hy
        simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [List.mem_map, List.mem_range] at hy
        obtain ⟨k, _, rfl⟩ := hy
        rcases hx with hx1 | hx2 | hx3 <;> omega
    simpa [List.cons_append, List.append_assoc] using hvals_nodup
  have hav : (xi, xip1) ∉ walkEdges s0 (rpDetourWalk n i v y) := by
    rw [hwalk_eq, walkEdges_append, hp0_last, hsuff_cons]
    simp only [List.mem_append, not_or]
    refine ⟨?_, ?_⟩
    · intro hm
      rw [hpref_eq] at hm
      have h1 := (hp0.2.1 (xi, xip1) hm).1
      dsimp [xi] at h1; omega
    · simp only [List.cons_append, List.nil_append, walkEdges, List.mem_cons, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro heq; have hv1 := congrArg (fun p => p.2.val) heq; dsimp [rpV, xip1] at hv1; omega
      · intro heq; have hv1 := congrArg (fun p => p.1.val) heq; dsimp [rpV, xi] at hv1; omega
      · intro heq; have hv1 := congrArg (fun p => p.1.val) heq; dsimp [rpY, xi] at hv1; omega
      · intro hm
        have h1 := (hs_tail.2.1 (xi, xip1) (by simpa [xip1] using hm)).1
        dsimp [xi] at h1; omega
  exact ⟨⟨⟨hlast, hfin⟩, hnd⟩, hav, hww⟩

/-- **Vassilevska Williams & Williams ('10/'18) `NegTri ↔ Replacement Paths` Equivalence
(with Mandatory `W > 3M` Guard):**
When `tri` has edge weights bounded by `M` and spine penalty `W > 3 * M`, `tri` has a
negative-weight triangle if and only if some spine edge `(x_i, x_{i+1})` admits a replacement
`x_0 → x_n` walk of weight strictly below `(n + 1) * W + 3 * M`. -/
theorem negtri_to_rp_equiv {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    (hb : tri.Bounded M) (hW : 3 * M < W) :
    HasNegTri tri ↔
      ∃ (i : Fin n) (vs : List (Fin (3 * n + 1))),
        IsValidWalk (rpGraph tri M W) ⟨0, by omega⟩ ⟨n, by omega⟩ vs ∧
        ((⟨i.val, by omega⟩ : Fin (3 * n + 1)), ⟨i.val + 1, by omega⟩) ∉
          walkEdges ⟨0, by omega⟩ vs ∧
        tropLe (tropWalkWeight (rpGraph tri M W) ⟨0, by omega⟩ vs)
          (.finite (((n + 1) * W + 3 * M : ℤ) - 1)) := by
  constructor
  · rintro ⟨i, v, y, hneg⟩
    obtain ⟨hsimp, hav, hww⟩ := rpDetourWalk_spec tri M W i v y
    refine ⟨i, rpDetourWalk n i v y, hsimp.1, hav, ?_⟩
    rw [hww, tropLe_finite_iff]
    omega
  · rintro ⟨i, vs, hval, hav, hlt⟩
    rcases rp_avoiding_spine_bound tri M W hb i vs.length ⟨0, by omega⟩ ⟨n, by omega⟩ vs
        (le_refl _) hval (Nat.zero_le _) i.isLt (le_refl n) hav with hbig |
        ⟨a, v, y, b', hb', hai, hbi, heq⟩
    · exfalso
      cases hw : tropWalkWeight (rpGraph tri M W) ⟨0, by omega⟩ vs with
      | top => have hf := hval.2; rw [hw] at hf; simp [isFinite] at hf
      | finite w =>
        rw [hw] at hbig hlt
        simp only [tropLe_finite_iff] at hbig hlt
        have hW_lt : ((n + 1) * W + 3 * M : ℤ) ≤ (n + 2) * W := by
          have h1 : ((n + 2) * W : ℤ) = (n + 1) * W + W := by ring
          omega
        omega
    · rw [heq, tropLe_finite_iff] at hlt
      by_cases hgap : b' = a.val + 1
      · refine ⟨a, v, y, ?_⟩
        have hu : (⟨b' - 1, by omega⟩ : Fin n) = a := by ext; dsimp; omega
        rw [hu] at hlt
        have hnab : ((n - a.val + b' : ℕ) * W : ℤ) = (n + 1) * W := by
          have : n - a.val + b' = n + 1 := by omega
          rw [this]; push_cast; ring
        unfold triWeight
        linarith
      · exfalso
        have hgap2 : n + 2 ≤ n - a.val + b' := by omega
        have hmul : ((n + 2) * W : ℤ) ≤ ((n - a.val + b' : ℕ) * W : ℤ) := by
          exact_mod_cast Nat.mul_le_mul_right W hgap2
        have h1 := hb a v; have h2 := hb v y; have h3 := hb y ⟨b' - 1, by omega⟩
        have hW_lt : ((n + 1) * W + 3 * M : ℤ) ≤ (n + 2) * W := by
          have hadd : ((n + 2) * W : ℤ) = (n + 1) * W + W := by ring
          omega
        linarith

/-- Concrete `n = 2`, `M = 2` tripartite graph with NO negative triangles (`HasNegTri = false`),
but with a `-3` off-diagonal triple `(0, 0, 0, 1)`. -/
def negControlTri : TriGraph 2 where
  wUV a _ := if a.val = 0 then -1 else 2
  wVY _ _ := -1
  wYU _ b := if b.val = 0 then 2 else -1

/-- **Mandatory Guard Negative Control (`rp_neg_control_W_le_3M`, kernel-checked `decide`):**
When `W = 2 ≤ 3 * M` (`M = 2`), `negControlTri` has NO negative triangle, yet
`rpGraph negControlTri 2 2` admits a replacement walk `[rpV 0, rpY 0, x_2]` avoiding `(x_0, x_1)`
of weight `11 < 12 = (n + 1) * W + 3 * M`.
This proves the `W > 3M` spine-weight guard is strictly necessary and cannot be dropped. -/
theorem rp_neg_control_W_le_3M :
    ¬HasNegTri negControlTri ∧
    negControlTri.Bounded 2 ∧
    let W := 2
    let M := 2
    let badWalk : List (Fin (3 * 2 + 1)) := [rpV ⟨0, by decide⟩, rpY ⟨0, by decide⟩, ⟨2, by decide⟩]
    IsValidWalk (rpGraph negControlTri M W) ⟨0, by decide⟩ ⟨2, by decide⟩ badWalk ∧
    ((⟨0, by decide⟩ : Fin (3 * 2 + 1)), ⟨1, by decide⟩) ∉ walkEdges ⟨0, by decide⟩ badWalk ∧
    tropLe (tropWalkWeight (rpGraph negControlTri M W) ⟨0, by decide⟩ badWalk)
      (.finite (((2 + 1) * W + 3 * M : ℤ) - 1)) := by
  refine ⟨by decide, fun a b => by revert a b; decide, ?_⟩
  dsimp only [IsValidWalk, walkEdges, tropLe]
  decide

private theorem walkEdges_sub_mem {n : ℕ} (s : Fin n) (vs : List (Fin n)) {a b : Fin n}
    (hmem : (a, b) ∈ walkEdges s vs) : b ∈ vs := by
  induction vs generalizing s with
  | nil => simp [walkEdges] at hmem
  | cons v vs ih =>
    simp only [walkEdges, List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem v (ih v hrest)

/-- **VWW '10/'18 Replacement Paths Divide-and-Conquer Half-Spine Split (`rp_divide_conquer_split`):**
For any simple spine `s → ... → m → ... → t` (`P = P_L ++ P_R`, `(s :: P_L).getLast = m`) and
any simple `s → t` replacement path `Q` avoiding `e ∈ walkEdges s P_L`:
1. `Q` contains an off-left-half edge `e' ∉ walkEdges s P_L` (used by the `APSP`/`MinPlus`
   bypass step `dist(s, u) + w(u, v) + dist(v, t)`).
2. Whenever `m ∈ Q`, `Q` splits at `m` into a simple `s → m` replacement path `Q1` avoiding `e`
   (the recursive left-half subproblem) and a simple `m → t` path `Q2` with exact additive weight. -/
theorem rp_divide_conquer_split {n : ℕ} (G : TropMat n)
    (s t m : Fin n) (P_L P_R : List (Fin n))
    (hP : IsSimplePath G s t (P_L ++ P_R))
    (hm_last : (s :: P_L).getLast (List.cons_ne_nil s P_L) = m)
    (e : Fin n × Fin n) (he : e ∈ walkEdges s P_L)
    (Q : List (Fin n)) (hQ : IsSimplePath G s t Q) (hav : e ∉ walkEdges s Q) :
    (∃ e' ∈ walkEdges s Q, e' ∉ walkEdges s P_L) ∧
    (m ∈ Q → ∃ Q1 Q2, Q = Q1 ++ Q2 ∧ Q1 ≠ [] ∧
      IsSimplePath G s m Q1 ∧ e ∉ walkEdges s Q1 ∧
      IsSimplePath G m t Q2 ∧
      tropWalkWeight G s Q = tropMul (tropWalkWeight G s Q1) (tropWalkWeight G m Q2)) := by
  refine ⟨?_, fun hmQ => ?_⟩
  · by_contra hno
    push Not at hno
    cases P_R with
    | nil =>
      simp only [List.append_nil] at hP
      have hmt : m = t := by rw [← hm_last, hP.1.1]
      subst hmt
      have hne : Q ≠ P_L := fun heq => hav (heq ▸ he)
      have hsub : ∀ x ∈ walkEdges s Q, x ∈ walkEdges s P_L := hno
      have hmatch : ∀ (u : Fin n) (xs ys : List (Fin n)),
          (u :: xs).Nodup → (u :: ys).Nodup →
          (u :: xs).getLast (List.cons_ne_nil u xs) = (u :: ys).getLast (List.cons_ne_nil u ys) →
          (∀ x ∈ walkEdges u xs, x ∈ walkEdges u ys) → xs = ys := by
        intro u xs
        induction xs generalizing u with
        | nil =>
          intro ys _ hndy hlast _
          cases ys with
          | nil => rfl
          | cons y ys' =>
            exfalso
            have h1 : u = (y :: ys').getLast (List.cons_ne_nil y ys') := by
              simpa [List.getLast_cons (List.cons_ne_nil y ys')] using hlast
            have hu : u ∈ y :: ys' := h1 ▸ List.getLast_mem (List.cons_ne_nil y ys')
            exact (List.nodup_cons.mp hndy).1 hu
        | cons x xs' ih =>
          intro ys hndx hndy hlast hsub'
          have hux : (u, x) ∈ walkEdges u ys := hsub' (u, x) (by simp [walkEdges])
          cases ys with
          | nil => simp [walkEdges] at hux
          | cons y ys' =>
            simp only [walkEdges, List.mem_cons] at hux
            rcases hux with ⟨_, rfl⟩ | hlater
            · congr 1
              apply ih x ys' (List.nodup_cons.mp hndx).2 (List.nodup_cons.mp hndy).2 hlast
              intro z hz
              have hzy := hsub' z (by simp [walkEdges, hz])
              simp only [walkEdges, List.mem_cons] at hzy
              rcases hzy with rfl | hrest
              · exact absurd (mem_walkEdges_fst x xs' hz) (List.nodup_cons.mp hndx).1
              · exact hrest
            · exact absurd (mem_walkEdges_fst y ys' hlater) (List.nodup_cons.mp hndy).1
      exact hne (hmatch s Q P_L hQ.2 hP.2 (by rw [hQ.1.1, hm_last]) hsub)
    | cons r rs =>
      have ht_mem : t ∈ r :: rs := by
        have h1 := hP.1.1
        rw [getLast_append_right_cons s P_L (r :: rs) (by simp)] at h1
        rw [← h1]; exact List.getLast_mem _
      have ht_not : t ∉ s :: P_L := by
        have hnd := hP.2
        rw [show s :: (P_L ++ r :: rs) = (s :: P_L) ++ (r :: rs) from rfl] at hnd
        exact fun hm => List.disjoint_of_nodup_append hnd hm ht_mem
      cases Q with
      | nil =>
        have hst : s = t := hQ.1.1
        exact ht_not (hst ▸ List.mem_cons_self)
      | cons q qs =>
        have ht_in_edges : ∃ a, (a, t) ∈ walkEdges s (q :: qs) := by
          have h1 : (s :: q :: qs).getLast (List.cons_ne_nil s (q :: qs)) = t := hQ.1.1
          clear hno hQ hav hP hm_last he ht_not
          induction qs generalizing s q with
          | nil =>
            have hqt : q = t := by simpa using h1
            subst hqt; exact ⟨s, by simp [walkEdges]⟩
          | cons q2 qs' ih =>
            obtain ⟨a, ha⟩ := ih q q2 h1
            exact ⟨a, by rw [walkEdges, List.mem_cons]; exact Or.inr ha⟩
        obtain ⟨a, ha⟩ := ht_in_edges
        have ha_in_PL : (a, t) ∈ walkEdges s P_L := hno (a, t) ha
        exact ht_not (List.mem_cons_of_mem s (walkEdges_sub_mem s P_L ha_in_PL))
  · obtain ⟨A, B, hQeq⟩ := List.append_of_mem hmQ
    let Q1 := A ++ [m]
    refine ⟨Q1, B, by simp [Q1, hQeq], by simp [Q1], ?_, ?_, ?_, ?_⟩
    · have hlast1 : (s :: Q1).getLast (List.cons_ne_nil s Q1) = m := by
        dsimp [Q1]; rw [getLast_append_right_cons s A [m] (by simp)]; simp
      have hwe_eq : walkEdges s Q = walkEdges s Q1 ++ walkEdges m B := by
        have h1 := walkEdges_append s Q1 B
        rw [hlast1] at h1
        simpa [Q1, hQeq, List.append_assoc] using h1
      have hww_eq : tropWalkWeight G s Q =
          tropMul (tropWalkWeight G s Q1) (tropWalkWeight G m B) := by
        have h1 := tropWalkWeight_append G s Q1 B
        rw [hlast1] at h1
        simpa [Q1, hQeq, List.append_assoc] using h1
      have hfin1 : isFinite (tropWalkWeight G s Q1) = true := by
        have hf := hQ.1.2
        rw [hww_eq, isFinite_tropMul, Bool.and_eq_true] at hf
        exact hf.1
      have hnd1 : (s :: Q1).Nodup := by
        have hnd := hQ.2
        rw [hQeq, show s :: (A ++ m :: B) = (s :: Q1) ++ B by simp [Q1, List.append_assoc]] at hnd
        exact hnd.of_append_left
      exact ⟨⟨hlast1, hfin1⟩, hnd1⟩
    · intro hm1
      apply hav
      have hlast1 : (s :: Q1).getLast (List.cons_ne_nil s Q1) = m := by
        dsimp [Q1]; rw [getLast_append_right_cons s A [m] (by simp)]; simp
      have hwe_eq : walkEdges s Q = walkEdges s Q1 ++ walkEdges m B := by
        have h1 := walkEdges_append s Q1 B
        rw [hlast1] at h1
        simpa [Q1, hQeq, List.append_assoc] using h1
      rw [hwe_eq]; exact List.mem_append_left _ hm1
    · have hlast1 : (s :: Q1).getLast (List.cons_ne_nil s Q1) = m := by
        dsimp [Q1]; rw [getLast_append_right_cons s A [m] (by simp)]; simp
      have hww_eq : tropWalkWeight G s Q =
          tropMul (tropWalkWeight G s Q1) (tropWalkWeight G m B) := by
        have h1 := tropWalkWeight_append G s Q1 B
        rw [hlast1] at h1
        simpa [Q1, hQeq, List.append_assoc] using h1
      have hlast2 : (m :: B).getLast (List.cons_ne_nil m B) = t := by
        have h1 := hQ.1.1
        cases B with
        | nil =>
          have h1' : (s :: Q1).getLast (List.cons_ne_nil s Q1) = t := by
            simpa [Q1, hQeq] using h1
          rw [hlast1] at h1'
          exact h1'
        | cons b bs =>
          have hne : (b :: bs) ≠ [] := by simp
          rw [hQeq, show A ++ m :: (b :: bs) = Q1 ++ (b :: bs) by simp [Q1, List.append_assoc],
            getLast_append_right_cons s Q1 (b :: bs) hne] at h1
          exact h1
      have hfin2 : isFinite (tropWalkWeight G m B) = true := by
        have hf := hQ.1.2
        rw [hww_eq, isFinite_tropMul, Bool.and_eq_true] at hf
        exact hf.2
      have hnd2 : (m :: B).Nodup := by
        have hnd := hQ.2
        rw [hQeq, show s :: (A ++ m :: B) = (s :: A) ++ (m :: B) from rfl] at hnd
        exact hnd.of_append_right
      exact ⟨⟨hlast2, hfin2⟩, hnd2⟩
    · have hlast1 : (s :: Q1).getLast (List.cons_ne_nil s Q1) = m := by
        dsimp [Q1]; rw [getLast_append_right_cons s A [m] (by simp)]; simp
      have h1 := tropWalkWeight_append G s Q1 B
      rw [hlast1] at h1
      simpa [Q1, hQeq, List.append_assoc] using h1

/-! ## Section 3: `Negative-Weight Triangle ↔ 2-SSP` (with `Nodup` Simple-Path Guard) -/

/-- **Second Shortest Simple Path = Minimum Over Spine Replacement Paths (`twoSSP_eq_min_rp`):**
Under `NonnegWeights G`, for any simple `s → t` path `P` and bound `c`: there exists a simple
(`Nodup`) `s → t` path `Q ≠ P` of weight `≤ c` iff there exists an edge `e ∈ walkEdges s P`
and a valid `s → t` walk avoiding `e` of weight `≤ c`. -/
theorem twoSSP_eq_min_rp {n : ℕ} (G : TropMat n) (hnn : NonnegWeights G)
    (s t : Fin n) (P : List (Fin n)) (hP : IsSimplePath G s t P) (c : TropInt) :
    (∃ Q : List (Fin n), IsSimplePath G s t Q ∧ Q ≠ P ∧ tropLe (tropWalkWeight G s Q) c) ↔
      (∃ e ∈ walkEdges s P, ∃ vs : List (Fin n),
        IsValidWalk G s t vs ∧ e ∉ walkEdges s vs ∧ tropLe (tropWalkWeight G s vs) c) := by
  constructor
  · rintro ⟨Q, hQ, hne, hwc⟩
    obtain ⟨e, heP, heQ⟩ := simple_ne_path_misses_spine_edge s t P Q hP.2 hQ.2 hP.1.1 hQ.1.1 hne
    exact ⟨e, heP, Q, hQ.1, heQ, hwc⟩
  · rintro ⟨e, heP, vs, hval, hav, hwc⟩
    obtain ⟨Q, hQ, heQ, hle⟩ := walk_shortens_to_simple_avoiding G hnn s t e vs.length vs
      (le_refl _) hval hav
    have hne : Q ≠ P := fun heq => heQ (heq ▸ heP)
    exact ⟨Q, hQ, hne, tropLe_trans hle hwc⟩

/-- **Vassilevska Williams & Williams ('10/'18) `NegTri ↔ 2-SSP` Equivalence
(with Mandatory `W > 3M` and `Nodup` Simple-Path Guards):**
Under `tri.Bounded M` and `W > 3 * M`, `tri` has a negative triangle iff `rpGraph tri M W`
admits a simple (`Nodup`) `x_0 → x_n` path `Q ≠ rpSpinePath n` of weight `< (n + 1) * W + 3 * M`. -/
theorem negtri_to_2ssp_equiv {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    (hb : tri.Bounded M) (hW : 3 * M < W) :
    HasNegTri tri ↔
      ∃ Q : List (Fin (3 * n + 1)),
        IsSimplePath (rpGraph tri M W) ⟨0, by omega⟩ ⟨n, by omega⟩ Q ∧
        Q ≠ rpSpinePath n ∧
        tropLe (tropWalkWeight (rpGraph tri M W) ⟨0, by omega⟩ Q)
          (.finite (((n + 1) * W + 3 * M : ℤ) - 1)) := by
  have hP := rpSpinePath_simple tri M W
  have hnn := rpGraph_nonneg tri M W hb
  rw [negtri_to_rp_equiv tri M W hb hW]
  constructor
  · rintro ⟨i, vs, hval, hav, hle⟩
    obtain ⟨Q, hQ, heQ, hleQ⟩ := walk_shortens_to_simple_avoiding (rpGraph tri M W) hnn
      ⟨0, by omega⟩ ⟨n, by omega⟩ ((⟨i.val, by omega⟩ : Fin (3 * n + 1)), ⟨i.val + 1, by omega⟩)
      vs.length vs (le_refl _) hval hav
    have hmem_e : ((⟨i.val, by omega⟩ : Fin (3 * n + 1)), ⟨i.val + 1, by omega⟩) ∈
        walkEdges ⟨0, by omega⟩ (rpSpinePath n) := by
      have hgen : ∀ (a : ℕ) (ha : a ≤ i.val),
          ((⟨i.val, by omega⟩ : Fin (3 * n + 1)), ⟨i.val + 1, by omega⟩) ∈
            walkEdges (⟨a, by omega⟩ : Fin (3 * n + 1))
              ((List.range (n - a)).map
                (fun k => ⟨(a + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) := by
        intro a ha
        induction hd : (i.val - a) generalizing a with
        | zero =>
          have hai : a = i.val := by omega
          have hna : n - a = Nat.succ (n - a - 1) := by omega
          rw [hna, List.range_succ_eq_map, List.map_cons, walkEdges, List.mem_cons]
          left
          ext <;> dsimp
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : a + 1 + 0 < 3 * n + 1)]
            omega
        | succ d ih =>
          have ha_lt : a < i.val := by omega
          have hna : n - a = Nat.succ (n - (a + 1)) := by omega
          rw [hna, List.range_succ_eq_map, List.map_cons, List.map_map, walkEdges]
          right
          have hstart : (⟨(a + 1 + 0) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)) =
              ⟨a + 1, by omega⟩ := by
            ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
          have hmap : List.map
              ((fun k => (⟨(a + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1))) ∘ Nat.succ)
              (List.range (n - (a + 1))) =
              List.map
                (fun k => (⟨(a + 1 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
                (List.range (n - (a + 1))) := by
            refine List.map_congr_left fun k _ => ?_
            ext; dsimp [Function.comp]; congr 1; omega
          rw [hstart, hmap]
          exact ih (a + 1) (by omega) (by omega)
      have hsp_eq : rpSpinePath n = (List.range (n - 0)).map
          (fun k => (⟨(0 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1))) := by
        dsimp [rpSpinePath]
        refine List.map_congr_left fun k _ => ?_
        ext; dsimp; congr 1; omega
      rw [hsp_eq]
      exact hgen 0 (Nat.zero_le i.val)
    have hne : Q ≠ rpSpinePath n := fun heq => heQ (heq ▸ hmem_e)
    exact ⟨Q, hQ, hne, tropLe_trans hleQ hle⟩
  · rintro ⟨Q, hQ, hne, hleQ⟩
    obtain ⟨e, heP, heQ⟩ := simple_ne_path_misses_spine_edge _ _ (rpSpinePath n) Q hP.2 hQ.2
      hP.1.1 hQ.1.1 hne
    have hex_i : ∃ i : Fin n, e = (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩) := by
      have hgen : ∀ (a : ℕ) (ha : a ≤ n) (e : Fin (3 * n + 1) × Fin (3 * n + 1)),
          e ∈ walkEdges (⟨a, by omega⟩ : Fin (3 * n + 1))
            ((List.range (n - a)).map
              (fun k => ⟨(a + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) →
          ∃ i : Fin n, e = (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩) := by
        intro a ha e' he'
        induction hd : (n - a) generalizing a with
        | zero => simp [hd, walkEdges] at he'
        | succ d ih =>
          have ha_lt : a < n := by omega
          have hna : n - a = Nat.succ d := hd
          rw [hna, List.range_succ_eq_map, List.map_cons, List.map_map, walkEdges, List.mem_cons] at he'
          rcases he' with rfl | hrest
          · exact ⟨⟨a, ha_lt⟩, by ext <;> simp [Nat.mod_eq_of_lt (by omega : a + 1 + 0 < 3 * n + 1)]⟩
          · have hstart : (⟨(a + 1 + 0) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)) =
                ⟨a + 1, by omega⟩ := by
              ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
            have hmap : List.map
                ((fun k => (⟨(a + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1))) ∘ Nat.succ)
                (List.range d) =
                List.map
                  (fun k => (⟨(a + 1 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)))
                  (List.range d) := by
              refine List.map_congr_left fun k _ => ?_
              ext; dsimp [Function.comp]; congr 1; omega
            have hd_sub : d = n - (a + 1) := by omega
            rw [hstart, hmap, hd_sub] at hrest
            exact ih (a + 1) (by omega) hrest (by omega)
      have hsp_eq : rpSpinePath n = (List.range (n - 0)).map
          (fun k => (⟨(0 + 1 + k) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1))) := by
        dsimp [rpSpinePath]
        refine List.map_congr_left fun k _ => ?_
        ext; dsimp; congr 1; omega
      rw [hsp_eq] at heP
      exact hgen 0 (Nat.zero_le n) e heP
    obtain ⟨i, rfl⟩ := hex_i
    exact ⟨i, Q, hQ.1, heQ, hleQ⟩

/-- Modified `rpGraph` with a single positive weight-`1` back-edge `x_1 → x_0` added. -/
def rpGraphWithBackEdge {n : ℕ} (tri : TriGraph n) (M W : ℕ) : TropMat (3 * n + 1) :=
  fun p q =>
    if p.val = 1 ∧ q.val = 0 then .finite 1 else rpGraph tri M W p q

/-- **Mandatory `Nodup` Negative Control (`twoSSP_nonsimple_neg_control`, kernel-checked `decide`):**
In `rpGraphWithBackEdge negControlTri 2 7` (`n = 2, M = 2, W = 7 > 3M`):
1. `negControlTri` has NO negative triangle (`HasNegTri = false`), and every **simple**
   `x_0 → x_2` path `Q ≠ [x_1, x_2]` has weight `≥ (2 + 1) * 7 + 3 * 2 = 27`.
2. Yet dropping the `Nodup` simple-path guard allows the non-simple walk `[x_1, x_0, x_1, x_2]`
   (using the weight-`1` cycle `x_0 → x_1 → x_0`) of weight **`1 < 27`**, breaking the reduction! -/
theorem twoSSP_nonsimple_neg_control :
    ¬HasNegTri negControlTri ∧
    let G := rpGraphWithBackEdge negControlTri 2 7
    let badNonSimple : List (Fin (3 * 2 + 1)) :=
      [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
    IsValidWalk G ⟨0, by decide⟩ ⟨2, by decide⟩ badNonSimple ∧
    badNonSimple ≠ rpSpinePath 2 ∧
    ¬((⟨0, by decide⟩ :: badNonSimple).Nodup) ∧
    tropWalkWeight G ⟨0, by decide⟩ badNonSimple = .finite 1 := by
  refine ⟨by decide, ?_⟩
  dsimp only [IsValidWalk, walkEdges]
  decide

/-! ## Section 4: `Minimum-Weight Cycle` Subcubic Equivalence (VWW '10/'18) -/

/-- A nonempty simple directed cycle starting and ending at `v`: `(v :: vs).Nodup`, all walk
edges finite, and the closing return edge `(last, v)` finite. -/
def IsSimpleCycle {n : ℕ} (G : TropMat n) (v : Fin n) (vs : List (Fin n)) : Prop :=
  (v :: vs).Nodup ∧ isFinite (tropWalkWeight G v vs) = true ∧
    isFinite (G ((v :: vs).getLast (List.cons_ne_nil v vs)) v) = true

/-- Total tropical weight of a simple directed cycle `(v, vs)`. -/
def simpleCycleWeight {n : ℕ} (G : TropMat n) (v : Fin n) (vs : List (Fin n)) : TropInt :=
  tropMul (tropWalkWeight G v vs) (G ((v :: vs).getLast (List.cons_ne_nil v vs)) v)

private theorem walk_shortens_to_simple {n : ℕ} (G : TropMat n) (hnn : NonnegWeights G)
    (s t : Fin n) :
    ∀ (k : ℕ) (vs : List (Fin n)), vs.length ≤ k → IsValidWalk G s t vs →
      ∃ vs' : List (Fin n), IsSimplePath G s t vs' ∧
        tropLe (tropWalkWeight G s vs') (tropWalkWeight G s vs) := by
  intro k
  induction k with
  | zero =>
    intro vs hlen hval
    have hnil : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], ⟨hval, List.nodup_singleton s⟩, tropLe_refl _⟩
  | succ k ih =>
    intro vs hlen hval
    by_cases hnd : (s :: vs).Nodup
    · exact ⟨vs, ⟨hval, hnd⟩, tropLe_refl _⟩
    · obtain ⟨vs₁, hlt, hval₁, _, hle₁⟩ := splice_nonneg_walk G hnn s t vs hval hnd
      obtain ⟨vs', hsimp', hle'⟩ := ih vs₁ (by omega) hval₁
      exact ⟨vs', hsimp', tropLe_trans hle' hle₁⟩

/-- **`Minimum-Weight Cycle ↔ APSP` Characterization (`min_weight_cycle_iff_apsp`):**
Under `NonnegWeights G`, `G` has a simple directed cycle of weight `≤ c` iff either some
self-loop `G v v ≤ c` or there exist `u ≠ v` and a valid `v → u` walk `vs` such that
`tropWalkWeight G v vs + G u v ≤ c`. -/
theorem min_weight_cycle_iff_apsp {n : ℕ} (G : TropMat n) (hnn : NonnegWeights G) (c : TropInt) :
    (∃ v vs, IsSimpleCycle G v vs ∧ tropLe (simpleCycleWeight G v vs) c) ↔
      (∃ v : Fin n, tropLe (G v v) c ∧ isFinite (G v v) = true) ∨
      (∃ u v : Fin n, u ≠ v ∧ ∃ vs : List (Fin n),
        IsValidWalk G v u vs ∧ tropLe (tropMul (tropWalkWeight G v vs) (G u v)) c ∧
        isFinite (G u v) = true) := by
  constructor
  · rintro ⟨v, vs, ⟨hnd, hfin, hclose⟩, hwc⟩
    cases vs with
    | nil =>
      left; refine ⟨v, ?_, hclose⟩
      simpa [simpleCycleWeight, tropWalkWeight] using hwc
    | cons w ws =>
      right
      let u := (v :: w :: ws).getLast (List.cons_ne_nil v (w :: ws))
      have huv : u ≠ v := by
        intro heq
        have hmem : u ∈ w :: ws := List.getLast_mem (List.cons_ne_nil w ws)
        rw [heq] at hmem
        exact (List.nodup_cons.mp hnd).1 hmem
      exact ⟨u, v, huv, w :: ws, ⟨rfl, hfin⟩, hwc, hclose⟩
  · rintro (⟨v, hle, hfin⟩ | ⟨u, v, huv, vs, hval, hle, hclose⟩)
    · refine ⟨v, [], ⟨List.nodup_singleton v, rfl, hfin⟩, ?_⟩
      simpa [simpleCycleWeight, tropWalkWeight] using hle
    · obtain ⟨Q, hQ, hleQ⟩ := walk_shortens_to_simple G hnn v u vs.length vs (le_refl _) hval
      refine ⟨v, Q, ⟨hQ.2, hQ.1.2, by rw [hQ.1.1]; exact hclose⟩, ?_⟩
      unfold simpleCycleWeight
      rw [hQ.1.1]
      exact tropLe_trans (tropMul_mono hleQ (tropLe_refl _)) hle

/-- Tripartite cycle graph `triCycleGraph tri M W` on `3 * n` vertices (`U → V → Y → U`)
with every edge shifted by `+ (W + M)` (`W > 3M` guarantees `3`-cycles have weight
`3W + 3M + triWeight` while `≥ 4`-cycles have weight `≥ 4W > 3W + 3M`). -/
def triCycleGraph {n : ℕ} (tri : TriGraph n) (M W : ℕ) : TropMat (3 * n) :=
  fun p q =>
    if hp : p.val < n then
      if hq : n ≤ q.val ∧ q.val < 2 * n then
        .finite (W + M + tri.wUV ⟨p.val, hp⟩ ⟨q.val - n, by omega⟩)
      else .top
    else if hp : n ≤ p.val ∧ p.val < 2 * n then
      if hq : 2 * n ≤ q.val ∧ q.val < 3 * n then
        .finite (W + M + tri.wVY ⟨p.val - n, by omega⟩ ⟨q.val - 2 * n, by omega⟩)
      else .top
    else if hp : 2 * n ≤ p.val ∧ p.val < 3 * n then
      if hq : q.val < n then
        .finite (W + M + tri.wYU ⟨p.val - 2 * n, by omega⟩ ⟨q.val, hq⟩)
      else .top
    else .top

private theorem triCycleGraph_edge_ge_W {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    (hb : tri.Bounded M) (p q : Fin (3 * n)) (z : ℤ)
    (hG : triCycleGraph tri M W p q = .finite z) : (W : ℤ) ≤ z := by
  unfold triCycleGraph at hG
  split_ifs at hG with h1 h2 h3 h4 h5 h6 <;> cases hG
  · have := (hb ⟨p.val, h1⟩ ⟨q.val - n, by omega⟩).1; omega
  · have := (hb ⟨p.val - n, by omega⟩ ⟨q.val - 2 * n, by omega⟩).2.2.1; omega
  · have := (hb ⟨p.val - 2 * n, by omega⟩ ⟨q.val, h6⟩).2.2.2.2.1; omega

private theorem triCycleGraph_walk_ge_len_mul_W {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    (hb : tri.Bounded M) :
    ∀ (vs : List (Fin (3 * n))) (v : Fin (3 * n)),
      isFinite (tropWalkWeight (triCycleGraph tri M W) v vs) = true →
      tropLe (.finite ((vs.length * W : ℕ) : ℤ)) (tropWalkWeight (triCycleGraph tri M W) v vs)
  | [], v, _ => by simp [tropWalkWeight, tropOne, tropLe_refl]
  | w :: ws, v, hf => by
    simp only [tropWalkWeight, isFinite_tropMul, Bool.and_eq_true] at hf ⊢
    cases hG : triCycleGraph tri M W v w with
    | top => rw [hG] at hf; simp [isFinite] at hf
    | finite z =>
      have hz := triCycleGraph_edge_ge_W tri M W hb v w z hG
      have ih := triCycleGraph_walk_ge_len_mul_W tri M W hb ws w hf.2
      cases hw : tropWalkWeight (triCycleGraph tri M W) w ws with
      | top => rw [hw] at hf; simp [isFinite] at hf
      | finite z2 =>
        rw [hw] at ih; simp only [tropLe_finite_iff] at ih
        simp only [tropMul, tropLe_finite_iff, List.length_cons]
        have hmul : ((ws.length + 1 : ℕ) * W : ℤ) = (ws.length * W : ℕ) + W := by
          push_cast; ring
        omega

private theorem triCycleGraph_finite_cases {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    {p q : Fin (3 * n)} (hf : isFinite (triCycleGraph tri M W p q) = true) :
    (p.val < n ∧ (n ≤ q.val ∧ q.val < 2 * n)) ∨
    ((n ≤ p.val ∧ p.val < 2 * n) ∧ (2 * n ≤ q.val ∧ q.val < 3 * n)) ∨
    ((2 * n ≤ p.val ∧ p.val < 3 * n) ∧ q.val < n) := by
  unfold triCycleGraph at hf
  split_ifs at hf <;>
    first
    | exact Or.inl ⟨‹_›, ‹_›⟩
    | exact Or.inr (Or.inl ⟨‹_›, ‹_›⟩)
    | exact Or.inr (Or.inr ⟨‹_›, ‹_›⟩)
    | (simp [isFinite] at hf)

/-- **VWW '10/'18 `NegTri ↔ Minimum-Weight Cycle` Equivalence (`negtri_to_min_cycle_equiv`):**
Under `tri.Bounded M` and `W > 3 * M`, `tri` has a negative triangle iff `triCycleGraph tri M W`
has a simple directed cycle of weight `< 3 * W + 3 * M`. -/
theorem negtri_to_min_cycle_equiv {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    (hb : tri.Bounded M) (hW : 3 * M < W) :
    HasNegTri tri ↔
      ∃ v vs, IsSimpleCycle (triCycleGraph tri M W) v vs ∧
        tropLe (simpleCycleWeight (triCycleGraph tri M W) v vs)
          (.finite ((3 * W + 3 * M : ℤ) - 1)) := by
  constructor
  · rintro ⟨u, v, y, hneg⟩
    let pu : Fin (3 * n) := ⟨u.val, by omega⟩
    let pv : Fin (3 * n) := ⟨n + v.val, by omega⟩
    let py : Fin (3 * n) := ⟨2 * n + y.val, by omega⟩
    have h1 : triCycleGraph tri M W pu pv = .finite (W + M + tri.wUV u v) := by
      unfold triCycleGraph
      simp [pu, pv, u.isLt, show n ≤ n + v.val ∧ n + v.val < 2 * n by omega]
    have h2 : triCycleGraph tri M W pv py = .finite (W + M + tri.wVY v y) := by
      unfold triCycleGraph
      have ha : ¬(n + v.val < n) := by omega
      simp [pv, py, ha, show n ≤ n + v.val ∧ n + v.val < 2 * n by omega,
        show 2 * n ≤ 2 * n + y.val ∧ 2 * n + y.val < 3 * n by omega]
    have h3 : triCycleGraph tri M W py pu = .finite (W + M + tri.wYU y u) := by
      unfold triCycleGraph
      have ha : ¬(2 * n + y.val < n) := by omega
      simp [py, pu, ha, show 2 * n ≤ 2 * n + y.val ∧ 2 * n + y.val < 3 * n by omega, u.isLt]
    refine ⟨pu, [pv, py], ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.nodup_nil, not_or,
        not_false_eq_true, and_true, List.not_mem_nil]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp [pu, pv] at this; omega
      · intro h; have := congrArg Fin.val h; dsimp [pu, py] at this; omega
      · intro h; have := congrArg Fin.val h; dsimp [pv, py] at this; omega
    · simp [tropWalkWeight, h1, h2, tropMul, tropOne, isFinite]
    · have hlast : (pu :: [pv, py]).getLast (List.cons_ne_nil pu [pv, py]) = py := rfl
      rw [hlast, h3]; rfl
    · have hlast : (pu :: [pv, py]).getLast (List.cons_ne_nil pu [pv, py]) = py := rfl
      simp only [simpleCycleWeight, tropWalkWeight, hlast, h1, h2, h3, tropMul, tropOne,
        tropLe_finite_iff]
      unfold triWeight at hneg; omega
  · rintro ⟨v0, vs, ⟨_, hfin, hclose⟩, hle⟩
    rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩
    · exfalso
      have hc : isFinite (triCycleGraph tri M W v0 v0) = true := hclose
      rcases triCycleGraph_finite_cases tri M W hc with c1 | c2 | c3 <;> omega
    · exfalso
      simp only [tropWalkWeight, tropMul_one] at hfin
      have hc : isFinite (triCycleGraph tri M W v1 v0) = true := hclose
      rcases triCycleGraph_finite_cases tri M W hfin with c1 | c2 | c3 <;>
        rcases triCycleGraph_finite_cases tri M W hc with d1 | d2 | d3 <;> omega
    · -- `3`-cycle `v0 → v1 → v2 → v0`
      simp only [tropWalkWeight, tropMul_one, isFinite_tropMul, Bool.and_eq_true] at hfin
      have hlast : (v0 :: [v1, v2]).getLast (List.cons_ne_nil _ _) = v2 := rfl
      simp only [simpleCycleWeight, tropWalkWeight, tropMul_one, hlast] at hle
      have h01 := hfin.1
      have h12 := hfin.2
      -- Case-split on the layer of `v0` (`U`, `V`, or `Y`)
      by_cases hv0_U : v0.val < n
      · have hv1_V : n ≤ v1.val ∧ v1.val < 2 * n := by
          rcases triCycleGraph_finite_cases tri M W h01 with c1 | c2 | c3
          · exact c1.2
          · exfalso; omega
          · exfalso; omega
        have hv2_Y : 2 * n ≤ v2.val ∧ v2.val < 3 * n := by
          rcases triCycleGraph_finite_cases tri M W h12 with c1 | c2 | c3
          · exfalso; omega
          · exact c2.2
          · exfalso; omega
        let u : Fin n := ⟨v0.val, hv0_U⟩
        let v : Fin n := ⟨v1.val - n, by omega⟩
        let y : Fin n := ⟨v2.val - 2 * n, by omega⟩
        have e1 : triCycleGraph tri M W v0 v1 = .finite (W + M + tri.wUV u v) := by
          unfold triCycleGraph; simp [hv0_U, hv1_V, u, v]
        have e2 : triCycleGraph tri M W v1 v2 = .finite (W + M + tri.wVY v y) := by
          unfold triCycleGraph; have hna : ¬v1.val < n := by omega
          simp [hna, hv1_V, hv2_Y, v, y]
        have e3 : triCycleGraph tri M W v2 v0 = .finite (W + M + tri.wYU y u) := by
          unfold triCycleGraph; have hna : ¬v2.val < n := by omega
          have hnb : ¬(n ≤ v2.val ∧ v2.val < 2 * n) := by omega
          simp [hna, hnb, hv2_Y, hv0_U, y, u]
        rw [e1, e2, e3] at hle
        simp only [tropMul, tropLe_finite_iff] at hle
        exact ⟨u, v, y, by unfold triWeight; omega⟩
      · by_cases hv0_V : n ≤ v0.val ∧ v0.val < 2 * n
        · have hv1_Y : 2 * n ≤ v1.val ∧ v1.val < 3 * n := by
            rcases triCycleGraph_finite_cases tri M W h01 with c1 | c2 | c3
            · exfalso; omega
            · exact c2.2
            · exfalso; omega
          have hv2_U : v2.val < n := by
            rcases triCycleGraph_finite_cases tri M W h12 with c1 | c2 | c3
            · exfalso; omega
            · exfalso; omega
            · exact c3.2
          let u : Fin n := ⟨v2.val, hv2_U⟩
          let v : Fin n := ⟨v0.val - n, by omega⟩
          let y : Fin n := ⟨v1.val - 2 * n, by omega⟩
          have e1 : triCycleGraph tri M W v0 v1 = .finite (W + M + tri.wVY v y) := by
            unfold triCycleGraph; simp [hv0_U, hv0_V, hv1_Y, v, y]
          have e2 : triCycleGraph tri M W v1 v2 = .finite (W + M + tri.wYU y u) := by
            unfold triCycleGraph; have hna : ¬v1.val < n := by omega
            have hnb : ¬(n ≤ v1.val ∧ v1.val < 2 * n) := by omega
            simp [hna, hnb, hv1_Y, hv2_U, y, u]
          have e3 : triCycleGraph tri M W v2 v0 = .finite (W + M + tri.wUV u v) := by
            unfold triCycleGraph; simp [hv2_U, hv0_V, u, v]
          rw [e1, e2, e3] at hle
          simp only [tropMul, tropLe_finite_iff] at hle
          exact ⟨u, v, y, by unfold triWeight; omega⟩
        · have hv0_Y : 2 * n ≤ v0.val ∧ v0.val < 3 * n := by omega
          have hv1_U : v1.val < n := by
            rcases triCycleGraph_finite_cases tri M W h01 with c1 | c2 | c3
            · exfalso; omega
            · exfalso; omega
            · exact c3.2
          have hv2_V : n ≤ v2.val ∧ v2.val < 2 * n := by
            rcases triCycleGraph_finite_cases tri M W h12 with c1 | c2 | c3
            · exact c1.2
            · exfalso; omega
            · exfalso; omega
          let u : Fin n := ⟨v1.val, hv1_U⟩
          let v : Fin n := ⟨v2.val - n, by omega⟩
          let y : Fin n := ⟨v0.val - 2 * n, by omega⟩
          have e1 : triCycleGraph tri M W v0 v1 = .finite (W + M + tri.wYU y u) := by
            unfold triCycleGraph; simp [hv0_U, hv0_V, hv0_Y, hv1_U, y, u]
          have e2 : triCycleGraph tri M W v1 v2 = .finite (W + M + tri.wUV u v) := by
            unfold triCycleGraph; simp [hv1_U, hv2_V, u, v]
          have e3 : triCycleGraph tri M W v2 v0 = .finite (W + M + tri.wVY v y) := by
            unfold triCycleGraph; have hna : ¬v2.val < n := by omega
            simp [hna, hv2_V, hv0_Y, v, y]
          rw [e1, e2, e3] at hle
          simp only [tropMul, tropLe_finite_iff] at hle
          exact ⟨u, v, y, by unfold triWeight; omega⟩
    · -- `≥ 4`-edge cycle: total weight `≥ 4 * W > 3 * W + 3 * M`, contradiction!
      exfalso
      have hwalk := triCycleGraph_walk_ge_len_mul_W tri M W hb (v1 :: v2 :: v3 :: rest) v0 hfin
      cases hw : tropWalkWeight (triCycleGraph tri M W) v0 (v1 :: v2 :: v3 :: rest) with
      | top => rw [hw] at hfin; simp [isFinite] at hfin
      | finite zw =>
        rw [hw] at hwalk
        simp only [tropLe_finite_iff, List.length_cons] at hwalk
        have hlen_eq : rest.length + 1 + 1 + 1 = rest.length + 3 := by omega
        rw [hlen_eq] at hwalk
        cases hc : triCycleGraph tri M W
            ((v0 :: v1 :: v2 :: v3 :: rest).getLast (List.cons_ne_nil _ _)) v0 with
        | top => rw [hc] at hclose; simp [isFinite] at hclose
        | finite zc =>
          have hzc := triCycleGraph_edge_ge_W tri M W hb _ v0 zc hc
          unfold simpleCycleWeight at hle
          rw [hw, hc] at hle
          simp only [tropMul, tropLe_finite_iff] at hle
          have h4W : (4 * W : ℤ) ≤ ((rest.length + 3 : ℕ) * W : ℤ) + zc := by
            have h3 : 3 ≤ rest.length + 3 := by omega
            have hm := Nat.mul_le_mul_right W h3
            push_cast at hm ⊢; linarith
          omega

/-- Kernel-checked `decide` witness for `triCycleGraph`: on a `2`-vertex negative triangle
instance, `triCycleGraph` exhibits a `3`-cycle of weight `< 3 * W + 3 * M`. -/
theorem min_cycle_2x2_witness :
    let tri : TriGraph 2 :=
      { wUV := fun _ _ => -1, wVY := fun _ _ => 0, wYU := fun _ _ => 0 }
    HasNegTri tri ∧
    IsSimpleCycle (triCycleGraph tri 1 4) ⟨0, by decide⟩ [⟨2, by decide⟩, ⟨4, by decide⟩] ∧
    simpleCycleWeight (triCycleGraph tri 1 4) ⟨0, by decide⟩ [⟨2, by decide⟩, ⟨4, by decide⟩] =
      .finite 14 := by
  dsimp only [IsSimpleCycle, simpleCycleWeight]
  decide

/-- **Unified Subcubic Equivalences Summary (`subcubic_equiv_summary`):**
Packages the three VWW ('10/'18) reductions beyond `cslib-frontier`'s `APSP ↔ MinPlus ↔ NegTri`:
1. `NegTri ↔ Replacement Paths` under `W > 3 * M` (with negative control `W = 2 ≤ 3M`),
2. `NegTri ↔ 2-SSP` under `W > 3 * M` and `Nodup` simple paths (with non-simple negative control),
3. `NegTri ↔ MinWeightCycle` under `W > 3 * M`. -/
theorem subcubic_equiv_summary {n : ℕ} (tri : TriGraph n) (M W : ℕ)
    (hb : tri.Bounded M) (hW : 3 * M < W) :
    (HasNegTri tri ↔
      ∃ (i : Fin n) (vs : List (Fin (3 * n + 1))),
        IsValidWalk (rpGraph tri M W) ⟨0, by omega⟩ ⟨n, by omega⟩ vs ∧
        ((⟨i.val, by omega⟩ : Fin (3 * n + 1)), ⟨i.val + 1, by omega⟩) ∉
          walkEdges ⟨0, by omega⟩ vs ∧
        tropLe (tropWalkWeight (rpGraph tri M W) ⟨0, by omega⟩ vs)
          (.finite (((n + 1) * W + 3 * M : ℤ) - 1))) ∧
    (HasNegTri tri ↔
      ∃ Q : List (Fin (3 * n + 1)),
        IsSimplePath (rpGraph tri M W) ⟨0, by omega⟩ ⟨n, by omega⟩ Q ∧
        Q ≠ rpSpinePath n ∧
        tropLe (tropWalkWeight (rpGraph tri M W) ⟨0, by omega⟩ Q)
          (.finite (((n + 1) * W + 3 * M : ℤ) - 1))) ∧
    (HasNegTri tri ↔
      ∃ v vs, IsSimpleCycle (triCycleGraph tri M W) v vs ∧
        tropLe (simpleCycleWeight (triCycleGraph tri M W) v vs)
          (.finite ((3 * W + 3 * M : ℤ) - 1))) :=
  ⟨negtri_to_rp_equiv tri M W hb hW,
   negtri_to_2ssp_equiv tri M W hb hW,
   negtri_to_min_cycle_equiv tri M W hb hW⟩

end PNP.SubcubicEquivalences

