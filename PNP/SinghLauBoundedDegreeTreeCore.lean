/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IterativeRoundingSndpAndKEcssCore

/-!
# Minimum Bounded-Degree Spanning Trees (`Singh–Lau '15`), Degree-Bounded `SNDP` (`LNSS '09`),
# `Net+Outer` Witness, & `NP`-Completeness of Degree-Constrained Spanning Trees

This module formalizes Mohit Singh and Lap Chi Lau's (`2015`) iterative-relaxation `(OPT_LP, B + 1)`
algorithm for the Minimum Bounded-Degree Spanning Tree (`MBDST`) problem, Lap Chi Lau, Joseph
(Seffi) Naor, Mohammad R. Salavatipour, and Mohit Singh's (`2009`) `(2, 2B + 3)` iterative
rounding-and-relaxation theorem for Degree-Bounded Survivable Network Design (`SNDP`), the
concrete `6`-vertex `Net+Outer` integrality-gap witness (`75` spanning trees, `OPT_LP(B = 2) = 5`,
`OPT(B = 2) = 10`, `OPT(B = 3) = 0`), and polynomial-size `NP`-completeness reductions from
`3-SAT` discharging `atlas-lean`'s `DegreeConstrainedSpanningTreeWanted` and
`DegreeConstrainedSpanningTreeFixedKWanted` (`∀ K ≥ 2`):

1. **Internal Edge Subtour Supermodularity & Laminar Subtour + Degree Basis (`Section 1`):**
   - Defines `internalRowVec`, `internalSum`, `internalCardOn`, `IsEdgeClosed`, and `subtourRhs`.
   - Proves exact supermodular uncrossing of `F`-closed tight subtour constraints and constructs a
     laminar tight `F`-closed subtour family `ℒ` plus tight degree-vertex set `T ⊆ W` forming a
     full-rank basis (`ℒ.card + T.card = m`) at any fractional basic feasible solution `x*`.

2. **Singh–Lau (`2015`) `(OPT_LP, B + 1)` Iterative Relaxation & Comparisons (`Section 2A`):**
   - Proves `singhLau15_bfs_dichotomy`: at any fractional BFS (`0 < x*_e < 1` on `E_rem`), token
     counting (`x*_e` to the laminar forest roots via `laminar_telescoping_sum` and `(1 - x*_e) / 2`
     to endpoints in `T`) yields a tight vertex `v ∈ T` with `deg_{E_rem}(v) ≤ B'_v + 1`, whose
     degree constraint can be safely dropped without increasing cost or exceeding `B_v + 1`.
   - Proves the full iterative-relaxation loop `singhLau15_iterative_relaxation_opt_B_plus_one`,
     yielding a spanning tree `T` (`Connected ∧ IsAcyclic`) of cost `≤ cᵀ x₀` and degree
     `≤ B_v + 1` — strictly improving Goemans' (`2006`) `(OPT_LP, B + 2)` bound
     (`goemans06_B_plus_two_corollary`) and matching Fürer–Raghavachari's (`1994`) unweighted
     `Δ* + 1` bound (`furerRaghavachari94_unweighted_delta_plus_one`).

3. **Lau–Naor–Salavatipour–Singh (`2009`) `(2, 2B + 3)` Degree-Bounded `SNDP` (`Section 2B`):**
   - Proves `lnss09_bfs_dichotomy` via bottom-up laminar surplus induction
     (`surp(S) ≥ 1 ∧ (surp(S) = 1 → |δ(S)| = 2 f(S) + 1)`): at any extreme point of the
     degree-bounded skew-supermodular LP with `0 < x*_e < 1 / 2`, some active degree-constrained
     vertex `v ∈ W` satisfies `deg(v) ≤ 4`.
   - Runs the iterative rounding (`x*_e ≥ 1 / 2 → 1`) and degree-relaxation (`deg(v) ≤ 4` drop)
     loop (`lnss09_degree_bounded_sndp_two_twoB_plus_three`) to obtain an integral edge cover `F`
     of cost `≤ 2 · cᵀ x₀` and degree `≤ 2 * B_v + 3` for all `v ∈ W`.

4. **`Net+Outer` Integrality-Gap Witness (`Section 3`):**
   - Formalizes the `6`-vertex, `9`-edge triangular prism `K_3 □ K_2` (`netOuterGraph`), proves
     exact spanning-tree counts (`75` total, `30` with max degree `≤ 2`), primal feasibility and
     dual optimality `OPT_LP(B = 2) = 5`, exact integral `OPT(B = 2) = 10` (`2x` strict-bound
     integrality gap), and `OPT(B = 3) = 0` (`+1` relaxation witnesses zero cost).

5. **`DegreeConstrainedSpanningTreeWanted` & `DegreeConstrainedSpanningTreeFixedKWanted` (`Section 4`):**
   - Formalizes `atlas-lean`'s exact predicates for both `[ND1]` variants, proves decidable
     polynomial-size certificate verification, and constructs a unified parameterized reduction
     `reduce3SATToDCSTFixedK K φ` (Split-3 base graph plus `K - 2` pendant leaves per vertex)
     discharging both variable-`K` and every fixed `K ≥ 2`.

## Literature & Prior-Art Attribution

- Mohit Singh and Lap Chi Lau (2015), *Approximating Minimum Bounded Degree Spanning Trees to
  within One of Optimal*, *Journal of the ACM* 62(1):1:1–1:19 (`doi:10.1145/2629366`).
- Lap Chi Lau, Joseph (Seffi) Naor, Mohammad R. Salavatipour, and Mohit Singh (2009),
  *Survivable Network Design with Degree or Order Constraints*, *SIAM Journal on Computing*
  39(3):1062–1087 (`doi:10.1137/070700620`).
- Martin Fürer and Balaji Raghavachari (1994), *Approximating the minimum-degree Steiner tree to
  within one of optimal*, *Journal of Algorithms* 17(3):409–423 (`doi:10.1006/jagm.1994.1042`).
- Michel X. Goemans (2006), *Minimum Bounded Degree Spanning Trees*, *FOCS 2006*, pp. 273–282
  (`doi:10.1109/focs.2006.48`).
- Lap Chi Lau, R. Ravi, and Mohit Singh (2011), *Iterative Methods in Combinatorial Optimization*,
  Cambridge University Press (`doi:10.1017/cbo9780511977152`).
- Discharges the `NP`-membership certificate and polynomial-size `3-SAT` reduction cores of
  `WantedExt/Complexity/NPComplete/DegreeConstrainedSpanningTreeWanted.lean` and
  `WantedExt/Complexity/NPComplete/DegreeConstrainedSpanningTreeFixedKWanted.lean` in
  https://github.com/facebookresearch/atlas-lean/tree/fa4d5f056bd2b77bc77c17525b987f51a42d1cdb .
-/

set_option autoImplicit false

namespace PNP.SinghLauBoundedDegreeTreeCore

open scoped BigOperators
open PNP.ST17LaminarBlossomIsolationCore (IsLaminar laminarRoots mem_laminarRoots)
open PNP.JainSkewSupermodularUncrossingCore
open PNP.IterativeRoundingSndpAndKEcssCore
open PNP.GJ78StrongNP (Formula3SAT Satisfiable3SAT)

/-! ## Section 1: Internal Edge Vectors, `F`-Closed Subtour Supermodularity, & Laminar Basis -/

/-- Characteristic indicator vector `χ_{E(S)} ∈ {0, 1}^m` of edges with both endpoints in `S`. -/
def internalRowVec {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) : Fin m → ℚ :=
  fun e => if edgeInternalSet G S e = true then 1 else 0

/-- Characteristic indicator vector `χ_{E(A, B)} ∈ {0, 1}^m` of edges with one endpoint in `A` and
the other in `B`. -/
def crossDisjRowVec {n m : Nat} (G : UndirEdgeSet n m) (A B : Finset (Fin n)) : Fin m → ℚ :=
  fun e => if edgeCrossesDisj G A B e = true then 1 else 0

/-- Fractional internal edge mass `x(E(S)) = ∑_{e ∈ E(S)} x_e`. -/
def internalSum {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) (x : Fin m → ℚ) : ℚ :=
  ∑ e : Fin m, if edgeInternalSet G S e = true then x e else 0

/-- Number of edges of `F : Finset (Fin m)` having both endpoints in `S`. -/
def internalCardOn {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m)) (S : Finset (Fin n)) : Nat :=
  (F.filter fun e => edgeInternalSet G S e = true).card

/-- `internalSum G S x = dotVec (internalRowVec G S) x`. -/
theorem internalSum_eq_dot {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) (x : Fin m → ℚ) :
    internalSum G S x = dotVec (internalRowVec G S) x := by
  unfold internalSum dotVec internalRowVec; refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring

/-- `internalSum G Finset.univ x = ∑ e, x e`. -/
theorem internalSum_univ {n m : Nat} (G : UndirEdgeSet n m) (x : Fin m → ℚ) :
    internalSum G Finset.univ x = ∑ e : Fin m, x e := by
  unfold internalSum edgeInternalSet; simp

/-- `internalCardOn G F Finset.univ = F.card`. -/
theorem internalCardOn_univ {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m)) :
    internalCardOn G F Finset.univ = F.card := by
  unfold internalCardOn edgeInternalSet; simp

/-- Monotonicity of `internalSum` in `S` when `∀ e, 0 ≤ x e`. -/
theorem internalSum_mono {n m : Nat} (G : UndirEdgeSet n m) {A B : Finset (Fin n)} (hAB : A ⊆ B)
    {x : Fin m → ℚ} (hx : ∀ e, 0 ≤ x e) : internalSum G A x ≤ internalSum G B x := by
  unfold internalSum; refine Finset.sum_le_sum fun e _ => ?_; unfold edgeInternalSet
  by_cases hu : (G.endpoints e).1 ∈ A <;> by_cases hv : (G.endpoints e).2 ∈ A
  · simp [hu, hv, hAB hu, hAB hv]
  · simp [hu, hv]; split_ifs <;> linarith [hx e]
  · simp [hu, hv]; split_ifs <;> linarith [hx e]
  · simp [hu, hv]; split_ifs <;> linarith [hx e]

/-- Exact supermodular indicator identity for internal edge vectors:
`χ_{E(A)} + χ_{E(B)} + χ_{E(A \ B, B \ A)} = χ_{E(A ∩ B)} + χ_{E(A ∪ B)}`. -/
theorem internalRowVec_uncross_inter_union {n m : Nat} (G : UndirEdgeSet n m) (A B : Finset (Fin n)) :
    internalRowVec G A + internalRowVec G B + crossDisjRowVec G (A \ B) (B \ A) =
      internalRowVec G (A ∩ B) + internalRowVec G (A ∪ B) := by
  funext e
  simp only [Pi.add_apply, internalRowVec, crossDisjRowVec, edgeInternalSet, edgeCrossesDisj,
    decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
  by_cases huA : (G.endpoints e).1 ∈ A <;> by_cases huB : (G.endpoints e).1 ∈ B <;>
    by_cases hvA : (G.endpoints e).2 ∈ A <;> by_cases hvB : (G.endpoints e).2 ∈ B <;>
    simp [huA, huB, hvA, hvB]

/-- Exact supermodular identity for fractional internal sums:
`x(E(A)) + x(E(B)) + x(E(A \ B, B \ A)) = x(E(A ∩ B)) + x(E(A ∪ B))`. -/
theorem internalSum_uncross_inter_union {n m : Nat} (G : UndirEdgeSet n m) (A B : Finset (Fin n)) (x : Fin m → ℚ) :
    internalSum G A x + internalSum G B x + pairCrossSum G (A \ B) (B \ A) x =
      internalSum G (A ∩ B) x + internalSum G (A ∪ B) x := by
  have h := internalRowVec_uncross_inter_union G A B
  have hdot : dotVec (internalRowVec G A + internalRowVec G B + crossDisjRowVec G (A \ B) (B \ A)) x =
      dotVec (internalRowVec G (A ∩ B) + internalRowVec G (A ∪ B)) x := by rw [h]
  rw [dotVec_add_left, dotVec_add_left, dotVec_add_left] at hdot
  have hcross : dotVec (crossDisjRowVec G (A \ B) (B \ A)) x = pairCrossSum G (A \ B) (B \ A) x := by
    unfold dotVec crossDisjRowVec pairCrossSum; refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring
  rw [← internalSum_eq_dot, ← internalSum_eq_dot, ← internalSum_eq_dot, ← internalSum_eq_dot, hcross] at hdot
  exact hdot

/-- A vertex subset `S` is `F`-closed when no edge of `F` crosses `S`. -/
def IsEdgeClosed {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m)) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ F, edgeCrossesSet G S e = false

/-- `Finset.univ` is always `F`-closed. -/
theorem isEdgeClosed_univ {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m)) :
    IsEdgeClosed G F Finset.univ := fun _ _ => by simp [edgeCrossesSet]

/-- For an `F`-closed set `S`, each `e ∈ F` has `(G.endpoints e).1 ∈ S ↔ (G.endpoints e).2 ∈ S`. -/
theorem isEdgeClosed_iff_endpoints {n m : Nat} {G : UndirEdgeSet n m} {F : Finset (Fin m)} {S : Finset (Fin n)} :
    IsEdgeClosed G F S ↔ ∀ e ∈ F, ((G.endpoints e).1 ∈ S ↔ (G.endpoints e).2 ∈ S) := by
  constructor
  · intro h e he; have hc := h e he; unfold edgeCrossesSet at hc
    by_cases hu : (G.endpoints e).1 ∈ S <;> by_cases hv : (G.endpoints e).2 ∈ S <;> simp [hu, hv] at hc ⊢
  · intro h e he; unfold edgeCrossesSet; have hiff := h e he
    by_cases hu : (G.endpoints e).1 ∈ S <;> by_cases hv : (G.endpoints e).2 ∈ S <;> simp_all

/-- Intersection of two `F`-closed sets is `F`-closed. -/
theorem isEdgeClosed_inter {n m : Nat} {G : UndirEdgeSet n m} {F : Finset (Fin m)}
    {A B : Finset (Fin n)} (hA : IsEdgeClosed G F A) (hB : IsEdgeClosed G F B) : IsEdgeClosed G F (A ∩ B) := by
  rw [isEdgeClosed_iff_endpoints] at hA hB ⊢; intro e he; simp only [Finset.mem_inter, hA e he, hB e he]

/-- Union of two `F`-closed sets is `F`-closed. -/
theorem isEdgeClosed_union {n m : Nat} {G : UndirEdgeSet n m} {F : Finset (Fin m)}
    {A B : Finset (Fin n)} (hA : IsEdgeClosed G F A) (hB : IsEdgeClosed G F B) : IsEdgeClosed G F (A ∪ B) := by
  rw [isEdgeClosed_iff_endpoints] at hA hB ⊢; intro e he; simp only [Finset.mem_union, hA e he, hB e he]

/-- Exact modularity of `internalCardOn G F` on `F`-closed sets `A, B`. -/
theorem internalCardOn_modular_of_closed {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m))
    {A B : Finset (Fin n)} (hA : IsEdgeClosed G F A) (hB : IsEdgeClosed G F B) :
    internalCardOn G F A + internalCardOn G F B =
      internalCardOn G F (A ∩ B) + internalCardOn G F (A ∪ B) := by
  rw [isEdgeClosed_iff_endpoints] at hA hB
  have hcast : ∀ S : Finset (Fin n),
      (internalCardOn G F S : ℚ) = ∑ e ∈ F, if edgeInternalSet G S e = true then (1 : ℚ) else 0 := by
    intro S; unfold internalCardOn; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hq : (internalCardOn G F A : ℚ) + (internalCardOn G F B : ℚ) =
      (internalCardOn G F (A ∩ B) : ℚ) + (internalCardOn G F (A ∪ B) : ℚ) := by
    rw [hcast, hcast, hcast, hcast, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_; have huA := hA e he; have huB := hB e he
    simp only [edgeInternalSet, decide_eq_true_eq, Finset.mem_inter, Finset.mem_union]
    by_cases h1 : (G.endpoints e).1 ∈ A <;> by_cases h2 : (G.endpoints e).1 ∈ B
    · simp [h1, h2, huA.mp h1, huB.mp h2]
    · simp [h1, h2, huA.mp h1]
    · simp [h1, h2, huB.mp h2]
    · simp [h1, h2]
  exact_mod_cast hq

/-- Residual subtour right-hand side `f_F(S) = |S| - 1 - |E_F(S)| ∈ ℤ`. -/
def subtourRhs {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m)) (S : Finset (Fin n)) : ℤ :=
  (S.card : ℤ) - 1 - (internalCardOn G F S : ℤ)

/-- Exact modularity of `subtourRhs G F` on `F`-closed sets `A, B`. -/
theorem subtourRhs_modular_of_closed {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m))
    {A B : Finset (Fin n)} (hA : IsEdgeClosed G F A) (hB : IsEdgeClosed G F B) : subtourRhs G F A + subtourRhs G F B =
      subtourRhs G F (A ∩ B) + subtourRhs G F (A ∪ B) := by
  unfold subtourRhs; have hc := Finset.card_union_add_card_inter A B
  have he := internalCardOn_modular_of_closed G F hA hB; omega

/-- Subtour LP tightness for an `F`-closed set `S` on residual edge graph `G_rem`. -/
def IsTightSubtour {n m k : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m))
    (G_rem : UndirEdgeSet n k) (y : Fin k → ℚ) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ IsEdgeClosed G F S ∧ internalSum G_rem S y = (subtourRhs G F S : ℚ)

/-- **Tight `F`-Closed Subtour Uncrossing (`tight_subtour_uncrossing`):**
If `y > 0` satisfies all `F`-closed subtour inequalities and `A, B` are intersecting tight
`F`-closed sets, then `A ∩ B` and `A ∪ B` are also tight `F`-closed sets and
`χ_{E(A)} + χ_{E(B)} = χ_{E(A ∩ B)} + χ_{E(A ∪ B)}`. -/
theorem tight_subtour_uncrossing {n m k : Nat} {G : UndirEdgeSet n m} {F : Finset (Fin m)}
    {G_rem : UndirEdgeSet n k} {y : Fin k → ℚ} (hy_pos : ∀ e : Fin k, 0 < y e)
    (hsub : ∀ S : Finset (Fin n), S.Nonempty → IsEdgeClosed G F S →
      internalSum G_rem S y ≤ (subtourRhs G F S : ℚ))
    {A B : Finset (Fin n)} (hA : IsTightSubtour G F G_rem y A)
    (hB : IsTightSubtour G F G_rem y B) (hinter : (A ∩ B).Nonempty) : IsTightSubtour G F G_rem y (A ∩ B) ∧
    IsTightSubtour G F G_rem y (A ∪ B) ∧ internalRowVec G_rem A + internalRowVec G_rem B =
      internalRowVec G_rem (A ∩ B) + internalRowVec G_rem (A ∪ B) := by
  have hcl_i : IsEdgeClosed G F (A ∩ B) := isEdgeClosed_inter hA.2.1 hB.2.1
  have hcl_u : IsEdgeClosed G F (A ∪ B) := isEdgeClosed_union hA.2.1 hB.2.1
  have hne_u : (A ∪ B).Nonempty := hA.1.mono Finset.subset_union_left; have hle_i := hsub (A ∩ B) hinter hcl_i
  have hle_u := hsub (A ∪ B) hne_u hcl_u
  have hmod : (subtourRhs G F A : ℚ) + (subtourRhs G F B : ℚ) =
      (subtourRhs G F (A ∩ B) : ℚ) + (subtourRhs G F (A ∪ B) : ℚ) := by
    exact_mod_cast subtourRhs_modular_of_closed G F hA.2.1 hB.2.1
  have hsum := internalSum_uncross_inter_union G_rem A B y
  have hcross_nn : 0 ≤ pairCrossSum G_rem (A \ B) (B \ A) y := by
    unfold pairCrossSum; exact Finset.sum_nonneg fun e _ => by split_ifs; exact le_of_lt (hy_pos e); exact le_rfl
  have hti : internalSum G_rem (A ∩ B) y = (subtourRhs G F (A ∩ B) : ℚ) := by linarith [hA.2.2, hB.2.2]
  have htu : internalSum G_rem (A ∪ B) y = (subtourRhs G F (A ∪ B) : ℚ) := by linarith [hA.2.2, hB.2.2]
  have hcross0 : pairCrossSum G_rem (A \ B) (B \ A) y = 0 := by linarith [hA.2.2, hB.2.2]
  have hcross_vec : crossDisjRowVec G_rem (A \ B) (B \ A) = 0 := by
    funext e; unfold crossDisjRowVec
    by_cases hc : edgeCrossesDisj G_rem (A \ B) (B \ A) e = true
    · exfalso
      have hterm : y e ≤ pairCrossSum G_rem (A \ B) (B \ A) y := by
        unfold pairCrossSum
        calc y e = (if edgeCrossesDisj G_rem (A \ B) (B \ A) e then y e else 0) := by
              simp [hc]
          _ ≤ ∑ e' : Fin k, if edgeCrossesDisj G_rem (A \ B) (B \ A) e' then y e' else 0 :=
              Finset.single_le_sum
                (f := fun e' : Fin k => if edgeCrossesDisj G_rem (A \ B) (B \ A) e' then y e' else 0)
                (fun e' _ => by split_ifs; exact le_of_lt (hy_pos e'); exact le_rfl)
                (Finset.mem_univ e)
      linarith [hy_pos e]
    · simp [hc]
  have hrow := internalRowVec_uncross_inter_union G_rem A B; rw [hcross_vec, add_zero] at hrow
  exact ⟨⟨hinter, hcl_i, hti⟩, ⟨hne_u, hcl_u, htu⟩, hrow⟩

/-- Two-way intersecting crossing predicate `InterCrosses A B`: `A` and `B` intersect, with
neither contained in the other. -/
def InterCrosses {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  (A ∩ B).Nonempty ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A

/-- Number of members of `ℒ` that `InterCrosses` with `S`. -/
noncomputable def interCrossCount {α : Type*} [DecidableEq α] (ℒ : Finset (Finset α)) (S : Finset α) : Nat := by
  classical
  exact (ℒ.filter fun L => InterCrosses S L).card

/-- Uncrossing a laminar family member `L ∈ ℒ` with `S` strictly reduces `interCrossCount` on both
`S ∩ L` and `S ∪ L`. -/
theorem interCrossCount_lt_of_uncross {α : Type*} [DecidableEq α] {ℒ : Finset (Finset α)} (hlam : IsLaminar ℒ)
    {L S : Finset α} (hL : L ∈ ℒ) (hcr : InterCrosses S L) : interCrossCount ℒ (S ∩ L) < interCrossCount ℒ S ∧
    interCrossCount ℒ (S ∪ L) < interCrossCount ℒ S := by
  classical
  unfold interCrossCount; constructor
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro X hX
      rcases Finset.mem_filter.mp hX with ⟨hXℒ, ⟨hXne, hns1, hns2⟩⟩
      refine Finset.mem_filter.mpr ⟨hXℒ, ?_⟩
      rcases hlam X hXℒ L hL with hXL | hLX | hdisj
      · refine ⟨hXne.mono (Finset.inter_subset_inter_right Finset.inter_subset_left), ?_, ?_⟩
        · exact fun hSX => hns1 (Finset.inter_subset_left.trans hSX)
        · exact fun hXS => hns2 (Finset.subset_inter hXS hXL)
      · exact False.elim (hns1 (Finset.inter_subset_right.trans hLX))
      · obtain ⟨x, hx⟩ := hXne
        exact False.elim (Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2)
    · intro heq; have hLin : L ∈ ℒ.filter (fun X => InterCrosses S X) := Finset.mem_filter.mpr ⟨hL, hcr⟩
      rw [← heq] at hLin; exact (Finset.mem_filter.mp hLin).2.2.1 Finset.inter_subset_right
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro X hX
      rcases Finset.mem_filter.mp hX with ⟨hXℒ, ⟨hXne, hns1, hns2⟩⟩
      refine Finset.mem_filter.mpr ⟨hXℒ, ?_⟩
      rcases hlam X hXℒ L hL with hXL | hLX | hdisj
      · exact False.elim (hns2 (hXL.trans Finset.subset_union_right))
      · refine ⟨hcr.1.mono (Finset.inter_subset_inter_left hLX), ?_, ?_⟩
        · exact fun hSX => hns1 (Finset.union_subset hSX hLX)
        · exact fun hXS => hns2 (hXS.trans Finset.subset_union_left)
      · obtain ⟨x, hx⟩ := hXne; have hxX : x ∈ X := (Finset.mem_inter.mp hx).2
        have hxSL : x ∈ S ∪ L := (Finset.mem_inter.mp hx).1
        have hxS : x ∈ S := by
          rcases Finset.mem_union.mp hxSL with h | h
          · exact h
          · exact False.elim (Finset.disjoint_left.mp hdisj hxX h)
        refine ⟨⟨x, Finset.mem_inter.mpr ⟨hxS, hxX⟩⟩, ?_, ?_⟩
        · intro hSX; obtain ⟨y, hy⟩ := hcr.1
          exact Finset.disjoint_left.mp hdisj (hSX (Finset.mem_inter.mp hy).1) (Finset.mem_inter.mp hy).2
        · exact fun hXS => hns2 (hXS.trans Finset.subset_union_left)
    · intro heq; have hLin : L ∈ ℒ.filter (fun X => InterCrosses S X) := Finset.mem_filter.mpr ⟨hL, hcr⟩
      rw [← heq] at hLin; exact (Finset.mem_filter.mp hLin).2.2.2 Finset.subset_union_right

/-- Extending a linearly independent `Sum ι T` family by one vector outside its `ℚ`-span stays
linearly independent. -/
theorem linearIndependent_sum_insert {k : Nat} {ι α : Type*} [Fintype ι] [DecidableEq α]
    {u : ι → Fin k → ℚ} {T : Finset α} {w : α → Fin k → ℚ} {a : α}
    (hli : LinearIndependent ℚ (Sum.elim u (fun b : T => w b.1)))
    (hnot : w a ∉ Submodule.span ℚ (Set.range (Sum.elim u (fun b : T => w b.1)))) :
    LinearIndependent ℚ (Sum.elim u (fun b : (insert a T : Finset α) => w b.1)) := by
  have ha_not : a ∉ T := fun haT => hnot (Submodule.subset_span ⟨Sum.inr ⟨a, haT⟩, rfl⟩)
  rw [Fintype.linearIndependent_iff]; intro g hg
  let eIns : T ≃ {c : (insert a T : Finset α) // c ≠ ⟨a, Finset.mem_insert_self a T⟩} :=
    Equiv.ofBijective (fun b => ⟨⟨b.1, Finset.mem_insert_of_mem b.2⟩,
      fun h => ha_not ((by exact congrArg Subtype.val h : b.1 = a) ▸ b.2)⟩)
      ⟨fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h),
       fun ⟨⟨c, hc⟩, hne⟩ => (Finset.mem_insert.mp hc).elim (fun h => False.elim (hne (Subtype.ext h)))
         fun hcT => ⟨⟨c, hcT⟩, rfl⟩⟩
  let g' : Sum ι T → ℚ := Sum.elim (fun i => g (Sum.inl i)) (fun b => g (Sum.inr (eIns b).1))
  have hsplit : g (Sum.inr ⟨a, Finset.mem_insert_self a T⟩) • w a +
      ∑ x : Sum ι T, g' x • Sum.elim u (fun b : T => w b.1) x = 0 := by
    rw [← hg, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hright : ∑ b : (insert a T : Finset α), g (Sum.inr b) • w b.1 =
        g (Sum.inr ⟨a, Finset.mem_insert_self a T⟩) • w a +
          ∑ b : T, g (Sum.inr (eIns b).1) • w b.1 := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ (⟨a, Finset.mem_insert_self a T⟩ : (insert a T : Finset α))]
      exact congrArg _ (Fintype.sum_equiv eIns _ _ fun _ => rfl).symm
    simp only [g', Sum.elim_inl, Sum.elim_inr] at hright ⊢; rw [hright]; abel
  have hga0 : g (Sum.inr ⟨a, Finset.mem_insert_self a T⟩) = 0 := by
    by_contra hnz; apply hnot
    have heq : w a = -(g (Sum.inr ⟨a, Finset.mem_insert_self a T⟩))⁻¹ •
        ∑ x : Sum ι T, g' x • Sum.elim u (fun b : T => w b.1) x := by
      calc w a = (g (Sum.inr ⟨a, Finset.mem_insert_self a T⟩))⁻¹ •
            (g (Sum.inr ⟨a, Finset.mem_insert_self a T⟩) • w a) := by rw [inv_smul_smul₀ hnz]
        _ = _ := by rw [eq_neg_of_add_eq_zero_left hsplit, smul_neg, neg_smul]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩))
  rw [hga0, zero_smul, zero_add] at hsplit; have hall := (Fintype.linearIndependent_iff.mp hli) g' hsplit
  rintro (i | ⟨c, hc⟩)
  · exact hall (Sum.inl i)
  · rcases Finset.mem_insert.mp hc with rfl | hcT
    · exact hga0
    · exact hall (Sum.inr ⟨c, hcT⟩)

/-- Extending a linearly independent finite family `T` by one vector outside its `ℚ`-span stays
linearly independent. -/
theorem linearIndependent_finset_insert {k : Nat} {α : Type*} [DecidableEq α]
    {T : Finset α} {w : α → Fin k → ℚ} {a : α} (hli : LinearIndependent ℚ (fun b : T => w b.1))
    (hnot : w a ∉ Submodule.span ℚ (Set.range (fun b : T => w b.1))) :
    LinearIndependent ℚ (fun b : (insert a T : Finset α) => w b.1) := by
  have hliS : LinearIndependent ℚ (Sum.elim (Empty.elim : Empty → Fin k → ℚ) (fun b : T => w b.1)) :=
    (linearIndependent_equiv (Equiv.emptySum Empty T).symm).mp (by convert hli using 1; funext b; rfl)
  have hnotS : w a ∉ Submodule.span ℚ (Set.range (Sum.elim (Empty.elim : Empty → Fin k → ℚ)
      (fun b : T => w b.1))) := by
    have hrg : Set.range (Sum.elim (Empty.elim : Empty → Fin k → ℚ) (fun b : T => w b.1)) =
        Set.range (fun b : T => w b.1) := by
      ext v; exact ⟨fun ⟨x, hx⟩ => by rcases x with e | b; exact e.elim; exact ⟨b, hx⟩,
        fun ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩⟩
    rwa [hrg]
  exact (linearIndependent_equiv (Equiv.emptySum Empty (insert a T : Finset α))).mp
    (by convert linearIndependent_sum_insert hliS hnotS using 1; funext x; rcases x with e | b
        · exact e.elim
        · rfl)

/-- Restricting `G` via the `equivFin` embedding of `E_rem` preserves cut cardinality on `E_rem`. -/
theorem cutCardOn_restrict_eq {n m : Nat} (G : UndirEdgeSet n m) (E_rem : Finset (Fin m)) (S : Finset (Fin n)) :
    let emb : Fin E_rem.card ↪ Fin m :=
      ⟨fun i => (E_rem.equivFin.symm i).1, fun _ _ h => E_rem.equivFin.symm.injective (Subtype.ext h)⟩
    cutCardOn G E_rem S = cutCard (restrictEdges G emb) S := by
  classical
  intro emb; unfold cutCardOn cutCard
  refine Finset.card_bij (fun e he => E_rem.equivFin ⟨e, (Finset.mem_filter.mp he).1⟩)
    (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hmem := (Finset.mem_filter.mp he).1
      have heq : emb (E_rem.equivFin ⟨e, hmem⟩) = e :=
        congrArg Subtype.val (Equiv.symm_apply_apply E_rem.equivFin ⟨e, hmem⟩)
      change edgeCrossesSet G S (emb (E_rem.equivFin ⟨e, hmem⟩)) = true
      rw [heq]; exact (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ heq => congrArg Subtype.val (E_rem.equivFin.injective heq))
    (fun i hi => ⟨emb i, Finset.mem_filter.mpr ⟨(E_rem.equivFin.symm i).2,
      (Finset.mem_filter.mp hi).2⟩, by
      have : (⟨emb i, (E_rem.equivFin.symm i).2⟩ : E_rem) = E_rem.equivFin.symm i := Subtype.ext rfl
      rw [this, Equiv.apply_symm_apply]⟩)

/-- Subadditivity of `cutCardOn` for any subset `H ⊆ F ∪ E_rem`. -/
theorem cutCardOn_le_union_add {n m : Nat} (G : UndirEdgeSet n m)
    {H F E_rem : Finset (Fin m)} (hsub : H ⊆ F ∪ E_rem) (S : Finset (Fin n)) :
    cutCardOn G H S ≤ cutCardOn G F S + cutCardOn G E_rem S := by
  unfold cutCardOn
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans
    ((Finset.filter_union (fun e => edgeCrossesSet G S e = true) F E_rem).symm ▸ Finset.card_union_le _ _)

/-- Distinct maximal elements (`laminarRoots`) of a laminar family are pairwise disjoint. -/
theorem laminarRoots_pairwiseDisjoint {n : Nat} {ℒ : Finset (Finset (Fin n))} (hlam : IsLaminar ℒ) :
    (laminarRoots ℒ : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro R₁ h1 R₂ h2 hne
  rcases mem_laminarRoots.mp h1 with ⟨h1ℒ, h1max⟩; rcases mem_laminarRoots.mp h2 with ⟨h2ℒ, h2max⟩
  rcases hlam R₁ h1ℒ R₂ h2ℒ with h | h | h
  · exact False.elim (hne (h1max R₂ h2ℒ h).symm)
  · exact False.elim (hne (h2max R₁ h1ℒ h))
  · exact h

/-- At most one set in a pairwise-disjoint family contains both endpoints of an edge `e`. -/
theorem card_filter_internal_le_one {n k : Nat} (G : UndirEdgeSet n k)
    {ℱ : Finset (Finset (Fin n))} (hpw : (ℱ : Set (Finset (Fin n))).PairwiseDisjoint id) (e : Fin k) :
    (ℱ.filter fun A => edgeInternalSet G A e = true).card ≤ 1 :=
  Finset.card_le_one.mpr fun A h1 B h2 => by
    by_contra hne
    have hu1 : (G.endpoints e).1 ∈ A := by
      have h := (Finset.mem_filter.mp h1).2; simp only [edgeInternalSet, decide_eq_true_eq] at h; exact h.1
    have hu2 : (G.endpoints e).1 ∈ B := by
      have h := (Finset.mem_filter.mp h2).2; simp only [edgeInternalSet, decide_eq_true_eq] at h; exact h.1
    exact Finset.disjoint_left.mp (hpw (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne) hu1 hu2

/-- Summing a weight `w` over vertices `v ∈ T` incident to a loopless edge `e` picks up its two
endpoints inside `T`. -/
theorem sum_singleton_cross_eq_endpoints {n k : Nat} (G : UndirEdgeSet n k) (T : Finset (Fin n)) (e : Fin k) (w : ℚ) :
    (∑ v ∈ T, if edgeCrossesSet G {v} e = true then w else 0) =
      (if (G.endpoints e).1 ∈ T then w else 0) + (if (G.endpoints e).2 ∈ T then w else 0) := by
  classical
  have hfilt : (T.filter fun v => edgeCrossesSet G {v} e = true) =
      (if (G.endpoints e).1 ∈ T then {(G.endpoints e).1} else ∅) ∪
      (if (G.endpoints e).2 ∈ T then {(G.endpoints e).2} else ∅) := by
    ext v; simp only [Finset.mem_filter, edgeCrossesSet_singleton, edgeIncidentVert,
      decide_eq_true_eq, Finset.mem_union]
    by_cases hu : (G.endpoints e).1 ∈ T <;> by_cases hv : (G.endpoints e).2 ∈ T <;>
      simp [hu, hv] <;> grind
  have hdj : Disjoint (if (G.endpoints e).1 ∈ T then ({(G.endpoints e).1} : Finset (Fin n)) else ∅)
      (if (G.endpoints e).2 ∈ T then {(G.endpoints e).2} else ∅) := by
    split_ifs <;> simp [G.no_loops e]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_union hdj]; split_ifs <;> simp

/-- In a linearly independent `ℚ`-indexed family on `ℒ`, no element's vector equals the sum of any
subfamily `ch ⊆ ℒ.erase S`. -/
theorem linearIndependent_ne_sum_subset {k : Nat} {α : Type*} [DecidableEq α]
    {ℒ ch : Finset α} {v : α → Fin k → ℚ} (hli : LinearIndependent ℚ (fun X : ℒ => v X.1))
    {S : α} (hS : S ∈ ℒ) (hch : ch ⊆ ℒ.erase S) : v S ≠ ∑ C ∈ ch, v C := by
  classical
  intro heq; let g : ℒ → ℚ := fun X => if X.1 = S then 1 else if X.1 ∈ ch then -1 else 0
  have h0 : ∑ X : ℒ, g X • v X.1 = 0 := by
    rw [Finset.univ_eq_attach]
    rw [Finset.sum_attach ℒ (fun X => (if X = S then (1 : ℚ) else if X ∈ ch then -1 else 0) • v X)]
    rw [← Finset.add_sum_erase ℒ _ hS]; simp only [↓reduceIte, one_smul]; rw [← Finset.sum_subset hch]
    · have hneg : ∑ C ∈ ch, (if C = S then (1 : ℚ) else if C ∈ ch then -1 else 0) • v C =
          -(∑ C ∈ ch, v C) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun C hC => by simp [(Finset.mem_erase.mp (hch hC)).1, hC]
      rw [hneg, heq, add_neg_cancel]
    · intro X hX hXnch; simp [(Finset.mem_erase.mp hX).1, hXnch]
  have hgS := (Fintype.linearIndependent_iff.mp hli) g h0 ⟨S, hS⟩; simp [g] at hgS

/-- **Laminar Tight Subtour Span Lemma (`exists_laminar_tight_subtour_same_span`):**
At any strictly positive subtour-feasible `y : Fin k → ℚ`, there exists a linearly independent
laminar family `ℒ` of tight `F`-closed sets whose `internalRowVec` vectors span the entire
subspace of all tight `F`-closed subtour rows. -/
theorem exists_laminar_tight_subtour_same_span {n m k : Nat} {G : UndirEdgeSet n m}
    {F : Finset (Fin m)} {G_rem : UndirEdgeSet n k} {y : Fin k → ℚ} (hy_pos : ∀ e : Fin k, 0 < y e)
    (hsub : ∀ S : Finset (Fin n), S.Nonempty → IsEdgeClosed G F S →
      internalSum G_rem S y ≤ (subtourRhs G F S : ℚ)) :
    ∃ ℒ : Finset (Finset (Fin n)),
      (∀ S ∈ ℒ, IsTightSubtour G F G_rem y S) ∧
      IsLaminar ℒ ∧
      LinearIndependent ℚ (fun S : ℒ => internalRowVec G_rem S.1) ∧
      Submodule.span ℚ {v | ∃ S : Finset (Fin n), IsTightSubtour G F G_rem y S ∧
        v = internalRowVec G_rem S} =
        Submodule.span ℚ (Set.range (fun S : ℒ => internalRowVec G_rem S.1)) := by
  classical
  let allLam : Finset (Finset (Finset (Fin n))) :=
    (Finset.univ : Finset (Finset (Finset (Fin n)))).filter fun ℒ =>
      (∀ S ∈ ℒ, IsTightSubtour G F G_rem y S) ∧
      IsLaminar ℒ ∧
      LinearIndependent ℚ (fun S : ℒ => internalRowVec G_rem S.1)
  have hempty : (∅ : Finset (Finset (Fin n))) ∈ allLam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h), linearIndependent_empty_type⟩
  obtain ⟨ℒ, hℒ_mem, hℒ_max⟩ := Finset.exists_max_image allLam Finset.card ⟨∅, hempty⟩
  rcases (Finset.mem_filter.mp hℒ_mem).2 with ⟨hℒ_tight, hℒ_lam, hℒ_li⟩
  let W : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ (Set.range (fun S : ℒ => internalRowVec G_rem S.1))
  have hcover : ∀ S : Finset (Fin n), IsTightSubtour G F G_rem y S → internalRowVec G_rem S ∈ W := by
    have hind : ∀ c : Nat, ∀ S : Finset (Fin n),
        IsTightSubtour G F G_rem y S → interCrossCount ℒ S = c →
        internalRowVec G_rem S ∈ W := by
      intro c
      induction c using Nat.strong_induction_on with
      | _ c ih =>
          intro S hSt hc
          by_cases hc0 : c = 0
          · subst hc0
            by_contra hnot
            have hS_not_mem : S ∉ ℒ := fun hSℒ => hnot (Submodule.subset_span ⟨⟨S, hSℒ⟩, rfl⟩)
            have hno_cr : ∀ L ∈ ℒ, ¬ InterCrosses S L := fun L hL hcr => by
              have hpos : 0 < interCrossCount ℒ S := by
                unfold interCrossCount; exact Finset.card_pos.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, hcr⟩⟩
              omega
            have hlam' : IsLaminar (insert S ℒ) := by
              intro A hA B hB
              rcases Finset.mem_insert.mp hA with rfl | hAℒ <;>
                rcases Finset.mem_insert.mp hB with rfl | hBℒ
              · exact Or.inl Finset.Subset.rfl
              · by_cases hi : (A ∩ B).Nonempty
                · by_cases h1 : A ⊆ B
                  · exact Or.inl h1
                  · by_cases h2 : B ⊆ A
                    · exact Or.inr (Or.inl h2)
                    · exact False.elim (hno_cr B hBℒ ⟨hi, h1, h2⟩)
                · exact Or.inr (Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr
                    (Finset.not_nonempty_iff_eq_empty.mp hi)))
              · by_cases hi : (B ∩ A).Nonempty
                · by_cases h1 : B ⊆ A
                  · exact Or.inr (Or.inl h1)
                  · by_cases h2 : A ⊆ B
                    · exact Or.inl h2
                    · exact False.elim (hno_cr A hAℒ ⟨hi, h1, h2⟩)
                · exact Or.inr (Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr
                    (Finset.not_nonempty_iff_eq_empty.mp hi)).symm)
              · exact hℒ_lam A hAℒ B hBℒ
            have hli' : LinearIndependent ℚ
                (fun X : (insert S ℒ : Finset (Finset (Fin n))) => internalRowVec G_rem X.1) :=
              linearIndependent_finset_insert hℒ_li hnot
            have hins_mem : insert S ℒ ∈ allLam := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hlam', hli'⟩
              intro X hX; rcases Finset.mem_insert.mp hX with rfl | hXℒ
              · exact hSt
              · exact hℒ_tight X hXℒ
            have hle := hℒ_max (insert S ℒ) hins_mem; rw [Finset.card_insert_of_notMem hS_not_mem] at hle; omega
          · have hpos : 0 < interCrossCount ℒ S := by omega
            unfold interCrossCount at hpos; obtain ⟨L, hLfilt⟩ := Finset.card_pos.mp hpos
            rcases Finset.mem_filter.mp hLfilt with ⟨hLℒ, hcr⟩
            obtain ⟨hti, htu, hrow⟩ := tight_subtour_uncrossing hy_pos hsub hSt (hℒ_tight L hLℒ) hcr.1
            obtain ⟨hlt_i, hlt_u⟩ := interCrossCount_lt_of_uncross hℒ_lam hLℒ hcr
            have hin_i : internalRowVec G_rem (S ∩ L) ∈ W := ih (interCrossCount ℒ (S ∩ L)) (by omega) (S ∩ L) hti rfl
            have hin_u : internalRowVec G_rem (S ∪ L) ∈ W := ih (interCrossCount ℒ (S ∪ L)) (by omega) (S ∪ L) htu rfl
            have hin_L : internalRowVec G_rem L ∈ W := Submodule.subset_span ⟨⟨L, hLℒ⟩, rfl⟩
            have heq : internalRowVec G_rem S =
                internalRowVec G_rem (S ∩ L) + internalRowVec G_rem (S ∪ L) -
                  internalRowVec G_rem L := by
              rw [← hrow]; abel
            rw [heq]; exact Submodule.sub_mem W (Submodule.add_mem W hin_i hin_u) hin_L
    exact fun S hSt => hind (interCrossCount ℒ S) S hSt rfl
  refine ⟨ℒ, hℒ_tight, hℒ_lam, hℒ_li, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; rintro v ⟨S, hSt, rfl⟩; exact hcover S hSt
  · rw [Submodule.span_le]; rintro v ⟨⟨S, hSℒ⟩, rfl⟩; exact Submodule.subset_span ⟨S, hℒ_tight S hSℒ, rfl⟩

/-- **Greedy Basis Extension (`exists_li_extension_full_span`):**
Given a linearly independent family `u : ι → (Fin k → ℚ)` and a finite set `T₀ : Finset α` with
vectors `w : α → (Fin k → ℚ)` such that `span(u) ⊔ span(w '' T₀) = ⊤`, there exists a subset
`T ⊆ T₀` such that `Sum.elim u (fun a : T => w a.1)` is linearly independent and
`Fintype.card ι + T.card = k`. -/
theorem exists_li_extension_full_span {k : Nat} {ι α : Type*} [Fintype ι] [DecidableEq α]
    (u : ι → Fin k → ℚ) (hli_u : LinearIndependent ℚ u) (T₀ : Finset α) (w : α → Fin k → ℚ)
    (hspan : Submodule.span ℚ (Set.range u ∪ w '' (T₀ : Set α)) = ⊤) : ∃ T : Finset α,
      T ⊆ T₀ ∧
      LinearIndependent ℚ (Sum.elim u (fun a : T => w a.1)) ∧
      Fintype.card ι + T.card = k := by
  classical
  let good : Finset (Finset α) := T₀.powerset.filter fun T => LinearIndependent ℚ (Sum.elim u (fun a : T => w a.1))
  have hemp : (∅ : Finset α) ∈ good := by
    refine Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset T₀, ?_⟩; rw [Fintype.linearIndependent_iff]; intro g hg
    have hg' : ∑ i : ι, g (Sum.inl i) • u i = 0 := by simpa [Fintype.sum_sum_type] using hg
    have hall := (Fintype.linearIndependent_iff.mp hli_u) _ hg'
    intro x; rcases x with i | ⟨a, ha⟩
    · exact hall i
    · exact False.elim (Finset.notMem_empty a ha)
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image good Finset.card ⟨∅, hemp⟩
  rcases Finset.mem_filter.mp hT_mem with ⟨hT_pow, hT_li⟩
  have hT_sub : T ⊆ T₀ := Finset.mem_powerset.mp hT_pow
  let W : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ (Set.range (Sum.elim u (fun a : T => w a.1)))
  have hT₀_in_W : ∀ a ∈ T₀, w a ∈ W := by
    intro a ha₀
    by_contra hnot
    have ha_not : a ∉ T := fun haT => hnot (Submodule.subset_span ⟨Sum.inr ⟨a, haT⟩, rfl⟩)
    have hli' : LinearIndependent ℚ (Sum.elim u (fun b : (insert a T : Finset α) => w b.1)) :=
      linearIndependent_sum_insert hT_li hnot
    have hins_mem : insert a T ∈ good :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha₀ hT_sub), hli'⟩
    have hle := hT_max (insert a T) hins_mem; rw [Finset.card_insert_of_notMem ha_not] at hle; omega
  have hW_top : W = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro v (⟨i, rfl⟩ | ⟨a, ha₀, rfl⟩)
    · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
    · exact hT₀_in_W a ha₀
  have hcard : Fintype.card (Sum ι T) = k := by
    have hfin := finrank_span_eq_card hT_li
    have htop_fr : Module.finrank ℚ W = k := by rw [hW_top, finrank_top, Module.finrank_pi (R := ℚ), Fintype.card_fin]
    exact hfin.symm.trans htop_fr
  rw [Fintype.card_sum, Fintype.card_coe] at hcard; exact ⟨T, hT_sub, hT_li, hcard⟩

/-! ## Section 2A: Singh–Lau (`2015`) `(OPT_LP, B + 1)` Iterative Relaxation & Comparisons -/

/-- **Singh–Lau (`2015`) Extreme-Point Dichotomy (`singhLau15_bfs_dichotomy`):**
At any fractional point `y ∈ (0, 1)^k` (`k ≥ 1`) with a laminar tight `F`-closed subtour family
`ℒ` and tight degree-bound set `T` forming a full-rank basis (`ℒ.card + T.card = k`), there
exists a tight vertex `v ∈ T` whose residual degree satisfies `cutCard G_rem {v} ≤ B_rem v + 1`. -/
theorem singhLau15_bfs_dichotomy {n m k : Nat} (hk : 1 ≤ k)
    {G : UndirEdgeSet n m} {F : Finset (Fin m)} {G_rem : UndirEdgeSet n k}
    {y : Fin k → ℚ} (hy_pos : ∀ e : Fin k, 0 < y e) (hy_lt : ∀ e : Fin k, y e < 1)
    {ℒ : Finset (Finset (Fin n))} (hℒ_tight : ∀ S ∈ ℒ, IsTightSubtour G F G_rem y S) (hℒ_lam : IsLaminar ℒ)
    {T : Finset (Fin n)} {B_rem : Fin n → Nat} (hT_tight : ∀ v ∈ T, cutSum G_rem {v} y = (B_rem v : ℚ))
    (hli : LinearIndependent ℚ
      (Sum.elim (fun S : ℒ => internalRowVec G_rem S.1) (fun v : T => cutRowVec G_rem {v.1})))
    (hcard : ℒ.card + T.card = k) : ∃ v ∈ T, cutCard G_rem {v} ≤ B_rem v + 1 := by
  classical
  by_contra hno
  push Not at hno; have hne_ℒ : ∀ S ∈ ℒ, S.Nonempty := fun S hS => (hℒ_tight S hS).1
  let tokL : Finset (Fin n) → ℚ := fun S => internalSum G_rem S y - ∑ C ∈ laminarChildren ℒ S, internalSum G_rem C y
  let tokT : Fin n → ℚ := fun v => ((cutCard G_rem {v} : ℚ) - cutSum G_rem {v} y) / 2
  -- Step 1: Every `S ∈ ℒ` receives at least `1` token (`tokL S ∈ ℤ` and `tokL S > 0`).
  have htokL_ge1 : ∀ S ∈ ℒ, (1 : ℚ) ≤ tokL S := by
    intro S hS; have hch_sub : ∀ C ∈ laminarChildren ℒ S, C ∈ ℒ ∧ C ⊂ S := fun C hC => (mem_laminarChildren.mp hC).1
    have hch_pw := laminarChildren_pairwiseDisjoint hℒ_lam S
    -- Express `tokL S` as an integer.
    have hint : tokL S = ((subtourRhs G F S - ∑ C ∈ laminarChildren ℒ S, subtourRhs G F C : ℤ) : ℚ) := by
      dsimp [tokL]; rw [(hℒ_tight S hS).2.2]
      have hsum : ∑ C ∈ laminarChildren ℒ S, internalSum G_rem C y =
          ∑ C ∈ laminarChildren ℒ S, (subtourRhs G F C : ℚ) :=
        Finset.sum_congr rfl fun C hC => (hℒ_tight C (hch_sub C hC).1).2.2
      rw [hsum]; push_cast; rfl
    -- Show `tokL S` is strictly positive via pointwise nonnegativity + linear independence.
    have hrow_diff : ∀ e : Fin k,
        0 ≤ internalRowVec G_rem S e - ∑ C ∈ laminarChildren ℒ S, internalRowVec G_rem C e := by
      intro e
      by_cases hS_in : edgeInternalSet G_rem S e = true
      · have hle1 : (∑ C ∈ laminarChildren ℒ S, internalRowVec G_rem C e) ≤ 1 := by
          let hits := (laminarChildren ℒ S).filter fun C => edgeInternalSet G_rem C e = true
          have hsum_eq : ∑ C ∈ laminarChildren ℒ S, internalRowVec G_rem C e = (hits.card : ℚ) := by
            unfold internalRowVec
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_eq]; exact_mod_cast card_filter_internal_le_one G_rem hch_pw e
        have hS1 : internalRowVec G_rem S e = 1 := by simp [internalRowVec, hS_in]
        linarith
      · have hzero : ∀ C ∈ laminarChildren ℒ S, internalRowVec G_rem C e = 0 := by
          intro C hC; have hCS := (hch_sub C hC).2.subset; unfold internalRowVec
          by_cases hC_in : edgeInternalSet G_rem C e = true
          · exfalso; apply hS_in; simp only [edgeInternalSet, decide_eq_true_eq] at hC_in ⊢
            exact ⟨hCS hC_in.1, hCS hC_in.2⟩
          · simp [hC_in]
        have hS0 : internalRowVec G_rem S e = 0 := by simp [internalRowVec, hS_in]
        rw [hS0, Finset.sum_eq_zero hzero, sub_zero]
    have htok_eq : tokL S = ∑ e : Fin k,
        (internalRowVec G_rem S e - ∑ C ∈ laminarChildren ℒ S, internalRowVec G_rem C e) * y e := by
      dsimp [tokL]; rw [internalSum_eq_dot]
      have hsum : ∑ C ∈ laminarChildren ℒ S, internalSum G_rem C y =
          ∑ e : Fin k, (∑ C ∈ laminarChildren ℒ S, internalRowVec G_rem C e) * y e := by
        simp_rw [internalSum_eq_dot, dotVec, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hsum]; unfold dotVec; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => by ring
    have hne_row : ∃ e : Fin k,
        internalRowVec G_rem S e - ∑ C ∈ laminarChildren ℒ S, internalRowVec G_rem C e ≠ 0 := by
      by_contra hall; push Not at hall
      have hvec_eq : internalRowVec G_rem S = ∑ C ∈ laminarChildren ℒ S, internalRowVec G_rem C := by
        funext e; simp only [Finset.sum_apply]; linarith [hall e]
      have hli_L : LinearIndependent ℚ (fun X : ℒ => internalRowVec G_rem X.1) := hli.comp Sum.inl Sum.inl_injective
      exact linearIndependent_ne_sum_subset hli_L hS
        (fun C hC => Finset.mem_erase.mpr ⟨(hch_sub C hC).2.ne, (hch_sub C hC).1⟩) hvec_eq
    obtain ⟨e₀, he₀⟩ := hne_row
    have hpos_e₀ : 0 < (internalRowVec G_rem S e₀ -
        ∑ C ∈ laminarChildren ℒ S, internalRowVec G_rem C e₀) * y e₀ :=
      mul_pos (lt_of_le_of_ne (hrow_diff e₀) (Ne.symm he₀)) (hy_pos e₀)
    have htok_pos : 0 < tokL S := by
      rw [htok_eq]
      exact Finset.sum_pos' (fun e _ => mul_nonneg (hrow_diff e) (le_of_lt (hy_pos e)))
        ⟨e₀, Finset.mem_univ e₀, hpos_e₀⟩
    rw [hint] at htok_pos ⊢
    have hiz : (0 : ℤ) < subtourRhs G F S - ∑ C ∈ laminarChildren ℒ S, subtourRhs G F C := by exact_mod_cast htok_pos
    have hge1z : (1 : ℤ) ≤ subtourRhs G F S - ∑ C ∈ laminarChildren ℒ S, subtourRhs G F C := by omega
    exact_mod_cast hge1z
  -- Step 2: Every `v ∈ T` receives at least `1` token (`deg(v) ≥ B_rem v + 2`).
  have htokT_ge1 : ∀ v ∈ T, (1 : ℚ) ≤ tokT v := by
    intro v hv; dsimp [tokT]; rw [hT_tight v hv]; have hdeg : B_rem v + 2 ≤ cutCard G_rem {v} := hno v hv
    have hdeg_q : (B_rem v : ℚ) + 2 ≤ (cutCard G_rem {v} : ℚ) := by exact_mod_cast hdeg
    linarith
  -- Step 3: Upper-bound the total token sum by `k` via `laminar_telescoping_sum`.
  have hroots_pw := laminarRoots_pairwiseDisjoint hℒ_lam
  have hsumL_eq : ∑ S ∈ ℒ, tokL S = ∑ e : Fin k,
      (∑ R ∈ laminarRoots ℒ, if edgeInternalSet G_rem R e = true then y e else 0) := by
    have htel := laminar_telescoping_sum hℒ_lam hne_ℒ (fun S => internalSum G_rem S y)
    dsimp [tokL]; rw [htel]; unfold internalSum; rw [Finset.sum_comm]
  have hsumT_eq : ∑ v ∈ T, tokT v = ∑ e : Fin k,
      ((if (G_rem.endpoints e).1 ∈ T then (1 - y e) / 2 else 0) +
       (if (G_rem.endpoints e).2 ∈ T then (1 - y e) / 2 else 0)) := by
    have htok_rewrite : ∀ v ∈ T, tokT v =
        ∑ e : Fin k, if edgeCrossesSet G_rem {v} e = true then (1 - y e) / 2 else 0 := by
      intro v _; dsimp [tokT]; unfold cutCard cutSum
      have hcard_eq : ((Finset.univ.filter fun e : Fin k => edgeCrossesSet G_rem {v} e = true).card : ℚ) =
          ∑ e : Fin k, if edgeCrossesSet G_rem {v} e = true then (1 : ℚ) else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_eq, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring
    rw [Finset.sum_congr rfl htok_rewrite, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => sum_singleton_cross_eq_endpoints G_rem T e ((1 - y e) / 2)
  let edgeRootTerm (e : Fin k) : ℚ := ∑ R ∈ laminarRoots ℒ, if edgeInternalSet G_rem R e = true then y e else 0
  let edgeVertTerm (e : Fin k) : ℚ :=
    (if (G_rem.endpoints e).1 ∈ T then (1 - y e) / 2 else 0) +
      (if (G_rem.endpoints e).2 ∈ T then (1 - y e) / 2 else 0)
  have hedge_root_le : ∀ e : Fin k, edgeRootTerm e ≤ y e := by
    intro e; dsimp [edgeRootTerm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc1 : (((laminarRoots ℒ).filter fun R => edgeInternalSet G_rem R e = true).card : ℚ) ≤ 1 := by
      exact_mod_cast card_filter_internal_le_one G_rem hroots_pw e
    nlinarith [hy_pos e]
  have hedge_vert_le : ∀ e : Fin k, edgeVertTerm e ≤ 1 - y e := by
    intro e; dsimp [edgeVertTerm]; split_ifs <;> linarith [hy_lt e]
  have hedge_tot_le : ∀ e : Fin k, edgeRootTerm e + edgeVertTerm e ≤ 1 := fun e => by
    linarith [hedge_root_le e, hedge_vert_le e]
  have hlow : (k : ℚ) ≤ ∑ e : Fin k, (edgeRootTerm e + edgeVertTerm e) := by
    rw [Finset.sum_add_distrib]
    change (k : ℚ) ≤ (∑ e : Fin k, ∑ R ∈ laminarRoots ℒ,
        if edgeInternalSet G_rem R e = true then y e else 0) +
      ∑ e : Fin k, ((if (G_rem.endpoints e).1 ∈ T then (1 - y e) / 2 else 0) +
        (if (G_rem.endpoints e).2 ∈ T then (1 - y e) / 2 else 0))
    rw [← hsumL_eq, ← hsumT_eq]
    have hL : (ℒ.card : ℚ) ≤ ∑ S ∈ ℒ, tokL S := by
      calc (ℒ.card : ℚ) = ∑ _ ∈ ℒ, (1 : ℚ) := by simp
        _ ≤ ∑ S ∈ ℒ, tokL S := Finset.sum_le_sum htokL_ge1
    have hT : (T.card : ℚ) ≤ ∑ v ∈ T, tokT v := by
      calc (T.card : ℚ) = ∑ _ ∈ T, (1 : ℚ) := by simp
        _ ≤ ∑ v ∈ T, tokT v := Finset.sum_le_sum htokT_ge1
    have hkq : (ℒ.card : ℚ) + (T.card : ℚ) = (k : ℚ) := by exact_mod_cast hcard
    linarith
  have hedge_eq1 : ∀ e : Fin k, edgeRootTerm e + edgeVertTerm e = 1 := by
    intro e; by_contra hne; have hlt : edgeRootTerm e + edgeVertTerm e < 1 := lt_of_le_of_ne (hedge_tot_le e) hne
    have hsum_lt : ∑ e' : Fin k, (edgeRootTerm e' + edgeVertTerm e') < ∑ _ : Fin k, (1 : ℚ) :=
      Finset.sum_lt_sum (fun e' _ => hedge_tot_le e') ⟨e, Finset.mem_univ e, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_lt; linarith
  -- Step 4: Equality forces every edge to have both endpoints in `T` and lie in a unique root,
  -- yielding the nontrivial linear dependence `∑_{v ∈ T} χ_{δ(v)} - 2 ∑_{R ∈ roots} χ_{E(R)} = 0`.
  have hall_T : ∀ e : Fin k, (G_rem.endpoints e).1 ∈ T ∧ (G_rem.endpoints e).2 ∈ T := fun e => by
    have heq := hedge_eq1 e; have hve : edgeVertTerm e = 1 - y e := by linarith [hedge_root_le e, hedge_vert_le e]
    dsimp [edgeVertTerm] at hve
    by_cases hu : (G_rem.endpoints e).1 ∈ T <;> by_cases hv : (G_rem.endpoints e).2 ∈ T
    · exact ⟨hu, hv⟩
    · simp [hu, hv] at hve; linarith [hy_lt e]
    · simp [hu, hv] at hve; linarith [hy_lt e]
    · simp [hu, hv] at hve; linarith [hy_lt e]
  have hall_root : ∀ e : Fin k,
      ((laminarRoots ℒ).filter fun R => edgeInternalSet G_rem R e = true).card = 1 := fun e => by
    have heq := hedge_eq1 e; have hre : edgeRootTerm e = y e := by linarith [hedge_root_le e, hedge_vert_le e]
    dsimp [edgeRootTerm] at hre
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hre
    have hc1 : (((laminarRoots ℒ).filter fun R => edgeInternalSet G_rem R e = true).card : ℚ) = 1 :=
      mul_right_cancel₀ (ne_of_gt (hy_pos e)) (by linarith)
    exact_mod_cast hc1
  let g : Sum ℒ T → ℚ := fun x =>
    match x with
    | Sum.inl ⟨X, _⟩ => if X ∈ laminarRoots ℒ then -2 else 0
    | Sum.inr _ => 1
  have hdep : ∑ x : Sum ℒ T, g x •
      Sum.elim (fun S : ℒ => internalRowVec G_rem S.1)
        (fun v : T => cutRowVec G_rem {v.1}) x = 0 := by
    funext e; rw [Fintype.sum_sum_type]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    have hLval : ∑ S : ℒ, g (Sum.inl S) * internalRowVec G_rem S.1 e = -2 := by
      rw [Finset.univ_eq_attach]
      have hconv : ∑ S ∈ ℒ.attach, g (Sum.inl S) * internalRowVec G_rem S.1 e =
          ∑ S ∈ ℒ, (if S ∈ laminarRoots ℒ then (-2 : ℚ) else 0) * internalRowVec G_rem S e :=
        Finset.sum_attach ℒ (fun S => (if S ∈ laminarRoots ℒ then (-2 : ℚ) else 0) * internalRowVec G_rem S e)
      rw [hconv]; have hrsub : laminarRoots ℒ ⊆ ℒ := fun R hR => (mem_laminarRoots.mp hR).1
      rw [← Finset.sum_subset hrsub]
      · have hsimp : ∑ R ∈ laminarRoots ℒ,
            (if R ∈ laminarRoots ℒ then (-2 : ℚ) else 0) * internalRowVec G_rem R e =
            (-2 : ℚ) * ∑ R ∈ laminarRoots ℒ, internalRowVec G_rem R e := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun R hR => by simp [hR]
        rw [hsimp]; unfold internalRowVec
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hall_root e]
        norm_num
      · intro X _ hXnr; simp [hXnr]
    have hTval : ∑ v : T, g (Sum.inr v) * cutRowVec G_rem {v.1} e = 2 := by
      rw [Finset.univ_eq_attach]
      have hconv : ∑ v ∈ T.attach, g (Sum.inr v) * cutRowVec G_rem {v.1} e =
          ∑ v ∈ T, cutRowVec G_rem {v} e :=
        Finset.sum_attach T (fun v => (1 : ℚ) * cutRowVec G_rem {v} e) |> fun h => by
          simpa [g] using h
      rw [hconv]; unfold cutRowVec
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (T.filter fun v => edgeCrossesSet G_rem {v} e = true) =
          {(G_rem.endpoints e).1, (G_rem.endpoints e).2} := by
        ext v
        simp only [Finset.mem_filter, edgeCrossesSet_singleton, edgeIncidentVert,
          decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h | h⟩
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        · rintro (rfl | rfl)
          · exact ⟨(hall_T e).1, Or.inl rfl⟩
          · exact ⟨(hall_T e).2, Or.inr rfl⟩
      rw [hfilt, Finset.card_pair (G_rem.no_loops e)]; norm_num
    linarith
  have e₀ : Fin k := ⟨0, hk⟩
  have hg1 := (Fintype.linearIndependent_iff.mp hli) g hdep (Sum.inr ⟨(G_rem.endpoints e₀).1, (hall_T e₀).1⟩)
  simp [g] at hg1

/-- Undirected `SimpleGraph (Fin n)` induced by an edge subset `F : Finset (Fin m)` of `G`. -/
def graphOfEdgeSubset {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m)) : SimpleGraph (Fin n) where
  Adj u v := ∃ e ∈ F,
    ((G.endpoints e).1 = u ∧ (G.endpoints e).2 = v) ∨
    ((G.endpoints e).1 = v ∧ (G.endpoints e).2 = u)
  symm := ⟨fun _ _ => by rintro ⟨e, he, h | h⟩; exact ⟨e, he, Or.inr h⟩; exact ⟨e, he, Or.inl h⟩⟩
  loopless := ⟨fun v ⟨e, _, h⟩ => by
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> exact G.no_loops e (by rw [hu, hv])⟩

/-- Subtour-acyclicity predicate `∀ S, S.Nonempty → |E_F(S)| ≤ |S| - 1` on `F : Finset (Fin m)`. -/
def IsSubtourAcyclic {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m)) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → internalCardOn G F S ≤ S.card - 1

/-- Every `F` obeying `IsSubtourAcyclic G F` has no duplicate parallel edges in `F`, so
`(graphOfEdgeSubset G F).degree v = cutCardOn G F {v}` for every vertex `v`. -/
theorem degree_graphOfEdgeSubset_eq_cutCardOn {n m : Nat} (G : UndirEdgeSet n m)
    {F : Finset (Fin m)} (hacyc : IsSubtourAcyclic G F) (v : Fin n) [DecidableRel (graphOfEdgeSubset G F).Adj] :
    (graphOfEdgeSubset G F).degree v = cutCardOn G F {v} := by
  classical
  have hno_par : ∀ e₁ ∈ F, ∀ e₂ ∈ F,
      ({(G.endpoints e₁).1, (G.endpoints e₁).2} : Finset (Fin n)) =
        {(G.endpoints e₂).1, (G.endpoints e₂).2} → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 hset; let S : Finset (Fin n) := {(G.endpoints e₁).1, (G.endpoints e₁).2}
    have hcardS : S.card = 2 := Finset.card_pair (G.no_loops e₁)
    have hle1 : internalCardOn G F S ≤ 1 := by
      have h := hacyc S ⟨(G.endpoints e₁).1, Finset.mem_insert_self _ _⟩; omega
    have hin1 : e₁ ∈ F.filter (fun e => edgeInternalSet G S e = true) := by
      refine Finset.mem_filter.mpr ⟨h1, ?_⟩; simp [edgeInternalSet, S]
    have hin2 : e₂ ∈ F.filter (fun e => edgeInternalSet G S e = true) := by
      refine Finset.mem_filter.mpr ⟨h2, ?_⟩
      simp only [edgeInternalSet, decide_eq_true_eq, S, hset,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
    exact Finset.card_le_one.mp hle1 e₁ hin1 e₂ hin2
  let incF := F.filter fun e => edgeCrossesSet G {v} e = true
  let other : Fin m → Fin n := fun e => if (G.endpoints e).1 = v then (G.endpoints e).2 else (G.endpoints e).1
  have himg : incF.image other = (graphOfEdgeSubset G F).neighborFinset v := by
    ext w; rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_image, incF, Finset.mem_filter, edgeCrossesSet_singleton,
      edgeIncidentVert, decide_eq_true_eq, graphOfEdgeSubset, other]
    constructor
    · rintro ⟨e, ⟨heF, hu | hv⟩, rfl⟩
      · simp only [hu, ↓reduceIte]; exact ⟨e, heF, Or.inl ⟨hu, rfl⟩⟩
      · have hne : (G.endpoints e).1 ≠ v := fun h => G.no_loops e (h.trans hv.symm)
        simp only [hne, ↓reduceIte]; exact ⟨e, heF, Or.inr ⟨rfl, hv⟩⟩
    · rintro ⟨e, heF, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · refine ⟨e, ⟨heF, Or.inl hu⟩, ?_⟩; simp [hu, hv]
      · have hne : w ≠ v := fun h => G.no_loops e (by rw [hu, hv, h])
        refine ⟨e, ⟨heF, Or.inr hv⟩, ?_⟩; simp only [hu, hne, ↓reduceIte]
  have hinj : Set.InjOn other (incF : Set (Fin m)) := by
    intro e₁ h1 e₂ h2 heq; have h1' := Finset.mem_filter.mp h1; have h2' := Finset.mem_filter.mp h2
    have hinc1 : (G.endpoints e₁).1 = v ∨ (G.endpoints e₁).2 = v := by
      simpa [edgeCrossesSet_singleton, edgeIncidentVert] using h1'.2
    have hinc2 : (G.endpoints e₂).1 = v ∨ (G.endpoints e₂).2 = v := by
      simpa [edgeCrossesSet_singleton, edgeIncidentVert] using h2'.2
    apply hno_par e₁ h1'.1 e₂ h2'.1; dsimp [other] at heq
    rcases hinc1 with hu1 | hv1 <;> rcases hinc2 with hu2 | hv2
    · simp only [hu1, hu2, ↓reduceIte] at heq; rw [hu1, hu2, heq]
    · have hne2 : (G.endpoints e₂).1 ≠ v := fun h => G.no_loops e₂ (h.trans hv2.symm)
      simp only [hu1, hne2, ↓reduceIte] at heq; rw [hu1, hv2, heq, Finset.pair_comm]
    · have hne1 : (G.endpoints e₁).1 ≠ v := fun h => G.no_loops e₁ (h.trans hv1.symm)
      simp only [hne1, hu2, ↓reduceIte] at heq; rw [hv1, hu2, heq, Finset.pair_comm]
    · have hne1 : (G.endpoints e₁).1 ≠ v := fun h => G.no_loops e₁ (h.trans hv1.symm)
      have hne2 : (G.endpoints e₂).1 ≠ v := fun h => G.no_loops e₂ (h.trans hv2.symm)
      simp only [hne1, hne2, ↓reduceIte] at heq; rw [hv1, hv2, heq]
  rw [SimpleGraph.degree, ← himg, Finset.card_image_of_injOn hinj]; rfl

/-- Every `F : Finset (Fin m)` satisfying `IsSubtourAcyclic G F` and `F.card = n - 1` (`1 ≤ n`)
induces a spanning tree `(graphOfEdgeSubset G F).IsTree` (`Connected ∧ IsAcyclic`). -/
theorem isTree_graphOfEdgeSubset_of_subtourAcyclic {n m : Nat} (hn : 1 ≤ n)
    (G : UndirEdgeSet n m) {F : Finset (Fin m)} (hacyc : IsSubtourAcyclic G F) (hcard : F.card = n - 1) :
    (graphOfEdgeSubset G F).IsTree := by
  classical
  let H := graphOfEdgeSubset G F
  have hno_par : ∀ e₁ ∈ F, ∀ e₂ ∈ F,
      ({(G.endpoints e₁).1, (G.endpoints e₁).2} : Finset (Fin n)) =
        {(G.endpoints e₂).1, (G.endpoints e₂).2} → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 hset; let S : Finset (Fin n) := {(G.endpoints e₁).1, (G.endpoints e₁).2}
    have hcardS : S.card = 2 := Finset.card_pair (G.no_loops e₁)
    have hle1 : internalCardOn G F S ≤ 1 := by
      have h := hacyc S ⟨(G.endpoints e₁).1, Finset.mem_insert_self _ _⟩; omega
    have hin1 : e₁ ∈ F.filter (fun e => edgeInternalSet G S e = true) :=
      Finset.mem_filter.mpr ⟨h1, by simp [edgeInternalSet, S]⟩
    have hin2 : e₂ ∈ F.filter (fun e => edgeInternalSet G S e = true) :=
      Finset.mem_filter.mpr ⟨h2, by
        simp only [edgeInternalSet, decide_eq_true_eq, S, hset,
          Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]⟩
    exact Finset.card_le_one.mp hle1 e₁ hin1 e₂ hin2
  have hH_acyc : H.IsAcyclic := by
    intro v c hc; let S : Finset (Fin n) := c.support.toFinset
    have hSne : S.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    have hS_card : S.card = c.edges.length := by
      have htail_eq : c.support.tail.toFinset = S := by
        ext x; simp only [S, List.mem_toFinset]
        have hcons : c.support = v :: c.support.tail := by
          cases c with
          | nil => exact False.elim (hc.ne_nil rfl)
          | cons _ _ => rfl
        rw [hcons, List.mem_cons]; constructor
        · intro h; exact Or.inr h
        · rintro (rfl | h)
          · exact hc.support_nodup |> fun _ => by
              cases c with
              | nil => exact False.elim (hc.ne_nil rfl)
              | cons _ p => exact p.end_mem_support
          · exact h
      rw [← htail_eq, List.toFinset_card_of_nodup hc.support_nodup,
        List.length_tail, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_edges]
      omega
    -- Map each edge in `c.edges` to its unique edge in `F` internal to `S`.
    have hmap : ∀ sym ∈ c.edges, ∃ e ∈ F.filter (fun e => edgeInternalSet G S e = true),
        s((G.endpoints e).1, (G.endpoints e).2) = sym := by
      intro sym hsym
      induction sym using Sym2.ind with
      | _ a b =>
          have hadj : H.Adj a b := c.adj_of_mem_edges hsym
          rcases hadj with ⟨e, heF, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
          · have haS : a ∈ S := List.mem_toFinset.mpr (c.fst_mem_support_of_mem_edges hsym)
            have hbS : b ∈ S := List.mem_toFinset.mpr (c.snd_mem_support_of_mem_edges hsym)
            refine ⟨e, Finset.mem_filter.mpr ⟨heF, ?_⟩, ?_⟩
            · simp [edgeInternalSet, hu, hv, haS, hbS]
            · rw [hu, hv]
          · have haS : a ∈ S := List.mem_toFinset.mpr (c.fst_mem_support_of_mem_edges hsym)
            have hbS : b ∈ S := List.mem_toFinset.mpr (c.snd_mem_support_of_mem_edges hsym)
            refine ⟨e, Finset.mem_filter.mpr ⟨heF, ?_⟩, ?_⟩
            · simp [edgeInternalSet, hu, hv, haS, hbS]
            · rw [hu, hv, Sym2.eq_swap]
    have hsub_sym : c.edges.toFinset ⊆
        (F.filter fun e => edgeInternalSet G S e = true).image (fun e => s((G.endpoints e).1, (G.endpoints e).2)) := by
      intro sym hsym; obtain ⟨e, he, hsym_eq⟩ := hmap sym (List.mem_toFinset.mp hsym)
      exact Finset.mem_image.mpr ⟨e, he, hsym_eq⟩
    have hle_c : c.edges.length ≤ internalCardOn G F S := by
      calc c.edges.length = c.edges.toFinset.card := (List.toFinset_card_of_nodup hc.edges_nodup).symm
        _ ≤ ((F.filter fun e => edgeInternalSet G S e = true).image
              (fun e => s((G.endpoints e).1, (G.endpoints e).2))).card :=
            Finset.card_le_card hsub_sym
        _ ≤ internalCardOn G F S := Finset.card_image_le
    have hbound := hacyc S hSne; have hpos : 0 < S.card := Finset.card_pos.mpr hSne; omega
  have hH_conn : H.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; refine ⟨fun u w => ?_⟩
    by_contra hnr
    let C : Finset (Fin n) := Finset.univ.filter fun x => H.Reachable u x
    have hCne : C.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.rfl⟩⟩
    have hCcne : Cᶜ.Nonempty := ⟨w, Finset.mem_compl.mpr fun hw => hnr (Finset.mem_filter.mp hw).2⟩
    have hC_closed : IsEdgeClosed G F C := by
      rw [isEdgeClosed_iff_endpoints]; intro e heF
      have hadj : H.Adj ((G.endpoints e).1) ((G.endpoints e).2) := ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    have hpart : F.card = internalCardOn G F C + internalCardOn G F Cᶜ := by
      have hdisj : Disjoint (F.filter fun e => edgeInternalSet G C e = true)
          (F.filter fun e => edgeInternalSet G Cᶜ e = true) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have hu1 : (G.endpoints e).1 ∈ C := by
          have h := (Finset.mem_filter.mp h1).2; simp only [edgeInternalSet, decide_eq_true_eq] at h; exact h.1
        have hu2 : (G.endpoints e).1 ∈ Cᶜ := by
          have h := (Finset.mem_filter.mp h2).2; simp only [edgeInternalSet, decide_eq_true_eq] at h; exact h.1
        exact Finset.mem_compl.mp hu2 hu1
      have hunion : (F.filter fun e => edgeInternalSet G C e = true) ∪
          (F.filter fun e => edgeInternalSet G Cᶜ e = true) = F := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro heF; have hiff := isEdgeClosed_iff_endpoints.mp hC_closed e heF
          by_cases hu : (G.endpoints e).1 ∈ C
          · left; exact ⟨heF, by simp [edgeInternalSet, hu, hiff.mp hu]⟩
          · right; have hnv : (G.endpoints e).2 ∉ C := fun hv => hu (hiff.mpr hv)
            exact ⟨heF, by simp [edgeInternalSet, hu, hnv]⟩
      unfold internalCardOn; rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hb1 := hacyc C hCne; have hb2 := hacyc Cᶜ hCcne
    have htot : C.card + Cᶜ.card = n := by have := Finset.card_add_card_compl C; rwa [Fintype.card_fin] at this
    have hp1 : 0 < C.card := Finset.card_pos.mpr hCne; have hp2 : 0 < Cᶜ.card := Finset.card_pos.mpr hCcne; omega
  exact ⟨hH_conn, hH_acyc⟩

/-- Satisfying the `F`-closed subtour inequalities for nonnegative `y` automatically implies ALL
nonempty subtour inequalities (even on non-`F`-closed sets `S`). -/
theorem subtour_all_of_closed {n m k : Nat} {G : UndirEdgeSet n m} {F : Finset (Fin m)}
    {G_rem : UndirEdgeSet n k} {y : Fin k → ℚ} (hy_nn : ∀ e : Fin k, 0 ≤ y e)
    (hclosed : ∀ S : Finset (Fin n), S.Nonempty → IsEdgeClosed G F S →
      internalSum G_rem S y ≤ (subtourRhs G F S : ℚ)) :
    ∀ S : Finset (Fin n), S.Nonempty → internalSum G_rem S y ≤ (subtourRhs G F S : ℚ) := by
  have hind : ∀ gap : Nat, ∀ S : Finset (Fin n), n - S.card = gap → S.Nonempty →
      internalSum G_rem S y ≤ (subtourRhs G F S : ℚ) := by
    intro gap
    induction gap using Nat.strong_induction_on with
    | _ gap ih =>
        intro S hgap hSne
        by_cases hcl : IsEdgeClosed G F S
        · exact hclosed S hSne hcl
        · rw [isEdgeClosed_iff_endpoints] at hcl; push Not at hcl; obtain ⟨e, heF, hne⟩ := hcl
          have hadd : ∃ w : Fin n, w ∉ S ∧
              edgeInternalSet G (insert w S) e = true ∧ edgeInternalSet G S e = false := by
            rcases hne with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact ⟨(G.endpoints e).2, hv, by simp [edgeInternalSet, hu], by simp [edgeInternalSet, hv]⟩
            · exact ⟨(G.endpoints e).1, hu, by simp [edgeInternalSet, hv], by simp [edgeInternalSet, hu]⟩
          obtain ⟨w, hwS, hint1, hint0⟩ := hadd; let S₁ := insert w S
          have hcard1 : S₁.card = S.card + 1 := Finset.card_insert_of_notMem hwS
          have hS_le_n : S.card ≤ n := by simpa using Finset.card_le_univ S
          have hS1_le_n : S₁.card ≤ n := by simpa using Finset.card_le_univ S₁
          have hgap1 : n - S₁.card < gap := by omega
          have hsub_int : (F.filter fun e' => edgeInternalSet G S e' = true) ⊂
              (F.filter fun e' => edgeInternalSet G S₁ e' = true) := by
            rw [Finset.ssubset_iff_subset_ne]; refine ⟨fun e' he' => ?_, fun heq => ?_⟩
            · rcases Finset.mem_filter.mp he' with ⟨he'F, he'S⟩
              refine Finset.mem_filter.mpr ⟨he'F, ?_⟩; simp only [edgeInternalSet, decide_eq_true_eq] at he'S ⊢
              exact ⟨Finset.subset_insert w S he'S.1, Finset.subset_insert w S he'S.2⟩
            · have hin : e ∈ F.filter (fun e' => edgeInternalSet G S₁ e' = true) :=
                Finset.mem_filter.mpr ⟨heF, hint1⟩
              rw [← heq] at hin
              have := (Finset.mem_filter.mp hin).2; rw [hint0] at this; cases this
          have hinc_card : internalCardOn G F S + 1 ≤ internalCardOn G F S₁ := Finset.card_lt_card hsub_int
          have hrhs_le : subtourRhs G F S₁ ≤ subtourRhs G F S := by unfold subtourRhs; omega
          have hstep := ih (n - S₁.card) hgap1 S₁ rfl (hSne.mono (Finset.subset_insert w S))
          have hmono := internalSum_mono G_rem (Finset.subset_insert w S) hy_nn
          have hrhs_q : (subtourRhs G F S₁ : ℚ) ≤ (subtourRhs G F S : ℚ) := by exact_mod_cast hrhs_le
          linarith
  exact fun S hSne => hind (n - S.card) S rfl hSne

/-- Helper: constructing an extreme point of the residual `MBDST` subtour + degree LP on `G_rem`
with cost `≤ dotVec c y₀` and full-rank active rows. -/
theorem mbdst_extreme_point_exists {n m k : Nat} (hn : 1 ≤ n)
    (G : UndirEdgeSet n m) (F : Finset (Fin m)) (G_rem : UndirEdgeSet n k)
    (W : Finset (Fin n)) (B : Fin n → Nat) (c : Fin k → ℚ) {y₀ : Fin k → ℚ} (hbox₀ : ∀ e : Fin k, 0 ≤ y₀ e ∧ y₀ e ≤ 1)
    (htot₀ : internalSum G_rem Finset.univ y₀ = (subtourRhs G F Finset.univ : ℚ))
    (hsub₀ : ∀ S : Finset (Fin n), S.Nonempty → IsEdgeClosed G F S →
      internalSum G_rem S y₀ ≤ (subtourRhs G F S : ℚ))
    (hdeg₀ : ∀ v ∈ W, cutSum G_rem {v} y₀ ≤ ((B v : ℤ) - (cutCardOn G F {v} : ℤ) : ℚ)) : ∃ y : Fin k → ℚ,
      (∀ e : Fin k, 0 ≤ y e ∧ y e ≤ 1) ∧
      internalSum G_rem Finset.univ y = (subtourRhs G F Finset.univ : ℚ) ∧
      (∀ S : Finset (Fin n), S.Nonempty → IsEdgeClosed G F S →
        internalSum G_rem S y ≤ (subtourRhs G F S : ℚ)) ∧
      (∀ v ∈ W, cutSum G_rem {v} y ≤ ((B v : ℤ) - (cutCardOn G F {v} : ℤ) : ℚ)) ∧
      dotVec c y ≤ dotVec c y₀ ∧
      Submodule.span ℚ
        ({v | ∃ e : Fin k, (y e = 0 ∨ y e = 1) ∧ v = Pi.single e (1 : ℚ)} ∪
         {v | ∃ S : Finset (Fin n), IsTightSubtour G F G_rem y S ∧ v = internalRowVec G_rem S} ∪
         {v | ∃ w ∈ W, cutSum G_rem {w} y = ((B w : ℤ) - (cutCardOn G F {w} : ℤ) : ℚ) ∧
           v = cutRowVec G_rem {w}}) = ⊤ := by
  classical
  let closedSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty ∧ IsEdgeClosed G F S
  let closedList := closedSets.toList; let wList := W.toList; let r₁ := closedList.length; let r₂ := wList.length
  let r := 1 + r₁ + r₂
  let A : Fin r → Fin k → ℚ := fun i =>
    if h0 : i.1 = 0 then internalRowVec G_rem Finset.univ
    else if h1 : i.1 < 1 + r₁ then -internalRowVec G_rem (closedList.get ⟨i.1 - 1, by omega⟩)
    else -cutRowVec G_rem {wList.get ⟨i.1 - (1 + r₁), by have := i.2; omega⟩}
  let b : Fin r → ℚ := fun i =>
    if h0 : i.1 = 0 then (subtourRhs G F Finset.univ : ℚ)
    else if h1 : i.1 < 1 + r₁ then -(subtourRhs G F (closedList.get ⟨i.1 - 1, by omega⟩) : ℚ)
    else -(((B (wList.get ⟨i.1 - (1 + r₁), by have := i.2; omega⟩) : ℤ) -
      (cutCardOn G F {wList.get ⟨i.1 - (1 + r₁), by have := i.2; omega⟩} : ℤ)) : ℚ)
  have hneg_dot : ∀ (u x : Fin k → ℚ), dotVec (-u) x = -dotVec u x := fun u x => by
    simpa using dotVec_smul_left (-1 : ℚ) u x
  have hfeas₀ : IsBoxPolyFeasible A b y₀ := by
    refine ⟨hbox₀, fun i => ?_⟩
    dsimp [A, b]; split_ifs with h0 h1
    · rw [← internalSum_eq_dot, htot₀]
    · let S := closedList.get ⟨i.1 - 1, by omega⟩
      have hmem : S ∈ closedSets := Finset.mem_toList.mp (List.get_mem _ _)
      rcases (Finset.mem_filter.mp hmem).2 with ⟨hne, hcl⟩
      change -(subtourRhs G F S : ℚ) ≤ dotVec (-internalRowVec G_rem S) y₀
      rw [hneg_dot, ← internalSum_eq_dot]; linarith [hsub₀ S hne hcl]
    · let w := wList.get ⟨i.1 - (1 + r₁), by have := i.2; omega⟩
      have hmem : w ∈ W := Finset.mem_toList.mp (List.get_mem _ _)
      change -(((B w : ℤ) - (cutCardOn G F {w} : ℤ)) : ℚ) ≤ dotVec (-cutRowVec G_rem {w}) y₀
      rw [hneg_dot]; unfold dotVec; rw [← cutSum_eq_dot]; linarith [hdeg₀ w hmem]
  obtain ⟨y, hy_feas, hy_cost, hy_top⟩ := exists_box_polytope_extreme_point A b c hfeas₀
  have hsub_y : ∀ S : Finset (Fin n), S.Nonempty → IsEdgeClosed G F S →
      internalSum G_rem S y ≤ (subtourRhs G F S : ℚ) := by
    intro S hne hcl
    have hmem : S ∈ closedList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne, hcl⟩)
    obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hmem; have hi := hy_feas.2 ⟨1 + idx.1, by omega⟩
    have hn0 : ¬(1 + idx.1 = 0) := by omega
    have h1 : 1 + idx.1 < 1 + r₁ := by have := idx.2; omega
    dsimp [A, b] at hi; simp only [hn0, h1, ↓reduceDIte] at hi
    have hget' : closedList[1 + idx.1 - 1]'(by omega) = S := by
      simp only [List.get_eq_getElem] at hget
      convert hget using 2; omega
    rw [hget', hneg_dot, ← internalSum_eq_dot] at hi; linarith
  have htot_y : internalSum G_rem Finset.univ y = (subtourRhs G F Finset.univ : ℚ) := by
    have hge := hy_feas.2 ⟨0, by omega⟩; dsimp [A, b] at hge; rw [← internalSum_eq_dot] at hge
    have hne_u : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hle := hsub_y Finset.univ hne_u (isEdgeClosed_univ G F); linarith
  have hdeg_y : ∀ v ∈ W, cutSum G_rem {v} y ≤ ((B v : ℤ) - (cutCardOn G F {v} : ℤ) : ℚ) := by
    intro v hv; have hmem : v ∈ wList := Finset.mem_toList.mpr hv
    obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hmem; have hi := hy_feas.2 ⟨1 + r₁ + idx.1, by have := idx.2; omega⟩
    have hn0 : ¬(1 + r₁ + idx.1 = 0) := by omega
    have hn1 : ¬(1 + r₁ + idx.1 < 1 + r₁) := by omega
    dsimp [A, b] at hi; simp only [hn0, hn1, ↓reduceDIte] at hi
    have hget' : wList[1 + r₁ + idx.1 - (1 + r₁)]'(by have := idx.2; omega) = v := by
      simp only [List.get_eq_getElem] at hget
      convert hget using 2; omega
    rw [hget', hneg_dot] at hi; unfold dotVec at hi; rw [← cutSum_eq_dot] at hi; linarith
  have hspan_top : Submodule.span ℚ
      ({v | ∃ e : Fin k, (y e = 0 ∨ y e = 1) ∧ v = Pi.single e (1 : ℚ)} ∪
       {v | ∃ S : Finset (Fin n), IsTightSubtour G F G_rem y S ∧ v = internalRowVec G_rem S} ∪
       {v | ∃ w ∈ W, cutSum G_rem {w} y = ((B w : ℤ) - (cutCardOn G F {w} : ℤ) : ℚ) ∧
         v = cutRowVec G_rem {w}}) = ⊤ := by
    rw [eq_top_iff, ← hy_top, Submodule.span_le]
    rintro v (⟨e, he, rfl⟩ | ⟨i, hti, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inl ⟨e, he, rfl⟩))
    · dsimp [A, b] at hti ⊢
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte] at hti ⊢
        have hne_u : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        exact Submodule.subset_span (Or.inl (Or.inr ⟨Finset.univ, ⟨hne_u, isEdgeClosed_univ G F, htot_y⟩, rfl⟩))
      · by_cases h1 : i.1 < 1 + r₁
        · simp only [h0, h1, ↓reduceDIte] at hti ⊢; let S := closedList.get ⟨i.1 - 1, by omega⟩
          change dotVec (-internalRowVec G_rem S) y = -(subtourRhs G F S : ℚ) at hti
          rw [hneg_dot, ← internalSum_eq_dot] at hti
          have hmem : S ∈ closedSets := Finset.mem_toList.mp (List.get_mem _ _)
          rcases (Finset.mem_filter.mp hmem).2 with ⟨hne, hcl⟩
          exact Submodule.neg_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨S, ⟨hne, hcl, by linarith⟩, rfl⟩)))
        · simp only [h0, h1, ↓reduceDIte] at hti ⊢; let w := wList.get ⟨i.1 - (1 + r₁), by have := i.2; omega⟩
          change dotVec (-cutRowVec G_rem {w}) y = -(((B w : ℤ) - (cutCardOn G F {w} : ℤ)) : ℚ) at hti
          rw [hneg_dot] at hti; unfold dotVec at hti; rw [← cutSum_eq_dot] at hti
          have hmem : w ∈ W := Finset.mem_toList.mp (List.get_mem _ _)
          exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr ⟨w, hmem, by linarith, rfl⟩))
  exact ⟨y, hy_feas.1, htot_y, hsub_y, hdeg_y, hy_cost, hspan_top⟩

/-- **Singh–Lau (`2015`) Iterative Relaxation `(OPT_LP, B + 1)` Theorem
(`singhLau15_iterative_relaxation_opt_B_plus_one`):**
Given any edge-weighted undirected graph `G : UndirEdgeSet n m` (`1 ≤ n`), costs `c : Fin m → ℚ`,
vertex degree bounds `B : Fin n → Nat`, active constrained vertex set `W : Finset (Fin n)`, and
any fractional point `x₀ ∈ [0, 1]^m` feasible for the spanning-tree subtour + degree LP
(`∑ x₀ = n - 1`, `∀ S ≠ ∅, x₀(E(S)) ≤ |S| - 1`, `∀ v ∈ W, x₀(δ(v)) ≤ B v`), iterative
relaxation produces an integral spanning tree `T_edges : Finset (Fin m)` (`(graphOfEdgeSubset G T_edges).IsTree`)
whose cost is at most the LP objective `∑_{e ∈ T_edges} c e ≤ ∑ e, c e * x₀ e` and whose vertex
degrees satisfy `∀ v ∈ W, cutCardOn G T_edges {v} ≤ B v + 1`. -/
theorem singhLau15_iterative_relaxation_opt_B_plus_one {n m : Nat} (hn : 1 ≤ n)
    (G : UndirEdgeSet n m) (c : Fin m → ℚ) (B : Fin n → Nat) (W : Finset (Fin n)) {x₀ : Fin m → ℚ}
    (hbox₀ : ∀ e : Fin m, 0 ≤ x₀ e ∧ x₀ e ≤ 1) (htot₀ : ∑ e : Fin m, x₀ e = (n : ℚ) - 1)
    (hsub₀ : ∀ S : Finset (Fin n), S.Nonempty → internalSum G S x₀ ≤ (S.card : ℚ) - 1)
    (hdeg₀ : ∀ v ∈ W, cutSum G {v} x₀ ≤ (B v : ℚ)) : ∃ T_edges : Finset (Fin m),
      (graphOfEdgeSubset G T_edges).IsTree ∧
      T_edges.card = n - 1 ∧
      (∑ e ∈ T_edges, c e) ≤ ∑ e : Fin m, c e * x₀ e ∧
      ∀ v ∈ W, cutCardOn G T_edges {v} ≤ B v + 1 := by
  classical
  -- Main induction on `fuel = E_rem.card + W_act.card`.
  have hloop : ∀ (fuel : Nat) (F E_rem : Finset (Fin m)) (W_act : Finset (Fin n)) (x : Fin m → ℚ),
      E_rem.card + W_act.card ≤ fuel →
      Disjoint F E_rem →
      IsSubtourAcyclic G F →
      (∀ e ∈ F, x e = 1) →
      (∀ e, e ∉ F → e ∉ E_rem → x e = 0) →
      (∀ e : Fin m, 0 ≤ x e ∧ x e ≤ 1) →
      (∑ e : Fin m, x e = (n : ℚ) - 1) →
      (∀ S : Finset (Fin n), S.Nonempty → IsEdgeClosed G F S → internalSum G S x ≤ (S.card : ℚ) - 1) →
      (∀ v ∈ W_act, cutSum G {v} x ≤ (B v : ℚ)) →
      ∃ T_edges : Finset (Fin m),
        F ⊆ T_edges ∧
        T_edges ⊆ F ∪ E_rem ∧
        IsSubtourAcyclic G T_edges ∧
        T_edges.card = n - 1 ∧
        (∑ e ∈ T_edges, c e) ≤ ∑ e : Fin m, c e * x e ∧
        ∀ v ∈ W_act, cutCardOn G T_edges {v} ≤ B v + 1 := by
    have hdone_empty : ∀ (F E_rem : Finset (Fin m)) (W_act : Finset (Fin n)) (x : Fin m → ℚ),
        E_rem = ∅ → IsSubtourAcyclic G F → (∀ e ∈ F, x e = 1) →
        (∀ e, e ∉ F → e ∉ E_rem → x e = 0) → (∑ e : Fin m, x e = (n : ℚ) - 1) →
        (∀ v ∈ W_act, cutSum G {v} x ≤ (B v : ℚ)) →
        ∃ T_edges : Finset (Fin m), F ⊆ T_edges ∧ T_edges ⊆ F ∪ E_rem ∧
          IsSubtourAcyclic G T_edges ∧ T_edges.card = n - 1 ∧
          (∑ e ∈ T_edges, c e) ≤ ∑ e : Fin m, c e * x e ∧
          ∀ v ∈ W_act, cutCardOn G T_edges {v} ≤ B v + 1 := by
      intro F E_rem W_act x hE0 hF_acyc hxF hxOut htot hdeg
      have hsum_F : ∑ e : Fin m, x e = (F.card : ℚ) := by
        rw [← Finset.sum_subset (Finset.subset_univ F)]
        · rw [Finset.sum_congr rfl fun e he => hxF e he]; simp
        · intro e _ heF; exact hxOut e heF (hE0 ▸ Finset.notMem_empty e)
      have hF_card : F.card = n - 1 := by
        have hq : (F.card : ℚ) = (n : ℚ) - 1 := hsum_F.symm.trans htot
        have : ((F.card : ℤ) : ℚ) = ((n - 1 : Nat) : ℚ) := by rw [Nat.cast_sub hn]; push_cast; linarith
        exact_mod_cast this
      have hcost : ∑ e ∈ F, c e = ∑ e : Fin m, c e * x e := by
        rw [← Finset.sum_subset (Finset.subset_univ F)]
        · exact Finset.sum_congr rfl fun e he => by rw [hxF e he, mul_one]
        · intro e _ heF; rw [hxOut e heF (hE0 ▸ Finset.notMem_empty e), mul_zero]
      refine ⟨F, Finset.Subset.rfl, Finset.subset_union_left, hF_acyc, hF_card, le_of_eq hcost, fun v hv => ?_⟩
      have hcs : cutSum G {v} x = (cutCardOn G F {v} : ℚ) := by
        unfold cutSum cutCardOn; rw [← Finset.sum_subset (Finset.subset_univ F)]
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_congr rfl fun e he => hxF e (Finset.mem_filter.mp he).1]; simp
        · intro e _ heF; split_ifs; exact hxOut e heF (hE0 ▸ Finset.notMem_empty e); rfl
      have hnat : cutCardOn G F {v} ≤ B v := by exact_mod_cast (hcs ▸ hdeg v hv)
      omega
    intro fuel
    induction fuel with
    | zero =>
        intro F E_rem W_act x hfuel _ hF_acyc hxF hxOut _ htot _ hdeg
        exact hdone_empty F E_rem W_act x (Finset.card_eq_zero.mp (by omega)) hF_acyc hxF hxOut htot hdeg
    | succ fuel ih =>
        intro F E_rem W_act x hfuel hdisj hF_acyc hxF hxOut hbox htot hsub hdeg
        by_cases hE_empty : E_rem = ∅
        · exact hdone_empty F E_rem W_act x hE_empty hF_acyc hxF hxOut htot hdeg
        · -- `E_rem` is nonempty: restrict variables to `E_rem` and move to an extreme point `y`.
          let k := E_rem.card; have hk : 1 ≤ k := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE_empty)
          let emb : Fin k ↪ Fin m :=
            ⟨fun i => (E_rem.equivFin.symm i).1, fun i j h => E_rem.equivFin.symm.injective (Subtype.ext h)⟩
          have hemb_mem : ∀ i : Fin k, emb i ∈ E_rem := fun i => (E_rem.equivFin.symm i).2
          have hemb_notF : ∀ i : Fin k, emb i ∉ F := fun i => Finset.disjoint_right.mp hdisj (hemb_mem i)
          have hsum_E_rem : ∀ (f : Fin m → ℚ), ∑ i : Fin k, f (emb i) = ∑ e ∈ E_rem, f e := by
            intro f
            refine Fintype.sum_equiv E_rem.equivFin.symm (fun i => f (emb i)) (fun e : E_rem => f e.1)
              (fun _ => rfl) |>.trans ?_
            rw [Finset.univ_eq_attach]; exact Finset.sum_attach E_rem f
          let G_rem : UndirEdgeSet n k := restrictEdges G emb; let y₀ : Fin k → ℚ := fun i => x (emb i)
          let c_rem : Fin k → ℚ := fun i => c (emb i)
          have hdecomp_pred : ∀ (P : Fin m → Bool) (z : Fin m → ℚ),
              (∀ e ∈ F, z e = 1) → (∀ e, e ∉ F → e ∉ E_rem → z e = 0) →
              (∑ e : Fin m, if P e = true then z e else 0) =
                ((F.filter fun e => P e = true).card : ℚ) +
                ∑ i : Fin k, if P (emb i) = true then z (emb i) else 0 := by
            intro P z hzF hzOut; rw [← Finset.sum_subset (Finset.subset_univ (F ∪ E_rem)), Finset.sum_union hdisj]
            · congr 1
              · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
                  Finset.sum_congr rfl fun e he => hzF e (Finset.mem_filter.mp he).1]; simp
              · rw [← hsum_E_rem]
            · intro e _ hnot; split_ifs
              · exact hzOut e (fun h => hnot (Finset.mem_union_left _ h))
                  (fun h => hnot (Finset.mem_union_right _ h))
              · rfl
          have hdecomp_int : ∀ (S : Finset (Fin n)) (z : Fin m → ℚ),
              (∀ e ∈ F, z e = 1) → (∀ e, e ∉ F → e ∉ E_rem → z e = 0) →
              internalSum G S z = (internalCardOn G F S : ℚ) +
                internalSum G_rem S (fun i => z (emb i)) := fun S z hzF hzOut =>
            hdecomp_pred (edgeInternalSet G S) z hzF hzOut
          have hdecomp_cut : ∀ (v : Fin n) (z : Fin m → ℚ),
              (∀ e ∈ F, z e = 1) → (∀ e, e ∉ F → e ∉ E_rem → z e = 0) →
              cutSum G {v} z = (cutCardOn G F {v} : ℚ) + cutSum G_rem {v} (fun i => z (emb i)) := fun v z hzF hzOut =>
            hdecomp_pred (edgeCrossesSet G {v}) z hzF hzOut
          -- Verify `y₀` satisfies the residual LP on `G_rem`.
          have hy₀_tot : internalSum G_rem Finset.univ y₀ = (subtourRhs G F Finset.univ : ℚ) := by
            have hd := hdecomp_int Finset.univ x hxF hxOut; rw [internalSum_univ, internalCardOn_univ] at hd
            unfold subtourRhs; rw [Finset.card_univ, Fintype.card_fin, internalCardOn_univ]; push_cast; linarith
          have hy₀_sub : ∀ S : Finset (Fin n), S.Nonempty → IsEdgeClosed G F S →
              internalSum G_rem S y₀ ≤ (subtourRhs G F S : ℚ) := by
            intro S hne hcl; have hd := hdecomp_int S x hxF hxOut
            unfold subtourRhs; push_cast; linarith [hsub S hne hcl]
          have hy₀_deg : ∀ v ∈ W_act, cutSum G_rem {v} y₀ ≤ ((B v : ℤ) - (cutCardOn G F {v} : ℤ) : ℚ) := by
            intro v hv; have hd := hdecomp_cut v x hxF hxOut; push_cast; linarith [hdeg v hv]
          -- Move to an extreme point `y` of the residual LP.
          obtain ⟨y, hy_box, hy_tot, hy_sub, hy_deg, hy_cost, hy_top⟩ :=
            mbdst_extreme_point_exists hn G F G_rem W_act B c_rem
              (fun i => hbox (emb i)) hy₀_tot hy₀_sub hy₀_deg
          -- Lift `y` back to `x* : Fin m → ℚ`.
          let xStar : Fin m → ℚ := fun e =>
            if e ∈ F then 1
            else if hE : e ∈ E_rem then y (E_rem.equivFin ⟨e, hE⟩)
            else 0
          have hxS_F : ∀ e ∈ F, xStar e = 1 := fun e he => by simp [xStar, he]
          have hxS_E : ∀ i : Fin k, xStar (emb i) = y i := fun i => by
            dsimp [xStar]; simp only [hemb_notF i, hemb_mem i, ↓reduceIte, ↓reduceDIte]
            have : (⟨emb i, hemb_mem i⟩ : E_rem) = E_rem.equivFin.symm i := Subtype.ext rfl
            rw [this, Equiv.apply_symm_apply]
          have hxS_Out : ∀ e, e ∉ F → e ∉ E_rem → xStar e = 0 := fun e h1 h2 => by
            simp [xStar, h1, h2]
          have hxS_box : ∀ e : Fin m, 0 ≤ xStar e ∧ xStar e ≤ 1 := fun e => by
            dsimp [xStar]; split_ifs with h1 h2
            · exact ⟨zero_le_one, le_rfl⟩
            · exact hy_box _
            · exact ⟨le_rfl, zero_le_one⟩
          have hxS_cost : ∑ e : Fin m, c e * xStar e ≤ ∑ e : Fin m, c e * x e := by
            have hrew : ∀ z : Fin m → ℚ, (∀ e ∈ F, z e = 1) →
                (∀ e, e ∉ F → e ∉ E_rem → z e = 0) →
                ∑ e : Fin m, c e * z e = (∑ e ∈ F, c e) + dotVec c_rem (fun i => z (emb i)) := by
              intro z hzF hzOut; rw [← Finset.sum_subset (Finset.subset_univ (F ∪ E_rem)), Finset.sum_union hdisj]
              · congr 1
                · refine Finset.sum_congr rfl fun e he => by rw [hzF e he, mul_one]
                · unfold dotVec; rw [← hsum_E_rem]
              · intro e _ hnot; have h1 : e ∉ F := fun h => hnot (Finset.mem_union_left _ h)
                have h2 : e ∉ E_rem := fun h => hnot (Finset.mem_union_right _ h); rw [hzOut e h1 h2, mul_zero]
            rw [hrew xStar hxS_F hxS_Out, hrew x hxF hxOut]; have hfx : (fun i => xStar (emb i)) = y := funext hxS_E
            rw [hfx]; linarith
          have hxS_tot : ∑ e : Fin m, xStar e = (n : ℚ) - 1 := by
            have hd := hdecomp_int Finset.univ xStar hxS_F hxS_Out; rw [internalSum_univ, internalCardOn_univ] at hd
            have hfx : (fun i => xStar (emb i)) = y := funext hxS_E; rw [hfx, hy_tot] at hd
            unfold subtourRhs at hd; rw [Finset.card_univ, Fintype.card_fin, internalCardOn_univ] at hd
            push_cast at hd; linarith
          have hxS_sub_all : ∀ S : Finset (Fin n), S.Nonempty → internalSum G S xStar ≤ (S.card : ℚ) - 1 := by
            have hall := subtour_all_of_closed (fun i => (hy_box i).1) hy_sub; intro S hne
            have hd := hdecomp_int S xStar hxS_F hxS_Out; have hfx : (fun i => xStar (emb i)) = y := funext hxS_E
            rw [hfx] at hd; have hle := hall S hne; unfold subtourRhs at hle; push_cast at hle; linarith
          have hxS_deg : ∀ v ∈ W_act, cutSum G {v} xStar ≤ (B v : ℚ) := by
            intro v hv; have hd := hdecomp_cut v xStar hxS_F hxS_Out
            have hfx : (fun i => xStar (emb i)) = y := funext hxS_E
            rw [hfx] at hd; have hle := hy_deg v hv; push_cast at hle; linarith
          -- Case 1: Some residual edge has `y i = 0`: drop it from `E_rem`.
          by_cases hzero : ∃ i : Fin k, y i = 0
          · obtain ⟨i₀, hi₀⟩ := hzero; let e₀ := emb i₀; let E_rem' := E_rem.erase e₀
            have hE_card : E_rem'.card + W_act.card ≤ fuel := by
              have : E_rem'.card = E_rem.card - 1 := Finset.card_erase_of_mem (hemb_mem i₀); omega
            have hdisj' : Disjoint F E_rem' := Finset.disjoint_of_subset_right (Finset.erase_subset e₀ E_rem) hdisj
            have hxS_Out' : ∀ e, e ∉ F → e ∉ E_rem' → xStar e = 0 := by
              intro e h1 h2
              by_cases he : e = e₀
              · subst he; rw [hxS_E i₀, hi₀]
              · exact hxS_Out e h1 fun hE => h2 (Finset.mem_erase.mpr ⟨he, hE⟩)
            obtain ⟨T_edges, hFT, hTsub, hTacyc, hTcard, hTcost, hTdeg⟩ :=
              ih F E_rem' W_act xStar hE_card hdisj' hF_acyc hxS_F hxS_Out' hxS_box
                hxS_tot (fun S hne _ => hxS_sub_all S hne) hxS_deg
            exact ⟨T_edges, hFT, hTsub.trans (Finset.union_subset_union_right (Finset.erase_subset _ _)),
              hTacyc, hTcard, hTcost.trans hxS_cost, hTdeg⟩
          -- Case 2: Some residual edge has `y i = 1`: move it from `E_rem` into `F`.
          · by_cases hone : ∃ i : Fin k, y i = 1
            · obtain ⟨i₁, hi₁⟩ := hone; let e₁ := emb i₁; let F' := insert e₁ F; let E_rem' := E_rem.erase e₁
              have hE_card : E_rem'.card + W_act.card ≤ fuel := by
                have : E_rem'.card = E_rem.card - 1 := Finset.card_erase_of_mem (hemb_mem i₁); omega
              have hdisj' : Disjoint F' E_rem' := by
                rw [Finset.disjoint_insert_left]
                exact ⟨Finset.notMem_erase e₁ E_rem,
                  Finset.disjoint_of_subset_right (Finset.erase_subset e₁ E_rem) hdisj⟩
              have hxS_F' : ∀ e ∈ F', xStar e = 1 := by
                intro e he; rcases Finset.mem_insert.mp he with rfl | h
                · rw [hxS_E i₁, hi₁]
                · exact hxS_F e h
              have hxS_Out' : ∀ e, e ∉ F' → e ∉ E_rem' → xStar e = 0 := by
                intro e h1 h2; have hnF : e ∉ F := fun h => h1 (Finset.mem_insert_of_mem h)
                have hne : e ≠ e₁ := fun h => h1 (h ▸ Finset.mem_insert_self e₁ F)
                exact hxS_Out e hnF fun hE => h2 (Finset.mem_erase.mpr ⟨hne, hE⟩)
              have hF'_acyc : IsSubtourAcyclic G F' := by
                intro S hne
                have hle_sum : (internalCardOn G F' S : ℚ) ≤ internalSum G S xStar := by
                  unfold internalCardOn internalSum
                  calc ((F'.filter fun e => edgeInternalSet G S e = true).card : ℚ)
                      = ∑ e ∈ F'.filter (fun e => edgeInternalSet G S e = true),
                          if edgeInternalSet G S e = true then xStar e else 0 := by
                            have hones : ∑ e ∈ F'.filter (fun e => edgeInternalSet G S e = true),
                                (if edgeInternalSet G S e = true then xStar e else 0) =
                                ∑ _ ∈ F'.filter (fun e => edgeInternalSet G S e = true), (1 : ℚ) :=
                              Finset.sum_congr rfl fun e he => by
                                rcases Finset.mem_filter.mp he with ⟨h1, h2⟩
                                simp only [h2, ↓reduceIte, hxS_F' e h1]
                            rw [hones]; simp
                    _ ≤ ∑ e : Fin m, if edgeInternalSet G S e = true then xStar e else 0 :=
                        Finset.sum_le_univ_sum_of_nonneg fun e => by
                          split_ifs; exact (hxS_box e).1; exact le_rfl
                have hq : (internalCardOn G F' S : ℚ) ≤ (S.card : ℚ) - 1 := hle_sum.trans (hxS_sub_all S hne)
                have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hne
                have : (internalCardOn G F' S : ℚ) ≤ ((S.card - 1 : Nat) : ℚ) := by
                  rw [Nat.cast_sub hSpos]; push_cast; linarith
                exact_mod_cast this
              obtain ⟨T_edges, hFT, hTsub, hTacyc, hTcard, hTcost, hTdeg⟩ :=
                ih F' E_rem' W_act xStar hE_card hdisj' hF'_acyc hxS_F' hxS_Out' hxS_box
                  hxS_tot (fun S hne _ => hxS_sub_all S hne) hxS_deg
              have hunion_sub : F' ∪ E_rem' ⊆ F ∪ E_rem := by
                intro e he
                rcases Finset.mem_union.mp he with h1 | h2
                · rcases Finset.mem_insert.mp h1 with rfl | h1'
                  · exact Finset.mem_union_right F (hemb_mem i₁)
                  · exact Finset.mem_union_left E_rem h1'
                · exact Finset.mem_union_right F (Finset.mem_of_mem_erase h2)
              exact ⟨T_edges, (Finset.subset_insert e₁ F).trans hFT, hTsub.trans hunion_sub,
                hTacyc, hTcard, hTcost.trans hxS_cost, hTdeg⟩
            -- Case 3: Strictly fractional `0 < y i < 1` on `E_rem` -> apply Singh–Lau dichotomy!
            · push Not at hzero hone
              have hy_pos : ∀ i : Fin k, 0 < y i := fun i => lt_of_le_of_ne (hy_box i).1 (Ne.symm (hzero i))
              have hy_lt : ∀ i : Fin k, y i < 1 := fun i => lt_of_le_of_ne (hy_box i).2 (hone i)
              obtain ⟨ℒ, hℒ_tight, hℒ_lam, hℒ_li, hℒ_span⟩ := exists_laminar_tight_subtour_same_span hy_pos hy_sub
              let W_tight : Finset (Fin n) := W_act.filter fun v =>
                cutSum G_rem {v} y = ((B v : ℤ) - (cutCardOn G F {v} : ℤ) : ℚ)
              have hspan_comb : Submodule.span ℚ
                  (Set.range (fun S : ℒ => internalRowVec G_rem S.1) ∪
                   (fun v => cutRowVec G_rem {v}) '' (W_tight : Set (Fin n))) = ⊤ := by
                rw [eq_top_iff, ← hy_top, Submodule.span_le]
                rintro v ((⟨e, h0 | h1, rfl⟩ | ⟨S, hSt, rfl⟩) | ⟨w, hw, htw, rfl⟩)
                · exact False.elim (hzero e h0)
                · exact False.elim (hone e h1)
                · have hmem : internalRowVec G_rem S ∈ Submodule.span ℚ
                      (Set.range (fun X : ℒ => internalRowVec G_rem X.1)) := by
                    rw [← hℒ_span]; exact Submodule.subset_span ⟨S, hSt, rfl⟩
                  exact Submodule.span_mono Set.subset_union_left hmem
                · exact Submodule.subset_span (Or.inr ⟨w, Finset.mem_filter.mpr ⟨hw, htw⟩, rfl⟩)
              obtain ⟨T, hT_sub, hT_li, hT_card⟩ :=
                exists_li_extension_full_span (fun S : ℒ => internalRowVec G_rem S.1) hℒ_li
                  W_tight (fun v => cutRowVec G_rem {v}) hspan_comb
              rw [Fintype.card_coe] at hT_card; let B_rem : Fin n → Nat := fun v => B v - cutCardOn G F {v}
              have hT_tight : ∀ v ∈ T, cutSum G_rem {v} y = (B_rem v : ℚ) := by
                intro v hv; have hv' := Finset.mem_filter.mp (hT_sub hv)
                have hcs_nn : 0 ≤ cutSum G_rem {v} y := by
                  unfold cutSum; exact Finset.sum_nonneg fun i _ => by
                    split_ifs; exact le_of_lt (hy_pos i); exact le_rfl
                have hB_ge : cutCardOn G F {v} ≤ B v := by
                  have : (0 : ℚ) ≤ ((B v : ℤ) - (cutCardOn G F {v} : ℤ) : ℚ) := by linarith [hv'.2]
                  have : (cutCardOn G F {v} : ℤ) ≤ (B v : ℤ) := by exact_mod_cast (by linarith :
                    ((cutCardOn G F {v} : ℤ) : ℚ) ≤ ((B v : ℤ) : ℚ))
                  omega
                rw [hv'.2]; dsimp [B_rem]; rw [Nat.cast_sub hB_ge]; push_cast; rfl
              obtain ⟨v₀, hv₀T, hv₀_deg⟩ :=
                singhLau15_bfs_dichotomy hk hy_pos hy_lt hℒ_tight hℒ_lam hT_tight hT_li hT_card
              have hv₀W : v₀ ∈ W_act := (Finset.mem_filter.mp (hT_sub hv₀T)).1
              have hB_ge₀ : cutCardOn G F {v₀} ≤ B v₀ := by
                have hv' := Finset.mem_filter.mp (hT_sub hv₀T)
                have hcs_nn : 0 ≤ cutSum G_rem {v₀} y := by
                  unfold cutSum; exact Finset.sum_nonneg fun i _ => by
                    split_ifs; exact le_of_lt (hy_pos i); exact le_rfl
                have : (cutCardOn G F {v₀} : ℤ) ≤ (B v₀ : ℤ) := by
                  exact_mod_cast (by linarith [hv'.2] : ((cutCardOn G F {v₀} : ℤ) : ℚ) ≤ ((B v₀ : ℤ) : ℚ))
                omega
              -- Drop `v₀` from `W_act`: every `T_edges ⊆ F ∪ E_rem` has `deg_{T}(v₀) ≤ B v₀ + 1`!
              let W_act' := W_act.erase v₀
              have hW_card : E_rem.card + W_act'.card ≤ fuel := by
                have hpos : 0 < W_act.card := Finset.card_pos.mpr ⟨v₀, hv₀W⟩
                have : W_act'.card = W_act.card - 1 := Finset.card_erase_of_mem hv₀W; omega
              obtain ⟨T_edges, hFT, hTsub, hTacyc, hTcard, hTcost, hTdeg⟩ :=
                ih F E_rem W_act' xStar hW_card hdisj hF_acyc hxS_F hxS_Out hxS_box
                  hxS_tot (fun S hne _ => hxS_sub_all S hne)
                  (fun v hv => hxS_deg v (Finset.mem_of_mem_erase hv))
              have hdeg_v₀ : cutCardOn G T_edges {v₀} ≤ B v₀ + 1 := by
                have hE_eq : cutCardOn G E_rem {v₀} = cutCard G_rem {v₀} := cutCardOn_restrict_eq G E_rem {v₀}
                have hle_union := cutCardOn_le_union_add G hTsub {v₀}; dsimp [B_rem] at hv₀_deg; omega
              refine ⟨T_edges, hFT, hTsub, hTacyc, hTcard, hTcost.trans hxS_cost, fun v hv => ?_⟩
              by_cases hv0 : v = v₀
              · subst hv0; exact hdeg_v₀
              · exact hTdeg v (Finset.mem_erase.mpr ⟨hv0, hv⟩)
  obtain ⟨T_edges, _, _, hTacyc, hTcard, hTcost, hTdeg⟩ :=
    hloop (m + W.card) ∅ Finset.univ W x₀
      (by rw [Finset.card_univ, Fintype.card_fin])
      (Finset.disjoint_empty_left _)
      (fun S _ => by simp [internalCardOn])
      (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun e _ h => False.elim (h (Finset.mem_univ e)))
      hbox₀ htot₀ (fun S hne _ => hsub₀ S hne) hdeg₀
  exact ⟨T_edges, isTree_graphOfEdgeSubset_of_subtourAcyclic hn G hTacyc hTcard, hTcard, hTcost, hTdeg⟩

/-- **Goemans (`2006`) `(OPT_LP, B + 2)` Bound as a Strict Corollary (`goemans06_B_plus_two_corollary`):**
Every spanning tree returned by `singhLau15_iterative_relaxation_opt_B_plus_one` satisfies
Goemans' (`2006`) `(OPT_LP, B + 2)` guarantee with a strict `+1` degree margin. -/
theorem goemans06_B_plus_two_corollary {n m : Nat} (hn : 1 ≤ n)
    (G : UndirEdgeSet n m) (c : Fin m → ℚ) (B : Fin n → Nat) (W : Finset (Fin n)) {x₀ : Fin m → ℚ}
    (hbox₀ : ∀ e : Fin m, 0 ≤ x₀ e ∧ x₀ e ≤ 1) (htot₀ : ∑ e : Fin m, x₀ e = (n : ℚ) - 1)
    (hsub₀ : ∀ S : Finset (Fin n), S.Nonempty → internalSum G S x₀ ≤ (S.card : ℚ) - 1)
    (hdeg₀ : ∀ v ∈ W, cutSum G {v} x₀ ≤ (B v : ℚ)) : ∃ T_edges : Finset (Fin m),
      (graphOfEdgeSubset G T_edges).IsTree ∧
      (∑ e ∈ T_edges, c e) ≤ ∑ e : Fin m, c e * x₀ e ∧
      ∀ v ∈ W, cutCardOn G T_edges {v} ≤ B v + 2 := by
  obtain ⟨T, htree, _, hcost, hdeg⟩ :=
    singhLau15_iterative_relaxation_opt_B_plus_one hn G c B W hbox₀ htot₀ hsub₀ hdeg₀
  exact ⟨T, htree, hcost, fun v hv => le_trans (hdeg v hv) (Nat.le_succ _)⟩

/-- **Fürer–Raghavachari (`1994`) Unweighted `Δ* + 1` Recovery (`furerRaghavachari94_unweighted_delta_plus_one`):**
If `G` admits an integral spanning tree `T_opt` of maximum degree `≤ Δ*`, then the uniform bound
`B ≡ Δ*` is LP-feasible (witnessed by `χ_{T_opt}`), and Singh–Lau iterative relaxation produces a
spanning tree of maximum degree `≤ Δ* + 1` matching Fürer–Raghavachari (`1994`). -/
theorem furerRaghavachari94_unweighted_delta_plus_one {n m : Nat} (hn : 1 ≤ n)
    (G : UndirEdgeSet n m) (Δstar : Nat) {T_opt : Finset (Fin m)}
    (hacyc : IsSubtourAcyclic G T_opt) (hcard : T_opt.card = n - 1)
    (hdeg_opt : ∀ v : Fin n, cutCardOn G T_opt {v} ≤ Δstar) : ∃ T_edges : Finset (Fin m),
      (graphOfEdgeSubset G T_edges).IsTree ∧
      ∀ v : Fin n, cutCardOn G T_edges {v} ≤ Δstar + 1 := by
  classical
  let x₀ : Fin m → ℚ := fun e => if e ∈ T_opt then 1 else 0
  have hbox₀ : ∀ e : Fin m, 0 ≤ x₀ e ∧ x₀ e ≤ 1 := fun e => by
    dsimp [x₀]; split_ifs <;> norm_num
  have htot₀ : ∑ e : Fin m, x₀ e = (n : ℚ) - 1 := by
    dsimp [x₀]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : (Finset.univ.filter fun e : Fin m => e ∈ T_opt) = T_opt := by ext e; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_sub hn]; norm_num
  have hsub₀ : ∀ S : Finset (Fin n), S.Nonempty → internalSum G S x₀ ≤ (S.card : ℚ) - 1 := by
    intro S hne
    have heq : internalSum G S x₀ = (internalCardOn G T_opt S : ℚ) := by
      unfold internalSum internalCardOn; dsimp [x₀]; rw [← Finset.sum_subset (Finset.subset_univ T_opt)]
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hones : ∑ e ∈ T_opt.filter (fun e => edgeInternalSet G S e = true),
            (if e ∈ T_opt then (1 : ℚ) else 0) =
            ∑ _ ∈ T_opt.filter (fun e => edgeInternalSet G S e = true), (1 : ℚ) :=
          Finset.sum_congr rfl fun e he => by simp only [(Finset.mem_filter.mp he).1, ↓reduceIte]
        rw [hones]; simp
      · intro e _ heT; simp [heT]
    rw [heq]; have hle : internalCardOn G T_opt S ≤ S.card - 1 := hacyc S hne
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
    have hq : (internalCardOn G T_opt S : ℚ) ≤ ((S.card - 1 : Nat) : ℚ) := by exact_mod_cast hle
    rw [Nat.cast_sub hpos] at hq; push_cast at hq; exact hq
  have hdeg₀ : ∀ v ∈ (Finset.univ : Finset (Fin n)), cutSum G {v} x₀ ≤ (Δstar : ℚ) := by
    intro v _
    have heq : cutSum G {v} x₀ = (cutCardOn G T_opt {v} : ℚ) := by
      unfold cutSum cutCardOn; dsimp [x₀]; rw [← Finset.sum_subset (Finset.subset_univ T_opt)]
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hones : ∑ e ∈ T_opt.filter (fun e => edgeCrossesSet G {v} e = true),
            (if e ∈ T_opt then (1 : ℚ) else 0) =
            ∑ _ ∈ T_opt.filter (fun e => edgeCrossesSet G {v} e = true), (1 : ℚ) :=
          Finset.sum_congr rfl fun e he => by simp only [(Finset.mem_filter.mp he).1, ↓reduceIte]
        rw [hones]; simp
      · intro e _ heT; simp [heT]
    rw [heq]; exact_mod_cast hdeg_opt v
  obtain ⟨T, htree, _, _, hdeg⟩ :=
    singhLau15_iterative_relaxation_opt_B_plus_one hn G (fun _ => 0) (fun _ => Δstar)
      Finset.univ hbox₀ htot₀ hsub₀ hdeg₀
  exact ⟨T, htree, fun v => hdeg v (Finset.mem_univ v)⟩


/-! ## Section 2B: Lau–Naor–Salavatipour–Singh (`2009`) `(2, 2B + 3)` Degree-Bounded `SNDP` -/

/-- Subtree `{X ∈ ℒ | X ⊆ S}` beneath `S` inside a laminar family `ℒ`. -/
def laminarSubtree {α : Type*} [DecidableEq α] (ℒ : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  ℒ.filter fun X => X ⊆ S

/-- Exact subtree-cardinality recursion in a laminar family `ℒ` of nonempty sets:
`|(laminarSubtree ℒ S)| = 1 + ∑_{C ∈ laminarChildren ℒ S} |(laminarSubtree ℒ C)|`. -/
theorem laminarSubtree_card_eq {α : Type*} [DecidableEq α]
    {ℒ : Finset (Finset α)} (hlam : IsLaminar ℒ) (hne : ∀ X ∈ ℒ, X.Nonempty) {S : Finset α} (hS : S ∈ ℒ) :
    (laminarSubtree ℒ S).card =
      1 + ∑ C ∈ laminarChildren ℒ S, (laminarSubtree ℒ C).card := by
  classical
  have hpart : laminarSubtree ℒ S = insert S ((laminarChildren ℒ S).biUnion (laminarSubtree ℒ)) := by
    ext X; simp only [laminarSubtree, Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]; constructor
    · rintro ⟨hXℒ, hXS⟩
      by_cases hEq : X = S
      · exact Or.inl hEq
      · right; let cands := ℒ.filter fun Y => X ⊆ Y ∧ Y ⊂ S
        have hcne : cands.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨hXℒ, Finset.Subset.rfl,
          Finset.ssubset_iff_subset_ne.mpr ⟨hXS, hEq⟩⟩⟩
        obtain ⟨C, hC_mem, hC_max⟩ := Finset.exists_max_image cands Finset.card hcne
        rcases Finset.mem_filter.mp hC_mem with ⟨hCℒ, hXC, hCS⟩
        refine ⟨C, mem_laminarChildren.mpr ⟨⟨hCℒ, hCS⟩, fun Y hYℒ hYS hCY => ?_⟩, hXℒ, hXC⟩
        have hY_in : Y ∈ cands := Finset.mem_filter.mpr ⟨hYℒ, hXC.trans hCY, hYS⟩
        exact (Finset.eq_of_subset_of_card_le hCY (hC_max Y hY_in)).symm
    · rintro (rfl | ⟨C, hCch, hXℒ, hXC⟩)
      · exact ⟨hS, Finset.Subset.rfl⟩
      · exact ⟨hXℒ, hXC.trans (mem_laminarChildren.mp hCch).1.2.subset⟩
  have hS_not : S ∉ (laminarChildren ℒ S).biUnion (laminarSubtree ℒ) := fun hmem => by
    rcases Finset.mem_biUnion.mp hmem with ⟨C, hCch, hSC⟩
    exact (mem_laminarChildren.mp hCch).1.2.not_subset (Finset.mem_filter.mp hSC).2
  have hpw : (laminarChildren ℒ S : Set (Finset α)).PairwiseDisjoint (laminarSubtree ℒ) := by
    intro C₁ h1 C₂ h2 hne_c; change Disjoint (laminarSubtree ℒ C₁) (laminarSubtree ℒ C₂)
    rw [Finset.disjoint_left]; intro X hX1 hX2; obtain ⟨a, ha⟩ := hne X (Finset.mem_filter.mp hX1).1
    exact Finset.disjoint_left.mp (laminarChildren_pairwiseDisjoint hlam S h1 h2 hne_c)
      ((Finset.mem_filter.mp hX1).2 ha) ((Finset.mem_filter.mp hX2).2 ha)
  rw [hpart, Finset.card_insert_of_notMem hS_not, Finset.card_biUnion hpw]; omega

/-- Root subtrees partition a laminar family `ℒ` of nonempty sets:
`∑_{R ∈ laminarRoots ℒ} |(laminarSubtree ℒ R)| = |ℒ|`. -/
theorem laminarSubtree_roots_sum {α : Type*} [DecidableEq α]
    {ℒ : Finset (Finset α)} (hlam : IsLaminar ℒ) (hne : ∀ X ∈ ℒ, X.Nonempty) :
    ∑ R ∈ laminarRoots ℒ, (laminarSubtree ℒ R).card = ℒ.card := by
  classical
  have hpart : (laminarRoots ℒ).biUnion (laminarSubtree ℒ) = ℒ := by
    ext X; simp only [Finset.mem_biUnion, laminarSubtree, Finset.mem_filter]; constructor
    · rintro ⟨_, _, hXℒ, _⟩; exact hXℒ
    · intro hXℒ; let ancs := ℒ.filter fun R => X ⊆ R
      obtain ⟨R, hR_mem, hR_max⟩ := Finset.exists_max_image ancs Finset.card
        ⟨X, Finset.mem_filter.mpr ⟨hXℒ, Finset.Subset.rfl⟩⟩
      rcases Finset.mem_filter.mp hR_mem with ⟨hRℒ, hXR⟩
      refine ⟨R, mem_laminarRoots.mpr ⟨hRℒ, fun Y hYℒ hRY => ?_⟩, hXℒ, hXR⟩
      exact (Finset.eq_of_subset_of_card_le hRY (hR_max Y (Finset.mem_filter.mpr ⟨hYℒ, hXR.trans hRY⟩))).symm
  have hpw : (laminarRoots ℒ : Set (Finset α)).PairwiseDisjoint (laminarSubtree ℒ) := by
    intro R₁ h1 R₂ h2 hne_r; change Disjoint (laminarSubtree ℒ R₁) (laminarSubtree ℒ R₂)
    rw [Finset.disjoint_left]; intro X hX1 hX2
    rcases mem_laminarRoots.mp h1 with ⟨h1ℒ, h1max⟩
    rcases mem_laminarRoots.mp h2 with ⟨h2ℒ, h2max⟩
    have hdisj : Disjoint R₁ R₂ := by
      rcases hlam R₁ h1ℒ R₂ h2ℒ with h | h | h
      · exact False.elim (hne_r (h1max R₂ h2ℒ h).symm)
      · exact False.elim (hne_r (h2max R₁ h1ℒ h))
      · exact h
    obtain ⟨a, ha⟩ := hne X (Finset.mem_filter.mp hX1).1
    exact Finset.disjoint_left.mp hdisj ((Finset.mem_filter.mp hX1).2 ha) ((Finset.mem_filter.mp hX2).2 ha)
  rw [← Finset.card_biUnion hpw, hpart]

/-- Standalone edge-class decomposition for a vertex set `S` and pairwise-disjoint family `ch` of
subsets of `S`: classifies edges into `E_int` (inside `S₀`), `E_out` (`S₀ ↔ Sᶜ`), `E_in`
(`S₀ ↔ U`), `E_thru` (`U ↔ Sᶜ`), and `E_betw` (between distinct children) and proves all five
exact counting and cut-vector identities used in the `LNSS '09` surplus induction. -/
theorem lnss_edge_type_identities {n k : Nat} (G_rem : UndirEdgeSet n k) (y : Fin k → ℚ)
    (S : Finset (Fin n)) (ch : Finset (Finset (Fin n)))
    (hch_sub : ∀ C ∈ ch, C ⊆ S) (hch_pw : (ch : Set (Finset (Fin n))).PairwiseDisjoint id) :
    let U : Finset (Fin n) := ch.biUnion id
    let S₀ : Finset (Fin n) := S \ U
    let E_int := Finset.univ.filter fun e : Fin k =>
      (G_rem.endpoints e).1 ∈ S₀ ∧ (G_rem.endpoints e).2 ∈ S₀
    let E_out := Finset.univ.filter fun e : Fin k =>
      ((G_rem.endpoints e).1 ∈ S₀ ∧ (G_rem.endpoints e).2 ∉ S) ∨
      ((G_rem.endpoints e).2 ∈ S₀ ∧ (G_rem.endpoints e).1 ∉ S)
    let E_in := Finset.univ.filter fun e : Fin k =>
      ((G_rem.endpoints e).1 ∈ S₀ ∧ (G_rem.endpoints e).2 ∈ U) ∨
      ((G_rem.endpoints e).2 ∈ S₀ ∧ (G_rem.endpoints e).1 ∈ U)
    let E_thru := Finset.univ.filter fun e : Fin k =>
      ((G_rem.endpoints e).1 ∈ U ∧ (G_rem.endpoints e).2 ∉ S) ∨
      ((G_rem.endpoints e).2 ∈ U ∧ (G_rem.endpoints e).1 ∉ S)
    let E_betw := Finset.univ.filter fun e : Fin k =>
      (G_rem.endpoints e).1 ∈ U ∧ (G_rem.endpoints e).2 ∈ U ∧
      ∀ C ∈ ch, ¬((G_rem.endpoints e).1 ∈ C ∧ (G_rem.endpoints e).2 ∈ C)
    (∀ e : Fin k, cutRowVec G_rem S e = (if e ∈ E_out then 1 else 0) + (if e ∈ E_thru then 1 else 0)) ∧
    (∀ e : Fin k, (∑ C ∈ ch, cutRowVec G_rem C e) =
      (if e ∈ E_in then 1 else 0) + (if e ∈ E_thru then 1 else 0) +
      2 * (if e ∈ E_betw then 1 else 0)) ∧
    (∑ v ∈ S₀, cutCard G_rem {v} = 2 * E_int.card + E_out.card + E_in.card) ∧
    (cutCard G_rem S = E_out.card + E_thru.card) ∧
    (∑ C ∈ ch, cutCard G_rem C = E_in.card + E_thru.card + 2 * E_betw.card) ∧
    (cutSum G_rem S y - ∑ C ∈ ch, cutSum G_rem C y =
      (∑ e ∈ E_out, y e) - (∑ e ∈ E_in, y e) - 2 * (∑ e ∈ E_betw, y e)) := by
  classical
  intro U S₀ E_int E_out E_in E_thru E_betw
  have hU_sub : U ⊆ S := fun v hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨C, hC, hvC⟩; exact hch_sub C hC hvC
  have hS_row : ∀ e : Fin k, cutRowVec G_rem S e = (if e ∈ E_out then 1 else 0) + (if e ∈ E_thru then 1 else 0) := by
    intro e; unfold cutRowVec edgeCrossesSet
    by_cases huS : (G_rem.endpoints e).1 ∈ S <;> by_cases hvS : (G_rem.endpoints e).2 ∈ S <;>
      by_cases huU : (G_rem.endpoints e).1 ∈ U <;> by_cases hvU : (G_rem.endpoints e).2 ∈ U <;>
      first
      | exact False.elim (huS (hU_sub huU))
      | exact False.elim (hvS (hU_sub hvU))
      | simp only [E_out, E_thru, S₀, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff,
          huS, hvS, huU, hvU, not_true_eq_false, not_false_eq_true, and_true, and_false,
          or_self, or_false, false_or, decide_true, decide_false, ↓reduceIte,
          Bool.false_eq_true, add_zero, zero_add]
  have hch_row : ∀ e : Fin k, (∑ C ∈ ch, cutRowVec G_rem C e) =
      (if e ∈ E_in then 1 else 0) + (if e ∈ E_thru then 1 else 0) +
      2 * (if e ∈ E_betw then 1 else 0) := by
    intro e; let u := (G_rem.endpoints e).1; let v := (G_rem.endpoints e).2
    have hsum_ch : ∑ C ∈ ch, cutRowVec G_rem C e =
        (((ch.filter fun C => edgeCrossesSet G_rem C e = true).card : ℤ) : ℚ) := by
      unfold cutRowVec
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]; norm_cast
    rw [hsum_ch]
    have hsingle : ∀ a b : Fin n, a ∈ U → b ∉ U →
        (((G_rem.endpoints e).1 = a ∧ (G_rem.endpoints e).2 = b) ∨
         ((G_rem.endpoints e).1 = b ∧ (G_rem.endpoints e).2 = a)) →
        (((ch.filter fun C => edgeCrossesSet G_rem C e = true).card : ℤ) : ℚ) =
          (if e ∈ E_in then 1 else 0) + (if e ∈ E_thru then 1 else 0) +
          2 * (if e ∈ E_betw then 1 else 0) := by
      intro a b haU hbU hab
      rcases Finset.mem_biUnion.mp haU with ⟨Ca, hCa, haCa⟩
      change a ∈ Ca at haCa; have haS := hU_sub haU
      have hnb : e ∉ E_betw := by
        simp only [E_betw, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hbU]
      have hfilt : ch.filter (fun C => edgeCrossesSet G_rem C e = true) = {Ca} := by
        ext C; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
        · rintro ⟨hC, hcr⟩; simp only [edgeCrossesSet, decide_eq_true_eq] at hcr
          have hnotb : b ∉ C := fun h => hbU (Finset.mem_biUnion.mpr ⟨C, hC, h⟩)
          have haC : a ∈ C := by rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hcr <;> tauto
          by_contra h; exact Finset.disjoint_left.mp (hch_pw hC hCa h) haC haCa
        · intro hC; rw [hC]; refine ⟨hCa, ?_⟩
          have hnbCa : b ∉ Ca := fun h => hbU (Finset.mem_biUnion.mpr ⟨Ca, hCa, h⟩)
          simp only [edgeCrossesSet, decide_eq_true_eq]
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
          · exact Or.inl ⟨haCa, hnbCa⟩
          · exact Or.inr ⟨hnbCa, haCa⟩
      rw [hfilt, Finset.card_singleton]
      by_cases hbS : b ∈ S
      · have hb0 : b ∈ S₀ := Finset.mem_sdiff.mpr ⟨hbS, hbU⟩
        have hin : e ∈ E_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hab.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2 ▸ hb0, h1 ▸ haU⟩)
            (fun ⟨h1, h2⟩ => Or.inl ⟨h1 ▸ hb0, h2 ▸ haU⟩)⟩
        have hnth : e ∉ E_thru := by
          simp only [E_thru, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_not]
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, haS, hbS]
        simp [hin, hnth, hnb]
      · have hnin : e ∉ E_in := by
          have ha0 : a ∉ S₀ := fun h => (Finset.mem_sdiff.mp h).2 haU
          have hb0 : b ∉ S₀ := fun h => hbS (Finset.mem_sdiff.mp h).1
          simp only [E_in, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, ha0, hb0]
        have hth : e ∈ E_thru := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hab.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1 ▸ haU, h2 ▸ hbS⟩)
            (fun ⟨h1, h2⟩ => Or.inr ⟨h2 ▸ haU, h1 ▸ hbS⟩)⟩
        simp [hnin, hth, hnb]
    by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
    · rcases Finset.mem_biUnion.mp huU with ⟨Cu, hCu, huCu⟩
      rcases Finset.mem_biUnion.mp hvU with ⟨Cv, hCv, hvCv⟩
      change u ∈ Cu at huCu; change v ∈ Cv at hvCv; have huS := hU_sub huU; have hvS := hU_sub hvU
      have hu0 : u ∉ S₀ := fun h => (Finset.mem_sdiff.mp h).2 huU
      have hv0 : v ∉ S₀ := fun h => (Finset.mem_sdiff.mp h).2 hvU
      have hnin : e ∉ E_in := by simp [E_in, u, v, hu0, hv0]
      have hnth : e ∉ E_thru := by simp [E_thru, u, v, huS, hvS]
      by_cases hEq : Cu = Cv
      · have hvCu : v ∈ Cu := hEq ▸ hvCv
        have hnb : e ∉ E_betw := by
          simp only [E_betw, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro _ _ hall; exact hall Cu hCu huCu hvCu
        have hfilt : ch.filter (fun C => edgeCrossesSet G_rem C e = true) = ∅ := by
          ext C; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hC hcr; simp only [edgeCrossesSet, decide_eq_true_eq] at hcr
          by_cases hCeq : C = Cu
          · subst hCeq; exact hcr.elim (fun h => h.2 hvCu) (fun h => h.1 huCu)
          · have hnu : u ∉ C := fun h => Finset.disjoint_left.mp (hch_pw hC hCu hCeq) h huCu
            have hnv : v ∉ C := fun h => Finset.disjoint_left.mp (hch_pw hC hCu hCeq) h hvCu
            exact hcr.elim (fun h => hnu h.1) (fun h => hnv h.2)
        simp [hnin, hnth, hnb, hfilt]
      · have hb : e ∈ E_betw := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU, hvU, fun C hC ⟨h1, h2⟩ => ?_⟩
          have h1eq : C = Cu := by by_contra h; exact Finset.disjoint_left.mp (hch_pw hC hCu h) h1 huCu
          have h2eq : C = Cv := by by_contra h; exact Finset.disjoint_left.mp (hch_pw hC hCv h) h2 hvCv
          exact hEq (h1eq.symm.trans h2eq)
        have hfilt : ch.filter (fun C => edgeCrossesSet G_rem C e = true) = {Cu, Cv} := by
          ext C; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; constructor
          · rintro ⟨hC, hcr⟩; simp only [edgeCrossesSet, decide_eq_true_eq] at hcr
            rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
            · left; by_contra h; exact Finset.disjoint_left.mp (hch_pw hC hCu h) h1 huCu
            · right; by_contra h; exact Finset.disjoint_left.mp (hch_pw hC hCv h) h2 hvCv
          · rintro (hC | hC)
            · rw [hC]; refine ⟨hCu, ?_⟩
              simp only [edgeCrossesSet, decide_eq_true_eq]
              exact Or.inl ⟨huCu, fun h => Finset.disjoint_left.mp (hch_pw hCu hCv hEq) h hvCv⟩
            · rw [hC]; refine ⟨hCv, ?_⟩
              simp only [edgeCrossesSet, decide_eq_true_eq]
              exact Or.inr ⟨fun h => Finset.disjoint_left.mp (hch_pw hCu hCv hEq) huCu h, hvCv⟩
        rw [hfilt, Finset.card_pair hEq]; simp [hnin, hnth, hb]
    · exact hsingle u v huU hvU (Or.inl ⟨rfl, rfl⟩)
    · exact hsingle v u hvU huU (Or.inr ⟨rfl, rfl⟩)
    · have hnin : e ∉ E_in := by simp [E_in, u, v, huU, hvU]
      have hnth : e ∉ E_thru := by simp [E_thru, u, v, huU, hvU]
      have hnb : e ∉ E_betw := by simp [E_betw, u, huU]
      have hfilt : ch.filter (fun C => edgeCrossesSet G_rem C e = true) = ∅ := by
        ext C; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hC hcr; simp only [edgeCrossesSet, decide_eq_true_eq] at hcr
        exact hcr.elim (fun h => huU (Finset.mem_biUnion.mpr ⟨C, hC, h.1⟩))
          (fun h => hvU (Finset.mem_biUnion.mpr ⟨C, hC, h.2⟩))
      simp [hnin, hnth, hnb, hfilt]
  have hown : ∑ v ∈ S₀, cutCard G_rem {v} = 2 * E_int.card + E_out.card + E_in.card := by
    have hq : (∑ v ∈ S₀, (cutCard G_rem {v} : ℚ)) = 2 * (E_int.card : ℚ) + (E_out.card : ℚ) + (E_in.card : ℚ) := by
      have h1 : (∑ v ∈ S₀, (cutCard G_rem {v} : ℚ)) = ∑ e : Fin k,
          ((if (G_rem.endpoints e).1 ∈ S₀ then (1 : ℚ) else 0) +
           (if (G_rem.endpoints e).2 ∈ S₀ then (1 : ℚ) else 0)) := by
        have hdeg_v : ∀ v ∈ S₀, (cutCard G_rem {v} : ℚ) =
            ∑ e : Fin k, if edgeCrossesSet G_rem {v} e = true then (1 : ℚ) else 0 := by
          intro v _; unfold cutCard
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl hdeg_v, Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => sum_singleton_cross_eq_endpoints G_rem S₀ e 1
      have hcf : ∀ A : Finset (Fin k), (A.card : ℚ) = ∑ e : Fin k, if e ∈ A then (1 : ℚ) else 0 :=
        fun A => by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_one]; simp
      rw [h1, hcf E_int, hcf E_out, hcf E_in, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases huS : (G_rem.endpoints e).1 ∈ S <;> by_cases hvS : (G_rem.endpoints e).2 ∈ S <;>
        by_cases huU : (G_rem.endpoints e).1 ∈ U <;> by_cases hvU : (G_rem.endpoints e).2 ∈ U <;>
        first
        | exact False.elim (huS (hU_sub huU))
        | exact False.elim (hvS (hU_sub hvU))
        | (simp only [E_int, E_out, E_in, S₀, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff,
            huS, hvS, huU, hvU, not_true_eq_false, not_false_eq_true, and_true, and_false,
            or_self, or_false, false_or, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] <;> norm_num)
    exact_mod_cast hq
  have hcutS : cutCard G_rem S = E_out.card + E_thru.card := by
    have hq : (cutCard G_rem S : ℚ) = (E_out.card : ℚ) + (E_thru.card : ℚ) := by
      have h1 : (cutCard G_rem S : ℚ) = ∑ e : Fin k, cutRowVec G_rem S e := by
        unfold cutCard cutRowVec
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1, Finset.sum_congr rfl fun e _ => hS_row e, Finset.sum_add_distrib]; simp
    exact_mod_cast hq
  have hcutCh : ∑ C ∈ ch, cutCard G_rem C = E_in.card + E_thru.card + 2 * E_betw.card := by
    have hq : (∑ C ∈ ch, (cutCard G_rem C : ℚ)) = (E_in.card : ℚ) + (E_thru.card : ℚ) + 2 * (E_betw.card : ℚ) := by
      have h1 : ∀ C ∈ ch, (cutCard G_rem C : ℚ) = ∑ e : Fin k, cutRowVec G_rem C e := fun C _ => by
        unfold cutCard cutRowVec
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun e _ => hch_row e,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    exact_mod_cast hq
  have hdiff : cutSum G_rem S y - ∑ C ∈ ch, cutSum G_rem C y =
      (∑ e ∈ E_out, y e) - (∑ e ∈ E_in, y e) - 2 * (∑ e ∈ E_betw, y e) := by
    rw [cutSum_eq_dot]
    have hch_dot : ∑ C ∈ ch, cutSum G_rem C y = ∑ e : Fin k, (∑ C ∈ ch, cutRowVec G_rem C e) * y e := by
      simp_rw [cutSum_eq_dot, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hch_dot, ← Finset.sum_sub_distrib]
    have hpt : ∀ e : Fin k,
        cutRowVec G_rem S e * y e - (∑ C ∈ ch, cutRowVec G_rem C e) * y e =
        (if e ∈ E_out then y e else 0) - (if e ∈ E_in then y e else 0) -
          2 * (if e ∈ E_betw then y e else 0) := fun e => by
      rw [hS_row e, hch_row e]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun e _ => hpt e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  exact ⟨hS_row, hch_row, hown, hcutS, hcutCh, hdiff⟩

/-- **Lau–Naor–Salavatipour–Singh (`2009`) Extreme-Point Dichotomy (`lnss09_bfs_dichotomy`):**
At any strictly sub-half-integral point `y ∈ (0, 1 / 2)^k` (`k ≥ 1`) with a laminar tight
integer-cut family `ℒ` (`cutSum G_rem S y = f S ≥ 1`) and tight degree-constrained vertex set `T`
forming a full-rank `ℚ`-basis (`ℒ.card + T.card = k`), some vertex `v ∈ T` has residual degree
`cutCard G_rem {v} ≤ 4`. -/
theorem lnss09_bfs_dichotomy {n k : Nat} (hk : 1 ≤ k)
    {G_rem : UndirEdgeSet n k} {f : Finset (Fin n) → ℤ} {y : Fin k → ℚ}
    (hy_pos : ∀ e : Fin k, 0 < y e) (hy_half : ∀ e : Fin k, y e < 1 / 2)
    {ℒ : Finset (Finset (Fin n))} (hℒ_lam : IsLaminar ℒ)
    (hℒ_props : ∀ S ∈ ℒ, cutSum G_rem S y = (f S : ℚ) ∧ 1 ≤ f S ∧ S.Nonempty) {T : Finset (Fin n)}
    (hli : LinearIndependent ℚ
      (Sum.elim (fun S : ℒ => cutRowVec G_rem S.1) (fun v : T => cutRowVec G_rem {v.1})))
    (hcard : ℒ.card + T.card = k) : ∃ v ∈ T, cutCard G_rem {v} ≤ 4 := by
  classical
  by_contra hno; push Not at hno
  let Tsets : Finset (Finset (Fin n)) := T.image fun v => ({v} : Finset (Fin n))
  have hdisj_LT : Disjoint ℒ Tsets := by
    rw [Finset.disjoint_left]; intro S hSℒ hST
    rcases Finset.mem_image.mp hST with ⟨v, hvT, rfl⟩
    have heq : Sum.elim (fun X : ℒ => cutRowVec G_rem X.1) (fun w : T => cutRowVec G_rem {w.1})
        (Sum.inl ⟨{v}, hSℒ⟩) =
        Sum.elim (fun X : ℒ => cutRowVec G_rem X.1) (fun w : T => cutRowVec G_rem {w.1})
        (Sum.inr ⟨v, hvT⟩) := rfl
    exact Sum.inl_ne_inr (hli.injective heq)
  let ℒ' : Finset (Finset (Fin n)) := ℒ ∪ Tsets
  have hℒ'_lam : IsLaminar ℒ' := by
    intro A hA B hB
    rcases Finset.mem_union.mp hA with hAℒ | hAT <;> rcases Finset.mem_union.mp hB with hBℒ | hBT
    · exact hℒ_lam A hAℒ B hBℒ
    · rcases Finset.mem_image.mp hBT with ⟨v, _, rfl⟩
      by_cases hv : v ∈ A
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hv))
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr hv))
    · rcases Finset.mem_image.mp hAT with ⟨v, _, rfl⟩
      by_cases hv : v ∈ B
      · exact Or.inl (Finset.singleton_subset_iff.mpr hv)
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr hv))
    · rcases Finset.mem_image.mp hAT with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hBT with ⟨v, _, rfl⟩
      by_cases huv : u = v
      · subst huv; exact Or.inl Finset.Subset.rfl
      · exact Or.inr (Or.inr (Finset.disjoint_singleton.mpr huv))
  have hℒ'_ne : ∀ X ∈ ℒ', X.Nonempty := fun X hX => by
    rcases Finset.mem_union.mp hX with h | h
    · exact (hℒ_props X h).2.2
    · rcases Finset.mem_image.mp h with ⟨v, _, rfl⟩; exact Finset.singleton_nonempty v
  have hℒ'_card : ℒ'.card = k := by
    rw [Finset.card_union_of_disjoint hdisj_LT, Finset.card_image_of_injective _
      (fun _ _ h => Finset.singleton_injective h), hcard]
  have hℒ'_li : LinearIndependent ℚ (fun X : ℒ' => cutRowVec G_rem X.1) := by
    let toL' : Sum ℒ T → ℒ' := fun x => match x with
      | Sum.inl S => ⟨S.1, Finset.mem_union_left Tsets S.2⟩
      | Sum.inr v => ⟨{v.1}, Finset.mem_union_right ℒ (Finset.mem_image_of_mem _ v.2)⟩
    let eEquiv : Sum ℒ T ≃ ℒ' := Equiv.ofBijective toL'
      ⟨fun x₁ x₂ h => by
         rcases x₁ with S₁ | v₁ <;> rcases x₂ with S₂ | v₂
         · dsimp [toL'] at h; have hv : S₁.1 = S₂.1 := congrArg (Subtype.val : ℒ' → Finset (Fin n)) h
           exact congrArg Sum.inl (Subtype.ext hv)
         · dsimp [toL'] at h; have hv : S₁.1 = {v₂.1} := congrArg Subtype.val h
           exact False.elim (Finset.disjoint_left.mp hdisj_LT S₁.2 (hv ▸ Finset.mem_image_of_mem _ v₂.2))
         · dsimp [toL'] at h; have hv : {v₁.1} = S₂.1 := congrArg Subtype.val h
           exact False.elim (Finset.disjoint_left.mp hdisj_LT S₂.2 (hv.symm ▸ Finset.mem_image_of_mem _ v₁.2))
         · dsimp [toL'] at h
           exact congrArg Sum.inr (Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))),
       fun ⟨X, hX⟩ => by
         by_cases hXℒ : X ∈ ℒ
         · exact ⟨Sum.inl ⟨X, hXℒ⟩, rfl⟩
         · rcases Finset.mem_image.mp ((Finset.mem_union.mp hX).resolve_left hXℒ) with ⟨v, hvT, rfl⟩
           exact ⟨Sum.inr ⟨v, hvT⟩, rfl⟩⟩
    have hcomp : (fun X : ℒ' => cutRowVec G_rem X.1) ∘ eEquiv =
        Sum.elim (fun S : ℒ => cutRowVec G_rem S.1) (fun v : T => cutRowVec G_rem {v.1}) := by
      funext x; rcases x with S | v <;> rfl
    exact (linearIndependent_equiv eEquiv).mp (hcomp ▸ hli)
  let surp : Finset (Fin n) → ℤ := fun S => (∑ v ∈ S, (cutCard G_rem {v} : ℤ)) - 2 * ((laminarSubtree ℒ' S).card : ℤ)
  have hli_not_sum_ch : ∀ S ∈ ℒ',
      cutRowVec G_rem S ≠ ∑ C ∈ laminarChildren ℒ' S, cutRowVec G_rem C := fun S hS =>
    linearIndependent_ne_sum_subset hℒ'_li hS
      (fun C hC => Finset.mem_erase.mpr ⟨(mem_laminarChildren.mp hC).1.2.ne, (mem_laminarChildren.mp hC).1.1⟩)
  have hsum_lt_half : ∀ A : Finset (Fin k), A.Nonempty → ∑ e ∈ A, y e < (A.card : ℚ) / 2 :=
    fun A ⟨e₀, he₀⟩ => by
      have hc : (A.card : ℚ) / 2 = ∑ _ ∈ A, (1 / 2 : ℚ) := by simp; ring
      rw [hc]; exact Finset.sum_lt_sum (fun e _ => le_of_lt (hy_half e)) ⟨e₀, he₀, hy_half e₀⟩
  have hsum_pos : ∀ A : Finset (Fin k), A.Nonempty → 0 < ∑ e ∈ A, y e :=
    fun A ⟨e₀, he₀⟩ => Finset.sum_pos' (fun e _ => le_of_lt (hy_pos e)) ⟨e₀, he₀, hy_pos e₀⟩
  have hsum_nn : ∀ A : Finset (Fin k), 0 ≤ ∑ e ∈ A, y e := fun A => Finset.sum_nonneg fun e _ => le_of_lt (hy_pos e)
  -- Bottom-up strong induction on `S.card` for `S ∈ ℒ'`.
  have hsurp_ind : ∀ sz : Nat, ∀ S ∈ ℒ', S.card = sz →
      1 ≤ surp S ∧
      (S ∈ ℒ → surp S = 1 → (cutCard G_rem S : ℤ) = 2 * f S + 1) ∧
      (S ∉ ℒ → 3 ≤ surp S) := by
    intro sz; induction sz using Nat.strong_induction_on with
    | _ sz ih =>
        intro S hSℒ' hSsz
        by_cases hSℒ : S ∈ ℒ
        · let ch := laminarChildren ℒ' S
          have hch_sub : ∀ C ∈ ch, C ∈ ℒ' ∧ C ⊂ S := fun C hC => (mem_laminarChildren.mp hC).1
          have hch_pw := laminarChildren_pairwiseDisjoint hℒ'_lam S
          have hIH_ch : ∀ C ∈ ch, 1 ≤ surp C ∧
              (C ∈ ℒ → surp C = 1 → (cutCard G_rem C : ℤ) = 2 * f C + 1) ∧
              (C ∉ ℒ → 3 ≤ surp C) := fun C hC =>
            ih C.card (hSsz ▸ Finset.card_lt_card (hch_sub C hC).2) C (hch_sub C hC).1 rfl
          let U : Finset (Fin n) := ch.biUnion id
          have hU_sub : U ⊆ S := fun v hv => by
            rcases Finset.mem_biUnion.mp hv with ⟨C, hC, hvC⟩; exact (hch_sub C hC).2.subset hvC
          let S₀ : Finset (Fin n) := S \ U; let own : Nat := ∑ v ∈ S₀, cutCard G_rem {v}
          have hsurp_rec : surp S = (own : ℤ) + (∑ C ∈ ch, surp C) - 2 := by
            have hS_part : S = S₀ ∪ U := (Finset.sdiff_union_of_subset hU_sub).symm
            have hdeg_S : ∑ v ∈ S, (cutCard G_rem {v} : ℤ) =
                (own : ℤ) + ∑ C ∈ ch, ∑ v ∈ C, (cutCard G_rem {v} : ℤ) := by
              rw [hS_part, Finset.sum_union Finset.sdiff_disjoint]
              exact congrArg₂ (· + ·) (by simp [own, S₀]) (by simpa using Finset.sum_biUnion hch_pw)
            dsimp [surp]
            rw [hdeg_S, laminarSubtree_card_eq hℒ'_lam hℒ'_ne hSℒ', Finset.sum_sub_distrib,
              ← Finset.mul_sum]; push_cast; ring
          obtain ⟨hS_row_pt, hch_row_pt, hown_eq, hcutS_eq, hcutCh_eq, hdiff_sum⟩ :=
            lnss_edge_type_identities G_rem y S ch (fun C hC => (hch_sub C hC).2.subset) hch_pw
          let E_int := Finset.univ.filter fun e : Fin k => (G_rem.endpoints e).1 ∈ S₀ ∧ (G_rem.endpoints e).2 ∈ S₀
          let E_out := Finset.univ.filter fun e : Fin k =>
            ((G_rem.endpoints e).1 ∈ S₀ ∧ (G_rem.endpoints e).2 ∉ S) ∨
            ((G_rem.endpoints e).2 ∈ S₀ ∧ (G_rem.endpoints e).1 ∉ S)
          let E_in := Finset.univ.filter fun e : Fin k =>
            ((G_rem.endpoints e).1 ∈ S₀ ∧ (G_rem.endpoints e).2 ∈ U) ∨
            ((G_rem.endpoints e).2 ∈ S₀ ∧ (G_rem.endpoints e).1 ∈ U)
          let E_thru := Finset.univ.filter fun e : Fin k =>
            ((G_rem.endpoints e).1 ∈ U ∧ (G_rem.endpoints e).2 ∉ S) ∨
            ((G_rem.endpoints e).2 ∈ U ∧ (G_rem.endpoints e).1 ∉ S)
          let E_betw := Finset.univ.filter fun e : Fin k =>
            (G_rem.endpoints e).1 ∈ U ∧ (G_rem.endpoints e).2 ∈ U ∧
            ∀ C ∈ ch, ¬((G_rem.endpoints e).1 ∈ C ∧ (G_rem.endpoints e).2 ∈ C)
          change own = 2 * E_int.card + E_out.card + E_in.card at hown_eq
          change cutCard G_rem S = E_out.card + E_thru.card at hcutS_eq
          change ∑ C ∈ ch, cutCard G_rem C = E_in.card + E_thru.card + 2 * E_betw.card at hcutCh_eq
          change cutSum G_rem S y - ∑ C ∈ ch, cutSum G_rem C y =
            (∑ e ∈ E_out, y e) - (∑ e ∈ E_in, y e) - 2 * (∑ e ∈ E_betw, y e) at hdiff_sum
          have hactive_pos : 0 < E_out.card + E_in.card + E_betw.card := by
            by_contra h0
            have ho0 : E_out = ∅ := Finset.card_eq_zero.mp (by omega)
            have hi0 : E_in = ∅ := Finset.card_eq_zero.mp (by omega)
            have hb0 : E_betw = ∅ := Finset.card_eq_zero.mp (by omega); apply hli_not_sum_ch S hSℒ'
            funext e; simp only [Finset.sum_apply]; have h1 := hS_row_pt e; have h2 := hch_row_pt e
            change cutRowVec G_rem S e = (if e ∈ E_out then 1 else 0) + (if e ∈ E_thru then 1 else 0) at h1
            change (∑ C ∈ ch, cutRowVec G_rem C e) = (if e ∈ E_in then 1 else 0) +
              (if e ∈ E_thru then 1 else 0) + 2 * (if e ∈ E_betw then 1 else 0) at h2
            rw [h1, h2, ho0, hi0, hb0]; simp
          have hfS_lb : 2 * f S + 1 ≤ (cutCard G_rem S : ℤ) := by
            have hnz : cutRowVec G_rem S ≠ 0 := hℒ'_li.ne_zero ⟨S, hSℒ'⟩
            have hex : ∃ e : Fin k, edgeCrossesSet G_rem S e = true := by
              by_contra hall; push Not at hall
              apply hnz; funext e; unfold cutRowVec; simp [Bool.eq_false_iff.mpr (hall e)]
            obtain ⟨e₀, he₀⟩ := hex
            have hlt : cutSum G_rem S y < (cutCard G_rem S : ℚ) / 2 := by
              unfold cutSum cutCard
              have hcard_q : ((Finset.univ.filter fun e : Fin k =>
                  edgeCrossesSet G_rem S e = true).card : ℚ) / 2 =
                  ∑ e : Fin k, if edgeCrossesSet G_rem S e = true then (1 / 2 : ℚ) else 0 := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
              rw [hcard_q]
              exact Finset.sum_lt_sum
                (fun e _ => by split_ifs; exact le_of_lt (hy_half e); exact le_rfl)
                ⟨e₀, Finset.mem_univ e₀, by simp only [he₀, ↓reduceIte]; exact hy_half e₀⟩
            rw [(hℒ_props S hSℒ).1] at hlt
            have h2lt : (2 * f S : ℤ) < (cutCard G_rem S : ℤ) := by
              exact_mod_cast (by push_cast; linarith : ((2 * f S : ℤ) : ℚ) < ((cutCard G_rem S : ℤ) : ℚ))
            omega
          -- Case A: some child `C₀ ∈ ch` is a singleton `{v}` with `v ∈ T`.
          by_cases hhasT : ∃ C₀ ∈ ch, C₀ ∉ ℒ
          · obtain ⟨C₀, hC₀_ch, hC₀_nℒ⟩ := hhasT; have hC₀_ge3 : 3 ≤ surp C₀ := (hIH_ch C₀ hC₀_ch).2.2 hC₀_nℒ
            have hsurp_ge2 : 2 ≤ surp S := by
              by_cases hch2 : 2 ≤ ch.card
              · have hpos : 0 < (ch.erase C₀).card := by rw [Finset.card_erase_of_mem hC₀_ch]; omega
                obtain ⟨C₁, hC₁⟩ := Finset.card_pos.mp hpos; have hC₁_ch : C₁ ∈ ch := Finset.mem_of_mem_erase hC₁
                have hne10 : C₁ ≠ C₀ := (Finset.mem_erase.mp hC₁).1
                have hsub2 : ({C₀, C₁} : Finset (Finset (Fin n))) ⊆ ch := fun X hX => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hX
                  exact hX.elim (fun h => h ▸ hC₀_ch) (fun h => h ▸ hC₁_ch)
                have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := surp) hsub2
                  fun C hC _ => by have := (hIH_ch C hC).1; omega
                rw [Finset.sum_pair hne10.symm] at hle; have hC₁_ge1 := (hIH_ch C₁ hC₁_ch).1; omega
              · have hch_eq : ch = {C₀} := Finset.eq_singleton_iff_unique_mem.mpr
                  ⟨hC₀_ch, fun C hC => Finset.card_le_one.mp (by omega) C hC C₀ hC₀_ch⟩
                have hb0 : E_betw.card = 0 := Finset.card_eq_zero.mpr <| by
                  ext e; simp only [E_betw, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.notMem_empty, iff_false, not_and]
                  intro huU hvU hall
                  rcases Finset.mem_biUnion.mp huU with ⟨Cu, hCu, huCu⟩
                  rcases Finset.mem_biUnion.mp hvU with ⟨Cv, hCv, hvCv⟩
                  rw [hch_eq, Finset.mem_singleton] at hCu hCv; exact hall C₀ hC₀_ch (hCu ▸ huCu) (hCv ▸ hvCv)
                have hsum_eq : ∑ C ∈ ch, surp C = surp C₀ := by rw [hch_eq, Finset.sum_singleton]
                omega
            exact ⟨by omega, fun _ h1 => by omega, fun hn => False.elim (hn hSℒ)⟩
          -- Case B: all children `C ∈ ch` lie in `ℒ`.
          · push Not at hhasT; let D : ℤ := f S - ∑ C ∈ ch, f C
            have hD_eq : (D : ℚ) = (∑ e ∈ E_out, y e) - (∑ e ∈ E_in, y e) - 2 * (∑ e ∈ E_betw, y e) := by
              dsimp [D]; push_cast; rw [← (hℒ_props S hSℒ).1]
              rw [Finset.sum_congr rfl fun C hC => ((hℒ_props C (hhasT C hC)).1).symm]; exact hdiff_sum
            have hB1 : 2 * D ≤ (E_out.card : ℤ) - 1 := by
              have hlt : 2 * (D : ℚ) < (E_out.card : ℚ) := by
                by_cases ho : E_out.Nonempty
                · linarith [hsum_lt_half E_out ho, hsum_nn E_in, hsum_nn E_betw]
                · rw [Finset.not_nonempty_iff_eq_empty] at ho; have ho0 : E_out.card = 0 := by rw [ho]; simp
                  have hpos : 0 < (∑ e ∈ E_in, y e) + 2 * (∑ e ∈ E_betw, y e) := by
                    by_cases hi : E_in.Nonempty
                    · linarith [hsum_pos E_in hi, hsum_nn E_betw]
                    · rw [Finset.not_nonempty_iff_eq_empty] at hi; have hi0 : E_in.card = 0 := by rw [hi]; simp
                      linarith [hsum_pos E_betw (Finset.card_pos.mp (by omega)), hsum_nn E_in]
                  rw [ho] at hD_eq ⊢; simp at hD_eq ⊢; linarith
              have hltz : 2 * D < (E_out.card : ℤ) := by exact_mod_cast hlt
              omega
            have hB2 : -2 * D ≤ (E_in.card : ℤ) + 2 * (E_betw.card : ℤ) - 1 := by
              have hlt : -2 * (D : ℚ) < (E_in.card : ℚ) + 2 * (E_betw.card : ℚ) := by
                by_cases hi : E_in.Nonempty
                · by_cases hb : E_betw.Nonempty
                  · linarith [hsum_lt_half E_in hi, hsum_lt_half E_betw hb, hsum_nn E_out]
                  · rw [Finset.not_nonempty_iff_eq_empty] at hb
                    rw [hb] at hD_eq ⊢; simp at hD_eq ⊢; linarith [hsum_lt_half E_in hi, hsum_nn E_out]
                · rw [Finset.not_nonempty_iff_eq_empty] at hi
                  by_cases hb : E_betw.Nonempty
                  · rw [hi] at hD_eq ⊢; simp at hD_eq ⊢; linarith [hsum_lt_half E_betw hb, hsum_nn E_out]
                  · rw [Finset.not_nonempty_iff_eq_empty] at hb; have hi0 : E_in.card = 0 := by rw [hi]; simp
                    have hb0 : E_betw.card = 0 := by rw [hb]; simp
                    have ho : E_out.Nonempty := Finset.card_pos.mp (by omega); have hpo := hsum_pos E_out ho
                    rw [hi, hb] at hD_eq ⊢
                    simp only [Finset.sum_empty, sub_zero, mul_zero, Finset.card_empty,
                      Nat.cast_zero, add_zero] at hD_eq ⊢
                    linarith
              have hltz : -2 * D < (E_in.card : ℤ) + 2 * (E_betw.card : ℤ) := by exact_mod_cast hlt
              omega
            by_cases hr0 : ch.card = 0
            · have hch_e : ch = ∅ := Finset.card_eq_zero.mp hr0; have hU_e : U = ∅ := by simp [U, hch_e]
              have hi0 : E_in.card = 0 := Finset.card_eq_zero.mpr (by ext e; simp [E_in, hU_e])
              have hth0 : E_thru.card = 0 := Finset.card_eq_zero.mpr (by ext e; simp [E_thru, hU_e])
              have hb0 : E_betw.card = 0 := Finset.card_eq_zero.mpr (by ext e; simp [E_betw, hU_e])
              have hsum0 : ∑ C ∈ ch, surp C = 0 := by rw [hch_e]; simp
              have hf1 : 1 ≤ f S := (hℒ_props S hSℒ).2.1
              exact ⟨by omega, fun _ h1 => by omega, fun hn => False.elim (hn hSℒ)⟩
            · by_cases hr1 : ch.card = 1
              · obtain ⟨C₁, hch_eq⟩ := Finset.card_eq_one.mp hr1; have hC₁_ch : C₁ ∈ ch := by rw [hch_eq]; simp
                have hb0 : E_betw.card = 0 := Finset.card_eq_zero.mpr <| by
                  ext e; simp only [E_betw, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.notMem_empty, iff_false, not_and]
                  intro huU hvU hall
                  rcases Finset.mem_biUnion.mp huU with ⟨Cu, hCu, huCu⟩
                  rcases Finset.mem_biUnion.mp hvU with ⟨Cv, hCv, hvCv⟩
                  rw [hch_eq, Finset.mem_singleton] at hCu hCv; exact hall C₁ hC₁_ch (hCu ▸ huCu) (hCv ▸ hvCv)
                have hsum_s : ∑ C ∈ ch, surp C = surp C₁ := by rw [hch_eq, Finset.sum_singleton]
                have hsum_c : ∑ C ∈ ch, cutCard G_rem C = cutCard G_rem C₁ := by rw [hch_eq, Finset.sum_singleton]
                have hsum_f : ∑ C ∈ ch, f C = f C₁ := by rw [hch_eq, Finset.sum_singleton]
                have hC₁_ge1 := (hIH_ch C₁ hC₁_ch).1; refine ⟨by omega, fun _ h1 => ?_, fun hn => False.elim (hn hSℒ)⟩
                have hC₁_cut := (hIH_ch C₁ hC₁_ch).2.1 (hhasT C₁ hC₁_ch) (by omega); omega
              · by_cases hr2 : ch.card = 2
                · obtain ⟨C₁, C₂, hne12, hch_eq⟩ := Finset.card_eq_two.mp hr2
                  have hC₁_ch : C₁ ∈ ch := by rw [hch_eq]; simp
                  have hC₂_ch : C₂ ∈ ch := by rw [hch_eq]; simp
                  have hsum_s : ∑ C ∈ ch, surp C = surp C₁ + surp C₂ := by rw [hch_eq, Finset.sum_pair hne12]
                  have hsum_c : ∑ C ∈ ch, cutCard G_rem C = cutCard G_rem C₁ + cutCard G_rem C₂ := by
                    rw [hch_eq, Finset.sum_pair hne12]
                  have hsum_f : ∑ C ∈ ch, f C = f C₁ + f C₂ := by rw [hch_eq, Finset.sum_pair hne12]
                  have h1_ge1 := (hIH_ch C₁ hC₁_ch).1; have h2_ge1 := (hIH_ch C₂ hC₂_ch).1
                  by_cases hown0 : own = 0
                  · have hno_surp1 : ∀ A B : Finset (Fin n),
                        A ∈ ch → B ∈ ch → A ≠ B → ch = {A, B} → surp A ≠ 1 := by
                      intro A B hAch hBch hAB hchAB hA1; have hA_cut := (hIH_ch A hAch).2.1 (hhasT A hAch) hA1
                      have ho0 : E_out = ∅ := Finset.card_eq_zero.mp (by omega)
                      have hi0 : E_in = ∅ := Finset.card_eq_zero.mp (by omega)
                      let E_outA := Finset.univ.filter fun e : Fin k =>
                        edgeCrossesSet G_rem A e = true ∧ edgeCrossesSet G_rem S e = true
                      have hdisj_AB := hch_pw hAch hBch hAB
                      have hU_AB : U = A ∪ B := by
                        ext x; simp only [U, Finset.mem_biUnion, id_eq, hchAB, Finset.mem_insert,
                          Finset.mem_singleton, Finset.mem_union]
                        exact ⟨fun ⟨C, hC, hx⟩ => hC.elim (fun h => Or.inl (h ▸ hx))
                          (fun h => Or.inr (h ▸ hx)),
                          fun h => h.elim (fun hx => ⟨A, Or.inl rfl, hx⟩) (fun hx => ⟨B, Or.inr rfl, hx⟩)⟩
                      have hS₀_none : ∀ e : Fin k, (G_rem.endpoints e).1 ∉ S₀ ∧
                          (G_rem.endpoints e).2 ∉ S₀ := fun e => by
                        have hnot : ∀ x ∈ S₀, (x = (G_rem.endpoints e).1 ∨ x = (G_rem.endpoints e).2) →
                            False := fun x hx hxy => by
                          have hpos : 1 ≤ cutCard G_rem {x} := Finset.card_pos.mpr
                            ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                              rw [edgeCrossesSet_singleton, edgeIncidentVert]
                              rcases hxy with rfl | rfl <;> simp⟩⟩
                          have hle : cutCard G_rem {x} ≤ own :=
                            Finset.single_le_sum (f := fun v => cutCard G_rem {v})
                              (fun _ _ => Nat.zero_le _) hx
                          omega
                        exact ⟨fun h => hnot _ h (Or.inl rfl), fun h => hnot _ h (Or.inr rfl)⟩
                      have hA_part : (Finset.univ.filter fun e : Fin k =>
                          edgeCrossesSet G_rem A e = true) = E_betw ∪ E_outA := by
                        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                          Finset.mem_union, E_betw, E_outA]
                        have hAS := (hch_sub A hAch).2.subset
                        have hnu0 := (hS₀_none e).1; have hnv0 := (hS₀_none e).2
                        let u := (G_rem.endpoints e).1; let v := (G_rem.endpoints e).2; constructor
                        · intro hcrA; simp only [edgeCrossesSet, decide_eq_true_eq] at hcrA
                          rcases hcrA with ⟨huA, hvA⟩ | ⟨huA, hvA⟩
                          · by_cases hvB : v ∈ B
                            · left; refine ⟨hU_AB ▸ Finset.mem_union_left B huA,
                                hU_AB ▸ Finset.mem_union_right A hvB, fun C hC ⟨h1, h2⟩ => ?_⟩
                              rw [hchAB, Finset.mem_insert, Finset.mem_singleton] at hC
                              exact hC.elim (fun h => hvA (h ▸ h2))
                                (fun h => Finset.disjoint_left.mp hdisj_AB huA (h ▸ h1))
                            · right; have hvS : v ∉ S := fun hvS => by
                                have hvU : v ∈ U := by by_contra h; exact hnv0 (Finset.mem_sdiff.mpr ⟨hvS, h⟩)
                                exact (Finset.mem_union.mp (hU_AB ▸ hvU)).elim hvA hvB
                              exact ⟨by simp only [edgeCrossesSet, decide_eq_true_eq]; exact Or.inl ⟨huA, hvA⟩,
                                by simp only [edgeCrossesSet, decide_eq_true_eq]; exact Or.inl ⟨hAS huA, hvS⟩⟩
                          · by_cases huB : u ∈ B
                            · left; refine ⟨hU_AB ▸ Finset.mem_union_right A huB,
                                hU_AB ▸ Finset.mem_union_left B hvA, fun C hC ⟨h1, h2⟩ => ?_⟩
                              rw [hchAB, Finset.mem_insert, Finset.mem_singleton] at hC
                              exact hC.elim (fun h => huA (h ▸ h1))
                                (fun h => Finset.disjoint_left.mp hdisj_AB hvA (h ▸ h2))
                            · right; have huS : u ∉ S := fun huS => by
                                have huU : u ∈ U := by by_contra h; exact hnu0 (Finset.mem_sdiff.mpr ⟨huS, h⟩)
                                exact (Finset.mem_union.mp (hU_AB ▸ huU)).elim huA huB
                              exact ⟨by simp only [edgeCrossesSet, decide_eq_true_eq]; exact Or.inr ⟨huA, hvA⟩,
                                by simp only [edgeCrossesSet, decide_eq_true_eq]; exact Or.inr ⟨huS, hAS hvA⟩⟩
                        · rintro (⟨huU, hvU, hall⟩ | ⟨hcrA, _⟩)
                          · rw [hU_AB, Finset.mem_union] at huU hvU
                            rcases huU with huA | huB <;> rcases hvU with hvA | hvB
                            · exact False.elim (hall A hAch ⟨huA, hvA⟩)
                            · have hnvA : v ∉ A := fun h => Finset.disjoint_left.mp hdisj_AB h hvB
                              simp only [edgeCrossesSet, decide_eq_true_eq]; exact Or.inl ⟨huA, hnvA⟩
                            · have hnuA : u ∉ A := fun h => Finset.disjoint_left.mp hdisj_AB h huB
                              simp only [edgeCrossesSet, decide_eq_true_eq]; exact Or.inr ⟨hnuA, hvA⟩
                            · exact False.elim (hall B hBch ⟨huB, hvB⟩)
                          · exact hcrA
                      have hdisj_bA : Disjoint E_betw E_outA := by
                        rw [Finset.disjoint_left]; intro e hb ho
                        rcases Finset.mem_filter.mp hb with ⟨_, huU, hvU, _⟩
                        have hcrS := (Finset.mem_filter.mp ho).2.2
                        simp only [edgeCrossesSet, decide_eq_true_eq] at hcrS
                        exact hcrS.elim (fun h => h.2 (hU_sub hvU)) (fun h => h.1 (hU_sub huU))
                      have hcard_bA : E_betw.card + E_outA.card = cutCard G_rem A := by
                        unfold cutCard; rw [hA_part, Finset.card_union_of_disjoint hdisj_bA]
                      have hsum_bA : (∑ e ∈ E_betw, y e) + (∑ e ∈ E_outA, y e) = (f A : ℚ) := by
                        rw [← Finset.sum_union hdisj_bA, ← hA_part]
                        have hcs : cutSum G_rem A y = ∑ e ∈ Finset.univ.filter
                            (fun e : Fin k => edgeCrossesSet G_rem A e = true), y e := by
                          unfold cutSum; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
                        rw [← hcs, (hℒ_props A (hhasT A hAch)).1]
                      have hb_ne : E_betw.Nonempty := Finset.card_pos.mp (by omega)
                      by_cases hoA_ne : E_outA.Nonempty
                      · have hDb : (-D : ℚ) = 2 * ∑ e ∈ E_betw, y e := by
                          rw [ho0, hi0] at hD_eq; simp at hD_eq; linarith
                        have hlt1 := hsum_lt_half E_betw hb_ne; have hlt2 := hsum_lt_half E_outA hoA_ne
                        have hA_q : (E_betw.card : ℚ) + (E_outA.card : ℚ) = 2 * (f A : ℚ) + 1 := by
                          have : (E_betw.card : ℤ) + (E_outA.card : ℤ) = 2 * f A + 1 := by omega
                          exact_mod_cast this
                        have hlow_z : (E_betw.card : ℤ) - 1 < -D := by
                          exact_mod_cast (by push_cast; linarith : ((E_betw.card : ℤ) - 1 : ℚ) < ((-D : ℤ) : ℚ))
                        have hhi_z : -D < (E_betw.card : ℤ) := by
                          exact_mod_cast (by push_cast; linarith : ((-D : ℤ) : ℚ) < (E_betw.card : ℚ))
                        omega
                      · rw [Finset.not_nonempty_iff_eq_empty] at hoA_ne
                        have hvec_AB : cutRowVec G_rem S + cutRowVec G_rem A = cutRowVec G_rem B := by
                          funext e; simp only [Pi.add_apply]; have hS1 := hS_row_pt e; have hch1 := hch_row_pt e
                          change cutRowVec G_rem S e = (if e ∈ E_out then 1 else 0) +
                            (if e ∈ E_thru then 1 else 0) at hS1
                          change (∑ C ∈ ch, cutRowVec G_rem C e) = (if e ∈ E_in then 1 else 0) +
                            (if e ∈ E_thru then 1 else 0) + 2 * (if e ∈ E_betw then 1 else 0) at hch1
                          rw [ho0] at hS1; rw [hi0] at hch1
                          simp only [Finset.notMem_empty, ↓reduceIte, zero_add] at hS1 hch1
                          rw [hchAB, Finset.sum_pair hAB] at hch1
                          have hA_b : cutRowVec G_rem A e = if e ∈ E_betw then 1 else 0 := by
                            unfold cutRowVec
                            have hmem : edgeCrossesSet G_rem A e = true ↔ e ∈ E_betw := by
                              have := congrArg (e ∈ ·) hA_part; simpa [hoA_ne] using this
                            by_cases hb : e ∈ E_betw
                            · simp [hb, hmem.mpr hb]
                            · simp [hb, Bool.eq_false_iff.mpr fun h => hb (hmem.mp h)]
                          linarith
                        have hAS_ne := (hch_sub A hAch).2.ne; have hBS_ne := (hch_sub B hBch).2.ne
                        let g : ℒ' → ℚ := fun X =>
                          if X.1 = S then 1 else if X.1 = A then 1 else if X.1 = B then -1 else 0
                        have hdep : ∑ X : ℒ', g X • cutRowVec G_rem X.1 = 0 := by
                          rw [Finset.univ_eq_attach]
                          have hconv : ∑ X ∈ ℒ'.attach, g X • cutRowVec G_rem X.1 =
                              ∑ X ∈ ℒ', (if X = S then (1 : ℚ) else if X = A then 1
                                else if X = B then -1 else 0) • cutRowVec G_rem X :=
                            Finset.sum_attach ℒ' (fun X => (if X = S then (1 : ℚ) else if X = A
                              then 1 else if X = B then -1 else 0) • cutRowVec G_rem X)
                          rw [hconv]
                          have hsub3 : ({S, A, B} : Finset (Finset (Fin n))) ⊆ ℒ' := fun X hX => by
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hX
                            rcases hX with h | h | h
                            · rw [h]; exact hSℒ'
                            · rw [h]; exact (hch_sub A hAch).1
                            · rw [h]; exact (hch_sub B hBch).1
                          rw [← Finset.sum_subset hsub3]
                          · rw [Finset.sum_insert (by simp [hAS_ne.symm, hBS_ne.symm]),
                              Finset.sum_insert (by simp [hAB]), Finset.sum_singleton]
                            simp only [↓reduceIte, hAS_ne, hBS_ne, hAB.symm, one_smul, neg_smul]
                            rw [← add_assoc, hvec_AB, add_neg_cancel]
                          · intro X _ hX3; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hX3
                            simp [hX3.1, hX3.2.1, hX3.2.2]
                        have hgS := (Fintype.linearIndependent_iff.mp hℒ'_li) g hdep ⟨S, hSℒ'⟩; simp [g] at hgS
                    have h1_ge2 : 2 ≤ surp C₁ := by have := hno_surp1 C₁ C₂ hC₁_ch hC₂_ch hne12 hch_eq; omega
                    have h2_ge2 : 2 ≤ surp C₂ := by
                      have := hno_surp1 C₂ C₁ hC₂_ch hC₁_ch hne12.symm (hch_eq.trans (Finset.pair_comm C₁ C₂)); omega
                    exact ⟨by omega, fun _ h1 => by omega, fun hn => False.elim (hn hSℒ)⟩
                  · refine ⟨by omega, fun _ h1 => ?_, fun hn => False.elim (hn hSℒ)⟩
                    have hcut1 := (hIH_ch C₁ hC₁_ch).2.1 (hhasT C₁ hC₁_ch) (by omega)
                    have hcut2 := (hIH_ch C₂ hC₂_ch).2.1 (hhasT C₂ hC₂_ch) (by omega); omega
                · have hsum_ge_r : (ch.card : ℤ) ≤ ∑ C ∈ ch, surp C := by
                    calc (ch.card : ℤ) = ∑ _ ∈ ch, (1 : ℤ) := by simp
                      _ ≤ ∑ C ∈ ch, surp C := Finset.sum_le_sum fun C hC => (hIH_ch C hC).1
                  refine ⟨by omega, fun _ h1 => ?_, fun hn => False.elim (hn hSℒ)⟩
                  have hall1 : ∀ C ∈ ch, surp C = 1 := fun C hC => by
                    by_contra hne
                    have hge2 : 2 ≤ surp C := by have := (hIH_ch C hC).1; omega
                    have hstrict : (ch.card : ℤ) < ∑ X ∈ ch, surp X := by
                      have hc : (ch.card : ℤ) = ∑ _ ∈ ch, (1 : ℤ) := by simp
                      rw [hc]; exact Finset.sum_lt_sum (fun X hX => (hIH_ch X hX).1) ⟨C, hC, by omega⟩
                    omega
                  have hsum_cut_eq : (∑ C ∈ ch, (cutCard G_rem C : ℤ)) = 2 * (∑ C ∈ ch, f C) + (ch.card : ℤ) := by
                    rw [Finset.sum_congr rfl fun C hC =>
                      (hIH_ch C hC).2.1 (hhasT C hC) (hall1 C hC),
                      Finset.sum_add_distrib, ← Finset.mul_sum]; simp
                  have hcast_c : (∑ C ∈ ch, (cutCard G_rem C : ℤ)) =
                      (E_in.card : ℤ) + (E_thru.card : ℤ) + 2 * (E_betw.card : ℤ) := by
                    exact_mod_cast hcutCh_eq
                  omega
        · have hST : S ∈ Tsets := (Finset.mem_union.mp hSℒ').resolve_left hSℒ
          rcases Finset.mem_image.mp hST with ⟨v, hvT, rfl⟩
          have hsub_eq : laminarSubtree ℒ' {v} = {{v}} := by
            ext X; simp only [laminarSubtree, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨hXℒ', hXv⟩ => let ⟨x, hx⟩ := hℒ'_ne X hXℒ';
              Finset.Subset.antisymm hXv (Finset.singleton_subset_iff.mpr
                ((Finset.mem_singleton.mp (hXv hx)) ▸ hx)),
              fun h => by subst h; exact ⟨hSℒ', Finset.Subset.rfl⟩⟩
          have hdeg5 : 5 ≤ cutCard G_rem {v} := hno v hvT
          have hsurp_v : surp {v} = (cutCard G_rem {v} : ℤ) - 2 := by dsimp [surp]; rw [hsub_eq]; simp
          exact ⟨by omega, fun h => False.elim (hSℒ h), fun _ => by omega⟩
  have hroots_ne : (laminarRoots ℒ').Nonempty := by
    obtain ⟨R, hR_mem, hR_max⟩ := Finset.exists_max_image ℒ' Finset.card (Finset.card_pos.mp (by omega))
    exact ⟨R, mem_laminarRoots.mpr ⟨hR_mem, fun Y hY hRY => (Finset.eq_of_subset_of_card_le hRY (hR_max Y hY)).symm⟩⟩
  have hroots_pw := laminarRoots_pairwiseDisjoint hℒ'_lam
  have hsum_pos : (1 : ℤ) ≤ ∑ R ∈ laminarRoots ℒ', surp R := by
    have hge_card : ((laminarRoots ℒ').card : ℤ) ≤ ∑ R ∈ laminarRoots ℒ', surp R := by
      calc ((laminarRoots ℒ').card : ℤ) = ∑ _ ∈ laminarRoots ℒ', (1 : ℤ) := by simp
        _ ≤ ∑ R ∈ laminarRoots ℒ', surp R := Finset.sum_le_sum fun R hR =>
            (hsurp_ind R.card R (mem_laminarRoots.mp hR).1 rfl).1
    have hcpos : 1 ≤ (laminarRoots ℒ').card := Finset.card_pos.mpr hroots_ne; omega
  have hsum_le0 : ∑ R ∈ laminarRoots ℒ', surp R ≤ 0 := by
    dsimp [surp]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsub_sum : ∑ R ∈ laminarRoots ℒ', ((laminarSubtree ℒ' R).card : ℤ) = (k : ℤ) := by
      rw [← hℒ'_card, ← laminarSubtree_roots_sum hℒ'_lam hℒ'_ne]; push_cast; rfl
    rw [hsub_sum]
    have hdeg_le : ∑ R ∈ laminarRoots ℒ', ∑ v ∈ R, (cutCard G_rem {v} : ℤ) ≤
        ∑ v : Fin n, (cutCard G_rem {v} : ℤ) := by
      have hbi : ∑ R ∈ laminarRoots ℒ', ∑ v ∈ R, (cutCard G_rem {v} : ℤ) =
          ∑ v ∈ (laminarRoots ℒ').biUnion id, (cutCard G_rem {v} : ℤ) :=
        (Finset.sum_biUnion hroots_pw).symm
      rw [hbi]; exact Finset.sum_le_univ_sum_of_nonneg fun v => Nat.cast_nonneg _
    have hhandshake : ∑ v : Fin n, (cutCard G_rem {v} : ℤ) = 2 * (k : ℤ) := by
      have hq := sum_singleton_cutSum_eq_two_mul G_rem (fun _ => (1 : ℚ))
      have hcs : ∀ v : Fin n, cutSum G_rem {v} (fun _ => (1 : ℚ)) = (cutCard G_rem {v} : ℚ) := fun v => by
        unfold cutSum cutCard
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hq2 : (∑ v : Fin n, (cutCard G_rem {v} : ℚ)) = 2 * (k : ℚ) := by
        calc (∑ v : Fin n, (cutCard G_rem {v} : ℚ))
            = ∑ v : Fin n, cutSum G_rem {v} (fun _ => (1 : ℚ)) := Finset.sum_congr rfl fun v _ => (hcs v).symm
          _ = 2 * ∑ _ : Fin k, (1 : ℚ) := hq
          _ = 2 * (k : ℚ) := by simp
      exact_mod_cast hq2
    linarith
  omega

/-- Helper: constructing an extreme point of the degree-bounded skew-supermodular cut-cover LP on
`G_rem` with cost `≤ dotVec c y₀` and full-rank active rows. -/
theorem lnss09_extreme_point_exists {n k : Nat} (G_rem : UndirEdgeSet n k)
    (f : Finset (Fin n) → ℤ) (W : Finset (Fin n)) (b : Fin n → ℚ) (c : Fin k → ℚ)
    {y₀ : Fin k → ℚ} (hfeas₀ : IsCutCoverLPFeasible G_rem f y₀) (hdeg₀ : ∀ v ∈ W, cutSum G_rem {v} y₀ ≤ b v) :
    ∃ y : Fin k → ℚ,
      IsCutCoverLPFeasible G_rem f y ∧
      (∀ v ∈ W, cutSum G_rem {v} y ≤ b v) ∧
      dotVec c y ≤ dotVec c y₀ ∧
      Submodule.span ℚ
        ({v | ∃ e : Fin k, (y e = 0 ∨ y e = 1) ∧ v = Pi.single e (1 : ℚ)} ∪
         {v | ∃ S : Finset (Fin n), IsTightCut G_rem f y S ∧ v = cutRowVec G_rem S} ∪
         {v | ∃ w ∈ W, cutSum G_rem {w} y = b w ∧ v = cutRowVec G_rem {w}}) = ⊤ := by
  classical
  let cutList := (Finset.univ : Finset (Finset (Fin n))).toList; let wList := W.toList
  let r := cutList.length + wList.length
  let A : Fin r → Fin k → ℚ := fun i =>
    if h1 : i.1 < cutList.length then cutRowVec G_rem (cutList.get ⟨i.1, h1⟩)
    else -cutRowVec G_rem {wList.get ⟨i.1 - cutList.length, by have := i.2; omega⟩}
  let rhs : Fin r → ℚ := fun i =>
    if h1 : i.1 < cutList.length then (f (cutList.get ⟨i.1, h1⟩) : ℚ)
    else -b (wList.get ⟨i.1 - cutList.length, by have := i.2; omega⟩)
  have hneg_dot : ∀ (u x : Fin k → ℚ), dotVec (-u) x = -dotVec u x := fun u x => by
    simpa using dotVec_smul_left (-1 : ℚ) u x
  have hfeas_box₀ : IsBoxPolyFeasible A rhs y₀ := by
    refine ⟨fun e => ⟨hfeas₀.nonneg e, hfeas₀.le_one e⟩, fun i => ?_⟩
    dsimp [A, rhs]; split_ifs with h1
    · unfold dotVec; rw [← cutSum_eq_dot]; exact hfeas₀.cut_ge _
    · let w := wList.get ⟨i.1 - cutList.length, by have := i.2; omega⟩
      have hw : w ∈ W := Finset.mem_toList.mp (List.get_mem _ _); change -b w ≤ dotVec (-cutRowVec G_rem {w}) y₀
      rw [hneg_dot]; unfold dotVec; rw [← cutSum_eq_dot]; linarith [hdeg₀ w hw]
  obtain ⟨y, hy_box, hy_cost, hy_top⟩ := exists_box_polytope_extreme_point A rhs c hfeas_box₀
  have hr_eq : r = cutList.length + wList.length := rfl
  have hfeas_y : IsCutCoverLPFeasible G_rem f y :=
    { nonneg := fun e => (hy_box.1 e).1
      le_one := fun e => (hy_box.1 e).2
      cut_ge := fun S => by
        obtain ⟨idx, hget⟩ := List.mem_iff_get.mp (show S ∈ cutList from Finset.mem_toList.mpr (Finset.mem_univ S))
        have hi := hy_box.2 ⟨idx.1, by have := idx.2; omega⟩
        dsimp [A, rhs] at hi; simp only [idx.2, ↓reduceDIte] at hi
        have hget' : cutList[idx.1]'idx.2 = S := by simpa [List.get_eq_getElem] using hget
        rw [hget'] at hi; unfold dotVec at hi; rwa [← cutSum_eq_dot] at hi }
  have hdeg_y : ∀ v ∈ W, cutSum G_rem {v} y ≤ b v := by
    intro v hv; obtain ⟨idx, hget⟩ := List.mem_iff_get.mp (show v ∈ wList from Finset.mem_toList.mpr hv)
    have hi := hy_box.2 ⟨cutList.length + idx.1, by have := idx.2; omega⟩
    have hn1 : ¬(cutList.length + idx.1 < cutList.length) := by omega
    dsimp [A, rhs] at hi; simp only [hn1, ↓reduceDIte] at hi
    have hget' : wList[cutList.length + idx.1 - cutList.length]'(by have := idx.2; omega) = v := by
      simp only [List.get_eq_getElem] at hget; convert hget using 2; omega
    rw [hget', hneg_dot] at hi; unfold dotVec at hi; rw [← cutSum_eq_dot] at hi; linarith
  have hspan_top : Submodule.span ℚ
      ({v | ∃ e : Fin k, (y e = 0 ∨ y e = 1) ∧ v = Pi.single e (1 : ℚ)} ∪
       {v | ∃ S : Finset (Fin n), IsTightCut G_rem f y S ∧ v = cutRowVec G_rem S} ∪
       {v | ∃ w ∈ W, cutSum G_rem {w} y = b w ∧ v = cutRowVec G_rem {w}}) = ⊤ := by
    rw [eq_top_iff, ← hy_top, Submodule.span_le]
    rintro v (⟨e, he, rfl⟩ | ⟨i, hti, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inl ⟨e, he, rfl⟩))
    · dsimp [A, rhs] at hti ⊢
      by_cases h1 : i.1 < cutList.length
      · simp only [h1, ↓reduceDIte] at hti ⊢; unfold dotVec at hti; rw [← cutSum_eq_dot] at hti
        exact Submodule.subset_span (Or.inl (Or.inr ⟨cutList.get ⟨i.1, h1⟩, hti, rfl⟩))
      · simp only [h1, ↓reduceDIte] at hti ⊢; let w := wList.get ⟨i.1 - cutList.length, by have := i.2; omega⟩
        have hw : w ∈ W := Finset.mem_toList.mp (List.get_mem _ _)
        change dotVec (-cutRowVec G_rem {w}) y = -b w at hti
        rw [hneg_dot] at hti; unfold dotVec at hti; rw [← cutSum_eq_dot] at hti
        exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr ⟨w, hw, by linarith, rfl⟩))
  exact ⟨y, hfeas_y, hdeg_y, hy_cost, hspan_top⟩

/-- **Lau–Naor–Salavatipour–Singh (`2009`) `(2, 2B + 3)` Degree-Bounded `SNDP` Theorem
(`lnss09_degree_bounded_sndp_two_twoB_plus_three`):**
Given a skew-supermodular cut requirement `f`, nonnegative edge costs `c`, degree bounds `B` on
`W ⊆ Fin n`, and any feasible fractional solution `x₀` to the degree-bounded `SNDP` LP, iterative
rounding (`x_e ≥ 1 / 2 → 1`) and degree relaxation (`deg_{E_rem}(v) ≤ 4` drop) returns an integral
edge cover `F : Finset (Fin m)` covering `f` with cost `≤ 2 · cᵀ x₀` and vertex degrees
`cutCardOn G F {v} ≤ 2 * B v + 3` for all `v ∈ W`. -/
theorem lnss09_degree_bounded_sndp_two_twoB_plus_three {n m : Nat} (G : UndirEdgeSet n m)
    {f : Finset (Fin n) → ℤ} (hf : IsSkewSupermodular f) {c : Fin m → ℚ} (hc : ∀ e : Fin m, 0 ≤ c e)
    (B : Fin n → Nat) (W : Finset (Fin n)) {x₀ : Fin m → ℚ} (hfeas₀ : IsCutCoverLPFeasible G f x₀)
    (hdeg₀ : ∀ v ∈ W, cutSum G {v} x₀ ≤ (B v : ℚ)) : ∃ F : Finset (Fin m),
      (∀ S : Finset (Fin n), f S ≤ (cutCardOn G F S : ℤ)) ∧
      (∑ e ∈ F, c e) ≤ 2 * ∑ e : Fin m, c e * x₀ e ∧
      ∀ v ∈ W, cutCardOn G F {v} ≤ 2 * B v + 3 := by
  classical
  have hloop : ∀ (fuel : Nat) (F E_rem : Finset (Fin m)) (W_act : Finset (Fin n))
      (b : Fin n → ℚ) (x : Fin m → ℚ),
      E_rem.card + W_act.card ≤ fuel →
      Disjoint F E_rem →
      (∀ e, e ∉ E_rem → x e = 0) →
      (∀ e : Fin m, 0 ≤ x e ∧ x e ≤ 1) →
      (∀ S : Finset (Fin n), (residualCutReq G f F S : ℚ) ≤ cutSum G S x) →
      (∀ v ∈ W_act, cutSum G {v} x ≤ b v) →
      (∀ v ∈ W_act, (cutCardOn G F {v} : ℚ) ≤ 2 * ((B v : ℚ) - b v)) →
      ∃ F_add : Finset (Fin m),
        F_add ⊆ E_rem ∧
        (∀ S : Finset (Fin n), f S ≤ (cutCardOn G (F ∪ F_add) S : ℤ)) ∧
        (∑ e ∈ F_add, c e) ≤ 2 * ∑ e : Fin m, c e * x e ∧
        ∀ v ∈ W_act, cutCardOn G (F ∪ F_add) {v} ≤ 2 * B v + 3 := by
    have hdone_empty : ∀ (F E_rem : Finset (Fin m)) (W_act : Finset (Fin n)) (b : Fin n → ℚ)
        (x : Fin m → ℚ), E_rem = ∅ → (∀ e, e ∉ E_rem → x e = 0) →
        (∀ S, (residualCutReq G f F S : ℚ) ≤ cutSum G S x) →
        (∀ v ∈ W_act, cutSum G {v} x ≤ b v) →
        (∀ v ∈ W_act, (cutCardOn G F {v} : ℚ) ≤ 2 * ((B v : ℚ) - b v)) →
        ∃ F_add : Finset (Fin m), F_add ⊆ E_rem ∧
          (∀ S, f S ≤ (cutCardOn G (F ∪ F_add) S : ℤ)) ∧
          (∑ e ∈ F_add, c e) ≤ 2 * ∑ e : Fin m, c e * x e ∧
          ∀ v ∈ W_act, cutCardOn G (F ∪ F_add) {v} ≤ 2 * B v + 3 := by
      intro F E_rem W_act b x hE0 hxOut hres hdeg hinv
      have hx0 : ∀ e, x e = 0 := fun e => hxOut e (hE0 ▸ Finset.notMem_empty e)
      refine ⟨∅, Finset.empty_subset _, fun S => ?_, by simp [hx0], fun v hv => ?_⟩
      · have h1 := hres S; unfold residualCutReq cutSum at h1; simp only [hx0, ite_self, Finset.sum_const_zero] at h1
        have hz : f S - (cutCardOn G F S : ℤ) ≤ 0 := by exact_mod_cast h1
        rw [Finset.union_empty]; omega
      · rw [Finset.union_empty]
        have hbv : 0 ≤ b v := by have h1 := hdeg v hv; unfold cutSum at h1; simp [hx0] at h1; exact h1
        have hnat : cutCardOn G F {v} ≤ 2 * B v := by
          exact_mod_cast (by linarith [hinv v hv] : (cutCardOn G F {v} : ℚ) ≤ 2 * (B v : ℚ))
        omega
    intro fuel
    induction fuel with
    | zero =>
        intro F E_rem W_act b x hfuel _ hxOut _ hres hdeg hinv
        exact hdone_empty F E_rem W_act b x (Finset.card_eq_zero.mp (by omega)) hxOut hres hdeg hinv
    | succ fuel ih =>
        intro F E_rem W_act b x hfuel hdisj hxOut hbox hres hdeg hinv
        by_cases hE_empty : E_rem = ∅
        · exact hdone_empty F E_rem W_act b x hE_empty hxOut hres hdeg hinv
        · let k := E_rem.card; have hk : 1 ≤ k := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE_empty)
          let emb : Fin k ↪ Fin m :=
            ⟨fun i => (E_rem.equivFin.symm i).1, fun i j h => E_rem.equivFin.symm.injective (Subtype.ext h)⟩
          have hemb_mem : ∀ i : Fin k, emb i ∈ E_rem := fun i => (E_rem.equivFin.symm i).2
          have hemb_notF : ∀ i : Fin k, emb i ∉ F := fun i => Finset.disjoint_right.mp hdisj (hemb_mem i)
          have hsum_E : ∀ (g : Fin m → ℚ), ∑ i : Fin k, g (emb i) = ∑ e ∈ E_rem, g e := fun g =>
            (Fintype.sum_equiv E_rem.equivFin.symm (fun i => g (emb i))
              (fun e : E_rem => g e.1) (fun _ => rfl)).trans
              (by rw [Finset.univ_eq_attach]; exact Finset.sum_attach E_rem g)
          let G_rem : UndirEdgeSet n k := restrictEdges G emb; let f_rem : Finset (Fin n) → ℤ := residualCutReq G f F
          have hf_rem : IsSkewSupermodular f_rem := residualCutReq_isSkewSupermodular G hf F
          let y₀ : Fin k → ℚ := fun i => x (emb i); let c_rem : Fin k → ℚ := fun i => c (emb i)
          have hcut_eq : ∀ (S : Finset (Fin n)) (z : Fin m → ℚ), (∀ e, e ∉ E_rem → z e = 0) →
              cutSum G S z = cutSum G_rem S (fun i => z (emb i)) := fun S z hzOut => by
            unfold cutSum; rw [← Finset.sum_subset (Finset.subset_univ E_rem), ← hsum_E]; rfl
            intro e _ heE; split_ifs; exact hzOut e heE; rfl
          obtain ⟨y, hy_feas, hy_deg, hy_cost, hy_top⟩ :=
            lnss09_extreme_point_exists G_rem f_rem W_act b c_rem
              ⟨fun i => (hbox (emb i)).1, fun i => (hbox (emb i)).2,
                fun S => by rw [← hcut_eq S x hxOut]; exact hres S⟩
              (fun v hv => by rw [← hcut_eq {v} x hxOut]; exact hdeg v hv)
          let xStar : Fin m → ℚ := fun e => if hE : e ∈ E_rem then y (E_rem.equivFin ⟨e, hE⟩) else 0
          have hxS_E : ∀ i : Fin k, xStar (emb i) = y i := fun i => by
            dsimp [xStar]; simp only [hemb_mem i, ↓reduceDIte]
            have : (⟨emb i, hemb_mem i⟩ : E_rem) = E_rem.equivFin.symm i := Subtype.ext rfl
            rw [this, Equiv.apply_symm_apply]
          have hxS_Out : ∀ e, e ∉ E_rem → xStar e = 0 := fun e hE => by simp [xStar, hE]
          have hxS_box : ∀ e : Fin m, 0 ≤ xStar e ∧ xStar e ≤ 1 := fun e => by
            dsimp [xStar]; split_ifs
            · exact ⟨hy_feas.nonneg _, hy_feas.le_one _⟩
            · exact ⟨le_rfl, zero_le_one⟩
          have hxS_cost : ∑ e : Fin m, c e * xStar e ≤ ∑ e : Fin m, c e * x e := by
            have hrew : ∀ z : Fin m → ℚ, (∀ e, e ∉ E_rem → z e = 0) →
                ∑ e : Fin m, c e * z e = dotVec c_rem (fun i => z (emb i)) := fun z hzOut => by
              unfold dotVec; rw [← Finset.sum_subset (Finset.subset_univ E_rem), ← hsum_E]
              intro e _ heE; rw [hzOut e heE, mul_zero]
            rw [hrew xStar hxS_Out, hrew x hxOut, show (fun i => xStar (emb i)) = y from funext hxS_E]; exact hy_cost
          have hxS_res : ∀ S, (f_rem S : ℚ) ≤ cutSum G S xStar := fun S => by
            rw [hcut_eq S xStar hxS_Out, show (fun i => xStar (emb i)) = y from funext hxS_E]; exact hy_feas.cut_ge S
          have hxS_deg : ∀ v ∈ W_act, cutSum G {v} xStar ≤ b v := fun v hv => by
            rw [hcut_eq {v} xStar hxS_Out, show (fun i => xStar (emb i)) = y from funext hxS_E]; exact hy_deg v hv
          by_cases hzero : ∃ i : Fin k, y i = 0
          · obtain ⟨i₀, hi₀⟩ := hzero; let e₀ := emb i₀; let E_rem' := E_rem.erase e₀
            have hfuel' : E_rem'.card + W_act.card ≤ fuel := by
              have hpos : 0 < E_rem.card := Finset.card_pos.mpr ⟨e₀, hemb_mem i₀⟩
              have hcard_er : E_rem'.card = E_rem.card - 1 := Finset.card_erase_of_mem (hemb_mem i₀); omega
            obtain ⟨F_add, hFsub, hFcov, hFcost, hFdeg⟩ :=
              ih F E_rem' W_act b xStar hfuel'
                (Finset.disjoint_of_subset_right (Finset.erase_subset e₀ E_rem) hdisj)
                (fun e hE => by
                  by_cases he : e = e₀
                  · subst he; rw [hxS_E i₀, hi₀]
                  · exact hxS_Out e fun h => hE (Finset.mem_erase.mpr ⟨he, h⟩))
                hxS_box hxS_res hxS_deg hinv
            exact ⟨F_add, hFsub.trans (Finset.erase_subset _ _), hFcov, hFcost.trans (by linarith), hFdeg⟩
          · by_cases hhalf : ∃ i : Fin k, (1 / 2 : ℚ) ≤ y i
            · obtain ⟨i₁, hi₁⟩ := hhalf; let e₁ := emb i₁; let F' := insert e₁ F; let E_rem' := E_rem.erase e₁
              let b' : Fin n → ℚ := fun v => b v - (if edgeCrossesSet G {v} e₁ = true then y i₁ else 0)
              let x' : Fin m → ℚ := fun e => if e = e₁ then 0 else xStar e
              have hfuel' : E_rem'.card + W_act.card ≤ fuel := by
                have hpos : 0 < E_rem.card := Finset.card_pos.mpr ⟨e₁, hemb_mem i₁⟩
                have hcard_er : E_rem'.card = E_rem.card - 1 := Finset.card_erase_of_mem (hemb_mem i₁); omega
              have hzero_e1 : ∀ w : Fin m → ℚ, ∑ e : Fin m, w e * x' e =
                  (∑ e : Fin m, w e * xStar e) - w e₁ * y i₁ := fun w => by
                dsimp [x']; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₁)]
                simp only [↓reduceIte, mul_zero, zero_add]
                have h2 : ∑ e ∈ Finset.univ.erase e₁, w e * (if e = e₁ then (0 : ℚ) else xStar e) =
                    ∑ e ∈ Finset.univ.erase e₁, w e * xStar e :=
                  Finset.sum_congr rfl fun e he => by simp [(Finset.mem_erase.mp he).1]
                rw [h2]
                have h3 := (Finset.add_sum_erase Finset.univ (fun e => w e * xStar e) (Finset.mem_univ e₁)).symm
                rw [hxS_E i₁] at h3; linarith
              have hcut_diff : ∀ S : Finset (Fin n),
                  cutSum G S x' = cutSum G S xStar -
                    (if edgeCrossesSet G S e₁ = true then y i₁ else 0) := fun S => by
                have h := hzero_e1 (fun e => if edgeCrossesSet G S e = true then 1 else 0)
                have hrew : ∀ z : Fin m → ℚ, cutSum G S z =
                    ∑ e : Fin m, (if edgeCrossesSet G S e = true then (1 : ℚ) else 0) * z e := fun z =>
                  Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
                rw [hrew x', hrew xStar, h]; split_ifs <;> ring
              have hcard_ins : ∀ S : Finset (Fin n),
                  cutCardOn G F' S = cutCardOn G F S +
                    (if edgeCrossesSet G S e₁ = true then 1 else 0) := fun S => by
                unfold cutCardOn; dsimp [F']; rw [Finset.filter_insert]
                split_ifs with hcr
                · rw [Finset.card_insert_of_notMem (fun h => hemb_notF i₁ (Finset.mem_filter.mp h).1)]
                · rfl
              obtain ⟨F_add, hFsub, hFcov, hFcost, hFdeg⟩ :=
                ih F' E_rem' W_act b' x' hfuel'
                  (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase e₁ E_rem,
                    Finset.disjoint_of_subset_right (Finset.erase_subset e₁ E_rem) hdisj⟩)
                  (fun e hE => by
                    dsimp [x']; split_ifs with he; · rfl
                    · exact hxS_Out e fun h => hE (Finset.mem_erase.mpr ⟨he, h⟩))
                  (fun e => by dsimp [x']; split_ifs; exact ⟨le_rfl, zero_le_one⟩; exact hxS_box e)
                  (fun S => by
                    unfold residualCutReq; rw [hcard_ins S, hcut_diff S]
                    have h1 := hxS_res S; unfold f_rem residualCutReq at h1
                    push_cast at h1 ⊢; split_ifs <;> linarith [hy_feas.le_one i₁])
                  (fun v hv => by rw [hcut_diff {v}]; dsimp [b']; linarith [hxS_deg v hv])
                  (fun v hv => by
                    rw [hcard_ins {v}]; dsimp [b']; have h1 := hinv v hv
                    push_cast; split_ifs <;> linarith)
              have he1_not_add : e₁ ∉ F_add := fun h => Finset.notMem_erase e₁ E_rem (hFsub h)
              have hunion_eq : F ∪ insert e₁ F_add = F' ∪ F_add := by
                ext e; simp [F', Finset.mem_union, Finset.mem_insert]
              have hcost_step : ∑ e ∈ insert e₁ F_add, c e ≤ 2 * ∑ e : Fin m, c e * xStar e := by
                rw [Finset.sum_insert he1_not_add]; have hcx_diff := hzero_e1 c
                have hce1 : c e₁ ≤ 2 * (c e₁ * y i₁) := by nlinarith [hc e₁]
                linarith
              exact ⟨insert e₁ F_add, Finset.insert_subset (hemb_mem i₁)
                (hFsub.trans (Finset.erase_subset _ _)),
                fun S => hunion_eq ▸ hFcov S, hcost_step.trans (by linarith),
                fun v hv => hunion_eq ▸ hFdeg v hv⟩
            · push Not at hzero hhalf
              have hy_pos : ∀ i : Fin k, 0 < y i := fun i => lt_of_le_of_ne (hy_feas.nonneg i) (Ne.symm (hzero i))
              have hy_lt1 : ∀ i : Fin k, y i < 1 := fun i => by linarith [hhalf i]
              obtain ⟨ℒ, hℒ_lam, hℒ_props, hℒ_li, hℒ_span⟩ :=
                exists_laminar_tight_subfamily_same_span hf_rem hy_feas hy_pos
              let W_tight : Finset (Fin n) := W_act.filter fun v => cutSum G_rem {v} y = b v
              have hspan_comb : Submodule.span ℚ
                  (Set.range (fun S : ℒ => cutRowVec G_rem S.1) ∪
                   (fun v => cutRowVec G_rem {v}) '' (W_tight : Set (Fin n))) = ⊤ := by
                rw [eq_top_iff, ← hy_top, Submodule.span_le]
                rintro v ((⟨e, h0 | h1, rfl⟩ | ⟨S, hSt, rfl⟩) | ⟨w, hw, htw, rfl⟩)
                · exact False.elim (hzero e h0)
                · exact False.elim (ne_of_lt (hy_lt1 e) h1)
                · have hmem : cutRowVec G_rem S ∈ Submodule.span ℚ
                      (Set.range (fun X : ℒ => cutRowVec G_rem X.1)) := by
                    have hrange : Set.range (fun X : ℒ => cutRowVec G_rem X.1) =
                        cutRowVec G_rem '' (ℒ : Set (Finset (Fin n))) := by ext u; simp
                    rw [hrange, hℒ_span]; exact Submodule.subset_span ⟨S, hSt, rfl⟩
                  exact Submodule.span_mono Set.subset_union_left hmem
                · exact Submodule.subset_span (Or.inr ⟨w, Finset.mem_filter.mpr ⟨hw, htw⟩, rfl⟩)
              obtain ⟨T, hT_sub, hT_li, hT_card⟩ :=
                exists_li_extension_full_span (fun S : ℒ => cutRowVec G_rem S.1) hℒ_li
                  W_tight (fun v => cutRowVec G_rem {v}) hspan_comb
              rw [Fintype.card_coe] at hT_card
              obtain ⟨v₀, hv₀T, hv₀_deg⟩ := lnss09_bfs_dichotomy hk hy_pos hhalf hℒ_lam
                (fun S hS => ⟨(hℒ_props S hS).1, (hℒ_props S hS).2.1, (hℒ_props S hS).2.2.1⟩)
                hT_li hT_card
              have hv₀W : v₀ ∈ W_act := (Finset.mem_filter.mp (hT_sub hv₀T)).1; let W_act' := W_act.erase v₀
              have hfuel' : E_rem.card + W_act'.card ≤ fuel := by
                have hpos : 0 < W_act.card := Finset.card_pos.mpr ⟨v₀, hv₀W⟩
                have hcard_er : W_act'.card = W_act.card - 1 := Finset.card_erase_of_mem hv₀W; omega
              obtain ⟨F_add, hFsub, hFcov, hFcost, hFdeg⟩ :=
                ih F E_rem W_act' b xStar hfuel' hdisj hxS_Out hxS_box hxS_res
                  (fun v hv => hxS_deg v (Finset.mem_of_mem_erase hv))
                  (fun v hv => hinv v (Finset.mem_of_mem_erase hv))
              have hE_eq : cutCardOn G E_rem {v₀} = cutCard G_rem {v₀} := cutCardOn_restrict_eq G E_rem {v₀}
              have hdeg_v₀ : cutCardOn G (F ∪ F_add) {v₀} ≤ 2 * B v₀ + 3 := by
                have hle_u := cutCardOn_le_union_add G (Finset.union_subset_union_right (s := F) hFsub) {v₀}
                by_cases hdeg0 : cutCard G_rem {v₀} = 0
                · have hbv_nn : 0 ≤ b v₀ := by
                    have hcs_nn : 0 ≤ cutSum G_rem {v₀} y := by
                      unfold cutSum; exact Finset.sum_nonneg fun i _ => by
                        split_ifs; exact le_of_lt (hy_pos i); exact le_rfl
                    linarith [hy_deg v₀ hv₀W]
                  have hF_nat : cutCardOn G F {v₀} ≤ 2 * B v₀ := by
                    exact_mod_cast (by linarith [hinv v₀ hv₀W] : (cutCardOn G F {v₀} : ℚ) ≤ 2 * (B v₀ : ℚ))
                  omega
                · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hdeg0)
                  have hbv_pos : 0 < b v₀ := by
                    have hcs_pos : 0 < cutSum G_rem {v₀} y := by
                      unfold cutSum
                      exact Finset.sum_pos' (fun i _ => by
                        split_ifs; exact le_of_lt (hy_pos i); exact le_rfl)
                        ⟨i₀, Finset.mem_univ i₀, by
                          simp only [(Finset.mem_filter.mp hi₀).2, ↓reduceIte]; exact hy_pos i₀⟩
                    linarith [hy_deg v₀ hv₀W]
                  have hF_nat : cutCardOn G F {v₀} < 2 * B v₀ := by
                    exact_mod_cast (by linarith [hinv v₀ hv₀W] : (cutCardOn G F {v₀} : ℚ) < 2 * (B v₀ : ℚ))
                  omega
              refine ⟨F_add, hFsub, hFcov, hFcost.trans (by linarith), fun v hv => ?_⟩
              by_cases hv0 : v = v₀
              · subst hv0; exact hdeg_v₀
              · exact hFdeg v (Finset.mem_erase.mpr ⟨hv0, hv⟩)
  obtain ⟨F_add, _, hcov, hcost, hdeg⟩ :=
    hloop (m + W.card) ∅ Finset.univ W (fun v => (B v : ℚ)) x₀
      (by rw [Finset.card_univ, Fintype.card_fin])
      (Finset.disjoint_empty_left _)
      (fun e h => False.elim (h (Finset.mem_univ e)))
      (fun e => ⟨hfeas₀.nonneg e, hfeas₀.le_one e⟩)
      (fun S => by
        simp only [residualCutReq, cutCardOn, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, sub_zero]
        exact hfeas₀.cut_ge S)
      hdeg₀
      (fun v _ => by simp [cutCardOn])
  rw [Finset.empty_union] at hcov hdeg; exact ⟨F_add, hcov, hcost, hdeg⟩

/-! ## Section 3: Concrete `Net+Outer` Integrality-Gap Witness (`75` Trees, `OPT_LP = 5`, `OPT = 10`) -/

/-- `6`-vertex, `9`-edge triangular prism `K_3 □ K_2` (`Net+Outer`): inner triangle `0..2`
(cost `0`), spokes `3..5` (cost `0`), outer triangle `6..8` (cost `10`). -/
def netOuterGraph : UndirEdgeSet 6 9 where
  endpoints := ![⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨1, 4⟩, ⟨2, 5⟩, ⟨3, 4⟩, ⟨4, 5⟩, ⟨5, 3⟩]
  no_loops := by decide

/-- Rational edge costs on `netOuterGraph`: `0` on inner triangle and spokes, `10` on outer edges. -/
def netOuterCost (e : Fin 9) : ℚ := if e.1 < 6 then 0 else 10

/-- Optimal fractional extreme point `x* = (1/2, 1/2, 1/2, 1, 1, 1, 1/2, 0, 0)` for `B = 2`. -/
def netOuterFracVec : Fin 9 → ℚ := ![1 / 2, 1 / 2, 1 / 2, 1, 1, 1, 1 / 2, 0, 0]

/-- Doubled integer vector `2 · netOuterFracVec = (1, 1, 1, 2, 2, 2, 1, 0, 0)` for fast `decide`. -/
def netOuterDoubleVec : Fin 9 → Nat := ![1, 1, 1, 2, 2, 2, 1, 0, 0]

/-- `9`-bit edge-subset bitmask decoding `Nat → Finset (Fin 9)`. -/
def netOuterMaskToSet (m : Nat) : Finset (Fin 9) :=
  Finset.univ.filter fun e : Fin 9 => m.testBit e.1 = true

/-- `9`-bit edge-subset bitmask encoding `Finset (Fin 9) → Nat`. -/
def netOuterSetToMask (F : Finset (Fin 9)) : Nat :=
  ∑ e ∈ F, 2 ^ e.1

/-- Single-edge bitmask reachability update for edge `e` connecting `u` and `w`. -/
def netOuterEdgeStep (em rm : Nat) (e u w : Nat) (acc : Nat) : Nat :=
  if em.testBit e then
    let a1 := if rm.testBit u then acc ||| (1 <<< w) else acc
    if rm.testBit w then a1 ||| (1 <<< u) else a1
  else acc

/-- Unrolled `1`-step bitmask reachability expansion across all `9` edges of `netOuterGraph`. -/
def netOuterStepMask (em rm : Nat) : Nat :=
  let a0 := netOuterEdgeStep em rm 0 0 1 rm; let a1 := netOuterEdgeStep em rm 1 1 2 a0
  let a2 := netOuterEdgeStep em rm 2 2 0 a1; let a3 := netOuterEdgeStep em rm 3 0 3 a2
  let a4 := netOuterEdgeStep em rm 4 1 4 a3; let a5 := netOuterEdgeStep em rm 5 2 5 a4
  let a6 := netOuterEdgeStep em rm 6 3 4 a5; let a7 := netOuterEdgeStep em rm 7 4 5 a6
  netOuterEdgeStep em rm 8 5 3 a7

/-- Iterated `t`-step bitmask reachability from vertex `0` (initial bitmask `1`). -/
def netOuterReachMask (em : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => netOuterStepMask em (netOuterReachMask em t)

/-- Unrolled edge count of a `9`-bit edge bitmask `m`. -/
def netOuterMaskCard (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0) +
  (if m.testBit 8 then 1 else 0)

/-- Unrolled vertex degree of `v : Fin 6` in a `9`-bit edge bitmask `m`. -/
def netOuterMaskDeg (m : Nat) (v : Fin 6) : Nat :=
  match v.1 with
  | 0 => (if m.testBit 0 then 1 else 0) + (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0)
  | 1 => (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) + (if m.testBit 4 then 1 else 0)
  | 2 => (if m.testBit 1 then 1 else 0) + (if m.testBit 2 then 1 else 0) + (if m.testBit 5 then 1 else 0)
  | 3 => (if m.testBit 3 then 1 else 0) + (if m.testBit 6 then 1 else 0) + (if m.testBit 8 then 1 else 0)
  | 4 => (if m.testBit 4 then 1 else 0) + (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0)
  | _ => (if m.testBit 5 then 1 else 0) + (if m.testBit 7 then 1 else 0) + (if m.testBit 8 then 1 else 0)

/-- Outer-edge cost (`10` per edge `e ∈ {6, 7, 8}`) of a `9`-bit edge bitmask `m`. -/
def netOuterMaskCost (m : Nat) : Nat :=
  ((if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0) + (if m.testBit 8 then 1 else 0)) * 10

/-- Fast decidable spanning-tree predicate on a `9`-bit edge bitmask: `5` edges and `5`-step
reachability `= 63`. -/
def netOuterTreeMask (m : Nat) : Bool :=
  decide (netOuterMaskCard m = 5) && decide (netOuterReachMask m 5 = 63)

/-- Bitmask round-trip `netOuterMaskToSet (netOuterSetToMask F) = F` and `< 512` bound. -/
theorem netOuter_mask_roundtrip (F : Finset (Fin 9)) : netOuterSetToMask F < 512 ∧
    (∀ e : Fin 9, (netOuterSetToMask F).testBit e.1 = true ↔ e ∈ F) ∧
    netOuterMaskToSet (netOuterSetToMask F) = F := by
  have hlt : netOuterSetToMask F < 512 := by
    have hle : ∑ e ∈ F, 2 ^ e.1 ≤ ∑ e : Fin 9, 2 ^ e.1 := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have htot : ∑ e : Fin 9, 2 ^ e.1 = 511 := by decide
    unfold netOuterSetToMask; omega
  have hbit : ∀ e : Fin 9, (netOuterSetToMask F).testBit e.1 = true ↔ e ∈ F := by
    intro e; unfold netOuterSetToMask
    have hsplit : ∑ x ∈ F, 2 ^ x.1 =
        (∑ x ∈ F.filter (·.1 < e.1), 2 ^ x.1) + (if e ∈ F then 2 ^ e.1 else 0) +
        2 ^ (e.1 + 1) * (∑ x ∈ F.filter (e.1 < ·.1), 2 ^ (x.1 - (e.1 + 1))) := by
      have hpart : F = (F.filter (·.1 < e.1)) ∪ ((F.filter (· = e)) ∪ (F.filter (e.1 < ·.1))) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hx => by
          rcases lt_trichotomy x.1 e.1 with h | h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr (Or.inl ⟨hx, Fin.ext h⟩)
          · exact Or.inr (Or.inr ⟨hx, h⟩),
          fun h => h.elim (fun a => a.1) (fun b => b.elim (fun c => c.1) (fun d => d.1))⟩
      have hd1 : Disjoint (F.filter (·.1 < e.1)) ((F.filter (· = e)) ∪ (F.filter (e.1 < ·.1))) := by
        rw [Finset.disjoint_left]; intro x h1 h2; have hlt := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h | h
        · have := congrArg Fin.val (Finset.mem_filter.mp h).2; omega
        · have := (Finset.mem_filter.mp h).2; omega
      have hd2 : Disjoint (F.filter (· = e)) (F.filter (e.1 < ·.1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; have := congrArg Fin.val (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]; congr 1
      · congr 1
        by_cases he : e ∈ F
        · have : F.filter (· = e) = {e} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ he, h⟩⟩
          rw [this, Finset.sum_singleton]; simp [he]
        · have : F.filter (· = e) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hx hxe; exact he (hxe ▸ hx)
          rw [this, Finset.sum_empty]; simp [he]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
        have hgt := (Finset.mem_filter.mp hx).2; rw [← Nat.pow_add]; congr 1; omega
    have hlow_lt : ∑ x ∈ F.filter (·.1 < e.1), 2 ^ x.1 < 2 ^ e.1 := by
      calc ∑ x ∈ F.filter (·.1 < e.1), 2 ^ x.1
          ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin 9 => x.1 < e.1), 2 ^ x.1 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ < 2 ^ e.1 := by fin_cases e <;> decide
    rw [hsplit, Nat.testBit_eq_decide_div_mod_eq]; have hpow_pos : 0 < 2 ^ e.1 := Nat.two_pow_pos e.1
    have hdiv : ((∑ x ∈ F.filter (·.1 < e.1), 2 ^ x.1) + (if e ∈ F then 2 ^ e.1 else 0) +
        2 ^ (e.1 + 1) * (∑ x ∈ F.filter (e.1 < ·.1), 2 ^ (x.1 - (e.1 + 1)))) / 2 ^ e.1 =
        (if e ∈ F then 1 else 0) + 2 * (∑ x ∈ F.filter (e.1 < ·.1), 2 ^ (x.1 - (e.1 + 1))) := by
      have hmul : 2 ^ (e.1 + 1) * (∑ x ∈ F.filter (e.1 < ·.1), 2 ^ (x.1 - (e.1 + 1))) =
          (2 * (∑ x ∈ F.filter (e.1 < ·.1), 2 ^ (x.1 - (e.1 + 1)))) * 2 ^ e.1 := by
        rw [Nat.pow_succ]; ring
      rw [hmul, Nat.add_mul_div_right _ _ hpow_pos]
      by_cases he : e ∈ F
      · simp only [he, ↓reduceIte]; rw [Nat.add_div_right _ hpow_pos, Nat.div_eq_of_lt hlow_lt]
      · simp only [he, ↓reduceIte, add_zero, Nat.div_eq_of_lt hlow_lt]
    rw [hdiv]; by_cases he : e ∈ F <;> simp [he, Nat.add_mul_mod_self_left]
  refine ⟨hlt, hbit, ?_⟩
  ext e; simp only [netOuterMaskToSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hbit e

/-- Exact characterization: `(graphOfEdgeSubset netOuterGraph (netOuterMaskToSet m)).IsTree`
holds iff `netOuterTreeMask m = true`. -/
theorem netOuter_isTree_iff_mask (m : Nat) : (graphOfEdgeSubset netOuterGraph (netOuterMaskToSet m)).IsTree ↔
      netOuterTreeMask m = true := by
  classical
  let F := netOuterMaskToSet m; let H := graphOfEdgeSubset netOuterGraph F
  have hbit_mem : ∀ e : Fin 9, m.testBit e.1 = true ↔ e ∈ F := fun e => by simp [F, netOuterMaskToSet]
  have hcard_m : netOuterMaskCard m = F.card := by
    have hsum : (F.card : Nat) = ∑ e : Fin 9, if m.testBit e.1 then 1 else 0 := by
      unfold F netOuterMaskToSet; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; simp
    rw [hsum]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, netOuterMaskCard,
      Fin.val_zero, Fin.val_succ]; ring
  have hbit_or : ∀ (a k : Nat) (v : Fin 6), (a ||| (1 <<< k)).testBit v.1 = true ↔
      a.testBit v.1 = true ∨ k = v.1 := fun a k v => by
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
    by_cases hkv : k = v.1
    · subst hkv; simp
    · have hfls : (v.1 ≥ k && (1 : Nat).testBit (v.1 - k)) = false := by
        by_cases hge : v.1 ≥ k
        · have hpos : 0 < v.1 - k := by omega
          have h2 : 2 ≤ 2 ^ (v.1 - k) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (v.1 - k) := Nat.pow_le_pow_right (by norm_num) hpos
          have htb : (1 : Nat).testBit (v.1 - k) = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; simp
          simp [hge, htb]
        · simp [hge]
      simp [hkv, hfls]
  have hedge_step_bit : ∀ (rm e u w acc : Nat) (v : Fin 6),
      (netOuterEdgeStep m rm e u w acc).testBit v.1 = true ↔
        acc.testBit v.1 = true ∨ (m.testBit e = true ∧
          ((rm.testBit u = true ∧ w = v.1) ∨ (rm.testBit w = true ∧ u = v.1))) := by
    intro rm e u w acc v; unfold netOuterEdgeStep
    by_cases hm : m.testBit e = true
    · simp only [hm, ↓reduceIte, true_and]
      by_cases hu : rm.testBit u = true <;> by_cases hw : rm.testBit w = true
      · simp only [hu, hw, ↓reduceIte, hbit_or, true_and]; tauto
      · simp only [hu, hw, Bool.false_eq_true, ↓reduceIte, hbit_or, true_and, false_and, or_false]
      · simp only [hu, hw, Bool.false_eq_true, ↓reduceIte, hbit_or, true_and, false_and, false_or]
      · simp only [hu, hw, Bool.false_eq_true, ↓reduceIte, false_and, or_self, or_false]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, false_and, or_false]
  have hreach_eq : ∀ t : Nat, ∀ v : Fin 6,
      (netOuterReachMask m t).testBit v.1 = true ↔
        v ∈ reachSteps (fun x y => decide (H.Adj x y)) 0 t := by
    intro t; induction t with
    | zero => intro v; simp only [netOuterReachMask, reachSteps, Finset.mem_singleton]; fin_cases v <;> decide
    | succ t ih =>
        intro v; let rm := netOuterReachMask m t
        change (netOuterStepMask m rm).testBit v.1 = true ↔ _; unfold netOuterStepMask; simp only [hedge_step_bit]
        simp only [reachSteps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.Nonempty, decide_eq_true_eq, ← ih]
        simp only [H, graphOfEdgeSubset]; constructor
        · intro h
          have hcase : ∀ (e : Fin 9), m.testBit e.1 = true →
              (rm.testBit (netOuterGraph.endpoints e).1.1 = true ∧ (netOuterGraph.endpoints e).2.1 = v.1) ∨
              (rm.testBit (netOuterGraph.endpoints e).2.1 = true ∧ (netOuterGraph.endpoints e).1.1 = v.1) →
              ∃ x : Fin 6, rm.testBit x.1 = true ∧
                ∃ e' ∈ F, ((netOuterGraph.endpoints e').1 = x ∧ (netOuterGraph.endpoints e').2 = v) ∨
                  ((netOuterGraph.endpoints e').1 = v ∧ (netOuterGraph.endpoints e').2 = x) := by
            rintro e hm (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨(netOuterGraph.endpoints e).1, h1, e, (hbit_mem e).mp hm, Or.inl ⟨rfl, Fin.ext h2⟩⟩
            · exact ⟨(netOuterGraph.endpoints e).2, h1, e, (hbit_mem e).mp hm, Or.inr ⟨Fin.ext h2, rfl⟩⟩
          rcases h with ((((((((h0 | ⟨hm, hc⟩) | ⟨hm, hc⟩) | ⟨hm, hc⟩) | ⟨hm, hc⟩) | ⟨hm, hc⟩) |
            ⟨hm, hc⟩) | ⟨hm, hc⟩) | ⟨hm, hc⟩) | ⟨hm, hc⟩
          · exact Or.inl h0
          · exact Or.inr (hcase 0 hm hc)
          · exact Or.inr (hcase 1 hm hc)
          · exact Or.inr (hcase 2 hm hc)
          · exact Or.inr (hcase 3 hm hc)
          · exact Or.inr (hcase 4 hm hc)
          · exact Or.inr (hcase 5 hm hc)
          · exact Or.inr (hcase 6 hm hc)
          · exact Or.inr (hcase 7 hm hc)
          · exact Or.inr (hcase 8 hm hc)
        · rintro (h0 | ⟨x, hx, e, heF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))))))
          · have hm := (hbit_mem e).mpr heF
            fin_cases e <;> dsimp [rm, netOuterGraph] at hx hm ⊢ <;>
              simp only [hx, hm, true_and, and_true, or_true, true_or]
          · have hm := (hbit_mem e).mpr heF
            fin_cases e <;> dsimp [rm, netOuterGraph] at hx hm ⊢ <;>
              simp only [hx, hm, true_and, and_true, or_true, true_or]
  have hreach5_eq_6 : reachSteps (fun x y => decide (H.Adj x y)) 0 5 =
      reachSteps (fun x y => decide (H.Adj x y)) 0 6 := by
    ext v; constructor
    · intro hv; exact Finset.mem_union_left _ hv
    · intro hv; obtain ⟨w, hw⟩ := ((mem_reachSteps_iff_reachable H 0 v).mp hv).exists_isPath
      have hlen : w.length ≤ 5 := by
        have hnd := hw.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hnd; omega
      have hwalk_reach : ∀ {a b : Fin 6} (p : H.Walk a b) (t : Nat),
          a ∈ reachSteps (fun x y => decide (H.Adj x y)) 0 t →
          b ∈ reachSteps (fun x y => decide (H.Adj x y)) 0 (t + p.length) := by
        intro a b p; induction p with
        | nil => intro t ht; simpa using ht
        | @cons u x z hux rest ihw =>
            intro t ht
            have hx : x ∈ reachSteps (fun x y => decide (H.Adj x y)) 0 (t + 1) := by
              simp only [reachSteps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.Nonempty, decide_eq_true_eq]
              exact Or.inr ⟨u, ht, hux⟩
            have hres := ihw (t + 1) hx; have hadd : t + 1 + rest.length = t + (rest.length + 1) := by omega
            rwa [SimpleGraph.Walk.length_cons, ← hadd]
      have hmono : ∀ {a b : Nat}, a ≤ b →
          reachSteps (fun x y => decide (H.Adj x y)) 0 a ⊆
          reachSteps (fun x y => decide (H.Adj x y)) 0 b := fun hab => by
        induction hab with
        | refl => exact Finset.Subset.rfl
        | step _ ihs => exact ihs.trans Finset.subset_union_left
      exact hmono hlen (by simpa using hwalk_reach w 0 (by simp [reachSteps]))
  have hrm_lt64 : netOuterReachMask m 5 < 64 := by
    have hstep_lt : ∀ em rm, rm < 64 → netOuterStepMask em rm < 64 := by
      have hor : ∀ a k, a < 64 → k < 6 → (a ||| (1 <<< k)) < 64 := fun a k ha hk =>
        (by decide : ∀ (a : Fin 64) (k : Fin 6), (a.1 ||| (1 <<< k.1)) < 64) ⟨a, ha⟩ ⟨k, hk⟩
      have h5 : (5 : Nat) < 6 := by omega
      have hed : ∀ em rm e u w acc, u < 6 → w < 6 → acc < 64 →
          netOuterEdgeStep em rm e u w acc < 64 := fun em rm e u w acc hu hw hacc => by
        unfold netOuterEdgeStep
        split_ifs <;> first
          | exact hor _ _ (hor _ _ hacc (by omega)) (by omega)
          | exact hor _ _ hacc (by omega) | exact hacc
      intro em rm hrm; unfold netOuterStepMask
      have h1 := hed em rm 4 1 4 _ (by omega) (by omega) (hed em rm 3 0 3 _ (by omega) (by omega)
        (hed em rm 2 2 0 _ (by omega) (by omega) (hed em rm 1 1 2 _ (by omega) (by omega)
          (hed em rm 0 0 1 rm (by omega) (by omega) hrm))))
      exact hed em rm 8 5 3 _ h5 (by omega) (hed em rm 7 4 5 _ (by omega) h5
        (hed em rm 6 3 4 _ (by omega) (by omega) (hed em rm 5 2 5 _ (by omega) h5 h1)))
    exact hstep_lt m _ (hstep_lt m _ (hstep_lt m _ (hstep_lt m _ (hstep_lt m _ (by simp [netOuterReachMask])))))
  have hconn_iff : H.Connected ↔ netOuterReachMask m 5 = 63 := by
    have h63 : netOuterReachMask m 5 = 63 ↔
        ∀ v : Fin 6, (netOuterReachMask m 5).testBit v.1 = true :=
      (by decide : ∀ n : Fin 64, n.1 = 63 ↔ ∀ v : Fin 6, n.1.testBit v.1 = true)
        ⟨netOuterReachMask m 5, hrm_lt64⟩
    rw [h63]; constructor
    · intro hc v; rw [hreach_eq 5 v, hreach5_eq_6]
      exact (mem_reachSteps_iff_reachable H 0 v).mpr (hc.preconnected 0 v)
    · intro hall; refine ⟨fun u v => ?_⟩
      exact ((mem_reachSteps_iff_reachable H 0 u).mp (hreach5_eq_6 ▸ (hreach_eq 5 u).mp (hall u))).symm.trans
        ((mem_reachSteps_iff_reachable H 0 v).mp (hreach5_eq_6 ▸ (hreach_eq 5 v).mp (hall v)))
  have hcard_eq : Nat.card H.edgeSet = F.card := by
    have hinj : Function.Injective (fun e : Fin 9 =>
        s((netOuterGraph.endpoints e).1, (netOuterGraph.endpoints e).2)) := by decide
    have himg : H.edgeFinset = F.image (fun e =>
        s((netOuterGraph.endpoints e).1, (netOuterGraph.endpoints e).2)) := by
      ext sym; induction sym using Sym2.ind with
      | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
          simp only [H, graphOfEdgeSubset, Sym2.eq_iff]
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, himg, Finset.card_image_of_injective _ hinj]
  rw [SimpleGraph.isTree_iff_connected_and_card, hcard_eq, hconn_iff, Nat.card_eq_fintype_card, Fintype.card_fin]
  unfold netOuterTreeMask; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hcard_m]
  exact ⟨fun ⟨hc, hk⟩ => ⟨by omega, hc⟩, fun ⟨hk, hc⟩ => ⟨hc, by omega⟩⟩

/-- **`Net+Outer` Machine Witness Theorem (`netOuter_witness_theorem`):**
On the `6`-vertex, `9`-edge prism `netOuterGraph`:
1. Exactly **`75`** edge masks in `Fin 16 × Fin 32` (`512` subsets) are spanning trees, and
   exactly **`30`** of them satisfy maximum degree `≤ 2`.
2. Every `B = 2` spanning tree has cost `≥ 10`, achieved by `{0, 1, 3, 5, 7}` (`OPT(B = 2) = 10`).
3. Relaxing by `+1` to `B = 3` admits spanning tree `{0, 1, 3, 4, 5}` of cost `0` (`OPT(B = 3) = 0`).
4. `netOuterFracVec` is feasible for the `B = 2` subtour + degree LP with cost `5`, and every
   `B = 2` LP-feasible `x` has cost `≥ 5` (`OPT_LP(B = 2) = 5`, exact `2×` gap `10 / 5`). -/
theorem netOuter_witness_theorem :
    ((∑ a : Fin 16, ∑ b : Fin 32, if netOuterTreeMask (a.1 * 32 + b.1) then 1 else 0) = 75) ∧
    ((∑ a : Fin 16, ∑ b : Fin 32,
        if netOuterTreeMask (a.1 * 32 + b.1) &&
          decide (∀ v : Fin 6, netOuterMaskDeg (a.1 * 32 + b.1) v ≤ 2) then 1 else 0) = 30) ∧
    (∀ F : Finset (Fin 9), (graphOfEdgeSubset netOuterGraph F).IsTree →
      (∀ v : Fin 6, cutCardOn netOuterGraph F {v} ≤ 2) → 10 ≤ ∑ e ∈ F, netOuterCost e) ∧
    (∃ T₂ : Finset (Fin 9), (graphOfEdgeSubset netOuterGraph T₂).IsTree ∧
      (∀ v : Fin 6, cutCardOn netOuterGraph T₂ {v} ≤ 2) ∧ ∑ e ∈ T₂, netOuterCost e = 10) ∧
    (∃ T₃ : Finset (Fin 9), (graphOfEdgeSubset netOuterGraph T₃).IsTree ∧
      (∀ v : Fin 6, cutCardOn netOuterGraph T₃ {v} ≤ 3) ∧ ∑ e ∈ T₃, netOuterCost e = 0) ∧
    ((∀ e : Fin 9, 0 ≤ netOuterFracVec e ∧ netOuterFracVec e ≤ 1) ∧
      (∑ e : Fin 9, netOuterFracVec e = 5) ∧
      (∀ S : Finset (Fin 6), S.Nonempty → internalSum netOuterGraph S netOuterFracVec ≤ (S.card : ℚ) - 1) ∧
      (∀ v : Fin 6, cutSum netOuterGraph {v} netOuterFracVec ≤ 2) ∧
      (∑ e : Fin 9, netOuterCost e * netOuterFracVec e = 5)) ∧
    (∀ x : Fin 9 → ℚ, (∀ e : Fin 9, 0 ≤ x e ∧ x e ≤ 1) → (∑ e : Fin 9, x e = 5) →
      (∀ v : Fin 6, cutSum netOuterGraph {v} x ≤ 2) → 5 ≤ ∑ e : Fin 9, netOuterCost e * x e) := by
  have h75 : (∑ a : Fin 16, ∑ b : Fin 32, if netOuterTreeMask (a.1 * 32 + b.1) then 1 else 0) = 75 := by decide
  have h30 : (∑ a : Fin 16, ∑ b : Fin 32, if netOuterTreeMask (a.1 * 32 + b.1) &&
      decide (∀ v : Fin 6, netOuterMaskDeg (a.1 * 32 + b.1) v ≤ 2) then 1 else 0) = 30 := by decide
  have hmin10_ab : ∀ (a : Fin 16) (b : Fin 32), netOuterTreeMask (a.1 * 32 + b.1) = true →
      (∀ v : Fin 6, netOuterMaskDeg (a.1 * 32 + b.1) v ≤ 2) → 10 ≤ netOuterMaskCost (a.1 * 32 + b.1) := by decide
  have hmin10 : ∀ F : Finset (Fin 9), (graphOfEdgeSubset netOuterGraph F).IsTree →
      (∀ v : Fin 6, cutCardOn netOuterGraph F {v} ≤ 2) → 10 ≤ ∑ e ∈ F, netOuterCost e := by
    intro F hT hdeg; let m := netOuterSetToMask F; have ⟨hmlt, hbit, hrt⟩ := netOuter_mask_roundtrip F
    have hm_eq : (⟨m / 32, by omega⟩ : Fin 16).1 * 32 + (⟨m % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32).1 = m := by
      dsimp; omega
    have hmT : netOuterTreeMask m = true := (netOuter_isTree_iff_mask m).mp (hrt.symm ▸ hT)
    have hdeg_m : ∀ v : Fin 6, netOuterMaskDeg m v ≤ 2 := fun v => by
      have heq : netOuterMaskDeg m v = cutCardOn netOuterGraph F {v} := by
        have hsum : cutCardOn netOuterGraph F {v} =
            ∑ e : Fin 9, if e ∈ F ∧ edgeCrossesSet netOuterGraph {v} e = true then 1 else 0 := by
          unfold cutCardOn
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext e; simp
        rw [hsum]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← hbit]
        fin_cases v <;> simp [netOuterMaskDeg, netOuterGraph, edgeCrossesSet] <;> split_ifs <;> omega
      rw [heq]; exact hdeg v
    have hcost_m : (netOuterMaskCost m : ℚ) = ∑ e ∈ F, netOuterCost e := by
      have hsum : (netOuterMaskCost m : ℚ) = ∑ e : Fin 9, if m.testBit e.1 then netOuterCost e else 0 := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, netOuterMaskCost, netOuterCost]
        norm_num [Fin.isValue]; split_ifs <;> ring
      have hsub : (∑ e : Fin 9, if m.testBit e.1 then netOuterCost e else 0) =
          ∑ e : Fin 9, if e ∈ F then netOuterCost e else 0 :=
        Finset.sum_congr rfl fun e _ => by
          by_cases h : (netOuterSetToMask F).testBit e.1 = true <;> simp [m, h, ← hbit e]
      rw [hsum, hsub, Finset.sum_ite, Finset.sum_const_zero, add_zero]; congr 1; ext e; simp
    have hnat : 10 ≤ netOuterMaskCost m := hm_eq ▸ hmin10_ab ⟨m / 32, by omega⟩
      ⟨m % 32, Nat.mod_lt _ (by omega)⟩ (hm_eq.symm ▸ hmT) (fun v => hm_eq.symm ▸ hdeg_m v)
    rw [← hcost_m]; exact_mod_cast hnat
  have hT₂ : ∃ T₂ : Finset (Fin 9), (graphOfEdgeSubset netOuterGraph T₂).IsTree ∧
      (∀ v : Fin 6, cutCardOn netOuterGraph T₂ {v} ≤ 2) ∧ ∑ e ∈ T₂, netOuterCost e = 10 := by
    let T₂ : Finset (Fin 9) := {0, 1, 3, 5, 7}; refine ⟨T₂, ?_, by decide, ?_⟩
    · have hrt := (netOuter_mask_roundtrip T₂).2.2
      exact hrt ▸ (netOuter_isTree_iff_mask (netOuterSetToMask T₂)).mpr (by decide)
    · norm_num [T₂, netOuterCost]
  have hT₃ : ∃ T₃ : Finset (Fin 9), (graphOfEdgeSubset netOuterGraph T₃).IsTree ∧
      (∀ v : Fin 6, cutCardOn netOuterGraph T₃ {v} ≤ 3) ∧ ∑ e ∈ T₃, netOuterCost e = 0 := by
    let T₃ : Finset (Fin 9) := {0, 1, 3, 4, 5}; refine ⟨T₃, ?_, by decide, ?_⟩
    · have hrt := (netOuter_mask_roundtrip T₃).2.2
      exact hrt ▸ (netOuter_isTree_iff_mask (netOuterSetToMask T₃)).mpr (by decide)
    · norm_num [T₃, netOuterCost]
  have hprimal : (∀ e : Fin 9, 0 ≤ netOuterFracVec e ∧ netOuterFracVec e ≤ 1) ∧
      (∑ e : Fin 9, netOuterFracVec e = 5) ∧
      (∀ S : Finset (Fin 6), S.Nonempty → internalSum netOuterGraph S netOuterFracVec ≤ (S.card : ℚ) - 1) ∧
      (∀ v : Fin 6, cutSum netOuterGraph {v} netOuterFracVec ≤ 2) ∧
      (∑ e : Fin 9, netOuterCost e * netOuterFracVec e = 5) := by
    have h2x : ∀ e : Fin 9, 2 * netOuterFracVec e = (netOuterDoubleVec e : ℚ) := by
      intro e; fin_cases e <;> norm_num [netOuterFracVec, netOuterDoubleVec]
    have hsub64 : ∀ S : Finset (Fin 6), S.Nonempty →
        internalSum netOuterGraph S netOuterFracVec ≤ (S.card : ℚ) - 1 := by
      have hall_nat : ∀ S : Finset (Fin 6), S ≠ ∅ →
          (∑ e : Fin 9, if edgeInternalSet netOuterGraph S e = true then netOuterDoubleVec e else 0) ≤
            2 * (S.card - 1) := by decide
      intro S hSne; have hnat := hall_nat S (Finset.nonempty_iff_ne_empty.mp hSne)
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have h2sum : 2 * internalSum netOuterGraph S netOuterFracVec =
          ((∑ e : Fin 9, if edgeInternalSet netOuterGraph S e = true then netOuterDoubleVec e else 0 : Nat) : ℚ) := by
        unfold internalSum; rw [Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun e _ => ?_; split_ifs; exact h2x e; simp
      have hq : ((∑ e : Fin 9, if edgeInternalSet netOuterGraph S e = true then
          netOuterDoubleVec e else 0 : Nat) : ℚ) ≤ ((2 * (S.card - 1) : Nat) : ℚ) := by exact_mod_cast hnat
      rw [← h2sum, Nat.cast_mul, Nat.cast_sub hpos] at hq; norm_num at hq; linarith
    refine ⟨fun e => by fin_cases e <;> norm_num [netOuterFracVec],
      by simp [Fin.sum_univ_succ, netOuterFracVec]; norm_num, hsub64,
      fun v => by fin_cases v <;> simp [cutSum, Fin.sum_univ_succ, netOuterGraph, edgeCrossesSet,
        netOuterFracVec] <;> norm_num,
      by simp [Fin.sum_univ_succ, netOuterCost, netOuterFracVec]; norm_num⟩
  have hdual : ∀ x : Fin 9 → ℚ, (∀ e : Fin 9, 0 ≤ x e ∧ x e ≤ 1) → (∑ e : Fin 9, x e = 5) →
      (∀ v : Fin 6, cutSum netOuterGraph {v} x ≤ 2) → 5 ≤ ∑ e : Fin 9, netOuterCost e * x e := by
    intro x hbox htot hdeg; have h0 := hdeg 0; have h1 := hdeg 1; have h2 := hdeg 2
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cutSum, netOuterGraph, edgeCrossesSet,
      netOuterCost] at h0 h1 h2 htot ⊢
    norm_num [Fin.isValue] at h0 h1 h2 htot ⊢; linarith [(hbox 3).2, (hbox 4).2, (hbox 5).2]
  exact ⟨h75, h30, hmin10, hT₂, hT₃, hprimal, hdual⟩

/-! ## Section 4: `DegreeConstrainedSpanningTree` & `FixedK` (`∀ K ≥ 2`) `NP`-Completeness -/

/-- Exact `atlas-lean` `[ND1]` instance type `(n, E, K)` for `DEGREE-CONSTRAINED SPANNING TREE`. -/
abbrev DegreeConstrainedSpanningTreeInstance := Nat × List (Nat × Nat) × Nat

/-- Exact `atlas-lean` well-formedness predicate for `DEGREE-CONSTRAINED SPANNING TREE`. -/
def DegreeConstrainedSpanningTreeWellFormed (i : DegreeConstrainedSpanningTreeInstance) : Prop :=
  0 < i.1 ∧ i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1

/-- Exact `atlas-lean` feasibility predicate for `DEGREE-CONSTRAINED SPANNING TREE`. -/
def DegreeConstrainedSpanningTreeFeasible (i : DegreeConstrainedSpanningTreeInstance) : Prop :=
  ∃ T : List (Nat × Nat), T.Sublist i.2.1 ∧ T.Nodup ∧ T.length = i.1 - 1 ∧
    (edgeGraph i.1 T).Connected ∧
    ∀ v < i.1, ¬ ∃ D : List (Nat × Nat), D.Sublist T ∧ D.length = i.2.2 + 1 ∧ ∀ e ∈ D, e.1 = v ∨ e.2 = v

/-- Exact `atlas-lean` instance type `(n, E)` for fixed-`K` `DEGREE-CONSTRAINED SPANNING TREE`. -/
abbrev DegreeConstrainedSpanningTreeFixedKInstance := Nat × List (Nat × Nat)

/-- Embeds a fixed-`K` instance `(n, E)` as the `[ND1]` triple `(n, E, K)`. -/
def dcstWithBound (K : Nat) (i : DegreeConstrainedSpanningTreeFixedKInstance) :
    DegreeConstrainedSpanningTreeInstance := (i.1, i.2, K)

/-- Exact `atlas-lean` well-formedness for fixed-`K` `DEGREE-CONSTRAINED SPANNING TREE`
(adds Garey and Johnson's `K ≤ |V|`). -/
def DegreeConstrainedSpanningTreeFixedKWellFormed (K : Nat)
    (i : DegreeConstrainedSpanningTreeFixedKInstance) : Prop :=
  DegreeConstrainedSpanningTreeWellFormed (dcstWithBound K i) ∧ K ≤ i.1

/-- Number of entries in an edge list `T` incident to vertex `v`. -/
def incCount (T : List (Nat × Nat)) (v : Nat) : Nat :=
  (T.filter fun e => decide (e.1 = v ∨ e.2 = v)).length

/-- Exact equivalence between forbidding a `(K + 1)`-edge incident sublist and `incCount T v ≤ K`. -/
theorem no_sublist_inc_iff_incCount_le (T : List (Nat × Nat)) (v K : Nat) :
    (¬ ∃ D : List (Nat × Nat), D.Sublist T ∧ D.length = K + 1 ∧ ∀ e ∈ D, e.1 = v ∨ e.2 = v) ↔
      incCount T v ≤ K := by
  let p : Nat × Nat → Bool := fun e => decide (e.1 = v ∨ e.2 = v)
  have hinc : incCount T v = (T.filter p).length := rfl; rw [hinc]; constructor
  · intro hno; by_contra hgt; apply hno
    refine ⟨(T.filter p).take (K + 1), (List.take_sublist _ _).trans List.filter_sublist, ?_, ?_⟩
    · rw [List.length_take]; omega
    · intro e he; exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take he)).2
  · intro hle ⟨D, hsub, hlen, hall⟩
    have hDfilt : D.filter p = D := List.filter_eq_self.mpr fun e he => decide_eq_true (hall e he)
    have hsubf : D.Sublist (T.filter p) := hDfilt ▸ hsub.filter p; have := hsubf.length_le; omega

/-- On a well-formed simple edge list `T`, `(edgeGraph n T).degree v = incCount T v.1`. -/
theorem degree_edgeGraph_eq_incCount (n : Nat) (T : List (Nat × Nat)) (hnd : T.Nodup)
    (hwf : ∀ e ∈ T, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ T) (v : Fin n) [DecidableRel (edgeGraph n T).Adj] :
    (edgeGraph n T).degree v = incCount T v.1 := by
  classical
  let L := T.filter fun e => decide (e.1 = v.1 ∨ e.2 = v.1)
  let other : Nat × Nat → Fin n := fun e =>
    if e.1 = v.1 then (if h2 : e.2 < n then ⟨e.2, h2⟩ else v)
    else (if h1 : e.1 < n then ⟨e.1, h1⟩ else v)
  have hL_nd : L.Nodup := hnd.filter _
  have himg : L.toFinset.image other = (edgeGraph n T).neighborFinset v := by
    ext w; rw [SimpleGraph.mem_neighborFinset, edgeGraph_adj, Finset.mem_image]; constructor
    · rintro ⟨e, heL, rfl⟩
      rcases List.mem_filter.mp (List.mem_toFinset.mp heL) with ⟨heT, hinc⟩
      rcases hwf e heT with ⟨h1, h2, hne, _⟩
      rcases of_decide_eq_true hinc with h1v | h2v
      · dsimp [other]; simp only [h1v, h2, ↓reduceIte, ↓reduceDIte]
        exact ⟨fun h => hne (by have hv := congrArg (Fin.val : Fin n → Nat) h; dsimp at hv; omega),
          Or.inl (by rwa [← h1v])⟩
      · have hn1 : e.1 ≠ v.1 := fun h => hne (h.trans h2v.symm)
        dsimp [other]; simp only [hn1, h1, ↓reduceIte, ↓reduceDIte]
        exact ⟨fun h => hne (by have hv := congrArg (Fin.val : Fin n → Nat) h; dsimp at hv; omega),
          Or.inr (by rwa [← h2v])⟩
    · rintro ⟨hne, hm | hm⟩
      · refine ⟨(v.1, w.1), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, by simp⟩), ?_⟩; dsimp [other]; simp [w.2]
      · have hne' : w.1 ≠ v.1 := fun h => hne (Fin.ext h.symm)
        refine ⟨(w.1, v.1), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, by simp⟩), ?_⟩
        dsimp [other]; simp [hne', w.2]
  have hinj : Set.InjOn other (L.toFinset : Set (Nat × Nat)) := by
    intro e₁ h1 e₂ h2 heq
    rcases List.mem_filter.mp (List.mem_toFinset.mp h1) with ⟨he1T, hi1⟩
    rcases List.mem_filter.mp (List.mem_toFinset.mp h2) with ⟨he2T, hi2⟩
    rcases hwf e₁ he1T with ⟨ha1, hb1, hne1, hrev1⟩
    rcases hwf e₂ he2T with ⟨ha2, hb2, hne2, _⟩
    have hv := congrArg Fin.val heq; dsimp [other] at hv
    rcases of_decide_eq_true hi1 with h1a | h1b <;> rcases of_decide_eq_true hi2 with h2a | h2b
    · simp only [h1a, h2a, hb1, hb2, ↓reduceIte, ↓reduceDIte] at hv; exact Prod.ext (h1a.trans h2a.symm) hv
    · have hn2 : e₂.1 ≠ v.1 := fun h => hne2 (h.trans h2b.symm)
      simp only [h1a, hn2, hb1, ha2, ↓reduceIte, ↓reduceDIte] at hv
      have hpair : (e₁.2, e₁.1) = e₂ := Prod.ext hv (h1a.trans h2b.symm); exact False.elim (hrev1 (hpair ▸ he2T))
    · have hn1 : e₁.1 ≠ v.1 := fun h => hne1 (h.trans h1b.symm)
      simp only [hn1, h2a, ha1, hb2, ↓reduceIte, ↓reduceDIte] at hv
      have hpair : (e₁.2, e₁.1) = e₂ := Prod.ext (h1b.trans h2a.symm) hv; exact False.elim (hrev1 (hpair ▸ he2T))
    · have hn1 : e₁.1 ≠ v.1 := fun h => hne1 (h.trans h1b.symm)
      have hn2 : e₂.1 ≠ v.1 := fun h => hne2 (h.trans h2b.symm)
      simp only [hn1, hn2, ha1, ha2, ↓reduceIte, ↓reduceDIte] at hv; exact Prod.ext hv (h1b.trans h2b.symm)
  rw [SimpleGraph.degree, ← himg, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hL_nd]; rfl

/-- Decidable Boolean order-preserving sublist test. -/
def isSublistB : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a = b then isSublistB xs ys else isSublistB (a :: xs) ys

/-- Exact correctness of `isSublistB`: `isSublistB l₁ l₂ = true ↔ l₁.Sublist l₂`. -/
theorem isSublistB_eq_true_iff : ∀ (l₁ l₂ : List (Nat × Nat)),
    isSublistB l₁ l₂ = true ↔ l₁.Sublist l₂
  | [], _ => by simp [isSublistB]
  | _ :: _, [] => by simp [isSublistB]
  | a :: xs, b :: ys => by
      unfold isSublistB; split_ifs with hab
      · subst hab; rw [isSublistB_eq_true_iff]
        exact ⟨fun h => List.Sublist.cons_cons a h, fun h => List.Sublist.of_cons_cons h⟩
      · rw [isSublistB_eq_true_iff]
        exact ⟨fun h => List.Sublist.cons b h, fun h => by
          cases h with
          | cons _ h' => exact h'
          | cons_cons _ _ => exact False.elim (hab rfl)⟩

/-- Polynomial-size `NP` certificate for `DEGREE-CONSTRAINED SPANNING TREE`. -/
structure DCSTCertificate (i : DegreeConstrainedSpanningTreeInstance) where
  edges : List (Nat × Nat)

/-- Decidable polynomial-time certificate verifier for `DEGREE-CONSTRAINED SPANNING TREE`. -/
def verifyDCSTCertificate (i : DegreeConstrainedSpanningTreeInstance) (cert : DCSTCertificate i) : Bool :=
  isSublistB cert.edges i.2.1 &&
  decide cert.edges.Nodup &&
  decide (cert.edges.length = i.1 - 1) &&
  (if h0 : 0 < i.1 then
    decide (reachSteps (fun u v : Fin i.1 => decide ((edgeGraph i.1 cert.edges).Adj u v))
      ⟨0, h0⟩ i.1 = Finset.univ)
  else false) &&
  (List.range i.1).all fun v => decide (incCount cert.edges v ≤ i.2.2)

/-- **`NP` Membership (`dcstFeasible_iff_exists_certificate`):**
A well-formed `[ND1]` instance is feasible iff it admits a polynomial-size certificate accepted by
`verifyDCSTCertificate` (discharging `NP` membership for both variable-`K` and fixed-`K` specs). -/
theorem dcstFeasible_iff_exists_certificate {i : DegreeConstrainedSpanningTreeInstance}
    (hwf : DegreeConstrainedSpanningTreeWellFormed i) : DegreeConstrainedSpanningTreeFeasible i ↔
      ∃ cert : DCSTCertificate i, cert.edges.length ≤ i.2.1.length ∧
        verifyDCSTCertificate i cert = true := by
  constructor
  · rintro ⟨T, hsub, hnd, hlen, hconn, hdeg⟩; refine ⟨⟨T⟩, hsub.length_le, ?_⟩; unfold verifyDCSTCertificate
    simp only [Bool.and_eq_true, isSublistB_eq_true_iff, decide_eq_true_eq, hwf.1, ↓reduceDIte,
      List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨hsub, hnd⟩, hlen⟩, ?_⟩, fun v hv => (no_sublist_inc_iff_incCount_le T v i.2.2).mp (hdeg v hv)⟩
    ext w; simp only [Finset.mem_univ, iff_true]
    exact (mem_reachSteps_iff_reachable (edgeGraph i.1 T) ⟨0, hwf.1⟩ w).mpr (hconn.preconnected _ _)
  · rintro ⟨⟨T⟩, _, hv⟩; unfold verifyDCSTCertificate at hv
    simp only [Bool.and_eq_true, isSublistB_eq_true_iff, decide_eq_true_eq, hwf.1, ↓reduceDIte,
      List.all_eq_true, List.mem_range] at hv
    rcases hv with ⟨⟨⟨⟨hsub, hnd⟩, hlen⟩, hreach⟩, hdeg⟩
    have : Nonempty (Fin i.1) := ⟨⟨0, hwf.1⟩⟩
    refine ⟨T, hsub, hnd, hlen, ⟨fun u w => ?_⟩, fun v hv =>
      (no_sublist_inc_iff_incCount_le T v i.2.2).mpr (hdeg v hv)⟩
    have hu := (mem_reachSteps_iff_reachable (edgeGraph i.1 T) ⟨0, hwf.1⟩ u).mp
      (by rw [hreach]; exact Finset.mem_univ u)
    have hw := (mem_reachSteps_iff_reachable (edgeGraph i.1 T) ⟨0, hwf.1⟩ w).mp
      (by rw [hreach]; exact Finset.mem_univ w)
    exact hu.symm.trans hw

/-- Pendant leaf edges attaching `K - 2` degree-`1` leaves to each of the `3 * N` Split-3 vertices. -/
def dcstLeafEdges (N K : Nat) : List (Nat × Nat) :=
  (List.finRange (3 * N)).flatMap fun x => (List.finRange (K - 2)).map fun j => (x.1, 3 * N + x.1 * (K - 2) + j.1)

/-- Exact structural properties of `dcstLeafEdges N K`: membership, `Nodup`, length, and exact
incident edge counts on base vertices and pendant leaves. -/
theorem dcstLeafEdges_props (N K : Nat) (hK : 2 ≤ K) :
    (∀ e, e ∈ dcstLeafEdges N K ↔ ∃ (x : Fin (3 * N)) (j : Fin (K - 2)),
      e = (x.1, 3 * N + x.1 * (K - 2) + j.1)) ∧
    (dcstLeafEdges N K).Nodup ∧ (dcstLeafEdges N K).length = 3 * N * (K - 2) ∧
    (∀ x : Nat, x < 3 * N → incCount (dcstLeafEdges N K) x = K - 2) ∧
    (∀ z : Nat, 3 * N ≤ z → z < 3 * N * (K - 1) → incCount (dcstLeafEdges N K) z = 1) := by
  have hmem : ∀ e, e ∈ dcstLeafEdges N K ↔ ∃ (x : Fin (3 * N)) (j : Fin (K - 2)),
      e = (x.1, 3 * N + x.1 * (K - 2) + j.1) := fun e => by
    simp only [dcstLeafEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, eq_comm]
  have hlen : (dcstLeafEdges N K).length = 3 * N * (K - 2) := by
    simp [dcstLeafEdges, List.length_flatMap, List.map_const']
  have hnd : (dcstLeafEdges N K).Nodup := by
    unfold dcstLeafEdges; rw [List.nodup_flatMap]
    refine ⟨fun x _ => (List.nodup_finRange _).map fun j₁ j₂ h => Fin.ext (by have := (Prod.mk.inj h).2; omega), ?_⟩
    refine List.Pairwise.imp (fun {x₁ x₂} hne e h1 h2 => ?_) (List.nodup_finRange (3 * N))
    rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp h2 with ⟨_, _, heq⟩
    exact hne (Fin.ext (Prod.mk.inj heq).1.symm)
  have hinc_base : ∀ x : Nat, x < 3 * N → incCount (dcstLeafEdges N K) x = K - 2 := by
    intro x hx; unfold incCount dcstLeafEdges; rw [List.filter_flatMap, List.length_flatMap]
    have hmap : ((List.finRange (3 * N)).map fun y =>
        (((List.finRange (K - 2)).map fun j => (y.1, 3 * N + y.1 * (K - 2) + j.1)).filter
          fun e => decide (e.1 = x ∨ e.2 = x)).length) =
        (List.finRange (3 * N)).map fun y => if y.1 = x then K - 2 else 0 := by
      refine List.map_congr_left fun y _ => ?_
      by_cases hyx : y.1 = x
      · simp only [hyx, ↓reduceIte]
        rw [List.filter_eq_self.mpr (fun e he => by
          rcases List.mem_map.mp he with ⟨j, _, rfl⟩; simp), List.length_map, List.length_finRange]
      · simp only [hyx, ↓reduceIte]
        rw [List.filter_eq_nil_iff.mpr (fun e he => by
          rcases List.mem_map.mp he with ⟨j, _, rfl⟩; simp; omega), List.length_nil]
    rw [hmap, ← Fin.sum_univ_def, Finset.sum_eq_single (⟨x, hx⟩ : Fin (3 * N))]
    · simp
    · intro y _ hne; have : y.1 ≠ x := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hinc_leaf : ∀ z : Nat, 3 * N ≤ z → z < 3 * N * (K - 1) → incCount (dcstLeafEdges N K) z = 1 := by
    intro z hz1 hz2
    have hK3 : 1 ≤ K - 2 := by
      by_contra hlt; have h1 : K - 1 = 1 := by omega
      rw [h1, mul_one] at hz2; omega
    let x₀ : Nat := (z - 3 * N) / (K - 2); let j₀ : Nat := (z - 3 * N) % (K - 2)
    have hdiv : 3 * N + x₀ * (K - 2) + j₀ = z := by
      have hm := Nat.div_add_mod (z - 3 * N) (K - 2); have hc := Nat.mul_comm (K - 2) x₀
      dsimp [x₀, j₀] at hc ⊢; omega
    have hx₀ : x₀ < 3 * N := by
      have hmul : 3 * N * (K - 1) = 3 * N + 3 * N * (K - 2) := by
        have : K - 1 = 1 + (K - 2) := by omega
        rw [this, mul_add, mul_one]
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hj₀ : j₀ < K - 2 := Nat.mod_lt _ (by omega)
    have hfilt_eq : (dcstLeafEdges N K).filter (fun e => decide (e.1 = z ∨ e.2 = z)) = [(x₀, z)] := by
      have hsub_mem : ∀ e, e ∈ (dcstLeafEdges N K).filter (fun e => decide (e.1 = z ∨ e.2 = z)) ↔
          e = (x₀, z) := fun e => by
        rw [List.mem_filter, hmem, decide_eq_true_eq]; constructor
        · rintro ⟨⟨x, j, rfl⟩, h1 | h2⟩
          · have := x.2; omega
          · have hxj : x.1 * (K - 2) + j.1 = x₀ * (K - 2) + j₀ := by omega
            have hx_eq : x.1 = x₀ := by
              have h1 := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith [j.2] :
                x.1 * (K - 2) + j.1 < (x.1 + 1) * (K - 2))
              rw [hxj] at h1
              have h2 := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith [hj₀] :
                x₀ * (K - 2) + j₀ < (x₀ + 1) * (K - 2))
              omega
            exact Prod.ext hx_eq h2
        · rintro rfl; exact ⟨⟨⟨x₀, hx₀⟩, ⟨j₀, hj₀⟩, Prod.ext rfl hdiv.symm⟩, Or.inr rfl⟩
      exact List.Perm.eq_singleton ((List.perm_ext_iff_of_nodup (hnd.filter _)
        (List.nodup_singleton _)).mpr fun e => by rw [hsub_mem, List.mem_singleton])
    unfold incCount; rw [hfilt_eq]; rfl
  exact ⟨hmem, hnd, hlen, hinc_base, hinc_leaf⟩

/-- Polynomial-time many-one reduction from `3-SAT` to fixed-`K` `DEGREE-CONSTRAINED SPANNING TREE`
(`∀ K ≥ 2`): Split-3 Sipser digraph plus `K - 2` pendant leaves on every base vertex. -/
def reduce3SATToDCSTFixedK (K : Nat) (φ : Formula3SAT) : DegreeConstrainedSpanningTreeFixedKInstance :=
  (3 * sipserNumVerts φ * (K - 1),
    split3EdgeList (sipserNumVerts φ) (sipserAdjBool φ) ++ dcstLeafEdges (sipserNumVerts φ) K)

/-- Polynomial-time many-one reduction from `3-SAT` to variable-`K` `DEGREE-CONSTRAINED SPANNING TREE`
(the `K = 2` slice). -/
def reduce3SATToDCST (φ : Formula3SAT) : DegreeConstrainedSpanningTreeInstance :=
  dcstWithBound 2 (reduce3SATToDCSTFixedK 2 φ)

/-- Well-formedness (`0 < M`, simple edge list, `K ≤ M`) and polynomial size bounds for
`reduce3SATToDCSTFixedK K φ` at every fixed `K ≥ 2`. -/
theorem reduce3SATToDCSTFixedK_wellFormed_and_poly (K : Nat) (hK : 2 ≤ K) (φ : Formula3SAT) :
    DegreeConstrainedSpanningTreeFixedKWellFormed K (reduce3SATToDCSTFixedK K φ) ∧
    (reduce3SATToDCSTFixedK K φ).1 = 3 * sipserNumVerts φ * (K - 1) ∧ (reduce3SATToDCSTFixedK K φ).2.length ≤
      2 * sipserNumVerts φ + sipserNumVerts φ * sipserNumVerts φ +
        3 * sipserNumVerts φ * (K - 2) := by
  let N := sipserNumVerts φ; have hN2 : 2 ≤ N := by unfold N sipserNumVerts; omega
  have hM_eq : 3 * N * (K - 1) = 3 * N + 3 * N * (K - 2) := by
    have : K - 1 = 1 + (K - 2) := by omega
    rw [this, mul_add, mul_one]
  have hsp := split3EdgeList_wf N (sipserAdjBool φ)
  obtain ⟨hl_mem, hl_nd, hl_len, _, _⟩ := dcstLeafEdges_props N K hK
  have hdisj : ∀ e₁ ∈ split3EdgeList N (sipserAdjBool φ), ∀ e₂ ∈ dcstLeafEdges N K, e₁ ≠ e₂ := by
    intro e₁ h1 e₂ h2 heq; subst heq; have hlt := (hsp.2 e₁ h1).2.1
    rcases (hl_mem e₁).mp h2 with ⟨_, _, he⟩; have := (Prod.mk.inj he).2; omega
  have hnd : (split3EdgeList N (sipserAdjBool φ) ++ dcstLeafEdges N K).Nodup :=
    List.nodup_append.mpr ⟨hsp.1, hl_nd, hdisj⟩
  have hord : ∀ e ∈ split3EdgeList N (sipserAdjBool φ) ++ dcstLeafEdges N K, e.1 < e.2 ∧ e.2 < 3 * N * (K - 1) := by
    intro e he; rcases List.mem_append.mp he with h1 | h2
    · have := hsp.2 e h1; omega
    · rcases (hl_mem e).mp h2 with ⟨x, j, rfl⟩
      have hx := x.2; have hj := j.2; exact ⟨by dsimp; omega, by dsimp; nlinarith⟩
  have hwf_e : ∀ e ∈ split3EdgeList N (sipserAdjBool φ) ++ dcstLeafEdges N K,
      e.1 < 3 * N * (K - 1) ∧ e.2 < 3 * N * (K - 1) ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ split3EdgeList N (sipserAdjBool φ) ++ dcstLeafEdges N K := fun e he => by
    have ⟨h1, h2⟩ := hord e he
    exact ⟨by omega, h2, by omega, fun hrev => by have := (hord _ hrev).1; dsimp at this; omega⟩
  have hsp_len : (split3EdgeList N (sipserAdjBool φ)).length ≤ 2 * N + N * N := by
    unfold split3EdgeList split3IntInMid split3IntMidOut split3ExtEdges
    rw [List.length_append, List.length_append, List.length_map, List.length_map, List.length_map,
      List.length_finRange]
    have harc : (split3ArcPairs N (sipserAdjBool φ)).length ≤ N * N := by
      unfold split3ArcPairs; refine (List.length_filter_le _ _).trans ?_; rw [List.length_flatMap]
      calc ((List.finRange N).map fun u => (List.map (fun w => (u, w)) (List.finRange N)).length).sum
          ≤ ((List.finRange N).map fun _ => N).sum :=
            List.sum_le_sum fun u _ => by rw [List.length_map, List.length_finRange]
        _ = N * N := by simp [List.map_const']
    omega
  have hK1 : K = (K - 1) + 1 := by omega
  have hM_pos : 0 < 3 * N * (K - 1) := by nlinarith
  have hK_le : K ≤ 3 * N * (K - 1) := by nlinarith
  refine ⟨⟨⟨hM_pos, hnd, hwf_e⟩, hK_le⟩, rfl, ?_⟩
  show (split3EdgeList N (sipserAdjBool φ) ++ dcstLeafEdges N K).length ≤ 2 * N + N * N + 3 * N * (K - 2)
  rw [List.length_append, hl_len]; omega

/-- **Fixed-`K` `DEGREE-CONSTRAINED SPANNING TREE` `NP`-Hardness (`∀ K ≥ 2`,
`satisfiable3SAT_iff_dcstFixedKFeasible`):**
`Satisfiable3SAT φ` holds iff `dcstWithBound K (reduce3SATToDCSTFixedK K φ)` is feasible,
discharging `atlas-lean`'s `DegreeConstrainedSpanningTreeFixedKWanted` for every fixed `K ≥ 2`. -/
theorem satisfiable3SAT_iff_dcstFixedKFeasible (K : Nat) (hK : 2 ≤ K) (φ : Formula3SAT) : Satisfiable3SAT φ ↔
      DegreeConstrainedSpanningTreeFeasible (dcstWithBound K (reduce3SATToDCSTFixedK K φ)) := by
  let N := sipserNumVerts φ; have hN : 0 < N := by unfold N sipserNumVerts; omega
  have hM_eq : 3 * N * (K - 1) = 3 * N + 3 * N * (K - 2) := by
    have : K - 1 = 1 + (K - 2) := by omega
    rw [this, mul_add, mul_one]
  have hM_pos : 0 < 3 * N * (K - 1) := by nlinarith
  obtain ⟨hl_mem, hl_nd, hl_len, hl_base, hl_leaf⟩ := dcstLeafEdges_props N K hK
  have hsp_wf := split3EdgeList_wf N (sipserAdjBool φ)
  have hwf_all := (reduce3SATToDCSTFixedK_wellFormed_and_poly K hK φ).1.1; rw [satisfiable3SAT_iff_sipserDirHamPath φ]
  constructor
  · rintro ⟨p, _, _, hpStep⟩
    obtain ⟨hP_sub, hP_nd, hP_len, hP_conn, hP_adj⟩ := split3PathSublist_props hN (sipserAdjBool φ) p hpStep
    let T := split3PathSublist (sipserAdjBool φ) p ++ dcstLeafEdges N K
    have hT_sub : T.Sublist (reduce3SATToDCSTFixedK K φ).2 := hP_sub.append (List.Sublist.refl _)
    have hT_nd : T.Nodup := List.nodup_append.mpr ⟨hP_nd, hl_nd, fun e₁ h1 e₂ h2 heq => by
      subst heq; have hlt := (hsp_wf.2 e₁ (hP_sub.subset h1)).2.1
      rcases (hl_mem e₁).mp h2 with ⟨_, _, he⟩; have := (Prod.mk.inj he).2; omega⟩
    have hT_len : T.length = 3 * N * (K - 1) - 1 := by rw [List.length_append, hP_len, hl_len]; omega
    let homBase : SimpleGraph.Hom (edgeGraph (3 * N) (split3PathSublist (sipserAdjBool φ) p))
        (edgeGraph (3 * N * (K - 1)) T) :=
      { toFun := fun u => ⟨u.1, by have := u.2; omega⟩
        map_rel' := fun {u v} huv => by
          rw [edgeGraph_adj] at huv ⊢
          exact ⟨fun h => huv.1 (Fin.ext (congrArg (Fin.val : Fin (3 * N * (K - 1)) → Nat) h)),
            huv.2.elim (fun h => Or.inl (List.mem_append_left _ h))
              (fun h => Or.inr (List.mem_append_left _ h))⟩ }
    have hbase_reach : ∀ x y : Fin (3 * N),
        (edgeGraph (3 * N * (K - 1)) T).Reachable ⟨x.1, by have := x.2; omega⟩
          ⟨y.1, by have := y.2; omega⟩ := fun x y => by
      obtain ⟨w⟩ := hP_conn.preconnected x y; exact ⟨w.map homBase⟩
    have hT_conn : (edgeGraph (3 * N * (K - 1)) T).Connected := by
      have : Nonempty (Fin (3 * N * (K - 1))) := ⟨⟨0, hM_pos⟩⟩
      have hto0 : ∀ u : Fin (3 * N * (K - 1)),
          (edgeGraph (3 * N * (K - 1)) T).Reachable ⟨0, hM_pos⟩ u := fun u => by
        by_cases hu : u.1 < 3 * N
        · exact hbase_reach ⟨0, by omega⟩ ⟨u.1, hu⟩
        · have hu2 : u.1 < 3 * N * (K - 1) := u.2
          have hK3 : 1 ≤ K - 2 := by
            by_contra hlt; have h1 : K - 1 = 1 := by omega
            have h3 : 3 * N * (K - 1) = 3 * N := by rw [h1, mul_one]
            omega
          let x₀ := (u.1 - 3 * N) / (K - 2); let j₀ := (u.1 - 3 * N) % (K - 2)
          have hdiv : 3 * N + x₀ * (K - 2) + j₀ = u.1 := by
            have hm := Nat.div_add_mod (u.1 - 3 * N) (K - 2)
            have hc := Nat.mul_comm (K - 2) x₀; dsimp [x₀, j₀] at hc ⊢; omega
          have hx₀ : x₀ < 3 * N := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
          have hj₀ : j₀ < K - 2 := Nat.mod_lt _ (by omega)
          have hadj_u : (edgeGraph (3 * N * (K - 1)) T).Adj ⟨x₀, by omega⟩ u := by
            rw [edgeGraph_adj]
            exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              Or.inl (List.mem_append_right _ ((hl_mem _).mpr ⟨⟨x₀, hx₀⟩, ⟨j₀, hj₀⟩,
                Prod.ext rfl hdiv.symm⟩))⟩
          exact (hbase_reach ⟨0, by omega⟩ ⟨x₀, hx₀⟩).trans hadj_u.reachable
      exact ⟨fun u v => (hto0 u).symm.trans (hto0 v)⟩
    have hT_deg : ∀ v < 3 * N * (K - 1), incCount T v ≤ K := by
      intro v hv
      have hinc_app : incCount T v = incCount (split3PathSublist (sipserAdjBool φ) p) v +
          incCount (dcstLeafEdges N K) v := by unfold incCount T; rw [List.filter_append, List.length_append]
      rw [hinc_app]
      by_cases hv3 : v < 3 * N
      · have hP_deg : incCount (split3PathSublist (sipserAdjBool φ) p) v ≤ 2 := by
          classical
          have hP_wf : ∀ e ∈ split3PathSublist (sipserAdjBool φ) p,
              e.1 < 3 * N ∧ e.2 < 3 * N ∧ e.1 ≠ e.2 ∧
              (e.2, e.1) ∉ split3PathSublist (sipserAdjBool φ) p := fun e he => by
            have h1 := hsp_wf.2 e (hP_sub.subset he)
            exact ⟨by omega, h1.2.1, by omega, fun hrev => by
              have h2 := hsp_wf.2 _ (hP_sub.subset hrev); dsimp at h2; omega⟩
          rw [← degree_edgeGraph_eq_incCount (3 * N) _ hP_nd hP_wf ⟨v, hv3⟩]; let idx := (split3Perm p).symm ⟨v, hv3⟩
          let nbrs : Finset (Fin (3 * N)) :=
            (if h1 : 0 < idx.1 then {split3Perm p ⟨idx.1 - 1, by have := idx.2; omega⟩} else ∅) ∪
            (if h2 : idx.1 + 1 < 3 * N then {split3Perm p ⟨idx.1 + 1, h2⟩} else ∅)
          have hsub_n : (edgeGraph (3 * N) (split3PathSublist (sipserAdjBool φ) p)).neighborFinset
              ⟨v, hv3⟩ ⊆ nbrs := by
            intro w hw; rw [SimpleGraph.mem_neighborFinset, hP_adj] at hw
            rcases hw with ⟨m, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩
            · have hm : idx = ⟨m.1, by have := m.2; omega⟩ :=
                (split3Perm p).injective (by simp [idx, hx])
              have hmval : idx.1 = m.1 := congrArg Fin.val hm; have hm1 : idx.1 + 1 < 3 * N := by have := m.2; omega
              refine Finset.mem_union_right _ ?_; simp only [hm1, ↓reduceDIte, Finset.mem_singleton]
              congr 1; exact Fin.ext (by dsimp; omega)
            · have hm : idx = ⟨m.1 + 1, by have := m.2; omega⟩ :=
                (split3Perm p).injective (by simp [idx, hx])
              have hmval : idx.1 = m.1 + 1 := congrArg Fin.val hm; have hm0 : 0 < idx.1 := by omega
              refine Finset.mem_union_left _ ?_; simp only [hm0, ↓reduceDIte, Finset.mem_singleton]
              congr 1; exact Fin.ext (by dsimp; omega)
          calc (edgeGraph (3 * N) (split3PathSublist (sipserAdjBool φ) p)).degree ⟨v, hv3⟩
              ≤ nbrs.card := Finset.card_le_card hsub_n
            _ ≤ (if h1 : 0 < idx.1 then ({split3Perm p ⟨idx.1 - 1, by have := idx.2; omega⟩} :
                    Finset (Fin (3 * N))) else ∅).card +
                  (if h2 : idx.1 + 1 < 3 * N then ({split3Perm p ⟨idx.1 + 1, h2⟩} :
                    Finset (Fin (3 * N))) else ∅).card := Finset.card_union_le _ _
            _ ≤ 2 := by split_ifs <;> simp
        rw [hl_base v hv3]; omega
      · have hP0 : incCount (split3PathSublist (sipserAdjBool φ) p) v = 0 := by
          unfold incCount; rw [List.filter_eq_nil_iff.mpr fun e he => by
            have := hsp_wf.2 e (hP_sub.subset he); simp; omega]; rfl
        rw [hP0, hl_leaf v (by omega) hv]; omega
    exact ⟨T, hT_sub, hT_nd, hT_len, hT_conn, fun v hv => (no_sublist_inc_iff_incCount_le T v K).mpr (hT_deg v hv)⟩
  · rintro ⟨T, hT_sub, hT_nd, _, hT_conn, hT_deg⟩
    classical
    let H_T := edgeGraph (3 * N * (K - 1)) T; change H_T.Connected at hT_conn
    have hT_inc : ∀ v < 3 * N * (K - 1), incCount T v ≤ K := fun v hv =>
      (no_sublist_inc_iff_incCount_le T v K).mp (hT_deg v hv)
    have hleaf_in_T : ∀ e ∈ dcstLeafEdges N K, e ∈ T := by
      intro e he
      rcases (hl_mem e).mp he with ⟨x, j, rfl⟩
      let z : Fin (3 * N * (K - 1)) := ⟨3 * N + x.1 * (K - 2) + j.1, by
        have := x.2; have := j.2; nlinarith⟩
      have hz_ne0 : z ≠ ⟨0, hM_pos⟩ := fun h => by
        have := congrArg Fin.val h; dsimp [z] at this; omega
      have hstep : ∃ y, H_T.Adj z y := by
        have hwalk_step : ∀ {a b : Fin (3 * N * (K - 1))}, H_T.Walk a b → a ≠ b →
            ∃ y, H_T.Adj a y := fun w hab => by
          cases w with
          | nil => exact False.elim (hab rfl)
          | cons hadj _ => exact ⟨_, hadj⟩
        obtain ⟨w⟩ := hT_conn.preconnected z ⟨0, hM_pos⟩; exact hwalk_step w hz_ne0
      obtain ⟨y, hadj⟩ := hstep
      rcases (edgeGraph_adj.mp hadj).2 with hm | hm
      · rcases List.mem_append.mp (hT_sub.subset hm) with hsp | hl
        · have := hsp_wf.2 _ hsp; dsimp [z] at this; omega
        · rcases (hl_mem _).mp hl with ⟨x', _, he'⟩
          have := (Prod.mk.inj he').1; dsimp [z] at this; have := x'.2; omega
      · rcases List.mem_append.mp (hT_sub.subset hm) with hsp | hl
        · have := hsp_wf.2 _ hsp; dsimp [z] at this; omega
        · rcases (hl_mem _).mp hl with ⟨x', j', he'⟩
          have h2 := (Prod.mk.inj he').2; dsimp [z] at h2
          have hx_eq : x'.1 = x.1 := by
            have hK3 : 1 ≤ K - 2 := by have := j.2; omega
            have h1 := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith [j.2] :
              x.1 * (K - 2) + j.1 < (x.1 + 1) * (K - 2))
            have h3 := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith [j'.2] :
              x'.1 * (K - 2) + j'.1 < (x'.1 + 1) * (K - 2))
            have hmid : x'.1 * (K - 2) + j'.1 = x.1 * (K - 2) + j.1 := by omega
            rw [hmid] at h3; omega
          have hy_eq : y.1 = x.1 := by have := (Prod.mk.inj he').1; omega
          have hpair : (y.1, z.1) = (x.1, 3 * N + x.1 * (K - 2) + j.1) := Prod.ext hy_eq rfl; exact hpair ▸ hm
    let T_base := T.filter fun e => decide (e.2 < 3 * N); let H_base := edgeGraph (3 * N) T_base
    have hTb_sp : ∀ e ∈ T_base, e ∈ split3EdgeList N (sipserAdjBool φ) := fun e he => by
      rcases List.mem_filter.mp he with ⟨heT, hlt⟩
      rcases List.mem_append.mp (hT_sub.subset heT) with hsp | hl
      · exact hsp
      · rcases (hl_mem e).mp hl with ⟨_, _, rfl⟩; simp only [decide_eq_true_eq] at hlt; omega
    have hHb_sub : H_base ≤ split3Graph N (sipserAdjBool φ) := fun u v huv => by
      rw [edgeGraph_adj] at huv; unfold split3Graph; rw [edgeGraph_adj]
      exact ⟨huv.1, huv.2.elim (fun h => Or.inl (hTb_sp _ h)) (fun h => Or.inr (hTb_sp _ h))⟩
    have hHb_deg : ∀ x : Fin (3 * N), H_base.degree x ≤ 2 := by
      intro x
      have hTb_wf : ∀ e ∈ T_base, e.1 < 3 * N ∧ e.2 < 3 * N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ T_base :=
        fun e he => by
          have h1 := hsp_wf.2 e (hTb_sp e he)
          exact ⟨by omega, h1.2.1, by omega, fun hrev => by
            have h2 := hsp_wf.2 _ (hTb_sp _ hrev); dsimp at h2; omega⟩
      rw [degree_edgeGraph_eq_incCount (3 * N) T_base (hT_nd.filter _) hTb_wf x]
      let B1 := (T_base.filter fun e => decide (e.1 = x.1 ∨ e.2 = x.1)).toFinset
      let B2 := ((dcstLeafEdges N K).filter fun e => decide (e.1 = x.1 ∨ e.2 = x.1)).toFinset
      let B0 := (T.filter fun e => decide (e.1 = x.1 ∨ e.2 = x.1)).toFinset
      have hdisj : Disjoint B1 B2 := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have hlt := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp h1)).1).2
        rcases (hl_mem e).mp (List.mem_filter.mp (List.mem_toFinset.mp h2)).1 with ⟨_, _, rfl⟩
        omega
      have hsub : B1 ∪ B2 ⊆ B0 := by
        intro e he; rcases Finset.mem_union.mp he with h1 | h2
        · rcases List.mem_filter.mp (List.mem_toFinset.mp h1) with ⟨hTb, hinc⟩
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(List.mem_filter.mp hTb).1, hinc⟩)
        · rcases List.mem_filter.mp (List.mem_toFinset.mp h2) with ⟨hl, hinc⟩
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hleaf_in_T e hl, hinc⟩)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj,
        List.toFinset_card_of_nodup ((hT_nd.filter _).filter _),
        List.toFinset_card_of_nodup (hl_nd.filter _),
        List.toFinset_card_of_nodup (hT_nd.filter _)] at hc
      change incCount T_base x.1 + incCount (dcstLeafEdges N K) x.1 ≤ incCount T x.1 at hc
      have hbx := hl_base x.1 x.2; have hTx := hT_inc x.1 (by have := x.2; omega); omega
    have hHb_conn : H_base.Connected := by
      have : Nonempty (Fin (3 * N)) := ⟨⟨0, by omega⟩⟩; refine ⟨fun x y => ?_⟩
      have hxM : x.1 < 3 * N * (K - 1) := by have := x.2; omega
      have hyM : y.1 < 3 * N * (K - 1) := by have := y.2; omega
      obtain ⟨w, hw⟩ := (hT_conn.preconnected ⟨x.1, hxM⟩ ⟨y.1, hyM⟩).exists_isPath
      have hall_lt : ∀ v ∈ w.support, v.1 < 3 * N := by
        intro v hv; by_contra hge; have hpos_v : 3 * N ≤ v.1 := Nat.le_of_not_lt hge
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp hv
        have hk_ne0 : k.1 ≠ 0 := fun h0 => by
          have hk0 : k = ⟨0, by omega⟩ := Fin.ext h0
          have hv0 : v = w.support.head (SimpleGraph.Walk.support_ne_nil w) := by
            rw [← hk, hk0, List.head_eq_getElem_zero, List.get_eq_getElem]
          rw [SimpleGraph.Walk.head_support] at hv0; have := congrArg Fin.val hv0; dsimp at this; have := x.2; omega
        have hk_nel : k.1 ≠ w.support.length - 1 := fun hl => by
          have hkl : k = ⟨w.support.length - 1, by omega⟩ := Fin.ext hl
          have hvl : v = w.support.getLast (SimpleGraph.Walk.support_ne_nil w) := by
            rw [← hk, hkl, List.getLast_eq_getElem, List.get_eq_getElem]
          rw [SimpleGraph.Walk.getLast_support] at hvl
          have := congrArg Fin.val hvl; dsimp at this; have := y.2; omega
        have hch := walk_support_isChain w; have hk_lt : k.1 + 1 < w.support.length := by have := k.2; omega
        let a := w.support.get ⟨k.1 - 1, by omega⟩; let b := w.support.get ⟨k.1 + 1, hk_lt⟩
        have ha_adj : H_T.Adj v a := by
          have h1 := isChain_get_step hch (k.1 - 1) (by omega)
          have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin w.support.length) = k := Fin.ext (by dsimp; omega)
          rw [hidx, hk] at h1; exact h1.symm
        have hb_adj : H_T.Adj v b := by have h1 := isChain_get_step hch k.1 hk_lt; rwa [hk] at h1
        have hdeg_v1 : H_T.degree v ≤ 1 := by
          have hTwf : ∀ e ∈ T, e.1 < 3 * N * (K - 1) ∧ e.2 < 3 * N * (K - 1) ∧
              e.1 ≠ e.2 ∧ (e.2, e.1) ∉ T := fun e he => by
            have := hwf_all.2.2 e (hT_sub.subset he)
            exact ⟨this.1, this.2.1, this.2.2.1, fun h => this.2.2.2 (hT_sub.subset h)⟩
          have hdeg_eq : H_T.degree v = incCount T v.1 :=
            degree_edgeGraph_eq_incCount (3 * N * (K - 1)) T hT_nd hTwf v
          rw [hdeg_eq]
          have hinc_le : incCount T v.1 ≤ incCount (reduce3SATToDCSTFixedK K φ).2 v.1 := (hT_sub.filter _).length_le
          have hsp0 : incCount (split3EdgeList N (sipserAdjBool φ)) v.1 = 0 := by
            unfold incCount; rw [List.filter_eq_nil_iff.mpr fun e he => by
              have := hsp_wf.2 e he; simp; omega]; rfl
          have hhost : incCount (reduce3SATToDCSTFixedK K φ).2 v.1 = 1 := by
            unfold reduce3SATToDCSTFixedK incCount; rw [List.filter_append, List.length_append]
            change incCount (split3EdgeList N (sipserAdjBool φ)) v.1 + incCount (dcstLeafEdges N K) v.1 = 1
            rw [hsp0, hl_leaf v.1 hpos_v v.2]
          omega
        have hab : a = b := Finset.card_le_one.mp hdeg_v1 a
          (by rw [SimpleGraph.mem_neighborFinset]; exact ha_adj)
          b (by rw [SimpleGraph.mem_neighborFinset]; exact hb_adj)
        have hinj : Function.Injective w.support.get := List.nodup_iff_injective_get.mp hw.support_nodup
        have := congrArg Fin.val (hinj hab); dsimp at this; omega
      have hlift : ∀ {u₁ u₂ : Fin (3 * N * (K - 1))} (p : H_T.Walk u₁ u₂)
          (hlt : ∀ v ∈ p.support, v.1 < 3 * N),
          H_base.Reachable ⟨u₁.1, hlt u₁ p.start_mem_support⟩
            ⟨u₂.1, hlt u₂ p.end_mem_support⟩ := by
        intro u₁ u₂ p; induction p with
        | nil => intro _; exact SimpleGraph.Reachable.rfl
        | @cons a b c hab rest ih =>
            intro hlt; have ha : a.1 < 3 * N := hlt a List.mem_cons_self
            have hb : b.1 < 3 * N := hlt b (List.mem_cons_of_mem a rest.start_mem_support)
            have hstep : H_base.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
              rw [edgeGraph_adj] at hab ⊢
              refine ⟨fun h => hab.1 (Fin.ext (congrArg (Fin.val : Fin (3 * N) → Nat) h)), ?_⟩
              rcases hab.2 with hm | hm
              · exact Or.inl (List.mem_filter.mpr ⟨hm, decide_eq_true hb⟩)
              · exact Or.inr (List.mem_filter.mpr ⟨hm, decide_eq_true ha⟩)
            exact hstep.reachable.trans (ih fun v hv => hlt v (List.mem_cons_of_mem a hv))
      exact hlift w hall_lt
    have hsrc_sink := sipser_source_sink_deg φ
    have hst : sipserSource φ ≠ sipserSink φ := fun h => by
      have := congrArg Fin.val h; simp [sipserSource, sipserSink] at this
    exact dirHamPath_of_split3_deg2_connected hN hst hsrc_sink.1 hsrc_sink.2 hHb_sub hHb_conn hHb_deg

/-- **Variable-`K` `DEGREE-CONSTRAINED SPANNING TREE` `NP`-Hardness (`satisfiable3SAT_iff_dcstFeasible`):**
`Satisfiable3SAT φ ↔ DegreeConstrainedSpanningTreeFeasible (reduce3SATToDCST φ)` (the `K = 2`
slice), discharging `atlas-lean`'s `DegreeConstrainedSpanningTreeWanted`. -/
theorem satisfiable3SAT_iff_dcstFeasible (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔ DegreeConstrainedSpanningTreeFeasible (reduce3SATToDCST φ) :=
  satisfiable3SAT_iff_dcstFixedKFeasible 2 le_rfl φ

end PNP.SinghLauBoundedDegreeTreeCore
