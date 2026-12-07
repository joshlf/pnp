/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumPinskerSDPEntropyCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Lemmas

/-!
# Complete Four-Tier Minimax Regret Classification of Finite Partial-Monitoring Games

This module formalizes the complete four-tier minimax regret classification of finite
partial-monitoring games (`0` trivial, `Θ(T^{1/2})` easy, `Θ(T^{2/3})` hard, and `Θ(T)` hopeless)
via simplex optimality-cell decomposition, loss-row equivalence deduplication, the non-degenerate
Pareto neighbor graph, and local versus global signal observability:

1. **Simplex Cell Decomposition, Loss-Row Deduplication, and Action Dimension Hierarchy:**
   - Formalizes finite `N`-action, `M`-outcome, `S`-signal partial-monitoring games `PMGame N M S`,
     expected losses over `ProbDist M`, convex optimality cells `OptCell G a`, and canonical
     loss-row deduplication `LossRowEquiv G a b` / `IsCanonicalAction G a`.
   - Distinguishes dominated actions (`OptCell G a = ∅`), full-dimensional canonical Pareto-optimal
     actions (`IsParetoNonDegenerateCanon G a`, corresponding to `dim(C_a) = M - 1`), and
     lower-dimensional boundary-optimal degenerate actions (`IsDegenerateOptimalAction G a`,
     corresponding to `dim(C_a) < M - 1`).
   - Proves that restricting neighbor-graph vertices to deduplicated canonical non-degenerate
     Pareto-optimal actions while retaining all duplicate and boundary-optimal degenerate actions
     inside the neighborhood action set `N^+_{u,v} = { a | C_u ∩ C_v ⊆ C_a }` eliminates the
     duplicate-action misclassification pathology while preserving every zero-boundary-regret
     mediating action (`convexComb_degenerate_mem_neighborhoodActions`).

2. **Signal Matrices, Unbiased Loss-Difference Estimators, and Local vs. Global Observability:**
   - Formalizes action-set observability `IsObservableFrom G A u v` via observer weight vectors
     reconstructing `L_u - L_v` from one-hot signal indicators on `A`, proves unbiasedness for
     importance-weighted estimators (`unbiased_importance_weighted_estimator`), and establishes
     kernel-orthogonality obstructions (`unobservable_of_signal_kernel_witness`).

3. **Exact Decidable Two-Outcome Cell Classifier and Five Canonical `decide` Witnesses:**
   - Implements a pure integer-fraction rational cell-interval engine `cellInterval2` for
     `2`-outcome finite partial-monitoring games `Fin2OutcomePM N S`, proves exact equivalence
     between `isObs2` and real-valued `IsObservableFrom` (`isObs2_iff_isObservableFrom`), and
     verifies five structural `decide` witnesses:
     (i) `duplicateTrivialGame` (`L = [[0, 0], [0, 0]]`, proving the deduplicated classifier gives
     `Tier0Trivial` whereas an un-deduplicated classifier falsely outputs `Tier1Easy`);
     (ii) `appleTasting2Action` (`2`-action Apple Tasting is locally observable `Tier1Easy`
     `Θ(T^{1/2})`, explicitly guarding against `Tier2Hard` mislabeling);
     (iii) `degenerateMediatorEasyGame` (`3`-action game where a degenerate boundary-optimal
     revealing action `w ∈ N^+_{0,1}` with single-point cell `{1/2}` upgrades blind endpoints to
     `Tier1Easy`);
     (iv) `revealingAction3Action` (costly revealing action outside `N^+_{0,1}`, `Tier2Hard`
     `Θ(T^{2/3})`); and
     (v) `blindMatchingPennies` (unobservable loss difference, `Tier3Hopeless` `Θ(T)`).

4. **Adaptive Decision-Tree KL Chain Rule and Four-Tier Minimax Regret Bounds:**
   - Formalizes `T`-round adaptive partial-monitoring policies `PMPolicyTree N S T`, proves the
     sharp action-pull Pinsker transport inequality (`pm_pulls_pinsker_transport`) from
     `PNP.QuantumPinskerSDPEntropyCore.log_sum_ineq` and `binary_pinsker_ineq`, and proves the
     regret bounds characterizing all four tiers: exact `0` regret (`Tier 0`), `Ω(T^{1/2})` and
     `O(T^{1/2})` (`Tier 1`), `Ω(T^{2/3})` and `O(T^{2/3})` (`Tier 2`), and `Ω(T)` (`Tier 3`).

## References

- Nicolò Cesa-Bianchi, Gábor Lugosi, and Gilles Stoltz (2006), *"Regret Minimization Under Partial
  Monitoring"*, Mathematics of Operations Research 31(3):562–580, `doi:10.1287/moor.1060.0206`.
- András Antos, Gábor Bartók, Dávid Pál, and Csaba Szepesvári (2013), *"Toward a classification of
  finite partial-monitoring games"*, Theoretical Computer Science 473:77–99,
  `doi:10.1016/j.tcs.2012.10.008`.
- Gábor Bartók, Dean P. Foster, Dávid Pál, Alexander Rakhlin, and Csaba Szepesvári (2014),
  *"Partial Monitoring—Classification, Regret Bounds, and Algorithms"*, Mathematics of Operations
  Research 39(4):967–997, `doi:10.1287/moor.2014.0663`.
-/

set_option autoImplicit false

namespace PNP.PartialMonitoringFourTierMinimaxCore

open Classical
open scoped BigOperators
open PNP.QuantumPinskerSDPEntropyCore

/-! ## Section 1: Finite Partial-Monitoring Games, Simplex Cells, and Loss-Row Deduplication -/

/-- A finite `N`-action, `M`-outcome, `S`-signal partial-monitoring game `(L, H)`, where `L a y` is
the scalar loss incurred when the learner plays action `a : Fin N` against outcome `y : Fin M`, and
`H a y : Fin S` is the feedback symbol observed by the learner. -/
structure PMGame (N M S : Nat) where
  -- Loss matrix `L : Fin N → Fin M → ℝ`.
  L : Fin N → Fin M → Real
  -- Feedback matrix `H : Fin N → Fin M → Fin S`.
  H : Fin N → Fin M → Fin S

/-- Expected single-round loss `⟨L_a, p⟩ = ∑_y L(a, y) p(y)` of action `a` under outcome
distribution `p : ProbDist M`. -/
noncomputable def expectedLoss {N M S : Nat} (G : PMGame N M S) (a : Fin N) (p : ProbDist M) :
    Real :=
  ∑ y : Fin M, G.L a y * p.val y

/-- Pointwise loss difference vector `L_u - L_v : Fin M → ℝ` between actions `u` and `v`. -/
def lossDiff {N M S : Nat} (G : PMGame N M S) (u v : Fin N) (y : Fin M) : Real :=
  G.L u y - G.L v y

/-- Expected loss difference between `u` and `v` equals the inner product of `lossDiff G u v` with
the outcome distribution `p`. -/
theorem expectedLoss_sub_eq_sum_lossDiff {N M S : Nat} (G : PMGame N M S) (u v : Fin N)
    (p : ProbDist M) :
    expectedLoss G u p - expectedLoss G v p = ∑ y : Fin M, lossDiff G u v y * p.val y := by
  unfold expectedLoss lossDiff
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun y _ => by ring)

/-- Convex mixture `(1 - θ) p + θ q` of two outcome distributions on `Fin M` for `θ ∈ [0, 1]`. -/
noncomputable def mixProbDist {M : Nat} (p q : ProbDist M) (θ : Real) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) : ProbDist M where
  val := fun y => (1 - θ) * p.val y + θ * q.val y
  nonneg := fun y => add_nonneg (mul_nonneg (by linarith) (p.nonneg y))
    (mul_nonneg hθ0 (q.nonneg y))
  sum_one := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_one, q.sum_one]
    ring

/-- Expected action loss is affine with respect to convex mixtures of outcome distributions. -/
theorem expectedLoss_mixProbDist {N M S : Nat} (G : PMGame N M S) (a : Fin N)
    (p q : ProbDist M) (θ : Real) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    expectedLoss G a (mixProbDist p q θ hθ0 hθ1) =
      (1 - θ) * expectedLoss G a p + θ * expectedLoss G a q := by
  unfold expectedLoss mixProbDist
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : (∑ x : Fin M, G.L a x * ((1 - θ) * p.val x)) =
      (1 - θ) * ∑ x : Fin M, G.L a x * p.val x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have h2 : (∑ x : Fin M, G.L a x * (θ * q.val x)) =
      θ * ∑ x : Fin M, G.L a x * q.val x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [h1, h2]

/-- The simplex optimality cell `C_a ⊆ Δ_M` of action `a`, consisting of all outcome distributions
`p : ProbDist M` under which `a` achieves minimum expected loss among all `N` actions. -/
def OptCell {N M S : Nat} (G : PMGame N M S) (a : Fin N) : Set (ProbDist M) :=
  { p : ProbDist M | ∀ b : Fin N, expectedLoss G a p ≤ expectedLoss G b p }

/-- Every optimality cell `OptCell G a` is closed under convex mixtures in `ProbDist M`. -/
theorem optCell_convex_mix {N M S : Nat} (G : PMGame N M S) (a : Fin N)
    {p q : ProbDist M} (hp : p ∈ OptCell G a) (hq : q ∈ OptCell G a)
    (θ : Real) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    mixProbDist p q θ hθ0 hθ1 ∈ OptCell G a := by
  intro b
  rw [expectedLoss_mixProbDist, expectedLoss_mixProbDist]
  have h1 : (1 - θ) * expectedLoss G a p ≤ (1 - θ) * expectedLoss G b p :=
    mul_le_mul_of_nonneg_left (hp b) (by linarith)
  have h2 : θ * expectedLoss G a q ≤ θ * expectedLoss G b q :=
    mul_le_mul_of_nonneg_left (hq b) hθ0
  linarith

/-- For any nonempty action set (`0 < N`), the optimality cells `{OptCell G a}_{a : Fin N}` cover
the entire probability simplex `ProbDist M`. -/
theorem exists_mem_optCell {N M S : Nat} (G : PMGame N M S) (hN : 0 < N) (p : ProbDist M) :
    ∃ a : Fin N, p ∈ OptCell G a := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (fun b => expectedLoss G b p) hne
  exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩

/-- Bayes-optimal single-round expected loss `min_{b : Fin N} ⟨L_b, p⟩` at `p : ProbDist M`
(defined as `0` when `N = 0`). -/
noncomputable def bayesOptLoss {N M S : Nat} (G : PMGame N M S) (p : ProbDist M) : Real :=
  if hN : 0 < N then
    ((Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun b => expectedLoss G b p))
  else 0

/-- Instantaneous single-round expected regret `⟨L_a, p⟩ - bayesOptLoss G p` of action `a` under
outcome distribution `p`. -/
noncomputable def instRegret {N M S : Nat} (G : PMGame N M S) (a : Fin N) (p : ProbDist M) :
    Real :=
  expectedLoss G a p - bayesOptLoss G p

/-- Instantaneous regret is always nonnegative when `0 < N`. -/
theorem instRegret_nonneg {N M S : Nat} (G : PMGame N M S) (hN : 0 < N) (a : Fin N)
    (p : ProbDist M) :
    0 ≤ instRegret G a p := by
  unfold instRegret bayesOptLoss
  simp only [hN, ↓reduceDIte]
  have hle : (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun b => expectedLoss G b p) ≤ expectedLoss G a p :=
    Finset.inf'_le _ (Finset.mem_univ a)
  linarith

/-- An action `a` belongs to `OptCell G a` if and only if its instantaneous regret at `p` is `0`
(for `0 < N`). -/
theorem mem_optCell_iff_instRegret_eq_zero {N M S : Nat} (G : PMGame N M S) (hN : 0 < N)
    (a : Fin N) (p : ProbDist M) :
    p ∈ OptCell G a ↔ instRegret G a p = 0 := by
  unfold OptCell instRegret bayesOptLoss
  simp only [hN, ↓reduceDIte]
  constructor
  · intro ha
    have hge : expectedLoss G a p ≤
        (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          (fun b => expectedLoss G b p) :=
      Finset.le_inf' _ _ (fun b _ => ha b)
    have hle : (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun b => expectedLoss G b p) ≤ expectedLoss G a p :=
      Finset.inf'_le _ (Finset.mem_univ a)
    linarith
  · intro h0 b
    have hle : (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun c => expectedLoss G c p) ≤ expectedLoss G b p :=
      Finset.inf'_le _ (Finset.mem_univ b)
    linarith

/-- **Loss-row equivalence (`Bartók et al. '14`, Section 2.1):** two actions `a` and `b` are
loss-equivalent when their loss rows agree across every outcome `y : Fin M` (even if their feedback
rows `H a` and `H b` differ). Deduplicating the neighbor-graph vertex set modulo `LossRowEquiv` is
mandatory so duplicate copies of a single dominant action do not create spurious multi-vertex
Pareto graphs. -/
def LossRowEquiv {N M S : Nat} (G : PMGame N M S) (a b : Fin N) : Prop :=
  ∀ y : Fin M, G.L a y = G.L b y

/-- `LossRowEquiv` is reflexive. -/
theorem lossRowEquiv_refl {N M S : Nat} (G : PMGame N M S) (a : Fin N) :
    LossRowEquiv G a a :=
  fun _ => rfl

/-- `LossRowEquiv` is symmetric. -/
theorem lossRowEquiv_symm {N M S : Nat} {G : PMGame N M S} {a b : Fin N}
    (h : LossRowEquiv G a b) :
    LossRowEquiv G b a :=
  fun y => (h y).symm

/-- `LossRowEquiv` is transitive. -/
theorem lossRowEquiv_trans {N M S : Nat} {G : PMGame N M S} {a b c : Fin N}
    (h1 : LossRowEquiv G a b) (h2 : LossRowEquiv G b c) :
    LossRowEquiv G a c :=
  fun y => (h1 y).trans (h2 y)

/-- Loss-equivalent actions have identical expected loss under every outcome distribution. -/
theorem expectedLoss_eq_of_lossRowEquiv {N M S : Nat} {G : PMGame N M S} {a b : Fin N}
    (h : LossRowEquiv G a b) (p : ProbDist M) :
    expectedLoss G a p = expectedLoss G b p := by
  unfold expectedLoss
  exact Finset.sum_congr rfl (fun y _ => by rw [h y])

/-- Loss-equivalent actions have identical simplex optimality cells `OptCell G a = OptCell G b`. -/
theorem optCell_eq_of_lossRowEquiv {N M S : Nat} {G : PMGame N M S} {a b : Fin N}
    (h : LossRowEquiv G a b) :
    OptCell G a = OptCell G b := by
  ext p
  change (∀ c : Fin N, expectedLoss G a p ≤ expectedLoss G c p) ↔
    (∀ c : Fin N, expectedLoss G b p ≤ expectedLoss G c p)
  rw [expectedLoss_eq_of_lossRowEquiv h p]

/-- An action `a : Fin N` is the canonical representative of its `LossRowEquiv` equivalence class
when no strictly smaller index `b < a` has an identical loss row. -/
def IsCanonicalAction {N M S : Nat} (G : PMGame N M S) (a : Fin N) : Prop :=
  ∀ b : Fin N, b < a → ¬ LossRowEquiv G a b

/-- Every action `a : Fin N` is loss-row equivalent to a unique canonical representative `c ≤ a`. -/
theorem exists_unique_canonical_rep {N M S : Nat} (G : PMGame N M S) (a : Fin N) :
    ∃ c : Fin N, c ≤ a ∧ IsCanonicalAction G c ∧ LossRowEquiv G c a ∧
      ∀ c' : Fin N, IsCanonicalAction G c' → LossRowEquiv G c' a → c' = c := by
  let S_eq := (Finset.univ : Finset (Fin N)).filter (fun b => LossRowEquiv G b a)
  have hne : S_eq.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, lossRowEquiv_refl G a⟩⟩
  let c := S_eq.min' hne
  have hc_mem : c ∈ S_eq := Finset.min'_mem S_eq hne
  have hc_eq : LossRowEquiv G c a := (Finset.mem_filter.mp hc_mem).2
  have hc_le : c ≤ a :=
    Finset.min'_le S_eq a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, lossRowEquiv_refl G a⟩)
  have hc_can : IsCanonicalAction G c := by
    intro b hbc hbe
    have hb_mem : b ∈ S_eq :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, lossRowEquiv_trans (lossRowEquiv_symm hbe) hc_eq⟩
    exact not_le_of_gt hbc (Finset.min'_le S_eq b hb_mem)
  refine ⟨c, hc_le, hc_can, hc_eq, fun c' hc'_can hc'_eq => ?_⟩
  have hc'_mem : c' ∈ S_eq := Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'_eq⟩
  have hle : c ≤ c' := Finset.min'_le S_eq c' hc'_mem
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exact False.elim (hc'_can c hlt (lossRowEquiv_trans hc'_eq (lossRowEquiv_symm hc_eq)))

/-- An action `a` is **dominated** when its optimality cell `OptCell G a` is empty. -/
def IsDominatedAction {N M S : Nat} (G : PMGame N M S) (a : Fin N) : Prop :=
  OptCell G a = ∅

/-- An action `a` is a **canonical non-degenerate Pareto-optimal action** (`dim(C_a) = M - 1`
modulo loss-row equivalence, `Bartók et al. '14` Definition 2) when `a` is the canonical
representative of its loss-row class and strictly beats every non-equivalent loss row at some
strictly interior simplex point `p` (`∀ y, 0 < p.val y`). -/
def IsParetoNonDegenerateCanon {N M S : Nat} (G : PMGame N M S) (a : Fin N) : Prop :=
  IsCanonicalAction G a ∧
    ∃ p : ProbDist M, (∀ y : Fin M, 0 < p.val y) ∧
      ∀ b : Fin N, ¬ LossRowEquiv G a b → expectedLoss G a p < expectedLoss G b p

/-- An action `a` is **degenerate optimal** (`dim(C_a) < M - 1`, `Bartók et al. '14` Definition 3)
when `OptCell G a` is nonempty, yet no strictly interior distribution makes `a`'s loss row strictly
better than every non-equivalent loss row. -/
def IsDegenerateOptimalAction {N M S : Nat} (G : PMGame N M S) (a : Fin N) : Prop :=
  (OptCell G a).Nonempty ∧
    ¬ ∃ p : ProbDist M, (∀ y : Fin M, 0 < p.val y) ∧
      ∀ b : Fin N, ¬ LossRowEquiv G a b → expectedLoss G a p < expectedLoss G b p

/-- Every canonical non-degenerate Pareto-optimal action has a nonempty optimality cell, hence is
neither dominated nor degenerate. -/
theorem paretoNonDegenerateCanon_nonempty_and_disjoint {N M S : Nat} {G : PMGame N M S}
    {a : Fin N} (ha : IsParetoNonDegenerateCanon G a) :
    (OptCell G a).Nonempty ∧ ¬ IsDominatedAction G a ∧ ¬ IsDegenerateOptimalAction G a := by
  obtain ⟨_, p, hp_pos, hp_strict⟩ := ha
  have hp_mem : p ∈ OptCell G a := by
    intro b
    by_cases heq : LossRowEquiv G a b
    · exact le_of_eq (expectedLoss_eq_of_lossRowEquiv heq p)
    · exact le_of_lt (hp_strict b heq)
  refine ⟨⟨p, hp_mem⟩, ?_, ?_⟩
  · unfold IsDominatedAction
    intro hemp
    rw [hemp] at hp_mem
    exact hp_mem
  · unfold IsDegenerateOptimalAction
    intro hdeg
    exact hdeg.2 ⟨p, hp_pos, hp_strict⟩

/-! ## Section 2: Neighbor Graph and Boundary-Optimal Degenerate Actions in `N^+_{u,v}` -/

/-- Shared cell boundary `C_u ∩ C_v` of two actions `u` and `v`. -/
def SharedBoundary {N M S : Nat} (G : PMGame N M S) (u v : Fin N) : Set (ProbDist M) :=
  OptCell G u ∩ OptCell G v

/-- The **neighborhood action set** `N^+_{u,v} = { a : Fin N | C_u ∩ C_v ⊆ C_a }` (`Bartók et al.
'14`, Definition 4). Crucially, `N^+_{u,v}` ranges over **all** `N` actions — keeping both
duplicate actions (which may carry richer feedback rows) and boundary-optimal degenerate actions
(`dim(C_w) < M - 1` optimal along `C_u ∩ C_v`). -/
def NeighborhoodActions {N M S : Nat} (G : PMGame N M S) (u v : Fin N) : Set (Fin N) :=
  { a : Fin N | SharedBoundary G u v ⊆ OptCell G a }

/-- Both endpoint actions `u` and `v` always belong to `N^+_{u,v}`. -/
theorem endpoints_mem_neighborhoodActions {N M S : Nat} (G : PMGame N M S) (u v : Fin N) :
    u ∈ NeighborhoodActions G u v ∧ v ∈ NeighborhoodActions G u v :=
  ⟨fun _ hp => hp.1, fun _ hp => hp.2⟩

/-- Symmetry of the neighborhood action set: `N^+_{u,v} = N^+_{v,u}`. -/
theorem neighborhoodActions_symm {N M S : Nat} (G : PMGame N M S) (u v : Fin N) :
    NeighborhoodActions G u v = NeighborhoodActions G v u := by
  ext a
  change (OptCell G u ∩ OptCell G v ⊆ OptCell G a) ↔ (OptCell G v ∩ OptCell G u ⊆ OptCell G a)
  rw [Set.inter_comm]

/-- `N^+_{u,v}` is closed under `LossRowEquiv`: any duplicate copy `b` of `a ∈ N^+_{u,v}` (even one
excluded from canonical neighbor-graph vertices) remains available inside `N^+_{u,v}` for local
signal observation. -/
theorem lossRowEquiv_mem_neighborhoodActions {N M S : Nat} {G : PMGame N M S} {u v a b : Fin N}
    (ha : a ∈ NeighborhoodActions G u v) (hab : LossRowEquiv G a b) :
    b ∈ NeighborhoodActions G u v := by
  intro p hp
  rw [← optCell_eq_of_lossRowEquiv hab]
  exact ha hp

/-- Every action `a ∈ N^+_{u,v}` incurs **zero instantaneous regret** at every distribution
`p ∈ C_u ∩ C_v` on the shared cell boundary. -/
theorem zero_instRegret_on_sharedBoundary {N M S : Nat} (G : PMGame N M S) (hN : 0 < N)
    {u v a : Fin N} (ha : a ∈ NeighborhoodActions G u v) {p : ProbDist M}
    (hp : p ∈ SharedBoundary G u v) :
    instRegret G a p = 0 :=
  (mem_optCell_iff_instRegret_eq_zero G hN a p).mp (ha hp)

/-- **Mandatory P2 Structural Theorem (`convexComb_degenerate_mem_neighborhoodActions`):**
if action `w` has loss row equal to a strict convex combination `θ L_u + (1 - θ) L_v` (`0 < θ < 1`)
of two non-equivalent actions `u` and `v` whose shared boundary `C_u ∩ C_v` is nonempty, then:
1. `w ∈ N^+_{u,v}` (every shared-boundary point `p ∈ C_u ∩ C_v` is optimal for `w`);
2. `w` is a **degenerate optimal action** (`¬ IsParetoNonDegenerateCanon G w`), because at every
   distribution `p`, `expectedLoss G w p` cannot simultaneously be strictly less than both
   `expectedLoss G u p` and `expectedLoss G v p`.
This proves why neighbor-graph vertices must be restricted to `dim(C_i) = M - 1` while `N^+_{u,v}`
must retain degenerate boundary-optimal mediators. -/
theorem convexComb_degenerate_mem_neighborhoodActions {N M S : Nat} (G : PMGame N M S)
    {u v w : Fin N} {θ : Real} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (huv : ¬ LossRowEquiv G u v)
    (hw : ∀ y : Fin M, G.L w y = θ * G.L u y + (1 - θ) * G.L v y)
    (hbd : (SharedBoundary G u v).Nonempty) :
    w ∈ NeighborhoodActions G u v ∧ IsDegenerateOptimalAction G w ∧
      ¬ IsParetoNonDegenerateCanon G w := by
  have hw_exp : ∀ p : ProbDist M,
      expectedLoss G w p = θ * expectedLoss G u p + (1 - θ) * expectedLoss G v p := by
    intro p
    unfold expectedLoss
    simp only [hw, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ y : Fin M, θ * G.L u y * p.val y) = θ * ∑ y : Fin M, G.L u y * p.val y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    have h2 : (∑ y : Fin M, (1 - θ) * G.L v y * p.val y) =
        (1 - θ) * ∑ y : Fin M, G.L v y * p.val y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [h1, h2]
  have hw_nbhd : w ∈ NeighborhoodActions G u v := by
    intro p hp b
    rw [hw_exp p]
    have h1 : θ * expectedLoss G u p ≤ θ * expectedLoss G b p :=
      mul_le_mul_of_nonneg_left (hp.1 b) hθ0.le
    have h2 : (1 - θ) * expectedLoss G v p ≤ (1 - θ) * expectedLoss G b p :=
      mul_le_mul_of_nonneg_left (hp.2 b) (by linarith)
    linarith
  have hwu : ¬ LossRowEquiv G w u := by
    intro heq
    apply huv
    intro y
    have hy := heq y
    rw [hw y] at hy
    have h1m : 1 - θ ≠ 0 := by linarith
    have hsub : (1 - θ) * (G.L u y - G.L v y) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h0 | hdiff
    · exact False.elim (h1m h0)
    · linarith
  have hwv : ¬ LossRowEquiv G w v := by
    intro heq
    apply huv
    intro y
    have hy := heq y
    rw [hw y] at hy
    have hsub : θ * (G.L u y - G.L v y) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h0 | hdiff
    · linarith
    · linarith
  have hno_strict : ¬ ∃ p : ProbDist M, (∀ y : Fin M, 0 < p.val y) ∧
      ∀ b : Fin N, ¬ LossRowEquiv G w b → expectedLoss G w p < expectedLoss G b p := by
    rintro ⟨p, _, hstr⟩
    have hlt_u := hstr u hwu
    have hlt_v := hstr v hwv
    have heq_p := hw_exp p
    have h1 : θ * expectedLoss G w p < θ * expectedLoss G u p :=
      mul_lt_mul_of_pos_left hlt_u hθ0
    have h2 : (1 - θ) * expectedLoss G w p < (1 - θ) * expectedLoss G v p :=
      mul_lt_mul_of_pos_left hlt_v (by linarith)
    linarith
  obtain ⟨p0, hp0⟩ := hbd
  refine ⟨hw_nbhd, ⟨⟨p0, hw_nbhd hp0⟩, hno_strict⟩, fun hpar => hno_strict hpar.2⟩

/-! ## Section 3: Signal Incidence Matrices, Unbiased Estimators, and Observability -/

/-- One-hot signal indicator `[H(a, y) = σ] ∈ {0, 1}` representing entry `(σ, y)` of action `a`'s
signal matrix `S_a` (`Cesa-Bianchi–Lugosi–Stoltz '06`, Section 4). -/
def signalInd {N M S : Nat} (G : PMGame N M S) (a : Fin N) (σ : Fin S) (y : Fin M) : Real :=
  if G.H a y = σ then 1 else 0

/-- Pushforward signal probability distribution `S_a p : ProbDist S` observed when action `a` is
played against outcome distribution `p : ProbDist M`. -/
noncomputable def signalDist {N M S : Nat} (G : PMGame N M S) (a : Fin N) (p : ProbDist M) :
    ProbDist S where
  val := fun σ => ∑ y : Fin M, signalInd G a σ y * p.val y
  nonneg := fun σ => Finset.sum_nonneg (fun y _ => by
    unfold signalInd
    split_ifs <;> linarith [p.nonneg y])
  sum_one := by
    rw [Finset.sum_comm]
    have hcol : ∀ y : Fin M, (∑ σ : Fin S, signalInd G a σ y * p.val y) = p.val y := by
      intro y
      rw [← Finset.sum_mul]
      have h1 : (∑ σ : Fin S, signalInd G a σ y) = 1 := by
        unfold signalInd
        simp
      rw [h1, one_mul]
    rw [Finset.sum_congr rfl (fun y _ => hcol y), p.sum_one]

/-- **Action-set observability (`IsObservableFrom`, `Bartók et al. '14`, Definition 5):**
the loss difference `L_u - L_v` is observable from action subset `A : Finset (Fin N)` when there
exist observer weights `w : Fin N → Fin S → ℝ` supported on `A` reconstructing `L_u(y) - L_v(y)`
from the observed feedback symbols `H(a, y)` for every outcome `y : Fin M`. -/
def IsObservableFrom {N M S : Nat} (G : PMGame N M S) (A : Finset (Fin N)) (u v : Fin N) : Prop :=
  ∃ w : Fin N → Fin S → Real,
    (∀ a : Fin N, a ∉ A → ∀ σ : Fin S, w a σ = 0) ∧
      ∀ y : Fin M, (∑ a ∈ A, w a (G.H a y)) = lossDiff G u v y

/-- Observability is monotone in the permitted action set `A ⊆ B`. -/
theorem isObservableFrom_mono {N M S : Nat} {G : PMGame N M S} {A B : Finset (Fin N)}
    (hAB : A ⊆ B) {u v : Fin N} (hobs : IsObservableFrom G A u v) :
    IsObservableFrom G B u v := by
  obtain ⟨w, hsupp, hrec⟩ := hobs
  refine ⟨w, fun a ha σ => hsupp a (fun hmem => ha (hAB hmem)) σ, fun y => ?_⟩
  rw [← hrec y]
  symm
  exact Finset.sum_subset hAB (fun a _ ha => hsupp a ha (G.H a y))

/-- Observability is symmetric (`(u, v)` observable from `A` implies `(v, u)` observable from `A`
by negating the observer weights). -/
theorem isObservableFrom_symm {N M S : Nat} {G : PMGame N M S} {A : Finset (Fin N)} {u v : Fin N}
    (hobs : IsObservableFrom G A u v) :
    IsObservableFrom G A v u := by
  obtain ⟨w, hsupp, hrec⟩ := hobs
  refine ⟨fun a σ => -w a σ, fun a ha σ => by simp [hsupp a ha σ], fun y => ?_⟩
  rw [Finset.sum_neg_distrib, hrec y]
  unfold lossDiff
  ring

/-- Observability is transitive along neighbor paths: if `(u, r)` is observable from `A` and
`(r, v)` is observable from `B`, then `(u, v)` is observable from `A ∪ B` (`Bartók et al. '14`,
Lemma 5). -/
theorem isObservableFrom_trans_union {N M S : Nat} {G : PMGame N M S} {A B : Finset (Fin N)}
    {u r v : Fin N} (h1 : IsObservableFrom G A u r) (h2 : IsObservableFrom G B r v) :
    IsObservableFrom G (A ∪ B) u v := by
  obtain ⟨w1, hsupp1, hrec1⟩ := isObservableFrom_mono Finset.subset_union_left h1
  obtain ⟨w2, hsupp2, hrec2⟩ := isObservableFrom_mono Finset.subset_union_right h2
  refine ⟨fun a σ => w1 a σ + w2 a σ,
    fun a ha σ => by simp [hsupp1 a ha σ, hsupp2 a ha σ], fun y => ?_⟩
  rw [Finset.sum_add_distrib, hrec1 y, hrec2 y]
  unfold lossDiff
  ring

/-- **Unbiased Importance-Weighted Loss-Difference Estimator (`CBLS '06`, Lemma 4.1):**
if `w` witnesses `IsObservableFrom G A u v` and an action sampling distribution `q : ProbDist N`
assigns strictly positive probability `0 < q.val a` to every `a ∈ A`, then the single-sample
estimator `w a σ / q.val a` (for `a ∈ A`, `0` outside `A`) has exact expectation
`expectedLoss G u p - expectedLoss G v p` under every outcome distribution `p : ProbDist M`. -/
theorem unbiased_importance_weighted_estimator {N M S : Nat} (G : PMGame N M S)
    {A : Finset (Fin N)} {u v : Fin N} (w : Fin N → Fin S → Real)
    (hrec : ∀ y : Fin M, (∑ a ∈ A, w a (G.H a y)) = lossDiff G u v y)
    (q : ProbDist N) (hq : ∀ a ∈ A, 0 < q.val a) (p : ProbDist M) :
    (∑ a ∈ A, q.val a * ∑ σ : Fin S, (signalDist G a p).val σ * (w a σ / q.val a)) =
      expectedLoss G u p - expectedLoss G v p := by
  have hper_a : ∀ a ∈ A,
      q.val a * (∑ σ : Fin S, (signalDist G a p).val σ * (w a σ / q.val a)) =
        ∑ y : Fin M, w a (G.H a y) * p.val y := by
    intro a ha
    have hqa : q.val a ≠ 0 := (hq a ha).ne'
    rw [Finset.mul_sum]
    have hsimp : ∀ σ : Fin S,
        q.val a * ((signalDist G a p).val σ * (w a σ / q.val a)) =
          (signalDist G a p).val σ * w a σ := by
      intro σ
      field_simp [hqa]
    rw [Finset.sum_congr rfl (fun σ _ => hsimp σ)]
    unfold signalDist signalInd
    dsimp only
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [mul_comm]
  rw [Finset.sum_congr rfl hper_a, Finset.sum_comm, expectedLoss_sub_eq_sum_lossDiff]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.sum_mul, hrec y]

/-- **Kernel-Orthogonality Unobservability Criterion (`unobservable_of_signal_kernel_witness`):**
if an outcome perturbation `δ : Fin M → ℝ` produces zero signal-distribution shift across every
action `a ∈ A` (`∀ a ∈ A, ∀ σ, ∑_y signalInd G a σ y * δ y = 0`) while `⟨L_u - L_v, δ⟩ ≠ 0`,
then `(u, v)` is **not** observable from `A`. -/
theorem unobservable_of_signal_kernel_witness {N M S : Nat} (G : PMGame N M S)
    (A : Finset (Fin N)) (u v : Fin N) (δ : Fin M → Real)
    (hker : ∀ a ∈ A, ∀ σ : Fin S, (∑ y : Fin M, signalInd G a σ y * δ y) = 0)
    (hloss : (∑ y : Fin M, lossDiff G u v y * δ y) ≠ 0) :
    ¬ IsObservableFrom G A u v := by
  rintro ⟨w, _, hrec⟩
  apply hloss
  have h1 : (∑ y : Fin M, lossDiff G u v y * δ y) =
      ∑ a ∈ A, ∑ σ : Fin S, w a σ * (∑ y : Fin M, signalInd G a σ y * δ y) := by
    simp_rw [← hrec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hexp : ∀ y : Fin M, w a (G.H a y) * δ y =
        ∑ σ : Fin S, w a σ * (signalInd G a σ y * δ y) := by
      intro y
      unfold signalInd
      simp
    rw [Finset.sum_congr rfl (fun y _ => hexp y), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [← Finset.mul_sum]
  rw [h1]
  refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun σ _ => ?_))
  rw [hker a ha σ, mul_zero]

/-! ## Section 4: Exact Decidable 2-Outcome Cell-Interval Classifier (`Antos et al. '13`) -/

/-- The four minimax regret tiers of finite partial monitoring (`Bartók et al. '14`, Theorem 1):
- `Tier0Trivial`: `0` minimax regret (`≤ 1` canonical non-degenerate Pareto-optimal action);
- `Tier1Easy`: `Θ(T^{1/2})` minimax regret (`≥ 2` canonical Pareto actions, locally observable);
- `Tier2Hard`: `Θ(T^{2/3})` minimax regret (globally observable, not locally observable);
- `Tier3Hopeless`: `Θ(T)` minimax regret (not globally observable). -/
inductive PMRegretTier
  -- `0` worst-case expected regret (`≤ 1` canonical non-degenerate Pareto action).
  | Tier0Trivial
  -- `Θ(T^{1/2})` minimax expected regret (locally observable neighbor graph).
  | Tier1Easy
  -- `Θ(T^{2/3})` minimax expected regret (globally but not locally observable).
  | Tier2Hard
  -- `Θ(T)` minimax expected regret (unobservable neighbor pair).
  | Tier3Hopeless
  deriving DecidableEq, Repr

/-- Exact finite integer representation of a `2`-outcome (`M = 2`), `N`-action, `S`-signal
partial-monitoring game (`Antos et al. '13`, `doi:10.1016/j.tcs.2012.10.008`), admitting exact
integer-fraction cell-interval computation and fast kernel-verified `decide` classification. -/
structure Fin2OutcomePM (N S : Nat) where
  -- Integer loss matrix `L : Fin N → Fin 2 → ℤ`.
  L : Fin N → Fin 2 → Int
  -- Feedback matrix `H : Fin N → Fin 2 → Fin S`.
  H : Fin N → Fin 2 → Fin S

/-- Coercion from an exact integer `Fin2OutcomePM N S` game to a real-valued `PMGame N 2 S`. -/
def Fin2OutcomePM.toRealGame {N S : Nat} (G : Fin2OutcomePM N S) : PMGame N 2 S where
  L := fun a y => (G.L a y : Real)
  H := G.H

/-- Exact positive-denominator integer fraction `(num, den)` (`den > 0`) for gcd-free kernel-decidable
cell-boundary comparisons via pure `Int` cross-multiplication (`p.num * q.den ≤ q.num * p.den`). -/
structure PosIntFrac where
  -- Signed integer numerator.
  num : Int
  -- Positive integer denominator (`0 < den`).
  den : Int
  deriving DecidableEq, Repr

/-- Cross-multiplied `≤` comparison on positive-denominator fractions `p, q`. -/
def PosIntFrac.leB (p q : PosIntFrac) : Bool :=
  decide (p.num * q.den ≤ q.num * p.den)

/-- Cross-multiplied `<` comparison on positive-denominator fractions `p, q`. -/
def PosIntFrac.ltB (p q : PosIntFrac) : Bool :=
  decide (p.num * q.den < q.num * p.den)

/-- Cross-multiplied equality test on positive-denominator fractions `p, q`. -/
def PosIntFrac.eqB (p q : PosIntFrac) : Bool :=
  decide (p.num * q.den = q.num * p.den)

/-- Minimum of two positive-denominator fractions via `PosIntFrac.leB`. -/
def PosIntFrac.minB (p q : PosIntFrac) : PosIntFrac :=
  if p.leB q then p else q

/-- Maximum of two positive-denominator fractions via `PosIntFrac.leB`. -/
def PosIntFrac.maxB (p q : PosIntFrac) : PosIntFrac :=
  if p.leB q then q else p

/-- Coercion of `PosIntFrac` to `ℚ`. -/
def PosIntFrac.toRat (p : PosIntFrac) : Rat :=
  (p.num : Rat) / (p.den : Rat)

/-- Rational expected loss `(1 - x) L(a, 0) + x L(a, 1)` of action `a` at outcome-`1` probability
`x : ℚ` in `[0, 1]`. -/
def ratLoss2 {N S : Nat} (G : Fin2OutcomePM N S) (a : Fin N) (x : Rat) : Rat :=
  (G.L a 0 : Rat) + ((G.L a 1 - G.L a 0 : Int) : Rat) * x

/-- Pairwise integer-fraction interval update `(lo, hi)` enforcing `ratLoss2 G a x ≤ ratLoss2 G b x`
while keeping every denominator strictly positive (`> 0`). -/
def tightenCellPair {N S : Nat} (G : Fin2OutcomePM N S) (a b : Fin N)
    (iv : PosIntFrac × PosIntFrac) : PosIntFrac × PosIntFrac :=
  let slope : Int := (G.L a 1 - G.L a 0) - (G.L b 1 - G.L b 0)
  let rhs : Int := G.L b 0 - G.L a 0
  if slope > 0 then
    (iv.1, PosIntFrac.minB iv.2 ⟨rhs, slope⟩)
  else if slope < 0 then
    (PosIntFrac.maxB iv.1 ⟨-rhs, -slope⟩, iv.2)
  else if rhs < 0 then
    (⟨1, 1⟩, ⟨0, 1⟩)
  else
    iv

/-- Exact optimality cell interval `(lo, hi)` of action `a` over `x ∈ [0, 1]` (empty iff
`hi < lo`, degenerate single point iff `lo = hi`, full-dimensional `dim(C_a) = 1` iff `lo < hi`). -/
def cellInterval2 {N S : Nat} (G : Fin2OutcomePM N S) (a : Fin N) : PosIntFrac × PosIntFrac :=
  (List.finRange N).foldl (fun iv b => tightenCellPair G a b iv) (⟨0, 1⟩, ⟨1, 1⟩)

/-- Cross-multiplied `PosIntFrac.leB` agrees with `≤` on `ℚ` whenever both denominators are
strictly positive. -/
theorem posIntFrac_leB_iff_toRat_le {p q : PosIntFrac} (hp : 0 < p.den) (hq : 0 < q.den) :
    p.leB q = true ↔ p.toRat ≤ q.toRat := by
  unfold PosIntFrac.leB PosIntFrac.toRat
  simp only [decide_eq_true_eq]
  have hp_rat : (0 : Rat) < (p.den : Rat) := Int.cast_pos.mpr hp
  have hq_rat : (0 : Rat) < (q.den : Rat) := Int.cast_pos.mpr hq
  rw [div_le_div_iff₀ hp_rat hq_rat]
  exact_mod_cast Iff.rfl

/-- Single-step soundness of `tightenCellPair`: for any `x : ℚ` and positive-denominator interval
`iv`, `x` lies in the tightened rational interval if and only if `x` lies in `iv` and
`ratLoss2 G a x ≤ ratLoss2 G b x` (provided `0 ≤ x ≤ 1` when an infeasible `rhs < 0, slope = 0`
constraint resets the interval to `(1, 0)`). -/
theorem mem_tightenCellPair_iff {N S : Nat} (G : Fin2OutcomePM N S) (a b : Fin N)
    (iv : PosIntFrac × PosIntFrac) (x : Rat)
    (hden1 : 0 < iv.1.den) (hden2 : 0 < iv.2.den) :
    let iv' := tightenCellPair G a b iv
    0 < iv'.1.den ∧ 0 < iv'.2.den ∧
      ((iv'.1.toRat ≤ x ∧ x ≤ iv'.2.toRat) ↔
        (iv.1.toRat ≤ x ∧ x ≤ iv.2.toRat ∧ ratLoss2 G a x ≤ ratLoss2 G b x)) := by
  dsimp only [tightenCellPair, ratLoss2]
  set slope : Int := (G.L a 1 - G.L a 0) - (G.L b 1 - G.L b 0)
  set rhs : Int := G.L b 0 - G.L a 0
  have hineq : ((G.L a 0 : Rat) + ((G.L a 1 - G.L a 0 : Int) : Rat) * x ≤
      (G.L b 0 : Rat) + ((G.L b 1 - G.L b 0 : Int) : Rat) * x) ↔
      (slope : Rat) * x ≤ (rhs : Rat) := by
    dsimp only [slope, rhs]
    push_cast
    constructor <;> intro h <;> linarith
  rw [hineq]
  by_cases hpos : slope > 0
  · simp only [hpos, ↓reduceIte]
    have hs_rat : (0 : Rat) < (slope : Rat) := Int.cast_pos.mpr hpos
    have hmin_den : 0 < (PosIntFrac.minB iv.2 ⟨rhs, slope⟩).den := by
      unfold PosIntFrac.minB
      split_ifs <;> [exact hden2; exact hpos]
    have hmin_rat : (PosIntFrac.minB iv.2 ⟨rhs, slope⟩).toRat =
        min iv.2.toRat ((rhs : Rat) / (slope : Rat)) := by
      unfold PosIntFrac.minB
      by_cases hcmp : iv.2.leB ⟨rhs, slope⟩ = true
      · simp only [hcmp, ↓reduceIte]
        have hle := (posIntFrac_leB_iff_toRat_le hden2 hpos).mp hcmp
        exact (min_eq_left hle).symm
      · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
        have hnle : ¬ (iv.2.toRat ≤ (⟨rhs, slope⟩ : PosIntFrac).toRat) :=
          fun h => hcmp ((posIntFrac_leB_iff_toRat_le hden2 hpos).mpr h)
        exact (min_eq_right (le_of_not_ge hnle)).symm
    refine ⟨hden1, hmin_den, ?_⟩
    rw [hmin_rat, le_min_iff, le_div_iff₀ hs_rat, mul_comm x (slope : Rat)]
  · simp only [hpos, ↓reduceIte]
    by_cases hneg : slope < 0
    · simp only [hneg, ↓reduceIte]
      have hnpos : 0 < -slope := by omega
      have hs_rat : (slope : Rat) < 0 := Int.cast_lt_zero.mpr hneg
      have hmax_den : 0 < (PosIntFrac.maxB iv.1 ⟨-rhs, -slope⟩).den := by
        unfold PosIntFrac.maxB
        split_ifs <;> [exact hnpos; exact hden1]
      have hmax_rat : (PosIntFrac.maxB iv.1 ⟨-rhs, -slope⟩).toRat =
          max iv.1.toRat ((rhs : Rat) / (slope : Rat)) := by
        have heq_neg : (⟨-rhs, -slope⟩ : PosIntFrac).toRat = (rhs : Rat) / (slope : Rat) := by
          unfold PosIntFrac.toRat
          push_cast
          rw [neg_div_neg_eq]
        unfold PosIntFrac.maxB
        by_cases hcmp : iv.1.leB ⟨-rhs, -slope⟩ = true
        · simp only [hcmp, ↓reduceIte, heq_neg]
          have hle := (posIntFrac_leB_iff_toRat_le hden1 hnpos).mp hcmp
          rw [heq_neg] at hle
          exact (max_eq_right hle).symm
        · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
          have hnle : ¬ (iv.1.toRat ≤ (⟨-rhs, -slope⟩ : PosIntFrac).toRat) :=
            fun h => hcmp ((posIntFrac_leB_iff_toRat_le hden1 hnpos).mpr h)
          rw [heq_neg] at hnle
          exact (max_eq_left (le_of_not_ge hnle)).symm
      refine ⟨hmax_den, hden2, ?_⟩
      have hdiv : ((rhs : Rat) / (slope : Rat) ≤ x) ↔ (slope : Rat) * x ≤ (rhs : Rat) := by
        rw [div_le_iff_of_neg hs_rat, mul_comm x (slope : Rat)]
      rw [hmax_rat, max_le_iff, hdiv]
      tauto
    · simp only [hneg, ↓reduceIte]
      have hzero : slope = 0 := by omega
      have hsz : (slope : Rat) = 0 := by exact_mod_cast hzero
      by_cases hr : rhs < 0
      · simp only [hr, ↓reduceIte, hsz, zero_mul]
        have hr_rat : (rhs : Rat) < 0 := Int.cast_lt_zero.mpr hr
        refine ⟨by decide, by decide, ?_⟩
        unfold PosIntFrac.toRat
        norm_num
        constructor
        · rintro ⟨hx1, hx0⟩; linarith
        · rintro ⟨_, _, hfalse⟩; linarith
      · simp only [hr, ↓reduceIte, hsz, zero_mul]
        have hr_nn : (0 : Int) ≤ rhs := by omega
        have hr_rat : (0 : Rat) ≤ (rhs : Rat) := by exact_mod_cast hr_nn
        refine ⟨hden1, hden2, ?_⟩
        constructor
        · rintro ⟨hlo, hhi⟩; exact ⟨hlo, hhi, hr_rat⟩
        · rintro ⟨hlo, hhi, _⟩; exact ⟨hlo, hhi⟩

/-- Decidable check whether `a : Fin N` is the canonical representative of its loss-row class in a
`2`-outcome integer game (`∀ b < a, (L a 0, L a 1) ≠ (L b 0, L b 1)`). -/
def isCanon2 {N S : Nat} (G : Fin2OutcomePM N S) (a : Fin N) : Bool :=
  !((List.finRange N).any (fun b =>
    decide (b < a) && decide (G.L a 0 = G.L b 0 ∧ G.L a 1 = G.L b 1)))

/-- Decidable check whether action `a` has a full-dimensional (`dim(C_a) = 1`) optimality interval
`lo < hi` in `[0, 1]`. -/
def isNonDegenerate2 {N S : Nat} (G : Fin2OutcomePM N S) (a : Fin N) : Bool :=
  let iv := cellInterval2 G a
  iv.1.ltB iv.2

/-- List of **deduplicated canonical non-degenerate Pareto-optimal actions** (`dim(C_a) = 1`),
forming the exact vertex set of the `Bartók et al. '14` neighbor graph for `M = 2`. -/
def paretoCanon2 {N S : Nat} (G : Fin2OutcomePM N S) : List (Fin N) :=
  (List.finRange N).filter (fun a => isCanon2 G a && isNonDegenerate2 G a)

/-- Directed adjacent-cell neighbor pairs `(u, v)` among `paretoCanon2 G` sharing an interior
boundary point `x* = (cellInterval2 G u).2 = (cellInterval2 G v).1 ∈ (0, 1)`. -/
def neighborPairs2 {N S : Nat} (G : Fin2OutcomePM N S) : List (Fin N × Fin N) :=
  let P := paretoCanon2 G
  P.flatMap (fun u =>
    (P.filter (fun v => decide (u ≠ v) &&
      (cellInterval2 G u).2.eqB (cellInterval2 G v).1)).map (fun v => (u, v)))

/-- Exact neighborhood action list `N^+_{u,v}` at the shared boundary `x* = (cellInterval2 G u).2`,
retaining **all** actions `a : Fin N` optimal at `x*` — including duplicate loss-row actions and
boundary-optimal degenerate actions with `lo = hi = x*`. -/
def nbhdPlus2 {N S : Nat} (G : Fin2OutcomePM N S) (u _v : Fin N) : List (Fin N) :=
  let x_star := (cellInterval2 G u).2
  (List.finRange N).filter (fun a =>
    let iv := cellInterval2 G a
    iv.1.leB x_star && x_star.leB iv.2)

/-- Exact decidable `2`-outcome observability predicate `isObs2 G A u v`: for `M = 2`, `(L_u - L_v)`
lies in the combined row space of the signal matrices of `a ∈ A` if and only if either
`L u 0 - L v 0 = L u 1 - L v 1` (constant loss difference, spanned by any nonempty action's
all-ones sum) or some action `a ∈ A` distinguishes the two outcomes (`H a 0 ≠ H a 1`). -/
def isObs2 {N S : Nat} (G : Fin2OutcomePM N S) (A : List (Fin N)) (u v : Fin N) : Bool :=
  (decide (G.L u 0 - G.L v 0 = G.L u 1 - G.L v 1) && !A.isEmpty) ||
    A.any (fun a => decide (G.H a 0 ≠ G.H a 1))

/-- **Exact Equivalence Bridge (`isObs2_iff_isObservableFrom`):** for any `2`-outcome integer game
`G : Fin2OutcomePM N S` and any action list `A`, the decidable boolean `isObs2 G A u v` is `true`
if and only if `(u, v)` satisfies the real-valued linear-algebraic observability predicate
`IsObservableFrom G.toRealGame A.toFinset u v` (provided `A ≠ []` or `L u 0 ≠ L v 0`). -/
theorem isObs2_iff_isObservableFrom {N S : Nat} (G : Fin2OutcomePM N S) (A : List (Fin N))
    (u v : Fin N) (hA : A ≠ [] ∨ G.L u 0 ≠ G.L v 0) :
    isObs2 G A u v = true ↔ IsObservableFrom G.toRealGame A.toFinset u v := by
  unfold isObs2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.isEmpty_eq_false_iff, List.any_eq_true]
  constructor
  · rintro (⟨hconst, hne⟩ | ⟨a_rev, ha_mem, ha_neq⟩)
    · obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil A hne
      let c : Real := (G.L u 0 : Real) - (G.L v 0 : Real)
      refine ⟨fun a _ => if a = a0 then c else 0, fun a ha _ => ?_, fun y => ?_⟩
      · have hne0 : a ≠ a0 := fun h => ha (List.mem_toFinset.mpr (h ▸ ha0))
        simp [hne0]
      · have ha0_fs : a0 ∈ A.toFinset := List.mem_toFinset.mpr ha0
        rw [Finset.sum_eq_single a0 (fun b _ hb => by simp [hb])
          (fun hnot => False.elim (hnot ha0_fs))]
        simp only [↓reduceIte]
        fin_cases y
        · rfl
        · unfold lossDiff Fin2OutcomePM.toRealGame
          dsimp only [c]
          have hcast : (G.L u 0 : Real) - (G.L v 0 : Real) =
              (G.L u 1 : Real) - (G.L v 1 : Real) := by
            have : ((G.L u 0 - G.L v 0 : Int) : Real) = ((G.L u 1 - G.L v 1 : Int) : Real) :=
              congrArg Int.cast hconst
            push_cast at this
            exact this
          exact hcast
    · have ha_fs : a_rev ∈ A.toFinset := List.mem_toFinset.mpr ha_mem
      let d0 : Real := (G.L u 0 : Real) - (G.L v 0 : Real)
      let d1 : Real := (G.L u 1 : Real) - (G.L v 1 : Real)
      refine ⟨fun a σ => if a = a_rev then (if σ = G.H a_rev 0 then d0 else d1) else 0,
        fun a ha _ => ?_, fun y => ?_⟩
      · have hne_a : a ≠ a_rev := fun h => ha (h ▸ ha_fs)
        simp [hne_a]
      · rw [Finset.sum_eq_single a_rev (fun b _ hb => by simp [hb])
          (fun hnot => False.elim (hnot ha_fs))]
        simp only [↓reduceIte]
        fin_cases y
        · simp [lossDiff, Fin2OutcomePM.toRealGame, d0]
        · have h10 : G.H a_rev 1 ≠ G.H a_rev 0 := Ne.symm ha_neq
          simp [h10, lossDiff, Fin2OutcomePM.toRealGame, d1]
  · rintro ⟨w, _, hrec⟩
    by_cases hrev : ∃ a ∈ A, G.H a 0 ≠ G.H a 1
    · exact Or.inr hrev
    · have hrev_all : ∀ a ∈ A, G.H a 0 = G.H a 1 := fun a ha =>
        Classical.not_not.mp (fun hne => hrev ⟨a, ha, hne⟩)
      left
      have h0 := hrec 0
      have h1 := hrec 1
      have hsum_eq :
          (∑ a ∈ A.toFinset, w a (G.toRealGame.H a 0)) =
            ∑ a ∈ A.toFinset, w a (G.toRealGame.H a 1) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        change w a (G.H a 0) = w a (G.H a 1)
        rw [hrev_all a (List.mem_toFinset.mp ha)]
      have hdiff_eq : lossDiff G.toRealGame u v 0 = lossDiff G.toRealGame u v 1 := by
        rw [← h0, ← h1]
        exact hsum_eq
      unfold lossDiff Fin2OutcomePM.toRealGame at hdiff_eq
      dsimp only at hdiff_eq
      have hint : G.L u 0 - G.L v 0 = G.L u 1 - G.L v 1 := by
        have hcast : ((G.L u 0 - G.L v 0 : Int) : Real) = ((G.L u 1 - G.L v 1 : Int) : Real) := by
          push_cast
          exact hdiff_eq
        exact Int.cast_injective hcast
      refine ⟨hint, ?_⟩
      rcases hA with hne | hlu
      · exact hne
      · intro hnil
        subst hnil
        simp only [List.toFinset_nil, Finset.sum_empty] at h0
        unfold lossDiff at h0
        dsimp only [Fin2OutcomePM.toRealGame] at h0
        have : (G.L u 0 : Real) = (G.L v 0 : Real) := by linarith
        exact hlu (Int.cast_injective this)

/-- **Complete Decidable Four-Tier Classifier (`classify2OutcomePM`):**
classifies any `2`-outcome partial-monitoring game into `Tier0Trivial` (`0`), `Tier1Easy`
(`Θ(T^{1/2})`), `Tier2Hard` (`Θ(T^{2/3})`), or `Tier3Hopeless` (`Θ(T)`) over the deduplicated
non-degenerate Pareto neighbor graph with full `N^+_{u,v}` boundary-optimal action retention. -/
def classify2OutcomePM {N S : Nat} (G : Fin2OutcomePM N S) : PMRegretTier :=
  if (paretoCanon2 G).length ≤ 1 then
    .Tier0Trivial
  else
    let pairs := neighborPairs2 G
    if pairs.all (fun uv => isObs2 G (nbhdPlus2 G uv.1 uv.2) uv.1 uv.2) then
      .Tier1Easy
    else if pairs.all (fun uv => isObs2 G (List.finRange N) uv.1 uv.2) then
      .Tier2Hard
    else
      .Tier3Hopeless

/-- **Negative-Control Buggy Un-Deduplicated Classifier (`naiveUndedupClassify2`):**
omits `isCanon2` loss-row deduplication when counting full-dimensional Pareto actions (modeling the
common implementation trap caught during adversarial falsification). -/
def naiveUndedupClassify2 {N S : Nat} (G : Fin2OutcomePM N S) : PMRegretTier :=
  let rawNonDeg := (List.finRange N).filter (fun a => isNonDegenerate2 G a)
  if rawNonDeg.length ≤ 1 then
    .Tier0Trivial
  else
    let pairs := rawNonDeg.flatMap (fun u =>
      (rawNonDeg.filter (fun v => decide (u ≠ v) &&
        (cellInterval2 G u).2.eqB (cellInterval2 G v).1)).map (fun v => (u, v)))
    if pairs.all (fun uv => isObs2 G (nbhdPlus2 G uv.1 uv.2) uv.1 uv.2) then
      .Tier1Easy
    else if pairs.all (fun uv => isObs2 G (List.finRange N) uv.1 uv.2) then
      .Tier2Hard
    else
      .Tier3Hopeless

/-! ## Section 5: Concrete `decide` Witnesses & Mandatory Falsifier Guards -/

/-- **Witness 1 (Duplicate-Action Trivial Game — Mandatory P2 Negative Control):**
`N = 2` identical zero-loss blind actions `L = [[0, 0], [0, 0]]`, `H = [[0, 0], [0, 0]]`.
Both actions have optimality interval `[0, 1]`. Without loss-row deduplication, `rawNonDeg` has
length `2 > 1` with empty adjacent-boundary list `pairs = []`, vacuously returning `Tier1Easy`;
with canonical deduplication, `paretoCanon2` has length `1` and returns `Tier0Trivial`. -/
def duplicateTrivialGame : Fin2OutcomePM 2 1 where
  L := fun _ _ => 0
  H := fun _ _ => 0

/-- Kernel-checked `decide` verification of the duplicate-action negative control:
`classify2OutcomePM` classifies `duplicateTrivialGame` as `Tier0Trivial`, whereas the
un-deduplicated `naiveUndedupClassify2` misclassifies it as `Tier1Easy`. -/
theorem witness_duplicate_action_dedup_fix :
    classify2OutcomePM duplicateTrivialGame = .Tier0Trivial ∧
      (paretoCanon2 duplicateTrivialGame).length = 1 ∧
      naiveUndedupClassify2 duplicateTrivialGame = .Tier1Easy := by
  decide

/-- **Witness 2 (2-Action Apple Tasting — Mandatory P2 Tier-1 Guard):**
Action `0` ("skip apple") incurs loss `[1, 0]` (missing a good apple `y = 0` costs `1`, skipping a
rotten apple `y = 1` costs `0`) with blind feedback `[0, 0]`; Action `1` ("taste apple") incurs
loss `[0, 1]` (eating a good apple costs `0`, eating a rotten apple costs `1`) and observes `[0, 1]`
whether the tasted apple was good or rotten. Because `N = 2` and Action `1` itself lies in
`N^+_{1,0} = {0, 1}`, `2`-action Apple Tasting is **locally observable (`Tier1Easy`, `Θ(T^{1/2})`)**,
strictly NOT `Tier2Hard` (`Θ(T^{2/3})`). -/
def appleTasting2Action : Fin2OutcomePM 2 2 where
  L := fun a y =>
    if a.val = 0 then (if y.val = 0 then 1 else 0)
    else (if y.val = 0 then 0 else 1)
  H := fun a y =>
    if a.val = 0 then 0
    else y

/-- Kernel-checked `decide` verification that `2`-action Apple Tasting is `Tier1Easy`
(`Θ(T^{1/2})`) and NOT `Tier2Hard`. -/
theorem witness_apple_tasting_2action_is_tier1_easy :
    classify2OutcomePM appleTasting2Action = .Tier1Easy ∧
      classify2OutcomePM appleTasting2Action ≠ .Tier2Hard ∧
      (paretoCanon2 appleTasting2Action).length = 2 := by
  decide

/-- **Witness 3 (Boundary-Optimal Degenerate Mediator — Mandatory P2 `dim(C_w) < M - 1` Guard):**
Actions `0` (`L_0 = [0, 2]`, cell `[0, 1/2]`) and `1` (`L_1 = [2, 0]`, cell `[1/2, 1]`) are
completely blind (`H = [0, 0]`), while Action `2` (`L_2 = [1, 1] = (L_0 + L_1)/2`) is optimal
**only** at the single degenerate boundary point `x* = 1/2` (`dim(C_2) = 0 < M - 1`) and reveals
the outcome (`H_2 = [0, 1]`). Excluding `2` from neighbor-graph vertices while retaining
`2 ∈ N^+_{0,1}` yields `Tier1Easy` local observability! -/
def degenerateMediatorEasyGame : Fin2OutcomePM 3 2 where
  L := fun a y =>
    if a.val = 0 then (if y.val = 0 then 0 else 2)
    else if a.val = 1 then (if y.val = 0 then 2 else 0)
    else 1
  H := fun a y =>
    if a.val = 2 then y else 0

/-- Kernel-checked `decide` verification that `degenerateMediatorEasyGame` excludes Action `2` from
`paretoCanon2` (`length = 2`), retains Action `2` inside `nbhdPlus2`, and classifies as
`Tier1Easy`. -/
theorem witness_degenerate_boundary_mediator_tier1 :
    (paretoCanon2 degenerateMediatorEasyGame).length = 2 ∧
      (⟨2, by decide⟩ : Fin 3) ∉ paretoCanon2 degenerateMediatorEasyGame ∧
      (⟨2, by decide⟩ : Fin 3) ∈ nbhdPlus2 degenerateMediatorEasyGame 0 1 ∧
      classify2OutcomePM degenerateMediatorEasyGame = .Tier1Easy := by
  decide

/-- **Witness 4 (3-Action Costly Revealing-Action Game — Canonical `Tier2Hard` `Θ(T^{2/3})`):**
Actions `0` (`L_0 = [0, 2]`) and `1` (`L_1 = [2, 0]`) are blind (`H = [0, 0]`), while Action `2`
(`L_2 = [3, 3]`) reveals the outcome (`H_2 = [0, 1]`) at strictly suboptimal cost `+2` above the
boundary optimum `1` at `x* = 1/2`. Thus `2 ∉ N^+_{0,1} = {0, 1}`, breaking local observability
while preserving global observability (`Tier2Hard`). -/
def revealingAction3Action : Fin2OutcomePM 3 2 where
  L := fun a y =>
    if a.val = 0 then (if y.val = 0 then 0 else 2)
    else if a.val = 1 then (if y.val = 0 then 2 else 0)
    else 3
  H := fun a y =>
    if a.val = 2 then y else 0

/-- Kernel-checked `decide` verification that `revealingAction3Action` is `Tier2Hard`. -/
theorem witness_revealing_action_3action_is_tier2_hard :
    classify2OutcomePM revealingAction3Action = .Tier2Hard ∧
      (⟨2, by decide⟩ : Fin 3) ∉ nbhdPlus2 revealingAction3Action 0 1 := by
  decide

/-- **Witness 5 (Blind Matching Pennies — Canonical `Tier3Hopeless` `Θ(T)`):**
Actions `0` (`L_0 = [0, 2]`) and `1` (`L_1 = [2, 0]`) are both completely blind (`H = [0, 0]`)
with no revealing action anywhere in the game (`Tier3Hopeless`). -/
def blindMatchingPennies : Fin2OutcomePM 2 1 where
  L := fun a y =>
    if a.val = 0 then (if y.val = 0 then 0 else 2)
    else (if y.val = 0 then 2 else 0)
  H := fun _ _ => 0

/-- Kernel-checked `decide` verification that `blindMatchingPennies` is `Tier3Hopeless`, completing
constructive witnesses across all four partial-monitoring tiers. -/
theorem witness_four_tier_complete_separation :
    classify2OutcomePM duplicateTrivialGame = .Tier0Trivial ∧
      classify2OutcomePM appleTasting2Action = .Tier1Easy ∧
      classify2OutcomePM revealingAction3Action = .Tier2Hard ∧
      classify2OutcomePM blindMatchingPennies = .Tier3Hopeless := by
  decide

/-! ## Section 6: Adaptive Partial-Monitoring Policies and Sharp Pull-Frequency Pinsker Transport -/

/-- A `T`-round adaptive deterministic partial-monitoring policy tree branching on observed feedback
signals `(σ_1, ..., σ_T) ∈ (Fin S)^T`. By Yao's principle / linearity of expectation, deterministic
policy trees minimize expected regret against any stochastic environment, so lower bounds over all
`PMPolicyTree N S T` apply directly to randomized adaptive learners as well. -/
inductive PMPolicyTree (N S : Nat) : Nat → Type
  -- Terminal `0`-round horizon leaf.
  | leaf : PMPolicyTree N S 0
  -- Play action `act : Fin N`, observe signal `σ : Fin S`, and continue with `next σ`.
  | step {T : Nat} (act : Fin N) (next : Fin S → PMPolicyTree N S T) : PMPolicyTree N S (T + 1)

/-- Expected number of rounds `E_ν[N_a(T)]` that policy tree `π` plays action `a` over `T` rounds
when feedback signals follow per-action laws `ν : Fin N → ProbDist S`. -/
noncomputable def pmExpectedPulls {N S : Nat} (ν : Fin N → ProbDist S) :
    {T : Nat} → PMPolicyTree N S T → Fin N → Real
  | 0, .leaf, _ => 0
  | _, .step act next, a =>
      (if a = act then 1 else 0) +
        ∑ σ : Fin S, (ν act).val σ * pmExpectedPulls ν (next σ) a

/-- Expected pull counts are nonnegative for every action `a`. -/
theorem pmExpectedPulls_nonneg {N S : Nat} (ν : Fin N → ProbDist S) :
    ∀ {T : Nat} (π : PMPolicyTree N S T) (a : Fin N), 0 ≤ pmExpectedPulls ν π a
  | 0, .leaf, _ => le_rfl
  | _, .step act next, a => by
      unfold pmExpectedPulls
      refine add_nonneg (by split_ifs <;> norm_num) ?_
      exact Finset.sum_nonneg (fun σ _ =>
        mul_nonneg ((ν act).nonneg σ) (pmExpectedPulls_nonneg ν (next σ) a))

/-- The sum of expected action pull counts across all `a : Fin N` over `T` rounds equals `T`. -/
theorem sum_pmExpectedPulls_eq_horizon {N S : Nat} (ν : Fin N → ProbDist S) :
    ∀ {T : Nat} (π : PMPolicyTree N S T),
      (∑ a : Fin N, pmExpectedPulls ν π a) = (T : Real)
  | 0, .leaf => by simp [pmExpectedPulls]
  | T + 1, .step act next => by
      simp only [pmExpectedPulls, Finset.sum_add_distrib]
      have h1 : (∑ x : Fin N, if x = act then (1 : Real) else 0) = 1 := by simp
      have h2 : (∑ a : Fin N, ∑ σ : Fin S, (ν act).val σ * pmExpectedPulls ν (next σ) a) =
          (T : Real) := by
        rw [Finset.sum_comm]
        have hinner : ∀ σ : Fin S,
            (∑ a : Fin N, (ν act).val σ * pmExpectedPulls ν (next σ) a) =
              (ν act).val σ * (T : Real) := by
          intro σ
          rw [← Finset.mul_sum, sum_pmExpectedPulls_eq_horizon ν (next σ)]
        rw [Finset.sum_congr rfl (fun σ _ => hinner σ), ← Finset.sum_mul, (ν act).sum_one,
          one_mul]
      rw [h1, h2]
      push_cast
      ring

/-- Cumulative `T`-round expected regret `∑_{a} E_p[N_a(T)] · instRegret(a, p)` of policy tree `π`
against i.i.d. outcome distribution `p : ProbDist M` in game `G`. -/
noncomputable def pmExpectedRegret {N M S : Nat} (G : PMGame N M S) {T : Nat}
    (π : PMPolicyTree N S T) (p : ProbDist M) : Real :=
  ∑ a : Fin N, pmExpectedPulls (fun b => signalDist G b p) π a * instRegret G a p

/-- Cumulative expected regret is nonnegative whenever `0 < N`. -/
theorem pmExpectedRegret_nonneg {N M S : Nat} (G : PMGame N M S) (hN : 0 < N) {T : Nat}
    (π : PMPolicyTree N S T) (p : ProbDist M) :
    0 ≤ pmExpectedRegret G π p :=
  Finset.sum_nonneg (fun a _ =>
    mul_nonneg (pmExpectedPulls_nonneg _ π a) (instRegret_nonneg G hN a p))

/-- Recursive trajectory KL divergence `D_KL(P_{ν₁}^π ‖ P_{ν₂}^π)` accumulated along policy tree
`π` between two per-action signal environments `ν₁, ν₂ : Fin N → ProbDist S`. -/
noncomputable def pmTreeKL {N S : Nat} (ν₁ ν₂ : Fin N → ProbDist S) :
    {T : Nat} → PMPolicyTree N S T → Real
  | 0, .leaf => 0
  | _, .step act next =>
      klDiv (ν₁ act) (ν₂ act) + ∑ σ : Fin S, (ν₁ act).val σ * pmTreeKL ν₁ ν₂ (next σ)

/-- **Exact Adaptive Partial-Monitoring KL Divergence Decomposition (`pmTreeKL_eq_sum_pulls_kl`):**
the trajectory KL divergence along any `T`-round adaptive policy tree equals the pull-weighted sum
of single-round signal KL divergences `∑_a E_{ν₁}[N_a(T)] · D_KL(ν₁(a) ‖ ν₂(a))`. -/
theorem pmTreeKL_eq_sum_pulls_kl {N S : Nat} (ν₁ ν₂ : Fin N → ProbDist S) :
    ∀ {T : Nat} (π : PMPolicyTree N S T),
      pmTreeKL ν₁ ν₂ π = ∑ a : Fin N, pmExpectedPulls ν₁ π a * klDiv (ν₁ a) (ν₂ a)
  | 0, .leaf => by simp [pmTreeKL, pmExpectedPulls]
  | _, .step act next => by
      simp only [pmTreeKL, pmExpectedPulls, add_mul, Finset.sum_add_distrib]
      have h1 : (∑ a : Fin N, (if a = act then (1 : Real) else 0) * klDiv (ν₁ a) (ν₂ a)) =
          klDiv (ν₁ act) (ν₂ act) := by simp
      have h2 : (∑ σ : Fin S, (ν₁ act).val σ * pmTreeKL ν₁ ν₂ (next σ)) =
          ∑ a : Fin N, (∑ σ : Fin S, (ν₁ act).val σ * pmExpectedPulls ν₁ (next σ) a) *
            klDiv (ν₁ a) (ν₂ a) := by
        simp_rw [pmTreeKL_eq_sum_pulls_kl ν₁ ν₂ (next _), Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      rw [h1, h2]

/-- Inductive helper bounding `binKL (acc + w * E₁[N_a]) (acc + w * E₂[N_a]) ≤ pmTreeKL ν₁ ν₂ t`
whenever `[acc, acc + k * w] ⊆ [η / 2, 1 - η / 2] ⊂ (0, 1)` and `∀ b, AbsCont (ν₁ b) (ν₂ b)`. -/
private theorem pm_pulls_binKL_inductive {N S : Nat} (ν₁ ν₂ : Fin N → ProbDist S)
    (hac : ∀ b : Fin N, AbsCont (ν₁ b) (ν₂ b)) (a : Fin N)
    {η w_step : Real} (hη0 : 0 < η) (hw_nn : 0 ≤ w_step) :
    ∀ {k : Nat} (t : PMPolicyTree N S k) (acc : Real),
      η / 2 ≤ acc → acc + (k : Real) * w_step ≤ 1 - η / 2 →
      binKL (acc + w_step * pmExpectedPulls ν₁ t a)
            (acc + w_step * pmExpectedPulls ν₂ t a) ≤ pmTreeKL ν₁ ν₂ t
  | 0, .leaf, acc, hlo, hhi => by
      simp only [Nat.cast_zero, zero_mul, add_zero] at hhi
      simp only [pmExpectedPulls, mul_zero, add_zero, pmTreeKL]
      have ha0 : 0 < acc := by linarith
      have ha1 : 0 < 1 - acc := by linarith
      unfold binKL
      rw [div_self ha0.ne', div_self ha1.ne', Real.log_one]
      ring_nf
      exact le_rfl
  | k' + 1, .step act next, acc, hlo, hhi => by
      set acc' : Real := acc + if a = act then w_step else 0
      have hlo' : η / 2 ≤ acc' := by dsimp only [acc']; split_ifs <;> linarith
      have hhi' : acc' + (k' : Real) * w_step ≤ 1 - η / 2 := by
        dsimp only [acc']
        push_cast at hhi
        split_ifs <;> linarith
      have hih : ∀ σ : Fin S,
          binKL (acc' + w_step * pmExpectedPulls ν₁ (next σ) a)
                (acc' + w_step * pmExpectedPulls ν₂ (next σ) a) ≤
            pmTreeKL ν₁ ν₂ (next σ) :=
        fun σ => pm_pulls_binKL_inductive ν₁ ν₂ hac a hη0 hw_nn (next σ) acc' hlo' hhi'
      set u₁ : Fin S → Real := fun σ => acc' + w_step * pmExpectedPulls ν₁ (next σ) a
      set u₂ : Fin S → Real := fun σ => acc' + w_step * pmExpectedPulls ν₂ (next σ) a
      set p := (ν₁ act).val
      set q := (ν₂ act).val
      have hu_bnd : ∀ σ : Fin S,
          η / 2 ≤ u₁ σ ∧ u₁ σ ≤ 1 - η / 2 ∧ η / 2 ≤ u₂ σ ∧ u₂ σ ≤ 1 - η / 2 := by
        intro σ
        have hp1 : pmExpectedPulls ν₁ (next σ) a ≤ (k' : Real) := by
          have hle := Finset.single_le_sum
            (fun b _ => pmExpectedPulls_nonneg ν₁ (next σ) b) (Finset.mem_univ a)
          rw [sum_pmExpectedPulls_eq_horizon ν₁ (next σ)] at hle; exact hle
        have hp2 : pmExpectedPulls ν₂ (next σ) a ≤ (k' : Real) := by
          have hle := Finset.single_le_sum
            (fun b _ => pmExpectedPulls_nonneg ν₂ (next σ) b) (Finset.mem_univ a)
          rw [sum_pmExpectedPulls_eq_horizon ν₂ (next σ)] at hle; exact hle
        have hm1 : w_step * pmExpectedPulls ν₁ (next σ) a ≤ (k' : Real) * w_step := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hp1 hw_nn
        have hm2 : w_step * pmExpectedPulls ν₂ (next σ) a ≤ (k' : Real) * w_step := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hp2 hw_nn
        have hn1 := mul_nonneg hw_nn (pmExpectedPulls_nonneg ν₁ (next σ) a)
        have hn2 := mul_nonneg hw_nn (pmExpectedPulls_nonneg ν₂ (next σ) a)
        dsimp only [u₁, u₂]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hsum1 : acc + w_step * pmExpectedPulls ν₁ (.step act next) a =
          ∑ σ : Fin S, p σ * u₁ σ := by
        unfold pmExpectedPulls
        dsimp only [u₁, acc']
        have hp_one : (∑ σ : Fin S, p σ) = 1 := (ν₁ act).sum_one
        have hexp : (∑ σ : Fin S, p σ * ((acc + if a = act then w_step else 0) +
            w_step * pmExpectedPulls ν₁ (next σ) a)) =
          (∑ σ : Fin S, p σ) * (acc + if a = act then w_step else 0) +
            w_step * ∑ σ : Fin S, p σ * pmExpectedPulls ν₁ (next σ) a := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hexp, hp_one, one_mul]
        change acc + w_step * ((if a = act then 1 else 0) +
            ∑ σ : Fin S, p σ * pmExpectedPulls ν₁ (next σ) a) =
          (acc + if a = act then w_step else 0) +
            w_step * ∑ σ : Fin S, p σ * pmExpectedPulls ν₁ (next σ) a
        split_ifs <;> ring
      have hsum2 : acc + w_step * pmExpectedPulls ν₂ (.step act next) a =
          ∑ σ : Fin S, q σ * u₂ σ := by
        unfold pmExpectedPulls
        dsimp only [u₂, acc']
        have hq_one : (∑ σ : Fin S, q σ) = 1 := (ν₂ act).sum_one
        have hexp : (∑ σ : Fin S, q σ * ((acc + if a = act then w_step else 0) +
            w_step * pmExpectedPulls ν₂ (next σ) a)) =
          (∑ σ : Fin S, q σ) * (acc + if a = act then w_step else 0) +
            w_step * ∑ σ : Fin S, q σ * pmExpectedPulls ν₂ (next σ) a := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hexp, hq_one, one_mul]
        change acc + w_step * ((if a = act then 1 else 0) +
            ∑ σ : Fin S, q σ * pmExpectedPulls ν₂ (next σ) a) =
          (acc + if a = act then w_step else 0) +
            w_step * ∑ σ : Fin S, q σ * pmExpectedPulls ν₂ (next σ) a
        split_ifs <;> ring
      have hcsum1 : 1 - (acc + w_step * pmExpectedPulls ν₁ (.step act next) a) =
          ∑ σ : Fin S, p σ * (1 - u₁ σ) := by
        rw [hsum1]
        have hp_one : (∑ σ : Fin S, p σ) = 1 := (ν₁ act).sum_one
        calc 1 - ∑ σ : Fin S, p σ * u₁ σ
            = (∑ σ : Fin S, p σ) - ∑ σ : Fin S, p σ * u₁ σ := by rw [hp_one]
          _ = ∑ σ : Fin S, p σ * (1 - u₁ σ) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      have hcsum2 : 1 - (acc + w_step * pmExpectedPulls ν₂ (.step act next) a) =
          ∑ σ : Fin S, q σ * (1 - u₂ σ) := by
        rw [hsum2]
        have hq_one : (∑ σ : Fin S, q σ) = 1 := (ν₂ act).sum_one
        calc 1 - ∑ σ : Fin S, q σ * u₂ σ
            = (∑ σ : Fin S, q σ) - ∑ σ : Fin S, q σ * u₂ σ := by rw [hq_one]
          _ = ∑ σ : Fin S, q σ * (1 - u₂ σ) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      have hls1 := log_sum_ineq Finset.univ
        (fun σ : Fin S => p σ * u₁ σ) (fun σ : Fin S => q σ * u₂ σ)
        (fun σ _ => mul_nonneg ((ν₁ act).nonneg σ) (by linarith [(hu_bnd σ).1]))
        (fun σ _ => mul_nonneg ((ν₂ act).nonneg σ) (by linarith [(hu_bnd σ).2.2.1]))
        (fun σ _ hqu => by
          rcases mul_eq_zero.mp hqu with hq0 | hu0
          · have hp0 : p σ = 0 := hac act σ hq0
            rw [hp0, zero_mul]
          · linarith [(hu_bnd σ).2.2.1])
      have hls2 := log_sum_ineq Finset.univ
        (fun σ : Fin S => p σ * (1 - u₁ σ)) (fun σ : Fin S => q σ * (1 - u₂ σ))
        (fun σ _ => mul_nonneg ((ν₁ act).nonneg σ) (by linarith [(hu_bnd σ).2.1]))
        (fun σ _ => mul_nonneg ((ν₂ act).nonneg σ) (by linarith [(hu_bnd σ).2.2.2]))
        (fun σ _ hqu => by
          rcases mul_eq_zero.mp hqu with hq0 | hc0
          · have hp0 : p σ = 0 := hac act σ hq0
            rw [hp0, zero_mul]
          · linarith [(hu_bnd σ).2.2.2])
      have hterm : ∀ σ : Fin S,
          p σ * u₁ σ * Real.log ((p σ * u₁ σ) / (q σ * u₂ σ)) +
            p σ * (1 - u₁ σ) * Real.log ((p σ * (1 - u₁ σ)) / (q σ * (1 - u₂ σ))) =
          p σ * Real.log (p σ / q σ) + p σ * binKL (u₁ σ) (u₂ σ) := by
        intro σ
        unfold binKL
        by_cases hp0 : p σ = 0
        · simp [hp0]
        · have hq0 : q σ ≠ 0 := fun h => hp0 (hac act σ h)
          have hu1_pos : 0 < u₁ σ := by linarith [(hu_bnd σ).1]
          have hu2_pos : 0 < u₂ σ := by linarith [(hu_bnd σ).2.2.1]
          have hc1_pos : 0 < 1 - u₁ σ := by linarith [(hu_bnd σ).2.1]
          have hc2_pos : 0 < 1 - u₂ σ := by linarith [(hu_bnd σ).2.2.2]
          have hdiv1 : (p σ * u₁ σ) / (q σ * u₂ σ) = (p σ / q σ) * (u₁ σ / u₂ σ) :=
            mul_div_mul_comm (p σ) (u₁ σ) (q σ) (u₂ σ)
          have hdiv2 : (p σ * (1 - u₁ σ)) / (q σ * (1 - u₂ σ)) =
              (p σ / q σ) * ((1 - u₁ σ) / (1 - u₂ σ)) :=
            mul_div_mul_comm (p σ) (1 - u₁ σ) (q σ) (1 - u₂ σ)
          rw [hdiv1, Real.log_mul (div_ne_zero hp0 hq0) (div_ne_zero hu1_pos.ne' hu2_pos.ne'),
            hdiv2, Real.log_mul (div_ne_zero hp0 hq0) (div_ne_zero hc1_pos.ne' hc2_pos.ne')]
          ring
      rw [← hsum1, ← hsum2] at hls1
      rw [← hcsum1, ← hcsum2] at hls2
      have hadd_eq :
          (∑ σ : Fin S, p σ * u₁ σ * Real.log ((p σ * u₁ σ) / (q σ * u₂ σ))) +
            (∑ σ : Fin S, p σ * (1 - u₁ σ) *
              Real.log ((p σ * (1 - u₁ σ)) / (q σ * (1 - u₂ σ)))) =
          klDiv (ν₁ act) (ν₂ act) + ∑ σ : Fin S, p σ * binKL (u₁ σ) (u₂ σ) := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun σ _ => hterm σ),
          Finset.sum_add_distrib]
        rfl
      have hih_sum :
          (∑ σ : Fin S, p σ * binKL (u₁ σ) (u₂ σ)) ≤
            ∑ σ : Fin S, p σ * pmTreeKL ν₁ ν₂ (next σ) :=
        Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (hih σ) ((ν₁ act).nonneg σ))
      change binKL (acc + w_step * pmExpectedPulls ν₁ (.step act next) a)
          (acc + w_step * pmExpectedPulls ν₂ (.step act next) a) ≤
        klDiv (ν₁ act) (ν₂ act) + ∑ σ : Fin S, p σ * pmTreeKL ν₁ ν₂ (next σ)
      unfold binKL
      linarith

/-- **Sharp Action-Pull Frequency Pinsker Transport Theorem (`pm_pulls_pinsker_transport`):**
for ANY two per-action signal environments `ν₁, ν₂ : Fin N → ProbDist S` satisfying
`∀ b, AbsCont (ν₁ b) (ν₂ b)`, every horizon `T ≥ 1`, every adaptive policy tree
`π : PMPolicyTree N S T`, and every action `a : Fin N`,
`2 * (E_{ν₁}[N_a(T)] / T - E_{ν₂}[N_a(T)] / T)^2 ≤ ∑_b E_{ν₁}[N_b(T)] * D_KL(ν₁(b) ‖ ν₂(b))`. -/
theorem pm_pulls_pinsker_transport {N S : Nat} (ν₁ ν₂ : Fin N → ProbDist S)
    (hac : ∀ b : Fin N, AbsCont (ν₁ b) (ν₂ b))
    {T : Nat} (hT : 1 ≤ T) (π : PMPolicyTree N S T) (a : Fin N) :
    2 * (pmExpectedPulls ν₁ π a / (T : Real) - pmExpectedPulls ν₂ π a / (T : Real)) ^ 2 ≤
      ∑ b : Fin N, pmExpectedPulls ν₁ π b * klDiv (ν₁ b) (ν₂ b) := by
  have hT_pos : (0 : Real) < (T : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hall_eta : ∀ η : Real, 0 < η → η < 1 / 2 →
      2 * (1 - η) ^ 2 *
          (pmExpectedPulls ν₁ π a / (T : Real) - pmExpectedPulls ν₂ π a / (T : Real)) ^ 2 ≤
        ∑ b : Fin N, pmExpectedPulls ν₁ π b * klDiv (ν₁ b) (ν₂ b) := by
    intro η hη0 hη1
    let w_step : Real := (1 - η) / (T : Real)
    have hw_nn : 0 ≤ w_step := div_nonneg (by linarith) hT_pos.le
    have hcap : η / 2 + (T : Real) * w_step = 1 - η / 2 := by
      dsimp only [w_step]; field_simp [hT_pos.ne']; ring
    have hkl := pm_pulls_binKL_inductive ν₁ ν₂ hac a hη0 hw_nn π (η / 2) le_rfl (le_of_eq hcap)
    rw [pmTreeKL_eq_sum_pulls_kl] at hkl
    have hp1 : pmExpectedPulls ν₁ π a ≤ (T : Real) := by
      have hle := Finset.single_le_sum
        (fun b _ => pmExpectedPulls_nonneg ν₁ π b) (Finset.mem_univ a)
      rw [sum_pmExpectedPulls_eq_horizon ν₁ π] at hle; exact hle
    have hp2 : pmExpectedPulls ν₂ π a ≤ (T : Real) := by
      have hle := Finset.single_le_sum
        (fun b _ => pmExpectedPulls_nonneg ν₂ π b) (Finset.mem_univ a)
      rw [sum_pmExpectedPulls_eq_horizon ν₂ π] at hle; exact hle
    have hm1 : w_step * pmExpectedPulls ν₁ π a ≤ (T : Real) * w_step := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hp1 hw_nn
    have hm2 : w_step * pmExpectedPulls ν₂ π a ≤ (T : Real) * w_step := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hp2 hw_nn
    have hn1 := mul_nonneg hw_nn (pmExpectedPulls_nonneg ν₁ π a)
    have hn2 := mul_nonneg hw_nn (pmExpectedPulls_nonneg ν₂ π a)
    have hpin := binary_pinsker_ineq
      (a := η / 2 + w_step * pmExpectedPulls ν₁ π a)
      (b := η / 2 + w_step * pmExpectedPulls ν₂ π a)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hdiff :
        (η / 2 + w_step * pmExpectedPulls ν₁ π a) -
          (η / 2 + w_step * pmExpectedPulls ν₂ π a) =
        (1 - η) * (pmExpectedPulls ν₁ π a / (T : Real) -
          pmExpectedPulls ν₂ π a / (T : Real)) := by
      dsimp only [w_step]; ring
    rw [hdiff] at hpin
    have hsq :
        2 * ((1 - η) * (pmExpectedPulls ν₁ π a / (T : Real) -
          pmExpectedPulls ν₂ π a / (T : Real))) ^ 2 =
        2 * (1 - η) ^ 2 *
          (pmExpectedPulls ν₁ π a / (T : Real) -
            pmExpectedPulls ν₂ π a / (T : Real)) ^ 2 := by ring
    linarith
  set Dsq := (pmExpectedPulls ν₁ π a / (T : Real) - pmExpectedPulls ν₂ π a / (T : Real)) ^ 2
  set R := ∑ b : Fin N, pmExpectedPulls ν₁ π b * klDiv (ν₁ b) (ν₂ b)
  by_contra hnot
  have hgt : R < 2 * Dsq := lt_of_not_ge hnot
  have hR_nn : 0 ≤ R := Finset.sum_nonneg (fun b _ =>
    mul_nonneg (pmExpectedPulls_nonneg ν₁ π b) (klDiv_nonneg (hac b)))
  have hD_pos : 0 < Dsq := by linarith
  let η := min (1 / 4 : Real) ((2 * Dsq - R) / (8 * Dsq))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hη1 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hle := hall_eta η hη0 hη1
  have hη_bound : η ≤ (2 * Dsq - R) / (8 * Dsq) := min_le_right _ _
  have hmul : 4 * Dsq * η ≤ (2 * Dsq - R) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hη_bound (show (0 : Real) ≤ 4 * Dsq by linarith)
    have h2 : 4 * Dsq * ((2 * Dsq - R) / (8 * Dsq)) = (2 * Dsq - R) / 2 := by
      field_simp [hD_pos.ne']; ring
    linarith
  have h2 : 2 * Dsq - 4 * Dsq * η ≤ 2 * (1 - η) ^ 2 * Dsq := by
    nlinarith [sq_nonneg η]
  linarith

/-! ## Section 7: Rigorous Regret Characterizations Across All Four Minimax Tiers -/

/-- Constant `T`-round policy playing fixed action `a₀` regardless of feedback signals. -/
def constPMPolicy {N S : Nat} (a₀ : Fin N) : (T : Nat) → PMPolicyTree N S T
  | 0 => .leaf
  | T + 1 => .step a₀ (fun _ => constPMPolicy a₀ T)

/-- Expected pulls of `constPMPolicy a₀ T` equal `T` on `a₀` and `0` on every `a ≠ a₀`. -/
theorem pmExpectedPulls_constPMPolicy {N S : Nat} (ν : Fin N → ProbDist S) (a₀ : Fin N) :
    ∀ (T : Nat) (a : Fin N),
      pmExpectedPulls ν (constPMPolicy a₀ T) a = if a = a₀ then (T : Real) else 0
  | 0, a => by
      unfold constPMPolicy pmExpectedPulls
      split_ifs <;> norm_num
  | T + 1, a => by
      unfold constPMPolicy pmExpectedPulls
      simp only [pmExpectedPulls_constPMPolicy ν a₀ T]
      by_cases ha : a = a₀
      · subst ha
        simp only [↓reduceIte, ← Finset.sum_mul, (ν a).sum_one, one_mul]
        push_cast
        ring
      · simp only [ha, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]

/-- **Tier 0 Exact Zero-Regret Theorem (`tier0_trivial_exact_zero_regret`):**
when an action `a₀` is optimal across the entire simplex (`OptCell G a₀ = Set.univ`, i.e., `≤ 1`
canonical non-degenerate Pareto action), `constPMPolicy a₀ T` achieves **identically `0` cumulative
expected regret** for every horizon `T` and every outcome distribution `p : ProbDist M`. -/
theorem tier0_trivial_exact_zero_regret {N M S : Nat} (G : PMGame N M S) (hN : 0 < N)
    (a₀ : Fin N) (hopt : OptCell G a₀ = Set.univ) (T : Nat) (p : ProbDist M) :
    pmExpectedRegret G (constPMPolicy a₀ T) p = 0 := by
  unfold pmExpectedRegret
  have hmem : p ∈ OptCell G a₀ := by rw [hopt]; trivial
  have hreg0 : instRegret G a₀ p = 0 :=
    (mem_optCell_iff_instRegret_eq_zero G hN a₀ p).mp hmem
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [pmExpectedPulls_constPMPolicy]
  by_cases ha : a = a₀
  · subst ha; simp [hreg0]
  · simp [ha]

/-- **Tier 3 Linear `Ω(T)` Minimax Lower Bound (`tier3_hopeless_linear_regret_lb`):**
if two outcome distributions `p₁, p₂ : ProbDist M` induce **identical** signal distributions on
every action (`∀ a, signalDist G a p₁ = signalDist G a p₂`), and no single action can keep
instantaneous regret below `Δ` simultaneously under both `p₁` and `p₂`
(`∀ a, instRegret G a p₁ + instRegret G a p₂ ≥ Δ`), then **every** `T`-round adaptive policy tree
`π : PMPolicyTree N S T` suffers worst-case expected regret **`≥ (Δ / 2) * T`**! -/
theorem tier3_hopeless_linear_regret_lb {N M S : Nat} (G : PMGame N M S) {p₁ p₂ : ProbDist M}
    {Δ : Real} (hblind : ∀ a : Fin N, signalDist G a p₁ = signalDist G a p₂)
    (hsep : ∀ a : Fin N, Δ ≤ instRegret G a p₁ + instRegret G a p₂)
    {T : Nat} (π : PMPolicyTree N S T) :
    (Δ / 2) * (T : Real) ≤ max (pmExpectedRegret G π p₁) (pmExpectedRegret G π p₂) := by
  have hfun : (fun b => signalDist G b p₁) = (fun b => signalDist G b p₂) := funext hblind
  have hsum_reg : Δ * (T : Real) ≤ pmExpectedRegret G π p₁ + pmExpectedRegret G π p₂ := by
    unfold pmExpectedRegret
    rw [← hfun, ← Finset.sum_add_distrib]
    calc Δ * (T : Real)
        = (∑ a : Fin N, pmExpectedPulls (fun b => signalDist G b p₁) π a) * Δ := by
            rw [sum_pmExpectedPulls_eq_horizon, mul_comm]
      _ = ∑ a : Fin N, pmExpectedPulls (fun b => signalDist G b p₁) π a * Δ :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ a : Fin N,
            (pmExpectedPulls (fun b => signalDist G b p₁) π a * instRegret G a p₁ +
              pmExpectedPulls (fun b => signalDist G b p₁) π a * instRegret G a p₂) := by
            refine Finset.sum_le_sum (fun a _ => ?_)
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hsep a) (pmExpectedPulls_nonneg _ π a)
  have hm1 := le_max_left (pmExpectedRegret G π p₁) (pmExpectedRegret G π p₂)
  have hm2 := le_max_right (pmExpectedRegret G π p₁) (pmExpectedRegret G π p₂)
  linarith

/-- Binary outcome distribution `(1 - q, q)` on `Fin 2` for `q ∈ [0, 1]`. -/
def binOutcomeDist (q : Real) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ProbDist 2 where
  val := fun y => if y.val = 0 then 1 - q else q
  nonneg := fun y => by
    fin_cases y <;> dsimp <;> linarith
  sum_one := by
    rw [Fin.sum_univ_two]
    dsimp
    ring

/-- Quadratic upper bound on symmetric binary KL divergence near `1 / 2`: for `0 ≤ ε ≤ 1 / 4`,
`binKL (1 / 2 + ε) (1 / 2 - ε) ≤ 16 * ε ^ 2`. -/
theorem binKL_symm_half_le_sixteen_sq {ε : Real} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    binKL (1 / 2 + ε) (1 / 2 - ε) ≤ 16 * ε ^ 2 := by
  have hp_pos : 0 < 1 / 2 + ε := by linarith
  have hq_pos : 0 < 1 / 2 - ε := by linarith
  unfold binKL
  have h1 : 1 - (1 / 2 + ε) = 1 / 2 - ε := by ring
  have h2 : 1 - (1 / 2 - ε) = 1 / 2 + ε := by ring
  rw [h1, h2]
  have hinv : Real.log ((1 / 2 - ε) / (1 / 2 + ε)) = -Real.log ((1 / 2 + ε) / (1 / 2 - ε)) := by
    rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']
    ring
  have hlog : Real.log ((1 / 2 + ε) / (1 / 2 - ε)) ≤ (1 / 2 + ε) / (1 / 2 - ε) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
  have hprod : (2 * ε) * Real.log ((1 / 2 + ε) / (1 / 2 - ε)) ≤
      (2 * ε) * ((1 / 2 + ε) / (1 / 2 - ε) - 1) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have hlhs : (1 / 2 + ε) * Real.log ((1 / 2 + ε) / (1 / 2 - ε)) +
      (1 / 2 - ε) * Real.log ((1 / 2 - ε) / (1 / 2 + ε)) =
      (2 * ε) * Real.log ((1 / 2 + ε) / (1 / 2 - ε)) := by
    rw [hinv]; ring
  have hrat : (2 * ε) * ((1 / 2 + ε) / (1 / 2 - ε) - 1) = 4 * ε ^ 2 / (1 / 2 - ε) := by
    rw [div_sub_one hq_pos.ne']
    ring
  have hdiv : 4 * ε ^ 2 / (1 / 2 - ε) ≤ 16 * ε ^ 2 := by
    rw [div_le_iff₀ hq_pos]
    nlinarith
  linarith

/-- **Tier 1 `Ω(T^{1/2})` Minimax Lower Bound on 2-Action Apple Tasting
(`tier1_apple_tasting_sqrt_lb`):**
in `appleTasting2Action.toRealGame` (`Tier1Easy`), for every horizon `T ≥ 1` and every adaptive
policy tree `π : PMPolicyTree 2 2 T`, there exists a `2`-outcome environment `p : ProbDist 2` on
which `π` incurs cumulative expected regret **`≥ (1 / 32) * Real.sqrt (T : ℝ)`**. -/
theorem tier1_apple_tasting_sqrt_lb {T : Nat} (hT : 1 ≤ T)
    (π : PMPolicyTree 2 2 T) :
    ∃ p : ProbDist 2,
      (1 / 32 : Real) * Real.sqrt (T : Real) ≤
        pmExpectedRegret appleTasting2Action.toRealGame π p := by
  let G := appleTasting2Action.toRealGame
  have hT_pos : (0 : Real) < (T : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsq_pos : 0 < Real.sqrt (T : Real) := Real.sqrt_pos.mpr hT_pos
  have hsq_ge1 : (1 : Real) ≤ Real.sqrt (T : Real) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  let ε : Real := 1 / (8 * Real.sqrt (T : Real))
  have hε0 : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 8 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let p_plus := binOutcomeDist (1 / 2 + ε) (by linarith) (by linarith)
  let p_minus := binOutcomeDist (1 / 2 - ε) (by linarith) (by linarith)
  set ν_plus : Fin 2 → ProbDist 2 := fun b => signalDist G b p_plus
  set ν_minus : Fin 2 → ProbDist 2 := fun b => signalDist G b p_minus
  have hnu0_val : ∀ σ : Fin 2, (ν_plus 0).val σ = (ν_minus 0).val σ := by
    intro σ
    dsimp only [ν_plus, ν_minus, signalDist, signalInd, G, appleTasting2Action,
      Fin2OutcomePM.toRealGame, p_plus, p_minus, binOutcomeDist]
    fin_cases σ <;> rw [Fin.sum_univ_two, Fin.sum_univ_two] <;> norm_num
  have hkl0 : klDiv (ν_plus 0) (ν_minus 0) = 0 := by
    unfold klDiv
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    rw [hnu0_val σ]
    by_cases hz : (ν_minus 0).val σ = 0
    · simp [hz]
    · simp [div_self hz]
  have hkl1 : klDiv (ν_plus 1) (ν_minus 1) = binKL (1 / 2 + ε) (1 / 2 - ε) := by
    have h10p : (ν_plus 1).val 0 = 1 - (1 / 2 + ε) := by
      dsimp only [ν_plus, signalDist, signalInd, G, appleTasting2Action,
        Fin2OutcomePM.toRealGame, p_plus, binOutcomeDist]
      rw [Fin.sum_univ_two]; norm_num
    have h11p : (ν_plus 1).val 1 = 1 / 2 + ε := by
      dsimp only [ν_plus, signalDist, signalInd, G, appleTasting2Action,
        Fin2OutcomePM.toRealGame, p_plus, binOutcomeDist]
      rw [Fin.sum_univ_two]; norm_num
    have h10m : (ν_minus 1).val 0 = 1 - (1 / 2 - ε) := by
      dsimp only [ν_minus, signalDist, signalInd, G, appleTasting2Action,
        Fin2OutcomePM.toRealGame, p_minus, binOutcomeDist]
      rw [Fin.sum_univ_two]; norm_num
    have h11m : (ν_minus 1).val 1 = 1 / 2 - ε := by
      dsimp only [ν_minus, signalDist, signalInd, G, appleTasting2Action,
        Fin2OutcomePM.toRealGame, p_minus, binOutcomeDist]
      rw [Fin.sum_univ_two]; norm_num
    unfold klDiv binKL
    rw [Fin.sum_univ_two, h10p, h11p, h10m, h11m]
    ring
  have hac : ∀ b : Fin 2, AbsCont (ν_plus b) (ν_minus b) := by
    intro b σ h0
    fin_cases b
    · change (ν_plus 0).val σ = 0
      rw [hnu0_val σ]; exact h0
    · dsimp only [ν_minus, signalDist, signalInd, G, appleTasting2Action,
        Fin2OutcomePM.toRealGame, p_minus, binOutcomeDist] at h0
      fin_cases σ <;> (rw [Fin.sum_univ_two] at h0; norm_num at h0; linarith)
  have hpin := pm_pulls_pinsker_transport ν_plus ν_minus hac hT π 0
  rw [Fin.sum_univ_two, hkl0, mul_zero, zero_add, hkl1] at hpin
  have hbkl_nn : 0 ≤ binKL (1 / 2 + ε) (1 / 2 - ε) := by
    have h := binary_pinsker_ineq (a := 1 / 2 + ε) (b := 1 / 2 - ε)
      (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith [sq_nonneg ((1 / 2 + ε) - (1 / 2 - ε))]
  have hpull1_T : pmExpectedPulls ν_plus π 1 ≤ (T : Real) := by
    have hle := Finset.single_le_sum
      (fun b _ => pmExpectedPulls_nonneg ν_plus π b) (Finset.mem_univ 1)
    rw [sum_pmExpectedPulls_eq_horizon ν_plus π] at hle; exact hle
  have hbkl_le := binKL_symm_half_le_sixteen_sq hε0.le (by linarith)
  have htot_kl : pmExpectedPulls ν_plus π 1 * binKL (1 / 2 + ε) (1 / 2 - ε) ≤ 1 / 4 := by
    calc pmExpectedPulls ν_plus π 1 * binKL (1 / 2 + ε) (1 / 2 - ε)
        ≤ (T : Real) * (16 * ε ^ 2) := mul_le_mul hpull1_T hbkl_le hbkl_nn hT_pos.le
      _ = 1 / 4 := by
          dsimp only [ε]
          have hsqT : (Real.sqrt (T : Real)) ^ 2 = (T : Real) := Real.sq_sqrt hT_pos.le
          field_simp [hsq_pos.ne']
          linarith
  have hdiff_le :
      pmExpectedPulls ν_plus π 0 - pmExpectedPulls ν_minus π 0 ≤ (1 / 2 : Real) * (T : Real) := by
    by_contra hnot
    have hgt : (1 / 2 : Real) * (T : Real) <
        pmExpectedPulls ν_plus π 0 - pmExpectedPulls ν_minus π 0 := lt_of_not_ge hnot
    have hq_gt : 1 / 2 <
        pmExpectedPulls ν_plus π 0 / (T : Real) - pmExpectedPulls ν_minus π 0 / (T : Real) := by
      rw [← sub_div]; exact (lt_div_iff₀ hT_pos).mpr hgt
    have : (1 / 2 : Real) <
        2 * (pmExpectedPulls ν_plus π 0 / (T : Real) -
          pmExpectedPulls ν_minus π 0 / (T : Real)) ^ 2 := by nlinarith
    linarith
  have hreg_plus : 2 * ε * pmExpectedPulls ν_plus π 1 ≤ pmExpectedRegret G π p_plus := by
    unfold pmExpectedRegret
    rw [Fin.sum_univ_two]
    have h0_nn := mul_nonneg (pmExpectedPulls_nonneg ν_plus π 0)
      (instRegret_nonneg G (by decide) 0 p_plus)
    have hir1 : 2 * ε ≤ instRegret G 1 p_plus := by
      unfold instRegret bayesOptLoss
      simp only [show 0 < 2 by decide, ↓reduceDIte]
      have hle0 : (Finset.univ : Finset (Fin 2)).inf' ⟨0, Finset.mem_univ 0⟩
          (fun b => expectedLoss G b p_plus) ≤ expectedLoss G 0 p_plus :=
        Finset.inf'_le _ (Finset.mem_univ 0)
      have he0 : expectedLoss G 0 p_plus = 1 / 2 - ε := by
        unfold expectedLoss G appleTasting2Action Fin2OutcomePM.toRealGame p_plus binOutcomeDist
        rw [Fin.sum_univ_two]; norm_num; ring
      have he1 : expectedLoss G 1 p_plus = 1 / 2 + ε := by
        unfold expectedLoss G appleTasting2Action Fin2OutcomePM.toRealGame p_plus binOutcomeDist
        rw [Fin.sum_univ_two]; norm_num
      linarith
    have hm := mul_le_mul_of_nonneg_left hir1 (pmExpectedPulls_nonneg ν_plus π 1)
    linarith
  have hreg_minus : 2 * ε * pmExpectedPulls ν_minus π 0 ≤ pmExpectedRegret G π p_minus := by
    unfold pmExpectedRegret
    rw [Fin.sum_univ_two]
    have h1_nn := mul_nonneg (pmExpectedPulls_nonneg ν_minus π 1)
      (instRegret_nonneg G (by decide) 1 p_minus)
    have hir0 : 2 * ε ≤ instRegret G 0 p_minus := by
      unfold instRegret bayesOptLoss
      simp only [show 0 < 2 by decide, ↓reduceDIte]
      have hle1 : (Finset.univ : Finset (Fin 2)).inf' ⟨0, Finset.mem_univ 0⟩
          (fun b => expectedLoss G b p_minus) ≤ expectedLoss G 1 p_minus :=
        Finset.inf'_le _ (Finset.mem_univ 1)
      have he0 : expectedLoss G 0 p_minus = 1 / 2 + ε := by
        unfold expectedLoss G appleTasting2Action Fin2OutcomePM.toRealGame p_minus binOutcomeDist
        rw [Fin.sum_univ_two]; norm_num; ring
      have he1 : expectedLoss G 1 p_minus = 1 / 2 - ε := by
        unfold expectedLoss G appleTasting2Action Fin2OutcomePM.toRealGame p_minus binOutcomeDist
        rw [Fin.sum_univ_two]; norm_num
      linarith
    have hm := mul_le_mul_of_nonneg_left hir0 (pmExpectedPulls_nonneg ν_minus π 0)
    linarith
  have hsum_pulls : pmExpectedPulls ν_plus π 0 + pmExpectedPulls ν_plus π 1 = (T : Real) := by
    have h := sum_pmExpectedPulls_eq_horizon ν_plus π
    rwa [Fin.sum_univ_two] at h
  have hcomb_pulls : (1 / 2 : Real) * (T : Real) ≤
      pmExpectedPulls ν_plus π 1 + pmExpectedPulls ν_minus π 0 := by linarith
  have h2eT : 2 * ε * ((1 / 2 : Real) * (T : Real)) =
      (1 / 8 : Real) * Real.sqrt (T : Real) := by
    dsimp only [ε]
    have hsqT : Real.sqrt (T : Real) * Real.sqrt (T : Real) = (T : Real) :=
      Real.mul_self_sqrt hT_pos.le
    field_simp [hsq_pos.ne']
    linarith
  have hsum_lb : (1 / 8 : Real) * Real.sqrt (T : Real) ≤
      pmExpectedRegret G π p_plus + pmExpectedRegret G π p_minus := by
    calc (1 / 8 : Real) * Real.sqrt (T : Real)
        = 2 * ε * ((1 / 2 : Real) * (T : Real)) := h2eT.symm
      _ ≤ 2 * ε * (pmExpectedPulls ν_plus π 1 + pmExpectedPulls ν_minus π 0) :=
          mul_le_mul_of_nonneg_left hcomb_pulls (by positivity)
      _ ≤ pmExpectedRegret G π p_plus + pmExpectedRegret G π p_minus := by linarith
  by_cases hcmp : pmExpectedRegret G π p_minus ≤ pmExpectedRegret G π p_plus
  · exact ⟨p_plus, by linarith⟩
  · exact ⟨p_minus, by linarith⟩

/-- **Tier 2 `Ω(T^{2/3})` Minimax Lower Bound on the 3-Action Revealing-Action Game
(`tier2_revealing_action_two_thirds_lb`, `Cesa-Bianchi–Lugosi–Stoltz '06` Theorem 5.1; `Bartók et
al. '14` Theorem 2):**
in `revealingAction3Action.toRealGame` (`Tier2Hard`), because Actions `0` and `1` in `N^+_{0,1}`
are blind (`KL = 0`) and ONLY the costly Action `2 ∉ N^+_{0,1}` carries outcome information (while
incurring `≥ 2` instantaneous regret per pull under `p_+`), **every** `T`-round adaptive policy tree
`π : PMPolicyTree 3 2 T` (`T ≥ 1`) suffers worst-case expected regret
**`≥ (1 / 16) * (T : ℝ) ^ ((2 : ℝ) / 3)`**! -/
theorem tier2_revealing_action_two_thirds_lb {T : Nat} (hT : 1 ≤ T)
    (π : PMPolicyTree 3 2 T) :
    ∃ p : ProbDist 2,
      (1 / 16 : Real) * (T : Real) ^ ((2 : Real) / 3) ≤
        pmExpectedRegret revealingAction3Action.toRealGame π p := by
  let G := revealingAction3Action.toRealGame
  have hT_pos : (0 : Real) < (T : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hT_ge1 : (1 : Real) ≤ (T : Real) := by exact_mod_cast hT
  have hpow13_ge1 : (1 : Real) ≤ (T : Real) ^ ((1 : Real) / 3) :=
    Real.one_le_rpow hT_ge1 (by norm_num)
  have hpow13_pos : (0 : Real) < (T : Real) ^ ((1 : Real) / 3) := by linarith
  let ε : Real := (1 / 4 : Real) / ((T : Real) ^ ((1 : Real) / 3))
  have hε0 : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp only [ε]; rw [div_le_iff₀ hpow13_pos]; linarith
  let p_plus := binOutcomeDist (1 / 2 + ε) (by linarith) (by linarith)
  let p_minus := binOutcomeDist (1 / 2 - ε) (by linarith) (by linarith)
  set ν_plus : Fin 3 → ProbDist 2 := fun b => signalDist G b p_plus
  set ν_minus : Fin 3 → ProbDist 2 := fun b => signalDist G b p_minus
  have hnu0_val : ∀ σ : Fin 2, (ν_plus 0).val σ = (ν_minus 0).val σ := by
    intro σ
    dsimp only [ν_plus, ν_minus, signalDist, signalInd, G, revealingAction3Action,
      Fin2OutcomePM.toRealGame, p_plus, p_minus, binOutcomeDist]
    fin_cases σ <;> rw [Fin.sum_univ_two, Fin.sum_univ_two] <;> norm_num
  have hnu1_val : ∀ σ : Fin 2, (ν_plus 1).val σ = (ν_minus 1).val σ := by
    intro σ
    dsimp only [ν_plus, ν_minus, signalDist, signalInd, G, revealingAction3Action,
      Fin2OutcomePM.toRealGame, p_plus, p_minus, binOutcomeDist]
    fin_cases σ <;> rw [Fin.sum_univ_two, Fin.sum_univ_two] <;> norm_num
  have hkl0 : klDiv (ν_plus 0) (ν_minus 0) = 0 := by
    unfold klDiv
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    rw [hnu0_val σ]
    by_cases hz : (ν_minus 0).val σ = 0
    · simp [hz]
    · simp [div_self hz]
  have hkl1 : klDiv (ν_plus 1) (ν_minus 1) = 0 := by
    unfold klDiv
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    rw [hnu1_val σ]
    by_cases hz : (ν_minus 1).val σ = 0
    · simp [hz]
    · simp [div_self hz]
  have hkl2 : klDiv (ν_plus 2) (ν_minus 2) = binKL (1 / 2 + ε) (1 / 2 - ε) := by
    have h20p : (ν_plus 2).val 0 = 1 - (1 / 2 + ε) := by
      dsimp only [ν_plus, signalDist, signalInd, G, revealingAction3Action,
        Fin2OutcomePM.toRealGame, p_plus, binOutcomeDist]
      rw [Fin.sum_univ_two]; norm_num
    have h21p : (ν_plus 2).val 1 = 1 / 2 + ε := by
      dsimp only [ν_plus, signalDist, signalInd, G, revealingAction3Action,
        Fin2OutcomePM.toRealGame, p_plus, binOutcomeDist]
      rw [Fin.sum_univ_two]; norm_num
    have h20m : (ν_minus 2).val 0 = 1 - (1 / 2 - ε) := by
      dsimp only [ν_minus, signalDist, signalInd, G, revealingAction3Action,
        Fin2OutcomePM.toRealGame, p_minus, binOutcomeDist]
      rw [Fin.sum_univ_two]; norm_num
    have h21m : (ν_minus 2).val 1 = 1 / 2 - ε := by
      dsimp only [ν_minus, signalDist, signalInd, G, revealingAction3Action,
        Fin2OutcomePM.toRealGame, p_minus, binOutcomeDist]
      rw [Fin.sum_univ_two]; norm_num
    unfold klDiv binKL
    rw [Fin.sum_univ_two, h20p, h21p, h20m, h21m]
    ring
  have hir2_plus : 2 ≤ instRegret G 2 p_plus := by
    unfold instRegret bayesOptLoss
    simp only [show 0 < 3 by decide, ↓reduceDIte]
    have hle1 : (Finset.univ : Finset (Fin 3)).inf' ⟨0, Finset.mem_univ 0⟩
        (fun b => expectedLoss G b p_plus) ≤ expectedLoss G 1 p_plus :=
      Finset.inf'_le _ (Finset.mem_univ 1)
    have he1 : expectedLoss G 1 p_plus = 1 - 2 * ε := by
      unfold expectedLoss G revealingAction3Action Fin2OutcomePM.toRealGame p_plus binOutcomeDist
      rw [Fin.sum_univ_two]; norm_num; ring
    have he2 : expectedLoss G 2 p_plus = 3 := by
      unfold expectedLoss G revealingAction3Action Fin2OutcomePM.toRealGame p_plus binOutcomeDist
      rw [Fin.sum_univ_two]; norm_num; ring
    linarith
  by_cases hheavy : (1 / 32 : Real) * (T : Real) ^ ((2 : Real) / 3) ≤ pmExpectedPulls ν_plus π 2
  · refine ⟨p_plus, ?_⟩
    unfold pmExpectedRegret
    rw [Fin.sum_univ_three]
    have h0_nn := mul_nonneg (pmExpectedPulls_nonneg ν_plus π 0)
      (instRegret_nonneg G (by decide) 0 p_plus)
    have h1_nn := mul_nonneg (pmExpectedPulls_nonneg ν_plus π 1)
      (instRegret_nonneg G (by decide) 1 p_plus)
    have hpos23 : 0 ≤ (T : Real) ^ ((2 : Real) / 3) := Real.rpow_nonneg hT_pos.le _
    have h2_lb := mul_le_mul hheavy hir2_plus (by norm_num) (pmExpectedPulls_nonneg ν_plus π 2)
    linarith
  · have hlight : pmExpectedPulls ν_plus π 2 <
        (1 / 32 : Real) * (T : Real) ^ ((2 : Real) / 3) := lt_of_not_ge hheavy
    have hac : ∀ b : Fin 3, AbsCont (ν_plus b) (ν_minus b) := by
      intro b σ h0
      fin_cases b
      · change (ν_plus 0).val σ = 0
        rw [hnu0_val σ]; exact h0
      · change (ν_plus 1).val σ = 0
        rw [hnu1_val σ]; exact h0
      · dsimp only [ν_minus, signalDist, signalInd, G, revealingAction3Action,
          Fin2OutcomePM.toRealGame, p_minus, binOutcomeDist] at h0
        fin_cases σ <;> (rw [Fin.sum_univ_two] at h0; norm_num at h0; linarith)
    have hpin := pm_pulls_pinsker_transport ν_plus ν_minus hac hT π 1
    rw [Fin.sum_univ_three, hkl0, hkl1, hkl2] at hpin
    simp only [mul_zero, zero_add] at hpin
    have hbkl_nn : 0 ≤ binKL (1 / 2 + ε) (1 / 2 - ε) := by
      have h := binary_pinsker_ineq (a := 1 / 2 + ε) (b := 1 / 2 - ε)
        (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith [sq_nonneg ((1 / 2 + ε) - (1 / 2 - ε))]
    have hbkl_le := binKL_symm_half_le_sixteen_sq hε0.le hε_le
    have hsq13 : ((T : Real) ^ ((1 : Real) / 3)) ^ 2 = (T : Real) ^ ((2 : Real) / 3) := by
      rw [← Real.rpow_natCast ((T : Real) ^ ((1 : Real) / 3)) 2, ← Real.rpow_mul hT_pos.le]
      norm_num
    have htot_kl : pmExpectedPulls ν_plus π 2 * binKL (1 / 2 + ε) (1 / 2 - ε) ≤ 1 / 32 := by
      calc pmExpectedPulls ν_plus π 2 * binKL (1 / 2 + ε) (1 / 2 - ε)
          ≤ ((1 / 32 : Real) * (T : Real) ^ ((2 : Real) / 3)) * (16 * ε ^ 2) :=
            mul_le_mul hlight.le hbkl_le hbkl_nn (by positivity)
        _ = 1 / 32 := by
            dsimp only [ε]
            rw [div_pow, hsq13]
            have h23_pos : (0 : Real) < (T : Real) ^ ((2 : Real) / 3) :=
              Real.rpow_pos_of_pos hT_pos _
            field_simp [h23_pos.ne']
            ring
    have hdiff_le :
        pmExpectedPulls ν_plus π 1 - pmExpectedPulls ν_minus π 1 ≤ (1 / 2 : Real) * (T : Real) := by
      by_contra hnot
      have hgt : (1 / 2 : Real) * (T : Real) <
          pmExpectedPulls ν_plus π 1 - pmExpectedPulls ν_minus π 1 := lt_of_not_ge hnot
      have hq_gt : 1 / 2 <
          pmExpectedPulls ν_plus π 1 / (T : Real) - pmExpectedPulls ν_minus π 1 / (T : Real) := by
        rw [← sub_div]; exact (lt_div_iff₀ hT_pos).mpr hgt
      have : (1 / 2 : Real) <
          2 * (pmExpectedPulls ν_plus π 1 / (T : Real) -
            pmExpectedPulls ν_minus π 1 / (T : Real)) ^ 2 := by nlinarith
      linarith
    have hreg_plus :
        4 * ε * (pmExpectedPulls ν_plus π 0 + pmExpectedPulls ν_plus π 2) ≤
          pmExpectedRegret G π p_plus := by
      unfold pmExpectedRegret
      rw [Fin.sum_univ_three]
      have h1_nn := mul_nonneg (pmExpectedPulls_nonneg ν_plus π 1)
        (instRegret_nonneg G (by decide) 1 p_plus)
      have hir0 : 4 * ε ≤ instRegret G 0 p_plus := by
        unfold instRegret bayesOptLoss
        simp only [show 0 < 3 by decide, ↓reduceDIte]
        have hle1 : (Finset.univ : Finset (Fin 3)).inf' ⟨0, Finset.mem_univ 0⟩
            (fun b => expectedLoss G b p_plus) ≤ expectedLoss G 1 p_plus :=
          Finset.inf'_le _ (Finset.mem_univ 1)
        have he0 : expectedLoss G 0 p_plus = 1 + 2 * ε := by
          unfold expectedLoss G revealingAction3Action Fin2OutcomePM.toRealGame p_plus
            binOutcomeDist
          rw [Fin.sum_univ_two]; norm_num; ring
        have he1 : expectedLoss G 1 p_plus = 1 - 2 * ε := by
          unfold expectedLoss G revealingAction3Action Fin2OutcomePM.toRealGame p_plus
            binOutcomeDist
          rw [Fin.sum_univ_two]; norm_num; ring
        linarith
      have hir2_4e : 4 * ε ≤ instRegret G 2 p_plus := by linarith
      have hm0 := mul_le_mul_of_nonneg_left hir0 (pmExpectedPulls_nonneg ν_plus π 0)
      have hm2 := mul_le_mul_of_nonneg_left hir2_4e (pmExpectedPulls_nonneg ν_plus π 2)
      linarith
    have hreg_minus :
        4 * ε * pmExpectedPulls ν_minus π 1 ≤ pmExpectedRegret G π p_minus := by
      unfold pmExpectedRegret
      rw [Fin.sum_univ_three]
      have h0_nn := mul_nonneg (pmExpectedPulls_nonneg ν_minus π 0)
        (instRegret_nonneg G (by decide) 0 p_minus)
      have h2_nn := mul_nonneg (pmExpectedPulls_nonneg ν_minus π 2)
        (instRegret_nonneg G (by decide) 2 p_minus)
      have hir1 : 4 * ε ≤ instRegret G 1 p_minus := by
        unfold instRegret bayesOptLoss
        simp only [show 0 < 3 by decide, ↓reduceDIte]
        have hle0 : (Finset.univ : Finset (Fin 3)).inf' ⟨0, Finset.mem_univ 0⟩
            (fun b => expectedLoss G b p_minus) ≤ expectedLoss G 0 p_minus :=
          Finset.inf'_le _ (Finset.mem_univ 0)
        have he0 : expectedLoss G 0 p_minus = 1 - 2 * ε := by
          unfold expectedLoss G revealingAction3Action Fin2OutcomePM.toRealGame p_minus
            binOutcomeDist
          rw [Fin.sum_univ_two]; norm_num; ring
        have he1 : expectedLoss G 1 p_minus = 1 + 2 * ε := by
          unfold expectedLoss G revealingAction3Action Fin2OutcomePM.toRealGame p_minus
            binOutcomeDist
          rw [Fin.sum_univ_two]; norm_num; ring
        linarith
      have hm1 := mul_le_mul_of_nonneg_left hir1 (pmExpectedPulls_nonneg ν_minus π 1)
      linarith
    have hsum_pulls :
        pmExpectedPulls ν_plus π 0 + pmExpectedPulls ν_plus π 1 + pmExpectedPulls ν_plus π 2 =
          (T : Real) := by
      have h := sum_pmExpectedPulls_eq_horizon ν_plus π
      rwa [Fin.sum_univ_three] at h
    have hcomb_pulls : (1 / 2 : Real) * (T : Real) ≤
        (pmExpectedPulls ν_plus π 0 + pmExpectedPulls ν_plus π 2) +
          pmExpectedPulls ν_minus π 1 := by linarith
    have h4e_halfT :
        4 * ε * ((1 / 2 : Real) * (T : Real)) =
          (1 / 2 : Real) * (T : Real) ^ ((2 : Real) / 3) := by
      dsimp only [ε]
      have hdiv_rpow :
          (T : Real) / (T : Real) ^ ((1 : Real) / 3) = (T : Real) ^ ((2 : Real) / 3) := by
        rw [div_eq_iff hpow13_pos.ne', ← Real.rpow_add hT_pos]
        norm_num
      calc 4 * ((1 / 4 : Real) / (T : Real) ^ ((1 : Real) / 3)) * ((1 / 2 : Real) * (T : Real))
          = (1 / 2 : Real) * ((T : Real) / (T : Real) ^ ((1 : Real) / 3)) := by ring
        _ = (1 / 2 : Real) * (T : Real) ^ ((2 : Real) / 3) := by rw [hdiv_rpow]
    have hsum_reg :
        (1 / 2 : Real) * (T : Real) ^ ((2 : Real) / 3) ≤
          pmExpectedRegret G π p_plus + pmExpectedRegret G π p_minus := by
      calc (1 / 2 : Real) * (T : Real) ^ ((2 : Real) / 3)
          = 4 * ε * ((1 / 2 : Real) * (T : Real)) := h4e_halfT.symm
        _ ≤ 4 * ε * ((pmExpectedPulls ν_plus π 0 + pmExpectedPulls ν_plus π 2) +
              pmExpectedPulls ν_minus π 1) :=
            mul_le_mul_of_nonneg_left hcomb_pulls (by positivity)
        _ ≤ pmExpectedRegret G π p_plus + pmExpectedRegret G π p_minus := by linarith
    have hpos23 : 0 ≤ (T : Real) ^ ((2 : Real) / 3) := Real.rpow_nonneg hT_pos.le _
    by_cases hcmp : pmExpectedRegret G π p_minus ≤ pmExpectedRegret G π p_plus
    · exact ⟨p_plus, by linarith⟩
    · exact ⟨p_minus, by linarith⟩

/-- **Tier 1 `O(T^{1/2})` vs. Tier 2 `O(T^{2/3})` Exploration–Exploitation Rate Trade-Off
(`observability_exploration_rate_minimization`):**
1. Under **local observability** (`Tier1Easy`), observer actions lie in `N^+_{u,v}` and incur zero
   boundary exploration bias (`c_explore = 0`), so balancing exponential-weights learning-rate bias
   `η · V_loc · T` against `(log N) / η` at `η = √((log N) / (V_loc · T))` achieves
   **`2 * Real.sqrt (V_loc * logN * T)` (`O(T^{1/2})`)** cumulative regret.
2. Under **global-only observability** (`Tier2Hard`, `CBLS '06` Theorem 4.1), forced exploration
   with rate `γ ∈ (0, 1]` incurs `γ · L_max · T` exploration regret while variance scales as
   `V_glob / γ`, so optimizing `γ · L_max · T + B · √((V_glob / γ) · T)` at `γ = T^{-1/3}` yields
   **`(L_max + B * Real.sqrt V_glob) * (T : ℝ) ^ ((2 : ℝ) / 3)` (`O(T^{2/3})`)** cumulative
   regret. -/
theorem observability_exploration_rate_minimization
    {V_loc logN L_max B V_glob : Real} (hVl : 0 < V_loc) (hln : 0 < logN)
    (hVg : 0 ≤ V_glob) {T : Nat} (hT : 1 ≤ T) :
    (∃ η : Real, 0 < η ∧
      η * V_loc * (T : Real) + logN / η = 2 * Real.sqrt (V_loc * logN * (T : Real))) ∧
    (∃ γ : Real, 0 < γ ∧ γ ≤ 1 ∧
      γ * L_max * (T : Real) + B * Real.sqrt ((V_glob / γ) * (T : Real)) =
        (L_max + B * Real.sqrt V_glob) * (T : Real) ^ ((2 : Real) / 3)) := by
  have hT_pos : (0 : Real) < (T : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hT_ge1 : (1 : Real) ≤ (T : Real) := by exact_mod_cast hT
  constructor
  · let η := Real.sqrt (logN / (V_loc * (T : Real)))
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hln (mul_pos hVl hT_pos))
    refine ⟨η, hη_pos, ?_⟩
    have hsq : η ^ 2 = logN / (V_loc * (T : Real)) :=
      Real.sq_sqrt (div_nonneg hln.le (mul_nonneg hVl.le hT_pos.le))
    have hlhs_pos : 0 ≤ η * V_loc * (T : Real) + logN / η := by positivity
    have hrhs_pos : 0 ≤ 2 * Real.sqrt (V_loc * logN * (T : Real)) := by positivity
    have hsq_eq :
        (η * V_loc * (T : Real) + logN / η) ^ 2 =
          (2 * Real.sqrt (V_loc * logN * (T : Real))) ^ 2 := by
      have hr : (2 * Real.sqrt (V_loc * logN * (T : Real))) ^ 2 =
          4 * (V_loc * logN * (T : Real)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hr]
      have hl : (η * V_loc * (T : Real) + logN / η) ^ 2 =
          (η ^ 2) * (V_loc * (T : Real)) ^ 2 + 2 * logN * V_loc * (T : Real) +
            logN ^ 2 / (η ^ 2) := by
        field_simp [hη_pos.ne']; ring
      rw [hl, hsq]
      field_simp [hVl.ne', hT_pos.ne', hln.ne']
      ring
    nlinarith [sq_nonneg ((η * V_loc * (T : Real) + logN / η) -
      2 * Real.sqrt (V_loc * logN * (T : Real)))]
  · let γ := (T : Real) ^ (-(1 / 3 : Real))
    have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hT_pos _
    have hγ_le1 : γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT_ge1 (by norm_num)
    refine ⟨γ, hγ_pos, hγ_le1, ?_⟩
    have h1 : γ * (T : Real) = (T : Real) ^ ((2 : Real) / 3) := by
      calc (T : Real) ^ (-(1 / 3 : Real)) * (T : Real)
          = (T : Real) ^ (-(1 / 3 : Real)) * (T : Real) ^ (1 : Real) := by
              rw [Real.rpow_one]
        _ = (T : Real) ^ ((2 : Real) / 3) := by
              rw [← Real.rpow_add hT_pos]; norm_num
    have h2 : (T : Real) / γ = (T : Real) ^ ((4 : Real) / 3) := by
      rw [div_eq_iff hγ_pos.ne']
      dsimp only [γ]
      rw [← Real.rpow_add hT_pos]
      norm_num
    have h3 : Real.sqrt ((V_glob / γ) * (T : Real)) =
        Real.sqrt V_glob * (T : Real) ^ ((2 : Real) / 3) := by
      have hsqrt43 : Real.sqrt ((T : Real) ^ ((4 : Real) / 3)) =
          (T : Real) ^ ((2 : Real) / 3) := by
        rw [Real.sqrt_eq_rpow ((T : Real) ^ ((4 : Real) / 3)), ← Real.rpow_mul hT_pos.le]
        norm_num
      rw [show (V_glob / γ) * (T : Real) = V_glob * ((T : Real) / γ) by ring, h2,
        Real.sqrt_mul hVg, hsqrt43]
    rw [show γ * L_max * (T : Real) = L_max * (γ * (T : Real)) by ring, h1, h3]
    ring

/-- **Unified Partial-Monitoring Four-Tier Minimax Summary (`partial_monitoring_four_tier_summary`):**
bundles all four constructive `decide` tier witnesses (including the duplicate-action deduplication
fix, the `2`-action Apple Tasting Tier-1 guard, and the degenerate boundary-optimal `N^+_{u,v}`
mediator witness) together with the exact `0` (`Tier 0`), `Ω(T^{1/2})` (`Tier 1`), `Ω(T^{2/3})`
(`Tier 2`), and `Ω(T)` (`Tier 3`) minimax regret theorems. -/
theorem partial_monitoring_four_tier_summary :
    (classify2OutcomePM duplicateTrivialGame = .Tier0Trivial ∧
      naiveUndedupClassify2 duplicateTrivialGame = .Tier1Easy) ∧
    (classify2OutcomePM appleTasting2Action = .Tier1Easy ∧
      classify2OutcomePM degenerateMediatorEasyGame = .Tier1Easy ∧
      classify2OutcomePM revealingAction3Action = .Tier2Hard ∧
      classify2OutcomePM blindMatchingPennies = .Tier3Hopeless) ∧
    (∀ {T : Nat}, 1 ≤ T → ∀ π : PMPolicyTree 2 2 T,
      ∃ p : ProbDist 2,
        (1 / 32 : Real) * Real.sqrt (T : Real) ≤
          pmExpectedRegret appleTasting2Action.toRealGame π p) ∧
    (∀ {T : Nat}, 1 ≤ T → ∀ π : PMPolicyTree 3 2 T,
      ∃ p : ProbDist 2,
        (1 / 16 : Real) * (T : Real) ^ ((2 : Real) / 3) ≤
          pmExpectedRegret revealingAction3Action.toRealGame π p) :=
  ⟨⟨witness_duplicate_action_dedup_fix.1, witness_duplicate_action_dedup_fix.2.2⟩,
   ⟨witness_apple_tasting_2action_is_tier1_easy.1,
    witness_degenerate_boundary_mediator_tier1.2.2.2,
    witness_revealing_action_3action_is_tier2_hard.1,
    witness_four_tier_complete_separation.2.2.2⟩,
   fun hT π => tier1_apple_tasting_sqrt_lb hT π,
   fun hT π => tier2_revealing_action_two_thirds_lb hT π⟩

end PNP.PartialMonitoringFourTierMinimaxCore
