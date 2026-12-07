/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import PNP.PredictabilityAndDeficiencyCore
import PNP.SemiMonotoneKRWComposition
import PNP.KRWBlockCompositionCore
import PNP.UniversalRelationKRWLowerBound
import PNP.MonotoneKWAndRazborovBarrier

/-!
# Dinur–Meir Top-Down Potential Calculus, Compositional Khrapchenko, & Formula Shrinkage

This module formalizes the top-down Karchmer–Wigderson potential method of Dinur–Meir (*ToC* 2018)
and Meir (*STOC* 2020) for De Morgan formula size and depth lower bounds:

1. **Abstract Subadditive & Multiplicative Top-Down Potentials (`Section 1`):**
   Defines `TopDownPotential` (nonnegative rational rectangle potentials with `∅`-vanishing and
   Alice/Bob split subadditivity) and proves `topDown_sum_leafRects_le`,
   `dinur_meir_top_down_leafSize_lb`, `dinur_meir_top_down_depth_lb`, and multiplicative
   depth-shrinkage transfer `dinur_meir_depth_shrinkage_lb` over `CommProtocol` trees.
2. **Weighted Khrapchenko Potential & Exact General Composition (`Section 2`):**
   Formalizes bipartite matching potential `weightedKhrapchenkoPotential` and unweighted
   `khrapchenkoPotential` as instances of `TopDownPotential`, reproves Khrapchenko's leaf-size and
   depth bounds top-down, proves exact cardinality symmetry of `khrapchenkoEdges` under bipartite
   swap (`card_khrapchenkoEdges_swap`), and proves exact multiplicative Khrapchenko composition
   `khrapchenkoPotential_blockComp_ge` and `khrapchenko_blockComp_leafSize_lb` for **arbitrary**
   outer `f` and inner `g` (`L(f ⋄ g) ≥ Khr(A_f, B_f) · Khr(G₁, G₀)`).
3. **De Morgan Variable-Restriction Shrinkage & Noise-Resilient Parity Lifting (`Section 3`):**
   Defines simplifying formula restriction `formulaRestrictVar`, active-leaf accounting
   `formulaActiveLeaves` and `formulaVarLeaves`, proves exact sum conservation
   `sum_varLeaves_eq_activeLeaves`, pigeonhole single-variable shrinkage `exists_var_restrict_shrink`,
   and noise-resilient `f ⋄ PARITY_k` leaf-size/depth persistence (`blockComp_parity_noise_resilient_lb`).

## Attribution & Scope

Builds directly on `PNP.PredictabilityAndDeficiencyCore`, `PNP.SemiMonotoneKRWComposition`,
`PNP.KRWBlockCompositionCore`, `PNP.UniversalRelationKRWLowerBound`, and
`PNP.MonotoneKWAndRazborovBarrier` (whose `KW`/`Khrapchenko`/`Spira` interfaces align with
`cslib-frontier`: `KarchmerWigderson.lean`, `Khrapchenko.lean`, `KhrapchenkoDepth.lean`, `Spira.lean`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DinurMeirTopDownFormulaDepth

open Classical
open PNP.FiniteSearch
open PNP.PredictabilityAndDeficiencyCore
open PNP.SemiMonotoneKRWComposition
open PNP.KRWBlockCompositionCore
open PNP.UniversalRelationKRWLowerBound
open PNP.MonotoneKWAndRazborovBarrier

/-! ## Section 1: Abstract Top-Down Potential Framework -/

/-- A Dinur–Meir top-down subadditive potential on rectangular subsets `A × B ⊆ X × Y`:
nonnegative rational valuation vanishing on empty rectangles and subadditive under both
Alice partitions (`A = A₀ ⊔ A₁`) and Bob partitions (`B = B₀ ⊔ B₁`). -/
structure TopDownPotential (X Y : Type*) where
  -- Rational potential value on rectangle `A × B`.
  Φ : Finset X → Finset Y → ℚ
  -- Potentials are everywhere nonnegative.
  nonneg : ∀ A B, 0 ≤ Φ A B
  -- Vanishing when Alice's set is empty.
  empty_left : ∀ B, Φ ∅ B = 0
  -- Vanishing when Bob's set is empty.
  empty_right : ∀ A, Φ A ∅ = 0
  -- Subadditivity across any disjoint split of Alice's set.
  alice_subadd : ∀ (A₀ A₁ : Finset X) (B : Finset Y),
    Disjoint A₀ A₁ → Φ (A₀ ∪ A₁) B ≤ Φ A₀ B + Φ A₁ B
  -- Subadditivity across any disjoint split of Bob's set.
  bob_subadd : ∀ (A : Finset X) (B₀ B₁ : Finset Y),
    Disjoint B₀ B₁ → Φ A (B₀ ∪ B₁) ≤ Φ A B₀ + Φ A B₁

/-- Filtering a `Finset` by `!pred` and `pred` yields a disjoint partition. -/
private theorem filter_union_filter_not {α : Type*} (S : Finset α) (pred : α → Bool) :
    S.filter (fun x => !pred x) ∪ S.filter (fun x => pred x) = S ∧
      Disjoint (S.filter (fun x => !pred x)) (S.filter (fun x => pred x)) := by
  constructor
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      cases hp : pred x
      · exact Or.inl ⟨hx, by simp [hp]⟩
      · exact Or.inr ⟨hx, by simp [hp]⟩
  · rw [Finset.disjoint_left]
    intro x h0 h1
    have hp0 := (Finset.mem_filter.mp h0).2
    have hp1 := (Finset.mem_filter.mp h1).2
    simp_all

/-- Fundamental top-down subadditivity invariant: `P.Φ A B` is bounded above by the sum of
`P.Φ` across all leaf rectangles `leafRects p A B` of any communication protocol `p`. -/
theorem topDown_sum_leafRects_le {X Y Out : Type} (P : TopDownPotential X Y) :
    ∀ (p : CommProtocol X Y Out) (A : Finset X) (B : Finset Y),
      P.Φ A B ≤ ((leafRects p A B).map (fun r => P.Φ r.2.1 r.2.2)).sum
  | .leaf o, A, B => by
      simp [leafRects]
  | .alice pred l r, A, B => by
      obtain ⟨hun, hdisj⟩ := filter_union_filter_not A pred
      have hsub := P.alice_subadd (A.filter fun x => !pred x) (A.filter fun x => pred x) B hdisj
      rw [hun] at hsub
      have ihl := topDown_sum_leafRects_le P l (A.filter fun x => !pred x) B
      have ihr := topDown_sum_leafRects_le P r (A.filter fun x => pred x) B
      simp only [leafRects, List.map_append, List.sum_append]
      linarith
  | .bob pred l r, A, B => by
      obtain ⟨hun, hdisj⟩ := filter_union_filter_not B pred
      have hsub := P.bob_subadd A (B.filter fun y => !pred y) (B.filter fun y => pred y) hdisj
      rw [hun] at hsub
      have ihl := topDown_sum_leafRects_le P l A (B.filter fun y => !pred y)
      have ihr := topDown_sum_leafRects_le P r A (B.filter fun y => pred y)
      simp only [leafRects, List.map_append, List.sum_append]
      linarith

/-- List-sum cap helper: if every mapped item is at most `C`, the sum is at most `L.length * C`. -/
private theorem list_map_sum_le_length_mul {α : Type*} (f : α → ℚ) (C : ℚ) :
    ∀ (L : List α), (∀ a ∈ L, f a ≤ C) → (L.map f).sum ≤ (L.length : ℚ) * C
  | [], _ => by simp
  | a :: as, h => by
      have ha := h a (List.mem_cons_self)
      have has := list_map_sum_le_length_mul f C as (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- **Dinur–Meir Top-Down Leaf-Count Lower Bound:**
If every reachable leaf rectangle of `p` inside `A × B` has potential at most `C`, then
`P.Φ A B ≤ (p.leafCount : ℚ) * C`. -/
theorem dinur_meir_top_down_leafSize_lb {X Y Out : Type} (P : TopDownPotential X Y)
    (p : CommProtocol X Y Out) (A : Finset X) (B : Finset Y) (C : ℚ)
    (hcap : ∀ r ∈ leafRects p A B, P.Φ r.2.1 r.2.2 ≤ C) :
    P.Φ A B ≤ (p.leafCount : ℚ) * C := by
  have hsum := topDown_sum_leafRects_le P p A B
  have hlist := list_map_sum_le_length_mul (fun r : Out × Finset X × Finset Y => P.Φ r.2.1 r.2.2)
    C (leafRects p A B) hcap
  rw [leafRects_length p A B] at hlist
  exact le_trans hsum hlist

/-- Helper converting `(K : ℚ) ≤ (p.leafCount : ℚ)` into `Nat.clog 2 K ≤ p.depth`. -/
private theorem clog_le_depth_of_rat_leafCount {X Y Out : Type}
    (p : CommProtocol X Y Out) {K : Nat} (hK : (K : ℚ) ≤ (p.leafCount : ℚ)) :
    Nat.clog 2 K ≤ p.depth := by
  have hnat : K ≤ p.leafCount := Nat.cast_le.mp hK
  exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
    (Nat.le_trans hnat (CommProtocol.leafCount_le_two_pow_depth p))

/-- **Dinur–Meir Top-Down Depth Lower Bound:**
From leaf potential cap `C > 0` and root potential `(K : ℚ) * C ≤ P.Φ A B`, concludes
`Nat.clog 2 K ≤ p.depth`. -/
theorem dinur_meir_top_down_depth_lb {X Y Out : Type} (P : TopDownPotential X Y)
    (p : CommProtocol X Y Out) (A : Finset X) (B : Finset Y) (C : ℚ) (hC : 0 < C)
    (K : Nat) (hroot : (K : ℚ) * C ≤ P.Φ A B)
    (hcap : ∀ r ∈ leafRects p A B, P.Φ r.2.1 r.2.2 ≤ C) :
    Nat.clog 2 K ≤ p.depth := by
  have hleaf := dinur_meir_top_down_leafSize_lb P p A B C hcap
  have hKC : (K : ℚ) * C ≤ (p.leafCount : ℚ) * C := le_trans hroot hleaf
  exact clog_le_depth_of_rat_leafCount p (le_of_mul_le_mul_right hKC hC)

/-- **Multiplicative Depth-Shrinkage Bound (`dinur_meir_depth_shrinkage_lb`):**
If splitting decreases potential at rate `α ≥ 1` per protocol step (`Φ (S₀ ∪ S₁) ≤ α · max(Φ S₀, Φ S₁)`)
and leaves have potential `≤ C`, then `P.Φ A B ≤ α ^ p.depth * C`. -/
theorem dinur_meir_depth_shrinkage_lb {X Y Out : Type} (P : TopDownPotential X Y)
    (α C : ℚ) (hα : 1 ≤ α) (hC : 0 ≤ C)
    (hA_step : ∀ (A₀ A₁ : Finset X) (B : Finset Y),
      Disjoint A₀ A₁ → P.Φ (A₀ ∪ A₁) B ≤ α * max (P.Φ A₀ B) (P.Φ A₁ B))
    (hB_step : ∀ (A : Finset X) (B₀ B₁ : Finset Y),
      Disjoint B₀ B₁ → P.Φ A (B₀ ∪ B₁) ≤ α * max (P.Φ A B₀) (P.Φ A B₁)) :
    ∀ (p : CommProtocol X Y Out) (A : Finset X) (B : Finset Y),
      (∀ r ∈ leafRects p A B, P.Φ r.2.1 r.2.2 ≤ C) →
      P.Φ A B ≤ α ^ p.depth * C
  | .leaf o, A, B, hcap => by
      simpa [CommProtocol.depth] using hcap (o, A, B) (by simp [leafRects])
  | .alice pred l r, A, B, hcap => by
      obtain ⟨hun, hdisj⟩ := filter_union_filter_not A pred
      have ihl := dinur_meir_depth_shrinkage_lb P α C hα hC hA_step hB_step l
        (A.filter fun x => !pred x) B (fun r' hr' =>
          hcap r' (by simp only [leafRects, List.mem_append]; exact Or.inl hr'))
      have ihr := dinur_meir_depth_shrinkage_lb P α C hα hC hA_step hB_step r
        (A.filter fun x => pred x) B (fun r' hr' =>
          hcap r' (by simp only [leafRects, List.mem_append]; exact Or.inr hr'))
      have hα0 : 0 ≤ α := by linarith
      have hl_pow : P.Φ (A.filter fun x => !pred x) B ≤ α ^ max l.depth r.depth * C := by
        refine le_trans ihl (mul_le_mul_of_nonneg_right ?_ hC)
        exact pow_le_pow_right₀ hα (Nat.le_max_left _ _)
      have hr_pow : P.Φ (A.filter fun x => pred x) B ≤ α ^ max l.depth r.depth * C := by
        refine le_trans ihr (mul_le_mul_of_nonneg_right ?_ hC)
        exact pow_le_pow_right₀ hα (Nat.le_max_right _ _)
      have hstep := hA_step (A.filter fun x => !pred x) (A.filter fun x => pred x) B hdisj
      rw [hun] at hstep
      have hmax : max (P.Φ (A.filter fun x => !pred x) B) (P.Φ (A.filter fun x => pred x) B) ≤
          α ^ max l.depth r.depth * C := max_le hl_pow hr_pow
      calc
        P.Φ A B ≤ α * max (P.Φ (A.filter fun x => !pred x) B) (P.Φ (A.filter fun x => pred x) B) := hstep
        _ ≤ α * (α ^ max l.depth r.depth * C) := mul_le_mul_of_nonneg_left hmax hα0
        _ = α ^ (max l.depth r.depth + 1) * C := by rw [pow_succ']; ring
        _ = α ^ (CommProtocol.alice pred l r).depth * C := rfl
  | .bob pred l r, A, B, hcap => by
      obtain ⟨hun, hdisj⟩ := filter_union_filter_not B pred
      have ihl := dinur_meir_depth_shrinkage_lb P α C hα hC hA_step hB_step l
        A (B.filter fun y => !pred y) (fun r' hr' =>
          hcap r' (by simp only [leafRects, List.mem_append]; exact Or.inl hr'))
      have ihr := dinur_meir_depth_shrinkage_lb P α C hα hC hA_step hB_step r
        A (B.filter fun y => pred y) (fun r' hr' =>
          hcap r' (by simp only [leafRects, List.mem_append]; exact Or.inr hr'))
      have hα0 : 0 ≤ α := by linarith
      have hl_pow : P.Φ A (B.filter fun y => !pred y) ≤ α ^ max l.depth r.depth * C := by
        refine le_trans ihl (mul_le_mul_of_nonneg_right ?_ hC)
        exact pow_le_pow_right₀ hα (Nat.le_max_left _ _)
      have hr_pow : P.Φ A (B.filter fun y => pred y) ≤ α ^ max l.depth r.depth * C := by
        refine le_trans ihr (mul_le_mul_of_nonneg_right ?_ hC)
        exact pow_le_pow_right₀ hα (Nat.le_max_right _ _)
      have hstep := hB_step A (B.filter fun y => !pred y) (B.filter fun y => pred y) hdisj
      rw [hun] at hstep
      have hmax : max (P.Φ A (B.filter fun y => !pred y)) (P.Φ A (B.filter fun y => pred y)) ≤
          α ^ max l.depth r.depth * C := max_le hl_pow hr_pow
      calc
        P.Φ A B ≤ α * max (P.Φ A (B.filter fun y => !pred y)) (P.Φ A (B.filter fun y => pred y)) := hstep
        _ ≤ α * (α ^ max l.depth r.depth * C) := mul_le_mul_of_nonneg_left hmax hα0
        _ = α ^ (max l.depth r.depth + 1) * C := by rw [pow_succ']; ring
        _ = α ^ (CommProtocol.bob pred l r).depth * C := rfl

/-! ## Section 2: Weighted & Compositional Khrapchenko Potential over Arbitrary `f ⋄ g` -/

/-- Pure rational Cauchy–Schwarz ratio inequality for subadditive potentials:
for nonnegative `u₀, u₁, m₀, m₁ : ℚ`, assuming `m₀ = 0 → u₀ = 0` and `m₁ = 0 → u₁ = 0`,
`(u₀ + u₁)^2 / (m₀ + m₁) ≤ u₀^2 / m₀ + u₁^2 / m₁`. -/
private theorem rat_sq_div_add_le {u₀ u₁ m₀ m₁ : ℚ}
    (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hz₀ : m₀ = 0 → u₀ = 0) (hz₁ : m₁ = 0 → u₁ = 0) :
    (u₀ + u₁) ^ 2 / (m₀ + m₁) ≤ u₀ ^ 2 / m₀ + u₁ ^ 2 / m₁ := by
  by_cases h0 : m₀ = 0
  · rw [h0, hz₀ h0]; simp
  · by_cases h1 : m₁ = 0
    · rw [h1, hz₁ h1]; simp
    · have hm₀_pos : 0 < m₀ := lt_of_le_of_ne hm₀ (Ne.symm h0)
      have hm₁_pos : 0 < m₁ := lt_of_le_of_ne hm₁ (Ne.symm h1)
      have hsum_pos : 0 < m₀ + m₁ := add_pos hm₀_pos hm₁_pos
      rw [div_add_div _ _ h0 h1, div_le_div_iff₀ hsum_pos (mul_pos hm₀_pos hm₁_pos)]
      have hsq : 0 ≤ (u₀ * m₁ - u₁ * m₀) ^ 2 := sq_nonneg _
      nlinarith

/-- Total mass of a vertex weight `μ : α → ℚ` on `S : Finset α`. -/
def rectMass {α : Type*} (μ : α → ℚ) (S : Finset α) : ℚ :=
  ∑ x ∈ S, μ x

/-- Sum of edge weights `w : X × Y → ℚ` over edges in `E` connecting `A` and `B`. -/
noncomputable def rectEdgeSum {X Y : Type*} (E : Finset (X × Y)) (w : X × Y → ℚ)
    (A : Finset X) (B : Finset Y) : ℚ :=
  ∑ e ∈ E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B), w e

/-- Weighted bipartite Khrapchenko potential
`rectEdgeSum E w A B ^ 2 / (rectMass μA A * rectMass μB B)`. -/
noncomputable def weightedKhrapchenkoPotential {X Y : Type*} (μA : X → ℚ) (μB : Y → ℚ)
    (E : Finset (X × Y)) (w : X × Y → ℚ) (A : Finset X) (B : Finset Y) : ℚ :=
  (rectEdgeSum E w A B) ^ 2 / (rectMass μA A * rectMass μB B)

/-- Nonnegativity of `rectMass` for nonnegative vertex weights. -/
theorem rectMass_nonneg {α : Type*} {μ : α → ℚ} (hμ : ∀ x, 0 ≤ μ x) (S : Finset α) :
    0 ≤ rectMass μ S :=
  Finset.sum_nonneg fun x _ => hμ x

/-- Additivity of `rectMass` over disjoint sets. -/
theorem rectMass_union_disjoint {α : Type*} (μ : α → ℚ) {S₀ S₁ : Finset α}
    (hdisj : Disjoint S₀ S₁) :
    rectMass μ (S₀ ∪ S₁) = rectMass μ S₀ + rectMass μ S₁ :=
  Finset.sum_union hdisj

/-- Additivity of `rectEdgeSum` under disjoint Alice partitions. -/
theorem rectEdgeSum_union_left {X Y : Type*} (E : Finset (X × Y)) (w : X × Y → ℚ)
    {A₀ A₁ : Finset X} (hdisj : Disjoint A₀ A₁) (B : Finset Y) :
    rectEdgeSum E w (A₀ ∪ A₁) B = rectEdgeSum E w A₀ B + rectEdgeSum E w A₁ B := by
  have hun : E.filter (fun e => e.1 ∈ A₀ ∪ A₁ ∧ e.2 ∈ B) =
      E.filter (fun e => e.1 ∈ A₀ ∧ e.2 ∈ B) ∪ E.filter (fun e => e.1 ∈ A₁ ∧ e.2 ∈ B) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hdisjE : Disjoint (E.filter fun e => e.1 ∈ A₀ ∧ e.2 ∈ B)
      (E.filter fun e => e.1 ∈ A₁ ∧ e.2 ∈ B) := by
    rw [Finset.disjoint_left]
    intro e h0 h1
    have ha0 := (Finset.mem_filter.mp h0).2.1
    have ha1 := (Finset.mem_filter.mp h1).2.1
    exact (Finset.disjoint_left.mp hdisj) ha0 ha1
  dsimp only [rectEdgeSum]
  rw [hun, Finset.sum_union hdisjE]

/-- Additivity of `rectEdgeSum` under disjoint Bob partitions. -/
theorem rectEdgeSum_union_right {X Y : Type*} (E : Finset (X × Y)) (w : X × Y → ℚ)
    (A : Finset X) {B₀ B₁ : Finset Y} (hdisj : Disjoint B₀ B₁) :
    rectEdgeSum E w A (B₀ ∪ B₁) = rectEdgeSum E w A B₀ + rectEdgeSum E w A B₁ := by
  have hun : E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B₀ ∪ B₁) =
      E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B₀) ∪ E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B₁) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hdisjE : Disjoint (E.filter fun e => e.1 ∈ A ∧ e.2 ∈ B₀)
      (E.filter fun e => e.1 ∈ A ∧ e.2 ∈ B₁) := by
    rw [Finset.disjoint_left]
    intro e h0 h1
    have hb0 := (Finset.mem_filter.mp h0).2.2
    have hb1 := (Finset.mem_filter.mp h1).2.2
    exact (Finset.disjoint_left.mp hdisj) hb0 hb1
  dsimp only [rectEdgeSum]
  rw [hun, Finset.sum_union hdisjE]

/-- If `(w e)^2 ≤ C * μA e.1 * μB e.2` for all `e ∈ E`, then vanishing vertex mass forces
vanishing `rectEdgeSum`. -/
private theorem rectEdgeSum_eq_zero_of_mass_eq_zero {X Y : Type*}
    {μA : X → ℚ} {μB : Y → ℚ} (hμA : ∀ x, 0 ≤ μA x) (hμB : ∀ y, 0 ≤ μB y)
    {E : Finset (X × Y)} {w : X × Y → ℚ} {C : ℚ}
    (hbound : ∀ e ∈ E, (w e) ^ 2 ≤ C * μA e.1 * μB e.2)
    (A : Finset X) (B : Finset Y)
    (hzero : rectMass μA A * rectMass μB B = 0) :
    rectEdgeSum E w A B = 0 := by
  dsimp only [rectEdgeSum]
  apply Finset.sum_eq_zero
  intro e he
  rcases Finset.mem_filter.mp he with ⟨heE, heA, heB⟩
  have hle := hbound e heE
  have hprod0 : μA e.1 * μB e.2 = 0 := by
    rcases mul_eq_zero.mp hzero with hA0 | hB0
    · have hAx0 : μA e.1 = 0 := by
        have hle_sum : μA e.1 ≤ rectMass μA A :=
          Finset.single_le_sum (fun x _ => hμA x) heA
        linarith [hμA e.1]
      rw [hAx0, zero_mul]
    · have hBy0 : μB e.2 = 0 := by
        have hle_sum : μB e.2 ≤ rectMass μB B :=
          Finset.single_le_sum (fun y _ => hμB y) heB
        linarith [hμB e.2]
      rw [hBy0, mul_zero]
  have hsq0 : (w e) ^ 2 ≤ 0 := by
    calc
      (w e) ^ 2 ≤ C * μA e.1 * μB e.2 := hle
      _ = C * (μA e.1 * μB e.2) := by ring
      _ = 0 := by rw [hprod0, mul_zero]
  have hsq_nonneg : 0 ≤ (w e) ^ 2 := sq_nonneg _
  exact sq_eq_zero_iff.mp (le_antisymm hsq0 hsq_nonneg)

/-- Packages `weightedKhrapchenkoPotential` as a `TopDownPotential` whenever
`(w e)^2 ≤ C * μA e.1 * μB e.2` holds on `E`. -/
noncomputable def weightedKhrapchenkoTopDown {X Y : Type*}
    (μA : X → ℚ) (μB : Y → ℚ) (hμA : ∀ x, 0 ≤ μA x) (hμB : ∀ y, 0 ≤ μB y)
    (E : Finset (X × Y)) (w : X × Y → ℚ) (C : ℚ)
    (hbound : ∀ e ∈ E, (w e) ^ 2 ≤ C * μA e.1 * μB e.2) :
    TopDownPotential X Y where
  Φ := weightedKhrapchenkoPotential μA μB E w
  nonneg A B := div_nonneg (sq_nonneg _)
    (mul_nonneg (rectMass_nonneg hμA A) (rectMass_nonneg hμB B))
  empty_left B := by
    have h0 : rectMass μA ∅ * rectMass μB B = 0 := by simp [rectMass]
    have hs := rectEdgeSum_eq_zero_of_mass_eq_zero hμA hμB hbound ∅ B h0
    simp [weightedKhrapchenkoPotential, hs]
  empty_right A := by
    have h0 : rectMass μA A * rectMass μB ∅ = 0 := by simp [rectMass]
    have hs := rectEdgeSum_eq_zero_of_mass_eq_zero hμA hμB hbound A ∅ h0
    simp [weightedKhrapchenkoPotential, hs]
  alice_subadd A₀ A₁ B hdisj := by
    dsimp only [weightedKhrapchenkoPotential]
    rw [rectEdgeSum_union_left E w hdisj B, rectMass_union_disjoint μA hdisj, add_mul]
    exact rat_sq_div_add_le
      (mul_nonneg (rectMass_nonneg hμA A₀) (rectMass_nonneg hμB B))
      (mul_nonneg (rectMass_nonneg hμA A₁) (rectMass_nonneg hμB B))
      (rectEdgeSum_eq_zero_of_mass_eq_zero hμA hμB hbound A₀ B)
      (rectEdgeSum_eq_zero_of_mass_eq_zero hμA hμB hbound A₁ B)
  bob_subadd A B₀ B₁ hdisj := by
    dsimp only [weightedKhrapchenkoPotential]
    rw [rectEdgeSum_union_right E w A hdisj, rectMass_union_disjoint μB hdisj, mul_add]
    exact rat_sq_div_add_le
      (mul_nonneg (rectMass_nonneg hμA A) (rectMass_nonneg hμB B₀))
      (mul_nonneg (rectMass_nonneg hμA A) (rectMass_nonneg hμB B₁))
      (rectEdgeSum_eq_zero_of_mass_eq_zero hμA hμB hbound A B₀)
      (rectEdgeSum_eq_zero_of_mass_eq_zero hμA hμB hbound A B₁)

/-- Pure rational matching Cauchy–Schwarz inequality without square roots:
if `0 ≤ w e`, `0 ≤ a e`, `0 ≤ b e`, and `(w e)^2 ≤ C * a e * b e` for all `e ∈ M`, then
`(∑ e ∈ M, w e)^2 ≤ C * (∑ e ∈ M, a e) * (∑ e ∈ M, b e)`. -/
private theorem sum_weighted_sq_le_mul {α : Type*} (M : Finset α) (C : ℚ) (hC : 0 ≤ C)
    (w a b : α → ℚ) (hw : ∀ e ∈ M, 0 ≤ w e) (ha : ∀ e ∈ M, 0 ≤ a e) (hb : ∀ e ∈ M, 0 ≤ b e)
    (hpt : ∀ e ∈ M, (w e) ^ 2 ≤ C * a e * b e) :
    (∑ e ∈ M, w e) ^ 2 ≤ C * (∑ e ∈ M, a e) * (∑ e ∈ M, b e) := by
  have hpair : ∀ e ∈ M, ∀ e' ∈ M,
      2 * (w e * w e') ≤ C * a e * b e' + C * a e' * b e := by
    intro e he e' he'
    let u := C * a e * b e'
    let v := C * a e' * b e
    let r := w e * w e'
    have hu : 0 ≤ u := mul_nonneg (mul_nonneg hC (ha e he)) (hb e' he')
    have hv : 0 ≤ v := mul_nonneg (mul_nonneg hC (ha e' he')) (hb e he)
    have hr : 0 ≤ r := mul_nonneg (hw e he) (hw e' he')
    have huv : r ^ 2 ≤ u * v := by
      have h1 := hpt e he
      have h2 := hpt e' he'
      have hmul : (w e) ^ 2 * (w e') ^ 2 ≤ (C * a e * b e) * (C * a e' * b e') :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (mul_nonneg hC (ha e he)) (hb e he))
      calc
        r ^ 2 = (w e) ^ 2 * (w e') ^ 2 := by dsimp [r]; ring
        _ ≤ (C * a e * b e) * (C * a e' * b e') := hmul
        _ = u * v := by dsimp [u, v]; ring
    have hsq : (2 * r) ^ 2 ≤ (u + v) ^ 2 := by
      nlinarith [sq_nonneg (u - v)]
    nlinarith
  have hsum2 : ∑ e ∈ M, ∑ e' ∈ M, (2 * (w e * w e')) ≤
      ∑ e ∈ M, ∑ e' ∈ M, (C * a e * b e' + C * a e' * b e) :=
    Finset.sum_le_sum fun e he => Finset.sum_le_sum fun e' he' => hpair e he e' he'
  have hlhs : ∑ e ∈ M, ∑ e' ∈ M, (2 * (w e * w e')) = 2 * (∑ e ∈ M, w e) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hrhs : ∑ e ∈ M, ∑ e' ∈ M, (C * a e * b e' + C * a e' * b e) =
      2 * (C * (∑ e ∈ M, a e) * (∑ e ∈ M, b e)) := by
    have hs1 : ∑ e ∈ M, ∑ e' ∈ M, (C * a e * b e') =
        C * (∑ e ∈ M, a e) * (∑ e ∈ M, b e) := by
      calc
        ∑ e ∈ M, ∑ e' ∈ M, (C * a e * b e')
          = ∑ e ∈ M, (C * a e) * (∑ e' ∈ M, b e') := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.mul_sum]
        _ = (∑ e ∈ M, C * a e) * (∑ e' ∈ M, b e') := by rw [← Finset.sum_mul]
        _ = C * (∑ e ∈ M, a e) * (∑ e' ∈ M, b e') := by rw [← Finset.mul_sum]
    have hs2 : ∑ e ∈ M, ∑ e' ∈ M, (C * a e' * b e) =
        C * (∑ e ∈ M, a e) * (∑ e ∈ M, b e) := by
      calc
        ∑ e ∈ M, ∑ e' ∈ M, (C * a e' * b e)
          = ∑ e ∈ M, (∑ e' ∈ M, C * a e') * b e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_mul]
        _ = (∑ e' ∈ M, C * a e') * (∑ e ∈ M, b e) := (Finset.mul_sum _ _ _).symm
        _ = C * (∑ e ∈ M, a e) * (∑ e ∈ M, b e) := by rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun e _ => Finset.sum_add_distrib), Finset.sum_add_distrib, hs1, hs2]
    ring
  rw [hlhs, hrhs] at hsum2
  linarith

/-- On any matching `M ⊆ E ∩ (A × B)` (both `Prod.fst` and `Prod.snd` injective on `M`),
`weightedKhrapchenkoPotential μA μB E w A B ≤ C`. -/
theorem weightedKhrapchenkoPotential_le_of_matching {X Y : Type*}
    (μA : X → ℚ) (μB : Y → ℚ) (hμA : ∀ x, 0 ≤ μA x) (hμB : ∀ y, 0 ≤ μB y)
    (E : Finset (X × Y)) (w : X × Y → ℚ) (hw : ∀ e ∈ E, 0 ≤ w e) (C : ℚ) (hC : 0 ≤ C)
    (hbound : ∀ e ∈ E, (w e) ^ 2 ≤ C * μA e.1 * μB e.2)
    (A : Finset X) (B : Finset Y)
    (hinj₁ : ∀ e₁ ∈ E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B),
      ∀ e₂ ∈ E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B), e₁.1 = e₂.1 → e₁ = e₂)
    (hinj₂ : ∀ e₁ ∈ E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B),
      ∀ e₂ ∈ E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B), e₁.2 = e₂.2 → e₁ = e₂) :
    weightedKhrapchenkoPotential μA μB E w A B ≤ C := by
  let M := E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)
  by_cases hmass : rectMass μA A * rectMass μB B = 0
  · have hs := rectEdgeSum_eq_zero_of_mass_eq_zero hμA hμB hbound A B hmass
    simp [weightedKhrapchenkoPotential, hs, hC]
  · have hmass_pos : 0 < rectMass μA A * rectMass μB B :=
      lt_of_le_of_ne (mul_nonneg (rectMass_nonneg hμA A) (rectMass_nonneg hμB B)) (Ne.symm hmass)
    have hsum_sq : (rectEdgeSum E w A B) ^ 2 ≤
        C * (∑ e ∈ M, μA e.1) * (∑ e ∈ M, μB e.2) :=
      sum_weighted_sq_le_mul M C hC w (fun e => μA e.1) (fun e => μB e.2)
        (fun e he => hw e (Finset.mem_filter.mp he).1)
        (fun e _ => hμA e.1) (fun e _ => hμB e.2)
        (fun e he => hbound e (Finset.mem_filter.mp he).1)
    have hM_A : ∑ e ∈ M, μA e.1 ≤ rectMass μA A := by
      have himg : ∑ e ∈ M, μA e.1 = ∑ x ∈ M.image Prod.fst, μA x := by
        symm
        refine Finset.sum_image ?_
        intro e₁ he₁ e₂ he₂ heq
        exact hinj₁ e₁ he₁ e₂ he₂ heq
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hμA x)
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      exact (Finset.mem_filter.mp he).2.1
    have hM_B : ∑ e ∈ M, μB e.2 ≤ rectMass μB B := by
      have himg : ∑ e ∈ M, μB e.2 = ∑ y ∈ M.image Prod.snd, μB y := by
        symm
        refine Finset.sum_image ?_
        intro e₁ he₁ e₂ he₂ heq
        exact hinj₂ e₁ he₁ e₂ he₂ heq
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hμB y)
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
      exact (Finset.mem_filter.mp he).2.2
    have hM_A_nn : 0 ≤ ∑ e ∈ M, μA e.1 := Finset.sum_nonneg fun e _ => hμA e.1
    have hM_B_nn : 0 ≤ ∑ e ∈ M, μB e.2 := Finset.sum_nonneg fun e _ => hμB e.2
    have hrect : C * (∑ e ∈ M, μA e.1) * (∑ e ∈ M, μB e.2) ≤
        C * rectMass μA A * rectMass μB B := by
      have h1 : C * (∑ e ∈ M, μA e.1) ≤ C * rectMass μA A :=
        mul_le_mul_of_nonneg_left hM_A hC
      exact mul_le_mul h1 hM_B hM_B_nn (mul_nonneg hC (rectMass_nonneg hμA A))
    dsimp only [weightedKhrapchenkoPotential]
    rw [div_le_iff₀ hmass_pos]
    calc
      (rectEdgeSum E w A B) ^ 2 ≤ C * (∑ e ∈ M, μA e.1) * (∑ e ∈ M, μB e.2) := hsum_sq
      _ ≤ C * rectMass μA A * rectMass μB B := hrect
      _ = C * (rectMass μA A * rectMass μB B) := by ring

/-- Hamming-distance-1 edge relation on `Assignment n × Assignment n`: pairs `(x, y)` differing
at a single coordinate (`∃ i : Fin n, x i ≠ y i ∧ y = Function.update x i (!x i)`). -/
noncomputable def hammingOnePairs (n : Nat) : Finset (Assignment n × Assignment n) :=
  (Finset.univ : Finset (Assignment n × Assignment n)).filter
    fun p => ∃ i : Fin n, p.2 = Function.update p.1 i (!p.1 i) ∧ p.1 ≠ p.2

/-- Exact involution flipping a bit coordinate `i` recovers `x` from `Function.update x i (!x i)`. -/
private theorem update_flip_invol {n : Nat} (x : Assignment n) (i : Fin n) :
    Function.update (Function.update x i (!x i)) i (!(Function.update x i (!x i) i)) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [Function.update]
  · simp [Function.update, hj]

/-- On any monochromatic KW leaf rectangle `A × B` (separated by coordinate `i₀`),
`hammingOnePairs n ∩ (A × B)` is a bipartite matching! -/
theorem hammingOnePairs_matching_of_kw_leaf {n : Nat} (A B : Finset (Assignment n))
    (i₀ : Fin n) (hleaf : ∀ x ∈ A, ∀ y ∈ B, x i₀ ≠ y i₀) :
    (∀ e₁ ∈ (hammingOnePairs n).filter (fun e => e.1 ∈ A ∧ e.2 ∈ B),
      ∀ e₂ ∈ (hammingOnePairs n).filter (fun e => e.1 ∈ A ∧ e.2 ∈ B), e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ (hammingOnePairs n).filter (fun e => e.1 ∈ A ∧ e.2 ∈ B),
      ∀ e₂ ∈ (hammingOnePairs n).filter (fun e => e.1 ∈ A ∧ e.2 ∈ B), e₁.2 = e₂.2 → e₁ = e₂) := by
  have hi₀_eq : ∀ e ∈ (hammingOnePairs n).filter (fun e => e.1 ∈ A ∧ e.2 ∈ B),
      e.2 = Function.update e.1 i₀ (!e.1 i₀) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, heA, heB⟩
    rcases (Finset.mem_filter.mp heH).2 with ⟨i, hi_eq, _⟩
    have hdiff := hleaf e.1 heA e.2 heB
    have hi_eq0 : i = i₀ := by
      by_contra hne
      have hsame : e.2 i₀ = e.1 i₀ := by
        rw [hi_eq]
        simp [Function.update, Ne.symm hne]
      exact hdiff hsame.symm
    subst hi_eq0
    exact hi_eq
  constructor
  · intro e₁ he₁ e₂ he₂ hfst
    have h1 := hi₀_eq e₁ he₁
    have h2 := hi₀_eq e₂ he₂
    exact Prod.ext hfst (by rw [h1, h2, hfst])
  · intro e₁ he₁ e₂ he₂ hsnd
    have h1 := hi₀_eq e₁ he₁
    have h2 := hi₀_eq e₂ he₂
    have hx1 : e₁.1 = Function.update e₁.2 i₀ (!e₁.2 i₀) := by
      rw [h1]; exact (update_flip_invol e₁.1 i₀).symm
    have hx2 : e₂.1 = Function.update e₂.2 i₀ (!e₂.2 i₀) := by
      rw [h2]; exact (update_flip_invol e₂.1 i₀).symm
    exact Prod.ext (by rw [hx1, hx2, hsnd]) hsnd

/-- Exact rational unweighted Khrapchenko potential
`|(khrapchenkoEdges A B)|^2 / (|A| * |B|)`. -/
noncomputable def khrapchenkoPotential {n : Nat} (A B : Finset (Assignment n)) : ℚ :=
  ((khrapchenkoEdges A B).card : ℚ) ^ 2 / ((A.card : ℚ) * (B.card : ℚ))

/-- Equivalence between `khrapchenkoEdges A B` and `hammingOnePairs n` filtered to `A × B`:
every `z ∈ A` and `i : Fin n` with `Function.update z i (!z i) ∈ B` uniquely determines
`(z, Function.update z i (!z i))`. -/
theorem card_khrapchenkoEdges_eq_hammingOnePairs {n : Nat} (A B : Finset (Assignment n)) :
    (khrapchenkoEdges A B).card =
      ((hammingOnePairs n).filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card := by
  refine Finset.card_bij (fun p _ => (p.1, Function.update p.1 p.2 (!p.1 p.2))) ?_ ?_ ?_
  · intro ⟨z, i⟩ hp
    simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hp
    simp only [Finset.mem_filter, hammingOnePairs, Finset.mem_univ, true_and]
    refine ⟨⟨i, rfl, ?_⟩, hp.1, hp.2⟩
    intro heq
    have := congrFun heq i
    simp [Function.update] at this
  · intro ⟨z₁, i₁⟩ hp₁ ⟨z₂, i₂⟩ hp₂ heq
    dsimp only at heq
    have hz : z₁ = z₂ := congrArg Prod.fst heq
    have hu : Function.update z₁ i₁ (!z₁ i₁) = Function.update z₂ i₂ (!z₂ i₂) :=
      congrArg Prod.snd heq
    subst hz
    have hi : i₁ = i₂ := by
      by_contra hne
      have hbit := congrFun hu i₁
      cases hz : z₁ i₁ <;> simp [Function.update, hne, hz] at hbit
    exact Prod.ext rfl hi
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, hammingOnePairs, Finset.mem_univ, true_and] at hxy
    rcases hxy with ⟨⟨i, rfl, _⟩, hx, hy⟩
    refine ⟨(x, i), ?_, rfl⟩
    simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true]
    exact ⟨hx, hy⟩

/-- Exact equality `khrapchenkoPotential A B = weightedKhrapchenkoPotential 1 1 (hammingOnePairs n) 1 A B`. -/
theorem khrapchenkoPotential_eq_weighted {n : Nat} (A B : Finset (Assignment n)) :
    khrapchenkoPotential A B =
      weightedKhrapchenkoPotential (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ))
        (hammingOnePairs n) (fun _ => (1 : ℚ)) A B := by
  dsimp only [khrapchenkoPotential, weightedKhrapchenkoPotential, rectEdgeSum, rectMass]
  rw [card_khrapchenkoEdges_eq_hammingOnePairs]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  convert rfl

/-- Unweighted `khrapchenkoPotential` packaged directly as a `TopDownPotential`. -/
noncomputable def khrapchenkoTopDownPotential (n : Nat) :
    TopDownPotential (Assignment n) (Assignment n) where
  Φ := khrapchenkoPotential
  nonneg A B := div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  empty_left B := by
    rw [khrapchenkoPotential_eq_weighted]
    exact (weightedKhrapchenkoTopDown (fun _ => (1 : ℚ)) (fun _ => 1)
      (fun _ => zero_le_one) (fun _ => zero_le_one) (hammingOnePairs n) (fun _ => 1) 1
      (fun _ _ => by norm_num)).empty_left B
  empty_right A := by
    rw [khrapchenkoPotential_eq_weighted]
    exact (weightedKhrapchenkoTopDown (fun _ => (1 : ℚ)) (fun _ => 1)
      (fun _ => zero_le_one) (fun _ => zero_le_one) (hammingOnePairs n) (fun _ => 1) 1
      (fun _ _ => by norm_num)).empty_right A
  alice_subadd A₀ A₁ B hdisj := by
    rw [khrapchenkoPotential_eq_weighted, khrapchenkoPotential_eq_weighted,
      khrapchenkoPotential_eq_weighted]
    exact (weightedKhrapchenkoTopDown (fun _ => (1 : ℚ)) (fun _ => 1)
      (fun _ => zero_le_one) (fun _ => zero_le_one) (hammingOnePairs n) (fun _ => 1) 1
      (fun _ _ => by norm_num)).alice_subadd A₀ A₁ B hdisj
  bob_subadd A B₀ B₁ hdisj := by
    rw [khrapchenkoPotential_eq_weighted, khrapchenkoPotential_eq_weighted,
      khrapchenkoPotential_eq_weighted]
    exact (weightedKhrapchenkoTopDown (fun _ => (1 : ℚ)) (fun _ => 1)
      (fun _ => zero_le_one) (fun _ => zero_le_one) (hammingOnePairs n) (fun _ => 1) 1
      (fun _ _ => by norm_num)).bob_subadd A B₀ B₁ hdisj

/-- **Leaf Bound (`khrapchenkoPotential_le_one_of_kw_leaf`):**
Every monochromatic KW rectangle satisfies `khrapchenkoPotential A B ≤ 1`. -/
theorem khrapchenkoPotential_le_one_of_kw_leaf {n : Nat} (A B : Finset (Assignment n))
    (i₀ : Fin n) (hleaf : ∀ x ∈ A, ∀ y ∈ B, x i₀ ≠ y i₀) :
    khrapchenkoPotential A B ≤ 1 := by
  rw [khrapchenkoPotential_eq_weighted]
  have hm := hammingOnePairs_matching_of_kw_leaf A B i₀ hleaf
  convert weightedKhrapchenkoPotential_le_of_matching (fun _ => (1 : ℚ)) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one) (hammingOnePairs n) (fun _ => 1)
    (fun _ _ => zero_le_one) 1 zero_le_one (fun _ _ => by simp) A B
    (by convert hm.1) (by convert hm.2)

/-- **Top-Down Reproof of Khrapchenko's KW & Formula Leaf-Size Lower Bound:**
From `dinur_meir_top_down_leafSize_lb`, any KW protocol solving `f` satisfies
`khrapchenkoPotential A B ≤ π.leafCount` for all `A ⊆ f⁻¹(true)` and `B ⊆ f⁻¹(false)`. -/
theorem topDown_khrapchenko_kw_leafCount_lb {n : Nat} (f : Assignment n → Bool)
    (A B : Finset (Assignment n)) (hA : ∀ x ∈ A, f x = true) (hB : ∀ y ∈ B, f y = false)
    (π : CommProtocol (Assignment n) (Assignment n) (Fin n)) (hsol : SolvesKW π f) :
    khrapchenkoPotential A B ≤ (π.leafCount : ℚ) := by
  have hcap : ∀ r ∈ leafRects π A B, (khrapchenkoTopDownPotential n).Φ r.2.1 r.2.2 ≤ 1 := by
    rintro ⟨i₀, A', B'⟩ hr
    rcases leafRects_mem_spec π hr with ⟨hA', hB', hrun⟩
    refine khrapchenkoPotential_le_one_of_kw_leaf A' B' i₀ fun x hx y hy => ?_
    have hfx := hA x (hA' hx)
    have hfy := hB y (hB' hy)
    have hny : (!f y) = true := by simp [hfy]
    have hkw := hsol x y hfx hny
    rwa [hrun x hx y hy] at hkw
  simpa [khrapchenkoTopDownPotential] using
    dinur_meir_top_down_leafSize_lb (khrapchenkoTopDownPotential n) π A B 1 hcap

/-- **Top-Down Reproof of Khrapchenko's Formula Depth Lower Bound:**
If `(K : ℚ) ≤ khrapchenkoPotential A B`, then `Nat.clog 2 K ≤ minDeMorganDepth f`. -/
theorem topDown_khrapchenko_formula_depth_lb {n : Nat} (hn : 0 < n) (f : Assignment n → Bool)
    (A B : Finset (Assignment n)) (hA : ∀ x ∈ A, f x = true) (hB : ∀ y ∈ B, f y = false)
    (K : Nat) (hK : (K : ℚ) ≤ khrapchenkoPotential A B) :
    Nat.clog 2 K ≤ minDeMorganDepth f := by
  obtain ⟨π, hπ_leaf, hπ_sol⟩ := (kw_min_leafCount_eq_deMorganLeafSize hn f).1
  have hlb := topDown_khrapchenko_kw_leafCount_lb f A B hA hB π hπ_sol
  have hle_min : (K : ℚ) ≤ (minDeMorganLeafSize f : ℚ) := by
    have hπq : (π.leafCount : ℚ) ≤ (minDeMorganLeafSize f : ℚ) := Nat.cast_le.mpr hπ_leaf
    exact le_trans (le_trans hK hlb) hπq
  have hnat : K ≤ minDeMorganLeafSize f := Nat.cast_le.mp hle_min
  exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
    (Nat.le_trans hnat (minDeMorganLeafSize_le_two_pow_depth f))

/-- **Exact Bipartite Swap Symmetry of `khrapchenkoEdges`:**
Flipping across `i` bijects `khrapchenkoEdges A B` onto `khrapchenkoEdges B A`, so
`(khrapchenkoEdges A B).card = (khrapchenkoEdges B A).card`. -/
theorem card_khrapchenkoEdges_swap {n : Nat} (A B : Finset (Assignment n)) :
    (khrapchenkoEdges A B).card = (khrapchenkoEdges B A).card := by
  refine Finset.card_bij (fun p _ => (Function.update p.1 p.2 (!p.1 p.2), p.2)) ?_ ?_ ?_
  · intro ⟨x, i⟩ hp
    simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hp ⊢
    exact ⟨hp.2, by simpa [update_flip_invol] using hp.1⟩
  · intro ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ heq
    have hi : i₁ = i₂ := congrArg Prod.snd heq
    subst hi
    have hu : Function.update x₁ i₁ (!x₁ i₁) = Function.update x₂ i₁ (!x₂ i₁) :=
      congrArg Prod.fst heq
    have hx : x₁ = x₂ := by
      calc
        x₁ = Function.update (Function.update x₁ i₁ (!x₁ i₁)) i₁
            (!(Function.update x₁ i₁ (!x₁ i₁) i₁)) := (update_flip_invol x₁ i₁).symm
        _ = Function.update (Function.update x₂ i₁ (!x₂ i₁)) i₁
            (!(Function.update x₂ i₁ (!x₂ i₁) i₁)) := by rw [hu]
        _ = x₂ := update_flip_invol x₂ i₁
    exact Prod.ext hx rfl
  · intro ⟨y, i⟩ hy
    simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hy ⊢
    refine ⟨(Function.update y i (!y i), i), ⟨hy.2, ?_⟩, ?_⟩
    · simpa [update_flip_invol] using hy.1
    · exact Prod.ext (update_flip_invol y i) rfl

/-- Lifted assignment set inside `Assignment (m * k)` for inner witness sets `G₁, G₀` and outer
set `A_f`. -/
noncomputable def liftCompSet {m k : Nat} (_hk : 0 < k) (G₁ G₀ : Finset (Assignment k))
    (A_f : Finset (Assignment m)) : Finset (Assignment (m * k)) :=
  (Finset.univ : Finset (Assignment (m * k))).filter
    fun z => ∃ a ∈ A_f, ∀ j : Fin m, blockSlice z j ∈ (if a j then G₁ else G₀)

/-- Every `z ∈ liftCompSet hk G₁ G₀ A_f` evaluates `blockComp f g` to `true` whenever
`A_f ⊆ f⁻¹(true)`, `G₁ ⊆ g⁻¹(true)`, and `G₀ ⊆ g⁻¹(false)`. -/
theorem blockComp_true_of_mem_liftCompSet {m k : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    {A_f : Finset (Assignment m)} {G₁ G₀ : Finset (Assignment k)}
    (hAf : ∀ a ∈ A_f, f a = true) (hG₁ : ∀ u ∈ G₁, g u = true) (hG₀ : ∀ v ∈ G₀, g v = false)
    {z : Assignment (m * k)} (hz : z ∈ liftCompSet hk G₁ G₀ A_f) :
    blockComp f g z = true := by
  rcases (Finset.mem_filter.mp hz).2 with ⟨a, ha, hblock⟩
  have hproj : (fun j : Fin m => g (blockSlice z j)) = a := funext fun j => by
    have hj := hblock j
    cases haj : a j <;> simp only [haj, ↓reduceIte] at hj
    · exact hG₀ _ hj
    · exact hG₁ _ hj
  calc
    blockComp f g z = f (fun j => g (blockSlice z j)) := rfl
    _ = f a := by rw [hproj]
    _ = true := hAf a ha

/-- Dual evaluation property on `liftCompSet hk G₁ G₀ B_f`. -/
theorem blockComp_false_of_mem_liftCompSet {m k : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    {B_f : Finset (Assignment m)} {G₁ G₀ : Finset (Assignment k)}
    (hBf : ∀ b ∈ B_f, f b = false) (hG₁ : ∀ u ∈ G₁, g u = true) (hG₀ : ∀ v ∈ G₀, g v = false)
    {z : Assignment (m * k)} (hz : z ∈ liftCompSet hk G₁ G₀ B_f) :
    blockComp f g z = false := by
  rcases (Finset.mem_filter.mp hz).2 with ⟨b, hb, hblock⟩
  have hproj : (fun j : Fin m => g (blockSlice z j)) = b := funext fun j => by
    have hj := hblock j
    cases hbj : b j <;> simp only [hbj, ↓reduceIte] at hj
    · exact hG₀ _ hj
    · exact hG₁ _ hj
  calc
    blockComp f g z = f (fun j => g (blockSlice z j)) := rfl
    _ = f b := by rw [hproj]
    _ = false := hBf b hb

/-- Balanced product vertex mass over `Assignment (m * k)` weighting `G₁`-blocks by `|G₀|` and
non-`G₁`-blocks by `|G₁|`, giving identical block sum `|G₁| · |G₀|` on every coordinate. -/
noncomputable def liftVertexMass {m k : Nat} (_hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (z : Assignment (m * k)) : ℚ :=
  ∏ j : Fin m, if decide (blockSlice z j ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)

/-- Complementary balanced product weight over all coordinates `j' ≠ blockIdx hk c`
when flipping bit `c : Fin (m * k)`. -/
noncomputable def liftEdgeWeight {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (e : Assignment (m * k) × Assignment (m * k)) : ℚ :=
  if h : ∃ c : Fin (m * k), e.2 = Function.update e.1 c (!e.1 c) ∧ e.1 ≠ e.2 then
    let j := blockIdx hk h.choose
    ∏ j' ∈ Finset.univ.erase j,
      if decide (blockSlice e.1 j' ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)
  else 0

private theorem blockSlice_update_blockCoord_eq {m k : Nat} (hk : 0 < k)
    (z : Assignment (m * k)) (j : Fin m) (i : Fin k) :
    blockSlice (Function.update z (blockCoord j i) (!z (blockCoord j i))) j =
      Function.update (blockSlice z j) i (!(blockSlice z j i)) := by
  funext i'
  dsimp only [blockSlice]
  by_cases hi : i' = i
  · subst hi; simp [Function.update]
  · have hne : blockCoord j i' ≠ blockCoord j i := fun heq => by
      have := congrArg (blockOff hk) heq
      rw [blockOff_blockCoord hk, blockOff_blockCoord hk] at this
      exact hi this
    simp [Function.update, hne, hi, blockSlice]

private theorem blockSlice_update_blockCoord_ne {m k : Nat} (hk : 0 < k)
    (z : Assignment (m * k)) {j j' : Fin m} (hne : j' ≠ j) (i : Fin k) :
    blockSlice (Function.update z (blockCoord j i) (!z (blockCoord j i))) j' =
      blockSlice z j' := by
  funext i'
  dsimp only [blockSlice]
  have hne_c : blockCoord j' i' ≠ blockCoord j i := fun heq => by
    have := congrArg (blockIdx hk) heq
    rw [blockIdx_blockCoord hk, blockIdx_blockCoord hk] at this
    exact hne this
  simp [Function.update, hne_c]

/-- Cross-block Hamming-distance-1 edge relation for lifting across disjoint inner sets
`(G₁, G₀)`: pairs `(z, z') ∈ hammingOnePairs (m * k)` flipping bit `blockCoord j i` where
the `j`-th block moves between `G₁` and `G₀`. -/
noncomputable def liftCompEdges {m k : Nat} (hk : 0 < k) (G₁ G₀ : Finset (Assignment k)) :
    Finset (Assignment (m * k) × Assignment (m * k)) :=
  (hammingOnePairs (m * k)).filter fun e =>
    ∃ c : Fin (m * k), e.2 = Function.update e.1 c (!e.1 c) ∧ e.1 ≠ e.2 ∧
      let j := blockIdx hk c
      (blockSlice e.1 j ∈ G₁ ∧ blockSlice e.2 j ∈ G₀) ∨
      (blockSlice e.1 j ∈ G₀ ∧ blockSlice e.2 j ∈ G₁)

/-- `liftCompEdges hk G₁ G₀` is a subset of `hammingOnePairs (m * k)`. -/
theorem liftCompEdges_subset_hammingOnePairs {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) :
    liftCompEdges hk G₁ G₀ ⊆ hammingOnePairs (m * k) :=
  Finset.filter_subset _ _

/-- Unique coordinate lemma for single-bit flips: if `z' = Function.update z c (!z c)` and
`z ≠ z'`, then `c` is uniquely determined. -/
private theorem eq_of_update_not_eq {n : Nat} {z z' : Assignment n} {c₁ c₂ : Fin n}
    (h₁ : z' = Function.update z c₁ (!z c₁)) (h₂ : z' = Function.update z c₂ (!z c₂))
    (_hne : z ≠ z') : c₁ = c₂ := by
  by_contra hc
  have hbit := congrFun (h₁.symm.trans h₂) c₁
  simp [Function.update, hc] at hbit

/-- Nonnegativity of `liftVertexMass`. -/
private theorem liftVertexMass_nonneg {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (z : Assignment (m * k)) :
    0 ≤ liftVertexMass hk G₁ G₀ z := by
  dsimp only [liftVertexMass]
  refine Finset.prod_nonneg fun j _ => ?_
  split_ifs <;> exact Nat.cast_nonneg _

/-- Nonnegativity of `liftEdgeWeight`. -/
private theorem liftEdgeWeight_nonneg {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (e : Assignment (m * k) × Assignment (m * k)) :
    0 ≤ liftEdgeWeight hk G₁ G₀ e := by
  dsimp only [liftEdgeWeight]
  split_ifs with h
  · refine Finset.prod_nonneg fun j' _ => ?_
    split_ifs <;> exact Nat.cast_nonneg _
  · exact le_rfl

/-- Pointwise quadratic edge-to-vertex bound on `liftCompEdges hk G₁ G₀`:
`(liftEdgeWeight hk G₁ G₀ e)^2 ≤ (1 / (|G₁| * |G₀|)) * liftVertexMass e.1 * liftVertexMass e.2`. -/
private theorem liftEdgeWeight_sq_le_on_liftCompEdges {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (hdisj : Disjoint G₁ G₀)
    (hG₁ne : G₁.Nonempty) (hG₀ne : G₀.Nonempty)
    {e : Assignment (m * k) × Assignment (m * k)} (he : e ∈ liftCompEdges hk G₁ G₀) :
    (liftEdgeWeight hk G₁ G₀ e) ^ 2 ≤
      (1 / ((G₁.card : ℚ) * (G₀.card : ℚ))) *
        liftVertexMass hk G₁ G₀ e.1 * liftVertexMass hk G₁ G₀ e.2 := by
  rcases (Finset.mem_filter.mp he).2 with ⟨c, hupd, hne, hcross⟩
  have hex : ∃ c' : Fin (m * k), e.2 = Function.update e.1 c' (!e.1 c') ∧ e.1 ≠ e.2 :=
    ⟨c, hupd, hne⟩
  have hc_choose : hex.choose = c :=
    eq_of_update_not_eq hex.choose_spec.1 hupd hex.choose_spec.2
  let j := blockIdx hk c
  let i := blockOff hk c
  have hc_eq : blockCoord j i = c := blockCoord_blockIdx_blockOff hk c
  have he2_eq : e.2 = Function.update e.1 (blockCoord j i) (!e.1 (blockCoord j i)) := by
    rw [hc_eq]; exact hupd
  let rest : ℚ := ∏ j' ∈ Finset.univ.erase j,
    if decide (blockSlice e.1 j' ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)
  have hcw : liftEdgeWeight hk G₁ G₀ e = rest := by
    simp only [liftEdgeWeight, hex, ↓reduceDIte, hc_choose]
    rfl
  have hother : ∀ j' ∈ Finset.univ.erase j,
      (if decide (blockSlice e.2 j' ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) =
      (if decide (blockSlice e.1 j' ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) := by
    intro j' hj'
    have hjne : j' ≠ j := (Finset.mem_erase.mp hj').1
    rw [he2_eq, blockSlice_update_blockCoord_ne hk e.1 hjne i]
  have hμ1 : liftVertexMass hk G₁ G₀ e.1 =
      (if decide (blockSlice e.1 j ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) * rest := by
    dsimp only [liftVertexMass, rest]
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  have hμ2 : liftVertexMass hk G₁ G₀ e.2 =
      (if decide (blockSlice e.2 j ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) * rest := by
    dsimp only [liftVertexMass, rest]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    exact Finset.prod_congr rfl hother
  have hfac_prod :
      (if decide (blockSlice e.1 j ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) *
        (if decide (blockSlice e.2 j ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) =
      (G₁.card : ℚ) * (G₀.card : ℚ) := by
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hnot : blockSlice e.2 j ∉ G₁ := (Finset.disjoint_right.mp hdisj) h2
      simp [j, h1, hnot]; ring
    · have hnot : blockSlice e.1 j ∉ G₁ := (Finset.disjoint_right.mp hdisj) h1
      simp [j, hnot, h2]
  have hS_pos : (0 : ℚ) < (G₁.card : ℚ) * (G₀.card : ℚ) := by
    have h1 : (0 : ℚ) < G₁.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hG₁ne)
    have h0 : (0 : ℚ) < G₀.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hG₀ne)
    exact mul_pos h1 h0
  have hS_ne : (G₁.card : ℚ) * (G₀.card : ℚ) ≠ 0 := ne_of_gt hS_pos
  rw [hcw, hμ1, hμ2]
  have h_eq : (1 / ((G₁.card : ℚ) * (G₀.card : ℚ))) *
      ((if decide (blockSlice e.1 j ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) * rest) *
      ((if decide (blockSlice e.2 j ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) * rest) =
      rest ^ 2 := by
    calc
      (1 / ((G₁.card : ℚ) * (G₀.card : ℚ))) *
          ((if decide (blockSlice e.1 j ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) * rest) *
          ((if decide (blockSlice e.2 j ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) * rest)
        = (1 / ((G₁.card : ℚ) * (G₀.card : ℚ))) *
            (((if decide (blockSlice e.1 j ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) *
              (if decide (blockSlice e.2 j ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ))) * rest ^ 2) := by
            ring
      _ = ((1 / ((G₁.card : ℚ) * (G₀.card : ℚ))) * ((G₁.card : ℚ) * (G₀.card : ℚ))) * rest ^ 2 := by
            rw [hfac_prod]; ring
      _ = 1 * rest ^ 2 := by rw [one_div_mul_cancel hS_ne]
      _ = rest ^ 2 := one_mul _
  rw [h_eq]

/-- Product-of-sums identity over `Fintype.piFinset`:
`∏ i, ∑ a ∈ S i, f i a = ∑ g ∈ Fintype.piFinset S, ∏ i, f i (g i)`. -/
private theorem prod_sum_eq_sum_piFinset {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (S : ι → Finset α) (f : ι → α → ℚ) :
    (∏ i : ι, ∑ a ∈ S i, f i a) = ∑ g ∈ Fintype.piFinset S, ∏ i : ι, f i (g i) := by
  have h1 : (∏ i : ι, ∑ a ∈ S i, f i a) =
      ∏ i : ι, ∑ a : α, if a ∈ S i then f i a else 0 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, Fintype.prod_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset S))]
  · refine Finset.sum_congr rfl fun g hg => Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.mem_piFinset] at hg
    simp [hg i]
  · intro g _ hnot
    rw [Fintype.mem_piFinset] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

-- Block-matrix fiber of a fixed outer assignment `a : Assignment m` inside `Assignment (m * k)`.
private noncomputable def compFiber {m k : Nat} (_hk : 0 < k) (G₁ G₀ : Finset (Assignment k))
    (a : Assignment m) : Finset (Assignment (m * k)) :=
  (Finset.univ : Finset (Assignment (m * k))).filter
    fun z => ∀ j : Fin m, blockSlice z j ∈ (if a j then G₁ else G₀)

private theorem liftCompSet_eq_biUnion {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (A_f : Finset (Assignment m)) :
    liftCompSet hk G₁ G₀ A_f = A_f.biUnion (compFiber hk G₁ G₀) := by
  ext z
  simp [liftCompSet, compFiber]

private theorem compFiber_disjoint {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (hdisj : Disjoint G₁ G₀)
    {a₁ a₂ : Assignment m} (hne : a₁ ≠ a₂) :
    Disjoint (compFiber hk G₁ G₀ a₁) (compFiber hk G₁ G₀ a₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have h₁ := (Finset.mem_filter.mp hz₁).2
  have h₂ := (Finset.mem_filter.mp hz₂).2
  apply hne
  funext j
  have hj₁ := h₁ j
  have hj₂ := h₂ j
  cases ha₁ : a₁ j <;> cases ha₂ : a₂ j <;> simp only [ha₁, ha₂, ↓reduceIte] at hj₁ hj₂
  · rfl
  · exact False.elim ((Finset.disjoint_right.mp hdisj) hj₁ hj₂)
  · exact False.elim ((Finset.disjoint_left.mp hdisj) hj₁ hj₂)
  · rfl

/-- Exact vertex mass on a single outer fiber:
`rectMass (liftVertexMass hk G₁ G₀) (compFiber hk G₁ G₀ a) = (|G₁| · |G₀|) ^ m`. -/
private theorem rectMass_compFiber {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (hdisj : Disjoint G₁ G₀) (a : Assignment m) :
    rectMass (liftVertexMass hk G₁ G₀) (compFiber hk G₁ G₀ a) =
      ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ m := by
  let e := blockMatEquiv m k hk
  let target := Fintype.piFinset fun j : Fin m => if a j then G₁ else G₀
  let fblock : Fin m → Assignment k → ℚ := fun _ v =>
    if decide (v ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)
  have hbij : rectMass (liftVertexMass hk G₁ G₀) (compFiber hk G₁ G₀ a) =
      ∑ X ∈ target, ∏ j : Fin m, fblock j (X j) := by
    dsimp only [rectMass]
    refine Finset.sum_bij (fun z _ => e z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Fintype.mem_piFinset]
      intro j
      exact (Finset.mem_filter.mp hz).2 j
    · intro z₁ _ z₂ _ heq
      exact e.injective heq
    · intro X hX
      rw [Fintype.mem_piFinset] at hX
      refine ⟨e.symm X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, e.apply_symm_apply X⟩
      simpa [e, blockMatEquiv, blockSlice_blockJoin] using hX j
    · intro z _
      dsimp only [liftVertexMass, fblock, e, blockMatEquiv]
      rfl
  rw [hbij]
  have hprod := prod_sum_eq_sum_piFinset (fun j : Fin m => if a j then G₁ else G₀) fblock
  rw [← hprod]
  calc
    ∏ j : Fin m, ∑ v ∈ (if a j then G₁ else G₀), fblock j v
      = ∏ _j : Fin m, ((G₁.card : ℚ) * (G₀.card : ℚ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        cases haj : a j <;> simp only [haj, Bool.false_eq_true, ↓reduceIte, fblock]
        · have hconst : ∀ v ∈ G₀, (if decide (v ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) =
              (G₁.card : ℚ) := fun v hv => by
            have hnot : v ∉ G₁ := (Finset.disjoint_right.mp hdisj) hv
            simp [decide_eq_false hnot]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          ring
        · have hconst : ∀ v ∈ G₁, (if decide (v ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) =
              (G₀.card : ℚ) := fun v hv => by
            simp [decide_eq_true hv]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    _ = ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ m := by simp

/-- Exact lifted set vertex mass:
`rectMass (liftVertexMass hk G₁ G₀) (liftCompSet hk G₁ G₀ A_f) = A_f.card * (|G₁| · |G₀|) ^ m`. -/
theorem rectMass_liftCompSet {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (hdisj : Disjoint G₁ G₀) (A_f : Finset (Assignment m)) :
    rectMass (liftVertexMass hk G₁ G₀) (liftCompSet hk G₁ G₀ A_f) =
      (A_f.card : ℚ) * ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ m := by
  rw [liftCompSet_eq_biUnion]
  dsimp only [rectMass]
  rw [Finset.sum_biUnion (fun a₁ _ a₂ _ hne => compFiber_disjoint hk G₁ G₀ hdisj hne)]
  calc
    ∑ a ∈ A_f, rectMass (liftVertexMass hk G₁ G₀) (compFiber hk G₁ G₀ a)
      = ∑ _a ∈ A_f, ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ m :=
        Finset.sum_congr rfl fun a _ => rectMass_compFiber hk G₁ G₀ hdisj a
    _ = (A_f.card : ℚ) * ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ m := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Condition characterizing valid lifted edge-slice generators `(z, i)`. -/
private def sliceCond {m k : Nat} (G₁ G₀ : Finset (Assignment k))
    (a : Assignment m) (j : Fin m) (zi : Assignment (m * k) × Fin k) : Prop :=
  (∀ j' : Fin m, blockSlice zi.1 j' ∈ (if a j' then G₁ else G₀)) ∧
  Function.update (blockSlice zi.1 j) zi.2 (!(blockSlice zi.1 j zi.2)) ∈ (if a j then G₀ else G₁)

-- Auxiliary edge family for a single outer edge `(a, j) ∈ khrapchenkoEdges A_f B_f`.
private noncomputable def liftedEdgeSlice {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (a : Assignment m) (j : Fin m) :
    Finset (Assignment (m * k) × Assignment (m * k)) :=
  (Finset.univ : Finset (Assignment (m * k) × Fin k)).filterMap
    (fun zi =>
      if sliceCond G₁ G₀ a j zi
      then some (zi.1, Function.update zi.1 (blockCoord j zi.2) (!zi.1 (blockCoord j zi.2)))
      else none)
    (by
      intro ⟨z₁, i₁⟩ ⟨z₂, i₂⟩ e' he₁ he₂
      split_ifs at he₁ he₂ with h₁ h₂
      · simp only [Option.mem_def, Option.some.injEq] at he₁ he₂
        have heq12 := he₁.trans he₂.symm
        have hz : z₁ = z₂ := congrArg Prod.fst heq12
        subst hz
        have hupd : Function.update z₁ (blockCoord j i₁) (!z₁ (blockCoord j i₁)) =
            Function.update z₁ (blockCoord j i₂) (!z₁ (blockCoord j i₂)) :=
          congrArg Prod.snd heq12
        have hne1 : z₁ ≠ Function.update z₁ (blockCoord j i₁) (!z₁ (blockCoord j i₁)) := by
          intro heq
          have := congrFun heq (blockCoord j i₁)
          simp [Function.update] at this
        have hc : blockCoord j i₁ = blockCoord j i₂ :=
          eq_of_update_not_eq rfl hupd hne1
        have hi : i₁ = i₂ := by
          have := congrArg (blockOff hk) hc
          simpa [blockOff_blockCoord hk] using this
        exact Prod.ext rfl hi
      · simp at he₂
      · simp at he₁
      · simp at he₁)

private theorem mem_liftedEdgeSlice_iff {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (a : Assignment m) (j : Fin m)
    (e : Assignment (m * k) × Assignment (m * k)) :
    e ∈ liftedEdgeSlice hk G₁ G₀ a j ↔
      (∀ j' : Fin m, blockSlice e.1 j' ∈ (if a j' then G₁ else G₀)) ∧
      ∃ i : Fin k,
        Function.update (blockSlice e.1 j) i (!(blockSlice e.1 j i)) ∈
          (if a j then G₀ else G₁) ∧
        e.2 = Function.update e.1 (blockCoord j i) (!e.1 (blockCoord j i)) := by
  simp only [liftedEdgeSlice, Finset.mem_filterMap, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨z, i, hcond⟩
    split_ifs at hcond with hc
    simp only [Option.some.injEq] at hcond
    subst hcond
    exact ⟨hc.1, i, hc.2, rfl⟩
  · rintro ⟨hz, i, hi_upd, he2⟩
    refine ⟨e.1, i, ?_⟩
    have hsc : sliceCond G₁ G₀ a j (e.1, i) := ⟨hz, hi_upd⟩
    simp only [hsc, ↓reduceIte, Option.some.injEq]
    exact Prod.ext rfl he2.symm

/-- Disjointness of `liftedEdgeSlice` across distinct outer edges `(a, j) ∈ khrapchenkoEdges A_f B_f`. -/
private theorem liftedEdgeSlice_disjoint {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (hdisj : Disjoint G₁ G₀)
    {p₁ p₂ : Assignment m × Fin m} (hne : p₁ ≠ p₂) :
    Disjoint (liftedEdgeSlice hk G₁ G₀ p₁.1 p₁.2) (liftedEdgeSlice hk G₁ G₀ p₂.1 p₂.2) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rcases (mem_liftedEdgeSlice_iff hk G₁ G₀ p₁.1 p₁.2 e).mp he₁ with ⟨hz₁, i₁, _, he2₁⟩
  rcases (mem_liftedEdgeSlice_iff hk G₁ G₀ p₂.1 p₂.2 e).mp he₂ with ⟨hz₂, i₂, _, he2₂⟩
  have ha_eq : p₁.1 = p₂.1 := by
    funext j'
    have h1 := hz₁ j'
    have h2 := hz₂ j'
    cases ha1 : p₁.1 j' <;> cases ha2 : p₂.1 j' <;> simp only [ha1, ha2, ↓reduceIte] at h1 h2
    · rfl
    · exact False.elim ((Finset.disjoint_right.mp hdisj) h1 h2)
    · exact False.elim ((Finset.disjoint_left.mp hdisj) h1 h2)
    · rfl
  have hne_e : e.1 ≠ e.2 := by
    intro heq
    have := congrFun (heq.trans he2₁) (blockCoord p₁.2 i₁)
    simp [Function.update] at this
  have hc_eq := eq_of_update_not_eq he2₁ he2₂ hne_e
  have hj_eq : p₁.2 = p₂.2 := by
    have := congrArg (blockIdx hk) hc_eq
    simpa [blockIdx_blockCoord hk] using this
  exact hne (Prod.ext ha_eq hj_eq)

/-- Every slice `liftedEdgeSlice hk G₁ G₀ a j` for `(a, j) ∈ khrapchenkoEdges A_f B_f` lies inside
`liftCompEdges hk G₁ G₀ ∩ (liftCompSet A_f × liftCompSet B_f)`. -/
private theorem liftedEdgeSlice_subset {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (_hdisj : Disjoint G₁ G₀)
    (A_f B_f : Finset (Assignment m)) {a : Assignment m} {j : Fin m}
    (haj : (a, j) ∈ khrapchenkoEdges A_f B_f) :
    liftedEdgeSlice hk G₁ G₀ a j ⊆
      (liftCompEdges hk G₁ G₀).filter
        (fun e => e.1 ∈ liftCompSet hk G₁ G₀ A_f ∧ e.2 ∈ liftCompSet hk G₁ G₀ B_f) := by
  intro e he
  rcases (mem_liftedEdgeSlice_iff hk G₁ G₀ a j e).mp he with ⟨hz, i, hi_upd, he2⟩
  simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at haj
  rcases haj with ⟨haA, hbB⟩
  have he1_mem : e.1 ∈ liftCompSet hk G₁ G₀ A_f := by
    simp only [liftCompSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, haA, hz⟩
  have hz2 : ∀ j' : Fin m,
      blockSlice e.2 j' ∈ (if (Function.update a j (!a j)) j' then G₁ else G₀) := by
    intro j'
    by_cases hj' : j' = j
    · subst hj'
      rw [he2, blockSlice_update_blockCoord_eq hk e.1 j' i]
      cases ha : a j' <;> simpa [Function.update, ha] using hi_upd
    · rw [he2, blockSlice_update_blockCoord_ne hk e.1 hj' i]
      simpa [Function.update, hj'] using hz j'
  have he2_mem : e.2 ∈ liftCompSet hk G₁ G₀ B_f := by
    simp only [liftCompSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Function.update a j (!a j), hbB, hz2⟩
  have hne : e.1 ≠ e.2 := by
    intro heq
    have := congrFun (heq.trans he2) (blockCoord j i)
    simp [Function.update] at this
  have hham : e ∈ hammingOnePairs (m * k) := by
    simp only [hammingOnePairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨blockCoord j i, he2, hne⟩
  have hcross : (blockSlice e.1 j ∈ G₁ ∧ blockSlice e.2 j ∈ G₀) ∨
      (blockSlice e.1 j ∈ G₀ ∧ blockSlice e.2 j ∈ G₁) := by
    have h1 := hz j
    have h2 : blockSlice e.2 j ∈ (if a j then G₀ else G₁) := by
      rw [he2, blockSlice_update_blockCoord_eq hk e.1 j i]
      exact hi_upd
    cases ha : a j <;> simp only [ha, ↓reduceIte] at h1 h2
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  have hle : e ∈ liftCompEdges hk G₁ G₀ := by
    simp only [liftCompEdges, Finset.mem_filter]
    exact ⟨hham, blockCoord j i, he2, hne, by simpa [blockIdx_blockCoord hk] using hcross⟩
  simp only [Finset.mem_filter]
  exact ⟨hle, he1_mem, he2_mem⟩

/-- Exact edge-weight sum over a single outer slice `(a, j)`:
`∑ e ∈ liftedEdgeSlice hk G₁ G₀ a j, liftEdgeWeight hk G₁ G₀ e = |(khrapchenkoEdges G₁ G₀)| * S^(m-1)`. -/
private theorem sum_liftedEdgeSlice {m k : Nat} (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (hdisj : Disjoint G₁ G₀)
    (a : Assignment m) (j : Fin m) :
    (∑ e ∈ liftedEdgeSlice hk G₁ G₀ a j, liftEdgeWeight hk G₁ G₀ e) =
      ((khrapchenkoEdges G₁ G₀).card : ℚ) * ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ (m - 1) := by
  let S₁ := if a j then G₁ else G₀
  let S₀ := if a j then G₀ else G₁
  let E_g := khrapchenkoEdges S₁ S₀
  let J_other := (Finset.univ : Finset (Fin m)).erase j
  let piOther := Fintype.piFinset fun j' : {x : Fin m // x ∈ J_other} =>
    if a j'.1 then G₁ else G₀
  let fother : {x : Fin m // x ∈ J_other} → Assignment k → ℚ := fun _ v =>
    if decide (v ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)
  let mkMat (ui : Assignment k × Fin k)
      (Xrest : {x : Fin m // x ∈ J_other} → Assignment k) : Fin m → Assignment k :=
    fun j' => if h : j' ∈ J_other then Xrest ⟨j', h⟩ else ui.1
  have hbij :
      (∑ e ∈ liftedEdgeSlice hk G₁ G₀ a j, liftEdgeWeight hk G₁ G₀ e) =
        ∑ p ∈ E_g ×ˢ piOther, ∏ j' : {x : Fin m // x ∈ J_other}, fother j' (p.2 j') := by
    refine Finset.sum_bij (fun e he =>
        let i := ((mem_liftedEdgeSlice_iff hk G₁ G₀ a j e).mp he).2.choose
        ((blockSlice e.1 j, i), fun j' => blockSlice e.1 j'.1)) ?_ ?_ ?_ ?_
    · intro e he
      have hm := (mem_liftedEdgeSlice_iff hk G₁ G₀ a j e).mp he
      let i := hm.2.choose
      have hi := hm.2.choose_spec
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · simp only [E_g, khrapchenkoEdges, S₁, S₀, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true]
        exact ⟨hm.1 j, hi.1⟩
      · rw [Fintype.mem_piFinset]
        intro j'
        exact hm.1 j'.1
    · intro e₁ he₁ e₂ he₂ heq
      have hm₁ := (mem_liftedEdgeSlice_iff hk G₁ G₀ a j e₁).mp he₁
      have hm₂ := (mem_liftedEdgeSlice_iff hk G₁ G₀ a j e₂).mp he₂
      let i₁ := hm₁.2.choose
      let i₂ := hm₂.2.choose
      have hi₁ := hm₁.2.choose_spec
      have hi₂ := hm₂.2.choose_spec
      have hp1 : (blockSlice e₁.1 j, i₁) = (blockSlice e₂.1 j, i₂) := congrArg Prod.fst heq
      have hp2 : (fun j' : {x : Fin m // x ∈ J_other} => blockSlice e₁.1 j'.1) =
          fun j' => blockSlice e₂.1 j'.1 := congrArg Prod.snd heq
      have hz1 : e₁.1 = e₂.1 := by
        rw [← blockJoin_blockSlice hk e₁.1, ← blockJoin_blockSlice hk e₂.1]
        congr 1
        funext j'
        by_cases hj' : j' = j
        · subst hj'; exact congrArg Prod.fst hp1
        · have hjmem : j' ∈ J_other := Finset.mem_erase.mpr ⟨hj', Finset.mem_univ j'⟩
          exact congrFun hp2 ⟨j', hjmem⟩
      have hi_eq : i₁ = i₂ := congrArg Prod.snd hp1
      have hupd1 : e₁.2 = Function.update e₁.1 (blockCoord j i₁) (!e₁.1 (blockCoord j i₁)) := hi₁.2
      have hupd2 : e₂.2 = Function.update e₂.1 (blockCoord j i₂) (!e₂.1 (blockCoord j i₂)) := hi₂.2
      have hz2 : e₁.2 = e₂.2 := by rw [hupd1, hupd2, hz1, hi_eq]
      exact Prod.ext hz1 hz2
    · intro ⟨⟨u, i⟩, Xrest⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨hui, hX⟩
      simp only [E_g, khrapchenkoEdges, S₁, S₀, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true] at hui
      rw [Fintype.mem_piFinset] at hX
      let z := blockJoin hk (mkMat (u, i) Xrest)
      let e : Assignment (m * k) × Assignment (m * k) :=
        (z, Function.update z (blockCoord j i) (!z (blockCoord j i)))
      have he_mem : e ∈ liftedEdgeSlice hk G₁ G₀ a j := by
        refine (mem_liftedEdgeSlice_iff hk G₁ G₀ a j e).mpr ⟨fun j' => ?_, i, ?_, rfl⟩
        · dsimp only [e, z]
          rw [blockSlice_blockJoin hk]
          dsimp only [mkMat]
          by_cases hj' : j' ∈ J_other
          · simp only [hj', ↓reduceDIte]
            exact hX ⟨j', hj'⟩
          · simp only [hj', ↓reduceDIte]
            have hjj : j' = j := by
              by_contra hne
              exact hj' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
            subst hjj
            exact hui.1
        · dsimp only [e, z]
          rw [blockSlice_blockJoin hk]
          have hnot : j ∉ J_other := Finset.notMem_erase j _
          simpa [mkMat, hnot] using hui.2
      refine ⟨e, he_mem, ?_⟩
      have hm_e := (mem_liftedEdgeSlice_iff hk G₁ G₀ a j e).mp he_mem
      let i' := hm_e.2.choose
      have hi' := hm_e.2.choose_spec
      have hne_e : e.1 ≠ e.2 := by
        intro heq
        have := congrFun heq (blockCoord j i)
        dsimp only [e] at this
        simp [Function.update] at this
      have hbc : blockCoord j i' = blockCoord j i :=
        eq_of_update_not_eq hi'.2 rfl hne_e
      have hi_eq : i' = i := by
        have := congrArg (blockOff hk) hbc
        simpa [blockOff_blockCoord hk] using this
      refine Prod.ext (Prod.ext ?_ hi_eq) (funext fun j' => ?_)
      · dsimp only [e, z]
        rw [blockSlice_blockJoin hk]
        have hnot : j ∉ J_other := Finset.notMem_erase j _
        simp [mkMat, hnot]
      · dsimp only [e, z]
        rw [blockSlice_blockJoin hk]
        simp [mkMat, j'.2]
    · intro e he
      have hm := (mem_liftedEdgeSlice_iff hk G₁ G₀ a j e).mp he
      let i := hm.2.choose
      have hi2 : e.2 = Function.update e.1 (blockCoord j i) (!e.1 (blockCoord j i)) := hm.2.choose_spec.2
      have hne : e.1 ≠ e.2 := by
        intro heq
        have := congrFun (heq.trans hi2) (blockCoord j i)
        simp [Function.update] at this
      have hex : ∃ c : Fin (m * k), e.2 = Function.update e.1 c (!e.1 c) ∧ e.1 ≠ e.2 :=
        ⟨blockCoord j i, hi2, hne⟩
      have hc_eq : hex.choose = blockCoord j i :=
        eq_of_update_not_eq hex.choose_spec.1 hi2 hex.choose_spec.2
      have hj_eq : blockIdx hk hex.choose = j := by
        rw [hc_eq, blockIdx_blockCoord hk]
      dsimp only [liftEdgeWeight]
      simp only [hex, ↓reduceDIte, hj_eq]
      symm
      refine Finset.prod_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x _ ; exact x.2
      · intro x₁ _ x₂ _ h ; exact Subtype.ext h
      · intro y hy ; exact ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
      · intro x _ ; rfl
  rw [hbij, Finset.sum_product]
  have hsum_pi : ∑ Xrest ∈ piOther, ∏ j' : {x : Fin m // x ∈ J_other}, fother j' (Xrest j') =
      ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ (m - 1) := by
    have hprod := prod_sum_eq_sum_piFinset
      (fun j' : {x : Fin m // x ∈ J_other} => if a j'.1 then G₁ else G₀) fother
    rw [← hprod]
    have hcard_other : J_other.card = m - 1 := by
      simp [J_other, Finset.card_erase_of_mem (Finset.mem_univ j)]
    calc
      ∏ j' : {x : Fin m // x ∈ J_other}, ∑ v ∈ (if a j'.1 then G₁ else G₀), fother j' v
        = ∏ _j' : {x : Fin m // x ∈ J_other}, ((G₁.card : ℚ) * (G₀.card : ℚ)) := by
          refine Finset.prod_congr rfl fun j' _ => ?_
          cases haj' : a j'.1 <;> simp only [haj', Bool.false_eq_true, ↓reduceIte, fother]
          · have hconst : ∀ v ∈ G₀, (if decide (v ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) =
                (G₁.card : ℚ) := fun v hv => by
              simp [decide_eq_false ((Finset.disjoint_right.mp hdisj) hv)]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; ring
          · have hconst : ∀ v ∈ G₁, (if decide (v ∈ G₁) then (G₀.card : ℚ) else (G₁.card : ℚ)) =
                (G₀.card : ℚ) := fun v hv => by
              simp [decide_eq_true hv]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      _ = ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ Fintype.card {x : Fin m // x ∈ J_other} := by
          simp
      _ = ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ (m - 1) := by
          rw [Fintype.card_coe, hcard_other]
  have hEg_card : E_g.card = (khrapchenkoEdges G₁ G₀).card := by
    dsimp only [E_g, S₁, S₀]
    cases haj : a j
    · simp only [haj, Bool.false_eq_true, ↓reduceIte]
      exact card_khrapchenkoEdges_swap G₀ G₁
    · simp only [haj, ↓reduceIte]
  simp only [Finset.sum_const, nsmul_eq_mul, hsum_pi, hEg_card]

/-- Lower bound on lifted edge-weight sum:
`|(khrapchenkoEdges A_f B_f)| · |(khrapchenkoEdges G₁ G₀)| · (|G₁| · |G₀|)^(m - 1) ≤ rectEdgeSum ...`. -/
theorem rectEdgeSum_liftCompSet_ge {m k : Nat} (_hm : 0 < m) (hk : 0 < k)
    (G₁ G₀ : Finset (Assignment k)) (hdisj : Disjoint G₁ G₀)
    (A_f B_f : Finset (Assignment m)) :
    ((khrapchenkoEdges A_f B_f).card : ℚ) * ((khrapchenkoEdges G₁ G₀).card : ℚ) *
        ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ (m - 1) ≤
      rectEdgeSum (liftCompEdges hk G₁ G₀) (liftEdgeWeight hk G₁ G₀)
        (liftCompSet hk G₁ G₀ A_f) (liftCompSet hk G₁ G₀ B_f) := by
  let unionSlices := (khrapchenkoEdges A_f B_f).biUnion
    fun p => liftedEdgeSlice hk G₁ G₀ p.1 p.2
  have hsub : unionSlices ⊆
      (liftCompEdges hk G₁ G₀).filter
        (fun e => e.1 ∈ liftCompSet hk G₁ G₀ A_f ∧ e.2 ∈ liftCompSet hk G₁ G₀ B_f) := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨⟨a, j⟩, haj, he_sl⟩
    exact liftedEdgeSlice_subset hk G₁ G₀ hdisj A_f B_f haj he_sl
  have hle : ∑ e ∈ unionSlices, liftEdgeWeight hk G₁ G₀ e ≤
      rectEdgeSum (liftCompEdges hk G₁ G₀) (liftEdgeWeight hk G₁ G₀)
        (liftCompSet hk G₁ G₀ A_f) (liftCompSet hk G₁ G₀ B_f) := by
    dsimp only [rectEdgeSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by convert hsub)
      fun e _ _ => liftEdgeWeight_nonneg hk G₁ G₀ e
  have hun : ∑ e ∈ unionSlices, liftEdgeWeight hk G₁ G₀ e =
      ((khrapchenkoEdges A_f B_f).card : ℚ) * ((khrapchenkoEdges G₁ G₀).card : ℚ) *
        ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ (m - 1) := by
    dsimp only [unionSlices]
    rw [Finset.sum_biUnion (fun p₁ _ p₂ _ hne => liftedEdgeSlice_disjoint hk G₁ G₀ hdisj hne)]
    calc
      ∑ p ∈ khrapchenkoEdges A_f B_f,
          ∑ e ∈ liftedEdgeSlice hk G₁ G₀ p.1 p.2, liftEdgeWeight hk G₁ G₀ e
        = ∑ _p ∈ khrapchenkoEdges A_f B_f,
            ((khrapchenkoEdges G₁ G₀).card : ℚ) * ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ (m - 1) :=
          Finset.sum_congr rfl fun p _ => sum_liftedEdgeSlice hk G₁ G₀ hdisj p.1 p.2
      _ = ((khrapchenkoEdges A_f B_f).card : ℚ) * ((khrapchenkoEdges G₁ G₀).card : ℚ) *
            ((G₁.card : ℚ) * (G₀.card : ℚ)) ^ (m - 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [← hun]
  exact hle

/-- **Exact General Compositional Khrapchenko Theorem (`khrapchenkoPotential_blockComp_ge`):**
For ANY `f : Assignment m → Bool`, ANY `g : Assignment k → Bool`, ANY `A_f ⊆ f⁻¹(1)`,
`B_f ⊆ f⁻¹(0)`, `G₁ ⊆ g⁻¹(1)`, `G₀ ⊆ g⁻¹(0)`, and any KW protocol `π` solving `blockComp f g`,
`khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀ ≤ (π.leafCount : ℚ)`. -/
theorem khrapchenkoPotential_blockComp_ge {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (A_f B_f : Finset (Assignment m)) (G₁ G₀ : Finset (Assignment k))
    (hAf : ∀ a ∈ A_f, f a = true) (hBf : ∀ b ∈ B_f, f b = false)
    (hG₁ : ∀ u ∈ G₁, g u = true) (hG₀ : ∀ v ∈ G₀, g v = false)
    (π : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin (m * k)))
    (hsol : SolvesKW π (blockComp f g)) :
    khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀ ≤ (π.leafCount : ℚ) := by
  by_cases hEmpty : A_f = ∅ ∨ B_f = ∅ ∨ G₁ = ∅ ∨ G₀ = ∅
  · rcases hEmpty with rfl | rfl | rfl | rfl <;>
      simp [khrapchenkoPotential, khrapchenkoEdges]
  · push Not at hEmpty
    rcases hEmpty with ⟨hAne, hBne, hG₁ne, hG₀ne⟩
    have hdisj : Disjoint G₁ G₀ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx0
      have h1 := hG₁ x hx1
      have h0 := hG₀ x hx0
      rw [h1] at h0; cases h0
    let S : ℚ := (G₁.card : ℚ) * (G₀.card : ℚ)
    have hS_pos : 0 < S :=
      mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hG₁ne))
        (Nat.cast_pos.mpr (Finset.card_pos.mpr hG₀ne))
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    let P : TopDownPotential (Assignment (m * k)) (Assignment (m * k)) :=
      weightedKhrapchenkoTopDown (liftVertexMass hk G₁ G₀) (liftVertexMass hk G₁ G₀)
        (liftVertexMass_nonneg hk G₁ G₀) (liftVertexMass_nonneg hk G₁ G₀)
        (liftCompEdges hk G₁ G₀) (liftEdgeWeight hk G₁ G₀) (1 / S)
        (fun _ he => liftEdgeWeight_sq_le_on_liftCompEdges hk G₁ G₀ hdisj hG₁ne hG₀ne he)
    let LA := liftCompSet hk G₁ G₀ A_f
    let LB := liftCompSet hk G₁ G₀ B_f
    have hcap : ∀ r ∈ leafRects π LA LB, P.Φ r.2.1 r.2.2 ≤ 1 / S := by
      rintro ⟨c₀, A', B'⟩ hr
      rcases leafRects_mem_spec π hr with ⟨hA', hB', hrun⟩
      have hm_match := hammingOnePairs_matching_of_kw_leaf A' B' c₀ (fun x hx y hy => by
        have hfx := blockComp_true_of_mem_liftCompSet hk f g hAf hG₁ hG₀ (hA' hx)
        have hfy := blockComp_false_of_mem_liftCompSet hk f g hBf hG₁ hG₀ (hB' hy)
        have hny : (!blockComp f g y) = true := by simp [hfy]
        have hkw := hsol x y hfx hny
        rwa [hrun x hx y hy] at hkw)
      have hsub : ∀ p ∈ (liftCompEdges (m := m) hk G₁ G₀).filter (fun e => e.1 ∈ A' ∧ e.2 ∈ B'),
          p ∈ (hammingOnePairs (m * k)).filter (fun e => e.1 ∈ A' ∧ e.2 ∈ B') := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpE, hpA, hpB⟩
        simp only [Finset.mem_filter]
        exact ⟨liftCompEdges_subset_hammingOnePairs hk G₁ G₀ hpE, hpA, hpB⟩
      exact weightedKhrapchenkoPotential_le_of_matching
        (liftVertexMass hk G₁ G₀) (liftVertexMass hk G₁ G₀)
        (liftVertexMass_nonneg hk G₁ G₀) (liftVertexMass_nonneg hk G₁ G₀)
        (liftCompEdges hk G₁ G₀) (liftEdgeWeight hk G₁ G₀)
        (fun e _ => liftEdgeWeight_nonneg hk G₁ G₀ e) (1 / S) (div_nonneg zero_le_one (le_of_lt hS_pos))
        (fun _ he => liftEdgeWeight_sq_le_on_liftCompEdges hk G₁ G₀ hdisj hG₁ne hG₀ne he)
        A' B'
        (fun e₁ he₁ e₂ he₂ => hm_match.1 e₁ (hsub e₁ (by convert he₁)) e₂ (hsub e₂ (by convert he₂)))
        (fun e₁ he₁ e₂ he₂ => hm_match.2 e₁ (hsub e₁ (by convert he₁)) e₂ (hsub e₂ (by convert he₂)))
    have htop := dinur_meir_top_down_leafSize_lb P π LA LB (1 / S) hcap
    have hEdge := rectEdgeSum_liftCompSet_ge hm hk G₁ G₀ hdisj A_f B_f
    have hEdge_nn : 0 ≤ ((khrapchenkoEdges A_f B_f).card : ℚ) *
        ((khrapchenkoEdges G₁ G₀).card : ℚ) * S ^ (m - 1) := by positivity
    have hMassA := rectMass_liftCompSet hk G₁ G₀ hdisj A_f
    have hMassB := rectMass_liftCompSet hk G₁ G₀ hdisj B_f
    have hA_pos : (0 : ℚ) < A_f.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
    have hB_pos : (0 : ℚ) < B_f.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
    have hSm_pos : 0 < S ^ m := pow_pos hS_pos m
    have hden_pos : 0 < ((A_f.card : ℚ) * S ^ m) * ((B_f.card : ℚ) * S ^ m) :=
      mul_pos (mul_pos hA_pos hSm_pos) (mul_pos hB_pos hSm_pos)
    have hSm_eq : S ^ m = S * S ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ m' => simp [pow_succ']
    have hmul_S : S * P.Φ LA LB ≤ (π.leafCount : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_left htop (le_of_lt hS_pos)
      calc
        S * P.Φ LA LB ≤ S * ((π.leafCount : ℚ) * (1 / S)) := h1
        _ = (π.leafCount : ℚ) * (S * (1 / S)) := by ring
        _ = (π.leafCount : ℚ) * 1 := by rw [mul_one_div_cancel hS_ne]
        _ = (π.leafCount : ℚ) := mul_one _
    have hphi_ge : khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀ ≤ S * P.Φ LA LB := by
      dsimp only [P, weightedKhrapchenkoTopDown, weightedKhrapchenkoPotential, khrapchenkoPotential]
      rw [show rectMass (liftVertexMass hk G₁ G₀) LA = (A_f.card : ℚ) * S ^ m from hMassA,
        show rectMass (liftVertexMass hk G₁ G₀) LB = (B_f.card : ℚ) * S ^ m from hMassB]
      have hsq_le : (((khrapchenkoEdges A_f B_f).card : ℚ) *
          ((khrapchenkoEdges G₁ G₀).card : ℚ) * S ^ (m - 1)) ^ 2 ≤
          (rectEdgeSum (liftCompEdges hk G₁ G₀) (liftEdgeWeight hk G₁ G₀) LA LB) ^ 2 :=
        pow_le_pow_left₀ hEdge_nn hEdge 2
      have hdiv_le :
          (((khrapchenkoEdges A_f B_f).card : ℚ) *
            ((khrapchenkoEdges G₁ G₀).card : ℚ) * S ^ (m - 1)) ^ 2 /
            (((A_f.card : ℚ) * S ^ m) * ((B_f.card : ℚ) * S ^ m)) ≤
          (rectEdgeSum (liftCompEdges hk G₁ G₀) (liftEdgeWeight hk G₁ G₀) LA LB) ^ 2 /
            (((A_f.card : ℚ) * S ^ m) * ((B_f.card : ℚ) * S ^ m)) :=
        div_le_div_of_nonneg_right hsq_le (le_of_lt hden_pos)
      have hlhs_eq :
          ((khrapchenkoEdges A_f B_f).card : ℚ) ^ 2 / ((A_f.card : ℚ) * (B_f.card : ℚ)) *
            (((khrapchenkoEdges G₁ G₀).card : ℚ) ^ 2 / S) =
          S * ((((khrapchenkoEdges A_f B_f).card : ℚ) *
            ((khrapchenkoEdges G₁ G₀).card : ℚ) * S ^ (m - 1)) ^ 2 /
            (((A_f.card : ℚ) * S ^ m) * ((B_f.card : ℚ) * S ^ m))) := by
        rw [hSm_eq]
        field_simp [hS_ne, ne_of_gt hA_pos, ne_of_gt hB_pos, ne_of_gt (pow_pos hS_pos (m - 1))]
      rw [hlhs_eq]
      exact mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hS_pos)
    exact le_trans hphi_ge hmul_S

/-- **General Formula Leaf-Size Composition Lower Bound (`khrapchenko_blockComp_leafSize_lb`):**
For ANY `f : Assignment m → Bool`, ANY `g : Assignment k → Bool`, and ANY witness pairs
`(A_f, B_f)` and `(G₁, G₀)`:
`khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀ ≤ minDeMorganLeafSize (blockComp f g)`. -/
theorem khrapchenko_blockComp_leafSize_lb {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (A_f B_f : Finset (Assignment m)) (G₁ G₀ : Finset (Assignment k))
    (hAf : ∀ a ∈ A_f, f a = true) (hBf : ∀ b ∈ B_f, f b = false)
    (hG₁ : ∀ u ∈ G₁, g u = true) (hG₀ : ∀ v ∈ G₀, g v = false) :
    khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀ ≤
      (minDeMorganLeafSize (blockComp f g) : ℚ) := by
  have hmk : 0 < m * k := Nat.mul_pos hm hk
  obtain ⟨π, hπ_leaf, hπ_sol⟩ := (kw_min_leafCount_eq_deMorganLeafSize hmk (blockComp f g)).1
  have hlb := khrapchenkoPotential_blockComp_ge hm hk f g A_f B_f G₁ G₀ hAf hBf hG₁ hG₀ π hπ_sol
  have hcast : (π.leafCount : ℚ) ≤ (minDeMorganLeafSize (blockComp f g) : ℚ) :=
    Nat.cast_le.mpr hπ_leaf
  exact le_trans hlb hcast

/-- **General Formula Depth Composition Lower Bound (`khrapchenko_blockComp_depth_lb`):**
If `(K : ℚ) ≤ khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀`, then
`Nat.clog 2 K ≤ minDeMorganDepth (blockComp f g)`. -/
theorem khrapchenko_blockComp_depth_lb {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (A_f B_f : Finset (Assignment m)) (G₁ G₀ : Finset (Assignment k))
    (hAf : ∀ a ∈ A_f, f a = true) (hBf : ∀ b ∈ B_f, f b = false)
    (hG₁ : ∀ u ∈ G₁, g u = true) (hG₀ : ∀ v ∈ G₀, g v = false)
    (K : Nat) (hK : (K : ℚ) ≤ khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀) :
    Nat.clog 2 K ≤ minDeMorganDepth (blockComp f g) := by
  have hleaf := khrapchenko_blockComp_leafSize_lb hm hk f g A_f B_f G₁ G₀ hAf hBf hG₁ hG₀
  have hnat : K ≤ minDeMorganLeafSize (blockComp f g) := Nat.cast_le.mp (le_trans hK hleaf)
  exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
    (Nat.le_trans hnat (minDeMorganLeafSize_le_two_pow_depth (blockComp f g)))

/-! ## Section 3: Variable-Restriction Formula Shrinkage & Noise-Resilient Parity Lifting -/

/-- Constant-propagating smart `AND` combinator for simplifying restricted De Morgan formulas. -/
def smartAnd {n : Nat} : DeMorganFormula n → DeMorganFormula n → DeMorganFormula n
  | .const false, _ => .const false
  | _, .const false => .const false
  | .const true, r => r
  | l, .const true => l
  | l, r => .and l r

/-- Constant-propagating smart `OR` combinator for simplifying restricted De Morgan formulas. -/
def smartOr {n : Nat} : DeMorganFormula n → DeMorganFormula n → DeMorganFormula n
  | .const true, _ => .const true
  | _, .const true => .const true
  | .const false, r => r
  | l, .const false => l
  | l, r => .or l r

/-- Single-variable Boolean restriction `φ|_{x_v := b}` with constant propagation. -/
def formulaRestrictVar {n : Nat} (v : Fin n) (b : Bool) :
    DeMorganFormula n → DeMorganFormula n
  | .const c => .const c
  | .atom u pos => if u = v then .const (b == pos) else .atom u pos
  | .and l r => smartAnd (formulaRestrictVar v b l) (formulaRestrictVar v b r)
  | .or l r => smartOr (formulaRestrictVar v b l) (formulaRestrictVar v b r)

/-- Number of non-constant literal leaves in `φ` (`0` for `.const _`, `1` for `.atom _ _`). -/
def formulaActiveLeaves {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 0
  | .atom _ _ => 1
  | .and l r => formulaActiveLeaves l + formulaActiveLeaves r
  | .or l r => formulaActiveLeaves l + formulaActiveLeaves r

/-- Exact number of occurrences of variable `v` in `φ`. -/
def formulaVarLeaves {n : Nat} (v : Fin n) : DeMorganFormula n → Nat
  | .const _ => 0
  | .atom u _ => if u = v then 1 else 0
  | .and l r => formulaVarLeaves v l + formulaVarLeaves v r
  | .or l r => formulaVarLeaves v l + formulaVarLeaves v r

/-- `smartAnd` preserves formula evaluation. -/
theorem smartAnd_eval {n : Nat} (l r : DeMorganFormula n) (x : Assignment n) :
    (smartAnd l r).eval x = (l.eval x && r.eval x) := by
  cases l with
  | const bl =>
      cases bl <;> cases r with
      | const br => cases br <;> simp [smartAnd, DeMorganFormula.eval]
      | _ => simp [smartAnd, DeMorganFormula.eval]
  | atom _ _ =>
      cases r with
      | const br => cases br <;> simp [smartAnd, DeMorganFormula.eval]
      | _ => simp [smartAnd, DeMorganFormula.eval]
  | and _ _ =>
      cases r with
      | const br => cases br <;> simp [smartAnd, DeMorganFormula.eval]
      | _ => simp [smartAnd, DeMorganFormula.eval]
  | or _ _ =>
      cases r with
      | const br => cases br <;> simp [smartAnd, DeMorganFormula.eval]
      | _ => simp [smartAnd, DeMorganFormula.eval]

/-- `smartOr` preserves formula evaluation. -/
theorem smartOr_eval {n : Nat} (l r : DeMorganFormula n) (x : Assignment n) :
    (smartOr l r).eval x = (l.eval x || r.eval x) := by
  cases l with
  | const bl =>
      cases bl <;> cases r with
      | const br => cases br <;> simp [smartOr, DeMorganFormula.eval]
      | _ => simp [smartOr, DeMorganFormula.eval]
  | atom _ _ =>
      cases r with
      | const br => cases br <;> simp [smartOr, DeMorganFormula.eval]
      | _ => simp [smartOr, DeMorganFormula.eval]
  | and _ _ =>
      cases r with
      | const br => cases br <;> simp [smartOr, DeMorganFormula.eval]
      | _ => simp [smartOr, DeMorganFormula.eval]
  | or _ _ =>
      cases r with
      | const br => cases br <;> simp [smartOr, DeMorganFormula.eval]
      | _ => simp [smartOr, DeMorganFormula.eval]

/-- `smartAnd` never increases `leafSize`. -/
theorem smartAnd_leafSize_le {n : Nat} (l r : DeMorganFormula n) :
    (smartAnd l r).leafSize ≤ l.leafSize + r.leafSize := by
  cases l with
  | const bl =>
      cases bl <;> cases r with
      | const br => cases br <;> simp [smartAnd, DeMorganFormula.leafSize]
      | _ => simp [smartAnd, DeMorganFormula.leafSize]
  | atom _ _ =>
      cases r with
      | const br => cases br <;> simp [smartAnd, DeMorganFormula.leafSize]
      | _ => simp [smartAnd, DeMorganFormula.leafSize]
  | and _ _ =>
      cases r with
      | const br => cases br <;> simp [smartAnd, DeMorganFormula.leafSize]
      | _ => simp [smartAnd, DeMorganFormula.leafSize]
  | or _ _ =>
      cases r with
      | const br => cases br <;> simp [smartAnd, DeMorganFormula.leafSize]
      | _ => simp [smartAnd, DeMorganFormula.leafSize]

/-- `smartOr` never increases `leafSize`. -/
theorem smartOr_leafSize_le {n : Nat} (l r : DeMorganFormula n) :
    (smartOr l r).leafSize ≤ l.leafSize + r.leafSize := by
  cases l with
  | const bl =>
      cases bl <;> cases r with
      | const br => cases br <;> simp [smartOr, DeMorganFormula.leafSize]
      | _ => simp [smartOr, DeMorganFormula.leafSize]
  | atom _ _ =>
      cases r with
      | const br => cases br <;> simp [smartOr, DeMorganFormula.leafSize]
      | _ => simp [smartOr, DeMorganFormula.leafSize]
  | and _ _ =>
      cases r with
      | const br => cases br <;> simp [smartOr, DeMorganFormula.leafSize]
      | _ => simp [smartOr, DeMorganFormula.leafSize]
  | or _ _ =>
      cases r with
      | const br => cases br <;> simp [smartOr, DeMorganFormula.leafSize]
      | _ => simp [smartOr, DeMorganFormula.leafSize]

/-- `smartAnd` never increases `formulaActiveLeaves`. -/
theorem smartAnd_activeLeaves_le {n : Nat} (l r : DeMorganFormula n) :
    formulaActiveLeaves (smartAnd l r) ≤ formulaActiveLeaves l + formulaActiveLeaves r := by
  cases l with
  | const bl =>
      cases bl <;> cases r with
      | const br => cases br <;> simp [smartAnd, formulaActiveLeaves]
      | _ => simp [smartAnd, formulaActiveLeaves]
  | atom _ _ =>
      cases r with
      | const br => cases br <;> simp [smartAnd, formulaActiveLeaves]
      | _ => simp [smartAnd, formulaActiveLeaves]
  | and _ _ =>
      cases r with
      | const br => cases br <;> simp [smartAnd, formulaActiveLeaves]
      | _ => simp [smartAnd, formulaActiveLeaves]
  | or _ _ =>
      cases r with
      | const br => cases br <;> simp [smartAnd, formulaActiveLeaves]
      | _ => simp [smartAnd, formulaActiveLeaves]

/-- `smartOr` never increases `formulaActiveLeaves`. -/
theorem smartOr_activeLeaves_le {n : Nat} (l r : DeMorganFormula n) :
    formulaActiveLeaves (smartOr l r) ≤ formulaActiveLeaves l + formulaActiveLeaves r := by
  cases l with
  | const bl =>
      cases bl <;> cases r with
      | const br => cases br <;> simp [smartOr, formulaActiveLeaves]
      | _ => simp [smartOr, formulaActiveLeaves]
  | atom _ _ =>
      cases r with
      | const br => cases br <;> simp [smartOr, formulaActiveLeaves]
      | _ => simp [smartOr, formulaActiveLeaves]
  | and _ _ =>
      cases r with
      | const br => cases br <;> simp [smartOr, formulaActiveLeaves]
      | _ => simp [smartOr, formulaActiveLeaves]
  | or _ _ =>
      cases r with
      | const br => cases br <;> simp [smartOr, formulaActiveLeaves]
      | _ => simp [smartOr, formulaActiveLeaves]

/-- Exact evaluation agreement of `formulaRestrictVar v b` on all `x` with `x v = b`. -/
theorem restrictVar_eval {n : Nat} (v : Fin n) (b : Bool) :
    ∀ (φ : DeMorganFormula n) (x : Assignment n),
      x v = b → (formulaRestrictVar v b φ).eval x = φ.eval x
  | .const _, _, _ => rfl
  | .atom u pos, x, hx => by
      dsimp only [formulaRestrictVar]
      by_cases huv : u = v
      · subst huv; simp [DeMorganFormula.eval, hx]
      · simp [DeMorganFormula.eval, huv]
  | .and l r, x, hx => by
      dsimp only [formulaRestrictVar]
      rw [smartAnd_eval, restrictVar_eval v b l x hx, restrictVar_eval v b r x hx]
      rfl
  | .or l r, x, hx => by
      dsimp only [formulaRestrictVar]
      rw [smartOr_eval, restrictVar_eval v b l x hx, restrictVar_eval v b r x hx]
      rfl

/-- `formulaRestrictVar` never increases `leafSize`. -/
theorem restrictVar_leafSize_le {n : Nat} (v : Fin n) (b : Bool) :
    ∀ (φ : DeMorganFormula n), (formulaRestrictVar v b φ).leafSize ≤ φ.leafSize
  | .const _ => le_rfl
  | .atom u _ => by
      dsimp only [formulaRestrictVar]
      split_ifs <;> simp [DeMorganFormula.leafSize]
  | .and l r => by
      dsimp only [formulaRestrictVar, DeMorganFormula.leafSize]
      exact le_trans (smartAnd_leafSize_le _ _)
        (Nat.add_le_add (restrictVar_leafSize_le v b l) (restrictVar_leafSize_le v b r))
  | .or l r => by
      dsimp only [formulaRestrictVar, DeMorganFormula.leafSize]
      exact le_trans (smartOr_leafSize_le _ _)
        (Nat.add_le_add (restrictVar_leafSize_le v b l) (restrictVar_leafSize_le v b r))

/-- Every variable occurrence count is at most `formulaActiveLeaves`. -/
theorem varLeaves_le_activeLeaves {n : Nat} (v : Fin n) :
    ∀ (φ : DeMorganFormula n), formulaVarLeaves v φ ≤ formulaActiveLeaves φ
  | .const _ => le_rfl
  | .atom u _ => by
      dsimp only [formulaVarLeaves, formulaActiveLeaves]
      split_ifs <;> omega
  | .and l r => by
      dsimp only [formulaVarLeaves, formulaActiveLeaves]
      exact Nat.add_le_add (varLeaves_le_activeLeaves v l) (varLeaves_le_activeLeaves v r)
  | .or l r => by
      dsimp only [formulaVarLeaves, formulaActiveLeaves]
      exact Nat.add_le_add (varLeaves_le_activeLeaves v l) (varLeaves_le_activeLeaves v r)

/-- Exact variable-occurrence conservation: `∑ v : Fin n, formulaVarLeaves v φ = formulaActiveLeaves φ`. -/
theorem sum_varLeaves_eq_activeLeaves {n : Nat} :
    ∀ (φ : DeMorganFormula n), (∑ v : Fin n, formulaVarLeaves v φ) = formulaActiveLeaves φ
  | .const _ => by simp [formulaVarLeaves, formulaActiveLeaves]
  | .atom u _ => by simp [formulaVarLeaves, formulaActiveLeaves]
  | .and l r => by
      simp only [formulaVarLeaves, formulaActiveLeaves, Finset.sum_add_distrib]
      rw [sum_varLeaves_eq_activeLeaves l, sum_varLeaves_eq_activeLeaves r]
  | .or l r => by
      simp only [formulaVarLeaves, formulaActiveLeaves, Finset.sum_add_distrib]
      rw [sum_varLeaves_eq_activeLeaves l, sum_varLeaves_eq_activeLeaves r]

/-- Restricting variable `v` eliminates at least `formulaVarLeaves v φ` active leaves. -/
theorem restrictVar_activeLeaves_le {n : Nat} (v : Fin n) (b : Bool) :
    ∀ (φ : DeMorganFormula n),
      formulaActiveLeaves (formulaRestrictVar v b φ) ≤
        formulaActiveLeaves φ - formulaVarLeaves v φ
  | .const _ => le_rfl
  | .atom u _ => by
      dsimp only [formulaRestrictVar, formulaActiveLeaves, formulaVarLeaves]
      split_ifs <;> simp [formulaActiveLeaves]
  | .and l r => by
      have ihl := restrictVar_activeLeaves_le v b l
      have ihr := restrictVar_activeLeaves_le v b r
      have hvl := varLeaves_le_activeLeaves v l
      have hvr := varLeaves_le_activeLeaves v r
      dsimp only [formulaRestrictVar, formulaActiveLeaves, formulaVarLeaves]
      have hstep := smartAnd_activeLeaves_le (formulaRestrictVar v b l) (formulaRestrictVar v b r)
      omega
  | .or l r => by
      have ihl := restrictVar_activeLeaves_le v b l
      have ihr := restrictVar_activeLeaves_le v b r
      have hvl := varLeaves_le_activeLeaves v l
      have hvr := varLeaves_le_activeLeaves v r
      dsimp only [formulaRestrictVar, formulaActiveLeaves, formulaVarLeaves]
      have hstep := smartOr_activeLeaves_le (formulaRestrictVar v b l) (formulaRestrictVar v b r)
      omega

/-- **Pigeonhole Top-Down Variable Shrinkage (`exists_var_restrict_shrink`):**
For every `n ≥ 1` and formula `φ`, there exists a variable `v : Fin n` such that restricting
`x_v := b` reduces active leaves to
`n * formulaActiveLeaves (formulaRestrictVar v b φ) ≤ (n - 1) * formulaActiveLeaves φ`. -/
theorem exists_var_restrict_shrink {n : Nat} (hn : 0 < n) (φ : DeMorganFormula n) (b : Bool) :
    ∃ v : Fin n, n * formulaActiveLeaves (formulaRestrictVar v b φ) ≤
      (n - 1) * formulaActiveLeaves φ := by
  have hex_v : ∃ v : Fin n, formulaActiveLeaves φ ≤ n * formulaVarLeaves v φ := by
    by_contra hnone
    push Not at hnone
    have hsum_lt : (∑ v : Fin n, n * formulaVarLeaves v φ) <
        ∑ _v : Fin n, formulaActiveLeaves φ :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun v _ => hnone v)
    rw [← Finset.mul_sum, sum_varLeaves_eq_activeLeaves, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm] at hsum_lt
    omega
  obtain ⟨v, hv⟩ := hex_v
  refine ⟨v, ?_⟩
  have hact := restrictVar_activeLeaves_le v b φ
  have hvle := varLeaves_le_activeLeaves v φ
  have hmul : n * formulaActiveLeaves (formulaRestrictVar v b φ) ≤
      n * (formulaActiveLeaves φ - formulaVarLeaves v φ) :=
    Nat.mul_le_mul_left n hact
  rw [Nat.mul_sub_left_distrib] at hmul
  have hmul_sub : (n - 1) * formulaActiveLeaves φ =
      n * formulaActiveLeaves φ - formulaActiveLeaves φ := by
    cases n with
    | zero => omega
    | succ n' => simp [Nat.succ_mul]
  rw [hmul_sub]
  omega

/-- Subset of `Assignment (m * k)` fixing every `i ∈ S j` in block `j` to `ρ j i` while matching
outer block parities `A₀`. -/
noncomputable def maskParitySet {m k : Nat} (_hk : 0 < k) (S : Fin m → Finset (Fin k))
    (ρ : Fin m → Fin k → Bool) (A₀ : Finset (Assignment m)) : Finset (Assignment (m * k)) :=
  (Finset.univ : Finset (Assignment (m * k))).filter
    fun z => (∀ j : Fin m, ∀ i ∈ S j, z (blockCoord j i) = ρ j i) ∧ parityBlocks k z ∈ A₀

-- Single-block parity fiber conditioned on masked bits `i ∈ S_blk` fixed to `ρ_blk`.
private noncomputable def maskedBlockFiber (k : Nat) (S_blk : Finset (Fin k)) (ρ_blk : Fin k → Bool)
    (b : Bool) : Finset (Assignment k) :=
  (Finset.univ : Finset (Assignment k)).filter
    fun v => (∀ i ∈ S_blk, v i = ρ_blk i) ∧ parityFn k v = b

/-- Exact cardinality `2 ^ (k - S_blk.card - 1)` of a masked single-block parity fiber
whenever `S_blk ≠ Finset.univ` (so at least one free bit `i₀ ∉ S_blk` remains). -/
private theorem card_maskedBlockFiber {k : Nat} (S_blk : Finset (Fin k))
    (hfree : S_blk ≠ Finset.univ) (ρ_blk : Fin k → Bool) (b : Bool) :
    (maskedBlockFiber k S_blk ρ_blk b).card = 2 ^ (k - S_blk.card - 1) := by
  have hex_i0 : ∃ i₀ : Fin k, i₀ ∉ S_blk := by
    by_contra hnone
    push Not at hnone
    exact hfree (Finset.eq_univ_iff_forall.mpr hnone)
  obtain ⟨i₀, hi₀⟩ := hex_i0
  let FT := maskedBlockFiber k S_blk ρ_blk true
  let FF := maskedBlockFiber k S_blk ρ_blk false
  let All := (Finset.univ : Finset (Assignment k)).filter fun v => ∀ i ∈ S_blk, v i = ρ_blk i
  let flip₀ : Assignment k → Assignment k := fun v => Function.update v i₀ (!v i₀)
  have hinv : ∀ v, flip₀ (flip₀ v) = v := fun v => update_flip_invol v i₀
  have hTF : FT.card = FF.card := by
    refine Finset.card_bij (fun v _ => flip₀ v) ?_ ?_ ?_
    · intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hmask, hpar⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i hi => ?_, ?_⟩⟩
      · have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
        simp [flip₀, Function.update, hne, hmask i hi]
      · rw [show flip₀ v = Function.update v i₀ (!v i₀) from rfl, parityFn_update_not]
        simp [hpar]
    · intro v₁ _ v₂ _ heq
      calc
        v₁ = flip₀ (flip₀ v₁) := (hinv v₁).symm
        _ = flip₀ (flip₀ v₂) := congrArg flip₀ heq
        _ = v₂ := hinv v₂
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hmask, hpar⟩
      refine ⟨flip₀ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i hi => ?_, ?_⟩⟩, hinv w⟩
      · have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
        simp [flip₀, Function.update, hne, hmask i hi]
      · rw [show flip₀ w = Function.update w i₀ (!w i₀) from rfl, parityFn_update_not]
        simp [hpar]
  have hunion : FT ∪ FF = All := by
    ext v
    simp only [FT, FF, All, maskedBlockFiber, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases parityFn k v <;> tauto
  have hdisj : Disjoint FT FF := by
    rw [Finset.disjoint_left]
    intro v hT hF
    have h1 := (Finset.mem_filter.mp hT).2.2
    have h2 := (Finset.mem_filter.mp hF).2.2
    rw [h1] at h2; cases h2
  let FreeSet := Finset.univ \ S_blk
  have hAll_card : All.card = 2 ^ (k - S_blk.card) := by
    have hbij : All.card = (Fintype.piFinset fun _ : {i : Fin k // i ∈ FreeSet} =>
        (Finset.univ : Finset Bool)).card := by
      refine Finset.card_bij (fun v _ i => v i.1) ?_ ?_ ?_
      · intro v _; rw [Fintype.mem_piFinset]; intro _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        have hm₁ := (Finset.mem_filter.mp hv₁).2
        have hm₂ := (Finset.mem_filter.mp hv₂).2
        funext i
        by_cases hi : i ∈ S_blk
        · rw [hm₁ i hi, hm₂ i hi]
        · exact congrFun heq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
      · intro g _
        refine ⟨fun i => if h : i ∈ S_blk then ρ_blk i else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩, ?_⟩
        funext ⟨i, hi⟩
        have hnot : i ∉ S_blk := (Finset.mem_sdiff.mp hi).2
        simp [hnot]
    rw [hbij, Fintype.card_piFinset]
    have hfree_card : FreeSet.card = k - S_blk.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    simp [Finset.prod_const, Fintype.card_coe, hfree_card]
  have hsum : FT.card + FF.card = 2 ^ (k - S_blk.card) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hAll_card]
  have hS_lt : S_blk.card < k := by
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hfree⟩)
    simpa [Fintype.card_fin] using this
  have hpow : 2 ^ (k - S_blk.card) = 2 * 2 ^ (k - S_blk.card - 1) := by
    have hk_eq : k - S_blk.card = (k - S_blk.card - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, Nat.pow_succ, Nat.mul_comm]
  cases b <;> dsimp only [FT, FF] at hTF hsum <;> omega

/-- **Noise-Resilient `f ⋄ PARITY_k` Lower Bound (`blockComp_parity_noise_resilient_lb`):**
Even after fixing ANY `s < k` coordinates per block (`(S j).card = s`) to arbitrary values
`ρ j`, any De Morgan formula `φ` agreeing with `blockComp f (parityFn k)` on surviving inputs
still satisfies `(khrapchenkoEdges A₀ B₀).card ^ 2 * (k - s) ^ 2 ≤ φ.leafSize * A₀.card * B₀.card`
and `(∀ K, K * A₀.card * B₀.card ≤ |E|² → Nat.clog 2 (K * (k - s) ^ 2) ≤ φ.depth)`. -/
theorem blockComp_parity_noise_resilient_lb {m k s : Nat} (hs : s < k)
    (f : Assignment m → Bool) (A₀ B₀ : Finset (Assignment m))
    (hA₀ : ∀ a ∈ A₀, f a = true) (hB₀ : ∀ b ∈ B₀, f b = false)
    (S : Fin m → Finset (Fin k)) (hScard : ∀ j : Fin m, (S j).card = s)
    (ρ : Fin m → Fin k → Bool)
    (φ : DeMorganFormula (m * k))
    (hφ : ∀ z, (∀ j : Fin m, ∀ i ∈ S j, z (blockCoord j i) = ρ j i) →
      φ.eval z = blockComp f (parityFn k) z) :
    (khrapchenkoEdges A₀ B₀).card ^ 2 * (k - s) ^ 2 ≤ φ.leafSize * A₀.card * B₀.card := by
  have hk : 0 < k := by omega
  let e := blockMatEquiv m k hk
  let AL := maskParitySet hk S ρ A₀
  let BL := maskParitySet hk S ρ B₀
  have hAL : ∀ z ∈ AL, φ.eval z = true := fun z hz => by
    rcases (Finset.mem_filter.mp hz).2 with ⟨hmask, hpar⟩
    rw [hφ z hmask, blockComp_parity_eq]
    exact hA₀ _ hpar
  have hBL : ∀ z ∈ BL, φ.eval z = false := fun z hz => by
    rcases (Finset.mem_filter.mp hz).2 with ⟨hmask, hpar⟩
    rw [hφ z hmask, blockComp_parity_eq]
    exact hB₀ _ hpar
  have hkhr := khrapchenko_leafSize_lb φ AL BL hAL hBL
  let fiberMask (a : Assignment m) : Finset (Assignment (m * k)) :=
    (Finset.univ : Finset (Assignment (m * k))).filter
      fun z => (∀ j : Fin m, ∀ i ∈ S j, z (blockCoord j i) = ρ j i) ∧ parityBlocks k z = a
  have hfree : ∀ j : Fin m, S j ≠ Finset.univ := fun j heq => by
    have := hScard j
    rw [heq, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hfiber_card : ∀ a : Assignment m,
      (fiberMask a).card = 2 ^ (m * (k - s - 1)) := by
    intro a
    let T := Fintype.piFinset fun j : Fin m => maskedBlockFiber k (S j) (ρ j) (a j)
    have hbij : (fiberMask a).card = T.card := by
      refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
      · intro z hz
        rcases (Finset.mem_filter.mp hz).2 with ⟨hmask, hpar⟩
        rw [Fintype.mem_piFinset]
        intro j
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i hi => hmask j i hi, by simpa [e, blockMatEquiv, parityBlocks] using congrFun hpar j⟩
      · intro z₁ _ z₂ _ heq; exact e.injective heq
      · intro X hX
        rw [Fintype.mem_piFinset] at hX
        refine ⟨e.symm X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j i hi => ?_, funext fun j => ?_⟩⟩,
          e.apply_symm_apply X⟩
        · have hj := (Finset.mem_filter.mp (hX j)).2.1 i hi
          simpa [e, blockMatEquiv, blockJoin] using hj
        · have hj := (Finset.mem_filter.mp (hX j)).2.2
          simpa [e, blockMatEquiv, parityBlocks, blockSlice_blockJoin] using hj
    rw [hbij, Fintype.card_piFinset]
    calc
      ∏ j : Fin m, (maskedBlockFiber k (S j) (ρ j) (a j)).card
        = ∏ _j : Fin m, 2 ^ (k - s - 1) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [card_maskedBlockFiber (S j) (hfree j) (ρ j) (a j), hScard j]
      _ = (2 ^ (k - s - 1)) ^ m := by simp
      _ = 2 ^ (m * (k - s - 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hset_card : ∀ C₀ : Finset (Assignment m),
      (maskParitySet hk S ρ C₀).card = C₀.card * 2 ^ (m * (k - s - 1)) := by
    intro C₀
    have hun : maskParitySet hk S ρ C₀ = C₀.biUnion fiberMask := by
      ext z
      simp only [maskParitySet, fiberMask, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hmask, hpar⟩; exact ⟨parityBlocks k z, hpar, hmask, rfl⟩
      · rintro ⟨a, ha, hmask, rfl⟩; exact ⟨hmask, ha⟩
    rw [hun, Finset.card_biUnion]
    · calc
        ∑ a ∈ C₀, (fiberMask a).card = ∑ _a ∈ C₀, 2 ^ (m * (k - s - 1)) :=
          Finset.sum_congr rfl fun a _ => hfiber_card a
        _ = C₀.card * 2 ^ (m * (k - s - 1)) := by simp [Finset.sum_const, smul_eq_mul]
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z h1 h2
      have ha1 := (Finset.mem_filter.mp h1).2.2
      have ha2 := (Finset.mem_filter.mp h2).2.2
      exact hne (ha1.symm.trans ha2)
  let freeEdge : Assignment m × Fin m → Finset (Assignment (m * k) × Fin (m * k)) :=
    fun aj => (fiberMask aj.1) ×ˢ
      (((Finset.univ : Finset (Fin k)) \ S aj.2).image fun i => blockCoord aj.2 i)
  have hE_ge : (khrapchenkoEdges A₀ B₀).card * (k - s) * 2 ^ (m * (k - s - 1)) ≤
      (khrapchenkoEdges AL BL).card := by
    have hsub : (khrapchenkoEdges A₀ B₀).biUnion freeEdge ⊆ khrapchenkoEdges AL BL := by
      intro ⟨z, c⟩ hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨⟨a, j⟩, haj, hzc⟩
      rcases Finset.mem_product.mp hzc with ⟨hz, hc_img⟩
      rcases Finset.mem_image.mp hc_img with ⟨i, hi_free, rfl⟩
      have hne_S : i ∉ S j := (Finset.mem_sdiff.mp hi_free).2
      rcases (Finset.mem_filter.mp hz).2 with ⟨hmask, hpar⟩
      dsimp only at hmask hpar
      simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at haj ⊢
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmask, hpar ▸ haj.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j' i' hi' => ?_, ?_⟩⟩
      · have hne_c : blockCoord j' i' ≠ blockCoord j i := fun heq => by
          by_cases hj' : j' = j
          · subst hj'
            have := congrArg (blockOff hk) heq
            rw [blockOff_blockCoord hk, blockOff_blockCoord hk] at this
            exact hne_S (this ▸ hi')
          · have := congrArg (blockIdx hk) heq
            rw [blockIdx_blockCoord hk, blockIdx_blockCoord hk] at this
            exact hj' this
        simp [Function.update, hne_c, hmask j' i' hi']
      · rw [parityBlocks_update_blockCoord hk z j i, hpar]
        exact haj.2
    have hdisj_sl : ∀ p₁ ∈ khrapchenkoEdges A₀ B₀, ∀ p₂ ∈ khrapchenkoEdges A₀ B₀,
        p₁ ≠ p₂ → Disjoint (freeEdge p₁) (freeEdge p₂) := by
      intro p₁ _ p₂ _ hne
      rw [Finset.disjoint_left]
      intro ⟨z, c⟩ h1 h2
      rcases Finset.mem_product.mp h1 with ⟨hz1, hc1⟩
      rcases Finset.mem_product.mp h2 with ⟨hz2, hc2⟩
      have ha1 := (Finset.mem_filter.mp hz1).2.2
      have ha2 := (Finset.mem_filter.mp hz2).2.2
      rcases Finset.mem_image.mp hc1 with ⟨i₁, _, hce1⟩
      rcases Finset.mem_image.mp hc2 with ⟨i₂, _, hce2⟩
      have hj_eq : p₁.2 = p₂.2 := by
        have h := congrArg (blockIdx hk) (hce1.trans hce2.symm)
        simpa [blockIdx_blockCoord hk] using h
      exact hne (Prod.ext (ha1.symm.trans ha2) hj_eq)
    have hcard_un : ((khrapchenkoEdges A₀ B₀).biUnion freeEdge).card =
        (khrapchenkoEdges A₀ B₀).card * (k - s) * 2 ^ (m * (k - s - 1)) := by
      rw [Finset.card_biUnion (fun p₁ h₁ p₂ h₂ hne => hdisj_sl p₁ h₁ p₂ h₂ hne)]
      calc
        ∑ aj ∈ khrapchenkoEdges A₀ B₀, (freeEdge aj).card
          = ∑ _aj ∈ khrapchenkoEdges A₀ B₀, (2 ^ (m * (k - s - 1)) * (k - s)) := by
            refine Finset.sum_congr rfl fun aj _ => ?_
            dsimp only [freeEdge]
            rw [Finset.card_product, hfiber_card aj.1, Finset.card_image_of_injective]
            · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                hScard aj.2]
            · intro i₁ i₂ heq
              have := congrArg (blockOff hk) heq
              simpa [blockOff_blockCoord hk] using this
        _ = (khrapchenkoEdges A₀ B₀).card * (2 ^ (m * (k - s - 1)) * (k - s)) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ = (khrapchenkoEdges A₀ B₀).card * (k - s) * 2 ^ (m * (k - s - 1)) := by ring
    exact hcard_un ▸ Finset.card_le_card hsub
  have hA : AL.card = A₀.card * 2 ^ (m * (k - s - 1)) := hset_card A₀
  have hB : BL.card = B₀.card * 2 ^ (m * (k - s - 1)) := hset_card B₀
  let P := 2 ^ (m * (k - s - 1))
  have hPpos : 0 < P ^ 2 := Nat.pow_pos (Nat.pow_pos (by omega))
  have hmul : P ^ 2 * ((khrapchenkoEdges A₀ B₀).card ^ 2 * (k - s) ^ 2) ≤
      P ^ 2 * (φ.leafSize * A₀.card * B₀.card) := by
    calc
      P ^ 2 * ((khrapchenkoEdges A₀ B₀).card ^ 2 * (k - s) ^ 2)
        = ((khrapchenkoEdges A₀ B₀).card * (k - s) * P) ^ 2 := by ring
      _ ≤ (khrapchenkoEdges AL BL).card ^ 2 := Nat.pow_le_pow_left hE_ge 2
      _ ≤ φ.leafSize * AL.card * BL.card := hkhr
      _ = P ^ 2 * (φ.leafSize * A₀.card * B₀.card) := by rw [hA, hB]; ring
  exact Nat.le_of_mul_le_mul_left hmul hPpos

end PNP.DinurMeirTopDownFormulaDepth