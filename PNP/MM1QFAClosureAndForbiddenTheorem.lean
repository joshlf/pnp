/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Computability.DFA
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import PNP.MO1QFAGroupAndSuccinctnessCore
import PNP.OneWayQuantumAutomataCore

/-!
# Measure-Many `1QFA` Closure Properties and `> 7/9` Forbidden Construction

Formalization of the Ambainis–Freivalds (`doi:10.1109/SFCS.1998.743469`, see also
Ambainis–Yakaryılmaz `doi:10.4171/AUTOMATA-2/17`) `> 7/9` characterization of Measure-Many
1-way quantum finite automata (`MM-1QFA`) together with the Brodsky–Pippenger
(`doi:10.1137/S0097539799353443`) closure and partial-order theory:

1. **Strict containment `MM-1QFA ⊂ Mixed 1QFA = REG` (`mm1qfa_strict_subset_mixed1qfa`):**
   Direct lift from `PNP.OneWayQuantumAutomata` paired with an explicit `2`-state reversible
   negative control failing to recognize `endsWithTrue`.
2. **`> 7/9` Forbidden-Construction Theorem (`mm1qfa_gt_seven_ninths_iff_rfa`):**
   Every bounded-error `MM-1QFA` with acceptance margin exceeding `7/9` (error `ε < 2/9`)
   forbids the irreversible loop gadget `q₁ →ₓ q₂ →ₓ q₂` on an active state `q₂`
   (`forbidden_not_gt_seven_ninths`), proved via partial linear halting splitting `Enon = U ⊕ D`
   and exact quadratic margin inequalities. Conversely, any DFA without this forbidden pattern
   compiles into a `0`-error permutation-reversible `MM-1QFA` (`no_forbidden_implies_rfa`).
3. **Optimal `7/9` threshold witness (`mm1qfa_seven_ninths_gap`):**
   Concrete `4`-state `MM-1QFA` for `a^* b^*` achieving acceptance probability `p ∈ (0.68, 0.69)`
   at the root of `p³ + p = 1` (`> 2/3`), while `a^* b^*` contains the forbidden construction
   and hence is outside `MM_{>7/9}`.
4. **Closure laws and the partial-order condition (`mm_closure_*`, `po_cond_necessary`, `po_min`):**
   Closure under complement (handling surviving non-halting mass via `Q ⊕ Q`), inverse
   homomorphism and left/right word quotient via deferred-measurement stage chambers, failure
   of homomorphism closure via `{a, b}^* c ↦ endsWithTrue`, necessity of the partial-order
   condition (`po_cond_necessary`), minimal-DFA preservation (`po_min`), intersection preservation
   (`inter_po`), and conditional intersection closure (`po_int`).
-/

set_option autoImplicit false

namespace PNP.MM1QFAClosureAndForbidden

open scoped BigOperators Matrix
open PNP.OneWayQuantumAutomata
open PNP.MO1QFAGroupAndSuccinctness
open PNP.SeparatingWordsPeriodsAndGroupAutomataCore

/-! ## Section 1: Strict Containment `MM-1QFA ⊂ Mixed 1QFA = REG` & Negative Control -/

private theorem ite_pos' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem ite_neg' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

/-- Explicit `2`-state reversible `MM-1QFA` flipping state and halting on `true`. -/
noncomputable def negControlTwoStateMM : OneWayQFA (Fin 2) Bool where
  init := 0
  dynamics := .measureMany
    (fun x => match x with
      | Sum.inl true => permUnitary (Equiv.swap 0 1)
      | _ => 1)
    {1} ∅ (Finset.disjoint_empty_right _)

/-- `negControlTwoStateMM` accepts `[true, false]` with probability `1`. -/
theorem negControlTwoStateMM_weight_true_false :
    negControlTwoStateMM.acceptanceWeight [true, false] = 1 := by
  let st : TapeSymbol Bool → Matrix.unitaryGroup (Fin 2) ℂ
    | Sum.inl true => permUnitary (Equiv.swap 0 1)
    | _ => 1
  have h1 : mmStep st {1} ∅ (basisKet (0 : Fin 2), 0, 0) (Sum.inr false) = (basisKet 0, 0, 0) := by
    refine Prod.ext (funext fun q => ?_) (Prod.ext ?_ ?_)
    · fin_cases q <;> simp [mmStep, st, projVec, basisKet]
    · simp [mmStep, st, subsetWeight, basisKet]
    · simp [mmStep, st, subsetWeight]
  have h2 : mmStep st {1} ∅ (basisKet (0 : Fin 2), 0, 0) (Sum.inl true) = (0, 1, 0) := by
    have hmv : (st (Sum.inl true)).val *ᵥ basisKet (0 : Fin 2) = basisKet 1 := by
      simp [st, permUnitary_mulVec_basis]
    refine Prod.ext (funext fun q => ?_) (Prod.ext ?_ ?_)
    · fin_cases q <;> simp [mmStep, hmv, projVec, basisKet]
    · simp [mmStep, hmv, subsetWeight, basisKet]
    · simp [mmStep, hmv, subsetWeight]
  change (mmRun st {1} ∅ (basisKet (0 : Fin 2), 0, 0) (markedWord [true, false])).2.1 = 1
  have hmw : markedWord [true, false] = [Sum.inr false, Sum.inl true, Sum.inl false, Sum.inr true] := rfl
  rw [hmw, mmRun, h1, mmRun, h2, mmRun_zero]

/-- `negControlTwoStateMM` fails to recognize `endsWithTrue` with bounded error. -/
theorem negControlTwoStateMM_not_recognizes_endsWithTrue :
    ¬ negControlTwoStateMM.RecognizesWithBoundedError endsWithTrue := by
  rintro ⟨ε, -, hε1, -, hLc⟩
  have hnotin : ([true, false] : List Bool) ∉ endsWithTrue := by
    rintro ⟨u, hu⟩
    have hlast := congrArg List.getLast? hu
    simp at hlast
  have hle := hLc [true, false] hnotin
  rw [negControlTwoStateMM_weight_true_false] at hle
  linarith

/-- Strict inclusion `MM-1QFA ⊂ Mixed 1QFA = REG` witnessed directly by `endsWithTrue` and the
`2`-state negative control `negControlTwoStateMM`. -/
theorem mm1qfa_strict_subset_mixed1qfa :
    (∀ {α : Type*} (L : Set (List α)), InMM1QFA L → InMixed1QFA L) ∧
    (∃ (L : Set (List Bool)), InMixed1QFA L ∧ ¬ InMM1QFA L) ∧
    ¬ negControlTwoStateMM.RecognizesWithBoundedError endsWithTrue ∧
    (∀ {α : Type} (L : Language α), InMixed1QFA L ↔ L.IsRegular) :=
  ⟨fun _ h => mm_recognizes_implies_mixed h,
   ⟨endsWithTrue, endsWithTrue_in_mixed1qfa, endsWithTrue_not_in_mm1qfa⟩,
   negControlTwoStateMM_not_recognizes_endsWithTrue,
   fun L => mixed1qfa_iff_regular L⟩

/-! ## Section 2: `> 7/9` Forbidden-Construction Theorem (`MM_{>7/9} = RFA`) -/

/-- Bounded-error recognition with explicit error upper bound `ε < 1 / 2`. -/
def RecognizesWithError {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (L : Set (List α)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε < 1 / 2 ∧
    (∀ w, w ∈ L → 1 - ε ≤ M.acceptanceWeight w) ∧
    (∀ w, w ∉ L → M.acceptanceWeight w ≤ ε)

/-- Language class `MM_{> 7/9}` recognized by some `MM-1QFA` with error `ε < 2 / 9`. -/
def InMM1QFA_gtSevenNinths {α : Type*} (L : Set (List α)) : Prop :=
  ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (ε : ℝ),
    ε < 2 / 9 ∧ M.IsMeasureMany ∧ RecognizesWithError M L ε

/-- A `OneWayQFA` is permutation-reversible (`IsPermReversible`) when its `measureMany` dynamics
uses a `permUnitary (permStep x)` for every tape symbol `x : TapeSymbol α`. -/
def IsPermReversible {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) : Prop :=
  ∃ (permStep : TapeSymbol α → Equiv.Perm Q) (accept reject : Finset Q)
    (hdisj : Disjoint accept reject),
    M.dynamics = .measureMany (fun x => permUnitary (permStep x)) accept reject hdisj

/-- Deterministic `0`-error Reversible Finite Automaton (`RFA`) language class. -/
def InRFA {α : Type*} (L : Set (List α)) : Prop :=
  ∃ (n : ℕ) (M : OneWayQFA (Fin n) α),
    IsPermReversible M ∧
    (∀ w, w ∈ L → M.acceptanceWeight w = 1) ∧
    (∀ w, w ∉ L → M.acceptanceWeight w = 0)

/-- Lifting an arbitrary finite-state reversible `MM-1QFA` to `InRFA L`. -/
theorem inRFA_of_fintype {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (hrev : IsPermReversible M) {L : Set (List α)}
    (hacc : ∀ w, w ∈ L → M.acceptanceWeight w = 1)
    (hrej : ∀ w, w ∉ L → M.acceptanceWeight w = 0) : InRFA L := by
  let e := Fintype.equivFin Q
  rcases hrev with ⟨permStep, accept, reject, hdisj, hd⟩
  have hrev' : IsPermReversible (reindexOneWayQFA e M) := by
    refine ⟨fun x => e.symm.trans ((permStep x).trans e),
      accept.map e.toEmbedding, reject.map e.toEmbedding,
      Finset.disjoint_map e.toEmbedding |>.mpr hdisj, ?_⟩
    change reindexDynamics e M.dynamics = _
    rw [hd]
    simp only [reindexDynamics]
    congr 1
    funext x
    apply Subtype.ext
    ext i j
    simp [reindexUnitary, permUnitary, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_eq]
    by_cases h : i = e ((permStep x) (e.symm j)) <;> simp [h]
  refine ⟨Fintype.card Q, reindexOneWayQFA e M, hrev', fun w hw => ?_, fun w hw => ?_⟩ <;>
    rw [reindexOneWayQFA_acceptanceWeight]
  · exact hacc w hw
  · exact hrej w hw

/-- Every `RFA` language lies in `MM_{> 7/9}` (at zero error `ε = 0 < 2 / 9`). -/
theorem rfa_implies_mm1qfa_gtSevenNinths {α : Type*} {L : Set (List α)} (h : InRFA L) :
    InMM1QFA_gtSevenNinths L := by
  rcases h with ⟨n, M, ⟨permStep, accept, reject, hdisj, hd⟩, hacc, hrej⟩
  exact ⟨n, M, 0, by norm_num, ⟨_, accept, reject, hdisj, hd⟩,
    le_rfl, by norm_num, fun w hw => by rw [hacc w hw]; norm_num, fun w hw => by rw [hrej w hw]⟩

/-- Ambainis–Freivalds forbidden construction inside a finite `DFA`: two distinct states `q₁ ≠ q₂`,
looping word `x`, and suffixes `y, z` such that `q₁ →ₓ q₂`, `q₂ →ₓ q₂`, `q₂ · y ∈ F`, `q₂ · z ∉ F`. -/
def HasForbiddenConstruction {α Q : Type*} (D : DFA α Q) : Prop :=
  ∃ (q₁ q₂ : Q) (x y z : List α),
    q₁ ≠ q₂ ∧ D.evalFrom q₁ x = q₂ ∧ D.evalFrom q₂ x = q₂ ∧
      D.evalFrom q₂ y ∈ D.accept ∧ D.evalFrom q₂ z ∉ D.accept

/-- Polarization helper: if a linear contraction `T` on an inner product space preserves the norm of
`u` and `⟨u, d⟩ = 0`, then `⟨T u, T d⟩ = 0`. -/
private theorem inner_eq_zero_of_isometry_add {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (hcontr : ∀ ξ : H, ‖T ξ‖ ≤ ‖ξ‖)
    {u d : H} (hu : ‖T u‖ = ‖u‖) (hperp : inner ℂ u d = 0) :
    inner ℂ (T u) (T d) = 0 := by
  set z : ℂ := inner ℂ (T u) (T d)
  by_contra hz
  have hinner_sq : ∀ w : H, (inner ℂ w w).re = ‖w‖ ^ 2 := fun w => by
    have h0 := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w)
    rw [← map_pow] at h0
    exact h0.trans (Complex.ofReal_re (‖w‖ ^ 2))
  have hnorm_id : ∀ (x y : H) (c : ℂ),
      ‖x + c • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (c * inner ℂ x y).re + Complex.normSq c * ‖y‖ ^ 2 := by
    intro x y c
    rw [← hinner_sq (x + c • y)]
    have h1 : inner ℂ (x + c • y) (x + c • y) =
        inner ℂ x x + c * inner ℂ x y + star c * inner ℂ y x + (star c * c) * inner ℂ y y := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, starRingEnd_apply]
      ring
    rw [h1]
    have hsym : (star c * inner ℂ y x).re = (c * inner ℂ x y).re := by
      rw [← inner_conj_symm x y, Complex.star_def, starRingEnd_apply]
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hns : ((star c * c) * inner ℂ y y).re = Complex.normSq c * ‖y‖ ^ 2 := by
      have hsc : star c * c = (Complex.normSq c : ℂ) := by
        rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
      rw [hsc, Complex.re_ofReal_mul, hinner_sq y]
    simp only [Complex.add_re, hinner_sq x, hsym, hns]
    ring
  set r : ℝ := 1 / (2 * (‖d‖ ^ 2 + 1))
  have hrpos : 0 < r := by positivity
  set c : ℂ := (r : ℂ) * star z
  have hc_ineq : ‖T u + c • T d‖ ^ 2 ≤ ‖u + c • d‖ ^ 2 := by
    calc ‖T u + c • T d‖ ^ 2 = ‖T (u + c • d)‖ ^ 2 := by rw [T.map_add, T.map_smul]
      _ ≤ ‖u + c • d‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hcontr _) 2
  rw [hnorm_id (T u) (T d) c, hnorm_id u d c, hu, hperp, mul_zero, Complex.zero_re, mul_zero,
    add_zero] at hc_ineq
  have hcz : (c * z).re = r * Complex.normSq z := by
    have hmul : c * z = ((r * Complex.normSq z : ℝ) : ℂ) := by
      dsimp only [c]
      rw [mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      push_cast; ring
    rw [hmul, Complex.ofReal_re]
  have hcns : Complex.normSq c = r ^ 2 * Complex.normSq z := by
    dsimp only [c]
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj]
    ring
  rw [hcz, hcns] at hc_ineq
  have hTz : 0 ≤ Complex.normSq z * ‖T d‖ ^ 2 := mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hr_bd : r * ‖d‖ ^ 2 ≤ 1 / 2 := by
    dsimp only [r]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [sq_nonneg ‖d‖]
  have hcontra : 2 * (r * Complex.normSq z) ≤ r ^ 2 * Complex.normSq z * ‖d‖ ^ 2 := by
    nlinarith [Complex.normSq_nonneg z, sq_nonneg ‖T d‖]
  have hcontra' : 2 * (r * Complex.normSq z) ≤ r * Complex.normSq z * (1 / 2) := by
    calc 2 * (r * Complex.normSq z) ≤ r * Complex.normSq z * (r * ‖d‖ ^ 2) := by linarith
      _ ≤ r * Complex.normSq z * (1 / 2) := by
          exact mul_le_mul_of_nonneg_left hr_bd (mul_nonneg hrpos.le hns_pos.le)
  linarith [mul_pos hrpos hns_pos]

/-- Pure-real quadratic impossibility at the heart of the `> 7/9` Ambainis–Freivalds bound. -/
private theorem seven_ninths_quadratic_contradiction {a b Δ₁ Δ₂ x y ε' ρ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂)
    (hε' : ε' < 2 / 9) (ha_le : a + Δ₁ ≤ ε') (hb_le : b + Δ₂ ≤ ε')
    (_hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 200) (hsum : x + y = Δ₁ + Δ₂ + ρ)
    (hx : (Real.sqrt (1 - ε' - a) - Real.sqrt (ε' - a - Δ₁)) ^ 2 ≤ x)
    (hy : (Real.sqrt (1 - ε' - b - Δ₂) - Real.sqrt (ε' - b)) ^ 2 ≤ y) : False := by
  have hε0 : 0 ≤ ε' := le_trans (add_nonneg ha hΔ₁) ha_le
  have h1a : 0 ≤ 1 - ε' - a := by linarith
  have h2a : 0 ≤ ε' - a - Δ₁ := by linarith
  have h1b : 0 ≤ 1 - ε' - b - Δ₂ := by linarith
  have h2b : 0 ≤ ε' - b := by linarith
  have h2sqrt : ∀ t : ℝ, 2 * Real.sqrt t = Real.sqrt (4 * t) := fun t => by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), show (2 : ℝ) ^ 2 * t = 4 * t by ring]
  have hsq_sub : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      (Real.sqrt u - Real.sqrt v) ^ 2 = u + v - 2 * Real.sqrt (u * v) := fun hu hv => by
    rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_mul hu]; ring
  have hx_bound : 1 / 6 ≤ x - Δ₁ := by
    have hsqrt_le : 2 * Real.sqrt ((1 - ε' - a) * (ε' - a - Δ₁)) ≤ 5 / 6 - 2 * (a + Δ₁) := by
      have hrhs : 0 ≤ 5 / 6 - 2 * (a + Δ₁) := by linarith
      rw [← Real.sqrt_sq hrhs, h2sqrt]
      refine Real.sqrt_le_sqrt ?_
      set u : ℝ := a + Δ₁
      set t : ℝ := 2 / 9 - ε'
      have h_eq : ε' - a - Δ₁ = ε' - u := by dsimp only [u]; ring
      have hmul_le : (1 - ε' - a) * (ε' - a - Δ₁) ≤ (1 - ε') * (ε' - u) := by
        rw [h_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [u]; linarith)
      have hpoly : 4 * ((1 - ε') * (ε' - u)) ≤ (5 / 6 - 2 * u) ^ 2 := by
        have hid : (5 / 6 - 2 * u) ^ 2 - 4 * ((1 - ε') * (ε' - u)) =
            (2 * u - 1 / 18) ^ 2 + 4 * t * (7 / 9 - ε' + u) := by
          dsimp only [t]; ring
        have h7 : 0 ≤ 7 / 9 - ε' + u := by linarith [add_nonneg ha hΔ₁]
        have hpos_rhs : 0 ≤ (2 * u - 1 / 18) ^ 2 + 4 * t * (7 / 9 - ε' + u) :=
          add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) h7)
        linarith only [hid, hpos_rhs]
      linarith only [hmul_le, hpoly]
    rw [hsq_sub h1a h2a] at hx
    linarith only [hx, hsqrt_le]
  have hy_bound : -1 / 6 + 1 / 100 ≤ y - Δ₂ := by
    have hsqrt_le : 2 * Real.sqrt ((1 - ε' - b - Δ₂) * (ε' - b)) ≤ 7 / 6 - 1 / 100 - 2 * (b + Δ₂) := by
      have hrhs : 0 ≤ 7 / 6 - 1 / 100 - 2 * (b + Δ₂) := by linarith
      rw [← Real.sqrt_sq hrhs, h2sqrt]
      refine Real.sqrt_le_sqrt ?_
      set v : ℝ := b + Δ₂
      have hmul1 : (1 - ε' - v) * (ε' - b) ≤ (1 - ε' - v) * ε' :=
        mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [v]; linarith)
      have hmul2 : (1 - ε' - v) * ε' ≤ (1 - 2 / 9 - v) * (2 / 9) := by
        have hdiff : (1 - 2 / 9 - v) * (2 / 9) - (1 - ε' - v) * ε' =
            (2 / 9 - ε') * (1 - (2 / 9 + ε') - v) := by ring
        linarith only [hdiff, mul_nonneg (by linarith : 0 ≤ 2 / 9 - ε')
          (by dsimp only [v]; linarith : 0 ≤ 1 - (2 / 9 + ε') - v)]
      set u : ℝ := 2 / 9 - v
      have hu0 : 0 ≤ u := by dsimp only [u, v]; linarith
      have hpoly : 4 * ((1 - 2 / 9 - v) * (2 / 9)) ≤ (7 / 6 - 1 / 100 - 2 * v) ^ 2 := by
        have hid : (7 / 6 - 1 / 100 - 2 * v) ^ 2 - 4 * ((1 - 2 / 9 - v) * (2 / 9)) =
            1209 / 90000 + (49 / 25) * u + 4 * u ^ 2 := by
          dsimp only [u]; ring
        have hpos_rhs : 0 ≤ 1209 / 90000 + (49 / 25) * u + 4 * u ^ 2 := by positivity
        linarith only [hid, hpos_rhs]
      linarith only [hmul1, hmul2, hpoly]
    rw [hsq_sub h1b h2b] at hy
    linarith only [hy, hsqrt_le]
  linarith only [hx_bound, hy_bound, hsum, hρ]

/- Single-symbol non-halting linear transition operator on `EuclideanSpace ℂ (Fin n)`. -/
private noncomputable def mmSymOp {n : ℕ} {α : Type*}
    (step : TapeSymbol α → Matrix.unitaryGroup (Fin n) ℂ) (non : Finset (Fin n))
    (a : TapeSymbol α) : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun v := WithLp.toLp 2 (projVec non ((step a).val *ᵥ v.ofLp))
  map_add' u v := by ext q; simp [projVec, Matrix.mulVec_add]; split_ifs <;> simp
  map_smul' c v := by ext q; simp [projVec, Matrix.mulVec_smul]

/-- Partial linear state transition along prefix `m` of a finite tape-symbol map `f : Fin k → TapeSymbol α`. -/
noncomputable def fnStateOp {n : ℕ} {α : Type*}
    (T_sym : TapeSymbol α → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    {k : ℕ} (f : Fin k → TapeSymbol α) :
    ℕ → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)
  | 0 => LinearMap.id
  | m + 1 => if hm : m < k then T_sym (f ⟨m, hm⟩) ∘ₗ fnStateOp T_sym f m else fnStateOp T_sym f m

/-- Linear measurement-projection operator stacking coordinates `projVec (S j)` across `j : Fin k`. -/
noncomputable def wordMapOfFn {n : ℕ} {α : Type*}
    (step : TapeSymbol α → Matrix.unitaryGroup (Fin n) ℂ)
    (T_sym : TapeSymbol α → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    {k : ℕ} (f : Fin k → TapeSymbol α) (S : Fin k → Finset (Fin n)) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin k × Fin n) where
  toFun ψ := WithLp.toLp 2 fun p : Fin k × Fin n =>
    projVec (S p.1) ((step (f p.1)).val *ᵥ (fnStateOp T_sym f p.1.1 ψ).ofLp) p.2
  map_add' ψ₁ ψ₂ := by
    ext ⟨j, q⟩
    simp [LinearMap.map_add, Matrix.mulVec_add, projVec]
    split_ifs <;> simp
  map_smul' c ψ := by
    ext ⟨j, q⟩
    simp [Matrix.mulVec_smul, projVec]

/-- Exact correspondence between `mmRun` along `List.ofFn f`, `fnStateOp`, and `wordMapOfFn` norms. -/
theorem mmRun_ofFn_linear_split {n : ℕ} {α : Type*}
    (step : TapeSymbol α → Matrix.unitaryGroup (Fin n) ℂ)
    (accept reject : Finset (Fin n)) (hdisj : Disjoint accept reject) :
    let non := (accept ∪ reject)ᶜ
    let T_sym := mmSymOp step non
    ∀ {k : ℕ} (f : Fin k → TapeSymbol α) (ψ : EuclideanSpace ℂ (Fin n)),
      (mmRun step accept reject (ψ.ofLp, 0, 0) (List.ofFn f)).1 = (fnStateOp T_sym f k ψ).ofLp ∧
      (mmRun step accept reject (ψ.ofLp, 0, 0) (List.ofFn f)).2.1 =
        ‖wordMapOfFn step T_sym f (fun _ => accept) ψ‖ ^ 2 ∧
      (mmRun step accept reject (ψ.ofLp, 0, 0) (List.ofFn f)).2.2 =
        ‖wordMapOfFn step T_sym f (fun _ => reject) ψ‖ ^ 2 ∧
      (0 < k →
        ‖wordMapOfFn step T_sym f (fun _ => accept) ψ‖ ^ 2 +
        ‖wordMapOfFn step T_sym f (fun j => if j.1 + 1 = k then acceptᶜ else reject) ψ‖ ^ 2 =
          ‖ψ‖ ^ 2) := by
  intro non T_sym k f ψ
  have hword_norm : ∀ (S : Fin k → Finset (Fin n)),
      ‖wordMapOfFn step T_sym f S ψ‖ ^ 2 =
        ∑ j : Fin k, subsetWeight (S j) ((step (f j)).val *ᵥ (fnStateOp T_sym f j.1 ψ).ofLp) := by
    intro S
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ q : Fin n, ‖projVec (S j) ((step (f j)).val *ᵥ
        (fnStateOp T_sym f j.1 ψ).ofLp) q‖ ^ 2) = _
    have h1 : (∑ q : Fin n, ‖projVec (S j) ((step (f j)).val *ᵥ
        (fnStateOp T_sym f j.1 ψ).ofLp) q‖ ^ 2) =
        vecNormSq (projVec (S j) ((step (f j)).val *ᵥ (fnStateOp T_sym f j.1 ψ).ofLp)) :=
      Finset.sum_congr rfl fun q _ => Complex.sq_norm _
    rw [h1, vecNormSq_projVec]
  let pref : (m : ℕ) → m ≤ k → List (TapeSymbol α) := fun m hm =>
    (List.finRange m).map fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩
  have hpref_spec : ∀ m (hm : m ≤ k),
      (mmRun step accept reject (ψ.ofLp, 0, 0) (pref m hm)).1 = (fnStateOp T_sym f m ψ).ofLp ∧
      (mmRun step accept reject (ψ.ofLp, 0, 0) (pref m hm)).2.1 =
        (∑ j : Fin k, if j.1 < m then
          subsetWeight accept ((step (f j)).val *ᵥ (fnStateOp T_sym f j.1 ψ).ofLp) else 0) ∧
      (mmRun step accept reject (ψ.ofLp, 0, 0) (pref m hm)).2.2 =
        (∑ j : Fin k, if j.1 < m then
          subsetWeight reject ((step (f j)).val *ᵥ (fnStateOp T_sym f j.1 ψ).ofLp) else 0) := by
    intro m hm
    induction m with
    | zero =>
        simp [pref, mmRun, fnStateOp]
    | succ m ih =>
        have hm' : m ≤ k := Nat.le_of_succ_le hm
        have hm_lt : m < k := Nat.lt_of_succ_le hm
        obtain ⟨ih1, ih2, ih3⟩ := ih hm'
        have hpref_eq : pref (m + 1) hm = pref m hm' ++ [f ⟨m, hm_lt⟩] := by
          simp only [pref, List.finRange_succ_last, List.map_append, List.map_map,
            List.map_singleton, Fin.val_last]
          congr 1
        rw [hpref_eq, mmRun_append]
        have hrun_eq : mmRun step accept reject (ψ.ofLp, 0, 0) (pref m hm') =
            ((fnStateOp T_sym f m ψ).ofLp,
              (mmRun step accept reject (ψ.ofLp, 0, 0) (pref m hm')).2.1,
              (mmRun step accept reject (ψ.ofLp, 0, 0) (pref m hm')).2.2) :=
          Prod.ext ih1 rfl
        rw [hrun_eq, mmRun, mmRun]
        have hT : (fnStateOp T_sym f (m + 1) ψ).ofLp =
            projVec non ((step (f ⟨m, hm_lt⟩)).val *ᵥ (fnStateOp T_sym f m ψ).ofLp) := by
          simp only [fnStateOp, hm_lt, ↓reduceDIte, LinearMap.comp_apply]
          rfl
        have hsplit_sum : ∀ g : Fin k → ℝ,
            (∑ j : Fin k, if j.1 < m + 1 then g j else 0) =
              (∑ j : Fin k, if j.1 < m then g j else 0) + g ⟨m, hm_lt⟩ := by
          intro g
          have hpt : ∀ j : Fin k, (if j.1 < m + 1 then g j else 0) =
              (if j.1 < m then g j else 0) + (if j = ⟨m, hm_lt⟩ then g j else 0) := fun j => by
            by_cases h1 : j.1 < m
            · have hne : j ≠ ⟨m, hm_lt⟩ := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              simp [h1, Nat.lt_succ_of_lt h1, hne]
            · by_cases h2 : j = ⟨m, hm_lt⟩
              · subst h2; simp
              · have hge : ¬ j.1 < m + 1 := fun hlt => h2 (Fin.ext (by
                  have hne : j.1 ≠ m := fun h => h2 (Fin.ext h)
                  omega))
                simp [h1, h2, hge]
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        refine ⟨hT.symm, ?_, ?_⟩
        · dsimp only [mmStep]; rw [ih2, hsplit_sum]
        · dsimp only [mmStep]; rw [ih3, hsplit_sum]
  have hofFn : pref k le_rfl = List.ofFn f := by
    apply List.ext_getElem
    · simp [pref]
    · intro i hi1 hi2
      simp [pref]
  obtain ⟨hs1, hs2, hs3⟩ := hpref_spec k le_rfl
  rw [hofFn] at hs1 hs2 hs3
  have hs2' : (mmRun step accept reject (ψ.ofLp, 0, 0) (List.ofFn f)).2.1 =
      ‖wordMapOfFn step T_sym f (fun _ => accept) ψ‖ ^ 2 := by
    rw [hs2, hword_norm]; simp
  have hs3' : (mmRun step accept reject (ψ.ofLp, 0, 0) (List.ofFn f)).2.2 =
      ‖wordMapOfFn step T_sym f (fun _ => reject) ψ‖ ^ 2 := by
    rw [hs3, hword_norm]; simp
  refine ⟨hs1, hs2', hs3', fun hk => ?_⟩
  rw [hword_norm, hword_norm]
  have hprev := hpref_spec (k - 1) (Nat.sub_le _ _)
  have hinv := mmRun_invariant step hdisj (ψ.ofLp, 0, 0) (pref (k - 1) (Nat.sub_le _ _))
  dsimp only at hinv
  have hlast_step :
      vecNormSq (fnStateOp T_sym f (k - 1) ψ).ofLp =
        subsetWeight accept ((step (f ⟨k - 1, Nat.sub_lt hk one_pos⟩)).val *ᵥ
          (fnStateOp T_sym f (k - 1) ψ).ofLp) +
        subsetWeight acceptᶜ ((step (f ⟨k - 1, Nat.sub_lt hk one_pos⟩)).val *ᵥ
          (fnStateOp T_sym f (k - 1) ψ).ofLp) := by
    rw [subsetWeight_add_compl, unitary_mulVec_normSq]
  have hsum_split : ∀ g₁ g₂ : Fin k → ℝ,
      (∑ j : Fin k, if j.1 + 1 = k then g₁ j else g₂ j) =
        (∑ j : Fin k, if j.1 < k - 1 then g₂ j else 0) + g₁ ⟨k - 1, Nat.sub_lt hk one_pos⟩ := by
    intro g₁ g₂
    have hpt : ∀ j : Fin k, (if j.1 + 1 = k then g₁ j else g₂ j) =
        (if j.1 < k - 1 then g₂ j else 0) + (if j = ⟨k - 1, Nat.sub_lt hk one_pos⟩ then g₁ j else 0) :=
      fun j => by
        by_cases h1 : j.1 + 1 = k
        · have hj_eq : j = ⟨k - 1, Nat.sub_lt hk one_pos⟩ := Fin.ext (by dsimp; omega)
          have hlt : ¬ j.1 < k - 1 := by omega
          rw [ite_pos' h1, ite_neg' hlt, zero_add]
          subst hj_eq; simp
        · have hj_ne : j ≠ ⟨k - 1, Nat.sub_lt hk one_pos⟩ := fun h => h1 (by
            have := congrArg Fin.val h; dsimp at this; omega)
          have hlt : j.1 < k - 1 := by have := j.isLt; omega
          simp [h1, hj_ne, hlt]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum_acc :
      (∑ j : Fin k, subsetWeight accept ((step (f j)).val *ᵥ (fnStateOp T_sym f j.1 ψ).ofLp)) =
        (∑ j : Fin k, if j.1 < k - 1 then
          subsetWeight accept ((step (f j)).val *ᵥ (fnStateOp T_sym f j.1 ψ).ofLp) else 0) +
        subsetWeight accept ((step (f ⟨k - 1, Nat.sub_lt hk one_pos⟩)).val *ᵥ
          (fnStateOp T_sym f (k - 1) ψ).ofLp) := by
    simpa [ite_self] using hsum_split
      (fun j => subsetWeight accept ((step (f j)).val *ᵥ (fnStateOp T_sym f j.1 ψ).ofLp))
      (fun j => subsetWeight accept ((step (f j)).val *ᵥ (fnStateOp T_sym f j.1 ψ).ofLp))
  have hnorm_ψ : vecNormSq ψ.ofLp = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => (Complex.sq_norm (ψ.ofLp i)).symm
  have hite_w : ∀ j : Fin k,
      subsetWeight (if j.1 + 1 = k then acceptᶜ else reject)
        ((step (f j)).val *ᵥ (fnStateOp T_sym f j.1 ψ).ofLp) =
      if j.1 + 1 = k then subsetWeight acceptᶜ ((step (f j)).val *ᵥ (fnStateOp T_sym f j.1 ψ).ofLp)
      else subsetWeight reject ((step (f j)).val *ᵥ (fnStateOp T_sym f j.1 ψ).ofLp) := fun j => by
    split_ifs <;> rfl
  simp_rw [hite_w]
  rw [hsum_split, hsum_acc]
  rw [hprev.1, hprev.2.1, hprev.2.2, hnorm_ψ] at hinv
  dsimp only at hlast_step hinv ⊢
  linarith [hinv.1, hlast_step]

private theorem contractive_subspace_split {n : ℕ} {m : Type*} [Fintype m] (hnpos : 0 < n)
    (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (L_halt : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ m)
    (Enon : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hT_Enon : ∀ ψ, T ψ ∈ Enon)
    (hT_split : ∀ ψ, ‖T ψ‖ ^ 2 + ‖L_halt ψ‖ ^ 2 = ‖ψ‖ ^ 2) :
    ∃ (U Dsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (m0 : ℕ), 0 < m0 ∧
      (∀ u ∈ U, T u ∈ U ∧ ‖T u‖ = ‖u‖) ∧
      (∀ d ∈ Dsub, T d ∈ Dsub) ∧
      (∀ d ∈ Dsub, ‖T^[m0] d‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖d‖ ^ 2) ∧
      (∀ ψ ∈ Enon, U.starProjection ψ ∈ U ∧ ψ - U.starProjection ψ ∈ Dsub) ∧
      (∀ d ∈ Dsub, ∀ u ∈ U, inner ℂ u d = 0) := by
  let H := EuclideanSpace ℂ (Fin n)
  have hT_contr : ∀ ψ : H, ‖T ψ‖ ≤ ‖ψ‖ := fun ψ => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith [hT_split ψ, sq_nonneg ‖L_halt ψ‖]
  have hTit_add : ∀ j u v, T^[j] (u + v) = T^[j] u + T^[j] v := fun j => by
    induction j with
    | zero => intro _ _; rfl
    | succ j ih => intro u v; simp only [Function.iterate_succ_apply', ih, T.map_add]
  have hTit_smul : ∀ j (c : ℂ) u, T^[j] (c • u) = c • T^[j] u := fun j => by
    induction j with
    | zero => intro _ _; rfl
    | succ j ih => intro c u; simp only [Function.iterate_succ_apply', ih, T.map_smul]
  have hL_add : ∀ j u v, L_halt (T^[j] (u + v)) = L_halt (T^[j] u) + L_halt (T^[j] v) :=
    fun j u v => by rw [hTit_add, L_halt.map_add]
  have hL_smul : ∀ j (c : ℂ) u, L_halt (T^[j] (c • u)) = c • L_halt (T^[j] u) :=
    fun j c u => by rw [hTit_smul, L_halt.map_smul]
  let W : ℕ → Submodule ℂ H := fun k =>
    { carrier := { ψ | ψ ∈ Enon ∧ ∀ j < k, L_halt (T^[j] ψ) = 0 }
      add_mem' := fun hx hy => ⟨Enon.add_mem hx.1 hy.1, fun j hj => by rw [hL_add, hx.2 j hj, hy.2 j hj, add_zero]⟩
      zero_mem' := ⟨Enon.zero_mem, fun _ _ => by simp⟩
      smul_mem' := fun c _ hx => ⟨Enon.smul_mem c hx.1, fun j hj => by rw [hL_smul, hx.2 j hj, smul_zero]⟩ }
  let U : Submodule ℂ H :=
    { carrier := { ψ | ψ ∈ Enon ∧ ∀ j : ℕ, L_halt (T^[j] ψ) = 0 }
      add_mem' := fun hx hy => ⟨Enon.add_mem hx.1 hy.1, fun j => by rw [hL_add, hx.2 j, hy.2 j, add_zero]⟩
      zero_mem' := ⟨Enon.zero_mem, fun _ => by simp⟩
      smul_mem' := fun c _ hx => ⟨Enon.smul_mem c hx.1, fun j => by rw [hL_smul, hx.2 j, smul_zero]⟩ }
  have hW_anti : ∀ k, W (k + 1) ≤ W k := fun k _ hψ => ⟨hψ.1, fun j hj => hψ.2 j (Nat.lt_succ_of_lt hj)⟩
  obtain ⟨k0, hk0_le, hk0⟩ : ∃ k ≤ n, W k = W (k + 1) := by
    by_contra hnone; push Not at hnone
    have hlt : ∀ k ≤ n, Module.finrank ℂ (W (k + 1)) < Module.finrank ℂ (W k) := by
      intro k hk; by_contra hge
      exact hnone k hk (Submodule.eq_of_le_of_finrank_eq (hW_anti k)
        (le_antisymm (Submodule.finrank_mono (hW_anti k)) (not_lt.mp hge))).symm
    have hdec : ∀ k ≤ n + 1, Module.finrank ℂ (W k) + k ≤ Module.finrank ℂ (W 0) := by
      intro k hk; induction k with | zero => simp | succ k ih => have := hlt k (by omega); have := ih (by omega); omega
    have h0le : Module.finrank ℂ (W 0) ≤ n := by
      simpa [H, finrank_euclideanSpace] using Submodule.finrank_le (W 0)
    have := hdec (n + 1) le_rfl; omega
  have hT_W : ∀ ψ ∈ W k0, T ψ ∈ W k0 := fun ψ hψ => by
    rw [hk0] at hψ; refine ⟨hT_Enon ψ, fun j hj => ?_⟩
    simpa [Function.iterate_succ_apply] using hψ.2 (j + 1) (Nat.succ_lt_succ hj)
  have hU_eq_Wk0 : U = W k0 := le_antisymm (fun _ hψ => ⟨hψ.1, fun j _ => hψ.2 j⟩) fun ψ hψ => by
    refine ⟨hψ.1, fun j => ?_⟩
    have hiter : ∀ m : ℕ, T^[m] ψ ∈ W k0 := fun m =>
      Nat.rec hψ (fun _ ih => by rw [Function.iterate_succ_apply']; exact hT_W _ ih) m
    have hm := hiter j; rw [hk0] at hm; simpa using hm.2 0 (Nat.zero_lt_succ k0)
  have hU_eq_Wn : U = W n := le_antisymm (fun _ hψ => ⟨hψ.1, fun j _ => hψ.2 j⟩) (by
    rw [hU_eq_Wk0]
    have hanti : ∀ a b, a ≤ b → W b ≤ W a := fun a b hab => by
      induction hab with | refl => exact le_rfl | step _ ih => exact (hW_anti _).trans ih
    exact hanti k0 n hk0_le)
  have hT_U : ∀ u ∈ U, T u ∈ U ∧ ‖T u‖ = ‖u‖ := fun u hu => by
    have hTu : T u ∈ U := by rw [hU_eq_Wk0]; exact hT_W u (hU_eq_Wk0 ▸ hu)
    have hnorm_sq_eq := hT_split u
    have hu0 := hu.2 0; simp only [Function.iterate_zero_apply] at hu0
    rw [hu0, norm_zero, zero_pow two_ne_zero, add_zero] at hnorm_sq_eq
    exact ⟨hTu, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq_eq⟩
  have hU_surj : ∀ z ∈ U, ∃ u ∈ U, T u = z := by
    let TU : U →ₗ[ℂ] U :=
      { toFun := fun u => ⟨T u.1, (hT_U u.1 u.2).1⟩
        map_add' := fun u v => Subtype.ext (T.map_add u.1 v.1)
        map_smul' := fun c u => Subtype.ext (T.map_smul c u.1) }
    have hinj : Function.Injective TU := fun u₁ u₂ h => by
      have hdiff : T (u₁.1 - u₂.1) = 0 := by
        rw [T.map_sub, show T u₁.1 = T u₂.1 from Subtype.ext_iff.mp h, sub_self]
      have hn : ‖u₁.1 - u₂.1‖ = 0 := by rw [← (hT_U _ (U.sub_mem u₁.2 u₂.2)).2, hdiff, norm_zero]
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hn))
    intro z hz; obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨z, hz⟩
    exact ⟨u.1, u.2, Subtype.ext_iff.mp hu⟩
  let Dsub : Submodule ℂ H := Enon ⊓ Uᗮ
  have hT_D : ∀ d ∈ Dsub, T d ∈ Dsub := fun d hdD => ⟨hT_Enon d, by
    change T d ∈ Uᗮ; rw [Submodule.mem_orthogonal]; intro z hz
    obtain ⟨u, hu, rfl⟩ := hU_surj z hz
    exact inner_eq_zero_of_isometry_add T hT_contr (hT_U u hu).2 ((Submodule.mem_orthogonal U d).mp hdD.2 u hu)⟩
  have hTD_it : ∀ (m : ℕ) (d : H), d ∈ Dsub → T^[m] d ∈ Dsub := fun m d hd =>
    Nat.rec hd (fun _ hm => by rw [Function.iterate_succ_apply']; exact hT_D _ hm) m
  have hD_strict : ∀ d ∈ Dsub, d ≠ 0 → ‖T^[n] d‖ < ‖d‖ := fun d hdD hd0 => by
    have hle : ∀ j, ‖T^[j + 1] d‖ ≤ ‖T^[j] d‖ := fun j => by rw [Function.iterate_succ_apply']; exact hT_contr _
    have hanti : ∀ a b, a ≤ b → ‖T^[b] d‖ ≤ ‖T^[a] d‖ := fun a b hab =>
      Nat.le_induction le_rfl (fun _ _ ih => (hle _).trans ih) b hab
    refine lt_of_le_of_ne (hanti 0 n (Nat.zero_le _)) fun heq => ?_
    have hall : ∀ j < n, L_halt (T^[j] d) = 0 := fun j hj => by
      have hj0 : ‖T^[j] d‖ ≤ ‖T^[n] d‖ := (hanti 0 j (Nat.zero_le _)).trans_eq heq.symm
      have hsqj : ‖T^[j + 1] d‖ = ‖T^[j] d‖ := by linarith [hle j, hanti (j + 1) n hj, hj0]
      have hs := hT_split (T^[j] d)
      rw [← Function.iterate_succ_apply' T j d, hsqj] at hs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    exact hd0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal U d).mp hdD.2 d
      (by rw [hU_eq_Wn]; exact ⟨hdD.1, hall⟩)))
  have hD_pow : ∃ m0 : ℕ, 0 < m0 ∧ ∀ d ∈ Dsub, ‖T^[m0] d‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
    by_cases hbot : Dsub = ⊥
    · refine ⟨1, zero_lt_one, fun d hd => ?_⟩; rw [hbot, Submodule.mem_bot] at hd; subst hd; simp
    · have hneD : ∃ d₀ ∈ Dsub, d₀ ≠ 0 := by by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr h)
      obtain ⟨d₀, hd₀D, hd₀0⟩ := hneD
      let S_D : Set H := Metric.sphere 0 1 ∩ (Dsub : Set _)
      have hS_compact : IsCompact S_D := (isCompact_sphere 0 1).inter_right Dsub.closed_of_finiteDimensional
      have hS_ne : S_D.Nonempty := ⟨((‖d₀‖⁻¹ : ℝ) : ℂ) • d₀,
        by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d₀)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd₀0)], Dsub.smul_mem _ hd₀D⟩
      have hcont : Continuous (fun ψ : H => T^[n] ψ) := by
        have hrec : ∀ m : ℕ, Continuous (fun ψ : H => T^[m] ψ) := fun m => by
          induction m with
          | zero => exact continuous_id
          | succ m ih =>
              simpa only [Function.iterate_succ_apply', Function.comp_def] using
                T.continuous_of_finiteDimensional.comp ih
        exact hrec n
      obtain ⟨x_max, hx_mem, hxmax⟩ := hS_compact.exists_isMaxOn hS_ne hcont.norm.continuousOn
      set c : ℝ := ‖T^[n] x_max‖
      have hc0 : 0 ≤ c := norm_nonneg _
      have hc1 : c < 1 := by
        have hx1 : ‖x_max‖ = 1 := by simpa [S_D, Metric.mem_sphere] using hx_mem.1
        have hx0 : x_max ≠ 0 := fun h => by rw [h, norm_zero] at hx1; norm_num at hx1
        simpa [c, hx1] using hD_strict x_max hx_mem.2 hx0
      have hscale : ∀ d ∈ Dsub, ‖T^[n] d‖ ≤ c * ‖d‖ := fun d hdD => by
        by_cases hd0 : d = 0
        · simp [hd0]
        · have hn0 : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd0
          have hum : ‖T^[n] (((‖d‖⁻¹ : ℝ) : ℂ) • d)‖ ≤ c := hxmax ⟨by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d)), inv_mul_cancel₀ hn0],
            Dsub.smul_mem _ hdD⟩
          rw [hTit_smul n _ d, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d))] at hum
          calc ‖T^[n] d‖ = ‖d‖ * (‖d‖⁻¹ * ‖T^[n] d‖) := (mul_inv_cancel_left₀ hn0 _).symm
            _ ≤ ‖d‖ * c := mul_le_mul_of_nonneg_left hum (norm_nonneg d)
            _ = c * ‖d‖ := mul_comm _ _
      obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < Real.sqrt (1 / 2) by positivity) hc1
      refine ⟨(r + 1) * n, by positivity, fun d hdD => ?_⟩
      have hiter_c : ∀ k : ℕ, ∀ d ∈ Dsub, ‖T^[k * n] d‖ ≤ c ^ k * ‖d‖ := fun k => by
        induction k with
        | zero => intro d _; simp
        | succ k ih =>
            intro d hdD
            rw [show (k + 1) * n = n + k * n by ring, Function.iterate_add_apply]
            exact (hscale _ (hTD_it _ d hdD)).trans
              ((mul_le_mul_of_nonneg_left (ih d hdD) hc0).trans_eq (by ring))
      have hrle : c ^ (r + 1) ≤ Real.sqrt (1 / 2) :=
        (pow_le_pow_of_le_one hc0 (le_of_lt hc1) (Nat.le_succ r)).trans (le_of_lt hr)
      have hmul := (hiter_c (r + 1) d hdD).trans (mul_le_mul_of_nonneg_right hrle (norm_nonneg d))
      calc ‖T^[(r + 1) * n] d‖ ^ 2 ≤ (Real.sqrt (1 / 2) * ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmul 2
        _ = (1 / 2 : ℝ) * ‖d‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨m0, hm0_pos, hm0⟩ := hD_pow
  exact ⟨U, Dsub, m0, hm0_pos, hT_U, hT_D, hm0,
    fun ψ hψ => ⟨(U.orthogonalProjectionOnto ψ).2, Enon.sub_mem hψ (U.orthogonalProjectionOnto ψ).2.1,
      U.sub_starProjection_mem_orthogonal ψ⟩,
    fun d hdD u hu => (Submodule.mem_orthogonal U d).mp hdD.2 u hu⟩

private theorem unitary_subspace_approx_period {n : ℕ} (hnpos : 0 < n)
    (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (U : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hT_U : ∀ u ∈ U, T u ∈ U ∧ ‖T u‖ = ‖u‖)
    {ψ₁ : EuclideanSpace ℂ (Fin n)} (hψ₁U : ψ₁ ∈ U) (hψ₁_le1 : ‖ψ₁‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (M_step : ℕ) :
    ∃ k : ℕ, M_step ≤ k ∧ ‖T^[k] ψ₁ - ψ₁‖ < η := by
  have hTU_it : ∀ (m : ℕ) (u : EuclideanSpace ℂ (Fin n)), u ∈ U → T^[m] u ∈ U ∧ ‖T^[m] u‖ = ‖u‖ := by
    intro m u hu; induction m with | zero => exact ⟨hu, rfl⟩ | succ m ih =>
      rw [Function.iterate_succ_apply']; have h1 := hT_U _ ih.1; exact ⟨h1.1, h1.2.trans ih.2⟩
  have hTit_add : ∀ j u v, T^[j] (u + v) = T^[j] u + T^[j] v := fun j => by
    induction j with
    | zero => intro _ _; rfl
    | succ j ih => intro u v; simp only [Function.iterate_succ_apply', ih, T.map_add]
  have hTit_smul : ∀ j (c : ℂ) u, T^[j] (c • u) = c • T^[j] u := fun j => by
    induction j with
    | zero => intro _ _; rfl
    | succ j ih => intro c u; simp only [Function.iterate_succ_apply', ih, T.map_smul]
  have hT_coord_bd : ∀ (m : ℕ) (q : Fin n), ‖(T^[m] ψ₁).ofLp q‖ ≤ 1 := fun m q => by
    have hnorm1 : ‖T^[m] ψ₁‖ ≤ 1 := by rw [(hTU_it m ψ₁ hψ₁U).2]; exact hψ₁_le1
    have hq_le : ‖(T^[m] ψ₁).ofLp q‖ ≤ ‖T^[m] ψ₁‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun i _ => sq_nonneg ‖(T^[m] ψ₁).ofLp i‖) (Finset.mem_univ q)
    exact hq_le.trans hnorm1
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (8 * (n : ℝ)) / η)
  let bucket : ℕ → (Fin n × Bool) → Fin (N + 1) := fun j p =>
    match p.2 with
    | true => realBucket 1 N ((T^[j * M_step] ψ₁).ofLp p.1).re
    | false => realBucket 1 N ((T^[j * M_step] ψ₁).ofLp p.1).im
  obtain ⟨j₁, j₂, hjne, hbeq⟩ := Finite.exists_ne_map_eq_of_infinite bucket
  let ja := min j₁ j₂; let jb := max j₁ j₂
  have hjlt : ja < jb := by rcases lt_or_gt_of_ne hjne with h | h <;> simp [ja, jb, h]
  have hjbeq : bucket ja = bucket jb := by
    rcases lt_or_gt_of_ne hjne with h | h
    · simp only [ja, jb, min_eq_left h.le, max_eq_right h.le]; exact hbeq
    · simp only [ja, jb, min_eq_right h.le, max_eq_left h.le]; exact hbeq.symm
  let k : ℕ := (jb - ja) * M_step
  have hk_ge_step : M_step ≤ k := Nat.le_mul_of_pos_left M_step (Nat.sub_pos_of_lt hjlt)
  refine ⟨k, hk_ge_step, ?_⟩
  have hisom : ‖T^[k] ψ₁ - ψ₁‖ = ‖T^[ja * M_step] (T^[k] ψ₁ - ψ₁)‖ :=
    ((hTU_it (ja * M_step) (T^[k] ψ₁ - ψ₁) (U.sub_mem (hTU_it k ψ₁ hψ₁U).1 hψ₁U)).2).symm
  have hact : T^[ja * M_step] (T^[k] ψ₁ - ψ₁) = T^[jb * M_step] ψ₁ - T^[ja * M_step] ψ₁ := by
    have hsub : T^[ja * M_step] (T^[k] ψ₁ - ψ₁) = T^[ja * M_step] (T^[k] ψ₁) - T^[ja * M_step] ψ₁ := by
      rw [sub_eq_add_neg, hTit_add, ← neg_one_smul ℂ ψ₁, hTit_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [hsub, ← Function.iterate_add_apply,
      show ja * M_step + k = jb * M_step by dsimp only [k]; rw [← add_mul, Nat.add_sub_cancel' (le_of_lt hjlt)]]
  rw [hisom, hact, ← sq_lt_sq₀ (norm_nonneg _) hη.le, EuclideanSpace.norm_sq_eq]
  have hpt : ∀ q : Fin n, ‖(T^[jb * M_step] ψ₁ - T^[ja * M_step] ψ₁).ofLp q‖ ^ 2 ≤
      2 * (2 * (1 : ℝ) / (N + 1 : ℝ)) ^ 2 := fun q => by
    have hre_q := congrFun hjbeq (q, true); have him_q := congrFun hjbeq (q, false)
    dsimp only [bucket] at hre_q him_q
    have hre := realBucket_dist one_pos N ((Complex.abs_re_le_norm _).trans (hT_coord_bd (jb * M_step) q))
      ((Complex.abs_re_le_norm _).trans (hT_coord_bd (ja * M_step) q)) hre_q.symm
    have him := realBucket_dist one_pos N ((Complex.abs_im_le_norm _).trans (hT_coord_bd (jb * M_step) q))
      ((Complex.abs_im_le_norm _).trans (hT_coord_bd (ja * M_step) q)) him_q.symm
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hs1 : (((T^[jb * M_step] ψ₁).ofLp q).re - ((T^[ja * M_step] ψ₁).ofLp q).re) ^ 2 ≤
        (2 * (1 : ℝ) / (N + 1 : ℝ)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    have hs2 : (((T^[jb * M_step] ψ₁).ofLp q).im - ((T^[ja * M_step] ψ₁).ofLp q).im) ^ 2 ≤
        (2 * (1 : ℝ) / (N + 1 : ℝ)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    have hd1 : ((T^[jb * M_step] ψ₁ - T^[ja * M_step] ψ₁).ofLp q).re =
        ((T^[jb * M_step] ψ₁).ofLp q).re - ((T^[ja * M_step] ψ₁).ofLp q).re := rfl
    have hd2 : ((T^[jb * M_step] ψ₁ - T^[ja * M_step] ψ₁).ofLp q).im =
        ((T^[jb * M_step] ψ₁).ofLp q).im - ((T^[ja * M_step] ψ₁).ofLp q).im := rfl
    rw [hd1, hd2, ← sq, ← sq]; linarith [hs1, hs2]
  calc (∑ q : Fin n, ‖(T^[jb * M_step] ψ₁ - T^[ja * M_step] ψ₁).ofLp q‖ ^ 2)
      ≤ ∑ _q : Fin n, (2 * (2 * (1 : ℝ) / (N + 1 : ℝ)) ^ 2) := Finset.sum_le_sum fun q _ => hpt q
    _ = (8 * (n : ℝ)) / (N + 1 : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp; ring
    _ < η ^ 2 := by
        have hN1 : Real.sqrt (8 * (n : ℝ)) < η * (N + 1 : ℝ) := by
          have hlt : Real.sqrt (8 * (n : ℝ)) / η < (N + 1 : ℝ) := hN.trans (by linarith)
          calc Real.sqrt (8 * (n : ℝ)) = (Real.sqrt (8 * (n : ℝ)) / η) * η := by field_simp
            _ < (N + 1 : ℝ) * η := mul_lt_mul_of_pos_right hlt hη
            _ = η * (N + 1 : ℝ) := mul_comm _ _
        have hsq : 8 * (n : ℝ) < (η * (N + 1 : ℝ)) ^ 2 := by
          rw [← Real.sq_sqrt (by positivity : 0 ≤ 8 * (n : ℝ))]
          exact pow_lt_pow_left₀ hN1 (Real.sqrt_nonneg _) (by decide)
        rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Suffix probability decomposition for an `MM-1QFA` after processing prefix `u` and before suffix `w'`. -/
private theorem mm_suffix_split {n : ℕ} {α : Type*} (M : OneWayQFA (Fin n) α)
    (step : TapeSymbol α → Matrix.unitaryGroup (Fin n) ℂ)
    (accept reject : Finset (Fin n)) (hdisj : Disjoint accept reject)
    (hd : M.dynamics = Dynamics.measureMany step accept reject hdisj)
    (u w' : List α) :
    let non : Finset (Fin n) := (accept ∪ reject)ᶜ
    let T_sym := mmSymOp step non
    let c0 := mmRun step accept reject (basisKet M.init, 0, 0) (Sum.inr false :: u.map Sum.inl)
    let fw : Fin (w'.length + 1) → TapeSymbol α := fun j =>
      (w'.map Sum.inl ++ [Sum.inr true])[j.1]'(by simp [j.isLt])
    M.acceptanceWeight (u ++ w') =
      c0.2.1 + ‖wordMapOfFn step T_sym fw (fun _ => accept) (WithLp.toLp 2 c0.1)‖ ^ 2 ∧
    c0.2.2 + ‖wordMapOfFn step T_sym fw
      (fun j => if j.1 + 1 = w'.length + 1 then acceptᶜ else reject)
      (WithLp.toLp 2 c0.1)‖ ^ 2 = 1 - M.acceptanceWeight (u ++ w') := by
  intro non T_sym c0 fw
  have hnorm_eq : ∀ v : Fin n → ℂ, ‖WithLp.toLp 2 v‖ ^ 2 = vecNormSq v := fun v => by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => Complex.sq_norm _
  have hfw_list : List.ofFn fw = w'.map Sum.inl ++ [Sum.inr true] :=
    List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_ofFn, fw]
  have hmw : markedWord (u ++ w') = (Sum.inr false :: u.map Sum.inl) ++ List.ofFn fw := by
    rw [hfw_list]; simp [markedWord, List.map_append, List.append_assoc]
  have hacc_eq : M.acceptanceWeight (u ++ w') =
      (mmRun step accept reject (basisKet M.init, 0, 0) (markedWord (u ++ w'))).2.1 := by
    simp [OneWayQFA.acceptanceWeight, hd, measureManyWeight]
  rw [hacc_eq, hmw, mmRun_append]
  change (mmRun step accept reject c0 (List.ofFn fw)).2.1 = _ ∧ _
  have hsh := mmRun_shift_acc step accept reject c0.1 c0.2.1 c0.2.2 (List.ofFn fw)
  obtain ⟨-, hsA, -, hsAB⟩ := mmRun_ofFn_linear_split step accept reject hdisj fw (WithLp.toLp 2 c0.1)
  have hs1 : (mmRun step accept reject c0 (List.ofFn fw)).2.1 =
      c0.2.1 + ‖wordMapOfFn step T_sym fw (fun _ => accept) (WithLp.toLp 2 c0.1)‖ ^ 2 := by
    rw [hsh]; dsimp only; exact congrArg (c0.2.1 + ·) hsA
  have hAB := hsAB (Nat.succ_pos _)
  have hc0_inv := mmRun_invariant step hdisj (basisKet M.init, 0, 0) (Sum.inr false :: u.map Sum.inl)
  dsimp only at hc0_inv
  rw [basisKet_normSq] at hc0_inv
  have hnc0 : vecNormSq c0.1 = ‖WithLp.toLp 2 c0.1‖ ^ 2 := (hnorm_eq c0.1).symm
  refine ⟨hs1, ?_⟩
  linarith [hc0_inv.1, hnc0, hs1, hAB]

/-- Pullback quadratic contradiction for one distinguishing orientation `(LA, LB)` in the
`7/9` forbidden-subgraph proof. -/
private theorem forbidden_pullback_case {n : ℕ} {mL : Type*} [Fintype mL]
    (LA LB : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ mL)
    (hLA_contr : ∀ ξ, ‖LA ξ‖ ≤ ‖ξ‖) (hLB_contr : ∀ ξ, ‖LB ξ‖ ≤ ‖ξ‖)
    {ψs ψ₁ ψ₂ ψ2 Tk1 Tk2 : EuclideanSpace ℂ (Fin n)}
    (hsplit : ψs = ψ₁ + ψ₂) (hsplit2 : ψ2 = Tk1 + Tk2)
    (hLB_sum : ‖LA ψ₂‖ ^ 2 + ‖LB ψ₂‖ ^ 2 = ‖ψ₂‖ ^ 2)
    {a_s r_s a₂ r₂ ε ε' η ρ : ℝ}
    (ha_s0 : 0 ≤ a_s) (hr_s0 : 0 ≤ r_s) (ha_ge : a_s ≤ a₂) (hr_ge : r_s ≤ r₂)
    (_hε_lt : ε < ε') (hε'_lt : ε' < 2 / 9) (ha2_le : a₂ ≤ ε) (hr2_le : r₂ ≤ ε)
    (hη : 0 < η) (hη_bd : η ≤ (ε' - ε) / 8) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ 1 / 200)
    (hρ_η : Real.sqrt ρ ≤ η)
    (hTk2 : ‖Tk2‖ ≤ Real.sqrt ρ) (hTk1 : ‖Tk1 - ψ₁‖ ≤ η)
    (hsum_eq : ‖ψ₂‖ ^ 2 = (a₂ - a_s) + (r₂ - r_s) + ρ)
    (hsA : 1 - ε ≤ a_s + ‖LA ψs‖ ^ 2) (hsB : r_s + ‖LB ψs‖ ^ 2 ≤ ε)
    (h2A : a₂ + ‖LA ψ2‖ ^ 2 ≤ ε) (h2B : 1 - ε ≤ r₂ + ‖LB ψ2‖ ^ 2) : False := by
  let δ : ℝ := ε' - ε
  have hε0 : 0 ≤ ε := ha_s0.trans (ha_ge.trans ha2_le)
  have h_gap : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 → y - x = δ →
      Real.sqrt x + η + Real.sqrt ρ ≤ Real.sqrt y := by
    intro x y hx hxy hy hdiff
    have hx1 : x ≤ 1 := hxy.trans hy
    have hsum_bd : Real.sqrt y + Real.sqrt x ≤ 2 := by
      linarith [Real.sqrt_le_one.mpr hx1, Real.sqrt_le_one.mpr hy]
    have hdsq : Real.sqrt y ^ 2 - Real.sqrt x ^ 2 = δ := by
      rw [Real.sq_sqrt (hx.trans hxy), Real.sq_sqrt hx, hdiff]
    have hfac : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = δ := by linarith [hdsq]
    have hmul : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) ≤
        (Real.sqrt y - Real.sqrt x) * 2 :=
      mul_le_mul_of_nonneg_left hsum_bd (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy))
    have hgap : δ / 2 ≤ Real.sqrt y - Real.sqrt x := by linarith [hfac, hmul]
    linarith [hη_bd, hρ_η]
  have hsqrt_gap_low : ∀ {c : ℝ}, 0 ≤ c → c ≤ ε →
      Real.sqrt (ε - c) + η + Real.sqrt ρ ≤ Real.sqrt (ε' - c) := fun hc0 hc =>
    h_gap (by linarith) (by linarith) (by linarith [hε'_lt]) (by dsimp only [δ]; ring)
  have hsqrt_gap_high : ∀ {c : ℝ}, 0 ≤ c → c ≤ ε →
      Real.sqrt (1 - ε' - c) + η + Real.sqrt ρ ≤ Real.sqrt (1 - ε - c) := fun hc0 hc =>
    h_gap (by linarith) (by linarith) (by linarith) (by dsimp only [δ]; ring)
  have h_pull_low : ∀ (Lop : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ mL),
      (∀ ξ, ‖Lop ξ‖ ≤ ‖ξ‖) → ∀ {c : ℝ}, 0 ≤ c → c ≤ ε →
      ‖Lop ψ2‖ ≤ Real.sqrt (ε - c) → ‖Lop ψ₁‖ ≤ Real.sqrt (ε' - c) := by
    intro Lop hcontr c hc0 hc hLop2
    have h1 : ‖Lop Tk1‖ ≤ ‖Lop ψ2‖ + ‖Lop Tk2‖ := by
      rw [show Lop Tk1 = Lop ψ2 - Lop Tk2 by rw [hsplit2, Lop.map_add]; abel]
      exact norm_sub_le _ _
    have h2 : ‖Lop ψ₁‖ ≤ ‖Lop Tk1‖ + ‖Lop (Tk1 - ψ₁)‖ := by
      rw [show Lop ψ₁ = Lop Tk1 - Lop (Tk1 - ψ₁) by rw [Lop.map_sub]; abel]
      exact norm_sub_le _ _
    have hLρ : ‖Lop Tk2‖ ≤ Real.sqrt ρ := (hcontr _).trans hTk2
    have hLη : ‖Lop (Tk1 - ψ₁)‖ ≤ η := (hcontr _).trans hTk1
    linarith [h1, h2, hLop2, hLρ, hLη, hsqrt_gap_low hc0 hc]
  have h_pull_high : ∀ (Lop : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ mL),
      (∀ ξ, ‖Lop ξ‖ ≤ ‖ξ‖) → ∀ {c : ℝ}, 0 ≤ c → c ≤ ε →
      Real.sqrt (1 - ε - c) ≤ ‖Lop ψ2‖ → Real.sqrt (1 - ε' - c) ≤ ‖Lop ψ₁‖ := by
    intro Lop hcontr c hc0 hc hLop2
    have h1 : ‖Lop ψ2‖ ≤ ‖Lop Tk1‖ + ‖Lop Tk2‖ := by
      rw [show Lop ψ2 = Lop Tk1 + Lop Tk2 by rw [hsplit2, Lop.map_add]]
      exact norm_add_le _ _
    have h2 : ‖Lop Tk1‖ ≤ ‖Lop ψ₁‖ + ‖Lop (Tk1 - ψ₁)‖ := by
      rw [show Lop Tk1 = Lop ψ₁ + Lop (Tk1 - ψ₁) by rw [Lop.map_sub]; abel]
      exact norm_add_le _ _
    have hLρ : ‖Lop Tk2‖ ≤ Real.sqrt ρ := (hcontr _).trans hTk2
    have hLη : ‖Lop (Tk1 - ψ₁)‖ ≤ η := (hcontr _).trans hTk1
    linarith [h1, h2, hLop2, hLρ, hLη, hsqrt_gap_high hc0 hc]
  have hAs_high : Real.sqrt (1 - ε' - a_s) ≤ ‖LA ψs‖ := by
    have hsq : Real.sqrt (1 - ε - a_s) ≤ ‖LA ψs‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith⟩
    exact (Real.sqrt_le_sqrt (by linarith)).trans hsq
  have hBs_low : ‖LB ψs‖ ≤ Real.sqrt (ε' - r_s) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith)
  have hA2_low : ‖LA ψ₁‖ ≤ Real.sqrt (ε' - a₂) :=
    h_pull_low LA hLA_contr (ha_s0.trans ha_ge) ha2_le
      (by rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith))
  have hB2_low : Real.sqrt (1 - ε' - r₂) ≤ ‖LB ψ₁‖ :=
    h_pull_high LB hLB_contr (hr_s0.trans hr_ge) hr2_le
      (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith⟩)
  have hx_sub : Real.sqrt (1 - ε' - a_s) - Real.sqrt (ε' - a_s - (a₂ - a_s)) ≤ ‖LA ψ₂‖ := by
    have htri : ‖LA ψs‖ ≤ ‖LA ψ₁‖ + ‖LA ψ₂‖ := by rw [hsplit, LA.map_add]; exact norm_add_le _ _
    have hA2_low' : ‖LA ψ₁‖ ≤ Real.sqrt (ε' - a_s - (a₂ - a_s)) := by
      rwa [show ε' - a_s - (a₂ - a_s) = ε' - a₂ by ring]
    linarith [hAs_high, hA2_low', htri]
  have hy_sub : Real.sqrt (1 - ε' - r_s - (r₂ - r_s)) - Real.sqrt (ε' - r_s) ≤ ‖LB ψ₂‖ := by
    have htri : ‖LB ψ₁‖ ≤ ‖LB ψs‖ + ‖LB ψ₂‖ := by
      rw [show LB ψ₁ = LB ψs - LB ψ₂ by rw [hsplit, LB.map_add]; abel]; exact norm_sub_le _ _
    have hB2_low' : Real.sqrt (1 - ε' - r_s - (r₂ - r_s)) ≤ ‖LB ψ₁‖ := by
      rwa [show 1 - ε' - r_s - (r₂ - r_s) = 1 - ε' - r₂ by ring]
    linarith [hBs_low, hB2_low', htri]
  have hx_pos : 0 ≤ Real.sqrt (1 - ε' - a_s) - Real.sqrt (ε' - a_s - (a₂ - a_s)) := sub_nonneg.mpr
    (Real.sqrt_le_sqrt (by linarith [ha2_le, hε'_lt]))
  have hy_pos : 0 ≤ Real.sqrt (1 - ε' - r_s - (r₂ - r_s)) - Real.sqrt (ε' - r_s) := sub_nonneg.mpr
    (Real.sqrt_le_sqrt (by linarith [hr2_le, hε'_lt]))
  exact seven_ninths_quadratic_contradiction ha_s0 hr_s0
    (sub_nonneg.mpr ha_ge) (sub_nonneg.mpr hr_ge) hε'_lt
    (by linarith [ha2_le, hη, hη_bd]) (by linarith [hr2_le, hη, hη_bd]) hρ0 hρ_le
    (by linarith [hsum_eq, hLB_sum]) (pow_le_pow_left₀ hx_pos hx_sub 2)
    (pow_le_pow_left₀ hy_pos hy_sub 2)

/-- **Ambainis–Freivalds `> 7/9` Obstruction:** No `MM-1QFA` can recognize a language whose minimal
(reachable and reduced) DFA contains `HasForbiddenConstruction` with error `ε < 2 / 9`. -/
theorem forbidden_not_gt_seven_ninths {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (D : DFA α Q) (hreach : IsReachableDFA D) (hred : IsReducedDFA D)
    {L : Set (List α)} (hacc : (D.accepts : Set (List α)) = L)
    (hforb : HasForbiddenConstruction D)
    {n : ℕ} (M : OneWayQFA (Fin n) α) (hmm : M.IsMeasureMany)
    {ε : ℝ} (hε : ε < 2 / 9) (hrec : RecognizesWithError M L ε) : False := by
  classical
  rcases hmm with ⟨step, accept, reject, hdisj, hd⟩
  rcases hrec with ⟨hε0, -, hL, hLc⟩
  rcases hforb with ⟨q₁, q₂, x, y, z, hne, hx1, hx2, hy2, hz2⟩
  have hacc_iff : ∀ w : List α, D.eval w ∈ D.accept ↔ w ∈ L := fun w => by
    rw [← @DFA.mem_accepts α Q D w, hacc]; rfl
  obtain ⟨s, hs⟩ := hreach q₁
  let non : Finset (Fin n) := (accept ∪ reject)ᶜ
  let H := EuclideanSpace ℂ (Fin n)
  let toEuc : (Fin n → ℂ) → H := WithLp.toLp 2
  have hnorm_eq : ∀ v : Fin n → ℂ, ‖toEuc v‖ ^ 2 = vecNormSq v := fun v => by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => Complex.sq_norm _
  let T_sym := mmSymOp step non
  let hrun_split := fun {k : ℕ} (f : Fin k → TapeSymbol α) (ψ : H) =>
    mmRun_ofFn_linear_split step accept reject hdisj f ψ
  let fx : Fin x.length → TapeSymbol α := fun i => Sum.inl (x[i.1]'i.isLt)
  have hfx_list : List.ofFn fx = x.map Sum.inl := List.ext_getElem (by simp) fun i _ _ => by simp [fx]
  let T : H →ₗ[ℂ] H := fnStateOp T_sym fx x.length
  let L_halt : H →ₗ[ℂ] EuclideanSpace ℂ (Fin x.length × Fin n) := wordMapOfFn step T_sym fx (fun _ => accept ∪ reject)
  have hT_split : ∀ ψ : H, ‖T ψ‖ ^ 2 + ‖L_halt ψ‖ ^ 2 = ‖ψ‖ ^ 2 := fun ψ => by
    have hnormL : ‖L_halt ψ‖ ^ 2 = ‖wordMapOfFn step T_sym fx (fun _ => accept) ψ‖ ^ 2 +
        ‖wordMapOfFn step T_sym fx (fun _ => reject) ψ‖ ^ 2 := by
      have hsub : ∀ v : EuclideanSpace ℂ (Fin x.length × Fin n), ‖v‖ ^ 2 =
          ∑ i : Fin x.length, ∑ q : Fin n, Complex.normSq (v.ofLp (i, q)) := fun v => by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => Complex.sq_norm _
      rw [hsub, hsub, hsub, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change vecNormSq (projVec (accept ∪ reject) _) = vecNormSq (projVec accept _) + vecNormSq (projVec reject _)
      rw [vecNormSq_projVec, vecNormSq_projVec, vecNormSq_projVec, subsetWeight_union_disjoint hdisj]
    obtain ⟨h1, h2, h3, -⟩ := hrun_split fx ψ
    have hinv := mmRun_invariant step hdisj (ψ.ofLp, 0, 0) (List.ofFn fx)
    dsimp only at hinv; rw [h1, h2, h3] at hinv
    linarith [hinv.1, hnormL, (hnorm_eq (T ψ).ofLp).symm, (hnorm_eq ψ.ofLp).symm]
  have hT_contr : ∀ ψ : H, ‖T ψ‖ ≤ ‖ψ‖ := fun ψ => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]; linarith [hT_split ψ, sq_nonneg ‖L_halt ψ‖]
  have hTit_add : ∀ j u v, T^[j] (u + v) = T^[j] u + T^[j] v := fun j => by
    induction j with
    | zero => intro _ _; rfl
    | succ j ih => intro u v; simp only [Function.iterate_succ_apply', ih, T.map_add]
  let Enon : Submodule ℂ H :=
    { carrier := { ψ | ∀ q ∉ non, ψ.ofLp q = 0 }
      add_mem' := fun {a b} hx hy q hq => by change a.ofLp q + b.ofLp q = 0; rw [hx q hq, hy q hq, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c {x} hx q hq => by change c * x.ofLp q = 0; rw [hx q hq, mul_zero] }
  have hT_Enon : ∀ ψ : H, T ψ ∈ Enon := by
    have hfx_ne : x ≠ [] := fun h => by rw [h] at hx1; exact hne hx1
    intro ψ; obtain ⟨h1, -, -, -⟩ := hrun_split fx ψ; rw [hfx_list] at h1
    have hlast : ∀ (xs : List (TapeSymbol α)), xs ≠ [] → ∀ c0, toEuc (mmRun step accept reject c0 xs).1 ∈ Enon := by
      intro xs hne' c0; induction xs using List.reverseRecOn with
      | nil => exact absurd rfl hne'
      | append_singleton xs a _ =>
          rw [mmRun_append, mmRun.eq_2, mmRun.eq_1]; dsimp only [mmStep]; intro q hq
          simp only [toEuc, projVec, ite_eq_right_iff]; exact fun hq' => absurd hq' hq
    have hE := hlast (x.map Sum.inl) (by simp [hfx_ne]) (ψ.ofLp, 0, 0); rw [h1] at hE; exact hE
  have hnpos : 0 < n := by by_contra hn0; have : n = 0 := Nat.eq_zero_of_not_pos hn0; subst this; exact Fin.elim0 M.init
  obtain ⟨U, Dsub, m0, hm0_pos, hT_U, hT_D, hm0, hEnon_proj, hDU_perp⟩ :=
    contractive_subspace_split hnpos T L_halt Enon hT_Enon hT_split
  have hTU_it : ∀ m u, u ∈ U → T^[m] u ∈ U ∧ ‖T^[m] u‖ = ‖u‖ := fun m u hu => by
    induction m with | zero => exact ⟨hu, rfl⟩ | succ m ih =>
      rw [Function.iterate_succ_apply']; have h1 := hT_U _ ih.1; exact ⟨h1.1, h1.2.trans ih.2⟩
  have hTD_it : ∀ m d, d ∈ Dsub → T^[m] d ∈ Dsub := fun m d hd =>
    Nat.rec hd (fun _ hm => by rw [Function.iterate_succ_apply']; exact hT_D _ hm) m
  let cfgs := mmRun step accept reject (basisKet M.init, 0, 0) (Sum.inr false :: s.map Sum.inl)
  let ψs : H := toEuc cfgs.1; let a_s : ℝ := cfgs.2.1; let r_s : ℝ := cfgs.2.2
  have hcfgs_inv := mmRun_invariant step hdisj (basisKet M.init, 0, 0) (Sum.inr false :: s.map Sum.inl)
  dsimp only at hcfgs_inv
  have hψs_norm_le1 : ‖ψs‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, hnorm_eq]; rw [basisKet_normSq] at hcfgs_inv
    change vecNormSq cfgs.1 + a_s + r_s = 1 + 0 + 0 ∧ 0 ≤ a_s ∧ 0 ≤ r_s at hcfgs_inv
    linarith [hcfgs_inv.1, hcfgs_inv.2.1, hcfgs_inv.2.2]
  have hψs_Enon : ψs ∈ Enon := by
    have hcons : ∀ (xs : List (TapeSymbol α)), xs ≠ [] → ∀ c0, toEuc (mmRun step accept reject c0 xs).1 ∈ Enon := by
      intro xs hne' c0; induction xs using List.reverseRecOn with
      | nil => exact absurd rfl hne'
      | append_singleton xs a _ =>
          rw [mmRun_append, mmRun.eq_2, mmRun.eq_1]; dsimp only [mmStep]; intro q hq
          simp only [toEuc, projVec, ite_eq_right_iff]; exact fun hq' => absurd hq' hq
    exact hcons _ (by simp) _
  let ψ₁ : H := U.starProjection ψs; let ψ₂ : H := ψs - ψ₁
  have hψ₁U : ψ₁ ∈ U := (hEnon_proj ψs hψs_Enon).1
  have hψ₂D : ψ₂ ∈ Dsub := (hEnon_proj ψs hψs_Enon).2
  have hsplit : ψs = ψ₁ + ψ₂ := by simp [ψ₂]
  have hsq_s : ‖ψs‖ ^ 2 = ‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2 := by
    simpa [← hsplit, sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ψ₁ ψ₂ (hDU_perp ψ₂ hψ₂D ψ₁ hψ₁U)
  have hψ₁_le1 : ‖ψ₁‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    linarith [hsq_s, sq_nonneg ‖ψ₂‖, show ‖ψs‖ ^ 2 ≤ 1 from by nlinarith [norm_nonneg ψs]]
  have hψ₂_le1 : ‖ψ₂‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    linarith [hsq_s, sq_nonneg ‖ψ₁‖, show ‖ψs‖ ^ 2 ≤ 1 from by nlinarith [norm_nonneg ψs]]
  let ε' : ℝ := (ε + 2 / 9) / 2
  have hε_lt : ε < ε' := by dsimp only [ε']; linarith
  have hε'_lt : ε' < 2 / 9 := by dsimp only [ε']; linarith
  let η : ℝ := min ((ε' - ε) / 8) (1 / 200)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  obtain ⟨t0, ht0⟩ :=
    exists_pow_lt_of_lt_one (show (0 : ℝ) < min (η ^ 2) (1 / 200) by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)
  have hD_decay : ∀ m ≥ t0 * m0, ‖T^[m] ψ₂‖ ^ 2 < min (η ^ 2) (1 / 200) := by
    intro m hm
    have hpow : ∀ t : ℕ, ‖T^[t * m0] ψ₂‖ ^ 2 ≤ (1 / 2 : ℝ) ^ t * ‖ψ₂‖ ^ 2 := fun t => by
      induction t with | zero => simp | succ t ih =>
        rw [show (t + 1) * m0 = m0 + t * m0 by ring, Function.iterate_add_apply]
        calc ‖T^[m0] (T^[t * m0] ψ₂)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖T^[t * m0] ψ₂‖ ^ 2 := hm0 _ (hTD_it _ _ hψ₂D)
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ t * ‖ψ₂‖ ^ 2) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (t + 1) * ‖ψ₂‖ ^ 2 := by ring
    have hm_anti : ‖T^[m] ψ₂‖ ≤ ‖T^[t0 * m0] ψ₂‖ := by
      have hk : ∀ a b, a ≤ b → ‖T^[b] ψ₂‖ ≤ ‖T^[a] ψ₂‖ := fun a b hab =>
        Nat.le_induction le_rfl (fun _ _ ih => by rw [Function.iterate_succ_apply']; exact (hT_contr _).trans ih) b hab
      exact hk _ _ hm
    calc ‖T^[m] ψ₂‖ ^ 2 ≤ ‖T^[t0 * m0] ψ₂‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm_anti 2
      _ ≤ (1 / 2 : ℝ) ^ t0 * ‖ψ₂‖ ^ 2 := hpow t0
      _ ≤ (1 / 2 : ℝ) ^ t0 * 1 := mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg ψ₂]) (by positivity)
      _ = (1 / 2 : ℝ) ^ t0 := mul_one _
      _ < min (η ^ 2) (1 / 200) := ht0
  let M_step : ℕ := max 1 (t0 * m0)
  have hM_step_pos : 0 < M_step := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  obtain ⟨k, hk_ge_step, hk_u_close⟩ := unitary_subspace_approx_period hnpos T U hT_U hψ₁U hψ₁_le1 hη M_step
  have hk_ge : t0 * m0 ≤ k := (le_max_right 1 _).trans hk_ge_step
  have hk_pos : 0 < k := lt_of_lt_of_le hM_step_pos hk_ge_step
  let xk : List α := wordPow x k
  have hT_iter_run : ∀ (j : ℕ) (c0 : (Fin n → ℂ) × ℝ × ℝ),
      (mmRun step accept reject c0 (List.flatten (List.replicate j (x.map Sum.inl)))).1 =
        (T^[j] (toEuc c0.1)).ofLp := by
    intro j; induction j with
    | zero => intro c0; rfl
    | succ j ih =>
        intro c0
        have hrew : List.flatten (List.replicate (j + 1) (x.map (Sum.inl : α → TapeSymbol α))) =
            List.flatten (List.replicate j (x.map (Sum.inl : α → TapeSymbol α))) ++
              x.map (Sum.inl : α → TapeSymbol α) := by
          simp [List.replicate_succ']
        rw [hrew, mmRun_append]
        have hsh := mmRun_shift_acc step accept reject
          (mmRun step accept reject c0 (List.flatten (List.replicate j (x.map Sum.inl)))).1
          (mmRun step accept reject c0 (List.flatten (List.replicate j (x.map Sum.inl)))).2.1
          (mmRun step accept reject c0 (List.flatten (List.replicate j (x.map Sum.inl)))).2.2
          (x.map Sum.inl)
        rw [hsh]; dsimp only
        rw [← hfx_list]
        change (mmRun step accept reject
          ((toEuc (mmRun step accept reject c0 (List.replicate j (List.ofFn fx)).flatten).1).ofLp, 0, 0)
          (List.ofFn fx)).1 = _
        rw [(hrun_split fx _).1]
        have hih : toEuc (mmRun step accept reject c0 (List.replicate j (List.ofFn fx)).flatten).1 =
            T^[j] (toEuc c0.1) := by
          rw [hfx_list]; ext q; dsimp only [toEuc]; exact congrFun (ih c0) q
        rw [hfx_list] at hih ⊢
        change (T (toEuc (mmRun step accept reject c0 (List.replicate j (x.map Sum.inl)).flatten).1)).ofLp = _
        rw [hih, Function.iterate_succ_apply']
  let cfg2 := mmRun step accept reject (basisKet M.init, 0, 0) (Sum.inr false :: (s ++ xk).map Sum.inl)
  have hcfg2_eq : cfg2 = mmRun step accept reject cfgs (List.flatten (List.replicate k (x.map Sum.inl))) := by
    simp only [cfg2, cfgs, xk]
    have hm : Sum.inr false :: (s ++ wordPow x k).map Sum.inl =
        (Sum.inr false :: s.map Sum.inl) ++ List.flatten (List.replicate k (x.map Sum.inl)) := by
      simp [wordPow, List.map_append, List.map_flatten, List.map_replicate, List.cons_append]
    rw [hm, mmRun_append]
  have hψ2_ket : toEuc cfg2.1 = T^[k] ψs := by
    rw [hcfg2_eq]
    have h1 := hT_iter_run k cfgs
    ext q; exact congrFun h1 q
  let ψ2 : H := T^[k] ψs
  let a₂ : ℝ := cfg2.2.1
  let r₂ : ℝ := cfg2.2.2
  have hcfg2_inv := mmRun_invariant step hdisj cfgs (List.flatten (List.replicate k (x.map Sum.inl)))
  dsimp only at hcfg2_inv
  rw [← hcfg2_eq] at hcfg2_inv
  have ha_ge : a_s ≤ a₂ := hcfg2_inv.2.1
  have hr_ge : r_s ≤ r₂ := hcfg2_inv.2.2
  let ρ : ℝ := ‖T^[k] ψ₂‖ ^ 2
  have hρ_lt : ρ < min (η ^ 2) (1 / 200) := hD_decay k hk_ge
  have hρ_le : ρ ≤ 1 / 200 := le_of_lt (lt_of_lt_of_le hρ_lt (min_le_right _ _))
  have hρ0 : 0 ≤ ρ := sq_nonneg _
  have hρ_η : Real.sqrt ρ ≤ η := by
    rw [Real.sqrt_le_iff]; exact ⟨hη.le, le_of_lt (lt_of_lt_of_le hρ_lt (min_le_left _ _))⟩
  have hsum_eq : ‖ψ₂‖ ^ 2 = (a₂ - a_s) + (r₂ - r_s) + ρ := by
    have hsq_2 : ‖ψ2‖ ^ 2 = ‖T^[k] ψ₁‖ ^ 2 + ρ := by
      have hu' : T^[k] ψ₁ ∈ U := (hTU_it k ψ₁ hψ₁U).1
      have hd' : T^[k] ψ₂ ∈ Dsub := hTD_it k ψ₂ hψ₂D
      have hsp' : ψ2 = T^[k] ψ₁ + T^[k] ψ₂ := by dsimp only [ψ2]; rw [hsplit, hTit_add]
      rw [hsp', sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hDU_perp _ hd' _ hu'), ← sq, ← sq]
    have hT1_eq : ‖T^[k] ψ₁‖ ^ 2 = ‖ψ₁‖ ^ 2 := congrArg (· ^ 2) (hTU_it k ψ₁ hψ₁U).2
    have hns_s : vecNormSq cfgs.1 = ‖ψs‖ ^ 2 := (hnorm_eq cfgs.1).symm
    have hns_2 : vecNormSq cfg2.1 = ‖ψ2‖ ^ 2 := by
      rw [show cfg2.1 = ψ2.ofLp from congrArg WithLp.ofLp hψ2_ket]; exact (hnorm_eq ψ2.ofLp).symm
    linarith [hcfg2_inv.1, hsq_s, hsq_2, hT1_eq, hns_s, hns_2]
  have hwt_suf := fun u w' => mm_suffix_split M step accept reject hdisj hd u w'
  have hxk_eval : D.evalFrom q₁ xk = q₂ := by
    have hk_sub : k = (k - 1) + 1 := (Nat.succ_pred_eq_of_pos hk_pos).symm
    have hpow : ∀ m : ℕ, D.evalFrom q₂ (wordPow x m) = q₂ := fun m => by
      induction m with | zero => rfl | succ m ih =>
        have h1 : wordPow x (m + 1) = x ++ wordPow x m := by simp [wordPow, List.replicate_succ, List.flatten_cons]
        rw [h1, dfa_evalFrom_append, hx2, ih]
    have h1 : xk = x ++ wordPow x (k - 1) := by
      dsimp only [xk]; rw [show wordPow x k = wordPow x ((k - 1) + 1) from congrArg (wordPow x) hk_sub,
        wordPow, List.replicate_succ, List.flatten_cons]; rfl
    rw [h1, dfa_evalFrom_append, hx1, hpow]
  have hy_in : s ++ xk ++ y ∈ L := (hacc_iff _).mp (by
    rw [DFA.eval, dfa_evalFrom_append, dfa_evalFrom_append, hs, hxk_eval]; exact hy2)
  have hz_out : s ++ xk ++ z ∉ L := fun hz => hz2 (by
    simpa [DFA.eval, dfa_evalFrom_append, hs, hxk_eval] using (hacc_iff _).mpr hz)
  have ha2_le : a₂ ≤ ε := by
    have h3 := hLc _ hz_out
    have hsufz := (hwt_suf (s ++ xk) z).1
    change M.acceptanceWeight ((s ++ xk) ++ z) = _ at hsufz
    linarith [h3, hsufz, sq_nonneg ‖wordMapOfFn step T_sym
      (fun j : Fin (z.length + 1) => (z.map Sum.inl ++ [Sum.inr true])[j.1]'(by simp [j.isLt]))
      (fun _ => accept) (toEuc cfg2.1)‖]
  have hr2_le : r₂ ≤ ε := by
    have h1 := hL _ hy_in
    have hsuf := (hwt_suf (s ++ xk) y).2
    change r₂ + ‖wordMapOfFn step T_sym _ _ (toEuc cfg2.1)‖ ^ 2 =
      1 - M.acceptanceWeight ((s ++ xk) ++ y) at hsuf
    linarith [h1, hsuf, sq_nonneg ‖wordMapOfFn step T_sym
      (fun j : Fin (y.length + 1) => (y.map Sum.inl ++ [Sum.inr true])[j.1]'(by simp [j.isLt]))
      (fun j => if j.1 + 1 = y.length + 1 then acceptᶜ else reject) (toEuc cfg2.1)‖]
  obtain ⟨w', hw'⟩ := hred q₁ q₂ hne
  let fw : Fin (w'.length + 1) → TapeSymbol α := fun j =>
    (w'.map Sum.inl ++ [Sum.inr true])[j.1]'(by simp [j.isLt])
  let LA := wordMapOfFn step T_sym fw (fun _ => accept)
  let LB := wordMapOfFn step T_sym fw (fun j => if j.1 + 1 = w'.length + 1 then acceptᶜ else reject)
  have hLA_contr : ∀ ξ : H, ‖LA ξ‖ ≤ ‖ξ‖ := fun ξ => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    obtain ⟨-, -, -, hAB⟩ := hrun_split fw ξ; linarith [hAB (Nat.succ_pos _), sq_nonneg ‖LB ξ‖]
  have hLB_contr : ∀ ξ : H, ‖LB ξ‖ ≤ ‖ξ‖ := fun ξ => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    obtain ⟨-, -, -, hAB⟩ := hrun_split fw ξ; linarith [hAB (Nat.succ_pos _), sq_nonneg ‖LA ξ‖]
  have hLB_sum_ψ₂ : ‖LA ψ₂‖ ^ 2 + ‖LB ψ₂‖ ^ 2 = ‖ψ₂‖ ^ 2 :=
    (hrun_split fw ψ₂).2.2.2 (Nat.succ_pos _)
  have hsuf_s := hwt_suf s w'
  have hsuf_xk := hwt_suf (s ++ xk) w'
  change M.acceptanceWeight (s ++ w') = a_s + ‖LA ψs‖ ^ 2 ∧
      r_s + ‖LB ψs‖ ^ 2 = 1 - M.acceptanceWeight (s ++ w') at hsuf_s
  change M.acceptanceWeight (s ++ xk ++ w') = a₂ + ‖LA (toEuc cfg2.1)‖ ^ 2 ∧
      r₂ + ‖LB (toEuc cfg2.1)‖ ^ 2 = 1 - M.acceptanceWeight (s ++ xk ++ w') at hsuf_xk
  rw [hψ2_ket] at hsuf_xk
  have hTk2_le : ‖T^[k] ψ₂‖ ≤ Real.sqrt ρ := by rw [Real.sqrt_sq (norm_nonneg _)]
  have hsp2 : ψ2 = T^[k] ψ₁ + T^[k] ψ₂ := by dsimp only [ψ2]; rw [hsplit, hTit_add]
  by_cases hw1 : D.evalFrom q₁ w' ∈ D.accept
  · have hsw'_in : s ++ w' ∈ L := (hacc_iff _).mp (by rw [DFA.eval, dfa_evalFrom_append, hs]; exact hw1)
    have hsxkw'_out : s ++ xk ++ w' ∉ L := fun h => (hw'.mp hw1)
      (by simpa [DFA.eval, dfa_evalFrom_append, hs, hxk_eval] using (hacc_iff _).mpr h)
    exact forbidden_pullback_case LA LB hLA_contr hLB_contr hsplit hsp2 hLB_sum_ψ₂
      hcfgs_inv.2.1 hcfgs_inv.2.2 ha_ge hr_ge hε_lt hε'_lt ha2_le hr2_le hη (min_le_left _ _)
      hρ0 hρ_le hρ_η hTk2_le hk_u_close.le hsum_eq (by linarith [hL _ hsw'_in, hsuf_s.1])
      (by linarith [hL _ hsw'_in, hsuf_s.2]) (by linarith [hLc _ hsxkw'_out, hsuf_xk.1])
      (by linarith [hLc _ hsxkw'_out, hsuf_xk.2])
  · have hsw'_out : s ++ w' ∉ L := fun h => hw1 (by
      simpa [DFA.eval, dfa_evalFrom_append, hs] using (hacc_iff _).mpr h)
    have hsxkw'_in : s ++ xk ++ w' ∈ L := (hacc_iff _).mp (by
      rw [DFA.eval, dfa_evalFrom_append, dfa_evalFrom_append, hs, hxk_eval]
      by_contra hnot; exact hw1 (hw'.mpr hnot))
    exact forbidden_pullback_case LB LA hLB_contr hLA_contr hsplit hsp2 (by linarith [hLB_sum_ψ₂])
      hcfgs_inv.2.2 hcfgs_inv.2.1 hr_ge ha_ge hε_lt hε'_lt hr2_le ha2_le hη (min_le_left _ _)
      hρ0 hρ_le hρ_η hTk2_le hk_u_close.le (by linarith [hsum_eq])
      (by linarith [hLc _ hsw'_out, hsuf_s.2]) (by linarith [hLc _ hsw'_out, hsuf_s.1])
      (by linarith [hL _ hsxkw'_in, hsuf_xk.2]) (by linarith [hL _ hsxkw'_in, hsuf_xk.1])

/-- Extends any function `f : β → β` injective on a finset `S : Finset β` to a global permutation
`Equiv.Perm β` agreeing with `f` on `S`. -/
noncomputable def permOfInjOn {β : Type*} [Fintype β] [DecidableEq β]
    (f : β → β) (S : Finset β) (hinj : Set.InjOn f S) : Equiv.Perm β :=
  let img := S.image f
  have hcard : S.card = img.card := (Finset.card_image_of_injOn hinj).symm
  have hcompl : Sᶜ.card = imgᶜ.card := by simp only [Finset.card_compl, hcard]
  let eCompl : ↥(Sᶜ : Finset β) ≃ ↥(imgᶜ : Finset β) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcompl)
  let F : β → β := fun x => if hx : x ∈ S then f x else (eCompl ⟨x, Finset.mem_compl.mpr hx⟩).1
  have hFinj : Function.Injective F := by
    intro x y hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [F] at hxy
      exact hinj hx hy (by simpa [hx, hy] using hxy)
    · simp only [F] at hxy
      rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_right_of_eq_false (eq_false hy)] at hxy
      have hin : f x ∈ img := Finset.mem_image_of_mem f hx
      have hout : (eCompl ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ img :=
        Finset.mem_compl.mp (eCompl ⟨y, Finset.mem_compl.mpr hy⟩).2
      exact False.elim (hout (hxy ▸ hin))
    · simp only [F] at hxy
      rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_left_of_eq_true (eq_true hy)] at hxy
      have hin : f y ∈ img := Finset.mem_image_of_mem f hy
      have hout : (eCompl ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ img :=
        Finset.mem_compl.mp (eCompl ⟨x, Finset.mem_compl.mpr hx⟩).2
      exact False.elim (hout (hxy.symm ▸ hin))
    · simp only [F] at hxy
      rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hy)] at hxy
      exact congrArg Subtype.val (eCompl.injective (Subtype.ext hxy))
  Equiv.ofBijective F (Finite.injective_iff_bijective.mp hFinj)

/-- `permOfInjOn f S hinj` agrees with `f` everywhere on `S`. -/
theorem permOfInjOn_apply {β : Type*} [Fintype β] [DecidableEq β]
    (f : β → β) (S : Finset β) (hinj : Set.InjOn f S) {x : β} (hx : x ∈ S) :
    permOfInjOn f S hinj x = f x := by
  change (if h : x ∈ S then f x else _) = f x
  rw [dite_eq_left_of_eq_true (eq_true hx)]

/-- Basis-ket `mmStep` helper when the step maps `|z₀⟩` into a non-halting state `|z₁⟩`. -/
private theorem mmStep_basis_non {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
    (x : TapeSymbol α) (z₀ z₁ : Q) (hnh : z₁ ∉ accept ∪ reject)
    (hmv : (step x).val *ᵥ basisKet z₀ = basisKet z₁) :
    mmStep step accept reject (basisKet z₀, 0, 0) x = (basisKet z₁, 0, 0) := by
  dsimp only [mmStep]; rw [hmv]
  have hp : projVec (accept ∪ reject)ᶜ (basisKet z₁) = basisKet z₁ := by
    have hmem : z₁ ∈ (accept ∪ reject)ᶜ := Finset.mem_compl.mpr hnh
    ext z; by_cases hz : z = z₁
    · subst hz; dsimp only [projVec]; rw [ite_pos' hmem]
    · simp [projVec, basisKet, hz]
  have ha0 : subsetWeight accept (basisKet z₁) = 0 := by
    have hna : z₁ ∉ accept := fun h => hnh (Finset.mem_union_left _ h)
    simp [subsetWeight, basisKet, hna]
  have hr0 : subsetWeight reject (basisKet z₁) = 0 := by
    have hnr : z₁ ∉ reject := fun h => hnh (Finset.mem_union_right _ h)
    simp [subsetWeight, basisKet, hnr]
  rw [hp, ha0, hr0]; simp

private theorem mmStep_basis_halt {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (S T : Finset Q)
    (hdisj : Disjoint S T) (x : TapeSymbol α) (z₀ z₁ : Q) (hz₁ : z₁ ∈ S)
    (hmv : (step x).val *ᵥ basisKet z₀ = basisKet z₁) :
    projVec (S ∪ T)ᶜ ((step x).val *ᵥ basisKet z₀) = 0 ∧
    subsetWeight S ((step x).val *ᵥ basisKet z₀) = 1 ∧
    subsetWeight T ((step x).val *ᵥ basisKet z₀) = 0 := by
  rw [hmv]
  refine ⟨by ext q'; by_cases hq : q' = z₁ <;> simp [projVec, basisKet, hz₁, hq],
    ?_, by simp [subsetWeight, basisKet, Finset.disjoint_left.mp hdisj hz₁]⟩
  rw [subsetWeight, Finset.sum_eq_single z₁] <;> simp [basisKet, hz₁]

private theorem mmStep_basis_acc {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
    (hdisj : Disjoint accept reject) (x : TapeSymbol α) (z₀ z₁ : Q) (ha : z₁ ∈ accept)
    (hmv : (step x).val *ᵥ basisKet z₀ = basisKet z₁) :
    mmStep step accept reject (basisKet z₀, 0, 0) x = (0, 1, 0) := by
  obtain ⟨h1, h2, h3⟩ := mmStep_basis_halt step accept reject hdisj x z₀ z₁ ha hmv
  rw [mmStep, h1, h2, h3]; simp

private theorem mmStep_basis_rej {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
    (hdisj : Disjoint accept reject) (x : TapeSymbol α) (z₀ z₁ : Q) (hr : z₁ ∈ reject)
    (hmv : (step x).val *ᵥ basisKet z₀ = basisKet z₁) :
    mmStep step accept reject (basisKet z₀, 0, 0) x = (0, 0, 1) := by
  obtain ⟨h1, h2, h3⟩ := mmStep_basis_halt step reject accept hdisj.symm x z₀ z₁ hr hmv
  rw [Finset.union_comm] at h1; rw [mmStep, h1, h2, h3]; simp

/-- **Converse of the `> 7/9` theorem (`no_forbidden_implies_rfa`):** Every finite `DFA` avoiding
`HasForbiddenConstruction` compiles into a `0`-error permutation-reversible `MM-1QFA` using a
bounded strict-component jump-history register. -/
theorem no_forbidden_implies_rfa {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (D : DFA α Q) {L : Set (List α)} (hacc : (D.accepts : Set (List α)) = L)
    (hno : ¬ HasForbiddenConstruction D) : InRFA L := by
  classical
  let N : ℕ := Fintype.card Q
  let QActive : Q → Prop := fun q => (∃ y, D.evalFrom q y ∈ D.accept) ∧ (∃ z, D.evalFrom q z ∉ D.accept)
  let Reach : Q → Q → Prop := fun p q => ∃ w : List α, D.evalFrom p w = q
  let StrictReach : Q → Q → Prop := fun p q => Reach p q ∧ ¬ Reach q p
  have hreach_refl : ∀ q : Q, Reach q q := fun q => ⟨[], rfl⟩
  have hreach_trans : ∀ {a b c : Q}, Reach a b → Reach b c → Reach a c :=
    fun ⟨w₁, h1⟩ ⟨w₂, h2⟩ => ⟨w₁ ++ w₂, by rw [dfa_evalFrom_append, h1, h2]⟩
  have hsr_trans : ∀ {a b c : Q}, StrictReach a b → StrictReach b c → StrictReach a c :=
    fun ⟨hab, hba⟩ ⟨hbc, hcb⟩ => ⟨hreach_trans hab hbc, fun hca => hba (hreach_trans hbc hca)⟩
  have hsr_ne : ∀ {a b : Q}, StrictReach a b → a ≠ b := by
    intro a b ⟨_, hba⟩ heq; exact hba (heq ▸ hreach_refl b)
  let emptyHist : Fin N → Option Q := fun _ => none
  let pushHist : Q → (Fin N → Option Q) → (Fin N → Option Q) := fun q h i =>
    if hi : i.1 = 0 then some q else h ⟨i.1 - 1, by omega⟩
  let ValidNode : Q → (Fin N → Option Q) → Prop := fun q h =>
    QActive q ∧ ∃ k : ℕ, k < N ∧
      (∀ i : Fin N, k ≤ i.1 → h i = none) ∧
      (∀ i : Fin N, i.1 < k → ∃ p : Q, QActive p ∧ h i = some p ∧ StrictReach p q) ∧
      (∀ i j : Fin N, i.1 < j.1 → j.1 < k →
        ∃ pi pj : Q, h i = some pi ∧ h j = some pj ∧ StrictReach pj pi)
  have hval_empty : ∀ q : Q, QActive q → ValidNode q emptyHist := fun q hq => by
    have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨q⟩
    refine ⟨hq, 0, hNpos, fun _ _ => rfl, fun i hi => by omega, fun i j _ hj => by omega⟩
  have hval_last_none : ∀ {q : Q} {h : Fin N → Option Q}, ValidNode q h →
      ∀ (hm : 0 < N), h ⟨N - 1, Nat.sub_lt hm one_pos⟩ = none := by
    intro q h ⟨_, k, hk, hnone, _, _⟩ hm
    exact hnone ⟨N - 1, Nat.sub_lt hm one_pos⟩ (by dsimp; omega)
  have hval_step_same : ∀ {q : Q} {h : Fin N → Option Q} (a : α),
      ValidNode q h → QActive (D.step q a) → Reach (D.step q a) q → ValidNode (D.step q a) h := by
    intro q h a ⟨hq, k, hk, hnone, hlt, hpair⟩ hr hback
    refine ⟨hr, k, hk, hnone, fun i hi => ?_, hpair⟩
    obtain ⟨p, hpA, hpi, hsr⟩ := hlt i hi
    exact ⟨p, hpA, hpi, hreach_trans hsr.1 ⟨[a], rfl⟩,
      fun h => hsr.2 (hreach_trans ⟨[a], rfl⟩ h)⟩
  have hval_step_jump : ∀ {q : Q} {h : Fin N → Option Q} (a : α),
      ValidNode q h → QActive (D.step q a) → ¬ Reach (D.step q a) q →
      ValidNode (D.step q a) (pushHist q h) := by
    intro q h a ⟨hq, k, hk, hnone, hlt, hpair⟩ hr hnback
    let r := D.step q a
    have hsr_qr : StrictReach q r := ⟨⟨[a], rfl⟩, hnback⟩
    have hsr_chain : ∀ i j : Fin N, i.1 < j.1 → j.1 < k + 1 →
        ∃ pi pj : Q, pushHist q h i = some pi ∧ pushHist q h j = some pj ∧ StrictReach pj pi := by
      intro i j hij hj
      have hj0 : j.1 ≠ 0 := by omega
      by_cases hi0 : i.1 = 0
      · obtain ⟨pj, _, hjp, hsr_j⟩ := hlt ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
        exact ⟨q, pj, by simp [pushHist, hi0], by simpa [pushHist, hj0] using hjp, hsr_j⟩
      · obtain ⟨pi, pj, hpi', hpj', hsr_ij⟩ := hpair ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
        exact ⟨pi, pj, by simpa [pushHist, hi0] using hpi',
          by simpa [pushHist, hj0] using hpj', hsr_ij⟩
    have hlt_new : ∀ i : Fin N, i.1 < k + 1 →
        ∃ p : Q, QActive p ∧ pushHist q h i = some p ∧ StrictReach p r := by
      intro i hi
      by_cases hi0 : i.1 = 0
      · exact ⟨q, hq, by simp [pushHist, hi0], hsr_qr⟩
      · obtain ⟨p, hpA, hpi', hsr_p⟩ := hlt ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
        exact ⟨p, hpA, by simpa [pushHist, hi0] using hpi', hsr_trans hsr_p hsr_qr⟩
    have hk1 : k + 1 < N := by
      by_contra hge
      let chain : Fin (k + 2) → Q := fun m =>
        if hm0 : m.1 = 0 then r else if hm1 : m.1 = 1 then q else (h ⟨m.1 - 2, by omega⟩).getD q
      have hchain_some : ∀ m : Fin (k + 2), 2 ≤ m.1 →
          ∃ p : Q, h ⟨m.1 - 2, by omega⟩ = some p ∧ StrictReach p q ∧ chain m = p := fun m hm2 => by
        obtain ⟨p, _, hp_eq, hsr_p⟩ := hlt ⟨m.1 - 2, by omega⟩ (by dsimp; omega)
        exact ⟨p, hp_eq, hsr_p, by
          simp only [chain, show m.1 ≠ 0 by omega, ↓reduceDIte, show m.1 ≠ 1 by omega, hp_eq]; rfl⟩
      have hsr_lt : ∀ i j : Fin (k + 2), i.1 < j.1 → StrictReach (chain j) (chain i) := by
        intro i j hij
        by_cases hi0 : i.1 = 0
        · have hci : chain i = r := by dsimp only [chain]; split_ifs; rfl
          rw [hci]; by_cases hj1 : j.1 = 1
          · have hcj : chain j = q := by dsimp only [chain]; split_ifs <;> first | rfl | omega
            rw [hcj]; exact hsr_qr
          · obtain ⟨pj, _, hsr_jq, hcj⟩ := hchain_some j (by omega)
            rw [hcj]; exact hsr_trans hsr_jq hsr_qr
        · by_cases hi1 : i.1 = 1
          · have hci : chain i = q := by dsimp only [chain]; split_ifs; rfl
            obtain ⟨pj, _, hsr_jq, hcj⟩ := hchain_some j (by omega); rw [hci, hcj]; exact hsr_jq
          · obtain ⟨pi, hpi, _, hci⟩ := hchain_some i (by omega)
            obtain ⟨pj, hpj, _, hcj⟩ := hchain_some j (by omega)
            obtain ⟨pi', pj', hpi', hpj', hsr_ji⟩ :=
              hpair ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            rw [hci, hcj, Option.some.inj (hpi.symm.trans hpi'), Option.some.inj (hpj.symm.trans hpj')]
            exact hsr_ji
      have hinj_chain : Function.Injective chain := fun i j heq => by
        rcases lt_trichotomy i.1 j.1 with h1 | h2 | h3
        · exact False.elim (hsr_ne (hsr_lt i j h1) heq.symm)
        · exact Fin.ext h2
        · exact False.elim (hsr_ne (hsr_lt j i h3) heq)
      have hcard := Fintype.card_le_of_injective chain hinj_chain; rw [Fintype.card_fin] at hcard; omega
    refine ⟨hr, k + 1, hk1, fun i hi => ?_, hlt_new, hsr_chain⟩
    simp only [pushHist, show i.1 ≠ 0 by omega, ↓reduceDIte]
    exact hnone ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
  let Node := Q × (Fin N → Option Q)
  let QTotal := Unit ⊕ Node ⊕ (Option Node × Bool)
  let allAccept : Q → Bool := fun q => decide (D.evalFrom q [] ∈ D.accept)
  have hallAccept_spec : ∀ {q : Q}, ¬ QActive q →
      ∀ w : List α, (D.evalFrom q w ∈ D.accept) ↔ allAccept q = true := by
    intro q hnot w
    by_cases h0 : D.evalFrom q [] ∈ D.accept
    · have ha : allAccept q = true := decide_eq_true h0
      rw [ha]; exact ⟨fun _ => rfl, fun _ => by by_contra hbad; exact hnot ⟨⟨[], h0⟩, ⟨w, hbad⟩⟩⟩
    · have ha : allAccept q = false := decide_eq_false h0
      rw [ha]; exact ⟨fun hw => absurd ⟨⟨w, hw⟩, ⟨[], h0⟩⟩ hnot, fun htf => by cases htf⟩
  let SInit : Finset QTotal := {Sum.inl ()}
  let SChar : Finset QTotal := Finset.univ.filter fun z =>
    ∃ (q : Q) (h : Fin N → Option Q), z = Sum.inr (Sum.inl (q, h)) ∧ ValidNode q h
  let fInit : QTotal → QTotal := fun _ =>
    if QActive D.start then Sum.inr (Sum.inl (D.start, emptyHist))
    else Sum.inr (Sum.inr (none, allAccept D.start))
  have hinjInit : Set.InjOn fInit SInit := fun x hx y hy _ => by
    simp only [Finset.mem_coe, SInit, Finset.mem_singleton] at hx hy; rw [hx, hy]
  let fChar : α → QTotal → QTotal := fun a z =>
    match z with
    | Sum.inr (Sum.inl (q, h)) =>
        let r := D.step q a
        if ¬ QActive r then Sum.inr (Sum.inr (some (q, h), allAccept r))
        else if Reach r q then Sum.inr (Sum.inl (r, h))
        else Sum.inr (Sum.inl (r, pushHist q h))
    | x => x
  have hinjChar : ∀ a : α, Set.InjOn (fChar a) SChar := by
    intro a z₁ hz₁ z₂ hz₂ hEq
    simp only [Finset.mem_coe, SChar, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    rcases hz₁ with ⟨q₁, h₁, rfl, hv₁⟩
    rcases hz₂ with ⟨q₂, h₂, rfl, hv₂⟩
    dsimp only [fChar] at hEq
    by_cases hr₁ : ¬ QActive (D.step q₁ a) <;> by_cases hr₂ : ¬ QActive (D.step q₂ a)
    · rw [ite_pos' hr₁, ite_pos' hr₂] at hEq
      have hp1 := Prod.mk.inj (Option.some.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hEq))).1)
      rw [hp1.1, hp1.2]
    · rw [ite_pos' hr₁, ite_neg' hr₂] at hEq
      by_cases hback₂ : Reach (D.step q₂ a) q₂
      · rw [ite_pos' hback₂] at hEq; cases hEq
      · rw [ite_neg' hback₂] at hEq; cases hEq
    · rw [ite_neg' hr₁, ite_pos' hr₂] at hEq
      by_cases hback₁ : Reach (D.step q₁ a) q₁
      · rw [ite_pos' hback₁] at hEq; cases hEq
      · rw [ite_neg' hback₁] at hEq; cases hEq
    · rw [ite_neg' hr₁, ite_neg' hr₂] at hEq
      have hforb_back : ∀ q₁' q₂' : Q, q₁' ≠ q₂' → D.step q₁' a = D.step q₂' a →
          Reach (D.step q₁' a) q₁' → QActive q₁' → False := by
        rintro q₁' q₂' hne' hst ⟨u, hu⟩ ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
        exact hno ⟨q₂', q₁', a :: u, y, z, hne'.symm,
          by simp [DFA.evalFrom_cons, ← hst, hu], by simp [DFA.evalFrom_cons, hu], hy, hz⟩
      by_cases hback₁ : Reach (D.step q₁ a) q₁ <;> by_cases hback₂ : Reach (D.step q₂ a) q₂
      · rw [ite_pos' hback₁, ite_pos' hback₂] at hEq
        obtain ⟨hr_eq, hh_eq⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))
        by_cases hq : q₁ = q₂
        · rw [hq, hh_eq]
        · exact False.elim (hforb_back q₁ q₂ hq hr_eq hback₁ hv₁.1)
      · rw [ite_pos' hback₁, ite_neg' hback₂] at hEq
        obtain ⟨hr_eq, _⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))
        exact False.elim (hforb_back q₁ q₂ (fun h => hback₂ (h ▸ hback₁)) hr_eq hback₁ hv₁.1)
      · rw [ite_neg' hback₁, ite_pos' hback₂] at hEq
        obtain ⟨hr_eq, _⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))
        exact False.elim (hforb_back q₂ q₁ (fun h => hback₁ (h ▸ hback₂)) hr_eq.symm hback₂ hv₂.1)
      · rw [ite_neg' hback₁, ite_neg' hback₂] at hEq
        obtain ⟨_, hh_eq⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))
        have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨q₁⟩
        have hq : q₁ = q₂ := by
          have h0 := congrFun hh_eq ⟨0, hNpos⟩
          simpa [pushHist] using h0
        have hh : h₁ = h₂ := by
          funext i
          by_cases hi : i.1 + 1 < N
          · have hS := congrFun hh_eq ⟨i.1 + 1, hi⟩
            simpa [pushHist] using hS
          · have heqN : i = ⟨N - 1, Nat.sub_lt hNpos one_pos⟩ := Fin.ext (by dsimp; omega)
            rw [heqN, hval_last_none hv₁ hNpos, hval_last_none hv₂ hNpos]
        rw [hq, hh]
  let fEnd : QTotal → QTotal := fun z =>
    match z with
    | Sum.inr (Sum.inl (q, h)) => Sum.inr (Sum.inr (some (q, h), decide (q ∈ D.accept)))
    | x => x
  have hinjEnd : Set.InjOn fEnd SChar := by
    intro z₁ hz₁ z₂ hz₂ hEq
    simp only [Finset.mem_coe, SChar, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    rcases hz₁ with ⟨q₁, h₁, rfl, _⟩; rcases hz₂ with ⟨q₂, h₂, rfl, _⟩
    dsimp only [fEnd] at hEq
    have hp := Prod.mk.inj (Option.some.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hEq))).1)
    rw [hp.1, hp.2]
  let permStep : TapeSymbol α → Equiv.Perm QTotal
    | Sum.inr false => permOfInjOn fInit SInit hinjInit
    | Sum.inr true => permOfInjOn fEnd SChar hinjEnd
    | Sum.inl a => permOfInjOn (fChar a) SChar (hinjChar a)
  let accept : Finset QTotal := Finset.univ.filter fun z => ∃ x, z = Sum.inr (Sum.inr (x, true))
  let reject : Finset QTotal := Finset.univ.filter fun z => ∃ x, z = Sum.inr (Sum.inr (x, false))
  have hdisj : Disjoint accept reject := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [accept, reject, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, h2⟩; rw [h1] at h2; cases h2
  let step : TapeSymbol α → Matrix.unitaryGroup QTotal ℂ := fun x => permUnitary (permStep x)
  let M : OneWayQFA QTotal α := ⟨Sum.inl (), .measureMany step accept reject hdisj⟩
  have hacc_mem : ∀ x b, Sum.inr (Sum.inr (x, b)) ∈ accept ↔ b = true := fun x b => by
    simp only [accept, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h)) |>.2, fun hb => ⟨x, by subst hb; rfl⟩⟩
  have hrej_mem : ∀ x b, Sum.inr (Sum.inr (x, b)) ∈ reject ↔ b = false := fun x b => by
    simp only [reject, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h)) |>.2, fun hb => ⟨x, by subst hb; rfl⟩⟩
  have hnon_inl : ∀ p, Sum.inr (Sum.inl p) ∉ accept ∪ reject := fun p h => by
    simp only [accept, reject, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hstep_init : (step (Sum.inr false)).val *ᵥ basisKet (Sum.inl () : QTotal) =
      basisKet (fInit (Sum.inl ())) := by
    change (permUnitary (permOfInjOn fInit SInit hinjInit)).val *ᵥ basisKet (Sum.inl () : QTotal) = _
    rw [permUnitary_mulVec_basis, permOfInjOn_apply fInit SInit hinjInit (Finset.mem_singleton_self _)]
  have hstep_char : ∀ a q h, ValidNode q h →
      (step (Sum.inl a)).val *ᵥ basisKet (Sum.inr (Sum.inl (q, h))) =
        basisKet (fChar a (Sum.inr (Sum.inl (q, h)))) := fun a q h hv => by
    change (permUnitary (permOfInjOn (fChar a) SChar (hinjChar a))).val *ᵥ
      basisKet (Sum.inr (Sum.inl (q, h))) = _
    rw [permUnitary_mulVec_basis,
      permOfInjOn_apply (fChar a) SChar (hinjChar a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, h, rfl, hv⟩)]
  have hstep_end : ∀ q h, ValidNode q h →
      (step (Sum.inr true)).val *ᵥ basisKet (Sum.inr (Sum.inl (q, h))) =
        basisKet (Sum.inr (Sum.inr (some (q, h), decide (q ∈ D.accept)))) := fun q h hv => by
    change (permUnitary (permOfInjOn fEnd SChar hinjEnd)).val *ᵥ
      basisKet (Sum.inr (Sum.inl (q, h))) = _
    rw [permUnitary_mulVec_basis,
      permOfInjOn_apply fEnd SChar hinjEnd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, h, rfl, hv⟩)]
  have hrun_abstract :
      ∀ (st : TapeSymbol α → Matrix.unitaryGroup QTotal ℂ) (acc rej : Finset QTotal)
        (hdj : Disjoint acc rej),
        (∀ x b, Sum.inr (Sum.inr (x, b)) ∈ acc ↔ b = true) →
        (∀ x b, Sum.inr (Sum.inr (x, b)) ∈ rej ↔ b = false) →
        (∀ p, Sum.inr (Sum.inl p) ∉ acc ∪ rej) →
        ((st (Sum.inr false)).val *ᵥ basisKet (Sum.inl () : QTotal) = basisKet (fInit (Sum.inl ()))) →
        (∀ a q h, ValidNode q h → (st (Sum.inl a)).val *ᵥ basisKet (Sum.inr (Sum.inl (q, h))) =
          basisKet (fChar a (Sum.inr (Sum.inl (q, h))))) →
        (∀ q h, ValidNode q h → (st (Sum.inr true)).val *ᵥ basisKet (Sum.inr (Sum.inl (q, h))) =
          basisKet (Sum.inr (Sum.inr (some (q, h), decide (q ∈ D.accept))))) →
        ∀ w : List α, (mmRun st acc rej (basisKet (Sum.inl ()), 0, 0) (markedWord w)).2.1 =
          if w ∈ L then 1 else 0 := by
    intro st acc rej hdj hA hR hN hsi hsc hse w
    have hrun_suf : ∀ (u : List α) (q : Q) (h : Fin N → Option Q), ValidNode q h →
        (mmRun st acc rej (basisKet (Sum.inr (Sum.inl (q, h))), 0, 0)
          (u.map Sum.inl ++ [Sum.inr true])).2.1 = if D.evalFrom q u ∈ D.accept then 1 else 0 := by
      intro u
      induction u with
      | nil =>
          intro q h hv
          have hmv := hse q h hv
          rw [List.map_nil, List.nil_append, mmRun]
          by_cases hq : q ∈ D.accept
          · have hmA := (hA (some (q, h)) (decide (q ∈ D.accept))).mpr (decide_eq_true hq)
            rw [mmStep_basis_acc st acc rej hdj _ _ _ hmA hmv]
            change 1 = if D.evalFrom q [] ∈ D.accept then 1 else 0
            simp [DFA.evalFrom, hq]
          · have hmR := (hR (some (q, h)) (decide (q ∈ D.accept))).mpr (decide_eq_false hq)
            rw [mmStep_basis_rej st acc rej hdj _ _ _ hmR hmv]
            change 0 = if D.evalFrom q [] ∈ D.accept then 1 else 0
            simp [DFA.evalFrom, hq]
      | cons a u ih =>
          intro q h hv
          have hmv := hsc a q h hv
          rw [List.map_cons, List.cons_append, mmRun]
          dsimp only [fChar] at hmv
          by_cases hr : ¬ QActive (D.step q a)
          · rw [ite_pos' hr] at hmv
            have hal := hallAccept_spec hr u
            cases hc : allAccept (D.step q a)
            · have hmR := (hR (some (q, h)) (allAccept (D.step q a))).mpr hc
              rw [mmStep_basis_rej st acc rej hdj _ _ _ hmR hmv, mmRun_zero]
              simp [DFA.evalFrom_cons, hal, hc]
            · have hmA := (hA (some (q, h)) (allAccept (D.step q a))).mpr hc
              rw [mmStep_basis_acc st acc rej hdj _ _ _ hmA hmv, mmRun_zero]
              simp [DFA.evalFrom_cons, hal, hc]
          · by_cases hback : Reach (D.step q a) q
            · rw [ite_neg' hr, ite_pos' hback] at hmv
              rw [mmStep_basis_non st acc rej _ _ _ (hN _) hmv]
              exact ih (D.step q a) h (hval_step_same a hv (not_not.mp hr) hback)
            · rw [ite_neg' hr, ite_neg' hback] at hmv
              rw [mmStep_basis_non st acc rej _ _ _ (hN _) hmv]
              exact ih (D.step q a) (pushHist q h) (hval_step_jump a hv (not_not.mp hr) hback)
    have hacc_iff : D.eval w ∈ D.accept ↔ w ∈ L := by rw [← @DFA.mem_accepts α Q D w, hacc]; rfl
    have hmw : markedWord w = Sum.inr false :: (w.map Sum.inl ++ [Sum.inr true]) := rfl
    rw [hmw, mmRun]
    have hmv := hsi
    dsimp only [fInit] at hmv
    by_cases hstart : QActive D.start
    · rw [ite_pos' hstart] at hmv
      rw [mmStep_basis_non st acc rej _ _ _ (hN _) hmv,
        hrun_suf w D.start emptyHist (hval_empty D.start hstart)]
      change (if D.eval w ∈ D.accept then (1 : ℝ) else 0) = if w ∈ L then 1 else 0
      simp [hacc_iff]
    · rw [ite_neg' hstart] at hmv
      have hal := hallAccept_spec hstart w
      cases hc : allAccept D.start
      · have hmR := (hR none (allAccept D.start)).mpr hc
        rw [mmStep_basis_rej st acc rej hdj _ _ _ hmR hmv, mmRun_zero]
        have hnotin : w ∉ L := fun hw => by
          have h1 := hal.mp (hacc_iff.mpr hw); rw [hc] at h1; cases h1
        simp [hnotin]
      · have hmA := (hA none (allAccept D.start)).mpr hc
        rw [mmStep_basis_acc st acc rej hdj _ _ _ hmA hmv, mmRun_zero]
        have hmem : w ∈ L := hacc_iff.mp (hal.mpr hc)
        simp [hmem]
  have hwt : ∀ w : List α, M.acceptanceWeight w = if w ∈ L then 1 else 0 := fun w =>
    hrun_abstract step accept reject hdisj hacc_mem hrej_mem hnon_inl hstep_init hstep_char hstep_end w
  exact inRFA_of_fintype M ⟨permStep, accept, reject, hdisj, rfl⟩
    (fun w hw => by simp [hwt w, hw]) (fun w hw => by simp [hwt w, hw])

/-- **Ambainis–Freivalds Exact `> 7/9` Equivalence (`mm1qfa_gt_seven_ninths_iff_rfa`):**
A language `L` over an alphabet `α` is recognized by an `MM-1QFA` with probability strictly
greater than `7/9` (`error < 2/9`) if and only if `L` is recognized by a `0`-error deterministic
reversible finite automaton (`InRFA`), which holds if and only if `L` is regular and its minimal
DFA avoids `HasForbiddenConstruction`. -/
theorem mm1qfa_gt_seven_ninths_iff_rfa {α : Type} (L : Set (List α)) :
    InMM1QFA_gtSevenNinths L ↔ InRFA L := by
  constructor
  · rintro ⟨n, M, ε, hε, hmm, hrec⟩
    have hreg : Language.IsRegular (L : Language α) := (mixed1qfa_iff_regular (L : Language α)).mp
      (mm_recognizes_implies_mixed ⟨n, M, hmm, ⟨ε, hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩⟩)
    obtain ⟨Q, _, D, hacc, hreach, hred⟩ := exists_minimal_dfa hreg
    let _ := Classical.decEq Q
    have hno : ¬ HasForbiddenConstruction D := fun hforb =>
      forbidden_not_gt_seven_ninths D hreach hred hacc hforb M hmm hε hrec
    exact no_forbidden_implies_rfa D hacc hno
  · exact rfa_implies_mm1qfa_gtSevenNinths


/-! ## Section 3: The `7/9` Threshold Witness `a^* b^*` at `p³ + p = 1` -/

/-- Language `a^* b^*` encoded over `Bool` (`false` = `a`, `true` = `b`). -/
def aStarBStar : Set (List Bool) :=
  { w | ∃ m k : ℕ, w = List.replicate m false ++ List.replicate k true }

/-- Existence of the unique root `p ∈ (0.68, 0.69)` of `p³ + p = 1`. -/
theorem aStarBStar_root_exists : ∃ p : ℝ, (0.68 : ℝ) < p ∧ p < (0.69 : ℝ) ∧ p ^ 3 + p = 1 := by
  let f : ℝ → ℝ := fun x => x ^ 3 + x
  have hcont : Continuous f := (continuous_pow 3).add continuous_id
  have hlo : f (0.68 : ℝ) < 1 := by dsimp [f]; norm_num
  have hhi : 1 < f (0.69 : ℝ) := by dsimp [f]; norm_num
  obtain ⟨p, hpIcc, hpeq⟩ := intermediate_value_Icc (by norm_num : (0.68 : ℝ) ≤ 0.69)
    hcont.continuousOn ⟨hlo.le, hhi.le⟩
  have hne68 : p ≠ 0.68 := fun h => by rw [h] at hpeq; dsimp [f] at hpeq; norm_num at hpeq
  have hne69 : p ≠ 0.69 := fun h => by rw [h] at hpeq; dsimp [f] at hpeq; norm_num at hpeq
  exact ⟨p, lt_of_le_of_ne hpIcc.1 hne68.symm, lt_of_le_of_ne hpIcc.2 hne69, hpeq⟩

/-- Coordinate action of `permUnitary σ`: `(permUnitary σ).val *ᵥ v` shifts index by `σ.symm`. -/
private theorem permUnitary_mulVec_apply {Q : Type*} [Fintype Q] [DecidableEq Q]
    (σ : Equiv.Perm Q) (v : Q → ℂ) (i : Q) :
    ((permUnitary σ).val *ᵥ v) i = v (σ.symm i) := by
  simp only [permUnitary, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro j _ hj; simp [show i ≠ σ j from fun h => hj (σ.symm_apply_eq.mpr h).symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/- Embeds a real orthogonal matrix `Aᵀ * A = 1` as a unitary matrix over `ℂ`. -/
private noncomputable def realOrthogonalToUnitary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ * A = 1) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨A.map Complex.ofReal, by
    rw [Matrix.mem_unitaryGroup_iff']
    have hstar : star (A.map Complex.ofReal) = Aᵀ.map Complex.ofReal := by
      ext i j; simp [Matrix.star_apply, Matrix.transpose_apply]
    rw [hstar]
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply]
    have hpt : (∑ x : Fin n, (Aᵀ i x : ℂ) * (A x j : ℂ)) = ((∑ x : Fin n, Aᵀ i x * A x j : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hpt]
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hA
    simp only [Matrix.mul_apply, Matrix.one_apply] at hij
    rw [hij]
    split_ifs <;> simp⟩

/-- Clean `Fin 4` vector builder without tuple/head-tail reduction overhead. -/
private def vec4 {α : Type*} (a b c d : α) (i : Fin 4) : α :=
  match i.1 with | 0 => a | 1 => b | 2 => c | _ => d

private theorem vec4_0 {α : Type*} (a b c d : α) : vec4 a b c d 0 = a := rfl
private theorem vec4_1 {α : Type*} (a b c d : α) : vec4 a b c d 1 = b := rfl
private theorem vec4_2 {α : Type*} (a b c d : α) : vec4 a b c d 2 = c := rfl
private theorem vec4_3 {α : Type*} (a b c d : α) : vec4 a b c d 3 = d := rfl

private theorem swap03_apply (i : Fin 4) :
    Equiv.swap (0 : Fin 4) 3 i = vec4 (3 : Fin 4) 1 2 0 i := by fin_cases i <;> decide

private theorem swap0312_symm (i : Fin 4) :
    (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2).symm i = vec4 (3 : Fin 4) 2 1 0 i := by
  fin_cases i <;> decide

/-- Longest prefix of a fixed Boolean `b`, returning `(m, rest)` where `rest` starts with `!b`. -/
private theorem list_span_bool (b : Bool) (u : List Bool) :
    ∃ m : ℕ, ∃ rest : List Bool,
      u = List.replicate m b ++ rest ∧ (rest = [] ∨ ∃ rest', rest = (!b) :: rest') := by
  induction u with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons a u ih =>
      by_cases h : a = b
      · subst h; obtain ⟨m, rest, h1, h2⟩ := ih
        exact ⟨m + 1, rest, by simp [List.replicate_succ, h1], h2⟩
      · have hnot : a = !b := by cases a <;> cases b <;> simp_all
        exact ⟨0, a :: u, rfl, Or.inr ⟨u, by simp [hnot]⟩⟩

/-- Canonical decomposition of every word outside `a^* b^*` at its first `b...ba` violation. -/
private theorem aStarBStar_compl_decomp (w : List Bool) (hw : w ∉ aStarBStar) :
    ∃ m k r : ℕ, ∃ v : List Bool,
      w = List.replicate m false ++ List.replicate (k + 1) true ++ [false] ++
          List.replicate r false ++ v ∧ (v = [] ∨ ∃ v', v = true :: v') := by
  obtain ⟨m, rest, rfl, hrest⟩ := list_span_bool false w
  rcases hrest with rfl | ⟨rest', rfl⟩
  · exact absurd ⟨m, 0, by simp⟩ hw
  · obtain ⟨k, tail, htr, htail⟩ := list_span_bool true rest'
    rw [show ((!false) :: rest') = List.replicate (k + 1) true ++ tail by
      rw [Bool.not_false, List.replicate_succ, htr]; rfl] at hw ⊢
    rcases htail with rfl | ⟨tail', hteq⟩
    · exact absurd ⟨m, k + 1, by simp⟩ hw
    · obtain ⟨r, v, rfl, hv⟩ := list_span_bool false tail'
      exact ⟨m, k, r, v, by simp [hteq, List.append_assoc], by simpa using hv⟩

/-- Initial preparation unitary for `aStarBStarMM`: sends `|0⟩ ↦ √(1 - p)|0⟩ + √p|1⟩`. -/
noncomputable def aStarBStarInitU (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Matrix.unitaryGroup (Fin 4) ℂ :=
  realOrthogonalToUnitary
    (Matrix.of fun i j : Fin 4 =>
      match i.1, j.1 with
      | 0, 0 => Real.sqrt (1 - p) | 0, 1 => -Real.sqrt p
      | 1, 0 => Real.sqrt p       | 1, 1 => Real.sqrt (1 - p)
      | 2, 2 => 1                 | 3, 3 => 1
      | _, _ => 0)
    (by
      have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
      have hs1 : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt (by linarith)
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl] <;>
        dsimp <;> (try norm_num) <;> linarith [hsp, hs1])

/-- Transition unitary on symbol `a` (`false`) for the Ambainis–Freivalds `4`-state `MM-1QFA`. -/
noncomputable def aStarBStarUnitaryA (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Matrix.unitaryGroup (Fin 4) ℂ :=
  realOrthogonalToUnitary
    (Matrix.of fun i j : Fin 4 =>
      match i.1, j.1 with
      | 0, 0 => 1 - p                     | 0, 1 => Real.sqrt (p * (1 - p)) | 0, 3 => Real.sqrt p
      | 1, 0 => Real.sqrt (p * (1 - p))   | 1, 1 => p                       | 1, 3 => -Real.sqrt (1 - p)
      | 2, 2 => 1
      | 3, 0 => Real.sqrt p               | 3, 1 => -Real.sqrt (1 - p)
      | _, _ => 0)
    (by
      have hsp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
      have hs1_sq : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
      have hsprod : Real.sqrt (p * (1 - p)) = Real.sqrt p * Real.sqrt (1 - p) :=
        Real.sqrt_mul hp0 (1 - p)
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl] <;>
        dsimp <;> (try rw [hsprod]) <;> ring_nf <;> simp only [hsp_sq, hs1_sq] <;> ring)

/-- Explicit `4`-state `MM-1QFA` recognizing `a^* b^*` with probability `p ∈ (0.68, 0.69)` (`p³ + p = 1`). -/
noncomputable def aStarBStarMM (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : OneWayQFA (Fin 4) Bool where
  init := 0
  dynamics := .measureMany
    (fun x => match x with
      | Sum.inr false => aStarBStarInitU p hp0 hp1
      | Sum.inl false => aStarBStarUnitaryA p hp0 hp1
      | Sum.inl true => permUnitary (Equiv.swap 0 3)
      | Sum.inr true => permUnitary (Equiv.swap 0 3 * Equiv.swap 1 2))
    {2} {3} (by decide)

/-- Helper computing step action and acceptance bounds for `aStarBStarMM`. -/
theorem aStarBStarMM_weight_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hroot : p ^ 3 + p = 1) :
    ∀ w : List Bool,
      (w ∈ aStarBStar → (aStarBStarMM p hp0 hp1).acceptanceWeight w = p) ∧
      (w ∉ aStarBStar → (aStarBStarMM p hp0 hp1).acceptanceWeight w ≤ 1 - p) := by
  let st : TapeSymbol Bool → Matrix.unitaryGroup (Fin 4) ℂ
    | Sum.inr false => aStarBStarInitU p hp0 hp1
    | Sum.inl false => aStarBStarUnitaryA p hp0 hp1
    | Sum.inl true => permUnitary (Equiv.swap 0 3)
    | Sum.inr true => permUnitary (Equiv.swap 0 3 * Equiv.swap 1 2)
  let baseVec : Fin 4 → ℂ := vec4 (Real.sqrt (1 - p) : ℂ) (Real.sqrt p : ℂ) 0 0
  let bVec : Fin 4 → ℂ := vec4 0 (Real.sqrt p : ℂ) 0 0
  have hs1p : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt (by linarith)
  have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
  have hsprod : Real.sqrt (p * (1 - p)) = Real.sqrt p * Real.sqrt (1 - p) := Real.sqrt_mul hp0 (1 - p)
  have hVa_base : (st (Sum.inl false)).val *ᵥ baseVec = baseVec := by
    ext i; fin_cases i <;>
      simp [st, aStarBStarUnitaryA, realOrthogonalToUnitary, baseVec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply,
        vec4_0, vec4_1, vec4_2, vec4_3] <;>
      norm_cast
    · rw [hsprod, mul_right_comm, hsp]; ring
    · rw [hsprod, mul_assoc, hs1p]; ring
    · ring
  have hproj_base : projVec ({(2 : Fin 4)} ∪ {3})ᶜ baseVec = baseVec := by
    ext i; fin_cases i <;> simp [projVec, baseVec, vec4_0, vec4_1, vec4_2, vec4_3]
  have hacc_base : subsetWeight ({2} : Finset (Fin 4)) baseVec = 0 := by
    simp [subsetWeight, baseVec, vec4_2]
  have hrej_base : subsetWeight ({3} : Finset (Fin 4)) baseVec = 0 := by
    simp [subsetWeight, baseVec, vec4_3]
  have hVa_step : ∀ (c : ℂ) (a0 r0 : ℝ),
      mmStep st {2} {3} (c • baseVec, a0, r0) (Sum.inl false) = (c • baseVec, a0, r0) := fun c a0 r0 => by
    dsimp only [mmStep]
    have hp : projVec ({(2 : Fin 4)} ∪ {3})ᶜ (c • baseVec) = c • baseVec := by
      ext i; fin_cases i <;> simp [projVec, baseVec, vec4_0, vec4_1, vec4_2, vec4_3]
    rw [Matrix.mulVec_smul, hVa_base, hp, subsetWeight_smul, subsetWeight_smul, hacc_base, hrej_base]; simp
  have hVa_rep : ∀ m (c : ℂ) (a0 r0 : ℝ),
      mmRun st {2} {3} (c • baseVec, a0, r0) ((List.replicate m false).map Sum.inl) =
        (c • baseVec, a0, r0) := fun m c a0 r0 => by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.map_cons, mmRun, hVa_step, ih]
  have hVb_base : ∀ (c a0 r0 : ℝ),
      mmStep st {2} {3} ((c : ℂ) • baseVec, a0, r0) (Sum.inl true) =
        ((c : ℂ) • bVec, a0, r0 + c ^ 2 * (1 - p)) := fun c a0 r0 => by
    dsimp only [mmStep]
    have hmv : (st (Sum.inl true)).val *ᵥ ((c : ℂ) • baseVec) =
        vec4 0 ((c : ℂ) * Real.sqrt p) 0 ((c : ℂ) * Real.sqrt (1 - p)) := by
      ext i; fin_cases i <;>
        simp [st, permUnitary_mulVec_apply, Equiv.symm_swap, swap03_apply, baseVec,
          vec4_0, vec4_1, vec4_2, vec4_3]
    rw [hmv,
      show projVec ({(2 : Fin 4)} ∪ {3})ᶜ
          (vec4 0 ((c : ℂ) * Real.sqrt p) 0 ((c : ℂ) * Real.sqrt (1 - p))) = (c : ℂ) • bVec from by
        ext i; fin_cases i <;> simp [projVec, bVec, vec4_0, vec4_1, vec4_2, vec4_3],
      show subsetWeight ({2} : Finset (Fin 4))
          (vec4 0 ((c : ℂ) * Real.sqrt p) 0 ((c : ℂ) * Real.sqrt (1 - p))) = 0 from by
        simp [subsetWeight, vec4_2],
      show subsetWeight ({3} : Finset (Fin 4))
          (vec4 0 ((c : ℂ) * Real.sqrt p) 0 ((c : ℂ) * Real.sqrt (1 - p))) = c ^ 2 * (1 - p) from by
        simp only [subsetWeight, Finset.sum_singleton, vec4_3, Complex.normSq_mul,
          Complex.normSq_ofReal, hs1p]; ring,
      add_zero]
  have hVb_bVec : ∀ (c : ℂ) (a0 r0 : ℝ),
      mmStep st {2} {3} (c • bVec, a0, r0) (Sum.inl true) = (c • bVec, a0, r0) := fun c a0 r0 => by
    dsimp only [mmStep]
    have hmv : (st (Sum.inl true)).val *ᵥ (c • bVec) = c • bVec := by
      ext i; fin_cases i <;>
        simp [st, permUnitary_mulVec_apply, Equiv.symm_swap, swap03_apply, bVec,
          vec4_0, vec4_1, vec4_2, vec4_3]
    rw [hmv,
      show projVec ({(2 : Fin 4)} ∪ {3})ᶜ (c • bVec) = c • bVec from by
        ext i; fin_cases i <;> simp [projVec, bVec, vec4_0, vec4_1, vec4_2, vec4_3],
      show subsetWeight ({2} : Finset (Fin 4)) (c • bVec) = 0 from by simp [subsetWeight, bVec, vec4_2],
      show subsetWeight ({3} : Finset (Fin 4)) (c • bVec) = 0 from by simp [subsetWeight, bVec, vec4_3]]
    simp
  have hVb_rep : ∀ k (c : ℂ) (a0 r0 : ℝ),
      mmRun st {2} {3} (c • bVec, a0, r0) ((List.replicate k true).map Sum.inl) =
        (c • bVec, a0, r0) := fun k c a0 r0 => by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.map_cons, mmRun, hVb_bVec, ih]
  have hStart : mmStep st {2} {3} (basisKet (0 : Fin 4), 0, 0) (Sum.inr false) = (baseVec, 0, 0) := by
    dsimp only [mmStep]
    have hmv : (st (Sum.inr false)).val *ᵥ basisKet (0 : Fin 4) = baseVec := by
      ext i; fin_cases i <;>
        simp [st, aStarBStarInitU, realOrthogonalToUnitary, basisKet, baseVec,
          Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          vec4_0, vec4_1, vec4_2, vec4_3]
    rw [hmv, hproj_base, hacc_base, hrej_base]; simp
  have hEnd_pos : ∀ (v : Fin 4 → ℂ) (a0 r0 : ℝ), v 1 = (Real.sqrt p : ℂ) → v 2 = 0 →
      (mmStep st {2} {3} (v, a0, r0) (Sum.inr true)).2.1 = a0 + p := fun v a0 r0 hv1 _ => by
    dsimp only [mmStep, subsetWeight]
    have hmv : ((st (Sum.inr true)).val *ᵥ v) 2 = v 1 := by
      simp [st, permUnitary_mulVec_apply, swap0312_symm, vec4_2]
    simp [hmv, hv1, Complex.normSq_ofReal, hsp]
  intro w; constructor
  · rintro ⟨m, k, rfl⟩
    have hmw : markedWord (List.replicate m false ++ List.replicate k true) =
        Sum.inr false :: ((List.replicate m false).map Sum.inl ++
          ((List.replicate k true).map Sum.inl ++ [Sum.inr true])) := by
      simp [markedWord, List.map_append, List.append_assoc]
    change (mmRun st {2} {3} (basisKet 0, 0, 0)
      (markedWord (List.replicate m false ++ List.replicate k true))).2.1 = p
    rw [hmw, mmRun, hStart, mmRun_append,
      show baseVec = (1 : ℂ) • baseVec from (one_smul ℂ _).symm, hVa_rep, one_smul]
    cases k with
    | zero =>
        rw [List.replicate_zero, List.map_nil, List.nil_append, mmRun.eq_2, mmRun.eq_1]
        simpa using hEnd_pos baseVec 0 0 rfl rfl
    | succ k =>
        rw [List.replicate_succ, List.map_cons, List.cons_append, mmRun,
          show baseVec = ((1 : ℝ) : ℂ) • baseVec by simp, hVb_base 1 0 0, mmRun_append]
        have h1 : mmRun st {2} {3} (((1 : ℝ) : ℂ) • bVec, 0, 0 + 1 ^ 2 * (1 - p))
            ((List.replicate k true).map Sum.inl) = (bVec, 0, 1 - p) := by
          simpa using hVb_rep k 1 0 (1 - p)
        rw [h1, mmRun.eq_2, mmRun.eq_1]
        simpa using hEnd_pos bVec 0 (1 - p) rfl rfl
  · intro hnotin
    obtain ⟨m, k, r, v, rfl, hv_shape⟩ := aStarBStar_compl_decomp w hnotin
    have hVa_bVec : mmStep st {2} {3} (bVec, 0, 1 - p) (Sum.inl false) =
        ((p : ℂ) • baseVec, 0, (1 - p) + p * (1 - p)) := by
      dsimp only [mmStep]
      let outV := vec4 ((p : ℂ) * Real.sqrt (1 - p)) ((p : ℂ) * Real.sqrt p) 0
        (-(Real.sqrt (1 - p) * Real.sqrt p))
      have hmv : (st (Sum.inl false)).val *ᵥ bVec = outV := by
        ext i; fin_cases i <;>
          simp [st, aStarBStarUnitaryA, realOrthogonalToUnitary, bVec, outV,
            Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply,
            vec4_0, vec4_1, vec4_2, vec4_3]
        rw [hsprod]; norm_cast; rw [mul_assoc, mul_comm (Real.sqrt (1 - p)), ← mul_assoc, hsp]
      rw [hmv,
        show projVec ({(2 : Fin 4)} ∪ {3})ᶜ outV = (p : ℂ) • baseVec from by
          ext i; fin_cases i <;> simp [projVec, outV, baseVec, vec4_0, vec4_1, vec4_2, vec4_3],
        show subsetWeight ({2} : Finset (Fin 4)) outV = 0 from by simp [subsetWeight, outV, vec4_2],
        show subsetWeight ({3} : Finset (Fin 4)) outV = p * (1 - p) from by
          simp only [subsetWeight, Finset.sum_singleton, outV, vec4_3, Complex.normSq_neg,
            Complex.normSq_mul, Complex.normSq_ofReal, hsp, hs1p]; ring,
        add_zero]
    have hVb_rep' : mmRun st {2} {3} (((1 : ℝ) : ℂ) • bVec, 0, 0 + 1 ^ 2 * (1 - p))
        ((List.replicate k true).map Sum.inl) = (bVec, 0, 1 - p) := by
      simpa using hVb_rep k 1 0 (1 - p)
    have hmid_run : mmRun st {2} {3} (basisKet 0, 0, 0)
        (Sum.inr false :: ((List.replicate m false).map Sum.inl ++
          ([Sum.inl true] ++ (List.replicate k true).map Sum.inl ++
            ([Sum.inl false] ++ (List.replicate r false).map Sum.inl)))) =
        ((p : ℂ) • baseVec, 0, (1 - p) + p * (1 - p)) := by
      rw [mmRun, hStart, mmRun_append, show baseVec = (1 : ℂ) • baseVec from (one_smul ℂ _).symm,
        hVa_rep, mmRun_append, List.singleton_append, mmRun,
        show (1 : ℂ) • baseVec = ((1 : ℝ) : ℂ) • baseVec by simp, hVb_base 1 0 0,
        hVb_rep', List.singleton_append, mmRun, hVa_bVec]
      simpa using hVa_rep r (p : ℂ) 0 (1 - p + p * (1 - p))
    have hsplit_sym : markedWord (List.replicate m false ++ List.replicate (k + 1) true ++
        [false] ++ List.replicate r false ++ v) =
        (Sum.inr false :: ((List.replicate m false).map Sum.inl ++
          ([Sum.inl true] ++ (List.replicate k true).map Sum.inl ++
            ([Sum.inl false] ++ (List.replicate r false).map Sum.inl)))) ++
        (match v with | [] => [Sum.inr true] | b :: vs => [Sum.inl b] ++ (vs.map Sum.inl ++ [Sum.inr true])) := by
      cases v <;> simp [markedWord, List.replicate_succ, List.map_append, List.append_assoc]
    have hinv_final : ∀ xs : List (TapeSymbol Bool),
        let out := mmRun st {2} {3} ((p : ℂ) • baseVec, 0, (1 - p) + p * (1 - p)) xs
        out.2.1 + out.2.2 ≤ 1 := fun xs => by
      have hi := mmRun_invariant st (by decide : Disjoint ({(2 : Fin 4)} : Finset _) {3})
        ((p : ℂ) • baseVec, 0, (1 - p) + p * (1 - p)) xs
      dsimp only at hi
      have hnb : vecNormSq baseVec = 1 := by
        simp only [vecNormSq, baseVec, Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3,
          Complex.normSq_ofReal, Complex.normSq_zero, hs1p, hsp]; ring
      have hsum_v : vecNormSq ((p : ℂ) • baseVec) + 0 + ((1 - p) + p * (1 - p)) = 1 := by
        rw [show vecNormSq ((p : ℂ) • baseVec) = Complex.normSq (p : ℂ) * vecNormSq baseVec from by
          simpa using subsetWeight_smul Finset.univ (p : ℂ) baseVec, hnb, Complex.normSq_ofReal]; ring
      linarith [hi.1, vecNormSq_nonneg (mmRun st {2} {3} ((p : ℂ) • baseVec, 0, (1 - p) + p * (1 - p)) xs).1]
    have halg : (1 - p) + p * (1 - p) + p ^ 2 * (1 - p) = p := by nlinarith [hroot]
    change (mmRun st {2} {3} (basisKet 0, 0, 0) (markedWord _)).2.1 ≤ 1 - p
    rw [hsplit_sym, mmRun_append, hmid_run]
    rcases hv_shape with rfl | ⟨vs, rfl⟩
    · have hmv : (st (Sum.inr true)).val *ᵥ ((p : ℂ) • baseVec) =
          vec4 0 0 ((p : ℂ) * Real.sqrt p) ((p : ℂ) * Real.sqrt (1 - p)) := by
        ext i; fin_cases i <;>
          simp [st, permUnitary_mulVec_apply, swap0312_symm, baseVec, vec4_0, vec4_1, vec4_2, vec4_3]
      have hrej : (mmRun st {2} {3} ((p : ℂ) • baseVec, 0, (1 - p) + p * (1 - p)) [Sum.inr true]).2.2 =
          (1 - p) + p * (1 - p) + p ^ 2 * (1 - p) := by
        simp only [mmRun, mmStep, hmv, subsetWeight, Finset.sum_singleton, vec4_3,
          Complex.normSq_mul, Complex.normSq_ofReal, hs1p]; ring
      have h1 := hinv_final [Sum.inr true]; dsimp only at h1; linarith
    · have hb := hVb_base p 0 ((1 - p) + p * (1 - p))
      have hinv2 := mmRun_invariant st (by decide : Disjoint ({(2 : Fin 4)} : Finset _) {3})
        ((p : ℂ) • bVec, 0, (1 - p) + p * (1 - p) + p ^ 2 * (1 - p)) (vs.map Sum.inl ++ [Sum.inr true])
      have h1 := hinv_final ([Sum.inl true] ++ (vs.map Sum.inl ++ [Sum.inr true]))
      dsimp only at h1 hinv2 ⊢; rw [mmRun_append, mmRun, mmRun, hb] at h1 ⊢; linarith [hinv2.2.2]

/-- Minimal `3`-state `DFA` for `a^* b^*`. -/
def aStarBStarDFA : DFA Bool (Fin 3) where
  step q b := match q, b with
    | 0, false => 0
    | 0, true => 1
    | 1, true => 1
    | _, _ => 2
  start := 0
  accept := {0, 1}

/-- `aStarBStarDFA` accepts exactly `aStarBStar`. -/
theorem aStarBStarDFA_accepts : (aStarBStarDFA.accepts : Set (List Bool)) = aStarBStar := by
  ext w
  rw [@DFA.mem_accepts Bool (Fin 3) aStarBStarDFA w]
  constructor
  · intro hw
    have hq : ∀ (q : Fin 3) (u : List Bool), aStarBStarDFA.evalFrom q u ∈ ({0, 1} : Set (Fin 3)) →
        (q = 0 → u ∈ aStarBStar) ∧ (q = 1 → ∃ k, u = List.replicate k true) ∧ q ≠ 2 := by
      intro q u; induction u generalizing q with
      | nil =>
          intro h; fin_cases q <;> dsimp at h ⊢
          · exact ⟨fun _ => ⟨0, 0, rfl⟩, fun h0 => absurd h0 (by decide), by decide⟩
          · exact ⟨fun h0 => absurd h0 (by decide), fun _ => ⟨0, rfl⟩, by decide⟩
          · simp at h
      | cons a u ih =>
          intro h
          have ih' := ih (aStarBStarDFA.step q a) (by simpa [DFA.evalFrom_cons] using h)
          fin_cases q <;> cases a <;> dsimp [aStarBStarDFA] at ih' ⊢
          · obtain ⟨m, k, hk⟩ := ih'.1 rfl
            exact ⟨fun _ => ⟨m + 1, k, by simp [List.replicate_succ, hk]⟩,
              fun h0 => absurd h0 (by decide), by decide⟩
          · obtain ⟨k, hk⟩ := ih'.2.1 rfl
            exact ⟨fun _ => ⟨0, k + 1, by simp [List.replicate_succ, hk]⟩,
              fun h0 => absurd h0 (by decide), by decide⟩
          · exfalso; exact ih'.2.2 rfl
          · obtain ⟨k, hk⟩ := ih'.2.1 rfl
            exact ⟨fun h0 => absurd h0 (by decide),
              fun _ => ⟨k + 1, by simp [List.replicate_succ, hk]⟩, by decide⟩
          · exfalso; exact ih'.2.2 rfl
          · exfalso; exact ih'.2.2 rfl
    exact (hq 0 w hw).1 rfl
  · rintro ⟨m, k, rfl⟩
    change aStarBStarDFA.evalFrom 0 (List.replicate m false ++ List.replicate k true) ∈ ({0, 1} : Set (Fin 3))
    have hm : ∀ n : ℕ, aStarBStarDFA.evalFrom 0 (List.replicate n false) = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, DFA.evalFrom_cons]; dsimp [aStarBStarDFA]; exact ih
    have hk : ∀ n (q : Fin 3), (q = 0 ∨ q = 1) →
        aStarBStarDFA.evalFrom q (List.replicate n true) ∈ ({0, 1} : Set (Fin 3)) := fun n => by
      induction n with
      | zero => intro q hq; simpa using hq
      | succ n ih => intro q hq; rcases hq with rfl | rfl <;> exact ih 1 (Or.inr rfl)
    rw [dfa_evalFrom_append, hm]; exact hk k 0 (Or.inl rfl)

/-- `aStarBStarDFA` is reachable and reduced, and contains `HasForbiddenConstruction`. -/
theorem aStarBStar_not_gt_seven_ninths : ¬ InMM1QFA_gtSevenNinths aStarBStar := by
  have hreach : IsReachableDFA aStarBStarDFA := fun q => by
    fin_cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[true], rfl⟩
    · exact ⟨[true, false], rfl⟩
  have hred : IsReducedDFA aStarBStarDFA := fun q₁ q₂ hne => by
    fin_cases q₁ <;> fin_cases q₂ <;>
      first
      | exact absurd rfl hne
      | (refine ⟨[], ?_⟩; simp [aStarBStarDFA]; done)
      | (refine ⟨[false], ?_⟩; simp [aStarBStarDFA])
  have hforb : HasForbiddenConstruction aStarBStarDFA :=
    ⟨0, 1, [true], [], [false], by decide, rfl, rfl, by simp [aStarBStarDFA], by simp [aStarBStarDFA]⟩
  rintro ⟨n, M, ε, hε, hmm, hrec⟩
  exact forbidden_not_gt_seven_ninths aStarBStarDFA hreach hred aStarBStarDFA_accepts hforb M hmm hε hrec

/-- **Ambainis–Freivalds `7/9` Threshold Separation (`mm1qfa_seven_ninths_gap`):**
`a^* b^*` is recognized by an explicit `4`-state `MM-1QFA` with acceptance margin
`p ∈ (0.68, 0.69)` (`p³ + p = 1`, `> 2/3`), hence `a^* b^* ∈ MM-1QFA`, whereas
`a^* b^* ∉ MM_{>7/9}` (`mm1qfa_gt_seven_ninths_iff_rfa` / `InRFA`). -/
theorem mm1qfa_seven_ninths_gap :
    (∃ p : ℝ, (0.68 : ℝ) < p ∧ p < (0.69 : ℝ) ∧ p ^ 3 + p = 1 ∧
      ∃ (M : OneWayQFA (Fin 4) Bool), M.IsMeasureMany ∧
        (∀ w ∈ aStarBStar, M.acceptanceWeight w = p) ∧
        (∀ w ∉ aStarBStar, M.acceptanceWeight w ≤ 1 - p) ∧
        RecognizesWithError M aStarBStar (1 - p)) ∧
    InMM1QFA aStarBStar ∧
    ¬ InMM1QFA_gtSevenNinths aStarBStar ∧
    ¬ InRFA aStarBStar := by
  obtain ⟨p, hp68, hp69, hroot⟩ := aStarBStar_root_exists
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hwb := aStarBStarMM_weight_bounds hp0 hp1 hroot
  have hrec : RecognizesWithError (aStarBStarMM p hp0 hp1) aStarBStar (1 - p) :=
    ⟨by linarith, by linarith, fun w hw => by rw [(hwb w).1 hw]; linarith,
      fun w hw => (hwb w).2 hw⟩
  refine ⟨⟨p, hp68, hp69, hroot, aStarBStarMM p hp0 hp1, ⟨_, _, _, _, rfl⟩,
    fun w hw => (hwb w).1 hw, fun w hw => (hwb w).2 hw, hrec⟩,
    ⟨4, aStarBStarMM p hp0 hp1, ⟨_, _, _, _, rfl⟩, 1 - p, hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩,
    aStarBStar_not_gt_seven_ninths, fun hrfa => aStarBStar_not_gt_seven_ninths (rfa_implies_mm1qfa_gtSevenNinths hrfa)⟩

/-! ## Section 4: `MM-1QFA` Closure Laws & Brodsky–Pippenger Partial-Order Condition -/

/-- Left quotient `u \ L = {w | u ++ w ∈ L}`. -/
def leftQuot {α : Type*} (u : List α) (L : Set (List α)) : Set (List α) :=
  { w | u ++ w ∈ L }

/-- Right quotient `L / u = {w | w ++ u ∈ L}`. -/
def rightQuot {α : Type*} (L : Set (List α)) (u : List α) : Set (List α) :=
  { w | w ++ u ∈ L }

/-- Swaps `Sum.inl q ↔ Sum.inr q` only for non-halting states `q ∈ (accept ∪ reject)ᶜ`. -/
def nonHaltingSwapFun {Q : Type*} [DecidableEq Q] (non : Finset Q) : Q ⊕ Q → Q ⊕ Q
  | Sum.inl q => if q ∈ non then Sum.inr q else Sum.inl q
  | Sum.inr q => if q ∈ non then Sum.inl q else Sum.inr q

/-- `nonHaltingSwapFun` is an involution. -/
theorem nonHaltingSwapFun_involutive {Q : Type*} [DecidableEq Q] (non : Finset Q) :
    Function.Involutive (nonHaltingSwapFun non) := fun x => by
  cases x with
  | inl q => by_cases h : q ∈ non <;> simp [nonHaltingSwapFun, h]
  | inr q => by_cases h : q ∈ non <;> simp [nonHaltingSwapFun, h]

/-- Error-preserving complement closure for `MM-1QFA` (preserving exact error `ε`). -/
theorem mm_closure_complement_err {α : Type*} {L : Set (List α)} {ε : ℝ}
    {n : ℕ} (M : OneWayQFA (Fin n) α) (hmm : M.IsMeasureMany) (hrec : RecognizesWithError M L ε) :
    ∃ (n' : ℕ) (M' : OneWayQFA (Fin n') α), M'.IsMeasureMany ∧ RecognizesWithError M' Lᶜ ε := by
  rcases hmm with ⟨step, accept, reject, hdisj, hd⟩
  let non : Finset (Fin n) := (accept ∪ reject)ᶜ
  let accept' : Finset (Fin n ⊕ Fin n) :=
    reject.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ non.map ⟨Sum.inr, Sum.inr_injective⟩
  let reject' : Finset (Fin n ⊕ Fin n) := accept.map ⟨Sum.inl, Sum.inl_injective⟩
  have hdisj' : Disjoint accept' reject' := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [accept', reject', Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hz1 hz2
    rcases hz2 with ⟨q₂, hq₂, rfl⟩
    rcases hz1 with ⟨q₁, hq₁, hqq⟩ | ⟨q₁, hq₁, hqq⟩
    · exact Finset.disjoint_left.mp hdisj hq₂ (by cases hqq; exact hq₁)
    · cases hqq
  let nonSwap := permUnitary (nonHaltingSwapFun_involutive non).toPerm
  have hd_ar : Disjoint (reject.map ⟨Sum.inl, Sum.inl_injective⟩)
      (non.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [Finset.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  let step' : TapeSymbol α → Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ
    | Sum.inr true => nonSwap * blockDiagUnitary (step (Sum.inr true)) 1
    | a => blockDiagUnitary (step a) 1
  let M' : OneWayQFA (Fin n ⊕ Fin n) α := ⟨Sum.inl M.init, .measureMany step' accept' reject' hdisj'⟩
  have hmem_non' : ∀ q, (Sum.inl q ∉ accept' ∧ Sum.inl q ∉ reject') ↔ (q ∉ accept ∧ q ∉ reject) := fun q => by
    simp only [accept', reject', Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun ha => h2 ⟨q, ha, rfl⟩, fun hr => h1 (Or.inl ⟨q, hr, rfl⟩)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rintro (⟨_, hq', hqq⟩ | ⟨_, _, hqq⟩) <;> [exact h2 (by cases hqq; exact hq'); cases hqq],
        by rintro ⟨_, hq', hqq⟩; exact h1 (by cases hqq; exact hq')⟩
  have hrun_mid : ∀ (v : Fin n → ℂ) (a0 r0 : ℝ) (xs : List (TapeSymbol α)),
      (∀ x ∈ xs, x ≠ Sum.inr true) →
      mmRun step' accept' reject' (Sum.elim v 0, r0, a0) xs =
        let res := mmRun step accept reject (v, a0, r0) xs
        (Sum.elim res.1 0, res.2.2, res.2.1) := fun v a0 r0 xs hno => by
    induction xs generalizing v a0 r0 with
    | nil => rfl
    | cons x xs ih =>
        have hstep' : step' x = blockDiagUnitary (step x) 1 := by
          rcases x with c | (_ | _) <;> first | rfl | exact absurd rfl (hno _ (by simp))
        dsimp only [mmRun, mmStep]
        rw [hstep', blockDiagUnitary_mulVec, Matrix.mulVec_zero]
        have hproj : projVec (accept' ∪ reject')ᶜ (Sum.elim ((step x).val *ᵥ v) 0) =
            Sum.elim (projVec non ((step x).val *ᵥ v)) 0 := by
          ext z; rcases z with q | q
          · by_cases hq : q ∈ non
            · have hq' : q ∉ accept ∧ q ∉ reject :=
                not_or.mp (by simpa [non, Finset.mem_compl, Finset.mem_union] using hq)
              simp [projVec, Finset.mem_compl, hq, (hmem_non' q).mpr hq']
            · have hq'' : ¬ (Sum.inl q ∉ accept' ∧ Sum.inl q ∉ reject') := fun h => hq (Finset.mem_compl.mpr (by
                have := (hmem_non' q).mp h; simp [this]))
              simp [projVec, Finset.mem_compl, hq, hq'']
          · by_cases hq : q ∈ non <;> simp [projVec, accept', reject', hq]
        have hwA : subsetWeight accept' (Sum.elim ((step x).val *ᵥ v) 0) =
            subsetWeight reject ((step x).val *ᵥ v) := by
          dsimp only [accept']; rw [subsetWeight_union_disjoint hd_ar]; simp [subsetWeight]
        have hwR : subsetWeight reject' (Sum.elim ((step x).val *ᵥ v) 0) =
            subsetWeight accept ((step x).val *ᵥ v) := by simp [reject', subsetWeight]
        rw [hproj, hwA, hwR]
        exact ih _ _ _ fun y hy => hno y (by simp [hy])
  have hwt : ∀ w : List α, M'.acceptanceWeight w = 1 - M.acceptanceWeight w := by
    intro w
    have hpre : markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] := rfl
    have hno : ∀ x ∈ Sum.inr false :: w.map Sum.inl, x ≠ Sum.inr true := fun x hx => by
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨_, _, rfl⟩ <;> simp
    have hinit : (basisKet M'.init : Fin n ⊕ Fin n → ℂ) = Sum.elim (basisKet M.init) 0 := by
      ext z; cases z <;> simp [M', basisKet]
    let mid := mmRun step accept reject (basisKet M.init, 0, 0) (Sum.inr false :: w.map Sum.inl)
    have hmid_inv := mmRun_invariant step hdisj (basisKet M.init, 0, 0) (Sum.inr false :: w.map Sum.inl)
    dsimp only at hmid_inv; rw [basisKet_normSq] at hmid_inv
    have hm' : M'.acceptanceWeight w =
        (mmRun step' accept' reject' (basisKet M'.init, 0, 0) (markedWord w)).2.1 := by
      simp [OneWayQFA.acceptanceWeight, M', measureManyWeight]
    have hm : M.acceptanceWeight w =
        (mmRun step accept reject (basisKet M.init, 0, 0) (markedWord w)).2.1 := by
      simp [OneWayQFA.acceptanceWeight, hd, measureManyWeight]
    have hstep1' : (mmRun step' accept' reject' (Sum.elim mid.1 0, mid.2.2, mid.2.1) [Sum.inr true]).2.1 =
        mid.2.2 + subsetWeight accept' ((step' (Sum.inr true)).val *ᵥ Sum.elim mid.1 0) := rfl
    have hstep1 : (mmRun step accept reject mid [Sum.inr true]).2.1 =
        mid.2.1 + subsetWeight accept ((step (Sum.inr true)).val *ᵥ mid.1) := rfl
    rw [hm', hm, hpre, mmRun_append, mmRun_append]
    change (mmRun step' accept' reject' (mmRun step' accept' reject' (basisKet M'.init, 0, 0)
      (Sum.inr false :: w.map Sum.inl)) [Sum.inr true]).2.1 =
      1 - (mmRun step accept reject mid [Sum.inr true]).2.1
    rw [hinit, hrun_mid (basisKet M.init) 0 0 _ hno]
    dsimp only
    change (mmRun step' accept' reject' (Sum.elim mid.1 0, mid.2.2, mid.2.1) [Sum.inr true]).2.1 =
      1 - (mmRun step accept reject mid [Sum.inr true]).2.1
    rw [hstep1', hstep1]
    let vSwap : Fin n ⊕ Fin n → ℂ := fun z => match z with
      | Sum.inl q => if q ∈ non then 0 else ((step (Sum.inr true)).val *ᵥ mid.1) q
      | Sum.inr q => if q ∈ non then ((step (Sum.inr true)).val *ᵥ mid.1) q else 0
    have hswap : (step' (Sum.inr true)).val *ᵥ Sum.elim mid.1 0 = vSwap := by
      have hst : step' (Sum.inr true) = nonSwap * blockDiagUnitary (step (Sum.inr true)) 1 := rfl
      rw [hst, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, blockDiagUnitary_mulVec, Matrix.mulVec_zero]
      ext z
      change ((permUnitary (nonHaltingSwapFun_involutive non).toPerm).val *ᵥ
        Sum.elim ((step (Sum.inr true)).val *ᵥ mid.1) (0 : Fin n → ℂ)) z = _
      rw [permUnitary_mulVec_apply, show (nonHaltingSwapFun_involutive non).toPerm.symm z =
        nonHaltingSwapFun non z from
        (Equiv.symm_apply_eq _).mpr (nonHaltingSwapFun_involutive non z).symm]
      cases z with
      | inl q => by_cases hq : q ∈ non <;> simp [nonHaltingSwapFun, vSwap, hq]
      | inr q => by_cases hq : q ∈ non <;> simp [nonHaltingSwapFun, vSwap, hq]
    rw [hswap]; dsimp only [accept']; rw [subsetWeight_union_disjoint hd_ar]
    have hwR : subsetWeight (reject.map ⟨Sum.inl, Sum.inl_injective⟩) vSwap =
        subsetWeight reject ((step (Sum.inr true)).val *ᵥ mid.1) := by
      simp only [subsetWeight, Finset.sum_map, Function.Embedding.coeFn_mk, vSwap]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp [show q ∉ non from by simp [non, Finset.mem_compl, hq]]
    have hwN : subsetWeight (non.map ⟨Sum.inr, Sum.inr_injective⟩) vSwap =
        subsetWeight non ((step (Sum.inr true)).val *ᵥ mid.1) := by
      simp only [subsetWeight, Finset.sum_map, Function.Embedding.coeFn_mk, vSwap]
      exact Finset.sum_congr rfl fun q hq => by simp [hq]
    rw [hwR, hwN]
    have hsplit_v : subsetWeight accept ((step (Sum.inr true)).val *ᵥ mid.1) +
        subsetWeight reject ((step (Sum.inr true)).val *ᵥ mid.1) +
        subsetWeight non ((step (Sum.inr true)).val *ᵥ mid.1) = vecNormSq mid.1 := by
      rw [← subsetWeight_union_disjoint hdisj, subsetWeight_add_compl, unitary_mulVec_normSq]
    linarith [hmid_inv.1, hsplit_v]
  let e := Fintype.equivFin (Fin n ⊕ Fin n)
  refine ⟨Fintype.card (Fin n ⊕ Fin n), reindexOneWayQFA e M',
    reindexOneWayQFA_isMeasureMany _ _ ⟨_, _, _, _, rfl⟩,
    hrec.1, hrec.2.1, fun w hw => ?_, fun w hw => ?_⟩ <;>
    rw [reindexOneWayQFA_acceptanceWeight, hwt]
  · linarith [hrec.2.2.2 w hw]
  · linarith [hrec.2.2.1 w (by simpa using hw)]

/-- Bounded-error complement closure for `MM-1QFA`. -/
theorem mm_closure_complement {α : Type*} {L : Set (List α)} (h : InMM1QFA L) : InMM1QFA Lᶜ := by
  rcases h with ⟨n, M, hmm, ε, h0, h1, hL, hLc⟩
  obtain ⟨n', M', hmm', h0', h1', hL', hLc'⟩ := mm_closure_complement_err M hmm ⟨h0, h1, hL, hLc⟩
  exact ⟨n', M', hmm', ε, h0', h1', hL', hLc'⟩

/-- Involutive stage-routing map moving halting states of `M` into stage chamber `j : Fin K`. -/
def routeHaltFun {n K : ℕ} (accept reject : Finset (Fin n)) (j : Fin K) :
    Fin n ⊕ (Fin K × Bool × Fin n) → Fin n ⊕ (Fin K × Bool × Fin n)
  | Sum.inl q =>
      if q ∈ accept then Sum.inr (j, true, q)
      else if q ∈ reject then Sum.inr (j, false, q)
      else Sum.inl q
  | Sum.inr (j', b, q) =>
      if j' = j then
        if (b = true ∧ q ∈ accept) ∨ (b = false ∧ q ∈ reject) then Sum.inl q
        else Sum.inr (j', b, q)
      else Sum.inr (j', b, q)

/-- `routeHaltFun` is an involution whenever `accept` and `reject` are disjoint. -/
theorem routeHaltFun_involutive {n K : ℕ} {accept reject : Finset (Fin n)}
    (hdisj : Disjoint accept reject) (j : Fin K) :
    Function.Involutive (routeHaltFun accept reject j) := fun x => by
  rcases x with q | ⟨j', b, q⟩
  · dsimp only [routeHaltFun]
    by_cases ha : q ∈ accept
    · simp [ha]
    · by_cases hr : q ∈ reject
      · simp [ha, hr]
      · simp [ha, hr]
  · dsimp only [routeHaltFun]
    by_cases hj : j' = j
    · subst hj
      cases b
      · by_cases hr : q ∈ reject
        · have ha : q ∉ accept := Finset.disjoint_right.mp hdisj hr
          simp [hr, ha]
        · simp [hr]
      · by_cases ha : q ∈ accept
        · simp [ha]
        · simp [ha]
    · simp [hj]

/-- Single deferred-measurement unitary step at chamber index `j : Fin K`. -/
def singleDeferredStep {n K : ℕ} {α : Type*}
    (step : TapeSymbol α → Matrix.unitaryGroup (Fin n) ℂ) (accept reject : Finset (Fin n))
    (hdisj : Disjoint accept reject) (j : Fin K) (a : TapeSymbol α) :
    Matrix.unitaryGroup (Fin n ⊕ (Fin K × Bool × Fin n)) ℂ :=
  permUnitary (routeHaltFun_involutive hdisj j).toPerm * blockDiagUnitary (step a) 1

/-- Deferred-measurement composition of a list of tape symbols starting at stage offset `j0`. -/
def deferredWordUnitary {n K : ℕ} {α : Type*}
    (step : TapeSymbol α → Matrix.unitaryGroup (Fin n) ℂ) (accept reject : Finset (Fin n))
    (hdisj : Disjoint accept reject) :
    ℕ → List (TapeSymbol α) → Matrix.unitaryGroup (Fin n ⊕ (Fin K × Bool × Fin n)) ℂ
  | _, [] => 1
  | j0, a :: xs =>
      if h : j0 < K then
        deferredWordUnitary step accept reject hdisj (j0 + 1) xs *
          singleDeferredStep step accept reject hdisj ⟨j0, h⟩ a
      else 1

/-- Exact equivalence between `deferredWordUnitary` and `mmRun` when chamber slots `≥ j0` begin at `0`. -/
theorem deferredWordUnitary_mulVec {n K : ℕ} {α : Type*}
    (step : TapeSymbol α → Matrix.unitaryGroup (Fin n) ℂ)
    (accept reject : Finset (Fin n)) (hdisj : Disjoint accept reject) :
    ∀ (xs : List (TapeSymbol α)) (j0 : ℕ), j0 + xs.length ≤ K →
      ∀ (v : Fin n → ℂ) (wR : (Fin K × Bool × Fin n) → ℂ),
      (∀ j b q, j0 ≤ j.1 → wR (j, b, q) = 0) →
      ∃ wR' : (Fin K × Bool × Fin n) → ℂ,
        (deferredWordUnitary step accept reject hdisj j0 xs).val *ᵥ Sum.elim v wR =
          Sum.elim (mmRun step accept reject (v, 0, 0) xs).1 wR' ∧
        (∀ j b q, j.1 < j0 → wR' (j, b, q) = wR (j, b, q)) ∧
        (∀ j b q, j0 + xs.length ≤ j.1 → wR' (j, b, q) = 0) ∧
        (∑ j : Fin K, if j0 ≤ j.1 then ∑ q : Fin n, Complex.normSq (wR' (j, true, q)) else 0) =
          (mmRun step accept reject (v, 0, 0) xs).2.1 ∧
        (∑ j : Fin K, if j0 ≤ j.1 then ∑ q : Fin n, Complex.normSq (wR' (j, false, q)) else 0) =
          (mmRun step accept reject (v, 0, 0) xs).2.2 := by
  intro xs
  induction xs with
  | nil =>
      intro j0 _ v wR hwR
      refine ⟨wR, by simp [deferredWordUnitary, mmRun], fun _ _ _ _ => rfl, fun j b q hj => hwR j b q hj, ?_, ?_⟩
      · refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h1
        · exact Finset.sum_eq_zero fun q _ => by simp [hwR j true q h1]
        · rfl
      · refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h1
        · exact Finset.sum_eq_zero fun q _ => by simp [hwR j false q h1]
        · rfl
  | cons a xs ih =>
      intro j0 hlen v wR hwR
      have hj0 : j0 < K := by simp only [List.length_cons] at hlen; omega
      have hj0_len : (j0 + 1) + xs.length ≤ K := by simp only [List.length_cons] at hlen; omega
      let j_idx : Fin K := ⟨j0, hj0⟩
      let v1 := (step a).val *ᵥ v
      let wR1 : (Fin K × Bool × Fin n) → ℂ := fun (j, b, q) =>
        if j = j_idx then
          if b then (if q ∈ accept then v1 q else 0)
          else (if q ∈ reject then v1 q else 0)
        else wR (j, b, q)
      have hstep1 : (singleDeferredStep step accept reject hdisj j_idx a).val *ᵥ Sum.elim v wR =
          Sum.elim (projVec (accept ∪ reject)ᶜ v1) wR1 := by
        dsimp only [singleDeferredStep]
        rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, blockDiagUnitary_mulVec,
          Submonoid.coe_one, Matrix.one_mulVec]
        ext z
        change (∑ y, (if z = routeHaltFun accept reject j_idx y then (1 : ℂ) else 0) *
          Sum.elim v1 wR y) = _
        have hinj : Function.Injective (routeHaltFun accept reject j_idx) :=
          (routeHaltFun_involutive hdisj j_idx).injective
        rw [Finset.sum_eq_single (routeHaltFun accept reject j_idx z)
          (fun y _ hy => by
            have hne : z ≠ routeHaltFun accept reject j_idx y := fun h => hy (hinj (h.symm.trans
              (routeHaltFun_involutive hdisj j_idx z).symm))
            simp [hne])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [routeHaltFun_involutive hdisj j_idx z, ite_pos' rfl, one_mul]
        rcases z with q | ⟨j', b, q⟩
        · dsimp only [routeHaltFun]
          by_cases ha : q ∈ accept
          · have hnot : q ∉ (accept ∪ reject)ᶜ := fun h =>
              Finset.notMem_compl.mpr (Finset.mem_union_left _ ha) h
            rw [ite_pos' ha]; simp only [Sum.elim_inl]; dsimp only [projVec]
            rw [ite_neg' hnot]; exact hwR j_idx true q le_rfl
          · by_cases hr : q ∈ reject
            · have hnot : q ∉ (accept ∪ reject)ᶜ := fun h =>
                Finset.notMem_compl.mpr (Finset.mem_union_right _ hr) h
              rw [ite_neg' ha, ite_pos' hr]; simp only [Sum.elim_inl]; dsimp only [projVec]
              rw [ite_neg' hnot]; exact hwR j_idx false q le_rfl
            · have hmem : q ∈ (accept ∪ reject)ᶜ :=
                Finset.mem_compl.mpr (Finset.mem_union.not.mpr (not_or.mpr ⟨ha, hr⟩))
              rw [ite_neg' ha, ite_neg' hr]; simp only [Sum.elim_inl]; dsimp only [projVec]
              rw [ite_pos' hmem]
        · dsimp only [routeHaltFun, wR1]
          by_cases hj : j' = j_idx
          · subst hj; cases b
            · by_cases hr : q ∈ reject
              · simp [hr, Finset.disjoint_right.mp hdisj hr]
              · simp [hr, hwR j_idx false q le_rfl]
            · by_cases ha : q ∈ accept <;> simp [ha, hwR j_idx true q le_rfl]
          · simp [hj]
      have hwR1_zero : ∀ j b q, j0 + 1 ≤ j.1 → wR1 (j, b, q) = 0 := fun j b q hj => by
        have hne : j ≠ j_idx := fun h => by subst h; simp [j_idx] at hj
        simp [wR1, hne, hwR j b q (by omega)]
      obtain ⟨wR', hmul', hlt', hgt', hacc', hrej'⟩ :=
        ih (j0 + 1) hj0_len (projVec (accept ∪ reject)ᶜ v1) wR1 hwR1_zero
      have hsplit : ∀ f : Fin K → ℝ,
          (∑ j : Fin K, if j0 ≤ j.1 then f j else 0) =
            f j_idx + ∑ j : Fin K, if j0 + 1 ≤ j.1 then f j else 0 := fun f => by
        have hpt : ∀ j : Fin K, (if j0 ≤ j.1 then f j else 0) =
            (if j = j_idx then f j else 0) + (if j0 + 1 ≤ j.1 then f j else 0) := fun j => by
          by_cases hj : j = j_idx
          · subst hj; simp [j_idx]
          · have hne : j.1 ≠ j0 := fun h => hj (Fin.ext h)
            by_cases hge : j0 ≤ j.1 <;> simp [hj, hge, show (j0 + 1 ≤ j.1) ↔ j0 ≤ j.1 from by omega]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hsh := mmRun_shift_acc step accept reject (projVec (accept ∪ reject)ᶜ v1)
        (subsetWeight accept v1) (subsetWeight reject v1) xs
      dsimp only at hsh
      refine ⟨wR', ?_, fun j b q hj => ?_, fun j b q hj => ?_, ?_, ?_⟩
      · simp only [deferredWordUnitary, hj0, ↓reduceDIte, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
        rw [hstep1, hmul']; simp only [mmRun, mmStep, zero_add]
        exact congrArg (fun p => Sum.elim p.1 wR') hsh.symm
      · have hne : j ≠ j_idx := fun h => by subst h; simp [j_idx] at hj
        rw [hlt' j b q (by omega)]; simp [wR1, hne]
      · simpa [List.length_cons, Nat.add_assoc] using hgt' j b q (by simp only [List.length_cons] at hj; omega)
      · have hhead : (∑ q : Fin n, Complex.normSq (wR' (j_idx, true, q))) = subsetWeight accept v1 := by
          simp_rw [show ∀ q, wR' (j_idx, true, q) = wR1 (j_idx, true, q) from
            fun q => hlt' j_idx true q (by simp [j_idx])]
          rw [show (∑ q : Fin n, Complex.normSq (wR1 (j_idx, true, q))) =
              ∑ q : Fin n, if q ∈ accept then Complex.normSq (v1 q) else 0 from
            Finset.sum_congr rfl fun q _ => by by_cases ha : q ∈ accept <;> simp [wR1, ha],
            Finset.sum_ite_mem, Finset.univ_inter]; rfl
        rw [hsplit, hhead, hacc']; simp only [mmRun, mmStep, zero_add]; exact hsh.symm ▸ rfl
      · have hhead : (∑ q : Fin n, Complex.normSq (wR' (j_idx, false, q))) = subsetWeight reject v1 := by
          simp_rw [show ∀ q, wR' (j_idx, false, q) = wR1 (j_idx, false, q) from
            fun q => hlt' j_idx false q (by simp [j_idx])]
          rw [show (∑ q : Fin n, Complex.normSq (wR1 (j_idx, false, q))) =
              ∑ q : Fin n, if q ∈ reject then Complex.normSq (v1 q) else 0 from
            Finset.sum_congr rfl fun q _ => by by_cases hr : q ∈ reject <;> simp [wR1, hr],
            Finset.sum_ite_mem, Finset.univ_inter]; rfl
        rw [hsplit, hhead, hrej']; simp only [mmRun, mmStep, zero_add]; exact hsh.symm ▸ rfl

/-- Shared deferred-measurement tape translator compiling any length-bounded `TapeSymbol β → List (TapeSymbol α)`
map into an exact-probability `MM-1QFA`. -/
theorem mm_closure_deferred_tape {α β : Type*} {n K : ℕ}
    (init : Fin n) (step : TapeSymbol α → Matrix.unitaryGroup (Fin n) ℂ)
    (accept reject : Finset (Fin n)) (hdisj : Disjoint accept reject)
    (tr : TapeSymbol β → List (TapeSymbol α)) (htr : ∀ x, (tr x).length ≤ K) :
    ∃ (n' : ℕ) (M' : OneWayQFA (Fin n') β), M'.IsMeasureMany ∧
      ∀ w : List β, M'.acceptanceWeight w =
        (mmRun step accept reject (basisKet init, 0, 0) ((markedWord w).flatMap tr)).2.1 := by
  let Q' := Fin n ⊕ (Fin K × Bool × Fin n)
  let accept' : Finset Q' := Finset.univ.filter fun z => ∃ j q, z = Sum.inr (j, true, q)
  let reject' : Finset Q' := Finset.univ.filter fun z => ∃ j q, z = Sum.inr (j, false, q)
  have hdisj' : Disjoint accept' reject' := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [accept', reject', Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, _, h1⟩; rcases h2 with ⟨_, _, h2⟩; rw [h1] at h2; cases h2
  let step' : TapeSymbol β → Matrix.unitaryGroup Q' ℂ := fun x =>
    deferredWordUnitary step accept reject hdisj 0 (tr x)
  let M' : OneWayQFA Q' β := ⟨Sum.inl init, .measureMany step' accept' reject' hdisj'⟩
  have hstep'_mv : ∀ (v : Fin n → ℂ) (a0 r0 : ℝ) (x : TapeSymbol β),
      mmStep step' accept' reject' (Sum.elim v 0, a0, r0) x =
        let res := mmRun step accept reject (v, 0, 0) (tr x)
        (Sum.elim res.1 0, a0 + res.2.1, r0 + res.2.2) := by
    intro v a0 r0 x
    obtain ⟨wR', hmul, -, -, hacc', hrej'⟩ :=
      deferredWordUnitary_mulVec step accept reject hdisj (tr x) 0 (by simpa using htr x)
        v 0 (fun _ _ _ _ => rfl)
    dsimp only [mmStep]
    rw [hmul]
    have hproj : projVec (accept' ∪ reject')ᶜ
        (Sum.elim (mmRun step accept reject (v, 0, 0) (tr x)).1 wR') =
        Sum.elim (mmRun step accept reject (v, 0, 0) (tr x)).1 0 := by
      ext z; cases z with
      | inl q =>
          have hmem : Sum.inl q ∈ (accept' ∪ reject')ᶜ := by
            simp only [Finset.mem_compl, Finset.mem_union, accept', reject',
              Finset.mem_filter, Finset.mem_univ, true_and]
            rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
          dsimp only [projVec]; rw [ite_pos' hmem]; rfl
      | inr p =>
          rcases p with ⟨j, b, q⟩
          have hnot : Sum.inr (j, b, q) ∉ (accept' ∪ reject')ᶜ := by
            simp only [Finset.mem_compl, Finset.mem_union, accept', reject',
              Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            cases b <;> [exact Or.inr ⟨j, q, rfl⟩; exact Or.inl ⟨j, q, rfl⟩]
          dsimp only [projVec]; rw [ite_neg' hnot]; rfl
    have hw_bool : ∀ (b : Bool) (S : Finset Q'),
        S = Finset.univ.filter (fun z => ∃ j q, z = Sum.inr (j, b, q)) →
        subsetWeight S (Sum.elim (mmRun step accept reject (v, 0, 0) (tr x)).1 wR') =
          ∑ j : Fin K, ∑ q : Fin n, Complex.normSq (wR' (j, b, q)) := fun b S hS => by
      let fB : Fin K × Fin n → Q' := fun p => Sum.inr (p.1, b, p.2)
      have hinj : Function.Injective fB := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
      have hset : S = Finset.univ.image fB := by
        ext z; simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fB, Prod.exists]
        exact ⟨fun ⟨j, q, h⟩ => ⟨j, q, h.symm⟩, fun ⟨j, q, h⟩ => ⟨j, q, h.symm⟩⟩
      rw [hset, subsetWeight, Finset.sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_prod_type]
      rfl
    simp only [Nat.zero_le, ↓reduceIte] at hacc' hrej'
    rw [hproj, hw_bool true accept' rfl, hw_bool false reject' rfl, hacc', hrej']
  have hrun_all : ∀ (xs : List (TapeSymbol β)) (v : Fin n → ℂ) (a0 r0 : ℝ),
      mmRun step' accept' reject' (Sum.elim v 0, a0, r0) xs =
        let out := mmRun step accept reject (v, 0, 0) (xs.flatMap tr)
        (Sum.elim out.1 0, a0 + out.2.1, r0 + out.2.2) := fun xs => by
    induction xs with
    | nil => intro v a0 r0; simp [mmRun]
    | cons x xs ih =>
        intro v a0 r0; simp only [mmRun, List.flatMap_cons, mmRun_append]
        rw [hstep'_mv, ih]
        have hsh := mmRun_shift_acc step accept reject (mmRun step accept reject (v, 0, 0) (tr x)).1
          (mmRun step accept reject (v, 0, 0) (tr x)).2.1
          (mmRun step accept reject (v, 0, 0) (tr x)).2.2 (xs.flatMap tr)
        dsimp only at hsh ⊢; rw [hsh]; ext <;> simp [add_assoc]
  let e := Fintype.equivFin Q'
  refine ⟨Fintype.card Q', reindexOneWayQFA e M',
    reindexOneWayQFA_isMeasureMany _ _ ⟨_, _, _, _, rfl⟩, fun w => ?_⟩
  rw [reindexOneWayQFA_acceptanceWeight]
  have hinit : (basisKet M'.init : Q' → ℂ) = Sum.elim (basisKet init) 0 := by
    ext z; cases z with
    | inl q =>
        dsimp only [M', basisKet, Sum.elim_inl]
        by_cases hq : q = init <;> [rw [ite_pos' (congrArg Sum.inl hq), ite_pos' hq];
          rw [ite_neg' (fun h => hq (Sum.inl.inj h)), ite_neg' hq]]
    | inr p => simp [M', basisKet]
  change (mmRun step' accept' reject' (basisKet M'.init, 0, 0) (markedWord w)).2.1 = _
  rw [hinit, hrun_all]; simp

/-- Error-preserving inverse homomorphism closure for `MM-1QFA`. -/
theorem mm_closure_invHom_err {α β : Type*} [Fintype β] {L : Set (List α)} {ε : ℝ}
    (φ : β → List α) {n : ℕ} (M : OneWayQFA (Fin n) α) (hmm : M.IsMeasureMany)
    (hrec : RecognizesWithError M L ε) :
    ∃ (n' : ℕ) (M' : OneWayQFA (Fin n') β), M'.IsMeasureMany ∧
      RecognizesWithError M' { w | w.flatMap φ ∈ L } ε := by
  rcases hmm with ⟨step, accept, reject, hdisj, hd⟩
  let K : ℕ := 1 + Finset.univ.sup fun b : β => (φ b).length
  let tr : TapeSymbol β → List (TapeSymbol α)
    | Sum.inl b => (φ b).map Sum.inl
    | Sum.inr c => [Sum.inr c]
  have htr : ∀ x, (tr x).length ≤ K := fun x => by
    cases x with
    | inl b =>
        simp only [tr, List.length_map]
        have hle := Finset.le_sup (f := fun b : β => (φ b).length) (Finset.mem_univ b)
        omega
    | inr c => simp only [tr, List.length_singleton]; omega
  obtain ⟨n', M', hmm', hwt⟩ := mm_closure_deferred_tape M.init step accept reject hdisj tr htr
  have hwt_eq : ∀ w : List β, M'.acceptanceWeight w = M.acceptanceWeight (w.flatMap φ) := fun w => by
    rw [hwt]
    have hflat : (markedWord w).flatMap tr = markedWord (w.flatMap φ) := by
      simp [markedWord, tr, List.flatMap_append, List.flatMap_map, List.map_flatMap]
    rw [hflat]
    simp [OneWayQFA.acceptanceWeight, hd, measureManyWeight]
  refine ⟨n', M', hmm', hrec.1, hrec.2.1, fun w hw => ?_, fun w hw => ?_⟩ <;> rw [hwt_eq w]
  · exact hrec.2.2.1 _ hw
  · exact hrec.2.2.2 _ hw

/-- Bounded-error inverse homomorphism closure for `MM-1QFA`. -/
theorem mm_closure_invHom {α β : Type*} [Fintype β] {L : Set (List α)}
    (φ : β → List α) (h : InMM1QFA L) : InMM1QFA { w | w.flatMap φ ∈ L } := by
  rcases h with ⟨n, M, hmm, ε, h0, h1, hL, hLc⟩
  obtain ⟨n', M', hmm', h0', h1', hL', hLc'⟩ := mm_closure_invHom_err φ M hmm ⟨h0, h1, hL, hLc⟩
  exact ⟨n', M', hmm', ε, h0', h1', hL', hLc'⟩

private theorem tr_map_inl_id {α : Type*} (tr : TapeSymbol α → List (TapeSymbol α))
    (h : ∀ a : α, tr (Sum.inl a) = [Sum.inl a]) (w : List α) :
    (w.map Sum.inl).flatMap tr = w.map Sum.inl := by
  induction w with | nil => rfl | cons a w ih => simp [h a, ih]

/-- Bounded-error left word-quotient closure for `MM-1QFA`. -/
theorem mm_closure_leftQuot {α : Type*} (u : List α) {L : Set (List α)} (h : InMM1QFA L) :
    InMM1QFA (leftQuot u L) := by
  rcases h with ⟨n, M, ⟨step, accept, reject, hdisj, hd⟩, ε, h0, h1, hL, hLc⟩
  let tr : TapeSymbol α → List (TapeSymbol α)
    | Sum.inr false => Sum.inr false :: u.map Sum.inl
    | x => [x]
  have htr : ∀ x, (tr x).length ≤ u.length + 1 := fun x => by rcases x with a | (_ | _) <;> simp [tr]
  obtain ⟨n', M', hmm', hwt⟩ := mm_closure_deferred_tape M.init step accept reject hdisj tr htr
  have hwt_eq : ∀ w : List α, M'.acceptanceWeight w = M.acceptanceWeight (u ++ w) := fun w => by
    rw [hwt, show (markedWord w).flatMap tr = markedWord (u ++ w) from by
      simp [markedWord, List.flatMap_append, tr, tr_map_inl_id tr (fun _ => rfl),
        List.map_append, List.append_assoc]]
    simp [OneWayQFA.acceptanceWeight, hd, measureManyWeight]
  refine ⟨n', M', hmm', ε, h0, h1, fun w hw => ?_, fun w hw => ?_⟩ <;> rw [hwt_eq w]
  · exact hL (u ++ w) hw
  · exact hLc (u ++ w) hw

/-- Bounded-error right word-quotient closure for `MM-1QFA`. -/
theorem mm_closure_rightQuot {α : Type*} {L : Set (List α)} (u : List α) (h : InMM1QFA L) :
    InMM1QFA (rightQuot L u) := by
  rcases h with ⟨n, M, ⟨step, accept, reject, hdisj, hd⟩, ε, h0, h1, hL, hLc⟩
  let tr : TapeSymbol α → List (TapeSymbol α)
    | Sum.inr true => u.map Sum.inl ++ [Sum.inr true]
    | x => [x]
  have htr : ∀ x, (tr x).length ≤ u.length + 1 := fun x => by rcases x with a | (_ | _) <;> simp [tr]
  obtain ⟨n', M', hmm', hwt⟩ := mm_closure_deferred_tape M.init step accept reject hdisj tr htr
  have hwt_eq : ∀ w : List α, M'.acceptanceWeight w = M.acceptanceWeight (w ++ u) := fun w => by
    rw [hwt, show (markedWord w).flatMap tr = markedWord (w ++ u) from by
      simp [markedWord, List.flatMap_append, tr, tr_map_inl_id tr (fun _ => rfl),
        List.map_append, List.append_assoc]]
    simp [OneWayQFA.acceptanceWeight, hd, measureManyWeight]
  refine ⟨n', M', hmm', ε, h0, h1, fun w hw => ?_, fun w hw => ?_⟩ <;> rw [hwt_eq w]
  · exact hL (w ++ u) hw
  · exact hLc (w ++ u) hw

/-- Combined bounded-error `MM-1QFA` closure theorem (complement, inverse homomorphism, and quotients). -/
theorem mm_closure_properties {α β : Type*} [Fintype β] {L : Set (List α)} (h : InMM1QFA L) :
    InMM1QFA Lᶜ ∧
    (∀ φ : β → List α, InMM1QFA { w | w.flatMap φ ∈ L }) ∧
    (∀ u : List α, InMM1QFA (leftQuot u L) ∧ InMM1QFA (rightQuot L u)) :=
  ⟨mm_closure_complement h, fun φ => mm_closure_invHom φ h,
   fun u => ⟨mm_closure_leftQuot u h, mm_closure_rightQuot u h⟩⟩

/-- Tagged language `{a, b}^* c` over `Fin 3` (`0 = a, 1 = b, 2 = c`): words in `{0, 1}^*` followed by `2`. -/
def abStarC : Set (List (Fin 3)) :=
  { w | ∃ u : List (Fin 3), (∀ x ∈ u, x = 0 ∨ x = 1) ∧ w = u ++ [2] }

/-- `MM-1QFA` is NOT closed under homomorphisms (Brodsky–Pippenger): `abStarC ∈ InRFA ⊆ InMM1QFA`,
yet its homomorphic image under `0 ↦ false, 1 ↦ true, 2 ↦ true` is `endsWithTrue ∉ InMM1QFA`. -/
theorem mm_not_closed_hom :
    InRFA abStarC ∧ InMM1QFA abStarC ∧
    (∃ h : Fin 3 → Bool, { v | ∃ w ∈ abStarC, v = w.map h } = endsWithTrue ∧
      ¬ InMM1QFA { v | ∃ w ∈ abStarC, v = w.map h }) := by
  let p01 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let p2 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  let pEnd : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let permStep : TapeSymbol (Fin 3) → Equiv.Perm (Fin 4)
    | Sum.inr false => 1
    | Sum.inr true => pEnd
    | Sum.inl 2 => p2
    | Sum.inl _ => p01
  let step : TapeSymbol (Fin 3) → Matrix.unitaryGroup (Fin 4) ℂ := fun x => permUnitary (permStep x)
  let M : OneWayQFA (Fin 4) (Fin 3) := ⟨0, .measureMany step {3} {2} (by decide)⟩
  classical
  have hwt : ∀ w : List (Fin 3), M.acceptanceWeight w = if w ∈ abStarC then 1 else 0 := by
    have hstep0 : ∀ (q : Fin 4), (q = 0 ∨ q = 1) →
        mmStep step {3} {2} (basisKet q, 0, 0) (Sum.inr false) = (basisKet q, 0, 0) := by
      intro q hq
      have hmv : (step (Sum.inr false)).val *ᵥ basisKet q = basisKet q := by simp [step, permStep]
      rcases hq with rfl | rfl <;>
        exact Prod.ext (funext fun r => by fin_cases r <;> simp [mmStep, hmv, projVec, basisKet])
          (Prod.ext (by simp [mmStep, hmv, subsetWeight, basisKet])
            (by simp [mmStep, hmv, subsetWeight, basisKet]))
    have hrun_q1 : ∀ (v : List (Fin 3)),
        (mmRun step {3} {2} (basisKet 1, 0, 0) (v.map Sum.inl ++ [Sum.inr true])).2.1 =
          if v = [] then 1 else 0 := fun v => by
      cases v with
      | nil =>
          simp only [List.map_nil, List.nil_append, mmRun, mmStep, ite_true]
          have hmv : (step (Sum.inr true)).val *ᵥ basisKet (1 : Fin 4) = basisKet 3 := by
            rw [show step (Sum.inr true) = permUnitary pEnd from rfl, permUnitary_mulVec_basis]
            rfl
          rw [hmv]; simp [subsetWeight, basisKet]
      | cons a v =>
          simp only [List.map_cons, List.cons_append, mmRun, mmStep, List.cons_ne_nil, ite_false]
          have hmv : (step (Sum.inl a)).val *ᵥ basisKet (1 : Fin 4) = basisKet 2 := by
            fin_cases a <;> dsimp <;>
              rw [show step (Sum.inl _) = permUnitary _ from rfl, permUnitary_mulVec_basis] <;>
              rfl
          have hproj0 : projVec ({(3 : Fin 4)} ∪ {2})ᶜ (basisKet 2) = 0 := by
            ext r; fin_cases r <;> simp [projVec, basisKet]
          rw [hmv, hproj0, show subsetWeight ({3} : Finset (Fin 4)) (basisKet 2) = 0 from by
            simp [subsetWeight, basisKet], mmRun_zero]; simp
    have hrun_q0 : ∀ (u : List (Fin 3)),
        (mmRun step {3} {2} (basisKet 0, 0, 0) (u.map Sum.inl ++ [Sum.inr true])).2.1 =
          if u ∈ abStarC then 1 else 0 := fun u => by
      induction u with
      | nil =>
          have hn0 : ([] : List (Fin 3)) ∉ abStarC := by
            rintro ⟨w, _, h⟩; exact absurd (congrArg List.length h) (by simp)
          rw [ite_neg' hn0]; simp only [List.map_nil, List.nil_append, mmRun, mmStep]
          have hmv : (step (Sum.inr true)).val *ᵥ basisKet (0 : Fin 4) = basisKet 2 := by
            rw [show step (Sum.inr true) = permUnitary pEnd from rfl, permUnitary_mulVec_basis]
            rfl
          rw [hmv]; simp [subsetWeight, basisKet]
      | cons a u ih =>
          have hstep_01 : ∀ c : Fin 3, (c = 0 ∨ c = 1) →
              mmStep step {3} {2} (basisKet 0, 0, 0) (Sum.inl c) = (basisKet 0, 0, 0) ∧
              ((c :: u) ∈ abStarC ↔ u ∈ abStarC) := fun c hc => by
            have hmv : (step (Sum.inl c)).val *ᵥ basisKet (0 : Fin 4) = basisKet 0 := by
              rcases hc with rfl | rfl <;>
                rw [show step (Sum.inl _) = permUnitary p01 from rfl, permUnitary_mulVec_basis] <;>
                rfl
            refine ⟨Prod.ext (funext fun r => by fin_cases r <;> simp [mmStep, hmv, projVec, basisKet])
              (Prod.ext (by simp [mmStep, hmv, subsetWeight, basisKet])
                (by simp [mmStep, hmv, subsetWeight, basisKet])), ?_⟩
            constructor
            · rintro ⟨w, hw, heq⟩; cases w with
              | nil =>
                  simp only [List.nil_append, List.cons.injEq] at heq
                  rcases hc with rfl | rfl <;> simp at heq
              | cons _ ws =>
                  simp only [List.cons_append, List.cons.injEq] at heq
                  exact ⟨ws, fun x hx => hw x (List.mem_cons_of_mem _ hx), heq.2⟩
            · rintro ⟨w, hw, rfl⟩
              exact ⟨c :: w, fun x hx =>
                (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (hw x), rfl⟩
          fin_cases a <;> dsimp
          · obtain ⟨hs, hm⟩ := hstep_01 0 (Or.inl rfl)
            simp only [List.map_cons, List.cons_append, mmRun, hs, ih, hm]
          · obtain ⟨hs, hm⟩ := hstep_01 1 (Or.inr rfl)
            simp only [List.map_cons, List.cons_append, mmRun, hs, ih, hm]
          · have hmv : (step (Sum.inl (2 : Fin 3))).val *ᵥ basisKet 0 = basisKet 1 := by
              rw [show step (Sum.inl (2 : Fin 3)) = permUnitary p2 from rfl, permUnitary_mulVec_basis]
              rfl
            have hstep : mmStep step {3} {2} (basisKet 0, 0, 0) (Sum.inl 2) = (basisKet 1, 0, 0) :=
              Prod.ext (funext fun r => by fin_cases r <;> simp [mmStep, hmv, projVec, basisKet])
                (Prod.ext (by simp [mmStep, hmv, subsetWeight, basisKet])
                  (by simp [mmStep, hmv, subsetWeight, basisKet]))
            have hmem : ((2 : Fin 3) :: u) ∈ abStarC ↔ u = [] := by
              constructor
              · rintro ⟨w, hw, heq⟩; cases w with
                | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact heq.2
                | cons _ _ =>
                    simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, _⟩
                    rcases hw 2 List.mem_cons_self with h | h <;> cases h
              · rintro rfl; exact ⟨[], fun _ hx => absurd hx (by simp), rfl⟩
            simp only [List.map_cons, List.cons_append, mmRun, hstep, hrun_q1, hmem]
    intro w
    change (mmRun step {3} {2} (basisKet 0, 0, 0) (Sum.inr false :: (w.map Sum.inl ++ [Sum.inr true]))).2.1 = _
    rw [mmRun, hstep0 0 (Or.inl rfl), hrun_q0]
  have hrfa : InRFA abStarC :=
    ⟨4, M, ⟨permStep, {3}, {2}, by decide, rfl⟩, fun w hw => by simp [hwt w, hw], fun w hw => by simp [hwt w, hw]⟩
  have hmm : InMM1QFA abStarC := by
    obtain ⟨n, M', ε, _, hmm', hrec⟩ := rfa_implies_mm1qfa_gtSevenNinths hrfa
    exact ⟨n, M', hmm', ε, hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
  let h : Fin 3 → Bool := fun x => if x = 0 then false else true
  have himg : { v | ∃ w ∈ abStarC, v = w.map h } = endsWithTrue := by
    ext v; constructor
    · rintro ⟨w, ⟨u, _, rfl⟩, rfl⟩; exact ⟨u.map h, by simp [h]⟩
    · rintro ⟨u, rfl⟩
      refine ⟨u.map (fun b => if b then (1 : Fin 3) else 0) ++ [2],
        ⟨u.map (fun b => if b then (1 : Fin 3) else 0), fun x hx => ?_, rfl⟩, ?_⟩
      · rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
      · have hid : (h ∘ fun b : Bool => if b then (1 : Fin 3) else 0) = id :=
          funext fun b => by cases b <;> decide
        rw [List.map_append, List.map_map, hid, List.map_id]; simp [h]
  refine ⟨hrfa, hmm, h, himg, ?_⟩
  rw [himg]; exact endsWithTrue_not_in_mm1qfa

/-- Brodsky–Pippenger partial-order condition on a `DFA`: forbids distinct distinguishable states
`q₁ ≠ q₂` with `q₁ →ₓ q₂`, `q₂ →ₓ q₂`, `q₂ →ᵧ q₁` for nonempty `x, y`. -/
def SatisfiesPartialOrderCond {α Q : Type*} (D : DFA α Q) : Prop :=
  ¬ ∃ (q₁ q₂ : Q) (x y z : List α),
    0 < x.length ∧ 0 < y.length ∧ q₁ ≠ q₂ ∧
    D.evalFrom q₁ x = q₂ ∧ D.evalFrom q₂ x = q₂ ∧ D.evalFrom q₂ y = q₁ ∧
    ((D.evalFrom q₁ z ∈ D.accept) ↔ (D.evalFrom q₂ z ∉ D.accept))

/-- **Partial-Order Necessity (`po_cond_necessary`):** Every reachable `DFA` accepting a language
`L ∈ MM-1QFA` satisfies `SatisfiesPartialOrderCond`. -/
theorem po_cond_necessary {α Q : Type*} [Fintype Q] [DecidableEq Q]
    {L : Set (List α)} (hMM : InMM1QFA L) (D : DFA α Q) (hreach : IsReachableDFA D)
    (hacc : (D.accepts : Set (List α)) = L) : SatisfiesPartialOrderCond D := by
  rintro ⟨q₁, q₂, x, y, z, -, -, -, hx1, hx2, hy2, hz⟩
  obtain ⟨s, hs⟩ := hreach q₁
  have hacc_iff : ∀ w : List α, D.eval w ∈ D.accept ↔ w ∈ L := fun w => by
    rw [← @DFA.mem_accepts α Q D w, hacc]; rfl
  let L' : Set (List α) := rightQuot (leftQuot s L) z
  have hL' : InMM1QFA L' := mm_closure_rightQuot z (mm_closure_leftQuot s hMM)
  let φ : Bool → List α := fun b => if b then x else x ++ y
  have heval : ∀ w : List Bool,
      D.evalFrom q₁ (w.flatMap φ) = if w.getLast? = some true then q₂ else q₁ := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w b ih =>
        rw [List.flatMap_append, dfa_evalFrom_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ih, List.getLast?_concat]
        cases b
        · simp only [φ, Bool.false_eq_true, ite_false, Option.some.injEq]
          by_cases hw : w.getLast? = some true <;> simp [hw, dfa_evalFrom_append, hx1, hx2, hy2]
        · simp only [φ, ite_true]
          by_cases hw : w.getLast? = some true <;> simp [hw, hx1, hx2]
  have hL'_mem : ∀ w : List Bool, w.flatMap φ ∈ L' ↔
      (if w.getLast? = some true then D.evalFrom q₂ z ∈ D.accept else D.evalFrom q₁ z ∈ D.accept) := by
    intro w
    change s ++ (w.flatMap φ ++ z) ∈ L ↔ _
    rw [← hacc_iff, DFA.eval, dfa_evalFrom_append, dfa_evalFrom_append, hs, heval w]
    split_ifs <;> rfl
  have hend_iff : ∀ (Lt : Set (List α)) (hLt : InMM1QFA Lt),
      (∀ w : List Bool, w.flatMap φ ∈ Lt ↔ w.getLast? = some true) → False := by
    intro Lt hLt hiff
    have heq : { w : List Bool | w.flatMap φ ∈ Lt } = endsWithTrue := by
      ext w; change w.flatMap φ ∈ Lt ↔ _
      rw [hiff w]
      constructor
      · intro hw
        cases w using List.reverseRecOn with
        | nil => simp at hw
        | append_singleton u b =>
            rw [List.getLast?_concat, Option.some.injEq] at hw
            subst hw; exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩; simp
    have hbad := mm_closure_invHom φ hLt
    rw [heq] at hbad
    exact endsWithTrue_not_in_mm1qfa hbad
  by_cases hq2 : D.evalFrom q₂ z ∈ D.accept
  · have hq1 : D.evalFrom q₁ z ∉ D.accept := fun h1 => (hz.mp h1) hq2
    exact hend_iff L' hL' fun w => by
      rw [hL'_mem w]; by_cases hw : w.getLast? = some true <;> simp [hw, hq1, hq2]
  · have hq1 : D.evalFrom q₁ z ∈ D.accept := hz.mpr hq2
    exact hend_iff L'ᶜ (mm_closure_complement hL') fun w => by
      change w.flatMap φ ∉ L' ↔ _
      rw [hL'_mem w]; by_cases hw : w.getLast? = some true <;> simp [hw, hq1, hq2]

/-- Every self-map `f : Q → Q` on a finite type has a positive idempotent iterate `f^[k] ∘ f^[k] = f^[k]`. -/
private theorem finite_idempotent_iterate {Q : Type*} [Finite Q] (f : Q → Q) :
    ∃ k : ℕ, 0 < k ∧ ∀ q : Q, f^[k] (f^[k] q) = f^[k] q := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => f^[m])
  let a0 := min a b
  let b0 := max a b
  have hlt : a0 < b0 := by rcases lt_or_gt_of_ne hab with h | h <;> simp [a0, b0, h]
  have heq0 : f^[a0] = f^[b0] := by
    rcases lt_or_gt_of_ne hab with h | h
    · simp only [a0, b0, min_eq_left h.le, max_eq_right h.le]; exact heq
    · simp only [a0, b0, min_eq_right h.le, max_eq_left h.le]; exact heq.symm
  let d : ℕ := b0 - a0
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hshift : ∀ t : ℕ, f^[a0 + t + d] = f^[a0 + t] := fun t => by
    have hsum : a0 + t + d = t + b0 := by dsimp only [d]; omega
    ext q
    rw [hsum, Function.iterate_add_apply, Function.iterate_add_apply, ← heq0,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm t a0]
  have hge_shift : ∀ m ≥ a0, f^[m + d] = f^[m] := fun m hm => by
    rw [show m = a0 + (m - a0) by omega]; exact hshift (m - a0)
  let k : ℕ := (a0 + 1) * d
  have hk_pos : 0 < k := by positivity
  have hk_ge : a0 ≤ k := by dsimp only [k]; nlinarith [hd]
  have hstep_j : ∀ j : ℕ, f^[k + j * d] = f^[k] := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [show k + (j + 1) * d = (k + j * d) + d by ring, hge_shift _ (by omega), ih]
  refine ⟨k, hk_pos, fun q => ?_⟩
  rw [← Function.iterate_add_apply]
  exact congrFun (hstep_j (a0 + 1)) q

/-- **Minimal-DFA Partial-Order Preservation (`po_min`):** If any finite `DFA` accepting `L`
satisfies `SatisfiesPartialOrderCond`, then any equivalent reduced reachable `DFA` also satisfies it. -/
theorem po_min {α Q Q' : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    (M : DFA α Q) (M' : DFA α Q') (hreach' : IsReachableDFA M')
    (heq : (M.accepts : Set (List α)) = (M'.accepts : Set (List α)))
    (hpo : SatisfiesPartialOrderCond M) : SatisfiesPartialOrderCond M' := by
  rintro ⟨q₁', q₂', x, y, z', hx, hy, hne', hx1, hx2, hy2, hz'⟩
  have heval_pow : ∀ (D : DFA α Q') (q : Q') (u : List α) (m : ℕ), D.evalFrom q u = q →
      D.evalFrom q (wordPow u m) = q := fun D q u m hq => by
    induction m with | zero => rfl | succ m ih =>
      rw [wordPow, List.replicate_succ, List.flatten_cons, dfa_evalFrom_append, hq]; exact ih
  obtain ⟨k, hk, hidem⟩ := finite_idempotent_iterate (fun q : Q => M.evalFrom q x)
  have hM_pow : ∀ (q : Q) (m : ℕ), M.evalFrom q (wordPow x m) = (fun r => M.evalFrom r x)^[m] q :=
    fun q m => by
      induction m generalizing q with | zero => rfl | succ m ih =>
        rw [wordPow, List.replicate_succ, List.flatten_cons, dfa_evalFrom_append]
        exact (ih (M.evalFrom q x)).trans (Function.iterate_succ_apply _ _ q).symm
  let X : List α := wordPow x k
  have hk1 : k = (k - 1) + 1 := (Nat.succ_pred_eq_of_pos hk).symm
  have hX_split : X = x ++ wordPow x (k - 1) := by
    dsimp only [X]
    rw [show wordPow x k = wordPow x ((k - 1) + 1) from congrArg (wordPow x) hk1,
      wordPow, List.replicate_succ, List.flatten_cons]
    rfl
  have hX_pos : 0 < X.length := by rw [hX_split, List.length_append]; omega
  have hX_idem : ∀ q : Q, M.evalFrom (M.evalFrom q X) X = M.evalFrom q X := fun q => by
    rw [hM_pow, hM_pow]; exact hidem q
  have hX'_1 : M'.evalFrom q₁' X = q₂' := by
    rw [hX_split, dfa_evalFrom_append, hx1]; exact heval_pow M' q₂' x (k - 1) hx2
  have hX'_2 : M'.evalFrom q₂' X = q₂' := heval_pow M' q₂' x k hx2
  obtain ⟨s₀, hs₀⟩ := hreach' q₁'
  let u₀ : Q := M.evalFrom M.start s₀
  let seq : ℕ → Q := fun t => M.evalFrom u₀ (wordPow (X ++ y) t)
  obtain ⟨t₁, t₂, htne, hteq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  let t_a := min t₁ t₂; let t_b := max t₁ t₂
  have ht_lt : t_a < t_b := by rcases lt_or_gt_of_ne htne with h | h <;> simp [t_a, t_b, h]
  have ht_eq : seq t_a = seq t_b := by
    rcases lt_or_gt_of_ne htne with h | h <;> simp [t_a, t_b, h.le, hteq]
  let s_a : List α := s₀ ++ wordPow (X ++ y) t_a
  let a : Q := seq t_a; let b : Q := M.evalFrom a X
  let Y : List α := y ++ wordPow (X ++ y) (t_b - t_a - 1)
  have hY_pos : 0 < Y.length := by simp [Y]; omega
  have hMb_Y : M.evalFrom b Y = a := by
    have hpow_add : ∀ (u : List α) (m n : ℕ), wordPow u (m + n) = wordPow u m ++ wordPow u n :=
      fun u m n => by simp only [wordPow, List.replicate_add, List.flatten_append]
    have hsplit : wordPow (X ++ y) t_b = wordPow (X ++ y) t_a ++ (X ++ Y) := by
      rw [show t_b = t_a + (1 + (t_b - t_a - 1)) by omega, hpow_add]
      congr 1; rw [hpow_add, show wordPow (X ++ y) 1 = X ++ y by simp [wordPow], List.append_assoc]
    dsimp only [b, a, seq]
    rw [← dfa_evalFrom_append, ← dfa_evalFrom_append, ← hsplit]; exact ht_eq.symm
  have hM'_sa : M'.evalFrom M'.start s_a = q₁' := by
    dsimp only [s_a]; rw [dfa_evalFrom_append, hs₀]
    exact heval_pow M' q₁' (X ++ y) t_a (by rw [dfa_evalFrom_append, hX'_1, hy2])
  have hM'_sb : M'.evalFrom M'.start (s_a ++ X) = q₂' := by rw [dfa_evalFrom_append, hM'_sa, hX'_1]
  have hacc_bridge : ∀ (w : List α), (M.evalFrom M.start w ∈ M.accept) ↔
      (M'.evalFrom M'.start w ∈ M'.accept) := fun w => by
    simpa [DFA.mem_accepts, DFA.eval] using (show (w ∈ (M.accepts : Set (List α))) ↔
      (w ∈ (M'.accepts : Set (List α))) from by rw [heq])
  have hz_ab : (M.evalFrom a z' ∈ M.accept) ↔ (M.evalFrom b z' ∉ M.accept) := by
    rw [show a = M.evalFrom M.start s_a from by dsimp only [a, seq, u₀, s_a]; rw [dfa_evalFrom_append],
      ← dfa_evalFrom_append, hacc_bridge, dfa_evalFrom_append, hM'_sa,
      show b = M.evalFrom M.start (s_a ++ X) from by
        dsimp only [b, a, seq, u₀, s_a]; rw [dfa_evalFrom_append, dfa_evalFrom_append],
      ← dfa_evalFrom_append, hacc_bridge, dfa_evalFrom_append, hM'_sb]; exact hz'
  have hne_ab : a ≠ b := fun h => by
    rw [h] at hz_ab; exact (hz_ab.mp (by by_contra hn; exact hn (hz_ab.mpr hn)))
      (by by_contra hn; exact hn (hz_ab.mpr hn))
  exact hpo ⟨a, b, X, Y, z', hX_pos, hY_pos, hne_ab, rfl, hX_idem a, hMb_Y, hz_ab⟩

/-- Product DFA recognizing `(D₁.accepts : Set (List α)) ∩ D₂.accepts`. -/
def prodDFA {α Q₁ Q₂ : Type*} (D₁ : DFA α Q₁) (D₂ : DFA α Q₂) : DFA α (Q₁ × Q₂) where
  step q a := (D₁.step q.1 a, D₂.step q.2 a)
  start := (D₁.start, D₂.start)
  accept := { q | q.1 ∈ D₁.accept ∧ q.2 ∈ D₂.accept }

/-- Evaluation of `prodDFA D₁ D₂` splits componentwise. -/
private theorem prodDFA_evalFrom {α Q₁ Q₂ : Type*} (D₁ : DFA α Q₁) (D₂ : DFA α Q₂)
    (q₁ : Q₁) (q₂ : Q₂) (u : List α) :
    (prodDFA D₁ D₂).evalFrom (q₁, q₂) u = (D₁.evalFrom q₁ u, D₂.evalFrom q₂ u) := by
  induction u generalizing q₁ q₂ with
  | nil => rfl
  | cons a u ih => simp only [DFA.evalFrom_cons, ih]; rfl

/-- `prodDFA` accepts `@Set.inter (List α) D₁.accepts D₂.accepts`. -/
theorem prodDFA_accepts {α Q₁ Q₂ : Type*} (D₁ : DFA α Q₁) (D₂ : DFA α Q₂) :
    ((prodDFA D₁ D₂).accepts : Set (List α)) =
      @Set.inter (List α) D₁.accepts D₂.accepts := by
  ext w
  change (prodDFA D₁ D₂).eval w ∈ (prodDFA D₁ D₂).accept ↔
    (D₁.eval w ∈ D₁.accept ∧ D₂.eval w ∈ D₂.accept)
  rw [DFA.eval, DFA.eval, DFA.eval, prodDFA_evalFrom]
  rfl

/-- **Partial-Order Preservation Under Intersection (`inter_po`):** If regular languages `L₁` and `L₂`
admit DFAs satisfying `SatisfiesPartialOrderCond`, then the minimal DFA for `L₁ ∩ L₂` satisfies it. -/
theorem inter_po {α : Type} {L₁ L₂ : Set (List α)}
    (h₁ : Language.IsRegular (L₁ : Language α)) (h₂ : Language.IsRegular (L₂ : Language α))
    (hpo₁ : ∀ (Q₁ : Type) [Fintype Q₁] [DecidableEq Q₁] (D₁ : DFA α Q₁),
      (D₁.accepts : Set (List α)) = L₁ → IsReachableDFA D₁ → IsReducedDFA D₁ → SatisfiesPartialOrderCond D₁)
    (hpo₂ : ∀ (Q₂ : Type) [Fintype Q₂] [DecidableEq Q₂] (D₂ : DFA α Q₂),
      (D₂.accepts : Set (List α)) = L₂ → IsReachableDFA D₂ → IsReducedDFA D₂ → SatisfiesPartialOrderCond D₂) :
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (D : DFA α Q),
      (D.accepts : Set (List α)) = L₁ ∩ L₂ → IsReachableDFA D → SatisfiesPartialOrderCond D := by
  obtain ⟨Q₁, _, D₁, hacc₁, hr₁, hred₁⟩ := exists_minimal_dfa h₁
  obtain ⟨Q₂, _, D₂, hacc₂, hr₂, hred₂⟩ := exists_minimal_dfa h₂
  let _ : DecidableEq Q₁ := Classical.decEq Q₁
  let _ : DecidableEq Q₂ := Classical.decEq Q₂
  have h1 := hpo₁ Q₁ D₁ hacc₁ hr₁ hred₁
  have h2 := hpo₂ Q₂ D₂ hacc₂ hr₂ hred₂
  have hprod_po : SatisfiesPartialOrderCond (prodDFA D₁ D₂) := by
    rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, x, y, z, hx, hy, hne, hx1, hx2, hy2, hz⟩
    rw [prodDFA_evalFrom] at hx1 hx2 hy2
    by_cases ha : a₁ = a₂
    · have hb : b₁ ≠ b₂ := fun h => hne (Prod.ext ha h)
      obtain ⟨zb, hzb⟩ := hred₂ b₁ b₂ hb
      exact h2 ⟨b₁, b₂, x, y, zb, hx, hy, hb,
        (Prod.ext_iff.mp hx1).2, (Prod.ext_iff.mp hx2).2, (Prod.ext_iff.mp hy2).2, hzb⟩
    · obtain ⟨za, hza⟩ := hred₁ a₁ a₂ ha
      exact h1 ⟨a₁, a₂, x, y, za, hx, hy, ha,
        (Prod.ext_iff.mp hx1).1, (Prod.ext_iff.mp hx2).1, (Prod.ext_iff.mp hy2).1, hza⟩
  intro Q _ _ D hD hrD
  exact po_min (prodDFA D₁ D₂) D hrD (by rw [prodDFA_accepts, hacc₁, hacc₂, hD]; rfl) hprod_po

/-- **Conditional Intersection Criterion (`po_int`, Brodsky–Pippenger Theorem 12):**
If every regular language whose minimal DFA satisfies `SatisfiesPartialOrderCond` belongs to
`MM-1QFA`, then `MM-1QFA` is closed under binary intersection. -/
theorem po_int {α : Type}
    (h_suff : ∀ (L : Set (List α)),
      (∀ (Q : Type) [Fintype Q] [DecidableEq Q] (D : DFA α Q),
        (D.accepts : Set (List α)) = L → IsReachableDFA D → IsReducedDFA D → SatisfiesPartialOrderCond D) →
      Language.IsRegular (L : Language α) → InMM1QFA L) :
    ∀ {L₁ L₂ : Set (List α)}, InMM1QFA L₁ → InMM1QFA L₂ → InMM1QFA (L₁ ∩ L₂) := by
  intro L₁ L₂ h1 h2
  have hr1 : Language.IsRegular (L₁ : Language α) := (mixed1qfa_iff_regular L₁).mp (mm_recognizes_implies_mixed h1)
  have hr2 : Language.IsRegular (L₂ : Language α) := (mixed1qfa_iff_regular L₂).mp (mm_recognizes_implies_mixed h2)
  have hr_int : Language.IsRegular ((L₁ ∩ L₂ : Set (List α)) : Language α) := by
    obtain ⟨Q₁, _, D₁, hacc₁, _, _⟩ := exists_minimal_dfa hr1
    obtain ⟨Q₂, _, D₂, hacc₂, _, _⟩ := exists_minimal_dfa hr2
    exact ⟨Q₁ × Q₂, inferInstance, prodDFA D₁ D₂, by rw [prodDFA_accepts, hacc₁, hacc₂]; rfl⟩
  refine h_suff (L₁ ∩ L₂) (fun Q _ _ D hD hrD _ => ?_) hr_int
  exact inter_po hr1 hr2
    (fun Q₁ _ _ D₁ hD₁ hrr₁ _ => po_cond_necessary h1 D₁ hrr₁ hD₁)
    (fun Q₂ _ _ D₂ hD₂ hrr₂ _ => po_cond_necessary h2 D₂ hrr₂ hD₂)
    Q D hD hrD

end PNP.MM1QFAClosureAndForbidden
