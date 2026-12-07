/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PNP.DeterministicQueryLiftingCore
import PNP.GoosPitassiCBSLiftingEngine
import PNP.TreeCPVsDAGCP

/-!
# Randomized & Distributional Query / Communication Core and Yao's Minimax Principle

This module establishes the finite randomized and distributional foundations for query decision
trees and two-party communication protocols used in the Göös–Pitassi–Watson bounded-error lifting
theorem (*FOCS 2017*, pp. 132–143, `doi:10.1109/focs.2017.21`; *SIAM J. Comput.*
49(4):FOCS17-441–FOCS17-461, 2020, `doi:10.1137/17m115339x`):

1. **Finite Distributions (`FinDist`, `InputDist`) & Abstract Finite Yao Minimax (`finite_yao_minimax`):**
   - Defines finite weighted distributions `FinDist α` (over arbitrary strategy types `α`) with
     pure, mixture, and product combinators, together with finite input distributions
     `InputDist ι` over any `[Fintype ι]`.
   - Proves the abstract finite two-player zero-sum minimax theorem `finite_yao_minimax` via
     finite-dimensional geometric Hahn–Banach separation (`geometric_hahn_banach_compact_closed`):
     for any bounded `{0, 1}`-valued (or finitely ranged) cost matrix, a mixed algorithm achieves
     worst-case error `≤ ε` if and only if every input distribution `μ` has a deterministic
     algorithm with distributional error `≤ ε`.
2. **Randomized & Distributional Query Decision Trees (`RandDT`, `HasRandDTDepth`, `HasDistDTDepth`):**
   - Defines randomized decision trees `RandDT n α` (finite distributions over `QueryDT n α`) with
     exact `branch` and `queryList` combinators, worst-case error `HasRandDTDepth` /
     `HasRandRelDTDepth`, and distributional error `HasDistDTDepth` / `HasDistRelDTDepth`.
   - Proves **Yao's Query Minimax Principle** (`minimax_randDT_iff_distDT`,
     `minimax_randRelDT_iff_distRelDT`).
   - Proves **Majority-Vote Error Amplification** (`randDT_majority_amplify`,
     `randDT_amplify_to_third`, `randDT_amplify_any_delta`): repeating a depth-`d` Boolean
     randomized decision tree with error `ε < 1/2` independently `2k + 1` times and outputting
     the majority reduces error to `(4 ε (1 - ε))^k` in depth `(2k + 1) · d`, reducing error
     `5/12` to `1/3` in depth `81 · d` and error `ε` to arbitrary `δ > 0` in depth
     `O(d · log(1/δ) / (1 - 2ε)²)`.
3. **Randomized & Distributional Communication Protocols (`RandCommProtocol`, Lifting Upper Bound,
   Lifted Input Distribution, & Monochromatic-Rectangle Error Identity):**
   - Defines `RandCommProtocol X Y α` (with bridge `RandProtocol.toRandCommProtocol` from
     `PNP.GoosPitassiCBSLiftingEngine.RandProtocol`), worst-case `HasRandCCCost` /
     `HasRandRelCCCost`, and distributional `HasDistCCCost` / `HasDistRelCCCost`.
   - Proves **Yao's Communication Minimax Principle** (`minimax_randCC_iff_distCC`,
     `minimax_randRelCC_iff_distRelCC`), the **Randomized Lifting Upper Bound**
     `R_ε^{cc}(f ∘ Ind_m^n) ≤ R_ε^{dt}(f) · (⌈log₂ m⌉ + 1) ≤ R_ε^{dt}(f) · (⌊log₂ m⌋ + 2)`,
     the **Monochromatic-Rectangle Partition Error Identity**
     `detComm_dist_rectPartition_err`, and the **Uniform-Preimage Lifted Distribution**
     `liftedInputDist μ m` with exact disintegration over uniform fibers `Ind_m^{-1}(z)`.
4. **Generalized Pure-Integer `r`-th Central Moment & Overlap Generating Engine:**
   - Generalizes `PNP.TreeCPVsDAGCP.{oneStep_exp_overlap, sum_pow_coll_le}` to arbitrary subset
     density factor `C_U` and collision base `Q` (`oneStep_exp_overlap_gen`,
     `sum_pow_coll_le_gen`), pairs it with the discrete even-power Jensen inequality
     (`int_sum_pow_even_le`), and proves the two-sided uniform-deviation moment theorem
     `gpw_moment_uniform_deviation_bound`: for every `M`-dense Alice set `A` on `J`, large Bob
     set `B ⊆ yFiber I α ρ` (`|Y_I| ≤ |B| · 2^S`), and tagged subset `U` (`|A| ≤ C_U · |U|`),
     `E · |∑_{y ∈ B} ∑_{u ∈ U} W(u, y)| ≤ |U| · |B|` whenever
     `2 * r * (2 * C_U) * (r * N) * (32 * E^2) ≤ M^4`.

## References

- Andrew Chi-Chih Yao (1977), *Probabilistic computations: Toward a unified measure of
  complexity*, 18th IEEE FOCS (1977), pp. 222–227, `doi:10.1109/SFCS.1977.24`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2017 / 2020), *Query-to-communication lifting
  for BPP*, 58th IEEE FOCS (2017), pp. 132–143, `doi:10.1109/focs.2017.21`; *SIAM J. Comput.*
  49(4):FOCS17-441–FOCS17-461 (2020), `doi:10.1137/17m115339x`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomizedQueryAndCommCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore (XDom YDom allXDom allYDom allXDom_nodup allYDom_nodup
  allXDom_length allYDom_length mem_allXDom mem_allYDom)
open PNP.GGKSResolutionLifting (indexGadget indAssign)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtComputeFn dtSolvesRel
  DetCommProtocol liftQueryDT liftQueryDT_eval liftQueryDT_ccCost_le_clog liftQueryDT_ccCost_le
  liftedFn liftedRel MonoRect)
open PNP.GoosPitassiCBSLiftingEngine (RandProtocol)

/-! ## Section 1: Finite Distributions & Abstract Finite Yao Minimax Principle -/

/-- A finite real-weighted probability distribution over a type `α`, represented explicitly as a
list of `(weight, element)` pairs with nonnegative weights summing to `1`. -/
structure FinDist (α : Type) where
  -- Weighted support entries `(weight, element)`.
  entries : List (ℝ × α)
  -- Every entry carries nonnegative probability mass.
  nonneg : ∀ e ∈ entries, 0 ≤ e.1
  -- Total probability mass equals `1`.
  sum_one : (entries.map Prod.fst).sum = 1

namespace FinDist

/-- Expected value of a real-valued observable `g : α → ℝ` under a finite distribution `D`. -/
def expect {α : Type} (D : FinDist α) (g : α → ℝ) : ℝ :=
  (D.entries.map fun e => e.1 * g e.2).sum

/-- Probability that an event `P : α → Bool` holds under a finite distribution `D`. -/
def prob {α : Type} (D : FinDist α) (P : α → Bool) : ℝ :=
  D.expect fun a => if P a then 1 else 0

/-- Dirac point mass concentrated on a single element `a : α`. -/
def pure {α : Type} (a : α) : FinDist α where
  entries := [(1, a)]
  nonneg := by
    intro e he
    simp only [List.mem_singleton] at he
    rw [he]
    norm_num
  sum_one := by simp

/-- Pushforward of a finite distribution `D` along a map `h : α → β`. -/
def map {α β : Type} (h : α → β) (D : FinDist α) : FinDist β where
  entries := D.entries.map fun e => (e.1, h e.2)
  nonneg := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact D.nonneg e₀ he₀
  sum_one := by
    rw [List.map_map]
    exact D.sum_one

/-- Product distribution of two independent finite distributions `D₁` and `D₂`. -/
def prod {α β : Type} (D₁ : FinDist α) (D₂ : FinDist β) : FinDist (α × β) where
  entries := D₁.entries.flatMap fun e₁ => D₂.entries.map fun e₂ => (e₁.1 * e₂.1, (e₁.2, e₂.2))
  nonneg := by
    intro e he
    obtain ⟨e₁, he₁, hmap⟩ := List.mem_flatMap.mp he
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hmap
    exact mul_nonneg (D₁.nonneg e₁ he₁) (D₂.nonneg e₂ he₂)
  sum_one := by
    have haux : ∀ (L₁ : List (ℝ × α)),
        ((L₁.flatMap fun e₁ => D₂.entries.map fun e₂ => (e₁.1 * e₂.1, (e₁.2, e₂.2))).map
          Prod.fst).sum = (L₁.map Prod.fst).sum * (D₂.entries.map Prod.fst).sum := by
      intro L₁
      induction L₁ with
      | nil => simp
      | cons e₁ rest ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
            add_mul]
          congr 1
          rw [List.map_map]
          have hmul : ∀ (L₂ : List (ℝ × β)),
              (L₂.map fun e₂ => e₁.1 * e₂.1).sum = e₁.1 * (L₂.map Prod.fst).sum := by
            intro L₂
            induction L₂ with
            | nil => simp
            | cons e₂ r₂ ih₂ =>
                simp only [List.map_cons, List.sum_cons, ih₂, mul_add]
          exact hmul D₂.entries
    rw [haux, D₁.sum_one, D₂.sum_one, mul_one]

/-- Finite convex mixture of finite distributions `ws : List (ℝ × FinDist α)`. -/
def mix {α : Type} (ws : List (ℝ × FinDist α)) (hnn : ∀ e ∈ ws, 0 ≤ e.1)
    (hsum : (ws.map Prod.fst).sum = 1) : FinDist α where
  entries := ws.flatMap fun e => e.2.entries.map fun e' => (e.1 * e'.1, e'.2)
  nonneg := by
    intro e he
    obtain ⟨w, hw, hmap⟩ := List.mem_flatMap.mp he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hmap
    exact mul_nonneg (hnn w hw) (w.2.nonneg e' he')
  sum_one := by
    have haux : ∀ (L : List (ℝ × FinDist α)),
        ((L.flatMap fun e => e.2.entries.map fun e' => (e.1 * e'.1, e'.2)).map Prod.fst).sum =
          (L.map Prod.fst).sum := by
      intro L
      induction L with
      | nil => simp
      | cons w rest ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
          congr 1
          rw [List.map_map]
          have hmul : ∀ (L₂ : List (ℝ × α)),
              (L₂.map (Prod.fst ∘ fun e' => (w.1 * e'.1, e'.2))).sum =
                w.1 * (L₂.map Prod.fst).sum := by
            intro L₂
            induction L₂ with
            | nil => simp
            | cons e₂ r₂ ih₂ =>
                simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih₂, mul_add]
          rw [hmul, w.2.sum_one, mul_one]
    rw [haux, hsum]

/-- Expected value under `FinDist.pure a` equals `g a`. -/
@[simp] theorem expect_pure {α : Type} (a : α) (g : α → ℝ) :
    (pure a).expect g = g a := by
  simp [pure, expect]

/-- Expected value under `FinDist.map h D` equals `D.expect (g ∘ h)`. -/
theorem expect_map {α β : Type} (h : α → β) (D : FinDist α) (g : β → ℝ) :
    (D.map h).expect g = D.expect (fun a => g (h a)) := by
  dsimp only [map, expect]
  rw [List.map_map]
  rfl

/-- Expected value under `FinDist.prod D₁ D₂` iterates expectation over `D₁` and `D₂`. -/
theorem expect_prod {α β : Type} (D₁ : FinDist α) (D₂ : FinDist β) (g : α × β → ℝ) :
    (D₁.prod D₂).expect g = D₁.expect fun a => D₂.expect fun b => g (a, b) := by
  dsimp only [prod, expect]
  induction D₁.entries with
  | nil => simp
  | cons e₁ rest ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
      congr 1
      rw [List.map_map]
      have hmul : ∀ (L₂ : List (ℝ × β)),
          (L₂.map ((fun e : ℝ × α × β => e.1 * g e.2) ∘
              fun e₂ => (e₁.1 * e₂.1, (e₁.2, e₂.2)))).sum =
            e₁.1 * (L₂.map fun e₂ => e₂.1 * g (e₁.2, e₂.2)).sum := by
        intro L₂
        induction L₂ with
        | nil => simp
        | cons e₂ r₂ ih₂ =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih₂, mul_add]
            ring
      exact hmul D₂.entries

/-- Expected value under `FinDist.mix ws` equals the weighted average of component expectations. -/
theorem expect_mix {α : Type} (ws : List (ℝ × FinDist α)) (hnn : ∀ e ∈ ws, 0 ≤ e.1)
    (hsum : (ws.map Prod.fst).sum = 1) (g : α → ℝ) :
    (mix ws hnn hsum).expect g = (ws.map fun e => e.1 * e.2.expect g).sum := by
  dsimp only [mix, expect]
  clear hnn hsum
  induction ws with
  | nil => simp
  | cons w rest ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
      congr 1
      rw [List.map_map]
      have hmul : ∀ (L₂ : List (ℝ × α)),
          (L₂.map ((fun e : ℝ × α => e.1 * g e.2) ∘ fun e' => (w.1 * e'.1, e'.2))).sum =
            w.1 * (L₂.map fun e' => e'.1 * g e'.2).sum := by
        intro L₂
        induction L₂ with
        | nil => simp
        | cons e₂ r₂ ih₂ =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih₂, mul_add]
            ring
      exact hmul w.2.entries

/-- Monotonicity of expectation on the support of `D`. -/
theorem expect_le_expect {α : Type} (D : FinDist α) {f g : α → ℝ}
    (h : ∀ e ∈ D.entries, f e.2 ≤ g e.2) : D.expect f ≤ D.expect g := by
  dsimp only [expect]
  have haux : ∀ (L : List (ℝ × α)), (∀ e ∈ L, 0 ≤ e.1) → (∀ e ∈ L, f e.2 ≤ g e.2) →
      (L.map fun e => e.1 * f e.2).sum ≤ (L.map fun e => e.1 * g e.2).sum := by
    intro L hnn hle
    induction L with
    | nil => simp
    | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := mul_le_mul_of_nonneg_left (hle e List.mem_cons_self) (hnn e List.mem_cons_self)
        have h2 := ih (fun x hx => hnn x (List.mem_cons_of_mem e hx))
          (fun x hx => hle x (List.mem_cons_of_mem e hx))
        linarith
  exact haux D.entries D.nonneg h

/-- Expectation of a constant equals that constant. -/
theorem expect_const {α : Type} (D : FinDist α) (c : ℝ) : D.expect (fun _ => c) = c := by
  dsimp only [expect]
  have haux : ∀ (L : List (ℝ × α)), (L.map fun e => e.1 * c).sum = (L.map Prod.fst).sum * c := by
    intro L
    induction L with
    | nil => simp
    | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
  rw [haux, D.sum_one, one_mul]

/-- Expectation is linear under pointwise congruence on the support. -/
theorem expect_congr {α : Type} (D : FinDist α) {f g : α → ℝ}
    (h : ∀ e ∈ D.entries, f e.2 = g e.2) : D.expect f = D.expect g := by
  dsimp only [expect]
  congr 1
  exact List.map_congr_left fun e he => by rw [h e he]

/-- Probability of any Boolean event lies in `[0, 1]`. -/
theorem prob_bounds {α : Type} (D : FinDist α) (P : α → Bool) :
    0 ≤ D.prob P ∧ D.prob P ≤ 1 := by
  constructor
  · rw [← D.expect_const 0]
    exact D.expect_le_expect fun e _ => by cases P e.2 <;> norm_num
  · rw [← D.expect_const 1]
    exact D.expect_le_expect fun e _ => by cases P e.2 <;> norm_num

/-- Expectation commutes with finite `Finset.sum` over a finite index type. -/
theorem expect_finset_sum {α ι : Type} (D : FinDist α) (s : Finset ι) (f : ι → α → ℝ) :
    D.expect (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, D.expect (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact D.expect_const 0
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      have hadd : ∀ (g₁ g₂ : α → ℝ), D.expect (fun a => g₁ a + g₂ a) = D.expect g₁ + D.expect g₂ := by
        intro g₁ g₂
        dsimp only [expect]
        induction D.entries with
        | nil => simp
        | cons e rest ihr =>
            simp only [List.map_cons, List.sum_cons, ihr]
            ring
      rw [hadd, ih]

/-- Scaling an observable scales its expectation identically. -/
theorem expect_const_mul {α : Type} (D : FinDist α) (c : ℝ) (f : α → ℝ) :
    D.expect (fun a => c * f a) = c * D.expect f := by
  dsimp only [expect]
  induction D.entries with
  | nil => simp
  | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]
      ring

end FinDist

/-- A probability distribution over a finite input domain `ι`. -/
structure InputDist (ι : Type) [Fintype ι] where
  -- Probability mass function `prob : ι → ℝ`.
  prob : ι → ℝ
  -- Pointwise nonnegativity of `prob`.
  nonneg : ∀ x, 0 ≤ prob x
  -- Total probability mass sums to `1`.
  sum_one : ∑ x : ι, prob x = 1

/-- Expected value of `g : ι → ℝ` under an input distribution `μ : InputDist ι`. -/
def InputDist.expect {ι : Type} [Fintype ι] (μ : InputDist ι) (g : ι → ℝ) : ℝ :=
  ∑ x : ι, μ.prob x * g x

/-- Uniform input distribution over a finite nonempty domain `ι`. -/
noncomputable def InputDist.uniform (ι : Type) [Fintype ι] [Nonempty ι] : InputDist ι where
  prob := fun _ => (Fintype.card ι : ℝ)⁻¹
  nonneg := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]

private theorem list_sum_eq_finset_sum_toList {β : Type} (t : Finset β) (f : β → ℝ) :
    (t.toList.map f).sum = ∑ i ∈ t, f i := by
  have hnd : t.toList.Nodup := Finset.nodup_toList t
  have h1 : ∑ i ∈ t, f i = (t.val.map f).sum := rfl
  have h2 : (t.toList.map f).sum = (Multiset.ofList (t.toList.map f)).sum := by
    simp
  rw [h1, h2]
  congr 1
  rw [← Multiset.map_coe, Finset.coe_toList]

/-- **Abstract Finite Yao Minimax Principle (`finite_yao_minimax`):**
Let `ι` be a finite nonempty input space, `Σ` a nonempty deterministic strategy space, and
`cost : Σ → ι → ℝ` a payoff function whose range `Set.range cost ⊆ (ι → ℝ)` is finite. For any
threshold `ε : ℝ`, a finite distribution over strategies achieves worst-case expected cost `≤ ε`
on every input `x : ι` if and only if for every input distribution `μ : InputDist ι` there exists
a deterministic strategy `σ : Σ` achieving distributional expected cost `≤ ε`. -/
theorem finite_yao_minimax {ι Strat : Type} [Fintype ι] [Nonempty ι] [Nonempty Strat]
    (cost : Strat → ι → ℝ) (hfin : (Set.range cost).Finite) (ε : ℝ) :
    (∃ D : FinDist Strat, ∀ x : ι, D.expect (fun σ => cost σ x) ≤ ε) ↔
    (∀ μ : InputDist ι, ∃ σ : Strat, μ.expect (fun x => cost σ x) ≤ ε) := by
  classical
  constructor
  · rintro ⟨D, hD⟩ μ
    have havg : D.expect (fun σ => μ.expect (fun x => cost σ x)) ≤ ε := by
      have hswap : D.expect (fun σ => μ.expect (fun x => cost σ x)) =
          μ.expect (fun x => D.expect (fun σ => cost σ x)) := by
        dsimp only [InputDist.expect]
        rw [D.expect_finset_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact D.expect_const_mul (μ.prob x) (fun σ => cost σ x)
      rw [hswap]
      calc ∑ x : ι, μ.prob x * D.expect (fun σ => cost σ x)
          ≤ ∑ x : ι, μ.prob x * ε :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hD x) (μ.nonneg x)
        _ = (∑ x : ι, μ.prob x) * ε := (Finset.sum_mul _ _ _).symm
        _ = ε := by rw [μ.sum_one, one_mul]
    by_contra hnone
    push Not at hnone
    have hstrict : ∀ (L : List (ℝ × Strat)), (∀ e ∈ L, 0 ≤ e.1) → 0 < (L.map Prod.fst).sum →
        (L.map Prod.fst).sum * ε < (L.map fun e => e.1 * μ.expect (fun x => cost e.2 x)).sum := by
      intro L
      induction L with
      | nil => intro _ hpos; simp at hpos
      | cons e rest ih =>
          intro hnn hpos
          simp only [List.map_cons, List.sum_cons] at hpos ⊢
          have henn : 0 ≤ e.1 := hnn e List.mem_cons_self
          have hrnn : ∀ y ∈ rest, 0 ≤ y.1 := fun y hy => hnn y (List.mem_cons_of_mem e hy)
          have hrsum_nn : 0 ≤ (rest.map Prod.fst).sum := by
            clear ih hpos hnn
            induction rest with
            | nil => simp
            | cons y ys ihy =>
                simp only [List.map_cons, List.sum_cons]
                linarith [hrnn y List.mem_cons_self, ihy (fun z hz => hrnn z (List.mem_cons_of_mem y hz))]
          have hrle : (rest.map Prod.fst).sum * ε ≤
              (rest.map fun y => y.1 * μ.expect (fun x => cost y.2 x)).sum := by
            clear ih hpos hnn hrsum_nn
            induction rest with
            | nil => simp
            | cons y ys ihy =>
                simp only [List.map_cons, List.sum_cons, add_mul]
                have h1 := mul_le_mul_of_nonneg_left (le_of_lt (hnone y.2)) (hrnn y List.mem_cons_self)
                have h2 := ihy (fun z hz => hrnn z (List.mem_cons_of_mem y hz))
                linarith
          by_cases he0 : e.1 = 0
          · have hrpos : 0 < (rest.map Prod.fst).sum := by linarith
            have ih' := ih hrnn hrpos
            rw [he0, zero_mul, zero_add, zero_add]
            exact ih'
          · have hepos : 0 < e.1 := lt_of_le_of_ne henn (Ne.symm he0)
            have h1 : e.1 * ε < e.1 * μ.expect (fun x => cost e.2 x) :=
              mul_lt_mul_of_pos_left (hnone e.2) hepos
            rw [add_mul]
            linarith
    have hlt := hstrict D.entries D.nonneg (by rw [D.sum_one]; norm_num)
    rw [D.sum_one, one_mul] at hlt
    exact not_lt_of_ge havg hlt
  · intro hdist
    let K : Set (ι → ℝ) := convexHull ℝ (Set.range cost)
    let C : Set (ι → ℝ) := {v : ι → ℝ | ∀ x : ι, v x ≤ ε}
    have hK_conv : Convex ℝ K := convex_convexHull ℝ (Set.range cost)
    have hK_comp : IsCompact K := hfin.isCompact_convexHull ℝ
    have hC_conv : Convex ℝ C := by
      intro u hu v hv a b ha hb hab x
      have h1 := mul_le_mul_of_nonneg_left (hu x) ha
      have h2 := mul_le_mul_of_nonneg_left (hv x) hb
      calc (a • u + b • v) x = a * u x + b * v x := rfl
        _ ≤ a * ε + b * ε := add_le_add h1 h2
        _ = (a + b) * ε := (add_mul a b ε).symm
        _ = ε := by rw [hab, one_mul]
    have hC_closed : IsClosed C := by
      have heq : C = ⋂ x : ι, {v : ι → ℝ | v x ≤ ε} := by
        ext v; simp [C]
      rw [heq]
      exact isClosed_iInter fun x => isClosed_le (continuous_apply x) continuous_const
    have hnot_disj : ¬ Disjoint K C := by
      intro hdisj
      obtain ⟨L, u, v, hKL, huv, hCL⟩ :=
        geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_closed hdisj
      -- Note `L w < u < v < L c` for `w ∈ K`, `c ∈ C`; negate `L` to get nonnegative weights.
      let a : ι → ℝ := fun x => -L (Pi.single x 1)
      have ha_nn : ∀ x : ι, 0 ≤ a x := by
        intro x
        by_contra hlt
        push Not at hlt
        have hpos : 0 < L (Pi.single x 1) := by dsimp only [a] at hlt; linarith
        let t : ℝ := max 0 ((L (fun _ => ε) - v + 1) / L (Pi.single x 1))
        have ht_nn : 0 ≤ t := le_max_left _ _
        let cVec : ι → ℝ := (fun _ => ε) - t • Pi.single x 1
        have hcMem : cVec ∈ C := by
          intro y
          dsimp only [cVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hyx : y = x
          · subst hyx; simp only [Pi.single_eq_same, mul_one]; linarith
          · simp only [Pi.single_eq_of_ne hyx, mul_zero, sub_zero, le_refl]
        have hLc : v < L cVec := hCL cVec hcMem
        have hLcalc : L cVec = L (fun _ => ε) - t * L (Pi.single x 1) := by
          dsimp only [cVec]; rw [map_sub, map_smul, smul_eq_mul]
        have htle : (L (fun _ => ε) - v + 1) / L (Pi.single x 1) ≤ t := le_max_right _ _
        have hmul : L (fun _ => ε) - v + 1 ≤ t * L (Pi.single x 1) :=
          (div_le_iff₀ hpos).mp htle
        linarith
      have hL_decomp : ∀ w : ι → ℝ, -L w = ∑ x : ι, a x * w x := by
        intro w
        have hw : w = ∑ x : ι, w x • Pi.single x (1 : ℝ) := by
          ext y
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw]
        rw [map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, smul_eq_mul]
        dsimp only [a]
        ring
      have hS_pos : 0 < ∑ x : ι, a x := by
        have hnn : 0 ≤ ∑ x : ι, a x := Finset.sum_nonneg fun x _ => ha_nn x
        by_contra hle
        have h0 : ∑ x : ι, a x = 0 := le_antisymm (le_of_not_gt hle) hnn
        have ha0 : ∀ x : ι, a x = 0 := fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => ha_nn y)).mp h0 x (Finset.mem_univ x)
        have hL0 : ∀ w : ι → ℝ, L w = 0 := fun w => by
          have h := hL_decomp w
          have hsum0 : ∑ x : ι, a x * w x = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [ha0 x, zero_mul]
          linarith
        obtain ⟨σ₀⟩ := ‹Nonempty Strat›
        have h1 : L (cost σ₀) < u := hKL (cost σ₀) (subset_convexHull ℝ _ ⟨σ₀, rfl⟩)
        have h2 : v < L (fun _ => ε) := hCL (fun _ => ε) (fun _ => le_refl ε)
        rw [hL0] at h1 h2
        linarith
      let S : ℝ := ∑ x : ι, a x
      let μ : InputDist ι :=
        { prob := fun x => a x / S
          nonneg := fun x => div_nonneg (ha_nn x) (le_of_lt hS_pos)
          sum_one := by
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul]
            exact mul_inv_cancel₀ (ne_of_gt hS_pos) }
      obtain ⟨σ, hσ⟩ := hdist μ
      have h1 : L (cost σ) < u := hKL (cost σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)
      have h2 : v < L (fun _ => ε) := hCL (fun _ => ε) (fun _ => le_refl ε)
      have hLσ : -L (cost σ) = S * μ.expect (fun x => cost σ x) := by
        rw [hL_decomp]
        dsimp only [InputDist.expect, μ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hne : S ≠ 0 := ne_of_gt hS_pos
        field_simp [hne]
      have hLε : -L (fun _ => ε) = S * ε := by
        rw [hL_decomp, ← Finset.sum_mul]
      have hcmp : S * μ.expect (fun x => cost σ x) ≤ S * ε :=
        mul_le_mul_of_nonneg_left hσ (le_of_lt hS_pos)
      linarith
    obtain ⟨w, hwK, hwC⟩ := Set.not_disjoint_iff.mp hnot_disj
    dsimp only [K] at hwK
    rw [convexHull_eq] at hwK
    obtain ⟨κ, t, wt, z, hwt_nn, hwt_sum, hz_mem, hcm⟩ := hwK
    have hpick : ∀ i : κ, ∃ σ : Strat, i ∈ t → cost σ = z i := fun i => by
      by_cases hi : i ∈ t
      · obtain ⟨σ, hσ⟩ := hz_mem i hi
        exact ⟨σ, fun _ => hσ⟩
      · obtain ⟨σ₀⟩ := ‹Nonempty Strat›
        exact ⟨σ₀, fun h => False.elim (hi h)⟩
    choose pick hpick_eq using hpick
    let D : FinDist Strat :=
      { entries := t.toList.map fun i => (wt i, pick i)
        nonneg := by
          intro e he
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
          exact hwt_nn i ((Finset.mem_toList).mp hi)
        sum_one := by
          rw [List.map_map]
          change (t.toList.map wt).sum = 1
          rw [list_sum_eq_finset_sum_toList, hwt_sum] }
    refine ⟨D, fun x => ?_⟩
    have hexp : D.expect (fun σ => cost σ x) = w x := by
      dsimp only [FinDist.expect, D]
      rw [List.map_map]
      change (t.toList.map fun i => wt i * cost (pick i) x).sum = w x
      rw [list_sum_eq_finset_sum_toList]
      rw [← hcm, Finset.centerMass_eq_of_sum_1 t z hwt_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hpick_eq i hi]
    rw [hexp]
    exact hwC x

private theorem finite_range_bool_cost {ι Strat : Type} [Fintype ι] (cost : Strat → ι → ℝ)
    (h01 : ∀ σ x, cost σ x = 0 ∨ cost σ x = 1) : (Set.range cost).Finite := by
  let S : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι => ({0, 1} : Set ℝ)
  have hSfin : S.Finite := Set.Finite.pi fun _ => Set.toFinite ({0, 1} : Set ℝ)
  refine hSfin.subset ?_
  rintro _ ⟨σ, rfl⟩ x _
  simpa using h01 σ x

/-! ## Section 2: Randomized & Distributional Query Decision Trees, Yao Minimax, & Amplification -/

/-- A randomized decision tree over `n` Boolean inputs outputting `α`: a finite distribution over
deterministic `QueryDT n α`. -/
abbrev RandDT (n : Nat) (α : Type) := FinDist (QueryDT n α)

/-- Maximum worst-case query depth over all deterministic trees in the support of `T : RandDT n α`. -/
def RandDT.depth {n : Nat} {α : Type} (T : RandDT n α) : Nat :=
  T.entries.foldr (fun e acc => max (dtDepth e.2) acc) 0

/-- Every deterministic tree in the support of `T` has depth at most `T.depth`. -/
theorem RandDT.dtDepth_le_depth {n : Nat} {α : Type} (T : RandDT n α) :
    ∀ e ∈ T.entries, dtDepth e.2 ≤ T.depth := by
  dsimp only [RandDT.depth]
  induction T.entries with
  | nil => intro _ h; cases h
  | cons a rest ih =>
      intro e he
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih e hrest) (Nat.le_max_right _ _)

/-- Upper bound criterion for `RandDT.depth`: if every support tree has depth `≤ d`, then
`T.depth ≤ d`. -/
theorem RandDT.depth_le_of_all {n : Nat} {α : Type} (T : RandDT n α) (d : Nat)
    (h : ∀ e ∈ T.entries, dtDepth e.2 ≤ d) : T.depth ≤ d := by
  dsimp only [RandDT.depth]
  have haux : ∀ L : List (ℝ × QueryDT n α), (∀ e ∈ L, dtDepth e.2 ≤ d) →
      L.foldr (fun e acc => max (dtDepth e.2) acc) 0 ≤ d := by
    intro L
    induction L with
    | nil => intro _; exact Nat.zero_le d
    | cons a rest ih =>
        intro hL
        simp only [List.foldr_cons]
        exact max_le (hL a List.mem_cons_self) (ih fun e he => hL e (List.mem_cons_of_mem a he))
  exact haux T.entries h

/-- Probability that randomized decision tree `T` satisfies event `P : α → Bool` on input `z`. -/
def RandDT.eventProb {n : Nat} {α : Type} (T : RandDT n α) (P : α → Bool) (z : Assignment n) : ℝ :=
  T.prob fun t => P (t.eval z)

/-- Probability that randomized decision tree `T` errs on function `f` at input `z`. -/
noncomputable def RandDT.fnErrProb {n : Nat} {α : Type} (T : RandDT n α) (f : Assignment n → α)
    (z : Assignment n) : ℝ := by
  classical
  exact T.expect fun t => if t.eval z = f z then 0 else 1

/-- Probability that randomized decision tree `T` fails search relation `R` at input `z`. -/
noncomputable def RandDT.relErrProb {n : Nat} {α : Type} (T : RandDT n α)
    (R : Assignment n → α → Prop) (z : Assignment n) : ℝ := by
  classical
  exact T.expect fun t => if R z (t.eval z) then 0 else 1

/-- Distributional error of a deterministic decision tree `t` on `f` under distribution `μ`. -/
noncomputable def dtDistErr {n : Nat} {α : Type} (t : QueryDT n α) (f : Assignment n → α)
    (μ : InputDist (Assignment n)) : ℝ := by
  classical
  exact μ.expect fun z => if t.eval z = f z then 0 else 1

/-- Distributional error of a deterministic decision tree `t` on relation `R` under `μ`. -/
noncomputable def dtRelDistErr {n : Nat} {α : Type} (t : QueryDT n α)
    (R : Assignment n → α → Prop) (μ : InputDist (Assignment n)) : ℝ := by
  classical
  exact μ.expect fun z => if R z (t.eval z) then 0 else 1

/-- Worst-case randomized decision-tree complexity predicate `R_ε^{dt}(f) ≤ d`. -/
def HasRandDTDepth {n : Nat} {α : Type} (f : Assignment n → α) (ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n α, T.depth ≤ d ∧ ∀ z : Assignment n, T.fnErrProb f z ≤ ε

/-- Distributional decision-tree complexity predicate `D_{μ, ε}^{dt}(f) ≤ d`. -/
def HasDistDTDepth {n : Nat} {α : Type} (f : Assignment n → α) (μ : InputDist (Assignment n))
    (ε : ℝ) (d : Nat) : Prop :=
  ∃ t : QueryDT n α, dtDepth t ≤ d ∧ dtDistErr t f μ ≤ ε

/-- Worst-case randomized decision-tree complexity predicate `R_ε^{dt}(R) ≤ d` for search relations. -/
def HasRandRelDTDepth {n : Nat} {α : Type} (R : Assignment n → α → Prop) (ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n α, T.depth ≤ d ∧ ∀ z : Assignment n, T.relErrProb R z ≤ ε

/-- Distributional decision-tree complexity predicate `D_{μ, ε}^{dt}(R) ≤ d` for search relations. -/
def HasDistRelDTDepth {n : Nat} {α : Type} (R : Assignment n → α → Prop)
    (μ : InputDist (Assignment n)) (ε : ℝ) (d : Nat) : Prop :=
  ∃ t : QueryDT n α, dtDepth t ≤ d ∧ dtRelDistErr t R μ ≤ ε

/-- Query coordinate `v : Fin n` and run randomized decision tree `T₀` on `false` and `T₁` on
`true`, compiled into a single distribution over deterministic `QueryDT n α` via product
coupling. -/
def RandDT.branch {n : Nat} {α : Type} (v : Fin n) (T₀ T₁ : RandDT n α) : RandDT n α :=
  (T₀.prod T₁).map fun p => .branch v (fun b => if b then p.2 else p.1)

/-- Event probability of `RandDT.branch v T₀ T₁` on input `z` equals `T₀` if `z v = false` and
`T₁` if `z v = true`. -/
theorem RandDT.branch_eventProb {n : Nat} {α : Type} (v : Fin n) (T₀ T₁ : RandDT n α)
    (P : α → Bool) (z : Assignment n) :
    (RandDT.branch v T₀ T₁).eventProb P z =
      if z v then T₁.eventProb P z else T₀.eventProb P z := by
  dsimp only [RandDT.branch, RandDT.eventProb, FinDist.prob]
  rw [FinDist.expect_map, FinDist.expect_prod]
  cases hzv : z v with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, PNP.QueryTFNP.QueryDT.eval, hzv]
      refine T₀.expect_congr fun e _ => ?_
      exact T₁.expect_const _
  | true =>
      simp only [↓reduceIte, PNP.QueryTFNP.QueryDT.eval, hzv]
      exact T₀.expect_const _

/-- Worst-case depth bound for `RandDT.branch v T₀ T₁`: at most `max T₀.depth T₁.depth + 1`. -/
theorem RandDT.branch_depth_le {n : Nat} {α : Type} (v : Fin n) (T₀ T₁ : RandDT n α) :
    (RandDT.branch v T₀ T₁).depth ≤ max T₀.depth T₁.depth + 1 := by
  refine RandDT.depth_le_of_all _ _ fun e he => ?_
  dsimp only [RandDT.branch, FinDist.map, FinDist.prod] at he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  obtain ⟨e₁, he₁, hmap⟩ := List.mem_flatMap.mp he₀
  obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hmap
  dsimp only [dtDepth]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := T₀.dtDepth_le_depth e₁ he₁
  have h2 := T₁.dtDepth_le_depth e₂ he₂
  omega

/-- Sequentially query all coordinates in `K : List (Fin n)`, recording answers into `ρ`, and then
run randomized continuation `cont ρ'`. -/
def RandDT.queryList {n : Nat} {α : Type} :
    List (Fin n) → (Fin n → Bool) → ((Fin n → Bool) → RandDT n α) → RandDT n α
  | [], ρ, cont => cont ρ
  | v :: vs, ρ, cont =>
      RandDT.branch v
        (RandDT.queryList vs (fun w => if w = v then false else ρ w) cont)
        (RandDT.queryList vs (fun w => if w = v then true else ρ w) cont)

private def updateAssignList {n : Nat} :
    List (Fin n) → Assignment n → (Fin n → Bool) → (Fin n → Bool)
  | [], _, ρ => ρ
  | v :: vs, z, ρ => updateAssignList vs z (fun w => if w = v then z v else ρ w)

private theorem updateAssignList_not_mem {n : Nat} (z : Assignment n) :
    ∀ (K : List (Fin n)) (ρ : Fin n → Bool) (u : Fin n),
      u ∉ K → updateAssignList K z ρ u = ρ u
  | [], _, _, _ => rfl
  | v :: vs, ρ, u, hu => by
      dsimp only [updateAssignList]
      have huv : u ≠ v := fun h => hu (h ▸ List.mem_cons_self)
      have hus : u ∉ vs := fun h => hu (List.mem_cons_of_mem v h)
      rw [updateAssignList_not_mem z vs _ u hus]
      simp [huv]

private theorem updateAssignList_mem {n : Nat} (z : Assignment n) :
    ∀ (K : List (Fin n)), K.Nodup →
      ∀ (ρ : Fin n → Bool) (u : Fin n), u ∈ K → updateAssignList K z ρ u = z u
  | [], _, _, _, h => False.elim (List.not_mem_nil h)
  | v :: vs, hnd, ρ, u, hu => by
      obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [updateAssignList]
      rcases List.mem_cons.mp hu with rfl | hus
      · rw [updateAssignList_not_mem z vs _ u hv_not]; simp
      · exact updateAssignList_mem z vs hvs_nd _ u hus

/-- Exact evaluation semantics of `RandDT.queryList`: on any input `z`, event probabilities match
`(cont ρ').eventProb P z` for an assignment `ρ'` agreeing with `z` on `K` and with `ρ` outside
`K` (when `K.Nodup`). -/
theorem RandDT.queryList_eventProb {n : Nat} {α : Type} (K : List (Fin n)) (hKnd : K.Nodup)
    (ρ : Fin n → Bool) (cont : (Fin n → Bool) → RandDT n α) (z : Assignment n) :
    ∃ ρ' : Fin n → Bool,
      (∀ v ∈ K, ρ' v = z v) ∧
      (∀ v : Fin n, v ∉ K → ρ' v = ρ v) ∧
      ∀ P : α → Bool, (RandDT.queryList K ρ cont).eventProb P z = (cont ρ').eventProb P z := by
  refine ⟨updateAssignList K z ρ, updateAssignList_mem z K hKnd ρ, updateAssignList_not_mem z K ρ,
    fun P => ?_⟩
  clear hKnd
  induction K generalizing ρ with
  | nil => rfl
  | cons v vs ih =>
      dsimp only [RandDT.queryList, updateAssignList]
      rw [RandDT.branch_eventProb]
      cases hzv : z v with
      | false => simpa [hzv] using ih (fun w => if w = v then false else ρ w)
      | true => simpa [hzv] using ih (fun w => if w = v then true else ρ w)

/-- Additive depth bound for `RandDT.queryList`: if every branch satisfies
`((cont ρ').depth + (offset + K.length)) * L ≤ bound`, then
`((RandDT.queryList K ρ cont).depth + offset) * L ≤ bound`. -/
theorem RandDT.queryList_depth_add_mul_le {n : Nat} {α : Type} (L bound : Nat) :
    ∀ (K : List (Fin n)) (offset : Nat) (ρ : Fin n → Bool)
      (cont : (Fin n → Bool) → RandDT n α),
      (∀ ρ', ((cont ρ').depth + (offset + K.length)) * L ≤ bound) →
      ((RandDT.queryList K ρ cont).depth + offset) * L ≤ bound
  | [], offset, ρ, cont, h => h ρ
  | v :: vs, offset, ρ, cont, h => by
      dsimp only [RandDT.queryList]
      have hsub : ∀ (_b : Bool) (ρ'),
          ((cont ρ').depth + (offset + 1 + vs.length)) * L ≤ bound := by
        intro _ ρ'
        have h' := h ρ'
        rw [List.length_cons] at h'
        have heq : offset + 1 + vs.length = offset + (vs.length + 1) := by omega
        rwa [heq]
      have hF := RandDT.queryList_depth_add_mul_le L bound vs (offset + 1)
        (fun w => if w = v then false else ρ w) cont (hsub false)
      have hT := RandDT.queryList_depth_add_mul_le L bound vs (offset + 1)
        (fun w => if w = v then true else ρ w) cont (hsub true)
      have hbr := RandDT.branch_depth_le v
        (RandDT.queryList vs (fun w => if w = v then false else ρ w) cont)
        (RandDT.queryList vs (fun w => if w = v then true else ρ w) cont)
      have hmax : (max (RandDT.queryList vs (fun w => if w = v then false else ρ w) cont).depth
          (RandDT.queryList vs (fun w => if w = v then true else ρ w) cont).depth + 1 + offset) * L ≤
          bound := by
        by_cases hcmp :
            (RandDT.queryList vs (fun w => if w = v then false else ρ w) cont).depth ≤
            (RandDT.queryList vs (fun w => if w = v then true else ρ w) cont).depth
        · rw [max_eq_right hcmp]
          have : (RandDT.queryList vs (fun w => if w = v then true else ρ w) cont).depth + 1 +
              offset = (RandDT.queryList vs (fun w => if w = v then true else ρ w) cont).depth +
              (offset + 1) := by omega
          rwa [this]
        · rw [max_eq_left (by omega)]
          have : (RandDT.queryList vs (fun w => if w = v then false else ρ w) cont).depth + 1 +
              offset = (RandDT.queryList vs (fun w => if w = v then false else ρ w) cont).depth +
              (offset + 1) := by omega
          rwa [this]
      exact Nat.le_trans (Nat.mul_le_mul_right L (Nat.add_le_add_right hbr offset)) hmax

private theorem map_attach_val_comp {α β : Type} (L : List α) (f : α → β) :
    L.attach.map (fun x => f x.1) = L.map f :=
  List.attach_map_val

/-- **Yao's Minimax Principle for Query Decision Trees (Relations, `minimax_randRelDT_iff_distRelDT`):**
For any search relation `R : Assignment n → α → Prop` (`Nonempty α`), worst-case error `ε`, and
depth budget `d`, `R` has a depth-`≤ d` randomized decision tree with error `≤ ε` on every input
if and only if for every input distribution `μ` there is a depth-`≤ d` deterministic decision
tree with distributional error `≤ ε`. -/
theorem minimax_randRelDT_iff_distRelDT {n : Nat} {α : Type} [Nonempty α]
    (R : Assignment n → α → Prop) (ε : ℝ) (d : Nat) :
    HasRandRelDTDepth R ε d ↔ ∀ μ : InputDist (Assignment n), HasDistRelDTDepth R μ ε d := by
  classical
  let Strat := {t : QueryDT n α // dtDepth t ≤ d}
  have : Nonempty Strat := ⟨⟨.leaf (Classical.arbitrary α), Nat.zero_le d⟩⟩
  let cost : Strat → Assignment n → ℝ := fun t z => if R z (t.val.eval z) then 0 else 1
  have hfin : (Set.range cost).Finite := finite_range_bool_cost cost fun t z => by
    dsimp only [cost]; split <;> simp
  have hmin := finite_yao_minimax cost hfin ε
  constructor
  · rintro ⟨T, hdep, herr⟩ μ
    let liftT : FinDist Strat :=
      { entries := T.entries.attach.map fun ⟨e, he⟩ =>
          (e.1, ⟨e.2, Nat.le_trans (T.dtDepth_le_depth e he) hdep⟩)
        nonneg := by
          intro e he
          obtain ⟨⟨e₀, he₀⟩, _, rfl⟩ := List.mem_map.mp he
          exact T.nonneg e₀ he₀
        sum_one := by
          rw [List.map_map]
          have h1 : (T.entries.attach.map (Prod.fst ∘ fun x =>
              (x.1.1, (⟨x.1.2, Nat.le_trans (T.dtDepth_le_depth x.1 x.2) hdep⟩ : Strat)))) =
              T.entries.map Prod.fst := map_attach_val_comp T.entries Prod.fst
          rw [h1]
          exact T.sum_one }
    have hlift_exp : ∀ z, liftT.expect (fun σ => cost σ z) = T.relErrProb R z := by
      intro z
      dsimp only [FinDist.expect, RandDT.relErrProb, liftT, cost]
      rw [List.map_map]
      congr 1
      exact map_attach_val_comp T.entries
        (fun e => e.1 * if R z (e.2.eval z) then (0 : ℝ) else 1)
    obtain ⟨σ, hσ⟩ := hmin.mp ⟨liftT, fun z => by rw [hlift_exp z]; exact herr z⟩ μ
    exact ⟨σ.val, σ.property, hσ⟩
  · intro hdist
    obtain ⟨D, hD⟩ := hmin.mpr fun μ => by
      obtain ⟨t, hdep, herr⟩ := hdist μ
      exact ⟨⟨t, hdep⟩, herr⟩
    let T : RandDT n α := D.map Subtype.val
    refine ⟨T, ?_, fun z => ?_⟩
    · refine RandDT.depth_le_of_all T d fun e he => ?_
      obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
      exact e₀.2.property
    · dsimp only [RandDT.relErrProb, T]
      rw [FinDist.expect_map]
      exact hD z

/-- **Yao's Minimax Principle for Query Decision Trees (Functions, `minimax_randDT_iff_distDT`):**
For any function `f : Assignment n → α` (`Nonempty α`), `HasRandDTDepth f ε d` holds if and only
if `HasDistDTDepth f μ ε d` holds for every distribution `μ` on `{0, 1}^n`. -/
theorem minimax_randDT_iff_distDT {n : Nat} {α : Type} [Nonempty α]
    (f : Assignment n → α) (ε : ℝ) (d : Nat) :
    HasRandDTDepth f ε d ↔ ∀ μ : InputDist (Assignment n), HasDistDTDepth f μ ε d := by
  classical
  let R : Assignment n → α → Prop := fun z o => o = f z
  exact minimax_randRelDT_iff_distRelDT R ε d

/-! ### Majority-Vote Error Amplification for Boolean Randomized Decision Trees -/

/-- Sequentially compose a decision tree `t` with a continuation `cont` on its leaf output. -/
def seqDT {n : Nat} {α β : Type} : QueryDT n α → (α → QueryDT n β) → QueryDT n β
  | .leaf a, cont => cont a
  | .branch v k, cont => .branch v fun b => seqDT (k b) cont

/-- Exact evaluation semantics of `seqDT`: `(seqDT t cont).eval z = (cont (t.eval z)).eval z`. -/
theorem seqDT_eval {n : Nat} {α β : Type} :
    ∀ (t : QueryDT n α) (cont : α → QueryDT n β) (z : Assignment n),
      (seqDT t cont).eval z = (cont (t.eval z)).eval z
  | .leaf _, _, _ => rfl
  | .branch v k, cont, z => seqDT_eval (k (z v)) cont z

/-- Additive depth bound for `seqDT`: if every continuation has depth `≤ d₂`, then
`dtDepth (seqDT t cont) ≤ dtDepth t + d₂`. -/
theorem seqDT_depth_le {n : Nat} {α β : Type} (d₂ : Nat) :
    ∀ (t : QueryDT n α) (cont : α → QueryDT n β),
      (∀ a, dtDepth (cont a) ≤ d₂) → dtDepth (seqDT t cont) ≤ dtDepth t + d₂
  | .leaf a, cont, h => by simpa [seqDT, dtDepth] using h a
  | .branch v k, cont, h => by
      dsimp only [seqDT, dtDepth]
      have hF := seqDT_depth_le d₂ (k false) cont h
      have hT := seqDT_depth_le d₂ (k true) cont h
      omega

/-- Sequentially run a list of Boolean decision trees, counting how many output `true`. -/
def countTrueDT {n : Nat} : List (QueryDT n Bool) → Nat → QueryDT n Nat
  | [], acc => .leaf acc
  | t :: ts, acc => seqDT t fun b => countTrueDT ts (if b then acc + 1 else acc)

private theorem countTrueDT_eval {n : Nat} :
    ∀ (ts : List (QueryDT n Bool)) (acc : Nat) (z : Assignment n),
      (countTrueDT ts acc).eval z = acc + (ts.filter fun t => t.eval z).length
  | [], acc, _ => by simp [countTrueDT, PNP.QueryTFNP.QueryDT.eval]
  | t :: ts, acc, z => by
      dsimp only [countTrueDT]
      rw [seqDT_eval, countTrueDT_eval ts _ z, List.filter_cons]
      cases t.eval z with
      | false => simp
      | true => simp; omega

private theorem countTrueDT_depth_le {n : Nat} (d : Nat) :
    ∀ (ts : List (QueryDT n Bool)) (acc : Nat),
      (∀ t ∈ ts, dtDepth t ≤ d) → dtDepth (countTrueDT ts acc) ≤ ts.length * d
  | [], _, _ => by simp [countTrueDT, dtDepth]
  | t :: ts, acc, h => by
      dsimp only [countTrueDT]
      have ht := h t List.mem_cons_self
      have hrest := fun b : Bool =>
        countTrueDT_depth_le d ts (if b then acc + 1 else acc) fun s hs =>
          h s (List.mem_cons_of_mem t hs)
      have hseq := seqDT_depth_le (ts.length * d) t _ hrest
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Majority vote decision tree over `ts : List (QueryDT n Bool)`: outputs `true` iff strictly
more than half of the trees in `ts` output `true` (`ts.length < 2 * trueCount`). -/
def majorityDT {n : Nat} (ts : List (QueryDT n Bool)) : QueryDT n Bool :=
  seqDT (countTrueDT ts 0) fun cnt => .leaf (decide (ts.length < 2 * cnt))

/-- Exact evaluation semantics of `majorityDT`. -/
theorem majorityDT_eval {n : Nat} (ts : List (QueryDT n Bool)) (z : Assignment n) :
    (majorityDT ts).eval z = decide (ts.length < 2 * (ts.filter fun t => t.eval z).length) := by
  dsimp only [majorityDT]
  rw [seqDT_eval, countTrueDT_eval, Nat.zero_add]
  rfl

/-- Depth bound for `majorityDT`: at most `ts.length * d` when each component has depth `≤ d`. -/
theorem majorityDT_depth_le {n : Nat} (d : Nat) (ts : List (QueryDT n Bool))
    (h : ∀ t ∈ ts, dtDepth t ≤ d) : dtDepth (majorityDT ts) ≤ ts.length * d := by
  dsimp only [majorityDT]
  have h1 := seqDT_depth_le 0 (countTrueDT ts 0)
    (fun cnt => .leaf (decide (ts.length < 2 * cnt))) (fun _ => Nat.le_refl 0)
  have h2 := countTrueDT_depth_le d ts 0 h
  omega

/-- Independent `m`-fold product distribution `iidList m D` over length-`m` lists drawn from `D`. -/
def FinDist.iidList {α : Type} : Nat → FinDist α → FinDist (List α)
  | 0, _ => FinDist.pure []
  | m + 1, D => (D.prod (FinDist.iidList m D)).map fun p => p.1 :: p.2

private theorem iidList_length {α : Type} (D : FinDist α) :
    ∀ (m : Nat) (e : ℝ × List α), e ∈ (FinDist.iidList m D).entries → e.2.length = m
  | 0, e, he => by
      simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at he
      rw [he]; rfl
  | m + 1, e, he => by
      dsimp only [FinDist.iidList, FinDist.map, FinDist.prod] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      obtain ⟨_, _, hmap⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hmap
      simp only [List.length_cons, iidList_length D m e₂ he₂]

private theorem iidList_mem {α : Type} (D : FinDist α) :
    ∀ (m : Nat) (e : ℝ × List α), e ∈ (FinDist.iidList m D).entries →
      ∀ a ∈ e.2, ∃ w, (w, a) ∈ D.entries
  | 0, e, he, a, ha => by
      simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at he
      rw [he] at ha; cases ha
  | m + 1, e, he, a, ha => by
      dsimp only [FinDist.iidList, FinDist.map, FinDist.prod] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      obtain ⟨e₁, he₁, hmap⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hmap
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact ⟨e₁.1, he₁⟩
      · exact iidList_mem D m e₂ he₂ a hrest

/-- Exponential moment identity for independent Bernoulli trials:
`E[λ^{#(fails)}] = (1 - p + p · λ)^m` where `p = D.prob fail`. -/
private theorem iidList_exp_moment {α : Type} (D : FinDist α) (fail : α → Bool) (r : ℝ) :
    ∀ m : Nat,
      (FinDist.iidList m D).expect (fun ls => r ^ (ls.filter fail).length) =
        (1 - D.prob fail + D.prob fail * r) ^ m
  | 0 => by simp [FinDist.iidList]
  | m + 1 => by
      dsimp only [FinDist.iidList]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have hstep : ∀ a : α,
          (FinDist.iidList m D).expect (fun ls => r ^ ((a :: ls).filter fail).length) =
            (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m := by
        intro a
        cases hfa : fail a with
        | false =>
            simp only [List.filter_cons, hfa, Bool.false_eq_true, ↓reduceIte, one_mul]
            exact iidList_exp_moment D fail r m
        | true =>
            simp only [List.filter_cons, hfa, ↓reduceIte, List.length_cons, pow_succ']
            rw [FinDist.expect_const_mul, iidList_exp_moment D fail r m]
      have hrew : (D.expect fun a =>
          (FinDist.iidList m D).expect fun b => r ^ ((a :: b).filter fail).length) =
          D.expect fun a => (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m :=
        D.expect_congr fun e _ => hstep e.2
      dsimp only
      rw [hrew]
      have hpull : D.expect (fun a => (if fail a then r else 1) *
            (1 - D.prob fail + D.prob fail * r) ^ m) =
          D.expect (fun a => if fail a then r else 1) *
            (1 - D.prob fail + D.prob fail * r) ^ m := by
        rw [mul_comm (D.expect _), ← D.expect_const_mul]
        exact D.expect_congr fun _ _ => mul_comm _ _
      rw [hpull, pow_succ']
      congr 1
      have hlin : D.expect (fun a => if fail a then r else 1) =
          D.expect (fun a => 1 + (r - 1) * (if fail a then 1 else 0)) :=
        D.expect_congr fun e _ => by cases fail e.2 <;> (simp; try ring)
      rw [hlin]
      have hadd : ∀ (g₁ g₂ : α → ℝ), D.expect (fun a => g₁ a + g₂ a) = D.expect g₁ + D.expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]
        induction D.entries with
        | nil => simp
        | cons e rest ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      rw [hadd, D.expect_const, D.expect_const_mul]
      dsimp only [FinDist.prob]
      ring

private theorem chernoff_majority_bound {α : Type} (D : FinDist α) (fail : α → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hprob : D.prob fail ≤ ε) (k : Nat) :
    (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
      (4 * ε * (1 - ε)) ^ k := by
  have hp0 : 0 ≤ D.prob fail := (D.prob_bounds fail).1
  by_cases hε_zero : ε = 0
  · subst hε_zero
    have hp_zero : D.prob fail = 0 := le_antisymm hprob hp0
    have hmom := iidList_exp_moment D fail 2 (2 * k + 1)
    rw [hp_zero] at hmom
    simp only [sub_zero, zero_mul, add_zero, one_pow] at hmom
    have hle : (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
        (FinDist.iidList (2 * k + 1) D).expect (fun ls => (2 : ℝ) ^ (ls.filter fail).length - 1) := by
      refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]
        have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (e.2.filter fail).length :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h2
        linarith
      · simp only [hc, ↓reduceIte]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (e.2.filter fail).length :=
          one_le_pow₀ (by norm_num)
        linarith
    have hsub : (FinDist.iidList (2 * k + 1) D).expect
          (fun ls => (2 : ℝ) ^ (ls.filter fail).length - 1) =
        (FinDist.iidList (2 * k + 1) D).expect (fun ls => (2 : ℝ) ^ (ls.filter fail).length) - 1 := by
      have hadd : ∀ (g₁ g₂ : List α → ℝ),
          (FinDist.iidList (2 * k + 1) D).expect (fun ls => g₁ ls + g₂ ls) =
          (FinDist.iidList (2 * k + 1) D).expect g₁ + (FinDist.iidList (2 * k + 1) D).expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]
        induction (FinDist.iidList (2 * k + 1) D).entries with
        | nil => simp
        | cons e rest ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      have hrew := hadd (fun ls => (2 : ℝ) ^ (ls.filter fail).length) (fun _ => (-1 : ℝ))
      rw [FinDist.expect_const] at hrew
      simpa [sub_eq_add_neg] using hrew
    rw [hsub, hmom, sub_self] at hle
    exact le_trans hle (by positivity)
  · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε_zero)
    have h1mε : 0 < 1 - ε := by linarith
    let r : ℝ := (1 - ε) / ε
    have hr_ge1 : 1 ≤ r := by
      dsimp only [r]
      rw [one_le_div hεpos]
      linarith
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
    have h1 : (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
        (r ^ (k + 1))⁻¹ *
          (FinDist.iidList (2 * k + 1) D).expect (fun ls => r ^ (ls.filter fail).length) := by
      rw [← FinDist.expect_const_mul]
      refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]
        rw [inv_mul_eq_div, one_le_div (pow_pos hr_pos _)]
        exact pow_le_pow_right₀ hr_ge1 hc
      · simp only [hc, ↓reduceIte]
        exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) _))
          (pow_nonneg (le_of_lt hr_pos) _)
    rw [iidList_exp_moment] at h1
    have hbase_le : 1 - D.prob fail + D.prob fail * r ≤ 1 - ε + ε * r := by
      have hdiff : (1 - ε + ε * r) - (1 - D.prob fail + D.prob fail * r) =
          (ε - D.prob fail) * (r - 1) := by ring
      have hnn : 0 ≤ (ε - D.prob fail) * (r - 1) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hbase_nn : 0 ≤ 1 - D.prob fail + D.prob fail * r := by
      have hp1 : D.prob fail ≤ 1 := (D.prob_bounds fail).2
      nlinarith
    have hpow_le := pow_le_pow_left₀ hbase_nn hbase_le (2 * k + 1)
    have hcalc : (r ^ (k + 1))⁻¹ * (1 - ε + ε * r) ^ (2 * k + 1) ≤ (4 * ε * (1 - ε)) ^ k := by
      have hmgf : 1 - ε + ε * r = 2 * (1 - ε) := by
        dsimp only [r]
        field_simp [ne_of_gt hεpos]
        ring
      rw [hmgf, ← inv_pow]
      have hinv : r⁻¹ = ε / (1 - ε) := by
        dsimp only [r]; rw [inv_div]
      rw [hinv, pow_succ, pow_succ, pow_mul, mul_pow]
      have hsq : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [hsq]
      have hstep : (ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k = (4 * ε * (1 - ε)) ^ k := by
        rw [← mul_pow]
        congr 1
        field_simp [ne_of_gt h1mε]
      have hhead : (ε / (1 - ε)) * (2 * (1 - ε)) = 2 * ε := by
        field_simp [ne_of_gt h1mε]
      have hprod : ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) *
          ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε))) =
          (2 * ε) * (4 * ε * (1 - ε)) ^ k := by
        calc ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) * ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε)))
            = ((ε / (1 - ε)) * (2 * (1 - ε))) *
                ((ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k) := by ring
          _ = (2 * ε) * (4 * ε * (1 - ε)) ^ k := by rw [hhead, hstep]
      have hpow_nn : 0 ≤ (4 * ε * (1 - ε)) ^ k := by positivity
      have h2ε : 2 * ε ≤ 1 := by linarith
      calc ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) * ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε)))
          = (2 * ε) * (4 * ε * (1 - ε)) ^ k := hprod
        _ ≤ 1 * (4 * ε * (1 - ε)) ^ k := mul_le_mul_of_nonneg_right h2ε hpow_nn
        _ = (4 * ε * (1 - ε)) ^ k := one_mul _
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hpow_le
      (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) _))) hcalc)

/-- **Majority-Vote Error Amplification (`randDT_majority_amplify`):**
Repeating a depth-`d` Boolean randomized decision tree with error `≤ ε < 1/2` independently
`2 * k + 1` times and taking the majority vote yields a randomized decision tree of depth
`≤ (2 * k + 1) * d` with worst-case error `≤ (4 * ε * (1 - ε)) ^ k`. -/
theorem randDT_majority_amplify {n : Nat} {f : Assignment n → Bool} {ε : ℝ} {d : Nat}
    (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hdt : HasRandDTDepth f ε d) (k : Nat) :
    HasRandDTDepth f ((4 * ε * (1 - ε)) ^ k) ((2 * k + 1) * d) := by
  classical
  obtain ⟨T, hTdep, hTerr⟩ := hdt
  let Tmaj : RandDT n Bool := (FinDist.iidList (2 * k + 1) T).map majorityDT
  refine ⟨Tmaj, ?_, fun z => ?_⟩
  · refine RandDT.depth_le_of_all Tmaj _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hlen := iidList_length T (2 * k + 1) e₀ he₀
    have hmem : ∀ t ∈ e₀.2, dtDepth t ≤ d := fun t ht => by
      obtain ⟨w, hw⟩ := iidList_mem T (2 * k + 1) e₀ he₀ t ht
      exact Nat.le_trans (T.dtDepth_le_depth (w, t) hw) hTdep
    rw [← hlen]
    exact majorityDT_depth_le d e₀.2 hmem
  · dsimp only [RandDT.fnErrProb, Tmaj]
    rw [FinDist.expect_map]
    let fail : QueryDT n Bool → Bool := fun t => decide (t.eval z ≠ f z)
    have hprob : T.prob fail ≤ ε := by
      have hrew : T.prob fail = T.fnErrProb f z := by
        dsimp only [FinDist.prob, RandDT.fnErrProb, fail]
        refine T.expect_congr fun e _ => ?_
        by_cases h : e.2.eval z = f z <;> simp [h]
      rw [hrew]
      exact hTerr z
    have hcomp : ∀ e ∈ (FinDist.iidList (2 * k + 1) T).entries,
        (if (majorityDT e.2).eval z = f z then (0 : ℝ) else 1) ≤
          if k + 1 ≤ (e.2.filter fail).length then 1 else 0 := by
      intro e he
      have hlen := iidList_length T (2 * k + 1) e he
      have hpart : (e.2.filter fun t => t.eval z).length +
          (e.2.filter fun t => !t.eval z).length = 2 * k + 1 := by
        rw [← hlen]
        clear * -
        induction e.2 with
        | nil => simp
        | cons t ts ih =>
            simp only [List.filter_cons, List.length_cons]
            cases t.eval z with
            | false => simp; omega
            | true => simp; omega
      by_cases hfail : k + 1 ≤ (e.2.filter fail).length
      · simp only [hfail, ↓reduceIte]
        by_cases hm : (majorityDT e.2).eval z = f z <;> simp [hm]
      · simp only [hfail, ↓reduceIte]
        have hok : (majorityDT e.2).eval z = f z := by
          rw [majorityDT_eval, hlen]
          cases hfz : f z with
          | true =>
              have hfeq : e.2.filter fail = e.2.filter fun t => !t.eval z := by
                refine List.filter_congr fun t _ => ?_
                dsimp only [fail]; rw [hfz]; cases t.eval z <;> decide
              rw [hfeq] at hfail
              exact decide_eq_true (by omega)
          | false =>
              have hfeq : e.2.filter fail = e.2.filter fun t => t.eval z := by
                refine List.filter_congr fun t _ => ?_
                dsimp only [fail]; rw [hfz]; cases t.eval z <;> decide
              rw [hfeq] at hfail
              exact decide_eq_false (by omega)
        simp [hok]
    refine le_trans ?_ (chernoff_majority_bound T fail hε0 hεhalf hprob k)
    refine FinDist.expect_le_expect _ fun e he => ?_
    have hc := hcomp e he
    by_cases hm : (majorityDT e.2).eval z = f z <;> simpa [hm] using hc

/-- Concrete error reduction from `5/12` to `1/3` via `81`-fold majority voting (`k = 40`):
`(4 * (5/12) * (7/12))^40 = (35/36)^40 < 1/3`. -/
theorem randDT_amplify_to_third {n d : Nat} {f : Assignment n → Bool}
    (hdt : HasRandDTDepth f (5 / 12) d) : HasRandDTDepth f (1 / 3) (81 * d) := by
  have hamp := randDT_majority_amplify (by norm_num : (0 : ℝ) ≤ 5 / 12)
    (by norm_num : (5 / 12 : ℝ) < 1 / 2) hdt 40
  obtain ⟨T, hdep, herr⟩ := hamp
  refine ⟨T, by simpa using hdep, fun z => le_trans (herr z) ?_⟩
  norm_num

/-- General logarithmic majority-vote error amplification: for any `0 ≤ ε < 1/2` and target
error `0 < δ`, taking `k = Nat.ceil (Real.log (1 / δ) / (1 - 2 * ε) ^ 2)` reduces error from
`ε` to `δ` with query depth `(2 * k + 1) * d`. -/
theorem randDT_amplify_any_delta {n d : Nat} {f : Assignment n → Bool} {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hδ : 0 < δ) (hdt : HasRandDTDepth f ε d) :
    let k := Nat.ceil (Real.log (1 / δ) / (1 - 2 * ε) ^ 2)
    HasRandDTDepth f δ ((2 * k + 1) * d) := by
  intro k
  obtain ⟨T, hdep, herr⟩ := randDT_majority_amplify hε0 hεhalf hdt k
  refine ⟨T, hdep, fun z => le_trans (herr z) ?_⟩
  have hgap : 0 < (1 - 2 * ε) ^ 2 := sq_pos_of_pos (by linarith)
  have hbase_eq : 4 * ε * (1 - ε) = 1 - (1 - 2 * ε) ^ 2 := by ring
  have hbase_nn : 0 ≤ 4 * ε * (1 - ε) := by nlinarith
  have hbase_le_exp : 4 * ε * (1 - ε) ≤ Real.exp (-((1 - 2 * ε) ^ 2)) := by
    rw [hbase_eq]
    linarith [Real.add_one_le_exp (-((1 - 2 * ε) ^ 2))]
  have hpow : (4 * ε * (1 - ε)) ^ k ≤ Real.exp (-(k : ℝ) * (1 - 2 * ε) ^ 2) := by
    calc (4 * ε * (1 - ε)) ^ k
        ≤ (Real.exp (-((1 - 2 * ε) ^ 2))) ^ k := pow_le_pow_left₀ hbase_nn hbase_le_exp k
      _ = Real.exp ((k : ℝ) * -((1 - 2 * ε) ^ 2)) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-(k : ℝ) * (1 - 2 * ε) ^ 2) := by ring_nf
  have hk_ge : Real.log (1 / δ) / (1 - 2 * ε) ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hmul : Real.log (1 / δ) ≤ (k : ℝ) * (1 - 2 * ε) ^ 2 := (div_le_iff₀ hgap).mp hk_ge
  have hexp_le : Real.exp (-(k : ℝ) * (1 - 2 * ε) ^ 2) ≤ δ := by
    have hlog_eq : -Real.log (1 / δ) = Real.log δ := by
      rw [one_div, Real.log_inv, neg_neg]
    calc Real.exp (-(k : ℝ) * (1 - 2 * ε) ^ 2)
        ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log δ) := by rw [hlog_eq]
      _ = δ := Real.exp_log hδ
  exact le_trans hpow hexp_le

/-! ## Section 3: Randomized & Distributional Communication Protocols & Yao Minimax -/

/-- A public-coin randomized communication protocol: a finite distribution over deterministic
`DetCommProtocol X Y α`. -/
abbrev RandCommProtocol (X Y α : Type) := FinDist (DetCommProtocol X Y α)

/-- Worst-case communication cost over all deterministic protocols in the support of `P`. -/
def RandCommProtocol.cost {X Y α : Type} (P : RandCommProtocol X Y α) : Nat :=
  P.entries.foldr (fun e acc => max e.2.ccCost acc) 0

/-- Every deterministic protocol in the support of `P` has communication cost at most `P.cost`. -/
theorem RandCommProtocol.ccCost_le_cost {X Y α : Type} (P : RandCommProtocol X Y α) :
    ∀ e ∈ P.entries, e.2.ccCost ≤ P.cost := by
  dsimp only [RandCommProtocol.cost]
  induction P.entries with
  | nil => intro _ h; cases h
  | cons a rest ih =>
      intro e he
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih e hrest) (Nat.le_max_right _ _)

/-- Upper bound criterion for `RandCommProtocol.cost`. -/
theorem RandCommProtocol.cost_le_of_all {X Y α : Type} (P : RandCommProtocol X Y α) (c : Nat)
    (h : ∀ e ∈ P.entries, e.2.ccCost ≤ c) : P.cost ≤ c := by
  dsimp only [RandCommProtocol.cost]
  have haux : ∀ L : List (ℝ × DetCommProtocol X Y α), (∀ e ∈ L, e.2.ccCost ≤ c) →
      L.foldr (fun e acc => max e.2.ccCost acc) 0 ≤ c := by
    intro L
    induction L with
    | nil => intro _; exact Nat.zero_le c
    | cons a rest ih =>
        intro hL
        simp only [List.foldr_cons]
        exact max_le (hL a List.mem_cons_self) (ih fun e he => hL e (List.mem_cons_of_mem a he))
  exact haux P.entries h

/-- Probability that `P : RandCommProtocol X Y α` errs on function `F` at input pair `(x, y)`. -/
noncomputable def RandCommProtocol.fnErrProb {X Y α : Type} (P : RandCommProtocol X Y α)
    (F : X → Y → α) (x : X) (y : Y) : ℝ := by
  classical
  exact P.expect fun π => if π.eval x y = F x y then 0 else 1

/-- Probability that `P : RandCommProtocol X Y α` fails search relation `R` at `(x, y)`. -/
noncomputable def RandCommProtocol.relErrProb {X Y α : Type} (P : RandCommProtocol X Y α)
    (R : X → Y → α → Prop) (x : X) (y : Y) : ℝ := by
  classical
  exact P.expect fun π => if R x y (π.eval x y) then 0 else 1

/-- Distributional error of a deterministic protocol `π` on function `F` under `ν` on `X × Y`. -/
noncomputable def detCommDistErr {X Y α : Type} [Fintype X] [Fintype Y]
    (π : DetCommProtocol X Y α) (F : X → Y → α) (ν : InputDist (X × Y)) : ℝ := by
  classical
  exact ν.expect fun p => if π.eval p.1 p.2 = F p.1 p.2 then 0 else 1

/-- Distributional error of a deterministic protocol `π` on relation `R` under `ν` on `X × Y`. -/
noncomputable def detCommRelDistErr {X Y α : Type} [Fintype X] [Fintype Y]
    (π : DetCommProtocol X Y α) (R : X → Y → α → Prop) (ν : InputDist (X × Y)) : ℝ := by
  classical
  exact ν.expect fun p => if R p.1 p.2 (π.eval p.1 p.2) then 0 else 1

/-- Worst-case public-coin randomized communication complexity predicate `R_ε^{cc}(F) ≤ c`. -/
def HasRandCCCost {X Y α : Type} (F : X → Y → α) (ε : ℝ) (c : Nat) : Prop :=
  ∃ P : RandCommProtocol X Y α, P.cost ≤ c ∧ ∀ x y, P.fnErrProb F x y ≤ ε

/-- Distributional communication complexity predicate `D_{ν, ε}^{cc}(F) ≤ c`. -/
def HasDistCCCost {X Y α : Type} [Fintype X] [Fintype Y] (F : X → Y → α)
    (ν : InputDist (X × Y)) (ε : ℝ) (c : Nat) : Prop :=
  ∃ π : DetCommProtocol X Y α, π.ccCost ≤ c ∧ detCommDistErr π F ν ≤ ε

/-- Worst-case randomized communication complexity predicate `R_ε^{cc}(R) ≤ c` for relations. -/
def HasRandRelCCCost {X Y α : Type} (R : X → Y → α → Prop) (ε : ℝ) (c : Nat) : Prop :=
  ∃ P : RandCommProtocol X Y α, P.cost ≤ c ∧ ∀ x y, P.relErrProb R x y ≤ ε

/-- Distributional communication complexity predicate `D_{ν, ε}^{cc}(R) ≤ c` for relations. -/
def HasDistRelCCCost {X Y α : Type} [Fintype X] [Fintype Y] (R : X → Y → α → Prop)
    (ν : InputDist (X × Y)) (ε : ℝ) (c : Nat) : Prop :=
  ∃ π : DetCommProtocol X Y α, π.ccCost ≤ c ∧ detCommRelDistErr π R ν ≤ ε

/-- Convert a uniform-seed `PNP.GoosPitassiCBSLiftingEngine.RandProtocol` into a
`RandCommProtocol` with identical worst-case cost and error probability. -/
noncomputable def randProtocolToRandComm {X Y α : Type} (P : RandProtocol X Y α) :
    RandCommProtocol X Y α where
  entries := (Finset.univ : Finset P.Seed).toList.map fun s =>
    ((Fintype.card P.Seed : ℝ)⁻¹, P.run s)
  nonneg := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [List.map_map]
    change ((Finset.univ : Finset P.Seed).toList.map fun _ => (Fintype.card P.Seed : ℝ)⁻¹).sum = 1
    rw [list_sum_eq_finset_sum_toList]
    have hpos : (Fintype.card P.Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]

/-- `randProtocolToRandComm` preserves worst-case communication cost and error bounds. -/
theorem randProtocolToRandComm_spec {X Y α : Type} (P : RandProtocol X Y α)
    (R : X → Y → α → Prop) {ε : ℝ} (herr : P.ErrLe R ε) :
    (randProtocolToRandComm P).cost ≤ P.cost ∧
    ∀ x y, (randProtocolToRandComm P).relErrProb R x y ≤ ε := by
  classical
  refine ⟨RandCommProtocol.cost_le_of_all _ _ fun e he => ?_, fun x y => ?_⟩
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
    exact P.ccCost_le_cost s
  · dsimp only [RandCommProtocol.relErrProb, randProtocolToRandComm, FinDist.expect]
    rw [List.map_map]
    change ((Finset.univ : Finset P.Seed).toList.map fun s =>
      (Fintype.card P.Seed : ℝ)⁻¹ * if R x y ((P.run s).eval x y) then 0 else 1).sum ≤ ε
    rw [list_sum_eq_finset_sum_toList, ← Finset.mul_sum]
    have hcnt : (∑ s : P.Seed, if R x y ((P.run s).eval x y) then (0 : ℝ) else 1) =
        (P.count (fun o => ¬ R x y o) x y : ℝ) := by
      dsimp only [RandProtocol.count]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : R x y ((P.run s).eval x y) <;> simp [h]
    rw [hcnt]
    have hcard : (0 : ℝ) < (Fintype.card P.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [inv_mul_eq_div, div_le_iff₀ hcard]
    exact herr x y

/-- **Yao's Communication Minimax Principle (Relations, `minimax_randRelCC_iff_distRelCC`):**
For finite nonempty input domains `X, Y` and nonempty output type `α`, a search relation `R`
satisfies `HasRandRelCCCost R ε c` if and only if every input distribution `ν` on `X × Y`
satisfies `HasDistRelCCCost R ν ε c`. -/
theorem minimax_randRelCC_iff_distRelCC {X Y α : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [Nonempty α]
    (R : X → Y → α → Prop) (ε : ℝ) (c : Nat) :
    HasRandRelCCCost R ε c ↔ ∀ ν : InputDist (X × Y), HasDistRelCCCost R ν ε c := by
  classical
  let Strat := {π : DetCommProtocol X Y α // π.ccCost ≤ c}
  have : Nonempty Strat := ⟨⟨.leaf (Classical.arbitrary α), Nat.zero_le c⟩⟩
  let cost : Strat → X × Y → ℝ := fun π p => if R p.1 p.2 (π.val.eval p.1 p.2) then 0 else 1
  have hfin : (Set.range cost).Finite := finite_range_bool_cost cost fun π p => by
    dsimp only [cost]; split <;> simp
  have hmin := finite_yao_minimax cost hfin ε
  constructor
  · rintro ⟨P, hcost, herr⟩ ν
    let liftP : FinDist Strat :=
      { entries := P.entries.attach.map fun ⟨e, he⟩ =>
          (e.1, ⟨e.2, Nat.le_trans (P.ccCost_le_cost e he) hcost⟩)
        nonneg := by
          intro e he
          obtain ⟨⟨e₀, he₀⟩, _, rfl⟩ := List.mem_map.mp he
          exact P.nonneg e₀ he₀
        sum_one := by
          rw [List.map_map]
          have h1 : (P.entries.attach.map (Prod.fst ∘ fun x =>
              (x.1.1, (⟨x.1.2, Nat.le_trans (P.ccCost_le_cost x.1 x.2) hcost⟩ : Strat)))) =
              P.entries.map Prod.fst := map_attach_val_comp P.entries Prod.fst
          rw [h1]
          exact P.sum_one }
    have hlift_exp : ∀ p : X × Y, liftP.expect (fun σ => cost σ p) = P.relErrProb R p.1 p.2 := by
      intro p
      dsimp only [FinDist.expect, RandCommProtocol.relErrProb, liftP, cost]
      rw [List.map_map]
      congr 1
      exact map_attach_val_comp P.entries
        (fun e => e.1 * if R p.1 p.2 (e.2.eval p.1 p.2) then (0 : ℝ) else 1)
    obtain ⟨σ, hσ⟩ := hmin.mp ⟨liftP, fun p => by rw [hlift_exp p]; exact herr p.1 p.2⟩ ν
    exact ⟨σ.val, σ.property, hσ⟩
  · intro hdist
    obtain ⟨D, hD⟩ := hmin.mpr fun ν => by
      obtain ⟨π, hcost, herr⟩ := hdist ν
      exact ⟨⟨π, hcost⟩, herr⟩
    let P : RandCommProtocol X Y α := D.map Subtype.val
    refine ⟨P, ?_, fun x y => ?_⟩
    · refine RandCommProtocol.cost_le_of_all P c fun e he => ?_
      obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
      exact e₀.2.property
    · dsimp only [RandCommProtocol.relErrProb, P]
      rw [FinDist.expect_map]
      exact hD (x, y)

/-- **Yao's Communication Minimax Principle (Functions, `minimax_randCC_iff_distCC`):**
For finite nonempty `X, Y` and nonempty `α`, `HasRandCCCost F ε c` holds if and only if
`HasDistCCCost F ν ε c` holds for every distribution `ν` on `X × Y`. -/
theorem minimax_randCC_iff_distCC {X Y α : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [Nonempty α]
    (F : X → Y → α) (ε : ℝ) (c : Nat) :
    HasRandCCCost F ε c ↔ ∀ ν : InputDist (X × Y), HasDistCCCost F ν ε c := by
  classical
  let R : X → Y → α → Prop := fun x y o => o = F x y
  exact minimax_randRelCC_iff_distRelCC R ε c

/-! ### Exact Randomized Lifting Upper Bound -/

/-- Lift a randomized decision tree `T : RandDT n α` through `Ind_m^n` into a public-coin
randomized communication protocol `liftRandDT m hm T`. -/
def liftRandDT {n : Nat} {α : Type} (m : Nat) (hm : 0 < m) (T : RandDT n α) :
    RandCommProtocol (XDom n m) (YDom n m) α :=
  T.map (liftQueryDT m hm)

/-- **Exact Randomized Query-to-Communication Lifting Upper Bound (Functions):**
`R_ε^{cc}(f ∘ Ind_m^n) ≤ R_ε^{dt}(f) · (⌈log₂ m⌉ + 1) ≤ R_ε^{dt}(f) · (⌊log₂ m⌋ + 2)`. -/
theorem randCC_lifting_upper_bound {n m d : Nat} {α : Type} {ε : ℝ} (hm : 0 < m)
    {f : Assignment n → α} (hdt : HasRandDTDepth f ε d) :
    HasRandCCCost (liftedFn f m) ε (d * (Nat.clog 2 m + 1)) ∧
    HasRandCCCost (liftedFn f m) ε (d * (Nat.log 2 m + 2)) := by
  classical
  obtain ⟨T, hTdep, hTerr⟩ := hdt
  let P := liftRandDT m hm T
  have hcost1 : P.cost ≤ d * (Nat.clog 2 m + 1) := by
    refine RandCommProtocol.cost_le_of_all P _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact Nat.le_trans (liftQueryDT_ccCost_le_clog m hm e₀.2)
      (Nat.mul_le_mul_right _ (Nat.le_trans (T.dtDepth_le_depth e₀ he₀) hTdep))
  have hcost2 : P.cost ≤ d * (Nat.log 2 m + 2) := by
    refine RandCommProtocol.cost_le_of_all P _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact Nat.le_trans (liftQueryDT_ccCost_le m hm e₀.2)
      (Nat.mul_le_mul_right _ (Nat.le_trans (T.dtDepth_le_depth e₀ he₀) hTdep))
  have herr : ∀ x y, P.fnErrProb (liftedFn f m) x y ≤ ε := fun x y => by
    dsimp only [RandCommProtocol.fnErrProb, P, liftRandDT]
    rw [FinDist.expect_map]
    refine le_trans (le_of_eq ?_) (hTerr (indAssign x y))
    dsimp only [RandDT.fnErrProb]
    refine T.expect_congr fun e _ => ?_
    dsimp only [liftedFn]
    rw [liftQueryDT_eval]
    by_cases h : e.2.eval (indAssign x y) = f (indAssign x y) <;> simp [h]
  exact ⟨⟨P, hcost1, herr⟩, ⟨P, hcost2, herr⟩⟩

/-- **Exact Randomized Query-to-Communication Lifting Upper Bound (Search Relations):**
`R_ε^{cc}(R ∘ Ind_m^n) ≤ R_ε^{dt}(R) · (⌈log₂ m⌉ + 1) ≤ R_ε^{dt}(R) · (⌊log₂ m⌋ + 2)`. -/
theorem randRelCC_lifting_upper_bound {n m d : Nat} {α : Type} {ε : ℝ} (hm : 0 < m)
    {R : Assignment n → α → Prop} (hdt : HasRandRelDTDepth R ε d) :
    HasRandRelCCCost (liftedRel R m) ε (d * (Nat.clog 2 m + 1)) ∧
    HasRandRelCCCost (liftedRel R m) ε (d * (Nat.log 2 m + 2)) := by
  classical
  obtain ⟨T, hTdep, hTerr⟩ := hdt
  let P := liftRandDT m hm T
  have hcost1 : P.cost ≤ d * (Nat.clog 2 m + 1) := by
    refine RandCommProtocol.cost_le_of_all P _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact Nat.le_trans (liftQueryDT_ccCost_le_clog m hm e₀.2)
      (Nat.mul_le_mul_right _ (Nat.le_trans (T.dtDepth_le_depth e₀ he₀) hTdep))
  have hcost2 : P.cost ≤ d * (Nat.log 2 m + 2) := by
    refine RandCommProtocol.cost_le_of_all P _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact Nat.le_trans (liftQueryDT_ccCost_le m hm e₀.2)
      (Nat.mul_le_mul_right _ (Nat.le_trans (T.dtDepth_le_depth e₀ he₀) hTdep))
  have herr : ∀ x y, P.relErrProb (liftedRel R m) x y ≤ ε := fun x y => by
    dsimp only [RandCommProtocol.relErrProb, P, liftRandDT]
    rw [FinDist.expect_map]
    refine le_trans (le_of_eq ?_) (hTerr (indAssign x y))
    dsimp only [RandDT.relErrProb]
    refine T.expect_congr fun e _ => ?_
    dsimp only [liftedRel]
    rw [liftQueryDT_eval]
    by_cases h : R (indAssign x y) (e.2.eval (indAssign x y)) <;> simp [h]
  exact ⟨⟨P, hcost1, herr⟩, ⟨P, hcost2, herr⟩⟩

/-! ### Partition-into-Rectangles Error Identity & Uniform-Preimage Lifted Distribution -/

/-- Extract the disjoint leaf rectangles `(A × B, val)` of any deterministic communication
protocol `π : DetCommProtocol X Y α`. -/
def detCommLeafRects {X Y α : Type} : DetCommProtocol X Y α → List (MonoRect X Y α)
  | .leaf a => [⟨fun _ => true, fun _ => true, a⟩]
  | .alice f l r =>
      (detCommLeafRects l).map (fun rc => ⟨fun x => rc.A x && !f x, rc.B, rc.val⟩) ++
      (detCommLeafRects r).map (fun rc => ⟨fun x => rc.A x && f x, rc.B, rc.val⟩)
  | .bob g l r =>
      (detCommLeafRects l).map (fun rc => ⟨rc.A, fun y => rc.B y && !g y, rc.val⟩) ++
      (detCommLeafRects r).map (fun rc => ⟨rc.A, fun y => rc.B y && g y, rc.val⟩)

/-- Number of leaf rectangles equals `π.leafCount ≤ 2 ^ π.ccCost`. -/
theorem detCommLeafRects_length {X Y α : Type} (π : DetCommProtocol X Y α) :
    (detCommLeafRects π).length = π.leafCount ∧ (detCommLeafRects π).length ≤ 2 ^ π.ccCost := by
  have heq : (detCommLeafRects π).length = π.leafCount := by
    induction π with
    | leaf _ => rfl
    | alice _ l r ihL ihR =>
        simp [detCommLeafRects, DetCommProtocol.leafCount, ihL, ihR]
    | bob _ l r ihL ihR =>
        simp [detCommLeafRects, DetCommProtocol.leafCount, ihL, ihR]
  exact ⟨heq, heq ▸ π.leafCount_le_two_pow_ccCost⟩

private theorem detCommLeafRects_point_sum {X Y α : Type} [DecidableEq α]
    (π : DetCommProtocol X Y α) (F : X → Y → α) (x : X) (y : Y) :
    ((detCommLeafRects π).map fun rc =>
      if rc.mem x y then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum =
      if π.eval x y = F x y then 0 else 1 := by
  induction π with
  | leaf a =>
      simp only [detCommLeafRects, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, MonoRect.mem, Bool.and_self, ↓reduceIte, DetCommProtocol.eval]
      by_cases h : a = F x y <;> simp [h]
  | alice f l r ihL ihR =>
      dsimp only [detCommLeafRects, DetCommProtocol.eval]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      by_cases hfx : f x = true
      · have hL : ((detCommLeafRects l).map fun rc =>
            if (⟨fun x' => rc.A x' && !f x', rc.B, rc.val⟩ : MonoRect X Y α).mem x y
            then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum = 0 := by
          have hz : ∀ L : List (MonoRect X Y α),
              (L.map fun rc => if (⟨fun x' => rc.A x' && !f x', rc.B, rc.val⟩ :
                MonoRect X Y α).mem x y then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum =
                0 := by
            intro L
            induction L with
            | nil => simp
            | cons rc rest ih => simp [MonoRect.mem, hfx, ih]
          exact hz _
        have hR : ((detCommLeafRects r).map fun rc =>
            if (⟨fun x' => rc.A x' && f x', rc.B, rc.val⟩ : MonoRect X Y α).mem x y
            then (if rc.val = F x y then (0 : ℝ) else 1) else 0) =
            (detCommLeafRects r).map fun rc =>
              if rc.mem x y then (if rc.val = F x y then (0 : ℝ) else 1) else 0 :=
          List.map_congr_left fun rc _ => by simp [MonoRect.mem, hfx]
        change ((detCommLeafRects l).map fun rc =>
          if (⟨fun x' => rc.A x' && !f x', rc.B, rc.val⟩ : MonoRect X Y α).mem x y
          then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum +
          ((detCommLeafRects r).map fun rc =>
          if (⟨fun x' => rc.A x' && f x', rc.B, rc.val⟩ : MonoRect X Y α).mem x y
          then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum = _
        rw [hL, hR, zero_add, ihR]
        simp [hfx]
      · have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
        have hL : ((detCommLeafRects l).map fun rc =>
            if (⟨fun x' => rc.A x' && !f x', rc.B, rc.val⟩ : MonoRect X Y α).mem x y
            then (if rc.val = F x y then (0 : ℝ) else 1) else 0) =
            (detCommLeafRects l).map fun rc =>
              if rc.mem x y then (if rc.val = F x y then (0 : ℝ) else 1) else 0 :=
          List.map_congr_left fun rc _ => by simp [MonoRect.mem, hfx']
        have hR : ((detCommLeafRects r).map fun rc =>
            if (⟨fun x' => rc.A x' && f x', rc.B, rc.val⟩ : MonoRect X Y α).mem x y
            then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum = 0 := by
          have hz : ∀ L : List (MonoRect X Y α),
              (L.map fun rc => if (⟨fun x' => rc.A x' && f x', rc.B, rc.val⟩ :
                MonoRect X Y α).mem x y then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum =
                0 := by
            intro L
            induction L with
            | nil => simp
            | cons rc rest ih => simp [MonoRect.mem, hfx', ih]
          exact hz _
        change ((detCommLeafRects l).map fun rc =>
          if (⟨fun x' => rc.A x' && !f x', rc.B, rc.val⟩ : MonoRect X Y α).mem x y
          then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum +
          ((detCommLeafRects r).map fun rc =>
          if (⟨fun x' => rc.A x' && f x', rc.B, rc.val⟩ : MonoRect X Y α).mem x y
          then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum = _
        rw [hL, hR, add_zero, ihL]
        simp [hfx']
  | bob g l r ihL ihR =>
      dsimp only [detCommLeafRects, DetCommProtocol.eval]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      by_cases hgy : g y = true
      · have hL : ((detCommLeafRects l).map fun rc =>
            if (⟨rc.A, fun y' => rc.B y' && !g y', rc.val⟩ : MonoRect X Y α).mem x y
            then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum = 0 := by
          have hz : ∀ L : List (MonoRect X Y α),
              (L.map fun rc => if (⟨rc.A, fun y' => rc.B y' && !g y', rc.val⟩ :
                MonoRect X Y α).mem x y then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum =
                0 := by
            intro L
            induction L with
            | nil => simp
            | cons rc rest ih => simp [MonoRect.mem, hgy, ih]
          exact hz _
        have hR : ((detCommLeafRects r).map fun rc =>
            if (⟨rc.A, fun y' => rc.B y' && g y', rc.val⟩ : MonoRect X Y α).mem x y
            then (if rc.val = F x y then (0 : ℝ) else 1) else 0) =
            (detCommLeafRects r).map fun rc =>
              if rc.mem x y then (if rc.val = F x y then (0 : ℝ) else 1) else 0 :=
          List.map_congr_left fun rc _ => by simp [MonoRect.mem, hgy]
        change ((detCommLeafRects l).map fun rc =>
          if (⟨rc.A, fun y' => rc.B y' && !g y', rc.val⟩ : MonoRect X Y α).mem x y
          then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum +
          ((detCommLeafRects r).map fun rc =>
          if (⟨rc.A, fun y' => rc.B y' && g y', rc.val⟩ : MonoRect X Y α).mem x y
          then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum = _
        rw [hL, hR, zero_add, ihR]
        simp [hgy]
      · have hgy' : g y = false := Bool.eq_false_iff.mpr hgy
        have hL : ((detCommLeafRects l).map fun rc =>
            if (⟨rc.A, fun y' => rc.B y' && !g y', rc.val⟩ : MonoRect X Y α).mem x y
            then (if rc.val = F x y then (0 : ℝ) else 1) else 0) =
            (detCommLeafRects l).map fun rc =>
              if rc.mem x y then (if rc.val = F x y then (0 : ℝ) else 1) else 0 :=
          List.map_congr_left fun rc _ => by simp [MonoRect.mem, hgy']
        have hR : ((detCommLeafRects r).map fun rc =>
            if (⟨rc.A, fun y' => rc.B y' && g y', rc.val⟩ : MonoRect X Y α).mem x y
            then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum = 0 := by
          have hz : ∀ L : List (MonoRect X Y α),
              (L.map fun rc => if (⟨rc.A, fun y' => rc.B y' && g y', rc.val⟩ :
                MonoRect X Y α).mem x y then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum =
                0 := by
            intro L
            induction L with
            | nil => simp
            | cons rc rest ih => simp [MonoRect.mem, hgy', ih]
          exact hz _
        change ((detCommLeafRects l).map fun rc =>
          if (⟨rc.A, fun y' => rc.B y' && !g y', rc.val⟩ : MonoRect X Y α).mem x y
          then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum +
          ((detCommLeafRects r).map fun rc =>
          if (⟨rc.A, fun y' => rc.B y' && g y', rc.val⟩ : MonoRect X Y α).mem x y
          then (if rc.val = F x y then (0 : ℝ) else 1) else 0).sum = _
        rw [hL, hR, add_zero, ihL]
        simp [hgy']

/-- **Partition-into-Rectangles Distributional Error Identity (`detComm_dist_rectPartition_err`):**
For any deterministic protocol `π` and input distribution `ν` on `X × Y`, the distributional
error `detCommDistErr π F ν` equals the sum over the `≤ 2 ^ π.ccCost` disjoint leaf rectangles
`rc ∈ detCommLeafRects π` of the `ν`-mass of misclassified inputs inside `rc`. -/
theorem detComm_dist_rectPartition_err {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α]
    (π : DetCommProtocol X Y α) (F : X → Y → α) (ν : InputDist (X × Y)) :
    detCommDistErr π F ν =
      ((detCommLeafRects π).map fun rc =>
        ∑ p : X × Y, if rc.mem p.1 p.2 then
          (if rc.val = F p.1 p.2 then 0 else ν.prob p) else 0).sum := by
  classical
  dsimp only [detCommDistErr, InputDist.expect]
  have hswap : ∀ (L : List (MonoRect X Y α)),
      (L.map fun rc => ∑ p : X × Y, if rc.mem p.1 p.2 then
          (if rc.val = F p.1 p.2 then (0 : ℝ) else ν.prob p) else 0).sum =
      ∑ p : X × Y, ν.prob p * (L.map fun rc =>
          if rc.mem p.1 p.2 then (if rc.val = F p.1 p.2 then (0 : ℝ) else 1) else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons rc rest ih =>
        simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        cases rc.mem p.1 p.2 <;> by_cases h : rc.val = F p.1 p.2 <;> simp [h]
  rw [hswap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [detCommLeafRects_point_sum]
  congr 1
  by_cases h : π.eval p.1 p.2 = F p.1 p.2 <;> simp [h]

/-- Patch `y : YDom n m` at each coordinate `v : Fin n` on slot `x v` so that
`indAssign x (patchY x y z) = z`. -/
def patchY {n m : Nat} (x : XDom n m) (y : YDom n m) (z : Assignment n) : YDom n m :=
  fun v a => if a = x v then z v else y v a

/-- `patchY x y z` always realizes outer assignment `z` under `indAssign`. -/
theorem indAssign_patchY {n m : Nat} (x : XDom n m) (y : YDom n m) (z : Assignment n) :
    indAssign x (patchY x y z) = z := by
  funext v
  simp [indAssign, indexGadget, patchY]

/-- Exact preimage fiber cardinality: for every `z : Assignment n` and `0 < m`, the set
`{(x, y) ∈ XDom n m × YDom n m : indAssign x y = z}` has size `m ^ n * 2 ^ (n * (m - 1))`,
independent of `z`. -/
theorem card_indAssign_fiber {n m : Nat} (_hm : 0 < m) (z : Assignment n) :
    (Finset.univ.filter fun p : XDom n m × YDom n m => indAssign p.1 p.2 = z).card =
      m ^ n * 2 ^ (n * (m - 1)) := by
  classical
  have hfib_x : ∀ x : XDom n m,
      (Finset.univ.filter fun y : YDom n m => indAssign x y = z).card = 2 ^ (n * (m - 1)) := by
    intro x
    let e : {y : YDom n m // indAssign x y = z} ≃
        ((v : Fin n) → {a : Fin m // a ≠ x v} → Bool) :=
      { toFun := fun y v a => y.val v a.val
        invFun := fun g =>
          ⟨fun v a => if h : a = x v then z v else g v ⟨a, h⟩, by
            funext v; simp [indAssign, indexGadget]⟩
        left_inv := fun y => by
          apply Subtype.ext
          funext v a
          by_cases h : a = x v
          · subst h
            have hy := congrFun y.property v
            simpa [indAssign, indexGadget] using hy.symm
          · simp [h]
        right_inv := fun g => by
          funext v a
          simp [a.property] }
    have hcard_eq : (Finset.univ.filter fun y : YDom n m => indAssign x y = z).card =
        Fintype.card {y : YDom n m // indAssign x y = z} := by
      rw [Fintype.card_subtype]
    rw [hcard_eq, Fintype.card_congr e, Fintype.card_pi]
    have hinner : ∀ v : Fin n, Fintype.card ({a : Fin m // a ≠ x v} → Bool) = 2 ^ (m - 1) := by
      intro v
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin]
      have huniq : Fintype.card {a : Fin m // a = x v} = 1 := Fintype.card_unique
      rw [huniq]
    simp only [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      Nat.mul_comm]
  have hprod : (Finset.univ.filter fun p : XDom n m × YDom n m => indAssign p.1 p.2 = z).card =
      ∑ x : XDom n m, (Finset.univ.filter fun y : YDom n m => indAssign x y = z).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [hprod]
  simp only [hfib_x, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul]

/-- Uniform-preimage lifted distribution `ν_μ` on `XDom n m × YDom n m`: samples `z ~ μ` and
then `(x, y)` uniformly conditioned on `indAssign x y = z`. -/
noncomputable def liftedInputDist {n m : Nat} (hm : 0 < m) (μ : InputDist (Assignment n)) :
    InputDist (XDom n m × YDom n m) where
  prob := fun p => μ.prob (indAssign p.1 p.2) / ((m ^ n * 2 ^ (n * (m - 1)) : Nat) : ℝ)
  nonneg := fun p => div_nonneg (μ.nonneg _) (Nat.cast_nonneg _)
  sum_one := by
    classical
    have hpos : ((m ^ n * 2 ^ (n * (m - 1)) : Nat) : ℝ) ≠ 0 := by
      have : 0 < m ^ n * 2 ^ (n * (m - 1)) :=
        Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos (by decide))
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Assignment n)))
      (g := fun p : XDom n m × YDom n m => indAssign p.1 p.2)
      (f := fun p : XDom n m × YDom n m =>
        μ.prob (indAssign p.1 p.2) / ((m ^ n * 2 ^ (n * (m - 1)) : Nat) : ℝ))
      (fun _ _ => Finset.mem_univ _)
    rw [← hpart]
    have hfib : ∀ z : Assignment n,
        ∑ p ∈ Finset.univ.filter (fun p : XDom n m × YDom n m => indAssign p.1 p.2 = z),
          μ.prob (indAssign p.1 p.2) / ((m ^ n * 2 ^ (n * (m - 1)) : Nat) : ℝ) = μ.prob z := by
      intro z
      have hcongr : ∑ p ∈ Finset.univ.filter (fun p : XDom n m × YDom n m => indAssign p.1 p.2 = z),
          μ.prob (indAssign p.1 p.2) / ((m ^ n * 2 ^ (n * (m - 1)) : Nat) : ℝ) =
          ∑ _p ∈ Finset.univ.filter (fun p : XDom n m × YDom n m => indAssign p.1 p.2 = z),
            μ.prob z / ((m ^ n * 2 ^ (n * (m - 1)) : Nat) : ℝ) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_indAssign_fiber hm z]
      field_simp [hpos]
    simp only [hfib]
    exact μ.sum_one

/-- Uniform-preimage fiber expectation of an observable `g : XDom n m → YDom n m → ℝ` conditioned
on `indAssign x y = z`. -/
noncomputable def unifFiberExpect {n m : Nat} (g : XDom n m → YDom n m → ℝ)
    (z : Assignment n) : ℝ := by
  classical
  exact (∑ p ∈ Finset.univ.filter (fun p : XDom n m × YDom n m => indAssign p.1 p.2 = z),
    g p.1 p.2) / ((m ^ n * 2 ^ (n * (m - 1)) : Nat) : ℝ)

/-- Exact disintegration of `liftedInputDist`: expectation under `ν_μ` equals `μ`-expectation
of the uniform-fiber expectation `unifFiberExpect`. -/
theorem liftedInputDist_expect_eq {n m : Nat} (hm : 0 < m) (μ : InputDist (Assignment n))
    (g : XDom n m → YDom n m → ℝ) :
    (liftedInputDist hm μ).expect (fun p => g p.1 p.2) =
      μ.expect (unifFiberExpect g) := by
  classical
  dsimp only [InputDist.expect, liftedInputDist, unifFiberExpect]
  have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Assignment n)))
    (g := fun p : XDom n m × YDom n m => indAssign p.1 p.2)
    (f := fun p : XDom n m × YDom n m =>
      (μ.prob (indAssign p.1 p.2) / ((m ^ n * 2 ^ (n * (m - 1)) : Nat) : ℝ)) * g p.1 p.2)
    (fun _ _ => Finset.mem_univ _)
  rw [← hpart]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hcongr : ∑ p ∈ Finset.univ.filter (fun p : XDom n m × YDom n m => indAssign p.1 p.2 = z),
      (μ.prob (indAssign p.1 p.2) / ((m ^ n * 2 ^ (n * (m - 1)) : Nat) : ℝ)) * g p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : XDom n m × YDom n m => indAssign p.1 p.2 = z),
        (μ.prob z / ((m ^ n * 2 ^ (n * (m - 1)) : Nat) : ℝ)) * g p.1 p.2 :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, ← Finset.mul_sum]
  ring

/-- `patchY` reparametrization identity: averaging `g x (patchY x y z)` uniformly over all
`(x, y) ∈ XDom n m × YDom n m` equals `unifFiberExpect g z` identically. -/
theorem unifFiberExpect_eq_patchY_avg {n m : Nat} (hm : 0 < m)
    (g : XDom n m → YDom n m → ℝ) (z : Assignment n) :
    unifFiberExpect g z =
      (∑ x : XDom n m, ∑ y : YDom n m, g x (patchY x y z)) /
        ((Fintype.card (XDom n m) * Fintype.card (YDom n m) : Nat) : ℝ) := by
  classical
  have hinner : ∀ x : XDom n m,
      ∑ y : YDom n m, g x (patchY x y z) =
        ((2 ^ n : Nat) : ℝ) *
          ∑ y ∈ Finset.univ.filter (fun y : YDom n m => indAssign x y = z), g x y := by
    intro x
    have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (YDom n m)))
      (t := Finset.univ.filter (fun y : YDom n m => indAssign x y = z))
      (g := fun y => patchY x y z)
      (f := fun y => g x (patchY x y z))
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, indAssign_patchY x y z⟩)
    rw [← hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₀ hy₀ => ?_
    have hy₀_eq : indAssign x y₀ = z := (Finset.mem_filter.mp hy₀).2
    have hcongr : ∑ y ∈ Finset.univ.filter (fun y : YDom n m => patchY x y z = y₀),
        g x (patchY x y z) =
        ∑ _y ∈ Finset.univ.filter (fun y : YDom n m => patchY x y z = y₀), g x y₀ :=
      Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Biject `{y | patchY x y z = y₀}` with `Fin n → Bool` (the overwritten bits `y v (x v)`).
    let e : {y : YDom n m // patchY x y z = y₀} ≃ (Fin n → Bool) :=
      { toFun := fun y v => y.val v (x v)
        invFun := fun b =>
          ⟨fun v a => if a = x v then b v else y₀ v a, by
            funext v a
            dsimp only [patchY]
            by_cases h : a = x v
            · subst h
              have hy := congrFun hy₀_eq v
              simpa [indAssign, indexGadget] using hy.symm
            · simp [h]⟩
        left_inv := fun y => by
          apply Subtype.ext
          funext v a
          by_cases h : a = x v
          · subst h; simp
          · simp only [h, ↓reduceIte]
            have hp := congrFun (congrFun y.property v) a
            simpa [patchY, h] using hp.symm
        right_inv := fun b => by funext v; simp }
    have hcard : (Finset.univ.filter fun y : YDom n m => patchY x y z = y₀).card = 2 ^ n := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    rw [hcard]
  have hsum : ∑ x : XDom n m, ∑ y : YDom n m, g x (patchY x y z) =
      ((2 ^ n : Nat) : ℝ) *
        ∑ p ∈ Finset.univ.filter (fun p : XDom n m × YDom n m => indAssign p.1 p.2 = z),
          g p.1 p.2 := by
    simp only [hinner, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter]
  have hdenom : Fintype.card (XDom n m) * Fintype.card (YDom n m) =
      2 ^ n * (m ^ n * 2 ^ (n * (m - 1))) := by
    have hX : Fintype.card (XDom n m) = m ^ n := by
      simp [XDom, Fintype.card_fun, Fintype.card_fin]
    have hY : Fintype.card (YDom n m) = 2 ^ (n * m) := by
      dsimp only [YDom]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
        ← pow_mul, Nat.mul_comm]
    rw [hX, hY]
    have hexp : n + n * (m - 1) = n * m := by
      have h1 : m = 1 + (m - 1) := by omega
      conv_rhs => rw [h1, Nat.mul_add, Nat.mul_one]
    calc m ^ n * 2 ^ (n * m)
        = m ^ n * (2 ^ n * 2 ^ (n * (m - 1))) := by rw [← Nat.pow_add, hexp]
      _ = 2 ^ n * (m ^ n * 2 ^ (n * (m - 1))) := by ac_rfl
  dsimp only [unifFiberExpect]
  rw [hsum, hdenom, Nat.cast_mul (2 ^ n)]
  have h2n : ((2 ^ n : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  rw [mul_div_mul_left _ _ h2n]


section GeneralizedMomentEngine

open PNP.TreeCPDensityCore (list_nodup_len_le_of_sub card_xFixed_le yFiber yFiber_nodup
  yFiber_length_pos xAgree MDense listSublists listSublists_nodup_sub bernoulli_upper
  natSum natSum_append natSum_le_natSum natSum_mul_left natSum_const natSum_swap
  iSum iProd iSum_add iSum_sub iSum_mul_left iSum_mul_right iSum_congr iSum_le_iSum
  iSum_const iSum_swap iSum_filter_indicator iSum_ofNat
  TaggedX yAgreeTriples mergeKeys overlapCount totColl mergeKeys_nodup
  mem_mergeKeys_iff mergeKeys_length_add_overlap iSum_prodW_abs_le
  allTuples allTuples_sum_prod)
open PNP.TreeCPVsDAGCP (HasIsolated iSum_prodW_eq_zero_of_hasIsolated
  two_totColl_ge_of_not_isolated pow_overlap_le_sublists)

/-! ## Section 6: Generalized Pure-Integer `r`-th Moment & Deviation Engine -/

private theorem natSum_congr_gen {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : natSum l f = natSum l g := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      change f y + natSum ys f = g y + natSum ys g
      rw [h y List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem y hz))]

private theorem natSum_map_gen {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    natSum (l.map g) f = natSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      change f (g y) + natSum (ys.map g) f = f (g y) + natSum ys (fun x => f (g x))
      rw [ih]

private theorem listSublists_len_le_gen {α : Type} :
    ∀ (L S : List α), S ∈ listSublists L → S.length ≤ L.length
  | [], S, hS => by
      rcases List.mem_singleton.mp hS with rfl; exact Nat.le_refl 0
  | x :: xs, S, hS => by
      dsimp only [listSublists] at hS
      rcases List.mem_append.mp hS with h1 | h2
      · have := listSublists_len_le_gen xs S h1
        simp only [List.length_cons]; omega
      · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp h2
        have := listSublists_len_le_gen xs T hT
        simp only [List.length_cons]; omega

private theorem listSublists_head_nil_gen {α : Type} :
    ∀ L : List α, ∃ rest : List (List α), listSublists L = [] :: rest
  | [] => ⟨[], rfl⟩
  | x :: xs => by
      obtain ⟨rest, hrest⟩ := listSublists_head_nil_gen xs
      exact ⟨rest ++ (listSublists xs).map (x :: ·), by
        dsimp only [listSublists]; rw [hrest, List.cons_append]⟩

private theorem listSublists_binom_gen {α : Type} (a b : Nat) :
    ∀ L : List α,
      natSum (listSublists L) (fun S => a ^ S.length * b ^ (L.length - S.length)) =
        (b + a) ^ L.length
  | [] => by simp [listSublists, natSum]
  | x :: xs => by
      dsimp only [listSublists]
      rw [natSum_append]
      have h1 : natSum (listSublists xs)
            (fun S => a ^ S.length * b ^ ((x :: xs).length - S.length)) =
          b * natSum (listSublists xs)
            (fun S => a ^ S.length * b ^ (xs.length - S.length)) := by
        rw [← natSum_mul_left]
        refine natSum_congr_gen fun S hS => ?_
        have hle := listSublists_len_le_gen xs S hS
        have hsub : (x :: xs).length - S.length = (xs.length - S.length) + 1 := by
          simp only [List.length_cons]; omega
        rw [hsub, Nat.pow_succ]; ac_rfl
      have h2 : natSum ((listSublists xs).map (x :: ·))
            (fun S => a ^ S.length * b ^ ((x :: xs).length - S.length)) =
          a * natSum (listSublists xs)
            (fun S => a ^ S.length * b ^ (xs.length - S.length)) := by
        rw [← natSum_mul_left, natSum_map_gen]
        refine natSum_congr_gen fun S _ => ?_
        simp only [List.length_cons, Nat.add_sub_add_right, Nat.pow_succ]
        rw [Nat.mul_comm _ a, Nat.mul_assoc]
      rw [h1, h2, listSublists_binom_gen a b xs, ← Nat.add_mul, List.length_cons, Nat.pow_succ,
        Nat.mul_comm]

private theorem natSum_filter_const_gen {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    natSum l (fun x => if p x then c else 0) = (l.filter p).length * c := by
  induction l with
  | nil => simp [natSum]
  | cons x xs ih =>
      simp only [natSum, List.foldr_cons, List.filter_cons] at ih ⊢
      cases p x with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      | true =>
          simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, ih]
          omega

/-- **Generalized Single-Step `M`-Density Overlap Expectation Bound (`oneStep_exp_overlap_gen`):**
Generalizes `PNP.TreeCPVsDAGCP.oneStep_exp_overlap` to arbitrary subset density factor `C_U ≥ 1`
and collision base `Q ≥ 1`: whenever `2 * r * (2 * C_U) * seen.length * Q ≤ M ^ 4`,
`(2 * r) * natSum U (fun u => Q ^ overlapCount seen u.pairs) ≤ (2 * r + 1) * U.length`. -/
theorem oneStep_exp_overlap_gen {N m : Nat} (A : List (XDom N m)) (J : List (Fin N))
    (M r C_U Q : Nat) (U : List (TaggedX N m)) (seen : List (Fin N × Fin m))
    (hM1 : 1 ≤ M) (hr1 : 1 ≤ r) (hCU1 : 1 ≤ C_U)
    (hMd : MDense A J M)
    (hUx_nd : (U.map TaggedX.x).Nodup) (hUx_sub : ∀ u ∈ U, u.x ∈ A)
    (hU_big : A.length ≤ C_U * U.length)
    (hUK : ∀ u ∈ U, u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J)
    (hseen_nd : seen.Nodup)
    (hMbound : 2 * r * (2 * C_U) * seen.length * Q ≤ M ^ 4) :
    (2 * r) * natSum U (fun u => Q ^ overlapCount seen u.pairs) ≤
      (2 * r + 1) * U.length := by
  have hstep1 : natSum U (fun u => Q ^ overlapCount seen u.pairs) ≤
      natSum (listSublists seen) (fun S =>
        (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * Q ^ S.length) := by
    calc natSum U (fun u => Q ^ overlapCount seen u.pairs)
        ≤ natSum U (fun u => natSum (listSublists seen) fun S =>
            if S.all (fun p => decide (p ∈ u.pairs)) then Q ^ S.length else 0) :=
          natSum_le_natSum fun u hu => by
            have hpow := pow_overlap_le_sublists seen u.pairs hseen_nd
              ((hUK u hu).1.map fun _ _ h => (Prod.mk.inj h).1) Q
            refine Nat.le_trans hpow (Nat.le_of_eq (natSum_congr_gen fun S _ => ?_))
            have hall_eq : ∀ L : List (Fin N × Fin m),
                (L.all fun p => @decide (p ∈ u.pairs)
                  (@List.instDecidableMemOfLawfulBEq _ instBEqOfDecidableEq _ p u.pairs)) =
                (L.all fun p => decide (p ∈ u.pairs)) := by
              intro L
              induction L with
              | nil => rfl
              | cons q qs ih =>
                  simp only [List.all_cons, ih]
                  by_cases hq : q ∈ u.pairs <;> simp [hq]
            rw [hall_eq S]
      _ = natSum (listSublists seen) (fun S =>
            natSum U fun u => if S.all (fun p => decide (p ∈ u.pairs)) then Q ^ S.length else 0) :=
          natSum_swap U (listSublists seen) _
      _ ≤ natSum (listSublists seen) (fun S =>
            (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * Q ^ S.length) :=
          natSum_le_natSum fun S _ => by rw [natSum_filter_const_gen]
  obtain ⟨rest, hrest⟩ := listSublists_head_nil_gen seen
  have hrest_sub : ∀ S ∈ rest, S ∈ listSublists seen := fun S hS => by
    rw [hrest]; exact List.mem_cons_of_mem [] hS
  have hS_bound : ∀ S ∈ listSublists seen, S ≠ [] →
      (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * M ^ (4 * S.length) ≤
        C_U * U.length := by
    intro S hS hSne
    let US := U.filter fun u => S.all fun p => decide (p ∈ u.pairs)
    by_cases hUS0 : US.length = 0
    · change US.length * M ^ (4 * S.length) ≤ C_U * U.length
      rw [hUS0, Nat.zero_mul]; exact Nat.zero_le _
    · have hpos : 0 < US.length := Nat.pos_of_ne_zero hUS0
      obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_length_pos hpos
      obtain ⟨hu₀U, hu₀all⟩ := List.mem_filter.mp hu₀
      have hSnd : S.Nodup := (listSublists_nodup_sub seen hseen_nd S hS).1
      let KS := S.map Prod.fst
      have hKS_ne : KS ≠ [] := fun h => by
        have := congrArg List.length h; simp [KS] at this; exact hSne this
      have hKS_len : KS.length = S.length := List.length_map _
      have hKS_sub : ∀ v ∈ KS, v ∈ J := by
        intro v hv
        obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp hv
        have hp_u₀ : p ∈ u₀.pairs := of_decide_eq_true (List.all_eq_true.mp hu₀all p hpS)
        obtain ⟨w, hwK, hweq⟩ := List.mem_map.mp hp_u₀
        have hwv : w = p.1 := congrArg Prod.fst hweq
        rw [← hwv]; exact (hUK u₀ hu₀U).2 w hwK
      have hS_val : ∀ p ∈ S, p.2 = u₀.x p.1 := by
        intro p hpS
        have hp_u₀ : p ∈ u₀.pairs := of_decide_eq_true (List.all_eq_true.mp hu₀all p hpS)
        obtain ⟨w, _, hweq⟩ := List.mem_map.mp hp_u₀
        obtain ⟨h1, h2⟩ := Prod.mk.inj hweq
        rw [← h1, ← h2]
      have hKS_nd : KS.Nodup := by
        have haux : ∀ (L : List (Fin N × Fin m)), L.Nodup →
            (∀ p ∈ L, p.2 = u₀.x p.1) → (L.map Prod.fst).Nodup := by
          intro L
          induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons p ps ih =>
              intro hnd hval
              obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_,
                ih hps_nd (fun q hq => hval q (List.mem_cons_of_mem p hq))⟩
              obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hmem
              have hq2 := hval q (List.mem_cons_of_mem p hq)
              have hp2 := hval p List.mem_cons_self
              have hpq : p = q := Prod.ext hqp.symm (by rw [hp2, hq2, hqp])
              exact hp_not (hpq ▸ hq)
        exact haux S hSnd hS_val
      have hUS_nd : (US.map TaggedX.x).Nodup := hUx_nd.sublist ((List.filter_sublist).map TaggedX.x)
      have hUS_sub : ∀ x ∈ US.map TaggedX.x, x ∈ A.filter (xAgree KS u₀.x) := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        obtain ⟨huU, huall⟩ := List.mem_filter.mp hu
        refine List.mem_filter.mpr ⟨hUx_sub u huU, List.all_eq_true.mpr fun v hv => ?_⟩
        obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp hv
        have hpu : p ∈ u.pairs := of_decide_eq_true (List.all_eq_true.mp huall p hpS)
        obtain ⟨w, _, hweq⟩ := List.mem_map.mp hpu
        obtain ⟨h1, h2⟩ := Prod.mk.inj hweq
        have hux : u.x p.1 = p.2 := by rw [← h1, h2]
        rw [hux, hS_val p hpS]; exact beq_self_eq_true _
      have hlen_le : US.length ≤ (A.filter (xAgree KS u₀.x)).length := by
        have h := list_nodup_len_le_of_sub (US.map TaggedX.x) (A.filter (xAgree KS u₀.x))
          hUS_nd hUS_sub
        rw [List.length_map] at h; exact h
      have hdens := hMd KS hKS_ne hKS_nd hKS_sub u₀.x
      rw [hKS_len] at hdens
      exact Nat.le_trans (Nat.mul_le_mul_right _ hlen_le) (Nat.le_trans hdens hU_big)
  have hMpos : 0 < M ^ (4 * seen.length) := Nat.pow_pos (by omega)
  have hscaled : M ^ (4 * seen.length) * natSum U (fun u => Q ^ overlapCount seen u.pairs) ≤
      M ^ (4 * seen.length) * U.length +
      C_U * U.length * natSum rest (fun S => Q ^ S.length * (M ^ 4) ^ (seen.length - S.length)) := by
    have hmul1 := Nat.mul_le_mul_left (M ^ (4 * seen.length)) hstep1
    rw [hrest] at hmul1
    change M ^ (4 * seen.length) * natSum U (fun u => Q ^ overlapCount seen u.pairs) ≤
      M ^ (4 * seen.length) *
        ((U.filter fun u => ([] : List (Fin N × Fin m)).all fun p => decide (p ∈ u.pairs)).length *
            Q ^ ([] : List (Fin N × Fin m)).length +
          natSum rest fun S =>
            (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * Q ^ S.length) at hmul1
    rw [Nat.mul_add] at hmul1
    have hhead : M ^ (4 * seen.length) *
        ((U.filter fun u => ([] : List (Fin N × Fin m)).all fun p => decide (p ∈ u.pairs)).length *
          Q ^ ([] : List (Fin N × Fin m)).length) = M ^ (4 * seen.length) * U.length := by
      simp
    rw [hhead] at hmul1
    refine Nat.le_trans hmul1 (Nat.add_le_add_left ?_ _)
    rw [← natSum_mul_left, ← natSum_mul_left]
    refine natSum_le_natSum fun S hS => ?_
    have hS_in : S ∈ listSublists seen := hrest_sub S hS
    have hS_le : S.length ≤ seen.length := listSublists_len_le_gen seen S hS_in
    have hM_split : M ^ (4 * seen.length) = M ^ (4 * S.length) * (M ^ 4) ^ (seen.length - S.length) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    by_cases hSnil : S = []
    · subst hSnil
      simp only [List.all_nil, List.filter_true, List.length_nil, Nat.pow_zero, Nat.mul_one,
        Nat.sub_zero, Nat.one_mul, ← Nat.pow_mul]
      calc M ^ (4 * seen.length) * U.length
          = 1 * (U.length * M ^ (4 * seen.length)) := by ac_rfl
        _ ≤ C_U * (U.length * M ^ (4 * seen.length)) := Nat.mul_le_mul_right _ hCU1
        _ = C_U * U.length * M ^ (4 * seen.length) := by ac_rfl
    · have hSb := hS_bound S hS_in hSnil
      rw [hM_split]
      calc M ^ (4 * S.length) * (M ^ 4) ^ (seen.length - S.length) *
            ((U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * Q ^ S.length)
          = ((U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * M ^ (4 * S.length)) *
            (Q ^ S.length * (M ^ 4) ^ (seen.length - S.length)) := by ac_rfl
        _ ≤ (C_U * U.length) * (Q ^ S.length * (M ^ 4) ^ (seen.length - S.length)) :=
            Nat.mul_le_mul_right _ hSb
  have hbinom := listSublists_binom_gen Q (M ^ 4) seen
  rw [hrest] at hbinom
  have hbinom' : (M ^ 4) ^ seen.length +
      natSum rest (fun S => Q ^ S.length * (M ^ 4) ^ (seen.length - S.length)) =
      (M ^ 4 + Q) ^ seen.length := by
    change Q ^ ([] : List (Fin N × Fin m)).length *
        (M ^ 4) ^ (seen.length - ([] : List (Fin N × Fin m)).length) +
      natSum rest (fun S => Q ^ S.length * (M ^ 4) ^ (seen.length - S.length)) =
      (M ^ 4 + Q) ^ seen.length at hbinom
    simpa using hbinom
  have hbern : (M ^ 4 + Q) ^ seen.length ≤
      (M ^ 4) ^ seen.length + 2 * seen.length * Q * (M ^ 4) ^ (seen.length - 1) := by
    refine bernoulli_upper seen.length Q (M ^ 4) ?_
    have h1 : 2 * seen.length * Q ≤ 2 * r * (2 * C_U) * seen.length * Q := by
      have : 1 ≤ r * (2 * C_U) := by nlinarith
      calc 2 * seen.length * Q = 1 * (2 * seen.length * Q) := (Nat.one_mul _).symm
        _ ≤ (r * (2 * C_U)) * (2 * seen.length * Q) := Nat.mul_le_mul_right _ this
        _ = 2 * r * (2 * C_U) * seen.length * Q := by ac_rfl
    exact Nat.le_trans h1 hMbound
  have hrest_le : natSum rest (fun S => Q ^ S.length * (M ^ 4) ^ (seen.length - S.length)) ≤
      2 * seen.length * Q * (M ^ 4) ^ (seen.length - 1) := by omega
  have hMpow_eq : (M ^ 4) ^ seen.length = M ^ (4 * seen.length) := (Nat.pow_mul M 4 seen.length).symm
  have htail : (2 * r) * (C_U * U.length *
      natSum rest (fun S => Q ^ S.length * (M ^ 4) ^ (seen.length - S.length))) ≤
      M ^ (4 * seen.length) * U.length := by
    by_cases hlen0 : seen.length = 0
    · have h0 : natSum rest (fun S => Q ^ S.length * (M ^ 4) ^ (seen.length - S.length)) = 0 := by
        rw [hlen0] at hrest_le ⊢
        simp only [Nat.mul_zero, Nat.zero_mul] at hrest_le
        exact Nat.eq_zero_of_le_zero hrest_le
      rw [h0, Nat.mul_zero, Nat.mul_zero]; exact Nat.zero_le _
    · have hpos : 1 ≤ seen.length := Nat.pos_of_ne_zero hlen0
      have hpow_succ : M ^ (4 * seen.length) = M ^ 4 * (M ^ 4) ^ (seen.length - 1) := by
        have h1 : seen.length = (seen.length - 1) + 1 := by omega
        rw [← hMpow_eq]
        conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_comm]
      calc (2 * r) * (C_U * U.length *
            natSum rest (fun S => Q ^ S.length * (M ^ 4) ^ (seen.length - S.length)))
          ≤ (2 * r) * (C_U * U.length * (2 * seen.length * Q * (M ^ 4) ^ (seen.length - 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest_le)
        _ = (2 * r * (2 * C_U) * seen.length * Q) * ((M ^ 4) ^ (seen.length - 1) * U.length) := by
            ac_rfl
        _ ≤ M ^ 4 * ((M ^ 4) ^ (seen.length - 1) * U.length) := Nat.mul_le_mul_right _ hMbound
        _ = (M ^ 4 * (M ^ 4) ^ (seen.length - 1)) * U.length := by ac_rfl
        _ = M ^ (4 * seen.length) * U.length := by rw [← hpow_succ]
  have hcomb : M ^ (4 * seen.length) * ((2 * r) * natSum U (fun u => Q ^ overlapCount seen u.pairs)) ≤
      M ^ (4 * seen.length) * ((2 * r + 1) * U.length) := by
    have h1 := Nat.mul_le_mul_left (2 * r) hscaled
    rw [Nat.mul_add] at h1
    have h2 : M ^ (4 * seen.length) * ((2 * r) * natSum U (fun u => Q ^ overlapCount seen u.pairs)) =
        (2 * r) * (M ^ (4 * seen.length) * natSum U (fun u => Q ^ overlapCount seen u.pairs)) := by
      ac_rfl
    have h3 : (2 * r) * (M ^ (4 * seen.length) * U.length) + M ^ (4 * seen.length) * U.length =
        M ^ (4 * seen.length) * ((2 * r + 1) * U.length) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; ac_rfl
    rw [h2, ← h3]
    exact Nat.le_trans h1 (Nat.add_le_add_left htail _)
  exact Nat.le_of_mul_le_mul_left hcomb hMpos

private theorem natSum_flatMap_cons_tuples_gen {α : Type} (U : List α) (ls : List (List α))
    (f : List α → Nat) :
    natSum (U.flatMap fun u => ls.map (u :: ·)) f =
      natSum U (fun u => natSum ls (fun ts => f (u :: ts))) := by
  induction U with
  | nil => rfl
  | cons u us ih =>
      rw [List.flatMap_cons, natSum_append, natSum_map_gen, ih]; rfl

private theorem sum_pow_coll_aux_gen {N m : Nat} (A : List (XDom N m)) (J : List (Fin N))
    (M r C_U Q : Nat) (U : List (TaggedX N m))
    (hM1 : 1 ≤ M) (hr1 : 1 ≤ r) (hCU1 : 1 ≤ C_U)
    (hMd : MDense A J M)
    (hUx_nd : (U.map TaggedX.x).Nodup) (hUx_sub : ∀ u ∈ U, u.x ∈ A)
    (hU_big : A.length ≤ C_U * U.length)
    (hUK : ∀ u ∈ U, u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J)
    (hMbound : 2 * r * (2 * C_U) * (r * N) * Q ≤ M ^ 4) :
    ∀ (k : Nat) (seen : List (Fin N × Fin m)),
      seen.Nodup → seen.length + k * N ≤ r * N →
      (2 * r) ^ k * natSum (allTuples k U) (fun ts => Q ^ totColl seen ts) ≤
        (2 * r + 1) ^ k * U.length ^ k
  | 0, _, _, _ => by simp [allTuples, natSum, totColl]
  | k + 1, seen, hseen_nd, hseen_len => by
      dsimp only [allTuples]
      rw [natSum_flatMap_cons_tuples_gen]
      have hinner : ∀ u ∈ U,
          (2 * r) ^ k * natSum (allTuples k U) (fun ts => Q ^ totColl seen (u :: ts)) ≤
            Q ^ overlapCount seen u.pairs * ((2 * r + 1) ^ k * U.length ^ k) := by
        intro u hu
        have hu_pnd : u.pairs.Nodup := (hUK u hu).1.map fun _ _ h => (Prod.mk.inj h).1
        have hlen_u : u.pairs.length ≤ N := by
          dsimp only [TaggedX.pairs]; rw [List.length_map]
          have := list_nodup_len_le_of_sub u.K (List.finRange N) (hUK u hu).1
            (fun v _ => List.mem_finRange v)
          rwa [List.length_finRange] at this
        have hseen'_len : (mergeKeys seen u.pairs).length + k * N ≤ r * N := by
          have hm := mergeKeys_length_add_overlap seen u.pairs
          have hk : (k + 1) * N = k * N + N := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hrec := sum_pow_coll_aux_gen A J M r C_U Q U hM1 hr1 hCU1 hMd hUx_nd hUx_sub hU_big
          hUK hMbound k (mergeKeys seen u.pairs) (mergeKeys_nodup hseen_nd hu_pnd) hseen'_len
        have hfac : natSum (allTuples k U) (fun ts => Q ^ totColl seen (u :: ts)) =
            Q ^ overlapCount seen u.pairs *
              natSum (allTuples k U) (fun ts => Q ^ totColl (mergeKeys seen u.pairs) ts) := by
          rw [← natSum_mul_left]
          exact natSum_congr_gen fun ts _ => by dsimp only [totColl]; rw [Nat.pow_add]
        rw [hfac]
        calc (2 * r) ^ k * (Q ^ overlapCount seen u.pairs *
                natSum (allTuples k U) (fun ts => Q ^ totColl (mergeKeys seen u.pairs) ts))
            = Q ^ overlapCount seen u.pairs *
                ((2 * r) ^ k * natSum (allTuples k U) (fun ts =>
                  Q ^ totColl (mergeKeys seen u.pairs) ts)) := by ac_rfl
          _ ≤ Q ^ overlapCount seen u.pairs * ((2 * r + 1) ^ k * U.length ^ k) :=
              Nat.mul_le_mul_left _ hrec
      have hM_step : 2 * r * (2 * C_U) * seen.length * Q ≤ M ^ 4 := by
        have hle : seen.length ≤ r * N := by omega
        have hmul : 2 * r * (2 * C_U) * seen.length * Q ≤
            2 * r * (2 * C_U) * (r * N) * Q := by
          calc 2 * r * (2 * C_U) * seen.length * Q
              = (2 * r * (2 * C_U) * Q) * seen.length := by ac_rfl
            _ ≤ (2 * r * (2 * C_U) * Q) * (r * N) := Nat.mul_le_mul_left _ hle
            _ = 2 * r * (2 * C_U) * (r * N) * Q := by ac_rfl
        exact Nat.le_trans hmul hMbound
      have hstep := oneStep_exp_overlap_gen A J M r C_U Q U seen hM1 hr1 hCU1 hMd hUx_nd hUx_sub
        hU_big hUK hseen_nd hM_step
      have hsum_inner : (2 * r) ^ k *
            natSum U (fun u => natSum (allTuples k U) (fun ts => Q ^ totColl seen (u :: ts))) ≤
          natSum U (fun u => Q ^ overlapCount seen u.pairs) * ((2 * r + 1) ^ k * U.length ^ k) := by
        rw [← natSum_mul_left]
        have hpull : natSum U (fun u => Q ^ overlapCount seen u.pairs *
              ((2 * r + 1) ^ k * U.length ^ k)) =
            natSum U (fun u => Q ^ overlapCount seen u.pairs) * ((2 * r + 1) ^ k * U.length ^ k) := by
          symm; rw [Nat.mul_comm, ← natSum_mul_left]
          exact natSum_congr_gen fun u _ => Nat.mul_comm _ _
        rw [← hpull]
        exact natSum_le_natSum hinner
      calc (2 * r) ^ (k + 1) *
            natSum U (fun u => natSum (allTuples k U) (fun ts => Q ^ totColl seen (u :: ts)))
          = (2 * r) * ((2 * r) ^ k *
            natSum U (fun u => natSum (allTuples k U) (fun ts => Q ^ totColl seen (u :: ts)))) := by
            rw [Nat.pow_succ]; ac_rfl
        _ ≤ (2 * r) * (natSum U (fun u => Q ^ overlapCount seen u.pairs) *
              ((2 * r + 1) ^ k * U.length ^ k)) := Nat.mul_le_mul_left _ hsum_inner
        _ = ((2 * r) * natSum U (fun u => Q ^ overlapCount seen u.pairs)) *
              ((2 * r + 1) ^ k * U.length ^ k) := by ac_rfl
        _ ≤ ((2 * r + 1) * U.length) * ((2 * r + 1) ^ k * U.length ^ k) :=
            Nat.mul_le_mul_right _ hstep
        _ = (2 * r + 1) ^ (k + 1) * U.length ^ (k + 1) := by
            rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl

/-- **Generalized `r`-Step Exponential Collision Generating Bound (`sum_pow_coll_le_gen`):**
Under `MDense A J M`, `A.length ≤ C_U * U.length`, and `2 * r * (2 * C_U) * (r * N) * Q ≤ M ^ 4`,
`natSum (allTuples r U) (fun ts => Q ^ totColl [] ts) ≤ 2 * U.length ^ r`. -/
theorem sum_pow_coll_le_gen {N m : Nat} (A : List (XDom N m)) (J : List (Fin N))
    (M r C_U Q : Nat) (U : List (TaggedX N m))
    (hM1 : 1 ≤ M) (hr1 : 1 ≤ r) (hCU1 : 1 ≤ C_U)
    (hMd : MDense A J M)
    (hUx_nd : (U.map TaggedX.x).Nodup) (hUx_sub : ∀ u ∈ U, u.x ∈ A)
    (hU_big : A.length ≤ C_U * U.length)
    (hUK : ∀ u ∈ U, u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J)
    (hMbound : 2 * r * (2 * C_U) * (r * N) * Q ≤ M ^ 4) :
    natSum (allTuples r U) (fun ts => Q ^ totColl [] ts) ≤ 2 * U.length ^ r := by
  have hmain := sum_pow_coll_aux_gen A J M r C_U Q U hM1 hr1 hCU1 hMd hUx_nd hUx_sub hU_big
    hUK hMbound r [] List.nodup_nil (by simp)
  have hbern := bernoulli_upper r 1 (2 * r) (by omega)
  have h2r_pow : (2 * r + 1) ^ r ≤ 2 * (2 * r) ^ r := by
    cases hr : r with
    | zero => omega
    | succ r' =>
        rw [hr, Nat.succ_sub_one] at hbern
        have h1 : 2 * (r' + 1) * 1 * (2 * (r' + 1)) ^ r' = (2 * (r' + 1)) ^ (r' + 1) := by
          rw [Nat.mul_one, Nat.pow_succ, Nat.mul_comm]
        rw [h1] at hbern
        omega
  have hcomb : (2 * r) ^ r * natSum (allTuples r U) (fun ts => Q ^ totColl [] ts) ≤
      (2 * r) ^ r * (2 * U.length ^ r) := by
    calc (2 * r) ^ r * natSum (allTuples r U) (fun ts => Q ^ totColl [] ts)
        ≤ (2 * r + 1) ^ r * U.length ^ r := hmain
      _ ≤ (2 * (2 * r) ^ r) * U.length ^ r := Nat.mul_le_mul_right _ h2r_pow
      _ = (2 * r) ^ r * (2 * U.length ^ r) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by omega))

private theorem iSum_eq_fin_sum_cast {α : Type} (L : List α) (f : α → Int) :
    ((iSum L f : Int) : ℝ) = ∑ i : Fin L.length, ((f (L[i.val]'i.isLt) : Int) : ℝ) := by
  induction L with
  | nil => simp [iSum]
  | cons a rest ih =>
      simp only [iSum, List.foldr_cons, Int.cast_add, List.length_cons, Fin.sum_univ_succ]
      congr 1

/-- Discrete even-power Jensen inequality over any list `B`: for `k ≥ 1` and `r = 2 * k`,
`(iSum B f) ^ r ≤ (B.length : Int) ^ (r - 1) * iSum B (fun y => (f y) ^ r)`. -/
theorem int_sum_pow_even_le {α : Type} (B : List α) (f : α → Int) (k : Nat) (hk : 1 ≤ k) :
    (iSum B f) ^ (2 * k) ≤ ((B.length : Int) ^ (2 * k - 1)) * iSum B (fun y => (f y) ^ (2 * k)) := by
  by_cases hB0 : B.length = 0
  · have hnil : B = [] := List.eq_nil_of_length_eq_zero hB0
    subst hnil
    have hpos : 2 * k ≠ 0 := by omega
    simp [iSum, Int.zero_pow hpos]
  · have hBpos : 0 < B.length := Nat.pos_of_ne_zero hB0
    have hBposR : (0 : ℝ) < (B.length : ℝ) := Nat.cast_pos.mpr hBpos
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ (2 * k)) :=
      (even_two_mul k).convexOn_pow
    let w : Fin B.length → ℝ := fun _ => (B.length : ℝ)⁻¹
    let p : Fin B.length → ℝ := fun i => ((f (B[i.val]'i.isLt) : Int) : ℝ)
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin B.length)), 0 ≤ w i := fun _ _ =>
      inv_nonneg.mpr (le_of_lt hBposR)
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin B.length)), w i = 1 := by
      dsimp only [w]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (ne_of_gt hBposR)]
    have hj := hconv.map_sum_le (p := p) hw_nn hw_sum (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, w, ← Finset.mul_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (pow_nonneg (le_of_lt hBposR) (2 * k))
    have hlhs : (B.length : ℝ) ^ (2 * k) * ((B.length : ℝ)⁻¹ * ∑ i : Fin B.length, p i) ^ (2 * k) =
        (∑ i : Fin B.length, p i) ^ (2 * k) := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hBposR), one_pow, one_mul]
    have hrhs : (B.length : ℝ) ^ (2 * k) * ((B.length : ℝ)⁻¹ * ∑ i : Fin B.length, p i ^ (2 * k)) =
        (B.length : ℝ) ^ (2 * k - 1) * ∑ i : Fin B.length, p i ^ (2 * k) := by
      have hpow : (B.length : ℝ) ^ (2 * k) = (B.length : ℝ) ^ (2 * k - 1) * (B.length : ℝ) := by
        have hexp : 2 * k = (2 * k - 1) + 1 := by omega
        conv_lhs => rw [hexp, pow_succ]
      rw [hpow, ← mul_assoc, mul_assoc ((B.length : ℝ) ^ (2 * k - 1)),
        mul_inv_cancel₀ (ne_of_gt hBposR), mul_one]
    rw [hlhs, hrhs] at hmul
    have hcast : (((iSum B f) ^ (2 * k) : Int) : ℝ) ≤
        ((((B.length : Int) ^ (2 * k - 1)) * iSum B (fun y => (f y) ^ (2 * k)) : Int) : ℝ) := by
      rw [Int.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        iSum_eq_fin_sum_cast B f, iSum_eq_fin_sum_cast B (fun y => (f y) ^ (2 * k))]
      simpa [p, Int.cast_pow] using hmul
    exact Int.cast_le.mp hcast

private theorem allTuples_mem_spec_gen {α : Type} (U : List α) :
    ∀ (k : Nat) (ts : List α), ts ∈ allTuples k U → ts.length = k ∧ ∀ u ∈ ts, u ∈ U
  | 0, ts, h => by
      rcases List.mem_singleton.mp h with rfl
      exact ⟨rfl, fun _ h' => by cases h'⟩
  | k + 1, ts, h => by
      dsimp only [allTuples] at h
      obtain ⟨u, hu, hmap⟩ := List.mem_flatMap.mp h
      obtain ⟨us, hus, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hlen, hall⟩ := allTuples_mem_spec_gen U k us hus
      refine ⟨by simp [hlen], fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hws
      · exact hu
      · exact hall w hws

private theorem iSum_sub_nonneg_le_gen {α : Type} [DecidableEq α] (L S : List α) (f : α → Int)
    (hSnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ L) (hnn : ∀ x ∈ L, 0 ≤ f x) :
    iSum S f ≤ iSum L f := by
  have haux : ∀ (S L : List α), S.Nodup → (∀ x ∈ S, x ∈ L) → (∀ x ∈ L, 0 ≤ f x) →
      iSum S f ≤ iSum L f := by
    intro S
    induction S with
    | nil =>
        intro L _ _ hnnL
        have h0 : ∀ (l : List α), (∀ x ∈ l, 0 ≤ f x) → 0 ≤ iSum l f := by
          intro l hl
          induction l with
          | nil => exact Int.le_refl 0
          | cons y ys ih =>
              have h1 := hl y List.mem_cons_self
              have h2 := ih (fun z hz => hl z (List.mem_cons_of_mem y hz))
              simp only [iSum, List.foldr_cons] at h2 ⊢; omega
        exact h0 L hnnL
    | cons a as ih =>
        intro L hnd hsubL hnnL
        obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
        have haL : a ∈ L := hsubL a List.mem_cons_self
        have herase : iSum L f = f a + iSum (L.erase a) f := by
          clear ih ha_not has_nd hsubL hnnL hnd
          induction L with
          | nil => cases haL
          | cons y ys ihl =>
              rw [List.erase_cons]
              by_cases hay : y == a
              · have heq : y = a := eq_of_beq hay
                subst heq
                simp only [hay, ↓reduceIte]; rfl
              · simp only [hay, Bool.false_eq_true, ↓reduceIte]
                have hne : a ≠ y := fun h => hay (by rw [h]; exact beq_self_eq_true _)
                have ha_ys : a ∈ ys := by
                  rcases List.mem_cons.mp haL with rfl | h
                  · exact False.elim (hne rfl)
                  · exact h
                have hrec := ihl ha_ys
                simp only [iSum, List.foldr_cons] at hrec ⊢; omega
        have hsub' : ∀ x ∈ as, x ∈ L.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr
            (hsubL x (List.mem_cons_of_mem a hx))
        have hnn' : ∀ x ∈ L.erase a, 0 ≤ f x := fun x hx => hnnL x (List.mem_of_mem_erase hx)
        have hrec := ih (L.erase a) has_nd hsub' hnn'
        rw [herase]
        change f a + iSum as f ≤ f a + iSum (L.erase a) f
        omega
  exact haux S L hSnd hsub hnn

private theorem int_pow_even_nonneg_gen (x : Int) (k : Nat) : 0 ≤ x ^ (2 * k) := by
  rw [Int.pow_mul]
  have hsq : 0 ≤ x ^ 2 := by rw [sq]; exact mul_self_nonneg x
  exact pow_nonneg hsq k

private theorem int_pow_even_neg_gen (x : Int) (k : Nat) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  rw [Int.pow_mul, Int.pow_mul, neg_sq]

private theorem int_pow_lt_of_lt_gen {a b : Int} (ha : 0 ≤ a) (hab : a < b) :
    ∀ k : Nat, 1 ≤ k → a ^ k < b ^ k := by
  intro k hk
  exact pow_lt_pow_left₀ hab ha (by omega)

/-- **Two-Sided Uniform-Deviation Moment Theorem (`gpw_moment_uniform_deviation_bound`):**
Given an `M`-dense Alice set `A` on `J` (`J ∩ I = ∅`), a Bob subset `B ⊆ yFiber I α ρ` with
`(yFiber I α ρ).length ≤ B.length * 2 ^ S`, a tagged subset `U` of `A` with
`A.length ≤ C_U * U.length` (`1 ≤ C_U`, `1 ≤ E`), and `r = 2 * (S / 2 + 2)` satisfying
`2 * r * (2 * C_U) * (r * N) * (32 * E ^ 2) ≤ M ^ 4`, the total centered weight satisfies
`E * |∑_{y ∈ B} ∑_{u ∈ U} W(u, y)| ≤ U.length * B.length`. -/
theorem gpw_moment_uniform_deviation_bound {N m : Nat}
    (I J : List (Fin N)) (M S C_U E : Nat)
    (α : XDom N m) (ρ : Fin N → Bool)
    (A : List (XDom N m)) (B : List (YDom N m)) (U : List (TaggedX N m))
    (hInd : I.Nodup) (hdisj : ∀ v ∈ J, v ∉ I)
    (hM1 : 1 ≤ M) (hCU1 : 1 ≤ C_U) (hE1 : 1 ≤ E)
    (hMd : MDense A J M) (hAne : A ≠ [])
    (hBnd : B.Nodup) (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hBbig : (yFiber I α ρ).length ≤ B.length * 2 ^ S)
    (hUx_nd : (U.map TaggedX.x).Nodup) (hUx_sub : ∀ u ∈ U, u.x ∈ A)
    (hU_big : A.length ≤ C_U * U.length)
    (hUK : ∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J)
    (hMbound : let r := 2 * (S / 2 + 2); 2 * r * (2 * C_U) * (r * N) * (32 * E ^ 2) ≤ M ^ 4) :
    let total := iSum B (fun y => iSum U (fun u => u.W y));
    -(((U.length * B.length : Nat) : Int)) ≤ (E : Int) * total ∧
    (E : Int) * total ≤ ((U.length * B.length : Nat) : Int) := by
  intro total
  by_contra hbad
  let YI := yFiber I α ρ
  let k := S / 2 + 2
  let r := 2 * k
  have hr_ge : S + 2 ≤ r := by omega
  have hYI_pos : 0 < YI.length := yFiber_length_pos I hInd α ρ
  have hB_pos : 0 < B.length := by
    by_contra h0
    have heq0 : B.length = 0 := by omega
    rw [heq0, Nat.zero_mul] at hBbig
    dsimp only [YI] at hYI_pos; omega
  have hA_pos : 0 < A.length := List.length_pos_of_ne_nil hAne
  have hU_pos : 0 < U.length := by
    by_contra h0
    have heq0 : U.length = 0 := by omega
    rw [heq0, Nat.mul_zero] at hU_big
    omega
  let fnS : YDom N m → Int := fun y => iSum U fun u => u.W y
  -- Step 1: Lower bound `((U.length * B.length) : Int) ^ r < ((E : Int) * total) ^ r`.
  have hpow_gt : (((U.length * B.length : Nat) : Int)) ^ r < ((E : Int) * total) ^ r := by
    by_cases hhi : ((U.length * B.length : Nat) : Int) < (E : Int) * total
    · exact int_pow_lt_of_lt_gen (Int.natCast_nonneg _) hhi r (by omega)
    · have hlo : ((U.length * B.length : Nat) : Int) < -((E : Int) * total) := by omega
      have hlt := int_pow_lt_of_lt_gen (Int.natCast_nonneg _) hlo r (by omega)
      rwa [int_pow_even_neg_gen] at hlt
  -- Step 2: Discrete Jensen over `B` + monotonicity `B ⊆ YI`.
  have hjensen : (iSum B fnS) ^ r ≤
      ((B.length : Int) ^ (r - 1)) * iSum B (fun y => (fnS y) ^ r) :=
    int_sum_pow_even_le B fnS k (by omega)
  have hsub_le : iSum B (fun y => (fnS y) ^ r) ≤ iSum YI (fun y => (fnS y) ^ r) :=
    iSum_sub_nonneg_le_gen YI B (fun y => (fnS y) ^ r) hBnd hBsub
      (fun y _ => int_pow_even_nonneg_gen (fnS y) k)
  have hEtot_le : ((E : Int) * total) ^ r ≤
      ((B.length : Int) ^ (r - 1)) * (((E : Int) ^ r) * iSum YI (fun y => (fnS y) ^ r)) := by
    have hmul : ((E : Int) * total) ^ r = (E : Int) ^ r * (iSum B fnS) ^ r := mul_pow _ _ r
    rw [hmul]
    have h1 := Int.mul_le_mul_of_nonneg_left hjensen (pow_nonneg (Int.natCast_nonneg E) r)
    have h2 := Int.mul_le_mul_of_nonneg_left hsub_le
      (Int.mul_nonneg (pow_nonneg (Int.natCast_nonneg E) r)
        (pow_nonneg (Int.natCast_nonneg B.length) (r - 1)))
    have hassoc : (E : Int) ^ r * (((B.length : Int) ^ (r - 1)) * iSum B (fun y => (fnS y) ^ r)) =
        ((E : Int) ^ r * (B.length : Int) ^ (r - 1)) * iSum B (fun y => (fnS y) ^ r) := by ring
    have hassoc2 : ((E : Int) ^ r * (B.length : Int) ^ (r - 1)) * iSum YI (fun y => (fnS y) ^ r) =
        ((B.length : Int) ^ (r - 1)) * (((E : Int) ^ r) * iSum YI (fun y => (fnS y) ^ r)) := by
      ring
    linarith [h1, h2]
  have hcancel : ((B.length : Int) ^ (r - 1)) * (((U.length : Int) ^ r) * (B.length : Int)) <
      ((B.length : Int) ^ (r - 1)) * (((E : Int) ^ r) * iSum YI (fun y => (fnS y) ^ r)) := by
    have hlhs : (((U.length * B.length : Nat) : Int)) ^ r =
        ((B.length : Int) ^ (r - 1)) * (((U.length : Int) ^ r) * (B.length : Int)) := by
      rw [Int.natCast_mul, mul_pow]
      have hBr : (B.length : Int) ^ r = (B.length : Int) ^ (r - 1) * (B.length : Int) := by
        have hexp : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hexp, pow_succ]
      rw [hBr]; ring
    linarith [hpow_gt, hEtot_le]
  have hBr1_pos : (0 : Int) < (B.length : Int) ^ (r - 1) :=
    pow_pos (Int.ofNat_lt.mpr hB_pos) (r - 1)
  have hB_moment_lo : ((U.length : Int) ^ r) * (B.length : Int) <
      ((E : Int) ^ r) * iSum YI (fun y => (fnS y) ^ r) := by
    by_contra hle
    have hge : ((E : Int) ^ r) * iSum YI (fun y => (fnS y) ^ r) ≤
        ((U.length : Int) ^ r) * (B.length : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hBr1_pos)
    omega
  have hYI_nn : 0 ≤ iSum YI (fun y => (fnS y) ^ r) :=
    iSum_sub_nonneg_le_gen YI [] (fun y => (fnS y) ^ r) List.nodup_nil
      (fun _ h' => by cases h') (fun y _ => int_pow_even_nonneg_gen (fnS y) k)
  have hmoment_lo : (((2 * U.length ^ r * YI.length : Nat) : Int)) <
      ((2 * E : Int) ^ r) * iSum YI (fun y => (fnS y) ^ r) := by
    have h2S_pos : (0 : Int) < ((2 ^ (S + 1) : Nat) : Int) :=
      Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
    have h1 := Int.mul_lt_mul_of_pos_left hB_moment_lo h2S_pos
    have hYI_cast : (((2 * U.length ^ r * YI.length : Nat) : Int)) ≤
        ((2 ^ (S + 1) : Nat) : Int) * (((U.length : Int) ^ r) * (B.length : Int)) := by
      have h2S1 : 2 ^ (S + 1) = 2 * 2 ^ S := by rw [Nat.pow_succ, Nat.mul_comm]
      have hnat : 2 * U.length ^ r * YI.length ≤ 2 ^ (S + 1) * (U.length ^ r * B.length) := by
        calc 2 * U.length ^ r * YI.length
            ≤ 2 * U.length ^ r * (B.length * 2 ^ S) := Nat.mul_le_mul_left _ hBbig
          _ = (2 * 2 ^ S) * (U.length ^ r * B.length) := by ac_rfl
          _ = 2 ^ (S + 1) * (U.length ^ r * B.length) := by rw [h2S1]
      have hcast := Int.ofNat_le.mpr hnat
      simpa only [Int.natCast_mul, Int.natCast_pow] using hcast
    have h2S_le_2r : ((2 ^ (S + 1) : Nat) : Int) ≤ ((2 : Int) ^ r) := by
      have hnat : 2 ^ (S + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      have hcast := Int.ofNat_le.mpr hnat
      rw [Int.natCast_pow] at hcast
      exact hcast
    have hE_nn : 0 ≤ ((E : Int) ^ r) * iSum YI (fun y => (fnS y) ^ r) :=
      Int.mul_nonneg (pow_nonneg (Int.natCast_nonneg E) r) hYI_nn
    have h2 := Int.mul_le_mul_of_nonneg_right h2S_le_2r hE_nn
    have hmul2E : ((2 : Int) ^ r) * (((E : Int) ^ r) * iSum YI (fun y => (fnS y) ^ r)) =
        ((2 * E : Int) ^ r) * iSum YI (fun y => (fnS y) ^ r) := by
      rw [mul_pow, Int.mul_assoc]
    linarith [h1, hYI_cast, h2, hmul2E]
  -- Step 3: Upper bound `((2 * E : Int) ^ r) * iSum YI (fnS^r) ≤ 2 * U.length ^ r * YI.length`.
  have hmoment_hi : ((2 * E : Int) ^ r) * iSum YI (fun y => (fnS y) ^ r) ≤
      (((2 * U.length ^ r * YI.length : Nat) : Int)) := by
    have hexpand : iSum YI (fun y => (fnS y) ^ r) =
        iSum (allTuples r U) (fun ts => iSum YI (fun y => iProd (ts.map fun u => u.W y))) := by
      rw [iSum_congr (fun y _ => (allTuples_sum_prod U (fun u => u.W y) r).symm), iSum_swap]
    rw [hexpand, ← iSum_mul_left]
    have hterm : ∀ ts ∈ allTuples r U,
        ((2 * E : Int) ^ r) * iSum YI (fun y => iProd (ts.map fun u => u.W y)) ≤
          (((32 * E ^ 2) ^ totColl [] ts * YI.length : Nat) : Int) := by
      intro ts hts
      obtain ⟨hts_len, hts_mem⟩ := allTuples_mem_spec_gen U r ts hts
      have hall_ts : ∀ u ∈ ts, u.K.Nodup ∧ ∀ v ∈ u.K, v ∉ I := fun u hu =>
        ⟨(hUK u (hts_mem u hu)).2.1, fun v hv => hdisj v ((hUK u (hts_mem u hu)).2.2 v hv)⟩
      by_cases hiso : HasIsolated ts
      · rw [iSum_prodW_eq_zero_of_hasIsolated I α ρ ts hiso hall_ts, Int.mul_zero]
        exact Int.natCast_nonneg _
      · have h2c : r ≤ 2 * totColl [] ts := by
          rw [← hts_len]; exact two_totColl_ge_of_not_isolated ts hiso
        have habs := (iSum_prodW_abs_le I α ρ ts [] List.nodup_nil
          (fun _ h => by cases h) hall_ts).2
        simp only [List.length_nil, Nat.pow_zero, Int.natCast_one, Int.one_mul, List.map_nil] at habs
        have hrew : iSum YI (fun y => (if yAgreeTriples ([] : List (Fin N × Fin m × Bool)) y
              then (1 : Int) else 0) * iProd (ts.map fun u => u.W y)) =
            iSum YI (fun y => iProd (ts.map fun u => u.W y)) :=
          iSum_congr fun y _ => by
            have : yAgreeTriples ([] : List (Fin N × Fin m × Bool)) y = true := rfl
            simp [this]
        rw [hrew, hts_len] at habs
        have h2Enn : (0 : Int) ≤ (2 * E : Int) ^ r := pow_nonneg (by positivity) r
        have hmul := Int.mul_le_mul_of_nonneg_left habs h2Enn
        refine Int.le_trans hmul ?_
        have hcast2E : ((2 * E : Int) ^ r) = (((2 * E) ^ r : Nat) : Int) := by
          simp [Int.natCast_mul, Int.natCast_pow]
        rw [hcast2E, ← Int.natCast_mul]
        refine Int.ofNat_le.mpr ?_
        have h4E : 1 ≤ 4 * E := by omega
        calc (2 * E) ^ r * (2 ^ r * 2 ^ totColl [] ts * YI.length)
            = (((2 * E) ^ r * 2 ^ r) * 2 ^ totColl [] ts) * YI.length := by ac_rfl
          _ = ((4 * E) ^ r * 2 ^ totColl [] ts) * YI.length := by
                rw [← Nat.mul_pow]; congr 3; omega
          _ ≤ ((4 * E) ^ (2 * totColl [] ts) * 2 ^ totColl [] ts) * YI.length :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h4E h2c))
          _ = (((4 * E) ^ 2 * 2) ^ totColl [] ts) * YI.length := by
                rw [Nat.pow_mul, ← Nat.mul_pow]
          _ = (32 * E ^ 2) ^ totColl [] ts * YI.length := by
                congr 2; ring
    have hsum_le := iSum_le_iSum hterm
    rw [iSum_ofNat] at hsum_le
    refine Int.le_trans hsum_le (Int.ofNat_le.mpr ?_)
    have hpull : natSum (allTuples r U) (fun ts => (32 * E ^ 2) ^ totColl [] ts * YI.length) =
        natSum (allTuples r U) (fun ts => (32 * E ^ 2) ^ totColl [] ts) * YI.length := by
      symm; rw [Nat.mul_comm, ← natSum_mul_left]
      exact natSum_congr_gen fun ts _ => Nat.mul_comm _ _
    rw [hpull]
    have hcoll := sum_pow_coll_le_gen A J M r C_U (32 * E ^ 2) U hM1 (by omega) hCU1 hMd
      hUx_nd hUx_sub hU_big (fun u hu => ⟨(hUK u hu).2.1, (hUK u hu).2.2⟩) hMbound
    exact Nat.mul_le_mul_right _ hcoll
  omega

end GeneralizedMomentEngine

end PNP.RandomizedQueryAndCommCore
