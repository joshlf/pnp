/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flowers with Small Kernels and Locality-to-Communication Sampling Reductions (Yu & Zhan, 2024)

This module develops the combinatorial flower-with-small-kernel machinery and the multi-party
sampling communication reduction from Huacheng Yu and Wei Zhan (*"Sampling, Flowers and
Communication"*, *15th Innovations in Theoretical Computer Science Conference (ITCS 2024)*,
LIPIcs Vol. 287, pp. 100:1–100:11, `doi:10.4230/LIPIcs.ITCS.2024.100`):

1. **Finite Probability Laws, Marginals, and Exact Total Variation Identities (Section 1):**
   Defines finite probability distributions `FinProb α`, pushforwards, product and independent
   tuple distributions, convex mixtures, uniform subset distributions, and statistical (total
   variation) distance `tvDist`. Proves both the Scheffé maximum-event identity
   `tvDist P Q = max_{E ⊆ α} (P(E) - Q(E))` and the overlap identity
   `1 - tvDist P Q = ∑ x, min (P x) (Q x)`, together with data-processing contraction.
2. **Multi-Party and Two-Party Private-Randomness Sampling Protocols (Section 2):**
   Formalizes general interactive `I`-party (`MultiPartySampTree`) and two-party
   (`TwoPartySampTree`) private-randomness communication protocols for distribution sampling and
   proves the party-merging reduction (`hasMultiPartySampCost_merge_two_party`) showing that
   partitioning `I = I₁ ∪ I₂` preserves worst-case bit-communication depth and statistical error.
3. **Indexed `s`-Families, Flowers with Small Kernels (`Definition 6`), and Repaired `Theorem 7`
   (Section 3):**
   Formalizes indexed `s`-families (`IsSFamily`) and flowers with kernel `K`
   (`IsFlowerWithKernel`) without deduplication loss when restricting residual sets, proves the
   empty-set-safe greedy light-petal extraction bound `k * (BlockedBy u).card ≤ |F_{t,0}|`, proves
   the pure natural-number hypergeometric heavy-subset bound with integer floor `m = h / s`, and
   establishes `Theorem 7` (`yz24_theorem7_flower_small_kernel`) under the complete hypotheses
   `2 * s ^ 2 ≤ h ≤ 4 * k * s ^ 3` and `n ≥ (8 * k * s ^ 4 / h) ^ s * (2 * k)`, accompanied by
   concrete counterexamples demonstrating the necessity of both `h ≤ 4 * k * s ^ 3` and the
   `2 * k` factor.
4. **Probabilistic Counting Optimality (`Remark 8`, Section 4):**
   Proves `yz24_remark8_flower_optimality`: for all `s, h, k > 0`, at
   `n = ⌊(1 / (4e)) * (k / (2h)) ^ s * k⌋`, there exists an `n`-set `s`-family containing no
   `k`-petal flower with kernel size at most `h`.
5. **Locality-to-Communication Sampling Reduction (`Theorem 1`, Section 5):**
   Constructs the `|K| * ⌈log₂ n⌉`-bit multi-party kernel-broadcast sampling protocol for any
   `s`-local map `f : [n]^ℓ → [n]^n` on a flower `(I, K)` and proves `Theorem 1`
   (`yz24_theorem1_local_sampling_to_comm`) with repaired numerator `log₂ (n / (2k))`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace PNP.YZ24FlowerSmallKernelCore

open scoped BigOperators

/-! ## Section 1: Finite Probability Distributions & Total Variation Distance -/

/-- A probability distribution over a finite type `α`, represented by a non-negative probability
mass function summing to `1`. -/
structure FinProb (α : Type*) [Fintype α] where
  -- Probability mass assigned to each outcome.
  pmf : α → ℝ
  -- Every outcome has non-negative probability mass.
  nonneg : ∀ x : α, 0 ≤ pmf x
  -- Total probability mass across `α` equals `1`.
  sum_one : ∑ x : α, pmf x = 1

/-- Extensionality for finite probability distributions. -/
@[ext]
theorem FinProb.ext {α : Type*} [Fintype α] {P Q : FinProb α}
    (h : ∀ x : α, P.pmf x = Q.pmf x) : P = Q := by
  cases P
  cases Q
  simp only [mk.injEq]
  funext x
  exact h x

/-- Every single-outcome probability mass is at most `1`. -/
theorem FinProb.pmf_le_one {α : Type*} [Fintype α] (P : FinProb α) (x : α) :
    P.pmf x ≤ 1 := by
  calc
    P.pmf x ≤ ∑ y : α, P.pmf y :=
      Finset.single_le_sum (fun y _ => P.nonneg y) (Finset.mem_univ x)
    _ = 1 := P.sum_one

/-- Probability assigned by `P` to a finite event `E : Finset α`. -/
def FinProb.eventProb {α : Type*} [Fintype α] (P : FinProb α) (E : Finset α) : ℝ :=
  ∑ x ∈ E, P.pmf x

/-- Event probabilities lie in `[0, 1]`. -/
theorem FinProb.eventProb_bounds {α : Type*} [Fintype α] (P : FinProb α) (E : Finset α) :
    0 ≤ P.eventProb E ∧ P.eventProb E ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun x _ => P.nonneg x, ?_⟩
  calc
    ∑ x ∈ E, P.pmf x ≤ ∑ x : α, P.pmf x :=
      Finset.sum_le_univ_sum_of_nonneg fun x => P.nonneg x
    _ = 1 := P.sum_one

/-- Pushforward of a finite probability distribution `P` along a map `f : α → β`. -/
def FinProb.map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : FinProb α) (f : α → β) : FinProb β where
  pmf y := ∑ x ∈ Finset.univ.filter (fun x : α => f x = y), P.pmf x
  nonneg _ := Finset.sum_nonneg fun x _ => P.nonneg x
  sum_one := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset α))
      (t := (Finset.univ : Finset β)) (g := f)
      (fun _ _ => Finset.mem_univ _) P.pmf
    exact hfib.trans P.sum_one

/-- Pushing forward along the identity map leaves `P` unchanged. -/
theorem FinProb.map_id {α : Type*} [Fintype α] [DecidableEq α] (P : FinProb α) :
    P.map id = P := by
  ext x
  dsimp only [FinProb.map, id]
  rw [show (Finset.univ.filter fun y : α => y = x) = {x} by
    ext y; simp [eq_comm]]
  simp

/-- Functorial composition of `FinProb.map`. -/
theorem FinProb.map_map {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (P : FinProb α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  ext z
  dsimp only [FinProb.map, Function.comp]
  have hpart :
      (∑ y ∈ Finset.univ.filter (fun y : β => g y = z),
        ∑ x ∈ Finset.univ.filter (fun x : α => f x = y), P.pmf x) =
      ∑ x ∈ Finset.univ.filter (fun x : α => g (f x) = z), P.pmf x := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hx⟩ => hx ▸ hy, fun h => ⟨f x, h, rfl⟩⟩
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_filter.mpr fun x _ hx₁ hx₂ => hne (hx₁.symm.trans hx₂)
  exact hpart

/-- Point-mass (Dirac) distribution concentrated on `x₀ : α`. -/
noncomputable def FinProb.point {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) : FinProb α where
  pmf x := if x = x₀ then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by simp

/-- Uniform distribution over a nonempty subset `S : Finset α`. -/
noncomputable def FinProb.unifSet {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) : FinProb α where
  pmf x := if x ∈ S then (S.card : ℝ)⁻¹ else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_one := by
    have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
    rw [← Finset.sum_filter]
    have hsub : Finset.univ.filter (fun x : α => x ∈ S) = S := by
      ext x
      simp
    rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hpos)]

/-- Uniform distribution over the entire finite type `α` (`[Nonempty α]`). -/
noncomputable def FinProb.unifUniv (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    FinProb α :=
  FinProb.unifSet Finset.univ Finset.univ_nonempty

/-- Every outcome under `FinProb.unifUniv α` has mass `(|α|)⁻¹`. -/
theorem FinProb.unifUniv_pmf (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (x : α) :
    (FinProb.unifUniv α).pmf x = (Fintype.card α : ℝ)⁻¹ := by
  simp [FinProb.unifUniv, FinProb.unifSet]

/-- Pushing `unifUniv α` along a bijection `e : α ≃ β` yields `unifUniv β`. -/
theorem FinProb.map_unifUniv_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    haveI : Nonempty β := Nonempty.map e ‹Nonempty α›
    (FinProb.unifUniv α).map e = FinProb.unifUniv β := by
  letI : Nonempty β := Nonempty.map e ‹Nonempty α›
  ext y
  dsimp only [FinProb.map]
  have hfilt : (Finset.univ.filter fun x : α => e x = y) = {e.symm y} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  rw [hfilt, Finset.sum_singleton, FinProb.unifUniv_pmf, FinProb.unifUniv_pmf,
    Fintype.card_congr e]

/-- Independent product of two finite probability distributions `P` and `Q`. -/
def FinProb.prod {α β : Type*} [Fintype α] [Fintype β]
    (P : FinProb α) (Q : FinProb β) : FinProb (α × β) where
  pmf p := P.pmf p.1 * Q.pmf p.2
  nonneg p := mul_nonneg (P.nonneg p.1) (Q.nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_one, mul_one, P.sum_one]

/-- Independent product of an indexed family of finite probability distributions `coin i`. -/
def FinProb.pi {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*}
    [∀ i, Fintype (R i)] (coin : ∀ i : I, FinProb (R i)) : FinProb (∀ i : I, R i) where
  pmf r := ∏ i : I, (coin i).pmf (r i)
  nonneg r := Finset.prod_nonneg fun i _ => (coin i).nonneg (r i)
  sum_one := by
    have hprod := (Fintype.prod_sum (fun (i : I) (x : R i) => (coin i).pmf x)).symm
    exact hprod.trans (Finset.prod_eq_one fun i _ => (coin i).sum_one)

/-- Convex mixture `∑ i, w_i • F_i` of a family of distributions `F` weighted by `w`. -/
def FinProb.mix {ι α : Type*} [Fintype ι] [Fintype α]
    (w : FinProb ι) (F : ι → FinProb α) : FinProb α where
  pmf x := ∑ i : ι, w.pmf i * (F i).pmf x
  nonneg x := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((F i).nonneg x)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, FinProb.sum_one, mul_one, w.sum_one]

/-- Statistical (total variation) distance `Δ(P, Q) = (1 / 2) ∑_x |P(x) - Q(x)|`. -/
noncomputable def tvDist {α : Type*} [Fintype α] (P Q : FinProb α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |P.pmf x - Q.pmf x|

/-- Symmetry of statistical distance. -/
theorem tvDist_comm {α : Type*} [Fintype α] (P Q : FinProb α) :
    tvDist P Q = tvDist Q P := by
  unfold tvDist
  congr 1
  refine Finset.sum_congr rfl fun x _ => abs_sub_comm (P.pmf x) (Q.pmf x)

/-- Statistical distance from a distribution to itself is `0`. -/
theorem tvDist_self {α : Type*} [Fintype α] (P : FinProb α) :
    tvDist P P = 0 := by
  simp [tvDist]

/-- Statistical distance is always non-negative. -/
theorem tvDist_nonneg {α : Type*} [Fintype α] (P Q : FinProb α) :
    0 ≤ tvDist P Q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => abs_nonneg _)

/-- Triangle inequality for statistical distance. -/
theorem tvDist_triangle {α : Type*} [Fintype α] (P Q R : FinProb α) :
    tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  have hsub : P.pmf x - R.pmf x = (P.pmf x - Q.pmf x) + (Q.pmf x - R.pmf x) := by ring
  rw [hsub]
  exact abs_add_le _ _

/-- **Pointwise-Minimum Overlap Identity:** `1 - Δ(P, Q) = ∑_x min(P(x), Q(x))`. -/
theorem one_sub_tvDist_eq_sum_min {α : Type*} [Fintype α] (P Q : FinProb α) :
    1 - tvDist P Q = ∑ x : α, min (P.pmf x) (Q.pmf x) := by
  have hpt : ∀ a b : ℝ, min a b = (1 / 2 : ℝ) * (a + b - |a - b|) := by
    intro a b
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
      ring
  calc
    1 - tvDist P Q
        = (1 / 2 : ℝ) * ((∑ x : α, P.pmf x) + (∑ x : α, Q.pmf x) -
            ∑ x : α, |P.pmf x - Q.pmf x|) := by
          rw [P.sum_one, Q.sum_one]
          unfold tvDist
          ring
    _ = ∑ x : α, (1 / 2 : ℝ) * (P.pmf x + Q.pmf x - |P.pmf x - Q.pmf x|) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ x : α, min (P.pmf x) (Q.pmf x) :=
          Finset.sum_congr rfl fun x _ => (hpt (P.pmf x) (Q.pmf x)).symm

/-- Statistical distance never exceeds `1`. -/
theorem tvDist_le_one {α : Type*} [Fintype α] (P Q : FinProb α) :
    tvDist P Q ≤ 1 := by
  have hmin : 0 ≤ ∑ x : α, min (P.pmf x) (Q.pmf x) :=
    Finset.sum_nonneg fun x _ => le_min (P.nonneg x) (Q.nonneg x)
  rw [← one_sub_tvDist_eq_sum_min] at hmin
  linarith

/-- Scheffé event-difference bound: for every event `E`, `P(E) - Q(E) ≤ Δ(P, Q)`. -/
theorem eventProb_sub_le_tvDist {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : FinProb α) (E : Finset α) :
    P.eventProb E - Q.eventProb E ≤ tvDist P Q := by
  have hsum_zero : (∑ x ∈ E, (P.pmf x - Q.pmf x)) +
      (∑ x ∈ Eᶜ, (P.pmf x - Q.pmf x)) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
  have hle1 : ∑ x ∈ E, (P.pmf x - Q.pmf x) ≤ ∑ x ∈ E, |P.pmf x - Q.pmf x| :=
    Finset.sum_le_sum fun x _ => le_abs_self _
  have hle2 : ∑ x ∈ E, (P.pmf x - Q.pmf x) ≤ ∑ x ∈ Eᶜ, |P.pmf x - Q.pmf x| := by
    have hneg : ∑ x ∈ E, (P.pmf x - Q.pmf x) = ∑ x ∈ Eᶜ, -(P.pmf x - Q.pmf x) := by
      rw [Finset.sum_neg_distrib]
      linarith
    rw [hneg]
    exact Finset.sum_le_sum fun x _ => neg_le_abs _
  have htot : (∑ x ∈ E, |P.pmf x - Q.pmf x|) + (∑ x ∈ Eᶜ, |P.pmf x - Q.pmf x|) =
      ∑ x : α, |P.pmf x - Q.pmf x| := Finset.sum_add_sum_compl _ _
  have hdiff : P.eventProb E - Q.eventProb E = ∑ x ∈ E, (P.pmf x - Q.pmf x) := by
    simp only [FinProb.eventProb, Finset.sum_sub_distrib]
  unfold tvDist
  linarith

/-- **Scheffé Maximum-Event Attainment (`Δ(P, Q) = max_{E ⊆ α} (P(E) - Q(E))`):**
The event `E_+ = {x | Q(x) ≤ P(x)}` achieves `P(E_+) - Q(E_+) = Δ(P, Q)`. -/
theorem exists_event_eq_tvDist {α : Type*} [Fintype α] [DecidableEq α] (P Q : FinProb α) :
    ∃ E : Finset α, P.eventProb E - Q.eventProb E = tvDist P Q := by
  let E : Finset α := Finset.univ.filter fun x : α => Q.pmf x ≤ P.pmf x
  refine ⟨E, ?_⟩
  have hcompl : Eᶜ = Finset.univ.filter fun x : α => P.pmf x < Q.pmf x := by
    ext x
    simp [E]
  have hsum_zero : (∑ x ∈ E, (P.pmf x - Q.pmf x)) +
      (∑ x ∈ Eᶜ, (P.pmf x - Q.pmf x)) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
  have hpos : ∑ x ∈ E, |P.pmf x - Q.pmf x| = ∑ x ∈ E, (P.pmf x - Q.pmf x) := by
    refine Finset.sum_congr rfl fun x hx => abs_of_nonneg ?_
    have hle := (Finset.mem_filter.mp hx).2
    linarith
  have hneg : ∑ x ∈ Eᶜ, |P.pmf x - Q.pmf x| = -∑ x ∈ Eᶜ, (P.pmf x - Q.pmf x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hcompl] at hx
    have hlt := (Finset.mem_filter.mp hx).2
    exact abs_of_neg (by linarith)
  have htot : (∑ x ∈ E, |P.pmf x - Q.pmf x|) + (∑ x ∈ Eᶜ, |P.pmf x - Q.pmf x|) =
      ∑ x : α, |P.pmf x - Q.pmf x| := Finset.sum_add_sum_compl _ _
  have hdiff : P.eventProb E - Q.eventProb E = ∑ x ∈ E, (P.pmf x - Q.pmf x) := by
    simp only [FinProb.eventProb, Finset.sum_sub_distrib]
  unfold tvDist
  linarith

/-- **Data-Processing Contraction:** deterministic post-processing cannot increase statistical
distance (`Δ(f_*(P), f_*(Q)) ≤ Δ(P, Q)`). -/
theorem tvDist_map_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P Q : FinProb α) (f : α → β) :
    tvDist (P.map f) (Q.map f) ≤ tvDist P Q := by
  unfold tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    ∑ y : β, |(P.map f).pmf y - (Q.map f).pmf y|
        = ∑ y : β, |∑ x ∈ Finset.univ.filter (fun x : α => f x = y), (P.pmf x - Q.pmf x)| := by
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only [FinProb.map]
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x : α => f x = y), |P.pmf x - Q.pmf x| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, |P.pmf x - Q.pmf x| :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- Restrict a vector `v : ι → α` to a coordinate subset `I : Finset ι`. -/
def restrictVec {ι α : Type*} (I : Finset ι) (v : ι → α) : I → α :=
  fun i => v i.1

/-- Marginal distribution `D_I` of a vector distribution `D : FinProb (ι → α)` on `I : Finset ι`. -/
def marginalOn {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [DecidableEq ι]
    (D : FinProb (ι → α)) (I : Finset ι) : FinProb (I → α) :=
  D.map (restrictVec I)

/-- Marginalization never increases statistical distance: `Δ(C_I, D_I) ≤ Δ(C, D)`. -/
theorem tvDist_marginalOn_le {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    [DecidableEq ι] (C D : FinProb (ι → α)) (I : Finset ι) :
    tvDist (marginalOn C I) (marginalOn D I) ≤ tvDist C D :=
  tvDist_map_le C D (restrictVec I)

/-! ## Section 2: Multi-Party & Two-Party Private-Randomness Sampling Protocols -/

/-- General interactive `I`-party private-randomness communication tree for sampling a tuple in
`I → α`. Each party `i : I` holds private randomness `r_i : R i`; internal nodes broadcast one
bit chosen by `sender : I` as a function of `R sender` (and the prior transcript encoded by the
tree path), and leaves output each party's symbol from `R i` (and the transcript leaf). -/
inductive MultiPartySampTree (I : Type*) (R : I → Type*) (α : Type*) : Type _
  | leaf (out : ∀ i : I, R i → α) : MultiPartySampTree I R α
  | sendBit (sender : I) (bit : R sender → Bool)
      (next : Bool → MultiPartySampTree I R α) : MultiPartySampTree I R α

/-- Worst-case bit-transcript length (depth) of a `MultiPartySampTree`. -/
def MultiPartySampTree.depth {I : Type*} {R : I → Type*} {α : Type*} :
    MultiPartySampTree I R α → ℕ
  | .leaf _ => 0
  | .sendBit _ _ next => 1 + max (next false).depth (next true).depth

/-- Deterministic evaluation of a `MultiPartySampTree` on joint private coins `r : ∀ i, R i`. -/
def MultiPartySampTree.eval {I : Type*} {R : I → Type*} {α : Type*} :
    MultiPartySampTree I R α → (∀ i : I, R i) → (I → α)
  | .leaf out, r => fun i => out i (r i)
  | .sendBit sender bit next, r => (next (bit (r sender))).eval r

/-- Output distribution of a `MultiPartySampTree` under independent private coins `coin`. -/
def MultiPartySampTree.outDist {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] {α : Type*} [Fintype α] [DecidableEq α]
    (T : MultiPartySampTree I R α) (coin : ∀ i : I, FinProb (R i)) : FinProb (I → α) :=
  (FinProb.pi coin).map T.eval

/-- Multi-party sampling communication predicate `Samp_ε(D) ≤ c`: there exist finite private coin
spaces `R i`, independent coin laws `coin i`, and an `I`-party communication tree `T` of depth
at most `c` bits whose output distribution satisfies `Δ(T(coin), D) ≤ ε`. -/
def HasMultiPartySampCost {I : Type*} [Fintype I] [DecidableEq I]
    {α : Type*} [Fintype α] [DecidableEq α]
    (D : FinProb (I → α)) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (R : I → Type) (_ : ∀ i : I, Fintype (R i))
    (coin : ∀ i : I, FinProb (R i)) (T : MultiPartySampTree I R α),
    T.depth ≤ c ∧ tvDist (T.outDist coin) D ≤ ε

/-- General interactive two-party private-randomness communication tree for sampling `(α × β)`.
Alice holds private randomness `rA : RA` and Bob holds independent private randomness `rB : RB`. -/
inductive TwoPartySampTree (RA RB α β : Type*) : Type _
  | leaf (outA : RA → α) (outB : RB → β) : TwoPartySampTree RA RB α β
  | aliceBit (bit : RA → Bool) (next : Bool → TwoPartySampTree RA RB α β) :
      TwoPartySampTree RA RB α β
  | bobBit (bit : RB → Bool) (next : Bool → TwoPartySampTree RA RB α β) :
      TwoPartySampTree RA RB α β

/-- Worst-case bit-transcript length (depth) of a `TwoPartySampTree`. -/
def TwoPartySampTree.depth {RA RB α β : Type*} :
    TwoPartySampTree RA RB α β → ℕ
  | .leaf _ _ => 0
  | .aliceBit _ next => 1 + max (next false).depth (next true).depth
  | .bobBit _ next => 1 + max (next false).depth (next true).depth

/-- Deterministic evaluation of a `TwoPartySampTree` on private coins `(rA, rB)`. -/
def TwoPartySampTree.eval {RA RB α β : Type*} :
    TwoPartySampTree RA RB α β → RA → RB → α × β
  | .leaf outA outB, rA, rB => (outA rA, outB rB)
  | .aliceBit bit next, rA, rB => (next (bit rA)).eval rA rB
  | .bobBit bit next, rA, rB => (next (bit rB)).eval rA rB

/-- Output distribution of a `TwoPartySampTree` under independent private coins `(coinA, coinB)`. -/
def TwoPartySampTree.outDist {RA RB α β : Type*}
    [Fintype RA] [Fintype RB] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : TwoPartySampTree RA RB α β) (coinA : FinProb RA) (coinB : FinProb RB) :
    FinProb (α × β) :=
  (coinA.prod coinB).map (fun p => T.eval p.1 p.2)

/-- Local post-processing `(fA, fB)` on a `TwoPartySampTree` without additional communication. -/
def TwoPartySampTree.mapOut {RA RB α β α' β' : Type*}
    (fA : α → α') (fB : β → β') :
    TwoPartySampTree RA RB α β → TwoPartySampTree RA RB α' β'
  | .leaf outA outB => .leaf (fun rA => fA (outA rA)) (fun rB => fB (outB rB))
  | .aliceBit bit next => .aliceBit bit (fun b => (next b).mapOut fA fB)
  | .bobBit bit next => .bobBit bit (fun b => (next b).mapOut fA fB)

/-- Local post-processing preserves exact protocol depth. -/
theorem TwoPartySampTree.depth_mapOut {RA RB α β α' β' : Type*}
    (fA : α → α') (fB : β → β') (T : TwoPartySampTree RA RB α β) :
    (T.mapOut fA fB).depth = T.depth := by
  induction T with
  | leaf _ _ => rfl
  | aliceBit _ _ ih => simp [TwoPartySampTree.mapOut, TwoPartySampTree.depth, ih]
  | bobBit _ _ ih => simp [TwoPartySampTree.mapOut, TwoPartySampTree.depth, ih]

/-- Evaluating `T.mapOut fA fB` applies `Prod.map fA fB` to `T.eval`. -/
theorem TwoPartySampTree.eval_mapOut {RA RB α β α' β' : Type*}
    (fA : α → α') (fB : β → β') (T : TwoPartySampTree RA RB α β) (rA : RA) (rB : RB) :
    (T.mapOut fA fB).eval rA rB = Prod.map fA fB (T.eval rA rB) := by
  induction T with
  | leaf _ _ => rfl
  | aliceBit bit _ ih => exact ih (bit rA)
  | bobBit bit _ ih => exact ih (bit rB)

/-- Two-party sampling communication predicate `Samp_ε(D) ≤ c` for `D : FinProb (α × β)`. -/
def HasTwoPartySampCost {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (D : FinProb (α × β)) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (RA RB : Type) (_ : Fintype RA) (_ : Fintype RB)
    (coinA : FinProb RA) (coinB : FinProb RB) (T : TwoPartySampTree RA RB α β),
    T.depth ≤ c ∧ tvDist (T.outDist coinA coinB) D ≤ ε

/-- Zero-communication local post-processing `(fA, fB)` preserves `HasTwoPartySampCost`. -/
theorem HasTwoPartySampCost.map_prod {α β α' β' : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    {D : FinProb (α × β)} {ε : ℝ} {c : ℕ}
    (h : HasTwoPartySampCost D ε c) (fA : α → α') (fB : β → β') :
    HasTwoPartySampCost (D.map (Prod.map fA fB)) ε c := by
  rcases h with ⟨RA, RB, hFA, hFB, coinA, coinB, T, hdep, htv⟩
  letI := hFA
  letI := hFB
  refine ⟨RA, RB, hFA, hFB, coinA, coinB, T.mapOut fA fB, ?_, ?_⟩
  · rw [TwoPartySampTree.depth_mapOut]
    exact hdep
  · have hout : (T.mapOut fA fB).outDist coinA coinB =
        (T.outDist coinA coinB).map (Prod.map fA fB) := by
      unfold TwoPartySampTree.outDist
      rw [FinProb.map_map]
      congr 1
      funext p
      exact T.eval_mapOut fA fB p.1 p.2
    rw [hout]
    exact (tvDist_map_le _ _ _).trans htv

private def mergeTreeToTwoParty {ι α : Type*} [DecidableEq ι]
    {I I₁ I₂ : Finset ι} (hsub₁ : I₁ ⊆ I) (hsub₂ : I₂ ⊆ I)
    (hun : I = I₁ ∪ I₂) {R : I → Type*} :
    MultiPartySampTree I R α →
      TwoPartySampTree (∀ i : I₁, R ⟨i.1, hsub₁ i.2⟩) (∀ j : I₂, R ⟨j.1, hsub₂ j.2⟩)
        (I₁ → α) (I₂ → α)
  | .leaf out =>
      .leaf (fun rA i => out ⟨i.1, hsub₁ i.2⟩ (rA i))
            (fun rB j => out ⟨j.1, hsub₂ j.2⟩ (rB j))
  | .sendBit sender bit next =>
      if h1 : sender.1 ∈ I₁ then
        .aliceBit (fun rA => bit (rA ⟨sender.1, h1⟩))
          (fun b => mergeTreeToTwoParty hsub₁ hsub₂ hun (next b))
      else
        have h2 : sender.1 ∈ I₂ := by
          have hm : sender.1 ∈ I₁ ∪ I₂ := hun ▸ sender.2
          rcases Finset.mem_union.mp hm with ha | hb
          · exact absurd ha h1
          · exact hb
        .bobBit (fun rB => bit (rB ⟨sender.1, h2⟩))
          (fun b => mergeTreeToTwoParty hsub₁ hsub₂ hun (next b))

private theorem depth_mergeTreeToTwoParty {ι α : Type*} [DecidableEq ι]
    {I I₁ I₂ : Finset ι} (hsub₁ : I₁ ⊆ I) (hsub₂ : I₂ ⊆ I)
    (hun : I = I₁ ∪ I₂) {R : I → Type*} (T : MultiPartySampTree I R α) :
    (mergeTreeToTwoParty hsub₁ hsub₂ hun T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | sendBit sender bit next ih =>
      dsimp only [mergeTreeToTwoParty, MultiPartySampTree.depth]
      split_ifs <;> simp [TwoPartySampTree.depth, ih]

/-- **Party-Merging Reduction (`YZ24` §1):**
Partitioning an `I`-party set into two disjoint subsets `I = I₁ ∪ I₂` compiles any `I`-party
private-randomness sampling protocol of depth `≤ c` and error `≤ ε` for `D` into a two-party
private-randomness sampling protocol of depth `≤ c` and error `≤ ε` for the split pair law. -/
theorem hasMultiPartySampCost_merge_two_party {ι : Type} {α : Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] {I I₁ I₂ : Finset ι}
    (hdisj : Disjoint I₁ I₂) (hun : I = I₁ ∪ I₂)
    {D : FinProb (I → α)} {ε : ℝ} {c : ℕ}
    (h : HasMultiPartySampCost D ε c) :
    let hsub₁ : I₁ ⊆ I := hun ▸ Finset.subset_union_left
    let hsub₂ : I₂ ⊆ I := hun ▸ Finset.subset_union_right
    HasTwoPartySampCost
      (D.map (fun v => (fun i : I₁ => v ⟨i.1, hsub₁ i.2⟩, fun j : I₂ => v ⟨j.1, hsub₂ j.2⟩)))
      ε c := by
  classical
  intro hsub₁ hsub₂
  rcases h with ⟨R, hFR, coin, T, hdep, htv⟩
  letI := hFR
  let RA := ∀ i : I₁, R ⟨i.1, hsub₁ i.2⟩
  let RB := ∀ j : I₂, R ⟨j.1, hsub₂ j.2⟩
  let coinA : FinProb RA := FinProb.pi (fun i : I₁ => coin ⟨i.1, hsub₁ i.2⟩)
  let coinB : FinProb RB := FinProb.pi (fun j : I₂ => coin ⟨j.1, hsub₂ j.2⟩)
  let T₂ := mergeTreeToTwoParty hsub₁ hsub₂ hun T
  refine ⟨RA, RB, inferInstance, inferInstance, coinA, coinB, T₂, ?_, ?_⟩
  · rw [depth_mergeTreeToTwoParty]
    exact hdep
  · let splitOut : (I → α) → (I₁ → α) × (I₂ → α) :=
      fun v => (fun i : I₁ => v ⟨i.1, hsub₁ i.2⟩, fun j : I₂ => v ⟨j.1, hsub₂ j.2⟩)
    let splitCoins : (∀ k : I, R k) ≃ RA × RB :=
      { toFun := fun r => (fun i => r ⟨i.1, hsub₁ i.2⟩, fun j => r ⟨j.1, hsub₂ j.2⟩)
        invFun := fun p k =>
          if hk1 : k.1 ∈ I₁ then p.1 ⟨k.1, hk1⟩
          else
            have hk2 : k.1 ∈ I₂ := by
              have hm : k.1 ∈ I₁ ∪ I₂ := hun ▸ k.2
              exact (Finset.mem_union.mp hm).resolve_left hk1
            p.2 ⟨k.1, hk2⟩
        left_inv := fun r => by
          funext k
          dsimp only
          split_ifs with hk1 <;> rfl
        right_inv := fun p => by
          ext i
          · dsimp only
            simp [i.2]
          · dsimp only
            have hnot1 : i.1 ∉ I₁ := Finset.disjoint_right.mp hdisj i.2
            simp [hnot1] }
    have heval : ∀ (T₀ : MultiPartySampTree I R α) (r : ∀ k : I, R k),
        (mergeTreeToTwoParty hsub₁ hsub₂ hun T₀).eval (splitCoins r).1 (splitCoins r).2 =
          splitOut (T₀.eval r) := by
      intro T₀ r
      induction T₀ with
      | leaf out => rfl
      | sendBit sender bit next ih =>
          dsimp only [mergeTreeToTwoParty, MultiPartySampTree.eval]
          split_ifs with h1
          · exact ih (bit (r sender))
          · exact ih (bit (r sender))
    have hcoin_map : (FinProb.pi coin).map splitCoins = coinA.prod coinB := by
      ext p
      dsimp only [FinProb.map]
      have hfilt : (Finset.univ.filter fun r : ∀ k : I, R k => splitCoins r = p) =
          {splitCoins.symm p} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
               fun h => by rw [h, Equiv.apply_symm_apply]⟩
      rw [hfilt, Finset.sum_singleton]
      dsimp only [FinProb.pi, FinProb.prod, coinA, coinB]
      let emb₁ : I₁ ↪ I := ⟨fun i => ⟨i.1, hsub₁ i.2⟩, fun a b h =>
        Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      let emb₂ : I₂ ↪ I := ⟨fun j => ⟨j.1, hsub₂ j.2⟩, fun a b h =>
        Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      have hdisj_emb : Disjoint (Finset.univ.map emb₁) (Finset.univ.map emb₂) := by
        refine Finset.disjoint_left.mpr ?_
        intro k hk₁ hk₂
        rcases Finset.mem_map.mp hk₁ with ⟨a, _, rfl⟩
        rcases Finset.mem_map.mp hk₂ with ⟨b, _, heq⟩
        have hval : a.1 = b.1 := congrArg (Subtype.val : I → ι) heq.symm
        exact Finset.disjoint_left.mp hdisj a.2 (hval ▸ b.2)
      have hun_emb : Finset.univ.map emb₁ ∪ Finset.univ.map emb₂ = (Finset.univ : Finset I) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
        have hm : k.1 ∈ I₁ ∪ I₂ := hun ▸ k.2
        rcases Finset.mem_union.mp hm with h1 | h2
        · left
          exact ⟨⟨k.1, h1⟩, Subtype.ext rfl⟩
        · right
          exact ⟨⟨k.1, h2⟩, Subtype.ext rfl⟩
      rw [← hun_emb, Finset.prod_union hdisj_emb, Finset.prod_map, Finset.prod_map]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hval : splitCoins.symm p (emb₁ i) = p.1 i := by
          change (if hk1 : i.1 ∈ I₁ then p.1 ⟨i.1, hk1⟩ else _) = p.1 i
          simp only [i.2, ↓reduceDIte]
        rw [hval]
        rfl
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hnot1 : j.1 ∉ I₁ := Finset.disjoint_right.mp hdisj j.2
        have hval : splitCoins.symm p (emb₂ j) = p.2 j := by
          change (if hk1 : j.1 ∈ I₁ then p.1 ⟨j.1, hk1⟩ else _) = p.2 j
          simp only [hnot1, ↓reduceDIte]
          rfl
        rw [hval]
        rfl
    have hout : T₂.outDist coinA coinB = (T.outDist coin).map splitOut := by
      unfold TwoPartySampTree.outDist MultiPartySampTree.outDist
      rw [← hcoin_map, FinProb.map_map, FinProb.map_map]
      congr 1
      funext r
      exact heval T r
    rw [hout]
    exact (tvDist_map_le _ _ _).trans htv

/-! ## Section 3: Indexed `s`-Families, Flowers (`Def 6`), and Repaired `Theorem 7` -/

/-- **Indexed `s`-Family (`Definition 6`):**
An indexed family of sets `S : ι → Finset α` over `I₀ : Finset ι` has set size at most `s` on
every member of `I₀`. Keeping the index set `I₀` explicit prevents set-deduplication collapse
when passing to residual sets `S u \ K`. -/
def IsSFamily {ι α : Type*} (I₀ : Finset ι) (S : ι → Finset α) (s : ℕ) : Prop :=
  ∀ u ∈ I₀, (S u).card ≤ s

/-- **Flower with Kernel `K` (`Definition 6`):**
An indexed subfamily `F : Finset ι` of `(S u)` is a flower with kernel `K : Finset α` if all
pairwise intersections between distinct indices `u ≠ v` in `F` are contained in `K`. -/
def IsFlowerWithKernel {ι α : Type*} [DecidableEq α]
    (F : Finset ι) (S : ι → Finset α) (K : Finset α) : Prop :=
  ∀ u ∈ F, ∀ v ∈ F, u ≠ v → S u ∩ S v ⊆ K

/-- The petal `S u \ K` of index `u` relative to kernel `K`. -/
def petal {ι α : Type*} [DecidableEq α] (S : ι → Finset α) (K : Finset α) (u : ι) : Finset α :=
  S u \ K

/-- Being a flower with kernel `K` is equivalent to having pairwise disjoint petals `S u \ K`. -/
theorem isFlowerWithKernel_iff_disjoint_petals {ι α : Type*} [DecidableEq α]
    (F : Finset ι) (S : ι → Finset α) (K : Finset α) :
    IsFlowerWithKernel F S K ↔
      ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (petal S K u) (petal S K v) := by
  constructor
  · intro h u hu v hv hne
    refine Finset.disjoint_left.mpr fun x hxu hxv => ?_
    have h1 := Finset.mem_sdiff.mp hxu
    have h2 := Finset.mem_sdiff.mp hxv
    exact h1.2 (h u hu v hv hne (Finset.mem_inter.mpr ⟨h1.1, h2.1⟩))
  · intro h u hu v hv hne x hx
    rcases Finset.mem_inter.mp hx with ⟨hxu, hxv⟩
    by_contra hxK
    exact Finset.disjoint_left.mp (h u hu v hv hne)
      (Finset.mem_sdiff.mpr ⟨hxu, hxK⟩) (Finset.mem_sdiff.mpr ⟨hxv, hxK⟩)

private def elemDeg {ι α : Type*} [DecidableEq α]
    (I_t : Finset ι) (R_t : ι → Finset α) (x : α) : ℕ :=
  (I_t.filter fun u => x ∈ R_t u).card

private def heavyElems {ι α : Type*} [DecidableEq α]
    (I_t : Finset ι) (R_t : ι → Finset α) (k s : ℕ) : Finset α :=
  (I_t.biUnion R_t).filter fun x => I_t.card < 2 * k * s * elemDeg I_t R_t x

/-- Double-counting bound on heavy elements: `|H| ≤ 2 * k * s ^ 2` whenever `I_t` is nonempty and
every set in `R_t` on `I_t` has size at most `s`. -/
theorem heavyElems_card_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I_t : Finset ι) (R_t : ι → Finset α) (k s : ℕ)
    (hne : I_t.Nonempty) (hs : IsSFamily I_t R_t s) :
    (heavyElems I_t R_t k s).card ≤ 2 * k * s ^ 2 := by
  let H := heavyElems I_t R_t k s
  let U := I_t.biUnion R_t
  have hpos : 0 < I_t.card := Finset.card_pos.mpr hne
  have hdouble : ∑ x ∈ U, elemDeg I_t R_t x = ∑ u ∈ I_t, (R_t u).card := by
    dsimp only [elemDeg]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.card_filter]
    have hsub : U.filter (fun x => x ∈ R_t u) = R_t u := by
      ext x
      simp only [Finset.mem_filter, U, Finset.mem_biUnion]
      exact ⟨fun h => h.2, fun h => ⟨⟨u, hu, h⟩, h⟩⟩
    rw [hsub]
  have hsum_le : ∑ x ∈ H, elemDeg I_t R_t x ≤ I_t.card * s := by
    calc
      ∑ x ∈ H, elemDeg I_t R_t x
          ≤ ∑ x ∈ U, elemDeg I_t R_t x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ U)
              (fun _ _ _ => Nat.zero_le _)
      _ = ∑ u ∈ I_t, (R_t u).card := hdouble
      _ ≤ ∑ _u ∈ I_t, s := Finset.sum_le_sum fun u hu => hs u hu
      _ = I_t.card * s := by rw [Finset.sum_const, smul_eq_mul]
  have hmul : H.card * I_t.card ≤ (2 * k * s ^ 2) * I_t.card := by
    calc
      H.card * I_t.card
          = ∑ _x ∈ H, I_t.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ H, 2 * k * s * elemDeg I_t R_t x :=
            Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.mp hx).2
      _ = 2 * k * s * ∑ x ∈ H, elemDeg I_t R_t x := (Finset.mul_sum H _ _).symm
      _ ≤ 2 * k * s * (I_t.card * s) := Nat.mul_le_mul_left _ hsum_le
      _ = (2 * k * s ^ 2) * I_t.card := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Empty-set-safe greedy light-petal extraction: when every set in `F0 ⊆ I_t` is disjoint from
`heavyElems I_t R_t k s`, `2 * k ≤ I_t.card`, and `I_t.card ≤ 2 * F0.card`, there exists a
size-`k` subset `F ⊆ F0` whose residual sets `R_t u` are pairwise disjoint. -/
theorem greedy_disjoint_light_petals {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I_t F0 : Finset ι) (R_t : ι → Finset α) (k s : ℕ)
    (hs_pos : 0 < s) (hF0_sub : F0 ⊆ I_t) (hs : IsSFamily I_t R_t s)
    (hlight : ∀ u ∈ F0, Disjoint (R_t u) (heavyElems I_t R_t k s))
    (hnt_lb : 2 * k ≤ I_t.card) (hF0_lb : I_t.card ≤ 2 * F0.card) :
    ∃ F : Finset ι, F ⊆ F0 ∧ F.card = k ∧ IsFlowerWithKernel F R_t ∅ := by
  let blockedBy : ι → Finset ι := fun u =>
    insert u (F0.filter fun v => (R_t u ∩ R_t v).Nonempty)
  -- Key empty-set-safe bound: for every `u ∈ F0`, `k * (blockedBy u).card ≤ F0.card`.
  have hblk_le : ∀ u ∈ F0, k * (blockedBy u).card ≤ F0.card := by
    intro u hu
    by_cases hne : (R_t u).Nonempty
    · have hu_in : u ∈ F0.filter (fun v => (R_t u ∩ R_t v).Nonempty) := by
        refine Finset.mem_filter.mpr ⟨hu, ?_⟩
        rwa [Finset.inter_self]
      have heq : blockedBy u = F0.filter (fun v => (R_t u ∩ R_t v).Nonempty) :=
        Finset.insert_eq_of_mem hu_in
      have hsub_union : F0.filter (fun v => (R_t u ∩ R_t v).Nonempty) ⊆
          (R_t u).biUnion (fun x => I_t.filter fun v => x ∈ R_t v) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvF0, ⟨x, hx⟩⟩
        rcases Finset.mem_inter.mp hx with ⟨hxu, hxv⟩
        exact Finset.mem_biUnion.mpr ⟨x, hxu, Finset.mem_filter.mpr ⟨hF0_sub hvF0, hxv⟩⟩
      have hcard_sum : (blockedBy u).card ≤ ∑ x ∈ R_t u, elemDeg I_t R_t x := by
        rw [heq]
        exact (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
      have hdeg_le : ∀ x ∈ R_t u, 2 * k * s * elemDeg I_t R_t x ≤ I_t.card := by
        intro x hx
        have hxU : x ∈ I_t.biUnion R_t := Finset.mem_biUnion.mpr ⟨u, hF0_sub hu, hx⟩
        have hxnotH : x ∉ heavyElems I_t R_t k s :=
          Finset.disjoint_left.mp (hlight u hu) hx
        by_contra hgt
        exact hxnotH (Finset.mem_filter.mpr ⟨hxU, Nat.lt_of_not_ge hgt⟩)
      have h2ks : 2 * k * s * (blockedBy u).card ≤ s * (2 * F0.card) := by
        calc
          2 * k * s * (blockedBy u).card
              ≤ 2 * k * s * ∑ x ∈ R_t u, elemDeg I_t R_t x :=
                Nat.mul_le_mul_left _ hcard_sum
          _ = ∑ x ∈ R_t u, 2 * k * s * elemDeg I_t R_t x := Finset.mul_sum _ _ _
          _ ≤ ∑ _x ∈ R_t u, I_t.card := Finset.sum_le_sum hdeg_le
          _ = (R_t u).card * I_t.card := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ s * I_t.card := Nat.mul_le_mul_right _ (hs u (hF0_sub hu))
          _ ≤ s * (2 * F0.card) := Nat.mul_le_mul_left _ hF0_lb
      have h2k : 2 * (k * (blockedBy u).card) ≤ 2 * F0.card := by
        have h1 : s * (2 * (k * (blockedBy u).card)) ≤ s * (2 * F0.card) := by
          linarith
        exact Nat.le_of_mul_le_mul_left h1 hs_pos
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hempty : F0.filter (fun v => (R_t u ∩ R_t v).Nonempty) = ∅ := by
        ext v
        simp [hne]
      have hcard1 : (blockedBy u).card = 1 := by simp [blockedBy, hempty]
      rw [hcard1]
      omega
  -- Inductive greedy construction of `j` pairwise-disjoint indices for `j ≤ k`.
  have hstep : ∀ j ≤ k, ∃ J : Finset ι,
      J ⊆ F0 ∧ J.card = j ∧ IsFlowerWithKernel J R_t ∅ := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨∅, Finset.empty_subset _, Finset.card_empty, ?_⟩
        intro u hu
        exact absurd hu (Finset.notMem_empty u)
    | succ j ih =>
        intro hjk
        obtain ⟨J, hJF0, hJcard, hJfl⟩ := ih (Nat.le_of_succ_le hjk)
        let B := J.biUnion blockedBy
        have hBF0 : B ⊆ F0 := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨u, huJ, hvu⟩
          rcases Finset.mem_insert.mp hvu with rfl | hv'
          · exact hJF0 huJ
          · exact (Finset.mem_filter.mp hv').1
        have hk_pos : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ j) hjk
        have hF0_pos : 0 < F0.card := by omega
        have hkB : k * B.card < k * F0.card := by
          calc
            k * B.card ≤ k * ∑ u ∈ J, (blockedBy u).card :=
              Nat.mul_le_mul_left k Finset.card_biUnion_le
            _ = ∑ u ∈ J, k * (blockedBy u).card := Finset.mul_sum _ _ _
            _ ≤ ∑ _u ∈ J, F0.card := Finset.sum_le_sum fun u hu => hblk_le u (hJF0 hu)
            _ = j * F0.card := by rw [Finset.sum_const, hJcard, smul_eq_mul]
            _ < k * F0.card := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_succ_le hjk) hF0_pos
        have hBlt : B.card < F0.card := Nat.lt_of_mul_lt_mul_left hkB
        have hdiff_ne : (F0 \ B).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : F0 ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hemp
          exact Nat.not_le_of_gt hBlt (Finset.card_le_card hsub)
        obtain ⟨w, hw⟩ := hdiff_ne
        rcases Finset.mem_sdiff.mp hw with ⟨hwF0, hwB⟩
        have hw_notin_J : w ∉ J := by
          intro hwJ
          exact hwB (Finset.mem_biUnion.mpr ⟨w, hwJ, Finset.mem_insert_self w _⟩)
        have hw_disj : ∀ u ∈ J, R_t u ∩ R_t w ⊆ ∅ := by
          intro u huJ x hx
          exfalso
          apply hwB
          refine Finset.mem_biUnion.mpr ⟨u, huJ, Finset.mem_insert_of_mem ?_⟩
          exact Finset.mem_filter.mpr ⟨hwF0, ⟨x, hx⟩⟩
        refine ⟨insert w J, Finset.insert_subset_iff.mpr ⟨hwF0, hJF0⟩, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hw_notin_J, hJcard]
        · intro u hu v hv hne
          rcases Finset.mem_insert.mp hu with rfl | huJ <;>
            rcases Finset.mem_insert.mp hv with rfl | hvJ
          · exact absurd rfl hne
          · rw [Finset.inter_comm]
            exact hw_disj v hvJ
          · exact hw_disj u huJ
          · exact hJfl u huJ v hvJ hne
  exact hstep k le_rfl

/-- Pure natural-number hypergeometric ratio inequality with integer floor `m = h / s`:
when `2 * s ^ 2 ≤ h`, `H_card ≤ 2 * k * s ^ 2`, `m = h / s`, `m < H_card`, and `i ≤ s`,
`h ^ i * Nat.choose H_card m ≤ (4 * k * s ^ 3) ^ i * Nat.choose (H_card - i) (m - i)`. -/
theorem choose_ratio_heavy_pow {H_card s k h i : ℕ}
    (hs_pos : 0 < s) (hh : 2 * s ^ 2 ≤ h) (hH : H_card ≤ 2 * k * s ^ 2)
    (hm_lt : h / s < H_card) (hi : i ≤ s) :
    h ^ i * Nat.choose H_card (h / s) ≤
      (4 * k * s ^ 3) ^ i * Nat.choose (H_card - i) (h / s - i) := by
  let m := h / s
  change h ^ i * Nat.choose H_card m ≤ (4 * k * s ^ 3) ^ i * Nat.choose (H_card - i) (m - i)
  have hm_ge_s : s ≤ m := by
    have h1 : s * s ≤ h := by nlinarith
    exact (Nat.le_div_iff_mul_le hs_pos).mpr h1
  induction i with
  | zero => simp
  | succ j ih =>
      have hj_lt_s : j < s := Nat.lt_of_succ_le hi
      have hj_le_s : j ≤ s := le_of_lt hj_lt_s
      have ih_j := ih hj_le_s
      have hmj_pos : 1 ≤ m - j := by omega
      have hHj_pos : 0 < H_card - j := by omega
      have hdiv_gt : h < (m + 1) * s := by
        dsimp only [m]
        rw [add_mul, one_mul, mul_comm (h / s) s]
        have hmod := Nat.div_add_mod h s
        have hlt := Nat.mod_lt h hs_pos
        omega
      -- Key floor slack: `2 * s * (m - j) ≥ h` for all `j < s` when `2 * s ^ 2 ≤ h`.
      have h2sm : h ≤ 2 * s * (m - j) := by
        have h1 : (m + 1) * s ≤ s * (m - j) + s ^ 2 := by
          have hmj_lb : m + 1 ≤ (m - j) + s := by omega
          calc
            (m + 1) * s = s * (m + 1) := mul_comm _ _
            _ ≤ s * ((m - j) + s) := Nat.mul_le_mul_left s hmj_lb
            _ = s * (m - j) + s ^ 2 := by ring
        nlinarith
      have hcross : h * (H_card - j) ≤ (4 * k * s ^ 3) * (m - j) := by
        calc
          h * (H_card - j) ≤ (2 * s * (m - j)) * (2 * k * s ^ 2) :=
            Nat.mul_le_mul h2sm (Nat.le_trans (Nat.sub_le H_card j) hH)
          _ = (4 * k * s ^ 3) * (m - j) := by ring
      -- Absorption identity: `(H_card - j) * choose (H_card - j - 1) (m - j - 1) = ...`.
      have habsorb :
          (H_card - j) * Nat.choose (H_card - (j + 1)) (m - (j + 1)) =
            Nat.choose (H_card - j) (m - j) * (m - j) := by
        have hN : H_card - j = (H_card - (j + 1)) + 1 := by omega
        have hK : m - j = (m - (j + 1)) + 1 := by omega
        rw [hN, hK]
        exact Nat.add_one_mul_choose_eq (H_card - (j + 1)) (m - (j + 1))
      have hstep_cancel :
          h * Nat.choose (H_card - j) (m - j) ≤
            (4 * k * s ^ 3) * Nat.choose (H_card - (j + 1)) (m - (j + 1)) := by
        apply Nat.le_of_mul_le_mul_left _ hHj_pos
        calc
          (H_card - j) * (h * Nat.choose (H_card - j) (m - j))
              = (h * (H_card - j)) * Nat.choose (H_card - j) (m - j) := by ring
          _ ≤ ((4 * k * s ^ 3) * (m - j)) * Nat.choose (H_card - j) (m - j) :=
              Nat.mul_le_mul_right _ hcross
          _ = (4 * k * s ^ 3) * (Nat.choose (H_card - j) (m - j) * (m - j)) := by ring
          _ = (4 * k * s ^ 3) * ((H_card - j) *
                Nat.choose (H_card - (j + 1)) (m - (j + 1))) := by rw [← habsorb]
          _ = (H_card - j) * ((4 * k * s ^ 3) *
                Nat.choose (H_card - (j + 1)) (m - (j + 1))) := by ring
      calc
        h ^ (j + 1) * Nat.choose H_card m
            = h * (h ^ j * Nat.choose H_card m) := by ring
        _ ≤ h * ((4 * k * s ^ 3) ^ j * Nat.choose (H_card - j) (m - j)) :=
            Nat.mul_le_mul_left h ih_j
        _ = (4 * k * s ^ 3) ^ j * (h * Nat.choose (H_card - j) (m - j)) := by ring
        _ ≤ (4 * k * s ^ 3) ^ j *
              ((4 * k * s ^ 3) * Nat.choose (H_card - (j + 1)) (m - (j + 1))) :=
            Nat.mul_le_mul_left _ hstep_cancel
        _ = (4 * k * s ^ 3) ^ (j + 1) * Nat.choose (H_card - (j + 1)) (m - (j + 1)) := by ring

/-- Counting subsets `H_t ∈ H.powersetCard m` containing a fixed `i`-element subset `A ⊆ H`. -/
private theorem card_powersetCard_supset {α : Type*} [DecidableEq α]
    {H A : Finset α} {m : ℕ} (hAH : A ⊆ H) (hAm : A.card ≤ m) :
    ((H.powersetCard m).filter (fun Ht => A ⊆ Ht)).card =
      Nat.choose (H.card - A.card) (m - A.card) := by
  rw [← Finset.card_sdiff_of_subset hAH, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun Ht _ => Ht \ A) ?_ ?_ ?_
  · intro Ht hHt
    rcases Finset.mem_filter.mp hHt with ⟨hmem, hsub⟩
    rcases Finset.mem_powersetCard.mp hmem with ⟨hHtH, hcard⟩
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hHtH (Finset.Subset.refl A), ?_⟩
    rw [Finset.card_sdiff_of_subset hsub, hcard]
  · intro Ht₁ h₁ Ht₂ h₂ heq
    have hsub₁ := (Finset.mem_filter.mp h₁).2
    have hsub₂ := (Finset.mem_filter.mp h₂).2
    calc
      Ht₁ = (Ht₁ \ A) ∪ A := (Finset.sdiff_union_of_subset hsub₁).symm
      _ = (Ht₂ \ A) ∪ A := by rw [heq]
      _ = Ht₂ := Finset.sdiff_union_of_subset hsub₂
  · intro B hB
    rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
    have hdisj : Disjoint B A :=
      Finset.disjoint_left.mpr fun x hxB hxA => (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
    refine ⟨B ∪ A, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.subset_union_right⟩
      · exact Finset.union_subset (hBsub.trans Finset.sdiff_subset) hAH
      · rw [Finset.card_union_of_disjoint hdisj, hBcard, Nat.sub_add_cancel hAm]
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hnA⟩ => h.resolve_right hnA,
             fun hxB => ⟨Or.inl hxB, Finset.disjoint_left.mp hdisj hxB⟩⟩

/-- Strong width induction for `Theorem 7`: from an indexed `w`-family `(I_t, R_t)` (`w ≤ s`) of
size `|I_t| ≥ (8 k s^4 / h)^w * (2 k)`, at most `r ≤ w` heavy-removal rounds of size `≤ h / s`
produce a `k`-petal flower with kernel of size at most `r * (h / s)`. -/
private theorem flower_width_induction {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {s k h : ℕ} (hs_pos : 0 < s) (hk_pos : 0 < k)
    (hh_lb : 2 * s ^ 2 ≤ h) (hh_ub : h ≤ 4 * k * s ^ 3) :
    ∀ w : ℕ, w ≤ s → ∀ (I_t : Finset ι) (R_t : ι → Finset α),
      IsSFamily I_t R_t w →
      ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ w * (2 * (k : ℝ)) ≤ (I_t.card : ℝ) →
      ∃ (F : Finset ι) (K' : Finset α) (r : ℕ),
        r ≤ w ∧ K'.card ≤ r * (h / s) ∧ F ⊆ I_t ∧ F.card = k ∧
        IsFlowerWithKernel F R_t K' := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
  intro hws I_t R_t hfam hcard_lb
  have hh_pos : 0 < h := by nlinarith
  have hh_pos_r : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
  have hratio_ge1 : (1 : ℝ) ≤ (8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ) := by
    rw [le_div_iff₀ hh_pos_r, one_mul]
    have hnat : h ≤ 8 * k * s ^ 4 := by
      calc
        h ≤ 4 * k * s ^ 3 := hh_ub
        _ ≤ 4 * k * s ^ 3 * (2 * s) := Nat.le_mul_of_pos_right _ (by omega)
        _ = 8 * k * s ^ 4 := by ring
    exact_mod_cast hnat
  have hpow_ge1 : (1 : ℝ) ≤ ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ w :=
    one_le_pow₀ hratio_ge1
  have hnt_ge_2k_r : 2 * (k : ℝ) ≤ (I_t.card : ℝ) := by
    calc
      2 * (k : ℝ) = 1 * (2 * (k : ℝ)) := (one_mul _).symm
      _ ≤ ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ w * (2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_ge1 (by positivity)
      _ ≤ (I_t.card : ℝ) := hcard_lb
  have hnt_ge_2k : 2 * k ≤ I_t.card := by exact_mod_cast hnt_ge_2k_r
  have hIne : I_t.Nonempty := Finset.card_pos.mp (by omega)
  let H := heavyElems I_t R_t k s
  let F_part : ℕ → Finset ι := fun i => I_t.filter fun u => (R_t u ∩ H).card = i
  have hfam_s : IsSFamily I_t R_t s := fun u hu => (hfam u hu).trans hws
  by_cases hstop : I_t.card ≤ 2 * (F_part 0).card
  · -- Case 1: `|F_{t,0}| ≥ n_t / 2`; greedily extract `k` disjoint light sets (`r = 0`).
    have hlight : ∀ u ∈ F_part 0, Disjoint (R_t u) H := by
      intro u hu
      have hc0 : (R_t u ∩ H).card = 0 := (Finset.mem_filter.mp hu).2
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hc0)
    obtain ⟨F, hFF0, hFcard, hFfl⟩ := greedy_disjoint_light_petals I_t (F_part 0) R_t k s
      hs_pos (Finset.filter_subset _ I_t) hfam_s hlight hnt_ge_2k hstop
    exact ⟨F, ∅, 0, Nat.zero_le w, by simp, hFF0.trans (Finset.filter_subset _ I_t),
      hFcard, hFfl⟩
  · -- Case 2: `2 * |F_{t,0}| < n_t`; find `1 ≤ i ≤ w` with `2 * s * |F_{t,i}| ≥ n_t`.
    have hw_pos : 0 < w := by
      by_contra hw0
      have hw_eq : w = 0 := by omega
      have hF0_eq : F_part 0 = I_t := by
        ext u
        simp only [F_part, Finset.mem_filter, and_iff_left_iff_imp]
        intro hu
        have h0 : (R_t u).card ≤ 0 := hw_eq ▸ hfam u hu
        have hsub : (R_t u ∩ H).card ≤ (R_t u).card := Finset.card_le_card Finset.inter_subset_left
        omega
      rw [hF0_eq] at hstop
      omega
    have hpart_sum : ∑ i ∈ Finset.range (w + 1), (F_part i).card = I_t.card := by
      have hbi : (Finset.range (w + 1)).biUnion F_part = I_t := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_range, F_part, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hu, _⟩ => hu, fun hu => ⟨(R_t u ∩ H).card, ?_, hu, rfl⟩⟩
        have hle : (R_t u ∩ H).card ≤ w :=
          (Finset.card_le_card Finset.inter_subset_left).trans (hfam u hu)
        omega
      rw [← hbi, Finset.card_biUnion]
      intro i₁ _ i₂ _ hne
      refine Finset.disjoint_filter.mpr fun u _ h1 h2 => hne (h1.symm.trans h2)
    have hsplit_range : ∑ i ∈ Finset.range (w + 1), (F_part i).card =
        (F_part 0).card + ∑ j ∈ Finset.range w, (F_part (j + 1)).card := by
      rw [Finset.sum_range_succ']
      ring
    have hsum_pos_gt : I_t.card < 2 * ∑ j ∈ Finset.range w, (F_part (j + 1)).card := by
      omega
    have hex_i : ∃ i : ℕ, 1 ≤ i ∧ i ≤ w ∧ I_t.card ≤ 2 * s * (F_part i).card := by
      by_contra hnone
      simp only [not_exists, not_and, not_le] at hnone
      have h1 : ∑ j ∈ Finset.range w, 2 * w * (F_part (j + 1)).card <
          ∑ _j ∈ Finset.range w, I_t.card := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
        intro j hj
        have hjw : j + 1 ≤ w := by have := Finset.mem_range.mp hj; omega
        calc
          2 * w * (F_part (j + 1)).card ≤ 2 * s * (F_part (j + 1)).card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hws)
          _ < I_t.card := hnone (j + 1) (by omega) hjw
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
      nlinarith
    rcases hex_i with ⟨i, hi1, hiw, hFi_lb⟩
    let m := h / s
    have hH_le : H.card ≤ 2 * k * s ^ 2 := heavyElems_card_le I_t R_t k s hIne hfam_s
    -- Choose `Ht ⊆ H` with `Ht.card ≤ m` and `|I_{t+1}| ≥ (h / (4 k s^3))^i * |F_{t,i}|`.
    have hex_Ht : ∃ Ht : Finset α, Ht ⊆ H ∧ Ht.card ≤ m ∧
        (((h : ℝ) / (4 * (k : ℝ) * (s : ℝ) ^ 3)) ^ i * ((F_part i).card : ℝ) ≤
          (((F_part i).filter fun u => R_t u ∩ H ⊆ Ht).card : ℝ)) := by
      by_cases hHm : H.card ≤ m
      · refine ⟨H, Finset.Subset.refl H, hHm, ?_⟩
        have hfilt_eq : ((F_part i).filter fun u => R_t u ∩ H ⊆ H) = F_part i :=
          Finset.filter_true_of_mem fun _ _ => Finset.inter_subset_right
        rw [hfilt_eq]
        have hfrac_le1 : (h : ℝ) / (4 * (k : ℝ) * (s : ℝ) ^ 3) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast hh_ub
        have hpow_le1 : ((h : ℝ) / (4 * (k : ℝ) * (s : ℝ) ^ 3)) ^ i ≤ 1 :=
          pow_le_one₀ (by positivity) hfrac_le1
        calc
          ((h : ℝ) / (4 * (k : ℝ) * (s : ℝ) ^ 3)) ^ i * ((F_part i).card : ℝ)
              ≤ 1 * ((F_part i).card : ℝ) :=
                mul_le_mul_of_nonneg_right hpow_le1 (Nat.cast_nonneg _)
          _ = ((F_part i).card : ℝ) := one_mul _
      · have hm_lt : m < H.card := Nat.lt_of_not_ge hHm
        let ℋ := H.powersetCard m
        have hℋ_card : ℋ.card = Nat.choose H.card m := Finset.card_powersetCard m H
        have hℋ_ne : ℋ.Nonempty := by
          rw [← Finset.card_pos, hℋ_card]
          exact Nat.choose_pos (le_of_lt hm_lt)
        obtain ⟨Ht, hHt_mem, hHt_max⟩ := Finset.exists_max_image ℋ
          (fun Ht => ((F_part i).filter fun u => R_t u ∩ H ⊆ Ht).card) hℋ_ne
        rcases Finset.mem_powersetCard.mp hHt_mem with ⟨hHt_sub, hHt_card⟩
        refine ⟨Ht, hHt_sub, le_of_eq hHt_card, ?_⟩
        have hm_ge_i : i ≤ m := by
          have hs_le_m : s ≤ m := (Nat.le_div_iff_mul_le hs_pos).mpr (by nlinarith)
          exact hiw.trans (hws.trans hs_le_m)
        have hdouble : ∑ C ∈ ℋ, ((F_part i).filter fun u => R_t u ∩ H ⊆ C).card =
            (F_part i).card * Nat.choose (H.card - i) (m - i) := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          have hper_u : ∀ u ∈ F_part i,
              (∑ C ∈ ℋ, if R_t u ∩ H ⊆ C then 1 else 0) = Nat.choose (H.card - i) (m - i) := by
            intro u hu
            rw [← Finset.card_filter]
            have hAcard : (R_t u ∩ H).card = i := (Finset.mem_filter.mp hu).2
            have hc := card_powersetCard_supset
              (Finset.inter_subset_right : R_t u ∩ H ⊆ H) (hAcard ▸ hm_ge_i)
            simpa only [ℋ, hAcard] using hc
          rw [Finset.sum_congr rfl hper_u, Finset.sum_const, smul_eq_mul]
        have havg_nat : (F_part i).card * Nat.choose (H.card - i) (m - i) ≤
            Nat.choose H.card m * ((F_part i).filter fun u => R_t u ∩ H ⊆ Ht).card := by
          rw [← hdouble, ← hℋ_card]
          calc
            ∑ C ∈ ℋ, ((F_part i).filter fun u => R_t u ∩ H ⊆ C).card
                ≤ ∑ _C ∈ ℋ, ((F_part i).filter fun u => R_t u ∩ H ⊆ Ht).card :=
                  Finset.sum_le_sum fun C hC => hHt_max C hC
            _ = ℋ.card * ((F_part i).filter fun u => R_t u ∩ H ⊆ Ht).card := by
                  rw [Finset.sum_const, smul_eq_mul]
        have hchoose_pow :
            h ^ i * Nat.choose H.card m ≤
              (4 * k * s ^ 3) ^ i * Nat.choose (H.card - i) (m - i) :=
          choose_ratio_heavy_pow hs_pos hh_lb hH_le hm_lt (hiw.trans hws)
        have hcomb_nat :
            (F_part i).card * (h ^ i * Nat.choose H.card m) ≤
              ((4 * k * s ^ 3) ^ i * Nat.choose H.card m) *
                ((F_part i).filter fun u => R_t u ∩ H ⊆ Ht).card := by
          calc
            (F_part i).card * (h ^ i * Nat.choose H.card m)
                ≤ (F_part i).card * ((4 * k * s ^ 3) ^ i * Nat.choose (H.card - i) (m - i)) :=
                  Nat.mul_le_mul_left _ hchoose_pow
            _ = (4 * k * s ^ 3) ^ i * ((F_part i).card * Nat.choose (H.card - i) (m - i)) := by
                  ring
            _ ≤ (4 * k * s ^ 3) ^ i *
                  (Nat.choose H.card m * ((F_part i).filter fun u => R_t u ∩ H ⊆ Ht).card) :=
                  Nat.mul_le_mul_left _ havg_nat
            _ = ((4 * k * s ^ 3) ^ i * Nat.choose H.card m) *
                  ((F_part i).filter fun u => R_t u ∩ H ⊆ Ht).card := by ring
        have hch_pos : (0 : ℝ) < (Nat.choose H.card m : ℝ) := by
          exact_mod_cast Nat.choose_pos (le_of_lt hm_lt)
        have hden_pos : (0 : ℝ) < (4 * (k : ℝ) * (s : ℝ) ^ 3) ^ i := by positivity
        have hcomb_r :
            ((F_part i).card : ℝ) * (h : ℝ) ^ i * (Nat.choose H.card m : ℝ) ≤
              (4 * (k : ℝ) * (s : ℝ) ^ 3) ^ i *
                (((F_part i).filter fun u => R_t u ∩ H ⊆ Ht).card : ℝ) *
                (Nat.choose H.card m : ℝ) := by
          have h1 : (((F_part i).card * (h ^ i * Nat.choose H.card m) : ℕ) : ℝ) ≤
              ((((4 * k * s ^ 3) ^ i * Nat.choose H.card m) *
                ((F_part i).filter fun u => R_t u ∩ H ⊆ Ht).card : ℕ) : ℝ) := by
            exact_mod_cast hcomb_nat
          push_cast at h1
          linarith
        have hcancel_ch :
            ((F_part i).card : ℝ) * (h : ℝ) ^ i ≤
              (4 * (k : ℝ) * (s : ℝ) ^ 3) ^ i *
                (((F_part i).filter fun u => R_t u ∩ H ⊆ Ht).card : ℝ) :=
          le_of_mul_le_mul_right hcomb_r hch_pos
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        linarith
    rcases hex_Ht with ⟨Ht, hHt_sub, hHt_card, hInext_lb⟩
    let I_next := (F_part i).filter fun u => R_t u ∩ H ⊆ Ht
    let R_next : ι → Finset α := fun u => R_t u \ Ht
    have hfam_next : IsSFamily I_next R_next (w - i) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huFi, huSub⟩
      rcases Finset.mem_filter.mp huFi with ⟨huIt, huInter⟩
      have hinter_eq : R_t u ∩ Ht = R_t u ∩ H := by
        apply Finset.Subset.antisymm
        · exact Finset.inter_subset_inter_left hHt_sub
        · intro x hx
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, huSub hx⟩
      have hcard_sdiff : (R_t u \ Ht).card = (R_t u).card - i := by
        rw [Finset.card_sdiff, Finset.inter_comm, hinter_eq, huInter]
      rw [hcard_sdiff]
      exact Nat.sub_le_sub_right (hfam u huIt) i
    have hcard_next :
        ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ (w - i) * (2 * (k : ℝ)) ≤
          (I_next.card : ℝ) := by
      have hFi_r : (I_t.card : ℝ) / (2 * (s : ℝ)) ≤ ((F_part i).card : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hcast : (I_t.card : ℝ) ≤ (2 * (s : ℝ)) * ((F_part i).card : ℝ) := by
          have h1 : (I_t.card : ℝ) ≤ ((2 * s * (F_part i).card : ℕ) : ℝ) := by
            exact_mod_cast hFi_lb
          push_cast at h1
          linarith
        linarith
      have h2s_pow : (2 * (s : ℝ)) ≤ (2 * (s : ℝ)) ^ i := by
        calc
          2 * (s : ℝ) = (2 * (s : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (2 * (s : ℝ)) ^ i := pow_le_pow_right₀ (by
                have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
                linarith) hi1
      have hstep_r :
          ((h : ℝ) / (8 * (k : ℝ) * (s : ℝ) ^ 4)) ^ i * (I_t.card : ℝ) ≤
            (I_next.card : ℝ) := by
        calc
          ((h : ℝ) / (8 * (k : ℝ) * (s : ℝ) ^ 4)) ^ i * (I_t.card : ℝ)
              = ((h : ℝ) / (4 * (k : ℝ) * (s : ℝ) ^ 3)) ^ i *
                  ((I_t.card : ℝ) / (2 * (s : ℝ)) ^ i) := by
                rw [div_pow, div_pow]
                have hden : (8 * (k : ℝ) * (s : ℝ) ^ 4) ^ i =
                    (4 * (k : ℝ) * (s : ℝ) ^ 3) ^ i * (2 * (s : ℝ)) ^ i := by
                  rw [← mul_pow]
                  congr 1
                  ring
                rw [hden]
                ring
          _ ≤ ((h : ℝ) / (4 * (k : ℝ) * (s : ℝ) ^ 3)) ^ i *
                ((I_t.card : ℝ) / (2 * (s : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2s_pow
          _ ≤ ((h : ℝ) / (4 * (k : ℝ) * (s : ℝ) ^ 3)) ^ i * ((F_part i).card : ℝ) :=
                mul_le_mul_of_nonneg_left hFi_r (by positivity)
          _ ≤ (I_next.card : ℝ) := hInext_lb
      have hw_split : ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ w =
          ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ i *
            ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ (w - i) := by
        rw [← pow_add, Nat.add_sub_of_le hiw]
      have hcancel :
          ((h : ℝ) / (8 * (k : ℝ) * (s : ℝ) ^ 4)) ^ i *
            ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ i = 1 := by
        have h8ks : (8 * (k : ℝ) * (s : ℝ) ^ 4) ≠ 0 := by positivity
        have hh0 : (h : ℝ) ≠ 0 := ne_of_gt hh_pos_r
        rw [← mul_pow]
        field_simp
        exact one_pow i
      calc
        ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ (w - i) * (2 * (k : ℝ))
            = ((h : ℝ) / (8 * (k : ℝ) * (s : ℝ) ^ 4)) ^ i *
                (((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ w * (2 * (k : ℝ))) := by
              rw [hw_split]
              calc
                ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ (w - i) * (2 * (k : ℝ))
                    = 1 * (((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ (w - i) * (2 * (k : ℝ))) :=
                      (one_mul _).symm
                _ = (((h : ℝ) / (8 * (k : ℝ) * (s : ℝ) ^ 4)) ^ i *
                      ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ i) *
                      (((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ (w - i) * (2 * (k : ℝ))) := by
                      rw [hcancel]
                _ = _ := by ring
        _ ≤ ((h : ℝ) / (8 * (k : ℝ) * (s : ℝ) ^ 4)) ^ i * (I_t.card : ℝ) :=
              mul_le_mul_of_nonneg_left hcard_lb (by positivity)
        _ ≤ (I_next.card : ℝ) := hstep_r
    have hlt_w : w - i < w := by omega
    obtain ⟨F, K'', r', hr'_le, hK''_le, hF_sub, hF_card, hF_fl⟩ :=
      ih (w - i) hlt_w ((Nat.sub_le w i).trans hws) I_next R_next hfam_next hcard_next
    refine ⟨F, Ht ∪ K'', r' + 1, by omega, ?_, ?_, hF_card, ?_⟩
    · calc
        (Ht ∪ K'').card ≤ Ht.card + K''.card := Finset.card_union_le Ht K''
        _ ≤ m + r' * m := Nat.add_le_add hHt_card hK''_le
        _ = (r' + 1) * m := by ring
    · exact hF_sub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ I_t))
    · intro u hu v hv hne x hx
      rcases Finset.mem_inter.mp hx with ⟨hxu, hxv⟩
      by_cases hxHt : x ∈ Ht
      · exact Finset.mem_union_left K'' hxHt
      · refine Finset.mem_union_right Ht (hF_fl u hu v hv hne ?_)
        exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxu, hxHt⟩,
                                    Finset.mem_sdiff.mpr ⟨hxv, hxHt⟩⟩

/-- **Repaired `Theorem 7` — Flower with Small Kernel (`Yu & Zhan 2024`, §2):**
For all `s, k > 0` and `2 * s ^ 2 ≤ h ≤ 4 * k * s ^ 3`, if `|I₀| ≥ (8 k s^4 / h)^s * (2 k)`,
then every indexed `s`-family `S : ι → Finset α` over `I₀` contains a `k`-petal flower `F ⊆ I₀`
(`|F| = k`) with kernel `K : Finset α` satisfying `|K| ≤ h`. -/
theorem yz24_theorem7_flower_small_kernel {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {I₀ : Finset ι} {S : ι → Finset α} {s k h : ℕ}
    (hs_pos : 0 < s) (hk_pos : 0 < k)
    (hh_lb : 2 * s ^ 2 ≤ h) (hh_ub : h ≤ 4 * k * s ^ 3)
    (hfam : IsSFamily I₀ S s)
    (hn : ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ s * (2 * (k : ℝ)) ≤ (I₀.card : ℝ)) :
    ∃ (F : Finset ι) (K : Finset α),
      F ⊆ I₀ ∧ F.card = k ∧ K.card ≤ h ∧ IsFlowerWithKernel F S K := by
  obtain ⟨F, K, r, hr_le, hK_le, hF_sub, hF_card, hF_fl⟩ :=
    flower_width_induction hs_pos hk_pos hh_lb hh_ub s le_rfl I₀ S hfam hn
  refine ⟨F, K, hF_sub, hF_card, ?_, hF_fl⟩
  calc
    K.card ≤ r * (h / s) := hK_le
    _ ≤ s * (h / s) := Nat.mul_le_mul_right _ hr_le
    _ ≤ h := Nat.mul_div_le h s

/-- **Necessity of the Upper Guard `h ≤ 4 * k * s ^ 3` in `Theorem 7`:**
At `s = 1, k = 10, h = 100, n = 8` (and at `h = 200, n = 8` for the `2 * k`-scaled bound), every
printed numerical premise without `h ≤ 4 * k * s ^ 3` holds, yet no `8`-element indexed `1`-family
can contain a `10`-petal flower. -/
theorem theorem7_missing_upper_h_counterexample {α : Type*} [DecidableEq α]
    (S : Fin 8 → Finset α) :
    (2 * 1 ^ 2 ≤ 100) ∧
    (((8 * (10 : ℝ) * (1 : ℝ) ^ 4) / (100 : ℝ)) ^ 1 * (10 : ℝ) ≤ (8 : ℝ)) ∧
    (((8 * (10 : ℝ) * (1 : ℝ) ^ 4) / (200 : ℝ)) ^ 1 * (2 * (10 : ℝ)) ≤ (8 : ℝ)) ∧
    ¬∃ (F : Finset (Fin 8)) (K : Finset α),
      F.card = 10 ∧ K.card ≤ 200 ∧ IsFlowerWithKernel F S K := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨F, _, hFcard, _, _⟩
  have hle : F.card ≤ 8 := (Finset.card_le_univ F).trans (by simp)
  omega

/-- **Necessity of the `2 * k` Terminal Factor in `Theorem 7`'s Stopping Round:**
Exhibits an explicit `4`-set `1`-family (`k = 4, s = 1, n_t = 4 = k`) whose heavy element `0`
appears in indices `0` and `1` (`2 > 4 / (2 * 4 * 1)`), leaving `|F_{t,0}| = 2 ≥ n_t / 2`, yet no
`4`-element light subfamily exists inside `F_{t,0}`. -/
theorem theorem7_factor2_drop_round_witness :
    let S : Fin 4 → Finset (Fin 3) := ![{0}, {0}, ∅, ∅]
    let I₀ : Finset (Fin 4) := Finset.univ
    let H := heavyElems I₀ S 4 1
    let F0 := I₀.filter fun u => (S u ∩ H).card = 0
    IsSFamily I₀ S 1 ∧
    I₀.card = 4 ∧
    I₀.card ≤ 2 * F0.card ∧
    F0.card = 2 ∧
    ¬∃ F : Finset (Fin 4), F ⊆ F0 ∧ F.card = 4 := by
  dsimp only
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · intro u _
    fin_cases u <;> decide
  · rintro ⟨F, hsub, hcard⟩
    have hle : F.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
    omega

/-! ## Section 4: `Remark 8` — Probabilistic Counting Optimality of `Theorem 7` -/

/-- Elementary factorial lower bound `2 * m ^ m ≤ m! * exp m` for all `m ≥ 1`, obtained directly
from the two equal Taylor terms `j = m - 1` and `j = m` of `exp m`. -/
private theorem two_mul_pow_le_factorial_mul_exp {m : ℕ} (hm : 1 ≤ m) :
    2 * (m : ℝ) ^ m ≤ (m.factorial : ℝ) * Real.exp (m : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (m : ℝ)) (Nat.cast_nonneg m) (m + 1)
  have hsub : ({m - 1, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_range]
    omega
  have hne : m - 1 ≠ m := by omega
  have h2terms :
      ∑ j ∈ ({m - 1, m} : Finset ℕ), (m : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans hsum
    intro j _ _
    positivity
  rw [Finset.sum_pair hne] at h2terms
  have hterm_eq : (m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) =
      (m : ℝ) ^ m / (m.factorial : ℝ) := by
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := Nat.exists_eq_add_of_le' hm
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_succ']
    field_simp
  rw [hterm_eq] at h2terms
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hdiv : 2 * ((m : ℝ) ^ m / (m.factorial : ℝ)) ≤ Real.exp (m : ℝ) := by linarith
  rw [mul_div_assoc', div_le_iff₀ hfac_pos] at hdiv
  linarith

/-- Pascal upper bound `Nat.choose (m + 1) h ≤ 2 ^ m` whenever `1 ≤ h ≤ m`. -/
private theorem choose_succ_le_two_pow {m h : ℕ} (hh1 : 1 ≤ h) (hhm : h ≤ m) :
    Nat.choose (m + 1) h ≤ 2 ^ m := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := Nat.exists_eq_add_of_le' hh1
  rw [Nat.choose_succ_succ, ← Nat.sum_range_choose m]
  have hsub : ({h', h' + 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_range]
    omega
  calc
    Nat.choose m h' + Nat.choose m (h' + 1)
        = ∑ j ∈ ({h', h' + 1} : Finset ℕ), Nat.choose m j :=
          (Finset.sum_pair (by omega)).symm
    _ ≤ ∑ j ∈ Finset.range (m + 1), Nat.choose m j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

/-- **`Remark 8` — Probabilistic Optimality of `Theorem 7` (`Yu & Zhan 2024`, §2):**
For all integers `s, h, k > 0`, at `n = ⌊(1 / (4e)) * (k / (2h)) ^ s * k⌋`, there exists an
indexed `s`-family `S : Fin n → Finset (Fin ((k + 1) / 2 + 1))` containing no `k`-petal flower
with kernel size at most `h`. -/
theorem yz24_remark8_flower_optimality {s h k : ℕ}
    (_hs : 0 < s) (hh : 0 < h) (hk : 0 < k) :
    let n : ℕ := Nat.floor ((1 / (4 * Real.exp 1)) * ((k : ℝ) / (2 * (h : ℝ))) ^ s * (k : ℝ))
    ∃ S : Fin n → Finset (Fin ((k + 1) / 2 + 1)),
      IsSFamily (Finset.univ : Finset (Fin n)) S s ∧
      ¬∃ (F : Finset (Fin n)) (K : Finset (Fin ((k + 1) / 2 + 1))),
        F.card = k ∧ K.card ≤ h ∧ IsFlowerWithKernel F S K := by
  intro n
  by_cases hnk : n < k
  · -- When `n < k`, `Fin n` has fewer than `k` indices so the empty-set family works immediately.
    refine ⟨fun _ => ∅, fun _ _ => by simp, ?_⟩
    rintro ⟨F, _, hFcard, _, _⟩
    have hle : F.card ≤ n := (Finset.card_le_univ F).trans (by simp)
    omega
  · have hkn : k ≤ n := Nat.le_of_not_lt hnk
    have hn_le_r : (n : ℝ) ≤ (1 / (4 * Real.exp 1)) * ((k : ℝ) / (2 * (h : ℝ))) ^ s * (k : ℝ) :=
      Nat.floor_le (by positivity)
    have hk_le_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
      linarith
    have hratio_ge : 4 * Real.exp 1 ≤ ((k : ℝ) / (2 * (h : ℝ))) ^ s := by
      have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have h1 : (k : ℝ) ≤ (1 / (4 * Real.exp 1)) * ((k : ℝ) / (2 * (h : ℝ))) ^ s * (k : ℝ) :=
        hk_le_r.trans hn_le_r
      have h2 : 1 ≤ (1 / (4 * Real.exp 1)) * ((k : ℝ) / (2 * (h : ℝ))) ^ s := by
        have hmul : 1 * (k : ℝ) ≤
            ((1 / (4 * Real.exp 1)) * ((k : ℝ) / (2 * (h : ℝ))) ^ s) * (k : ℝ) := by linarith
        exact le_of_mul_le_mul_right hmul hk_pos_r
      have h4e_pos : (0 : ℝ) < 4 * Real.exp 1 := by positivity
      rw [one_div, inv_mul_eq_div, one_le_div h4e_pos] at h2
      exact h2
    have h2h_lt_k : 2 * h < k := by
      by_contra hge
      have hk_le_2h : (k : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hge)
      have hdiv_le1 : (k : ℝ) / (2 * (h : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr hk_le_2h
      have hpow_le1 : ((k : ℝ) / (2 * (h : ℝ))) ^ s ≤ 1 := pow_le_one₀ (by positivity) hdiv_le1
      linarith
    let r : ℕ := (k + 1) / 2
    let m₀ : ℕ := k / 2
    have hm₀_pos : 1 ≤ m₀ := by omega
    have hr_pos : 1 ≤ r := by omega
    have hrm_sum : r + m₀ = k := by omega
    have hh_le_m₀ : h ≤ m₀ := by omega
    have hm₀_le_r : m₀ ≤ r := by omega
    have hh_le_r : h ≤ r := hh_le_m₀.trans hm₀_le_r
    -- Finite probabilistic counting over `Ω = Fin n → Fin s → Fin r`.
    let embR : Fin r ↪ Fin (r + 1) := Fin.castSuccEmb
    let famOf : (Fin n → Fin s → Fin r) → Fin n → Finset (Fin (r + 1)) :=
      fun ω u => (Finset.univ.image (ω u)).map embR
    have hfam_s : ∀ ω, IsSFamily (Finset.univ : Finset (Fin n)) (famOf ω) s := by
      intro ω u _
      dsimp only [famOf]
      rw [Finset.card_map]
      exact Finset.card_image_le.trans (by simp)
    -- Every bad `ω` admits `J ∈ powersetCard m₀ univ` and `K_r ∈ powersetCard h univ`
    -- with `∀ u ∈ J, ∀ j : Fin s, ω u j ∈ K_r`.
    let BadPred : (Fin n → Fin s → Fin r) → Prop := fun ω =>
      ∃ (F : Finset (Fin n)) (K : Finset (Fin (r + 1))),
        F.card = k ∧ K.card ≤ h ∧ IsFlowerWithKernel F (famOf ω) K
    classical
    let BadSet : Finset (Fin n → Fin s → Fin r) := Finset.univ.filter BadPred
    let Pairs : Finset (Finset (Fin n) × Finset (Fin r)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard m₀) ×ˢ
        ((Finset.univ : Finset (Fin r)).powersetCard h)
    let Slice : Finset (Fin n) × Finset (Fin r) → Finset (Fin n → Fin s → Fin r) :=
      fun p => Finset.univ.filter fun ω => ∀ u ∈ p.1, ∀ j : Fin s, ω u j ∈ p.2
    have hBad_sub : BadSet ⊆ Pairs.biUnion Slice := by
      intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨F, K, hFcard, hKcard, hfl⟩
      let K₀ : Finset (Fin r) := Finset.univ.filter fun x : Fin r => embR x ∈ K
      have hK₀_le : K₀.card ≤ h := by
        have hmap : K₀.map embR ⊆ K := by
          intro y hy
          rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.mp hx).2
        rw [← Finset.card_map embR]
        exact (Finset.card_le_card hmap).trans hKcard
      obtain ⟨Kr, hK₀_sub, hKr_card⟩ :=
        Finset.exists_superset_card_eq (s := K₀) hK₀_le (by simpa using hh_le_r)
      -- Count how many `u ∈ F` have `famOf ω u \ (Kr.map embR)` nonempty: at most `r`.
      let NonSub := F.filter fun u => ¬(Finset.univ.image (ω u) ⊆ Kr)
      have hNonSub_le : NonSub.card ≤ r := by
        -- Pick a representative element `rep u ∈ image (ω u) \ Kr` for each `u ∈ NonSub`.
        have hex_rep : ∀ u : NonSub, ∃ x : Fin r, x ∈ Finset.univ.image (ω u) ∧ x ∉ Kr := by
          intro u
          have hnot := (Finset.mem_filter.mp u.2).2
          rcases Finset.not_subset.mp hnot with ⟨x, hxu, hxKr⟩
          exact ⟨x, hxu, hxKr⟩
        choose rep hrep_in hrep_not using hex_rep
        have hinj : Function.Injective rep := by
          intro u₁ u₂ heq
          by_contra hne
          have hne_val : u₁.1 ≠ u₂.1 := fun hv => hne (Subtype.ext hv)
          have hF₁ : u₁.1 ∈ F := (Finset.mem_filter.mp u₁.2).1
          have hF₂ : u₂.1 ∈ F := (Finset.mem_filter.mp u₂.2).1
          have hin₁ : embR (rep u₁) ∈ famOf ω u₁.1 :=
            Finset.mem_map.mpr ⟨rep u₁, hrep_in u₁, rfl⟩
          have hin₂ : embR (rep u₁) ∈ famOf ω u₂.1 := by
            rw [heq]
            exact Finset.mem_map.mpr ⟨rep u₂, hrep_in u₂, rfl⟩
          have hinK : embR (rep u₁) ∈ K :=
            hfl u₁.1 hF₁ u₂.1 hF₂ hne_val (Finset.mem_inter.mpr ⟨hin₁, hin₂⟩)
          have hinK₀ : rep u₁ ∈ K₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinK⟩
          exact hrep_not u₁ (hK₀_sub hinK₀)
        rw [← Fintype.card_coe NonSub]
        exact (Fintype.card_le_of_injective rep hinj).trans (by simp)
      have hSub_ge : m₀ ≤ (F \ NonSub).card := by
        have hsubF : NonSub ⊆ F := Finset.filter_subset _ F
        rw [Finset.card_sdiff_of_subset hsubF]
        omega
      obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hSub_ge
      refine Finset.mem_biUnion.mpr ⟨(J, Kr), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ_card⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Kr, hKr_card⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u huJ j => ?_⟩
        have hu_sdiff := hJ_sub huJ
        rcases Finset.mem_sdiff.mp hu_sdiff with ⟨huF, huNot⟩
        have hsub_Kr : Finset.univ.image (ω u) ⊆ Kr := by
          by_contra hnot
          exact huNot (Finset.mem_filter.mpr ⟨huF, hnot⟩)
        exact hsub_Kr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    -- Cardinality of each `Slice (J, Kr)` is `h ^ (m₀ * s) * r ^ ((n - m₀) * s)`.
    have hSlice_card : ∀ p ∈ Pairs,
        (Slice p).card = h ^ (m₀ * s) * r ^ ((n - m₀) * s) := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hJp, hKrp⟩
      have hJcard : p.1.card = m₀ := (Finset.mem_powersetCard.mp hJp).2
      have hKrcard : p.2.card = h := (Finset.mem_powersetCard.mp hKrp).2
      -- Bijection between `Slice p` and `(p.1 → Fin s → p.2) × (p.1ᶜ → Fin s → Fin r)`.
      let eqv : {ω : Fin n → Fin s → Fin r // ω ∈ Slice p} ≃
          (p.1 → Fin s → p.2) × ((p.1ᶜ : Finset (Fin n)) → Fin s → Fin r) :=
        { toFun := fun ω =>
            (fun u j => ⟨ω.1 u.1 j, (Finset.mem_filter.mp ω.2).2 u.1 u.2 j⟩,
             fun u j => ω.1 u.1 j)
          invFun := fun q =>
            ⟨fun u j => if hu : u ∈ p.1 then (q.1 ⟨u, hu⟩ j).1 else q.2 ⟨u, Finset.mem_compl.mpr hu⟩ j,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu j => by simp [hu]⟩⟩
          left_inv := fun ω => by
            ext u j
            dsimp only
            split_ifs <;> rfl
          right_inv := fun q => by
            ext u j
            · dsimp only
              simp [u.2]
            · dsimp only
              have hnot : u.1 ∉ p.1 := Finset.mem_compl.mp u.2
              simp [hnot] }
      have hc1 : (Slice p).card = Fintype.card {ω // ω ∈ Slice p} := (Fintype.card_coe _).symm
      rw [hc1, Fintype.card_congr eqv]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
        Finset.card_compl, Fintype.card_fin, hJcard, hKrcard, ← pow_mul]
      rw [mul_comm s m₀, mul_comm s (n - m₀)]
    have hBad_card_le :
        BadSet.card ≤
          Nat.choose n m₀ * Nat.choose r h * (h ^ (m₀ * s) * r ^ ((n - m₀) * s)) := by
      calc
        BadSet.card ≤ (Pairs.biUnion Slice).card := Finset.card_le_card hBad_sub
        _ ≤ ∑ p ∈ Pairs, (Slice p).card := Finset.card_biUnion_le
        _ = ∑ _p ∈ Pairs, (h ^ (m₀ * s) * r ^ ((n - m₀) * s)) :=
              Finset.sum_congr rfl hSlice_card
        _ = Pairs.card * (h ^ (m₀ * s) * r ^ ((n - m₀) * s)) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = Nat.choose n m₀ * Nat.choose r h * (h ^ (m₀ * s) * r ^ ((n - m₀) * s)) := by
              rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
                Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    -- Show `BadSet.card < Fintype.card (Fin n → Fin s → Fin r) = r ^ (n * s)`.
    have htot_card : Fintype.card (Fin n → Fin s → Fin r) =
        r ^ (m₀ * s) * r ^ ((n - m₀) * s) := by
      simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
      rw [← pow_add, ← add_mul, Nat.add_sub_of_le (by omega), mul_comm n s]
    have hKr_le_pow2 : Nat.choose r h ≤ 2 ^ m₀ := by
      have hrcases : r = m₀ ∨ r = m₀ + 1 := by omega
      rcases hrcases with hre | hro
      · rw [hre]
        rw [← Nat.sum_range_choose m₀]
        have hmem : h ∈ Finset.range (m₀ + 1) := Finset.mem_range.mpr (by omega)
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      · rw [hro]
        exact choose_succ_le_two_pow hh hh_le_m₀
    have hstrict_prod :
        Nat.choose n m₀ * Nat.choose r h * h ^ (m₀ * s) < r ^ (m₀ * s) := by
      -- Prove the strict inequality in `ℝ`.
      suffices h_real :
          ((Nat.choose n m₀ : ℝ) * (Nat.choose r h : ℝ) * ((h : ℝ) ^ s) ^ m₀) <
            ((r : ℝ) ^ s) ^ m₀ by
        rw [← pow_mul, ← pow_mul, mul_comm s m₀] at h_real
        exact_mod_cast h_real
      have hch_fac : (Nat.choose n m₀ : ℝ) * (m₀.factorial : ℝ) ≤ (n : ℝ) ^ m₀ := by
        have hnat : Nat.choose n m₀ * m₀.factorial ≤ n ^ m₀ := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow n m₀
        exact_mod_cast hnat
      have hfac_lb : 2 * (m₀ : ℝ) ^ m₀ ≤ (m₀.factorial : ℝ) * Real.exp (m₀ : ℝ) :=
        two_mul_pow_le_factorial_mul_exp hm₀_pos
      have hexp_m₀ : Real.exp (m₀ : ℝ) = (Real.exp 1) ^ m₀ := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hexp_m₀] at hfac_lb
      have hm₀_pow_pos : (0 : ℝ) < (m₀ : ℝ) ^ m₀ := by positivity
      have hfac_pos : (0 : ℝ) < (m₀.factorial : ℝ) := by positivity
      have hch_ub :
          (Nat.choose n m₀ : ℝ) ≤ ((1 / 2 : ℝ)) * ((Real.exp 1 * (n : ℝ) / (m₀ : ℝ)) ^ m₀) := by
        rw [div_pow, mul_pow]
        have h2 : ((Nat.choose n m₀ : ℝ) * (m₀.factorial : ℝ)) * (2 * (m₀ : ℝ) ^ m₀) ≤
            (n : ℝ) ^ m₀ * ((m₀.factorial : ℝ) * (Real.exp 1) ^ m₀) :=
          mul_le_mul hch_fac hfac_lb (by positivity) (by positivity)
        have h3 : (Nat.choose n m₀ : ℝ) * (2 * (m₀ : ℝ) ^ m₀) ≤
            (n : ℝ) ^ m₀ * (Real.exp 1) ^ m₀ := by
          apply le_of_mul_le_mul_right _ hfac_pos
          linarith
        rw [mul_div_assoc', le_div_iff₀ hm₀_pow_pos]
        linarith
      have hKr_r : (Nat.choose r h : ℝ) ≤ (2 : ℝ) ^ m₀ := by exact_mod_cast hKr_le_pow2
      have hkr_ge : (k : ℝ) ≤ 2 * (r : ℝ) := by
        have hnat : k ≤ 2 * r := by omega
        exact_mod_cast hnat
      have hhs_div : ((h : ℝ) / (r : ℝ)) ^ s ≤ ((2 * (h : ℝ)) / (k : ℝ)) ^ s := by
        refine pow_le_pow_left₀ (by positivity) ?_ s
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
        nlinarith
      have hsimple :
          (2 * Real.exp 1 * (n : ℝ) / (m₀ : ℝ)) * ((h : ℝ) / (r : ℝ)) ^ s ≤
            1 + 1 / (2 * (m₀ : ℝ)) := by
        have hn_mul :
            4 * Real.exp 1 * (n : ℝ) * ((2 * (h : ℝ)) / (k : ℝ)) ^ s ≤ (k : ℝ) := by
          have hinv : ((k : ℝ) / (2 * (h : ℝ))) ^ s * ((2 * (h : ℝ)) / (k : ℝ)) ^ s = 1 := by
            rw [← mul_pow, div_mul_div_cancel₀ (by positivity),
              div_self (by positivity), one_pow]
          calc
            4 * Real.exp 1 * (n : ℝ) * ((2 * (h : ℝ)) / (k : ℝ)) ^ s
                ≤ 4 * Real.exp 1 *
                    ((1 / (4 * Real.exp 1)) * ((k : ℝ) / (2 * (h : ℝ))) ^ s * (k : ℝ)) *
                    ((2 * (h : ℝ)) / (k : ℝ)) ^ s := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact mul_le_mul_of_nonneg_left hn_le_r (by positivity)
            _ = (k : ℝ) * (((k : ℝ) / (2 * (h : ℝ))) ^ s * ((2 * (h : ℝ)) / (k : ℝ)) ^ s) := by
                  have h4e : (4 * Real.exp 1) ≠ 0 := by positivity
                  field_simp
            _ = (k : ℝ) := by rw [hinv, mul_one]
        have hk_le_2m1 : (k : ℝ) ≤ 2 * (m₀ : ℝ) + 1 := by
          have hnat : k ≤ 2 * m₀ + 1 := by omega
          exact_mod_cast hnat
        have hm₀_pos_r : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_pos
        calc
          (2 * Real.exp 1 * (n : ℝ) / (m₀ : ℝ)) * ((h : ℝ) / (r : ℝ)) ^ s
              ≤ (2 * Real.exp 1 * (n : ℝ) / (m₀ : ℝ)) * ((2 * (h : ℝ)) / (k : ℝ)) ^ s :=
                mul_le_mul_of_nonneg_left hhs_div (by positivity)
          _ = (4 * Real.exp 1 * (n : ℝ) * ((2 * (h : ℝ)) / (k : ℝ)) ^ s) / (2 * (m₀ : ℝ)) := by
                ring
          _ ≤ (2 * (m₀ : ℝ) + 1) / (2 * (m₀ : ℝ)) :=
                div_le_div_of_nonneg_right (hn_mul.trans hk_le_2m1) (by positivity)
          _ = 1 + 1 / (2 * (m₀ : ℝ)) := by field_simp
      have hexp_half_lt_two : (1 + 1 / (2 * (m₀ : ℝ))) ^ m₀ < 2 := by
        have h1 : 1 + 1 / (2 * (m₀ : ℝ)) ≤ Real.exp (1 / (2 * (m₀ : ℝ))) := by
          linarith [Real.add_one_le_exp (1 / (2 * (m₀ : ℝ)))]
        have hm₀_pos_r : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_pos
        have h2 : (1 + 1 / (2 * (m₀ : ℝ))) ^ m₀ ≤ Real.exp (1 / 2 : ℝ) := by
          calc
            (1 + 1 / (2 * (m₀ : ℝ))) ^ m₀
                ≤ (Real.exp (1 / (2 * (m₀ : ℝ)))) ^ m₀ :=
                  pow_le_pow_left₀ (by positivity) h1 m₀
            _ = Real.exp ((m₀ : ℝ) * (1 / (2 * (m₀ : ℝ)))) := (Real.exp_nat_mul _ m₀).symm
            _ = Real.exp (1 / 2 : ℝ) := by
                  congr 1
                  field_simp
        have hexp_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          exact Real.exp_one_lt_d9.trans (by norm_num)
        have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact lt_of_le_of_lt h2 hexp_lt
      have hr_pow_pos : (0 : ℝ) < ((r : ℝ) ^ s) ^ m₀ := by positivity
      calc
        (Nat.choose n m₀ : ℝ) * (Nat.choose r h : ℝ) * ((h : ℝ) ^ s) ^ m₀
            ≤ ((1 / 2 : ℝ) * (Real.exp 1 * (n : ℝ) / (m₀ : ℝ)) ^ m₀) *
                (2 : ℝ) ^ m₀ * ((h : ℝ) ^ s) ^ m₀ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul hch_ub hKr_r (Nat.cast_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) *
              (((2 * Real.exp 1 * (n : ℝ) / (m₀ : ℝ)) * ((h : ℝ) / (r : ℝ)) ^ s) ^ m₀) *
              ((r : ℝ) ^ s) ^ m₀ := by
              have hr0 : ((r : ℝ) ^ s) ^ m₀ ≠ 0 := ne_of_gt hr_pow_pos
              have hm₀_pow0 : (m₀ : ℝ) ^ m₀ ≠ 0 := ne_of_gt hm₀_pow_pos
              simp only [div_pow, mul_pow]
              field_simp
        _ ≤ (1 / 2 : ℝ) * ((1 + 1 / (2 * (m₀ : ℝ))) ^ m₀) * ((r : ℝ) ^ s) ^ m₀ := by
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hr_pow_pos)
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact pow_le_pow_left₀ (by positivity) hsimple m₀
        _ < (1 / 2 : ℝ) * 2 * ((r : ℝ) ^ s) ^ m₀ := by
              refine mul_lt_mul_of_pos_right ?_ hr_pow_pos
              linarith
        _ = ((r : ℝ) ^ s) ^ m₀ := by ring
    have hBad_lt : BadSet.card < Fintype.card (Fin n → Fin s → Fin r) := by
      rw [htot_card]
      have hrs_pos : 0 < r ^ ((n - m₀) * s) := Nat.pow_pos hr_pos
      have hBad_assoc :
          BadSet.card ≤
            (Nat.choose n m₀ * Nat.choose r h * h ^ (m₀ * s)) * r ^ ((n - m₀) * s) := by
        calc
          BadSet.card ≤
              Nat.choose n m₀ * Nat.choose r h * (h ^ (m₀ * s) * r ^ ((n - m₀) * s)) :=
            hBad_card_le
          _ = (Nat.choose n m₀ * Nat.choose r h * h ^ (m₀ * s)) * r ^ ((n - m₀) * s) := by ring
      exact lt_of_le_of_lt hBad_assoc (Nat.mul_lt_mul_of_pos_right hstrict_prod hrs_pos)
    have hDiff_ne : (Finset.univ \ BadSet).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin n → Fin s → Fin r)) ⊆ BadSet :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hge : Fintype.card (Fin n → Fin s → Fin r) ≤ BadSet.card :=
        (Finset.card_univ (α := Fin n → Fin s → Fin r)) ▸ Finset.card_le_card hsub
      exact Nat.not_lt_of_ge hge hBad_lt
    obtain ⟨ω₀, hω₀⟩ := hDiff_ne
    have hnotBad : ¬BadPred ω₀ := by
      intro hb
      exact (Finset.mem_sdiff.mp hω₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    exact ⟨famOf ω₀, hfam_s ω₀, hnotBad⟩

/-! ## Section 5: `s`-Local Maps, Flower Broadcast Protocol, & Repaired `Theorem 1` -/

/-- A function `g : (Fin ℓ → W) → B` depends only on input coordinates `S : Finset (Fin ℓ)` if
agreeing on `S` guarantees identical output. -/
def DependsOnSet {ℓ : ℕ} {W B : Type*} (g : (Fin ℓ → W) → B) (S : Finset (Fin ℓ)) : Prop :=
  ∀ x y : Fin ℓ → W, (∀ j ∈ S, x j = y j) → g x = g y

/-- A vector map `f : (Fin ℓ → Fin n) → (Fin n → Fin n)` is `s`-local if every output coordinate
`u : Fin n` depends on a subset `S u ⊆ Fin ℓ` of at most `s` input cells. -/
def IsSLocalMap {ℓ n : ℕ} (f : (Fin ℓ → Fin n) → (Fin n → Fin n)) (s : ℕ) : Prop :=
  ∃ S : Fin n → Finset (Fin ℓ),
    IsSFamily (Finset.univ : Finset (Fin n)) S s ∧
    ∀ u : Fin n, DependsOnSet (fun x => f x u) (S u)

private def broadcastNatBits {I : Type*} {R : I → Type*} {α : Type*}
    (sender : I) : ℕ → (R sender → ℕ) → (ℕ → MultiPartySampTree I R α) →
      MultiPartySampTree I R α
  | 0, _, cont => cont 0
  | b + 1, val, cont =>
      .sendBit sender (fun r => decide (val r % 2 = 1)) fun bit =>
        broadcastNatBits sender b (fun r => val r / 2) fun hi =>
          cont (2 * hi + if bit then 1 else 0)

private theorem depth_broadcastNatBits_le {I : Type*} {R : I → Type*} {α : Type*}
    (sender : I) (b : ℕ) (val : R sender → ℕ) (cont : ℕ → MultiPartySampTree I R α)
    {d : ℕ} (hcont : ∀ v, (cont v).depth ≤ d) :
    (broadcastNatBits sender b val cont).depth ≤ b + d := by
  induction b generalizing val cont with
  | zero =>
      simpa [broadcastNatBits] using hcont 0
  | succ b ih =>
      dsimp only [broadcastNatBits, MultiPartySampTree.depth]
      have h0 := ih (fun r => val r / 2) (fun hi => cont (2 * hi + 0)) (fun v => hcont _)
      have h1 := ih (fun r => val r / 2) (fun hi => cont (2 * hi + 1)) (fun v => hcont _)
      simp only [ Bool.false_eq_true, ↓reduceIte]
      omega

private theorem eval_broadcastNatBits {I : Type*} {R : I → Type*} {α : Type*}
    (sender : I) (b : ℕ) (val : R sender → ℕ) (cont : ℕ → MultiPartySampTree I R α)
    (r : ∀ i : I, R i) (hbound : val (r sender) < 2 ^ b) :
    (broadcastNatBits sender b val cont).eval r = (cont (val (r sender))).eval r := by
  induction b generalizing val cont with
  | zero =>
      have h0 : val (r sender) = 0 := by
        simp only [pow_zero] at hbound
        omega
      rw [h0]
      rfl
  | succ b ih =>
      dsimp only [broadcastNatBits, MultiPartySampTree.eval]
      have hdiv : val (r sender) / 2 < 2 ^ b := by
        rw [pow_succ'] at hbound
        omega
      by_cases hodd : val (r sender) % 2 = 1
      · simp only [hodd, decide_true, ↓reduceIte]
        rw [ih _ _ hdiv]
        congr 2
        omega
      · have heven : val (r sender) % 2 = 0 := by omega
        simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ _ hdiv]
        congr 2
        omega

private def broadcastFinVec {I : Type*} {R : I → Type*} {α : Type*} {n : ℕ} (hn : 0 < n)
    (sender : I) : ∀ (m : ℕ), (R sender → Fin m → Fin n) →
      ((Fin m → Fin n) → MultiPartySampTree I R α) → MultiPartySampTree I R α
  | 0, _, cont => cont Fin.elim0
  | m + 1, vec, cont =>
      broadcastNatBits sender (Nat.clog 2 n) (fun r => (vec r 0).val) fun v0 =>
        broadcastFinVec hn sender m (fun r j => vec r j.succ) fun vRest =>
          cont (Fin.cons ⟨v0 % n, Nat.mod_lt v0 hn⟩ vRest)

private theorem depth_broadcastFinVec_le {I : Type*} {R : I → Type*} {α : Type*} {n : ℕ}
    (hn : 0 < n) (sender : I) (m : ℕ) (vec : R sender → Fin m → Fin n)
    (cont : (Fin m → Fin n) → MultiPartySampTree I R α) {d : ℕ}
    (hcont : ∀ v, (cont v).depth ≤ d) :
    (broadcastFinVec hn sender m vec cont).depth ≤ m * Nat.clog 2 n + d := by
  induction m with
  | zero =>
      simpa [broadcastFinVec] using hcont Fin.elim0
  | succ m ih =>
      dsimp only [broadcastFinVec]
      refine (depth_broadcastNatBits_le sender (Nat.clog 2 n) _ _
        (d := m * Nat.clog 2 n + d) fun _ => ?_).trans ?_
      · exact ih _ _ fun vRest => hcont _
      · rw [Nat.succ_mul]
        omega

private theorem eval_broadcastFinVec {I : Type*} {R : I → Type*} {α : Type*} {n : ℕ}
    (hn : 0 < n) (sender : I) (m : ℕ) (vec : R sender → Fin m → Fin n)
    (cont : (Fin m → Fin n) → MultiPartySampTree I R α) (r : ∀ i : I, R i) :
    (broadcastFinVec hn sender m vec cont).eval r = (cont (vec (r sender))).eval r := by
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
  induction m with
  | zero =>
      dsimp only [broadcastFinVec]
      have h0 : (Fin.elim0 : Fin 0 → Fin n) = vec (r sender) := by
        funext j
        exact Fin.elim0 j
      rw [h0]
  | succ m ih =>
      dsimp only [broadcastFinVec]
      have hlt : (vec (r sender) 0).val < 2 ^ Nat.clog 2 n :=
        lt_of_lt_of_le (vec (r sender) 0).isLt hpow
      rw [eval_broadcastNatBits sender (Nat.clog 2 n) _ _ r hlt, ih]
      congr 2
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [Nat.mod_eq_of_lt (vec (r sender) 0).isLt]
      · intro k
        simp

/-- **Flower Broadcast Sampling Protocol (`Theorem 1` Core Lemma):**
If `f : (Fin ℓ → Fin n) → (Fin n → Fin n)` depends coordinatewise on `S : Fin n → Finset (Fin ℓ)`
and `(I, K)` is a flower (`I.Nonempty`, `K.card ≤ h`), then the marginal `f(U)_I` under uniform
`U ~ Unif([n]^ℓ)` is sampled with **zero** statistical error (`tvDist = 0`) by an `I`-party
private-randomness protocol of bit-length at most `h * Nat.clog 2 n`. -/
theorem flower_broadcast_samp_cost {ℓ n h : ℕ} (hn : 0 < n)
    (f : (Fin ℓ → Fin n) → (Fin n → Fin n))
    (S : Fin n → Finset (Fin ℓ))
    (hdep : ∀ u : Fin n, DependsOnSet (fun x => f x u) (S u))
    {I : Finset (Fin n)} (hIne : I.Nonempty)
    {K : Finset (Fin ℓ)} (hKh : K.card ≤ h)
    (hfl : IsFlowerWithKernel I S K) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    HasMultiPartySampCost (marginalOn ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) I)
      0 (h * Nat.clog 2 n) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let i₀ : I := ⟨I.min' hIne, I.min'_mem hIne⟩
  let eK : Fin K.card ≃ K := K.equivFin.symm
  -- Uniform cast-free private coin type per party: `(Fin K.card → Fin n) × (↥(S i.1 \ K) → Fin n)`.
  -- Only `i₀`'s first component `(r i₀).1` is broadcast; other parties' first components are unused.
  let Petal (i : I) : Finset (Fin ℓ) := S i.1 \ K
  let R : I → Type := fun i => (Fin K.card → Fin n) × (↥(Petal i) → Fin n)
  let coin : ∀ i : I, FinProb (R i) := fun i => FinProb.unifUniv (R i)
  let getKVec : R i₀ → Fin K.card → Fin n := Prod.fst
  let localAssemble : (Fin K.card → Fin n) → ∀ i : I, R i → Fin ℓ → Fin n :=
    fun vK i ri j =>
      if hjK : j ∈ K then vK (eK.symm ⟨j, hjK⟩)
      else if hjP : j ∈ Petal i then ri.2 ⟨j, hjP⟩
      else ⟨0, hn⟩
  let T : MultiPartySampTree I R (Fin n) :=
    broadcastFinVec hn i₀ K.card getKVec fun vK =>
      .leaf fun i ri => f (localAssemble vK i ri) i.1
  refine ⟨R, inferInstance, coin, T, ?_, ?_⟩
  · have hd := depth_broadcastFinVec_le hn i₀ K.card getKVec
      (fun vK => MultiPartySampTree.leaf fun i ri => f (localAssemble vK i ri) i.1)
      (d := 0) (fun _ => le_rfl)
    exact hd.trans (by simp [Nat.mul_le_mul_right _ hKh])
  · suffices heq : T.outDist coin =
        marginalOn ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) I by
      rw [heq, tvDist_self]
    let Active := (Fin K.card → Fin n) × (∀ i : I, ↥(Petal i) → Fin n)
    let Dummy := ∀ _ : {i : I // i ≠ i₀}, Fin K.card → Fin n
    let AllPetals : Finset (Fin ℓ) := I.biUnion fun u => S u \ K
    let Used : Finset (Fin ℓ) := K ∪ AllPetals
    let Rest : Finset (Fin ℓ) := Usedᶜ
    have hdisj_petals := (isFlowerWithKernel_iff_disjoint_petals I S K).mp hfl
    have howner_exists : ∀ j ∈ AllPetals, ∃ u : I, j ∈ Petal u := by
      intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨u, huI, hjP⟩
      exact ⟨⟨u, huI⟩, hjP⟩
    have howner_uniq : ∀ (u₁ u₂ : I) (j : Fin ℓ),
        j ∈ Petal u₁ → j ∈ Petal u₂ → u₁ = u₂ := by
      intro u₁ u₂ j h1 h2
      by_contra hne
      have hne_val : u₁.1 ≠ u₂.1 := fun hv => hne (Subtype.ext hv)
      exact Finset.disjoint_left.mp (hdisj_petals u₁.1 u₁.2 u₂.1 u₂.2 hne_val) h1 h2
    classical
    let coinEquiv : (∀ i : I, R i) ≃ Active × Dummy :=
      { toFun := fun r => (((r i₀).1, fun i => (r i).2), fun j => (r j.1).1)
        invFun := fun q i =>
          (if hi : i = i₀ then q.1.1 else q.2 ⟨i, hi⟩, q.1.2 i)
        left_inv := fun r => by
          funext i
          apply Prod.ext
          · dsimp only
            split_ifs with hi
            · subst hi; rfl
            · rfl
          · rfl
        right_inv := fun q => by
          apply Prod.ext
          · apply Prod.ext
            · simp
            · rfl
          · funext j
            dsimp only
            simp [j.2] }
    let glueEquiv : (Fin ℓ → Fin n) ≃ Active × (↥Rest → Fin n) :=
      { toFun := fun x =>
          (((fun m => x (eK m).1), fun _ j => x j.1), fun j => x j.1)
        invFun := fun p j =>
          if hjK : j ∈ K then
            p.1.1 (eK.symm ⟨j, hjK⟩)
          else if hjA : j ∈ AllPetals then
            let u := Classical.choose (howner_exists j hjA)
            let hju : j ∈ Petal u := Classical.choose_spec (howner_exists j hjA)
            p.1.2 u ⟨j, hju⟩
          else
            have hjR : j ∈ Rest := by
              simp only [Rest, Used, Finset.mem_compl, Finset.mem_union, not_or]
              exact ⟨hjK, hjA⟩
            p.2 ⟨j, hjR⟩
        left_inv := fun x => by
          funext j
          dsimp only
          by_cases hjK : j ∈ K
          · simp [hjK, Equiv.apply_symm_apply]
          · by_cases hjA : j ∈ AllPetals <;> simp [hjK, hjA]
        right_inv := fun p => by
          apply Prod.ext
          · apply Prod.ext
            · funext m
              have h2 : (eK m).1 ∈ K := (eK m).2
              dsimp only
              simp only [h2, ↓reduceDIte]
              have heqm : (⟨(eK m).1, h2⟩ : K) = eK m := rfl
              rw [heqm, Equiv.symm_apply_apply]
            · funext i j
              have hjnotK : j.1 ∉ K := (Finset.mem_sdiff.mp j.2).2
              have hjA : j.1 ∈ AllPetals := Finset.mem_biUnion.mpr ⟨i.1, i.2, j.2⟩
              have hmatch : ∀ (u : I) (hju : j.1 ∈ Petal u),
                  p.1.2 u ⟨j.1, hju⟩ = p.1.2 i j := by
                intro u hju
                cases howner_uniq u i j.1 hju j.2
                rfl
              dsimp only
              simp only [hjnotK, ↓reduceDIte, hjA]
              exact hmatch (Classical.choose (howner_exists j.1 hjA))
                (Classical.choose_spec (howner_exists j.1 hjA))
          · funext j
            have hjnotUsed : j.1 ∉ Used := Finset.mem_compl.mp j.2
            have hjnotK : j.1 ∉ K := fun h => hjnotUsed (Finset.mem_union_left _ h)
            have hjnotA : j.1 ∉ AllPetals := fun h => hjnotUsed (Finset.mem_union_right _ h)
            dsimp only
            simp [hjnotK, hjnotA] }
    have hfst_unif : ∀ (β : Type) [Fintype β] [DecidableEq β] [Nonempty β],
        (FinProb.unifUniv (Active × β)).map Prod.fst = FinProb.unifUniv Active := by
      intro β _ _ _
      ext a
      dsimp only [FinProb.map]
      simp_rw [FinProb.unifUniv_pmf]
      have hfilt_card :
          (Finset.univ.filter fun p : Active × β => p.1 = a).card = Fintype.card β := by
        refine Finset.card_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro p₁ h₁ p₂ h₂ heq
          exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
        · intro b _
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rw [Finset.sum_const, hfilt_card, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      have hBpos : (Fintype.card β : ℝ) ≠ 0 := by positivity
      field_simp
    have hpi_unif : FinProb.pi coin = FinProb.unifUniv (∀ i : I, R i) := by
      ext r
      dsimp only [FinProb.pi, coin]
      simp_rw [FinProb.unifUniv_pmf]
      rw [Finset.prod_inv_distrib]
      congr 1
      norm_cast
      exact Fintype.card_pi.symm
    let evalActive : Active → I → Fin n := fun a i =>
      f (fun j =>
        if hjK : j ∈ K then a.1 (eK.symm ⟨j, hjK⟩)
        else if hjP : j ∈ Petal i then a.2 i ⟨j, hjP⟩
        else ⟨0, hn⟩) i.1
    have heval_coin : ∀ r : ∀ i : I, R i,
        T.eval r = evalActive (coinEquiv r).1 := by
      intro r
      dsimp only [T]
      rw [eval_broadcastFinVec hn i₀ K.card getKVec _ r]
      rfl
    have heval_glue : ∀ p : Active × (↥Rest → Fin n),
        evalActive p.1 = restrictVec I (f (glueEquiv.symm p)) := by
      intro p
      funext i
      dsimp only [evalActive, restrictVec]
      refine hdep i.1 _ (glueEquiv.symm p) ?_
      intro j hjS
      by_cases hjK : j ∈ K
      · simp [glueEquiv, hjK]
      · have hjP : j ∈ Petal i := Finset.mem_sdiff.mpr ⟨hjS, hjK⟩
        have hjA : j ∈ AllPetals := Finset.mem_biUnion.mpr ⟨i.1, i.2, hjP⟩
        have hmatch : ∀ (u : I) (hju : j ∈ Petal u),
            p.1.2 i ⟨j, hjP⟩ = p.1.2 u ⟨j, hju⟩ := by
          intro u hju
          cases howner_uniq u i j hju hjP
          rfl
        simp only [glueEquiv, Equiv.coe_fn_symm_mk, hjK, ↓reduceDIte, hjP, hjA]
        exact hmatch (Classical.choose (howner_exists j hjA))
          (Classical.choose_spec (howner_exists j hjA))
    unfold MultiPartySampTree.outDist marginalOn
    have h1 : (FinProb.pi coin).map T.eval = (FinProb.unifUniv Active).map evalActive := by
      rw [hpi_unif, ← hfst_unif Dummy, ← FinProb.map_unifUniv_equiv coinEquiv,
        FinProb.map_map, FinProb.map_map]
      congr 1
      funext r
      exact heval_coin r
    have h2 : ((FinProb.unifUniv (Fin ℓ → Fin n)).map f).map (restrictVec I) =
        (FinProb.unifUniv Active).map evalActive := by
      rw [← hfst_unif (↥Rest → Fin n), ← FinProb.map_unifUniv_equiv glueEquiv,
        FinProb.map_map, FinProb.map_map, FinProb.map_map]
      congr 1
      funext x
      simp only [Function.comp]
      have hg := heval_glue (glueEquiv x)
      rw [Equiv.symm_apply_apply] at hg
      exact hg.symm
    exact h1.trans h2.symm

/-- **Theorem 1 (Algebraic Threshold Form, `Yu & Zhan 2024`, §2):**
Suppose `D : FinProb (Fin n → Fin n)` satisfies that for every size-`k` subset `I ⊆ Fin n`, no
`I`-party protocol of depth `≤ h * Nat.clog 2 n` achieves `Δ(C, D_I) ≤ 1 - ε` (`0 < ε`,
`0 < h ≤ k`, `2 * k < n`). If either `s = 0` or `2 * s ^ 2 ≤ h` and
`(8 k s^4 / h)^s * (2 k) ≤ n`, then for every `ℓ : ℕ` and every `s`-local map
`f : (Fin ℓ → Fin n) → (Fin n → Fin n)`, `1 - ε < Δ(f(U), D)` (and hence `1 - ε ≤ Δ(f(U), D)`). -/
theorem yz24_theorem1_algebraic {n k h s ℓ : ℕ} {ε : ℝ}
    (hh_pos : 0 < h) (hhk : h ≤ k) (h2kn : 2 * k < n) (_hε_le1 : ε ≤ 1)
    (D : FinProb (Fin n → Fin n))
    (hcomm_lb : ∀ I : Finset (Fin n), I.card = k →
      ¬HasMultiPartySampCost (marginalOn D I) (1 - ε) (h * Nat.clog 2 n))
    (hs_cond : s = 0 ∨
      (2 * s ^ 2 ≤ h ∧
        ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ s * (2 * (k : ℝ)) ≤ (n : ℝ)))
    (f : (Fin ℓ → Fin n) → (Fin n → Fin n)) (hloc : IsSLocalMap f s) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    1 - ε < tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) D := by
  have hn_pos : 0 < n := by omega
  have hk_pos : 0 < k := lt_of_lt_of_le hh_pos hhk
  letI : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  rcases hloc with ⟨S, hfam, hdep⟩
  -- In both `s = 0` and `s ≥ 1`, extract a `k`-petal flower `(I, K)` with `K.card ≤ h`.
  have hex_flower : ∃ (I : Finset (Fin n)) (K : Finset (Fin ℓ)),
      I.card = k ∧ K.card ≤ h ∧ IsFlowerWithKernel I S K := by
    rcases hs_cond with rfl | ⟨hh_lb, hn_lb⟩
    · have hsub : k ≤ (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq hsub
      refine ⟨I, ∅, hIcard, Nat.zero_le h, ?_⟩
      intro u _ v _ _
      have hSu : S u = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hfam u (Finset.mem_univ u)))
      simp [hSu]
    · by_cases hs0 : s = 0
      · subst hs0
        have hsub : k ≤ (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq hsub
        refine ⟨I, ∅, hIcard, Nat.zero_le h, fun u _ _ _ _ => ?_⟩
        have hSu : S u = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hfam u (Finset.mem_univ u)))
        simp [hSu]
      · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
        have hh_ub : h ≤ 4 * k * s ^ 3 := by
          calc
            h ≤ k := hhk
            _ ≤ k * (4 * s ^ 3) := Nat.le_mul_of_pos_right k (by positivity)
            _ = 4 * k * s ^ 3 := by ring
        have hn_univ : ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ s * (2 * (k : ℝ)) ≤
            ((Finset.univ : Finset (Fin n)).card : ℝ) := by
          simpa using hn_lb
        obtain ⟨I, K, _, hIcard, hKcard, hfl⟩ :=
          yz24_theorem7_flower_small_kernel hs_pos hk_pos hh_lb hh_ub hfam hn_univ
        exact ⟨I, K, hIcard, hKcard, hfl⟩
  rcases hex_flower with ⟨I, K, hIcard, hKcard, hfl⟩
  have hIne : I.Nonempty := Finset.card_pos.mp (hIcard ▸ hk_pos)
  have hprot0 := flower_broadcast_samp_cost hn_pos f S hdep hIne hKcard hfl
  rcases hprot0 with ⟨R, hFR, coin, T, hTdep, hTtv⟩
  by_contra hnot_gt
  have htv_le : tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) D ≤ 1 - ε :=
    le_of_not_gt hnot_gt
  have hmarg_le :
      tvDist (marginalOn ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) I) (marginalOn D I) ≤
        1 - ε :=
    (tvDist_marginalOn_le _ _ I).trans htv_le
  have hprot_D : HasMultiPartySampCost (marginalOn D I) (1 - ε) (h * Nat.clog 2 n) := by
    refine ⟨R, hFR, coin, T, hTdep, ?_⟩
    calc
      tvDist (T.outDist coin) (marginalOn D I)
          ≤ tvDist (T.outDist coin) (marginalOn ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) I) +
              tvDist (marginalOn ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) I) (marginalOn D I) :=
            tvDist_triangle _ _ _
      _ ≤ 0 + (1 - ε) := add_le_add hTtv hmarg_le
      _ = 1 - ε := zero_add _
  exact hcomm_lb I hIcard hprot_D

/-- **Repaired `Theorem 1` — Locality-to-Communication Sampling Reduction (`Yu & Zhan 2024`, §1–2):**
Let `D` be a distribution on `[n]^n`, `ε ∈ (0, 1]`, and integers `0 < h ≤ k` with `2 * k < n`
such that `Samp_{1 - ε}(D_I) > h * ⌈log₂ n⌉` for every `k`-coordinate subset `I ⊆ [n]`. For every
`s : ℕ` satisfying `2 * s ^ 2 ≤ h` and
`s ≤ log₂ (n / (2k)) / (log₂ (8k / h) + 4 * log₂ ⌈log₂ (n / (2k))⌉)` (with repaired numerator
`log₂ (n / (2k))`), and for every `ℓ : ℕ`, every `s`-local map `f : [n]^ℓ → [n]^n` satisfies
`Δ(f(U), D) > 1 - ε` (and in particular `Δ(f(U), D) ≥ 1 - ε`). -/
theorem yz24_theorem1_local_sampling_to_comm {n k h s ℓ : ℕ} {ε : ℝ}
    (hh_pos : 0 < h) (hhk : h ≤ k) (h2kn : 2 * k < n)
    (_hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (D : FinProb (Fin n → Fin n))
    (hcomm_lb : ∀ I : Finset (Fin n), I.card = k →
      ¬HasMultiPartySampCost (marginalOn D I) (1 - ε) (h * Nat.clog 2 n))
    (hh_s2 : 2 * s ^ 2 ≤ h)
    (hs_log : (s : ℝ) ≤
      Real.logb 2 ((n : ℝ) / (2 * (k : ℝ))) /
        (Real.logb 2 (8 * (k : ℝ) / (h : ℝ)) +
          4 * Real.logb 2 (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * (k : ℝ)))) : ℝ)))
    (f : (Fin ℓ → Fin n) → (Fin n → Fin n)) (hloc : IsSLocalMap f s) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    1 - ε < tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) D ∧
    1 - ε ≤ tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) D := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  suffices hstrict : 1 - ε < tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) D from
    ⟨hstrict, le_of_lt hstrict⟩
  refine yz24_theorem1_algebraic hh_pos hhk h2kn hε_le1 D hcomm_lb ?_ f hloc
  by_cases hs0 : s = 0
  · exact Or.inl hs0
  · right
    refine ⟨hh_s2, ?_⟩
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    have hk_pos : 0 < k := lt_of_lt_of_le hh_pos hhk
    have hratio_nk : (1 : ℝ) < (n : ℝ) / (2 * (k : ℝ)) := by
      rw [one_lt_div (by positivity)]
      exact_mod_cast h2kn
    have hlog_nk_pos : 0 < Real.logb 2 ((n : ℝ) / (2 * (k : ℝ))) :=
      Real.logb_pos (by norm_num) hratio_nk
    let L₀ : ℕ := Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * (k : ℝ))))
    have hL₀_ge1 : 1 ≤ L₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hlog_nk_pos).ne'
    have hlog_L₀_nn : 0 ≤ Real.logb 2 (L₀ : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hL₀_ge1)
    have h8kh_ge8 : (8 : ℝ) ≤ 8 * (k : ℝ) / (h : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hkh_r : (h : ℝ) ≤ (k : ℝ) := by exact_mod_cast hhk
      linarith
    have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    have hlog_8kh_ge3 : (3 : ℝ) ≤ Real.logb 2 (8 * (k : ℝ) / (h : ℝ)) := by
      rw [← hlog8]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h8kh_ge8
    have hden_pos :
        0 < Real.logb 2 (8 * (k : ℝ) / (h : ℝ)) + 4 * Real.logb 2 (L₀ : ℝ) := by linarith
    have hmul_log :
        (s : ℝ) * (Real.logb 2 (8 * (k : ℝ) / (h : ℝ)) + 4 * Real.logb 2 (L₀ : ℝ)) ≤
          Real.logb 2 ((n : ℝ) / (2 * (k : ℝ))) :=
      (le_div_iff₀ hden_pos).mp hs_log
    have hs_le_L₀ : (s : ℝ) ≤ (L₀ : ℝ) := by
      have h3s : 3 * (s : ℝ) ≤ Real.logb 2 ((n : ℝ) / (2 * (k : ℝ))) := by nlinarith
      have hceil : Real.logb 2 ((n : ℝ) / (2 * (k : ℝ))) ≤ (L₀ : ℝ) := Nat.le_ceil _
      linarith
    have hlog_s_le : Real.logb 2 (s : ℝ) ≤ Real.logb 2 (L₀ : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hs_le_L₀
    have hlog_lhs :
        Real.logb 2 (((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ s) ≤
          Real.logb 2 ((n : ℝ) / (2 * (k : ℝ))) := by
      rw [Real.logb_pow, show (8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ) =
        (8 * (k : ℝ) / (h : ℝ)) * (s : ℝ) ^ 4 by ring,
        Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
      nlinarith
    -- Invert `Real.logb 2` via `Real.rpow_le_rpow_of_exponent_le`.
    have hexp2 :
        ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ s ≤ (n : ℝ) / (2 * (k : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hlog_lhs
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
           Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
    exact (le_div_iff₀ (by positivity)).mp hexp2

end PNP.YZ24FlowerSmallKernelCore
