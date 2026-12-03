/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKS87ExpanderWalkHittingCore
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Subset-time, majority, and Chernoff-type bounds for expander walks

This module extends the hitting lemma of Ajtai, Komlós, and Szemerédi (STOC 1987,
`doi:10.1145/28395.28410`) from "every step is constrained" to "a chosen subset of the steps is
constrained", and derives the tail bounds that drive randomness-efficient error reduction.

Throughout, `G` is a `lam`-spectral expander with `lam ≤ 1`, the walk `v₀, …, vₙ` uses one uniform
start vertex and `n` uniform labels, and each set `A i` has density at most `β`. We write
`ρ = β + lam (1 - β)`.

## Main results

* `walkProb_mask_le`: if only the steps marked by a mask `b` are constrained, the walk visits
  every constrained set with probability at most `(β + lam) ^ k`, where `k` is the number of
  marked steps, and at most `β ρ ^ (k - 1)` when `k ≥ 1`. The proof handles gaps of `g`
  unconstrained steps through the iterate `W^g`, which is a `lam ^ g`-spectral operator.
* `aks87_expander_walk_subset_bound`: for every set of steps `S ⊆ {0, …, n}`,
  `Pr[∀ i ∈ S, vᵢ ∈ A i] ≤ (β + lam) ^ |S|`.
* `threshold_union_bound` and `aks87_expander_walk_majority_error`: the number of steps that hit
  their set is at least `k` with probability at most `C(n + 1, k) (β + lam) ^ k ≤ 2 ^ (n + 1)
  (β + lam) ^ k`. If `β + lam ≤ 1/8` (e.g. `β, lam ≤ 1/16`) and `2 k ≥ n + 1`, this is at most
  `2 ^ (-k)`: a majority of the walk lands in the bad sets with exponentially small probability.
* `aks87_expander_walk_mgf`: the exponential-moment bound
  `𝔼[∏ᵢ (1 + x 1_{A i}(vᵢ))] ≤ (1 + x (β + lam)) ^ (n + 1)` for `x ≥ 0`; equivalently the hit count
  is dominated, in every exponential moment, by a binomial variable with success probability
  `β + lam`.
* `aks87_expander_chernoff_exp`: for `0 ≤ r ≤ 1`,
  `Pr[hits ≥ θ] ≤ exp ((r + r²) (β + lam) (n + 1) - r θ)`, and `aks87_expander_chernoff`:
  `Pr[hits ≥ (β + lam + ε) (n + 1)] ≤ exp (-(1 - β - lam) ε² (n + 1))` for `0 ≤ ε ≤ 1`.
* `aks87_expander_two_sided_chernoff`: for a fixed set `B` of density `β` and `0 ≤ ε ≤ 2`,
  `Pr[|hits - β (n + 1)| ≥ (lam + ε) (n + 1)] ≤ 2 exp (-(1 - lam) ε² (n + 1) / 4)`.
  The deviation is measured beyond the spectral bound `lam`; this is weaker than the Gillman
  bound, which needs no such offset.
-/

namespace PNP.AKS87ExpanderChernoffCore

open Finset PNP.AKS87ExpanderWalkHittingCore

universe u v

variable {V : Type u} {L : Type v} [Fintype V] [Fintype L] [DecidableEq V]

section Masks

/-- The sets of a partially constrained walk: step `i` must lie in `A i` if `b i` holds and is
unconstrained otherwise. -/
def maskSets {n : ℕ} (b : Fin (n + 1) → Bool) (A : Fin (n + 1) → Finset V) :
    Fin (n + 1) → Finset V :=
  fun i => if b i then A i else Finset.univ

/-- The number of constrained steps of a mask. -/
def maskCount {n : ℕ} (b : Fin n → Bool) : ℕ := ∑ i, if b i then 1 else 0

/-- The count of a one-step mask. -/
theorem maskCount_one (b : Fin 1 → Bool) : maskCount b = if b 0 then 1 else 0 :=
  Fin.sum_univ_one _

/-- The count of a mask splits into its first entry and its tail. -/
theorem maskCount_succ {n : ℕ} (b : Fin (n + 1) → Bool) :
    maskCount b = (if b 0 then 1 else 0) + maskCount (Fin.tail b) :=
  Fin.sum_univ_succ _

/-- The mask that constrains exactly the steps in `S` has `|S|` constrained steps. -/
theorem maskCount_mem {n : ℕ} (S : Finset (Fin n)) :
    maskCount (fun i => decide (i ∈ S)) = S.card := by
  unfold maskCount
  simp only [decide_eq_true_eq]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]

omit [Fintype V] in
/-- A projection onto `D` fixes the indicator of `D`. -/
theorem proj_ind_self (D : Finset V) : proj D (ind D) = ind D := by
  funext x
  unfold proj
  rw [← sq, ind_sq]

/-- The projection onto the full vertex set is the identity. -/
theorem proj_univ (f : V → ℝ) : proj (Finset.univ : Finset V) f = f := by
  funext x
  simp [proj, ind_univ]

end Masks

section TailInvariant

/-- The invariant of the partially constrained recursion. Either no step is constrained and the
function is the constant `1`, or the function is `W^r u` for some `u` supported on a set of
density at most `β` with `‖u‖₂ ≤ √β ρ ^ j`, where `j + 1` steps are constrained. -/
def TailBound (G : LabelledGraph V L) (β ρ : ℝ) (k : ℕ) (h : V → ℝ) : Prop :=
  (k = 0 ∧ h = fun _ => 1) ∨
    ∃ (j r : ℕ) (u : V → ℝ) (D : Finset V), k = j + 1 ∧ density D ≤ β ∧ proj D u = u ∧
      h = (walk G)^[r] u ∧ nrm u ≤ √β * ρ ^ j

/-- The step factor for a gap: if `x ≤ β`, `x ≤ 1`, and `0 ≤ lam' ≤ lam ≤ 1`, then
`lam' + (1 - lam') x ≤ β + lam (1 - β)`. -/
theorem gap_factor_le {lam lam' x β : ℝ} (hll : lam' ≤ lam) (hl1 : lam ≤ 1)
    (hxβ : x ≤ β) (hx1 : x ≤ 1) : lam' + (1 - lam') * x ≤ β + lam * (1 - β) := by
  nlinarith [mul_le_mul_of_nonneg_right hll (sub_nonneg.mpr hx1),
    mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hxβ)]

/-- **Tail invariant.** The partially constrained recursion satisfies `TailBound` with
`ρ = β + lam (1 - β)` and the number of constrained steps. -/
theorem tailBound_constrProb [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam β : ℝ}
    (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) :
    ∀ (n : ℕ) (b : Fin (n + 1) → Bool) (A : Fin (n + 1) → Finset V),
      (∀ i, density (A i) ≤ β) →
        TailBound G β (β + lam * (1 - β)) (maskCount b) (constrProb G n (maskSets b A))
  | 0, b, A, hA => by
      rw [maskCount_one]
      cases hb : b 0 with
      | false =>
          left
          refine ⟨rfl, ?_⟩
          funext x
          simp [constrProb, maskSets, hb, ind_univ]
      | true =>
          right
          refine ⟨0, 0, ind (A 0), A 0, rfl, hA 0, proj_ind_self _, ?_, ?_⟩
          · funext x
            simp [constrProb, maskSets, hb]
          · rw [nrm_ind, pow_zero, mul_one]
            exact Real.sqrt_le_sqrt (hA 0)
  | n + 1, b, A, hA => by
      have ih := tailBound_constrProb hG hlam1 n (Fin.tail b) (Fin.tail A) (fun i => hA i.succ)
      have hT := walk_spectralOp hG
      have hrec : constrProb G (n + 1) (maskSets b A)
          = proj (maskSets b A 0) (walk G (constrProb G n (maskSets (Fin.tail b) (Fin.tail A)))) :=
        rfl
      rw [maskCount_succ, hrec]
      rcases ih with ⟨hk, hh⟩ | ⟨j, r, u, D, hk, hD, hpu, hh, hnu⟩
      · rw [hk, hh, walk_const]
        cases hb : b 0 with
        | false =>
            left
            refine ⟨rfl, ?_⟩
            simp only [maskSets, hb]
            exact proj_univ _
        | true =>
            right
            refine ⟨0, 0, ind (A 0), A 0, rfl, hA 0, proj_ind_self _, ?_, ?_⟩
            · funext x
              simp [maskSets, hb, proj]
            · rw [nrm_ind, pow_zero, mul_one]
              exact Real.sqrt_le_sqrt (hA 0)
      · rw [hk, hh, ← Function.iterate_succ_apply' (walk G) r u]
        cases hb : b 0 with
        | false =>
            right
            refine ⟨j, r + 1, u, D, by simp, hD, hpu, ?_, hnu⟩
            simp only [maskSets, hb]
            exact proj_univ _
        | true =>
            right
            refine ⟨j + 1, 0, proj (A 0) ((walk G)^[r + 1] u), A 0, by simp; ring, hA 0,
              proj_proj _ _, ?_, ?_⟩
            · simp [maskSets, hb]
            · have hTr := hT.iterate (r + 1)
              have hstep := proj_op_two_sets hTr (pow_le_one₀ hT.nonneg hlam1) (A 0) D u
              rw [hpu] at hstep
              have hβ0 : 0 ≤ β := (density_nonneg D).trans hD
              have hx0 : 0 ≤ √(density (A 0) * density D) := Real.sqrt_nonneg _
              have hxβ : √(density (A 0) * density D) ≤ β := by
                calc √(density (A 0) * density D) ≤ √(β * β) := by
                      apply Real.sqrt_le_sqrt
                      exact mul_le_mul (hA 0) hD (density_nonneg _) hβ0
                  _ = β := Real.sqrt_mul_self hβ0
              have hx1 : √(density (A 0) * density D) ≤ 1 := by
                calc √(density (A 0) * density D) ≤ √(1 * 1) := by
                      apply Real.sqrt_le_sqrt
                      exact mul_le_mul (density_le_one _) (density_le_one _) (density_nonneg _)
                        zero_le_one
                  _ = 1 := by norm_num
              have hll : lam ^ (r + 1) ≤ lam := pow_le_of_le_one hT.nonneg hlam1 (by omega)
              have hfac := gap_factor_le hll hlam1 hxβ hx1
              have hfac0 : 0 ≤ lam ^ (r + 1) + (1 - lam ^ (r + 1)) * √(density (A 0) * density D) := by
                have : lam ^ (r + 1) ≤ 1 := pow_le_one₀ hT.nonneg hlam1
                nlinarith [pow_nonneg hT.nonneg (r + 1)]
              have hρ0 : 0 ≤ β + lam * (1 - β) := le_trans hfac0 hfac
              calc nrm (proj (A 0) ((walk G)^[r + 1] u))
                  ≤ (lam ^ (r + 1) + (1 - lam ^ (r + 1)) * √(density (A 0) * density D)) * nrm u :=
                    hstep
                _ ≤ (β + lam * (1 - β)) * (√β * (β + lam * (1 - β)) ^ j) :=
                    mul_le_mul hfac hnu (nrm_nonneg _) hρ0
                _ = √β * (β + lam * (1 - β)) ^ (j + 1) := by ring

/-- **Partially constrained hitting bound.** If the steps marked by `b` must lie in sets `A i` of
density at most `β`, the walk satisfies all constraints with probability at most
`(β + lam) ^ k` for `k = maskCount b`, and at most `β (β + lam (1 - β)) ^ j` when `k = j + 1`. -/
theorem walkProb_mask_le [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam β : ℝ}
    (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) (n : ℕ) (b : Fin (n + 1) → Bool)
    (A : Fin (n + 1) → Finset V) (hA : ∀ i, density (A i) ≤ β) :
    walkProb G n (maskSets b A) ≤ (β + lam) ^ maskCount b ∧
      ∀ j, maskCount b = j + 1 → walkProb G n (maskSets b A) ≤ β * (β + lam * (1 - β)) ^ j := by
  have hβ0 : 0 ≤ β := (density_nonneg (A 0)).trans (hA 0)
  have hl0 : 0 ≤ lam := hG.1
  rw [constrProb_eq_walk_avg]
  rcases tailBound_constrProb hG hlam1 n b A hA with ⟨hk, hh⟩ | ⟨j, r, u, D, hk, hD, hpu, hh, hnu⟩
  · rw [hk, hh, avg_const]
    exact ⟨by simp, fun j hj => absurd hj (by omega)⟩
  · have hT := walk_spectralOp hG
    have havg : avg ((walk G)^[r] u) = avg u := (hT.iterate r).avg_eq u
    have hmain : avg (constrProb G n (maskSets b A)) ≤ β * (β + lam * (1 - β)) ^ j := by
      rw [hh, havg, ← hpu]
      calc avg (proj D u) ≤ |avg (proj D u)| := le_abs_self _
        _ ≤ √(density D) * nrm u := abs_avg_proj_le D u
        _ ≤ √β * (√β * (β + lam * (1 - β)) ^ j) :=
            mul_le_mul (Real.sqrt_le_sqrt hD) hnu (nrm_nonneg _) (Real.sqrt_nonneg _)
        _ = β * (β + lam * (1 - β)) ^ j := by rw [← mul_assoc, Real.mul_self_sqrt hβ0]
    refine ⟨?_, fun j' hj' => ?_⟩
    · rw [hk]
      refine hmain.trans ?_
      have hρ0 : 0 ≤ β + lam * (1 - β) := by nlinarith
      have hρ : β + lam * (1 - β) ≤ β + lam := by nlinarith
      rw [pow_succ']
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ hρ0 hρ j) (pow_nonneg hρ0 j)
        (by linarith)
    · have : j' = j := by omega
      rw [this]
      exact hmain

end TailInvariant

section Subsets

/-- The probability that the walk visits `A i` at time `i` for every step `i ∈ S`. -/
noncomputable def subsetProb (G : LabelledGraph V L) (n : ℕ) (S : Finset (Fin (n + 1)))
    (A : Fin (n + 1) → Finset V) : ℝ :=
  avg (fun p : V × (Fin n → L) => ∏ i ∈ S, ind (A i) (walkPath G n p.1 p.2 i))

/-- The subset probability is the walk probability of the mask of `S`. -/
theorem subsetProb_eq_walkProb (G : LabelledGraph V L) (n : ℕ) (S : Finset (Fin (n + 1)))
    (A : Fin (n + 1) → Finset V) :
    subsetProb G n S A = walkProb G n (maskSets (fun i => decide (i ∈ S)) A) := by
  unfold subsetProb walkProb
  congr 1
  funext p
  have h : ∀ i, ind (maskSets (fun i => decide (i ∈ S)) A i) (walkPath G n p.1 p.2 i)
      = if i ∈ S then ind (A i) (walkPath G n p.1 p.2 i) else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [maskSets, hi, ind_univ]
  simp_rw [h]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- **AKS87 subset-time bound.** On a `lam`-spectral expander with `lam ≤ 1`, if every `A i` has
density at most `β`, then for every set of steps `S`,
`Pr[∀ i ∈ S, vᵢ ∈ A i] ≤ (β + lam) ^ |S|`, and `≤ β (β + lam (1 - β)) ^ (|S| - 1)` for
nonempty `S`. -/
theorem aks87_expander_walk_subset_bound [Nonempty V] [Nonempty L] {G : LabelledGraph V L}
    {lam β : ℝ} (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) (n : ℕ) (S : Finset (Fin (n + 1)))
    (A : Fin (n + 1) → Finset V) (hA : ∀ i, density (A i) ≤ β) :
    subsetProb G n S A ≤ (β + lam) ^ S.card ∧
      (S.Nonempty → subsetProb G n S A ≤ β * (β + lam * (1 - β)) ^ (S.card - 1)) := by
  obtain ⟨h1, h2⟩ := walkProb_mask_le hG hlam1 n (fun i => decide (i ∈ S)) A hA
  rw [maskCount_mem] at h1 h2
  rw [subsetProb_eq_walkProb]
  refine ⟨h1, fun hS => h2 _ ?_⟩
  have := hS.card_pos
  omega

/-- Subset probabilities are nonnegative. -/
theorem subsetProb_nonneg (G : LabelledGraph V L) (n : ℕ) (S : Finset (Fin (n + 1)))
    (A : Fin (n + 1) → Finset V) : 0 ≤ subsetProb G n S A :=
  avg_nonneg fun _ => Finset.prod_nonneg fun _ _ => ind_nonneg _ _

end Subsets

section Thresholds

/-- The number of steps `i` with `x i ∈ A i`, as a real number. -/
def hitSum {n : ℕ} (A : Fin n → Finset V) (x : Fin n → V) : ℝ := ∑ i, ind (A i) (x i)

omit [Fintype V] in
/-- The hit count is the cardinality of the set of hitting steps. -/
theorem hitSum_eq_card {n : ℕ} (A : Fin n → Finset V) (x : Fin n → V) :
    hitSum A x = ((Finset.univ.filter fun i => x i ∈ A i).card : ℝ) := by
  unfold hitSum ind
  rw [Finset.sum_boole]

/-- The probability that at least `θ` steps of the walk hit their sets. -/
noncomputable def thresholdProb (G : LabelledGraph V L) (n : ℕ) (A : Fin (n + 1) → Finset V)
    (θ : ℝ) : ℝ :=
  avg (fun p : V × (Fin n → L) => if θ ≤ hitSum A (walkPath G n p.1 p.2) then 1 else 0)

omit [Fintype V] in
/-- Pointwise union bound: if at least `k` steps hit, some `k`-subset of steps hits entirely. -/
theorem threshold_indicator_le {n : ℕ} (A : Fin n → Finset V) (x : Fin n → V) (k : ℕ) :
    (if (k : ℝ) ≤ hitSum A x then (1 : ℝ) else 0)
      ≤ ∑ S ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ S, ind (A i) (x i) := by
  have hnn : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      0 ≤ ∏ i ∈ S, ind (A i) (x i) := fun S _ => Finset.prod_nonneg fun i _ => ind_nonneg _ _
  split_ifs with h
  · rw [hitSum_eq_card] at h
    have hk : k ≤ (Finset.univ.filter fun i => x i ∈ A i).card := by exact_mod_cast h
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hk
    have hmem : T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩
    have hone : ∏ i ∈ T, ind (A i) (x i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have := hT hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [ind, this]
    rw [← hone]
    exact Finset.single_le_sum hnn hmem
  · exact Finset.sum_nonneg hnn

/-- **Threshold union bound.** At least `k` of the `n + 1` steps hit their sets with probability
at most `C(n + 1, k) (β + lam) ^ k`. -/
theorem threshold_union_bound [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam β : ℝ}
    (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) (n : ℕ) (A : Fin (n + 1) → Finset V)
    (hA : ∀ i, density (A i) ≤ β) (k : ℕ) :
    thresholdProb G n A k ≤ ((n + 1).choose k : ℝ) * (β + lam) ^ k := by
  unfold thresholdProb
  calc avg (fun p : V × (Fin n → L) =>
        if (k : ℝ) ≤ hitSum A (walkPath G n p.1 p.2) then (1 : ℝ) else 0)
      ≤ avg (fun p : V × (Fin n → L) => ∑ S ∈ Finset.powersetCard k Finset.univ,
          ∏ i ∈ S, ind (A i) (walkPath G n p.1 p.2 i)) :=
        avg_mono fun p => threshold_indicator_le A _ k
    _ = ∑ S ∈ Finset.powersetCard k Finset.univ, subsetProb G n S A := by
        rw [avg_sum]
        rfl
    _ ≤ ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (n + 1))), (β + lam) ^ k := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hc := (Finset.mem_powersetCard.mp hS).2
        rw [← hc]
        exact (aks87_expander_walk_subset_bound hG hlam1 n S A hA).1
    _ = ((n + 1).choose k : ℝ) * (β + lam) ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- The threshold union bound with `C(n + 1, k) ≤ 2 ^ (n + 1)`. -/
theorem threshold_two_pow_bound [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam β : ℝ}
    (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) (n : ℕ) (A : Fin (n + 1) → Finset V)
    (hA : ∀ i, density (A i) ≤ β) (k : ℕ) :
    thresholdProb G n A k ≤ 2 ^ (n + 1) * (β + lam) ^ k := by
  have hβ0 : 0 ≤ β := (density_nonneg (A 0)).trans (hA 0)
  refine (threshold_union_bound hG hlam1 n A hA k).trans ?_
  have hc : ((n + 1).choose k : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast Nat.choose_le_two_pow _ _
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg (add_nonneg hβ0 hG.1) k)

/-- **AKS87 majority error bound.** If `β + lam ≤ 1/8` and `2 k ≥ n + 1`, then at least `k` of the
`n + 1` walk steps hit their bad sets with probability at most `2 ^ (-k)`. -/
theorem aks87_expander_walk_majority_error [Nonempty V] [Nonempty L] {G : LabelledGraph V L}
    {lam β : ℝ} (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) (n : ℕ) (A : Fin (n + 1) → Finset V)
    (hA : ∀ i, density (A i) ≤ β) (hsmall : β + lam ≤ 1 / 8) (k : ℕ) (hk : n + 1 ≤ 2 * k) :
    thresholdProb G n A k ≤ (1 / 2) ^ k := by
  have hβ0 : 0 ≤ β := (density_nonneg (A 0)).trans (hA 0)
  refine (threshold_two_pow_bound hG hlam1 n A hA k).trans ?_
  have h2 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ (2 * k) := pow_le_pow_right₀ (by norm_num) hk
  have h8 : (β + lam) ^ k ≤ (1 / 8) ^ k := pow_le_pow_left₀ (add_nonneg hβ0 hG.1) hsmall k
  calc (2 : ℝ) ^ (n + 1) * (β + lam) ^ k ≤ 2 ^ (2 * k) * (1 / 8) ^ k :=
        mul_le_mul h2 h8 (pow_nonneg (add_nonneg hβ0 hG.1) k) (by positivity)
    _ = (1 / 2) ^ k := by
        rw [pow_mul, ← mul_pow]
        norm_num

/-- The majority error bound with the explicit thresholds `β ≤ 1/16` and `lam ≤ 1/16`. -/
theorem aks87_majority_error_sixteenth [Nonempty V] [Nonempty L] {G : LabelledGraph V L}
    {lam β : ℝ} (hG : IsSpectral G lam) (hlam : lam ≤ 1 / 16) (n : ℕ)
    (A : Fin (n + 1) → Finset V) (hA : ∀ i, density (A i) ≤ β) (hβ : β ≤ 1 / 16) (k : ℕ)
    (hk : n + 1 ≤ 2 * k) :
    thresholdProb G n A k ≤ (1 / 2) ^ k :=
  aks87_expander_walk_majority_error hG (by linarith) n A hA (by linarith) k hk

end Thresholds

section Chernoff

/-- **Exponential-moment bound.** For `x ≥ 0`,
`𝔼[∏ᵢ (1 + x 1_{A i}(vᵢ))] ≤ (1 + x (β + lam)) ^ (n + 1)`. The left side is `𝔼[(1 + x) ^ hits]`;
the right side is the same moment of a binomial variable with success probability `β + lam`. -/
theorem aks87_expander_walk_mgf [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam β : ℝ}
    (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) (n : ℕ) (A : Fin (n + 1) → Finset V)
    (hA : ∀ i, density (A i) ≤ β) {x : ℝ} (hx : 0 ≤ x) :
    avg (fun p : V × (Fin n → L) => ∏ i, (1 + x * ind (A i) (walkPath G n p.1 p.2 i)))
      ≤ (1 + x * (β + lam)) ^ (n + 1) := by
  have hβ0 : 0 ≤ β := (density_nonneg (A 0)).trans (hA 0)
  have hexp : ∀ p : V × (Fin n → L),
      ∏ i, (1 + x * ind (A i) (walkPath G n p.1 p.2 i))
        = ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
            x ^ S.card * ∏ i ∈ S, ind (A i) (walkPath G n p.1 p.2 i) := by
    intro p
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hexp]
  rw [avg_sum]
  calc ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
        avg (fun p : V × (Fin n → L) => x ^ S.card * ∏ i ∈ S, ind (A i) (walkPath G n p.1 p.2 i))
      = ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, x ^ S.card * subsetProb G n S A := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [avg_const_mul]
        rfl
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, x ^ S.card * (β + lam) ^ S.card := by
        refine Finset.sum_le_sum fun S _ => ?_
        exact mul_le_mul_of_nonneg_left (aks87_expander_walk_subset_bound hG hlam1 n S A hA).1
          (pow_nonneg hx _)
    _ = ∏ _i : Fin (n + 1), (1 + x * (β + lam)) := by
        rw [Finset.prod_one_add]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_const, mul_pow]
    _ = (1 + x * (β + lam)) ^ (n + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [Fintype V] in
/-- For an indicator value `a ∈ {0, 1}`, `exp (r a) = 1 + (exp r - 1) a`. -/
theorem exp_mul_ind (r : ℝ) (A : Finset V) (y : V) :
    Real.exp (r * ind A y) = 1 + (Real.exp r - 1) * ind A y := by
  unfold ind
  split_ifs <;> simp

/-- The elementary bound `exp r - 1 ≤ r + r²` for `0 ≤ r ≤ 1`. -/
theorem exp_sub_one_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Real.exp r - 1 ≤ r + r ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := r) (by rw [abs_of_nonneg hr0]; exact hr1)
  have := le_abs_self (Real.exp r - 1 - r)
  linarith

/-- **Expander Chernoff bound, exponential form.** For `0 ≤ r ≤ 1` and every threshold `θ`,
`Pr[hits ≥ θ] ≤ exp ((r + r²) (β + lam) (n + 1) - r θ)`. -/
theorem aks87_expander_chernoff_exp [Nonempty V] [Nonempty L] {G : LabelledGraph V L}
    {lam β : ℝ} (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) (n : ℕ) (A : Fin (n + 1) → Finset V)
    (hA : ∀ i, density (A i) ≤ β) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    thresholdProb G n A θ ≤ Real.exp ((r + r ^ 2) * (β + lam) * (n + 1) - r * θ) := by
  have hβ0 : 0 ≤ β := (density_nonneg (A 0)).trans (hA 0)
  have hp0 : 0 ≤ β + lam := add_nonneg hβ0 hG.1
  set y : ℝ := Real.exp r - 1 with hy
  have hy0 : 0 ≤ y := by
    rw [hy]
    linarith [Real.add_one_le_exp r]
  -- Pointwise Markov: the indicator is at most `exp (r (hits - θ))`.
  have hpt : ∀ p : V × (Fin n → L),
      (if θ ≤ hitSum A (walkPath G n p.1 p.2) then (1 : ℝ) else 0)
        ≤ Real.exp (-(r * θ)) * ∏ i, (1 + y * ind (A i) (walkPath G n p.1 p.2 i)) := by
    intro p
    have hprod : ∏ i, (1 + y * ind (A i) (walkPath G n p.1 p.2 i))
        = Real.exp (r * hitSum A (walkPath G n p.1 p.2)) := by
      rw [hitSum, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [exp_mul_ind]
    rw [hprod, ← Real.exp_add]
    split_ifs with h
    · exact Real.one_le_exp (by nlinarith)
    · exact (Real.exp_pos _).le
  unfold thresholdProb
  calc avg (fun p : V × (Fin n → L) =>
        if θ ≤ hitSum A (walkPath G n p.1 p.2) then (1 : ℝ) else 0)
      ≤ avg (fun p : V × (Fin n → L) =>
          Real.exp (-(r * θ)) * ∏ i, (1 + y * ind (A i) (walkPath G n p.1 p.2 i))) :=
        avg_mono hpt
    _ = Real.exp (-(r * θ)) * avg (fun p : V × (Fin n → L) =>
          ∏ i, (1 + y * ind (A i) (walkPath G n p.1 p.2 i))) := avg_const_mul _ _
    _ ≤ Real.exp (-(r * θ)) * (1 + y * (β + lam)) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (aks87_expander_walk_mgf hG hlam1 n A hA hy0)
          (Real.exp_pos _).le
    _ ≤ Real.exp (-(r * θ)) * Real.exp (y * (β + lam)) ^ (n + 1) := by
        gcongr
        linarith [Real.add_one_le_exp (y * (β + lam))]
    _ = Real.exp (-(r * θ)) * Real.exp ((n + 1 : ℕ) * (y * (β + lam))) := by
        rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (-(r * θ)) * Real.exp ((r + r ^ 2) * (β + lam) * (n + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        have hyr : y ≤ r + r ^ 2 := exp_sub_one_le hr0 hr1
        have hn : (0 : ℝ) ≤ n + 1 := by positivity
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hyr hp0) hn]
    _ = Real.exp ((r + r ^ 2) * (β + lam) * (n + 1) - r * θ) := by
        rw [← Real.exp_add]
        ring_nf

/-- **Expander Chernoff bound.** For `0 ≤ ε ≤ 1`,
`Pr[hits ≥ (β + lam + ε) (n + 1)] ≤ exp (-(1 - β - lam) ε² (n + 1))`. -/
theorem aks87_expander_chernoff [Nonempty V] [Nonempty L] {G : LabelledGraph V L}
    {lam β : ℝ} (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) (n : ℕ) (A : Fin (n + 1) → Finset V)
    (hA : ∀ i, density (A i) ≤ β) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    thresholdProb G n A ((β + lam + ε) * (n + 1))
      ≤ Real.exp (-((1 - (β + lam)) * ε ^ 2 * (n + 1))) := by
  refine (aks87_expander_chernoff_exp hG hlam1 n A hA hε0 hε1 _).trans (le_of_eq ?_)
  congr 1
  ring

/-- The Chernoff bound with `r = ε / 2`: for `0 ≤ ε ≤ 2`,
`Pr[hits ≥ (β + lam + ε) (n + 1)] ≤ exp (-(2 - β - lam) ε² (n + 1) / 4)`. -/
theorem aks87_expander_chernoff_half [Nonempty V] [Nonempty L] {G : LabelledGraph V L}
    {lam β : ℝ} (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) (n : ℕ) (A : Fin (n + 1) → Finset V)
    (hA : ∀ i, density (A i) ≤ β) {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) :
    thresholdProb G n A ((β + lam + ε) * (n + 1))
      ≤ Real.exp (-((2 - (β + lam)) * ε ^ 2 * (n + 1) / 4)) := by
  refine (aks87_expander_chernoff_exp hG hlam1 n A hA (r := ε / 2) (by linarith) (by linarith)
    _).trans (le_of_eq ?_)
  congr 1
  ring

/-- The complement of a set counts the misses: `1_{V \ B} = 1 - 1_B`. -/
theorem ind_compl (B : Finset V) (y : V) : ind (Finset.univ \ B) y = 1 - ind B y := by
  unfold ind
  by_cases h : y ∈ B <;> simp [h]

/-- The complement of a set of density `β` has density `1 - β`. -/
theorem density_compl [Nonempty V] (B : Finset V) :
    density (Finset.univ \ B) = 1 - density B := by
  unfold density
  have h : ind (Finset.univ \ B) = fun y => 1 - ind B y := funext (ind_compl B)
  rw [h, avg_sub, avg_const]

/-- The probability that the fraction of walk steps inside `B` deviates from `μ(B)` by at least
`δ`: `Pr[|hits - μ(B) (n + 1)| ≥ δ (n + 1)]`. -/
noncomputable def deviationProb (G : LabelledGraph V L) (n : ℕ) (B : Finset V) (δ : ℝ) : ℝ :=
  avg (fun p : V × (Fin n → L) =>
    if δ * (n + 1) ≤ |hitSum (fun _ => B) (walkPath G n p.1 p.2) - density B * (n + 1)|
    then 1 else 0)

/-- **Two-sided expander Chernoff bound.** On a `lam`-spectral expander with `lam ≤ 1`, for every
set `B` of density `μ` and `0 ≤ ε ≤ 2`, the fraction of the `n + 1` walk steps inside `B`
deviates from `μ` by at least `lam + ε` with probability at most
`2 exp (-(1 - lam) ε² (n + 1) / 4)`. -/
theorem aks87_expander_two_sided_chernoff [Nonempty V] [Nonempty L] {G : LabelledGraph V L}
    {lam : ℝ} (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) (n : ℕ) (B : Finset V) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) :
    deviationProb G n B (lam + ε) ≤ 2 * Real.exp (-((1 - lam) * ε ^ 2 * (n + 1) / 4)) := by
  set μ := density B with hμ
  have hμ0 : 0 ≤ μ := density_nonneg B
  have hμ1 : μ ≤ 1 := density_le_one B
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  set t : ℝ := n + 1 with ht
  have hup := aks87_expander_chernoff_half hG hlam1 n (fun _ => B) (fun _ => le_rfl) hε0 hε2
  have hlow := aks87_expander_chernoff_half hG hlam1 n (fun _ => Finset.univ \ B)
    (fun _ => le_rfl) hε0 hε2
  rw [density_compl] at hlow
  have hcomp : ∀ x : Fin (n + 1) → V,
      hitSum (fun _ => Finset.univ \ B) x = t - hitSum (fun _ => B) x := by
    intro x
    unfold hitSum
    simp_rw [ind_compl]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ht]
    push_cast
    ring
  have hpt : ∀ p : V × (Fin n → L),
      (if (lam + ε) * t ≤ |hitSum (fun _ => B) (walkPath G n p.1 p.2) - μ * t| then (1 : ℝ)
        else 0)
        ≤ (if (μ + lam + ε) * t ≤ hitSum (fun _ => B) (walkPath G n p.1 p.2) then 1 else 0)
          + (if (1 - μ + lam + ε) * t
              ≤ hitSum (fun _ => Finset.univ \ B) (walkPath G n p.1 p.2) then 1 else 0) := by
    intro p
    rw [hcomp]
    set s := hitSum (fun _ => B) (walkPath G n p.1 p.2)
    by_cases h : (lam + ε) * t ≤ |s - μ * t|
    · rcases le_abs'.mp h with h' | h'
      · have h2 : (1 - μ + lam + ε) * t ≤ t - s := by linarith
        simp only [h, h2, ↓reduceIte]
        split_ifs <;> norm_num
      · have h2 : (μ + lam + ε) * t ≤ s := by linarith
        simp only [h, h2, ↓reduceIte]
        split_ifs <;> norm_num
    · simp only [h, ↓reduceIte]
      split_ifs <;> norm_num
  have hexp_le : ∀ q : ℝ, q ≤ 1 + lam →
      Real.exp (-((2 - q) * ε ^ 2 * t / 4)) ≤ Real.exp (-((1 - lam) * ε ^ 2 * t / 4)) := by
    intro q hq
    apply Real.exp_le_exp.mpr
    have : 0 ≤ ε ^ 2 * t := by positivity
    nlinarith
  unfold deviationProb
  calc avg (fun p : V × (Fin n → L) =>
        if (lam + ε) * t ≤ |hitSum (fun _ => B) (walkPath G n p.1 p.2) - μ * t| then (1 : ℝ)
          else 0)
      ≤ avg (fun p : V × (Fin n → L) =>
          (if (μ + lam + ε) * t ≤ hitSum (fun _ => B) (walkPath G n p.1 p.2) then (1 : ℝ) else 0)
          + (if (1 - μ + lam + ε) * t
              ≤ hitSum (fun _ => Finset.univ \ B) (walkPath G n p.1 p.2) then 1 else 0)) :=
        avg_mono hpt
    _ = thresholdProb G n (fun _ => B) ((μ + lam + ε) * t)
          + thresholdProb G n (fun _ => Finset.univ \ B) ((1 - μ + lam + ε) * t) := avg_add _ _
    _ ≤ Real.exp (-((2 - (μ + lam)) * ε ^ 2 * t / 4))
          + Real.exp (-((2 - (1 - μ + lam)) * ε ^ 2 * t / 4)) := add_le_add hup hlow
    _ ≤ Real.exp (-((1 - lam) * ε ^ 2 * t / 4)) + Real.exp (-((1 - lam) * ε ^ 2 * t / 4)) :=
        add_le_add (hexp_le _ (by linarith)) (hexp_le _ (by linarith))
    _ = 2 * Real.exp (-((1 - lam) * ε ^ 2 * t / 4)) := by ring

end Chernoff

end PNP.AKS87ExpanderChernoffCore
