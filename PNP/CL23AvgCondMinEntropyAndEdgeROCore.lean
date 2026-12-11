/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NisanZuckermanExtractorCore
import PNP.GPT22LinearBPAndAffineMixedCore
import PNP.GPT22FullBPAndRefutationCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Average Conditional Min-Entropy, Rational Ordered Sums, and Edge Read-Once Linear BPs (`CL23`)

This module formalizes the information-theoretic preliminaries (Section 2 and Appendix C) and the
edge read-once linear branching program model (Section 1.1 and Appendix A) from
Eshan Chattopadhyay and Jyun-Jie Liao, *Hardness Against Linear Branching Programs and More*
(*CCC 2023*, LIPIcs Vol. 264, Art. 9, pp. 9:1–9:27,
`https://doi.org/10.4230/LIPIcs.CCC.2023.9`, ECCC `TR22-153`):

1. **Average Conditional Min-Entropy (`CL23 §2.2–2.3`, `Lemmas 22, 24, 25`):**
   - Defines exact rational average conditional max-probability `avgCondMaxProb D`
     (representing `2^{-H̃_∞(X | Z)}`), `HasAvgCondMaxProb`, and dyadic `HasAvgCondMinEntropy`.
   - Proves the finite-support chain rule (`cl23_lemma24_dors_chain_rule` and dyadic
     `cl23_lemma24_dors_chain_rule_dyadic`) and worst-case Markov conversion
     (`cl23_lemma25_dors_worst_case`).
2. **Seeded Extractors, Entropy Loss, & Non-Uniform-Seed LHL (`CL23 §2.4`, `Lemmas 27, 28`):**
   - Defines `IsSeededExtractorOn` with deterministic side output `g`, proves seed min-entropy
     loss (`cl23_lemma27_seed_entropy_loss`), proves the non-uniform-seed almost `2`-universal
     Leftover Hash Lemma (`cl23_lemma28_almost_universal_lhl_sq`), and connects directly to
     `PNP.NisanZuckermanExtractorCore.twoUniversal_lhl_minEntropy`.
3. **Discrete Rational Ordered Sums (`Appendix C Lemma 53`) & Sign-Fixed `Lemma 29`:**
   - Replaces real-valued step integrals with discrete sorted-sum telescoping over `Fin N`
     (`ordered_sum_antitone_bound`, `cl23_appC_lemma53_discrete`), proving the `2 * (p / p₀) * ε`
     low-entropy degradation bound.
   - Fixes the three printed errors in `Appendix C Lemma 29` (comparing `(Ext(X, Y), E, g(E, Y))`
     against `(U_m, E, g(E, Y))`, splitting the `p₀ < p_e` low-min-entropy branch, and proving
     `2 * (1 / p₀) * avgCondMaxProb ≤ 2`, i.e., `2^{-H̃_∞(X | E)} · 2^{k+1} ≤ 2`) in
     `cl23_lemma29_avg_cond_extractor`.
4. **Edge Read-Once Linear BPs (`Definition 2`, `Appendix A Claims 48 & 49`):**
   - Defines `CL23PreSubspace` and `IsCL23EdgeReadOnce` on `PNP.GPT22LinearBPAndAffineMixedCore.LinearBP`.
   - Proves `IsStronglyReadOnce → IsCL23EdgeReadOnce` (`cl23_appA_claim48_strongly_ro_to_edge_ro`)
     and constructs the 4-inner-node separation witness `ce4` (`cl23_appA_claim49_separation`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CL23AvgCondMinEntropyAndEdgeROCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod zmodToVec f2Dot vecZMod_zero vecZMod_xor vecZMod_injective
    vecZModEquiv)
open PNP.HHLAffineSubspaceFourierCore (LinearSubspace subspaceDim)
open PNP.NisanZuckermanExtractorCore
  (probEvent probEvent_mono probEvent_mapDist expect unifDist unifDist_apply diracDist
    mapDist mapDist_id mapDist_comp prodDist prodDist_apply marginalFst marginalFst_apply
    marginalSnd marginalSnd_apply condSndFiber tvDist l1Dist tvDist_nonneg tvDist_symm
    tvDist_triangle tvDist_le_one tvDist_mapDist_le tvDist_eq_sum_condSndFiber tvDist_achieved
    abs_probEvent_sub_le_tvDist colProb colProb_nonneg colProb_le_maxProb
    four_mul_tvDist_unif_sq_le HasMaxProb HasMinEntropy HasMaxProb.mono HasMinEntropy.mono
    twoUniversal_lhl_minEntropy markov_probEvent)
open PNP.GPT22LinearBPAndAffineMixedCore
  (LinearBPNode LinearBP LinearBP.size LinearBP.child LinearBP.eval LinearBP.evalAt
    LinearBP.evalAt_inner LinearBP.evalAt_sink CanReach PreQueries PreSubspace
    preSubspace_root PostQueries PostSubspace postSubspace_sink preSubspace_edge_le
    IsWeaklyReadOnce IsStronglyReadOnce stronglyRO_pre_inf_post_eq_bot)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Alias for finite probability distributions in `PNP.NisanZuckermanExtractorCore`. -/
abbrev NZDist := PNP.NisanZuckermanExtractorCore.Dist

/-! ## Section 1: Conditional Statistical Distance & Average Conditional Min-Entropy -/

section AvgCondMinEntropy

/-- Exact rational average conditional max-probability
`avgCondMaxProb D = ∑ z, max_x D.p (x, z) = E_{z ~ Z}[max_x Pr[X = x | Z = z]] = 2^{-H̃_∞(X|Z)}`. -/
def avgCondMaxProb {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (D : NZDist (α × β)) : ℚ :=
  ∑ z : β, Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p (x, z))

/-- `avgCondMaxProb D` is strictly positive for any finite joint distribution `D` over
`[Nonempty α]`. -/
theorem avgCondMaxProb_pos {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (D : NZDist (α × β)) : 0 < avgCondMaxProb D := by
  have hcard : (0 : ℚ) < (Fintype.card α : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (1 : ℚ) ≤ (Fintype.card α : ℚ) * avgCondMaxProb D := by
    calc (1 : ℚ) = ∑ p : α × β, D.p p := D.sum_one.symm
      _ = ∑ z : β, ∑ x : α, D.p (x, z) := by rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ ≤ ∑ z : β, (Fintype.card α : ℚ) *
            Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p (x, z)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          calc ∑ x : α, D.p (x, z)
              ≤ ∑ _x : α, Finset.univ.sup' Finset.univ_nonempty (fun y : α => D.p (y, z)) :=
                Finset.sum_le_sum fun x _ =>
                  Finset.le_sup' (fun y : α => D.p (y, z)) (Finset.mem_univ x)
            _ = (Fintype.card α : ℚ) *
                  Finset.univ.sup' Finset.univ_nonempty (fun y : α => D.p (y, z)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card α : ℚ) * avgCondMaxProb D := by rw [← Finset.mul_sum]; rfl
  nlinarith

/-- `avgCondMaxProb D ≤ 1` for every finite joint distribution `D`. -/
theorem avgCondMaxProb_le_one {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [DecidableEq β]
    (D : NZDist (α × β)) : avgCondMaxProb D ≤ 1 := by
  calc avgCondMaxProb D
      ≤ ∑ z : β, (marginalSnd D).p z := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [Finset.sup'_le_iff]
        intro x _
        rw [marginalSnd_apply]
        exact Finset.single_le_sum (fun x' _ => D.nonneg (x', z)) (Finset.mem_univ x)
    _ = 1 := (marginalSnd D).sum_one

/-- Exact conditional-fiber expansion of `avgCondMaxProb D`. -/
theorem avgCondMaxProb_eq_sum_condSndFiber {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [DecidableEq β] (D : NZDist (α × β)) :
    avgCondMaxProb D =
      ∑ z : β, if h : 0 < (marginalSnd D).p z then
        (marginalSnd D).p z *
          Finset.univ.sup' Finset.univ_nonempty (fun x : α => (condSndFiber D z h).p x)
      else 0 := by
  unfold avgCondMaxProb
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : 0 < (marginalSnd D).p z
  · simp only [hz, ↓reduceDIte]
    have hne : (marginalSnd D).p z ≠ 0 := ne_of_gt hz
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro x _
      have hle := Finset.le_sup' (fun y : α => (condSndFiber D z hz).p y) (Finset.mem_univ x)
      have hmul := mul_le_mul_of_nonneg_left hle hz.le
      dsimp only [condSndFiber] at hmul
      rwa [mul_div_cancel₀ _ hne] at hmul
    · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun x : α => (condSndFiber D z hz).p x)
      rw [hx₀]
      have hle := Finset.le_sup' (fun y : α => D.p (y, z)) (Finset.mem_univ x₀)
      dsimp only [condSndFiber]
      rwa [mul_div_cancel₀ _ hne]
  · simp only [hz, ↓reduceDIte]
    have hm0 : (marginalSnd D).p z = 0 := le_antisymm (not_lt.mp hz) ((marginalSnd D).nonneg z)
    have h0 : ∀ x : α, D.p (x, z) = 0 := fun x => by
      have hle : D.p (x, z) ≤ (marginalSnd D).p z := by
        rw [marginalSnd_apply]
        exact Finset.single_le_sum (fun x' _ => D.nonneg (x', z)) (Finset.mem_univ x)
      linarith [D.nonneg (x, z)]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro x _; rw [h0 x]
    · obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
      exact le_trans (le_of_eq (h0 x₀).symm)
        (Finset.le_sup' (fun x : α => D.p (x, z)) (Finset.mem_univ x₀))

/-- Average conditional max-probability upper bound `2^{-H̃_∞(X | Z)} ≤ pMax`. -/
def HasAvgCondMaxProb {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (D : NZDist (α × β)) (pMax : ℚ) : Prop :=
  avgCondMaxProb D ≤ pMax

/-- Dyadic average conditional min-entropy predicate `H̃_∞(X | Z) ≥ k`. -/
def HasAvgCondMinEntropy {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (D : NZDist (α × β)) (k : Nat) : Prop :=
  HasAvgCondMaxProb D ((1 : ℚ) / (2 : ℚ) ^ k)

/-- Monotonicity of `HasAvgCondMaxProb`. -/
theorem HasAvgCondMaxProb.mono {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    {D : NZDist (α × β)} {p₁ p₂ : ℚ} (h : HasAvgCondMaxProb D p₁) (hle : p₁ ≤ p₂) :
    HasAvgCondMaxProb D p₂ :=
  le_trans h hle

/-- Re-associate a joint distribution on `(α × β) × γ` to `α × (β × γ)`. -/
def reassocDist {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (D : NZDist ((α × β) × γ)) : NZDist (α × (β × γ)) where
  p x := D.p ((x.1, x.2.1), x.2.2)
  nonneg x := D.nonneg ((x.1, x.2.1), x.2.2)
  sum_one := by
    let e : (α × β) × γ ≃ α × (β × γ) :=
      { toFun := fun p => (p.1.1, (p.1.2, p.2))
        invFun := fun q => ((q.1, q.2.1), q.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    have heq : (∑ x : α × β × γ, D.p ((x.1, x.2.1), x.2.2)) = ∑ p : (α × β) × γ, D.p p :=
      Equiv.sum_comp e.symm (fun p => D.p p)
    rw [heq, D.sum_one]

/-- Marginalize out the middle coordinate `β` from a distribution on `(α × β) × γ`. -/
def dropMidDist {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (D : NZDist ((α × β) × γ)) : NZDist (α × γ) where
  p xz := ∑ y : β, D.p ((xz.1, y), xz.2)
  nonneg xz := Finset.sum_nonneg fun y _ => D.nonneg ((xz.1, y), xz.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hsum : (∑ x : α, ∑ z : γ, ∑ y : β, D.p ((x, y), z)) =
        ∑ p : (α × β) × γ, D.p p := by
      have h1 : (∑ x : α, ∑ z : γ, ∑ y : β, D.p ((x, y), z)) =
          ∑ x : α, ∑ y : β, ∑ z : γ, D.p ((x, y), z) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have h2 : (∑ xy : α × β, ∑ z : γ, D.p (xy, z)) =
          ∑ x : α, ∑ y : β, ∑ z : γ, D.p ((x, y), z) :=
        Fintype.sum_prod_type fun xy => ∑ z : γ, D.p (xy, z)
      have h3 : (∑ p : (α × β) × γ, D.p p) =
          ∑ xy : α × β, ∑ z : γ, D.p (xy, z) :=
        Fintype.sum_prod_type D.p
      rw [h1, ← h2, ← h3]
    rw [hsum]
    exact D.sum_one

/-- **DORS Average Conditional Min-Entropy Chain Rule (`CL23 Lemma 24`):**
If conditioned on every `z ∈ Supp(Z)`, `Y` takes values in a set `S z` of cardinality at most `M`,
then `avgCondMaxProb (X | (Y, Z)) ≤ M * avgCondMaxProb ((X, Y) | Z)` and
`avgCondMaxProb ((X, Y) | Z) ≤ avgCondMaxProb (X | Z)`. -/
theorem cl23_lemma24_dors_chain_rule {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] (D : NZDist ((α × β) × γ)) (S : γ → Finset β) (M : Nat)
    (hCard : ∀ z : γ, (S z).card ≤ M)
    (hSupp : ∀ x : α, ∀ y : β, ∀ z : γ, 0 < D.p ((x, y), z) → y ∈ S z) :
    avgCondMaxProb (reassocDist D) ≤ (M : ℚ) * avgCondMaxProb D ∧
    avgCondMaxProb D ≤ avgCondMaxProb (dropMidDist D) := by
  constructor
  · have hsum_re : avgCondMaxProb (reassocDist D) =
        ∑ z : γ, ∑ y : β, Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p ((x, y), z)) := by
      dsimp only [avgCondMaxProb, reassocDist]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hsum_re]
    unfold avgCondMaxProb
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hzero : ∀ y : β, y ∉ S z →
        Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p ((x, y), z)) = 0 := by
      intro y hy
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro x _
        by_contra hpos
        have hgt : 0 < D.p ((x, y), z) :=
          lt_of_le_of_ne (D.nonneg ((x, y), z)) (fun h => hpos (by linarith))
        exact hy (hSupp x y z hgt)
      · obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
        exact le_trans (D.nonneg ((x₀, y), z))
          (Finset.le_sup' (fun x : α => D.p ((x, y), z)) (Finset.mem_univ x₀))
    have hsub : (∑ y : β, Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p ((x, y), z))) =
        ∑ y ∈ S z, Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p ((x, y), z)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hzero y hy
    rw [hsub]
    calc ∑ y ∈ S z, Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p ((x, y), z))
        ≤ ∑ _y ∈ S z,
            Finset.univ.sup' Finset.univ_nonempty (fun xy : α × β => D.p (xy, z)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Finset.sup'_le_iff]
          intro x _
          exact Finset.le_sup' (fun xy : α × β => D.p (xy, z)) (Finset.mem_univ (x, y))
      _ = ((S z).card : ℚ) *
            Finset.univ.sup' Finset.univ_nonempty (fun xy : α × β => D.p (xy, z)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℚ) *
            Finset.univ.sup' Finset.univ_nonempty (fun xy : α × β => D.p (xy, z)) := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hCard z)) ?_
          obtain ⟨xy₀⟩ := (inferInstance : Nonempty (α × β))
          exact le_trans (D.nonneg (xy₀, z))
            (Finset.le_sup' (fun xy : α × β => D.p (xy, z)) (Finset.mem_univ xy₀))
  · unfold avgCondMaxProb dropMidDist
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.sup'_le_iff]
    intro xy _
    have hxy : D.p (xy, z) ≤ ∑ y : β, D.p ((xy.1, y), z) :=
      Finset.single_le_sum (fun y _ => D.nonneg ((xy.1, y), z)) (Finset.mem_univ xy.2)
    exact le_trans hxy
      (Finset.le_sup' (fun x : α => ∑ y : β, D.p ((x, y), z)) (Finset.mem_univ xy.1))

/-- Dyadic version of `CL23 Lemma 24`: conditioning on `Y` of conditional support size `≤ 2^lam`
loses at most `lam` bits of average conditional min-entropy. -/
theorem cl23_lemma24_dors_chain_rule_dyadic {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] (D : NZDist ((α × β) × γ)) (S : γ → Finset β) (k lam : Nat)
    (hk : lam ≤ k) (hAvg : HasAvgCondMinEntropy D k)
    (hCard : ∀ z : γ, (S z).card ≤ 2 ^ lam)
    (hSupp : ∀ x : α, ∀ y : β, ∀ z : γ, 0 < D.p ((x, y), z) → y ∈ S z) :
    HasAvgCondMinEntropy (reassocDist D) (k - lam) := by
  have hcr := (cl23_lemma24_dors_chain_rule D S (2 ^ lam) hCard hSupp).1
  have hmul : (2 ^ lam : ℚ) * avgCondMaxProb D ≤ (2 ^ lam : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k) :=
    mul_le_mul_of_nonneg_left hAvg (by positivity)
  have hpow : (2 ^ lam : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k) = (1 : ℚ) / (2 : ℚ) ^ (k - lam) := by
    have hkeq : k = lam + (k - lam) := (Nat.add_sub_of_le hk).symm
    nth_rw 1 [hkeq]
    rw [pow_add]
    have h1 : (2 : ℚ) ^ lam ≠ 0 := by positivity
    have h2 : (2 : ℚ) ^ (k - lam) ≠ 0 := by positivity
    field_simp [h1, h2]
  push_cast at hcr
  exact le_trans hcr (hmul.trans_eq hpow)

/-- Exact invariance of `avgCondMaxProb` when `X` and `Y` are conditionally independent given `Z`. -/
theorem avgCondMaxProb_cond_indep {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [DecidableEq γ] (D : NZDist ((α × β) × γ))
    (hIndep : ∀ (z : γ) (hz : 0 < (marginalSnd D).p z),
      ∃ (Xz : NZDist α) (Yz : NZDist β), condSndFiber D z hz = prodDist Xz Yz) :
    avgCondMaxProb (reassocDist D) = avgCondMaxProb (dropMidDist D) := by
  have hsum_re : avgCondMaxProb (reassocDist D) =
      ∑ z : γ, ∑ y : β, Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p ((x, y), z)) := by
    dsimp only [avgCondMaxProb, reassocDist]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsum_re]
  unfold avgCondMaxProb dropMidDist
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : 0 < (marginalSnd D).p z
  · obtain ⟨Xz, Yz, hfib⟩ := hIndep z hz
    have hD_eq : ∀ x y, D.p ((x, y), z) = (marginalSnd D).p z * (Xz.p x * Yz.p y) := by
      intro x y
      have h1 : (condSndFiber D z hz).p (x, y) = Xz.p x * Yz.p y := by
        rw [hfib, prodDist_apply]
      dsimp only [condSndFiber] at h1
      have hne : (marginalSnd D).p z ≠ 0 := ne_of_gt hz
      calc D.p ((x, y), z)
          = (marginalSnd D).p z * (D.p ((x, y), z) / (marginalSnd D).p z) := by
            field_simp [hne]
        _ = (marginalSnd D).p z * (Xz.p x * Yz.p y) := by rw [h1]
    have hsup_y : ∀ y : β,
        Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p ((x, y), z)) =
          ((marginalSnd D).p z * Yz.p y) *
            Finset.univ.sup' Finset.univ_nonempty (fun x : α => Xz.p x) := by
      intro y
      have hnn : 0 ≤ (marginalSnd D).p z * Yz.p y := mul_nonneg hz.le (Yz.nonneg y)
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro x _; rw [hD_eq]
        have hle := Finset.le_sup' (fun x' : α => Xz.p x') (Finset.mem_univ x)
        calc (marginalSnd D).p z * (Xz.p x * Yz.p y)
            = ((marginalSnd D).p z * Yz.p y) * Xz.p x := by ring
          _ ≤ ((marginalSnd D).p z * Yz.p y) *
                Finset.univ.sup' Finset.univ_nonempty (fun x' : α => Xz.p x') :=
              mul_le_mul_of_nonneg_left hle hnn
      · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : α => Xz.p x)
        rw [hx₀]
        have hle := Finset.le_sup' (fun x : α => D.p ((x, y), z)) (Finset.mem_univ x₀)
        rw [hD_eq x₀ y] at hle
        linarith [show ((marginalSnd D).p z * Yz.p y) * Xz.p x₀ =
          (marginalSnd D).p z * (Xz.p x₀ * Yz.p y) by ring]
    have hLHS : ∑ y : β, Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p ((x, y), z)) =
        (marginalSnd D).p z * Finset.univ.sup' Finset.univ_nonempty (fun x : α => Xz.p x) := by
      simp_rw [hsup_y]
      have hrew : ∀ y : β,
          (marginalSnd D).p z * Yz.p y *
            Finset.univ.sup' Finset.univ_nonempty (fun x : α => Xz.p x) =
          Yz.p y * ((marginalSnd D).p z *
            Finset.univ.sup' Finset.univ_nonempty (fun x : α => Xz.p x)) := fun y => by ring
      simp_rw [hrew, ← Finset.sum_mul, Yz.sum_one, one_mul]
    have hdrop : ∀ x : α, (∑ y : β, D.p ((x, y), z)) = (marginalSnd D).p z * Xz.p x := by
      intro x
      simp_rw [hD_eq]
      have hrew : ∀ y : β, (marginalSnd D).p z * (Xz.p x * Yz.p y) =
          ((marginalSnd D).p z * Xz.p x) * Yz.p y := fun y => by ring
      simp_rw [hrew, ← Finset.mul_sum, Yz.sum_one, mul_one]
    have hRHS : Finset.univ.sup' Finset.univ_nonempty (fun x : α => ∑ y : β, D.p ((x, y), z)) =
        (marginalSnd D).p z * Finset.univ.sup' Finset.univ_nonempty (fun x : α => Xz.p x) := by
      simp_rw [hdrop]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro x _
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun x' : α => Xz.p x') (Finset.mem_univ x)) hz.le
      · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : α => Xz.p x)
        rw [hx₀]
        exact Finset.le_sup' (fun x : α => (marginalSnd D).p z * Xz.p x) (Finset.mem_univ x₀)
    rw [hLHS, hRHS]
  · have hm0 : (marginalSnd D).p z = 0 := le_antisymm (not_lt.mp hz) ((marginalSnd D).nonneg z)
    have h0 : ∀ x : α, ∀ y : β, D.p ((x, y), z) = 0 := fun x y => by
      have hle : D.p ((x, y), z) ≤ (marginalSnd D).p z := by
        rw [marginalSnd_apply]
        exact Finset.single_le_sum (fun xy _ => D.nonneg (xy, z)) (Finset.mem_univ (x, y))
      linarith [D.nonneg ((x, y), z)]
    have hL : ∑ y : β, Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p ((x, y), z)) = 0 := by
      refine Finset.sum_eq_zero fun y _ => le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro x _; rw [h0 x y]
      · obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
        exact le_trans (le_of_eq (h0 x₀ y).symm)
          (Finset.le_sup' (fun x : α => D.p ((x, y), z)) (Finset.mem_univ x₀))
    have hR : Finset.univ.sup' Finset.univ_nonempty (fun x : α => ∑ y : β, D.p ((x, y), z)) = 0 := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro x _; simp [h0 x]
      · obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
        have hsum0 : (∑ y : β, D.p ((x₀, y), z)) = 0 := Finset.sum_eq_zero fun y _ => h0 x₀ y
        exact le_trans (le_of_eq hsum0.symm)
          (Finset.le_sup' (fun x : α => ∑ y : β, D.p ((x, y), z)) (Finset.mem_univ x₀))
    rw [hL, hR]

/-- **DORS Markov Conversion to Worst-Case Min-Entropy (`CL23 Lemma 25`):**
For any `D : NZDist (α × β)` (`[Nonempty α]`) and `0 < ε`, with probability at least `1 - ε` over
`z ~ marginalSnd D`, the conditional distribution `condSndFiber D z` satisfies
`HasMaxProb (condSndFiber D z) (avgCondMaxProb D / ε)`. -/
theorem cl23_lemma25_dors_worst_case {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [DecidableEq β] (D : NZDist (α × β)) {ε : ℚ} (hε : 0 < ε) :
    let thresh := avgCondMaxProb D / ε
    let bad : β → Bool := fun z =>
      decide (thresh * (marginalSnd D).p z <
        Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p (x, z)))
    probEvent (marginalSnd D) bad ≤ ε ∧
    ∀ (z : β), bad z = false → ∀ (hz : 0 < (marginalSnd D).p z),
      HasMaxProb (condSndFiber D z hz) thresh := by
  intro thresh bad
  let f : β → ℚ := fun z =>
    if h : 0 < (marginalSnd D).p z then
      Finset.univ.sup' Finset.univ_nonempty (fun x : α => (condSndFiber D z h).p x)
    else 0
  have hf_nn : ∀ z : β, 0 ≤ f z := fun z => by
    dsimp only [f]
    by_cases hz : 0 < (marginalSnd D).p z
    · simp only [hz, ↓reduceDIte]
      obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
      exact le_trans ((condSndFiber D z hz).nonneg x₀)
        (Finset.le_sup' (fun x : α => (condSndFiber D z hz).p x) (Finset.mem_univ x₀))
    · simp [hz]
  have hexp : expect (marginalSnd D) f = avgCondMaxProb D := by
    rw [avgCondMaxProb_eq_sum_condSndFiber]
    unfold expect
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [f]
    split_ifs <;> simp
  have hthresh_pos : 0 < thresh := div_pos (avgCondMaxProb_pos D) hε
  have hmarkov := markov_probEvent (marginalSnd D) f hf_nn (c := thresh)
  rw [hexp] at hmarkov
  have hbad_le : probEvent (marginalSnd D) bad ≤
      probEvent (marginalSnd D) (fun z => decide (thresh ≤ f z)) := by
    refine probEvent_mono (marginalSnd D) fun z hzbad => ?_
    have hlt : thresh * (marginalSnd D).p z <
        Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p (x, z)) := by
      simpa [bad] using of_decide_eq_true hzbad
    have hzpos : 0 < (marginalSnd D).p z := by
      by_contra hnot
      have hm0 : (marginalSnd D).p z = 0 :=
        le_antisymm (not_lt.mp hnot) ((marginalSnd D).nonneg z)
      have hsup0 : Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p (x, z)) = 0 := by
        refine le_antisymm ?_ ?_
        · rw [Finset.sup'_le_iff]; intro x _
          have hle : D.p (x, z) ≤ (marginalSnd D).p z := by
            rw [marginalSnd_apply]
            exact Finset.single_le_sum (fun x' _ => D.nonneg (x', z)) (Finset.mem_univ x)
          linarith [D.nonneg (x, z)]
        · obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
          exact le_trans (D.nonneg (x₀, z))
            (Finset.le_sup' (fun x : α => D.p (x, z)) (Finset.mem_univ x₀))
      rw [hm0, hsup0, mul_zero] at hlt
      exact lt_irrefl _ hlt
    have hf_eq : f z * (marginalSnd D).p z =
        Finset.univ.sup' Finset.univ_nonempty (fun x : α => D.p (x, z)) := by
      dsimp only [f]; simp only [hzpos, ↓reduceDIte]
      have hne : (marginalSnd D).p z ≠ 0 := ne_of_gt hzpos
      refine le_antisymm ?_ ?_
      · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun x : α => (condSndFiber D z hzpos).p x)
        rw [hx₀]
        have hle := Finset.le_sup' (fun x : α => D.p (x, z)) (Finset.mem_univ x₀)
        dsimp only [condSndFiber]
        rwa [div_mul_cancel₀ _ hne]
      · rw [Finset.sup'_le_iff]; intro x _
        have hle := Finset.le_sup' (fun y : α => (condSndFiber D z hzpos).p y) (Finset.mem_univ x)
        have hmul := mul_le_mul_of_nonneg_right hle hzpos.le
        dsimp only [condSndFiber] at hmul
        rwa [div_mul_cancel₀ _ hne] at hmul
    rw [← hf_eq] at hlt
    have hf_gt : thresh < f z := lt_of_mul_lt_mul_right hlt hzpos.le
    exact decide_eq_true (le_of_lt hf_gt)
  refine ⟨?_, ?_⟩
  · have hprob_le : probEvent (marginalSnd D) (fun z => decide (thresh ≤ f z)) ≤ ε := by
      have hm' : probEvent (marginalSnd D) (fun z => decide (thresh ≤ f z)) * thresh ≤
          avgCondMaxProb D := by
        rw [mul_comm]; exact hmarkov
      have hdiv : probEvent (marginalSnd D) (fun z => decide (thresh ≤ f z)) ≤
          avgCondMaxProb D / thresh := (le_div_iff₀ hthresh_pos).mpr hm'
      have heq : avgCondMaxProb D / thresh = ε := by
        dsimp only [thresh]
        field_simp [ne_of_gt (avgCondMaxProb_pos D), ne_of_gt hε]
      exact hdiv.trans_eq heq
    exact le_trans hbad_le hprob_le
  · intro z hzbad hzpos x
    have hnot : ¬ thresh * (marginalSnd D).p z <
        Finset.univ.sup' Finset.univ_nonempty (fun y : α => D.p (y, z)) := by
      intro hlt
      have ht : bad z = true := by simpa [bad] using decide_eq_true hlt
      rw [ht] at hzbad; cases hzbad
    have hle : D.p (x, z) ≤ thresh * (marginalSnd D).p z :=
      le_trans (Finset.le_sup' (fun y : α => D.p (y, z)) (Finset.mem_univ x)) (not_lt.mp hnot)
    dsimp only [condSndFiber]
    exact (div_le_iff₀ hzpos).mpr hle

end AvgCondMinEntropy

/-! ## Section 2: Seeded Extractors, Seed Entropy Loss (`Lemma 27`), & Non-Uniform LHL (`Lemma 28`) -/

section SeededExtractorsAndLHL

/-- General seeded extractor on a support subset `X_set ⊆ α` (`CL23 Definition 26`):
for every `X : NZDist α` supported inside `X_set` with `HasMaxProb X p₀`, the joint output
`(Ext(X, Y), g(Y))` is `ε`-close in total variation to `(U_γ, g(Y))`. -/
def IsSeededExtractorOn {α σ γ τ : Type} [Fintype α] [Fintype σ] [Fintype γ] [Fintype τ]
    [Nonempty γ] [DecidableEq γ] [DecidableEq τ]
    (Ext : α → σ → γ) (X_set : Finset α) (Y : NZDist σ) (g : σ → τ) (p₀ ε : ℚ) : Prop :=
  ∀ X : NZDist α, (∀ x : α, x ∉ X_set → X.p x = 0) → HasMaxProb X p₀ →
    tvDist (mapDist (fun xy => (Ext xy.1 xy.2, g xy.2)) (prodDist X Y))
      (prodDist (unifDist γ) (mapDist g Y)) ≤ ε

/-- Strong seeded extractor on `X_set ⊆ α` (`g = id`). -/
def IsStrongSeededExtractorOn {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (Ext : α → σ → γ) (X_set : Finset α) (Y : NZDist σ) (p₀ ε : ℚ) : Prop :=
  IsSeededExtractorOn Ext X_set Y id p₀ ε

/-- Exact fiber sum formula for strong seeded extraction distance:
`tvDist (Ext(X, Y), Y) (U_γ, Y) = ∑ y, Y.p y * tvDist (Ext(X, y)) U_γ`. -/
theorem tvDist_strongExt_eq_sum {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (Ext : α → σ → γ) (X : NZDist α) (Y : NZDist σ) :
    tvDist (mapDist (fun xy => (Ext xy.1 xy.2, xy.2)) (prodDist X Y))
      (prodDist (unifDist γ) Y) =
      ∑ y : σ, Y.p y * tvDist (mapDist (fun x => Ext x y) X) (unifDist γ) := by
  unfold tvDist l1Dist
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ∀ z : γ,
      (mapDist (fun xy => (Ext xy.1 xy.2, xy.2)) (prodDist X Y)).p (z, y) =
        Y.p y * (mapDist (fun x => Ext x y) X).p z := by
    intro z
    dsimp only [mapDist, prodDist]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    have hinner : ∀ x : α, (∑ y' : σ, if (Ext x y', y') = (z, y) then X.p x * Y.p y' else 0) =
        Y.p y * (if Ext x y = z then X.p x else 0) := by
      intro x
      have hrw : ∀ y' : σ,
          (if (Ext x y', y') = (z, y) then X.p x * Y.p y' else 0) =
            (if y' = y then (if Ext x y = z then X.p x * Y.p y else 0) else 0) := by
        intro y'
        by_cases hy : y' = y
        · subst hy; by_cases hx : Ext x y' = z <;> simp [hx]
        · simp [hy]
      rw [Finset.sum_congr rfl fun y' _ => hrw y', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      split_ifs <;> ring
    simp_rw [hinner]
  calc (1 / 2 : ℚ) * ∑ z : γ,
        |(mapDist (fun xy => (Ext xy.1 xy.2, xy.2)) (prodDist X Y)).p (z, y) -
          (prodDist (unifDist γ) Y).p (z, y)|
      = (1 / 2 : ℚ) * ∑ z : γ,
          |Y.p y * ((mapDist (fun x => Ext x y) X).p z - (unifDist γ).p z)| := by
        congr 1; refine Finset.sum_congr rfl fun z _ => ?_
        rw [h1 z, prodDist_apply]; congr 1; ring
    _ = Y.p y * ((1 / 2 : ℚ) * ∑ z : γ,
          |(mapDist (fun x => Ext x y) X).p z - (unifDist γ).p z|) := by
        have habs : ∀ z : γ,
            |Y.p y * ((mapDist (fun x => Ext x y) X).p z - (unifDist γ).p z)| =
              Y.p y * |(mapDist (fun x => Ext x y) X).p z - (unifDist γ).p z| := fun z => by
          rw [abs_mul, abs_of_nonneg (Y.nonneg y)]
        simp_rw [habs, ← Finset.mul_sum]; ring

/-- **Seed Min-Entropy Loss (`CL23 Lemma 27`):**
If `Ext` is a strong `(p₀, ε)`-extractor on `X_set` with seed `Y` and `Y'` satisfies
`∀ y, Y'.p y ≤ factor * Y.p y` (e.g., `Supp(Y') ⊆ Supp(Y)` and `H_∞(Y') ≥ H_∞(Y) - Δ` with
`factor = 2^Δ`), then `Ext` is a strong `(p₀, factor * ε)`-extractor on `X_set` with seed `Y'`. -/
theorem cl23_lemma27_seed_entropy_loss {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (Ext : α → σ → γ) (X_set : Finset α) (Y Y' : NZDist σ) {p₀ ε factor : ℚ}
    (hExt : IsStrongSeededExtractorOn Ext X_set Y p₀ ε)
    (hFactor : 0 ≤ factor) (hLe : ∀ y : σ, Y'.p y ≤ factor * Y.p y) :
    IsStrongSeededExtractorOn Ext X_set Y' p₀ (factor * ε) := by
  intro X hSupp hMin
  have horig := hExt X hSupp hMin
  rw [mapDist_id] at horig ⊢
  change tvDist (mapDist (fun xy => (Ext xy.1 xy.2, xy.2)) (prodDist X Y))
      (prodDist (unifDist γ) Y) ≤ ε at horig
  change tvDist (mapDist (fun xy => (Ext xy.1 xy.2, xy.2)) (prodDist X Y'))
      (prodDist (unifDist γ) Y') ≤ factor * ε
  rw [tvDist_strongExt_eq_sum] at horig ⊢
  calc ∑ y : σ, Y'.p y * tvDist (mapDist (fun x => Ext x y) X) (unifDist γ)
      ≤ ∑ y : σ, (factor * Y.p y) * tvDist (mapDist (fun x => Ext x y) X) (unifDist γ) := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_right (hLe y) (tvDist_nonneg _ _)
    _ = factor * ∑ y : σ, Y.p y * tvDist (mapDist (fun x => Ext x y) X) (unifDist γ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ ≤ factor * ε := mul_le_mul_of_nonneg_left horig hFactor

/-- Uniform-subset specialization of `CL23 Lemma 27`: if `Y` is uniform over a nonempty subset
`S : Finset σ` and `Y'` is supported in `S` with `HasMaxProb Y' (factor / S.card)`, then
`Y'.p y ≤ factor * Y.p y` holds pointwise. -/
theorem cl23_lemma27_uniform_seed_loss {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (Ext : α → σ → γ) (X_set : Finset α) (S : Finset σ)
    (Y Y' : NZDist σ) {p₀ ε factor : ℚ}
    (hY : ∀ y : σ, Y.p y = if y ∈ S then (1 : ℚ) / (S.card : ℚ) else 0)
    (hY'Supp : ∀ y : σ, y ∉ S → Y'.p y = 0)
    (hY'Max : HasMaxProb Y' (factor / (S.card : ℚ)))
    (hExt : IsStrongSeededExtractorOn Ext X_set Y p₀ ε) (hFactor : 0 ≤ factor) :
    IsStrongSeededExtractorOn Ext X_set Y' p₀ (factor * ε) := by
  refine cl23_lemma27_seed_entropy_loss Ext X_set Y Y' hExt hFactor fun y => ?_
  by_cases hy : y ∈ S
  · rw [hY y]; simp only [hy, ↓reduceIte]
    calc Y'.p y ≤ factor / (S.card : ℚ) := hY'Max y
      _ = factor * ((1 : ℚ) / (S.card : ℚ)) := by ring
  · rw [hY'Supp y hy, hY y]; simp only [hy, ↓reduceIte, mul_zero, le_rfl]

/-- Weighted Cauchy–Schwarz inequality `(∑ y, w y * a y)^2 ≤ ∑ y, w y * (a y)^2` for any
distribution weights `w : NZDist σ`. -/
theorem expect_sq_le_expect_sq {σ : Type} [Fintype σ] (w : NZDist σ) (a : σ → ℚ) :
    (∑ y : σ, w.p y * a y) ^ 2 ≤ ∑ y : σ, w.p y * (a y) ^ 2 := by
  have hnn : 0 ≤ ∑ y₁ : σ, ∑ y₂ : σ, w.p y₁ * w.p y₂ * (a y₁ - a y₂) ^ 2 :=
    Finset.sum_nonneg fun y₁ _ => Finset.sum_nonneg fun y₂ _ =>
      mul_nonneg (mul_nonneg (w.nonneg y₁) (w.nonneg y₂)) (sq_nonneg _)
  have hid : (∑ y₁ : σ, ∑ y₂ : σ, w.p y₁ * w.p y₂ * (a y₁ - a y₂) ^ 2) =
      2 * (∑ y : σ, w.p y * (a y) ^ 2) - 2 * (∑ y : σ, w.p y * a y) ^ 2 := by
    have hexp : ∀ y₁ y₂ : σ, w.p y₁ * w.p y₂ * (a y₁ - a y₂) ^ 2 =
        (w.p y₁ * (a y₁) ^ 2) * w.p y₂ - 2 * (w.p y₁ * a y₁) * (w.p y₂ * a y₂) +
          w.p y₁ * (w.p y₂ * (a y₂) ^ 2) := fun y₁ y₂ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA : (∑ y₁ : σ, ∑ y₂ : σ, w.p y₁ * (a y₁) ^ 2 * w.p y₂) =
        ∑ y₁ : σ, w.p y₁ * (a y₁) ^ 2 := by
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [← Finset.mul_sum, w.sum_one, mul_one]
    have hB : (∑ y₁ : σ, ∑ y₂ : σ, 2 * (w.p y₁ * a y₁) * (w.p y₂ * a y₂)) =
        2 * (∑ y : σ, w.p y * a y) ^ 2 := by
      have h1 : ∀ y₁ : σ, (∑ y₂ : σ, 2 * (w.p y₁ * a y₁) * (w.p y₂ * a y₂)) =
          (w.p y₁ * a y₁) * (2 * ∑ y₂ : σ, w.p y₂ * a y₂) := fun y₁ => by
        have hr : ∀ y₂ : σ, 2 * (w.p y₁ * a y₁) * (w.p y₂ * a y₂) =
            (w.p y₁ * a y₁) * (2 * (w.p y₂ * a y₂)) := fun y₂ => by ring
        simp_rw [hr, ← Finset.mul_sum]
      simp_rw [h1, ← Finset.sum_mul]; ring
    have hC : (∑ y₁ : σ, ∑ y₂ : σ, w.p y₁ * (w.p y₂ * (a y₂) ^ 2)) =
        ∑ y₂ : σ, w.p y₂ * (a y₂) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, w.sum_one, one_mul]
    rw [hA, hB, hC]; ring
  linarith

/-- **Non-Uniform-Seed Almost-Universal Leftover Hash Lemma (`CL23 Lemma 28`):**
Let `h : α → σ → γ` and `Y : NZDist σ` satisfy collision bound
`∑ y, (if h x₁ y = h x₂ y then Y.p y else 0) ≤ (1 + δ) / |γ|` for all distinct `x₁ ≠ x₂`.
Then for any `D : NZDist α` with `HasMaxProb D pMax`:
`4 * (tvDist (mapDist (fun xy => (h xy.1 xy.2, xy.2)) (prodDist D Y)) (prodDist (unifDist γ) Y)) ^ 2 ≤
  |γ| * pMax + δ`. -/
theorem cl23_lemma28_almost_universal_lhl_sq {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (h : α → σ → γ) (Y : NZDist σ) {δ : ℚ} (hδ_nn : 0 ≤ (1 + δ) / (Fintype.card γ : ℚ))
    (hU : ∀ x₁ x₂ : α, x₁ ≠ x₂ →
      (∑ y : σ, if h x₁ y = h x₂ y then Y.p y else 0) ≤ (1 + δ) / (Fintype.card γ : ℚ))
    (D : NZDist α) {pMax : ℚ} (hmax : HasMaxProb D pMax) :
    4 * (tvDist (mapDist (fun xy => (h xy.1 xy.2, xy.2)) (prodDist D Y))
      (prodDist (unifDist γ) Y)) ^ 2 ≤ (Fintype.card γ : ℚ) * pMax + δ := by
  classical
  let tv := tvDist (mapDist (fun xy => (h xy.1 xy.2, xy.2)) (prodDist D Y))
    (prodDist (unifDist γ) Y)
  have htv_eq : tv = ∑ y : σ, Y.p y * tvDist (mapDist (fun x => h x y) D) (unifDist γ) :=
    tvDist_strongExt_eq_sum h D Y
  have hcs := expect_sq_le_expect_sq Y (fun y => tvDist (mapDist (fun x => h x y) D) (unifDist γ))
  rw [← htv_eq] at hcs
  have hl2 : 4 * ∑ y : σ, Y.p y * (tvDist (mapDist (fun x => h x y) D) (unifDist γ)) ^ 2 ≤
      (Fintype.card γ : ℚ) * (∑ y : σ, Y.p y * colProb (mapDist (fun x => h x y) D)) - 1 := by
    calc 4 * ∑ y : σ, Y.p y * (tvDist (mapDist (fun x => h x y) D) (unifDist γ)) ^ 2
        = ∑ y : σ, Y.p y * (4 * (tvDist (mapDist (fun x => h x y) D) (unifDist γ)) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ y : σ, Y.p y * ((Fintype.card γ : ℚ) * colProb (mapDist (fun x => h x y) D) - 1) := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact mul_le_mul_of_nonneg_left (four_mul_tvDist_unif_sq_le _) (Y.nonneg y)
      _ = (Fintype.card γ : ℚ) * (∑ y : σ, Y.p y * colProb (mapDist (fun x => h x y) D)) - 1 := by
          have hexp : ∀ y : σ,
              Y.p y * ((Fintype.card γ : ℚ) * colProb (mapDist (fun x => h x y) D) - 1) =
                (Fintype.card γ : ℚ) * (Y.p y * colProb (mapDist (fun x => h x y) D)) - Y.p y :=
            fun y => by ring
          simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, Y.sum_one]
  have hcol_exp :
      (∑ y : σ, Y.p y * colProb (mapDist (fun x => h x y) D)) =
        ∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ *
          (∑ y : σ, if h x₁ y = h x₂ y then Y.p y else 0) := by
    have hstep : ∀ y : σ, colProb (mapDist (fun x => h x y) D) =
        ∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ * (if h x₁ y = h x₂ y then (1 : ℚ) else 0) := by
      intro y
      unfold colProb mapDist
      have hsq : ∀ z : γ, (∑ x : α, if h x y = z then D.p x else 0) ^ 2 =
          ∑ x₁ : α, ∑ x₂ : α,
            if h x₁ y = z ∧ h x₂ y = z then D.p x₁ * D.p x₂ else 0 := by
        intro z
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        by_cases h1 : h x₁ y = z <;> by_cases h2 : h x₂ y = z <;> simp [h1, h2]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      by_cases heq : h x₁ y = h x₂ y
      · simp only [heq, ↓reduceIte, mul_one]
        have hsumz : ∑ z : γ, (if h x₂ y = z ∧ h x₂ y = z then D.p x₁ * D.p x₂ else 0) =
            ∑ z : γ, if h x₂ y = z then D.p x₁ * D.p x₂ else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          simp [and_self]
        rw [hsumz, Finset.sum_ite_eq]; simp
      · simp only [heq, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : h x₁ y = z <;> by_cases h2 : h x₂ y = z
        · exact False.elim (heq (h1.trans h2.symm))
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    have hrew : ∀ y : σ, Y.p y * (D.p x₁ * D.p x₂ * if h x₁ y = h x₂ y then 1 else 0) =
        D.p x₁ * D.p x₂ * if h x₁ y = h x₂ y then Y.p y else 0 := fun y => by
      split_ifs <;> ring
    simp_rw [hrew]
  have hcol_le : (∑ y : σ, Y.p y * colProb (mapDist (fun x => h x y) D)) ≤
      colProb D + (1 + δ) / (Fintype.card γ : ℚ) := by
    rw [hcol_exp]
    have hpt : ∀ x₁ x₂ : α, D.p x₁ * D.p x₂ * (∑ y : σ, if h x₁ y = h x₂ y then Y.p y else 0) ≤
        (if x₁ = x₂ then (D.p x₁) ^ 2 else 0) +
          D.p x₁ * D.p x₂ * ((1 + δ) / (Fintype.card γ : ℚ)) := by
      intro x₁ x₂
      by_cases heq : x₁ = x₂
      · subst heq
        simp only [↓reduceIte, Y.sum_one, mul_one]
        have hnn : 0 ≤ D.p x₁ * D.p x₁ * ((1 + δ) / (Fintype.card γ : ℚ)) :=
          mul_nonneg (mul_nonneg (D.nonneg x₁) (D.nonneg x₁)) hδ_nn
        linarith [show D.p x₁ * D.p x₁ = (D.p x₁) ^ 2 by ring]
      · simp only [heq, ↓reduceIte, zero_add]
        exact mul_le_mul_of_nonneg_left (hU x₁ x₂ heq) (mul_nonneg (D.nonneg x₁) (D.nonneg x₂))
    calc ∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ * (∑ y : σ, if h x₁ y = h x₂ y then Y.p y else 0)
        ≤ ∑ x₁ : α, ∑ x₂ : α, ((if x₁ = x₂ then (D.p x₁) ^ 2 else 0) +
            D.p x₁ * D.p x₂ * ((1 + δ) / (Fintype.card γ : ℚ))) :=
          Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => hpt x₁ x₂
      _ = (∑ x₁ : α, ∑ x₂ : α, if x₁ = x₂ then (D.p x₁) ^ 2 else 0) +
            (∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ * ((1 + δ) / (Fintype.card γ : ℚ))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = colProb D + (1 + δ) / (Fintype.card γ : ℚ) := by
          have hA : (∑ x₁ : α, ∑ x₂ : α, if x₁ = x₂ then (D.p x₁) ^ 2 else 0) = colProb D := by
            unfold colProb
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_ite_eq]; simp
          have hB : (∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ * ((1 + δ) / (Fintype.card γ : ℚ))) =
              (1 + δ) / (Fintype.card γ : ℚ) := by
            have h1 : ∀ x₁ : α, (∑ x₂ : α, D.p x₁ * D.p x₂ * ((1 + δ) / (Fintype.card γ : ℚ))) =
                D.p x₁ * ((1 + δ) / (Fintype.card γ : ℚ)) := fun x₁ => by
              have hr : ∀ x₂ : α, D.p x₁ * D.p x₂ * ((1 + δ) / (Fintype.card γ : ℚ)) =
                  (D.p x₁ * ((1 + δ) / (Fintype.card γ : ℚ))) * D.p x₂ := fun x₂ => by ring
              simp_rw [hr, ← Finset.mul_sum, D.sum_one, mul_one]
            simp_rw [h1, ← Finset.sum_mul, D.sum_one, one_mul]
          rw [hA, hB]
  have hGpos : (0 : ℚ) < (Fintype.card γ : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hGne : (Fintype.card γ : ℚ) ≠ 0 := ne_of_gt hGpos
  have hcolD : colProb D ≤ pMax := colProb_le_maxProb D hmax
  have hmul_G : (Fintype.card γ : ℚ) * (∑ y : σ, Y.p y * colProb (mapDist (fun x => h x y) D)) - 1 ≤
      (Fintype.card γ : ℚ) * pMax + δ := by
    calc (Fintype.card γ : ℚ) * (∑ y : σ, Y.p y * colProb (mapDist (fun x => h x y) D)) - 1
        ≤ (Fintype.card γ : ℚ) * (pMax + (1 + δ) / (Fintype.card γ : ℚ)) - 1 := by
          linarith [mul_le_mul_of_nonneg_left (hcol_le.trans (add_le_add_left hcolD _)) hGpos.le]
      _ = (Fintype.card γ : ℚ) * pMax + δ := by field_simp [hGne]; ring
  exact le_trans (mul_le_mul_of_nonneg_left hcs (by norm_num)) (hl2.trans hmul_G)

/-- Real square-root specialization of `CL23 Lemma 28`: if `pMax ≤ δ / |γ|` (`0 ≤ δ`), then
`tvDist ≤ √(δ / 2)` (matching `CL23 Lemma 31` when `|γ| = 2`). -/
theorem cl23_lemma28_almost_universal_lhl_sqrt {α σ γ : Type} [Fintype α] [Fintype σ]
    [Fintype γ] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (h : α → σ → γ) (Y : NZDist σ) {δ : ℚ} (hδ0 : 0 ≤ δ)
    (hU : ∀ x₁ x₂ : α, x₁ ≠ x₂ →
      (∑ y : σ, if h x₁ y = h x₂ y then Y.p y else 0) ≤ (1 + δ) / (Fintype.card γ : ℚ))
    (D : NZDist α) (hmax : HasMaxProb D (δ / (Fintype.card γ : ℚ))) :
    (tvDist (mapDist (fun xy => (h xy.1 xy.2, xy.2)) (prodDist D Y))
      (prodDist (unifDist γ) Y) : ℝ) ≤ Real.sqrt ((δ : ℝ) / 2) := by
  have hGne : (Fintype.card γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq := cl23_lemma28_almost_universal_lhl_sq h Y
    (div_nonneg (by linarith) (Nat.cast_nonneg _)) hU D hmax
  have hGmul : (Fintype.card γ : ℚ) * (δ / (Fintype.card γ : ℚ)) = δ := by field_simp [hGne]
  rw [hGmul] at hsq
  have hsq2 : (tvDist (mapDist (fun xy => (h xy.1 xy.2, xy.2)) (prodDist D Y))
      (prodDist (unifDist γ) Y) : ℝ) ^ 2 ≤ (δ : ℝ) / 2 := by
    have hq : tvDist (mapDist (fun xy => (h xy.1 xy.2, xy.2)) (prodDist D Y))
        (prodDist (unifDist γ) Y) ^ 2 ≤ δ / 2 := by linarith
    exact_mod_cast hq
  exact Real.le_sqrt_of_sq_le hsq2

/-- Direct link to `NisanZuckermanExtractorCore.twoUniversal_lhl_minEntropy` for exact
`2`-universal hashing with uniform seed (`δ = 0`). -/
theorem cl23_twoUniversal_lhl_minEntropy_bridge {σ α γ : Type} [Fintype σ] [Fintype α]
    [Fintype γ] [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) (hU : NisanZuckermanExtractorCore.IsAlmostTwoUniversal H 0)
    (D : NZDist α) {m k t : Nat} (hmin : HasMinEntropy D k) (hG : Fintype.card γ ≤ 2 ^ m)
    (hmk : m + 2 * t ≤ k) :
    tvDist (NisanZuckermanExtractorCore.lhlJointDist H D) (unifDist (σ × γ)) ≤
      (1 : ℚ) / (2 : ℚ) ^ (t + 1) :=
  twoUniversal_lhl_minEntropy H hU D hmin hG hmk

end SeededExtractorsAndLHL

/-! ## Section 3: Discrete Rational Ordered Sums (`App C Lemma 53`) & Sign-Fixed `Lemma 29` -/

section DiscreteOrderedSumsAndLemma29

-- Build a sorting bijection `perm : Fin N ≃ Fin N` making `δ (perm i)` antitone.
private noncomputable def sortFinAntitone {N : Nat} (δ : Fin N → ℚ) :
    { perm : Fin N ≃ Fin N // ∀ i j : Fin N, i ≤ j → δ (perm j) ≤ δ (perm i) } := by
  let le : Fin N → Fin N → Bool := fun a b => decide (δ b ≤ δ a)
  have hle_trans : ∀ a b c : Fin N, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    exact decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
  have hle_total : ∀ a b : Fin N, (le a b || le b a) = true := by
    intro a b
    rcases le_total (δ b) (δ a) with h | h
    · simp [le, decide_eq_true h]
    · simp [le, decide_eq_true h]
  let l : List (Fin N) := (List.finRange N).mergeSort le
  have hl_perm : l.Perm (List.finRange N) := List.mergeSort_perm (List.finRange N) le
  have hl_len : l.length = N := by
    rw [hl_perm.length_eq, List.length_finRange]
  have hl_nd : l.Nodup := hl_perm.nodup_iff.mpr (List.nodup_finRange N)
  have hl_sorted : l.Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort hle_trans hle_total (List.finRange N)
  let f : Fin N → Fin N := fun i => l.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hl_len.symm⟩
  have hf_inj : Function.Injective f := fun i j hij => by
    have hget := List.nodup_iff_injective_get.mp hl_nd hij
    exact Fin.ext (by simpa using congrArg Fin.val hget)
  let perm : Fin N ≃ Fin N :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨perm, fun i j hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hle_ij : le (perm i) (perm j) = true :=
      List.pairwise_iff_get.mp hl_sorted
        ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hl_len.symm⟩
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hl_len.symm⟩
        (by simpa using hlt)
    exact of_decide_eq_true hle_ij

/-- **Discrete Rational Ordered-Sum Lemma (`CL23 Appendix C Lemma 53` core):**
Let `δ : Fin N → ℚ` satisfy `-ε ≤ ∑ i, D'.p i * δ i ≤ ε` for every distribution `D'` with
`HasMaxProb D' p₀` (where `0 < p₀`, `0 ≤ ε`, and `2 / p₀ ≤ N`). Then for any `D : NZDist (Fin N)`
with `HasMaxProb D p` and `p₀ ≤ p`,
`∑ i, D.p i * δ i ≤ (2 * (p / p₀) - 1) * ε`. -/
theorem ordered_sum_antitone_bound {N : Nat} (δ : Fin N → ℚ) {p₀ p ε : ℚ}
    (hp0 : 0 < p₀) (hp : p₀ ≤ p) (hε : 0 ≤ ε) (hN : 2 ≤ p₀ * (N : ℚ))
    (hExt : ∀ D' : NZDist (Fin N), HasMaxProb D' p₀ →
      -ε ≤ (∑ i : Fin N, D'.p i * δ i) ∧ (∑ i : Fin N, D'.p i * δ i) ≤ ε)
    (D : NZDist (Fin N)) (hD : HasMaxProb D p) :
    (∑ i : Fin N, D.p i * δ i) ≤ (2 * (p / p₀) - 1) * ε := by
  obtain ⟨perm, hanti⟩ := sortFinAntitone δ
  let δs : Fin N → ℚ := fun i => δ (perm i)
  let Ds : NZDist (Fin N) :=
    { p := fun i => D.p (perm i)
      nonneg := fun i => D.nonneg (perm i)
      sum_one := by rw [Equiv.sum_comp perm]; exact D.sum_one }
  have hDs : HasMaxProb Ds p := fun i => hD (perm i)
  have hsum_eq : (∑ i : Fin N, D.p i * δ i) = ∑ i : Fin N, Ds.p i * δs i :=
    (Equiv.sum_comp perm (fun x => D.p x * δ x)).symm
  rw [hsum_eq]
  have hExt_s : ∀ E' : NZDist (Fin N), HasMaxProb E' p₀ →
      -ε ≤ (∑ i : Fin N, E'.p i * δs i) ∧ (∑ i : Fin N, E'.p i * δs i) ≤ ε := by
    intro E' hE'
    let E : NZDist (Fin N) :=
      { p := fun x => E'.p (perm.symm x)
        nonneg := fun x => E'.nonneg (perm.symm x)
        sum_one := by rw [Equiv.sum_comp perm.symm]; exact E'.sum_one }
    have hE : HasMaxProb E p₀ := fun x => hE' (perm.symm x)
    have hsumE : (∑ x : Fin N, E.p x * δ x) = ∑ i : Fin N, E'.p i * δs i := by
      have h1 := Equiv.sum_comp perm (fun x => E.p x * δ x)
      simpa [E, δs] using h1.symm
    rw [← hsumE]
    exact hExt E hE
  by_cases hp0_ge1 : 1 ≤ p₀
  · have hD_p0 : HasMaxProb Ds p₀ := fun i => le_trans (Ds.le_one i) hp0_ge1
    have h1 := (hExt_s Ds hD_p0).2
    have hratio : 1 ≤ 2 * (p / p₀) - 1 := by
      have hle1 : 1 ≤ p / p₀ := (one_le_div hp0).mpr hp
      linarith
    exact le_trans h1 (le_mul_of_one_le_left hε hratio)
  · have hp0_lt1 : p₀ < 1 := lt_of_not_ge hp0_ge1
    let m : Nat := Nat.floor (1 / p₀)
    have hm_le : (m : ℚ) ≤ 1 / p₀ := Nat.floor_le (by positivity)
    have hm_lt_succ : 1 / p₀ < (m : ℚ) + 1 := Nat.lt_floor_add_one (1 / p₀)
    have hm_pos : 1 ≤ m := by
      have h1_le : (1 : ℚ) ≤ 1 / p₀ := (one_le_div hp0).mpr hp0_lt1.le
      exact Nat.floor_pos.mpr h1_le
    have h2m_le_N : (2 * (m : ℚ)) ≤ (N : ℚ) := by
      have h1 : (2 : ℚ) / p₀ ≤ (N : ℚ) := (div_le_iff₀' hp0).mpr hN
      have hm_two : (2 : ℚ) * (m : ℚ) ≤ 2 / p₀ := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hm_le (by norm_num)
      linarith
    have hm_lt_N : m < N := by
      have hm_q : (m : ℚ) < (N : ℚ) := by
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_pos
        linarith
      exact_mod_cast hm_q
    let r : ℚ := 1 - (m : ℚ) * p₀
    have hr_nn : 0 ≤ r := by
      dsimp only [r]
      have hmul := mul_le_mul_of_nonneg_right hm_le hp0.le
      rw [one_div_mul_cancel (ne_of_gt hp0)] at hmul
      linarith
    have hr_le : r ≤ p₀ := by
      dsimp only [r]
      have hmul := mul_lt_mul_of_pos_right hm_lt_succ hp0
      rw [one_div_mul_cancel (ne_of_gt hp0)] at hmul
      linarith
    have hidx_le_back : ∀ i : Fin N, N - 1 - i.val < m → m ≤ i.val := by
      intro i hi
      by_cases hr0 : r = 0
      · have h2m : 2 * m ≤ N := by exact_mod_cast h2m_le_N
        omega
      · have hm_strict : (m : ℚ) < 1 / p₀ := by
          by_contra hge
          have heq : (m : ℚ) = 1 / p₀ := le_antisymm hm_le (not_lt.mp hge)
          apply hr0; dsimp only [r]; rw [heq, one_div_mul_cancel (ne_of_gt hp0), sub_self]
        have h2m_lt_N : (2 * (m : ℚ)) < (N : ℚ) := by
          have h1 : (2 : ℚ) / p₀ ≤ (N : ℚ) := (div_le_iff₀' hp0).mpr hN
          have hm_two : (2 : ℚ) * (m : ℚ) < 2 / p₀ := by
            rw [div_eq_mul_one_div]
            exact mul_lt_mul_of_pos_left hm_strict (by norm_num)
          linarith
        have h2m_lt_N' : 2 * m < N := by exact_mod_cast h2m_lt_N
        omega
    let mFin : Fin N := ⟨m, hm_lt_N⟩
    let Dfront : NZDist (Fin N) :=
      { p := fun i => if i.val < m then p₀ else if i.val = m then r else 0
        nonneg := fun i => by split_ifs <;> linarith [hp0.le, hr_nn]
        sum_one := by
          have hsplit : ∀ i : Fin N,
              (if i.val < m then p₀ else if i.val = m then r else 0) =
                (if i.val < m then p₀ else 0) + (if i.val = m then r else 0) := by
            intro i
            by_cases hlt : i.val < m
            · simp [hlt, show i.val ≠ m by omega]
            · simp [hlt]
          simp_rw [hsplit, Finset.sum_add_distrib]
          have h1 : (∑ i : Fin N, if i.val < m then p₀ else 0) = (m : ℚ) * p₀ := by
            rw [← Finset.sum_filter, Finset.sum_const]
            have hcard : (Finset.univ.filter (fun i : Fin N => i.val < m)).card = m := by
              rw [Finset.card_eq_of_bijective (fun k (hk : k < m) => ⟨k, lt_trans hk hm_lt_N⟩)
                (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
                (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
                (fun _ _ _ _ h => congrArg Fin.val h)]
            rw [hcard, nsmul_eq_mul]
          have h2 : (∑ i : Fin N, if i.val = m then r else 0) = r := by
            have hiff : ∀ i : Fin N, (if i.val = m then r else 0) =
                if i = mFin then r else 0 := fun i => by
              by_cases h : i = mFin
              · subst h; simp [mFin]
              · have hne : i.val ≠ m := fun he => h (Fin.ext he)
                simp [h, hne]
            simp_rw [hiff, Finset.sum_ite_eq']; simp
          rw [h1, h2]; dsimp only [r]; ring }
    have hDfront_max : HasMaxProb Dfront p₀ := fun i => by
      dsimp only [Dfront]; split_ifs <;> linarith [hp0.le, hr_le]
    let Dback : NZDist (Fin N) :=
      { p := fun i => Dfront.p ⟨N - 1 - i.val, by omega⟩
        nonneg := fun i => Dfront.nonneg ⟨N - 1 - i.val, by omega⟩
        sum_one := by
          have hrev_inv : ∀ i : Fin N, N - 1 - (N - 1 - i.val) = i.val := fun i => by
            have := i.isLt; omega
          let rev : Fin N ≃ Fin N :=
            { toFun := fun i => ⟨N - 1 - i.val, by omega⟩
              invFun := fun i => ⟨N - 1 - i.val, by omega⟩
              left_inv := fun i => Fin.ext (hrev_inv i)
              right_inv := fun i => Fin.ext (hrev_inv i) }
          change (∑ i : Fin N, Dfront.p (rev i)) = 1
          rw [Equiv.sum_comp rev Dfront.p]
          exact Dfront.sum_one }
    have hDback_max : HasMaxProb Dback p₀ := fun i => hDfront_max ⟨N - 1 - i.val, by omega⟩
    have hfront_ub : (∑ i : Fin N, Dfront.p i * δs i) ≤ ε := (hExt_s Dfront hDfront_max).2
    have hback_lb : -ε ≤ (∑ i : Fin N, Dback.p i * δs i) := (hExt_s Dback hDback_max).1
    have hδm_lb : -ε ≤ δs mFin := by
      have hle : (∑ i : Fin N, Dback.p i * δs i) ≤ δs mFin := by
        calc (∑ i : Fin N, Dback.p i * δs i)
            ≤ ∑ i : Fin N, Dback.p i * δs mFin := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hpos : 0 < Dback.p i
              · have hge : m ≤ i.val := by
                  by_cases hr0 : r = 0
                  · by_cases hlt : N - 1 - i.val < m
                    · exact hidx_le_back i hlt
                    · have hne : N - 1 - i.val ≠ m := by
                        intro heq
                        dsimp only [Dback, Dfront] at hpos
                        simp only [heq, lt_irrefl, ↓reduceIte, hr0] at hpos
                      dsimp only [Dback, Dfront] at hpos
                      simp only [hlt, ↓reduceIte, hne] at hpos
                      exact False.elim (lt_irrefl _ hpos)
                  · by_cases hlt : N - 1 - i.val < m
                    · exact hidx_le_back i hlt
                    · by_cases heq : N - 1 - i.val = m
                      · have hm_strict : (m : ℚ) < 1 / p₀ := by
                          by_contra hge
                          have heq' : (m : ℚ) = 1 / p₀ := le_antisymm hm_le (not_lt.mp hge)
                          apply hr0; dsimp only [r]; rw [heq', one_div_mul_cancel (ne_of_gt hp0), sub_self]
                        have h1 : (2 : ℚ) / p₀ ≤ (N : ℚ) := (div_le_iff₀' hp0).mpr hN
                        have hm_two : (2 : ℚ) * (m : ℚ) < 2 / p₀ := by
                          rw [div_eq_mul_one_div]
                          exact mul_lt_mul_of_pos_left hm_strict (by norm_num)
                        have h2m_lt_N : 2 * m < N := by exact_mod_cast (by linarith : (2 * (m : ℚ)) < (N : ℚ))
                        omega
                      · dsimp only [Dback, Dfront] at hpos
                        simp only [hlt, ↓reduceIte, heq] at hpos
                        exact False.elim (lt_irrefl _ hpos)
                exact mul_le_mul_of_nonneg_left (hanti mFin i hge) hpos.le
              · have h0 : Dback.p i = 0 := le_antisymm (not_lt.mp hpos) (Dback.nonneg i)
                simp [h0]
          _ = δs mFin := by rw [← Finset.sum_mul, Dback.sum_one, one_mul]
      linarith
    have hsplit_Ds : (∑ i : Fin N, Ds.p i * δs i) =
        (∑ i : Fin N, Ds.p i * (δs i - δs mFin)) + δs mFin := by
      have h1 : ∀ i : Fin N, Ds.p i * δs i = Ds.p i * (δs i - δs mFin) + Ds.p i * δs mFin :=
        fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, Ds.sum_one, one_mul]
    have hdiff_le : (∑ i : Fin N, Ds.p i * (δs i - δs mFin)) ≤
        (p / p₀) * (∑ i : Fin N, Dfront.p i * (δs i - δs mFin)) := by
      have hp0_ne : p₀ ≠ 0 := ne_of_gt hp0
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hlt : i.val < m
      · have hnonneg : 0 ≤ δs i - δs mFin := sub_nonneg.mpr (hanti i mFin (le_of_lt hlt))
        have hdf : Dfront.p i = p₀ := by dsimp only [Dfront]; simp [hlt]
        rw [hdf, show (p / p₀) * (p₀ * (δs i - δs mFin)) = p * (δs i - δs mFin) by
          field_simp [hp0_ne]]
        exact mul_le_mul_of_nonneg_right (hDs i) hnonneg
      · by_cases heq : i.val = m
        · have him : i = mFin := Fin.ext heq
          subst him; simp
        · have hge : mFin ≤ i := by change m ≤ i.val; omega
          have hnonpos : δs i - δs mFin ≤ 0 := sub_nonpos.mpr (hanti mFin i hge)
          have hdf : Dfront.p i = 0 := by dsimp only [Dfront]; simp [hlt, heq]
          rw [hdf, zero_mul, mul_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (Ds.nonneg i) hnonpos
    have hfront_diff : (∑ i : Fin N, Dfront.p i * (δs i - δs mFin)) =
        (∑ i : Fin N, Dfront.p i * δs i) - δs mFin := by
      have h1 : ∀ i : Fin N, Dfront.p i * (δs i - δs mFin) =
          Dfront.p i * δs i - Dfront.p i * δs mFin := fun i => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, Dfront.sum_one, one_mul]
    rw [hfront_diff] at hdiff_le
    have hratio_nn : 0 ≤ p / p₀ := div_nonneg (le_trans hp0.le hp) hp0.le
    have hterm1 : (p / p₀) * ((∑ i : Fin N, Dfront.p i * δs i) - δs mFin) + δs mFin ≤
        (p / p₀) * (ε - δs mFin) + δs mFin := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hfront_ub (δs mFin)) hratio_nn
      linarith
    have hterm2 : (p / p₀) * (ε - δs mFin) + δs mFin =
        (p / p₀) * ε + (1 - p / p₀) * δs mFin := by ring
    have hratio_ge1 : 1 ≤ p / p₀ := (one_le_div hp0).mpr hp
    have hterm3 : (1 - p / p₀) * δs mFin ≤ (1 - p / p₀) * (-ε) :=
      mul_le_mul_of_nonpos_left hδm_lb (by linarith)
    linarith

/-- **Finite Discrete Extraction on Lower Min-Entropy (`CL23 Appendix C Lemma 53`):**
If `Ext : α → σ → γ` is a `(p₀, ε)`-extractor on `X_set ⊆ α` (`0 < p₀`, `2 / p₀ ≤ |X_set|`) strong
in `g(Y)`, then for every `X : NZDist α` supported inside `X_set` with `HasMaxProb X p` (`p₀ ≤ p`),
`tvDist (Ext(X, Y), g(Y)) (U_γ, g(Y)) ≤ (2 * (p / p₀) - 1) * ε ≤ 2 * (p / p₀) * ε`. -/
theorem cl23_appC_lemma53_discrete {α σ γ τ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Fintype τ] [Nonempty γ] [DecidableEq γ] [DecidableEq τ]
    (Ext : α → σ → γ) (X_set : Finset α) (Y : NZDist σ) (g : σ → τ) {p₀ p ε : ℚ}
    (hp0 : 0 < p₀) (hp : p₀ ≤ p) (hCard : 2 ≤ p₀ * (X_set.card : ℚ))
    (hExt : IsSeededExtractorOn Ext X_set Y g p₀ ε)
    (X : NZDist α) (hSupp : ∀ x : α, x ∉ X_set → X.p x = 0) (hX : HasMaxProb X p) :
    tvDist (mapDist (fun xy => (Ext xy.1 xy.2, g xy.2)) (prodDist X Y))
      (prodDist (unifDist γ) (mapDist g Y)) ≤ (2 * (p / p₀) - 1) * ε := by
  classical
  have hXset_pos : 0 < X_set.card := by
    by_contra h0
    have hc : X_set.card = 0 := by omega
    rw [hc] at hCard; norm_num at hCard
  have hε : 0 ≤ ε := by
    let Uset : NZDist α :=
      { p := fun x => if x ∈ X_set then (1 : ℚ) / (X_set.card : ℚ) else 0
        nonneg := fun x => by split_ifs <;> positivity
        sum_one := by
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun x : α => x ∈ X_set) = X_set := by ext x; simp
          rw [hf, Finset.sum_const, nsmul_eq_mul]
          have hc : (X_set.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hXset_pos)
          field_simp [hc] }
    have hU_max : HasMaxProb Uset p₀ := fun x => by
      dsimp only [Uset]; split_ifs
      · have hc : (0 : ℚ) < (X_set.card : ℚ) := Nat.cast_pos.mpr hXset_pos
        have h1 : (1 : ℚ) / (X_set.card : ℚ) ≤ 2 / (X_set.card : ℚ) :=
          div_le_div_of_nonneg_right (by norm_num) hc.le
        have h2 : 2 / (X_set.card : ℚ) ≤ p₀ := (div_le_iff₀ hc).mpr hCard
        exact le_trans h1 h2
      · exact hp0.le
    exact le_trans (tvDist_nonneg _ _) (hExt Uset (fun x hx => by simp [Uset, hx]) hU_max)
  let N := X_set.card
  let eFin : { x : α // x ∈ X_set } ≃ Fin N := X_set.equivFin
  let incl : Fin N → α := fun i => (eFin.symm i).1
  let P_out := mapDist (fun xy => (Ext xy.1 xy.2, g xy.2)) (prodDist X Y)
  let Q_out := prodDist (unifDist γ) (mapDist g Y)
  let T : γ × τ → Bool := fun z => decide (Q_out.p z ≤ P_out.p z)
  rw [← tvDist_achieved P_out Q_out]
  let δ : Fin N → ℚ := fun i =>
    probEvent (mapDist (fun y => (Ext (incl i) y, g y)) Y) T - probEvent Q_out T
  have hprob_eq : ∀ (Z : NZDist α) (hZ : ∀ x, x ∉ X_set → Z.p x = 0),
      let Zf : NZDist (Fin N) :=
        { p := fun i => Z.p (incl i)
          nonneg := fun i => Z.nonneg (incl i)
          sum_one := by
            have hsub : (∑ i : Fin N, Z.p (incl i)) = ∑ x ∈ X_set, Z.p x := by
              rw [← Finset.sum_coe_sort X_set]
              exact Equiv.sum_comp eFin.symm (fun x : {x // x ∈ X_set} => Z.p x.1)
            rw [hsub, ← Z.sum_one]
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hZ x hx }
      probEvent (mapDist (fun xy => (Ext xy.1 xy.2, g xy.2)) (prodDist Z Y)) T - probEvent Q_out T =
        ∑ i : Fin N, Zf.p i * δ i := by
    intro Z hZ Zf
    have hP : probEvent (mapDist (fun xy => (Ext xy.1 xy.2, g xy.2)) (prodDist Z Y)) T =
        ∑ i : Fin N, Zf.p i * probEvent (mapDist (fun y => (Ext (incl i) y, g y)) Y) T := by
      rw [probEvent_mapDist]
      unfold probEvent
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x : α,
          (∑ y : σ, if T (Ext x y, g y) = true then (prodDist Z Y).p (x, y) else 0) =
            Z.p x * probEvent (mapDist (fun y => (Ext x y, g y)) Y) T := by
        intro x
        rw [probEvent_mapDist]
        unfold probEvent
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases ht : T (Ext x y, g y) = true <;> simp [prodDist_apply, ht, mul_comm]
      simp_rw [hterm]
      have hsub : (∑ x : α, Z.p x * probEvent (mapDist (fun y => (Ext x y, g y)) Y) T) =
          ∑ x ∈ X_set, Z.p x * probEvent (mapDist (fun y => (Ext x y, g y)) Y) T := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [hZ x hx, zero_mul]
      rw [hsub, ← Finset.sum_coe_sort X_set]
      exact (Equiv.sum_comp eFin.symm
        (fun x : {x // x ∈ X_set} => Z.p x.1 * probEvent (mapDist (fun y => (Ext x.1 y, g y)) Y) T)).symm
    rw [hP]
    have hQ : probEvent Q_out T = ∑ i : Fin N, Zf.p i * probEvent Q_out T := by
      rw [← Finset.sum_mul, Zf.sum_one, one_mul]
    rw [hQ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [δ]; ring
  have hExt_fin : ∀ D' : NZDist (Fin N), HasMaxProb D' p₀ →
      -ε ≤ (∑ i : Fin N, D'.p i * δ i) ∧ (∑ i : Fin N, D'.p i * δ i) ≤ ε := by
    intro D' hD'
    let Z : NZDist α :=
      { p := fun x => if hx : x ∈ X_set then D'.p (eFin ⟨x, hx⟩) else 0
        nonneg := fun x => by split_ifs; exact D'.nonneg _; exact le_rfl
        sum_one := by
          have hsub : (∑ x : α, if hx : x ∈ X_set then D'.p (eFin ⟨x, hx⟩) else 0) =
              ∑ x ∈ X_set, if hx : x ∈ X_set then D'.p (eFin ⟨x, hx⟩) else 0 := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hx]
          rw [hsub, ← Finset.sum_coe_sort X_set]
          have hsub2 : (∑ x : {x // x ∈ X_set},
              if hx : x.1 ∈ X_set then D'.p (eFin ⟨x.1, hx⟩) else 0) =
              ∑ x : {x // x ∈ X_set}, D'.p (eFin x) := by
            refine Finset.sum_congr rfl fun x _ => by simp [x.2]
          rw [hsub2, Equiv.sum_comp eFin D'.p]
          exact D'.sum_one }
    have hZ_supp : ∀ x, x ∉ X_set → Z.p x = 0 := fun x hx => by simp [Z, hx]
    have hZ_max : HasMaxProb Z p₀ := fun x => by
      dsimp only [Z]; split_ifs; exact hD' _; exact hp0.le
    have hZ_eq := hprob_eq Z hZ_supp
    have hZf_eq : (∑ i : Fin N, Z.p (incl i) * δ i) = ∑ i : Fin N, D'.p i * δ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_mem := (eFin.symm i).2
      have hZp : Z.p (incl i) = D'.p i := by
        dsimp only [Z, incl]
        simp only [hi_mem, ↓reduceDIte, Subtype.coe_eta, eFin.apply_symm_apply]
      rw [hZp]
    dsimp only at hZ_eq
    rw [hZf_eq] at hZ_eq
    have htv := hExt Z hZ_supp hZ_max
    have habs := abs_probEvent_sub_le_tvDist
      (mapDist (fun xy => (Ext xy.1 xy.2, g xy.2)) (prodDist Z Y)) Q_out T
    rw [hZ_eq] at habs
    exact abs_le.mp (habs.trans htv)
  let Xf : NZDist (Fin N) :=
    { p := fun i => X.p (incl i)
      nonneg := fun i => X.nonneg (incl i)
      sum_one := by
        have hsub : (∑ i : Fin N, X.p (incl i)) = ∑ x ∈ X_set, X.p x := by
          rw [← Finset.sum_coe_sort X_set]
          exact Equiv.sum_comp eFin.symm (fun x : {x // x ∈ X_set} => X.p x.1)
        rw [hsub, ← X.sum_one]
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hSupp x hx }
  have hXf : HasMaxProb Xf p := fun i => hX (incl i)
  have hmain := ordered_sum_antitone_bound δ hp0 hp hε hCard hExt_fin Xf hXf
  have hXeq := hprob_eq X hSupp
  exact hXeq.le.trans hmain

/-- Core algebraic step of `[P2-CL23-1]`: `avgCondMaxProb D ≤ p₀` implies
`(2 / p₀) * avgCondMaxProb D ≤ 2` (equivalently `2^{-H̃_∞(X|E)} · 2^{k+1} ≤ 2`). -/
theorem cl23_avgCond_bound_two {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (D : NZDist (α × β)) {p₀ : ℚ} (hp0 : 0 < p₀) (hAvg : HasAvgCondMaxProb D p₀) :
    (2 / p₀) * avgCondMaxProb D ≤ 2 := by
  have hmul := mul_le_mul_of_nonneg_left hAvg (show (0 : ℚ) ≤ 2 / p₀ by positivity)
  have heq : (2 / p₀) * p₀ = 2 := by field_simp [ne_of_gt hp0]
  exact hmul.trans_eq heq

/-- **Average Conditional Min-Entropy Extraction (`CL23 Lemma 29`, `[P2-CL23-1]` sign-fixed):**
If `(X, Y, E)` satisfies conditional independence `(X, Y)|_{E=e} = X_e × Y_e`,
`avgCondMaxProb (X | E) ≤ p₀`, and on every `e ∈ Supp(E)` there is `X_{e,set}` with
`2 / p₀ ≤ |X_{e,set}|`, `Supp(X_e) ⊆ X_{e,set}`, and `Ext` restricted to `X_{e,set}` is a
`(p₀, ε)`-extractor with seed `Y_e` strong in `g(e, Y_e)`, then
`(Ext(X, Y) ≈_{3ε} U_γ) | (E, g(E, Y))`. -/
theorem cl23_lemma29_avg_cond_extractor {α σ εT γ τ : Type}
    [Fintype α] [Fintype σ] [Fintype εT] [Fintype γ] [Fintype τ]
    [Nonempty α] [Nonempty γ] [DecidableEq εT] [DecidableEq γ] [DecidableEq τ]
    (J : NZDist ((α × σ) × εT)) (Xe : εT → NZDist α) (Ye : εT → NZDist σ)
    (Ext : α → σ → γ) (g : εT → σ → τ) {p₀ ε_err : ℚ}
    (hp0 : 0 < p₀) (hε0 : 0 ≤ ε_err)
    (hIndep : ∀ (e : εT) (he : 0 < (marginalSnd J).p e),
      condSndFiber J e he = prodDist (Xe e) (Ye e))
    (hAvg : HasAvgCondMaxProb (dropMidDist J) p₀)
    (hExt : ∀ e : εT, 0 < (marginalSnd J).p e → ∃ X_e_set : Finset α,
      2 ≤ p₀ * (X_e_set.card : ℚ) ∧
      (∀ x : α, x ∉ X_e_set → (Xe e).p x = 0) ∧
      IsSeededExtractorOn Ext X_e_set (Ye e) (g e) p₀ ε_err) :
    tvDist (mapDist (fun xye => (Ext xye.1.1 xye.1.2, (xye.2, g xye.2 xye.1.2))) J)
      (prodDist (unifDist γ) (mapDist (fun xye => (xye.2, g xye.2 xye.1.2)) J)) ≤ 3 * ε_err := by
  let outDist := mapDist (fun xye => (Ext xye.1.1 xye.1.2, (xye.2, g xye.2 xye.1.2))) J
  let egDist := mapDist (fun xye => (xye.2, g xye.2 xye.1.2)) J
  have hfiber_sum : tvDist outDist (prodDist (unifDist γ) egDist) =
      ∑ e : εT, if he : 0 < (marginalSnd J).p e then
        (marginalSnd J).p e *
          tvDist (mapDist (fun xy => (Ext xy.1 xy.2, g e xy.2)) (prodDist (Xe e) (Ye e)))
            (prodDist (unifDist γ) (mapDist (g e) (Ye e)))
      else 0 := by
    unfold tvDist l1Dist
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : 0 < (marginalSnd J).p e
    · simp only [he, ↓reduceDIte]
      have hne : (marginalSnd J).p e ≠ 0 := ne_of_gt he
      have hJ_eq : ∀ x y, J.p ((x, y), e) = (marginalSnd J).p e * ((Xe e).p x * (Ye e).p y) := by
        intro x y
        have h1 : (condSndFiber J e he).p (x, y) = (Xe e).p x * (Ye e).p y := by
          rw [hIndep e he, prodDist_apply]
        dsimp only [condSndFiber] at h1
        calc J.p ((x, y), e)
            = (marginalSnd J).p e * (J.p ((x, y), e) / (marginalSnd J).p e) := by
              field_simp [hne]
          _ = (marginalSnd J).p e * ((Xe e).p x * (Ye e).p y) := by rw [h1]
      have hout_eq : ∀ (c : γ) (t : τ),
          outDist.p (c, (e, t)) =
            (marginalSnd J).p e *
              (mapDist (fun xy => (Ext xy.1 xy.2, g e xy.2)) (prodDist (Xe e) (Ye e))).p (c, t) := by
        intro c t
        dsimp only [outDist, mapDist]
        have hsum1 : (∑ xye : (α × σ) × εT,
              if (Ext xye.1.1 xye.1.2, (xye.2, g xye.2 xye.1.2)) = (c, (e, t)) then J.p xye else 0) =
            ∑ e' : εT, ∑ xy : α × σ,
              if (Ext xy.1 xy.2, (e', g e' xy.2)) = (c, (e, t)) then J.p (xy, e') else 0 :=
          (Fintype.sum_prod_type _).trans Finset.sum_comm
        rw [hsum1, Finset.mul_sum]
        have hdrop : ∀ e' : εT,
            (∑ xy : α × σ, if (Ext xy.1 xy.2, (e', g e' xy.2)) = (c, (e, t)) then
              J.p (xy, e') else 0) =
              if e' = e then
                ∑ xy : α × σ, if (Ext xy.1 xy.2, g e xy.2) = (c, t) then
                  (marginalSnd J).p e * (prodDist (Xe e) (Ye e)).p xy else 0
              else 0 := by
          intro e'
          by_cases hee : e' = e
          · subst hee; simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
            rw [hJ_eq x y, prodDist_apply]
            by_cases hc : Ext x y = c <;> by_cases ht : g e' y = t <;> simp [hc, ht]
          · simp only [hee, ↓reduceIte]
            refine Finset.sum_eq_zero fun ⟨x, y⟩ _ => ?_
            simp [hee]
        rw [Finset.sum_congr rfl fun e' _ => hdrop e']
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hpt : ∀ xy : α × σ,
            (if (Ext xy.1 xy.2, g e xy.2) = (c, t) then
              (marginalSnd J).p e * (prodDist (Xe e) (Ye e)).p xy else 0) =
            (marginalSnd J).p e *
              (if (Ext xy.1 xy.2, g e xy.2) = (c, t) then
                (prodDist (Xe e) (Ye e)).p xy else 0) := fun xy => by
          split_ifs <;> ring
        simp_rw [hpt]
      have heg_eq : ∀ t : τ,
          egDist.p (e, t) = (marginalSnd J).p e * (mapDist (g e) (Ye e)).p t := by
        intro t
        dsimp only [egDist, mapDist]
        have hsum1 : (∑ xye : (α × σ) × εT,
              if (xye.2, g xye.2 xye.1.2) = (e, t) then J.p xye else 0) =
            ∑ e' : εT, ∑ xy : α × σ,
              if (e', g e' xy.2) = (e, t) then J.p (xy, e') else 0 :=
          (Fintype.sum_prod_type _).trans Finset.sum_comm
        rw [hsum1, Finset.mul_sum]
        have hdrop : ∀ e' : εT,
            (∑ xy : α × σ, if (e', g e' xy.2) = (e, t) then J.p (xy, e') else 0) =
              if e' = e then
                (marginalSnd J).p e * ∑ y : σ, if g e y = t then (Ye e).p y else 0
              else 0 := by
          intro e'
          by_cases hee : e' = e
          · subst hee; simp only [↓reduceIte]
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            have hy : ∀ y : σ,
                (∑ x : α, if (e', g e' y) = (e', t) then J.p ((x, y), e') else 0) =
                  (marginalSnd J).p e' * (if g e' y = t then (Ye e').p y else 0) := by
              intro y
              by_cases ht : g e' y = t
              · simp only [ht, ↓reduceIte]
                have hsumx : (∑ x : α, J.p ((x, y), e')) =
                    (marginalSnd J).p e' * (Ye e').p y := by
                  have hrew : ∀ x : α, J.p ((x, y), e') =
                      ((marginalSnd J).p e' * (Ye e').p y) * (Xe e').p x := fun x => by
                    rw [hJ_eq x y]; ring
                  simp_rw [hrew, ← Finset.mul_sum, (Xe e').sum_one, mul_one]
                exact hsumx
              · simp [ht]
            simp_rw [hy, ← Finset.mul_sum]
          · simp only [hee, ↓reduceIte]
            refine Finset.sum_eq_zero fun ⟨x, y⟩ _ => ?_
            simp [hee]
        rw [Finset.sum_congr rfl fun e' _ => hdrop e']
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      have hsum_t : (∑ t : τ, ∑ c : γ,
          |outDist.p (c, (e, t)) - (prodDist (unifDist γ) egDist).p (c, (e, t))|) =
          (marginalSnd J).p e * ∑ ct : γ × τ,
            |(mapDist (fun xy => (Ext xy.1 xy.2, g e xy.2)) (prodDist (Xe e) (Ye e))).p ct -
              (prodDist (unifDist γ) (mapDist (g e) (Ye e))).p ct| := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hout_eq c t, prodDist_apply, heg_eq t, prodDist_apply]
        have hrew : (marginalSnd J).p e *
              (mapDist (fun xy => (Ext xy.1 xy.2, g e xy.2))
                (prodDist (Xe e) (Ye e))).p (c, t) -
              (unifDist γ).p c * ((marginalSnd J).p e * (mapDist (g e) (Ye e)).p t) =
            (marginalSnd J).p e *
              ((mapDist (fun xy => (Ext xy.1 xy.2, g e xy.2))
                (prodDist (Xe e) (Ye e))).p (c, t) -
                (unifDist γ).p c * (mapDist (g e) (Ye e)).p t) := by ring
        rw [hrew, abs_mul, abs_of_nonneg he.le]
      calc (1 / 2 : ℚ) * ∑ t : τ, ∑ c : γ,
            |outDist.p (c, (e, t)) - (prodDist (unifDist γ) egDist).p (c, (e, t))|
          = (1 / 2 : ℚ) * ((marginalSnd J).p e * ∑ ct : γ × τ,
              |(mapDist (fun xy => (Ext xy.1 xy.2, g e xy.2))
                (prodDist (Xe e) (Ye e))).p ct -
                (prodDist (unifDist γ) (mapDist (g e) (Ye e))).p ct|) := by rw [hsum_t]
        _ = (marginalSnd J).p e * ((1 / 2 : ℚ) * ∑ ct : γ × τ,
              |(mapDist (fun xy => (Ext xy.1 xy.2, g e xy.2))
                (prodDist (Xe e) (Ye e))).p ct -
                (prodDist (unifDist γ) (mapDist (g e) (Ye e))).p ct|) := by ring
    · simp only [he, ↓reduceDIte]
      have hm0 : (marginalSnd J).p e = 0 := le_antisymm (not_lt.mp he) ((marginalSnd J).nonneg e)
      have hJ0 : ∀ x y, J.p ((x, y), e) = 0 := fun x y => by
        have hle : J.p ((x, y), e) ≤ (marginalSnd J).p e := by
          rw [marginalSnd_apply]
          exact Finset.single_le_sum (fun xy _ => J.nonneg (xy, e)) (Finset.mem_univ (x, y))
        linarith [J.nonneg ((x, y), e)]
      have hout0 : ∀ c t, outDist.p (c, (e, t)) = 0 := fun c t => by
        dsimp only [outDist, mapDist]
        refine Finset.sum_eq_zero fun ⟨⟨x, y⟩, e'⟩ _ => ?_
        by_cases hee : e' = e
        · subst hee; split_ifs; exact hJ0 x y; rfl
        · split_ifs with heq
          · exact False.elim (hee (congrArg (fun z => z.2.1) heq))
          · rfl
      have heg0 : ∀ t, egDist.p (e, t) = 0 := fun t => by
        dsimp only [egDist, mapDist]
        refine Finset.sum_eq_zero fun ⟨⟨x, y⟩, e'⟩ _ => ?_
        by_cases hee : e' = e
        · subst hee; split_ifs; exact hJ0 x y; rfl
        · split_ifs with heq
          · exact False.elim (hee (congrArg Prod.fst heq))
          · rfl
      have hzero : ∑ t : τ, ∑ c : γ,
          |outDist.p (c, (e, t)) - (prodDist (unifDist γ) egDist).p (c, (e, t))| = 0 := by
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun c _ => ?_
        simp [hout0 c t, prodDist_apply, heg0 t]
      rw [hzero, mul_zero]
  rw [hfiber_sum]
  let pe : εT → ℚ := fun e =>
    Finset.univ.sup' Finset.univ_nonempty (fun x : α => (Xe e).p x)
  have havg_eq : avgCondMaxProb (dropMidDist J) =
      ∑ e : εT, if 0 < (marginalSnd J).p e then (marginalSnd J).p e * pe e else 0 := by
    unfold avgCondMaxProb dropMidDist
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : 0 < (marginalSnd J).p e
    · simp only [he, ↓reduceIte]
      have hne : (marginalSnd J).p e ≠ 0 := ne_of_gt he
      have hJ_eq : ∀ x y, J.p ((x, y), e) = (marginalSnd J).p e * ((Xe e).p x * (Ye e).p y) := by
        intro x y
        have h1 : (condSndFiber J e he).p (x, y) = (Xe e).p x * (Ye e).p y := by
          rw [hIndep e he, prodDist_apply]
        dsimp only [condSndFiber] at h1
        calc J.p ((x, y), e)
            = (marginalSnd J).p e * (J.p ((x, y), e) / (marginalSnd J).p e) := by
              field_simp [hne]
          _ = (marginalSnd J).p e * ((Xe e).p x * (Ye e).p y) := by rw [h1]
      have hsum_y : ∀ x : α, (∑ y : σ, J.p ((x, y), e)) = (marginalSnd J).p e * (Xe e).p x := by
        intro x
        have hrew : ∀ y : σ, J.p ((x, y), e) =
            ((marginalSnd J).p e * (Xe e).p x) * (Ye e).p y := fun y => by
          rw [hJ_eq x y]; ring
        simp_rw [hrew, ← Finset.mul_sum, (Ye e).sum_one, mul_one]
      simp_rw [hsum_y]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro x _
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun x' : α => (Xe e).p x') (Finset.mem_univ x)) he.le
      · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : α => (Xe e).p x)
        dsimp only [pe]; rw [hx₀]
        exact Finset.le_sup' (fun x : α => (marginalSnd J).p e * (Xe e).p x) (Finset.mem_univ x₀)
    · simp only [he, ↓reduceIte]
      have hm0 : (marginalSnd J).p e = 0 := le_antisymm (not_lt.mp he) ((marginalSnd J).nonneg e)
      have hJ0 : ∀ x y, J.p ((x, y), e) = 0 := fun x y => by
        have hle : J.p ((x, y), e) ≤ (marginalSnd J).p e := by
          rw [marginalSnd_apply]
          exact Finset.single_le_sum (fun xy _ => J.nonneg (xy, e)) (Finset.mem_univ (x, y))
        linarith [J.nonneg ((x, y), e)]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro x _; simp [hJ0 x]
      · obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
        have h0 : (∑ y : σ, J.p ((x₀, y), e)) = 0 := Finset.sum_eq_zero fun y _ => hJ0 x₀ y
        exact le_trans (le_of_eq h0.symm)
          (Finset.le_sup' (fun x : α => ∑ y : σ, J.p ((x, y), e)) (Finset.mem_univ x₀))
  have hterm_le : ∀ e : εT,
      (if he : 0 < (marginalSnd J).p e then
        (marginalSnd J).p e *
          tvDist (mapDist (fun xy => (Ext xy.1 xy.2, g e xy.2)) (prodDist (Xe e) (Ye e)))
            (prodDist (unifDist γ) (mapDist (g e) (Ye e)))
      else 0) ≤
        (marginalSnd J).p e * ε_err +
          (2 / p₀ * ε_err) *
            (if 0 < (marginalSnd J).p e then (marginalSnd J).p e * pe e else 0) := by
    intro e
    by_cases he : 0 < (marginalSnd J).p e
    · simp only [he, ↓reduceDIte, ↓reduceIte]
      obtain ⟨X_e_set, hCard, hSupp, hExt_e⟩ := hExt e he
      have hpe_nn : 0 ≤ pe e := by
        obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
        exact le_trans ((Xe e).nonneg x₀)
          (Finset.le_sup' (fun x : α => (Xe e).p x) (Finset.mem_univ x₀))
      have hpe_max : HasMaxProb (Xe e) (pe e) := fun x =>
        Finset.le_sup' (fun x' : α => (Xe e).p x') (Finset.mem_univ x)
      have htv_bound : tvDist (mapDist (fun xy => (Ext xy.1 xy.2, g e xy.2))
            (prodDist (Xe e) (Ye e))) (prodDist (unifDist γ) (mapDist (g e) (Ye e))) ≤
          ε_err + (2 / p₀ * ε_err) * pe e := by
        by_cases hle : pe e ≤ p₀
        · have h1 := hExt_e (Xe e) hSupp (hpe_max.mono hle)
          have h2 : 0 ≤ (2 / p₀ * ε_err) * pe e :=
            mul_nonneg (mul_nonneg (by positivity) hε0) hpe_nn
          linarith
        · have hgt : p₀ < pe e := lt_of_not_ge hle
          have h53 := cl23_appC_lemma53_discrete Ext X_e_set (Ye e) (g e) hp0 hgt.le hCard
            hExt_e (Xe e) hSupp hpe_max
          have h53' : (2 * (pe e / p₀) - 1) * ε_err ≤ (2 / p₀ * ε_err) * pe e := by
            have heq : (2 / p₀ * ε_err) * pe e = 2 * (pe e / p₀) * ε_err := by ring
            rw [heq]
            linarith [hε0]
          linarith
      have hmul := mul_le_mul_of_nonneg_left htv_bound he.le
      have hrhs : (marginalSnd J).p e * (ε_err + (2 / p₀ * ε_err) * pe e) =
          (marginalSnd J).p e * ε_err + (2 / p₀ * ε_err) * ((marginalSnd J).p e * pe e) := by ring
      linarith
    · simp only [he, ↓reduceDIte, ↓reduceIte, mul_zero, add_zero]
      exact mul_nonneg ((marginalSnd J).nonneg e) hε0
  have hsum_bd : ∑ e : εT, (if he : 0 < (marginalSnd J).p e then
        (marginalSnd J).p e *
          tvDist (mapDist (fun xy => (Ext xy.1 xy.2, g e xy.2)) (prodDist (Xe e) (Ye e)))
            (prodDist (unifDist γ) (mapDist (g e) (Ye e)))
      else 0) ≤
      ε_err + (2 / p₀ * ε_err) * avgCondMaxProb (dropMidDist J) := by
    calc ∑ e : εT, (if he : 0 < (marginalSnd J).p e then
          (marginalSnd J).p e *
            tvDist (mapDist (fun xy => (Ext xy.1 xy.2, g e xy.2)) (prodDist (Xe e) (Ye e)))
              (prodDist (unifDist γ) (mapDist (g e) (Ye e)))
        else 0)
        ≤ ∑ e : εT, ((marginalSnd J).p e * ε_err +
            (2 / p₀ * ε_err) *
              (if 0 < (marginalSnd J).p e then (marginalSnd J).p e * pe e else 0)) :=
          Finset.sum_le_sum fun e _ => hterm_le e
      _ = (∑ e : εT, (marginalSnd J).p e * ε_err) +
            (2 / p₀ * ε_err) *
              ∑ e : εT, (if 0 < (marginalSnd J).p e then (marginalSnd J).p e * pe e else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ε_err + (2 / p₀ * ε_err) * avgCondMaxProb (dropMidDist J) := by
          rw [← Finset.sum_mul, (marginalSnd J).sum_one, one_mul, havg_eq]
  have htwo := cl23_avgCond_bound_two (dropMidDist J) hp0 hAvg
  have hfinal : (2 / p₀ * ε_err) * avgCondMaxProb (dropMidDist J) ≤ 2 * ε_err := by
    have heq : (2 / p₀ * ε_err) * avgCondMaxProb (dropMidDist J) =
        ε_err * ((2 / p₀) * avgCondMaxProb (dropMidDist J)) := by ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left htwo hε0
    linarith
  linarith

end DiscreteOrderedSumsAndLemma29

/-! ## Section 4: Edge Read-Once Linear BPs (`Def 2`, `App A Claims 48 & 49`) -/

section EdgeReadOnceLinearBP

/-- `CL23` node-inclusive prefix query subspace `Pre(v)` (`CL23 Definition 2`):
for a non-sink node `v < P.numInner`, `Pre(v)` is the span of all queries on any root-to-`v`
path together with `ℓ_v`; for a sink `v ≥ P.numInner`, it coincides with `PreSubspace P v`. -/
def CL23PreSubspace {n : Nat} (P : LinearBP n) (v : Nat) : LinearSubspace n :=
  if hv : v < P.numInner then
    PreSubspace P v ⊔ Submodule.span (ZMod 2) {vecZMod (P.nodes ⟨v, hv⟩).query}
  else
    PreSubspace P v

/-- `CL23` edge read-once linear branching program (`CL23 Definition 2`):
1. For every reachable edge `(u →_b v)`, `CL23PreSubspace P u ⊓ PostSubspace P v = ⊥`.
2. For every reachable non-sink node `v`, `CL23PreSubspace P v ⊓ PostSubspace P v = span{ℓ_v}`
   (over `𝔽₂`, `span{ℓ_v}` has underlying set `{0, ℓ_v}`). -/
def IsCL23EdgeReadOnce {n : Nat} (P : LinearBP n) : Prop :=
  (∀ (u : Fin P.numInner) (b : Bool), CanReach P 0 u.val →
    CL23PreSubspace P u.val ⊓ PostSubspace P (P.child u b) = ⊥) ∧
  (∀ (v : Fin P.numInner), CanReach P 0 v.val →
    CL23PreSubspace P v.val ⊓ PostSubspace P v.val =
      Submodule.span (ZMod 2) {vecZMod (P.nodes v).query})

/-- At every reachable node `v`, `CL23PreSubspace P v ⊓ PostSubspace P v` has `𝔽₂`-dimension
at most `1` under `IsCL23EdgeReadOnce P`. -/
theorem cl23_edgeRO_node_inf_dim_le_one {n : Nat} {P : LinearBP n} (hRO : IsCL23EdgeReadOnce P)
    (v : Fin P.numInner) (hv : CanReach P 0 v.val) :
    subspaceDim (CL23PreSubspace P v.val ⊓ PostSubspace P v.val) ≤ 1 := by
  rw [hRO.2 v hv]
  by_cases hq : vecZMod (P.nodes v).query = 0
  · rw [hq, Submodule.span_zero_singleton]
    simp [subspaceDim]
  · change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {vecZMod (P.nodes v).query}) ≤ 1
    rw [finrank_span_singleton hq]

/-- **Appendix A Claim 48 (`cl23_appA_claim48_strongly_ro_to_edge_ro`):**
Every strongly read-once linear branching program in the sense of `GPT22` (`IsStronglyReadOnce P`)
satisfies the edge read-once condition `IsCL23EdgeReadOnce P` of `CL23 Definition 2`. -/
theorem cl23_appA_claim48_strongly_ro_to_edge_ro {n : Nat} {P : LinearBP n}
    (hs : IsStronglyReadOnce P) : IsCL23EdgeReadOnce P := by
  refine ⟨fun u b hu => ?_, fun v hv => ?_⟩
  · have hpre : CL23PreSubspace P u.val ≤ PreSubspace P (P.child u b) := by
      dsimp only [CL23PreSubspace]
      simp only [u.isLt, ↓reduceDIte]
      exact preSubspace_edge_le P hu b
    have hreach_c : CanReach P 0 (P.child u b) := hu.trans (.step u.isLt b rfl)
    have hdisj := stronglyRO_pre_inf_post_eq_bot hs hreach_c
    exact le_bot_iff.mp ((inf_le_inf_right _ hpre).trans (le_of_eq hdisj))
  · dsimp only [CL23PreSubspace]
    simp only [v.isLt, ↓reduceDIte]
    have hq_mem : vecZMod (P.nodes v).query ∈ PostSubspace P v.val :=
      Submodule.subset_span ⟨v, .refl P (Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)), rfl⟩
    have hq_span : Submodule.span (ZMod 2) {vecZMod (P.nodes v).query} ≤ PostSubspace P v.val :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem)
    have hmod :
        (PreSubspace P v.val ⊔ Submodule.span (ZMod 2) {vecZMod (P.nodes v).query}) ⊓
            PostSubspace P v.val =
          (PreSubspace P v.val ⊓ PostSubspace P v.val) ⊔
            Submodule.span (ZMod 2) {vecZMod (P.nodes v).query} := by
      refine le_antisymm ?_ (sup_le (inf_le_inf_right _ le_sup_left) (le_inf le_sup_right hq_span))
      rintro w ⟨hsup, hpost⟩
      rcases Submodule.mem_sup.mp hsup with ⟨a, ha, b, hb, rfl⟩
      have ha_post : a ∈ PostSubspace P v.val := by
        have hsub := (PostSubspace P v.val).sub_mem hpost (hq_span hb)
        simpa using hsub
      exact Submodule.mem_sup.mpr ⟨a, ⟨ha, ha_post⟩, b, hb, rfl⟩
    rw [hmod, hs.2 v hv, bot_sup_eq]

/-- **Minimal 4-Inner-Node Separation Witness (`CL23 Appendix A Claim 49`, `ce4`):**
A 3-variable, 4-inner-node, 2-sink `LinearBP 3` with queries `ℓ_s = e₂`, `ℓ_{v₁} = e₀`,
`ℓ_{v₂} = e₁`, and `ℓ_w = e₀ ⊕ e₁` (in `0`-indexed `Fin 3`). -/
def ce4 : LinearBP 3 where
  numInner := 4
  numSinks := 2
  nonempty := by decide
  nodes := fun i => match i with
    | ⟨0, _⟩ => ⟨vecUnit 3 2, 1, 2⟩
    | ⟨1, _⟩ => ⟨vecUnit 3 0, 3, 3⟩
    | ⟨2, _⟩ => ⟨vecUnit 3 1, 3, 3⟩
    | ⟨3, _⟩ => ⟨vecXor (vecUnit 3 0) (vecUnit 3 1), 4, 5⟩
  sinkLabel := fun j => j.val == 1
  child0_gt := by intro i; fin_cases i <;> decide
  child0_lt := by intro i; fin_cases i <;> decide
  child1_gt := by intro i; fin_cases i <;> decide
  child1_lt := by intro i; fin_cases i <;> decide

private theorem evalAt_of_eq {n : Nat} (P : LinearBP n) {v w : Nat} (hvw : v = w)
    (hv : v < P.size) (hw : w < P.size) (x : Assignment n) :
    P.evalAt v hv x = P.evalAt w hw x := by
  subst hvw; rfl

private theorem ce4_canReach_1 : CanReach ce4 0 1 := ⟨.cons (by decide) false rfl (.nil 1 (by decide))⟩
private theorem ce4_canReach_2 : CanReach ce4 0 2 := ⟨.cons (by decide) true rfl (.nil 2 (by decide))⟩
private theorem ce4_canReach_3 : CanReach ce4 0 3 :=
  ⟨.cons (by decide) false rfl (.cons (by decide) false rfl (.nil 3 (by decide)))⟩

private theorem ce4_post1_coord2 {w : Fin 3 → ZMod 2} (hw : w ∈ PostSubspace ce4 1) :
    w ⟨2, by decide⟩ = 0 := by
  let S : LinearSubspace 3 :=
    { carrier := { u | u ⟨2, by decide⟩ = 0 }
      zero_mem' := rfl
      add_mem' := fun ha hb => by
        change _ = (0 : ZMod 2) at ha hb ⊢
        rw [Pi.add_apply, ha, hb, add_zero]
      smul_mem' := fun c u hu => by
        change _ = (0 : ZMod 2) at hu ⊢
        rw [Pi.smul_apply, smul_eq_mul, hu, mul_zero] }
  have hle : PostSubspace ce4 1 ≤ S := by
    rw [PostSubspace, Submodule.span_le]
    rintro z ⟨u, hu, rfl⟩
    have hge : 1 ≤ u.val := hu.le_and_lt.1
    have hall : ∀ i : Fin 4, 1 ≤ i.val →
        (vecZMod (ce4.nodes ⟨i.val, i.isLt⟩).query) ⟨2, by decide⟩ = 0 := by decide
    exact hall ⟨u.val, u.isLt⟩ hge
  exact hle hw

private theorem ce4_post2_coord2 {w : Fin 3 → ZMod 2} (hw : w ∈ PostSubspace ce4 2) :
    w ⟨2, by decide⟩ = 0 := by
  let S : LinearSubspace 3 :=
    { carrier := { u | u ⟨2, by decide⟩ = 0 }
      zero_mem' := rfl
      add_mem' := fun ha hb => by
        change _ = (0 : ZMod 2) at ha hb ⊢
        rw [Pi.add_apply, ha, hb, add_zero]
      smul_mem' := fun c u hu => by
        change _ = (0 : ZMod 2) at hu ⊢
        rw [Pi.smul_apply, smul_eq_mul, hu, mul_zero] }
  have hle : PostSubspace ce4 2 ≤ S := by
    rw [PostSubspace, Submodule.span_le]
    rintro z ⟨u, hu, rfl⟩
    have hge : 2 ≤ u.val := hu.le_and_lt.1
    have hall : ∀ i : Fin 4, 2 ≤ i.val →
        (vecZMod (ce4.nodes ⟨i.val, i.isLt⟩).query) ⟨2, by decide⟩ = 0 := by decide
    exact hall ⟨u.val, u.isLt⟩ hge
  exact hle hw

private theorem ce4_post3_coords {w : Fin 3 → ZMod 2} (hw : w ∈ PostSubspace ce4 3) :
    w ⟨2, by decide⟩ = 0 ∧ w ⟨0, by decide⟩ = w ⟨1, by decide⟩ := by
  let S : LinearSubspace 3 :=
    { carrier := { u | u ⟨2, by decide⟩ = 0 ∧ u ⟨0, by decide⟩ = u ⟨1, by decide⟩ }
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ha hb => by
        change _ ∧ _ at ha hb ⊢
        exact ⟨by rw [Pi.add_apply, ha.1, hb.1, add_zero],
               by rw [Pi.add_apply, Pi.add_apply, ha.2, hb.2]⟩
      smul_mem' := fun c u hu => by
        change _ ∧ _ at hu ⊢
        exact ⟨by rw [Pi.smul_apply, smul_eq_mul, hu.1, mul_zero],
               by rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hu.2]⟩ }
  have hle : PostSubspace ce4 3 ≤ S := by
    rw [PostSubspace, Submodule.span_le]
    rintro z ⟨u, hu, rfl⟩
    have hge : 3 ≤ u.val := hu.le_and_lt.1
    have hall : ∀ i : Fin 4, 3 ≤ i.val →
        (vecZMod (ce4.nodes ⟨i.val, i.isLt⟩).query) ⟨2, by decide⟩ = 0 ∧
        (vecZMod (ce4.nodes ⟨i.val, i.isLt⟩).query) ⟨0, by decide⟩ =
          (vecZMod (ce4.nodes ⟨i.val, i.isLt⟩).query) ⟨1, by decide⟩ := by decide
    exact hall ⟨u.val, u.isLt⟩ hge
  exact hle hw

private theorem ce4_pre0_coords {w : Fin 3 → ZMod 2} (hw : w ∈ CL23PreSubspace ce4 0) :
    w ⟨0, by decide⟩ = 0 ∧ w ⟨1, by decide⟩ = 0 := by
  let S : LinearSubspace 3 :=
    { carrier := { u | u ⟨0, by decide⟩ = 0 ∧ u ⟨1, by decide⟩ = 0 }
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ha hb => by
        change _ ∧ _ at ha hb ⊢
        exact ⟨by rw [Pi.add_apply, ha.1, hb.1, add_zero],
               by rw [Pi.add_apply, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun c u hu => by
        change _ ∧ _ at hu ⊢
        exact ⟨by rw [Pi.smul_apply, smul_eq_mul, hu.1, mul_zero],
               by rw [Pi.smul_apply, smul_eq_mul, hu.2, mul_zero]⟩ }
  dsimp only [CL23PreSubspace] at hw
  simp only [show (0 : Nat) < ce4.numInner by decide, ↓reduceDIte, preSubspace_root, bot_sup_eq] at hw
  have hmem : vecZMod (ce4.nodes ⟨0, by decide⟩).query ∈ S := ⟨by decide, by decide⟩
  have hle : Submodule.span (ZMod 2) {vecZMod (ce4.nodes ⟨0, by decide⟩).query} ≤ S :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  exact hle hw

private theorem ce4_pre1_coord1 {w : Fin 3 → ZMod 2} (hw : w ∈ CL23PreSubspace ce4 1) :
    w ⟨1, by decide⟩ = 0 := by
  let S : LinearSubspace 3 :=
    { carrier := { u | u ⟨1, by decide⟩ = 0 }
      zero_mem' := rfl
      add_mem' := fun ha hb => by
        change _ = (0 : ZMod 2) at ha hb ⊢
        rw [Pi.add_apply, ha, hb, add_zero]
      smul_mem' := fun c u hu => by
        change _ = (0 : ZMod 2) at hu ⊢
        rw [Pi.smul_apply, smul_eq_mul, hu, mul_zero] }
  have hq1 : vecZMod (ce4.nodes ⟨1, by decide⟩).query ∈ S := by
    change vecZMod (ce4.nodes ⟨1, by decide⟩).query ⟨1, by decide⟩ = 0
    decide
  have hle : CL23PreSubspace ce4 1 ≤ S := by
    dsimp only [CL23PreSubspace]
    simp only [show (1 : Nat) < ce4.numInner by decide, ↓reduceDIte]
    refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq1))
    rw [PreSubspace, Submodule.span_le]
    rintro z ⟨u, b, _, hreach, rfl⟩
    have hgt : u.val < ce4.child u b := ce4.child_gt u b
    have hle1 : ce4.child u b ≤ 1 := hreach.le_and_lt.1
    have hu0 : u = ⟨0, by decide⟩ := Fin.ext (by change u.val = 0; omega)
    subst hu0
    change vecZMod (ce4.nodes ⟨0, by decide⟩).query ⟨1, by decide⟩ = 0
    decide
  exact hle hw

private theorem ce4_pre2_coord0 {w : Fin 3 → ZMod 2} (hw : w ∈ CL23PreSubspace ce4 2) :
    w ⟨0, by decide⟩ = 0 := by
  let S : LinearSubspace 3 :=
    { carrier := { u | u ⟨0, by decide⟩ = 0 }
      zero_mem' := rfl
      add_mem' := fun ha hb => by
        change _ = (0 : ZMod 2) at ha hb ⊢
        rw [Pi.add_apply, ha, hb, add_zero]
      smul_mem' := fun c u hu => by
        change _ = (0 : ZMod 2) at hu ⊢
        rw [Pi.smul_apply, smul_eq_mul, hu, mul_zero] }
  have hq2 : vecZMod (ce4.nodes ⟨2, by decide⟩).query ∈ S := by
    change vecZMod (ce4.nodes ⟨2, by decide⟩).query ⟨0, by decide⟩ = 0
    decide
  have hle : CL23PreSubspace ce4 2 ≤ S := by
    dsimp only [CL23PreSubspace]
    simp only [show (2 : Nat) < ce4.numInner by decide, ↓reduceDIte]
    refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq2))
    rw [PreSubspace, Submodule.span_le]
    rintro z ⟨u, b, _, hreach, rfl⟩
    have hgt : u.val < ce4.child u b := ce4.child_gt u b
    have hle2 : ce4.child u b ≤ 2 := hreach.le_and_lt.1
    have hne1 : u.val ≠ 1 := by
      intro hu1
      have hce4_1 : ∀ (hlt : 1 < ce4.numInner) (b : Bool), ce4.child ⟨1, hlt⟩ b = 3 :=
        fun _ b => by cases b <;> rfl
      have hueq : u = ⟨1, by rw [← hu1]; exact u.isLt⟩ := Fin.ext hu1
      rw [hueq, hce4_1] at hle2
      omega
    have hu0 : u = ⟨0, by decide⟩ := Fin.ext (by change u.val = 0; omega)
    subst hu0
    change vecZMod (ce4.nodes ⟨0, by decide⟩).query ⟨0, by decide⟩ = 0
    decide
  exact hle hw

/-- **Appendix A Claim 49 (`cl23_appA_claim49_separation`):**
The 4-inner-node witness `ce4` computes `x 0 ⊕ x 1`, satisfies `IsCL23EdgeReadOnce ce4`, and
violates both `IsStronglyReadOnce ce4` and `IsWeaklyReadOnce ce4` at node `w = 3`. -/
theorem cl23_appA_claim49_separation :
    ce4.numInner = 4 ∧ ce4.numSinks = 2 ∧
    (∀ x : Assignment 3, ce4.eval x = xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)) ∧
    IsCL23EdgeReadOnce ce4 ∧ ¬ IsStronglyReadOnce ce4 ∧ ¬ IsWeaklyReadOnce ce4 := by
  have heval : ∀ x : Assignment 3, ce4.eval x = xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) := by
    intro x
    have hdot_all : ∀ b0 b1 b2 : Bool,
        f2Dot (vecXor (vecUnit 3 0) (vecUnit 3 1)) ![b0, b1, b2] = xor b0 b1 := by decide
    have h3 : ce4.evalAt 3 (by decide) x = xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) := by
      rw [ce4.evalAt_inner (by decide) x]
      have hx : x = ![x ⟨0, by decide⟩, x ⟨1, by decide⟩, x ⟨2, by decide⟩] := by
        ext i; fin_cases i <;> rfl
      have hdot3 : f2Dot (ce4.nodes ⟨3, by decide⟩).query x =
          xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) := by
        change f2Dot (vecXor (vecUnit 3 0) (vecUnit 3 1)) x = xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)
        conv_lhs => rw [hx]
        exact hdot_all _ _ _
      rw [hdot3]
      cases xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)
      · refine Eq.trans (evalAt_of_eq ce4 rfl _ (show 4 < ce4.size by decide) x) ?_
        rw [ce4.evalAt_sink (by decide) (by decide) x]
        rfl
      · refine Eq.trans (evalAt_of_eq ce4 rfl _ (show 5 < ce4.size by decide) x) ?_
        rw [ce4.evalAt_sink (by decide) (by decide) x]
        rfl
    dsimp only [LinearBP.eval]
    rw [ce4.evalAt_inner (by decide) x]
    cases f2Dot (ce4.nodes ⟨0, by decide⟩).query x
    · refine Eq.trans (evalAt_of_eq ce4 rfl _ (show 1 < ce4.size by decide) x) ?_
      rw [ce4.evalAt_inner (by decide) x]
      have hc : ce4.child ⟨1, by decide⟩ (f2Dot (ce4.nodes ⟨1, by decide⟩).query x) = 3 := by
        cases f2Dot (ce4.nodes ⟨1, by decide⟩).query x <;> rfl
      exact (evalAt_of_eq ce4 hc _ (show 3 < ce4.size by decide) x).trans h3
    · refine Eq.trans (evalAt_of_eq ce4 rfl _ (show 2 < ce4.size by decide) x) ?_
      rw [ce4.evalAt_inner (by decide) x]
      have hc : ce4.child ⟨2, by decide⟩ (f2Dot (ce4.nodes ⟨2, by decide⟩).query x) = 3 := by
        cases f2Dot (ce4.nodes ⟨2, by decide⟩).query x <;> rfl
      exact (evalAt_of_eq ce4 hc _ (show 3 < ce4.size by decide) x).trans h3
  have hEdgeRO : IsCL23EdgeReadOnce ce4 := by
    refine ⟨fun u b _ => ?_, fun v _ => ?_⟩
    · rcases u with ⟨u, hu⟩
      have hu4 : u < 4 := hu
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [eq_bot_iff]; rintro w ⟨hpre, hpost⟩
        have hc01 := ce4_pre0_coords hpre
        have hc2 : w ⟨2, by decide⟩ = 0 := by
          cases b
          · exact ce4_post1_coord2 hpost
          · exact ce4_post2_coord2 hpost
        ext i; fin_cases i
        · exact hc01.1
        · exact hc01.2
        · exact hc2
      · have hc : ce4.child ⟨1, by decide⟩ b = 3 := by cases b <;> rfl
        rw [hc, eq_bot_iff]; rintro w ⟨hpre, hpost⟩
        have h1 := ce4_pre1_coord1 hpre
        have h3 := ce4_post3_coords hpost
        ext i; fin_cases i
        · exact h3.2.trans h1
        · exact h1
        · exact h3.1
      · have hc : ce4.child ⟨2, by decide⟩ b = 3 := by cases b <;> rfl
        rw [hc, eq_bot_iff]; rintro w ⟨hpre, hpost⟩
        have h0 := ce4_pre2_coord0 hpre
        have h3 := ce4_post3_coords hpost
        ext i; fin_cases i
        · exact h0
        · exact h3.2.symm.trans h0
        · exact h3.1
      · have hs : 4 ≤ ce4.child ⟨3, by decide⟩ b := by cases b <;> decide
        rw [postSubspace_sink ce4 hs, inf_bot_eq]
    · rcases v with ⟨v, hv⟩
      have hv4 : v < 4 := hv
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
      · refine le_antisymm ?_ (le_inf
          (by dsimp only [CL23PreSubspace]; simp only [show (0 : Nat) < ce4.numInner by decide,
              ↓reduceDIte]; exact le_sup_right)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            (Submodule.subset_span ⟨⟨0, by decide⟩, .refl ce4 (show (0 : Nat) < ce4.size by decide), rfl⟩))))
        rintro w ⟨hpre, _⟩
        have hc01 := ce4_pre0_coords hpre
        rw [Submodule.mem_span_singleton]
        refine ⟨w ⟨2, by decide⟩, ?_⟩
        ext i; fin_cases i
        · simp [ce4, vecZMod, vecUnit]; exact hc01.1.symm
        · simp [ce4, vecZMod, vecUnit]; exact hc01.2.symm
        · simp [ce4, vecZMod, vecUnit]
      · refine le_antisymm ?_ (le_inf
          (by dsimp only [CL23PreSubspace]; simp only [show (1 : Nat) < ce4.numInner by decide,
              ↓reduceDIte]; exact le_sup_right)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            (Submodule.subset_span ⟨⟨1, by decide⟩, .refl ce4 (show (1 : Nat) < ce4.size by decide), rfl⟩))))
        rintro w ⟨hpre, hpost⟩
        have h1 := ce4_pre1_coord1 hpre
        have h2 := ce4_post1_coord2 hpost
        rw [Submodule.mem_span_singleton]
        refine ⟨w ⟨0, by decide⟩, ?_⟩
        ext i; fin_cases i
        · simp [ce4, vecZMod, vecUnit]
        · simp [ce4, vecZMod, vecUnit]; exact h1.symm
        · simp [ce4, vecZMod, vecUnit]; exact h2.symm
      · refine le_antisymm ?_ (le_inf
          (by dsimp only [CL23PreSubspace]; simp only [show (2 : Nat) < ce4.numInner by decide,
              ↓reduceDIte]; exact le_sup_right)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            (Submodule.subset_span ⟨⟨2, by decide⟩, .refl ce4 (show (2 : Nat) < ce4.size by decide), rfl⟩))))
        rintro w ⟨hpre, hpost⟩
        have h0 := ce4_pre2_coord0 hpre
        have h2 := ce4_post2_coord2 hpost
        rw [Submodule.mem_span_singleton]
        refine ⟨w ⟨1, by decide⟩, ?_⟩
        ext i; fin_cases i
        · simp [ce4, vecZMod, vecUnit]; exact h0.symm
        · simp [ce4, vecZMod, vecUnit]
        · simp [ce4, vecZMod, vecUnit]; exact h2.symm
      · refine le_antisymm ?_ (le_inf
          (by dsimp only [CL23PreSubspace]; simp only [show (3 : Nat) < ce4.numInner by decide,
              ↓reduceDIte]; exact le_sup_right)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            (Submodule.subset_span ⟨⟨3, by decide⟩, .refl ce4 (show (3 : Nat) < ce4.size by decide), rfl⟩))))
        rintro w ⟨_, hpost⟩
        have h3 := ce4_post3_coords hpost
        rw [Submodule.mem_span_singleton]
        refine ⟨w ⟨0, by decide⟩, ?_⟩
        ext i; fin_cases i
        · simp [ce4, vecZMod, vecXor, vecUnit]
        · simp [ce4, vecZMod, vecXor, vecUnit]; exact h3.2
        · simp [ce4, vecZMod, vecXor, vecUnit]; exact h3.1.symm
  have hmem_pre3 : vecZMod (ce4.nodes ⟨3, by decide⟩).query ∈ PreSubspace ce4 3 := by
    have hq1 : vecZMod (vecUnit 3 0) ∈ PreSubspace ce4 3 :=
      Submodule.subset_span ⟨⟨1, by decide⟩, false, ce4_canReach_1,
        ⟨.nil 3 (by decide)⟩, rfl⟩
    have hq2 : vecZMod (vecUnit 3 1) ∈ PreSubspace ce4 3 :=
      Submodule.subset_span ⟨⟨2, by decide⟩, false, ce4_canReach_2,
        ⟨.nil 3 (by decide)⟩, rfl⟩
    have hadd := (PreSubspace ce4 3).add_mem hq1 hq2
    rwa [← vecZMod_xor] at hadd
  have hNotWeak : ¬ IsWeaklyReadOnce ce4 := fun hw => hw ⟨3, by decide⟩ ce4_canReach_3 hmem_pre3
  have hNotStrong : ¬ IsStronglyReadOnce ce4 := fun hs => by
    have hpost3 : vecZMod (ce4.nodes ⟨3, by decide⟩).query ∈ PostSubspace ce4 3 :=
      Submodule.subset_span ⟨⟨3, by decide⟩, .refl ce4 (by decide), rfl⟩
    have hbot : vecZMod (ce4.nodes ⟨3, by decide⟩).query ∈
        PreSubspace ce4 3 ⊓ PostSubspace ce4 3 := ⟨hmem_pre3, hpost3⟩
    rw [hs.2 ⟨3, by decide⟩ ce4_canReach_3, Submodule.mem_bot] at hbot
    have hne : vecZMod (ce4.nodes ⟨3, by decide⟩).query ≠ 0 := by decide
    exact hne hbot
  exact ⟨rfl, rfl, heval, hEdgeRO, hNotStrong, hNotWeak⟩

end EdgeReadOnceLinearBP

end PNP.CL23AvgCondMinEntropyAndEdgeROCore
