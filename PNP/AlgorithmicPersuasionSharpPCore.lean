/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Algorithmic Bayesian Persuasion: i.i.d. `P` vs. Independent Non-Identical `#P`-Hardness

This module formalizes the algorithmic complexity dichotomy and duality boundaries of Bayesian
persuasion across explicit, i.i.d., independent non-identical, and no-externality models:

1. **Direct Signaling Schemes, Revelation Principle, & LP Duality (`Section 1`):**
   - Formalizes finite-state signaling instances (`PersuasionInstance`), general signaling schemes
     with receiver best-response maps, and direct incentive-compatible (obedient) schemes.
   - Proves the revelation principle (`revelation_principle_direct_ic`), general weak LP duality
     (`direct_ic_dual_upper_bound`), and binary-action strong LP duality via complementary
     slackness (`binary_dual_upper_bound`, `binary_optimal_attainment_of_threshold`).
2. **i.i.d. Tractability (`P`) via Symmetry & Border's Polymatroid (`Section 2`, `Dughmi–Xu '16/'19`):**
   - Proves permutation-symmetrization preserves obedience and sender utility in i.i.d. product
     action models (`iid_symmetrization_preserves_ic_and_util`).
   - Proves Border's (`1991`) reduced-form necessity inequality
     `∑_{v ∈ S} m(v) ≤ 1 - (1 - ∑_{v ∈ S} p₀(v))^n` (`border_reduced_form_necessity`),
     submodularity of the Border rank function (`borderRank_submodular`), exact priority-rule
     vertex realization (`priorityRule_achieves_border_rank`), and the **prefix-sorting separation
     theorem** (`border_prefix_suffices_for_all_subsets`), showing that all `2^K` Border
     constraints collapse to `K` sorted prefix checks over `K` reduced-form variables.
3. **Independent Non-Identical `#P`-Hardness & Exact `23/28` Witness (`Section 3`, `Dughmi–Xu '16/'19`):**
   - Establishes the sharp dichotomy contrasting i.i.d. tractability against **independent
     non-identical** product distributions.
   - Proves exact discrete-difference identities recovering `#SubsetSum(w, T)` from `tailSurplus w T`
     (`tailCountGE_eq_sub_tailSurplus`, `sharpSubsetSum_eq_second_diff_tailSurplus`).
   - Proves the exact rational witness `w = (2, 3, 5, 7)` at threshold `T = 10` has optimal
     persuasion mass **exactly `23 / 28`** (matching primal scheme + dual `λ* = 1 / 7` certificate,
     `dx_witness_exact_23_28`).
   - Proves that for arbitrary weights `w : Fin n → ℕ` and threshold `T`, the optimal persuasion
     value envelope of an `(n + 1)`-coordinate independent non-identical product instance recovers
     `tailSurplus w T` exactly (`sharpSubsetSum_via_product_persuasion_envelope`).
4. **Tractability & Duality Boundaries (`Section 4`, `Dughmi '14`, `Dughmi–Xu '17`, `Xu '20`):**
   - Formalizes `Dughmi '14` multi-action signaling dominance over full-information and
     no-information (`dughmi14_signaling_ge_full_and_no_info`,
     `dughmi14_strict_dominance_witness`).
   - Formalizes `Dughmi–Xu '17` no-externalities multi-receiver persuasion: additive decoupling
     (`dughmi_xu17_additive_private_decouples`) and independent-private multilinear relaxation
     (`dughmi_xu17_submodular_multilinear_relaxation`).
   - Formalizes `Xu '20` public persuasion Fenchel duality (`xu20_public_fenchel_dual_bound`) and
     exact Max-`k`-Cover encoding (`xu20_public_encodes_max_k_cover`).

## Verified Literature

- Shaddin Dughmi and Haifeng Xu (2016), *Algorithmic Bayesian persuasion*, *STOC 2016*,
  `doi:10.1145/2897518.2897583`.
- Shaddin Dughmi and Haifeng Xu (2019), *Algorithmic Bayesian Persuasion*, *SIAM Journal on
  Computing* 48(2):589–615, `doi:10.1137/16m1098334`.
- Shaddin Dughmi (2014), *On the Hardness of Signaling*, *FOCS 2014*,
  `doi:10.1109/focs.2014.45`.
- Shaddin Dughmi and Haifeng Xu (2017), *Algorithmic Persuasion with No Externalities*, *EC 2017*,
  `doi:10.1145/3033274.3085152`.
- Haifeng Xu (2020), *On the Tractability of Public Persuasion with No Externalities*, *SODA 2020*,
  `doi:10.1137/1.9781611975994.165`.
- Kim C. Border (1991), *Implementation of Reduced Form Auctions: A Geometric Approach*,
  *Econometrica* 59(4):1175–1187, `doi:10.2307/2938181`.

## Prior-Art Deductions & Credits

This module strictly deducts (and does not re-claim as novel) single-receiver concavification,
binary-state persuasion, Blackwell comparison, and Bayesian Stackelberg APX-hardness already
mechanized in:
- `https://github.com/google-deepmind/formal-papers` (commit
  `91adefe6461210c45db016e24d90cbff62062886`):
  `PaperLib/Optimization/GameTheory/BayesianPersuasion.lean` (Kamenica–Gentzkow 2011 concavification
  & Alonso–Câmara 2016 heterogeneous priors),
  `PaperLib/Probability/Decision/BlackwellComparison.lean` (Blackwell experiment comparison), and
  `PaperLib/Optimization/GameTheory/BayesianStackelberg/Hardness.lean` (Bayesian Stackelberg
  commitment APX-hardness).
- `https://github.com/facebookresearch/atlas-lean` (commit
  `398e3c3677d0b7ad804cbe247d1529e838b1a9ee`): `MathlibExt/GameTheory/BinaryPersuasion.lean`
  (2-state persuasion), `SignalingBeliefs.lean`, and `StackelbergCommitment.lean`.
-/

set_option autoImplicit false

namespace PNP.AlgorithmicPersuasionSharpPCore

open scoped BigOperators
open Finset

/-! ## Section 1: Direct Signaling Schemes, Revelation Principle, & LP Duality -/

/-- A finite-state, finite-action Bayesian persuasion instance with rational prior and utilities. -/
structure PersuasionInstance (Θ A : Type*) [Fintype Θ] [Fintype A] where
  -- Common prior probability distribution over states `Θ`.
  prior : Θ → ℚ
  -- Non-negativity of the prior distribution.
  prior_nonneg : ∀ θ, 0 ≤ prior θ
  -- Normalization of the prior distribution.
  prior_sum : ∑ θ : Θ, prior θ = 1
  -- Sender utility `uS θ a` when state is `θ` and receiver plays `a`.
  uS : Θ → A → ℚ
  -- Receiver utility `uR θ a` when state is `θ` and receiver plays `a`.
  uR : Θ → A → ℚ

/-- A general signaling scheme with signal alphabet `Sig`, transition kernel `φ : Θ → Sig → ℚ`,
and receiver best-response map `br : Sig → A`. -/
def IsGeneralScheme {Θ A Sig : Type*} [Fintype Θ] [Fintype A] [Fintype Sig]
    (inst : PersuasionInstance Θ A) (φ : Θ → Sig → ℚ) (br : Sig → A) : Prop :=
  (∀ θ σ, 0 ≤ φ θ σ) ∧
  (∀ θ, ∑ σ : Sig, φ θ σ = 1) ∧
  (∀ σ a',
    ∑ θ : Θ, inst.prior θ * φ θ σ * inst.uR θ (br σ) ≥
    ∑ θ : Θ, inst.prior θ * φ θ σ * inst.uR θ a')

/-- Expected sender utility under a general signaling scheme `(φ, br)`. -/
def generalSenderUtil {Θ A Sig : Type*} [Fintype Θ] [Fintype A] [Fintype Sig]
    (inst : PersuasionInstance Θ A) (φ : Θ → Sig → ℚ) (br : Sig → A) : ℚ :=
  ∑ θ : Θ, ∑ σ : Sig, inst.prior θ * φ θ σ * inst.uS θ (br σ)

/-- A direct incentive-compatible (obedient) signaling scheme recommending actions in `A`. -/
def IsDirectIC {Θ A : Type*} [Fintype Θ] [Fintype A]
    (inst : PersuasionInstance Θ A) (φ : Θ → A → ℚ) : Prop :=
  (∀ θ a, 0 ≤ φ θ a) ∧
  (∀ θ, ∑ a : A, φ θ a = 1) ∧
  (∀ a a',
    ∑ θ : Θ, inst.prior θ * φ θ a * inst.uR θ a ≥
    ∑ θ : Θ, inst.prior θ * φ θ a * inst.uR θ a')

/-- Expected sender utility under a direct signaling scheme `φ : Θ → A → ℚ`. -/
def directSenderUtil {Θ A : Type*} [Fintype Θ] [Fintype A]
    (inst : PersuasionInstance Θ A) (φ : Θ → A → ℚ) : ℚ :=
  ∑ θ : Θ, ∑ a : A, inst.prior θ * φ θ a * inst.uS θ a

/-- Direct-scheme compression of a general signaling scheme `(φ, br)` by pooling signals with
the same best-response action. -/
def compressToDirect {Θ A Sig : Type*} [Fintype Sig] [DecidableEq A]
    (φ : Θ → Sig → ℚ) (br : Sig → A) : Θ → A → ℚ :=
  fun θ a => ∑ σ ∈ Finset.univ.filter (fun σ => br σ = a), φ θ σ

/-- **Revelation Principle for Direct Signaling (`revelation_principle_direct_ic`):**
Every general signaling scheme `(φ, br)` compresses to a direct incentive-compatible scheme
`compressToDirect φ br` achieving identical sender utility. -/
theorem revelation_principle_direct_ic {Θ A Sig : Type*} [Fintype Θ] [Fintype A] [Fintype Sig]
    [DecidableEq A] (inst : PersuasionInstance Θ A) (φ : Θ → Sig → ℚ) (br : Sig → A)
    (hgen : IsGeneralScheme inst φ br) :
    IsDirectIC inst (compressToDirect φ br) ∧
      directSenderUtil inst (compressToDirect φ br) = generalSenderUtil inst φ br := by
  rcases hgen with ⟨hnn, hsum, hbr⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro θ a
    exact Finset.sum_nonneg fun σ _ => hnn θ σ
  · intro θ
    unfold compressToDirect
    rw [Finset.sum_fiberwise_of_maps_to (g := br) (t := Finset.univ)
      (fun σ _ => Finset.mem_univ _) (fun σ => φ θ σ)]
    exact hsum θ
  · intro a a'
    unfold compressToDirect
    have hL :
        ∑ θ : Θ, inst.prior θ * (∑ σ ∈ Finset.univ.filter (fun σ => br σ = a), φ θ σ) *
          inst.uR θ a =
        ∑ σ ∈ Finset.univ.filter (fun σ => br σ = a),
          ∑ θ : Θ, inst.prior θ * φ θ σ * inst.uR θ (br σ) := by
      calc
        ∑ θ : Θ, inst.prior θ * (∑ σ ∈ Finset.univ.filter (fun σ => br σ = a), φ θ σ) *
            inst.uR θ a
          = ∑ θ : Θ, ∑ σ ∈ Finset.univ.filter (fun σ => br σ = a),
              inst.prior θ * φ θ σ * inst.uR θ a := by
            refine Finset.sum_congr rfl fun θ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ σ ∈ Finset.univ.filter (fun σ => br σ = a),
              ∑ θ : Θ, inst.prior θ * φ θ σ * inst.uR θ a := Finset.sum_comm
        _ = ∑ σ ∈ Finset.univ.filter (fun σ => br σ = a),
              ∑ θ : Θ, inst.prior θ * φ θ σ * inst.uR θ (br σ) := by
            refine Finset.sum_congr rfl fun σ hσ => ?_
            rw [(Finset.mem_filter.mp hσ).2]
    have hR :
        ∑ θ : Θ, inst.prior θ * (∑ σ ∈ Finset.univ.filter (fun σ => br σ = a), φ θ σ) *
          inst.uR θ a' =
        ∑ σ ∈ Finset.univ.filter (fun σ => br σ = a),
          ∑ θ : Θ, inst.prior θ * φ θ σ * inst.uR θ a' := by
      calc
        ∑ θ : Θ, inst.prior θ * (∑ σ ∈ Finset.univ.filter (fun σ => br σ = a), φ θ σ) *
            inst.uR θ a'
          = ∑ θ : Θ, ∑ σ ∈ Finset.univ.filter (fun σ => br σ = a),
              inst.prior θ * φ θ σ * inst.uR θ a' := by
            refine Finset.sum_congr rfl fun θ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ σ ∈ Finset.univ.filter (fun σ => br σ = a),
              ∑ θ : Θ, inst.prior θ * φ θ σ * inst.uR θ a' := Finset.sum_comm
    rw [hL, hR]
    exact Finset.sum_le_sum fun σ _ => hbr σ a'
  · unfold directSenderUtil generalSenderUtil compressToDirect
    refine Finset.sum_congr rfl fun θ _ => ?_
    calc
      ∑ a : A, inst.prior θ * (∑ σ ∈ Finset.univ.filter (fun σ => br σ = a), φ θ σ) *
          inst.uS θ a
        = ∑ a : A, ∑ σ ∈ Finset.univ.filter (fun σ => br σ = a),
            inst.prior θ * φ θ σ * inst.uS θ (br σ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [(Finset.mem_filter.mp hσ).2]
      _ = ∑ σ : Sig, inst.prior θ * φ θ σ * inst.uS θ (br σ) := by
          exact Finset.sum_fiberwise_of_maps_to (g := br) (t := Finset.univ)
            (fun σ _ => Finset.mem_univ _) (fun σ => inst.prior θ * φ θ σ * inst.uS θ (br σ))

/-- **Direct Persuasion LP Weak Duality (`direct_ic_dual_upper_bound`):**
Given dual simplex multipliers `lam : Θ → ℚ` and non-negative obedience multipliers
`alpha : A → A → ℚ` satisfying the dual feasibility inequalities, every direct IC scheme `φ`
achieves sender utility at most `∑ θ, lam θ`. -/
theorem direct_ic_dual_upper_bound {Θ A : Type*} [Fintype Θ] [Fintype A]
    (inst : PersuasionInstance Θ A) (lam : Θ → ℚ) (alpha : A → A → ℚ)
    (halpha : ∀ a a', 0 ≤ alpha a a')
    (hfeas : ∀ θ a,
      inst.prior θ * inst.uS θ a +
        ∑ a' : A, alpha a a' * inst.prior θ * (inst.uR θ a - inst.uR θ a') ≤ lam θ)
    {φ : Θ → A → ℚ} (hIC : IsDirectIC inst φ) :
    directSenderUtil inst φ ≤ ∑ θ : Θ, lam θ := by
  rcases hIC with ⟨hnn, hsum, hobed⟩
  have hslack_nonneg :
      0 ≤ ∑ θ : Θ, ∑ a : A, φ θ a *
        (∑ a' : A, alpha a a' * inst.prior θ * (inst.uR θ a - inst.uR θ a')) := by
    have hrearr :
        ∑ θ : Θ, ∑ a : A, φ θ a *
          (∑ a' : A, alpha a a' * inst.prior θ * (inst.uR θ a - inst.uR θ a')) =
        ∑ a : A, ∑ a' : A, alpha a a' *
          (∑ θ : Θ, inst.prior θ * φ θ a * inst.uR θ a -
           ∑ θ : Θ, inst.prior θ * φ θ a * inst.uR θ a') := by
      calc
        ∑ θ : Θ, ∑ a : A, φ θ a *
            (∑ a' : A, alpha a a' * inst.prior θ * (inst.uR θ a - inst.uR θ a'))
          = ∑ a : A, ∑ θ : Θ, ∑ a' : A,
              alpha a a' * (inst.prior θ * φ θ a * inst.uR θ a -
                            inst.prior θ * φ θ a * inst.uR θ a') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun θ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ => by ring
        _ = ∑ a : A, ∑ a' : A, ∑ θ : Θ,
              alpha a a' * (inst.prior θ * φ θ a * inst.uR θ a -
                            inst.prior θ * φ θ a * inst.uR θ a') := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : A, ∑ a' : A, alpha a a' *
              (∑ θ : Θ, inst.prior θ * φ θ a * inst.uR θ a -
               ∑ θ : Θ, inst.prior θ * φ θ a * inst.uR θ a') := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hrearr]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ =>
      mul_nonneg (halpha a a') (sub_nonneg.mpr (hobed a a'))
  have hmain :
      directSenderUtil inst φ +
        ∑ θ : Θ, ∑ a : A, φ θ a *
          (∑ a' : A, alpha a a' * inst.prior θ * (inst.uR θ a - inst.uR θ a')) ≤
      ∑ θ : Θ, lam θ := by
    unfold directSenderUtil
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θ _ => ?_
    rw [← Finset.sum_add_distrib]
    calc
      ∑ a : A, (inst.prior θ * φ θ a * inst.uS θ a +
          φ θ a * ∑ a' : A, alpha a a' * inst.prior θ * (inst.uR θ a - inst.uR θ a'))
        = ∑ a : A, φ θ a * (inst.prior θ * inst.uS θ a +
            ∑ a' : A, alpha a a' * inst.prior θ * (inst.uR θ a - inst.uR θ a')) := by
          refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a : A, φ θ a * lam θ := by
          exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hfeas θ a) (hnn θ a)
      _ = lam θ := by
          rw [← Finset.sum_mul, hsum θ, one_mul]
  linarith

/-- Binary-action persuasion instance: sender wants action `true` (payoff `1`) over `false` (`0`),
while receiver gets `r θ` for `true` and `0` for `false`. -/
structure BinaryActionInstance (Θ : Type*) [Fintype Θ] where
  -- Prior probability distribution over `Θ`.
  prior : Θ → ℚ
  -- Non-negativity of prior probabilities.
  prior_nonneg : ∀ θ, 0 ≤ prior θ
  -- Normalization of prior probabilities.
  prior_sum : ∑ θ : Θ, prior θ = 1
  -- Receiver's incremental payoff `r θ` for playing `true` over `false`.
  payoff : Θ → ℚ

/-- A direct obedient binary-action scheme `φ : Θ → ℚ` giving probability of recommending `true`. -/
def IsBinaryObedient {Θ : Type*} [Fintype Θ] (inst : BinaryActionInstance Θ)
    (φ : Θ → ℚ) : Prop :=
  (∀ θ, 0 ≤ φ θ) ∧
  (∀ θ, φ θ ≤ 1) ∧
  (0 ≤ ∑ θ : Θ, inst.prior θ * φ θ * inst.payoff θ)

/-- Sender utility (total probability of recommending `true`) of a binary-action scheme. -/
def binaryUtil {Θ : Type*} [Fintype Θ] (inst : BinaryActionInstance Θ) (φ : Θ → ℚ) : ℚ :=
  ∑ θ : Θ, inst.prior θ * φ θ

/-- Dual objective `∑ θ, μ θ * max 0 (1 + lam * r θ)` for binary-action persuasion. -/
def binaryDualObj {Θ : Type*} [Fintype Θ] (inst : BinaryActionInstance Θ) (lam : ℚ) : ℚ :=
  ∑ θ : Θ, inst.prior θ * max 0 (1 + lam * inst.payoff θ)

/-- **Binary-Action Dual Upper Bound (`binary_dual_upper_bound`):**
For every `lam ≥ 0` and every obedient binary-action scheme `φ`,
`binaryUtil inst φ ≤ binaryDualObj inst lam`. -/
theorem binary_dual_upper_bound {Θ : Type*} [Fintype Θ]
    (inst : BinaryActionInstance Θ) {lam : ℚ} (hlam : 0 ≤ lam)
    {φ : Θ → ℚ} (hobed : IsBinaryObedient inst φ) :
    binaryUtil inst φ ≤ binaryDualObj inst lam := by
  rcases hobed with ⟨h0, h1, hic⟩
  have hterm :
      ∑ θ : Θ, inst.prior θ * φ θ * (1 + lam * inst.payoff θ) ≤ binaryDualObj inst lam := by
    unfold binaryDualObj
    refine Finset.sum_le_sum fun θ _ => ?_
    have hμ : 0 ≤ inst.prior θ := inst.prior_nonneg θ
    have hmax : φ θ * (1 + lam * inst.payoff θ) ≤ max 0 (1 + lam * inst.payoff θ) := by
      by_cases hpos : 0 ≤ 1 + lam * inst.payoff θ
      · rw [max_eq_right hpos]
        exact mul_le_of_le_one_left hpos (h1 θ)
      · push Not at hpos
        rw [max_eq_left hpos.le]
        exact mul_nonpos_of_nonneg_of_nonpos (h0 θ) hpos.le
    calc
      inst.prior θ * φ θ * (1 + lam * inst.payoff θ)
        = inst.prior θ * (φ θ * (1 + lam * inst.payoff θ)) := by ring
      _ ≤ inst.prior θ * max 0 (1 + lam * inst.payoff θ) :=
          mul_le_mul_of_nonneg_left hmax hμ
  have hsplit :
      ∑ θ : Θ, inst.prior θ * φ θ * (1 + lam * inst.payoff θ) =
        binaryUtil inst φ + lam * ∑ θ : Θ, inst.prior θ * φ θ * inst.payoff θ := by
    unfold binaryUtil
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => by ring
  have hnonneg : 0 ≤ lam * ∑ θ : Θ, inst.prior θ * φ θ * inst.payoff θ :=
    mul_nonneg hlam hic
  linarith

/-- **Complementary-Slackness Strong Duality (`binary_optimal_attainment_of_threshold`):**
If an obedient scheme `φ` and multiplier `lam ≥ 0` satisfy complementary slackness, then
`binaryUtil inst φ = binaryDualObj inst lam`, certifying global optimality over all obedient
schemes. -/
theorem binary_optimal_attainment_of_threshold {Θ : Type*} [Fintype Θ]
    (inst : BinaryActionInstance Θ) {lam : ℚ} (hlam : 0 ≤ lam)
    {φ : Θ → ℚ} (_hobed : IsBinaryObedient inst φ)
    (hcs_hi : ∀ θ, 0 < 1 + lam * inst.payoff θ → φ θ = 1)
    (hcs_lo : ∀ θ, 1 + lam * inst.payoff θ < 0 → φ θ = 0)
    (hcs_ic : lam * ∑ θ : Θ, inst.prior θ * φ θ * inst.payoff θ = 0) :
    binaryUtil inst φ = binaryDualObj inst lam ∧
      ∀ ψ, IsBinaryObedient inst ψ → binaryUtil inst ψ ≤ binaryUtil inst φ := by
  have heq : binaryUtil inst φ = binaryDualObj inst lam := by
    have hsplit :
        ∑ θ : Θ, inst.prior θ * φ θ * (1 + lam * inst.payoff θ) =
          binaryUtil inst φ + lam * ∑ θ : Θ, inst.prior θ * φ θ * inst.payoff θ := by
      unfold binaryUtil
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ => by ring
    have hpt :
        ∑ θ : Θ, inst.prior θ * φ θ * (1 + lam * inst.payoff θ) = binaryDualObj inst lam := by
      unfold binaryDualObj
      refine Finset.sum_congr rfl fun θ _ => ?_
      rcases lt_trichotomy (1 + lam * inst.payoff θ) 0 with hlt | heq0 | hgt
      · rw [hcs_lo θ hlt, max_eq_left hlt.le]; ring
      · rw [heq0, max_eq_left le_rfl]; ring
      · rw [hcs_hi θ hgt, max_eq_right hgt.le]; ring
    linarith
  refine ⟨heq, fun ψ hψ => ?_⟩
  rw [heq]
  exact binary_dual_upper_bound inst hlam hψ

/-! ## Section 2: i.i.d. Tractability (`P`) via Symmetry & Border's Polymatroid -/

/-- Product prior `∏ i, p₀ (θ i)` for `n` i.i.d. action types drawn from `p₀ : Fin K → ℚ`. -/
def iidPrior (n : ℕ) {K : ℕ} (p₀ : Fin K → ℚ) (θ : Fin n → Fin K) : ℚ :=
  ∏ i : Fin n, p₀ (θ i)

/-- Every coordinate permutation preserves the i.i.d. product prior. -/
theorem iidPrior_perm_invariant (n K : ℕ) (p₀ : Fin K → ℚ)
    (π : Equiv.Perm (Fin n)) (θ : Fin n → Fin K) :
    iidPrior n p₀ (θ ∘ π) = iidPrior n p₀ θ := by
  unfold iidPrior
  exact Equiv.prod_comp π (fun i => p₀ (θ i))

/-- Non-negativity of the i.i.d. product prior. -/
theorem iidPrior_nonneg (n K : ℕ) (p₀ : Fin K → ℚ) (hp : ∀ v, 0 ≤ p₀ v)
    (θ : Fin n → Fin K) : 0 ≤ iidPrior n p₀ θ :=
  Finset.prod_nonneg fun i _ => hp (θ i)

/-- Normalization of the i.i.d. product prior over `(Fin n → Fin K)`. -/
theorem iidPrior_sum_eq_one (n K : ℕ) (p₀ : Fin K → ℚ) (hsum : ∑ v : Fin K, p₀ v = 1) :
    ∑ θ : Fin n → Fin K, iidPrior n p₀ θ = 1 := by
  unfold iidPrior
  rw [← Fintype.prod_sum (fun (_ : Fin n) (v : Fin K) => p₀ v)]
  simp [hsum]

/-- An i.i.d. action-payoff persuasion model (`Dughmi–Xu '16/'19`, Section 4):
`n` actions each draw a type independently from the same distribution `p₀ : Fin K → ℚ`, with
identical sender and receiver type-payoff functions `uS, uR : Fin K → ℚ`. -/
structure IIDActionModel (n K : ℕ) where
  -- Common marginal distribution over the `K` payoff types.
  p₀ : Fin K → ℚ
  -- Non-negativity of `p₀`.
  p₀_nonneg : ∀ v, 0 ≤ p₀ v
  -- Normalization of `p₀`.
  p₀_sum : ∑ v : Fin K, p₀ v = 1
  -- Sender payoff when the recommended action has type `v`.
  uS : Fin K → ℚ
  -- Receiver payoff when the chosen action has type `v`.
  uR : Fin K → ℚ

/-- Full persuasion instance induced by an `IIDActionModel n K`. -/
def IIDActionModel.toPersuasion {n K : ℕ} (M : IIDActionModel n K) :
    PersuasionInstance (Fin n → Fin K) (Fin n) where
  prior := iidPrior n M.p₀
  prior_nonneg := iidPrior_nonneg n K M.p₀ M.p₀_nonneg
  prior_sum := iidPrior_sum_eq_one n K M.p₀ M.p₀_sum
  uS := fun θ i => M.uS (θ i)
  uR := fun θ i => M.uR (θ i)

/-- A direct signaling scheme on `Fin n → Fin K` is permutation-symmetric if permuting action
indices permutes recommendations equivariantly. -/
def IsPermSymmetric {n K : ℕ} (φ : (Fin n → Fin K) → Fin n → ℚ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (θ : Fin n → Fin K) (i : Fin n),
    φ (θ ∘ π) i = φ θ (π i)

/-- Permutation-averaged symmetrization of a direct scheme `φ`. -/
def symmetrizeScheme {n K : ℕ} (φ : (Fin n → Fin K) → Fin n → ℚ) :
    (Fin n → Fin K) → Fin n → ℚ :=
  fun θ i =>
    (1 / ((Fintype.card (Equiv.Perm (Fin n)) : ℚ))) *
      ∑ π : Equiv.Perm (Fin n), φ (θ ∘ π) (π.symm i)

/-- **i.i.d. Symmetrization Theorem (`iid_symmetrization_preserves_ic_and_util`):**
For any `IIDActionModel n K` (`n ≥ 1`), averaging any direct IC scheme `φ` over `S_n` yields a
permutation-symmetric direct IC scheme with identical expected sender utility. -/
theorem iid_symmetrization_preserves_ic_and_util {n K : ℕ} (M : IIDActionModel n K)
    {φ : (Fin n → Fin K) → Fin n → ℚ} (hIC : IsDirectIC M.toPersuasion φ) :
    IsPermSymmetric (symmetrizeScheme φ) ∧
      IsDirectIC M.toPersuasion (symmetrizeScheme φ) ∧
      directSenderUtil M.toPersuasion (symmetrizeScheme φ) =
        directSenderUtil M.toPersuasion φ := by
  have hcard_pos : (0 : ℚ) < (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := ne_of_gt hcard_pos
  rcases hIC with ⟨hnn, hsum, hobed⟩
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- Permutation symmetry
    intro σ θ i
    unfold symmetrizeScheme
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
    have hcomp : (θ ∘ σ) ∘ π = θ ∘ ⇑(σ * π) := by
      funext j; rfl
    have hidx : (σ * π).symm (σ i) = π.symm i := by
      simp [Equiv.Perm.mul_def]
    change φ ((θ ∘ σ) ∘ π) (π.symm i) = φ (θ ∘ ⇑(σ * π)) ((σ * π).symm (σ i))
    rw [hcomp, hidx]
  · -- Non-negativity
    intro θ i
    unfold symmetrizeScheme
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ => hnn (θ ∘ π) (π.symm i))
  · -- Normalization
    intro θ
    unfold symmetrizeScheme
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ π : Equiv.Perm (Fin n), ∑ i : Fin n, φ (θ ∘ π) (π.symm i) = 1 := fun π => by
      rw [Equiv.sum_comp π.symm (fun j => φ (θ ∘ π) j)]
      exact hsum (θ ∘ π)
    simp [hinner, hcard_ne]
  · -- Obedience
    intro a a'
    unfold symmetrizeScheme
    have hperm_sum : ∀ (π : Equiv.Perm (Fin n)) (g : (Fin n → Fin K) → ℚ),
        ∑ θ : Fin n → Fin K, g (θ ∘ π) = ∑ θ : Fin n → Fin K, g θ := fun π g =>
      Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl (Fin K))) _ _ fun θ => rfl
    have hL :
        ∑ θ : Fin n → Fin K, M.toPersuasion.prior θ *
          ((1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) *
            ∑ π : Equiv.Perm (Fin n), φ (θ ∘ π) (π.symm a)) *
          M.toPersuasion.uR θ a =
        (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) *
          ∑ π : Equiv.Perm (Fin n), ∑ θ : Fin n → Fin K,
            M.toPersuasion.prior θ * φ θ (π.symm a) * M.uR (θ (π.symm a)) := by
      have h1 :
          ∑ θ : Fin n → Fin K, M.toPersuasion.prior θ *
              ((1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) *
                ∑ π : Equiv.Perm (Fin n), φ (θ ∘ π) (π.symm a)) *
              M.toPersuasion.uR θ a =
          ∑ θ : Fin n → Fin K, ∑ π : Equiv.Perm (Fin n),
            (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) *
              (M.toPersuasion.prior (θ ∘ π) * φ (θ ∘ π) (π.symm a) *
                M.uR ((θ ∘ π) (π.symm a))) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun π _ => ?_
        change iidPrior n M.p₀ θ * (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
          φ (θ ∘ π) (π.symm a)) * M.uR (θ a) =
          1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
          (iidPrior n M.p₀ (θ ∘ π) * φ (θ ∘ π) (π.symm a) * M.uR (θ (π (π.symm a))))
        rw [iidPrior_perm_invariant n K M.p₀ π θ, Equiv.apply_symm_apply]
        ring
      rw [h1, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun π _ => ?_
      exact hperm_sum π (fun θ => M.toPersuasion.prior θ * φ θ (π.symm a) * M.uR (θ (π.symm a)))
    have hR :
        ∑ θ : Fin n → Fin K, M.toPersuasion.prior θ *
          ((1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) *
            ∑ π : Equiv.Perm (Fin n), φ (θ ∘ π) (π.symm a)) *
          M.toPersuasion.uR θ a' =
        (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) *
          ∑ π : Equiv.Perm (Fin n), ∑ θ : Fin n → Fin K,
            M.toPersuasion.prior θ * φ θ (π.symm a) * M.uR (θ (π.symm a')) := by
      have h1 :
          ∑ θ : Fin n → Fin K, M.toPersuasion.prior θ *
              ((1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) *
                ∑ π : Equiv.Perm (Fin n), φ (θ ∘ π) (π.symm a)) *
              M.toPersuasion.uR θ a' =
          ∑ θ : Fin n → Fin K, ∑ π : Equiv.Perm (Fin n),
            (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) *
              (M.toPersuasion.prior (θ ∘ π) * φ (θ ∘ π) (π.symm a) *
                M.uR ((θ ∘ π) (π.symm a'))) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun π _ => ?_
        change iidPrior n M.p₀ θ * (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
          φ (θ ∘ π) (π.symm a)) * M.uR (θ a') =
          1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
          (iidPrior n M.p₀ (θ ∘ π) * φ (θ ∘ π) (π.symm a) * M.uR (θ (π (π.symm a'))))
        rw [iidPrior_perm_invariant n K M.p₀ π θ, Equiv.apply_symm_apply]
        ring
      rw [h1, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun π _ => ?_
      exact hperm_sum π (fun θ => M.toPersuasion.prior θ * φ θ (π.symm a) * M.uR (θ (π.symm a')))
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun π _ => hobed (π.symm a) (π.symm a')) (by positivity)
  · -- Identical sender utility
    unfold directSenderUtil symmetrizeScheme
    have hperm_sum : ∀ (π : Equiv.Perm (Fin n)) (g : (Fin n → Fin K) → ℚ),
        ∑ θ : Fin n → Fin K, g (θ ∘ π) = ∑ θ : Fin n → Fin K, g θ := fun π g =>
      Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl (Fin K))) _ _ fun θ => rfl
    calc
      ∑ θ : Fin n → Fin K, ∑ a : Fin n,
          M.toPersuasion.prior θ *
            (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
              ∑ π : Equiv.Perm (Fin n), φ (θ ∘ π) (π.symm a)) *
            M.toPersuasion.uS θ a
        = (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) *
          ∑ π : Equiv.Perm (Fin n), ∑ θ : Fin n → Fin K, ∑ a : Fin n,
            M.toPersuasion.prior (θ ∘ π) * φ (θ ∘ π) (π.symm a) *
              M.uS ((θ ∘ π) (π.symm a)) := by
          have hstep1 :
              ∑ θ : Fin n → Fin K, ∑ a : Fin n,
                M.toPersuasion.prior θ *
                  (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
                    ∑ π : Equiv.Perm (Fin n), φ (θ ∘ π) (π.symm a)) *
                  M.toPersuasion.uS θ a =
              ∑ θ : Fin n → Fin K, ∑ π : Equiv.Perm (Fin n), ∑ a : Fin n,
                1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
                  (M.toPersuasion.prior (θ ∘ π) * φ (θ ∘ π) (π.symm a) *
                    M.uS ((θ ∘ π) (π.symm a))) := by
            refine Finset.sum_congr rfl fun θ _ => ?_
            have hsw :
                ∑ a : Fin n, M.toPersuasion.prior θ *
                  (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
                    ∑ π : Equiv.Perm (Fin n), φ (θ ∘ π) (π.symm a)) *
                  M.toPersuasion.uS θ a =
                ∑ a : Fin n, ∑ π : Equiv.Perm (Fin n),
                  1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
                    (M.toPersuasion.prior (θ ∘ π) * φ (θ ∘ π) (π.symm a) *
                      M.uS ((θ ∘ π) (π.symm a))) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun π _ => ?_
              change iidPrior n M.p₀ θ * (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
                φ (θ ∘ π) (π.symm a)) * M.uS (θ a) =
                1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
                (iidPrior n M.p₀ (θ ∘ π) * φ (θ ∘ π) (π.symm a) * M.uS (θ (π (π.symm a))))
              rw [iidPrior_perm_invariant n K M.p₀ π θ, Equiv.apply_symm_apply]
              ring
            rw [hsw, Finset.sum_comm]
          rw [hstep1, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.mul_sum]
      _ = (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) *
          ∑ π : Equiv.Perm (Fin n),
            ∑ θ : Fin n → Fin K, ∑ a : Fin n,
              M.toPersuasion.prior θ * φ θ a * M.uS (θ a) := by
          congr 1
          refine Finset.sum_congr rfl fun π _ => ?_
          have h1 :
              ∑ θ : Fin n → Fin K, ∑ a : Fin n,
                M.toPersuasion.prior (θ ∘ π) * φ (θ ∘ π) (π.symm a) *
                  M.uS ((θ ∘ π) (π.symm a)) =
              ∑ θ : Fin n → Fin K, ∑ a : Fin n,
                M.toPersuasion.prior (θ ∘ π) * φ (θ ∘ π) a * M.uS ((θ ∘ π) a) := by
            refine Finset.sum_congr rfl fun θ _ => ?_
            exact Equiv.sum_comp π.symm (fun a => M.toPersuasion.prior (θ ∘ π) *
              φ (θ ∘ π) a * M.uS ((θ ∘ π) a))
          rw [h1]
          exact hperm_sum π (fun θ => ∑ a : Fin n, M.toPersuasion.prior θ * φ θ a * M.uS (θ a))
      _ = ∑ θ : Fin n → Fin K, ∑ a : Fin n, M.toPersuasion.prior θ * φ θ a * M.toPersuasion.uS θ a := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hcard_ne]
          rfl

/-- Reduced-form total allocation mass `m(v)` assigned to type `v : Fin K` by scheme `φ`. -/
def reducedFormMass {n K : ℕ} (p₀ : Fin K → ℚ) (φ : (Fin n → Fin K) → Fin n → ℚ)
    (v : Fin K) : ℚ :=
  ∑ θ : Fin n → Fin K, iidPrior n p₀ θ * ∑ i ∈ Finset.univ.filter (fun i => θ i = v), φ θ i

/-- Border's (`1991`) polymatroid rank function `f(S) = 1 - (1 - ∑_{v ∈ S} p₀ v)^n` giving the
probability that at least one of `n` i.i.d. actions realizes a type in `S`. -/
def borderRank (n : ℕ) {K : ℕ} (p₀ : Fin K → ℚ) (S : Finset (Fin K)) : ℚ :=
  1 - (1 - ∑ v ∈ S, p₀ v) ^ n

/-- Exact probability of the event `∀ i, θ i ∉ S` under `iidPrior n p₀`. -/
theorem iidPrior_prob_none_in (n K : ℕ) (p₀ : Fin K → ℚ) (hsum : ∑ v : Fin K, p₀ v = 1)
    (S : Finset (Fin K)) :
    ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Fin K => ∀ i, θ i ∉ S), iidPrior n p₀ θ =
      (1 - ∑ v ∈ S, p₀ v) ^ n := by
  have hcompl : ∑ v ∈ Sᶜ, p₀ v = 1 - ∑ v ∈ S, p₀ v := by
    have h := Finset.sum_add_sum_compl S p₀
    linarith
  have hpi :
      ∑ θ ∈ Fintype.piFinset (fun _ : Fin n => Sᶜ), iidPrior n p₀ θ =
        (∑ v ∈ Sᶜ, p₀ v) ^ n := by
    unfold iidPrior
    rw [← Finset.prod_univ_sum (fun (_ : Fin n) => Sᶜ) (fun (_ : Fin n) (v : Fin K) => p₀ v)]
    simp [Finset.prod_const]
  rw [← hcompl, ← hpi]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext θ
  simp [Fintype.mem_piFinset]

/-- **Border's (`1991`) Reduced-Form Necessity (`border_reduced_form_necessity`):**
For every non-negative allocation `φ` (`∑_i φ θ i ≤ 1`) and every type subset `S ⊆ Fin K`,
the total reduced-form mass on `S` cannot exceed `borderRank n p₀ S`. -/
theorem border_reduced_form_necessity {n K : ℕ} (p₀ : Fin K → ℚ)
    (hp : ∀ v, 0 ≤ p₀ v) (hsum : ∑ v : Fin K, p₀ v = 1)
    (φ : (Fin n → Fin K) → Fin n → ℚ)
    (hnn : ∀ θ i, 0 ≤ φ θ i) (hsub : ∀ θ, ∑ i : Fin n, φ θ i ≤ 1)
    (S : Finset (Fin K)) :
    ∑ v ∈ S, reducedFormMass p₀ φ v ≤ borderRank n p₀ S := by
  have hrew :
      ∑ v ∈ S, reducedFormMass p₀ φ v =
        ∑ θ : Fin n → Fin K, iidPrior n p₀ θ * ∑ i ∈ Finset.univ.filter (fun i => θ i ∈ S), φ θ i := by
    unfold reducedFormMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun i : Fin n => θ i ∈ S))
      (t := S) (g := θ) (f := fun i => φ θ i) (fun i hi => (Finset.mem_filter.mp hi).2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hv, h⟩, fun h => h.2⟩
  rw [hrew]
  have hle :
      ∑ θ : Fin n → Fin K, iidPrior n p₀ θ *
        ∑ i ∈ Finset.univ.filter (fun i => θ i ∈ S), φ θ i ≤
      ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Fin K => ∃ i, θ i ∈ S), iidPrior n p₀ θ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun θ : Fin n → Fin K => ∃ i, θ i ∈ S)]
    have hzero :
        ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Fin K => ¬ ∃ i, θ i ∈ S),
          iidPrior n p₀ θ * ∑ i ∈ Finset.univ.filter (fun i => θ i ∈ S), φ θ i = 0 := by
      refine Finset.sum_eq_zero fun θ hθ => ?_
      have hno : ∀ i, θ i ∉ S := by
        simpa using (Finset.mem_filter.mp hθ).2
      have hemp : Finset.univ.filter (fun i : Fin n => θ i ∈ S) = ∅ := by
        ext i; simp [hno i]
      simp [hemp]
    rw [hzero, add_zero]
    refine Finset.sum_le_sum fun θ _ => ?_
    have hinner : ∑ i ∈ Finset.univ.filter (fun i => θ i ∈ S), φ θ i ≤ 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => hnn θ i) (hsub θ)
    exact mul_le_of_le_one_right (iidPrior_nonneg n K p₀ hp θ) hinner
  have hprob :
      ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Fin K => ∃ i, θ i ∈ S), iidPrior n p₀ θ =
        borderRank n p₀ S := by
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun θ : Fin n → Fin K => ∃ i, θ i ∈ S) (fun θ => iidPrior n p₀ θ)
    have htot := iidPrior_sum_eq_one n K p₀ hsum
    have hnone :
        ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Fin K => ¬ ∃ i, θ i ∈ S), iidPrior n p₀ θ =
          (1 - ∑ v ∈ S, p₀ v) ^ n := by
      rw [← iidPrior_prob_none_in n K p₀ hsum S]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext θ
      simp
    unfold borderRank
    linarith
  linarith

/-- Elementary concavity of `g(x) = 1 - (1 - x)^n` on `[0, 1]` over `ℚ`:
equivalently, convexity of `t ↦ t^n` on `[0, 1]`. -/
theorem pow_convex_on_nonneg (n : ℕ) {a b α : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((1 - α) * a + α * b) ^ n ≤ (1 - α) * a ^ n + α * b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      have h1 : 0 ≤ 1 - α := by linarith
      have hcomb : 0 ≤ (1 - α) * a + α * b := by nlinarith
      have hstep : ((1 - α) * a + α * b) ^ (k + 1) ≤
          ((1 - α) * a + α * b) * ((1 - α) * a ^ k + α * b ^ k) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ih hcomb
      have hdiff :
          ((1 - α) * a ^ (k + 1) + α * b ^ (k + 1)) -
            ((1 - α) * a + α * b) * ((1 - α) * a ^ k + α * b ^ k) =
          α * (1 - α) * (a - b) * (a ^ k - b ^ k) := by
        rw [pow_succ', pow_succ']
        ring
      have hmon : 0 ≤ (a - b) * (a ^ k - b ^ k) := by
        rcases le_total a b with hab | hba
        · have hp : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha hab k
          nlinarith
        · have hp : b ^ k ≤ a ^ k := pow_le_pow_left₀ hb hba k
          nlinarith
      have hprod : 0 ≤ α * (1 - α) * (a - b) * (a ^ k - b ^ k) := by
        have hαp : 0 ≤ α * (1 - α) := mul_nonneg hα0 h1
        have := mul_nonneg hαp hmon
        linarith
      linarith

/-- Concavity of `t ↦ 1 - (1 - t)^n` on `[0, 1]` over `ℚ`. -/
theorem borderPoly_concave (n : ℕ) {x y α : ℚ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (_hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) * (1 - (1 - x) ^ n) + α * (1 - (1 - y) ^ n) ≤
      1 - (1 - ((1 - α) * x + α * y)) ^ n := by
  have hrew : 1 - ((1 - α) * x + α * y) = (1 - α) * (1 - x) + α * (1 - y) := by ring
  rw [hrew]
  have hcv := pow_convex_on_nonneg n (a := 1 - x) (b := 1 - y) (by linarith) (by linarith) hα0 hα1
  linarith

/-- **Submodularity of Border's Rank Function (`borderRank_submodular`):**
`borderRank n p₀ (S ∪ T) + borderRank n p₀ (S ∩ T) ≤ borderRank n p₀ S + borderRank n p₀ T`. -/
theorem borderRank_submodular (n K : ℕ) (p₀ : Fin K → ℚ)
    (hp : ∀ v, 0 ≤ p₀ v) (hsum : ∑ v : Fin K, p₀ v = 1)
    (S T : Finset (Fin K)) :
    borderRank n p₀ (S ∪ T) + borderRank n p₀ (S ∩ T) ≤
      borderRank n p₀ S + borderRank n p₀ T := by
  unfold borderRank
  set a := ∑ v ∈ S ∩ T, p₀ v
  set b := ∑ v ∈ S \ T, p₀ v
  set c := ∑ v ∈ T \ S, p₀ v
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun v _ => hp v
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun v _ => hp v
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun v _ => hp v
  have hS : ∑ v ∈ S, p₀ v = a + b := by
    have hdisj : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
    have hunion : (S \ T) ∪ (S ∩ T) = S := Finset.sdiff_union_inter S T
    rw [← hunion, Finset.sum_union hdisj, add_comm]
  have hT : ∑ v ∈ T, p₀ v = a + c := by
    have hdisj : Disjoint (T \ S) (T ∩ S) := Finset.disjoint_sdiff_inter T S
    have hunion : (T \ S) ∪ (T ∩ S) = T := Finset.sdiff_union_inter T S
    rw [← hunion, Finset.sum_union hdisj, Finset.inter_comm, add_comm]
  have hU : ∑ v ∈ S ∪ T, p₀ v = a + b + c := by
    have hdisj : Disjoint S (T \ S) := disjoint_sdiff_self_right
    have hunion : S ∪ (T \ S) = S ∪ T := Finset.union_sdiff_self_eq_union
    rw [← hunion, Finset.sum_union hdisj, hS]
  have hU_le : a + b + c ≤ 1 := by
    rw [← hU, ← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hp v
  rw [hU, hS, hT]
  -- Reduce to `(1 - (a+b))^n + (1 - (a+c))^n ≤ (1 - a)^n + (1 - (a+b+c))^n`.
  by_cases hbc : b + c = 0
  · have hb : b = 0 := by linarith
    have hc : c = 0 := by linarith
    simp [hb, hc]
  · have hbc_pos : 0 < b + c := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
    set α := b / (b + c)
    have hα0 : 0 ≤ α := div_nonneg hb0 hbc_pos.le
    have hα1 : α ≤ 1 := (div_le_one hbc_pos).mpr (by linarith)
    have h1 : (1 - α) * (1 - a) + α * (1 - (a + b + c)) = 1 - (a + b) := by
      dsimp only [α]; field_simp [hbc]; ring
    have h2 : α * (1 - a) + (1 - α) * (1 - (a + b + c)) = 1 - (a + c) := by
      dsimp only [α]; field_simp [hbc]; ring
    have hc1 := pow_convex_on_nonneg n (a := 1 - a) (b := 1 - (a + b + c))
      (by linarith) (by linarith) hα0 hα1
    have hc2 := pow_convex_on_nonneg n (a := 1 - (a + b + c)) (b := 1 - a)
      (by linarith) (by linarith) hα0 hα1
    rw [h1] at hc1
    have h2' : (1 - α) * (1 - (a + b + c)) + α * (1 - a) = 1 - (a + c) := by linarith
    rw [h2'] at hc2
    linarith

/-- Symmetric uniform tie-breaking allocation rule targeting type subset `S`: distributes
probability `1` uniformly among all actions `i` with `θ i ∈ S` (and abstains if none exist). -/
def subsetPriorityRule {n K : ℕ} (S : Finset (Fin K)) :
    (Fin n → Fin K) → Fin n → ℚ :=
  fun θ i =>
    let hits := Finset.univ.filter (fun j : Fin n => θ j ∈ S)
    if θ i ∈ S then 1 / (hits.card : ℚ) else 0

/-- **Exact Border-Rank Realization (`priorityRule_achieves_border_rank`):**
For every `S : Finset (Fin K)`, `subsetPriorityRule S` is a valid non-negative sub-allocation
whose reduced-form mass on `S` equals `borderRank n p₀ S` identically. -/
theorem priorityRule_achieves_border_rank {n K : ℕ} (p₀ : Fin K → ℚ)
    (_hp : ∀ v, 0 ≤ p₀ v) (hsum : ∑ v : Fin K, p₀ v = 1) (S : Finset (Fin K)) :
    (∀ θ i, 0 ≤ subsetPriorityRule (n := n) S θ i) ∧
    (∀ θ, ∑ i : Fin n, subsetPriorityRule (n := n) S θ i ≤ 1) ∧
    ∑ v ∈ S, reducedFormMass p₀ (subsetPriorityRule (n := n) S) v = borderRank n p₀ S := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ i
    unfold subsetPriorityRule
    split_ifs <;> positivity
  · intro θ
    unfold subsetPriorityRule
    by_cases hne : (Finset.univ.filter (fun j : Fin n => θ j ∈ S)).Nonempty
    · have hpos : (0 : ℚ) < ((Finset.univ.filter (fun j : Fin n => θ j ∈ S)).card : ℚ) := by
        exact_mod_cast Finset.Nonempty.card_pos hne
      have hcard_ne : ((Finset.univ.filter (fun j : Fin n => θ j ∈ S)).card : ℚ) ≠ 0 :=
        ne_of_gt hpos
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, hcard_ne]
    · have hemp : Finset.univ.filter (fun j : Fin n => θ j ∈ S) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      have hno : ∀ i : Fin n, θ i ∉ S := fun i hi => by
        have : i ∈ Finset.univ.filter (fun j : Fin n => θ j ∈ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hemp] at this
        exact Finset.notMem_empty i this
      simp [hno]
  · have hrew :
        ∑ v ∈ S, reducedFormMass p₀ (subsetPriorityRule (n := n) S) v =
          ∑ θ : Fin n → Fin K, iidPrior n p₀ θ *
            ∑ i ∈ Finset.univ.filter (fun i => θ i ∈ S), subsetPriorityRule (n := n) S θ i := by
      unfold reducedFormMass
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun i : Fin n => θ i ∈ S)) (t := S) (g := θ)
        (f := fun i => subsetPriorityRule (n := n) S θ i)
        (fun i hi => (Finset.mem_filter.mp hi).2)
      rw [← hfib]
      refine Finset.sum_congr rfl fun v hv => Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h ▸ hv, h⟩, fun h => h.2⟩
    rw [hrew]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun θ : Fin n → Fin K => ∃ i, θ i ∈ S)]
    have hzero :
        ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Fin K => ¬ ∃ i, θ i ∈ S),
          iidPrior n p₀ θ *
            ∑ i ∈ Finset.univ.filter (fun i => θ i ∈ S), subsetPriorityRule (n := n) S θ i = 0 := by
      refine Finset.sum_eq_zero fun θ hθ => ?_
      have hno : ∀ i, θ i ∉ S := by simpa using (Finset.mem_filter.mp hθ).2
      have hemp : Finset.univ.filter (fun i : Fin n => θ i ∈ S) = ∅ := by ext i; simp [hno i]
      simp [hemp]
    have hone :
        ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Fin K => ∃ i, θ i ∈ S),
          iidPrior n p₀ θ *
            ∑ i ∈ Finset.univ.filter (fun i => θ i ∈ S), subsetPriorityRule (n := n) S θ i =
        ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Fin K => ∃ i, θ i ∈ S), iidPrior n p₀ θ := by
      refine Finset.sum_congr rfl fun θ hθ => ?_
      obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hθ).2
      have hne : (Finset.univ.filter (fun j : Fin n => θ j ∈ S)).Nonempty :=
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
      have hcard_ne : ((Finset.univ.filter (fun j : Fin n => θ j ∈ S)).card : ℚ) ≠ 0 := by
        exact ne_of_gt (by exact_mod_cast Finset.Nonempty.card_pos hne)
      have hsum1 :
          ∑ i ∈ Finset.univ.filter (fun i => θ i ∈ S), subsetPriorityRule (n := n) S θ i = 1 := by
        have : ∑ i ∈ Finset.univ.filter (fun i => θ i ∈ S), subsetPriorityRule (n := n) S θ i =
            ∑ i ∈ Finset.univ.filter (fun i => θ i ∈ S),
              (1 / ((Finset.univ.filter (fun j : Fin n => θ j ∈ S)).card : ℚ)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          unfold subsetPriorityRule
          simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
        rw [this, Finset.sum_const, nsmul_eq_mul]
        field_simp [hcard_ne]
      rw [hsum1, mul_one]
    rw [hzero, add_zero, hone]
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun θ : Fin n → Fin K => ∃ i, θ i ∈ S) (fun θ => iidPrior n p₀ θ)
    have htot := iidPrior_sum_eq_one n K p₀ hsum
    have hnone :
        ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Fin K => ¬ ∃ i, θ i ∈ S), iidPrior n p₀ θ =
          (1 - ∑ v ∈ S, p₀ v) ^ n := by
      rw [← iidPrior_prob_none_in n K p₀ hsum S]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext θ; simp
    unfold borderRank
    linarith

/-- Prefix set `{v : Fin K | v.val < k}` for `0 ≤ k ≤ K`. -/
def typePrefix (K k : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun v : Fin K => v.val < k)

/-- **Border Prefix-Sorting Separation Theorem (`border_prefix_suffices_for_all_subsets`):**
When interim allocation probabilities `q : Fin K → ℚ` are sorted in non-increasing order
(`i ≤ j → q j ≤ q i`), verifying Border's inequality on ONLY the `K + 1` nested prefix sets
`typePrefix K k` (`k ≤ K`) implies Border's inequality for ALL `2^K` subsets `S : Finset (Fin K)`.
This is the exact exponential-to-polynomial LP reduction proving i.i.d. persuasion lies in `P`. -/
theorem border_prefix_suffices_for_all_subsets {n K : ℕ} (p₀ : Fin K → ℚ)
    (hp : ∀ v, 0 ≤ p₀ v) (hsum : ∑ v : Fin K, p₀ v = 1)
    (q : Fin K → ℚ) (hanti : ∀ i j : Fin K, i ≤ j → q j ≤ q i)
    (hpref : ∀ k : ℕ, k ≤ K →
      ∑ v ∈ typePrefix K k, p₀ v * q v ≤ borderRank n p₀ (typePrefix K k))
    (S : Finset (Fin K)) :
    ∑ v ∈ S, p₀ v * q v ≤ borderRank n p₀ S := by
  set P := ∑ v ∈ S, p₀ v
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun v _ => hp v
  have hP1 : P ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hp v
  -- Monotonicity of prefix probabilities `prefProb k`.
  let prefProb : ℕ → ℚ := fun k => ∑ v ∈ typePrefix K k, p₀ v
  have hpref0 : prefProb 0 = 0 := by
    simp [prefProb, typePrefix]
  have hprefK : prefProb K = 1 := by
    have heq : typePrefix K K = Finset.univ := by
      ext v; simp [typePrefix]
    simp [prefProb, heq, hsum]
  have hpref_step : ∀ k : ℕ, (hk : k < K) →
      typePrefix K (k + 1) = insert ⟨k, hk⟩ (typePrefix K k) ∧
      ⟨k, hk⟩ ∉ typePrefix K k := by
    intro k hk
    refine ⟨?_, ?_⟩
    · ext v
      simp only [typePrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    · simp [typePrefix]
  -- Locate `k < K` with `prefProb k ≤ P ≤ prefProb (k + 1)` (or `K = 0`).
  by_cases hK : K = 0
  · subst hK
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp [borderRank]
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK
    have hex : ∃ k : ℕ, ∃ hk : k < K, prefProb k ≤ P ∧ P ≤ prefProb (k + 1) := by
      have hind : ∀ m : ℕ, m ≤ K → P ≤ prefProb m →
          P = 0 ∨ ∃ k : ℕ, ∃ hk : k < K, prefProb k ≤ P ∧ P ≤ prefProb (k + 1) := by
        intro m
        induction m with
        | zero =>
            intro _ hle
            left
            exact le_antisymm (by linarith [hpref0]) hP0
        | succ r ih =>
            intro hr hle
            by_cases hle' : P ≤ prefProb r
            · exact ih (Nat.le_of_succ_le hr) hle'
            · right
              push Not at hle'
              exact ⟨r, Nat.lt_of_succ_le hr, hle'.le, hle⟩
      rcases hind K le_rfl (by linarith [hprefK]) with h0 | hres
      · refine ⟨0, hKpos, by linarith [hpref0], ?_⟩
        rw [h0]
        exact Finset.sum_nonneg fun v _ => hp v
      · exact hres
    rcases hex with ⟨k, hk, hlo, hhi⟩
    set vk : Fin K := ⟨k, hk⟩
    have hst := hpref_step k hk
    have hpk_step : prefProb (k + 1) = prefProb k + p₀ vk := by
      dsimp only [prefProb]
      rw [hst.1, Finset.sum_insert hst.2, add_comm]
    have hqk_step :
        ∑ v ∈ typePrefix K (k + 1), p₀ v * q v =
          (∑ v ∈ typePrefix K k, p₀ v * q v) + p₀ vk * q vk := by
      rw [hst.1, Finset.sum_insert hst.2, add_comm]
    -- Key rearrangement: `∑_{v ∈ S} p₀ v * (q v - q vk) ≤ ∑_{v ∈ typePrefix K k} p₀ v * (q v - q vk)`.
    have hshift :
        ∑ v ∈ S, p₀ v * (q v - q vk) ≤ ∑ v ∈ typePrefix K k, p₀ v * (q v - q vk) := by
      have h1 :
          ∑ v ∈ S, p₀ v * (q v - q vk) =
            (∑ v ∈ S ∩ typePrefix K k, p₀ v * (q v - q vk)) +
            (∑ v ∈ S \ typePrefix K k, p₀ v * (q v - q vk)) := by
        have hdisj : Disjoint (S \ typePrefix K k) (S ∩ typePrefix K k) :=
          Finset.disjoint_sdiff_inter S (typePrefix K k)
        have hu : (S \ typePrefix K k) ∪ (S ∩ typePrefix K k) = S :=
          Finset.sdiff_union_inter S (typePrefix K k)
        conv_lhs => rw [← hu]
        rw [Finset.sum_union hdisj, add_comm]
      have h2 :
          ∑ v ∈ typePrefix K k, p₀ v * (q v - q vk) =
            (∑ v ∈ S ∩ typePrefix K k, p₀ v * (q v - q vk)) +
            (∑ v ∈ typePrefix K k \ S, p₀ v * (q v - q vk)) := by
        have hdisj : Disjoint (typePrefix K k \ S) (typePrefix K k ∩ S) :=
          Finset.disjoint_sdiff_inter (typePrefix K k) S
        have hu : (typePrefix K k \ S) ∪ (typePrefix K k ∩ S) = typePrefix K k :=
          Finset.sdiff_union_inter (typePrefix K k) S
        conv_lhs => rw [← hu]
        rw [Finset.sum_union hdisj, Finset.inter_comm, add_comm]
      have hneg : ∑ v ∈ S \ typePrefix K k, p₀ v * (q v - q vk) ≤ 0 := by
        refine Finset.sum_nonpos fun v hv => ?_
        have hnot : v ∉ typePrefix K k := (Finset.mem_sdiff.mp hv).2
        have hge : vk ≤ v := by
          simp only [typePrefix, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact hnot
        have hqle : q v ≤ q vk := hanti vk v hge
        exact mul_nonpos_of_nonneg_of_nonpos (hp v) (by linarith)
      have hpos : 0 ≤ ∑ v ∈ typePrefix K k \ S, p₀ v * (q v - q vk) := by
        refine Finset.sum_nonneg fun v hv => ?_
        have hmem : v ∈ typePrefix K k := (Finset.mem_sdiff.mp hv).1
        have hle : v ≤ vk := by
          simp only [typePrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact Nat.le_of_lt hmem
        have hqge : q vk ≤ q v := hanti v vk hle
        exact mul_nonneg (hp v) (by linarith)
      linarith
    have hlin :
        ∑ v ∈ S, p₀ v * q v ≤
          (∑ v ∈ typePrefix K k, p₀ v * q v) + (P - prefProb k) * q vk := by
      have hS_exp : ∑ v ∈ S, p₀ v * (q v - q vk) = (∑ v ∈ S, p₀ v * q v) - P * q vk := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P]
      have hP_exp : ∑ v ∈ typePrefix K k, p₀ v * (q v - q vk) =
          (∑ v ∈ typePrefix K k, p₀ v * q v) - prefProb k * q vk := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, prefProb]
      linarith
    -- Interpolate between `typePrefix K k` and `typePrefix K (k + 1)` using concavity of `borderRank`.
    by_cases hpvk : p₀ vk = 0
    · have hPeq : P = prefProb k := by linarith
      have hrank : borderRank n p₀ S = borderRank n p₀ (typePrefix K k) := by
        unfold borderRank; rw [show ∑ v ∈ S, p₀ v = P from rfl, hPeq]
      rw [hrank]
      have hpref_k := hpref k (Nat.le_of_lt hk)
      have hdiff0 : (P - prefProb k) * q vk = 0 := by rw [hPeq, sub_self, zero_mul]
      linarith
    · have hpvk_pos : 0 < p₀ vk := lt_of_le_of_ne (hp vk) (Ne.symm hpvk)
      set α := (P - prefProb k) / p₀ vk
      have hα0 : 0 ≤ α := div_nonneg (by linarith) hpvk_pos.le
      have hα1 : α ≤ 1 := (div_le_one hpvk_pos).mpr (by linarith)
      have hP_comb : P = (1 - α) * prefProb k + α * prefProb (k + 1) := by
        dsimp only [α]; rw [hpk_step]; field_simp [hpvk]; ring
      have hpref_k0 : 0 ≤ prefProb k := Finset.sum_nonneg fun v _ => hp v
      have hpref_k1 : prefProb k ≤ 1 := by
        rw [← hsum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun v _ _ => hp v
      have hpref_k1_0 : 0 ≤ prefProb (k + 1) := Finset.sum_nonneg fun v _ => hp v
      have hpref_k1_1 : prefProb (k + 1) ≤ 1 := by
        rw [← hsum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun v _ _ => hp v
      have hconc := borderPoly_concave n hpref_k0 hpref_k1 hpref_k1_0 hpref_k1_1 hα0 hα1
      have hfk := hpref k (Nat.le_of_lt hk)
      have hfk1 := hpref (k + 1) hk
      have hval_comb :
          (∑ v ∈ typePrefix K k, p₀ v * q v) + (P - prefProb k) * q vk =
            (1 - α) * (∑ v ∈ typePrefix K k, p₀ v * q v) +
            α * (∑ v ∈ typePrefix K (k + 1), p₀ v * q v) := by
        rw [hqk_step]
        have hmul : α * p₀ vk = P - prefProb k := by
          dsimp only [α]; field_simp [hpvk]
        rw [← hmul]
        ring
      have hbd1 :
          (1 - α) * (∑ v ∈ typePrefix K k, p₀ v * q v) +
            α * (∑ v ∈ typePrefix K (k + 1), p₀ v * q v) ≤
          (1 - α) * borderRank n p₀ (typePrefix K k) +
            α * borderRank n p₀ (typePrefix K (k + 1)) := by
        have h1m : 0 ≤ 1 - α := by linarith
        exact add_le_add (mul_le_mul_of_nonneg_left hfk h1m) (mul_le_mul_of_nonneg_left hfk1 hα0)
      have hbd2 :
          (1 - α) * borderRank n p₀ (typePrefix K k) +
            α * borderRank n p₀ (typePrefix K (k + 1)) ≤ borderRank n p₀ S := by
        unfold borderRank
        rw [show ∑ v ∈ S, p₀ v = P from rfl, hP_comb]
        exact hconc
      linarith

/-! ## Section 3: Independent Non-Identical `#P`-Hardness & Exact `23/28` Witness -/

/-- Subset sum `∑_{i ∈ S} w i` of a subset `S : Finset (Fin n)`. -/
def subsetSum {n : ℕ} (w : Fin n → ℕ) (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, w i

/-- Exact `#SubsetSum` count: number of subsets `S ⊆ Fin n` with `subsetSum w S = T`. -/
def sharpSubsetSumCount {n : ℕ} (w : Fin n → ℕ) (T : ℕ) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin n) => subsetSum w S = T)).card

/-- Number of subsets `S ⊆ Fin n` with `subsetSum w S ≥ T`. -/
def tailCountGE {n : ℕ} (w : Fin n → ℕ) (T : ℕ) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin n) => T ≤ subsetSum w S)).card

/-- Total positive threshold surplus `∑_{S : w(S) ≥ T} (w(S) - T)`. -/
def tailSurplus {n : ℕ} (w : Fin n → ℕ) (T : ℕ) : ℕ :=
  ∑ S : Finset (Fin n), if T ≤ subsetSum w S then subsetSum w S - T else 0

/-- **Exact First-Difference Identity (`tailCountGE_eq_sub_tailSurplus`):**
`tailCountGE w (T + 1) + tailSurplus w (T + 1) = tailSurplus w T`. -/
theorem tailCountGE_eq_sub_tailSurplus {n : ℕ} (w : Fin n → ℕ) (T : ℕ) :
    tailCountGE w (T + 1) + tailSurplus w (T + 1) = tailSurplus w T := by
  unfold tailCountGE tailSurplus
  have hcard :
      (Finset.univ.filter (fun S : Finset (Fin n) => T + 1 ≤ subsetSum w S)).card =
        ∑ S : Finset (Fin n), if T + 1 ≤ subsetSum w S then 1 else 0 := by
    simp [Finset.sum_boole]
  rw [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h1 : T + 1 ≤ subsetSum w S
  · have h0 : T ≤ subsetSum w S := Nat.le_of_succ_le h1
    simp only [h1, h0, ↓reduceIte]
    omega
  · by_cases h0 : T ≤ subsetSum w S
    · simp only [h1, h0, ↓reduceIte]
      omega
    · simp only [h1, h0, ↓reduceIte]

/-- **Exact Second-Difference `#SubsetSum` Recovery (`sharpSubsetSum_eq_second_diff_tailSurplus`):**
For every `w : Fin n → ℕ` and `1 ≤ T`,
`sharpSubsetSumCount w T + 2 * tailSurplus w T = tailSurplus w (T - 1) + tailSurplus w (T + 1)`.
Thus computing `tailSurplus w T` at three consecutive thresholds recovers `#SubsetSum(w, T)`. -/
theorem sharpSubsetSum_eq_second_diff_tailSurplus {n : ℕ} (w : Fin n → ℕ)
    {T : ℕ} (hT : 1 ≤ T) :
    sharpSubsetSumCount w T + 2 * tailSurplus w T =
      tailSurplus w (T - 1) + tailSurplus w (T + 1) := by
  have hpart : sharpSubsetSumCount w T + tailCountGE w (T + 1) = tailCountGE w T := by
    unfold sharpSubsetSumCount tailCountGE
    have hdisj : Disjoint
        (Finset.univ.filter (fun S : Finset (Fin n) => subsetSum w S = T))
        (Finset.univ.filter (fun S : Finset (Fin n) => T + 1 ≤ subsetSum w S)) := by
      rw [Finset.disjoint_filter]
      intro S _ heq hge
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext S
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hd1 := tailCountGE_eq_sub_tailSurplus w (T - 1)
  have hsub : T - 1 + 1 = T := Nat.sub_add_cancel hT
  rw [hsub] at hd1
  have hd2 := tailCountGE_eq_sub_tailSurplus w T
  omega

/-- Subset sum evaluated on a Boolean coordinate vector `θ : Fin n → Bool`. -/
def vecSum {n : ℕ} (w : Fin n → ℕ) (θ : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if θ i then w i else 0

/-- Equivalence between `Fin n → Bool` and `Finset (Fin n)` preserving subset sums. -/
def boolToFinset {n : ℕ} (θ : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => θ i = true)

/-- Bijection between Boolean vectors `Fin n → Bool` and subsets `Finset (Fin n)`. -/
def boolEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := boolToFinset
  invFun := fun S i => decide (i ∈ S)
  left_inv := fun θ => by
    funext i
    simp [boolToFinset]
  right_inv := fun S => by
    ext i
    simp [boolToFinset]

/-- `vecSum w θ` agrees with `subsetSum w (boolToFinset θ)`. -/
theorem vecSum_eq_subsetSum {n : ℕ} (w : Fin n → ℕ) (θ : Fin n → Bool) :
    vecSum w θ = subsetSum w (boolToFinset θ) := by
  unfold vecSum subsetSum boolToFinset
  rw [Finset.sum_filter]

/-- Canonical `Dughmi–Xu '16/'19` witness weights `w = (2, 3, 5, 7)`. -/
def dxWeights : Fin 4 → ℕ := ![2, 3, 5, 7]

/-- Uniform `4`-coordinate independent non-identical binary-action persuasion instance with
weights `w = (2, 3, 5, 7)` and threshold `T = 10`. -/
def dxWitnessInstance : BinaryActionInstance (Fin 4 → Bool) where
  prior := fun _ => (1 : ℚ) / 16
  prior_nonneg := fun _ => by norm_num
  prior_sum := by
    have hc : Fintype.card (Fin 4 → Bool) = 16 := by decide
    simp [Finset.sum_const, hc]
  payoff := fun θ => (vecSum dxWeights θ : ℚ) - 10

/-- Optimal primal signaling scheme for `dxWitnessInstance`: recommends `true` with probability `1`
whenever `vecSum ≥ 5`, with probability `1/7` when `vecSum = 3`, and `0` otherwise. -/
def dxOptScheme (θ : Fin 4 → Bool) : ℚ :=
  let s := vecSum dxWeights θ
  if 5 ≤ s then 1 else if s = 3 then (1 : ℚ) / 7 else 0

/-- Sum expansion over `Fin 4 → Bool` into `Bool × Bool × Bool × Bool` for fast rational checks. -/
theorem sum_fin4_bool (f : (Fin 4 → Bool) → ℚ) :
    ∑ θ : Fin 4 → Bool, f θ =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        f ![b0, b1, b2, b3] := by
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      invFun := fun θ => (θ 0, θ 1, θ 2, θ 3)
      left_inv := fun ⟨b0, b1, b2, b3⟩ => by simp
      right_inv := fun θ => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- **Exact `w = (2, 3, 5, 7)` `#SubsetSum` Optimal Persuasion Mass `23 / 28`
(`dx_witness_exact_23_28`):**
On the `4`-coordinate independent non-identical product instance `w = (2, 3, 5, 7), T = 10`:
1. `sharpSubsetSumCount dxWeights 10 = 2`, `tailCountGE dxWeights 10 = 7`, and
   `tailSurplus dxWeights 10 = 20`.
2. `dxOptScheme` is obedient and achieves sender utility **exactly `23 / 28`**.
3. The dual multiplier `λ* = 1 / 7` proves **every** obedient scheme achieves `≤ 23 / 28`. -/
theorem dx_witness_exact_23_28 :
    sharpSubsetSumCount dxWeights 10 = 2 ∧
    tailCountGE dxWeights 10 = 7 ∧
    tailSurplus dxWeights 10 = 20 ∧
    IsBinaryObedient dxWitnessInstance dxOptScheme ∧
    binaryUtil dxWitnessInstance dxOptScheme = 23 / 28 ∧
    binaryDualObj dxWitnessInstance (1 / 7) = 23 / 28 ∧
    (∀ ψ, IsBinaryObedient dxWitnessInstance ψ → binaryUtil dxWitnessInstance ψ ≤ 23 / 28) := by
  have hc1 : sharpSubsetSumCount dxWeights 10 = 2 := by decide
  have hc2 : tailCountGE dxWeights 10 = 7 := by decide
  have hc3 : tailSurplus dxWeights 10 = 20 := by decide
  have h0 : ∀ θ, 0 ≤ dxOptScheme θ := fun θ => by
    unfold dxOptScheme; dsimp only; split_ifs <;> norm_num
  have h1 : ∀ θ, dxOptScheme θ ≤ 1 := fun θ => by
    unfold dxOptScheme; dsimp only; split_ifs <;> norm_num
  have hic_eq : ∑ θ : Fin 4 → Bool,
      dxWitnessInstance.prior θ * dxOptScheme θ * dxWitnessInstance.payoff θ = 0 := by
    rw [sum_fin4_bool]
    simp only [Fintype.sum_bool, dxWitnessInstance, dxOptScheme, vecSum, dxWeights,
      Fin.sum_univ_four]
    norm_num
  have hobed : IsBinaryObedient dxWitnessInstance dxOptScheme :=
    ⟨h0, h1, by linarith⟩
  have hutil : binaryUtil dxWitnessInstance dxOptScheme = 23 / 28 := by
    unfold binaryUtil
    rw [sum_fin4_bool]
    simp only [Fintype.sum_bool, dxWitnessInstance, dxOptScheme, vecSum, dxWeights,
      Fin.sum_univ_four]
    norm_num
  have hdual : binaryDualObj dxWitnessInstance (1 / 7) = 23 / 28 := by
    unfold binaryDualObj
    rw [sum_fin4_bool]
    simp only [Fintype.sum_bool, dxWitnessInstance, vecSum, dxWeights, Fin.sum_univ_four]
    norm_num
  refine ⟨hc1, hc2, hc3, hobed, hutil, hdual, fun ψ hψ => ?_⟩
  rw [← hdual]
  exact binary_dual_upper_bound dxWitnessInstance (by norm_num) hψ

/-- Scaling factor `α(w) = 1 / (4 * (∑ w_i + 1))` for the `(n + 1)`-coordinate independent
non-identical product `#SubsetSum` reduction. -/
def reductionAlpha {n : ℕ} (w : Fin n → ℕ) : ℚ :=
  1 / (4 * ((∑ i : Fin n, w i : ℕ) + 1 : ℚ))

/-- Positive expected payoff of the `y = true` branch in the `(n + 1)`-coordinate reduction. -/
def reductionPosSlope {n : ℕ} (w : Fin n → ℕ) (T : ℕ) : ℚ :=
  1 + reductionAlpha w * (((∑ i : Fin n, w i : ℕ) : ℚ) / 2 - (T : ℚ))

/-- The `(n + 1)`-coordinate independent non-identical product persuasion instance
`reductionInstance w T p` encoding `tailSurplus w T` via `p ∈ [0, 1)`. -/
def reductionInstance {n : ℕ} (w : Fin n → ℕ) (T : ℕ) (p : ℚ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : BinaryActionInstance ((Fin n → Bool) × Bool) where
  prior := fun s => (if s.2 then p else 1 - p) / ((2 ^ n : ℕ) : ℚ)
  prior_nonneg := fun s => by
    have h2 : (0 : ℚ) < ((2 ^ n : ℕ) : ℚ) := by positivity
    split_ifs <;> exact div_nonneg (by linarith) h2.le
  prior_sum := by
    rw [Fintype.sum_prod_type]
    have h2 : ((2 ^ n : ℕ) : ℚ) ≠ 0 := by positivity
    have hc : (Fintype.card (Fin n → Bool) : ℚ) = ((2 ^ n : ℕ) : ℚ) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hinner : ∀ _θ : Fin n → Bool,
        ∑ y : Bool, (if y then p else 1 - p) / ((2 ^ n : ℕ) : ℚ) = 1 / ((2 ^ n : ℕ) : ℚ) := by
      intro _θ
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      field_simp [h2]
      ring
    trans (∑ _θ : Fin n → Bool, (1 : ℚ) / ((2 ^ n : ℕ) : ℚ))
    · exact Finset.sum_congr rfl fun θ _ => hinner θ
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
      field_simp [h2]
  payoff := fun s =>
    reductionAlpha w * ((vecSum w s.1 : ℚ) - (T : ℚ)) + (if s.2 then 1 else -1)

/-- Positivity of `reductionAlpha w`. -/
theorem reductionAlpha_pos {n : ℕ} (w : Fin n → ℕ) : 0 < reductionAlpha w := by
  unfold reductionAlpha
  positivity

/-- Uniform bound `|α(w) * (s - T)| ≤ 1/4` whenever `s ≤ ∑ w_i` and `T ≤ ∑ w_i`. -/
theorem reductionAlpha_abs_le_quarter {n : ℕ} (w : Fin n → ℕ) {T s : ℕ}
    (hs : s ≤ ∑ i : Fin n, w i) (hT : T ≤ ∑ i : Fin n, w i) :
    -(1 / 4 : ℚ) ≤ reductionAlpha w * ((s : ℚ) - (T : ℚ)) ∧
      reductionAlpha w * ((s : ℚ) - (T : ℚ)) ≤ 1 / 4 := by
  set M : ℚ := ((∑ i : Fin n, w i : ℕ) : ℚ)
  have hM0 : 0 ≤ M := by positivity
  have hden : 0 < 4 * (M + 1) := by linarith
  have hsM : (s : ℚ) ≤ M := Nat.cast_le.mpr hs
  have hTM : (T : ℚ) ≤ M := Nat.cast_le.mpr hT
  have hs0 : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
  have hT0 : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
  have hrew : reductionAlpha w * ((s : ℚ) - (T : ℚ)) = ((s : ℚ) - (T : ℚ)) / (4 * (M + 1)) := by
    unfold reductionAlpha; ring
  rw [hrew]
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith
  · rw [div_le_iff₀ hden]
    nlinarith

/-- Average of `vecSum w θ` over uniform `θ : Fin n → Bool` is `(∑ w_i) / 2`. -/
theorem sum_vecSum_eq_half {n : ℕ} (w : Fin n → ℕ) :
    (∑ θ : Fin n → Bool, (vecSum w θ : ℚ)) / ((2 ^ n : ℕ) : ℚ) =
      ((∑ i : Fin n, w i : ℕ) : ℚ) / 2 := by
  have h2 : ((2 ^ n : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff h2 (by norm_num)]
  have hpair :
      2 * ∑ θ : Fin n → Bool, (vecSum w θ : ℚ) =
        ∑ θ : Fin n → Bool, ((vecSum w θ : ℚ) + (vecSum w (fun i => !θ i) : ℚ)) := by
    rw [Finset.sum_add_distrib]
    have hflip :
        ∑ θ : Fin n → Bool, (vecSum w (fun i => !θ i) : ℚ) =
          ∑ θ : Fin n → Bool, (vecSum w θ : ℚ) := by
      let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun θ i => !θ i
          invFun := fun θ i => !θ i
          left_inv := fun θ => by funext i; simp
          right_inv := fun θ => by funext i; simp }
      exact Fintype.sum_equiv e _ _ fun θ => rfl
    rw [hflip]
    ring
  have hconst : ∀ θ : Fin n → Bool,
      (vecSum w θ : ℚ) + (vecSum w (fun i => !θ i) : ℚ) = ((∑ i : Fin n, w i : ℕ) : ℚ) := by
    intro θ
    unfold vecSum
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases θ i <;> simp
  have hc : (Fintype.card (Fin n → Bool) : ℚ) = ((2 ^ n : ℕ) : ℚ) := by simp
  rw [mul_comm, hpair]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  ring

/-- `reductionPosSlope w T ≥ 3 / 4 > 0` whenever `T ≤ ∑ i, w i`. -/
theorem reductionPosSlope_ge_three_quarters {n : ℕ} (w : Fin n → ℕ)
    {T : ℕ} (hT : T ≤ ∑ i : Fin n, w i) :
    (3 / 4 : ℚ) ≤ reductionPosSlope w T := by
  unfold reductionPosSlope reductionAlpha
  set M : ℚ := ((∑ i : Fin n, w i : ℕ) : ℚ)
  have hM0 : 0 ≤ M := by positivity
  have hTM : (T : ℚ) ≤ M := Nat.cast_le.mpr hT
  have hT0 : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
  have hden : 0 < 4 * (M + 1) := by linarith
  have hbd : -(1 / 4 : ℚ) ≤ (M / 2 - (T : ℚ)) / (4 * (M + 1)) := by
    rw [le_div_iff₀ hden]
    nlinarith
  have hrew : 1 / (4 * (M + 1)) * (M / 2 - (T : ℚ)) = (M / 2 - (T : ℚ)) / (4 * (M + 1)) := by
    ring
  linarith

/-- Sum of `max 0 (vecSum w θ - T)` over `θ : Fin n → Bool` equals `tailSurplus w T`. -/
theorem sum_max_vecSum_eq_tailSurplus {n : ℕ} (w : Fin n → ℕ) (T : ℕ) :
    ∑ θ : Fin n → Bool, max (0 : ℚ) ((vecSum w θ : ℚ) - (T : ℚ)) = (tailSurplus w T : ℚ) := by
  unfold tailSurplus
  push_cast
  refine Fintype.sum_equiv (boolEquivFinset n) _ _ fun θ => ?_
  change max (0 : ℚ) ((vecSum w θ : ℚ) - (T : ℚ)) =
    if T ≤ subsetSum w (boolToFinset θ) then ((subsetSum w (boolToFinset θ) - T : ℕ) : ℚ) else 0
  rw [vecSum_eq_subsetSum]
  by_cases h : T ≤ subsetSum w (boolToFinset θ)
  · simp only [h, ↓reduceIte, Nat.cast_sub h]
    rw [max_eq_right]
    have hq : (T : ℚ) ≤ (subsetSum w (boolToFinset θ) : ℚ) := Nat.cast_le.mpr h
    linarith
  · simp only [h, ↓reduceIte]
    rw [max_eq_left]
    push Not at h
    have hq : (subsetSum w (boolToFinset θ) : ℚ) < (T : ℚ) := Nat.cast_lt.mpr h
    linarith

/-- **Exact `#SubsetSum` Recovery via Independent Non-Identical Product Persuasion Envelope
(`sharpSubsetSum_via_product_persuasion_envelope`):**
For ANY weight vector `w : Fin n → ℕ` and threshold `T ≤ ∑ i, w i`, consider the `(n + 1)`-coordinate
independent non-identical product instance `reductionInstance w T p` (`p ∈ [0, 1)`):
1. (**Universal Envelope Upper Bound:**) For EVERY `p ∈ [0, 1)` and EVERY obedient scheme `φ`,
   `(binaryUtil (reductionInstance w T p) φ - p * (1 + reductionPosSlope w T)) / (1 - p) ≤
     reductionAlpha w * (tailSurplus w T : ℚ) / (2 ^ n : ℚ)`.
2. (**Exact Attainment:**) There exists an explicit rational `p* ∈ [0, 1)` and obedient scheme `φ*`
   attaining **exact equality** `= reductionAlpha w * (tailSurplus w T : ℚ) / (2 ^ n : ℚ)`.
Combined with `sharpSubsetSum_eq_second_diff_tailSurplus`, exact optimal persuasion over independent
non-identical product distributions computes `#SubsetSum(w, T)`. -/
theorem sharpSubsetSum_via_product_persuasion_envelope {n : ℕ} (w : Fin n → ℕ)
    {T : ℕ} (hT : T ≤ ∑ i : Fin n, w i) :
    (∀ (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p < 1) (φ : (Fin n → Bool) × Bool → ℚ),
      IsBinaryObedient (reductionInstance w T p hp0 hp1.le) φ →
      (binaryUtil (reductionInstance w T p hp0 hp1.le) φ -
        p * (1 + reductionPosSlope w T)) / (1 - p) ≤
        reductionAlpha w * (tailSurplus w T : ℚ) / ((2 ^ n : ℕ) : ℚ)) ∧
    (∃ (pStar : ℚ) (hp0 : 0 ≤ pStar) (hp1 : pStar < 1) (φStar : (Fin n → Bool) × Bool → ℚ),
      IsBinaryObedient (reductionInstance w T pStar hp0 hp1.le) φStar ∧
      (binaryUtil (reductionInstance w T pStar hp0 hp1.le) φStar -
        pStar * (1 + reductionPosSlope w T)) / (1 - pStar) =
        reductionAlpha w * (tailSurplus w T : ℚ) / ((2 ^ n : ℕ) : ℚ)) := by
  have hα_pos : 0 < reductionAlpha w := reductionAlpha_pos w
  have h2_pos : (0 : ℚ) < ((2 ^ n : ℕ) : ℚ) := by positivity
  have h2_ne : ((2 ^ n : ℕ) : ℚ) ≠ 0 := ne_of_gt h2_pos
  have hvec_le : ∀ θ : Fin n → Bool, vecSum w θ ≤ ∑ i : Fin n, w i := fun θ => by
    unfold vecSum
    refine Finset.sum_le_sum fun i _ => ?_
    cases θ i <;> simp
  have hAs_ge : (3 / 4 : ℚ) ≤ reductionPosSlope w T :=
    reductionPosSlope_ge_three_quarters w hT
  have hAs_pos : 0 < reductionPosSlope w T := by linarith
  -- Dual evaluation at `λ = 1` for any `p ∈ [0, 1)`.
  have hdual1 : ∀ (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      binaryDualObj (reductionInstance w T p hp0 hp1) 1 =
        p * (1 + reductionPosSlope w T) +
        (1 - p) * (reductionAlpha w * (tailSurplus w T : ℚ) / ((2 ^ n : ℕ) : ℚ)) := by
    intro p hp0 hp1
    unfold binaryDualObj reductionInstance
    rw [Fintype.sum_prod_type]
    have hsplit :
        ∑ θ : Fin n → Bool, ∑ y : Bool,
          ((if y then p else 1 - p) / ((2 ^ n : ℕ) : ℚ)) *
            max 0 (1 + 1 * (reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)) +
              (if y then 1 else -1))) =
        (∑ θ : Fin n → Bool, (p / ((2 ^ n : ℕ) : ℚ)) *
          (2 + reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)))) +
        (∑ θ : Fin n → Bool, ((1 - p) / ((2 ^ n : ℕ) : ℚ)) *
          max 0 (reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, one_mul]
      have hq := reductionAlpha_abs_le_quarter w (hvec_le θ) hT
      have hpos1 : 0 ≤ 1 + (reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)) + 1) := by linarith
      rw [max_eq_right hpos1]
      have hsimp : 1 + (reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)) + -1) =
          reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)) := by ring
      rw [hsimp]
      ring
    rw [hsplit]
    have hpart1 :
        ∑ θ : Fin n → Bool, (p / ((2 ^ n : ℕ) : ℚ)) *
          (2 + reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ))) =
        p * (1 + reductionPosSlope w T) := by
      rw [← Finset.mul_sum]
      have hc : (Fintype.card (Fin n → Bool) : ℚ) = ((2 ^ n : ℕ) : ℚ) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hsum_inner :
          ∑ θ : Fin n → Bool, (2 + reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ))) =
            ((2 ^ n : ℕ) : ℚ) * (1 + reductionPosSlope w T) := by
        calc
          ∑ θ : Fin n → Bool, (2 + reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)))
            = (∑ _θ : Fin n → Bool, (2 : ℚ)) +
              reductionAlpha w * ((∑ θ : Fin n → Bool, (vecSum w θ : ℚ)) -
                ∑ _θ : Fin n → Bool, (T : ℚ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          _ = ((2 ^ n : ℕ) : ℚ) * 2 +
              reductionAlpha w * ((((2 ^ n : ℕ) : ℚ) * (((∑ i : Fin n, w i : ℕ) : ℚ) / 2)) -
                ((2 ^ n : ℕ) : ℚ) * (T : ℚ)) := by
              have hv := sum_vecSum_eq_half w
              have hvs : ∑ θ : Fin n → Bool, (vecSum w θ : ℚ) =
                  ((2 ^ n : ℕ) : ℚ) * (((∑ i : Fin n, w i : ℕ) : ℚ) / 2) := by
                rw [← hv]; field_simp [h2_ne]
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, hvs]
          _ = ((2 ^ n : ℕ) : ℚ) * (1 + reductionPosSlope w T) := by
              unfold reductionPosSlope; ring
      rw [hsum_inner]
      field_simp [h2_ne]
    have hpart2 :
        ∑ θ : Fin n → Bool, ((1 - p) / ((2 ^ n : ℕ) : ℚ)) *
          max 0 (reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ))) =
        (1 - p) * (reductionAlpha w * (tailSurplus w T : ℚ) / ((2 ^ n : ℕ) : ℚ)) := by
      rw [← Finset.mul_sum]
      have hmax_mul : ∀ θ : Fin n → Bool,
          max (0 : ℚ) (reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ))) =
            reductionAlpha w * max (0 : ℚ) ((vecSum w θ : ℚ) - (T : ℚ)) := fun θ => by
        by_cases h : (0 : ℚ) ≤ (vecSum w θ : ℚ) - (T : ℚ)
        · rw [max_eq_right h, max_eq_right (mul_nonneg hα_pos.le h)]
        · push Not at h
          rw [max_eq_left h.le, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hα_pos.le h.le),
            mul_zero]
      simp_rw [hmax_mul, ← Finset.mul_sum, sum_max_vecSum_eq_tailSurplus]
      ring
    rw [hpart1, hpart2]
  constructor
  · -- (1) Universal envelope upper bound via `λ = 1`
    intro p hp0 hp1 φ hobed
    have hup := binary_dual_upper_bound (reductionInstance w T p hp0 hp1.le)
      (lam := 1) (by norm_num) hobed
    rw [hdual1 p hp0 hp1.le] at hup
    have h1mp : 0 < 1 - p := by linarith
    rw [div_le_iff₀ h1mp]
    linarith
  · -- (2) Exact attainment at `pStar = D_gt / (A_s + D_gt)`
    set Dgt : ℚ :=
      (∑ θ ∈ Finset.univ.filter (fun θ : Fin n → Bool => T < vecSum w θ),
        (1 - reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)))) / ((2 ^ n : ℕ) : ℚ)
    have hDgt_nonneg : 0 ≤ Dgt := by
      refine div_nonneg (Finset.sum_nonneg fun θ _ => ?_) h2_pos.le
      have hq := reductionAlpha_abs_le_quarter w (hvec_le θ) hT
      linarith
    have hden_pos : 0 < reductionPosSlope w T + Dgt := by linarith
    set pStar : ℚ := Dgt / (reductionPosSlope w T + Dgt)
    have hp0 : 0 ≤ pStar := div_nonneg hDgt_nonneg hden_pos.le
    have hp1 : pStar < 1 := (div_lt_one hden_pos).mpr (by linarith)
    let φStar : (Fin n → Bool) × Bool → ℚ := fun s =>
      if s.2 then 1 else if T < vecSum w s.1 then 1 else 0
    have hφ0 : ∀ s, 0 ≤ φStar s := fun s => by
      dsimp only [φStar]; split_ifs <;> norm_num
    have hφ1 : ∀ s, φStar s ≤ 1 := fun s => by
      dsimp only [φStar]; split_ifs <;> norm_num
    -- Verify exact zero expected receiver payoff `∑ μ * φStar * r = 0` at `pStar`.
    have hic_zero :
        ∑ s : (Fin n → Bool) × Bool,
          (reductionInstance w T pStar hp0 hp1.le).prior s * φStar s *
            (reductionInstance w T pStar hp0 hp1.le).payoff s = 0 := by
      unfold reductionInstance
      rw [Fintype.sum_prod_type]
      have hsplit :
          ∑ θ : Fin n → Bool, ∑ y : Bool,
            ((if y then pStar else 1 - pStar) / ((2 ^ n : ℕ) : ℚ)) * φStar (θ, y) *
              (reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)) + (if y then 1 else -1)) =
          pStar * reductionPosSlope w T - (1 - pStar) * Dgt := by
        have h1 :
            ∑ θ : Fin n → Bool, ∑ y : Bool,
              ((if y then pStar else 1 - pStar) / ((2 ^ n : ℕ) : ℚ)) * φStar (θ, y) *
                (reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)) + (if y then 1 else -1)) =
            (∑ θ : Fin n → Bool, (pStar / ((2 ^ n : ℕ) : ℚ)) *
              (1 + reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)))) -
            (∑ θ : Fin n → Bool, ((1 - pStar) / ((2 ^ n : ℕ) : ℚ)) *
              (if T < vecSum w θ then 1 - reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)) else 0)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Fintype.sum_bool]
          dsimp only [φStar]
          simp only [↓reduceIte, Bool.false_eq_true]
          split_ifs <;> ring
        rw [h1]
        congr 1
        · rw [← Finset.mul_sum]
          have hc : (Fintype.card (Fin n → Bool) : ℚ) = ((2 ^ n : ℕ) : ℚ) := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          have hsum_in :
              ∑ θ : Fin n → Bool, (1 + reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ))) =
                ((2 ^ n : ℕ) : ℚ) * reductionPosSlope w T := by
            have hv := sum_vecSum_eq_half w
            have hvs : ∑ θ : Fin n → Bool, (vecSum w θ : ℚ) =
                ((2 ^ n : ℕ) : ℚ) * (((∑ i : Fin n, w i : ℕ) : ℚ) / 2) := by
              rw [← hv]; field_simp [h2_ne]
            calc
              ∑ θ : Fin n → Bool, (1 + reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)))
                = (∑ _θ : Fin n → Bool, (1 : ℚ)) +
                  reductionAlpha w * ((∑ θ : Fin n → Bool, (vecSum w θ : ℚ)) -
                    ∑ _θ : Fin n → Bool, (T : ℚ)) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
              _ = ((2 ^ n : ℕ) : ℚ) * reductionPosSlope w T := by
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, hvs]
                  unfold reductionPosSlope; ring
          rw [hsum_in]
          field_simp [h2_ne]
        · rw [← Finset.mul_sum, ← Finset.sum_filter]
          dsimp only [Dgt]
          ring
      rw [hsplit]
      have hden_ne : reductionPosSlope w T + Dgt ≠ 0 := ne_of_gt hden_pos
      dsimp only [pStar]
      field_simp [hden_ne]
      ring
    have hobed : IsBinaryObedient (reductionInstance w T pStar hp0 hp1.le) φStar :=
      ⟨hφ0, hφ1, by linarith⟩
    -- Apply complementary slackness at `λ = 1`!
    have hopt := binary_optimal_attainment_of_threshold (reductionInstance w T pStar hp0 hp1.le)
      (lam := 1) (by norm_num) hobed
      (fun s hgt => by
        dsimp only [reductionInstance, φStar] at hgt ⊢
        rcases s with ⟨θ, y⟩
        cases y
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hgt ⊢
          have hpos : 0 < reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)) := by linarith
          have hlt : (T : ℚ) < (vecSum w θ : ℚ) := by
            have := (mul_pos_iff_of_pos_left hα_pos).mp hpos
            linarith
          have hltN : T < vecSum w θ := Nat.cast_lt.mp hlt
          simp only [hltN, ↓reduceIte]
        · simp)
      (fun s hlt => by
        dsimp only [reductionInstance, φStar] at hlt ⊢
        rcases s with ⟨θ, y⟩
        cases y
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hlt ⊢
          have hneg : reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)) < 0 := by linarith
          have hle : (vecSum w θ : ℚ) < (T : ℚ) := by
            by_contra hge
            push Not at hge
            have : 0 ≤ reductionAlpha w * ((vecSum w θ : ℚ) - (T : ℚ)) :=
              mul_nonneg hα_pos.le (by linarith)
            linarith
          have hnot : ¬ T < vecSum w θ := by
            have hN : vecSum w θ < T := Nat.cast_lt.mp hle
            omega
          simp only [hnot, ↓reduceIte]
        · simp only [↓reduceIte, one_mul] at hlt
          have hq := reductionAlpha_abs_le_quarter w (hvec_le θ) hT
          linarith)
      (by rw [one_mul]; exact hic_zero)
    refine ⟨pStar, hp0, hp1, φStar, hobed, ?_⟩
    rw [hopt.1, hdual1 pStar hp0 hp1.le]
    have h1mp : 1 - pStar ≠ 0 := by linarith
    field_simp [h1mp]
    ring

/-- **Algorithmic Persuasion Complexity Dichotomy (`iid_poly_vs_independent_nonidentical_sharpP_dichotomy`):**
Synthesizes the sharp structural separation of `Dughmi–Xu '16/'19`:
1. **i.i.d. product actions (`P`):** Symmetrization preserves IC and utility, and Border's `2^K`
   polymatroid feasibility constraints collapse to `K + 1` sorted prefix checks.
2. **Independent non-identical product distributions (`#P`-hard):** Optimal persuasion on
   `w = (2, 3, 5, 7), T = 10` equals `23 / 28`, and for general weights `w` the exact persuasion
   envelope recovers `tailSurplus w T` and hence `#SubsetSum(w, T)`. -/
theorem iid_poly_vs_independent_nonidentical_sharpP_dichotomy :
    (∀ {n K : ℕ} (M : IIDActionModel n K) {φ : (Fin n → Fin K) → Fin n → ℚ},
      IsDirectIC M.toPersuasion φ →
      IsPermSymmetric (symmetrizeScheme φ) ∧
        IsDirectIC M.toPersuasion (symmetrizeScheme φ) ∧
        directSenderUtil M.toPersuasion (symmetrizeScheme φ) =
          directSenderUtil M.toPersuasion φ) ∧
    (∀ {n K : ℕ} (p₀ : Fin K → ℚ),
      (∀ v, 0 ≤ p₀ v) → (∑ v : Fin K, p₀ v = 1) →
      ∀ (q : Fin K → ℚ), (∀ i j : Fin K, i ≤ j → q j ≤ q i) →
      (∀ k : ℕ, k ≤ K → ∑ v ∈ typePrefix K k, p₀ v * q v ≤ borderRank n p₀ (typePrefix K k)) →
      ∀ S : Finset (Fin K), ∑ v ∈ S, p₀ v * q v ≤ borderRank n p₀ S) ∧
    (binaryUtil dxWitnessInstance dxOptScheme = 23 / 28 ∧
      ∀ ψ, IsBinaryObedient dxWitnessInstance ψ → binaryUtil dxWitnessInstance ψ ≤ 23 / 28) ∧
    (∀ {n : ℕ} (w : Fin n → ℕ) {T : ℕ}, 1 ≤ T →
      sharpSubsetSumCount w T + 2 * tailSurplus w T =
        tailSurplus w (T - 1) + tailSurplus w (T + 1)) :=
  ⟨fun {_ _} M {_} hIC => iid_symmetrization_preserves_ic_and_util M hIC,
   fun {_ _} p₀ hp hsum q hanti hpref S => border_prefix_suffices_for_all_subsets p₀ hp hsum q hanti hpref S,
   ⟨dx_witness_exact_23_28.2.2.2.2.1, dx_witness_exact_23_28.2.2.2.2.2.2⟩,
   fun {_} w {_} hT => sharpSubsetSum_eq_second_diff_tailSurplus w hT⟩

/-! ## Section 4: `Dughmi '14`, `Dughmi–Xu '17`, & `Xu '20` Tractability & Duality Boundaries -/

/-- No-information direct scheme always recommending a fixed prior-optimal action `a₀`. -/
def noInfoDirectScheme {Θ A : Type*} [DecidableEq A] (a₀ : A) : Θ → A → ℚ :=
  fun _ a => if a = a₀ then 1 else 0

/-- Full-information direct scheme recommending a state-optimal action `br θ` in each state `θ`. -/
def fullInfoDirectScheme {Θ A : Type*} [DecidableEq A] (br : Θ → A) : Θ → A → ℚ :=
  fun θ a => if a = br θ then 1 else 0

/-- **`Dughmi '14` Signaling Dominance over No-Information and Full-Information
(`dughmi14_signaling_ge_full_and_no_info`):**
Both any prior-optimal no-information action `a₀` and any state-wise receiver best-response map
`br` define valid direct IC schemes, so optimal signaling dominates both benchmarks. -/
theorem dughmi14_signaling_ge_full_and_no_info {Θ A : Type*} [Fintype Θ] [Fintype A]
    [DecidableEq A] (inst : PersuasionInstance Θ A)
    (a₀ : A) (ha₀ : ∀ a', ∑ θ : Θ, inst.prior θ * inst.uR θ a₀ ≥ ∑ θ : Θ, inst.prior θ * inst.uR θ a')
    (br : Θ → A) (hbr : ∀ θ a', inst.uR θ (br θ) ≥ inst.uR θ a') :
    IsDirectIC inst (noInfoDirectScheme a₀) ∧
    IsDirectIC inst (fullInfoDirectScheme br) ∧
    directSenderUtil inst (noInfoDirectScheme a₀) = ∑ θ : Θ, inst.prior θ * inst.uS θ a₀ ∧
    directSenderUtil inst (fullInfoDirectScheme br) = ∑ θ : Θ, inst.prior θ * inst.uS θ (br θ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro θ a; unfold noInfoDirectScheme; split_ifs <;> norm_num
  · intro θ; unfold noInfoDirectScheme; simp
  · intro a a'
    unfold noInfoDirectScheme
    by_cases h : a = a₀
    · subst h; simp only [ite_true, mul_one]; exact ha₀ a'
    · simp [h]
  · intro θ a; unfold fullInfoDirectScheme; split_ifs <;> norm_num
  · intro θ; unfold fullInfoDirectScheme; simp
  · intro a a'
    unfold fullInfoDirectScheme
    refine Finset.sum_le_sum fun θ _ => ?_
    by_cases h : a = br θ
    · simp only [h, ↓reduceIte, mul_one]
      exact mul_le_mul_of_nonneg_left (hbr θ a') (inst.prior_nonneg θ)
    · simp [h]
  · unfold directSenderUtil noInfoDirectScheme
    refine Finset.sum_congr rfl fun θ _ => by simp
  · unfold directSenderUtil fullInfoDirectScheme
    refine Finset.sum_congr rfl fun θ _ => by simp

/-- Explicit `3`-state, `3`-action `Dughmi '14` instance separating optimal signaling from both
full-information and no-information: uniform prior on `Fin 3`; action `0` is a safe action
(`uR = 0`, `uS = 0`), action `1` is the sender's target (`uS = 1`, `uR = (2, -1, -3)`), and
action `2` is a high-reward state-`2` action (`uS = 0`, `uR = (-3, -3, 4)`). -/
def dughmi14Instance : PersuasionInstance (Fin 3) (Fin 3) where
  prior := fun _ => (1 : ℚ) / 3
  prior_nonneg := fun _ => by norm_num
  prior_sum := by rw [Fin.sum_univ_three]; norm_num
  uS := fun _ a => if a = 1 then 1 else 0
  uR := fun θ a =>
    match θ, a with
    | 0, 1 => 2 | 1, 1 => -1 | 2, 1 => -3
    | 0, 2 => -3 | 1, 2 => -3 | 2, 2 => 4
    | _, _ => 0

/-- Optimal signaling scheme for `dughmi14Instance`: pools states `0` and `1` onto action `1`
and reveals state `2` as action `2`, achieving sender utility `2/3`. -/
def dughmi14OptScheme : Fin 3 → Fin 3 → ℚ
  | 0, 1 => 1
  | 1, 1 => 1
  | 2, 2 => 1
  | _, _ => 0

/-- **`Dughmi '14` Strict Signaling Dominance Witness (`dughmi14_strict_dominance_witness`):**
On `dughmi14Instance`, no-information achieves `0`, full-information achieves `1/3`, and
`dughmi14OptScheme` is direct IC achieving `2/3` (`2/3 > 1/3 > 0`). -/
theorem dughmi14_strict_dominance_witness :
    IsDirectIC dughmi14Instance dughmi14OptScheme ∧
    directSenderUtil dughmi14Instance dughmi14OptScheme = 2 / 3 ∧
    directSenderUtil dughmi14Instance (noInfoDirectScheme (0 : Fin 3)) = 0 ∧
    directSenderUtil dughmi14Instance
      (fullInfoDirectScheme (fun θ : Fin 3 => if θ = 0 then 1 else if θ = 1 then 0 else 2)) =
      1 / 3 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro θ a; fin_cases θ <;> fin_cases a <;> norm_num [dughmi14OptScheme]
  · intro θ; fin_cases θ <;> simp [Fin.sum_univ_three, dughmi14OptScheme]
  · intro a a'; fin_cases a <;> fin_cases a' <;>
      norm_num [Fin.sum_univ_three, dughmi14Instance, dughmi14OptScheme]
  · unfold directSenderUtil
    simp only [Fin.sum_univ_three, dughmi14Instance, dughmi14OptScheme]
    norm_num
  · unfold directSenderUtil noInfoDirectScheme
    simp only [Fin.sum_univ_three, dughmi14Instance]
    norm_num
  · unfold directSenderUtil fullInfoDirectScheme
    simp only [Fin.sum_univ_three, dughmi14Instance]
    norm_num

/-- Multi-receiver persuasion instance with **no externalities** (`Dughmi–Xu '17`, `Xu '20`):
`n` binary-action receivers whose incremental adoption payoff `r i θ` depends only on `θ`,
and a sender set function `senderVal : Finset (Fin n) → ℚ` over the adopting set `S`. -/
structure NoExternalityModel (Θ : Type*) [Fintype Θ] (n : ℕ) where
  -- Common prior over states `Θ`.
  prior : Θ → ℚ
  -- Non-negativity of prior.
  prior_nonneg : ∀ θ, 0 ≤ prior θ
  -- Normalization of prior.
  prior_sum : ∑ θ : Θ, prior θ = 1
  -- Receiver `i`'s incremental payoff for adopting (`true`) over abstaining (`false`) in `θ`.
  recPayoff : Fin n → Θ → ℚ
  -- Sender utility as a function of the subset `S ⊆ Fin n` of adopting receivers.
  senderVal : Finset (Fin n) → ℚ

/-- A private correlated direct signaling scheme for `NoExternalityModel` assigns in each state `θ`
a probability distribution `φ θ : Finset (Fin n) → ℚ` over recommended adoption subsets `S` such
that every receiver `i` obeys `true` (`i ∈ S`) and `false` (`i ∉ S`). -/
def IsPrivateNoExtIC {Θ : Type*} [Fintype Θ] {n : ℕ}
    (M : NoExternalityModel Θ n) (φ : Θ → Finset (Fin n) → ℚ) : Prop :=
  (∀ θ S, 0 ≤ φ θ S) ∧
  (∀ θ, ∑ S : Finset (Fin n), φ θ S = 1) ∧
  (∀ i : Fin n,
    0 ≤ ∑ θ : Θ, M.prior θ * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), φ θ S) *
      M.recPayoff i θ)

/-- Expected sender utility of a private scheme `φ` in `NoExternalityModel`. -/
def privateNoExtUtil {Θ : Type*} [Fintype Θ] {n : ℕ}
    (M : NoExternalityModel Θ n) (φ : Θ → Finset (Fin n) → ℚ) : ℚ :=
  ∑ θ : Θ, ∑ S : Finset (Fin n), M.prior θ * φ θ S * M.senderVal S

/-- Marginal adoption probability `x_i(θ)` of receiver `i` in state `θ` induced by `φ`. -/
def privateMarginal {Θ : Type*} {n : ℕ} (φ : Θ → Finset (Fin n) → ℚ)
    (i : Fin n) (θ : Θ) : ℚ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), φ θ S

/-- Single-receiver binary-action instance for receiver `i` of `NoExternalityModel`. -/
def NoExternalityModel.receiverInst {Θ : Type*} [Fintype Θ] {n : ℕ}
    (M : NoExternalityModel Θ n) (i : Fin n) : BinaryActionInstance Θ where
  prior := M.prior
  prior_nonneg := M.prior_nonneg
  prior_sum := M.prior_sum
  payoff := M.recPayoff i

/-- **`Dughmi–Xu '17` Additive No-Externalities Decoupling (`dughmi_xu17_additive_private_decouples`):**
When the sender utility is additive `senderVal S = ∑ i ∈ S, wt i`, every private IC scheme `φ`
induces `n` marginal single-receiver obedient schemes `privateMarginal φ i` whose weighted sum
of utilities equals `privateNoExtUtil M φ` identically. -/
theorem dughmi_xu17_additive_private_decouples {Θ : Type*} [Fintype Θ] {n : ℕ}
    (M : NoExternalityModel Θ n) (wt : Fin n → ℚ)
    (hadd : ∀ S : Finset (Fin n), M.senderVal S = ∑ i ∈ S, wt i)
    {φ : Θ → Finset (Fin n) → ℚ} (hIC : IsPrivateNoExtIC M φ) :
    (∀ i : Fin n, IsBinaryObedient (M.receiverInst i) (privateMarginal φ i)) ∧
    privateNoExtUtil M φ =
      ∑ i : Fin n, wt i * binaryUtil (M.receiverInst i) (privateMarginal φ i) := by
  rcases hIC with ⟨hnn, hsum, hobed⟩
  refine ⟨fun i => ⟨?_, ?_, hobed i⟩, ?_⟩
  · intro θ
    exact Finset.sum_nonneg fun S _ => hnn θ S
  · intro θ
    rw [← hsum θ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => hnn θ S
  · unfold privateNoExtUtil binaryUtil privateMarginal NoExternalityModel.receiverInst
    calc
      ∑ θ : Θ, ∑ S : Finset (Fin n), M.prior θ * φ θ S * M.senderVal S
        = ∑ θ : Θ, ∑ S : Finset (Fin n), ∑ i ∈ S, M.prior θ * φ θ S * wt i := by
          refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun S _ => ?_
          rw [hadd S, Finset.mul_sum]
      _ = ∑ θ : Θ, ∑ S : Finset (Fin n), ∑ i : Fin n,
            if i ∈ S then M.prior θ * φ θ S * wt i else 0 := by
          refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i; simp
      _ = ∑ θ : Θ, ∑ i : Fin n, ∑ S : Finset (Fin n),
            if i ∈ S then M.prior θ * φ θ S * wt i else 0 := by
          refine Finset.sum_congr rfl fun θ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ θ : Θ,
            wt i * (M.prior θ *
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), φ θ S) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun θ _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
      _ = ∑ i : Fin n, wt i * ∑ θ : Θ,
            M.prior θ * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), φ θ S := by
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

/-- Multilinear extension `F(x) = ∑_S f(S) ∏_{i ∈ S} x_i ∏_{i ∉ S} (1 - x_i)` over `ℚ`. -/
def multilinearExtQ {n : ℕ} (f : Finset (Fin n) → ℚ) (x : Fin n → ℚ) : ℚ :=
  ∑ S : Finset (Fin n), f S * (∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i))

/-- Independent-private product scheme induced by per-receiver probabilities `x : Fin n → Θ → ℚ`. -/
def indepPrivateScheme {Θ : Type*} {n : ℕ} (x : Fin n → Θ → ℚ) :
    Θ → Finset (Fin n) → ℚ :=
  fun θ S => (∏ i ∈ S, x i θ) * (∏ i ∈ Sᶜ, (1 - x i θ))

/-- **`Dughmi–Xu '17` Independent-Private Multilinear Relaxation
(`dughmi_xu17_submodular_multilinear_relaxation`):**
For any per-receiver marginal probabilities `x : Fin n → Θ → ℚ`, the expected sender utility of
the conditionally independent private scheme `indepPrivateScheme x` equals the prior expectation
of the multilinear extension `multilinearExtQ M.senderVal (fun i => x i θ)`. -/
theorem dughmi_xu17_submodular_multilinear_relaxation {Θ : Type*} [Fintype Θ] {n : ℕ}
    (M : NoExternalityModel Θ n) (x : Fin n → Θ → ℚ) :
    privateNoExtUtil M (indepPrivateScheme x) =
      ∑ θ : Θ, M.prior θ * multilinearExtQ M.senderVal (fun i => x i θ) := by
  unfold privateNoExtUtil indepPrivateScheme multilinearExtQ
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Threshold adoption set `S(q) = {i : ∑_θ q θ * recPayoff i θ ≥ 0}` induced by a public
posterior belief `q : Θ → ℚ`. -/
def publicAdopters {Θ : Type*} [Fintype Θ] {n : ℕ}
    (M : NoExternalityModel Θ n) (q : Θ → ℚ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => 0 ≤ ∑ θ : Θ, q θ * M.recPayoff i θ)

/-- A finite Bayes-plausible public signaling distribution over `m` posteriors `(w_s, q_s)`
averaging to `M.prior`. -/
def IsBayesPlausiblePublic {Θ : Type*} [Fintype Θ] {n m : ℕ}
    (M : NoExternalityModel Θ n) (w : Fin m → ℚ) (q : Fin m → Θ → ℚ) : Prop :=
  (∀ s, 0 ≤ w s) ∧
  (∑ s : Fin m, w s = 1) ∧
  (∀ s θ, 0 ≤ q s θ) ∧
  (∀ s, ∑ θ : Θ, q s θ = 1) ∧
  (∀ θ, ∑ s : Fin m, w s * q s θ = M.prior θ)

/-- Expected sender utility of a Bayes-plausible public scheme `(w, q)`. -/
def publicNoExtUtil {Θ : Type*} [Fintype Θ] {n m : ℕ}
    (M : NoExternalityModel Θ n) (w : Fin m → ℚ) (q : Fin m → Θ → ℚ) : ℚ :=
  ∑ s : Fin m, w s * M.senderVal (publicAdopters M (q s))

/-- **`Xu '20` Public Persuasion Fenchel Duality (`xu20_public_fenchel_dual_bound`):**
For any dual state-price vector `y : Θ → ℚ` and ceiling `C` dominating
`senderVal (publicAdopters M q) - ∑ θ, y θ * q θ` over the simplex `Δ(Θ)`, every Bayes-plausible
public signaling scheme achieves sender utility at most `C + ∑ θ, y θ * M.prior θ`. -/
theorem xu20_public_fenchel_dual_bound {Θ : Type*} [Fintype Θ] {n m : ℕ}
    (M : NoExternalityModel Θ n) (y : Θ → ℚ) (C : ℚ)
    (hdual : ∀ q : Θ → ℚ, (∀ θ, 0 ≤ q θ) → (∑ θ : Θ, q θ = 1) →
      M.senderVal (publicAdopters M q) - ∑ θ : Θ, y θ * q θ ≤ C)
    {w : Fin m → ℚ} {q : Fin m → Θ → ℚ} (hbp : IsBayesPlausiblePublic M w q) :
    publicNoExtUtil M w q ≤ C + ∑ θ : Θ, y θ * M.prior θ := by
  rcases hbp with ⟨hw0, hw1, hq0, hq1, hmean⟩
  have h1 :
      ∑ s : Fin m, w s * (M.senderVal (publicAdopters M (q s)) - ∑ θ : Θ, y θ * q s θ) ≤
        ∑ s : Fin m, w s * C := by
    refine Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hdual (q s) (hq0 s) (hq1 s)) (hw0 s)
  have hR : ∑ s : Fin m, w s * C = C := by
    rw [← Finset.sum_mul, hw1, one_mul]
  have hL :
      ∑ s : Fin m, w s * (M.senderVal (publicAdopters M (q s)) - ∑ θ : Θ, y θ * q s θ) =
        publicNoExtUtil M w q - ∑ θ : Θ, y θ * M.prior θ := by
    unfold publicNoExtUtil
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    calc
      ∑ s : Fin m, w s * ∑ θ : Θ, y θ * q s θ
        = ∑ s : Fin m, ∑ θ : Θ, y θ * (w s * q s θ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun θ _ => by ring
      _ = ∑ θ : Θ, ∑ s : Fin m, y θ * (w s * q s θ) := Finset.sum_comm
      _ = ∑ θ : Θ, y θ * M.prior θ := by
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [← Finset.mul_sum, hmean θ]
  linarith

/-- **`Xu '20` Public Persuasion Exact Max-`k`-Cover Encoding (`xu20_public_encodes_max_k_cover`):**
Given any `N`-set, `M`-element cover system `sets : Fin N → Finset (Fin M)` and budget `1 ≤ K ≤ N`,
define the `(N + 1)`-state public no-externalities model (`state 0` is a penalty state of weight
`1/(N+1)`, and states `1..N` correspond to the `N` sets). Any uniform posterior supported on a
`K`-subset `C ⊆ Fin N` plus weight `1/(K+1)` on state `0` persuades **precisely** the elements
covered by `⋃_{j ∈ C} sets j`, so its public sender utility equals the exact fraction of covered
elements! -/
def maxKCoverPublicModel {N M : ℕ} (sets : Fin N → Finset (Fin M)) (K : ℕ) :
    NoExternalityModel (Option (Fin N)) M where
  prior := fun _ => 1 / ((N + 1 : ℕ) : ℚ)
  prior_nonneg := fun _ => by positivity
  prior_sum := by
    have hc : (Fintype.card (Option (Fin N)) : ℚ) = ((N + 1 : ℕ) : ℚ) := by
      simp [Fintype.card_option]
    have hne : ((N + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    field_simp [hne]
  recPayoff := fun elem s =>
    match s with
    | none => -(1 : ℚ)
    | some j => if elem ∈ sets j then (K : ℚ) else 0
  senderVal := fun S => (S.card : ℚ)

/-- Uniform posterior supported on `{none} ∪ {some j | j ∈ C}` for a `K`-subset `C : Finset (Fin N)`. -/
def coverPosterior {N : ℕ} (C : Finset (Fin N)) : Option (Fin N) → ℚ
  | none => 1 / ((C.card + 1 : ℕ) : ℚ)
  | some j => if j ∈ C then 1 / ((C.card + 1 : ℕ) : ℚ) else 0

/-- Exact adoption equivalence for `xu20_public_encodes_max_k_cover`:
on `coverPosterior C` (with `C.card = K ≥ 1`), `publicAdopters` equals `C.biUnion sets`! -/
theorem xu20_public_encodes_max_k_cover {N M K : ℕ} (hK : 1 ≤ K)
    (sets : Fin N → Finset (Fin M)) (C : Finset (Fin N)) (_hC : C.card = K) :
    (∀ s, 0 ≤ coverPosterior C s) ∧
    (∑ s : Option (Fin N), coverPosterior C s = 1) ∧
    publicAdopters (maxKCoverPublicModel sets K) (coverPosterior C) = C.biUnion sets ∧
    (maxKCoverPublicModel sets K).senderVal
      (publicAdopters (maxKCoverPublicModel sets K) (coverPosterior C)) =
      ((C.biUnion sets).card : ℚ) := by
  have hKpos : (0 : ℚ) < ((C.card + 1 : ℕ) : ℚ) := by positivity
  have hKne : ((C.card + 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hKpos
  have hnonneg : ∀ s, 0 ≤ coverPosterior C s := fun s => by
    cases s with
    | none => dsimp [coverPosterior]; positivity
    | some j => dsimp [coverPosterior]; split_ifs <;> positivity
  have hsum1 : ∑ s : Option (Fin N), coverPosterior C s = 1 := by
    rw [Fintype.sum_option]
    dsimp only [coverPosterior]
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun j : Fin N => j ∈ C) = C := by ext j; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul]
    field_simp [hKne]
    push_cast
    ring
  have hadopt : publicAdopters (maxKCoverPublicModel sets K) (coverPosterior C) = C.biUnion sets := by
    ext elem
    unfold publicAdopters maxKCoverPublicModel
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and]
    rw [Fintype.sum_option]
    dsimp only [coverPosterior]
    have hsum_some :
        ∑ j : Fin N, (if j ∈ C then 1 / ((C.card + 1 : ℕ) : ℚ) else 0) *
          (if elem ∈ sets j then (K : ℚ) else 0) =
        ((C.filter (fun j => elem ∈ sets j)).card : ℚ) * ((K : ℚ) / ((C.card + 1 : ℕ) : ℚ)) := by
      have hrew : ∀ j : Fin N,
          (if j ∈ C then 1 / ((C.card + 1 : ℕ) : ℚ) else 0) *
            (if elem ∈ sets j then (K : ℚ) else 0) =
          if j ∈ C ∧ elem ∈ sets j then (K : ℚ) / ((C.card + 1 : ℕ) : ℚ) else 0 := fun j => by
        by_cases h1 : j ∈ C <;> by_cases h2 : elem ∈ sets j <;> simp [h1, h2, div_eq_mul_inv, mul_comm]
      simp_rw [hrew]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun j : Fin N => j ∈ C ∧ elem ∈ sets j) =
          C.filter (fun j => elem ∈ sets j) := by ext j; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_some]
    constructor
    · intro hge
      by_contra hnone
      push Not at hnone
      have hemp : C.filter (fun j => elem ∈ sets j) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact hnone j
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at hge
      have hneg : 1 / ((C.card + 1 : ℕ) : ℚ) * -1 < 0 := by
        rw [mul_neg_one]; exact neg_lt_zero.mpr (one_div_pos.mpr hKpos)
      linarith
    · rintro ⟨j, hjC, hje⟩
      have hpos_card : (1 : ℚ) ≤ ((C.filter (fun j => elem ∈ sets j)).card : ℚ) := by
        have hmem : j ∈ C.filter (fun j => elem ∈ sets j) := Finset.mem_filter.mpr ⟨hjC, hje⟩
        exact_mod_cast Finset.card_pos.mpr ⟨j, hmem⟩
      have hKq : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK
      have hterm : 1 / ((C.card + 1 : ℕ) : ℚ) ≤
          ((C.filter (fun j => elem ∈ sets j)).card : ℚ) * ((K : ℚ) / ((C.card + 1 : ℕ) : ℚ)) := by
        have h1 : (1 : ℚ) ≤ ((C.filter (fun j => elem ∈ sets j)).card : ℚ) * (K : ℚ) := by
          nlinarith
        have hdiv := div_le_div_of_nonneg_right h1 hKpos.le
        simpa [mul_div_assoc] using hdiv
      linarith
  refine ⟨hnonneg, hsum1, hadopt, ?_⟩
  rw [hadopt]
  rfl

end PNP.AlgorithmicPersuasionSharpPCore
