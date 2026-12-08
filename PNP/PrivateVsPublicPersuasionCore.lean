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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Private vs. Public Multi-Receiver Bayesian Persuasion: Hierarchies, Gaps, & Modularity

This module formalizes the multi-receiver Bayesian persuasion theory of `Babichenko–Barman '17`
and `Arieli–Babichenko '19`, establishing the exact three-tier signaling hierarchy, the exact
`(n + 1) / 2` private-vs-public separation, and the sharp supermodular-vs-submodular structural
dichotomy:

1. **Multi-Receiver Binary-State Signaling Model (`Section 1`):**
   - Formalizes `n`-receiver binary-state persuasion with no payoff externalities
     (`MultiReceiverGame n`), per-receiver adoption thresholds `τ : Fin n → ℚ`, and arbitrary
     sender set-function utilities `v : Finset (Fin n) → ℚ`.
   - Defines all three signaling classes: **Public signaling** (`IsPublicScheme`), **Independent
     private signaling** (`IsPrivIndepScheme`), and **Correlated private signaling**
     (`IsPrivCorrScheme`).
   - Proves exact utility-preserving embeddings `privIndep_induces_privCorr` and
     `public_induces_privCorr`.
2. **Exact Strict 3-Tier Signaling Hierarchy `1 > 7/9 > 1/2` (`Section 2`, `Babichenko–Barman '17`,
   `Arieli–Babichenko '19`):**
   - On `n = 3` receivers with prior `p₀ = 1/4`, common threshold `τ = 1/2`, and monotone
     submodular OR sender utility `v(S) = 1_{S ≠ ∅}` (`orHierarchyGame`):
     - **`PubOPT = 1 / 2`:** explicitly attained and universally upper-bounded across all finite
       public signaling schemes.
     - **`PrivIndepOPT = 7 / 9`:** explicitly attained at `(α_i, β_i) = (1, 1/3)` and universally
       upper-bounded across all conditionally independent private schemes.
     - **`PrivCorrOPT = 1`:** explicitly attained by disjoint negative correlation in state `false`
       and universally upper-bounded by `1`.
     - Strict separation: **`PrivCorr = 1 > PrivIndep = 7 / 9 > PubOPT = 1 / 2`**
       (`ab19_strict_hierarchy_1_gt_7_9_gt_1_2`).
3. **Exact `(n + 1) / 2` Private-vs-Public Signaling Gap (`Section 3`):**
   - Generalizes to arbitrary `n ≥ 1` receivers (`orGapGame n`: prior `p₀ = 1 / (n + 1)`,
     threshold `τ = 1 / 2`, OR utility), proving **`PubOPT(n) = 2 / (n + 1)`** and
     **`PrivCorrOPT(n) = 1`**, yielding exact gap ratio **`(n + 1) / 2`** (`ab19_n_plus_1_over_2_gap`).
   - Proves the exact independent-private utility formula
     `1 / (n + 1) + (n / (n + 1)) * (1 - (1 - 1 / n)^n)` (`orGap_privIndep_exact`) and the tight
     upper bound `PrivCorr ≤ ((n + 1) / 2) * PubOPT` for all `p₀ ∈ (0, 1/2]`
     (`or_gap_le_n_plus_1_over_2`).
4. **Supermodular Public Optimality vs. Submodular Separation (`Section 4`, `Arieli–Babichenko '19`,
   `Babichenko–Barman '17`):**
   - Defines monotone, submodular, and supermodular set functions (`IsMonotoneSetFn`,
     `IsSubmodularSetFn`, `IsSupermodularSetFn`).
   - Proves **Arieli–Babichenko '19 Theorem 1 (`ab19_supermodular_public_optimal`):** for **every**
     `n ≥ 1`, identical thresholds `p₀ < τ₀ ≤ 1`, and **every** monotone **supermodular** sender
     utility `v`, **public signaling achieves the exact private correlated optimum**
     (`PubOPT = PrivCorrOPT`), via a telescoping prefix-marginal upper bound on `v(S)`!
   - Proves unanimity (`AND`) public optimality even under **heterogeneous** thresholds `τ_i`
     (`ab19_unanimity_heterogeneous_public_optimal`).
   - Synthesizes the sharp supermodular-vs-submodular dichotomy
     (`bb17_ab19_submodular_vs_supermodular_dichotomy`).

## Verified Literature

- Yakov Babichenko and Siddharth Barman (2017), *Algorithmic Aspects of Private Bayesian
  Persuasion*, *ITCS 2017*, LIPIcs 67, 34:1–34:16, DataCite `doi:10.4230/LIPIcs.ITCS.2017.34`.
- Itai Arieli and Yakov Babichenko (2019), *Private Bayesian persuasion*, *Journal of Economic
  Theory* 182:185–217, `doi:10.1016/j.jet.2019.04.008`.

## Prior-Art Deductions & Credits

This module strictly deducts (and does not re-claim as novel) single-receiver concavification and
binary persuasion already mechanized in:
- `https://github.com/google-deepmind/formal-papers` (commit
  `91adefe6461210c45db016e24d90cbff62062886`):
  `PaperLib/Optimization/GameTheory/BayesianPersuasion.lean`.
- `https://github.com/facebookresearch/atlas-lean` (commit
  `398e3c3677d0b7ad804cbe247d1529e838b1a9ee`): `MathlibExt/GameTheory/BinaryPersuasion.lean`.
-/

set_option autoImplicit false

namespace PNP.PrivateVsPublicPersuasionCore

open scoped BigOperators
open Finset

/-! ## Section 1: Multi-Receiver Binary-State Signaling Model & Embeddings -/

/-- A binary-state (`Bool`) `n`-receiver Bayesian persuasion game with no payoff externalities
(`Babichenko–Barman '17`, `Arieli–Babichenko '19`). Receiver `i` adopts (`true`) whenever their
posterior `Pr[θ = true | s_i] ≥ thresh i`. -/
structure MultiReceiverGame (n : ℕ) where
  -- Prior probability `p₀ = Pr[θ = true]`.
  p₀ : ℚ
  -- Strict positivity of prior `0 < p₀`.
  p₀_pos : 0 < p₀
  -- Strict sub-certainty of prior `p₀ < 1`.
  p₀_lt_one : p₀ < 1
  -- Per-receiver adoption threshold `τ_i ∈ (0, 1]`.
  thresh : Fin n → ℚ
  -- Positivity of each adoption threshold.
  thresh_pos : ∀ i, 0 < thresh i
  -- Upper bound `thresh i ≤ 1`.
  thresh_le_one : ∀ i, thresh i ≤ 1
  -- Sender set-function utility `senderVal S` over the set `S` of adopting receivers.
  senderVal : Finset (Fin n) → ℚ

/-- Marginal adoption probability `Pr[i ∈ S | θ]` under private correlated scheme `φ`. -/
def corrMarginal {n : ℕ} (φ : Bool → Finset (Fin n) → ℚ) (θ : Bool) (i : Fin n) : ℚ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), φ θ S

/-- A **private correlated** direct signaling scheme `φ : Bool → Finset (Fin n) → ℚ` is obedient
if `φ θ` is a probability distribution over subsets in each state `θ ∈ Bool` and every receiver `i`
satisfies `p₀ * Pr[i ∈ S | true] * (1 - τ_i) ≥ (1 - p₀) * Pr[i ∈ S | false] * τ_i`. -/
def IsPrivCorrScheme {n : ℕ} (G : MultiReceiverGame n)
    (φ : Bool → Finset (Fin n) → ℚ) : Prop :=
  (∀ θ S, 0 ≤ φ θ S) ∧
  (∀ θ, ∑ S : Finset (Fin n), φ θ S = 1) ∧
  (∀ i : Fin n,
    (1 - G.p₀) * corrMarginal φ false i * G.thresh i ≤
      G.p₀ * corrMarginal φ true i * (1 - G.thresh i))

/-- Expected sender utility under a private correlated scheme `φ`. -/
def privCorrUtil {n : ℕ} (G : MultiReceiverGame n) (φ : Bool → Finset (Fin n) → ℚ) : ℚ :=
  G.p₀ * (∑ S : Finset (Fin n), φ true S * G.senderVal S) +
  (1 - G.p₀) * (∑ S : Finset (Fin n), φ false S * G.senderVal S)

/-- A **private independent** scheme `(α, β)` sends conditionally independent private signals to
the `n` receivers, with receiver `i` adopting with probability `α i` in state `true` and `β i` in
state `false`. -/
def IsPrivIndepScheme {n : ℕ} (G : MultiReceiverGame n) (α β : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
  (∀ i, 0 ≤ β i ∧ β i ≤ 1) ∧
  (∀ i, (1 - G.p₀) * β i * G.thresh i ≤ G.p₀ * α i * (1 - G.thresh i))

/-- Joint subset distribution induced by an independent private scheme `(α, β)`. -/
def indepToCorr {n : ℕ} (α β : Fin n → ℚ) : Bool → Finset (Fin n) → ℚ
  | true, S => (∏ i ∈ S, α i) * (∏ i ∈ Sᶜ, (1 - α i))
  | false, S => (∏ i ∈ S, β i) * (∏ i ∈ Sᶜ, (1 - β i))

/-- Expected sender utility under an independent private scheme `(α, β)`. -/
def privIndepUtil {n : ℕ} (G : MultiReceiverGame n) (α β : Fin n → ℚ) : ℚ :=
  privCorrUtil G (indepToCorr α β)

/-- Product-distribution normalization identity over `Finset (Fin n)`:
`∑_{S ⊆ Fin n} (∏_{i ∈ S} x i) * (∏_{i ∈ Sᶜ} (1 - x i)) = 1`. -/
theorem sum_prod_subset_eq_one {n : ℕ} (x : Fin n → ℚ) :
    ∑ S : Finset (Fin n), (∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i)) = 1 := by
  have h1 : ∀ U : Finset (Fin n),
      ∑ S ∈ U.powerset, (∏ i ∈ S, x i) * (∏ i ∈ U \ S, (1 - x i)) =
        ∏ i ∈ U, (x i + (1 - x i)) := by
    intro U
    rw [Finset.prod_add]
  have h2 := h1 Finset.univ
  have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext S; simp
  rw [hpow] at h2
  have hrew :
      ∑ S : Finset (Fin n), (∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i)) =
        ∑ S : Finset (Fin n), (∏ i ∈ S, x i) * (∏ i ∈ Finset.univ \ S, (1 - x i)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.compl_eq_univ_sdiff]
  rw [hrew, h2]
  simp

/-- Product-distribution marginal identity: for every `i : Fin n`,
`∑_{S : i ∈ S} (∏_{j ∈ S} x j) * (∏_{j ∈ Sᶜ} (1 - x j)) = x i`. -/
theorem sum_prod_subset_mem_eq {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
      (∏ j ∈ S, x j) * (∏ j ∈ Sᶜ, (1 - x j)) = x i := by
  let U : Finset (Fin n) := Finset.univ.erase i
  have hU : ∑ T ∈ U.powerset, (∏ j ∈ T, x j) * (∏ j ∈ U \ T, (1 - x j)) = 1 := by
    rw [← Finset.prod_add]
    simp
  have hbij :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        (∏ j ∈ S, x j) * (∏ j ∈ Sᶜ, (1 - x j)) =
      x i * ∑ T ∈ U.powerset, (∏ j ∈ T, x j) * (∏ j ∈ U \ T, (1 - x j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset]
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hi1 : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have hi2 : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
    · intro T hT
      have hnot : i ∉ T := fun hi => by
        have := Finset.mem_powerset.mp hT hi
        exact (Finset.mem_erase.mp this).1 rfl
      refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩, ?_⟩
      exact Finset.erase_insert hnot
    · intro S hS
      have hi : i ∈ S := (Finset.mem_filter.mp hS).2
      have hprodS : ∏ j ∈ S, x j = x i * ∏ j ∈ S.erase i, x j :=
        (Finset.mul_prod_erase S x hi).symm
      have hcompl : Sᶜ = U \ S.erase i := by
        ext j
        simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_erase, U, Finset.mem_univ,
          and_true, not_and]
        constructor
        · intro hnot
          refine ⟨fun hji => hnot (hji ▸ hi), fun _ => hnot⟩
        · rintro ⟨hne, h⟩ hj
          exact h hne hj
      rw [hprodS, hcompl]
      ring
  rw [hbij, hU, mul_one]

/-- **Independent-Private-to-Correlated Embedding (`privIndep_induces_privCorr`):**
Every independent private scheme `(α, β)` embeds as a valid private correlated scheme
`indepToCorr α β` with identical sender utility. -/
theorem privIndep_induces_privCorr {n : ℕ} (G : MultiReceiverGame n) {α β : Fin n → ℚ}
    (hind : IsPrivIndepScheme G α β) :
    IsPrivCorrScheme G (indepToCorr α β) ∧
      privCorrUtil G (indepToCorr α β) = privIndepUtil G α β := by
  rcases hind with ⟨hα, hβ, hob⟩
  refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
  · intro θ S
    cases θ
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => (hβ i).1)
        (Finset.prod_nonneg fun i _ => by linarith [(hβ i).2])
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => (hα i).1)
        (Finset.prod_nonneg fun i _ => by linarith [(hα i).2])
  · intro θ
    cases θ
    · exact sum_prod_subset_eq_one β
    · exact sum_prod_subset_eq_one α
  · intro i
    have hmT : corrMarginal (indepToCorr α β) true i = α i := sum_prod_subset_mem_eq α i
    have hmF : corrMarginal (indepToCorr α β) false i = β i := sum_prod_subset_mem_eq β i
    rw [hmT, hmF]
    exact hob i

/-- Adoption set `pubAdopt G q = {i | G.thresh i ≤ q}` induced by a public posterior `q ∈ [0, 1]`. -/
def pubAdopt {n : ℕ} (G : MultiReceiverGame n) (q : ℚ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => G.thresh i ≤ q)

/-- A finite Bayes-plausible **public signaling scheme** (`m` signals) consists of signal
probabilities `w : Fin m → ℚ` and posteriors `q : Fin m → ℚ` in `[0, 1]` averaging to `G.p₀`. -/
def IsPublicScheme {n m : ℕ} (G : MultiReceiverGame n)
    (w q : Fin m → ℚ) : Prop :=
  (∀ s, 0 ≤ w s) ∧
  (∑ s : Fin m, w s = 1) ∧
  (∀ s, 0 ≤ q s ∧ q s ≤ 1) ∧
  (∑ s : Fin m, w s * q s = G.p₀)

/-- Expected sender utility of a public signaling scheme `(w, q)`. -/
def publicUtil {n m : ℕ} (G : MultiReceiverGame n) (w q : Fin m → ℚ) : ℚ :=
  ∑ s : Fin m, w s * G.senderVal (pubAdopt G (q s))

/-- Private correlated scheme induced by a public signaling scheme `(w, q)` via Bayes' rule. -/
def publicToCorr {n m : ℕ} (G : MultiReceiverGame n) (w q : Fin m → ℚ) :
    Bool → Finset (Fin n) → ℚ
  | true, S =>
      (∑ s ∈ Finset.univ.filter (fun s : Fin m => pubAdopt G (q s) = S), w s * q s) / G.p₀
  | false, S =>
      (∑ s ∈ Finset.univ.filter (fun s : Fin m => pubAdopt G (q s) = S), w s * (1 - q s)) /
        (1 - G.p₀)

/-- **Public-to-Private-Correlated Embedding (`public_induces_privCorr`):**
Every public signaling scheme `(w, q)` embeds as a valid private correlated scheme
`publicToCorr G w q` with identical sender utility. -/
theorem public_induces_privCorr {n m : ℕ} (G : MultiReceiverGame n) {w q : Fin m → ℚ}
    (hpub : IsPublicScheme G w q) :
    IsPrivCorrScheme G (publicToCorr G w q) ∧
      privCorrUtil G (publicToCorr G w q) = publicUtil G w q := by
  rcases hpub with ⟨hw0, hw1, hq, hmean⟩
  have hp_pos : 0 < G.p₀ := G.p₀_pos
  have h1p_pos : 0 < 1 - G.p₀ := by linarith [G.p₀_lt_one]
  have hp_ne : G.p₀ ≠ 0 := ne_of_gt hp_pos
  have h1p_ne : 1 - G.p₀ ≠ 0 := ne_of_gt h1p_pos
  have hmean_compl : ∑ s : Fin m, w s * (1 - q s) = 1 - G.p₀ := by
    have : ∑ s : Fin m, w s * (1 - q s) = (∑ s : Fin m, w s) - ∑ s : Fin m, w s * q s := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [this, hw1, hmean]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro θ S
    cases θ
    · exact div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (hw0 s) (by linarith [(hq s).2]))
        h1p_pos.le
    · exact div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (hw0 s) (hq s).1) hp_pos.le
  · intro θ
    cases θ
    · unfold publicToCorr
      rw [← Finset.sum_div,
        Finset.sum_fiberwise_of_maps_to (g := fun s : Fin m => pubAdopt G (q s))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (fun s => w s * (1 - q s)),
        hmean_compl, div_self h1p_ne]
    · unfold publicToCorr
      rw [← Finset.sum_div,
        Finset.sum_fiberwise_of_maps_to (g := fun s : Fin m => pubAdopt G (q s))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (fun s => w s * q s),
        hmean, div_self hp_ne]
  · intro i
    have hL : (1 - G.p₀) * corrMarginal (publicToCorr G w q) false i =
        ∑ s ∈ Finset.univ.filter (fun s : Fin m => G.thresh i ≤ q s), w s * (1 - q s) := by
      unfold corrMarginal publicToCorr
      rw [← Finset.sum_div, mul_div_cancel₀ _ h1p_ne]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun s : Fin m => G.thresh i ≤ q s))
        (t := Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S))
        (g := fun s : Fin m => pubAdopt G (q s))
        (f := fun s => w s * (1 - q s))
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl fun S hS => Finset.sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
      constructor
      · intro heq
        have hi_in : i ∈ pubAdopt G (q s) := heq ▸ hiS
        exact ⟨(Finset.mem_filter.mp hi_in).2, heq⟩
      · exact fun h => h.2
    have hR : G.p₀ * corrMarginal (publicToCorr G w q) true i =
        ∑ s ∈ Finset.univ.filter (fun s : Fin m => G.thresh i ≤ q s), w s * q s := by
      unfold corrMarginal publicToCorr
      rw [← Finset.sum_div, mul_div_cancel₀ _ hp_ne]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun s : Fin m => G.thresh i ≤ q s))
        (t := Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S))
        (g := fun s : Fin m => pubAdopt G (q s))
        (f := fun s => w s * q s)
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl fun S hS => Finset.sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
      constructor
      · intro heq
        have hi_in : i ∈ pubAdopt G (q s) := heq ▸ hiS
        exact ⟨(Finset.mem_filter.mp hi_in).2, heq⟩
      · exact fun h => h.2
    rw [hL, hR, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs => ?_
    have hτ : G.thresh i ≤ q s := (Finset.mem_filter.mp hs).2
    have hw : 0 ≤ w s := hw0 s
    nlinarith
  · unfold privCorrUtil publicToCorr publicUtil
    have hT : G.p₀ * ∑ S : Finset (Fin n),
        ((∑ s ∈ Finset.univ.filter (fun s : Fin m => pubAdopt G (q s) = S), w s * q s) / G.p₀) *
          G.senderVal S =
        ∑ s : Fin m, w s * q s * G.senderVal (pubAdopt G (q s)) := by
      rw [Finset.mul_sum]
      have hrew : ∀ S : Finset (Fin n),
          G.p₀ * (((∑ s ∈ Finset.univ.filter (fun s : Fin m => pubAdopt G (q s) = S),
            w s * q s) / G.p₀) * G.senderVal S) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin m => pubAdopt G (q s) = S),
            w s * q s * G.senderVal (pubAdopt G (q s)) := fun S => by
        rw [← mul_assoc, mul_div_cancel₀ _ hp_ne, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
      simp_rw [hrew]
      exact Finset.sum_fiberwise_of_maps_to (g := fun s : Fin m => pubAdopt G (q s))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        (fun s => w s * q s * G.senderVal (pubAdopt G (q s)))
    have hF : (1 - G.p₀) * ∑ S : Finset (Fin n),
        ((∑ s ∈ Finset.univ.filter (fun s : Fin m => pubAdopt G (q s) = S),
          w s * (1 - q s)) / (1 - G.p₀)) * G.senderVal S =
        ∑ s : Fin m, w s * (1 - q s) * G.senderVal (pubAdopt G (q s)) := by
      rw [Finset.mul_sum]
      have hrew : ∀ S : Finset (Fin n),
          (1 - G.p₀) * (((∑ s ∈ Finset.univ.filter (fun s : Fin m => pubAdopt G (q s) = S),
            w s * (1 - q s)) / (1 - G.p₀)) * G.senderVal S) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin m => pubAdopt G (q s) = S),
            w s * (1 - q s) * G.senderVal (pubAdopt G (q s)) := fun S => by
        rw [← mul_assoc, mul_div_cancel₀ _ h1p_ne, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
      simp_rw [hrew]
      exact Finset.sum_fiberwise_of_maps_to (g := fun s : Fin m => pubAdopt G (q s))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        (fun s => w s * (1 - q s) * G.senderVal (pubAdopt G (q s)))
    rw [hT, hF, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring

/-! ## Section 2: Strict 3-Tier Hierarchy `PrivCorr = 1 > PrivIndep = 7/9 > PubOPT = 1/2` -/

/-- Monotone submodular OR (at-least-one-adopter) sender utility `1_{S ≠ ∅}`. -/
def orSetFn (n : ℕ) (S : Finset (Fin n)) : ℚ :=
  if S.Nonempty then 1 else 0

/-- Parametric `n`-receiver OR game with prior `p₀ = 1 / (n + 1)` and common threshold `τ = 1/2`
(`Babichenko–Barman '17`, `Arieli–Babichenko '19`). At `n = 3`, this gives the exact
`PrivCorr = 1 > PrivIndep = 7/9 > PubOPT = 1/2` hierarchy witness! -/
def orGapGame (n : ℕ) (hn : 1 ≤ n) : MultiReceiverGame n where
  p₀ := 1 / ((n + 1 : ℕ) : ℚ)
  p₀_pos := by positivity
  p₀_lt_one := by
    have h1 : (1 : ℚ) < ((n + 1 : ℕ) : ℚ) := by
      have : 1 < n + 1 := by omega
      exact_mod_cast this
    exact (div_lt_one (by positivity)).mpr h1
  thresh := fun _ => (1 : ℚ) / 2
  thresh_pos := fun _ => by norm_num
  thresh_le_one := fun _ => by norm_num
  senderVal := orSetFn n

/-- General upper bound on `publicUtil` for `orGapGame n`: every public signaling scheme achieves
at most `2 / (n + 1)`. -/
theorem orGap_public_le (n : ℕ) (hn : 1 ≤ n) {m : ℕ} {w q : Fin m → ℚ}
    (hpub : IsPublicScheme (orGapGame n hn) w q) :
    publicUtil (orGapGame n hn) w q ≤ 2 / ((n + 1 : ℕ) : ℚ) := by
  rcases hpub with ⟨hw0, _, hq, hmean⟩
  have hle :
      publicUtil (orGapGame n hn) w q ≤ ∑ s : Fin m, 2 * (w s * q s) := by
    unfold publicUtil
    refine Finset.sum_le_sum fun s _ => ?_
    change w s * (if (pubAdopt (orGapGame n hn) (q s)).Nonempty then (1 : ℚ) else 0) ≤
      2 * (w s * q s)
    by_cases hne : (pubAdopt (orGapGame n hn) (q s)).Nonempty
    · obtain ⟨i, hi⟩ := hne
      have hqi : (1 / 2 : ℚ) ≤ q s := (Finset.mem_filter.mp hi).2
      have hne' : (pubAdopt (orGapGame n hn) (q s)).Nonempty := ⟨i, hi⟩
      simp only [hne', ↓reduceIte, mul_one]
      have hw : 0 ≤ w s := hw0 s
      nlinarith
    · simp only [hne, ↓reduceIte, mul_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (hw0 s) (hq s).1)
  have hsum_eq : ∑ s : Fin m, 2 * (w s * q s) = 2 / ((n + 1 : ℕ) : ℚ) := by
    rw [← Finset.mul_sum, hmean]
    unfold orGapGame
    ring
  linarith

/-- Optimal `2`-signal public scheme for `orGapGame n` attaining `2 / (n + 1)`. -/
def orGapOptPublicW (n : ℕ) : Fin 2 → ℚ :=
  ![2 / ((n + 1 : ℕ) : ℚ), 1 - 2 / ((n + 1 : ℕ) : ℚ)]

/-- Posteriors `(1/2, 0)` for the optimal public scheme of `orGapGame n`. -/
def orGapOptPublicQ : Fin 2 → ℚ := ![1 / 2, 0]

/-- Optimal public attainment `publicUtil = 2 / (n + 1)` on `orGapGame n`. -/
theorem orGap_public_attained (n : ℕ) (hn : 1 ≤ n) :
    IsPublicScheme (orGapGame n hn) (orGapOptPublicW n) orGapOptPublicQ ∧
      publicUtil (orGapGame n hn) (orGapOptPublicW n) orGapOptPublicQ =
        2 / ((n + 1 : ℕ) : ℚ) := by
  have hge2 : (2 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by
    have : 2 ≤ n + 1 := by omega
    exact_mod_cast this
  have hpos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
  have h2le1 : 2 / ((n + 1 : ℕ) : ℚ) ≤ 1 := (div_le_one hpos).mpr hge2
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s
    fin_cases s
    · dsimp [orGapOptPublicW]; positivity
    · dsimp [orGapOptPublicW]; linarith
  · rw [Fin.sum_univ_two]; dsimp [orGapOptPublicW]; ring
  · intro s; fin_cases s <;> (dsimp [orGapOptPublicQ]; norm_num)
  · rw [Fin.sum_univ_two]
    dsimp [orGapOptPublicW, orGapOptPublicQ, orGapGame]
    ring
  · unfold publicUtil
    rw [Fin.sum_univ_two]
    have ha0 : pubAdopt (orGapGame n hn) (orGapOptPublicQ 0) = Finset.univ := by
      ext i; simp [pubAdopt, orGapGame, orGapOptPublicQ]
    have ha1 : pubAdopt (orGapGame n hn) (orGapOptPublicQ 1) = ∅ := by
      ext i
      unfold pubAdopt
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      dsimp [orGapGame, orGapOptPublicQ]
      norm_num
    rw [ha0, ha1]
    dsimp [orGapOptPublicW, orGapGame, orSetFn]
    simp [hne_fin]

/-- Exact independent-private utility formula on `orGapGame n` for any `(α, β)`. -/
theorem orGap_privIndep_formula (n : ℕ) (hn : 1 ≤ n) (α β : Fin n → ℚ) :
    privIndepUtil (orGapGame n hn) α β =
      (1 / ((n + 1 : ℕ) : ℚ)) * (1 - ∏ i : Fin n, (1 - α i)) +
      (1 - 1 / ((n + 1 : ℕ) : ℚ)) * (1 - ∏ i : Fin n, (1 - β i)) := by
  have hsub : ∀ x : Fin n → ℚ,
      ∑ S : Finset (Fin n), ((∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i))) * orSetFn n S =
        1 - ∏ i : Fin n, (1 - x i) := by
    intro x
    have htot := sum_prod_subset_eq_one x
    have hsplit :
        ∑ S : Finset (Fin n), (∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i)) =
          ((∏ i ∈ (∅ : Finset (Fin n)), x i) * (∏ i ∈ (∅ : Finset (Fin n))ᶜ, (1 - x i))) +
          ∑ S ∈ Finset.univ.erase ∅, (∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ ∅)).symm
    have hempty : (∏ i ∈ (∅ : Finset (Fin n)), x i) * (∏ i ∈ (∅ : Finset (Fin n))ᶜ, (1 - x i)) =
        ∏ i : Fin n, (1 - x i) := by
      simp
    have hsum_ne :
        ∑ S : Finset (Fin n), ((∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i))) * orSetFn n S =
          ∑ S ∈ Finset.univ.erase ∅, (∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
      have h0 : ((∏ i ∈ (∅ : Finset (Fin n)), x i) * (∏ i ∈ (∅ : Finset (Fin n))ᶜ, (1 - x i))) *
          orSetFn n ∅ = 0 := by simp [orSetFn]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
      simp [orSetFn, hne]
    rw [hsum_ne]
    linarith
  unfold privIndepUtil privCorrUtil indepToCorr orGapGame
  rw [hsub α, hsub β]

/-- Exact independent-private utility upper bound and attainment on `orGapGame n`:
every independent private scheme achieves at most `1/(n+1) + (n/(n+1)) * (1 - (1 - 1/n)^n)`,
attained by `α_i = 1`, `β_i = 1/n`. -/
theorem orGap_privIndep_exact (n : ℕ) (hn : 1 ≤ n) :
    IsPrivIndepScheme (orGapGame n hn) (fun _ => 1) (fun _ => 1 / (n : ℚ)) ∧
    privIndepUtil (orGapGame n hn) (fun _ => 1) (fun _ => 1 / (n : ℚ)) =
      (1 / ((n + 1 : ℕ) : ℚ)) +
      ((n : ℚ) / ((n + 1 : ℕ) : ℚ)) * (1 - (1 - 1 / (n : ℚ)) ^ n) ∧
    (∀ α β : Fin n → ℚ, IsPrivIndepScheme (orGapGame n hn) α β →
      privIndepUtil (orGapGame n hn) α β ≤
        (1 / ((n + 1 : ℕ) : ℚ)) +
        ((n : ℚ) / ((n + 1 : ℕ) : ℚ)) * (1 - (1 - 1 / (n : ℚ)) ^ n)) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
  have hn1_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hn1_pos
  have h1m : 1 - 1 / ((n + 1 : ℕ) : ℚ) = (n : ℚ) / ((n + 1 : ℕ) : ℚ) := by
    field_simp [hn1_ne]; push_cast; ring
  have h1_le_n : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hinv_le : 1 / (n : ℚ) ≤ 1 := (div_le_one hn_pos).mpr h1_le_n
  refine ⟨⟨fun _ => ⟨by norm_num, le_rfl⟩, fun _ => ⟨by positivity, hinv_le⟩, ?_⟩, ?_, ?_⟩
  · intro i
    dsimp [orGapGame]
    rw [h1m]
    field_simp [hn_ne, hn1_ne]
    ring_nf
    rfl
  · rw [orGap_privIndep_formula n hn, h1m]
    have hp0 : ∏ _i : Fin n, (1 - (1 : ℚ)) = 0 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp [Nat.ne_of_gt hn]
    have hp1 : ∏ _i : Fin n, (1 - 1 / (n : ℚ)) = (1 - 1 / (n : ℚ)) ^ n := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hp0, hp1]
    ring
  · intro α β hind
    rcases hind with ⟨hα, hβ, hob⟩
    rw [orGap_privIndep_formula n hn, h1m]
    have hβ_le : ∀ i : Fin n, β i ≤ 1 / (n : ℚ) := fun i => by
      have hi := hob i
      dsimp [orGapGame] at hi
      rw [h1m] at hi
      have hαi : α i ≤ 1 := (hα i).2
      have h1 : (n : ℚ) / ((n + 1 : ℕ) : ℚ) * β i * (1 / 2) ≤
          1 / ((n + 1 : ℕ) : ℚ) * 1 * (1 - 1 / 2) := by
        have : 1 / ((n + 1 : ℕ) : ℚ) * α i * (1 - 1 / 2) ≤
            1 / ((n + 1 : ℕ) : ℚ) * 1 * (1 - 1 / 2) := by
          have hc : 0 ≤ 1 / ((n + 1 : ℕ) : ℚ) * (1 - 1 / 2 : ℚ) := by positivity
          nlinarith
        linarith
      have h2 : (n : ℚ) * β i ≤ 1 := by
        have hc : (0 : ℚ) < 1 / (2 * ((n + 1 : ℕ) : ℚ)) := by positivity
        have h1' : ((n : ℚ) * β i) * (1 / (2 * ((n + 1 : ℕ) : ℚ))) ≤
            1 * (1 / (2 * ((n + 1 : ℕ) : ℚ))) := by
          have e1 : (n : ℚ) / ((n + 1 : ℕ) : ℚ) * β i * (1 / 2) =
              ((n : ℚ) * β i) * (1 / (2 * ((n + 1 : ℕ) : ℚ))) := by ring
          have e2 : 1 / ((n + 1 : ℕ) : ℚ) * 1 * (1 - 1 / 2) =
              1 * (1 / (2 * ((n + 1 : ℕ) : ℚ))) := by ring
          linarith
        exact le_of_mul_le_mul_right h1' hc
      exact (le_div_iff₀ hn_pos).mpr (by linarith)
    have hprodα : 0 ≤ ∏ i : Fin n, (1 - α i) :=
      Finset.prod_nonneg fun i _ => by linarith [(hα i).2]
    have hprodβ : (1 - 1 / (n : ℚ)) ^ n ≤ ∏ i : Fin n, (1 - β i) := by
      have hconst : (1 - 1 / (n : ℚ)) ^ n = ∏ _i : Fin n, (1 - 1 / (n : ℚ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst]
      have hprod_mono : ∀ (s : Finset (Fin n)) (f g : Fin n → ℚ),
          (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
        intro s f g hf hfg
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
              (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
                  (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
              (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
              (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))
      exact hprod_mono Finset.univ (fun _ => 1 - 1 / (n : ℚ)) (fun i => 1 - β i)
        (fun _ _ => by linarith) (fun i _ => by linarith [hβ_le i])
    have hc1 : 0 ≤ 1 / ((n + 1 : ℕ) : ℚ) := by positivity
    have hc2 : 0 ≤ (n : ℚ) / ((n + 1 : ℕ) : ℚ) := by positivity
    nlinarith

/-- Optimal correlated private scheme for `orGapGame n`: recommends `Finset.univ` in state `true`
and uniformly recommends singleton `{i}` (probability `1/n`) in state `false`, achieving utility `1`. -/
def orGapOptCorr (n : ℕ) : Bool → Finset (Fin n) → ℚ
  | true, S => if S = Finset.univ then 1 else 0
  | false, S => if S.card = 1 then 1 / (n : ℚ) else 0

/-- Optimal private correlated attainment (`= 1`) and universal ceiling (`≤ 1`) on `orGapGame n`. -/
theorem orGap_privCorr_exact (n : ℕ) (hn : 1 ≤ n) :
    IsPrivCorrScheme (orGapGame n hn) (orGapOptCorr n) ∧
    privCorrUtil (orGapGame n hn) (orGapOptCorr n) = 1 ∧
    (∀ φ, IsPrivCorrScheme (orGapGame n hn) φ → privCorrUtil (orGapGame n hn) φ ≤ 1) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
  have hn1_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h1m : 1 - 1 / ((n + 1 : ℕ) : ℚ) = (n : ℚ) / ((n + 1 : ℕ) : ℚ) := by
    field_simp [hn1_ne]; push_cast; ring
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hcard1 : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1)).card = n := by
    have heq : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1) =
        Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.card_eq_one]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨a, ha.symm⟩
      · rintro ⟨a, ha⟩; exact ⟨a, ha.symm⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
      Finset.card_univ, Fintype.card_fin]
  have hsum_false : ∑ S : Finset (Fin n), orGapOptCorr n false S = 1 := by
    unfold orGapOptCorr
    rw [← Finset.sum_filter, Finset.sum_const, hcard1, nsmul_eq_mul]
    field_simp [hn_ne]
  have hmarg_true : ∀ i : Fin n, corrMarginal (orGapOptCorr n) true i = 1 := fun i => by
    unfold corrMarginal orGapOptCorr
    have hmem : (Finset.univ : Finset (Fin n)) ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ i⟩
    rw [Finset.sum_ite_eq']
    simp [hmem]
  have hmarg_false : ∀ i : Fin n, corrMarginal (orGapOptCorr n) false i = 1 / (n : ℚ) := fun i => by
    unfold corrMarginal orGapOptCorr
    rw [← Finset.sum_filter]
    have hsing :
        (Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S)).filter (fun S => S.card = 1) =
          {({i} : Finset (Fin n))} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hcard⟩
        rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
        have hia : i = a := Finset.mem_singleton.mp hi
        subst hia; rfl
      · rintro rfl; exact ⟨Finset.mem_singleton_self i, Finset.card_singleton i⟩
    rw [hsing, Finset.sum_singleton]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro θ S
    cases θ
    · dsimp [orGapOptCorr]; split_ifs <;> positivity
    · dsimp [orGapOptCorr]; split_ifs <;> norm_num
  · intro θ
    cases θ
    · exact hsum_false
    · unfold orGapOptCorr; simp
  · intro i
    rw [hmarg_true i, hmarg_false i]
    dsimp [orGapGame]
    rw [h1m]
    field_simp [hn_ne, hn1_ne]
    ring_nf
    rfl
  · unfold privCorrUtil
    have hT : ∑ S : Finset (Fin n), orGapOptCorr n true S * (orGapGame n hn).senderVal S = 1 := by
      unfold orGapOptCorr orGapGame orSetFn
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hne_fin]
    have hF : ∑ S : Finset (Fin n), orGapOptCorr n false S * (orGapGame n hn).senderVal S = 1 := by
      calc
        ∑ S : Finset (Fin n), orGapOptCorr n false S * (orGapGame n hn).senderVal S
          = ∑ S : Finset (Fin n), orGapOptCorr n false S := by
            refine Finset.sum_congr rfl fun S _ => ?_
            unfold orGapOptCorr orGapGame orSetFn
            by_cases hc : S.card = 1
            · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
              simp [hc, hne]
            · simp [hc]
        _ = 1 := hsum_false
    rw [hT, hF]
    ring
  · intro φ hφ
    rcases hφ with ⟨hnn, hsum, _⟩
    unfold privCorrUtil
    have hle : ∀ θ : Bool,
        ∑ S : Finset (Fin n), φ θ S * (orGapGame n hn).senderVal S ≤ 1 := fun θ => by
      calc
        ∑ S : Finset (Fin n), φ θ S * (orGapGame n hn).senderVal S
          ≤ ∑ S : Finset (Fin n), φ θ S * 1 := by
            refine Finset.sum_le_sum fun S _ =>
              mul_le_mul_of_nonneg_left
                (by change (if S.Nonempty then (1 : ℚ) else 0) ≤ 1; split_ifs <;> norm_num)
                (hnn θ S)
        _ = 1 := by simp [hsum θ]
    have hp0 : 0 ≤ (orGapGame n hn).p₀ := (orGapGame n hn).p₀_pos.le
    have h1p0 : 0 ≤ 1 - (orGapGame n hn).p₀ := by linarith [(orGapGame n hn).p₀_lt_one]
    have h1 := mul_le_mul_of_nonneg_left (hle true) hp0
    have h2 := mul_le_mul_of_nonneg_left (hle false) h1p0
    linarith

/-- **Exact Strict 3-Tier Signaling Hierarchy (`ab19_strict_hierarchy_1_gt_7_9_gt_1_2`):**
On `orGapGame 3` (`n = 3`, `p₀ = 1/4`, `τ = 1/2`, OR sender utility):
- `PubOPT = 1 / 2` (attained and universally upper-bounded),
- `PrivIndepOPT = 7 / 9` (attained and universally upper-bounded),
- `PrivCorrOPT = 1` (attained and universally upper-bounded),
strictly separating **`PrivCorr = 1 > PrivIndep = 7 / 9 > PubOPT = 1 / 2`**! -/
theorem ab19_strict_hierarchy_1_gt_7_9_gt_1_2 :
    let G := orGapGame 3 (by decide)
    -- (1) `PubOPT = 1 / 2`:
    (IsPublicScheme G (orGapOptPublicW 3) orGapOptPublicQ ∧
      publicUtil G (orGapOptPublicW 3) orGapOptPublicQ = 1 / 2 ∧
      ∀ {m : ℕ} (w q : Fin m → ℚ), IsPublicScheme G w q → publicUtil G w q ≤ 1 / 2) ∧
    -- (2) `PrivIndepOPT = 7 / 9`:
    (IsPrivIndepScheme G (fun _ => 1) (fun _ => 1 / 3) ∧
      privIndepUtil G (fun _ => 1) (fun _ => 1 / 3) = 7 / 9 ∧
      ∀ α β : Fin 3 → ℚ, IsPrivIndepScheme G α β → privIndepUtil G α β ≤ 7 / 9) ∧
    -- (3) `PrivCorrOPT = 1`:
    (IsPrivCorrScheme G (orGapOptCorr 3) ∧
      privCorrUtil G (orGapOptCorr 3) = 1 ∧
      ∀ φ, IsPrivCorrScheme G φ → privCorrUtil G φ ≤ 1) ∧
    -- (4) Strict ordering `1 / 2 < 7 / 9 < 1`:
    ((1 / 2 : ℚ) < 7 / 9 ∧ (7 / 9 : ℚ) < 1) := by
  have hpub := orGap_public_attained 3 (by decide)
  have hind := orGap_privIndep_exact 3 (by decide)
  have hcorr := orGap_privCorr_exact 3 (by decide)
  have hpub_val : (2 : ℚ) / ((3 + 1 : ℕ) : ℚ) = 1 / 2 := by norm_num
  have hind_val :
      (1 / ((3 + 1 : ℕ) : ℚ)) +
        ((3 : ℚ) / ((3 + 1 : ℕ) : ℚ)) * (1 - (1 - 1 / (3 : ℚ)) ^ 3) = 7 / 9 := by norm_num
  have h13 : (fun _ : Fin 3 => (1 : ℚ) / ((3 : ℕ) : ℚ)) = (fun _ : Fin 3 => (1 : ℚ) / 3) := by
    funext _; norm_num
  refine ⟨⟨hpub.1, by rw [hpub.2, hpub_val], fun w q h => by
      have := orGap_public_le 3 (by decide) h; linarith⟩,
    ⟨by rw [← h13]; exact hind.1, by rw [← h13, hind.2.1]; exact hind_val, fun α β h => by
      have := hind.2.2 α β h; linarith⟩,
    ⟨hcorr.1, hcorr.2.1, hcorr.2.2⟩,
    by norm_num, by norm_num⟩

/-! ## Section 3: Exact `(n + 1) / 2` Private-vs-Public Signaling Gap -/

/-- **Exact `(n + 1) / 2` Private-vs-Public Gap (`ab19_n_plus_1_over_2_gap`):**
For every `n ≥ 1`, on `orGapGame n`:
- `PubOPT(n) = 2 / (n + 1)`,
- `PrivCorrOPT(n) = 1`,
- Exact private-to-public ratio: `PrivCorrOPT(n) / PubOPT(n) = (n + 1) / 2`. -/
theorem ab19_n_plus_1_over_2_gap (n : ℕ) (hn : 1 ≤ n) :
    IsPublicScheme (orGapGame n hn) (orGapOptPublicW n) orGapOptPublicQ ∧
    publicUtil (orGapGame n hn) (orGapOptPublicW n) orGapOptPublicQ = 2 / ((n + 1 : ℕ) : ℚ) ∧
    (∀ {m : ℕ} (w q : Fin m → ℚ), IsPublicScheme (orGapGame n hn) w q →
      publicUtil (orGapGame n hn) w q ≤ 2 / ((n + 1 : ℕ) : ℚ)) ∧
    IsPrivCorrScheme (orGapGame n hn) (orGapOptCorr n) ∧
    privCorrUtil (orGapGame n hn) (orGapOptCorr n) = 1 ∧
    privCorrUtil (orGapGame n hn) (orGapOptCorr n) /
      publicUtil (orGapGame n hn) (orGapOptPublicW n) orGapOptPublicQ =
        ((n + 1 : ℕ) : ℚ) / 2 := by
  have hpub := orGap_public_attained n hn
  have hcorr := orGap_privCorr_exact n hn
  refine ⟨hpub.1, hpub.2, fun w q h => orGap_public_le n hn h, hcorr.1, hcorr.2.1, ?_⟩
  rw [hcorr.2.1, hpub.2]
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hn1]

/-- **Tightness of the `(n + 1) / 2` Gap for `τ = 1 / 2` OR Utility (`or_gap_le_n_plus_1_over_2`):**
For ANY binary-state `n`-receiver game `G` with `G.thresh = fun _ => 1/2`, `G.senderVal = orSetFn n`,
and `G.p₀ ≤ 1/2`, EVERY private correlated scheme `φ` satisfies
`privCorrUtil G φ ≤ ((n + 1) / 2) * (2 * G.p₀)` (where `2 * G.p₀` is the optimal public value). -/
theorem or_gap_le_n_plus_1_over_2 {n : ℕ} (G : MultiReceiverGame n)
    (hτ : ∀ i, G.thresh i = 1 / 2) (hv : G.senderVal = orSetFn n)
    {φ : Bool → Finset (Fin n) → ℚ} (hφ : IsPrivCorrScheme G φ) :
    privCorrUtil G φ ≤ ((n + 1 : ℕ) : ℚ) * G.p₀ := by
  rcases hφ with ⟨hnn, hsum, hob⟩
  have hT_le : ∑ S : Finset (Fin n), φ true S * G.senderVal S ≤ 1 := by
    calc
      ∑ S : Finset (Fin n), φ true S * G.senderVal S
        ≤ ∑ S : Finset (Fin n), φ true S * 1 := by
          refine Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_left (by rw [hv]; unfold orSetFn; split_ifs <;> norm_num)
              (hnn true S)
      _ = 1 := by simp [hsum true]
  have hF_union :
      ∑ S : Finset (Fin n), φ false S * G.senderVal S ≤
        ∑ i : Fin n, corrMarginal φ false i := by
    have hpt : ∀ S : Finset (Fin n),
        φ false S * G.senderVal S ≤ ∑ i : Fin n, if i ∈ S then φ false S else 0 := fun S => by
      rw [hv]; unfold orSetFn
      by_cases hne : S.Nonempty
      · simp only [hne, ↓reduceIte, mul_one]
        obtain ⟨i₀, hi₀⟩ := hne
        have h1 : φ false S = (if i₀ ∈ S then φ false S else 0) := by simp [hi₀]
        conv_lhs => rw [h1]
        exact Finset.single_le_sum (f := fun i => if i ∈ S then φ false S else 0)
          (fun i _ => by split_ifs <;> [exact hnn false S; exact le_rfl])
          (Finset.mem_univ i₀)
      · simp only [hne, ↓reduceIte, mul_zero]
        exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hnn false S; exact le_rfl]
    calc
      ∑ S : Finset (Fin n), φ false S * G.senderVal S
        ≤ ∑ S : Finset (Fin n), ∑ i : Fin n, if i ∈ S then φ false S else 0 :=
          Finset.sum_le_sum fun S _ => hpt S
      _ = ∑ i : Fin n, ∑ S : Finset (Fin n), if i ∈ S then φ false S else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, corrMarginal φ false i := by
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; rfl
  have hmarg_le : ∀ i : Fin n, (1 - G.p₀) * corrMarginal φ false i ≤ G.p₀ := fun i => by
    have hi := hob i
    rw [hτ i] at hi
    have hmt : corrMarginal φ true i ≤ 1 := by
      unfold corrMarginal
      rw [← hsum true]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => hnn true S
    have hp0 : 0 ≤ G.p₀ := G.p₀_pos.le
    nlinarith
  have hF_bound : (1 - G.p₀) * ∑ S : Finset (Fin n), φ false S * G.senderVal S ≤ (n : ℚ) * G.p₀ := by
    have h1p : 0 ≤ 1 - G.p₀ := by linarith [G.p₀_lt_one]
    calc
      (1 - G.p₀) * ∑ S : Finset (Fin n), φ false S * G.senderVal S
        ≤ (1 - G.p₀) * ∑ i : Fin n, corrMarginal φ false i :=
          mul_le_mul_of_nonneg_left hF_union h1p
      _ = ∑ i : Fin n, (1 - G.p₀) * corrMarginal φ false i := Finset.mul_sum _ _ _
      _ ≤ ∑ _i : Fin n, G.p₀ := Finset.sum_le_sum fun i _ => hmarg_le i
      _ = (n : ℚ) * G.p₀ := by simp [Finset.sum_const]
  unfold privCorrUtil
  have hT_mul : G.p₀ * ∑ S : Finset (Fin n), φ true S * G.senderVal S ≤ G.p₀ :=
    mul_le_of_le_one_right G.p₀_pos.le hT_le
  push_cast
  linarith

/-! ## Section 4: Supermodular Public Optimality vs. Submodular Dichotomy -/

/-- Monotonicity of a set function `v : Finset (Fin n) → ℚ`. -/
def IsMonotoneSetFn {n : ℕ} (v : Finset (Fin n) → ℚ) : Prop :=
  ∀ S T : Finset (Fin n), S ⊆ T → v S ≤ v T

/-- Submodularity of a set function `v : Finset (Fin n) → ℚ` (diminishing marginal returns). -/
def IsSubmodularSetFn {n : ℕ} (v : Finset (Fin n) → ℚ) : Prop :=
  ∀ S T : Finset (Fin n), v (S ∪ T) + v (S ∩ T) ≤ v S + v T

/-- Supermodularity of a set function `v : Finset (Fin n) → ℚ` (increasing marginal returns). -/
def IsSupermodularSetFn {n : ℕ} (v : Finset (Fin n) → ℚ) : Prop :=
  ∀ S T : Finset (Fin n), v S + v T ≤ v (S ∪ T) + v (S ∩ T)

/-- Unanimity (AND) sender utility `v(S) = 1_{S = Finset.univ}`. -/
def andSetFn (n : ℕ) (S : Finset (Fin n)) : ℚ :=
  if S = Finset.univ then 1 else 0

/-- `orSetFn n` is monotone and submodular for every `n`. -/
theorem orSetFn_monotone_submodular (n : ℕ) :
    IsMonotoneSetFn (orSetFn n) ∧ IsSubmodularSetFn (orSetFn n) := by
  refine ⟨?_, ?_⟩
  · intro S T hST
    unfold orSetFn
    by_cases hS : S.Nonempty
    · have hT : T.Nonempty := hS.mono hST
      simp [hS, hT]
    · simp only [hS, ↓reduceIte]; split_ifs <;> norm_num
  · intro S T
    unfold orSetFn
    by_cases hS : S.Nonempty <;> by_cases hT : T.Nonempty
    · have hU : (S ∪ T).Nonempty := hS.mono Finset.subset_union_left
      simp only [hS, hT, hU, ↓reduceIte]
      split_ifs <;> norm_num
    · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst hTe
      simp [hS]
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hSe
      simp [hT]
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst hSe; subst hTe
      simp

/-- `andSetFn n` is monotone and supermodular for every `n`. -/
theorem andSetFn_monotone_supermodular (n : ℕ) :
    IsMonotoneSetFn (andSetFn n) ∧ IsSupermodularSetFn (andSetFn n) := by
  refine ⟨?_, ?_⟩
  · intro S T hST
    unfold andSetFn
    by_cases hS : S = Finset.univ
    · subst hS
      have hT : T = Finset.univ := Finset.univ_subset_iff.mp hST
      simp [hT]
    · simp only [hS, ↓reduceIte]; split_ifs <;> norm_num
  · intro S T
    unfold andSetFn
    by_cases hS : S = Finset.univ <;> by_cases hT : T = Finset.univ
    · subst hS; subst hT; simp
    · subst hS; simp [hT]
    · subst hT; simp [hS]
    · simp only [hS, hT, ↓reduceIte]
      split_ifs <;> norm_num

/-- Prefix subset `prefixSet n k = {i : Fin n | i.val < k}` for telescoping supermodular marginals. -/
def prefixSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val < k)

/-- **Supermodular Prefix-Marginal Domination (`supermodular_le_prefix_marginals`):**
For any supermodular set function `v : Finset (Fin n) → ℚ` and any subset `S : Finset (Fin n)`,
`v S - v ∅ ≤ ∑ i ∈ S, (v (prefixSet n (i.val + 1)) - v (prefixSet n i.val))`. -/
theorem supermodular_le_prefix_marginals {n : ℕ} {v : Finset (Fin n) → ℚ}
    (hsup : IsSupermodularSetFn v) (S : Finset (Fin n)) :
    v S - v ∅ ≤
      ∑ i ∈ S, (v (prefixSet n (i.val + 1)) - v (prefixSet n i.val)) := by
  -- Prove by induction on `k ≤ n` for `S ∩ prefixSet n k`.
  have hind : ∀ k : ℕ, k ≤ n →
      v (S ∩ prefixSet n k) - v ∅ ≤
        ∑ i ∈ S ∩ prefixSet n k, (v (prefixSet n (i.val + 1)) - v (prefixSet n i.val)) := by
    intro k
    induction k with
    | zero =>
        intro _
        have h0 : prefixSet n 0 = ∅ := by ext i; simp [prefixSet]
        simp [h0]
    | succ r ih =>
        intro hr
        have hr_lt : r < n := Nat.lt_of_succ_le hr
        set vr : Fin n := ⟨r, hr_lt⟩
        have hstep : prefixSet n (r + 1) = insert vr (prefixSet n r) ∧ vr ∉ prefixSet n r := by
          refine ⟨?_, ?_⟩
          · ext i
            simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, vr]
            omega
          · simp [prefixSet, vr]
        have hih := ih (Nat.le_of_succ_le hr)
        by_cases hmem : vr ∈ S
        · have hinter : S ∩ prefixSet n (r + 1) = insert vr (S ∩ prefixSet n r) := by
            ext i
            rw [hstep.1]
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hiS, rfl | hiP⟩
              · left; rfl
              · right; exact ⟨hiS, hiP⟩
            · rintro (rfl | ⟨hiS, hiP⟩)
              · exact ⟨hmem, Or.inl rfl⟩
              · exact ⟨hiS, Or.inr hiP⟩
          have hnot_in : vr ∉ S ∩ prefixSet n r := fun h => hstep.2 (Finset.mem_inter.mp h).2
          rw [hinter, Finset.sum_insert hnot_in]
          -- Apply supermodularity to `A = insert vr (S ∩ prefixSet n r)` and `B = prefixSet n r`:
          -- `A ∪ B = prefixSet n (r + 1)` and `A ∩ B = S ∩ prefixSet n r`!
          have hsm := hsup (insert vr (S ∩ prefixSet n r)) (prefixSet n r)
          have hU : insert vr (S ∩ prefixSet n r) ∪ prefixSet n r = prefixSet n (r + 1) := by
            rw [hstep.1]
            ext i
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
            tauto
          have hI : insert vr (S ∩ prefixSet n r) ∩ prefixSet n r = S ∩ prefixSet n r := by
            ext i
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | ⟨hiS, hiP⟩, hiP'⟩
              · exact absurd hiP' hstep.2
              · exact ⟨hiS, hiP⟩
            · rintro ⟨hiS, hiP⟩
              exact ⟨Or.inr ⟨hiS, hiP⟩, hiP⟩
          rw [hU, hI] at hsm
          change v (insert vr (S ∩ prefixSet n r)) - v ∅ ≤
            (v (prefixSet n (r + 1)) - v (prefixSet n r)) +
              ∑ i ∈ S ∩ prefixSet n r, (v (prefixSet n (i.val + 1)) - v (prefixSet n i.val))
          linarith
        · have hinter : S ∩ prefixSet n (r + 1) = S ∩ prefixSet n r := by
            ext i
            rw [hstep.1]
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hiS, rfl | hiP⟩
              · exact absurd hiS hmem
              · exact ⟨hiS, hiP⟩
            · rintro ⟨hiS, hiP⟩
              exact ⟨hiS, Or.inr hiP⟩
          rw [hinter]
          exact hih
  have hall : prefixSet n n = Finset.univ := by
    ext i; simp [prefixSet]
  have hfin := hind n le_rfl
  rw [hall, Finset.inter_univ] at hfin
  exact hfin

/-- Telescoping sum of prefix marginals equals `v Finset.univ - v ∅`. -/
theorem sum_prefix_marginals_eq {n : ℕ} (v : Finset (Fin n) → ℚ) :
    ∑ i : Fin n, (v (prefixSet n (i.val + 1)) - v (prefixSet n i.val)) =
      v Finset.univ - v ∅ := by
  have htel : ∀ k : ℕ, k ≤ n →
      ∑ i ∈ prefixSet n k, (v (prefixSet n (i.val + 1)) - v (prefixSet n i.val)) =
        v (prefixSet n k) - v ∅ := by
    intro k
    induction k with
    | zero =>
        intro _
        have h0 : prefixSet n 0 = ∅ := by ext i; simp [prefixSet]
        simp [h0]
    | succ r ih =>
        intro hr
        have hr_lt : r < n := Nat.lt_of_succ_le hr
        set vr : Fin n := ⟨r, hr_lt⟩
        have hstep : prefixSet n (r + 1) = insert vr (prefixSet n r) ∧ vr ∉ prefixSet n r := by
          refine ⟨?_, ?_⟩
          · ext i
            simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, vr]
            omega
          · simp [prefixSet, vr]
        rw [hstep.1, Finset.sum_insert hstep.2, ih (Nat.le_of_succ_le hr)]
        change (v (prefixSet n (r + 1)) - v (prefixSet n r)) + (v (prefixSet n r) - v ∅) =
          v (insert vr (prefixSet n r)) - v ∅
        rw [← hstep.1]
        ring
  have hall : prefixSet n n = Finset.univ := by
    ext i; simp [prefixSet]
  have hfin := htel n le_rfl
  rw [hall] at hfin
  exact hfin

/-- **`Arieli–Babichenko '19` Theorem 1: Public Signaling Optimality for ALL Monotone Supermodular
Sender Utilities (`ab19_supermodular_public_optimal`):**
For EVERY `n ≥ 1`, EVERY binary-state game `G` with identical thresholds `G.thresh _ = τ₀`
satisfying `G.p₀ < τ₀ ≤ 1`, and EVERY monotone **supermodular** sender utility `G.senderVal`:
1. The explicit `2`-signal public scheme (`yes` at posterior `τ₀` with weight `p₀ / τ₀`, `no` at
   posterior `0` with weight `1 - p₀ / τ₀`) achieves exact sender utility
   `(G.p₀ / τ₀) * G.senderVal Finset.univ + (1 - G.p₀ / τ₀) * G.senderVal ∅`.
2. **EVERY** private correlated signaling scheme `φ` achieves at most this exact public value!
Thus **`PubOPT = PrivCorrOPT`** for all monotone supermodular utilities. -/
theorem ab19_supermodular_public_optimal {n : ℕ} (G : MultiReceiverGame n)
    {τ₀ : ℚ} (hτ : ∀ i, G.thresh i = τ₀) (hpτ : G.p₀ < τ₀) (hτ1 : τ₀ ≤ 1)
    (hmono : IsMonotoneSetFn G.senderVal) (hsup : IsSupermodularSetFn G.senderVal) :
    let wPub : Fin 2 → ℚ := ![G.p₀ / τ₀, 1 - G.p₀ / τ₀]
    let qPub : Fin 2 → ℚ := ![τ₀, 0]
    IsPublicScheme G wPub qPub ∧
    publicUtil G wPub qPub =
      (G.p₀ / τ₀) * G.senderVal Finset.univ + (1 - G.p₀ / τ₀) * G.senderVal ∅ ∧
    (∀ φ, IsPrivCorrScheme G φ → privCorrUtil G φ ≤ publicUtil G wPub qPub) := by
  have hτ_pos : 0 < τ₀ := lt_trans G.p₀_pos hpτ
  have hτ_ne : τ₀ ≠ 0 := ne_of_gt hτ_pos
  have hp_div_le : G.p₀ / τ₀ ≤ 1 := (div_le_one hτ_pos).mpr hpτ.le
  have h1p_pos : 0 < 1 - G.p₀ := by linarith [G.p₀_lt_one]
  let wPub : Fin 2 → ℚ := ![G.p₀ / τ₀, 1 - G.p₀ / τ₀]
  let qPub : Fin 2 → ℚ := ![τ₀, 0]
  have hpub : IsPublicScheme G wPub qPub := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s; fin_cases s
      · dsimp [wPub]; exact div_nonneg G.p₀_pos.le hτ_pos.le
      · dsimp [wPub]; linarith
    · rw [Fin.sum_univ_two]; dsimp [wPub]; ring
    · intro s; fin_cases s
      · dsimp [qPub]; exact ⟨hτ_pos.le, hτ1⟩
      · dsimp [qPub]; norm_num
    · rw [Fin.sum_univ_two]; dsimp [wPub, qPub]; field_simp [hτ_ne]; ring
  have hval : publicUtil G wPub qPub =
      (G.p₀ / τ₀) * G.senderVal Finset.univ + (1 - G.p₀ / τ₀) * G.senderVal ∅ := by
    unfold publicUtil
    rw [Fin.sum_univ_two]
    have ha0 : pubAdopt G (qPub 0) = Finset.univ := by
      ext i
      unfold pubAdopt
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, iff_true]
      dsimp [qPub]
      rw [hτ i]
    have ha1 : pubAdopt G (qPub 1) = ∅ := by
      ext i
      simp only [pubAdopt, qPub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      rw [hτ i]; exact hτ_pos
    rw [ha0, ha1]
    rfl
  refine ⟨hpub, hval, fun φ hφ => ?_⟩
  rw [hval]
  rcases hφ with ⟨hnn, hsum, hob⟩
  -- Define prefix marginals `Δ i = v(prefix(i+1)) - v(prefix i) ≥ 0`.
  let Δ : Fin n → ℚ := fun i =>
    G.senderVal (prefixSet n (i.val + 1)) - G.senderVal (prefixSet n i.val)
  have hΔ_nonneg : ∀ i : Fin n, 0 ≤ Δ i := fun i => by
    have hsub : prefixSet n i.val ⊆ prefixSet n (i.val + 1) := by
      intro j hj
      simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    exact sub_nonneg.mpr (hmono _ _ hsub)
  have hΔ_sum : ∑ i : Fin n, Δ i = G.senderVal Finset.univ - G.senderVal ∅ :=
    sum_prefix_marginals_eq G.senderVal
  -- State `true` bound: `∑ φ true S * v S ≤ v univ`.
  have hT_le : ∑ S : Finset (Fin n), φ true S * G.senderVal S ≤ G.senderVal Finset.univ := by
    calc
      ∑ S : Finset (Fin n), φ true S * G.senderVal S
        ≤ ∑ S : Finset (Fin n), φ true S * G.senderVal Finset.univ :=
          Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_left (hmono S Finset.univ (Finset.subset_univ S)) (hnn true S)
      _ = G.senderVal Finset.univ := by rw [← Finset.sum_mul, hsum true, one_mul]
  -- State `false` bound via supermodular prefix-marginal domination:
  -- `(1 - p₀) * (∑ φ false S * v S - v ∅) ≤ (G.p₀ * (1 - τ₀) / τ₀) * (v univ - v ∅)`.
  have hmarg_le : ∀ i : Fin n, (1 - G.p₀) * corrMarginal φ false i ≤ G.p₀ * (1 - τ₀) / τ₀ := by
    intro i
    have hi := hob i
    rw [hτ i] at hi
    have hmt : corrMarginal φ true i ≤ 1 := by
      unfold corrMarginal
      rw [← hsum true]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => hnn true S
    have h1 : (1 - G.p₀) * corrMarginal φ false i * τ₀ ≤ G.p₀ * (1 - τ₀) := by
      have hnonneg : 0 ≤ G.p₀ * (1 - τ₀) := mul_nonneg G.p₀_pos.le (by linarith)
      have hmul : G.p₀ * corrMarginal φ true i * (1 - τ₀) ≤ G.p₀ * 1 * (1 - τ₀) := by
        have h1m : 0 ≤ 1 - τ₀ := by linarith
        nlinarith [G.p₀_pos]
      linarith
    exact (le_div_iff₀ hτ_pos).mpr h1
  have hF_step :
      ∑ S : Finset (Fin n), φ false S * (G.senderVal S - G.senderVal ∅) ≤
        ∑ i : Fin n, corrMarginal φ false i * Δ i := by
    calc
      ∑ S : Finset (Fin n), φ false S * (G.senderVal S - G.senderVal ∅)
        ≤ ∑ S : Finset (Fin n), φ false S * (∑ i ∈ S, Δ i) :=
          Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_left (supermodular_le_prefix_marginals hsup S) (hnn false S)
      _ = ∑ S : Finset (Fin n), ∑ i : Fin n, if i ∈ S then φ false S * Δ i else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i; simp
      _ = ∑ i : Fin n, ∑ S : Finset (Fin n), if i ∈ S then φ false S * Δ i else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, corrMarginal φ false i * Δ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          rfl
  have hF_mul :
      (1 - G.p₀) * (∑ S : Finset (Fin n), φ false S * G.senderVal S - G.senderVal ∅) ≤
        (G.p₀ * (1 - τ₀) / τ₀) * (G.senderVal Finset.univ - G.senderVal ∅) := by
    have heq_sub :
        ∑ S : Finset (Fin n), φ false S * G.senderVal S - G.senderVal ∅ =
          ∑ S : Finset (Fin n), φ false S * (G.senderVal S - G.senderVal ∅) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum false, one_mul]
    rw [heq_sub]
    calc
      (1 - G.p₀) * ∑ S : Finset (Fin n), φ false S * (G.senderVal S - G.senderVal ∅)
        ≤ (1 - G.p₀) * ∑ i : Fin n, corrMarginal φ false i * Δ i :=
          mul_le_mul_of_nonneg_left hF_step h1p_pos.le
      _ = ∑ i : Fin n, ((1 - G.p₀) * corrMarginal φ false i) * Δ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : Fin n, (G.p₀ * (1 - τ₀) / τ₀) * Δ i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmarg_le i) (hΔ_nonneg i)
      _ = (G.p₀ * (1 - τ₀) / τ₀) * (G.senderVal Finset.univ - G.senderVal ∅) := by
          rw [← Finset.mul_sum, hΔ_sum]
  unfold privCorrUtil
  have hT_mul : G.p₀ * ∑ S : Finset (Fin n), φ true S * G.senderVal S ≤
      G.p₀ * G.senderVal Finset.univ :=
    mul_le_mul_of_nonneg_left hT_le G.p₀_pos.le
  have hcomb :
      G.p₀ * G.senderVal Finset.univ +
        (1 - G.p₀) * G.senderVal ∅ +
        (G.p₀ * (1 - τ₀) / τ₀) * (G.senderVal Finset.univ - G.senderVal ∅) =
      (G.p₀ / τ₀) * G.senderVal Finset.univ + (1 - G.p₀ / τ₀) * G.senderVal ∅ := by
    field_simp [hτ_ne]
    ring
  linarith

/-- **`Arieli–Babichenko '19` Unanimity (`AND`) Heterogeneous-Threshold Public Optimality
(`ab19_unanimity_heterogeneous_public_optimal`):**
For unanimity (`andSetFn n`) even with **heterogeneous** receiver thresholds `G.thresh : Fin n → ℚ`,
if `i₀ : Fin n` attains the maximum threshold `τ_max = G.thresh i₀ > G.p₀`, then public signaling
at posterior `τ_max` achieves exact utility `G.p₀ / τ_max`, and EVERY private correlated scheme `φ`
achieves `≤ G.p₀ / τ_max`! -/
theorem ab19_unanimity_heterogeneous_public_optimal {n : ℕ} (G : MultiReceiverGame n)
    (hv : G.senderVal = andSetFn n) (i₀ : Fin n)
    (hmax : ∀ i : Fin n, G.thresh i ≤ G.thresh i₀) (hpτ : G.p₀ < G.thresh i₀) :
    let τm := G.thresh i₀
    let wPub : Fin 2 → ℚ := ![G.p₀ / τm, 1 - G.p₀ / τm]
    let qPub : Fin 2 → ℚ := ![τm, 0]
    IsPublicScheme G wPub qPub ∧
    publicUtil G wPub qPub = G.p₀ / τm ∧
    (∀ φ, IsPrivCorrScheme G φ → privCorrUtil G φ ≤ G.p₀ / τm) := by
  set τm := G.thresh i₀
  have hτ_pos : 0 < τm := lt_trans G.p₀_pos hpτ
  have hτ_ne : τm ≠ 0 := ne_of_gt hτ_pos
  have hτ1 : τm ≤ 1 := G.thresh_le_one i₀
  have hp_div_le : G.p₀ / τm ≤ 1 := (div_le_one hτ_pos).mpr hpτ.le
  let wPub : Fin 2 → ℚ := ![G.p₀ / τm, 1 - G.p₀ / τm]
  let qPub : Fin 2 → ℚ := ![τm, 0]
  have hpub : IsPublicScheme G wPub qPub := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s; fin_cases s
      · dsimp [wPub]; exact div_nonneg G.p₀_pos.le hτ_pos.le
      · dsimp [wPub]; linarith
    · rw [Fin.sum_univ_two]; dsimp [wPub]; ring
    · intro s; fin_cases s
      · dsimp [qPub]; exact ⟨hτ_pos.le, hτ1⟩
      · dsimp [qPub]; norm_num
    · rw [Fin.sum_univ_two]; dsimp [wPub, qPub]; field_simp [hτ_ne]; ring
  have hval : publicUtil G wPub qPub = G.p₀ / τm := by
    unfold publicUtil
    rw [Fin.sum_univ_two]
    have ha0 : pubAdopt G (qPub 0) = Finset.univ := by
      ext i
      unfold pubAdopt
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, iff_true]
      dsimp [qPub]
      exact hmax i
    have ha1 : pubAdopt G (qPub 1) = ∅ := by
      ext i
      simp only [pubAdopt, qPub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      exact G.thresh_pos i
    have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
      intro heq
      have : i₀ ∈ (∅ : Finset (Fin n)) := heq ▸ Finset.mem_univ i₀
      exact Finset.notMem_empty i₀ this
    rw [ha0, ha1, hv]
    simp [wPub, andSetFn, hne]
  refine ⟨hpub, hval, fun φ hφ => ?_⟩
  rcases hφ with ⟨hnn, hsum, hob⟩
  -- For unanimity, `privCorrUtil G φ = G.p₀ * φ true univ + (1 - G.p₀) * φ false univ`.
  have hutil_eq : privCorrUtil G φ = G.p₀ * φ true Finset.univ + (1 - G.p₀) * φ false Finset.univ := by
    unfold privCorrUtil
    rw [hv]
    simp [andSetFn]
  rw [hutil_eq]
  have hT1 : φ true Finset.univ ≤ 1 := by
    rw [← hsum true]
    exact Finset.single_le_sum (fun S _ => hnn true S) (Finset.mem_univ Finset.univ)
  have hF_le_marg : φ false Finset.univ ≤ corrMarginal φ false i₀ := by
    unfold corrMarginal
    exact Finset.single_le_sum (fun S _ => hnn false S)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ i₀⟩)
  have hT_marg_le : corrMarginal φ true i₀ ≤ 1 := by
    unfold corrMarginal
    rw [← hsum true]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => hnn true S
  have hi₀ := hob i₀
  have h1p_nn : 0 ≤ 1 - G.p₀ := by linarith [G.p₀_lt_one]
  have hF_bound : (1 - G.p₀) * φ false Finset.univ ≤ G.p₀ * (1 - τm) / τm := by
    have hstep1 : (1 - G.p₀) * φ false Finset.univ * τm ≤ (1 - G.p₀) * corrMarginal φ false i₀ * τm :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF_le_marg h1p_nn) hτ_pos.le
    have hstep2 : G.p₀ * corrMarginal φ true i₀ * (1 - τm) ≤ G.p₀ * (1 - τm) := by
      have h1m : 0 ≤ 1 - τm := by linarith
      have hm : G.p₀ * corrMarginal φ true i₀ ≤ G.p₀ :=
        mul_le_of_le_one_right G.p₀_pos.le hT_marg_le
      exact mul_le_mul_of_nonneg_right hm h1m
    exact (le_div_iff₀ hτ_pos).mpr (by linarith)
  have hT_bound : G.p₀ * φ true Finset.univ ≤ G.p₀ :=
    mul_le_of_le_one_right G.p₀_pos.le hT1
  have hid : G.p₀ + G.p₀ * (1 - τm) / τm = G.p₀ / τm := by
    field_simp [hτ_ne]; ring
  linarith

/-- **Submodular vs. Supermodular Signaling Dichotomy (`bb17_ab19_submodular_vs_supermodular_dichotomy`):**
Synthesizes the sharp structural contrast between monotone submodular and monotone supermodular
sender utilities (`Babichenko–Barman '17`, `Arieli–Babichenko '19`):
1. **Submodular (`OR`):** `orSetFn n` is monotone submodular, attains the strict 3-tier hierarchy
   `PrivCorr = 1 > PrivIndep = 7/9 > PubOPT = 1/2` at `n = 3`, and separates private from public
   by exact ratio `(n + 1) / 2` for all `n ≥ 1`.
2. **Supermodular (All monotone supermodular `v`, including `AND`):** Public signaling achieves
   the exact private correlated optimum (`PubOPT = PrivCorrOPT`, gap `= 1`), even with
   heterogeneous receiver thresholds for unanimity (`andSetFn n`). -/
theorem bb17_ab19_submodular_vs_supermodular_dichotomy :
    (∀ n, IsMonotoneSetFn (orSetFn n) ∧ IsSubmodularSetFn (orSetFn n)) ∧
    (∀ n, IsMonotoneSetFn (andSetFn n) ∧ IsSupermodularSetFn (andSetFn n)) ∧
    (publicUtil (orGapGame 3 (by decide)) (orGapOptPublicW 3) orGapOptPublicQ = 1 / 2 ∧
      privIndepUtil (orGapGame 3 (by decide)) (fun _ => 1) (fun _ => 1 / 3) = 7 / 9 ∧
      privCorrUtil (orGapGame 3 (by decide)) (orGapOptCorr 3) = 1) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n),
      privCorrUtil (orGapGame n hn) (orGapOptCorr n) /
        publicUtil (orGapGame n hn) (orGapOptPublicW n) orGapOptPublicQ =
          ((n + 1 : ℕ) : ℚ) / 2) ∧
    (∀ {n : ℕ} (G : MultiReceiverGame n) {τ₀ : ℚ},
      (∀ i, G.thresh i = τ₀) → G.p₀ < τ₀ → τ₀ ≤ 1 →
      IsMonotoneSetFn G.senderVal → IsSupermodularSetFn G.senderVal →
      ∀ φ, IsPrivCorrScheme G φ →
        privCorrUtil G φ ≤ publicUtil G ![G.p₀ / τ₀, 1 - G.p₀ / τ₀] ![τ₀, 0]) :=
  ⟨orSetFn_monotone_submodular,
   andSetFn_monotone_supermodular,
   ⟨ab19_strict_hierarchy_1_gt_7_9_gt_1_2.1.2.1,
    ab19_strict_hierarchy_1_gt_7_9_gt_1_2.2.1.2.1,
    ab19_strict_hierarchy_1_gt_7_9_gt_1_2.2.2.1.2.1⟩,
   fun n hn => (ab19_n_plus_1_over_2_gap n hn).2.2.2.2.2,
   fun {_} G {_} hτ hpτ hτ1 hmono hsup φ hφ =>
     (ab19_supermodular_public_optimal G hτ hpτ hτ1 hmono hsup).2.2 φ hφ⟩

end PNP.PrivateVsPublicPersuasionCore
