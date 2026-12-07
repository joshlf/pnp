/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BrandenHuhLorentzianCore
import PNP.KWWCappedSurrogateAndDutchSearchCore
import PNP.MeasuredContinuousGreedyMatroidCore

/-!
# Singla '18 *The Price of Information*: Frugal Marginal-Index Algorithms, Matroids, & `k`-Systems

This module formalizes **Sahil Singla**'s *Price of Information* (`PoI`) framework
(*Proceedings of the Twenty-Ninth Annual ACM-SIAM Symposium on Discrete Algorithms*, SODA 2018,
`doi:10.1137/1.9781611975031.161`), establishing the general `PoI ≤ α` reduction from
`α`-approximate frugal marginal-index algorithms, exact optimality `PoI(M) = 1` on every finite
matroid, the `PoI ≤ k` upper bound on every `k`-system and `k`-matroid intersection, and exact
rational separation witnesses.

## Related Formalizations & Scope Distinction

- Auction payment frugality ratios in procurement mechanisms are formalized in
  https://github.com/cslib-community/cslib-frontier
  (`CslibFrontier/GameTheory/Mechanism/Frugality.lean`, commit `6eaaf759b3`) — that notion of
  mechanism-design *payment frugality* is strictly distinct from Singla's *frugal marginal-index
  algorithms* formalized here (greedy-like deterministic combinatorial algorithms that commit to
  elements irrevocably using monotone marginal indices `score M i w_i`).

## Main Components

1. **Frugal Marginal-Index Algorithms & General `PoI ≤ α` Reduction (`Section 1`):**
   - Defines `FrugalAlg n ℱ`, offline execution `FrugalAlg.run`, and the online Pandora simulation
     `frugalPandoraPolicy alg B σ`.
   - Proves validity (`frugalPandoraPolicy_valid`), zero exposure (`frugalPandoraPolicy_nonExposed`),
     exact sample-path equality `accepted (frugalPandoraPolicy alg B σ) ω = alg.run κ(ω)`
     (`frugalPandoraPolicy_accepted_eq_run`), and the master reduction
     `singla18_frugal_poi_bound` (`PoI ≤ α`).
2. **Matroids, `k`-Systems, & Unified Abel-Summation Greedy Approximation (`Section 2`):**
   - Defines `IsDownClosed`, `IsMaximalFeasIn`, and `IsKSystem k ℱ`.
   - Proves matroid augmentation (`finMatroid_augmentation`), that every `FinMatroid n` is a
     `1`-system (`finMatroid_isOneSystem`), and that every intersection of `k` matroids is a
     `k`-system (`kMatroidInter_isKSystem`).
   - Proves via discrete Abel summation over threshold level sets that greedy is a
     `k`-approximation on every `k`-system (`greedyFrugalAlg_ksystem_approx`), yielding exact
     matroid optimality `PoI(M) = 1` (`singla18_matroid_poi_eq_one`), `PoI ≤ k` on every
     `k`-system (`singla18_ksystem_poi_le_k`), and `PoI ≤ k` on every `k`-matroid intersection
     (`singla18_kmatroid_poi_le_k`).
3. **Sharp Rational Separation Witnesses (`Section 3`):**
   - **Matroid exactness (`mk3_matroid_poi_seven_over_seven_witness`):** On the graphic matroid
     `M(K_3)` (`3` edges, rank `2`), `freeInfoSurrogateOpt = 7`, greedy Pandora achieves `7`, and
     `PoI(M(K_3)) = 7 / 7 = 1`.
   - **`2`-Matroid intersection strict gap (`p4_two_matroid_poi_23_22_witness`):** On bipartite
     `P_4` matchings (`2`-matroid intersection on `3` edges), `freeInfoSurrogateOpt = 23 / 4`,
     an explicit optimal adaptive policy achieves `11 / 2`, and the exact Bellman DP upper bound
     certifies `∀ π, π.Valid → π.expectUtility ≤ 11 / 2`, yielding exact
     `PoI = (23 / 4) / (11 / 2) = 23 / 22 > 1` (strictly separating `2`-matroid intersection from
     single matroids).
-/

set_option autoImplicit false

namespace PNP.SinglaPriceOfInformationFrugalCore

open scoped BigOperators
open PNP.BrandenHuhLorentzianCore
  (FinMatroid IsMConvexSupport isMConvexList isMConvexList_sound isHomogList isHomogList_sound
   listBases_nonempty)
open PNP.MeasuredContinuousGreedyMatroidCore (IsCommonIndep)
open PNP.KWWCappedSurrogateAndDutchSearchCore
  (ProbDist prodDist coordSlice condExpect condExpect_empty condExpect_univ condExpect_insert
   PandoraBox bernoulliBox bernoulliBox_reservationValue SearchPolicy
   kww_non_exposure_eq kww_free_info_surrogate_upper_bound maxFeasibleSum sum_le_maxFeasibleSum
   maxFeasibleSum_le maxFeasibleSum_nonneg freeInfoSurrogateOpt bellmanVal
   bellmanVal_ge_policy_utility argmaxFin argmaxFin_mem argmaxFin_ge)

/-! ## Section 1: Singla '18 Frugal Marginal-Index Algorithms & General `PoI ≤ α` Reduction -/

section FrugalReduction

/-- Helper: `argmaxFin` breaks ties by smallest `Fin n` index. -/
theorem argmaxFin_le_of_eq {n : ℕ} (key : Fin n → ℝ) (U : Finset (Fin n)) (hU : U.Nonempty)
    {j : Fin n} (hj : j ∈ U) (heq : key j = key (argmaxFin key U hU)) :
    argmaxFin key U hU ≤ j := by
  unfold argmaxFin
  have hsup : key (argmaxFin key U hU) = U.sup' hU key := by
    unfold argmaxFin
    have hmem := Finset.min'_mem (U.filter fun i => key i = U.sup' hU key) (by
      obtain ⟨i, hi, him⟩ := Finset.exists_mem_eq_sup' hU key
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, him.symm⟩⟩)
    exact (Finset.mem_filter.mp hmem).2
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj, heq.trans hsup⟩)

/-- Helper: if `k₁ ≤ k₂` pointwise on `U`, and the `argmaxFin` of `k₂` satisfies `k₁ i* = k₂ i*`,
then `i*` is identically the `argmaxFin` of `k₁` on `U` (preserving exact tie-breaking!). -/
theorem argmaxFin_eq_of_le_and_eq {n : ℕ} {k₁ k₂ : Fin n → ℝ} {U : Finset (Fin n)}
    (hU : U.Nonempty) (hle : ∀ j ∈ U, k₁ j ≤ k₂ j)
    (heq : k₁ (argmaxFin k₂ U hU) = k₂ (argmaxFin k₂ U hU)) :
    argmaxFin k₁ U hU = argmaxFin k₂ U hU := by
  set i₂ := argmaxFin k₂ U hU
  set i₁ := argmaxFin k₁ U hU
  have hi₂U : i₂ ∈ U := argmaxFin_mem k₂ U hU
  have hi₁U : i₁ ∈ U := argmaxFin_mem k₁ U hU
  have h1 : k₁ i₁ ≤ k₁ i₂ := by
    calc k₁ i₁ ≤ k₂ i₁ := hle i₁ hi₁U
      _ ≤ k₂ i₂ := argmaxFin_ge k₂ U hU hi₁U
      _ = k₁ i₂ := heq.symm
  have h2 : k₁ i₂ ≤ k₁ i₁ := argmaxFin_ge k₁ U hU hi₂U
  have hk1_eq : k₁ i₁ = k₁ i₂ := le_antisymm h1 h2
  have hk2_eq : k₂ i₁ = k₂ i₂ := by
    apply le_antisymm (argmaxFin_ge k₂ U hU hi₁U)
    calc k₂ i₂ = k₁ i₂ := heq.symm
      _ = k₁ i₁ := hk1_eq.symm
      _ ≤ k₂ i₁ := hle i₁ hi₁U
  exact le_antisymm
    (argmaxFin_le_of_eq k₁ U hU hi₂U hk1_eq.symm)
    (argmaxFin_le_of_eq k₂ U hU hi₁U hk2_eq)

/-- A **Singla '18 frugal marginal-index algorithm** over a finite feasibility family `ℱ`:
at each step with accepted set `M`, it evaluates a monotone marginal score `score M i w_i` on
each feasible remaining candidate `i ∉ M` (`ℱ (insert i M)`), selecting the highest positive
score (with deterministic smallest-index tie-breaking) and never reconsidering skipped elements. -/
structure FrugalAlg (n : ℕ) (ℱ : Finset (Fin n) → Prop) [DecidablePred ℱ] where
  -- The empty set is feasible.
  empty_feas : ℱ ∅
  -- Marginal index `score M i x` for candidate `i` given accepted set `M` and element weight `x`.
  score : Finset (Fin n) → Fin n → ℝ → ℝ
  -- Monotonicity of the marginal score in the element's own weight.
  score_mono : ∀ M i, Monotone (score M i)

/-- Remaining feasible candidate elements that can be added to `M`. -/
def FrugalAlg.cands {n : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (_alg : FrugalAlg n ℱ) (M : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i ∉ M ∧ ℱ (insert i M)

/-- Helper: inserting a new element strictly decreases `n - M.card`. -/
theorem card_compl_insert_lt {n : ℕ} {M : Finset (Fin n)} {i : Fin n} (hi : i ∉ M) :
    n - (insert i M).card < n - M.card := by
  have hle : (insert i M).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (insert i M)
  rw [Finset.card_insert_of_notMem hi] at hle ⊢
  omega

/-- Offline execution of `alg` starting from accepted set `M` on weight vector `w`. -/
noncomputable def FrugalAlg.runFrom {n : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (w : Fin n → ℝ) (M : Finset (Fin n)) : Finset (Fin n) :=
  let C := alg.cands M
  if hC : C.Nonempty then
    let i := argmaxFin (fun j => alg.score M j (w j)) C hC
    if alg.score M i (w i) ≤ 0 then
      M
    else
      have _ : n - (insert i M).card < n - M.card :=
        card_compl_insert_lt (Finset.mem_filter.mp (argmaxFin_mem _ C hC)).2.1
      alg.runFrom w (insert i M)
  else
    M
termination_by n - M.card

/-- Offline execution of `alg` on weight vector `w` starting from `∅`. -/
noncomputable def FrugalAlg.run {n : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (w : Fin n → ℝ) : Finset (Fin n) :=
  alg.runFrom w ∅

/-- `alg.runFrom w M` preserves feasibility whenever `ℱ M`. -/
theorem FrugalAlg.runFrom_feasible {n : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (w : Fin n → ℝ) :
    ∀ M : Finset (Fin n), ℱ M → ℱ (alg.runFrom w M) := by
  intro M
  induction hrem : n - M.card using Nat.strong_induction_on generalizing M with
  | h k ih =>
      intro hM
      rw [FrugalAlg.runFrom.eq_def]
      by_cases hC : (alg.cands M).Nonempty
      · simp only [hC, ↓reduceDIte]
        set i := argmaxFin (fun j => alg.score M j (w j)) (alg.cands M) hC
        by_cases hstop : alg.score M i (w i) ≤ 0
        · simp only [hstop, ↓reduceIte]; exact hM
        · simp only [hstop, ↓reduceIte]
          have hiC := Finset.mem_filter.mp (argmaxFin_mem (fun j => alg.score M j (w j))
            (alg.cands M) hC)
          exact ih (n - (insert i M).card) (hrem ▸ card_compl_insert_lt hiC.2.1)
            (insert i M) rfl hiC.2.2
      · simp only [hC, ↓reduceDIte]; exact hM

/-- `alg.run w` always outputs a feasible set in `ℱ`. -/
theorem FrugalAlg.run_feasible {n : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (w : Fin n → ℝ) : ℱ (alg.run w) :=
  alg.runFrom_feasible w ∅ alg.empty_feas

/-- `α`-approximation predicate for a frugal algorithm `alg` on weight vectors. -/
def FrugalAlg.IsApprox {n : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (α : ℝ) : Prop :=
  ∀ w : Fin n → ℝ, maxFeasibleSum ℱ alg.empty_feas w ≤ α * ∑ i ∈ alg.run w, w i

/-- Recursive online Pandora simulation of `alg`: maintains accepted set `M` (`ℱ M`), remaining
unopened boxes `U`, and observed realizations `obs` on `Uᶜ`. Unopened boxes are scored at their
optimistic cap `σ_i`, opened boxes at their realized cap `κ_i = min(X_i, σ_i)`. -/
noncomputable def frugalPandoraAux {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ)
    (M : Finset (Fin n)) (hM : ℱ M) (U : Finset (Fin n)) (obs : ∀ i : Fin n, Ω i) :
    SearchPolicy n Ω ℱ :=
  if hC : (alg.cands M).Nonempty then
    let effVal : Fin n → ℝ := fun j => if j ∈ U then σ j else (B j).cappedVal (σ j) (obs j)
    let i := argmaxFin (fun j => alg.score M j (effVal j)) (alg.cands M) hC
    if alg.score M i (effVal i) ≤ 0 then
      .stop M hM
    else if hiU : i ∈ U then
      .probe i fun x =>
        if σ i ≤ (B i).val x then
          have hiC : i ∈ alg.cands M := argmaxFin_mem _ (alg.cands M) hC
          have hi_not_M : i ∉ M := (Finset.mem_filter.mp hiC).2.1
          have hi_feas : ℱ (insert i M) := (Finset.mem_filter.mp hiC).2.2
          have _ : n - (insert i M).card + (U.erase i).card < n - M.card + U.card := by
            have h1 := card_compl_insert_lt hi_not_M
            have h2 := Finset.card_erase_lt_of_mem hiU
            omega
          frugalPandoraAux alg B σ (insert i M) hi_feas (U.erase i) (Function.update obs i x)
        else
          have _ : (U.erase i).card < U.card := Finset.card_erase_lt_of_mem hiU
          frugalPandoraAux alg B σ M hM (U.erase i) (Function.update obs i x)
    else
      have hiC : i ∈ alg.cands M := argmaxFin_mem _ (alg.cands M) hC
      have hi_not_M : i ∉ M := (Finset.mem_filter.mp hiC).2.1
      have hi_feas : ℱ (insert i M) := (Finset.mem_filter.mp hiC).2.2
      have _ : n - (insert i M).card < n - M.card := card_compl_insert_lt hi_not_M
      frugalPandoraAux alg B σ (insert i M) hi_feas U obs
  else
    .stop M hM
termination_by (n - M.card) + U.card
decreasing_by
  all_goals
    first
    | exact Nat.add_lt_add (card_compl_insert_lt hi_not_M) (Finset.card_erase_lt_of_mem hiU)
    | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem hiU) _
    | exact Nat.add_lt_add_right (card_compl_insert_lt hi_not_M) _

/-- **Singla '18 Frugal-to-Pandora Online Policy (`frugalPandoraPolicy`):**
Converts any monotone frugal marginal-index algorithm `alg` into an adaptive Pandora's Box search
policy starting from `M = ∅`, `U = Finset.univ`. -/
noncomputable def frugalPandoraPolicy {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ) :
    SearchPolicy n Ω ℱ :=
  frugalPandoraAux alg B σ ∅ alg.empty_feas Finset.univ (fun i => Classical.arbitrary (Ω i))

private theorem frugalPandoraAux_valid {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ) :
    ∀ (M : Finset (Fin n)) (hM : ℱ M) (U : Finset (Fin n)) (obs : ∀ i : Fin n, Ω i),
      M ⊆ Uᶜ → (frugalPandoraAux alg B σ M hM U obs).ValidFrom Uᶜ := by
  intro M hM U
  induction hmeas : (n - M.card) + U.card using Nat.strong_induction_on generalizing M U with
  | h k ih =>
      intro obs hMU
      rw [frugalPandoraAux.eq_def]
      by_cases hC : (alg.cands M).Nonempty
      · simp only [hC, ↓reduceDIte]
        set effVal : Fin n → ℝ := fun j => if j ∈ U then σ j else (B j).cappedVal (σ j) (obs j)
        set i := argmaxFin (fun j => alg.score M j (effVal j)) (alg.cands M) hC
        by_cases hstop : alg.score M i (effVal i) ≤ 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hstop h)]; exact hMU
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hstop)]
          have hiC := Finset.mem_filter.mp
            (argmaxFin_mem (fun j => alg.score M j (effVal j)) (alg.cands M) hC)
          have hi_not_M : i ∉ M := hiC.2.1
          have hi_feas : ℱ (insert i M) := hiC.2.2
          by_cases hiU : i ∈ U
          · rw [dite_eq_left_of_eq_true (eq_true hiU)]
            have hi_not_compl : i ∉ Uᶜ := by simpa using hiU
            have hcompl : insert i Uᶜ = (U.erase i)ᶜ := by
              ext j; simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_erase, not_and]
              by_cases hji : j = i
              · simp [hji]
              · simp [hji]
            refine ⟨hi_not_compl, fun x => ?_⟩
            dsimp only
            by_cases hacc : σ i ≤ (B i).val x
            · rw [ite_eq_left_iff.mpr (fun h => absurd hacc h)]
              rw [hcompl]
              have hlt : (n - (insert i M).card) + (U.erase i).card < k := by
                have h1 := card_compl_insert_lt hi_not_M
                have h2 := Finset.card_erase_lt_of_mem hiU
                omega
              have hsub : insert i M ⊆ (U.erase i)ᶜ := by
                rw [← hcompl]
                exact Finset.insert_subset_insert i hMU
              exact ih _ hlt (insert i M) hi_feas (U.erase i) rfl (Function.update obs i x) hsub
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hacc)]
              rw [hcompl]
              have hlt : (n - M.card) + (U.erase i).card < k := by
                have h2 := Finset.card_erase_lt_of_mem hiU
                omega
              have hsub : M ⊆ (U.erase i)ᶜ := by
                rw [← hcompl]
                exact hMU.trans (Finset.subset_insert i Uᶜ)
              exact ih _ hlt M hM (U.erase i) rfl (Function.update obs i x) hsub
          · rw [dite_eq_right_of_eq_false (eq_false hiU)]
            have hlt : (n - (insert i M).card) + U.card < k := by
              have h1 := card_compl_insert_lt hi_not_M
              omega
            have hsub : insert i M ⊆ Uᶜ := Finset.insert_subset (Finset.mem_compl.mpr hiU) hMU
            exact ih _ hlt (insert i M) hi_feas U rfl obs hsub
      · simp only [hC, ↓reduceDIte]; exact hMU

/-- `frugalPandoraPolicy` is a valid adaptive search policy. -/
theorem frugalPandoraPolicy_valid {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ) :
    (frugalPandoraPolicy alg B σ).Valid := by
  unfold SearchPolicy.Valid frugalPandoraPolicy
  have h := frugalPandoraAux_valid alg B σ ∅ alg.empty_feas Finset.univ
    (fun i => Classical.arbitrary (Ω i)) (Finset.empty_subset _)
  simpa using h

private theorem frugalPandoraAux_spec {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ)
    (ω : ∀ i : Fin n, Ω i) :
    ∀ (M : Finset (Fin n)) (hM : ℱ M) (U : Finset (Fin n)) (obs : ∀ i : Fin n, Ω i),
      M ⊆ Uᶜ →
      (∀ j ∈ Uᶜ, obs j = ω j) →
      (∀ j ∈ Uᶜ \ M, (B j).val (ω j) ≤ σ j) →
      (frugalPandoraAux alg B σ M hM U obs).accepted ω =
        alg.runFrom (fun j => (B j).cappedVal (σ j) (ω j)) M ∧
      (∀ j ∈ (frugalPandoraAux alg B σ M hM U obs).inspected ω \
          (frugalPandoraAux alg B σ M hM U obs).accepted ω,
          (B j).val (ω j) ≤ σ j) := by
  intro M hM U
  induction hmeas : (n - M.card) + U.card using Nat.strong_induction_on generalizing M U with
  | h k ih =>
      intro obs hMU hobs hnoexp
      set κ : Fin n → ℝ := fun j => (B j).cappedVal (σ j) (ω j)
      rw [frugalPandoraAux.eq_def]
      by_cases hC : (alg.cands M).Nonempty
      · simp only [hC, ↓reduceDIte]
        set effVal : Fin n → ℝ := fun j => if j ∈ U then σ j else (B j).cappedVal (σ j) (obs j)
        set i := argmaxFin (fun j => alg.score M j (effVal j)) (alg.cands M) hC
        have hle_eff : ∀ j : Fin n, alg.score M j (κ j) ≤ alg.score M j (effVal j) := fun j => by
          apply alg.score_mono M j
          dsimp only [effVal, κ]
          by_cases hjU : j ∈ U
          · simp only [hjU, ↓reduceIte]; exact min_le_right _ _
          · simp only [hjU, ↓reduceIte]
            rw [hobs j (Finset.mem_compl.mpr hjU)]
        by_cases hstop : alg.score M i (effVal i) ≤ 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hstop h)]
          refine ⟨?_, fun j hj => by simp [SearchPolicy.inspected] at hj⟩
          rw [FrugalAlg.runFrom.eq_def]
          simp only [hC, ↓reduceDIte]
          set iκ := argmaxFin (fun j => alg.score M j (κ j)) (alg.cands M) hC
          have hiκ_le : alg.score M iκ (κ iκ) ≤ 0 := by
            have hiκC : iκ ∈ alg.cands M := argmaxFin_mem _ _ hC
            calc alg.score M iκ (κ iκ) ≤ alg.score M iκ (effVal iκ) := hle_eff iκ
              _ ≤ alg.score M i (effVal i) :=
                  argmaxFin_ge (fun j => alg.score M j (effVal j)) (alg.cands M) hC hiκC
              _ ≤ 0 := hstop
          simp only [SearchPolicy.accepted, hiκ_le, ↓reduceIte]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hstop)]
          have hiC := Finset.mem_filter.mp
            (argmaxFin_mem (fun j => alg.score M j (effVal j)) (alg.cands M) hC)
          have hi_not_M : i ∉ M := hiC.2.1
          have hi_feas : ℱ (insert i M) := hiC.2.2
          by_cases hiU : i ∈ U
          · rw [dite_eq_left_of_eq_true (eq_true hiU)]
            simp only [SearchPolicy.accepted, SearchPolicy.inspected]
            have hcompl : insert i Uᶜ = (U.erase i)ᶜ := by
              ext j; simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_erase, not_and]
              by_cases hji : j = i
              · simp [hji]
              · simp [hji]
            have hobs' : ∀ j ∈ (U.erase i)ᶜ, Function.update obs i (ω i) j = ω j := by
              intro j hj
              rw [← hcompl, Finset.mem_insert] at hj
              rcases hj with rfl | hjc
              · simp
              · by_cases hji : j = i
                · subst hji; simp
                · rw [Function.update_of_ne hji]; exact hobs j hjc
            by_cases hacc : σ i ≤ (B i).val (ω i)
            · rw [ite_eq_left_iff.mpr (fun h => absurd hacc h)]
              have hκi : κ i = effVal i := by
                dsimp only [κ, effVal, PandoraBox.cappedVal]
                simp only [hiU, ↓reduceIte]
                exact min_eq_right hacc
              have hi_eq : argmaxFin (fun j => alg.score M j (κ j)) (alg.cands M) hC = i :=
                argmaxFin_eq_of_le_and_eq hC (fun j _ => hle_eff j) (by rw [hκi])
              have hrun_step : alg.runFrom κ M = alg.runFrom κ (insert i M) := by
                rw [FrugalAlg.runFrom.eq_def]
                simp only [hC, ↓reduceDIte, hi_eq, hκi, hstop, ↓reduceIte]
              have hlt : (n - (insert i M).card) + (U.erase i).card < k := by
                have h1 := card_compl_insert_lt hi_not_M
                have h2 := Finset.card_erase_lt_of_mem hiU
                omega
              have hsub : insert i M ⊆ (U.erase i)ᶜ := by
                rw [← hcompl]; exact Finset.insert_subset_insert i hMU
              have hnoexp' : ∀ j ∈ (U.erase i)ᶜ \ insert i M, (B j).val (ω j) ≤ σ j := by
                intro j hj
                rw [Finset.mem_sdiff, ← hcompl, Finset.mem_insert, Finset.mem_insert] at hj
                have hjne : j ≠ i := fun h => hj.2 (Or.inl h)
                have hjc : j ∈ Uᶜ := hj.1.resolve_left hjne
                have hjM : j ∉ M := fun h => hj.2 (Or.inr h)
                exact hnoexp j (Finset.mem_sdiff.mpr ⟨hjc, hjM⟩)
              have hstep := ih _ hlt (insert i M) hi_feas (U.erase i) rfl
                (Function.update obs i (ω i)) hsub hobs' hnoexp'
              refine ⟨hstep.1.trans hrun_step.symm, fun j hj => ?_⟩
              -- Note `i ∈ accepted` because `i ∈ insert i M ⊆ runFrom κ (insert i M)`!
              have hi_in_run : i ∈ alg.runFrom κ (insert i M) := by
                have hmono_run : ∀ A, A ⊆ alg.runFrom κ A := by
                  intro A
                  induction hA : n - A.card using Nat.strong_induction_on generalizing A with
                  | h m ihm =>
                      rw [FrugalAlg.runFrom.eq_def]
                      by_cases hCA : (alg.cands A).Nonempty
                      · simp only [hCA, ↓reduceDIte]
                        set a := argmaxFin (fun j => alg.score A j (κ j)) (alg.cands A) hCA
                        by_cases hs : alg.score A a (κ a) ≤ 0
                        · simp only [hs, ↓reduceIte]; exact Finset.Subset.rfl
                        · simp only [hs, ↓reduceIte]
                          have haC := Finset.mem_filter.mp
                            (argmaxFin_mem (fun j => alg.score A j (κ j)) (alg.cands A) hCA)
                          exact (Finset.subset_insert a A).trans
                            (ihm _ (hA ▸ card_compl_insert_lt haC.2.1) (insert a A) rfl)
                      · simp only [hCA, ↓reduceDIte]; exact Finset.Subset.rfl
                exact hmono_run (insert i M) (Finset.mem_insert_self i M)
              simp only [Finset.mem_sdiff, Finset.mem_insert] at hj
              rcases hj with ⟨rfl | hj_rest, hj_nacc⟩
              · exact absurd (hstep.1.symm ▸ hi_in_run) hj_nacc
              · exact hstep.2 j (Finset.mem_sdiff.mpr ⟨hj_rest, hj_nacc⟩)
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hacc)]
              push Not at hacc
              have hlt : (n - M.card) + (U.erase i).card < k := by
                have h2 := Finset.card_erase_lt_of_mem hiU
                omega
              have hsub : M ⊆ (U.erase i)ᶜ := by
                rw [← hcompl]; exact hMU.trans (Finset.subset_insert i Uᶜ)
              have hnoexp' : ∀ j ∈ (U.erase i)ᶜ \ M, (B j).val (ω j) ≤ σ j := by
                intro j hj
                rw [Finset.mem_sdiff, ← hcompl, Finset.mem_insert] at hj
                rcases hj.1 with rfl | hjc
                · exact hacc.le
                · exact hnoexp j (Finset.mem_sdiff.mpr ⟨hjc, hj.2⟩)
              have hstep := ih _ hlt M hM (U.erase i) rfl
                (Function.update obs i (ω i)) hsub hobs' hnoexp'
              refine ⟨hstep.1, fun j hj => ?_⟩
              simp only [Finset.mem_sdiff, Finset.mem_insert] at hj
              rcases hj with ⟨rfl | hj_rest, hj_nacc⟩
              · exact hacc.le
              · exact hstep.2 j (Finset.mem_sdiff.mpr ⟨hj_rest, hj_nacc⟩)
          · rw [dite_eq_right_of_eq_false (eq_false hiU)]
            have hκi : κ i = effVal i := by
              dsimp only [κ, effVal]
              simp only [hiU, ↓reduceIte]
              rw [hobs i (Finset.mem_compl.mpr hiU)]
            have hi_eq : argmaxFin (fun j => alg.score M j (κ j)) (alg.cands M) hC = i :=
              argmaxFin_eq_of_le_and_eq hC (fun j _ => hle_eff j) (by rw [hκi])
            have hrun_step : alg.runFrom κ M = alg.runFrom κ (insert i M) := by
              rw [FrugalAlg.runFrom.eq_def]
              simp only [hC, ↓reduceDIte, hi_eq, hκi, hstop, ↓reduceIte]
            have hlt : (n - (insert i M).card) + U.card < k := by
              have h1 := card_compl_insert_lt hi_not_M
              omega
            have hsub : insert i M ⊆ Uᶜ := Finset.insert_subset (Finset.mem_compl.mpr hiU) hMU
            have hnoexp' : ∀ j ∈ Uᶜ \ insert i M, (B j).val (ω j) ≤ σ j := fun j hj =>
              hnoexp j (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
                fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert_of_mem h)⟩)
            have hstep := ih _ hlt (insert i M) hi_feas U rfl obs hsub hobs hnoexp'
            exact ⟨hstep.1.trans hrun_step.symm, hstep.2⟩
      · simp only [hC, ↓reduceDIte]
        refine ⟨?_, fun j hj => by simp [SearchPolicy.inspected] at hj⟩
        rw [FrugalAlg.runFrom.eq_def]
        simp [hC, SearchPolicy.accepted]

/-- Exact sample-path equivalence: on every outcome `ω`, `frugalPandoraPolicy alg B σ` accepts
identically the offline frugal output `alg.run (fun i => κ_i(ω_i))`. -/
theorem frugalPandoraPolicy_accepted_eq_run {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ)
    (ω : ∀ i : Fin n, Ω i) :
    (frugalPandoraPolicy alg B σ).accepted ω =
      alg.run (fun i => (B i).cappedVal (σ i) (ω i)) :=
  (frugalPandoraAux_spec alg B σ ω ∅ alg.empty_feas Finset.univ
    (fun i => Classical.arbitrary (Ω i)) (Finset.empty_subset _)
    (fun _ h => by simp at h) (fun _ h => by simp at h)).1

/-- Zero exposure: `frugalPandoraPolicy alg B σ` is non-exposed on every outcome. -/
theorem frugalPandoraPolicy_nonExposed {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ) :
    (frugalPandoraPolicy alg B σ).NonExposed B σ := fun ω =>
  (frugalPandoraAux_spec alg B σ ω ∅ alg.empty_feas Finset.univ
    (fun i => Classical.arbitrary (Ω i)) (Finset.empty_subset _)
    (fun _ h => by simp at h) (fun _ h => by simp at h)).2

/-- **Singla '18 Master Frugal Reduction (`singla18_frugal_poi_bound`):**
For any `α`-approximate monotone frugal algorithm `alg` over `ℱ` and any independent Pandora boxes
`B` with reservation values `σ`, the online policy `frugalPandoraPolicy alg B σ` achieves:
1. `freeInfoSurrogateOpt B σ ℱ alg.empty_feas ≤ α * expectUtility (frugalPandoraPolicy alg B σ)`
   (i.e. `PoI ≤ α`), and
2. `π.expectUtility B ≤ α * expectUtility (frugalPandoraPolicy alg B σ)` for every valid adaptive
   search policy `π`. -/
theorem singla18_frugal_poi_bound {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) {α : ℝ} (happrox : alg.IsApprox α)
    (B : ∀ i : Fin n, PandoraBox (Ω i)) {σ : Fin n → ℝ}
    (hσ : ∀ i, (B i).IsReservationValue (σ i)) :
    freeInfoSurrogateOpt B σ ℱ alg.empty_feas ≤
      α * (frugalPandoraPolicy alg B σ).expectUtility B ∧
    ∀ π : SearchPolicy n Ω ℱ, π.Valid →
      π.expectUtility B ≤ α * (frugalPandoraPolicy alg B σ).expectUtility B := by
  have heq : (frugalPandoraPolicy alg B σ).expectUtility B =
      (prodDist fun i => (B i).dist).expect
        (fun ω => ∑ i ∈ alg.run (fun j => (B j).cappedVal (σ j) (ω j)),
          (B i).cappedVal (σ i) (ω i)) := by
    rw [kww_non_exposure_eq B hσ (frugalPandoraPolicy_valid alg B σ)
      (frugalPandoraPolicy_nonExposed alg B σ)]
    refine (prodDist fun i => (B i).dist).expect_congr fun ω => ?_
    unfold SearchPolicy.surrogatePayoff
    rw [frugalPandoraPolicy_accepted_eq_run alg B σ ω]
  have hpoi : freeInfoSurrogateOpt B σ ℱ alg.empty_feas ≤
      α * (frugalPandoraPolicy alg B σ).expectUtility B := by
    rw [heq, ← (prodDist fun i => (B i).dist).expect_const_mul]
    unfold freeInfoSurrogateOpt
    exact (prodDist fun i => (B i).dist).expect_mono fun ω =>
      happrox (fun j => (B j).cappedVal (σ j) (ω j))
  refine ⟨hpoi, fun π hvalid => le_trans (kww_free_info_surrogate_upper_bound B hσ
    alg.empty_feas hvalid) hpoi⟩

end FrugalReduction

/-! ## Section 2: Matroids, `k`-Systems, & Unified Abel-Summation Greedy Approximation -/

section KSystemsAndMatroids

/-- Downward-closure predicate for a finite set system `ℱ` on `Fin n`. -/
def IsDownClosed {n : ℕ} (ℱ : Finset (Fin n) → Prop) : Prop :=
  ℱ ∅ ∧ ∀ ⦃S T : Finset (Fin n)⦄, S ⊆ T → ℱ T → ℱ S

/-- `B` is a maximal feasible subset of `A` in `ℱ`. -/
def IsMaximalFeasIn {n : ℕ} (ℱ : Finset (Fin n) → Prop) (A B : Finset (Fin n)) : Prop :=
  B ⊆ A ∧ ℱ B ∧ ∀ x ∈ A, x ∉ B → ¬ ℱ (insert x B)

/-- A `k`-system on `Fin n`: downward-closed family where for every subset `A` and any two maximal
feasible subsets `B₁, B₂ ⊆ A`, `B₂.card ≤ k * B₁.card`. -/
def IsKSystem {n : ℕ} (k : ℕ) (ℱ : Finset (Fin n) → Prop) : Prop :=
  IsDownClosed ℱ ∧ ∀ A B₁ B₂ : Finset (Fin n),
    IsMaximalFeasIn ℱ A B₁ → IsMaximalFeasIn ℱ A B₂ → B₂.card ≤ k * B₁.card

/-- Every feasible subset `S ⊆ A` extends to a maximal feasible subset `B ⊆ A`. -/
theorem exists_maximalFeasIn {n : ℕ} {ℱ : Finset (Fin n) → Prop}
    {A S : Finset (Fin n)} (hSA : S ⊆ A) (hS : ℱ S) :
    ∃ B : Finset (Fin n), S ⊆ B ∧ IsMaximalFeasIn ℱ A B := by
  induction hrem : (A \ S).card using Nat.strong_induction_on generalizing S with
  | h m ih =>
      by_cases hex : ∃ x ∈ A, x ∉ S ∧ ℱ (insert x S)
      · obtain ⟨x, hxA, hxS, hfx⟩ := hex
        have hsub' : insert x S ⊆ A := Finset.insert_subset hxA hSA
        have hlt : (A \ insert x S).card < m := by
          rw [← hrem]
          have hmem : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hxA, hxS⟩
          have heq : A \ insert x S = (A \ S).erase x := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
          rw [heq]
          exact Finset.card_erase_lt_of_mem hmem
        obtain ⟨B, hSB, hmax⟩ := ih _ hlt hsub' hfx rfl
        exact ⟨B, (Finset.subset_insert x S).trans hSB, hmax⟩
      · push Not at hex
        exact ⟨S, Finset.Subset.rfl, hSA, hS, hex⟩

/-- Every `FinMatroid n` has `∅` independent and is downward-closed. -/
theorem finMatroid_isDownClosed {n : ℕ} (M : FinMatroid n) : IsDownClosed M.IsIndep := by
  refine ⟨?_, fun S T hST ⟨B, hB, hTB⟩ => ⟨B, hB, hST.trans hTB⟩⟩
  obtain ⟨B, hB⟩ := M.nonempty
  exact ⟨B, hB, Finset.empty_subset B⟩

/-- **Matroid Independent-Set Augmentation (`finMatroid_augmentation`):**
If `I, J` are independent in `M : FinMatroid n` and `I.card < J.card`, then there exists
`y ∈ J \ I` such that `insert y I` is independent in `M`. -/
theorem finMatroid_augmentation {n : ℕ} (M : FinMatroid n) {I J : Finset (Fin n)}
    (hI : M.IsIndep I) (hJ : M.IsIndep J) (hcard : I.card < J.card) :
    ∃ y ∈ J, y ∉ I ∧ M.IsIndep (insert y I) := by
  obtain ⟨B_I, hBI_mem, hIBI⟩ := hI
  by_cases hJBI : ∃ y ∈ J, y ∉ I ∧ y ∈ B_I
  · obtain ⟨y, hyJ, hyI, hyBI⟩ := hJBI
    exact ⟨y, hyJ, hyI, B_I, hBI_mem, Finset.insert_subset hyBI hIBI⟩
  · push Not at hJBI
    -- Every `y ∈ J ∩ B_I` lies in `I`.
    have hJinter_sub : J ∩ B_I ⊆ I := fun y hy => by
      by_contra hyI
      exact hJBI y (Finset.mem_inter.mp hy).1 hyI (Finset.mem_inter.mp hy).2
    -- Choose a basis `B_J ⊇ J` minimizing `(B_J \ B_I).card`.
    let candsJ : Finset (Finset (Fin n)) := M.bases.filter (fun B => J ⊆ B)
    have hcandsJ_ne : candsJ.Nonempty := by
      obtain ⟨B, hB, hJB⟩ := hJ
      exact ⟨B, Finset.mem_filter.mpr ⟨hB, hJB⟩⟩
    obtain ⟨B_J, hBJ_c, hBJ_min⟩ :=
      Finset.exists_min_image candsJ (fun B => (B \ B_I).card) hcandsJ_ne
    obtain ⟨hBJ_mem, hJBJ⟩ := Finset.mem_filter.mp hBJ_c
    -- Every `y ∈ B_J \ B_I` MUST belong to `J` (otherwise basis exchange shrinks `(B_J \ B_I).card`).
    have hBJ_diff_sub_J : B_J \ B_I ⊆ J := by
      intro y hy
      by_contra hyJ
      have hyBJ : y ∈ B_J := (Finset.mem_sdiff.mp hy).1
      have hyBI : y ∉ B_I := (Finset.mem_sdiff.mp hy).2
      obtain ⟨z, hzBI, hzBJ, hB'_mem⟩ := M.mconvex B_J hBJ_mem B_I hBI_mem y hyBJ hyBI
      let B' : Finset (Fin n) := insert z (B_J.erase y)
      have hJB' : J ⊆ B' := fun w hw => by
        refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hJBJ hw⟩)
        intro hwy; subst hwy; exact hyJ hw
      have hB'_c : B' ∈ candsJ := Finset.mem_filter.mpr ⟨hB'_mem, hJB'⟩
      have hdiff_sub : B' \ B_I ⊆ (B_J \ B_I).erase y := by
        intro w hw
        simp only [B', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hw ⊢
        rcases hw with ⟨rfl | ⟨hwy, hwBJ⟩, hwBI⟩
        · exact absurd hzBI hwBI
        · exact ⟨hwy, hwBJ, hwBI⟩
      have hlt : (B' \ B_I).card < (B_J \ B_I).card :=
        lt_of_le_of_lt (Finset.card_le_card hdiff_sub) (Finset.card_erase_lt_of_mem hy)
      have hge := hBJ_min B' hB'_c
      omega
    -- Cardinality comparison: `|I \ B_J| < |B_I \ B_J|`, so `∃ x ∈ (B_I \ B_J) \ I`.
    have hcard_eq : (B_I \ B_J).card = (B_J \ B_I).card := by
      have h1 := Finset.card_sdiff_add_card_inter B_I B_J
      have h2 := Finset.card_sdiff_add_card_inter B_J B_I
      rw [Finset.inter_comm] at h2
      have hrank : B_I.card = B_J.card := (M.homog B_I hBI_mem).trans (M.homog B_J hBJ_mem).symm
      omega
    have hI_diff_lt : (I \ B_J).card < (B_I \ B_J).card := by
      have hsub1 : J ∩ B_I ⊆ I ∩ B_J := fun w hw =>
        Finset.mem_inter.mpr ⟨hJinter_sub hw, hJBJ (Finset.mem_inter.mp hw).1⟩
      have hle1 : (J ∩ B_I).card ≤ (I ∩ B_J).card := Finset.card_le_card hsub1
      have hle2 : (J \ B_I).card ≤ (B_J \ B_I).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff hJBJ Finset.Subset.rfl)
      have hI_split := Finset.card_sdiff_add_card_inter I B_J
      have hJ_split := Finset.card_sdiff_add_card_inter J B_I
      omega
    have hex_x : ((B_I \ B_J) \ I).Nonempty := by
      have hsubI : I \ B_J ⊆ B_I \ B_J := Finset.sdiff_subset_sdiff hIBI Finset.Subset.rfl
      have hdiff : ((B_I \ B_J) \ (I \ B_J)).Nonempty :=
        Finset.nonempty_of_ne_empty fun hemp => by
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          omega
      obtain ⟨x, hx⟩ := hdiff
      refine ⟨x, ?_⟩
      simp only [Finset.mem_sdiff] at hx ⊢
      exact ⟨hx.1, fun hxI => hx.2 ⟨hxI, hx.1.2⟩⟩
    obtain ⟨x, hx⟩ := hex_x
    have hxBI : x ∈ B_I := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
    have hxBJ : x ∉ B_J := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
    have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
    obtain ⟨y, hyBJ, hyBI, hBnew_mem⟩ := M.mconvex B_I hBI_mem B_J hBJ_mem x hxBI hxBJ
    have hyJ : y ∈ J := hBJ_diff_sub_J (Finset.mem_sdiff.mpr ⟨hyBJ, hyBI⟩)
    have hyI : y ∉ I := fun h => hyBI (hIBI h)
    refine ⟨y, hyJ, hyI, insert y (B_I.erase x), hBnew_mem, ?_⟩
    intro w hw
    rw [Finset.mem_insert] at hw ⊢
    rcases hw with rfl | hwI
    · exact Or.inl rfl
    · refine Or.inr (Finset.mem_erase.mpr ⟨?_, hIBI hwI⟩)
      intro hwx; subst hwx; exact hxI hwI

/-- Every `FinMatroid n` is a `1`-system (`IsKSystem 1 M.IsIndep`). -/
theorem finMatroid_isOneSystem {n : ℕ} (M : FinMatroid n) : IsKSystem 1 M.IsIndep := by
  refine ⟨finMatroid_isDownClosed M, fun A B₁ B₂ hB₁ hB₂ => ?_⟩
  rw [one_mul]
  by_contra hgt
  push Not at hgt
  obtain ⟨y, hyB₂, hyB₁, hind⟩ := finMatroid_augmentation M hB₁.2.1 hB₂.2.1 hgt
  exact hB₁.2.2 y (hB₂.1 hyB₂) hyB₁ hind

/-- Every intersection of `k ≥ 1` finite matroids is a `k`-system. -/
theorem kMatroidInter_isKSystem {n k : ℕ} (hk : 1 ≤ k) (M : Fin k → FinMatroid n) :
    IsKSystem k (IsCommonIndep M) := by
  have hdown : IsDownClosed (IsCommonIndep M) := by
    refine ⟨fun r => (finMatroid_isDownClosed (M r)).1,
      fun S T hST hT r => (finMatroid_isDownClosed (M r)).2 hST (hT r)⟩
  refine ⟨hdown, fun A B₁ B₂ hB₁ hB₂ => ?_⟩
  let C (r : Fin k) : Finset (Fin n) :=
    (B₂ \ B₁).filter fun e => ¬ (M r).IsIndep (insert e B₁)
  have hcov : B₂ \ B₁ ⊆ (Finset.univ : Finset (Fin k)).biUnion C := by
    intro e he
    have heA : e ∈ A := hB₂.1 (Finset.mem_sdiff.mp he).1
    have heB₁ : e ∉ B₁ := (Finset.mem_sdiff.mp he).2
    have hnot : ¬ IsCommonIndep M (insert e B₁) := hB₁.2.2 e heA heB₁
    unfold IsCommonIndep at hnot
    push Not at hnot
    obtain ⟨r, hr⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨he, hr⟩⟩
  have hC_le : ∀ r : Fin k, (C r).card ≤ (B₁ \ B₂).card := by
    intro r
    let E : Finset (Fin n) := (B₁ ∩ B₂) ∪ C r
    have hE_sub : E ⊆ B₂ := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx1 | hx2
      · exact (Finset.mem_inter.mp hx1).2
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).1
    have hE_ind : (M r).IsIndep E := (finMatroid_isDownClosed (M r)).2 hE_sub (hB₂.2.1 r)
    have hE_le : E.card ≤ B₁.card := by
      by_contra hlt
      push Not at hlt
      obtain ⟨y, hyE, hyB₁, hind⟩ := finMatroid_augmentation (M r) (hB₁.2.1 r) hE_ind hlt
      rw [Finset.mem_union] at hyE
      rcases hyE with hy1 | hy2
      · exact hyB₁ (Finset.mem_inter.mp hy1).1
      · exact (Finset.mem_filter.mp hy2).2 hind
    have hdisj : Disjoint (B₁ ∩ B₂) (C r) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_inter.mp hx1).1
    have hE_card : E.card = (B₁ ∩ B₂).card + (C r).card := Finset.card_union_of_disjoint hdisj
    have hB₁_split : (B₁ \ B₂).card + (B₁ ∩ B₂).card = B₁.card :=
      Finset.card_sdiff_add_card_inter B₁ B₂
    omega
  have hdiff_le : (B₂ \ B₁).card ≤ k * (B₁ \ B₂).card := by
    calc (B₂ \ B₁).card ≤ ((Finset.univ : Finset (Fin k)).biUnion C).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ r : Fin k, (C r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin k, (B₁ \ B₂).card := Finset.sum_le_sum fun r _ => hC_le r
      _ = k * (B₁ \ B₂).card := by simp
  have hB₂_split : (B₂ \ B₁).card + (B₂ ∩ B₁).card = B₂.card :=
    Finset.card_sdiff_add_card_inter B₂ B₁
  have hB₁_split : (B₁ \ B₂).card + (B₁ ∩ B₂).card = B₁.card :=
    Finset.card_sdiff_add_card_inter B₁ B₂
  have hinter : (B₂ ∩ B₁).card = (B₁ ∩ B₂).card := by rw [Finset.inter_comm]
  have h1 : (B₁ ∩ B₂).card ≤ k * (B₁ ∩ B₂).card :=
    Nat.le_mul_of_pos_left _ hk
  calc B₂.card = (B₂ \ B₁).card + (B₁ ∩ B₂).card := by omega
    _ ≤ k * (B₁ \ B₂).card + k * (B₁ ∩ B₂).card := Nat.add_le_add hdiff_le h1
    _ = k * ((B₁ \ B₂).card + (B₁ ∩ B₂).card) := (Nat.mul_add k _ _).symm
    _ = k * B₁.card := by rw [hB₁_split]

/-- Standard greedy frugal marginal-index algorithm (`score M i x = x`). -/
def greedyFrugalAlg (n : ℕ) (ℱ : Finset (Fin n) → Prop) [DecidablePred ℱ]
    (hEmpty : ℱ ∅) : FrugalAlg n ℱ where
  empty_feas := hEmpty
  score _ _ x := x
  score_mono _ _ := monotone_id

private theorem greedy_runFrom_mem_pos {n : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (hEmpty : ℱ ∅) (w : Fin n → ℝ) :
    ∀ M : Finset (Fin n), (∀ i ∈ M, 0 < w i) →
      ∀ i ∈ (greedyFrugalAlg n ℱ hEmpty).runFrom w M, 0 < w i := by
  intro M
  have hscore : ∀ A j x, (greedyFrugalAlg n ℱ hEmpty).score A j x = x := fun _ _ _ => rfl
  induction hrem : n - M.card using Nat.strong_induction_on generalizing M with
  | h m ih =>
      intro hpos
      rw [FrugalAlg.runFrom.eq_def]
      by_cases hC : ((greedyFrugalAlg n ℱ hEmpty).cands M).Nonempty
      · simp only [hC, ↓reduceDIte, hscore]
        set i := argmaxFin (fun j => w j) ((greedyFrugalAlg n ℱ hEmpty).cands M) hC
        by_cases hstop : w i ≤ 0
        · simp only [hstop, ↓reduceIte]; exact hpos
        · simp only [hstop, ↓reduceIte]
          push Not at hstop
          have hiC := Finset.mem_filter.mp (argmaxFin_mem (fun j => w j)
            ((greedyFrugalAlg n ℱ hEmpty).cands M) hC)
          refine ih _ (hrem ▸ card_compl_insert_lt hiC.2.1) (insert i M) rfl fun j hj => ?_
          rw [Finset.mem_insert] at hj
          rcases hj with rfl | hjM
          · exact hstop
          · exact hpos j hjM
      · simp only [hC, ↓reduceDIte]; exact hpos

private theorem greedy_runFrom_inter_level_eq_of_maximal {n : ℕ}
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (hdown : IsDownClosed ℱ) (w : Fin n → ℝ) (τ : ℝ) :
    ∀ M : Finset (Fin n),
      (∀ x ∈ Finset.univ.filter (fun j => τ ≤ w j), x ∉ M → ¬ ℱ (insert x M)) →
      ((greedyFrugalAlg n ℱ hdown.1).runFrom w M) ∩ (Finset.univ.filter (fun j => τ ≤ w j)) =
        M ∩ (Finset.univ.filter (fun j => τ ≤ w j)) := by
  intro M
  have hscore : ∀ A j x, (greedyFrugalAlg n ℱ hdown.1).score A j x = x := fun _ _ _ => rfl
  induction hrem : n - M.card using Nat.strong_induction_on generalizing M with
  | h m ih =>
      intro hmax
      set H := Finset.univ.filter (fun j : Fin n => τ ≤ w j)
      rw [FrugalAlg.runFrom.eq_def]
      by_cases hC : ((greedyFrugalAlg n ℱ hdown.1).cands M).Nonempty
      · simp only [hC, ↓reduceDIte, hscore]
        set i := argmaxFin (fun j => w j) ((greedyFrugalAlg n ℱ hdown.1).cands M) hC
        by_cases hstop : w i ≤ 0
        · simp only [hstop, ↓reduceIte]
        · simp only [hstop, ↓reduceIte]
          have hiC := Finset.mem_filter.mp (argmaxFin_mem (fun j => w j)
            ((greedyFrugalAlg n ℱ hdown.1).cands M) hC)
          have hi_not_H : i ∉ H := fun hiH => hmax i hiH hiC.2.1 hiC.2.2
          have hmax' : ∀ x ∈ H, x ∉ insert i M → ¬ ℱ (insert x (insert i M)) := by
            intro x hxH hxins hfx
            have hxM : x ∉ M := fun h => hxins (Finset.mem_insert_of_mem h)
            have hsub : insert x M ⊆ insert x (insert i M) :=
              Finset.insert_subset_insert x (Finset.subset_insert i M)
            exact hmax x hxH hxM (hdown.2 hsub hfx)
          have hstep := ih _ (hrem ▸ card_compl_insert_lt hiC.2.1) (insert i M) rfl hmax'
          rw [hstep]
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hyM, hyH⟩
            · exact absurd hyH hi_not_H
            · exact ⟨hyM, hyH⟩
          · rintro ⟨hyM, hyH⟩
            exact ⟨Or.inr hyM, hyH⟩
      · simp only [hC, ↓reduceDIte]

private theorem greedy_runFrom_inter_level_maximal {n : ℕ}
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (hdown : IsDownClosed ℱ) (w : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ M : Finset (Fin n), ℱ M → M ⊆ Finset.univ.filter (fun j => τ ≤ w j) →
      IsMaximalFeasIn ℱ (Finset.univ.filter (fun j => τ ≤ w j))
        (((greedyFrugalAlg n ℱ hdown.1).runFrom w M) ∩
          (Finset.univ.filter (fun j => τ ≤ w j))) := by
  intro M
  have hscore : ∀ A j x, (greedyFrugalAlg n ℱ hdown.1).score A j x = x := fun _ _ _ => rfl
  induction hrem : n - M.card using Nat.strong_induction_on generalizing M with
  | h m ih =>
      intro hM hMH
      set H := Finset.univ.filter (fun j : Fin n => τ ≤ w j)
      by_cases hex : ∃ x ∈ H, x ∉ M ∧ ℱ (insert x M)
      · obtain ⟨x, hxH, hxM, hfx⟩ := hex
        have hxC : x ∈ (greedyFrugalAlg n ℱ hdown.1).cands M :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxM, hfx⟩
        have hC : ((greedyFrugalAlg n ℱ hdown.1).cands M).Nonempty := ⟨x, hxC⟩
        set i := argmaxFin (fun j => w j) ((greedyFrugalAlg n ℱ hdown.1).cands M) hC
        have hwx : τ ≤ w x := (Finset.mem_filter.mp hxH).2
        have hwi : τ ≤ w i := le_trans hwx (argmaxFin_ge w _ hC hxC)
        have hwi_pos : ¬ w i ≤ 0 := by linarith
        have hiC := Finset.mem_filter.mp (argmaxFin_mem w _ hC)
        have hiH : i ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩
        rw [FrugalAlg.runFrom.eq_def]
        simp only [hC, ↓reduceDIte, hscore]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hwi_pos)]
        exact ih _ (hrem ▸ card_compl_insert_lt hiC.2.1) (insert i M) rfl hiC.2.2
          (Finset.insert_subset hiH hMH)
      · push Not at hex
        have heq := greedy_runFrom_inter_level_eq_of_maximal hdown w τ M hex
        rw [heq, Finset.inter_eq_left.mpr hMH]
        exact ⟨hMH, hM, hex⟩

/-- Discrete Abel-summation identity on sorted strictly positive reals `L`: for every real `x`
with `x ≤ 0 ∨ x ∈ L`, `max x 0` telescopes as a nonnegative combination of level indicators
`1_{t ≤ x}`. -/
private theorem abel_pos_part_eq_sum :
    ∀ (L : List ℝ), L.Pairwise (· < ·) → (∀ t ∈ L, 0 < t) →
      ∀ (prev : ℝ), 0 ≤ prev → (∀ t ∈ L, prev < t) →
        ∀ x : ℝ, (x ≤ prev ∨ x ∈ L) →
          max (x - prev) 0 =
            (List.zipWith (fun a b => (b - a) * (if b ≤ x then (1 : ℝ) else 0))
              (prev :: L) L).sum
  | [], _, _, prev, _, _, x, hx => by
      have hxle : x ≤ prev := hx.resolve_right (by simp)
      rw [max_eq_right (sub_nonpos.mpr hxle)]
      simp
  | t :: ts, hpair, hpos, prev, hprev0, hprev_lt, x, hx => by
      have ht_gt : prev < t := hprev_lt t (by simp)
      have hts_pair : ts.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
      have hts_gt_t : ∀ u ∈ ts, t < u := (List.pairwise_cons.mp hpair).1
      have hts_pos : ∀ u ∈ ts, 0 < u := fun u hu => hpos u (by simp [hu])
      have ht0 : 0 ≤ t := (hpos t (by simp)).le
      simp only [List.zipWith_cons_cons, List.sum_cons]
      by_cases hxt : x ≤ t
      · -- Since `x ≤ t`, every `u ∈ ts` has `t < u`, so `¬ (u ≤ x)`, and the tail sum is `0`!
        have htail_zero :
            (List.zipWith (fun a b => (b - a) * (if b ≤ x then (1 : ℝ) else 0))
              (t :: ts) ts).sum = 0 := by
          have hih := abel_pos_part_eq_sum ts hts_pair hts_pos t ht0 hts_gt_t x (Or.inl hxt)
          rw [← hih]
          exact max_eq_right (sub_nonpos.mpr hxt)
        rw [htail_zero, add_zero]
        rcases hx with hxle | hxmem
        · have hnot : ¬ t ≤ x := by linarith
          rw [max_eq_right (sub_nonpos.mpr hxle), ite_eq_right_iff.mpr (fun h => absurd h hnot),
            mul_zero]
        · simp only [List.mem_cons] at hxmem
          rcases hxmem with rfl | hxts
          · rw [max_eq_left (sub_nonneg.mpr ht_gt.le), ite_eq_left_iff.mpr (fun h => absurd (le_refl _) h),
              mul_one]
          · exact absurd (hts_gt_t x hxts) (not_lt.mpr hxt)
      · push Not at hxt
        have hxts : x ∈ ts := by
          rcases hx with hxle | hxmem
          · linarith
          · simp only [List.mem_cons] at hxmem
            exact hxmem.resolve_left (by linarith)
        have hih := abel_pos_part_eq_sum ts hts_pair hts_pos t ht0 hts_gt_t x (Or.inr hxts)
        rw [← hih, ite_eq_left_iff.mpr (fun h => absurd hxt.le h), mul_one,
          max_eq_left (by linarith), max_eq_left (by linarith)]
        ring

/-- **Unified `k`-System Greedy `k`-Approximation (`greedyFrugalAlg_ksystem_approx`):**
For every `k`-system `ℱ` on `Fin n` (`IsKSystem k ℱ`), standard greedy (`greedyFrugalAlg`) is a
`k`-approximation on every real weight vector `w : Fin n → ℝ`. -/
theorem greedyFrugalAlg_ksystem_approx {n k : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (hks : IsKSystem k ℱ) :
    (greedyFrugalAlg n ℱ hks.1.1).IsApprox (k : ℝ) := by
  intro w
  set G := (greedyFrugalAlg n ℱ hks.1.1).run w
  let posW : Finset ℝ := (Finset.univ.image w).filter (fun t => 0 < t)
  let L : List ℝ := posW.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hL_strict : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_sorted ⊢
    intro i j hi hj hij
    have hle := hL_sorted i j hi hj hij
    have hne : L[i] ≠ L[j] := fun heq =>
      Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hL_nodup).mp heq)
    exact lt_of_le_of_ne hle hne
  have hL_pos : ∀ t ∈ L, 0 < t := fun t ht =>
    (Finset.mem_filter.mp ((Finset.mem_sort _).mp ht)).2
  -- Step list `pairs := List.zip (0 :: L) L` has nonnegative steps `(b - a) ≥ 0` and `0 < b`.
  have hab_set : ∀ S : Finset (Fin n),
      (∑ i ∈ S, max (w i) 0) =
        (List.zipWith (fun a b => (b - a) *
          ((S ∩ Finset.univ.filter (fun j => b ≤ w j)).card : ℝ)) (0 :: L) L).sum := by
    intro S
    have hpt : ∀ i ∈ S, max (w i) 0 =
        (List.zipWith (fun a b => (b - a) * (if b ≤ w i then (1 : ℝ) else 0)) (0 :: L) L).sum := by
      intro i _
      have hmem : w i ≤ 0 ∨ w i ∈ L := by
        by_cases hwi : w i ≤ 0
        · exact Or.inl hwi
        · push Not at hwi
          exact Or.inr ((Finset.mem_sort _).mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem w (Finset.mem_univ i), hwi⟩))
      simpa using abel_pos_part_eq_sum L hL_strict hL_pos 0 (le_refl 0) hL_pos (w i) hmem
    rw [Finset.sum_congr rfl hpt]
    have hzip_sum : ∀ (as bs : List ℝ),
        (∑ i ∈ S, (List.zipWith (fun a b => (b - a) * (if b ≤ w i then (1 : ℝ) else 0)) as bs).sum) =
        (List.zipWith (fun a b => (b - a) *
          ((S ∩ Finset.univ.filter (fun j => b ≤ w j)).card : ℝ)) as bs).sum := by
      intro as bs
      induction as generalizing bs with
      | nil => simp
      | cons a as' ih =>
          cases bs with
          | nil => simp
          | cons b bs' =>
              simp only [List.zipWith_cons_cons, List.sum_cons, Finset.sum_add_distrib]
              rw [ih bs']
              congr 1
              rw [← Finset.mul_sum]
              congr 1
              have hcard : (S ∩ Finset.univ.filter (fun j => b ≤ w j)) =
                  S.filter (fun j => b ≤ w j) := by
                ext j; simp
              rw [hcard, Finset.sum_boole]
    exact hzip_sum (0 :: L) L
  have hG_pos : ∀ i ∈ G, 0 < w i :=
    greedy_runFrom_mem_pos hks.1.1 w ∅ (fun _ h => by simp at h)
  have hG_sum : ∑ i ∈ G, max (w i) 0 = ∑ i ∈ G, w i :=
    Finset.sum_congr rfl fun i hi => max_eq_left (hG_pos i hi).le
  -- Bound every feasible `T` via `hab_set` and the `k`-system level-set inequality.
  refine maxFeasibleSum_le hks.1.1 w fun T hT => ?_
  have hT_le_pos : ∑ i ∈ T, w i ≤ ∑ i ∈ T, max (w i) 0 :=
    Finset.sum_le_sum fun i _ => le_max_left _ _
  have hlevel_le : ∀ b : ℝ, 0 < b →
      ((T ∩ Finset.univ.filter (fun j => b ≤ w j)).card : ℝ) ≤
        (k : ℝ) * ((G ∩ Finset.univ.filter (fun j => b ≤ w j)).card : ℝ) := by
    intro b hb
    set H := Finset.univ.filter (fun j : Fin n => b ≤ w j)
    have hGmax : IsMaximalFeasIn ℱ H (G ∩ H) :=
      greedy_runFrom_inter_level_maximal hks.1 w hb ∅ hks.1.1 (Finset.empty_subset _)
    have hT_feas : ℱ (T ∩ H) := hks.1.2 Finset.inter_subset_left hT
    obtain ⟨B₂, hTB₂, hB₂max⟩ := exists_maximalFeasIn Finset.inter_subset_right hT_feas
    have hcard_nat : (T ∩ H).card ≤ k * (G ∩ H).card :=
      le_trans (Finset.card_le_card hTB₂) (hks.2 H (G ∩ H) B₂ hGmax hB₂max)
    exact_mod_cast hcard_nat
  have hzip_le : ∀ (as bs : List ℝ),
      (∀ p ∈ List.zip as bs, p.1 ≤ p.2 ∧ 0 < p.2) →
      (List.zipWith (fun a b => (b - a) *
        ((T ∩ Finset.univ.filter (fun j => b ≤ w j)).card : ℝ)) as bs).sum ≤
      (k : ℝ) * (List.zipWith (fun a b => (b - a) *
        ((G ∩ Finset.univ.filter (fun j => b ≤ w j)).card : ℝ)) as bs).sum := by
    intro as bs
    induction as generalizing bs with
    | nil => intro _; simp
    | cons a as' ih =>
        cases bs with
        | nil => intro _; simp
        | cons b bs' =>
            intro hcond
            simp only [List.zipWith_cons_cons, List.sum_cons, mul_add]
            have hhead := hcond (a, b) (by simp)
            have htail : ∀ p ∈ List.zip as' bs', p.1 ≤ p.2 ∧ 0 < p.2 := fun p hp =>
              hcond p (by simp [hp])
            refine add_le_add ?_ (ih bs' htail)
            have hstep := mul_le_mul_of_nonneg_left (hlevel_le b hhead.2) (sub_nonneg.mpr hhead.1)
            linarith
  have hpairs : ∀ p ∈ List.zip (0 :: L) L, p.1 ≤ p.2 ∧ 0 < p.2 := by
    have haux : ∀ (M : List ℝ) (a : ℝ), M.Pairwise (· < ·) → (∀ t ∈ M, a < t) → (∀ t ∈ M, 0 < t) →
        ∀ p ∈ List.zip (a :: M) M, p.1 ≤ p.2 ∧ 0 < p.2 := by
      intro M
      induction M with
      | nil => intro _ _ _ _ p hp; simp at hp
      | cons b bs ih =>
          intro a hp hgt hpos p hpmem
          simp only [List.zip_cons_cons, List.mem_cons] at hpmem
          rcases hpmem with rfl | htail
          · exact ⟨(hgt b (by simp)).le, hpos b (by simp)⟩
          · exact ih b (List.pairwise_cons.mp hp).2 (List.pairwise_cons.mp hp).1
              (fun t ht => hpos t (by simp [ht])) p htail
    exact haux L 0 hL_strict hL_pos hL_pos
  calc ∑ i ∈ T, w i ≤ ∑ i ∈ T, max (w i) 0 := hT_le_pos
    _ = (List.zipWith (fun a b => (b - a) *
          ((T ∩ Finset.univ.filter (fun j => b ≤ w j)).card : ℝ)) (0 :: L) L).sum := hab_set T
    _ ≤ (k : ℝ) * (List.zipWith (fun a b => (b - a) *
          ((G ∩ Finset.univ.filter (fun j => b ≤ w j)).card : ℝ)) (0 :: L) L).sum :=
        hzip_le (0 :: L) L hpairs
    _ = (k : ℝ) * ∑ i ∈ G, max (w i) 0 := by rw [← hab_set G]
    _ = (k : ℝ) * ∑ i ∈ G, w i := by rw [hG_sum]

/-- **Singla '18 Matroid Exact Optimality (`PoI(M) = 1`, `singla18_matroid_poi_eq_one`):**
On every finite matroid `M : FinMatroid n` and every independent Pandora instance `(B, σ)`,
greedy reservation-index search achieves expected utility identically equal to the
free-information surrogate optimum `𝔼[max_{I ∈ M} ∑_{i ∈ I} κ_i]`, establishing `PoI(M) = 1`. -/
theorem singla18_matroid_poi_eq_one {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    (M : FinMatroid n) (B : ∀ i : Fin n, PandoraBox (Ω i)) {σ : Fin n → ℝ}
    (hσ : ∀ i, (B i).IsReservationValue (σ i)) :
    let π := frugalPandoraPolicy (greedyFrugalAlg n M.IsIndep (finMatroid_isDownClosed M).1) B σ
    π.Valid ∧
    π.expectUtility B = freeInfoSurrogateOpt B σ M.IsIndep (finMatroid_isDownClosed M).1 ∧
    ∀ π' : SearchPolicy n Ω M.IsIndep, π'.Valid → π'.expectUtility B ≤ π.expectUtility B := by
  set alg := greedyFrugalAlg n M.IsIndep (finMatroid_isDownClosed M).1
  set π := frugalPandoraPolicy alg B σ
  have happrox : alg.IsApprox 1 := by
    simpa using greedyFrugalAlg_ksystem_approx (finMatroid_isOneSystem M)
  have hpoi := singla18_frugal_poi_bound alg happrox B hσ
  have hvalid : π.Valid := frugalPandoraPolicy_valid alg B σ
  have hub : π.expectUtility B ≤
      freeInfoSurrogateOpt B σ M.IsIndep (finMatroid_isDownClosed M).1 :=
    kww_free_info_surrogate_upper_bound B hσ (finMatroid_isDownClosed M).1 hvalid
  have heq : π.expectUtility B =
      freeInfoSurrogateOpt B σ M.IsIndep (finMatroid_isDownClosed M).1 :=
    le_antisymm hub (by simpa using hpoi.1)
  refine ⟨hvalid, heq, fun π' hvalid' => ?_⟩
  simpa using hpoi.2 π' hvalid'

/-- **Singla '18 `k`-System Bound (`PoI ≤ k`, `singla18_ksystem_poi_le_k`):**
On every `k`-system `ℱ`, greedy reservation-index search achieves `PoI ≤ k`. -/
theorem singla18_ksystem_poi_le_k {n k : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ] (hks : IsKSystem k ℱ)
    (B : ∀ i : Fin n, PandoraBox (Ω i)) {σ : Fin n → ℝ}
    (hσ : ∀ i, (B i).IsReservationValue (σ i)) :
    let π := frugalPandoraPolicy (greedyFrugalAlg n ℱ hks.1.1) B σ
    π.Valid ∧
    freeInfoSurrogateOpt B σ ℱ hks.1.1 ≤ (k : ℝ) * π.expectUtility B ∧
    ∀ π' : SearchPolicy n Ω ℱ, π'.Valid → π'.expectUtility B ≤ (k : ℝ) * π.expectUtility B := by
  set alg := greedyFrugalAlg n ℱ hks.1.1
  have hpoi := singla18_frugal_poi_bound alg (greedyFrugalAlg_ksystem_approx hks) B hσ
  exact ⟨frugalPandoraPolicy_valid alg B σ, hpoi.1, hpoi.2⟩

/-- Decidability of `IsCommonIndep M` for any finite family of `FinMatroid n`s. -/
instance instDecidablePredIsCommonIndep {n k : ℕ} (M : Fin k → FinMatroid n) :
    DecidablePred (IsCommonIndep M) := fun S =>
  inferInstanceAs (Decidable (∀ r : Fin k, (M r).IsIndep S))

/-- **Singla '18 `k`-Matroid Intersection Bound (`PoI ≤ k`, `singla18_kmatroid_poi_le_k`):**
On every intersection of `k ≥ 1` finite matroids, greedy reservation-index search achieves
`PoI ≤ k`. -/
theorem singla18_kmatroid_poi_le_k {n k : ℕ} (hk : 1 ≤ k) {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    (M : Fin k → FinMatroid n) (B : ∀ i : Fin n, PandoraBox (Ω i)) {σ : Fin n → ℝ}
    (hσ : ∀ i, (B i).IsReservationValue (σ i)) :
    let hks := kMatroidInter_isKSystem hk M
    let π := frugalPandoraPolicy (greedyFrugalAlg n (IsCommonIndep M) hks.1.1) B σ
    π.Valid ∧
    freeInfoSurrogateOpt B σ (IsCommonIndep M) hks.1.1 ≤ (k : ℝ) * π.expectUtility B ∧
    ∀ π' : SearchPolicy n Ω (IsCommonIndep M), π'.Valid →
      π'.expectUtility B ≤ (k : ℝ) * π.expectUtility B :=
  singla18_ksystem_poi_le_k (kMatroidInter_isKSystem hk M) B hσ

end KSystemsAndMatroids

/-! ## Section 3: Exact Rational Witnesses (`M(K_3)` `7/7 = 1` vs. `P_4` `2`-Matroid `23/22 > 1`) -/

section ExactSeparationWitnesses

/-- Graphic matroid `M(K_3)` on `3` edges (rank `2`, bases `{{0, 1}, {0, 2}, {1, 2}}`). -/
def mk3BasesList : List (List (Fin 3)) := [[0, 1], [0, 2], [1, 2]]

/-- Constructed `FinMatroid 3` for the graphic matroid `M(K_3)`. -/
def mk3Matroid : FinMatroid 3 where
  rank := 2
  bases := (mk3BasesList.map List.toFinset).toFinset
  nonempty := listBases_nonempty [0, 1] mk3BasesList (by decide)
  homog := isHomogList_sound 2 mk3BasesList (by decide)
  mconvex := isMConvexList_sound mk3BasesList (by decide)

/-- Three-edge Pandora instance on `M(K_3)`: edges `0, 2` yield `6` w.p. `1/2` (`c = 1`, `σ = 4`),
edge `1` yields deterministic `4` (`c = 0`, `σ = 4`). -/
noncomputable def mk3WitnessBoxes : ∀ _i : Fin 3, PandoraBox Bool
  | ⟨0, _⟩ => bernoulliBox (1 / 2) 6 1 (by norm_num) (by norm_num) (by norm_num)
  | ⟨1, _⟩ => bernoulliBox 1 4 0 (by norm_num) (by norm_num) (by norm_num)
  | ⟨2, _⟩ => bernoulliBox (1 / 2) 6 1 (by norm_num) (by norm_num) (by norm_num)

/-- Reservation prices `(4, 4, 4)` for `mk3WitnessBoxes`. -/
def mk3WitnessSigma : Fin 3 → ℝ := fun _ => 4

/-- Verification that `(4, 4, 4)` are exact reservation prices for `mk3WitnessBoxes`. -/
theorem mk3Witness_isReservation :
    ∀ i : Fin 3, (mk3WitnessBoxes i).IsReservationValue (mk3WitnessSigma i) := by
  intro i
  fin_cases i
  · change (bernoulliBox (1 / 2) 6 1 (by norm_num) (by norm_num) (by norm_num)).IsReservationValue 4
    rw [show (4 : ℝ) = 6 - 1 / (1 / 2) by norm_num]
    exact bernoulliBox_reservationValue (1 / 2) 6 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · change (bernoulliBox 1 4 0 (by norm_num) (by norm_num) (by norm_num)).IsReservationValue 4
    have h := bernoulliBox_reservationValue 1 4 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    simpa using h
  · change (bernoulliBox (1 / 2) 6 1 (by norm_num) (by norm_num) (by norm_num)).IsReservationValue 4
    rw [show (4 : ℝ) = 6 - 1 / (1 / 2) by norm_num]
    exact bernoulliBox_reservationValue (1 / 2) 6 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Exact 3-box product expectation helper when box `1` is deterministic (`p = 1`) and boxes `0, 2`
are independent fair Bernoulli (`p = 1/2`). -/
private theorem expect_three_detMid {B : ∀ _i : Fin 3, PandoraBox Bool}
    (h0 : (B 0).dist = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num))
    (h1 : (B 1).dist = ProbDist.bernoulli 1 (by norm_num) (by norm_num))
    (h2 : (B 2).dist = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num))
    (f : (Fin 3 → Bool) → ℝ) :
    (prodDist fun i => (B i).dist).expect f =
      (1 / 4) * f ![true, true, true] + (1 / 4) * f ![true, true, false] +
      (1 / 4) * f ![false, true, true] + (1 / 4) * f ![false, true, false] := by
  rw [← condExpect_univ _ (fun _ => false)]
  have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 {1, 2} := by decide
  rw [huniv, condExpect_insert _ (by decide) _, h0, ProbDist.expect_bernoulli]
  have hmid : ∀ b0 : Bool,
      condExpect (fun i => (B i).dist) {1, 2} (Function.update (fun _ : Fin 3 => false) 0 b0) f =
        (1 / 2) * f ![b0, true, true] + (1 / 2) * f ![b0, true, false] := by
    intro b0
    have h12 : ({1, 2} : Finset (Fin 3)) = insert 1 {2} := by decide
    rw [h12, condExpect_insert _ (by decide) _, h1, ProbDist.expect_bernoulli]
    have htail : ∀ b1 : Bool,
        condExpect (fun i => (B i).dist) {2}
          (Function.update (Function.update (fun _ : Fin 3 => false) 0 b0) 1 b1) f =
        (1 / 2) * f ![b0, b1, true] + (1 / 2) * f ![b0, b1, false] := by
      intro b1
      have h2s : ({2} : Finset (Fin 3)) = insert 2 ∅ := rfl
      rw [h2s, condExpect_insert _ (by decide) _, h2, ProbDist.expect_bernoulli]
      simp only [condExpect_empty]
      have ht : Function.update
          (Function.update (Function.update (fun _ : Fin 3 => false) 0 b0) 1 b1) 2 true =
          ![b0, b1, true] := by ext i; fin_cases i <;> simp
      have hf : Function.update
          (Function.update (Function.update (fun _ : Fin 3 => false) 0 b0) 1 b1) 2 false =
          ![b0, b1, false] := by ext i; fin_cases i <;> simp
      rw [ht, hf]
      ring
    rw [htail true, htail false]
    ring
  rw [hmid true, hmid false]
  ring

/-- **Concrete Matroid Exactness Witness (`mk3_matroid_poi_seven_over_seven_witness`):**
On `M(K_3)` (`mk3Matroid`) with `mk3WitnessBoxes`:
1. `freeInfoSurrogateOpt = 7`,
2. Greedy reservation-index search achieves exact utility `7`,
3. `PoI(M(K_3)) = 7 / 7 = 1`. -/
theorem mk3_matroid_poi_seven_over_seven_witness :
    let hEmpty := (finMatroid_isDownClosed mk3Matroid).1
    let π := frugalPandoraPolicy (greedyFrugalAlg 3 mk3Matroid.IsIndep hEmpty)
      mk3WitnessBoxes mk3WitnessSigma
    freeInfoSurrogateOpt mk3WitnessBoxes mk3WitnessSigma mk3Matroid.IsIndep hEmpty = 7 ∧
    π.expectUtility mk3WitnessBoxes = 7 ∧
    freeInfoSurrogateOpt mk3WitnessBoxes mk3WitnessSigma mk3Matroid.IsIndep hEmpty /
      π.expectUtility mk3WitnessBoxes = 1 := by
  set hEmpty := (finMatroid_isDownClosed mk3Matroid).1
  have hfree :
      freeInfoSurrogateOpt mk3WitnessBoxes mk3WitnessSigma mk3Matroid.IsIndep hEmpty = 7 := by
    unfold freeInfoSurrogateOpt
    rw [expect_three_detMid rfl rfl rfl]
    have hcard_ind : ∀ S : Finset (Fin 3), mk3Matroid.IsIndep S → S.card ≤ 2 := by
      rintro S ⟨B, hB, hSB⟩
      exact (Finset.card_le_card hSB).trans (le_of_eq (mk3Matroid.homog B hB))
    have h01 : mk3Matroid.IsIndep {0, 1} :=
      ⟨{0, 1}, by decide, Finset.Subset.rfl⟩
    have h12 : mk3Matroid.IsIndep {1, 2} :=
      ⟨{1, 2}, by decide, Finset.Subset.rfl⟩
    have h1 : mk3Matroid.IsIndep {1} :=
      ⟨{0, 1}, by decide, by decide⟩
    have hval : ∀ b0 b2 : Bool,
        maxFeasibleSum mk3Matroid.IsIndep hEmpty
          (fun i => (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![b0, true, b2] i)) =
        if b0 || b2 then (8 : ℝ) else 4 := by
      intro b0 b2
      apply le_antisymm
      · refine maxFeasibleSum_le hEmpty _ fun S hS => ?_
        have hS2 : S.card ≤ 2 := hcard_ind S hS
        have hbound_elem : ∀ i : Fin 3,
            (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![b0, true, b2] i) ≤
              if b0 || b2 then (4 : ℝ) else if i = 1 then 4 else 0 := by
          intro i
          fin_cases i <;> cases b0 <;> cases b2 <;>
            norm_num [mk3WitnessBoxes, mk3WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
        cases b0 <;> cases b2
        · -- `b0 = false, b2 = false`: only `i = 1` has value `4`, others `0`
          calc ∑ i ∈ S, (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![false, true, false] i)
              ≤ ∑ i ∈ S, (if i = (1 : Fin 3) then (4 : ℝ) else 0) :=
                Finset.sum_le_sum fun i _ => hbound_elem i
            _ ≤ ∑ i : Fin 3, (if i = (1 : Fin 3) then (4 : ℝ) else 0) :=
                Finset.sum_le_univ_sum_of_nonneg fun i => by split_ifs <;> norm_num
            _ = 4 := by simp
        · calc ∑ i ∈ S, (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![false, true, true] i)
              ≤ ∑ _i ∈ S, (4 : ℝ) := Finset.sum_le_sum fun i _ => hbound_elem i
            _ = (S.card : ℝ) * 4 := by simp
            _ ≤ 2 * 4 := by
                have h2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast hS2
                linarith
            _ = 8 := by norm_num
        · calc ∑ i ∈ S, (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![true, true, false] i)
              ≤ ∑ _i ∈ S, (4 : ℝ) := Finset.sum_le_sum fun i _ => hbound_elem i
            _ = (S.card : ℝ) * 4 := by simp
            _ ≤ 2 * 4 := by
                have h2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast hS2
                linarith
            _ = 8 := by norm_num
        · calc ∑ i ∈ S, (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![true, true, true] i)
              ≤ ∑ _i ∈ S, (4 : ℝ) := Finset.sum_le_sum fun i _ => hbound_elem i
            _ = (S.card : ℝ) * 4 := by simp
            _ ≤ 2 * 4 := by
                have h2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast hS2
                linarith
            _ = 8 := by norm_num
      · cases b0 <;> cases b2
        · have h := sum_le_maxFeasibleSum hEmpty
            (fun i => (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![false, true, false] i)) h1
          have h1v : (∑ i ∈ ({1} : Finset (Fin 3)),
              (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![false, true, false] i)) = 4 := by
            norm_num [mk3WitnessBoxes, mk3WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
          rw [h1v] at h; simpa using h
        · have h := sum_le_maxFeasibleSum hEmpty
            (fun i => (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![false, true, true] i)) h12
          have hv : (∑ i ∈ ({1, 2} : Finset (Fin 3)),
              (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![false, true, true] i)) = 8 := by
            rw [Finset.sum_pair (by decide)]
            norm_num [mk3WitnessBoxes, mk3WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
          rw [hv] at h; simpa using h
        · have h := sum_le_maxFeasibleSum hEmpty
            (fun i => (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![true, true, false] i)) h01
          have hv : (∑ i ∈ ({0, 1} : Finset (Fin 3)),
              (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![true, true, false] i)) = 8 := by
            rw [Finset.sum_pair (by decide)]
            norm_num [mk3WitnessBoxes, mk3WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
          rw [hv] at h; simpa using h
        · have h := sum_le_maxFeasibleSum hEmpty
            (fun i => (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![true, true, true] i)) h01
          have hv : (∑ i ∈ ({0, 1} : Finset (Fin 3)),
              (mk3WitnessBoxes i).cappedVal (mk3WitnessSigma i) (![true, true, true] i)) = 8 := by
            rw [Finset.sum_pair (by decide)]
            norm_num [mk3WitnessBoxes, mk3WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
          rw [hv] at h; simpa using h
    rw [hval true true, hval true false, hval false true, hval false false]
    norm_num
  have hopt := (singla18_matroid_poi_eq_one mk3Matroid mk3WitnessBoxes mk3Witness_isReservation).2.1
  dsimp only
  rw [hopt, hfree]
  norm_num

/-! ### Bipartite `P_4` `2`-Matroid Intersection Strict Gap Witness (`PoI = 23/22 > 1`) -/

/-- Left-endpoint partition matroid of bipartite path `P_4` (bases `{{0, 1}, {0, 2}}`). -/
def p4LeftBasesList : List (List (Fin 3)) := [[0, 1], [0, 2]]

/-- Constructed left-endpoint `FinMatroid 3` for `P_4`. -/
def p4LeftMatroid : FinMatroid 3 where
  rank := 2
  bases := (p4LeftBasesList.map List.toFinset).toFinset
  nonempty := listBases_nonempty [0, 1] p4LeftBasesList (by decide)
  homog := isHomogList_sound 2 p4LeftBasesList (by decide)
  mconvex := isMConvexList_sound p4LeftBasesList (by decide)

/-- Right-endpoint partition matroid of bipartite path `P_4` (bases `{{0, 2}, {1, 2}}`). -/
def p4RightBasesList : List (List (Fin 3)) := [[0, 2], [1, 2]]

/-- Constructed right-endpoint `FinMatroid 3` for `P_4`. -/
def p4RightMatroid : FinMatroid 3 where
  rank := 2
  bases := (p4RightBasesList.map List.toFinset).toFinset
  nonempty := listBases_nonempty [0, 2] p4RightBasesList (by decide)
  homog := isHomogList_sound 2 p4RightBasesList (by decide)
  mconvex := isMConvexList_sound p4RightBasesList (by decide)

/-- Pair of partition matroids whose common independent sets are the matchings of `P_4`. -/
def p4Matroids : Fin 2 → FinMatroid 3
  | ⟨0, _⟩ => p4LeftMatroid
  | ⟨1, _⟩ => p4RightMatroid

/-- Matching feasibility predicate on `P_4` as `2`-matroid intersection `IsCommonIndep p4Matroids`. -/
abbrev P4Matching : Finset (Fin 3) → Prop := IsCommonIndep p4Matroids

/-- Decidability of `P4Matching`. -/
instance instDecidablePredP4Matching : DecidablePred P4Matching := fun S =>
  inferInstanceAs (Decidable (∀ r : Fin 2, (p4Matroids r).IsIndep S))

/-- Exact characterization: `P4Matching S` holds iff `S ∈ {∅, {0}, {1}, {2}, {0, 2}}`. -/
theorem p4Matching_iff (S : Finset (Fin 3)) :
    P4Matching S ↔ S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 2} := by
  decide +revert

/-- Three-edge Pandora instance on `P_4`: outer edges `0, 2` yield `6` w.p. `1/2` (`c = 1`, `σ = 4`),
middle edge `1` yields deterministic `5` (`c = 0`, `σ = 5`). -/
noncomputable def p4WitnessBoxes : ∀ _i : Fin 3, PandoraBox Bool
  | ⟨0, _⟩ => bernoulliBox (1 / 2) 6 1 (by norm_num) (by norm_num) (by norm_num)
  | ⟨1, _⟩ => bernoulliBox 1 5 0 (by norm_num) (by norm_num) (by norm_num)
  | ⟨2, _⟩ => bernoulliBox (1 / 2) 6 1 (by norm_num) (by norm_num) (by norm_num)

/-- Reservation prices `(4, 5, 4)` for `p4WitnessBoxes`. -/
def p4WitnessSigma : Fin 3 → ℝ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 4

/-- Verification that `(4, 5, 4)` are exact reservation prices for `p4WitnessBoxes`. -/
theorem p4Witness_isReservation :
    ∀ i : Fin 3, (p4WitnessBoxes i).IsReservationValue (p4WitnessSigma i) := by
  intro i
  fin_cases i
  · change (bernoulliBox (1 / 2) 6 1 (by norm_num) (by norm_num) (by norm_num)).IsReservationValue 4
    rw [show (4 : ℝ) = 6 - 1 / (1 / 2) by norm_num]
    exact bernoulliBox_reservationValue (1 / 2) 6 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · change (bernoulliBox 1 5 0 (by norm_num) (by norm_num) (by norm_num)).IsReservationValue 5
    have h := bernoulliBox_reservationValue 1 5 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    simpa using h
  · change (bernoulliBox (1 / 2) 6 1 (by norm_num) (by norm_num) (by norm_num)).IsReservationValue 4
    rw [show (4 : ℝ) = 6 - 1 / (1 / 2) by norm_num]
    exact bernoulliBox_reservationValue (1 / 2) 6 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Optimal adaptive Pandora policy on `P_4`: open free edge `1`, then open edge `0`; if `X₀ = 6`,
open edge `2` (taking `{0, 2}` if `X₂ = 6` else `{0}`); if `X₀ = 0`, stop immediately and take `{1}`. -/
def p4OptPolicy : SearchPolicy 3 (fun _ => Bool) P4Matching :=
  .probe 1 fun _ =>
    .probe 0 fun b0 =>
      if b0 then
        .probe 2 fun b2 =>
          if b2 then .stop {0, 2} ((p4Matching_iff _).mpr (by simp))
          else .stop {0} ((p4Matching_iff _).mpr (by simp))
      else
        .stop {1} ((p4Matching_iff _).mpr (by simp))

/-- `p4OptPolicy` is a valid adaptive search policy. -/
theorem p4OptPolicy_valid : p4OptPolicy.Valid := by
  refine ⟨by simp, fun _ => ⟨by simp, fun b0 => ?_⟩⟩
  cases b0
  · simp [SearchPolicy.ValidFrom]
  · refine ⟨by decide, fun b2 => ?_⟩
    cases b2
    · simp [SearchPolicy.ValidFrom]
    · simp [SearchPolicy.ValidFrom]; decide

private theorem p4_stopVal_le (U : Finset (Fin 3)) (obs : Fin 3 → Bool) :
    maxFeasibleSum (fun S => P4Matching S ∧ S ⊆ Uᶜ)
      ⟨(p4Matching_iff ∅).mpr (Or.inl rfl), Finset.empty_subset _⟩
      (fun i => (p4WitnessBoxes i).val (obs i)) =
    max (if (1 : Fin 3) ∉ U ∧ obs 1 then (5 : ℝ) else 0)
      ((if (0 : Fin 3) ∉ U ∧ obs 0 then (6 : ℝ) else 0) +
       (if (2 : Fin 3) ∉ U ∧ obs 2 then (6 : ℝ) else 0)) := by
  set ℱU : Finset (Fin 3) → Prop := fun S => P4Matching S ∧ S ⊆ Uᶜ
  set hEmptyU : ℱU ∅ := ⟨(p4Matching_iff ∅).mpr (Or.inl rfl), Finset.empty_subset _⟩
  set v0 : ℝ := if (0 : Fin 3) ∉ U ∧ obs 0 then 6 else 0
  set v1 : ℝ := if (1 : Fin 3) ∉ U ∧ obs 1 then 5 else 0
  set v2 : ℝ := if (2 : Fin 3) ∉ U ∧ obs 2 then 6 else 0
  have hv0_nn : 0 ≤ v0 := by dsimp [v0]; split_ifs <;> norm_num
  have hv1_nn : 0 ≤ v1 := by dsimp [v1]; split_ifs <;> norm_num
  have hv2_nn : 0 ≤ v2 := by dsimp [v2]; split_ifs <;> norm_num
  have hval0 : (p4WitnessBoxes 0).val (obs 0) = if obs 0 then 6 else 0 := rfl
  have hval1 : (p4WitnessBoxes 1).val (obs 1) = if obs 1 then 5 else 0 := rfl
  have hval2 : (p4WitnessBoxes 2).val (obs 2) = if obs 2 then 6 else 0 := rfl
  apply le_antisymm
  · refine maxFeasibleSum_le (ℱ := ℱU) hEmptyU _ fun S ⟨hSm, hSU⟩ => ?_
    rcases (p4Matching_iff S).mp hSm with rfl | rfl | rfl | rfl | rfl
    · simp only [Finset.sum_empty]; exact le_trans hv1_nn (le_max_left _ _)
    · rw [Finset.sum_singleton, hval0]
      have h0U : (0 : Fin 3) ∉ U := by simpa using hSU (Finset.mem_singleton_self 0)
      have hle : (if obs 0 then (6 : ℝ) else 0) ≤ v0 := by dsimp [v0]; simp [h0U]
      exact le_trans hle (le_trans (le_add_of_nonneg_right hv2_nn) (le_max_right _ _))
    · rw [Finset.sum_singleton, hval1]
      have h1U : (1 : Fin 3) ∉ U := by simpa using hSU (Finset.mem_singleton_self 1)
      have hle : (if obs 1 then (5 : ℝ) else 0) ≤ v1 := by dsimp [v1]; simp [h1U]
      exact le_trans hle (le_max_left _ _)
    · rw [Finset.sum_singleton, hval2]
      have h2U : (2 : Fin 3) ∉ U := by simpa using hSU (Finset.mem_singleton_self 2)
      have hle : (if obs 2 then (6 : ℝ) else 0) ≤ v2 := by dsimp [v2]; simp [h2U]
      exact le_trans hle (le_trans (le_add_of_nonneg_left hv0_nn) (le_max_right _ _))
    · rw [Finset.sum_pair (by decide), hval0, hval2]
      have h0U : (0 : Fin 3) ∉ U := by simpa using hSU (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))
      have h2U : (2 : Fin 3) ∉ U := by simpa using hSU (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))
      have hle0 : (if obs 0 then (6 : ℝ) else 0) ≤ v0 := by dsimp [v0]; simp [h0U]
      have hle2 : (if obs 2 then (6 : ℝ) else 0) ≤ v2 := by dsimp [v2]; simp [h2U]
      exact le_trans (add_le_add hle0 hle2) (le_max_right _ _)
  · refine max_le ?_ ?_
    · by_cases h1 : (1 : Fin 3) ∉ U ∧ obs 1
      · have hle := sum_le_maxFeasibleSum (ℱ := ℱU) hEmptyU
          (fun i => (p4WitnessBoxes i).val (obs i))
          (S := {1}) ⟨(p4Matching_iff _).mpr (by simp),
            Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr h1.1)⟩
        rw [Finset.sum_singleton, hval1, ite_eq_left_iff.mpr (fun h => absurd h1.2 h)] at hle
        dsimp [v1]; simp only [h1]; exact hle
      · dsimp [v1]; simp only [h1, ↓reduceIte]; exact maxFeasibleSum_nonneg (ℱ := ℱU) hEmptyU _
    · by_cases h0 : (0 : Fin 3) ∉ U ∧ obs 0
      · by_cases h2 : (2 : Fin 3) ∉ U ∧ obs 2
        · have hle := sum_le_maxFeasibleSum (ℱ := ℱU) hEmptyU
            (fun i => (p4WitnessBoxes i).val (obs i))
            (S := {0, 2}) ⟨(p4Matching_iff _).mpr (by simp), by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_compl.mpr h0.1
              · exact Finset.mem_compl.mpr h2.1⟩
          rw [Finset.sum_pair (by decide), hval0, hval2,
            ite_eq_left_iff.mpr (fun h => absurd h0.2 h),
            ite_eq_left_iff.mpr (fun h => absurd h2.2 h)] at hle
          dsimp [v0, v2]; simp only [h0, h2]; exact hle
        · have hle := sum_le_maxFeasibleSum (ℱ := ℱU) hEmptyU
            (fun i => (p4WitnessBoxes i).val (obs i))
            (S := {0}) ⟨(p4Matching_iff _).mpr (by simp),
              Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr h0.1)⟩
          rw [Finset.sum_singleton, hval0, ite_eq_left_iff.mpr (fun h => absurd h0.2 h)] at hle
          dsimp [v0, v2]; simp only [h0, h2, ↓reduceIte, add_zero]; exact hle
      · by_cases h2 : (2 : Fin 3) ∉ U ∧ obs 2
        · have hle := sum_le_maxFeasibleSum (ℱ := ℱU) hEmptyU
            (fun i => (p4WitnessBoxes i).val (obs i))
            (S := {2}) ⟨(p4Matching_iff _).mpr (by simp),
              Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr h2.1)⟩
          rw [Finset.sum_singleton, hval2, ite_eq_left_iff.mpr (fun h => absurd h2.2 h)] at hle
          dsimp [v0, v2]; simp only [h0, h2, ↓reduceIte, zero_add]; exact hle
        · dsimp [v0, v2]; simp only [h0, h2, ↓reduceIte, add_zero]
          exact maxFeasibleSum_nonneg (ℱ := ℱU) hEmptyU _

-- Closed-form upper bound on `bellmanVal` for `p4WitnessBoxes`: certifies `bellmanVal ≤ 11/2` at
-- `U = Finset.univ` across all `8` subsets `U ⊆ Fin 3` and all outcomes `obs`.
private noncomputable def p4BellmanUB (U : Finset (Fin 3)) (obs : Fin 3 → Bool) : ℝ :=
  -- Exact closed-form DP table: depends only on `(0 ∈ U, 1 ∈ U, 2 ∈ U, obs)`.
  -- Already-realized values (treating unopened `1` as freely revealable to `5`!):
  let has1 : Bool := (1 : Fin 3) ∈ U || obs 1
  let o0 : Bool := (0 : Fin 3) ∉ U && obs 0
  let o2 : Bool := (2 : Fin 3) ∉ U && obs 2
  match decide ((0 : Fin 3) ∈ U), decide ((2 : Fin 3) ∈ U) with
  | false, false => max (if has1 then (5 : ℝ) else 0) ((if o0 then 6 else 0) + (if o2 then 6 else 0))
  | true,  false =>
      if o2 then 8
      else if has1 then 5
      else 2
  | false, true  =>
      if o0 then 8
      else if has1 then 5
      else 2
  | true,  true  =>
      if has1 then 11 / 2
      else 4

private theorem bellmanVal_p4_le_ub :
    ∀ (U : Finset (Fin 3)) (obs : Fin 3 → Bool),
      bellmanVal p4WitnessBoxes P4Matching ((p4Matching_iff ∅).mpr (Or.inl rfl)) U obs ≤
        p4BellmanUB U obs := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h m ih =>
      intro obs
      rw [bellmanVal.eq_def, p4_stopVal_le]
      have hstop_le : max (if (1 : Fin 3) ∉ U ∧ obs 1 then (5 : ℝ) else 0)
          ((if (0 : Fin 3) ∉ U ∧ obs 0 then (6 : ℝ) else 0) +
           (if (2 : Fin 3) ∉ U ∧ obs 2 then (6 : ℝ) else 0)) ≤ p4BellmanUB U obs := by
        unfold p4BellmanUB
        by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;>
          by_cases h2 : (2 : Fin 3) ∈ U <;> cases hobs0 : obs 0 <;> cases hobs1 : obs 1 <;>
          cases hobs2 : obs 2 <;> simp [h0, h1, h2] <;> norm_num
      by_cases hU : U.Nonempty
      · simp only [hU, ↓reduceDIte]
        refine max_le hstop_le (Finset.sup'_le _ _ fun ⟨i, hi⟩ _ => ?_)
        have hrec : ∀ x : Bool,
            bellmanVal p4WitnessBoxes P4Matching ((p4Matching_iff ∅).mpr (Or.inl rfl))
              (U.erase i) (Function.update obs i x) ≤
              p4BellmanUB (U.erase i) (Function.update obs i x) := fun x =>
          ih _ (hcard ▸ Finset.card_erase_lt_of_mem hi) (U.erase i) rfl (Function.update obs i x)
        have hstep := sub_le_sub_right ((p4WitnessBoxes i).dist.expect_mono hrec)
          (p4WitnessBoxes i).cost
        refine le_trans hstep ?_
        fin_cases i
        · change (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)).expect
            (fun x => p4BellmanUB (U.erase 0) (Function.update obs 0 x)) - 1 ≤ p4BellmanUB U obs
          rw [ProbDist.expect_bernoulli]
          unfold p4BellmanUB
          have h0 : (0 : Fin 3) ∈ U := hi
          by_cases h1 : (1 : Fin 3) ∈ U <;> by_cases h2 : (2 : Fin 3) ∈ U <;>
            cases hobs1 : obs 1 <;> cases hobs2 : obs 2 <;>
            simp [h0, h1, h2, hobs1, hobs2] <;> norm_num
        · change (ProbDist.bernoulli 1 (by norm_num) (by norm_num)).expect
            (fun x => p4BellmanUB (U.erase 1) (Function.update obs 1 x)) - 0 ≤ p4BellmanUB U obs
          rw [ProbDist.expect_bernoulli]
          unfold p4BellmanUB
          have h1 : (1 : Fin 3) ∈ U := hi
          by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h2 : (2 : Fin 3) ∈ U <;>
            cases hobs0 : obs 0 <;> cases hobs2 : obs 2 <;>
            simp [h0, h1, h2, hobs0, hobs2]
        · change (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)).expect
            (fun x => p4BellmanUB (U.erase 2) (Function.update obs 2 x)) - 1 ≤ p4BellmanUB U obs
          rw [ProbDist.expect_bernoulli]
          unfold p4BellmanUB
          have h2 : (2 : Fin 3) ∈ U := hi
          by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;>
            cases hobs0 : obs 0 <;> cases hobs1 : obs 1 <;>
            simp [h0, h1, h2, hobs0, hobs1] <;> norm_num
      · simp only [hU, ↓reduceDIte]; exact hstop_le

/-- **Bipartite `P_4` `2`-Matroid Intersection Strict Gap Witness (`p4_two_matroid_poi_23_22_witness`):**
On bipartite `P_4` matchings (`IsCommonIndep p4Matroids`, a `2`-matroid intersection on `3` edges):
1. `freeInfoSurrogateOpt = 23 / 4`,
2. `p4OptPolicy` is valid and achieves expected utility `11 / 2`,
3. Every valid adaptive policy `π` satisfies `π.expectUtility p4WitnessBoxes ≤ 11 / 2`,
4. Therefore the exact Price of Information is `(23 / 4) / (11 / 2) = 23 / 22 > 1` (strictly
   separating `2`-matroid intersections from single matroids where `PoI(M) = 1`). -/
theorem p4_two_matroid_poi_23_22_witness :
    let hEmpty : P4Matching ∅ := (p4Matching_iff ∅).mpr (Or.inl rfl)
    freeInfoSurrogateOpt p4WitnessBoxes p4WitnessSigma P4Matching hEmpty = 23 / 4 ∧
    p4OptPolicy.expectUtility p4WitnessBoxes = 11 / 2 ∧
    (∀ π : SearchPolicy 3 (fun _ => Bool) P4Matching, π.Valid →
      π.expectUtility p4WitnessBoxes ≤ 11 / 2) ∧
    freeInfoSurrogateOpt p4WitnessBoxes p4WitnessSigma P4Matching hEmpty /
      p4OptPolicy.expectUtility p4WitnessBoxes = 23 / 22 ∧
    (1 : ℝ) < 23 / 22 := by
  set hEmpty : P4Matching ∅ := (p4Matching_iff ∅).mpr (Or.inl rfl)
  have hfree : freeInfoSurrogateOpt p4WitnessBoxes p4WitnessSigma P4Matching hEmpty = 23 / 4 := by
    unfold freeInfoSurrogateOpt
    rw [expect_three_detMid rfl rfl rfl]
    have hval : ∀ b0 b2 : Bool,
        maxFeasibleSum P4Matching hEmpty
          (fun i => (p4WitnessBoxes i).cappedVal (p4WitnessSigma i) (![b0, true, b2] i)) =
        if b0 && b2 then (8 : ℝ) else 5 := by
      intro b0 b2
      apply le_antisymm
      · refine maxFeasibleSum_le hEmpty _ fun S hS => ?_
        rcases (p4Matching_iff S).mp hS with rfl | rfl | rfl | rfl | rfl
        · simp only [Finset.sum_empty]; cases b0 <;> cases b2 <;> norm_num
        · rw [Finset.sum_singleton]
          cases b0 <;> cases b2 <;>
            norm_num [p4WitnessBoxes, p4WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
        · rw [Finset.sum_singleton]
          cases b0 <;> cases b2 <;>
            norm_num [p4WitnessBoxes, p4WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
        · rw [Finset.sum_singleton]
          cases b0 <;> cases b2 <;>
            norm_num [p4WitnessBoxes, p4WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
        · rw [Finset.sum_pair (by decide)]
          cases b0 <;> cases b2 <;>
            norm_num [p4WitnessBoxes, p4WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
      · cases b0 <;> cases b2
        · have h := sum_le_maxFeasibleSum hEmpty
            (fun i => (p4WitnessBoxes i).cappedVal (p4WitnessSigma i) (![false, true, false] i))
            ((p4Matching_iff {1}).mpr (by simp))
          have hv : (∑ i ∈ ({1} : Finset (Fin 3)),
              (p4WitnessBoxes i).cappedVal (p4WitnessSigma i) (![false, true, false] i)) = 5 := by
            norm_num [p4WitnessBoxes, p4WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
          rw [hv] at h; simpa using h
        · have h := sum_le_maxFeasibleSum hEmpty
            (fun i => (p4WitnessBoxes i).cappedVal (p4WitnessSigma i) (![false, true, true] i))
            ((p4Matching_iff {1}).mpr (by simp))
          have hv : (∑ i ∈ ({1} : Finset (Fin 3)),
              (p4WitnessBoxes i).cappedVal (p4WitnessSigma i) (![false, true, true] i)) = 5 := by
            norm_num [p4WitnessBoxes, p4WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
          rw [hv] at h; simpa using h
        · have h := sum_le_maxFeasibleSum hEmpty
            (fun i => (p4WitnessBoxes i).cappedVal (p4WitnessSigma i) (![true, true, false] i))
            ((p4Matching_iff {1}).mpr (by simp))
          have hv : (∑ i ∈ ({1} : Finset (Fin 3)),
              (p4WitnessBoxes i).cappedVal (p4WitnessSigma i) (![true, true, false] i)) = 5 := by
            norm_num [p4WitnessBoxes, p4WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
          rw [hv] at h; simpa using h
        · have h := sum_le_maxFeasibleSum hEmpty
            (fun i => (p4WitnessBoxes i).cappedVal (p4WitnessSigma i) (![true, true, true] i))
            ((p4Matching_iff {0, 2}).mpr (by simp))
          have hv : (∑ i ∈ ({0, 2} : Finset (Fin 3)),
              (p4WitnessBoxes i).cappedVal (p4WitnessSigma i) (![true, true, true] i)) = 8 := by
            rw [Finset.sum_pair (by decide)]
            norm_num [p4WitnessBoxes, p4WitnessSigma, bernoulliBox, PandoraBox.cappedVal]
          rw [hv] at h; simpa using h
    rw [hval true true, hval true false, hval false true, hval false false]
    norm_num
  have hopt_u : p4OptPolicy.expectUtility p4WitnessBoxes = 11 / 2 := by
    unfold SearchPolicy.expectUtility
    rw [expect_three_detMid rfl rfl rfl]
    have hu_tt : p4OptPolicy.utility p4WitnessBoxes ![true, true, true] = 10 := by
      have ha : p4OptPolicy.accepted ![true, true, true] = {0, 2} := rfl
      have hi : p4OptPolicy.inspected ![true, true, true] = {0, 1, 2} := by decide
      unfold SearchPolicy.utility
      rw [ha, hi, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      norm_num [p4WitnessBoxes, bernoulliBox]
    have hu_tf : p4OptPolicy.utility p4WitnessBoxes ![true, true, false] = 4 := by
      have ha : p4OptPolicy.accepted ![true, true, false] = {0} := rfl
      have hi : p4OptPolicy.inspected ![true, true, false] = {0, 1, 2} := by decide
      unfold SearchPolicy.utility
      rw [ha, hi, Finset.sum_singleton,
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      norm_num [p4WitnessBoxes, bernoulliBox]
    have hu_ft : p4OptPolicy.utility p4WitnessBoxes ![false, true, true] = 4 := by
      have ha : p4OptPolicy.accepted ![false, true, true] = {1} := rfl
      have hi : p4OptPolicy.inspected ![false, true, true] = {0, 1} := by decide
      unfold SearchPolicy.utility
      rw [ha, hi, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      norm_num [p4WitnessBoxes, bernoulliBox]
    have hu_ff : p4OptPolicy.utility p4WitnessBoxes ![false, true, false] = 4 := by
      have ha : p4OptPolicy.accepted ![false, true, false] = {1} := rfl
      have hi : p4OptPolicy.inspected ![false, true, false] = {0, 1} := by decide
      unfold SearchPolicy.utility
      rw [ha, hi, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      norm_num [p4WitnessBoxes, bernoulliBox]
    rw [hu_tt, hu_tf, hu_ft, hu_ff]
    norm_num
  have hub : ∀ π : SearchPolicy 3 (fun _ => Bool) P4Matching, π.Valid →
      π.expectUtility p4WitnessBoxes ≤ 11 / 2 := by
    intro π hvalid
    have h1 := bellmanVal_ge_policy_utility p4WitnessBoxes hEmpty (fun _ => false) hvalid
    have h2 := bellmanVal_p4_le_ub Finset.univ (fun _ => false)
    have h3 : p4BellmanUB Finset.univ (fun _ => false) = 11 / 2 := by
      unfold p4BellmanUB; simp
    linarith
  refine ⟨hfree, hopt_u, hub, ?_, by norm_num⟩
  rw [hfree, hopt_u]
  norm_num

end ExactSeparationWitnesses

end PNP.SinglaPriceOfInformationFrugalCore
