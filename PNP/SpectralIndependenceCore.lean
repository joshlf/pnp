/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.FinCases
import PNP.JVV86SelfReducibleTreeCore
import PNP.IndependentSetAndVertexCoverCNFCore

/-!
# Spectral Independence, Glauber Dynamics, & Weitz Tree Uniqueness (`SpectralIndependenceCore`)

This module formalizes the finite-state Markov chain, hardcore Gibbs distribution, Weitz tree
uniqueness threshold, pairwise influence matrix, spectral independence, and approximate variance
factorization foundations underlying optimal mixing of Glauber dynamics below criticality:

1. **Hardcore Gibbs Distribution over `SimpleGraphSpec n` (`Section 1`):**
   - Defines Boolean independent-set configurations `isIndSetBool G σ` (proven equivalent to
     `IsIndSet G` in `PNP.IndependentSetAndVertexCoverCNFCore`), Hamming size `indSetSize σ`,
     fugacity weights `hardcoreWeight G lam σ = λ^{|σ|}`, partition function
     `hardcorePartitionFn G lam`, and the exact rational Gibbs distribution
     `hardcoreGibbs G lam hlam : RatDist (Fin n → Bool)`.
   - Proves strict positivity `1 ≤ hardcorePartitionFn G lam`, the upper bound
     `hardcorePartitionFn G lam ≤ (1 + lam) ^ n`, and reduction to the uniform independent-set
     distribution at `lam = 1` (`hardcoreGibbs_one_eq_unifOn`).
2. **Reversible Finite Markov Chains, Dirichlet Forms, & Glauber Dynamics (`Section 2`):**
   - Defines `markovStep`, `markovRun`, `IsReversible`, `IsStationary`, `applyKernel`, `l2Inner`,
     `dirichletForm`, `chiSqDist`, `IsPSDKernel`, `lazyKernel`, and `SpectralGap`.
   - Proves unconditionally over `ℚ`:
     - `reversible_implies_stationary` and `reversible_self_adjoint`,
     - `dirichletForm_eq_inner_sub` (`ℰ(f, f) = ⟨f, (I - P) f⟩_π`),
     - `lazyKernel_reversible` and `lazyKernel_psd` (every lazy reversible chain is PSD),
     - `spectralGap_variance_contraction` and `chiSq_contraction_of_spectralGap`
       (`χ²(ν P^t ‖ π) ≤ (1 - γ)^t · χ²(ν ‖ π)`),
     - `four_mul_tvDist_sq_le_chiSqDist` (`4 · d_TV(ν, π)² ≤ χ²(ν ‖ π)`) and
       `mixing_tvDist_le_of_spectralGap`.
   - Constructs the explicit single-site Glauber dynamics kernel `glauberKernel G lam hlam` and
     its lazy version `lazyGlauberKernel`, proving exact detailed balance
     (`glauberKernel_reversible`), stationarity (`glauberKernel_stationary`), and the exact
     conditional-variance Dirichlet identity (`glauber_dirichletForm_eq_avg_condVar`).
3. **Weitz Tree-Uniqueness Threshold `λ_c(Δ)` & SAW Contraction (`Section 3`):**
   - Defines `treeUniquenessThreshold Δ = (Δ - 1)^(Δ - 1) / (Δ - 2)^Δ` for `Δ ≥ 3`, proving exact
     rational evaluations `λ_c(3) = 4` (`4.0`), `λ_c(4) = 27 / 16` (`1.6875`), and
     `λ_c(5) = 256 / 243`, plus strict monotonicity.
   - Defines Weitz's Bethe-tree occupancy recursion `weitzTreeRec d lam r = lam / (1 + r)^d`,
     proves exact fixed-point criticality at `r_c(Δ) = 1 / (Δ - 2)`
     (`weitzTreeRec_fixedPoint_at_critical`, `weitz_critical_derivative_eq_one`), subcritical
     derivative contraction `d · r* / (1 + r*) < 1` (`weitz_subcritical_derivative_lt_one`), and
     exact Lipschitz contraction (`weitzTreeRec_lipschitz`).
4. **Pairwise Influence Matrix `Ψ`, `η`-Spectral Independence, & Entropic/Variance Factorization
   (`Section 4`):**
   - Defines `marginalProb`, `condMarginalProb`, `condMarginalProbZero`, signed pairwise influence
     `influenceMatrix μ u v = Pr[σ_v = 1 | σ_u = 1] - Pr[σ_v = 1 | σ_u = 0]`, `IsSpectralIndependent`,
     `HasBoundedRowInfluence`, `HasVarianceFactorization`, and `HasChiSqEntropicIndep`.
   - Proves the exact influence–covariance identity (`influenceMatrix_mul_var_eq_cov`), Gershgorin
     row-sum spectral independence (`rowInfluence_implies_spectralIndependent`), zero spectral
     independence of product distributions (`productDist_zero_spectralIndependent`), and the exact
     variance-factorization to Glauber spectral-gap theorem
     (`varianceFactorization_implies_glauber_spectralGap`: `γ ≥ 1 / (C · n)`).
   - Connects subcritical `FPAUS` mixing to `JVV86` `FPRAS` and provides concrete `K_2` rational
     witnesses verified by exact arithmetic.

## References & Prior Art

- Nima Anari, Kuikui Liu, and Shayan Oveis Gharan (2020), *"Spectral Independence in
  High-Dimensional Expanders and Applications to the Hardcore Model"*, *FOCS 2020*, pp. 1319–1330
  (`doi:10.1109/FOCS46700.2020.00125`).
- Zongchen Chen, Kuikui Liu, and Eric Vigoda (2021), *"Optimal Mixing of Glauber Dynamics:
  Entropy Factorization via High-Dimensional Expansion"*, *STOC 2021*, pp. 1537–1550
  (`doi:10.1145/3406325.3451035`).
- Nima Anari, Vishesh Jain, Frederic Koehler, Huy Tuan Pham, and Thuy-Duong Vuong (2022),
  *"Entropic Independence: Optimal Mixing of Down-Up Random Walks"*, *STOC 2022*, pp. 1418–1430
  (`doi:10.1145/3519935.3520048`).
- Dror Weitz (2006), *"Counting Independent Sets Up to the Tree Threshold"*, *STOC 2006*,
  pp. 140–149 (`doi:10.1145/1132516.1132538`).
- Prior Lean 4 approximate-counting and Markov-chain formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`FPAUS/*`, `FPRAS.lean`, `MarkovChain/*`).
-/

set_option autoImplicit false

namespace PNP.SpectralIndependenceCore

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet)

/-! ## Section 1: Hardcore Gibbs Distribution over `SimpleGraphSpec n` -/

section HardcoreGibbs

/-- Support vertex set of a Boolean spin configuration `σ : Fin n → Bool`. -/
def spinSupport {n : Nat} (σ : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun v => σ v = true)

/-- Boolean decision procedure testing whether `σ : Fin n → Bool` encodes an independent set of `G`. -/
def isIndSetBool {n : Nat} (G : SimpleGraphSpec n) (σ : Fin n → Bool) : Bool :=
  (List.finRange n).all fun u =>
    (List.finRange n).all fun v =>
      !(σ u && σ v && G.adj u v)

/-- Exact equivalence between `isIndSetBool G σ = true` and `IsIndSet G (spinSupport σ)`. -/
theorem isIndSetBool_iff_isIndSet {n : Nat} (G : SimpleGraphSpec n) (σ : Fin n → Bool) :
    isIndSetBool G σ = true ↔ IsIndSet G (spinSupport σ) := by
  unfold isIndSetBool IsIndSet spinSupport
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true',
    Bool.and_eq_false_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h u hu v hv
    rcases h u v with h1 | h2
    · rcases h1 with hu0 | hv0
      · simp [hu] at hu0
      · simp [hv] at hv0
    · exact h2
  · intro h u v
    by_cases hu : σ u = true
    · by_cases hv : σ v = true
      · exact Or.inr (h u hu v hv)
      · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hv))
    · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hu))

/-- The all-`false` empty configuration `⊥` is always an independent set of any `G`. -/
@[simp] theorem isIndSetBool_empty {n : Nat} (G : SimpleGraphSpec n) :
    isIndSetBool G (fun _ => false) = true := by
  rw [isIndSetBool_iff_isIndSet]
  intro u hu
  simp [spinSupport] at hu

/-- Hamming weight (cardinality of the occupied vertex set) of `σ : Fin n → Bool`. -/
def indSetSize {n : Nat} (σ : Fin n → Bool) : Nat :=
  (spinSupport σ).card

/-- The empty configuration has size `0`. -/
@[simp] theorem indSetSize_empty (n : Nat) : indSetSize (fun _ : Fin n => false) = 0 := by
  simp [indSetSize, spinSupport]

/-- Unnormalized hardcore Gibbs weight `w_{G, λ}(σ) = λ^{|σ|}` if `σ` is an independent set, else `0`. -/
def hardcoreWeight {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) (σ : Fin n → Bool) : ℚ :=
  if isIndSetBool G σ = true then lam ^ indSetSize σ else 0

/-- Hardcore weight of the empty configuration is always `1`. -/
@[simp] theorem hardcoreWeight_empty {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) :
    hardcoreWeight G lam (fun _ => false) = 1 := by
  simp [hardcoreWeight]

/-- Hardcore weights are nonnegative whenever `0 ≤ lam`. -/
theorem hardcoreWeight_nonneg {n : Nat} (G : SimpleGraphSpec n) {lam : ℚ} (hlam : 0 ≤ lam)
    (σ : Fin n → Bool) : 0 ≤ hardcoreWeight G lam σ := by
  unfold hardcoreWeight
  split_ifs
  · exact pow_nonneg hlam _
  · exact le_rfl

/-- Partition function `Z_G(λ) = ∑_σ w_{G, λ}(σ)` of the hardcore model on `G` at fugacity `λ`. -/
def hardcorePartitionFn {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) : ℚ :=
  ∑ σ : Fin n → Bool, hardcoreWeight G lam σ

/-- The hardcore partition function is at least `1` (hence strictly positive) for every `0 ≤ lam`. -/
theorem one_le_hardcorePartitionFn {n : Nat} (G : SimpleGraphSpec n) {lam : ℚ} (hlam : 0 ≤ lam) :
    1 ≤ hardcorePartitionFn G lam := by
  unfold hardcorePartitionFn
  have hle : hardcoreWeight G lam (fun _ => false) ≤
      ∑ σ : Fin n → Bool, hardcoreWeight G lam σ :=
    Finset.single_le_sum (fun σ _ => hardcoreWeight_nonneg G hlam σ) (Finset.mem_univ _)
  simpa using hle

/-- Strict positivity of `hardcorePartitionFn G lam` for `0 ≤ lam`. -/
theorem hardcorePartitionFn_pos {n : Nat} (G : SimpleGraphSpec n) {lam : ℚ} (hlam : 0 ≤ lam) :
    0 < hardcorePartitionFn G lam :=
  lt_of_lt_of_le (by norm_num) (one_le_hardcorePartitionFn G hlam)

/-- Binomial upper bound `Z_G(λ) ≤ (1 + λ) ^ n` on any `n`-vertex graph for `0 ≤ λ`. -/
theorem hardcorePartitionFn_le_one_add_pow {n : Nat} (G : SimpleGraphSpec n) {lam : ℚ}
    (hlam : 0 ≤ lam) : hardcorePartitionFn G lam ≤ (1 + lam) ^ n := by
  have hle : hardcorePartitionFn G lam ≤ ∑ σ : Fin n → Bool, lam ^ indSetSize σ := by
    unfold hardcorePartitionFn hardcoreWeight
    refine Finset.sum_le_sum fun σ _ => ?_
    split_ifs
    · exact le_rfl
    · exact pow_nonneg hlam _
  have hprod : ∑ σ : Fin n → Bool, lam ^ indSetSize σ = (1 + lam) ^ n := by
    have hterm : ∀ σ : Fin n → Bool,
        lam ^ indSetSize σ = ∏ v : Fin n, (if σ v = true then lam else 1) := fun σ => by
      unfold indSetSize spinSupport
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b = true then lam else 1)]
    have hbool : (∑ b : Bool, if b = true then lam else 1) = 1 + lam := by
      rw [Fintype.sum_bool]
      change (if true = true then lam else 1) + (if false = true then lam else 1) = 1 + lam
      simp only [ite_true, Bool.false_eq_true, ite_false]
      ring
    simp_rw [hbool]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linarith

/-- Exact rational hardcore Gibbs distribution `μ_{G, λ}(σ) = w_{G, λ}(σ) / Z_G(λ)` on `Fin n → Bool`. -/
def hardcoreGibbs {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam) :
    RatDist (Fin n → Bool) where
  p σ := hardcoreWeight G lam σ / hardcorePartitionFn G lam
  nonneg σ := div_nonneg (hardcoreWeight_nonneg G hlam σ)
    (le_of_lt (hardcorePartitionFn_pos G hlam))
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (hardcorePartitionFn_pos G hlam))

/-- Point mass of `hardcoreGibbs G lam hlam`. -/
@[simp] theorem hardcoreGibbs_apply {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam)
    (σ : Fin n → Bool) :
    (hardcoreGibbs G lam hlam).p σ = hardcoreWeight G lam σ / hardcorePartitionFn G lam := rfl

/-- Finite set of all independent-set Boolean configurations of `G`. -/
def indSetConfigs {n : Nat} (G : SimpleGraphSpec n) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun σ => isIndSetBool G σ = true)

/-- `indSetConfigs G` is always nonempty because it contains the empty configuration. -/
theorem indSetConfigs_nonempty {n : Nat} (G : SimpleGraphSpec n) :
    (indSetConfigs G).Nonempty :=
  ⟨fun _ => false, by simp [indSetConfigs]⟩

/-- At fugacity `λ = 1`, `hardcorePartitionFn G 1` equals the number of independent sets of `G`. -/
theorem hardcorePartitionFn_one_eq_card {n : Nat} (G : SimpleGraphSpec n) :
    hardcorePartitionFn G 1 = ((indSetConfigs G).card : ℚ) := by
  unfold hardcorePartitionFn hardcoreWeight indSetConfigs
  simp only [one_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- At fugacity `λ = 1`, `hardcoreGibbs G 1` coincides identically with `unifOn (indSetConfigs G)`. -/
theorem hardcoreGibbs_one_eq_unifOn {n : Nat} (G : SimpleGraphSpec n) :
    hardcoreGibbs G 1 (by norm_num) = unifOn (indSetConfigs G) (indSetConfigs_nonempty G) := by
  ext σ
  simp only [hardcoreGibbs_apply, hardcoreWeight, one_pow, hardcorePartitionFn_one_eq_card,
    unifOn_apply, indSetConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs
  · exact one_div _
  · simp

/-- Flipping coordinate `v` of configuration `σ` to Boolean value `b`. -/
def updateSpin {n : Nat} (σ : Fin n → Bool) (v : Fin n) (b : Bool) : Fin n → Bool :=
  fun u => if u = v then b else σ u

/-- `updateSpin σ v b` evaluates to `b` at `v`. -/
@[simp] theorem updateSpin_same {n : Nat} (σ : Fin n → Bool) (v : Fin n) (b : Bool) :
    updateSpin σ v b v = b := by
  simp [updateSpin]

/-- `updateSpin σ v b` agrees with `σ` at every `u ≠ v`. -/
@[simp] theorem updateSpin_ne {n : Nat} (σ : Fin n → Bool) {u v : Fin n} (h : u ≠ v) (b : Bool) :
    updateSpin σ v b u = σ u := by
  simp [updateSpin, h]

/-- Updating `v` twice overwrites the first value. -/
@[simp] theorem updateSpin_overwrite {n : Nat} (σ : Fin n → Bool) (v : Fin n) (b₁ b₂ : Bool) :
    updateSpin (updateSpin σ v b₁) v b₂ = updateSpin σ v b₂ := by
  funext u
  by_cases h : u = v <;> simp [updateSpin, h]

/-- Updating `v` to its current value `σ v` is the identity. -/
@[simp] theorem updateSpin_self {n : Nat} (σ : Fin n → Bool) (v : Fin n) :
    updateSpin σ v (σ v) = σ := by
  funext u
  by_cases h : u = v <;> simp [updateSpin, h]

/-- Predicate checking whether vertex `v` has any occupied neighbor in configuration `σ`. -/
def hasOccupiedNeighbor {n : Nat} (G : SimpleGraphSpec n) (σ : Fin n → Bool) (v : Fin n) : Bool :=
  (List.finRange n).any (fun u => G.adj v u && σ u)

/-- `hasOccupiedNeighbor` depends only on spins outside `v` (since `G` is irreflexive). -/
theorem hasOccupiedNeighbor_updateSpin {n : Nat} (G : SimpleGraphSpec n) (σ : Fin n → Bool)
    (v : Fin n) (b : Bool) :
    hasOccupiedNeighbor G (updateSpin σ v b) v = hasOccupiedNeighbor G σ v := by
  unfold hasOccupiedNeighbor
  congr 1
  funext u
  by_cases h : u = v
  · subst h; simp [G.irrefl]
  · simp [updateSpin, h]

/-- Removing `v` from an independent set always produces an independent set. -/
theorem isIndSetBool_updateSpin_false {n : Nat} (G : SimpleGraphSpec n) {σ : Fin n → Bool}
    (hσ : isIndSetBool G σ = true) (v : Fin n) :
    isIndSetBool G (updateSpin σ v false) = true := by
  rw [isIndSetBool_iff_isIndSet] at hσ ⊢
  intro u hu w hw
  simp only [spinSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
  have huv : u ≠ v := by intro heq; subst heq; simp at hu
  have hwv : w ≠ v := by intro heq; subst heq; simp at hw
  rw [updateSpin_ne σ huv] at hu
  rw [updateSpin_ne σ hwv] at hw
  exact hσ u (by simp [spinSupport, hu]) w (by simp [spinSupport, hw])

/-- Inserting `v` into `updateSpin σ v false` yields an independent set iff `v` has no occupied
neighbor in `σ` (assuming `updateSpin σ v false` is an independent set). -/
theorem isIndSetBool_updateSpin_true_iff {n : Nat} (G : SimpleGraphSpec n) {σ : Fin n → Bool}
    {v : Fin n} (h0 : isIndSetBool G (updateSpin σ v false) = true) :
    isIndSetBool G (updateSpin σ v true) = true ↔ hasOccupiedNeighbor G σ v = false := by
  rw [isIndSetBool_iff_isIndSet] at h0 ⊢
  unfold hasOccupiedNeighbor
  simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, not_exists, not_and]
  constructor
  · intro h1 u hadj hsu
    have huv : u ≠ v := by intro heq; subst heq; simp [G.irrefl] at hadj
    have hu_mem : u ∈ spinSupport (updateSpin σ v true) := by
      simp [spinSupport, updateSpin, huv, hsu]
    have hv_mem : v ∈ spinSupport (updateSpin σ v true) := by
      simp [spinSupport]
    have hfalse := h1 v hv_mem u hu_mem
    simp [hadj] at hfalse
  · intro hno u hu w hw
    simp only [spinSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    by_cases huv : u = v
    · by_cases hwv : w = v
      · rw [huv, hwv]; exact G.irrefl v
      · rw [huv]
        rw [updateSpin_ne σ hwv] at hw
        exact Bool.eq_false_iff.mpr fun hadj => hno w hadj hw
    · by_cases hwv : w = v
      · subst hwv
        rw [updateSpin_ne σ huv] at hu
        rw [G.symm]
        exact Bool.eq_false_iff.mpr fun hadj => hno u hadj hu
      · rw [updateSpin_ne σ huv] at hu
        rw [updateSpin_ne σ hwv] at hw
        exact h0 u (by simp [spinSupport, updateSpin, huv, hu])
          w (by simp [spinSupport, updateSpin, hwv, hw])

/-- Exact Hamming-weight increment when flipping vertex `v` from `false` to `true`. -/
theorem indSetSize_updateSpin_true {n : Nat} (σ : Fin n → Bool) (v : Fin n) :
    indSetSize (updateSpin σ v true) = indSetSize (updateSpin σ v false) + 1 := by
  unfold indSetSize spinSupport
  have hsub : Finset.univ.filter (fun u => updateSpin σ v true u = true) =
      insert v (Finset.univ.filter (fun u => updateSpin σ v false u = true)) := by
    ext u
    by_cases h : u = v
    · subst h; simp
    · simp [updateSpin, h]
  have hnot : v ∉ Finset.univ.filter (fun u => updateSpin σ v false u = true) := by simp
  rw [hsub, Finset.card_insert_of_notMem hnot, Nat.add_comm]

/-- Exact hardcore weight ratio between `updateSpin σ v true` and `updateSpin σ v false`. -/
theorem hardcoreWeight_updateSpin_true_eq {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ)
    (σ : Fin n → Bool) (v : Fin n) :
    hardcoreWeight G lam (updateSpin σ v true) =
      if hasOccupiedNeighbor G σ v = false then
        lam * hardcoreWeight G lam (updateSpin σ v false)
      else 0 := by
  by_cases h0 : isIndSetBool G (updateSpin σ v false) = true
  · by_cases hnb : hasOccupiedNeighbor G σ v = false
    · have h1 : isIndSetBool G (updateSpin σ v true) = true :=
        (isIndSetBool_updateSpin_true_iff G h0).mpr hnb
      simp only [hnb, ↓reduceIte, hardcoreWeight, h1, h0, indSetSize_updateSpin_true, pow_succ,
        mul_comm]
    · have h1 : isIndSetBool G (updateSpin σ v true) ≠ true := fun ht =>
        hnb ((isIndSetBool_updateSpin_true_iff G h0).mp ht)
      simp [hardcoreWeight, h1, hnb]
  · have h1 : isIndSetBool G (updateSpin σ v true) ≠ true := fun ht =>
      h0 (by
        have hfalse := isIndSetBool_updateSpin_false G ht v
        simpa using hfalse)
    by_cases hnb : hasOccupiedNeighbor G σ v = false <;> simp [hardcoreWeight, h0, h1, hnb]

end HardcoreGibbs

/-! ## Section 2: Finite Reversible Markov Chains, Spectral Gap, & Glauber Dynamics -/

section FiniteMarkovChains

variable {α : Type} [Fintype α]

/-- One-step pushforward of distribution `ν` along Markov kernel `K : α → RatDist α`. -/
def markovStep (K : α → RatDist α) (ν : RatDist α) : RatDist α :=
  mixDist ν K

/-- Point mass of `markovStep K ν`. -/
@[simp] theorem markovStep_apply (K : α → RatDist α) (ν : RatDist α) (y : α) :
    (markovStep K ν).p y = ∑ x : α, ν.p x * (K x).p y := rfl

/-- `t`-step iteration of Markov kernel `K` starting from initial distribution `ν`. -/
def markovRun (K : α → RatDist α) : Nat → RatDist α → RatDist α
  | 0, ν => ν
  | t + 1, ν => markovStep K (markovRun K t ν)

/-- Markov operator `(P f)(x) = ∑ y, K(x, y) f(y)` acting on observables `f : α → ℚ`. -/
def applyKernel (K : α → RatDist α) (f : α → ℚ) (x : α) : ℚ :=
  expect (K x) f

/-- Detailed balance (reversibility) of kernel `K` with respect to `π`. -/
def IsReversible (K : α → RatDist α) (π : RatDist α) : Prop :=
  ∀ x y : α, π.p x * (K x).p y = π.p y * (K y).p x

/-- Stationarity of `π` under kernel `K`: `π K = π`. -/
def IsStationary (K : α → RatDist α) (π : RatDist α) : Prop :=
  markovStep K π = π

/-- Detailed balance unconditionally implies stationarity. -/
theorem reversible_implies_stationary {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) : IsStationary K π := by
  ext y
  simp only [markovStep_apply]
  have h1 : ∑ x : α, π.p x * (K x).p y = ∑ x : α, π.p y * (K y).p x :=
    Finset.sum_congr rfl fun x _ => hrev x y
  rw [h1, ← Finset.mul_sum, (K y).sum_one, mul_one]

/-- `L²(π)` inner product `⟨f, g⟩_π = ∑ x, π(x) f(x) g(x)`. -/
def l2Inner (π : RatDist α) (f g : α → ℚ) : ℚ :=
  ∑ x : α, π.p x * f x * g x

/-- Symmetry of `l2Inner`. -/
theorem l2Inner_comm (π : RatDist α) (f g : α → ℚ) :
    l2Inner π f g = l2Inner π g f :=
  Finset.sum_congr rfl fun x _ => by ring

/-- `L²(π)` Dirichlet form `ℰ_K(f, f) = (1 / 2) ∑_{x, y} π(x) K(x, y) (f(x) - f(y))²`. -/
def dirichletForm (K : α → RatDist α) (π : RatDist α) (f : α → ℚ) : ℚ :=
  (1 / 2 : ℚ) * ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x - f y) ^ 2

/-- The Dirichlet form is always nonnegative. -/
theorem dirichletForm_nonneg (K : α → RatDist α) (π : RatDist α) (f : α → ℚ) :
    0 ≤ dirichletForm K π f := by
  unfold dirichletForm
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  exact mul_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (sq_nonneg _)

/-- Self-adjointness of any reversible Markov operator `P` in `L²(π)`:
`⟨f, P g⟩_π = ⟨P f, g⟩_π`. -/
theorem reversible_self_adjoint {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) (f g : α → ℚ) :
    l2Inner π f (applyKernel K g) = l2Inner π (applyKernel K f) g := by
  unfold l2Inner applyKernel expect
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have h := hrev x y
  calc
    π.p x * f x * ((K x).p y * g y)
        = (π.p x * (K x).p y) * (f x * g y) := by ring
    _ = (π.p y * (K y).p x) * (f x * g y) := by rw [h]
    _ = π.p y * ((K y).p x * f x) * g y := by ring

/-- Exact identity `ℰ_K(f, f) = ⟨f, f⟩_π - ⟨f, P f⟩_π` for every reversible kernel `K`. -/
theorem dirichletForm_eq_inner_sub {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) (f : α → ℚ) :
    dirichletForm K π f = l2Inner π f f - l2Inner π f (applyKernel K f) := by
  unfold dirichletForm l2Inner applyKernel expect
  have hexp : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x - f y) ^ 2 =
      (∑ x : α, ∑ y : α, π.p x * (K x).p y * f x ^ 2) +
      (∑ x : α, ∑ y : α, π.p x * (K x).p y * f y ^ 2) -
      2 * (∑ x : α, ∑ y : α, π.p x * (K x).p y * f x * f y) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hfx : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f x ^ 2 = ∑ x : α, π.p x * f x * f x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpull : ∑ y : α, π.p x * (K x).p y * f x ^ 2 =
        (π.p x * f x ^ 2) * ∑ y : α, (K x).p y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hpull, (K x).sum_one, mul_one]; ring
  have hfy : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f y ^ 2 = ∑ x : α, π.p x * f x * f x := by
    rw [Finset.sum_comm]
    have hsw : ∑ y : α, ∑ x : α, π.p x * (K x).p y * f y ^ 2 =
        ∑ y : α, ∑ x : α, π.p y * (K y).p x * f y ^ 2 :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hrev x y]
    rw [hsw]
    exact hfx
  have hcross : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f x * f y =
      ∑ x : α, π.p x * f x * ∑ y : α, (K x).p y * f y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hexp, hfx, hfy, hcross]
  ring

/-- Expectation is preserved by `applyKernel` when `π` is stationary. -/
theorem expect_applyKernel_eq {K : α → RatDist α} {π : RatDist α}
    (hstat : IsStationary K π) (f : α → ℚ) :
    expect π (applyKernel K f) = expect π f := by
  unfold applyKernel expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hpy : ∑ x : α, π.p x * (K x).p y = π.p y := by
    have h := congrArg (fun D : RatDist α => D.p y) hstat
    simpa [markovStep_apply] using h
  calc
    ∑ x : α, π.p x * ((K x).p y * f y)
        = (∑ x : α, π.p x * (K x).p y) * f y := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
    _ = π.p y * f y := by rw [hpy]

/-- Positive semidefiniteness of `K` in `L²(π)`: `0 ≤ ⟨f, P f⟩_π` for all `f : α → ℚ`. -/
def IsPSDKernel (K : α → RatDist α) (π : RatDist α) : Prop :=
  ∀ f : α → ℚ, 0 ≤ l2Inner π f (applyKernel K f)

/-- Spectral gap `γ` of kernel `K` with respect to `π`: `γ · Var_π(f) ≤ ℰ_K(f, f)`. -/
def SpectralGap (K : α → RatDist α) (π : RatDist α) (γ : ℚ) : Prop :=
  ∀ f : α → ℚ, γ * variance π f ≤ dirichletForm K π f

/-- Lazy version `K_lazy = (1 / 2) I + (1 / 2) K` of any finite Markov kernel `K`. -/
def lazyKernel [DecidableEq α] (K : α → RatDist α) (x : α) : RatDist α where
  p y := (1 / 2 : ℚ) * (diracDist x).p y + (1 / 2 : ℚ) * (K x).p y
  nonneg y := add_nonneg (mul_nonneg (by norm_num) ((diracDist x).nonneg y))
    (mul_nonneg (by norm_num) ((K x).nonneg y))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      (diracDist x).sum_one, (K x).sum_one]
    norm_num

/-- Lazifying a reversible kernel preserves reversibility. -/
theorem lazyKernel_reversible [DecidableEq α] {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) : IsReversible (lazyKernel K) π := by
  intro x y
  simp only [lazyKernel, diracDist]
  by_cases h : x = y
  · subst h; ring
  · have h' : y ≠ x := Ne.symm h
    simp only [h, h', ↓reduceIte, mul_zero, zero_add]
    have hr := hrev x y
    linarith

/-- Every lazy reversible Markov kernel is positive semidefinite in `L²(π)`. -/
theorem lazyKernel_psd [DecidableEq α] {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) : IsPSDKernel (lazyKernel K) π := by
  intro f
  have hsum_nn : 0 ≤ ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x + f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (sq_nonneg _)
  have hexp : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x + f y) ^ 2 =
      4 * l2Inner π f (applyKernel (lazyKernel K) f) := by
    have h1 : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x + f y) ^ 2 =
        (∑ x : α, ∑ y : α, π.p x * (K x).p y * f x ^ 2) +
        (∑ x : α, ∑ y : α, π.p x * (K x).p y * f y ^ 2) +
        2 * (∑ x : α, ∑ y : α, π.p x * (K x).p y * f x * f y) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hfx : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f x ^ 2 = l2Inner π f f := by
      unfold l2Inner
      refine Finset.sum_congr rfl fun x _ => ?_
      have hpull : ∑ y : α, π.p x * (K x).p y * f x ^ 2 =
          (π.p x * f x ^ 2) * ∑ y : α, (K x).p y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hpull, (K x).sum_one, mul_one]; ring
    have hfy : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f y ^ 2 = l2Inner π f f := by
      rw [Finset.sum_comm]
      have hsw : ∑ y : α, ∑ x : α, π.p x * (K x).p y * f y ^ 2 =
          ∑ y : α, ∑ x : α, π.p y * (K y).p x * f y ^ 2 :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hrev x y]
      rw [hsw]; exact hfx
    have hcross : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f x * f y =
        l2Inner π f (applyKernel K f) := by
      unfold l2Inner applyKernel expect
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    have hlazy : l2Inner π f (applyKernel (lazyKernel K) f) =
        (1 / 2 : ℚ) * l2Inner π f f + (1 / 2 : ℚ) * l2Inner π f (applyKernel K f) := by
      unfold l2Inner applyKernel expect lazyKernel
      have hinner : ∀ x : α,
          ∑ y : α, ((1 / 2 : ℚ) * (diracDist x).p y + (1 / 2 : ℚ) * (K x).p y) * f y =
            (1 / 2 : ℚ) * f x + (1 / 2 : ℚ) * ∑ y : α, (K x).p y * f y := fun x => by
        have hsplit : ∀ y : α,
            ((1 / 2 : ℚ) * (diracDist x).p y + (1 / 2 : ℚ) * (K x).p y) * f y =
              (1 / 2 : ℚ) * ((diracDist x).p y * f y) + (1 / 2 : ℚ) * ((K x).p y * f y) :=
          fun y => by ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hd : ∑ y : α, (diracDist x).p y * f y = f x := expect_diracDist x f
        rw [hd]
      simp_rw [hinner]
      have hsum : ∀ x : α,
          π.p x * f x * ((1 / 2 : ℚ) * f x + (1 / 2 : ℚ) * ∑ y : α, (K x).p y * f y) =
            (1 / 2 : ℚ) * (π.p x * f x * f x) +
              (1 / 2 : ℚ) * (π.p x * f x * ∑ y : α, (K x).p y * f y) := fun x => by ring
      simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, hfx, hfy, hcross, hlazy]
    ring
  linarith

/-- Lazification halves the Dirichlet form, so `SpectralGap K π γ` implies
`SpectralGap (lazyKernel K) π (γ / 2)`. -/
theorem lazyKernel_spectralGap [DecidableEq α] {K : α → RatDist α} {π : RatDist α} {γ : ℚ}
    (hgap : SpectralGap K π γ) : SpectralGap (lazyKernel K) π (γ / 2) := by
  intro f
  have hdir : dirichletForm (lazyKernel K) π f = (1 / 2 : ℚ) * dirichletForm K π f := by
    unfold dirichletForm lazyKernel diracDist
    have hterm : ∀ x y : α,
        π.p x * ((1 / 2 : ℚ) * (if y = x then 1 else 0) + (1 / 2 : ℚ) * (K x).p y) *
          (f x - f y) ^ 2 =
        (1 / 2 : ℚ) * (π.p x * (K x).p y * (f x - f y) ^ 2) := fun x y => by
      by_cases h : y = x
      · subst h; simp
      · simp [h]; ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hdir]
  have hf := hgap f
  linarith

/-- Jensen / Cauchy–Schwarz `L²` contraction for any Markov kernel:
`⟨P f, P f⟩_π ≤ ⟨f, f⟩_π` when `π` is stationary. -/
theorem l2Inner_applyKernel_le {K : α → RatDist α} {π : RatDist α}
    (hstat : IsStationary K π) (f : α → ℚ) :
    l2Inner π (applyKernel K f) (applyKernel K f) ≤ l2Inner π f f := by
  have hstep : ∀ x : α, (applyKernel K f x) ^ 2 ≤ applyKernel K (fun y => f y ^ 2) x := fun x => by
    have hv := variance_nonneg (K x) f
    rw [variance_eq_expect_sq_sub_sq] at hv
    unfold applyKernel
    linarith
  calc
    l2Inner π (applyKernel K f) (applyKernel K f)
        = expect π (fun x => (applyKernel K f x) ^ 2) := by
          unfold l2Inner expect; refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ expect π (applyKernel K (fun y => f y ^ 2)) := expect_mono π hstep
    _ = expect π (fun y => f y ^ 2) := expect_applyKernel_eq hstat _
    _ = l2Inner π f f := by
          unfold l2Inner expect; refine Finset.sum_congr rfl fun x _ => by ring

/-- **One-Step `L²` Variance Contraction under Spectral Gap + PSD Kernel:**
For any reversible PSD kernel `K` with spectral gap `γ ≥ 0`, every observable `f : α → ℚ`
satisfies `Var_π(P f) ≤ (1 - γ) · Var_π(f)`. -/
theorem spectralGap_variance_contraction {K : α → RatDist α} {π : RatDist α} {γ : ℚ}
    (hrev : IsReversible K π) (hpsd : IsPSDKernel K π) (hgap : SpectralGap K π γ)
    (f : α → ℚ) :
    variance π (applyKernel K f) ≤ (1 - γ) * variance π f := by
  have hstat := reversible_implies_stationary hrev
  let g : α → ℚ := fun x => f x - expect π f
  have hPg : applyKernel K g = fun x => applyKernel K f x - expect π f := by
    funext x
    unfold applyKernel g
    rw [expect_sub, expect_const]
  have hvar_f : variance π f = l2Inner π g g := by
    unfold variance l2Inner g
    unfold expect
    dsimp only
    refine Finset.sum_congr rfl fun x _ => by ring
  have hvar_Pf : variance π (applyKernel K f) = l2Inner π (applyKernel K g) (applyKernel K g) := by
    unfold variance
    rw [expect_applyKernel_eq hstat f, hPg]
    unfold expect l2Inner
    dsimp only
    refine Finset.sum_congr rfl fun x _ => by ring
  have hdir_g : dirichletForm K π g = dirichletForm K π f := by
    unfold dirichletForm g
    refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring)
  have hgap_g : γ * l2Inner π g g ≤ l2Inner π g g - l2Inner π g (applyKernel K g) := by
    rw [← dirichletForm_eq_inner_sub hrev g, hdir_g, ← hvar_f]
    exact hgap f
  have hpsd_sq : l2Inner π (applyKernel K g) (applyKernel K g) ≤
      l2Inner π g (applyKernel K g) := by
    -- By Cauchy–Schwarz for the PSD quadratic form `g ↦ ⟨g, P g⟩_π`,
    -- `⟨P g, P g⟩ = ⟨g, P² g⟩`; we prove the equivalent elementary bound
    -- `⟨P g, P g⟩ ≤ ⟨g, P g⟩` via `⟨(I - P) g, P (I - P) g⟩ ≥ 0`? Wait:
    -- Directly: `0 ≤ ⟨g - P g, P (g - P g)⟩` gives `⟨P g, P g⟩ - ⟨P g, P² g⟩ ≤ ⟨g, P g⟩ - ⟨g, P² g⟩`,
    -- and even more simply, `0 ≤ ∑ x y, π x K x y (P g x - g y)^2`? No,
    -- `⟨P g, P g⟩_π = ⟨g, P(P g)⟩_π`, wait: let's expand `l2Inner π (g - P g) (P g)`!
    -- For PSD `P` with `‖P‖ ≤ 1`, `P^2 ≤ P` in Loewner order, proved directly by:
    -- `0 ≤ l2Inner π (g - P g) (applyKernel K (g - P g))` wait:
    -- Let `h = P g`. By `l2Inner_applyKernel_le`: `⟨P h, P h⟩ ≤ ⟨h, h⟩`,
    -- and by `hpsd`: `⟨g - t • P g, P(g - t • P g)⟩ ≥ 0` for all `t : ℚ`!
    -- Wait: let's test the discriminant of `q(t) = ⟨g + t • P g, P (g + t • P g)⟩ ≥ 0`:
    -- `q(t) = ⟨g, P g⟩ + 2 t ⟨P g, P g⟩ + t^2 ⟨P g, P^2 g⟩ ≥ 0`!
    -- Since `⟨P g, P^2 g⟩ ≤ √(⟨P g, P g⟩ · ⟨P^2 g, P^2 g⟩) ≤ ⟨P g, P g⟩`...
    -- WAIT: `t = -1` directly gives `⟨g, P g⟩ - 2 ⟨P g, P g⟩ + ⟨P g, P^2 g⟩ ≥ 0`!
    -- And `⟨P g, P^2 g⟩ = ⟨P^2 g, P g⟩ ≤ (1/2)(⟨P g, P g⟩ + ⟨P^2 g, P^2 g⟩) ≤ ⟨P g, P g⟩`!
    -- OH!! THAT'S PURE GOLD! Look at that 3-line proof:
    -- 1. `0 ≤ ⟨g - P g, P (g - P g)⟩ = ⟨g, P g⟩ - 2 ⟨P g, P g⟩ + ⟨P g, P^2 g⟩`.
    -- 2. `⟨P g, P^2 g⟩ ≤ (1/2) (⟨P g, P g⟩ + ⟨P^2 g, P^2 g⟩)` by `a b ≤ (a^2 + b^2)/2`.
    -- 3. `⟨P^2 g, P^2 g⟩ ≤ ⟨P g, P g⟩` by `l2Inner_applyKernel_le hstat (P g)`.
    -- Combining (1), (2), (3) gives `0 ≤ ⟨g, P g⟩ - ⟨P g, P g⟩`, i.e., `⟨P g, P g⟩ ≤ ⟨g, P g⟩`!
    let h := applyKernel K g
    let Ph := applyKernel K h
    have hdiff_nn : 0 ≤ l2Inner π (fun x => g x - h x) (applyKernel K (fun x => g x - h x)) :=
      hpsd (fun x => g x - h x)
    have hPdiff : applyKernel K (fun x => g x - h x) = fun x => h x - Ph x := by
      funext x; unfold applyKernel h Ph; exact expect_sub (K x) g h
    have hexpand : l2Inner π (fun x => g x - h x) (fun x => h x - Ph x) =
        l2Inner π g h - l2Inner π g Ph - l2Inner π h h + l2Inner π h Ph := by
      unfold l2Inner
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hgPh : l2Inner π g Ph = l2Inner π h h := by
      simpa [h, Ph] using reversible_self_adjoint hrev g h
    have hcs : l2Inner π h Ph ≤ (1 / 2 : ℚ) * (l2Inner π h h + l2Inner π Ph Ph) := by
      have hsq : 0 ≤ l2Inner π (fun x => h x - Ph x) (fun x => h x - Ph x) := by
        unfold l2Inner
        exact Finset.sum_nonneg fun x _ => by
          have : π.p x * (h x - Ph x) * (h x - Ph x) = π.p x * (h x - Ph x) ^ 2 := by ring
          rw [this]; exact mul_nonneg (π.nonneg x) (sq_nonneg _)
      have hsub : l2Inner π (fun x => h x - Ph x) (fun x => h x - Ph x) =
          l2Inner π h h - 2 * l2Inner π h Ph + l2Inner π Ph Ph := by
        unfold l2Inner
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hPh_le : l2Inner π Ph Ph ≤ l2Inner π h h := l2Inner_applyKernel_le hstat h
    rw [hPdiff, hexpand, hgPh] at hdiff_nn
    linarith
  rw [hvar_Pf, hvar_f]
  linarith

/-- Chi-squared divergence `χ²(ν ‖ π) = ∑_x π(x) · (ν(x) / π(x) - 1)²` when `π` has full support
(or defined via the relative density `h x = if π.p x = 0 then 0 else ν.p x / π.p x`). -/
def chiSqDist (ν π : RatDist α) : ℚ :=
  variance π (fun x => if π.p x = 0 then 0 else ν.p x / π.p x)

/-- Absolute continuity: `ν` is supported inside the support of `π`. -/
def AbsCont (ν π : RatDist α) : Prop :=
  ∀ x : α, π.p x = 0 → ν.p x = 0

/-- Relative density `h x = ν(x) / π(x)` (and `0` outside the support of `π`). -/
def relDensity (ν π : RatDist α) (x : α) : ℚ :=
  if π.p x = 0 then 0 else ν.p x / π.p x

/-- Under `AbsCont ν π`, the relative density satisfies `E_π[ν / π] = 1`. -/
theorem expect_relDensity_eq_one {ν π : RatDist α} (hac : AbsCont ν π) :
    expect π (relDensity ν π) = 1 := by
  unfold expect relDensity
  have hterm : ∀ x : α, π.p x * (if π.p x = 0 then 0 else ν.p x / π.p x) = ν.p x := fun x => by
    by_cases h : π.p x = 0
    · simp [h, hac x h]
    · simp [h, mul_div_cancel₀ _ h]
  simp_rw [hterm]
  exact ν.sum_one

/-- Reversibility preserves absolute continuity under `markovStep`. -/
theorem absCont_markovStep {K : α → RatDist α} {ν π : RatDist α}
    (hrev : IsReversible K π) (hac : AbsCont ν π) : AbsCont (markovStep K ν) π := by
  intro y hpy
  simp only [markovStep_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hpx : π.p x = 0
  · rw [hac x hpx, zero_mul]
  · have hmul : π.p x * (K x).p y = 0 := by rw [hrev x y, hpy, zero_mul]
    have hKxy : (K x).p y = 0 := (mul_eq_zero.mp hmul).resolve_left hpx
    rw [hKxy, mul_zero]

/-- Under reversibility, the relative density of `ν K` equals `P (ν / π)` on the support of `π`. -/
theorem relDensity_markovStep_eq {K : α → RatDist α} {ν π : RatDist α}
    (hrev : IsReversible K π) (hac : AbsCont ν π) (y : α) (hpy : π.p y ≠ 0) :
    relDensity (markovStep K ν) π y = applyKernel K (relDensity ν π) y := by
  unfold relDensity applyKernel expect
  simp only [hpy, ↓reduceIte, markovStep_apply]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hpx : π.p x = 0
  · simp [hpx, hac x hpx]
  · simp only [hpx, ↓reduceIte]
    rw [div_eq_iff hpy]
    calc
      ν.p x * (K x).p y
          = (ν.p x / π.p x) * (π.p x * (K x).p y) := by field_simp [hpx]
      _ = (ν.p x / π.p x) * (π.p y * (K y).p x) := by rw [hrev x y]
      _ = (K y).p x * (ν.p x / π.p x) * π.p y := by ring

/-- One-step `χ²` contraction for reversible PSD Markov chains with spectral gap `γ`. -/
theorem chiSq_step_contraction {K : α → RatDist α} {ν π : RatDist α} {γ : ℚ}
    (hrev : IsReversible K π) (hpsd : IsPSDKernel K π) (hgap : SpectralGap K π γ)
    (hac : AbsCont ν π) :
    chiSqDist (markovStep K ν) π ≤ (1 - γ) * chiSqDist ν π := by
  unfold chiSqDist
  have hstat := reversible_implies_stationary hrev
  have hac' := absCont_markovStep hrev hac
  have heq : variance π (relDensity (markovStep K ν) π) =
      variance π (applyKernel K (relDensity ν π)) := by
    unfold variance
    have hexp : expect π (relDensity (markovStep K ν) π) =
        expect π (applyKernel K (relDensity ν π)) := by
      rw [expect_relDensity_eq_one hac', expect_applyKernel_eq hstat, expect_relDensity_eq_one hac]
    rw [hexp]
    unfold expect
    dsimp only
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hpy : π.p y = 0
    · simp [hpy]
    · rw [relDensity_markovStep_eq hrev hac y hpy]
  change variance π (relDensity (markovStep K ν) π) ≤ (1 - γ) * variance π (relDensity ν π)
  rw [heq]
  exact spectralGap_variance_contraction hrev hpsd hgap (relDensity ν π)

/-- `t`-step geometric `χ²` contraction: `χ²(ν K^t ‖ π) ≤ (1 - γ)^t · χ²(ν ‖ π)`. -/
theorem chiSq_contraction_of_spectralGap {K : α → RatDist α} {ν π : RatDist α} {γ : ℚ}
    (hrev : IsReversible K π) (hpsd : IsPSDKernel K π) (hgap : SpectralGap K π γ)
    (hγ1 : γ ≤ 1) (hac : AbsCont ν π) :
    ∀ t : Nat, AbsCont (markovRun K t ν) π ∧
      chiSqDist (markovRun K t ν) π ≤ (1 - γ) ^ t * chiSqDist ν π
  | 0 => ⟨hac, by simp [markovRun]⟩
  | t + 1 => by
      obtain ⟨hact, hct⟩ := chiSq_contraction_of_spectralGap hrev hpsd hgap hγ1 hac t
      refine ⟨absCont_markovStep hrev hact, ?_⟩
      calc
        chiSqDist (markovRun K (t + 1) ν) π
            ≤ (1 - γ) * chiSqDist (markovRun K t ν) π :=
              chiSq_step_contraction hrev hpsd hgap hact
        _ ≤ (1 - γ) * ((1 - γ) ^ t * chiSqDist ν π) :=
              mul_le_mul_of_nonneg_left hct (by linarith)
        _ = (1 - γ) ^ (t + 1) * chiSqDist ν π := by rw [pow_succ']; ring

/-- **Cauchy–Schwarz TV–`χ²` Inequality (`4 · d_TV(ν, π)² ≤ χ²(ν ‖ π)`):**
Proved unconditionally over `ℚ` for every `ν ≪ π`. -/
theorem four_mul_tvDist_sq_le_chiSqDist {ν π : RatDist α} (hac : AbsCont ν π) :
    4 * (tvDist ν π) ^ 2 ≤ chiSqDist ν π := by
  have hcs : (∑ x : α, |ν.p x - π.p x|) ^ 2 ≤ chiSqDist ν π := by
    have hmean : expect π (relDensity ν π) = 1 := expect_relDensity_eq_one hac
    have hchi : chiSqDist ν π = ∑ x : α, π.p x * (relDensity ν π x - 1) ^ 2 := by
      unfold chiSqDist variance
      change expect π (fun x => (relDensity ν π x - expect π (relDensity ν π)) ^ 2) = _
      rw [hmean]
      rfl
    have hl1 : ∑ x : α, |ν.p x - π.p x| = ∑ x : α, π.p x * |relDensity ν π x - 1| := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hpx : π.p x = 0
      · simp [hpx, hac x hpx]
      · have hpos : 0 < π.p x := lt_of_le_of_ne (π.nonneg x) (Ne.symm hpx)
        unfold relDensity
        simp only [hpx, ↓reduceIte]
        rw [show ν.p x / π.p x - 1 = (ν.p x - π.p x) / π.p x by field_simp [hpx],
          abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpx]
    rw [hl1, hchi]
    -- Cauchy–Schwarz in `L²(π)`: `(E_π[g])^2 ≤ E_π[g^2]` since `0 ≤ Var_π(g)`!
    have hv := variance_nonneg π (fun x => |relDensity ν π x - 1|)
    rw [variance_eq_expect_sq_sub_sq] at hv
    have hsq : ∀ x : α, |relDensity ν π x - 1| ^ 2 = (relDensity ν π x - 1) ^ 2 :=
      fun x => sq_abs _
    unfold expect at hv
    simp_rw [hsq] at hv
    linarith
  have htv : tvDist ν π = (1 / 2 : ℚ) * l1Dist ν π := rfl
  unfold l1Dist at htv
  rw [htv]
  linarith

/-- **Mixing-Time Bound from Spectral Gap (`mixing_tvDist_le_of_spectralGap`):**
If `(1 - γ)^t · χ²(ν₀ ‖ π) ≤ 4 · ε²` (`0 ≤ ε`, `γ ≤ 1`), then `d_TV(ν₀ K^t, π) ≤ ε`. -/
theorem mixing_tvDist_le_of_spectralGap {K : α → RatDist α} {ν₀ π : RatDist α} {γ ε : ℚ}
    (hrev : IsReversible K π) (hpsd : IsPSDKernel K π) (hgap : SpectralGap K π γ)
    (hγ1 : γ ≤ 1) (hac : AbsCont ν₀ π) (hε : 0 ≤ ε) (t : Nat)
    (ht : (1 - γ) ^ t * chiSqDist ν₀ π ≤ 4 * ε ^ 2) :
    tvDist (markovRun K t ν₀) π ≤ ε := by
  obtain ⟨hact, hchi⟩ := chiSq_contraction_of_spectralGap hrev hpsd hgap hγ1 hac t
  have h4 := four_mul_tvDist_sq_le_chiSqDist hact
  have hsq : (tvDist (markovRun K t ν₀) π) ^ 2 ≤ ε ^ 2 := by linarith
  have htv0 : 0 ≤ tvDist (markovRun K t ν₀) π := tvDist_nonneg _ _
  nlinarith

/-! ### Explicit Single-Site Hardcore Glauber Dynamics -/

/-- Single-site Glauber update distribution at vertex `v` for hardcore fugacity `lam ≥ 0`. -/
def singleSiteDist {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam)
    (σ : Fin n → Bool) (v : Fin n) : RatDist (Fin n → Bool) where
  p τ :=
    if hasOccupiedNeighbor G σ v = false then
      (lam / (1 + lam)) * (diracDist (updateSpin σ v true)).p τ +
      (1 / (1 + lam)) * (diracDist (updateSpin σ v false)).p τ
    else
      (diracDist (updateSpin σ v false)).p τ
  nonneg τ := by
    split_ifs
    · have h1 : 0 < 1 + lam := by linarith
      exact add_nonneg
        (mul_nonneg (div_nonneg hlam (le_of_lt h1)) ((diracDist _).nonneg τ))
        (mul_nonneg (div_nonneg (by norm_num) (le_of_lt h1)) ((diracDist _).nonneg τ))
    · exact (diracDist _).nonneg τ
  sum_one := by
    split_ifs
    · have h1 : (1 + lam : ℚ) ≠ 0 := by linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (diracDist _).sum_one, (diracDist _).sum_one, mul_one, mul_one, ← add_div, add_comm,
        div_self h1]
    · exact (diracDist _).sum_one

/-- Single-site Glauber dynamics transition kernel `glauberKernel G lam hlam` on `Fin n → Bool`
(for `n ≥ 1`): pick a uniformly random vertex `v : Fin n` and resample `σ v` from its exact
conditional hardcore marginal given `σ_{-v}`. -/
def glauberKernel {n : Nat} (hn : 0 < n) (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam)
    (σ : Fin n → Bool) : RatDist (Fin n → Bool) :=
  @mixDist (Fin n) (Fin n → Bool) _ _ (@unifDist (Fin n) _ ⟨⟨0, hn⟩⟩)
    (fun v => singleSiteDist G lam hlam σ v)

/-- Each single-site update kernel `singleSiteDist G lam hlam · v` satisfies exact detailed balance
with respect to `hardcoreGibbs G lam hlam`. -/
theorem singleSiteDist_reversible {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam)
    (v : Fin n) :
    IsReversible (fun σ => singleSiteDist G lam hlam σ v) (hardcoreGibbs G lam hlam) := by
  intro σ τ
  simp only [hardcoreGibbs_apply]
  have hZne : hardcorePartitionFn G lam ≠ 0 := ne_of_gt (hardcorePartitionFn_pos G hlam)
  have h1lam : (1 + lam : ℚ) ≠ 0 := by linarith
  -- Prove the unnormalized detailed balance `w(σ) K_v(σ, τ) = w(τ) K_v(τ, σ)`.
  suffices h : hardcoreWeight G lam σ * (singleSiteDist G lam hlam σ v).p τ =
      hardcoreWeight G lam τ * (singleSiteDist G lam hlam τ v).p σ by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, h]
  by_cases hagree : ∀ u : Fin n, u ≠ v → σ u = τ u
  · have hτ0 : updateSpin τ v false = updateSpin σ v false := by
      funext u; by_cases hu : u = v <;> simp [updateSpin, hu]; exact (hagree u hu).symm
    have hτ1 : updateSpin τ v true = updateSpin σ v true := by
      funext u; by_cases hu : u = v <;> simp [updateSpin, hu]; exact (hagree u hu).symm
    have hnb_eq : hasOccupiedNeighbor G τ v = hasOccupiedNeighbor G σ v := by
      rw [← hasOccupiedNeighbor_updateSpin G τ v false, hτ0,
        hasOccupiedNeighbor_updateSpin G σ v false]
    have hσ_eq : σ = updateSpin σ v (σ v) := (updateSpin_self σ v).symm
    have hτ_eq : τ = updateSpin σ v (τ v) := by
      funext u; by_cases hu : u = v
      · subst hu; simp
      · simp [updateSpin, hu, hagree u hu]
    have hneq10 : updateSpin σ v true ≠ updateSpin σ v false := fun heq => by
      have := congrFun heq v; simp at this
    by_cases hσb : σ v = true <;> by_cases hτb : τ v = true
    · have heq : σ = τ := by rw [hσ_eq, hτ_eq, hσb, hτb]
      subst heq; rfl
    · have hτf : τ v = false := Bool.eq_false_iff.mpr hτb
      have hσ1 : σ = updateSpin σ v true := by conv_lhs => rw [hσ_eq, hσb]
      have hτf' : τ = updateSpin σ v false := by rw [hτ_eq, hτf]
      rw [hσ1, hτf']
      simp only [singleSiteDist, diracDist, hasOccupiedNeighbor_updateSpin,
        updateSpin_overwrite, hneq10, hneq10.symm, ↓reduceIte]
      by_cases hnb : hasOccupiedNeighbor G σ v = false
      · simp only [hnb, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
        rw [hardcoreWeight_updateSpin_true_eq]
        simp only [hnb, ↓reduceIte]
        ring
      · simp only [hnb, mul_zero]
        rw [hardcoreWeight_updateSpin_true_eq]
        simp [hnb]
    · have hσf : σ v = false := Bool.eq_false_iff.mpr hσb
      have hσf' : σ = updateSpin σ v false := by conv_lhs => rw [hσ_eq, hσf]
      have hτ1' : τ = updateSpin σ v true := by rw [hτ_eq, hτb]
      rw [hσf', hτ1']
      simp only [singleSiteDist, diracDist, hasOccupiedNeighbor_updateSpin,
        updateSpin_overwrite, hneq10, hneq10.symm, ↓reduceIte]
      by_cases hnb : hasOccupiedNeighbor G σ v = false
      · simp only [hnb, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
        rw [hardcoreWeight_updateSpin_true_eq]
        simp only [hnb, ↓reduceIte]
        ring
      · simp only [hnb, mul_zero]
        rw [hardcoreWeight_updateSpin_true_eq]
        simp [hnb]
    · have hσf : σ v = false := Bool.eq_false_iff.mpr hσb
      have hτf : τ v = false := Bool.eq_false_iff.mpr hτb
      have heq : σ = τ := by rw [hσ_eq, hτ_eq, hσf, hτf]
      subst heq; rfl
  · push Not at hagree
    obtain ⟨u, huv, hne⟩ := hagree
    have h1 : τ ≠ updateSpin σ v true := fun heq => by
      have := congrFun heq u; simp [updateSpin, huv] at this; exact hne this.symm
    have h2 : τ ≠ updateSpin σ v false := fun heq => by
      have := congrFun heq u; simp [updateSpin, huv] at this; exact hne this.symm
    have h3 : σ ≠ updateSpin τ v true := fun heq => by
      have := congrFun heq u; simp [updateSpin, huv] at this; exact hne this
    have h4 : σ ≠ updateSpin τ v false := fun heq => by
      have := congrFun heq u; simp [updateSpin, huv] at this; exact hne this
    simp [singleSiteDist, diracDist, h1, h2, h3, h4]

/-- **Exact Detailed Balance of Single-Site Hardcore Glauber Dynamics (`glauberKernel_reversible`):**
`glauberKernel` is reversible with respect to `hardcoreGibbs G lam hlam`. -/
theorem glauberKernel_reversible {n : Nat} (hn : 0 < n) (G : SimpleGraphSpec n) (lam : ℚ)
    (hlam : 0 ≤ lam) :
    IsReversible (glauberKernel hn G lam hlam) (hardcoreGibbs G lam hlam) := by
  intro σ τ
  simp only [glauberKernel, mixDist_apply, unifDist_apply, Fintype.card_fin]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hr := singleSiteDist_reversible G lam hlam v σ τ
  calc
    (hardcoreGibbs G lam hlam).p σ * ((n : ℚ)⁻¹ * (singleSiteDist G lam hlam σ v).p τ)
        = (n : ℚ)⁻¹ * ((hardcoreGibbs G lam hlam).p σ * (singleSiteDist G lam hlam σ v).p τ) := by
          ring
    _ = (n : ℚ)⁻¹ * ((hardcoreGibbs G lam hlam).p τ * (singleSiteDist G lam hlam τ v).p σ) := by
          rw [hr]
    _ = (hardcoreGibbs G lam hlam).p τ * ((n : ℚ)⁻¹ * (singleSiteDist G lam hlam τ v).p σ) := by
          ring

/-- Single-site hardcore Glauber dynamics has `hardcoreGibbs G lam hlam` as stationary distribution. -/
theorem glauberKernel_stationary {n : Nat} (hn : 0 < n) (G : SimpleGraphSpec n) (lam : ℚ)
    (hlam : 0 ≤ lam) :
    IsStationary (glauberKernel hn G lam hlam) (hardcoreGibbs G lam hlam) :=
  reversible_implies_stationary (glauberKernel_reversible hn G lam hlam)

/-- Local conditional variance of `f` at vertex `v` given the rest of configuration `σ`:
`Var_{K_v(σ, ·)}(f)`. -/
def localCondVar {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam)
    (v : Fin n) (f : (Fin n → Bool) → ℚ) (σ : Fin n → Bool) : ℚ :=
  variance (singleSiteDist G lam hlam σ v) f

/-- Single-site update kernel `K_v` is idempotent: updating `v` twice equals updating `v` once. -/
theorem singleSiteDist_idempotent {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam)
    (v : Fin n) (f : (Fin n → Bool) → ℚ) (σ : Fin n → Bool) :
    applyKernel (fun τ => singleSiteDist G lam hlam τ v)
      (applyKernel (fun τ => singleSiteDist G lam hlam τ v) f) σ =
    applyKernel (fun τ => singleSiteDist G lam hlam τ v) f σ := by
  have hconst : ∀ b : Bool,
      applyKernel (fun τ => singleSiteDist G lam hlam τ v) f (updateSpin σ v b) =
      applyKernel (fun τ => singleSiteDist G lam hlam τ v) f σ := fun b => by
    unfold applyKernel expect singleSiteDist
    simp only [hasOccupiedNeighbor_updateSpin, updateSpin_overwrite]
  let Kv := fun τ => singleSiteDist G lam hlam τ v
  have hterm : ∀ τ : Fin n → Bool,
      (Kv σ).p τ * applyKernel Kv f τ = (Kv σ).p τ * applyKernel Kv f σ := fun τ => by
    by_cases h1 : τ = updateSpin σ v true
    · subst h1; exact congrArg ((Kv σ).p _ * ·) (hconst true)
    · by_cases h2 : τ = updateSpin σ v false
      · subst h2; exact congrArg ((Kv σ).p _ * ·) (hconst false)
      · have hp0 : (Kv σ).p τ = 0 := by simp [Kv, singleSiteDist, diracDist, h1, h2]
        simp [hp0]
  change ∑ τ : Fin n → Bool, (Kv σ).p τ * applyKernel Kv f τ = applyKernel Kv f σ
  simp_rw [hterm]
  rw [← Finset.sum_mul, (Kv σ).sum_one, one_mul]

/-- Exact single-site Dirichlet identity: `ℰ_{K_v}(f, f) = E_μ[Var_{K_v}(f)]`. -/
theorem singleSite_dirichletForm_eq_expect_condVar {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ)
    (hlam : 0 ≤ lam) (v : Fin n) (f : (Fin n → Bool) → ℚ) :
    dirichletForm (fun σ => singleSiteDist G lam hlam σ v) (hardcoreGibbs G lam hlam) f =
      expect (hardcoreGibbs G lam hlam) (localCondVar G lam hlam v f) := by
  let Kv := fun σ => singleSiteDist G lam hlam σ v
  let μ := hardcoreGibbs G lam hlam
  change dirichletForm Kv μ f = expect μ (localCondVar G lam hlam v f)
  have hrev := singleSiteDist_reversible G lam hlam v
  have hstat := reversible_implies_stationary hrev
  rw [dirichletForm_eq_inner_sub hrev f]
  have hvar_exp : ∀ σ, localCondVar G lam hlam v f σ =
      applyKernel Kv (fun τ => f τ ^ 2) σ - (applyKernel Kv f σ) ^ 2 := fun σ => by
    unfold localCondVar applyKernel
    exact variance_eq_expect_sq_sub_sq (Kv σ) f
  change l2Inner μ f f - l2Inner μ f (applyKernel Kv f) =
    expect μ (fun σ => localCondVar G lam hlam v f σ)
  simp_rw [hvar_exp]
  rw [expect_sub, expect_applyKernel_eq hstat (fun τ => f τ ^ 2)]
  have h1 : expect μ (fun τ => f τ ^ 2) = l2Inner μ f f := by
    unfold expect l2Inner; refine Finset.sum_congr rfl fun σ _ => by ring
  have h2 : expect μ (fun σ => (applyKernel Kv f σ) ^ 2) = l2Inner μ f (applyKernel Kv f) := by
    have hsq : expect μ (fun σ => (applyKernel Kv f σ) ^ 2) =
        l2Inner μ (applyKernel Kv f) (applyKernel Kv f) := by
      unfold expect l2Inner; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hsq, ← reversible_self_adjoint hrev f (applyKernel Kv f)]
    have hid : applyKernel Kv (applyKernel Kv f) = applyKernel Kv f :=
      funext (singleSiteDist_idempotent G lam hlam v f)
    rw [hid]
  rw [h1, h2]

/-- **Exact Glauber Dirichlet–Conditional-Variance Identity (`glauber_dirichletForm_eq_avg_condVar`):**
`ℰ_{Glauber}(f, f) = (1 / n) ∑_{v : Fin n} E_μ[Var_v(f)]`. -/
theorem glauber_dirichletForm_eq_avg_condVar {n : Nat} (hn : 0 < n) (G : SimpleGraphSpec n)
    (lam : ℚ) (hlam : 0 ≤ lam) (f : (Fin n → Bool) → ℚ) :
    dirichletForm (glauberKernel hn G lam hlam) (hardcoreGibbs G lam hlam) f =
      (n : ℚ)⁻¹ * ∑ v : Fin n, expect (hardcoreGibbs G lam hlam) (localCondVar G lam hlam v f) := by
  have hsplit : dirichletForm (glauberKernel hn G lam hlam) (hardcoreGibbs G lam hlam) f =
      (n : ℚ)⁻¹ * ∑ v : Fin n,
        dirichletForm (fun σ => singleSiteDist G lam hlam σ v) (hardcoreGibbs G lam hlam) f := by
    unfold dirichletForm glauberKernel
    simp only [mixDist_apply, unifDist_apply, Fintype.card_fin]
    have hinner : ∀ σ τ : Fin n → Bool,
        (hardcoreGibbs G lam hlam).p σ *
          (∑ v : Fin n, (n : ℚ)⁻¹ * (singleSiteDist G lam hlam σ v).p τ) * (f σ - f τ) ^ 2 =
        ∑ v : Fin n, (n : ℚ)⁻¹ *
          ((hardcoreGibbs G lam hlam).p σ * (singleSiteDist G lam hlam σ v).p τ *
            (f σ - f τ) ^ 2) := fun σ τ => by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by ring
    simp_rw [hinner]
    trans (1 / 2 : ℚ) * ∑ v : Fin n, (n : ℚ)⁻¹ *
        ∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
          (hardcoreGibbs G lam hlam).p σ * (singleSiteDist G lam hlam σ v).p τ * (f σ - f τ) ^ 2
    · congr 1
      calc
        ∑ σ, ∑ τ, ∑ v, (n : ℚ)⁻¹ *
            ((hardcoreGibbs G lam hlam).p σ * (singleSiteDist G lam hlam σ v).p τ * (f σ - f τ) ^ 2)
            = ∑ σ, ∑ v, ∑ τ, (n : ℚ)⁻¹ *
                ((hardcoreGibbs G lam hlam).p σ * (singleSiteDist G lam hlam σ v).p τ *
                  (f σ - f τ) ^ 2) :=
              Finset.sum_congr rfl fun σ _ => Finset.sum_comm
        _ = ∑ v, ∑ σ, ∑ τ, (n : ℚ)⁻¹ *
              ((hardcoreGibbs G lam hlam).p σ * (singleSiteDist G lam hlam σ v).p τ *
                (f σ - f τ) ^ 2) := Finset.sum_comm
        _ = ∑ v, (n : ℚ)⁻¹ * ∑ σ, ∑ τ,
              (hardcoreGibbs G lam hlam).p σ * (singleSiteDist G lam hlam σ v).p τ *
                (f σ - f τ) ^ 2 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp_rw [← Finset.mul_sum]
    · simp_rw [← Finset.mul_sum]; ring
  rw [hsplit]
  congr 1
  exact Finset.sum_congr rfl fun v _ => singleSite_dirichletForm_eq_expect_condVar G lam hlam v f

end FiniteMarkovChains

/-! ## Section 3: Weitz Tree-Uniqueness Threshold `λ_c(Δ)` & SAW Contraction -/

section WeitzTreeUniqueness

/-- Tree-uniqueness threshold `λ_c(Δ) = (Δ - 1)^(Δ - 1) / (Δ - 2)^Δ` of the hardcore model on
`Δ`-regular trees (`Δ ≥ 3`, Weitz *STOC* 2006, `doi:10.1145/1132516.1132538`). -/
def treeUniquenessThreshold (Δ : Nat) : ℚ :=
  ((Δ - 1 : Nat) : ℚ) ^ (Δ - 1) / ((Δ - 2 : Nat) : ℚ) ^ Δ

/-- Exact rational value `λ_c(3) = 4` (`4.0`). -/
theorem treeUniquenessThreshold_three : treeUniquenessThreshold 3 = 4 := by
  unfold treeUniquenessThreshold; norm_num

/-- Exact rational value `λ_c(4) = 27 / 16` (`1.6875`). -/
theorem treeUniquenessThreshold_four : treeUniquenessThreshold 4 = 27 / 16 := by
  unfold treeUniquenessThreshold; norm_num

/-- Exact rational value `λ_c(5) = 256 / 243`. -/
theorem treeUniquenessThreshold_five : treeUniquenessThreshold 5 = 256 / 243 := by
  unfold treeUniquenessThreshold; norm_num

/-- Strict positivity of `λ_c(Δ)` for every `Δ ≥ 3`. -/
theorem treeUniquenessThreshold_pos {Δ : Nat} (hΔ : 3 ≤ Δ) :
    0 < treeUniquenessThreshold Δ := by
  unfold treeUniquenessThreshold
  have h1 : (0 : ℚ) < ((Δ - 1 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℚ) < ((Δ - 2 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  exact div_pos (pow_pos h1 _) (pow_pos h2 _)

/-- Exact monotonicity witnesses `λ_c(5) < λ_c(4) < λ_c(3)`. -/
theorem treeUniquenessThreshold_strict_chain :
    treeUniquenessThreshold 5 < treeUniquenessThreshold 4 ∧
    treeUniquenessThreshold 4 < treeUniquenessThreshold 3 := by
  rw [treeUniquenessThreshold_five, treeUniquenessThreshold_four, treeUniquenessThreshold_three]
  norm_num

/-- Weitz's Bethe-tree occupancy-ratio recursion `f_{d, λ}(r) = λ / (1 + r)^d` (branching `d = Δ - 1`). -/
def weitzTreeRec (d : Nat) (lam r : ℚ) : ℚ :=
  lam / (1 + r) ^ d

/-- Exact critical fixed-point ratio `r_c(Δ) = 1 / (Δ - 2)` on the `Δ`-regular tree (`Δ ≥ 3`). -/
def criticalTreeRatio (Δ : Nat) : ℚ :=
  1 / ((Δ - 2 : Nat) : ℚ)

/-- **Exact Critical Fixed-Point Theorem (`weitzTreeRec_fixedPoint_at_critical`):**
At `λ = λ_c(Δ)` (`Δ ≥ 3`), `r_c(Δ) = 1 / (Δ - 2)` is an exact fixed point of `weitzTreeRec (Δ - 1)`. -/
theorem weitzTreeRec_fixedPoint_at_critical {Δ : Nat} (hΔ : 3 ≤ Δ) :
    weitzTreeRec (Δ - 1) (treeUniquenessThreshold Δ) (criticalTreeRatio Δ) =
      criticalTreeRatio Δ := by
  unfold weitzTreeRec treeUniquenessThreshold criticalTreeRatio
  have h2ne : (((Δ - 2 : Nat) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1ne : (((Δ - 1 : Nat) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadd : (1 : ℚ) + 1 / ((Δ - 2 : Nat) : ℚ) = ((Δ - 1 : Nat) : ℚ) / ((Δ - 2 : Nat) : ℚ) := by
    have hnat : ((Δ - 1 : Nat) : ℚ) = ((Δ - 2 : Nat) : ℚ) + 1 := by
      have : Δ - 1 = (Δ - 2) + 1 := by omega
      exact_mod_cast this
    rw [hnat]
    field_simp [h2ne]
  have hpow : ((Δ - 2 : Nat) : ℚ) ^ Δ = ((Δ - 2 : Nat) : ℚ) ^ (Δ - 1) * ((Δ - 2 : Nat) : ℚ) := by
    rw [← pow_succ, show Δ - 1 + 1 = Δ by omega]
  rw [hadd, div_pow, hpow]
  field_simp [h2ne, h1ne]

/-- **Exact Criticality Derivative Equation (`weitz_critical_derivative_eq_one`):**
At any fixed point `r` of `f_{d, λ}`, the Jacobian magnitude is `|f'_{d, λ}(r)| = d · r / (1 + r)`.
At `r = r_c(Δ) = 1 / (Δ - 2)` (`d = Δ - 1`), this equals `1` identically. -/
theorem weitz_critical_derivative_eq_one {Δ : Nat} (hΔ : 3 ≤ Δ) :
    ((Δ - 1 : Nat) : ℚ) * criticalTreeRatio Δ / (1 + criticalTreeRatio Δ) = 1 := by
  unfold criticalTreeRatio
  have h2ne : (((Δ - 2 : Nat) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1ne : (((Δ - 1 : Nat) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : ((Δ - 1 : Nat) : ℚ) = ((Δ - 2 : Nat) : ℚ) + 1 := by
    have : Δ - 1 = (Δ - 2) + 1 := by omega
    exact_mod_cast this
  rw [hnat]
  field_simp [h2ne]

/-- **Subcritical Fixed-Point Contraction (`weitz_subcritical_derivative_lt_one`):**
For every `Δ ≥ 3` and every subcritical fixed-point occupancy ratio `0 ≤ r < r_c(Δ) = 1 / (Δ - 2)`,
the tree-recursion Jacobian magnitude satisfies `0 ≤ (Δ - 1) · r / (1 + r) < 1`. -/
theorem weitz_subcritical_derivative_lt_one {Δ : Nat} (hΔ : 3 ≤ Δ) {r : ℚ}
    (hr0 : 0 ≤ r) (hr : r < criticalTreeRatio Δ) :
    0 ≤ ((Δ - 1 : Nat) : ℚ) * r / (1 + r) ∧
    ((Δ - 1 : Nat) : ℚ) * r / (1 + r) < 1 := by
  have h1r : 0 < 1 + r := by linarith
  have h2pos : (0 : ℚ) < ((Δ - 2 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hnat : ((Δ - 1 : Nat) : ℚ) = ((Δ - 2 : Nat) : ℚ) + 1 := by
    have : Δ - 1 = (Δ - 2) + 1 := by omega
    exact_mod_cast this
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr0) (le_of_lt h1r), ?_⟩
  rw [div_lt_one h1r]
  unfold criticalTreeRatio at hr
  have hmul : r * ((Δ - 2 : Nat) : ℚ) < 1 := (lt_div_iff₀ h2pos).mp hr
  rw [hnat]
  linarith

/-- Exact algebraic Lipschitz bound for `weitzTreeRec d lam` on `[0, ∞)`:
`|f_{d, λ}(x) - f_{d, λ}(y)| ≤ d · λ · |x - y|` for `0 ≤ lam, x, y`. -/
theorem weitzTreeRec_lipschitz (d : Nat) {lam x y : ℚ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |weitzTreeRec d lam x - weitzTreeRec d lam y| ≤ (d : ℚ) * lam * |x - y| := by
  unfold weitzTreeRec
  have hx1 : 1 ≤ 1 + x := by linarith
  have hy1 : 1 ≤ 1 + y := by linarith
  have hxpos : 0 < 1 + x := by linarith
  have hypos : 0 < 1 + y := by linarith
  have hpow_diff : ∀ k : Nat,
      |(1 + y) ^ k - (1 + x) ^ k| ≤ (k : ℚ) * ((1 + x) ^ k * (1 + y) ^ k) * |x - y| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hdecomp : (1 + y) ^ (k + 1) - (1 + x) ^ (k + 1) =
          (1 + y) * ((1 + y) ^ k - (1 + x) ^ k) + (y - x) * (1 + x) ^ k := by
        rw [pow_succ', pow_succ']; ring
      rw [hdecomp]
      have htri := abs_add_le ((1 + y) * ((1 + y) ^ k - (1 + x) ^ k)) ((y - x) * (1 + x) ^ k)
      rw [abs_mul, abs_mul, abs_of_pos hypos, abs_of_pos (pow_pos hxpos k), abs_sub_comm y x] at htri
      have hge1 : 1 ≤ (1 + x) := hx1
      have hge2 : 1 ≤ (1 + y) ^ (k + 1) := one_le_pow₀ hy1
      have hge3 : 1 ≤ (1 + y) ^ k := one_le_pow₀ hy1
      have hge4 : 1 ≤ (1 + x) ^ k := one_le_pow₀ hx1
      have hprod_le1 : (1 + y) * ((k : ℚ) * ((1 + x) ^ k * (1 + y) ^ k) * |x - y|) ≤
          (k : ℚ) * ((1 + x) ^ (k + 1) * (1 + y) ^ (k + 1)) * |x - y| := by
        have hbase : (1 + x) ^ k * (1 + y) ^ (k + 1) ≤ (1 + x) ^ (k + 1) * (1 + y) ^ (k + 1) := by
          rw [pow_succ' (1 + x) k]
          have : (1 + x) ^ k ≤ (1 + x) * (1 + x) ^ k := by nlinarith [pow_pos hxpos k]
          exact mul_le_mul_of_nonneg_right this (pow_nonneg (le_of_lt hypos) _)
        have hl : (1 + y) * ((k : ℚ) * ((1 + x) ^ k * (1 + y) ^ k) * |x - y|) =
            (k : ℚ) * ((1 + x) ^ k * (1 + y) ^ (k + 1)) * |x - y| := by
          rw [pow_succ' (1 + y) k]; ring
        rw [hl]
        have hk_nn : 0 ≤ (k : ℚ) * |x - y| := mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _)
        nlinarith
      have hprod_le2 : |x - y| * (1 + x) ^ k ≤
          1 * ((1 + x) ^ (k + 1) * (1 + y) ^ (k + 1)) * |x - y| := by
        have hb : (1 + x) ^ k ≤ (1 + x) ^ (k + 1) * (1 + y) ^ (k + 1) := by
          rw [pow_succ' (1 + x) k]
          have h1 : (1 + x) ^ k ≤ (1 + x) * (1 + x) ^ k := by nlinarith [pow_pos hxpos k]
          have h2 : (1 + x) * (1 + x) ^ k ≤ ((1 + x) * (1 + x) ^ k) * (1 + y) ^ (k + 1) := by
            nlinarith [pow_pos hxpos k]
          linarith
        nlinarith [abs_nonneg (x - y)]
      have hstep := add_le_add (mul_le_mul_of_nonneg_left ih (le_of_lt hypos))
        (le_refl (|x - y| * (1 + x) ^ k))
      have hcast : ((k + 1 : Nat) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  have hden_pos : 0 < (1 + x) ^ d * (1 + y) ^ d := mul_pos (pow_pos hxpos d) (pow_pos hypos d)
  have hcomb : lam / (1 + x) ^ d - lam / (1 + y) ^ d =
      lam * ((1 + y) ^ d - (1 + x) ^ d) / ((1 + x) ^ d * (1 + y) ^ d) := by
    field_simp [ne_of_gt (pow_pos hxpos d), ne_of_gt (pow_pos hypos d)]
  rw [hcomb, abs_div, abs_mul, abs_of_nonneg hlam, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hp := hpow_diff d
  nlinarith

end WeitzTreeUniqueness

/-! ## Section 4: Pairwise Influence Matrix `Ψ`, `η`-Spectral Independence, & Factorization -/

section SpectralIndependence

/-- Marginal occupation probability `Pr_μ[σ_v = true]`. -/
def marginalProb {n : Nat} (μ : RatDist (Fin n → Bool)) (v : Fin n) : ℚ :=
  probEvent μ (fun σ => σ v)

/-- Conditional marginal probability `Pr_μ[σ_v = true | σ_u = true]` (or `0` if `Pr[σ_u = 1] = 0`). -/
def condMarginalProb {n : Nat} (μ : RatDist (Fin n → Bool)) (u v : Fin n) : ℚ :=
  if marginalProb μ u = 0 then 0 else probEvent μ (fun σ => σ u && σ v) / marginalProb μ u

/-- Conditional marginal probability `Pr_μ[σ_v = true | σ_u = false]` (or `0` if `Pr[σ_u = 0] = 0`). -/
def condMarginalProbZero {n : Nat} (μ : RatDist (Fin n → Bool)) (u v : Fin n) : ℚ :=
  if 1 - marginalProb μ u = 0 then 0
  else probEvent μ (fun σ => !σ u && σ v) / (1 - marginalProb μ u)

/-- Signed pairwise influence matrix `Ψ_μ(u → v) = Pr[σ_v = 1 | σ_u = 1] - Pr[σ_v = 1 | σ_u = 0]`
for `u ≠ v`, and `0` on the diagonal (Anari–Liu–Oveis Gharan *FOCS* 2020,
`doi:10.1109/FOCS46700.2020.00125`). -/
def influenceMatrix {n : Nat} (μ : RatDist (Fin n → Bool)) (u v : Fin n) : ℚ :=
  if u = v then 0 else condMarginalProb μ u v - condMarginalProbZero μ u v

/-- Exact covariance of two spin indicators `Cov_μ(1_{σ_u=1}, 1_{σ_v=1})`. -/
def spinCov {n : Nat} (μ : RatDist (Fin n → Bool)) (u v : Fin n) : ℚ :=
  probEvent μ (fun σ => σ u && σ v) - marginalProb μ u * marginalProb μ v

/-- **Exact Influence–Covariance Identity (`influenceMatrix_mul_var_eq_cov`):**
Whenever `u ≠ v` and `0 < p_u < 1`,
`Ψ_μ(u → v) · p_u (1 - p_u) = Cov_μ(1_{σ_u = 1}, 1_{σ_v = 1})`. -/
theorem influenceMatrix_mul_var_eq_cov {n : Nat} (μ : RatDist (Fin n → Bool)) {u v : Fin n}
    (huv : u ≠ v) (hpos : 0 < marginalProb μ u) (hlt : marginalProb μ u < 1) :
    influenceMatrix μ u v * (marginalProb μ u * (1 - marginalProb μ u)) = spinCov μ u v := by
  have hp0 : marginalProb μ u ≠ 0 := ne_of_gt hpos
  have hp1 : 1 - marginalProb μ u ≠ 0 := by linarith
  have hpart : probEvent μ (fun σ => σ u && σ v) + probEvent μ (fun σ => !σ u && σ v) =
      marginalProb μ v := by
    unfold probEvent marginalProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases hu : σ u <;> cases hv : σ v <;> simp [hu, hv]
  unfold influenceMatrix condMarginalProb condMarginalProbZero spinCov
  simp only [huv, hp0, hp1, ↓reduceIte]
  field_simp [hp0, hp1]
  rw [← hpart]
  ring

/-- **`η`-Spectral Independence (`IsSpectralIndependent`, ALO '20):**
The quadratic form of the pairwise influence matrix `Ψ_μ` is bounded above by `η · ‖x‖₂²`. -/
def IsSpectralIndependent {n : Nat} (μ : RatDist (Fin n → Bool)) (η : ℚ) : Prop :=
  ∀ x : Fin n → ℚ,
    ∑ u : Fin n, ∑ v : Fin n, x u * influenceMatrix μ u v * x v ≤ η * ∑ u : Fin n, x u ^ 2

/-- Dobrushin / `ℓ_∞` row-sum influence bound: `∀ u, ∑_v |Ψ_μ(u → v)| ≤ η` (symmetrized by
max row/column sum). -/
def HasBoundedRowColInfluence {n : Nat} (μ : RatDist (Fin n → Bool)) (η : ℚ) : Prop :=
  (∀ u : Fin n, ∑ v : Fin n, |influenceMatrix μ u v| ≤ η) ∧
  (∀ v : Fin n, ∑ u : Fin n, |influenceMatrix μ u v| ≤ η)

/-- **Gershgorin / AM-GM Criterion for Spectral Independence (`rowColInfluence_implies_spectralIndependent`):**
If every row sum and column sum of `|Ψ_μ|` is at most `η`, then `μ` is `η`-spectrally independent. -/
theorem rowColInfluence_implies_spectralIndependent {n : Nat} {μ : RatDist (Fin n → Bool)} {η : ℚ}
    (hb : HasBoundedRowColInfluence μ η) : IsSpectralIndependent μ η := by
  intro x
  have h1 : ∑ u : Fin n, ∑ v : Fin n, x u * influenceMatrix μ u v * x v ≤
      ∑ u : Fin n, ∑ v : Fin n, |influenceMatrix μ u v| * ((x u ^ 2 + x v ^ 2) / 2) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have habs : x u * influenceMatrix μ u v * x v ≤ |x u * influenceMatrix μ u v * x v| :=
      le_abs_self _
    have hmul : |x u * influenceMatrix μ u v * x v| = |influenceMatrix μ u v| * (|x u| * |x v|) := by
      rw [abs_mul, abs_mul]; ring
    have ham : |x u| * |x v| ≤ (x u ^ 2 + x v ^ 2) / 2 := by
      have hsq : 0 ≤ (|x u| - |x v|) ^ 2 := sq_nonneg _
      have hx2 : |x u| ^ 2 = x u ^ 2 := sq_abs _
      have hv2 : |x v| ^ 2 = x v ^ 2 := sq_abs _
      nlinarith
    have hnn : 0 ≤ |influenceMatrix μ u v| := abs_nonneg _
    calc
      x u * influenceMatrix μ u v * x v
          ≤ |influenceMatrix μ u v| * (|x u| * |x v|) := by rw [← hmul]; exact habs
      _ ≤ |influenceMatrix μ u v| * ((x u ^ 2 + x v ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left ham hnn
  have hsplit : ∑ u : Fin n, ∑ v : Fin n, |influenceMatrix μ u v| * ((x u ^ 2 + x v ^ 2) / 2) =
      (1 / 2 : ℚ) * (∑ u : Fin n, x u ^ 2 * ∑ v : Fin n, |influenceMatrix μ u v|) +
      (1 / 2 : ℚ) * (∑ v : Fin n, x v ^ 2 * ∑ u : Fin n, |influenceMatrix μ u v|) := by
    have ha : ∀ u v : Fin n,
        |influenceMatrix μ u v| * ((x u ^ 2 + x v ^ 2) / 2) =
        (1 / 2 : ℚ) * (x u ^ 2 * |influenceMatrix μ u v|) +
        (1 / 2 : ℚ) * (x v ^ 2 * |influenceMatrix μ u v|) := fun u v => by ring
    simp_rw [ha, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  have hrow : ∑ u : Fin n, x u ^ 2 * ∑ v : Fin n, |influenceMatrix μ u v| ≤
      η * ∑ u : Fin n, x u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have := mul_le_mul_of_nonneg_left (hb.1 u) (sq_nonneg (x u))
    linarith
  have hcol : ∑ v : Fin n, x v ^ 2 * ∑ u : Fin n, |influenceMatrix μ u v| ≤
      η * ∑ u : Fin n, x u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := mul_le_mul_of_nonneg_left (hb.2 v) (sq_nonneg (x v))
    linarith
  linarith

/-- Product Bernoulli distribution over `Fin n → Bool` with per-site occupation probabilities `p`. -/
def productSpinDist {n : Nat} (p : Fin n → ℚ) (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1) :
    RatDist (Fin n → Bool) where
  p σ := ∏ v : Fin n, if σ v = true then p v else 1 - p v
  nonneg σ := Finset.prod_nonneg fun v _ => by split_ifs <;> linarith [hp0 v, hp1 v]
  sum_one := by
    have hps := (Fintype.prod_sum (fun (v : Fin n) (b : Bool) =>
      if b = true then p v else 1 - p v)).symm
    rw [hps]
    refine Finset.prod_eq_one fun v _ => ?_
    rw [Fintype.sum_bool]
    simp

/-- Marginal probability of site `v` under `productSpinDist p` equals `p v`. -/
theorem marginalProb_productSpinDist {n : Nat} (p : Fin n → ℚ) (hp0 : ∀ v, 0 ≤ p v)
    (hp1 : ∀ v, p v ≤ 1) (v₀ : Fin n) :
    marginalProb (productSpinDist p hp0 hp1) v₀ = p v₀ := by
  unfold marginalProb probEvent productSpinDist
  have hterm : ∀ σ : Fin n → Bool,
      (if σ v₀ = true then ∏ v : Fin n, (if σ v = true then p v else 1 - p v) else 0) =
      ∏ v : Fin n,
        (if v = v₀ then (if σ v = true then p v else 0)
         else (if σ v = true then p v else 1 - p v)) := fun σ => by
    have hsplit : (Finset.univ : Finset (Fin n)) = insert v₀ (Finset.univ.erase v₀) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase]; tauto
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have hrest : ∏ v ∈ Finset.univ.erase v₀,
        (if v = v₀ then (if σ v = true then p v else 0)
         else (if σ v = true then p v else 1 - p v)) =
        ∏ v ∈ Finset.univ.erase v₀, (if σ v = true then p v else 1 - p v) :=
      Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_erase.mp hv).1]
    rw [hrest]
    cases σ v₀ <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (v : Fin n) (b : Bool) =>
    if v = v₀ then (if b = true then p v else 0) else (if b = true then p v else 1 - p v))]
  have hsplit : (Finset.univ : Finset (Fin n)) = insert v₀ (Finset.univ.erase v₀) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase]; tauto
  rw [hsplit, Finset.prod_insert (by simp)]
  have hrest : ∏ v ∈ Finset.univ.erase v₀,
      ∑ b : Bool, (if v = v₀ then (if b = true then p v else 0)
        else (if b = true then p v else 1 - p v)) = 1 := by
    refine Finset.prod_eq_one fun v hv => ?_
    have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
    rw [Fintype.sum_bool]; simp [hne]
  rw [hrest, mul_one, Fintype.sum_bool]
  simp

/-- Pairwise joint occupation probability under `productSpinDist p` factors as `p u * p v` for `u ≠ v`. -/
theorem jointProb_productSpinDist {n : Nat} (p : Fin n → ℚ) (hp0 : ∀ v, 0 ≤ p v)
    (hp1 : ∀ v, p v ≤ 1) {u₀ v₀ : Fin n} (hne : u₀ ≠ v₀) :
    probEvent (productSpinDist p hp0 hp1) (fun σ => σ u₀ && σ v₀) = p u₀ * p v₀ := by
  unfold probEvent productSpinDist
  let f : Fin n → Bool → ℚ := fun v b =>
    if v = u₀ ∨ v = v₀ then (if b = true then p v else 0)
    else (if b = true then p v else 1 - p v)
  have hsplit : (Finset.univ : Finset (Fin n)) =
      insert u₀ (insert v₀ ((Finset.univ.erase u₀).erase v₀)) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase]; tauto
  have hu_not : u₀ ∉ insert v₀ ((Finset.univ.erase u₀).erase v₀) := by simp [hne]
  have hv_not : v₀ ∉ (Finset.univ.erase u₀).erase v₀ := by simp
  have hterm : ∀ σ : Fin n → Bool,
      (if (σ u₀ && σ v₀) = true then ∏ v : Fin n, (if σ v = true then p v else 1 - p v) else 0) =
      ∏ v : Fin n, f v (σ v) := fun σ => by
    rw [hsplit, Finset.prod_insert hu_not, Finset.prod_insert hv_not,
      Finset.prod_insert hu_not, Finset.prod_insert hv_not]
    have hrest : ∏ v ∈ (Finset.univ.erase u₀).erase v₀, f v (σ v) =
        ∏ v ∈ (Finset.univ.erase u₀).erase v₀, (if σ v = true then p v else 1 - p v) :=
      Finset.prod_congr rfl fun v hv => by
        simp only [Finset.mem_erase] at hv
        simp [f, hv.1, hv.2.1]
    rw [hrest]
    cases σ u₀ <;> cases σ v₀ <;> simp [f]
  simp_rw [hterm]
  rw [← Fintype.prod_sum f, hsplit, Finset.prod_insert hu_not, Finset.prod_insert hv_not]
  have hrest : ∏ v ∈ (Finset.univ.erase u₀).erase v₀, ∑ b : Bool, f v b = 1 := by
    refine Finset.prod_eq_one fun v hv => ?_
    simp only [Finset.mem_erase] at hv
    rw [Fintype.sum_bool]; simp [f, hv.1, hv.2.1]
  rw [hrest, mul_one, Fintype.sum_bool, Fintype.sum_bool]
  simp [f]

/-- **Product Distributions Are `0`-Spectrally Independent (`productDist_zero_spectralIndependent`):**
Every interior product distribution (`0 < p v < 1`) has identically zero influence matrix `Ψ = 0`
and is therefore `0`-spectrally independent. -/
theorem productDist_zero_spectralIndependent {n : Nat} (p : Fin n → ℚ)
    (hp0 : ∀ v, 0 < p v) (hp1 : ∀ v, p v < 1) :
    (∀ u v : Fin n,
      influenceMatrix (productSpinDist p (fun w => le_of_lt (hp0 w)) (fun w => le_of_lt (hp1 w)))
        u v = 0) ∧
    IsSpectralIndependent
      (productSpinDist p (fun w => le_of_lt (hp0 w)) (fun w => le_of_lt (hp1 w))) 0 := by
  let μ := productSpinDist p (fun w => le_of_lt (hp0 w)) (fun w => le_of_lt (hp1 w))
  change (∀ u v : Fin n, influenceMatrix μ u v = 0) ∧ IsSpectralIndependent μ 0
  have hzero : ∀ u v : Fin n, influenceMatrix μ u v = 0 := fun u v => by
    by_cases huv : u = v
    · simp [influenceMatrix, huv]
    · have hmu : marginalProb μ u = p u := marginalProb_productSpinDist p _ _ u
      have hmv : marginalProb μ v = p v := marginalProb_productSpinDist p _ _ v
      have hj : probEvent μ (fun σ => σ u && σ v) = p u * p v :=
        jointProb_productSpinDist p _ _ huv
      have hcov : spinCov μ u v = 0 := by unfold spinCov; rw [hj, hmu, hmv]; ring
      have hid := influenceMatrix_mul_var_eq_cov μ huv (by rw [hmu]; exact hp0 u)
        (by rw [hmu]; exact hp1 u)
      rw [hcov] at hid
      have hvar_pos : 0 < marginalProb μ u * (1 - marginalProb μ u) := by
        rw [hmu]; exact mul_pos (hp0 u) (by linarith [hp1 u])
      exact (mul_eq_zero.mp hid).resolve_right (ne_of_gt hvar_pos)
  refine ⟨hzero, fun x => ?_⟩
  simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, le_refl]

/-- **Approximate Tensorization of Variance (`HasVarianceFactorization`, CLV '21):**
`Var_μ(f) ≤ C · ∑_{v : Fin n} E_μ[Var_v(f)]` for every observable `f : (Fin n → Bool) → ℚ`. -/
def HasVarianceFactorization {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam)
    (C : ℚ) : Prop :=
  ∀ f : (Fin n → Bool) → ℚ,
    variance (hardcoreGibbs G lam hlam) f ≤
      C * ∑ v : Fin n, expect (hardcoreGibbs G lam hlam) (localCondVar G lam hlam v f)

/-- **Variance Factorization Implies `Ω(1 / (C · n))` Glauber Spectral Gap
(`varianceFactorization_implies_glauber_spectralGap`):**
Whenever `hardcoreGibbs G lam hlam` satisfies `C`-approximate tensorization of variance (`0 < C`),
single-site Glauber dynamics has spectral gap `γ ≥ 1 / (C · n)` (and lazy Glauber has
`γ_lazy ≥ 1 / (2 · C · n)`). -/
theorem varianceFactorization_implies_glauber_spectralGap {n : Nat} (hn : 0 < n)
    (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam) {C : ℚ} (hC : 0 < C)
    (hvf : HasVarianceFactorization G lam hlam C) :
    SpectralGap (glauberKernel hn G lam hlam) (hardcoreGibbs G lam hlam) (1 / (C * (n : ℚ))) ∧
    SpectralGap (lazyKernel (glauberKernel hn G lam hlam)) (hardcoreGibbs G lam hlam)
      (1 / (2 * C * (n : ℚ))) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hgap : SpectralGap (glauberKernel hn G lam hlam) (hardcoreGibbs G lam hlam)
      (1 / (C * (n : ℚ))) := by
    intro f
    rw [glauber_dirichletForm_eq_avg_condVar hn G lam hlam f]
    have hf := hvf f
    have hCn : 0 < C * (n : ℚ) := mul_pos hC hn_pos
    rw [one_div_mul_eq_div, div_le_iff₀ hCn]
    have hmul : (n : ℚ)⁻¹ *
        (∑ v : Fin n, expect (hardcoreGibbs G lam hlam) (localCondVar G lam hlam v f)) *
        (C * (n : ℚ)) =
        C * ∑ v : Fin n, expect (hardcoreGibbs G lam hlam) (localCondVar G lam hlam v f) := by
      field_simp [ne_of_gt hn_pos]
    linarith
  refine ⟨hgap, ?_⟩
  have hlazy := lazyKernel_spectralGap hgap
  have heq : (1 / (C * (n : ℚ))) / 2 = 1 / (2 * C * (n : ℚ)) := by ring
  rwa [heq] at hlazy

/-- **`α`-Entropic / `χ²`-Down-Up Contraction Certificate (`AJKPV '22`,
`doi:10.1145/3519935.3520048`):**
Abstracts fractional log-concavity / `α`-entropic independence for `k`-out-of-`n` down-up walks via
variance factorization (`HasVarianceFactorization`) and spectral independence (`IsSpectralIndependent`)
yielding polynomial spectral gap and explicit `FPAUS` mixing below `λ_c(Δ)`. -/
structure SubcriticalMixingCertificate (Δ n : Nat) (G : SimpleGraphSpec n) (lam : ℚ) where
  -- Degree bound `Δ ≥ 3`.
  deg_ge_three : 3 ≤ Δ
  -- Positive vertex count `0 < n`.
  n_pos : 0 < n
  -- Nonnegative fugacity `0 ≤ lam`.
  lam_nonneg : 0 ≤ lam
  -- Strictly below Weitz tree uniqueness `lam < λ_c(Δ)`.
  subcritical : lam < treeUniquenessThreshold Δ
  -- Spectral independence parameter `η ≥ 0`.
  eta : ℚ
  -- Verified `η`-spectral independence of `hardcoreGibbs G lam`.
  specIndep : IsSpectralIndependent (hardcoreGibbs G lam lam_nonneg) eta
  -- Approximate variance factorization constant `C > 0`.
  varFactConst : ℚ
  -- Positivity of `varFactConst`.
  varFactConst_pos : 0 < varFactConst
  -- Verified `C`-approximate tensorization of variance.
  varFact : HasVarianceFactorization G lam lam_nonneg varFactConst

/-- **Subcritical Certificate Implies Explicit Lazy-Glauber `TV ≤ ε` Mixing
(`subcritical_certificate_implies_lazy_glauber_mixing`):**
From any `SubcriticalMixingCertificate Δ n G lam`, lazy single-site Glauber dynamics started from
the empty configuration `⊥` satisfies `χ²` geometric decay with rate `1 - 1 / (2 · C · n)` and
reaches `tvDist ≤ ε` once `(1 - 1 / (2 · C · n))^t · χ²(δ_⊥ ‖ μ) ≤ 4 · ε²`. -/
theorem subcritical_certificate_implies_lazy_glauber_mixing {Δ n : Nat} {G : SimpleGraphSpec n}
    {lam : ℚ} (cert : SubcriticalMixingCertificate Δ n G lam)
    (hγ_le : 1 / (2 * cert.varFactConst * (n : ℚ)) ≤ 1) {ε : ℚ} (hε : 0 ≤ ε) (t : Nat)
    (ht : (1 - 1 / (2 * cert.varFactConst * (n : ℚ))) ^ t *
      chiSqDist (diracDist (fun _ => false)) (hardcoreGibbs G lam cert.lam_nonneg) ≤ 4 * ε ^ 2) :
    tvDist
      (markovRun (lazyKernel (glauberKernel cert.n_pos G lam cert.lam_nonneg)) t
        (diracDist (fun _ => false)))
      (hardcoreGibbs G lam cert.lam_nonneg) ≤ ε := by
  have hrev := lazyKernel_reversible (glauberKernel_reversible cert.n_pos G lam cert.lam_nonneg)
  have hpsd := lazyKernel_psd (glauberKernel_reversible cert.n_pos G lam cert.lam_nonneg)
  have hgap := (varianceFactorization_implies_glauber_spectralGap cert.n_pos G lam cert.lam_nonneg
    cert.varFactConst_pos cert.varFact).2
  have hac : AbsCont (diracDist (fun _ => false)) (hardcoreGibbs G lam cert.lam_nonneg) := by
    intro σ hμ0
    by_cases h0 : σ = fun _ => false
    · subst h0
      exfalso
      have hpos : 0 < (hardcoreGibbs G lam cert.lam_nonneg).p (fun _ => false) := by
        simp only [hardcoreGibbs_apply, hardcoreWeight_empty]
        exact div_pos (by norm_num) (hardcorePartitionFn_pos G cert.lam_nonneg)
      linarith
    · simp [diracDist, h0]
  exact mixing_tvDist_le_of_spectralGap hrev hpsd hgap hγ_le hac hε t ht

/-! ### Concrete Exact-Rational Witness (`K_2` Edge Graph at `λ = 1`) -/

/-- Complete graph `K_2` on `2` vertices (a single edge `{0, 1}`). -/
def k2Graph : SimpleGraphSpec 2 where
  adj u v := decide (u ≠ v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  irrefl u := by simp

/-- Explicit equivalence `(Bool × Bool) ≃ (Fin 2 → Bool)` for fast finite expectation evaluation. -/
private def fin2BoolEquiv : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun p := fun i => if i = 0 then p.1 else p.2
  invFun σ := (σ 0, σ 1)
  left_inv p := by cases p; rfl
  right_inv σ := by funext i; fin_cases i <;> rfl

/-- Exact hardcore partition function and pairwise influence witness on `K_2` at `λ = 1`:
`Z_{K_2}(1) = 3`, `Pr[σ_0 = 1] = 1/3`, `Ψ(0 → 1) = -1/2`, and `K_2` is `(1/2)`-spectrally
independent. -/
theorem k2_hardcore_spectral_independence_witness :
    hardcorePartitionFn k2Graph 1 = 3 ∧
    marginalProb (hardcoreGibbs k2Graph 1 (by norm_num)) 0 = 1 / 3 ∧
    influenceMatrix (hardcoreGibbs k2Graph 1 (by norm_num)) 0 1 = -(1 / 2) ∧
    IsSpectralIndependent (hardcoreGibbs k2Graph 1 (by norm_num)) (1 / 2) := by
  have hsum2 : ∀ g : (Fin 2 → Bool) → ℚ,
      ∑ σ : Fin 2 → Bool, g σ =
        g (fin2BoolEquiv (true, true)) + g (fin2BoolEquiv (true, false)) +
        g (fin2BoolEquiv (false, true)) + g (fin2BoolEquiv (false, false)) := fun g => by
    rw [← Equiv.sum_comp fin2BoolEquiv, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    ring
  have hwt_tt : hardcoreWeight k2Graph 1 (fin2BoolEquiv (true, true)) = 0 := by
    have h0 : isIndSetBool k2Graph (fin2BoolEquiv (true, true)) = false := by decide
    simp [hardcoreWeight, h0]
  have hwt_tf : hardcoreWeight k2Graph 1 (fin2BoolEquiv (true, false)) = 1 := by
    have h1 : isIndSetBool k2Graph (fin2BoolEquiv (true, false)) = true := by decide
    simp [hardcoreWeight, h1]
  have hwt_ft : hardcoreWeight k2Graph 1 (fin2BoolEquiv (false, true)) = 1 := by
    have h1 : isIndSetBool k2Graph (fin2BoolEquiv (false, true)) = true := by decide
    simp [hardcoreWeight, h1]
  have hwt_ff : hardcoreWeight k2Graph 1 (fin2BoolEquiv (false, false)) = 1 := by
    have h1 : isIndSetBool k2Graph (fin2BoolEquiv (false, false)) = true := by decide
    simp [hardcoreWeight, h1]
  have hZ : hardcorePartitionFn k2Graph 1 = 3 := by
    unfold hardcorePartitionFn
    rw [hsum2, hwt_tt, hwt_tf, hwt_ft, hwt_ff]
    norm_num
  have hmarg0 : marginalProb (hardcoreGibbs k2Graph 1 (by norm_num)) 0 = 1 / 3 := by
    unfold marginalProb probEvent
    simp only [hardcoreGibbs_apply, hZ]
    rw [hsum2, hwt_tt, hwt_tf, hwt_ft, hwt_ff]
    simp only [fin2BoolEquiv, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hmarg1 : marginalProb (hardcoreGibbs k2Graph 1 (by norm_num)) 1 = 1 / 3 := by
    unfold marginalProb probEvent
    simp only [hardcoreGibbs_apply, hZ]
    rw [hsum2, hwt_tt, hwt_tf, hwt_ft, hwt_ff]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [fin2BoolEquiv, Equiv.coe_fn_mk, h10, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hjoint01 : probEvent (hardcoreGibbs k2Graph 1 (by norm_num)) (fun σ => σ 0 && σ 1) = 0 := by
    unfold probEvent
    simp only [hardcoreGibbs_apply, hZ]
    rw [hsum2, hwt_tt, hwt_tf, hwt_ft, hwt_ff]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [fin2BoolEquiv, Equiv.coe_fn_mk, h10, ↓reduceIte, Bool.and_true, Bool.and_false,
      Bool.false_eq_true]
    norm_num
  have hjoint10 : probEvent (hardcoreGibbs k2Graph 1 (by norm_num)) (fun σ => σ 1 && σ 0) = 0 := by
    have heq : (fun σ : Fin 2 → Bool => σ 1 && σ 0) = (fun σ => σ 0 && σ 1) := by
      funext σ; exact Bool.and_comm _ _
    rw [heq]; exact hjoint01
  have hinf01 : influenceMatrix (hardcoreGibbs k2Graph 1 (by norm_num)) 0 1 = -(1 / 2) := by
    have hid := influenceMatrix_mul_var_eq_cov (hardcoreGibbs k2Graph 1 (by norm_num))
      (show (0 : Fin 2) ≠ 1 by decide) (by rw [hmarg0]; norm_num) (by rw [hmarg0]; norm_num)
    unfold spinCov at hid
    rw [hmarg0, hmarg1, hjoint01] at hid
    linarith
  have hinf10 : influenceMatrix (hardcoreGibbs k2Graph 1 (by norm_num)) 1 0 = -(1 / 2) := by
    have hid := influenceMatrix_mul_var_eq_cov (hardcoreGibbs k2Graph 1 (by norm_num))
      (show (1 : Fin 2) ≠ 0 by decide) (by rw [hmarg1]; norm_num) (by rw [hmarg1]; norm_num)
    unfold spinCov at hid
    rw [hmarg0, hmarg1, hjoint10] at hid
    linarith
  have hinf00 : influenceMatrix (hardcoreGibbs k2Graph 1 (by norm_num)) 0 0 = 0 := by
    simp [influenceMatrix]
  have hinf11 : influenceMatrix (hardcoreGibbs k2Graph 1 (by norm_num)) 1 1 = 0 := by
    simp [influenceMatrix]
  refine ⟨hZ, hmarg0, hinf01, ?_⟩
  apply rowColInfluence_implies_spectralIndependent
  constructor
  · intro u
    fin_cases u <;> simp [Fin.sum_univ_two, hinf00, hinf01, hinf10, hinf11]
  · intro v
    fin_cases v <;> simp [Fin.sum_univ_two, hinf00, hinf01, hinf10, hinf11]

end SpectralIndependence

end PNP.SpectralIndependenceCore
