/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed Product-Form Queueing: Gordon–Newell '67, Buzen '73 Convolution, & Reiser–Lavenberg '80 MVA

This module establishes the closed queueing-network foundations across normalization, convolution,
and type-branched Mean Value Analysis (`MVA`):

1. **`Gordon–Newell '67` Closed Product-Form & Local/Global Balance (`Section 1`):**
   - William J. Gordon and Gordon F. Newell (1967), *"Closed Queuing Systems with Exponential
     Servers"*, *Operations Research* 15(2):254–265, `doi:10.1287/opre.15.2.254`: formalizes closed
     `M`-station, `N`-job queueing networks on the population simplex
     `S_N = {n : Fin M → ℕ | ∑ i, n i = N}`, routing eigenvector visit ratios `e = Pᵀ e`,
     single-server (`FCFS`/`PS`/`LCFS-PR`) and infinite-server (`IS`) delay disciplines, station-local
     balance (`gordon_newell_local_balance`), and normalized stationary global balance
     (`gordon_newell_1967_product_form`).
2. **`Buzen '73` `O(M N)` Convolution Algorithm & Performance Identities (`Section 2`):**
   - Jeffrey P. Buzen (1973), *"Computational Algorithms for Closed Queueing Networks with
     Exponential Servers"*, *Commun. ACM* 16(9):527–531, `doi:10.1145/362342.362345`: formalizes
     both the generalized convolution recurrence across mixed disciplines and the classic two-term
     single-server `O(M N)` recurrence `g(n, m) = g(n, m - 1) + ρ_m g(n - 1, m)`, proves exact
     equality with the combinatorial sum `G(N)` over `S_N`, and derives closed-form utilization
     `U_i`, station throughput `X_i`, marginal tail probabilities `P(n_i ≥ k)`, and mean queue
     lengths `L_i`.
3. **`Reiser–Lavenberg '80` Arrival Theorem & Exact Type-Branched `MVA` (`Section 3`):**
   - Martin Reiser and Stephen S. Lavenberg (1980), *"Mean-Value Analysis of Closed Multichain
     Queuing Networks"*, *J. ACM* 27(2):313–322, `doi:10.1145/322186.322195`: proves the exact
     closed-network Arrival Theorem (`P_arr(n' | N) = π_{N-1}(n')`) directly from product-form
     transition fluxes and establishes exact equivalence (`mva_1980_equivalence_with_gordon_newell`)
     between exact Gordon–Newell marginals and the type-branched `MVA` recurrence:
     `W_m(k) = 1 / μ_m` for infinite-server (`IS`) delay nodes vs.
     `W_m(k) = (1 + L_m(k - 1)) / μ_m` for single-server nodes.
4. **Exact Rational Separation Witnesses (`Section 4`):**
   - Verified `3`-station single-server network (`ρ = [1/2, 1, 1]`, `N = 3`): `G(3) = 49/8`,
     `G(2) = 17/4`, and throughput `X(3) = 34/49`.
   - Verified `2`-station `IS` delay vs. naive single-server `MVA` separation (`St1 = PS, μ_1 = 2`;
     `St2 = IS, μ_2 = 1`; `N = 2`): exact `L = [4/5, 6/5]` vs. naive `[4/7, 10/7]`.
   - Verified finite-buffer `B_2 = 1` blocking failure (`M = 2, N = 3, μ = [1, 1]`): exact `3`-state
     Blocking-After-Service `CTMC` yields `π = [1/3, 1/3, 1/3]` and throughput `2/3 ≠ 3/4`.

## Prior-Art Credits

- Strictly distinguishes and credits `https://github.com/google-deepmind/formal-papers` (commit
  `d081ab71d92aad862e8210b75907fd7dde874dd7`): `PaperLib/Probability/Queueing/KellyWhittleCore.lean`,
  `KellyWhittle.lean`, and `SubstochasticRouting.lean` (generator balance only; without closed
  Buzen `O(M N)` convolution DP, Reiser–Lavenberg Arrival Theorem, or type-branched `MVA` recursion),
  `https://github.com/nikhgarg/EconCSLib` (`194edcc95df74806a39b961d10dedddc6e730cce`,
  `MarkedPalm.lean`), and `https://github.com/facebookresearch/atlas-lean`
  (`0be3f06b649648a28a6336b08ddb3fc4f9d17dcd`: `BirthDeathStationary.lean`,
  `KolmogorovCycleNecessity.lean`, `MarkovChainTimeReversal.lean`, `ErlangLoss.lean`, and
  `MMsBalance.lean`).
-/

set_option autoImplicit false

namespace PNP.GordonNewellBuzenMVAConvolutionCore

open scoped BigOperators
open Finset

/-! ## Section 1: `Gordon–Newell '67` Closed Product-Form & Local/Global Balance -/

/-- Queueing service discipline at a station in a closed product-form network: single-server
(`FCFS` with homogeneous exponential rate, `PS`, or `LCFS-PR`) vs. infinite-server (`IS`) delay
node with load-proportional total service rate `k · μ_m`. -/
inductive NodeDiscipline : Type
  | singleServer
  | infiniteServer
  deriving DecidableEq, Repr

/-- Exact specification of a closed `M`-station exponential queueing network (`Gordon–Newell '67`)
over `ℚ`, parameterized by row-stochastic routing `routing`, positive visit ratios `visits` solving
`e = Pᵀ e`, positive base service rates `rates`, and per-station service discipline `discipline`. -/
structure ClosedNetwork (M : ℕ) where
  -- Markovian routing matrix `P(i, j)` between stations.
  routing : Fin M → Fin M → ℚ
  -- Routing probabilities are nonnegative.
  routing_nonneg : ∀ i j, 0 ≤ routing i j
  -- Every station's outgoing routing probabilities sum to `1`.
  routing_row_sum : ∀ i, ∑ j : Fin M, routing i j = 1
  -- Relative visit ratios `e_i > 0` satisfying traffic balance `e_j = ∑_i e_i P(i, j)`.
  visits : Fin M → ℚ
  -- Visit ratios are strictly positive.
  visits_pos : ∀ i, 0 < visits i
  -- Left-eigenvector visit-ratio conservation `∑_i e_i P(i, j) = e_j`.
  visits_eq : ∀ j, ∑ i : Fin M, visits i * routing i j = visits j
  -- Base per-server exponential service rates `μ_i > 0`.
  rates : Fin M → ℚ
  -- Service rates are strictly positive.
  rates_pos : ∀ i, 0 < rates i
  -- Station service discipline (`singleServer` vs. `infiniteServer`).
  discipline : Fin M → NodeDiscipline

/-- Relative traffic intensity (service demand) `ρ_m = e_m / μ_m` at station `m`. -/
def ClosedNetwork.load {M : ℕ} (net : ClosedNetwork M) (m : Fin M) : ℚ :=
  net.visits m / net.rates m

/-- Strict positivity of traffic demand `ρ_m = e_m / μ_m > 0`. -/
lemma ClosedNetwork.load_pos {M : ℕ} (net : ClosedNetwork M) (m : Fin M) : 0 < net.load m :=
  div_pos (net.visits_pos m) (net.rates_pos m)

/-- Effective departure rate at station `m` when `k` customers are present. -/
def ClosedNetwork.stationRate {M : ℕ} (net : ClosedNetwork M) (m : Fin M) (k : ℕ) : ℚ :=
  match net.discipline m with
  | .singleServer => if k = 0 then 0 else net.rates m
  | .infiniteServer => (k : ℚ) * net.rates m

/-- Product-form per-station weight factor `f_m(k)`: `(ρ_m)^k` for single-server nodes and
`(ρ_m)^k / k!` for infinite-server (`IS`) delay nodes. -/
def ClosedNetwork.stationFactor {M : ℕ} (net : ClosedNetwork M) (m : Fin M) (k : ℕ) : ℚ :=
  match net.discipline m with
  | .singleServer => (net.load m) ^ k
  | .infiniteServer => (net.load m) ^ k / (Nat.factorial k : ℚ)

/-- Zero-customer weight factor equals `1`. -/
@[simp]
lemma ClosedNetwork.stationFactor_zero {M : ℕ} (net : ClosedNetwork M) (m : Fin M) :
    net.stationFactor m 0 = 1 := by
  cases hd : net.discipline m <;> simp [ClosedNetwork.stationFactor, hd]

/-- Strict positivity of station weight factor `f_m(k) > 0`. -/
lemma ClosedNetwork.stationFactor_pos {M : ℕ} (net : ClosedNetwork M) (m : Fin M) (k : ℕ) :
    0 < net.stationFactor m k := by
  have hρ := net.load_pos m
  cases hd : net.discipline m <;> simp only [ClosedNetwork.stationFactor, hd]
  · exact pow_pos hρ k
  · exact div_pos (pow_pos hρ k) (by exact_mod_cast Nat.factorial_pos k)

/-- Fundamental local-balance identity `μ_m(k + 1) f_m(k + 1) = e_m f_m(k)` shared by both
single-server and infinite-server (`IS`) disciplines. -/
lemma ClosedNetwork.stationRate_succ_mul_factor {M : ℕ} (net : ClosedNetwork M)
    (m : Fin M) (k : ℕ) :
    net.stationRate m (k + 1) * net.stationFactor m (k + 1) =
      net.visits m * net.stationFactor m k := by
  have hμ : net.rates m ≠ 0 := (net.rates_pos m).ne'
  have hf : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  cases hd : net.discipline m <;>
    simp only [ClosedNetwork.stationRate, ClosedNetwork.stationFactor, ClosedNetwork.load, hd,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  · rw [pow_succ']
    field_simp [hμ]
  · rw [Nat.factorial_succ, pow_succ']
    push_cast
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hμ, hf, hk1]

/-- Inductive step `(k + 1) f_m(k + 1)` factoring out `ρ_m` and discipline multiplier. -/
lemma ClosedNetwork.succ_mul_stationFactor {M : ℕ} (net : ClosedNetwork M)
    (m : Fin M) (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * net.stationFactor m (k + 1) =
      net.load m *
        (match net.discipline m with
         | .singleServer => (1 + (k : ℚ))
         | .infiniteServer => 1) *
        net.stationFactor m k := by
  have hμ : net.rates m ≠ 0 := (net.rates_pos m).ne'
  have hf : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  cases hd : net.discipline m <;>
    simp only [ClosedNetwork.stationFactor, ClosedNetwork.load, hd]
  · rw [pow_succ']
    push_cast
    ring
  · rw [Nat.factorial_succ, pow_succ']
    push_cast
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hμ, hf, hk1]

/-- Product-form unnormalized state weight `∏_m f_m(n_m)` for population vector `n`. -/
def ClosedNetwork.stateWeight {M : ℕ} (net : ClosedNetwork M) (n : Fin M → ℕ) : ℚ :=
  ∏ m : Fin M, net.stationFactor m (n m)

/-- Strict positivity of unnormalized product state weight `w(n) > 0`. -/
lemma ClosedNetwork.stateWeight_pos {M : ℕ} (net : ClosedNetwork M) (n : Fin M → ℕ) :
    0 < net.stateWeight n :=
  Finset.prod_pos fun m _ => net.stationFactor_pos m (n m)

/-- Closed `M`-station population simplex `S_N = {n : Fin M → ℕ | ∑ i, n i = N}`. -/
def simplexSet (M N : ℕ) : Finset (Fin M → ℕ) :=
  (Fintype.piFinset fun _ : Fin M => Finset.range (N + 1)).filter (fun n => ∑ i : Fin M, n i = N)

/-- Membership in `simplexSet M N` iff coordinate sum equals `N`. -/
lemma mem_simplexSet {M N : ℕ} {n : Fin M → ℕ} :
    n ∈ simplexSet M N ↔ ∑ i : Fin M, n i = N := by
  simp only [simplexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : n i ≤ ∑ j : Fin M, n j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Nonemptiness of the closed simplex `S_N` whenever `M > 0`. -/
lemma simplexSet_nonempty {M : ℕ} (hM : 0 < M) (N : ℕ) : (simplexSet M N).Nonempty := by
  refine ⟨fun i => if i = ⟨0, hM⟩ then N else 0, mem_simplexSet.mpr ?_⟩
  simp

/-- Closed-network normalizing constant `G(N) = ∑_{n ∈ S_N} ∏_m f_m(n_m)`. -/
def ClosedNetwork.normConst {M : ℕ} (net : ClosedNetwork M) (N : ℕ) : ℚ :=
  ∑ n ∈ simplexSet M N, net.stateWeight n

/-- Strict positivity of normalizing constant `G(N) > 0` for `M > 0`. -/
lemma ClosedNetwork.normConst_pos {M : ℕ} (hM : 0 < M) (net : ClosedNetwork M) (N : ℕ) :
    0 < net.normConst N :=
  Finset.sum_pos (fun n _ => net.stateWeight_pos n) (simplexSet_nonempty hM N)

/-- Closed product-form stationary probability `π_N(n) = w(n) / G(N)`. -/
def ClosedNetwork.prob {M : ℕ} (net : ClosedNetwork M) (N : ℕ) (n : Fin M → ℕ) : ℚ :=
  net.stateWeight n / net.normConst N

/-- Single-job transition vector `moveState n j k` moving one job from station `j` to `k`. -/
def moveState {M : ℕ} (n : Fin M → ℕ) (j k : Fin M) : Fin M → ℕ :=
  fun i => if j = k then n i else if i = j then n i - 1 else if i = k then n i + 1 else n i

/-- Single-job increment vector `incState n m` adding one customer at station `m`. -/
def incState {M : ℕ} (n : Fin M → ℕ) (m : Fin M) : Fin M → ℕ :=
  fun i => if i = m then n i + 1 else n i

/-- Moving a customer preserves membership in `simplexSet M N`. -/
lemma moveState_mem_simplex {M N : ℕ} {n : Fin M → ℕ} (hn : n ∈ simplexSet M N)
    {j k : Fin M} (hj : 0 < n j) : moveState n j k ∈ simplexSet M N := by
  rw [mem_simplexSet] at hn ⊢
  by_cases hjk : j = k
  · simpa [moveState, hjk] using hn
  · have hsum_n : ∑ i : Fin M, n i = n j + n k + ∑ i ∈ (Finset.univ.erase j).erase k, n i := by
      rw [← Finset.add_sum_erase Finset.univ n (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) n
          (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)]
      ring
    have hsum_m : ∑ i : Fin M, moveState n j k i =
        (n j - 1) + (n k + 1) + ∑ i ∈ (Finset.univ.erase j).erase k, n i := by
      rw [← Finset.add_sum_erase Finset.univ (moveState n j k) (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) (moveState n j k)
          (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)]
      have h1 : moveState n j k j = n j - 1 := by simp [moveState, hjk]
      have h2 : moveState n j k k = n k + 1 := by simp [moveState, hjk, Ne.symm hjk]
      have h3 : ∑ i ∈ (Finset.univ.erase j).erase k, moveState n j k i =
          ∑ i ∈ (Finset.univ.erase j).erase k, n i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [moveState, hjk, hij, hik]
      rw [h1, h2, h3]; ring
    rw [hsum_m, ← hn, hsum_n]
    omega

/-- Characterization and inversion of `moveState n' i j = n`. -/
lemma moveState_eq_iff {M : ℕ} (n' n : Fin M → ℕ) (i j : Fin M) (hi : 0 < n' i) :
    moveState n' i j = n ↔ 0 < n j ∧ n' = moveState n j i := by
  by_cases hij : i = j
  · subst hij
    have hself : ∀ u : Fin M → ℕ, moveState u i i = u := fun u => funext fun l => by
      simp [moveState]
    rw [hself n', hself n]
    exact ⟨fun h => ⟨h ▸ hi, h⟩, fun ⟨_, h⟩ => h⟩
  · have hji : j ≠ i := Ne.symm hij
    constructor
    · intro h
      have hnj : 0 < n j := by
        rw [← h]; simp [moveState, hij, hji]
      refine ⟨hnj, funext fun l => ?_⟩
      by_cases hli : l = i
      · rw [hli]
        have hl : moveState n' i j i = n i := congrFun h i
        simp only [moveState, hij, ↓reduceIte] at hl ⊢
        simp only [hji, ↓reduceIte]
        omega
      · by_cases hlj : l = j
        · rw [hlj]
          have hl : moveState n' i j j = n j := congrFun h j
          simp only [moveState, hij, hji, ↓reduceIte] at hl ⊢
          omega
        · have hl : moveState n' i j l = n l := congrFun h l
          simp only [moveState, hij, hji, hli, hlj, ↓reduceIte] at hl ⊢
          exact hl
    · rintro ⟨hnj, rfl⟩
      funext l
      by_cases hlj : l = j
      · rw [hlj]
        simp only [moveState, hij, hji, ↓reduceIte]
        omega
      · by_cases hli : l = i
        · rw [hli]
          simp only [moveState, hij, hji, ↓reduceIte]
          omega
        · simp only [moveState, hij, hji, hli, hlj, ↓reduceIte]

/-- Flux relation for a transition leaving `i` and arriving at `j` into state `n`. -/
lemma ClosedNetwork.stateWeight_moveState_mul_rate {M : ℕ} (net : ClosedNetwork M)
    (n : Fin M → ℕ) {j : Fin M} (hj : 0 < n j) (i : Fin M) :
    net.stateWeight (moveState n j i) * net.stationRate i ((moveState n j i) i) =
      net.visits i * net.stationFactor j (n j - 1) *
        ∏ l ∈ Finset.univ.erase j, net.stationFactor l (n l) := by
  by_cases hji : j = i
  · subst hji
    have hm : moveState n j j = n := by ext l; simp [moveState]
    rw [hm, ClosedNetwork.stateWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hnj : n j = (n j - 1) + 1 := (Nat.sub_add_cancel hj).symm
    conv_lhs => rw [hnj]
    calc (net.stationFactor j (n j - 1 + 1) * ∏ x ∈ Finset.univ.erase j, net.stationFactor x (n x)) *
          net.stationRate j (n j - 1 + 1)
        = (net.stationRate j (n j - 1 + 1) * net.stationFactor j (n j - 1 + 1)) *
            ∏ x ∈ Finset.univ.erase j, net.stationFactor x (n x) := by ring
      _ = (net.visits j * net.stationFactor j (n j - 1)) *
            ∏ x ∈ Finset.univ.erase j, net.stationFactor x (n x) := by
          rw [net.stationRate_succ_mul_factor]
      _ = _ := by ring
  · have hij : i ≠ j := Ne.symm hji
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hm_j : moveState n j i j = n j - 1 := by simp [moveState, hji]
    have hm_i : moveState n j i i = n i + 1 := by simp [moveState, hji, hij]
    have hm_other : ∀ l ∈ (Finset.univ.erase j).erase i, moveState n j i l = n l := by
      intro l hl
      have hli := (Finset.mem_erase.mp hl).1
      have hlj := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [moveState, hji, hlj, hli]
    have hw_eq : net.stateWeight (moveState n j i) =
        net.stationFactor j (n j - 1) * net.stationFactor i (n i + 1) *
          ∏ l ∈ (Finset.univ.erase j).erase i, net.stationFactor l (n l) := by
      rw [ClosedNetwork.stateWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem, hm_j, hm_i,
        Finset.prod_congr rfl fun l hl => by rw [hm_other l hl]]
      ring
    have hr_prod : ∏ l ∈ Finset.univ.erase j, net.stationFactor l (n l) =
        net.stationFactor i (n i) *
          ∏ l ∈ (Finset.univ.erase j).erase i, net.stationFactor l (n l) :=
      (Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem).symm
    rw [hw_eq, hm_i, hr_prod]
    calc net.stationFactor j (n j - 1) * net.stationFactor i (n i + 1) *
          (∏ l ∈ (Finset.univ.erase j).erase i, net.stationFactor l (n l)) *
          net.stationRate i (n i + 1)
        = net.stationFactor j (n j - 1) *
            (net.stationRate i (n i + 1) * net.stationFactor i (n i + 1)) *
            ∏ l ∈ (Finset.univ.erase j).erase i, net.stationFactor l (n l) := by ring
      _ = net.stationFactor j (n j - 1) * (net.visits i * net.stationFactor i (n i)) *
            ∏ l ∈ (Finset.univ.erase j).erase i, net.stationFactor l (n l) := by
          rw [net.stationRate_succ_mul_factor]
      _ = _ := by ring

/-- **`Gordon–Newell '67` Station-Local Balance (`gordon_newell_local_balance`):**
At every simplex state `n ∈ S_N` and station `j`, the unnormalized total departure flux from `n` due
to a job finishing service at `j` equals the total incoming flux into `n` from all simplex
transitions `n' → n` where a job leaves some station `i` and routes to `j`. -/
theorem gordon_newell_local_balance {M N : ℕ} (net : ClosedNetwork M)
    {n : Fin M → ℕ} (hn : n ∈ simplexSet M N) (j : Fin M) :
    net.stateWeight n * net.stationRate j (n j) =
      ∑ n' ∈ simplexSet M N, ∑ i : Fin M,
        if moveState n' i j = n ∧ 0 < n' i then
          net.stateWeight n' * net.stationRate i (n' i) * net.routing i j
        else 0 := by
  by_cases hj : n j = 0
  · have hr0 : net.stationRate j (n j) = 0 := by
      cases hd : net.discipline j <;> simp [ClosedNetwork.stationRate, hd, hj]
    rw [hr0, mul_zero]
    symm
    refine Finset.sum_eq_zero fun n' _ => Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hc
    · have hlt := ((moveState_eq_iff n' n i j hc.2).mp hc.1).1
      omega
    · rfl
  · have hj_pos : 0 < n j := Nat.pos_of_ne_zero hj
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin M,
        (∑ n' ∈ simplexSet M N,
          if moveState n' i j = n ∧ 0 < n' i then
            net.stateWeight n' * net.stationRate i (n' i) * net.routing i j
          else 0) =
        net.stateWeight (moveState n j i) * net.stationRate i ((moveState n j i) i) *
          net.routing i j := by
      intro i
      have hm_mem : moveState n j i ∈ simplexSet M N := moveState_mem_simplex hn hj_pos
      have hm_pos : 0 < moveState n j i i := by
        by_cases hji : j = i
        · subst hji; simpa [moveState] using hj_pos
        · simp only [moveState, hji, Ne.symm hji, ↓reduceIte]; exact Nat.succ_pos _
      have hm_eq : moveState (moveState n j i) i j = n :=
        ((moveState_eq_iff (moveState n j i) n i j hm_pos).mpr ⟨hj_pos, rfl⟩)
      rw [← Finset.add_sum_erase (simplexSet M N) _ hm_mem]
      have hzero : ∀ n' ∈ (simplexSet M N).erase (moveState n j i),
          (if moveState n' i j = n ∧ 0 < n' i then
            net.stateWeight n' * net.stationRate i (n' i) * net.routing i j
          else 0) = 0 := by
        intro n' hn'
        have hne : n' ≠ moveState n j i := (Finset.mem_erase.mp hn').1
        split_ifs with hc
        · exact absurd ((moveState_eq_iff n' n i j hc.2).mp hc.1).2 hne
        · rfl
      rw [Finset.sum_eq_zero hzero, add_zero]
      simp only [hm_eq, hm_pos, and_self, ↓reduceIte]
    rw [Finset.sum_congr rfl fun i _ => hinner i]
    have hrew : ∀ i : Fin M,
        net.stateWeight (moveState n j i) * net.stationRate i ((moveState n j i) i) *
          net.routing i j =
        (net.visits i * net.routing i j) * (net.stationFactor j (n j - 1) *
          ∏ l ∈ Finset.univ.erase j, net.stationFactor l (n l)) := by
      intro i
      rw [net.stateWeight_moveState_mul_rate n hj_pos i]
      ring
    rw [Finset.sum_congr rfl fun i _ => hrew i, ← Finset.sum_mul, net.visits_eq j]
    have hjj := net.stateWeight_moveState_mul_rate n hj_pos j
    have hm_jj : moveState n j j = n := by ext l; simp [moveState]
    rw [hm_jj] at hjj
    simpa [mul_assoc] using hjj

/-- **`Gordon–Newell '67` Product-Form Stationary Equilibrium (`gordon_newell_1967_product_form`):**
For any `M ≥ 1` and `N : ℕ`, the normalizing constant `G(N)` is strictly positive, the product-form
distribution `π_N` sums to `1` over `S_N`, station-local balance holds everywhere, and global balance
(`outgoing probability flux = incoming probability flux`) holds at every simplex state `n ∈ S_N`. -/
theorem gordon_newell_1967_product_form {M : ℕ} (hM : 0 < M) (N : ℕ) (net : ClosedNetwork M) :
    0 < net.normConst N ∧
    (∑ n ∈ simplexSet M N, net.prob N n = 1) ∧
    (∀ n ∈ simplexSet M N, ∀ j : Fin M,
      net.stateWeight n * net.stationRate j (n j) =
        ∑ n' ∈ simplexSet M N, ∑ i : Fin M,
          if moveState n' i j = n ∧ 0 < n' i then
            net.stateWeight n' * net.stationRate i (n' i) * net.routing i j
          else 0) ∧
    (∀ n ∈ simplexSet M N,
      net.prob N n * (∑ j : Fin M, net.stationRate j (n j)) =
        ∑ n' ∈ simplexSet M N, net.prob N n' * ∑ i : Fin M, ∑ j : Fin M,
          if moveState n' i j = n ∧ 0 < n' i then
            net.stationRate i (n' i) * net.routing i j
          else 0) := by
  have hG : 0 < net.normConst N := net.normConst_pos hM N
  refine ⟨hG, ?_, fun n hn j => gordon_newell_local_balance net hn j, fun n hn => ?_⟩
  · simp only [ClosedNetwork.prob, ← Finset.sum_div]
    exact div_self hG.ne'
  · have hglob : net.stateWeight n * (∑ j : Fin M, net.stationRate j (n j)) =
        ∑ n' ∈ simplexSet M N, net.stateWeight n' * ∑ i : Fin M, ∑ j : Fin M,
          if moveState n' i j = n ∧ 0 < n' i then
            net.stationRate i (n' i) * net.routing i j
          else 0 := by
      rw [Finset.mul_sum]
      calc ∑ j : Fin M, net.stateWeight n * net.stationRate j (n j)
          = ∑ j : Fin M, ∑ n' ∈ simplexSet M N, ∑ i : Fin M,
              if moveState n' i j = n ∧ 0 < n' i then
                net.stateWeight n' * net.stationRate i (n' i) * net.routing i j
              else 0 := Finset.sum_congr rfl fun j _ => gordon_newell_local_balance net hn j
        _ = ∑ n' ∈ simplexSet M N, ∑ i : Fin M, ∑ j : Fin M,
              if moveState n' i j = n ∧ 0 < n' i then
                net.stateWeight n' * (net.stationRate i (n' i) * net.routing i j)
              else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
        _ = ∑ n' ∈ simplexSet M N, net.stateWeight n' * ∑ i : Fin M, ∑ j : Fin M,
              if moveState n' i j = n ∧ 0 < n' i then
                net.stationRate i (n' i) * net.routing i j
              else 0 := by
            refine Finset.sum_congr rfl fun n' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
    have hdiv := congrArg (· / net.normConst N) hglob
    simpa only [ClosedNetwork.prob, Finset.sum_div, div_mul_eq_mul_div] using hdiv

/-! ## Section 2: `Buzen '73` `O(M N)` Convolution Algorithm & Performance Formulas -/

/-- Population simplex restricted to the first `m` stations (`0 ≤ i < m`). -/
def prefixSimplex (M total m : ℕ) : Finset (Fin M → ℕ) :=
  (simplexSet M total).filter fun n => ∀ i : Fin M, m ≤ i.1 → n i = 0

/-- Generalized Buzen convolution table `g_gen(n, m)` over the first `m` stations handling
arbitrary mixes of single-server and infinite-server (`IS`) disciplines. -/
def buzenGen {M : ℕ} (net : ClosedNetwork M) : ℕ → ℕ → ℚ
  | total, 0 => if total = 0 then 1 else 0
  | total, m + 1 =>
    if hm : m < M then
      ∑ k ∈ Finset.range (total + 1), net.stationFactor ⟨m, hm⟩ k * buzenGen net (total - k) m
    else buzenGen net total m

/-- Structural inner step on population `total` for column `m + 1` of `Buzen '73`. -/
def buzenSingleStep {M : ℕ} (ρ : Fin M → ℚ) (m : ℕ) (prev : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | t + 1 =>
    if hm : m < M then prev (t + 1) + ρ ⟨m, hm⟩ * buzenSingleStep ρ m prev t
    else prev (t + 1)

/-- Classic `O(M N)` `Buzen '73` two-term single-server convolution DP recurrence
`g(n, m) = g(n, m - 1) + ρ_m g(n - 1, m)`. -/
def buzenSingle {M : ℕ} (ρ : Fin M → ℚ) : ℕ → ℕ → ℚ
  | total, 0 => if total = 0 then 1 else 0
  | total, m + 1 => buzenSingleStep ρ m (fun k => buzenSingle ρ k m) total

private lemma buzenSingle_zero_right {M : ℕ} (ρ : Fin M → ℚ) (t : ℕ) :
    buzenSingle ρ t 0 = if t = 0 then 1 else 0 := rfl

private lemma buzenSingle_zero_left {M : ℕ} (ρ : Fin M → ℚ) (m : ℕ) :
    buzenSingle ρ 0 m = 1 := by cases m <;> rfl

private lemma buzenSingle_succ_succ {M : ℕ} (ρ : Fin M → ℚ) (t m : ℕ) :
    buzenSingle ρ (t + 1) (m + 1) =
      if hm : m < M then buzenSingle ρ (t + 1) m + ρ ⟨m, hm⟩ * buzenSingle ρ t (m + 1)
      else buzenSingle ρ (t + 1) m := rfl

private lemma buzenSingle_step {M : ℕ} (ρ : Fin M → ℚ) (t m : ℕ) (hm : m < M) :
    buzenSingle ρ (t + 1) (m + 1) =
      buzenSingle ρ (t + 1) m + ρ ⟨m, hm⟩ * buzenSingle ρ t (m + 1) := by
  rw [buzenSingle_succ_succ]
  simp only [hm, ↓reduceDIte]

/-- Generalized `Buzen` DP equals prefix-restricted simplex sum. -/
lemma buzenGen_eq_prefixSimplex_sum {M : ℕ} (net : ClosedNetwork M) :
    ∀ (m total : ℕ), buzenGen net total m = ∑ n ∈ prefixSimplex M total m, net.stateWeight n
  | 0, total => by
    dsimp [buzenGen]
    split_ifs with ht
    · subst ht
      have hset : prefixSimplex M 0 0 = {fun _ => 0} := by
        ext n
        simp only [prefixSimplex, Finset.mem_filter, mem_simplexSet, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hz⟩; funext i; exact hz i (Nat.zero_le _)
        · rintro rfl; exact ⟨by simp, fun _ _ => rfl⟩
      rw [hset, Finset.sum_singleton]
      simp [ClosedNetwork.stateWeight]
    · have hset : prefixSimplex M total 0 = ∅ := by
        ext n
        simp only [prefixSimplex, Finset.mem_filter, mem_simplexSet, Finset.notMem_empty, iff_false]
        rintro ⟨hsum, hz⟩
        have h0 : ∑ i : Fin M, n i = 0 := Finset.sum_eq_zero fun i _ => hz i (Nat.zero_le _)
        exact ht (hsum.symm.trans h0)
      rw [hset, Finset.sum_empty]
  | m + 1, total => by
    dsimp [buzenGen]
    split_ifs with hm
    · have hpart : prefixSimplex M total (m + 1) =
          (Finset.range (total + 1)).biUnion fun k =>
            (prefixSimplex M (total - k) m).image fun n' i =>
              if i = ⟨m, hm⟩ then k else n' i := by
        ext n
        simp only [prefixSimplex, Finset.mem_filter, mem_simplexSet, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hsum, hz⟩
          have hnm : n ⟨m, hm⟩ ≤ total := by
            rw [← hsum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          refine ⟨n ⟨m, hm⟩, Nat.lt_succ_of_le hnm, fun i => if i = ⟨m, hm⟩ then 0 else n i,
            ⟨?_, fun i hi => ?_⟩, ?_⟩
          · rw [← Finset.add_sum_erase Finset.univ n (Finset.mem_univ ⟨m, hm⟩)] at hsum
            have h1 : (∑ i : Fin M, if i = ⟨m, hm⟩ then 0 else n i) =
                ∑ i ∈ Finset.univ.erase ⟨m, hm⟩, n i := by
              rw [← Finset.add_sum_erase Finset.univ (fun i => if i = ⟨m, hm⟩ then 0 else n i)
                (Finset.mem_univ ⟨m, hm⟩)]
              simp only [↓reduceIte, zero_add]
              exact Finset.sum_congr rfl fun i hi => by
                simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
            rw [h1]
            omega
          · rcases eq_or_lt_of_le hi with hlt | hlt
            · have hi_eq : i = ⟨m, hm⟩ := Fin.ext hlt.symm
              simp [hi_eq]
            · simp only [Fin.ext_iff, hlt.ne', ↓reduceIte]
              exact hz i hlt
          · funext i
            dsimp only
            split_ifs with h0
            · exact congrArg n h0.symm
            · rfl
        · rintro ⟨k, hk, n', ⟨hsum', hz'⟩, rfl⟩
          have hsum_upd : (∑ i : Fin M, if i = ⟨m, hm⟩ then k else n' i) = total := by
            have hleft : (∑ i : Fin M, if i = ⟨m, hm⟩ then k else n' i) =
                k + ∑ i ∈ Finset.univ.erase ⟨m, hm⟩, n' i := by
              rw [← Finset.add_sum_erase Finset.univ (fun i => if i = ⟨m, hm⟩ then k else n' i)
                (Finset.mem_univ ⟨m, hm⟩)]
              simp only [↓reduceIte]
              congr 1
              exact Finset.sum_congr rfl fun i hi => by
                simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
            have h0 : n' ⟨m, hm⟩ = 0 := hz' ⟨m, hm⟩ le_rfl
            have hsplit := Finset.add_sum_erase Finset.univ n' (Finset.mem_univ ⟨m, hm⟩)
            have hsum_erase : ∑ i ∈ Finset.univ.erase ⟨m, hm⟩, n' i = total - k := by omega
            have hk_le : k ≤ total := Nat.lt_succ_iff.mp hk
            rw [hleft, hsum_erase]
            omega
          refine ⟨hsum_upd, fun i hi => ?_⟩
          have hne : i ≠ ⟨m, hm⟩ := fun heq => by
            simp only [heq] at hi
            omega
          dsimp only
          simp only [hne, ↓reduceIte]
          exact hz' i (Nat.le_of_lt hi)
      have hdisj : ((Finset.range (total + 1)) : Set ℕ).PairwiseDisjoint fun k =>
          (prefixSimplex M (total - k) m).image fun n' i => if i = ⟨m, hm⟩ then k else n' i := by
        intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro n ha hb
        obtain ⟨n₁, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨n₂, _, hn₂⟩ := Finset.mem_image.mp hb
        have := congrFun hn₂ ⟨m, hm⟩
        simp only [↓reduceIte] at this
        exact hab this.symm
      rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinj : Set.InjOn (fun (n' : Fin M → ℕ) i => if i = ⟨m, hm⟩ then k else n' i)
          (prefixSimplex M (total - k) m) := by
        intro n₁ hn₁ n₂ hn₂ heq
        have h1 : n₁ ⟨m, hm⟩ = 0 := (Finset.mem_filter.mp hn₁).2 ⟨m, hm⟩ le_rfl
        have h2 : n₂ ⟨m, hm⟩ = 0 := (Finset.mem_filter.mp hn₂).2 ⟨m, hm⟩ le_rfl
        funext i
        by_cases him : i = ⟨m, hm⟩
        · rw [him, h1, h2]
        · have := congrFun heq i
          simpa [him] using this
      rw [Finset.sum_image (fun n₁ hn₁ n₂ hn₂ heq => hinj hn₁ hn₂ heq)]
      have hterm : ∀ n' ∈ prefixSimplex M (total - k) m,
          net.stateWeight (fun i => if i = ⟨m, hm⟩ then k else n' i) =
            net.stationFactor ⟨m, hm⟩ k * net.stateWeight n' := by
        intro n' hn'
        have hm0 : n' ⟨m, hm⟩ = 0 := (Finset.mem_filter.mp hn').2 ⟨m, hm⟩ le_rfl
        rw [ClosedNetwork.stateWeight, ClosedNetwork.stateWeight,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨m, hm⟩),
          ← Finset.mul_prod_erase Finset.univ (fun i => net.stationFactor i (n' i))
            (Finset.mem_univ ⟨m, hm⟩)]
        simp only [↓reduceIte, hm0, net.stationFactor_zero, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun i hi => by
          simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        buzenGen_eq_prefixSimplex_sum net m (total - k)]
    · have hm_ge : M ≤ m := Nat.le_of_not_lt hm
      have hset : prefixSimplex M total (m + 1) = prefixSimplex M total m := by
        ext n
        simp only [prefixSimplex, Finset.mem_filter]
        constructor
        · rintro ⟨h1, _⟩; exact ⟨h1, fun i hi => absurd i.isLt (not_lt_of_ge (le_trans hm_ge hi))⟩
        · rintro ⟨h1, _⟩
          exact ⟨h1, fun i hi => absurd i.isLt (not_lt_of_ge (le_trans (le_trans hm_ge (Nat.le_succ m)) hi))⟩
      rw [hset, buzenGen_eq_prefixSimplex_sum net m total]

/-- Classical single-server `Buzen` table matches `buzenGen` on single-server prefixes. -/
lemma buzenSingle_eq_buzenGen {M : ℕ} (net : ClosedNetwork M) :
    ∀ (m total : ℕ), (∀ i : Fin M, i.1 < m → net.discipline i = .singleServer) →
      buzenSingle net.load total m = buzenGen net total m
  | 0, total, _ => by rw [buzenSingle_zero_right]; rfl
  | m + 1, 0, hss => by
    rw [buzenSingle_zero_left]
    have h0 := buzenSingle_eq_buzenGen net m 0 fun i hi => hss i (Nat.lt_succ_of_lt hi)
    rw [buzenSingle_zero_left] at h0
    dsimp [buzenGen]
    split_ifs with hm
    · simp only [Finset.sum_singleton, Nat.sub_zero,
        ClosedNetwork.stationFactor_zero, one_mul, ← h0]
    · exact h0
  | m + 1, total + 1, hss => by
    rw [buzenSingle_succ_succ]
    dsimp [buzenGen]
    split_ifs with hm
    · rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, ClosedNetwork.stationFactor_zero, one_mul]
      have hih1 := buzenSingle_eq_buzenGen net m (total + 1)
        fun i hi => hss i (Nat.lt_succ_of_lt hi)
      have hih2 := buzenSingle_eq_buzenGen net (m + 1) total hss
      rw [hih1, hih2, add_comm]
      congr 1
      have hd : net.discipline ⟨m, hm⟩ = .singleServer := hss ⟨m, hm⟩ (Nat.lt_succ_self m)
      have hfac : ∀ k : ℕ, net.stationFactor ⟨m, hm⟩ (k + 1) =
          net.load ⟨m, hm⟩ * net.stationFactor ⟨m, hm⟩ k := fun k => by
        simp [ClosedNetwork.stationFactor, hd, pow_succ']
      dsimp [buzenGen]
      simp only [hm, ↓reduceDIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hfac k, Nat.succ_sub_succ, mul_assoc]
    · exact buzenSingle_eq_buzenGen net m (total + 1) fun i hi => hss i (Nat.lt_succ_of_lt hi)

/-- **`Buzen '73` Convolution Normalization Theorem (`buzen_1973_convolution_eq_normConst`):**
The generalized `Buzen` table at `(N, M)` equals `G(N)` across arbitrary mixtures of single-server
and infinite-server stations, and coincides with the classic two-term `O(M N)` single-server
recurrence `g(n, m) = g(n, m - 1) + ρ_m g(n - 1, m)` whenever all stations are single-server. -/
theorem buzen_1973_convolution_eq_normConst {M : ℕ} (net : ClosedNetwork M) (N : ℕ) :
    buzenGen net N M = net.normConst N ∧
    ((∀ i : Fin M, net.discipline i = .singleServer) →
      buzenSingle net.load N M = net.normConst N) := by
  have hpref : prefixSimplex M N M = simplexSet M N := by
    ext n
    simp only [prefixSimplex, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ i hi; exact absurd i.isLt (not_lt_of_ge hi)
  have hgen : buzenGen net N M = net.normConst N := by
    rw [buzenGen_eq_prefixSimplex_sum, hpref, ClosedNetwork.normConst]
  exact ⟨hgen, fun hss => (buzenSingle_eq_buzenGen net M N fun i _ => hss i).trans hgen⟩

/-- Exact single-server queue-length tail sum `∑_{n ∈ S_N, k ≤ n_i} w(n) = ρ_i^k G(N - k)`. -/
lemma singleServer_tail_weight_sum {M N k : ℕ} (net : ClosedNetwork M) (i : Fin M)
    (hi : net.discipline i = .singleServer) (hk : k ≤ N) :
    ∑ n ∈ (simplexSet M N).filter (fun n => k ≤ n i), net.stateWeight n =
      (net.load i) ^ k * net.normConst (N - k) := by
  have hbij : (simplexSet M N).filter (fun n => k ≤ n i) =
      (simplexSet M (N - k)).image fun n' l => if l = i then n' l + k else n' l := by
    ext n
    simp only [Finset.mem_filter, mem_simplexSet, Finset.mem_image]
    constructor
    · rintro ⟨hsum, hki⟩
      refine ⟨fun l => if l = i then n l - k else n l, ?_, ?_⟩
      · have h1 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)
        have hleft : (∑ l : Fin M, if l = i then n l - k else n l) =
            (n i - k) + ∑ l ∈ Finset.univ.erase i, n l := by
          rw [← Finset.add_sum_erase Finset.univ (fun l => if l = i then n l - k else n l)
            (Finset.mem_univ i)]
          simp only [↓reduceIte]
          congr 1
          exact Finset.sum_congr rfl fun l hl => by
            simp only [(Finset.mem_erase.mp hl).1, ↓reduceIte]
        change (∑ l : Fin M, if l = i then n l - k else n l) = N - k
        rw [hleft]
        omega
      · funext l
        dsimp only
        split_ifs with hl
        · rw [hl]; exact Nat.sub_add_cancel hki
        · rfl
    · rintro ⟨n', hsum', rfl⟩
      have h1 := Finset.add_sum_erase Finset.univ n' (Finset.mem_univ i)
      have hleft : (∑ l : Fin M, if l = i then n' l + k else n' l) =
          (n' i + k) + ∑ l ∈ Finset.univ.erase i, n' l := by
        rw [← Finset.add_sum_erase Finset.univ (fun l => if l = i then n' l + k else n' l)
          (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun l hl => by
          simp only [(Finset.mem_erase.mp hl).1, ↓reduceIte]
      have hsum_upd : ∑ l : Fin M, (fun l => if l = i then n' l + k else n' l) l = N := by
        change (∑ l : Fin M, if l = i then n' l + k else n' l) = N
        rw [hleft]
        omega
      refine ⟨hsum_upd, by simp⟩
  have hinj : Set.InjOn (fun (n' : Fin M → ℕ) l => if l = i then n' l + k else n' l)
      (simplexSet M (N - k)) := by
    intro n₁ _ n₂ _ heq
    funext l
    have hl := congrFun heq l
    dsimp only at hl
    split_ifs at hl with hl_eq
    · omega
    · exact hl
  rw [hbij, Finset.sum_image (fun n₁ hn₁ n₂ hn₂ heq => hinj hn₁ hn₂ heq)]
  have hterm : ∀ n' ∈ simplexSet M (N - k),
      net.stateWeight (fun l => if l = i then n' l + k else n' l) =
        (net.load i) ^ k * net.stateWeight n' := by
    intro n' _
    rw [ClosedNetwork.stateWeight, ClosedNetwork.stateWeight,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun l => net.stationFactor l (n' l)) (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hfac : net.stationFactor i (n' i + k) =
        (net.load i) ^ k * net.stationFactor i (n' i) := by
      simp [ClosedNetwork.stationFactor, hi, pow_add, mul_comm]
    have hrest : ∏ l ∈ Finset.univ.erase i, net.stationFactor l (if l = i then n' l + k else n' l) =
        ∏ l ∈ Finset.univ.erase i, net.stationFactor l (n' l) :=
      Finset.prod_congr rfl fun l hl => by
        simp only [(Finset.mem_erase.mp hl).1, ↓reduceIte]
    rw [hfac, hrest]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ClosedNetwork.normConst]

/-- Mean queue length `L_m(N) = ∑_{n ∈ S_N} n_m π_N(n)` at station `m`. -/
def ClosedNetwork.meanQueue {M : ℕ} (net : ClosedNetwork M) (N : ℕ) (m : Fin M) : ℚ :=
  ∑ n ∈ simplexSet M N, (n m : ℚ) * net.prob N n

/-- Closed-network overall throughput `X(N) = G(N - 1) / G(N)` (for `N ≥ 1`, `0` at `N = 0`). -/
def ClosedNetwork.throughput {M : ℕ} (net : ClosedNetwork M) (N : ℕ) : ℚ :=
  if N = 0 then 0 else net.normConst (N - 1) / net.normConst N

/-- Station `m` throughput `X_m(N) = e_m G(N - 1) / G(N)`. -/
def ClosedNetwork.stationThroughput {M : ℕ} (net : ClosedNetwork M) (N : ℕ) (m : Fin M) : ℚ :=
  net.visits m * net.throughput N

/-- **`Buzen '73` Performance Identities (`buzen_1973_performance_identities`):**
For any single-server station `i`: (1) marginal queue-length tail `P(n_i ≥ k) = ρ_i^k G(N-k)/G(N)`,
(2) utilization `U_i = P(n_i ≥ 1) = ρ_i G(N-1)/G(N)`, (3) throughput `X_i = μ_i U_i = e_i G(N-1)/G(N)`,
and (4) mean queue length `L_i = ∑_{k=1}^N ρ_i^k G(N - k) / G(N)`. -/
theorem buzen_1973_performance_identities {M N : ℕ} (net : ClosedNetwork M)
    (i : Fin M) (hi : net.discipline i = .singleServer) :
    (∀ k : ℕ, k ≤ N →
      (∑ n ∈ (simplexSet M N).filter (fun n => k ≤ n i), net.prob N n) =
        (net.load i) ^ k * net.normConst (N - k) / net.normConst N) ∧
    (1 ≤ N →
      (∑ n ∈ (simplexSet M N).filter (fun n => 1 ≤ n i), net.prob N n) =
        net.load i * net.normConst (N - 1) / net.normConst N ∧
      net.rates i * (∑ n ∈ (simplexSet M N).filter (fun n => 1 ≤ n i), net.prob N n) =
        net.stationThroughput N i) ∧
    (net.meanQueue N i =
      ∑ k ∈ Finset.Icc 1 N, (net.load i) ^ k * net.normConst (N - k) / net.normConst N) := by
  have htail : ∀ k ≤ N,
      (∑ n ∈ (simplexSet M N).filter (fun n => k ≤ n i), net.prob N n) =
        (net.load i) ^ k * net.normConst (N - k) / net.normConst N := fun k hk => by
    simp only [ClosedNetwork.prob, ← Finset.sum_div]
    rw [singleServer_tail_weight_sum net i hi hk]
  refine ⟨htail, fun hN => ?_, ?_⟩
  · have ht1 := htail 1 hN
    rw [pow_one] at ht1
    refine ⟨ht1, ?_⟩
    have hne : N ≠ 0 := Nat.pos_iff_ne_zero.mp hN
    rw [ht1, ClosedNetwork.stationThroughput, ClosedNetwork.throughput]
    simp only [hne, ↓reduceIte]
    dsimp [ClosedNetwork.load]
    have hμ : net.rates i ≠ 0 := (net.rates_pos i).ne'
    field_simp [hμ]
  · have hnat : ∀ n ∈ simplexSet M N, (n i : ℚ) =
        ∑ k ∈ Finset.Icc 1 N, if k ≤ n i then (1 : ℚ) else 0 := by
      intro n hn
      have hle : n i ≤ N := by
        rw [mem_simplexSet] at hn
        rw [← hn]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hcard : (Finset.Icc 1 N).filter (· ≤ n i) = Finset.Icc 1 (n i) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.sum_filter, hcard, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      have hsub : n i + 1 - 1 = n i := by omega
      rw [hsub]
    have hmul_term : ∀ n : Fin M → ℕ,
        (∑ k ∈ Finset.Icc 1 N, if k ≤ n i then (1 : ℚ) else 0) * net.prob N n =
          ∑ k ∈ Finset.Icc 1 N, if k ≤ n i then net.prob N n else 0 := fun n => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    calc net.meanQueue N i
        = ∑ n ∈ simplexSet M N, (∑ k ∈ Finset.Icc 1 N, if k ≤ n i then (1 : ℚ) else 0) *
            net.prob N n := Finset.sum_congr rfl fun n hn => by rw [hnat n hn]
      _ = ∑ n ∈ simplexSet M N, ∑ k ∈ Finset.Icc 1 N,
            if k ≤ n i then net.prob N n else 0 := Finset.sum_congr rfl fun n _ => hmul_term n
      _ = ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ simplexSet M N,
            if k ≤ n i then net.prob N n else 0 := Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 N, (∑ n ∈ (simplexSet M N).filter (fun n => k ≤ n i),
            net.prob N n) := Finset.sum_congr rfl fun k _ => by rw [Finset.sum_filter]
      _ = ∑ k ∈ Finset.Icc 1 N, (net.load i) ^ k * net.normConst (N - k) / net.normConst N :=
          Finset.sum_congr rfl fun k hk => htail k (Finset.mem_Icc.mp hk).2

/-! ## Section 3: `Reiser–Lavenberg '80` Arrival Theorem & Type-Branched `MVA` (`F5`) -/

/-- Transition flux arriving at station `m` from any station `i` in population `N = k + 1` leaving
remaining customers `n' ∈ S_{N - 1}` across all stations. -/
def arrivalFluxAt {M : ℕ} (net : ClosedNetwork M) (m : Fin M) (n' : Fin M → ℕ) : ℚ :=
  ∑ i : Fin M,
    net.stateWeight (incState n' i) * net.stationRate i (incState n' i i) * net.routing i m

/-- Adding one job moves `simplexSet M N` into `simplexSet M (N + 1)`. -/
lemma incState_mem_simplex {M N : ℕ} {n' : Fin M → ℕ} (hn' : n' ∈ simplexSet M N)
    (i : Fin M) : incState n' i ∈ simplexSet M (N + 1) := by
  rw [mem_simplexSet] at hn' ⊢
  rw [← Finset.add_sum_erase Finset.univ (incState n' i) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ n' (Finset.mem_univ i)] at *
  have hi : incState n' i i = n' i + 1 := by simp [incState]
  have hrest : ∑ l ∈ Finset.univ.erase i, incState n' i l =
      ∑ l ∈ Finset.univ.erase i, n' l :=
    Finset.sum_congr rfl fun l hl => by
      simp only [incState, (Finset.mem_erase.mp hl).1, ↓reduceIte]
  rw [hi, hrest]; omega

/-- One-step weight-rate identity `w(n' + e_i) μ_i(n'_i + 1) = e_i w(n')`. -/
lemma ClosedNetwork.stateWeight_incState_mul_rate {M : ℕ} (net : ClosedNetwork M)
    (n' : Fin M → ℕ) (i : Fin M) :
    net.stateWeight (incState n' i) * net.stationRate i ((incState n' i) i) =
      net.visits i * net.stateWeight n' := by
  have hi : incState n' i i = n' i + 1 := by simp [incState]
  rw [ClosedNetwork.stateWeight, ClosedNetwork.stateWeight,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun l => net.stationFactor l (n' l)) (Finset.mem_univ i),
    hi]
  have hrest : ∏ l ∈ Finset.univ.erase i, net.stationFactor l (incState n' i l) =
      ∏ l ∈ Finset.univ.erase i, net.stationFactor l (n' l) :=
    Finset.prod_congr rfl fun l hl => by
      simp only [incState, (Finset.mem_erase.mp hl).1, ↓reduceIte]
  rw [hrest]
  calc net.stationFactor i (n' i + 1) * (∏ l ∈ Finset.univ.erase i, net.stationFactor l (n' l)) *
        net.stationRate i (n' i + 1)
      = (net.stationRate i (n' i + 1) * net.stationFactor i (n' i + 1)) *
          ∏ l ∈ Finset.univ.erase i, net.stationFactor l (n' l) := by ring
    _ = (net.visits i * net.stationFactor i (n' i)) *
          ∏ l ∈ Finset.univ.erase i, net.stationFactor l (n' l) := by
        rw [net.stationRate_succ_mul_factor]
    _ = _ := by ring

/-- **`Reiser–Lavenberg '80` Arrival Theorem (`reiser_lavenberg_1980_arrival_theorem`):**
In a closed product-form network of population `N ≥ 1`, an arriving customer at any station `m`
observes the remaining `N - 1` customers distributed according to the exact `(N - 1)`-population
equilibrium `π_{N - 1}(n')` across all `n' ∈ S_{N - 1}` (both single-server and `IS` nodes). -/
theorem reiser_lavenberg_1980_arrival_theorem {M N : ℕ}
    (net : ClosedNetwork M) (m : Fin M) (n' : Fin M → ℕ) :
    arrivalFluxAt net m n' = net.visits m * net.stateWeight n' ∧
    arrivalFluxAt net m n' / (∑ k ∈ simplexSet M (N - 1), arrivalFluxAt net m k) =
      net.prob (N - 1) n' := by
  have hflux : ∀ u : Fin M → ℕ, arrivalFluxAt net m u = net.visits m * net.stateWeight u := by
    intro u
    dsimp [arrivalFluxAt]
    have hterm : ∀ i : Fin M,
        net.stateWeight (incState u i) * net.stationRate i (incState u i i) * net.routing i m =
          (net.visits i * net.routing i m) * net.stateWeight u := fun i => by
      rw [net.stateWeight_incState_mul_rate u i]; ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, net.visits_eq m]
  refine ⟨hflux n', ?_⟩
  rw [hflux n', Finset.sum_congr rfl fun k _ => hflux k, ← Finset.mul_sum]
  have hem : net.visits m ≠ 0 := (net.visits_pos m).ne'
  rw [mul_div_mul_left _ _ hem]
  rfl

/-- Exact type-branched `MVA` mean response time (`F5`):
`W_m(k) = 1 / μ_m` for infinite-server (`IS`) delay nodes vs.
`W_m(k) = (1 + L_m(k - 1)) / μ_m` for single-server (`PS`, `LCFS-PR`, homogeneous `FCFS`) nodes. -/
def mvaResponse {M : ℕ} (net : ClosedNetwork M) (L_prev : Fin M → ℚ) (m : Fin M) : ℚ :=
  match net.discipline m with
  | .infiniteServer => 1 / net.rates m
  | .singleServer => (1 + L_prev m) / net.rates m

/-- Exact `Reiser–Lavenberg '80` Mean Value Analysis (`MVA`) population recursion returning
`(X(N), L(N))` from initial population `N = 0` (`X(0) = 0, L(0) = 0`) using `mvaResponse`. -/
def mvaRun {M : ℕ} (net : ClosedNetwork M) : ℕ → ℚ × (Fin M → ℚ)
  | 0 => (0, fun _ => 0)
  | k + 1 =>
    let L_prev := (mvaRun net k).2
    let W := mvaResponse net L_prev
    let X_next := ((k + 1 : ℕ) : ℚ) / (∑ m : Fin M, net.visits m * W m)
    (X_next, fun m => X_next * net.visits m * W m)

/-- Exact recursive identity connecting `meanQueue (k + 1)` to `mvaResponse`. -/
lemma ClosedNetwork.meanQueue_succ_eq_mva {M : ℕ} (hM : 0 < M) (net : ClosedNetwork M)
    (k : ℕ) (m : Fin M) :
    net.meanQueue (k + 1) m =
      net.throughput (k + 1) * net.visits m * mvaResponse net (net.meanQueue k) m := by
  have hGpos : 0 < net.normConst (k + 1) := net.normConst_pos hM (k + 1)
  have hbij : (simplexSet M (k + 1)).filter (fun n => 1 ≤ n m) =
      (simplexSet M k).image (fun n' => incState n' m) := by
    ext n
    simp only [Finset.mem_filter, mem_simplexSet, Finset.mem_image]
    constructor
    · rintro ⟨hsum, hm1⟩
      refine ⟨fun l => if l = m then n l - 1 else n l, ?_, ?_⟩
      · have h1 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ m)
        have hleft : (∑ l : Fin M, if l = m then n l - 1 else n l) =
            (n m - 1) + ∑ l ∈ Finset.univ.erase m, n l := by
          rw [← Finset.add_sum_erase Finset.univ (fun l => if l = m then n l - 1 else n l)
            (Finset.mem_univ m)]
          simp only [↓reduceIte]
          congr 1
          exact Finset.sum_congr rfl fun l hl => by
            simp only [(Finset.mem_erase.mp hl).1, ↓reduceIte]
        change (∑ l : Fin M, if l = m then n l - 1 else n l) = k
        rw [hleft]
        omega
      · funext l
        simp only [incState]
        split_ifs with hl
        · rw [hl]; exact Nat.sub_add_cancel hm1
        · rfl
    · rintro ⟨n', hsum', rfl⟩
      have hn'_mem : n' ∈ simplexSet M k := mem_simplexSet.mpr hsum'
      have hinc := incState_mem_simplex hn'_mem m
      rw [mem_simplexSet] at hinc
      exact ⟨hinc, by simp [incState]⟩
  have hinj : Set.InjOn (fun n' => incState n' m) (simplexSet M k) := by
    intro n₁ _ n₂ _ heq
    funext l
    have hl := congrFun heq l
    simp only [incState] at hl
    split_ifs at hl
    · omega
    · exact hl
  have hsum_filt : ∑ n ∈ simplexSet M (k + 1), (n m : ℚ) * net.stateWeight n =
      ∑ n ∈ (simplexSet M (k + 1)).filter (fun n => 1 ≤ n m), (n m : ℚ) * net.stateWeight n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hm1
    · rfl
    · have hm0 : n m = 0 := by omega
      simp [hm0]
  have hnum : ∑ n ∈ simplexSet M (k + 1), (n m : ℚ) * net.stateWeight n =
      (net.visits m / net.rates m) *
        match net.discipline m with
        | .infiniteServer => net.normConst k
        | .singleServer => net.normConst k + ∑ n' ∈ simplexSet M k, (n' m : ℚ) * net.stateWeight n' := by
    rw [hsum_filt, hbij, Finset.sum_image (fun n₁ hn₁ n₂ hn₂ heq => hinj hn₁ hn₂ heq)]
    have hterm : ∀ n' : Fin M → ℕ,
        ((incState n' m m : ℚ) * net.stateWeight (incState n' m)) =
        net.load m *
          (match net.discipline m with
           | .infiniteServer => net.stateWeight n'
           | .singleServer => (1 + (n' m : ℚ)) * net.stateWeight n') := by
      intro n'
      have hinc_m : incState n' m m = n' m + 1 := by simp [incState]
      rw [ClosedNetwork.stateWeight, ClosedNetwork.stateWeight,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
        ← Finset.mul_prod_erase Finset.univ (fun l => net.stationFactor l (n' l)) (Finset.mem_univ m),
        hinc_m]
      have hrest : ∏ l ∈ Finset.univ.erase m, net.stationFactor l (incState n' m l) =
          ∏ l ∈ Finset.univ.erase m, net.stationFactor l (n' l) :=
        Finset.prod_congr rfl fun l hl => by
          simp only [incState, (Finset.mem_erase.mp hl).1, ↓reduceIte]
      rw [hrest, ← mul_assoc]
      have hs := net.succ_mul_stationFactor m (n' m)
      have hs' : ((n' m + 1 : ℕ) : ℚ) * net.stationFactor m (n' m + 1) =
          net.load m *
            (match net.discipline m with
             | .singleServer => 1 + (n' m : ℚ)
             | .infiniteServer => 1) *
            net.stationFactor m (n' m) := hs
      rw [hs']
      cases net.discipline m <;> simp <;> ring
    rw [Finset.sum_congr rfl fun n' _ => hterm n', ← Finset.mul_sum]
    dsimp [ClosedNetwork.load]
    congr 1
    cases net.discipline m
    · simp only [add_mul, one_mul, Finset.sum_add_distrib, ClosedNetwork.normConst]
    · rfl
  have hL_eq : net.meanQueue (k + 1) m =
      (∑ n ∈ simplexSet M (k + 1), (n m : ℚ) * net.stateWeight n) / net.normConst (k + 1) := by
    simp only [ClosedNetwork.meanQueue, ClosedNetwork.prob, mul_div_assoc']
    rw [← Finset.sum_div]
  rw [hL_eq, hnum, ClosedNetwork.throughput]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  cases hd : net.discipline m with
  | singleServer =>
    simp only [mvaResponse, hd, ClosedNetwork.meanQueue, ClosedNetwork.prob, mul_div_assoc']
    rw [← Finset.sum_div]
    have hGk := (net.normConst_pos hM k).ne'
    field_simp [hGpos.ne', hGk]
  | infiniteServer =>
    simp only [mvaResponse, hd]
    have hGk := (net.normConst_pos hM k).ne'
    field_simp [hGpos.ne', hGk]

/-- **`Reiser–Lavenberg '80` Type-Branched `MVA` Equivalence Theorem
(`mva_1980_equivalence_with_gordon_newell`):**
For every closed mixed network of `singleServer` and `infiniteServer` (`IS`) stations and every
population `N : ℕ`, the type-branched `MVA` recursion `mvaRun` computes the exact Gordon–Newell
throughput `X(N)`, exact mean queue lengths `L_m(N)`, and Little's Law `L_m(N) = X(N) e_m W_m(N)`
(`W_m = 1 / μ_m` at `IS` nodes and `(1 + L_m(N - 1)) / μ_m` at single-server nodes). -/
theorem mva_1980_equivalence_with_gordon_newell {M : ℕ} (hM : 0 < M) (net : ClosedNetwork M) :
    ∀ N : ℕ,
      (mvaRun net N).1 = net.throughput N ∧
      (∀ m : Fin M, (mvaRun net N).2 m = net.meanQueue N m) ∧
      (1 ≤ N → ∀ m : Fin M,
        net.meanQueue N m =
          net.stationThroughput N m * mvaResponse net (net.meanQueue (N - 1)) m) := by
  intro N
  induction N with
  | zero =>
    refine ⟨by simp [mvaRun, ClosedNetwork.throughput], fun m => ?_, fun h => absurd h (by omega)⟩
    have h0 : simplexSet M 0 = {fun _ => 0} := by
      ext n
      simp only [mem_simplexSet, Finset.mem_singleton]
      constructor
      · intro hsum; funext i; exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      · rintro rfl; simp
    simp [mvaRun, ClosedNetwork.meanQueue, h0]
  | succ k ih =>
    rcases ih with ⟨_, ihL, _⟩
    have hL_exact : ∀ m : Fin M, net.meanQueue (k + 1) m =
        net.throughput (k + 1) * net.visits m * mvaResponse net (net.meanQueue k) m :=
      fun m => net.meanQueue_succ_eq_mva hM k m
    have hsum_L : ∑ m : Fin M, net.meanQueue (k + 1) m = ((k + 1 : ℕ) : ℚ) := by
      calc ∑ m : Fin M, net.meanQueue (k + 1) m
          = ∑ m : Fin M, ∑ n ∈ simplexSet M (k + 1), (n m : ℚ) * net.prob (k + 1) n := rfl
        _ = ∑ n ∈ simplexSet M (k + 1), (∑ m : Fin M, (n m : ℚ)) * net.prob (k + 1) n := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ n ∈ simplexSet M (k + 1), ((k + 1 : ℕ) : ℚ) * net.prob (k + 1) n := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [← Nat.cast_sum, mem_simplexSet.mp hn]
        _ = ((k + 1 : ℕ) : ℚ) * ∑ n ∈ simplexSet M (k + 1), net.prob (k + 1) n :=
            (Finset.mul_sum _ _ _).symm
        _ = ((k + 1 : ℕ) : ℚ) := by
            rw [(gordon_newell_1967_product_form hM (k + 1) net).2.1, mul_one]
    have hden_eq : net.throughput (k + 1) *
          (∑ m : Fin M, net.visits m * mvaResponse net (net.meanQueue k) m) =
        ((k + 1 : ℕ) : ℚ) := by
      rw [← hsum_L, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hL_exact m]; ring
    have hden_ne : ∑ m : Fin M, net.visits m * mvaResponse net (net.meanQueue k) m ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hden_eq
      have hpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
      linarith
    have hX_step : (mvaRun net (k + 1)).1 = net.throughput (k + 1) := by
      have hfun : (mvaRun net k).2 = net.meanQueue k := funext ihL
      dsimp [mvaRun]
      rw [hfun, ← hden_eq, mul_div_cancel_right₀ _ hden_ne]
    refine ⟨hX_step, fun m => ?_, fun _ m => ?_⟩
    · have hfun : (mvaRun net k).2 = net.meanQueue k := funext ihL
      change (mvaRun net (k + 1)).1 * net.visits m * mvaResponse net (mvaRun net k).2 m =
        net.meanQueue (k + 1) m
      rw [hX_step, hfun, hL_exact m]
    · simp only [Nat.add_sub_cancel, ClosedNetwork.stationThroughput]
      rw [hL_exact m]; ring

/-! ## Section 4: Exact Rational Separation Witnesses (`G(3)=49/8`, `X(3)=34/49`, `IS` vs. Naive, `B₂=1`) -/

/-- Three-station single-server closed network (`e = [1, 1, 1]`, `μ = [2, 1, 1]`,
`ρ = [1/2, 1, 1]`) yielding `G(3) = 49/8` and `X(3) = 34/49`. -/
def gnThreeStationNet : ClosedNetwork 3 where
  routing := ![
    ![0, 1, 0],
    ![0, 0, 1],
    ![1, 0, 0]
  ]
  routing_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  routing_row_sum i := by
    fin_cases i <;> (dsimp; rw [Fin.sum_univ_three]; norm_num)
  visits := ![1, 1, 1]
  visits_pos i := by fin_cases i <;> norm_num
  visits_eq j := by
    fin_cases j <;> (dsimp; rw [Fin.sum_univ_three]; norm_num)
  rates := ![2, 1, 1]
  rates_pos i := by fin_cases i <;> norm_num
  discipline _ := .singleServer

/-- Exact `Buzen '73` & `MVA` rational witness: `G(2) = 17/4`, `G(3) = 49/8`, `X(3) = 34/49`. -/
theorem gn73_three_station_witness :
    buzenSingle gnThreeStationNet.load 3 3 = (49 / 8 : ℚ) ∧
    gnThreeStationNet.normConst 2 = (17 / 4 : ℚ) ∧
    gnThreeStationNet.normConst 3 = (49 / 8 : ℚ) ∧
    gnThreeStationNet.throughput 3 = (34 / 49 : ℚ) ∧
    (mvaRun gnThreeStationNet 3).1 = (34 / 49 : ℚ) := by
  have hload : gnThreeStationNet.load = ![(1 / 2 : ℚ), 1, 1] := by
    ext i; fin_cases i <;> norm_num [ClosedNetwork.load, gnThreeStationNet]
  let ρ : Fin 3 → ℚ := ![(1 / 2 : ℚ), 1, 1]
  have hρ0 : ρ ⟨0, by omega⟩ = 1 / 2 := rfl
  have hρ1 : ρ ⟨1, by omega⟩ = 1 := rfl
  have hρ2 : ρ ⟨2, by omega⟩ = 1 := rfl
  have h01 : buzenSingle ρ 0 1 = 1 := buzenSingle_zero_left ρ 1
  have h02 : buzenSingle ρ 0 2 = 1 := buzenSingle_zero_left ρ 2
  have h03 : buzenSingle ρ 0 3 = 1 := buzenSingle_zero_left ρ 3
  have h10 : buzenSingle ρ 1 0 = 0 := by rw [buzenSingle_zero_right]; norm_num
  have h20 : buzenSingle ρ 2 0 = 0 := by rw [buzenSingle_zero_right]; norm_num
  have h30 : buzenSingle ρ 3 0 = 0 := by rw [buzenSingle_zero_right]; norm_num
  have h11 : buzenSingle ρ 1 1 = 1 / 2 := by
    rw [buzenSingle_step ρ 0 0 (by omega), h10, h01, hρ0]; norm_num
  have h21 : buzenSingle ρ 2 1 = 1 / 4 := by
    rw [buzenSingle_step ρ 1 0 (by omega), h20, h11, hρ0]; norm_num
  have h31 : buzenSingle ρ 3 1 = 1 / 8 := by
    rw [buzenSingle_step ρ 2 0 (by omega), h30, h21, hρ0]; norm_num
  have h12 : buzenSingle ρ 1 2 = 3 / 2 := by
    rw [buzenSingle_step ρ 0 1 (by omega), h11, h02, hρ1]; norm_num
  have h22 : buzenSingle ρ 2 2 = 7 / 4 := by
    rw [buzenSingle_step ρ 1 1 (by omega), h21, h12, hρ1]; norm_num
  have h32 : buzenSingle ρ 3 2 = 15 / 8 := by
    rw [buzenSingle_step ρ 2 1 (by omega), h31, h22, hρ1]; norm_num
  have h13 : buzenSingle ρ 1 3 = 5 / 2 := by
    rw [buzenSingle_step ρ 0 2 (by omega), h12, h03, hρ2]; norm_num
  have h23 : buzenSingle ρ 2 3 = 17 / 4 := by
    rw [buzenSingle_step ρ 1 2 (by omega), h22, h13, hρ2]; norm_num
  have h33 : buzenSingle ρ 3 3 = 49 / 8 := by
    rw [buzenSingle_step ρ 2 2 (by omega), h32, h23, hρ2]; norm_num
  have hb3 : buzenSingle gnThreeStationNet.load 3 3 = (49 / 8 : ℚ) := by rw [hload]; exact h33
  have hb2 : buzenSingle gnThreeStationNet.load 2 3 = (17 / 4 : ℚ) := by rw [hload]; exact h23
  have hG3 : gnThreeStationNet.normConst 3 = (49 / 8 : ℚ) :=
    ((buzen_1973_convolution_eq_normConst gnThreeStationNet 3).2 fun _ => rfl).symm.trans hb3
  have hG2 : gnThreeStationNet.normConst 2 = (17 / 4 : ℚ) :=
    ((buzen_1973_convolution_eq_normConst gnThreeStationNet 2).2 fun _ => rfl).symm.trans hb2
  have hX3 : gnThreeStationNet.throughput 3 = (34 / 49 : ℚ) := by
    rw [ClosedNetwork.throughput]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show 3 - 1 = 2 from rfl, hG2, hG3]
    norm_num
  have hmva : (mvaRun gnThreeStationNet 3).1 = (34 / 49 : ℚ) :=
    (mva_1980_equivalence_with_gordon_newell (by decide) gnThreeStationNet 3).1.trans hX3
  exact ⟨hb3, hG2, hG3, hX3, hmva⟩

/-- Two-station mixed closed network (`St1 = singleServer (PS)`, `μ_1 = 2`;
`St2 = infiniteServer (IS)`, `μ_2 = 1`; `e = [1, 1]`) separating exact type-branched `MVA`
from naive single-server `MVA` at `N = 2`. -/
def isDelaySepNet : ClosedNetwork 2 where
  routing := ![
    ![0, 1],
    ![1, 0]
  ]
  routing_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  routing_row_sum i := by fin_cases i <;> (dsimp; rw [Fin.sum_univ_two]; norm_num)
  visits := ![1, 1]
  visits_pos i := by fin_cases i <;> norm_num
  visits_eq j := by fin_cases j <;> (dsimp; rw [Fin.sum_univ_two]; norm_num)
  rates := ![2, 1]
  rates_pos i := by fin_cases i <;> norm_num
  discipline i := if i = 0 then .singleServer else .infiniteServer

private lemma mvaRun_succ_fst {M : ℕ} (net : ClosedNetwork M) (k : ℕ) :
    (mvaRun net (k + 1)).1 =
      ((k + 1 : ℕ) : ℚ) / (∑ m : Fin M, net.visits m * mvaResponse net (mvaRun net k).2 m) := rfl

private lemma mvaRun_succ_snd {M : ℕ} (net : ClosedNetwork M) (k : ℕ) (m : Fin M) :
    (mvaRun net (k + 1)).2 m =
      (mvaRun net (k + 1)).1 * net.visits m * mvaResponse net (mvaRun net k).2 m := rfl

/-- Naive (erroneous) `MVA` recursion treating all stations as single-server nodes (`(1 + L) / μ`
even at `infiniteServer` delay stations). -/
def mvaNaiveAllSingle {M : ℕ} (net : ClosedNetwork M) : ℕ → ℚ × (Fin M → ℚ)
  | 0 => (0, fun _ => 0)
  | k + 1 =>
    let L_prev := (mvaNaiveAllSingle net k).2
    let W := fun m => (1 + L_prev m) / net.rates m
    let X_next := ((k + 1 : ℕ) : ℚ) / (∑ m : Fin M, net.visits m * W m)
    (X_next, fun m => X_next * net.visits m * W m)

private lemma mvaNaive_succ_fst {M : ℕ} (net : ClosedNetwork M) (k : ℕ) :
    (mvaNaiveAllSingle net (k + 1)).1 =
      ((k + 1 : ℕ) : ℚ) /
        (∑ m : Fin M, net.visits m * ((1 + (mvaNaiveAllSingle net k).2 m) / net.rates m)) := rfl

private lemma mvaNaive_succ_snd {M : ℕ} (net : ClosedNetwork M) (k : ℕ) (m : Fin M) :
    (mvaNaiveAllSingle net (k + 1)).2 m =
      (mvaNaiveAllSingle net (k + 1)).1 * net.visits m *
        ((1 + (mvaNaiveAllSingle net k).2 m) / net.rates m) := rfl

/-- Exact `IS` Delay vs. Naive Single-Server `MVA` Separation Witness: at `N = 2`, exact
type-branched `MVA` (matching `Gordon–Newell` product-form marginals) yields `L = [4/5, 6/5]`
whereas naive single-server `MVA` yields `[4/7, 10/7]`. -/
theorem mva_is_delay_vs_naive_witness :
    isDelaySepNet.meanQueue 2 0 = (4 / 5 : ℚ) ∧
    isDelaySepNet.meanQueue 2 1 = (6 / 5 : ℚ) ∧
    (mvaRun isDelaySepNet 2).2 0 = (4 / 5 : ℚ) ∧
    (mvaRun isDelaySepNet 2).2 1 = (6 / 5 : ℚ) ∧
    (mvaNaiveAllSingle isDelaySepNet 2).2 0 = (4 / 7 : ℚ) ∧
    (mvaNaiveAllSingle isDelaySepNet 2).2 1 = (10 / 7 : ℚ) ∧
    ((mvaRun isDelaySepNet 2).2 0 ≠ (mvaNaiveAllSingle isDelaySepNet 2).2 0) := by
  have hmva_calc : (mvaRun isDelaySepNet 2).2 0 = (4 / 5 : ℚ) ∧
      (mvaRun isDelaySepNet 2).2 1 = (6 / 5 : ℚ) := by
    have h0 : (mvaRun isDelaySepNet 0).2 = fun _ => (0 : ℚ) := rfl
    have hw0 : mvaResponse isDelaySepNet (mvaRun isDelaySepNet 0).2 0 = (1 / 2 : ℚ) := by
      rw [h0]; norm_num [mvaResponse, isDelaySepNet]
    have hw1 : mvaResponse isDelaySepNet (mvaRun isDelaySepNet 0).2 1 = (1 : ℚ) := by
      rw [h0]; norm_num [mvaResponse, isDelaySepNet]
    have hX1 : (mvaRun isDelaySepNet 1).1 = (2 / 3 : ℚ) := by
      rw [mvaRun_succ_fst, Fin.sum_univ_two, hw0, hw1]; norm_num [isDelaySepNet]
    have hL1_0 : (mvaRun isDelaySepNet 1).2 0 = (1 / 3 : ℚ) := by
      rw [mvaRun_succ_snd, hX1, hw0]; norm_num [isDelaySepNet]
    have hL1_1 : (mvaRun isDelaySepNet 1).2 1 = (2 / 3 : ℚ) := by
      rw [mvaRun_succ_snd, hX1, hw1]; norm_num [isDelaySepNet]
    have hw2_0 : mvaResponse isDelaySepNet (mvaRun isDelaySepNet 1).2 0 = (2 / 3 : ℚ) := by
      have hd0 : isDelaySepNet.discipline 0 = .singleServer := by decide
      rw [mvaResponse, hd0, hL1_0]; norm_num [isDelaySepNet]
    have hw2_1 : mvaResponse isDelaySepNet (mvaRun isDelaySepNet 1).2 1 = (1 : ℚ) := by
      have hd1 : isDelaySepNet.discipline 1 = .infiniteServer := by decide
      rw [mvaResponse, hd1]; norm_num [isDelaySepNet]
    have hX2 : (mvaRun isDelaySepNet 2).1 = (6 / 5 : ℚ) := by
      rw [mvaRun_succ_fst, Fin.sum_univ_two, hw2_0, hw2_1]; norm_num [isDelaySepNet]
    exact ⟨by rw [mvaRun_succ_snd, hX2, hw2_0]; norm_num [isDelaySepNet],
      by rw [mvaRun_succ_snd, hX2, hw2_1]; norm_num [isDelaySepNet]⟩
  have hnaive_calc : (mvaNaiveAllSingle isDelaySepNet 2).2 0 = (4 / 7 : ℚ) ∧
      (mvaNaiveAllSingle isDelaySepNet 2).2 1 = (10 / 7 : ℚ) := by
    have hn0 : (mvaNaiveAllSingle isDelaySepNet 0).2 = fun _ => (0 : ℚ) := rfl
    have hnX1 : (mvaNaiveAllSingle isDelaySepNet 1).1 = (2 / 3 : ℚ) := by
      rw [mvaNaive_succ_fst, Fin.sum_univ_two, hn0]; norm_num [isDelaySepNet]
    have hL1_0 : (mvaNaiveAllSingle isDelaySepNet 1).2 0 = (1 / 3 : ℚ) := by
      rw [mvaNaive_succ_snd, hnX1, hn0]; norm_num [isDelaySepNet]
    have hL1_1 : (mvaNaiveAllSingle isDelaySepNet 1).2 1 = (2 / 3 : ℚ) := by
      rw [mvaNaive_succ_snd, hnX1, hn0]; norm_num [isDelaySepNet]
    have hnX2 : (mvaNaiveAllSingle isDelaySepNet 2).1 = (6 / 7 : ℚ) := by
      rw [mvaNaive_succ_fst, Fin.sum_univ_two, hL1_0, hL1_1]; norm_num [isDelaySepNet]
    exact ⟨by rw [mvaNaive_succ_snd, hnX2, hL1_0]; norm_num [isDelaySepNet],
      by rw [mvaNaive_succ_snd, hnX2, hL1_1]; norm_num [isDelaySepNet]⟩
  have heq := (mva_1980_equivalence_with_gordon_newell (by decide) isDelaySepNet 2).2.1
  refine ⟨(heq 0).symm.trans hmva_calc.1, (heq 1).symm.trans hmva_calc.2,
    hmva_calc.1, hmva_calc.2, hnaive_calc.1, hnaive_calc.2, by rw [hmva_calc.1, hnaive_calc.1]; norm_num⟩

/-- Symmetric `2`-station closed single-server network (`μ = [1, 1]`, `e = [1, 1]`) serving as the
unblocked `Gordon–Newell` baseline (`X(3) = 3/4`) against finite-buffer blocking (`2/3`). -/
def unblockedTwoSymNet : ClosedNetwork 2 where
  routing := ![
    ![0, 1],
    ![1, 0]
  ]
  routing_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  routing_row_sum i := by fin_cases i <;> (dsimp; rw [Fin.sum_univ_two]; norm_num)
  visits := ![1, 1]
  visits_pos i := by fin_cases i <;> norm_num
  visits_eq j := by fin_cases j <;> (dsimp; rw [Fin.sum_univ_two]; norm_num)
  rates := ![1, 1]
  rates_pos i := by fin_cases i <;> norm_num
  discipline _ := .singleServer

/-- Generator matrix for the `N = 3`, `B_2 = 1` finite-buffer `2`-station tandem under
Blocking-After-Service (`BAS`): state `0` = `(3, 0)`, state `1` = `(2, 1)`, state `2` = `(b, 1)`. -/
def basBlockGen : Fin 3 → Fin 3 → ℚ :=
  ![
    ![-1, 1, 0],
    ![1, -2, 1],
    ![0, 1, -1]
  ]

/-- Finite-Buffer `B_2 = 1` Blocking Failure of Closed Product-Form (`2/3 ≠ 3/4`): with `M = 2`,
`N = 3`, `μ = [1, 1]`, the unblocked `Gordon–Newell` network has throughput `3/4`, whereas imposing
capacity `B_2 = 1` (Blocking-After-Service `CTMC` on `{(3,0), (2,1), (b,1)}`) yields unique
stationary law `π = [1/3, 1/3, 1/3]` and blocked throughput `2/3 ≠ 3/4`. -/
theorem finite_buffer_b2_eq_1_blocking_failure :
    let π_bas : Fin 3 → ℚ := ![1 / 3, 1 / 3, 1 / 3]
    (∑ s : Fin 3, π_bas s = 1) ∧
    (∀ t : Fin 3, ∑ s : Fin 3, π_bas s * basBlockGen s t = 0) ∧
    ((π_bas 0 + π_bas 1) * 1 = (2 / 3 : ℚ)) ∧
    (unblockedTwoSymNet.throughput 3 = (3 / 4 : ℚ)) ∧
    ((π_bas 0 + π_bas 1) * 1 ≠ unblockedTwoSymNet.throughput 3) := by
  intro π_bas
  have hsum : ∑ s : Fin 3, π_bas s = 1 := by
    rw [Fin.sum_univ_three]; norm_num [π_bas]
  have hbal : ∀ t : Fin 3, ∑ s : Fin 3, π_bas s * basBlockGen s t = 0 := by
    intro t; fin_cases t <;> (dsimp; rw [Fin.sum_univ_three]; norm_num [π_bas, basBlockGen])
  have hblk : (π_bas 0 + π_bas 1) * 1 = (2 / 3 : ℚ) := by norm_num [π_bas]
  have hload : unblockedTwoSymNet.load = ![(1 : ℚ), 1] := by
    ext i; fin_cases i <;> norm_num [ClosedNetwork.load, unblockedTwoSymNet]
  let ρ : Fin 2 → ℚ := ![(1 : ℚ), 1]
  have hρ0 : ρ ⟨0, by omega⟩ = 1 := rfl
  have hρ1 : ρ ⟨1, by omega⟩ = 1 := rfl
  have h01 : buzenSingle ρ 0 1 = 1 := buzenSingle_zero_left ρ 1
  have h02 : buzenSingle ρ 0 2 = 1 := buzenSingle_zero_left ρ 2
  have h10 : buzenSingle ρ 1 0 = 0 := by rw [buzenSingle_zero_right]; norm_num
  have h20 : buzenSingle ρ 2 0 = 0 := by rw [buzenSingle_zero_right]; norm_num
  have h30 : buzenSingle ρ 3 0 = 0 := by rw [buzenSingle_zero_right]; norm_num
  have h11 : buzenSingle ρ 1 1 = 1 := by
    rw [buzenSingle_step ρ 0 0 (by omega), h10, h01, hρ0]; norm_num
  have h21 : buzenSingle ρ 2 1 = 1 := by
    rw [buzenSingle_step ρ 1 0 (by omega), h20, h11, hρ0]; norm_num
  have h31 : buzenSingle ρ 3 1 = 1 := by
    rw [buzenSingle_step ρ 2 0 (by omega), h30, h21, hρ0]; norm_num
  have h12 : buzenSingle ρ 1 2 = 2 := by
    rw [buzenSingle_step ρ 0 1 (by omega), h11, h02, hρ1]; norm_num
  have h22 : buzenSingle ρ 2 2 = 3 := by
    rw [buzenSingle_step ρ 1 1 (by omega), h21, h12, hρ1]; norm_num
  have h32 : buzenSingle ρ 3 2 = 4 := by
    rw [buzenSingle_step ρ 2 1 (by omega), h31, h22, hρ1]; norm_num
  have hb3 : buzenSingle unblockedTwoSymNet.load 3 2 = (4 : ℚ) := by rw [hload]; exact h32
  have hb2 : buzenSingle unblockedTwoSymNet.load 2 2 = (3 : ℚ) := by rw [hload]; exact h22
  have hG3 : unblockedTwoSymNet.normConst 3 = 4 :=
    ((buzen_1973_convolution_eq_normConst unblockedTwoSymNet 3).2 fun _ => rfl).symm.trans hb3
  have hG2 : unblockedTwoSymNet.normConst 2 = 3 :=
    ((buzen_1973_convolution_eq_normConst unblockedTwoSymNet 2).2 fun _ => rfl).symm.trans hb2
  have hX3 : unblockedTwoSymNet.throughput 3 = (3 / 4 : ℚ) := by
    rw [ClosedNetwork.throughput]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show 3 - 1 = 2 from rfl, hG2, hG3]
  refine ⟨hsum, hbal, hblk, hX3, by rw [hblk, hX3]; norm_num⟩

end PNP.GordonNewellBuzenMVAConvolutionCore
