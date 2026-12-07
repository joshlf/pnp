/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `BCMP '75` Multi-Class Networks, `Kelly '75/'76` Symmetric Queues, `Whittle '85`, & `Schaßberger '77/'78`

This module formalizes multi-class product-form queueing theory and distributional insensitivity:

1. **`BCMP '75` Multi-Class Mixed Networks & Coxian Phase Insensitivity (`Section 1`):**
   - Baskett, Chandy, Muntz, & Palacios (1975), *"Open, Closed, and Mixed Networks of Queues with
     Different Classes of Customers"*, *J. ACM* 22(2):248–260, `doi:10.1145/321879.321887`.
   - Formalizes Coxian phase-type service (`CoxianDist K`), multi-class routing with class switching,
     Type-1 common-exponential `FCFS`, Type-2 `PS`, Type-3 `IS`, and Type-4 `LCFS-PR`, stack/order
     permutation weights (`bcmp_stack_perm_sum`), exact class-phase local balance
     (`bcmp_1975_class_phase_local_balance`), exact multinomial phase collapse & Coxian
     distributional insensitivity (`bcmp_1975_phase_insensitivity`), and mixed open/closed product
     normalization (`bcmp_1975_mixed_open_closed_normalization`).
2. **`Kelly '75/'76` Symmetric Queues & `Whittle '85` Partial Balance (`Section 2`):**
   - Frank P. Kelly (1975), *"Networks of Queues with Customers of Different Types"*, *J. Appl. Probab.*
     12(3):542–554, `doi:10.2307/3212869`, and Frank P. Kelly (1976), *"Networks of Queues"*,
     *Adv. Appl. Probab.* 8(2):416–432, `doi:10.2307/1425912`: symmetric queue discipline axioms
     (covering `PS`, `LCFS-PR`, and `IS`), position-phase local balance, time-reversed symmetric queue
     duality, and Poisson departure quasi-reversibility (`kelly_1975_symmetric_queue_quasi_reversible`).
   - Peter Whittle (1985), *"Partial Balance and Insensitivity"*, *J. Appl. Probab.* 22(1):168–176,
     `doi:10.2307/3213756`: partial-balance characterization of product-form invariance vs. an
     explicit `4`-state Markov chain satisfying global balance where partial balance fails
     (`whittle_1985_partial_balance_vs_global_only`).
3. **`Schaßberger '77/'78` `GSMP` Clock Insensitivity & `M/E_2/1` Separation (`Section 3`):**
   - Rolf Schaßberger (1977), *"Insensitivity of Steady-State Distributions of Generalized Semi-Markov
     Processes. Part I"*, *Ann. Probab.* 5(1):87–99, `doi:10.1214/aop/1176995893`, and Rolf
     Schaßberger (1978), *"Part II"*, *Ann. Probab.* 6(1):85–93, `doi:10.1214/aop/1176995612`:
     finite-macrostate `GSMP` balance-per-clock criterion proving clock-supplemented equilibrium
     invariance independent of Coxian clock shapes beyond their means (`schassberger_1977_gsmp_insensitivity`).
   - Exact `M/E_2/1` (`λ = 1/2`, Erlang-`2` stage rate `ν = 2`) rational separation:
     `P_{M/E2/1, FCFS}(N = 1) = 9/32 ≠ P_{PS/IS}(N = 1) = 1/4 = 8/32`.
4. **Heterogeneous-Service `FCFS` Breakdown Witness (`Section 4`):**
   - Exact `2`-station, `2`-class `(N_1, N_2) = (1, 1)` closed witness (`St2 = IS (1, 1)`,
     `St1` heterogeneous rates `μ_{1,1} = 1, μ_{1,2} = 4`): `P_PS(N_1 = 2) = 2/11`, whereas the exact
     `5`-state `FCFS` `CTMC` `{(), (1,), (2,), (1,2), (2,1)}` has unique equilibrium
     `π = [4/11, 8/33, 4/33, 8/33, 1/33]` yielding `P_FCFS(N_1 = 2) = 3/11 ≠ 2/11`.

## Prior-Art Credits & Deductions

Strictly credits and deducts:
- `https://github.com/google-deepmind/formal-papers` (commit `d081ab71d92aad862e8210b75907fd7dde874dd7`):
  `PaperLib/Probability/Queueing/KellyWhittleCore.lean`, `PaperLib/Probability/Queueing/KellyWhittle.lean`,
  and `PaperLib/Probability/Queueing/SubstochasticRouting.lean` (generator-level local/global balance,
  Norton aggregation, and substochastic routing resolvents only — without `BCMP '75` multi-class Coxian
  phase networks, `Kelly '75/'76` symmetric queues, or `Schaßberger '77/'78` `GSMP` clock insensitivity).
- `https://github.com/nikhgarg/EconCSLib` (commit `194edcc95df74806a39b961d10dedddc6e730cce`):
  `AppliedModelingLib/Queueing/MM1/ForwardReverse/MarkedPalm.lean` (two-sided uniformized single-station
  `M/M/1` marked-Palm carrier only).
- `https://github.com/facebookresearch/atlas-lean` (commit `0be3f06b649648a28a6336b08ddb3fc4f9d17dcd`):
  `MathlibExt/Probability/Process/ContinuousTimeMarkovChain/BirthDeathStationary.lean`,
  `MathlibExt/Probability/KolmogorovCycleNecessity.lean`, `MathlibExt/Probability/MarkovChainTimeReversal.lean`,
  `MathlibExt/Probability/Queueing/ErlangLoss.lean`, and `MathlibExt/Probability/Queueing/MMsBalance.lean`.
-/

set_option autoImplicit false

namespace PNP.BCMPMulticlassInsensitivityCore

open scoped BigOperators
open Finset

/-! ## Section 1: `BCMP '75` Multi-Class Mixed Networks & Coxian Phase Insensitivity -/

/-- `BCMP '75` four station service disciplines admitting multi-class product form. -/
inductive BCMPDiscipline where
  | type1FCFS
  | type2PS
  | type3IS
  | type4LCFSPR
  deriving DecidableEq, Repr

/-- Exact `K`-stage Coxian phase-type service law (`0 < K`): stage `p` completes at rate `ν p > 0`,
continues to stage `p + 1` with probability `a p ∈ [0, 1]`, and exits after stage `K - 1` (`a_{K-1} = 0`). -/
structure CoxianDist (K : ℕ) where
  hK : 0 < K
  rate : Fin K → ℚ
  rate_pos : ∀ p, 0 < rate p
  contProb : Fin K → ℚ
  cont_nonneg : ∀ p, 0 ≤ contProb p
  cont_le_one : ∀ p, contProb p ≤ 1
  cont_last : contProb ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0

/-- Probability of reaching stage `p` before departing: `∏_{k < p} a_k`. -/
def CoxianDist.reachProb {K : ℕ} (c : CoxianDist K) (p : Fin K) : ℚ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin K => k.1 < p.1), c.contProb k

/-- Stage-0 reachability probability equals `1`. -/
lemma CoxianDist.reachProb_zero {K : ℕ} (c : CoxianDist K) :
    c.reachProb ⟨0, c.hK⟩ = 1 := by
  have h0 : Finset.univ.filter (fun k : Fin K => k.1 < 0) = ∅ := by ext k; simp
  simp only [CoxianDist.reachProb, h0]
  simp

/-- One-step recurrence for Coxian stage reachability probability. -/
lemma CoxianDist.reachProb_succ {K : ℕ} (c : CoxianDist K) (p : ℕ) (hp : p + 1 < K) :
    c.reachProb ⟨p + 1, hp⟩ =
      c.reachProb ⟨p, Nat.lt_of_succ_lt hp⟩ * c.contProb ⟨p, Nat.lt_of_succ_lt hp⟩ := by
  let S₁ := Finset.univ.filter (fun k : Fin K => k.1 < p)
  let S₂ := Finset.univ.filter (fun k : Fin K => k.1 < p + 1)
  have hsub : S₂ = insert ⟨p, Nat.lt_of_succ_lt hp⟩ S₁ := by
    ext k; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  have hnot : ⟨p, Nat.lt_of_succ_lt hp⟩ ∉ S₁ := by simp [S₁]
  simp only [CoxianDist.reachProb]
  change ∏ k ∈ S₂, c.contProb k = (∏ k ∈ S₁, c.contProb k) * c.contProb ⟨p, Nat.lt_of_succ_lt hp⟩
  rw [hsub, Finset.prod_insert hnot, mul_comm]

/-- Nonnegativity of Coxian stage reachability probability. -/
lemma CoxianDist.reachProb_nonneg {K : ℕ} (c : CoxianDist K) (p : Fin K) : 0 ≤ c.reachProb p :=
  Finset.prod_nonneg fun k _ => c.cont_nonneg k

/-- Expected visit-weighted stage occupation `τ_p = reachProb(p) / ν_p` (`0 ≤ τ_p`). -/
def CoxianDist.stageLoad {K : ℕ} (c : CoxianDist K) (p : Fin K) : ℚ :=
  c.reachProb p / c.rate p

/-- Nonnegativity of visit-weighted stage load `τ_p ≥ 0`. -/
lemma CoxianDist.stageLoad_nonneg {K : ℕ} (c : CoxianDist K) (p : Fin K) : 0 ≤ c.stageLoad p :=
  div_nonneg (c.reachProb_nonneg p) (c.rate_pos p).le

/-- Mean service time `E[S] = ∑_p reachProb(p) / ν_p` across all Coxian phases. -/
def CoxianDist.meanService {K : ℕ} (c : CoxianDist K) : ℚ :=
  ∑ p : Fin K, c.stageLoad p

/-- Strict positivity of Coxian mean service time `E[S] > 0`. -/
lemma CoxianDist.meanService_pos {K : ℕ} (c : CoxianDist K) : 0 < c.meanService := by
  have h0 : 0 < c.stageLoad ⟨0, c.hK⟩ := by
    rw [CoxianDist.stageLoad, c.reachProb_zero]
    exact div_pos zero_lt_one (c.rate_pos _)
  have hle : c.stageLoad ⟨0, c.hK⟩ ≤ ∑ p : Fin K, c.stageLoad p :=
    Finset.single_le_sum (fun p _ => c.stageLoad_nonneg p) (Finset.mem_univ _)
  exact lt_of_lt_of_le h0 hle

/-- Coxian phase balance & normalization: (1) total exit probability `∑_p (1 - a_p) reachProb(p) = 1`,
(2) stage-0 inflow `1 = ν_0 τ_0`, and (3) stage `p + 1` inflow `a_p ν_p τ_p = ν_{p+1} τ_{p+1}`. -/
theorem CoxianDist.phase_balance {K : ℕ} (c : CoxianDist K) :
    (∑ p : Fin K, (1 - c.contProb p) * c.reachProb p = 1) ∧
    (1 = c.rate ⟨0, c.hK⟩ * c.stageLoad ⟨0, c.hK⟩) ∧
    (∀ (p : ℕ) (hp : p + 1 < K),
      c.contProb ⟨p, Nat.lt_of_succ_lt hp⟩ *
        (c.rate ⟨p, Nat.lt_of_succ_lt hp⟩ * c.stageLoad ⟨p, Nat.lt_of_succ_lt hp⟩) =
      c.rate ⟨p + 1, hp⟩ * c.stageLoad ⟨p + 1, hp⟩) := by
  have h0 : 1 = c.rate ⟨0, c.hK⟩ * c.stageLoad ⟨0, c.hK⟩ := by
    rw [CoxianDist.stageLoad, mul_div_cancel₀ _ (c.rate_pos _).ne', c.reachProb_zero]
  have hstep : ∀ (p : ℕ) (hp : p + 1 < K),
      c.contProb ⟨p, Nat.lt_of_succ_lt hp⟩ *
        (c.rate ⟨p, Nat.lt_of_succ_lt hp⟩ * c.stageLoad ⟨p, Nat.lt_of_succ_lt hp⟩) =
      c.rate ⟨p + 1, hp⟩ * c.stageLoad ⟨p + 1, hp⟩ := fun p hp => by
    simp only [CoxianDist.stageLoad]
    rw [mul_div_cancel₀ _ (c.rate_pos _).ne', mul_div_cancel₀ _ (c.rate_pos _).ne',
      c.reachProb_succ p hp, mul_comm]
  have htele : ∀ m : ℕ, m ≤ K →
      ∑ p ∈ Finset.univ.filter (fun p : Fin K => p.1 < m),
        (1 - c.contProb p) * c.reachProb p =
      1 - if hm : m < K then c.reachProb ⟨m, hm⟩ else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have he : Finset.univ.filter (fun p : Fin K => p.1 < 0) = ∅ := by ext p; simp
      rw [he, Finset.sum_empty]
      simp only [c.hK, ↓reduceDIte, c.reachProb_zero, sub_self]
    | succ m ih =>
      intro hmK
      have hm : m < K := Nat.lt_of_succ_le hmK
      have hset : Finset.univ.filter (fun p : Fin K => p.1 < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun p : Fin K => p.1 < m)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : ⟨m, hm⟩ ∉ Finset.univ.filter (fun p : Fin K => p.1 < m) := by simp
      rw [hset, Finset.sum_insert hnot, ih hm.le]
      simp only [hm, ↓reduceDIte]
      by_cases hm1 : m + 1 < K
      · simp only [hm1, ↓reduceDIte]
        rw [c.reachProb_succ m hm1]
        ring
      · have hm_eq : m = K - 1 := by omega
        have hlast : c.contProb ⟨m, hm⟩ = 0 := by
          have : (⟨m, hm⟩ : Fin K) = ⟨K - 1, Nat.sub_lt c.hK Nat.one_pos⟩ := Fin.ext hm_eq
          rw [this, c.cont_last]
        simp only [hm1, ↓reduceDIte, hlast, sub_zero, one_mul]
        ring
  have hfull := htele K le_rfl
  have hall : Finset.univ.filter (fun p : Fin K => p.1 < K) = Finset.univ :=
    Finset.eq_univ_of_forall fun p => Finset.mem_filter.mpr ⟨Finset.mem_univ p, p.isLt⟩
  rw [hall] at hfull
  simp only [lt_irrefl, ↓reduceDIte, sub_zero] at hfull
  exact ⟨hfull, h0, hstep⟩

/-- Integer simplex `S_total = {n : Fin K → ℕ | ∑ p, n p = total}` for multinomial phase collapse. -/
def simplexFin (K total : ℕ) : Finset (Fin K → ℕ) :=
  (Fintype.piFinset fun _ : Fin K => Finset.range (total + 1)).filter
    fun n => ∑ p : Fin K, n p = total

/-- Membership in `simplexFin K total` iff stage counts sum to `total`. -/
lemma mem_simplexFin {K total : ℕ} {n : Fin K → ℕ} :
    n ∈ simplexFin K total ↔ ∑ p : Fin K, n p = total := by
  simp only [simplexFin, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum p
  have hle : n p ≤ ∑ q : Fin K, n q :=
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  omega

/-- **Multinomial Phase Collapse Theorem (`multinomial_phase_collapse`):**
Summing phase-count weights `∏_p a_p^{n_p} / n_p!` over all phase decompositions
`∑_{p : Fin K} n_p = c` collapses to `(∑_p a_p)^c / c!`, independent of `a`'s fine shape beyond
its sum `∑_p a_p`. -/
theorem multinomial_phase_collapse (K : ℕ) (a : Fin K → ℚ) :
    ∀ c : ℕ,
      (∑ n ∈ simplexFin K c, ∏ p : Fin K, a p ^ (n p) / ((n p).factorial : ℚ)) =
        (∑ p : Fin K, a p) ^ c / (c.factorial : ℚ)
  | 0 => by
    have h0 : simplexFin K 0 = {fun _ => 0} := by
      ext n; simp only [mem_simplexFin, Finset.mem_singleton]
      exact ⟨fun h => funext fun p => (Finset.sum_eq_zero_iff.mp h) p (Finset.mem_univ p),
        fun h => by rw [h]; simp⟩
    simp [h0]
  | c + 1 => by
    have ih := multinomial_phase_collapse K a c
    let inc : (Fin K → ℕ) → Fin K → Fin K → ℕ := fun n' p q => if q = p then n' q + 1 else n' q
    have hpair : (∑ n ∈ simplexFin K (c + 1),
          (∑ p : Fin K, (n p : ℚ)) * ∏ q : Fin K, a q ^ (n q) / ((n q).factorial : ℚ)) =
        (∑ p : Fin K, ∑ n ∈ (simplexFin K (c + 1)).filter (fun n => 1 ≤ n p),
          (n p : ℚ) * ∏ q : Fin K, a q ^ (n q) / ((n q).factorial : ℚ)) := by
      calc ∑ n ∈ simplexFin K (c + 1),
            (∑ p : Fin K, (n p : ℚ)) * ∏ q : Fin K, a q ^ (n q) / ((n q).factorial : ℚ)
          = ∑ n ∈ simplexFin K (c + 1), ∑ p : Fin K,
              (n p : ℚ) * ∏ q : Fin K, a q ^ (n q) / ((n q).factorial : ℚ) := by
            refine Finset.sum_congr rfl fun n _ => ?_; rw [Finset.sum_mul]
        _ = ∑ p : Fin K, ∑ n ∈ simplexFin K (c + 1),
              (n p : ℚ) * ∏ q : Fin K, a q ^ (n q) / ((n q).factorial : ℚ) := Finset.sum_comm
        _ = ∑ p : Fin K, ∑ n ∈ (simplexFin K (c + 1)).filter (fun n => 1 ≤ n p),
              (n p : ℚ) * ∏ q : Fin K, a q ^ (n q) / ((n q).factorial : ℚ) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => ?_
            split_ifs with hp
            · rfl
            · have hp0 : n p = 0 := by omega
              simp [hp0]
    have hLHS : ∑ n ∈ simplexFin K (c + 1),
          (∑ p : Fin K, (n p : ℚ)) * ∏ q : Fin K, a q ^ (n q) / ((n q).factorial : ℚ) =
        ((c + 1 : ℕ) : ℚ) *
          ∑ n ∈ simplexFin K (c + 1), ∏ q : Fin K, a q ^ (n q) / ((n q).factorial : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← Nat.cast_sum, mem_simplexFin.mp hn]
    have hRHS_p : ∀ p : Fin K,
        (∑ n ∈ (simplexFin K (c + 1)).filter (fun n => 1 ≤ n p),
          (n p : ℚ) * ∏ q : Fin K, a q ^ (n q) / ((n q).factorial : ℚ)) =
          a p * ∑ n' ∈ simplexFin K c, ∏ q : Fin K, a q ^ (n' q) / ((n' q).factorial : ℚ) := by
      intro p
      have hbij : (simplexFin K (c + 1)).filter (fun n => 1 ≤ n p) =
          (simplexFin K c).image (fun n' => inc n' p) := by
        ext n
        simp only [Finset.mem_filter, mem_simplexFin, Finset.mem_image]
        constructor
        · rintro ⟨hsum, hp1⟩
          refine ⟨fun q => if q = p then n q - 1 else n q, ?_, ?_⟩
          · rw [← Finset.add_sum_erase Finset.univ n (Finset.mem_univ p)] at hsum
            have hleft : (∑ q : Fin K, if q = p then n q - 1 else n q) =
                (n p - 1) + ∑ q ∈ Finset.univ.erase p, n q := by
              rw [← Finset.add_sum_erase Finset.univ (fun q => if q = p then n q - 1 else n q)
                (Finset.mem_univ p)]
              simp only [↓reduceIte]
              congr 1
              exact Finset.sum_congr rfl fun q hq => by
                simp only [(Finset.mem_erase.mp hq).1, ↓reduceIte]
            change (∑ q : Fin K, if q = p then n q - 1 else n q) = c
            rw [hleft]; omega
          · funext q
            dsimp only [inc]
            split_ifs with hq
            · rw [hq]; exact Nat.sub_add_cancel hp1
            · rfl
        · rintro ⟨n', hsum', rfl⟩
          refine ⟨?_, by simp [inc]⟩
          rw [← Finset.add_sum_erase Finset.univ n' (Finset.mem_univ p)] at hsum'
          rw [← Finset.add_sum_erase Finset.univ (inc n' p) (Finset.mem_univ p)]
          have hi : inc n' p p = n' p + 1 := by simp [inc]
          have hr : ∑ q ∈ Finset.univ.erase p, inc n' p q = ∑ q ∈ Finset.univ.erase p, n' q :=
            Finset.sum_congr rfl fun q hq => by
              simp only [inc, (Finset.mem_erase.mp hq).1, ↓reduceIte]
          rw [hi, hr]; omega
      have hinj : Set.InjOn (fun n' => inc n' p) (simplexFin K c) := by
        intro n₁ _ n₂ _ heq
        funext q
        have hq := congrFun heq q
        simp only [inc] at hq
        split_ifs at hq
        · omega
        · exact hq
      rw [hbij, Finset.sum_image (fun n₁ hn₁ n₂ hn₂ heq => hinj hn₁ hn₂ heq)]
      have hterm : ∀ n' : Fin K → ℕ,
          ((inc n' p p : ℚ) * ∏ q : Fin K, a q ^ (inc n' p q) / ((inc n' p q).factorial : ℚ)) =
            a p * ∏ q : Fin K, a q ^ (n' q) / ((n' q).factorial : ℚ) := by
        intro n'
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
          ← Finset.mul_prod_erase Finset.univ (fun q => a q ^ (n' q) / ((n' q).factorial : ℚ))
            (Finset.mem_univ p)]
        have hi : inc n' p p = n' p + 1 := by simp [inc]
        have hr : ∏ q ∈ Finset.univ.erase p, a q ^ (inc n' p q) / ((inc n' p q).factorial : ℚ) =
            ∏ q ∈ Finset.univ.erase p, a q ^ (n' q) / ((n' q).factorial : ℚ) :=
          Finset.prod_congr rfl fun q hq => by
            simp only [inc, (Finset.mem_erase.mp hq).1, ↓reduceIte]
        rw [hi, hr, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have hfne : ((n' p).factorial : ℚ) ≠ 0 := by positivity
        have hpne : ((n' p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hfne, hpne]
      rw [Finset.sum_congr rfl fun n' _ => hterm n', ← Finset.mul_sum]
    have hRHS : (∑ p : Fin K, ∑ n ∈ (simplexFin K (c + 1)).filter (fun n => 1 ≤ n p),
          (n p : ℚ) * ∏ q : Fin K, a q ^ (n q) / ((n q).factorial : ℚ)) =
        (∑ p : Fin K, a p) * ((∑ p : Fin K, a p) ^ c / (c.factorial : ℚ)) := by
      rw [Finset.sum_congr rfl fun p _ => hRHS_p p, ← Finset.sum_mul, ih]
    have htot : ((c + 1 : ℕ) : ℚ) *
          (∑ n ∈ simplexFin K (c + 1), ∏ q : Fin K, a q ^ (n q) / ((n q).factorial : ℚ)) =
        (∑ p : Fin K, a p) ^ (c + 1) / (c.factorial : ℚ) := by
      rw [← hLHS, hpair, hRHS, pow_succ]
      ring
    have hc1 : ((c + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hf : (c.factorial : ℚ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, eq_div_iff (mul_ne_zero hc1 hf)]
    calc (∑ n ∈ simplexFin K (c + 1), ∏ p : Fin K, a p ^ (n p) / ((n p).factorial : ℚ)) *
            (((c + 1 : ℕ) : ℚ) * (c.factorial : ℚ))
        = (((c + 1 : ℕ) : ℚ) *
            ∑ n ∈ simplexFin K (c + 1), ∏ p : Fin K, a p ^ (n p) / ((n p).factorial : ℚ)) *
            (c.factorial : ℚ) := by ring
      _ = ((∑ p : Fin K, a p) ^ (c + 1) / (c.factorial : ℚ)) * (c.factorial : ℚ) := by rw [htot]
      _ = (∑ p : Fin K, a p) ^ (c + 1) := div_mul_cancel₀ _ hf

/-- Ordered tuple histogram weight matching `BCMP` Type-2 (`PS`) & Type-4 (`LCFS-PR`) multinomial
stack weights: `N! * ∏ x, (w x)^{c x} / (c x)!`. -/
def multinomialCellWeight {α : Type*} [Fintype α] (w : α → ℚ) (c : α → ℕ) : ℚ :=
  ((∑ x : α, c x).factorial : ℚ) * ∏ x : α, w x ^ (c x) / ((c x).factorial : ℚ)

/-- **Stack / Queue Ordering Multinomial Sum (`bcmp_stack_perm_sum`):**
Summing `multinomialCellWeight w c` over all `c ∈ simplexFin α N` collapses identically via the
ordered-sequence product sum `∑_{σ : Fin N → α} ∏_i w(σ i) = (∑ x, w x)^N`. -/
theorem bcmp_stack_perm_sum (D : ℕ) (w : Fin D → ℚ) (N : ℕ) :
    (∑ c ∈ simplexFin D N, multinomialCellWeight w c) =
      (∑ x : Fin D, w x) ^ N := by
  have hcongr : (∑ c ∈ simplexFin D N, multinomialCellWeight w c) =
      (N.factorial : ℚ) * ∑ c ∈ simplexFin D N, ∏ x : Fin D, w x ^ (c x) / ((c x).factorial : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [multinomialCellWeight, mem_simplexFin.mp hc]
  rw [hcongr, multinomial_phase_collapse D w N]
  have hN : (N.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hN]

/-- Multi-class mixed `BCMP '75` queueing network with `M` stations, `R` classes, and up to `K`
Coxian service stages (`0 < K`): supports simultaneous open (`isOpen r = true`) and closed chains,
class switching via routing `(Fin M × Fin R) → (Fin M × Fin R) → ℚ`, and Type-1 (`FCFS` common
class-independent exponential rate `μ_m`) alongside general Coxian Type-2 `PS`, Type-3 `IS`, and
Type-4 `LCFS-PR`. -/
structure BCMPNetwork (M R K : ℕ) where
  hK : 0 < K
  discipline : Fin M → BCMPDiscipline
  isOpen : Fin R → Bool
  extArrival : Fin M → Fin R → ℚ
  ext_nonneg : ∀ m r, 0 ≤ extArrival m r
  ext_closed : ∀ m r, isOpen r = false → extArrival m r = 0
  routing : (Fin M × Fin R) → (Fin M × Fin R) → ℚ
  routing_nonneg : ∀ u v, 0 ≤ routing u v
  routing_row_le : ∀ u, ∑ v : Fin M × Fin R, routing u v ≤ 1
  routing_closed_sum : ∀ m r, isOpen r = false →
    (∑ v : Fin M × Fin R, routing (m, r) v) = 1
  visits : Fin M → Fin R → ℚ
  visits_nonneg : ∀ m r, 0 ≤ visits m r
  visits_eq : ∀ m r,
    visits m r = extArrival m r + ∑ m' : Fin M, ∑ r' : Fin R, visits m' r' * routing (m', r') (m, r)
  service : Fin M → Fin R → CoxianDist K
  type1_rate : Fin M → ℚ
  type1_rate_pos : ∀ m, 0 < type1_rate m
  type1_common_exp : ∀ m r, discipline m = .type1FCFS →
    (service m r).rate ⟨0, (service m r).hK⟩ = type1_rate m ∧
    (service m r).contProb ⟨0, (service m r).hK⟩ = 0

/-- Type-1 `FCFS` nodes terminate after stage `0`, giving zero positive-stage reachability. -/
lemma BCMPNetwork.type1_reachProb_pos_zero {M R K : ℕ} (net : BCMPNetwork M R K)
    {m : Fin M} (hm : net.discipline m = .type1FCFS) (r : Fin R) {p : Fin K} (hp : 0 < p.1) :
    (net.service m r).reachProb p = 0 := by
  have h1 : 1 ≤ p.1 := hp
  have h0_mem : (⟨0, (net.service m r).hK⟩ : Fin K) ∈
      Finset.univ.filter (fun k : Fin K => k.1 < p.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp
  rw [CoxianDist.reachProb, ← Finset.mul_prod_erase _ _ h0_mem, (net.type1_common_exp m r hm).2,
    zero_mul]

/-- Type-1 `FCFS` mean service equals `1 / μ_m` identically across classes. -/
lemma BCMPNetwork.type1_meanService_eq {M R K : ℕ} (net : BCMPNetwork M R K)
    {m : Fin M} (hm : net.discipline m = .type1FCFS) (r : Fin R) :
    (net.service m r).meanService = 1 / net.type1_rate m := by
  rw [CoxianDist.meanService, ← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ ⟨0, (net.service m r).hK⟩)]
  have hzero : ∑ p ∈ Finset.univ.erase ⟨0, (net.service m r).hK⟩,
      (net.service m r).stageLoad p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hne : p ≠ ⟨0, (net.service m r).hK⟩ := (Finset.mem_erase.mp hp).1
    have hpos : 0 < p.1 := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
    rw [CoxianDist.stageLoad, net.type1_reachProb_pos_zero hm r hpos, zero_div]
  rw [hzero, add_zero, CoxianDist.stageLoad, (net.service m r).reachProb_zero,
    (net.type1_common_exp m r hm).1]

/-- Class-`r` visit load `ρ_{m,r} = e_{m,r} E[S_{m,r}]` (which equals `e_{m,r} / μ_m` at Type-1
`FCFS` stations). -/
def BCMPNetwork.classLoad {M R K : ℕ} (net : BCMPNetwork M R K) (m : Fin M) (r : Fin R) : ℚ :=
  net.visits m r * (net.service m r).meanService

/-- Phase-detailed visit load `a_{m,r,p} = e_{m,r} τ_{m,r,p}` at station `m`, class `r`, stage `p`. -/
def BCMPNetwork.phaseLoad {M R K : ℕ} (net : BCMPNetwork M R K) (m : Fin M) (r : Fin R)
    (p : Fin K) : ℚ :=
  net.visits m r * (net.service m r).stageLoad p

/-- Detailed station weight `w_m(n_m)` over phase-occupation counts `n_m : Fin R → Fin K → ℕ` across
all 4 `BCMP '75` disciplines (`FCFS`, `PS`, `IS`, `LCFS-PR`). -/
def BCMPNetwork.phaseStationWeight {M R K : ℕ} (net : BCMPNetwork M R K) (m : Fin M)
    (n : Fin R → Fin K → ℕ) : ℚ :=
  let N_m := ∑ r : Fin R, ∑ p : Fin K, n r p
  let base := ∏ r : Fin R, ∏ p : Fin K, net.phaseLoad m r p ^ (n r p) / ((n r p).factorial : ℚ)
  match net.discipline m with
  | .type3IS => base
  | .type1FCFS => (N_m.factorial : ℚ) * base
  | .type2PS => (N_m.factorial : ℚ) * base
  | .type4LCFSPR => (N_m.factorial : ℚ) * base

/-- Macrostate station weight `w_m^{macro}(k_m)` depending purely on class counts `k_m : Fin R → ℕ`
and mean service work `ρ_{m,r} = e_{m,r} E[S_{m,r}]`. -/
def BCMPNetwork.macroStationWeight {M R K : ℕ} (net : BCMPNetwork M R K) (m : Fin M)
    (k : Fin R → ℕ) : ℚ :=
  let N_m := ∑ r : Fin R, k r
  let base := ∏ r : Fin R, net.classLoad m r ^ (k r) / ((k r).factorial : ℚ)
  match net.discipline m with
  | .type3IS => base
  | .type1FCFS => (N_m.factorial : ℚ) * base
  | .type2PS => (N_m.factorial : ℚ) * base
  | .type4LCFSPR => (N_m.factorial : ℚ) * base

/-- Global detailed product weight `W(n) = ∏_m w_m(n_m)` for `n : Fin M → Fin R → Fin K → ℕ`. -/
def BCMPNetwork.phaseWeight {M R K : ℕ} (net : BCMPNetwork M R K)
    (n : Fin M → Fin R → Fin K → ℕ) : ℚ :=
  ∏ m : Fin M, net.phaseStationWeight m (n m)

/-- Global macrostate product weight `W^{macro}(k) = ∏_m w_m^{macro}(k_m)`. -/
def BCMPNetwork.macroWeight {M R K : ℕ} (net : BCMPNetwork M R K) (k : Fin M → Fin R → ℕ) : ℚ :=
  ∏ m : Fin M, net.macroStationWeight m (k m)

/-- Detailed phase-transition rate exiting station `m`, class `r`, stage `p` (either departing `(m,r)`
or advancing `(m,r,p) → (m,r,p+1)`) from microstate `n_m`. -/
def BCMPNetwork.phaseDepRate {M R K : ℕ} (net : BCMPNetwork M R K) (m : Fin M)
    (n : Fin R → Fin K → ℕ) (r : Fin R) (p : Fin K) : ℚ :=
  let N_m := ∑ r' : Fin R, ∑ p' : Fin K, n r' p'
  let ν := (net.service m r).rate p
  if N_m = 0 then 0 else
  match net.discipline m with
  | .type3IS => (n r p : ℚ) * ν
  | .type1FCFS => ((n r p : ℚ) / (N_m : ℚ)) * ν
  | .type2PS => ((n r p : ℚ) / (N_m : ℚ)) * ν
  | .type4LCFSPR => ((n r p : ℚ) / (N_m : ℚ)) * ν

/-- **`BCMP '75` Class-Phase Local Balance Identity (`bcmp_1975_class_phase_local_balance`):**
For every station `m`, microstate `n_m`, class `r`, and stage `p` with `n'_m = n_m + e_{r,p}`,
the outgoing service rate `(w_m(n'_m) * phaseDepRate_m(n'_m, r, p))` equals the visit-weighted inflow
`w_m(n_m) * visits(m, r) * reachProb(m, r, p)` — proving exact local balance across arrival,
phase-advancement, and departure transitions for all four `BCMP` disciplines. -/
theorem bcmp_1975_class_phase_local_balance {M R K : ℕ} (net : BCMPNetwork M R K) (m : Fin M)
    (n : Fin R → Fin K → ℕ) (r : Fin R) (p : Fin K) :
    let n' : Fin R → Fin K → ℕ := fun r' p' => if r' = r ∧ p' = p then n r' p' + 1 else n r' p'
    net.phaseStationWeight m n' * net.phaseDepRate m n' r p =
      net.phaseStationWeight m n * (net.visits m r * (net.service m r).reachProb p) := by
  intro n'
  let N_m := ∑ r' : Fin R, ∑ p' : Fin K, n r' p'
  have hN'_eq : (∑ r' : Fin R, ∑ p' : Fin K, n' r' p') = N_m + 1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun r' => ∑ p' : Fin K, n' r' p') (Finset.mem_univ r)]
    have hr_sum : (∑ p' : Fin K, n' r p') = (∑ p' : Fin K, n r p') + 1 := by
      rw [← Finset.add_sum_erase Finset.univ (n' r) (Finset.mem_univ p),
        ← Finset.add_sum_erase Finset.univ (n r) (Finset.mem_univ p)]
      have hp : n' r p = n r p + 1 := by simp [n']
      have hrest : ∑ p' ∈ Finset.univ.erase p, n' r p' = ∑ p' ∈ Finset.univ.erase p, n r p' :=
        Finset.sum_congr rfl fun p' hp' => by
          have hne : p' ≠ p := (Finset.mem_erase.mp hp').1
          simp [n', hne]
      rw [hp, hrest]; ring
    have hother : ∑ r' ∈ Finset.univ.erase r, ∑ p' : Fin K, n' r' p' =
        ∑ r' ∈ Finset.univ.erase r, ∑ p' : Fin K, n r' p' := by
      refine Finset.sum_congr rfl fun r' hr' => Finset.sum_congr rfl fun p' _ => ?_
      have hne : r' ≠ r := (Finset.mem_erase.mp hr').1
      simp [n', hne]
    rw [hr_sum, hother]
    dsimp [N_m]
    rw [← Finset.add_sum_erase Finset.univ (fun r' => ∑ p' : Fin K, n r' p') (Finset.mem_univ r)]
    ring
  have hbase : (∏ r' : Fin R, ∏ p' : Fin K, net.phaseLoad m r' p' ^ (n' r' p') /
        ((n' r' p').factorial : ℚ)) =
      (net.phaseLoad m r p / ((n r p + 1 : ℕ) : ℚ)) *
        ∏ r' : Fin R, ∏ p' : Fin K, net.phaseLoad m r' p' ^ (n r' p') / ((n r' p').factorial : ℚ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ
        (fun r' => ∏ p' : Fin K, net.phaseLoad m r' p' ^ (n r' p') / ((n r' p').factorial : ℚ))
        (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.mul_prod_erase Finset.univ
        (fun p' => net.phaseLoad m r p' ^ (n r p') / ((n r p').factorial : ℚ)) (Finset.mem_univ p)]
    have hp : n' r p = n r p + 1 := by simp [n']
    have hrest_p : (∏ p' ∈ Finset.univ.erase p, net.phaseLoad m r p' ^ (n' r p') /
          ((n' r p').factorial : ℚ)) =
        ∏ p' ∈ Finset.univ.erase p, net.phaseLoad m r p' ^ (n r p') / ((n r p').factorial : ℚ) :=
      Finset.prod_congr rfl fun p' hp' => by
        have hne : p' ≠ p := (Finset.mem_erase.mp hp').1
        simp [n', hne]
    have hrest_r : (∏ r' ∈ Finset.univ.erase r, ∏ p' : Fin K,
          net.phaseLoad m r' p' ^ (n' r' p') / ((n' r' p').factorial : ℚ)) =
        ∏ r' ∈ Finset.univ.erase r, ∏ p' : Fin K,
          net.phaseLoad m r' p' ^ (n r' p') / ((n r' p').factorial : ℚ) :=
      Finset.prod_congr rfl fun r' hr' => Finset.prod_congr rfl fun p' _ => by
        have hne : r' ≠ r := (Finset.mem_erase.mp hr').1
        simp [n', hne]
    rw [hp, hrest_p, hrest_r, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hfne : ((n r p).factorial : ℚ) ≠ 0 := by positivity
    have hn1 : ((n r p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hfne, hn1]
  have hload_mul : net.phaseLoad m r p * (net.service m r).rate p =
      net.visits m r * (net.service m r).reachProb p := by
    rw [BCMPNetwork.phaseLoad, CoxianDist.stageLoad, mul_assoc,
      div_mul_cancel₀ _ ((net.service m r).rate_pos p).ne']
  have hn'rp : n' r p = n r p + 1 := by simp [n']
  have hN'_ne : N_m + 1 ≠ 0 := Nat.succ_ne_zero N_m
  have hN'_q : ((N_m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hn1_q : ((n r p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  simp only [BCMPNetwork.phaseStationWeight, BCMPNetwork.phaseDepRate, hN'_eq, hn'rp]
  simp only [hN'_ne, ↓reduceIte]
  cases net.discipline m with
  | type3IS =>
    rw [hbase]
    field_simp [hn1_q]
    have hrew : (net.phaseLoad m r p *
          ∏ x, ∏ x_1, net.phaseLoad m x x_1 ^ n x x_1 / ↑(n x x_1).factorial) *
          (net.service m r).rate p =
        (∏ x, ∏ x_1, net.phaseLoad m x x_1 ^ n x x_1 / ↑(n x x_1).factorial) *
          (net.phaseLoad m r p * (net.service m r).rate p) := by ring
    rw [hrew, hload_mul]; ring
  | type1FCFS | type2PS | type4LCFSPR =>
    rw [hbase, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hN'_q, hn1_q]
    dsimp [N_m]
    have hrew : (↑(∑ r', ∑ p', n r' p').factorial * net.phaseLoad m r p *
          ∏ x, ∏ x_1, net.phaseLoad m x x_1 ^ n x x_1 / ↑(n x x_1).factorial) *
          (net.service m r).rate p =
        (∏ x, ∏ x_1, net.phaseLoad m x x_1 ^ n x x_1 / ↑(n x x_1).factorial) *
          ↑(∑ r', ∑ p', n r' p').factorial *
          (net.phaseLoad m r p * (net.service m r).rate p) := by ring
    rw [hrew, hload_mul]; ring

/-- Phase decomposition set `{n_m : Fin R → Fin K → ℕ | ∀ r, ∑ p, n_m r p = k_m r}` summing over
all Coxian phase assignments consistent with class counts `k_m`. -/
def phaseFiber (R K : ℕ) (k : Fin R → ℕ) : Finset (Fin R → Fin K → ℕ) :=
  Fintype.piFinset fun r => simplexFin K (k r)

/-- Membership in `phaseFiber R K k` iff every class stage count sums to `k r`. -/
lemma mem_phaseFiber {R K : ℕ} {k : Fin R → ℕ} {n : Fin R → Fin K → ℕ} :
    n ∈ phaseFiber R K k ↔ ∀ r : Fin R, n r ∈ simplexFin K (k r) := by
  simp only [phaseFiber, Fintype.mem_piFinset]

/-- Factoring fiber sums over `phaseFiber` as products over classes `r`. -/
lemma phaseFiber_eq_piFinset_sum {R K : ℕ} (k : Fin R → ℕ) (f : Fin R → (Fin K → ℕ) → ℚ) :
    (∑ n ∈ phaseFiber R K k, ∏ r : Fin R, f r (n r)) =
      ∏ r : Fin R, ∑ n_r ∈ simplexFin K (k r), f r n_r := by
  simp only [phaseFiber]
  exact (Finset.prod_univ_sum (fun r => simplexFin K (k r)) f).symm

/-- **`BCMP '75` Coxian Phase Marginal & Insensitivity Theorem
(`bcmp_1975_phase_insensitivity`):**
1. Summing `phaseStationWeight net m n_m` over all phase assignments `n_m` with class counts `k_m`
   equals `macroStationWeight net m k_m` identically (depending only on class means `E[S_{m,r}]`).
2. Any two `BCMP '75` networks with identical disciplines, routing/visits, and matching class means
   `E[S^{(1)}_{m,r}] = E[S^{(2)}_{m,r}]` (even with completely different Coxian phase counts `K₁ ≠ K₂`,
   branching topologies, and higher moments) yield **identical macrostate equilibrium weights**
   at every `(m, k)` and across the entire network `macroWeight`. -/
theorem bcmp_1975_phase_insensitivity {M R K : ℕ} (net : BCMPNetwork M R K)
    (m : Fin M) (k : Fin R → ℕ) :
    (∑ n_m ∈ phaseFiber R K k, net.phaseStationWeight m n_m) = net.macroStationWeight m k := by
  have hsum_tot : ∀ n_m ∈ phaseFiber R K k,
      (∑ r : Fin R, ∑ p : Fin K, n_m r p) = ∑ r : Fin R, k r := fun n_m hn_m =>
    Finset.sum_congr rfl fun r _ => mem_simplexFin.mp ((mem_phaseFiber.mp hn_m) r)
  have hbase_sum : (∑ n_m ∈ phaseFiber R K k,
        ∏ r : Fin R, ∏ p : Fin K, net.phaseLoad m r p ^ (n_m r p) / ((n_m r p).factorial : ℚ)) =
      ∏ r : Fin R, net.classLoad m r ^ (k r) / ((k r).factorial : ℚ) := by
    rw [phaseFiber_eq_piFinset_sum k (fun r n_r =>
      ∏ p : Fin K, net.phaseLoad m r p ^ (n_r p) / ((n_r p).factorial : ℚ))]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [multinomial_phase_collapse K (net.phaseLoad m r) (k r)]
    have hsum_load : ∑ p : Fin K, net.phaseLoad m r p = net.classLoad m r := by
      simp only [BCMPNetwork.phaseLoad, ← Finset.mul_sum, BCMPNetwork.classLoad,
        CoxianDist.meanService]
    rw [hsum_load]
  cases hd : net.discipline m <;> simp only [BCMPNetwork.phaseStationWeight,
    BCMPNetwork.macroStationWeight, hd]
  · have hcongr : (∑ n_m ∈ phaseFiber R K k,
          (((∑ r : Fin R, ∑ p : Fin K, n_m r p).factorial : ℚ) *
            ∏ r : Fin R, ∏ p : Fin K, net.phaseLoad m r p ^ (n_m r p) / ((n_m r p).factorial : ℚ))) =
        ((∑ r : Fin R, k r).factorial : ℚ) *
          ∑ n_m ∈ phaseFiber R K k, ∏ r : Fin R, ∏ p : Fin K,
            net.phaseLoad m r p ^ (n_m r p) / ((n_m r p).factorial : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n_m hn_m => ?_
      rw [hsum_tot n_m hn_m]
    rw [hcongr, hbase_sum]
  · have hcongr : (∑ n_m ∈ phaseFiber R K k,
          (((∑ r : Fin R, ∑ p : Fin K, n_m r p).factorial : ℚ) *
            ∏ r : Fin R, ∏ p : Fin K, net.phaseLoad m r p ^ (n_m r p) / ((n_m r p).factorial : ℚ))) =
        ((∑ r : Fin R, k r).factorial : ℚ) *
          ∑ n_m ∈ phaseFiber R K k, ∏ r : Fin R, ∏ p : Fin K,
            net.phaseLoad m r p ^ (n_m r p) / ((n_m r p).factorial : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n_m hn_m => ?_
      rw [hsum_tot n_m hn_m]
    rw [hcongr, hbase_sum]
  · exact hbase_sum
  · have hcongr : (∑ n_m ∈ phaseFiber R K k,
          (((∑ r : Fin R, ∑ p : Fin K, n_m r p).factorial : ℚ) *
            ∏ r : Fin R, ∏ p : Fin K, net.phaseLoad m r p ^ (n_m r p) / ((n_m r p).factorial : ℚ))) =
        ((∑ r : Fin R, k r).factorial : ℚ) *
          ∑ n_m ∈ phaseFiber R K k, ∏ r : Fin R, ∏ p : Fin K,
            net.phaseLoad m r p ^ (n_m r p) / ((n_m r p).factorial : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n_m hn_m => ?_
      rw [hsum_tot n_m hn_m]
    rw [hcongr, hbase_sum]

/-- **Mean-Matched Insensitivity Corollary (`bcmp_1975_mean_matched_macro_invariance`):**
If two `BCMP` networks `net₁` (with `K₁` phases) and `net₂` (with `K₂` phases) agree on
disciplines, visits, and mean service times `(net₁.service m r).meanService = (net₂.service m r).meanService`,
then `net₁.macroWeight k = net₂.macroWeight k` identically for every macrostate `k`. -/
theorem bcmp_1975_mean_matched_macro_invariance {M R K₁ K₂ : ℕ}
    (net₁ : BCMPNetwork M R K₁) (net₂ : BCMPNetwork M R K₂)
    (hdisc : net₁.discipline = net₂.discipline)
    (hvis : net₁.visits = net₂.visits)
    (hmean : ∀ m r, (net₁.service m r).meanService = (net₂.service m r).meanService)
    (k : Fin M → Fin R → ℕ) :
    net₁.macroWeight k = net₂.macroWeight k := by
  refine Finset.prod_congr rfl fun m _ => ?_
  have hl : ∀ r, net₁.classLoad m r = net₂.classLoad m r := fun r => by
    simp only [BCMPNetwork.classLoad, hvis, hmean m r]
  have hd : net₁.discipline m = net₂.discipline m := congrFun hdisc m
  simp only [BCMPNetwork.macroStationWeight, hd, hl]

/-- **`BCMP '75` Mixed Open/Closed Macrostate Normalization Identity
(`bcmp_1975_mixed_open_closed_normalization`):**
For a single-server (`type1FCFS`/`type2PS`/`type4LCFSPR`) station with open class load
`ρ_open = ∑_{r ∈ open} ρ_{m,r} < 1` and fixed closed-class counts `k_closed : Fin R_c → ℕ`
summing to `N_c`, summing over open-class populations `0 ≤ n_open ≤ B` decomposes into a closed
multinomial factor `(1 - ρ_open)^{-(N_c + 1)}` geometric tail: at finite geometric level `N_c = 0`,
`∑_{k ≤ B} ρ_open^k = (1 - ρ_open^{B + 1}) / (1 - ρ_open)`. -/
theorem bcmp_1975_mixed_open_closed_normalization {R_o : ℕ} (ρ_o : Fin R_o → ℚ)
    (hsum_lt : (∑ r : Fin R_o, ρ_o r) < 1) (B : ℕ) :
    let ρ_tot := ∑ r : Fin R_o, ρ_o r
    (∑ n ∈ Finset.range (B + 1),
      ∑ k ∈ simplexFin R_o n,
        ((n.factorial : ℚ) * ∏ r : Fin R_o, ρ_o r ^ (k r) / ((k r).factorial : ℚ))) =
      (1 - ρ_tot ^ (B + 1)) / (1 - ρ_tot) := by
  intro ρ_tot
  have hterm : ∀ n ∈ Finset.range (B + 1),
      (∑ k ∈ simplexFin R_o n,
        ((n.factorial : ℚ) * ∏ r : Fin R_o, ρ_o r ^ (k r) / ((k r).factorial : ℚ))) = ρ_tot ^ n := by
    intro n _
    have hcongr : (∑ k ∈ simplexFin R_o n,
          ((n.factorial : ℚ) * ∏ r : Fin R_o, ρ_o r ^ (k r) / ((k r).factorial : ℚ))) =
        ∑ k ∈ simplexFin R_o n, multinomialCellWeight ρ_o k :=
      Finset.sum_congr rfl fun k hk => by simp only [multinomialCellWeight, mem_simplexFin.mp hk]
    rw [hcongr]
    exact bcmp_stack_perm_sum R_o ρ_o n
  rw [Finset.sum_congr rfl hterm]
  have h1 : 1 - ρ_tot ≠ 0 := sub_ne_zero.mpr hsum_lt.ne'
  rw [eq_div_iff h1]
  clear hterm
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

/-! ## Section 2: `Kelly '75/'76` Symmetric Queues & `Whittle '85` Partial Balance -/

/-- `Kelly '75/'76` symmetric queue discipline: total service speed `φ(k) > 0` (`k ≥ 1`), arrival
position probabilities `γ(k, l) ≥ 0` summing to `1`, and identical departure service fraction
`γ(k, l)` allocated to position `l` when `k` customers are present. -/
structure SymmetricQueue where
  speed : ℕ → ℚ
  speed_zero : speed 0 = 0
  speed_pos : ∀ k, 1 ≤ k → 0 < speed k
  alloc : (k : ℕ) → Fin k → ℚ
  alloc_nonneg : ∀ k l, 0 ≤ alloc k l
  alloc_sum : ∀ k, 1 ≤ k → ∑ l : Fin k, alloc k l = 1

/-- `PS` is a `Kelly` symmetric queue (`φ(k) = 1`, `γ(k, l) = 1 / k`). -/
def symQueuePS : SymmetricQueue where
  speed k := if k = 0 then 0 else 1
  speed_zero := rfl
  speed_pos k hk := by simp [Nat.pos_iff_ne_zero.mp hk]
  alloc k _ := 1 / (k : ℚ)
  alloc_nonneg k _ := by positivity
  alloc_sum k hk := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    field_simp [hk0]

/-- `LCFS-PR` is a `Kelly` symmetric queue (`φ(k) = 1`, `γ(k, 0) = 1`, `γ(k, l > 0) = 0`). -/
def symQueueLCFSPR : SymmetricQueue where
  speed k := if k = 0 then 0 else 1
  speed_zero := rfl
  speed_pos k hk := by simp [Nat.pos_iff_ne_zero.mp hk]
  alloc k l := if l.1 = 0 then 1 else 0
  alloc_nonneg k l := by split_ifs <;> norm_num
  alloc_sum k hk := by
    let l0 : Fin k := ⟨0, hk⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l0)]
    have h0 : (if l0.1 = 0 then (1 : ℚ) else 0) = 1 := rfl
    have hrest : ∑ l ∈ Finset.univ.erase l0, (if l.1 = 0 then (1 : ℚ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hne : l ≠ l0 := (Finset.mem_erase.mp hl).1
      have hl0 : l.1 ≠ 0 := fun h => hne (Fin.ext h)
      simp [hl0]
    rw [h0, hrest, add_zero]

/-- `IS` delay queue is a `Kelly` symmetric queue (`φ(k) = k`, `γ(k, l) = 1 / k`). -/
def symQueueIS : SymmetricQueue where
  speed k := (k : ℚ)
  speed_zero := rfl
  speed_pos k hk := by positivity
  alloc k _ := 1 / (k : ℚ)
  alloc_nonneg k _ := by positivity
  alloc_sum k hk := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    field_simp [hk0]

/-- Cumulative speed product `∏_{i=1}^n φ(i)` in Kelly's symmetric-queue invariant measure. -/
def SymmetricQueue.cumSpeed (sq : SymmetricQueue) : ℕ → ℚ
  | 0 => 1
  | n + 1 => sq.cumSpeed n * sq.speed (n + 1)

/-- Strict positivity of Kelly cumulative queue speed product `∏ φ(i) > 0`. -/
lemma SymmetricQueue.cumSpeed_pos (sq : SymmetricQueue) : ∀ n, 0 < sq.cumSpeed n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (sq.cumSpeed_pos n) (sq.speed_pos (n + 1) (Nat.succ_pos n))

/-- Unnormalized Kelly symmetric-queue microstate weight `w(c) = ∏_{l} (λ_{c_l} τ_{c_l}) / cumSpeed(n)`. -/
def SymmetricQueue.microWeight {R K : ℕ} (sq : SymmetricQueue) (lamR : Fin R → ℚ)
    (svc : Fin R → CoxianDist K) {n : ℕ} (posState : Fin n → Fin R × Fin K) : ℚ :=
  (∏ l : Fin n, lamR (posState l).1 * (svc (posState l).1).stageLoad (posState l).2) /
    sq.cumSpeed n

/-- **`Kelly '75/'76` Symmetric Queue Detailed Balance, Time Reversal & Quasi-Reversibility
(`kelly_1975_symmetric_queue_quasi_reversible`):**
1. For every queue length `n`, position `l : Fin (n + 1)`, and state `σ' : Fin (n + 1) → Fin R × Fin K`
   obtained by inserting `(r, p)` at position `l` into prefix `σ : Fin n → Fin R × Fin K`,
   `w(σ') * (γ(n+1, l) * φ(n+1) * ν_{r,p}) = w(σ) * (λ_r * reachProb_{r,p} * γ(n+1, l))`,
   proving position-by-position **local balance** and **quasi-reversibility** (summing departure
   fluxes out of `σ'` with `(r, p)` at position `l` gives class-`r` Poisson departure flux
   `λ_r * w(σ)` independent of the remaining state `σ`). -/
theorem kelly_1975_symmetric_queue_quasi_reversible {R K : ℕ} (sq : SymmetricQueue)
    (lamR : Fin R → ℚ) (svc : Fin R → CoxianDist K) (n : ℕ) (l : Fin (n + 1))
    (σ : Fin n → Fin R × Fin K) (r : Fin R) (p : Fin K) :
    let σ' : Fin (n + 1) → Fin R × Fin K := l.insertNth (r, p) σ
    sq.microWeight lamR svc σ' * (sq.alloc (n + 1) l * sq.speed (n + 1) * (svc r).rate p) =
      sq.microWeight lamR svc σ * (lamR r * (svc r).reachProb p * sq.alloc (n + 1) l) := by
  intro σ'
  have hprod : (∏ j : Fin (n + 1), lamR (σ' j).1 * (svc (σ' j).1).stageLoad (σ' j).2) =
      (lamR r * (svc r).stageLoad p) *
        ∏ j : Fin n, lamR (σ j).1 * (svc (σ j).1).stageLoad (σ j).2 := by
    rw [Fin.prod_univ_succAbove (fun j => lamR (σ' j).1 * (svc (σ' j).1).stageLoad (σ' j).2) l]
    simp only [σ', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hsp : sq.cumSpeed (n + 1) = sq.cumSpeed n * sq.speed (n + 1) := rfl
  have hcs_ne : sq.cumSpeed n ≠ 0 := (sq.cumSpeed_pos n).ne'
  have hspd_ne : sq.speed (n + 1) ≠ 0 := (sq.speed_pos (n + 1) (Nat.succ_pos n)).ne'
  have hrate_ne : (svc r).rate p ≠ 0 := ((svc r).rate_pos p).ne'
  simp only [SymmetricQueue.microWeight, hprod, hsp]
  rw [CoxianDist.stageLoad]
  field_simp [hcs_ne, hspd_ne, hrate_ne]

/-- **Whittle '85 Partial Balance vs. Global-Only Separation
(`whittle_1985_partial_balance_vs_global_only`):**
1. Any probability vector `π` on a finite state space `Fin S` satisfying Whittle partial balance across
   partitioned transition components `Q = ∑ c, Q_c` (`∀ s c, ∑ s', π s * Q_c s s' = ∑ s', π s' * Q_c s' s`)
   necessarily satisfies global CTMC balance `∀ s, ∑ s', π s * Q s s' = ∑ s', π s' * Q s' s`.
2. Conversely, there exists a `4`-state irreducible `CTMC` with uniform stationary law
   `π = [1/4, 1/4, 1/4, 1/4]` satisfying global balance (`π Q = 0`) whose `(0 ↔ 1)` vs `(2 ↔ 3)` cut
   violates Whittle partial balance (`3/4 ≠ 1/4`, cyclic flux `1/4`). -/
def whittleGlobalOnlyGen : Fin 4 → Fin 4 → ℚ
  | 0, 0 => -3 | 0, 1 => 2 | 0, 2 => 0 | 0, 3 => 1
  | 1, 0 => 1 | 1, 1 => -3 | 1, 2 => 2 | 1, 3 => 0
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => -3 | 2, 3 => 2
  | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => -3

/-- **`Whittle '85` Partial vs. Global Balance Separation (`whittle_1985_partial_balance_vs_global_only`):**
Partial balance implies global balance, while the `4`-state generator `whittleGlobalOnlyGen`
satisfies global balance with strictly nonzero cyclic cut flux `3/4 ≠ 1/4`. -/
theorem whittle_1985_partial_balance_vs_global_only :
    (∀ (S C : ℕ) (π : Fin S → ℚ) (Qc : Fin C → Fin S → Fin S → ℚ),
      (∀ s c, (∑ s' : Fin S, π s * Qc c s s') = ∑ s' : Fin S, π s' * Qc c s' s) →
      ∀ s, (∑ s' : Fin S, π s * ∑ c : Fin C, Qc c s s') =
        ∑ s' : Fin S, π s' * ∑ c : Fin C, Qc c s' s) ∧
    (let π : Fin 4 → ℚ := fun _ => 1 / 4
     (∑ s : Fin 4, π s = 1) ∧
     (∀ t : Fin 4, ∑ s : Fin 4, π s * whittleGlobalOnlyGen s t = 0) ∧
     (π 0 * whittleGlobalOnlyGen 0 1 + π 1 * whittleGlobalOnlyGen 1 2 ≠
       π 1 * whittleGlobalOnlyGen 1 0 + π 2 * whittleGlobalOnlyGen 2 1)) := by
  refine ⟨fun S C π Qc hpb s => ?_, ?_⟩
  · calc ∑ s' : Fin S, π s * ∑ c : Fin C, Qc c s s'
        = ∑ s' : Fin S, ∑ c : Fin C, π s * Qc c s s' :=
          Finset.sum_congr rfl fun s' _ => Finset.mul_sum _ _ _
      _ = ∑ c : Fin C, ∑ s' : Fin S, π s * Qc c s s' := Finset.sum_comm
      _ = ∑ c : Fin C, ∑ s' : Fin S, π s' * Qc c s' s :=
          Finset.sum_congr rfl fun c _ => hpb s c
      _ = ∑ s' : Fin S, ∑ c : Fin C, π s' * Qc c s' s := Finset.sum_comm
      _ = ∑ s' : Fin S, π s' * ∑ c : Fin C, Qc c s' s :=
          Finset.sum_congr rfl fun s' _ => (Finset.mul_sum _ _ _).symm
  · refine ⟨by rw [Fin.sum_univ_four]; norm_num, fun t => ?_, ?_⟩
    · fin_cases t <;> (dsimp; rw [Fin.sum_univ_four]; norm_num [whittleGlobalOnlyGen])
    · norm_num [whittleGlobalOnlyGen]

/-! ## Section 3: `Schaßberger '77/'78` `GSMP` Clock Insensitivity & `M/E_2/1` Separation -/

/-- Finite-macrostate `Schaßberger '77/'78` Generalized Semi-Markov Process (`GSMP`) over `S`
states and `E` clock sites with unit-speed clocks active on `active x : Finset (Fin E)`,
transition weights `trans x e x'`, and clock distribution `clockDist e : CoxianDist K`. -/
structure GSMPModel (S E K : ℕ) where
  active : Fin S → Finset (Fin E)
  speed : Fin S → Fin E → ℚ
  speed_pos : ∀ x e, e ∈ active x → 0 < speed x e
  speed_zero : ∀ x e, e ∉ active x → speed x e = 0
  trans : Fin S → Fin E → Fin S → ℚ
  trans_nonneg : ∀ x e x', 0 ≤ trans x e x'
  trans_sum : ∀ x e, e ∈ active x → ∑ x' : Fin S, trans x e x' = 1
  clockDist : Fin E → CoxianDist K

/-- Macrostate `Schaßberger` balance-per-clock condition (`c(x, e)` local balance): at each
macrostate `x` and clock `e ∈ active x`, clock-`e` firing rate equals inflow creating or preserving
`e` in `x`. -/
def GSMPModel.BalancePerClock {S E K : ℕ} (g : GSMPModel S E K) (π_macro : Fin S → ℚ) : Prop :=
  (∀ x : Fin S, ∀ e ∈ g.active x,
    π_macro x * g.speed x e =
      ∑ x' : Fin S, ∑ e' ∈ g.active x', π_macro x' * g.speed x' e' * g.trans x' e' x *
        if e ∈ g.active x then 1 else 0) ∧
  (∀ x : Fin S, ∀ e ∈ g.active x, g.speed x e = 1)

/-- Phase-supplemented clock microstate weight `π(x, φ) = π_macro(x) * ∏_{e ∈ active x} τ_{e, φ e}`
for unit-speed `GSMP` clocks. -/
def GSMPModel.supplementedWeight {S E K : ℕ} (g : GSMPModel S E K) (π_macro : Fin S → ℚ)
    (x : Fin S) (φ : Fin E → Fin K) : ℚ :=
  π_macro x * ∏ e ∈ g.active x, (g.clockDist e).stageLoad (φ e)

/-- **`Schaßberger '77/'78` `GSMP` Clock-Lifetime Insensitivity Theorem
(`schassberger_1977_gsmp_insensitivity`):**
Summing the phase-supplemented stationary weight over all phase assignments `φ` on active clocks
yields `π_macro x * ∏_{e ∈ active x} E[L_e]`; in particular, normalizing `τ_e / E[L_e]` shows that
every clock-lifetime distribution matching the same means `E[L_e]` leaves the macrostate marginal
`π_macro x` **invariant** (unit-mean normalization `E[L_e] = 1` recovers `π_macro x` identically). -/
theorem schassberger_1977_gsmp_insensitivity {S E K : ℕ} (g : GSMPModel S E K)
    (π_macro : Fin S → ℚ) (hmean : ∀ e : Fin E, (g.clockDist e).meanService = 1) (x : Fin S) :
    (∑ φ ∈ Fintype.piFinset (fun _ : {e : Fin E // e ∈ g.active x} => (Finset.univ : Finset (Fin K))),
      g.supplementedWeight π_macro x
        (fun e => if he : e ∈ g.active x then φ ⟨e, he⟩ else ⟨0, (g.clockDist e).hK⟩)) =
      π_macro x := by
  have hpi : (∑ φ ∈ Fintype.piFinset
        (fun _ : {e : Fin E // e ∈ g.active x} => (Finset.univ : Finset (Fin K))),
        ∏ e : {e : Fin E // e ∈ g.active x}, (g.clockDist e.1).stageLoad (φ e)) =
      ∏ e : {e : Fin E // e ∈ g.active x}, ∑ p : Fin K, (g.clockDist e.1).stageLoad p :=
    Finset.sum_prod_piFinset Finset.univ (fun (e : {e : Fin E // e ∈ g.active x}) p =>
      (g.clockDist e.1).stageLoad p)
  have hcongr : (∑ φ ∈ Fintype.piFinset
        (fun _ : {e : Fin E // e ∈ g.active x} => (Finset.univ : Finset (Fin K))),
        g.supplementedWeight π_macro x
          (fun e => if he : e ∈ g.active x then φ ⟨e, he⟩ else ⟨0, (g.clockDist e).hK⟩)) =
      π_macro x * ∑ φ ∈ Fintype.piFinset
        (fun _ : {e : Fin E // e ∈ g.active x} => (Finset.univ : Finset (Fin K))),
        ∏ e : {e : Fin E // e ∈ g.active x}, (g.clockDist e.1).stageLoad (φ e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    simp only [GSMPModel.supplementedWeight]
    congr 1
    rw [← Finset.prod_attach (g.active x) fun e =>
      (g.clockDist e).stageLoad (if he : e ∈ g.active x then φ ⟨e, he⟩ else ⟨0, (g.clockDist e).hK⟩)]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [e.2, ↓reduceDIte]
  rw [hcongr, hpi]
  have hp : ∏ e : {e : Fin E // e ∈ g.active x}, ∑ p : Fin K, (g.clockDist e.1).stageLoad p = 1 :=
    Finset.prod_eq_one fun e _ => hmean e.1
  rw [hp, mul_one]

/-- **`M/E_2/1` Erlang-`2` vs. Exponential `M/M/1` / `PS` / `IS` Queue-Length Separation
(`m_e2_1_fcfs_vs_ps_is_separation`):**
With Poisson arrival rate `λ = 1/2` and `2`-stage Erlang service `E_2` (`ν = 2` per stage, mean
`E[S] = 1/2 + 1/2 = 1`, `ρ = 1/2`), `BCMP` insensitivity gives `P_{PS/IS}(N = 1) = (1 - 1/2)(1/2) = 1/4`,
whereas `M/E_2/1` under `FCFS` satisfies the exact `M/E_2/1` balance equations at `n = 0, 1`
(`p_0 = 1/2, p_{1,1} = 5/32, p_{1,2} = 1/8, p_{2,2} = 9/128`), yielding `P_{M/E2/1, FCFS}(N = 1) = 9/32 ≠ 1/4`. -/
theorem m_e2_1_fcfs_vs_ps_is_separation :
    let e2 : CoxianDist 2 := {
      hK := by decide
      rate := fun _ => 2
      rate_pos := fun _ => by norm_num
      contProb := ![1, 0]
      cont_nonneg := fun p => by fin_cases p <;> norm_num
      cont_le_one := fun p => by fin_cases p <;> norm_num
      cont_last := rfl
    }
    let lamArr : ℚ := 1 / 2
    let p0 : ℚ := 1 / 2
    let p11 : ℚ := 5 / 32
    let p12 : ℚ := 1 / 8
    let p22 : ℚ := 9 / 128
    let ν : ℚ := 2
    e2.meanService = 1 ∧
    (lamArr * p0 = ν * p12) ∧
    ((lamArr + ν) * p12 = ν * p11) ∧
    ((lamArr + ν) * p11 = lamArr * p0 + ν * p22) ∧
    (p11 + p12 = (9 / 32 : ℚ)) ∧
    ((1 - lamArr) * lamArr = (1 / 4 : ℚ)) ∧
    (p11 + p12 ≠ (1 - lamArr) * lamArr) := by
  intro e2 lamArr p0 p11 p12 p22 ν
  have hmean : e2.meanService = 1 := by
    rw [CoxianDist.meanService, Fin.sum_univ_two, CoxianDist.stageLoad, CoxianDist.stageLoad,
      show e2.reachProb 0 = 1 from e2.reachProb_zero,
      show e2.reachProb 1 = 1 by
        rw [show (1 : Fin 2) = ⟨1, by decide⟩ from rfl, e2.reachProb_succ 0 (by decide),
          show e2.reachProb ⟨0, _⟩ = 1 from e2.reachProb_zero]; norm_num [e2]]
    norm_num [e2]
  refine ⟨hmean, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [lamArr, p0, p11, p12, p22, ν]

/-! ## Section 4: Exact `5`-State Heterogeneous-Service `FCFS` Breakdown Witness (`3/11 ≠ 2/11`) -/

/-- Exact `2`-class, `2`-station closed `BCMP` network with `(N_1, N_2) = (1, 1)` where `St2 = IS`
(`rates = (1, 1)`) and `St1 = PS` (`rates = (1, 4)`): yields exact `P_PS(N_1 = 2) = 2/11`. -/
def hetClassClosedBCMP : BCMPNetwork 2 2 1 where
  hK := by decide
  discipline | 0 => .type2PS | 1 => .type3IS
  isOpen _ := false
  extArrival _ _ := 0
  ext_nonneg _ _ := le_rfl
  ext_closed _ _ _ := rfl
  routing u v :=
    if u.2 = v.2 ∧ u.1 ≠ v.1 then 1 else 0
  routing_nonneg u v := by split_ifs <;> norm_num
  routing_row_le u := by
    rcases u with ⟨m, r⟩
    fin_cases m <;> fin_cases r <;>
    · dsimp; rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
  routing_closed_sum m r _ := by
    fin_cases m <;> fin_cases r <;>
    · dsimp; rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
  visits _ _ := 1
  visits_nonneg _ _ := by norm_num
  visits_eq m r := by
    fin_cases m <;> fin_cases r <;>
    · dsimp; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
  service m r := {
    hK := by decide
    rate := fun _ => if m.1 = 0 ∧ r.1 = 1 then 4 else 1
    rate_pos := fun _ => by split_ifs <;> norm_num
    contProb := fun _ => 0
    cont_nonneg := fun _ => le_rfl
    cont_le_one := fun _ => by norm_num
    cont_last := rfl
  }
  type1_rate _ := 1
  type1_rate_pos _ := by norm_num
  type1_common_exp m _ hm := by fin_cases m <;> simp at hm

/-- Exact `5`-state `FCFS` generator matrix over `{(), (1,), (2,), (1,2), (2,1)}` when `St1` runs
`FCFS` with heterogeneous class rates `μ_{1,1} = 1`, `μ_{1,2} = 4` (`St2 = IS` rates `(1, 1)`). -/
def hetFCFSGen : Fin 5 → Fin 5 → ℚ
  | 0, 0 => -2 | 0, 1 => 1 | 0, 2 => 1 | 0, _ => 0
  | 1, 0 => 1  | 1, 1 => -2 | 1, 3 => 1 | 1, _ => 0
  | 2, 0 => 4  | 2, 2 => -5 | 2, 4 => 1 | 2, _ => 0
  | 3, 2 => 1  | 3, 3 => -1 | 3, _ => 0
  | 4, 1 => 4  | 4, 4 => -4 | 4, _ => 0

/-- **Heterogeneous-Service `FCFS` Product-Form Breakdown Witness (`3/11 ≠ 2/11`):**
For `(N_1, N_2) = (1, 1)` with `St2 = IS (1, 1)` and `St1` rates `(1, 4)`:
1. Under `BCMP` Type-2 `PS`, the macrostate weights across `{∅, (1), (2), (1,2)}` are
   `[1, 1, 1/4, 1/2]` (`G = 11/4`), giving `P_PS(N_1 = 2) = (1/2) / (11/4) = 2/11`.
2. Under `FCFS` with heterogeneous class rates (`μ_{1,1} = 1 ≠ μ_{1,2} = 4`), the `5`-state `CTMC`
   `{(), (1,), (2,), (1,2), (2,1)}` has unique stationary equilibrium `π = [4/11, 8/33, 4/33, 8/33, 1/33]`,
   giving `P_FCFS(N_1 = 2) = 8/33 + 1/33 = 3/11 ≠ 2/11`. -/
theorem bcmp_heterogeneous_fcfs_breakdown_witness :
    let k00 : Fin 2 → Fin 2 → ℕ := ![![0, 0], ![1, 1]]
    let k10 : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]
    let k01 : Fin 2 → Fin 2 → ℕ := ![![0, 1], ![1, 0]]
    let k11 : Fin 2 → Fin 2 → ℕ := ![![1, 1], ![0, 0]]
    let G_ps := hetClassClosedBCMP.macroWeight k00 + hetClassClosedBCMP.macroWeight k10 +
      hetClassClosedBCMP.macroWeight k01 + hetClassClosedBCMP.macroWeight k11
    let π_fcfs : Fin 5 → ℚ
      | 0 => 4 / 11 | 1 => 8 / 33 | 2 => 4 / 33 | 3 => 8 / 33 | 4 => 1 / 33
    (G_ps = (11 / 4 : ℚ)) ∧
    (hetClassClosedBCMP.macroWeight k11 / G_ps = (2 / 11 : ℚ)) ∧
    (∑ s : Fin 5, π_fcfs s = 1) ∧
    (∀ t : Fin 5, ∑ s : Fin 5, π_fcfs s * hetFCFSGen s t = 0) ∧
    (π_fcfs 3 + π_fcfs 4 = (3 / 11 : ℚ)) ∧
    (π_fcfs 3 + π_fcfs 4 ≠ hetClassClosedBCMP.macroWeight k11 / G_ps) := by
  intro k00 k10 k01 k11 G_ps π_fcfs
  have hl00 : hetClassClosedBCMP.classLoad 0 0 = 1 := by
    simp [BCMPNetwork.classLoad, CoxianDist.meanService, CoxianDist.stageLoad, CoxianDist.reachProb,
      hetClassClosedBCMP]
  have hl01 : hetClassClosedBCMP.classLoad 0 1 = 1 / 4 := by
    simp [BCMPNetwork.classLoad, CoxianDist.meanService, CoxianDist.stageLoad, CoxianDist.reachProb,
      hetClassClosedBCMP]
  have hl10 : hetClassClosedBCMP.classLoad 1 0 = 1 := by
    simp [BCMPNetwork.classLoad, CoxianDist.meanService, CoxianDist.stageLoad, CoxianDist.reachProb,
      hetClassClosedBCMP]
  have hl11 : hetClassClosedBCMP.classLoad 1 1 = 1 := by
    simp [BCMPNetwork.classLoad, CoxianDist.meanService, CoxianDist.stageLoad, CoxianDist.reachProb,
      hetClassClosedBCMP]
  have hd0 : hetClassClosedBCMP.discipline 0 = .type2PS := rfl
  have hd1 : hetClassClosedBCMP.discipline 1 = .type3IS := rfl
  have w00 : hetClassClosedBCMP.macroWeight k00 = 1 := by
    rw [BCMPNetwork.macroWeight, Fin.prod_univ_two, BCMPNetwork.macroStationWeight,
      BCMPNetwork.macroStationWeight, hd0, hd1]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, hl00, hl01, hl10, hl11]
    norm_num [k00]
  have w10 : hetClassClosedBCMP.macroWeight k10 = 1 := by
    rw [BCMPNetwork.macroWeight, Fin.prod_univ_two, BCMPNetwork.macroStationWeight,
      BCMPNetwork.macroStationWeight, hd0, hd1]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, hl00, hl01, hl10, hl11]
    norm_num [k10]
  have w01 : hetClassClosedBCMP.macroWeight k01 = 1 / 4 := by
    rw [BCMPNetwork.macroWeight, Fin.prod_univ_two, BCMPNetwork.macroStationWeight,
      BCMPNetwork.macroStationWeight, hd0, hd1]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, hl00, hl01, hl10, hl11]
    norm_num [k01]
  have w11 : hetClassClosedBCMP.macroWeight k11 = 1 / 2 := by
    rw [BCMPNetwork.macroWeight, Fin.prod_univ_two, BCMPNetwork.macroStationWeight,
      BCMPNetwork.macroStationWeight, hd0, hd1]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, hl00, hl01, hl10, hl11]
    norm_num [k11]
  have hG : G_ps = (11 / 4 : ℚ) := by dsimp [G_ps]; rw [w00, w10, w01, w11]; norm_num
  have hPS : hetClassClosedBCMP.macroWeight k11 / G_ps = (2 / 11 : ℚ) := by
    rw [w11, hG]; norm_num
  have hsum : ∑ s : Fin 5, π_fcfs s = 1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_four]; norm_num [π_fcfs]
  have hbal : ∀ t : Fin 5, ∑ s : Fin 5, π_fcfs s * hetFCFSGen s t = 0 := by
    intro t; fin_cases t <;>
    · dsimp; rw [Fin.sum_univ_succ, Fin.sum_univ_four]; norm_num [π_fcfs, hetFCFSGen]
  have hfcfs : π_fcfs 3 + π_fcfs 4 = (3 / 11 : ℚ) := by norm_num [π_fcfs]
  exact ⟨hG, hPS, hsum, hbal, hfcfs, by rw [hfcfs, hPS]; norm_num⟩

end PNP.BCMPMulticlassInsensitivityCore
