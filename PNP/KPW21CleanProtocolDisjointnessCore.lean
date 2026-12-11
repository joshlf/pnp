/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.AGGM25LocalCouplingCore

/-!
# Clean-Protocol Observation Coupling & Correlated-Zero Core (`KPW '21`, Lemmas 13–16)

This module formalizes the communication-protocol coupling machinery of Akshay Kamath, Eric Price,
and David P. Woodruff, *A Simple Proof of a New Set Disjointness with Applications to Data Streams*,
CCC 2021 (`https://doi.org/10.4230/LIPIcs.CCC.2021.37`) and `arXiv:2105.11338v1`
(`https://doi.org/10.48550/arXiv.2105.11338`):

1. **Repaired Sub-Distribution Decomposition (`Lemma 13`, Section 1):**
   - Formulates `SubDistDecomp` via nonnegative sub-distributions `D_sh`, `R₀`, `R₁` satisfying
     `D₀ = (1 - α) D_sh + R₀`, `D₁ = D_sh + R₁`, `∑ D_sh = 1 - δ ∈ [0, 1]`, and pointwise disjoint
     supports `∀ x, R₀ x = 0 ∨ R₁ x = 0`, covering `α = 1` and boundary values `δ ∈ {0, 1}` with
     zero division-by-zero (`kpw21_lemma13_subdist`, `kpw21_lemma13_normalized`).
   - Explicitly refutes the published `α = 1` formula `D ∝ min(D₁, D₀)`
     (`kpw21_lemma13_alpha_one_bug`), which produces overlapping remainders `R₀(true) = 1/4 > 0`
     and `R₁(true) = 1/2 > 0`.
2. **Prefix Rectangle-Product Factorization & Simultaneous Clean Simulation (`Lemma 14`, Section 2):**
   - Proves the prefix rectangle-product factorization for clocked `Type 0` finite-round NIH
     blackboard protocols (`PrivCoinProtocol`) with independent persistent private coins:
     conditioned on transcript prefix `h` and input `x`, player `i`'s next-bit distribution depends
     solely on `(h, x_i)` (`privCoinProtocol_prefix_rect`, `partyPrefixProb_sum_next`).
   - Constructs the causal round-by-round simultaneous clean simulation (`cleanStepKernel`,
     `cleanSimDist`) for all `k` players simultaneously, proves its exact product-weight invariant
     (`cleanSimPrefixDist_eq_prod`) and disjoint observation-support invariant, and establishes
     identical transcript distributions on **every** input `x : Fin k → Bool`
     (`kpw21_lemma14_simultaneous_clean_sim`), extending cleanly to public-coin protocols
     (`PubCoinProtocol`) via Round-0 broadcast (`pubCleanSimDist_transcript_eq`).
3. **Exact Observation-TV Identity & Non-Observation Coupling (`Lemma 15`, Section 3):**
   - Proves the exact identity `p*_i = d_TV(π_0, π_{e_i})` for both private-coin and public-coin
     protocols (`kpw21_lemma15_priv_obs_eq_tv`, `kpw21_lemma15_pub_obs_eq_tv`).
   - Proves the simultaneous non-observation coupling bound
     `d_TV(π_0, π_{e_S}) ≤ 1 - Pr_0[∀ i ∈ S, obs_i = false]` (`cleanSim_tv_eSet_le_one_sub_noObs`,
     `pubCleanSim_tv_eSet_le_one_sub_noObs`), repairing the missing complement overbar in the
     original text.
4. **Correlated-Zero Subset Lemma (`Lemma 16`, Section 4):**
   - Proves both the exact rational Markov-averaging lower bound
     `Pr[∀ j ∈ S, Y_j = false] > 1 / (2 * C(k, l))` and the exponential form
     `Pr[∀ j ∈ S, Y_j = false] > (1 / 2) * exp(-k / γ_c) > exp(-k / γ_c - 1)` for integer
     `1 ≤ l < k` (`kpw21_lemma16_correlated_zero_subset`), together with a concrete multi-round
     persistent-coin witness (`kpw21_clean_sim_concrete_witness`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KPW21CleanProtocolDisjointnessCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.BassilySmithShuffleSeparationCore
open PNP.Dinur23HellingerAndMissingElementCore

/-! ## Section 1: Repaired Sub-Distribution Decomposition (`Lemma 13`) -/

section RepairedLemma13

/-- Nonnegative sub-distribution decomposition witnessing repaired `Lemma 13`:
`D₀ = (1 - α) * dSh + r₀`, `D₁ = dSh + r₁`, with `0 ≤ dSh, r₀, r₁`, `∑ dSh ≤ 1`,
and pointwise disjoint supports `∀ ω, r₀ ω = 0 ∨ r₁ ω = 0`. -/
structure SubDistDecomp {Ω : Type*} [Fintype Ω]
    (D₀ D₁ : ProbDist Ω) (α : ℝ) where
  -- Shared sub-distribution component of mass `1 - δ ∈ [0, 1]`.
  dSh : Ω → ℝ
  -- Remainder sub-distribution for `D₀` of mass `1 - (1 - α) * (1 - δ)`.
  r₀ : Ω → ℝ
  -- Remainder sub-distribution for `D₁` of mass `δ`.
  r₁ : Ω → ℝ
  -- Nonnegativity of `dSh`.
  dSh_nonneg : ∀ ω, 0 ≤ dSh ω
  -- Nonnegativity of `r₀`.
  r₀_nonneg : ∀ ω, 0 ≤ r₀ ω
  -- Nonnegativity of `r₁`.
  r₁_nonneg : ∀ ω, 0 ≤ r₁ ω
  -- Exact decomposition of `D₀`.
  eq_D₀ : ∀ ω, D₀.p ω = (1 - α) * dSh ω + r₀ ω
  -- Exact decomposition of `D₁`.
  eq_D₁ : ∀ ω, D₁.p ω = dSh ω + r₁ ω
  -- Pointwise disjoint supports of the two remainders.
  disjoint : ∀ ω, r₀ ω = 0 ∨ r₁ ω = 0

/-- Observation probability `δ = 1 - ∑ ω, dSh ω` of a `SubDistDecomp`. -/
noncomputable def SubDistDecomp.delta {Ω : Type*} [Fintype Ω]
    {D₀ D₁ : ProbDist Ω} {α : ℝ} (dec : SubDistDecomp D₀ D₁ α) : ℝ :=
  1 - ∑ ω : Ω, dec.dSh ω

/-- Total mass of `dSh` is `1 - δ`. -/
theorem SubDistDecomp.sum_dSh {Ω : Type*} [Fintype Ω]
    {D₀ D₁ : ProbDist Ω} {α : ℝ} (dec : SubDistDecomp D₀ D₁ α) :
    ∑ ω : Ω, dec.dSh ω = 1 - dec.delta := by
  unfold SubDistDecomp.delta; ring

/-- Total mass of `r₁` equals `δ`. -/
theorem SubDistDecomp.sum_r₁ {Ω : Type*} [Fintype Ω]
    {D₀ D₁ : ProbDist Ω} {α : ℝ} (dec : SubDistDecomp D₀ D₁ α) :
    ∑ ω : Ω, dec.r₁ ω = dec.delta := by
  have hsum : (∑ ω : Ω, dec.dSh ω) + ∑ ω : Ω, dec.r₁ ω = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ ω : Ω, (dec.dSh ω + dec.r₁ ω)
        = ∑ ω : Ω, D₁.p ω := Finset.sum_congr rfl fun ω _ => (dec.eq_D₁ ω).symm
      _ = 1 := D₁.sum_one
  unfold SubDistDecomp.delta; linarith

/-- Total mass of `r₀` equals `1 - (1 - α) * (1 - δ)`. -/
theorem SubDistDecomp.sum_r₀ {Ω : Type*} [Fintype Ω]
    {D₀ D₁ : ProbDist Ω} {α : ℝ} (dec : SubDistDecomp D₀ D₁ α) :
    ∑ ω : Ω, dec.r₀ ω = 1 - (1 - α) * (1 - dec.delta) := by
  have hsum : (1 - α) * (∑ ω : Ω, dec.dSh ω) + ∑ ω : Ω, dec.r₀ ω = 1 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc ∑ ω : Ω, ((1 - α) * dec.dSh ω + dec.r₀ ω)
        = ∑ ω : Ω, D₀.p ω := Finset.sum_congr rfl fun ω _ => (dec.eq_D₀ ω).symm
      _ = 1 := D₀.sum_one
  rw [dec.sum_dSh] at hsum; linarith

/-- The observation probability `δ` satisfies `0 ≤ δ ≤ 1`. -/
theorem SubDistDecomp.delta_bounds {Ω : Type*} [Fintype Ω]
    {D₀ D₁ : ProbDist Ω} {α : ℝ} (dec : SubDistDecomp D₀ D₁ α) :
    0 ≤ dec.delta ∧ dec.delta ≤ 1 := by
  have hr₁ : 0 ≤ dec.delta := by
    rw [← dec.sum_r₁]; exact Finset.sum_nonneg fun ω _ => dec.r₁_nonneg ω
  have hdsh : 0 ≤ ∑ ω : Ω, dec.dSh ω := Finset.sum_nonneg fun ω _ => dec.dSh_nonneg ω
  exact ⟨hr₁, by unfold SubDistDecomp.delta; linarith⟩

/-- **Repaired `Lemma 13` (Sub-Distribution Form, Zero Division-by-Zero):**
For arbitrary distributions `D₀, D₁ : ProbDist Ω` and any `α ∈ [0, 1]` (including `α = 1` and
boundary cases `δ ∈ {0, 1}`), constructs `SubDistDecomp D₀ D₁ α`. At `α = 1`, sets `dSh = D₁`,
`r₀ = D₀`, `r₁ = 0` (`δ = 0`); for `α < 1`, sets `dSh = min (D₀ / (1 - α)) D₁`. -/
noncomputable def kpw21_lemma13_subdist {Ω : Type*} [Fintype Ω]
    (D₀ D₁ : ProbDist Ω) {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    SubDistDecomp D₀ D₁ α :=
  if h1 : α = 1 then
    { dSh := D₁.p
      r₀ := D₀.p
      r₁ := fun _ => 0
      dSh_nonneg := D₁.nonneg
      r₀_nonneg := D₀.nonneg
      r₁_nonneg := fun _ => le_rfl
      eq_D₀ := fun ω => by rw [h1]; ring
      eq_D₁ := fun ω => by ring
      disjoint := fun _ => Or.inr rfl }
  else
    have hpos : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα1 h1)
    { dSh := fun ω => min (D₀.p ω / (1 - α)) (D₁.p ω)
      r₀ := fun ω => D₀.p ω - (1 - α) * min (D₀.p ω / (1 - α)) (D₁.p ω)
      r₁ := fun ω => D₁.p ω - min (D₀.p ω / (1 - α)) (D₁.p ω)
      dSh_nonneg := fun ω => le_min (div_nonneg (D₀.nonneg ω) hpos.le) (D₁.nonneg ω)
      r₀_nonneg := fun ω => by
        have hle : min (D₀.p ω / (1 - α)) (D₁.p ω) ≤ D₀.p ω / (1 - α) := min_le_left _ _
        have hmul := mul_le_mul_of_nonneg_left hle hpos.le
        rw [mul_div_cancel₀ _ hpos.ne'] at hmul
        linarith
      r₁_nonneg := fun ω => sub_nonneg.mpr (min_le_right _ _)
      eq_D₀ := fun ω => by ring
      eq_D₁ := fun ω => by ring
      disjoint := fun ω => by
        by_cases hcmp : D₀.p ω / (1 - α) ≤ D₁.p ω
        · left
          rw [min_eq_left hcmp, mul_div_cancel₀ _ hpos.ne', sub_self]
        · right
          rw [min_eq_right (le_of_not_ge hcmp), sub_self] }

/-- Normalize a nonnegative function `f : Ω → ℝ` into a `ProbDist Ω` when `0 < ∑ f`, falling back
to a default distribution otherwise (so zero-weight branches never divide by zero). -/
noncomputable def normalizeSubDist {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hnn : ∀ ω, 0 ≤ f ω) : ProbDist Ω :=
  if hpos : 0 < ∑ ω : Ω, f ω then
    { p := fun ω => f ω / ∑ x : Ω, f x
      nonneg := fun ω => div_nonneg (hnn ω) hpos.le
      sum_one := by rw [← Finset.sum_div, div_self hpos.ne'] }
  else
    let _ := Classical.decEq Ω
    diracProbDist (Classical.arbitrary Ω)

/-- Scaling `normalizeSubDist f` back by `∑ f` recovers `f` identically (even when `∑ f = 0`). -/
theorem mul_normalizeSubDist_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hnn : ∀ ω, 0 ≤ f ω) (ω : Ω) :
    (∑ x : Ω, f x) * (normalizeSubDist f hnn).p ω = f ω := by
  unfold normalizeSubDist
  split_ifs with hpos
  · exact mul_div_cancel₀ (f ω) hpos.ne'
  · have hsum0 : ∑ x : Ω, f x = 0 :=
      le_antisymm (le_of_not_gt hpos) (Finset.sum_nonneg fun x _ => hnn x)
    have hf0 : f ω = 0 :=
      le_antisymm (hsum0 ▸ Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ ω)) (hnn ω)
    rw [hsum0, zero_mul, hf0]

/-- **Repaired `Lemma 13` (Normalized `ProbDist` Form):**
Produces distributions `D, D₀', D₁' : ProbDist Ω` and `δ ∈ [0, 1]` satisfying the exact convex
identities and weighted disjointness for all `α ∈ [0, 1]` and `δ ∈ [0, 1]`. -/
theorem kpw21_lemma13_normalized {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (D₀ D₁ : ProbDist Ω) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (D D₀' D₁' : ProbDist Ω) (δ : ℝ),
      0 ≤ δ ∧ δ ≤ 1 ∧
      (∀ ω, D₀.p ω = (1 - α) * (1 - δ) * D.p ω + (1 - (1 - α) * (1 - δ)) * D₀'.p ω) ∧
      (∀ ω, D₁.p ω = (1 - δ) * D.p ω + δ * D₁'.p ω) ∧
      (∀ ω, (1 - (1 - α) * (1 - δ)) * D₀'.p ω = 0 ∨ δ * D₁'.p ω = 0) := by
  let dec := kpw21_lemma13_subdist D₀ D₁ hα0 hα1
  refine ⟨normalizeSubDist dec.dSh dec.dSh_nonneg,
    normalizeSubDist dec.r₀ dec.r₀_nonneg,
    normalizeSubDist dec.r₁ dec.r₁_nonneg,
    dec.delta, dec.delta_bounds.1, dec.delta_bounds.2, ?_, ?_, ?_⟩
  · intro ω
    have hd : (1 - dec.delta) * (normalizeSubDist dec.dSh dec.dSh_nonneg).p ω = dec.dSh ω := by
      rw [← dec.sum_dSh]; exact mul_normalizeSubDist_eq dec.dSh dec.dSh_nonneg ω
    have hr : (1 - (1 - α) * (1 - dec.delta)) * (normalizeSubDist dec.r₀ dec.r₀_nonneg).p ω =
        dec.r₀ ω := by
      rw [← dec.sum_r₀]; exact mul_normalizeSubDist_eq dec.r₀ dec.r₀_nonneg ω
    rw [dec.eq_D₀ ω, ← hd, ← hr]; ring
  · intro ω
    have hd : (1 - dec.delta) * (normalizeSubDist dec.dSh dec.dSh_nonneg).p ω = dec.dSh ω := by
      rw [← dec.sum_dSh]; exact mul_normalizeSubDist_eq dec.dSh dec.dSh_nonneg ω
    have hr : dec.delta * (normalizeSubDist dec.r₁ dec.r₁_nonneg).p ω = dec.r₁ ω := by
      rw [← dec.sum_r₁]; exact mul_normalizeSubDist_eq dec.r₁ dec.r₁_nonneg ω
    rw [dec.eq_D₁ ω, ← hd, ← hr]
  · intro ω
    have hr₀ : (1 - (1 - α) * (1 - dec.delta)) * (normalizeSubDist dec.r₀ dec.r₀_nonneg).p ω =
        dec.r₀ ω := by
      rw [← dec.sum_r₀]; exact mul_normalizeSubDist_eq dec.r₀ dec.r₀_nonneg ω
    have hr₁ : dec.delta * (normalizeSubDist dec.r₁ dec.r₁_nonneg).p ω = dec.r₁ ω := by
      rw [← dec.sum_r₁]; exact mul_normalizeSubDist_eq dec.r₁ dec.r₁_nonneg ω
    rw [hr₀, hr₁]; exact dec.disjoint ω

/-- **Falsification Counterexample to Published `Lemma 13` at `α = 1`:**
At `α = 1`, setting `D_sh(x) = min(D₁(x), D₀(x))` on `D₀ = (3/4, 1/4)`, `D₁ = (1/4, 3/4)` forces
`R₀ = D₀` (`R₀(true) = 1/4 > 0`) and `R₁ = D₁ - min(D₁, D₀)` (`R₁(true) = 1/2 > 0`), violating
disjointness of the remainder supports. -/
theorem kpw21_lemma13_alpha_one_bug :
    let D₀ : ProbDist Bool :=
      { p := fun b => if b then 1 / 4 else 3 / 4
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by rw [Fintype.sum_bool]; norm_num }
    let D₁ : ProbDist Bool :=
      { p := fun b => if b then 3 / 4 else 1 / 4
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by rw [Fintype.sum_bool]; norm_num }
    let badDsh : Bool → ℝ := fun b => min (D₁.p b) (D₀.p b)
    let badR₀ : Bool → ℝ := fun b => D₀.p b
    let badR₁ : Bool → ℝ := fun b => D₁.p b - badDsh b
    badR₀ true = 1 / 4 ∧ badR₁ true = 1 / 2 ∧
      0 < badR₀ true ∧ 0 < badR₁ true ∧
      (∀ b, (kpw21_lemma13_subdist D₀ D₁ zero_le_one le_rfl).r₁ b = 0) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun b => ?_⟩
  simp [kpw21_lemma13_subdist]

end RepairedLemma13

/-! ## Section 2: Prefix Rectangle Factorization & Simultaneous Clean Simulation (`Lemma 14`) -/

section CleanSimulation

/-- Local prefix-agreement predicate for player `i` holding input `a` and private coin `r_i`
against a transcript prefix `h : Fin m → Bool` (`m ≤ prot.C`). -/
def agreesPrefix {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (i : Fin k) (a : α) (r_i : prot.PrivCoin i)
    {m : Nat} (_hm : m ≤ prot.C) (h : Fin m → Bool) : Prop :=
  ∀ t : Fin prot.C, (ht : t.1 < m) → (hown : prot.owner t = i) →
    h ⟨t.1, ht⟩ = prot.step t a (hown ▸ r_i) (fun j => h ⟨j.1, j.2.trans ht⟩)

-- Characterization of `evalPrefix x r m hm = h` as simultaneous local prefix agreement.
private theorem evalPrefix_eq_iff_agreesPrefix {k : Nat} {α : Type*}
    (prot : PrivCoinProtocol k α) (x : Fin k → α) (r : ∀ i, prot.PrivCoin i) :
    ∀ (m : Nat) (hm : m ≤ prot.C) (h : Fin m → Bool),
      prot.evalPrefix x r m hm = h ↔
        ∀ i : Fin k, agreesPrefix prot i (x i) (r i) hm h
  | 0, _, h => by
      constructor
      · intro _ i t ht; exact absurd ht (Nat.not_lt_zero t.1)
      · intro _; funext j; exact Fin.elim0 j
  | m + 1, hm, h => by
      have hm' : m ≤ prot.C := Nat.le_of_succ_le hm
      let hprev : Fin m → Bool := fun j => h j.castSucc
      have ih := evalPrefix_eq_iff_agreesPrefix prot x r m hm' hprev
      constructor
      · intro heq i t ht hown
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | hlast
        · have heq_prev : prot.evalPrefix x r m hm' = hprev := by
            funext j
            have hj := congrFun heq j.castSucc
            dsimp only [PrivCoinProtocol.evalPrefix] at hj
            simpa [Fin.snoc_castSucc, hprev] using hj
          exact ih.mp heq_prev i t hlt hown
        · have ht_eq : t = ⟨m, hm⟩ := Fin.ext hlast
          subst ht_eq
          have hlast_val := congrFun heq (Fin.last m)
          dsimp only [PrivCoinProtocol.evalPrefix] at hlast_val
          rw [Fin.snoc_last] at hlast_val
          have heq_prev : prot.evalPrefix x r m hm' = hprev := by
            funext j
            have hj := congrFun heq j.castSucc
            dsimp only [PrivCoinProtocol.evalPrefix] at hj
            simpa [Fin.snoc_castSucc, hprev] using hj
          rw [heq_prev] at hlast_val
          subst hown
          exact hlast_val.symm
      · intro hall
        have heq_prev : prot.evalPrefix x r m hm' = hprev :=
          ih.mpr fun i t hlt hown => hall i t (Nat.lt_succ_of_lt hlt) hown
        funext j
        induction j using Fin.lastCases with
        | cast j =>
            dsimp only [PrivCoinProtocol.evalPrefix]
            rw [Fin.snoc_castSucc, heq_prev]
        | last =>
            dsimp only [PrivCoinProtocol.evalPrefix]
            rw [Fin.snoc_last, heq_prev]
            have hstep := hall (prot.owner ⟨m, hm⟩) ⟨m, hm⟩ (Nat.lt_succ_self m) rfl
            exact hstep.symm

/-- Local prefix acceptance probability `q_i^{(m)}(a, h)` of player `i` on input `a` and
transcript prefix `h : Fin m → Bool`. -/
noncomputable def partyPrefixProb {k : Nat} {α : Type*}
    (prot : PrivCoinProtocol k α) (i : Fin k) (a : α)
    {m : Nat} (hm : m ≤ prot.C) (h : Fin m → Bool) : ℝ := by
  classical
  exact probEvent (prot.coinDist i) (fun r_i => agreesPrefix prot i a r_i hm h)

/-- `partyPrefixProb` is nonnegative. -/
theorem partyPrefixProb_nonneg {k : Nat} {α : Type*}
    (prot : PrivCoinProtocol k α) (i : Fin k) (a : α)
    {m : Nat} (hm : m ≤ prot.C) (h : Fin m → Bool) :
    0 ≤ partyPrefixProb prot i a hm h := by
  classical
  change 0 ≤ @probEvent (prot.PrivCoin i) _ (prot.coinDist i)
    (fun r_i => agreesPrefix prot i a r_i hm h) _
  exact probEvent_nonneg _ _

/-- At prefix length `0`, `partyPrefixProb` is `1`. -/
theorem partyPrefixProb_zero {k : Nat} {α : Type*}
    (prot : PrivCoinProtocol k α) (i : Fin k) (a : α) (h : Fin 0 → Bool) :
    partyPrefixProb prot i a (Nat.zero_le prot.C) h = 1 := by
  classical
  unfold partyPrefixProb probEvent
  have hall : ∀ r_i : prot.PrivCoin i, agreesPrefix prot i a r_i (Nat.zero_le prot.C) h :=
    fun _ t ht => absurd ht (Nat.not_lt_zero t.1)
  have h1 : ∀ r_i : prot.PrivCoin i,
      (if agreesPrefix prot i a r_i (Nat.zero_le prot.C) h then (prot.coinDist i).p r_i else 0) =
        (prot.coinDist i).p r_i := fun r_i => by simp only [hall r_i, ↓reduceIte]
  simp_rw [h1]
  exact (prot.coinDist i).sum_one

/-- At full length `prot.C`, `partyPrefixProb` coincides with `partyProb`. -/
theorem partyPrefixProb_full {k : Nat} {α : Type*}
    (prot : PrivCoinProtocol k α) (i : Fin k) (a : α) (τ : Fin prot.C → Bool) :
    partyPrefixProb prot i a le_rfl τ = prot.partyProb i a τ := by
  classical
  unfold partyPrefixProb PrivCoinProtocol.partyProb probEvent
  refine Finset.sum_congr rfl fun r_i _ => ?_
  have hiff : agreesPrefix prot i a r_i le_rfl τ ↔ prot.agrees i a r_i τ := by
    constructor
    · intro h t hown; exact h t t.isLt hown
    · intro h t _ hown; exact h t hown
  simp [hiff]

-- Helper: `agreesPrefix` on `Fin.snoc h b` for a non-owner `i ≠ owner m`.
private theorem agreesPrefix_snoc_of_ne {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    {i : Fin k} (a : α) (r_i : prot.PrivCoin i) {m : Nat} (hm : m + 1 ≤ prot.C)
    (hne : prot.owner ⟨m, hm⟩ ≠ i) (h : Fin m → Bool) (b : Bool) :
    agreesPrefix prot i a r_i hm (Fin.snoc (α := fun _ => Bool) h b) ↔
      agreesPrefix prot i a r_i (Nat.le_of_succ_le hm) h := by
  constructor
  · intro hsn t ht hown
    have h1 := hsn t (Nat.lt_succ_of_lt ht) hown
    have hlhs : Fin.snoc (α := fun _ => Bool) h b ⟨t.1, Nat.lt_succ_of_lt ht⟩ = h ⟨t.1, ht⟩ :=
      Fin.snoc_castSucc (α := fun _ => Bool) b h ⟨t.1, ht⟩
    have hrhs : (fun j : Fin t.1 =>
        Fin.snoc (α := fun _ => Bool) h b ⟨j.1, j.2.trans (Nat.lt_succ_of_lt ht)⟩) =
        (fun j : Fin t.1 => h ⟨j.1, j.2.trans ht⟩) := by
      funext j; exact Fin.snoc_castSucc (α := fun _ => Bool) b h ⟨j.1, j.2.trans ht⟩
    rwa [hlhs, hrhs] at h1
  · intro hpre t ht hown
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | hlast
    · have h1 := hpre t hlt hown
      have hlhs : Fin.snoc (α := fun _ => Bool) h b ⟨t.1, ht⟩ = h ⟨t.1, hlt⟩ :=
        Fin.snoc_castSucc (α := fun _ => Bool) b h ⟨t.1, hlt⟩
      have hrhs : (fun j : Fin t.1 =>
          Fin.snoc (α := fun _ => Bool) h b ⟨j.1, j.2.trans ht⟩) =
          (fun j : Fin t.1 => h ⟨j.1, j.2.trans hlt⟩) := by
        funext j; exact Fin.snoc_castSucc (α := fun _ => Bool) b h ⟨j.1, j.2.trans hlt⟩
      rwa [hlhs, hrhs]
    · exfalso
      have hteq : t = ⟨m, hm⟩ := Fin.ext hlast
      exact hne (hteq ▸ hown)

-- Helper: `agreesPrefix` on `Fin.snoc h b` for the owner `i = owner m`.
private theorem agreesPrefix_snoc_owner {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (a : α) {m : Nat} (hm : m + 1 ≤ prot.C) (r_i : prot.PrivCoin (prot.owner ⟨m, hm⟩))
    (h : Fin m → Bool) (b : Bool) :
    agreesPrefix prot (prot.owner ⟨m, hm⟩) a r_i hm (Fin.snoc (α := fun _ => Bool) h b) ↔
      agreesPrefix prot (prot.owner ⟨m, hm⟩) a r_i (Nat.le_of_succ_le hm) h ∧
        b = prot.step ⟨m, hm⟩ a r_i h := by
  constructor
  · intro hsn
    refine ⟨fun t ht hown => ?_, ?_⟩
    · have h1 := hsn t (Nat.lt_succ_of_lt ht) hown
      have hlhs : Fin.snoc (α := fun _ => Bool) h b ⟨t.1, Nat.lt_succ_of_lt ht⟩ = h ⟨t.1, ht⟩ :=
        Fin.snoc_castSucc (α := fun _ => Bool) b h ⟨t.1, ht⟩
      have hrhs : (fun j : Fin t.1 =>
          Fin.snoc (α := fun _ => Bool) h b ⟨j.1, j.2.trans (Nat.lt_succ_of_lt ht)⟩) =
          (fun j : Fin t.1 => h ⟨j.1, j.2.trans ht⟩) := by
        funext j; exact Fin.snoc_castSucc (α := fun _ => Bool) b h ⟨j.1, j.2.trans ht⟩
      rwa [hlhs, hrhs] at h1
    · have h1 := hsn ⟨m, hm⟩ (Nat.lt_succ_self m) rfl
      have hlhs : Fin.snoc (α := fun _ => Bool) h b ⟨m, Nat.lt_succ_self m⟩ = b :=
        Fin.snoc_last (α := fun _ => Bool) b h
      have hrhs : (fun j : Fin m =>
          Fin.snoc (α := fun _ => Bool) h b ⟨j.1, j.2.trans (Nat.lt_succ_self m)⟩) = h := by
        funext j; exact Fin.snoc_castSucc (α := fun _ => Bool) b h j
      rwa [hlhs, hrhs] at h1
  · rintro ⟨hpre, hbit⟩ t ht hown
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | hlast
    · have h1 := hpre t hlt hown
      have hlhs : Fin.snoc (α := fun _ => Bool) h b ⟨t.1, ht⟩ = h ⟨t.1, hlt⟩ :=
        Fin.snoc_castSucc (α := fun _ => Bool) b h ⟨t.1, hlt⟩
      have hrhs : (fun j : Fin t.1 =>
          Fin.snoc (α := fun _ => Bool) h b ⟨j.1, j.2.trans ht⟩) =
          (fun j : Fin t.1 => h ⟨j.1, j.2.trans hlt⟩) := by
        funext j; exact Fin.snoc_castSucc (α := fun _ => Bool) b h ⟨j.1, j.2.trans hlt⟩
      rwa [hlhs, hrhs]
    · have hteq : t = ⟨m, hm⟩ := Fin.ext hlast
      subst hteq
      have hlhs : Fin.snoc (α := fun _ => Bool) h b ⟨m, ht⟩ = b :=
        Fin.snoc_last (α := fun _ => Bool) b h
      have hrhs : (fun j : Fin m =>
          Fin.snoc (α := fun _ => Bool) h b ⟨j.1, j.2.trans ht⟩) = h := by
        funext j; exact Fin.snoc_castSucc (α := fun _ => Bool) b h j
      rw [hlhs, hrhs]
      exact hbit

/-- Non-speaking players have invariant `partyPrefixProb` across round `m`. -/
theorem partyPrefixProb_snoc_ne {k : Nat} {α : Type*}
    (prot : PrivCoinProtocol k α) {i : Fin k} (a : α) {m : Nat} (hm : m + 1 ≤ prot.C)
    (hne : prot.owner ⟨m, hm⟩ ≠ i) (h : Fin m → Bool) (b : Bool) :
    partyPrefixProb prot i a hm (Fin.snoc h b) =
      partyPrefixProb prot i a (Nat.le_of_succ_le hm) h := by
  classical
  unfold partyPrefixProb probEvent
  refine Finset.sum_congr rfl fun r_i _ => ?_
  simp [agreesPrefix_snoc_of_ne prot a r_i hm hne h b]

/-- Speaking player's next-bit weights sum to `partyPrefixProb` at the previous prefix. -/
theorem partyPrefixProb_sum_next {k : Nat} {α : Type*}
    (prot : PrivCoinProtocol k α) (a : α) {m : Nat} (hm : m + 1 ≤ prot.C) (h : Fin m → Bool) :
    ∑ b : Bool, partyPrefixProb prot (prot.owner ⟨m, hm⟩) a hm (Fin.snoc h b) =
      partyPrefixProb prot (prot.owner ⟨m, hm⟩) a (Nat.le_of_succ_le hm) h := by
  classical
  unfold partyPrefixProb probEvent
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r_i _ => ?_
  rw [Fintype.sum_bool]
  simp_rw [agreesPrefix_snoc_owner prot a hm r_i h]
  by_cases hpre : agreesPrefix prot (prot.owner ⟨m, hm⟩) a r_i (Nat.le_of_succ_le hm) h
  · cases hst : prot.step ⟨m, hm⟩ a r_i h <;> simp [hpre, hst]
  · simp [hpre]

/-- **Prefix Rectangle-Product Factorization (`[KPW21-E3]`):**
For any `m ≤ prot.C`, input `x`, and prefix `h : Fin m → Bool`, the prefix transcript
probability factorizes as `∏ i, q_i^{(m)}(x_i, h)`. -/
theorem privCoinProtocol_prefix_rect {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x : Fin k → α) {m : Nat} (hm : m ≤ prot.C) (h : Fin m → Bool) :
    (mapProbDist (fun r => prot.evalPrefix x r m hm)
      (piProbDist prot.PrivCoin prot.coinDist)).p h =
      ∏ i : Fin k, partyPrefixProb prot i (x i) hm h := by
  classical
  unfold mapProbDist piProbDist partyPrefixProb probEvent
  dsimp only
  have hterm : ∀ r : (∀ i, prot.PrivCoin i),
      (if prot.evalPrefix x r m hm = h then ∏ i : Fin k, (prot.coinDist i).p (r i) else 0) =
        ∏ i : Fin k, (if agreesPrefix prot i (x i) (r i) hm h then
          (prot.coinDist i).p (r i) else 0) := by
    intro r
    by_cases hrun : prot.evalPrefix x r m hm = h
    · have hall := (evalPrefix_eq_iff_agreesPrefix prot x r m hm h).mp hrun
      simp only [hrun, ↓reduceIte]
      exact Finset.prod_congr rfl fun i _ => by simp [hall i]
    · have hnot : ¬ ∀ i : Fin k, agreesPrefix prot i (x i) (r i) hm h :=
        fun hall => hrun ((evalPrefix_eq_iff_agreesPrefix prot x r m hm h).mpr hall)
      push Not at hnot
      rcases hnot with ⟨i₀, hi₀⟩
      simp only [hrun, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hterm]
  rw [Fintype.prod_sum
    (fun i r_i => if agreesPrefix prot i (x i) r_i hm h then (prot.coinDist i).p r_i else 0)]

/-- Conditional next-bit distribution `D^b_h : ProbDist Bool` of player `owner m` on input bit
`b` given prefix `h : Fin m → Bool` (depends only on `(h, b)` by rectangle factorization). -/
noncomputable def condNextBitDist {k : Nat} (prot : PrivCoinProtocol k Bool)
    {m : Nat} (hm : m + 1 ≤ prot.C) (h : Fin m → Bool) (b : Bool) : ProbDist Bool :=
  let i := prot.owner ⟨m, hm⟩
  let q := partyPrefixProb prot i b (Nat.le_of_succ_le hm) h
  if hpos : 0 < q then
    { p := fun bit => partyPrefixProb prot i b hm (Fin.snoc h bit) / q
      nonneg := fun bit => div_nonneg (partyPrefixProb_nonneg prot i b hm _) hpos.le
      sum_one := by
        rw [← Finset.sum_div, partyPrefixProb_sum_next prot b hm h, div_self hpos.ne'] }
  else
    diracProbDist false

/-- Scaling `condNextBitDist` by `q_i^{(m)}(b, h)` recovers `q_i^{(m+1)}(b, snoc h bit)` exactly. -/
theorem mul_condNextBitDist_eq {k : Nat} (prot : PrivCoinProtocol k Bool)
    {m : Nat} (hm : m + 1 ≤ prot.C) (h : Fin m → Bool) (b bit : Bool) :
    partyPrefixProb prot (prot.owner ⟨m, hm⟩) b (Nat.le_of_succ_le hm) h *
        (condNextBitDist prot hm h b).p bit =
      partyPrefixProb prot (prot.owner ⟨m, hm⟩) b hm (Fin.snoc h bit) := by
  unfold condNextBitDist
  dsimp only
  split_ifs with hpos
  · exact mul_div_cancel₀ _ hpos.ne'
  · have hq0 : partyPrefixProb prot (prot.owner ⟨m, hm⟩) b (Nat.le_of_succ_le hm) h = 0 :=
      le_antisymm (le_of_not_gt hpos) (partyPrefixProb_nonneg prot _ _ _ _)
    have hsum := partyPrefixProb_sum_next prot b hm h
    rw [hq0] at hsum
    have hnext0 : partyPrefixProb prot (prot.owner ⟨m, hm⟩) b hm (Fin.snoc h bit) = 0 :=
      le_antisymm (hsum ▸ Finset.single_le_sum
        (fun x _ => partyPrefixProb_nonneg prot _ _ hm (Fin.snoc h x)) (Finset.mem_univ bit))
        (partyPrefixProb_nonneg prot _ _ hm _)
    rw [hq0, zero_mul, hnext0]

/-- Per-player local clean-simulation weights `(u, v₀, v₁)` at prefix `h : Fin m → Bool`:
- `u` is the input-independent weight of agreeing with `h` while not yet having observed;
- `v₀` (`v₁`) is the weight of agreeing with `h` while having observed `false` (`true`). -/
structure CleanWeights where
  -- Weight of remaining unobserved (`obs_i = false`), independent of input bit.
  u : ℝ
  -- Weight of having observed input bit `false`.
  v₀ : ℝ
  -- Weight of having observed input bit `true`.
  v₁ : ℝ

/-- Select the observed weight `v₀` or `v₁` for input bit `b : Bool`. -/
def CleanWeights.v (w : CleanWeights) (b : Bool) : ℝ :=
  if b then w.v₁ else w.v₀

/-- Select the local weight for input bit `b` and observation flag `obs : Bool`. -/
def CleanWeights.atObs (w : CleanWeights) (b obs : Bool) : ℝ :=
  if obs then w.v b else w.u

/-- Local invariance conditions for `CleanWeights` at `(prot, i, hm, h)`. -/
def CleanWeights.Valid {k : Nat} (prot : PrivCoinProtocol k Bool) (i : Fin k)
    {m : Nat} (hm : m ≤ prot.C) (h : Fin m → Bool) (w : CleanWeights) : Prop :=
  0 ≤ w.u ∧ 0 ≤ w.v₀ ∧ 0 ≤ w.v₁ ∧
    (w.u + w.v₀ = partyPrefixProb prot i false hm h) ∧
    (w.u + w.v₁ = partyPrefixProb prot i true hm h) ∧
    (w.v₀ = 0 ∨ w.v₁ = 0)

-- Compute prior observation fraction `p_b = v_b / (u + v_b) ∈ [0, 1]`.
private noncomputable def priorObsProb (u v : ℝ) : ℝ :=
  if 0 < u + v then v / (u + v) else 0

private theorem priorObsProb_bounds {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ priorObsProb u v ∧ priorObsProb u v ≤ 1 := by
  unfold priorObsProb
  split_ifs with hpos
  · exact ⟨div_nonneg hv hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem one_sub_priorObsProb_mul {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 - priorObsProb u v) * (u + v) = u := by
  unfold priorObsProb
  split_ifs with hpos
  · field_simp [hpos.ne']; ring
  · have h0 : u + v = 0 := le_antisymm (le_of_not_gt hpos) (add_nonneg hu hv)
    have hu0 : u = 0 := by linarith
    rw [h0, hu0, mul_zero]

private theorem priorObsProb_mul {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    priorObsProb u v * (u + v) = v := by
  unfold priorObsProb
  split_ifs with hpos
  · exact div_mul_cancel₀ v hpos.ne'
  · have h0 : u + v = 0 := le_antisymm (le_of_not_gt hpos) (add_nonneg hu hv)
    have hv0 : v = 0 := by linarith
    rw [h0, hv0, mul_zero]

/-- One-round causal clean transition parameters for the speaking player at prefix `h`:
observation flip probability `δ ∈ [0, 1]`, unobserved bit law `dUnobs`, and observed bit law
`dObs b` for input `b`, constructed via repaired `Lemma 13` with zero division-by-zero. -/
structure CleanStepKernel where
  -- Probability of observing input bit when previously unobserved (depends only on prefix `h`).
  delta : ℝ
  -- Lower bound `0 ≤ delta`.
  delta_nonneg : 0 ≤ delta
  -- Upper bound `delta ≤ 1`.
  delta_le_one : delta ≤ 1
  -- Next-bit distribution when player remains unobserved (independent of input bit).
  dUnobs : ProbDist Bool
  -- Next-bit distribution when player has observed input bit `b`.
  dObs : Bool → ProbDist Bool

-- Build `(nextKernel, nextWeights)` for the speaking player given current `CleanWeights`.
private noncomputable def cleanStepAux {k : Nat} (prot : PrivCoinProtocol k Bool)
    {m : Nat} (hm : m + 1 ≤ prot.C) (h : Fin m → Bool)
    (w : CleanWeights) (hw : 0 ≤ w.u ∧ 0 ≤ w.v₀ ∧ 0 ≤ w.v₁) :
    CleanStepKernel × (Bool → CleanWeights) :=
  let D₀ := condNextBitDist prot hm h false
  let D₁ := condNextBitDist prot hm h true
  if _hv₁ : w.v₁ = 0 then
    let hα := priorObsProb_bounds hw.1 hw.2.1
    let dec := kpw21_lemma13_subdist D₀ D₁ hα.1 hα.2
    let kern : CleanStepKernel :=
      { delta := dec.delta
        delta_nonneg := dec.delta_bounds.1
        delta_le_one := dec.delta_bounds.2
        dUnobs := normalizeSubDist dec.dSh dec.dSh_nonneg
        dObs := fun b => if b then normalizeSubDist dec.r₁ dec.r₁_nonneg
                         else normalizeSubDist dec.r₀ dec.r₀_nonneg }
    let nextW : Bool → CleanWeights := fun bit =>
      { u := w.u * dec.dSh bit
        v₀ := (w.u + w.v₀) * dec.r₀ bit
        v₁ := w.u * dec.r₁ bit }
    (kern, nextW)
  else
    let hα := priorObsProb_bounds hw.1 hw.2.2
    let dec := kpw21_lemma13_subdist D₁ D₀ hα.1 hα.2
    let kern : CleanStepKernel :=
      { delta := dec.delta
        delta_nonneg := dec.delta_bounds.1
        delta_le_one := dec.delta_bounds.2
        dUnobs := normalizeSubDist dec.dSh dec.dSh_nonneg
        dObs := fun b => if b then normalizeSubDist dec.r₀ dec.r₀_nonneg
                         else normalizeSubDist dec.r₁ dec.r₁_nonneg }
    let nextW : Bool → CleanWeights := fun bit =>
      { u := w.u * dec.dSh bit
        v₀ := w.u * dec.r₁ bit
        v₁ := (w.u + w.v₁) * dec.r₀ bit }
    (kern, nextW)

/-- Joint probability mass assigned by a `CleanStepKernel` to `(nextBit, nextObs)` given prior
observation state `obs` and player input `b`. Note `obs = true` stays `true` permanently. -/
noncomputable def CleanStepKernel.transProb (K : CleanStepKernel)
    (b obs : Bool) (bit nextObs : Bool) : ℝ :=
  if obs then
    if nextObs then (K.dObs b).p bit else 0
  else
    if nextObs then K.delta * (K.dObs b).p bit else (1 - K.delta) * K.dUnobs.p bit

/-- `CleanStepKernel.transProb` is nonnegative. -/
theorem CleanStepKernel.transProb_nonneg (K : CleanStepKernel) (b obs bit nextObs : Bool) :
    0 ≤ K.transProb b obs bit nextObs := by
  unfold CleanStepKernel.transProb
  cases obs <;> cases nextObs <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact mul_nonneg (sub_nonneg.mpr K.delta_le_one) (K.dUnobs.nonneg bit)
  · exact mul_nonneg K.delta_nonneg ((K.dObs b).nonneg bit)
  · exact le_rfl
  · exact (K.dObs b).nonneg bit

/-- `CleanStepKernel.transProb` sums to `1` over `(bit, nextObs) : Bool × Bool`. -/
theorem CleanStepKernel.sum_transProb (K : CleanStepKernel) (b obs : Bool) :
    ∑ p : Bool × Bool, K.transProb b obs p.1 p.2 = 1 := by
  have h1 := K.dUnobs.sum_one
  have h2 := (K.dObs b).sum_one
  rw [Fintype.sum_bool] at h1 h2
  rw [Fintype.sum_prod_type]
  cases obs
  · simp_rw [Fintype.sum_bool]
    unfold CleanStepKernel.transProb
    simp only [Bool.false_eq_true, ↓reduceIte]
    linear_combination (1 - K.delta) * h1 + K.delta * h2
  · simp_rw [Fintype.sum_bool]
    unfold CleanStepKernel.transProb
    simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    exact h2

-- Key one-step algebraic verification: pushing `(w.u, w.v b)` through `K.transProb` gives `nextW`.
private theorem cleanStepAux_valid_and_push {k : Nat} (prot : PrivCoinProtocol k Bool)
    {m : Nat} (hm : m + 1 ≤ prot.C) (h : Fin m → Bool)
    (w : CleanWeights) (hw : w.Valid prot (prot.owner ⟨m, hm⟩) (Nat.le_of_succ_le hm) h) :
    let res := cleanStepAux prot hm h w ⟨hw.1, hw.2.1, hw.2.2.1⟩
    (∀ bit, (res.2 bit).Valid prot (prot.owner ⟨m, hm⟩) hm (Fin.snoc h bit)) ∧
    (∀ b bit nextObs,
      ∑ obs : Bool, w.atObs b obs * res.1.transProb b obs bit nextObs =
        (res.2 bit).atObs b nextObs) := by
  dsimp only [cleanStepAux]
  rcases hw with ⟨hu, hv₀, hv₁, hq₀, hq₁, hdisj⟩
  split_ifs with hv1z
  · set D₀ := condNextBitDist prot hm h false
    set D₁ := condNextBitDist prot hm h true
    set α := priorObsProb w.u w.v₀
    have hα := priorObsProb_bounds hu hv₀
    set dec := kpw21_lemma13_subdist D₀ D₁ hα.1 hα.2
    have h1a : (1 - α) * (w.u + w.v₀) = w.u := one_sub_priorObsProb_mul hu hv₀
    have hdsh_mul : ∀ bit, (1 - dec.delta) * (normalizeSubDist dec.dSh dec.dSh_nonneg).p bit =
        dec.dSh bit := fun bit => by
      rw [← dec.sum_dSh]; exact mul_normalizeSubDist_eq dec.dSh dec.dSh_nonneg bit
    have hr₀_mul : ∀ bit, (1 - (1 - α) * (1 - dec.delta)) *
        (normalizeSubDist dec.r₀ dec.r₀_nonneg).p bit = dec.r₀ bit := fun bit => by
      rw [← dec.sum_r₀]; exact mul_normalizeSubDist_eq dec.r₀ dec.r₀_nonneg bit
    have hr₁_mul : ∀ bit, dec.delta * (normalizeSubDist dec.r₁ dec.r₁_nonneg).p bit =
        dec.r₁ bit := fun bit => by
      rw [← dec.sum_r₁]; exact mul_normalizeSubDist_eq dec.r₁ dec.r₁_nonneg bit
    constructor
    · intro bit
      refine ⟨mul_nonneg hu (dec.dSh_nonneg bit),
        mul_nonneg (add_nonneg hu hv₀) (dec.r₀_nonneg bit),
        mul_nonneg hu (dec.r₁_nonneg bit), ?_, ?_, ?_⟩
      · calc w.u * dec.dSh bit + (w.u + w.v₀) * dec.r₀ bit
            = ((1 - α) * (w.u + w.v₀)) * dec.dSh bit + (w.u + w.v₀) * dec.r₀ bit := by
                rw [h1a]
          _ = (w.u + w.v₀) * ((1 - α) * dec.dSh bit + dec.r₀ bit) := by ring
          _ = partyPrefixProb prot (prot.owner ⟨m, hm⟩) false (Nat.le_of_succ_le hm) h *
                D₀.p bit := by rw [← dec.eq_D₀ bit, hq₀]
          _ = partyPrefixProb prot (prot.owner ⟨m, hm⟩) false hm (Fin.snoc h bit) :=
                mul_condNextBitDist_eq prot hm h false bit
      · calc w.u * dec.dSh bit + w.u * dec.r₁ bit
            = (w.u + w.v₁) * (dec.dSh bit + dec.r₁ bit) := by rw [hv1z]; ring
          _ = partyPrefixProb prot (prot.owner ⟨m, hm⟩) true (Nat.le_of_succ_le hm) h *
                D₁.p bit := by rw [← dec.eq_D₁ bit, hq₁]
          _ = partyPrefixProb prot (prot.owner ⟨m, hm⟩) true hm (Fin.snoc h bit) :=
                mul_condNextBitDist_eq prot hm h true bit
      · rcases dec.disjoint bit with h0 | h1
        · left; exact mul_eq_zero_of_right _ h0
        · right; exact mul_eq_zero_of_right _ h1
    · intro b bit nextObs
      rw [Fintype.sum_bool]
      cases b <;> cases nextObs
      · simp only [CleanWeights.atObs, CleanWeights.v, CleanStepKernel.transProb,
          Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
        exact congrArg (w.u * ·) (hdsh_mul bit)
      · simp only [CleanWeights.atObs, CleanWeights.v, CleanStepKernel.transProb,
          Bool.false_eq_true, ↓reduceIte]
        have hcoeff : w.v₀ + w.u * dec.delta =
            (w.u + w.v₀) * (1 - (1 - α) * (1 - dec.delta)) := by
          have : (w.u + w.v₀) * (1 - (1 - α) * (1 - dec.delta)) =
              (w.u + w.v₀) - ((1 - α) * (w.u + w.v₀)) * (1 - dec.delta) := by ring
          rw [this, h1a]; ring
        calc w.v₀ * (normalizeSubDist dec.r₀ dec.r₀_nonneg).p bit +
              w.u * (dec.delta * (normalizeSubDist dec.r₀ dec.r₀_nonneg).p bit)
            = (w.v₀ + w.u * dec.delta) * (normalizeSubDist dec.r₀ dec.r₀_nonneg).p bit := by ring
          _ = (w.u + w.v₀) * ((1 - (1 - α) * (1 - dec.delta)) *
                (normalizeSubDist dec.r₀ dec.r₀_nonneg).p bit) := by rw [hcoeff, mul_assoc]
          _ = (w.u + w.v₀) * dec.r₀ bit := by rw [hr₀_mul bit]
      · simp only [CleanWeights.atObs, CleanWeights.v, CleanStepKernel.transProb,
          Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
        exact congrArg (w.u * ·) (hdsh_mul bit)
      · simp only [CleanWeights.atObs, CleanWeights.v, CleanStepKernel.transProb,
          Bool.false_eq_true, ↓reduceIte, hv1z, zero_mul, zero_add]
        exact congrArg (w.u * ·) (hr₁_mul bit)
  · have hv0z : w.v₀ = 0 := hdisj.resolve_right hv1z
    set D₀ := condNextBitDist prot hm h false
    set D₁ := condNextBitDist prot hm h true
    set α := priorObsProb w.u w.v₁
    have hα := priorObsProb_bounds hu hv₁
    set dec := kpw21_lemma13_subdist D₁ D₀ hα.1 hα.2
    have h1a : (1 - α) * (w.u + w.v₁) = w.u := one_sub_priorObsProb_mul hu hv₁
    have hdsh_mul : ∀ bit, (1 - dec.delta) * (normalizeSubDist dec.dSh dec.dSh_nonneg).p bit =
        dec.dSh bit := fun bit => by
      rw [← dec.sum_dSh]; exact mul_normalizeSubDist_eq dec.dSh dec.dSh_nonneg bit
    have hr₀_mul : ∀ bit, (1 - (1 - α) * (1 - dec.delta)) *
        (normalizeSubDist dec.r₀ dec.r₀_nonneg).p bit = dec.r₀ bit := fun bit => by
      rw [← dec.sum_r₀]; exact mul_normalizeSubDist_eq dec.r₀ dec.r₀_nonneg bit
    have hr₁_mul : ∀ bit, dec.delta * (normalizeSubDist dec.r₁ dec.r₁_nonneg).p bit =
        dec.r₁ bit := fun bit => by
      rw [← dec.sum_r₁]; exact mul_normalizeSubDist_eq dec.r₁ dec.r₁_nonneg bit
    constructor
    · intro bit
      refine ⟨mul_nonneg hu (dec.dSh_nonneg bit),
        mul_nonneg hu (dec.r₁_nonneg bit),
        mul_nonneg (add_nonneg hu hv₁) (dec.r₀_nonneg bit), ?_, ?_, ?_⟩
      · calc w.u * dec.dSh bit + w.u * dec.r₁ bit
            = (w.u + w.v₀) * (dec.dSh bit + dec.r₁ bit) := by rw [hv0z]; ring
          _ = partyPrefixProb prot (prot.owner ⟨m, hm⟩) false (Nat.le_of_succ_le hm) h *
                D₀.p bit := by rw [← dec.eq_D₁ bit, hq₀]
          _ = partyPrefixProb prot (prot.owner ⟨m, hm⟩) false hm (Fin.snoc h bit) :=
                mul_condNextBitDist_eq prot hm h false bit
      · calc w.u * dec.dSh bit + (w.u + w.v₁) * dec.r₀ bit
            = ((1 - α) * (w.u + w.v₁)) * dec.dSh bit + (w.u + w.v₁) * dec.r₀ bit := by
                rw [h1a]
          _ = (w.u + w.v₁) * ((1 - α) * dec.dSh bit + dec.r₀ bit) := by ring
          _ = partyPrefixProb prot (prot.owner ⟨m, hm⟩) true (Nat.le_of_succ_le hm) h *
                D₁.p bit := by rw [← dec.eq_D₀ bit, hq₁]
          _ = partyPrefixProb prot (prot.owner ⟨m, hm⟩) true hm (Fin.snoc h bit) :=
                mul_condNextBitDist_eq prot hm h true bit
      · rcases dec.disjoint bit with h0 | h1
        · right; exact mul_eq_zero_of_right _ h0
        · left; exact mul_eq_zero_of_right _ h1
    · intro b bit nextObs
      rw [Fintype.sum_bool]
      cases b <;> cases nextObs
      · simp only [CleanWeights.atObs, CleanWeights.v, CleanStepKernel.transProb,
          Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
        exact congrArg (w.u * ·) (hdsh_mul bit)
      · simp only [CleanWeights.atObs, CleanWeights.v, CleanStepKernel.transProb,
          Bool.false_eq_true, ↓reduceIte, hv0z, zero_mul, zero_add]
        exact congrArg (w.u * ·) (hr₁_mul bit)
      · simp only [CleanWeights.atObs, CleanWeights.v, CleanStepKernel.transProb,
          Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
        exact congrArg (w.u * ·) (hdsh_mul bit)
      · simp only [CleanWeights.atObs, CleanWeights.v, CleanStepKernel.transProb,
          Bool.false_eq_true, ↓reduceIte]
        have hcoeff : w.v₁ + w.u * dec.delta =
            (w.u + w.v₁) * (1 - (1 - α) * (1 - dec.delta)) := by
          have : (w.u + w.v₁) * (1 - (1 - α) * (1 - dec.delta)) =
              (w.u + w.v₁) - ((1 - α) * (w.u + w.v₁)) * (1 - dec.delta) := by ring
          rw [this, h1a]; ring
        calc w.v₁ * (normalizeSubDist dec.r₀ dec.r₀_nonneg).p bit +
              w.u * (dec.delta * (normalizeSubDist dec.r₀ dec.r₀_nonneg).p bit)
            = (w.v₁ + w.u * dec.delta) * (normalizeSubDist dec.r₀ dec.r₀_nonneg).p bit := by ring
          _ = (w.u + w.v₁) * ((1 - (1 - α) * (1 - dec.delta)) *
                (normalizeSubDist dec.r₀ dec.r₀_nonneg).p bit) := by rw [hcoeff, mul_assoc]
          _ = (w.u + w.v₁) * dec.r₀ bit := by rw [hr₀_mul bit]

/-- Recursive construction of valid per-player `CleanWeights` for every player `i : Fin k` and
prefix `h : Fin m → Bool` (`m ≤ prot.C`). -/
noncomputable def cleanWeightsRec {k : Nat} (prot : PrivCoinProtocol k Bool) :
    (m : Nat) → (hm : m ≤ prot.C) → (h : Fin m → Bool) → (i : Fin k) →
      {w : CleanWeights // w.Valid prot i hm h}
  | 0, _, h, i =>
      ⟨{ u := 1, v₀ := 0, v₁ := 0 },
        ⟨zero_le_one, le_rfl, le_rfl,
          by simp [partyPrefixProb_zero prot i false h],
          by simp [partyPrefixProb_zero prot i true h],
          Or.inl rfl⟩⟩
  | m + 1, hm, h, i =>
      let hprev : Fin m → Bool := fun j => h j.castSucc
      let bit : Bool := h (Fin.last m)
      have hsnoc : Fin.snoc hprev bit = h := by
        funext j
        induction j using Fin.lastCases with
        | cast j => simp [hprev, Fin.snoc_castSucc]
        | last => simp [bit, Fin.snoc_last]
      let prev := cleanWeightsRec prot m (Nat.le_of_succ_le hm) hprev i
      if hown : prot.owner ⟨m, hm⟩ = i then
        let step := cleanStepAux prot hm hprev prev.1
          ⟨prev.2.1, prev.2.2.1, prev.2.2.2.1⟩
        ⟨step.2 bit, by
          have hv := (cleanStepAux_valid_and_push prot hm hprev prev.1 (hown ▸ prev.2)).1 bit
          rw [hsnoc] at hv
          exact hown ▸ hv⟩
      else
        ⟨prev.1, by
          rcases prev.2 with ⟨hu, hv₀, hv₁, hq₀, hq₁, hdisj⟩
          refine ⟨hu, hv₀, hv₁, ?_, ?_, hdisj⟩
          · rw [← hsnoc, partyPrefixProb_snoc_ne prot false hm hown hprev bit]; exact hq₀
          · rw [← hsnoc, partyPrefixProb_snoc_ne prot true hm hown hprev bit]; exact hq₁⟩

/-- The clean step kernel at round `m` (`hm : m + 1 ≤ prot.C`) and prefix `h : Fin m → Bool`,
depending **only** on the transcript prefix `h` (not on any player's input). -/
noncomputable def cleanStepKernel {k : Nat} (prot : PrivCoinProtocol k Bool)
    {m : Nat} (hm : m + 1 ≤ prot.C) (h : Fin m → Bool) : CleanStepKernel :=
  let i := prot.owner ⟨m, hm⟩
  let prev := cleanWeightsRec prot m (Nat.le_of_succ_le hm) h i
  (cleanStepAux prot hm h prev.1 ⟨prev.2.1, prev.2.2.1, prev.2.2.2.1⟩).1

/-- Causal round-by-round simultaneous clean simulation distribution
`cleanSimPrefixDist prot x m hm : ProbDist ((Fin m → Bool) × (Fin k → Bool))`, executing one
speaking player's `cleanStepKernel` per round starting from `obs = fun _ => false`. -/
noncomputable def cleanSimPrefixDist {k : Nat} (prot : PrivCoinProtocol k Bool)
    (x : Fin k → Bool) :
    (m : Nat) → (hm : m ≤ prot.C) → ProbDist ((Fin m → Bool) × (Fin k → Bool))
  | 0, _ =>
      let _ := Classical.decEq ((Fin 0 → Bool) × (Fin k → Bool))
      diracProbDist (Fin.elim0, fun _ => false)
  | m + 1, hm =>
      let prevD := cleanSimPrefixDist prot x m (Nat.le_of_succ_le hm)
      let i := prot.owner ⟨m, hm⟩
      let stepK : (Fin m → Bool) × (Fin k → Bool) →
          ProbDist ((Fin (m + 1) → Bool) × (Fin k → Bool)) := fun ⟨h, obs⟩ =>
        let K := cleanStepKernel prot hm h
        let pairD : ProbDist (Bool × Bool) :=
          { p := fun p => K.transProb (x i) (obs i) p.1 p.2
            nonneg := fun p => K.transProb_nonneg (x i) (obs i) p.1 p.2
            sum_one := K.sum_transProb (x i) (obs i) }
        mapProbDist (fun p => (Fin.snoc h p.1, Function.update obs i p.2)) pairD
      bindProbDist prevD stepK

/-- Full simultaneous clean simulation distribution on `(Fin prot.C → Bool) × (Fin k → Bool)`. -/
noncomputable def cleanSimDist {k : Nat} (prot : PrivCoinProtocol k Bool)
    (x : Fin k → Bool) : ProbDist ((Fin prot.C → Bool) × (Fin k → Bool)) :=
  cleanSimPrefixDist prot x prot.C le_rfl

/-- **Exact Product-Weight Invariant (`cleanSimPrefixDist_eq_prod`):**
At every round `m ≤ prot.C`, for every input `x : Fin k → Bool`, prefix `h : Fin m → Bool`,
and observation vector `obs : Fin k → Bool`,
`cleanSimPrefixDist prot x m hm (h, obs) = ∏ i, (cleanWeightsRec prot m hm h i).1.atObs (x i) (obs i)`. -/
theorem cleanSimPrefixDist_eq_prod {k : Nat} (prot : PrivCoinProtocol k Bool)
    (x : Fin k → Bool) :
    ∀ (m : Nat) (hm : m ≤ prot.C) (h : Fin m → Bool) (obs : Fin k → Bool),
      (cleanSimPrefixDist prot x m hm).p (h, obs) =
        ∏ i : Fin k, (cleanWeightsRec prot m hm h i).1.atObs (x i) (obs i)
  | 0, _, h, obs => by
      classical
      unfold cleanSimPrefixDist diracProbDist
      dsimp only
      have hh : h = Fin.elim0 := funext fun j => Fin.elim0 j
      by_cases hobs : obs = fun _ => false
      · have hpeq : (h, obs) = (Fin.elim0, fun _ => false) := Prod.ext hh hobs
        simp only [hpeq, ↓reduceIte]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        simp [cleanWeightsRec, CleanWeights.atObs, hobs]
      · have hpne : (h, obs) ≠ (Fin.elim0, fun _ => false) := fun heq => hobs (Prod.mk.inj heq).2
        simp only [hpne, ↓reduceIte]
        have hex : ∃ i : Fin k, obs i = true := by
          by_contra hall; push Not at hall
          exact hobs (funext fun i => Bool.eq_false_iff.mpr (hall i))
        rcases hex with ⟨i₀, hi₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by simp [cleanWeightsRec, CleanWeights.atObs, CleanWeights.v, hi₀])
  | m + 1, hm, h, obs => by
      classical
      let hprev : Fin m → Bool := fun j => h j.castSucc
      let bit : Bool := h (Fin.last m)
      have hsnoc : Fin.snoc hprev bit = h := by
        funext j
        induction j using Fin.lastCases with
        | cast j => simp [hprev, Fin.snoc_castSucc]
        | last => simp [bit, Fin.snoc_last]
      let i₀ := prot.owner ⟨m, hm⟩
      let K := cleanStepKernel prot hm hprev
      have ih := cleanSimPrefixDist_eq_prod prot x m (Nat.le_of_succ_le hm)
      unfold cleanSimPrefixDist bindProbDist mapProbDist
      dsimp only
      rw [Fintype.sum_prod_type]
      -- Only `h' = hprev` and `obs'` agreeing with `obs` off `i₀` contribute.
      have hsum_h : ∀ h' : Fin m → Bool,
          (∑ obs' : Fin k → Bool,
            (cleanSimPrefixDist prot x m (Nat.le_of_succ_le hm)).p (h', obs') *
              ∑ p : Bool × Bool,
                if (Fin.snoc h' p.1, Function.update obs' i₀ p.2) = (h, obs) then
                  (cleanStepKernel prot hm h').transProb (x i₀) (obs' i₀) p.1 p.2 else 0) =
          if h' = hprev then
            ∑ b_obs : Bool,
              (cleanSimPrefixDist prot x m (Nat.le_of_succ_le hm)).p
                (hprev, Function.update obs i₀ b_obs) *
                K.transProb (x i₀) b_obs bit (obs i₀)
          else 0 := by
        intro h'
        by_cases hh' : h' = hprev
        · subst hh'
          simp only [↓reduceIte]
          have hpair : ∀ obs' : Fin k → Bool,
              (∑ p : Bool × Bool,
                if (Fin.snoc hprev p.1, Function.update obs' i₀ p.2) = (h, obs) then
                  K.transProb (x i₀) (obs' i₀) p.1 p.2 else 0) =
              if ∀ j : Fin k, j ≠ i₀ → obs' j = obs j then
                K.transProb (x i₀) (obs' i₀) bit (obs i₀) else 0 := by
            intro obs'
            rw [Finset.sum_eq_single (bit, obs i₀)]
            · by_cases hrest : ∀ j : Fin k, j ≠ i₀ → obs' j = obs j
              · have hupd : Function.update obs' i₀ (obs i₀) = obs := by
                  funext j
                  by_cases hj : j = i₀
                  · subst hj; simp
                  · simp [Function.update_of_ne hj, hrest j hj]
                have htrue : (∀ j : Fin k, j ≠ i₀ → obs' j = obs j) ↔ True := iff_true_intro hrest
                rw [hsnoc, hupd]
                simp only [htrue, ↓reduceIte]
              · have hne : Function.update obs' i₀ (obs i₀) ≠ obs := by
                  intro heq; apply hrest; intro j hj
                  have := congrFun heq j; simpa [Function.update_of_ne hj] using this
                have hfalse : (∀ j : Fin k, j ≠ i₀ → obs' j = obs j) ↔ False := iff_false_intro hrest
                have hpne : (Fin.snoc hprev bit, Function.update obs' i₀ (obs i₀)) ≠ (h, obs) :=
                  fun heq => hne (Prod.mk.inj heq).2
                simp only [hpne, hfalse, ↓reduceIte]
            · rintro ⟨b1, b2⟩ _ hne
              have hpair_ne : (Fin.snoc hprev b1, Function.update obs' i₀ b2) ≠ (h, obs) := by
                intro heq
                apply hne
                have h1 : b1 = bit := by
                  have := congrFun (Prod.mk.inj heq).1 (Fin.last m)
                  simpa [Fin.snoc_last, bit] using this
                have h2 : b2 = obs i₀ := by
                  have := congrFun (Prod.mk.inj heq).2 i₀
                  simpa using this
                exact Prod.ext h1 h2
              simp only [hpair_ne, ↓reduceIte]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hpair_sum :
              (∑ obs' : Fin k → Bool,
                (cleanSimPrefixDist prot x m (Nat.le_of_succ_le hm)).p (hprev, obs') *
                  ∑ p : Bool × Bool,
                    if (Fin.snoc hprev p.1, Function.update obs' i₀ p.2) = (h, obs) then
                      (cleanStepKernel prot hm hprev).transProb (x i₀) (obs' i₀) p.1 p.2 else 0) =
              ∑ obs' : Fin k → Bool,
                (cleanSimPrefixDist prot x m (Nat.le_of_succ_le hm)).p (hprev, obs') *
                  (if ∀ j : Fin k, j ≠ i₀ → obs' j = obs j then
                    K.transProb (x i₀) (obs' i₀) bit (obs i₀) else 0) :=
            Finset.sum_congr rfl fun obs' _ => congrArg _ (hpair obs')
          rw [hpair_sum]
          have hsub : (∑ obs' : Fin k → Bool,
              (cleanSimPrefixDist prot x m (Nat.le_of_succ_le hm)).p (hprev, obs') *
                (if ∀ j : Fin k, j ≠ i₀ → obs' j = obs j then
                  K.transProb (x i₀) (obs' i₀) bit (obs i₀) else 0)) =
              ∑ obs' ∈ Finset.univ.image (fun b_obs : Bool => Function.update obs i₀ b_obs),
                (cleanSimPrefixDist prot x m (Nat.le_of_succ_le hm)).p (hprev, obs') *
                  K.transProb (x i₀) (obs' i₀) bit (obs i₀) := by
            rw [← Finset.sum_subset (Finset.subset_univ
              (Finset.univ.image (fun b_obs : Bool => Function.update obs i₀ b_obs)))]
            · refine Finset.sum_congr rfl fun obs' hmem => ?_
              rcases Finset.mem_image.mp hmem with ⟨b_obs, _, rfl⟩
              have hrest : ∀ j : Fin k, j ≠ i₀ → Function.update obs i₀ b_obs j = obs j :=
                fun j hj => Function.update_of_ne hj _ _
              have ht : (∀ j : Fin k, j ≠ i₀ → Function.update obs i₀ b_obs j = obs j) ↔ True :=
                iff_true_intro hrest
              simp only [ht, ↓reduceIte]
            · intro obs' _ hnot
              have hnr : ¬ ∀ j : Fin k, j ≠ i₀ → obs' j = obs j := by
                intro hr; apply hnot
                refine Finset.mem_image.mpr ⟨obs' i₀, Finset.mem_univ _, ?_⟩
                funext j
                by_cases hj : j = i₀
                · subst hj; simp
                · simp [Function.update_of_ne hj, hr j hj]
              have hf : (∀ j : Fin k, j ≠ i₀ → obs' j = obs j) ↔ False := iff_false_intro hnr
              simp only [hf, ↓reduceIte, mul_zero]
          rw [hsub, Finset.sum_image]
          · refine Finset.sum_congr rfl fun b_obs _ => by simp
          · intro b₁ _ b₂ _ heq
            have := congrFun heq i₀; simpa using this
        · simp only [hh', ↓reduceIte]
          refine Finset.sum_eq_zero fun obs' _ => ?_
          have h0 : (∑ p : Bool × Bool,
              if (Fin.snoc h' p.1, Function.update obs' i₀ p.2) = (h, obs) then
                (cleanStepKernel prot hm h').transProb (x i₀) (obs' i₀) p.1 p.2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            have hne : (Fin.snoc h' p.1, Function.update obs' i₀ p.2) ≠ (h, obs) := by
              intro heq; apply hh'; funext j
              have := congrFun (Prod.mk.inj heq).1 j.castSucc
              simpa [Fin.snoc_castSucc, hprev] using this
            simp only [hne, ↓reduceIte]
          rw [h0, mul_zero]
      rw [Finset.sum_congr rfl fun h' _ => hsum_h h']
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      -- Substitute IH and pull out the constant product over `j ≠ i₀`.
      have hfactor : ∀ b_obs : Bool,
          (cleanSimPrefixDist prot x m (Nat.le_of_succ_le hm)).p
            (hprev, Function.update obs i₀ b_obs) =
          (∏ j ∈ Finset.univ.erase i₀,
            (cleanWeightsRec prot m (Nat.le_of_succ_le hm) hprev j).1.atObs (x j) (obs j)) *
            (cleanWeightsRec prot m (Nat.le_of_succ_le hm) hprev i₀).1.atObs (x i₀) b_obs := by
        intro b_obs
        rw [ih hprev (Function.update obs i₀ b_obs),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        · simp only [Function.update_self]
      have hfac_sum :
          (∑ b_obs : Bool,
            (cleanSimPrefixDist prot x m (Nat.le_of_succ_le hm)).p
              (hprev, Function.update obs i₀ b_obs) *
              K.transProb (x i₀) b_obs bit (obs i₀)) =
          (∏ j ∈ Finset.univ.erase i₀,
            (cleanWeightsRec prot m (Nat.le_of_succ_le hm) hprev j).1.atObs (x j) (obs j)) *
            ∑ b_obs : Bool,
              (cleanWeightsRec prot m (Nat.le_of_succ_le hm) hprev i₀).1.atObs (x i₀) b_obs *
                K.transProb (x i₀) b_obs bit (obs i₀) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b_obs _ => ?_
        rw [hfactor b_obs, mul_assoc]
      rw [hfac_sum]
      -- Apply `cleanStepAux_valid_and_push` at `i₀`.
      let hprev_i0 := cleanWeightsRec prot m (Nat.le_of_succ_le hm) hprev i₀
      have hpush := (cleanStepAux_valid_and_push prot hm hprev hprev_i0.1 hprev_i0.2).2
        (x i₀) bit (obs i₀)
      change (∏ j ∈ Finset.univ.erase i₀,
          (cleanWeightsRec prot m (Nat.le_of_succ_le hm) hprev j).1.atObs (x j) (obs j)) *
        (∑ b_obs : Bool,
          hprev_i0.1.atObs (x i₀) b_obs *
            (cleanStepAux prot hm hprev hprev_i0.1
              ⟨hprev_i0.2.1, hprev_i0.2.2.1, hprev_i0.2.2.2.1⟩).1.transProb
              (x i₀) b_obs bit (obs i₀)) = _
      rw [hpush]
      -- Match against `cleanWeightsRec prot (m + 1) hm h`.
      symm
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne : prot.owner ⟨m, hm⟩ ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp only [cleanWeightsRec, hne, ↓reduceDIte]; rfl
      · simp only [cleanWeightsRec, ↓reduceDIte, i₀, hprev_i0, hprev, bit]

/-- **Simultaneous Clean Simulation (`Lemma 14`, Private Coins, `[KPW21-E3]`):**
For every `PrivCoinProtocol k Bool` and **every** input vector `x : Fin k → Bool` (including `0`,
`e_i`, and `e_S`), the transcript marginal of `cleanSimDist prot x` is **identical** to
`prot.transcriptDist x`. -/
theorem kpw21_lemma14_simultaneous_clean_sim {k : Nat} (prot : PrivCoinProtocol k Bool)
    (x : Fin k → Bool) :
    mapProbDist Prod.fst (cleanSimDist prot x) = prot.transcriptDist x := by
  classical
  ext τ
  rw [show (mapProbDist Prod.fst (cleanSimDist prot x)).p τ =
      ∑ obs : Fin k → Bool, (cleanSimDist prot x).p (τ, obs) from by
    unfold mapProbDist; dsimp only; rw [Fintype.sum_prod_type]
    have h1 : ∀ τ' : Fin prot.C → Bool,
        (∑ obs : Fin k → Bool, if τ' = τ then (cleanSimDist prot x).p (τ', obs) else 0) =
        if τ' = τ then ∑ obs : Fin k → Bool, (cleanSimDist prot x).p (τ', obs) else 0 := by
      intro τ'; split_ifs <;> simp
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]]
  simp_rw [cleanSimDist, cleanSimPrefixDist_eq_prod]
  rw [← Fintype.prod_sum
    (fun i b => (cleanWeightsRec prot prot.C le_rfl τ i).1.atObs (x i) b),
    privCoinProtocol_rect]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, ← partyPrefixProb_full prot i (x i) τ]
  have hv := (cleanWeightsRec prot prot.C le_rfl τ i).2
  cases hx : x i
  · simp only [CleanWeights.atObs, CleanWeights.v, Bool.false_eq_true, ↓reduceIte]
    linarith [hv.2.2.2.1]
  · simp only [CleanWeights.atObs, CleanWeights.v, ↓reduceIte, Bool.false_eq_true]
    linarith [hv.2.2.2.2.1]

/-- Full transcript distribution `(r_pub, τ)` of a public-coin protocol `P : PubCoinProtocol k α`
on input `x : Fin k → α` (treating public randomness as Round-0 broadcast). -/
noncomputable def fullTranscriptDist {k : Nat} {α : Type*}
    (P : PubCoinProtocol k α) (x : Fin k → α) :
    ProbDist (P.PubCoin × (Fin P.C → Bool)) :=
  jointProbDist P.pubDist (fun r => show ProbDist (Fin P.C → Bool) from
    (P.fixPub r).prot.transcriptDist x)

/-- Randomized output distribution of `P : PubCoinProtocol k α` on input `x : Fin k → α`. -/
noncomputable def evalOutDist {k : Nat} {α : Type*}
    (P : PubCoinProtocol k α) (x : Fin k → α) : ProbDist Bool :=
  bindProbDist (fullTranscriptDist P x) (fun p => P.out p.1 p.2)

/-- Simultaneous clean simulation for a public-coin protocol `P : PubCoinProtocol k Bool`
on `P.PubCoin × ((Fin P.C → Bool) × (Fin k → Bool))`. -/
noncomputable def pubCleanSimDist {k : Nat} (P : PubCoinProtocol k Bool)
    (x : Fin k → Bool) :
    ProbDist (P.PubCoin × ((Fin P.C → Bool) × (Fin k → Bool))) :=
  jointProbDist P.pubDist (fun r => cleanSimDist (P.fixPub r).prot x)

/-- **Simultaneous Clean Simulation (`Lemma 14`, Public Coins):**
For every `P : PubCoinProtocol k Bool` and every input `x : Fin k → Bool`, the `(r_pub, τ)`
marginal of `pubCleanSimDist P x` equals `fullTranscriptDist P x` identically. -/
theorem pubCleanSimDist_transcript_eq {k : Nat} (P : PubCoinProtocol k Bool)
    (x : Fin k → Bool) :
    let _ := Classical.decEq P.PubCoin
    mapProbDist (fun t => (t.1, t.2.1)) (pubCleanSimDist P x) = fullTranscriptDist P x := by
  classical
  ext ⟨r, τ⟩
  unfold mapProbDist pubCleanSimDist fullTranscriptDist jointProbDist
  dsimp only
  rw [Fintype.sum_prod_type]
  have h1 : ∀ r' : P.PubCoin,
      (∑ p : (Fin P.C → Bool) × (Fin k → Bool),
        if (r', p.1) = (r, τ) then P.pubDist.p r' * (cleanSimDist (P.fixPub r').prot x).p p
        else 0) =
      if r' = r then P.pubDist.p r *
        ∑ obs : Fin k → Bool, (cleanSimDist (P.fixPub r).prot x).p (τ, obs) else 0 := by
    intro r'
    by_cases hr : r' = r
    · subst hr
      simp only [↓reduceIte]
      rw [Fintype.sum_prod_type]; dsimp only
      have h2 : ∀ τ' : Fin P.C → Bool,
          (∑ obs : Fin k → Bool, if (r', τ') = (r', τ) then
            P.pubDist.p r' * (cleanSimDist (P.fixPub r').prot x).p (τ', obs) else 0) =
          if τ' = τ then P.pubDist.p r' *
            ∑ obs : Fin k → Bool, (cleanSimDist (P.fixPub r').prot x).p (τ', obs) else 0 := by
        intro τ'
        by_cases hτ : τ' = τ
        · subst hτ; simp [← Finset.mul_sum]
        · simp [hτ]
      trans (∑ τ' : Fin P.C → Bool, if τ' = τ then P.pubDist.p r' *
          ∑ obs : Fin k → Bool, (cleanSimDist (P.fixPub r').prot x).p (τ', obs) else 0)
      · exact Finset.sum_congr rfl fun τ' _ => h2 τ'
      · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hr, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => by simp [hr]
  rw [Finset.sum_congr rfl fun r' _ => h1 r']
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  have hmar := congrArg (fun D : ProbDist (Fin P.C → Bool) => D.p τ)
    (kpw21_lemma14_simultaneous_clean_sim (P.fixPub r).prot x)
  rw [← hmar]
  unfold mapProbDist; dsimp only
  rw [Fintype.sum_prod_type]; dsimp only
  have h3 : ∀ τ' : Fin P.C → Bool,
      (∑ obs : Fin k → Bool, if τ' = τ then
        (cleanSimDist (P.fixPub r).prot x).p (τ', obs) else 0) =
      if τ' = τ then ∑ obs : Fin k → Bool, (cleanSimDist (P.fixPub r).prot x).p (τ', obs)
      else 0 := by
    intro τ'; split_ifs <;> simp
  symm
  trans (∑ τ' : Fin P.C → Bool,
      if τ' = τ then ∑ obs : Fin k → Bool, (cleanSimDist (P.fixPub r).prot x).p (τ', obs) else 0)
  · exact Finset.sum_congr rfl fun τ' _ => h3 τ'
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end CleanSimulation

/-! ## Section 3: Exact Observation-TV Identity & Non-Observation Coupling (`Lemma 15`) -/

section Lemma15AndCoupling

/-- The all-zero input `0 ∈ {false, true}^k`. -/
def zeroInput (k : Nat) : Fin k → Bool := fun _ => false

/-- The standard basis input `e_i ∈ {false, true}^k` (`true` at `i`, `false` elsewhere). -/
def basisInput {k : Nat} (i : Fin k) : Fin k → Bool := fun j => decide (j = i)

/-- The subset indicator input `e_S ∈ {false, true}^k` (`true` on `S`, `false` off `S`). -/
def setInput {k : Nat} (S : Finset (Fin k)) : Fin k → Bool := fun j => decide (j ∈ S)

/-- Probability `p*_i` that player `i` observes their input bit under all-zero input in the
private-coin clean simulation `cleanSimDist prot (zeroInput k)`. -/
noncomputable def privObsProb {k : Nat} (prot : PrivCoinProtocol k Bool) (i : Fin k) : ℝ :=
  probEvent (cleanSimDist prot (zeroInput k)) (fun p => p.2 i = true)

/-- Probability `p*_i` that player `i` observes their input bit under all-zero input in the
public-coin clean simulation `pubCleanSimDist P (zeroInput k)`. -/
noncomputable def pubObsProb {k : Nat} (P : PubCoinProtocol k Bool) (i : Fin k) : ℝ :=
  probEvent (pubCleanSimDist P (zeroInput k)) (fun t => t.2.2 i = true)

-- Helper: marginalizing `obs` off coordinate `i` in `cleanSimDist`.
private theorem sum_cleanSimDist_fix_obs_i {k : Nat} (prot : PrivCoinProtocol k Bool)
    (x : Fin k → Bool) (τ : Fin prot.C → Bool) (i : Fin k) (b_obs : Bool) :
    (∑ obs : Fin k → Bool, if obs i = b_obs then (cleanSimDist prot x).p (τ, obs) else 0) =
      (cleanWeightsRec prot prot.C le_rfl τ i).1.atObs (x i) b_obs *
        ∏ j ∈ Finset.univ.erase i, prot.partyProb j (x j) τ := by
  classical
  simp_rw [cleanSimDist, cleanSimPrefixDist_eq_prod]
  let f : Fin k → Bool → ℝ := fun j b =>
    (if j = i then (if b = b_obs then 1 else 0) else 1) *
      (cleanWeightsRec prot prot.C le_rfl τ j).1.atObs (x j) b
  have hterm : ∀ obs : Fin k → Bool,
      (if obs i = b_obs then
        ∏ j : Fin k, (cleanWeightsRec prot prot.C le_rfl τ j).1.atObs (x j) (obs j) else 0) =
      ∏ j : Fin k, f j (obs j) := by
    intro obs
    rw [Finset.prod_mul_distrib]
    have hmask : (∏ j : Fin k, if j = i then (if obs j = b_obs then (1 : ℝ) else 0) else 1) =
        if obs i = b_obs then 1 else 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∏ j ∈ Finset.univ.erase i,
          (if j = i then (if obs j = b_obs then (1 : ℝ) else 0) else 1) = 1 :=
        Finset.prod_eq_one fun j hj => by
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp only [hne, ↓reduceIte]
      rw [hrest, mul_one]; simp only [↓reduceIte]
    rw [hmask]; split_ifs <;> simp
  simp_rw [hterm, ← Fintype.prod_sum f]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · dsimp only [f]
    rw [Fintype.sum_bool]
    cases b_obs <;> simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    dsimp only [f]
    simp only [hne, ↓reduceIte, one_mul]
    rw [Fintype.sum_bool, ← partyPrefixProb_full prot j (x j) τ]
    have hv := (cleanWeightsRec prot prot.C le_rfl τ j).2
    cases hx : x j
    · simp only [CleanWeights.atObs, CleanWeights.v, Bool.false_eq_true, ↓reduceIte]
      linarith [hv.2.2.2.1]
    · simp only [CleanWeights.atObs, CleanWeights.v, ↓reduceIte, Bool.false_eq_true]
      linarith [hv.2.2.2.2.1]

/-- **Exact Observation-TV Identity (`Lemma 15`, Private Coins):**
For every `PrivCoinProtocol k Bool` and every player `i : Fin k`, the probability `p*_i` that
player `i` observes their bit under all-zero input equals `tvDist (π_0) (π_{e_i})` identically. -/
theorem kpw21_lemma15_priv_obs_eq_tv {k : Nat} (prot : PrivCoinProtocol k Bool) (i : Fin k) :
    privObsProb prot i =
      tvDist (prot.transcriptDist (zeroInput k)) (prot.transcriptDist (basisInput i)) := by
  classical
  -- First show `Pr_0[obs_i = false] = Pr_{e_i}[obs_i = false]`, hence `p*_i(0) = p*_i(e_i)`.
  have hno_obs_eq :
      probEvent (cleanSimDist prot (zeroInput k)) (fun p => p.2 i = false) =
        probEvent (cleanSimDist prot (basisInput i)) (fun p => p.2 i = false) := by
    unfold probEvent
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [sum_cleanSimDist_fix_obs_i prot (zeroInput k) τ i false,
      sum_cleanSimDist_fix_obs_i prot (basisInput i) τ i false]
    simp only [CleanWeights.atObs, Bool.false_eq_true, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [zeroInput, basisInput, hne]
  have hobs_eq :
      probEvent (cleanSimDist prot (zeroInput k)) (fun p => p.2 i = true) =
        probEvent (cleanSimDist prot (basisInput i)) (fun p => p.2 i = true) := by
    have h1 : probEvent (cleanSimDist prot (zeroInput k)) (fun p => p.2 i = true) +
        probEvent (cleanSimDist prot (zeroInput k)) (fun p => p.2 i = false) = 1 := by
      unfold probEvent; rw [← Finset.sum_add_distrib]
      calc ∑ p : (Fin prot.C → Bool) × (Fin k → Bool),
            ((if p.2 i = true then (cleanSimDist prot (zeroInput k)).p p else 0) +
             (if p.2 i = false then (cleanSimDist prot (zeroInput k)).p p else 0))
          = ∑ p, (cleanSimDist prot (zeroInput k)).p p :=
              Finset.sum_congr rfl fun p _ => by cases h : p.2 i <;> simp
        _ = 1 := (cleanSimDist prot (zeroInput k)).sum_one
    have h2 : probEvent (cleanSimDist prot (basisInput i)) (fun p => p.2 i = true) +
        probEvent (cleanSimDist prot (basisInput i)) (fun p => p.2 i = false) = 1 := by
      unfold probEvent; rw [← Finset.sum_add_distrib]
      calc ∑ p : (Fin prot.C → Bool) × (Fin k → Bool),
            ((if p.2 i = true then (cleanSimDist prot (basisInput i)).p p else 0) +
             (if p.2 i = false then (cleanSimDist prot (basisInput i)).p p else 0))
          = ∑ p, (cleanSimDist prot (basisInput i)).p p :=
              Finset.sum_congr rfl fun p _ => by cases h : p.2 i <;> simp
        _ = 1 := (cleanSimDist prot (basisInput i)).sum_one
    linarith
  -- Compute `|π_0(τ) - π_{e_i}(τ)|` using disjoint observation support `v₀ = 0 ∨ v₁ = 0`.
  have hpt : ∀ τ : Fin prot.C → Bool,
      |(prot.transcriptDist (zeroInput k)).p τ - (prot.transcriptDist (basisInput i)).p τ| =
        (∑ obs : Fin k → Bool, if obs i = true then (cleanSimDist prot (zeroInput k)).p (τ, obs)
          else 0) +
        (∑ obs : Fin k → Bool, if obs i = true then (cleanSimDist prot (basisInput i)).p (τ, obs)
          else 0) := by
    intro τ
    rw [privCoinProtocol_rect, privCoinProtocol_rect,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      sum_cleanSimDist_fix_obs_i prot (zeroInput k) τ i true,
      sum_cleanSimDist_fix_obs_i prot (basisInput i) τ i true]
    have hprod_eq : ∏ j ∈ Finset.univ.erase i, prot.partyProb j (basisInput i j) τ =
        ∏ j ∈ Finset.univ.erase i, prot.partyProb j (zeroInput k j) τ :=
      Finset.prod_congr rfl fun j hj => by
        simp [basisInput, zeroInput, (Finset.mem_erase.mp hj).1]
    rw [hprod_eq]
    set Q := ∏ j ∈ Finset.univ.erase i, prot.partyProb j (zeroInput k j) τ
    have hQ_nn : 0 ≤ Q := Finset.prod_nonneg fun j _ => prot.partyProb_nonneg j _ τ
    set w := (cleanWeightsRec prot prot.C le_rfl τ i).1
    have hv := (cleanWeightsRec prot prot.C le_rfl τ i).2
    have hq0 : prot.partyProb i (zeroInput k i) τ = w.u + w.v₀ := by
      simp only [zeroInput]; rw [← partyPrefixProb_full prot]; exact hv.2.2.2.1.symm
    have hq1 : prot.partyProb i (basisInput i i) τ = w.u + w.v₁ := by
      simp only [basisInput, decide_true]; rw [← partyPrefixProb_full prot]
      exact hv.2.2.2.2.1.symm
    have hat0 : w.atObs (zeroInput k i) true = w.v₀ := by
      simp [zeroInput, CleanWeights.atObs, CleanWeights.v]
    have hat1 : w.atObs (basisInput i i) true = w.v₁ := by
      simp [basisInput, CleanWeights.atObs, CleanWeights.v]
    rw [hq0, hq1, hat0, hat1]
    rw [show (w.u + w.v₀) * Q - (w.u + w.v₁) * Q = (w.v₀ - w.v₁) * Q by ring,
      abs_mul, abs_of_nonneg hQ_nn, ← add_mul]
    congr 1
    rcases hv.2.2.2.2.2 with h0 | h1
    · rw [h0, zero_sub, abs_neg, abs_of_nonneg hv.2.2.1, zero_add]
    · rw [h1, sub_zero, abs_of_nonneg hv.2.1, add_zero]
  unfold tvDist privObsProb
  simp_rw [hpt, Finset.sum_add_distrib]
  have hL : ∑ τ : Fin prot.C → Bool, ∑ obs : Fin k → Bool,
      (if obs i = true then (cleanSimDist prot (zeroInput k)).p (τ, obs) else 0) =
      probEvent (cleanSimDist prot (zeroInput k)) (fun p => p.2 i = true) := by
    unfold probEvent; rw [Fintype.sum_prod_type]
  have hR : ∑ τ : Fin prot.C → Bool, ∑ obs : Fin k → Bool,
      (if obs i = true then (cleanSimDist prot (basisInput i)).p (τ, obs) else 0) =
      probEvent (cleanSimDist prot (basisInput i)) (fun p => p.2 i = true) := by
    unfold probEvent; rw [Fintype.sum_prod_type]
  rw [hL, hR, ← hobs_eq]
  ring

/-- `tvDist` between two joint distributions sharing the same first marginal `P` equals the
`P`-weighted expectation of fiberwise `tvDist`. -/
theorem tvDist_jointProbDist_same_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (K₁ K₂ : α → ProbDist β) :
    tvDist (jointProbDist P K₁) (jointProbDist P K₂) =
      ∑ a : α, P.p a * tvDist (K₁ a) (K₂ a) := by
  unfold tvDist jointProbDist
  dsimp only
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show P.p a * (1 / 2 * ∑ b : β, |(K₁ a).p b - (K₂ a).p b|) =
      1 / 2 * ∑ b : β, P.p a * |(K₁ a).p b - (K₂ a).p b| by
    rw [← Finset.mul_sum]; ring]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (P.nonneg a)]

/-- **Exact Observation-TV Identity (`Lemma 15`, Public Coins):**
For every `P : PubCoinProtocol k Bool` and every player `i : Fin k`,
`pubObsProb P i = tvDist (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i))`. -/
theorem kpw21_lemma15_pub_obs_eq_tv {k : Nat} (P : PubCoinProtocol k Bool) (i : Fin k) :
    pubObsProb P i =
      tvDist (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i)) := by
  unfold pubObsProb pubCleanSimDist fullTranscriptDist
  rw [tvDist_jointProbDist_same_fst]
  unfold probEvent jointProbDist
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : (∑ p : (Fin P.C → Bool) × (Fin k → Bool),
      if p.2 i = true then P.pubDist.p r * (cleanSimDist (P.fixPub r).prot (zeroInput k)).p p
      else 0) = P.pubDist.p r * privObsProb (P.fixPub r).prot i := by
    unfold privObsProb probEvent
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  rw [h1, kpw21_lemma15_priv_obs_eq_tv]; rfl

/-- **Simultaneous Non-Observation Coupling Bound (Private Coins, Repaired Complement Overbar):**
For any subset `S : Finset (Fin k)`, letting `E_S` be the event that no player in `S` observes
their bit under all-zero input, `tvDist (π_0) (π_{e_S}) ≤ 1 - Pr_0[E_S]`. -/
theorem cleanSim_tv_eSet_le_one_sub_noObs {k : Nat} (prot : PrivCoinProtocol k Bool)
    (S : Finset (Fin k)) :
    tvDist (prot.transcriptDist (zeroInput k)) (prot.transcriptDist (setInput S)) ≤
      1 - probEvent (cleanSimDist prot (zeroInput k)) (fun p => ∀ i ∈ S, p.2 i = false) := by
  classical
  -- On every `(τ, obs)` where `∀ i ∈ S, obs i = false`, `cleanSimDist 0` and `cleanSimDist e_S` agree.
  have hagree : ∀ (τ : Fin prot.C → Bool) (obs : Fin k → Bool),
      (∀ i ∈ S, obs i = false) →
      (cleanSimDist prot (zeroInput k)).p (τ, obs) =
        (cleanSimDist prot (setInput S)).p (τ, obs) := by
    intro τ obs hno
    simp_rw [cleanSimDist, cleanSimPrefixDist_eq_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [hno i hi]; simp [CleanWeights.atObs]
    · simp [zeroInput, setInput, hi]
  -- Consequently `Pr_0[E_S] = Pr_{e_S}[E_S]`.
  have hES_eq :
      probEvent (cleanSimDist prot (zeroInput k)) (fun p => ∀ i ∈ S, p.2 i = false) =
        probEvent (cleanSimDist prot (setInput S)) (fun p => ∀ i ∈ S, p.2 i = false) := by
    unfold probEvent
    refine Finset.sum_congr rfl fun ⟨τ, obs⟩ _ => ?_
    split_ifs with h
    · exact hagree τ obs h
    · rfl
  -- Pointwise bound on `|π_0(τ) - π_{e_S}(τ)|` by the `¬ E_S` remainders.
  have hmar : ∀ (x : Fin k → Bool) (τ : Fin prot.C → Bool),
      (prot.transcriptDist x).p τ =
        ∑ obs : Fin k → Bool, (cleanSimDist prot x).p (τ, obs) := by
    intro x τ
    have hm := congrArg (fun D : ProbDist (Fin prot.C → Bool) => D.p τ)
      (kpw21_lemma14_simultaneous_clean_sim prot x)
    rw [← hm]
    unfold mapProbDist; dsimp only; rw [Fintype.sum_prod_type]
    have h1 : ∀ τ' : Fin prot.C → Bool,
        (∑ obs : Fin k → Bool, if τ' = τ then (cleanSimDist prot x).p (τ', obs) else 0) =
        if τ' = τ then ∑ obs : Fin k → Bool, (cleanSimDist prot x).p (τ', obs) else 0 := by
      intro τ'; split_ifs <;> simp
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpt : ∀ τ : Fin prot.C → Bool,
      |(prot.transcriptDist (zeroInput k)).p τ - (prot.transcriptDist (setInput S)).p τ| ≤
        (∑ obs : Fin k → Bool, if ¬(∀ i ∈ S, obs i = false) then
          (cleanSimDist prot (zeroInput k)).p (τ, obs) else 0) +
        (∑ obs : Fin k → Bool, if ¬(∀ i ∈ S, obs i = false) then
          (cleanSimDist prot (setInput S)).p (τ, obs) else 0) := by
    intro τ
    rw [hmar (zeroInput k) τ, hmar (setInput S) τ, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun obs _ => ?_
    by_cases h : ∀ i ∈ S, obs i = false
    · have hnn : ¬¬(∀ i ∈ S, obs i = false) := not_not.mpr h
      rw [hagree τ obs h, sub_self, abs_zero]
      simp only [hnn, ↓reduceIte, add_zero, le_rfl]
    · simp only [h, ↓reduceIte]
      have h1 := (cleanSimDist prot (zeroInput k)).nonneg (τ, obs)
      have h2 := (cleanSimDist prot (setInput S)).nonneg (τ, obs)
      calc |(cleanSimDist prot (zeroInput k)).p (τ, obs) -
              (cleanSimDist prot (setInput S)).p (τ, obs)|
          ≤ |(cleanSimDist prot (zeroInput k)).p (τ, obs)| +
              |(cleanSimDist prot (setInput S)).p (τ, obs)| := abs_sub _ _
        _ = (cleanSimDist prot (zeroInput k)).p (τ, obs) +
              (cleanSimDist prot (setInput S)).p (τ, obs) := by
              rw [abs_of_nonneg h1, abs_of_nonneg h2]
  have hcompl : ∀ x : Fin k → Bool,
      probEvent (cleanSimDist prot x) (fun p => ¬(∀ i ∈ S, p.2 i = false)) =
        1 - probEvent (cleanSimDist prot x) (fun p => ∀ i ∈ S, p.2 i = false) := by
    intro x
    have hadd : probEvent (cleanSimDist prot x) (fun p => ∀ i ∈ S, p.2 i = false) +
        probEvent (cleanSimDist prot x) (fun p => ¬(∀ i ∈ S, p.2 i = false)) = 1 := by
      unfold probEvent; rw [← Finset.sum_add_distrib]
      calc ∑ p, ((if ∀ i ∈ S, p.2 i = false then (cleanSimDist prot x).p p else 0) +
                 (if ¬(∀ i ∈ S, p.2 i = false) then (cleanSimDist prot x).p p else 0))
          = ∑ p, (cleanSimDist prot x).p p := Finset.sum_congr rfl fun p _ => by
              by_cases h : ∀ i ∈ S, p.2 i = false
              · have ht : (∀ i ∈ S, p.2 i = false) ↔ True := iff_true_intro h
                simp only [ht, not_true_eq_false, ↓reduceIte, add_zero]
              · have hf : (∀ i ∈ S, p.2 i = false) ↔ False := iff_false_intro h
                simp only [hf, not_false_eq_true, ↓reduceIte, zero_add]
        _ = 1 := (cleanSimDist prot x).sum_one
    linarith
  unfold tvDist
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) => hpt τ
  rw [Finset.sum_add_distrib] at hsum
  have hL : ∑ τ : Fin prot.C → Bool, ∑ obs : Fin k → Bool,
      (if ¬(∀ i ∈ S, obs i = false) then (cleanSimDist prot (zeroInput k)).p (τ, obs) else 0) =
      probEvent (cleanSimDist prot (zeroInput k)) (fun p => ¬(∀ i ∈ S, p.2 i = false)) := by
    unfold probEvent; rw [Fintype.sum_prod_type]
  have hR : ∑ τ : Fin prot.C → Bool, ∑ obs : Fin k → Bool,
      (if ¬(∀ i ∈ S, obs i = false) then (cleanSimDist prot (setInput S)).p (τ, obs) else 0) =
      probEvent (cleanSimDist prot (setInput S)) (fun p => ¬(∀ i ∈ S, p.2 i = false)) := by
    unfold probEvent; rw [Fintype.sum_prod_type]
  rw [hL, hR, hcompl (zeroInput k), hcompl (setInput S), ← hES_eq] at hsum
  linarith

/-- **Simultaneous Non-Observation Coupling Bound (Public Coins):**
For any `P : PubCoinProtocol k Bool` and `S : Finset (Fin k)`,
`tvDist (fullTranscriptDist P 0) (fullTranscriptDist P e_S) ≤ 1 - Pr_0[∀ i ∈ S, obs_i = false]`. -/
theorem pubCleanSim_tv_eSet_le_one_sub_noObs {k : Nat} (P : PubCoinProtocol k Bool)
    (S : Finset (Fin k)) :
    tvDist (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (setInput S)) ≤
      1 - probEvent (pubCleanSimDist P (zeroInput k)) (fun t => ∀ i ∈ S, t.2.2 i = false) := by
  classical
  unfold fullTranscriptDist
  rw [tvDist_jointProbDist_same_fst]
  have hprob : probEvent (pubCleanSimDist P (zeroInput k)) (fun t => ∀ i ∈ S, t.2.2 i = false) =
      ∑ r : P.PubCoin, P.pubDist.p r *
        probEvent (cleanSimDist (P.fixPub r).prot (zeroInput k))
          (fun p => ∀ i ∈ S, p.2 i = false) := by
    unfold pubCleanSimDist probEvent jointProbDist
    dsimp only; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  rw [hprob, show (1 : ℝ) - ∑ r : P.PubCoin, P.pubDist.p r *
      probEvent (cleanSimDist (P.fixPub r).prot (zeroInput k))
        (fun p => ∀ i ∈ S, p.2 i = false) =
      ∑ r : P.PubCoin, P.pubDist.p r * (1 -
        probEvent (cleanSimDist (P.fixPub r).prot (zeroInput k))
          (fun p => ∀ i ∈ S, p.2 i = false)) by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, P.pubDist.sum_one]]
  exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (cleanSim_tv_eSet_le_one_sub_noObs (P.fixPub r).prot S) (P.pubDist.nonneg r)

/-- Data processing for total variation distance under a stochastic channel `K`:
`tvDist (bindProbDist P K) (bindProbDist Q K) ≤ tvDist P Q`. -/
theorem tvDist_bindProbDist_le {α β : Type*} [Fintype α] [Fintype β]
    (P Q : ProbDist α) (K : α → ProbDist β) :
    tvDist (bindProbDist P K) (bindProbDist Q K) ≤ tvDist P Q := by
  unfold tvDist bindProbDist
  dsimp only
  have h1 : ∀ b : β, |∑ a : α, P.p a * (K a).p b - ∑ a : α, Q.p a * (K a).p b| ≤
      ∑ a : α, |P.p a - Q.p a| * (K a).p b := fun b => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg ((K a).nonneg b)]
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => h1 b
  have hswap : ∑ b : β, ∑ a : α, |P.p a - Q.p a| * (K a).p b = ∑ a : α, |P.p a - Q.p a| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, (K a).sum_one, mul_one]
  linarith

/-- Distinguishing lower bound on `tvDist`: if `evalOutDist P x` outputs `false` w.p. `≥ 1 - δ`
and `evalOutDist P y` outputs `true` w.p. `≥ 1 - δ`, then `1 - 2 * δ ≤ tvDist (full x) (full y)`. -/
theorem one_sub_two_delta_le_tvDist_of_distinguish {k : Nat} {α : Type*}
    (P : PubCoinProtocol k α) (x y : Fin k → α) {δ : ℝ}
    (hx : 1 - δ ≤ probEvent (evalOutDist P x) (fun b => b = false))
    (hy : 1 - δ ≤ probEvent (evalOutDist P y) (fun b => b = true)) :
    1 - 2 * δ ≤ tvDist (fullTranscriptDist P x) (fullTranscriptDist P y) := by
  have hy_false : probEvent (evalOutDist P y) (fun b => b = false) ≤ δ := by
    have hadd : probEvent (evalOutDist P y) (fun b => b = true) +
        probEvent (evalOutDist P y) (fun b => b = false) = 1 := by
      unfold probEvent; rw [Fintype.sum_bool, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add]
      have hs := (evalOutDist P y).sum_one; rw [Fintype.sum_bool] at hs; linarith
    linarith
  have hdiff : probEvent (evalOutDist P x) (fun b => b = false) -
      probEvent (evalOutDist P y) (fun b => b = false) ≤
      tvDist (evalOutDist P x) (evalOutDist P y) :=
    PNP.AGGM25LocalCouplingCore.probEvent_sub_le_tvDist _ _ _
  have hdp : tvDist (evalOutDist P x) (evalOutDist P y) ≤
      tvDist (fullTranscriptDist P x) (fullTranscriptDist P y) :=
    tvDist_bindProbDist_le (fullTranscriptDist P x) (fullTranscriptDist P y) (fun p => P.out p.1 p.2)
  linarith

end Lemma15AndCoupling

/-! ## Section 4: Correlated-Zero Subset Lemma (`Lemma 16`) & Concrete Witness -/

section Lemma16AndWitness

/-- The `KPW '21` constant `γ_c = 1 / (c * ln(e / c))` for `c ∈ (0, 1)`. -/
noncomputable def gammaC (c : ℝ) : ℝ :=
  1 / (c * Real.log (Real.exp 1 / c))

/-- `gammaC c > 0` for every `c ∈ (0, 1)`. -/
theorem gammaC_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 0 < gammaC c := by
  unfold gammaC
  have he : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hgt : 1 < Real.exp 1 / c := (one_lt_div hc0).mpr (lt_trans hc1 he)
  exact one_div_pos.mpr (mul_pos hc0 (Real.log_pos hgt))

/-- Elementary binomial upper bound `C(k, l) ≤ exp(k / gammaC (l / k))` for `1 ≤ l < k`,
proved directly from `add_pow` and `Real.add_one_le_exp` without Stirling's formula. -/
theorem choose_le_exp_div_gammaC {k l : Nat} (hl : 1 ≤ l) (hlk : l < k) :
    (Nat.choose k l : ℝ) ≤ Real.exp ((k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))) := by
  set c : ℝ := (l : ℝ) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hc_pos : 0 < c := div_pos hl_pos hk_pos
  have hck : (k : ℝ) * c = (l : ℝ) := by dsimp only [c]; field_simp [hk_pos.ne']
  -- `(Nat.choose k l) * c ^ l ≤ (c + 1) ^ k ≤ (exp c) ^ k = exp l`.
  have hbinom : (Nat.choose k l : ℝ) * c ^ l ≤ (c + 1) ^ k := by
    rw [add_pow]
    have hmem : l ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun m => c ^ m * 1 ^ (k - m) * (Nat.choose k m : ℝ))
      (fun m _ => by positivity) hmem
    simpa [one_pow, mul_one, mul_comm] using hle
  have hexp : (c + 1) ^ k ≤ Real.exp (l : ℝ) := by
    calc (c + 1) ^ k ≤ (Real.exp c) ^ k :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp c) k
      _ = Real.exp ((k : ℝ) * c) := (Real.exp_nat_mul c k).symm
      _ = Real.exp (l : ℝ) := by rw [hck]
  have hdiv : (Nat.choose k l : ℝ) ≤ Real.exp (l : ℝ) / c ^ l :=
    (le_div_iff₀ (pow_pos hc_pos l)).mpr (hbinom.trans hexp)
  have hrhs : Real.exp (l : ℝ) / c ^ l = Real.exp ((k : ℝ) / gammaC c) := by
    have hratio_pos : 0 < Real.exp 1 / c := div_pos (Real.exp_pos 1) hc_pos
    have hpow : Real.exp (l : ℝ) / c ^ l = (Real.exp 1 / c) ^ l := by
      calc Real.exp (l : ℝ) / c ^ l
          = (Real.exp 1) ^ l / c ^ l := by rw [← Real.exp_nat_mul, mul_one]
        _ = (Real.exp 1 / c) ^ l := (div_pow (Real.exp 1) c l).symm
    rw [hpow]
    have hlog : (Real.exp 1 / c) ^ l = Real.exp ((l : ℝ) * Real.log (Real.exp 1 / c)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hratio_pos, mul_comm]
    rw [hlog]
    congr 1
    unfold gammaC
    rw [one_div, div_inv_eq_mul, ← mul_assoc, hck]
  rwa [hrhs] at hdiv

/-- **Repaired `Lemma 16` (Correlated-Zero Subset Lemma, `[KPW21-E4]`):**
For integer `1 ≤ l < k`, `c = l / k`, any finite probability distribution `D : ProbDist Ω`, and
Boolean indicators `Y : Fin k → Ω → Bool` whose expected Hamming weight satisfies
`∑ i, probEvent D (fun ω => Y i ω = true) ≤ ((k - l : Nat) : ℝ) / 2` (in particular
`𝔼[∑ Y_i] = p * k` with `p ≤ (1 - c) / 2`), there exists a subset `S ⊆ Fin k` of size `S.card = l`
achieving BOTH:
1. Exact rational lower bound: `1 / (2 * C(k, l)) < Pr_D[∀ j ∈ S, Y j = false]`;
2. Exponential lower bounds: `(1 / 2) * exp(-k / γ_c) < Pr_D[∀ j ∈ S, Y j = false]` and
   `exp(-k / γ_c - 1) < Pr_D[∀ j ∈ S, Y j = false]`. -/
theorem kpw21_lemma16_correlated_zero_subset {Ω : Type*} [Fintype Ω] {k l : Nat}
    (hl : 1 ≤ l) (hlk : l < k) (D : ProbDist Ω) (Y : Fin k → Ω → Bool)
    (hmean : ∑ i : Fin k, probEvent D (fun ω => Y i ω = true) ≤ ((k - l : Nat) : ℝ) / 2) :
    ∃ S : Finset (Fin k), S.card = l ∧
      (1 : ℝ) / (2 * (Nat.choose k l : ℝ)) <
        probEvent D (fun ω => ∀ j ∈ S, Y j ω = false) ∧
      (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))) <
        probEvent D (fun ω => ∀ j ∈ S, Y j ω = false) ∧
      Real.exp (-(k : ℝ) / gammaC ((l : ℝ) / (k : ℝ)) - 1) <
        probEvent D (fun ω => ∀ j ∈ S, Y j ω = false) := by
  classical
  let wt : Ω → Nat := fun ω => (Finset.univ.filter fun i : Fin k => Y i ω = true).card
  -- Step 1: `𝔼[wt] = ∑ i, Pr[Y_i = true]`.
  have hexp_wt : expect D (fun ω => (wt ω : ℝ)) =
      ∑ i : Fin k, probEvent D (fun ω => Y i ω = true) := by
    unfold expect probEvent
    have hcard : ∀ ω : Ω, (wt ω : ℝ) = ∑ i : Fin k, if Y i ω = true then (1 : ℝ) else 0 := by
      intro ω; simp [wt, Finset.sum_boole]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => by
      split_ifs <;> ring
  -- Step 2: Strict Markov inequality `Pr[wt ≤ k - l] > 1 / 2`.
  have hmarkov : (1 / 2 : ℝ) < probEvent D (fun ω => wt ω ≤ k - l) := by
    have hge : ((k - l + 1 : Nat) : ℝ) * probEvent D (fun ω => k - l + 1 ≤ wt ω) ≤
        expect D (fun ω => (wt ω : ℝ)) := by
      unfold probEvent expect
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : k - l + 1 ≤ wt ω
      · simp only [h, ↓reduceIte]
        have hcast : ((k - l + 1 : Nat) : ℝ) ≤ (wt ω : ℝ) := by exact_mod_cast h
        nlinarith [D.nonneg ω]
      · simp only [h, ↓reduceIte, mul_zero]
        exact mul_nonneg (D.nonneg ω) (Nat.cast_nonneg _)
    have hcomp : probEvent D (fun ω => wt ω ≤ k - l) +
        probEvent D (fun ω => k - l + 1 ≤ wt ω) = 1 := by
      unfold probEvent; rw [← Finset.sum_add_distrib]
      calc ∑ ω : Ω, ((if wt ω ≤ k - l then D.p ω else 0) +
                     (if k - l + 1 ≤ wt ω then D.p ω else 0))
          = ∑ ω : Ω, D.p ω := Finset.sum_congr rfl fun ω _ => by
              by_cases h : wt ω ≤ k - l
              · have hnot : ¬(k - l + 1 ≤ wt ω) := by omega
                simp [h, hnot]
              · have hge' : k - l + 1 ≤ wt ω := by omega
                simp [h, hge']
        _ = 1 := D.sum_one
    have hden_pos : (0 : ℝ) < ((k - l + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < k - l + 1)
    have hstrict : ((k - l : Nat) : ℝ) / 2 < ((k - l + 1 : Nat) : ℝ) / 2 := by
      push_cast; linarith
    have hbad_lt : probEvent D (fun ω => k - l + 1 ≤ wt ω) < 1 / 2 := by
      have h1 : ((k - l + 1 : Nat) : ℝ) * probEvent D (fun ω => k - l + 1 ≤ wt ω) <
          ((k - l + 1 : Nat) : ℝ) * (1 / 2 : ℝ) := by
        linarith [hexp_wt, hmean]
      exact lt_of_mul_lt_mul_left h1 hden_pos.le
    linarith
  -- Step 3: Double counting over `S ∈ powersetCard l univ`.
  let fam := (Finset.univ : Finset (Fin k)).powersetCard l
  have hfam_card : fam.card = Nat.choose k l := by
    simp [fam, Finset.card_powersetCard]
  have hsum_ge : probEvent D (fun ω => wt ω ≤ k - l) ≤
      ∑ S ∈ fam, probEvent D (fun ω => ∀ j ∈ S, Y j ω = false) := by
    unfold probEvent
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hwt : wt ω ≤ k - l
    · simp only [hwt, ↓reduceIte]
      let zeros : Finset (Fin k) := Finset.univ.filter fun i : Fin k => Y i ω = false
      have hcard_z : zeros.card + wt ω = k := by
        have hdisj : Disjoint zeros (Finset.univ.filter fun i : Fin k => Y i ω = true) :=
          Finset.disjoint_filter.mpr fun i _ h1 h2 => by simp [h1] at h2
        have hun : zeros ∪ (Finset.univ.filter fun i : Fin k => Y i ω = true) = Finset.univ := by
          ext i; simp only [zeros, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases Y i ω <;> simp
        have h := Finset.card_union_of_disjoint hdisj
        rw [hun, Finset.card_univ, Fintype.card_fin] at h
        exact h.symm
      have hl_le_z : l ≤ zeros.card := by omega
      obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hl_le_z
      have hS₀_mem : S₀ ∈ fam := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀_card⟩
      have hS₀_zero : ∀ j ∈ S₀, Y j ω = false := fun j hj => (Finset.mem_filter.mp (hS₀_sub hj)).2
      calc D.p ω = if ∀ j ∈ S₀, Y j ω = false then D.p ω else 0 := by
            symm; rw [ite_eq_left_iff]; intro h; exact absurd hS₀_zero h
        _ ≤ ∑ S ∈ fam, if ∀ j ∈ S, Y j ω = false then D.p ω else 0 :=
            Finset.single_le_sum
              (f := fun S => if ∀ j ∈ S, Y j ω = false then D.p ω else 0)
              (fun S _ => by split_ifs; exact D.nonneg ω; exact le_rfl) hS₀_mem
    · simp only [hwt, ↓reduceIte]
      exact Finset.sum_nonneg fun S _ => by split_ifs; exact D.nonneg ω; exact le_rfl
  -- Step 4: Averaging yields `S ∈ fam` strictly exceeding `1 / (2 * C(k, l))`.
  have hsum_gt : (1 / 2 : ℝ) < ∑ S ∈ fam, probEvent D (fun ω => ∀ j ∈ S, Y j ω = false) :=
    lt_of_lt_of_le hmarkov hsum_ge
  have hex : ∃ S ∈ fam, (1 : ℝ) / (2 * (Nat.choose k l : ℝ)) <
      probEvent D (fun ω => ∀ j ∈ S, Y j ω = false) := by
    by_contra hnot; push Not at hnot
    have hle : ∑ S ∈ fam, probEvent D (fun ω => ∀ j ∈ S, Y j ω = false) ≤
        ∑ _S ∈ fam, (1 : ℝ) / (2 * (Nat.choose k l : ℝ)) :=
      Finset.sum_le_sum fun S hS => hnot S hS
    have hconst : ∑ _S ∈ fam, (1 : ℝ) / (2 * (Nat.choose k l : ℝ)) = 1 / 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hfam_card]
      have hch_pos : (0 : ℝ) < (Nat.choose k l : ℝ) := by
        exact_mod_cast Nat.choose_pos (le_of_lt hlk)
      field_simp [hch_pos.ne']
    linarith
  rcases hex with ⟨S, hS_mem, hS_gt⟩
  have hS_card : S.card = l := (Finset.mem_powersetCard.mp hS_mem).2
  have hch_le := choose_le_exp_div_gammaC hl hlk
  have hch_pos : (0 : ℝ) < (Nat.choose k l : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hlk)
  have hexp1 : (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))) ≤
      (1 : ℝ) / (2 * (Nat.choose k l : ℝ)) := by
    rw [neg_div, Real.exp_neg]
    have hexp_pos : 0 < Real.exp ((k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))) := Real.exp_pos _
    rw [show (1 / 2 : ℝ) * (Real.exp ((k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))))⁻¹ =
        1 / (2 * Real.exp ((k : ℝ) / gammaC ((l : ℝ) / (k : ℝ)))) by field_simp]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hexp2 : Real.exp (-(k : ℝ) / gammaC ((l : ℝ) / (k : ℝ)) - 1) ≤
      (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, mul_comm]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h2e
    exact mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
  exact ⟨S, hS_card, hS_gt, lt_of_le_of_lt hexp1 hS_gt, lt_of_le_of_lt hexp2 (lt_of_le_of_lt hexp1 hS_gt)⟩

/-- **Concrete Non-Vacuous 2-Player Multi-Round Persistent-Coin Witness:**
A 2-player, 2-round protocol where player 0 uses a persistent private coin `r₀ ∈ Bool`
(`1/3` vs `2/3`) across rounds 0 and 1, verifying exact `Lemma 14` marginal preservation and
exact `Lemma 15` observation-TV equality `privObsProb = tvDist (π_0) (π_{e_0}) = 1 / 3`. -/
theorem kpw21_clean_sim_concrete_witness :
    ∃ (prot : PrivCoinProtocol 2 Bool),
      prot.C = 2 ∧
      mapProbDist Prod.fst (cleanSimDist prot (zeroInput 2)) = prot.transcriptDist (zeroInput 2) ∧
      privObsProb prot 0 =
        tvDist (prot.transcriptDist (zeroInput 2)) (prot.transcriptDist (basisInput 0)) ∧
      tvDist (prot.transcriptDist (zeroInput 2)) (prot.transcriptDist (basisInput 0)) = 1 / 3 := by
  let coin0 : ProbDist Bool :=
    { p := fun b => if b then 1 / 3 else 2 / 3
      nonneg := fun b => by cases b <;> norm_num
      sum_one := by rw [Fintype.sum_bool]; norm_num }
  let prot : PrivCoinProtocol 2 Bool :=
    { C := 2
      PrivCoin := fun _ => Bool
      coinDist := fun _ => coin0
      owner := fun _ => 0
      step := fun t x r _ => if t.1 = 0 then (x && r) else r }
  refine ⟨prot, rfl, kpw21_lemma14_simultaneous_clean_sim prot (zeroInput 2),
    kpw21_lemma15_priv_obs_eq_tv prot 0, ?_⟩
  -- Compute `tvDist (π_0) (π_{e_0})` explicitly over all `4` 2-bit transcripts.
  have hp0 : ∀ τ : Fin 2 → Bool, (prot.transcriptDist (zeroInput 2)).p τ =
      (if τ 0 = false ∧ τ 1 = false then 2 / 3 else 0) +
      (if τ 0 = false ∧ τ 1 = true then 1 / 3 else 0) := by
    intro τ
    rw [privCoinProtocol_rect, Fin.prod_univ_two]
    have h1 : prot.partyProb 1 (zeroInput 2 1) τ = 1 := by
      classical
      unfold PrivCoinProtocol.partyProb probEvent
      have ha : ∀ r_1 : Bool, prot.agrees 1 (zeroInput 2 1) r_1 τ := by
        intro r_1 t hown; exfalso; fin_cases t <;> simp [prot] at hown
      have hite : ∀ r_1 : Bool,
          (if prot.agrees 1 (zeroInput 2 1) r_1 τ then (prot.coinDist 1).p r_1 else 0) =
            coin0.p r_1 :=
        fun r_1 => by simp only [ha r_1, ↓reduceIte, prot]
      simp_rw [hite]; exact coin0.sum_one
    rw [h1, mul_one]
    classical
    unfold PrivCoinProtocol.partyProb probEvent
    rw [Fintype.sum_bool]
    have haT : prot.agrees 0 (zeroInput 2 0) true τ ↔ τ 0 = false ∧ τ 1 = true := by
      constructor
      · intro h; exact ⟨by simpa [prot, zeroInput] using h 0 rfl,
          by simpa [prot, zeroInput] using h 1 rfl⟩
      · rintro ⟨h0, h1⟩ t _; fin_cases t <;> simp [prot, zeroInput, h0, h1]
    have haF : prot.agrees 0 (zeroInput 2 0) false τ ↔ τ 0 = false ∧ τ 1 = false := by
      constructor
      · intro h; exact ⟨by simpa [prot, zeroInput] using h 0 rfl,
          by simpa [prot, zeroInput] using h 1 rfl⟩
      · rintro ⟨h0, h1⟩ t _; fin_cases t <;> simp [prot, zeroInput, h0, h1]
    simp only [haT, haF, prot, coin0]
    by_cases h0 : τ 0 = false <;> by_cases h1 : τ 1 = false <;> simp [h0, h1]
  have hp1 : ∀ τ : Fin 2 → Bool, (prot.transcriptDist (basisInput 0)).p τ =
      (if τ 0 = false ∧ τ 1 = false then 2 / 3 else 0) +
      (if τ 0 = true ∧ τ 1 = true then 1 / 3 else 0) := by
    intro τ
    rw [privCoinProtocol_rect, Fin.prod_univ_two]
    have h1 : prot.partyProb 1 (basisInput (0 : Fin 2) 1) τ = 1 := by
      classical
      unfold PrivCoinProtocol.partyProb probEvent
      have ha : ∀ r_1 : Bool, prot.agrees 1 (basisInput (0 : Fin 2) 1) r_1 τ := by
        intro r_1 t hown; exfalso; fin_cases t <;> simp [prot] at hown
      have hite : ∀ r_1 : Bool,
          (if prot.agrees 1 (basisInput (0 : Fin 2) 1) r_1 τ then (prot.coinDist 1).p r_1 else 0) =
            coin0.p r_1 :=
        fun r_1 => by simp only [ha r_1, ↓reduceIte, prot]
      simp_rw [hite]; exact coin0.sum_one
    rw [h1, mul_one]
    classical
    unfold PrivCoinProtocol.partyProb probEvent
    rw [Fintype.sum_bool]
    have haT : prot.agrees 0 (basisInput (0 : Fin 2) 0) true τ ↔ τ 0 = true ∧ τ 1 = true := by
      constructor
      · intro h; exact ⟨by simpa [prot, basisInput] using h 0 rfl,
          by simpa [prot, basisInput] using h 1 rfl⟩
      · rintro ⟨h0, h1⟩ t _; fin_cases t <;> simp [prot, basisInput, h0, h1]
    have haF : prot.agrees 0 (basisInput (0 : Fin 2) 0) false τ ↔ τ 0 = false ∧ τ 1 = false := by
      constructor
      · intro h; exact ⟨by simpa [prot, basisInput] using h 0 rfl,
          by simpa [prot, basisInput] using h 1 rfl⟩
      · rintro ⟨h0, h1⟩ t _; fin_cases t <;> simp [prot, basisInput, h0, h1]
    simp only [haT, haF, prot, coin0]
    by_cases h0 : τ 0 = false <;> by_cases h1 : τ 1 = false <;> simp [h0, h1]
  unfold tvDist
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun τ => (τ 0, τ 1)
      invFun := fun p i => if i.1 = 0 then p.1 else p.2
      left_inv := fun τ => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.sum_equiv e _ (fun p =>
      |(if p.1 = false ∧ p.2 = false then (2 / 3 : ℝ) else 0) +
       (if p.1 = false ∧ p.2 = true then 1 / 3 else 0) -
       ((if p.1 = false ∧ p.2 = false then 2 / 3 else 0) +
        (if p.1 = true ∧ p.2 = true then 1 / 3 else 0))|) (fun τ => by rw [hp0 τ, hp1 τ]; rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  norm_num

end Lemma16AndWitness

end PNP.KPW21CleanProtocolDisjointnessCore
