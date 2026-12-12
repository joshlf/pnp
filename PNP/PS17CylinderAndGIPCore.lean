/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.MultipartyNOFAndLSProtocolCore
import PNP.SherstovDirectionalDerivNOFDisjCore

/-!
# Active-Speaker Cylinder Intersections, Complex Box-Norm Lift, & Beyond-`log n` `GIP`

This module formalizes Sections 2.5–2.7, Section 3, and Fact A.1 of Vladimir V. Podolskii and
Alexander A. Sherstov, *"Inner Product and Set Disjointness: Beyond Logarithmically Many
Parties"* (ECCC Report No. 184, 2017; *ACM Transactions on Computation Theory* 12(4):24, 2020,
`doi:10.1145/3428671`), on top of `PNP.MultipartyNOFAndLSProtocolCore`,
`PNP.BPSNOFDiscrepancyAndGIPBounds`, and `PNP.SherstovDirectionalDerivNOFDisjCore`:

1. **Active-Speaker `ℓ`-Cylinder Intersections & Discrepancy Method (`Section 1`):**
   - Defines `S`-supported cylinder intersections (`CylPred.HasSupport`) and `ℓ`-cylinder
     intersections (`IsLCylPred`), proving that every leaf of `nofLeaves π` depends only on an
     active speaker set of size at most `min π.cost k` (`nofLeaves_activeSpeakers_support`,
     Fact 2.3).
   - Proves convexity of `ℓ`-discrepancy under finite mixtures (`hasLDiscrepancyBound_convex_sum`,
     Proposition 2.6), the active-speaker randomized discrepancy lower bound
     (`nof_rand_l_discrepancy_lb`, Corollary 2.4 & Theorem 2.5), and the zero-cost separation
     lemma (`randNOF_pos_cost_of_two_values`).

2. **Binomial Tail Bounds (`Section 2`):**
   - Defines `binomLe k ℓ := ∑ i ≤ ℓ, choose k i` and proves `(k / ℓ)^ℓ ≤ binomLe k ℓ ≤
     (e * k / ℓ)^ℓ ≤ (3 * k / ℓ)^ℓ` for `1 ≤ ℓ ≤ k` (Eq. (2.1)).

3. **Complex `Fact A.1` Iterated Cauchy–Schwarz Box-Norm Bound (`Section 3`):**
   - Proves the general complex `2^k`-tuple box-norm inequality (`fact_A1_complex_box_norm` and
     `fact_A1_complex_expect`, Chung–Tetali / Raz / Appendix A Fact A.1) over `ℂ` for any
     `k ≥ 1` and any finite product domain.

4. **Simultaneous NOF Protocols & Tight `GIP_{n,k}` Bounds (`Section 4`):**
   - Formalizes simultaneous NOF protocols (`SimNOFProtocol`, `SimRandNOFProtocol`) with
     deterministic compilation to `NOFProtocol` and constant-factor majority amplification.
   - Defines the truncated-weight distribution `υ_{n,k,ℓ}` (`upsilonProb`), proves the `ℓ`-party
     discrepancy bound `disc_ℓ(GIP_{n,k}, υ_{n,k,ℓ}) ≤ (1 - 1 / (2^{ℓ-1} * C(k, ≤ ℓ)))^n`
     via `BPSNOFDiscrepancyAndGIPBounds.gip_bns_discrepancy_bound` (`ps17_gip_l_discrepancy_ub`,
     Theorem 3.3), proves the beyond-`log n` randomized lower bound `ps17_gip_rand_nof_lb`
     (Theorem 3.4), and constructs the matching simultaneous randomized Grolmusz protocol
     `ps17_gip_simultaneous_ub` (Theorem 3.5).
-/

set_option autoImplicit false

namespace PNP.PS17CylinderAndGIPCore

open scoped BigOperators
open Finset
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.SherstovDirectionalDerivNOFDisjCore (RandNOFProtocol maj3Bool)

private theorem ite_t {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_f {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

private theorem eqRec_heq' {α : Type} {P : α → Type} {a b : α} (h : a = b) (v : P a) :
    (h ▸ v : P b) ≍ v := by subst h; rfl

private theorem fun_apply_heq {α : Type} {P : α → Type} (f : ∀ a, P a) {a b : α} (h : a = b) :
    f a ≍ f b := by subst h; rfl

/-! ## Section 1: Active-Speaker `ℓ`-Cylinder Intersections & Discrepancy Method -/

/-- Sign encoding into `ℝ`: `false ↦ +1`, `true ↦ -1`. -/
def ps17Sgn (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Partial sign encoding into `ℝ`: `some b ↦ ps17Sgn b`, `none ↦ 0`. -/
def ps17SgnOpt : Option Bool → ℝ
  | some b => ps17Sgn b
  | none => 0

/-- `|ps17Sgn b| = 1`. -/
@[simp] theorem abs_ps17Sgn (b : Bool) : |ps17Sgn b| = 1 := by
  cases b <;> norm_num [ps17Sgn]

/-- `ps17Sgn b * ps17Sgn b = 1`. -/
@[simp] theorem ps17Sgn_mul_self (b : Bool) : ps17Sgn b * ps17Sgn b = 1 := by
  cases b <;> norm_num [ps17Sgn]

/-- Casting integer `BPSNOFDiscrepancyAndGIPBounds.sgn b` to `ℝ` equals `ps17Sgn b`. -/
theorem int_sgn_cast_eq_ps17Sgn (b : Bool) :
    ((BPSNOFDiscrepancyAndGIPBounds.sgn b : Int) : ℝ) = ps17Sgn b := by
  cases b <;> norm_num [BPSNOFDiscrepancyAndGIPBounds.sgn, ps17Sgn]

/-- Casting `SherstovApproxDegreeDualCore.sgn b` equals `ps17Sgn b`. -/
theorem real_sgn_eq_ps17Sgn (b : Bool) :
    SherstovApproxDegreeDualCore.sgn b = ps17Sgn b := by
  cases b <;> rfl

/-- A Boolean cylinder intersection `C : CylPred k X` is `S`-supported if every party outside `S`
uses the trivial constant-`true` cylinder predicate. -/
def cylHasSupport {k : Nat} {X : Fin k → Type}
    (C : CylPred k X) (S : Finset (Fin k)) : Prop :=
  ∀ j : Fin k, j ∉ S → ∀ w : NOFView k X j, C j w = true

/-- A Boolean cylinder intersection `C` is an `ℓ`-cylinder intersection (`IsLCylPred ℓ C`) if
it is supported on some subset `S ⊆ Fin k` of cardinality at most `ℓ`. -/
def IsLCylPred {k : Nat} {X : Fin k → Type} (l : Nat) (C : CylPred k X) : Prop :=
  ∃ S : Finset (Fin k), S.card ≤ l ∧ cylHasSupport C S

/-- Support monotonicity: enlarging `S` preserves `cylHasSupport`. -/
theorem cylHasSupport_mono {k : Nat} {X : Fin k → Type} {C : CylPred k X}
    {S T : Finset (Fin k)} (hST : S ⊆ T) (hS : cylHasSupport C S) : cylHasSupport C T :=
  fun j hj w => hS j (fun h => hj (hST h)) w

/-- `IsLCylPred` is monotone in the active-speaker budget `ℓ`. -/
theorem isLCylPred_mono {k : Nat} {X : Fin k → Type} {C : CylPred k X}
    {l₁ l₂ : Nat} (hl : l₁ ≤ l₂) (h : IsLCylPred l₁ C) : IsLCylPred l₂ C :=
  let ⟨S, hSc, hS⟩ := h; ⟨S, le_trans hSc hl, hS⟩

/-- Every `CylPred k X` is trivially supported on `Finset.univ`, hence `IsLCylPred k C`. -/
theorem isLCylPred_k {k : Nat} {X : Fin k → Type} (C : CylPred k X) : IsLCylPred k C :=
  ⟨Finset.univ, by simp, fun _ h => absurd (Finset.mem_univ _) h⟩

/-- The universal cylinder intersection `CylPred.univ k X` is supported on `∅`. -/
theorem cylHasSupport_univ (k : Nat) (X : Fin k → Type) :
    cylHasSupport (CylPred.univ k X) ∅ :=
  fun _ _ _ => rfl

/-- Refining party `j`'s cylinder extends support from `S` to `insert j S`. -/
theorem cylHasSupport_refine {k : Nat} {X : Fin k → Type} {C : CylPred k X}
    {S : Finset (Fin k)} (hS : cylHasSupport C S) (j : Fin k) (g : NOFView k X j → Bool) :
    cylHasSupport (C.refine j g) (insert j S) := by
  intro j' hj' w
  have hne : j' ≠ j := fun h => hj' (h ▸ Finset.mem_insert_self j S)
  have hj'S : j' ∉ S := fun h => hj' (Finset.mem_insert_of_mem h)
  dsimp only [CylPred.refine]
  simp only [hne, ↓reduceDIte]
  exact hS j' hj'S w

/-- When `C` is `S`-supported, `cylInterEval C x = true` iff `C j (nofViewOf j x) = true`
for every `j ∈ S`. -/
theorem cylInterEval_eq_true_iff_of_hasSupport {k : Nat} {X : Fin k → Type}
    {C : CylPred k X} {S : Finset (Fin k)} (hS : cylHasSupport C S) (x : NOFDomain k X) :
    cylInterEval C x = true ↔ ∀ j ∈ S, C j (nofViewOf j x) = true := by
  rw [cylInterEval_eq_true_iff]
  refine ⟨fun h j _ => h j, fun h j => ?_⟩
  by_cases hj : j ∈ S
  · exact h j hj
  · exact hS j hj (nofViewOf j x)

/-- **Fact 2.3 (Active-Speaker `min(cost, k)`-Cylinder Intersection on `NOFProtocol`):**
Every leaf `(C, a)` in `nofLeaves π` is supported on an active-speaker set `S : Finset (Fin k)`
with `S.card ≤ min π.cost k`, hence is a `min(π.cost, k)`-cylinder intersection. -/
theorem nofLeaves_activeSpeakers_support {k : Nat} {X : Fin k → Type} {α : Type}
    (π : NOFProtocol k X α) :
    ∀ p ∈ nofLeaves π, ∃ S : Finset (Fin k), S.card ≤ min π.cost k ∧ cylHasSupport p.1 S := by
  induction π with
  | leaf a =>
      intro p hp
      simp only [nofLeaves, List.mem_singleton] at hp
      subst hp
      exact ⟨∅, by simp, cylHasSupport_univ k X⟩
  | speak j f l r ihl ihr =>
      intro p hp
      simp only [nofLeaves, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨S, hSc, hS⟩ := ihl q hq
        have hc : (insert j S).card ≤ (NOFProtocol.speak j f l r).cost := by
          have h2 := le_trans hSc (Nat.min_le_left _ _); have := Finset.card_insert_le j S
          dsimp [NOFProtocol.cost]; omega
        exact ⟨insert j S, le_min hc ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)),
          cylHasSupport_refine hS j (fun w => !f w)⟩
      · obtain ⟨S, hSc, hS⟩ := ihr q hq
        have hc : (insert j S).card ≤ (NOFProtocol.speak j f l r).cost := by
          have h2 := le_trans hSc (Nat.min_le_left _ _); have := Finset.card_insert_le j S
          dsimp [NOFProtocol.cost]; omega
        exact ⟨insert j S, le_min hc ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)),
          cylHasSupport_refine hS j f⟩

/-- Every leaf in `nofLeaves π` is an `IsLCylPred (min π.cost k)` cylinder intersection. -/
theorem nofLeaves_are_minCost_lCylPreds {k : Nat} {X : Fin k → Type} {α : Type}
    (π : NOFProtocol k X α) :
    ∀ p ∈ nofLeaves π, IsLCylPred (min π.cost k) p.1 :=
  fun p hp => let ⟨S, hSc, hS⟩ := nofLeaves_activeSpeakers_support π p hp; ⟨S, hSc, hS⟩

/-- Predicate asserting that `μ : Ω → ℝ` is a probability distribution supported on `dom`. -/
def IsProbDistOn {Ω : Type*} [Fintype Ω] (dom : Ω → Prop) (μ : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x : Ω, μ x) = 1 ∧ (∀ x, ¬ dom x → μ x = 0)

/-- Signed cylinder correlation of partial function `F` under measure `μ` on `C`. -/
def cylCorrReal {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (F : NOFDomain k X → Option Bool) (μ : NOFDomain k X → ℝ) (C : CylPred k X) : ℝ :=
  ∑ x : NOFDomain k X, if cylInterEval C x = true then μ x * ps17SgnOpt (F x) else 0

/-- `F` has `ℓ`-cylinder discrepancy at most `D` under `μ`. -/
def HasLDiscrepancyBound {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (F : NOFDomain k X → Option Bool) (μ : NOFDomain k X → ℝ) (l : Nat) (D : ℝ) : Prop :=
  ∀ C : CylPred k X, IsLCylPred l C → |cylCorrReal F μ C| ≤ D

/-- `F` has `S`-cylinder discrepancy at most `D` under `μ`. -/
def HasSDiscrepancyBound {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (F : NOFDomain k X → Option Bool) (μ : NOFDomain k X → ℝ) (S : Finset (Fin k))
    (D : ℝ) : Prop :=
  ∀ C : CylPred k X, cylHasSupport C S → |cylCorrReal F μ C| ≤ D

/-- `HasLDiscrepancyBound` is monotone downwards in the active-speaker budget `ℓ`. -/
theorem hasLDiscrepancyBound_of_le {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    {F : NOFDomain k X → Option Bool} {μ : NOFDomain k X → ℝ} {l₁ l₂ : Nat} {D : ℝ}
    (hl : l₁ ≤ l₂) (h : HasLDiscrepancyBound F μ l₂ D) : HasLDiscrepancyBound F μ l₁ D :=
  fun C hC => h C (isLCylPred_mono hl hC)

/-- **Proposition 2.6 (Convexity of `ℓ`-Discrepancy):**
Any finite nonnegative convex combination of distributions with `ℓ`-discrepancy bounds `D i`
satisfies the weighted discrepancy bound `∑ i ∈ I, w i * D i`. -/
theorem hasLDiscrepancyBound_convex_sum {ι : Type*} [Fintype ι] {k : Nat} {X : Fin k → Type}
    [∀ j, Fintype (X j)] {F : NOFDomain k X → Option Bool}
    (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (μ : ι → NOFDomain k X → ℝ) (D : ι → ℝ) {l : Nat}
    (hD : ∀ i ∈ I, HasLDiscrepancyBound F (μ i) l (D i)) :
    HasLDiscrepancyBound F (fun x => ∑ i ∈ I, w i * μ i x) l (∑ i ∈ I, w i * D i) := by
  intro C hC
  have hrew : cylCorrReal F (fun x => ∑ i ∈ I, w i * μ i x) C =
      ∑ i ∈ I, w i * cylCorrReal F (μ i) C := by
    dsimp only [cylCorrReal]
    have hpt (x : NOFDomain k X) :
        (if cylInterEval C x = true then (∑ i ∈ I, w i * μ i x) * ps17SgnOpt (F x) else 0) =
          ∑ i ∈ I, w i * (if cylInterEval C x = true then μ i x * ps17SgnOpt (F x) else 0) := by
      by_cases h : cylInterEval C x = true
      · simp only [h, ↓reduceIte, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp [h]
    simp_rw [hpt, Finset.sum_comm (s := (Finset.univ : Finset (NOFDomain k X))) (t := I)]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (hD i hi C hC) (hw i hi)

/-- Pointwise error probability of a randomized NOF protocol against a partial Boolean function. -/
noncomputable def randErrProbPartial {k : Nat} {X : Fin k → Type}
    (R : RandNOFProtocol k X Bool) (F : NOFDomain k X → Option Bool) (x : NOFDomain k X) : ℝ :=
  match F x with
  | some b => ∑ r : Fin R.numSeeds, if (R.proto r).eval x = b then 0 else R.weight r
  | none => 0

/-- For total Boolean functions `f`, `randErrProbPartial R (fun x => some (f x))` agrees with
`RandNOFProtocol.errProb`. -/
theorem randErrProbPartial_some {k : Nat} {X : Fin k → Type}
    (R : RandNOFProtocol k X Bool) (f : NOFDomain k X → Bool) (x : NOFDomain k X) :
    randErrProbPartial R (fun y => some (f y)) x = R.errProb f x := rfl

/-- **Theorem 2.5 / Corollary 2.4 (Active-Speaker Randomized Discrepancy Method, Eq. (2.11)):**
If `R` computes a partial Boolean function `F` with error at most `ε` on `dom F` and `μ` is a
probability distribution supported on `dom F` with `HasLDiscrepancyBound F μ (min R.cost k) D`
(`0 ≤ D`), then `1 - 2 * ε ≤ (2 : ℝ) ^ R.cost * D`. -/
theorem nof_rand_l_discrepancy_lb {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (F : NOFDomain k X → Option Bool) (μ : NOFDomain k X → ℝ)
    (hμ : IsProbDistOn (fun x => (F x).isSome) μ)
    (R : RandNOFProtocol k X Bool) {D ε : ℝ} (hD_nn : 0 ≤ D)
    (hdisc : HasLDiscrepancyBound F μ (min R.cost k) D)
    (herr : ∀ x b, F x = some b → randErrProbPartial R F x ≤ ε) :
    1 - 2 * ε ≤ (2 : ℝ) ^ R.cost * D := by
  let corr : ℝ := ∑ r : Fin R.numSeeds, R.weight r *
    ∑ x : NOFDomain k X, μ x * ps17SgnOpt (F x) * ps17Sgn ((R.proto r).eval x)
  have hcorr_lb : 1 - 2 * ε ≤ corr := by
    have hpt (x : NOFDomain k X) : (1 - 2 * ε) * μ x ≤
        μ x * ps17SgnOpt (F x) * ∑ r : Fin R.numSeeds, R.weight r * ps17Sgn ((R.proto r).eval x) := by
      cases hFx : F x with
      | none => simp [hμ.2.2 x (by simp [hFx])]
      | some b =>
          have hsum_eq : ps17Sgn b * ∑ r : Fin R.numSeeds, R.weight r * ps17Sgn ((R.proto r).eval x) =
              1 - 2 * randErrProbPartial R F x := by
            rw [Finset.mul_sum]
            have hterm (r : Fin R.numSeeds) :
                ps17Sgn b * (R.weight r * ps17Sgn ((R.proto r).eval x)) =
                  R.weight r - 2 * (if (R.proto r).eval x = b then 0 else R.weight r) := by
              by_cases hev : (R.proto r).eval x = b
              · rw [hev, ite_t rfl, show ps17Sgn b * (R.weight r * ps17Sgn b) =
                  R.weight r * (ps17Sgn b * ps17Sgn b) by ring, ps17Sgn_mul_self]; ring
              · rw [ite_f hev]
                have hneg : ps17Sgn ((R.proto r).eval x) = -ps17Sgn b := by
                  cases h1 : (R.proto r).eval x <;> cases h2 : b <;> simp_all [ps17Sgn]
                rw [hneg, show ps17Sgn b * (R.weight r * (-ps17Sgn b)) =
                  -(R.weight r * (ps17Sgn b * ps17Sgn b)) by ring, ps17Sgn_mul_self]; ring
            simp_rw [hterm, Finset.sum_sub_distrib, R.weight_sum, ← Finset.mul_sum, randErrProbPartial, hFx]
          have hmul := mul_le_mul_of_nonneg_right (by linarith [herr x b hFx] :
            1 - 2 * ε ≤ 1 - 2 * randErrProbPartial R F x) (hμ.1 x)
          rw [← hsum_eq] at hmul
          calc (1 - 2 * ε) * μ x ≤
                (ps17Sgn b * ∑ r : Fin R.numSeeds, R.weight r * ps17Sgn ((R.proto r).eval x)) * μ x := hmul
            _ = μ x * ps17SgnOpt (some b) *
                  ∑ r : Fin R.numSeeds, R.weight r * ps17Sgn ((R.proto r).eval x) := by simp [ps17SgnOpt]; ring
    have hsum_lb : (1 - 2 * ε) * (∑ x : NOFDomain k X, μ x) ≤
        ∑ x : NOFDomain k X, μ x * ps17SgnOpt (F x) *
          ∑ r : Fin R.numSeeds, R.weight r * ps17Sgn ((R.proto r).eval x) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hpt x
    rw [hμ.2.1, mul_one] at hsum_lb
    refine hsum_lb.trans_eq ?_
    have h1 : ∀ x : NOFDomain k X,
        μ x * ps17SgnOpt (F x) * ∑ r : Fin R.numSeeds, R.weight r * ps17Sgn ((R.proto r).eval x) =
          ∑ r : Fin R.numSeeds, R.weight r * (μ x * ps17SgnOpt (F x) * ps17Sgn ((R.proto r).eval x)) :=
      fun x => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hseed (r : Fin R.numSeeds) :
      |∑ x : NOFDomain k X, μ x * ps17SgnOpt (F x) * ps17Sgn ((R.proto r).eval x)| ≤
        (2 : ℝ) ^ R.cost * D := by
    rw [nofProtocol_partition_sum (R.proto r) (fun x a => μ x * ps17SgnOpt (F x) * ps17Sgn a)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hleaf (idx : Fin (nofLeaves (R.proto r)).length) :
        |∑ x : NOFDomain k X,
          if cylInterEval ((nofLeaves (R.proto r)).get idx).1 x = true
          then μ x * ps17SgnOpt (F x) * ps17Sgn ((nofLeaves (R.proto r)).get idx).2 else 0| ≤ D := by
      have hfac : (∑ x : NOFDomain k X,
          if cylInterEval ((nofLeaves (R.proto r)).get idx).1 x = true
          then μ x * ps17SgnOpt (F x) * ps17Sgn ((nofLeaves (R.proto r)).get idx).2 else 0) =
          ps17Sgn ((nofLeaves (R.proto r)).get idx).2 *
            cylCorrReal F μ ((nofLeaves (R.proto r)).get idx).1 := by
        rw [cylCorrReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      rw [hfac, abs_mul, abs_ps17Sgn, one_mul]
      have hsupp := nofLeaves_are_minCost_lCylPreds (R.proto r) _ (List.get_mem _ idx)
      exact hdisc _ (isLCylPred_mono (le_min (le_trans (Nat.min_le_left _ _) (R.cost_le r))
        (Nat.min_le_right _ _)) hsupp)
    refine (Finset.sum_le_sum fun idx _ => hleaf idx).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlen : ((nofLeaves (R.proto r)).length : ℝ) ≤ (2 : ℝ) ^ R.cost := by
      have h1 : (nofLeaves (R.proto r)).length ≤ 2 ^ (R.proto r).cost :=
        nofLeaves_length_le_two_pow_cost (R.proto r)
      have h2 : 2 ^ (R.proto r).cost ≤ 2 ^ R.cost :=
        Nat.pow_le_pow_right (by decide) (R.cost_le r)
      exact_mod_cast le_trans h1 h2
    exact mul_le_mul_of_nonneg_right hlen hD_nn
  have hcorr_ub : corr ≤ (2 : ℝ) ^ R.cost * D := by
    have hle : corr ≤ ∑ r : Fin R.numSeeds, R.weight r * ((2 : ℝ) ^ R.cost * D) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hseed r)) (R.weight_nonneg r)
    rw [← Finset.sum_mul, R.weight_sum, one_mul] at hle
    exact hle
  exact hcorr_lb.trans hcorr_ub

/-- If a partial function `F` takes both `some false` and `some true`, then any randomized
protocol with pointwise error `ε < 1 / 2` must communicate at least `1` bit (`1 ≤ R.cost`). -/
theorem randNOF_pos_cost_of_two_values {k : Nat} {X : Fin k → Type}
    (F : NOFDomain k X → Option Bool) {x₀ x₁ : NOFDomain k X}
    (hx₀ : F x₀ = some false) (hx₁ : F x₁ = some true) {ε : ℝ} (hε : 2 * ε < 1)
    (R : RandNOFProtocol k X Bool)
    (herr : ∀ x b, F x = some b → randErrProbPartial R F x ≤ ε) :
    1 ≤ R.cost := by
  by_contra h0
  have hR0 : R.cost = 0 := by omega
  have hconst : ∀ (π : NOFProtocol k X Bool), π.cost = 0 → ∀ y₁ y₂, π.eval y₁ = π.eval y₂ := by
    intro π hπ y₁ y₂
    cases π with
    | leaf a => rfl
    | speak j f l r => simp [NOFProtocol.cost] at hπ
  have hev_eq : ∀ r : Fin R.numSeeds, (R.proto r).eval x₀ = (R.proto r).eval x₁ := fun r =>
    hconst (R.proto r) (Nat.le_zero.mp (hR0 ▸ R.cost_le r)) x₀ x₁
  have hsum_one : randErrProbPartial R F x₀ + randErrProbPartial R F x₁ = 1 := by
    dsimp only [randErrProbPartial]
    rw [hx₀, hx₁, ← Finset.sum_add_distrib]
    have hpt (r : Fin R.numSeeds) :
        (if (R.proto r).eval x₀ = false then (0 : ℝ) else R.weight r) +
          (if (R.proto r).eval x₁ = true then (0 : ℝ) else R.weight r) = R.weight r := by
      rw [← hev_eq r]
      cases (R.proto r).eval x₀ <;> simp
    simp_rw [hpt, R.weight_sum]
  have he0 := herr x₀ false hx₀
  have he1 := herr x₁ true hx₁
  linarith

/-- Reindexing coordinates along `σ : Fin k ≃ Fin k` preserves `IsLCylPred l` and cylinder
correlations of real-weighted measures. -/
theorem cylCorrReal_reindex {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (σ : Fin k ≃ Fin k) (F : NOFDomain k X → Option Bool) (μ : NOFDomain k X → ℝ)
    (C : CylPred k X) :
    ∃ C' : CylPred k (fun i => X (σ i)),
      cylCorrReal F μ C =
        cylCorrReal (fun y => F (fun j => σ.apply_symm_apply j ▸ y (σ.symm j)))
          (fun y => μ (fun j => σ.apply_symm_apply j ▸ y (σ.symm j))) C' ∧
      ∀ S : Finset (Fin k), cylHasSupport C S →
        cylHasSupport C' (Finset.univ.filter fun i => σ i ∈ S) := by
  let X' : Fin k → Type := fun i => X (σ i)
  let eDom : NOFDomain k X' ≃ NOFDomain k X :=
    { toFun := fun y j => σ.apply_symm_apply j ▸ y (σ.symm j)
      invFun := fun x i => x (σ i)
      left_inv := fun y => funext fun i =>
        eq_of_heq ((eqRec_heq' (P := X) (σ.apply_symm_apply (σ i)) (y (σ.symm (σ i)))).trans
          (fun_apply_heq y (σ.symm_apply_apply i)))
      right_inv := fun x => funext fun j =>
        eq_of_heq ((eqRec_heq' (P := X) (σ.apply_symm_apply j) (x (σ (σ.symm j)))).trans
          (fun_apply_heq x (σ.apply_symm_apply j))) }
  let C' : CylPred k X' := fun i w =>
    C (σ i) (fun j hj =>
      σ.apply_symm_apply j ▸ w (σ.symm j) (fun heq => hj (by rw [← heq, σ.apply_symm_apply])))
  refine ⟨C', ?_, ?_⟩
  · rw [cylCorrReal, cylCorrReal]
    symm
    refine Fintype.sum_equiv eDom _ _ fun y => ?_
    have hcyl : cylInterEval C' y = cylInterEval C (eDom y) := by
      apply Bool.eq_iff_iff.mpr
      simp only [cylInterEval_eq_true_iff]
      constructor
      · intro h j
        have hi := h (σ.symm j)
        dsimp only [C'] at hi
        revert hi
        generalize hsym : σ.symm j = i
        have hj : σ i = j := by rw [← hsym, σ.apply_symm_apply]
        subst hj
        intro hi
        convert hi using 2
        funext r hr
        simp [eDom, nofViewOf]
      · intro h i
        have hj := h (σ i)
        convert hj using 2
        funext r hr
        simp [eDom, nofViewOf]
    rw [hcyl]
    rfl
  · intro S hS i hi w
    have hnot : σ i ∉ S := by
      intro hmem
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
    exact hS (σ i) hnot _

/-! ## Section 2: Binomial Tail Bounds (`Eq. (2.1)`) -/

/-- Sum of binomial coefficients `binomLe k ℓ := ∑ i ∈ Finset.range (ℓ + 1), Nat.choose k i`. -/
def binomLe (k l : Nat) : Nat :=
  ∑ i ∈ Finset.range (l + 1), Nat.choose k i

/-- `binomLe k ℓ` is always positive (`0 < binomLe k ℓ`). -/
theorem binomLe_pos (k l : Nat) : 0 < binomLe k l := by
  have h0 : 0 ∈ Finset.range (l + 1) := Finset.mem_range.mpr (Nat.succ_pos l)
  have hle : Nat.choose k 0 ≤ binomLe k l :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  exact Nat.lt_of_lt_of_le (by simp) hle

/-- `binomLe k k = 2 ^ k`. -/
@[simp] theorem binomLe_self (k : Nat) : binomLe k k = 2 ^ k :=
  Nat.sum_range_choose k

/-- `binomLe k ℓ` is monotone in `ℓ`. -/
theorem binomLe_mono_right (k : Nat) {l₁ l₂ : Nat} (hl : l₁ ≤ l₂) :
    binomLe k l₁ ≤ binomLe k l₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hl))

/-- `binomLe k ℓ` equals `2 ^ k` whenever `k ≤ ℓ`. -/
theorem binomLe_eq_two_pow_of_le {k l : Nat} (hkl : k ≤ l) : binomLe k l = 2 ^ k := by
  have hge : binomLe k k ≤ binomLe k l := binomLe_mono_right k hkl
  have hle : binomLe k l ≤ binomLe k k := by
    dsimp only [binomLe]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkl))]
    intro i _ hi
    have hki : k < i := by
      rw [Finset.mem_range] at hi
      omega
    exact Nat.choose_eq_zero_of_lt hki
  rw [le_antisymm hle hge, binomLe_self]

/-- `binomLe k ℓ ≤ 2 ^ k` for all `k, ℓ`. -/
theorem binomLe_le_two_pow (k l : Nat) : binomLe k l ≤ 2 ^ k := by
  rcases le_or_gt l k with hlk | hkl
  · exact (binomLe_mono_right k hlk).trans (le_of_eq (binomLe_self k))
  · exact le_of_eq (binomLe_eq_two_pow_of_le (le_of_lt hkl))

/-- **Eq. (2.1) Lower Bound (`pow_div_le_choose`):**
For `1 ≤ ℓ ≤ k`, `(k / ℓ) ^ ℓ ≤ Nat.choose k ℓ ≤ binomLe k ℓ`. -/
theorem pow_div_le_choose {k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    ((k : ℝ) / (l : ℝ)) ^ l ≤ (Nat.choose k l : ℝ) := by
  have hprod : (∏ j ∈ Finset.range l, ((k - j : Nat) : ℝ)) =
      (Nat.choose k l : ℝ) * (l.factorial : ℝ) := by
    have hdesc : (∏ j ∈ Finset.range l, ((k - j : Nat) : ℝ)) = (k.descFactorial l : ℝ) := by
      clear hl hlk
      induction l with
      | zero => simp
      | succ r ih =>
          rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
          push_cast; ring
    rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring
  have hfac_eq : (∏ j ∈ Finset.range l, ((l - j : Nat) : ℝ)) = (l.factorial : ℝ) := by
    clear hl hlk hprod
    induction l with
    | zero => simp
    | succ r ih =>
        rw [Finset.prod_range_succ']
        have hsub : (∏ j ∈ Finset.range r, ((r + 1 - (j + 1) : Nat) : ℝ)) =
            ∏ j ∈ Finset.range r, ((r - j : Nat) : ℝ) :=
          Finset.prod_congr rfl fun j _ => by congr 1; omega
        rw [hsub, ih, Nat.sub_zero, Nat.factorial_succ]
        push_cast; ring
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hfac_pos : (0 : ℝ) < (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
  have hstep : (∏ j ∈ Finset.range l, ((k : ℝ) / (l : ℝ))) ≤
      ∏ j ∈ Finset.range l, ((k - j : Nat) : ℝ) / ((l - j : Nat) : ℝ) := by
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
    have hjl : j < l := Finset.mem_range.mp hj
    have hlj_pos : (0 : ℝ) < ((l - j : Nat) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjl
    rw [div_le_div_iff₀ hl_pos hlj_pos]
    have hnat : k * (l - j) ≤ (k - j) * l := by
      zify [le_of_lt (lt_of_lt_of_le hjl hlk), le_of_lt hjl]
      nlinarith
    exact_mod_cast hnat
  rw [Finset.prod_const, Finset.card_range, Finset.prod_div_distrib, hprod, hfac_eq] at hstep
  have hdiv : ((Nat.choose k l : ℝ) * (l.factorial : ℝ)) / (l.factorial : ℝ) =
      (Nat.choose k l : ℝ) := by
    field_simp [ne_of_gt hfac_pos]
  rwa [hdiv] at hstep

/-- **Eq. (2.1) Lower Bound on `binomLe`:** `((k : ℝ) / (l : ℝ)) ^ l ≤ (binomLe k l : ℝ)`. -/
theorem pow_div_le_binomLe {k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    ((k : ℝ) / (l : ℝ)) ^ l ≤ (binomLe k l : ℝ) := by
  have h1 := pow_div_le_choose hl hlk
  have h2 : (Nat.choose k l : ℝ) ≤ (binomLe k l : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := fun i => Nat.choose k i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self l))
  exact h1.trans h2

/-- **Eq. (2.1) Upper Bound (`binomLe_le_exp_mul_div_pow`):**
For `1 ≤ ℓ ≤ k`, `(binomLe k ℓ : ℝ) ≤ (Real.exp 1 * k / ℓ) ^ ℓ`. -/
theorem binomLe_le_exp_mul_div_pow {k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (binomLe k l : ℝ) ≤ (Real.exp 1 * (k : ℝ) / (l : ℝ)) ^ l := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le hl hlk
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  let x : ℝ := (l : ℝ) / (k : ℝ)
  have hx_pos : 0 < x := div_pos hl_pos hk_pos
  have hx_le : x ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hlk)
  have hsum1 : x ^ l * (binomLe k l : ℝ) ≤
      ∑ i ∈ Finset.range (l + 1), (Nat.choose k i : ℝ) * x ^ i := by
    dsimp only [binomLe]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_comm (x ^ l)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hx_pos) hx_le hil)
      (Nat.cast_nonneg _)
  have hsum2 : (∑ i ∈ Finset.range (l + 1), (Nat.choose k i : ℝ) * x ^ i) ≤
      ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * x ^ i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hlk)) ?_
    intro i _ _; positivity
  have hbin : (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * x ^ i) = (x + 1) ^ k := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, mul_comm]
  have hexp : (x + 1) ^ k ≤ Real.exp 1 ^ l := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ x + 1) (Real.add_one_le_exp x) k
    rw [← Real.exp_nat_mul] at h1
    have hkx : (k : ℝ) * x = (l : ℝ) := by
      dsimp only [x]; field_simp [ne_of_gt hk_pos]
    rw [hkx, show (l : ℝ) = (l : Nat) * (1 : ℝ) by ring, Real.exp_nat_mul] at h1
    exact h1
  have hmul : x ^ l * (binomLe k l : ℝ) ≤ Real.exp 1 ^ l := hsum1.trans (hsum2.trans (hbin ▸ hexp))
  have hinv : (binomLe k l : ℝ) ≤ (Real.exp 1 / x) ^ l := by
    rw [div_pow, le_div_iff₀ (pow_pos hx_pos l), mul_comm]
    exact hmul
  refine hinv.trans_eq ?_
  congr 1
  dsimp only [x]
  field_simp [ne_of_gt hk_pos, ne_of_gt hl_pos]

/-- Algebraic `3`-constant form of Eq. (2.1): `(binomLe k ℓ : ℝ) ≤ (3 * k / ℓ) ^ ℓ`
for `1 ≤ ℓ ≤ k`. -/
theorem binomLe_le_three_mul_div_pow {k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (binomLe k l : ℝ) ≤ (3 * (k : ℝ) / (l : ℝ)) ^ l := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have he3 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  refine (binomLe_le_exp_mul_div_pow hl hlk).trans (pow_le_pow_left₀ (by positivity) ?_ l)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he3 (Nat.cast_nonneg _))
    (le_of_lt hl_pos)

/-! ## Section 3: Complex `Fact A.1` (Iterated Cauchy–Schwarz Box-Norm Bound) -/

/-- `z`-indexed corner of the box `(u₀, u₁)` in `NOFDomain k U`: coordinate `j` chooses `u₁ j`
when `z j = true` and `u₀ j` when `z j = false`. -/
def boxCorner {k : Nat} {U : Fin k → Type}
    (u₀ u₁ : NOFDomain k U) (z : Fin k → Bool) : NOFDomain k U :=
  fun j => if z j then u₁ j else u₀ j

/-- Parity predicate on `z : Fin k → Bool`: `true` iff `z` has evenly many `true` entries. -/
def boxHammingEven (k : Nat) (z : Fin k → Bool) : Bool :=
  decide ((Finset.univ.filter fun j : Fin k => z j = true).card % 2 = 0)

/-- Conjugation sign applied to `φ(u^z)` in Fact A.1: identity if `|z|` is even, `starRingEnd ℂ`
if `|z|` is odd. -/
noncomputable def conjIfOdd (b : Bool) (w : ℂ) : ℂ :=
  if b then w else starRingEnd ℂ w

/-- Complex `k`-party BNS / Chung–Tetali / Raz box-norm kernel sum over `(u₀, u₁)`. -/
noncomputable def complexBoxSum {k : Nat} {U : Fin k → Type} [∀ j, Fintype (U j)]
    (φ : NOFDomain k U → ℂ) : ℂ :=
  ∑ u₀ : NOFDomain k U, ∑ u₁ : NOFDomain k U,
    ∏ z : Fin k → Bool, conjIfOdd (boxHammingEven k z) (φ (boxCorner u₀ u₁ z))

private theorem conjIfOdd_mul (b : Bool) (z w : ℂ) :
    conjIfOdd b (z * w) = conjIfOdd b z * conjIfOdd b w := by
  cases b <;> simp [conjIfOdd]

private theorem conjIfOdd_conj (b : Bool) (z : ℂ) :
    conjIfOdd b (starRingEnd ℂ z) = conjIfOdd (!b) z := by
  cases b <;> simp [conjIfOdd]

private theorem boxHammingEven_cases {m : Nat} (c : Bool) (z : Fin m → Bool) :
    boxHammingEven (m + 1) (Fin.cases c z) =
      if c then !(boxHammingEven m z) else boxHammingEven m z := by
  dsimp only [boxHammingEven]
  let S := Finset.univ.filter fun j : Fin (m + 1) => Fin.cases c z j = true
  let S' := Finset.univ.filter fun j : Fin m => z j = true
  have hcard : S.card = (if c then 1 else 0) + S'.card := by
    by_cases hc : c = true
    · subst hc
      have h0 : (0 : Fin (m + 1)) ∈ S := by simp [S]
      have her : S.erase 0 = S'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j
        refine Fin.cases (by simp) (fun i => by simp [S, S']) j
      have hsc := Finset.card_erase_add_one h0
      rw [her, Finset.card_map] at hsc
      simp only [↓reduceIte]; omega
    · have hcf : c = false := Bool.eq_false_iff.mpr hc
      subst hcf
      have heq : S = S'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j
        refine Fin.cases (by simp [S]) (fun i => by simp [S, S']) j
      rw [heq, Finset.card_map]
      simp
  rw [hcard]
  cases c
  · simp [S']
  · simp only [↓reduceIte]
    dsimp only [S']
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

private theorem complexBoxSum_split {m : Nat} {U : Fin (m + 2) → Type} [∀ j, Fintype (U j)]
    (φ : NOFDomain (m + 2) U → ℂ) :
    complexBoxSum φ = ∑ p : U 0 × U 0,
      complexBoxSum (fun v : NOFDomain (m + 1) (tailFam U) =>
        φ (Fin.cases p.1 v) * starRingEnd ℂ (φ (Fin.cases p.2 v))) := by
  dsimp only [complexBoxSum]
  let eDom : NOFDomain (m + 2) U ≃ U 0 × NOFDomain (m + 1) (tailFam U) := headTailEquiv U
  let eBool : (Fin (m + 2) → Bool) ≃ Bool × (Fin (m + 1) → Bool) := headTailEquiv (fun _ => Bool)
  rw [Fintype.sum_equiv eDom _ (fun p => ∑ u₁ : NOFDomain (m + 2) U,
      ∏ z : Fin (m + 2) → Bool,
        conjIfOdd (boxHammingEven (m + 2) z) (φ (boxCorner (Fin.cases p.1 p.2) u₁ z)))
      (fun u => by
        dsimp only [eDom, headTailEquiv, Equiv.coe_fn_mk]
        have hu : Fin.cases (u 0) (fun i => u i.succ) = u :=
          funext fun j => Fin.cases rfl (fun _ => rfl) j
        rw [hu]),
    Fintype.sum_prod_type]
  have hinner (a₀ : U 0) (v₀ : NOFDomain (m + 1) (tailFam U)) :
      (∑ u₁ : NOFDomain (m + 2) U, ∏ z : Fin (m + 2) → Bool,
        conjIfOdd (boxHammingEven (m + 2) z) (φ (boxCorner (Fin.cases a₀ v₀) u₁ z))) =
      ∑ a₁ : U 0, ∑ v₁ : NOFDomain (m + 1) (tailFam U),
        ∏ z' : Fin (m + 1) → Bool,
          conjIfOdd (boxHammingEven (m + 1) z')
            (φ (Fin.cases a₀ (boxCorner v₀ v₁ z')) *
              starRingEnd ℂ (φ (Fin.cases a₁ (boxCorner v₀ v₁ z')))) := by
    rw [Fintype.sum_equiv eDom _ (fun p => ∏ z : Fin (m + 2) → Bool,
        conjIfOdd (boxHammingEven (m + 2) z)
          (φ (boxCorner (Fin.cases a₀ v₀) (Fin.cases p.1 p.2) z)))
        (fun u => by
          dsimp only [eDom, headTailEquiv, Equiv.coe_fn_mk]
          have hu : Fin.cases (u 0) (fun i => u i.succ) = u :=
            funext fun j => Fin.cases rfl (fun _ => rfl) j
          rw [hu]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Fintype.prod_equiv eBool _ (fun bz =>
        conjIfOdd (boxHammingEven (m + 2) (Fin.cases bz.1 bz.2))
          (φ (boxCorner (Fin.cases a₀ v₀) (Fin.cases a₁ v₁) (Fin.cases bz.1 bz.2))))
        (fun z => by
          dsimp only [eBool, headTailEquiv, Equiv.coe_fn_mk]
          have hz : Fin.cases (z 0) (fun i => z i.succ) = z :=
            funext fun j => Fin.cases rfl (fun _ => rfl) j
          rw [hz]),
      Fintype.prod_prod_type, Fintype.prod_bool]
    have hcor (c : Bool) (z' : Fin (m + 1) → Bool) :
        boxCorner (Fin.cases a₀ v₀) (Fin.cases a₁ v₁) (Fin.cases c z') =
          Fin.cases (if c then a₁ else a₀) (boxCorner v₀ v₁ z') := by
      funext j
      refine Fin.cases rfl (fun _ => rfl) j
    simp_rw [hcor, boxHammingEven_cases]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z' _ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte, conjIfOdd_mul, conjIfOdd_conj]
    ring
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  calc ∑ a₀ : U 0, ∑ v₀ : NOFDomain (m + 1) (tailFam U), ∑ a₁ : U 0,
        ∑ v₁ : NOFDomain (m + 1) (tailFam U), _
      = ∑ a₀ : U 0, ∑ a₁ : U 0, ∑ v₀ : NOFDomain (m + 1) (tailFam U),
          ∑ v₁ : NOFDomain (m + 1) (tailFam U), _ := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := rfl

/-- `complexBoxSum φ` is always a nonnegative real number: `(complexBoxSum φ).im = 0` and
`0 ≤ (complexBoxSum φ).re`. -/
theorem complexBoxSum_nonneg_real :
    ∀ (m : Nat) (U : Fin (m + 1) → Type) [∀ j, Fintype (U j)]
      (φ : NOFDomain (m + 1) U → ℂ),
      (complexBoxSum φ).im = 0 ∧ 0 ≤ (complexBoxSum φ).re
  | 0, U, _, φ => by
      have hbox : complexBoxSum φ = (∑ u₀ : NOFDomain 1 U, φ u₀) *
          starRingEnd ℂ (∑ u₁ : NOFDomain 1 U, φ u₁) := by
        dsimp only [complexBoxSum]
        let e1 : (Fin 1 → Bool) ≃ Bool :=
          { toFun := fun z => z 0
            invFun := fun b _ => b
            left_inv := fun z => funext fun i => by rw [Fin.eq_zero i]
            right_inv := fun _ => rfl }
        have hprod (u₀ u₁ : NOFDomain 1 U) :
            (∏ z : Fin 1 → Bool,
              conjIfOdd (boxHammingEven 1 z) (φ (boxCorner u₀ u₁ z))) =
              φ u₀ * starRingEnd ℂ (φ u₁) := by
          rw [Fintype.prod_equiv e1 _ (fun b =>
            conjIfOdd (boxHammingEven 1 (fun _ => b)) (φ (boxCorner u₀ u₁ (fun _ => b))))
            (fun z => by
              dsimp only [e1, Equiv.coe_fn_mk]
              have hz : (fun _ : Fin 1 => z 0) = z := funext fun i => by rw [Fin.eq_zero i]
              rw [hz]), Fintype.prod_bool]
          have hT : boxHammingEven 1 (fun _ => true) = false := by decide
          have hF : boxHammingEven 1 (fun _ => false) = true := by decide
          have hcT : boxCorner u₀ u₁ (fun _ => true) = u₁ := funext fun _ => rfl
          have hcF : boxCorner u₀ u₁ (fun _ => false) = u₀ := funext fun _ => rfl
          rw [hT, hF, hcT, hcF, conjIfOdd, conjIfOdd, ite_t rfl, ite_f Bool.false_ne_true]
          ring
        simp_rw [hprod, ← Finset.mul_sum, ← Finset.sum_mul, map_sum]
      rw [hbox, Complex.mul_conj]
      exact ⟨by simp, by exact Complex.normSq_nonneg _⟩
  | m + 1, U, _, φ => by
      rw [complexBoxSum_split]
      have hpt (p : U 0 × U 0) := complexBoxSum_nonneg_real m (tailFam U)
        (fun v => φ (Fin.cases p.1 v) * starRingEnd ℂ (φ (Fin.cases p.2 v)))
      refine ⟨?_, ?_⟩
      · rw [Complex.im_sum]
        exact Finset.sum_eq_zero fun p _ => (hpt p).1
      · rw [Complex.re_sum]
        exact Finset.sum_nonneg fun p _ => (hpt p).2

/-- Since `complexBoxSum φ` is real and nonnegative, its norm equals its real part. -/
theorem norm_complexBoxSum_eq_re {m : Nat} {U : Fin (m + 1) → Type} [∀ j, Fintype (U j)]
    (φ : NOFDomain (m + 1) U → ℂ) :
    ‖complexBoxSum φ‖ = (complexBoxSum φ).re := by
  obtain ⟨him, hre⟩ := complexBoxSum_nonneg_real m U φ
  have heq : complexBoxSum φ = ((complexBoxSum φ).re : ℂ) := Complex.ext rfl him
  conv_lhs => rw [heq]
  rw [Complex.norm_real, Real.norm_of_nonneg hre]

private theorem real_sum_pow_two_pow_le {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ a ∈ s, 0 ≤ g a) :
    ∀ m : Nat, (∑ a ∈ s, g a) ^ (2 ^ m) ≤ (s.card : ℝ) ^ (2 ^ m - 1) * ∑ a ∈ s, (g a) ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      have ih := real_sum_pow_two_pow_le s g hg m
      have hsq : (∑ a ∈ s, (g a) ^ (2 ^ m)) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ((g a) ^ (2 ^ m)) ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun a => (g a) ^ (2 ^ m))
      have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hexp : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by rw [Nat.pow_succ]; omega
      calc (∑ a ∈ s, g a) ^ (2 ^ (m + 1)) = ((∑ a ∈ s, g a) ^ (2 ^ m)) ^ 2 := by rw [hpow, pow_mul]
        _ ≤ ((s.card : ℝ) ^ (2 ^ m - 1) * ∑ a ∈ s, (g a) ^ (2 ^ m)) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (Finset.sum_nonneg hg) _) ih 2
        _ = (s.card : ℝ) ^ (2 * (2 ^ m - 1)) * (∑ a ∈ s, (g a) ^ (2 ^ m)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ m - 1) 2]
        _ ≤ (s.card : ℝ) ^ (2 * (2 ^ m - 1)) * ((s.card : ℝ) * ∑ a ∈ s, ((g a) ^ (2 ^ m)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (s.card : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ a ∈ s, (g a) ^ (2 ^ (m + 1)) := by
            rw [← mul_assoc, ← pow_succ, hexp]
            congr 1; exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, ← hpow]

/-- **Complex `Fact A.1` (Chung–Tetali / Raz / PS17 Appendix A Box-Norm Bound):**
For every `m : Nat` (`k = m + 1 ≥ 1` parties), finite coordinate domains `U : Fin (m + 1) → Type`,
complex function `φ : NOFDomain (m + 1) U → ℂ`, and cylinder intersection `C : CylPred (m + 1) U`:
`‖∑ u, φ u * 1_{C(u)}‖^{2^{m+1}} * |Ω|^2 ≤ |Ω|^{2^{m+1}} * ‖complexBoxSum φ‖`. -/
theorem fact_A1_complex_box_norm :
    ∀ (m : Nat) (U : Fin (m + 1) → Type) [∀ j, Fintype (U j)]
      (φ : NOFDomain (m + 1) U → ℂ) (C : CylPred (m + 1) U),
      ‖∑ u : NOFDomain (m + 1) U,
          φ u * (if cylInterEval C u = true then (1 : ℂ) else 0)‖ ^ (2 ^ (m + 1)) *
          (Fintype.card (NOFDomain (m + 1) U) : ℝ) ^ 2 ≤
        (Fintype.card (NOFDomain (m + 1) U) : ℝ) ^ (2 ^ (m + 1)) * ‖complexBoxSum φ‖
  | 0, U, _, φ, C => by
      let w0 : NOFView 1 U 0 := fun i hi => absurd (Fin.eq_zero i) hi
      have hconst : ∀ u : NOFDomain 1 U, cylInterEval C u = C 0 w0 := by
        intro u
        apply Bool.eq_iff_iff.mpr
        simp only [cylInterEval_eq_true_iff]
        refine ⟨fun h => ?_, fun h j => ?_⟩
        · convert h 0 using 2; funext i hi; exact absurd (Fin.eq_zero i) hi
        · have hj : j = 0 := Fin.eq_zero j
          subst hj; convert h using 2; funext i hi; exact absurd (Fin.eq_zero i) hi
      have hbox : complexBoxSum φ = (∑ u₀ : NOFDomain 1 U, φ u₀) *
          starRingEnd ℂ (∑ u₁ : NOFDomain 1 U, φ u₁) := by
        dsimp only [complexBoxSum]
        let e1 : (Fin 1 → Bool) ≃ Bool :=
          { toFun := fun z => z 0
            invFun := fun b _ => b
            left_inv := fun z => funext fun i => by rw [Fin.eq_zero i]
            right_inv := fun _ => rfl }
        have hprod (u₀ u₁ : NOFDomain 1 U) :
            (∏ z : Fin 1 → Bool,
              conjIfOdd (boxHammingEven 1 z) (φ (boxCorner u₀ u₁ z))) =
              φ u₀ * starRingEnd ℂ (φ u₁) := by
          rw [Fintype.prod_equiv e1 _ (fun b =>
            conjIfOdd (boxHammingEven 1 (fun _ => b)) (φ (boxCorner u₀ u₁ (fun _ => b))))
            (fun z => by
              dsimp only [e1, Equiv.coe_fn_mk]
              have hz : (fun _ : Fin 1 => z 0) = z := funext fun i => by rw [Fin.eq_zero i]
              rw [hz]), Fintype.prod_bool]
          have hT : boxHammingEven 1 (fun _ => true) = false := by decide
          have hF : boxHammingEven 1 (fun _ => false) = true := by decide
          have hcT : boxCorner u₀ u₁ (fun _ => true) = u₁ := funext fun _ => rfl
          have hcF : boxCorner u₀ u₁ (fun _ => false) = u₀ := funext fun _ => rfl
          rw [hT, hF, hcT, hcF, conjIfOdd, conjIfOdd, ite_t rfl, ite_f Bool.false_ne_true]
          ring
        simp_rw [hprod, ← Finset.mul_sum, ← Finset.sum_mul, map_sum]
      have hsq : ‖∑ u : NOFDomain 1 U,
            φ u * (if cylInterEval C u = true then (1 : ℂ) else 0)‖ ^ (2 ^ 1) ≤
          ‖complexBoxSum φ‖ := by
        rw [hbox, Complex.norm_mul, Complex.norm_conj, ← sq, pow_one]
        cases hb : C 0 w0
        · simp [hconst, hb]
        · simp [hconst, hb]
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hsq (sq_nonneg (Fintype.card (NOFDomain 1 U) : ℝ))
  | m + 1, U, _, φ, C => by
      let U0 := U 0
      let Ut := tailFam U
      let DomT := NOFDomain (m + 1) Ut
      let Dom := NOFDomain (m + 2) U
      let eSplit : Dom ≃ U0 × DomT := headTailEquiv U
      let C0 (v : DomT) : ℂ := if C 0 (fun j hj => by
        refine Fin.cases (fun h => absurd rfl h) (fun i _ => v i) j hj) = true then 1 else 0
      let tailC (a : U0) (v : DomT) : Bool :=
        (List.finRange (m + 1)).all fun j => C j.succ (nofViewOf j.succ (Fin.cases a v))
      let Ctail (a : U0) (v : DomT) : ℂ := if tailC a v = true then 1 else 0
      have hsplit_cyl (a : U0) (v : DomT) :
          (if cylInterEval C (Fin.cases a v) = true then (1 : ℂ) else 0) =
            C0 v * Ctail a v := by
        dsimp only [C0, Ctail]
        have hv0 : (fun j (hj : j ≠ 0) =>
            Fin.cases (motive := fun t => t ≠ 0 → U t)
              (fun h => absurd rfl h) (fun i _ => v i) j hj) = nofViewOf 0 (Fin.cases a v) := by
          funext j hj
          induction j using Fin.cases with
          | zero => exact absurd rfl hj
          | succ i => simp [nofViewOf]
        have hcyl : cylInterEval C (Fin.cases a v) =
            (C 0 (nofViewOf 0 (Fin.cases a v)) && tailC a v) := by
          apply Bool.eq_iff_iff.mpr
          simp only [cylInterEval_eq_true_iff, Bool.and_eq_true, tailC, List.all_eq_true,
            List.mem_finRange, forall_const]
          constructor
          · intro h; exact ⟨h 0, fun j => h j.succ⟩
          · rintro ⟨h0, ht⟩ j; exact Fin.cases h0 ht j
        rw [hv0, hcyl]
        cases C 0 (nofViewOf 0 (Fin.cases a v)) <;> cases tailC a v <;> simp
      let inner (v : DomT) : ℂ := ∑ a : U0, φ (Fin.cases a v) * Ctail a v
      have hrew : (∑ u : Dom, φ u * (if cylInterEval C u = true then (1 : ℂ) else 0)) =
          ∑ v : DomT, C0 v * inner v := by
        rw [Fintype.sum_equiv eSplit _ (fun p =>
          φ (Fin.cases p.1 p.2) * (if cylInterEval C (Fin.cases p.1 p.2) = true then (1 : ℂ) else 0))
          (fun u => by
            dsimp only [eSplit, headTailEquiv, Equiv.coe_fn_mk]
            have hu : (Fin.cases (u 0) (fun i => u i.succ) : Dom) = u :=
              funext fun j => Fin.cases rfl (fun _ => rfl) j
            change (φ u * if cylInterEval C u = true then 1 else 0) =
              φ (Fin.cases (u 0) fun i => u i.succ) *
                if cylInterEval C (Fin.cases (u 0) fun i => u i.succ) = true then 1 else 0
            rw [hu]),
          Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [inner]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hsplit_cyl a v]
        ring
      have hC0_norm (v : DomT) : ‖C0 v‖ ≤ 1 := by
        dsimp only [C0]; split_ifs <;> norm_num
      have hcs : ‖∑ v : DomT, C0 v * inner v‖ ^ 2 ≤
          (Fintype.card DomT : ℝ) * ∑ v : DomT, ‖inner v‖ ^ 2 := by
        have htri : ‖∑ v : DomT, C0 v * inner v‖ ≤ ∑ v : DomT, ‖inner v‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hC0_norm v)
        have hsq : (∑ v : DomT, ‖inner v‖) ^ 2 ≤
            ((Finset.univ : Finset DomT).card : ℝ) * ∑ v : DomT, ‖inner v‖ ^ 2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq
            (Finset.univ : Finset DomT) (fun _ => (1 : ℝ)) (fun v => ‖inner v‖)
        simp only [Finset.card_univ] at hsq
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
      let S (p : U0 × U0) : ℝ :=
        ‖∑ v : DomT, (φ (Fin.cases p.1 v) * starRingEnd ℂ (φ (Fin.cases p.2 v))) *
          (if cylInterEval (restrictCylPair C p.1 p.2) v = true then (1 : ℂ) else 0)‖
      have hsq_expand : ((∑ v : DomT, ‖inner v‖ ^ 2 : ℝ) : ℂ) =
          ∑ p : U0 × U0, ∑ v : DomT,
            (φ (Fin.cases p.1 v) * starRingEnd ℂ (φ (Fin.cases p.2 v))) *
              (if cylInterEval (restrictCylPair C p.1 p.2) v = true then (1 : ℂ) else 0) := by
        have hpt (v : DomT) : ((‖inner v‖ ^ 2 : ℝ) : ℂ) = ∑ a₀ : U0, ∑ a₁ : U0,
            (φ (Fin.cases a₀ v) * starRingEnd ℂ (φ (Fin.cases a₁ v))) *
              (Ctail a₀ v * starRingEnd ℂ (Ctail a₁ v)) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; dsimp only [inner]; rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₀ _ => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a₁ _ => by rw [map_mul]; ring
        rw [Complex.ofReal_sum]; simp_rw [hpt]; rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₀ _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun v _ => ?_
        let t0 : Bool := (List.finRange (m + 1)).all fun j => C j.succ (nofViewOf j.succ (Fin.cases a₀ v))
        let t1 : Bool := (List.finRange (m + 1)).all fun j => C j.succ (nofViewOf j.succ (Fin.cases a₁ v))
        have hcr : Ctail a₀ v * starRingEnd ℂ (Ctail a₁ v) =
            if cylInterEval (restrictCylPair C a₀ a₁) v = true then (1 : ℂ) else 0 := by
          rw [cylInterEval_restrictCylPair]
          change (if t0 = true then (1 : ℂ) else 0) * starRingEnd ℂ (if t1 = true then (1 : ℂ) else 0) =
            if (t0 && t1) = true then (1 : ℂ) else 0
          cases t0 <;> cases t1 <;> simp
        rw [hcr]
      have hpeel : ‖∑ u : Dom, φ u * (if cylInterEval C u = true then (1 : ℂ) else 0)‖ ^ 2 ≤
          (Fintype.card DomT : ℝ) * ∑ p : U0 × U0, S p := by
        rw [hrew]; refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        have hnorm_sum : ∑ v : DomT, ‖inner v‖ ^ 2 = ‖((∑ v : DomT, ‖inner v‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [hnorm_sum, hsq_expand]; exact norm_sum_le _ _
      have hjensen := real_sum_pow_two_pow_le (Finset.univ : Finset (U0 × U0)) S
        (fun _ _ => norm_nonneg _) (m + 1)
      have hcard_prod : ((Finset.univ : Finset (U0 × U0)).card : ℝ) = (Fintype.card U0 : ℝ) ^ 2 := by simp [sq]
      rw [hcard_prod] at hjensen
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hpow_succ : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hstep1 : ‖∑ u : Dom, φ u * (if cylInterEval C u = true then (1 : ℂ) else 0)‖ ^ (2 ^ (m + 2)) ≤
          (Fintype.card DomT : ℝ) ^ (2 ^ (m + 1)) * (((Fintype.card U0 : ℝ) ^ 2) ^ (2 ^ (m + 1) - 1) *
            ∑ p : U0 × U0, (S p) ^ (2 ^ (m + 1))) := by
        calc ‖∑ u : Dom, φ u * (if cylInterEval C u = true then (1 : ℂ) else 0)‖ ^ (2 ^ (m + 2))
            = (‖∑ u : Dom, φ u * (if cylInterEval C u = true then (1 : ℂ) else 0)‖ ^ 2) ^ (2 ^ (m + 1)) := by
              rw [hpow_succ, pow_mul]
          _ ≤ ((Fintype.card DomT : ℝ) * ∑ p : U0 × U0, S p) ^ (2 ^ (m + 1)) :=
              pow_le_pow_left₀ (sq_nonneg _) hpeel _
          _ = (Fintype.card DomT : ℝ) ^ (2 ^ (m + 1)) * (∑ p : U0 × U0, S p) ^ (2 ^ (m + 1)) := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hjensen (by positivity)
      have hih_sum : (∑ p : U0 × U0, (S p) ^ (2 ^ (m + 1))) * (Fintype.card DomT : ℝ) ^ 2 ≤
          (Fintype.card DomT : ℝ) ^ (2 ^ (m + 1)) * ‖complexBoxSum φ‖ := by
        rw [Finset.sum_mul]
        have hbox_sum : (∑ p : U0 × U0, ‖complexBoxSum (fun v : DomT =>
            φ (Fin.cases p.1 v) * starRingEnd ℂ (φ (Fin.cases p.2 v)))‖) = ‖complexBoxSum φ‖ := by
          simp_rw [norm_complexBoxSum_eq_re]; rw [← Complex.re_sum, ← complexBoxSum_split φ]
        rw [← hbox_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ => fact_A1_complex_box_norm m Ut
          (fun v => φ (Fin.cases p.1 v) * starRingEnd ℂ (φ (Fin.cases p.2 v))) (restrictCylPair C p.1 p.2)
      have hcard_eq : (Fintype.card Dom : ℝ) = (Fintype.card U0 : ℝ) * (Fintype.card DomT : ℝ) := by
        exact_mod_cast card_nofDomain_succ U
      have hu0_exp : ((Fintype.card U0 : ℝ) ^ 2) ^ (2 ^ (m + 1) - 1) * (Fintype.card U0 : ℝ) ^ 2 =
          (Fintype.card U0 : ℝ) ^ (2 ^ (m + 2)) := by
        rw [← pow_succ, Nat.sub_add_cancel h1, ← pow_mul, ← hpow_succ]
      have hdt_exp : (Fintype.card DomT : ℝ) ^ (2 ^ (m + 1)) * (Fintype.card DomT : ℝ) ^ (2 ^ (m + 1)) =
          (Fintype.card DomT : ℝ) ^ (2 ^ (m + 2)) := by rw [← pow_add, ← Nat.two_mul, ← hpow_succ]
      rw [hcard_eq, mul_pow, mul_pow]
      calc ‖∑ u : Dom, φ u * (if cylInterEval C u = true then (1 : ℂ) else 0)‖ ^ (2 ^ (m + 2)) *
            ((Fintype.card U0 : ℝ) ^ 2 * (Fintype.card DomT : ℝ) ^ 2)
          ≤ ((Fintype.card DomT : ℝ) ^ (2 ^ (m + 1)) * (((Fintype.card U0 : ℝ) ^ 2) ^ (2 ^ (m + 1) - 1) *
              ∑ p : U0 × U0, (S p) ^ (2 ^ (m + 1)))) *
              ((Fintype.card U0 : ℝ) ^ 2 * (Fintype.card DomT : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hstep1 (by positivity)
        _ = (Fintype.card DomT : ℝ) ^ (2 ^ (m + 1)) *
              ((((Fintype.card U0 : ℝ) ^ 2) ^ (2 ^ (m + 1) - 1) * (Fintype.card U0 : ℝ) ^ 2) *
                ((∑ p : U0 × U0, (S p) ^ (2 ^ (m + 1))) * (Fintype.card DomT : ℝ) ^ 2)) := by ring
        _ ≤ (Fintype.card DomT : ℝ) ^ (2 ^ (m + 1)) * ((Fintype.card U0 : ℝ) ^ (2 ^ (m + 2)) *
              ((Fintype.card DomT : ℝ) ^ (2 ^ (m + 1)) * ‖complexBoxSum φ‖)) := by
            rw [hu0_exp]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hih_sum (by positivity)) (by positivity)
        _ = (Fintype.card U0 : ℝ) ^ (2 ^ (m + 2)) * (Fintype.card DomT : ℝ) ^ (2 ^ (m + 2)) *
              ‖complexBoxSum φ‖ := by rw [← hdt_exp]; ring

/-- Expectation form of Complex `Fact A.1` whenever all coordinate spaces are nonempty. -/
theorem fact_A1_complex_expect {m : Nat} {U : Fin (m + 1) → Type} [∀ j, Fintype (U j)]
    (hU : ∀ j, 0 < Fintype.card (U j))
    (φ : NOFDomain (m + 1) U → ℂ) (C : CylPred (m + 1) U) :
    (‖∑ u : NOFDomain (m + 1) U,
        φ u * (if cylInterEval C u = true then (1 : ℂ) else 0)‖ /
        (Fintype.card (NOFDomain (m + 1) U) : ℝ)) ^ (2 ^ (m + 1)) ≤
      (complexBoxSum φ).re / (Fintype.card (NOFDomain (m + 1) U) : ℝ) ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (NOFDomain (m + 1) U) : ℝ) := by
    have : 0 < Fintype.card (NOFDomain (m + 1) U) := by
      rw [Fintype.card_pi]
      exact Finset.prod_pos fun j _ => hU j
    exact_mod_cast this
  have hbox := fact_A1_complex_box_norm m U φ C
  rw [norm_complexBoxSum_eq_re] at hbox
  rw [div_pow, div_le_div_iff₀ (pow_pos hcard_pos _) (pow_pos hcard_pos 2)]
  exact hbox.trans_eq (mul_comm _ _)

/-! ## Section 4: Simultaneous NOF Protocols & Tight `GIP_{n,k}` Lower and Upper Bounds -/

/-- Explicit `k`-party simultaneous NOF protocol: each player `j` broadcasts a fixed-length
message depending only on `nofViewOf j x`, and a referee combines all broadcasts. -/
structure SimNOFProtocol (k : Nat) (X : Fin k → Type) (β : Type) where
  -- Message length in bits broadcast by party `j`.
  msgLen : Fin k → Nat
  -- Message bits computed by party `j` from its forehead view `NOFView k X j`.
  msg : (j : Fin k) → NOFView k X j → Fin (msgLen j) → Bool
  -- Deterministic referee combining all `k` players' broadcasts.
  combine : ((j : Fin k) → Fin (msgLen j) → Bool) → β

/-- Total simultaneous communication cost `∑ j, msgLen j`. -/
def SimNOFProtocol.simCost {k : Nat} {X : Fin k → Type} {β : Type}
    (s : SimNOFProtocol k X β) : Nat :=
  ∑ j : Fin k, s.msgLen j

/-- Direct evaluation semantics of a simultaneous NOF protocol. -/
def SimNOFProtocol.eval {k : Nat} {X : Fin k → Type} {β : Type}
    (s : SimNOFProtocol k X β) (x : NOFDomain k X) : β :=
  s.combine (fun j => s.msg j (nofViewOf j x))

private def sendBits {k : Nat} {X : Fin k → Type} {β : Type} (j : Fin k) :
    (len : Nat) → (NOFView k X j → Fin len → Bool) →
      ((Fin len → Bool) → NOFProtocol k X β) → NOFProtocol k X β
  | 0, _, cont => cont Fin.elim0
  | n + 1, f, cont =>
      .speak j (fun w => f w ⟨0, Nat.succ_pos n⟩)
        (sendBits j n (fun w i => f w i.succ) (fun tl => cont (Fin.cons false tl)))
        (sendBits j n (fun w i => f w i.succ) (fun tl => cont (Fin.cons true tl)))

private theorem sendBits_eval {k : Nat} {X : Fin k → Type} {β : Type} (j : Fin k)
    (x : NOFDomain k X) :
    ∀ (len : Nat) (f : NOFView k X j → Fin len → Bool)
      (cont : (Fin len → Bool) → NOFProtocol k X β),
      (sendBits j len f cont).eval x = (cont (f (nofViewOf j x))).eval x
  | 0, f, cont => by
      have h0 : f (nofViewOf j x) = Fin.elim0 := funext fun i => i.elim0
      simp [sendBits, h0]
  | n + 1, f, cont => by
      simp only [sendBits, NOFProtocol.eval]
      have hw : (fun i (_ : i ≠ j) => x i) = nofViewOf j x := rfl
      rw [hw]
      cases hb : f (nofViewOf j x) ⟨0, Nat.succ_pos n⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sendBits_eval j x n (fun w i => f w i.succ) (fun tl => cont (Fin.cons false tl))]
        congr 2
        funext i
        refine Fin.cases (by simpa using hb) (fun r => by simp) i
      · simp only [↓reduceIte]
        rw [sendBits_eval j x n (fun w i => f w i.succ) (fun tl => cont (Fin.cons true tl))]
        congr 2
        funext i
        refine Fin.cases (by simpa using hb) (fun r => by simp) i

private theorem sendBits_cost {k : Nat} {X : Fin k → Type} {β : Type} (j : Fin k) :
    ∀ (len : Nat) (f : NOFView k X j → Fin len → Bool)
      (cont : (Fin len → Bool) → NOFProtocol k X β) (C : Nat),
      (∀ v, (cont v).cost ≤ C) → (sendBits j len f cont).cost ≤ len + C
  | 0, _, cont, C, h => by simpa [sendBits] using h Fin.elim0
  | n + 1, f, cont, C, h => by
      simp only [sendBits, NOFProtocol.cost]
      have hL := sendBits_cost j n (fun w i => f w i.succ)
        (fun tl => cont (Fin.cons false tl)) C (fun v => h _)
      have hR := sendBits_cost j n (fun w i => f w i.succ)
        (fun tl => cont (Fin.cons true tl)) C (fun v => h _)
      omega

private def simCompileAux {k : Nat} {X : Fin k → Type} {β : Type}
    (s : SimNOFProtocol k X β) :
    (t : Nat) → ((j : Fin k) → Fin (s.msgLen j) → Bool) → NOFProtocol k X β
  | 0, acc => .leaf (s.combine acc)
  | t + 1, acc =>
      if ht : t < k then
        let j : Fin k := ⟨t, ht⟩
        sendBits j (s.msgLen j) (s.msg j) fun v =>
          simCompileAux s t (Function.update acc j v)
      else simCompileAux s t acc

private theorem simCompileAux_eval {k : Nat} {X : Fin k → Type} {β : Type}
    (s : SimNOFProtocol k X β) (x : NOFDomain k X) :
    ∀ (t : Nat) (acc : (j : Fin k) → Fin (s.msgLen j) → Bool),
      (simCompileAux s t acc).eval x =
        s.combine (fun j => if j.val < t then s.msg j (nofViewOf j x) else acc j)
  | 0, acc => by simp [simCompileAux, NOFProtocol.eval]
  | t + 1, acc => by
      dsimp only [simCompileAux]
      by_cases ht : t < k
      · simp only [ht, ↓reduceDIte, sendBits_eval, simCompileAux_eval]
        congr 1; funext j
        by_cases hj : j.val < t + 1
        · by_cases hjt : j.val = t
          · rw [ite_f (by omega : ¬ j.val < t), ite_t hj, show j = ⟨t, ht⟩ from Fin.ext hjt,
              Function.update_self]
          · simp [show j.val < t by omega, hj]
        · simp [show ¬ j.val < t by omega, hj, show j ≠ ⟨t, ht⟩ from fun h => hj (by rw [h]; simp)]
      · simp only [ht, ↓reduceDIte, simCompileAux_eval]
        congr 1; funext j
        have hj1 : j.val < t := lt_of_lt_of_le j.isLt (Nat.le_of_not_lt ht)
        have hj2 : j.val < t + 1 := Nat.lt_succ_of_lt hj1
        simp [hj1, hj2]

private theorem simCompileAux_cost {k : Nat} {X : Fin k → Type} {β : Type}
    (s : SimNOFProtocol k X β) :
    ∀ (t : Nat) (acc : (j : Fin k) → Fin (s.msgLen j) → Bool),
      (simCompileAux s t acc).cost ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < t), s.msgLen j
  | 0, acc => by simp [simCompileAux, NOFProtocol.cost]
  | t + 1, acc => by
      dsimp only [simCompileAux]
      by_cases ht : t < k
      · simp only [ht, ↓reduceDIte]
        let j : Fin k := ⟨t, ht⟩
        have hsub : Finset.univ.filter (fun i : Fin k => i.val < t + 1) =
            insert j (Finset.univ.filter (fun i : Fin k => i.val < t)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j]; omega
        rw [hsub, Finset.sum_insert (by simp [j] : j ∉ Finset.univ.filter fun i : Fin k => i.val < t)]
        exact sendBits_cost j (s.msgLen j) (s.msg j) _ _ fun v =>
          simCompileAux_cost s t (Function.update acc j v)
      · simp only [ht, ↓reduceDIte]
        have heq : Finset.univ.filter (fun i : Fin k => i.val < t + 1) =
            Finset.univ.filter (fun i : Fin k => i.val < t) := by
          ext i; have hi := i.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [heq]; exact simCompileAux_cost s t acc

/-- Compile a `SimNOFProtocol` into a sequential `NOFProtocol` with identical semantics and
cost at most `s.simCost`. -/
def SimNOFProtocol.toNOFProtocol {k : Nat} {X : Fin k → Type} {β : Type}
    (s : SimNOFProtocol k X β) : NOFProtocol k X β :=
  simCompileAux s k (fun _j _i => false)

/-- Compiling `SimNOFProtocol` preserves evaluation on every input `x`. -/
theorem SimNOFProtocol.toNOFProtocol_eval {k : Nat} {X : Fin k → Type} {β : Type}
    (s : SimNOFProtocol k X β) (x : NOFDomain k X) :
    s.toNOFProtocol.eval x = s.eval x := by
  dsimp only [SimNOFProtocol.toNOFProtocol, SimNOFProtocol.eval]
  rw [simCompileAux_eval]
  congr 1
  funext j
  simp [j.isLt]

/-- Compiling `SimNOFProtocol` satisfies `s.toNOFProtocol.cost ≤ s.simCost`. -/
theorem SimNOFProtocol.toNOFProtocol_cost_le {k : Nat} {X : Fin k → Type} {β : Type}
    (s : SimNOFProtocol k X β) :
    s.toNOFProtocol.cost ≤ s.simCost := by
  dsimp only [SimNOFProtocol.toNOFProtocol, SimNOFProtocol.simCost]
  refine (simCompileAux_cost s k _).trans_eq ?_
  congr 1
  ext j
  simp

/-- Parallel execution of two simultaneous protocols with a binary output combiner. -/
def simPair {k : Nat} {X : Fin k → Type} {β₁ β₂ γ : Type}
    (s₁ : SimNOFProtocol k X β₁) (s₂ : SimNOFProtocol k X β₂) (f : β₁ → β₂ → γ) :
    SimNOFProtocol k X γ where
  msgLen j := s₁.msgLen j + s₂.msgLen j
  msg j w i :=
    if h : i.val < s₁.msgLen j then s₁.msg j w ⟨i.val, h⟩
    else s₂.msg j w ⟨i.val - s₁.msgLen j, by omega⟩
  combine b :=
    f (s₁.combine fun j i => b j ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)
      (s₂.combine fun j i => b j ⟨s₁.msgLen j + i.val, by omega⟩)

/-- Evaluation of `simPair`. -/
theorem simPair_eval {k : Nat} {X : Fin k → Type} {β₁ β₂ γ : Type}
    (s₁ : SimNOFProtocol k X β₁) (s₂ : SimNOFProtocol k X β₂) (f : β₁ → β₂ → γ)
    (x : NOFDomain k X) :
    (simPair s₁ s₂ f).eval x = f (s₁.eval x) (s₂.eval x) := by
  dsimp only [simPair, SimNOFProtocol.eval]
  congr 1
  · congr 1; funext j i; simp [i.isLt]
  · congr 1; funext j i
    have hnot : ¬ (s₁.msgLen j + i.val < s₁.msgLen j) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Cost of `simPair` is exact sum of costs. -/
theorem simPair_cost {k : Nat} {X : Fin k → Type} {β₁ β₂ γ : Type}
    (s₁ : SimNOFProtocol k X β₁) (s₂ : SimNOFProtocol k X β₂) (f : β₁ → β₂ → γ) :
    (simPair s₁ s₂ f).simCost = s₁.simCost + s₂.simCost := by
  dsimp only [simPair, SimNOFProtocol.simCost]
  exact Finset.sum_add_distrib

/-- Parallel execution of `m` simultaneous protocols indexed by `Fin m`. -/
def simTuple {k m : Nat} {X : Fin k → Type} {β γ : Type}
    (s : Fin m → SimNOFProtocol k X β) (f : (Fin m → β) → γ) : SimNOFProtocol k X γ :=
  match m with
  | 0 =>
      { msgLen := fun _ => 0
        msg := fun _ _ i => i.elim0
        combine := fun _ => f Fin.elim0 }
  | _ + 1 =>
      simPair (s 0) (simTuple (fun t => s t.succ) (fun v => v))
        (fun b₀ tl => f (Fin.cons b₀ tl))

/-- Evaluation of `simTuple`. -/
theorem simTuple_eval {k : Nat} {X : Fin k → Type} {β γ : Type} :
    ∀ {m : Nat} (s : Fin m → SimNOFProtocol k X β) (f : (Fin m → β) → γ) (x : NOFDomain k X),
      (simTuple s f).eval x = f (fun t => (s t).eval x)
  | 0, _, f, _ => by
      dsimp only [simTuple, SimNOFProtocol.eval]
      congr 1; funext t; exact t.elim0
  | m + 1, s, f, x => by
      dsimp only [simTuple]
      rw [simPair_eval, simTuple_eval (fun t => s t.succ) (fun v => v) x]
      congr 1
      funext t
      refine Fin.cases rfl (fun r => rfl) t

/-- Cost of `simTuple` is the sum of the component simultaneous costs. -/
theorem simTuple_cost {k : Nat} {X : Fin k → Type} {β γ : Type} :
    ∀ {m : Nat} (s : Fin m → SimNOFProtocol k X β) (f : (Fin m → β) → γ),
      (simTuple s f).simCost = ∑ t : Fin m, (s t).simCost
  | 0, _, _ => by simp [simTuple, SimNOFProtocol.simCost]
  | _m + 1, s, f => by
      dsimp only [simTuple]
      rw [simPair_cost, simTuple_cost (fun t => s t.succ) (fun v => v), Fin.sum_univ_succ]

/-- Public-coin randomized `k`-party simultaneous NOF protocol. -/
structure SimRandNOFProtocol (k : Nat) (X : Fin k → Type) (β : Type) where
  -- Number of public-coin seeds.
  numSeeds : Nat
  -- At least one seed.
  numSeeds_pos : 0 < numSeeds
  -- Probability weight of each seed.
  weight : Fin numSeeds → ℝ
  -- Weights are nonnegative.
  weight_nonneg : ∀ r, 0 ≤ weight r
  -- Total probability mass equals 1.
  weight_sum : (∑ r : Fin numSeeds, weight r) = 1
  -- Simultaneous deterministic protocol run on seed `r`.
  proto : Fin numSeeds → SimNOFProtocol k X β
  -- Worst-case simultaneous communication cost across all seeds.
  cost : Nat
  -- Every seed protocol has simultaneous cost at most `cost`.
  cost_le : ∀ r, (proto r).simCost ≤ cost

/-- Compile a `SimRandNOFProtocol` into a `RandNOFProtocol` preserving cost and evaluation. -/
def SimRandNOFProtocol.toRandNOFProtocol {k : Nat} {X : Fin k → Type} {β : Type}
    (S : SimRandNOFProtocol k X β) : RandNOFProtocol k X β where
  numSeeds := S.numSeeds
  numSeeds_pos := S.numSeeds_pos
  weight := S.weight
  weight_nonneg := S.weight_nonneg
  weight_sum := S.weight_sum
  proto r := (S.proto r).toNOFProtocol
  cost := S.cost
  cost_le r := le_trans (S.proto r).toNOFProtocol_cost_le (S.cost_le r)

/-- Pointwise error probability of `S.toRandNOFProtocol` expressed directly via `SimNOFProtocol.eval`. -/
theorem SimRandNOFProtocol.errProb_eq {k : Nat} {X : Fin k → Type} {β : Type} [DecidableEq β]
    (S : SimRandNOFProtocol k X β) (f : NOFDomain k X → β) (x : NOFDomain k X) :
    S.toRandNOFProtocol.errProb f x =
      ∑ r : Fin S.numSeeds, if (S.proto r).eval x = f x then 0 else S.weight r := by
  dsimp only [RandNOFProtocol.errProb, SimRandNOFProtocol.toRandNOFProtocol]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [SimNOFProtocol.toNOFProtocol_eval]

private noncomputable def fin3Equiv (s : Nat) : Fin (s ^ 3) ≃ Fin s × Fin s × Fin s :=
  (Fin.castOrderIso (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)).toEquiv.trans
    (Fintype.equivFin (Fin s × Fin s × Fin s)).symm

/-- Simultaneous 3-fold majority amplification: triples cost and maps error `p` to `3p^2 - 2p^3`. -/
noncomputable def simRand_maj3 {k : Nat} {X : Fin k → Type}
    (S : SimRandNOFProtocol k X Bool) : SimRandNOFProtocol k X Bool where
  numSeeds := S.numSeeds ^ 3
  numSeeds_pos := pow_pos S.numSeeds_pos 3
  weight idx :=
    let p := fin3Equiv S.numSeeds idx
    S.weight p.1 * S.weight p.2.1 * S.weight p.2.2
  weight_nonneg _ :=
    mul_nonneg (mul_nonneg (S.weight_nonneg _) (S.weight_nonneg _)) (S.weight_nonneg _)
  weight_sum := by
    rw [Fintype.sum_equiv (fin3Equiv S.numSeeds) _
      (fun p => S.weight p.1 * S.weight p.2.1 * S.weight p.2.2) (fun _ => rfl),
      Fintype.sum_prod_type]
    have h2 (a : Fin S.numSeeds) : (∑ b : Fin S.numSeeds, S.weight a * S.weight b) = S.weight a := by
      rw [← Finset.mul_sum, S.weight_sum, mul_one]
    have h1 (a b : Fin S.numSeeds) :
        (∑ c : Fin S.numSeeds, S.weight a * S.weight b * S.weight c) = S.weight a * S.weight b := by
      rw [← Finset.mul_sum, S.weight_sum, mul_one]
    simp_rw [Fintype.sum_prod_type, h1, h2, S.weight_sum]
  proto idx :=
    let p := fin3Equiv S.numSeeds idx
    simPair (S.proto p.1) (simPair (S.proto p.2.1) (S.proto p.2.2) Prod.mk)
      (fun b₀ p2 => maj3Bool b₀ p2.1 p2.2)
  cost := 3 * S.cost
  cost_le idx := by
    dsimp only
    rw [simPair_cost, simPair_cost]
    have h0 := S.cost_le (fin3Equiv S.numSeeds idx).1
    have h1 := S.cost_le (fin3Equiv S.numSeeds idx).2.1
    have h2 := S.cost_le (fin3Equiv S.numSeeds idx).2.2
    omega

/-- Exact error polynomial for `simRand_maj3`: `p' = 3 * p^2 - 2 * p^3`. -/
theorem simRand_maj3_errProb_eq {k : Nat} {X : Fin k → Type}
    (S : SimRandNOFProtocol k X Bool) (f : NOFDomain k X → Bool) (x : NOFDomain k X) :
    (simRand_maj3 S).toRandNOFProtocol.errProb f x =
      3 * (S.toRandNOFProtocol.errProb f x) ^ 2 - 2 * (S.toRandNOFProtocol.errProb f x) ^ 3 := by
  let ind (r : Fin S.numSeeds) : ℝ := if (S.proto r).eval x = f x then 0 else 1
  let p_err := S.toRandNOFProtocol.errProb f x
  rw [SimRandNOFProtocol.errProb_eq]
  change (∑ idx : Fin (S.numSeeds ^ 3),
      if (simPair (S.proto (fin3Equiv S.numSeeds idx).1)
            (simPair (S.proto (fin3Equiv S.numSeeds idx).2.1) (S.proto (fin3Equiv S.numSeeds idx).2.2) Prod.mk)
          (fun b₀ p2 => maj3Bool b₀ p2.1 p2.2)).eval x = f x
      then (0 : ℝ)
      else S.weight (fin3Equiv S.numSeeds idx).1 * S.weight (fin3Equiv S.numSeeds idx).2.1 *
          S.weight (fin3Equiv S.numSeeds idx).2.2) = _
  have hterm (idx : Fin (S.numSeeds ^ 3)) :
      (if (simPair (S.proto (fin3Equiv S.numSeeds idx).1)
            (simPair (S.proto (fin3Equiv S.numSeeds idx).2.1) (S.proto (fin3Equiv S.numSeeds idx).2.2) Prod.mk)
          (fun b₀ p2 => maj3Bool b₀ p2.1 p2.2)).eval x = f x
       then (0 : ℝ)
       else S.weight (fin3Equiv S.numSeeds idx).1 * S.weight (fin3Equiv S.numSeeds idx).2.1 *
          S.weight (fin3Equiv S.numSeeds idx).2.2) =
      let p := fin3Equiv S.numSeeds idx
      S.weight p.1 * S.weight p.2.1 * S.weight p.2.2 *
        (ind p.1 * ind p.2.1 + ind p.1 * ind p.2.2 + ind p.2.1 * ind p.2.2 -
          2 * ind p.1 * ind p.2.1 * ind p.2.2) := by
    rw [simPair_eval, simPair_eval]
    dsimp only [ind]
    cases (S.proto (fin3Equiv S.numSeeds idx).1).eval x <;>
      cases (S.proto (fin3Equiv S.numSeeds idx).2.1).eval x <;>
      cases (S.proto (fin3Equiv S.numSeeds idx).2.2).eval x <;>
      cases f x <;> simp [maj3Bool] <;> ring
  simp_rw [hterm]
  rw [Fintype.sum_equiv (fin3Equiv S.numSeeds) _
    (fun p => S.weight p.1 * S.weight p.2.1 * S.weight p.2.2 *
      (ind p.1 * ind p.2.1 + ind p.1 * ind p.2.2 + ind p.2.1 * ind p.2.2 -
        2 * ind p.1 * ind p.2.1 * ind p.2.2)) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hp_eq : (∑ r : Fin S.numSeeds, S.weight r * ind r) = p_err := by
    rw [show p_err = S.toRandNOFProtocol.errProb f x from rfl, SimRandNOFProtocol.errProb_eq]
    exact Finset.sum_congr rfl fun r _ => by dsimp only [ind]; split_ifs <;> ring
  have hlin (a b : ℝ) : (∑ r : Fin S.numSeeds, (a * S.weight r + b * (S.weight r * ind r))) =
      a + b * p_err := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, S.weight_sum, hp_eq, mul_one]
  have h12 (r₁ r₂ : Fin S.numSeeds) :
      (∑ r₃ : Fin S.numSeeds, S.weight r₁ * S.weight r₂ * S.weight r₃ *
        (ind r₁ * ind r₂ + ind r₁ * ind r₃ + ind r₂ * ind r₃ - 2 * ind r₁ * ind r₂ * ind r₃)) =
      S.weight r₁ * S.weight r₂ *
        (ind r₁ * ind r₂ + ind r₁ * p_err + ind r₂ * p_err - 2 * ind r₁ * ind r₂ * p_err) := by
    rw [show (∑ r₃, _) = ∑ r₃, ((S.weight r₁ * S.weight r₂ * ind r₁ * ind r₂) * S.weight r₃ +
      (S.weight r₁ * S.weight r₂ * (ind r₁ + ind r₂ - 2 * ind r₁ * ind r₂)) *
        (S.weight r₃ * ind r₃)) from Finset.sum_congr rfl fun _ _ => by ring, hlin]
    ring
  have h1 (r₁ : Fin S.numSeeds) :
      (∑ r₂ : Fin S.numSeeds, S.weight r₁ * S.weight r₂ *
        (ind r₁ * ind r₂ + ind r₁ * p_err + ind r₂ * p_err - 2 * ind r₁ * ind r₂ * p_err)) =
      S.weight r₁ * (2 * ind r₁ * p_err + p_err ^ 2 - 2 * ind r₁ * p_err ^ 2) := by
    rw [show (∑ r₂, _) = ∑ r₂, ((S.weight r₁ * ind r₁ * p_err) * S.weight r₂ +
      (S.weight r₁ * (ind r₁ + p_err - 2 * ind r₁ * p_err)) * (S.weight r₂ * ind r₂)) from
      Finset.sum_congr rfl fun _ _ => by ring, hlin]
    ring
  simp_rw [h12, h1]
  rw [show (∑ r₁, _) = ∑ r₁, (p_err ^ 2 * S.weight r₁ +
    (2 * p_err - 2 * p_err ^ 2) * (S.weight r₁ * ind r₁)) from
    Finset.sum_congr rfl fun _ _ => by ring, hlin]
  ring

/-- Iterated `t`-fold `simRand_maj3` amplification. -/
noncomputable def simRand_amp {k : Nat} {X : Fin k → Type}
    (S : SimRandNOFProtocol k X Bool) : Nat → SimRandNOFProtocol k X Bool
  | 0 => S
  | t + 1 => simRand_maj3 (simRand_amp S t)

/-- Cost of `simRand_amp S t` is `3 ^ t * S.cost`. -/
theorem simRand_amp_cost {k : Nat} {X : Fin k → Type} (S : SimRandNOFProtocol k X Bool) :
    ∀ t : Nat, (simRand_amp S t).cost = 3 ^ t * S.cost
  | 0 => by simp [simRand_amp]
  | t + 1 => by
      dsimp only [simRand_amp, simRand_maj3]
      rw [simRand_amp_cost S t, pow_succ']
      ring

/-- Error contraction for `simRand_amp`: starting from error `≤ 1 / 3`, `t` rounds of `maj3`
yield error at most `(7 / 9) ^ t * (1 / 3)`. -/
theorem simRand_amp_errProb_le {k : Nat} {X : Fin k → Type}
    (S : SimRandNOFProtocol k X Bool) (f : NOFDomain k X → Bool) (x : NOFDomain k X)
    (herr : S.toRandNOFProtocol.errProb f x ≤ 1 / 3) :
    ∀ t : Nat, (simRand_amp S t).toRandNOFProtocol.errProb f x ≤ (7 / 9 : ℝ) ^ t * (1 / 3)
  | 0 => by simpa [simRand_amp] using herr
  | t + 1 => by
      have ih := simRand_amp_errProb_le S f x herr t
      have h79 : (7 / 9 : ℝ) ^ t * (1 / 3) ≤ 1 / 3 :=
        mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      let p := (simRand_amp S t).toRandNOFProtocol.errProb f x
      have hp_nn : 0 ≤ p := Finset.sum_nonneg fun r _ => by
        split_ifs <;> [exact le_rfl; exact (simRand_amp S t).weight_nonneg r]
      have hp_le : p ≤ 1 / 3 := ih.trans h79
      have hstep : 3 * p ^ 2 - 2 * p ^ 3 ≤ (7 / 9 : ℝ) * p := by
        have hfac : (7 / 9 : ℝ) * p - (3 * p ^ 2 - 2 * p ^ 3) =
            p * (1 / 3 - p) * (7 / 3 - 2 * p) := by ring
        have h1 : 0 ≤ p * (1 / 3 - p) * (7 / 3 - 2 * p) :=
          mul_nonneg (mul_nonneg hp_nn (by linarith)) (by linarith)
        linarith
      calc (simRand_amp S (t + 1)).toRandNOFProtocol.errProb f x
          = 3 * p ^ 2 - 2 * p ^ 3 := simRand_maj3_errProb_eq (simRand_amp S t) f x
        _ ≤ (7 / 9 : ℝ) * p := hstep
        _ ≤ (7 / 9 : ℝ) * ((7 / 9 : ℝ) ^ t * (1 / 3)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (7 / 9 : ℝ) ^ (t + 1) * (1 / 3) := by rw [pow_succ']; ring

/-- Rows of length `k` with Hamming weight at least `k - ℓ` (at most `ℓ` false entries). -/
def upsilonRows (k l : Nat) : Finset (Fin k → Bool) :=
  Finset.univ.filter fun u : Fin k → Bool =>
    (Finset.univ.filter fun j : Fin k => u j = false).card ≤ l

/-- Exact cardinality `(upsilonRows k ℓ).card = binomLe k ℓ`. -/
theorem card_upsilonRows (k l : Nat) : (upsilonRows k l).card = binomLe k l := by
  let falseSet (u : Fin k → Bool) : Finset (Fin k) := Finset.univ.filter fun j => u j = false
  let e : (Fin k → Bool) ≃ Finset (Fin k) :=
    { toFun := falseSet
      invFun := fun A j => !decide (j ∈ A)
      left_inv := fun u => funext fun j => by cases hu : u j <;> simp [falseSet, hu]
      right_inv := fun A => by ext j; simp [falseSet] }
  have h1 : (upsilonRows k l).card =
      (Finset.univ.filter fun A : Finset (Fin k) => A.card ≤ l).card := by
    refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro A hA
      exact ⟨e.symm A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [e, falseSet] using (Finset.mem_filter.mp hA).2⟩, e.apply_symm_apply A⟩
  rw [h1]
  have hbi : (Finset.univ.filter fun A : Finset (Fin k) => A.card ≤ l) =
      (Finset.range (l + 1)).biUnion (fun i => Finset.powersetCard i Finset.univ) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨A.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨_, hi, h⟩ => h ▸ Nat.lt_succ_iff.mp hi⟩
  rw [hbi, Finset.card_biUnion fun a _ b _ hab => Finset.disjoint_left.mpr fun A ha hb =>
    hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)]
  dsimp only [binomLe]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Support matrices of `υ_{n,k,ℓ}`: every row belongs to `upsilonRows k ℓ`. -/
def upsilonSupp (n k l : Nat) : Finset (NOFDomain k (fun _ => Fin n → Bool)) :=
  Finset.univ.filter fun X => ∀ r : Fin n, (fun j => X j r) ∈ upsilonRows k l

/-- Exact cardinality `(upsilonSupp n k ℓ).card = (binomLe k ℓ) ^ n`. -/
theorem card_upsilonSupp (n k l : Nat) :
    (upsilonSupp n k l).card = (binomLe k l) ^ n := by
  let e : NOFDomain k (fun _ => Fin n → Bool) ≃ (Fin n → Fin k → Bool) :=
    { toFun := fun X r j => X j r
      invFun := fun Y j r => Y r j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : (upsilonSupp n k l).card =
      (Fintype.piFinset fun _ : Fin n => upsilonRows k l).card := by
    refine Finset.card_bij (fun X _ => e X) ?_ ?_ ?_
    · intro X hX
      exact Fintype.mem_piFinset.mpr fun r => (Finset.mem_filter.mp hX).2 r
    · intro _ _ _ _ h; exact e.injective h
    · intro Y hY
      exact ⟨e.symm Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r =>
        Fintype.mem_piFinset.mp hY r⟩, e.apply_symm_apply Y⟩
  rw [h1, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_upsilonRows]

/-- Podolskii–Sherstov distribution `υ_{n,k,ℓ}` (`Definition 3.1`): uniform over matrices whose
rows each have Hamming weight at least `k - ℓ`. -/
noncomputable def upsilonProb (n k l : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
  if X ∈ upsilonSupp n k l then ((upsilonSupp n k l).card : ℝ)⁻¹ else 0

/-- `upsilonProb n k ℓ` is a probability distribution on `NOFDomain k (fun _ => Fin n → Bool)`. -/
theorem isProbDist_upsilonProb (n k l : Nat) :
    IsProbDistOn (fun _ => True) (upsilonProb n k l) := by
  refine ⟨fun X => by dsimp only [upsilonProb]; split_ifs <;> positivity, ?_, fun X h => absurd trivial h⟩
  have hpos : ((upsilonSupp n k l).card : ℝ) ≠ 0 := by
    rw [card_upsilonSupp]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pow_pos (binomLe_pos k l) n))
  dsimp only [upsilonProb]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun X => X ∈ upsilonSupp n k l) = upsilonSupp n k l := by
    ext X; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]

private def upsilonPrefixRows {n k l : Nat} (_hlk : l ≤ k)
    (X : NOFDomain k (fun _ => Fin n → Bool)) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n => ∀ j : Fin k, l ≤ j.val → X j r = true

private def upsilonFiber (n k l : Nat) (hlk : l ≤ k) (R : Finset (Fin n)) :
    Finset (NOFDomain k (fun _ => Fin n → Bool)) :=
  (upsilonSupp n k l).filter fun X => upsilonPrefixRows hlk X = R

private def tailAllTrueRow (k l : Nat) : Finset (Fin k → Bool) :=
  (upsilonRows k l).filter fun u : Fin k → Bool => ∀ j : Fin k, l ≤ j.val → u j = true

private theorem card_tailAllTrueRow {k l : Nat} (hlk : l ≤ k) :
    (tailAllTrueRow k l).card = 2 ^ l := by
  let e : { u : Fin k → Bool // u ∈ tailAllTrueRow k l } ≃ (Fin l → Bool) :=
    { toFun := fun u i => u.1 ⟨i.val, lt_of_lt_of_le i.isLt hlk⟩
      invFun := fun v => ⟨fun j => if h : j.val < l then v ⟨j.val, h⟩ else true, by
        simp only [tailAllTrueRow, upsilonRows, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun j hj => by simp [Nat.not_lt.mpr hj]⟩
        have hsub : (Finset.univ.filter fun j : Fin k =>
            (if h : j.val < l then v ⟨j.val, h⟩ else true) = false) ⊆
            Finset.univ.filter fun j : Fin k => j.val < l := by
          intro j hj
          have hjb := (Finset.mem_filter.mp hj).2
          by_cases h : j.val < l
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          · simp [h] at hjb
        refine (Finset.card_le_card hsub).trans ?_
        let eLt : { j : Fin k // j.val < l } ≃ Fin l :=
          { toFun := fun j => ⟨j.1.val, j.2⟩
            invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hlk⟩, i.isLt⟩
            left_inv := fun j => Subtype.ext (Fin.ext rfl)
            right_inv := fun i => Fin.ext rfl }
        have hcard : (Finset.univ.filter fun j : Fin k => j.val < l).card = l := by
          rw [← Fintype.card_coe (Finset.univ.filter fun j : Fin k => j.val < l)]
          have hc : Fintype.card ↥(Finset.univ.filter fun j : Fin k => j.val < l) =
              Fintype.card { j : Fin k // j.val < l } :=
            Fintype.card_congr
              { toFun := fun j => ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
                invFun := fun j => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [hc, Fintype.card_congr eLt, Fintype.card_fin]
        exact hcard.le⟩
      left_inv := fun ⟨u, hu⟩ => Subtype.ext (funext fun j => by
        by_cases h : j.val < l
        · simp [h]
        · have hall := (Finset.mem_filter.mp hu).2 j (Nat.le_of_not_lt h)
          simp [h, hall])
      right_inv := fun v => funext fun i => by simp [i.isLt] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private theorem two_pow_le_binomLe {k l : Nat} (hlk : l ≤ k) : 2 ^ l ≤ binomLe k l := by
  rw [← card_tailAllTrueRow hlk, ← card_upsilonRows]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private theorem card_upsilonFiber {n k l : Nat} (hlk : l ≤ k) (R : Finset (Fin n)) :
    (upsilonFiber n k l hlk R).card =
      (2 ^ l) ^ R.card * (binomLe k l - 2 ^ l) ^ (n - R.card) := by
  let Good := tailAllTrueRow k l
  let Bad := (upsilonRows k l).filter fun u => ¬ ∀ j : Fin k, l ≤ j.val → u j = true
  have hGood : Good.card = 2 ^ l := card_tailAllTrueRow hlk
  have hBad : Bad.card = binomLe k l - 2 ^ l := by
    have hsum := Finset.card_filter_add_card_filter_not (s := upsilonRows k l)
      (p := fun u : Fin k → Bool => ∀ j : Fin k, l ≤ j.val → u j = true)
    change Good.card + Bad.card = (upsilonRows k l).card at hsum
    rw [hGood, card_upsilonRows] at hsum
    omega
  let e : NOFDomain k (fun _ => Fin n → Bool) ≃ (Fin n → Fin k → Bool) :=
    { toFun := fun X r j => X j r
      invFun := fun Y j r => Y r j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : (upsilonFiber n k l hlk R).card =
      (Fintype.piFinset fun r : Fin n => if r ∈ R then Good else Bad).card := by
    refine Finset.card_bij (fun X _ => e X) ?_ ?_ ?_
    · intro X hX
      obtain ⟨hXsupp, hXR⟩ := Finset.mem_filter.mp hX
      refine Fintype.mem_piFinset.mpr fun r => ?_
      have hrU : (fun j => X j r) ∈ upsilonRows k l := (Finset.mem_filter.mp hXsupp).2 r
      by_cases hr : r ∈ R
      · rw [ite_t hr]
        have hrP : r ∈ upsilonPrefixRows hlk X := hXR.symm ▸ hr
        exact Finset.mem_filter.mpr ⟨hrU, (Finset.mem_filter.mp hrP).2⟩
      · rw [ite_f hr]
        have hrP : r ∉ upsilonPrefixRows hlk X := hXR.symm ▸ hr
        exact Finset.mem_filter.mpr ⟨hrU, fun hall => hrP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro Y hY
      have hm := Fintype.mem_piFinset.mp hY
      refine ⟨e.symm Y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩, ?_⟩,
        e.apply_symm_apply Y⟩
      · have hy := hm r
        by_cases hr : r ∈ R
        · rw [ite_t hr] at hy; exact (Finset.mem_filter.mp hy).1
        · rw [ite_f hr] at hy; exact (Finset.mem_filter.mp hy).1
      · ext r
        simp only [upsilonPrefixRows, Finset.mem_filter, Finset.mem_univ, true_and]
        have hy := hm r
        by_cases hr : r ∈ R
        · rw [ite_t hr] at hy
          exact ⟨fun _ => hr, fun _ => (Finset.mem_filter.mp hy).2⟩
        · rw [ite_f hr] at hy
          simp only [hr, iff_false]
          exact (Finset.mem_filter.mp hy).2
  rw [h1, Fintype.card_piFinset]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
    (fun r => r ∈ R) (fun r => (if r ∈ R then Good else Bad).card)
  rw [← hsplit]
  have hL : (∏ r ∈ Finset.univ.filter (fun r => r ∈ R), (if r ∈ R then Good else Bad).card) =
      (2 ^ l) ^ R.card := by
    have hf : Finset.univ.filter (fun r : Fin n => r ∈ R) = R := by ext; simp
    rw [hf, Finset.prod_congr rfl fun r hr => by rw [ite_t hr, hGood], Finset.prod_const]
  have hR : (∏ r ∈ Finset.univ.filter (fun r => r ∉ R), (if r ∈ R then Good else Bad).card) =
      (binomLe k l - 2 ^ l) ^ (n - R.card) := by
    rw [Finset.prod_congr rfl fun r hr => by rw [ite_f (Finset.mem_filter.mp hr).2, hBad],
      Finset.prod_const]
    congr 1
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun r => r ∈ R)
    have hsub : Finset.univ.filter (fun r : Fin n => r ∈ R) = R := by ext; simp
    rw [hsub, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [hL, hR]

private theorem gip_prefix_bns_bound {m s : Nat}
    (C : CylPred (m + 1) (fun _ => Fin s → Bool)) :
    |(cylCorr (gip (m + 1) s) C : ℝ)| / ((2 ^ ((m + 1) * s) : Nat) : ℝ) ≤
      (1 - (1 : ℝ) / ((4 ^ m : Nat) : ℝ)) ^ s := by
  have hdisc := gip_bns_discrepancy_bound m s C
  have h2m_pos : (0 : ℝ) < ((2 ^ m : Nat) : ℝ) := by positivity
  have hpow_le : (|(cylCorr (gip (m + 1) s) C : ℝ)| / ((2 ^ ((m + 1) * s) : Nat) : ℝ)) ^ (2 ^ m) ≤
      (1 - (1 : ℝ) / ((2 ^ m : Nat) : ℝ)) ^ s := by
    have hnat : ((cylCorr (gip (m + 1) s) C).natAbs ^ (2 ^ m) : ℝ) * ((2 ^ m : Nat) : ℝ) ^ s ≤
        (((2 ^ ((m + 1) * s) : Nat) : ℝ) ^ (2 ^ m)) * ((2 ^ m - 1 : Nat) : ℝ) ^ s := by
      exact_mod_cast hdisc
    have hnatAbs : ((cylCorr (gip (m + 1) s) C).natAbs : ℝ) =
        |(cylCorr (gip (m + 1) s) C : ℝ)| := by
      rcases Int.le_total 0 (cylCorr (gip (m + 1) s) C) with h | h
      · rw [abs_of_nonneg (by exact_mod_cast h), ← Int.cast_natCast, Int.natAbs_of_nonneg h]
      · rw [abs_of_nonpos (by exact_mod_cast h), ← Int.cast_natCast, ← Int.cast_neg,
          Int.ofNat_natAbs_of_nonpos h]
    rw [hnatAbs] at hnat
    have hsub : ((2 ^ m - 1 : Nat) : ℝ) / ((2 ^ m : Nat) : ℝ) =
        1 - (1 : ℝ) / ((2 ^ m : Nat) : ℝ) := by
      have hcast : ((2 ^ m - 1 : Nat) : ℝ) = ((2 ^ m : Nat) : ℝ) - 1 := by zify [Nat.one_le_two_pow]
      rw [hcast]; field_simp [ne_of_gt h2m_pos]
    rw [div_pow, div_le_iff₀ (by positivity), ← hsub, div_pow, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos h2m_pos s)]
    exact hnat.trans_eq (by ring)
  have hbern : 1 - (1 : ℝ) / ((2 ^ m : Nat) : ℝ) ≤ (1 - (1 : ℝ) / ((4 ^ m : Nat) : ℝ)) ^ (2 ^ m) := by
    have h4le : (1 : ℝ) / ((4 ^ m : Nat) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.one_le_pow m 4 (by decide)
    have hneg : (1 : ℝ) + (-(1 : ℝ) / ((4 ^ m : Nat) : ℝ)) = 1 - (1 : ℝ) / ((4 ^ m : Nat) : ℝ) := by ring
    have h4eq : ((4 ^ m : Nat) : ℝ) = ((2 ^ m : Nat) : ℝ) * ((2 ^ m : Nat) : ℝ) := by
      push_cast [show 4 ^ m = 2 ^ m * 2 ^ m by rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_pow]]
      ring
    have hmul : ((2 ^ m : Nat) : ℝ) * (-(1 : ℝ) / ((4 ^ m : Nat) : ℝ)) =
        -((1 : ℝ) / ((2 ^ m : Nat) : ℝ)) := by
      rw [h4eq]; field_simp [ne_of_gt h2m_pos]
    have hb' := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 : ℝ) / ((4 ^ m : Nat) : ℝ)) (2 ^ m)
    rw [hneg, hmul] at hb'
    linarith
  have hpow_rhs : (1 - (1 : ℝ) / ((2 ^ m : Nat) : ℝ)) ^ s ≤
      ((1 - (1 : ℝ) / ((4 ^ m : Nat) : ℝ)) ^ s) ^ (2 ^ m) := by
    have hnn : 0 ≤ 1 - (1 : ℝ) / ((2 ^ m : Nat) : ℝ) := by
      rw [sub_nonneg, div_le_one h2m_pos]
      exact_mod_cast Nat.one_le_two_pow
    rw [← pow_mul, mul_comm s (2 ^ m), pow_mul]
    exact pow_le_pow_left₀ hnn hbern s
  have h4nn : 0 ≤ (1 - (1 : ℝ) / ((4 ^ m : Nat) : ℝ)) ^ s := by
    refine pow_nonneg ?_ s
    rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast Nat.one_le_pow m 4 (by decide)
  exact le_of_pow_le_pow_left₀ (by positivity) h4nn (hpow_le.trans hpow_rhs)

private theorem gip_prefix_cylCorr_bound {n k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k)
    (C : CylPred k (fun _ => Fin n → Bool))
    (hC : cylHasSupport C (Finset.univ.filter fun j : Fin k => j.val < l)) :
    |cylCorrReal (fun x => some (gip k n x)) (upsilonProb n k l) C| ≤
      (1 - (1 : ℝ) / ((2 ^ (l - 1) : Nat) * (binomLe k l : Nat) : ℝ)) ^ n := by
  let A : Nat := binomLe k l
  let B : Nat := 2 ^ l
  have hBA : B ≤ A := two_pow_le_binomLe hlk
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast binomLe_pos k l
  let p : ℝ := (B : ℝ) / (A : ℝ)
  have hp_nn : 0 ≤ p := by positivity
  have hp_le : p ≤ 1 := (div_le_one hA_pos).mpr (by exact_mod_cast hBA)
  let I : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun R => (upsilonFiber n k l hlk R).Nonempty
  let w (R : Finset (Fin n)) : ℝ := p ^ R.card * (1 - p) ^ (n - R.card)
  let cond (R : Finset (Fin n)) (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
    if X ∈ upsilonFiber n k l hlk R then ((upsilonFiber n k l hlk R).card : ℝ)⁻¹ else 0
  have hw_nn (R : Finset (Fin n)) (_ : R ∈ I) : 0 ≤ w R :=
    mul_nonneg (pow_nonneg hp_nn _) (pow_nonneg (by linarith) _)
  have hupsilon_mix : (upsilonProb n k l) = fun X => ∑ R ∈ I, w R * cond R X := by
    funext X
    by_cases hX : X ∈ upsilonSupp n k l
    · let R₀ := upsilonPrefixRows hlk X
      have hX_fib : X ∈ upsilonFiber n k l hlk R₀ := Finset.mem_filter.mpr ⟨hX, rfl⟩
      have hR₀_mem : R₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨X, hX_fib⟩⟩
      rw [Finset.sum_eq_single R₀
        (fun R _ hRR₀ => by
          have hnot : X ∉ upsilonFiber n k l hlk R := fun h => hRR₀ (Finset.mem_filter.mp h).2.symm
          simp [cond, hnot])
        (fun h => absurd hR₀_mem h)]
      dsimp only [upsilonProb, w, cond]
      rw [ite_t hX, ite_t hX_fib, card_upsilonSupp, card_upsilonFiber hlk]
      have hAB_pos : ((A - B : Nat) : ℝ) = (A : ℝ) - (B : ℝ) := by zify [hBA]
      have hc_ne : ((B ^ R₀.card * (A - B) ^ (n - R₀.card) : Nat) : ℝ) ≠ 0 := by
        have hpos : 0 < (upsilonFiber n k l hlk R₀).card := Finset.card_pos.mpr ⟨X, hX_fib⟩
        rw [card_upsilonFiber hlk] at hpos
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      have hsub : R₀.card ≤ n := (Finset.card_le_univ R₀).trans_eq (Fintype.card_fin n)
      have hpowA : (A : ℝ) ^ n = (A : ℝ) ^ R₀.card * (A : ℝ) ^ (n - R₀.card) := by
        rw [← pow_add, Nat.add_sub_of_le hsub]
      change ((A ^ n : Nat) : ℝ)⁻¹ = p ^ R₀.card * (1 - p) ^ (n - R₀.card) *
        ((B ^ R₀.card * (A - B) ^ (n - R₀.card) : Nat) : ℝ)⁻¹
      push_cast
      push_cast at hc_ne
      rw [hAB_pos] at hc_ne
      dsimp only [p]
      rw [show 1 - (B : ℝ) / (A : ℝ) = ((A : ℝ) - (B : ℝ)) / (A : ℝ) by
        field_simp [ne_of_gt hA_pos], div_pow, div_pow, hpowA, hAB_pos]
      field_simp [ne_of_gt hA_pos, hc_ne]
      exact (div_self hc_ne).symm
    · dsimp only [upsilonProb]
      rw [ite_f hX]
      symm
      refine Finset.sum_eq_zero fun R _ => ?_
      have hnot : X ∉ upsilonFiber n k l hlk R := fun h => hX (Finset.mem_filter.mp h).1
      simp [cond, hnot]
  have hcond_bd (R : Finset (Fin n)) (hR : R ∈ I) :
      |cylCorrReal (fun x => some (gip k n x)) (cond R) C| ≤
        (1 - (1 : ℝ) / ((4 ^ (l - 1) : Nat) : ℝ)) ^ R.card := by
    let l1 : Nat := l - 1
    have hl_eq : l = l1 + 1 := (Nat.sub_add_cancel hl).symm
    let eR : Fin R.card ≃ { r : Fin n // r ∈ R } :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let TailProj (X : NOFDomain k (fun _ => Fin n → Bool)) :=
      (fun j : { j : Fin k // l ≤ j.val } => X j.1,
       fun i : { r : Fin n // r ∉ R } => fun j : Fin l => X ⟨j.1, lt_of_lt_of_le j.2 hlk⟩ i.1)
    let Valid : Finset ((({ j : Fin k // l ≤ j.val } → Fin n → Bool) ×
        ({ r : Fin n // r ∉ R } → Fin l → Bool))) :=
      (upsilonFiber n k l hlk R).image TailProj
    let combine
        (Z : ({ j : Fin k // l ≤ j.val } → Fin n → Bool) ×
          ({ r : Fin n // r ∉ R } → Fin l → Bool))
        (Y : NOFDomain l (fun _ => Fin R.card → Bool)) :
        NOFDomain k (fun _ => Fin n → Bool) :=
      fun j r =>
        if hj : j.val < l then
          if hr : r ∈ R then Y ⟨j.val, hj⟩ (eR.symm ⟨r, hr⟩)
          else Z.2 ⟨r, hr⟩ ⟨j.val, hj⟩
        else Z.1 ⟨j, Nat.le_of_not_lt hj⟩ r
    have hcombine_mem (Z : _) (hZ : Z ∈ Valid)
        (Y : NOFDomain l (fun _ => Fin R.card → Bool)) :
        combine Z Y ∈ upsilonFiber n k l hlk R ∧ TailProj (combine Z Y) = Z := by
      rcases Finset.mem_image.mp hZ with ⟨X₀, hX₀, rfl⟩
      have hX₀_supp : X₀ ∈ upsilonSupp n k l := (Finset.mem_filter.mp hX₀).1
      have hX₀_pref : upsilonPrefixRows hlk X₀ = R := (Finset.mem_filter.mp hX₀).2
      have hproj : TailProj (combine (TailProj X₀) Y) = TailProj X₀ := by
        ext1
        · funext j r
          have hnot : ¬ j.1.val < l := Nat.not_lt.mpr j.2
          simp [combine, TailProj, hnot]
        · funext i j
          simp [combine, TailProj, j.isLt, i.2]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩, ?_⟩, hproj⟩
      · by_cases hr : r ∈ R
        · have hsub : (Finset.univ.filter fun j : Fin k => combine (TailProj X₀) Y j r = false) ⊆
              Finset.univ.filter fun j : Fin k => j.val < l := by
            intro j hj
            rw [Finset.mem_filter] at hj ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hnot
            have hrP : r ∈ upsilonPrefixRows hlk X₀ := hX₀_pref.symm ▸ hr
            have hall := (Finset.mem_filter.mp hrP).2 j (Nat.le_of_not_lt hnot)
            have hj2 := hj.2
            simp only [combine, TailProj, hnot, ↓reduceDIte, hall] at hj2
            exact Bool.noConfusion hj2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.card_le_card hsub).trans ?_⟩
          let eLt : { j : Fin k // j.val < l } ≃ Fin l :=
            { toFun := fun j => ⟨j.1.val, j.2⟩
              invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hlk⟩, i.isLt⟩
              left_inv := fun _ => Subtype.ext (Fin.ext rfl)
              right_inv := fun _ => Fin.ext rfl }
          have hc : (Finset.univ.filter fun j : Fin k => j.val < l).card = l := by
            rw [← Fintype.card_coe (Finset.univ.filter fun j : Fin k => j.val < l)]
            have h1 : Fintype.card ↥(Finset.univ.filter fun j : Fin k => j.val < l) =
                Fintype.card { j : Fin k // j.val < l } :=
              Fintype.card_congr
                { toFun := fun j => ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
                  invFun := fun j => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [h1, Fintype.card_congr eLt, Fintype.card_fin]
          exact hc.le
        · have heq : (fun j : Fin k => combine (TailProj X₀) Y j r) = (fun j : Fin k => X₀ j r) := by
            funext j
            by_cases hj : j.val < l
            · simp [combine, TailProj, hj, hr]
            · simp [combine, TailProj, hj]
          rw [heq]
          exact (Finset.mem_filter.mp hX₀_supp).2 r
      · ext r
        simp only [upsilonPrefixRows, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (∀ j : Fin k, l ≤ j.val → combine (TailProj X₀) Y j r = true) ↔
            (∀ j : Fin k, l ≤ j.val → X₀ j r = true) := by
          refine forall_congr' fun j => imp_congr_right fun hj => ?_
          have hnot : ¬ j.val < l := Nat.not_lt.mpr hj
          simp [combine, TailProj, hnot]
        rw [heq]
        have hr_iff : (∀ j : Fin k, l ≤ j.val → X₀ j r = true) ↔ r ∈ R := by
          rw [← hX₀_pref]
          simp [upsilonPrefixRows]
        exact hr_iff
    have hcombine_inj (Z : _) : Function.Injective (combine Z) := by
      intro Y₁ Y₂ heq
      funext i s
      have h := congrFun (congrFun heq ⟨i.val, lt_of_lt_of_le i.isLt hlk⟩) (eR s).1
      have hi : (⟨i.val, lt_of_lt_of_le i.isLt hlk⟩ : Fin k).val < l := i.isLt
      simp only [combine, hi, ↓reduceDIte, (eR s).2, Subtype.coe_eta, Equiv.symm_apply_apply] at h
      exact h
    have hsub_fib (Z : _) (hZ : Z ∈ Valid) :
        ((upsilonFiber n k l hlk R).filter fun X => TailProj X = Z).card =
          2 ^ (l * R.card) := by
      have hbij : ((upsilonFiber n k l hlk R).filter fun X => TailProj X = Z).card =
          Fintype.card (NOFDomain l (fun _ => Fin R.card → Bool)) := by
        symm
        refine Finset.card_bij (fun Y _ => combine Z Y) ?_ (fun _ _ _ _ h => hcombine_inj Z h) ?_
        · intro Y _
          exact Finset.mem_filter.mpr (hcombine_mem Z hZ Y)
        · intro X hX
          obtain ⟨_, hXZ⟩ := Finset.mem_filter.mp hX
          refine ⟨fun i s => X ⟨i.val, lt_of_lt_of_le i.isLt hlk⟩ (eR s).1, Finset.mem_univ _, ?_⟩
          funext j r
          by_cases hj : j.val < l
          · by_cases hr : r ∈ R
            · simp only [combine, hj, ↓reduceDIte, hr]
              congr 2; exact congrArg Subtype.val (eR.apply_symm_apply ⟨r, hr⟩)
            · simp only [combine, hj, ↓reduceDIte, hr]
              have := congrFun (congrFun (congrArg Prod.snd hXZ) ⟨r, hr⟩) ⟨j.val, hj⟩
              simpa [TailProj] using this.symm
          · simp only [combine, hj, ↓reduceDIte]
            have := congrFun (congrFun (congrArg Prod.fst hXZ) ⟨j, Nat.le_of_not_lt hj⟩) r
            simpa [TailProj] using this.symm
      rw [hbij]
      simp [NOFDomain, ← Nat.pow_mul, Nat.mul_comm]
    have hfib_card : (upsilonFiber n k l hlk R).card = Valid.card * 2 ^ (l * R.card) := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := TailProj)
        (s := upsilonFiber n k l hlk R) (t := Valid) fun X hX => Finset.mem_image_of_mem _ hX
      rw [hpart]
      rw [Finset.sum_congr rfl fun Z hZ => hsub_fib Z hZ, Finset.sum_const, smul_eq_mul]
    have hValid_ne : (Valid.card : ℝ) ≠ 0 := by
      have hpos : (Valid.filter fun _ => True).Nonempty := by
        rcases (Finset.mem_filter.mp hR).2 with ⟨X₀, hX₀⟩
        exact ⟨TailProj X₀, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hX₀, trivial⟩⟩
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.Nonempty.card_pos
        ⟨hpos.choose, (Finset.mem_filter.mp hpos.choose_spec).1⟩))
    have hZ_bd (Z : _) (hZ : Z ∈ Valid) :
        |∑ Y : NOFDomain l (fun _ => Fin R.card → Bool),
            if cylInterEval C (combine Z Y) = true
            then ps17Sgn (gip k n (combine Z Y)) else 0| /
          ((2 ^ (l * R.card) : Nat) : ℝ) ≤
        (1 - (1 : ℝ) / ((4 ^ l1 : Nat) : ℝ)) ^ R.card := by
      let CZ : CylPred l (fun _ => Fin R.card → Bool) := fun i w =>
        C ⟨i.val, lt_of_lt_of_le i.isLt hlk⟩ (fun j hj =>
          if hj' : j.val < l then
            fun r =>
              if hr : r ∈ R then w ⟨j.val, hj'⟩ (fun heq => hj (Fin.ext (by
                have := congrArg Fin.val heq; simpa using this))) (eR.symm ⟨r, hr⟩)
              else Z.2 ⟨r, hr⟩ ⟨j.val, hj'⟩
          else Z.1 ⟨j, Nat.le_of_not_lt hj'⟩)
      have hcyl_eq (Y : NOFDomain l (fun _ => Fin R.card → Bool)) :
          cylInterEval C (combine Z Y) = cylInterEval CZ Y := by
        apply Bool.eq_iff_iff.mpr
        rw [cylInterEval_eq_true_iff_of_hasSupport hC, cylInterEval_eq_true_iff]
        refine ⟨fun h i => ?_, fun h j hj => ?_⟩
        · have hi := h ⟨i.val, lt_of_lt_of_le i.isLt hlk⟩ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, i.isLt⟩)
          convert hi using 2
          funext j hj r
          dsimp only [nofViewOf, combine]
          by_cases hjl : j.val < l
          · simp only [hjl, ↓reduceDIte]
          · simp [hjl]
        · have hjl : j.val < l := (Finset.mem_filter.mp hj).2
          have hi := h ⟨j.val, hjl⟩
          convert hi using 2
          funext j' hj' r
          dsimp only [nofViewOf, combine]
          by_cases hjl' : j'.val < l
          · simp only [hjl', ↓reduceDIte]
          · simp [hjl']
      have hgip_eq (Y : NOFDomain l (fun _ => Fin R.card → Bool)) :
          gip k n (combine Z Y) = gip l R.card Y := by
        have hmem := (hcombine_mem Z hZ Y).1
        have hpref : upsilonPrefixRows hlk (combine Z Y) = R := (Finset.mem_filter.mp hmem).2
        dsimp only [gip, xorFinset]
        congr 2
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin n => r ∈ R)]
        have hnotR : (∏ r ∈ Finset.univ.filter (fun r : Fin n => r ∉ R),
            BPSNOFDiscrepancyAndGIPBounds.sgn
              ((List.finRange k).all fun j => combine Z Y j r)) = 1 := by
          refine Finset.prod_eq_one fun r hr => ?_
          have hrR : r ∉ R := (Finset.mem_filter.mp hr).2
          have hnot_all : ¬ ∀ j : Fin k, l ≤ j.val → combine Z Y j r = true := by
            intro hall
            apply hrR
            rw [← hpref]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩
          rw [Classical.not_forall] at hnot_all
          rcases hnot_all with ⟨j, hjt⟩
          rw [not_imp] at hjt
          have hfalse : ((List.finRange k).all fun j => combine Z Y j r) = false := by
            by_contra ht
            have ht' : ((List.finRange k).all fun j => combine Z Y j r) = true :=
              Bool.eq_true_of_not_eq_false ht
            rw [List.all_eq_true] at ht'
            exact hjt.2 (ht' j (List.mem_finRange j))
          rw [hfalse]; rfl
        rw [hnotR, mul_one]
        have hR_eq : Finset.univ.filter (fun r : Fin n => r ∈ R) = R := by ext; simp
        rw [hR_eq]
        symm
        refine Finset.prod_bij (fun s _ => (eR s).1) (fun s _ => (eR s).2)
          (fun _ _ _ _ h => eR.injective (Subtype.ext h))
          (fun r hr => ⟨eR.symm ⟨r, hr⟩, Finset.mem_univ _,
            congrArg Subtype.val (eR.apply_symm_apply ⟨r, hr⟩)⟩)
          fun s _ => ?_
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_finRange, forall_const]
        constructor
        · intro h j
          by_cases hj : j.val < l
          · have hj' := h ⟨j.val, hj⟩
            simp only [combine, hj, ↓reduceDIte, (eR s).2, Subtype.coe_eta, Equiv.symm_apply_apply]
            exact hj'
          · have hrP : (eR s).1 ∈ upsilonPrefixRows hlk (combine Z Y) := hpref.symm ▸ (eR s).2
            exact (Finset.mem_filter.mp hrP).2 j (Nat.le_of_not_lt hj)
        · intro h i
          have hi := h ⟨i.val, lt_of_lt_of_le i.isLt hlk⟩
          simp only [combine, i.isLt, ↓reduceDIte, (eR s).2, Subtype.coe_eta,
            Equiv.symm_apply_apply] at hi
          exact hi
      let CZm : CylPred (l1 + 1) (fun _ => Fin R.card → Bool) :=
        fun i w => CZ ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hl_eq.symm⟩
          (fun j hj => w ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hl_eq⟩ (fun heq =>
            hj (Fin.ext (by have := congrArg Fin.val heq; simpa using this))))
      have hbns := gip_prefix_bns_bound (m := l1) (s := R.card) CZm
      let eY : NOFDomain (l1 + 1) (fun _ => Fin R.card → Bool) ≃
          NOFDomain l (fun _ => Fin R.card → Bool) :=
        { toFun := fun y i => y ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hl_eq⟩
          invFun := fun y i => y ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hl_eq.symm⟩
          left_inv := fun _ => funext fun _ => rfl
          right_inv := fun _ => funext fun _ => rfl }
      have hsum_cast : (∑ Y : NOFDomain l (fun _ => Fin R.card → Bool),
            if cylInterEval C (combine Z Y) = true
            then ps17Sgn (gip k n (combine Z Y)) else 0) =
          ((cylCorr (gip (l1 + 1) R.card) CZm : Int) : ℝ) := by
        rw [cylCorr, Int.cast_sum]
        symm
        refine Fintype.sum_equiv eY _ _ fun Y => ?_
        have hcylm : cylInterEval CZm Y = cylInterEval CZ (eY Y) := by
          apply Bool.eq_iff_iff.mpr
          simp only [cylInterEval_eq_true_iff]
          constructor
          · intro h i
            have hi := h ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hl_eq⟩
            dsimp only [CZm, nofViewOf, eY] at hi ⊢
            exact hi
          · intro h i
            have hi := h ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hl_eq.symm⟩
            dsimp only [CZm, nofViewOf, eY] at hi ⊢
            exact hi
        have hgipm : gip (l1 + 1) R.card Y = gip l R.card (eY Y) := by
          dsimp only [gip, xorFinset]
          congr 2
          refine Finset.prod_congr rfl fun r _ => ?_
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_finRange, forall_const]
          exact ⟨fun h i => h ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hl_eq⟩,
            fun h i => h ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hl_eq.symm⟩⟩
        rw [hcyl_eq (eY Y), hgip_eq (eY Y), hcylm, hgipm]
        by_cases hc : cylInterEval CZ (eY Y) = true
        · simp [hc, int_sgn_cast_eq_ps17Sgn]
        · simp [hc]
      rw [hsum_cast]
      have hcard_cast : ((2 ^ ((l1 + 1) * R.card) : Nat) : ℝ) = ((2 ^ (l * R.card) : Nat) : ℝ) := by
        rw [hl_eq]
      rw [← hcard_cast]
      exact hbns
    have hcond_sum : cylCorrReal (fun x => some (gip k n x)) (cond R) C =
        (Valid.card : ℝ)⁻¹ * ∑ Z ∈ Valid,
          ((∑ Y : NOFDomain l (fun _ => Fin R.card → Bool),
              if cylInterEval C (combine Z Y) = true
              then ps17Sgn (gip k n (combine Z Y)) else 0) /
            ((2 ^ (l * R.card) : Nat) : ℝ)) := by
      rw [cylCorrReal]
      have hrew : (∑ X : NOFDomain k (fun _ => Fin n → Bool),
            if cylInterEval C X = true then cond R X * ps17SgnOpt (some (gip k n X)) else 0) =
          ((upsilonFiber n k l hlk R).card : ℝ)⁻¹ * ∑ X ∈ upsilonFiber n k l hlk R,
            if cylInterEval C X = true then ps17Sgn (gip k n X) else 0 := by
        rw [Finset.mul_sum]
        have hsub : (∑ X : NOFDomain k (fun _ => Fin n → Bool),
              if cylInterEval C X = true then cond R X * ps17SgnOpt (some (gip k n X)) else 0) =
            ∑ X ∈ upsilonFiber n k l hlk R,
              if cylInterEval C X = true then cond R X * ps17SgnOpt (some (gip k n X)) else 0 := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) fun X _ hX => by simp [cond, hX]
        rw [hsub]
        refine Finset.sum_congr rfl fun X hX => ?_
        by_cases hc : cylInterEval C X = true <;> simp [cond, hX, hc, ps17SgnOpt, mul_comm]
      rw [hrew]
      have hpart := Finset.sum_fiberwise_of_maps_to (s := upsilonFiber n k l hlk R) (t := Valid)
        (g := TailProj) (fun X hX => Finset.mem_image_of_mem _ hX)
        (f := fun X => if cylInterEval C X = true then ps17Sgn (gip k n X) else 0)
      rw [← hpart, hfib_card]
      have hfib_sum (Z : _) (hZ : Z ∈ Valid) :
          (∑ X ∈ (upsilonFiber n k l hlk R).filter (fun X => TailProj X = Z),
            if cylInterEval C X = true then ps17Sgn (gip k n X) else 0) =
          ∑ Y : NOFDomain l (fun _ => Fin R.card → Bool),
            if cylInterEval C (combine Z Y) = true then ps17Sgn (gip k n (combine Z Y)) else 0 := by
        symm
        refine Finset.sum_bij (fun Y _ => combine Z Y)
          (fun Y _ => Finset.mem_filter.mpr (hcombine_mem Z hZ Y))
          (fun _ _ _ _ h => hcombine_inj Z h)
          (fun X hX => by
            obtain ⟨_, hXZ⟩ := Finset.mem_filter.mp hX
            refine ⟨fun i s => X ⟨i.val, lt_of_lt_of_le i.isLt hlk⟩ (eR s).1, Finset.mem_univ _, ?_⟩
            funext j r
            by_cases hj : j.val < l
            · by_cases hr : r ∈ R
              · simp only [combine, hj, ↓reduceDIte, hr]
                congr 2; exact congrArg Subtype.val (eR.apply_symm_apply ⟨r, hr⟩)
              · simp only [combine, hj, ↓reduceDIte, hr]
                have := congrFun (congrFun (congrArg Prod.snd hXZ) ⟨r, hr⟩) ⟨j.val, hj⟩
                simpa [TailProj] using this.symm
            · simp only [combine, hj, ↓reduceDIte]
              have := congrFun (congrFun (congrArg Prod.fst hXZ) ⟨j, Nat.le_of_not_lt hj⟩) r
              simpa [TailProj] using this.symm)
          fun _ _ => rfl
      rw [Finset.sum_congr rfl hfib_sum]
      push_cast
      rw [mul_inv, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [div_eq_mul_inv]
      ring
    rw [hcond_sum, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hZ_bd' (Z : _) (hZ : Z ∈ Valid) :
        |(∑ Y : NOFDomain l (fun _ => Fin R.card → Bool),
            if cylInterEval C (combine Z Y) = true
            then ps17Sgn (gip k n (combine Z Y)) else 0) /
          ((2 ^ (l * R.card) : Nat) : ℝ)| ≤ (1 - (1 : ℝ) / ((4 ^ l1 : Nat) : ℝ)) ^ R.card := by
      have hden_pos : (0 : ℝ) < ((2 ^ (l * R.card) : Nat) : ℝ) :=
        Nat.cast_pos.mpr (pow_pos (by decide) _)
      rw [abs_div, abs_of_pos hden_pos]
      exact hZ_bd Z hZ
    refine (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Z hZ => hZ_bd' Z hZ))
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hValid_ne, one_mul]
  let q : ℝ := 1 - (1 : ℝ) / ((4 ^ (l - 1) : Nat) : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast Nat.one_le_pow (l - 1) 4 (by decide)
  have hmix : cylCorrReal (fun x => some (gip k n x)) (upsilonProb n k l) C =
      ∑ R ∈ I, w R * cylCorrReal (fun x => some (gip k n x)) (cond R) C := by
    dsimp only [cylCorrReal]
    have hpt (X : NOFDomain k (fun _ => Fin n → Bool)) :
        (if cylInterEval C X = true then upsilonProb n k l X * ps17SgnOpt (some (gip k n X)) else 0) =
          ∑ R ∈ I, w R *
            (if cylInterEval C X = true then cond R X * ps17SgnOpt (some (gip k n X)) else 0) := by
      rw [hupsilon_mix]
      by_cases h : cylInterEval C X = true
      · simp only [h, ↓reduceIte, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp [h]
    simp_rw [hpt, Finset.sum_comm (s := (Finset.univ : Finset (NOFDomain k (fun _ => Fin n → Bool))))
      (t := I)]
    exact Finset.sum_congr rfl fun R _ => (Finset.mul_sum _ _ _).symm
  rw [hmix]
  have h1 : |∑ R ∈ I, w R * cylCorrReal (fun x => some (gip k n x)) (cond R) C| ≤
      ∑ R ∈ I, w R * q ^ R.card := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun R hR => by
    rw [abs_mul, abs_of_nonneg (hw_nn R hR)]
    exact mul_le_mul_of_nonneg_left (hcond_bd R hR) (hw_nn R hR))
  have h2 : ∑ R ∈ I, w R * q ^ R.card ≤ ∑ R : Finset (Fin n), w R * q ^ R.card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun R _ _ =>
      mul_nonneg (mul_nonneg (pow_nonneg hp_nn _) (pow_nonneg (by linarith) _)) (pow_nonneg hq_nn _)
  have hbin : ∑ R : Finset (Fin n), w R * q ^ R.card = (1 - p * (1 - q)) ^ n := by
    have hprod := Finset.prod_add (fun _ : Fin n => p * q) (fun _ : Fin n => 1 - p) Finset.univ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show (Finset.univ : Finset (Fin n)).powerset = Finset.univ by ext; simp] at hprod
    have hterm (R : Finset (Fin n)) :
        (∏ _r ∈ R, (p * q)) * (∏ _r ∈ Finset.univ \ R, (1 - p)) = w R * q ^ R.card := by
      rw [Finset.prod_const, Finset.prod_const, show Finset.univ \ R = Rᶜ from rfl,
        Finset.card_compl, Fintype.card_fin]; dsimp only [w]; rw [mul_pow]; ring
    rw [Finset.sum_congr rfl fun R _ => hterm R] at hprod
    rw [← hprod]; congr 1; ring
  have hbase_nn : 0 ≤ 1 - p * (1 - q) := by
    have : 1 - q ≤ 1 := by
      dsimp only [q]; rw [sub_sub_cancel, div_le_one (by positivity)]
      exact_mod_cast Nat.one_le_pow (l - 1) 4 (by decide)
    nlinarith [pow_nonneg hq_nn 1]
  have hbase_le : 1 - p * (1 - q) ≤ 1 - (1 : ℝ) / ((2 ^ (l - 1) : Nat) * (binomLe k l : Nat) : ℝ) := by
    have h4eq : ((4 ^ (l - 1) : Nat) : ℝ) = ((2 ^ (l - 1) : Nat) : ℝ) * ((2 ^ (l - 1) : Nat) : ℝ) := by
      exact_mod_cast show 4 ^ (l - 1) = 2 ^ (l - 1) * 2 ^ (l - 1) by
        rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_pow]
    have hB_eq : (B : ℝ) = 2 * ((2 ^ (l - 1) : Nat) : ℝ) := by
      exact_mod_cast show 2 ^ l = 2 * 2 ^ (l - 1) by
        conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.pow_succ']
    have hpq : p * (1 - q) = 2 / (((2 ^ (l - 1) : Nat) : ℝ) * (A : ℝ)) := by
      dsimp only [p, q]; rw [sub_sub_cancel, h4eq, hB_eq]
      field_simp [ne_of_gt hA_pos, show ((2 ^ (l - 1) : Nat) : ℝ) ≠ 0 by positivity]
    have h12 : (1 : ℝ) / ((2 ^ (l - 1) : Nat) * (A : Nat) : ℝ) ≤
        2 / (((2 ^ (l - 1) : Nat) : ℝ) * (A : ℝ)) := by
      push_cast; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  exact h1.trans (h2.trans (hbin ▸ pow_le_pow_left₀ hbase_nn hbase_le n))

/-- **Theorem 3.3 (`ps17_gip_l_discrepancy_ub`):**
For any positive integers `n, k, ℓ` with `ℓ ≤ k`:
`disc_ℓ(GIP_{n,k}, υ_{n,k,ℓ}) ≤ (1 - 1 / (2^{ℓ - 1} * C(k, ≤ ℓ)))^n`. -/
theorem ps17_gip_l_discrepancy_ub {n k l : Nat} (_hn : 1 ≤ n) (hl : 1 ≤ l) (hlk : l ≤ k) :
    HasLDiscrepancyBound (fun x => some (gip k n x)) (upsilonProb n k l) l
      ((1 - (1 : ℝ) / ((2 ^ (l - 1) : Nat) * (binomLe k l : Nat) : ℝ)) ^ n) := by
  intro C ⟨S, hSc, hS⟩
  have hScompl : (Sᶜ : Finset (Fin k)).card = k - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  obtain ⟨U, hUsub, hUcard⟩ :=
    Finset.exists_subset_card_eq (by omega : l - S.card ≤ (Sᶜ : Finset (Fin k)).card)
  let T : Finset (Fin k) := S ∪ U
  have hST : S ⊆ T := Finset.subset_union_left
  have hdisj : Disjoint S U :=
    Finset.disjoint_left.mpr fun j hjS hjU => (Finset.mem_compl.mp (hUsub hjU)) hjS
  have hTc : T.card = l := by rw [Finset.card_union_of_disjoint hdisj, hUcard]; omega
  have hCT : cylHasSupport C T := cylHasSupport_mono hST hS
  let eT : Fin l ≃ { j : Fin k // j ∈ T } :=
    (Fintype.equivFinOfCardEq (by simp [hTc])).symm
  let eGe : { j : Fin k // l ≤ j.val } ≃ Fin (k - l) :=
    { toFun := fun j => ⟨j.1.val - l, by have := j.2; have := j.1.isLt; omega⟩
      invFun := fun i => ⟨⟨l + i.val, by omega⟩, by simp⟩
      left_inv := fun j => Subtype.ext (Fin.ext (Nat.add_sub_cancel' j.2))
      right_inv := fun i => Fin.ext (by simp) }
  let eTc : { j : Fin k // l ≤ j.val } ≃ { j : Fin k // j ∉ T } :=
    eGe.trans (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hTc, Fintype.card_fin])).symm
  let σ : Fin k ≃ Fin k :=
    { toFun := fun j =>
        if h : j.val < l then (eT ⟨j.val, h⟩).1 else (eTc ⟨j, Nat.le_of_not_lt h⟩).1
      invFun := fun i =>
        if hi : i ∈ T then ⟨(eT.symm ⟨i, hi⟩).val, lt_of_lt_of_le (eT.symm ⟨i, hi⟩).isLt hlk⟩
        else (eTc.symm ⟨i, hi⟩).1
      left_inv := fun j => by
        by_cases h : j.val < l
        · simp only [h, ↓reduceDIte, (eT ⟨j.val, h⟩).2]
          exact Fin.ext (congrArg (fun p : Fin l => p.val) (eT.symm_apply_apply ⟨j.val, h⟩))
        · simp only [h, ↓reduceDIte, (eTc ⟨j, Nat.le_of_not_lt h⟩).2]
          exact congrArg Subtype.val (eTc.symm_apply_apply ⟨j, Nat.le_of_not_lt h⟩)
      right_inv := fun i => by
        by_cases hi : i ∈ T
        · simp only [hi, ↓reduceDIte, (eT.symm ⟨i, hi⟩).isLt]
          exact congrArg Subtype.val (eT.apply_symm_apply ⟨i, hi⟩)
        · have hnot : ¬ (eTc.symm ⟨i, hi⟩).1.val < l := Nat.not_lt.mpr (eTc.symm ⟨i, hi⟩).2
          simp only [hi, ↓reduceDIte, hnot]
          exact congrArg Subtype.val (eTc.apply_symm_apply ⟨i, hi⟩) }
  obtain ⟨C', hC'_corr, hC'_supp⟩ :=
    cylCorrReal_reindex σ (fun x => some (gip k n x)) (upsilonProb n k l) C
  have hC'_lt : cylHasSupport C' (Finset.univ.filter fun j : Fin k => j.val < l) := by
    refine cylHasSupport_mono (fun j hj => ?_) (hC'_supp T hCT)
    have hjT : σ j ∈ T := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have hmem : (eTc ⟨j, Nat.le_of_not_lt hge⟩).1 ∉ T := (eTc ⟨j, Nat.le_of_not_lt hge⟩).2
    dsimp only [σ, Equiv.coe_fn_mk] at hjT
    simp only [hge, ↓reduceDIte] at hjT
    exact hmem hjT
  have hperm_eq (y : NOFDomain k (fun _ => Fin n → Bool)) :
      (fun j => σ.apply_symm_apply j ▸ y (σ.symm j)) = (fun j => y (σ.symm j)) :=
    funext fun j => eq_of_heq (eqRec_heq' (P := fun _ : Fin k => Fin n → Bool)
      (σ.apply_symm_apply j) (y (σ.symm j)))
  have hgip_re : ∀ y : NOFDomain k (fun _ => Fin n → Bool),
      gip k n (fun j => σ.apply_symm_apply j ▸ y (σ.symm j)) = gip k n y := fun y => by
    rw [hperm_eq y]
    dsimp only [gip, xorFinset]
    congr 2
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_finRange, forall_const]
    exact ⟨fun h i => by simpa using h (σ i), fun h j => h (σ.symm j)⟩
  have hup_re : ∀ y : NOFDomain k (fun _ => Fin n → Bool),
      upsilonProb n k l (fun j => σ.apply_symm_apply j ▸ y (σ.symm j)) = upsilonProb n k l y := fun y => by
    rw [hperm_eq y]
    dsimp only [upsilonProb]
    have hy_iff : (fun j => y (σ.symm j)) ∈ upsilonSupp n k l ↔ y ∈ upsilonSupp n k l := by
      dsimp only [upsilonSupp]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine forall_congr' fun r => ?_
      simp only [upsilonRows, Finset.mem_filter, Finset.mem_univ, true_and]
      have hc : (Finset.univ.filter fun j : Fin k => y (σ.symm j) r = false).card =
          (Finset.univ.filter fun j : Fin k => y j r = false).card :=
        Finset.card_bij (fun j _ => σ.symm j)
          (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => σ.symm.injective h)
          (fun i hi => ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hi).2⟩, by simp⟩)
      exact iff_of_eq (congrArg (· ≤ l) hc)
    simp_rw [hy_iff]
  have hcorr_eq : cylCorrReal (fun x => some (gip k n x)) (upsilonProb n k l) C =
      cylCorrReal (fun x => some (gip k n x)) (upsilonProb n k l) C' := by
    rw [hC'_corr]
    dsimp only [cylCorrReal]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [hgip_re, hup_re]
  rw [hcorr_eq]
  exact gip_prefix_cylCorr_bound hl hlk C' hC'_lt

/-- **Theorem 3.4 (Exponential Lower Bound Form, Eq. (3.5)):**
Every randomized NOF protocol computing `GIP_{n,k}` with error `ε < 1 / 2` satisfies
`n ≤ 2 ^ (min R.cost k - 1) * C(k, ≤ min R.cost k) * (R.cost * log 2 + log (1 / (1 - 2 * ε)))`. -/
theorem ps17_gip_rand_nof_exp_lb {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) {ε : ℝ} (hε : 2 * ε < 1)
    (R : RandNOFProtocol k (fun _ => Fin n → Bool) Bool)
    (herr : ∀ x : NOFDomain k (fun _ => Fin n → Bool), R.errProb (gip k n) x ≤ ε) :
    1 ≤ R.cost ∧
      (n : ℝ) ≤ (2 : ℝ) ^ (min R.cost k - 1) * (binomLe k (min R.cost k) : ℝ) *
        ((R.cost : ℝ) * Real.log 2 + Real.log (1 / (1 - 2 * ε))) := by
  let x₀ : NOFDomain k (fun _ => Fin n → Bool) := fun _ _ => false
  let x₁ : NOFDomain k (fun _ => Fin n → Bool) := fun _ r => if r.val = 0 then true else false
  have hx₀ : gip k n x₀ = false := by
    dsimp only [gip, xorFinset]
    have hprod : (∏ r : Fin n,
        BPSNOFDiscrepancyAndGIPBounds.sgn ((List.finRange k).all fun j => x₀ j r)) = 1 :=
      Finset.prod_eq_one fun r _ => by
        have hr : (List.finRange k).all (fun j => x₀ j r) = false := by
          by_contra h
          have ht := Bool.eq_true_of_not_eq_false h
          rw [List.all_eq_true] at ht
          exact Bool.false_ne_true (ht ⟨0, hk⟩ (List.mem_finRange _))
        rw [hr]; rfl
    rw [hprod]; decide
  have hx₁ : gip k n x₁ = true := by
    dsimp only [gip, xorFinset]
    let r₀ : Fin n := ⟨0, hn⟩
    have hr₀ : (List.finRange k).all (fun j => x₁ j r₀) = true := by
      rw [List.all_eq_true]; intro j _; simp [x₁, r₀]
    have hprod : (∏ r : Fin n,
        BPSNOFDiscrepancyAndGIPBounds.sgn ((List.finRange k).all fun j => x₁ j r)) = -1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hrest : (∏ r ∈ Finset.univ.erase r₀,
          BPSNOFDiscrepancyAndGIPBounds.sgn ((List.finRange k).all fun j => x₁ j r)) = 1 :=
        Finset.prod_eq_one fun r hr => by
          have hne : r.val ≠ 0 := fun hv => (Finset.mem_erase.mp hr).1 (Fin.ext hv)
          have hrf : (List.finRange k).all (fun j => x₁ j r) = false := by
            by_contra h
            have ht := Bool.eq_true_of_not_eq_false h
            rw [List.all_eq_true] at ht
            have := ht ⟨0, hk⟩ (List.mem_finRange _); simp [x₁, hne] at this
          rw [hrf]; rfl
      rw [hr₀, hrest]; decide
    rw [hprod]; decide
  have hR_pos : 1 ≤ R.cost := randNOF_pos_cost_of_two_values (fun x => some (gip k n x))
    (x₀ := x₀) (x₁ := x₁) (by rw [hx₀]) (by rw [hx₁]) hε R fun x b hx => by
      have heq : b = gip k n x := by simp only [Option.some.injEq] at hx; exact hx.symm
      subst heq; exact herr x
  let l : Nat := min R.cost k
  have hl_pos : 1 ≤ l := le_min hR_pos hk
  have hl_k : l ≤ k := Nat.min_le_right _ _
  have hD_nn : 0 ≤ (1 - (1 : ℝ) / ((2 ^ (l - 1) : Nat) * (binomLe k l : Nat) : ℝ)) ^ n := by
    refine pow_nonneg ?_ n
    have hpos : 0 < (2 ^ (l - 1) : Nat) * (binomLe k l : Nat) :=
      Nat.mul_pos Nat.one_le_two_pow (binomLe_pos k l)
    rw [sub_nonneg, div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hpos
  have hdisc := ps17_gip_l_discrepancy_ub hn hl_pos hl_k
  have hlb := nof_rand_l_discrepancy_lb (fun x => some (gip k n x)) (upsilonProb n k l)
    ⟨(isProbDist_upsilonProb n k l).1, (isProbDist_upsilonProb n k l).2.1,
      fun x h => absurd (by simp : (some (gip k n x)).isSome = true) h⟩
    R hD_nn hdisc fun x b hx => by
      have heq : b = gip k n x := by simp only [Option.some.injEq] at hx; exact hx.symm
      subst heq; exact herr x
  let denom : ℝ := ((2 ^ (l - 1) : Nat) : ℝ) * (binomLe k l : ℝ)
  have hdenom_pos : 0 < denom := mul_pos (by exact_mod_cast Nat.one_le_two_pow)
    (by exact_mod_cast binomLe_pos k l)
  have hexp_term : (1 - (1 : ℝ) / ((2 ^ (l - 1) : Nat) * (binomLe k l : Nat) : ℝ)) ^ n ≤
      Real.exp (-(n : ℝ) / denom) := by
    have h1x : 1 - (1 : ℝ) / denom ≤ Real.exp (-(1 / denom)) := by
      linarith [Real.add_one_le_exp (-(1 / denom))]
    have hnn : 0 ≤ 1 - (1 : ℝ) / denom := by
      rw [sub_nonneg, div_le_one hdenom_pos]
      dsimp only [denom]; exact_mod_cast Nat.mul_pos Nat.one_le_two_pow (binomLe_pos k l)
    have hpow := pow_le_pow_left₀ hnn h1x n
    rw [← Real.exp_nat_mul] at hpow
    have hcast : ((2 ^ (l - 1) : Nat) * (binomLe k l : Nat) : ℝ) = denom := rfl
    rw [hcast]
    refine hpow.trans_eq ?_; congr 1; ring
  have h12_pos : 0 < 1 - 2 * ε := by linarith
  have hcomb : Real.exp ((n : ℝ) / denom) ≤ (2 : ℝ) ^ R.cost * (1 / (1 - 2 * ε)) := by
    have hlb' : 1 - 2 * ε ≤ (2 : ℝ) ^ R.cost * Real.exp (-(n : ℝ) / denom) :=
      hlb.trans (mul_le_mul_of_nonneg_left hexp_term (by positivity))
    have hexp_pos : 0 < Real.exp ((n : ℝ) / denom) := Real.exp_pos _
    have hinv : Real.exp (-(n : ℝ) / denom) = (Real.exp ((n : ℝ) / denom))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv] at hlb'
    have h1 : (1 - 2 * ε) * Real.exp ((n : ℝ) / denom) ≤ (2 : ℝ) ^ R.cost := by
      have h := mul_le_mul_of_nonneg_right hlb' (le_of_lt hexp_pos)
      rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hexp_pos), mul_one] at h
    rw [mul_one_div, le_div_iff₀ h12_pos, mul_comm]
    exact h1
  have hlog : (n : ℝ) / denom ≤ (R.cost : ℝ) * Real.log 2 + Real.log (1 / (1 - 2 * ε)) := by
    have h := Real.log_le_log (Real.exp_pos _) hcomb
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    exact h
  refine ⟨hR_pos, ?_⟩
  rw [div_le_iff₀ hdenom_pos] at hlog
  refine hlog.trans_eq ?_
  dsimp only [denom, l]
  push_cast; ring

private theorem four_mul_le_two_rpow {x : ℝ} (hx : 4 ≤ x) : 4 * x ≤ (2 : ℝ) ^ x := by
  have hy_nn : 0 ≤ x - 4 := by linarith
  have h2_ge : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  have hadd : (2 : ℝ) ^ x = (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (x - 4) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hlin : 1 + (x - 4) * Real.log 2 ≤ (2 : ℝ) ^ (x - 4) := by
    have h := Real.add_one_le_exp ((x - 4) * Real.log 2)
    have hrew : Real.exp ((x - 4) * Real.log 2) = (2 : ℝ) ^ (x - 4) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    linarith
  have hlog2 : (1 : ℝ) / 4 ≤ Real.log 2 := by
    have h1 := Real.log_two_gt_d9
    linarith
  have hmul : 16 * (1 + (x - 4) * Real.log 2) ≥ 4 * x := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2 hy_nn]
  rw [hadd, h2_ge]
  nlinarith

/-- **Theorem 3.4 (`ps17_gip_rand_nof_lb`, Eq. (3.6)):**
For `n ≥ 2` and `k ≥ log_2 n`, any randomized NOF protocol computing `GIP_{n,k}` with error at
most `ε ≤ 1 / 3` satisfies
`(1 / 32) * (⌈log_2 n / log_2(1 + k / log_2 n)⌉ + 1) ≤ R.cost`. -/
theorem ps17_gip_rand_nof_lb {n k : Nat} (hn : 2 ≤ n) (hk : Real.logb 2 (n : ℝ) ≤ (k : ℝ))
    {ε : ℝ} (hε : ε ≤ 1 / 3) (R : RandNOFProtocol k (fun _ => Fin n → Bool) Bool)
    (herr : ∀ x : NOFDomain k (fun _ => Fin n → Bool), R.errProb (gip k n) x ≤ ε) :
    (1 / 32 : ℝ) * (Nat.ceil (Real.logb 2 (n : ℝ) / Real.logb 2 (1 + (k : ℝ) / Real.logb 2 (n : ℝ))) + 1 : ℝ) ≤
      (R.cost : ℝ) := by
  let M : ℝ := Real.logb 2 (n : ℝ)
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM_ge1
  have hk_ge1 : 1 ≤ k := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := hM_ge1.trans hk
    exact_mod_cast h1
  have hε_nn : 0 ≤ ε := le_trans (Finset.sum_nonneg fun r _ => by
    split_ifs <;> [exact le_rfl; exact R.weight_nonneg r]) (herr fun _ _ => false)
  have h2ε : 2 * ε < 1 := by linarith
  obtain ⟨hR_pos, hexp⟩ := ps17_gip_rand_nof_exp_lb (le_trans (by decide) hn) hk_ge1 h2ε R herr
  let L : ℝ := M / Real.logb 2 (1 + (k : ℝ) / M)
  have hlog_base_ge1 : 1 ≤ Real.logb 2 (1 + (k : ℝ) / M) := by
    have hkm : 1 ≤ (k : ℝ) / M := (one_le_div hM_pos).mpr hk
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (1 + (k : ℝ) / M) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hL_le_M : L ≤ M := div_le_self (le_of_lt hM_pos) hlog_base_ge1
  have hL_nn : 0 ≤ L := div_nonneg (le_of_lt hM_pos) (by linarith)
  have h16R : L ≤ 16 * (R.cost : ℝ) := by
    by_contra hlt
    have hlt' : 16 * (R.cost : ℝ) < L := lt_of_not_ge hlt
    have hRk_real : (R.cost : ℝ) < (k : ℝ) := by
      have : (R.cost : ℝ) < L / 16 := by linarith
      exact this.trans_le (le_trans (div_le_self hL_nn (by norm_num)) (hL_le_M.trans hk))
    have hRk : R.cost ≤ k := by
      have h : (R.cost : ℝ) ≤ (k : ℝ) := le_of_lt hRk_real
      exact_mod_cast h
    have hmin : min R.cost k = R.cost := Nat.min_eq_left hRk
    rw [hmin] at hexp
    have hbin := binomLe_le_three_mul_div_pow hR_pos hRk
    have hlog3 : Real.log 3 < 2 := by
      have he : (3 : ℝ) < Real.exp 2 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : (2.7 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
          pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at h2
        linarith
      have h := Real.log_lt_log (by norm_num) he
      simpa using h
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have h12ε : 1 / (1 - 2 * ε) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hlog_fac : (R.cost : ℝ) * Real.log 2 + Real.log (1 / (1 - 2 * ε)) ≤
        (2 : ℝ) ^ (R.cost + 1) := by
      have h1 : (R.cost : ℝ) * Real.log 2 + Real.log (1 / (1 - 2 * ε)) ≤ (R.cost : ℝ) + 2 := by
        have ha : (R.cost : ℝ) * Real.log 2 ≤ (R.cost : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (le_of_lt hlog2) (Nat.cast_nonneg _)
        have hb : Real.log (1 / (1 - 2 * ε)) ≤ Real.log 3 :=
          Real.log_le_log (by positivity) h12ε
        linarith
      have h2 : (R.cost : ℝ) + 2 ≤ (2 : ℝ) ^ (R.cost + 1) := by
        have hnat : ∀ m : Nat, m + 2 ≤ 2 ^ (m + 1) := fun m => by
          induction m with
          | zero => decide
          | succ m ih => rw [Nat.pow_succ]; omega
        exact_mod_cast hnat R.cost
      exact h1.trans h2
    have hR_pos_r : (0 : ℝ) < (R.cost : ℝ) := by exact_mod_cast hR_pos
    have h16_r : 16 * (R.cost : ℝ) < M := hlt'.trans_le hL_le_M
    have hMr : (M / (R.cost : ℝ)) ^ R.cost ≤ (2 : ℝ) ^ (M / 4) := by
      have hx : 4 ≤ M / (4 * (R.cost : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h4 := four_mul_le_two_rpow hx
      have heq : 4 * (M / (4 * (R.cost : ℝ))) = M / (R.cost : ℝ) := by
        field_simp [ne_of_gt hR_pos_r]
      rw [heq] at h4
      have hpow := pow_le_pow_left₀ (by positivity) h4 R.cost
      refine hpow.trans_eq ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (M / (4 * (R.cost : ℝ)))),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      field_simp [ne_of_gt hR_pos_r]
    have h1kM : (1 + (k : ℝ) / M) ^ R.cost < (2 : ℝ) ^ (M / 16) := by
      have hpos : 0 < 1 + (k : ℝ) / M := by positivity
      have hrew : (1 + (k : ℝ) / M) ^ R.cost =
          (2 : ℝ) ^ ((R.cost : ℝ) * Real.logb 2 (1 + (k : ℝ) / M)) := by
        rw [← Real.rpow_natCast (1 + (k : ℝ) / M),
          Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.logb]
        congr 1
        have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        field_simp [hln2]
      rw [hrew]
      refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ?_
      have he : (R.cost : ℝ) * Real.logb 2 (1 + (k : ℝ) / M) <
          (L / 16) * Real.logb 2 (1 + (k : ℝ) / M) :=
        mul_lt_mul_of_pos_right (by linarith) (lt_of_lt_of_le (by norm_num) hlog_base_ge1)
      have hne : Real.logb 2 (1 + (k : ℝ) / M) ≠ 0 := by linarith
      have hL' : L * Real.logb 2 (1 + (k : ℝ) / M) = M := by
        dsimp only [L]; exact div_mul_cancel₀ M hne
      linarith
    have h12pow : (12 : ℝ) ^ R.cost < (2 : ℝ) ^ (M / 4) := by
      have h1 : (12 : ℝ) ^ R.cost ≤ (2 : ℝ) ^ (4 * (R.cost : ℝ)) := by
        rw [show (4 : ℝ) * (R.cost : ℝ) = ((R.cost * 4 : Nat) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        calc (12 : ℝ) ^ R.cost ≤ ((2 : ℝ) ^ 4) ^ R.cost :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) R.cost
          _ = (2 : ℝ) ^ (R.cost * 4) := by rw [← pow_mul, Nat.mul_comm]
      exact h1.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith))
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ M := by
      dsimp only [M]
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast lt_of_lt_of_le (by decide) hn)]
    have hfac_split : (2 : ℝ) ^ (R.cost - 1) * (3 * (k : ℝ) / (R.cost : ℝ)) ^ R.cost *
          (2 : ℝ) ^ (R.cost + 1) ≤
        (12 : ℝ) ^ R.cost * (M / (R.cost : ℝ)) ^ R.cost * (1 + (k : ℝ) / M) ^ R.cost := by
      have hpow2 : (2 : ℝ) ^ (R.cost - 1) * (2 : ℝ) ^ (R.cost + 1) = (4 : ℝ) ^ R.cost := by
        rw [← pow_add, show R.cost - 1 + (R.cost + 1) = 2 * R.cost by omega, pow_mul]
        norm_num
      have h12 : (4 : ℝ) ^ R.cost * (3 : ℝ) ^ R.cost = (12 : ℝ) ^ R.cost := by
        rw [← mul_pow]; norm_num
      have h3k : (3 * (k : ℝ) / (R.cost : ℝ)) ^ R.cost =
          (3 : ℝ) ^ R.cost * ((k : ℝ) / (R.cost : ℝ)) ^ R.cost := by
        rw [mul_div_assoc, mul_pow]
      have hkm : (k : ℝ) / (R.cost : ℝ) ≤ (M / (R.cost : ℝ)) * (1 + (k : ℝ) / M) := by
        have hle : (k : ℝ) / (R.cost : ℝ) = (M / (R.cost : ℝ)) * ((k : ℝ) / M) := by
          field_simp [ne_of_gt hM_pos, ne_of_gt hR_pos_r]
        rw [hle]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc (2 : ℝ) ^ (R.cost - 1) * (3 * (k : ℝ) / (R.cost : ℝ)) ^ R.cost * (2 : ℝ) ^ (R.cost + 1)
          = ((2 : ℝ) ^ (R.cost - 1) * (2 : ℝ) ^ (R.cost + 1)) *
              ((3 * (k : ℝ) / (R.cost : ℝ)) ^ R.cost) := by ring
        _ = (4 : ℝ) ^ R.cost * ((3 : ℝ) ^ R.cost * ((k : ℝ) / (R.cost : ℝ)) ^ R.cost) := by
              rw [hpow2, h3k]
        _ = (12 : ℝ) ^ R.cost * ((k : ℝ) / (R.cost : ℝ)) ^ R.cost := by rw [← mul_assoc, h12]
        _ ≤ (12 : ℝ) ^ R.cost * (((M / (R.cost : ℝ)) * (1 + (k : ℝ) / M)) ^ R.cost) := by
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkm R.cost) (by positivity)
        _ = (12 : ℝ) ^ R.cost * (M / (R.cost : ℝ)) ^ R.cost * (1 + (k : ℝ) / M) ^ R.cost := by
              rw [mul_pow, ← mul_assoc]
    have hcontra : (2 : ℝ) ^ M < (2 : ℝ) ^ M := by
      calc (2 : ℝ) ^ M = (n : ℝ) := hn_eq.symm
        _ ≤ (2 : ℝ) ^ (R.cost - 1) * (binomLe k R.cost : ℝ) *
              ((R.cost : ℝ) * Real.log 2 + Real.log (1 / (1 - 2 * ε))) := hexp
        _ ≤ (2 : ℝ) ^ (R.cost - 1) * (3 * (k : ℝ) / (R.cost : ℝ)) ^ R.cost *
              (2 : ℝ) ^ (R.cost + 1) := by
            have h12ge : 1 ≤ 1 / (1 - 2 * ε) := (one_le_div (by linarith)).mpr (by linarith)
            have hlog_ge0 : 0 ≤ Real.log (1 / (1 - 2 * ε)) := Real.log_nonneg h12ge
            exact mul_le_mul (mul_le_mul_of_nonneg_left hbin (by positivity)) hlog_fac
              (by positivity) (by positivity)
        _ ≤ (12 : ℝ) ^ R.cost * (M / (R.cost : ℝ)) ^ R.cost * (1 + (k : ℝ) / M) ^ R.cost := hfac_split
        _ < (2 : ℝ) ^ (M / 4) * (2 : ℝ) ^ (M / 4) * (2 : ℝ) ^ (M / 16) := by
            have ha := mul_le_mul_of_nonneg_right (mul_le_mul (le_of_lt h12pow) hMr (by positivity)
              (by positivity)) (by positivity : 0 ≤ (1 + (k : ℝ) / M) ^ R.cost)
            have hb := mul_lt_mul_of_pos_left h1kM (by positivity : 0 < (2 : ℝ) ^ (M / 4) * (2 : ℝ) ^ (M / 4))
            exact ha.trans_lt hb
        _ = (2 : ℝ) ^ (M / 4 + M / 4 + M / 16) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ < (2 : ℝ) ^ M := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
    exact lt_irrefl _ hcontra
  have hceil : (Nat.ceil L : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_nn
  have hR_ge1 : (1 : ℝ) ≤ (R.cost : ℝ) := by exact_mod_cast hR_pos
  have hbound : (Nat.ceil L : ℝ) + 1 ≤ 32 * (R.cost : ℝ) := by linarith
  change (1 / 32 : ℝ) * ((Nat.ceil L : ℝ) + 1) ≤ (R.cost : ℝ)
  linarith

private noncomputable def uniformOverFinset {α : Type*} (S : Finset α) (_hS : S.Nonempty) :
    Fin S.card → α :=
  fun i => ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm i).1

private theorem grolmuszRowType_diff (k n t : Nat) (u : Fin k → Bool) (X : NOFDomain k (fun _ => Fin n → Bool))
    (ht : t < k) (hut : u ⟨t, ht⟩ = false) :
    let j : Fin k := ⟨t, ht⟩
    ∀ r : Fin n,
      (decide (∀ i : Fin k, X i r = !(u i == false && i.val < t)) !=
        decide (∀ i : Fin k, X i r = !(u i == false && i.val < t + 1))) =
      decide (∀ i : Fin k, ∀ hi : i ≠ j,
        nofViewOf j X i hi r = !(u i == false && i.val < t)) := by
  intro j r
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [decide_eq_true_eq]
    intro i hi
    have hj_ne : i.val ≠ t := fun hv => hi (Fin.ext hv)
    have hlt_iff : (i.val < t + 1) ↔ (i.val < t) := by omega
    by_cases ht1 : ∀ i : Fin k, X i r = !(u i == false && i.val < t)
    · simpa [nofViewOf] using ht1 i
    · by_cases ht2 : ∀ i : Fin k, X i r = !(u i == false && i.val < t + 1)
      · simpa [nofViewOf, hlt_iff] using ht2 i
      · have hd1 : decide (∀ i : Fin k, X i r = !(u i == false && i.val < t)) = false :=
          decide_eq_false ht1
        have hd2 : decide (∀ i : Fin k, X i r = !(u i == false && i.val < t + 1)) = false :=
          decide_eq_false ht2
        rw [hd1, hd2] at h; cases h
  · intro h
    rw [decide_eq_true_eq] at h
    by_cases hXj : X j r = true
    · have ht1 : ∀ i : Fin k, X i r = !(u i == false && i.val < t) := fun i => by
        by_cases hij : i = j
        · subst hij; simp [j, hXj]
        · simpa [nofViewOf] using h i hij
      have ht2 : ¬ ∀ i : Fin k, X i r = !(u i == false && i.val < t + 1) := fun hall => by
        have hjt := hall j
        have ht_lt : (j.val < t + 1) = true := by simp [j]
        simp [j, hut, ht_lt, hXj] at hjt
      cases h1 : decide (∀ i : Fin k, X i r = !(u i == false && i.val < t)) <;>
        cases h2 : decide (∀ i : Fin k, X i r = !(u i == false && i.val < t + 1)) <;>
        simp_all
    · have hXjf : X j r = false := Bool.eq_false_iff.mpr hXj
      have ht1 : ¬ ∀ i : Fin k, X i r = !(u i == false && i.val < t) := fun hall => by
        have hjt := hall j
        simp [j, hXjf] at hjt
      have ht2 : ∀ i : Fin k, X i r = !(u i == false && i.val < t + 1) := fun i => by
        by_cases hij : i = j
        · subst hij; simp [j, hut, hXjf]
        · have hlt_iff : (i.val < t + 1) ↔ (i.val < t) := by
            have := Fin.val_ne_of_ne hij; dsimp only [j] at this; omega
          simpa [nofViewOf, hlt_iff] using h i hij
      cases h1 : decide (∀ i : Fin k, X i r = !(u i == false && i.val < t)) <;>
        cases h2 : decide (∀ i : Fin k, X i r = !(u i == false && i.val < t + 1)) <;>
        simp_all

private noncomputable def gipGrolmuszProto (k n l : Nat) (_h3n : 3 * n ≤ binomLe k l) :
    SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool :=
  let rows := upsilonRows k l
  have hrows_ne : rows.Nonempty := Finset.card_pos.mp (by rw [card_upsilonRows]; exact binomLe_pos k l)
  { numSeeds := rows.card
    numSeeds_pos := Finset.card_pos.mpr hrows_ne
    weight _ := (rows.card : ℝ)⁻¹
    weight_nonneg _ := by positivity
    weight_sum := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpos : (rows.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hrows_ne))
      exact mul_inv_cancel₀ hpos
    proto idx :=
      let u := uniformOverFinset rows hrows_ne idx
      { msgLen j := if u j = false then 1 else 0
        msg j w _ :=
          xorFinset (Finset.univ : Finset (Fin n)) fun r =>
            decide (∀ i : Fin k, ∀ hi : i ≠ j, w i hi r = !(u i == false && i.val < j.val))
        combine b :=
          xorFinset (Finset.univ : Finset (Fin k)) fun j =>
            if h : u j = false then b j ⟨0, by simp [h]⟩ else false }
    cost := l
    cost_le idx := by
      dsimp only [SimNOFProtocol.simCost]
      let u := uniformOverFinset rows hrows_ne idx
      have hu_mem : u ∈ rows := ((Fintype.equivFinOfCardEq (Fintype.card_coe rows)).symm idx).2
      have hcard : (∑ j : Fin k, if u j = false then 1 else 0) =
          (Finset.univ.filter fun j : Fin k => u j = false).card := by
        rw [Finset.card_filter]
      rw [hcard]
      exact (Finset.mem_filter.mp hu_mem).2 }

private theorem gipGrolmuszProto_err {k n l : Nat} (h3n : 3 * n ≤ binomLe k l)
    (x : NOFDomain k (fun _ => Fin n → Bool)) :
    (gipGrolmuszProto k n l h3n).toRandNOFProtocol.errProb (gip k n) x ≤ 1 / 3 := by
  let rows := upsilonRows k l
  have hrows_ne : rows.Nonempty := Finset.card_pos.mp (by rw [card_upsilonRows]; exact binomLe_pos k l)
  rw [SimRandNOFProtocol.errProb_eq]
  let badSeeds : Finset (Fin rows.card) :=
    Finset.univ.filter fun idx => ∃ r : Fin n, uniformOverFinset rows hrows_ne idx = fun j => x j r
  have hcorrect (idx : Fin rows.card) (hnot : idx ∉ badSeeds) :
      ((gipGrolmuszProto k n l h3n).proto idx).eval x = gip k n x := by
    let u := uniformOverFinset rows hrows_ne idx
    have hno_hit : ∀ r : Fin n, u ≠ fun j => x j r := fun r hr =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hr⟩⟩)
    dsimp only [gipGrolmuszProto, SimNOFProtocol.eval]
    change xorFinset (Finset.univ : Finset (Fin k)) (fun j => if h : u j = false then
      xorFinset (Finset.univ : Finset (Fin n)) (fun r =>
        decide (∀ i : Fin k, ∀ hi : i ≠ j, nofViewOf j x i hi r = !(u i == false && i.val < j.val)))
      else false) = gip k n x
    have hstep_j (j : Fin k) :
        (if h : u j = false then xorFinset (Finset.univ : Finset (Fin n)) (fun r =>
          decide (∀ i : Fin k, ∀ hi : i ≠ j, nofViewOf j x i hi r = !(u i == false && i.val < j.val)))
          else false) =
        xorFinset (Finset.univ : Finset (Fin n)) (fun r =>
          decide (∀ i : Fin k, x i r = !(u i == false && i.val < j.val)) !=
            decide (∀ i : Fin k, x i r = !(u i == false && i.val < j.val + 1))) := by
      split_ifs with huj
      · exact congrArg (xorFinset Finset.univ)
          (funext fun r => (grolmuszRowType_diff k n j.val u x j.isLt huj r).symm)
      · have hut : u j = true := Bool.eq_true_of_not_eq_false huj
        have hfalse : ∀ r : Fin n,
            (decide (∀ i : Fin k, x i r = !(u i == false && i.val < j.val)) !=
              decide (∀ i : Fin k, x i r = !(u i == false && i.val < j.val + 1))) = false := fun r => by
          apply bne_eq_false_iff_eq.mpr; congr 1; apply propext; refine forall_congr' fun i => ?_
          by_cases hij : i = j
          · subst hij; simp [hut]
          · simp [show (i.val < j.val + 1) ↔ (i.val < j.val) by have := Fin.val_ne_of_ne hij; omega]
        simp_rw [hfalse]; dsimp only [xorFinset]
        have hprod : (∏ _r : Fin n, BPSNOFDiscrepancyAndGIPBounds.sgn false) = 1 := by simp [sgn]
        rw [hprod]; decide
    simp_rw [hstep_j]
    apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
        BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
    rw [sgn_xorFinset, gip, sgn_xorFinset]
    have hprod_j (j : Fin k) : BPSNOFDiscrepancyAndGIPBounds.sgn (xorFinset Finset.univ fun r =>
        decide (∀ i : Fin k, x i r = !(u i == false && i.val < j.val)) !=
          decide (∀ i : Fin k, x i r = !(u i == false && i.val < j.val + 1))) =
        ∏ r : Fin n, BPSNOFDiscrepancyAndGIPBounds.sgn
          (decide (∀ i : Fin k, x i r = !(u i == false && i.val < j.val)) !=
          decide (∀ i : Fin k, x i r = !(u i == false && i.val < j.val + 1))) := sgn_xorFinset _ _
    simp_rw [hprod_j, Finset.prod_comm (s := (Finset.univ : Finset (Fin k))) (t := Finset.univ)]
    refine Finset.prod_congr rfl fun r _ => ?_
    have htel : ∀ m : Nat, m ≤ k →
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m),
          BPSNOFDiscrepancyAndGIPBounds.sgn
            (decide (∀ i : Fin k, x i r = !(u i == false && i.val < j.val)) !=
              decide (∀ i : Fin k, x i r = !(u i == false && i.val < j.val + 1)))) =
        BPSNOFDiscrepancyAndGIPBounds.sgn (decide (∀ i : Fin k, x i r = true)) *
          BPSNOFDiscrepancyAndGIPBounds.sgn (decide (∀ i : Fin k, x i r = !(u i == false && i.val < m))) := by
      intro m
      induction m with
      | zero =>
          intro _
          have h0 : Finset.univ.filter (fun j : Fin k => j.val < 0) = ∅ := by ext j; simp
          rw [h0, Finset.prod_empty]
          simp_rw [show (∀ i : Fin k, x i r = !(u i == false && i.val < 0)) ↔ (∀ i : Fin k, x i r = true) by simp]
          rw [sgn_mul_self]
      | succ m ih =>
          intro hm
          let jm : Fin k := ⟨m, hm⟩
          have hsub : Finset.univ.filter (fun j : Fin k => j.val < m + 1) =
              insert jm (Finset.univ.filter fun j : Fin k => j.val < m) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jm]; omega
          have hnot : jm ∉ Finset.univ.filter (fun j : Fin k => j.val < m) := by simp [jm]
          rw [hsub, Finset.prod_insert hnot, ih (by omega)]
          have hsgn_bne (a b : Bool) : BPSNOFDiscrepancyAndGIPBounds.sgn (a != b) =
              BPSNOFDiscrepancyAndGIPBounds.sgn a * BPSNOFDiscrepancyAndGIPBounds.sgn b := by
            cases a <;> cases b <;> rfl
          rw [hsgn_bne, show ∀ a b c : Int, a * b * (c * a) = c * ((a * a) * b) by intros; ring, sgn_mul_self, one_mul]
    have htelk := htel k le_rfl
    have hfilt_k : Finset.univ.filter (fun j : Fin k => j.val < k) = Finset.univ := by ext j; simp
    rw [hfilt_k] at htelk
    rw [htelk]
    have hu_not_row : decide (∀ i : Fin k, x i r = !(u i == false && i.val < k)) = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [decide_eq_true_iff] at h
      apply hno_hit r; funext i; have hi := h i
      simp only [i.isLt, decide_true, Bool.and_true] at hi; cases hui : u i <;> simp_all
    have htrue_eq : decide (∀ i : Fin k, x i r = true) = (List.finRange k).all (fun j => x j r) := by
      apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]
    rw [hu_not_row, htrue_eq]; simp [sgn]
  have hsum_le : (∑ idx : Fin rows.card,
        if ((gipGrolmuszProto k n l h3n).proto idx).eval x = gip k n x then 0
        else (rows.card : ℝ)⁻¹) ≤ (badSeeds.card : ℝ) * (rows.card : ℝ)⁻¹ := by
    calc (∑ idx : Fin rows.card, if ((gipGrolmuszProto k n l h3n).proto idx).eval x = gip k n x then 0
          else (rows.card : ℝ)⁻¹)
        ≤ ∑ idx : Fin rows.card, if idx ∈ badSeeds then (rows.card : ℝ)⁻¹ else 0 :=
          Finset.sum_le_sum fun idx _ => by
            by_cases hb : idx ∈ badSeeds
            · rw [ite_t hb]; split_ifs; exacts [inv_nonneg.mpr (Nat.cast_nonneg _), le_rfl]
            · rw [ite_f hb, ite_t (hcorrect idx hb)]
      _ = (badSeeds.card : ℝ) * (rows.card : ℝ)⁻¹ := by
          rw [← Finset.sum_filter]; simp [Finset.sum_const, nsmul_eq_mul]
  have hbad_le : badSeeds.card ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : badSeeds.card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ⟨r, _⟩ => r.elim0)
      omega
    · have hinj : ∀ idx ∈ badSeeds, ∃ r : Fin n, uniformOverFinset rows hrows_ne idx = fun j => x j r :=
        fun idx h => (Finset.mem_filter.mp h).2
      let f : Fin rows.card → Fin n := fun idx => if h : idx ∈ badSeeds then (hinj idx h).choose else ⟨0, hn_pos⟩
      refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_).trans_eq (Fintype.card_fin n)
      intro idx₁ h₁ idx₂ h₂ heq
      have hf1 : uniformOverFinset rows hrows_ne idx₁ = fun j => x j (f idx₁) := by
        have hfx : f idx₁ = (hinj idx₁ h₁).choose := by
          dsimp only [f]; split_ifs with hm
          · rfl
          · exact absurd h₁ hm
        rw [hfx]; exact (hinj idx₁ h₁).choose_spec
      have hf2 : uniformOverFinset rows hrows_ne idx₂ = fun j => x j (f idx₂) := by
        have hfx : f idx₂ = (hinj idx₂ h₂).choose := by
          dsimp only [f]; split_ifs with hm
          · rfl
          · exact absurd h₂ hm
        rw [hfx]; exact (hinj idx₂ h₂).choose_spec
      have hu_eq : uniformOverFinset rows hrows_ne idx₁ = uniformOverFinset rows hrows_ne idx₂ := by
        rw [hf1, hf2, heq]
      exact (Fintype.equivFinOfCardEq (Fintype.card_coe rows)).symm.injective (Subtype.ext hu_eq)
  have hrows_lb : 3 * n ≤ rows.card := by rw [card_upsilonRows]; exact h3n
  have hrows_pos : (0 : ℝ) < (rows.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hrows_ne
  refine hsum_le.trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ hrows_pos (by norm_num)]
  have : (badSeeds.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbad_le
  have : 3 * (n : ℝ) ≤ (rows.card : ℝ) := by exact_mod_cast hrows_lb
  linarith

private noncomputable def gipAmpRounds (ε : ℝ) : Nat :=
  Nat.ceil (Real.log (4 / (3 * ε)) / Real.log (9 / 7))

private theorem gipAmpRounds_err_le {ε : ℝ} (hε : 0 < ε) :
    (7 / 9 : ℝ) ^ gipAmpRounds ε * (1 / 3) ≤ ε / 4 := by
  have hlog97_pos : 0 < Real.log (9 / 7) := Real.log_pos (by norm_num)
  by_cases hbig : 4 / (3 * ε) ≤ 1
  · have h4 : 1 / 3 ≤ ε / 4 := by rw [div_le_one (by positivity)] at hbig; linarith
    exact (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))).trans h4
  · have hge : Real.log (4 / (3 * ε)) / Real.log (9 / 7) ≤ (gipAmpRounds ε : ℝ) := Nat.le_ceil _
    have hmul : Real.log (4 / (3 * ε)) ≤ (gipAmpRounds ε : ℝ) * Real.log (9 / 7) := by
      rwa [div_le_iff₀ hlog97_pos] at hge
    rw [← Real.log_pow] at hmul
    have hexp : 4 / (3 * ε) ≤ (9 / 7 : ℝ) ^ gipAmpRounds ε := by
      rw [← Real.exp_log (by positivity : 0 < 4 / (3 * ε)),
        ← Real.exp_log (by positivity : 0 < (9 / 7 : ℝ) ^ gipAmpRounds ε)]
      exact Real.exp_le_exp.mpr hmul
    have hinv : (7 / 9 : ℝ) ^ gipAmpRounds ε = ((9 / 7 : ℝ) ^ gipAmpRounds ε)⁻¹ := by rw [← inv_pow]; norm_num
    have hle : ((9 / 7 : ℝ) ^ gipAmpRounds ε)⁻¹ ≤ (3 * ε) / 4 := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      have h1 : ((3 * ε) / 4) * (4 / (3 * ε)) = 1 := by field_simp [ne_of_gt hε]
      calc 1 = ((3 * ε) / 4) * (4 / (3 * ε)) := h1.symm
        _ ≤ ((3 * ε) / 4) * (9 / 7 : ℝ) ^ gipAmpRounds ε := mul_le_mul_of_nonneg_left hexp (by positivity)
    calc (7 / 9 : ℝ) ^ gipAmpRounds ε * (1 / 3) = ((9 / 7 : ℝ) ^ gipAmpRounds ε)⁻¹ * (1 / 3) := by rw [hinv]
      _ ≤ ((3 * ε) / 4) * (1 / 3) := mul_le_mul_of_nonneg_right hle (by norm_num)
      _ = ε / 4 := by ring

private noncomputable def gipSmallCaseDet (k n : Nat) (hk2 : 2 ≤ k) :
    SimNOFProtocol k (fun _ => Fin n → Bool) Bool where
  msgLen j := if j.val = 0 then (k - 1) * n else if j.val = 1 then n else 0
  msg j w i :=
    if hj0 : j.val = 0 then
      have hi : i.val < (k - 1) * n := by have h := i.isLt; simp only [hj0, ↓reduceIte] at h; exact h
      have hn_pos : 0 < n := by
        by_contra hn0
        have hn' : n = 0 := by omega
        have hk0 : i.val < 0 := by
          calc i.val < (k - 1) * n := hi
            _ = (k - 1) * 0 := by rw [hn']
            _ = 0 := Nat.mul_zero _
        omega
      let q := i.val / n
      let r : Fin n := ⟨i.val % n, Nat.mod_lt _ hn_pos⟩
      let col : Fin k := ⟨q + 1, by
        have hqn : i.val / n < k - 1 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hi (Nat.mul_comm (k - 1) n))
        dsimp only [q]; omega⟩
      w col (fun h => by
        have hv : col.val = j.val := congrArg Fin.val h
        dsimp only [col] at hv
        rw [hj0] at hv
        exact Nat.succ_ne_zero q hv) r
    else if hj1 : j.val = 1 then
      let r : Fin n := ⟨i.val, by have h := i.isLt; simp only [hj1, ↓reduceIte] at h; exact h⟩
      w ⟨0, Nat.zero_lt_of_lt hk2⟩ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) r
    else false
  combine b :=
    gip k n fun col r =>
      if hc0 : col.val = 0 then b ⟨1, hk2⟩ ⟨r.val, by simp [r.isLt]⟩
      else b ⟨0, Nat.zero_lt_of_ne_zero (by omega)⟩ ⟨(col.val - 1) * n + r.val, by
        have hc_le : col.val - 1 < k - 1 := by have := col.isLt; omega
        have hr := r.isLt
        change (col.val - 1) * n + r.val < (k - 1) * n
        nlinarith⟩

private theorem gipSmallCaseDet_eval (k n : Nat) (hk2 : 2 ≤ k)
    (x : NOFDomain k (fun _ => Fin n → Bool)) :
    (gipSmallCaseDet k n hk2).eval x = gip k n x := by
  dsimp only [gipSmallCaseDet, SimNOFProtocol.eval]
  congr 1; funext col r
  by_cases hc0 : col.val = 0
  · simp only [hc0, ↓reduceDIte]
    have h0 : (⟨0, by omega⟩ : Fin k) = col := Fin.ext hc0.symm
    have h1 : ¬ ((⟨1, hk2⟩ : Fin k).val = 0) := by simp
    simp only [h1, ↓reduceDIte, nofViewOf, h0]
  · simp only [hc0, ↓reduceDIte, nofViewOf]
    have hq : ((col.val - 1) * n + r.val) / n = col.val - 1 := by
      rw [Nat.add_comm ((col.val - 1) * n), Nat.add_mul_div_right _ _ r.pos, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    have hr : ((col.val - 1) * n + r.val) % n = r.val := by
      rw [Nat.add_comm ((col.val - 1) * n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hk_lt : ((col.val - 1) * n + r.val) / n + 1 < k := by have := col.isLt; omega
    have hcol_eq : (⟨((col.val - 1) * n + r.val) / n + 1, hk_lt⟩ : Fin k) = col :=
      Fin.ext (by change ((col.val - 1) * n + r.val) / n + 1 = col.val; rw [hq]; omega)
    have hr_eq : (⟨((col.val - 1) * n + r.val) % n, by rw [hr]; exact r.isLt⟩ : Fin n) = r := Fin.ext hr
    simp only [hcol_eq, hr_eq]

private theorem gipSmallCaseDet_cost (k n : Nat) (hk2 : 2 ≤ k) :
    (gipSmallCaseDet k n hk2).simCost = k * n := by
  dsimp only [gipSmallCaseDet, SimNOFProtocol.simCost]
  have hsum : (∑ j : Fin k, if j.val = 0 then (k - 1) * n else if j.val = 1 then n else 0) =
      ((k - 1) * n) + n := by
    let j0 : Fin k := ⟨0, Nat.lt_of_lt_of_le (by decide) hk2⟩
    let j1 : Fin k := ⟨1, hk2⟩
    have hj01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; simp [j0, j1] at this
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase (Finset.univ.erase j0) _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩)]
    have h0 : (if j0.val = 0 then (k - 1) * n else if j0.val = 1 then n else 0) = (k - 1) * n := rfl
    have h1 : (if j1.val = 0 then (k - 1) * n else if j1.val = 1 then n else 0) = n := by simp [j1]
    have hrest : (∑ j ∈ (Finset.univ.erase j0).erase j1,
        if j.val = 0 then (k - 1) * n else if j.val = 1 then n else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hne1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have hne0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hv0 : j.val ≠ 0 := fun hv => hne0 (Fin.ext hv)
        have hv1 : j.val ≠ 1 := fun hv => hne1 (Fin.ext hv)
        simp [hv0, hv1]
    rw [h0, h1, hrest, Nat.add_zero]
  rw [hsum]
  conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]

private theorem gip_case1_l_exists {n k : Nat} (hn : 2 ≤ n) (hk3n : 3 * n ≤ 2 ^ k) :
    ∃ l : Nat, l ≤ k ∧ 3 * n ≤ binomLe k l ∧
      (l : ℝ) ≤ 48 * (Nat.ceil (Real.logb 2 (n : ℝ) / Real.logb 2 (1 + (k : ℝ) / Real.logb 2 (n : ℝ))) + 1 : ℝ) := by
  let M : ℝ := Real.logb 2 (3 * (n : ℝ))
  let M0 : ℝ := Real.logb 2 (n : ℝ)
  have hM0_ge1 : 1 ≤ M0 := by
    dsimp only [M0]
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hM0_pos : 0 < M0 := lt_of_lt_of_le (by norm_num) hM0_ge1
  have hM_eq : M = M0 + Real.logb 2 3 := by
    dsimp only [M, M0]
    rw [mul_comm (3 : ℝ) (n : ℝ), Real.logb_mul (by positivity) (by norm_num)]
  have hlog2_3 : Real.logb 2 3 < 2 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  have hlog2_3_pos : 1 < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  have hM_gt2 : 2 < M := by linarith
  have hM_le_3M0 : M ≤ 3 * M0 := by linarith
  have hk_ge_M : M ≤ (k : ℝ) := by
    dsimp only [M]
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity),
      Real.rpow_natCast]
    exact_mod_cast hk3n
  let L0 : ℝ := M0 / Real.logb 2 (1 + (k : ℝ) / M0)
  have hL0_nn : 0 ≤ L0 := div_nonneg (le_of_lt hM0_pos)
    (Real.logb_nonneg (by norm_num) (by linarith [show (0 : ℝ) ≤ (k : ℝ) / M0 by positivity]))
  let t : ℝ := (k : ℝ) / M
  have ht_ge1 : 1 ≤ t := (one_le_div (by linarith)).mpr hk_ge_M
  by_cases ht4 : t ≤ 4
  · refine ⟨k, le_rfl, by rw [binomLe_self]; exact hk3n, ?_⟩
    have hk_le_12M0 : (k : ℝ) ≤ 12 * M0 := by
      have : (k : ℝ) ≤ 4 * M := by dsimp only [t] at ht4; rwa [div_le_iff₀ (by linarith)] at ht4
      linarith
    have hlog_ub : Real.logb 2 (1 + (k : ℝ) / M0) ≤ 4 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
      have : (k : ℝ) / M0 ≤ 12 := (div_le_iff₀ hM0_pos).mpr hk_le_12M0
      norm_num at *
      linarith
    have hlog_pos : 0 < Real.logb 2 (1 + (k : ℝ) / M0) := by
      rw [Real.logb_pos_iff (by norm_num : (1 : ℝ) < 2) (by positivity)]
      have hkm : 0 < (k : ℝ) / M0 := div_pos (by linarith) hM0_pos
      linarith
    have hk_le_48L0 : (k : ℝ) ≤ 48 * L0 := by
      dsimp only [L0]
      rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hlog_pos]
      nlinarith [mul_le_mul_of_nonneg_left hlog_ub (Nat.cast_nonneg k)]
    have hceil : L0 ≤ (Nat.ceil L0 : ℝ) := Nat.le_ceil L0
    linarith
  · have ht_gt4 : 4 < t := lt_of_not_ge ht4
    have hlogt_pos : 0 < Real.logb 2 (1 + t) := by
      rw [Real.logb_pos_iff (by norm_num : (1 : ℝ) < 2) (by positivity)]
      linarith
    have hlogt_ge : (9 : ℝ) / 4 < Real.logb 2 (1 + t) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)]
      have hlt5 : (5 : ℝ) < 1 + t := by linarith
      have h5_rpow : (2 : ℝ) ^ ((9 : ℝ) / 4) < 5 := by
        have hp : ((2 : ℝ) ^ ((9 : ℝ) / 4)) ^ 4 < (5 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((9 : ℝ) / 4)),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hp
      exact h5_rpow.trans hlt5
    let l0 : ℝ := 2 * M / Real.logb 2 (1 + t)
    by_cases hl01 : l0 < 1
    · have hk_ge_3n : 3 * n ≤ binomLe k 1 := by
        have hk_ge_k1 : k + 1 = binomLe k 1 := by
          simp [binomLe, Finset.sum_range_succ]; omega
        have hlt_pow : (2 : ℝ) ^ (2 * M) < 1 + t := by
          rw [← Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)]
          dsimp only [l0] at hl01
          rwa [div_lt_one hlogt_pos] at hl01
        have hk_r : (3 * (n : ℝ)) ≤ (k : ℝ) + 1 := by
          have h2M : (2 : ℝ) ^ M = 3 * (n : ℝ) := by
            dsimp only [M]
            rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
          have ht_eq : (k : ℝ) = M * t := by dsimp only [t]; field_simp [ne_of_gt (by linarith : 0 < M)]
          have h2MM : (2 : ℝ) ^ M * (2 : ℝ) ^ M = (2 : ℝ) ^ (2 * M) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
          have hM_ge2 : (2 : ℝ) ≤ M := le_of_lt hM_gt2
          have h2M_ge4 : 4 ≤ (2 : ℝ) ^ M := by linarith [h2M, show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
          have ht_lb : (2 : ℝ) ^ M * 4 - 1 < t := by
            have : (2 : ℝ) ^ M * 4 ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ M :=
              mul_le_mul_of_nonneg_left h2M_ge4 (by positivity)
            linarith
          nlinarith
        rw [← hk_ge_k1]
        exact_mod_cast hk_r
      have hk_ge1 : 1 ≤ k := by
        have h2k : (2 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by linarith) hk_ge_M
        have h2k' : 2 ≤ k := by exact_mod_cast h2k.le
        omega
      exact ⟨1, hk_ge1, hk_ge_3n, by linarith⟩
    · have hl0_ge1 : 1 ≤ l0 := le_of_not_gt hl01
      let l : Nat := Nat.ceil l0
      have hl_ge1 : 1 ≤ l := by exact_mod_cast hl0_ge1.trans (Nat.le_ceil l0)
      have hl_lt : (l : ℝ) < 2 * l0 := by
        have := Nat.ceil_lt_add_one (by linarith : 0 ≤ l0)
        linarith
      have hl_le_k : l ≤ k := by
        have hlt_M : l0 < 2 * M := by
          dsimp only [l0]
          exact div_lt_self (by linarith) (by linarith)
        have hl_r : (l : ℝ) ≤ (k : ℝ) := by
          have : (l : ℝ) < 2 * M + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ l0)).trans_le (by linarith)
          have hk4M : 4 * M < (k : ℝ) := by
            dsimp only [t] at ht_gt4; rwa [lt_div_iff₀ (by linarith)] at ht_gt4
          linarith
        exact_mod_cast hl_r
      have hkl_ge : Real.sqrt (1 + t) ≤ (k : ℝ) / (l : ℝ) := by
        have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_ge1
        have h1 : (t / 4) * Real.logb 2 (1 + t) ≤ (k : ℝ) / (l : ℝ) := by
          have hl_le2 : (l : ℝ) ≤ 2 * l0 := le_of_lt hl_lt
          have hM_ne : M ≠ 0 := by linarith
          have heq : (k : ℝ) / (2 * l0) = (t / 4) * Real.logb 2 (1 + t) := by
            dsimp only [l0]
            have hkt : (k : ℝ) = t * M := by dsimp only [t]; exact (div_mul_cancel₀ _ hM_ne).symm
            rw [hkt]; field_simp [hM_ne, ne_of_gt hlogt_pos]; ring
          rw [← heq]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) hl_pos hl_le2
        have hsq : 1 + t ≤ ((t / 4) * Real.logb 2 (1 + t)) ^ 2 := by
          have h81 : 16 * (1 + t) ≤ 81 * (t / 4) ^ 2 := by nlinarith
          have h94 : (81 : ℝ) / 16 < (Real.logb 2 (1 + t)) ^ 2 := by
            have := pow_lt_pow_left₀ (n := 2) hlogt_ge (by norm_num) (by decide)
            linarith
          have ht2 : 0 ≤ (t / 4) ^ 2 := sq_nonneg _
          calc 1 + t ≤ (81 / 16) * (t / 4) ^ 2 := by linarith
            _ ≤ (Real.logb 2 (1 + t)) ^ 2 * (t / 4) ^ 2 :=
                mul_le_mul_of_nonneg_right (le_of_lt h94) ht2
            _ = ((t / 4) * Real.logb 2 (1 + t)) ^ 2 := by ring
        exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩).trans h1
      have hbin_ge : 3 * n ≤ binomLe k l := by
        have hpow := pow_div_le_binomLe hl_ge1 hl_le_k
        have h3n_le : (3 * (n : ℝ)) ≤ ((k : ℝ) / (l : ℝ)) ^ l := by
          have h2M : (2 : ℝ) ^ M = 3 * (n : ℝ) := by
            dsimp only [M]
            rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
          have hsqrt : (2 : ℝ) ^ (Real.logb 2 (1 + t) / 2) = Real.sqrt (1 + t) := by
            rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
              ← Real.sqrt_eq_rpow]
          have hl_ge_l0 : l0 ≤ (l : ℝ) := Nat.le_ceil l0
          have hM_le : M ≤ (l : ℝ) * (Real.logb 2 (1 + t) / 2) := by
            dsimp only [l0] at hl_ge_l0
            have := mul_le_mul_of_nonneg_right hl_ge_l0 (by positivity : 0 ≤ Real.logb 2 (1 + t) / 2)
            refine le_trans (le_of_eq ?_) this
            field_simp [ne_of_gt hlogt_pos]
          have hrpow_M : (2 : ℝ) ^ M ≤ (Real.sqrt (1 + t)) ^ l := by
            calc (2 : ℝ) ^ M
                ≤ (2 : ℝ) ^ ((l : ℝ) * (Real.logb 2 (1 + t) / 2)) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_le
              _ = ((2 : ℝ) ^ (Real.logb 2 (1 + t) / 2)) ^ (l : ℝ) := by
                    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              _ = (Real.sqrt (1 + t)) ^ l := by rw [hsqrt, Real.rpow_natCast]
          exact h2M ▸ hrpow_M.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hkl_ge l)
        exact_mod_cast h3n_le.trans hpow
      have hquad : 1 + (k : ℝ) / M0 ≤ (1 + t) ^ 2 := by
        have hkm : (k : ℝ) / M0 ≤ 3 * t := by
          dsimp only [t]
          rw [div_le_iff₀ hM0_pos]
          have : (k : ℝ) = ((k : ℝ) / M) * M := by field_simp [ne_of_gt (by linarith : 0 < M)]
          nlinarith [mul_le_mul_of_nonneg_left hM_le_3M0 (by positivity : 0 ≤ (k : ℝ) / M)]
        nlinarith
      have hlog_rel : Real.logb 2 (1 + (k : ℝ) / M0) ≤ 2 * Real.logb 2 (1 + t) := by
        have h1 : Real.logb 2 (1 + (k : ℝ) / M0) ≤ Real.logb 2 ((1 + t) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hquad
        rwa [Real.logb_pow, Nat.cast_ofNat] at h1
      have hlog0_pos : 0 < Real.logb 2 (1 + (k : ℝ) / M0) := by
        rw [Real.logb_pos_iff (by norm_num : (1 : ℝ) < 2) (by positivity)]
        have hkm : 0 < (k : ℝ) / M0 := div_pos (by linarith) hM0_pos
        linarith
      have hl0_le : l0 ≤ 12 * L0 := by
        dsimp only [l0, L0]
        have heq1 : 2 * M / Real.logb 2 (1 + t) ≤ (12 * M0) / Real.logb 2 (1 + (k : ℝ) / M0) := by
          rw [div_le_div_iff₀ hlogt_pos hlog0_pos]
          nlinarith [mul_le_mul_of_nonneg_right hM_le_3M0 (by positivity : 0 ≤ Real.logb 2 (1 + (k : ℝ) / M0)),
            mul_le_mul_of_nonneg_left hlog_rel hM0_pos.le]
        simpa [mul_div_assoc] using heq1
      have hl_bd : (l : ℝ) ≤ 48 * (Nat.ceil L0 + 1 : ℝ) := by
        have h1 : (l : ℝ) < l0 + 1 := Nat.ceil_lt_add_one (by linarith)
        have h2 : l0 ≤ 12 * (Nat.ceil L0 : ℝ) := hl0_le.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil L0) (by norm_num))
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil L0)]
      exact ⟨l, hl_le_k, hbin_ge, hl_bd⟩

private noncomputable def fin2Equiv (a b : Nat) : Fin (a * b) ≃ Fin a × Fin b :=
  (Fin.castOrderIso (by simp only [Fintype.card_prod, Fintype.card_fin])).toEquiv.trans
    (Fintype.equivFin (Fin a × Fin b)).symm

/-- Parallel composition of two `SimRandNOFProtocol`s using independent public randomness:
costs sum and error probability obeys the union bound. -/
noncomputable def simRand_pair {k : Nat} {X : Fin k → Type} {β₁ β₂ γ : Type}
    (S₁ : SimRandNOFProtocol k X β₁) (S₂ : SimRandNOFProtocol k X β₂)
    (comb : β₁ → β₂ → γ) : SimRandNOFProtocol k X γ where
  numSeeds := S₁.numSeeds * S₂.numSeeds
  numSeeds_pos := mul_pos S₁.numSeeds_pos S₂.numSeeds_pos
  weight idx := let p := fin2Equiv S₁.numSeeds S₂.numSeeds idx; S₁.weight p.1 * S₂.weight p.2
  weight_nonneg _ := mul_nonneg (S₁.weight_nonneg _) (S₂.weight_nonneg _)
  weight_sum := by
    rw [Fintype.sum_equiv (fin2Equiv S₁.numSeeds S₂.numSeeds) _
      (fun p => S₁.weight p.1 * S₂.weight p.2) (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, S₂.weight_sum, mul_one, S₁.weight_sum]
  proto idx :=
    let p := fin2Equiv S₁.numSeeds S₂.numSeeds idx
    simPair (S₁.proto p.1) (S₂.proto p.2) comb
  cost := S₁.cost + S₂.cost
  cost_le idx := by
    dsimp only; rw [simPair_cost]
    exact Nat.add_le_add (S₁.cost_le _) (S₂.cost_le _)

/-- Union bound for `simRand_pair`: `errProb (comb ∘ (f₁, f₂)) ≤ errProb f₁ + errProb f₂`. -/
theorem simRand_pair_errProb_le {k : Nat} {X : Fin k → Type} {β₁ β₂ γ : Type}
    [DecidableEq β₁] [DecidableEq β₂] [DecidableEq γ]
    (S₁ : SimRandNOFProtocol k X β₁) (S₂ : SimRandNOFProtocol k X β₂)
    (comb : β₁ → β₂ → γ) (f₁ : NOFDomain k X → β₁) (f₂ : NOFDomain k X → β₂)
    (x : NOFDomain k X) :
    (simRand_pair S₁ S₂ comb).toRandNOFProtocol.errProb (fun y => comb (f₁ y) (f₂ y)) x ≤
      S₁.toRandNOFProtocol.errProb f₁ x + S₂.toRandNOFProtocol.errProb f₂ x := by
  rw [SimRandNOFProtocol.errProb_eq, SimRandNOFProtocol.errProb_eq, SimRandNOFProtocol.errProb_eq]
  change (∑ idx : Fin (S₁.numSeeds * S₂.numSeeds),
      if (simPair (S₁.proto (fin2Equiv S₁.numSeeds S₂.numSeeds idx).1)
            (S₂.proto (fin2Equiv S₁.numSeeds S₂.numSeeds idx).2) comb).eval x = comb (f₁ x) (f₂ x)
      then (0 : ℝ) else S₁.weight (fin2Equiv S₁.numSeeds S₂.numSeeds idx).1 *
        S₂.weight (fin2Equiv S₁.numSeeds S₂.numSeeds idx).2) ≤ _
  rw [Fintype.sum_equiv (fin2Equiv S₁.numSeeds S₂.numSeeds) _ (fun p =>
      if (simPair (S₁.proto p.1) (S₂.proto p.2) comb).eval x = comb (f₁ x) (f₂ x)
      then (0 : ℝ) else S₁.weight p.1 * S₂.weight p.2) (fun _ => rfl), Fintype.sum_prod_type]
  let i₁ (r₁ : Fin S₁.numSeeds) : ℝ := if (S₁.proto r₁).eval x = f₁ x then 0 else 1
  let i₂ (r₂ : Fin S₂.numSeeds) : ℝ := if (S₂.proto r₂).eval x = f₂ x then 0 else 1
  have hpt (r₁ : Fin S₁.numSeeds) (r₂ : Fin S₂.numSeeds) :
      (if (simPair (S₁.proto r₁) (S₂.proto r₂) comb).eval x = comb (f₁ x) (f₂ x)
       then (0 : ℝ) else S₁.weight r₁ * S₂.weight r₂) ≤
      S₁.weight r₁ * S₂.weight r₂ * (i₁ r₁ + i₂ r₂) := by
    rw [simPair_eval]
    have hi1 : 0 ≤ i₁ r₁ := by dsimp only [i₁]; split_ifs <;> norm_num
    have hi2 : 0 ≤ i₂ r₂ := by dsimp only [i₂]; split_ifs <;> norm_num
    by_cases h1 : (S₁.proto r₁).eval x = f₁ x <;> by_cases h2 : (S₂.proto r₂).eval x = f₂ x
    · simp [h1, h2, i₁, i₂]
    · split_ifs with he
      · exact mul_nonneg (mul_nonneg (S₁.weight_nonneg _) (S₂.weight_nonneg _)) (add_nonneg hi1 hi2)
      · exact le_mul_of_one_le_right (mul_nonneg (S₁.weight_nonneg _) (S₂.weight_nonneg _))
          (by simp [i₁, i₂, h1, h2])
    · split_ifs with he
      · exact mul_nonneg (mul_nonneg (S₁.weight_nonneg _) (S₂.weight_nonneg _)) (add_nonneg hi1 hi2)
      · exact le_mul_of_one_le_right (mul_nonneg (S₁.weight_nonneg _) (S₂.weight_nonneg _))
          (by simp [i₁, i₂, h1, h2])
    · split_ifs with he
      · exact mul_nonneg (mul_nonneg (S₁.weight_nonneg _) (S₂.weight_nonneg _)) (add_nonneg hi1 hi2)
      · exact le_mul_of_one_le_right (mul_nonneg (S₁.weight_nonneg _) (S₂.weight_nonneg _))
          (by simp [i₁, i₂, h1, h2])
  refine (Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => hpt r₁ r₂).trans_eq ?_
  have hrow (r₁ : Fin S₁.numSeeds) :
      (∑ r₂ : Fin S₂.numSeeds, S₁.weight r₁ * S₂.weight r₂ * (i₁ r₁ + i₂ r₂)) =
      S₁.weight r₁ * i₁ r₁ + S₁.weight r₁ * ∑ r₂ : Fin S₂.numSeeds, S₂.weight r₂ * i₂ r₂ := by
    have hrw (r₂ : Fin S₂.numSeeds) : S₁.weight r₁ * S₂.weight r₂ * (i₁ r₁ + i₂ r₂) =
        (S₁.weight r₁ * i₁ r₁) * S₂.weight r₂ + S₁.weight r₁ * (S₂.weight r₂ * i₂ r₂) := by ring
    simp_rw [hrw, Finset.sum_add_distrib, ← Finset.mul_sum, S₂.weight_sum, mul_one]
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul, S₁.weight_sum, one_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by dsimp only [i₁, i₂]; split_ifs <;> ring

private theorem fin4_chunk_inj {s : Fin 4 → Nat} (off : Fin 4 → Nat)
    (hoff : ∀ i : Fin 4, off i = ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j < i), s j)
    (hoff_ub : ∀ i (r' : Fin (s i)), off i + r'.val < ∑ j, s j) :
    Function.Injective (fun p : (i : Fin 4) × Fin (s i) =>
      (⟨off p.1 + p.2.val, hoff_ub p.1 p.2⟩ : Fin (∑ j, s j))) := by
  rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
  have hv := congrArg Fin.val heq
  dsimp only at hv
  have hle_lt (a b : Fin 4) (hab : a < b) : off a + s a ≤ off b := by
    rw [hoff a, hoff b]
    have hsub : insert a (Finset.univ.filter fun j : Fin 4 => j < a) ⊆
        Finset.univ.filter fun j : Fin 4 => j < b := fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_trans (Finset.mem_filter.mp hj').2 hab⟩
    have hnot : a ∉ Finset.univ.filter (fun j : Fin 4 => j < a) := by simp
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j < a), s j) + s a
        = ∑ j ∈ insert a (Finset.univ.filter fun j : Fin 4 => j < a), s j := by
            rw [Finset.sum_insert hnot, Nat.add_comm]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j < b), s j :=
            Finset.sum_le_sum_of_subset hsub
  rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
  · have := hle_lt i₁ i₂ h12; have := r₁.isLt; omega
  · congr 1; exact Fin.ext (by omega)
  · have := hle_lt i₂ i₁ h21; have := r₂.isLt; omega

/-- **Theorem 3.5 (`ps17_gip_simultaneous_ub`):**
For every `n, k ≥ 2` with `k ≥ log_2 n` and any target error `ε > 0`, there is a public-coin
simultaneous randomized NOF protocol `S` computing `GIP_{n,k}` with pointwise error at most `ε`
and cost `O_ε(⌈log_2 n / log_2(1 + k / log_2 n)⌉ + 1)`. -/
theorem ps17_gip_simultaneous_ub {n k : Nat} (hn : 2 ≤ n) (hk2 : 2 ≤ k)
    (hk : Real.logb 2 (n : ℝ) ≤ (k : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool,
      (∀ x : NOFDomain k (fun _ => Fin n → Bool), S.toRandNOFProtocol.errProb (gip k n) x ≤ ε) ∧
      (S.cost : ℝ) ≤ (3 ^ gipAmpRounds ε * 48 : ℝ) *
        (Nat.ceil (Real.logb 2 (n : ℝ) / Real.logb 2 (1 + (k : ℝ) / Real.logb 2 (n : ℝ))) + 1 : ℝ) := by
  let t : Nat := gipAmpRounds ε
  let L0 : ℝ := Real.logb 2 (n : ℝ) / Real.logb 2 (1 + (k : ℝ) / Real.logb 2 (n : ℝ))
  have hM_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hM_pos : 0 < Real.logb 2 (n : ℝ) := lt_of_lt_of_le (by norm_num) hM_ge1
  have hlog_ge1 : 1 ≤ Real.logb 2 (1 + (k : ℝ) / Real.logb 2 (n : ℝ)) := by
    have hkm : 1 ≤ (k : ℝ) / Real.logb 2 (n : ℝ) := (one_le_div hM_pos).mpr hk
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (1 + (k : ℝ) / Real.logb 2 (n : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hL0_nn : 0 ≤ L0 := div_nonneg (le_of_lt hM_pos) (by linarith)
  by_cases h3n : 3 * n ≤ 2 ^ k
  · obtain ⟨l, _, h3nl, hl_bd⟩ := gip_case1_l_exists hn h3n
    let S0 := gipGrolmuszProto k n l h3nl
    let S := simRand_amp S0 t
    refine ⟨S, fun x => ?_, ?_⟩
    · refine (simRand_amp_errProb_le S0 (gip k n) x (gipGrolmuszProto_err h3nl x) t).trans ?_
      exact (gipAmpRounds_err_le hε).trans (by linarith)
    · rw [show S.cost = 3 ^ t * S0.cost from simRand_amp_cost S0 t]
      change ((3 ^ t * l : Nat) : ℝ) ≤ _
      push_cast
      have h1 : (3 : ℝ) ^ t * (l : ℝ) ≤ (3 : ℝ) ^ t * (48 * ((Nat.ceil L0 : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hl_bd (by positivity)
      linarith
  · have hlt3n : 2 ^ k < 3 * n := lt_of_not_ge h3n
    by_cases hn4 : n < 4
    · let Sdet := gipSmallCaseDet k n hk2
      let S : SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool :=
        { numSeeds := 1, numSeeds_pos := by decide, weight _ := 1, weight_nonneg _ := by norm_num,
          weight_sum := by simp, proto _ := Sdet, cost := Sdet.simCost, cost_le _ := le_rfl }
      refine ⟨S, fun x => ?_, ?_⟩
      · rw [SimRandNOFProtocol.errProb_eq]; simp [S, Sdet, gipSmallCaseDet_eval]; exact le_of_lt hε
      · have hkn_le : k * n ≤ 9 := by
          have h2k_lt : 2 ^ k < 9 := Nat.lt_of_lt_of_le hlt3n (by omega)
          have hk_le3 : k ≤ 3 := by
            by_contra hk4
            have h16 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k)
            have : 2 ^ 4 = 16 := by decide
            omega
          nlinarith
        have hcost_eq : S.cost = k * n := gipSmallCaseDet_cost k n hk2
        have h3t_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ t := by exact_mod_cast Nat.one_le_pow t 3 (by decide)
        have hceil_ge1 : (1 : ℝ) ≤ (Nat.ceil L0 : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil L0)]
        rw [hcost_eq]
        have h9 : (k : ℝ) * (n : ℝ) ≤ 9 := by exact_mod_cast hkn_le
        have h48 : (9 : ℝ) ≤ 48 * ((Nat.ceil L0 : ℝ) + 1) := by nlinarith
        have hle1 : ((k * n : Nat) : ℝ) ≤ 48 * ((Nat.ceil L0 : ℝ) + 1) := by push_cast; linarith
        exact (hle1.trans (le_mul_of_one_le_left (by positivity) h3t_ge1)).trans_eq (by ring)
    · have hn_ge4 : 4 ≤ n := le_of_not_gt hn4
      have hn_le_2k : n ≤ 2 ^ k := by
        have h : (n : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) :=
          (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hk
        rw [Real.rpow_natCast] at h; exact_mod_cast h
      let q : Nat := n / 4; let r : Nat := n % 4
      let s : Fin 4 → Nat := fun i => q + if i.val < r then 1 else 0
      have hs_sum : ∑ i : Fin 4, s i = n := by
        rw [Fin.sum_univ_four]; dsimp only [s, q, r]
        rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;> simp [h] <;> omega
      have h3s_le : ∀ i : Fin 4, 3 * s i ≤ 2 ^ k := fun i => by
        by_cases hr0 : r = 0
        · have hsiq : s i = q := by simp [s, hr0]
          rw [hsiq]; omega
        · have hsi : s i ≤ q + 1 := by dsimp only [s]; split_ifs <;> omega
          by_cases hq1 : q ≤ 1
          · have hn_gt4 : 4 < n := by omega
            have h2k_ge8 : 8 ≤ 2 ^ k := by
              by_contra hlt8
              have hk_le2 : k ≤ 2 := by
                by_contra hk3; exact hlt8 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k))
              have : 2 ^ k ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) hk_le2
              omega
            omega
          · have : n = 4 * q + r := (Nat.div_add_mod n 4).symm; omega
      have hlog_2k : (k : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
        have h2k_lt : (2 : ℝ) ^ (k : ℝ) < 3 * (n : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hlt3n
        have hk_lt : (k : ℝ) < Real.logb 2 (3 * (n : ℝ)) := by
          rwa [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)]
        have hmul : Real.logb 2 (3 * (n : ℝ)) = Real.logb 2 3 + Real.logb 2 (n : ℝ) :=
          Real.logb_mul (by norm_num) (by positivity)
        have h3_lt : Real.logb 2 3 < 2 := by
          rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]; norm_num
        have hM_ge2 : 2 ≤ Real.logb 2 (n : ℝ) := by
          calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : Nat)) := by rw [Real.logb_pow]; simp
            _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hn_ge4)
        linarith
      have hlog_chunk_ub : Real.logb 2 (1 + (k : ℝ) / Real.logb 2 (n : ℝ)) ≤ 2 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
        have : (k : ℝ) / Real.logb 2 (n : ℝ) ≤ 2 := (div_le_iff₀ hM_pos).mpr hlog_2k
        norm_num at *; linarith
      have hk_le_4L0 : (k : ℝ) ≤ 4 * L0 := by
        dsimp only [L0]; rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hlog_chunk_ub (Nat.cast_nonneg k)]
      let off : Fin 4 → Nat := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j < i), s j
      have hoff_ub (i : Fin 4) (r' : Fin (s i)) : off i + r'.val < n := by
        have hpart : ∑ j : Fin 4, s j = (∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j < i), s j) +
            (s i + ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), s j) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 4 => j < i)]; congr 1
          have hi_mem : i ∈ Finset.univ.filter (fun j : Fin 4 => ¬ j < i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl i⟩
          rw [← Finset.add_sum_erase _ _ hi_mem]; congr 2; ext j
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hne, hge⟩ => lt_of_le_of_ne (not_lt.mp hge) hne.symm,
            fun hij => ⟨ne_of_gt hij, not_lt.mpr (le_of_lt hij)⟩⟩
        have hlt := r'.isLt; dsimp only [off]; omega
      let sliceX (i : Fin 4) (X : NOFDomain k (fun _ => Fin n → Bool)) :
          NOFDomain k (fun _ => Fin (s i) → Bool) := fun j r' => X j ⟨off i + r'.val, hoff_ub i r'⟩
      have hgip_split (X : NOFDomain k (fun _ => Fin n → Bool)) :
          gip k n X = xorFinset (Finset.univ : Finset (Fin 4)) (fun i => gip k (s i) (sliceX i X)) := by
        let fIdx : (i : Fin 4) × Fin (s i) → Fin n := fun p => ⟨off p.1 + p.2.val, hoff_ub p.1 p.2⟩
        have hf_inj : Function.Injective fIdx := by
          have hinj := fin4_chunk_inj off (fun _ => rfl) (fun i r' => by rw [hs_sum]; exact hoff_ub i r')
          intro p₁ p₂ h
          have hv : off p₁.1 + p₁.2.val = off p₂.1 + p₂.2.val := congrArg Fin.val h
          exact hinj (Fin.ext hv)
        have hcard : Fintype.card ((i : Fin 4) × Fin (s i)) = Fintype.card (Fin n) := by
          simp [Fintype.card_sigma, hs_sum]
        let e : (i : Fin 4) × Fin (s i) ≃ Fin n :=
          Equiv.ofBijective fIdx ((Fintype.bijective_iff_injective_and_card fIdx).mpr ⟨hf_inj, hcard⟩)
        apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
            BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
        rw [gip, sgn_xorFinset, sgn_xorFinset]
        have hsgn_i (i : Fin 4) : BPSNOFDiscrepancyAndGIPBounds.sgn (gip k (s i) (sliceX i X)) =
            ∏ r' : Fin (s i), BPSNOFDiscrepancyAndGIPBounds.sgn ((List.finRange k).all fun j => sliceX i X j r') :=
          sgn_xorFinset _ _
        simp_rw [hsgn_i]
        rw [← Fintype.prod_sigma (f := fun p : (i : Fin 4) × Fin (s i) =>
          BPSNOFDiscrepancyAndGIPBounds.sgn ((List.finRange k).all fun j => sliceX p.1 X j p.2))]
        symm; exact Fintype.prod_equiv e _ _ fun _ => rfl
      let chunkPull (i : Fin 4) (S0 : SimNOFProtocol k (fun _ => Fin (s i) → Bool) Bool) :
          SimNOFProtocol k (fun _ => Fin n → Bool) Bool :=
        { msgLen := S0.msgLen
          msg j w := S0.msg j (fun r hr r' => w r hr ⟨off i + r'.val, hoff_ub i r'⟩)
          combine := S0.combine }
      let chunkRand (i : Fin 4) : SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool :=
        let base := simRand_amp (gipGrolmuszProto k (s i) k (by rw [binomLe_self]; exact h3s_le i)) t
        { numSeeds := base.numSeeds, numSeeds_pos := base.numSeeds_pos, weight := base.weight,
          weight_nonneg := base.weight_nonneg, weight_sum := base.weight_sum,
          proto idx := chunkPull i (base.proto idx), cost := base.cost, cost_le idx := base.cost_le idx }
      have hchunk_err (i : Fin 4) (X : NOFDomain k (fun _ => Fin n → Bool)) :
          (chunkRand i).toRandNOFProtocol.errProb (fun Y => gip k (s i) (sliceX i Y)) X ≤ ε / 4 := by
        let base := simRand_amp (gipGrolmuszProto k (s i) k (by rw [binomLe_self]; exact h3s_le i)) t
        have heq : (chunkRand i).toRandNOFProtocol.errProb (fun Y => gip k (s i) (sliceX i Y)) X =
            base.toRandNOFProtocol.errProb (gip k (s i)) (sliceX i X) := by
          rw [SimRandNOFProtocol.errProb_eq, SimRandNOFProtocol.errProb_eq]; rfl
        rw [heq]
        exact (simRand_amp_errProb_le _ (gip k (s i)) (sliceX i X)
          (gipGrolmuszProto_err (by rw [binomLe_self]; exact h3s_le i) (sliceX i X)) t).trans (gipAmpRounds_err_le hε)
      let S01 := simRand_pair (chunkRand 0) (chunkRand 1) Bool.xor
      let S23 := simRand_pair (chunkRand 2) (chunkRand 3) Bool.xor
      let S := simRand_pair S01 S23 Bool.xor
      have hxor4 (b₀ b₁ b₂ b₃ : Bool) :
          xor (xor b₀ b₁) (xor b₂ b₃) = xorFinset (Finset.univ : Finset (Fin 4)) ![b₀, b₁, b₂, b₃] := by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
      refine ⟨S, fun X => ?_, ?_⟩
      · have hfn : (fun Y => Bool.xor (Bool.xor (gip k (s 0) (sliceX 0 Y)) (gip k (s 1) (sliceX 1 Y)))
            (Bool.xor (gip k (s 2) (sliceX 2 Y)) (gip k (s 3) (sliceX 3 Y)))) = gip k n := by
          funext Y
          have heq : (fun i : Fin 4 => gip k (s i) (sliceX i Y)) =
              ![gip k (s 0) (sliceX 0 Y), gip k (s 1) (sliceX 1 Y),
                gip k (s 2) (sliceX 2 Y), gip k (s 3) (sliceX 3 Y)] :=
            funext fun i => by fin_cases i <;> rfl
          rw [hgip_split Y, heq, ← hxor4]
        rw [← hfn]
        have htop := simRand_pair_errProb_le S01 S23 Bool.xor
          (fun Y => Bool.xor (gip k (s 0) (sliceX 0 Y)) (gip k (s 1) (sliceX 1 Y)))
          (fun Y => Bool.xor (gip k (s 2) (sliceX 2 Y)) (gip k (s 3) (sliceX 3 Y))) X
        have h01 := simRand_pair_errProb_le (chunkRand 0) (chunkRand 1) Bool.xor
          (fun Y => gip k (s 0) (sliceX 0 Y)) (fun Y => gip k (s 1) (sliceX 1 Y)) X
        have h23 := simRand_pair_errProb_le (chunkRand 2) (chunkRand 3) Bool.xor
          (fun Y => gip k (s 2) (sliceX 2 Y)) (fun Y => gip k (s 3) (sliceX 3 Y)) X
        linarith [hchunk_err 0 X, hchunk_err 1 X, hchunk_err 2 X, hchunk_err 3 X]
      · have hc (i : Fin 4) : (chunkRand i).cost = 3 ^ t * k := simRand_amp_cost _ t
        have hScost : S.cost = 4 * (3 ^ t * k) := by
          dsimp only [S, S01, S23, simRand_pair]; rw [hc 0, hc 1, hc 2, hc 3]; ring
        rw [hScost]; change ((4 * (3 ^ t * k) : Nat) : ℝ) ≤ ((3 : ℝ) ^ t * 48) * ((Nat.ceil L0 : ℝ) + 1)
        push_cast
        have h1 : (4 : ℝ) * (k : ℝ) ≤ 16 * ((Nat.ceil L0 : ℝ) + 1) := by
          have : L0 ≤ (Nat.ceil L0 : ℝ) := Nat.le_ceil L0; linarith
        have h2 : (4 : ℝ) * ((3 : ℝ) ^ t * (k : ℝ)) = (3 : ℝ) ^ t * (4 * (k : ℝ)) := by ring
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (3 : ℝ) ^ t)
        have h16_48 : (3 : ℝ) ^ t * (16 * ((Nat.ceil L0 : ℝ) + 1)) ≤
            ((3 : ℝ) ^ t * 48) * ((Nat.ceil L0 : ℝ) + 1) := by
          have hnn : 0 ≤ (3 : ℝ) ^ t * ((Nat.ceil L0 : ℝ) + 1) := by positivity
          linarith
        rw [h2]; exact h3.trans h16_48

end PNP.PS17CylinderAndGIPCore
