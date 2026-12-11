/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.KPW21CleanProtocolDisjointnessCore
import PNP.CopyLemmaAndZhangYeungCore

/-!
# Multiparty `MostlyDISJ` Direct-Sum Information Complexity (`KPW '21`, Prop 7, Thms 10, 18, 1)

This module formalizes the complete self-contained information-theoretic lower-bound engine of
Akshay Kamath, Eric Price, and David P. Woodruff, *A Simple Proof of a New Set Disjointness with
Applications to Data Streams*, CCC 2021 (`https://doi.org/10.4230/LIPIcs.CCC.2021.37`) and
`arXiv:2105.11338v1` (`https://doi.org/10.48550/arXiv.2105.11338`):

1. **Conditional Information Cost `cCost` & `R_δ ≥ CIC` (`Proposition 7`, Section 1):**
   - Defines conditional information cost `cCost η P = I(X; Π | D, R_pub)` for clocked `Type 0`
     public-coin multiparty NIH blackboard protocols `PubCoinProtocol k α`, proves
     `cCost η P ≤ (P.C : ℝ)` (`kpw21_prop7_cCost_le_comm`) and `R_δ ≥ CIC` (`kpw21_prop7_comm_ge_cic`).
2. **Inlined Collapsing-Distribution Direct Sum (`Theorem 10`, Section 2):**
   - Bridges `ProbDist` to `CopyLemmaAndZhangYeungCore` (`HypergraphEntropy.FinDist`), deriving
     coordinate superadditivity `I(A; Y) + I(B; Y) ≤ I((A, B); Y)` directly from
     `CopyLemmaAndZhangYeungCore.shannonEntropy_strong_subadd` and `shannonEntropy_prodDist`
     (`mutualInfo2_prod_ge_add_via_strong_subadd`, `mutualInfo2_prodSeq_ge_sum_via_strong_subadd`)
     with zero external black-boxes.
   - Constructs the `j`-th coordinate embedded protocol `embedCoordProto` for any `g`-decomposable
     function `f` with primitive `h` and collapsing product-conditional distribution `ζ^n`, proving
     `∑ j, cCost ζ (embedCoordProto P ζ j) ≤ cCost (ζ^n) P` (`kpw21_theorem10_direct_sum`) and
     instantiating directly to `MostlyDISJ_{n, l, k}` (`kpw21_eq2_mostlydisj_direct_sum`).
3. **Tightened `4×` JS/Pinsker Single-Bit Lower Bound (`Lemma 17`, Section 3):**
   - Refutes the published Jeffreys-divergence typo (`Def 4`) on disjoint-support Dirac laws where
     true base-2 Jensen–Shannon `jsDiv2` equals `1` (`kpw21_e1_jeffreys_vs_js_counterexample`).
   - Anchors directly to `BassilySmithShuffleSeparationCore.pinsker_tv_sq_le_realKL` and
     `Dinur23HellingerAndMissingElementCore.mutualInfo2_eq_realKL_div` to prove
     `(1 / 2) * d_TV(P, Q)^2 ≤ (1 / (2 * ln 2)) * d_TV(P, Q)^2 ≤ D_{JS, 2}(P, Q)`
     (`half_tvDist_sq_le_jsDiv2`), yielding `cCost_{μ₀}(P) ≥ (1 - c)^2 / 8`
     (`kpw21_lemma17_single_bit_cCost_lb`) — `4×` tighter than the published `(1 - c)^2 / 32`.
4. **High-Probability `Theorem 18` & Repaired `(4δ(1-δ))^{r/2}` Amplification `Theorem 1` (Section 4):**
   - Combines `Prop 7`, `Thm 10`, and `Lemma 17` to prove `P.C ≥ ((1 - c)^2 / 8) * n` whenever
     `2 * δ ≤ (1 / 2) * exp(-k / γ_c)` (`kpw21_theorem18_high_prob_mostlydisj_lb`).
   - Explicitly refutes the published `(4δ)^{r/2}` amplification bound at `δ = 1 / 3`
     (`kpw21_e5_four_delta_divergence_counterexample`), proves the sharp repaired binomial majority
     tail bounds `δ * (4δ(1-δ))^m` and `(4δ(1-δ))^{r/2}` (`binomial_majority_tail_le_odd`,
     `binomial_majority_tail_le_rpow`), builds the `r`-fold majority protocol `amplifyProtocol`,
     and proves `Theorem 1` for all `0 < δ < 1/2` (`kpw21_theorem1_mostlydisj_lb`), the sharp
     `δ ≤ 1/3` `min(n, n * log(1/δ) / k)` form via `2^30 < 3^19`, and deterministic `δ = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KPW21MostlyDisjDirectSumCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.BassilySmithShuffleSeparationCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.KPW21CleanProtocolDisjointnessCore

/-! ## Section 1: Conditional Information Cost `cCost` & `Proposition 7` -/

section Prop7ConditionalInfoCost

/-- Promise-correctness of a public-coin protocol `P : PubCoinProtocol k α` for `f` on valid
inputs `dom` with worst-case error at most `δ`. -/
def SolvesPromise {k : Nat} {α : Type*} (P : PubCoinProtocol k α)
    (dom : (Fin k → α) → Prop) (f : (Fin k → α) → Bool) (δ : ℝ) : Prop :=
  ∀ x : Fin k → α, dom x →
    1 - δ ≤ probEvent (evalOutDist P x) (fun b => b = f x)

/-- Joint distribution on `(((Fin k → α) × (Fin prot.C → Bool)) × D)` induced by `(X, d) ∼ η`
and transcript `τ ∼ prot.transcriptDist X`. -/
noncomputable def protoCondJoint {k : Nat} {α D : Type*} [Fintype α] [Fintype D]
    (prot : PrivCoinProtocol k α) (η : ProbDist ((Fin k → α) × D)) :
    ProbDist (((Fin k → α) × (Fin prot.C → Bool)) × D) where
  p xτd := η.p (xτd.1.1, xτd.2) * (prot.transcriptDist xτd.1.1).p xτd.1.2
  nonneg xτd := mul_nonneg (η.nonneg _) ((prot.transcriptDist _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin k → α,
        (∑ τ : Fin prot.C → Bool, ∑ d : D, η.p (x, d) * (prot.transcriptDist x).p τ) =
        ∑ d : D, η.p (x, d) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, (prot.transcriptDist x).sum_one, mul_one]
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type]
    exact η.sum_one

/-- Conditional information cost `cCost η P = I(X; Π | D, R_pub)` of a public-coin protocol
`P : PubCoinProtocol k α` with respect to input-conditioning distribution `η`. -/
noncomputable def cCost {k : Nat} {α D : Type*} [Fintype α] [Nonempty α] [Fintype D]
    (η : ProbDist ((Fin k → α) × D)) (P : PubCoinProtocol k α) : ℝ :=
  ∑ r : P.PubCoin, P.pubDist.p r * condMutualInfo2 (protoCondJoint (P.fixPub r).prot η)

/-- `cCost η P` is nonnegative. -/
theorem cCost_nonneg {k : Nat} {α D : Type*} [Fintype α] [Nonempty α] [Fintype D]
    (η : ProbDist ((Fin k → α) × D)) (P : PubCoinProtocol k α) :
    0 ≤ cCost η P :=
  Finset.sum_nonneg fun r _ =>
    mul_nonneg (P.pubDist.nonneg r) (condMutualInfo2_nonneg _)

/-- **`Proposition 7` (Communication Upper-Bounds Conditional Information Cost):**
For every public-coin protocol `P : PubCoinProtocol k α` and every distribution `η` over
`(Fin k → α) × D`, `cCost η P ≤ (P.C : ℝ)`. -/
theorem kpw21_prop7_cCost_le_comm {k : Nat} {α D : Type*} [Fintype α] [Nonempty α] [Fintype D]
    (η : ProbDist ((Fin k → α) × D)) (P : PubCoinProtocol k α) :
    cCost η P ≤ (P.C : ℝ) := by
  unfold cCost
  calc ∑ r : P.PubCoin, P.pubDist.p r * condMutualInfo2 (protoCondJoint (P.fixPub r).prot η)
      ≤ ∑ r : P.PubCoin, P.pubDist.p r * (P.C : ℝ) := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (P.pubDist.nonneg r)
        unfold condMutualInfo2
        calc ∑ d : D, (sndMarginal (protoCondJoint (P.fixPub r).prot η)).p d *
                mutualInfo2 (condFst (protoCondJoint (P.fixPub r).prot η) d)
            ≤ ∑ d : D, (sndMarginal (protoCondJoint (P.fixPub r).prot η)).p d * (P.C : ℝ) := by
              refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_
                ((sndMarginal _).nonneg d)
              exact (mutualInfo2_le_entropy2_snd _).trans (entropy2_bits_le _)
          _ = (P.C : ℝ) := by rw [← Finset.sum_mul, (sndMarginal _).sum_one, one_mul]
    _ = (P.C : ℝ) := by rw [← Finset.sum_mul, P.pubDist.sum_one, one_mul]

/-- **`Proposition 7` (`R_δ(f) ≥ CIC_{η, δ}(f)`):**
Any lower bound `B ≤ cCost η P` across all `δ`-error protocols for `(dom, f)` immediately lower
bounds their communication cost `B ≤ P.C`. -/
theorem kpw21_prop7_comm_ge_cic {k : Nat} {α D : Type*} [Fintype α] [Nonempty α] [Fintype D]
    (η : ProbDist ((Fin k → α) × D)) (dom : (Fin k → α) → Prop) (f : (Fin k → α) → Bool)
    {δ B : ℝ}
    (hCIC : ∀ P : PubCoinProtocol k α, SolvesPromise P dom f δ → B ≤ cCost η P)
    (P : PubCoinProtocol k α) (hP : SolvesPromise P dom f δ) :
    B ≤ (P.C : ℝ) :=
  (hCIC P hP).trans (kpw21_prop7_cCost_le_comm η P)

end Prop7ConditionalInfoCost

/-! ## Section 2: Inlined Direct Sum (`Theorem 10` via `shannonEntropy_strong_subadd`) -/

section DirectSumTheorem10

/-- Convert `ProbDist Ω` to `HypergraphEntropy.FinDist Ω`. -/
def probDistToFinDist {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) :
    PNP.HypergraphEntropy.FinDist Ω where
  prob := P.p
  nonneg := P.nonneg
  sum_one := P.sum_one

/-- `entropy2 P` coincides definitionally with `HypergraphEntropy.shannonEntropy`. -/
theorem entropy2_eq_shannonEntropy {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) :
    entropy2 P = PNP.HypergraphEntropy.shannonEntropy (probDistToFinDist P) := rfl

-- Helper: `mutualInfo2 J = H(A) + H(B) - H(A, B)` in base 2.
private theorem mutualInfo2_eq_entropy2_add_sub {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) :
    mutualInfo2 J = entropy2 (fstMarginal J) + entropy2 (sndMarginal J) - entropy2 J := by
  unfold mutualInfo2 entropy2
  rw [Fintype.sum_prod_type]
  have hfst : ∑ a : α, -((fstMarginal J).p a * Real.logb 2 ((fstMarginal J).p a)) =
      ∑ a : α, ∑ b : β, -(J.p (a, b) * Real.logb 2 ((fstMarginal J).p a)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; rfl
  have hsnd : ∑ b : β, -((sndMarginal J).p b * Real.logb 2 ((sndMarginal J).p b)) =
      ∑ a : α, ∑ b : β, -(J.p (a, b) * Real.logb 2 ((sndMarginal J).p b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; rfl
  rw [hfst, hsnd, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases (J.nonneg (a, b)).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have ha : 0 < (fstMarginal J).p a := lt_of_lt_of_le hpos (le_fstMarginal J a b)
    have hb : 0 < (sndMarginal J).p b := lt_of_lt_of_le hpos (le_sndMarginal J a b)
    rw [Real.logb_div hpos.ne' (mul_pos ha hb).ne', Real.logb_mul ha.ne' hb.ne']
    ring

/-- **10-Line Direct-Sum Superadditivity via `CopyLemmaAndZhangYeungCore.shannonEntropy_strong_subadd`:**
For independent `(A, B) ∼ D₁ ⊗ D₂` and any channel `K : α × β → ProbDist γ`,
`I(A; C) + I(B; C) ≤ I((A, B); C)` follows directly from `shannonEntropy_prodDist` and
`shannonEntropy_strong_subadd` applied to `(C, A, B)`. -/
theorem mutualInfo2_prod_ge_add_via_strong_subadd {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    (D₁ : ProbDist α) (D₂ : ProbDist β) (K : α × β → ProbDist γ) :
    let J := jointProbDist (prodProbDist D₁ D₂) K
    mutualInfo2 (marg13 J) + mutualInfo2 (marg23 J) ≤ mutualInfo2 J := by
  intro J
  -- Reassociate `(A, B, C)` into `P : FinDist (γ × α × β)` so `shannonEntropy_strong_subadd` fires.
  let P : PNP.HypergraphEntropy.FinDist (γ × α × β) :=
    { prob := fun cab => J.p ((cab.2.1, cab.2.2), cab.1)
      nonneg := fun cab => J.nonneg _
      sum_one := by
        let e : (γ × α × β) ≃ ((α × β) × γ) :=
          { toFun := fun cab => ((cab.2.1, cab.2.2), cab.1)
            invFun := fun abc => (abc.2, abc.1.1, abc.1.2)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        rw [Fintype.sum_equiv e (fun cab => J.p ((cab.2.1, cab.2.2), cab.1)) J.p (fun _ => rfl)]
        exact J.sum_one }
  have hssa := PNP.CopyLemmaAndZhangYeungCore.shannonEntropy_strong_subadd P
  have hprod := PNP.CopyLemmaAndZhangYeungCore.shannonEntropy_prodDist
    (probDistToFinDist D₁) (probDistToFinDist D₂)
  -- Match each entropy term in `hssa` and `hprod` with `entropy2`.
  have hHP : PNP.HypergraphEntropy.shannonEntropy P = entropy2 J := by
    let e : (γ × α × β) ≃ ((α × β) × γ) :=
      { toFun := fun cab => ((cab.2.1, cab.2.2), cab.1)
        invFun := fun abc => (abc.2, abc.1.1, abc.1.2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    unfold PNP.HypergraphEntropy.shannonEntropy entropy2
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hHC : PNP.HypergraphEntropy.shannonEntropy (PNP.CopyLemmaAndZhangYeungCore.margADist P) =
      entropy2 (sndMarginal J) := by
    unfold PNP.HypergraphEntropy.shannonEntropy entropy2
    refine Finset.sum_congr rfl fun c _ => ?_
    have hp : (PNP.CopyLemmaAndZhangYeungCore.margADist P).prob c = (sndMarginal J).p c := by
      unfold PNP.CopyLemmaAndZhangYeungCore.margADist sndMarginal; rfl
    rw [hp]
  have hHCA : PNP.HypergraphEntropy.shannonEntropy (PNP.CopyLemmaAndZhangYeungCore.margABDist P) =
      entropy2 (marg13 J) := by
    let e : (γ × α) ≃ (α × γ) := Equiv.prodComm γ α
    unfold PNP.HypergraphEntropy.shannonEntropy entropy2
    exact Fintype.sum_equiv e _ _ fun ⟨c, a⟩ => by
      have hp : (PNP.CopyLemmaAndZhangYeungCore.margABDist P).prob (c, a) = (marg13 J).p (a, c) := rfl
      rw [hp]; rfl
  have hHCB : PNP.HypergraphEntropy.shannonEntropy (PNP.CopyLemmaAndZhangYeungCore.margACDist P) =
      entropy2 (marg23 J) := by
    let e : (γ × β) ≃ (β × γ) := Equiv.prodComm γ β
    unfold PNP.HypergraphEntropy.shannonEntropy entropy2
    exact Fintype.sum_equiv e _ _ fun ⟨c, b⟩ => by
      have hp : (PNP.CopyLemmaAndZhangYeungCore.margACDist P).prob (c, b) = (marg23 J).p (b, c) := rfl
      rw [hp]; rfl
  have hHAB : entropy2 (fstMarginal J) = entropy2 D₁ + entropy2 D₂ := by
    have hfst : fstMarginal J = prodProbDist D₁ D₂ := fstMarginal_jointProbDist _ _
    rw [hfst, entropy2_eq_shannonEntropy, entropy2_eq_shannonEntropy, entropy2_eq_shannonEntropy]
    exact hprod
  have hm13_fst : fstMarginal (marg13 J) = D₁ := by
    ext a
    unfold fstMarginal marg13 J jointProbDist prodProbDist; dsimp only
    rw [Finset.sum_comm]
    have h1 : ∀ b : β, (∑ c : γ, D₁.p a * D₂.p b * (K (a, b)).p c) = D₁.p a * D₂.p b := fun b => by
      rw [← Finset.mul_sum, (K (a, b)).sum_one, mul_one]
    simp_rw [h1, ← Finset.mul_sum, D₂.sum_one, mul_one]
  have hm23_fst : fstMarginal (marg23 J) = D₂ := by
    ext b
    unfold fstMarginal marg23 J jointProbDist prodProbDist; dsimp only
    rw [Finset.sum_comm]
    have h1 : ∀ a : α, (∑ c : γ, D₁.p a * D₂.p b * (K (a, b)).p c) = D₁.p a * D₂.p b := fun a => by
      rw [← Finset.mul_sum, (K (a, b)).sum_one, mul_one]
    simp_rw [h1, ← Finset.sum_mul, D₁.sum_one, one_mul]
  have hm13_snd : sndMarginal (marg13 J) = sndMarginal J := by
    ext c; unfold sndMarginal marg13; dsimp only; symm; exact Fintype.sum_prod_type (fun ab => J.p (ab, c))
  have hm23_snd : sndMarginal (marg23 J) = sndMarginal J := by
    ext c; unfold sndMarginal marg23; dsimp only; rw [Finset.sum_comm]; symm
    exact Fintype.sum_prod_type (fun ab => J.p (ab, c))
  rw [mutualInfo2_eq_entropy2_add_sub (marg13 J), mutualInfo2_eq_entropy2_add_sub (marg23 J),
    mutualInfo2_eq_entropy2_add_sub J, hm13_fst, hm23_fst, hm13_snd, hm23_snd, hHAB]
  linarith

/-- Independent finite product distribution over an arbitrary finite index type `ι`. -/
noncomputable def piProbDistGen {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → Type*) [∀ i, Fintype (β i)]
    (Ds : ∀ i, ProbDist (β i)) : ProbDist (∀ i, β i) where
  p f := ∏ i : ι, (Ds i).p (f i)
  nonneg f := Finset.prod_nonneg fun i _ => (Ds i).nonneg (f i)
  sum_one := by
    classical
    rw [← Fintype.prod_sum (fun i a => (Ds i).p a)]
    exact Finset.prod_eq_one fun i _ => (Ds i).sum_one

/-- Product-conditional single-coordinate distribution `ζ` over `(Fin k → α) × D` where
conditioned on each `d : D`, players' inputs are drawn independently from `partyDist d i`. -/
structure ProdCondDist (k : Nat) (α D : Type) [Fintype α] [Fintype D] where
  -- Marginal distribution on the conditioning variable `D`.
  dDist : ProbDist D
  -- Conditional marginal distribution for player `i` given `d : D`.
  partyDist : D → Fin k → ProbDist α

/-- Conditional input distribution `(ζ | D = d)` on `Fin k → α`. -/
noncomputable def ProdCondDist.condDist {k : Nat} {α D : Type} [Fintype α] [Fintype D]
    (ζ : ProdCondDist k α D) (d : D) : ProbDist (Fin k → α) :=
  piProbDist (fun _ => α) (ζ.partyDist d)

/-- Joint distribution `ζ` on `(Fin k → α) × D`. -/
noncomputable def ProdCondDist.jointDist {k : Nat} {α D : Type} [Fintype α] [Fintype D]
    (ζ : ProdCondDist k α D) : ProbDist ((Fin k → α) × D) where
  p yd := ζ.dDist.p yd.2 * (ζ.condDist yd.2).p yd.1
  nonneg yd := mul_nonneg (ζ.dDist.nonneg yd.2) ((ζ.condDist yd.2).nonneg yd.1)
  sum_one := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ d : D, ∑ y : Fin k → α, ζ.dDist.p d * (ζ.condDist d).p y = ζ.dDist.p d :=
      fun d => by rw [← Finset.mul_sum, (ζ.condDist d).sum_one, mul_one]
    simp_rw [h1]; exact ζ.dDist.sum_one

/-- `n`-fold i.i.d. product distribution `η = ζ^n` on `(Fin k → Fin n → α) × (Fin n → D)`. -/
noncomputable def ProdCondDist.powerDist {k n : Nat} {α D : Type} [Fintype α] [Fintype D]
    (ζ : ProdCondDist k α D) : ProbDist ((Fin k → Fin n → α) × (Fin n → D)) where
  p xd := (prodSeqProbDist D n (fun _ => ζ.dDist)).p xd.2 *
    (prodSeqProbDist (Fin k → α) n (fun ℓ => ζ.condDist (xd.2 ℓ))).p (fun ℓ i => xd.1 i ℓ)
  nonneg xd := mul_nonneg ((prodSeqProbDist D n _).nonneg _)
    ((prodSeqProbDist (Fin k → α) n _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ d : Fin n → D,
        ∑ x : Fin k → Fin n → α,
          (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
            (prodSeqProbDist (Fin k → α) n (fun ℓ => ζ.condDist (d ℓ))).p (fun ℓ i => x i ℓ) =
        (prodSeqProbDist D n (fun _ => ζ.dDist)).p d := by
      intro d
      rw [← Finset.mul_sum]
      let e : (Fin k → Fin n → α) ≃ (Fin n → Fin k → α) :=
        { toFun := fun x ℓ i => x i ℓ
          invFun := fun col i ℓ => col ℓ i
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e
        (fun x => (prodSeqProbDist (Fin k → α) n (fun ℓ => ζ.condDist (d ℓ))).p (fun ℓ i => x i ℓ))
        (prodSeqProbDist (Fin k → α) n (fun ℓ => ζ.condDist (d ℓ))).p
        (fun _ => rfl), (prodSeqProbDist _ _ _).sum_one, mul_one]
    simp_rw [h1]; exact (prodSeqProbDist D n _).sum_one

/-- **`Definition 9` (Collapsing Distribution):**
`ζ^n` is collapsing for `(domN, f)` with respect to `(dom1, h)` if replacing any single coordinate
`j : Fin n` of any `η`-supported input `X` by any valid `y` (`dom1 y`) stays in `domN` and
evaluates `f` to `h y`. -/
def IsCollapsing {k n : Nat} {α D : Type} [Fintype α] [Fintype D]
    (ζ : ProdCondDist k α D)
    (dom1 : (Fin k → α) → Prop) (h : (Fin k → α) → Bool)
    (domN : (Fin k → Fin n → α) → Prop) (f : (Fin k → Fin n → α) → Bool) : Prop :=
  ∀ (j : Fin n) (d : Fin n → D) (X : Fin k → Fin n → α) (y : Fin k → α),
    (∀ ℓ : Fin n, ℓ ≠ j → 0 < ζ.dDist.p (d ℓ) ∧ 0 < (ζ.condDist (d ℓ)).p (fun i => X i ℓ)) →
    dom1 y →
    let X' : Fin k → Fin n → α := fun i ℓ => if ℓ = j then y i else X i ℓ
    domN X' ∧ f X' = h y

/-- Embed a single-coordinate input `a : α` at coordinate `j` and draw all other coordinates
`ℓ ≠ j` from player `i`'s private lookup table `tbl : Fin n → D → α` at `d : Fin n → D`. -/
def liftPlayerInput {n : Nat} {α D : Type} (j : Fin n) (d : Fin n → D)
    (a : α) (tbl : Fin n → D → α) : Fin n → α :=
  fun ℓ => if ℓ = j then a else tbl ℓ (d ℓ)

/-- **`Theorem 10` Embedded 1-Coordinate Protocol (`embedCoordProto P ζ j`):**
Given a `k`-player `n`-coordinate protocol `P : PubCoinProtocol k (Fin n → α)` and a
product-conditional distribution `ζ`, embeds coordinate `j : Fin n` by placing `(r_pub, d)` in
public randomness and per-player independent lookup tables `Fin n → D → α` in private coins. -/
noncomputable def embedCoordProto {k n : Nat} {α D : Type}
    [Fintype α] [Nonempty α] [Fintype D] [DecidableEq D] [Nonempty D]
    (P : PubCoinProtocol k (Fin n → α)) (ζ : ProdCondDist k α D) (j : Fin n) :
    PubCoinProtocol k α where
  C := P.C
  PubCoin := P.PubCoin × (Fin n → D)
  pubDist := prodProbDist P.pubDist (prodSeqProbDist D n (fun _ => ζ.dDist))
  PrivCoin i := P.PrivCoin i × (Fin n → D → α)
  coinDist i := prodProbDist (P.coinDist i)
    (piProbDistGen (fun _ : Fin n => D → α)
      (fun _ => piProbDistGen (fun _ : D => α) (fun d => ζ.partyDist d i)))
  owner := P.owner
  step := fun rd t a priv prev =>
    P.step rd.1 t (liftPlayerInput j rd.2 a priv.2) priv.1 prev
  out := fun rd τ => P.out rd.1 τ

-- Distribution on `Fin n → Fin k → α` placing `y` at coordinate `j` and `ζ.condDist (d ℓ)` off `j`.
private noncomputable def padColSeqDist {k n : Nat} {α D : Type}
    [Fintype α] [DecidableEq α] [Fintype D]
    (ζ : ProdCondDist k α D) (j : Fin n) (d : Fin n → D) (y : Fin k → α) :
    ProbDist (Fin n → Fin k → α) :=
  prodSeqProbDist (Fin k → α) n
    (fun ℓ => if ℓ = j then diracProbDist y else ζ.condDist (d ℓ))

-- Helper: point mass of `condFst J b` when `(sndMarginal J).p b > 0` (avoids `ProbDist.mk` motive issues).
private theorem condFst_p_of_pos {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (J : ProbDist (α × β)) (b : β) (hpos : 0 < (sndMarginal J).p b) (a : α) :
    (condFst J b).p a = J.p (a, b) / (sndMarginal J).p b := by
  unfold condFst; dsimp only
  split_ifs
  rfl

-- Helper: swapping two `Fintype` instances in a sum via `Subsingleton.elim` (avoids `whnf` blowup).
private theorem fintype_sum_eq {α : Type*} (i₁ i₂ : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α i₁) f = @Finset.sum α ℝ _ (@Finset.univ α i₂) f := by
  cases Subsingleton.elim i₁ i₂; rfl

-- Helper: 1-level `Fintype.prod_sum` without unfolding the codomain `β`.
private theorem sum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : Type*} [Fintype β] (F : ι → β → ℝ) :
    (∑ f : ι → β, ∏ i : ι, F i (f i)) = ∏ i : ι, ∑ x : β, F i x :=
  (Fintype.prod_sum F).symm

-- Helper: pushing the independent lookup tables `(tbl_i)` to the `n`-column matrix gives `padColSeqDist`.
private theorem mapProbDist_liftPlayerInput {k n : Nat} {α D : Type}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype D] [DecidableEq D]
    (ζ : ProdCondDist k α D) (j : Fin n) (d : Fin n → D) (y : Fin k → α) :
    let tblDist : ∀ _ : Fin k, ProbDist (Fin n → D → α) := fun i =>
      piProbDistGen (fun _ : Fin n => D → α)
        (fun _ => piProbDistGen (fun _ : D => α) (fun d' => ζ.partyDist d' i))
    mapProbDist (fun tbls : Fin k → Fin n → D → α =>
        fun ℓ i => liftPlayerInput j d (y i) (tbls i) ℓ)
      (piProbDist (fun _ => Fin n → D → α) tblDist) =
      padColSeqDist ζ j d y := by
  intro tblDist
  ext col
  unfold mapProbDist piProbDist padColSeqDist
  dsimp only
  rw [prodSeqProbDist_p_eq]
  -- Factor the indicator `(fun ℓ i => liftPlayerInput j d (y i) (tbls i) ℓ) = col` over `(i, ℓ, d')`.
  by_cases hcolj : col j = y
  · have hind : ∀ tbls : Fin k → Fin n → D → α,
        (if (fun ℓ i => liftPlayerInput j d (y i) (tbls i) ℓ) = col then
          ∏ i : Fin k, (tblDist i).p (tbls i) else 0) =
        ∏ i : Fin k, ∏ ℓ : Fin n, ∏ d' : D,
          (if ℓ ≠ j ∧ d' = d ℓ then (if tbls i ℓ d' = col ℓ i then (ζ.partyDist d' i).p (tbls i ℓ d') else 0)
           else (ζ.partyDist d' i).p (tbls i ℓ d')) := by
      intro tbls
      have hiff : (fun ℓ i => liftPlayerInput j d (y i) (tbls i) ℓ) = col ↔
          ∀ i : Fin k, ∀ ℓ : Fin n, ∀ d' : D, ℓ ≠ j ∧ d' = d ℓ → tbls i ℓ d' = col ℓ i := by
        constructor
        · intro heq i ℓ d' ⟨hne, hd'⟩
          subst hd'
          have h := congrFun (congrFun heq ℓ) i
          simpa [liftPlayerInput, hne] using h
        · intro hall; funext ℓ i
          by_cases hlj : ℓ = j
          · subst hlj; simp [liftPlayerInput, hcolj]
          · simp only [liftPlayerInput, hlj, ↓reduceIte]; exact hall i ℓ (d ℓ) ⟨hlj, rfl⟩
      by_cases hok : ∀ i : Fin k, ∀ ℓ : Fin n, ∀ d' : D, ℓ ≠ j ∧ d' = d ℓ → tbls i ℓ d' = col ℓ i
      · have heq : (fun ℓ i => liftPlayerInput j d (y i) (tbls i) ℓ) = col := hiff.mpr hok
        simp only [heq, ↓reduceIte, tblDist, piProbDistGen]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun ℓ _ =>
          Finset.prod_congr rfl fun d' _ => ?_
        split_ifs with hc1 hc2
        · rfl
        · exfalso; exact hc2 (hok i ℓ d' hc1)
        · rfl
      · have hne : (fun ℓ i => liftPlayerInput j d (y i) (tbls i) ℓ) ≠ col := fun h => hok (hiff.mp h)
        simp only [hne, ↓reduceIte]
        push Not at hok
        rcases hok with ⟨i₀, ℓ₀, d₀, ⟨hlne, hd0⟩, hbad⟩
        subst hd0
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ (d ℓ₀)) ?_
        simp [hlne, hbad]
    simp_rw [hind]
    -- Push the sum over `tbls` inside the three nested products via 1-level `sum_pi_prod`.
    let F1 : Fin k → (Fin n → D → α) → ℝ := fun i tbl =>
      ∏ ℓ : Fin n, ∏ d' : D,
        if ℓ ≠ j ∧ d' = d ℓ then
          (if tbl ℓ d' = col ℓ i then (ζ.partyDist d' i).p (tbl ℓ d') else 0)
        else (ζ.partyDist d' i).p (tbl ℓ d')
    have hstep1 : (∑ tbls : Fin k → Fin n → D → α, ∏ i : Fin k, F1 i (tbls i)) =
        ∏ i : Fin k, ∑ tbl : Fin n → D → α, F1 i tbl := by
      rw [fintype_sum_eq _ inferInstance]
      exact sum_pi_prod (ι := Fin k) (β := Fin n → D → α) F1
    change (∑ tbls : Fin k → Fin n → D → α, ∏ i : Fin k, F1 i (tbls i)) = _
    rw [fintype_sum_eq _ inferInstance, hstep1]
    have hstep2 : ∀ i : Fin k,
        (∑ tbl : Fin n → D → α, F1 i tbl) =
        ∏ ℓ : Fin n, if ℓ = j then 1 else (ζ.partyDist (d ℓ) i).p (col ℓ i) := by
      intro i
      let F2 : Fin n → (D → α) → ℝ := fun ℓ row =>
        ∏ d' : D,
          if ℓ ≠ j ∧ d' = d ℓ then
            (if row d' = col ℓ i then (ζ.partyDist d' i).p (row d') else 0)
          else (ζ.partyDist d' i).p (row d')
      change (∑ tbl : Fin n → D → α, ∏ ℓ : Fin n, F2 ℓ (tbl ℓ)) = _
      rw [fintype_sum_eq _ inferInstance, sum_pi_prod (ι := Fin n) (β := D → α) F2]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      let F3 : D → α → ℝ := fun d' a =>
        if ℓ ≠ j ∧ d' = d ℓ then
          (if a = col ℓ i then (ζ.partyDist d' i).p a else 0)
        else (ζ.partyDist d' i).p a
      change (∑ row : D → α, ∏ d' : D, F3 d' (row d')) = _
      rw [fintype_sum_eq _ inferInstance, sum_pi_prod (ι := D) (β := α) F3]
      by_cases hlj : ℓ = j
      · simp only [F3, hlj, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        exact Finset.prod_eq_one fun d' _ => (ζ.partyDist d' i).sum_one
      · simp only [F3, hlj, ↓reduceIte]
        rw [Finset.prod_eq_single (d ℓ)]
        · simp [hlj]
        · intro d' _ hdne
          simp only [hlj, hdne, and_false, ↓reduceIte]
          exact (ζ.partyDist d' i).sum_one
        · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hstep2]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    by_cases hlj : ℓ = j
    · subst hlj; simp [diracProbDist, hcolj]
    · simp only [hlj, ↓reduceIte, ProdCondDist.condDist, piProbDist]
  · -- When `col j ≠ y`, both sides are `0`.
    have hlhs0 : (∑ tbls : Fin k → Fin n → D → α,
        if (fun ℓ i => liftPlayerInput j d (y i) (tbls i) ℓ) = col then
          ∏ i : Fin k, (tblDist i).p (tbls i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun tbls _ => ?_
      have hne : (fun ℓ i => liftPlayerInput j d (y i) (tbls i) ℓ) ≠ col := by
        intro heq; apply hcolj
        have := congrFun heq j
        simpa [liftPlayerInput] using this.symm
      simp only [hne, ↓reduceIte]
    rw [hlhs0]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [diracProbDist, hcolj]

-- Helper: fixing `(r_pub, d)` in `embedCoordProto` yields the `padColSeqDist`-averaged transcript.
private theorem embedCoordProto_fixPub_transcriptDist {k n : Nat} {α D : Type}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype D] [DecidableEq D] [Nonempty D]
    (P : PubCoinProtocol k (Fin n → α)) (ζ : ProdCondDist k α D) (j : Fin n)
    (r : P.PubCoin) (d : Fin n → D) (y : Fin k → α) :
    ((embedCoordProto P ζ j).fixPub (r, d)).prot.transcriptDist y =
      bindProbDist (padColSeqDist ζ j d y)
        (fun col => (P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i)) := by
  classical
  let e : (∀ i : Fin k, P.PrivCoin i × (Fin n → D → α)) ≃
      ((∀ i : Fin k, P.PrivCoin i) × (Fin k → Fin n → D → α)) :=
    { toFun := fun priv => (fun i => (priv i).1, fun i => (priv i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have heval : ∀ priv : (∀ i : Fin k, P.PrivCoin i × (Fin n → D → α)),
      ((embedCoordProto P ζ j).fixPub (r, d)).prot.evalRun y priv =
        (P.fixPub r).prot.evalRun (fun i ℓ => liftPlayerInput j d (y i) (priv i).2 ℓ)
          (fun i => (priv i).1) := by
    intro priv
    have hpre : ∀ (m : Nat) (hm : m ≤ P.C),
        ((embedCoordProto P ζ j).fixPub (r, d)).prot.evalPrefix y priv m hm =
          (P.fixPub r).prot.evalPrefix (fun i ℓ => liftPlayerInput j d (y i) (priv i).2 ℓ)
            (fun i => (priv i).1) m hm := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
          intro hm
          dsimp only [PrivCoinProtocol.evalPrefix]
          rw [ih (Nat.le_of_succ_le hm)]
          rfl
    exact hpre P.C le_rfl
  let tblDist : ∀ _ : Fin k, ProbDist (Fin n → D → α) := fun i =>
    piProbDistGen (fun _ : Fin n => D → α)
      (fun _ => piProbDistGen (fun _ : D => α) (fun d' => ζ.partyDist d' i))
  ext τ
  let τ' : Fin P.C → Bool := τ
  unfold PrivCoinProtocol.transcriptDist mapProbDist bindProbDist
  dsimp only
  rw [← mapProbDist_liftPlayerInput ζ j d y]
  unfold mapProbDist; dsimp only
  have hsum_lhs : (∑ priv : (∀ i : Fin k, ((embedCoordProto P ζ j).fixPub (r, d)).prot.PrivCoin i),
      if ((embedCoordProto P ζ j).fixPub (r, d)).prot.evalRun y priv = τ then
        (piProbDist ((embedCoordProto P ζ j).fixPub (r, d)).prot.PrivCoin
          ((embedCoordProto P ζ j).fixPub (r, d)).prot.coinDist).p priv
      else 0) =
      ∑ priv : (∀ i : Fin k, P.PrivCoin i × (Fin n → D → α)),
        if ((embedCoordProto P ζ j).fixPub (r, d)).prot.evalRun y priv = τ' then
          (piProbDist (fun i => P.PrivCoin i × (Fin n → D → α))
            (fun i => prodProbDist (P.coinDist i) (tblDist i))).p priv
        else 0 := fintype_sum_eq _ _ _
  rw [hsum_lhs]
  let evalFix (col : Fin n → Fin k → α) (rs : ∀ i : Fin k, P.PrivCoin i) : Fin P.C → Bool :=
    (P.fixPub r).prot.evalRun (fun i ℓ => col ℓ i) rs
  rw [Fintype.sum_equiv e _ (fun p =>
      if evalFix (fun ℓ i => liftPlayerInput j d (y i) (p.2 i) ℓ) p.1 = τ' then
        (piProbDist P.PrivCoin P.coinDist).p p.1 *
          (piProbDist (fun _ => Fin n → D → α) tblDist).p p.2
      else 0) (fun priv => by
    rw [heval priv]; unfold piProbDist; dsimp only [prodProbDist, e, evalFix]
    rw [Finset.prod_mul_distrib]; split_ifs <;> first | rfl | contradiction)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hrhs : (∑ col : Fin n → Fin k → α,
      (∑ tbls : Fin k → Fin n → D → α,
        if (fun ℓ i => liftPlayerInput j d (y i) (tbls i) ℓ) = col then
          (piProbDist (fun _ => Fin n → D → α) tblDist).p tbls else 0) *
        ∑ rs : ∀ i : Fin k, P.PrivCoin i,
          if evalFix col rs = τ' then (piProbDist P.PrivCoin P.coinDist).p rs else 0) =
      ∑ tbls : Fin k → Fin n → D → α,
        (piProbDist (fun _ => Fin n → D → α) tblDist).p tbls *
          ∑ rs : ∀ i : Fin k, P.PrivCoin i,
            if evalFix (fun ℓ i => liftPlayerInput j d (y i) (tbls i) ℓ) rs = τ'
            then (piProbDist P.PrivCoin P.coinDist).p rs else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tbls _ => ?_
    rw [Finset.sum_eq_single (fun ℓ i => liftPlayerInput j d (y i) (tbls i) ℓ)]
    · simp only [↓reduceIte]
    · intro col _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  symm
  refine (Finset.sum_congr rfl fun col _ => congrArg _ ?_).trans (hrhs.trans ?_)
  · rw [fintype_sum_eq _ inferInstance]
    refine Finset.sum_congr rfl fun rs _ => ?_
    dsimp only [evalFix, τ']; split_ifs <;> first | rfl | contradiction
  · refine Finset.sum_congr rfl fun tbls _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rs _ => by split_ifs <;> ring

/-- **Correctness Preservation under Collapsing (`embedCoordProto_solves`):**
If `P` solves `(domN, f)` with error `≤ δ` and `ζ^n` is collapsing for `(domN, f)` with respect to
`(dom1, h)`, then `embedCoordProto P ζ j` solves `(dom1, h)` with error `≤ δ` for every `j`. -/
theorem embedCoordProto_solves {k n : Nat} {α D : Type}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype D] [DecidableEq D] [Nonempty D]
    (P : PubCoinProtocol k (Fin n → α)) (ζ : ProdCondDist k α D)
    (dom1 : (Fin k → α) → Prop) (h : (Fin k → α) → Bool)
    (domN : (Fin k → Fin n → α) → Prop) (f : (Fin k → Fin n → α) → Bool)
    {δ : ℝ} (hcoll : IsCollapsing ζ dom1 h domN f)
    (hP : SolvesPromise P domN f δ) (j : Fin n) :
    SolvesPromise (embedCoordProto P ζ j) dom1 h δ := by
  classical
  intro y hy
  -- Expand `probEvent (evalOutDist (embedCoordProto P ζ j) y) (· = h y)` by `(d, col)`.
  have hbound_d : ∀ d : Fin n → D,
      (∀ ℓ : Fin n, ℓ ≠ j → 0 < ζ.dDist.p (d ℓ)) →
      1 - δ ≤ ∑ r : P.PubCoin, P.pubDist.p r *
        probEvent (bindProbDist (((embedCoordProto P ζ j).fixPub (r, d)).prot.transcriptDist y)
          (P.out r)) (fun b => b = h y) := by
    intro d hdpos
    have hstep : ∀ r : P.PubCoin,
        probEvent (bindProbDist (((embedCoordProto P ζ j).fixPub (r, d)).prot.transcriptDist y)
          (P.out r)) (fun b => b = h y) =
        ∑ col : Fin n → Fin k → α, (padColSeqDist ζ j d y).p col *
          probEvent (bindProbDist ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i))
            (P.out r)) (fun b => b = h y) := by
      intro r
      rw [embedCoordProto_fixPub_transcriptDist]
      unfold probEvent bindProbDist; dsimp only
      have hre : (∑ b : Bool, if b = h y then
          ∑ τ : Fin P.C → Bool,
            (∑ col : Fin n → Fin k → α, (padColSeqDist ζ j d y).p col *
              ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i)).p τ) * (P.out r τ).p b
          else 0) =
          ∑ col : Fin n → Fin k → α, (padColSeqDist ζ j d y).p col *
            ∑ b : Bool, if b = h y then
              ∑ τ : Fin P.C → Bool,
                ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i)).p τ * (P.out r τ).p b
            else 0 := by
        have hinner : ∀ b : Bool,
            (if b = h y then
              ∑ τ : Fin P.C → Bool,
                (∑ col : Fin n → Fin k → α, (padColSeqDist ζ j d y).p col *
                  ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i)).p τ) * (P.out r τ).p b
             else 0) =
            ∑ col : Fin n → Fin k → α, (padColSeqDist ζ j d y).p col *
              (if b = h y then ∑ τ : Fin P.C → Bool,
                ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i)).p τ * (P.out r τ).p b
               else 0) := by
          intro b
          by_cases hb : b = h y
          · simp only [hb, ↓reduceIte]
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun col _ => by rw [← Finset.mul_sum]
          · simp [hb]
        simp_rw [hinner]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun col _ => by rw [← Finset.mul_sum]
      exact hre
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc 1 - δ
        = ∑ col : Fin n → Fin k → α, (padColSeqDist ζ j d y).p col * (1 - δ) := by
            rw [← Finset.sum_mul, (padColSeqDist ζ j d y).sum_one, one_mul]
      _ ≤ ∑ col : Fin n → Fin k → α, ∑ r : P.PubCoin,
            P.pubDist.p r * ((padColSeqDist ζ j d y).p col *
              probEvent (bindProbDist ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i))
                (P.out r)) (fun b => b = h y)) := by
          refine Finset.sum_le_sum fun col _ => ?_
          have hpull : (∑ r : P.PubCoin,
              P.pubDist.p r * ((padColSeqDist ζ j d y).p col *
                probEvent (bindProbDist ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i))
                  (P.out r)) (fun b => b = h y))) =
              (padColSeqDist ζ j d y).p col *
                probEvent (evalOutDist P (fun i ℓ => col ℓ i)) (fun b => b = h y) := by
            have hev : probEvent (evalOutDist P (fun i ℓ => col ℓ i)) (fun b => b = h y) =
                ∑ r : P.PubCoin, P.pubDist.p r *
                  probEvent (bindProbDist ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i))
                    (P.out r)) (fun b => b = h y) := by
              unfold probEvent evalOutDist fullTranscriptDist bindProbDist jointProbDist
              dsimp only
              simp_rw [Fintype.sum_prod_type]
              have hb : ∀ b : Bool, (if b = h y then
                  ∑ r : P.PubCoin, ∑ τ : Fin P.C → Bool,
                    P.pubDist.p r * ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i)).p τ *
                      (P.out r τ).p b else 0) =
                  ∑ r : P.PubCoin, P.pubDist.p r * (if b = h y then
                    ∑ τ : Fin P.C → Bool,
                      ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i)).p τ * (P.out r τ).p b
                    else 0) := by
                intro b; by_cases hby : b = h y
                · simp only [hby, ↓reduceIte]
                  refine Finset.sum_congr rfl fun r _ => by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring
                · simp [hby]
              have hstep_b : (∑ b : Bool, if b = h y then
                  ∑ r : P.PubCoin, ∑ τ : Fin P.C → Bool,
                    P.pubDist.p r * ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i)).p τ *
                      (P.out r τ).p b else 0) =
                  ∑ b : Bool, ∑ r : P.PubCoin, P.pubDist.p r * (if b = h y then
                    ∑ τ : Fin P.C → Bool,
                      ((P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i)).p τ * (P.out r τ).p b
                    else 0) := Finset.sum_congr rfl fun b _ => hb b
              rw [hstep_b, Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]; rfl
            rw [hev, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hpull]
          rcases ((padColSeqDist ζ j d y).nonneg col).eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            -- Extract support witness on every coordinate `ℓ` from `0 < (padColSeqDist ζ j d y).p col`.
            unfold padColSeqDist at hpos
            rw [prodSeqProbDist_p_eq] at hpos
            have hcol_all : ∀ ℓ : Fin n, 0 < (if ℓ = j then diracProbDist y else ζ.condDist (d ℓ)).p (col ℓ) := by
              intro ℓ
              by_contra hle
              have h0' : (if ℓ = j then diracProbDist y else ζ.condDist (d ℓ)).p (col ℓ) = 0 :=
                le_antisymm (le_of_not_gt hle)
                  (by split_ifs; exact (diracProbDist y).nonneg _; exact (ζ.condDist _).nonneg _)
              have hprod0 : (∏ ℓ' : Fin n, (if ℓ' = j then diracProbDist y else ζ.condDist (d ℓ')).p (col ℓ')) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ ℓ) h0'
              linarith
            have hcolj : col j = y := by
              have hj := hcol_all j
              simp only [↓reduceIte, diracProbDist] at hj
              by_contra hne; simp [hne] at hj
            have hsupp : ∀ ℓ : Fin n, ℓ ≠ j → 0 < ζ.dDist.p (d ℓ) ∧ 0 < (ζ.condDist (d ℓ)).p (col ℓ) := by
              intro ℓ hne
              have hℓ := hcol_all ℓ
              simp only [hne, ↓reduceIte] at hℓ
              exact ⟨hdpos ℓ hne, hℓ⟩
            have hXeq : (fun i ℓ => if ℓ = j then y i else col ℓ i) = (fun i ℓ => col ℓ i) := by
              funext i ℓ; by_cases hlj : ℓ = j
              · subst hlj; simp [hcolj]
              · simp [hlj]
            have hc := hcoll j d (fun i ℓ => col ℓ i) y hsupp hy
            dsimp only at hc
            rw [hXeq] at hc
            rw [← hc.2]
            exact hP (fun i ℓ => col ℓ i) hc.1
  -- Average `hbound_d` over `d ∼ prodSeqProbDist D n (fun _ => ζ.dDist)`.
  have hexpand : probEvent (evalOutDist (embedCoordProto P ζ j) y) (fun b => b = h y) =
      ∑ d : Fin n → D, (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
        ∑ r : P.PubCoin, P.pubDist.p r *
          probEvent (bindProbDist (((embedCoordProto P ζ j).fixPub (r, d)).prot.transcriptDist y)
            (P.out r)) (fun b => b = h y) := by
    unfold probEvent evalOutDist fullTranscriptDist bindProbDist jointProbDist
    dsimp only
    have hsum_rd : ∀ b : Bool,
        (∑ x : (P.PubCoin × (Fin n → D)) × (Fin P.C → Bool),
          P.pubDist.p x.1.1 * (prodSeqProbDist D n (fun _ => ζ.dDist)).p x.1.2 *
            (((embedCoordProto P ζ j).fixPub x.1).prot.transcriptDist y).p x.2 *
            (P.out x.1.1 x.2).p b) =
        ∑ r : P.PubCoin, ∑ d : Fin n → D, ∑ τ : Fin P.C → Bool,
          P.pubDist.p r * (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
            (((embedCoordProto P ζ j).fixPub (r, d)).prot.transcriptDist y).p τ *
            (P.out r τ).p b := fun b => by
      rw [fintype_sum_eq _ inferInstance, Fintype.sum_prod_type]
      rw [fintype_sum_eq _ inferInstance, Fintype.sum_prod_type]
    have hb : ∀ b : Bool,
        (if b = h y then
          ∑ x : (P.PubCoin × (Fin n → D)) × (Fin P.C → Bool),
            P.pubDist.p x.1.1 * (prodSeqProbDist D n (fun _ => ζ.dDist)).p x.1.2 *
              (((embedCoordProto P ζ j).fixPub x.1).prot.transcriptDist y).p x.2 *
              (P.out x.1.1 x.2).p b else 0) =
        ∑ d : Fin n → D, (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
          ∑ r : P.PubCoin, P.pubDist.p r *
            (if b = h y then ∑ τ : Fin P.C → Bool,
              (((embedCoordProto P ζ j).fixPub (r, d)).prot.transcriptDist y).p τ *
                (P.out r τ).p b else 0) := by
      intro b; rw [hsum_rd b]
      by_cases hby : b = h y
      · simp only [hby, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by ring
      · simp [hby]
    have hre : (∑ b : Bool, if b = h y then
        ∑ x : (embedCoordProto P ζ j).PubCoin × (Fin (embedCoordProto P ζ j).C → Bool),
          (embedCoordProto P ζ j).pubDist.p x.1 *
            (((embedCoordProto P ζ j).fixPub x.1).prot.transcriptDist y).p x.2 *
            ((embedCoordProto P ζ j).out x.1 x.2).p b else 0) =
        ∑ b : Bool, ∑ d : Fin n → D, (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
          ∑ r : P.PubCoin, P.pubDist.p r *
            (if b = h y then ∑ τ : Fin P.C → Bool,
              (((embedCoordProto P ζ j).fixPub (r, d)).prot.transcriptDist y).p τ *
                (P.out r τ).p b else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfst_eq : (∑ x : (embedCoordProto P ζ j).PubCoin × (Fin (embedCoordProto P ζ j).C → Bool),
          (embedCoordProto P ζ j).pubDist.p x.1 *
            (((embedCoordProto P ζ j).fixPub x.1).prot.transcriptDist y).p x.2 *
            ((embedCoordProto P ζ j).out x.1 x.2).p b) =
          ∑ x : (P.PubCoin × (Fin n → D)) × (Fin P.C → Bool),
            P.pubDist.p x.1.1 * (prodSeqProbDist D n (fun _ => ζ.dDist)).p x.1.2 *
              (((embedCoordProto P ζ j).fixPub x.1).prot.transcriptDist y).p x.2 *
              (P.out x.1.1 x.2).p b := fintype_sum_eq _ _ _
      rw [hfst_eq]
      exact hb b
    rw [hre]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]; rfl
  rw [hexpand]
  calc 1 - δ
      = ∑ d : Fin n → D, (prodSeqProbDist D n (fun _ => ζ.dDist)).p d * (1 - δ) := by
          rw [← Finset.sum_mul, (prodSeqProbDist D n _).sum_one, one_mul]
    _ ≤ ∑ d : Fin n → D, (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
          ∑ r : P.PubCoin, P.pubDist.p r *
            probEvent (bindProbDist (((embedCoordProto P ζ j).fixPub (r, d)).prot.transcriptDist y)
              (P.out r)) (fun b => b = h y) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rcases ((prodSeqProbDist D n (fun _ => ζ.dDist)).nonneg d).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · refine mul_le_mul_of_nonneg_left (hbound_d d fun ℓ _ => ?_) hpos.le
          rw [prodSeqProbDist_p_eq] at hpos
          by_contra hle
          have h0' : ζ.dDist.p (d ℓ) = 0 := le_antisymm (le_of_not_gt hle) (ζ.dDist.nonneg _)
          have hprod0 : (∏ ℓ' : Fin n, ζ.dDist.p (d ℓ')) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ℓ) h0'
          linarith

-- Helper: `mutualInfo2_prodSeq_ge_sum` derived directly from `mutualInfo2_prod_ge_add_via_strong_subadd`.
private theorem mutualInfo2_prodSeq_ge_sum_via_strong_subadd {α γ : Type*}
    [Fintype α] [Fintype γ] [DecidableEq α] [Nonempty α] [Nonempty γ] :
    ∀ (n : Nat) (Ds : Fin n → ProbDist α) (K : (Fin n → α) → ProbDist γ),
      ∑ j : Fin n, mutualInfo2 (coordJoint Ds K j) ≤
        mutualInfo2 (jointProbDist (prodSeqProbDist α n Ds) K)
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact mutualInfo2_nonneg _
  | n + 1, Ds, K => by
      let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      let D₀ := Ds 0
      let Dtail := prodSeqProbDist α n (fun i => Ds i.succ)
      let K' : α × (Fin n → α) → ProbDist γ := fun p => K (e.symm p)
      let J' := jointProbDist (prodProbDist D₀ Dtail) K'
      have hJ_eq : mutualInfo2 (jointProbDist (prodSeqProbDist α (n + 1) Ds) K) = mutualInfo2 J' := by
        classical
        rw [← mutualInfo2_mapProbDist_equiv e (jointProbDist (prodSeqProbDist α (n + 1) Ds) K)]
        congr 1; ext ⟨⟨a, t⟩, c⟩
        dsimp only [J', K', D₀, Dtail, mapProbDist, jointProbDist, prodProbDist]
        rw [Finset.sum_eq_single (e.symm (a, t), c)]
        · have he : (e (e.symm (a, t)), c) = ((a, t), c) := by simp
          simp only [he, ↓reduceIte, e, Fin.cases_zero, prodSeqProbDist]; rfl
        · intro ⟨x, c'⟩ _ hne
          have hne' : (e x, c') ≠ ((a, t), c) := fun h => hne (Prod.ext
            ((e.left_inv x).symm.trans (congrArg e.symm (Prod.mk.inj h).1)) (Prod.mk.inj h).2)
          simp [hne']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsplit := mutualInfo2_prod_ge_add_via_strong_subadd D₀ Dtail K'
      have hm0 : marg13 J' = coordJoint Ds K 0 := by
        ext ⟨a, c⟩; unfold marg13 coordJoint J' jointProbDist prodProbDist K' D₀ Dtail; dsimp only
        rw [Fintype.sum_equiv e
          (fun x => if x 0 = a then (prodSeqProbDist α (n + 1) Ds).p x * (K x).p c else 0)
          (fun p => if p.1 = a then (Ds 0).p p.1 * (prodSeqProbDist α n (fun i => Ds i.succ)).p p.2 *
            (K (e.symm p)).p c else 0)
          (fun x => by rw [show (e x).1 = x 0 from rfl, e.symm_apply_apply x]; rfl),
          Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp
        · intro a' _ hne; exact Finset.sum_eq_zero fun t _ => by simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      let K_tail : (Fin n → α) → ProbDist γ := fun t =>
        { p := fun c => ∑ a : α, D₀.p a * (K' (a, t)).p c
          nonneg := fun c => Finset.sum_nonneg fun a _ => mul_nonneg (D₀.nonneg a) ((K' _).nonneg c)
          sum_one := by
            rw [Finset.sum_comm]
            calc ∑ a : α, ∑ c : γ, D₀.p a * (K' (a, t)).p c
                = ∑ a : α, D₀.p a * ∑ c : γ, (K' (a, t)).p c :=
                    Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
              _ = ∑ a : α, D₀.p a := Finset.sum_congr rfl fun a _ => by rw [(K' _).sum_one, mul_one]
              _ = 1 := D₀.sum_one }
      have hm_tail : marg23 J' = jointProbDist Dtail K_tail := by
        ext ⟨t, c⟩; dsimp only [marg23, jointProbDist, J', prodProbDist, K_tail, D₀, Dtail]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      have hcoord_succ : ∀ i : Fin n, coordJoint (fun j => Ds j.succ) K_tail i = coordJoint Ds K i.succ := fun i => by
        ext ⟨a, c⟩; unfold coordJoint K_tail K'; dsimp only
        rw [Fintype.sum_equiv e
          (fun x => if x i.succ = a then (prodSeqProbDist α (n + 1) Ds).p x * (K x).p c else 0)
          (fun p => if p.2 i = a then (Ds 0).p p.1 * (prodSeqProbDist α n (fun j => Ds j.succ)).p p.2 *
            (K (e.symm p)).p c else 0)
          (fun x => by rw [show (e x).2 i = x i.succ from rfl, e.symm_apply_apply x]; rfl),
          Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : t i = a
        · simp only [ht, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        · simp [ht]
      have hih := mutualInfo2_prodSeq_ge_sum_via_strong_subadd n (fun i => Ds i.succ) K_tail
      rw [← hm_tail] at hih; rw [Fin.sum_univ_succ]
      have hsum_succ : ∑ i : Fin n, mutualInfo2 (coordJoint Ds K i.succ) =
          ∑ i : Fin n, mutualInfo2 (coordJoint (fun j => Ds j.succ) K_tail i) :=
        Finset.sum_congr rfl fun i _ => by rw [hcoord_succ i]
      rw [hsum_succ, hJ_eq, ← hm0]; linarith

/-- **Inlined Collapsing-Distribution Direct Sum (`Theorem 10`, Zero External Black-Box):**
For any `k`-player `n`-coordinate public-coin protocol `P : PubCoinProtocol k (Fin n → α)` and
any product-conditional distribution `ζ : ProdCondDist k α D`,
`∑ j : Fin n, cCost ζ.jointDist (embedCoordProto P ζ j) ≤ cCost ζ.powerDist P`.
Combined with `embedCoordProto_solves`, if `ζ^n` is collapsing for `(domN, f)` w.r.t. `(dom1, h)`
and every `δ`-error protocol for `(dom1, h)` has `cCost ζ.jointDist ≥ B`, then
`cCost ζ.powerDist P ≥ n * B` and `P.C ≥ n * B`. -/
theorem kpw21_theorem10_direct_sum {k n : Nat} {α D : Type}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype D] [DecidableEq D] [Nonempty D]
    (P : PubCoinProtocol k (Fin n → α)) (ζ : ProdCondDist k α D) :
    ∑ j : Fin n, cCost ζ.jointDist (embedCoordProto P ζ j) ≤ cCost ζ.powerDist P := by
  classical
  -- Step 1: Express `cCost ζ.powerDist P` as expectation over `(r, d)` of `mutualInfo2` on columns.
  let Kcol (r : P.PubCoin) : (Fin n → Fin k → α) → ProbDist (Fin P.C → Bool) :=
    fun col => (P.fixPub r).prot.transcriptDist (fun i ℓ => col ℓ i)
  have hRHS : cCost ζ.powerDist P =
      ∑ r : P.PubCoin, P.pubDist.p r *
        ∑ d : Fin n → D, (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
          mutualInfo2 (jointProbDist (prodSeqProbDist (Fin k → α) n (fun ℓ => ζ.condDist (d ℓ)))
            (Kcol r)) := by
    unfold cCost condMutualInfo2
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsnd : (sndMarginal (protoCondJoint (P.fixPub r).prot ζ.powerDist)).p d =
        (prodSeqProbDist D n (fun _ => ζ.dDist)).p d := by
      unfold sndMarginal protoCondJoint ProdCondDist.powerDist; dsimp only
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : Fin k → Fin n → α,
          (∑ τ : Fin (P.fixPub r).prot.C → Bool,
            (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
              (prodSeqProbDist (Fin k → α) n (fun ℓ => ζ.condDist (d ℓ))).p (fun ℓ i => x i ℓ) *
              ((P.fixPub r).prot.transcriptDist x).p τ) =
          (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
            (prodSeqProbDist (Fin k → α) n (fun ℓ => ζ.condDist (d ℓ))).p (fun ℓ i => x i ℓ) := by
        intro x; rw [← Finset.mul_sum, ((P.fixPub r).prot.transcriptDist x).sum_one, mul_one]
      simp_rw [h1, ← Finset.mul_sum]
      let e : (Fin k → Fin n → α) ≃ (Fin n → Fin k → α) :=
        { toFun := fun x ℓ i => x i ℓ, invFun := fun col i ℓ => col ℓ i,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e
        (fun x => (prodSeqProbDist (Fin k → α) n (fun ℓ => ζ.condDist (d ℓ))).p (fun ℓ i => x i ℓ))
        (prodSeqProbDist (Fin k → α) n (fun ℓ => ζ.condDist (d ℓ))).p
        (fun _ => rfl), (prodSeqProbDist _ _ _).sum_one, mul_one]
    rw [hsnd]
    rcases ((prodSeqProbDist D n (fun _ => ζ.dDist)).nonneg d).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · congr 1
      let e : (Fin k → Fin n → α) ≃ (Fin n → Fin k → α) :=
        { toFun := fun x ℓ i => x i ℓ, invFun := fun col i ℓ => col ℓ i,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← mutualInfo2_mapProbDist_equiv e (condFst (protoCondJoint (P.fixPub r).prot ζ.powerDist) d)]
      congr 1; ext ⟨col, τ⟩
      unfold mapProbDist jointProbDist Kcol; dsimp only
      rw [Finset.sum_eq_single (e.symm col, τ)]
      · simp only [e.apply_symm_apply, ↓reduceIte]
        rw [condFst_p_of_pos _ _ (hsnd.symm ▸ hpos), hsnd]
        dsimp only [protoCondJoint, ProdCondDist.powerDist, e]
        rw [mul_assoc, mul_div_cancel_left₀ _ hpos.ne']; rfl
      · rintro ⟨x, τ'⟩ _ hne
        have hne' : (e x, τ') ≠ (col, τ) := fun h => hne (Prod.ext
          ((e.left_inv x).symm.trans (congrArg e.symm (Prod.mk.inj h).1)) (Prod.mk.inj h).2)
        simp [hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Step 2: Express `cCost ζ.jointDist (embedCoordProto P ζ j)` as expectation of `coordJoint ... j`.
  have hLHS : ∀ j : Fin n, cCost ζ.jointDist (embedCoordProto P ζ j) =
      ∑ r : P.PubCoin, P.pubDist.p r *
        ∑ d : Fin n → D, (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
          mutualInfo2 (coordJoint (fun ℓ => ζ.condDist (d ℓ)) (Kcol r) j) := by
    intro j
    unfold cCost condMutualInfo2
    rw [show (∑ rd : (embedCoordProto P ζ j).PubCoin,
        (embedCoordProto P ζ j).pubDist.p rd *
          ∑ c : D, (sndMarginal (protoCondJoint ((embedCoordProto P ζ j).fixPub rd).prot
            ζ.jointDist)).p c *
            mutualInfo2 (condFst (protoCondJoint ((embedCoordProto P ζ j).fixPub rd).prot
              ζ.jointDist) c)) =
        ∑ rd : P.PubCoin × (Fin n → D),
          P.pubDist.p rd.1 * (prodSeqProbDist D n (fun _ => ζ.dDist)).p rd.2 *
            ∑ c : D, (sndMarginal (protoCondJoint ((embedCoordProto P ζ j).fixPub rd).prot
              ζ.jointDist)).p c *
              mutualInfo2 (condFst (protoCondJoint ((embedCoordProto P ζ j).fixPub rd).prot
                ζ.jointDist) c) from fintype_sum_eq _ _ _]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    -- Reindex `(d_vec, d_j)` by swapping `d_vec j` and `d_j` (i.i.d. `ζ.dDist`).
    let sw : (Fin n → D) × D ≃ (Fin n → D) × D :=
      { toFun := fun p => (Function.update p.1 j p.2, p.1 j)
        invFun := fun p => (Function.update p.1 j p.2, p.1 j)
        left_inv := fun ⟨d_vec, dj⟩ => Prod.ext (by funext ℓ; by_cases h : ℓ = j <;> simp [h]) (by simp)
        right_inv := fun ⟨d_vec, dj⟩ => Prod.ext (by funext ℓ; by_cases h : ℓ = j <;> simp [h]) (by simp) }
    have hpull : (∑ d_vec : Fin n → D,
        P.pubDist.p r * (prodSeqProbDist D n (fun _ => ζ.dDist)).p d_vec *
          ∑ dj : D, (sndMarginal (protoCondJoint ((embedCoordProto P ζ j).fixPub (r, d_vec)).prot
            ζ.jointDist)).p dj *
            mutualInfo2 (condFst (protoCondJoint ((embedCoordProto P ζ j).fixPub (r, d_vec)).prot
              ζ.jointDist) dj)) =
        P.pubDist.p r * ∑ p : (Fin n → D) × D,
          (prodSeqProbDist D n (fun _ => ζ.dDist)).p p.1 * ζ.dDist.p p.2 *
            mutualInfo2 (coordJoint (fun ℓ => ζ.condDist (Function.update p.1 j p.2 ℓ)) (Kcol r) j) := by
      rw [Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d_vec _ => ?_
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun dj _ => ?_
      have hsnd_j : (sndMarginal (protoCondJoint ((embedCoordProto P ζ j).fixPub (r, d_vec)).prot
          ζ.jointDist)).p dj = ζ.dDist.p dj := by
        unfold sndMarginal protoCondJoint ProdCondDist.jointDist; dsimp only
        rw [Fintype.sum_prod_type]
        have h1 : ∀ y : Fin k → α,
            (∑ τ : Fin ((embedCoordProto P ζ j).fixPub (r, d_vec)).prot.C → Bool,
              ζ.dDist.p dj * (ζ.condDist dj).p y *
              (((embedCoordProto P ζ j).fixPub (r, d_vec)).prot.transcriptDist y).p τ) =
            ζ.dDist.p dj * (ζ.condDist dj).p y := fun y => by
          rw [← Finset.mul_sum, (((embedCoordProto P ζ j).fixPub (r, d_vec)).prot.transcriptDist y).sum_one,
            mul_one]
        simp_rw [h1, ← Finset.mul_sum, (ζ.condDist dj).sum_one, mul_one]
      rw [hsnd_j]
      rcases (ζ.dDist.nonneg dj).eq_or_lt with h0 | hdj_pos
      · rw [← h0]; ring
      · have hcf : condFst (protoCondJoint ((embedCoordProto P ζ j).fixPub (r, d_vec)).prot
            ζ.jointDist) dj =
            coordJoint (fun ℓ => ζ.condDist (Function.update d_vec j dj ℓ)) (Kcol r) j := by
          ext ⟨y, τ⟩
          rw [condFst_p_of_pos _ _ (hsnd_j.symm ▸ hdj_pos), hsnd_j]
          unfold coordJoint; dsimp only [protoCondJoint, ProdCondDist.jointDist]
          rw [mul_assoc, mul_div_cancel_left₀ _ hdj_pos.ne', embedCoordProto_fixPub_transcriptDist]
          unfold bindProbDist padColSeqDist; dsimp only
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ => ?_
          rw [prodSeqProbDist_p_eq, prodSeqProbDist_p_eq,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hrest : ∏ ℓ ∈ Finset.univ.erase j,
              (if ℓ = j then diracProbDist y else ζ.condDist (d_vec ℓ)).p (col ℓ) =
              ∏ ℓ ∈ Finset.univ.erase j, (ζ.condDist (Function.update d_vec j dj ℓ)).p (col ℓ) :=
            Finset.prod_congr rfl fun ℓ hℓ => by
              have hne : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
              simp [hne, Function.update_of_ne hne]
          rw [hrest, Function.update_self]
          by_cases hcj : col j = y
          · simp only [hcj, ↓reduceIte, diracProbDist, one_mul]; exact (mul_assoc _ _ _).symm
          · simp only [hcj, ↓reduceIte, diracProbDist, zero_mul, mul_zero]
        dsimp only; rw [hcf]; exact congrArg (P.pubDist.p r * ·) (mul_assoc _ _ _).symm
    rw [hpull]
    have hsw : (∑ p : (Fin n → D) × D,
        (prodSeqProbDist D n (fun _ => ζ.dDist)).p p.1 * ζ.dDist.p p.2 *
          mutualInfo2 (coordJoint (fun ℓ => ζ.condDist (Function.update p.1 j p.2 ℓ)) (Kcol r) j)) =
        ∑ d : Fin n → D, (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
          mutualInfo2 (coordJoint (fun ℓ => ζ.condDist (d ℓ)) (Kcol r) j) := by
      rw [Fintype.sum_equiv sw _ (fun q =>
          (prodSeqProbDist D n (fun _ => ζ.dDist)).p q.1 * ζ.dDist.p q.2 *
            mutualInfo2 (coordJoint (fun ℓ => ζ.condDist (q.1 ℓ)) (Kcol r) j)) (fun ⟨d_vec, dj⟩ => by
        dsimp only [sw]
        congr 1
        change (prodSeqProbDist D n (fun _ => ζ.dDist)).p d_vec * ζ.dDist.p dj =
          (prodSeqProbDist D n (fun _ => ζ.dDist)).p (Function.update d_vec j dj) * ζ.dDist.p (d_vec j)
        rw [prodSeqProbDist_p_eq, prodSeqProbDist_p_eq,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest : ∏ ℓ ∈ Finset.univ.erase j, ζ.dDist.p (Function.update d_vec j dj ℓ) =
            ∏ ℓ ∈ Finset.univ.erase j, ζ.dDist.p (d_vec ℓ) :=
          Finset.prod_congr rfl fun ℓ hℓ => by rw [Function.update_of_ne (Finset.mem_erase.mp hℓ).1]
        rw [hrest, Function.update_self]; ring)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hpull2 : (∑ dj : D,
          (prodSeqProbDist D n (fun _ => ζ.dDist)).p d * ζ.dDist.p dj *
            mutualInfo2 (coordJoint (fun ℓ => ζ.condDist (d ℓ)) (Kcol r) j)) =
          (prodSeqProbDist D n (fun _ => ζ.dDist)).p d *
            mutualInfo2 (coordJoint (fun ℓ => ζ.condDist (d ℓ)) (Kcol r) j) *
            ∑ dj : D, ζ.dDist.p dj := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun dj _ => by ring
      rw [hpull2, ζ.dDist.sum_one, mul_one]
    rw [hsw, Finset.mul_sum]
  -- Step 3: Swap sums and apply `mutualInfo2_prodSeq_ge_sum_via_strong_subadd`.
  simp_rw [hLHS]; rw [hRHS]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (P.pubDist.nonneg r)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (mutualInfo2_prodSeq_ge_sum_via_strong_subadd n (fun ℓ => ζ.condDist (d ℓ)) (Kcol r))
    ((prodSeqProbDist D n _).nonneg d)

/-- **Full `Theorem 10` Lower-Bound Transfer (`CIC_{η, δ}(f) ≥ n · CIC_{ζ, δ}(h)`):**
If `ζ^n` is collapsing for `(domN, f)` w.r.t. `(dom1, h)` and every `δ`-error 1-coordinate
protocol for `(dom1, h)` satisfies `B ≤ cCost ζ.jointDist`, then every `δ`-error `n`-coordinate
protocol `P` for `(domN, f)` satisfies `(n : ℝ) * B ≤ cCost ζ.powerDist P ≤ P.C`. -/
theorem kpw21_theorem10_cic_direct_sum {k n : Nat} {α D : Type}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype D] [DecidableEq D] [Nonempty D]
    (ζ : ProdCondDist k α D)
    (dom1 : (Fin k → α) → Prop) (h : (Fin k → α) → Bool)
    (domN : (Fin k → Fin n → α) → Prop) (f : (Fin k → Fin n → α) → Bool)
    {δ B : ℝ} (hcoll : IsCollapsing ζ dom1 h domN f)
    (h1 : ∀ Q : PubCoinProtocol k α, SolvesPromise Q dom1 h δ → B ≤ cCost ζ.jointDist Q)
    (P : PubCoinProtocol k (Fin n → α)) (hP : SolvesPromise P domN f δ) :
    (n : ℝ) * B ≤ cCost ζ.powerDist P ∧ (n : ℝ) * B ≤ (P.C : ℝ) := by
  have hsum : (n : ℝ) * B ≤ ∑ j : Fin n, cCost ζ.jointDist (embedCoordProto P ζ j) := by
    calc (n : ℝ) * B = ∑ _j : Fin n, B := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin n, cCost ζ.jointDist (embedCoordProto P ζ j) :=
          Finset.sum_le_sum fun j _ => h1 _ (embedCoordProto_solves P ζ dom1 h domN f hcoll hP j)
  have hds := hsum.trans (kpw21_theorem10_direct_sum P ζ)
  exact ⟨hds, hds.trans (kpw21_prop7_cCost_le_comm ζ.powerDist P)⟩

/-- Hamming weight of a `k`-player Boolean vector `y : Fin k → Bool`. -/
def boolWeight {k : Nat} (y : Fin k → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin k => y i = true).card

/-- Single-coordinate promise domain `L ⊆ {0, 1}^k` for `F_{l, k}`: weight `≤ 1` or weight `= l`. -/
def unitDisjValid (l k : Nat) (y : Fin k → Bool) : Prop :=
  boolWeight y ≤ 1 ∨ boolWeight y = l

/-- Single-coordinate primitive `F_{l, k} : L → Bool` (`true` iff weight `= l`, assuming `2 ≤ l`). -/
def unitDisjFn (l k : Nat) (y : Fin k → Bool) : Bool :=
  decide (l ≤ boolWeight y)

/-- **`Definition 11` (`MostlyDISJ_{n, l, k}` Promise Domain `L_n`):**
Either NO (`∀ ℓ, wt(col ℓ) ≤ 1`) or YES (`∃! ℓ*, wt(col ℓ*) = l ∧ ∀ ℓ ≠ ℓ*, wt(col ℓ) ≤ 1`). -/
def mostlyDisjValid (n l k : Nat) (X : Fin k → Fin n → Bool) : Prop :=
  (∀ ℓ : Fin n, boolWeight (fun i => X i ℓ) ≤ 1) ∨
    ∃ ℓStar : Fin n, boolWeight (fun i => X i ℓStar) = l ∧
      ∀ ℓ : Fin n, ℓ ≠ ℓStar → boolWeight (fun i => X i ℓ) ≤ 1

/-- **`Definition 11` (`MostlyDISJ_{n, l, k}` Output Function):**
`true` iff some coordinate has weight `≥ l` (OR-decomposition of `unitDisjFn l k`). -/
def mostlyDisjFn (n l k : Nat) (X : Fin k → Fin n → Bool) : Bool :=
  decide (∃ ℓ : Fin n, l ≤ boolWeight (fun i => X i ℓ))

/-- Hard single-coordinate distribution `μ₀` (`KPW '21` §3.1): `D` is uniform on `Fin k`, and
conditioned on `D = d`, player `d` receives a uniform bit while all `i ≠ d` receive `false`. -/
noncomputable def mostlyDisjUnitDist (k : Nat) [NeZero k] : ProdCondDist k Bool (Fin k) where
  dDist := unifProbDist (Fin k)
  partyDist d i := if i = d then unifProbDist Bool else diracProbDist false

/-- **`Equation (2)` Collapsing Witness:**
For `2 ≤ l`, `mostlyDisjUnitDist k` raised to the `n`-th power is a collapsing distribution for
`MostlyDISJ_{n, l, k}` with respect to `F_{l, k}`. -/
theorem mostlyDisj_eta0_collapsing {n l k : Nat} [NeZero k] (hl2 : 2 ≤ l) :
    IsCollapsing (mostlyDisjUnitDist k) (unitDisjValid l k) (unitDisjFn l k)
      (mostlyDisjValid n l k) (mostlyDisjFn n l k) := by
  intro j d X y hsupp hy
  dsimp only
  -- Every coordinate `ℓ ≠ j` in the support of `μ₀` has weight `≤ 1` (at most player `d ℓ` has `true`).
  have hwt_other : ∀ ℓ : Fin n, ℓ ≠ j → boolWeight (fun i => X i ℓ) ≤ 1 := by
    intro ℓ hne
    have hpos := (hsupp ℓ hne).2
    unfold ProdCondDist.condDist piProbDist mostlyDisjUnitDist at hpos
    dsimp only at hpos
    have hzero : ∀ i : Fin k, i ≠ d ℓ → X i ℓ = false := by
      intro i hid
      by_contra hnt
      have hti : X i ℓ = true := Bool.eq_true_of_not_eq_false hnt
      have hfac0 : (if i = d ℓ then unifProbDist Bool else diracProbDist false).p (X i ℓ) = 0 := by
        simp [hid, hti, diracProbDist]
      have hprod0 : (∏ i' : Fin k,
          (if i' = d ℓ then unifProbDist Bool else diracProbDist false).p (X i' ℓ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hfac0
      linarith
    have hsub : (Finset.univ.filter fun i : Fin k => X i ℓ = true) ⊆ {d ℓ} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_singleton]
      by_contra hid
      have := hzero i hid
      simp [this] at hi
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcol_at : ∀ ℓ : Fin n,
      (fun i => if ℓ = j then y i else X i ℓ) = if ℓ = j then y else (fun i => X i ℓ) := by
    intro ℓ; by_cases h : ℓ = j <;> simp [h]
  constructor
  · rcases hy with hy1 | hyl
    · left; intro ℓ; rw [hcol_at ℓ]; split_ifs with h
      · exact hy1
      · exact hwt_other ℓ h
    · right; refine ⟨j, by simp [hyl], fun ℓ hne => by simp [hne, hwt_other ℓ hne]⟩
  · unfold mostlyDisjFn unitDisjFn
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨ℓ, hℓ⟩
      rw [hcol_at ℓ] at hℓ
      by_cases hlj : ℓ = j
      · simpa [hlj] using hℓ
      · simp only [hlj, ↓reduceIte] at hℓ
        have := hwt_other ℓ hlj; omega
    · intro hyge; exact ⟨j, by simpa using hyge⟩

end DirectSumTheorem10

/-! ## Section 3: Tightened `4×` JS/Pinsker Single-Bit Lower Bound (`Lemma 17`) -/

section Lemma17AndJSPinsker

/-- Midpoint mixture distribution `M = (1 / 2) * (P + Q)`. -/
noncomputable def mixHalf {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ProbDist Ω where
  p ω := (P.p ω + Q.p ω) / 2
  nonneg ω := div_nonneg (add_nonneg (P.nonneg ω) (Q.nonneg ω)) (by norm_num)
  sum_one := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, P.sum_one, Q.sum_one]; norm_num

/-- True base-2 Jensen–Shannon divergence
`D_{JS, 2}(P, Q) = (realKL P M + realKL Q M) / (2 * Real.log 2)` where `M = mixHalf P Q`. -/
noncomputable def jsDiv2 {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ :=
  (realKL P (mixHalf P Q) + realKL Q (mixHalf P Q)) / (2 * Real.log 2)

/-- **Falsification Witness (`[KPW21-E1]` — Jeffreys vs. Jensen–Shannon Divergence):**
On disjoint Dirac distributions `P = dirac false` and `Q = dirac true`, true base-2
Jensen–Shannon divergence is finite and equals `1`, whereas `supp(P) ⊄ supp(Q)` (so the
published `Def 4` Jeffreys formula `(D_KL(P ‖ Q) + D_KL(Q ‖ P)) / 2` divides by zero). -/
theorem kpw21_e1_jeffreys_vs_js_counterexample :
    let P : ProbDist Bool := diracProbDist false
    let Q : ProbDist Bool := diracProbDist true
    (0 < P.p false ∧ Q.p false = 0) ∧
    (0 < Q.p true ∧ P.p true = 0) ∧
    jsDiv2 P Q = 1 := by
  dsimp only
  refine ⟨⟨by simp [diracProbDist], by simp [diracProbDist]⟩,
    ⟨by simp [diracProbDist], by simp [diracProbDist]⟩, ?_⟩
  unfold jsDiv2 realKL mixHalf diracProbDist
  dsimp only
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [Bool.true_eq_false, ↓reduceIte, lt_self_iff_false, zero_lt_one, zero_add, add_zero]
  norm_num
  field_simp [hln2]; norm_num

/-- `tvDist P (mixHalf P Q) = tvDist P Q / 2`. -/
theorem tvDist_mixHalf_left {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    tvDist P (mixHalf P Q) = tvDist P Q / 2 := by
  unfold tvDist mixHalf; dsimp only
  have hterm : ∀ ω : Ω, |P.p ω - (P.p ω + Q.p ω) / 2| = |P.p ω - Q.p ω| / 2 := fun ω => by
    rw [show P.p ω - (P.p ω + Q.p ω) / 2 = (P.p ω - Q.p ω) / 2 by ring, abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [hterm, ← Finset.sum_div]; ring

/-- `tvDist Q (mixHalf P Q) = tvDist P Q / 2`. -/
theorem tvDist_mixHalf_right {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    tvDist Q (mixHalf P Q) = tvDist P Q / 2 := by
  have hsym : mixHalf P Q = mixHalf Q P := by ext ω; unfold mixHalf; dsimp only; ring
  rw [hsym, tvDist_mixHalf_left]
  congr 1; unfold tvDist; simp_rw [abs_sub_comm]

/-- **Exact Identity: Base-2 Mutual Information of a Balanced Binary Mixture Equals `jsDiv2`:**
Anchored directly to `Dinur23HellingerAndMissingElementCore.mutualInfo2_eq_realKL_div`. -/
theorem mutualInfo2_binaryMixture_eq_jsDiv2 {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    mutualInfo2 (binaryMixtureJoint P Q) = jsDiv2 P Q := by
  rw [mutualInfo2_eq_realKL_div]
  have hfst : fstMarginal (binaryMixtureJoint P Q) = unifProbDist Bool := by
    ext b; unfold fstMarginal binaryMixtureJoint unifProbDist; dsimp only
    cases b <;> simp [← Finset.mul_sum, P.sum_one, Q.sum_one]
  have hsnd : sndMarginal (binaryMixtureJoint P Q) = mixHalf P Q := by
    ext ω; unfold sndMarginal binaryMixtureJoint mixHalf; dsimp only
    rw [Fintype.sum_bool]; simp; ring
  rw [hfst, hsnd]
  unfold jsDiv2 realKL prodProbDist unifProbDist
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hT : (∑ ω : Ω, if 0 < (binaryMixtureJoint P Q).p (true, ω) then
      (binaryMixtureJoint P Q).p (true, ω) *
        Real.log ((binaryMixtureJoint P Q).p (true, ω) /
          ((Fintype.card Bool : ℝ)⁻¹ * (mixHalf P Q).p ω)) else 0) =
      (1 / 2 : ℝ) * ∑ ω : Ω, if 0 < Q.p ω then Q.p ω * Real.log (Q.p ω / (mixHalf P Q).p ω) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [binaryMixtureJoint, ↓reduceIte, Fintype.card_bool, Nat.cast_ofNat]
    have hiff : 0 < (1 / 2 : ℝ) * Q.p ω ↔ 0 < Q.p ω := by constructor <;> intro h <;> linarith
    by_cases hq : 0 < Q.p ω
    · have hq' : 0 < (1 / 2 : ℝ) * Q.p ω := hiff.mpr hq
      simp only [hq, hq', ↓reduceIte]
      have hr : (1 / 2 : ℝ) * Q.p ω / ((2 : ℝ)⁻¹ * (mixHalf P Q).p ω) = Q.p ω / (mixHalf P Q).p ω := by
        have hm : 0 < (mixHalf P Q).p ω := by unfold mixHalf; dsimp only; linarith [P.nonneg ω]
        field_simp [hm.ne']
      rw [hr]; ring
    · have hq' : ¬(0 < (1 / 2 : ℝ) * Q.p ω) := fun h => hq (hiff.mp h)
      simp only [hq, hq', ↓reduceIte, mul_zero]
  have hF : (∑ ω : Ω, if 0 < (binaryMixtureJoint P Q).p (false, ω) then
      (binaryMixtureJoint P Q).p (false, ω) *
        Real.log ((binaryMixtureJoint P Q).p (false, ω) /
          ((Fintype.card Bool : ℝ)⁻¹ * (mixHalf P Q).p ω)) else 0) =
      (1 / 2 : ℝ) * ∑ ω : Ω, if 0 < P.p ω then P.p ω * Real.log (P.p ω / (mixHalf P Q).p ω) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [binaryMixtureJoint, Bool.false_eq_true, ↓reduceIte, Fintype.card_bool, Nat.cast_ofNat]
    have hiff : 0 < (1 / 2 : ℝ) * P.p ω ↔ 0 < P.p ω := by constructor <;> intro h <;> linarith
    by_cases hp : 0 < P.p ω
    · have hp' : 0 < (1 / 2 : ℝ) * P.p ω := hiff.mpr hp
      simp only [hp, hp', ↓reduceIte]
      have hr : (1 / 2 : ℝ) * P.p ω / ((2 : ℝ)⁻¹ * (mixHalf P Q).p ω) = P.p ω / (mixHalf P Q).p ω := by
        have hm : 0 < (mixHalf P Q).p ω := by unfold mixHalf; dsimp only; linarith [Q.nonneg ω]
        field_simp [hm.ne']
      rw [hr]; ring
    · have hp' : ¬(0 < (1 / 2 : ℝ) * P.p ω) := fun h => hp (hiff.mp h)
      simp only [hp, hp', ↓reduceIte, mul_zero]
  rw [hT, hF, div_mul_eq_div_div]; ring

/-- **`4×` Sharper Base-2 JS/Pinsker Inequality (`[KPW21-E1]`):**
Via `BassilySmithShuffleSeparationCore.pinsker_tv_sq_le_realKL`, proves
`(1 / 2) * tvDist P Q ^ 2 ≤ (1 / (2 * Real.log 2)) * tvDist P Q ^ 2 ≤ jsDiv2 P Q`
(strictly `4×` sharper than `KPW '21`'s `(1 / 8) * d_TV^2`). -/
theorem half_tvDist_sq_le_jsDiv2 {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    (1 / 2 : ℝ) * tvDist P Q ^ 2 ≤ jsDiv2 P Q ∧
      (1 / (2 * Real.log 2)) * tvDist P Q ^ 2 ≤ jsDiv2 P Q := by
  have hP : 2 * tvDist P (mixHalf P Q) ^ 2 ≤ realKL P (mixHalf P Q) :=
    pinsker_tv_sq_le_realKL P (mixHalf P Q) fun ω hp => by
      unfold mixHalf; dsimp only; linarith [Q.nonneg ω]
  have hQ : 2 * tvDist Q (mixHalf P Q) ^ 2 ≤ realKL Q (mixHalf P Q) :=
    pinsker_tv_sq_le_realKL Q (mixHalf P Q) fun ω hq => by
      unfold mixHalf; dsimp only; linarith [P.nonneg ω]
  rw [tvDist_mixHalf_left] at hP
  rw [tvDist_mixHalf_right] at hQ
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt1 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hsharp : (1 / (2 * Real.log 2)) * tvDist P Q ^ 2 ≤ jsDiv2 P Q := by
    unfold jsDiv2
    have hnum : tvDist P Q ^ 2 ≤ realKL P (mixHalf P Q) + realKL Q (mixHalf P Q) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 2 * Real.log 2)
    rw [one_div_mul_eq_div]; exact hdiv
  have hhalf : (1 / 2 : ℝ) * tvDist P Q ^ 2 ≤ (1 / (2 * Real.log 2)) * tvDist P Q ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨hhalf.trans hsharp, hsharp⟩

-- Helper: exact characterization of `cCost (mostlyDisjUnitDist k).jointDist P` as averaged `jsDiv2`.
private theorem cCost_unitDist_eq_avg_jsDiv2 {k : Nat} [NeZero k] (P : PubCoinProtocol k Bool) :
    cCost (mostlyDisjUnitDist k).jointDist P =
      (k : ℝ)⁻¹ * ∑ i : Fin k, ∑ r : P.PubCoin, P.pubDist.p r *
        jsDiv2 ((P.fixPub r).prot.transcriptDist (zeroInput k))
               ((P.fixPub r).prot.transcriptDist (basisInput i)) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast NeZero.pos k
  unfold cCost condMutualInfo2
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  have hsnd : (sndMarginal (protoCondJoint (P.fixPub r).prot (mostlyDisjUnitDist k).jointDist)).p i =
      (k : ℝ)⁻¹ := by
    unfold sndMarginal protoCondJoint ProdCondDist.jointDist ProdCondDist.condDist mostlyDisjUnitDist
    dsimp only
    rw [Fintype.sum_prod_type]
    have h1 : ∀ y : Fin k → Bool,
        (∑ τ : Fin (P.fixPub r).prot.C → Bool,
          (unifProbDist (Fin k)).p i * (piProbDist (fun _ => Bool)
            (fun j => if j = i then unifProbDist Bool else diracProbDist false)).p y *
            ((P.fixPub r).prot.transcriptDist y).p τ) =
        (unifProbDist (Fin k)).p i * (piProbDist (fun _ => Bool)
          (fun j => if j = i then unifProbDist Bool else diracProbDist false)).p y := by
      intro y; rw [← Finset.mul_sum, ((P.fixPub r).prot.transcriptDist y).sum_one, mul_one]
    simp_rw [h1]
    rw [← Finset.mul_sum, (piProbDist _ _).sum_one, mul_one]
    simp [unifProbDist]
  rw [hsnd]
  have hpos : 0 < (sndMarginal (protoCondJoint (P.fixPub r).prot (mostlyDisjUnitDist k).jointDist)).p i := by
    rw [hsnd]; positivity
  -- Identify `condFst ... i` with `binaryMixtureJoint` embedded on `{zeroInput k, basisInput i}`.
  have hmi : mutualInfo2 (condFst (protoCondJoint (P.fixPub r).prot (mostlyDisjUnitDist k).jointDist) i) =
      jsDiv2 ((P.fixPub r).prot.transcriptDist (zeroInput k))
             ((P.fixPub r).prot.transcriptDist (basisInput i)) := by
    rw [← mutualInfo2_binaryMixture_eq_jsDiv2]
    let emb : Bool → (Fin k → Bool) := fun b => if b then basisInput i else zeroInput k
    have hemb_inj : Function.Injective emb := by
      intro b₁ b₂ heq
      have h := congrFun heq i
      cases b₁ <;> cases b₂ <;> simp [emb, zeroInput, basisInput] at h ⊢
    -- Compute `condFst` masses directly and compare `mutualInfo2` sums.
    have hcf_p : ∀ y : Fin k → Bool, ∀ τ : Fin (P.fixPub r).prot.C → Bool,
        (condFst (protoCondJoint (P.fixPub r).prot (mostlyDisjUnitDist k).jointDist) i).p (y, τ) =
          if y = zeroInput k then
            (1 / 2 : ℝ) * ((P.fixPub r).prot.transcriptDist (zeroInput k)).p τ
          else if y = basisInput i then
            (1 / 2 : ℝ) * ((P.fixPub r).prot.transcriptDist (basisInput i)).p τ
          else 0 := by
      intro y τ
      rw [condFst_p_of_pos _ _ hpos, hsnd]
      dsimp only [protoCondJoint, ProdCondDist.jointDist, ProdCondDist.condDist,
        mostlyDisjUnitDist, piProbDist]
      have hu : (unifProbDist (Fin k)).p i = (k : ℝ)⁻¹ := by simp [unifProbDist]
      rw [hu, mul_assoc, mul_div_cancel_left₀ _ (inv_ne_zero hk_pos.ne')]
      have hpi : (∏ j : Fin k, (if j = i then unifProbDist Bool else diracProbDist false).p (y j)) =
          if y = zeroInput k ∨ y = basisInput i then (1 / 2 : ℝ) else 0 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hui : (if i = i then unifProbDist Bool else diracProbDist false).p (y i) = (2 : ℝ)⁻¹ := by
          simp [unifProbDist]
        rw [hui]
        have hrest : (∏ j ∈ Finset.univ.erase i,
            (if j = i then unifProbDist Bool else diracProbDist false).p (y j)) =
            if ∀ j : Fin k, j ≠ i → y j = false then 1 else 0 := by
          split_ifs with hall
          · refine Finset.prod_eq_one fun j hj => ?_
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [hne, diracProbDist, hall j hne]
          · push Not at hall; rcases hall with ⟨j₀, hj₀, hnt⟩
            refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩) ?_
            simp [hj₀, diracProbDist, hnt]
        rw [hrest]
        have hiff : (∀ j : Fin k, j ≠ i → y j = false) ↔ y = zeroInput k ∨ y = basisInput i := by
          constructor
          · intro hall
            cases hyi : y i
            · left; funext j; by_cases hji : j = i
              · subst hji; simp [zeroInput, hyi]
              · simp [zeroInput, hall j hji]
            · right; funext j; by_cases hji : j = i
              · subst hji; simp [basisInput, hyi]
              · simp [basisInput, hji, hall j hji]
          · rintro (rfl | rfl) j hne <;> simp [zeroInput, basisInput, hne]
        split_ifs with hall hdis1 hdis2
        · simp [one_div]
        · exact absurd (hiff.mp hall) hdis1
        · exact absurd (hiff.mpr hdis2) hall
        · simp
      rw [hpi]
      by_cases hy0 : y = zeroInput k
      · subst hy0; simp
      · by_cases hy1 : y = basisInput i
        · subst hy1; simp [hy0]
        · simp [hy0, hy1]
    have hne01 : zeroInput k ≠ basisInput i := fun h => by
      have := congrFun h i; simp [zeroInput, basisInput] at this
    -- Compare `mutualInfo2` sums over `{zeroInput k, basisInput i}` vs `Bool`.
    set J1 := condFst (protoCondJoint (P.fixPub r).prot (mostlyDisjUnitDist k).jointDist) i
    set J2 := binaryMixtureJoint ((P.fixPub r).prot.transcriptDist (zeroInput k))
      ((P.fixPub r).prot.transcriptDist (basisInput i))
    have hfst0 : (fstMarginal J1).p (zeroInput k) = 1 / 2 := by
      unfold fstMarginal; dsimp only
      simp only [J1, hcf_p, ↓reduceIte, ← Finset.mul_sum,
        ((P.fixPub r).prot.transcriptDist (zeroInput k)).sum_one, mul_one]
    have hfst1 : (fstMarginal J1).p (basisInput i) = 1 / 2 := by
      unfold fstMarginal; dsimp only
      simp only [J1, hcf_p, hne01.symm, ↓reduceIte, ← Finset.mul_sum,
        ((P.fixPub r).prot.transcriptDist (basisInput i)).sum_one, mul_one]
    have hsnd_eq : ∀ τ : Fin (P.fixPub r).prot.C → Bool, (sndMarginal J1).p τ = (sndMarginal J2).p τ := by
      intro τ
      unfold sndMarginal; dsimp only
      rw [Fintype.sum_bool]
      have hsub : (∑ y : Fin k → Bool, J1.p (y, τ)) =
          ∑ y ∈ ({zeroInput k, basisInput i} : Finset (Fin k → Bool)), J1.p (y, τ) := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro y _ hnot
        have h1 : y ≠ zeroInput k := fun h => hnot (by simp [h])
        have h2 : y ≠ basisInput i := fun h => hnot (by simp [h])
        rw [hcf_p y τ]; simp [h1, h2]
      rw [hsub, Finset.sum_pair hne01, hcf_p (zeroInput k) τ, hcf_p (basisInput i) τ]
      simp only [↓reduceIte, hne01.symm, J2, binaryMixtureJoint, Bool.false_eq_true]; ring
    have hfst2 : ∀ b : Bool, (fstMarginal J2).p b = 1 / 2 := by
      intro b; unfold fstMarginal J2 binaryMixtureJoint; dsimp only
      cases b <;> simp [← Finset.mul_sum, ((P.fixPub r).prot.transcriptDist _).sum_one]
    unfold mutualInfo2
    have hsum1 : (∑ y : Fin k → Bool, ∑ τ : Fin (P.fixPub r).prot.C → Bool,
        J1.p (y, τ) * Real.logb 2 (J1.p (y, τ) / ((fstMarginal J1).p y * (sndMarginal J1).p τ))) =
        ∑ y ∈ ({zeroInput k, basisInput i} : Finset (Fin k → Bool)),
          ∑ τ : Fin (P.fixPub r).prot.C → Bool,
            J1.p (y, τ) * Real.logb 2 (J1.p (y, τ) / ((fstMarginal J1).p y * (sndMarginal J1).p τ)) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hnot
      have h1 : y ≠ zeroInput k := fun h => hnot (by simp [h])
      have h2 : y ≠ basisInput i := fun h => hnot (by simp [h])
      refine Finset.sum_eq_zero fun τ _ => by rw [hcf_p y τ]; simp [h1, h2]
    rw [hsum1, Finset.sum_pair hne01, Fintype.sum_bool, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hcf_p (basisInput i) τ, hfst1, hsnd_eq τ, hfst2 true]
      simp only [hne01.symm, ↓reduceIte, J2, binaryMixtureJoint]
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hcf_p (zeroInput k) τ, hfst0, hsnd_eq τ, hfst2 false]
      simp only [↓reduceIte, J2, binaryMixtureJoint, Bool.false_eq_true]
  rw [hmi]; ring

/-- **Tightened `Lemma 17` (`4×` Sharper Base-2 Single-Bit Conditional Information Cost LB):**
For integer `1 ≤ l < k`, `c = l / k`, `0 ≤ δ`, and
`2 * δ ≤ (1 / 2) * Real.exp (-k / gammaC c)` (which holds for `δ = 0` and for all
`0 < δ` with `k ≤ gammaC c * Real.log (1 / (2 * Real.exp 1 * δ))`), every `δ`-error public-coin
protocol `P : PubCoinProtocol k Bool` for `F_{l, k}` satisfies:
`((1 - c) ^ 2) / 8 ≤ cCost (mostlyDisjUnitDist k).jointDist P` (and hence `((1 - c)^2) / 32 ≤ cCost`). -/
theorem kpw21_lemma17_single_bit_cCost_lb {l k : Nat} [NeZero k]
    (hl : 1 ≤ l) (hlk : l < k) {δ : ℝ}
    (hδ_hi : 2 * δ ≤ (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))))
    (P : PubCoinProtocol k Bool)
    (hP : SolvesPromise P (unitDisjValid l k) (unitDisjFn l k) δ) :
    ((1 - (l : ℝ) / (k : ℝ)) ^ 2) / 8 ≤ cCost (mostlyDisjUnitDist k).jointDist P ∧
      ((1 - (l : ℝ) / (k : ℝ)) ^ 2) / 32 ≤ cCost (mostlyDisjUnitDist k).jointDist P := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast NeZero.pos k
  -- Step 1: By contradiction via `Lemma 15` + `Lemma 16`, `∑ i, tvDist(0, e_i) > (k - l) / 2`.
  have hsum_tv : ((k - l : Nat) : ℝ) / 2 <
      ∑ i : Fin k, tvDist (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i)) := by
    by_contra hle
    push Not at hle
    have hmean : ∑ i : Fin k, probEvent (pubCleanSimDist P (zeroInput k)) (fun t => t.2.2 i = true) ≤
        ((k - l : Nat) : ℝ) / 2 := by
      have heq : ∀ i : Fin k, probEvent (pubCleanSimDist P (zeroInput k)) (fun t => t.2.2 i = true) =
          tvDist (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i)) :=
        fun i => kpw21_lemma15_pub_obs_eq_tv P i
      simp_rw [heq]; exact hle
    obtain ⟨S, hScard, _, hSexp, _⟩ := kpw21_lemma16_correlated_zero_subset hl hlk
      (pubCleanSimDist P (zeroInput k)) (fun i t => t.2.2 i) hmean
    have hcoup := pubCleanSim_tv_eSet_le_one_sub_noObs P S
    -- Evaluate `P` on `zeroInput k` (`false`) and `setInput S` (`true`).
    have h0_valid : unitDisjValid l k (zeroInput k) := by
      left; unfold boolWeight zeroInput; simp
    have h0_fn : unitDisjFn l k (zeroInput k) = false := by
      unfold unitDisjFn boolWeight zeroInput; simp [show ¬(l ≤ 0) by omega]
    have hS_wt : boolWeight (setInput S) = l := by
      unfold boolWeight setInput
      have hfilt : (Finset.univ.filter fun i : Fin k => decide (i ∈ S) = true) = S := by
        ext i; simp
      rw [hfilt, hScard]
    have hS_valid : unitDisjValid l k (setInput S) := Or.inr hS_wt
    have hS_fn : unitDisjFn l k (setInput S) = true := by
      unfold unitDisjFn; rw [hS_wt]; simp
    have h0_acc := hP (zeroInput k) h0_valid; rw [h0_fn] at h0_acc
    have hS_acc := hP (setInput S) hS_valid; rw [hS_fn] at hS_acc
    have hdist := one_sub_two_delta_le_tvDist_of_distinguish P (zeroInput k) (setInput S) h0_acc hS_acc
    linarith
  -- Step 2: Apply `half_tvDist_sq_le_jsDiv2` + Cauchy–Schwarz over `(r, i)`.
  have havg_ge : (1 - (l : ℝ) / (k : ℝ)) / 2 ≤
      (k : ℝ)⁻¹ * ∑ i : Fin k,
        tvDist (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i)) := by
    have hkl : ((k - l : Nat) : ℝ) / (k : ℝ) = 1 - (l : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hlk)]; field_simp [hk_pos.ne']
    rw [← hkl, div_div, mul_comm (k : ℝ) 2, ← div_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum_tv.le hk_pos.le
  have hcs_r : ∀ i : Fin k,
      (1 / 2 : ℝ) * tvDist (fullTranscriptDist P (zeroInput k))
          (fullTranscriptDist P (basisInput i)) ^ 2 ≤
      ∑ r : P.PubCoin, P.pubDist.p r *
        jsDiv2 ((P.fixPub r).prot.transcriptDist (zeroInput k))
               ((P.fixPub r).prot.transcriptDist (basisInput i)) := by
    intro i
    have htv_eq : tvDist (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i)) =
        ∑ r : P.PubCoin, P.pubDist.p r *
          tvDist ((P.fixPub r).prot.transcriptDist (zeroInput k))
                 ((P.fixPub r).prot.transcriptDist (basisInput i)) := by
      unfold fullTranscriptDist; exact tvDist_jointProbDist_same_fst _ _ _
    -- Jensen/Cauchy–Schwarz for `∑ r, p_r * a_r^2 ≥ (∑ r, p_r * a_r)^2`.
    have hjensen_r : (∑ r : P.PubCoin, P.pubDist.p r *
        tvDist ((P.fixPub r).prot.transcriptDist (zeroInput k))
               ((P.fixPub r).prot.transcriptDist (basisInput i))) ^ 2 ≤
        ∑ r : P.PubCoin, P.pubDist.p r *
          tvDist ((P.fixPub r).prot.transcriptDist (zeroInput k))
                 ((P.fixPub r).prot.transcriptDist (basisInput i)) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset P.PubCoin)
        (fun r => Real.sqrt (P.pubDist.p r))
        (fun r => Real.sqrt (P.pubDist.p r) *
          tvDist ((P.fixPub r).prot.transcriptDist (zeroInput k))
                 ((P.fixPub r).prot.transcriptDist (basisInput i)))
      have hL : (∑ r : P.PubCoin, Real.sqrt (P.pubDist.p r) *
          (Real.sqrt (P.pubDist.p r) *
            tvDist ((P.fixPub r).prot.transcriptDist (zeroInput k))
                   ((P.fixPub r).prot.transcriptDist (basisInput i)))) =
          ∑ r : P.PubCoin, P.pubDist.p r *
            tvDist ((P.fixPub r).prot.transcriptDist (zeroInput k))
                   ((P.fixPub r).prot.transcriptDist (basisInput i)) :=
        Finset.sum_congr rfl fun r _ => by rw [← mul_assoc, Real.mul_self_sqrt (P.pubDist.nonneg r)]
      have hR1 : ∑ r : P.PubCoin, Real.sqrt (P.pubDist.p r) ^ 2 = 1 := by
        calc ∑ r : P.PubCoin, Real.sqrt (P.pubDist.p r) ^ 2
            = ∑ r : P.PubCoin, P.pubDist.p r :=
                Finset.sum_congr rfl fun r _ => Real.sq_sqrt (P.pubDist.nonneg r)
          _ = 1 := P.pubDist.sum_one
      have hR2 : ∑ r : P.PubCoin, (Real.sqrt (P.pubDist.p r) *
          tvDist ((P.fixPub r).prot.transcriptDist (zeroInput k))
                 ((P.fixPub r).prot.transcriptDist (basisInput i))) ^ 2 =
          ∑ r : P.PubCoin, P.pubDist.p r *
            tvDist ((P.fixPub r).prot.transcriptDist (zeroInput k))
                   ((P.fixPub r).prot.transcriptDist (basisInput i)) ^ 2 :=
        Finset.sum_congr rfl fun r _ => by rw [mul_pow, Real.sq_sqrt (P.pubDist.nonneg r)]
      rw [hL, hR1, hR2, one_mul] at hcs; exact hcs
    calc (1 / 2 : ℝ) * tvDist (fullTranscriptDist P (zeroInput k))
            (fullTranscriptDist P (basisInput i)) ^ 2
        = (1 / 2 : ℝ) * (∑ r : P.PubCoin, P.pubDist.p r *
            tvDist ((P.fixPub r).prot.transcriptDist (zeroInput k))
                   ((P.fixPub r).prot.transcriptDist (basisInput i))) ^ 2 := by rw [htv_eq]
      _ ≤ (1 / 2 : ℝ) * ∑ r : P.PubCoin, P.pubDist.p r *
            tvDist ((P.fixPub r).prot.transcriptDist (zeroInput k))
                   ((P.fixPub r).prot.transcriptDist (basisInput i)) ^ 2 :=
            mul_le_mul_of_nonneg_left hjensen_r (by norm_num)
      _ = ∑ r : P.PubCoin, P.pubDist.p r *
            ((1 / 2 : ℝ) * tvDist ((P.fixPub r).prot.transcriptDist (zeroInput k))
              ((P.fixPub r).prot.transcriptDist (basisInput i)) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ r : P.PubCoin, P.pubDist.p r *
            jsDiv2 ((P.fixPub r).prot.transcriptDist (zeroInput k))
                   ((P.fixPub r).prot.transcriptDist (basisInput i)) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
              (half_tvDist_sq_le_jsDiv2 _ _).1 (P.pubDist.nonneg r)
  -- Cauchy–Schwarz over `i : Fin k`.
  have hcs_i : ((k : ℝ)⁻¹ * ∑ i : Fin k,
      tvDist (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i))) ^ 2 ≤
      (k : ℝ)⁻¹ * ∑ i : Fin k,
        tvDist (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i)) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun _ => (1 : ℝ))
      (fun i => tvDist (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i)))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
    rw [mul_pow, inv_pow, sq]
    have hdiv := div_le_div_of_nonneg_right hcs (by positivity : 0 ≤ (k : ℝ) ^ 2)
    have hL : (∑ i : Fin k, tvDist (fullTranscriptDist P (zeroInput k))
        (fullTranscriptDist P (basisInput i))) ^ 2 / (k : ℝ) ^ 2 =
        ((k : ℝ) * (k : ℝ))⁻¹ * (∑ i : Fin k, tvDist (fullTranscriptDist P (zeroInput k))
          (fullTranscriptDist P (basisInput i))) ^ 2 := by field_simp [hk_pos.ne']
    have hR : (k : ℝ) * (∑ i : Fin k, tvDist (fullTranscriptDist P (zeroInput k))
        (fullTranscriptDist P (basisInput i)) ^ 2) / (k : ℝ) ^ 2 =
        (k : ℝ)⁻¹ * ∑ i : Fin k, tvDist (fullTranscriptDist P (zeroInput k))
          (fullTranscriptDist P (basisInput i)) ^ 2 := by field_simp [hk_pos.ne']
    linarith
  have hmain : ((1 - (l : ℝ) / (k : ℝ)) ^ 2) / 8 ≤ cCost (mostlyDisjUnitDist k).jointDist P := by
    rw [cCost_unitDist_eq_avg_jsDiv2]
    have h1c_nn : 0 ≤ (1 - (l : ℝ) / (k : ℝ)) / 2 := by
      have hlt : (l : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast hlk)
      linarith
    have hsq := pow_le_pow_left₀ h1c_nn havg_ge 2
    have hsum_le : (1 / 2 : ℝ) * ((k : ℝ)⁻¹ * ∑ i : Fin k,
        tvDist (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i)) ^ 2) ≤
        (k : ℝ)⁻¹ * ∑ i : Fin k, ∑ r : P.PubCoin, P.pubDist.p r *
          jsDiv2 ((P.fixPub r).prot.transcriptDist (zeroInput k))
                 ((P.fixPub r).prot.transcriptDist (basisInput i)) := by
      rw [← mul_assoc, mul_comm (1 / 2 : ℝ) (k : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcs_r i) (by positivity)
    linarith
  exact ⟨hmain, by linarith [sq_nonneg (1 - (l : ℝ) / (k : ℝ))]⟩

/-- Convenience corollary: `k ≤ gammaC c * Real.log (1 / (2 * Real.exp 1 * δ))` implies the
guard `2 * δ ≤ (1 / 2) * Real.exp (-k / gammaC c)` of `kpw21_lemma17_single_bit_cCost_lb`. -/
theorem k_le_gammaC_log_implies_delta_guard {l k : Nat} (hl : 1 ≤ l) (hlk : l < k)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hk_le : (k : ℝ) ≤ gammaC ((l : ℝ) / (k : ℝ)) * Real.log (1 / (2 * Real.exp 1 * δ))) :
    2 * δ ≤ (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))) := by
  set c : ℝ := (l : ℝ) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hc0 : 0 < c := div_pos (by exact_mod_cast (by omega : 0 < l)) hk_pos
  have hc1 : c < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast hlk)
  have hgc : 0 < gammaC c := gammaC_pos hc0 hc1
  have hdiv : (k : ℝ) / gammaC c ≤ Real.log (1 / (2 * Real.exp 1 * δ)) :=
    (div_le_iff₀ hgc).mpr (by linarith)
  have hexp_le : Real.exp ((k : ℝ) / gammaC c) ≤ 1 / (2 * Real.exp 1 * δ) := by
    calc Real.exp ((k : ℝ) / gammaC c)
        ≤ Real.exp (Real.log (1 / (2 * Real.exp 1 * δ))) := Real.exp_le_exp.mpr hdiv
      _ = 1 / (2 * Real.exp 1 * δ) := Real.exp_log (by positivity)
  have hneg : 2 * Real.exp 1 * δ ≤ Real.exp (-(k : ℝ) / gammaC c) := by
    rw [neg_div, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 * Real.exp 1 * δ)
    rw [mul_one_div_cancel (by positivity)] at hmul
    exact hmul
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith

end Lemma17AndJSPinsker

/-! ## Section 4: `Theorem 18` & Repaired `(4δ(1-δ))^{r/2}` Amplification `Theorem 1` -/

section Theorem18AndTheorem1

/-- **`Theorem 18` (High-Probability & Deterministic `MostlyDISJ` Lower Bound):**
For `1 ≤ n`, `2 ≤ l < k`, `c = l / k`, and `2 * δ ≤ (1 / 2) * Real.exp (-k / gammaC c)`
(in particular `δ = 0`, or `0 < δ` with `k ≤ gammaC c * log(1 / (2 e δ))`), EVERY `δ`-error
public-coin blackboard protocol `P : PubCoinProtocol k (Fin n → Bool)` for `MostlyDISJ_{n, l, k}`
satisfies:
`((1 - c)^2 / 8) * n ≤ cCost η₀ P ≤ P.C`. -/
theorem kpw21_theorem18_high_prob_mostlydisj_lb {n l k : Nat} [NeZero k]
    (hl2 : 2 ≤ l) (hlk : l < k) {δ : ℝ}
    (hδ_hi : 2 * δ ≤ (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))))
    (P : PubCoinProtocol k (Fin n → Bool))
    (hP : SolvesPromise P (mostlyDisjValid n l k) (mostlyDisjFn n l k) δ) :
    (n : ℝ) * (((1 - (l : ℝ) / (k : ℝ)) ^ 2) / 8) ≤
      cCost (mostlyDisjUnitDist k).powerDist P ∧
    (n : ℝ) * (((1 - (l : ℝ) / (k : ℝ)) ^ 2) / 8) ≤ (P.C : ℝ) :=
  kpw21_theorem10_cic_direct_sum (mostlyDisjUnitDist k)
    (unitDisjValid l k) (unitDisjFn l k) (mostlyDisjValid n l k) (mostlyDisjFn n l k)
    (mostlyDisj_eta0_collapsing hl2)
    (fun Q hQ => (kpw21_lemma17_single_bit_cCost_lb (by omega) hlk hδ_hi Q hQ).1)
    P hP

/-- **Falsification Counterexample (`[KPW21-E5]` — `(4δ)^{r/2}` Divergence at `δ = 1 / 3`):**
Published `Theorem 1` bounds majority-vote error by `(4 * δ)^{r / 2}`, which exceeds `1` and
diverges to `+∞` at standard bounded error `δ = 1 / 3` (`4 * (1 / 3) = 4 / 3 > 1`), whereas the
repaired base `4 * δ * (1 - δ) = 8 / 9 < 1` decays geometrically. -/
theorem kpw21_e5_four_delta_divergence_counterexample :
    let δ : ℝ := 1 / 3
    (4 * δ = 4 / 3) ∧ (1 < 4 * δ) ∧
    (4 * δ * (1 - δ) = 8 / 9) ∧ (4 * δ * (1 - δ) < 1) ∧
    (∀ M : ℝ, ∃ m : Nat, M < (4 * δ) ^ m) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun M => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max M 0 * 3)
  refine ⟨m, ?_⟩
  have hbern : (1 : ℝ) + (m : ℝ) * (1 / 3 : ℝ) ≤ (1 + (1 / 3 : ℝ)) ^ m :=
    one_add_mul_le_pow (by norm_num) m
  have h43 : (4 * (1 / 3 : ℝ)) ^ m = (1 + (1 / 3 : ℝ)) ^ m := by norm_num
  rw [h43]
  have hM : M ≤ max M 0 := le_max_left M 0
  linarith

/-- **Repaired Sharp Binomial Majority Tail Bound (Odd `r = 2 * m + 1`):**
For `0 ≤ δ ≤ 1 / 2` and any `m : Nat`, the probability that at least `m + 1` out of `2 * m + 1`
independent `Bernoulli(δ)` trials fail is at most `δ * (4 * δ * (1 - δ)) ^ m ≤ (1 / 2) * (4 * δ * (1 - δ)) ^ m`. -/
theorem binomial_majority_tail_le_odd (m : Nat) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ12 : δ ≤ 1 / 2) :
    ∑ j ∈ (Finset.range (2 * m + 2)).filter (fun j => m + 1 ≤ j),
      (Nat.choose (2 * m + 1) j : ℝ) * δ ^ j * (1 - δ) ^ (2 * m + 1 - j) ≤
      δ * (4 * δ * (1 - δ)) ^ m := by
  have hδle : δ ≤ 1 - δ := by linarith
  have hterm : ∀ j ∈ (Finset.range (2 * m + 2)).filter (fun j => m + 1 ≤ j),
      (Nat.choose (2 * m + 1) j : ℝ) * δ ^ j * (1 - δ) ^ (2 * m + 1 - j) ≤
        (Nat.choose (2 * m + 1) j : ℝ) * (δ ^ (m + 1) * (1 - δ) ^ m) := by
    intro j hj
    have hj_lt : j < 2 * m + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj_ge : m + 1 ≤ j := (Finset.mem_filter.mp hj).2
    have hpow : δ ^ j * (1 - δ) ^ (2 * m + 1 - j) ≤ δ ^ (m + 1) * (1 - δ) ^ m := by
      have hexp1 : j = (m + 1) + (j - (m + 1)) := by omega
      have hexp2 : (j - (m + 1)) + (2 * m + 1 - j) = m := by omega
      calc δ ^ j * (1 - δ) ^ (2 * m + 1 - j)
          = δ ^ (m + 1) * (δ ^ (j - (m + 1)) * (1 - δ) ^ (2 * m + 1 - j)) := by
              rw [show δ ^ j = δ ^ (m + 1) * δ ^ (j - (m + 1)) by
                conv_lhs => rw [hexp1, pow_add]]
              ring
        _ ≤ δ ^ (m + 1) * ((1 - δ) ^ (j - (m + 1)) * (1 - δ) ^ (2 * m + 1 - j)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hδ0 hδle _) (pow_nonneg (by linarith) _)) (pow_nonneg hδ0 _)
        _ = δ ^ (m + 1) * (1 - δ) ^ m := by rw [← pow_add, hexp2]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hsum_ch : ∑ j ∈ (Finset.range (2 * m + 2)).filter (fun j => m + 1 ≤ j),
      (Nat.choose (2 * m + 1) j : ℝ) = (4 : ℝ) ^ m := by
    have htot : ∑ j ∈ Finset.range (2 * m + 2), (Nat.choose (2 * m + 1) j : ℝ) =
        (2 : ℝ) ^ (2 * m + 1) := by
      have hnat := Nat.sum_range_choose (2 * m + 1)
      exact_mod_cast hnat
    let hi := (Finset.range (2 * m + 2)).filter (fun j => m + 1 ≤ j)
    let lo := (Finset.range (2 * m + 2)).filter (fun j => ¬(m + 1 ≤ j))
    have hdisj : Disjoint hi lo := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hun : hi ∪ lo = Finset.range (2 * m + 2) := by
      ext j; simp only [hi, lo, Finset.mem_union, Finset.mem_filter]; tauto
    have hsym : ∑ j ∈ hi, (Nat.choose (2 * m + 1) j : ℝ) =
        ∑ j ∈ lo, (Nat.choose (2 * m + 1) j : ℝ) := by
      refine Finset.sum_bij (fun j _ => 2 * m + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have h2 := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
        omega
      · intro j hj
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have h2 := (Finset.mem_filter.mp hj).2
        exact ⟨2 * m + 1 - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
          by omega⟩
      · intro j hj
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        rw [Nat.choose_symm (by omega)]
    have hadd := Finset.sum_union hdisj (f := fun j => (Nat.choose (2 * m + 1) j : ℝ))
    rw [hun, htot, ← hsym] at hadd
    have hpow2 : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
      rw [pow_succ, pow_mul]; norm_num; ring
    linarith
  calc ∑ j ∈ (Finset.range (2 * m + 2)).filter (fun j => m + 1 ≤ j),
        (Nat.choose (2 * m + 1) j : ℝ) * δ ^ j * (1 - δ) ^ (2 * m + 1 - j)
      ≤ ∑ j ∈ (Finset.range (2 * m + 2)).filter (fun j => m + 1 ≤ j),
        (Nat.choose (2 * m + 1) j : ℝ) * (δ ^ (m + 1) * (1 - δ) ^ m) :=
          Finset.sum_le_sum hterm
    _ = (4 : ℝ) ^ m * (δ ^ (m + 1) * (1 - δ) ^ m) := by rw [← Finset.sum_mul, hsum_ch]
    _ = δ * (4 * δ * (1 - δ)) ^ m := by rw [pow_succ, mul_pow, mul_pow]; ring

/-- **Repaired General-`r` Binomial Majority Tail Bound (`(4δ(1-δ))^{r/2}`):**
For any `r ≥ 1` and `0 ≤ δ ≤ 1 / 2`,
`∑_{j : 2j ≥ r} C(r, j) δ^j (1 - δ)^{r - j} ≤ (Real.sqrt (4 * δ * (1 - δ))) ^ r`. -/
theorem binomial_majority_tail_le_rpow (r : Nat) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ12 : δ ≤ 1 / 2) :
    ∑ j ∈ (Finset.range (r + 1)).filter (fun j => r ≤ 2 * j),
      (Nat.choose r j : ℝ) * δ ^ j * (1 - δ) ^ (r - j) ≤
      (Real.sqrt (4 * δ * (1 - δ))) ^ r := by
  have hδle : δ ≤ 1 - δ := by linarith
  let s : ℝ := Real.sqrt (δ * (1 - δ))
  have hs_sq : s ^ 2 = δ * (1 - δ) := Real.sq_sqrt (mul_nonneg hδ0 (by linarith))
  have hterm : ∀ j ∈ (Finset.range (r + 1)).filter (fun j => r ≤ 2 * j),
      (Nat.choose r j : ℝ) * δ ^ j * (1 - δ) ^ (r - j) ≤ (Nat.choose r j : ℝ) * s ^ r := by
    intro j hj
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have h2j : r ≤ 2 * j := (Finset.mem_filter.mp hj).2
    have hpow : δ ^ j * (1 - δ) ^ (r - j) ≤ s ^ r := by
      have hsq_le : (δ ^ j * (1 - δ) ^ (r - j)) ^ 2 ≤ (s ^ r) ^ 2 := by
        rw [mul_pow, ← pow_mul δ j 2, ← pow_mul (1 - δ) (r - j) 2, ← pow_mul s r 2,
          mul_comm r 2, pow_mul s 2 r, hs_sq, mul_pow]
        have he1 : j * 2 = r + (2 * j - r) := by omega
        have he2 : (2 * j - r) + (r - j) * 2 = r := by omega
        calc δ ^ (j * 2) * (1 - δ) ^ ((r - j) * 2)
            = δ ^ r * (δ ^ (2 * j - r) * (1 - δ) ^ ((r - j) * 2)) := by
                rw [show δ ^ (j * 2) = δ ^ r * δ ^ (2 * j - r) by rw [he1, pow_add]]; ring
          _ ≤ δ ^ r * ((1 - δ) ^ (2 * j - r) * (1 - δ) ^ ((r - j) * 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ hδ0 hδle _) (pow_nonneg (by linarith) _)) (pow_nonneg hδ0 _)
          _ = δ ^ r * (1 - δ) ^ r := by rw [← pow_add, he2]
      have hnn1 : 0 ≤ δ ^ j * (1 - δ) ^ (r - j) := mul_nonneg (pow_nonneg hδ0 _) (pow_nonneg (by linarith) _)
      have hnn2 : 0 ≤ s ^ r := pow_nonneg (Real.sqrt_nonneg _) _
      nlinarith [sq_nonneg (s ^ r - δ ^ j * (1 - δ) ^ (r - j))]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hsum_le : ∑ j ∈ (Finset.range (r + 1)).filter (fun j => r ≤ 2 * j), (Nat.choose r j : ℝ) ≤
      (2 : ℝ) ^ r := by
    calc ∑ j ∈ (Finset.range (r + 1)).filter (fun j => r ≤ 2 * j), (Nat.choose r j : ℝ)
        ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ r := by exact_mod_cast Nat.sum_range_choose r
  have h2s : 2 * s = Real.sqrt (4 * δ * (1 - δ)) := by
    dsimp only [s]
    conv_rhs =>
      rw [show 4 * δ * (1 - δ) = 4 * (δ * (1 - δ)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  calc ∑ j ∈ (Finset.range (r + 1)).filter (fun j => r ≤ 2 * j),
        (Nat.choose r j : ℝ) * δ ^ j * (1 - δ) ^ (r - j)
      ≤ ∑ j ∈ (Finset.range (r + 1)).filter (fun j => r ≤ 2 * j), (Nat.choose r j : ℝ) * s ^ r :=
          Finset.sum_le_sum hterm
    _ = (∑ j ∈ (Finset.range (r + 1)).filter (fun j => r ≤ 2 * j), (Nat.choose r j : ℝ)) * s ^ r := by
          rw [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ r * s ^ r := mul_le_mul_of_nonneg_right hsum_le (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = (2 * s) ^ r := (mul_pow 2 s r).symm
    _ = (Real.sqrt (4 * δ * (1 - δ))) ^ r := by rw [h2s]

/-- Majority-vote Boolean predicate on `Fin (2 * m + 1) → Bool`: `true` iff at least `m + 1`
entries are `true`. -/
def majorityBool {m : Nat} (v : Fin (2 * m + 1) → Bool) : Bool :=
  decide (m + 1 ≤ (Finset.univ.filter fun i : Fin (2 * m + 1) => v i = true).card)

-- Monotonicity of independent Bernoulli failure count: if each trial fails w.p. `q ≤ δ`, then
-- `Pr[majorityBool v ≠ target] ≤ δ * (4 * δ * (1 - δ)) ^ m`.
private theorem prodSeq_majority_err_le (m : Nat) (target : Bool)
    (D : ProbDist Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ12 : δ ≤ 1 / 2)
    (herr : probEvent D (fun b => b ≠ target) ≤ δ) :
    probEvent (prodSeqProbDist Bool (2 * m + 1) (fun _ => D))
      (fun v => majorityBool v ≠ target) ≤ δ * (4 * δ * (1 - δ)) ^ m := by
  classical
  set q : ℝ := probEvent D (fun b => b ≠ target)
  have hq0 : 0 ≤ q := probEvent_nonneg D _
  have hq1 : q ≤ 1 := probEvent_le_one D _
  have hD_bad : D.p (!target) = q := by
    unfold q probEvent; rw [Fintype.sum_bool]
    cases target <;> simp
  have hD_good : D.p target = 1 - q := by
    have hsum := D.sum_one; rw [Fintype.sum_bool] at hsum
    cases target <;> simp only [Bool.not_true, Bool.not_false] at hD_bad <;> linarith
  -- Partition `v` by the number `j` of coordinates where `v i ≠ target`.
  have hmaj_imp : ∀ v : Fin (2 * m + 1) → Bool,
      majorityBool v ≠ target →
        m + 1 ≤ (Finset.univ.filter fun i : Fin (2 * m + 1) => v i ≠ target).card := by
    intro v hne
    unfold majorityBool at hne
    cases target
    · -- `target = false`, so `majorityBool v = true`, i.e. `m + 1 ≤ #{v i = true}`.
      have ht : decide (m + 1 ≤ (Finset.univ.filter fun i : Fin (2 * m + 1) => v i = true).card) = true :=
        Bool.eq_true_of_not_eq_false hne
      have hge := of_decide_eq_true ht
      have heq : (Finset.univ.filter fun i : Fin (2 * m + 1) => v i ≠ false) =
          Finset.univ.filter fun i : Fin (2 * m + 1) => v i = true := by
        ext i; simp
      rwa [heq]
    · -- `target = true`, so `majorityBool v = false`, i.e. `#{v i = true} ≤ m`, so `#{v i ≠ true} ≥ m + 1`.
      have hf : decide (m + 1 ≤ (Finset.univ.filter fun i : Fin (2 * m + 1) => v i = true).card) = false :=
        Bool.eq_false_iff.mpr hne
      have hlt : (Finset.univ.filter fun i : Fin (2 * m + 1) => v i = true).card < m + 1 :=
        Nat.lt_of_not_ge (of_decide_eq_false hf)
      have hsum_c : (Finset.univ.filter fun i : Fin (2 * m + 1) => v i = true).card +
          (Finset.univ.filter fun i : Fin (2 * m + 1) => v i ≠ true).card = 2 * m + 1 := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * m + 1) => v i = true)
            (Finset.univ.filter fun i : Fin (2 * m + 1) => v i ≠ true) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hun : (Finset.univ.filter fun i : Fin (2 * m + 1) => v i = true) ∪
            (Finset.univ.filter fun i : Fin (2 * m + 1) => v i ≠ true) = Finset.univ := by
          ext i; simp
        have h := Finset.card_union_of_disjoint hdisj
        rw [hun, Finset.card_univ, Fintype.card_fin] at h; exact h.symm
      omega
  -- Express `Pr[#{v i ≠ target} ≥ m + 1]` as the exact binomial sum with parameter `q`.
  have hbinom_eq : probEvent (prodSeqProbDist Bool (2 * m + 1) (fun _ => D))
      (fun v => m + 1 ≤ (Finset.univ.filter fun i : Fin (2 * m + 1) => v i ≠ target).card) =
      ∑ j ∈ (Finset.range (2 * m + 2)).filter (fun j => m + 1 ≤ j),
        (Nat.choose (2 * m + 1) j : ℝ) * q ^ j * (1 - q) ^ (2 * m + 1 - j) := by
    let S_of (v : Fin (2 * m + 1) → Bool) : Finset (Fin (2 * m + 1)) :=
      Finset.univ.filter fun i => v i ≠ target
    let v_of (S : Finset (Fin (2 * m + 1))) : Fin (2 * m + 1) → Bool :=
      fun i => if i ∈ S then !target else target
    let eS : (Fin (2 * m + 1) → Bool) ≃ Finset (Fin (2 * m + 1)) :=
      { toFun := S_of
        invFun := v_of
        left_inv := fun v => by
          funext i; dsimp only [S_of, v_of]
          by_cases h : v i ≠ target
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, ↓reduceIte]
            cases target <;> cases hv : v i <;> simp [hv] at h ⊢
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, ↓reduceIte]
            exact (not_not.mp h).symm
        right_inv := fun S => by
          ext i; simp [S_of, v_of] }
    unfold probEvent
    rw [Fintype.sum_equiv eS _ (fun S => if m + 1 ≤ S.card then
        q ^ S.card * (1 - q) ^ (2 * m + 1 - S.card) else 0) (fun v => by
      change (if m + 1 ≤ (S_of v).card then (prodSeqProbDist Bool (2 * m + 1) (fun _ => D)).p v else 0) =
        if m + 1 ≤ (S_of v).card then q ^ (S_of v).card * (1 - q) ^ (2 * m + 1 - (S_of v).card) else 0
      congr 1
      rw [prodSeqProbDist_p_eq]
      have hpart : (∏ i : Fin (2 * m + 1), D.p (v i)) =
          (∏ i ∈ S_of v, D.p (v i)) * (∏ i ∈ Finset.univ \ S_of v, D.p (v i)) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [hpart]
      have h1 : ∏ i ∈ S_of v, D.p (v i) = q ^ (S_of v).card := by
        calc ∏ i ∈ S_of v, D.p (v i)
            = ∏ _i ∈ S_of v, q := Finset.prod_congr rfl fun i hi => by
                have hne : v i ≠ target := (Finset.mem_filter.mp hi).2
                have hv : v i = !target := by cases target <;> cases h : v i <;> simp [h] at hne ⊢
                rw [hv, hD_bad]
          _ = q ^ (S_of v).card := by rw [Finset.prod_const]
      have h2 : ∏ i ∈ Finset.univ \ S_of v, D.p (v i) = (1 - q) ^ (2 * m + 1 - (S_of v).card) := by
        calc ∏ i ∈ Finset.univ \ S_of v, D.p (v i)
            = ∏ _i ∈ Finset.univ \ S_of v, (1 - q) := Finset.prod_congr rfl fun i hi => by
                have heq : v i = target := by
                  have hnot := (Finset.mem_sdiff.mp hi).2
                  simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
                  exact hnot
                rw [heq, hD_good]
          _ = (1 - q) ^ (Finset.univ \ S_of v).card := by rw [Finset.prod_const]
          _ = (1 - q) ^ (2 * m + 1 - (S_of v).card) := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      rw [h1, h2])]
    -- Group subsets `S : Finset (Fin (2 * m + 1))` by cardinality `j = S.card`.
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * m + 2))
      (g := Finset.card) (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ S)))]
    have hmove : ∀ j ∈ Finset.range (2 * m + 2),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * m + 1)) => S.card = j),
          if m + 1 ≤ S.card then q ^ S.card * (1 - q) ^ (2 * m + 1 - S.card) else 0) =
        if m + 1 ≤ j then (Nat.choose (2 * m + 1) j : ℝ) * q ^ j * (1 - q) ^ (2 * m + 1 - j)
        else 0 := by
      intro j _
      by_cases hj_ge : m + 1 ≤ j
      · simp only [hj_ge, ↓reduceIte]
        have hflt : (Finset.univ.filter fun S : Finset (Fin (2 * m + 1)) => S.card = j) =
            (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard j := by
          ext S; simp [Finset.mem_powersetCard]
        rw [hflt]
        calc ∑ S ∈ (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard j,
              (if m + 1 ≤ S.card then q ^ S.card * (1 - q) ^ (2 * m + 1 - S.card) else 0)
            = ∑ _S ∈ (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard j,
                q ^ j * (1 - q) ^ (2 * m + 1 - j) := by
              refine Finset.sum_congr rfl fun S hS => by
                have hSc : S.card = j := (Finset.mem_powersetCard.mp hS).2
                simp [hSc, hj_ge]
          _ = (Nat.choose (2 * m + 1) j : ℝ) * q ^ j * (1 - q) ^ (2 * m + 1 - j) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_assoc]
      · simp only [hj_ge, ↓reduceIte]
        refine Finset.sum_eq_zero fun S hS => ?_
        have hSc : S.card = j := (Finset.mem_filter.mp hS).2
        simp [hSc, hj_ge]
    rw [Finset.sum_congr rfl hmove, ← Finset.sum_filter]
  have hle_binom : probEvent (prodSeqProbDist Bool (2 * m + 1) (fun _ => D))
      (fun v => majorityBool v ≠ target) ≤
      probEvent (prodSeqProbDist Bool (2 * m + 1) (fun _ => D))
        (fun v => m + 1 ≤ (Finset.univ.filter fun i : Fin (2 * m + 1) => v i ≠ target).card) := by
    unfold probEvent
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hm : majorityBool v ≠ target
    · have hge := hmaj_imp v hm
      split_ifs <;> linarith [(prodSeqProbDist Bool (2 * m + 1) (fun _ => D)).nonneg v]
    · split_ifs
      · exfalso; exact hm ‹_›
      · exfalso; exact hm ‹_›
      · exact (prodSeqProbDist Bool (2 * m + 1) (fun _ => D)).nonneg v
      · exact le_rfl
  have hq_tail := binomial_majority_tail_le_odd m hq0 (herr.trans hδ12)
  -- Monotonicity of `t ↦ t * (4 * t * (1 - t)) ^ m` on `[0, 1 / 2]`.
  have hmono : q * (4 * q * (1 - q)) ^ m ≤ δ * (4 * δ * (1 - δ)) ^ m := by
    have hquad : 4 * q * (1 - q) ≤ 4 * δ * (1 - δ) := by nlinarith
    exact mul_le_mul herr (pow_le_pow_left₀ (by nlinarith) hquad m) (pow_nonneg (by nlinarith) m) hδ0
  linarith [hle_binom, hbinom_eq, hq_tail, hmono]

-- Helper: owner of bit `t` in the `(2 * m + 1)`-fold amplified protocol.
private def amplifyOwner {k : Nat} {α : Type*} (P : PubCoinProtocol k α) (m : Nat)
    (t : Fin ((2 * m + 1) * P.C)) : Fin k :=
  if hC : 0 < P.C then P.owner ⟨t.1 % P.C, Nat.mod_lt t.1 hC⟩
  else False.elim (by
    have h0 : P.C = 0 := Nat.eq_zero_of_not_pos hC
    have hmul : (2 * m + 1) * P.C = 0 := by rw [h0, mul_zero]
    have ht : t.1 < (2 * m + 1) * P.C := t.isLt
    omega)

private theorem amplifyOwner_of_pos {k : Nat} {α : Type*} (P : PubCoinProtocol k α) (m : Nat)
    (hC : 0 < P.C) (t : Fin ((2 * m + 1) * P.C)) :
    amplifyOwner P m t = P.owner ⟨t.1 % P.C, Nat.mod_lt t.1 hC⟩ := by
  unfold amplifyOwner; simp only [hC, ↓reduceDIte]

private theorem eqRec_apply_dep {ι : Type*} {F : ι → Type*} (f : ∀ i, F i)
    {i j : ι} (h : i = j) : h ▸ f i = f j := by
  subst h; rfl

/-- **`(2 * m + 1)`-Fold Majority-Amplified Public-Coin Protocol (`amplifyProtocol P m`):**
Runs `r = 2 * m + 1` independent copies of `P` in sequence (total communication `(2 * m + 1) * P.C`)
and outputs the majority vote of their independent `P.out` draws. -/
noncomputable def amplifyProtocol {k : Nat} {α : Type*}
    (P : PubCoinProtocol k α) (m : Nat) : PubCoinProtocol k α where
  C := (2 * m + 1) * P.C
  PubCoin := Fin (2 * m + 1) → P.PubCoin
  pubDist := prodSeqProbDist P.PubCoin (2 * m + 1) (fun _ => P.pubDist)
  PrivCoin i := Fin (2 * m + 1) → P.PrivCoin i
  coinDist i := prodSeqProbDist (P.PrivCoin i) (2 * m + 1) (fun _ => P.coinDist i)
  owner := amplifyOwner P m
  step rPub t a priv prev :=
    if hC : 0 < P.C then
      let copyIdx : Fin (2 * m + 1) :=
        ⟨t.1 / P.C, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (mul_comm _ _))⟩
      let bitIdx : Fin P.C := ⟨t.1 % P.C, Nat.mod_lt t.1 hC⟩
      let subPrev : Fin bitIdx.1 → Bool := fun j =>
        prev ⟨copyIdx.1 * P.C + j.1, by
          have hdiv := Nat.div_add_mod t.1 P.C
          have hj : j.1 < t.1 % P.C := j.isLt
          dsimp only [copyIdx, bitIdx] at hj ⊢
          nlinarith⟩
      P.step (rPub copyIdx) bitIdx a (amplifyOwner_of_pos P m hC t ▸ priv copyIdx) subPrev
    else false
  out rPub τ :=
    let copyOut : Fin (2 * m + 1) → ProbDist Bool := fun c =>
      P.out (rPub c) (fun j : Fin P.C => τ ⟨c.1 * P.C + j.1, by
        have hc : c.1 + 1 ≤ 2 * m + 1 := c.isLt
        have hj : j.1 < P.C := j.isLt
        nlinarith⟩)
    mapProbDist majorityBool (prodSeqProbDist Bool (2 * m + 1) copyOut)

-- Slice a full `(2*m+1) * P.C`-bit transcript to copy `c`.
private def sliceTranscript {C m : Nat} (τ : Fin ((2 * m + 1) * C) → Bool)
    (c : Fin (2 * m + 1)) : Fin C → Bool :=
  fun j => τ ⟨c.1 * C + j.1, by
    have hc : c.1 + 1 ≤ 2 * m + 1 := c.isLt
    have hj : j.1 < C := j.isLt
    nlinarith⟩

-- Slice a `(2*m+1) * P.C`-bit run of `amplifyProtocol` to copy `c` matches `P.fixPub (rPub c)`.
private theorem amplifyProtocol_evalRun_slice {k : Nat} {α : Type*}
    (P : PubCoinProtocol k α) (m : Nat) (x : Fin k → α)
    (rPub : Fin (2 * m + 1) → P.PubCoin)
    (priv : ∀ i : Fin k, Fin (2 * m + 1) → P.PrivCoin i)
    (c : Fin (2 * m + 1)) :
    sliceTranscript (((amplifyProtocol P m).fixPub rPub).prot.evalRun x priv) c =
      (P.fixPub (rPub c)).prot.evalRun x (fun i => priv i c) := by
  by_cases hC : 0 < P.C
  · -- Prove by induction on `n ≤ (2 * m + 1) * P.C` that every bit `t < n` matches its copy.
    have hbit : ∀ (n : Nat) (hn : n ≤ (2 * m + 1) * P.C) (t : Fin n),
        ((amplifyProtocol P m).fixPub rPub).prot.evalPrefix x priv n hn t =
          (P.fixPub (rPub ⟨t.1 / P.C, Nat.div_lt_of_lt_mul
            (lt_of_lt_of_eq (lt_of_lt_of_le t.isLt hn) (mul_comm _ _))⟩)).prot.evalRun x
              (fun i => priv i ⟨t.1 / P.C, Nat.div_lt_of_lt_mul
                (lt_of_lt_of_eq (lt_of_lt_of_le t.isLt hn) (mul_comm _ _))⟩)
              ⟨t.1 % P.C, Nat.mod_lt t.1 hC⟩ := by
      intro n
      induction n with
      | zero => intro _ t; exact Fin.elim0 t
      | succ n ih =>
          intro hn t
          induction t using Fin.lastCases with
          | cast t =>
              dsimp only [PrivCoinProtocol.evalPrefix]
              rw [Fin.snoc_castSucc]
              exact ih (Nat.le_of_succ_le hn) t
          | last =>
              dsimp only [PrivCoinProtocol.evalPrefix]
              rw [Fin.snoc_last]
              simp only [Fin.val_last]
              set c0 : Fin (2 * m + 1) :=
                ⟨n / P.C, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hn (mul_comm _ _))⟩
              set b0 : Fin P.C := ⟨n % P.C, Nat.mod_lt n hC⟩
              -- The RHS `evalRun` at `b0` equals `P.step` applied to the prefix up to `b0`.
              have hrhs_step :
                  (P.fixPub (rPub c0)).prot.evalRun x (fun i => priv i c0) b0 =
                    P.step (rPub c0) b0 (x (P.owner b0)) (priv (P.owner b0) c0)
                      (fun j : Fin b0.1 =>
                        (P.fixPub (rPub c0)).prot.evalRun x (fun i => priv i c0)
                          ⟨j.1, j.2.trans b0.isLt⟩) := by
                have hrun := ((P.fixPub (rPub c0)).prot.evalRun_eq_iff x (fun i => priv i c0)
                  ((P.fixPub (rPub c0)).prot.evalRun x (fun i => priv i c0))).mp rfl
                exact hrun (P.owner b0) b0 rfl
              change ((amplifyProtocol P m).fixPub rPub).prot.step ⟨n, hn⟩
                (x (((amplifyProtocol P m).fixPub rPub).prot.owner ⟨n, hn⟩))
                (priv (((amplifyProtocol P m).fixPub rPub).prot.owner ⟨n, hn⟩))
                (((amplifyProtocol P m).fixPub rPub).prot.evalPrefix x priv n
                  (Nat.le_of_succ_le hn)) =
                (P.fixPub (rPub c0)).prot.evalRun x (fun i => priv i c0) b0
              rw [hrhs_step]
              dsimp only [amplifyProtocol, PubCoinProtocol.fixPub]
              simp only [hC, ↓reduceDIte]
              have hown_eq := amplifyOwner_of_pos P m hC ⟨n, hn⟩
              have hpriv_eq : (hown_eq ▸ priv (amplifyOwner P m ⟨n, hn⟩) c0) =
                  priv (P.owner b0) c0 :=
                eqRec_apply_dep (fun i => priv i c0) hown_eq
              have hx_eq : x (amplifyOwner P m ⟨n, hn⟩) = x (P.owner b0) :=
                congrArg x hown_eq
              rw [hpriv_eq, hx_eq]
              congr 1
              funext j
              have hidx_lt : c0.1 * P.C + j.1 < n := by
                have hdiv := Nat.div_add_mod n P.C
                have hj := j.isLt
                dsimp only [c0, b0] at hj ⊢; nlinarith
              have hih := ih (Nat.le_of_succ_le hn) ⟨c0.1 * P.C + j.1, hidx_lt⟩
              have hq : (c0.1 * P.C + j.1) / P.C = c0.1 := by
                rw [mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt (j.isLt.trans b0.isLt), add_zero]
              have hr : (c0.1 * P.C + j.1) % P.C = j.1 := by
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (j.isLt.trans b0.isLt)]
              have hfin : ∀ (c' : Fin (2 * m + 1)) (j' : Fin P.C), c' = c0 → j' = ⟨j.1, j.2.trans b0.isLt⟩ →
                  (P.fixPub (rPub c')).prot.evalRun x (fun i => priv i c') j' =
                    (P.fixPub (rPub c0)).prot.evalRun x (fun i => priv i c0) ⟨j.1, j.2.trans b0.isLt⟩ := by
                rintro _ _ rfl rfl; rfl
              exact hih.trans (hfin _ _ (Fin.ext hq) (Fin.ext hr))
    funext j
    unfold sliceTranscript PrivCoinProtocol.evalRun
    have hlt : c.1 * P.C + j.1 < (2 * m + 1) * P.C := by
      have hc : c.1 + 1 ≤ 2 * m + 1 := c.isLt
      have hj : j.1 < P.C := j.isLt; nlinarith
    have h1 := hbit ((2 * m + 1) * P.C) le_rfl ⟨c.1 * P.C + j.1, hlt⟩
    change ((amplifyProtocol P m).fixPub rPub).prot.evalPrefix x priv ((2 * m + 1) * P.C)
        le_rfl ⟨c.1 * P.C + j.1, hlt⟩ =
      (P.fixPub (rPub c)).prot.evalRun x (fun i => priv i c) j
    have hq : (c.1 * P.C + j.1) / P.C = c.1 := by
      rw [mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt j.isLt, add_zero]
    have hr : (c.1 * P.C + j.1) % P.C = j.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hfin : ∀ (c' : Fin (2 * m + 1)) (j' : Fin P.C), c' = c → j' = j →
        (P.fixPub (rPub c')).prot.evalRun x (fun i => priv i c') j' =
          (P.fixPub (rPub c)).prot.evalRun x (fun i => priv i c) j := by
      rintro _ _ rfl rfl; rfl
    exact h1.trans (hfin _ _ (Fin.ext hq) (Fin.ext hr))
  · funext j
    have h0 : P.C = 0 := Nat.eq_zero_of_not_pos hC
    have hj : j.1 < P.C := j.isLt
    omega

/-- **Amplification Output Distribution Identity (`evalOutDist_amplifyProtocol`):**
`evalOutDist (amplifyProtocol P m) x` equals `mapProbDist majorityBool` applied to `(2 * m + 1)`
independent i.i.d. draws from `evalOutDist P x`. -/
theorem evalOutDist_amplifyProtocol {k : Nat} {α : Type*}
    (P : PubCoinProtocol k α) (m : Nat) (x : Fin k → α) :
    evalOutDist (amplifyProtocol P m) x =
      mapProbDist majorityBool (prodSeqProbDist Bool (2 * m + 1) (fun _ => evalOutDist P x)) := by
  classical
  -- Map `((rPub, priv), v)` via `majorityBool v`.
  ext b_out
  unfold evalOutDist fullTranscriptDist bindProbDist jointProbDist mapProbDist
  dsimp only
  let trCopy : P.PubCoin → ProbDist (Fin P.C → Bool) :=
    fun r => (P.fixPub r).prot.transcriptDist x
  let glue : (Fin (2 * m + 1) → (Fin P.C → Bool)) → (Fin ((2 * m + 1) * P.C) → Bool) :=
    fun cs t =>
      if hC : 0 < P.C then
        cs ⟨t.1 / P.C, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (mul_comm _ _))⟩
           ⟨t.1 % P.C, Nat.mod_lt t.1 hC⟩
      else false
  let eT : (Fin (2 * m + 1) → (Fin P.C → Bool)) ≃ (Fin ((2 * m + 1) * P.C) → Bool) :=
    { toFun := glue
      invFun := fun τ c => sliceTranscript τ c
      left_inv := fun cs => by
        funext c j; dsimp only [glue, sliceTranscript]
        have hC : 0 < P.C := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        simp only [hC, ↓reduceDIte]
        have hq : (c.1 * P.C + j.1) / P.C = c.1 := by
          rw [mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt j.isLt, add_zero]
        have hr : (c.1 * P.C + j.1) % P.C = j.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        exact congrArg₂ cs (Fin.ext hq) (Fin.ext hr)
      right_inv := fun τ => by
        funext t; dsimp only [glue, sliceTranscript]
        have hC : 0 < P.C := by
          by_contra h0; push Not at h0
          have h0' : P.C = 0 := Nat.eq_zero_of_le_zero h0
          have hmul : (2 * m + 1) * P.C = 0 := by rw [h0', mul_zero]
          have ht : t.1 < (2 * m + 1) * P.C := t.isLt
          omega
        simp only [hC, ↓reduceDIte]
        congr 1; ext; dsimp only
        have hdiv := Nat.div_add_mod t.1 P.C; linarith }
  -- Expand the LHS by substituting `transcriptDist` and `amplifyProtocol_evalRun_slice`.
  have htr : ∀ rPub : Fin (2 * m + 1) → P.PubCoin,
      (((amplifyProtocol P m).fixPub rPub).prot.transcriptDist x) =
        mapProbDist glue
          (prodSeqProbDist (Fin P.C → Bool) (2 * m + 1)
            (fun c => trCopy (rPub c))) := by
    intro rPub
    let eR : (∀ i : Fin k, Fin (2 * m + 1) → P.PrivCoin i) ≃
        (Fin (2 * m + 1) → ∀ i : Fin k, P.PrivCoin i) :=
      { toFun := fun priv c i => priv i c
        invFun := fun f i c => f c i
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    ext τ
    let τ' : Fin ((2 * m + 1) * P.C) → Bool := τ
    unfold PrivCoinProtocol.transcriptDist mapProbDist
    dsimp only
    have hsum_lhs : (∑ priv : (∀ i : Fin k, ((amplifyProtocol P m).fixPub rPub).prot.PrivCoin i),
        if ((amplifyProtocol P m).fixPub rPub).prot.evalRun x priv = τ then
          (piProbDist ((amplifyProtocol P m).fixPub rPub).prot.PrivCoin
            ((amplifyProtocol P m).fixPub rPub).prot.coinDist).p priv
        else 0) =
        ∑ priv : (∀ i : Fin k, Fin (2 * m + 1) → P.PrivCoin i),
          if ((amplifyProtocol P m).fixPub rPub).prot.evalRun x priv = τ' then
            (piProbDist (fun i => Fin (2 * m + 1) → P.PrivCoin i)
              (fun i => prodSeqProbDist (P.PrivCoin i) (2 * m + 1) (fun _ => P.coinDist i))).p priv
          else 0 := fintype_sum_eq _ _ _
    rw [hsum_lhs]
    let evalCopy : P.PubCoin → (∀ i : Fin k, P.PrivCoin i) → (Fin P.C → Bool) :=
      fun r f => (P.fixPub r).prot.evalRun x f
    rw [Fintype.sum_equiv eR _ (fun f =>
        if (fun c => evalCopy (rPub c) (f c)) = eT.symm τ' then
          ∏ c : Fin (2 * m + 1), (piProbDist P.PrivCoin P.coinDist).p (f c)
        else 0) (fun priv => by
      have hiff : ((amplifyProtocol P m).fixPub rPub).prot.evalRun x priv = τ' ↔
          (fun c => evalCopy (rPub c) (eR priv c)) = eT.symm τ' := by
        constructor
        · intro heq; funext c; dsimp only [eT, eR, evalCopy]
          rw [← heq]; exact (amplifyProtocol_evalRun_slice P m x rPub priv c).symm
        · intro heq
          apply eT.symm.injective
          funext c
          exact (amplifyProtocol_evalRun_slice P m x rPub priv c).trans (congrFun heq c)
      have hp : (piProbDist (fun i => Fin (2 * m + 1) → P.PrivCoin i)
          (fun i => prodSeqProbDist (P.PrivCoin i) (2 * m + 1) (fun _ => P.coinDist i))).p priv =
          ∏ c : Fin (2 * m + 1), (piProbDist P.PrivCoin P.coinDist).p (eR priv c) := by
        unfold piProbDist; dsimp only [eR]
        simp_rw [prodSeqProbDist_p_eq]
        exact Finset.prod_comm
      rw [hp]; by_cases h1 : ((amplifyProtocol P m).fixPub rPub).prot.evalRun x priv = τ'
      · have h2 := hiff.mp h1
        split_ifs; rfl
      · have h2 : (fun c => evalCopy (rPub c) (eR priv c)) ≠ eT.symm τ' := fun h => h1 (hiff.mpr h)
        split_ifs; rfl)]
    -- Evaluate RHS at `eT.symm τ'`.
    rw [Finset.sum_eq_single (eT.symm τ')]
    · have hgl : glue (eT.symm τ') = τ' := eT.apply_symm_apply τ'
      have hrhs_ite : (if glue (eT.symm τ') = τ' then
            (prodSeqProbDist (Fin P.C → Bool) (2 * m + 1) (fun c => trCopy (rPub c))).p (eT.symm τ')
          else 0) =
          ∏ c : Fin (2 * m + 1), (trCopy (rPub c)).p (eT.symm τ' c) := by
        simp only [hgl, ↓reduceIte, prodSeqProbDist_p_eq]
      change _ = if glue (eT.symm τ') = τ' then
          (prodSeqProbDist (Fin P.C → Bool) (2 * m + 1) (fun c => trCopy (rPub c))).p (eT.symm τ')
        else 0
      rw [hrhs_ite]
      have hterm : ∀ f : Fin (2 * m + 1) → ∀ i : Fin k, P.PrivCoin i,
          (if (fun c => evalCopy (rPub c) (f c)) = eT.symm τ' then
            ∏ c : Fin (2 * m + 1), (piProbDist P.PrivCoin P.coinDist).p (f c) else 0) =
          ∏ c : Fin (2 * m + 1),
            if evalCopy (rPub c) (f c) = eT.symm τ' c then
              (piProbDist P.PrivCoin P.coinDist).p (f c) else 0 := by
        intro f
        by_cases heq : (fun c => evalCopy (rPub c) (f c)) = eT.symm τ'
        · simp only [heq, ↓reduceIte]
          exact Finset.prod_congr rfl fun c _ => by simp [congrFun heq c]
        · simp only [heq, ↓reduceIte]
          have hex : ∃ c, evalCopy (rPub c) (f c) ≠ eT.symm τ' c := by
            by_contra hall; push Not at hall; exact heq (funext hall)
          rcases hex with ⟨c₀, hc₀⟩
          symm; exact Finset.prod_eq_zero (Finset.mem_univ c₀) (by simp [hc₀])
      simp_rw [hterm]
      rw [fintype_sum_eq _ inferInstance,
        sum_pi_prod (fun c f => if evalCopy (rPub c) f = eT.symm τ' c then
          (piProbDist P.PrivCoin P.coinDist).p f else 0)]
      refine Finset.prod_congr rfl fun c _ => ?_
      exact fintype_sum_eq _ _ _
    · intro cs _ hne
      have hne' : glue cs ≠ τ' := fun h => hne (eT.injective (h.trans (eT.apply_symm_apply τ').symm))
      change (if glue cs = τ' then _ else 0) = 0
      simp only [hne', ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Now substitute `htr` and collapse the product over `2 * m + 1` copies!
  have hsum_top : (∑ a : (amplifyProtocol P m).PubCoin × (Fin (amplifyProtocol P m).C → Bool),
      (amplifyProtocol P m).pubDist.p a.1 *
        (((amplifyProtocol P m).fixPub a.1).prot.transcriptDist x).p a.2 *
        ((amplifyProtocol P m).out a.1 a.2).p b_out) =
      ∑ a : (Fin (2 * m + 1) → P.PubCoin) × (Fin ((2 * m + 1) * P.C) → Bool),
        (prodSeqProbDist P.PubCoin (2 * m + 1) (fun _ => P.pubDist)).p a.1 *
          (((amplifyProtocol P m).fixPub a.1).prot.transcriptDist x).p a.2 *
          ∑ v : Fin (2 * m + 1) → Bool,
            if majorityBool v = b_out then
              (prodSeqProbDist Bool (2 * m + 1) fun c => P.out (a.1 c) (sliceTranscript a.2 c)).p v
            else 0 := fintype_sum_eq _ _ _
  rw [hsum_top, Fintype.sum_prod_type]
  have hL : (∑ rPub : Fin (2 * m + 1) → P.PubCoin, ∑ τ : Fin ((2 * m + 1) * P.C) → Bool,
      (prodSeqProbDist P.PubCoin (2 * m + 1) (fun _ => P.pubDist)).p rPub *
        (((amplifyProtocol P m).fixPub rPub).prot.transcriptDist x).p τ *
        ∑ v : Fin (2 * m + 1) → Bool,
          if majorityBool v = b_out then
            (prodSeqProbDist Bool (2 * m + 1) fun c => P.out (rPub c) (sliceTranscript τ c)).p v
          else 0) =
      ∑ v : Fin (2 * m + 1) → Bool,
        if majorityBool v = b_out then
          ∏ c : Fin (2 * m + 1),
            ∑ p : P.PubCoin × (Fin P.C → Bool),
              P.pubDist.p p.1 * (trCopy p.1).p p.2 * (P.out p.1 p.2).p (v c)
        else 0 := by
    have hinner : ∀ rPub : Fin (2 * m + 1) → P.PubCoin,
        (∑ τ : Fin ((2 * m + 1) * P.C) → Bool,
          (((amplifyProtocol P m).fixPub rPub).prot.transcriptDist x).p τ *
            ∑ v : Fin (2 * m + 1) → Bool,
              if majorityBool v = b_out then
                (prodSeqProbDist Bool (2 * m + 1) fun c => P.out (rPub c) (sliceTranscript τ c)).p v
              else 0) =
        ∑ v : Fin (2 * m + 1) → Bool,
          if majorityBool v = b_out then
            ∏ c : Fin (2 * m + 1),
              ∑ τc : Fin P.C → Bool,
                (trCopy (rPub c)).p τc * (P.out (rPub c) τc).p (v c)
          else 0 := by
      intro rPub
      rw [htr rPub]
      unfold mapProbDist; dsimp only
      -- Swap `∑ τ` and `∑ cs` (since `glue` is a bijection whose inverse is `sliceTranscript`).
      have hswap1 : (∑ τ : Fin ((2 * m + 1) * P.C) → Bool,
          (∑ cs : Fin (2 * m + 1) → (Fin P.C → Bool),
            if glue cs = τ then
              (prodSeqProbDist (Fin P.C → Bool) (2 * m + 1)
                (fun c => trCopy (rPub c))).p cs else 0) *
            ∑ v : Fin (2 * m + 1) → Bool,
              if majorityBool v = b_out then
                (prodSeqProbDist Bool (2 * m + 1) fun c => P.out (rPub c) (sliceTranscript τ c)).p v
              else 0) =
          ∑ cs : Fin (2 * m + 1) → (Fin P.C → Bool),
            (prodSeqProbDist (Fin P.C → Bool) (2 * m + 1)
              (fun c => trCopy (rPub c))).p cs *
              ∑ v : Fin (2 * m + 1) → Bool,
                if majorityBool v = b_out then
                  (prodSeqProbDist Bool (2 * m + 1) fun c => P.out (rPub c) (cs c)).p v
                else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cs _ => ?_
        rw [Finset.sum_eq_single (glue cs)]
        · simp only [↓reduceIte]
          congr 1; refine Finset.sum_congr rfl fun v _ => ?_
          have hsl : ∀ c, sliceTranscript (glue cs) c = cs c := fun c => congrFun (eT.left_inv cs) c
          simp_rw [hsl]
        · intro τ _ hne
          simp only [hne.symm, ↓reduceIte, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hswap1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hmv : majorityBool v = b_out
      · simp only [hmv, ↓reduceIte, prodSeqProbDist_p_eq, ← Finset.prod_mul_distrib]
        rw [fintype_sum_eq _ inferInstance,
          sum_pi_prod (fun c τc => (trCopy (rPub c)).p τc * (P.out (rPub c) τc).p (v c))]
      · simp [hmv]
    have hpull : (∑ rPub : Fin (2 * m + 1) → P.PubCoin, ∑ τ : Fin ((2 * m + 1) * P.C) → Bool,
        (prodSeqProbDist P.PubCoin (2 * m + 1) (fun _ => P.pubDist)).p rPub *
          (((amplifyProtocol P m).fixPub rPub).prot.transcriptDist x).p τ *
          ∑ v : Fin (2 * m + 1) → Bool,
            if majorityBool v = b_out then
              (prodSeqProbDist Bool (2 * m + 1) fun c => P.out (rPub c) (sliceTranscript τ c)).p v
            else 0) =
        ∑ rPub : Fin (2 * m + 1) → P.PubCoin,
          (prodSeqProbDist P.PubCoin (2 * m + 1) (fun _ => P.pubDist)).p rPub *
            ∑ v : Fin (2 * m + 1) → Bool,
              if majorityBool v = b_out then
                ∏ c : Fin (2 * m + 1),
                  ∑ τc : Fin P.C → Bool,
                    (trCopy (rPub c)).p τc * (P.out (rPub c) τc).p (v c)
              else 0 := by
      refine Finset.sum_congr rfl fun rPub _ => ?_
      rw [← hinner rPub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by ring
    rw [hpull]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hmv : majorityBool v = b_out
    · simp only [hmv, ↓reduceIte, prodSeqProbDist_p_eq, ← Finset.prod_mul_distrib]
      rw [fintype_sum_eq _ inferInstance,
        sum_pi_prod (fun c r => P.pubDist.p r * ∑ τc : Fin P.C → Bool, (trCopy r).p τc * (P.out r τc).p (v c))]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τc _ => by ring
    · simp [hmv]
  rw [hL]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hmv : majorityBool v = b_out
  · simp only [hmv, ↓reduceIte, prodSeqProbDist_p_eq]; rfl
  · simp [hmv]

/-- **Repaired Majority-Amplification Error Bound (`amplifyProtocol_solves`):**
If `P` solves `(dom, f)` with error `≤ δ` (`0 ≤ δ ≤ 1 / 2`), then `amplifyProtocol P m`
solves `(dom, f)` with error at most `δ * (4 * δ * (1 - δ)) ^ m ≤ (1 / 2) * (4 * δ * (1 - δ)) ^ m`
using `(2 * m + 1) * P.C` bits of communication. -/
theorem amplifyProtocol_solves {k : Nat} {α : Type*}
    (P : PubCoinProtocol k α) (dom : (Fin k → α) → Prop) (f : (Fin k → α) → Bool)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ12 : δ ≤ 1 / 2)
    (hP : SolvesPromise P dom f δ) (m : Nat) :
    SolvesPromise (amplifyProtocol P m) dom f (δ * (4 * δ * (1 - δ)) ^ m) := by
  intro x hx
  rw [evalOutDist_amplifyProtocol]
  have herr_x : probEvent (evalOutDist P x) (fun b => b ≠ f x) ≤ δ := by
    have hadd : probEvent (evalOutDist P x) (fun b => b = f x) +
        probEvent (evalOutDist P x) (fun b => b ≠ f x) = 1 := by
      unfold probEvent; rw [← Finset.sum_add_distrib]
      calc ∑ b : Bool, ((if b = f x then (evalOutDist P x).p b else 0) +
                        (if b ≠ f x then (evalOutDist P x).p b else 0))
          = ∑ b : Bool, (evalOutDist P x).p b :=
              Finset.sum_congr rfl fun b _ => by by_cases h : b = f x <;> simp [h]
        _ = 1 := (evalOutDist P x).sum_one
    linarith [hP x hx]
  have hbad := prodSeq_majority_err_le m (f x) (evalOutDist P x) hδ0 hδ12 herr_x
  have hmap : probEvent (mapProbDist majorityBool
        (prodSeqProbDist Bool (2 * m + 1) (fun _ => evalOutDist P x))) (fun b => b = f x) +
      probEvent (prodSeqProbDist Bool (2 * m + 1) (fun _ => evalOutDist P x))
        (fun v => majorityBool v ≠ f x) = 1 := by
    unfold probEvent mapProbDist; dsimp only
    have h1 : (∑ b : Bool, if b = f x then
        ∑ v : Fin (2 * m + 1) → Bool,
          if majorityBool v = b then
            (prodSeqProbDist Bool (2 * m + 1) (fun _ => evalOutDist P x)).p v else 0 else 0) =
        ∑ v : Fin (2 * m + 1) → Bool,
          if majorityBool v = f x then
            (prodSeqProbDist Bool (2 * m + 1) (fun _ => evalOutDist P x)).p v else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ (f x)]; simp
    rw [h1, ← Finset.sum_add_distrib]
    calc ∑ v : Fin (2 * m + 1) → Bool,
          ((if majorityBool v = f x then
              (prodSeqProbDist Bool (2 * m + 1) (fun _ => evalOutDist P x)).p v else 0) +
           (if majorityBool v ≠ f x then
              (prodSeqProbDist Bool (2 * m + 1) (fun _ => evalOutDist P x)).p v else 0))
        = ∑ v, (prodSeqProbDist Bool (2 * m + 1) (fun _ => evalOutDist P x)).p v :=
            Finset.sum_congr rfl fun v _ => by by_cases h : majorityBool v = f x <;> simp [h]
      _ = 1 := (prodSeqProbDist Bool (2 * m + 1) (fun _ => evalOutDist P x)).sum_one
  linarith

/-- Sharp rational decay lemma: for every `δ ∈ (0, 1 / 3]`, `(4 * δ * (1 - δ)) ^ 10 ≤ δ`
(via the exact integer bound `2 ^ 30 = 1073741824 < 1162261467 = 3 ^ 19`), hence
`Real.log (1 / δ) ≤ 10 * (-Real.log (4 * δ * (1 - δ)))`. -/
theorem log_inv_le_ten_mul_neg_log_four_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ13 : δ ≤ 1 / 3) :
    (4 * δ * (1 - δ)) ^ 10 ≤ δ ∧
      Real.log (1 / δ) ≤ 10 * (-Real.log (4 * δ * (1 - δ))) := by
  -- Show `(1 - δ) ^ 10 * δ ^ 9 ≤ (2 / 3) ^ 10 * (1 / 3) ^ 9` via `1 + u ≤ exp u` on `x = 1 / 3 - δ ≥ 0`.
  have hmono : (1 - δ) ^ 10 * δ ^ 9 ≤ (2 / 3 : ℝ) ^ 10 * (1 / 3 : ℝ) ^ 9 := by
    let x : ℝ := 1 / 3 - δ
    have hx0 : 0 ≤ x := by dsimp only [x]; linarith
    have h1 : 1 - δ ≤ (2 / 3 : ℝ) * Real.exp ((3 / 2 : ℝ) * x) := by
      have hexp := Real.add_one_le_exp ((3 / 2 : ℝ) * x)
      dsimp only [x] at hexp ⊢; linarith
    have h2 : δ ≤ (1 / 3 : ℝ) * Real.exp (-3 * x) := by
      have hexp := Real.add_one_le_exp (-3 * x)
      dsimp only [x] at hexp ⊢; linarith
    have hp1 : (1 - δ) ^ 10 ≤ ((2 / 3 : ℝ) * Real.exp ((3 / 2 : ℝ) * x)) ^ 10 :=
      pow_le_pow_left₀ (by linarith) h1 10
    have hp2 : δ ^ 9 ≤ ((1 / 3 : ℝ) * Real.exp (-3 * x)) ^ 9 :=
      pow_le_pow_left₀ hδ0.le h2 9
    have hexp_le : Real.exp ((3 / 2 : ℝ) * x) ^ 10 * Real.exp (-3 * x) ^ 9 ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      have harg : (10 : ℕ) * ((3 / 2 : ℝ) * x) + (9 : ℕ) * (-3 * x) ≤ 0 := by
        push_cast; linarith
      exact (Real.exp_le_exp.mpr harg).trans (by rw [Real.exp_zero])
    calc (1 - δ) ^ 10 * δ ^ 9
        ≤ ((2 / 3 : ℝ) * Real.exp ((3 / 2 : ℝ) * x)) ^ 10 *
            ((1 / 3 : ℝ) * Real.exp (-3 * x)) ^ 9 :=
            mul_le_mul hp1 hp2 (pow_nonneg hδ0.le 9) (by positivity)
      _ = ((2 / 3 : ℝ) ^ 10 * (1 / 3 : ℝ) ^ 9) *
            (Real.exp ((3 / 2 : ℝ) * x) ^ 10 * Real.exp (-3 * x) ^ 9) := by
            rw [mul_pow, mul_pow]; ring
      _ ≤ ((2 / 3 : ℝ) ^ 10 * (1 / 3 : ℝ) ^ 9) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (2 / 3 : ℝ) ^ 10 * (1 / 3 : ℝ) ^ 9 := mul_one _
  have hpow : (4 * δ * (1 - δ)) ^ 10 ≤ δ := by
    have h4 : (4 : ℝ) ^ 10 * ((2 / 3 : ℝ) ^ 10 * (1 / 3 : ℝ) ^ 9) ≤ 1 := by norm_num
    have hmul : (4 : ℝ) ^ 10 * ((1 - δ) ^ 10 * δ ^ 9) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hmono (by positivity)).trans h4
    calc (4 * δ * (1 - δ)) ^ 10
        = δ * ((4 : ℝ) ^ 10 * ((1 - δ) ^ 10 * δ ^ 9)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hmul hδ0.le
      _ = δ := mul_one δ
  have hlog : Real.log (1 / δ) ≤ 10 * (-Real.log (4 * δ * (1 - δ))) := by
    have hpos4 : 0 < 4 * δ * (1 - δ) := by nlinarith
    have hle := Real.log_le_log (pow_pos hpos4 10) hpow
    rw [Real.log_pow] at hle
    push_cast at hle
    rw [one_div, Real.log_inv]
    linarith
  exact ⟨hpow, hlog⟩

/-- **`Theorem 1` (General `0 < δ < 1 / 2` Repaired Amplification Lower Bound for `MostlyDISJ`):**
For every `n ≥ 1`, `2 ≤ l < k`, `c = l / k`, `0 < δ < 1 / 2`, and EVERY `δ`-error public-coin
protocol `P : PubCoinProtocol k (Fin n → Bool)` for `MostlyDISJ_{n, l, k}`,
`P.C ≥ min (((1 - c)^2 / 8) * n, ((1 - c)^2 / 8) * n / (2 * ⌈(k / γ_c + ln 2) / (-ln(4δ(1-δ)))⌉ + 1))`. -/
theorem kpw21_theorem1_mostlydisj_lb_general {n l k : Nat} [NeZero k]
    (hl2 : 2 ≤ l) (hlk : l < k) {δ : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (P : PubCoinProtocol k (Fin n → Bool))
    (hP : SolvesPromise P (mostlyDisjValid n l k) (mostlyDisjFn n l k) δ) :
    let c : ℝ := (l : ℝ) / (k : ℝ)
    let base : ℝ := -Real.log (4 * δ * (1 - δ))
    let rAmp : Nat := 2 * Nat.ceil (((k : ℝ) / gammaC c + Real.log 2) / base) + 1
    ((n : ℝ) * ((1 - c) ^ 2 / 8) ≤ (P.C : ℝ)) ∨
      ((n : ℝ) * ((1 - c) ^ 2 / 8) ≤ (rAmp : ℝ) * (P.C : ℝ)) := by
  intro c base rAmp
  by_cases hsmall : 2 * δ ≤ (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC c)
  · left
    exact (kpw21_theorem18_high_prob_mostlydisj_lb hl2 hlk hsmall P hP).2
  · right
    set m : Nat := Nat.ceil (((k : ℝ) / gammaC c + Real.log 2) / base)
    have h4pos : 0 < 4 * δ * (1 - δ) := by nlinarith
    have h4lt1 : 4 * δ * (1 - δ) < 1 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hδ12))]
    have hbase_pos : 0 < base := neg_pos.mpr (Real.log_neg h4pos h4lt1)
    have hm_ge : ((k : ℝ) / gammaC c + Real.log 2) / base ≤ (m : ℝ) := Nat.le_ceil _
    have hm_mul : (k : ℝ) / gammaC c + Real.log 2 ≤ (m : ℝ) * base :=
      (div_le_iff₀ hbase_pos).mp hm_ge
    -- Show `2 * (δ * (4 * δ * (1 - δ)) ^ m) ≤ (1 / 2) * Real.exp (-k / gammaC c)`.
    have hpow_le : (4 * δ * (1 - δ)) ^ m ≤ (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC c) := by
      have hlog_le : (m : ℝ) * Real.log (4 * δ * (1 - δ)) ≤ -((k : ℝ) / gammaC c) - Real.log 2 := by
        dsimp only [base] at hm_mul; linarith
      calc (4 * δ * (1 - δ)) ^ m
          = Real.exp ((m : ℝ) * Real.log (4 * δ * (1 - δ))) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos h4pos, mul_comm]
        _ ≤ Real.exp (-((k : ℝ) / gammaC c) - Real.log 2) := Real.exp_le_exp.mpr hlog_le
        _ = (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC c) := by
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log 2),
                Real.exp_log (by norm_num : (0 : ℝ) < 2), neg_div, one_div, mul_comm]
    have hamp_guard : 2 * (δ * (4 * δ * (1 - δ)) ^ m) ≤
        (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC c) := by
      have h2d : 2 * δ ≤ 1 := by linarith
      calc 2 * (δ * (4 * δ * (1 - δ)) ^ m)
          = (2 * δ) * (4 * δ * (1 - δ)) ^ m := by ring
        _ ≤ 1 * ((1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC c)) :=
            mul_le_mul h2d hpow_le (pow_nonneg h4pos.le m) zero_le_one
        _ = (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC c) := one_mul _
    have hamp_sol := amplifyProtocol_solves P (mostlyDisjValid n l k) (mostlyDisjFn n l k)
      hδ0.le hδ12.le hP m
    have hlb := (kpw21_theorem18_high_prob_mostlydisj_lb hl2 hlk hamp_guard
      (amplifyProtocol P m) hamp_sol).2
    have hC : ((amplifyProtocol P m).C : ℝ) = (rAmp : ℝ) * (P.C : ℝ) := by
      dsimp only [amplifyProtocol, rAmp, m]; push_cast; ring
    rwa [hC] at hlb

/-- **`Theorem 1` (Explicit `Ω(min(n, n * log(1 / δ) / k))` Form for All `0 < δ ≤ 1 / 3`):**
For every `n ≥ 1`, `2 ≤ l < k`, `c = l / k`, `0 < δ ≤ 1 / 3`, and EVERY `δ`-error public-coin
protocol `P` for `MostlyDISJ_{n, l, k}`,
`min (((1 - c)^2 / 8) * n, ((1 - c)^2 * gammaC c / 400) * (n * log(1 / δ) / k)) ≤ P.C`. -/
theorem kpw21_theorem1_mostlydisj_lb {n l k : Nat} [NeZero k]
    (hl2 : 2 ≤ l) (hlk : l < k) {δ : ℝ} (hδ0 : 0 < δ) (hδ13 : δ ≤ 1 / 3)
    (P : PubCoinProtocol k (Fin n → Bool))
    (hP : SolvesPromise P (mostlyDisjValid n l k) (mostlyDisjFn n l k) δ) :
    let c : ℝ := (l : ℝ) / (k : ℝ)
    min ((n : ℝ) * ((1 - c) ^ 2 / 8))
        (((1 - c) ^ 2 * gammaC c / 400) * ((n : ℝ) * Real.log (1 / δ) / (k : ℝ))) ≤ (P.C : ℝ) := by
  intro c
  have hδ12 : δ < 1 / 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast NeZero.pos k
  have hc0 : 0 < c := div_pos (by exact_mod_cast (by omega : 0 < l)) hk_pos
  have hc1 : c < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast hlk)
  have hgc : 0 < gammaC c := gammaC_pos hc0 hc1
  have hlogδ_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hgen := kpw21_theorem1_mostlydisj_lb_general hl2 hlk hδ0 hδ12 P hP
  rcases hgen with h1 | h2
  · exact le_trans (min_le_left _ _) h1
  · -- Upper-bound `rAmp = 2 * ⌈(k / γ_c + ln 2) / base⌉ + 1` in the regime `2 δ > (1/2) exp(-k/γ_c)`.
    by_cases hsmall : 2 * δ ≤ (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC c)
    · exact le_trans (min_le_left _ _)
        (kpw21_theorem18_high_prob_mostlydisj_lb hl2 hlk hsmall P hP).2
    · push Not at hsmall
      -- From `(1/2) exp(-k/γ_c) < 2 δ`, get `log(1 / (4 δ)) < k / γ_c`, and `log 2 < log 3 ≤ log(1/δ)`.
      have h4δ_pos : 0 < 4 * δ := by linarith
      have hlog_inv : Real.log (1 / (4 * δ)) < (k : ℝ) / gammaC c := by
        have hlt : Real.exp (-(k : ℝ) / gammaC c) < 4 * δ := by linarith
        have hlog1 := Real.log_lt_log (Real.exp_pos _) hlt
        rw [Real.log_exp] at hlog1
        rw [one_div, Real.log_inv]
        rw [neg_div] at hlog1
        linarith
      have hln2_le : Real.log 2 ≤ Real.log (1 / δ) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
      have hbase_ge : Real.log (1 / δ) / 10 ≤ -Real.log (4 * δ * (1 - δ)) := by
        linarith [(log_inv_le_ten_mul_neg_log_four_delta hδ0 hδ13).2]
      set base : ℝ := -Real.log (4 * δ * (1 - δ))
      have hbase_pos : 0 < base := lt_of_lt_of_le (by positivity) hbase_ge
      set m : Nat := Nat.ceil (((k : ℝ) / gammaC c + Real.log 2) / base)
      -- Bound `m < ((k / γ_c + log 2) / base) + 1`, so `2 * m + 1 ≤ 50 * (k / γ_c) / log(1/δ)`?
      -- Check: `log(1/(4δ)) = log(1/δ) - 2 log 2` can be negative when `δ ∈ (1/4, 1/3]`, so bound
      -- `k / γ_c` directly using `k ≥ 3` (`2 ≤ l < k`) and `gammaC c = 1 / (c * log(e/c))`:
      -- `1 / gammaC c = c * log(e/c) ≤ 1`? No, we need a lower bound on `k / gammaC c`!
      -- Notice `k / gammaC c = l * log(e * k / l) ≥ 2 * log e = 2 > 2 * log 2`!
      have hkg_ge2 : (2 : ℝ) ≤ (k : ℝ) / gammaC c := by
        unfold gammaC
        rw [one_div, div_inv_eq_mul, ← mul_assoc,
          show (k : ℝ) * c = (l : ℝ) by dsimp only [c]; field_simp [hk_pos.ne']]
        have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / c) := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (Real.exp 1 / c) := Real.log_le_log (Real.exp_pos 1)
                  (by rw [le_div_iff₀ hc0]; nlinarith [Real.exp_pos 1, hc1])
        have hl_ge2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
        nlinarith
      -- Also `Real.log 2 < 1`, so `k / γ_c + log 2 ≤ (3 / 2) * (k / γ_c)`!
      have hln2_lt1 : Real.log 2 < 1 := by
        calc Real.log 2 < Real.log (Real.exp 1) :=
              Real.log_lt_log (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
          _ = 1 := Real.log_exp 1
      -- And `1 ≤ (k / γ_c) / base`? Wait: what if `base` is large (i.e. `δ` very tiny)?
      -- Since `4 δ > exp(-k/γ_c)`, we have `log(1/δ) < k / γ_c + log 4 < 2 * (k / γ_c)`!
      have hlogδ_lt : Real.log (1 / δ) < 2 * ((k : ℝ) / gammaC c) := by
        have h4 : Real.log (1 / (4 * δ)) = Real.log (1 / δ) - 2 * Real.log 2 := by
          rw [show (1 : ℝ) / (4 * δ) = (1 / δ) / (2 ^ 2) by ring,
            Real.log_div (by positivity) (by positivity), Real.log_pow]
          push_cast; ring
        linarith
      -- Hence `base = -log(4δ(1-δ)) ≤ -log(2δ) = log(1/δ) - log 2 < log(1/δ) < 2 * (k / γ_c)`!
      have hbase_lt : base < 2 * ((k : ℝ) / gammaC c) := by
        have h2d : 2 * δ ≤ 4 * δ * (1 - δ) := by nlinarith
        have hlog2d : Real.log (2 * δ) ≤ Real.log (4 * δ * (1 - δ)) :=
          Real.log_le_log (by positivity) h2d
        have hsub : -Real.log (2 * δ) = Real.log (1 / δ) - Real.log 2 := by
          rw [Real.log_mul (by norm_num) hδ0.ne', one_div, Real.log_inv]; ring
        have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        dsimp only [base]; linarith
      have hm_lt : (m : ℝ) < ((k : ℝ) / gammaC c + Real.log 2) / base + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hrAmp_le : ((2 * m + 1 : Nat) : ℝ) ≤ 50 * ((k : ℝ) / gammaC c) / Real.log (1 / δ) := by
        have h1 : ((2 * m + 1 : Nat) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
        rw [h1]
        have hq1 : ((k : ℝ) / gammaC c + Real.log 2) / base ≤
            15 * ((k : ℝ) / gammaC c) / Real.log (1 / δ) := by
          have hnum : (k : ℝ) / gammaC c + Real.log 2 ≤ (3 / 2 : ℝ) * ((k : ℝ) / gammaC c) := by
            linarith
          calc ((k : ℝ) / gammaC c + Real.log 2) / base
              ≤ ((3 / 2 : ℝ) * ((k : ℝ) / gammaC c)) / (Real.log (1 / δ) / 10) :=
                  div_le_div₀ (by positivity) hnum (by positivity) hbase_ge
            _ = 15 * ((k : ℝ) / gammaC c) / Real.log (1 / δ) := by ring
        have h3 : (3 : ℝ) ≤ 20 * ((k : ℝ) / gammaC c) / Real.log (1 / δ) := by
          rw [le_div_iff₀ hlogδ_pos]; linarith
        calc 2 * (m : ℝ) + 1
            ≤ 2 * (15 * ((k : ℝ) / gammaC c) / Real.log (1 / δ)) + 3 := by linarith
          _ ≤ 2 * (15 * ((k : ℝ) / gammaC c) / Real.log (1 / δ)) +
                20 * ((k : ℝ) / gammaC c) / Real.log (1 / δ) := by linarith
          _ = 50 * ((k : ℝ) / gammaC c) / Real.log (1 / δ) := by ring
      -- Combine with `n * (1-c)^2 / 8 ≤ (2m + 1) * P.C`.
      have hmul := le_trans h2 (mul_le_mul_of_nonneg_right hrAmp_le (Nat.cast_nonneg P.C))
      have hfin : ((1 - c) ^ 2 * gammaC c / 400) * ((n : ℝ) * Real.log (1 / δ) / (k : ℝ)) ≤
          (P.C : ℝ) := by
        have hpos_f : 0 < 50 * ((k : ℝ) / gammaC c) / Real.log (1 / δ) := by positivity
        have hdiv := (div_le_iff₀ hpos_f).mpr (by linarith :
          (n : ℝ) * ((1 - c) ^ 2 / 8) ≤ (P.C : ℝ) * (50 * ((k : ℝ) / gammaC c) / Real.log (1 / δ)))
        have hlhs_eq : (n : ℝ) * ((1 - c) ^ 2 / 8) /
            (50 * ((k : ℝ) / gammaC c) / Real.log (1 / δ)) =
            ((1 - c) ^ 2 * gammaC c / 400) * ((n : ℝ) * Real.log (1 / δ) / (k : ℝ)) := by
          field_simp [hk_pos.ne', hgc.ne', hlogδ_pos.ne']; ring
        rwa [hlhs_eq] at hdiv
      exact le_trans (min_le_right _ _) hfin

/-- **Deterministic `MostlyDISJ` Lower Bound (`δ = 0` Specialization of `Theorem 18`):**
Every deterministic (zero-error) protocol for `MostlyDISJ_{n, l, k}` (`2 ≤ l < k`, `c = l / k`)
requires at least `((1 - c)^2 / 8) * n` bits of communication. -/
theorem kpw21_theorem1_deterministic_lb {n l k : Nat} [NeZero k]
    (hl2 : 2 ≤ l) (hlk : l < k)
    (P : PubCoinProtocol k (Fin n → Bool))
    (hP : SolvesPromise P (mostlyDisjValid n l k) (mostlyDisjFn n l k) 0) :
    (n : ℝ) * (((1 - (l : ℝ) / (k : ℝ)) ^ 2) / 8) ≤ (P.C : ℝ) :=
  (kpw21_theorem18_high_prob_mostlydisj_lb hl2 hlk (by rw [mul_zero]; positivity) P hP).2

/-- **Specialization to `c = 1 / 2` (`k = 2 * l`, `2 ≤ l`):**
At `l = k / 2`, `1 - c = 1 / 2`, `(1 - c)^2 / 8 = 1 / 32`, and `gammaC (1 / 2) = 2 / ln(2e) > 1 / 2`,
giving clean explicit bounds `n / 32 ≤ P.C` (deterministic) and
`min (n / 32, n * log(1 / δ) / (3200 * k)) ≤ P.C` (`0 < δ ≤ 1 / 3`). -/
theorem kpw21_theorem1_half_specialization {n l : Nat} (hl2 : 2 ≤ l)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ13 : δ ≤ 1 / 3)
    (P : PubCoinProtocol (2 * l) (Fin n → Bool))
    (hP : SolvesPromise P (mostlyDisjValid n l (2 * l)) (mostlyDisjFn n l (2 * l)) δ) :
    min ((n : ℝ) / 32) ((n : ℝ) * Real.log (1 / δ) / (3200 * (2 * l : Nat))) ≤ (P.C : ℝ) := by
  have : NeZero (2 * l) := ⟨by omega⟩
  have h1 := kpw21_theorem1_mostlydisj_lb (n := n) (l := l) (k := 2 * l) hl2 (by omega) hδ0 hδ13 P hP
  dsimp only at h1
  have hc : (l : ℝ) / ((2 * l : Nat) : ℝ) = 1 / 2 := by
    have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    push_cast; field_simp [hl0]
  rw [hc] at h1
  have hgc_ge : (1 / 2 : ℝ) ≤ gammaC (1 / 2) := by
    unfold gammaC
    have hlog_le : Real.log (Real.exp 1 / (1 / 2 : ℝ)) ≤ 4 := by
      have h2e : Real.exp 1 / (1 / 2 : ℝ) ≤ Real.exp 4 := by
        rw [div_div_eq_mul_div, div_one, show Real.exp 4 = Real.exp 1 * Real.exp 3 by
          rw [← Real.exp_add]; norm_num]
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he3 : (2 : ℝ) ≤ Real.exp 3 := by
          have := Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 3); linarith
        nlinarith [Real.exp_pos 1]
      calc Real.log (Real.exp 1 / (1 / 2 : ℝ))
          ≤ Real.log (Real.exp 4) := Real.log_le_log (by positivity) h2e
        _ = 4 := Real.log_exp 4
    have hlog_pos : 0 < Real.log (Real.exp 1 / (1 / 2 : ℝ)) := by
      apply Real.log_pos; rw [lt_div_iff₀ (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have hden_le : (1 / 2 : ℝ) * Real.log (Real.exp 1 / (1 / 2 : ℝ)) ≤ 2 := by linarith
    exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
      (one_div_le_one_div_of_le (by positivity) hden_le)
  have hlog_nn : 0 ≤ Real.log (1 / δ) := (Real.log_pos ((one_lt_div hδ0).mpr (by linarith))).le
  refine le_trans ?_ h1
  apply min_le_min
  · linarith
  · have hcoeff : (1 : ℝ) / 3200 ≤ (1 - (1 / 2 : ℝ)) ^ 2 * gammaC (1 / 2) / 400 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (show 0 ≤ (n : ℝ) * Real.log (1 / δ) / ((2 * l : Nat) : ℝ) by positivity)
    calc (n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))
        = ((1 : ℝ) / 3200) * ((n : ℝ) * Real.log (1 / δ) / ((2 * l : Nat) : ℝ)) := by ring
      _ ≤ _ := hmul

end Theorem18AndTheorem1

end PNP.KPW21MostlyDisjDirectSumCore
