/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BassilySmithShuffleSeparationCore
import PNP.DruckerStatisticalConcealingCore
import PNP.Fortnow87EntropyCollisionBoundCore
import PNP.NisanZuckermanExtractorCore

/-!
# Hellinger Distance, Base-2 Information Complexity, & `Missing-Element` Core (Dinur, `TR23-084`)

This module formalizes the information-theoretic, Hellinger-distance, and multiparty
communication-complexity foundations of Itai Dinur, *Time-Space Lower Bounds for Bounded-Error
Computation in the Random-Query Model*, SODA 2024 (`https://doi.org/10.1137/1.9781611977912.103`),
ECCC Report `TR23-084` Rev #1 (`https://eccc.weizmann.ac.il/report/2023/084/`):

1. **Standardized `ProbDist` Carrier, Base-2 Entropy, Mutual Information, & Hoeffding (`Section 1`):**
   - Bridges `ProbDist` (`ℝ`-valued distributions from `PNP.IK10MomentMethodChernoffCore`) to
     `NisanZuckermanExtractorCore.Dist`, `DruckerStatisticalConcealingCore.IsDist`, and
     `Fortnow87EntropyCollisionBoundCore.shannonEntropy`.
   - Defines discrete base-2 Shannon entropy `entropy2`, conditional entropy `condEntropy2`,
     mutual information `mutualInfo2`, and conditional mutual information `condMutualInfo2`, proving
     nonnegativity (`mutualInfo2_nonneg`), symmetry (`mutualInfo2_symm`), conditioning reduces
     entropy (`condEntropy2_le_entropy2`), `entropy2_le_logb2_card`, the chain rule
     (`mutualInfo2_chainRule`), and superadditivity over independent coordinate blocks
     (`mutualInfo2_prodSeq_ge_sum`), together with Boolean Hoeffding (`prop1_hoeffding_bool`).
2. **Hellinger Distance & Inline `[BJKS04]` Lemmas (`Props 3–6`, `Section 2`):**
   - Defines squared Hellinger distance `hellingerSq` and Hellinger distance `hellinger`, proving
     Hellinger data processing (`hellingerSq_bindProbDist_le`) and bridges to
     `DruckerStatisticalConcealingCore.{hellinger_le_kl, tv_sq_le_hellinger}`.
   - Proves `binaryEntropy_le_two_mul_sqrt` (`h_2(p) ≤ 2 √(p(1-p))`) inline to deduce
     **`Proposition 3`** (`[BJKS04]` Lemma 6.5: `h^2(P_0, P_1) ≤ I(Z; X_Z)` in base `2`),
     and **`Proposition 4`** (`[BJKS04]` Lemma 6.2: `1 - √(2(δ_0 + δ_1)) ≤ h^2(P, Q)`).
   - Formalizes `k`-party fixed-length private-coin blackboard protocols `PrivCoinProtocol` with
     product coins, proves exact rectangular factorization (`privCoinProtocol_rect`), and deduces
     **`Proposition 5`** (cut-and-paste) and **`Proposition 6`** (diagonal cut-and-paste) inline
     for arbitrary `k`.
3. **Unit & Multi-Dimensional `Missing-Element` Lower Bounds (`Props 7–13`, `Section 3–4`):**
   - Proves `ME_k` information lower bound **`Proposition 7`** (`≥ (1/2)(1 - 2√(δ + 1/6))`),
     `ME_{k,n}` direct-sum lower bound **`Proposition 8`**, `PubCoinProtocol` (`C_v(Π)`),
     public-to-private reduction **`Proposition 9`**, fixed-length `C_v(Π)` lower bound
     **`Proposition 10`**, constant-error amplification **`Proposition 11`**, constant-error lower
     bound **`Proposition 12`**, and error-approaching-`1/2` lower bound **`Proposition 13`**
     with exact `sup_{m ≥ 2} (m/(m+1))^m = 4/9` giving `(1/4 + 4/9)/2 = 25/72 < 49/100`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Dinur23HellingerAndMissingElementCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.BassilySmithShuffleSeparationCore

/-! ## Section 1: Standardized `ProbDist` Combinators, Base-2 Entropy, & Chain Rule -/

section CarrierAndBase2Info

/-- Embed an exact `ℚ`-valued `NisanZuckermanExtractorCore.Dist` into `ProbDist` (`ℝ`). -/
noncomputable def distToProbDist {Ω : Type} [Fintype Ω]
    (D : PNP.NisanZuckermanExtractorCore.Dist Ω) : ProbDist Ω where
  p ω := (D.p ω : ℝ)
  nonneg ω := Rat.cast_nonneg.mpr (D.nonneg ω)
  sum_one := by
    have hsum : (∑ ω : Ω, (D.p ω : ℝ)) = ((∑ ω : Ω, D.p ω : ℚ) : ℝ) := by push_cast; rfl
    rw [hsum, D.sum_one]
    simp

/-- `probEvent` under `distToProbDist` agrees with `NisanZuckermanExtractorCore.probEvent`. -/
theorem probEvent_distToProbDist {Ω : Type} [Fintype Ω]
    (D : PNP.NisanZuckermanExtractorCore.Dist Ω) (E : Ω → Bool) :
    probEvent (distToProbDist D) (fun ω => E ω = true) =
      (PNP.NisanZuckermanExtractorCore.probEvent D E : ℝ) := by
  unfold probEvent PNP.NisanZuckermanExtractorCore.probEvent distToProbDist
  dsimp only
  push_cast
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp

/-- `distToProbDist` maps `NisanZuckermanExtractorCore.unifDist` to `unifProbDist`. -/
theorem distToProbDist_unifDist (Ω : Type) [Fintype Ω] [Nonempty Ω] :
    distToProbDist (PNP.NisanZuckermanExtractorCore.unifDist Ω) = unifProbDist Ω := by
  ext ω
  simp [distToProbDist, unifProbDist, PNP.NisanZuckermanExtractorCore.unifDist]

/-- View a `ProbDist Ω` as a `DruckerStatisticalConcealingCore.IsDist`. -/
theorem probDist_toIsDist {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) :
    PNP.DruckerStatisticalConcealingCore.IsDist D.p :=
  ⟨D.nonneg, D.sum_one⟩

/-- Independent product distribution over a finite dependent family `∀ i : Fin k, α i`. -/
noncomputable def piProbDist {k : Nat} (α : Fin k → Type*) [∀ i, Fintype (α i)]
    (Ds : ∀ i, ProbDist (α i)) : ProbDist (∀ i, α i) where
  p r := ∏ i : Fin k, (Ds i).p (r i)
  nonneg r := Finset.prod_nonneg fun i _ => (Ds i).nonneg (r i)
  sum_one := by
    classical
    rw [← Fintype.prod_sum (fun i a => (Ds i).p a)]
    refine Finset.prod_eq_one fun i _ => (Ds i).sum_one

/-- `Prop 1` (Dinur `TR23-084` Proposition 1 / Hoeffding): for independent `{0, 1}` indicators
`Z : Fin t → α → Bool` under `prodSeqProbDist α t Ds`, `𝔼[∑ Z_i]` concentrates with `2 exp(...)`. -/
theorem prop1_hoeffding_bool {α : Type*} [Fintype α] {t : Nat} (ht : 1 ≤ t)
    (Ds : Fin t → ProbDist α) (Z : Fin t → α → Bool) {η : ℝ} (hη : 0 ≤ η) :
    probEvent (prodSeqProbDist α t Ds)
      (fun f => η ≤ |∑ i : Fin t, (boolInd (Z i (f i)) - expect (Ds i) (fun a => boolInd (Z i a)))|) ≤
      2 * Real.exp (-η ^ 2 / (2 * (t : ℝ))) := by
  have hbd : ∀ i : Fin t, ∀ a : α,
      |boolInd (Z i a) - expect (Ds i) (fun x => boolInd (Z i x))| ≤ 1 := by
    intro i a
    have h0 : 0 ≤ boolInd (Z i a) := boolInd_nonneg _
    have h1 : boolInd (Z i a) ≤ 1 := boolInd_le_one _
    have he0 : 0 ≤ expect (Ds i) (fun x => boolInd (Z i x)) := by
      unfold expect
      exact Finset.sum_nonneg fun x _ => mul_nonneg ((Ds i).nonneg x) (boolInd_nonneg _)
    have he1 : expect (Ds i) (fun x => boolInd (Z i x)) ≤ 1 := by
      calc expect (Ds i) (fun x => boolInd (Z i x))
          ≤ expect (Ds i) (fun _ => (1 : ℝ)) := expect_le_expect _ fun x => boolInd_le_one _
        _ = 1 := expect_const _ _
    rw [abs_le]
    constructor <;> linarith
  simpa using hoeffding_prodSeq_le ht Ds (fun i a => boolInd (Z i a)) zero_lt_one hη hbd

/-- Left marginal of a joint distribution `J : ProbDist (α × β)`. -/
noncomputable def fstMarginal {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) : ProbDist α where
  p a := ∑ b : β, J.p (a, b)
  nonneg a := Finset.sum_nonneg fun b _ => J.nonneg (a, b)
  sum_one := by rw [← Fintype.sum_prod_type]; exact J.sum_one

/-- Right marginal of a joint distribution `J : ProbDist (α × β)`. -/
noncomputable def sndMarginal {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) : ProbDist β where
  p b := ∑ a : α, J.p (a, b)
  nonneg b := Finset.sum_nonneg fun a _ => J.nonneg (a, b)
  sum_one := by rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact J.sum_one

/-- Swap coordinates of a joint distribution `J : ProbDist (α × β)`. -/
noncomputable def swapProbDist {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) : ProbDist (β × α) where
  p ba := J.p (ba.2, ba.1)
  nonneg ba := J.nonneg (ba.2, ba.1)
  sum_one := by
    let e : (β × α) ≃ (α × β) := Equiv.prodComm β α
    rw [Fintype.sum_equiv e (fun ba => J.p (ba.2, ba.1)) J.p (fun _ => rfl)]
    exact J.sum_one

/-- Channel-induced joint distribution `x ∼ D, y ∼ K x` on `α × β`. -/
noncomputable def jointProbDist {α β : Type*} [Fintype α] [Fintype β]
    (D : ProbDist α) (K : α → ProbDist β) : ProbDist (α × β) where
  p ab := D.p ab.1 * (K ab.1).p ab.2
  nonneg ab := mul_nonneg (D.nonneg ab.1) ((K ab.1).nonneg ab.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    calc ∑ a : α, ∑ b : β, D.p a * (K a).p b
        = ∑ a : α, D.p a * ∑ b : β, (K a).p b :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a : α, D.p a := Finset.sum_congr rfl fun a _ => by rw [(K a).sum_one, mul_one]
      _ = 1 := D.sum_one

/-- Left marginal of `jointProbDist D K` equals `D`. -/
@[simp] theorem fstMarginal_jointProbDist {α β : Type*} [Fintype α] [Fintype β]
    (D : ProbDist α) (K : α → ProbDist β) :
    fstMarginal (jointProbDist D K) = D := by
  ext a
  simp only [fstMarginal, jointProbDist]
  rw [← Finset.mul_sum, (K a).sum_one, mul_one]

/-- Right marginal of `jointProbDist D K` equals `bindProbDist D K`. -/
@[simp] theorem sndMarginal_jointProbDist {α β : Type*} [Fintype α] [Fintype β]
    (D : ProbDist α) (K : α → ProbDist β) :
    sndMarginal (jointProbDist D K) = bindProbDist D K := by
  ext b
  rfl

/-- Conditional distribution on `α` given `b : β` (falling back to `dirac` when `p_B b = 0`). -/
noncomputable def condFst {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (J : ProbDist (α × β)) (b : β) : ProbDist α :=
  let qb := (sndMarginal J).p b
  if h : 0 < qb then
    { p := fun a => J.p (a, b) / qb
      nonneg := fun a => div_nonneg (J.nonneg (a, b)) h.le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt h) }
  else
    let _ := Classical.decEq α
    diracProbDist (Classical.arbitrary α)

/-- Base-2 Shannon entropy `H_2(P) = - ∑ ω, P(ω) log_2 P(ω)` (in bits). -/
noncomputable def entropy2 {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) : ℝ :=
  ∑ ω : Ω, -(P.p ω * Real.logb 2 (P.p ω))

/-- Base-2 conditional entropy `H_2(A | B) = - ∑_{a,b} J(a,b) log_2 (J(a,b) / p_B(b))`. -/
noncomputable def condEntropy2 {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) : ℝ :=
  ∑ a : α, ∑ b : β, -(J.p (a, b) * Real.logb 2 (J.p (a, b) / (sndMarginal J).p b))

/-- Base-2 mutual information `I(A; B) = ∑_{a,b} J(a,b) log_2 (J(a,b) / (p_A(a) * p_B(b)))`. -/
noncomputable def mutualInfo2 {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) : ℝ :=
  ∑ a : α, ∑ b : β,
    J.p (a, b) * Real.logb 2 (J.p (a, b) / ((fstMarginal J).p a * (sndMarginal J).p b))

/-- Base-2 conditional mutual information `I(A; B | C) = ∑ c, p_C(c) * I(A; B | C = c)`. -/
noncomputable def condMutualInfo2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty (α × β)] (J : ProbDist ((α × β) × γ)) : ℝ :=
  ∑ c : γ, (sndMarginal J).p c * mutualInfo2 (condFst J c)

/-- Exact scale bridge: `entropy2 P = Drucker.entropy P.p / Real.log 2`. -/
theorem entropy2_eq_drucker_entropy_div {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) :
    entropy2 P = PNP.DruckerStatisticalConcealingCore.entropy P.p / Real.log 2 := by
  unfold entropy2 PNP.DruckerStatisticalConcealingCore.entropy Real.logb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Real.negMulLog]
  ring

/-- Base-2 entropy is nonnegative. -/
theorem entropy2_nonneg {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) : 0 ≤ entropy2 P := by
  unfold entropy2
  refine Finset.sum_nonneg fun ω _ => ?_
  rcases (P.nonneg ω).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hle : P.p ω ≤ 1 := P.le_one ω
    have hlog : Real.logb 2 (P.p ω) ≤ 0 :=
      Real.logb_nonpos (by norm_num) hpos.le hle
    nlinarith

/-- Base-2 entropy of a distribution on `Ω` is at most `log_2 |Ω|` (via
`DruckerStatisticalConcealingCore.entropy_le_log_card`). -/
theorem entropy2_le_logb2_card {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) :
    entropy2 P ≤ Real.logb 2 (Fintype.card Ω) := by
  rw [entropy2_eq_drucker_entropy_div, Real.logb]
  exact div_le_div_of_nonneg_right
    (PNP.DruckerStatisticalConcealingCore.entropy_le_log_card (probDist_toIsDist P))
    (Real.log_pos (by norm_num)).le

/-- Specialization of `entropy2_le_logb2_card` to fixed-length `C`-bit transcripts (`H_2 ≤ C`). -/
theorem entropy2_bits_le {C : Nat} (P : ProbDist (Fin C → Bool)) :
    entropy2 P ≤ (C : ℝ) := by
  calc entropy2 P ≤ Real.logb 2 (Fintype.card (Fin C → Bool)) := entropy2_le_logb2_card P
    _ = Real.logb 2 ((2 : ℝ) ^ C) := by simp
    _ = (C : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Exact bridge from `entropy2` of a uniform sampler to `Fortnow87.shannonEntropy`. -/
theorem entropy2_mapProbDist_unif_eq_shannonEntropy {M : Nat} [NeZero M] {α : Type*} [Fintype α]
    (f : Fin M → α) :
    let _ := Classical.decEq α
    entropy2 (mapProbDist f (unifProbDist (Fin M))) =
      PNP.Fortnow87EntropyCollisionBoundCore.shannonEntropy f := by
  classical
  have hM : 0 < M := NeZero.pos M
  have hMne : M ≠ 0 := Nat.ne_of_gt hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let D := mapProbDist f (unifProbDist (Fin M))
  let fib (a : α) : Finset (Fin M) := Finset.univ.filter fun u => f u = a
  have hDp : ∀ a : α, D.p a = ((fib a).card : ℝ) / (M : ℝ) := fun a => by
    dsimp only [D, mapProbDist, unifProbDist]
    have hsum : (∑ u : Fin M, if f u = a then (Fintype.card (Fin M) : ℝ)⁻¹ else 0) =
        ((fib a).card : ℝ) * (M : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      simp [fib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, div_eq_mul_inv]
  have hf_sum : ∑ u : Fin M,
      Real.logb 2 ((M : ℝ) / ((fib (f u)).card : ℝ)) =
      ∑ a ∈ Finset.univ.image f, ((fib a).card : ℝ) *
        Real.logb 2 ((M : ℝ) / ((fib a).card : ℝ)) := by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image f) (g := f) (fun u _ => Finset.mem_image_of_mem f (Finset.mem_univ u))
      (fun u => Real.logb 2 ((M : ℝ) / ((fib (f u)).card : ℝ)))
    rw [← hpart]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hconst : ∑ u ∈ fib a, Real.logb 2 ((M : ℝ) / ((fib (f u)).card : ℝ)) =
        ∑ _u ∈ fib a, Real.logb 2 ((M : ℝ) / ((fib a).card : ℝ)) :=
      Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    change ∑ u ∈ fib a, Real.logb 2 ((M : ℝ) / ((fib (f u)).card : ℝ)) = _
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  unfold entropy2 PNP.Fortnow87EntropyCollisionBoundCore.shannonEntropy
  simp only [hMne, ↓reduceIte]
  change ∑ a : α, -(D.p a * Real.logb 2 (D.p a)) = _
  rw [hf_sum, Finset.mul_sum]
  have hzero : ∀ a : α, a ∉ Finset.univ.image f → -(D.p a * Real.logb 2 (D.p a)) = 0 := by
    intro a ha
    have hce : fib a = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact ha (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩)
    rw [hDp a, hce]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun a _ ha => hzero a ha)]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp ha
  have hcpos : (0 : ℝ) < ((fib a).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  rw [hDp a]
  have hinv : Real.logb 2 (((fib a).card : ℝ) / (M : ℝ)) =
      -Real.logb 2 ((M : ℝ) / ((fib a).card : ℝ)) := by
    rw [Real.logb_div hcpos.ne' hMpos.ne', Real.logb_div hMpos.ne' hcpos.ne']; ring
  rw [hinv]
  ring

/-- `J.p (a, b) ≤ (fstMarginal J).p a`. -/
theorem le_fstMarginal {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) (a : α) (b : β) :
    J.p (a, b) ≤ (fstMarginal J).p a :=
  Finset.single_le_sum (fun b' _ => J.nonneg (a, b')) (Finset.mem_univ b)

/-- `J.p (a, b) ≤ (sndMarginal J).p b`. -/
theorem le_sndMarginal {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) (a : α) (b : β) :
    J.p (a, b) ≤ (sndMarginal J).p b :=
  Finset.single_le_sum (fun a' _ => J.nonneg (a', b)) (Finset.mem_univ a)

/-- Conditional entropy equals expected entropy of the conditional fibers `condFst J b`. -/
theorem condEntropy2_eq_expect {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (J : ProbDist (α × β)) :
    condEntropy2 J = ∑ b : β, (sndMarginal J).p b * entropy2 (condFst J b) := by
  unfold condEntropy2 entropy2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hb : 0 < (sndMarginal J).p b
  · simp only [condFst, hb, ↓reduceDIte]
    have hqb : (sndMarginal J).p b ≠ 0 := hb.ne'
    field_simp [hqb]
  · have hb0 : (sndMarginal J).p b = 0 :=
      le_antisymm (le_of_not_gt hb) ((sndMarginal J).nonneg b)
    have hab0 : J.p (a, b) = 0 :=
      le_antisymm (hb0 ▸ le_sndMarginal J a b) (J.nonneg (a, b))
    simp [hb0, hab0]

/-- Conditional entropy is nonnegative. -/
theorem condEntropy2_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) : 0 ≤ condEntropy2 J := by
  unfold condEntropy2
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  rcases (J.nonneg (a, b)).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hbpos : 0 < (sndMarginal J).p b := lt_of_lt_of_le hpos (le_sndMarginal J a b)
    have hle1 : J.p (a, b) / (sndMarginal J).p b ≤ 1 :=
      (div_le_one hbpos).mpr (le_sndMarginal J a b)
    have hlog : Real.logb 2 (J.p (a, b) / (sndMarginal J).p b) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (div_pos hpos hbpos).le hle1
    nlinarith

/-- Base-2 identity `I(A; B) = H_2(A) - H_2(A | B)`. -/
theorem mutualInfo2_eq_entropy2_sub_condEntropy2 {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) :
    mutualInfo2 J = entropy2 (fstMarginal J) - condEntropy2 J := by
  unfold mutualInfo2 entropy2 condEntropy2
  have hterm : ∀ a : α, ∀ b : β,
      J.p (a, b) * Real.logb 2 (J.p (a, b) / ((fstMarginal J).p a * (sndMarginal J).p b)) =
        -(J.p (a, b) * Real.logb 2 ((fstMarginal J).p a)) -
          -(J.p (a, b) * Real.logb 2 (J.p (a, b) / (sndMarginal J).p b)) := by
    intro a b
    rcases (J.nonneg (a, b)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have ha : 0 < (fstMarginal J).p a := lt_of_lt_of_le hpos (le_fstMarginal J a b)
      have hb : 0 < (sndMarginal J).p b := lt_of_lt_of_le hpos (le_sndMarginal J a b)
      have hdiv : J.p (a, b) / ((fstMarginal J).p a * (sndMarginal J).p b) =
          (J.p (a, b) / (sndMarginal J).p b) / (fstMarginal J).p a := by
        field_simp [ha.ne', hb.ne']
      rw [hdiv, Real.logb_div (div_pos hpos hb).ne' ha.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
  rfl

/-- Symmetry of base-2 mutual information: `mutualInfo2 (swapProbDist J) = mutualInfo2 J`. -/
theorem mutualInfo2_swap {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) : mutualInfo2 (swapProbDist J) = mutualInfo2 J := by
  unfold mutualInfo2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : (fstMarginal (swapProbDist J)).p b = (sndMarginal J).p b := rfl
  have h2 : (sndMarginal (swapProbDist J)).p a = (fstMarginal J).p a := rfl
  have h3 : (swapProbDist J).p (b, a) = J.p (a, b) := rfl
  rw [h1, h2, h3, mul_comm ((sndMarginal J).p b) ((fstMarginal J).p a)]

/-- Base-2 mutual information is `KL(J ‖ p_A ⊗ p_B) / ln 2`. -/
theorem mutualInfo2_eq_realKL_div {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) :
    mutualInfo2 J =
      realKL J (prodProbDist (fstMarginal J) (sndMarginal J)) / Real.log 2 := by
  unfold mutualInfo2 realKL prodProbDist Real.logb
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases (J.nonneg (a, b)).eq_or_lt with h0 | hpos
  · simp [← h0]
  · simp only [hpos, ↓reduceIte]
    ring

/-- Base-2 mutual information is nonnegative. -/
theorem mutualInfo2_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) : 0 ≤ mutualInfo2 J := by
  rw [mutualInfo2_eq_realKL_div]
  refine div_nonneg (realKL_nonneg J (prodProbDist (fstMarginal J) (sndMarginal J)) ?_)
    (Real.log_pos (by norm_num)).le
  intro ⟨a, b⟩ hab
  exact mul_pos (lt_of_lt_of_le hab (le_fstMarginal J a b))
    (lt_of_lt_of_le hab (le_sndMarginal J a b))

/-- Conditioning cannot increase base-2 entropy: `H_2(A | B) ≤ H_2(A)`. -/
theorem condEntropy2_le_entropy2 {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) : condEntropy2 J ≤ entropy2 (fstMarginal J) := by
  linarith [mutualInfo2_nonneg J, mutualInfo2_eq_entropy2_sub_condEntropy2 J]

/-- Mutual information is bounded by the left marginal entropy `I(A; B) ≤ H_2(A)`. -/
theorem mutualInfo2_le_entropy2_fst {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) : mutualInfo2 J ≤ entropy2 (fstMarginal J) := by
  linarith [condEntropy2_nonneg J, mutualInfo2_eq_entropy2_sub_condEntropy2 J]

/-- Mutual information is bounded by the right marginal entropy `I(A; B) ≤ H_2(B)`. -/
theorem mutualInfo2_le_entropy2_snd {α β : Type*} [Fintype α] [Fintype β]
    (J : ProbDist (α × β)) : mutualInfo2 J ≤ entropy2 (sndMarginal J) := by
  rw [← mutualInfo2_swap]
  exact mutualInfo2_le_entropy2_fst (swapProbDist J)

/-- Project `(α × β) × γ` to `α × γ`. -/
noncomputable def marg13 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : ProbDist ((α × β) × γ)) : ProbDist (α × γ) where
  p ac := ∑ b : β, J.p ((ac.1, b), ac.2)
  nonneg ac := Finset.sum_nonneg fun b _ => J.nonneg _
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hsum : ∑ a : α, ∑ c : γ, ∑ b : β, J.p ((a, b), c) =
        ∑ ab : α × β, ∑ c : γ, J.p (ab, c) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hsum, ← Fintype.sum_prod_type]
    exact J.sum_one

/-- Reassociate `((α × β) × γ)` to `(β × (α × γ))`. -/
noncomputable def reassocTo213 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : ProbDist ((α × β) × γ)) : ProbDist (β × (α × γ)) where
  p bac := J.p ((bac.2.1, bac.1), bac.2.2)
  nonneg bac := J.nonneg _
  sum_one := by
    let e : (β × (α × γ)) ≃ ((α × β) × γ) :=
      { toFun := fun bac => ((bac.2.1, bac.1), bac.2.2)
        invFun := fun abc => (abc.1.2, (abc.1.1, abc.2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Fintype.sum_equiv e (fun bac => J.p ((bac.2.1, bac.1), bac.2.2)) J.p (fun _ => rfl)]
    exact J.sum_one

/-- Conditional mutual information `I(B; C | A)` for `(A, B, C) ∼ J`. -/
noncomputable def condMutualInfo2Mid {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty (β × γ)] (J : ProbDist ((α × β) × γ)) : ℝ :=
  let _ := Classical.decEq α
  let _ := Classical.decEq β
  let _ := Classical.decEq γ
  condMutualInfo2 (mapProbDist (fun abc => ((abc.1.2, abc.2), abc.1.1)) J)

-- Helper: map `((a, b), c) ↦ ((b, c), a)` commutes with `ProbDist` sums cleanly.
private noncomputable def rotTo231 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : ProbDist ((α × β) × γ)) : ProbDist ((β × γ) × α) where
  p bca := J.p ((bca.2, bca.1.1), bca.1.2)
  nonneg bca := J.nonneg _
  sum_one := by
    let e : ((β × γ) × α) ≃ ((α × β) × γ) :=
      { toFun := fun bca => ((bca.2, bca.1.1), bca.1.2)
        invFun := fun abc => ((abc.1.2, abc.2), abc.1.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Fintype.sum_equiv e (fun bca => J.p ((bca.2, bca.1.1), bca.1.2)) J.p (fun _ => rfl)]
    exact J.sum_one

-- Helper: canonical conditional mutual information triple sum `∑ a b c, J * log_2(J * p_A / (p_{AB} * p_{AC}))`.
private noncomputable def condInfoTripleSum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : ProbDist ((α × β) × γ)) : ℝ :=
  ∑ a : α, ∑ b : β, ∑ c : γ, J.p ((a, b), c) *
    Real.logb 2 (J.p ((a, b), c) * (fstMarginal (fstMarginal J)).p a /
      ((fstMarginal J).p (a, b) * (marg13 J).p (a, c)))

/-- Conditional mutual information `I(B; C | A)` equals `condInfoTripleSum J`. -/
private theorem condMutualInfo2_rotTo231_eq_tripleSum {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Nonempty (β × γ)] (J : ProbDist ((α × β) × γ)) :
    condMutualInfo2 (rotTo231 J) = condInfoTripleSum J := by
  unfold condMutualInfo2 condInfoTripleSum
  refine Finset.sum_congr rfl fun a _ => ?_
  have hm : (sndMarginal (rotTo231 J)).p a = (fstMarginal (fstMarginal J)).p a := by
    unfold sndMarginal rotTo231 fstMarginal
    dsimp only
    rw [Fintype.sum_prod_type]
  rw [hm]
  by_cases ha : 0 < (fstMarginal (fstMarginal J)).p a
  · have ha' : 0 < (sndMarginal (rotTo231 J)).p a := hm ▸ ha
    unfold mutualInfo2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hpbc : ∀ b' c', (condFst (rotTo231 J) a).p (b', c') =
        J.p ((a, b'), c') / (fstMarginal (fstMarginal J)).p a := fun b' c' => by
      simp only [condFst, ha', ↓reduceDIte]
      rw [hm]
      rfl
    have hfst : (fstMarginal (condFst (rotTo231 J) a)).p b =
        (fstMarginal J).p (a, b) / (fstMarginal (fstMarginal J)).p a := by
      unfold fstMarginal
      simp_rw [hpbc]
      rw [← Finset.sum_div]
      rfl
    have hsnd : (sndMarginal (condFst (rotTo231 J) a)).p c =
        (marg13 J).p (a, c) / (fstMarginal (fstMarginal J)).p a := by
      unfold sndMarginal marg13
      simp_rw [hpbc]
      rw [← Finset.sum_div]
    rw [hpbc b c, hfst, hsnd]
    rcases (J.nonneg ((a, b), c)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hpa_ne : (fstMarginal (fstMarginal J)).p a ≠ 0 := ha.ne'
      have hab_pos : 0 < (fstMarginal J).p (a, b) :=
        lt_of_lt_of_le hpos (le_fstMarginal J (a, b) c)
      have hac_pos : 0 < (marg13 J).p (a, c) :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun b' _ => J.nonneg ((a, b'), c))
          (Finset.mem_univ b))
      have harg : (J.p ((a, b), c) / (fstMarginal (fstMarginal J)).p a) /
          ((fstMarginal J).p (a, b) / (fstMarginal (fstMarginal J)).p a *
           ((marg13 J).p (a, c) / (fstMarginal (fstMarginal J)).p a)) =
          J.p ((a, b), c) * (fstMarginal (fstMarginal J)).p a /
            ((fstMarginal J).p (a, b) * (marg13 J).p (a, c)) := by
        field_simp [hpa_ne, hab_pos.ne', hac_pos.ne']
      rw [harg]
      field_simp [hpa_ne]
  · have ha0 : (fstMarginal (fstMarginal J)).p a = 0 :=
      le_antisymm (le_of_not_gt ha) ((fstMarginal (fstMarginal J)).nonneg a)
    rw [ha0, zero_mul]
    symm
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    have hab0 : (fstMarginal J).p (a, b) = 0 :=
      le_antisymm (ha0 ▸ le_fstMarginal (fstMarginal J) a b) ((fstMarginal J).nonneg (a, b))
    have habc0 : J.p ((a, b), c) = 0 :=
      le_antisymm (hab0 ▸ le_fstMarginal J (a, b) c) (J.nonneg ((a, b), c))
    simp [habc0]

/-- Direct triple-sum formula for `condMutualInfo2 (rotTo231 J)` = `I(B; C | A)`. -/
theorem condMutualInfo2_rotTo231_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty (β × γ)] (J : ProbDist ((α × β) × γ)) :
    condMutualInfo2 (rotTo231 J) =
      mutualInfo2 (reassocTo213 J) - mutualInfo2 (fstMarginal J) := by
  rw [condMutualInfo2_rotTo231_eq_tripleSum J]
  symm
  have h1 : mutualInfo2 (reassocTo213 J) = ∑ a : α, ∑ b : β, ∑ c : γ, J.p ((a, b), c) *
        Real.logb 2 (J.p ((a, b), c) / ((fstMarginal (reassocTo213 J)).p b * (marg13 J).p (a, c))) := by
    unfold mutualInfo2
    rw [Finset.sum_congr rfl fun b _ => Fintype.sum_prod_type _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
  have h2 : mutualInfo2 (fstMarginal J) = ∑ a : α, ∑ b : β, ∑ c : γ, J.p ((a, b), c) *
        Real.logb 2 ((fstMarginal J).p (a, b) /
          ((fstMarginal (fstMarginal J)).p a * (fstMarginal (reassocTo213 J)).p b)) := by
    unfold mutualInfo2
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hsnd_eq : (sndMarginal (fstMarginal J)).p b = (fstMarginal (reassocTo213 J)).p b := by
      unfold sndMarginal fstMarginal reassocTo213; dsimp only; simp_rw [Fintype.sum_prod_type]
    rw [← hsnd_eq, ← Finset.sum_mul]; rfl
  unfold condInfoTripleSum
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases (J.nonneg ((a, b), c)).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have ha : 0 < (fstMarginal (fstMarginal J)).p a :=
          lt_of_lt_of_le (lt_of_lt_of_le hpos (le_fstMarginal J (a, b) c)) (le_fstMarginal (fstMarginal J) a b)
        have hb : 0 < (fstMarginal (reassocTo213 J)).p b :=
          lt_of_lt_of_le hpos (le_fstMarginal (reassocTo213 J) b (a, c))
        have hab : 0 < (fstMarginal J).p (a, b) := lt_of_lt_of_le hpos (le_fstMarginal J (a, b) c)
        have hac : 0 < (marg13 J).p (a, c) :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (fun b' _ => J.nonneg ((a, b'), c)) (Finset.mem_univ b))
        rw [← mul_sub, ← Real.logb_div (div_pos hpos (mul_pos hb hac)).ne' (div_pos hab (mul_pos ha hb)).ne']
        congr 2; field_simp [ha.ne', hb.ne', hab.ne', hac.ne']

/-- **Chain Rule for Base-2 Mutual Information (`mutualInfo2_chainRule`):**
`I((A, B); C) = I(A; C) + I(B; C | A)` for any joint `J : ProbDist ((α × β) × γ)`. -/
theorem mutualInfo2_chainRule {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty (β × γ)] (J : ProbDist ((α × β) × γ)) :
    mutualInfo2 J = mutualInfo2 (marg13 J) + condMutualInfo2 (rotTo231 J) := by
  have h1 : mutualInfo2 J - mutualInfo2 (marg13 J) = condInfoTripleSum J := by
    have hm1 : mutualInfo2 J = ∑ a : α, ∑ b : β, ∑ c : γ, J.p ((a, b), c) *
          Real.logb 2 (J.p ((a, b), c) / ((fstMarginal J).p (a, b) * (sndMarginal J).p c)) := by
      unfold mutualInfo2; rw [Fintype.sum_prod_type]
    have hm2 : mutualInfo2 (marg13 J) = ∑ a : α, ∑ b : β, ∑ c : γ, J.p ((a, b), c) *
          Real.logb 2 ((marg13 J).p (a, c) / ((fstMarginal (fstMarginal J)).p a * (sndMarginal J).p c)) := by
      unfold mutualInfo2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hfa : (fstMarginal (marg13 J)).p a = (fstMarginal (fstMarginal J)).p a := by
        unfold fstMarginal marg13; dsimp only; exact Finset.sum_comm
      have hsc : (sndMarginal (marg13 J)).p c = (sndMarginal J).p c := by
        unfold sndMarginal marg13; dsimp only; rw [Fintype.sum_prod_type]
      rw [hfa, hsc, ← Finset.sum_mul]; rfl
    unfold condInfoTripleSum
    rw [hm1, hm2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rcases (J.nonneg ((a, b), c)).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have ha : 0 < (fstMarginal (fstMarginal J)).p a :=
            lt_of_lt_of_le (lt_of_lt_of_le hpos (le_fstMarginal J (a, b) c)) (le_fstMarginal (fstMarginal J) a b)
          have hc : 0 < (sndMarginal J).p c := lt_of_lt_of_le hpos (le_sndMarginal J (a, b) c)
          have hab : 0 < (fstMarginal J).p (a, b) := lt_of_lt_of_le hpos (le_fstMarginal J (a, b) c)
          have hac : 0 < (marg13 J).p (a, c) :=
            lt_of_lt_of_le hpos (Finset.single_le_sum (fun b' _ => J.nonneg ((a, b'), c)) (Finset.mem_univ b))
          rw [← mul_sub, ← Real.logb_div (div_pos hpos (mul_pos hab hc)).ne' (div_pos hac (mul_pos ha hc)).ne']
          congr 2; field_simp [ha.ne', hc.ne', hab.ne', hac.ne']
  rw [condMutualInfo2_rotTo231_eq_tripleSum J, ← h1]; ring

/-- Nonnegativity of `condMutualInfo2`. -/
theorem condMutualInfo2_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty (α × β)] (J : ProbDist ((α × β) × γ)) : 0 ≤ condMutualInfo2 J := by
  unfold condMutualInfo2
  exact Finset.sum_nonneg fun c _ => mul_nonneg ((sndMarginal J).nonneg c) (mutualInfo2_nonneg _)

/-- Project `(α × β) × γ` to `β × γ`. -/
noncomputable def marg23 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : ProbDist ((α × β) × γ)) : ProbDist (β × γ) where
  p bc := ∑ a : α, J.p ((a, bc.1), bc.2)
  nonneg bc := Finset.sum_nonneg fun a _ => J.nonneg _
  sum_one := by
    let e : (β × γ) × α ≃ (α × β) × γ :=
      { toFun := fun bca => ((bca.2, bca.1.1), bca.1.2)
        invFun := fun abc => ((abc.1.2, abc.2), abc.1.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have h1 : ∑ bc : β × γ, ∑ a : α, J.p ((a, bc.1), bc.2) =
        ∑ bca : (β × γ) × α, J.p ((bca.2, bca.1.1), bca.1.2) :=
      (Fintype.sum_prod_type (fun bca : (β × γ) × α => J.p ((bca.2, bca.1.1), bca.1.2))).symm
    rw [h1, Fintype.sum_equiv e
      (fun bca => J.p ((bca.2, bca.1.1), bca.1.2)) J.p (fun _ => rfl)]
    exact J.sum_one

/-- Mutual information of an independent product distribution `prodProbDist D₁ D₂` is `0`. -/
theorem mutualInfo2_prodProbDist {α β : Type*} [Fintype α] [Fintype β]
    (D₁ : ProbDist α) (D₂ : ProbDist β) :
    mutualInfo2 (prodProbDist D₁ D₂) = 0 := by
  have h1 : fstMarginal (prodProbDist D₁ D₂) = D₁ := by
    ext a
    simp only [fstMarginal, prodProbDist, ← Finset.mul_sum, D₂.sum_one, mul_one]
  have h2 : sndMarginal (prodProbDist D₁ D₂) = D₂ := by
    ext b
    simp only [sndMarginal, prodProbDist, ← Finset.sum_mul, D₁.sum_one, one_mul]
  unfold mutualInfo2
  rw [h1, h2]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  change D₁.p a * D₂.p b * Real.logb 2 (D₁.p a * D₂.p b / (D₁.p a * D₂.p b)) = 0
  by_cases h : D₁.p a * D₂.p b = 0
  · simp [h]
  · rw [div_self h, Real.logb_one, mul_zero]

/-- **Chain-Rule Independence Inequality:** for independent `(A, B) ∼ prodProbDist D₁ D₂` and
any channel `K : α × β → ProbDist γ`, `I(A; C) + I(B; C) ≤ I((A, B); C)`. -/
theorem mutualInfo2_prodProbDist_ge_add {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ]
    (D₁ : ProbDist α) (D₂ : ProbDist β) (K : α × β → ProbDist γ) :
    let J := jointProbDist (prodProbDist D₁ D₂) K
    mutualInfo2 (marg13 J) + mutualInfo2 (marg23 J) ≤ mutualInfo2 J := by
  intro J
  have hchain : mutualInfo2 J = mutualInfo2 (marg13 J) + condMutualInfo2 (rotTo231 J) :=
    mutualInfo2_chainRule J
  have hrot : condMutualInfo2 (rotTo231 J) =
      mutualInfo2 (reassocTo213 J) - mutualInfo2 (fstMarginal J) :=
    condMutualInfo2_rotTo231_eq J
  have hind : mutualInfo2 (fstMarginal J) = 0 := by
    rw [show fstMarginal J = prodProbDist D₁ D₂ from fstMarginal_jointProbDist _ _]
    exact mutualInfo2_prodProbDist D₁ D₂
  let J' : ProbDist ((γ × α) × β) :=
    { p := fun cab => J.p ((cab.1.2, cab.2), cab.1.1)
      nonneg := fun cab => J.nonneg _
      sum_one := by
        let e : ((γ × α) × β) ≃ ((α × β) × γ) :=
          { toFun := fun cab => ((cab.1.2, cab.2), cab.1.1)
            invFun := fun abc => ((abc.2, abc.1.1), abc.1.2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        rw [Fintype.sum_equiv e (fun cab => J.p ((cab.1.2, cab.2), cab.1.1)) J.p (fun _ => rfl)]
        exact J.sum_one }
  have hm_reassoc : mutualInfo2 (reassocTo213 J) = mutualInfo2 J' := by
    rw [← mutualInfo2_swap (reassocTo213 J)]
    let e : (α × γ) × β ≃ (γ × α) × β :=
      { toFun := fun acb => ((acb.1.2, acb.1.1), acb.2)
        invFun := fun cab => ((cab.1.2, cab.1.1), cab.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    unfold mutualInfo2
    have hL : ∑ ac : α × γ, ∑ b : β,
        (swapProbDist (reassocTo213 J)).p (ac, b) *
          Real.logb 2 ((swapProbDist (reassocTo213 J)).p (ac, b) /
            ((fstMarginal (swapProbDist (reassocTo213 J))).p ac *
             (sndMarginal (swapProbDist (reassocTo213 J))).p b)) =
        ∑ acb : (α × γ) × β,
          (swapProbDist (reassocTo213 J)).p acb *
            Real.logb 2 ((swapProbDist (reassocTo213 J)).p acb /
              ((fstMarginal (swapProbDist (reassocTo213 J))).p acb.1 *
               (sndMarginal (swapProbDist (reassocTo213 J))).p acb.2)) := by
      symm
      exact Fintype.sum_prod_type _
    have hR : ∑ cab : (γ × α) × β,
        J'.p cab * Real.logb 2 (J'.p cab / ((fstMarginal J').p cab.1 * (sndMarginal J').p cab.2)) =
        ∑ ca : γ × α, ∑ b : β,
          J'.p (ca, b) *
            Real.logb 2 (J'.p (ca, b) / ((fstMarginal J').p ca * (sndMarginal J').p b)) :=
      Fintype.sum_prod_type _
    rw [hL, ← hR]
    refine Fintype.sum_equiv e _ _ fun ⟨⟨a, c⟩, b⟩ => ?_
    have h1 : (swapProbDist (reassocTo213 J)).p ((a, c), b) = J'.p ((c, a), b) := rfl
    have h2 : (fstMarginal (swapProbDist (reassocTo213 J))).p (a, c) =
        (fstMarginal J').p (c, a) := rfl
    have h3 : (sndMarginal (swapProbDist (reassocTo213 J))).p b = (sndMarginal J').p b := by
      unfold sndMarginal swapProbDist reassocTo213
      dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      symm
      exact Fintype.sum_prod_type (fun ca : γ × α => J'.p (ca, b))
    rw [h1, h2, h3]
    rfl
  have hchain' : mutualInfo2 J' = mutualInfo2 (marg13 J') + condMutualInfo2 (rotTo231 J') :=
    mutualInfo2_chainRule J'
  have hm_B : mutualInfo2 (marg13 J') = mutualInfo2 (marg23 J) := by
    rw [← mutualInfo2_swap (marg23 J)]
    unfold mutualInfo2
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    have hfst : (fstMarginal (marg13 J')).p c = (fstMarginal (swapProbDist (marg23 J))).p c := rfl
    have hsnd : (sndMarginal (marg13 J')).p b = (sndMarginal (swapProbDist (marg23 J))).p b := rfl
    have hp : (marg13 J').p (c, b) = (swapProbDist (marg23 J)).p (c, b) := rfl
    rw [hp, hfst, hsnd]
  have hcond_nn : 0 ≤ condMutualInfo2 (rotTo231 J') := condMutualInfo2_nonneg (rotTo231 J')
  linarith

/-- Reindexing by an equivalence preserves `mutualInfo2`. -/
theorem mutualInfo2_mapProbDist_equiv {α α' β : Type*} [Fintype α] [Fintype α'] [Fintype β]
    [DecidableEq α'] [DecidableEq β] (e : α ≃ α') (J : ProbDist (α × β)) :
    mutualInfo2 (mapProbDist (fun ab => (e ab.1, ab.2)) J) = mutualInfo2 J := by
  let f : (α × β) → (α' × β) := fun ab => (e ab.1, ab.2)
  have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) h.2
  have hp : ∀ a : α, ∀ b : β, (mapProbDist f J).p (e a, b) = J.p (a, b) := fun a b => by
    unfold mapProbDist
    dsimp only
    rw [Finset.sum_eq_single (a, b)]
    · simp [f]
    · intro ab _ hne
      have hne' : f ab ≠ (e a, b) := fun h => hne (hf_inj h)
      simp [hne']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hfst : ∀ a : α, (fstMarginal (mapProbDist f J)).p (e a) = (fstMarginal J).p a := fun a => by
    unfold fstMarginal
    exact Finset.sum_congr rfl fun b _ => hp a b
  have hsnd : ∀ b : β, (sndMarginal (mapProbDist f J)).p b = (sndMarginal J).p b := fun b => by
    unfold sndMarginal
    dsimp only
    rw [← Fintype.sum_equiv e (fun a => J.p (a, b))
      (fun a' => (mapProbDist f J).p (a', b)) (fun a => (hp a b).symm)]
  unfold mutualInfo2
  rw [← Fintype.sum_equiv e
    (fun a : α => ∑ b : β, J.p (a, b) *
      Real.logb 2 (J.p (a, b) / ((fstMarginal J).p a * (sndMarginal J).p b)))
    (fun a' : α' => ∑ b : β, (mapProbDist f J).p (a', b) *
      Real.logb 2 ((mapProbDist f J).p (a', b) /
        ((fstMarginal (mapProbDist f J)).p a' * (sndMarginal (mapProbDist f J)).p b)))]
  intro a
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hp a b, hfst a, hsnd b]

/-- Marginal joint distribution of `(X_j, Y)` when `X ∼ prodSeqProbDist α n Ds` and `Y ∼ K X`. -/
noncomputable def coordJoint {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α] {n : Nat}
    (Ds : Fin n → ProbDist α) (K : (Fin n → α) → ProbDist γ) (j : Fin n) :
    ProbDist (α × γ) where
  p ac := ∑ x : Fin n → α,
    if x j = ac.1 then (prodSeqProbDist α n Ds).p x * (K x).p ac.2 else 0
  nonneg ac := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact mul_nonneg ((prodSeqProbDist α n Ds).nonneg x) ((K x).nonneg ac.2)
    · exact le_rfl
  sum_one := by
    classical
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ c : γ, ∑ a : α, ∑ x : Fin n → α,
        (if x j = a then (prodSeqProbDist α n Ds).p x * (K x).p c else 0) =
        ∑ x : Fin n → α, (prodSeqProbDist α n Ds).p x * (K x).p c := by
      intro c
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Finset.sum_ite_eq']
    simp_rw [hinner]
    rw [Finset.sum_comm]
    calc ∑ x : Fin n → α, ∑ c : γ, (prodSeqProbDist α n Ds).p x * (K x).p c
        = ∑ x : Fin n → α, (prodSeqProbDist α n Ds).p x * ∑ c : γ, (K x).p c :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : Fin n → α, (prodSeqProbDist α n Ds).p x :=
          Finset.sum_congr rfl fun x _ => by rw [(K x).sum_one, mul_one]
      _ = 1 := (prodSeqProbDist α n Ds).sum_one

/-- **Direct-Sum Independence Bound:** for independent `X ∼ prodSeqProbDist α n Ds` and any
channel `K : (Fin n → α) → ProbDist γ`, `∑ j : Fin n, I(X_j; Y) ≤ I(X; Y)`. -/
theorem mutualInfo2_prodSeq_ge_sum {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [Nonempty α] [Nonempty γ]
    (n : Nat) (Ds : Fin n → ProbDist α) (K : (Fin n → α) → ProbDist γ) :
    ∑ j : Fin n, mutualInfo2 (coordJoint Ds K j) ≤
      mutualInfo2 (jointProbDist (prodSeqProbDist α n Ds) K) := by
  classical
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact mutualInfo2_nonneg _
  | succ n ih =>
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
        rw [← mutualInfo2_mapProbDist_equiv e (jointProbDist (prodSeqProbDist α (n + 1) Ds) K)]
        congr 1; ext ⟨⟨a, t⟩, c⟩
        dsimp only [J', K', D₀, Dtail, mapProbDist, jointProbDist, prodProbDist]
        rw [Finset.sum_eq_single (e.symm (a, t), c)]
        · have he : (e (e.symm (a, t)), c) = ((a, t), c) := by simp
          simp only [he, ↓reduceIte, e, Fin.cases_zero, prodSeqProbDist]; rfl
        · intro ⟨x, c'⟩ _ hne
          have hne' : (e x, c') ≠ ((a, t), c) := fun h => hne (Prod.ext
            ((e.left_inv x).symm.trans (congrArg e.symm (Prod.mk.injEq _ _ _ _ |>.mp h |>.1)))
            ((Prod.mk.injEq _ _ _ _ |>.mp h).2))
          simp [hne']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have hsplit := mutualInfo2_prodProbDist_ge_add D₀ Dtail K'
      have hm0 : marg13 J' = coordJoint Ds K 0 := by
        ext ⟨a, c⟩; unfold marg13 coordJoint J' jointProbDist prodProbDist K' D₀ Dtail; dsimp only
        rw [Fintype.sum_equiv e (fun x => if x 0 = a then (prodSeqProbDist α (n + 1) Ds).p x * (K x).p c else 0)
          (fun p => if p.1 = a then (Ds 0).p p.1 * (prodSeqProbDist α n (fun i => Ds i.succ)).p p.2 *
            (K (e.symm p)).p c else 0) (fun x => by rw [show (e x).1 = x 0 from rfl, e.symm_apply_apply x]; rfl),
          Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp
        · intro a' _ hne; exact Finset.sum_eq_zero fun t _ => by simp [hne]
        · intro ha; exact False.elim (ha (Finset.mem_univ _))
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
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hcoord_succ : ∀ i : Fin n, coordJoint (fun j => Ds j.succ) K_tail i = coordJoint Ds K i.succ := fun i => by
        ext ⟨a, c⟩; unfold coordJoint K_tail K'; dsimp only
        rw [Fintype.sum_equiv e (fun x => if x i.succ = a then (prodSeqProbDist α (n + 1) Ds).p x * (K x).p c else 0)
          (fun p => if p.2 i = a then (Ds 0).p p.1 * (prodSeqProbDist α n (fun j => Ds j.succ)).p p.2 *
            (K (e.symm p)).p c else 0) (fun x => by rw [show (e x).2 i = x i.succ from rfl, e.symm_apply_apply x]; rfl),
          Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : t i = a
        · simp only [ht, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        · simp [ht]
      have hih := ih (fun i => Ds i.succ) K_tail
      rw [← hm_tail] at hih; rw [Fin.sum_univ_succ]
      have hsum_succ : ∑ i : Fin n, mutualInfo2 (coordJoint Ds K i.succ) =
          ∑ i : Fin n, mutualInfo2 (coordJoint (fun j => Ds j.succ) K_tail i) :=
        Finset.sum_congr rfl fun i _ => by rw [hcoord_succ i]
      rw [hsum_succ, hJ_eq, ← hm0]; linarith

end CarrierAndBase2Info

/-! ## Section 2: Hellinger Distance, `[BJKS04]` `Props 3–6`, & Rectangular Protocols -/

section HellingerAndBJKS04

/-- Squared Hellinger distance `h²(P, Q) = (1 / 2) ∑ ω, (√(P ω) - √(Q ω))²`. -/
noncomputable def hellingerSq {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ ω : Ω, (Real.sqrt (P.p ω) - Real.sqrt (Q.p ω)) ^ 2

/-- Hellinger distance `h(P, Q) = √(h²(P, Q))`. -/
noncomputable def hellinger {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ :=
  Real.sqrt (hellingerSq P Q)

/-- Squared Hellinger distance is nonnegative. -/
theorem hellingerSq_nonneg {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    0 ≤ hellingerSq P Q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Squared Hellinger distance is symmetric. -/
theorem hellingerSq_symm {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    hellingerSq P Q = hellingerSq Q P := by
  unfold hellingerSq
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [sub_sq, sub_sq]
  ring

/-- Squared Hellinger identity `h²(P, Q) = 1 - ∑ ω, √(P ω * Q ω)`. -/
theorem hellingerSq_eq_one_sub {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    hellingerSq P Q = 1 - ∑ ω : Ω, Real.sqrt (P.p ω * Q.p ω) := by
  unfold hellingerSq
  have hterm : ∀ ω : Ω, (Real.sqrt (P.p ω) - Real.sqrt (Q.p ω)) ^ 2 =
      P.p ω + Q.p ω - 2 * Real.sqrt (P.p ω * Q.p ω) := fun ω => by
    rw [sub_sq, Real.sq_sqrt (P.nonneg ω), Real.sq_sqrt (Q.nonneg ω),
      Real.sqrt_mul (P.nonneg ω)]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, P.sum_one, Q.sum_one,
    ← Finset.mul_sum]
  ring

/-- Squared Hellinger distance is at most `1`. -/
theorem hellingerSq_le_one {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    hellingerSq P Q ≤ 1 := by
  rw [hellingerSq_eq_one_sub]
  have hnn : 0 ≤ ∑ ω : Ω, Real.sqrt (P.p ω * Q.p ω) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  linarith

/-- `(hellinger P Q) ^ 2 = hellingerSq P Q`. -/
theorem hellinger_sq {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    hellinger P Q ^ 2 = hellingerSq P Q :=
  Real.sq_sqrt (hellingerSq_nonneg P Q)

/-- Hellinger distance is symmetric. -/
theorem hellinger_symm {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    hellinger P Q = hellinger Q P := by
  unfold hellinger
  rw [hellingerSq_symm]

/-- Bridge to `DruckerStatisticalConcealingCore.hellinger_le_kl`: `2 * h²(P, Q) ≤ kl P.p Q.p`. -/
theorem two_mul_hellingerSq_le_druckerKL {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω)
    (hpq : ∀ ω, 0 < P.p ω → 0 < Q.p ω) :
    2 * hellingerSq P Q ≤ PNP.DruckerStatisticalConcealingCore.kl P.p Q.p := by
  rw [show 2 * hellingerSq P Q = ∑ ω : Ω, (Real.sqrt (P.p ω) - Real.sqrt (Q.p ω)) ^ 2 by
    unfold hellingerSq; ring]
  exact PNP.DruckerStatisticalConcealingCore.hellinger_le_kl
    (probDist_toIsDist P) (probDist_toIsDist Q) hpq

/-- Bridge to `DruckerStatisticalConcealingCore.tv_sq_le_hellinger`:
`tvDist P Q ^ 2 ≤ 2 * h²(P, Q)`. -/
theorem tvDist_sq_le_two_mul_hellingerSq {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    tvDist P Q ^ 2 ≤ 2 * hellingerSq P Q := by
  have htv : tvDist P Q = PNP.DruckerStatisticalConcealingCore.tv P.p Q.p := rfl
  rw [htv, show 2 * hellingerSq P Q = ∑ ω : Ω, (Real.sqrt (P.p ω) - Real.sqrt (Q.p ω)) ^ 2 by
    unfold hellingerSq; ring]
  exact PNP.DruckerStatisticalConcealingCore.tv_sq_le_hellinger
    (probDist_toIsDist P) (probDist_toIsDist Q)

/-- **Data-Processing Inequality for Hellinger Distance:** pushing two distributions through the
same stochastic channel `K` cannot increase `hellingerSq`. -/
theorem hellingerSq_bindProbDist_le {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (P Q : ProbDist Ω) (K : Ω → ProbDist Ω') :
    hellingerSq (bindProbDist P K) (bindProbDist Q K) ≤ hellingerSq P Q := by
  rw [hellingerSq_eq_one_sub, hellingerSq_eq_one_sub]
  have hterm : ∀ b : Ω', ∑ ω : Ω, Real.sqrt (P.p ω * Q.p ω) * (K ω).p b ≤
      Real.sqrt ((bindProbDist P K).p b * (bindProbDist Q K).p b) := fun b => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
      (fun ω => Real.sqrt (P.p ω * (K ω).p b))
      (fun ω => Real.sqrt (Q.p ω * (K ω).p b))
    have hL : ∑ ω : Ω, Real.sqrt (P.p ω * (K ω).p b) * Real.sqrt (Q.p ω * (K ω).p b) =
        ∑ ω : Ω, Real.sqrt (P.p ω * Q.p ω) * (K ω).p b := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Real.sqrt_mul (mul_nonneg (P.nonneg ω) ((K ω).nonneg b))]
      rw [show P.p ω * (K ω).p b * (Q.p ω * (K ω).p b) =
          (P.p ω * Q.p ω) * ((K ω).p b) ^ 2 by ring]
      rw [Real.sqrt_mul (mul_nonneg (P.nonneg ω) (Q.nonneg ω)),
        Real.sqrt_sq ((K ω).nonneg b)]
    have hR1 : ∑ ω : Ω, Real.sqrt (P.p ω * (K ω).p b) ^ 2 = (bindProbDist P K).p b := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      exact Real.sq_sqrt (mul_nonneg (P.nonneg ω) ((K ω).nonneg b))
    have hR2 : ∑ ω : Ω, Real.sqrt (Q.p ω * (K ω).p b) ^ 2 = (bindProbDist Q K).p b := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      exact Real.sq_sqrt (mul_nonneg (Q.nonneg ω) ((K ω).nonneg b))
    rw [hL, hR1, hR2] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm b
  have hswap : ∑ b : Ω', ∑ ω : Ω, Real.sqrt (P.p ω * Q.p ω) * (K ω).p b =
      ∑ ω : Ω, Real.sqrt (P.p ω * Q.p ω) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum, (K ω).sum_one, mul_one]
  linarith

/-- Symmetry of binary Shannon entropy `h_2(1 - p) = h_2(p)`. -/
theorem binaryEntropy_symm (p : ℝ) :
    PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy (1 - p) =
      PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy p := by
  unfold PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy
  rw [show 1 - (1 - p) = p by ring, add_comm]

/-- Elementary derivative inequality `h_2(p) ≤ 2 √(p(1-p))` for all `p ∈ [0, 1]`
(key analytic step of `[BJKS04]` Lemma 6.5 / `Proposition 3` in base `2`). -/
theorem binaryEntropy_le_two_mul_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy p ≤ 2 * Real.sqrt (p * (1 - p)) := by
  have hmain : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy x ≤
        2 * Real.sqrt (x * (1 - x)) := by
    intro x hx0 hx_half
    rcases hx0.eq_or_lt with rfl | hx_pos
    · simp [PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy]
    rcases hx_half.eq_or_lt with rfl | hx_lt
    · unfold PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy
      have h1 : (0 : ℝ) < 1 / 2 := by norm_num
      have h2 : (0 : ℝ) < 1 - (1 / 2 : ℝ) := by norm_num
      simp only [h1, h2, ↓reduceIte]
      have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hlog,
        show (1 / 2 : ℝ) * (1 / 2) = (1 / 2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
      norm_num
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hln2_lt1 : Real.log 2 < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    let φ : ℝ → ℝ := fun t =>
      -t * Real.log t - (1 - t) * Real.log (1 - t) - 2 * Real.log 2 * Real.sqrt (t * (1 - t))
    let φ' : ℝ → ℝ := fun t =>
      Real.log (1 - t) - Real.log t - Real.log 2 * (1 - 2 * t) / Real.sqrt (t * (1 - t))
    let φ'' : ℝ → ℝ := fun t =>
      (Real.log 2 - 2 * Real.sqrt (t * (1 - t))) / (2 * Real.sqrt (t * (1 - t)) ^ 3)
    have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht => by
      have ht0 : t ≠ 0 := ht.1.ne'
      have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
      have hprod_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
      have hd1 : HasDerivAt (fun y : ℝ => -y * Real.log y) (-Real.log t - 1) t := by
        have h := (hasDerivAt_id' t).neg.mul (Real.hasDerivAt_log ht0)
        convert h using 1
        simp only [Pi.neg_apply]
        field_simp [ht0]
        ring
      have hd2 : HasDerivAt (fun y : ℝ => -(1 - y) * Real.log (1 - y))
          (Real.log (1 - t) + 1) t := by
        have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - t)) t :=
          hsub.log ht1
        have hmul := (hsub.neg).mul hlog
        convert hmul using 1
        simp only [Pi.neg_apply]
        field_simp [ht1]
      have hd3 : HasDerivAt (fun y : ℝ => 2 * Real.log 2 * Real.sqrt (y * (1 - y)))
          (Real.log 2 * (1 - 2 * t) / Real.sqrt (t * (1 - t))) t := by
        have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        have hquad : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * t) t := by
          convert (hasDerivAt_id' t).mul hsub using 1
          ring
        have hsqrt := hquad.sqrt hprod_pos.ne'
        convert hsqrt.const_mul (2 * Real.log 2) using 1
        ring
      convert (hd1.add hd2).sub hd3 using 1
      · funext y; dsimp only [φ]; simp only [Pi.sub_apply, Pi.add_apply]; ring
      · dsimp only [φ']; ring
    have hφ'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht => by
      have ht0 : t ≠ 0 := ht.1.ne'
      have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
      have hprod_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
      have hsqrt_pos : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr hprod_pos
      have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - t)) t := by
        have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        exact hsub.log ht1
      have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
      have hd3 : HasDerivAt (fun y : ℝ => Real.log 2 * (1 - 2 * y) / Real.sqrt (y * (1 - y)))
          (-(Real.log 2 / (2 * Real.sqrt (t * (1 - t)) ^ 3))) t := by
        have hnum : HasDerivAt (fun y : ℝ => Real.log 2 * (1 - 2 * y)) (-2 * Real.log 2) t := by
          have hlin : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) t := by
            convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_sub (1 : ℝ) using 1
            ring
          convert hlin.const_mul (Real.log 2) using 1
          ring
        have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        have hquad : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * t) t := by
          convert (hasDerivAt_id' t).mul hsub using 1
          ring
        have hden := hquad.sqrt hprod_pos.ne'
        have hdiv := hnum.div hden hsqrt_pos.ne'
        convert hdiv using 1
        have hsq : Real.sqrt (t * (1 - t)) ^ 2 = t * (1 - t) := Real.sq_sqrt hprod_pos.le
        have hcalc : ∀ s : ℝ, s ≠ 0 → s ^ 2 = t * (1 - t) →
            -(Real.log 2 / (2 * s ^ 3)) =
              (-2 * Real.log 2 * s -
                Real.log 2 * (1 - 2 * t) * ((1 - 2 * t) / (2 * s))) / s ^ 2 := by
          intro s hs hs2
          have hnum_eq : -2 * Real.log 2 * s -
              Real.log 2 * (1 - 2 * t) * ((1 - 2 * t) / (2 * s)) =
              -(Real.log 2 * (4 * s ^ 2 + (1 - 2 * t) ^ 2)) / (2 * s) := by
            field_simp [hs]
            ring
          rw [hnum_eq, hs2, show 4 * (t * (1 - t)) + (1 - 2 * t) ^ 2 = 1 by ring, ← hs2]
          field_simp [hs]
        exact hcalc (Real.sqrt (t * (1 - t))) hsqrt_pos.ne' hsq
      convert (hd1.sub hd2).sub hd3 using 1
      dsimp only [φ'']
      have hsq3 : Real.sqrt (t * (1 - t)) ^ 3 =
          (t * (1 - t)) * Real.sqrt (t * (1 - t)) := by
        rw [pow_succ, Real.sq_sqrt hprod_pos.le]
      have h12 : -1 / (1 - t) - t⁻¹ =
          -(2 * Real.sqrt (t * (1 - t))) / (2 * Real.sqrt (t * (1 - t)) ^ 3) := by
        rw [hsq3]
        have h1 : -1 / (1 - t) - t⁻¹ = -1 / (t * (1 - t)) := by
          field_simp [ht0, ht1]; ring
        rw [h1]
        field_simp [hsqrt_pos.ne', hprod_pos.ne']
      rw [h12]
      ring
    let L := Real.log 2
    have hLsq_lt : L ^ 2 < 1 := by nlinarith
    let c : ℝ := (1 - Real.sqrt (1 - L ^ 2)) / 2
    have hc_prod : c * (1 - c) = L ^ 2 / 4 := by
      dsimp only [c]
      have hsq : Real.sqrt (1 - L ^ 2) ^ 2 = 1 - L ^ 2 := Real.sq_sqrt (by linarith)
      nlinarith
    have hc_pos : 0 < c := by
      dsimp only [c]
      have hlt : Real.sqrt (1 - L ^ 2) < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]
        nlinarith
      linarith
    have hc_lt_half : c < 1 / 2 := by
      dsimp only [c]
      have hpos : 0 < Real.sqrt (1 - L ^ 2) := Real.sqrt_pos.mpr (by linarith)
      linarith
    have hφc_le : ∀ t ∈ Set.Icc c (1 / 2), φ t ≤ 0 := by
      have hanti : AntitoneOn φ' (Set.Icc c (1 / 2)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc c (1 / 2)) ?_ ?_ ?_
        · intro t ht
          have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hc_pos ht.1, by linarith [ht.2]⟩
          exact (hφ'_deriv t hmem).continuousAt.continuousWithinAt
        · intro t ht
          have hm : t ∈ Set.Icc c (1 / 2) := interior_subset ht
          have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hc_pos hm.1, by linarith [hm.2]⟩
          exact (hφ'_deriv t hmem).differentiableAt.differentiableWithinAt
        · intro t ht
          have hm : t ∈ Set.Icc c (1 / 2) := interior_subset ht
          have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hc_pos hm.1, by linarith [hm.2]⟩
          rw [(hφ'_deriv t hmem).deriv]
          dsimp only [φ'']
          have hsqrt_pos : 0 < Real.sqrt (t * (1 - t)) :=
            Real.sqrt_pos.mpr (mul_pos hmem.1 (sub_pos.mpr hmem.2))
          have hprod_ge : c * (1 - c) ≤ t * (1 - t) := by
            have hd : t * (1 - t) - c * (1 - c) = (t - c) * (1 - t - c) := by ring
            have h1 : 0 ≤ t - c := sub_nonneg.mpr hm.1
            have h2 : 0 ≤ 1 - t - c := by linarith [hm.2, hc_lt_half]
            linarith [mul_nonneg h1 h2]
          have h2sqrt : L ≤ 2 * Real.sqrt (t * (1 - t)) := by
            rw [show L = Real.sqrt (L ^ 2) from (Real.sqrt_sq hln2_pos.le).symm]
            calc Real.sqrt (L ^ 2) = Real.sqrt (4 * (c * (1 - c))) := by rw [hc_prod]; ring_nf
              _ = 2 * Real.sqrt (c * (1 - c)) := by
                  rw [Real.sqrt_mul (by norm_num),
                    show Real.sqrt 4 = 2 from by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
              _ ≤ 2 * Real.sqrt (t * (1 - t)) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_ge) (by norm_num)
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2sqrt) (by positivity)
      have hhalf_zero : φ' (1 / 2) = 0 := by
        dsimp only [φ']; norm_num
      have hderiv_nn : ∀ t ∈ Set.Icc c (1 / 2), 0 ≤ φ' t := fun t ht => by
        rw [← hhalf_zero]
        exact hanti ht ⟨hc_lt_half.le, le_rfl⟩ ht.2
      have hmono : MonotoneOn φ (Set.Icc c (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc c (1 / 2)) ?_ ?_ ?_
        · intro t ht
          have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hc_pos ht.1, by linarith [ht.2]⟩
          exact (hφ_deriv t hmem).continuousAt.continuousWithinAt
        · intro t ht
          have hm : t ∈ Set.Icc c (1 / 2) := interior_subset ht
          have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hc_pos hm.1, by linarith [hm.2]⟩
          exact (hφ_deriv t hmem).differentiableAt.differentiableWithinAt
        · intro t ht
          have hm : t ∈ Set.Icc c (1 / 2) := interior_subset ht
          have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hc_pos hm.1, by linarith [hm.2]⟩
          rw [(hφ_deriv t hmem).deriv]
          exact hderiv_nn t hm
      have hφhalf : φ (1 / 2) = 0 := by
        dsimp only [φ]
        have h4 : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by ring
        rw [h4, Real.sqrt_sq (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
          show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
        ring
      intro t ht
      rw [← hφhalf]
      exact hmono ht ⟨hc_lt_half.le, le_rfl⟩ ht.2
    have hφx_le : φ x ≤ 0 := by
      by_cases hxc : c ≤ x
      · exact hφc_le x ⟨hxc, hx_lt.le⟩
      · have hx_lt_c : x < c := lt_of_not_ge hxc
        by_contra hpos
        push Not at hpos
        let m := min (φ x) 1
        have hm_pos : 0 < m := lt_min hpos zero_lt_one
        have hm_le : m ≤ φ x := min_le_left _ _
        let ε := min (x / 2) ((m / 4) ^ 2)
        have hε_pos : 0 < ε := lt_min (by linarith) (sq_pos_of_pos (by linarith))
        have hε_lt_x : ε < x := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hε_half : ε < 1 / 2 := lt_trans hε_lt_x hx_lt
        have hε_bound : φ ε ≤ 3 * Real.sqrt ε := by
          have h1 : -ε * Real.log ε ≤ 2 * Real.sqrt ε := by
            have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
            have hlog : -Real.log ε = 2 * Real.log (1 / Real.sqrt ε) := by
              rw [one_div, Real.log_inv, Real.log_sqrt hε_pos.le]; ring
            have hlin : Real.log (1 / Real.sqrt ε) ≤ 1 / Real.sqrt ε := by
              linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hs)]
            calc -ε * Real.log ε = ε * (-Real.log ε) := by ring
              _ = 2 * ε * Real.log (1 / Real.sqrt ε) := by rw [hlog]; ring
              _ ≤ 2 * ε * (1 / Real.sqrt ε) := mul_le_mul_of_nonneg_left hlin (by positivity)
              _ = 2 * Real.sqrt ε := by
                  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
                  field_simp [hs.ne']; exact hsq.symm
          have h2 : -(1 - ε) * Real.log (1 - ε) ≤ ε := by
            have h1e : 0 < 1 - ε := by linarith
            have hlog : -Real.log (1 - ε) = Real.log (1 / (1 - ε)) := by rw [one_div, Real.log_inv]
            have hlin : Real.log (1 / (1 - ε)) ≤ 1 / (1 - ε) - 1 :=
              Real.log_le_sub_one_of_pos (one_div_pos.mpr h1e)
            calc -(1 - ε) * Real.log (1 - ε) = (1 - ε) * (-Real.log (1 - ε)) := by ring
              _ = (1 - ε) * Real.log (1 / (1 - ε)) := by rw [hlog]
              _ ≤ (1 - ε) * (1 / (1 - ε) - 1) := mul_le_mul_of_nonneg_left hlin h1e.le
              _ = ε := by field_simp [h1e.ne']; ring
          have h3 : ε ≤ Real.sqrt ε := by
            have hε1 : ε ≤ 1 := by linarith
            nlinarith [Real.sq_sqrt hε_pos.le, Real.sqrt_nonneg ε]
          dsimp only [φ]
          have h4 : 0 ≤ 2 * Real.log 2 * Real.sqrt (ε * (1 - ε)) := by positivity
          linarith
        have hsqrtε_le : Real.sqrt ε ≤ m / 4 := by
          have hle : ε ≤ (m / 4) ^ 2 := min_le_right _ _
          exact Real.sqrt_le_iff.mpr ⟨by linarith, hle⟩
        have hφε_lt : φ ε < φ x := by linarith
        have hφc0 : φ c ≤ 0 := hφc_le c ⟨le_rfl, hc_lt_half.le⟩
        have hmvt1 := exists_hasDerivAt_eq_slope φ φ' hε_lt_x
          (fun t ht =>
            have hm : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε_pos ht.1, by linarith [ht.2]⟩
            (hφ_deriv t hm).continuousAt.continuousWithinAt)
          (fun t ht => hφ_deriv t ⟨lt_trans hε_pos ht.1, by linarith [ht.2]⟩)
        rcases hmvt1 with ⟨y, ⟨hy1, hy2⟩, hy_slope⟩
        have hmvt2 := exists_hasDerivAt_eq_slope φ φ' hx_lt_c
          (fun t ht =>
            have hm : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hx_pos ht.1, by linarith [ht.2]⟩
            (hφ_deriv t hm).continuousAt.continuousWithinAt)
          (fun t ht => hφ_deriv t ⟨lt_trans hx_pos ht.1, by linarith [ht.2]⟩)
        rcases hmvt2 with ⟨z, ⟨hz1, hz2⟩, hz_slope⟩
        have hy_pos : 0 < φ' y := by
          rw [hy_slope]
          exact div_pos (sub_pos.mpr hφε_lt) (sub_pos.mpr hε_lt_x)
        have hz_neg : φ' z < 0 := by
          rw [hz_slope]
          exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx_lt_c)
        have hmono' : MonotoneOn φ' (Set.Icc ε c) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc ε c) ?_ ?_ ?_
          · intro t ht
            have hm : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε_pos ht.1, by linarith [ht.2]⟩
            exact (hφ'_deriv t hm).continuousAt.continuousWithinAt
          · intro t ht
            have hm : t ∈ Set.Icc ε c := interior_subset ht
            have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε_pos hm.1, by linarith [hm.2]⟩
            exact (hφ'_deriv t hmem).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hε_pos ht.1, by linarith [ht.2]⟩
            rw [(hφ'_deriv t hmem).deriv]
            dsimp only [φ'']
            have hsqrt_pos : 0 < Real.sqrt (t * (1 - t)) :=
              Real.sqrt_pos.mpr (mul_pos hmem.1 (sub_pos.mpr hmem.2))
            have hprod_le : t * (1 - t) ≤ c * (1 - c) := by
              have hd : c * (1 - c) - t * (1 - t) = (c - t) * (1 - t - c) := by ring
              have h1 : 0 ≤ c - t := by linarith [ht.2]
              have h2 : 0 ≤ 1 - t - c := by linarith [ht.2, hc_lt_half]
              linarith [mul_nonneg h1 h2]
            have h2sqrt : 2 * Real.sqrt (t * (1 - t)) ≤ L := by
              rw [show L = Real.sqrt (L ^ 2) from (Real.sqrt_sq hln2_pos.le).symm]
              calc 2 * Real.sqrt (t * (1 - t)) ≤ 2 * Real.sqrt (c * (1 - c)) :=
                    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_le) (by norm_num)
                _ = Real.sqrt (4 * (c * (1 - c))) := by
                    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (c * (1 - c)),
                      show Real.sqrt 4 = 2 from by
                        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
                _ = Real.sqrt (L ^ 2) := by rw [hc_prod]; ring_nf
            exact div_nonneg (sub_nonneg.mpr h2sqrt) (by positivity)
        have hy_mem : y ∈ Set.Icc ε c := ⟨hy1.le, (lt_trans hy2 hx_lt_c).le⟩
        have hz_mem : z ∈ Set.Icc ε c := ⟨(lt_trans hε_lt_x hz1).le, hz2.le⟩
        have hcmp := hmono' hy_mem hz_mem (lt_trans hy2 hz1).le
        linarith
    have hbin_eq : PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy x -
        2 * Real.sqrt (x * (1 - x)) = φ x / Real.log 2 := by
      unfold PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy
      simp only [hx_pos, ↓reduceIte, sub_pos.mpr (by linarith : x < 1)]
      dsimp only [φ, Real.logb]
      field_simp [hln2_pos.ne']
      ring
    have hdiv_le : φ x / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hφx_le hln2_pos.le
    linarith
  by_cases hp_half : p ≤ 1 / 2
  · exact hmain p hp0 hp_half
  · rw [← binaryEntropy_symm p, show p * (1 - p) = (1 - p) * (1 - (1 - p)) by ring]
    exact hmain (1 - p) (by linarith) (by linarith)

/-- Joint law `(Z, X_Z)` where `Z ∼ Unif(Bool)` and `X_Z | (Z = b) ∼ if b then P₁ else P₀`. -/
noncomputable def binaryMixtureJoint {Ω : Type*} [Fintype Ω] (P₀ P₁ : ProbDist Ω) :
    ProbDist (Bool × Ω) where
  p bω := (1 / 2 : ℝ) * (if bω.1 then P₁.p bω.2 else P₀.p bω.2)
  nonneg bω := mul_nonneg (by norm_num) (by cases bω.1 <;> [exact P₀.nonneg _; exact P₁.nonneg _])
  sum_one := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, P₁.sum_one, P₀.sum_one]
    norm_num

/-- **`Prop 3`** (`[BJKS04]` Lemma 6.5, `TR23-084` Proposition 3): for `Z ∼ Unif(Bool)` and
`X_Z ∼ P_Z`, base-2 mutual information satisfies `h²(P₀, P₁) ≤ I(Z; X_Z)`. -/
theorem prop3_hellinger_le_mutualInfo2 {Ω : Type*} [Fintype Ω] (P₀ P₁ : ProbDist Ω) :
    hellingerSq P₀ P₁ ≤ mutualInfo2 (binaryMixtureJoint P₀ P₁) := by
  let J := binaryMixtureJoint P₀ P₁
  have hfst : ∀ b : Bool, (fstMarginal J).p b = 1 / 2 := fun b => by
    unfold fstMarginal J binaryMixtureJoint; dsimp only; rw [← Finset.mul_sum]
    cases b <;> simp [P₀.sum_one, P₁.sum_one]
  have hsnd : ∀ ω : Ω, (sndMarginal J).p ω = (P₀.p ω + P₁.p ω) / 2 := fun ω => by
    unfold sndMarginal J binaryMixtureJoint; dsimp only; rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]; ring
  have he1 : entropy2 (fstMarginal J) = 1 := by
    unfold entropy2; rw [Fintype.sum_bool, hfst true, hfst false]
    rw [show Real.logb 2 (1 / 2 : ℝ) = -1 from by rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]]
    ring
  have hcond : condEntropy2 J = ∑ ω : Ω, ((P₀.p ω + P₁.p ω) / 2) *
      PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy (P₀.p ω / (P₀.p ω + P₁.p ω)) := by
    unfold condEntropy2; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Fintype.sum_bool, hsnd ω]; dsimp only [J, binaryMixtureJoint]
    simp only [↓reduceIte, Bool.false_eq_true]
    rcases (add_nonneg (P₀.nonneg ω) (P₁.nonneg ω)).eq_or_lt with hsum0 | hsum_pos
    · have h0 : P₀.p ω = 0 := by linarith [P₀.nonneg ω, P₁.nonneg ω]
      have h1 : P₁.p ω = 0 := by linarith [P₀.nonneg ω, P₁.nonneg ω]
      simp [h0, h1]
    · have hp1 : 1 - P₀.p ω / (P₀.p ω + P₁.p ω) = P₁.p ω / (P₀.p ω + P₁.p ω) := by field_simp [hsum_pos.ne']; ring
      have hr0 : (1 / 2 : ℝ) * P₀.p ω / ((P₀.p ω + P₁.p ω) / 2) = P₀.p ω / (P₀.p ω + P₁.p ω) := by
        field_simp [hsum_pos.ne']
      have hr1 : (1 / 2 : ℝ) * P₁.p ω / ((P₀.p ω + P₁.p ω) / 2) = P₁.p ω / (P₀.p ω + P₁.p ω) := by
        field_simp [hsum_pos.ne']
      rw [hr0, hr1]; unfold PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy; rw [hp1]
      have hc_side : ∀ {x : ℝ}, 0 ≤ x → -(1 / 2 * x * Real.logb 2 (x / (P₀.p ω + P₁.p ω))) =
          ((P₀.p ω + P₁.p ω) / 2) * (if 0 < x / (P₀.p ω + P₁.p ω)
            then -(x / (P₀.p ω + P₁.p ω)) * Real.logb 2 (x / (P₀.p ω + P₁.p ω)) else 0) := fun {x} hx => by
        rcases hx.eq_or_lt with rfl | hpos
        · simp
        · have hd : 0 < x / (P₀.p ω + P₁.p ω) := div_pos hpos hsum_pos
          simp only [hd, ↓reduceIte]; field_simp [hsum_pos.ne']
      rw [hc_side (P₀.nonneg ω), hc_side (P₁.nonneg ω), ← mul_add]; ring
  have hsum_le : ∑ ω : Ω, ((P₀.p ω + P₁.p ω) / 2) *
      PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy (P₀.p ω / (P₀.p ω + P₁.p ω)) ≤
      ∑ ω : Ω, Real.sqrt (P₀.p ω * P₁.p ω) := by
    refine Finset.sum_le_sum fun ω _ => ?_
    rcases (add_nonneg (P₀.nonneg ω) (P₁.nonneg ω)).eq_or_lt with hsum0 | hsum_pos
    · have h0 : P₀.p ω = 0 := by linarith [P₀.nonneg ω, P₁.nonneg ω]
      have h1 : P₁.p ω = 0 := by linarith [P₀.nonneg ω, P₁.nonneg ω]
      simp [h0, h1]
    · have hbin := binaryEntropy_le_two_mul_sqrt (div_nonneg (P₀.nonneg ω) hsum_pos.le)
        ((div_le_one hsum_pos).mpr (by linarith [P₁.nonneg ω]))
      rw [show 1 - P₀.p ω / (P₀.p ω + P₁.p ω) = P₁.p ω / (P₀.p ω + P₁.p ω) by
        field_simp [hsum_pos.ne']; ring] at hbin
      have hmul := mul_le_mul_of_nonneg_left hbin (by positivity : 0 ≤ (P₀.p ω + P₁.p ω) / 2)
      have hrhs : (P₀.p ω + P₁.p ω) / 2 *
          (2 * Real.sqrt (P₀.p ω / (P₀.p ω + P₁.p ω) * (P₁.p ω / (P₀.p ω + P₁.p ω)))) =
          Real.sqrt (P₀.p ω * P₁.p ω) := by
        rw [show P₀.p ω / (P₀.p ω + P₁.p ω) * (P₁.p ω / (P₀.p ω + P₁.p ω)) =
            (P₀.p ω * P₁.p ω) / (P₀.p ω + P₁.p ω) ^ 2 by field_simp [hsum_pos.ne'],
          Real.sqrt_div (mul_nonneg (P₀.nonneg ω) (P₁.nonneg ω)), Real.sqrt_sq hsum_pos.le]
        field_simp [hsum_pos.ne']
      linarith
  rw [mutualInfo2_eq_entropy2_sub_condEntropy2 J, he1, hcond, hellingerSq_eq_one_sub]; linarith

/-- **`Prop 4`** (`[BJKS04]` Lemma 6.2, `TR23-084` Proposition 4): if an event `E` holds with
probability `≥ 1 - δ₀` under `P` and `≤ δ₁` under `Q`, then `1 - √(2(δ₀ + δ₁)) ≤ h²(P, Q)`. -/
theorem prop4_hellinger_ge_of_distinguish {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω)
    (E : Ω → Prop) [DecidablePred E] {δ₀ δ₁ : ℝ} (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁)
    (hP : 1 - δ₀ ≤ probEvent P E) (hQ : probEvent Q E ≤ δ₁) :
    1 - Real.sqrt (2 * (δ₀ + δ₁)) ≤ hellingerSq P Q := by
  classical
  let sE : Finset Ω := Finset.univ.filter E
  let sEc : Finset Ω := Finset.univ.filter (fun ω => ¬ E ω)
  have hdisj : Disjoint sE sEc := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hun : sE ∪ sEc = Finset.univ := by
    ext ω; simp only [sE, sEc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hPE : probEvent P E = ∑ ω ∈ sE, P.p ω := by unfold probEvent; rw [← Finset.sum_filter]
  have hQE : probEvent Q E = ∑ ω ∈ sE, Q.p ω := by unfold probEvent; rw [← Finset.sum_filter]
  have hPEc : ∑ ω ∈ sEc, P.p ω ≤ δ₀ := by
    have hadd : (∑ ω ∈ sE, P.p ω) + (∑ ω ∈ sEc, P.p ω) = 1 := by
      rw [← Finset.sum_union hdisj, hun, P.sum_one]
    linarith
  have hQEc : ∑ ω ∈ sEc, Q.p ω ≤ 1 :=
    le_trans (Finset.sum_le_univ_sum_of_nonneg fun ω => Q.nonneg ω) Q.sum_one.le
  have hPE_le1 : ∑ ω ∈ sE, P.p ω ≤ 1 :=
    le_trans (Finset.sum_le_univ_sum_of_nonneg fun ω => P.nonneg ω) P.sum_one.le
  have hcs_sub : ∀ u : Finset Ω, (∑ ω ∈ u, Real.sqrt (P.p ω * Q.p ω)) ^ 2 ≤
      (∑ ω ∈ u, P.p ω) * ∑ ω ∈ u, Q.p ω := fun u => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq u (fun ω => Real.sqrt (P.p ω)) (fun ω => Real.sqrt (Q.p ω))
    have hL : ∑ ω ∈ u, Real.sqrt (P.p ω) * Real.sqrt (Q.p ω) = ∑ ω ∈ u, Real.sqrt (P.p ω * Q.p ω) :=
      Finset.sum_congr rfl fun ω _ => (Real.sqrt_mul (P.nonneg ω) (Q.p ω)).symm
    have hR1 : ∑ ω ∈ u, Real.sqrt (P.p ω) ^ 2 = ∑ ω ∈ u, P.p ω :=
      Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (P.nonneg ω)
    have hR2 : ∑ ω ∈ u, Real.sqrt (Q.p ω) ^ 2 = ∑ ω ∈ u, Q.p ω :=
      Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (Q.nonneg ω)
    rwa [hL, hR1, hR2] at hcs
  have hcsE : ∑ ω ∈ sE, Real.sqrt (P.p ω * Q.p ω) ≤ Real.sqrt δ₁ :=
    Real.le_sqrt_of_sq_le (le_trans (hcs_sub sE) (le_trans (mul_le_mul hPE_le1 (by linarith)
      (Finset.sum_nonneg fun ω _ => Q.nonneg ω) zero_le_one) (one_mul δ₁).le))
  have hcsEc : ∑ ω ∈ sEc, Real.sqrt (P.p ω * Q.p ω) ≤ Real.sqrt δ₀ :=
    Real.le_sqrt_of_sq_le (le_trans (hcs_sub sEc) (le_trans (mul_le_mul hPEc hQEc
      (Finset.sum_nonneg fun ω _ => Q.nonneg ω) hδ₀) (mul_one δ₀).le))
  have hsqrt_sum : Real.sqrt δ₀ + Real.sqrt δ₁ ≤ Real.sqrt (2 * (δ₀ + δ₁)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : 0 ≤ (Real.sqrt δ₀ - Real.sqrt δ₁) ^ 2 := sq_nonneg _
    have hsq0 := Real.sq_sqrt hδ₀; have hsq1 := Real.sq_sqrt hδ₁; nlinarith
  have htot : ∑ ω : Ω, Real.sqrt (P.p ω * Q.p ω) =
      (∑ ω ∈ sE, Real.sqrt (P.p ω * Q.p ω)) + ∑ ω ∈ sEc, Real.sqrt (P.p ω * Q.p ω) := by
    rw [← hun, Finset.sum_union hdisj]
  rw [hellingerSq_eq_one_sub]; linarith

/-- Randomized-output version of **`Prop 4`**: if `out : Ω → ProbDist Bool` distinguishes `P`
and `Q` (`Pr[out(P) = b] ≥ 1 - δ₀` and `Pr[out(Q) = b] ≤ δ₁`), then
`1 - √(2(δ₀ + δ₁)) ≤ h²(P, Q)`. -/
theorem prop4_hellinger_ge_of_out {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω)
    (out : Ω → ProbDist Bool) (b : Bool) {δ₀ δ₁ : ℝ} (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁)
    (hP : 1 - δ₀ ≤ probEvent (bindProbDist P out) (fun z => z = b))
    (hQ : probEvent (bindProbDist Q out) (fun z => z = b) ≤ δ₁) :
    1 - Real.sqrt (2 * (δ₀ + δ₁)) ≤ hellingerSq P Q := by
  have h1 := prop4_hellinger_ge_of_distinguish (bindProbDist P out) (bindProbDist Q out)
    (fun z => z = b) hδ₀ hδ₁ hP hQ
  exact le_trans h1 (hellingerSq_bindProbDist_le P Q out)

/-- **`k`-Party Fixed-Length Private-Coin Blackboard Protocol (`PrivCoinProtocol`):**
`k` players hold private inputs of type `α` and independent private coins `PrivCoin i`
distributed according to `coinDist i`, writing a fixed `C`-bit transcript on the shared
blackboard where bit `t : Fin C` is owned and computed by player `owner t : Fin k`. -/
structure PrivCoinProtocol (k : Nat) (α : Type*) where
  -- Fixed transcript length in bits.
  C : Nat
  -- Private coin domain for each player `i : Fin k`.
  PrivCoin : Fin k → Type
  -- Fintype witness for each player's private coin space.
  [privCoinFintype : ∀ i, Fintype (PrivCoin i)]
  -- Nonemptiness witness for each player's private coin space.
  [privCoinNonempty : ∀ i, Nonempty (PrivCoin i)]
  -- Independent private coin distribution for each player `i : Fin k`.
  coinDist : ∀ i, ProbDist (PrivCoin i)
  -- Player owning blackboard bit `t : Fin C`.
  owner : Fin C → Fin k
  -- Next-bit transition depending only on the owning player's input, private coin, and prefix.
  step : (t : Fin C) → α → PrivCoin (owner t) → (Fin t → Bool) → Bool

attribute [instance] PrivCoinProtocol.privCoinFintype PrivCoinProtocol.privCoinNonempty

/-- Prefix transcript generated in rounds `0, ..., m - 1` (`m ≤ prot.C`) on input `x` and
private coins `r`. -/
def PrivCoinProtocol.evalPrefix {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x : Fin k → α) (r : ∀ i, prot.PrivCoin i) : (m : Nat) → m ≤ prot.C → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
      let prev := prot.evalPrefix x r m (Nat.le_of_succ_le hm)
      let nextBit := prot.step ⟨m, hm⟩ (x (prot.owner ⟨m, hm⟩)) (r (prot.owner ⟨m, hm⟩)) prev
      Fin.snoc prev nextBit

/-- Full `C`-bit transcript `prot(x, r) : Fin prot.C → Bool`. -/
def PrivCoinProtocol.evalRun {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x : Fin k → α) (r : ∀ i, prot.PrivCoin i) : Fin prot.C → Bool :=
  prot.evalPrefix x r prot.C le_rfl

/-- Transcript distribution `prot_x : ProbDist (Fin prot.C → Bool)` induced by independent private
coins `piProbDist prot.coinDist`. -/
noncomputable def PrivCoinProtocol.transcriptDist {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x : Fin k → α) : ProbDist (Fin prot.C → Bool) :=
  mapProbDist (prot.evalRun x) (piProbDist prot.PrivCoin prot.coinDist)

/-- Local rectangular consistency predicate: player `i` holding input `a` and coin `r_i` agrees
with every bit owned by player `i` in candidate transcript `τ`. -/
def PrivCoinProtocol.agrees {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (i : Fin k) (a : α) (r_i : prot.PrivCoin i) (τ : Fin prot.C → Bool) : Prop :=
  ∀ t : Fin prot.C, (h : prot.owner t = i) →
    τ t = prot.step t a (h ▸ r_i) (fun j => τ ⟨j.1, j.2.trans t.isLt⟩)

-- Prefix equivalence characterization for `evalPrefix`.
private theorem evalPrefix_eq_iff {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x : Fin k → α) (r : ∀ i, prot.PrivCoin i) (τ : Fin prot.C → Bool) :
    ∀ (m : Nat) (hm : m ≤ prot.C),
      prot.evalPrefix x r m hm = (fun j : Fin m => τ ⟨j.1, lt_of_lt_of_le j.2 hm⟩) ↔
        ∀ t : Fin prot.C, t.1 < m →
          τ t = prot.step t (x (prot.owner t)) (r (prot.owner t))
            (fun j => τ ⟨j.1, j.2.trans t.isLt⟩)
  | 0, _ => by
      constructor
      · intro _ t ht; exact absurd ht (Nat.not_lt_zero t.1)
      · intro _; funext j; exact Fin.elim0 j
  | m + 1, hm => by
      have ih := evalPrefix_eq_iff prot x r τ m (Nat.le_of_succ_le hm)
      constructor
      · intro heq t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | hlast
        · have hprev : prot.evalPrefix x r m (Nat.le_of_succ_le hm) =
              fun j : Fin m => τ ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ := by
            funext j
            have hj := congrFun heq j.castSucc
            dsimp only [PrivCoinProtocol.evalPrefix] at hj
            simpa [Fin.snoc_castSucc] using hj
          exact ih.mp hprev t hlt
        · have ht_eq : t = ⟨m, hm⟩ := Fin.ext hlast
          subst ht_eq
          have hlast_val := congrFun heq (Fin.last m)
          dsimp only [PrivCoinProtocol.evalPrefix] at hlast_val
          rw [Fin.snoc_last] at hlast_val
          have hprev : prot.evalPrefix x r m (Nat.le_of_succ_le hm) =
              fun j : Fin m => τ ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ := by
            funext j
            have hj := congrFun heq j.castSucc
            dsimp only [PrivCoinProtocol.evalPrefix] at hj
            simpa [Fin.snoc_castSucc] using hj
          rw [hprev] at hlast_val
          exact hlast_val.symm
      · intro hall
        have hprev : prot.evalPrefix x r m (Nat.le_of_succ_le hm) =
            fun j : Fin m => τ ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ :=
          ih.mpr fun t hlt => hall t (Nat.lt_succ_of_lt hlt)
        funext j
        induction j using Fin.lastCases with
        | cast j =>
            dsimp only [PrivCoinProtocol.evalPrefix]
            rw [Fin.snoc_castSucc, hprev]
            rfl
        | last =>
            dsimp only [PrivCoinProtocol.evalPrefix]
            rw [Fin.snoc_last, hprev]
            exact (hall ⟨m, hm⟩ (Nat.lt_succ_self m)).symm

/-- Global transcript match `evalRun x r = τ` is equivalent to every party agreeing locally. -/
theorem PrivCoinProtocol.evalRun_eq_iff {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x : Fin k → α) (r : ∀ i, prot.PrivCoin i) (τ : Fin prot.C → Bool) :
    prot.evalRun x r = τ ↔ ∀ i : Fin k, prot.agrees i (x i) (r i) τ := by
  have h := (evalPrefix_eq_iff prot x r τ prot.C le_rfl)
  have heq : (fun j : Fin prot.C => τ ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩) = τ := by
    funext ⟨j, hj⟩; rfl
  rw [heq] at h
  change prot.evalRun x r = τ ↔ _ at h
  rw [h]
  constructor
  · intro hall i t hown; subst hown; exact hall t t.isLt
  · intro hparties t _; exact hparties (prot.owner t) t rfl

/-- Local rectangular acceptance probability `q_i(a, τ)` of party `i` on input `a` and
transcript `τ`. -/
noncomputable def PrivCoinProtocol.partyProb {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (i : Fin k) (a : α) (τ : Fin prot.C → Bool) : ℝ := by
  classical
  exact probEvent (prot.coinDist i) (fun r_i => prot.agrees i a r_i τ)

/-- Local party acceptance probability `q_i(a, τ)` is nonnegative. -/
theorem PrivCoinProtocol.partyProb_nonneg {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (i : Fin k) (a : α) (τ : Fin prot.C → Bool) : 0 ≤ prot.partyProb i a τ := by
  classical
  change 0 ≤ @probEvent (prot.PrivCoin i) _ (prot.coinDist i) (fun r_i => prot.agrees i a r_i τ) _
  exact probEvent_nonneg _ _

/-- **Rectangular Factorization (`privCoinProtocol_rect`):** for every `k`-party private-coin
protocol `prot`, input `x`, and transcript `τ`,
`(prot.transcriptDist x).p τ = ∏ i, q_i(x_i, τ)`. -/
theorem privCoinProtocol_rect {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x : Fin k → α) (τ : Fin prot.C → Bool) :
    (prot.transcriptDist x).p τ = ∏ i : Fin k, prot.partyProb i (x i) τ := by
  classical
  unfold PrivCoinProtocol.transcriptDist mapProbDist piProbDist PrivCoinProtocol.partyProb probEvent
  dsimp only
  have hterm : ∀ r : (∀ i, prot.PrivCoin i),
      (if prot.evalRun x r = τ then ∏ i : Fin k, (prot.coinDist i).p (r i) else 0) =
        ∏ i : Fin k, (if prot.agrees i (x i) (r i) τ then (prot.coinDist i).p (r i) else 0) := by
    intro r
    by_cases hrun : prot.evalRun x r = τ
    · have hall := (prot.evalRun_eq_iff x r τ).mp hrun
      simp only [hrun, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [hall i]
    · have hnot : ¬ ∀ i : Fin k, prot.agrees i (x i) (r i) τ :=
        fun hall => hrun ((prot.evalRun_eq_iff x r τ).mpr hall)
      push Not at hnot
      rcases hnot with ⟨i₀, hi₀⟩
      simp only [hrun, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hterm]
  rw [Fintype.prod_sum
    (fun i r_i => if prot.agrees i (x i) r_i τ then (prot.coinDist i).p r_i else 0)]

/-- **`Prop 5`** (`[BJKS04]` Lemma 6.3, `TR23-084` Proposition 5 — Cut-and-Paste): if `(x', y')` is
obtained from `(x, y)` by swapping coordinates on an arbitrary subset of players, then
`h(prot_x, prot_y) = h(prot_{x'}, prot_{y'})` (and squared Hellinger equality). -/
theorem prop5_hellinger_cut_and_paste {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x y x' y' : Fin k → α)
    (hcut : ∀ i : Fin k, (x' i = x i ∧ y' i = y i) ∨ (x' i = y i ∧ y' i = x i)) :
    hellingerSq (prot.transcriptDist x) (prot.transcriptDist y) =
      hellingerSq (prot.transcriptDist x') (prot.transcriptDist y') ∧
    hellinger (prot.transcriptDist x) (prot.transcriptDist y) =
      hellinger (prot.transcriptDist x') (prot.transcriptDist y') := by
  have hsq : hellingerSq (prot.transcriptDist x) (prot.transcriptDist y) =
      hellingerSq (prot.transcriptDist x') (prot.transcriptDist y') := by
    rw [hellingerSq_eq_one_sub, hellingerSq_eq_one_sub]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [privCoinProtocol_rect, privCoinProtocol_rect,
      privCoinProtocol_rect, privCoinProtocol_rect]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases hcut i with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]
    · rw [hx, hy, mul_comm]
  exact ⟨hsq, by unfold hellinger; rw [hsq]⟩

/-- **`Prop 6`** (`[BJKS04]` Lemma 6.4, `TR23-084` Proposition 6 — Diagonal Cut-and-Paste):
for any subset `s : Finset (Fin k)` and `x'_i = if i ∈ s then x_i else y_i`,
`y'_i = if i ∈ s then y_i else x_i`,
`h²(prot_x, prot_{x'}) + h²(prot_{y'}, prot_y) ≤ 2 h²(prot_x, prot_y)`. -/
theorem prop6_hellinger_diag {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x y : Fin k → α) (s : Finset (Fin k)) :
    let x' : Fin k → α := fun i => if i ∈ s then x i else y i
    let y' : Fin k → α := fun i => if i ∈ s then y i else x i
    hellingerSq (prot.transcriptDist x) (prot.transcriptDist x') +
      hellingerSq (prot.transcriptDist y') (prot.transcriptDist y) ≤
      2 * hellingerSq (prot.transcriptDist x) (prot.transcriptDist y) := by
  intro x' y'
  rw [hellingerSq_eq_one_sub, hellingerSq_eq_one_sub, hellingerSq_eq_one_sub]
  have hpt : ∀ τ : Fin prot.C → Bool,
      2 * Real.sqrt ((prot.transcriptDist x).p τ * (prot.transcriptDist y).p τ) ≤
        Real.sqrt ((prot.transcriptDist x).p τ * (prot.transcriptDist x').p τ) +
        Real.sqrt ((prot.transcriptDist y').p τ * (prot.transcriptDist y).p τ) := fun τ => by
    let A : ℝ := ∏ i ∈ s, Real.sqrt (prot.partyProb i (x i) τ)
    let B : ℝ := ∏ i ∈ s, Real.sqrt (prot.partyProb i (y i) τ)
    let C : ℝ := ∏ i ∈ Finset.univ \ s, Real.sqrt (prot.partyProb i (x i) τ)
    let D : ℝ := ∏ i ∈ Finset.univ \ s, Real.sqrt (prot.partyProb i (y i) τ)
    have hC_nn : 0 ≤ C := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have hD_nn : 0 ≤ D := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have hprod_split : ∀ (u : Finset (Fin k)) (f : Fin k → ℝ), (∀ i ∈ u, 0 ≤ f i) →
        Real.sqrt (∏ i ∈ u, f i) = ∏ i ∈ u, Real.sqrt (f i) := by
      intro u f hf
      induction u using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.sqrt_mul (hf a (Finset.mem_insert_self a t)),
            ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    have hsplit : ∀ f : Fin k → ℝ, (∀ i, 0 ≤ f i) →
        Real.sqrt (∏ i : Fin k, f i) =
          (∏ i ∈ s, Real.sqrt (f i)) * ∏ i ∈ Finset.univ \ s, Real.sqrt (f i) := by
      intro f hf
      have hdisj : Disjoint s (Finset.univ \ s) := disjoint_sdiff_self_right
      have hun : s ∪ (Finset.univ \ s) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ s)
      calc Real.sqrt (∏ i : Fin k, f i)
          = Real.sqrt (∏ i ∈ s ∪ (Finset.univ \ s), f i) := by rw [hun]
        _ = Real.sqrt ((∏ i ∈ s, f i) * ∏ i ∈ Finset.univ \ s, f i) := by
            rw [Finset.prod_union hdisj]
        _ = Real.sqrt (∏ i ∈ s, f i) * Real.sqrt (∏ i ∈ Finset.univ \ s, f i) :=
            Real.sqrt_mul (Finset.prod_nonneg fun i _ => hf i) (∏ i ∈ Finset.univ \ s, f i)
        _ = (∏ i ∈ s, Real.sqrt (f i)) * ∏ i ∈ Finset.univ \ s, Real.sqrt (f i) := by
            rw [hprod_split s f (fun i _ => hf i),
              hprod_split (Finset.univ \ s) f (fun i _ => hf i)]
    have hpx : Real.sqrt ((prot.transcriptDist x).p τ) = A * C := by
      rw [privCoinProtocol_rect]; exact hsplit _ fun i => prot.partyProb_nonneg i (x i) τ
    have hpy : Real.sqrt ((prot.transcriptDist y).p τ) = B * D := by
      rw [privCoinProtocol_rect]; exact hsplit _ fun i => prot.partyProb_nonneg i (y i) τ
    have hpx' : Real.sqrt ((prot.transcriptDist x').p τ) = A * D := by
      rw [privCoinProtocol_rect, hsplit _ fun i => prot.partyProb_nonneg i (x' i) τ]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [x', hi]
      · refine Finset.prod_congr rfl fun i hi => by
          simp [x', (Finset.mem_sdiff.mp hi).2]
    have hpy' : Real.sqrt ((prot.transcriptDist y').p τ) = B * C := by
      rw [privCoinProtocol_rect, hsplit _ fun i => prot.partyProb_nonneg i (y' i) τ]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [y', hi]
      · refine Finset.prod_congr rfl fun i hi => by
          simp [y', (Finset.mem_sdiff.mp hi).2]
    rw [Real.sqrt_mul ((prot.transcriptDist x).nonneg τ),
      Real.sqrt_mul ((prot.transcriptDist x).nonneg τ),
      Real.sqrt_mul ((prot.transcriptDist y').nonneg τ),
      hpx, hpy, hpx', hpy']
    have hineq : 0 ≤ (A - B) ^ 2 * (C * D) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hC_nn hD_nn)
    linarith
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) => hpt τ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

end HellingerAndBJKS04

/-! ## Section 3: Unit `Missing-Element` Problem (`ME_k`) & `Proposition 7` -/

section UnitMissingElement

-- A `Fin m → α` table with `m = 0` is a `Subsingleton`.
private theorem pi_fin_zero_subsingleton {m : Nat} {α : Type*} (hm : m = 0) :
    Subsingleton (Fin m → α) :=
  ⟨fun _ _ => funext fun i => False.elim (Nat.not_lt_zero i.1 (by have := i.isLt; omega))⟩

/-- Any distribution on a `Subsingleton` domain assigns mass `1` to every element. -/
theorem probDist_subsingleton_p_eq_one {Ω : Type*} [Fintype Ω] [Subsingleton Ω]
    (D : ProbDist Ω) (ω : Ω) : D.p ω = 1 := by
  calc D.p ω = ∑ ω' : Ω, D.p ω' :=
        (Finset.sum_eq_single ω (fun ω' _ hne => absurd (Subsingleton.elim ω' ω) hne)
          (fun h => absurd (Finset.mem_univ _) h)).symm
    _ = 1 := D.sum_one

/-- Complementary events under any `ProbDist` have probabilities summing to `1`. -/
theorem probEvent_add_compl {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E : Ω → Prop)
    [DecidablePred E] :
    probEvent D E + probEvent D (fun ω => ¬ E ω) = 1 := by
  unfold probEvent
  rw [← Finset.sum_add_distrib]
  calc ∑ ω : Ω, ((if E ω then D.p ω else 0) + if ¬ E ω then D.p ω else 0)
      = ∑ ω : Ω, D.p ω := Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    _ = 1 := D.sum_one

/-- Point mass of pushforward `mapProbDist e D` along an equivalence `e : α ≃ β`. -/
theorem mapProbDist_equiv_p {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (D : ProbDist α) (b : β) : (mapProbDist e D).p b = D.p (e.symm b) := by
  unfold mapProbDist; dsimp only
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ hne
    have hne' : e a ≠ b := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
    simp [hne']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Pushing `unifProbDist α` along an equivalence yields `unifProbDist β`. -/
theorem mapProbDist_unif_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α] [Nonempty β] (e : α ≃ β) :
    mapProbDist e (unifProbDist α) = unifProbDist β := by
  ext b; rw [mapProbDist_equiv_p]; simp [unifProbDist, Fintype.card_congr e]

/-- Associativity of `bindProbDist`. -/
theorem bindProbDist_assoc {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (D : ProbDist α) (K₁ : α → ProbDist β) (K₂ : β → ProbDist γ) :
    bindProbDist (bindProbDist D K₁) K₂ =
      bindProbDist D (fun a => bindProbDist (K₁ a) K₂) := by
  ext c; unfold bindProbDist; dsimp only
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Expected weight of `g` under a pushforward distribution `mapProbDist f D`. -/
theorem sum_mapProbDist_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (D : ProbDist α) (g : β → ℝ) :
    ∑ b : β, (mapProbDist f D).p b * g b = ∑ a : α, D.p a * g (f a) := by
  unfold mapProbDist; dsimp only
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp

/-- Kleisli composition with a pushforward distribution `mapProbDist f D`. -/
theorem bindProbDist_mapProbDist {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (f : α → β) (D : ProbDist α) (K : β → ProbDist γ) :
    bindProbDist (mapProbDist f D) K = bindProbDist D (fun a => K (f a)) := by
  ext c; exact sum_mapProbDist_mul f D (fun b => (K b).p c)

/-- Binding over a `Subsingleton` domain evaluates `K` at any element `a`. -/
theorem bindProbDist_subsingleton {α β : Type*} [Fintype α] [Fintype β]
    [Subsingleton α] (D : ProbDist α) (K : α → ProbDist β) (a : α) :
    bindProbDist D K = K a := by
  ext b; unfold bindProbDist; dsimp only
  rw [Finset.sum_eq_single a]
  · rw [probDist_subsingleton_p_eq_one D a, one_mul]
  · intro a' _ hne; exact absurd (Subsingleton.elim a' a) hne
  · intro hm; exact absurd (Finset.mem_univ _) hm

-- Boolean specialization `probEvent D (· ≠ false) = D.p true`.
private theorem probEvent_bool_ne_false (D : ProbDist Bool) :
    probEvent D (fun b => b ≠ false) = D.p true := by
  unfold probEvent; rw [Fintype.sum_bool]; simp

-- Boolean specialization `probEvent D (· ≠ true) = D.p false`.
private theorem probEvent_bool_ne_true (D : ProbDist Bool) :
    probEvent D (fun b => b ≠ true) = D.p false := by
  unfold probEvent; rw [Fintype.sum_bool]; simp

/-- Product of two uniform distributions equals the uniform product distribution. -/
theorem prodProbDist_unif {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    prodProbDist (unifProbDist α) (unifProbDist β) = unifProbDist (α × β) := by
  ext ⟨a, b⟩
  simp only [prodProbDist, unifProbDist, Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]

/-- `probEvent` under a pushforward distribution `mapProbDist f D`. -/
theorem probEvent_mapProbDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (D : ProbDist α) (E : β → Prop) [DecidablePred E] :
    probEvent (mapProbDist f D) E = probEvent D (fun a => E (f a)) := by
  unfold probEvent
  calc ∑ b : β, (if E b then (mapProbDist f D).p b else 0)
      = ∑ b : β, (mapProbDist f D).p b * (if E b then 1 else 0) :=
          Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    _ = ∑ a : α, D.p a * (if E (f a) then 1 else 0) := sum_mapProbDist_mul f D _
    _ = ∑ a : α, (if E (f a) then D.p a else 0) :=
          Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

/-- Point-mass product characterization of `prodSeqProbDist`. -/
theorem prodSeqProbDist_p_eq {α : Type*} [Fintype α] :
    ∀ (m : Nat) (Ds : Fin m → ProbDist α) (f : Fin m → α),
      (prodSeqProbDist α m Ds).p f = ∏ ℓ : Fin m, (Ds ℓ).p (f ℓ)
  | 0, Ds, f => by
      have : Subsingleton (Fin 0 → α) := pi_fin_zero_subsingleton (m := 0) (α := α) rfl
      rw [probDist_subsingleton_p_eq_one, Finset.univ_eq_empty, Finset.prod_empty]
  | m + 1, Ds, f => by
      change (Ds 0).p (f 0) *
        (prodSeqProbDist α m (fun i => Ds i.succ)).p (fun i => f i.succ) = _
      rw [prodSeqProbDist_p_eq m _ _, Fin.prod_univ_succ]

/-- `prodSeqProbDist α n (fun _ => D)` equals `iidProbDist α n D`. -/
theorem prodSeqProbDist_const_eq_iid {α : Type*} [Fintype α] (D : ProbDist α) :
    ∀ n : Nat, prodSeqProbDist α n (fun _ => D) = iidProbDist α n D
  | 0 => by ext f; rfl
  | n + 1 => by
      have ih := prodSeqProbDist_const_eq_iid D n
      ext f
      change D.p (f 0) * (prodSeqProbDist α n (fun _ => D)).p (fun i => f i.succ) =
        D.p (f 0) * (iidProbDist α n D).p (fun i => f i.succ)
      rw [ih]

/-- `k`-party private-coin protocol equipped with a randomized Boolean output rule `out`. -/
structure PrivProtocolWithOut (k : Nat) (α : Type*) where
  -- Underlying fixed-length private-coin blackboard protocol.
  prot : PrivCoinProtocol k α
  -- Randomized final output map applied to the `C`-bit blackboard transcript.
  out : (Fin prot.C → Bool) → ProbDist Bool

/-- Final Boolean output distribution of `P` on deterministic input `x : Fin k → α`. -/
noncomputable def PrivProtocolWithOut.evalOutDist {k : Nat} {α : Type*}
    (P : PrivProtocolWithOut k α) (x : Fin k → α) : ProbDist Bool :=
  bindProbDist (P.prot.transcriptDist x) P.out

/-- Canonical all-zero `ME_k` input `0^k : Fin k → Bool`. -/
def meZeroInput (k : Nat) : Fin k → Bool := fun _ => false

/-- Canonical all-one `ME_k` input `1^k : Fin k → Bool`. -/
def meOneInput (k : Nat) : Fin k → Bool := fun _ => true

/-- Error probability `δ₀(P)` of a unit `ME_k` protocol conditioned on `B = 0` (`X = 0^k`). -/
noncomputable def meUnitErr₀ {k : Nat} (P : PrivProtocolWithOut k Bool) : ℝ :=
  probEvent (P.evalOutDist (meZeroInput k)) (fun b => b ≠ false)

/-- Error probability `δ₁(P)` of a unit `ME_k` protocol conditioned on `B = 1`
(`X ∼ Unif(Fin k → Bool)`). -/
noncomputable def meUnitErr₁ {k : Nat} (P : PrivProtocolWithOut k Bool) : ℝ :=
  probEvent (bindProbDist (unifProbDist (Fin k → Bool)) P.evalOutDist) (fun b => b ≠ true)

/-- Overall balanced error probability `δ(P) = (δ₀(P) + δ₁(P)) / 2` for `ME_k`. -/
noncomputable def meUnitErr {k : Nat} (P : PrivProtocolWithOut k Bool) : ℝ :=
  (meUnitErr₀ P + meUnitErr₁ P) / 2

/-- `0 ≤ meUnitErr₀ P`. -/
theorem meUnitErr₀_nonneg {k : Nat} (P : PrivProtocolWithOut k Bool) : 0 ≤ meUnitErr₀ P :=
  probEvent_nonneg _ _

/-- `0 ≤ meUnitErr₁ P`. -/
theorem meUnitErr₁_nonneg {k : Nat} (P : PrivProtocolWithOut k Bool) : 0 ≤ meUnitErr₁ P :=
  probEvent_nonneg _ _

/-- `meUnitErr₀ P ≤ 1`. -/
theorem meUnitErr₀_le_one {k : Nat} (P : PrivProtocolWithOut k Bool) : meUnitErr₀ P ≤ 1 :=
  probEvent_le_one _ _

/-- `meUnitErr₁ P ≤ 1`. -/
theorem meUnitErr₁_le_one {k : Nat} (P : PrivProtocolWithOut k Bool) : meUnitErr₁ P ≤ 1 :=
  probEvent_le_one _ _

-- Pairing bijection `(Fin k → Bool) ≃ (Fin (k - 1) → Bool) × Bool` separating `{x, x̄}`.
private def mePairEquiv (k : Nat) (hk : 1 ≤ k) :
    (Fin k → Bool) ≃ (Fin (k - 1) → Bool) × Bool where
  toFun x := (fun i => Bool.xor (x ⟨i.1 + 1, by omega⟩) (x ⟨0, hk⟩), x ⟨0, hk⟩)
  invFun p i := if h : i.1 = 0 then p.2 else Bool.xor (p.1 ⟨i.1 - 1, by omega⟩) p.2
  left_inv x := by
    funext i
    by_cases h : i.1 = 0
    · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext h.symm)
    · have h1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr h
      have hi : (⟨i.1 - 1 + 1, by have := i.isLt; omega⟩ : Fin k) = i :=
        Fin.ext (Nat.sub_add_cancel h1)
      simp only [h, ↓reduceDIte, hi]
      cases x i <;> cases x ⟨0, hk⟩ <;> rfl
  right_inv p := by
    rcases p with ⟨w, z⟩
    refine Prod.ext (funext fun i => ?_) (by simp)
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    cases w i <;> cases z <;> rfl

-- Under `mePairEquiv`, flipping `z` complements every coordinate of `x`.
private theorem mePairEquiv_symm_true {k : Nat} (hk : 1 ≤ k)
    (w : Fin (k - 1) → Bool) (i : Fin k) :
    (mePairEquiv k hk).symm (w, true) i = !((mePairEquiv k hk).symm (w, false) i) := by
  by_cases h : i.1 = 0
  · simp [mePairEquiv, h]
  · simp only [mePairEquiv, Equiv.coe_fn_symm_mk, h, ↓reduceDIte]
    cases w ⟨i.1 - 1, by omega⟩ <;> rfl

/-- **`Prop 7`** (Dinur `TR23-084` Proposition 7 — Information Lower Bound for `ME_k`):
for `2 ≤ k` and every private-coin protocol `P` for `ME_k`,
`(1/2)(1 - 2√(δ(P) + 1/(2^{k+1} - 2))) ≤ I(X; P(X) | B = 1)`,
and hence `(1/2)(1 - 2√(δ(P) + 1/6)) ≤ I(X; P(X) | B = 1)`. -/
theorem prop7_me_unit_info_lb {k : Nat} (hk : 2 ≤ k) (P : PrivProtocolWithOut k Bool) :
    (1 / 2 : ℝ) * (1 - 2 * Real.sqrt (meUnitErr P + 1 / ((2 : ℝ) ^ (k + 1) - 2))) ≤
      mutualInfo2 (jointProbDist (unifProbDist (Fin k → Bool)) P.prot.transcriptDist) ∧
    (1 / 2 : ℝ) * (1 - 2 * Real.sqrt (meUnitErr P + 1 / 6)) ≤
      mutualInfo2 (jointProbDist (unifProbDist (Fin k → Bool)) P.prot.transcriptDist) := by
  have hk1 : 1 ≤ k := by omega
  let e := mePairEquiv k hk1
  let W := Fin (k - 1) → Bool
  let J := jointProbDist (unifProbDist (Fin k → Bool)) P.prot.transcriptDist
  let JW := jointProbDist (prodProbDist (unifProbDist W) (unifProbDist Bool))
    (fun wz => P.prot.transcriptDist (e.symm wz))
  have hJ_eq : mutualInfo2 J = mutualInfo2 JW := by
    rw [← mutualInfo2_mapProbDist_equiv e J]; congr 1; ext ⟨wz, τ⟩
    change (mapProbDist (e.prodCongr (Equiv.refl _)) J).p (wz, τ) = JW.p (wz, τ)
    rw [mapProbDist_equiv_p (e.prodCongr (Equiv.refl _))]
    have huf : (unifProbDist (Fin k → Bool)).p (e.symm wz) =
        (prodProbDist (unifProbDist W) (unifProbDist Bool)).p wz := by
      simp only [prodProbDist, unifProbDist, W, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 by rw [← pow_succ]; congr 1; omega]; ring
    simp only [J, JW, jointProbDist, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.refl_symm, Equiv.refl_apply, huf]
  have hchain := mutualInfo2_chainRule JW
  have hinfo_ge_cond : condMutualInfo2 (rotTo231 JW) ≤ mutualInfo2 J := by
    rw [hJ_eq, hchain]; linarith [mutualInfo2_nonneg (marg13 JW)]
  have hcond_ge_h01 :
      hellingerSq (P.prot.transcriptDist (meZeroInput k)) (P.prot.transcriptDist (meOneInput k)) ≤
        condMutualInfo2 (rotTo231 JW) := by
    unfold condMutualInfo2
    have hfst : ∀ w : W, (sndMarginal (rotTo231 JW)).p w = (unifProbDist W).p w := fun w => by
      unfold sndMarginal rotTo231 JW jointProbDist prodProbDist unifProbDist; dsimp only
      rw [Fintype.sum_prod_type]
      calc ∑ z : Bool, ∑ τ : Fin P.prot.C → Bool,
              ((Fintype.card W : ℝ)⁻¹ * (Fintype.card Bool : ℝ)⁻¹) * (P.prot.transcriptDist (e.symm (w, z))).p τ
          = ∑ _z : Bool, ((Fintype.card W : ℝ)⁻¹ * (Fintype.card Bool : ℝ)⁻¹) :=
              Finset.sum_congr rfl fun z _ => by
                rw [← Finset.mul_sum, (P.prot.transcriptDist (e.symm (w, z))).sum_one, mul_one]
        _ = (Fintype.card W : ℝ)⁻¹ := by rw [Fintype.sum_bool, Fintype.card_bool]; norm_num; ring
    have hw_term : ∀ w : W,
        hellingerSq (P.prot.transcriptDist (meZeroInput k)) (P.prot.transcriptDist (meOneInput k)) ≤
          mutualInfo2 (condFst (rotTo231 JW) w) := fun w => by
      have hpos : 0 < (sndMarginal (rotTo231 JW)).p w := by rw [hfst w]; unfold unifProbDist; positivity
      have hcond_eq : condFst (rotTo231 JW) w =
          binaryMixtureJoint (P.prot.transcriptDist (e.symm (w, false)))
            (P.prot.transcriptDist (e.symm (w, true))) := by
        ext ⟨z, τ⟩; simp only [condFst, hpos, ↓reduceDIte]; rw [hfst w]
        dsimp only [rotTo231, JW, jointProbDist, prodProbDist, unifProbDist, binaryMixtureJoint]
        have hw0 : (Fintype.card W : ℝ) ≠ 0 := by positivity
        cases z <;> simp [Fintype.card_bool] <;> field_simp [hw0]
      have h3 := prop3_hellinger_le_mutualInfo2
        (P.prot.transcriptDist (e.symm (w, false))) (P.prot.transcriptDist (e.symm (w, true)))
      rw [← hcond_eq] at h3
      have h5 := (prop5_hellinger_cut_and_paste P.prot (meZeroInput k) (meOneInput k)
        (e.symm (w, false)) (e.symm (w, true)) fun i => by
        have hflip := mePairEquiv_symm_true hk1 w i
        cases hb : e.symm (w, false) i
        · left; exact ⟨by simp [meZeroInput, hb], by rw [hflip, hb]; rfl⟩
        · right; exact ⟨by simp [meOneInput, hb], by rw [hflip, hb]; rfl⟩).1
      rwa [← h5] at h3
    calc hellingerSq (P.prot.transcriptDist (meZeroInput k)) (P.prot.transcriptDist (meOneInput k))
        = ∑ w : W, (unifProbDist W).p w *
            hellingerSq (P.prot.transcriptDist (meZeroInput k)) (P.prot.transcriptDist (meOneInput k)) := by
          rw [← Finset.sum_mul, (unifProbDist W).sum_one, one_mul]
      _ ≤ ∑ w : W, (sndMarginal (rotTo231 JW)).p w * mutualInfo2 (condFst (rotTo231 JW) w) :=
          Finset.sum_le_sum fun w _ => by
            rw [hfst w]; exact mul_le_mul_of_nonneg_left (hw_term w) ((unifProbDist W).nonneg w)
  let s_nz : Finset (Fin k → Bool) := Finset.univ.filter (fun x => x ≠ meZeroInput k)
  have hs_ne : s_nz.Nonempty := ⟨meOneInput k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => by
    have h0 := congrFun heq ⟨0, hk1⟩; simp [meOneInput, meZeroInput] at h0⟩⟩
  have hs_card : s_nz.card = 2 ^ k - 1 := by
    have hsplit : s_nz ∪ {meZeroInput k} = Finset.univ := by
      ext x; simp only [s_nz, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]; tauto
    have hadd : s_nz.card + 1 = 2 ^ k := by
      calc s_nz.card + ({meZeroInput k} : Finset _).card = (s_nz ∪ {meZeroInput k}).card :=
            (Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by simp [s_nz]))).symm
        _ = (Finset.univ : Finset (Fin k → Bool)).card := by rw [hsplit]
        _ = 2 ^ k := by simp
    omega
  have hsum_err : ∑ x ∈ s_nz, probEvent (P.evalOutDist x) (fun b => b = false) ≤ (2 : ℝ) ^ k * meUnitErr₁ P := by
    have hdef : meUnitErr₁ P =
        ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → Bool, probEvent (P.evalOutDist x) (fun b => b = false) := by
      unfold meUnitErr₁; rw [probEvent_bindProbDist]; unfold expect unifProbDist; dsimp only
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Finset.mul_sum, show (∑ x : Fin k → Bool, probEvent (P.evalOutDist x) (fun b => b ≠ true)) =
        ∑ x : Fin k → Bool, probEvent (P.evalOutDist x) (fun b => b = false) from
        Finset.sum_congr rfl fun x _ => by rw [probEvent_bool_ne_true]; unfold probEvent; rw [Fintype.sum_bool]; simp]
    calc ∑ x ∈ s_nz, probEvent (P.evalOutDist x) (fun b => b = false)
        ≤ ∑ x : Fin k → Bool, probEvent (P.evalOutDist x) (fun b => b = false) :=
            Finset.sum_le_univ_sum_of_nonneg fun x => probEvent_nonneg _ _
      _ = (2 : ℝ) ^ k * meUnitErr₁ P := by rw [hdef, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hden2k : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
    have hp : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hk)
    linarith
  have hxstar_ex : ∃ xstar ∈ s_nz,
      probEvent (P.evalOutDist xstar) (fun b => b = false) ≤
        meUnitErr₁ P + 1 / ((2 : ℝ) ^ k - 1) := by
    by_contra hnot; push Not at hnot
    have hgt : (s_nz.card : ℝ) * (meUnitErr₁ P + 1 / ((2 : ℝ) ^ k - 1)) <
        ∑ x ∈ s_nz, probEvent (P.evalOutDist x) (fun b => b = false) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hs_ne fun x hx => hnot x hx
    have hc_eq : (s_nz.card : ℝ) = (2 : ℝ) ^ k - 1 := by
      rw [hs_card, Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num))]; norm_num
    have hmul : (2 : ℝ) ^ k * meUnitErr₁ P ≤
        ((2 : ℝ) ^ k - 1) * (meUnitErr₁ P + 1 / ((2 : ℝ) ^ k - 1)) := by
      field_simp [hden2k.ne']; linarith [meUnitErr₁_le_one P]
    rw [hc_eq] at hgt; linarith
  rcases hxstar_ex with ⟨xstar, _, hxstar⟩
  have h0_prob : 1 - meUnitErr₀ P ≤
      probEvent (P.evalOutDist (meZeroInput k)) (fun b => b = false) := by
    have hadd := probEvent_add_compl (P.evalOutDist (meZeroInput k)) (fun b => b = false)
    have hcp : probEvent (P.evalOutDist (meZeroInput k)) (fun b => ¬ (b = false)) =
        meUnitErr₀ P := by unfold meUnitErr₀; simp [probEvent_bool_ne_false, probEvent, Fintype.sum_bool]
    linarith
  have h4 := prop4_hellinger_ge_of_out (P.prot.transcriptDist (meZeroInput k))
    (P.prot.transcriptDist xstar) P.out false
    (meUnitErr₀_nonneg P) (add_nonneg (meUnitErr₁_nonneg P) (by positivity)) h0_prob hxstar
  let s : Finset (Fin k) := Finset.univ.filter (fun i => xstar i = false)
  have hdiag := prop6_hellinger_diag P.prot (meZeroInput k) (meOneInput k) s
  have hxprime : (fun i : Fin k => if i ∈ s then meZeroInput k i else meOneInput k i) = xstar := by
    funext i; by_cases hi : xstar i = false
    · simp [s, hi, meZeroInput]
    · simp [s, hi, Bool.eq_true_of_not_eq_false hi, meOneInput]
  dsimp only at hdiag; rw [hxprime] at hdiag
  have hnn := hellingerSq_nonneg (P.prot.transcriptDist
    (fun i => if i ∈ s then meOneInput k i else meZeroInput k i))
    (P.prot.transcriptDist (meOneInput k))
  have hchain_sq : (1 / 2 : ℝ) * hellingerSq (P.prot.transcriptDist (meZeroInput k))
      (P.prot.transcriptDist xstar) ≤ mutualInfo2 J := by linarith
  have harg : 2 * (meUnitErr₀ P + (meUnitErr₁ P + 1 / ((2 : ℝ) ^ k - 1))) =
      4 * (meUnitErr P + 1 / ((2 : ℝ) ^ (k + 1) - 2)) := by
    unfold meUnitErr; rw [pow_succ]
    field_simp [hden2k.ne', show (2 : ℝ) ^ k * 2 - 2 ≠ 0 by linarith]; ring
  have hrw : Real.sqrt (2 * (meUnitErr₀ P + (meUnitErr₁ P + 1 / ((2 : ℝ) ^ k - 1)))) =
      2 * Real.sqrt (meUnitErr P + 1 / ((2 : ℝ) ^ (k + 1) - 2)) := by
    rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 from by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hmain : (1 / 2 : ℝ) * (1 - 2 * Real.sqrt (meUnitErr P + 1 / ((2 : ℝ) ^ (k + 1) - 2))) ≤
      mutualInfo2 J := by linarith
  have h16 : 1 / ((2 : ℝ) ^ (k + 1) - 2) ≤ 1 / 6 := by
    have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨hmain, by linarith [Real.sqrt_le_sqrt (by linarith :
    meUnitErr P + 1 / ((2 : ℝ) ^ (k + 1) - 2) ≤ meUnitErr P + 1 / 6)]⟩

end UnitMissingElement

/-! ## Section 4: Multi-Dimensional `Missing-Element` (`ME_{k,n}`), `PubCoinProtocol`, & `Props 8–13` -/

section MultiDimMissingElement

/-- Transpose column-major `Fin n → Fin k → Bool` to player-major `Fin k → Fin n → Bool`. -/
def flipCol (k n : Nat) : (Fin n → Fin k → Bool) ≃ (Fin k → Fin n → Bool) where
  toFun col i ℓ := col ℓ i
  invFun row ℓ i := row i ℓ
  left_inv _ := rfl
  right_inv _ := rfl

/-- Column distribution for `ME_{k,n}` under `B = 0` with missing coordinate `j : Fin n`. -/
noncomputable def meColDist0 (k n : Nat) (j : Fin n) : Fin n → ProbDist (Fin k → Bool) :=
  fun ℓ => if ℓ = j then diracProbDist (meZeroInput k) else unifProbDist (Fin k → Bool)

/-- `ME_{k,n}` input distribution under `(B = 0, J = j)`. -/
noncomputable def meMultiDist0 (k n : Nat) (j : Fin n) : ProbDist (Fin k → Fin n → Bool) :=
  mapProbDist (flipCol k n) (prodSeqProbDist (Fin k → Bool) n (meColDist0 k n j))

/-- `ME_{k,n}` input distribution under `B = 1` (`unifProbDist (Fin k → Fin n → Bool)`). -/
noncomputable def meMultiDist1 (k n : Nat) : ProbDist (Fin k → Fin n → Bool) :=
  unifProbDist (Fin k → Fin n → Bool)

/-- Under `B = 1`, `flipCol` maps `prodSeqProbDist (Fin k → Bool) n (fun _ => unif)` to
`meMultiDist1 k n`. -/
theorem mapProbDist_flipCol_unif (k n : Nat) :
    mapProbDist (flipCol k n) (prodSeqProbDist (Fin k → Bool) n (fun _ => unifProbDist (Fin k → Bool))) =
      meMultiDist1 k n := by
  ext row; rw [mapProbDist_equiv_p (flipCol k n), prodSeqProbDist_p_eq]
  simp only [unifProbDist, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Finset.prod_const,
    Finset.card_fin, inv_pow, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, meMultiDist1, mul_comm k n]

/-- Error probability `δ_{0,j}(P)` of a private-coin protocol `P` on `ME_{k,n}` at coordinate `j`. -/
noncomputable def privMultiErr₀ {k n : Nat} (P : PrivProtocolWithOut k (Fin n → Bool))
    (j : Fin n) : ℝ :=
  probEvent (bindProbDist (meMultiDist0 k n j) P.evalOutDist) (fun b => b ≠ false)

/-- Error probability `δ₁(P)` of a private-coin protocol `P` on `ME_{k,n}` under `B = 1`. -/
noncomputable def privMultiErr₁ {k n : Nat} (P : PrivProtocolWithOut k (Fin n → Bool)) : ℝ :=
  probEvent (bindProbDist (meMultiDist1 k n) P.evalOutDist) (fun b => b ≠ true)

/-- Error probability `δ_j(P)` of a private-coin protocol `P` on `ME_{k,n}` at coordinate `j`. -/
noncomputable def privMultiErr {k n : Nat} (P : PrivProtocolWithOut k (Fin n → Bool))
    (j : Fin n) : ℝ :=
  (privMultiErr₀ P j + privMultiErr₁ P) / 2

-- Helper: inserting unit input `y : Fin k → Bool` into column `j` of a padding table `r`.
private def padAtCol {k n : Nat} (j : Fin n) (y : Fin k → Bool)
    (r : Fin k → Fin n → Bool) : Fin k → Fin n → Bool :=
  fun i ℓ => if ℓ = j then y i else r i ℓ

-- Uniform padding over `r : Fin k → Fin n → Bool` (whose column `j` is overwritten by `y`).
private theorem mapProbDist_padAtCol_unif (k n : Nat) (j : Fin n) (y : Fin k → Bool) :
    mapProbDist (padAtCol j y) (unifProbDist (Fin k → Fin n → Bool)) =
      mapProbDist (flipCol k n)
        (prodSeqProbDist (Fin k → Bool) n
          (Function.update (fun _ => unifProbDist (Fin k → Bool)) j (diracProbDist y))) := by
  ext x
  rw [mapProbDist_equiv_p (flipCol k n), prodSeqProbDist_p_eq,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hjv : (Function.update (fun _ => unifProbDist (Fin k → Bool)) j (diracProbDist y) j).p
      ((flipCol k n).symm x j) = if (fun i => x i j) = y then (1 : ℝ) else 0 := by
    simp [Function.update_self, diracProbDist, flipCol, eq_comm]
  have hrest : ∏ ℓ ∈ Finset.univ.erase j,
      (Function.update (fun _ => unifProbDist (Fin k → Bool)) j (diracProbDist y) ℓ).p
        ((flipCol k n).symm x ℓ) = ((2 : ℝ) ^ (k * (n - 1)))⁻¹ := by
    have hc : ∏ ℓ ∈ Finset.univ.erase j,
        (Function.update (fun _ => unifProbDist (Fin k → Bool)) j (diracProbDist y) ℓ).p
          ((flipCol k n).symm x ℓ) = ∏ _ℓ ∈ Finset.univ.erase j, ((2 : ℝ) ^ k : ℝ)⁻¹ :=
      Finset.prod_congr rfl fun ℓ hℓ => by
        simp [Function.update_of_ne (Finset.mem_erase.mp hℓ).1, unifProbDist]
    rw [hc, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin, inv_pow, ← pow_mul]
  rw [hjv, hrest]; unfold mapProbDist unifProbDist; dsimp only
  by_cases hxj : (fun i => x i j) = y
  · simp only [hxj, ↓reduceIte, one_mul]
    let good : Finset (Fin k → Fin n → Bool) :=
      Finset.univ.filter fun r => ∀ i ℓ, ℓ ≠ j → r i ℓ = x i ℓ
    have hpred : ∀ r, padAtCol j y r = x ↔ r ∈ good := fun r =>
      ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun i ℓ hne => by
          simpa [padAtCol, hne] using congrFun (congrFun h i) ℓ⟩,
       fun hr => funext fun i => funext fun ℓ => by
          by_cases hlj : ℓ = j
          · subst hlj; simpa [padAtCol] using (congrFun hxj i).symm
          · simp [padAtCol, hlj, (Finset.mem_filter.mp hr).2 i ℓ hlj]⟩
    have hgood_card : good.card = 2 ^ k := by
      let colEquiv : (Fin k → Bool) ≃ good :=
        { toFun := fun v => ⟨fun i ℓ => if ℓ = j then v i else x i ℓ,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ℓ hne => by simp [hne]⟩⟩
          invFun := fun r i => r.1 i j
          left_inv := fun _ => by funext i; simp
          right_inv := fun r => by
            ext i ℓ; by_cases hlj : ℓ = j
            · subst hlj; simp
            · simp [hlj, (Finset.mem_filter.mp r.2).2 i ℓ hlj] }
      have hc := Fintype.card_congr colEquiv
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] at hc
      exact hc.symm
    have hsum : ∑ r : Fin k → Fin n → Bool,
        (if padAtCol j y r = x then ((Fintype.card (Fin k → Fin n → Bool) : ℝ))⁻¹ else 0) =
        (good.card : ℝ) * ((2 : ℝ) ^ (k * n))⁻¹ := by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun r => padAtCol j y r = x) = good from
        Finset.ext fun r => by simp [Finset.mem_filter, hpred r]]
      simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      rw [mul_comm n k, mul_comm]
    have hpow : (2 : ℝ) ^ (k * n) = (2 : ℝ) ^ k * (2 : ℝ) ^ (k * (n - 1)) := by
      have hn1 : 1 ≤ n := Fin.pos j
      rw [← pow_add, show k + k * (n - 1) = k * n by
        calc k + k * (n - 1) = k * (1 + (n - 1)) := by ring
          _ = k * n := by congr 1; omega]
    rw [hsum, hgood_card, Nat.cast_pow, Nat.cast_ofNat, hpow]
    field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity, show (2 : ℝ) ^ (k * (n - 1)) ≠ 0 by positivity]
  · simp only [hxj, ↓reduceIte, zero_mul]
    exact Finset.sum_eq_zero fun r _ => by
      split_ifs with h
      · exact absurd (funext fun i => by simpa [padAtCol] using (congrFun (congrFun h i) j).symm) hxj
      · rfl

/-- **`Prop 8`** (Dinur `TR23-084` Proposition 8 — Direct-Sum Information Lower Bound for
`ME_{k,n}`): for `2 ≤ k`, `1 ≤ n`, and any private-coin protocol `P` for `ME_{k,n}` with
`∀ j, privMultiErr P j ≤ δ`,
`(n : ℝ) / 2 * (1 - 2 * √(δ + 1 / 6)) ≤ I(X; P(X) | B = 1)`. -/
theorem prop8_me_multi_info_lb {k n : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (P : PrivProtocolWithOut k (Fin n → Bool)) {δ : ℝ} (hδ : ∀ j : Fin n, privMultiErr P j ≤ δ) :
    (n : ℝ) / 2 * (1 - 2 * Real.sqrt (δ + 1 / 6)) ≤
      mutualInfo2 (jointProbDist (meMultiDist1 k n) P.prot.transcriptDist) := by
  let Ds : Fin n → ProbDist (Fin k → Bool) := fun _ => unifProbDist (Fin k → Bool)
  let Kcol : (Fin n → Fin k → Bool) → ProbDist (Fin P.prot.C → Bool) :=
    fun col => P.prot.transcriptDist (flipCol k n col)
  have hds := mutualInfo2_prodSeq_ge_sum n Ds Kcol
  have hj_info : mutualInfo2 (jointProbDist (prodSeqProbDist (Fin k → Bool) n Ds) Kcol) =
      mutualInfo2 (jointProbDist (meMultiDist1 k n) P.prot.transcriptDist) := by
    rw [← mutualInfo2_mapProbDist_equiv (flipCol k n)]
    congr 1; ext ⟨row, τ⟩
    change (mapProbDist ((flipCol k n).prodCongr (Equiv.refl _)) _).p (row, τ) = _
    rw [mapProbDist_equiv_p ((flipCol k n).prodCongr (Equiv.refl _))]
    have hp_eq : (prodSeqProbDist (Fin k → Bool) n Ds).p ((flipCol k n).symm row) =
        (meMultiDist1 k n).p row := by
      rw [← mapProbDist_flipCol_unif k n, mapProbDist_equiv_p (flipCol k n)]
    simp only [jointProbDist, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.refl_symm, Equiv.refl_apply, Kcol, Equiv.apply_symm_apply, hp_eq]
  rw [hj_info] at hds
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hj_ex : ∃ j : Fin n, (n : ℝ) * mutualInfo2 (coordJoint Ds Kcol j) ≤
      mutualInfo2 (jointProbDist (meMultiDist1 k n) P.prot.transcriptDist) := by
    by_contra hnot; push Not at hnot
    have hsum_gt : mutualInfo2 (jointProbDist (meMultiDist1 k n) P.prot.transcriptDist) <
        ∑ j : Fin n, mutualInfo2 (coordJoint Ds Kcol j) := by
      have hsum : ∑ _j : Fin n,
          (mutualInfo2 (jointProbDist (meMultiDist1 k n) P.prot.transcriptDist) / (n : ℝ)) <
          ∑ j : Fin n, mutualInfo2 (coordJoint Ds Kcol j) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j _ =>
          (div_lt_iff₀ hn_pos).mpr (by rw [mul_comm]; exact hnot j)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne'] at hsum
      exact hsum
    linarith
  rcases hj_ex with ⟨j, hj⟩
  -- Build unit protocol `P'` embedding `Y` into column `j` using private uniform padding.
  let P' : PrivProtocolWithOut k Bool :=
    { prot :=
        { C := P.prot.C
          PrivCoin := fun i => (Fin n → Bool) × P.prot.PrivCoin i
          coinDist := fun i => prodProbDist (unifProbDist (Fin n → Bool)) (P.prot.coinDist i)
          owner := P.prot.owner
          step := fun t y r_i pre =>
            P.prot.step t (fun ℓ => if ℓ = j then y else r_i.1 ℓ) r_i.2 pre }
      out := P.out }
  have htr : ∀ y : Fin k → Bool,
      P'.prot.transcriptDist y =
        bindProbDist (mapProbDist (padAtCol j y) (unifProbDist (Fin k → Fin n → Bool)))
          P.prot.transcriptDist := fun y => by
    ext τ; rw [bindProbDist_mapProbDist]
    unfold PrivCoinProtocol.transcriptDist mapProbDist bindProbDist; dsimp only
    let eR : (∀ i : Fin k, (Fin n → Bool) × P.prot.PrivCoin i) ≃
        ((Fin k → Fin n → Bool) × ∀ i : Fin k, P.prot.PrivCoin i) :=
      { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        invFun := fun pr i => (pr.1 i, pr.2 i)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv eR _ (fun rp =>
        if P.prot.evalRun (padAtCol j y rp.1) rp.2 = τ then
          (unifProbDist (Fin k → Fin n → Bool)).p rp.1 *
            (piProbDist P.prot.PrivCoin P.prot.coinDist).p rp.2 else 0) fun f => ?_]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    · have hev : P'.prot.evalRun y f = P.prot.evalRun (padAtCol j y (eR f).1) (eR f).2 := by
        have hpre : ∀ (m : Nat) (hm : m ≤ P.prot.C), P'.prot.evalPrefix y f m hm =
            P.prot.evalPrefix (padAtCol j y (eR f).1) (eR f).2 m hm := fun m => by
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
              intro hm; dsimp only [PrivCoinProtocol.evalPrefix]
              rw [ihm (Nat.le_of_succ_le hm)]; rfl
        exact hpre P.prot.C le_rfl
      have hp : (piProbDist P'.prot.PrivCoin P'.prot.coinDist).p f =
          (unifProbDist (Fin k → Fin n → Bool)).p (eR f).1 *
            (piProbDist P.prot.PrivCoin P.prot.coinDist).p (eR f).2 := by
        dsimp only [P']; unfold piProbDist prodProbDist unifProbDist; dsimp only
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, inv_pow]
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
          ← pow_mul, mul_comm k n]; rfl
      rw [hev, hp]
  have hj_tr : jointProbDist (unifProbDist (Fin k → Bool)) P'.prot.transcriptDist = coordJoint Ds Kcol j := by
    ext ⟨y, τ⟩; dsimp only [jointProbDist, coordJoint, Ds, Kcol]
    rw [htr y, mapProbDist_padAtCol_unif, bindProbDist_mapProbDist]
    unfold bindProbDist; dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [← mul_assoc, prodSeqProbDist_p_eq, prodSeqProbDist_p_eq,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : ∏ ℓ ∈ Finset.univ.erase j,
        (Function.update (fun _ => unifProbDist (Fin k → Bool)) j (diracProbDist y) ℓ).p (col ℓ) =
        ∏ ℓ ∈ Finset.univ.erase j, (Ds ℓ).p (col ℓ) := Finset.prod_congr rfl fun ℓ hℓ => by
      simp [Function.update_of_ne (Finset.mem_erase.mp hℓ).1, Ds]
    rw [hrest, Function.update_self]
    by_cases hcj : col j = y
    · simp only [hcj, ↓reduceIte, diracProbDist, one_mul, Ds]
    · simp only [hcj, ↓reduceIte, diracProbDist, zero_mul, mul_zero]
  have herr0 : meUnitErr₀ P' = privMultiErr₀ P j := by
    unfold meUnitErr₀ privMultiErr₀ PrivProtocolWithOut.evalOutDist
    rw [← bindProbDist_assoc]
    congr 2; rw [htr (meZeroInput k), mapProbDist_padAtCol_unif]; congr 3
    ext ℓ; by_cases hlj : ℓ = j
    · subst hlj; simp [meColDist0]
    · simp [meColDist0, hlj]
  have herr1 : meUnitErr₁ P' = privMultiErr₁ P := by
    unfold meUnitErr₁ privMultiErr₁ PrivProtocolWithOut.evalOutDist
    rw [← bindProbDist_assoc, ← bindProbDist_assoc]
    congr 2; ext τ
    rw [← sndMarginal_jointProbDist (unifProbDist (Fin k → Bool)) P'.prot.transcriptDist,
      hj_tr, ← sndMarginal_jointProbDist (meMultiDist1 k n) P.prot.transcriptDist]
    unfold sndMarginal coordJoint jointProbDist; dsimp only; rw [Finset.sum_comm]
    have hcol : ∑ col : Fin n → Fin k → Bool, ∑ y : Fin k → Bool,
        (if col j = y then (prodSeqProbDist (Fin k → Bool) n Ds).p col *
          (Kcol col).p τ else 0) =
        ∑ col : Fin n → Fin k → Bool, (prodSeqProbDist (Fin k → Bool) n Ds).p col * (Kcol col).p τ :=
      Finset.sum_congr rfl fun _ _ => by simp
    rw [hcol, ← mapProbDist_flipCol_unif k n, sum_mapProbDist_mul]
  have hunit := (prop7_me_unit_info_lb hk P').2
  have herr_eq : meUnitErr P' = privMultiErr P j := by unfold meUnitErr privMultiErr; rw [herr0, herr1]
  rw [herr_eq, hj_tr] at hunit
  have hsqrt := Real.sqrt_le_sqrt (by linarith [hδ j] : privMultiErr P j + 1 / 6 ≤ δ + 1 / 6)
  have hmul_le : (n : ℝ) * ((1 / 2 : ℝ) * (1 - 2 * Real.sqrt (δ + 1 / 6))) ≤
      (n : ℝ) * mutualInfo2 (coordJoint Ds Kcol j) :=
    mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
  linarith

/-- **`k`-Party Fixed-Length Public-Coin Blackboard Protocol (`PubCoinProtocol`):**
`C` is `C_v(Π)`, the deterministic fixed number of blackboard bits excluding the public random
string `PubCoin` drawn from `pubDist`. -/
structure PubCoinProtocol (k : Nat) (α : Type*) where
  -- Communication cost `C_v(Π)` excluding the shared public random string.
  C : Nat
  -- Shared public randomness space.
  PubCoin : Type
  -- Fintype witness for `PubCoin`.
  [pubCoinFintype : Fintype PubCoin]
  -- Nonemptiness witness for `PubCoin`.
  [pubCoinNonempty : Nonempty PubCoin]
  -- Shared public randomness distribution.
  pubDist : ProbDist PubCoin
  -- Private coin domain for each player `i : Fin k`.
  PrivCoin : Fin k → Type
  -- Fintype witness for each `PrivCoin i`.
  [privCoinFintype : ∀ i, Fintype (PrivCoin i)]
  -- Nonemptiness witness for each `PrivCoin i`.
  [privCoinNonempty : ∀ i, Nonempty (PrivCoin i)]
  -- Independent private coin distribution for each player `i : Fin k`.
  coinDist : ∀ i, ProbDist (PrivCoin i)
  -- Player owning blackboard bit `t : Fin C`.
  owner : Fin C → Fin k
  -- Next-bit transition depending on the public coin, player input, private coin, and prefix.
  step : PubCoin → (t : Fin C) → α → PrivCoin (owner t) → (Fin t → Bool) → Bool
  -- Final randomized output function given public coin and `C`-bit blackboard transcript.
  out : PubCoin → (Fin C → Bool) → ProbDist Bool

attribute [instance] PubCoinProtocol.pubCoinFintype PubCoinProtocol.pubCoinNonempty
  PubCoinProtocol.privCoinFintype PubCoinProtocol.privCoinNonempty

/-- Fixing the shared public string `r` turns a `PubCoinProtocol` into a private-coin protocol. -/
def PubCoinProtocol.fixPub {k : Nat} {α : Type*} (P : PubCoinProtocol k α) (r : P.PubCoin) :
    PrivProtocolWithOut k α where
  prot :=
    { C := P.C
      PrivCoin := P.PrivCoin
      coinDist := P.coinDist
      owner := P.owner
      step := P.step r }
  out := P.out r

/-- Public-coin error `δ_{0,j}(P)` for `ME_{k,n}` conditioned on `(B = 0, J = j)`. -/
noncomputable def meMultiErr₀ {k n : Nat} (P : PubCoinProtocol k (Fin n → Bool))
    (j : Fin n) : ℝ :=
  ∑ r : P.PubCoin, P.pubDist.p r * privMultiErr₀ (P.fixPub r) j

/-- Public-coin error `δ₁(P)` for `ME_{k,n}` conditioned on `B = 1`. -/
noncomputable def meMultiErr₁ {k n : Nat} (P : PubCoinProtocol k (Fin n → Bool)) : ℝ :=
  ∑ r : P.PubCoin, P.pubDist.p r * privMultiErr₁ (P.fixPub r)

/-- Public-coin balanced error `δ_j(P) = (δ_{0,j}(P) + δ₁(P)) / 2` on index `j`. -/
noncomputable def meMultiErr {k n : Nat} (P : PubCoinProtocol k (Fin n → Bool))
    (j : Fin n) : ℝ :=
  (meMultiErr₀ P j + meMultiErr₁ P) / 2

/-- `meMultiErr P j = ∑ r, P.pubDist.p r * privMultiErr (P.fixPub r) j`. -/
theorem meMultiErr_eq_expect {k n : Nat} (P : PubCoinProtocol k (Fin n → Bool)) (j : Fin n) :
    meMultiErr P j = ∑ r : P.PubCoin, P.pubDist.p r * privMultiErr (P.fixPub r) j := by
  unfold meMultiErr meMultiErr₀ meMultiErr₁ privMultiErr
  simp_rw [mul_div_assoc', ← Finset.sum_div, ← Finset.sum_add_distrib, ← mul_add]

-- Modular addition on `Fin n` avoiding `AddGroup (Fin n)` / `[NeZero n]`.
private def finAdd {n : Nat} (a b : Fin n) : Fin n :=
  ⟨(a.1 + b.1) % n, Nat.mod_lt _ (Fin.pos a)⟩

-- Modular negation on `Fin n`.
private def finNeg {n : Nat} (v : Fin n) : Fin n :=
  ⟨(n - v.1) % n, Nat.mod_lt _ (Fin.pos v)⟩

-- Modular subtraction on `Fin n`.
private def finSub {n : Nat} (a b : Fin n) : Fin n := finAdd a (finNeg b)

private theorem finAdd_comm {n : Nat} (a b : Fin n) : finAdd a b = finAdd b a :=
  Fin.ext (by dsimp only [finAdd]; rw [Nat.add_comm])

private theorem finAdd_assoc {n : Nat} (a b c : Fin n) :
    finAdd (finAdd a b) c = finAdd a (finAdd b c) :=
  Fin.ext (by dsimp only [finAdd]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])

private theorem finAdd_finNeg_add {n : Nat} (a v : Fin n) :
    finAdd (finAdd a (finNeg v)) v = a := by
  ext; dsimp only [finAdd, finNeg]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm ((n - v.1) % n) v.1, ← Nat.add_assoc,
    Nat.add_mod_mod, Nat.add_assoc, show v.1 + (n - v.1) = n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private theorem finAdd_add_finNeg {n : Nat} (a v : Fin n) :
    finAdd (finAdd a v) (finNeg v) = a := by
  rw [finAdd_assoc, finAdd_comm v (finNeg v), ← finAdd_assoc]; exact finAdd_finNeg_add a v

private theorem finSub_eq_iff {n : Nat} (a b c : Fin n) : finSub a b = c ↔ finAdd c b = a :=
  ⟨fun h => by rw [← h]; exact finAdd_finNeg_add a b,
   fun h => by rw [← h]; exact finAdd_add_finNeg c b⟩

private def finAddEquiv {n : Nat} (v : Fin n) : Fin n ≃ Fin n where
  toFun a := finAdd a v
  invFun a := finSub a v
  left_inv a := finAdd_add_finNeg a v
  right_inv a := finAdd_finNeg_add a v

private def finSubLeftEquiv {n : Nat} (j : Fin n) : Fin n ≃ Fin n where
  toFun v := finSub j v
  invFun u := finSub j u
  left_inv v := (finSub_eq_iff j (finSub j v) v).mpr
    (by rw [finAdd_comm]; exact finAdd_finNeg_add j v)
  right_inv u := (finSub_eq_iff j (finSub j u) u).mpr
    (by rw [finAdd_comm]; exact finAdd_finNeg_add j u)

-- Cyclic coordinate shift `X'_i(ℓ) = X_i(ℓ + v)` on player vectors `Fin k → Fin n → Bool`.
private def shiftVec {k n : Nat} (v : Fin n) (x : Fin k → Fin n → Bool) : Fin k → Fin n → Bool :=
  fun i ℓ => x i (finAdd ℓ v)

-- Shifting `Fin k → Fin n → Bool` by `v` moves missing index `j` to `finSub j v`.
private theorem mapProbDist_shiftVec_dist0 {k n : Nat} (j v : Fin n) :
    mapProbDist (shiftVec v) (meMultiDist0 k n j) = meMultiDist0 k n (finSub j v) := by
  let σ := finAddEquiv v
  let σrow : (Fin k → Fin n → Bool) ≃ (Fin k → Fin n → Bool) :=
    { toFun := shiftVec v, invFun := shiftVec (finNeg v),
      left_inv := fun x => by funext i ℓ; exact congrArg (x i) (finAdd_finNeg_add ℓ v),
      right_inv := fun x => by funext i ℓ; exact congrArg (x i) (finAdd_add_finNeg ℓ v) }
  have hsingle : ∀ (j₀ : Fin n) (x : Fin k → Fin n → Bool),
      (meMultiDist0 k n j₀).p x = ∏ ℓ : Fin n, (meColDist0 k n j₀ ℓ).p ((flipCol k n).symm x ℓ) := by
    intro j₀ x; unfold meMultiDist0; rw [mapProbDist_equiv_p (flipCol k n), prodSeqProbDist_p_eq]
  ext y
  change (mapProbDist σrow (meMultiDist0 k n j)).p y = (meMultiDist0 k n (finSub j v)).p y
  rw [mapProbDist_equiv_p σrow, hsingle j, hsingle (finSub j v)]
  refine (Fintype.prod_equiv σ _ _ fun ℓ => ?_).symm
  have hidx : σ ℓ = j ↔ ℓ = finSub j v := by
    dsimp only [σ, finAddEquiv]; exact (finSub_eq_iff j v ℓ).symm.trans eq_comm
  have hval : ((flipCol k n).symm (σrow.symm y) (σ ℓ)) = ((flipCol k n).symm y ℓ) := by
    funext i; dsimp only [flipCol, σrow, shiftVec, σ, finAddEquiv]
    exact congrArg (y i) (finAdd_add_finNeg ℓ v)
  rw [hval]; unfold meColDist0
  by_cases hlj : ℓ = finSub j v
  · have hσ : σ (finSub j v) = j := finAdd_finNeg_add j v
    simp only [hlj, hσ, ↓reduceIte]
  · have hne : σ ℓ ≠ j := fun hc => hlj (hidx.mp hc)
    simp only [hlj, hne, ↓reduceIte]

-- Shifting `Fin k → Fin n → Bool` by `v` preserves `meMultiDist1 k n`.
private theorem mapProbDist_shiftVec_dist1 {k n : Nat} (v : Fin n) :
    mapProbDist (shiftVec v) (meMultiDist1 k n) = meMultiDist1 k n := by
  let σrow : (Fin k → Fin n → Bool) ≃ (Fin k → Fin n → Bool) :=
    { toFun := shiftVec v, invFun := shiftVec (finNeg v),
      left_inv := fun x => by funext i ℓ; exact congrArg (x i) (finAdd_finNeg_add ℓ v),
      right_inv := fun x => by funext i ℓ; exact congrArg (x i) (finAdd_add_finNeg ℓ v) }
  exact mapProbDist_unif_equiv σrow

-- Recursive `L`-bit little-endian encoding of a natural number `< 2 ^ L`.
private def encBits : (L : Nat) → Nat → Fin L → Bool
  | 0, _ => Fin.elim0
  | L + 1, m => Fin.cons (decide (m % 2 = 1)) (encBits L (m / 2))

-- Decoder inverse to `encBits`.
private def decBits : (L : Nat) → (Fin L → Bool) → Nat
  | 0, _ => 0
  | L + 1, bs => (if bs 0 then 1 else 0) + 2 * decBits L (fun i => bs i.succ)

private theorem decBits_encBits (L : Nat) : ∀ m : Nat, m < 2 ^ L →
    decBits L (encBits L m) = m := by
  induction L with
  | zero => intro m hm; simp at hm; exact hm.symm
  | succ L ih =>
      intro m hm; dsimp only [decBits, encBits]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [ih (m / 2) (by rw [pow_succ'] at hm; omega)]
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

private theorem privCoinProtocol_evalPrefix_cast {k : Nat} {α : Type*}
    (prot : PrivCoinProtocol k α) (x : Fin k → α) (r : ∀ i, prot.PrivCoin i)
    {n m : Nat} (hnm : n = m + 1) (hn : n ≤ prot.C) (i : Fin n) (j : Fin m) (hij : i.1 = j.1) :
    prot.evalPrefix x r n hn i = prot.evalPrefix x r m (by omega) j := by
  subst hnm; cases show i = Fin.castSucc j from Fin.ext hij
  dsimp only [PrivCoinProtocol.evalPrefix]; exact Fin.snoc_castSucc _ _ j

private theorem privCoinProtocol_evalPrefix_last {k : Nat} {α : Type*}
    (prot : PrivCoinProtocol k α) (x : Fin k → α) (r : ∀ i, prot.PrivCoin i)
    {n m : Nat} (hnm : n = m + 1) (hn : n ≤ prot.C) (i : Fin n) (him : i.1 = m) :
    prot.evalPrefix x r n hn i = prot.step ⟨m, by omega⟩ (x (prot.owner ⟨m, by omega⟩))
      (r (prot.owner ⟨m, by omega⟩)) (prot.evalPrefix x r m (by omega)) := by
  subst hnm; cases show i = Fin.last m from Fin.ext (him.trans (Fin.val_last m).symm)
  dsimp only [PrivCoinProtocol.evalPrefix]; exact Fin.snoc_last _ _

/-- **`Prop 9`** (Dinur `TR23-084` Proposition 9 — Public-to-Private Coin Reduction):
from a public-coin protocol `P` for `ME_{k,n}` (`1 ≤ k`, `1 ≤ n`) with `∀ j, meMultiErr P j ≤ δ`,
we construct a fixed-length private-coin protocol `P'` with `P'.prot.C = Nat.clog 2 n + P.C`
and `∀ j, privMultiErr P' j ≤ 2 * √δ`. -/
theorem prop9_pub_to_priv {k n : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (P : PubCoinProtocol k (Fin n → Bool)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ j : Fin n, meMultiErr P j ≤ δ) :
    ∃ P' : PrivProtocolWithOut k (Fin n → Bool),
      P'.prot.C = Nat.clog 2 n + P.C ∧ ∀ j : Fin n, privMultiErr P' j ≤ 2 * Real.sqrt δ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let errAvg : P.PubCoin → ℝ := fun r => (n : ℝ)⁻¹ * ∑ j : Fin n, privMultiErr (P.fixPub r) j
  have hsum_avg : ∑ r : P.PubCoin, P.pubDist.p r * errAvg r ≤ δ := by
    calc ∑ r : P.PubCoin, P.pubDist.p r * errAvg r
        = ∑ r : P.PubCoin, (n : ℝ)⁻¹ * ∑ j : Fin n, P.pubDist.p r * privMultiErr (P.fixPub r) j :=
          Finset.sum_congr rfl fun r _ => by rw [← mul_assoc, mul_comm (P.pubDist.p r), mul_assoc, Finset.mul_sum]
      _ = (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ r : P.PubCoin, P.pubDist.p r * privMultiErr (P.fixPub r) j := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (n : ℝ)⁻¹ * ∑ j : Fin n, meMultiErr P j := by
          congr 1; exact Finset.sum_congr rfl fun j _ => (meMultiErr_eq_expect P j).symm
      _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, δ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hδ j) (by positivity)
      _ = δ := by simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  have hr_ex : ∃ r' : P.PubCoin, errAvg r' ≤ δ := by
    by_contra hnot; push Not at hnot
    by_cases hpos : ∃ r : P.PubCoin, 0 < P.pubDist.p r
    · have hgt : δ < ∑ r : P.PubCoin, P.pubDist.p r * errAvg r := by
        calc δ = ∑ r : P.PubCoin, P.pubDist.p r * δ := by rw [← Finset.sum_mul, P.pubDist.sum_one, one_mul]
          _ < ∑ r : P.PubCoin, P.pubDist.p r * errAvg r := by
                refine Finset.sum_lt_sum (fun r _ => mul_le_mul_of_nonneg_left (hnot r).le (P.pubDist.nonneg r)) ?_
                rcases hpos with ⟨r, hrp⟩; exact ⟨r, Finset.mem_univ r, mul_lt_mul_of_pos_left (hnot r) hrp⟩
      linarith
    · push Not at hpos
      have hzero : ∑ r : P.PubCoin, P.pubDist.p r = 0 :=
        Finset.sum_eq_zero fun r _ => le_antisymm (hpos r) (P.pubDist.nonneg r)
      linarith [P.pubDist.sum_one]
  rcases hr_ex with ⟨r', hr'⟩
  let L := Nat.clog 2 n
  have h2L : n ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) n
  let p0 : Fin k := ⟨0, hk⟩
  let decFinV : (Fin L → Bool) → Fin n := fun bs =>
    let m := decBits L bs; if hm : m < n then ⟨m, hm⟩ else ⟨0, hn⟩
  have hdec_enc : ∀ v : Fin n, decFinV (encBits L v.1) = v := fun v => by
    simp only [decFinV, decBits_encBits L v.1 (lt_of_lt_of_le v.isLt h2L), v.isLt, ↓reduceDIte, Fin.eta]
  let ownerFn : Fin (L + P.C) → Fin k := fun t =>
    if h : t.1 < L then p0 else P.owner ⟨t.1 - L, by have ht := t.isLt; omega⟩
  let P' : PrivProtocolWithOut k (Fin n → Bool) :=
    { prot :=
        { C := L + P.C, PrivCoin := fun i => Fin n × P.PrivCoin i
          coinDist := fun i => prodProbDist (unifProbDist (Fin n)) (P.coinDist i)
          owner := ownerFn
          step := fun t x_i r_i pre =>
            if h : t.1 < L then encBits L r_i.1.1 ⟨t.1, h⟩
            else
              have htSub : t.1 - L < P.C := by have ht := t.isLt; omega
              let v : Fin n := decFinV (fun b => pre ⟨b.1, by have hb := b.isLt; omega⟩)
              let rc : P.PrivCoin (P.owner ⟨t.1 - L, htSub⟩) :=
                (by simp [ownerFn, h] : ownerFn t = P.owner ⟨t.1 - L, htSub⟩) ▸ r_i.2
              P.step r' ⟨t.1 - L, htSub⟩ (fun ℓ => x_i (finAdd ℓ v)) rc
                (fun b => pre ⟨L + b.1, by have hb : b.1 < t.1 - L := b.isLt; omega⟩) }
      out := fun τ => P.out r' (fun b => τ ⟨L + b.1, Nat.add_lt_add_left b.isLt L⟩) }
  have heval_pre : ∀ (x : Fin k → Fin n → Bool) (r : ∀ i, P'.prot.PrivCoin i),
      (∀ (m : Nat) (hm : m ≤ L), P'.prot.evalPrefix x r m (le_trans hm (Nat.le_add_right L P.C)) =
          fun b : Fin m => encBits L (r p0).1.1 ⟨b.1, lt_of_lt_of_le b.2 hm⟩) ∧
      (∀ (c : Nat) (hc : c ≤ P.C),
        (fun b : Fin c => P'.prot.evalPrefix x r (L + c) (Nat.add_le_add_left hc L)
          ⟨L + b.1, Nat.add_lt_add_left b.isLt L⟩) =
          (P.fixPub r').prot.evalPrefix (shiftVec (r p0).1 x) (fun i => (r i).2) c hc ∧
        (fun b : Fin L => P'.prot.evalPrefix x r (L + c) (Nat.add_le_add_left hc L)
          ⟨b.1, lt_of_lt_of_le b.isLt (Nat.le_add_right _ _)⟩) = encBits L (r p0).1.1) := by
    intro x r
    have hr1 : ∀ {i₁ i₂ : Fin k}, i₁ = i₂ → (r i₁).1 = (r i₂).1 := fun h => by subst h; rfl
    have hr2 : ∀ {i₁ i₂ : Fin k} (h : i₁ = i₂), h ▸ (r i₁).2 = (r i₂).2 := fun h => by subst h; rfl
    have hlow : ∀ (m : Nat) (hm : m ≤ L), P'.prot.evalPrefix x r m (le_trans hm (Nat.le_add_right L P.C)) =
        fun b : Fin m => encBits L (r p0).1.1 ⟨b.1, lt_of_lt_of_le b.2 hm⟩ := fun m => by
      induction m with
      | zero => intro _; funext b; exact Fin.elim0 b
      | succ m ih =>
          intro hm; funext b; induction b using Fin.lastCases with
          | cast b => dsimp only [PrivCoinProtocol.evalPrefix]; rw [Fin.snoc_castSucc, ih (Nat.le_of_succ_le hm)]; rfl
          | last =>
              dsimp only [PrivCoinProtocol.evalPrefix]; rw [Fin.snoc_last]
              change (if h : m < L then encBits L (r (ownerFn ⟨m, _⟩)).1.1 ⟨m, h⟩ else _) = _
              have hlt : m < L := hm; simp only [hlt, ↓reduceDIte]
              rw [hr1 (show ownerFn ⟨m, _⟩ = p0 by simp [ownerFn, hlt])]
              exact congrArg (encBits L (r p0).1.1) (Fin.ext (Fin.val_last m).symm)
    refine ⟨hlow, fun c => ?_⟩
    induction c with
    | zero => intro _; exact ⟨funext fun b => Fin.elim0 b, funext fun b => congrFun (hlow L le_rfl) b⟩
    | succ c ih =>
        intro hc; have ih' := ih (Nat.le_of_succ_le hc)
        have hkeep : (fun b : Fin L => P'.prot.evalPrefix x r (L + (c + 1))
            (Nat.add_le_add_left hc L) ⟨b.1, lt_of_lt_of_le b.isLt (Nat.le_add_right _ _)⟩) =
            encBits L (r p0).1.1 := by
          funext b; dsimp only [PrivCoinProtocol.evalPrefix]
          change (Fin.snoc _ _) (Fin.castSucc ⟨b.1, lt_of_lt_of_le b.isLt (Nat.le_add_right _ _)⟩) = _
          rw [Fin.snoc_castSucc]; exact congrFun ih'.2 b
        refine ⟨funext fun b => ?_, hkeep⟩
        induction b using Fin.lastCases with
        | cast b =>
            have hcL := privCoinProtocol_evalPrefix_cast P'.prot x r (Nat.add_assoc L c 1).symm
              (Nat.add_le_add_left hc L) ⟨L + b.castSucc.1, Nat.add_lt_add_left b.castSucc.isLt L⟩
              ⟨L + b.1, Nat.add_lt_add_left b.isLt L⟩ rfl
            have hcR := privCoinProtocol_evalPrefix_cast (P.fixPub r').prot (shiftVec (r p0).1 x)
              (fun i => (r i).2) rfl (show c + 1 ≤ (P.fixPub r').prot.C from hc) b.castSucc b rfl
            exact (hcL.trans (congrFun ih'.1 b)).trans hcR.symm
        | last =>
            have hge : ¬ (L + c < L) := by omega
            have hsL := privCoinProtocol_evalPrefix_last P'.prot x r (Nat.add_assoc L c 1).symm
              (Nat.add_le_add_left hc L) ⟨L + (Fin.last c).1, Nat.add_lt_add_left (Fin.last c).isLt L⟩
              (congrArg (L + ·) (Fin.val_last c))
            have hsR := privCoinProtocol_evalPrefix_last (P.fixPub r').prot (shiftVec (r p0).1 x)
              (fun i => (r i).2) rfl (show c + 1 ≤ (P.fixPub r').prot.C from hc) (Fin.last c) (Fin.val_last c)
            refine hsL.trans (Eq.trans ?_ hsR.symm)
            have hidx_f : (⟨L + c, Nat.add_lt_add_left hc L⟩ : Fin (L + P.C)).1 < L ↔ False :=
              iff_false_intro hge
            have hltL : L + c < L + P.C := Nat.add_lt_add_left hc L
            have hcSub : L + c - L < P.C := by omega
            have hstepL : P'.prot.step ⟨L + c, hltL⟩ (x (P'.prot.owner ⟨L + c, hltL⟩))
                (r (P'.prot.owner ⟨L + c, hltL⟩)) (P'.prot.evalPrefix x r (L + c) (Nat.add_le_add_left
                  (Nat.le_of_succ_le hc) L)) = P.step r' ⟨L + c - L, hcSub⟩
                (fun ℓ => x (ownerFn ⟨L + c, hltL⟩) (finAdd ℓ (decFinV fun b =>
                  P'.prot.evalPrefix x r (L + c) (Nat.add_le_add_left (Nat.le_of_succ_le hc) L)
                    ⟨b.1, lt_of_lt_of_le b.isLt (Nat.le_add_right _ _)⟩)))
                ((by simp [ownerFn, hge] : ownerFn ⟨L + c, hltL⟩ = P.owner ⟨L + c - L, hcSub⟩) ▸
                  (r (ownerFn ⟨L + c, hltL⟩)).2)
                (fun b => P'.prot.evalPrefix x r (L + c) (Nat.add_le_add_left (Nat.le_of_succ_le hc) L)
                  ⟨L + b.1, by have hb : b.1 < L + c - L := b.isLt; omega⟩) := by
              dsimp only [P']; simp only [hidx_f, ↓reduceDIte]
            rw [hstepL]
            have hv : decFinV (fun b => P'.prot.evalPrefix x r (L + c)
                (Nat.add_le_add_left (Nat.le_of_succ_le hc) L)
                ⟨b.1, lt_of_lt_of_le b.isLt (Nat.le_add_right _ _)⟩) = (r p0).1 := by
              rw [ih'.2]; exact hdec_enc (r p0).1
            rw [hv]
            have hown : ownerFn ⟨L + c, hltL⟩ = P.owner ⟨c, hc⟩ := by simp [ownerFn, hge]
            have hc_fin : (⟨L + c - L, by omega⟩ : Fin P.C) = ⟨c, hc⟩ := Fin.ext (Nat.add_sub_cancel_left L c)
            have hst : ∀ {c₁ c₂ : Fin P.C} (_ : c₁ = c₂) {x₁ x₂} (_ : x₁ = x₂)
                {r₁ : P.PrivCoin (P.owner c₁)} {r₂ : P.PrivCoin (P.owner c₂)} (_ : HEq r₁ r₂)
                {pre₁ : Fin c₁.1 → Bool} {pre₂ : Fin c₂.1 → Bool}
                (_ : ∀ m (hm₁ : m < c₁.1) (hm₂ : m < c₂.1), pre₁ ⟨m, hm₁⟩ = pre₂ ⟨m, hm₂⟩),
                P.step r' c₁ x₁ r₁ pre₁ = P.step r' c₂ x₂ r₂ pre₂ := by
              intro c₁ c₂ hcc x₁ x₂ hxx r₁ r₂ hrr pre₁ pre₂ hpp
              subst hcc; subst hxx; cases eq_of_heq hrr; congr 1; funext ⟨m, hm⟩; exact hpp m hm hm
            have heq_r : ∀ {a b : Fin k} (h : a = b) (v : P.PrivCoin a), HEq (h ▸ v) v := fun h v => by subst h; rfl
            dsimp only [PubCoinProtocol.fixPub]
            refine hst hc_fin (congrArg (shiftVec (r p0).1 x) hown)
              (HEq.trans (heq_r _ (r (ownerFn ⟨L + c, hltL⟩)).2) (by rw [hown])) fun m _ hm₂ =>
                congrFun ih'.1 ⟨m, hm₂⟩
  have hout_eq : ∀ x : Fin k → Fin n → Bool, ∀ b : Bool,
      (P'.evalOutDist x).p b = (n : ℝ)⁻¹ * ∑ v : Fin n, ((P.fixPub r').evalOutDist (shiftVec v x)).p b := by
    intro x b
    let eR : (∀ i : Fin k, Fin n × P.PrivCoin i) ≃ ((Fin k → Fin n) × ∀ i : Fin k, P.PrivCoin i) :=
      ⟨fun f => (fun i => (f i).1, fun i => (f i).2), fun pr i => (pr.1 i, pr.2 i), fun _ => rfl, fun _ => rfl⟩
    let eV : (Fin k → Fin n) ≃ (Fin n × (Finset.univ.erase p0 → Fin n)) :=
      { toFun := fun rv => (rv p0, fun i => rv i.1),
        invFun := fun pr i => if h : i = p0 then pr.1 else pr.2 ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩,
        left_inv := fun rv => by funext i; by_cases h : i = p0 <;> simp [h],
        right_inv := fun ⟨v, rest⟩ => Prod.ext (by simp) (funext fun i => by
          have hne : i.1 ≠ p0 := (Finset.mem_erase.mp i.2).1; simp [hne]) }
    have hpow : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    calc (P'.evalOutDist x).p b
        = (bindProbDist (piProbDist P'.prot.PrivCoin P'.prot.coinDist)
            (fun r => P'.out (P'.prot.evalRun x r))).p b := by
          rw [PrivProtocolWithOut.evalOutDist, PrivCoinProtocol.transcriptDist, bindProbDist_mapProbDist]
      _ = ∑ r : ∀ i : Fin k, Fin n × P.PrivCoin i,
            (piProbDist P'.prot.PrivCoin P'.prot.coinDist).p r * (P'.out (P'.prot.evalRun x r)).p b := rfl
      _ = ∑ rv : Fin k → Fin n, ∑ rp : ∀ i : Fin k, P.PrivCoin i,
            ((n : ℝ) ^ k)⁻¹ * (piProbDist P.PrivCoin P.coinDist).p rp *
              (P.out r' ((P.fixPub r').prot.evalRun (shiftVec (rv p0) x) rp)).p b := by
          rw [← Fintype.sum_equiv eR.symm (fun pr : (Fin k → Fin n) × (∀ i, P.PrivCoin i) =>
              ((n : ℝ) ^ k)⁻¹ * (piProbDist P.PrivCoin P.coinDist).p pr.2 *
                (P.out r' ((P.fixPub r').prot.evalRun (shiftVec (pr.1 p0) x) pr.2)).p b)
            _ fun pr => ?_, Fintype.sum_prod_type]
          have hp_eq : (piProbDist P'.prot.PrivCoin P'.prot.coinDist).p (eR.symm pr) =
              ((n : ℝ) ^ k)⁻¹ * (piProbDist P.PrivCoin P.coinDist).p pr.2 := by
            dsimp only [P', eR]; unfold piProbDist prodProbDist unifProbDist; dsimp only
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, inv_pow]; simp
          have hout_r : P'.out (P'.prot.evalRun x (eR.symm pr)) =
              P.out r' ((P.fixPub r').prot.evalRun (shiftVec (pr.1 p0) x) pr.2) :=
            congrArg (P.out r') ((heval_pre x (eR.symm pr)).2 P.C le_rfl).1
          rw [hp_eq, hout_r]
      _ = ∑ rv : Fin k → Fin n, ((n : ℝ) ^ k)⁻¹ * ((P.fixPub r').evalOutDist (shiftVec (rv p0) x)).p b := by
          refine Finset.sum_congr rfl fun rv _ => ?_
          have hsub : ((P.fixPub r').evalOutDist (shiftVec (rv p0) x)).p b =
              ∑ rp : ∀ i : Fin k, P.PrivCoin i, (piProbDist P.PrivCoin P.coinDist).p rp *
                (P.out r' ((P.fixPub r').prot.evalRun (shiftVec (rv p0) x) rp)).p b := by
            rw [PrivProtocolWithOut.evalOutDist, PrivCoinProtocol.transcriptDist, bindProbDist_mapProbDist]; rfl
          rw [hsub, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (n : ℝ)⁻¹ * ∑ v : Fin n, ((P.fixPub r').evalOutDist (shiftVec v x)).p b := by
          rw [Fintype.sum_equiv eV (fun rv : Fin k → Fin n => ((n : ℝ) ^ k)⁻¹ *
              ((P.fixPub r').evalOutDist (shiftVec (rv p0) x)).p b)
            (fun vr => ((n : ℝ) ^ k)⁻¹ * ((P.fixPub r').evalOutDist (shiftVec vr.1 x)).p b) (fun _ => rfl),
            Fintype.sum_prod_type]
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_coe,
            Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_fin, Fintype.card_fin]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [hpow, Nat.cast_pow]; field_simp [hn_pos.ne']
  have herr_eq : ∀ j : Fin n, privMultiErr P' j = errAvg r' := fun j => by
    have h0 : privMultiErr₀ P' j = (n : ℝ)⁻¹ * ∑ v : Fin n, privMultiErr₀ (P.fixPub r') (finSub j v) := by
      unfold privMultiErr₀; rw [probEvent_bool_ne_false]; unfold bindProbDist; dsimp only
      calc (∑ x, (meMultiDist0 k n j).p x * (P'.evalOutDist x).p true)
          = ∑ x, (n : ℝ)⁻¹ * ∑ v, (meMultiDist0 k n j).p x * ((P.fixPub r').evalOutDist (shiftVec v x)).p true :=
            Finset.sum_congr rfl fun x _ => by rw [hout_eq x true, mul_left_comm, Finset.mul_sum]
        _ = (n : ℝ)⁻¹ * ∑ v, ∑ x, (meMultiDist0 k n j).p x * ((P.fixPub r').evalOutDist (shiftVec v x)).p true := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = (n : ℝ)⁻¹ * ∑ v, privMultiErr₀ (P.fixPub r') (finSub j v) :=
            congrArg _ (Finset.sum_congr rfl fun v _ => by
              rw [← sum_mapProbDist_mul (shiftVec v) (meMultiDist0 k n j)
                (fun y => ((P.fixPub r').evalOutDist y).p true), mapProbDist_shiftVec_dist0 j v]
              unfold privMultiErr₀; rw [probEvent_bool_ne_false]; rfl)
    have h1 : privMultiErr₁ P' = privMultiErr₁ (P.fixPub r') := by
      unfold privMultiErr₁; rw [probEvent_bool_ne_true]; unfold bindProbDist; dsimp only
      calc (∑ x, (meMultiDist1 k n).p x * (P'.evalOutDist x).p false)
          = ∑ x, (n : ℝ)⁻¹ * ∑ v, (meMultiDist1 k n).p x * ((P.fixPub r').evalOutDist (shiftVec v x)).p false :=
            Finset.sum_congr rfl fun x _ => by rw [hout_eq x false, mul_left_comm, Finset.mul_sum]
        _ = (n : ℝ)⁻¹ * ∑ v, ∑ x, (meMultiDist1 k n).p x * ((P.fixPub r').evalOutDist (shiftVec v x)).p false := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = (n : ℝ)⁻¹ * ∑ _v : Fin n, privMultiErr₁ (P.fixPub r') :=
            congrArg _ (Finset.sum_congr rfl fun v _ => by
              rw [← sum_mapProbDist_mul (shiftVec v) (meMultiDist1 k n)
                (fun y => ((P.fixPub r').evalOutDist y).p false), mapProbDist_shiftVec_dist1 v]
              unfold privMultiErr₁; rw [probEvent_bool_ne_true]; rfl)
        _ = privMultiErr₁ (P.fixPub r') := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have hsum0 : ∑ v : Fin n, privMultiErr₀ (P.fixPub r') (finSub j v) = ∑ u : Fin n, privMultiErr₀ (P.fixPub r') u :=
      Fintype.sum_equiv (finSubLeftEquiv j) _ (fun u => privMultiErr₀ (P.fixPub r') u) (fun _ => rfl)
    unfold privMultiErr errAvg; rw [h0, hsum0, h1]
    have hconst : ∑ _u : Fin n, privMultiErr₁ (P.fixPub r') = (n : ℝ) * privMultiErr₁ (P.fixPub r') := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [show privMultiErr₁ (P.fixPub r') = (n : ℝ)⁻¹ * ∑ _u : Fin n, privMultiErr₁ (P.fixPub r') by
      rw [hconst, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul], ← mul_add, ← Finset.sum_add_distrib]
    simp_rw [privMultiErr]
    have h2 : ∑ u, (privMultiErr₀ (P.fixPub r') u + privMultiErr₁ (P.fixPub r')) =
        2 * ∑ u, (privMultiErr₀ (P.fixPub r') u + privMultiErr₁ (P.fixPub r')) / 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]; field_simp [hn_pos.ne']
  refine ⟨P', rfl, fun j => ?_⟩
  have hle_delta : privMultiErr P' j ≤ δ := by rw [herr_eq j]; exact hr'
  have hle_one : privMultiErr P' j ≤ 1 := by
    unfold privMultiErr privMultiErr₀ privMultiErr₁
    linarith [probEvent_le_one (bindProbDist (meMultiDist0 k n j) P'.evalOutDist) (fun b => b ≠ false),
      probEvent_le_one (bindProbDist (meMultiDist1 k n) P'.evalOutDist) (fun b => b ≠ true)]
  by_cases hδ1 : δ ≤ 1
  · have hdsq : δ ≤ Real.sqrt δ := by
      calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ0).symm
        _ ≤ 1 * Real.sqrt δ := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hδ1) (Real.sqrt_nonneg _)
        _ = Real.sqrt δ := one_mul _
    linarith [Real.sqrt_nonneg δ]
  · linarith [Real.lt_sqrt_of_sq_lt (by norm_num; linarith : (1 : ℝ) ^ 2 < δ)]

/-- **`Prop 10`** (Dinur `TR23-084` Proposition 10 — Public-Coin `C_v(Π)` Lower Bound for
Small Error): for `2 ≤ k`, `1 ≤ n`, and any public-coin protocol `P` for `ME_{k,n}` with
`∀ j, meMultiErr P j ≤ δ` (`0 ≤ δ`),
`(n : ℝ) / 2 * (1 - 2 * √(2 * √δ + 1 / 6)) - (Nat.clog 2 n : ℝ) ≤ (P.C : ℝ)`. -/
theorem prop10_pub_cost_lb_small_err {k n : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (P : PubCoinProtocol k (Fin n → Bool)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ j : Fin n, meMultiErr P j ≤ δ) :
    (n : ℝ) / 2 * (1 - 2 * Real.sqrt (2 * Real.sqrt δ + 1 / 6)) - (Nat.clog 2 n : ℝ) ≤
      (P.C : ℝ) := by
  obtain ⟨P', hC', herr'⟩ := prop9_pub_to_priv (by omega : 1 ≤ k) hn P hδ0 hδ
  have h8 := prop8_me_multi_info_lb hk hn P' herr'
  have hle_H := mutualInfo2_le_entropy2_snd (jointProbDist (meMultiDist1 k n) P'.prot.transcriptDist)
  rw [sndMarginal_jointProbDist] at hle_H
  have hbits : entropy2 (bindProbDist (meMultiDist1 k n) P'.prot.transcriptDist) ≤ (P'.prot.C : ℝ) := entropy2_bits_le _
  have hcast : (P'.prot.C : ℝ) = (Nat.clog 2 n : ℝ) + (P.C : ℝ) := by exact_mod_cast hC'
  linarith

-- Row-major index bijection `(Fin A × Fin B) ≃ Fin (A * B)` for `0 < B`.
private def mulFinEquiv {A B : Nat} (hB : 0 < B) : Fin A × Fin B ≃ Fin (A * B) where
  toFun p := ⟨p.1.1 * B + p.2.1, by
    calc p.1.1 * B + p.2.1 < p.1.1 * B + B := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.1 + 1) * B := by ring
      _ ≤ A * B := Nat.mul_le_mul_right B p.1.isLt⟩
  invFun idx := (⟨idx.1 / B, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm A B))⟩,
    ⟨idx.1 % B, Nat.mod_lt idx.1 hB⟩)
  left_inv p := by
    ext
    · simp only; rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · simp only; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv idx := by ext; exact Nat.div_add_mod' idx.1 B

-- Concatenate `t` group transcripts `(Fin t → Fin C → Bool)` into `(Fin (t * C) → Bool)`.
private def joinTranscript {t C : Nat} (hC : 0 < C) (ts : Fin t → Fin C → Bool) : Fin (t * C) → Bool :=
  fun idx => let gc := (mulFinEquiv hC).symm idx; ts gc.1 gc.2

-- Slice `Fin (t * C) → Bool` into `t` group sub-transcripts.
private def sliceTranscript {t C : Nat} (hC : 0 < C) (τ : Fin (t * C) → Bool) : Fin t → Fin C → Bool :=
  fun g c => τ (mulFinEquiv hC (g, c))

-- Join player-group inputs `(Fin t → Fin k → α)` into `(Fin (t * k) → α)`.
private def groupJoinRows {t k : Nat} {α : Type*} (hk : 0 < k) (xs : Fin t → Fin k → α) : Fin (t * k) → α :=
  fun p => let gi := (mulFinEquiv hk).symm p; xs gi.1 gi.2

-- Partition `(t * k)` players into `t` independent rotated groups and combine outputs via `agg`.
private noncomputable def groupRepeatPubProtocol {k n : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (P : PubCoinProtocol k (Fin n → Bool)) (t : Nat)
    (agg : (Fin t → Bool) → Bool) : PubCoinProtocol (t * k) (Fin n → Bool) :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  { C := t * P.C
    PubCoin := Fin t → (Fin n × P.PubCoin)
    pubDist := iidProbDist (Fin n × P.PubCoin) t (prodProbDist (unifProbDist (Fin n)) P.pubDist)
    PrivCoin := fun p => P.PrivCoin ((mulFinEquiv hk).symm p).2
    coinDist := fun p => P.coinDist ((mulFinEquiv hk).symm p).2
    owner := fun idx =>
      if hC : 0 < P.C then
        let gc := (mulFinEquiv hC).symm idx
        mulFinEquiv hk (gc.1, P.owner gc.2)
      else
        False.elim (Nat.not_lt_zero idx.1 (Nat.lt_of_lt_of_eq idx.isLt
          (by rw [Nat.eq_zero_of_not_pos hC, mul_zero])))
    step := fun r_pub idx x_p r_priv pre =>
      if hC : 0 < P.C then
        let gc := (mulFinEquiv hC).symm idx
        let g := gc.1; let c := gc.2
        have hidx : (if h : 0 < P.C then mulFinEquiv hk (((mulFinEquiv h).symm idx).1,
            P.owner ((mulFinEquiv h).symm idx).2) else _) = mulFinEquiv hk (g, P.owner c) := by
          simp [hC, gc, g, c]
        have hown : ((mulFinEquiv hk).symm (if h : 0 < P.C then
            mulFinEquiv hk (((mulFinEquiv h).symm idx).1, P.owner ((mulFinEquiv h).symm idx).2)
            else _)).2 = P.owner c := by
          rw [hidx]; exact congrArg Prod.snd ((mulFinEquiv hk).left_inv (g, P.owner c))
        let rc : P.PrivCoin (P.owner c) := Equiv.cast (congrArg P.PrivCoin hown) r_priv
        let subPre : Fin c.1 → Bool := fun j =>
          pre ⟨g.1 * P.C + j.1, by
            have hj := j.isLt; have hc := c.isLt; have hi := idx.isLt
            have hmul : g.1 * P.C + c.1 = idx.1 := congrArg Fin.val ((mulFinEquiv hC).right_inv idx)
            omega⟩
        P.step (r_pub g).2 c (fun ℓ => x_p (finAdd ℓ (r_pub g).1)) rc subPre
      else
        False.elim (Nat.not_lt_zero idx.1 (Nat.lt_of_lt_of_eq idx.isLt
          (by rw [Nat.eq_zero_of_not_pos hC, mul_zero])))
    out := fun r_pub τ =>
      if hC : 0 < P.C then
        mapProbDist agg (prodSeqProbDist Bool t fun g => P.out (r_pub g).2 (sliceTranscript hC τ g))
      else
        mapProbDist agg (prodSeqProbDist Bool t fun g => P.out (r_pub g).2 (fun c =>
          False.elim (Nat.not_lt_zero c.1 (Nat.lt_of_lt_of_eq c.isLt (Nat.eq_zero_of_not_pos hC))))) }

-- Averaging a product of `t` independent channels over `prodSeqProbDist`.
private theorem bind_prodSeq_map_prodSeq {ω β γ : Type*} [Fintype ω] [Fintype β] [Fintype γ]
    [DecidableEq γ] (t : Nat) (Dω : Fin t → ProbDist ω)
    (F : Fin t → ω → ProbDist β) (agg : (Fin t → β) → γ) :
    bindProbDist (prodSeqProbDist ω t Dω)
      (fun ws => mapProbDist agg (prodSeqProbDist β t fun g => F g (ws g))) =
      mapProbDist agg (prodSeqProbDist β t fun g => bindProbDist (Dω g) (F g)) := by
  ext c; unfold bindProbDist mapProbDist; dsimp only
  simp_rw [prodSeqProbDist_p_eq, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun zs _ => ?_
  by_cases hagg : agg zs = c
  · simp only [hagg, ↓reduceIte]
    have hswap : ∑ ws : Fin t → ω, (∏ g : Fin t, (Dω g).p (ws g)) *
        ∏ g : Fin t, (F g (ws g)).p (zs g) =
        ∑ ws : Fin t → ω, ∏ g : Fin t, (Dω g).p (ws g) * (F g (ws g)).p (zs g) :=
      Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm
    rw [hswap, Fintype.prod_sum (fun g w => (Dω g).p w * (F g w).p (zs g))]
  · simp [hagg]

-- Group-level transcript factorization via `privCoinProtocol_rect`.
private theorem groupRepeat_evalOutDist_eq {k n t : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (P : PubCoinProtocol k (Fin n → Bool)) (agg : (Fin t → Bool) → Bool)
    (Din : Fin t → ProbDist (Fin k → Fin n → Bool)) :
    let P' := groupRepeatPubProtocol hk hn P t agg
    let Dfull := mapProbDist (groupJoinRows hk) (prodSeqProbDist (Fin k → Fin n → Bool) t Din)
    bindProbDist P'.pubDist (fun r_pub => bindProbDist Dfull (P'.fixPub r_pub).evalOutDist) =
      mapProbDist agg (prodSeqProbDist Bool t fun g =>
        bindProbDist (@unifProbDist (Fin n) _ ⟨⟨0, hn⟩⟩) fun v =>
          bindProbDist P.pubDist fun rg =>
            bindProbDist (mapProbDist (shiftVec v) (Din g)) (P.fixPub rg).evalOutDist) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro P' Dfull
  have hstep_congr : ∀ {r_g₁ r_g₂ : P.PubCoin} (_ : r_g₁ = r_g₂) {c₁ c₂ : Fin P.C} (_ : c₁ = c₂)
      {x₁ x₂ : Fin n → Bool} (_ : x₁ = x₂)
      {r₁ : P.PrivCoin (P.owner c₁)} {r₂ : P.PrivCoin (P.owner c₂)} (_ : HEq r₁ r₂)
      {pre₁ : Fin c₁.1 → Bool} {pre₂ : Fin c₂.1 → Bool}
      (_ : ∀ m (hm₁ : m < c₁.1) (hm₂ : m < c₂.1), pre₁ ⟨m, hm₁⟩ = pre₂ ⟨m, hm₂⟩),
      P.step r_g₁ c₁ x₁ r₁ pre₁ = P.step r_g₂ c₂ x₂ r₂ pre₂ := by
    intro r_g₁ r_g₂ hrg c₁ c₂ hc x₁ x₂ hx r₁ r₂ hr pre₁ pre₂ hpre
    subst hrg; subst hc; subst hx; cases eq_of_heq hr; congr 1; funext ⟨m, hm⟩; exact hpre m hm hm
  have heq_rec : ∀ {ι : Type} {f : ι → Type} {a b : ι} (h : a = b) (x : f a), HEq (h ▸ x) x :=
    fun h x => by subst h; rfl
  have heq_rec_symm : ∀ {ι : Type} {f : ι → Type} {a b : ι} (h : a = b) (x : f b),
      HEq (Eq.symm h ▸ x) x := fun h x => by subst h; rfl
  have heq_cast : ∀ {A B : Type} (h : A = B) (x : A), HEq (Equiv.cast h x) x :=
    fun h x => by subst h; rfl
  have hcp_fn : ∀ (a b : Fin k) (hab : a = b) (rp : P.PrivCoin a),
      (P.coinDist a).p rp = (P.coinDist b).p (Equiv.cast (congrArg P.PrivCoin hab) rp) :=
    fun a b hab rp => by subst hab; rfl
  have hsingle_eval : ∀ (r_pub : P'.PubCoin) (xs : Fin t → Fin k → Fin n → Bool),
      (P'.fixPub r_pub).evalOutDist (groupJoinRows hk xs) =
        mapProbDist agg (prodSeqProbDist Bool t fun g =>
          (P.fixPub (r_pub g).2).evalOutDist (shiftVec (r_pub g).1 (xs g))) := fun r_pub xs => by
    by_cases hC : 0 < P.C
    · let eτ : (Fin t → Fin P.C → Bool) ≃ (Fin (t * P.C) → Bool) :=
        { toFun := joinTranscript hC, invFun := sliceTranscript hC,
          left_inv := fun _ => funext fun _ => funext fun _ => by simp [sliceTranscript, joinTranscript],
          right_inv := fun _ => funext fun _ => by simp [joinTranscript, sliceTranscript] }
      have htr_rect : ∀ τ : Fin (t * P.C) → Bool,
          ((P'.fixPub r_pub).prot.transcriptDist (groupJoinRows hk xs)).p τ =
            ∏ g : Fin t, ((P.fixPub (r_pub g).2).prot.transcriptDist
              (shiftVec (r_pub g).1 (xs g))).p (sliceTranscript hC τ g) := fun τ => by
        have hrect := privCoinProtocol_rect (P'.fixPub r_pub).prot (groupJoinRows hk xs) τ
        rw [hrect]; simp_rw [privCoinProtocol_rect]
        rw [← Fintype.prod_equiv (mulFinEquiv hk)
          (fun gi => (P'.fixPub r_pub).prot.partyProb (mulFinEquiv hk gi)
            (groupJoinRows hk xs (mulFinEquiv hk gi)) τ) _ (fun _ => rfl), Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
        let p := mulFinEquiv hk (g, i)
        have hgi_inv : (mulFinEquiv hk).symm p = (g, i) := (mulFinEquiv hk).left_inv (g, i)
        let q : Fin k := ((mulFinEquiv hk).symm p).2
        have hq : q = i := congrArg Prod.snd hgi_inv
        have hty : P'.PrivCoin p = P.PrivCoin i := congrArg P.PrivCoin hq
        let eC : P'.PrivCoin p ≃ P.PrivCoin i := Equiv.cast hty
        have hag_iff : ∀ r_p : P'.PrivCoin p,
            (P'.fixPub r_pub).prot.agrees p (groupJoinRows hk xs p) r_p τ ↔
              (P.fixPub (r_pub g).2).prot.agrees i (shiftVec (r_pub g).1 (xs g) i) (eC r_p)
                (sliceTranscript hC τ g) := fun r_p => by
          constructor
          · intro hagg c hc
            dsimp only [PubCoinProtocol.fixPub] at c hc ⊢
            let idx := mulFinEquiv hC (g, c)
            have hidx_inv : (mulFinEquiv hC).symm idx = (g, c) := (mulFinEquiv hC).left_inv (g, c)
            have hown : (P'.fixPub r_pub).prot.owner idx = p := by
              dsimp only [PubCoinProtocol.fixPub, P', groupRepeatPubProtocol]
              simp only [hC, ↓reduceDIte, hidx_inv, hc, p]
            have hst := hagg idx hown
            dsimp only [PubCoinProtocol.fixPub, P', groupRepeatPubProtocol] at hst
            simp only [hC, ↓reduceDIte, hidx_inv] at hst
            change sliceTranscript hC τ g c =
              P.step (r_pub g).2 c (shiftVec (r_pub g).1 (xs g) i) (hc ▸ eC r_p) _
            have hτ : τ idx = sliceTranscript hC τ g c := by simp [sliceTranscript, idx]
            rw [← hτ, hst]
            refine hstep_congr rfl (congrArg Prod.snd hidx_inv) ?_ ?_ ?_
            · funext ℓ; unfold groupJoinRows shiftVec; rw [hgi_inv]
            · refine HEq.trans (heq_cast _ _) (HEq.trans (heq_rec_symm hown r_p)
                ((heq_cast hty r_p).symm.trans (heq_rec_symm hc (eC r_p)).symm))
            · intro m _ _; dsimp [sliceTranscript, mulFinEquiv]
          · intro hagg idx hown
            dsimp only [PubCoinProtocol.fixPub] at idx hown ⊢
            let gc := (mulFinEquiv hC).symm idx
            have hown' : mulFinEquiv hk (gc.1, P.owner gc.2) = p := by
              dsimp only [P', groupRepeatPubProtocol] at hown; simpa [hC, gc] using hown
            have hpair := (mulFinEquiv hk).injective hown'
            have hg' : gc.1 = g := congrArg Prod.fst hpair
            have haggc := hagg gc.2 (congrArg Prod.snd hpair)
            dsimp only [PubCoinProtocol.fixPub] at haggc
            dsimp only [P', groupRepeatPubProtocol]; simp only [hC, ↓reduceDIte]
            have hτ : τ idx = sliceTranscript hC τ g gc.2 := by
              have hid : idx = mulFinEquiv hC (g, gc.2) := by
                rw [← hg']; exact ((mulFinEquiv hC).right_inv idx).symm
              rw [hid]; rfl
            rw [hτ, haggc]
            refine hstep_congr (congrArg (fun u => (r_pub u).2) hg'.symm) rfl ?_ ?_ ?_
            · funext ℓ; unfold groupJoinRows shiftVec; rw [hgi_inv, hg']
            · refine HEq.trans (heq_rec_symm (congrArg Prod.snd hpair) (eC r_p))
                (HEq.trans (heq_cast hty r_p) (HEq.symm (HEq.trans (heq_cast _ _) (heq_rec_symm hown r_p))))
            · intro m _ _; exact congrArg τ (Fin.ext (by
                dsimp only [sliceTranscript]; change g.1 * P.C + m = gc.1 * P.C + m; rw [hg']))
        classical
        unfold PrivCoinProtocol.partyProb probEvent
        refine Fintype.sum_equiv eC _ _ fun r_p => ?_
        have hcp : ((P'.fixPub r_pub).prot.coinDist p).p r_p =
            ((P.fixPub (r_pub g).2).prot.coinDist i).p (eC r_p) := hcp_fn q i hq r_p
        have hif := hag_iff r_p
        change (if (P'.fixPub r_pub).prot.agrees p (groupJoinRows hk xs p) r_p τ then
            ((P'.fixPub r_pub).prot.coinDist p).p r_p else 0) = _
        by_cases ha : (P'.fixPub r_pub).prot.agrees p (groupJoinRows hk xs p) r_p τ
        · simp only [ha, hif.mp ha, ↓reduceIte, hcp]
        · have hna : ¬ (P.fixPub (r_pub g).2).prot.agrees i (shiftVec (r_pub g).1 (xs g) i)
              (eC r_p) (sliceTranscript hC τ g) := fun h => ha (hif.mpr h)
          simp only [ha, hna, ↓reduceIte]
      ext b
      dsimp only [PubCoinProtocol.fixPub, P', groupRepeatPubProtocol]
      unfold PrivProtocolWithOut.evalOutDist bindProbDist mapProbDist
      dsimp only; simp only [hC, ↓reduceDIte]
      calc ∑ τ : Fin (t * P.C) → Bool,
              ((P'.fixPub r_pub).prot.transcriptDist (groupJoinRows hk xs)).p τ * ∑ zs : Fin t → Bool,
                (if agg zs = b then (prodSeqProbDist Bool t fun g =>
                  P.out (r_pub g).2 (sliceTranscript hC τ g)).p zs else 0)
          = ∑ ts : Fin t → Fin P.C → Bool,
              (∏ g : Fin t, ((P.fixPub (r_pub g).2).prot.transcriptDist
                (shiftVec (r_pub g).1 (xs g))).p (ts g)) * ∑ zs : Fin t → Bool,
                (if agg zs = b then (prodSeqProbDist Bool t fun g => P.out (r_pub g).2 (ts g)).p zs else 0) :=
            (Fintype.sum_equiv eτ _ _ fun ts => by
              have hts : ∀ g, sliceTranscript hC (eτ ts) g = ts g := fun g => congrFun (eτ.left_inv ts) g
              have htr := (htr_rect (eτ ts)).trans (Finset.prod_congr rfl fun g _ =>
                congrArg (((P.fixPub (r_pub g).2).prot.transcriptDist (shiftVec (r_pub g).1 (xs g))).p) (hts g))
              refine congr (congrArg (· * ·) htr.symm) (Finset.sum_congr rfl fun zs _ => ?_)
              simp_rw [prodSeqProbDist_p_eq]
              exact congrArg (fun x => if agg zs = b then x else 0) (Finset.prod_congr rfl fun g _ =>
                congrArg (fun τg => (P.out (r_pub g).2 τg).p (zs g)) (hts g).symm)).symm
        _ = ∑ zs : Fin t → Bool, (if agg zs = b then (prodSeqProbDist Bool t fun g =>
              (P.fixPub (r_pub g).2).evalOutDist (shiftVec (r_pub g).1 (xs g))).p zs else 0) := by
            simp_rw [prodSeqProbDist_p_eq, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun zs _ => ?_
            by_cases hagg : agg zs = b
            · simp only [hagg, ↓reduceIte]
              have hterm : ∀ ts : Fin t → Fin P.C → Bool,
                  (∏ g : Fin t, ((P.fixPub (r_pub g).2).prot.transcriptDist
                    (shiftVec (r_pub g).1 (xs g))).p (ts g)) *
                    ∏ g : Fin t, (P.out (r_pub g).2 (ts g)).p (zs g) =
                    ∏ g : Fin t, ((P.fixPub (r_pub g).2).prot.transcriptDist
                      (shiftVec (r_pub g).1 (xs g))).p (ts g) * (P.out (r_pub g).2 (ts g)).p (zs g) :=
                fun _ => (Finset.prod_mul_distrib).symm
              simp_rw [hterm]
              exact (Fintype.prod_sum fun (g : Fin t) (τ_g : Fin P.C → Bool) =>
                ((P.fixPub (r_pub g).2).prot.transcriptDist (shiftVec (r_pub g).1 (xs g))).p τ_g *
                  (P.out (r_pub g).2 τ_g).p (zs g)).symm
            · simp [hagg]
    · have hC0 : P.C = 0 := Nat.eq_zero_of_not_pos hC
      have hC'0 : (P'.fixPub r_pub).prot.C = 0 := by change t * P.C = 0; rw [hC0, mul_zero]
      have hSubL := pi_fin_zero_subsingleton (m := (P'.fixPub r_pub).prot.C) (α := Bool) hC'0
      have hSubR := pi_fin_zero_subsingleton (m := P.C) (α := Bool) hC0
      let τ0L : Fin (P'.fixPub r_pub).prot.C → Bool :=
        fun idx => False.elim (Nat.not_lt_zero idx.1 (Nat.lt_of_lt_of_eq idx.isLt hC'0))
      let τ0R : Fin P.C → Bool := fun c => False.elim (Nat.not_lt_zero c.1 (Nat.lt_of_lt_of_eq c.isLt hC0))
      rw [PrivProtocolWithOut.evalOutDist, @bindProbDist_subsingleton _ _ _ _ hSubL _ _ τ0L]
      dsimp only [PubCoinProtocol.fixPub, P', groupRepeatPubProtocol]; simp only [hC, ↓reduceDIte]
      congr 2; ext g; rw [PrivProtocolWithOut.evalOutDist, @bindProbDist_subsingleton _ _ _ _ hSubR _ _ τ0R]
  let Dpair : Fin t → ProbDist ((Fin n × P.PubCoin) × (Fin k → Fin n → Bool)) := fun g =>
    prodProbDist (prodProbDist (unifProbDist (Fin n)) P.pubDist) (Din g)
  have hL : bindProbDist P'.pubDist (fun r_pub => bindProbDist Dfull (P'.fixPub r_pub).evalOutDist) =
      bindProbDist (prodSeqProbDist _ t Dpair) (fun ws =>
        mapProbDist agg (prodSeqProbDist Bool t fun g =>
          (P.fixPub (ws g).1.2).evalOutDist (shiftVec (ws g).1.1 (ws g).2))) := by
    ext b; unfold bindProbDist Dfull; dsimp only
    simp_rw [sum_mapProbDist_mul, hsingle_eval, Finset.mul_sum]
    change ∑ r_pub : Fin t → Fin n × P.PubCoin, ∑ xs : Fin t → Fin k → Fin n → Bool,
        (iidProbDist (Fin n × P.PubCoin) t (prodProbDist (unifProbDist (Fin n)) P.pubDist)).p r_pub *
          ((prodSeqProbDist (Fin k → Fin n → Bool) t Din).p xs * (mapProbDist agg
            (prodSeqProbDist Bool t fun g => (P.fixPub (r_pub g).2).evalOutDist
              (shiftVec (r_pub g).1 (xs g)))).p b) = _
    let eW : ((Fin t → Fin n × P.PubCoin) × (Fin t → Fin k → Fin n → Bool)) ≃
        (Fin t → (Fin n × P.PubCoin) × (Fin k → Fin n → Bool)) :=
      { toFun := fun pr g => (pr.1 g, pr.2 g), invFun := fun ws => (fun g => (ws g).1, fun g => (ws g).2),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type (f := fun pr : (Fin t → Fin n × P.PubCoin) × (Fin t → Fin k → Fin n → Bool) =>
      (iidProbDist (Fin n × P.PubCoin) t (prodProbDist (unifProbDist (Fin n)) P.pubDist)).p pr.1 *
        ((prodSeqProbDist (Fin k → Fin n → Bool) t Din).p pr.2 * (mapProbDist agg
          (prodSeqProbDist Bool t fun g => (P.fixPub (pr.1 g).2).evalOutDist
            (shiftVec (pr.1 g).1 (pr.2 g)))).p b))]
    refine Fintype.sum_equiv eW _ _ fun pr => ?_
    have hp : (iidProbDist (Fin n × P.PubCoin) t (prodProbDist (unifProbDist (Fin n)) P.pubDist)).p pr.1 *
        (prodSeqProbDist (Fin k → Fin n → Bool) t Din).p pr.2 =
        (prodSeqProbDist _ t Dpair).p (eW pr) := by
      rw [← prodSeqProbDist_const_eq_iid, prodSeqProbDist_p_eq, prodSeqProbDist_p_eq,
        prodSeqProbDist_p_eq, ← Finset.prod_mul_distrib]; rfl
    rw [← mul_assoc, hp]; rfl
  have hbind := bind_prodSeq_map_prodSeq t Dpair
    (fun _ w => (P.fixPub w.1.2).evalOutDist (shiftVec w.1.1 w.2)) agg
  rw [hL, hbind]
  congr 2; ext g b
  dsimp only [Dpair]; unfold bindProbDist prodProbDist; dsimp only
  simp_rw [sum_mapProbDist_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

-- Helper: `meMultiDist0 (t * k) n j` pushes forward from `t` copies of `meMultiDist0 k n j`.
private theorem meMultiDist0_groupRepeat {k n t : Nat} (hk : 1 ≤ k) (j : Fin n) :
    mapProbDist (groupJoinRows hk)
      (prodSeqProbDist (Fin k → Fin n → Bool) t (fun _ => meMultiDist0 k n j)) =
      meMultiDist0 (t * k) n j := by
  ext row
  have hsingle : ∀ (m : Nat) (x : Fin m → Fin n → Bool),
      (meMultiDist0 m n j).p x = if (∀ i, x i j = false) then ((2 : ℝ) ^ (m * (n - 1)))⁻¹ else 0 := fun m x => by
    unfold meMultiDist0
    rw [mapProbDist_equiv_p (flipCol m n), prodSeqProbDist_p_eq,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hjv : (meColDist0 m n j j).p ((flipCol m n).symm x j) = if (∀ i, x i j = false) then (1 : ℝ) else 0 := by
      unfold meColDist0 diracProbDist; simp only [↓reduceIte]
      have hiff : ((flipCol m n).symm x j = meZeroInput m) ↔ ∀ i, x i j = false :=
        ⟨fun h i => congrFun h i, fun h => funext h⟩
      simp only [hiff]
    have hrest : ∏ ℓ ∈ Finset.univ.erase j, (meColDist0 m n j ℓ).p ((flipCol m n).symm x ℓ) =
        ((2 : ℝ) ^ (m * (n - 1)))⁻¹ := by
      have hc : ∏ ℓ ∈ Finset.univ.erase j, (meColDist0 m n j ℓ).p ((flipCol m n).symm x ℓ) =
          ∏ _ℓ ∈ Finset.univ.erase j, ((2 : ℝ) ^ m : ℝ)⁻¹ :=
        Finset.prod_congr rfl fun ℓ hℓ => by simp [meColDist0, (Finset.mem_erase.mp hℓ).1, unifProbDist]
      rw [hc, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, inv_pow, ← pow_mul]
    rw [hjv, hrest]; split_ifs <;> simp
  let eG : (Fin t → Fin k → Fin n → Bool) ≃ (Fin (t * k) → Fin n → Bool) :=
    { toFun := groupJoinRows hk, invFun := fun r g i => r (mulFinEquiv hk (g, i)),
      left_inv := fun _ => by funext g i; simp [groupJoinRows],
      right_inv := fun _ => by funext p; simp [groupJoinRows] }
  change (mapProbDist eG _).p row = _
  rw [mapProbDist_equiv_p eG, prodSeqProbDist_p_eq, hsingle]
  simp_rw [hsingle]
  by_cases hrow : ∀ p : Fin (t * k), row p j = false
  · have hxs : ∀ g : Fin t, ∀ i : Fin k, eG.symm row g i j = false := fun g i => hrow _
    have hLHS : ∏ g : Fin t, (if ∀ i : Fin k, eG.symm row g i j = false then ((2 : ℝ) ^ (k * (n - 1)))⁻¹ else 0) =
        ((2 : ℝ) ^ (t * k * (n - 1)))⁻¹ := by
      calc ∏ g : Fin t, (if ∀ i : Fin k, eG.symm row g i j = false then ((2 : ℝ) ^ (k * (n - 1)))⁻¹ else 0)
          = ∏ _g : Fin t, ((2 : ℝ) ^ (k * (n - 1)))⁻¹ := Finset.prod_congr rfl fun g _ => by
              by_cases hc : ∀ i : Fin k, eG.symm row g i j = false
              · simp only [hc, implies_true, ↓reduceIte]
              · exact absurd (hxs g) hc
        _ = ((2 : ℝ) ^ (t * k * (n - 1)))⁻¹ := by
            rw [Finset.prod_const, Finset.card_fin, inv_pow, ← pow_mul]; congr 2; ring
    by_cases hct : ∀ p : Fin (t * k), row p j = false
    · simp only [hLHS, hct, implies_true, ↓reduceIte]
    · exact absurd hrow hct
  · have hnxs : ¬ ∀ g : Fin t, ∀ i : Fin k, eG.symm row g i j = false := fun h => hrow fun p => by
      have hp := h ((mulFinEquiv hk).symm p).1 ((mulFinEquiv hk).symm p).2
      change row (mulFinEquiv hk ((mulFinEquiv hk).symm p)) j = false at hp
      rwa [(mulFinEquiv hk).apply_symm_apply p] at hp
    push Not at hnxs; rcases hnxs with ⟨g₀, i₀, hi₀⟩
    have hZ : ∏ g : Fin t, (if ∀ i : Fin k, eG.symm row g i j = false then
        ((2 : ℝ) ^ (k * (n - 1)))⁻¹ else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ g₀) (by
      by_cases hc : ∀ i : Fin k, eG.symm row g₀ i j = false
      · exact absurd (hc i₀) hi₀
      · simp only [hc, ↓reduceIte])
    simp only [hZ, hrow, ↓reduceIte]

-- Helper: `meMultiDist1 (t * k) n` pushes forward from `t` copies of `meMultiDist1 k n`.
private theorem meMultiDist1_groupRepeat {k n t : Nat} (hk : 1 ≤ k) :
    mapProbDist (groupJoinRows hk)
      (prodSeqProbDist (Fin k → Fin n → Bool) t (fun _ => meMultiDist1 k n)) =
      meMultiDist1 (t * k) n := by
  let eG : (Fin t → Fin k → Fin n → Bool) ≃ (Fin (t * k) → Fin n → Bool) :=
    { toFun := groupJoinRows hk, invFun := fun r g i => r (mulFinEquiv hk (g, i)),
      left_inv := fun _ => by funext g i; simp [groupJoinRows],
      right_inv := fun _ => by funext p; simp [groupJoinRows] }
  ext row; change (mapProbDist eG _).p row = _
  rw [mapProbDist_equiv_p eG, prodSeqProbDist_p_eq]
  simp only [meMultiDist1, unifProbDist, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const, Finset.card_fin, inv_pow, ← pow_mul]
  congr 2; ring

-- Single-group `B = 0` bit distribution induced by uniform shift `V` and public coin `rg`.
private noncomputable def groupBit0 {k n : Nat} (P : PubCoinProtocol k (Fin n → Bool))
    (j : Fin n) : ProbDist Bool :=
  letI : Nonempty (Fin n) := ⟨j⟩
  bindProbDist (unifProbDist (Fin n)) fun v =>
    bindProbDist P.pubDist fun rg =>
      bindProbDist (mapProbDist (shiftVec v) (meMultiDist0 k n j)) (P.fixPub rg).evalOutDist

-- Single-group `B = 1` bit distribution induced by uniform shift `V` and public coin `rg`.
private noncomputable def groupBit1 {k n : Nat} (hn : 1 ≤ n)
    (P : PubCoinProtocol k (Fin n → Bool)) : ProbDist Bool :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  bindProbDist (unifProbDist (Fin n)) fun v =>
    bindProbDist P.pubDist fun rg =>
      bindProbDist (mapProbDist (shiftVec v) (meMultiDist1 k n)) (P.fixPub rg).evalOutDist

private theorem groupBit0_p_true {k n : Nat}
    (P : PubCoinProtocol k (Fin n → Bool)) (j : Fin n) :
    (groupBit0 P j).p true = (n : ℝ)⁻¹ * ∑ u : Fin n, meMultiErr₀ P u := by
  have : Nonempty (Fin n) := ⟨j⟩
  unfold groupBit0 bindProbDist unifProbDist; dsimp only
  simp_rw [mapProbDist_shiftVec_dist0 j, Fintype.card_fin]
  rw [← Finset.mul_sum]
  have hsub : ∑ v : Fin n, ∑ rg : P.PubCoin, P.pubDist.p rg *
      (∑ x, (meMultiDist0 k n (finSub j v)).p x * ((P.fixPub rg).evalOutDist x).p true) =
      ∑ u : Fin n, meMultiErr₀ P u :=
    Fintype.sum_equiv (finSubLeftEquiv j) _ (fun u => meMultiErr₀ P u) fun _ =>
      Finset.sum_congr rfl fun _ _ => by congr 1; unfold privMultiErr₀; rw [probEvent_bool_ne_false]; rfl
  rw [hsub]

private theorem groupBit1_p_false {k n : Nat} (hn : 1 ≤ n)
    (P : PubCoinProtocol k (Fin n → Bool)) :
    (groupBit1 hn P).p false = meMultiErr₁ P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold groupBit1 bindProbDist unifProbDist; dsimp only
  simp_rw [mapProbDist_shiftVec_dist1, Fintype.card_fin]
  rw [← Finset.mul_sum]
  have hc : ∀ v : Fin n, ∑ rg : P.PubCoin, P.pubDist.p rg *
      (∑ x, (meMultiDist1 k n).p x * ((P.fixPub rg).evalOutDist x).p false) = meMultiErr₁ P :=
    fun _ => Finset.sum_congr rfl fun _ _ => by unfold privMultiErr₁; rw [probEvent_bool_ne_true]; rfl
  have hsum : ∑ v : Fin n, ∑ rg : P.PubCoin, P.pubDist.p rg *
      ∑ x, (meMultiDist1 k n).p x * ((P.fixPub rg).evalOutDist x).p false = (n : ℝ) * meMultiErr₁ P := by
    calc _ = ∑ _v : Fin n, meMultiErr₁ P := Finset.sum_congr rfl fun v _ => hc v
      _ = (n : ℝ) * meMultiErr₁ P := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private theorem groupRepeat_err0_eq {k n t : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (P : PubCoinProtocol k (Fin n → Bool)) (agg : (Fin t → Bool) → Bool) (j : Fin n) :
    meMultiErr₀ (groupRepeatPubProtocol hk hn P t agg) j =
      probEvent (iidProbDist Bool t (groupBit0 P j)) (fun z => agg z ≠ false) := by
  let P' := groupRepeatPubProtocol hk hn P t agg
  have hbind : meMultiErr₀ P' j = probEvent (bindProbDist P'.pubDist fun r_pub =>
      bindProbDist (meMultiDist0 (t * k) n j) (P'.fixPub r_pub).evalOutDist) (fun b => b ≠ false) := by
    unfold meMultiErr₀ privMultiErr₀; simp_rw [probEvent_bool_ne_false]; rfl
  have hf := groupRepeat_evalOutDist_eq hk hn P agg (fun _ => meMultiDist0 k n j)
  rw [meMultiDist0_groupRepeat hk j] at hf
  rw [hbind, hf, probEvent_mapProbDist, prodSeqProbDist_const_eq_iid]; rfl

private theorem groupRepeat_err1_eq {k n t : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (P : PubCoinProtocol k (Fin n → Bool)) (agg : (Fin t → Bool) → Bool) :
    meMultiErr₁ (groupRepeatPubProtocol hk hn P t agg) =
      probEvent (iidProbDist Bool t (groupBit1 hn P)) (fun z => agg z ≠ true) := by
  let P' := groupRepeatPubProtocol hk hn P t agg
  have hbind : meMultiErr₁ P' = probEvent (bindProbDist P'.pubDist fun r_pub =>
      bindProbDist (meMultiDist1 (t * k) n) (P'.fixPub r_pub).evalOutDist) (fun b => b ≠ true) := by
    unfold meMultiErr₁ privMultiErr₁; simp_rw [probEvent_bool_ne_true]; rfl
  have hf := groupRepeat_evalOutDist_eq hk hn P agg (fun _ => meMultiDist1 k n)
  rw [meMultiDist1_groupRepeat hk] at hf
  rw [hbind, hf, probEvent_mapProbDist, prodSeqProbDist_const_eq_iid]; rfl

/-- **`Prop 11`** (Dinur `TR23-084` Proposition 11 — Amplifying Constant Success Probability):
from any public-coin `ME_{k,n}` protocol `P` (`1 ≤ k`, `1 ≤ n`) with `∀ j, meMultiErr P j ≤ δ`
(`δ < 1 / 2`) and any `t : Nat` (`1 ≤ t`), there is a public-coin protocol `P'` for `ME_{t*k, n}`
with `P'.C = t * P.C` and `∀ j, meMultiErr P' j ≤ Real.exp (-2 * (1 / 2 - δ) ^ 2 * t)`. -/
theorem prop11_amp_const_err {k n t : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n) (ht : 1 ≤ t)
    (P : PubCoinProtocol k (Fin n → Bool)) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hδ : ∀ j : Fin n, meMultiErr P j ≤ δ) :
    ∃ P' : PubCoinProtocol (t * k) (Fin n → Bool),
      P'.C = t * P.C ∧ ∀ j : Fin n, meMultiErr P' j ≤ Real.exp (-2 * (1 / 2 - δ) ^ 2 * (t : ℝ)) := by
  have _ := ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let α₀ : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, meMultiErr₀ P j
  let α₁ : ℝ := 1 - meMultiErr₁ P
  let ε : ℝ := 1 / 2 - δ
  have hgap : α₀ + 2 * ε ≤ α₁ := by
    have hmean : (n : ℝ)⁻¹ * ∑ j : Fin n, meMultiErr P j ≤ δ := by
      rw [← div_eq_inv_mul, div_le_iff₀ hn_pos]
      calc ∑ j : Fin n, meMultiErr P j ≤ ∑ _j : Fin n, δ := Finset.sum_le_sum fun j _ => hδ j
        _ = δ * (n : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
    have hsplit : (n : ℝ)⁻¹ * ∑ j : Fin n, meMultiErr P j = (α₀ + meMultiErr₁ P) / 2 := by
      simp_rw [meMultiErr, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      dsimp only [α₀]; field_simp [hn_pos.ne']
    dsimp only [α₁, ε]; linarith
  have hα₀_nn : 0 ≤ α₀ := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun r _ => mul_nonneg (P.pubDist.nonneg r) (probEvent_nonneg _ _))
  have hα₁_le1 : α₁ ≤ 1 := by
    have hnn : 0 ≤ meMultiErr₁ P := Finset.sum_nonneg fun r _ =>
      mul_nonneg (P.pubDist.nonneg r) (probEvent_nonneg _ _)
    linarith
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let agg : (Fin t → Bool) → Bool := fun z =>
    decide ((t : ℝ) * (α₀ + ε) < (hitCount (fun g f => f g) z : ℝ))
  let P' := groupRepeatPubProtocol hk hn P t agg
  refine ⟨P', rfl, fun j => ?_⟩
  rw [meMultiErr, groupRepeat_err0_eq hk hn P agg j, groupRepeat_err1_eq hk hn P agg]
  have herr0_le : probEvent (iidProbDist Bool t (groupBit0 P j)) (fun z => agg z ≠ false) ≤
      Real.exp (-2 * ε ^ 2 * (t : ℝ)) := by
    have hm : probEvent (iidProbDist Bool t (groupBit0 P j)) (fun z => agg z ≠ false) ≤
        probEvent (iidProbDist Bool t (groupBit0 P j))
          (fun z => (α₀ + ε) * (t : ℝ) ≤ (hitCount (fun g f => f g) z : ℝ)) :=
      probEvent_mono _ fun z hz => by
        dsimp only [agg] at hz
        linarith [show (t : ℝ) * (α₀ + ε) < (hitCount (fun g f => f g) z : ℝ) by simpa using hz]
    have hAll : HasAllSubsetProdBound (iidProbDist Bool t (groupBit0 P j))
        (fun g (z : Fin t → Bool) => z g) α₀ := by
      have h := iid_hasAllSubsetProdBound (n := t) (groupBit0 P j) (fun _ b => b = true) (δ := α₀) hα₀_nn (fun _ => by
        unfold probEvent; rw [Fintype.sum_bool]; simp [groupBit0_p_true P j]; dsimp only [α₀]; exact le_rfl)
      have hfun : (fun g (z : Fin t → Bool) => decide (z g = true)) = (fun g z => z g) := by
        funext g z; cases z g <;> rfl
      rwa [hfun] at h
    have hup := ik10_hoeffding_upper (iidProbDist Bool t (groupBit0 P j))
      (fun g (z : Fin t → Bool) => z g) (γ := α₀ + ε) (δ := α₀) hα₀_nn (by linarith) (by linarith) hAll
    rw [show ((α₀ + ε) - α₀) ^ 2 = ε ^ 2 by ring] at hup
    exact le_trans hm hup
  have herr1_le : probEvent (iidProbDist Bool t (groupBit1 hn P)) (fun z => agg z ≠ true) ≤
      Real.exp (-2 * ε ^ 2 * (t : ℝ)) := by
    have hm : probEvent (iidProbDist Bool t (groupBit1 hn P)) (fun z => agg z ≠ true) ≤
        probEvent (iidProbDist Bool t (groupBit1 hn P))
          (fun z => (hitCount (fun g f => f g) z : ℝ) ≤ (α₀ + ε) * (t : ℝ)) :=
      probEvent_mono _ fun z hz => by
        dsimp only [agg] at hz
        linarith [show ¬ ((t : ℝ) * (α₀ + ε) < (hitCount (fun g f => f g) z : ℝ)) by simpa using hz]
    have h1_nn : 0 ≤ 1 - α₁ := by
      have hnn : 0 ≤ meMultiErr₁ P := Finset.sum_nonneg fun r _ =>
        mul_nonneg (P.pubDist.nonneg r) (probEvent_nonneg _ _)
      dsimp only [α₁]; linarith
    have hComp : HasAllSubsetProdBound (iidProbDist Bool t (groupBit1 hn P))
        (fun g (z : Fin t → Bool) => !z g) (1 - α₁) := by
      have h := iid_hasAllSubsetProdBound (n := t) (groupBit1 hn P) (fun _ b => b = false) (δ := 1 - α₁) h1_nn
        (fun _ => by unfold probEvent; rw [Fintype.sum_bool]; simp [groupBit1_p_false hn P]; dsimp only [α₁]; linarith)
      have hfun : (fun g (z : Fin t → Bool) => decide (z g = false)) = (fun g z => !z g) := by
        funext g z; cases z g <;> rfl
      rwa [hfun] at h
    have hlo := ik10_hoeffding_lower (iidProbDist Bool t (groupBit1 hn P))
      (fun g (z : Fin t → Bool) => z g) (γ := α₀ + ε) (δ := α₁) (by linarith) (by linarith) hα₁_le1 hComp
    have hexp : Real.exp (-2 * (α₁ - (α₀ + ε)) ^ 2 * (t : ℝ)) ≤
        Real.exp (-2 * ε ^ 2 * (t : ℝ)) := Real.exp_le_exp.mpr (by
      have hdiff_ge : ε ≤ α₁ - (α₀ + ε) := by linarith
      have hsq : ε ^ 2 ≤ (α₁ - (α₀ + ε)) ^ 2 := by nlinarith
      nlinarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t])
    exact le_trans hm (le_trans hlo hexp)
  linarith

-- Elementary log-bound for `480 ≤ n`: `48 * Nat.clog 2 n ≤ n`.
private theorem mul48_clog2_le {n : Nat} (hn : 480 ≤ n) : 48 * Nat.clog 2 n ≤ n := by
  by_cases h512 : n ≤ 512
  · have hclog : Nat.clog 2 n ≤ 9 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega)
    omega
  · have hclog_ge : 10 ≤ Nat.clog 2 n := by
      by_contra hlt9; have hnle : n ≤ 2 ^ 9 := (Nat.clog_le_iff_le_pow (by norm_num)).mp (by omega); omega
    have hstep : ∀ m : Nat, 10 ≤ m → 48 * m ≤ 2 ^ (m - 1) + 1 := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
          have hpow : 48 ≤ 2 ^ (m - 1) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 6 ≤ m - 1 by omega))
          rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']; omega
    have hklt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hnot; have hle : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr (not_lt.mp hnot); omega
    have h48 := hstep (Nat.clog 2 n) hclog_ge; omega

/-- **`Prop 12`** (Dinur `TR23-084` Proposition 12 — Linear `C_v(Π) ≥ Ω(n)` for Any Constant
Error `δ < 1 / 2`): for `1 ≤ k`, `480 ≤ n`, and `∀ j, meMultiErr P j ≤ δ` (`δ < 1 / 2`),
taking `t := Nat.ceil (6 / (1 / 2 - δ) ^ 2) + 1` gives
`(n : ℝ) / (48 * (t : ℝ)) ≤ (P.C : ℝ)`. -/
theorem prop12_pub_cost_lb_const_err {k n : Nat} (hk : 1 ≤ k) (hn : 480 ≤ n)
    (P : PubCoinProtocol k (Fin n → Bool)) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hδ : ∀ j : Fin n, meMultiErr P j ≤ δ) :
    let t := Nat.ceil (6 / (1 / 2 - δ) ^ 2) + 1
    (n : ℝ) / (48 * (t : ℝ)) ≤ (P.C : ℝ) := by
  intro t
  have hε_pos : 0 < 1 / 2 - δ := by linarith
  have ht2 : 2 ≤ t := Nat.succ_le_succ (Nat.ceil_pos.mpr (by positivity))
  have ht1 : 1 ≤ t := by omega
  obtain ⟨P', hC', herr'⟩ := prop11_amp_const_err hk (by omega) ht1 P hδ_lt hδ
  have hexp_le : Real.exp (-2 * (1 / 2 - δ) ^ 2 * (t : ℝ)) ≤ 1 / 2304 := by
    have hceil : 6 / (1 / 2 - δ) ^ 2 ≤ (t : ℝ) := by
      have hc := Nat.le_ceil (6 / (1 / 2 - δ) ^ 2)
      have : (Nat.ceil (6 / (1 / 2 - δ) ^ 2) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have h12 : -2 * (1 / 2 - δ) ^ 2 * (t : ℝ) ≤ -12 := by
      have hm := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ (1 / 2 - δ) ^ 2)
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hε_pos.ne')] at hm; linarith
    have h2e : (2 : ℝ) ^ 12 ≤ Real.exp 12 := by
      calc (2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 :=
            pow_le_pow_left₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9).le 12
        _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; ring_nf
    calc Real.exp (-2 * (1 / 2 - δ) ^ 2 * (t : ℝ)) ≤ Real.exp (-12) := Real.exp_le_exp.mpr h12
      _ = (Real.exp 12)⁻¹ := Real.exp_neg 12
      _ ≤ ((2 : ℝ) ^ 12)⁻¹ := inv_anti₀ (by norm_num) h2e
      _ ≤ 1 / 2304 := by norm_num
  have hk2 : 2 ≤ t * k := by nlinarith
  have h10 := prop10_pub_cost_lb_small_err hk2 (by omega) P'
    (by norm_num : (0 : ℝ) ≤ 1 / 2304) (fun j => le_trans (herr' j) hexp_le)
  have hsqrt_le : 2 * Real.sqrt (2 * Real.sqrt (1 / 2304) + 1 / 6) ≤ 11 / 12 := by
    rw [show Real.sqrt (1 / 2304 : ℝ) = 1 / 48 from by
        rw [show (1 / 2304 : ℝ) = (1 / 48) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show 2 * ((1 : ℝ) / 48) + 1 / 6 = 5 / 24 by norm_num]
    calc 2 * Real.sqrt (5 / 24)
        = Real.sqrt (4 * (5 / 24)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
              show Real.sqrt 4 = 2 from by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ Real.sqrt ((11 / 12) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 11 / 12 := Real.sqrt_sq (by norm_num)
  have hclog : (Nat.clog 2 n : ℝ) ≤ (n : ℝ) / 48 := by
    have hnat : (48 * Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast mul48_clog2_le hn
    linarith
  have hlin : (n : ℝ) / 48 ≤ (P'.C : ℝ) := by nlinarith
  have hC_cast : (P'.C : ℝ) = (t : ℝ) * (P.C : ℝ) := by exact_mod_cast hC'
  rw [hC_cast] at hlin
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  rw [div_le_iff₀ (by positivity)]; linarith

-- Exact monotonicity `(9/4 : ℝ) ≤ ((m + 1 : ℝ) / m)^m` for `2 ≤ m` via Bernoulli (`[E-DIN23-2]`).
private theorem monotone_one_add_inv_pow {m : Nat} (hm : 2 ≤ m) :
    (9 / 4 : ℝ) ≤ ((m + 1 : ℝ) / (m : ℝ)) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1pos : (0 : ℝ) < (m + 1 : ℝ) := by linarith
      let a : ℝ := -1 / (m + 1 : ℝ) ^ 2
      have ha2 : -2 ≤ a := by dsimp only [a]; rw [neg_div, neg_le_neg_iff, div_le_iff₀ (pow_pos hm1pos 2)]; nlinarith
      have hbern : 1 + (m : ℝ) * a ≤ (1 + a) ^ m := one_add_mul_le_pow ha2 m
      have hprod_eq : (1 + a) * ((m + 1 : ℝ) / (m : ℝ)) = (m + 2 : ℝ) / (m + 1 : ℝ) := by
        dsimp only [a]; field_simp [hmpos.ne', hm1pos.ne']; ring
      have hstep : 1 ≤ ((m + 2 : ℝ) / (m + 1 : ℝ)) * (1 + (m : ℝ) * a) := by
        calc (1 : ℝ) = (m + 1 : ℝ) ^ 3 / (m + 1 : ℝ) ^ 3 := by field_simp [hm1pos.ne']
          _ ≤ ((m + 2 : ℝ) * ((m + 1 : ℝ) ^ 2 - (m : ℝ))) / (m + 1 : ℝ) ^ 3 :=
              div_le_div_of_nonneg_right (by
                have hdiff : (m + 2 : ℝ) * ((m + 1 : ℝ) ^ 2 - (m : ℝ)) - (m + 1 : ℝ) ^ 3 = 1 := by ring
                linarith) (by positivity)
          _ = ((m + 2 : ℝ) / (m + 1 : ℝ)) * (1 + (m : ℝ) * a) := by dsimp only [a]; field_simp [hm1pos.ne']; ring
      have hratio_ge : (1 : ℝ) ≤ ((m + 2 : ℝ) / (m + 1 : ℝ)) * (1 + a) ^ m :=
        le_trans hstep (mul_le_mul_of_nonneg_left hbern (by positivity))
      have hmul : ((m + 1 : ℝ) / (m : ℝ)) ^ m ≤ ((m + 2 : ℝ) / (m + 1 : ℝ)) ^ (m + 1) :=
        calc ((m + 1 : ℝ) / (m : ℝ)) ^ m
            ≤ (((m + 2 : ℝ) / (m + 1 : ℝ)) * (1 + a) ^ m) * ((m + 1 : ℝ) / (m : ℝ)) ^ m :=
              le_mul_of_one_le_left (by positivity) hratio_ge
          _ = ((m + 2 : ℝ) / (m + 1 : ℝ)) * (((1 + a) * ((m + 1 : ℝ) / (m : ℝ))) ^ m) := by rw [mul_assoc, ← mul_pow]
          _ = ((m + 2 : ℝ) / (m + 1 : ℝ)) ^ (m + 1) := by rw [hprod_eq, ← pow_succ']
      have hc : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      simpa [Nat.cast_succ, hc] using le_trans ih hmul

-- Union bound over `Fin t` coordinates for `iidProbDist Bool t D`.
private theorem probEvent_iid_exists_false_le {t : Nat} (D : ProbDist Bool) :
    probEvent (iidProbDist Bool t D) (fun z => ∃ g : Fin t, z g = false) ≤ (t : ℝ) * D.p false := by
  induction t with
  | zero => simp only [Nat.cast_zero, zero_mul]; exact le_of_eq (Finset.sum_eq_zero fun _ _ => by simp)
  | succ t ih =>
      let e : (Fin (t + 1) → Bool) ≃ Bool × (Fin t → Bool) :=
        { toFun := fun f => (f 0, fun i => f i.succ), invFun := fun p => Fin.cases p.1 p.2,
          left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl, right_inv := fun ⟨_, _⟩ => rfl }
      have hsplit : probEvent (iidProbDist Bool (t + 1) D) (fun z => ∃ g, z g = false) ≤
          probEvent (iidProbDist Bool (t + 1) D) (fun z => z 0 = false ∨ ∃ g : Fin t, z g.succ = false) :=
        probEvent_mono _ fun z ⟨g, hg⟩ => by
          cases g using Fin.cases with | zero => left; exact hg | succ g => right; exact ⟨g, hg⟩
      have hun := le_trans hsplit (probEvent_or_le (iidProbDist Bool (t + 1) D)
        (fun z => z 0 = false) (fun z => ∃ g : Fin t, z g.succ = false))
      have hhead : probEvent (iidProbDist Bool (t + 1) D) (fun z => z 0 = false) = D.p false := by
        unfold probEvent
        rw [← Fintype.sum_equiv e.symm (fun p => if p.1 = false then D.p p.1 * (iidProbDist Bool t D).p p.2 else 0)
            (fun z => if z 0 = false then (iidProbDist Bool (t + 1) D).p z else 0) (fun _ => rfl),
          Fintype.sum_prod_type, Fintype.sum_bool]
        simp [← Finset.mul_sum, (iidProbDist Bool t D).sum_one]
      have htail : probEvent (iidProbDist Bool (t + 1) D) (fun z => ∃ g : Fin t, z g.succ = false) =
          probEvent (iidProbDist Bool t D) (fun z => ∃ g : Fin t, z g = false) := by
        unfold probEvent
        rw [← Fintype.sum_equiv e.symm (fun p =>
            if ∃ g : Fin t, p.2 g = false then D.p p.1 * (iidProbDist Bool t D).p p.2 else 0)
            (fun z => if ∃ g : Fin t, z g.succ = false then (iidProbDist Bool (t + 1) D).p z else 0)
            (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun tail _ => ?_
        by_cases h : ∃ g : Fin t, tail g = false
        · simp only [h, ↓reduceIte, ← Finset.sum_mul, D.sum_one, one_mul]
        · simp [h]
      rw [hhead, htail] at hun; push_cast; linarith

/-- **`Prop 13`** (Dinur `TR23-084` Proposition 13 — `C_v(Π)` Lower Bound for Error Approaching
`1/2` with Exact `[E-DIN23-2]` Bound `25 / 72 < 49 / 100`):
for `1 ≤ k`, `480 ≤ n`, `0 < γ < 1 / 2`, and `P : PubCoinProtocol k (Fin n → Bool)` with
`∀ j, meMultiErr₀ P j ≤ 1 - γ` and `meMultiErr₁ P ≤ γ / 4`,
`(1 / 2880048 : ℝ) * γ * (n : ℝ) ≤ (P.C : ℝ)`. -/
theorem prop13_pub_cost_lb_near_half {k n : Nat} (hk : 1 ≤ k) (hn : 480 ≤ n)
    (P : PubCoinProtocol k (Fin n → Bool)) {γ : ℝ} (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2)
    (h0 : ∀ j : Fin n, meMultiErr₀ P j ≤ 1 - γ) (h1 : meMultiErr₁ P ≤ γ / 4) :
    ((1 : ℝ) / 2880048) * γ * (n : ℝ) ≤ (P.C : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let m : Nat := Nat.floor (1 / γ)
  have hm2 : 2 ≤ m := Nat.le_floor (by rw [le_div_iff₀ hγ0]; norm_num; linarith)
  have hm_le : (m : ℝ) ≤ 1 / γ := Nat.floor_le (by positivity)
  have hlt_m1 : 1 / γ < (m : ℝ) + 1 := Nat.lt_floor_add_one (1 / γ)
  let agg : (Fin m → Bool) → Bool := fun z => decide (∀ g : Fin m, z g = true)
  let P' := groupRepeatPubProtocol hk (by omega) P m agg
  have herr_le : ∀ j : Fin n, meMultiErr P' j ≤ 49 / 100 := fun j => by
    rw [meMultiErr, groupRepeat_err0_eq hk (by omega) P agg j, groupRepeat_err1_eq hk (by omega) P agg]
    have hD0_le : (groupBit0 P j).p true ≤ 1 - γ := by
      rw [groupBit0_p_true P j]
      calc (n : ℝ)⁻¹ * ∑ u : Fin n, meMultiErr₀ P u
          ≤ (n : ℝ)⁻¹ * ∑ _u : Fin n, (1 - γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => h0 u) (by positivity)
        _ = 1 - γ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have herr0_eq : probEvent (iidProbDist Bool m (groupBit0 P j)) (fun z => agg z ≠ false) =
        (groupBit0 P j).p true ^ m := by
      calc probEvent (iidProbDist Bool m (groupBit0 P j)) (fun z => agg z ≠ false)
          = ∑ z : Fin m → Bool, if z = (fun _ => true) then (iidProbDist Bool m (groupBit0 P j)).p z else 0 := by
            unfold probEvent; refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : z = fun _ => true
            · subst hz; simp [agg]
            · have hnz : ¬ ∀ g : Fin m, z g = true := fun h => hz (funext h)
              simp [agg, hz, hnz]
        _ = (groupBit0 P j).p true ^ m := by
            rw [Finset.sum_eq_single (fun _ => true)]
            · simp [← prodSeqProbDist_const_eq_iid, prodSeqProbDist_p_eq, Finset.prod_const]
            · intro z _ hne; simp [hne]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hpow_le : (groupBit0 P j).p true ^ m ≤ 4 / 9 := by
      have hmono := pow_le_pow_left₀ ((groupBit0 P j).nonneg true) hD0_le m
      have hfrac : 1 - γ ≤ (m : ℝ) / ((m : ℝ) + 1) := by
        have hinv : 1 < γ * ((m : ℝ) + 1) := by
          calc (1 : ℝ) = γ * (1 / γ) := (mul_div_cancel₀ 1 hγ0.ne').symm
            _ < γ * ((m : ℝ) + 1) := mul_lt_mul_of_pos_left hlt_m1 hγ0
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have h2 := pow_le_pow_left₀ (by linarith) hfrac m
      have hinv_pow : ((m : ℝ) / ((m : ℝ) + 1)) ^ m ≤ 4 / 9 := by
        rw [show ((m : ℝ) / ((m : ℝ) + 1)) ^ m = (((m : ℝ) + 1) / (m : ℝ))⁻¹ ^ m by rw [inv_div], inv_pow]
        linarith [inv_anti₀ (by norm_num) (monotone_one_add_inv_pow hm2)]
      exact le_trans hmono (le_trans h2 hinv_pow)
    have herr1_le : probEvent (iidProbDist Bool m (groupBit1 (by omega) P)) (fun z => agg z ≠ true) ≤ 1 / 4 := by
      have hmono : probEvent (iidProbDist Bool m (groupBit1 (by omega) P)) (fun z => agg z ≠ true) ≤
          probEvent (iidProbDist Bool m (groupBit1 (by omega) P)) (fun z => ∃ g : Fin m, z g = false) :=
        probEvent_mono _ fun z hz => by
          dsimp only [agg] at hz
          have hn : ¬ ∀ g : Fin m, z g = true := by simpa using hz
          push Not at hn; rcases hn with ⟨g, hg⟩; exact ⟨g, Bool.eq_false_iff.mpr hg⟩
      calc probEvent (iidProbDist Bool m (groupBit1 (by omega) P)) (fun z => agg z ≠ true)
          ≤ (m : ℝ) * (groupBit1 (by omega) P).p false := le_trans hmono (probEvent_iid_exists_false_le _)
        _ ≤ (1 / γ) * (γ / 4) := by
            have h1nn : 0 ≤ meMultiErr₁ P :=
              Finset.sum_nonneg fun r _ => mul_nonneg (P.pubDist.nonneg r) (probEvent_nonneg _ _)
            rw [groupBit1_p_false (by omega) P]; exact mul_le_mul hm_le h1 h1nn (by positivity)
        _ = 1 / 4 := by field_simp [hγ0.ne']
    rw [herr0_eq]; linarith
  have hk' : 1 ≤ m * k := by nlinarith
  have h12 := prop12_pub_cost_lb_const_err hk' hn P' (by norm_num : (49 / 100 : ℝ) < 1 / 2) herr_le
  have ht_val : Nat.ceil (6 / (1 / 2 - (49 / 100 : ℝ)) ^ 2) + 1 = 60001 := by
    norm_num [show (6 : ℝ) / (1 / 2 - 49 / 100) ^ 2 = 60000 by norm_num]
  dsimp only at h12; rw [ht_val, show (P'.C : ℝ) = (m : ℝ) * (P.C : ℝ) by exact_mod_cast rfl] at h12
  have hbound : (n : ℝ) / (48 * (60001 : ℝ)) ≤ (1 / γ) * (P.C : ℝ) :=
    le_trans h12 (mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hbound hγ0.le
  rw [← mul_assoc, mul_one_div_cancel hγ0.ne', one_mul] at hmul; linarith

end MultiDimMissingElement

end PNP.Dinur23HellingerAndMissingElementCore

