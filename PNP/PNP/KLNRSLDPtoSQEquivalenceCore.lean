/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IK10MomentMethodChernoffCore
import PNP.PrivacyLearningRamseyAvoidAtlas
import PNP.SecondOrderBoundedArithHierarchy

/-!
# Equivalence of Pure `ε`-Local Differential Privacy and Statistical Queries (`KLNRS '08/'11`, `Kearns '98`)

This module formalizes the foundational equivalence between pure `ε`-local differential privacy
(`ε`-LDP) learning and statistical query (`SQ`) learning due to Kasiviswanathan, Lee, Nissim,
Raskhodnikova, and Smith (*FOCS '08*, `doi:10.1109/focs.2008.27`; *SIAM J. Comput.*
40(3):793–826, 2011, `doi:10.1137/090756090`) together with the statistical-query learning
framework and `SQdim` barrier of Kearns (*J. ACM* 45(6):983–1006, 1998,
`doi:10.1145/293347.293351`):

1. **Finite Probability Combinators & Total Variation (`Section 1`):**
   - Extends `PNP.IK10MomentMethodChernoffCore.ProbDist` with Kleisli composition `bindProbDist`,
     independent products `prodProbDist`, i.i.d. `n`-fold distributions `iidProbDist`, the
     exact Hoeffding/Chernoff independence adapter `iid_hasAllSubsetProdBound`, total variation
     distance `tvDist`, and adaptive kernel composition (`tvDist_bindProbDist_comp`).
2. **Pure `ε`-LDP vs. Approximate `(ε, δ)`-LDP & Adaptive LDP Protocols (`Section 2`):**
   - Defines local randomizers `IsPureLDP R ε`, adaptive `n`-round LDP protocols
     `AdaptiveLDPProtocol` (`runProtocolDist`), and approximate LDP `IsApproxLDPKernel R ε δ`.
3. **KLNRS Dummy-`x₀` Rejection Sampling (`LDP → SQ`) & Pure-`ε` Guard (`Section 3`):**
   - Constructs the normalized query `klnrsQuery R ε z₀ m` with exact worst-case bounds
     `e^{-2ε} ≤ q_m(z) ≤ 1` (`klnrsQuery_range_guard`), proves single-round multiplicative and
     total-variation accuracy (`klnrs_single_step_tv_bound`), and proves the full `n`-round
     adaptive simulation theorem `klnrs_adaptive_ldp_to_sq` requiring SQ tolerance
     `τ ≤ β / (4 * n * e^{2ε})`.
   - Proves two explicit counterexamples showing why `(0, δ)`-approximate LDP (`δ > 0`) breaks
     naive dummy-`x₀` rejection sampling: exact zero-support failure
     (`approx_ldp_breaks_zero_support_rejection`) and unbounded likelihood-ratio failure even
     under full positive support (`approx_ldp_breaks_bounded_ratio_rejection`).
4. **Kearns `SQ → PAC` & `SQ → Pure ε-LDP` via Randomized Response (`Section 4`):**
   - Defines 1-bit randomized response `rrSQRandomizer`, proves `IsPureLDP` (`rrSQ_isPureLDP`),
     unbiasedness (`rrSQ_unbiased`), and exponential Hoeffding sample concentration
     (`rrSQ_hoeffding_concentration`, `sq_to_pac_hoeffding`) via `ik10_hoeffding_two_sided`,
     completing the bidirectional equivalence `klnrs_ldp_iff_sq`.
5. **Complexity-Barrier Guard: `SQdim(PARITY) = 2^n` vs. `PARITY ∈ NC¹ ⊆ P` (`Section 5`):**
   - Connects `PrivacyLearningRamseyAvoidAtlas.sqdim_parity_lower_bound_walsh` with
     `SecondOrderBoundedArithHierarchy.ac0_strictly_below_tc0_sub_nc1_sub_p` and
     `AC0ParityLowerBound.parityWord_inP`, certifying `PARITY ∈ Uniform-NC¹ ⊆ NC¹ ⊆ P` despite
     exponential `SQ`/`LDP` query complexity (`klnrs_sq_parity_complexity_barrier_guard`).

## Attribution & Prior Art

- Complements (without duplicating) the Lean 4 libraries in:
  - `https://github.com/cslib-community/cslib-frontier` (`MachineLearning/StatisticalQuery/*`,
    `Privacy/DifferentialPrivacy/RandomizedResponse`, `Probability/SDPI/*`)
  - `https://github.com/google-deepmind/formal-papers` (`LocalContraction`, `LocalPrivacy`,
    `LocalDifferentialPrivacy/*`)
  - `https://github.com/facebookresearch/atlas-lean` (`RandomizedResponseDominance`)
  - `https://github.com/nikhgarg/EconCSLib` (`Privacy/*`)
  - `https://github.com/lividgreen/lean-classical-upstream`
    (`Learning/{SQObjects,SQOracle,SQBounds,SQEnvelope}.lean`)
-/

set_option autoImplicit false

namespace PNP.KLNRSLDPtoSQEquivalenceCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.ResXorLinearAlgebraCore
open PNP.PrivacyLearningRamseyAvoidAtlas
open PNP.SecondOrderBoundedArith

/-! ## Section 1: `ProbDist` Kleisli Composition, i.i.d. Products, & Total Variation -/

section ProbCombinators

/-- Kleisli composition (monadic bind) for finite real probability distributions. -/
noncomputable def bindProbDist {α β : Type*} [Fintype α] [Fintype β]
    (D : ProbDist α) (K : α → ProbDist β) : ProbDist β where
  p b := ∑ a : α, D.p a * (K a).p b
  nonneg b := Finset.sum_nonneg fun a _ => mul_nonneg (D.nonneg a) ((K a).nonneg b)
  sum_one := by
    rw [Finset.sum_comm]
    calc
      ∑ a : α, ∑ b : β, D.p a * (K a).p b
          = ∑ a : α, D.p a * ∑ b : β, (K a).p b := by
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a : α, D.p a := by
            refine Finset.sum_congr rfl fun a _ => by rw [(K a).sum_one, mul_one]
      _ = 1 := D.sum_one

/-- Expectation under `bindProbDist D K` decomposes as nested expectation. -/
theorem expect_bindProbDist {α β : Type*} [Fintype α] [Fintype β]
    (D : ProbDist α) (K : α → ProbDist β) (f : β → ℝ) :
    expect (bindProbDist D K) f = expect D (fun a => expect (K a) f) := by
  unfold expect bindProbDist
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Event probability under `bindProbDist D K` averages `(K a).probEvent E`. -/
theorem probEvent_bindProbDist {α β : Type*} [Fintype α] [Fintype β]
    (D : ProbDist α) (K : α → ProbDist β) (E : β → Prop) [DecidablePred E] :
    probEvent (bindProbDist D K) E = expect D (fun a => probEvent (K a) E) := by
  unfold probEvent expect bindProbDist
  dsimp only
  have h1 : (∑ b : β, if E b then ∑ a : α, D.p a * (K a).p b else 0) =
      ∑ a : α, D.p a * ∑ b : β, (if E b then (K a).p b else 0) := by
    calc
      ∑ b : β, (if E b then ∑ a : α, D.p a * (K a).p b else 0)
          = ∑ b : β, ∑ a : α, (if E b then D.p a * (K a).p b else 0) := by
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
      _ = ∑ a : α, ∑ b : β, (if E b then D.p a * (K a).p b else 0) := Finset.sum_comm
      _ = ∑ a : α, D.p a * ∑ b : β, (if E b then (K a).p b else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  exact h1

/-- Independent product distribution on `α × β`. -/
noncomputable def prodProbDist {α β : Type*} [Fintype α] [Fintype β]
    (D₁ : ProbDist α) (D₂ : ProbDist β) : ProbDist (α × β) where
  p ab := D₁.p ab.1 * D₂.p ab.2
  nonneg ab := mul_nonneg (D₁.nonneg ab.1) (D₂.nonneg ab.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ a : α, ∑ b : β, D₁.p a * D₂.p b
          = ∑ a : α, D₁.p a * ∑ b : β, D₂.p b := by
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a : α, D₁.p a := by
            refine Finset.sum_congr rfl fun a _ => by rw [D₂.sum_one, mul_one]
      _ = 1 := D₁.sum_one

-- Canonical point-mass `ProbDist` on `Fin 0 → α`.
private noncomputable def finZeroProbDist (α : Type*) [Fintype α] : ProbDist (Fin 0 → α) where
  p _ := 1
  nonneg _ := zero_le_one
  sum_one := by
    let e : (Fin 0 → α) ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => Fin.elim0
        left_inv := fun f => funext fun i => Fin.elim0 i
        right_inv := fun i => Fin.ext (by omega) }
    rw [Fintype.sum_equiv e (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => rfl)]
    simp

/-- `n`-fold independent product distribution `D^n` over `Fin n → α`. -/
noncomputable def iidProbDist (α : Type*) [Fintype α] : (n : Nat) → ProbDist α → ProbDist (Fin n → α)
  | 0, _ => finZeroProbDist α
  | n + 1, D =>
      { p := fun f => D.p (f 0) * (iidProbDist α n D).p (fun i => f i.succ)
        nonneg := fun f => mul_nonneg (D.nonneg _) ((iidProbDist α n D).nonneg _)
        sum_one := by
          let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
            { toFun := fun f => (f 0, fun i => f i.succ)
              invFun := fun p => Fin.cases p.1 p.2
              left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [Fintype.sum_equiv e
            (fun ω => D.p (ω 0) * (iidProbDist α n D).p (fun i => ω i.succ))
            (fun p => D.p p.1 * (iidProbDist α n D).p p.2)
            (fun _ => rfl)]
          rw [Fintype.sum_prod_type]
          calc
            ∑ a : α, ∑ g : Fin n → α, D.p a * (iidProbDist α n D).p g
                = ∑ a : α, D.p a * ∑ g : Fin n → α, (iidProbDist α n D).p g := by
                  refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ a : α, D.p a := by
                  refine Finset.sum_congr rfl fun a _ => by rw [(iidProbDist α n D).sum_one, mul_one]
            _ = 1 := D.sum_one }

/-- Coordinate-product expectation factorization under `iidProbDist`. -/
theorem expect_iidProbDist_prod {α : Type*} [Fintype α] (D : ProbDist α) :
    ∀ (n : Nat) (g : Fin n → α → ℝ),
      expect (iidProbDist α n D) (fun f => ∏ i : Fin n, g i (f i)) =
        ∏ i : Fin n, expect D (g i)
  | 0, _ => by
      let e : (Fin 0 → α) ≃ Fin 1 :=
        { toFun := fun _ => 0
          invFun := fun _ => Fin.elim0
          left_inv := fun f => funext fun i => Fin.elim0 i
          right_inv := fun i => Fin.ext (by omega) }
      unfold expect iidProbDist finZeroProbDist
      dsimp only
      rw [Fintype.sum_equiv e (fun _ => (1 : ℝ) * ∏ i : Fin 0, _) (fun _ => (1 : ℝ)) (fun _ => by simp)]
      simp
  | n + 1, g => by
      let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      unfold expect
      rw [Fintype.sum_equiv e
        (fun ω => (iidProbDist α (n + 1) D).p ω * ∏ i : Fin (n + 1), g i (ω i))
        (fun p => D.p p.1 * (iidProbDist α n D).p p.2 *
          (g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i)))
        (fun f => by
          dsimp only [e, iidProbDist]
          rw [Fin.prod_univ_succ]
          rfl)]
      rw [Fintype.sum_prod_type]
      have ih := expect_iidProbDist_prod D n (fun i => g i.succ)
      unfold expect at ih
      calc
        ∑ a : α, ∑ h : Fin n → α,
            D.p a * (iidProbDist α n D).p h * (g 0 a * ∏ i : Fin n, g i.succ (h i))
            = ∑ a : α, (D.p a * g 0 a) *
                (∑ h : Fin n → α, (iidProbDist α n D).p h * ∏ i : Fin n, g i.succ (h i)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => by ring
        _ = (∑ a : α, D.p a * g 0 a) * ∏ i : Fin n, expect D (fun a => g i.succ a) := by
              rw [ih, ← Finset.sum_mul]
              rfl
        _ = ∏ i : Fin (n + 1), expect D (g i) := by
              rw [Fin.prod_univ_succ]; rfl

/-- Any coordinate-wise indicator predicate `X i ω := E i (ω i)` with `probEvent D (E i) ≤ δ`
satisfies `HasAllSubsetProdBound (iidProbDist α n D) X δ` for `IK10` concentration. -/
theorem iid_hasAllSubsetProdBound {α : Type*} [Fintype α] (D : ProbDist α) {n : Nat}
    (E : Fin n → α → Prop) [∀ i, DecidablePred (E i)] {δ : ℝ} (_hδ0 : 0 ≤ δ)
    (hbd : ∀ i : Fin n, probEvent D (E i) ≤ δ) :
    HasAllSubsetProdBound (iidProbDist α n D) (fun i f => decide (E i (f i))) δ := by
  intro S
  classical
  let g : Fin n → α → ℝ := fun i a => if i ∈ S then (if E i a then 1 else 0) else 1
  have hprod : ∀ f : Fin n → α,
      subsetProd (fun i f => decide (E i (f i))) S f = ∏ i : Fin n, g i (f i) := by
    intro f
    unfold subsetProd boolInd
    calc
      (∏ i ∈ S, if decide (E i (f i)) = true then (1 : ℝ) else 0)
          = ∏ i ∈ S, g i (f i) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            dsimp only [g]; simp [hi]
      _ = ∏ i : Fin n, if i ∈ S then g i (f i) else 1 :=
            (by rw [Finset.prod_ite_mem, Finset.univ_inter] :
              (∏ i : Fin n, if i ∈ S then g i (f i) else 1) = ∏ i ∈ S, g i (f i)).symm
      _ = ∏ i : Fin n, g i (f i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only [g]; split_ifs <;> rfl
  have hexp : expect (iidProbDist α n D) (subsetProd (fun i f => decide (E i (f i))) S) =
      ∏ i : Fin n, expect D (g i) := by
    have hcongr : expect (iidProbDist α n D) (subsetProd (fun i f => decide (E i (f i))) S) =
        expect (iidProbDist α n D) (fun f => ∏ i : Fin n, g i (f i)) := by
      unfold expect
      refine Finset.sum_congr rfl fun f _ => by rw [hprod f]
    rw [hcongr, expect_iidProbDist_prod]
  rw [hexp]
  have hfac : ∀ i : Fin n, expect D (g i) = if i ∈ S then probEvent D (E i) else 1 := by
    intro i
    dsimp only [g]
    split_ifs with hi
    · unfold expect probEvent
      refine Finset.sum_congr rfl fun a _ => by by_cases h : E i a <;> simp [h]
    · exact expect_const D 1
  calc
    ∏ i : Fin n, expect D (g i)
        = ∏ i : Fin n, (if i ∈ S then probEvent D (E i) else 1) := by
          refine Finset.prod_congr rfl fun i _ => hfac i
    _ = ∏ i ∈ S, probEvent D (E i) := by
          rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ ≤ ∏ _i ∈ S, δ := by
          clear g hprod hexp hfac
          induction S using Finset.induction_on with
          | empty => simp
          | @insert i s his ih =>
              rw [Finset.prod_insert his, Finset.prod_insert his]
              exact mul_le_mul (hbd i) ih (Finset.prod_nonneg fun j _ => probEvent_nonneg D (E j)) _hδ0
    _ = δ ^ S.card := by simp [Finset.prod_const]

/-- Total variation distance `TV(P, Q) = (1/2) ∑_ω |P(ω) - Q(ω)|` on finite distributions. -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ ω : Ω, |P.p ω - Q.p ω|

/-- Total variation distance is nonnegative. -/
theorem tvDist_nonneg {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : 0 ≤ tvDist P Q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun ω _ => abs_nonneg _)

/-- Total variation distance is symmetric. -/
theorem tvDist_symm {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : tvDist P Q = tvDist Q P := by
  unfold tvDist
  congr 1
  refine Finset.sum_congr rfl fun ω _ => abs_sub_comm (P.p ω) (Q.p ω)

/-- Total variation distance from a distribution to itself is `0`. -/
@[simp] theorem tvDist_self {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) : tvDist P P = 0 := by
  unfold tvDist
  simp

/-- Triangle inequality for total variation distance. -/
theorem tvDist_triangle {Ω : Type*} [Fintype Ω] (P Q R : ProbDist Ω) :
    tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  have hsum : ∑ ω : Ω, |P.p ω - R.p ω| ≤ ∑ ω : Ω, |P.p ω - Q.p ω| + ∑ ω : Ω, |Q.p ω - R.p ω| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ω _ => abs_sub_le (P.p ω) (Q.p ω) (R.p ω)
  linarith

/-- Total variation distance is at most `1`. -/
theorem tvDist_le_one {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : tvDist P Q ≤ 1 := by
  unfold tvDist
  have hsum : ∑ ω : Ω, |P.p ω - Q.p ω| ≤ ∑ ω : Ω, (P.p ω + Q.p ω) :=
    Finset.sum_le_sum fun ω _ => by
      calc
        |P.p ω - Q.p ω| ≤ |P.p ω| + |Q.p ω| := abs_sub (P.p ω) (Q.p ω)
        _ = P.p ω + Q.p ω := by rw [abs_of_nonneg (P.nonneg ω), abs_of_nonneg (Q.nonneg ω)]
  rw [Finset.sum_add_distrib, P.sum_one, Q.sum_one] at hsum
  linarith

/-- Event probabilities differ by at most the total variation distance:
`|Pr_P[E] - Pr_Q[E]| ≤ TV(P, Q)`. -/
theorem tvDist_probEvent_le {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω)
    (E : Ω → Prop) [DecidablePred E] :
    |probEvent P E - probEvent Q E| ≤ tvDist P Q := by
  have hpos_sum : ∑ ω : Ω, (P.p ω - Q.p ω) = 0 := by
    rw [Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
  have hnot : (probEvent P (fun ω => ¬ E ω) - probEvent Q (fun ω => ¬ E ω)) =
      -(probEvent P E - probEvent Q E) := by
    rw [probEvent_not P E, probEvent_not Q E]
    ring
  have h1 : |probEvent P E - probEvent Q E| ≤ ∑ ω : Ω, if E ω then |P.p ω - Q.p ω| else 0 := by
    unfold probEvent
    calc
      |(∑ ω : Ω, if E ω then P.p ω else 0) - (∑ ω : Ω, if E ω then Q.p ω else 0)|
          = |∑ ω : Ω, if E ω then P.p ω - Q.p ω else 0| := by
            congr 1; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
      _ ≤ ∑ ω : Ω, |if E ω then P.p ω - Q.p ω else 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω : Ω, if E ω then |P.p ω - Q.p ω| else 0 := by
            refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
  have h2 : |probEvent P E - probEvent Q E| ≤ ∑ ω : Ω, if ¬ E ω then |P.p ω - Q.p ω| else 0 := by
    have ha : |probEvent P E - probEvent Q E| =
        |probEvent P (fun ω => ¬ E ω) - probEvent Q (fun ω => ¬ E ω)| := by
      rw [hnot, abs_neg]
    rw [ha]
    unfold probEvent
    calc
      |(∑ ω : Ω, if ¬ E ω then P.p ω else 0) - (∑ ω : Ω, if ¬ E ω then Q.p ω else 0)|
          = |∑ ω : Ω, if ¬ E ω then P.p ω - Q.p ω else 0| := by
            congr 1; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
      _ ≤ ∑ ω : Ω, |if ¬ E ω then P.p ω - Q.p ω else 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω : Ω, if ¬ E ω then |P.p ω - Q.p ω| else 0 := by
            refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
  have hadd : (∑ ω : Ω, if E ω then |P.p ω - Q.p ω| else 0) +
      (∑ ω : Ω, if ¬ E ω then |P.p ω - Q.p ω| else 0) = ∑ ω : Ω, |P.p ω - Q.p ω| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => by by_cases h : E ω <;> simp [h]
  unfold tvDist
  linarith

/-- Post-processing data-processing inequality for `tvDist` under pushforward maps. -/
theorem tvDist_mapProbDist_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P Q : ProbDist α) :
    tvDist (mapProbDist f P) (mapProbDist f Q) ≤ tvDist P Q := by
  unfold tvDist mapProbDist
  dsimp only
  have hpt : ∀ b : β, |(∑ a : α, if f a = b then P.p a else 0) -
      (∑ a : α, if f a = b then Q.p a else 0)| ≤
      ∑ a : α, if f a = b then |P.p a - Q.p a| else 0 := by
    intro b
    calc
      |(∑ a : α, if f a = b then P.p a else 0) - (∑ a : α, if f a = b then Q.p a else 0)|
          = |∑ a : α, if f a = b then P.p a - Q.p a else 0| := by
            congr 1; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      _ ≤ ∑ a : α, |if f a = b then P.p a - Q.p a else 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, if f a = b then |P.p a - Q.p a| else 0 := by
            refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have hsum : (∑ b : β, ∑ a : α, if f a = b then |P.p a - Q.p a| else 0) =
      ∑ a : α, |P.p a - Q.p a| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => by simp
  have hle : ∑ b : β, |(∑ a : α, if f a = b then P.p a else 0) -
      (∑ a : α, if f a = b then Q.p a else 0)| ≤ ∑ a : α, |P.p a - Q.p a| :=
    le_trans (Finset.sum_le_sum fun b _ => hpt b) (le_of_eq hsum)
  linarith

/-- Adaptive Markov-kernel composition bound for `tvDist`:
`TV(P ≫= K₁, Q ≫= K₂) ≤ TV(P, Q) + 𝔼_{a ~ P}[TV(K₁ a, K₂ a)]`. -/
theorem tvDist_bindProbDist_comp {α β : Type*} [Fintype α] [Fintype β]
    (P Q : ProbDist α) (K₁ K₂ : α → ProbDist β) :
    tvDist (bindProbDist P K₁) (bindProbDist Q K₂) ≤
      tvDist P Q + expect P (fun a => tvDist (K₁ a) (K₂ a)) := by
  have htri : tvDist (bindProbDist P K₁) (bindProbDist Q K₂) ≤
      tvDist (bindProbDist P K₁) (bindProbDist P K₂) +
      tvDist (bindProbDist P K₂) (bindProbDist Q K₂) :=
    tvDist_triangle _ _ _
  have hkern : tvDist (bindProbDist P K₁) (bindProbDist P K₂) ≤
      expect P (fun a => tvDist (K₁ a) (K₂ a)) := by
    unfold tvDist expect bindProbDist
    dsimp only
    have hpt : ∀ b : β, |(∑ a : α, P.p a * (K₁ a).p b) - (∑ a : α, P.p a * (K₂ a).p b)| ≤
        ∑ a : α, P.p a * |(K₁ a).p b - (K₂ a).p b| := by
      intro b
      calc
        |(∑ a : α, P.p a * (K₁ a).p b) - (∑ a : α, P.p a * (K₂ a).p b)|
            = |∑ a : α, P.p a * ((K₁ a).p b - (K₂ a).p b)| := by
              congr 1; rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ ∑ a : α, |P.p a * ((K₁ a).p b - (K₂ a).p b)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : α, P.p a * |(K₁ a).p b - (K₂ a).p b| := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [abs_mul, abs_of_nonneg (P.nonneg a)]
    calc
      (1 / 2 : ℝ) * ∑ b : β, |(∑ a : α, P.p a * (K₁ a).p b) - (∑ a : α, P.p a * (K₂ a).p b)|
          ≤ (1 / 2 : ℝ) * ∑ b : β, ∑ a : α, P.p a * |(K₁ a).p b - (K₂ a).p b| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hpt b) (by norm_num)
      _ = ∑ a : α, P.p a * ((1 / 2 : ℝ) * ∑ b : β, |(K₁ a).p b - (K₂ a).p b|) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
  have hbase : tvDist (bindProbDist P K₂) (bindProbDist Q K₂) ≤ tvDist P Q := by
    unfold tvDist bindProbDist
    dsimp only
    have hpt : ∀ b : β, |(∑ a : α, P.p a * (K₂ a).p b) - (∑ a : α, Q.p a * (K₂ a).p b)| ≤
        ∑ a : α, |P.p a - Q.p a| * (K₂ a).p b := by
      intro b
      calc
        |(∑ a : α, P.p a * (K₂ a).p b) - (∑ a : α, Q.p a * (K₂ a).p b)|
            = |∑ a : α, (P.p a - Q.p a) * (K₂ a).p b| := by
              congr 1; rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ ∑ a : α, |(P.p a - Q.p a) * (K₂ a).p b| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : α, |P.p a - Q.p a| * (K₂ a).p b := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [abs_mul, abs_of_nonneg ((K₂ a).nonneg b)]
    calc
      (1 / 2 : ℝ) * ∑ b : β, |(∑ a : α, P.p a * (K₂ a).p b) - (∑ a : α, Q.p a * (K₂ a).p b)|
          ≤ (1 / 2 : ℝ) * ∑ b : β, ∑ a : α, |P.p a - Q.p a| * (K₂ a).p b :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hpt b) (by norm_num)
      _ = (1 / 2 : ℝ) * ∑ a : α, |P.p a - Q.p a| * ∑ b : β, (K₂ a).p b := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = (1 / 2 : ℝ) * ∑ a : α, |P.p a - Q.p a| := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => by rw [(K₂ a).sum_one, mul_one]
  linarith

end ProbCombinators

/-! ## Section 2: Pure `ε`-LDP, Approximate `(ε, δ)`-LDP, & Adaptive Local Protocols -/

section LocalPrivacyModels

/-- Pure `ε`-local differential privacy (`ε`-LDP) for a local randomizer `R : Z → ProbDist M`:
for all inputs `z, z' : Z` and outputs `m : M`, `Pr[R z = m] ≤ exp(ε) * Pr[R z' = m]`. -/
def IsPureLDP {Z M : Type*} [Fintype M] (R : Z → ProbDist M) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ z z' : Z, ∀ m : M, (R z).p m ≤ Real.exp ε * (R z').p m

/-- Approximate `(ε, δ)`-local differential privacy for a local randomizer `R : Z → ProbDist M`. -/
def IsApproxLDPKernel {Z M : Type*} [Fintype M] (R : Z → ProbDist M) (ε δ : ℝ) : Prop :=
  0 ≤ ε ∧ 0 ≤ δ ∧
    ∀ (z z' : Z) (E : M → Prop) [DecidablePred E],
      probEvent (R z) E ≤ Real.exp ε * probEvent (R z') E + δ

/-- Every pure `ε`-LDP randomizer is `(ε, 0)`-approximate LDP. -/
theorem isPureLDP_to_approx {Z M : Type*} [Fintype M] {R : Z → ProbDist M} {ε : ℝ}
    (h : IsPureLDP R ε) : IsApproxLDPKernel R ε 0 := by
  refine ⟨h.1, le_rfl, fun z z' E _ => ?_⟩
  unfold probEvent
  calc
    ∑ m : M, (if E m then (R z).p m else 0)
        ≤ ∑ m : M, (if E m then Real.exp ε * (R z').p m else 0) := by
          refine Finset.sum_le_sum fun m _ => ?_
          split_ifs
          · exact h.2 z z' m
          · exact le_rfl
    _ = Real.exp ε * ∑ m : M, (if E m then (R z').p m else 0) + 0 := by
          rw [add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring

/-- Lower likelihood-ratio bound under pure `ε`-LDP: `exp(-ε) * Pr[R z' = m] ≤ Pr[R z = m]`. -/
theorem isPureLDP_lower {Z M : Type*} [Fintype M] {R : Z → ProbDist M} {ε : ℝ}
    (h : IsPureLDP R ε) (z z' : Z) (m : M) :
    Real.exp (-ε) * (R z').p m ≤ (R z).p m := by
  have h1 := h.2 z' z m
  have hexp : 0 < Real.exp ε := Real.exp_pos ε
  have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-ε)))
  have hid : Real.exp (-ε) * (Real.exp ε * (R z).p m) = (R z).p m := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

/-- Under pure `ε`-LDP, every output `m` with `Pr[R z₀ = m] = 0` has `Pr[R z = m] = 0` everywhere. -/
theorem isPureLDP_zero_support {Z M : Type*} [Fintype M] {R : Z → ProbDist M} {ε : ℝ}
    (h : IsPureLDP R ε) {z₀ z : Z} {m : M} (hz0 : (R z₀).p m = 0) :
    (R z).p m = 0 := by
  have hle := h.2 z z₀ m
  rw [hz0, mul_zero] at hle
  exact le_antisymm hle ((R z).nonneg m)

/-- Sequential adaptive `n`-user local privacy protocol: user `i` observes prior messages
`Fin i → M` and runs local randomizer `randomizer i hist : Z → ProbDist M`, followed by
post-processing `decode : (Fin n → M) → H`. -/
structure AdaptiveLDPProtocol (Z M H : Type*) [Fintype M] where
  -- Number of local users / sequential rounds.
  rounds : Nat
  -- Adaptive local randomizer selected at round `i` from transcript prefix `Fin i → M`.
  randomizer : (i : Fin rounds) → (Fin i → M) → Z → ProbDist M
  -- Final hypothesis / output decoder from the full message transcript.
  decode : (Fin rounds → M) → H

/-- Pure `ε`-LDP condition for an `AdaptiveLDPProtocol`: every step's local randomizer is
`ε`-LDP uniformly over all histories. -/
def IsPureLDPProtocol {Z M H : Type*} [Fintype M]
    (P : AdaptiveLDPProtocol Z M H) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ (i : Fin P.rounds) (hist : Fin i → M), IsPureLDP (P.randomizer i hist) ε

-- Equivalence decomposing `Fin (r + 1) → M` into prefix `Fin r → M` and tail `M`.
private def splitHistEquiv (M : Type*) (r : Nat) : (Fin (r + 1) → M) ≃ (Fin r → M) × M where
  toFun f := (fun i => f i.castSucc, f ⟨r, Nat.lt_succ_self r⟩)
  invFun p i := if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2
  left_inv f := by
    funext i
    by_cases hi : i.val < r
    · simp [hi]
    · have heq : i = ⟨r, Nat.lt_succ_self r⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi))
      subst heq; simp
  right_inv := fun ⟨g, m⟩ => by
    ext i
    · simp
    · simp

-- Extend a prefix transcript `hist : Fin r → M` by one round drawn from `marg : ProbDist M`.
private noncomputable def extendHistProbDist {M : Type*} [Fintype M] (r : Nat)
    (hist : Fin r → M) (marg : ProbDist M) : ProbDist (Fin (r + 1) → M) :=
  letI : DecidableEq (Fin r → M) := Classical.decEq _
  { p := fun f => if (fun i : Fin r => f i.castSucc) = hist then
        marg.p (f ⟨r, Nat.lt_succ_self r⟩) else 0
    nonneg := fun f => by split_ifs; exact marg.nonneg _; exact le_rfl
    sum_one := by
      rw [Fintype.sum_equiv (splitHistEquiv M r)
        (fun f => if (fun i : Fin r => f i.castSucc) = hist then
          marg.p (f ⟨r, Nat.lt_succ_self r⟩) else 0)
        (fun p => if p.1 = hist then marg.p p.2 else 0)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp [marg.sum_one] }

/-- Prefix transcript distribution over `Fin r → M` when `r` users independently draw `z_i ~ D`. -/
noncomputable def runProtocolPrefix {Z M H : Type*} [Fintype Z] [Fintype M]
    (P : AdaptiveLDPProtocol Z M H) (D : ProbDist Z) :
    (r : Nat) → r ≤ P.rounds → ProbDist (Fin r → M)
  | 0, _ => finZeroProbDist M
  | r + 1, hr =>
      let prev := runProtocolPrefix P D r (Nat.le_of_succ_le hr)
      let jr : Fin P.rounds := ⟨r, hr⟩
      bindProbDist prev fun hist =>
        extendHistProbDist r hist (bindProbDist D (fun z => P.randomizer jr hist z))

/-- Full `n`-round transcript distribution of `AdaptiveLDPProtocol` on i.i.d. data `D^n`. -/
noncomputable def runProtocolDist {Z M H : Type*} [Fintype Z] [Fintype M]
    (P : AdaptiveLDPProtocol Z M H) (D : ProbDist Z) : ProbDist (Fin P.rounds → M) :=
  runProtocolPrefix P D P.rounds (le_rfl)

/-- Pointwise probability at round `0`: the unique empty transcript has probability `1`. -/
theorem runProtocolPrefix_zero_p {Z M H : Type*} [Fintype Z] [Fintype M]
    (P : AdaptiveLDPProtocol Z M H) (D : ProbDist Z) (hr : 0 ≤ P.rounds)
    (f : Fin 0 → M) :
    (runProtocolPrefix P D 0 hr).p f = 1 := rfl

/-- Exact one-round product formula for `runProtocolPrefix`:
`Pr[prefix (r + 1) = f] = Pr[prefix r = f|_{<r}] * Pr_{z ~ D}[R_{r, f|_{<r}}(z) = f_r]`. -/
theorem runProtocolPrefix_succ_p {Z M H : Type*} [Fintype Z] [Fintype M]
    (P : AdaptiveLDPProtocol Z M H) (D : ProbDist Z) (r : Nat) (hr : r + 1 ≤ P.rounds)
    (f : Fin (r + 1) → M) :
    (runProtocolPrefix P D (r + 1) hr).p f =
      (runProtocolPrefix P D r (Nat.le_of_succ_le hr)).p (fun i => f i.castSucc) *
        (bindProbDist D (fun z => P.randomizer ⟨r, hr⟩ (fun i => f i.castSucc) z)).p
          (f ⟨r, Nat.lt_succ_self r⟩) := by
  unfold runProtocolPrefix bindProbDist extendHistProbDist
  dsimp only
  rw [Finset.sum_eq_single (fun i : Fin r => f i.castSucc)]
  · split_ifs with heq
    · cases r <;> rfl
    · exact absurd rfl heq
  · intro hist _ hne
    split_ifs with heq
    · exact absurd heq.symm hne
    · simp
  · intro h
    exact absurd (Finset.mem_univ _) h

end LocalPrivacyModels

/-! ## Section 3: KLNRS Dummy-`x₀` Rejection Sampling (`LDP → SQ`) & Pure-`ε` Guard -/

section KLNRSSimulation

/-- Bounded `[0, 1]`-valued statistical query (`Kearns '98`). -/
abbrev BoundedSQ (Z : Type*) := { q : Z → ℝ // ∀ z : Z, 0 ≤ q z ∧ q z ≤ 1 }

/-- Exact statistical query expectation `𝔼_{z ~ D}[q(z)]`. -/
noncomputable def sqExpect {Z : Type*} [Fintype Z] (D : ProbDist Z) (q : BoundedSQ Z) : ℝ :=
  expect D q.1

/-- A `τ`-accurate statistical query oracle `v` relative to target distribution `D`. -/
def IsAccurateSQOracle {Z : Type*} [Fintype Z] (D : ProbDist Z) (τ : ℝ)
    (v : BoundedSQ Z → ℝ) : Prop :=
  ∀ q : BoundedSQ Z, |v q - sqExpect D q| ≤ τ

/-- **KLNRS Dummy-`x₀` Query Construction (`klnrsQuery`):**
Given pure `ε`-LDP randomizer `R`, dummy baseline `z₀ : Z`, and output `m : M` with
`(R z₀).p m > 0`, defines `q_m(z) = R(z, m) / (e^ε R(z₀, m)) ∈ [e^{-2ε}, 1]`. -/
noncomputable def klnrsQuery {Z M : Type*} [Fintype M] (R : Z → ProbDist M) (ε : ℝ)
    (hLDP : IsPureLDP R ε) (z₀ : Z) (m : M) (hm : 0 < (R z₀).p m) : BoundedSQ Z :=
  ⟨fun z => (R z).p m / (Real.exp ε * (R z₀).p m), fun z => by
    have hden : 0 < Real.exp ε * (R z₀).p m := mul_pos (Real.exp_pos ε) hm
    refine ⟨div_nonneg ((R z).nonneg m) (le_of_lt hden), ?_⟩
    exact (div_le_one hden).mpr (hLDP.2 z z₀ m)⟩

/-- **Mandatory Pure-`ε` Worst-Case Ratio Guard (`klnrsQuery_range_guard`):**
Every KLNRS dummy-`x₀` query satisfies `e^{-2ε} ≤ q_m(z) ≤ 1` pointwise and in expectation,
so the true acceptance probability under `m ~ R(z₀)` is always at least `e^{-2ε}`. -/
theorem klnrsQuery_range_guard {Z M : Type*} [Fintype Z] [Fintype M]
    (R : Z → ProbDist M) (ε : ℝ) (hLDP : IsPureLDP R ε) (z₀ : Z) (m : M)
    (hm : 0 < (R z₀).p m) (D : ProbDist Z) :
    (∀ z : Z, Real.exp (-2 * ε) ≤ (klnrsQuery R ε hLDP z₀ m hm).1 z ∧
      (klnrsQuery R ε hLDP z₀ m hm).1 z ≤ 1) ∧
    (Real.exp (-2 * ε) ≤ sqExpect D (klnrsQuery R ε hLDP z₀ m hm) ∧
      sqExpect D (klnrsQuery R ε hLDP z₀ m hm) ≤ 1) := by
  have hpt : ∀ z : Z, Real.exp (-2 * ε) ≤ (klnrsQuery R ε hLDP z₀ m hm).1 z ∧
      (klnrsQuery R ε hLDP z₀ m hm).1 z ≤ 1 := fun z => by
    refine ⟨?_, (klnrsQuery R ε hLDP z₀ m hm).2 z |>.2⟩
    dsimp only [klnrsQuery]
    have hden : 0 < Real.exp ε * (R z₀).p m := mul_pos (Real.exp_pos ε) hm
    rw [le_div_iff₀ hden]
    have hlow := isPureLDP_lower hLDP z z₀ m
    have hexp2 : Real.exp (-2 * ε) * (Real.exp ε * (R z₀).p m) = Real.exp (-ε) * (R z₀).p m := by
      have hmul : Real.exp (-2 * ε) * Real.exp ε = Real.exp (-ε) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Real.exp (-2 * ε) * (Real.exp ε * (R z₀).p m)
            = (Real.exp (-2 * ε) * Real.exp ε) * (R z₀).p m := by ring
        _ = Real.exp (-ε) * (R z₀).p m := by rw [hmul]
    linarith
  refine ⟨hpt, ?_⟩
  unfold sqExpect
  refine ⟨?_, ?_⟩
  · calc
      Real.exp (-2 * ε) = expect D (fun _ => Real.exp (-2 * ε)) := (expect_const D _).symm
      _ ≤ expect D (klnrsQuery R ε hLDP z₀ m hm).1 := expect_le_expect D fun z => (hpt z).1
  · calc
      expect D (klnrsQuery R ε hLDP z₀ m hm).1 ≤ expect D (fun _ => (1 : ℝ)) :=
        expect_le_expect D fun z => (hpt z).2
      _ = 1 := expect_const D 1

/-- Clamped acceptance probability `p_hat(m) ∈ [e^{-2ε}, 1]` returned by SQ oracle `v` for
candidate message `m`. -/
noncomputable def klnrsClampedProb {Z M : Type*} [Fintype M] (R : Z → ProbDist M) (ε : ℝ)
    (hLDP : IsPureLDP R ε) (z₀ : Z) (v : BoundedSQ Z → ℝ) (m : M) : ℝ :=
  if hm : 0 < (R z₀).p m then
    max (Real.exp (-2 * ε)) (min 1 (v (klnrsQuery R ε hLDP z₀ m hm)))
  else Real.exp (-2 * ε)

private theorem klnrsClampedProb_bounds {Z M : Type*} [Fintype M] (R : Z → ProbDist M) (ε : ℝ)
    (hLDP : IsPureLDP R ε) (z₀ : Z) (v : BoundedSQ Z → ℝ) (m : M) :
    Real.exp (-2 * ε) ≤ klnrsClampedProb R ε hLDP z₀ v m ∧
    klnrsClampedProb R ε hLDP z₀ v m ≤ 1 := by
  have he2 : Real.exp (-2 * ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hLDP.1])
  dsimp only [klnrsClampedProb]
  split_ifs with hm
  · exact ⟨le_max_left _ _, max_le he2 (min_le_left _ _)⟩
  · exact ⟨le_rfl, he2⟩

private theorem klnrsClampedProb_error_le {Z M : Type*} [Fintype Z] [Fintype M]
    (R : Z → ProbDist M) (ε : ℝ) (hLDP : IsPureLDP R ε) (z₀ : Z)
    (D : ProbDist Z) (τ : ℝ) (v : BoundedSQ Z → ℝ) (hv : IsAccurateSQOracle D τ v)
    (m : M) (hm : 0 < (R z₀).p m) :
    |klnrsClampedProb R ε hLDP z₀ v m - sqExpect D (klnrsQuery R ε hLDP z₀ m hm)| ≤ τ := by
  let q := klnrsQuery R ε hLDP z₀ m hm
  let trueP := sqExpect D q
  have hrange := (klnrsQuery_range_guard R ε hLDP z₀ m hm D).2
  have hacc := hv q
  have hclamp_eq : klnrsClampedProb R ε hLDP z₀ v m =
      max (Real.exp (-2 * ε)) (min 1 (v q)) := by
    simp [klnrsClampedProb, hm, q]
  rw [hclamp_eq]
  change |max (Real.exp (-2 * ε)) (min 1 (v q)) - trueP| ≤ τ
  have hτ : 0 ≤ τ := le_trans (abs_nonneg _) hacc
  rcases abs_le.mp hacc with ⟨hlo, hhi⟩
  rw [abs_le]
  constructor
  · by_cases h1 : v q ≤ 1
    · rw [min_eq_right h1]
      have hle : v q ≤ max (Real.exp (-2 * ε)) (v q) := le_max_right _ _
      linarith
    · rw [min_eq_left (le_of_not_ge h1)]
      have hmax : Real.exp (-2 * ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hLDP.1])
      rw [max_eq_right hmax]
      linarith [hrange.2]
  · by_cases h1 : v q ≤ 1
    · rw [min_eq_right h1]
      by_cases h2 : Real.exp (-2 * ε) ≤ v q
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left (le_of_not_ge h2)]; linarith [hrange.1]
    · rw [min_eq_left (le_of_not_ge h1)]
      have hmax : Real.exp (-2 * ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hLDP.1])
      rw [max_eq_right hmax]
      linarith [hrange.2]

/-- Total acceptance probability under dummy proposal `R z₀` and clamped SQ answers `v`. -/
noncomputable def klnrsAcceptMass {Z M : Type*} [Fintype M] (R : Z → ProbDist M) (ε : ℝ)
    (hLDP : IsPureLDP R ε) (z₀ : Z) (v : BoundedSQ Z → ℝ) : ℝ :=
  ∑ m : M, (R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m

private theorem klnrsAcceptMass_pos {Z M : Type*} [Fintype M] (R : Z → ProbDist M) (ε : ℝ)
    (hLDP : IsPureLDP R ε) (z₀ : Z) (v : BoundedSQ Z → ℝ) :
    0 < klnrsAcceptMass R ε hLDP z₀ v := by
  have he2_pos : 0 < Real.exp (-2 * ε) := Real.exp_pos (-2 * ε)
  have hge : Real.exp (-2 * ε) ≤ klnrsAcceptMass R ε hLDP z₀ v := by
    unfold klnrsAcceptMass
    calc
      Real.exp (-2 * ε) = (∑ m : M, (R z₀).p m) * Real.exp (-2 * ε) := by
            rw [(R z₀).sum_one, one_mul]
      _ = ∑ m : M, (R z₀).p m * Real.exp (-2 * ε) := Finset.sum_mul _ _ _
      _ ≤ ∑ m : M, (R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m := by
            refine Finset.sum_le_sum fun m _ => ?_
            exact mul_le_mul_of_nonneg_left (klnrsClampedProb_bounds R ε hLDP z₀ v m).1
              ((R z₀).nonneg m)
  exact lt_of_lt_of_le he2_pos hge

/-- Single-step KLNRS rejection-sampled output distribution simulated solely via SQ oracle `v`
and dummy input `z₀`. -/
noncomputable def klnrsRejDist {Z M : Type*} [Fintype M] (R : Z → ProbDist M) (ε : ℝ)
    (hLDP : IsPureLDP R ε) (z₀ : Z) (v : BoundedSQ Z → ℝ) : ProbDist M where
  p m := ((R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m) / klnrsAcceptMass R ε hLDP z₀ v
  nonneg m := by
    have hnum : 0 ≤ (R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m :=
      mul_nonneg ((R z₀).nonneg m)
        (le_trans (le_of_lt (Real.exp_pos _)) (klnrsClampedProb_bounds R ε hLDP z₀ v m).1)
    exact div_nonneg hnum (le_of_lt (klnrsAcceptMass_pos R ε hLDP z₀ v))
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (klnrsAcceptMass_pos R ε hLDP z₀ v))

/-- **Single-Step KLNRS Rejection Sampling Error (`klnrs_single_step_tv_bound`):**
Whenever `0 ≤ β ≤ 1` and the SQ tolerance satisfies `τ ≤ β * exp(-2ε) / 4`, the rejection-sampled
distribution `klnrsRejDist R ε hLDP z₀ v` matches the true private marginal `bindProbDist D R`
multiplicatively within `(1 ± β)` and has total variation distance `≤ β`. -/
theorem klnrs_single_step_tv_bound {Z M : Type*} [Fintype Z] [Fintype M]
    (R : Z → ProbDist M) (ε : ℝ) (hLDP : IsPureLDP R ε) (z₀ : Z)
    (D : ProbDist Z) {β τ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hτ : τ ≤ β * Real.exp (-2 * ε) / 4) (v : BoundedSQ Z → ℝ) (hv : IsAccurateSQOracle D τ v) :
    (∀ m : M, |((klnrsRejDist R ε hLDP z₀ v).p m) - (bindProbDist D R).p m| ≤
      β * (bindProbDist D R).p m) ∧
    tvDist (klnrsRejDist R ε hLDP z₀ v) (bindProbDist D R) ≤ β := by
  let Q := bindProbDist D R
  let α : ℝ := β / 4
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have h1α_pos : 0 < 1 - α := by dsimp only [α]; linarith
  have h1pα_pos : 0 < 1 + α := by dsimp only [α]; linarith
  let pTrue : M → ℝ := fun m =>
    if hm : 0 < (R z₀).p m then sqExpect D (klnrsQuery R ε hLDP z₀ m hm) else 0
  have hid_num : ∀ m : M, (R z₀).p m * pTrue m = Real.exp (-ε) * Q.p m := fun m => by
    by_cases hm : 0 < (R z₀).p m
    · dsimp only [pTrue, Q, bindProbDist, sqExpect, expect, klnrsQuery]
      simp only [hm, ↓reduceDIte]
      calc
        (R z₀).p m * ∑ z : Z, D.p z * ((R z).p m / (Real.exp ε * (R z₀).p m))
            = ∑ z : Z, (R z₀).p m * (D.p z * ((R z).p m / (Real.exp ε * (R z₀).p m))) :=
              Finset.mul_sum _ _ _
        _ = ∑ z : Z, Real.exp (-ε) * (D.p z * (R z).p m) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              have hne : (R z₀).p m ≠ 0 := ne_of_gt hm
              have hene : Real.exp ε ≠ 0 := ne_of_gt (Real.exp_pos ε)
              rw [Real.exp_neg]
              field_simp [hne, hene]
        _ = Real.exp (-ε) * ∑ z : Z, D.p z * (R z).p m := (Finset.mul_sum _ _ _).symm
    · have hz0 : (R z₀).p m = 0 := le_antisymm (le_of_not_gt hm) ((R z₀).nonneg m)
      have hQz : Q.p m = 0 := by
        dsimp only [Q, bindProbDist]
        exact Finset.sum_eq_zero fun z _ => by
          rw [isPureLDP_zero_support hLDP hz0, mul_zero]
      rw [hz0, zero_mul, hQz, mul_zero]
  have hmult_pt : ∀ m : M,
      (1 - α) * ((R z₀).p m * pTrue m) ≤ (R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m ∧
      (R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m ≤ (1 + α) * ((R z₀).p m * pTrue m) := by
    intro m
    by_cases hm : 0 < (R z₀).p m
    · have hp_lo : Real.exp (-2 * ε) ≤ pTrue m := by
        dsimp only [pTrue]; simp only [hm, ↓reduceDIte]
        exact (klnrsQuery_range_guard R ε hLDP z₀ m hm D).2.1
      have herr : |klnrsClampedProb R ε hLDP z₀ v m - pTrue m| ≤ α * pTrue m := by
        have h1 : |klnrsClampedProb R ε hLDP z₀ v m - pTrue m| ≤ τ := by
          dsimp only [pTrue]; simp only [hm, ↓reduceDIte]
          exact klnrsClampedProb_error_le R ε hLDP z₀ D τ v hv m hm
        have h2 : τ ≤ α * pTrue m := by
          calc
            τ ≤ α * Real.exp (-2 * ε) := by dsimp only [α]; linarith
            _ ≤ α * pTrue m := mul_le_mul_of_nonneg_left hp_lo hα0
        exact le_trans h1 h2
      rcases abs_le.mp herr with ⟨hlo, hhi⟩
      constructor
      · have h_in : (1 - α) * pTrue m ≤ klnrsClampedProb R ε hLDP z₀ v m := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_in (le_of_lt hm)]
      · have h_in : klnrsClampedProb R ε hLDP z₀ v m ≤ (1 + α) * pTrue m := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_in (le_of_lt hm)]
    · have hz0 : (R z₀).p m = 0 := le_antisymm (le_of_not_gt hm) ((R z₀).nonneg m)
      simp [hz0]
  have hA_lo : (1 - α) * Real.exp (-ε) ≤ klnrsAcceptMass R ε hLDP z₀ v := by
    unfold klnrsAcceptMass
    calc
      (1 - α) * Real.exp (-ε) = (1 - α) * (Real.exp (-ε) * ∑ m : M, Q.p m) := by
            rw [Q.sum_one, mul_one]
      _ = ∑ m : M, (1 - α) * ((R z₀).p m * pTrue m) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by rw [hid_num m]
      _ ≤ ∑ m : M, (R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m :=
            Finset.sum_le_sum fun m _ => (hmult_pt m).1
  have hA_hi : klnrsAcceptMass R ε hLDP z₀ v ≤ (1 + α) * Real.exp (-ε) := by
    unfold klnrsAcceptMass
    calc
      ∑ m : M, (R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m
          ≤ ∑ m : M, (1 + α) * ((R z₀).p m * pTrue m) :=
            Finset.sum_le_sum fun m _ => (hmult_pt m).2
      _ = (1 + α) * (Real.exp (-ε) * ∑ m : M, Q.p m) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by rw [hid_num m]
      _ = (1 + α) * Real.exp (-ε) := by rw [Q.sum_one, mul_one]
  have hpt_abs : ∀ m : M,
      |(klnrsRejDist R ε hLDP z₀ v).p m - Q.p m| ≤ β * Q.p m := by
    intro m
    dsimp only [klnrsRejDist]
    have hA_pos : 0 < klnrsAcceptMass R ε hLDP z₀ v := klnrsAcceptMass_pos R ε hLDP z₀ v
    have hlo_div : (1 - α) / (1 + α) * Q.p m ≤
        ((R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m) / klnrsAcceptMass R ε hLDP z₀ v := by
      have h1 : (1 - α) * (Real.exp (-ε) * Q.p m) ≤
          (R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m := by
        rw [← hid_num m]; exact (hmult_pt m).1
      rw [div_mul_eq_mul_div, le_div_iff₀ hA_pos, div_mul_eq_mul_div, div_le_iff₀ h1pα_pos]
      calc
        (1 - α) * Q.p m * klnrsAcceptMass R ε hLDP z₀ v
            ≤ (1 - α) * Q.p m * ((1 + α) * Real.exp (-ε)) := by
              refine mul_le_mul_of_nonneg_left hA_hi (mul_nonneg (le_of_lt h1α_pos) (Q.nonneg m))
        _ = ((1 - α) * (Real.exp (-ε) * Q.p m)) * (1 + α) := by ring
        _ ≤ ((R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m) * (1 + α) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt h1pα_pos)
    have hhi_div : ((R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m) / klnrsAcceptMass R ε hLDP z₀ v ≤
        (1 + α) / (1 - α) * Q.p m := by
      have h2 : (R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m ≤
          (1 + α) * (Real.exp (-ε) * Q.p m) := by
        rw [← hid_num m]; exact (hmult_pt m).2
      rw [div_le_iff₀ hA_pos]
      have hden_pos : 0 < (1 - α) * Real.exp (-ε) := mul_pos h1α_pos (Real.exp_pos (-ε))
      calc
        (R z₀).p m * klnrsClampedProb R ε hLDP z₀ v m
            ≤ (1 + α) * (Real.exp (-ε) * Q.p m) := h2
        _ = ((1 + α) / (1 - α) * Q.p m) * ((1 - α) * Real.exp (-ε)) := by
              field_simp [ne_of_gt h1α_pos]
        _ ≤ ((1 + α) / (1 - α) * Q.p m) * klnrsAcceptMass R ε hLDP z₀ v := by
              refine mul_le_mul_of_nonneg_left hA_lo ?_
              exact mul_nonneg (div_nonneg (le_of_lt h1pα_pos) (le_of_lt h1α_pos)) (Q.nonneg m)
    have hlow_err : 1 - β ≤ (1 - α) / (1 + α) := by
      rw [le_div_iff₀ h1pα_pos]
      dsimp only [α]
      nlinarith
    have hhi_err : (1 + α) / (1 - α) ≤ 1 + β := by
      rw [div_le_iff₀ h1α_pos]
      dsimp only [α]
      nlinarith
    rw [abs_le]
    constructor
    · have hmul : (1 - β) * Q.p m ≤ (1 - α) / (1 + α) * Q.p m :=
        mul_le_mul_of_nonneg_right hlow_err (Q.nonneg m)
      linarith
    · have hmul : (1 + α) / (1 - α) * Q.p m ≤ (1 + β) * Q.p m :=
        mul_le_mul_of_nonneg_right hhi_err (Q.nonneg m)
      linarith
  refine ⟨hpt_abs, ?_⟩
  unfold tvDist
  calc
    (1 / 2 : ℝ) * ∑ m : M, |((klnrsRejDist R ε hLDP z₀ v).p m) - Q.p m|
        ≤ (1 / 2 : ℝ) * ∑ m : M, β * Q.p m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hpt_abs m) (by norm_num)
    _ = (1 / 2 : ℝ) * (β * ∑ m : M, Q.p m) := by rw [← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * β := by rw [Q.sum_one, mul_one]
    _ ≤ β := by linarith

/-- Simulated `r`-step prefix transcript distribution using KLNRS dummy-`x₀` rejection sampling
against statistical query oracle `v`. -/
noncomputable def klnrsSimPrefix {Z M H : Type*} [Fintype M]
    (P : AdaptiveLDPProtocol Z M H) {ε : ℝ} (hPure : IsPureLDPProtocol P ε) (z₀ : Z)
    (v : BoundedSQ Z → ℝ) : (r : Nat) → r ≤ P.rounds → ProbDist (Fin r → M)
  | 0, _ => finZeroProbDist M
  | r + 1, hr =>
      let prev := klnrsSimPrefix P hPure z₀ v r (Nat.le_of_succ_le hr)
      let jr : Fin P.rounds := ⟨r, hr⟩
      bindProbDist prev fun hist =>
        extendHistProbDist r hist (klnrsRejDist (P.randomizer jr hist) ε (hPure.2 jr hist) z₀ v)

/-- Full `n`-round KLNRS SQ-simulated transcript distribution `klnrsSimProtocol`. -/
noncomputable def klnrsSimProtocol {Z M H : Type*} [Fintype M]
    (P : AdaptiveLDPProtocol Z M H) (ε : ℝ) (hPure : IsPureLDPProtocol P ε) (z₀ : Z)
    (v : BoundedSQ Z → ℝ) : ProbDist (Fin P.rounds → M) :=
  klnrsSimPrefix P hPure z₀ v P.rounds le_rfl

private theorem tvDist_extend_eq {M : Type*} [Fintype M] (r : Nat) (hist : Fin r → M)
    (A B : ProbDist M) :
    tvDist (extendHistProbDist r hist A) (extendHistProbDist r hist B) = tvDist A B := by
  let : DecidableEq (Fin r → M) := Classical.decEq _
  unfold tvDist extendHistProbDist
  congr 1
  rw [Fintype.sum_equiv (splitHistEquiv M r)
    (fun f => |(if (fun i : Fin r => f i.castSucc) = hist then A.p (f ⟨r, Nat.lt_succ_self r⟩) else 0) -
      (if (fun i : Fin r => f i.castSucc) = hist then B.p (f ⟨r, Nat.lt_succ_self r⟩) else 0)|)
    (fun p => |(if p.1 = hist then A.p p.2 else 0) - (if p.1 = hist then B.p p.2 else 0)|)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ g : Fin r → M,
      (∑ m : M, |(if g = hist then A.p m else 0) - (if g = hist then B.p m else 0)|) =
        if g = hist then ∑ m : M, |A.p m - B.p m| else 0 := fun g => by
    split_ifs with hg
    · rfl
    · simp
  simp_rw [hrow]
  simp

private theorem klnrs_prefix_tv_bound {Z M H : Type*} [Fintype Z] [Fintype M]
    (P : AdaptiveLDPProtocol Z M H) (ε : ℝ) (hPure : IsPureLDPProtocol P ε) (z₀ : Z)
    (D : ProbDist Z) (v : BoundedSQ Z → ℝ) {β_step τ : ℝ} (hβ0 : 0 ≤ β_step) (hβ1 : β_step ≤ 1)
    (hτ : τ ≤ β_step * Real.exp (-2 * ε) / 4) (hv : IsAccurateSQOracle D τ v) :
    ∀ (r : Nat) (hr : r ≤ P.rounds),
      tvDist (klnrsSimPrefix P hPure z₀ v r hr) (runProtocolPrefix P D r hr) ≤
        (r : ℝ) * β_step
  | 0, _ => by
      change tvDist (finZeroProbDist M) (finZeroProbDist M) ≤ _
      rw [tvDist_self]; simp
  | r + 1, hr => by
      have ih := klnrs_prefix_tv_bound P ε hPure z₀ D v hβ0 hβ1 hτ hv r (Nat.le_of_succ_le hr)
      let K₁ : (Fin r → M) → ProbDist (Fin (r + 1) → M) := fun hist =>
        extendHistProbDist r hist (klnrsRejDist (P.randomizer ⟨r, hr⟩ hist) ε (hPure.2 ⟨r, hr⟩ hist) z₀ v)
      let K₂ : (Fin r → M) → ProbDist (Fin (r + 1) → M) := fun hist =>
        extendHistProbDist r hist (bindProbDist D (fun z => P.randomizer ⟨r, hr⟩ hist z))
      have hcomp := tvDist_bindProbDist_comp
        (klnrsSimPrefix P hPure z₀ v r (Nat.le_of_succ_le hr))
        (runProtocolPrefix P D r (Nat.le_of_succ_le hr)) K₁ K₂
      have hstep_bd : ∀ hist : Fin r → M,
          tvDist (klnrsRejDist (P.randomizer ⟨r, hr⟩ hist) ε (hPure.2 ⟨r, hr⟩ hist) z₀ v)
            (bindProbDist D (fun z => P.randomizer ⟨r, hr⟩ hist z)) ≤ β_step := fun hist =>
        (klnrs_single_step_tv_bound (P.randomizer ⟨r, hr⟩ hist) ε (hPure.2 ⟨r, hr⟩ hist)
          z₀ D hβ0 hβ1 hτ v hv).2
      have hexp_bd : expect (klnrsSimPrefix P hPure z₀ v r (Nat.le_of_succ_le hr))
          (fun hist => tvDist (K₁ hist) (K₂ hist)) ≤ β_step := by
        calc
          _ ≤ expect (klnrsSimPrefix P hPure z₀ v r (Nat.le_of_succ_le hr)) (fun _ => β_step) := by
                refine expect_le_expect _ fun hist => ?_
                dsimp only [K₁, K₂]
                rw [tvDist_extend_eq]
                exact hstep_bd hist
          _ = β_step := expect_const _ _
      have htot : tvDist (klnrsSimPrefix P hPure z₀ v (r + 1) hr)
          (runProtocolPrefix P D (r + 1) hr) ≤ (r : ℝ) * β_step + β_step :=
        le_trans hcomp (add_le_add ih hexp_bd)
      have hcast : ((r + 1 : Nat) : ℝ) * β_step = (r : ℝ) * β_step + β_step := by
        push_cast; ring
      linarith

/-- **KLNRS '08/'11 Main `LDP → SQ` Simulation Theorem (`klnrs_adaptive_ldp_to_sq`):**
Any `n`-user adaptive pure `ε`-LDP protocol `P` (`1 ≤ n`) is simulated within total variation
distance `β` (`0 ≤ β ≤ 1`) by a deterministic statistical-query simulator `klnrsSimProtocol`
making queries `q_m(z) = R(z, m) / (e^ε R(z₀, m))` of tolerance
`τ ≤ β / (4 * n * e^{2ε})`. Consequently, every hypothesis event `Good : H → Prop` holds under
the decoded SQ output with probability at least `Pr_LDP[Good] - β`. -/
theorem klnrs_adaptive_ldp_to_sq {Z M H : Type*} [Fintype Z] [Fintype M] [Fintype H]
    [DecidableEq H] (P : AdaptiveLDPProtocol Z M H) (hn : 1 ≤ P.rounds)
    (ε : ℝ) (hPure : IsPureLDPProtocol P ε) (z₀ : Z) (D : ProbDist Z)
    {β τ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hτ : τ ≤ β / (4 * (P.rounds : ℝ) * Real.exp (2 * ε)))
    (v : BoundedSQ Z → ℝ) (hv : IsAccurateSQOracle D τ v) :
    tvDist (klnrsSimProtocol P ε hPure z₀ v) (runProtocolDist P D) ≤ β ∧
    ∀ (Good : H → Prop) [DecidablePred Good],
      probEvent (mapProbDist P.decode (runProtocolDist P D)) Good - β ≤
        probEvent (mapProbDist P.decode (klnrsSimProtocol P ε hPure z₀ v)) Good := by
  let β_step : ℝ := β / (P.rounds : ℝ)
  have hn_pos : (0 : ℝ) < (P.rounds : ℝ) := by exact_mod_cast hn
  have hβs0 : 0 ≤ β_step := div_nonneg hβ0 (le_of_lt hn_pos)
  have hβs1 : β_step ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (P.rounds : ℝ) := by exact_mod_cast hn
    exact (div_le_one hn_pos).mpr (le_trans hβ1 h1)
  have hτ' : τ ≤ β_step * Real.exp (-2 * ε) / 4 := by
    have heq : β_step * Real.exp (-2 * ε) / 4 = β / (4 * (P.rounds : ℝ) * Real.exp (2 * ε)) := by
      dsimp only [β_step]
      rw [show (-2 * ε : ℝ) = -(2 * ε) by ring, Real.exp_neg]
      field_simp [ne_of_gt hn_pos, ne_of_gt (Real.exp_pos (2 * ε))]
    linarith
  have htv := klnrs_prefix_tv_bound P ε hPure z₀ D v hβs0 hβs1 hτ' hv P.rounds le_rfl
  have hmul : (P.rounds : ℝ) * β_step = β := by
    dsimp only [β_step]; field_simp [ne_of_gt hn_pos]
  rw [hmul] at htv
  refine ⟨htv, fun Good _ => ?_⟩
  have hmap := tvDist_mapProbDist_le P.decode (klnrsSimProtocol P ε hPure z₀ v) (runProtocolDist P D)
  have hev := tvDist_probEvent_le (mapProbDist P.decode (klnrsSimProtocol P ε hPure z₀ v))
    (mapProbDist P.decode (runProtocolDist P D)) Good
  rcases abs_le.mp (le_trans hev (le_trans hmap htv)) with ⟨hlo, _⟩
  linarith

/-- **Mandatory Pure-`ε` Guard — Counterexample 1 (`approx_ldp_breaks_zero_support_rejection`):**
Under `(0, δ)`-approximate LDP with `δ > 0`, a randomizer can assign zero mass to `m = true` on
dummy input `z₀ = false` while assigning mass `δ` on `z = true`. Every rejection sampler drawing
candidates from `R z₀` assigns `0` mass to `true` and suffers total variation error `≥ δ` on `z = true`
(and `≥ 1 - (1 - δ)^n` across `n` users). -/
theorem approx_ldp_breaks_zero_support_rejection {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ R : Bool → ProbDist Bool,
      IsApproxLDPKernel R 0 δ ∧
      (R false).p true = 0 ∧
      (R true).p true = δ ∧
      ∀ Q : ProbDist Bool, Q.p true = 0 → δ ≤ tvDist Q (R true) := by
  let R : Bool → ProbDist Bool := fun b =>
    { p := fun m => match b, m with
        | false, false => 1
        | false, true => 0
        | true, false => 1 - δ
        | true, true => δ
      nonneg := fun m => by cases b <;> cases m <;> linarith
      sum_one := by cases b <;> simp }
  refine ⟨R, ⟨le_rfl, le_of_lt hδ0, fun z z' E _ => ?_⟩, rfl, rfl, fun Q hQ0 => ?_⟩
  · rw [Real.exp_zero, one_mul]
    have htv_bd : tvDist (R z) (R z') ≤ δ := by
      cases z <;> cases z'
      · simp [tvDist_self]; exact le_of_lt hδ0
      · unfold tvDist; dsimp only [R]; simp [abs_of_nonneg (le_of_lt hδ0)]; linarith
      · unfold tvDist; dsimp only [R]; simp [abs_of_nonneg (le_of_lt hδ0)]; linarith
      · simp [tvDist_self]; exact le_of_lt hδ0
    have hdiff := tvDist_probEvent_le (R z) (R z') E
    linarith [(abs_le.mp hdiff).2]
  · have hev := tvDist_probEvent_le Q (R true) (fun m => m = true)
    have hq : probEvent Q (fun m => m = true) = 0 := by
      unfold probEvent; simp [hQ0]
    have hr : probEvent (R true) (fun m => m = true) = δ := by
      unfold probEvent; simp [R]
    rw [hq, hr, zero_sub, abs_neg, abs_of_nonneg (le_of_lt hδ0)] at hev
    exact hev

/-- **Mandatory Pure-`ε` Guard — Counterexample 2 (`approx_ldp_breaks_bounded_ratio_rejection`):**
Even under strictly positive full support (`∀ z m, 0 < (R z).p m`), `(0, δ)`-approximate LDP
(`0 < δ ≤ 1/2`) admits likelihood ratios `R(true, true) / R(false, true)` exceeding **any**
prescribed bound `B`, breaking any `e^{2ε}`-bounded rejection sampling query normalization. -/
theorem approx_ldp_breaks_bounded_ratio_rejection {δ B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hB : 1 ≤ B) :
    ∃ R : Bool → ProbDist Bool,
      IsApproxLDPKernel R 0 δ ∧
      (∀ z m, 0 < (R z).p m) ∧
      B < (R true).p true / (R false).p true := by
  let η : ℝ := δ / (2 * B)
  have hη_pos : 0 < η := div_pos hδ0 (by linarith)
  have hη_le : η ≤ δ / 2 := by
    dsimp only [η]
    exact div_le_div_of_nonneg_left (le_of_lt hδ0) (by norm_num) (by linarith)
  have hη_quarter : η ≤ 1 / 4 := by linarith
  let R : Bool → ProbDist Bool := fun b =>
    { p := fun m => match b, m with
        | false, false => 1 - η
        | false, true => η
        | true, false => 1 - δ
        | true, true => δ
      nonneg := fun m => by cases b <;> cases m <;> linarith
      sum_one := by cases b <;> simp }
  refine ⟨R, ⟨le_rfl, le_of_lt hδ0, fun z z' E _ => ?_⟩, fun z m => ?_, ?_⟩
  · rw [Real.exp_zero, one_mul]
    have htv_bd : tvDist (R z) (R z') ≤ δ := by
      have hδη : 0 ≤ δ - η := by linarith
      cases z <;> cases z'
      · simp [tvDist_self]; exact le_of_lt hδ0
      · unfold tvDist; dsimp only [R]; simp
        rw [abs_sub_comm η δ, abs_of_nonneg hδη]
        linarith
      · unfold tvDist; dsimp only [R]; simp
        rw [abs_sub_comm η δ, abs_of_nonneg hδη]
        linarith
      · simp [tvDist_self]; exact le_of_lt hδ0
    have hdiff := tvDist_probEvent_le (R z) (R z') E
    linarith [(abs_le.mp hdiff).2]
  · cases z <;> cases m <;> dsimp only [R] <;> linarith
  · dsimp only [R, η]
    have hne : δ ≠ 0 := ne_of_gt hδ0
    have hdiv : δ / (δ / (2 * B)) = 2 * B := by field_simp [hne]
    rw [hdiv]
    linarith

end KLNRSSimulation

/-! ## Section 4: `SQ → Pure ε-LDP` via Randomized Response & Kearns `SQ → PAC` -/

section SQToLDPAndPAC

/-- 1-bit randomized-response local randomizer evaluating a `[0, 1]`-bounded statistical query
`q : BoundedSQ Z` with pure `ε`-LDP (`ε > 0`). Outputs `true` with probability
`1/(e^ε + 1) + ((e^ε - 1)/(e^ε + 1)) * q(z)`. -/
noncomputable def rrSQRandomizer {Z : Type*} (q : BoundedSQ Z) (ε : ℝ) (hε : 0 ≤ ε) :
    Z → ProbDist Bool := fun z =>
  let eε := Real.exp ε
  let p1 := (1 + (eε - 1) * q.1 z) / (eε + 1)
  { p := fun b => if b then p1 else 1 - p1
    nonneg := fun b => by
      have he1 : 1 ≤ eε := Real.one_le_exp hε
      have hden : 0 < eε + 1 := by linarith
      have hq0 := (q.2 z).1
      have hq1 := (q.2 z).2
      have hnum_ge : 1 ≤ 1 + (eε - 1) * q.1 z := by nlinarith
      have hnum_le : 1 + (eε - 1) * q.1 z ≤ eε := by nlinarith
      dsimp only [p1]
      split_ifs
      · exact div_nonneg (by linarith) (le_of_lt hden)
      · rw [sub_nonneg, div_le_one hden]; linarith
    sum_one := by simp }

/-- `rrSQRandomizer q ε` satisfies exact pure `ε`-local differential privacy. -/
theorem rrSQ_isPureLDP {Z : Type*} (q : BoundedSQ Z) {ε : ℝ} (hε : 0 ≤ ε) :
    IsPureLDP (rrSQRandomizer q ε hε) ε := by
  refine ⟨hε, fun z z' b => ?_⟩
  let eε := Real.exp ε
  have he1 : 1 ≤ eε := Real.one_le_exp hε
  have hden : 0 < eε + 1 := by linarith
  have hbd : ∀ w : Z,
      1 / (eε + 1) ≤ (1 + (eε - 1) * q.1 w) / (eε + 1) ∧
      (1 + (eε - 1) * q.1 w) / (eε + 1) ≤ eε / (eε + 1) := fun w => by
    have hq0 := (q.2 w).1
    have hq1 := (q.2 w).2
    constructor
    · exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hden)
    · exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hden)
  have hcompl : ∀ w : Z,
      1 / (eε + 1) ≤ 1 - (1 + (eε - 1) * q.1 w) / (eε + 1) ∧
      1 - (1 + (eε - 1) * q.1 w) / (eε + 1) ≤ eε / (eε + 1) := fun w => by
    have hbw := hbd w
    have h1 : 1 - eε / (eε + 1) = 1 / (eε + 1) := by field_simp [ne_of_gt hden]; ring
    have h2 : 1 - 1 / (eε + 1) = eε / (eε + 1) := by field_simp [ne_of_gt hden]; ring
    exact ⟨by linarith, by linarith⟩
  dsimp only [rrSQRandomizer]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hz := (hcompl z).2
    have hz' := (hcompl z').1
    calc
      1 - (1 + (eε - 1) * q.1 z) / (eε + 1) ≤ eε / (eε + 1) := hz
      _ = eε * (1 / (eε + 1)) := by ring
      _ ≤ eε * (1 - (1 + (eε - 1) * q.1 z') / (eε + 1)) :=
            mul_le_mul_of_nonneg_left hz' (by linarith)
  · simp only [↓reduceIte]
    have hz := (hbd z).2
    have hz' := (hbd z').1
    calc
      (1 + (eε - 1) * q.1 z) / (eε + 1) ≤ eε / (eε + 1) := hz
      _ = eε * (1 / (eε + 1)) := by ring
      _ ≤ eε * ((1 + (eε - 1) * q.1 z') / (eε + 1)) :=
            mul_le_mul_of_nonneg_left hz' (by linarith)

/-- Unbiased scalar decoder for `rrSQRandomizer`: `((e^ε + 1)/(e^ε - 1)) * (1[b] - 1/(e^ε + 1))`. -/
noncomputable def rrDecode (ε : ℝ) (b : Bool) : ℝ :=
  ((Real.exp ε + 1) / (Real.exp ε - 1)) * ((if b then 1 else 0) - 1 / (Real.exp ε + 1))

/-- Exact unbiasedness of 1-bit randomized response: `𝔼[rrDecode ε Y] = 𝔼_D[q]`. -/
theorem rrSQ_unbiased {Z : Type*} [Fintype Z] (D : ProbDist Z) (q : BoundedSQ Z)
    {ε : ℝ} (hε : 0 < ε) :
    expect (bindProbDist D (rrSQRandomizer q ε (le_of_lt hε))) (rrDecode ε) = sqExpect D q := by
  rw [expect_bindProbDist]
  unfold sqExpect expect
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hden1 : Real.exp ε + 1 ≠ 0 := by linarith
  have hden2 : Real.exp ε - 1 ≠ 0 := by linarith
  have hbit : expect (rrSQRandomizer q ε (le_of_lt hε) z) (rrDecode ε) = q.1 z := by
    unfold expect rrSQRandomizer rrDecode
    dsimp only
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    field_simp [hden1, hden2]
    ring
  dsimp only
  rw [show (∑ ω : Bool, (rrSQRandomizer q ε (le_of_lt hε) z).p ω * rrDecode ε ω) = q.1 z from hbit]

/-- Empirical average of `m` independent 1-bit randomized-response outputs `ω : Fin m → Bool`. -/
noncomputable def rrEmpAvg {m : Nat} (ε : ℝ) (ω : Fin m → Bool) : ℝ :=
  (∑ i : Fin m, rrDecode ε (ω i)) / (m : ℝ)

/-- **Exponential Hoeffding Concentration for Pure `ε`-LDP SQ Simulation (`rrSQ_hoeffding_concentration`):**
Averaging `m ≥ 1` independent 1-bit `ε`-LDP randomized responses estimates `𝔼_D[q]` within
tolerance `τ` (`0 ≤ τ`, `1/(e^ε + 1) ≤ μ - τ * (e^ε - 1)/(e^ε + 1)` and `μ + ... ≤ 1`, or for
general `τ` bounded inside `[0, 1]`) with failure probability at most
`2 * exp(-2 * τ^2 * ((e^ε - 1)/(e^ε + 1))^2 * m)`. -/
theorem rrSQ_hoeffding_concentration {Z : Type*} [Fintype Z] (D : ProbDist Z) (q : BoundedSQ Z)
    {ε τ : ℝ} (hε : 0 < ε) (hτ0 : 0 ≤ τ) {m : Nat} (hm : 1 ≤ m)
    (hlo : τ * ((Real.exp ε - 1) / (Real.exp ε + 1)) ≤
      (1 + (Real.exp ε - 1) * sqExpect D q) / (Real.exp ε + 1))
    (hhi : (1 + (Real.exp ε - 1) * sqExpect D q) / (Real.exp ε + 1) +
      τ * ((Real.exp ε - 1) / (Real.exp ε + 1)) ≤ 1) :
    let marginal := bindProbDist D (rrSQRandomizer q ε (le_of_lt hε))
    probEvent (iidProbDist Bool m marginal)
      (fun ω => τ ≤ |rrEmpAvg ε ω - sqExpect D q|) ≤
      2 * Real.exp (-2 * τ ^ 2 * ((Real.exp ε - 1) / (Real.exp ε + 1)) ^ 2 * (m : ℝ)) := by
  intro marginal
  have he : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hden1 : 0 < Real.exp ε + 1 := by linarith
  have hden2 : 0 < Real.exp ε - 1 := by linarith
  let c : ℝ := (Real.exp ε - 1) / (Real.exp ε + 1)
  have hc_pos : 0 < c := div_pos hden2 hden1
  let δ : ℝ := (1 + (Real.exp ε - 1) * sqExpect D q) / (Real.exp ε + 1)
  let η : ℝ := τ * c
  have hη0 : 0 ≤ η := mul_nonneg hτ0 (le_of_lt hc_pos)
  have hmarg_true : probEvent marginal (fun b => b = true) = δ := by
    unfold marginal probEvent bindProbDist rrSQRandomizer
    dsimp only
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
    unfold δ sqExpect expect
    have h1 : (∑ z : Z, D.p z * 1) / (Real.exp ε + 1) = 1 / (Real.exp ε + 1) := by
      simp_rw [mul_one, D.sum_one]
    have h2 : (∑ z : Z, D.p z * ((Real.exp ε - 1) * q.1 z)) / (Real.exp ε + 1) =
        ((Real.exp ε - 1) * ∑ z : Z, D.p z * q.1 z) / (Real.exp ε + 1) := by
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    calc
      (∑ z : Z, D.p z * ((1 + (Real.exp ε - 1) * q.1 z) / (Real.exp ε + 1)))
          = (∑ z : Z, (D.p z * 1 + D.p z * ((Real.exp ε - 1) * q.1 z)) / (Real.exp ε + 1)) := by
            refine Finset.sum_congr rfl fun z _ => by ring
      _ = (∑ z : Z, (D.p z * 1 + D.p z * ((Real.exp ε - 1) * q.1 z))) / (Real.exp ε + 1) :=
            (Finset.sum_div _ _ _).symm
      _ = (∑ z : Z, D.p z * 1 + ∑ z : Z, D.p z * ((Real.exp ε - 1) * q.1 z)) / (Real.exp ε + 1) := by
            rw [Finset.sum_add_distrib]
      _ = (∑ z : Z, D.p z * 1) / (Real.exp ε + 1) +
            (∑ z : Z, D.p z * ((Real.exp ε - 1) * q.1 z)) / (Real.exp ε + 1) := add_div _ _ _
      _ = (1 + (Real.exp ε - 1) * ∑ z : Z, D.p z * q.1 z) / (Real.exp ε + 1) := by
            rw [h1, h2]; ring
  have hmarg_false : probEvent marginal (fun b => !(b = true)) = 1 - δ := by
    have hnot : probEvent marginal (fun b => !(b = true)) = probEvent marginal (fun b => ¬(b = true)) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun b _ => by cases b <;> simp
    rw [hnot, probEvent_not marginal (fun b => b = true), hmarg_true]
  have hUp := iid_hasAllSubsetProdBound marginal (n := m) (fun _ b => b = true)
    (le_trans hη0 hlo) (fun _ => le_of_eq hmarg_true)
  have hLo := iid_hasAllSubsetProdBound marginal (n := m) (fun _ b => !(b = true))
    (by linarith) (fun _ => le_of_eq hmarg_false)
  have hhoef := ik10_hoeffding_two_sided (iidProbDist Bool m marginal)
    (fun i ω => decide (ω i = true)) hη0 hlo hhi hUp (by simpa using hLo)
  have hmono : probEvent (iidProbDist Bool m marginal) (fun ω => τ ≤ |rrEmpAvg ε ω - sqExpect D q|) ≤
      probEvent (iidProbDist Bool m marginal)
        (fun ω => η * (m : ℝ) ≤ |(hitCount (fun i ω => decide (ω i = true)) ω : ℝ) - δ * (m : ℝ)|) := by
    refine probEvent_mono _ fun ω hω => ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hcnt : (hitCount (fun i ω => decide (ω i = true)) ω : ℝ) =
        ∑ i : Fin m, if ω i then (1 : ℝ) else 0 := by
      unfold hitCount hitSet
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by by_cases h : ω i = true <;> simp [h]
    have herr_eq : (rrEmpAvg ε ω - sqExpect D q) * (m : ℝ) * c =
        (hitCount (fun i ω => decide (ω i = true)) ω : ℝ) - δ * (m : ℝ) := by
      rw [hcnt]
      unfold rrEmpAvg rrDecode
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hc_inv : ((Real.exp ε + 1) / (Real.exp ε - 1)) * c = 1 := by
        dsimp only [c]; field_simp [ne_of_gt hden1, ne_of_gt hden2]
      calc
        ((∑ i : Fin m, (Real.exp ε + 1) / (Real.exp ε - 1) *
            ((if ω i then (1 : ℝ) else 0) - 1 / (Real.exp ε + 1))) / (m : ℝ) - sqExpect D q) *
            (m : ℝ) * c
            = (∑ i : Fin m, ((if ω i then (1 : ℝ) else 0) - 1 / (Real.exp ε + 1)) *
                (((Real.exp ε + 1) / (Real.exp ε - 1)) * c)) -
                sqExpect D q * (m : ℝ) * c := by
              rw [sub_mul, div_mul_cancel₀ _ hm_ne, sub_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin m, ((if ω i then (1 : ℝ) else 0) - 1 / (Real.exp ε + 1))) -
              sqExpect D q * (m : ℝ) * c := by
              simp_rw [hc_inv, mul_one]
        _ = (∑ i : Fin m, if ω i then (1 : ℝ) else 0) -
              ((1 / (Real.exp ε + 1) + sqExpect D q * c) * (m : ℝ)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ = (∑ i : Fin m, if ω i then (1 : ℝ) else 0) - δ * (m : ℝ) := by
              congr 1; dsimp only [δ, c]; field_simp [ne_of_gt hden1]
    have h1 : η * (m : ℝ) ≤ |rrEmpAvg ε ω - sqExpect D q| * ((m : ℝ) * c) := by
      dsimp only [η]
      calc
        τ * c * (m : ℝ) = τ * ((m : ℝ) * c) := by ring
        _ ≤ |rrEmpAvg ε ω - sqExpect D q| * ((m : ℝ) * c) :=
              mul_le_mul_of_nonneg_right hω (mul_nonneg (le_of_lt hm_pos) (le_of_lt hc_pos))
    have h2 : |rrEmpAvg ε ω - sqExpect D q| * ((m : ℝ) * c) =
        |(hitCount (fun i ω => decide (ω i = true)) ω : ℝ) - δ * (m : ℝ)| := by
      rw [← herr_eq, abs_mul, abs_mul, abs_of_pos hm_pos, abs_of_pos hc_pos]
      ring
    linarith
  have hexp_eq : -2 * η ^ 2 * (m : ℝ) =
      -2 * τ ^ 2 * ((Real.exp ε - 1) / (Real.exp ε + 1)) ^ 2 * (m : ℝ) := by
    dsimp only [η, c]; ring
  rw [hexp_eq] at hhoef
  exact le_trans hmono hhoef

/-- **Kearns (`J. ACM` '98) `SQ → PAC` Empirical Simulation (`sq_to_pac_hoeffding`):**
For any Boolean predicate query `p : Z → Bool`, the empirical frequency over `m ≥ 1` i.i.d.
samples from `D` approximates `Pr_D[p]` within `τ` (`0 ≤ τ ≤ min μ (1 - μ)`) with failure
probability at most `2 * exp(-2 * τ^2 * m)`. -/
theorem sq_to_pac_hoeffding {Z : Type*} [Fintype Z] (D : ProbDist Z) (p : Z → Bool)
    {τ : ℝ} (hτ0 : 0 ≤ τ) {m : Nat} (_hm : 1 ≤ m)
    (hlo : τ ≤ probEvent D (fun z => p z = true))
    (hhi : probEvent D (fun z => p z = true) + τ ≤ 1) :
    let μ := probEvent D (fun z => p z = true)
    probEvent (iidProbDist Z m D)
      (fun zs => τ * (m : ℝ) ≤ |(hitCount (fun i zs => p (zs i)) zs : ℝ) - μ * (m : ℝ)|) ≤
      2 * Real.exp (-2 * τ ^ 2 * (m : ℝ)) := by
  intro μ
  have hUp := iid_hasAllSubsetProdBound D (n := m) (fun _ z => p z = true)
    (probEvent_nonneg D (fun z => p z = true)) (fun _ => le_rfl)
  have hLo := iid_hasAllSubsetProdBound D (n := m) (fun _ z => !(p z = true))
    (δ := 1 - probEvent D (fun z => p z = true))
    (by linarith [probEvent_le_one D (fun z => p z = true)])
    (fun _ => by
      have hnot : probEvent D (fun z => !(p z = true)) = probEvent D (fun z => ¬(p z = true)) := by
        unfold probEvent; refine Finset.sum_congr rfl fun z _ => by cases p z <;> simp
      rw [hnot, probEvent_not D (fun z => p z = true)])
  have hhoef := ik10_hoeffding_two_sided (iidProbDist Z m D)
    (fun i zs => decide (p (zs i) = true)) (δ := probEvent D (fun z => p z = true)) hτ0 hlo hhi hUp
    (by simpa using hLo)
  refine le_trans (probEvent_mono _ fun zs hzs => ?_) hhoef
  have hcnt : hitCount (fun i zs => decide (p (zs i) = true)) zs =
      hitCount (fun i zs => p (zs i)) zs := by
    unfold hitCount; simp
  rwa [hcnt]

/-- **Bidirectional KLNRS '08/'11 + Kearns '98 Equivalence (`klnrs_ldp_iff_sq`):**
Unites both simulation directions:
1. **`LDP → SQ` (`klnrs_adaptive_ldp_to_sq`):** Every `n`-user adaptive pure `ε`-LDP protocol
   is simulated within `TV ≤ β` using dummy-`x₀` rejection sampling with SQ tolerance
   `τ ≤ β / (4 * n * e^{2ε})`.
2. **`SQ → Pure ε-LDP` (`rrSQ_isPureLDP` + `rrSQ_hoeffding_concentration`):** Every bounded SQ
   query admits a `1`-bit pure `ε`-LDP randomized-response protocol concentrating around `𝔼_D[q]`
   at rate `2 * exp(-2 * τ^2 * ((e^ε - 1)/(e^ε + 1))^2 * m)`.
3. **Pure-`ε` Guard:** `(0, δ)`-LDP (`δ > 0`) breaks bounded-ratio rejection sampling. -/
theorem klnrs_ldp_iff_sq :
    (∀ {Z M H : Type*} [Fintype Z] [Fintype M] [Fintype H] [DecidableEq H]
      (P : AdaptiveLDPProtocol Z M H), 1 ≤ P.rounds →
      ∀ (ε : ℝ) (hPure : IsPureLDPProtocol P ε) (z₀ : Z) (D : ProbDist Z)
      {β τ : ℝ}, 0 ≤ β → β ≤ 1 → τ ≤ β / (4 * (P.rounds : ℝ) * Real.exp (2 * ε)) →
      ∀ v : BoundedSQ Z → ℝ, IsAccurateSQOracle D τ v →
      tvDist (klnrsSimProtocol P ε hPure z₀ v) (runProtocolDist P D) ≤ β) ∧
    (∀ {Z : Type*} [Fintype Z] (D : ProbDist Z) (q : BoundedSQ Z) {ε τ : ℝ} (hε : 0 < ε),
      0 ≤ τ → ∀ {m : Nat}, 1 ≤ m →
      τ * ((Real.exp ε - 1) / (Real.exp ε + 1)) ≤
        (1 + (Real.exp ε - 1) * sqExpect D q) / (Real.exp ε + 1) →
      (1 + (Real.exp ε - 1) * sqExpect D q) / (Real.exp ε + 1) +
        τ * ((Real.exp ε - 1) / (Real.exp ε + 1)) ≤ 1 →
      IsPureLDP (rrSQRandomizer q ε (le_of_lt hε)) ε ∧
      probEvent (iidProbDist Bool m (bindProbDist D (rrSQRandomizer q ε (le_of_lt hε))))
        (fun ω => τ ≤ |rrEmpAvg ε ω - sqExpect D q|) ≤
        2 * Real.exp (-2 * τ ^ 2 * ((Real.exp ε - 1) / (Real.exp ε + 1)) ^ 2 * (m : ℝ))) ∧
    (∀ {δ B : ℝ}, 0 < δ → δ ≤ 1 / 2 → 1 ≤ B →
      ∃ R : Bool → ProbDist Bool, IsApproxLDPKernel R 0 δ ∧
        (∀ z m, 0 < (R z).p m) ∧ B < (R true).p true / (R false).p true) :=
  ⟨fun P hn ε hPure z₀ D _ _ hβ0 hβ1 hτ v hv =>
      (klnrs_adaptive_ldp_to_sq P hn ε hPure z₀ D hβ0 hβ1 hτ v hv).1,
   fun {_} _ D q {_ _} hε hτ0 {_} hm hlo hhi =>
      ⟨rrSQ_isPureLDP q (le_of_lt hε), rrSQ_hoeffding_concentration D q hε hτ0 hm hlo hhi⟩,
   fun hδ0 hδ1 hB => approx_ldp_breaks_bounded_ratio_rejection hδ0 hδ1 hB⟩

end SQToLDPAndPAC

/-! ## Section 5: Complexity-Barrier Guard (`SQdim(PARITY) = 2^n` vs. `PARITY ∈ NC¹ ⊆ P`) -/

section ComplexityBarrierGuard

/-- **Exponential SQ & Pure-`ε`-LDP Lower Bound on `PARITY` (`sq_ldp_parity_query_lower_bound`):**
Every bounded SQ oracle response `g : F2Vec n → ℚ` (`|g x| ≤ 1`) can correlate at level `≥ α > 0`
with at most `1 / α^2` of the `2^n` pairwise-orthogonal Walsh parity targets (`f2Dot S`).
Consequently, identifying an arbitrary parity from `2^n` candidates using `T` queries of
correlation `≥ α` requires `2^n * α^2 ≤ T` queries — and by `klnrs_adaptive_ldp_to_sq`, any
pure `ε`-LDP protocol answering within `(0, δ)`-vs-`SQ` budget inherits the exponential `2^n`
barrier. -/
theorem sq_ldp_parity_query_lower_bound (n : Nat) (k : Nat)
    (gs : Fin k → (F2Vec n → ℚ)) (hgs : ∀ j x, |gs j x| ≤ 1)
    (α : ℚ) (hα : 0 < α)
    (hcover : ∀ S ∈ allF2Vecs n, ∃ j : Fin k,
      α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
        (fun x => gs j x * walshChar S x) / (2 ^ n : ℚ)|) :
    (2 ^ n : ℚ) * α ^ 2 ≤ (k : ℚ) := by
  have hsq := sqdim_parity_lower_bound_walsh n
  have hnd := hsq.1.1
  have hlen := hsq.1.2.1
  let bucket : Fin k → List (F2Vec n) := fun j =>
    (allF2Vecs n).filter fun S =>
      decide (α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
        (fun x => gs j x * walshChar S x) / (2 ^ n : ℚ)|)
  have hsub_len : (allF2Vecs n).length ≤
      TardosBUVDPFingerprintingCore.ratSum (List.finRange k) (fun j => ((bucket j).length : ℚ)) := by
    have hle_nat : (allF2Vecs n).length ≤
        (List.finRange k).foldl (fun acc j => acc + (bucket j).length) 0 := by
      have hgen : ∀ L : List (F2Vec n),
          (∀ S ∈ L, ∃ j : Fin k,
            α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
              (fun x => gs j x * walshChar S x) / (2 ^ n : ℚ)|) →
          L.length ≤ ((List.finRange k).map fun j =>
            (L.filter fun S => decide (α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
              (fun x => gs j x * walshChar S x) / (2 ^ n : ℚ)|)).length).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons S rest ih =>
            have ih' := ih fun T hT => hL T (List.mem_cons_of_mem S hT)
            obtain ⟨j0, hj0⟩ := hL S List.mem_cons_self
            have hterm : ∀ j : Fin k,
                ((if decide (α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
                    (fun x => gs j x * walshChar S x) / (2 ^ n : ℚ)|) then 1 else 0) +
                  (rest.filter fun T => decide (α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
                    (fun x => gs j x * walshChar T x) / (2 ^ n : ℚ)|)).length) =
                ((S :: rest).filter fun T => decide (α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
                    (fun x => gs j x * walshChar T x) / (2 ^ n : ℚ)|)).length := fun j => by
              simp only [List.filter_cons]
              split_ifs
              · simp; omega
              · simp
            have hj_le : 1 ≤ ((List.finRange k).map fun j =>
                if decide (α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
                  (fun x => gs j x * walshChar S x) / (2 ^ n : ℚ)|) then 1 else 0).sum := by
              have hmem : (1 : Nat) ∈ (List.finRange k).map fun j =>
                  if decide (α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
                    (fun x => gs j x * walshChar S x) / (2 ^ n : ℚ)|) then 1 else 0 := by
                refine List.mem_map.mpr ⟨j0, List.mem_finRange j0, ?_⟩
                simp [hj0]
              exact List.le_sum_of_mem hmem
            have hsplit : ((List.finRange k).map fun j =>
                ((S :: rest).filter fun T => decide (α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
                    (fun x => gs j x * walshChar T x) / (2 ^ n : ℚ)|)).length).sum =
                ((List.finRange k).map fun j =>
                  if decide (α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
                    (fun x => gs j x * walshChar S x) / (2 ^ n : ℚ)|) then 1 else 0).sum +
                ((List.finRange k).map fun j =>
                  (rest.filter fun T => decide (α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
                    (fun x => gs j x * walshChar T x) / (2 ^ n : ℚ)|)).length).sum := by
              clear ih' hj_le hL
              induction List.finRange k with
              | nil => simp
              | cons a as iha =>
                  simp only [List.map_cons, List.sum_cons] at iha ⊢
                  have := hterm a
                  omega
            rw [List.length_cons, hsplit]
            omega
      have hfold_eq_sum : ∀ (l : List (Fin k)) (f : Fin k → Nat) (init : Nat),
          l.foldl (fun acc j => acc + f j) init = init + (l.map f).sum := by
        intro l f
        induction l with
        | nil => intro init; simp
        | cons a as iha =>
            intro init
            simp only [List.foldl_cons, List.map_cons, List.sum_cons, iha]
            omega
      rw [hfold_eq_sum, zero_add]
      exact hgen (allF2Vecs n) hcover
    have hfold_q : ∀ (l : List (Fin k)) (f : Fin k → Nat),
        ((l.foldl (fun acc j => acc + f j) 0 : Nat) : ℚ) =
          TardosBUVDPFingerprintingCore.ratSum l (fun j => (f j : ℚ)) := by
      intro l f
      have hgen : ∀ init : Nat,
          ((l.foldl (fun acc j => acc + f j) init : Nat) : ℚ) =
            (init : ℚ) + TardosBUVDPFingerprintingCore.ratSum l (fun j => (f j : ℚ)) := by
        induction l with
        | nil => intro init; simp
        | cons a as iha =>
            intro init
            simp only [List.foldl_cons, TardosBUVDPFingerprintingCore.ratSum_cons, iha]
            push_cast; ring
      simpa using hgen 0
    rw [← hfold_q (List.finRange k) (fun j => (bucket j).length)]
    exact_mod_cast hle_nat
  have hbucket_bd : ∀ j : Fin k, ((bucket j).length : ℚ) * α ^ 2 ≤ 1 := fun j => by
    refine hsq.2 (gs j) (hgs j) (bucket j) (hnd.filter _) α hα ?_
    intro S hS
    exact decide_eq_true_eq.mp (List.mem_filter.mp hS).2
  have hsum_bd : TardosBUVDPFingerprintingCore.ratSum (List.finRange k)
      (fun j => ((bucket j).length : ℚ) * α ^ 2) ≤ (k : ℚ) := by
    calc
      TardosBUVDPFingerprintingCore.ratSum (List.finRange k)
          (fun j => ((bucket j).length : ℚ) * α ^ 2)
          ≤ TardosBUVDPFingerprintingCore.ratSum (List.finRange k) (fun _ => (1 : ℚ)) :=
            TardosBUVDPFingerprintingCore.ratSum_le_ratSum fun j _ => hbucket_bd j
      _ = (k : ℚ) := by
            rw [TardosBUVDPFingerprintingCore.ratSum_const, List.length_finRange, mul_one]
  have hmul_sum : TardosBUVDPFingerprintingCore.ratSum (List.finRange k)
        (fun j => ((bucket j).length : ℚ) * α ^ 2) =
      TardosBUVDPFingerprintingCore.ratSum (List.finRange k)
        (fun j => ((bucket j).length : ℚ)) * α ^ 2 := by
    rw [TardosBUVDPFingerprintingCore.ratSum_mul_right]
  have hlen_q : ((allF2Vecs n).length : ℚ) = (2 ^ n : ℚ) := by exact_mod_cast hlen
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
  calc
    (2 ^ n : ℚ) * α ^ 2 = ((allF2Vecs n).length : ℚ) * α ^ 2 := by rw [hlen_q]
    _ ≤ TardosBUVDPFingerprintingCore.ratSum (List.finRange k)
          (fun j => ((bucket j).length : ℚ)) * α ^ 2 :=
          mul_le_mul_of_nonneg_right hsub_len hα2
    _ = TardosBUVDPFingerprintingCore.ratSum (List.finRange k)
          (fun j => ((bucket j).length : ℚ) * α ^ 2) := hmul_sum.symm
    _ ≤ (k : ℚ) := hsum_bd

/-- **Complexity-Barrier Guard (`klnrs_sq_parity_complexity_barrier_guard`):**
Proves simultaneously that:
1. `PARITY` has exponential statistical-query dimension `SQdim(PARITY) ≥ 2^n` (so both `SQ` and
   pure `ε`-LDP learners require `≥ 2^n * α^2` queries / `Ω(2^n)` rounds via `KLNRS`).
2. `PARITY` nonetheless lies in **`Uniform-TC⁰ ⊆ Uniform-NC¹ ⊆ P`** (`InUniformNC1 parityWord`,
   `InNC1 parityWord`, `InBM_P parityWord`, and `SATCertificate.InP parityWord`) while lying
   outside `AC⁰` (`¬ InUniformAC0 parityWord` and `AC0ParityLowerBound.parity_not_in_AC0`).
Thus exponential `SQ` / `ε`-LDP learning lower bounds do **not** imply circuit lower bounds beyond
`AC⁰` or `P ≠ NP` separations. -/
theorem klnrs_sq_parity_complexity_barrier_guard :
    (∀ n k : Nat, ∀ gs : Fin k → (F2Vec n → ℚ), (∀ j x, |gs j x| ≤ 1) →
      ∀ α : ℚ, 0 < α →
      (∀ S ∈ allF2Vecs n, ∃ j : Fin k,
        α ≤ |TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n)
          (fun x => gs j x * walshChar S x) / (2 ^ n : ℚ)|) →
      (2 ^ n : ℚ) * α ^ 2 ≤ (k : ℚ)) ∧
    (∀ {n : Nat} (x : F2Vec n),
      f2Dot (fun _ => true) x = AC0ParityLowerBound.parityWord (List.ofFn x)) ∧
    InUniformTC0 AC0ParityLowerBound.parityWord ∧
    InUniformNC1 AC0ParityLowerBound.parityWord ∧
    InNC1 AC0ParityLowerBound.parityWord ∧
    InBM_P AC0ParityLowerBound.parityWord ∧
    SATCertificate.InP AC0ParityLowerBound.parityWord ∧
    (¬ InUniformAC0 AC0ParityLowerBound.parityWord) := by
  have hhier := ac0_strictly_below_tc0_sub_nc1_sub_p
  have hTC0 := hhier.2.2.2.1
  have hNC1 : InUniformNC1 AC0ParityLowerBound.parityWord := hhier.2.1 _ hTC0
  have hBMP : InBM_P AC0ParityLowerBound.parityWord := hhier.2.2.1 _ hNC1
  exact ⟨sq_ldp_parity_query_lower_bound,
    fun x => parityVec_eq_parityWord x,
    hTC0, hNC1, hNC1.1, hBMP, AC0ParityLowerBound.parityWord_inP, hhier.2.2.2.2⟩

end ComplexityBarrierGuard

end PNP.KLNRSLDPtoSQEquivalenceCore
