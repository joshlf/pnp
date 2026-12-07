/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KLNRSLDPtoSQEquivalenceCore
import PNP.GKKRWHiddenMatchingQuantumCore
import PNP.RandomizedQueryAndCommCore

/-!
# Probabilistic Representation Dimension, Pure DP Sample Complexity, & 1-Way Communication

This module formalizes the foundational three-way characterization linking probabilistic
representation dimension (`PRDim`), pure differential privacy (`ε`-DP) sample complexity, and
public-coin one-way randomized communication complexity `R^{→,pub}`, together with the exponential
separation between probabilistic and deterministic representations of equality (`EQ_N`):

1. **Probabilistic & Deterministic Representation Dimension (`Section 1`):**
   - Defines distribution-relative misclassification `errProb`, probabilistic representation schemes
     `ProbRepScheme` (`HasPRDim eval d α β`), uniform deterministic representations
     `HasDetUniformRep`, and distributional deterministic representations `HasDetDistRep`.
2. **Feldman–Xiao '15 Equivalence `PRDim ↔ R^{→,pub}` (`Section 2`):**
   - Formalizes Feldman and Xiao (*SIAM J. Comput.* 44(6):1740–1764, 2015,
     `doi:10.1137/140991844`) for concept-evaluation `conceptEvalPromise eval`:
     - `oneWayPubComm_to_prdim`: any `d`-bit public-coin one-way protocol with worst-case error
       `≤ α * β` yields `HasPRDim eval d α β` via Fubini and Markov's inequality.
     - `prdim_to_oneWayPubComm`: any `HasPRDim eval d α β` yields a `d`-bit pure public-coin
       one-way protocol (`HasRandOneWayCost (conceptEvalPromise eval) d (α + (1 - α) * β + δ)`)
       for every `δ > 0`, via finite Yao minimax (`finite_yao_minimax`) combined with inverse-CDF
       public-coin quantization over `Fin M` (zero extra communication bits).
3. **Beimel–Nissim–Stemmer '13 Equivalence `PRDim ↔ Pure-DP` (`Section 3`):**
   - Formalizes Beimel, Nissim, and Stemmer (*ITCS '13*, `doi:10.1145/2422436.2422450`) and
     Beimel, Brenner, Kasiviswanathan, and Nissim (*Machine Learning* 94:401–437, 2014,
     `doi:10.1007/s10994-013-5404-1`):
     - `pureDP_to_prdim`: an `m`-sample pure `ε`-DP `(α, β)`-PAC learner produces `HasPRDim`
       by `m`-step group privacy from a fixed dummy dataset `S₀` followed by `T` i.i.d. boosts
       (using `iid_hasAllSubsetProdBound`), yielding bit dimension `d = O(m * ε + log log(1/β'))`.
     - `prdim_to_pureDP`: a `d`-bit probabilistic representation compiles into a pure `ε`-DP PAC
       learner (`bnsLearner`) via the Exponential Mechanism (`expMechRep`), proving both pure
       `ε`-DP (`bnsLearner_isPureDP`) and polynomial sample complexity
       `O((d + log(1/β)) * (1/α² + 1/(α * ε)))` (`bnsLearner_isPAC`).
4. **Finite & Asymptotic `EQ_N` Separation (`Section 4`):**
   - Proves `PRDim(EQ_N) = O(1)` (`eq_hasPRDim_constant` at `4` bits / `t = 6` bits, yielding
     constant `6`-bit `HasBPPCost (@eqEval k) 6` for every `N = 2 ^ k`) via random `𝔽₂` inner
     products (`f2Dot`), while every deterministic one-way protocol (`eq_oneWayDet_lower_bound`)
     and uniform representation (`eq_detUniformRep_lower_bound`) requires `d ≥ k = log₂ N`, and
     even distributional deterministic representations (`eq_detDistRep_lower_bound`) require
     `M ≥ k = log₂ N` hypotheses — illustrated by `decide` witnesses for `k = 3, 4`.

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

namespace PNP.FeldmanXiaoOneWayRepDimCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.GKKRWHiddenMatchingQuantumCore
open PNP.RandomizedQueryAndCommCore
open PNP.ResXorLinearAlgebraCore

/-! ## Section 1: Probabilistic & Deterministic Representation Dimension (`PRDim`, `DRDim`) -/

section RepDim

-- Canonical uniform distribution on `Fin n` when `0 < n`.
private noncomputable def finUnifProbDist (n : Nat) (hn : 0 < n) : ProbDist (Fin n) where
  p _ := (n : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg n)
  sum_one := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn0]

-- Event probability pulls back directly through `mapProbDist`.
private theorem probEvent_mapProbDist_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (D : ProbDist α) (E : β → Prop) [DecidablePred E] :
    probEvent (mapProbDist f D) E = probEvent D (fun a => E (f a)) := by
  unfold probEvent mapProbDist
  dsimp only
  calc
    (∑ b : β, if E b then ∑ a : α, if f a = b then D.p a else 0 else 0)
        = ∑ b : β, ∑ a : α, if E b then (if f a = b then D.p a else 0) else 0 := by
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    _ = ∑ a : α, ∑ b : β, if E b then (if f a = b then D.p a else 0) else 0 := Finset.sum_comm
    _ = ∑ a : α, if E (f a) then D.p a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hrow : (∑ b : β, if E b then (if f a = b then D.p a else 0) else 0) =
              ∑ b : β, if b = f a then (if E (f a) then D.p a else 0) else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hfb : b = f a
            · subst hfb
              by_cases hE : E (f a) <;> simp [hE]
            · split_ifs with hEb hfab
              · exact absurd hfab.symm hfb
              · rfl
              · rfl
          rw [hrow]
          simp

-- Event probability on a finite product distribution `Fin m × Fin n` via `finProdFinEquiv`.
private theorem finProdFinEquiv_sum {m n : Nat} (f : Fin (m * n) → ℝ) :
    (∑ ru : Fin (m * n), f ru) = ∑ r : Fin m, ∑ u : Fin n, f (finProdFinEquiv (r, u)) := by
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin m × Fin n => f (finProdFinEquiv p)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type]

/-- Misclassification probability of hypothesis `h : X → Bool` against target `f : X → Bool`
under distribution `D : ProbDist X`. -/
noncomputable def errProb {X : Type} [Fintype X] (D : ProbDist X) (f h : X → Bool) : ℝ :=
  probEvent D (fun x => f x ≠ h x)

/-- Misclassification probability is nonnegative. -/
theorem errProb_nonneg {X : Type} [Fintype X] (D : ProbDist X) (f h : X → Bool) :
    0 ≤ errProb D f h :=
  probEvent_nonneg D _

/-- Misclassification probability is at most `1`. -/
theorem errProb_le_one {X : Type} [Fintype X] (D : ProbDist X) (f h : X → Bool) :
    errProb D f h ≤ 1 :=
  probEvent_le_one D _

/-- Sum expansion of `errProb D f h` using `Bool` equality indicators. -/
theorem errProb_eq_sum {X : Type} [Fintype X] (D : ProbDist X) (f h : X → Bool) :
    errProb D f h = ∑ x : X, D.p x * (if h x = f x then (0 : ℝ) else 1) := by
  unfold errProb probEvent
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hEq : h x = f x
  · have hnot : ¬ (f x ≠ h x) := fun hne => hne hEq.symm
    simp [hEq]
  · have hne : f x ≠ h x := fun heq => hEq heq.symm
    simp [hEq, hne]

/-- Misclassification error on a Dirac distribution `diracProbDist x` is `0` or `1`. -/
theorem errProb_dirac {X : Type} [Fintype X] [DecidableEq X] (x : X) (f h : X → Bool) :
    errProb (diracProbDist x) f h = if h x = f x then 0 else 1 := by
  rw [errProb_eq_sum]
  unfold diracProbDist
  dsimp only
  have hpt : ∀ y : X, (if y = x then (1 : ℝ) else 0) * (if h y = f y then (0 : ℝ) else 1) =
      if y = x then (if h x = f x then (0 : ℝ) else 1) else 0 := fun y => by
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]
  simp_rw [hpt]
  simp

/-- A `d`-bit probabilistic representation scheme over `X`: a distribution `seedDist` over
`seeds > 0` random seeds, each indexing a family of `2 ^ d` Boolean hypotheses `X → Bool`. -/
structure ProbRepScheme (C X : Type) (d : Nat) where
  -- Number of random seeds.
  seeds : Nat
  -- At least one seed is present.
  hSeeds : 0 < seeds
  -- Distribution over random seeds.
  seedDist : ProbDist (Fin seeds)
  -- For each seed and `d`-bit index, a hypothesis `X → Bool`.
  rep : Fin seeds → Fin (2 ^ d) → (X → Bool)

/-- Predicate asserting that `S : ProbRepScheme C X d` `(α, β)`-probabilistically represents
`eval : C → X → Bool`: for every concept `c` and input distribution `D`, with seed probability
at least `1 - β`, some hypothesis in `S.rep r` has `D`-error at most `α`. -/
def ProbRepScheme.ValidFor {C X : Type} [Fintype X] {d : Nat}
    (S : ProbRepScheme C X d) (eval : C → X → Bool) (α β : ℝ) : Prop :=
  ∀ (c : C) (D : ProbDist X),
    1 - β ≤ probEvent S.seedDist (fun r => ∃ m : Fin (2 ^ d), errProb D (eval c) (S.rep r m) ≤ α)

/-- Probabilistic representation dimension upper bound `PRDim_{α, β}(eval) ≤ d`: existence of
a valid `d`-bit `ProbRepScheme` for `eval`. -/
def HasPRDim {C X : Type} [Fintype X] (eval : C → X → Bool) (d : Nat) (α β : ℝ) : Prop :=
  ∃ S : ProbRepScheme C X d, S.ValidFor eval α β

/-- Uniform deterministic `d`-bit representation (`DRDim_{α}(eval) ≤ d`): a single pool of
`2 ^ d` hypotheses `H` where every `c : C` is approximated within `α` simultaneously on all `D`. -/
def HasDetUniformRep {C X : Type} [Fintype X] (eval : C → X → Bool) (d : Nat) (α : ℝ) : Prop :=
  ∃ H : Fin (2 ^ d) → (X → Bool),
    ∀ c : C, ∃ m : Fin (2 ^ d), ∀ D : ProbDist X, errProb D (eval c) (H m) ≤ α

/-- Distributional deterministic representation of size `M` (`∃ H : Fin M → X → Bool`): for every
concept `c` and distribution `D`, some hypothesis in `H` achieves `D`-error at most `α`. -/
def HasDetDistRep {C X : Type} [Fintype X] (eval : C → X → Bool) (M : Nat) (α : ℝ) : Prop :=
  ∃ H : Fin M → (X → Bool),
    ∀ (c : C) (D : ProbDist X), ∃ m : Fin M, errProb D (eval c) (H m) ≤ α

end RepDim

/-! ## Section 2: Feldman–Xiao '15 Equivalence `PRDim ↔ R^{→,pub}` -/

section FeldmanXiaoOneWayComm

/-- Concept-evaluation total promise relation for `eval : C → X → Bool`: Alice holds `c : C`,
Bob holds `x : X`, and the target bit is `eval c x`. -/
def conceptEvalPromise {C X : Type} (eval : C → X → Bool) : C → X → Bool → Prop :=
  fun c x b => b = eval c x

/-- Every `OneWayRandProtocol` has strictly positive seed count (`0 < P.seeds`). -/
theorem oneWayRandProtocol_seeds_pos {C X : Type} {d : Nat} (P : OneWayRandProtocol C X d) :
    0 < P.seeds := by
  by_contra h
  have hzero : (∑ r : Fin P.seeds, P.μ r) = 0 :=
    Finset.sum_eq_zero fun r _ => absurd r.isLt (by omega)
  linarith [P.μ_sum]

/-- **Feldman–Xiao '15 (`R^{→,pub} → PRDim`):**
Any `d`-bit public-coin one-way randomized protocol solving `conceptEvalPromise eval` with
worst-case error `≤ α * β` (`0 < α`, `0 ≤ β`) induces a `d`-bit `(α, β)`-probabilistic
representation scheme (`HasPRDim eval d α β`) via Fubini swapping and Markov's inequality. -/
theorem oneWayPubComm_to_prdim {C X : Type} [Fintype X] (eval : C → X → Bool) {d : Nat}
    {α β : ℝ} (hα : 0 < α) (_hβ : 0 ≤ β)
    (hComm : HasRandOneWayCost (conceptEvalPromise eval) d (α * β)) :
    HasPRDim eval d α β := by
  classical
  rcases hComm with ⟨P, hP⟩
  have hSeeds : 0 < P.seeds := oneWayRandProtocol_seeds_pos P
  let S : ProbRepScheme C X d :=
    { seeds := P.seeds
      hSeeds := hSeeds
      seedDist := ⟨P.μ, P.μ_nonneg, P.μ_sum⟩
      rep := P.bob }
  refine ⟨S, fun c D => ?_⟩
  let good : Fin P.seeds → Prop := fun r => ∃ m : Fin (2 ^ d), errProb D (eval c) (S.rep r m) ≤ α
  have hFubini : (∑ r : Fin P.seeds, P.μ r * errProb D (eval c) (P.bob r (P.alice r c))) ≤ α * β := by
    have hpt : ∀ r : Fin P.seeds,
        errProb D (eval c) (P.bob r (P.alice r c)) =
          ∑ x : X, D.p x * (if P.bob r (P.alice r c) x = eval c x then (0 : ℝ) else 1) :=
      fun r => errProb_eq_sum D (eval c) (P.bob r (P.alice r c))
    calc
      (∑ r : Fin P.seeds, P.μ r * errProb D (eval c) (P.bob r (P.alice r c)))
          = ∑ r : Fin P.seeds, P.μ r *
              ∑ x : X, D.p x * (if P.bob r (P.alice r c) x = eval c x then (0 : ℝ) else 1) := by
            refine Finset.sum_congr rfl fun r _ => by rw [hpt r]
      _ = ∑ r : Fin P.seeds, ∑ x : X,
              P.μ r * (D.p x * (if P.bob r (P.alice r c) x = eval c x then (0 : ℝ) else 1)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      _ = ∑ x : X, ∑ r : Fin P.seeds,
              P.μ r * (D.p x * (if P.bob r (P.alice r c) x = eval c x then (0 : ℝ) else 1)) :=
            Finset.sum_comm
      _ = ∑ x : X, D.p x * (1 - P.successProb c x (eval c x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            unfold OneWayRandProtocol.successProb
            have h1 : (∑ r : Fin P.seeds, P.μ r *
                (D.p x * (if P.bob r (P.alice r c) x = eval c x then (0 : ℝ) else 1))) =
                D.p x * ∑ r : Fin P.seeds,
                  P.μ r * (if P.bob r (P.alice r c) x = eval c x then (0 : ℝ) else 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            have h2 : (∑ r : Fin P.seeds,
                P.μ r * (if P.bob r (P.alice r c) x = eval c x then (0 : ℝ) else 1)) =
                1 - ∑ r : Fin P.seeds,
                  P.μ r * (if P.bob r (P.alice r c) x = eval c x then (1 : ℝ) else 0) := by
              rw [show (1 : ℝ) - ∑ r : Fin P.seeds,
                    P.μ r * (if P.bob r (P.alice r c) x = eval c x then (1 : ℝ) else 0) =
                  (∑ r : Fin P.seeds, P.μ r) - ∑ r : Fin P.seeds,
                    P.μ r * (if P.bob r (P.alice r c) x = eval c x then (1 : ℝ) else 0) by
                rw [P.μ_sum]]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
            rw [h1, h2]
      _ ≤ ∑ x : X, D.p x * (α * β) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hx := hP c x (eval c x) rfl
            exact mul_le_mul_of_nonneg_left (by linarith) (D.nonneg x)
      _ = (∑ x : X, D.p x) * (α * β) := (Finset.sum_mul _ _ _).symm
      _ = α * β := by rw [D.sum_one, one_mul]
  have hMarkov : α * probEvent S.seedDist (fun r => ¬ good r) ≤ α * β := by
    have hle : α * probEvent S.seedDist (fun r => ¬ good r) ≤
        ∑ r : Fin P.seeds, P.μ r * errProb D (eval c) (P.bob r (P.alice r c)) := by
      unfold probEvent
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hg : good r
      · simp only [hg, not_true_eq_false, ↓reduceIte, mul_zero]
        exact mul_nonneg (P.μ_nonneg r) (errProb_nonneg D _ _)
      · have hgt : α < errProb D (eval c) (P.bob r (P.alice r c)) := by
          by_contra hle_r
          exact hg ⟨P.alice r c, le_of_not_gt hle_r⟩
        simp only [hg, not_false_eq_true, ↓reduceIte]
        rw [mul_comm α (P.μ r)]
        exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (P.μ_nonneg r)
    exact le_trans hle hFubini
  have hbad_le : probEvent S.seedDist (fun r => ¬ good r) ≤ β := by
    have hmul : α * probEvent S.seedDist (fun r => ¬ good r) ≤ α * β := hMarkov
    nlinarith [hα]
  have hnot := probEvent_not S.seedDist good
  change probEvent S.seedDist good ≥ 1 - β
  linarith

-- Prefix cumulative sum of `q : Fin K → ℝ` over coordinates `< k`.
private def cdfReal {K : Nat} (q : Fin K → ℝ) (k : Nat) : ℝ :=
  ∑ m : Fin K, if m.val < k then q m else 0

private theorem cdfReal_zero {K : Nat} (q : Fin K → ℝ) : cdfReal q 0 = 0 := by
  simp [cdfReal]

private theorem cdfReal_eq_one_of_le {K : Nat} (q : Fin K → ℝ) (hq1 : ∑ m : Fin K, q m = 1)
    {k : Nat} (hk : K ≤ k) : cdfReal q k = 1 := by
  unfold cdfReal
  calc
    (∑ m : Fin K, if m.val < k then q m else 0)
        = ∑ m : Fin K, q m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have hm : m.val < k := lt_of_lt_of_le m.isLt hk
          simp [hm]
    _ = 1 := hq1

private theorem cdfReal_succ {K : Nat} (q : Fin K → ℝ) {k : Nat} (hk : k < K) :
    cdfReal q (k + 1) = cdfReal q k + q ⟨k, hk⟩ := by
  unfold cdfReal
  calc
    (∑ m : Fin K, if m.val < k + 1 then q m else 0)
        = ∑ m : Fin K, ((if m.val < k then q m else 0) +
            (if m = ⟨k, hk⟩ then q m else 0)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases h1 : m.val < k
          · have hne : m ≠ ⟨k, hk⟩ := fun heq => by subst heq; exact Nat.lt_irrefl _ h1
            have h2 : m.val < k + 1 := Nat.lt_succ_of_lt h1
            simp [h1, h2, hne]
          · by_cases h2 : m.val = k
            · have heq : m = ⟨k, hk⟩ := Fin.ext h2
              subst heq
              simp
            · have h3 : ¬ m.val < k + 1 := by omega
              have hne : m ≠ ⟨k, hk⟩ := fun heq => h2 (congrArg Fin.val heq)
              simp [h1, h3, hne]
    _ = (∑ m : Fin K, if m.val < k then q m else 0) +
          (∑ m : Fin K, if m = ⟨k, hk⟩ then q m else 0) := Finset.sum_add_distrib
    _ = (∑ m : Fin K, if m.val < k then q m else 0) + q ⟨k, hk⟩ := by simp

private theorem cdfReal_nonneg {K : Nat} (q : Fin K → ℝ) (hq0 : ∀ m, 0 ≤ q m) (k : Nat) :
    0 ≤ cdfReal q k := by
  unfold cdfReal
  refine Finset.sum_nonneg fun m _ => ?_
  split_ifs
  · exact hq0 m
  · exact le_rfl

private theorem cdfReal_mono {K : Nat} (q : Fin K → ℝ) (hq0 : ∀ m, 0 ≤ q m) {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) : cdfReal q k₁ ≤ cdfReal q k₂ := by
  unfold cdfReal
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases h1 : m.val < k₁
  · have h2 : m.val < k₂ := lt_of_lt_of_le h1 hk
    simp [h1, h2]
  · split_ifs
    · exact hq0 m
    · exact le_rfl

-- Floor grid cutpoint `⌊cdfReal q k * M⌋` for pure public-coin quantization over `Fin M`.
private noncomputable def cdfCut {K : Nat} (q : Fin K → ℝ) (M k : Nat) : Nat :=
  Nat.floor (cdfReal q k * (M : ℝ))

private theorem cdfCut_zero {K : Nat} (q : Fin K → ℝ) (M : Nat) : cdfCut q M 0 = 0 := by
  simp [cdfCut, cdfReal_zero]

private theorem cdfCut_top {K : Nat} (q : Fin K → ℝ) (hq1 : ∑ m : Fin K, q m = 1) (M : Nat) :
    cdfCut q M K = M := by
  simp [cdfCut, cdfReal_eq_one_of_le q hq1 le_rfl]

private theorem cdfCut_mono {K : Nat} (q : Fin K → ℝ) (hq0 : ∀ m, 0 ≤ q m) (M : Nat)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) : cdfCut q M k₁ ≤ cdfCut q M k₂ := by
  unfold cdfCut
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (cdfReal_mono q hq0 hk) (Nat.cast_nonneg M))

-- Quantize uniform public coin `u : Fin M` into `Fin K` according to `q : Fin K → ℝ`.
private noncomputable def bucketMsg {K M : Nat} (hK : 0 < K) (_hM : 0 < M)
    (q : Fin K → ℝ) (_hq0 : ∀ m, 0 ≤ q m) (hq1 : ∑ m : Fin K, q m = 1) (u : Fin M) : Fin K :=
  ⟨(Finset.univ.filter fun m : Fin K => cdfCut q M (m.val + 1) ≤ u.val).card, by
    let last : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
    have hnot : last ∉ Finset.univ.filter fun m : Fin K => cdfCut q M (m.val + 1) ≤ u.val := by
      rw [Finset.mem_filter]
      intro ⟨_, hle⟩
      have htop : cdfCut q M (last.val + 1) = M := by
        have hk : last.val + 1 = K := Nat.sub_add_cancel hK
        rw [hk, cdfCut_top q hq1 M]
      omega
    have hsub : (Finset.univ.filter fun m : Fin K => cdfCut q M (m.val + 1) ≤ u.val) ⊆
        Finset.univ.erase last := by
      intro m hm
      rw [Finset.mem_erase]
      exact ⟨fun heq => hnot (heq ▸ hm), Finset.mem_univ m⟩
    have hcard := Finset.card_le_card hsub
    have herase : (Finset.univ.erase last).card = K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_fin]
    omega⟩

private theorem fin_card_filter_lt {K : Nat} (m : Fin K) :
    (Finset.univ.filter fun i : Fin K => i.val < m.val).card = m.val := by
  let g : Fin m.val → Fin K := fun j => ⟨j.val, lt_trans j.isLt m.isLt⟩
  have hginj : Function.Injective g := fun a b h => Fin.ext (Fin.mk.inj h)
  have heq : (Finset.univ.filter fun i : Fin K => i.val < m.val) = Finset.univ.image g := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [heq, Finset.card_image_of_injective _ hginj, Finset.card_fin]

private theorem exists_cut_interval {K M : Nat} (q : Fin K → ℝ) (_hq0 : ∀ m, 0 ≤ q m)
    (hq1 : ∑ m : Fin K, q m = 1) (u : Fin M) :
    ∃ m : Fin K, cdfCut q M m.val ≤ u.val ∧ u.val < cdfCut q M (m.val + 1) := by
  have haux : ∀ k ≤ K, u.val < cdfCut q M k →
      ∃ j < k, cdfCut q M j ≤ u.val ∧ u.val < cdfCut q M (j + 1) := by
    intro k hk hlt
    induction k with
    | zero =>
        rw [cdfCut_zero] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
    | succ k ih =>
        by_cases hk_lt : u.val < cdfCut q M k
        · obtain ⟨j, hj_lt, hj_lo, hj_hi⟩ := ih (Nat.le_of_lt hk) hk_lt
          exact ⟨j, Nat.lt_succ_of_lt hj_lt, hj_lo, hj_hi⟩
        · exact ⟨k, Nat.lt_succ_self k, Nat.not_lt.mp hk_lt, hlt⟩
  have htop : u.val < cdfCut q M K := by
    rw [cdfCut_top q hq1 M]
    exact u.isLt
  obtain ⟨j, hjK, hlo, hhi⟩ := haux K le_rfl htop
  exact ⟨⟨j, hjK⟩, hlo, hhi⟩

private theorem bucketMsg_eq_iff {K M : Nat} (hK : 0 < K) (hM : 0 < M)
    (q : Fin K → ℝ) (hq0 : ∀ m, 0 ≤ q m) (hq1 : ∑ m : Fin K, q m = 1)
    (u : Fin M) (m : Fin K) :
    bucketMsg hK hM q hq0 hq1 u = m ↔
      cdfCut q M m.val ≤ u.val ∧ u.val < cdfCut q M (m.val + 1) := by
  constructor
  · intro heq
    obtain ⟨m₀, hlo, hhi⟩ := exists_cut_interval q hq0 hq1 u
    have hfilter : (Finset.univ.filter fun i : Fin K => cdfCut q M (i.val + 1) ≤ u.val) =
        Finset.univ.filter fun i : Fin K => i.val < m₀.val := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hcut
        by_contra hge
        have hle : m₀.val + 1 ≤ i.val + 1 := by omega
        have hmono := cdfCut_mono q hq0 M hle
        omega
      · intro hi_lt
        have hle : i.val + 1 ≤ m₀.val := hi_lt
        exact le_trans (cdfCut_mono q hq0 M hle) hlo
    have hcard : (Finset.univ.filter fun i : Fin K => cdfCut q M (i.val + 1) ≤ u.val).card =
        m₀.val := by
      rw [hfilter, fin_card_filter_lt]
    have hm_eq : m = m₀ := by
      apply Fin.ext
      have := congrArg Fin.val heq
      dsimp only [bucketMsg] at this
      omega
    subst hm_eq
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hfilter : (Finset.univ.filter fun i : Fin K => cdfCut q M (i.val + 1) ≤ u.val) =
        Finset.univ.filter fun i : Fin K => i.val < m.val := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hcut
        by_contra hge
        have hle : m.val + 1 ≤ i.val + 1 := by omega
        have hmono := cdfCut_mono q hq0 M hle
        omega
      · intro hi_lt
        have hle : i.val + 1 ≤ m.val := hi_lt
        exact le_trans (cdfCut_mono q hq0 M hle) hlo
    apply Fin.ext
    dsimp only [bucketMsg]
    rw [hfilter, fin_card_filter_lt]

private theorem bucketMsg_prob_le {K M : Nat} (hK : 0 < K) (hM : 0 < M)
    (q : Fin K → ℝ) (hq0 : ∀ m, 0 ≤ q m) (hq1 : ∑ m : Fin K, q m = 1) (m : Fin K) :
    ((Finset.univ.filter fun u : Fin M => bucketMsg hK hM q hq0 hq1 u = m).card : ℝ) / (M : ℝ) ≤
      q m + 1 / (M : ℝ) := by
  let S := Finset.univ.filter fun u : Fin M => bucketMsg hK hM q hq0 hq1 u = m
  have hsub : S.image Fin.val ⊆ Finset.Ico (cdfCut q M m.val) (cdfCut q M (m.val + 1)) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu
    have hiff := (bucketMsg_eq_iff hK hM q hq0 hq1 u m).mp hu.2
    exact Finset.mem_Ico.mpr hiff
  have hcard_le : S.card ≤ cdfCut q M (m.val + 1) - cdfCut q M m.val := by
    calc
      S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.Ico (cdfCut q M m.val) (cdfCut q M (m.val + 1))).card := Finset.card_le_card hsub
      _ = cdfCut q M (m.val + 1) - cdfCut q M m.val := Nat.card_Ico _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmono : cdfCut q M m.val ≤ cdfCut q M (m.val + 1) :=
    cdfCut_mono q hq0 M (Nat.le_succ m.val)
  have hhi_cut : (cdfCut q M (m.val + 1) : ℝ) ≤ cdfReal q (m.val + 1) * (M : ℝ) :=
    Nat.floor_le (mul_nonneg (cdfReal_nonneg q hq0 _) (Nat.cast_nonneg M))
  have hlo_cut : cdfReal q m.val * (M : ℝ) < (cdfCut q M m.val : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hcast : (S.card : ℝ) ≤ (cdfCut q M (m.val + 1) : ℝ) - (cdfCut q M m.val : ℝ) := by
    have h1 : (S.card : ℝ) ≤ ((cdfCut q M (m.val + 1) - cdfCut q M m.val : Nat) : ℝ) :=
      Nat.cast_le.mpr hcard_le
    rwa [Nat.cast_sub hmono] at h1
  have hdiff : (S.card : ℝ) ≤ q m * (M : ℝ) + 1 := by
    have hsucc : cdfReal q (m.val + 1) = cdfReal q m.val + q m := by
      simpa using cdfReal_succ q m.isLt
    rw [hsucc] at hhi_cut
    linarith
  rw [div_le_iff₀ hM_pos]
  calc
    (S.card : ℝ) ≤ q m * (M : ℝ) + 1 := hdiff
    _ = (q m + 1 / (M : ℝ)) * (M : ℝ) := by field_simp [ne_of_gt hM_pos]

/-- **Feldman–Xiao '15 (`PRDim → R^{→,pub}`):**
Every `d`-bit `(α, β)`-probabilistic representation scheme for `eval : C → X → Bool`
(`0 ≤ α ≤ 1`, `0 ≤ β`, `[Nonempty C]`, `[Nonempty X]`) yields a `d`-bit pure public-coin
one-way randomized protocol solving `conceptEvalPromise eval` with worst-case error at most
`α + (1 - α) * β + δ` for any slack `δ > 0`, via finite Yao minimax (`finite_yao_minimax`)
and inverse-CDF public-coin quantization (`bucketMsg`) with zero extra communication bits. -/
theorem prdim_to_oneWayPubComm {C X : Type} [Fintype X] [Nonempty C] [Nonempty X]
    (eval : C → X → Bool) {d : Nat} {α β : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) (_hβ0 : 0 ≤ β)
    (hRep : HasPRDim eval d α β) {δ : ℝ} (hδ : 0 < δ) :
    HasRandOneWayCost (conceptEvalPromise eval) d (α + (1 - α) * β + δ) := by
  classical
  rcases hRep with ⟨S, hValid⟩
  have hK : 0 < 2 ^ d := Nat.two_pow_pos d
  let Strat := Fin S.seeds → Fin (2 ^ d)
  let : Nonempty Strat := ⟨fun _ => ⟨0, hK⟩⟩
  have hStrat : ∀ c : C, ∃ Q : FinDist Strat,
      ∀ x : X, Q.expect (fun σ => ∑ r : Fin S.seeds,
        S.seedDist.p r * (if S.rep r (σ r) x = eval c x then (0 : ℝ) else 1)) ≤
        α + (1 - α) * β := by
    intro c
    let cost : Strat → X → ℝ := fun σ x => ∑ r : Fin S.seeds,
      S.seedDist.p r * (if S.rep r (σ r) x = eval c x then (0 : ℝ) else 1)
    have hfin : (Set.range cost).Finite := Set.finite_range cost
    refine (finite_yao_minimax cost hfin (α + (1 - α) * β)).mpr ?_
    intro μ
    let D : ProbDist X := ⟨μ.prob, μ.nonneg, μ.sum_one⟩
    have hgood := hValid c D
    let σ : Strat := fun r =>
      if h : ∃ m : Fin (2 ^ d), errProb D (eval c) (S.rep r m) ≤ α
      then Classical.choose h else ⟨0, hK⟩
    refine ⟨σ, ?_⟩
    have hswap : μ.expect (fun x => cost σ x) =
        ∑ r : Fin S.seeds, S.seedDist.p r * errProb D (eval c) (S.rep r (σ r)) := by
      unfold InputDist.expect
      dsimp only [cost]
      calc
        (∑ x : X, μ.prob x * ∑ r : Fin S.seeds,
            S.seedDist.p r * (if S.rep r (σ r) x = eval c x then (0 : ℝ) else 1))
            = ∑ x : X, ∑ r : Fin S.seeds,
                μ.prob x * (S.seedDist.p r * (if S.rep r (σ r) x = eval c x then (0 : ℝ) else 1)) := by
              refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
        _ = ∑ r : Fin S.seeds, ∑ x : X,
                μ.prob x * (S.seedDist.p r * (if S.rep r (σ r) x = eval c x then (0 : ℝ) else 1)) :=
              Finset.sum_comm
        _ = ∑ r : Fin S.seeds, S.seedDist.p r * errProb D (eval c) (S.rep r (σ r)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [errProb_eq_sum]
              dsimp only [D]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
    rw [hswap]
    let good : Fin S.seeds → Prop := fun r => ∃ m : Fin (2 ^ d), errProb D (eval c) (S.rep r m) ≤ α
    have hpt : ∀ r : Fin S.seeds, S.seedDist.p r * errProb D (eval c) (S.rep r (σ r)) ≤
        S.seedDist.p r * α + (if good r then 0 else S.seedDist.p r * (1 - α)) := by
      intro r
      by_cases hg : good r
      · have herr : errProb D (eval c) (S.rep r (σ r)) ≤ α := by
          dsimp only [σ]
          split_ifs with h
          · exact Classical.choose_spec h
          · exact absurd hg h
        simp only [hg, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_left herr (S.seedDist.nonneg r)
      · have herr : errProb D (eval c) (S.rep r (σ r)) ≤ 1 := errProb_le_one D _ _
        simp only [hg, ↓reduceIte]
        have hmul := mul_le_mul_of_nonneg_left herr (S.seedDist.nonneg r)
        linarith
    have hnot := probEvent_not S.seedDist good
    have hbad : probEvent S.seedDist (fun r => ¬ good r) ≤ β := by linarith
    calc
      (∑ r : Fin S.seeds, S.seedDist.p r * errProb D (eval c) (S.rep r (σ r)))
          ≤ ∑ r : Fin S.seeds,
              (S.seedDist.p r * α + (if good r then (0 : ℝ) else S.seedDist.p r * (1 - α))) :=
            Finset.sum_le_sum fun r _ => hpt r
      _ = (∑ r : Fin S.seeds, S.seedDist.p r * α) +
            ∑ r : Fin S.seeds, (if good r then (0 : ℝ) else S.seedDist.p r * (1 - α)) :=
          Finset.sum_add_distrib
      _ = α + (1 - α) * probEvent S.seedDist (fun r => ¬ good r) := by
          have h1 : (∑ r : Fin S.seeds, S.seedDist.p r * α) = α := by
            rw [← Finset.sum_mul, S.seedDist.sum_one, one_mul]
          have h2 : (∑ r : Fin S.seeds, (if good r then (0 : ℝ) else S.seedDist.p r * (1 - α))) =
              (1 - α) * probEvent S.seedDist (fun r => ¬ good r) := by
            unfold probEvent
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by by_cases hg : good r <;> simp [hg]; ring
          rw [h1, h2]
      _ ≤ α + (1 - α) * β := by
          have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
          linarith [mul_le_mul_of_nonneg_left hbad h1α]
  choose Q_of hQ_of using hStrat
  let M : Nat := Nat.ceil ((2 ^ d : ℝ) / δ) + 1
  have hM : 0 < M := Nat.succ_pos _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_slack : (2 ^ d : ℝ) / (M : ℝ) ≤ δ := by
    have hceil : (2 ^ d : ℝ) / δ ≤ (Nat.ceil ((2 ^ d : ℝ) / δ) : ℝ) := Nat.le_ceil _
    have hlt : (2 ^ d : ℝ) / δ < (M : ℝ) := by
      have : (M : ℝ) = (Nat.ceil ((2 ^ d : ℝ) / δ) : ℝ) + 1 := by simp [M]
      linarith
    rw [div_le_iff₀ hM_pos]
    rw [div_lt_iff₀ hδ] at hlt
    nlinarith
  let q_of : C → Fin S.seeds → Fin (2 ^ d) → ℝ := fun c r m =>
    (Q_of c).expect (fun σ => if σ r = m then (1 : ℝ) else 0)
  have hq0 : ∀ c r m, 0 ≤ q_of c r m := fun c r m => by
    unfold q_of
    calc
      (0 : ℝ) = (Q_of c).expect (fun _ => 0) := ((Q_of c).expect_const 0).symm
      _ ≤ (Q_of c).expect (fun σ => if σ r = m then (1 : ℝ) else 0) :=
            (Q_of c).expect_le_expect fun _ _ => by split_ifs <;> norm_num
  have hq1 : ∀ c r, ∑ m : Fin (2 ^ d), q_of c r m = 1 := fun c r => by
    unfold q_of
    rw [← (Q_of c).expect_finset_sum]
    have hone : ∀ σ : Strat, (∑ m : Fin (2 ^ d), if σ r = m then (1 : ℝ) else 0) = 1 := fun σ => by
      simp
    simp_rw [hone]
    exact (Q_of c).expect_const 1
  let P : OneWayRandProtocol C X d :=
    { seeds := S.seeds * M
      μ := fun ru => S.seedDist.p (finProdFinEquiv.symm ru).1 / (M : ℝ)
      μ_nonneg := fun ru => div_nonneg (S.seedDist.nonneg _) (le_of_lt hM_pos)
      μ_sum := by
        rw [finProdFinEquiv_sum]
        calc
          (∑ r : Fin S.seeds, ∑ u : Fin M,
              S.seedDist.p (finProdFinEquiv.symm (finProdFinEquiv (r, u))).1 / (M : ℝ))
              = ∑ r : Fin S.seeds, ∑ _u : Fin M, S.seedDist.p r / (M : ℝ) := by
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => by
                  rw [finProdFinEquiv.symm_apply_apply]
          _ = ∑ r : Fin S.seeds, (M : ℝ) * (S.seedDist.p r / (M : ℝ)) := by
                refine Finset.sum_congr rfl fun r _ => by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = ∑ r : Fin S.seeds, S.seedDist.p r := by
                refine Finset.sum_congr rfl fun r _ => by field_simp [ne_of_gt hM_pos]
          _ = 1 := S.seedDist.sum_one
      alice := fun ru c =>
        let p := finProdFinEquiv.symm ru
        bucketMsg hK hM (q_of c p.1) (hq0 c p.1) (hq1 c p.1) p.2
      bob := fun ru m x =>
        S.rep (finProdFinEquiv.symm ru).1 m x }
  refine ⟨P, fun c x b hb => ?_⟩
  rw [hb]
  have hQ_eq : (Q_of c).expect (fun σ => ∑ r : Fin S.seeds,
      S.seedDist.p r * (if S.rep r (σ r) x = eval c x then (0 : ℝ) else 1)) =
      ∑ r : Fin S.seeds, S.seedDist.p r * ∑ m : Fin (2 ^ d),
        q_of c r m * (if S.rep r m x = eval c x then (0 : ℝ) else 1) := by
    rw [(Q_of c).expect_finset_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(Q_of c).expect_const_mul]
    congr 1
    have hpt : ∀ σ : Strat, (if S.rep r (σ r) x = eval c x then (0 : ℝ) else 1) =
        ∑ m : Fin (2 ^ d),
          (if σ r = m then (1 : ℝ) else 0) * (if S.rep r m x = eval c x then (0 : ℝ) else 1) := by
      intro σ
      calc
        (if S.rep r (σ r) x = eval c x then (0 : ℝ) else 1)
            = ∑ m : Fin (2 ^ d), if σ r = m then
                (if S.rep r m x = eval c x then (0 : ℝ) else 1) else 0 := by simp
        _ = ∑ m : Fin (2 ^ d),
              (if σ r = m then (1 : ℝ) else 0) * (if S.rep r m x = eval c x then (0 : ℝ) else 1) := by
              refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    have heq_f : (Q_of c).expect (fun σ => if S.rep r (σ r) x = eval c x then (0 : ℝ) else 1) =
        (Q_of c).expect (fun σ => ∑ m : Fin (2 ^ d),
          (if σ r = m then (1 : ℝ) else 0) * (if S.rep r m x = eval c x then (0 : ℝ) else 1)) := by
      unfold FinDist.expect
      exact congrArg List.sum (List.map_congr_left fun p _ => by dsimp only; rw [hpt p.2])
    rw [heq_f, (Q_of c).expect_finset_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold q_of
    have hmul : (Q_of c).expect (fun σ =>
        (if σ r = m then (1 : ℝ) else 0) * (if S.rep r m x = eval c x then (0 : ℝ) else 1)) =
        (Q_of c).expect (fun σ =>
          (if S.rep r m x = eval c x then (0 : ℝ) else 1) * (if σ r = m then (1 : ℝ) else 0)) :=
      (Q_of c).expect_congr fun _ _ => mul_comm _ _
    rw [hmul, (Q_of c).expect_const_mul, mul_comm]
  have herr_sum : 1 - P.successProb c x (eval c x) =
      ∑ ru : Fin P.seeds, P.μ ru * (if P.bob ru (P.alice ru c) x = eval c x then (0 : ℝ) else 1) := by
    unfold OneWayRandProtocol.successProb
    rw [show (1 : ℝ) - ∑ r : Fin P.seeds, P.μ r * (if P.bob r (P.alice r c) x = eval c x then (1 : ℝ) else 0) =
        (∑ r : Fin P.seeds, P.μ r) - ∑ r : Fin P.seeds,
          P.μ r * (if P.bob r (P.alice r c) x = eval c x then (1 : ℝ) else 0) by rw [P.μ_sum]]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ru _ => by split_ifs <;> ring
  have herr_le : 1 - P.successProb c x (eval c x) ≤ α + (1 - α) * β + δ := by
    rw [herr_sum]
    dsimp only [P]
    rw [finProdFinEquiv_sum]
    have hstep1 : (∑ r : Fin S.seeds, ∑ u : Fin M,
        (S.seedDist.p (finProdFinEquiv.symm (finProdFinEquiv (r, u))).1 / (M : ℝ)) *
        (if S.rep (finProdFinEquiv.symm (finProdFinEquiv (r, u))).1
            (bucketMsg hK hM (q_of c (finProdFinEquiv.symm (finProdFinEquiv (r, u))).1)
              (hq0 c _) (hq1 c _) (finProdFinEquiv.symm (finProdFinEquiv (r, u))).2) x = eval c x
          then (0 : ℝ) else 1)) =
        ∑ r : Fin S.seeds, S.seedDist.p r * ∑ m : Fin (2 ^ d),
          (((Finset.univ.filter fun u : Fin M =>
              bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u = m).card : ℝ) / (M : ℝ)) *
            (if S.rep r m x = eval c x then (0 : ℝ) else 1) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hinner : (∑ u : Fin M,
          (S.seedDist.p r / (M : ℝ)) *
          (if S.rep r (bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u) x = eval c x
            then (0 : ℝ) else 1)) =
          S.seedDist.p r * ∑ m : Fin (2 ^ d),
            (((Finset.univ.filter fun u : Fin M =>
                bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u = m).card : ℝ) / (M : ℝ)) *
              (if S.rep r m x = eval c x then (0 : ℝ) else 1) := by
        have hu_sum : ∀ u : Fin M,
            (if S.rep r (bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u) x = eval c x
              then (0 : ℝ) else 1) =
            ∑ m : Fin (2 ^ d),
              (if bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u = m then (1 : ℝ) else 0) *
                (if S.rep r m x = eval c x then (0 : ℝ) else 1) := fun u => by
          calc
            (if S.rep r (bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u) x = eval c x
                then (0 : ℝ) else 1)
                = ∑ m : Fin (2 ^ d),
                    if bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u = m then
                      (if S.rep r m x = eval c x then (0 : ℝ) else 1) else 0 := by simp
            _ = _ := Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
        calc
          (∑ u : Fin M, (S.seedDist.p r / (M : ℝ)) *
              (if S.rep r (bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u) x = eval c x
                then (0 : ℝ) else 1))
              = S.seedDist.p r * ∑ u : Fin M, (1 / (M : ℝ)) *
                  ∑ m : Fin (2 ^ d),
                    (if bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u = m then (1 : ℝ) else 0) *
                      (if S.rep r m x = eval c x then (0 : ℝ) else 1) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [hu_sum u]; ring
          _ = S.seedDist.p r * ∑ m : Fin (2 ^ d),
                (((Finset.univ.filter fun u : Fin M =>
                    bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u = m).card : ℝ) / (M : ℝ)) *
                  (if S.rep r m x = eval c x then (0 : ℝ) else 1) := by
                congr 1
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ => ?_
                have hfac : (∑ u : Fin M, (1 / (M : ℝ)) *
                    ((if bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u = m then (1 : ℝ) else 0) *
                      (if S.rep r m x = eval c x then (0 : ℝ) else 1))) =
                    (∑ u : Fin M,
                      if bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u = m then (1 / (M : ℝ)) else 0) *
                    (if S.rep r m x = eval c x then (0 : ℝ) else 1) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
                rw [hfac, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      simpa only [finProdFinEquiv.symm_apply_apply] using hinner
    rw [hstep1]
    have hstep2 : (∑ r : Fin S.seeds, S.seedDist.p r * ∑ m : Fin (2 ^ d),
        (((Finset.univ.filter fun u : Fin M =>
            bucketMsg hK hM (q_of c r) (hq0 c r) (hq1 c r) u = m).card : ℝ) / (M : ℝ)) *
          (if S.rep r m x = eval c x then (0 : ℝ) else 1)) ≤
        (∑ r : Fin S.seeds, S.seedDist.p r * ∑ m : Fin (2 ^ d),
          (q_of c r m + 1 / (M : ℝ)) * (if S.rep r m x = eval c x then (0 : ℝ) else 1)) := by
      refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_)
        (S.seedDist.nonneg r)
      have hprob := bucketMsg_prob_le hK hM (q_of c r) (hq0 c r) (hq1 c r) m
      exact mul_le_mul_of_nonneg_right hprob (by split_ifs <;> norm_num)
    have hstep3 : (∑ r : Fin S.seeds, S.seedDist.p r * ∑ m : Fin (2 ^ d),
        (q_of c r m + 1 / (M : ℝ)) * (if S.rep r m x = eval c x then (0 : ℝ) else 1)) ≤
        (∑ r : Fin S.seeds, S.seedDist.p r * ∑ m : Fin (2 ^ d),
          q_of c r m * (if S.rep r m x = eval c x then (0 : ℝ) else 1)) +
        (2 ^ d : ℝ) / (M : ℝ) := by
      calc
        (∑ r : Fin S.seeds, S.seedDist.p r * ∑ m : Fin (2 ^ d),
            (q_of c r m + 1 / (M : ℝ)) * (if S.rep r m x = eval c x then (0 : ℝ) else 1))
            = (∑ r : Fin S.seeds, S.seedDist.p r * ∑ m : Fin (2 ^ d),
                q_of c r m * (if S.rep r m x = eval c x then (0 : ℝ) else 1)) +
              (∑ r : Fin S.seeds, S.seedDist.p r * ∑ m : Fin (2 ^ d),
                (1 / (M : ℝ)) * (if S.rep r m x = eval c x then (0 : ℝ) else 1)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← mul_add, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ (∑ r : Fin S.seeds, S.seedDist.p r * ∑ m : Fin (2 ^ d),
                q_of c r m * (if S.rep r m x = eval c x then (0 : ℝ) else 1)) +
              (∑ r : Fin S.seeds, S.seedDist.p r * ((2 ^ d : ℝ) / (M : ℝ))) := by
              refine add_le_add le_rfl (Finset.sum_le_sum fun r _ =>
                mul_le_mul_of_nonneg_left ?_ (S.seedDist.nonneg r))
              have hm_le : (∑ m : Fin (2 ^ d),
                  (1 / (M : ℝ)) * (if S.rep r m x = eval c x then (0 : ℝ) else 1)) ≤
                  ∑ _m : Fin (2 ^ d), (1 / (M : ℝ)) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have h0 : 0 ≤ 1 / (M : ℝ) := div_nonneg zero_le_one (le_of_lt hM_pos)
                split_ifs <;> linarith
              calc
                (∑ m : Fin (2 ^ d), (1 / (M : ℝ)) * (if S.rep r m x = eval c x then (0 : ℝ) else 1))
                    ≤ ∑ _m : Fin (2 ^ d), (1 / (M : ℝ)) := hm_le
                _ = (2 ^ d : ℝ) / (M : ℝ) := by
                    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        _ = (∑ r : Fin S.seeds, S.seedDist.p r * ∑ m : Fin (2 ^ d),
                q_of c r m * (if S.rep r m x = eval c x then (0 : ℝ) else 1)) +
              (2 ^ d : ℝ) / (M : ℝ) := by
              rw [← Finset.sum_mul, S.seedDist.sum_one, one_mul]
    rw [← hQ_eq] at hstep3
    linarith [hQ_of c x]
  linarith

/-- **Feldman–Xiao '15 Bidirectional Equivalence (`fx15_prdim_iff_oneWayPubComm`):**
Combines `oneWayPubComm_to_prdim` and `prdim_to_oneWayPubComm`, certifying exact `d`-bit
correspondence between probabilistic representation dimension (`HasPRDim`) and public-coin
one-way randomized communication complexity (`HasRandOneWayCost (conceptEvalPromise eval)`). -/
theorem fx15_prdim_iff_oneWayPubComm {C X : Type} [Fintype X] (eval : C → X → Bool) (d : Nat) :
    (∀ {α β : ℝ}, 0 < α → 0 ≤ β →
      HasRandOneWayCost (conceptEvalPromise eval) d (α * β) → HasPRDim eval d α β) ∧
    (∀ [Nonempty C] [Nonempty X] {α β δ : ℝ}, 0 ≤ α → α ≤ 1 → 0 ≤ β → 0 < δ →
      HasPRDim eval d α β → HasRandOneWayCost (conceptEvalPromise eval) d (α + (1 - α) * β + δ)) :=
  ⟨fun hα hβ hC => oneWayPubComm_to_prdim eval hα hβ hC,
   fun hα0 hα1 hβ hδ hR => prdim_to_oneWayPubComm eval hα0 hα1 hβ hR hδ⟩

end FeldmanXiaoOneWayComm

/-! ## Section 3: Beimel–Nissim–Stemmer '13 Equivalence `PRDim ↔ Pure-DP` -/

section BeimelNissimStemmerPureDP

/-- A labeled training sample of `m` domain-label pairs `(x_i, b_i) : X × Bool`. -/
abbrev Sample (X : Type) (m : Nat) := Fin m → (X × Bool)

/-- Neighboring datasets (`SampleAdj S S'`): `S` and `S'` agree on all coordinates except at most
one index `i₀ : Fin m`. -/
def SampleAdj {X : Type} {m : Nat} (S S' : Sample X m) : Prop :=
  ∃ i₀ : Fin m, ∀ i : Fin m, i ≠ i₀ → S i = S' i

/-- Pure `ε`-differential privacy (`IsPureDPLearner A ε`) for a randomized sample-based learner
`A : Sample X m → ProbDist H`: on neighboring datasets, output probabilities stay within `e^ε`. -/
def IsPureDPLearner {X H : Type} [Fintype H] {m : Nat}
    (A : Sample X m → ProbDist H) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ S S' : Sample X m, SampleAdj S S' →
    (∀ h : H, (A S).p h ≤ Real.exp ε * (A S').p h) ∧
    (∀ (E : H → Prop) [DecidablePred E],
      probEvent (A S) E ≤ Real.exp ε * probEvent (A S') E)

/-- **Dataset-Level `m`-Step Group Privacy (`group_privacy_sample_learner`):**
Any `m`-sample pure `ε`-DP learner satisfies `(A S).p h ≤ exp(m * ε) * (A S').p h` and
`probEvent (A S) E ≤ exp(m * ε) * probEvent (A S') E` across arbitrary datasets `S, S'`. -/
theorem group_privacy_sample_learner {X H : Type} [Fintype H] {m : Nat}
    (A : Sample X m → ProbDist H) {ε : ℝ} (hDP : IsPureDPLearner A ε)
    (S S' : Sample X m) :
    (∀ h : H, (A S).p h ≤ Real.exp ((m : ℝ) * ε) * (A S').p h) ∧
    (∀ (E : H → Prop) [DecidablePred E],
      probEvent (A S) E ≤ Real.exp ((m : ℝ) * ε) * probEvent (A S') E) := by
  have hprefix : ∀ (k : Nat), k ≤ m → ∀ (T T' : Sample X m),
      (∀ i : Fin m, k ≤ i.val → T i = T' i) →
      ∀ h : H, (A T).p h ≤ Real.exp ((k : ℝ) * ε) * (A T').p h := by
    intro k hk
    induction k with
    | zero =>
        intro T T' hEq h
        have hTT : T = T' := funext fun i => hEq i (Nat.zero_le _)
        subst hTT
        simp
    | succ k ih =>
        intro T T' hEq h
        have hkm : k < m := hk
        let Tmid : Sample X m := fun i => if i.val = k then T' i else T i
        have hadj : SampleAdj T Tmid := ⟨⟨k, hkm⟩, fun i hi => by
          have hne : i.val ≠ k := fun hv => hi (Fin.ext hv)
          simp [Tmid, hne]⟩
        have hstep := (hDP.2 T Tmid hadj).1 h
        have hrec : ∀ i : Fin m, k ≤ i.val → Tmid i = T' i := by
          intro i hi
          by_cases hik : i.val = k
          · simp [Tmid, hik]
          · have hge : k + 1 ≤ i.val := by omega
            simp [Tmid, hik, hEq i hge]
        have htail := ih (Nat.le_of_lt hkm) Tmid T' hrec h
        have hexp_eq : Real.exp (((k + 1 : Nat) : ℝ) * ε) = Real.exp ε * Real.exp ((k : ℝ) * ε) := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add, mul_comm]
        rw [hexp_eq, mul_assoc]
        exact le_trans hstep (mul_le_mul_of_nonneg_left htail (le_of_lt (Real.exp_pos ε)))
  have hpt : ∀ h : H, (A S).p h ≤ Real.exp ((m : ℝ) * ε) * (A S').p h :=
    hprefix m le_rfl S S' (fun i hi => absurd hi (not_le_of_gt i.isLt))
  refine ⟨hpt, fun E _ => ?_⟩
  unfold probEvent
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hE : E h
  · simp [hE, hpt h]
  · simp [hE]

/-- Labeled data distribution `(x, f x)` induced by `D : ProbDist X` and `f : X → Bool`. -/
noncomputable def labeledDist {X : Type} [Fintype X] (D : ProbDist X) (f : X → Bool) :
    ProbDist (X × Bool) where
  p xy := if xy.2 = f xy.1 then D.p xy.1 else 0
  nonneg xy := by split_ifs; exact D.nonneg _; exact le_rfl
  sum_one := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ x : X, ∑ b : Bool, if b = f x then D.p x else 0)
          = ∑ x : X, D.p x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_bool]
            cases f x <;> simp
      _ = 1 := D.sum_one

/-- Pure `ε`-DP `(α, β)`-PAC learner over sample size `m`: `A` satisfies `IsPureDPLearner A ε`,
and on every concept `c` and distribution `D`, outputting a hypothesis with `errProb ≤ α`
succeeds with probability at least `1 - β` over `S ~ (labeledDist D (eval c))^m` and `h ~ A S`. -/
def IsPureDPPACLearner {C X H : Type} [Fintype X] [Fintype H]
    (eval : C → X → Bool) (evalH : H → X → Bool) {m : Nat}
    (A : Sample X m → ProbDist H) (ε α β : ℝ) : Prop :=
  IsPureDPLearner A ε ∧
  ∀ (c : C) (D : ProbDist X),
    1 - β ≤ probEvent (bindProbDist (iidProbDist (X × Bool) m (labeledDist D (eval c))) A)
      (fun h => errProb D (eval c) (evalH h) ≤ α)

/-- **Beimel–Nissim–Stemmer '13 (`Pure-DP → PRDim`):**
Every `m`-sample pure `ε`-DP `(α, β)`-PAC learner (`0 ≤ β < 1`) induces a `d`-bit
probabilistic representation `HasPRDim eval d α β'` (`2 ^ d ≥ T`) by comparing any dataset
against a fixed dummy dataset `S₀` via `m`-step group privacy and taking `T` independent
draws from `A S₀`, whenever `(1 - (1 - β) * exp(-m * ε)) ^ T ≤ β'` (in particular, for
`T ≥ ln(1/β') * exp(m * ε) / (1 - β)`, giving `d = O(m * ε + log log(1/β'))`). -/
theorem pureDP_to_prdim {C X H : Type} [Fintype X] [Fintype H] [Nonempty X]
    (eval : C → X → Bool) (evalH : H → X → Bool) {m T d : Nat}
    (hT : 1 ≤ T) (hd : T ≤ 2 ^ d)
    (A : Sample X m → ProbDist H) {ε α β β' : ℝ}
    (_hβ0 : 0 ≤ β) (_hβ1 : β < 1)
    (hPAC : IsPureDPPACLearner eval evalH A ε α β)
    (hBoost : (1 - (1 - β) * Real.exp (-((m : ℝ) * ε))) ^ T ≤ β') :
    HasPRDim eval d α β' := by
  classical
  let x₀ : X := Classical.arbitrary X
  let S₀ : Sample X m := fun _ => (x₀, false)
  have hH_ne : Nonempty H := by
    by_contra hEmp
    have : IsEmpty H := not_nonempty_iff.mp hEmp
    have hsum := (A S₀).sum_one
    simp at hsum
  let : Nonempty H := hH_ne
  let rawDist : ProbDist (Fin T → H) := iidProbDist H T (A S₀)
  let Nseed : Nat := Fintype.card (Fin T → H)
  have hNseed : 0 < Nseed := Fintype.card_pos
  let eSeed : (Fin T → H) ≃ Fin Nseed := Fintype.equivFin (Fin T → H)
  let Srep : ProbRepScheme C X d :=
    { seeds := Nseed
      hSeeds := hNseed
      seedDist := mapProbDist eSeed rawDist
      rep := fun r idx =>
        let hs := eSeed.symm r
        if hidx : idx.val < T then evalH (hs ⟨idx.val, hidx⟩) else evalH (hs ⟨0, hT⟩) }
  refine ⟨Srep, fun c D => ?_⟩
  let good : H → Prop := fun h => errProb D (eval c) (evalH h) ≤ α
  let Dm := iidProbDist (X × Bool) m (labeledDist D (eval c))
  have havg := hPAC.2 c D
  rw [probEvent_bindProbDist] at havg
  have hex_good : ∃ Sstar : Sample X m, 1 - β ≤ probEvent (A Sstar) good := by
    by_contra hnone
    push Not at hnone
    have hpos_S : ∃ S₁ : Sample X m, 0 < Dm.p S₁ := by
      by_contra hno
      push Not at hno
      have hzero : (∑ S : Sample X m, Dm.p S) = 0 :=
        Finset.sum_eq_zero fun S _ => le_antisymm (hno S) (Dm.nonneg S)
      linarith [Dm.sum_one]
    rcases hpos_S with ⟨S₁, hS₁⟩
    have hlt : expect Dm (fun S => probEvent (A S) good) < 1 - β := by
      unfold expect
      have hsum_lt : (∑ S : Sample X m, Dm.p S * probEvent (A S) good) <
          ∑ S : Sample X m, Dm.p S * (1 - β) := by
        refine Finset.sum_lt_sum (fun S _ => mul_le_mul_of_nonneg_left (le_of_lt (hnone S)) (Dm.nonneg S))
          ⟨S₁, Finset.mem_univ S₁, mul_lt_mul_of_pos_left (hnone S₁) hS₁⟩
      have hconst : (∑ S : Sample X m, Dm.p S * (1 - β)) = 1 - β := by
        rw [← Finset.sum_mul, Dm.sum_one, one_mul]
      linarith
    linarith
  rcases hex_good with ⟨Sstar, hSstar⟩
  have hgp := (group_privacy_sample_learner A hPAC.1 Sstar S₀).2 good
  have hS0_good : (1 - β) * Real.exp (-((m : ℝ) * ε)) ≤ probEvent (A S₀) good := by
    have hmul : (1 - β) ≤ Real.exp ((m : ℝ) * ε) * probEvent (A S₀) good := le_trans hSstar hgp
    have hpos : 0 < Real.exp ((m : ℝ) * ε) := Real.exp_pos _
    rw [Real.exp_neg]
    calc
      (1 - β) * (Real.exp ((m : ℝ) * ε))⁻¹
          ≤ (Real.exp ((m : ℝ) * ε) * probEvent (A S₀) good) * (Real.exp ((m : ℝ) * ε))⁻¹ :=
            mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (le_of_lt hpos))
      _ = probEvent (A S₀) good := by field_simp [ne_of_gt hpos]
  have hS0_bad : probEvent (A S₀) (fun h => ¬ good h) ≤ 1 - (1 - β) * Real.exp (-((m : ℝ) * ε)) := by
    rw [probEvent_not (A S₀) good]
    linarith
  let δbad : ℝ := 1 - (1 - β) * Real.exp (-((m : ℝ) * ε))
  have hδ0 : 0 ≤ δbad := by
    have hle1 : (1 - β) * Real.exp (-((m : ℝ) * ε)) ≤ 1 := by
      have h1 := probEvent_le_one (A S₀) good
      linarith
    dsimp only [δbad]; linarith
  have hSub := iid_hasAllSubsetProdBound (A S₀) (n := T) (fun _ h => ¬ good h) hδ0
    (fun _ => hS0_bad) Finset.univ
  have hraw_fail : probEvent rawDist (fun hs => ∀ i : Fin T, ¬ good (hs i)) ≤ δbad ^ T := by
    have heq : probEvent rawDist (fun hs => ∀ i : Fin T, ¬ good (hs i)) =
        expect rawDist (subsetProd (fun i hs => decide (¬ good (hs i))) Finset.univ) := by
      unfold probEvent expect subsetProd boolInd
      refine Finset.sum_congr rfl fun hs _ => ?_
      by_cases hall : ∀ i : Fin T, ¬ good (hs i)
      · have hprod : (∏ i ∈ (Finset.univ : Finset (Fin T)),
            if decide (¬ good (hs i)) = true then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun i _ => by simp [hall i]
        simp [hall]
      · have hex : ∃ i : Fin T, good (hs i) := by
          by_contra hno
          exact hall fun i hgi => hno ⟨i, hgi⟩
        rcases hex with ⟨i0, hi0⟩
        simp only [hall, ↓reduceIte, zero_eq_mul]
        right
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
    rw [heq]
    simpa [rawDist, Finset.card_fin] using hSub
  have hmap_good : probEvent Srep.seedDist
      (fun r => ∃ idx : Fin (2 ^ d), errProb D (eval c) (Srep.rep r idx) ≤ α) =
      probEvent rawDist (fun hs => ∃ idx : Fin (2 ^ d),
        errProb D (eval c) (if hidx : idx.val < T then evalH (hs ⟨idx.val, hidx⟩)
          else evalH (hs ⟨0, hT⟩)) ≤ α) := by
    dsimp only [Srep]
    rw [probEvent_mapProbDist_eq]
    refine Finset.sum_congr rfl fun hs _ => ?_
    simp [eSeed.symm_apply_apply]
  rw [hmap_good]
  have hsub_ev : probEvent rawDist (fun hs => ∃ i : Fin T, good (hs i)) ≤
      probEvent rawDist (fun hs => ∃ idx : Fin (2 ^ d),
        errProb D (eval c) (if hidx : idx.val < T then evalH (hs ⟨idx.val, hidx⟩)
          else evalH (hs ⟨0, hT⟩)) ≤ α) := by
    refine probEvent_mono rawDist fun hs ⟨i, hi⟩ => ?_
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hd⟩, ?_⟩
    simpa [i.isLt, good] using hi
  have hraw_good : 1 - β' ≤ probEvent rawDist (fun hs => ∃ i : Fin T, good (hs i)) := by
    have hnot_raw := probEvent_not rawDist (fun hs => ∀ i : Fin T, ¬ good (hs i))
    have heq_neg : probEvent rawDist (fun hs => ¬ ∀ i : Fin T, ¬ good (hs i)) =
        probEvent rawDist (fun hs => ∃ i : Fin T, good (hs i)) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun hs _ => ?_
      by_cases h : ∃ i : Fin T, good (hs i)
      · have hnot : ¬ ∀ i : Fin T, ¬ good (hs i) := fun hall => by
          rcases h with ⟨i, hi⟩; exact hall i hi
        simp [hnot]
      · have hall : ∀ i : Fin T, ¬ good (hs i) := fun i hi => h ⟨i, hi⟩
        simp [hall]
    rw [← heq_neg, hnot_raw]
    have h1 : δbad ^ T ≤ β' := hBoost
    linarith
  exact le_trans hraw_good hsub_ev

/-- Sample agreement count `correctCount data h`: number of training examples `i : Fin m`
where hypothesis `h` agrees with the label `(data i).2`. -/
def correctCount {X : Type} {m : Nat} (data : Sample X m) (h : X → Bool) : Nat :=
  IK10MomentMethodChernoffCore.hitCount (fun i d => decide (h (d i).1 == (d i).2)) data

/-- Score sensitivity under neighboring datasets: changing one row alters `correctCount` by at
most `1`. -/
theorem correctCount_adj_diff_le_one {X : Type} {m : Nat} {data data' : Sample X m}
    (hadj : SampleAdj data data') (h : X → Bool) :
    correctCount data h ≤ correctCount data' h + 1 ∧
    correctCount data' h ≤ correctCount data h + 1 := by
  rcases hadj with ⟨i₀, hi₀⟩
  let f : Sample X m → Fin m → Nat := fun d i => if h (d i).1 == (d i).2 then 1 else 0
  have hsum_eq : ∀ d : Sample X m, correctCount d h = ∑ i : Fin m, f d i := fun d => by
    unfold correctCount IK10MomentMethodChernoffCore.hitCount IK10MomentMethodChernoffCore.hitSet f
    rw [Finset.card_filter]
    simp
  have hsplit : ∀ d : Sample X m, ∑ i : Fin m, f d i =
      f d i₀ + ∑ i ∈ Finset.univ.erase i₀, f d i := fun d =>
    (Finset.add_sum_erase Finset.univ (f d) (Finset.mem_univ i₀)).symm
  have herase : (∑ i ∈ Finset.univ.erase i₀, f data i) =
      ∑ i ∈ Finset.univ.erase i₀, f data' i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    dsimp only [f]
    rw [hi₀ i hne]
  have hf_le1 : ∀ d i, f d i ≤ 1 := fun d i => by
    dsimp only [f]; split_ifs <;> omega
  have h1 := hf_le1 data i₀
  have h2 := hf_le1 data' i₀
  rw [hsum_eq data, hsum_eq data', hsplit data, hsplit data', herase]
  omega

/-- Normalization constant for the Exponential Mechanism over `Fin (2 ^ d)` at fixed seed `r`. -/
noncomputable def expMechRepZ {C X : Type} {d m : Nat} (S : ProbRepScheme C X d)
    (ε : ℝ) (r : Fin S.seeds) (data : Sample X m) : ℝ :=
  ∑ idx : Fin (2 ^ d), Real.exp ((ε / 2) * (correctCount data (S.rep r idx) : ℝ))

private theorem expMechRepZ_pos {C X : Type} {d m : Nat} (S : ProbRepScheme C X d)
    (ε : ℝ) (r : Fin S.seeds) (data : Sample X m) :
    0 < expMechRepZ S ε r data := by
  unfold expMechRepZ
  refine Finset.sum_pos (fun idx _ => Real.exp_pos _) ?_
  exact ⟨⟨0, Nat.two_pow_pos d⟩, Finset.mem_univ _⟩

/-- Exponential Mechanism over the `2 ^ d` hypotheses `S.rep r` using score
`correctCount data (S.rep r idx)` and privacy scale `ε / 2`. -/
noncomputable def expMechRep {C X : Type} {d m : Nat} (S : ProbRepScheme C X d)
    (ε : ℝ) (r : Fin S.seeds) (data : Sample X m) : ProbDist (Fin (2 ^ d)) where
  p idx := Real.exp ((ε / 2) * (correctCount data (S.rep r idx) : ℝ)) / expMechRepZ S ε r data
  nonneg _ := div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (expMechRepZ_pos S ε r data))
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (expMechRepZ_pos S ε r data))

/-- The Beimel–Nissim–Stemmer pure `ε`-DP learner `bnsLearner S ε m`: sample a representation
seed `r ~ S.seedDist`, then output `(r, idx)` via `expMechRep S ε r data`. -/
noncomputable def bnsLearner {C X : Type} {d : Nat} (S : ProbRepScheme C X d)
    (ε : ℝ) (m : Nat) (data : Sample X m) : ProbDist (Fin S.seeds × Fin (2 ^ d)) :=
  bindProbDist S.seedDist fun r => mapProbDist (fun idx => (r, idx)) (expMechRep S ε r data)

/-- **Pure `ε`-Differential Privacy of `bnsLearner` (`bnsLearner_isPureDP`):**
For every `ε ≥ 0`, `bnsLearner S ε m` is a pure `ε`-DP sample learner. -/
theorem bnsLearner_isPureDP {C X : Type} {d m : Nat} (S : ProbRepScheme C X d)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsPureDPLearner (bnsLearner S ε m) ε := by
  refine ⟨hε, fun data data' hadj => ?_⟩
  have hsingle : ∀ r : Fin S.seeds, ∀ idx : Fin (2 ^ d),
      (expMechRep S ε r data).p idx ≤ Real.exp ε * (expMechRep S ε r data').p idx := by
    intro r idx
    have he2 : 0 ≤ ε / 2 := by linarith
    have hnum : ∀ idx' : Fin (2 ^ d),
        Real.exp ((ε / 2) * (correctCount data (S.rep r idx') : ℝ)) ≤
        Real.exp (ε / 2) * Real.exp ((ε / 2) * (correctCount data' (S.rep r idx') : ℝ)) := by
      intro idx'
      have hdiff := (correctCount_adj_diff_le_one hadj (S.rep r idx')).1
      have hcast : (correctCount data (S.rep r idx') : ℝ) ≤
          (correctCount data' (S.rep r idx') : ℝ) + 1 := by exact_mod_cast hdiff
      have hmul : (ε / 2) * (correctCount data (S.rep r idx') : ℝ) ≤
          ε / 2 + (ε / 2) * (correctCount data' (S.rep r idx') : ℝ) := by nlinarith
      calc
        Real.exp ((ε / 2) * (correctCount data (S.rep r idx') : ℝ))
            ≤ Real.exp (ε / 2 + (ε / 2) * (correctCount data' (S.rep r idx') : ℝ)) :=
              Real.exp_le_exp.mpr hmul
        _ = Real.exp (ε / 2) * Real.exp ((ε / 2) * (correctCount data' (S.rep r idx') : ℝ)) :=
              Real.exp_add _ _
    have hnum_rev : ∀ idx' : Fin (2 ^ d),
        Real.exp ((ε / 2) * (correctCount data' (S.rep r idx') : ℝ)) ≤
        Real.exp (ε / 2) * Real.exp ((ε / 2) * (correctCount data (S.rep r idx') : ℝ)) := by
      intro idx'
      have hdiff := (correctCount_adj_diff_le_one hadj (S.rep r idx')).2
      have hcast : (correctCount data' (S.rep r idx') : ℝ) ≤
          (correctCount data (S.rep r idx') : ℝ) + 1 := by exact_mod_cast hdiff
      have hmul : (ε / 2) * (correctCount data' (S.rep r idx') : ℝ) ≤
          ε / 2 + (ε / 2) * (correctCount data (S.rep r idx') : ℝ) := by nlinarith
      calc
        Real.exp ((ε / 2) * (correctCount data' (S.rep r idx') : ℝ))
            ≤ Real.exp (ε / 2 + (ε / 2) * (correctCount data (S.rep r idx') : ℝ)) :=
              Real.exp_le_exp.mpr hmul
        _ = Real.exp (ε / 2) * Real.exp ((ε / 2) * (correctCount data (S.rep r idx') : ℝ)) :=
              Real.exp_add _ _
    have hZ : expMechRepZ S ε r data' ≤ Real.exp (ε / 2) * expMechRepZ S ε r data := by
      unfold expMechRepZ
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun idx' _ => hnum_rev idx'
    have hZ1 := expMechRepZ_pos S ε r data
    have hZ2 := expMechRepZ_pos S ε r data'
    have hexp_eq : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by
      rw [← Real.exp_add]; ring_nf
    dsimp only [expMechRep]
    rw [div_le_iff₀ hZ1]
    calc
      Real.exp ((ε / 2) * (correctCount data (S.rep r idx) : ℝ))
          ≤ Real.exp (ε / 2) * Real.exp ((ε / 2) * (correctCount data' (S.rep r idx) : ℝ)) := hnum idx
      _ = Real.exp (ε / 2) * ((Real.exp ((ε / 2) * (correctCount data' (S.rep r idx) : ℝ)) /
            expMechRepZ S ε r data') * expMechRepZ S ε r data') := by
            field_simp [ne_of_gt hZ2]
      _ ≤ Real.exp (ε / 2) * ((Real.exp ((ε / 2) * (correctCount data' (S.rep r idx) : ℝ)) /
            expMechRepZ S ε r data') * (Real.exp (ε / 2) * expMechRepZ S ε r data)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ ?_) (le_of_lt (Real.exp_pos _))
            exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ2)
      _ = (Real.exp ε * (Real.exp ((ε / 2) * (correctCount data' (S.rep r idx) : ℝ)) /
            expMechRepZ S ε r data')) * expMechRepZ S ε r data := by
            rw [hexp_eq]; ring
  have hpt : ∀ p : Fin S.seeds × Fin (2 ^ d),
      (bnsLearner S ε m data).p p ≤ Real.exp ε * (bnsLearner S ε m data').p p := by
    intro ⟨r, idx⟩
    unfold bnsLearner bindProbDist mapProbDist
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r' _ => ?_
    by_cases hr : r' = r
    · subst hr
      simp only [Prod.mk.injEq, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
      have hs := hsingle r' idx
      calc
        S.seedDist.p r' * (expMechRep S ε r' data).p idx
            ≤ S.seedDist.p r' * (Real.exp ε * (expMechRep S ε r' data').p idx) :=
              mul_le_mul_of_nonneg_left hs (S.seedDist.nonneg r')
        _ = Real.exp ε * (S.seedDist.p r' * (expMechRep S ε r' data').p idx) := by ring
    · have hzero : ∀ g : Fin (2 ^ d) → ℝ,
          (∑ ω : Fin (2 ^ d), if (r', ω) = (r, idx) then g ω else 0) = 0 := fun g =>
        Finset.sum_eq_zero fun ω _ => by simp [hr]
      rw [hzero _, hzero _]
      simp
  refine ⟨hpt, fun E _ => ?_⟩
  unfold probEvent
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hE : E p
  · simp [hE, hpt p]
  · simp [hE]

/-- **Exponential Mechanism Utility Tail Bound (`expMechRep_tail_le`):**
If some reference index `mstar : Fin (2 ^ d)` exceeds every bad hypothesis `idx` by at least
`Δ` in `correctCount` (`Δ ≤ correctCount data (S.rep r mstar) - correctCount data (S.rep r idx)`),
then `Pr[expMechRep ∈ Bad] ≤ (2 ^ d : ℝ) * exp(-(ε / 2) * Δ)`. -/
theorem expMechRep_tail_le {C X : Type} {d m : Nat} (S : ProbRepScheme C X d)
    {ε : ℝ} (hε : 0 ≤ ε) (r : Fin S.seeds) (data : Sample X m)
    (Bad : Fin (2 ^ d) → Prop) [DecidablePred Bad]
    (mstar : Fin (2 ^ d)) {Δ : ℝ}
    (hgap : ∀ idx : Fin (2 ^ d), Bad idx →
      Δ ≤ (correctCount data (S.rep r mstar) : ℝ) - (correctCount data (S.rep r idx) : ℝ)) :
    probEvent (expMechRep S ε r data) Bad ≤ (2 ^ d : ℝ) * Real.exp (-(ε / 2) * Δ) := by
  have hZ_ge : Real.exp ((ε / 2) * (correctCount data (S.rep r mstar) : ℝ)) ≤
      expMechRepZ S ε r data := by
    unfold expMechRepZ
    exact Finset.single_le_sum (f := fun idx : Fin (2 ^ d) =>
        Real.exp ((ε / 2) * (correctCount data (S.rep r idx) : ℝ)))
      (fun idx _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ mstar)
  have hZ_pos : 0 < expMechRepZ S ε r data := expMechRepZ_pos S ε r data
  have hpt : ∀ idx : Fin (2 ^ d), Bad idx →
      (expMechRep S ε r data).p idx ≤ Real.exp (-(ε / 2) * Δ) := by
    intro idx hbad
    have hg := hgap idx hbad
    have hmul : (ε / 2) * (correctCount data (S.rep r idx) : ℝ) -
        (ε / 2) * (correctCount data (S.rep r mstar) : ℝ) ≤ -(ε / 2) * Δ := by
      nlinarith
    have hratio : Real.exp ((ε / 2) * (correctCount data (S.rep r idx) : ℝ)) /
        Real.exp ((ε / 2) * (correctCount data (S.rep r mstar) : ℝ)) ≤
        Real.exp (-(ε / 2) * Δ) := by
      rw [← Real.exp_sub]
      exact Real.exp_le_exp.mpr hmul
    dsimp only [expMechRep]
    calc
      Real.exp ((ε / 2) * (correctCount data (S.rep r idx) : ℝ)) / expMechRepZ S ε r data
          ≤ Real.exp ((ε / 2) * (correctCount data (S.rep r idx) : ℝ)) /
              Real.exp ((ε / 2) * (correctCount data (S.rep r mstar) : ℝ)) := by
            exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (Real.exp_pos _) hZ_ge
      _ ≤ Real.exp (-(ε / 2) * Δ) := hratio
  unfold probEvent
  calc
    (∑ idx : Fin (2 ^ d), if Bad idx then (expMechRep S ε r data).p idx else 0)
        ≤ ∑ _idx : Fin (2 ^ d), Real.exp (-(ε / 2) * Δ) := by
          refine Finset.sum_le_sum fun idx _ => ?_
          split_ifs with hbad
          · exact hpt idx hbad
          · exact le_of_lt (Real.exp_pos _)
    _ = (2 ^ d : ℝ) * Real.exp (-(ε / 2) * Δ) := by
          simp [Finset.sum_const, nsmul_eq_mul]

-- Two-sided additive Hoeffding bound allowing boundary means `δ = 0` or `δ = 1`.
private theorem hoeffding_two_sided_any {m : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin m → Ω → Bool) {δ η : ℝ} (hm : 1 ≤ m)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hη0 : 0 ≤ η)
    (hUp : HasAllSubsetProdBound D X δ)
    (hLo : HasAllSubsetProdBound D (fun i ω => !X i ω) (1 - δ)) :
    probEvent D (fun ω => η * (m : ℝ) ≤ |(IK10MomentMethodChernoffCore.hitCount X ω : ℝ) - δ * (m : ℝ)|) ≤
      2 * Real.exp (-2 * η ^ 2 * (m : ℝ)) := by
  classical
  by_cases hη_zero : η = 0
  · subst hη_zero
    simp only [zero_mul]
    exact le_trans (probEvent_le_one D _) (by norm_num)
  have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη_zero)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hupper : probEvent D (fun ω => (δ + η) * (m : ℝ) ≤
      (IK10MomentMethodChernoffCore.hitCount X ω : ℝ)) ≤
      Real.exp (-2 * η ^ 2 * (m : ℝ)) := by
    by_cases hhi : δ + η ≤ 1
    · have h1 := ik10_hoeffding_upper D X (γ := δ + η) (δ := δ) hδ0 (by linarith) hhi hUp
      have heq : (δ + η - δ) ^ 2 = η ^ 2 := by ring
      simpa [heq] using h1
    · have hzero : probEvent D (fun ω => (δ + η) * (m : ℝ) ≤
          (IK10MomentMethodChernoffCore.hitCount X ω : ℝ)) = 0 := by
        unfold probEvent
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hcard : (IK10MomentMethodChernoffCore.hitCount X ω : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (by
            unfold IK10MomentMethodChernoffCore.hitCount IK10MomentMethodChernoffCore.hitSet
            exact (Finset.card_filter_le _ _).trans (by simp))
        have hgt : (m : ℝ) < (δ + η) * (m : ℝ) := by nlinarith
        have hnot : ¬ ((δ + η) * (m : ℝ) ≤ (IK10MomentMethodChernoffCore.hitCount X ω : ℝ)) := by
          linarith
        simp [hnot]
      rw [hzero]
      exact le_of_lt (Real.exp_pos _)
  have hlower : probEvent D (fun ω =>
      (IK10MomentMethodChernoffCore.hitCount X ω : ℝ) ≤ (δ - η) * (m : ℝ)) ≤
      Real.exp (-2 * η ^ 2 * (m : ℝ)) := by
    by_cases hlo : η ≤ δ
    · have h2 := ik10_hoeffding_lower D X (γ := δ - η) (δ := δ) (by linarith) (by linarith) hδ1 hLo
      have heq : (δ - (δ - η)) ^ 2 = η ^ 2 := by ring
      simpa [heq] using h2
    · have hzero : probEvent D (fun ω =>
          (IK10MomentMethodChernoffCore.hitCount X ω : ℝ) ≤ (δ - η) * (m : ℝ)) = 0 := by
        unfold probEvent
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hnn : (0 : ℝ) ≤ (IK10MomentMethodChernoffCore.hitCount X ω : ℝ) := Nat.cast_nonneg _
        have hneg : (δ - η) * (m : ℝ) < 0 := by nlinarith
        have hnot : ¬ ((IK10MomentMethodChernoffCore.hitCount X ω : ℝ) ≤ (δ - η) * (m : ℝ)) := by
          linarith
        simp [hnot]
      rw [hzero]
      exact le_of_lt (Real.exp_pos _)
  have hmono : probEvent D (fun ω => η * (m : ℝ) ≤
      |(IK10MomentMethodChernoffCore.hitCount X ω : ℝ) - δ * (m : ℝ)|) ≤
      probEvent D (fun ω =>
        (δ + η) * (m : ℝ) ≤ (IK10MomentMethodChernoffCore.hitCount X ω : ℝ) ∨
        (IK10MomentMethodChernoffCore.hitCount X ω : ℝ) ≤ (δ - η) * (m : ℝ)) := by
    refine probEvent_mono D fun ω hω => ?_
    rcases le_or_gt 0 ((IK10MomentMethodChernoffCore.hitCount X ω : ℝ) - δ * (m : ℝ)) with hnn | hneg
    · left; rw [abs_of_nonneg hnn] at hω; linarith
    · right; rw [abs_of_neg hneg] at hω; linarith
  have hunion := probEvent_or_le D
    (fun ω => (δ + η) * (m : ℝ) ≤ (IK10MomentMethodChernoffCore.hitCount X ω : ℝ))
    (fun ω => (IK10MomentMethodChernoffCore.hitCount X ω : ℝ) ≤ (δ - η) * (m : ℝ))
  linarith

-- Finite union bound over an existential predicate indexed by `Fin K`.
private theorem probEvent_exists_fin_le {Ω : Type*} [Fintype Ω] {K : Nat}
    (D : ProbDist Ω) (P : Fin K → Ω → Prop) [∀ k, DecidablePred (P k)] :
    probEvent D (fun ω => ∃ k : Fin K, P k ω) ≤ ∑ k : Fin K, probEvent D (P k) := by
  classical
  unfold probEvent
  calc
    (∑ ω : Ω, if (∃ k : Fin K, P k ω) then D.p ω else 0)
        ≤ ∑ ω : Ω, ∑ k : Fin K, (if P k ω then D.p ω else 0) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hex : ∃ k : Fin K, P k ω
          · rcases hex with ⟨k0, hk0⟩
            have hite : ∃ k : Fin K, P k ω := ⟨k0, hk0⟩
            simp only [hite, ↓reduceIte]
            calc
              D.p ω = if P k0 ω then D.p ω else 0 := by simp [hk0]
              _ ≤ ∑ k : Fin K, if P k ω then D.p ω else 0 :=
                    Finset.single_le_sum (f := fun k : Fin K => if P k ω then D.p ω else 0)
                      (fun k _ => by split_ifs; exact D.nonneg ω; exact le_rfl)
                      (Finset.mem_univ k0)
          · simp only [hex, ↓reduceIte]
            exact Finset.sum_nonneg fun k _ => by split_ifs; exact D.nonneg ω; exact le_rfl
    _ = ∑ k : Fin K, ∑ ω : Ω, if P k ω then D.p ω else 0 := Finset.sum_comm

/-- **Beimel–Nissim–Stemmer '13 Sample-Complexity & PAC Utility (`bnsLearner_isPAC`):**
If `S : ProbRepScheme C X d` (`α/2`, `β/2`)-represents `eval`, and sample size `m ≥ 1`
satisfies the polynomial bounds `2 * 2^d * exp(-2 (α/6)^2 m) ≤ β / 4` and
`2^d * exp(-(ε/2)(α/6) m) ≤ β / 4`, then `bnsLearner S ε m` is a pure `ε`-DP `(α, β)`-PAC
learner (`m = O((d + log(1/β)) * (1/α² + 1/(α * ε)))`). -/
theorem bnsLearner_isPAC {C X : Type} [Fintype X]
    (eval : C → X → Bool) {d m : Nat} (hm : 1 ≤ m)
    (S : ProbRepScheme C X d) {ε α β : ℝ}
    (hε : 0 ≤ ε) (hα0 : 0 < α) (hβ0 : 0 ≤ β)
    (hValid : S.ValidFor eval (α / 2) (β / 2))
    (hm_hoef : (2 ^ d : ℝ) * (2 * Real.exp (-2 * (α / 6) ^ 2 * (m : ℝ))) ≤ β / 4)
    (hm_exp : (2 ^ d : ℝ) * Real.exp (-(ε / 2) * (α / 6) * (m : ℝ)) ≤ β / 4) :
    IsPureDPPACLearner eval (fun p => S.rep p.1 p.2) (bnsLearner S ε m) ε α β := by
  classical
  refine ⟨bnsLearner_isPureDP S hε, fun c D => ?_⟩
  let Dm : ProbDist (Sample X m) := iidProbDist (X × Bool) m (labeledDist D (eval c))
  let GoodPair : (Fin S.seeds × Fin (2 ^ d)) → Prop := fun p => errProb D (eval c) (S.rep p.1 p.2) ≤ α
  let BadPair : (Fin S.seeds × Fin (2 ^ d)) → Prop := fun p => ¬ GoodPair p
  suffices hfail : probEvent (bindProbDist Dm (bnsLearner S ε m)) BadPair ≤ β by
    have hnot := probEvent_not (bindProbDist Dm (bnsLearner S ε m)) GoodPair
    have hsame : probEvent (bindProbDist Dm (bnsLearner S ε m)) BadPair =
        probEvent (bindProbDist Dm (bnsLearner S ε m)) (fun p => ¬ GoodPair p) := rfl
    rw [hsame, hnot] at hfail
    linarith
  have hswap : probEvent (bindProbDist Dm (bnsLearner S ε m)) BadPair =
      expect S.seedDist (fun r => expect Dm (fun data =>
        probEvent (expMechRep S ε r data) (fun idx => BadPair (r, idx)))) := by
    rw [probEvent_bindProbDist]
    unfold expect bnsLearner
    calc
      (∑ data : Sample X m, Dm.p data *
          probEvent (bindProbDist S.seedDist fun r =>
            mapProbDist (fun idx => (r, idx)) (expMechRep S ε r data)) BadPair)
          = ∑ data : Sample X m, Dm.p data *
              ∑ r : Fin S.seeds, S.seedDist.p r *
                probEvent (expMechRep S ε r data) (fun idx => BadPair (r, idx)) := by
            refine Finset.sum_congr rfl fun data _ => ?_
            rw [probEvent_bindProbDist]
            congr 1
            unfold expect
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            exact probEvent_mapProbDist_eq (fun idx => (r, idx)) (expMechRep S ε r data) BadPair
      _ = ∑ data : Sample X m, ∑ r : Fin S.seeds,
            Dm.p data * (S.seedDist.p r *
              probEvent (expMechRep S ε r data) (fun idx => BadPair (r, idx))) := by
            refine Finset.sum_congr rfl fun data _ => Finset.mul_sum _ _ _
      _ = ∑ r : Fin S.seeds, ∑ data : Sample X m,
            Dm.p data * (S.seedDist.p r *
              probEvent (expMechRep S ε r data) (fun idx => BadPair (r, idx))) := Finset.sum_comm
      _ = ∑ r : Fin S.seeds, S.seedDist.p r *
            ∑ data : Sample X m, Dm.p data *
              probEvent (expMechRep S ε r data) (fun idx => BadPair (r, idx)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun data _ => by ring
  rw [hswap]
  let goodSeed : Fin S.seeds → Prop := fun r => ∃ mstar : Fin (2 ^ d),
    errProb D (eval c) (S.rep r mstar) ≤ α / 2
  have hgood_r : ∀ r : Fin S.seeds, goodSeed r →
      expect Dm (fun data => probEvent (expMechRep S ε r data) (fun idx => BadPair (r, idx))) ≤
        β / 4 + β / 4 := by
    intro r ⟨mstar, hmstar⟩
    let acc : Fin (2 ^ d) → ℝ := fun idx => 1 - errProb D (eval c) (S.rep r idx)
    let U : Sample X m → Prop := fun data => ∃ idx : Fin (2 ^ d),
      (α / 6) * (m : ℝ) ≤ |(correctCount data (S.rep r idx) : ℝ) - acc idx * (m : ℝ)|
    have hU_le : probEvent Dm U ≤ β / 4 := by
      have hidx_le : ∀ idx : Fin (2 ^ d),
          probEvent Dm (fun data => (α / 6) * (m : ℝ) ≤
            |(correctCount data (S.rep r idx) : ℝ) - acc idx * (m : ℝ)|) ≤
            2 * Real.exp (-2 * (α / 6) ^ 2 * (m : ℝ)) := by
        intro idx
        let pred : (X × Bool) → Bool := fun xy => S.rep r idx xy.1 == xy.2
        have hacc_eq : probEvent (labeledDist D (eval c)) (fun xy => pred xy = true) = acc idx := by
          unfold labeledDist acc errProb probEvent
          dsimp only
          rw [Fintype.sum_prod_type]
          have hrow : (∑ x : X, ∑ b : Bool, if pred (x, b) = true then
              (if b = eval c x then D.p x else 0) else 0) =
              ∑ x : X, if S.rep r idx x = eval c x then D.p x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_bool]
            dsimp only [pred]
            by_cases hr : S.rep r idx x = true <;> by_cases he : eval c x = true <;>
              simp [hr, he]
          have hnot : (1 - ∑ x : X, if eval c x ≠ S.rep r idx x then D.p x else 0) =
              ∑ x : X, if S.rep r idx x = eval c x then D.p x else 0 := by
            rw [← D.sum_one, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hEq : S.rep r idx x = eval c x
            · have hnn : ¬ (eval c x ≠ S.rep r idx x) := fun h => h hEq.symm
              simp [hEq]
            · have hne : eval c x ≠ S.rep r idx x := fun h => hEq h.symm
              simp [hEq, hne]
          rw [hrow, hnot]
        have hacc0 : 0 ≤ acc idx := by
          dsimp only [acc]; linarith [errProb_le_one D (eval c) (S.rep r idx)]
        have hacc1 : acc idx ≤ 1 := by
          dsimp only [acc]; linarith [errProb_nonneg D (eval c) (S.rep r idx)]
        have hUp := iid_hasAllSubsetProdBound (labeledDist D (eval c)) (n := m)
          (fun _ xy => pred xy = true) hacc0 (fun _ => le_of_eq hacc_eq)
        have hLo := iid_hasAllSubsetProdBound (labeledDist D (eval c)) (n := m)
          (fun _ xy => !(pred xy = true)) (δ := 1 - acc idx) (by linarith) (fun _ => by
            have hnot_eq : probEvent (labeledDist D (eval c)) (fun xy => !(pred xy = true)) =
                probEvent (labeledDist D (eval c)) (fun xy => ¬ (pred xy = true)) := by
              unfold probEvent; refine Finset.sum_congr rfl fun xy _ => by cases pred xy <;> simp
            rw [hnot_eq, probEvent_not, hacc_eq])
        have hhoef := hoeffding_two_sided_any Dm (fun i data => decide (pred (data i) = true))
          (η := α / 6) hm hacc0 hacc1 (by linarith) hUp (by simpa using hLo)
        refine le_trans (probEvent_mono Dm fun data hdata => ?_) hhoef
        have hcnt : IK10MomentMethodChernoffCore.hitCount
            (fun i data => decide (pred (data i) = true)) data =
            correctCount data (S.rep r idx) := by
          unfold correctCount IK10MomentMethodChernoffCore.hitCount
            IK10MomentMethodChernoffCore.hitSet pred
          simp
        rwa [hcnt]
      calc
        probEvent Dm U
            ≤ ∑ idx : Fin (2 ^ d), probEvent Dm (fun data =>
                (α / 6) * (m : ℝ) ≤ |(correctCount data (S.rep r idx) : ℝ) - acc idx * (m : ℝ)|) :=
              probEvent_exists_fin_le Dm _
        _ ≤ ∑ _idx : Fin (2 ^ d), (2 * Real.exp (-2 * (α / 6) ^ 2 * (m : ℝ))) :=
              Finset.sum_le_sum fun idx _ => hidx_le idx
        _ = (2 ^ d : ℝ) * (2 * Real.exp (-2 * (α / 6) ^ 2 * (m : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ β / 4 := hm_hoef
    have hnotU_le : ∀ data : Sample X m, ¬ U data →
        probEvent (expMechRep S ε r data) (fun idx => BadPair (r, idx)) ≤ β / 4 := by
      intro data hnotU
      have hconc : ∀ idx : Fin (2 ^ d),
          |(correctCount data (S.rep r idx) : ℝ) - acc idx * (m : ℝ)| < (α / 6) * (m : ℝ) := by
        intro idx
        by_contra hge
        exact hnotU ⟨idx, le_of_not_gt hge⟩
      have htail := expMechRep_tail_le S hε r data (fun idx => BadPair (r, idx)) mstar
        (Δ := (α / 6) * (m : ℝ)) (fun idx hbad => by
          have herr_gt : α < errProb D (eval c) (S.rep r idx) := by
            by_contra hle
            dsimp only [BadPair, GoodPair] at hbad
            exact hbad (le_of_not_gt hle)
          have h1 := (abs_lt.mp (hconc mstar)).1
          have h2 := (abs_lt.mp (hconc idx)).2
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hgap_acc : (α / 2) * (m : ℝ) ≤ (acc mstar - acc idx) * (m : ℝ) := by
            have hdiff : α / 2 ≤ acc mstar - acc idx := by
              dsimp only [acc]; linarith
            exact mul_le_mul_of_nonneg_right hdiff (le_of_lt hm_pos)
          linarith)
      rw [← mul_assoc] at htail
      exact le_trans htail hm_exp
    unfold expect
    calc
      (∑ data : Sample X m,
          Dm.p data * probEvent (expMechRep S ε r data) (fun idx => BadPair (r, idx)))
          ≤ ∑ data : Sample X m,
              ((if U data then Dm.p data else 0) + Dm.p data * (β / 4)) := by
            refine Finset.sum_le_sum fun data _ => ?_
            by_cases hu : U data
            · simp only [hu, ↓reduceIte]
              have h1 := probEvent_le_one (expMechRep S ε r data) (fun idx => BadPair (r, idx))
              have hnn : 0 ≤ Dm.p data * (β / 4) := mul_nonneg (Dm.nonneg data) (by linarith)
              linarith [mul_le_mul_of_nonneg_left h1 (Dm.nonneg data)]
            · simp only [hu, ↓reduceIte, zero_add]
              exact mul_le_mul_of_nonneg_left (hnotU_le data hu) (Dm.nonneg data)
      _ = probEvent Dm U + (∑ data : Sample X m, Dm.p data * (β / 4)) := Finset.sum_add_distrib
      _ = probEvent Dm U + β / 4 := by
          congr 1; rw [← Finset.sum_mul, Dm.sum_one, one_mul]
      _ ≤ β / 4 + β / 4 := by linarith
  have hbad_seed : probEvent S.seedDist (fun r => ¬ goodSeed r) ≤ β / 2 := by
    have hnot := probEvent_not S.seedDist goodSeed
    have hv := hValid c D
    change 1 - β / 2 ≤ probEvent S.seedDist goodSeed at hv
    linarith
  unfold expect
  calc
    (∑ r : Fin S.seeds, S.seedDist.p r *
        expect Dm (fun data => probEvent (expMechRep S ε r data) (fun idx => BadPair (r, idx))))
        ≤ ∑ r : Fin S.seeds,
            ((if goodSeed r then 0 else S.seedDist.p r) + S.seedDist.p r * (β / 2)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          by_cases hg : goodSeed r
          · simp only [hg, ↓reduceIte, zero_add]
            have hr := hgood_r r hg
            exact mul_le_mul_of_nonneg_left (by linarith) (S.seedDist.nonneg r)
          · simp only [hg, ↓reduceIte]
            have h1 : expect Dm (fun data => probEvent (expMechRep S ε r data) (fun idx => BadPair (r, idx))) ≤ 1 := by
              unfold expect
              calc
                (∑ data : Sample X m,
                    Dm.p data * probEvent (expMechRep S ε r data) (fun idx => BadPair (r, idx)))
                    ≤ ∑ data : Sample X m, Dm.p data * 1 :=
                      Finset.sum_le_sum fun data _ => mul_le_mul_of_nonneg_left (probEvent_le_one _ _) (Dm.nonneg data)
                _ = 1 := by simp [Dm.sum_one]
            have hnn : 0 ≤ S.seedDist.p r * (β / 2) := mul_nonneg (S.seedDist.nonneg r) (by linarith)
            linarith [mul_le_mul_of_nonneg_left h1 (S.seedDist.nonneg r)]
    _ = probEvent S.seedDist (fun r => ¬ goodSeed r) +
          (∑ r : Fin S.seeds, S.seedDist.p r * (β / 2)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          unfold probEvent
          refine Finset.sum_congr rfl fun r _ => by by_cases hg : goodSeed r <;> simp [hg]
    _ = probEvent S.seedDist (fun r => ¬ goodSeed r) + β / 2 := by
          congr 1; rw [← Finset.sum_mul, S.seedDist.sum_one, one_mul]
    _ ≤ β / 2 + β / 2 := by linarith
    _ = β := by ring

/-- **Explicit Logarithmic Sample-Complexity Instantiation (`prdim_to_pureDP`):**
Any `m ≥ max (ceil((36 / α²) * log(8 * 2^d / β))) (ceil((12 / (α * ε)) * log(4 * 2^d / β))) + 1`
satisfies the exact exponential hypotheses of `bnsLearner_isPAC`, yielding pure `ε`-DP
`(α, β)`-PAC learning with `m = O((d + log(1/β)) * (1/α² + 1/(α * ε)))` samples. -/
theorem prdim_to_pureDP {C X : Type} [Fintype X]
    (eval : C → X → Bool) {d m : Nat} (S : ProbRepScheme C X d)
    {ε α β : ℝ} (hε : 0 < ε) (hα0 : 0 < α) (hβ0 : 0 < β) (hValid : S.ValidFor eval (α / 2) (β / 2))
    (hm_h : (18 / α ^ 2) * Real.log (8 * (2 ^ d : ℝ) / β) ≤ (m : ℝ))
    (hm_e : (12 / (α * ε)) * Real.log (4 * (2 ^ d : ℝ) / β) ≤ (m : ℝ))
    (hm1 : 1 ≤ m) :
    IsPureDPPACLearner eval (fun p => S.rep p.1 p.2) (bnsLearner S ε m) ε α β := by
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hm_hoef : (2 ^ d : ℝ) * (2 * Real.exp (-2 * (α / 6) ^ 2 * (m : ℝ))) ≤ β / 4 := by
    have hmul : Real.log (8 * (2 ^ d : ℝ) / β) ≤ 2 * (α / 6) ^ 2 * (m : ℝ) := by
      have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα0
      have h1 : (α ^ 2 / 18) * ((18 / α ^ 2) * Real.log (8 * (2 ^ d : ℝ) / β)) ≤
          (α ^ 2 / 18) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm_h (by positivity)
      have h2 : (α ^ 2 / 18) * ((18 / α ^ 2) * Real.log (8 * (2 ^ d : ℝ) / β)) =
          Real.log (8 * (2 ^ d : ℝ) / β) := by field_simp [ne_of_gt hα2]
      have h3 : (α ^ 2 / 18) * (m : ℝ) = 2 * (α / 6) ^ 2 * (m : ℝ) := by ring
      linarith
    have hexp : 8 * (2 ^ d : ℝ) / β ≤ Real.exp (2 * (α / 6) ^ 2 * (m : ℝ)) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact hmul
    rw [show (-2 * (α / 6) ^ 2 * (m : ℝ)) = -(2 * (α / 6) ^ 2 * (m : ℝ)) by ring, Real.exp_neg]
    calc
      (2 ^ d : ℝ) * (2 * (Real.exp (2 * (α / 6) ^ 2 * (m : ℝ)))⁻¹)
          ≤ (2 ^ d : ℝ) * (2 * (8 * (2 ^ d : ℝ) / β)⁻¹) := by
            gcongr
      _ = β / 4 := by field_simp [ne_of_gt h2d_pos, ne_of_gt hβ0]; ring
  have hm_exp : (2 ^ d : ℝ) * Real.exp (-(ε / 2) * (α / 6) * (m : ℝ)) ≤ β / 4 := by
    have hmul : Real.log (4 * (2 ^ d : ℝ) / β) ≤ (ε / 2) * (α / 6) * (m : ℝ) := by
      have hαε : 0 < α * ε := mul_pos hα0 hε
      have h1 : (α * ε / 12) * ((12 / (α * ε)) * Real.log (4 * (2 ^ d : ℝ) / β)) ≤
          (α * ε / 12) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm_e (by positivity)
      have h2 : (α * ε / 12) * ((12 / (α * ε)) * Real.log (4 * (2 ^ d : ℝ) / β)) =
          Real.log (4 * (2 ^ d : ℝ) / β) := by field_simp [ne_of_gt hαε]
      have h3 : (α * ε / 12) * (m : ℝ) = (ε / 2) * (α / 6) * (m : ℝ) := by ring
      linarith
    have hexp : 4 * (2 ^ d : ℝ) / β ≤ Real.exp ((ε / 2) * (α / 6) * (m : ℝ)) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact hmul
    rw [show (-(ε / 2) * (α / 6) * (m : ℝ)) = -((ε / 2) * (α / 6) * (m : ℝ)) by ring, Real.exp_neg]
    calc
      (2 ^ d : ℝ) * (Real.exp ((ε / 2) * (α / 6) * (m : ℝ)))⁻¹
          ≤ (2 ^ d : ℝ) * (4 * (2 ^ d : ℝ) / β)⁻¹ := by
            gcongr
      _ = β / 4 := by field_simp [ne_of_gt h2d_pos, ne_of_gt hβ0]
  exact bnsLearner_isPAC eval hm1 S (le_of_lt hε) hα0 (le_of_lt hβ0) hValid hm_hoef hm_exp

/-- **Beimel–Nissim–Stemmer '13 Bidirectional Equivalence (`bns13_prdim_iff_pureDP_sample_complexity`):**
Combines `pureDP_to_prdim` (`Pure-DP → PRDim`) and `prdim_to_pureDP` (`PRDim → Pure-DP`). -/
theorem bns13_prdim_iff_pureDP_sample_complexity :
    (∀ {C X H : Type} [Fintype X] [Fintype H] [Nonempty X]
      (eval : C → X → Bool) (evalH : H → X → Bool) {m T d : Nat},
      1 ≤ T → T ≤ 2 ^ d → ∀ (A : Sample X m → ProbDist H) {ε α β β' : ℝ},
      0 ≤ β → β < 1 → IsPureDPPACLearner eval evalH A ε α β →
      (1 - (1 - β) * Real.exp (-((m : ℝ) * ε))) ^ T ≤ β' →
      HasPRDim eval d α β') ∧
    (∀ {C X : Type} [Fintype X] (eval : C → X → Bool) {d m : Nat}
      (S : ProbRepScheme C X d) {ε α β : ℝ},
      0 < ε → 0 < α → 0 < β → S.ValidFor eval (α / 2) (β / 2) →
      (18 / α ^ 2) * Real.log (8 * (2 ^ d : ℝ) / β) ≤ (m : ℝ) →
      (12 / (α * ε)) * Real.log (4 * (2 ^ d : ℝ) / β) ≤ (m : ℝ) →
      1 ≤ m →
      IsPureDPPACLearner eval (fun p => S.rep p.1 p.2) (bnsLearner S ε m) ε α β) :=
  ⟨fun {_ _ _} _ _ _ eval evalH {_ _ _} hT hd A {_ _ _ _} hβ0 hβ1 hPAC hB =>
      pureDP_to_prdim eval evalH hT hd A hβ0 hβ1 hPAC hB,
   fun {_ _} _ eval {_ _} S {_ _ _} hε hα0 hβ0 hV h1 h2 hm1 =>
      prdim_to_pureDP eval S hε hα0 hβ0 hV h1 h2 hm1⟩

end BeimelNissimStemmerPureDP

/-! ## Section 4: `EQ_N` Separation (`PRDim(EQ_N) = O(1)` vs. `DRDim(EQ_N) = Θ(log N)`) -/

section EqSeparationAndWitnesses

/-- Pointwise equality concept class `EQ_{2^k}` on `k`-bit strings `F2Vec k`. -/
def eqEval {k : Nat} (c x : F2Vec k) : Bool :=
  decide (c = x)

-- Exact 1/2 unbiasedness of `f2Dot v u` over uniform `v : F2Vec k` for any nonzero `u`.
private theorem f2Dot_uniform_half {k : Nat} (u : F2Vec k) (hu : u ≠ f2Zero k) :
    probEvent (finUnifProbDist (Fintype.card (F2Vec k)) Fintype.card_pos)
      (fun r => f2Dot ((Fintype.equivFin (F2Vec k)).symm r) u = false) = 1 / 2 := by
  have hex : ∃ j₀ : Fin k, u j₀ = true := by
    by_contra hno
    push Not at hno
    apply hu
    funext j
    cases hj : u j
    · rfl
    · exact absurd hj (hno j)
  rcases hex with ⟨j₀, hj₀⟩
  let e : F2Vec k ≃ F2Vec k :=
    { toFun := fun v => f2Add v (f2Unit k j₀)
      invFun := fun v => f2Add v (f2Unit k j₀)
      left_inv := fun v => by dsimp only; rw [f2Add_assoc, f2Add_self, f2Add_zero_right]
      right_inv := fun v => by dsimp only; rw [f2Add_assoc, f2Add_self, f2Add_zero_right] }
  have hflip : ∀ v : F2Vec k, f2Dot (e v) u = !(f2Dot v u) := fun v => by
    change f2Dot (f2Add v (f2Unit k j₀)) u = !(f2Dot v u)
    rw [f2Dot_add_left, f2Dot_unit_left, hj₀]
    cases f2Dot v u <;> rfl
  let cF : Nat := (Finset.univ.filter fun v : F2Vec k => f2Dot v u = false).card
  let cT : Nat := (Finset.univ.filter fun v : F2Vec k => f2Dot v u = true).card
  have hcard_eq : cF = cT := by
    dsimp only [cF, cT]
    have himg : (Finset.univ.filter fun v : F2Vec k => f2Dot v u = true) =
        (Finset.univ.filter fun v : F2Vec k => f2Dot v u = false).image e := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        have hf := hflip (e.symm w)
        rw [e.apply_symm_apply, hw] at hf
        cases hb : f2Dot (e.symm w) u
        · rfl
        · rw [hb] at hf; cases hf
      · rintro ⟨v, hv, rfl⟩
        rw [hflip v, hv]
        rfl
    rw [himg, Finset.card_image_of_injective _ e.injective]
  have hsum_card : cF + cT = Fintype.card (F2Vec k) := by
    dsimp only [cF, cT]
    have hdisj : Disjoint (Finset.univ.filter fun v : F2Vec k => f2Dot v u = false)
        (Finset.univ.filter fun v : F2Vec k => f2Dot v u = true) := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2
      rw [h1] at h2
      cases h2
    have hunion : (Finset.univ.filter fun v : F2Vec k => f2Dot v u = false) ∪
        (Finset.univ.filter fun v : F2Vec k => f2Dot v u = true) = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases f2Dot v u <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hhalf_nat : 2 * cF = Fintype.card (F2Vec k) := by omega
  let eF := (Fintype.equivFin (F2Vec k)).symm
  have hcnt : (Finset.univ.filter fun r : Fin (Fintype.card (F2Vec k)) =>
      f2Dot (eF r) u = false).card = cF := by
    have himg : (Finset.univ.filter fun v : F2Vec k => f2Dot v u = false) =
        (Finset.univ.filter fun r : Fin (Fintype.card (F2Vec k)) => f2Dot (eF r) u = false).image eF := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv
        refine ⟨(Fintype.equivFin (F2Vec k)) v, ?_, ?_⟩
        · simpa [eF] using hv
        · exact (Fintype.equivFin (F2Vec k)).symm_apply_apply v
      · rintro ⟨r, hr, rfl⟩
        exact hr
    dsimp only [cF]
    rw [himg, Finset.card_image_of_injective _ eF.injective]
  unfold probEvent finUnifProbDist
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
  have hpos : (0 : ℝ) < (Fintype.card (F2Vec k) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcast : 2 * (cF : ℝ) = (Fintype.card (F2Vec k) : ℝ) := by exact_mod_cast hhalf_nat
  field_simp [ne_of_gt hpos]
  linarith

-- Decode `Fin (2 ^ t)` as `Fin t → Bool` via `Fintype.equivFin`.
private noncomputable def decodeBits {t : Nat} (m : Fin (2 ^ t)) : Fin t → Bool :=
  (Fintype.equivFin (Fin t → Bool)).symm (m.cast (by simp))

-- Encode `Fin t → Bool` into `Fin (2 ^ t)` via `Fintype.equivFin`.
private noncomputable def encodeBits {t : Nat} (b : Fin t → Bool) : Fin (2 ^ t) :=
  ((Fintype.equivFin (Fin t → Bool)) b).cast (by simp)

private theorem decodeBits_encodeBits {t : Nat} (b : Fin t → Bool) :
    decodeBits (encodeBits b) = b := by
  unfold decodeBits encodeBits
  simp

/-- Random-hashing `t`-bit `ProbRepScheme` for equality `eqEval` over `F2Vec k`: each seed
draws `t` uniform random vectors `v₀, ..., v_{t-1} ∈ 𝔽₂^k`, and hypothesis `m` tests agreement
of `⟨v_i, x⟩` against the `t`-bit signature `decodeBits m`. -/
noncomputable def eqRepScheme (k t : Nat) : ProbRepScheme (F2Vec k) (F2Vec k) t :=
  let nVec : Nat := Fintype.card (F2Vec k)
  let Nseed : Nat := Fintype.card (Fin t → Fin nVec)
  let eSeed : (Fin t → Fin nVec) ≃ Fin Nseed := Fintype.equivFin (Fin t → Fin nVec)
  { seeds := Nseed
    hSeeds := Fintype.card_pos
    seedDist := mapProbDist eSeed
      (iidProbDist (Fin nVec) t (finUnifProbDist nVec Fintype.card_pos))
    rep := fun r idx x =>
      let hs := eSeed.symm r
      decide (∀ i : Fin t,
        f2Dot ((Fintype.equivFin (F2Vec k)).symm (hs i)) x = decodeBits idx i) }

/-- **Constant `PRDim(EQ_N) = O(1)` Upper Bound (`eq_hasPRDim_constant`):**
For every input dimension `k` (`N = 2^k`), `t`-bit random `𝔽₂`-inner-product hashing yields
`HasPRDim (@eqEval k) t α β` whenever `(1 / 2) ^ t ≤ α * β`, completely independent of `k`. -/
theorem eq_hasPRDim_constant (k t : Nat) {α β : ℝ} (hα : 0 < α)
    (ht : (1 / 2 : ℝ) ^ t ≤ α * β) :
    HasPRDim (@eqEval k) t α β := by
  classical
  let nVec : Nat := Fintype.card (F2Vec k)
  let eVec : F2Vec k ≃ Fin nVec := Fintype.equivFin (F2Vec k)
  let uVec : ProbDist (Fin nVec) := finUnifProbDist nVec Fintype.card_pos
  let raw : ProbDist (Fin t → Fin nVec) := iidProbDist (Fin nVec) t uVec
  let S := eqRepScheme k t
  refine ⟨S, fun c D => ?_⟩
  let goodSeed : Fin S.seeds → Prop := fun r =>
    ∃ m : Fin (2 ^ t), errProb D (eqEval c) (S.rep r m) ≤ α
  let wit : (Fin t → Fin nVec) → Fin (2 ^ t) := fun hs =>
    encodeBits (fun i => f2Dot (eVec.symm (hs i)) c)
  have hpoint : ∀ x : F2Vec k,
      probEvent raw (fun hs =>
        (decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i)) ≠
          eqEval c x) ≤ (1 / 2 : ℝ) ^ t := by
    intro x
    by_cases hxc : x = c
    · subst hxc
      have hzero : probEvent raw (fun hs =>
          (decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i)) ≠
            eqEval x x) = 0 := by
        unfold probEvent
        refine Finset.sum_eq_zero fun hs _ => ?_
        have heq1 : decodeBits (wit hs) = fun i => f2Dot (eVec.symm (hs i)) x :=
          decodeBits_encodeBits _
        have htrue : decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i) =
            true := by simp [heq1]
        have htr2 : eqEval x x = true := by simp [eqEval]
        simp [htrue, htr2]
      rw [hzero]
      positivity
    · let u : F2Vec k := f2Add x c
      have hu : u ≠ f2Zero k := by
        intro hz
        apply hxc
        funext j
        have hj := congrFun hz j
        dsimp only [u, f2Add, f2Zero] at hj
        cases hxj : x j <;> cases hcj : c j <;> simp_all
      have hsub := iid_hasAllSubsetProdBound uVec (n := t)
        (fun _ r => f2Dot (eVec.symm r) u = false) (by norm_num)
        (fun _ => le_of_eq (f2Dot_uniform_half u hu)) Finset.univ
      have hcoll : probEvent raw (fun hs =>
          (decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i)) ≠
            eqEval c x) ≤
          expect raw (subsetProd (fun i hs => decide (f2Dot (eVec.symm (hs i)) u = false)) Finset.univ) := by
        have hle_ev : probEvent raw (fun hs =>
            (decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i)) ≠
              eqEval c x) ≤
            probEvent raw (fun hs => ∀ i : Fin t, f2Dot (eVec.symm (hs i)) u = false) := by
          refine probEvent_mono raw fun hs hhs => ?_
          have hfalse : eqEval c x = false := by
            unfold eqEval
            simp [Ne.symm hxc]
          rw [hfalse] at hhs
          have htrue : decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i) =
              true := by
            by_cases hc : ∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i
            · exact decide_eq_true hc
            · exfalso; simp [hc] at hhs
          have hall := of_decide_eq_true htrue
          intro i
          have hi := hall i
          have hdec : decodeBits (wit hs) i = f2Dot (eVec.symm (hs i)) c := by
            rw [decodeBits_encodeBits]
          rw [hdec] at hi
          dsimp only [u]
          rw [f2Dot_add_right, hi]
          cases f2Dot (eVec.symm (hs i)) c <;> rfl
        have heq_sub : probEvent raw (fun hs => ∀ i : Fin t, f2Dot (eVec.symm (hs i)) u = false) =
            expect raw (subsetProd (fun i hs => decide (f2Dot (eVec.symm (hs i)) u = false)) Finset.univ) := by
          unfold probEvent expect subsetProd boolInd
          refine Finset.sum_congr rfl fun hs _ => ?_
          by_cases hall : ∀ i : Fin t, f2Dot (eVec.symm (hs i)) u = false
          · have hprod : (∏ i ∈ (Finset.univ : Finset (Fin t)),
                if decide (f2Dot (eVec.symm (hs i)) u = false) = true then (1 : ℝ) else 0) = 1 :=
              Finset.prod_eq_one fun i _ => by simp [hall i]
            simp [hall]
          · have hex : ∃ i : Fin t, f2Dot (eVec.symm (hs i)) u ≠ false := by
              by_contra hno
              exact hall fun i => by by_contra hne; exact hno ⟨i, hne⟩
            rcases hex with ⟨i0, hi0⟩
            simp only [hall, ↓reduceIte, zero_eq_mul]
            right
            exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
        rw [← heq_sub]
        exact hle_ev
      have hpow : expect raw
          (subsetProd (fun i hs => decide (f2Dot (eVec.symm (hs i)) u = false)) Finset.univ) ≤
          (1 / 2 : ℝ) ^ t := by
        simpa [raw, Finset.card_fin] using hsub
      exact le_trans hcoll hpow
  let Nseed : Nat := Fintype.card (Fin t → Fin nVec)
  let eSeed : (Fin t → Fin nVec) ≃ Fin Nseed := Fintype.equivFin (Fin t → Fin nVec)
  have hAvg : expect S.seedDist (fun r => errProb D (eqEval c) (S.rep r (wit (eSeed.symm r)))) ≤
      (1 / 2 : ℝ) ^ t := by
    have hmap : expect S.seedDist (fun r => errProb D (eqEval c) (S.rep r (wit (eSeed.symm r)))) =
        expect raw (fun hs => errProb D (eqEval c) (fun x =>
          decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i))) := by
      unfold S eqRepScheme
      dsimp only
      rw [expect_mapProbDist]
      unfold expect
      refine Finset.sum_congr rfl fun hs _ => ?_
      congr 1
      unfold errProb probEvent
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [nVec, eVec, eSeed]
      simp
    rw [hmap]
    unfold expect
    calc
      (∑ hs : Fin t → Fin nVec, raw.p hs * errProb D (eqEval c) (fun x =>
          decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i)))
          = ∑ hs : Fin t → Fin nVec, raw.p hs * ∑ x : F2Vec k, D.p x *
              (if eqEval c x ≠ decide (∀ i : Fin t,
                  f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i) then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun hs _ => ?_
            unfold errProb probEvent
            congr 1
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      _ = ∑ x : F2Vec k, D.p x * ∑ hs : Fin t → Fin nVec, raw.p hs *
            (if decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i) ≠
                eqEval c x then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            refine Finset.sum_congr rfl fun hs _ => ?_
            by_cases hneq : eqEval c x ≠
                decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i)
            · have hneq' : decide (∀ i : Fin t,
                  f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i) ≠ eqEval c x := hneq.symm
              simp [hneq, hneq', mul_comm]
            · have hneq' : ¬ (decide (∀ i : Fin t,
                  f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i) ≠ eqEval c x) :=
                fun h => hneq h.symm
              simp [hneq, hneq']
      _ ≤ ∑ x : F2Vec k, D.p x * (1 / 2 : ℝ) ^ t := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hx := hpoint x
            unfold probEvent at hx
            have hsum_eq : (∑ hs : Fin t → Fin nVec, raw.p hs *
                (if decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i) ≠
                    eqEval c x then (1 : ℝ) else 0)) =
                ∑ hs : Fin t → Fin nVec,
                  if decide (∀ i : Fin t, f2Dot (eVec.symm (hs i)) x = decodeBits (wit hs) i) ≠
                      eqEval c x then raw.p hs else 0 := by
              refine Finset.sum_congr rfl fun hs _ => by split_ifs <;> ring
            rw [hsum_eq]
            exact mul_le_mul_of_nonneg_left hx (D.nonneg x)
      _ = (1 / 2 : ℝ) ^ t := by rw [← Finset.sum_mul, D.sum_one, one_mul]
  have hMarkov : α * probEvent S.seedDist (fun r => ¬ goodSeed r) ≤ α * β := by
    have hle : α * probEvent S.seedDist (fun r => ¬ goodSeed r) ≤
        expect S.seedDist (fun r => errProb D (eqEval c) (S.rep r (wit (eSeed.symm r)))) := by
      unfold probEvent expect
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hg : goodSeed r
      · simp only [hg, not_true_eq_false, ↓reduceIte, mul_zero]
        exact mul_nonneg (S.seedDist.nonneg r) (errProb_nonneg D _ _)
      · have hgt : α < errProb D (eqEval c) (S.rep r (wit (eSeed.symm r))) := by
          by_contra hle_r
          exact hg ⟨wit (eSeed.symm r), le_of_not_gt hle_r⟩
        simp only [hg, not_false_eq_true, ↓reduceIte]
        rw [mul_comm α (S.seedDist.p r)]
        exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (S.seedDist.nonneg r)
    exact le_trans hle (le_trans hAvg ht)
  have hbad : probEvent S.seedDist (fun r => ¬ goodSeed r) ≤ β := by nlinarith [hα]
  have hnot := probEvent_not S.seedDist goodSeed
  change probEvent S.seedDist goodSeed ≥ 1 - β
  linarith

/-- Concrete constant-bit `PRDim(EQ_{2^k}) ≤ 4` for all `k` (`(1/2)^4 = (1/4)*(1/4)`). -/
theorem eq_hasPRDim_four (k : Nat) : HasPRDim (@eqEval k) 4 (1 / 4) (1 / 4) :=
  eq_hasPRDim_constant k 4 (by norm_num) (by norm_num)

/-- Constant `6`-bit `PRDim(EQ_{2^k}) ≤ 6` (`(1/2)^6 = (1/16)*(1/4)`), feeding `≤ 5/16 < 1/3`
one-way public-coin communication `eq_oneWayPubComm_six`. -/
theorem eq_hasPRDim_six (k : Nat) : HasPRDim (@eqEval k) 6 (1 / 16) (1 / 4) :=
  eq_hasPRDim_constant k 6 (by norm_num) (by norm_num)

/-- Every equality function `eqEval` on `2^k` strings admits a `6`-bit public-coin one-way
protocol with worst-case error at most `5 / 16 < 1 / 3` (independent of `k`). -/
theorem eq_oneWayPubComm_six (k : Nat) :
    HasRandOneWayCost (conceptEvalPromise (@eqEval k)) 6 (5 / 16) := by
  have h := prdim_to_oneWayPubComm (@eqEval k) (d := 6) (α := 1 / 16) (β := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (eq_hasPRDim_six k) (δ := 1 / 64) (by norm_num)
  norm_num at h
  exact h

/-- **Deterministic One-Way Lower Bound (`D^{→}(EQ_{2^k}) ≥ k`):**
Every exact deterministic one-way protocol computing `eqEval` on `F2Vec k` requires `k ≤ d`. -/
theorem eq_oneWayDet_lower_bound {k d : Nat} (P : OneWayDetProtocol (F2Vec k) (F2Vec k) d)
    (hCorrect : ∀ c x : F2Vec k, P.bob (P.alice c) x = eqEval c x) :
    k ≤ d := by
  have hinj : Function.Injective P.alice := by
    intro c₁ c₂ heq
    have h1 := hCorrect c₁ c₁
    have h2 := hCorrect c₂ c₁
    rw [← heq, h1] at h2
    have htrue : eqEval c₁ c₁ = true := by simp [eqEval]
    rw [htrue] at h2
    exact (of_decide_eq_true h2.symm).symm
  have hcard := Fintype.card_le_of_injective P.alice hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

/-- **Uniform Deterministic Representation Lower Bound (`DRDim_uniform(EQ_{2^k}) ≥ k`):**
Every uniform deterministic representation of `eqEval` with error `α < 1` requires `k ≤ d`. -/
theorem eq_detUniformRep_lower_bound {k d : Nat} {α : ℝ} (hα : α < 1)
    (hRep : HasDetUniformRep (@eqEval k) d α) :
    k ≤ d := by
  rcases hRep with ⟨H, hH⟩
  have hWit : ∀ c : F2Vec k, ∃ m : Fin (2 ^ d), H m = eqEval c := fun c => by
    rcases hH c with ⟨m, hm⟩
    refine ⟨m, funext fun x => ?_⟩
    have hx := hm (diracProbDist x)
    rw [errProb_dirac] at hx
    by_cases hEq : H m x = eqEval c x
    · exact hEq
    · exfalso
      simp only [hEq, ↓reduceIte] at hx
      linarith
  choose pick hpick using hWit
  have hinj : Function.Injective pick := by
    intro c₁ c₂ heq
    have h1 := congrFun (hpick c₁) c₁
    have h2 := congrFun (hpick c₂) c₁
    rw [heq] at h1
    rw [h1] at h2
    simp only [eqEval] at h2
    simp at h2
    exact h2.symm
  have hcard := Fintype.card_le_of_injective pick hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

/-- **Distributional Deterministic Representation Lower Bound (`eq_detDistRep_lower_bound`):**
Even allowing `m` to vary with the input distribution `D` (zero random seeds), any deterministic
pool `H : Fin M → (F2Vec k → Bool)` achieving `errProb ≤ α < 1/2` must satisfy `k ≤ M`
(`|H| ≥ log₂ N`, via two-point uniform separation witnesses `1/2 δ_c + 1/2 δ_{c'}`). -/
theorem eq_detDistRep_lower_bound {k M : Nat} {α : ℝ} (hα : α < 1 / 2)
    (hRep : HasDetDistRep (@eqEval k) M α) :
    k ≤ M := by
  classical
  rcases hRep with ⟨H, hH⟩
  let sig : F2Vec k → (Fin M → Bool) := fun c m => H m c
  have hinj : Function.Injective sig := by
    intro c₁ c₂ heq
    by_contra hne
    let D : ProbDist (F2Vec k) :=
      { p := fun x => if x = c₁ then (1 / 2 : ℝ) else if x = c₂ then (1 / 2 : ℝ) else 0
        nonneg := fun x => by split_ifs <;> norm_num
        sum_one := by
          have h1 : (∑ x : F2Vec k,
              (if x = c₁ then (1 / 2 : ℝ) else if x = c₂ then (1 / 2 : ℝ) else 0)) =
              (∑ x : F2Vec k, if x = c₁ then (1 / 2 : ℝ) else 0) +
              (∑ x : F2Vec k, if x = c₂ then (1 / 2 : ℝ) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases h1 : x = c₁
            · subst h1; simp [hne]
            · simp [h1]
          rw [h1]
          simp
          norm_num }
    rcases hH c₁ D with ⟨m, hm⟩
    have hm1 : H m c₁ = eqEval c₁ c₁ := by
      by_contra hbad
      have hge : (1 / 2 : ℝ) ≤ errProb D (eqEval c₁) (H m) := by
        rw [errProb_eq_sum]
        calc
          (1 / 2 : ℝ) = D.p c₁ * (if H m c₁ = eqEval c₁ c₁ then (0 : ℝ) else 1) := by
                dsimp only [D]; simp [hbad]
          _ ≤ ∑ x : F2Vec k, D.p x * (if H m x = eqEval c₁ x then (0 : ℝ) else 1) :=
                Finset.single_le_sum (f := fun x : F2Vec k =>
                    D.p x * (if H m x = eqEval c₁ x then (0 : ℝ) else 1))
                  (fun x _ => mul_nonneg (D.nonneg x) (by split_ifs <;> norm_num))
                  (Finset.mem_univ c₁)
      linarith
    have hm2 : H m c₂ = eqEval c₁ c₂ := by
      by_contra hbad
      have hge : (1 / 2 : ℝ) ≤ errProb D (eqEval c₁) (H m) := by
        rw [errProb_eq_sum]
        calc
          (1 / 2 : ℝ) = D.p c₂ * (if H m c₂ = eqEval c₁ c₂ then (0 : ℝ) else 1) := by
                dsimp only [D]; simp [Ne.symm hne, hbad]
          _ ≤ ∑ x : F2Vec k, D.p x * (if H m x = eqEval c₁ x then (0 : ℝ) else 1) :=
                Finset.single_le_sum (f := fun x : F2Vec k =>
                    D.p x * (if H m x = eqEval c₁ x then (0 : ℝ) else 1))
                  (fun x _ => mul_nonneg (D.nonneg x) (by split_ifs <;> norm_num))
                  (Finset.mem_univ c₂)
      linarith
    have hsig : sig c₁ m = sig c₂ m := congrFun heq m
    dsimp only [sig] at hsig
    rw [hm1, hm2] at hsig
    simp [eqEval, hne] at hsig
  have hcard := Fintype.card_le_of_injective sig hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

/-- **Asymptotic Exponential Separation `PRDim(EQ_N) = O(1)` vs. `DRDim(EQ_N) = Θ(log N)`:**
For every `k : Nat` (`N = 2^k`), `HasPRDim (@eqEval k) 4 (1/4) (1/4)` (and `6` bits for `< 1/3`
one-way public-coin protocol), whereas deterministic `OneWayDetProtocol` and `HasDetUniformRep`
require `d ≥ k = log₂ N`, and even distributional `HasDetDistRep` (`α < 1/2`) requires `M ≥ k`. -/
theorem eq_repdim_exponential_separation (k : Nat) :
    HasPRDim (@eqEval k) 4 (1 / 4) (1 / 4) ∧
    HasRandOneWayCost (conceptEvalPromise (@eqEval k)) 6 (5 / 16) ∧
    (∀ d (P : OneWayDetProtocol (F2Vec k) (F2Vec k) d),
      (∀ c x, P.bob (P.alice c) x = eqEval c x) → k ≤ d) ∧
    (∀ d {α : ℝ}, α < 1 → HasDetUniformRep (@eqEval k) d α → k ≤ d) ∧
    (∀ M {α : ℝ}, α < 1 / 2 → HasDetDistRep (@eqEval k) M α → k ≤ M) :=
  ⟨eq_hasPRDim_four k, eq_oneWayPubComm_six k,
   fun _ P h => eq_oneWayDet_lower_bound P h,
   fun _ _ hα h => eq_detUniformRep_lower_bound hα h,
   fun _ _ hα h => eq_detDistRep_lower_bound hα h⟩

-- Recursive `𝔽₂` inner product on low `k` bits of two natural numbers.
private def natF2Dot (a b : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => xor ((a % 2 == 1) && (b % 2 == 1)) (natF2Dot (a / 2) (b / 2) k)

/-- Concrete `decide` finite witness (`k = 3`, `N = 8`): every nonzero `u : Fin 8` agrees in
`𝔽₂`-inner product with `0` on strictly `4` out of `8` vectors `v : Fin 8` (probability `1/2`,
so `2` independent hashes err with probability `1/4`, `4` hashes err with probability `1/16`). -/
theorem eq_witness_k3_hash_balance :
    ∀ u : Fin 8, u ≠ 0 →
      ((List.finRange 8).filter fun v : Fin 8 => !natF2Dot v.val u.val 3).length = 4 := by
  decide

/-- Concrete `decide` finite witness (`k = 4`, `N = 16`): `8`-bucket deterministic representations
or `3`-bit (`8`-message) deterministic one-way protocols cannot separate `16` equality targets
(`2^3 = 8 < 16 = 2^4`), while all `15` nonzero `4`-bit differences collide on exactly `8/16 = 1/2`
of inner-product hashes. -/
theorem eq_witness_k4_det_separation :
    (¬ (16 ≤ 2 ^ 3)) ∧
    (∀ f : Fin 16 → Fin 8, ∃ c₁ c₂ : Fin 16, c₁ ≠ c₂ ∧ f c₁ = f c₂) ∧
    (∀ u : Fin 16, u ≠ 0 →
      ((List.finRange 16).filter fun v : Fin 16 => !natF2Dot v.val u.val 4).length = 8) := by
  refine ⟨by decide, ?_, by decide⟩
  intro f
  by_contra hno
  push Not at hno
  have hinj : Function.Injective f := fun a b hab => by
    by_contra hne
    exact hno a b hne hab
  have hcard := Fintype.card_le_of_injective f hinj
  simp at hcard

end EqSeparationAndWitnesses

end PNP.FeldmanXiaoOneWayRepDimCore

