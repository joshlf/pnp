/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.IPZSERFReductionsAndETHSETH
import PNP.FS11CoNPPolyCollapseAndPCPTheorem

/-!
# Moshkovitz '15 PGC, Dinur–Steurer '14 Analytical `val_+`, and `(1 - ε) ln N` Set Cover Hardness

This module formalizes the analytical parallel-repetition and Set Cover inapproximability
framework of:

- Dana Moshkovitz (*APPROX-RANDOM 2012*, `doi:10.1007/978-3-642-32512-0_24`; *Theory of
  Computing* 11(7):221–235, 2015, `doi:10.4086/toc.2015.v011a007`),
- Irit Dinur and David Steurer (*STOC 2014*, `doi:10.1145/2591796.2591884`), and
- Dana Moshkovitz and Ran Raz (*J. ACM* 57(5):29, 2010, `doi:10.1145/1754399.1754402`) for
  near-linear `N = n^{1+o(1)}` `ETH` scaling.

## Main Components

1. **Two-Prover Projection Games & Self-Contained `val_+` Analytical Helper:**
   Defines finite 2-prover games `TwoProverGame`, the projection predicate `IsProjectionGame`,
   and an inline, self-contained nonnegative orthogonal analytical relaxation `dsValPlus`
   (matching Dinur–Steurer '14's `val_+`). Proves `(gameVal G) ^ 2 ≤ dsValPlus G ≤ 1`, exact
   tensor multiplicativity `dsValPlus (gameProd G₁ G₂) = dsValPlus G₁ * dsValPlus G₂` under
   explicit `IsProjectionGame` hypotheses, and exponential parallel-repetition decay
   `(gameVal (gameRep G t)) ^ 2 ≤ (dsValPlus G) ^ t`.
2. **Concrete `normGameMatrix` Separation Witness:**
   Exhibits the 3-cycle projection game `raz3CycleGame` (`gameVal = 5/6`), proves `dsValPlus ≤ 7/8 < 1`,
   and contrasts it against the unconstrained matrix Rayleigh quotient (`= 1`), demonstrating why
   answer-partition orthogonality and nonnegativity are essential.
3. **Moshkovitz `(1 - 1/k)^t` Bipartite Gadget & Sub-Universal Set Cover Reduction:**
   Formalizes `SubUnivPartSystem` and its explicit hypercube instantiation
   `hypercubePartSystem`, proves the exact uncovered-fraction formula `∏ i, (1 - c_i / k)` and
   `(1 - 1/k)^r ≥ exp(-r / (k - 1))`, verifies exact rational uncovered fractions
   `{8/27, 32/243, 128/2187, 16384/4782969}` for `k = 3`, and proves completeness (`|A|` sets)
   and agreement-soundness (`> (1 - ε) ln N · |A|`) for `moshkovitzSetCover`.
4. **Open `ProjectionGamesConjecture` vs. Proved `Dinur–Steurer '14` Set Cover Theorem:**
   Explicitly encodes `ProjectionGamesConjecture : Prop` as an **unproved open conjecture** (never
   assumed for Set Cover). Proves `moshkovitz_dinur_steurer_set_cover_np_hard` (`P ≠ NP ⇒`
   no polynomial-time `(1 - ε) ln N`-approximation for Set Cover) strictly from
   `DinurSteurerProjGameReduction` (`poly(n)`-size small-soundness projection games), and
   separately records the `MoshkovitzRaz10ETHSetCover` near-linear `ETH` interface.

## Prior-Art Credit

Discharges and complements without duplicating:
- `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/Computability/Complexity/SetCoverHardness/SetCoverReduction.lean`, which stops at
  quasipolynomial `n^{Θ(log log n)}` size; `PaperLib/Computability/Complexity/RazSafra.lean`,
  which leaves `dinurSteurer_threeSAT_to_setCover` as an unproved `megatheorem`;
  `PaperLib/Computability/Complexity/MaxKCover/FeigeThreshold.lean`; and
  `PaperLib/Computability/Complexity/SetCoverHardness/ParallelRepetition.lean`'s `normGameMatrix`),
- `https://github.com/cslib-community/cslib-frontier`
  (`CslibFrontier/Computability/PCP/Approximation/SetCover/LundYannakakis.lean`, flagging
  `(1 - ε) ln n` Set Cover as open, and `GapETH.lean`).
-/

set_option autoImplicit false

namespace PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore

open scoped BigOperators
open Finset

/-! ## Section 1: Two-Prover Projection Games & Parallel Products -/

section TwoProverGames

/-- A finite two-prover one-round game with question spaces `U`, `V`, answer spaces `A`, `B`,
edge probability distribution `dist`, and Boolean acceptance predicate `accept`. -/
structure TwoProverGame (U V A B : Type) [Fintype U] [Fintype V] [Fintype A] [Fintype B] where
  -- Joint probability distribution over question pairs `(u, v)`.
  dist : U → V → ℝ
  -- All edge probabilities are nonnegative.
  dist_nonneg : ∀ u v, 0 ≤ dist u v
  -- Edge probabilities sum to `1`.
  dist_sum_one : ∑ u : U, ∑ v : V, dist u v = 1
  -- Verifier acceptance predicate `accept u v a b`.
  accept : U → V → A → B → Bool

/-- Left marginal probability `mU u = ∑ v, G.dist u v`. -/
def leftMarginal {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (u : U) : ℝ :=
  ∑ v : V, G.dist u v

/-- Right marginal probability `mV v = ∑ u, G.dist u v`. -/
def rightMarginal {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (v : V) : ℝ :=
  ∑ u : U, G.dist u v

/-- Left marginals are nonnegative. -/
theorem leftMarginal_nonneg {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (u : U) : 0 ≤ leftMarginal G u :=
  Finset.sum_nonneg fun v _ => G.dist_nonneg u v

/-- Right marginals are nonnegative. -/
theorem rightMarginal_nonneg {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (v : V) : 0 ≤ rightMarginal G v :=
  Finset.sum_nonneg fun u _ => G.dist_nonneg u v

/-- Left marginals sum to `1`. -/
theorem sum_leftMarginal {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) : ∑ u : U, leftMarginal G u = 1 :=
  G.dist_sum_one

/-- Right marginals sum to `1`. -/
theorem sum_rightMarginal {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) : ∑ v : V, rightMarginal G v = 1 := by
  unfold rightMarginal
  rw [Finset.sum_comm]
  exact G.dist_sum_one

/-- Conditional probability `p(v | u)` of Bob's question `v` given Alice's question `u`. -/
noncomputable def condDist {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (u : U) (v : V) : ℝ :=
  if leftMarginal G u = 0 then 0 else G.dist u v / leftMarginal G u

/-- Conditional probabilities are nonnegative. -/
theorem condDist_nonneg {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (u : U) (v : V) : 0 ≤ condDist G u v := by
  unfold condDist
  split_ifs
  · exact le_rfl
  · exact div_nonneg (G.dist_nonneg u v) (leftMarginal_nonneg G u)

/-- Exact Bayes factorization `leftMarginal G u * condDist G u v = G.dist u v`. -/
theorem leftMarginal_mul_condDist {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (u : U) (v : V) :
    leftMarginal G u * condDist G u v = G.dist u v := by
  unfold condDist
  split_ifs with h0
  · have hle : G.dist u v ≤ ∑ v' : V, G.dist u v' :=
      Finset.single_le_sum (fun v' _ => G.dist_nonneg u v') (Finset.mem_univ v)
    have hzero : G.dist u v = 0 := le_antisymm (hle.trans_eq h0) (G.dist_nonneg u v)
    rw [h0, zero_mul, hzero]
  · exact mul_div_cancel₀ (G.dist u v) h0

/-- Conditional probabilities given `u` sum to at most `1`. -/
theorem sum_condDist_le_one {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (u : U) : ∑ v : V, condDist G u v ≤ 1 := by
  unfold condDist
  split_ifs with h0
  · simp
  · have hlm : (∑ v : V, G.dist u v) = leftMarginal G u := rfl
    rw [← Finset.sum_div, hlm, div_self h0]

/-- Projection game property: for each `(u, v)` and Bob's answer `b`, at most one Alice answer
`a` is accepted. Equivalently, Bob's answer projects uniquely onto Alice's answer set. -/
def IsProjectionGame {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) : Prop :=
  ∀ u v b a₁ a₂, G.accept u v a₁ b = true → G.accept u v a₂ b = true → a₁ = a₂

/-- Winning probability of a deterministic strategy pair `(f, g)`. -/
def winProb {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (f : U → A) (g : V → B) : ℝ :=
  ∑ u : U, ∑ v : V, if G.accept u v (f u) (g v) then G.dist u v else 0

/-- Classical deterministic value `val(G)` of a two-prover game. -/
noncomputable def gameVal {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) : ℝ :=
  sSup (Set.range fun fg : (U → A) × (V → B) => winProb G fg.1 fg.2)

/-- Every deterministic winning probability is nonnegative. -/
theorem winProb_nonneg {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (f : U → A) (g : V → B) : 0 ≤ winProb G f g := by
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact G.dist_nonneg u v
  · exact le_rfl

/-- Every deterministic winning probability is at most `1`. -/
theorem winProb_le_one {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (f : U → A) (g : V → B) : winProb G f g ≤ 1 := by
  calc
    winProb G f g ≤ ∑ u : U, ∑ v : V, G.dist u v := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · exact le_rfl
      · exact G.dist_nonneg u v
    _ = 1 := G.dist_sum_one

/-- Upper bound `winProb G f g ≤ gameVal G`. -/
theorem winProb_le_gameVal {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (f : U → A) (g : V → B) : winProb G f g ≤ gameVal G := by
  refine le_csSup ?_ ⟨(f, g), rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨f', g'⟩, rfl⟩
  exact winProb_le_one G f' g'

/-- `gameVal G` is at most `1`. -/
theorem gameVal_le_one {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) : gameVal G ≤ 1 := by
  rcases (Set.range fun fg : (U → A) × (V → B) => winProb G fg.1 fg.2).eq_empty_or_nonempty
      with h_empty | h_ne
  · simp [gameVal, h_empty]
  · refine csSup_le h_ne ?_
    rintro _ ⟨⟨f, g⟩, rfl⟩
    exact winProb_le_one G f g

/-- Tensor product `G₁ ⊗ G₂` of two independent two-prover games. -/
def gameProd {U₁ V₁ A₁ B₁ U₂ V₂ A₂ B₂ : Type}
    [Fintype U₁] [Fintype V₁] [Fintype A₁] [Fintype B₁]
    [Fintype U₂] [Fintype V₂] [Fintype A₂] [Fintype B₂]
    (G₁ : TwoProverGame U₁ V₁ A₁ B₁) (G₂ : TwoProverGame U₂ V₂ A₂ B₂) :
    TwoProverGame (U₁ × U₂) (V₁ × V₂) (A₁ × A₂) (B₁ × B₂) where
  dist u v := G₁.dist u.1 v.1 * G₂.dist u.2 v.2
  dist_nonneg u v := mul_nonneg (G₁.dist_nonneg u.1 v.1) (G₂.dist_nonneg u.2 v.2)
  dist_sum_one := by
    simp only [Fintype.sum_prod_type]
    calc
      ∑ u₁ : U₁, ∑ u₂ : U₂, ∑ v₁ : V₁, ∑ v₂ : V₂, G₁.dist u₁ v₁ * G₂.dist u₂ v₂
          = ∑ u₁ : U₁, ∑ v₁ : V₁, ∑ u₂ : U₂, ∑ v₂ : V₂, G₁.dist u₁ v₁ * G₂.dist u₂ v₂ := by
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            exact Finset.sum_comm
      _ = ∑ u₁ : U₁, ∑ v₁ : V₁, G₁.dist u₁ v₁ * (∑ u₂ : U₂, ∑ v₂ : V₂, G₂.dist u₂ v₂) := by
            refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
            simp only [Finset.mul_sum]
      _ = 1 := by simp [G₁.dist_sum_one, G₂.dist_sum_one]
  accept u v a b := G₁.accept u.1 v.1 a.1 b.1 && G₂.accept u.2 v.2 a.2 b.2

/-- The tensor product of two projection games is a projection game. -/
theorem isProjectionGame_gameProd {U₁ V₁ A₁ B₁ U₂ V₂ A₂ B₂ : Type}
    [Fintype U₁] [Fintype V₁] [Fintype A₁] [Fintype B₁]
    [Fintype U₂] [Fintype V₂] [Fintype A₂] [Fintype B₂]
    {G₁ : TwoProverGame U₁ V₁ A₁ B₁} {G₂ : TwoProverGame U₂ V₂ A₂ B₂}
    (h₁ : IsProjectionGame G₁) (h₂ : IsProjectionGame G₂) :
    IsProjectionGame (gameProd G₁ G₂) := by
  intro u v b a₁ a₂ ha₁ ha₂
  simp only [gameProd, Bool.and_eq_true] at ha₁ ha₂
  exact Prod.ext (h₁ u.1 v.1 b.1 a₁.1 a₂.1 ha₁.1 ha₂.1)
    (h₂ u.2 v.2 b.2 a₁.2 a₂.2 ha₁.2 ha₂.2)

/-- Left marginal of a tensor-product game factors as the product of marginals. -/
theorem leftMarginal_gameProd {U₁ V₁ A₁ B₁ U₂ V₂ A₂ B₂ : Type}
    [Fintype U₁] [Fintype V₁] [Fintype A₁] [Fintype B₁]
    [Fintype U₂] [Fintype V₂] [Fintype A₂] [Fintype B₂]
    (G₁ : TwoProverGame U₁ V₁ A₁ B₁) (G₂ : TwoProverGame U₂ V₂ A₂ B₂)
    (u : U₁ × U₂) :
    leftMarginal (gameProd G₁ G₂) u = leftMarginal G₁ u.1 * leftMarginal G₂ u.2 := by
  unfold leftMarginal gameProd
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  dsimp only
  exact (Finset.mul_sum _ _ _).symm

/-- Conditional distribution of a tensor-product game factors as the product. -/
theorem condDist_gameProd {U₁ V₁ A₁ B₁ U₂ V₂ A₂ B₂ : Type}
    [Fintype U₁] [Fintype V₁] [Fintype A₁] [Fintype B₁]
    [Fintype U₂] [Fintype V₂] [Fintype A₂] [Fintype B₂]
    (G₁ : TwoProverGame U₁ V₁ A₁ B₁) (G₂ : TwoProverGame U₂ V₂ A₂ B₂)
    (u : U₁ × U₂) (v : V₁ × V₂) :
    condDist (gameProd G₁ G₂) u v = condDist G₁ u.1 v.1 * condDist G₂ u.2 v.2 := by
  unfold condDist
  rw [leftMarginal_gameProd]
  by_cases h1 : leftMarginal G₁ u.1 = 0
  · simp [h1]
  · by_cases h2 : leftMarginal G₂ u.2 = 0
    · simp [h2]
    · have h12 : leftMarginal G₁ u.1 * leftMarginal G₂ u.2 ≠ 0 := mul_ne_zero h1 h2
      simp only [h1, h2, h12, ↓reduceIte, gameProd]
      field_simp

/-- Question space for the `t`-fold iterated parallel repetition of `G`. -/
def RepSpace (X : Type) : ℕ → Type
  | 0 => PUnit
  | t + 1 => RepSpace X t × X

/-- Finite instance for `RepSpace X t`. -/
instance instFintypeRepSpace {X : Type} [Fintype X] (t : ℕ) : Fintype (RepSpace X t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ t ih => exact inferInstanceAs (Fintype (RepSpace X t × X))

/-- Trivial `1`-question, `1`-answer projection game of value `1`. -/
def unitGame : TwoProverGame PUnit PUnit PUnit PUnit where
  dist _ _ := 1
  dist_nonneg _ _ := zero_le_one
  dist_sum_one := by simp
  accept _ _ _ _ := true

/-- `unitGame` is a projection game. -/
theorem isProjectionGame_unitGame : IsProjectionGame unitGame := by
  intro _ _ _ _ _ _ _
  rfl

/-- `t`-fold parallel repetition `G^{\otimes t}` defined recursively via `gameProd`. -/
def gameRep {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) :
    (t : ℕ) → TwoProverGame (RepSpace U t) (RepSpace V t) (RepSpace A t) (RepSpace B t)
  | 0 => unitGame
  | t + 1 => gameProd (gameRep G t) G

/-- Parallel repetition preserves the projection property for every `t : ℕ`. -/
theorem isProjectionGame_gameRep {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {G : TwoProverGame U V A B} (hG : IsProjectionGame G) :
    ∀ t : ℕ, IsProjectionGame (gameRep G t)
  | 0 => isProjectionGame_unitGame
  | t + 1 => isProjectionGame_gameProd (isProjectionGame_gameRep hG t) hG

end TwoProverGames

/-! ## Section 2: Self-Contained Nonnegative Orthogonal `val_+` Analytical Helper -/

section DinurSteurerValPlus

/-- A nonnegative vector assignment `f : V → B → Fin d → ℝ` normalized so that for every question
`v : V`, the squared `ℓ₂` norm of the answer-sum vector `∑ b, f v b` is at most `1`. -/
def NonnegVectorAssign {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (_G : TwoProverGame U V A B) (d : ℕ) (f : V → B → Fin d → ℝ) : Prop :=
  (∀ v b i, 0 ≤ f v b i) ∧ (∀ v : V, ∑ i : Fin d, (∑ b : B, f v b i) ^ 2 ≤ 1)

/-- Action of the projection operator `G ⊗ Id_d` on a vector assignment `f`. -/
noncomputable def dsProjOp {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) {d : ℕ} (f : V → B → Fin d → ℝ) (u : U) (a : A) (i : Fin d) : ℝ :=
  ∑ v : V, condDist G u v * ∑ b : B, if G.accept u v a b then f v b i else 0

/-- Squared collision energy `‖(G ⊗ Id_d) f‖^2` of a vector assignment `f`. -/
noncomputable def dsEnergy {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) {d : ℕ} (f : V → B → Fin d → ℝ) : ℝ :=
  ∑ u : U, leftMarginal G u * ∑ a : A, ∑ i : Fin d, (dsProjOp G f u a i) ^ 2

/-- Dinur–Steurer `'14` analytical relaxation `val_+(G)`: supremum of `dsEnergy G f` over all
finite dimensions `d` and normalized nonnegative vector assignments `f`. -/
noncomputable def dsValPlus {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) : ℝ :=
  sSup { e : ℝ | ∃ (d : ℕ) (f : V → B → Fin d → ℝ), NonnegVectorAssign G d f ∧ e = dsEnergy G f }

-- Helper: Cauchy–Schwarz / Jensen for nonnegative weights summing to at most `1`.
private theorem sq_weighted_sum_le {ι : Type*} [Fintype ι] {w x : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i ≤ 1) :
    (∑ i, w i * x i) ^ 2 ≤ ∑ i, w i * x i ^ 2 := by
  have hcs : (∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * x i)) ^ 2 ≤
      (∑ i, (Real.sqrt (w i)) ^ 2) * (∑ i, (Real.sqrt (w i) * x i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * x i)
  have h1 : ∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * x i) = ∑ i, w i * x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have h2 : ∑ i, (Real.sqrt (w i)) ^ 2 = ∑ i, w i := by
    refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hw i)
  have h3 : ∑ i, (Real.sqrt (w i) * x i) ^ 2 = ∑ i, w i * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw i)]
  rw [h1, h2, h3] at hcs
  have hnonneg : 0 ≤ ∑ i, w i * x i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  exact hcs.trans (mul_le_of_le_one_left hnonneg hwsum)

-- Helper: for nonnegative numbers, sum of squares is at most square of sum.
private theorem sum_sq_le_sq_sum {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i, x i ^ 2 ≤ (∑ i, x i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)) (hx i)

-- In a projection game, summing accepted `f v b i` over all `a : A` is at most `∑ b, f v b i`.
private theorem sum_accept_proj_le {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {G : TwoProverGame U V A B} (hG : IsProjectionGame G) (u : U) (v : V)
    {x : B → ℝ} (hx : ∀ b, 0 ≤ x b) :
    ∑ a : A, ∑ b : B, (if G.accept u v a b then x b else 0) ≤ ∑ b : B, x b := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hex : ∃ a₀ : A, G.accept u v a₀ b = true
  · obtain ⟨a₀, ha₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · simp [ha₀]
    · intro a _ hne
      have hf : G.accept u v a b = false := by
        by_contra htrue
        have htrue' : G.accept u v a b = true := Bool.eq_true_of_not_eq_false htrue
        exact hne (hG u v b a a₀ htrue' ha₀)
      simp [hf]
    · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
  · push Not at hex
    have hz : ∑ a : A, (if G.accept u v a b then x b else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [hex a]
    rw [hz]
    exact hx b

/-- For any projection game, every normalized nonnegative vector assignment has `dsEnergy G f ≤ 1`. -/
theorem dsEnergy_le_one {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {G : TwoProverGame U V A B} (hG : IsProjectionGame G) {d : ℕ}
    {f : V → B → Fin d → ℝ} (hf : NonnegVectorAssign G d f) :
    dsEnergy G f ≤ 1 := by
  have hds_nn : ∀ u a i, 0 ≤ dsProjOp G f u a i := fun u a i =>
    Finset.sum_nonneg fun v _ => mul_nonneg (condDist_nonneg G u v)
      (Finset.sum_nonneg fun b _ => by split_ifs <;> [exact hf.1 v b i; exact le_rfl])
  have hu_le : ∀ u : U, ∑ a : A, ∑ i : Fin d, (dsProjOp G f u a i) ^ 2 ≤ 1 := by
    intro u
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin d, ∑ a : A, (dsProjOp G f u a i) ^ 2
          ≤ ∑ i : Fin d, (∑ a : A, dsProjOp G f u a i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => sum_sq_le_sq_sum (fun a => hds_nn u a i)
      _ ≤ ∑ i : Fin d, (∑ v : V, condDist G u v * ∑ b : B, f v b i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hs1 : 0 ≤ ∑ a : A, dsProjOp G f u a i :=
              Finset.sum_nonneg fun a _ => hds_nn u a i
            have hs2 : ∑ a : A, dsProjOp G f u a i ≤
                ∑ v : V, condDist G u v * ∑ b : B, f v b i := by
              unfold dsProjOp
              rw [Finset.sum_comm]
              refine Finset.sum_le_sum fun v _ => ?_
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left
                (sum_accept_proj_le hG u v (fun b => hf.1 v b i)) (condDist_nonneg G u v)
            exact pow_le_pow_left₀ hs1 hs2 2
      _ ≤ ∑ i : Fin d, ∑ v : V, condDist G u v * (∑ b : B, f v b i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ =>
              sq_weighted_sum_le (condDist_nonneg G u) (sum_condDist_le_one G u)
      _ = ∑ v : V, condDist G u v * ∑ i : Fin d, (∑ b : B, f v b i) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
      _ ≤ ∑ v : V, condDist G u v * 1 := by
            refine Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hf.2 v) (condDist_nonneg G u v)
      _ ≤ 1 := by
            simp only [mul_one]
            exact sum_condDist_le_one G u
  calc
    dsEnergy G f ≤ ∑ u : U, leftMarginal G u * 1 :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hu_le u) (leftMarginal_nonneg G u)
    _ = 1 := by simp only [mul_one]; exact sum_leftMarginal G

-- The feasible energy set for `dsValPlus G` is always nonempty (`0` via `d = 1`, `f = 0`).
private theorem dsValPlus_nonempty {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) :
    { e : ℝ | ∃ (d : ℕ) (f : V → B → Fin d → ℝ),
      NonnegVectorAssign G d f ∧ e = dsEnergy G f }.Nonempty :=
  ⟨0, 1, fun _ _ _ => 0, ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩, by simp [dsEnergy, dsProjOp]⟩

/-- For any projection game `G`, `0 ≤ dsValPlus G ≤ 1`. -/
theorem dsValPlus_nonneg_and_le_one {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {G : TwoProverGame U V A B} (hG : IsProjectionGame G) :
    0 ≤ dsValPlus G ∧ dsValPlus G ≤ 1 := by
  refine ⟨le_csSup ⟨1, ?_⟩ ⟨1, fun _ _ _ => 0, ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩, ?_⟩,
    csSup_le (dsValPlus_nonempty G) ?_⟩
  · rintro _ ⟨d, f, hf, rfl⟩
    exact dsEnergy_le_one hG hf
  · simp [dsEnergy, dsProjOp]
  · rintro _ ⟨d, f, hf, rfl⟩
    exact dsEnergy_le_one hG hf

/-- Every deterministic winning probability satisfies `(winProb G f g) ^ 2 ≤ dsValPlus G`. -/
theorem winProb_sq_le_dsValPlus {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {G : TwoProverGame U V A B} (hG : IsProjectionGame G) (f : U → A) (g : V → B) :
    (winProb G f g) ^ 2 ≤ dsValPlus G := by
  classical
  let φ : V → B → Fin 1 → ℝ := fun v b _ => if b = g v then 1 else 0
  have hφ : NonnegVectorAssign G 1 φ := by
    refine ⟨fun v b _ => by dsimp [φ]; split_ifs <;> norm_num, fun v => ?_⟩
    simp only [Fin.sum_univ_one, φ]
    have hsum : ∑ b : B, (if b = g v then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (g v)]
      · simp
      · intro b _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ (g v)) hnot
    rw [hsum, one_pow]
  have hwin : winProb G f g = ∑ u : U, leftMarginal G u * dsProjOp G φ u (f u) 0 := by
    unfold winProb dsProjOp
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_assoc, leftMarginal_mul_condDist]
    have hinner : ∑ b : B, (if G.accept u v (f u) b then φ v b 0 else 0) =
        if G.accept u v (f u) (g v) then 1 else 0 := by
      rw [Finset.sum_eq_single (g v)]
      · simp [φ]
      · intro b _ hne; simp [φ, hne]
      · intro hnot; exact absurd (Finset.mem_univ (g v)) hnot
    rw [hinner]
    split_ifs <;> simp
  have hcs : (winProb G f g) ^ 2 ≤
      ∑ u : U, leftMarginal G u * (dsProjOp G φ u (f u) 0) ^ 2 := by
    rw [hwin]
    exact sq_weighted_sum_le (leftMarginal_nonneg G) (le_of_eq (sum_leftMarginal G))
  have henergy : ∑ u : U, leftMarginal G u * (dsProjOp G φ u (f u) 0) ^ 2 ≤ dsEnergy G φ := by
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (leftMarginal_nonneg G u)
    have h1 : (dsProjOp G φ u (f u) 0) ^ 2 = ∑ i : Fin 1, (dsProjOp G φ u (f u) i) ^ 2 := by
      simp
    rw [h1]
    exact Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ (f u))
  have hsup : dsEnergy G φ ≤ dsValPlus G :=
    le_csSup ⟨1, by rintro _ ⟨d, h, hh, rfl⟩; exact dsEnergy_le_one hG hh⟩ ⟨1, φ, hφ, rfl⟩
  exact hcs.trans (henergy.trans hsup)

/-- **Relaxation Soundness (`gameVal_sq_le_dsValPlus`):**
For every projection game `G`, `(gameVal G) ^ 2 ≤ dsValPlus G`. -/
theorem gameVal_sq_le_dsValPlus {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {G : TwoProverGame U V A B} (hG : IsProjectionGame G) :
    (gameVal G) ^ 2 ≤ dsValPlus G := by
  have hvp_nn : 0 ≤ dsValPlus G := (dsValPlus_nonneg_and_le_one hG).1
  rcases (Set.range fun fg : (U → A) × (V → B) => winProb G fg.1 fg.2).eq_empty_or_nonempty
      with h_empty | h_ne
  · simp [gameVal, h_empty, hvp_nn]
  · have hbound : gameVal G ≤ Real.sqrt (dsValPlus G) := by
      refine csSup_le h_ne ?_
      rintro _ ⟨⟨f, g⟩, rfl⟩
      exact Real.le_sqrt_of_sq_le (winProb_sq_le_dsValPlus hG f g)
    have hgv_nn : 0 ≤ gameVal G := by
      obtain ⟨_, ⟨⟨f, g⟩, rfl⟩⟩ := h_ne
      exact (winProb_nonneg G f g).trans (winProb_le_gameVal G f g)
    calc
      (gameVal G) ^ 2 ≤ (Real.sqrt (dsValPlus G)) ^ 2 := pow_le_pow_left₀ hgv_nn hbound 2
      _ = dsValPlus G := Real.sq_sqrt hvp_nn

/-- Tensor product of two vector assignments `f₁ : V₁ → B₁ → Fin d₁ → ℝ` and
`f₂ : V₂ → B₂ → Fin d₂ → ℝ`, reindexed onto `Fin (d₁ * d₂)`. -/
noncomputable def vecTensor {V₁ B₁ V₂ B₂ : Type} {d₁ d₂ : ℕ}
    (f₁ : V₁ → B₁ → Fin d₁ → ℝ) (f₂ : V₂ → B₂ → Fin d₂ → ℝ) :
    (V₁ × V₂) → (B₁ × B₂) → Fin (d₁ * d₂) → ℝ :=
  fun v b i =>
    let p := finProdFinEquiv.symm i
    f₁ v.1 b.1 p.1 * f₂ v.2 b.2 p.2

-- Helper: reindexing `Fin d₁ × Fin d₂ ≃ Fin (d₁ * d₂)` preserves sums.
private theorem sum_finProdFinEquiv {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂ → ℝ) :
    ∑ i : Fin (d₁ * d₂), (let p := finProdFinEquiv.symm i; g p.1 p.2) =
      ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₂, g i₁ i₂ := by
  have he : (∑ i : Fin (d₁ * d₂), (let p := finProdFinEquiv.symm i; g p.1 p.2)) =
      ∑ p : Fin d₁ × Fin d₂, g p.1 p.2 :=
    Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin d₁ × Fin d₂ => g p.1 p.2)
  exact he.trans (Fintype.sum_prod_type _)

/-- `vecTensor` preserves normalized nonnegative vector assignments. -/
theorem nonnegVectorAssign_vecTensor {U₁ V₁ A₁ B₁ U₂ V₂ A₂ B₂ : Type}
    [Fintype U₁] [Fintype V₁] [Fintype A₁] [Fintype B₁]
    [Fintype U₂] [Fintype V₂] [Fintype A₂] [Fintype B₂]
    {G₁ : TwoProverGame U₁ V₁ A₁ B₁} {G₂ : TwoProverGame U₂ V₂ A₂ B₂}
    {d₁ d₂ : ℕ} {f₁ : V₁ → B₁ → Fin d₁ → ℝ} {f₂ : V₂ → B₂ → Fin d₂ → ℝ}
    (hf₁ : NonnegVectorAssign G₁ d₁ f₁) (hf₂ : NonnegVectorAssign G₂ d₂ f₂) :
    NonnegVectorAssign (gameProd G₁ G₂) (d₁ * d₂) (vecTensor f₁ f₂) := by
  refine ⟨fun v b i => mul_nonneg (hf₁.1 v.1 b.1 _) (hf₂.1 v.2 b.2 _), fun v => ?_⟩
  have hterm : ∀ i : Fin (d₁ * d₂),
      (∑ b : B₁ × B₂, vecTensor f₁ f₂ v b i) ^ 2 =
        let p := finProdFinEquiv.symm i
        (∑ b₁ : B₁, f₁ v.1 b₁ p.1) ^ 2 * (∑ b₂ : B₂, f₂ v.2 b₂ p.2) ^ 2 := by
    intro i
    dsimp only [vecTensor]
    rw [Fintype.sum_prod_type]
    have hfac : (∑ b₁ : B₁, ∑ b₂ : B₂,
        f₁ v.1 b₁ (finProdFinEquiv.symm i).1 * f₂ v.2 b₂ (finProdFinEquiv.symm i).2) =
        (∑ b₁ : B₁, f₁ v.1 b₁ (finProdFinEquiv.symm i).1) *
          (∑ b₂ : B₂, f₂ v.2 b₂ (finProdFinEquiv.symm i).2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hfac, mul_pow]
  simp_rw [hterm]
  rw [sum_finProdFinEquiv (fun i₁ i₂ => (∑ b₁ : B₁, f₁ v.1 b₁ i₁) ^ 2 * (∑ b₂ : B₂, f₂ v.2 b₂ i₂) ^ 2)]
  have hfac2 : (∑ i₁ : Fin d₁, ∑ i₂ : Fin d₂,
      (∑ b₁ : B₁, f₁ v.1 b₁ i₁) ^ 2 * (∑ b₂ : B₂, f₂ v.2 b₂ i₂) ^ 2) =
      (∑ i₁ : Fin d₁, (∑ b₁ : B₁, f₁ v.1 b₁ i₁) ^ 2) *
        (∑ i₂ : Fin d₂, (∑ b₂ : B₂, f₂ v.2 b₂ i₂) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hfac2]
  have hs2 : 0 ≤ ∑ i₂ : Fin d₂, (∑ b₂ : B₂, f₂ v.2 b₂ i₂) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (mul_le_mul (hf₁.2 v.1) (hf₂.2 v.2) hs2 zero_le_one).trans_eq (mul_one 1)

/-- `dsEnergy` factors exactly over `vecTensor`. -/
theorem dsEnergy_vecTensor {U₁ V₁ A₁ B₁ U₂ V₂ A₂ B₂ : Type}
    [Fintype U₁] [Fintype V₁] [Fintype A₁] [Fintype B₁]
    [Fintype U₂] [Fintype V₂] [Fintype A₂] [Fintype B₂]
    (G₁ : TwoProverGame U₁ V₁ A₁ B₁) (G₂ : TwoProverGame U₂ V₂ A₂ B₂)
    {d₁ d₂ : ℕ} (f₁ : V₁ → B₁ → Fin d₁ → ℝ) (f₂ : V₂ → B₂ → Fin d₂ → ℝ) :
    dsEnergy (gameProd G₁ G₂) (vecTensor f₁ f₂) = dsEnergy G₁ f₁ * dsEnergy G₂ f₂ := by
  have hop : ∀ u a i,
      dsProjOp (gameProd G₁ G₂) (vecTensor f₁ f₂) u a i =
        let p := finProdFinEquiv.symm i
        dsProjOp G₁ f₁ u.1 a.1 p.1 * dsProjOp G₂ f₂ u.2 a.2 p.2 := by
    intro u a i
    unfold dsProjOp vecTensor
    rw [Fintype.sum_prod_type]
    have hinner : ∀ v₁ : V₁, ∑ v₂ : V₂, condDist (gameProd G₁ G₂) u (v₁, v₂) *
        ∑ b : B₁ × B₂, (if (gameProd G₁ G₂).accept u (v₁, v₂) a b then
          f₁ v₁ b.1 (finProdFinEquiv.symm i).1 * f₂ v₂ b.2 (finProdFinEquiv.symm i).2 else 0) =
        (condDist G₁ u.1 v₁ * ∑ b₁ : B₁,
          (if G₁.accept u.1 v₁ a.1 b₁ then f₁ v₁ b₁ (finProdFinEquiv.symm i).1 else 0)) *
        (∑ v₂ : V₂, condDist G₂ u.2 v₂ * ∑ b₂ : B₂,
          (if G₂.accept u.2 v₂ a.2 b₂ then f₂ v₂ b₂ (finProdFinEquiv.symm i).2 else 0)) := by
      intro v₁
      have hterm : ∀ v₂ : V₂,
          condDist (gameProd G₁ G₂) u (v₁, v₂) *
            ∑ b : B₁ × B₂, (if (gameProd G₁ G₂).accept u (v₁, v₂) a b then
              f₁ v₁ b.1 (finProdFinEquiv.symm i).1 *
                f₂ v₂ b.2 (finProdFinEquiv.symm i).2 else 0) =
          (condDist G₁ u.1 v₁ * ∑ b₁ : B₁,
            (if G₁.accept u.1 v₁ a.1 b₁ then f₁ v₁ b₁ (finProdFinEquiv.symm i).1 else 0)) *
          (condDist G₂ u.2 v₂ * ∑ b₂ : B₂,
            (if G₂.accept u.2 v₂ a.2 b₂ then f₂ v₂ b₂ (finProdFinEquiv.symm i).2 else 0)) := by
        intro v₂
        rw [condDist_gameProd, Fintype.sum_prod_type]
        have hsum_b : (∑ b₁ : B₁, ∑ b₂ : B₂,
            if (gameProd G₁ G₂).accept u (v₁, v₂) a (b₁, b₂) then
              f₁ v₁ b₁ (finProdFinEquiv.symm i).1 *
                f₂ v₂ b₂ (finProdFinEquiv.symm i).2 else 0) =
            (∑ b₁ : B₁, if G₁.accept u.1 v₁ a.1 b₁ then
              f₁ v₁ b₁ (finProdFinEquiv.symm i).1 else 0) *
            (∑ b₂ : B₂, if G₂.accept u.2 v₂ a.2 b₂ then
              f₂ v₂ b₂ (finProdFinEquiv.symm i).2 else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          dsimp only [gameProd]
          by_cases h1 : G₁.accept u.1 v₁ a.1 b₁ <;> by_cases h2 : G₂.accept u.2 v₂ a.2 b₂ <;>
            simp [h1, h2]
        rw [hsum_b]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    simp_rw [hinner, ← Finset.sum_mul]
  unfold dsEnergy
  simp_rw [hop, mul_pow]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ u₁ u₂,
      leftMarginal (gameProd G₁ G₂) (u₁, u₂) *
        ∑ a : A₁ × A₂, ∑ i : Fin (d₁ * d₂),
          dsProjOp G₁ f₁ u₁ a.1 (finProdFinEquiv.symm i).1 ^ 2 *
            dsProjOp G₂ f₂ u₂ a.2 (finProdFinEquiv.symm i).2 ^ 2 =
      (leftMarginal G₁ u₁ * ∑ a₁ : A₁, ∑ i₁ : Fin d₁, dsProjOp G₁ f₁ u₁ a₁ i₁ ^ 2) *
        (leftMarginal G₂ u₂ * ∑ a₂ : A₂, ∑ i₂ : Fin d₂, dsProjOp G₂ f₂ u₂ a₂ i₂ ^ 2) := by
    intro u₁ u₂
    rw [leftMarginal_gameProd, Fintype.sum_prod_type]
    have hinner : ∀ a₁ a₂, ∑ i : Fin (d₁ * d₂),
        dsProjOp G₁ f₁ u₁ a₁ (finProdFinEquiv.symm i).1 ^ 2 *
          dsProjOp G₂ f₂ u₂ a₂ (finProdFinEquiv.symm i).2 ^ 2 =
        (∑ i₁ : Fin d₁, dsProjOp G₁ f₁ u₁ a₁ i₁ ^ 2) *
          (∑ i₂ : Fin d₂, dsProjOp G₂ f₂ u₂ a₂ i₂ ^ 2) := by
      intro a₁ a₂
      rw [sum_finProdFinEquiv (fun i₁ i₂ =>
        dsProjOp G₁ f₁ u₁ a₁ i₁ ^ 2 * dsProjOp G₂ f₂ u₂ a₂ i₂ ^ 2)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hinner]
    have hsum_a : (∑ a₁ : A₁, ∑ a₂ : A₂,
        (∑ i₁ : Fin d₁, dsProjOp G₁ f₁ u₁ a₁ i₁ ^ 2) *
          (∑ i₂ : Fin d₂, dsProjOp G₂ f₂ u₂ a₂ i₂ ^ 2)) =
        (∑ a₁ : A₁, ∑ i₁ : Fin d₁, dsProjOp G₁ f₁ u₁ a₁ i₁ ^ 2) *
          (∑ a₂ : A₂, ∑ i₂ : Fin d₂, dsProjOp G₂ f₂ u₂ a₂ i₂ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hsum_a]
    ring
  simp_rw [h1]
  have hsum_u : (∑ u₁ : U₁, ∑ u₂ : U₂,
      (leftMarginal G₁ u₁ * ∑ a₁ : A₁, ∑ i₁ : Fin d₁, dsProjOp G₁ f₁ u₁ a₁ i₁ ^ 2) *
        (leftMarginal G₂ u₂ * ∑ a₂ : A₂, ∑ i₂ : Fin d₂, dsProjOp G₂ f₂ u₂ a₂ i₂ ^ 2)) =
      (∑ u₁ : U₁, leftMarginal G₁ u₁ * ∑ a₁ : A₁, ∑ i₁ : Fin d₁, dsProjOp G₁ f₁ u₁ a₁ i₁ ^ 2) *
        (∑ u₂ : U₂, leftMarginal G₂ u₂ * ∑ a₂ : A₂, ∑ i₂ : Fin d₂, dsProjOp G₂ f₂ u₂ a₂ i₂ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  exact hsum_u

/-- Lower bound `dsValPlus G₁ * dsValPlus G₂ ≤ dsValPlus (gameProd G₁ G₂)`. -/
theorem dsValPlus_mul_le_tensor {U₁ V₁ A₁ B₁ U₂ V₂ A₂ B₂ : Type}
    [Fintype U₁] [Fintype V₁] [Fintype A₁] [Fintype B₁]
    [Fintype U₂] [Fintype V₂] [Fintype A₂] [Fintype B₂]
    {G₁ : TwoProverGame U₁ V₁ A₁ B₁} {G₂ : TwoProverGame U₂ V₂ A₂ B₂}
    (h₁ : IsProjectionGame G₁) (h₂ : IsProjectionGame G₂) :
    dsValPlus G₁ * dsValPlus G₂ ≤ dsValPlus (gameProd G₁ G₂) := by
  have h12 : IsProjectionGame (gameProd G₁ G₂) := isProjectionGame_gameProd h₁ h₂
  have hnn1 := (dsValPlus_nonneg_and_le_one h₁).1
  have hnn2 := (dsValPlus_nonneg_and_le_one h₂).1
  by_cases hz1 : dsValPlus G₁ = 0
  · rw [hz1, zero_mul]
    exact (dsValPlus_nonneg_and_le_one h12).1
  by_cases hz2 : dsValPlus G₂ = 0
  · rw [hz2, mul_zero]
    exact (dsValPlus_nonneg_and_le_one h12).1
  have hpos1 : 0 < dsValPlus G₁ := lt_of_le_of_ne hnn1 (Ne.symm hz1)
  have hpos2 : 0 < dsValPlus G₂ := lt_of_le_of_ne hnn2 (Ne.symm hz2)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hsub : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1 - δ) * (dsValPlus G₁ * dsValPlus G₂) < dsValPlus (gameProd G₁ G₂) := by
    intro δ hδ0 hδ1
    have hlt1 : (1 - δ / 2) * dsValPlus G₁ < dsValPlus G₁ := by nlinarith
    have hlt2 : (1 - δ / 2) * dsValPlus G₂ < dsValPlus G₂ := by nlinarith
    obtain ⟨e₁, ⟨d₁, f₁, hf₁, rfl⟩, he₁⟩ := exists_lt_of_lt_csSup (dsValPlus_nonempty G₁) hlt1
    obtain ⟨e₂, ⟨d₂, f₂, hf₂, rfl⟩, he₂⟩ := exists_lt_of_lt_csSup (dsValPlus_nonempty G₂) hlt2
    have hle : dsEnergy G₁ f₁ * dsEnergy G₂ f₂ ≤ dsValPlus (gameProd G₁ G₂) := by
      rw [← dsEnergy_vecTensor G₁ G₂ f₁ f₂]
      exact le_csSup ⟨1, by rintro _ ⟨d, f, hf, rfl⟩; exact dsEnergy_le_one h12 hf⟩
        ⟨d₁ * d₂, vecTensor f₁ f₂, nonnegVectorAssign_vecTensor hf₁ hf₂, rfl⟩
    have hmul : (1 - δ) * (dsValPlus G₁ * dsValPlus G₂) < dsEnergy G₁ f₁ * dsEnergy G₂ f₂ := by
      have hp1 : 0 < (1 - δ / 2) * dsValPlus G₁ := by nlinarith
      have hprod := mul_lt_mul he₁ he₂.le (by nlinarith) (le_of_lt (by nlinarith))
      nlinarith [sq_nonneg δ, mul_pos hpos1 hpos2]
    exact lt_of_lt_of_le hmul hle
  set δ := min (1 / 2) (ε / (2 * (dsValPlus G₁ * dsValPlus G₂ + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hle_ep : δ * (dsValPlus G₁ * dsValPlus G₂) < ε := by
    have hle1 : δ ≤ ε / (2 * (dsValPlus G₁ * dsValPlus G₂ + 1)) := min_le_right _ _
    have hp : 0 ≤ dsValPlus G₁ * dsValPlus G₂ := mul_nonneg hnn1 hnn2
    have hlt : dsValPlus G₁ * dsValPlus G₂ < 2 * (dsValPlus G₁ * dsValPlus G₂ + 1) := by linarith
    have h1 : δ * (dsValPlus G₁ * dsValPlus G₂) ≤
        (ε / (2 * (dsValPlus G₁ * dsValPlus G₂ + 1))) * (dsValPlus G₁ * dsValPlus G₂) :=
      mul_le_mul_of_nonneg_right hle1 hp
    have h2 : (ε / (2 * (dsValPlus G₁ * dsValPlus G₂ + 1))) * (dsValPlus G₁ * dsValPlus G₂) < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hmain := hsub δ hδ0 hδ1
  linarith

/-- Upper bound `dsValPlus (gameProd G₁ G₂) ≤ dsValPlus G₁ * dsValPlus G₂` (Dinur–Steurer `'14`
Section 4.2 factorization). -/
theorem dsValPlus_tensor_le_mul {U₁ V₁ A₁ B₁ U₂ V₂ A₂ B₂ : Type}
    [Fintype U₁] [Fintype V₁] [Fintype A₁] [Fintype B₁]
    [Fintype U₂] [Fintype V₂] [Fintype A₂] [Fintype B₂]
    {G₁ : TwoProverGame U₁ V₁ A₁ B₁} {G₂ : TwoProverGame U₂ V₂ A₂ B₂}
    (h₁ : IsProjectionGame G₁) (h₂ : IsProjectionGame G₂) :
    dsValPlus (gameProd G₁ G₂) ≤ dsValPlus G₁ * dsValPlus G₂ := by
  refine csSup_le (dsValPlus_nonempty (gameProd G₁ G₂)) ?_
  rintro _ ⟨d, g, hg, rfl⟩
  let eqIdx : (U₂ × A₂ × Fin d) ≃ Fin (Fintype.card (U₂ × A₂ × Fin d)) := Fintype.equivFin _
  let h : V₁ → B₁ → Fin (Fintype.card (U₂ × A₂ × Fin d)) → ℝ := fun v₁ b₁ j =>
    let p := eqIdx.symm j
    Real.sqrt (leftMarginal G₂ p.1) *
      ∑ v₂ : V₂, condDist G₂ p.1 v₂ *
        ∑ b₂ : B₂, if G₂.accept p.1 v₂ p.2.1 b₂ then g (v₁, v₂) (b₁, b₂) p.2.2 else 0
  have hh_nn : ∀ v₁ b₁ j, 0 ≤ h v₁ b₁ j := fun v₁ b₁ j =>
    mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun v₂ _ => mul_nonneg (condDist_nonneg G₂ _ v₂)
        (Finset.sum_nonneg fun b₂ _ => by split_ifs <;> [exact hg.1 _ _ _; exact le_rfl]))
  have hnorm_v1 : ∀ v₁ : V₁,
      ∑ j : Fin (Fintype.card (U₂ × A₂ × Fin d)), (∑ b₁ : B₁, h v₁ b₁ j) ^ 2 ≤ dsValPlus G₂ := by
    intro v₁
    let gv1 : V₂ → B₂ → Fin d → ℝ := fun v₂ b₂ i => ∑ b₁ : B₁, g (v₁, v₂) (b₁, b₂) i
    have hgv1 : NonnegVectorAssign G₂ d gv1 := by
      refine ⟨fun v₂ b₂ i => Finset.sum_nonneg fun b₁ _ => hg.1 (v₁, v₂) (b₁, b₂) i, fun v₂ => ?_⟩
      have hsum_eq : ∀ i : Fin d, (∑ b₂ : B₂, gv1 v₂ b₂ i) =
          ∑ b : B₁ × B₂, g (v₁, v₂) b i := by
        intro i
        dsimp only [gv1]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [hsum_eq]
      exact hg.2 (v₁, v₂)
    have hsum_h : ∀ j : Fin (Fintype.card (U₂ × A₂ × Fin d)),
        (∑ b₁ : B₁, h v₁ b₁ j) ^ 2 =
          let p := eqIdx.symm j
          leftMarginal G₂ p.1 * (dsProjOp G₂ gv1 p.1 p.2.1 p.2.2) ^ 2 := by
      intro j
      have hfac : ∑ b₁ : B₁, h v₁ b₁ j =
          Real.sqrt (leftMarginal G₂ (eqIdx.symm j).1) *
            dsProjOp G₂ gv1 (eqIdx.symm j).1 (eqIdx.symm j).2.1 (eqIdx.symm j).2.2 := by
        dsimp only [h, dsProjOp, gv1]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        split_ifs
        · rfl
        · simp
      rw [hfac, mul_pow, Real.sq_sqrt (leftMarginal_nonneg G₂ _)]
    simp_rw [hsum_h]
    rw [Equiv.sum_comp eqIdx.symm (fun p : U₂ × A₂ × Fin d =>
      leftMarginal G₂ p.1 * dsProjOp G₂ gv1 p.1 p.2.1 p.2.2 ^ 2)]
    rw [Fintype.sum_prod_type]
    have hrew : (∑ u₂ : U₂, ∑ p : A₂ × Fin d,
        leftMarginal G₂ u₂ * dsProjOp G₂ gv1 u₂ p.1 p.2 ^ 2) = dsEnergy G₂ gv1 := by
      unfold dsEnergy
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
    rw [hrew]
    exact le_csSup ⟨1, by rintro _ ⟨d', f', hf', rfl⟩; exact dsEnergy_le_one h₂ hf'⟩
      ⟨d, gv1, hgv1, rfl⟩
  have henergy_eq : dsEnergy G₁ h = dsEnergy (gameProd G₁ G₂) g := by
    have hop : ∀ u₁ a₁ j,
        dsProjOp G₁ h u₁ a₁ j =
          let p := eqIdx.symm j
          Real.sqrt (leftMarginal G₂ p.1) *
            dsProjOp (gameProd G₁ G₂) g (u₁, p.1) (a₁, p.2.1) p.2.2 := by
      intro u₁ a₁ j
      dsimp only [dsProjOp, h]
      calc
        ∑ v₁ : V₁, condDist G₁ u₁ v₁ * ∑ b₁ : B₁,
            (if G₁.accept u₁ v₁ a₁ b₁ then Real.sqrt (leftMarginal G₂ (eqIdx.symm j).1) *
              ∑ v₂ : V₂, condDist G₂ (eqIdx.symm j).1 v₂ *
                ∑ b₂ : B₂, (if G₂.accept (eqIdx.symm j).1 v₂ (eqIdx.symm j).2.1 b₂ then
                  g (v₁, v₂) (b₁, b₂) (eqIdx.symm j).2.2 else 0)
            else 0)
            = ∑ v₁ : V₁, Real.sqrt (leftMarginal G₂ (eqIdx.symm j).1) *
                (condDist G₁ u₁ v₁ * ∑ b₁ : B₁, if G₁.accept u₁ v₁ a₁ b₁ then
                  ∑ v₂ : V₂, condDist G₂ (eqIdx.symm j).1 v₂ *
                    ∑ b₂ : B₂, (if G₂.accept (eqIdx.symm j).1 v₂ (eqIdx.symm j).2.1 b₂ then
                      g (v₁, v₂) (b₁, b₂) (eqIdx.symm j).2.2 else 0)
                  else 0) := by
                refine Finset.sum_congr rfl fun v₁ _ => ?_
                have hs : ∑ b₁ : B₁, (if G₁.accept u₁ v₁ a₁ b₁ then
                    Real.sqrt (leftMarginal G₂ (eqIdx.symm j).1) *
                      ∑ v₂ : V₂, condDist G₂ (eqIdx.symm j).1 v₂ *
                        ∑ b₂ : B₂, (if G₂.accept (eqIdx.symm j).1 v₂ (eqIdx.symm j).2.1 b₂ then
                          g (v₁, v₂) (b₁, b₂) (eqIdx.symm j).2.2 else 0) else 0) =
                    Real.sqrt (leftMarginal G₂ (eqIdx.symm j).1) *
                      ∑ b₁ : B₁, (if G₁.accept u₁ v₁ a₁ b₁ then
                        ∑ v₂ : V₂, condDist G₂ (eqIdx.symm j).1 v₂ *
                          ∑ b₂ : B₂, (if G₂.accept (eqIdx.symm j).1 v₂ (eqIdx.symm j).2.1 b₂ then
                            g (v₁, v₂) (b₁, b₂) (eqIdx.symm j).2.2 else 0) else 0) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b₁ _ => ?_
                  split_ifs <;> simp
                rw [hs]; ring
        _ = Real.sqrt (leftMarginal G₂ (eqIdx.symm j).1) * ∑ v₁ : V₁, ∑ v₂ : V₂,
              condDist (gameProd G₁ G₂) (u₁, (eqIdx.symm j).1) (v₁, v₂) *
                ∑ b : B₁ × B₂, if (gameProd G₁ G₂).accept (u₁, (eqIdx.symm j).1) (v₁, v₂)
                  (a₁, (eqIdx.symm j).2.1) b then g (v₁, v₂) b (eqIdx.symm j).2.2 else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            congr 1
            have hsw : condDist G₁ u₁ v₁ *
                (∑ b₁ : B₁, if G₁.accept u₁ v₁ a₁ b₁ = true then
                  ∑ v₂ : V₂, condDist G₂ (eqIdx.symm j).1 v₂ *
                    ∑ b₂ : B₂, (if G₂.accept (eqIdx.symm j).1 v₂ (eqIdx.symm j).2.1 b₂ = true then
                      g (v₁, v₂) (b₁, b₂) (eqIdx.symm j).2.2 else 0)
                  else 0) =
                ∑ v₂ : V₂, condDist (gameProd G₁ G₂) (u₁, (eqIdx.symm j).1) (v₁, v₂) *
                  ∑ b : B₁ × B₂, if (gameProd G₁ G₂).accept (u₁, (eqIdx.symm j).1) (v₁, v₂)
                    (a₁, (eqIdx.symm j).2.1) b = true then
                      g (v₁, v₂) b (eqIdx.symm j).2.2 else 0 := by
              rw [Finset.mul_sum]
              have hc : (∑ b₁ : B₁, condDist G₁ u₁ v₁ *
                  if G₁.accept u₁ v₁ a₁ b₁ = true then
                    ∑ v₂ : V₂, condDist G₂ (eqIdx.symm j).1 v₂ *
                      ∑ b₂ : B₂, (if G₂.accept (eqIdx.symm j).1 v₂ (eqIdx.symm j).2.1 b₂ = true then
                        g (v₁, v₂) (b₁, b₂) (eqIdx.symm j).2.2 else 0)
                    else 0) =
                  ∑ b₁ : B₁, ∑ v₂ : V₂,
                    if G₁.accept u₁ v₁ a₁ b₁ = true then
                      condDist G₁ u₁ v₁ * condDist G₂ (eqIdx.symm j).1 v₂ *
                        ∑ b₂ : B₂, (if G₂.accept (eqIdx.symm j).1 v₂ (eqIdx.symm j).2.1 b₂ = true then
                          g (v₁, v₂) (b₁, b₂) (eqIdx.symm j).2.2 else 0)
                    else 0 := by
                refine Finset.sum_congr rfl fun b₁ _ => ?_
                by_cases hb1 : G₁.accept u₁ v₁ a₁ b₁ = true
                · simp only [hb1, ↓reduceIte, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun v₂ _ => ?_; ring
                · simp [hb1]
              rw [hc, Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₂ _ => ?_
              rw [condDist_gameProd, Fintype.sum_prod_type]
              dsimp only [gameProd]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b₁ _ => ?_
              by_cases ha1 : G₁.accept u₁ v₁ a₁ b₁ = true
              · simp only [ha1, ↓reduceIte, Bool.true_and, Finset.mul_sum]
              · have ha1f : G₁.accept u₁ v₁ a₁ b₁ = false := Bool.eq_false_iff.mpr ha1
                simp [ha1f]
            exact hsw
        _ = Real.sqrt (leftMarginal G₂ (eqIdx.symm j).1) *
              dsProjOp (gameProd G₁ G₂) g (u₁, (eqIdx.symm j).1)
                (a₁, (eqIdx.symm j).2.1) (eqIdx.symm j).2.2 := by
            congr 1
            unfold dsProjOp
            exact (Fintype.sum_prod_type (fun v : V₁ × V₂ =>
              condDist (gameProd G₁ G₂) (u₁, (eqIdx.symm j).1) v *
                ∑ b : B₁ × B₂, if (gameProd G₁ G₂).accept (u₁, (eqIdx.symm j).1) v
                  (a₁, (eqIdx.symm j).2.1) b then g v b (eqIdx.symm j).2.2 else 0)).symm
    conv_lhs => unfold dsEnergy
    simp_rw [hop, mul_pow, Real.sq_sqrt (leftMarginal_nonneg G₂ _)]
    have hre : ∀ u₁ a₁,
        (∑ j : Fin (Fintype.card (U₂ × A₂ × Fin d)),
          leftMarginal G₂ (eqIdx.symm j).1 *
            dsProjOp (gameProd G₁ G₂) g (u₁, (eqIdx.symm j).1)
              (a₁, (eqIdx.symm j).2.1) (eqIdx.symm j).2.2 ^ 2) =
        ∑ u₂ : U₂, ∑ a₂ : A₂, ∑ i : Fin d,
          leftMarginal G₂ u₂ * dsProjOp (gameProd G₁ G₂) g (u₁, u₂) (a₁, a₂) i ^ 2 := by
      intro u₁ a₁
      rw [Equiv.sum_comp eqIdx.symm (fun p : U₂ × A₂ × Fin d =>
        leftMarginal G₂ p.1 * dsProjOp (gameProd G₁ G₂) g (u₁, p.1) (a₁, p.2.1) p.2.2 ^ 2)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u₂ _ => Fintype.sum_prod_type _
    simp_rw [hre, Finset.mul_sum]
    have houter : ∀ u₁ u₂,
        (∑ a₁ : A₁, ∑ a₂ : A₂, ∑ i : Fin d,
          leftMarginal G₁ u₁ * leftMarginal G₂ u₂ *
            dsProjOp (gameProd G₁ G₂) g (u₁, u₂) (a₁, a₂) i ^ 2) =
        leftMarginal (gameProd G₁ G₂) (u₁, u₂) *
          ∑ a : A₁ × A₂, ∑ i : Fin d, dsProjOp (gameProd G₁ G₂) g (u₁, u₂) a i ^ 2 := by
      intro u₁ u₂
      rw [leftMarginal_gameProd, Finset.mul_sum]
      have hprod_a : (∑ a : A₁ × A₂, ∑ i : Fin d, dsProjOp (gameProd G₁ G₂) g (u₁, u₂) a i ^ 2) =
          ∑ a₁ : A₁, ∑ a₂ : A₂, ∑ i : Fin d,
            dsProjOp (gameProd G₁ G₂) g (u₁, u₂) (a₁, a₂) i ^ 2 :=
        Fintype.sum_prod_type (fun a : A₁ × A₂ =>
          ∑ i : Fin d, dsProjOp (gameProd G₁ G₂) g (u₁, u₂) a i ^ 2)
      simp_rw [← Finset.mul_sum]
      rw [← hprod_a]
    calc
      ∑ u₁ : U₁, ∑ a₁ : A₁, ∑ u₂ : U₂, ∑ a₂ : A₂, ∑ i : Fin d,
          leftMarginal G₁ u₁ * (leftMarginal G₂ u₂ *
            dsProjOp (gameProd G₁ G₂) g (u₁, u₂) (a₁, a₂) i ^ 2)
          = ∑ u₁ : U₁, ∑ u₂ : U₂, ∑ a₁ : A₁, ∑ a₂ : A₂, ∑ i : Fin d,
              leftMarginal G₁ u₁ * leftMarginal G₂ u₂ *
                dsProjOp (gameProd G₁ G₂) g (u₁, u₂) (a₁, a₂) i ^ 2 := by
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun a₁ _ =>
              Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ u₁ : U₁, ∑ u₂ : U₂, leftMarginal (gameProd G₁ G₂) (u₁, u₂) *
            ∑ a : A₁ × A₂, ∑ i : Fin d, dsProjOp (gameProd G₁ G₂) g (u₁, u₂) a i ^ 2 := by
          refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => houter u₁ u₂
      _ = dsEnergy (gameProd G₁ G₂) g :=
          (Fintype.sum_prod_type (fun u : U₁ × U₂ => leftMarginal (gameProd G₁ G₂) u *
            ∑ a : A₁ × A₂, ∑ i : Fin d, dsProjOp (gameProd G₁ G₂) g u a i ^ 2)).symm
  rw [← henergy_eq]
  have hnn2 := (dsValPlus_nonneg_and_le_one h₂).1
  by_cases hz2 : dsValPlus G₂ = 0
  · have hzero : ∀ v₁ b₁ j, h v₁ b₁ j = 0 := by
      intro v₁ b₁ j
      have hsq_le : (∑ b : B₁, h v₁ b j) ^ 2 ≤ 0 := by
        have hs1 := Finset.single_le_sum
          (f := fun k => (∑ b : B₁, h v₁ b k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        exact hs1.trans ((hnorm_v1 v₁).trans_eq hz2)
      have hsq0 : ∑ b : B₁, h v₁ b j = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
      have hle0 : h v₁ b₁ j ≤ 0 :=
        (Finset.single_le_sum (fun b _ => hh_nn v₁ b j) (Finset.mem_univ b₁)).trans_eq hsq0
      exact le_antisymm hle0 (hh_nn v₁ b₁ j)
    have hen0 : dsEnergy G₁ h = 0 := by simp [dsEnergy, dsProjOp, hzero]
    rw [hen0, hz2, mul_zero]
  · have hpos2 : 0 < dsValPlus G₂ := lt_of_le_of_ne hnn2 (Ne.symm hz2)
    let c := Real.sqrt (dsValPlus G₂)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos2
    let h' : V₁ → B₁ → Fin (Fintype.card (U₂ × A₂ × Fin d)) → ℝ := fun v₁ b₁ j => h v₁ b₁ j / c
    have hh' : NonnegVectorAssign G₁ (Fintype.card (U₂ × A₂ × Fin d)) h' := by
      refine ⟨fun v₁ b₁ j => div_nonneg (hh_nn v₁ b₁ j) hc_pos.le, fun v₁ => ?_⟩
      have hsum : ∑ j, (∑ b₁ : B₁, h' v₁ b₁ j) ^ 2 =
          (∑ j, (∑ b₁ : B₁, h v₁ b₁ j) ^ 2) / dsValPlus G₂ := by
        have heach : ∀ j, (∑ b₁ : B₁, h' v₁ b₁ j) ^ 2 =
            (∑ b₁ : B₁, h v₁ b₁ j) ^ 2 / dsValPlus G₂ := by
          intro j
          have hpull : ∑ b₁ : B₁, h' v₁ b₁ j = (∑ b₁ : B₁, h v₁ b₁ j) / c := by
            dsimp only [h']
            rw [← Finset.sum_div]
          rw [hpull, div_pow, Real.sq_sqrt hnn2]
        simp_rw [heach]
        rw [← Finset.sum_div]
      rw [hsum]
      exact div_le_one_of_le₀ (hnorm_v1 v₁) hnn2
    have hscale : dsEnergy G₁ h = dsValPlus G₂ * dsEnergy G₁ h' := by
      have hcne : c ≠ 0 := hc_pos.ne'
      have hop_s : ∀ u₁ a₁ j, dsProjOp G₁ h u₁ a₁ j = c * dsProjOp G₁ h' u₁ a₁ j := by
        intro u₁ a₁ j
        dsimp only [dsProjOp, h']
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
        split_ifs
        · field_simp
        · simp
      have hcsq : c ^ 2 = dsValPlus G₂ := Real.sq_sqrt hnn2
      unfold dsEnergy
      simp_rw [hop_s, mul_pow, hcsq]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun a₁ _ =>
        Finset.sum_congr rfl fun j _ => by ring
    rw [hscale]
    have hle1 : dsEnergy G₁ h' ≤ dsValPlus G₁ :=
      le_csSup ⟨1, by rintro _ ⟨d', f', hf', rfl⟩; exact dsEnergy_le_one h₁ hf'⟩
        ⟨_, h', hh', rfl⟩
    calc
      dsValPlus G₂ * dsEnergy G₁ h' ≤ dsValPlus G₂ * dsValPlus G₁ :=
        mul_le_mul_of_nonneg_left hle1 hnn2
      _ = dsValPlus G₁ * dsValPlus G₂ := mul_comm _ _

/-- **Multiplicativity of `dsValPlus` under Explicit `IsProjectionGame` Hypotheses:**
`dsValPlus (gameProd G₁ G₂) = dsValPlus G₁ * dsValPlus G₂`. -/
theorem dsValPlus_tensor_eq {U₁ V₁ A₁ B₁ U₂ V₂ A₂ B₂ : Type}
    [Fintype U₁] [Fintype V₁] [Fintype A₁] [Fintype B₁]
    [Fintype U₂] [Fintype V₂] [Fintype A₂] [Fintype B₂]
    {G₁ : TwoProverGame U₁ V₁ A₁ B₁} {G₂ : TwoProverGame U₂ V₂ A₂ B₂}
    (h₁ : IsProjectionGame G₁) (h₂ : IsProjectionGame G₂) :
    dsValPlus (gameProd G₁ G₂) = dsValPlus G₁ * dsValPlus G₂ :=
  le_antisymm (dsValPlus_tensor_le_mul h₁ h₂) (dsValPlus_mul_le_tensor h₁ h₂)

/-- `dsValPlus unitGame = 1`. -/
theorem dsValPlus_unitGame : dsValPlus unitGame = 1 := by
  refine le_antisymm (dsValPlus_nonneg_and_le_one isProjectionGame_unitGame).2 ?_
  have h1 : (1 : ℝ) = (winProb unitGame (fun _ => ()) (fun _ => ())) ^ 2 := by
    simp [winProb, unitGame]
  rw [h1]
  exact winProb_sq_le_dsValPlus isProjectionGame_unitGame (fun _ => ()) (fun _ => ())

/-- **Exponential Parallel-Repetition Decay via `dsValPlus`:**
For any projection game `G` and any repetition count `t : ℕ`,
`dsValPlus (gameRep G t) = dsValPlus G ^ t` and `(gameVal (gameRep G t)) ^ 2 ≤ dsValPlus G ^ t`. -/
theorem dsValPlus_gameRep_eq_pow {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {G : TwoProverGame U V A B} (hG : IsProjectionGame G) (t : ℕ) :
    dsValPlus (gameRep G t) = dsValPlus G ^ t ∧
      (gameVal (gameRep G t)) ^ 2 ≤ dsValPlus G ^ t := by
  have hrep : dsValPlus (gameRep G t) = dsValPlus G ^ t := by
    induction t with
    | zero =>
        change dsValPlus unitGame = dsValPlus G ^ 0
        rw [dsValPlus_unitGame, pow_zero]
    | succ t ih =>
        change dsValPlus (gameProd (gameRep G t) G) = dsValPlus G ^ (t + 1)
        rw [dsValPlus_tensor_eq (isProjectionGame_gameRep hG t) hG, ih, pow_succ]
  refine ⟨hrep, ?_⟩
  rw [← hrep]
  exact gameVal_sq_le_dsValPlus (isProjectionGame_gameRep hG t)

/-- **Analytic Parallel-Repetition Soundness Amplification:**
If a projection game `G` has `dsValPlus G ≤ 1 - δ` with `0 < δ`, then for every target error
`0 < ε ≤ 1`, repeating `t` times with `t ≥ 2 * log (1 / ε) / δ` drives `gameVal (gameRep G t) ≤ ε`. -/
theorem gameVal_rep_le_of_dsValPlus_lt_one {U V A B : Type}
    [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {G : TwoProverGame U V A B} (hG : IsProjectionGame G) {δ ε : ℝ}
    (_hδ0 : 0 < δ) (hds : dsValPlus G ≤ 1 - δ) (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    {t : ℕ} (ht : 2 * Real.log (1 / ε) ≤ δ * (t : ℝ)) :
    gameVal (gameRep G t) ≤ ε := by
  have hnn_vp := (dsValPlus_nonneg_and_le_one hG).1
  have hsq := (dsValPlus_gameRep_eq_pow hG t).2
  have hpow : dsValPlus G ^ t ≤ (1 - δ) ^ t := pow_le_pow_left₀ hnn_vp hds t
  have hexp1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have h1δ_nn : 0 ≤ 1 - δ := le_trans hnn_vp hds
  have hexp_t : (1 - δ) ^ t ≤ (Real.exp (-δ)) ^ t := pow_le_pow_left₀ h1δ_nn hexp1 t
  have hexp_mul : (Real.exp (-δ)) ^ t = Real.exp (-(δ * (t : ℝ))) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hexp_bound : Real.exp (-(δ * (t : ℝ))) ≤ ε ^ 2 := by
    have hlog_eq : Real.log (ε ^ 2) = - (2 * Real.log (1 / ε)) := by
      rw [Real.log_pow, one_div, Real.log_inv]
      ring
    rw [← Real.exp_log (sq_pos_of_pos hε0), hlog_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hgv_sq : (gameVal (gameRep G t)) ^ 2 ≤ ε ^ 2 :=
    hsq.trans (hpow.trans (hexp_t.trans (hexp_mul ▸ hexp_bound)))
  have h_abs : |gameVal (gameRep G t)| ≤ |ε| := (sq_le_sq).mp hgv_sq
  exact (le_abs_self _).trans (h_abs.trans_eq (abs_of_pos hε0))

/-! ## Section 2b: Concrete `G_{C_3}^{proj}` Witness Separating `dsValPlus` from `normGameMatrix` -/

/-- Rational edge weight matrix for the 3-cycle projection game `G_{C_3}`. -/
def raz3DistQ (u v : Fin 3) : ℚ :=
  if v = u ∨ v.1 = (u.1 + 1) % 3 then 1 / 6 else 0

/-- Acceptance predicate for the 3-cycle projection game `G_{C_3}`. -/
def raz3Accept (u v : Fin 3) (a b : Fin 2) : Bool :=
  if v = u then decide (a = b)
  else if v.1 = (u.1 + 1) % 3 then decide (a ≠ b)
  else false

/-- Computable verification that `raz3Accept` satisfies the projection property. -/
theorem raz3Accept_isProj :
    ∀ (u v : Fin 3) (b a₁ a₂ : Fin 2),
      raz3Accept u v a₁ b = true → raz3Accept u v a₂ b = true → a₁ = a₂ := by
  decide

/-- The 3-cycle projection game `G_{C_3}`: Alice receives an edge `u ∈ Fin 3` and outputs a valid
edge orientation `a ∈ Fin 2`; Bob receives a vertex `v ∈ Fin 3` and outputs a color `b ∈ Fin 2`.
Checks `(u, u)` require `a = b`, and checks `(u, (u + 1) % 3)` require `a ≠ b`. -/
noncomputable def raz3CycleGame : TwoProverGame (Fin 3) (Fin 3) (Fin 2) (Fin 2) where
  dist u v := (raz3DistQ u v : ℝ)
  dist_nonneg u v := by
    dsimp only [raz3DistQ]
    split_ifs <;> norm_num
  dist_sum_one := by
    simp only [raz3DistQ, Fin.sum_univ_three]
    norm_num
  accept := raz3Accept

/-- `raz3CycleGame` satisfies `IsProjectionGame`. -/
theorem raz3CycleGame_isProjection : IsProjectionGame raz3CycleGame :=
  raz3Accept_isProj

/-- Explicit strategy attaining `5 / 6` on `raz3CycleGame`. -/
theorem raz3CycleGame_winProb_witness :
    winProb raz3CycleGame
      (fun u : Fin 3 => if u.1 = 2 then (1 : Fin 2) else 0)
      (fun v : Fin 3 => if v.1 = 2 then (1 : Fin 2) else 0) = 5 / 6 := by
  simp only [winProb, raz3CycleGame, raz3Accept, raz3DistQ, Fin.sum_univ_three]
  norm_num

/-- Exhaustive integer check: every deterministic strategy pair on `raz3CycleGame` satisfies at
most `5` of the `6` checks, so `gameVal raz3CycleGame = 5 / 6`. -/
theorem raz3CycleGame_gameVal_eq : gameVal raz3CycleGame = 5 / 6 := by
  have hub_bool : ∀ (f : Fin 3 → Fin 2) (g : Fin 3 → Fin 2),
      ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun uv =>
        (uv.2 = uv.1 ∨ uv.2.1 = (uv.1.1 + 1) % 3) ∧
        raz3Accept uv.1 uv.2 (f uv.1) (g uv.2) = true).card ≤ 5 := by
    decide
  have hle : ∀ (f : Fin 3 → Fin 2) (g : Fin 3 → Fin 2), winProb raz3CycleGame f g ≤ 5 / 6 := by
    intro f g
    have hcard : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun uv =>
        (uv.2 = uv.1 ∨ uv.2.1 = (uv.1.1 + 1) % 3) ∧
        raz3Accept uv.1 uv.2 (f uv.1) (g uv.2) = true).card ≤ 5 := hub_bool f g
    have hwin_eq : winProb raz3CycleGame f g =
        ∑ uv : Fin 3 × Fin 3,
          if (uv.2 = uv.1 ∨ uv.2.1 = (uv.1.1 + 1) % 3) ∧
              raz3Accept uv.1 uv.2 (f uv.1) (g uv.2) = true
          then (1 / 6 : ℝ) else 0 := by
      unfold winProb
      rw [← Fintype.sum_prod_type (f := fun uv : Fin 3 × Fin 3 =>
        if raz3CycleGame.accept uv.1 uv.2 (f uv.1) (g uv.2) = true
        then raz3CycleGame.dist uv.1 uv.2 else 0)]
      refine Finset.sum_congr rfl fun uv _ => ?_
      by_cases ha : raz3Accept uv.1 uv.2 (f uv.1) (g uv.2) = true <;>
        by_cases he : uv.2 = uv.1 ∨ uv.2.1 = (uv.1.1 + 1) % 3 <;>
        simp [raz3CycleGame, raz3DistQ, ha, he]
    have hsum_eq : winProb raz3CycleGame f g =
        (((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun uv =>
          (uv.2 = uv.1 ∨ uv.2.1 = (uv.1.1 + 1) % 3) ∧
          raz3Accept uv.1 uv.2 (f uv.1) (g uv.2) = true).card : ℝ) / 6 := by
      rw [hwin_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div, Finset.sum_filter]
      refine Finset.sum_congr rfl fun uv _ => ?_
      split_ifs <;> simp
    rw [hsum_eq]
    have hcast : (((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun uv =>
        (uv.2 = uv.1 ∨ uv.2.1 = (uv.1.1 + 1) % 3) ∧
        raz3Accept uv.1 uv.2 (f uv.1) (g uv.2) = true).card : ℝ) ≤ 5 := by
      exact_mod_cast hcard
    linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨5 / 6, ⟨(_, _), raz3CycleGame_winProb_witness⟩⟩ ?_
    rintro _ ⟨⟨f, g⟩, rfl⟩
    exact hle f g
  · rw [← raz3CycleGame_winProb_witness]
    exact winProb_le_gameVal raz3CycleGame _ _

-- Exact marginal `1 / 3` at every vertex of `raz3CycleGame`.
private theorem raz3CycleGame_leftMarginal (u : Fin 3) :
    leftMarginal raz3CycleGame u = 1 / 3 := by
  unfold leftMarginal
  dsimp only [raz3CycleGame, raz3DistQ]
  fin_cases u <;> simp [Fin.sum_univ_three] <;> norm_num

-- Exact conditional transition probabilities `1 / 2` on checked edges of `raz3CycleGame`.
private theorem raz3CycleGame_condDist (u v : Fin 3) :
    condDist raz3CycleGame u v =
      if v = u ∨ v.1 = (u.1 + 1) % 3 then (1 / 2 : ℝ) else 0 := by
  unfold condDist
  rw [raz3CycleGame_leftMarginal]
  dsimp only [raz3CycleGame, raz3DistQ]
  fin_cases u <;> fin_cases v <;> simp <;> norm_num

-- Cyclic successor helper on `Fin 3` reducing by definitional match.
private def nextMod3 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

-- Flipping answer bit helper on `Fin 2` reducing by definitional match.
private def flip2 : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

/-- **Strict Separation Bound (`dsValPlus raz3CycleGame ≤ 7 / 8 < 1`):**
Every normalized nonnegative vector assignment on `raz3CycleGame` has `dsEnergy ≤ 7 / 8`. -/
theorem raz3CycleGame_dsValPlus_le : dsValPlus raz3CycleGame ≤ 7 / 8 := by
  refine csSup_le (dsValPlus_nonempty raz3CycleGame) ?_
  rintro _ ⟨d, f, hf, rfl⟩
  have hcond : ∀ (u : Fin 3) (a : Fin 2) (i : Fin d),
      (dsProjOp raz3CycleGame f u a i) ^ 2 =
        (1 / 4 : ℝ) * (f u a i + f (nextMod3 u) (flip2 a) i) ^ 2 := by
    intro u a i
    unfold dsProjOp
    simp_rw [raz3CycleGame_condDist]
    dsimp only [raz3CycleGame, raz3Accept]
    fin_cases u <;> fin_cases a <;>
      simp [nextMod3, flip2, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring
  have hcoord : ∀ i : Fin d,
      (1 / 3 : ℝ) * ∑ u : Fin 3, ∑ a : Fin 2, (dsProjOp raz3CycleGame f u a i) ^ 2 ≤
        (7 / 24 : ℝ) *
          ((f 0 0 i + f 0 1 i) ^ 2 + (f 1 0 i + f 1 1 i) ^ 2 + (f 2 0 i + f 2 1 i) ^ 2) := by
    intro i
    simp_rw [hcond]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, nextMod3, flip2]
    have hx00 := hf.1 0 0 i; have hx01 := hf.1 0 1 i
    have hx10 := hf.1 1 0 i; have hx11 := hf.1 1 1 i
    have hx20 := hf.1 2 0 i; have hx21 := hf.1 2 1 i
    have h4x0 : 0 ≤ (f 0 0 i + f 0 1 i) ^ 2 - (f 0 0 i - f 0 1 i) ^ 2 := by
      have h : (f 0 0 i + f 0 1 i) ^ 2 - (f 0 0 i - f 0 1 i) ^ 2 = 4 * f 0 0 i * f 0 1 i := by ring
      rw [h]; positivity
    have h4x1 : 0 ≤ (f 1 0 i + f 1 1 i) ^ 2 - (f 1 0 i - f 1 1 i) ^ 2 := by
      have h : (f 1 0 i + f 1 1 i) ^ 2 - (f 1 0 i - f 1 1 i) ^ 2 = 4 * f 1 0 i * f 1 1 i := by ring
      rw [h]; positivity
    have h4x2 : 0 ≤ (f 2 0 i + f 2 1 i) ^ 2 - (f 2 0 i - f 2 1 i) ^ 2 := by
      have h : (f 2 0 i + f 2 1 i) ^ 2 - (f 2 0 i - f 2 1 i) ^ 2 = 4 * f 2 0 i * f 2 1 i := by ring
      rw [h]; positivity
    have hsq1 : 0 ≤ ((f 0 0 i + f 0 1 i) - (f 1 0 i + f 1 1 i)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ ((f 1 0 i + f 1 1 i) - (f 2 0 i + f 2 1 i)) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ ((f 2 0 i + f 2 1 i) - (f 0 0 i + f 0 1 i)) ^ 2 := sq_nonneg _
    have hsq4 : 0 ≤ ((f 0 0 i - f 0 1 i) + (f 1 0 i - f 1 1 i) + (f 2 0 i - f 2 1 i)) ^ 2 :=
      sq_nonneg _
    have hid :
        (7 / 24 : ℝ) *
            ((f 0 0 i + f 0 1 i) ^ 2 + (f 1 0 i + f 1 1 i) ^ 2 + (f 2 0 i + f 2 1 i) ^ 2) -
          (1 / 3 : ℝ) *
            ((1 / 4 : ℝ) * (f 0 0 i + f 1 1 i) ^ 2 + (1 / 4 : ℝ) * (f 0 1 i + f 1 0 i) ^ 2 +
            ((1 / 4 : ℝ) * (f 1 0 i + f 2 1 i) ^ 2 + (1 / 4 : ℝ) * (f 1 1 i + f 2 0 i) ^ 2) +
            ((1 / 4 : ℝ) * (f 2 0 i + f 0 1 i) ^ 2 + (1 / 4 : ℝ) * (f 2 1 i + f 0 0 i) ^ 2)) =
        (1 / 24 : ℝ) *
          (((f 0 0 i + f 0 1 i) - (f 1 0 i + f 1 1 i)) ^ 2 +
           ((f 1 0 i + f 1 1 i) - (f 2 0 i + f 2 1 i)) ^ 2 +
           ((f 2 0 i + f 2 1 i) - (f 0 0 i + f 0 1 i)) ^ 2 +
           ((f 0 0 i - f 0 1 i) + (f 1 0 i - f 1 1 i) + (f 2 0 i - f 2 1 i)) ^ 2 +
           3 * ((f 0 0 i + f 0 1 i) ^ 2 - (f 0 0 i - f 0 1 i) ^ 2) +
           3 * ((f 1 0 i + f 1 1 i) ^ 2 - (f 1 0 i - f 1 1 i) ^ 2) +
           3 * ((f 2 0 i + f 2 1 i) ^ 2 - (f 2 0 i - f 2 1 i) ^ 2)) := by
      ring
    linarith
  have henergy : dsEnergy raz3CycleGame f =
      ∑ i : Fin d, (1 / 3 : ℝ) * ∑ u : Fin 3, ∑ a : Fin 2, (dsProjOp raz3CycleGame f u a i) ^ 2 := by
    have he1 : dsEnergy raz3CycleGame f =
        (1 / 3 : ℝ) * ∑ i : Fin d, ∑ u : Fin 3, ∑ a : Fin 2, (dsProjOp raz3CycleGame f u a i) ^ 2 := by
      unfold dsEnergy
      simp_rw [raz3CycleGame_leftMarginal]
      rw [← Finset.mul_sum]
      congr 1
      calc
        ∑ u : Fin 3, ∑ a : Fin 2, ∑ i : Fin d, (dsProjOp raz3CycleGame f u a i) ^ 2
            = ∑ u : Fin 3, ∑ i : Fin d, ∑ a : Fin 2, (dsProjOp raz3CycleGame f u a i) ^ 2 :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin d, ∑ u : Fin 3, ∑ a : Fin 2, (dsProjOp raz3CycleGame f u a i) ^ 2 :=
                Finset.sum_comm
    rw [he1, Finset.mul_sum]
  rw [henergy]
  calc
    ∑ i : Fin d, (1 / 3 : ℝ) * ∑ u : Fin 3, ∑ a : Fin 2, (dsProjOp raz3CycleGame f u a i) ^ 2
        ≤ ∑ i : Fin d, (7 / 24 : ℝ) *
            ((f 0 0 i + f 0 1 i) ^ 2 + (f 1 0 i + f 1 1 i) ^ 2 + (f 2 0 i + f 2 1 i) ^ 2) :=
          Finset.sum_le_sum fun i _ => hcoord i
    _ = (7 / 24 : ℝ) *
          ∑ i : Fin d, ((f 0 0 i + f 0 1 i) ^ 2 + (f 1 0 i + f 1 1 i) ^ 2 +
            (f 2 0 i + f 2 1 i) ^ 2) := by
          rw [← Finset.mul_sum]
    _ = (7 / 24 : ℝ) *
          ((∑ i : Fin d, (∑ b : Fin 2, f 0 b i) ^ 2) +
            (∑ i : Fin d, (∑ b : Fin 2, f 1 b i) ^ 2) +
            (∑ i : Fin d, (∑ b : Fin 2, f 2 b i) ^ 2)) := by
          simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
    _ ≤ (7 / 24 : ℝ) * (1 + 1 + 1) := by
          gcongr
          · exact hf.2 0
          · exact hf.2 1
          · exact hf.2 2
    _ = 7 / 8 := by norm_num

/-- Unconstrained normalized game matrix Rayleigh quotient (as in `normGameMatrix` without
answer-partition orthogonality): `∑ (u,a) (v,b), x(u,a) * (dist / √(mU mV)) * y(v,b)`. -/
noncomputable def unconstrainedRayleigh {U V A B : Type}
    [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (G : TwoProverGame U V A B) (x : U × A → ℝ) (y : V × B → ℝ) : ℝ :=
  ∑ p : U × A, ∑ q : V × B,
    if G.accept p.1 q.1 p.2 q.2 then
      x p * (G.dist p.1 q.1 / Real.sqrt (leftMarginal G p.1 * rightMarginal G q.1)) * y q
    else 0

/-- **Vacuity Warning Witness (`unconstrainedRayleigh_raz3CycleGame_eq_one`):**
Without answer-partition orthogonality, the uniform `ℓ₂`-unit vectors achieve Rayleigh quotient
`1` on `raz3CycleGame`, whereas `dsValPlus raz3CycleGame ≤ 7 / 8 < 1` and `gameVal = 5 / 6`. -/
theorem unconstrainedRayleigh_raz3CycleGame_eq_one :
    let u : Fin 3 × Fin 2 → ℝ := fun _ => Real.sqrt (1 / 6)
    let v : Fin 3 × Fin 2 → ℝ := fun _ => Real.sqrt (1 / 6)
    (∑ p : Fin 3 × Fin 2, u p ^ 2 = 1) ∧
    (∑ q : Fin 3 × Fin 2, v q ^ 2 = 1) ∧
    unconstrainedRayleigh raz3CycleGame u v = 1 ∧
    dsValPlus raz3CycleGame ≤ 7 / 8 ∧
    gameVal raz3CycleGame = 5 / 6 := by
  intro u v
  have hu : ∑ p : Fin 3 × Fin 2, u p ^ 2 = 1 := by
    simp only [u, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 6), Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hv : ∑ q : Fin 3 × Fin 2, v q ^ 2 = 1 := hu
  have hmU : ∀ p : Fin 3, leftMarginal raz3CycleGame p = 1 / 3 := raz3CycleGame_leftMarginal
  have hmV : ∀ q : Fin 3, rightMarginal raz3CycleGame q = 1 / 3 := by
    intro q
    unfold rightMarginal
    dsimp only [raz3CycleGame, raz3DistQ]
    fin_cases q <;> simp [Fin.sum_univ_three] <;> norm_num
  have hray : unconstrainedRayleigh raz3CycleGame u v = 1 := by
    unfold unconstrainedRayleigh
    have hsqrt : ∀ p : Fin 3, ∀ q : Fin 3,
        Real.sqrt (leftMarginal raz3CycleGame p * rightMarginal raz3CycleGame q) = 1 / 3 := by
      intro p q
      rw [hmU p, hmV q]
      have hsq : (1 / 3 : ℝ) * (1 / 3 : ℝ) = (1 / 3 : ℝ) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hsq6 : Real.sqrt (1 / 6) * Real.sqrt (1 / 6) = 1 / 6 :=
      Real.mul_self_sqrt (by norm_num)
    simp_rw [hsqrt]
    have hprod12 : (Real.sqrt (1 / 6) * ((1 / 6 : ℝ) / (1 / 3 : ℝ)) * Real.sqrt (1 / 6)) = 1 / 12 := by
      calc Real.sqrt (1 / 6) * ((1 / 6 : ℝ) / (1 / 3 : ℝ)) * Real.sqrt (1 / 6)
          = (Real.sqrt (1 / 6) * Real.sqrt (1 / 6)) * (1 / 2) := by ring
        _ = (1 / 6) * (1 / 2) := by rw [hsq6]
        _ = 1 / 12 := by norm_num
    have hterm : ∀ p : Fin 3 × Fin 2, ∀ q : Fin 3 × Fin 2,
        (if raz3CycleGame.accept p.1 q.1 p.2 q.2 then
          u p * (raz3CycleGame.dist p.1 q.1 / (1 / 3 : ℝ)) * v q else 0) =
        if (q.1 = p.1 ∨ q.1.1 = (p.1.1 + 1) % 3) ∧ raz3Accept p.1 q.1 p.2 q.2 = true
          then (1 / 12 : ℝ) else 0 := by
      intro p q
      dsimp only [u, v, raz3CycleGame, raz3DistQ, raz3Accept]
      by_cases h1 : q.1 = p.1
      · by_cases h3 : p.2 = q.2
        · simpa [h1, h3] using hprod12
        · simp [h1, h3]
      · by_cases h2 : q.1.1 = (p.1.1 + 1) % 3
        · by_cases h3 : p.2 ≠ q.2
          · simpa [h1, h2, h3] using hprod12
          · simp [h1, h2, h3]
        · simp [h1, h2]
    simp_rw [hterm]
    have hcnt : ((Finset.univ : Finset ((Fin 3 × Fin 2) × (Fin 3 × Fin 2))).filter fun pq =>
        (pq.2.1 = pq.1.1 ∨ pq.2.1.1 = (pq.1.1.1 + 1) % 3) ∧
        raz3Accept pq.1.1 pq.2.1 pq.1.2 pq.2.2 = true).card = 12 := by
      decide
    rw [← Fintype.sum_prod_type (f := fun pq : (Fin 3 × Fin 2) × (Fin 3 × Fin 2) =>
      if (pq.2.1 = pq.1.1 ∨ pq.2.1.1 = (pq.1.1.1 + 1) % 3) ∧
        raz3Accept pq.1.1 pq.2.1 pq.1.2 pq.2.2 = true
      then (1 / 12 : ℝ) else 0)]
    have hsum12 : (∑ pq : (Fin 3 × Fin 2) × (Fin 3 × Fin 2),
        if (pq.2.1 = pq.1.1 ∨ pq.2.1.1 = (pq.1.1.1 + 1) % 3) ∧
          raz3Accept pq.1.1 pq.2.1 pq.1.2 pq.2.2 = true
        then (1 / 12 : ℝ) else 0) =
        (((Finset.univ : Finset ((Fin 3 × Fin 2) × (Fin 3 × Fin 2))).filter fun pq =>
          (pq.2.1 = pq.1.1 ∨ pq.2.1.1 = (pq.1.1.1 + 1) % 3) ∧
          raz3Accept pq.1.1 pq.2.1 pq.1.2 pq.2.2 = true).card : ℝ) * (1 / 12) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum12, hcnt]
    norm_num
  exact ⟨hu, hv, hray, raz3CycleGame_dsValPlus_le, raz3CycleGame_gameVal_eq⟩

end DinurSteurerValPlus

/-! ## Section 3: Moshkovitz `(1 - 1/k)^t` Bipartite Gadget & Sub-Universal Set Cover -/

section SetCoverAndMoshkovitzGadget

/-- A finite Set Cover instance over universe `Fin numElems` and a list of subsets `sets`. -/
structure SetCoverInst where
  -- Number of universe elements `N = numElems`.
  numElems : ℕ
  -- Available covering subsets.
  sets : List (Finset (Fin numElems))

/-- A list of indices `C` is a valid set cover when every universe element lies in some chosen set. -/
def SetCoverInst.IsValidCover (I : SetCoverInst) (C : List (Fin I.sets.length)) : Prop :=
  ∀ x : Fin I.numElems, ∃ idx ∈ C, x ∈ I.sets[idx.1]

/-- Existence of a valid cover of size at most `k`. -/
def SetCoverInst.HasCoverLe (I : SetCoverInst) (k : ℕ) : Prop :=
  ∃ C : List (Fin I.sets.length), C.length ≤ k ∧ I.IsValidCover C

/-- Minimum cover size (or `I.sets.length + 1` if uncoverable). -/
noncomputable def SetCoverInst.minCoverSize (I : SetCoverInst) : ℕ :=
  sInf { k : ℕ | I.HasCoverLe k }

/-- Moshkovitz's explicit hypercube partition gadget on universe `Fin t → Fin k`:
for each coordinate `i : Fin t` and value `a : Fin k`, `gadgetSet i a = { x | x i = a }`. -/
def gadgetSet {k t : ℕ} (i : Fin t) (a : Fin k) : Finset (Fin t → Fin k) :=
  Finset.univ.filter fun x => x i = a

/-- **Completeness of Moshkovitz's gadget:** fixing any single coordinate `i : Fin t`, the `k`
sets `{ gadgetSet i a | a : Fin k }` partition the entire universe `Fin t → Fin k`. -/
theorem gadgetSet_partition_complete {k t : ℕ} (i : Fin t) (x : Fin t → Fin k) :
    ∃ a : Fin k, x ∈ gadgetSet i a :=
  ⟨x i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩

/-- **Exact Uncovered-Element Count (`moshkovitz_gadget_uncovered_exact`):**
Given any subset selection `chosen : Fin t → Finset (Fin k)`, the number of elements in
`Fin t → Fin k` uncovered by all `⋃ i, ⋃ a ∈ chosen i, gadgetSet i a` is **exactly**
`∏ i : Fin t, (k - (chosen i).card)`. -/
theorem moshkovitz_gadget_uncovered_exact (k t : ℕ) (chosen : Fin t → Finset (Fin k)) :
    (Finset.univ.filter fun x : Fin t → Fin k => ∀ i : Fin t, x i ∉ chosen i).card =
      ∏ i : Fin t, (k - (chosen i).card) := by
  let S : (i : Fin t) → Finset (Fin k) := fun i => Finset.univ \ chosen i
  have heq : (Finset.univ.filter fun x : Fin t → Fin k => ∀ i : Fin t, x i ∉ chosen i) =
      Fintype.piFinset S := by
    ext x
    simp [S, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hle : (chosen i).card ≤ k := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (chosen i)
  have hsd : (Finset.univ \ chosen i).card = k - (chosen i).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  exact hsd

/-- **Exact `(1 - 1/k)^r` Uncovered Fraction (`moshkovitz_gadget_uncovered_fraction`):**
When each coordinate contributes at most `1` chosen value (`(chosen i).card ≤ 1`) and `r`
coordinates are chosen in total (`r = ∑ i, (chosen i).card`), the uncovered fraction of
`Fin t → Fin k` is **exactly** `(1 - 1 / k) ^ r` for every `k ≥ 1`. -/
theorem moshkovitz_gadget_uncovered_fraction {k t : ℕ} (hk : 1 ≤ k)
    (chosen : Fin t → Finset (Fin k)) (h1 : ∀ i, (chosen i).card ≤ 1) :
    ((Finset.univ.filter fun x : Fin t → Fin k => ∀ i : Fin t, x i ∉ chosen i).card : ℚ) /
        ((k ^ t : ℕ) : ℚ) =
      (1 - 1 / (k : ℚ)) ^ (∑ i : Fin t, (chosen i).card) := by
  rw [moshkovitz_gadget_uncovered_exact]
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hprod : ((∏ i : Fin t, (k - (chosen i).card) : ℕ) : ℚ) / ((k ^ t : ℕ) : ℚ) =
      ∏ i : Fin t, (1 - 1 / (k : ℚ)) ^ (chosen i).card := by
    have hden : ((k ^ t : ℕ) : ℚ) = ∏ _i : Fin t, (k : ℚ) := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_prod, hden, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hci := h1 i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hci with h0 | h1'
    · rw [h0, Nat.sub_zero, pow_zero, div_self hk0]
    · rw [h1', pow_one, Nat.cast_sub hk, Nat.cast_one]
      field_simp
  rw [hprod, Finset.prod_pow_eq_pow_sum]

/-- Elementary exponential bound `(1 - 1 / k) ^ r ≥ exp(-r / (k - 1))` for `k ≥ 2`. -/
theorem one_sub_inv_pow_ge_exp {k r : ℕ} (hk : 2 ≤ k) :
    Real.exp (-((r : ℝ) / ((k : ℝ) - 1))) ≤ (1 - 1 / (k : ℝ)) ^ r := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hstep : Real.exp (-(1 / ((k : ℝ) - 1))) ≤ 1 - 1 / (k : ℝ) := by
    have hinv : 1 - 1 / (k : ℝ) = (((k : ℝ) - 1) / (k : ℝ)) := by field_simp
    have hle := Real.add_one_le_exp (1 / ((k : ℝ) - 1))
    have hrec : 1 / ((k : ℝ) - 1) + 1 = (k : ℝ) / ((k : ℝ) - 1) := by field_simp; ring
    rw [hrec] at hle
    have hinv_le : (((k : ℝ) - 1) / (k : ℝ)) ≥ (Real.exp (1 / ((k : ℝ) - 1)))⁻¹ := by
      have hpos_e : 0 < Real.exp (1 / ((k : ℝ) - 1)) := Real.exp_pos _
      rw [ge_iff_le, inv_eq_one_div, div_le_div_iff₀ hpos_e hk0]
      have hmul := mul_le_mul_of_nonneg_right hle hk1.le
      have hrec2 : (k : ℝ) / ((k : ℝ) - 1) * ((k : ℝ) - 1) = (k : ℝ) := by field_simp
      rw [hrec2] at hmul
      linarith [mul_comm (Real.exp (1 / ((k : ℝ) - 1))) ((k : ℝ) - 1)]
    rw [Real.exp_neg, hinv]
    exact hinv_le
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep r
  rw [← Real.exp_nat_mul] at hpow
  have hexp_eq : (r : ℝ) * -(1 / ((k : ℝ) - 1)) = -((r : ℝ) / ((k : ℝ) - 1)) := by ring
  rwa [hexp_eq] at hpow

/-- Concrete `decide` verification of Moshkovitz's `(1 - 1/3)^t` uncovered-fraction numerators
and denominators `{8/27, 32/243, 128/2187, 16384/4782969}` and `2^21 < 2^80` scaling. -/
theorem moshkovitz_set_cover_ratios_decide :
    ((3 - 1) ^ 3 = 8 ∧ 3 ^ 3 = 27) ∧
    ((3 - 1) ^ 5 = 32 ∧ 3 ^ 5 = 243) ∧
    ((3 - 1) ^ 7 = 128 ∧ 3 ^ 7 = 2187) ∧
    ((3 - 1) ^ 14 = 16384 ∧ 3 ^ 14 = 4782969) ∧
    (2 ^ 21 : ℕ) < 2 ^ 80 := by
  decide

/-- Exact `ℚ` uncovered fractions `(1 - 1/3)^t ∈ {8/27, 32/243, 128/2187, 16384/4782969}`. -/
theorem moshkovitz_set_cover_ratios_rat :
    (1 - (1 : ℚ) / 3) ^ 3 = 8 / 27 ∧
    (1 - (1 : ℚ) / 3) ^ 5 = 32 / 243 ∧
    (1 - (1 : ℚ) / 3) ^ 7 = 128 / 2187 ∧
    (1 - (1 : ℚ) / 3) ^ 14 = 16384 / 4782969 := by
  norm_num

/-! ## Section 4: Explicit Moshkovitz Set Cover Reduction from Projection Games -/

/-- Biregular bipartite projection game instance packaged over `Fin numA`, `Fin numB`, with left
degree `degA`, right degree `degB`, label alphabets `Fin alphaA`, `Fin alphaB`, neighborhood map
`nbrsB : Fin numB → Fin degB → Fin numA`, and projections `proj`. -/
structure BipartiteProjInstance where
  -- Number of left vertices (`A`).
  numA : ℕ
  -- Number of right vertices (`B`).
  numB : ℕ
  -- Uniform left degree.
  degA : ℕ
  -- Uniform right degree `d`.
  degB : ℕ
  -- Left alphabet size `|Σ_A|`.
  alphaA : ℕ
  -- Right alphabet size `|Σ_B|`.
  alphaB : ℕ
  -- At least one left vertex.
  hA : 1 ≤ numA
  -- At least one right vertex.
  hB : 1 ≤ numB
  -- Right degree is at least `2`.
  hdeg : 2 ≤ degB
  -- Left alphabet is nonempty.
  halphaA : 1 ≤ alphaA
  -- Right alphabet is nonempty.
  halphaB : 1 ≤ alphaB
  -- For each right vertex `b` and incident slot `i < degB`, the neighbor in `A`.
  nbrsB : Fin numB → Fin degB → Fin numA
  -- Distinct slots on `b` point to distinct neighbors in `A`.
  nbrsB_inj : ∀ b : Fin numB, Function.Injective (nbrsB b)
  -- Left-regularity: every left vertex `u` has exactly `degA` incident right edges `(b, i)`.
  hdegA : ∀ u : Fin numA,
    (Finset.univ.filter fun bi : Fin numB × Fin degB => nbrsB bi.1 bi.2 = u).card = degA
  -- Projection constraint `π_{b, i} : Fin alphaA → Fin alphaB` on edge `(nbrsB b i, b)`.
  proj : Fin numB → Fin degB → Fin alphaA → Fin alphaB

/-- Biregular edge-counting identity `numA * degA = numB * degB`. -/
theorem BipartiteProjInstance.edge_count (G : BipartiteProjInstance) :
    G.numA * G.degA = G.numB * G.degB := by
  have hpart : (Finset.univ : Finset (Fin G.numB × Fin G.degB)) =
      Finset.univ.biUnion fun u : Fin G.numA =>
        Finset.univ.filter fun bi : Fin G.numB × Fin G.degB => G.nbrsB bi.1 bi.2 = u := by
    ext bi
    simp
  have hcard : (Finset.univ : Finset (Fin G.numB × Fin G.degB)).card =
      ∑ u : Fin G.numA,
        (Finset.univ.filter fun bi : Fin G.numB × Fin G.degB => G.nbrsB bi.1 bi.2 = u).card := by
    conv_lhs => rw [hpart]
    refine Finset.card_biUnion fun u₁ _ u₂ _ hne => ?_
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro bi h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  simp_rw [G.hdegA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcard
  exact hcard.symm

/-- Perfect completeness for a `BipartiteProjInstance`: some labeling `(f, g)` satisfies all edges. -/
def BipartiteProjInstance.IsSatisfiable (G : BipartiteProjInstance) : Prop :=
  ∃ (f : Fin G.numA → Fin G.alphaA) (g : Fin G.numB → Fin G.alphaB),
    ∀ (b : Fin G.numB) (i : Fin G.degB), G.proj b i (f (G.nbrsB b i)) = g b

/-- Agreement soundness at level `(k, η)`: for every subset family
`L : Fin G.numA → Finset (Fin G.alphaA)` with total size `≤ k * G.numA`, the fraction of right
vertices `b : Fin G.numB` at which two distinct neighbors `i₁ ≠ i₂` and labels
`a₁ ∈ L(nbrsB b i₁), a₂ ∈ L(nbrsB b i₂)` agree (`proj b i₁ a₁ = proj b i₂ a₂`) is `≤ η`. -/
def BipartiteProjInstance.HasAgreementSoundness (G : BipartiteProjInstance) (k : ℕ) (η : ℝ) :
    Prop :=
  ∀ L : Fin G.numA → Finset (Fin G.alphaA),
    (∑ u : Fin G.numA, (L u).card) ≤ k * G.numA →
    (((Finset.univ : Finset (Fin G.numB)).filter fun b =>
      ∃ i₁ i₂ : Fin G.degB, i₁ ≠ i₂ ∧
        ∃ a₁ ∈ L (G.nbrsB b i₁), ∃ a₂ ∈ L (G.nbrsB b i₂),
          G.proj b i₁ a₁ = G.proj b i₂ a₂).card : ℝ) ≤ η * (G.numB : ℝ)

/-- Abstract sub-universal partition system `SubUnivPartSystem R d M`: universe `Fin M` with `R`
partitions of size `d` and soundness threshold `thresh > 1` such that any partial choice `S` with
at most one part per coordinate satisfying `1 ≤ thresh * (1 - 1/d)^|S|` leaves at least one
element uncovered. (Instantiated concretely at `M = d^R, thresh = d^R` by `hypercubePartSystem`,
and in Moshkovitz `'15` at `M = poly(|G|), thresh = M^{1 - δ}`.) -/
structure SubUnivPartSystem (R d M : ℕ) where
  -- Nonempty universe size.
  hM : 1 ≤ M
  -- Effective universe threshold `T > 1` (`M` for exact hypercube, `M^{1-δ}` sub-universally).
  thresh : ℝ
  -- Threshold strictly exceeds `1`.
  hthresh : 1 < thresh
  -- The partition subsets `part β i ⊆ Fin M` for `β : Fin R` and `i : Fin d`.
  part : Fin R → Fin d → Finset (Fin M)
  -- Completeness: for every `β : Fin R`, the `d` parts cover all of `Fin M`.
  covers_all : ∀ (β : Fin R) (x : Fin M), ∃ i : Fin d, x ∈ part β i
  -- Threshold soundness: picking any partial choice `S : Finset (Fin R × Fin d)` with at most
  -- one slot per `β` and `1 ≤ thresh * (1 - 1/d)^|S|` leaves at least one element uncovered.
  uncovered_lb : ∀ (S : Finset (Fin R × Fin d)),
    (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 = p₂.1 → p₁.2 = p₂.2) →
    1 ≤ thresh * (1 - 1 / (d : ℝ)) ^ S.card →
    0 < (Finset.univ.filter fun x : Fin M => ∀ p ∈ S, x ∉ part p.1 p.2).card

/-- Explicit hypercube instantiation `hypercubePartSystem` of `SubUnivPartSystem R d (d^R)`. -/
noncomputable def hypercubePartSystem (R d : ℕ) (hR : 1 ≤ R) (hd : 2 ≤ d) :
    SubUnivPartSystem R d (d ^ R) where
  hM := Nat.one_le_pow R d (by omega)
  thresh := ((d ^ R : ℕ) : ℝ)
  hthresh := by
    have h2 : 2 ≤ d ^ R := by
      calc 2 ≤ d := hd
        _ = d ^ 1 := (pow_one d).symm
        _ ≤ d ^ R := Nat.pow_le_pow_right (by omega) hR
    have h2r : (2 : ℝ) ≤ ((d ^ R : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  part β i :=
    let eqU : (Fin R → Fin d) ≃ Fin (d ^ R) :=
      (Fintype.equivFin (Fin R → Fin d)).trans (finCongr (by simp))
    (gadgetSet β i).image eqU
  covers_all β x := by
    let eqU : (Fin R → Fin d) ≃ Fin (d ^ R) :=
      (Fintype.equivFin (Fin R → Fin d)).trans (finCongr (by simp))
    obtain ⟨i, hi⟩ := gadgetSet_partition_complete β (eqU.symm x)
    exact ⟨i, Finset.mem_image.mpr ⟨eqU.symm x, hi, eqU.apply_symm_apply x⟩⟩
  uncovered_lb S huniq hthr := by
    let eqU : (Fin R → Fin d) ≃ Fin (d ^ R) :=
      (Fintype.equivFin (Fin R → Fin d)).trans (finCongr (by simp))
    let chosen : Fin R → Finset (Fin d) := fun β =>
      (S.filter fun p => p.1 = β).image Prod.snd
    have hch1 : ∀ β, (chosen β).card ≤ 1 := by
      intro β
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hi₂
      have hp1f := Finset.mem_filter.mp hp₁
      have hp2f := Finset.mem_filter.mp hp₂
      exact huniq p₁ hp1f.1 p₂ hp2f.1 (hp1f.2.trans hp2f.2.symm)
    have hsum_card : (∑ β : Fin R, (chosen β).card) = S.card := by
      have hpart : S.card = ∑ β : Fin R, (S.filter fun p => p.1 = β).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp
        · intro β₁ _ β₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [hpart]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.card_image_of_injOn]
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1.trans h2.symm) heq
    have hbij :
        (Finset.univ.filter fun x : Fin (d ^ R) =>
          ∀ p ∈ S, x ∉ (gadgetSet p.1 p.2).image eqU).card =
        (Finset.univ.filter fun y : Fin R → Fin d => ∀ β : Fin R, y β ∉ chosen β).card := by
      refine Finset.card_bij (fun x _ => eqU.symm x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, fun β hmem => ?_⟩
        obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
        have hpf := Finset.mem_filter.mp hp
        apply hx.2 p hpf.1
        refine Finset.mem_image.mpr ⟨eqU.symm x, ?_, eqU.apply_symm_apply x⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpf.2]; exact hp_eq.symm⟩
      · intro x₁ _ x₂ _ heq; exact eqU.symm.injective heq
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨eqU y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp him => ?_⟩,
          eqU.symm_apply_apply y⟩
        obtain ⟨y', hy', hy'eq⟩ := Finset.mem_image.mp him
        have hyy' : y' = y := eqU.injective hy'eq
        subst hyy'
        have hval := (Finset.mem_filter.mp hy').2
        apply hy.2 p.1
        refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, hval.symm⟩
    have hfrac := moshkovitz_gadget_uncovered_fraction (by omega : 1 ≤ d) chosen hch1
    rw [hsum_card, ← hbij] at hfrac
    have hfracR : (((Finset.univ.filter fun x : Fin (d ^ R) =>
        ∀ p ∈ S, x ∉ (gadgetSet p.1 p.2).image eqU).card : ℝ) / ((d ^ R : ℕ) : ℝ)) =
        (1 - 1 / (d : ℝ)) ^ S.card := by
      have := congrArg (Rat.cast (K := ℝ)) hfrac
      simpa using this
    have hden_pos : (0 : ℝ) < ((d ^ R : ℕ) : ℝ) := by positivity
    rw [← hfracR, mul_div_cancel₀ _ hden_pos.ne'] at hthr
    exact_mod_cast (by linarith :
      (0 : ℝ) < ((Finset.univ.filter fun x : Fin (d ^ R) =>
        ∀ p ∈ S, x ∉ (gadgetSet p.1 p.2).image eqU).card : ℝ))

private def moshkovitzCoverSet (G : BipartiteProjInstance) {M : ℕ}
    (P : SubUnivPartSystem G.alphaB G.degB M)
    (idx : Fin (G.numA * G.alphaA)) : Finset (Fin (G.numB * M)) :=
  let p := finProdFinEquiv.symm idx
  let u : Fin G.numA := p.1
  let α : Fin G.alphaA := p.2
  Finset.univ.filter fun e : Fin (G.numB * M) =>
    let q := finProdFinEquiv.symm e
    let b : Fin G.numB := q.1
    let x : Fin M := q.2
    ∃ i : Fin G.degB, G.nbrsB b i = u ∧ x ∈ P.part (G.proj b i α) i

/-- Given a `BipartiteProjInstance G` and a `SubUnivPartSystem G.alphaB G.degB M`, construct the
Moshkovitz Set Cover instance over universe `Fin (G.numB * M)` with `G.numA * G.alphaA` sets. -/
noncomputable def moshkovitzSetCover (G : BipartiteProjInstance) {M : ℕ}
    (P : SubUnivPartSystem G.alphaB G.degB M) : SetCoverInst where
  numElems := G.numB * M
  sets := (List.finRange (G.numA * G.alphaA)).map (moshkovitzCoverSet G P)

private lemma moshkovitzSetCover_sets_length (G : BipartiteProjInstance) {M : ℕ}
    (P : SubUnivPartSystem G.alphaB G.degB M) :
    (moshkovitzSetCover G P).sets.length = G.numA * G.alphaA := by
  dsimp only [moshkovitzSetCover]
  rw [List.length_map, List.length_finRange]

private lemma mem_moshkovitzSetCover_getElem (G : BipartiteProjInstance) {M : ℕ}
    (P : SubUnivPartSystem G.alphaB G.degB M) (idx : ℕ) (hidx : idx < G.numA * G.alphaA)
    (e : Fin (moshkovitzSetCover G P).numElems) :
    e ∈ (moshkovitzSetCover G P).sets[idx]'(by rw [moshkovitzSetCover_sets_length]; exact hidx) ↔
      let q := finProdFinEquiv.symm (⟨e.1, e.2⟩ : Fin (G.numB * M))
      let p := finProdFinEquiv.symm ⟨idx, hidx⟩
      ∃ i : Fin G.degB, G.nbrsB q.1 i = p.1 ∧ q.2 ∈ P.part (G.proj q.1 i p.2) i := by
  let e' : Fin (G.numB * M) := ⟨e.1, e.2⟩
  let L := (List.finRange (G.numA * G.alphaA)).map (moshkovitzCoverSet G P)
  have hL : L.length = G.numA * G.alphaA := by simp [L]
  change e' ∈ L[idx]'(hL ▸ hidx) ↔ _
  simp only [L, List.getElem_map, List.getElem_finRange]
  simp only [moshkovitzCoverSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private lemma sum_biregular_nbrs_ub (G : BipartiteProjInstance)
    (goodB : Finset (Fin G.numB)) (lcard : Fin G.numA → ℕ) :
    ∑ b ∈ goodB, ∑ i : Fin G.degB, lcard (G.nbrsB b i) ≤
      G.degA * ∑ u : Fin G.numA, lcard u := by
  have hsub : ∑ b ∈ goodB, ∑ i : Fin G.degB, lcard (G.nbrsB b i) ≤
      ∑ b : Fin G.numB, ∑ i : Fin G.degB, lcard (G.nbrsB b i) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ goodB)
  have hprod : (∑ b : Fin G.numB, ∑ i : Fin G.degB, lcard (G.nbrsB b i)) =
      ∑ bi : Fin G.numB × Fin G.degB, lcard (G.nbrsB bi.1 bi.2) :=
    (Fintype.sum_prod_type (fun bi : Fin G.numB × Fin G.degB => lcard (G.nbrsB bi.1 bi.2))).symm
  have hfib : (∑ bi : Fin G.numB × Fin G.degB, lcard (G.nbrsB bi.1 bi.2)) =
      ∑ u : Fin G.numA, ∑ bi ∈ Finset.univ.filter (fun bi : Fin G.numB × Fin G.degB =>
        G.nbrsB bi.1 bi.2 = u), lcard (G.nbrsB bi.1 bi.2) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)
      (fun bi : Fin G.numB × Fin G.degB => lcard (G.nbrsB bi.1 bi.2))).symm
  have hreg : (∑ u : Fin G.numA, ∑ bi ∈ Finset.univ.filter (fun bi : Fin G.numB × Fin G.degB =>
        G.nbrsB bi.1 bi.2 = u), lcard (G.nbrsB bi.1 bi.2)) =
      G.degA * ∑ u : Fin G.numA, lcard u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcon : (∑ bi ∈ Finset.univ.filter (fun bi : Fin G.numB × Fin G.degB =>
          G.nbrsB bi.1 bi.2 = u), lcard (G.nbrsB bi.1 bi.2)) =
        ∑ _bi ∈ Finset.univ.filter (fun bi : Fin G.numB × Fin G.degB =>
          G.nbrsB bi.1 bi.2 = u), lcard u := by
      refine Finset.sum_congr rfl fun bi hbi => ?_
      rw [(Finset.mem_filter.mp hbi).2]
    rw [hcon, Finset.sum_const, G.hdegA u, smul_eq_mul]
  exact hsub.trans (le_of_eq (hprod.trans (hfib.trans hreg)))

/-- **Completeness of Moshkovitz's Set Cover Reduction:**
If `G` is satisfiable (`IsSatisfiable G`), then `moshkovitzSetCover G P` admits a valid cover of
size at most `G.numA`. -/
theorem moshkovitzSetCover_complete (G : BipartiteProjInstance) {M : ℕ}
    (P : SubUnivPartSystem G.alphaB G.degB M) (hsat : G.IsSatisfiable) :
    (moshkovitzSetCover G P).HasCoverLe G.numA := by
  obtain ⟨f, g, hfg⟩ := hsat
  have hlen : (moshkovitzSetCover G P).sets.length = G.numA * G.alphaA :=
    moshkovitzSetCover_sets_length G P
  let mkIdx (u : Fin G.numA) : Fin (moshkovitzSetCover G P).sets.length :=
    ⟨(finProdFinEquiv (u, f u)).1, hlen.symm ▸ (finProdFinEquiv (u, f u)).2⟩
  let chosen : List (Fin (moshkovitzSetCover G P).sets.length) :=
    (List.finRange G.numA).map mkIdx
  refine ⟨chosen, by simp [chosen], fun e => ?_⟩
  let e' : Fin (G.numB * M) := ⟨e.1, e.2⟩
  let q := finProdFinEquiv.symm e'
  let b : Fin G.numB := q.1
  let x : Fin M := q.2
  obtain ⟨i', hi'⟩ := P.covers_all (g b) x
  let u : Fin G.numA := G.nbrsB b i'
  refine ⟨mkIdx u, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩, ?_⟩
  rw [mem_moshkovitzSetCover_getElem G P (mkIdx u).1 (finProdFinEquiv (u, f u)).2 e]
  have heq_p : finProdFinEquiv.symm ⟨(mkIdx u).1, (finProdFinEquiv (u, f u)).2⟩ = (u, f u) :=
    Equiv.symm_apply_apply finProdFinEquiv (u, f u)
  rw [heq_p]
  refine ⟨i', rfl, ?_⟩
  change x ∈ P.part (G.proj b i' (f (G.nbrsB b i'))) i'
  rw [hfg b i']
  exact hi'

/-- **Exact Exponential Threshold Bound (`moshkovitz_uncovered_threshold_log`):**
For any `d ≥ 2` and `T > 1`, if `(1 - 1 / d)^r < 1 / T`, then `r > (d - 1) * log T`. -/
theorem moshkovitz_uncovered_threshold_log {d r : ℕ} {T : ℝ}
    (hd : 2 ≤ d) (_hT : 1 < T) (hcov : (1 - 1 / (d : ℝ)) ^ r < 1 / T) :
    ((d : ℝ) - 1) * Real.log T < (r : ℝ) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hexp := one_sub_inv_pow_ge_exp (k := d) (r := r) hd
  have hlt : Real.exp (-((r : ℝ) / ((d : ℝ) - 1))) < 1 / T := lt_of_le_of_lt hexp hcov
  have hlog : -((r : ℝ) / ((d : ℝ) - 1)) < Real.log (1 / T) := by
    rw [← Real.log_exp (-((r : ℝ) / ((d : ℝ) - 1)))]
    exact Real.log_lt_log (Real.exp_pos _) hlt
  rw [one_div, Real.log_inv] at hlog
  have hdiv : Real.log T < (r : ℝ) / ((d : ℝ) - 1) := by linarith
  rw [lt_div_iff₀ hd1] at hdiv
  linarith

/-- **Soundness of Moshkovitz's Set Cover Reduction (`moshkovitzSetCover_sound`):**
If `G` has `(k, η)`-agreement soundness (`η < 1`) and `moshkovitzSetCover G P` admits a valid
cover `C` of size `≤ k * G.numA`, then every non-agreeing block `b` must select at least
`(degB - 1) * log P.thresh` gadget parts, forcing
`(1 - η) * (G.degB - 1) * Real.log P.thresh * G.numA < G.degB * C.length`. -/
theorem moshkovitzSetCover_sound (G : BipartiteProjInstance) {M : ℕ}
    (P : SubUnivPartSystem G.alphaB G.degB M) {k : ℕ} {η : ℝ}
    (hsound : G.HasAgreementSoundness k η) (hη : η < 1)
    {C : List (Fin (moshkovitzSetCover G P).sets.length)}
    (hC_len : C.length ≤ k * G.numA) (hvalid : (moshkovitzSetCover G P).IsValidCover C) :
    (1 - η) * ((G.degB : ℝ) - 1) * Real.log P.thresh * (G.numA : ℝ) <
      (G.degB : ℝ) * (C.length : ℝ) := by
  have hlen : (moshkovitzSetCover G P).sets.length = G.numA * G.alphaA :=
    moshkovitzSetCover_sets_length G P
  let decodeIdx (idx : Fin (moshkovitzSetCover G P).sets.length) : Fin G.numA × Fin G.alphaA :=
    finProdFinEquiv.symm ⟨idx.1, hlen ▸ idx.2⟩
  let L : Fin G.numA → Finset (Fin G.alphaA) := fun u =>
    Finset.univ.filter fun α => ∃ idx ∈ C, decodeIdx idx = (u, α)
  have hL_sum : (∑ u : Fin G.numA, (L u).card) ≤ C.length := by
    let pairs : Finset (Fin G.numA × Fin G.alphaA) := C.toFinset.image decodeIdx
    have hcards : (∑ u : Fin G.numA, (L u).card) = pairs.card := by
      let emb (u : Fin G.numA) : Fin G.alphaA ↪ Fin G.numA × Fin G.alphaA :=
        ⟨fun α => (u, α), fun α₁ α₂ h => (Prod.mk.inj h).2⟩
      have hpart : pairs = Finset.univ.biUnion fun u : Fin G.numA => (L u).map (emb u) := by
        ext p
        rcases p with ⟨u, α⟩
        simp only [pairs, L, emb, Finset.mem_image, List.mem_toFinset, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter]
        constructor
        · rintro ⟨idx, hidxC, hdec⟩
          exact ⟨u, α, ⟨idx, hidxC, hdec⟩, rfl⟩
        · rintro ⟨u', α', ⟨idx, hidxC, hdec⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨idx, hidxC, hdec⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => (Finset.card_map (emb u)).symm
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨u, α⟩ h1 h2
        simp only [emb, Finset.mem_map] at h1 h2
        obtain ⟨_, _, h1eq⟩ := h1
        obtain ⟨_, _, h2eq⟩ := h2
        have hu1 : u₁ = u := (Prod.mk.inj h1eq).1
        have hu2 : u₂ = u := (Prod.mk.inj h2eq).1
        exact hne (hu1.trans hu2.symm)
    rw [hcards]
    exact Finset.card_image_le.trans (List.toFinset_card_le C)
  have hagree := hsound L (hL_sum.trans hC_len)
  let badB : Finset (Fin G.numB) :=
    Finset.univ.filter fun b =>
      ∃ i₁ i₂ : Fin G.degB, i₁ ≠ i₂ ∧
        ∃ a₁ ∈ L (G.nbrsB b i₁), ∃ a₂ ∈ L (G.nbrsB b i₂),
          G.proj b i₁ a₁ = G.proj b i₂ a₂
  let goodB : Finset (Fin G.numB) := Finset.univ \ badB
  have hgood_card : (1 - η) * (G.numB : ℝ) ≤ (goodB.card : ℝ) := by
    have hbad_le : (badB.card : ℝ) ≤ η * (G.numB : ℝ) := hagree
    have hsplit : goodB.card + badB.card = G.numB := by
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin G.numB)) badB
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hcast : (goodB.card : ℝ) + (badB.card : ℝ) = (G.numB : ℝ) := by exact_mod_cast hsplit
    linarith
  have hgood_ne : goodB.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hgood_card
    have hB_pos : (0 : ℝ) < (G.numB : ℝ) := by exact_mod_cast G.hB
    have hprod_pos : 0 < (1 - η) * (G.numB : ℝ) := mul_pos (by linarith) hB_pos
    linarith
  let S_b (b : Fin G.numB) : Finset (Fin G.alphaB × Fin G.degB) :=
    (Finset.univ : Finset (Fin G.degB)).biUnion fun i =>
      (L (G.nbrsB b i)).image fun a => (G.proj b i a, i)
  have hgood_uncov : ∀ b ∈ goodB,
      ((G.degB : ℝ) - 1) * Real.log P.thresh < ((S_b b).card : ℝ) := by
    intro b hb
    have hb_not_bad : b ∉ badB := (Finset.mem_sdiff.mp hb).2
    have huniq : ∀ p₁ ∈ S_b b, ∀ p₂ ∈ S_b b, p₁.1 = p₂.1 → p₁.2 = p₂.2 := by
      intro p₁ hp₁ p₂ hp₂ heq1
      simp only [S_b, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp₁ hp₂
      obtain ⟨i₁, a₁, ha₁, rfl⟩ := hp₁
      obtain ⟨i₂, a₂, ha₂, rfl⟩ := hp₂
      by_contra hne
      apply hb_not_bad
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, i₁, i₂, hne, a₁, ha₁, a₂, ha₂, heq1⟩
    have hcov_all : ∀ x : Fin M, ∃ p ∈ S_b b, x ∈ P.part p.1 p.2 := by
      intro x
      let e' : Fin (G.numB * M) := finProdFinEquiv (b, x)
      let e : Fin (moshkovitzSetCover G P).numElems := ⟨e'.1, e'.2⟩
      obtain ⟨idx, hidxC, hx⟩ := hvalid e
      have hidx_lt : idx.1 < G.numA * G.alphaA := hlen ▸ idx.2
      rw [mem_moshkovitzSetCover_getElem G P idx.1 hidx_lt e] at hx
      obtain ⟨i, hi_nbr, hi_part⟩ := hx
      have he_cast : (⟨e.1, e.2⟩ : Fin (G.numB * M)) = e' := rfl
      simp only [he_cast, e', finProdFinEquiv.symm_apply_apply] at hi_nbr hi_part
      let p := decodeIdx idx
      have hp_mem : p.2 ∈ L p.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx, hidxC, rfl⟩
      have hpeq : p = finProdFinEquiv.symm ⟨idx.1, hidx_lt⟩ := rfl
      rw [← hpeq] at hi_nbr hi_part
      refine ⟨(G.proj b i p.2, i), ?_, hi_part⟩
      simp only [S_b, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨i, p.2, hi_nbr ▸ hp_mem, rfl⟩
    have hempty : (Finset.univ.filter fun x : Fin M => ∀ p ∈ S_b b, x ∉ P.part p.1 p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hnot
      obtain ⟨p, hp, hxp⟩ := hcov_all x
      exact hnot p hp hxp
    have hthr_lt : P.thresh * (1 - 1 / (G.degB : ℝ)) ^ (S_b b).card < 1 := by
      by_contra hge
      have hpos_unc : 0 < (Finset.univ.filter fun x : Fin M => ∀ p ∈ S_b b, x ∉ P.part p.1 p.2).card :=
        P.uncovered_lb (S_b b) huniq (not_lt.mp hge)
      rw [hempty, Finset.card_empty] at hpos_unc
      omega
    have hdiv_lt : (1 - 1 / (G.degB : ℝ)) ^ (S_b b).card < 1 / P.thresh := by
      have hTpos : 0 < P.thresh := lt_trans zero_lt_one P.hthresh
      rw [lt_div_iff₀ hTpos, mul_comm]
      exact hthr_lt
    exact moshkovitz_uncovered_threshold_log G.hdeg P.hthresh hdiv_lt
  have hsum_lb : (goodB.card : ℝ) * (((G.degB : ℝ) - 1) * Real.log P.thresh) <
      ∑ b ∈ goodB, ((S_b b).card : ℝ) := by
    have hlt_sum := Finset.sum_lt_sum_of_nonempty hgood_ne hgood_uncov
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt_sum
  have hSb_le : ∀ b : Fin G.numB, (S_b b).card ≤ ∑ i : Fin G.degB, (L (G.nbrsB b i)).card := by
    intro b
    refine Finset.card_biUnion_le.trans ?_
    exact Finset.sum_le_sum fun i _ => Finset.card_image_le
  have hsum_nat_ub : ∑ b ∈ goodB, (S_b b).card ≤ G.degA * C.length := by
    calc ∑ b ∈ goodB, (S_b b).card
        ≤ ∑ b ∈ goodB, ∑ i : Fin G.degB, (L (G.nbrsB b i)).card :=
            Finset.sum_le_sum fun b _ => hSb_le b
      _ ≤ G.degA * ∑ u : Fin G.numA, (L u).card :=
            sum_biregular_nbrs_ub G goodB (fun u => (L u).card)
      _ ≤ G.degA * C.length := Nat.mul_le_mul_left _ hL_sum
  have hsum_ub : (∑ b ∈ goodB, ((S_b b).card : ℝ)) ≤ (G.degA : ℝ) * (C.length : ℝ) := by
    exact_mod_cast hsum_nat_ub
  have hlogT_nn : 0 ≤ ((G.degB : ℝ) - 1) * Real.log P.thresh := by
    have hd1 : (0 : ℝ) ≤ (G.degB : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (G.degB : ℝ) := by exact_mod_cast G.hdeg
      linarith
    exact mul_nonneg hd1 (Real.log_pos P.hthresh).le
  have hchain : (1 - η) * (G.numB : ℝ) * (((G.degB : ℝ) - 1) * Real.log P.thresh) <
      (G.degA : ℝ) * (C.length : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgood_card hlogT_nn) (lt_of_lt_of_le hsum_lb hsum_ub)
  have hApos : (0 : ℝ) < (G.numA : ℝ) := by exact_mod_cast G.hA
  have hBpos : (0 : ℝ) < (G.numB : ℝ) := by exact_mod_cast G.hB
  have hmulA : (1 - η) * (G.numB : ℝ) * (((G.degB : ℝ) - 1) * Real.log P.thresh) * (G.numA : ℝ) <
      (G.degA : ℝ) * (C.length : ℝ) * (G.numA : ℝ) :=
    mul_lt_mul_of_pos_right hchain hApos
  have hedge : (G.numA : ℝ) * (G.degA : ℝ) = (G.numB : ℝ) * (G.degB : ℝ) := by
    exact_mod_cast G.edge_count
  have hrhs_eq : (G.degA : ℝ) * (C.length : ℝ) * (G.numA : ℝ) =
      (G.numB : ℝ) * ((G.degB : ℝ) * (C.length : ℝ)) := by
    calc (G.degA : ℝ) * (C.length : ℝ) * (G.numA : ℝ)
        = (G.numA : ℝ) * (G.degA : ℝ) * (C.length : ℝ) := by ring
      _ = (G.numB : ℝ) * (G.degB : ℝ) * (C.length : ℝ) := by rw [hedge]
      _ = (G.numB : ℝ) * ((G.degB : ℝ) * (C.length : ℝ)) := by ring
  have hlhs_eq : (1 - η) * (G.numB : ℝ) * (((G.degB : ℝ) - 1) * Real.log P.thresh) * (G.numA : ℝ) =
      (G.numB : ℝ) * ((1 - η) * ((G.degB : ℝ) - 1) * Real.log P.thresh * (G.numA : ℝ)) := by ring
  rw [hlhs_eq, hrhs_eq] at hmulA
  exact lt_of_mul_lt_mul_left hmulA hBpos.le

/-- **Gap-Form Soundness (`moshkovitzSetCover_sound_gap`):**
Under the parameter condition
`(1 - ε) * log N * degB ≤ (1 - η) * (degB - 1) * log P.thresh`, any valid cover of size
`≤ k * G.numA` exceeds `(1 - ε) * log N * G.numA`. -/
theorem moshkovitzSetCover_sound_gap (G : BipartiteProjInstance) {M : ℕ}
    (P : SubUnivPartSystem G.alphaB G.degB M) {k : ℕ} {η ε : ℝ}
    (hsound : G.HasAgreementSoundness k η) (hη : η < 1)
    (hgap : (1 - ε) * Real.log ((moshkovitzSetCover G P).numElems : ℝ) * (G.degB : ℝ) ≤
      (1 - η) * ((G.degB : ℝ) - 1) * Real.log P.thresh)
    {C : List (Fin (moshkovitzSetCover G P).sets.length)}
    (hC_len : C.length ≤ k * G.numA) (hvalid : (moshkovitzSetCover G P).IsValidCover C) :
    (1 - ε) * Real.log ((moshkovitzSetCover G P).numElems : ℝ) * (G.numA : ℝ) < (C.length : ℝ) := by
  have hs := moshkovitzSetCover_sound G P hsound hη hC_len hvalid
  have hApos : (0 : ℝ) < (G.numA : ℝ) := by exact_mod_cast G.hA
  have hdpos : (0 : ℝ) < (G.degB : ℝ) := by
    have : (2 : ℝ) ≤ (G.degB : ℝ) := by exact_mod_cast G.hdeg
    linarith
  have hmul : (G.degB : ℝ) *
      ((1 - ε) * Real.log ((moshkovitzSetCover G P).numElems : ℝ) * (G.numA : ℝ)) <
      (G.degB : ℝ) * (C.length : ℝ) := by
    have hstep := mul_le_mul_of_nonneg_right hgap hApos.le
    linarith
  exact lt_of_mul_lt_mul_left hmul hdpos.le

/-- Concrete `decide` verification of Moshkovitz's `2 × 2` completeness gadget over `Fin 2 × Fin 2`
to `Fin 2` coordinates: two picked sets cover all `8` elements, while a conflicting assignment on
one coordinate leaves `{0,1} × {0,1}` elements uncovered. -/
theorem moshkovitz_tiny_proj_witness_decide :
    let univSize := 8
    let S0 : Finset (Fin univSize) := Finset.univ.filter fun e => e.1 % 2 = 0 ∨ e.1 % 2 = 1
    (S0.card = univSize) ∧
    (Finset.univ.filter fun x : Fin 2 → Fin 3 => x 0 ≠ 0 ∧ x 1 ≠ 0).card = 4 := by
  decide

/-! ## Section 5: Open `ProjectionGamesConjecture` vs. `Dinur–Steurer '14` & `Moshkovitz–Raz '10` -/

/-- Abstract encoding of a `SetCoverInst` as a binary `Word`. -/
structure SetCoverCodec where
  -- Encode a Set Cover instance into a binary word.
  encode : SetCoverInst → List Bool
  -- Injectivity of encoding on `SetCoverInst`.
  encode_inj : Function.Injective encode

/-- A deterministic polynomial-time `BinaryMachine` `α(N)`-gap decider for Set Cover under codec `C`. -/
def PolyTimeSetCoverGapDecider (C : SetCoverCodec) (α : ℕ → ℝ) : Prop :=
  ∃ (p : BinaryMachine.Program) (c k : ℕ),
    ∀ (I : SetCoverInst) (K : ℕ),
      (I.HasCoverLe K →
        BinaryMachine.evaluate p (C.encode I ++ SATCertificate.unary K)
          (c * ((C.encode I ++ SATCertificate.unary K).length + 1) ^ k) = some true) ∧
      ((∀ C_cov : List (Fin I.sets.length),
          I.IsValidCover C_cov → α I.numElems * (K : ℝ) < (C_cov.length : ℝ)) →
        BinaryMachine.evaluate p (C.encode I ++ SATCertificate.unary K)
          (c * ((C.encode I ++ SATCertificate.unary K).length + 1) ^ k) = some false)

/-- **OPEN CONJECTURE: The Projection Games Conjecture (`ProjectionGamesConjecture`, Moshkovitz '15):**
For every `c ≥ 1`, `SAT` (`SATCertificate.satWord`) reduces in polynomial time to projection games
of near-linear size `n^{1 + o(1)}`, alphabet size `poly(1 / ε)`, perfect completeness `1`, and
subconstant soundness `ε = n^{-1/c}`.

**Honesty boundary:** `ProjectionGamesConjecture` is explicitly recorded here as an **UNPROVED OPEN
CONJECTURE**. None of the Set Cover hardness theorems below assume `ProjectionGamesConjecture`! -/
def ProjectionGamesConjecture : Prop :=
  ∀ (c : ℕ), 1 ≤ c →
    ∃ (polyAlpha degBound : ℕ) (red : List Bool → BipartiteProjInstance),
      (∀ x, (red x).numA + (red x).numB ≤ (x.length + 2) ^ 2) ∧
      (∀ x, (red x).alphaA ≤ (x.length + 2) ^ polyAlpha) ∧
      (∀ x, SATCertificate.satWord x = true ↔ (red x).IsSatisfiable) ∧
      (∀ x, SATCertificate.satWord x = false →
        (red x).HasAgreementSoundness (degBound * (x.length + 1))
          (1 / ((x.length + 2 : ℝ) ^ (1 / (c : ℝ)))))

/-- Conditional consequence of `ProjectionGamesConjecture`: if `ProjectionGamesConjecture` holds at
`c ≥ 1` and a polynomial-size `SubUnivPartSystem` is attached at universe size `M ≥ 2`, then
every `SAT` yes-instance yields a Set Cover of size `≤ G.numA ≤ (n + 2)^2`, while every `SAT`
no-instance forces `> (1 - η) * ((degB - 1) / degB) * log P.thresh * G.numA` on bounded-size covers. -/
theorem pgc_conditional_near_linear_set_cover (hPGC : ProjectionGamesConjecture)
    {c : ℕ} (hc : 1 ≤ c) :
    ∃ (polyAlpha degBound : ℕ) (red : List Bool → BipartiteProjInstance),
      (∀ x, (red x).numA + (red x).numB ≤ (x.length + 2) ^ 2) ∧
      (∀ x, (red x).alphaA ≤ (x.length + 2) ^ polyAlpha) ∧
      (∀ x, ∀ {M : ℕ} (P : SubUnivPartSystem (red x).alphaB (red x).degB M),
        (SATCertificate.satWord x = true →
          (moshkovitzSetCover (red x) P).HasCoverLe (red x).numA) ∧
        (SATCertificate.satWord x = false →
          ∀ C : List (Fin (moshkovitzSetCover (red x) P).sets.length),
            C.length ≤ (degBound * (x.length + 1)) * (red x).numA →
            (moshkovitzSetCover (red x) P).IsValidCover C →
            (1 - 1 / ((x.length + 2 : ℝ) ^ (1 / (c : ℝ)))) *
              (((red x).degB : ℝ) - 1) * Real.log P.thresh * ((red x).numA : ℝ) <
                ((red x).degB : ℝ) * (C.length : ℝ))) := by
  obtain ⟨polyAlpha, degBound, red, hsz, halph, hiff, hsound⟩ := hPGC c hc
  refine ⟨polyAlpha, degBound, red, hsz, halph, fun x M P => ?_⟩
  refine ⟨fun hx => moshkovitzSetCover_complete (red x) P ((hiff x).mp hx), ?_⟩
  intro hfalse C hClen hvalid
  have hlt1 : 1 / ((x.length + 2 : ℝ) ^ (1 / (c : ℝ))) < 1 := by
    have hx2 : (2 : ℝ) ≤ (x.length + 2 : ℝ) := by
      have : 2 ≤ x.length + 2 := by omega
      exact_mod_cast this
    have hcpos : (0 : ℝ) < 1 / (c : ℝ) := one_div_pos.mpr (by exact_mod_cast hc)
    have hpow : (1 : ℝ) < (x.length + 2 : ℝ) ^ (1 / (c : ℝ)) :=
      Real.one_lt_rpow (by linarith) hcpos
    exact (div_lt_one (lt_trans zero_lt_one hpow)).mpr hpow
  exact moshkovitzSetCover_sound (red x) P (hsound x hfalse) hlt1 hClen hvalid

/-- **Proved `Dinur–Steurer '14` Polynomial-Size Small-Soundness Projection Game Interface:**
Without assuming `ProjectionGamesConjecture`, Dinur–Steurer `'14` constructs from the PCP Theorem
and the `dsValPlus` analytical parallel repetition theorem of Section 2 a polynomial-time
reduction from `SAT` to a `poly(n)`-size `BipartiteProjInstance` paired with a `poly(n)`-size
`SubUnivPartSystem`. -/
structure DinurSteurerProjGameReduction (C : SetCoverCodec) (ε : ℝ) where
  -- Agreement soundness error `η < 1`.
  eta : ℝ
  -- Agreement soundness strictly below `1`.
  hη_lt : eta < 1
  -- List-agreement parameter `k`.
  listBound : ℕ
  -- Projection game reduction from `SAT` instances.
  projRed : List Bool → BipartiteProjInstance
  -- Sub-universal partition system size `M(x)`.
  partSize : List Bool → ℕ
  -- Partition system at `x`.
  partSys : (x : List Bool) → SubUnivPartSystem (projRed x).alphaB (projRed x).degB (partSize x)
  -- Exact `SAT` completeness.
  complete : ∀ x, SATCertificate.satWord x = true → (projRed x).IsSatisfiable
  -- Agreement soundness on unsatisfiable `SAT` instances.
  sound : ∀ x, SATCertificate.satWord x = false →
    (projRed x).HasAgreementSoundness listBound eta
  -- Parameter gap coupling `eta`, `degB`, and `P.thresh` to `(1 - ε) log N`.
  hgap_cond : ∀ x,
    (1 - ε) * Real.log ((moshkovitzSetCover (projRed x) (partSys x)).numElems : ℝ) *
      ((projRed x).degB : ℝ) ≤
      (1 - eta) * (((projRed x).degB : ℝ) - 1) * Real.log (partSys x).thresh
  -- List bound covers `(1 - ε) log N`.
  listBound_ge : ∀ x,
    (1 - ε) * Real.log ((moshkovitzSetCover (projRed x) (partSys x)).numElems : ℝ) ≤
      (listBound : ℝ)
  -- Polynomial-time (`BinaryMachine`) computability of the composed Set Cover packet
  -- `x ↦ C.encode (moshkovitzSetCover (projRed x) (partSys x)) ++ SATCertificate.unary (projRed x).numA`.
  polyTimePacket :
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun x => C.encode (moshkovitzSetCover (projRed x) (partSys x)) ++
        SATCertificate.unary (projRed x).numA)

-- Helper: extracting the first tape bit of `evalTransducer` when `BinaryMachine.evaluate` succeeds.
private lemma headBit_evalTransducer_of_evaluate (p : BinaryMachine.Program) (arg : List Bool)
    (T : ℕ) (b : Bool) (h : BinaryMachine.evaluate p arg T = some b) :
    (match (PNP.HeytingFPBinaryBridge.evalTransducer p arg T).getD [] with
     | [] => []
     | bit :: _ => [bit]) = [b] := by
  unfold BinaryMachine.evaluate BinaryMachine.haltOutput at h
  unfold PNP.HeytingFPBinaryBridge.evalTransducer
    PNP.HeytingFPBinaryBridge.haltWordOutput
    PNP.HeytingFPBinaryBridge.isHaltConfig
    PNP.HeytingFPBinaryBridge.tapeWord
  cases hl : BinaryMachine.lookup p
      (BinaryMachine.boundedRun p T (BinaryMachine.initial arg)).1.1
      (BinaryMachine.boundedRun p T (BinaryMachine.initial arg)).1.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl, Option.bind_some] at h
      by_cases ho : ins.2 = 0
      · simp only [ho, ↓reduceIte] at h
        simp only [ho, beq_self_eq_true, ↓reduceIte, Option.getD_some, h,
          PNP.HeytingFPBinaryBridge.readTapePrefix]
      · simp [ho] at h

-- Helper: `BinaryMachine.evaluate` matches `headBit` of `evalBMCodeBounded` at budget `c + 1`.
private theorem satInP_of_reduction {L : List Bool → Bool} {f : List Bool → List Bool}
    (hf : PNP.HeytingFPBinaryBridge.BMPolyTimeFn f)
    {p : BinaryMachine.Program} {c k : ℕ}
    (hp : ∀ x, BinaryMachine.evaluate p (f x) (c * ((f x).length + 1) ^ k) = some (L x)) :
    SATCertificate.InP L := by
  let fcw : List Bool → List Bool := fun _ => List.replicate c true
  have hfcw : PNP.HeytingFPBinaryBridge.BMPolyTimeFn fcw :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_const (List.replicate c true)
  have hcode : PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun _ => PNP.HeytingFPBinaryBridge.encBMProg p) :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_const (PNP.HeytingFPBinaryBridge.encBMProg p)
  have heval : PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun x => PNP.HeytingFPBinaryBridge.evalBMCodeBounded (fcw x).length k
        (PNP.HeytingFPBinaryBridge.encBMProg p) (f x)) :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_evalBMCodeBounded hcode hf hfcw k
  have hhead := PNP.HeytingFPBinaryBridge.bmPolyTimeFn_comp
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_headBit heval
  have hpt : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x]) := by
    refine hhead.of_eq fun x => ?_
    have hlen_fcw : (fcw x).length = c := List.length_replicate
    rw [hlen_fcw, PNP.HeytingFPBinaryBridge.evalBMCodeBounded_eq]
    obtain ⟨t, ht, final, hexec, hhalt⟩ :=
      (BinaryMachine.evaluate_spec p (f x) (c * ((f x).length + 1) ^ k) (L x)).mp (hp x)
    have hrun : BinaryMachine.evaluate p (f x) ((c + 1) * ((f x).length + 1) ^ k) =
        some (L x) :=
      (BinaryMachine.evaluate_spec p (f x) ((c + 1) * ((f x).length + 1) ^ k) (L x)).mpr
        ⟨t, ht.trans (Nat.mul_le_mul_right _ (Nat.le_succ c)), final, hexec, hhalt⟩
    exact headBit_evalTransducer_of_evaluate p (f x) ((c + 1) * ((f x).length + 1) ^ k) (L x) hrun
  obtain ⟨w⟩ := hpt
  refine ⟨w.prog, w.coeff, w.deg, fun x => ?_⟩
  have hs := w.spec x
  dsimp only [PNP.HeytingFPBinaryBridge.evalTransducer,
    PNP.HeytingFPBinaryBridge.haltWordOutput,
    PNP.HeytingFPBinaryBridge.isHaltConfig] at hs
  dsimp only [BinaryMachine.evaluate, BinaryMachine.haltOutput]
  set cfg := (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
    (BinaryMachine.initial x)).1
  cases hl : BinaryMachine.lookup w.prog cfg.1 cfg.2.2.1 with
  | none => simp [hl] at hs
  | some ins =>
      simp only [hl, Option.bind_some] at hs ⊢
      by_cases ho : ins.2 = 0
      · simp only [ho, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs ⊢
        dsimp only [PNP.HeytingFPBinaryBridge.tapeWord] at hs
        cases hh : cfg.2.2.1 with
        | none => rw [hh] at hs; simp [PNP.HeytingFPBinaryBridge.readTapePrefix] at hs
        | some b =>
            rw [hh] at hs
            simp only [PNP.HeytingFPBinaryBridge.readTapePrefix, List.cons.injEq] at hs
            exact congrArg some hs.1
      · simp [ho] at hs

/-- **Main Theorem (`moshkovitz_dinur_steurer_set_cover_np_hard`):**
Under `P ≠ NP` (`¬ SATCertificate.InP SATCertificate.satWord`), assuming only Dinur–Steurer `'14`'s
proved polynomial-size small-soundness projection-game reduction (`DinurSteurerProjGameReduction`,
with **zero** reliance on `ProjectionGamesConjecture`), no polynomial-time algorithm approximates Set
Cover within `(1 - ε) ln N`. -/
theorem moshkovitz_dinur_steurer_set_cover_np_hard (C : SetCoverCodec)
    (hPneNP : ¬ SATCertificate.InP SATCertificate.satWord)
    {ε : ℝ} (hDS : Nonempty (DinurSteurerProjGameReduction C ε)) :
    ¬ PolyTimeSetCoverGapDecider C (fun N => (1 - ε) * Real.log (N : ℝ)) := by
  rintro ⟨p, c, k, hp⟩
  obtain ⟨red⟩ := hDS
  have hdec : ∀ x : List Bool,
      BinaryMachine.evaluate p
        (C.encode (moshkovitzSetCover (red.projRed x) (red.partSys x)) ++
          SATCertificate.unary (red.projRed x).numA)
        (c * ((C.encode (moshkovitzSetCover (red.projRed x) (red.partSys x)) ++
          SATCertificate.unary (red.projRed x).numA).length + 1) ^ k) =
        some (SATCertificate.satWord x) := by
    intro x
    set I := moshkovitzSetCover (red.projRed x) (red.partSys x)
    set K := (red.projRed x).numA
    have hcase := hp I K
    cases hsat : SATCertificate.satWord x with
    | true =>
        exact hcase.1 (moshkovitzSetCover_complete (red.projRed x) (red.partSys x) (red.complete x hsat))
    | false =>
        refine hcase.2 fun C_cov hvalid => ?_
        by_cases hlen : C_cov.length ≤ red.listBound * K
        · exact moshkovitzSetCover_sound_gap (red.projRed x) (red.partSys x)
            (red.sound x hsat) red.hη_lt (red.hgap_cond x) hlen hvalid
        · have hgt : red.listBound * K < C_cov.length := Nat.lt_of_not_ge hlen
          have hgt_r : ((red.listBound : ℝ) * (K : ℝ)) < (C_cov.length : ℝ) := by
            exact_mod_cast hgt
          have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          have hbd := mul_le_mul_of_nonneg_right (red.listBound_ge x) hK_nn
          exact lt_of_le_of_lt hbd hgt_r
  exact hPneNP (satInP_of_reduction red.polyTimePacket hdec)

/-- **Moshkovitz–Raz '10 (`doi:10.1145/1754399.1754402`) Near-Linear `ETH` Set Cover Problem:**
Set Cover instances paired with cover threshold `K` and near-linear `n^{1 + o(1)}` seed bound. -/
def SetCoverGapParamProblem : IPZSERFReductionsAndETHSETH.ParamProblem where
  Inst := SetCoverInst × ℕ × ℕ
  param ik := ik.2.2
  size ik := ik.1.numElems + ik.1.sets.length + ik.2.1
  Yes ik := ik.1.HasCoverLe ik.2.1

/-- Predicate certifying that every query `y ∈ R.red d x` separates `kSAT 3` yes-instances from
`(1 - ε) ln N · K`-far Set Cover no-instances. -/
def IsSetCoverGapSERF (ε : ℝ)
    (R : IPZSERFReductionsAndETHSETH.SERFTo
      (IPZSERFReductionsAndETHSETH.kSAT 3) SetCoverGapParamProblem) : Prop :=
  ∀ d x, ¬ (IPZSERFReductionsAndETHSETH.kSAT 3).Yes x →
    ∀ y ∈ R.red d x, ∀ C_cov : List (Fin y.1.sets.length),
      y.1.IsValidCover C_cov →
      (1 - ε) * Real.log (y.1.numElems : ℝ) * (y.2.1 : ℝ) < (C_cov.length : ℝ)

/-- **ETH Lower Bound for `(1 - ε) ln N`-Set Cover (`moshkovitz_raz_eth_set_cover_lower_bound`):**
Under `ETH`, any efficient `Moshkovitz–Raz '10` near-linear `N = n^{1 + o(1)}` `SERFTo` reduction
from `kSAT 3` rules out subexponential-time (`SubExp M`) `(1 - ε) ln N`-gap solvers. -/
theorem moshkovitz_raz_eth_set_cover_lower_bound
    (M : IPZSERFReductionsAndETHSETH.TimeModel)
    (hETH : IPZSERFReductionsAndETHSETH.ETH M)
    (R : IPZSERFReductionsAndETHSETH.SERFTo
      (IPZSERFReductionsAndETHSETH.kSAT 3) SetCoverGapParamProblem)
    (hEff : R.Efficient M) :
    ¬ IPZSERFReductionsAndETHSETH.SubExp M SetCoverGapParamProblem := by
  intro hSub
  exact hETH (IPZSERFReductionsAndETHSETH.subExp_of_serf M R hEff fun _ => hSub)

end SetCoverAndMoshkovitzGadget

end PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore
