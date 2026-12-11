/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CommunicationComplexityClassesCore
import PNP.DeterministicQueryLiftingCore
import PNP.RandomizedQueryAndCommCore
import PNP.SherstovDiscrepancyAndCommLB

/-!
# Discrepancy Lower Bounds, Normalized Protocol Counting, & Row-Zeroing IVT (`HHH21`)

This module develops the foundational randomized communication-complexity and matrix-closure
machinery for Lianna Hambardzumyan, Hamed Hatami, and Pooya Hatami, *"A counter-example to the
probabilistic universal graph conjecture via randomized communication complexity"*
(`https://arxiv.org/abs/2111.10436`; *Discrete Applied Mathematics*,
`https://doi.org/10.1016/j.dam.2022.07.023`):

1. **Boolean Matrices, Submatrices, Closure `cl(M)`, Stability, & `R_ε(M)` (`Section 1`):**
   - Represents `m × n` Boolean matrices `BoolMat m n := Fin m → Fin n → Bool`, submatrix
     embedding `BoolMat.IsSubmatrix`, matrix sequences `MatSeq`, hereditary closures `InClosure`,
     closure slice cardinality `closureCard`, Greater-Than matrices `greaterThanMat k`, and
     stability `IsStable M` (`∃ k, ¬ InClosure M (greaterThanMat k)`).
   - Bridges `RandCommProtocol` (`HasRandCCCost`) to exact minimum randomized communication
     complexity `randCC` and `randCCThird := randCC · (1 / 3)`, proving submatrix monotonicity
     `randCCThird_le_of_isSubmatrix` and the trivial upper bound `randCCThird_le_clog`.
2. **Discrepancy Lower Bound for `RandCommProtocol` (`Section 2`, Theorem 2.2 / Eq. (1)):**
   - Defines rectangle discrepancy `rectDisc μ M A B` and proves via `corr_le_weighted` that
     every `P : RandCommProtocol (Fin m) (Fin n) Bool` with worst-case error `≤ ε` satisfies
     `1 - 2 * ε ≤ 2 ^ P.cost * D`, yielding `1 ≤ 3 * 2 ^ (randCCThird M) * D` and the strict
     gap `w < randCCThird M` whenever `3 * 2 ^ w * D < 1`, plus `Real.logb 2 (1 / (3 * D)) ≤ R(M)`.
3. **Normalized Protocol Counting & Pure-Rational Amplification (`Section 3`, Proposition 2.3):**
   - Defines full depth-`c` normalized protocol trees `NormProtocol n c` with exact finite
     cardinality `2 ^ ((n + 2) * 2 ^ c - (n + 1)) ≤ 2 ^ ((n + 2) * 2 ^ c)`.
   - Applies direct `(2/3, 3/2)` Markov potential amplification on product distributions
     `finDistPow P (36 * Nat.log 2 n + 19)` (since `(17/18)^{36 * log₂ n + 19} * n^2 < 1`),
     derandomizing any `R(M) ≤ c` protocol to a majority of `O(log n)` deterministic
     `NormProtocol n c` trees and bounding `#{M : BoolMat n n | R(M) ≤ c}` by
     `2 ^ ((n + 2) * 2 ^ c * (36 * Nat.log 2 n + 19))`.
4. **Row-Zeroing Discrete Intermediate Value Theorem (`Section 4`):**
   - Proves the single-row-zeroing step bound `R(M) ≤ max (R(zeroRow M i₀) + 1) 2` and deduces
     that for `2 ≤ w ≤ R(M)`, some prefix row-zeroing `zeroRowsPrefix M k` satisfies
     `randCCThird (zeroRowsPrefix M k) = w` while preserving entrywise `≤ M`.

## References

- Lianna Hambardzumyan, Hamed Hatami, and Pooya Hatami (2022), *A counter-example to the
  probabilistic universal graph conjecture via randomized communication complexity*,
  *Discrete Applied Mathematics*, `https://doi.org/10.1016/j.dam.2022.07.023`;
  `https://arxiv.org/abs/2111.10436`.
- Eyal Kushilevitz and Noam Nisan (1997), *Communication Complexity*, Cambridge University Press.
-/

set_option autoImplicit false

namespace PNP.HHH21DiscrepancyMatrixCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.RandomizedQueryAndCommCore (FinDist RandCommProtocol HasRandCCCost InputDist)
open PNP.CommunicationComplexityClassesCore (sendFinAlice sendFinAlice_eval
  sendFinAlice_ccCost_le)
open PNP.SherstovApproxDegreeDualCore (sgn abs_sgn sgn_mul_self)
open PNP.SherstovDiscrepancyAndCommLB (corr_le_weighted)

/-! ## Section 1: Boolean Matrices, Submatrices, Closure, Stability, & `R_ε(M)` -/

/-- An `m × n` Boolean matrix. -/
abbrev BoolMat (m n : Nat) := Fin m → Fin n → Bool

/-- `F` embeds as an `a × b` submatrix of `M` via injective row and column maps. -/
def BoolMat.IsSubmatrix {m n a b : Nat} (F : BoolMat a b) (M : BoolMat m n) : Prop :=
  ∃ (rows : Fin a → Fin m) (cols : Fin b → Fin n),
    Function.Injective rows ∧ Function.Injective cols ∧ ∀ i j, F i j = M (rows i) (cols j)

/-- Every matrix is a submatrix of itself. -/
theorem BoolMat.isSubmatrix_refl {m n : Nat} (M : BoolMat m n) : M.IsSubmatrix M :=
  ⟨id, id, Function.injective_id, Function.injective_id, fun _ _ => rfl⟩

/-- Submatrix containment is transitive. -/
theorem BoolMat.isSubmatrix_trans {m₁ n₁ m₂ n₂ m₃ n₃ : Nat}
    {F : BoolMat m₁ n₁} {G : BoolMat m₂ n₂} {H : BoolMat m₃ n₃}
    (hFG : F.IsSubmatrix G) (hGH : G.IsSubmatrix H) : F.IsSubmatrix H := by
  obtain ⟨r₁, c₁, hr₁, hc₁, h₁⟩ := hFG
  obtain ⟨r₂, c₂, hr₂, hc₂, h₂⟩ := hGH
  refine ⟨r₂ ∘ r₁, c₂ ∘ c₁, hr₂.comp hr₁, hc₂.comp hc₁, fun i j => ?_⟩
  rw [h₁ i j, h₂ (r₁ i) (c₁ j)]
  rfl

/-- Submatrix dimensions are bounded by the ambient matrix dimensions. -/
theorem BoolMat.isSubmatrix_card_le {m n a b : Nat} {F : BoolMat a b} {M : BoolMat m n}
    (h : F.IsSubmatrix M) : a ≤ m ∧ b ≤ n := by
  obtain ⟨r, c, hr, hc, _⟩ := h
  exact ⟨by simpa using Fintype.card_le_of_injective r hr,
    by simpa using Fintype.card_le_of_injective c hc⟩

/-- Infinite sequence `M = (M_n)_{n ∈ ℕ}` of `n × n` Boolean matrices. -/
abbrev MatSeq := (n : Nat) → BoolMat n n

/-- Square matrix `F` belongs to the hereditary closure `cl(M)` if it is a submatrix of some
`M k`. -/
def InClosure (M : MatSeq) {n : Nat} (F : BoolMat n n) : Prop :=
  ∃ k : Nat, BoolMat.IsSubmatrix F (M k)

/-- A property of square Boolean matrices is hereditary if it is closed under submatrices. -/
def IsHereditary (P : ∀ {n : Nat}, BoolMat n n → Prop) : Prop :=
  ∀ {a b : Nat} (F : BoolMat a a) (G : BoolMat b b), BoolMat.IsSubmatrix F G → P G → P F

/-- The closure `InClosure M` is hereditary. -/
theorem inClosure_isHereditary (M : MatSeq) :
    IsHereditary (fun F => InClosure M F) := by
  intro a b F G hFG ⟨k, hk⟩
  exact ⟨k, BoolMat.isSubmatrix_trans hFG hk⟩

/-- Every matrix `M n` lies in its own closure `InClosure M`. -/
theorem mem_inClosure_self (M : MatSeq) (n : Nat) : InClosure M (M n) :=
  ⟨n, BoolMat.isSubmatrix_refl (M n)⟩

/-- The `k × k` Greater-Than matrix `GT_k(i, j) = 1 ↔ i ≤ j`. -/
def greaterThanMat (k : Nat) : BoolMat k k :=
  fun i j => decide (i.val ≤ j.val)

/-- Matrix sequence `M` is stable if some `GT_k` is excluded from `cl(M)`. -/
def IsStable (M : MatSeq) : Prop :=
  ∃ k : Nat, ¬ InClosure M (greaterThanMat k)

/-- Exact count `|cl(M)_n|` of `n × n` Boolean matrices belonging to `cl(M)`. -/
noncomputable def closureCard (M : MatSeq) (n : Nat) : Nat := by
  classical
  exact (Finset.univ.filter fun F : BoolMat n n => InClosure M F).card

/-- Pull back a deterministic communication protocol along row and column embeddings. -/
def detCommPullback {X₁ Y₁ X₂ Y₂ α : Type}
    (rx : X₁ → X₂) (ry : Y₁ → Y₂) : DetCommProtocol X₂ Y₂ α → DetCommProtocol X₁ Y₁ α
  | .leaf out => .leaf out
  | .alice f l r => .alice (fun x => f (rx x)) (detCommPullback rx ry l) (detCommPullback rx ry r)
  | .bob g l r => .bob (fun y => g (ry y)) (detCommPullback rx ry l) (detCommPullback rx ry r)

/-- Evaluation semantics of `detCommPullback`. -/
@[simp]
theorem detCommPullback_eval {X₁ Y₁ X₂ Y₂ α : Type}
    (rx : X₁ → X₂) (ry : Y₁ → Y₂) (π : DetCommProtocol X₂ Y₂ α) (x : X₁) (y : Y₁) :
    (detCommPullback rx ry π).eval x y = π.eval (rx x) (ry y) := by
  induction π with
  | leaf _ => rfl
  | alice f l r ihl ihr =>
      dsimp only [detCommPullback, DetCommProtocol.eval]
      by_cases hfx : f (rx x) = true <;> simp [hfx, ihl, ihr]
  | bob g l r ihl ihr =>
      dsimp only [detCommPullback, DetCommProtocol.eval]
      by_cases hgy : g (ry y) = true <;> simp [hgy, ihl, ihr]

/-- Pulling back a deterministic protocol preserves communication cost exactly. -/
theorem detCommPullback_ccCost_le {X₁ Y₁ X₂ Y₂ α : Type}
    (rx : X₁ → X₂) (ry : Y₁ → Y₂) (π : DetCommProtocol X₂ Y₂ α) :
    (detCommPullback rx ry π).ccCost ≤ π.ccCost := by
  induction π with
  | leaf _ => exact le_rfl
  | alice _ l r ihl ihr =>
      dsimp only [detCommPullback, DetCommProtocol.ccCost]
      exact Nat.add_le_add_right (max_le_max ihl ihr) 1
  | bob _ l r ihl ihr =>
      dsimp only [detCommPullback, DetCommProtocol.ccCost]
      exact Nat.add_le_add_right (max_le_max ihl ihr) 1

/-- Pull back a public-coin randomized protocol along row and column maps. -/
def randCommPullback {X₁ Y₁ X₂ Y₂ α : Type}
    (rx : X₁ → X₂) (ry : Y₁ → Y₂) (P : RandCommProtocol X₂ Y₂ α) :
    RandCommProtocol X₁ Y₁ α :=
  P.map (detCommPullback rx ry)

/-- Pulling back a randomized protocol does not increase its worst-case cost. -/
theorem randCommPullback_cost_le {X₁ Y₁ X₂ Y₂ α : Type}
    (rx : X₁ → X₂) (ry : Y₁ → Y₂) (P : RandCommProtocol X₂ Y₂ α) :
    (randCommPullback rx ry P).cost ≤ P.cost := by
  refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  exact (detCommPullback_ccCost_le rx ry e₀.2).trans (P.ccCost_le_cost e₀ he₀)

/-- Pulling back a randomized protocol along `F x y = G (rx x) (ry y)` preserves error. -/
theorem randCommPullback_fnErrProb {X₁ Y₁ X₂ Y₂ α : Type}
    (rx : X₁ → X₂) (ry : Y₁ → Y₂) (P : RandCommProtocol X₂ Y₂ α)
    (F : X₁ → Y₁ → α) (G : X₂ → Y₂ → α) (hFG : ∀ x y, F x y = G (rx x) (ry y))
    (x : X₁) (y : Y₁) :
    (randCommPullback rx ry P).fnErrProb F x y = P.fnErrProb G (rx x) (ry y) := by
  classical
  dsimp only [RandCommProtocol.fnErrProb, randCommPullback]
  rw [FinDist.expect_map]
  refine P.expect_congr fun e _ => ?_
  rw [detCommPullback_eval, hFG x y]

/-- Submatrix monotonicity of `HasRandCCCost`. -/
theorem hasRandCCCost_of_isSubmatrix {m n a b : Nat} {F : BoolMat a b} {G : BoolMat m n}
    {ε : ℝ} {c : Nat} (hsub : F.IsSubmatrix G) (hG : HasRandCCCost G ε c) :
    HasRandCCCost F ε c := by
  obtain ⟨rx, ry, _, _, hFG⟩ := hsub
  obtain ⟨P, hcost, herr⟩ := hG
  refine ⟨randCommPullback rx ry P, (randCommPullback_cost_le rx ry P).trans hcost, fun x y => ?_⟩
  rw [randCommPullback_fnErrProb rx ry P F G hFG x y]
  exact herr (rx x) (ry y)

/-- Minimum public-coin randomized communication cost `R_ε(F)` of `F`. -/
noncomputable def randCC {X Y : Type} (F : X → Y → Bool) (ε : ℝ) : Nat :=
  sInf {c : Nat | HasRandCCCost F ε c}

/-- Standard `1 / 3`-error randomized communication complexity `R(F) := R_{1/3}(F)`. -/
noncomputable def randCCThird {X Y : Type} (F : X → Y → Bool) : Nat :=
  randCC F (1 / 3)

/-- Trivial deterministic protocol: Alice sends her `⌈log₂ m⌉`-bit row index, then Bob outputs
`F i j` in one bit, giving `HasRandCCCost F ε (Nat.clog 2 m + 1)`. -/
theorem hasRandCCCost_trivial_le_clog {m n : Nat} (F : BoolMat m n) {ε : ℝ} (hε : 0 ≤ ε) :
    HasRandCCCost F ε (Nat.clog 2 m + 1) := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨FinDist.pure (.leaf false), Nat.zero_le _, fun i _ => ?_⟩
    exact Fin.elim0 i
  · let b := Nat.clog 2 m
    have hmb : m ≤ 2 ^ b := Nat.le_pow_clog (by decide) m
    let idxOf : Fin m → Fin (2 ^ b) := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hmb⟩
    let cont : Fin (2 ^ b) → DetCommProtocol (Fin m) (Fin n) Bool := fun v =>
      .bob (fun j => if h : v.val < m then F ⟨v.val, h⟩ j else false)
        (.leaf false) (.leaf true)
    let π : DetCommProtocol (Fin m) (Fin n) Bool := sendFinAlice b idxOf cont
    have hcost : π.ccCost ≤ b + 1 := by
      refine sendFinAlice_ccCost_le 1 b idxOf cont fun v => ?_
      simp [cont, DetCommProtocol.ccCost]
    have heval : ∀ i j, π.eval i j = F i j := by
      intro i j
      dsimp only [π]
      rw [sendFinAlice_eval]
      dsimp only [cont, idxOf, DetCommProtocol.eval]
      simp only [i.isLt, ↓reduceDIte]
      cases F i j <;> rfl
    refine ⟨FinDist.pure π, ?_, fun i j => ?_⟩
    · refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
      simp only [FinDist.pure, List.mem_singleton] at he
      rw [he]
      exact hcost
    · classical
      simp only [RandCommProtocol.fnErrProb, FinDist.expect_pure, heval i j, ↓reduceIte]
      exact hε

/-- The identically-`false` matrix has randomized communication cost `0`. -/
theorem hasRandCCCost_zero_mat (m n : Nat) {ε : ℝ} (hε : 0 ≤ ε) :
    HasRandCCCost (fun (_ : Fin m) (_ : Fin n) => false) ε 0 := by
  refine ⟨FinDist.pure (.leaf false), ?_, ?_⟩
  · refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
    simp only [FinDist.pure, List.mem_singleton] at he
    rw [he]
    simp [DetCommProtocol.ccCost]
  · intro _ _
    classical
    simp only [RandCommProtocol.fnErrProb, FinDist.expect_pure, DetCommProtocol.eval, ↓reduceIte]
    exact hε

/-- `randCC F ε` is achieved by a valid protocol whenever `0 ≤ ε`. -/
theorem randCC_spec {m n : Nat} (F : BoolMat m n) {ε : ℝ} (hε : 0 ≤ ε) :
    HasRandCCCost F ε (randCC F ε) :=
  Nat.sInf_mem (s := {c : Nat | HasRandCCCost F ε c})
    ⟨Nat.clog 2 m + 1, hasRandCCCost_trivial_le_clog F hε⟩

/-- Upper bound criterion for `randCC F ε`. -/
theorem randCC_le_of_has {X Y : Type} {F : X → Y → Bool} {ε : ℝ} {c : Nat}
    (h : HasRandCCCost F ε c) : randCC F ε ≤ c :=
  Nat.sInf_le h

/-- `R(F) ≤ ⌈log₂ m⌉ + 1` for every `m × n` Boolean matrix. -/
theorem randCCThird_le_clog {m n : Nat} (F : BoolMat m n) :
    randCCThird F ≤ Nat.clog 2 m + 1 :=
  randCC_le_of_has (hasRandCCCost_trivial_le_clog F (by norm_num))

/-- `randCC` is monotone under taking submatrices. -/
theorem randCC_le_of_isSubmatrix {m n a b : Nat} {F : BoolMat a b} {G : BoolMat m n}
    {ε : ℝ} (hε : 0 ≤ ε) (hsub : F.IsSubmatrix G) :
    randCC F ε ≤ randCC G ε :=
  randCC_le_of_has (hasRandCCCost_of_isSubmatrix hsub (randCC_spec G hε))

/-- `R(F) ≤ R(G)` whenever `F` is a submatrix of `G`. -/
theorem randCCThird_le_of_isSubmatrix {m n a b : Nat} {F : BoolMat a b} {G : BoolMat m n}
    (hsub : F.IsSubmatrix G) :
    randCCThird F ≤ randCCThird G :=
  randCC_le_of_isSubmatrix (by norm_num) hsub

/-- `R(0) = 0` for any all-false `m × n` matrix. -/
theorem randCCThird_zero_mat (m n : Nat) :
    randCCThird (fun (_ : Fin m) (_ : Fin n) => false) = 0 :=
  Nat.eq_zero_of_le_zero (randCC_le_of_has (hasRandCCCost_zero_mat m n (by norm_num)))

/-- Monotonicity of `HasRandCCCost` in the cost bound. -/
theorem hasRandCCCost_mono_cost {X Y α : Type} {F : X → Y → α} {ε : ℝ} {c₁ c₂ : Nat}
    (h : HasRandCCCost F ε c₁) (hle : c₁ ≤ c₂) : HasRandCCCost F ε c₂ := by
  obtain ⟨P, hP, herr⟩ := h
  exact ⟨P, hP.trans hle, herr⟩

/-- Monotonicity of `HasRandCCCost` in the error parameter. -/
theorem hasRandCCCost_mono_err {X Y α : Type} {F : X → Y → α} {ε₁ ε₂ : ℝ} {c : Nat}
    (h : HasRandCCCost F ε₁ c) (hle : ε₁ ≤ ε₂) : HasRandCCCost F ε₂ c := by
  obtain ⟨P, hP, herr⟩ := h
  exact ⟨P, hP, fun x y => (herr x y).trans hle⟩

/-! ## Section 2: Discrepancy Lower Bound for `RandCommProtocol` -/

/-- Rectangle discrepancy of Boolean matrix `M` on combinatorial rectangle `A × B` under
input distribution `μ`. -/
noncomputable def rectDisc {m n : Nat} (μ : InputDist (Fin m × Fin n)) (M : BoolMat m n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) : ℝ :=
  |∑ i ∈ A, ∑ j ∈ B, μ.prob (i, j) * sgn (M i j)|

/-- Rectangle discrepancy equals `|Pr_μ[M = 0 ∧ (i,j) ∈ A × B] - Pr_μ[M = 1 ∧ (i,j) ∈ A × B]|`. -/
theorem rectDisc_eq_abs_sub {m n : Nat} (μ : InputDist (Fin m × Fin n)) (M : BoolMat m n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) :
    rectDisc μ M A B =
      |(∑ i ∈ A, ∑ j ∈ B, if M i j = false then μ.prob (i, j) else 0) -
        (∑ i ∈ A, ∑ j ∈ B, if M i j = true then μ.prob (i, j) else 0)| := by
  dsimp only [rectDisc]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases M i j <;> simp [sgn]

/-- Rectangle discrepancy is always nonnegative. -/
theorem rectDisc_nonneg {m n : Nat} (μ : InputDist (Fin m × Fin n)) (M : BoolMat m n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) :
    0 ≤ rectDisc μ M A B :=
  abs_nonneg _

/-- **Multiplicative Discrepancy Lower Bound for `RandCommProtocol`:**
If `∀ A B, rectDisc μ M A B ≤ D` and `P` computes `M` with error `≤ ε`, then
`1 - 2 * ε ≤ 2 ^ P.cost * D`. -/
theorem randComm_discrepancy_mul_lb {m n : Nat} (M : BoolMat m n)
    (μ : InputDist (Fin m × Fin n)) (D ε : ℝ)
    (hD : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)), rectDisc μ M A B ≤ D)
    (P : RandCommProtocol (Fin m) (Fin n) Bool) (_hε : 0 ≤ ε)
    (hP : ∀ i j, P.fnErrProb M i j ≤ ε) :
    1 - 2 * ε ≤ (2 : ℝ) ^ P.cost * D := by
  classical
  have hD0 : 0 ≤ D := (rectDisc_nonneg μ M ∅ ∅).trans (hD ∅ ∅)
  let Ψ : Fin m → Fin n → ℝ := fun i j => μ.prob (i, j) * sgn (M i j)
  have hΨD : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
      |∑ a ∈ A, ∑ b ∈ B, Ψ a b| ≤ D := hD
  have hcorr_tot : (∑ i : Fin m, ∑ j : Fin n, Ψ i j * sgn (M i j)) = 1 := by
    have hpt : ∀ i j, Ψ i j * sgn (M i j) = μ.prob (i, j) := fun i j => by
      dsimp only [Ψ]
      rw [mul_assoc, sgn_mul_self, mul_one]
    simp_rw [hpt]
    rw [← Fintype.sum_prod_type']
    exact μ.sum_one
  have hub_pt : ∀ e ∈ P.entries,
      (∑ i : Fin m, ∑ j : Fin n, Ψ i j * sgn (e.2.eval i j)) ≤ (2 : ℝ) ^ P.cost * D := by
    intro e he
    have hcw := corr_le_weighted Ψ D hΨD e.2 Finset.univ Finset.univ
    have hpow : (2 : ℝ) ^ e.2.ccCost ≤ (2 : ℝ) ^ P.cost :=
      pow_le_pow_right₀ (by norm_num) (P.ccCost_le_cost e he)
    exact (le_abs_self _).trans (hcw.trans (mul_le_mul_of_nonneg_right hpow hD0))
  have hub_exp : P.expect (fun π => ∑ i : Fin m, ∑ j : Fin n, Ψ i j * sgn (π.eval i j)) ≤
      (2 : ℝ) ^ P.cost * D := by
    rw [← P.expect_const ((2 : ℝ) ^ P.cost * D)]
    exact P.expect_le_expect hub_pt
  have hdiff_pt : ∀ i j (π : DetCommProtocol (Fin m) (Fin n) Bool),
      Ψ i j * sgn (M i j) - Ψ i j * sgn (π.eval i j) ≤
        2 * μ.prob (i, j) * (if π.eval i j = M i j then (0 : ℝ) else 1) := by
    intro i j π
    by_cases heq : π.eval i j = M i j
    · simp only [heq, ↓reduceIte, mul_zero, sub_self, le_refl]
    · simp only [heq, ↓reduceIte, mul_one]
      have hsub : Ψ i j * sgn (M i j) - Ψ i j * sgn (π.eval i j) =
          Ψ i j * (sgn (M i j) - sgn (π.eval i j)) := by ring
      rw [hsub]
      calc Ψ i j * (sgn (M i j) - sgn (π.eval i j))
          ≤ |Ψ i j * (sgn (M i j) - sgn (π.eval i j))| := le_abs_self _
        _ = |Ψ i j| * |sgn (M i j) - sgn (π.eval i j)| := abs_mul _ _
        _ = μ.prob (i, j) * |sgn (M i j) - sgn (π.eval i j)| := by
            have hΨabs : |Ψ i j| = μ.prob (i, j) := by
              dsimp only [Ψ]
              rw [abs_mul, abs_sgn, mul_one, abs_of_nonneg (μ.nonneg (i, j))]
            rw [hΨabs]
        _ ≤ μ.prob (i, j) * (|sgn (M i j)| + |sgn (π.eval i j)|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (μ.nonneg (i, j))
        _ = 2 * μ.prob (i, j) := by rw [abs_sgn, abs_sgn]; ring
  have hdiff_exp : ∀ i j,
      Ψ i j * sgn (M i j) - P.expect (fun π => Ψ i j * sgn (π.eval i j)) ≤
        2 * ε * μ.prob (i, j) := by
    intro i j
    have hconst : Ψ i j * sgn (M i j) = P.expect (fun _ => Ψ i j * sgn (M i j)) :=
      (P.expect_const _).symm
    have hsub : P.expect (fun _ => Ψ i j * sgn (M i j)) -
        P.expect (fun π => Ψ i j * sgn (π.eval i j)) =
        P.expect (fun π => Ψ i j * sgn (M i j) - Ψ i j * sgn (π.eval i j)) := by
      have hadd := P.expect_finset_sum ({0, 1} : Finset Nat) (fun k π =>
        if k = 0 then Ψ i j * sgn (M i j) else -(Ψ i j * sgn (π.eval i j)))
      have hsum2 : (∑ k ∈ ({0, 1} : Finset Nat), P.expect (fun π =>
          if k = 0 then Ψ i j * sgn (M i j) else -(Ψ i j * sgn (π.eval i j)))) =
          P.expect (fun _ => Ψ i j * sgn (M i j)) +
            P.expect (fun π => -(Ψ i j * sgn (π.eval i j))) := by
        rw [Finset.sum_pair (by decide)]
        simp
      have hneg : P.expect (fun π => -(Ψ i j * sgn (π.eval i j))) =
          -P.expect (fun π => Ψ i j * sgn (π.eval i j)) := by
        have := P.expect_const_mul (-1) (fun (π : DetCommProtocol (Fin m) (Fin n) Bool) =>
          Ψ i j * sgn (π.eval i j))
        simpa using this
      have hpt2 : (fun (π : DetCommProtocol (Fin m) (Fin n) Bool) =>
          ∑ k ∈ ({0, 1} : Finset Nat),
            if k = 0 then Ψ i j * sgn (M i j) else -(Ψ i j * sgn (π.eval i j))) =
          (fun π => Ψ i j * sgn (M i j) - Ψ i j * sgn (π.eval i j)) := by
        funext π
        rw [Finset.sum_pair (by decide)]
        simp [sub_eq_add_neg]
      rw [hpt2, hsum2, hneg] at hadd
      linarith
    rw [hconst, hsub]
    calc P.expect (fun π => Ψ i j * sgn (M i j) - Ψ i j * sgn (π.eval i j))
        ≤ P.expect (fun π => 2 * μ.prob (i, j) *
            (if π.eval i j = M i j then (0 : ℝ) else 1)) :=
          P.expect_le_expect fun e _ => hdiff_pt i j e.2
      _ = 2 * μ.prob (i, j) * P.fnErrProb M i j := by
          rw [P.expect_const_mul]
          congr 1
          dsimp only [RandCommProtocol.fnErrProb]
          refine P.expect_congr fun e _ => ?_
          by_cases heq : e.2.eval i j = M i j <;> simp [heq]
      _ ≤ 2 * μ.prob (i, j) * ε :=
          mul_le_mul_of_nonneg_left (hP i j) (by positivity [μ.nonneg (i, j)])
      _ = 2 * ε * μ.prob (i, j) := by ring
  have hsum_diff : (1 : ℝ) -
      P.expect (fun π => ∑ i : Fin m, ∑ j : Fin n, Ψ i j * sgn (π.eval i j)) ≤ 2 * ε := by
    have hswap : P.expect (fun π => ∑ i : Fin m, ∑ j : Fin n, Ψ i j * sgn (π.eval i j)) =
        ∑ i : Fin m, ∑ j : Fin n, P.expect (fun π => Ψ i j * sgn (π.eval i j)) := by
      rw [P.expect_finset_sum]
      refine Finset.sum_congr rfl fun i _ => P.expect_finset_sum Finset.univ _
    rw [← hcorr_tot, hswap]
    simp_rw [← Finset.sum_sub_distrib]
    calc ∑ i : Fin m, ∑ j : Fin n,
          (Ψ i j * sgn (M i j) - P.expect (fun π => Ψ i j * sgn (π.eval i j)))
        ≤ ∑ i : Fin m, ∑ j : Fin n, 2 * ε * μ.prob (i, j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hdiff_exp i j
      _ = 2 * ε * ∑ i : Fin m, ∑ j : Fin n, μ.prob (i, j) := by
          simp_rw [← Finset.mul_sum]
      _ = 2 * ε := by
          rw [← Fintype.sum_prod_type', μ.sum_one, mul_one]
  linarith

/-- Discrepancy lower bound specialized to `randCCThird M = R_{1/3}(M)`. -/
theorem randCCThird_discrepancy_mul_lb {m n : Nat} (M : BoolMat m n)
    (μ : InputDist (Fin m × Fin n)) (D : ℝ)
    (hD : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)), rectDisc μ M A B ≤ D) :
    (1 : ℝ) ≤ 3 * (2 : ℝ) ^ randCCThird M * D := by
  obtain ⟨P, hcost, herr⟩ := randCC_spec M (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hlb := randComm_discrepancy_mul_lb M μ D (1 / 3) hD P (by norm_num) herr
  have hD0 : 0 ≤ D := (rectDisc_nonneg μ M ∅ ∅).trans (hD ∅ ∅)
  have hpow : (2 : ℝ) ^ P.cost ≤ (2 : ℝ) ^ randCCThird M :=
    pow_le_pow_right₀ (by norm_num) hcost
  have hmul : (2 : ℝ) ^ P.cost * D ≤ (2 : ℝ) ^ randCCThird M * D :=
    mul_le_mul_of_nonneg_right hpow hD0
  linarith

/-- Strict discrepancy certificate `3 * 2 ^ w * D < 1` forces `w < R(M)`. -/
theorem lt_randCCThird_of_rectDisc_lt {m n : Nat} (M : BoolMat m n)
    (μ : InputDist (Fin m × Fin n)) (D : ℝ) (w : Nat)
    (hD : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)), rectDisc μ M A B ≤ D)
    (hlt : 3 * (2 : ℝ) ^ w * D < 1) :
    w < randCCThird M := by
  by_contra hle
  have hle' : randCCThird M ≤ w := Nat.le_of_not_lt hle
  have hD0 : 0 ≤ D := (rectDisc_nonneg μ M ∅ ∅).trans (hD ∅ ∅)
  have hpow : (2 : ℝ) ^ randCCThird M ≤ (2 : ℝ) ^ w :=
    pow_le_pow_right₀ (by norm_num) hle'
  have h1 := randCCThird_discrepancy_mul_lb M μ D hD
  have h2 : 3 * (2 : ℝ) ^ randCCThird M * D ≤ 3 * (2 : ℝ) ^ w * D := by
    nlinarith
  linarith

/-- **Logarithmic Discrepancy Lower Bound (Theorem 2.2):**
If `rectDisc μ M ≤ D` (`0 < D`) and `0 < δ`, then `log₂ (2 * δ / D) ≤ c` for any protocol of
cost `c` with error `≤ 1 / 2 - δ`, and in particular `log₂ (1 / (3 * D)) ≤ R(M)`. -/
theorem randComm_discrepancy_log_lb {m n : Nat} (M : BoolMat m n)
    (μ : InputDist (Fin m × Fin n)) (D δ : ℝ) (hDpos : 0 < D) (hδpos : 0 < δ)
    (hδhalf : δ ≤ 1 / 2)
    (hD : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)), rectDisc μ M A B ≤ D)
    {c : Nat} (hc : HasRandCCCost M (1 / 2 - δ) c) :
    Real.logb 2 (2 * δ / D) ≤ (c : ℝ) := by
  obtain ⟨P, hcost, herr⟩ := hc
  have hε : 0 ≤ 1 / 2 - δ := by linarith
  have hlb := randComm_discrepancy_mul_lb M μ D (1 / 2 - δ) hD P hε herr
  have hpow_le : (2 : ℝ) ^ P.cost ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hcost
  have h2δ : 2 * δ ≤ (2 : ℝ) ^ c * D := by
    have h1 : (2 : ℝ) ^ P.cost * D ≤ (2 : ℝ) ^ c * D :=
      mul_le_mul_of_nonneg_right hpow_le hDpos.le
    linarith
  have hdiv : 2 * δ / D ≤ (2 : ℝ) ^ c := (div_le_iff₀ hDpos).mpr h2δ
  have hlog : Real.logb 2 (2 * δ / D) ≤ Real.logb 2 ((2 : ℝ) ^ c) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos (by linarith) hDpos) hdiv
  have hlog2 : Real.logb 2 ((2 : ℝ) ^ c) = (c : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  linarith

/-! ## Section 3: Normalized Protocol Counting & Pure-Rational Amplification (`Prop. 2.3`) -/

/-- Canonical full-depth-`d` binary deterministic communication protocol tree on `Fin n × Fin n`. -/
inductive NormProtocol (n : Nat) : Nat → Type where
  | leaf (out : Bool) : NormProtocol n 0
  | alice {d : Nat} (f : Fin n → Bool) (l r : NormProtocol n d) : NormProtocol n (d + 1)
  | bob {d : Nat} (g : Fin n → Bool) (l r : NormProtocol n d) : NormProtocol n (d + 1)

/-- Evaluate a normalized protocol tree `NormProtocol n d` on `(i, j)`. -/
def NormProtocol.eval {n : Nat} : ∀ {d : Nat}, NormProtocol n d → Fin n → Fin n → Bool
  | _, .leaf out, _, _ => out
  | _, .alice f l r, i, j => if f i then r.eval i j else l.eval i j
  | _, .bob g l r, i, j => if g j then r.eval i j else l.eval i j

/-- Pad a constant leaf output to a normalized protocol tree of exact depth `d`. -/
def NormProtocol.padLeaf (n : Nat) (out : Bool) : (d : Nat) → NormProtocol n d
  | 0 => .leaf out
  | d + 1 => .alice (fun _ => false) (padLeaf n out d) (padLeaf n out d)

/-- Padding a leaf preserves evaluation identically. -/
@[simp]
theorem NormProtocol.padLeaf_eval (n : Nat) (out : Bool) :
    ∀ (d : Nat) (i j : Fin n), (NormProtocol.padLeaf n out d).eval i j = out
  | 0, _, _ => rfl
  | d + 1, i, j => by
      dsimp only [padLeaf, eval]
      simp [padLeaf_eval n out d i j]

/-- Normalize any `DetCommProtocol (Fin n) (Fin n) Bool` of cost `≤ d` into `NormProtocol n d`. -/
def NormProtocol.normalize {n : Nat} :
    ∀ (d : Nat) (π : DetCommProtocol (Fin n) (Fin n) Bool),
      π.ccCost ≤ d → NormProtocol n d
  | d, .leaf out, _ => NormProtocol.padLeaf n out d
  | 0, .alice _ _ _, h => by simp [DetCommProtocol.ccCost] at h
  | 0, .bob _ _ _, h => by simp [DetCommProtocol.ccCost] at h
  | d + 1, .alice f l r, h =>
      have hl : l.ccCost ≤ d := by simp [DetCommProtocol.ccCost] at h; omega
      have hr : r.ccCost ≤ d := by simp [DetCommProtocol.ccCost] at h; omega
      .alice f (normalize d l hl) (normalize d r hr)
  | d + 1, .bob g l r, h =>
      have hl : l.ccCost ≤ d := by simp [DetCommProtocol.ccCost] at h; omega
      have hr : r.ccCost ≤ d := by simp [DetCommProtocol.ccCost] at h; omega
      .bob g (normalize d l hl) (normalize d r hr)

/-- Normalization preserves protocol evaluation on every input `(i, j)`. -/
@[simp]
theorem NormProtocol.normalize_eval {n : Nat} :
    ∀ (d : Nat) (π : DetCommProtocol (Fin n) (Fin n) Bool) (h : π.ccCost ≤ d)
      (i j : Fin n), (NormProtocol.normalize d π h).eval i j = π.eval i j
  | d, .leaf out, h, i, j => by simp [normalize, padLeaf_eval, DetCommProtocol.eval]
  | 0, .alice _ _ _, h, _, _ => by simp [DetCommProtocol.ccCost] at h
  | 0, .bob _ _ _, h, _, _ => by simp [DetCommProtocol.ccCost] at h
  | d + 1, .alice f l r, h, i, j => by
      dsimp only [normalize, eval, DetCommProtocol.eval]
      by_cases hfi : f i = true <;> simp [hfi, normalize_eval d]
  | d + 1, .bob g l r, h, i, j => by
      dsimp only [normalize, eval, DetCommProtocol.eval]
      by_cases hgj : g j = true <;> simp [hgj, normalize_eval d]

/-- Depth-`0` equivalence `NormProtocol n 0 ≃ Bool`. -/
def normProtocolZeroEquiv (n : Nat) : NormProtocol n 0 ≃ Bool where
  toFun := fun | .leaf out => out
  invFun := fun out => .leaf out
  left_inv := fun | .leaf _ => rfl
  right_inv := fun _ => rfl

/-- Depth-`(d + 1)` equivalence decomposing `NormProtocol n (d + 1)` into Alice/Bob nodes. -/
def normProtocolSuccEquiv (n d : Nat) :
    NormProtocol n (d + 1) ≃
      ((Fin n → Bool) × NormProtocol n d × NormProtocol n d) ⊕
      ((Fin n → Bool) × NormProtocol n d × NormProtocol n d) where
  toFun := fun
    | .alice f l r => Sum.inl (f, l, r)
    | .bob g l r => Sum.inr (g, l, r)
  invFun := fun
    | Sum.inl (f, l, r) => .alice f l r
    | Sum.inr (g, l, r) => .bob g l r
  left_inv := fun
    | .alice _ _ _ => rfl
    | .bob _ _ _ => rfl
  right_inv := fun
    | Sum.inl (_, _, _) => rfl
    | Sum.inr (_, _, _) => rfl

-- Finite type instance on `NormProtocol n d`.
noncomputable instance instFintypeNormProtocol (n : Nat) :
    ∀ (d : Nat), Fintype (NormProtocol n d)
  | 0 => Fintype.ofEquiv Bool (normProtocolZeroEquiv n).symm
  | d + 1 =>
      let _ := instFintypeNormProtocol n d
      Fintype.ofEquiv _ (normProtocolSuccEquiv n d).symm

/-- Exact cardinality formula `|NormProtocol n d| = 2 ^ ((n + 2) * 2 ^ d - (n + 1))`. -/
theorem card_normProtocol_eq (n : Nat) :
    ∀ (d : Nat), Fintype.card (NormProtocol n d) = 2 ^ ((n + 2) * 2 ^ d - (n + 1))
  | 0 => by
      have he : Fintype.card (NormProtocol n 0) = Fintype.card Bool :=
        Fintype.card_congr (normProtocolZeroEquiv n)
      rw [he, Fintype.card_bool]
      have hexp : (n + 2) * 2 ^ 0 - (n + 1) = 1 := by simp
      rw [hexp, pow_one]
  | d + 1 => by
      have he : Fintype.card (NormProtocol n (d + 1)) =
          Fintype.card
            (((Fin n → Bool) × NormProtocol n d × NormProtocol n d) ⊕
             ((Fin n → Bool) × NormProtocol n d × NormProtocol n d)) :=
        Fintype.card_congr (normProtocolSuccEquiv n d)
      rw [he, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [card_normProtocol_eq n d]
      have hge : n + 1 ≤ (n + 2) * 2 ^ d := by
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        nlinarith
      have hpow : 2 ^ (n + 1) * (2 ^ ((n + 2) * 2 ^ d - (n + 1))) ^ 2 =
          2 ^ ((n + 2) * 2 ^ (d + 1) - (n + 1)) := by
        rw [← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2d]
        zify [hge]
        have hge2 : n + 1 ≤ (n + 2) * (2 * 2 ^ d) := by nlinarith
        zify [hge2]
        ring
      calc 2 ^ n * (2 ^ ((n + 2) * 2 ^ d - (n + 1)) * 2 ^ ((n + 2) * 2 ^ d - (n + 1))) +
            2 ^ n * (2 ^ ((n + 2) * 2 ^ d - (n + 1)) * 2 ^ ((n + 2) * 2 ^ d - (n + 1)))
          = 2 * 2 ^ n * (2 ^ ((n + 2) * 2 ^ d - (n + 1))) ^ 2 := by ring
        _ = 2 ^ (n + 1) * (2 ^ ((n + 2) * 2 ^ d - (n + 1))) ^ 2 := by
            rw [Nat.mul_comm 2 (2 ^ n), ← Nat.pow_succ]
        _ = 2 ^ ((n + 2) * 2 ^ (d + 1) - (n + 1)) := hpow

/-- Upper bound `|NormProtocol n d| ≤ 2 ^ ((n + 2) * 2 ^ d)`. -/
theorem card_normProtocol_le (n d : Nat) :
    Fintype.card (NormProtocol n d) ≤ 2 ^ ((n + 2) * 2 ^ d) := by
  rw [card_normProtocol_eq]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

/-- `t`-fold i.i.d. product distribution `D ^⊗ t` over `Fin t → α`. -/
def finDistPow {α : Type} (D : FinDist α) : (t : Nat) → FinDist (Fin t → α)
  | 0 => FinDist.pure Fin.elim0
  | t + 1 => (D.prod (finDistPow D t)).map fun p => Fin.cons p.1 p.2

/-- Every tuple in the support of `finDistPow D t` has every coordinate drawn from `D.entries`. -/
theorem finDistPow_mem_entries {α : Type} (D : FinDist α) :
    ∀ (t : Nat) (e : ℝ × (Fin t → α)), e ∈ (finDistPow D t).entries →
      ∀ r : Fin t, ∃ e₀ ∈ D.entries, e₀.2 = e.2 r
  | 0, _, _, r => Fin.elim0 r
  | t + 1, e, he, r => by
      dsimp only [finDistPow, FinDist.map] at he
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp he
      have hsnd : e.2 = Fin.cons p.2.1 p.2.2 := by
        have := congrArg Prod.snd hpe
        simpa using this.symm
      dsimp only [FinDist.prod] at hp
      obtain ⟨e₁, he₁, hm⟩ := List.mem_flatMap.mp hp
      obtain ⟨e₂, he₂, hp_eq⟩ := List.mem_map.mp hm
      have hp1 : p.2.1 = e₁.2 := by
        have := congrArg (fun z => z.2.1) hp_eq
        simpa using this.symm
      have hp2 : p.2.2 = e₂.2 := by
        have := congrArg (fun z => z.2.2) hp_eq
        simpa using this.symm
      rw [hsnd, hp1, hp2]
      refine Fin.cases ⟨e₁, he₁, rfl⟩ (fun r' => ?_) r
      exact finDistPow_mem_entries D t e₂ he₂ r'

/-- Expected value of a product observable under `finDistPow D t`. -/
theorem finDistPow_expect_prod {α : Type} (D : FinDist α) (g : α → ℝ) :
    ∀ (t : Nat), (finDistPow D t).expect (fun f => ∏ r : Fin t, g (f r)) = (D.expect g) ^ t
  | 0 => by simp [finDistPow]
  | t + 1 => by
      dsimp only [finDistPow]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have h1 : ∀ a : α, (finDistPow D t).expect (fun f =>
            ∏ r : Fin (t + 1), g ((Fin.cons a f : Fin (t + 1) → α) r)) =
          g a * (finDistPow D t).expect (fun f => ∏ r : Fin t, g (f r)) := by
        intro a
        have hpt : (fun f : Fin t → α =>
              ∏ r : Fin (t + 1), g ((Fin.cons a f : Fin (t + 1) → α) r)) =
            (fun f : Fin t → α => g a * ∏ r : Fin t, g (f r)) := by
          funext f
          rw [Fin.prod_univ_succ]
          simp [Fin.cons_zero, Fin.cons_succ]
        rw [hpt, FinDist.expect_const_mul]
      simp_rw [h1, finDistPow_expect_prod D g t]
      have h2 : D.expect (fun a => g a * (D.expect g) ^ t) =
          (D.expect g) ^ t * D.expect g := by
        have hpt : (fun a => g a * (D.expect g) ^ t) = (fun a => (D.expect g) ^ t * g a) := by
          funext a; ring
        rw [hpt, FinDist.expect_const_mul]
      rw [h2, pow_succ]

/-- Markov selection on `FinDist`: if `D.expect h < 1`, some entry `e ∈ D.entries` has `h e.2 < 1`. -/
theorem finDist_exists_lt_one {α : Type} (D : FinDist α) {h : α → ℝ}
    (hlt : D.expect h < 1) : ∃ e ∈ D.entries, h e.2 < 1 := by
  by_contra hnone
  push Not at hnone
  have hge : 1 ≤ D.expect h := by
    rw [← D.expect_const 1]
    exact D.expect_le_expect fun e he => hnone e he
  linarith

/-- Rational Markov penalty function: `3 / 2` on an error, `2 / 3` on a correct output. -/
noncomputable def markovPhi (err : Bool) : ℝ :=
  if err then (3 / 2 : ℝ) else (2 / 3 : ℝ)

/-- Under error probability `≤ 1 / 3`, the expected Markov penalty is `≤ 17 / 18`. -/
theorem expect_markovPhi_le {X Y : Type} (P : RandCommProtocol X Y Bool)
    (F : X → Y → Bool) (x : X) (y : Y) (herr : P.fnErrProb F x y ≤ 1 / 3) :
    P.expect (fun π => markovPhi (π.eval x y != F x y)) ≤ 17 / 18 := by
  classical
  have hdecomp : (fun π : DetCommProtocol X Y Bool => markovPhi (π.eval x y != F x y)) =
      (fun π => (2 / 3 : ℝ) + (5 / 6 : ℝ) * (if π.eval x y = F x y then 0 else 1)) := by
    funext π
    by_cases heq : π.eval x y = F x y
    · simp [markovPhi, heq]
    · simp [markovPhi, heq]; norm_num
  have hexp_eq : P.expect (fun π => (2 / 3 : ℝ) +
      (5 / 6 : ℝ) * (if π.eval x y = F x y then 0 else 1)) =
      (2 / 3 : ℝ) + (5 / 6 : ℝ) * P.fnErrProb F x y := by
    have hadd := P.expect_finset_sum ({0, 1} : Finset Nat) (fun k π =>
      if k = 0 then (2 / 3 : ℝ) else (5 / 6 : ℝ) * (if π.eval x y = F x y then 0 else 1))
    have hpt : (fun π : DetCommProtocol X Y Bool => ∑ k ∈ ({0, 1} : Finset Nat),
        if k = 0 then (2 / 3 : ℝ) else (5 / 6 : ℝ) * (if π.eval x y = F x y then 0 else 1)) =
        (fun π => (2 / 3 : ℝ) + (5 / 6 : ℝ) * (if π.eval x y = F x y then 0 else 1)) := by
      funext π; rw [Finset.sum_pair (by decide)]; simp
    rw [hpt] at hadd
    rw [hadd, Finset.sum_pair (by decide)]
    have h0' : P.expect (fun π => if (0 : Nat) = 0 then (2 / 3 : ℝ)
        else (5 / 6 : ℝ) * (if π.eval x y = F x y then 0 else 1)) = 2 / 3 := by
      simpa using P.expect_const (2 / 3 : ℝ)
    have h1' : P.expect (fun π => if (1 : Nat) = 0 then (2 / 3 : ℝ)
        else (5 / 6 : ℝ) * (if π.eval x y = F x y then 0 else 1)) =
        (5 / 6 : ℝ) * P.fnErrProb F x y := by
      have hmul := P.expect_const_mul (5 / 6 : ℝ) (fun π : DetCommProtocol X Y Bool =>
        if π.eval x y = F x y then (0 : ℝ) else 1)
      have hfeq : P.expect (fun π => if π.eval x y = F x y then (0 : ℝ) else 1) =
          P.fnErrProb F x y := by
        dsimp only [RandCommProtocol.fnErrProb]
        refine P.expect_congr fun e _ => ?_
        by_cases heq : e.2.eval x y = F x y <;> simp [heq]
      have hsimp : P.expect (fun π => if (1 : Nat) = 0 then (2 / 3 : ℝ)
          else (5 / 6 : ℝ) * (if π.eval x y = F x y then 0 else 1)) =
          P.expect (fun π => (5 / 6 : ℝ) * (if π.eval x y = F x y then 0 else 1)) :=
        P.expect_congr fun _ _ => by simp
      rw [hsimp, hmul, hfeq]
    rw [h0', h1']
  rw [hdecomp, hexp_eq]
  linarith

/-- Whenever at least `k + 1` of `2 * k + 1` trials err, the product of `markovPhi` is `≥ 1`. -/
theorem one_le_prod_markovPhi_of_maj_err {t k : Nat} (ht : t = 2 * k + 1)
    (err : Fin t → Bool)
    (hmaj : k + 1 ≤ (Finset.univ.filter fun r : Fin t => err r = true).card) :
    (1 : ℝ) ≤ ∏ r : Fin t, markovPhi (err r) := by
  classical
  let Bset := Finset.univ.filter fun r : Fin t => err r = true
  let Gset := Finset.univ.filter fun r : Fin t => err r ≠ true
  have hdisj : Disjoint Bset Gset := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : Bset ∪ Gset = Finset.univ := by
    ext r; simp only [Bset, Gset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : err r = true <;> simp [h]
  have hcard : Bset.card + Gset.card = t := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsplit : (∏ r : Fin t, markovPhi (err r)) =
      (∏ r ∈ Bset, markovPhi (err r)) * (∏ r ∈ Gset, markovPhi (err r)) := by
    rw [← Finset.prod_union hdisj, hunion]
  have hB : (∏ r ∈ Bset, markovPhi (err r)) = (3 / 2 : ℝ) ^ Bset.card := by
    have hpt : ∀ r ∈ Bset, markovPhi (err r) = (3 / 2 : ℝ) := fun r hr => by
      simp [(Finset.mem_filter.mp hr).2, markovPhi]
    rw [Finset.prod_congr rfl hpt, Finset.prod_const]
  have hG : (∏ r ∈ Gset, markovPhi (err r)) = (2 / 3 : ℝ) ^ Gset.card := by
    have hpt : ∀ r ∈ Gset, markovPhi (err r) = (2 / 3 : ℝ) := fun r hr => by
      have hf : err r = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hr).2
      simp [hf, markovPhi]
    rw [Finset.prod_congr rfl hpt, Finset.prod_const]
  rw [hsplit, hB, hG]
  have hBge : k + 1 ≤ Bset.card := hmaj
  have hG_le_B : Gset.card ≤ Bset.card := by omega
  calc (1 : ℝ)
      = (3 / 2 : ℝ) ^ Gset.card * (2 / 3 : ℝ) ^ Gset.card := by
          rw [← mul_pow]; norm_num
    _ ≤ (3 / 2 : ℝ) ^ Bset.card * (2 / 3 : ℝ) ^ Gset.card := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) hG_le_B

/-- Pure-rational amplification arithmetic bound:
`n ^ 2 * (17 / 18) ^ (36 * Nat.log 2 n + 19) < 1` for all `n ≥ 1`. -/
theorem markov_amp_num_bound {n : Nat} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * (17 / 18 : ℝ) ^ (36 * Nat.log 2 n + 19) < 1 := by
  have h13 : (17 / 18 : ℝ) ^ 13 < 1 / 2 := by
    have hnat : 2 * 17 ^ 13 < 18 ^ 13 := by decide
    have hreal : (2 : ℝ) * 17 ^ 13 < 18 ^ 13 := by exact_mod_cast hnat
    rw [div_pow]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h26 : (17 / 18 : ℝ) ^ 26 < 1 / 4 := by
    calc (17 / 18 : ℝ) ^ 26
        = ((17 / 18 : ℝ) ^ 13) ^ 2 := by ring
      _ < (1 / 2 : ℝ) ^ 2 := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 17 / 18) 13]
      _ = 1 / 4 := by norm_num
  have h36 : (17 / 18 : ℝ) ^ 36 < 1 / 4 := by
    have hle : (17 / 18 : ℝ) ^ 36 ≤ (17 / 18 : ℝ) ^ 26 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    linarith
  have h19 : (17 / 18 : ℝ) ^ 19 < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by decide)
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.cast_one, one_pow, one_mul, Nat.log_one_right, mul_zero, zero_add]
    exact h19
  · have hn2 : 2 ≤ n := by omega
    have hL1 : 1 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by decide) (by omega : n ≠ 0)).mpr (by omega)
    set L := Nat.log 2 n
    have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hn2_lt : (n : ℝ) ^ 2 < 4 * (4 : ℝ) ^ L := by
      have hnat : n ^ 2 < 4 * 4 ^ L := by
        calc n ^ 2
            < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hn_lt (by decide)
          _ = (2 ^ L * 2) ^ 2 := by rw [Nat.pow_succ 2 L]
          _ = 4 * (2 ^ L) ^ 2 := by ring
          _ = 4 * (2 ^ 2) ^ L := by rw [← Nat.pow_mul, Nat.mul_comm L 2, Nat.pow_mul]
          _ = 4 * 4 ^ L := by norm_num
      exact_mod_cast hnat
    have h54 : (17 / 18 : ℝ) ^ 54 < 1 / 16 := by
      have h52 : (17 / 18 : ℝ) ^ 52 < 1 / 16 := by
        calc (17 / 18 : ℝ) ^ 52
            = ((17 / 18 : ℝ) ^ 26) ^ 2 := by ring
          _ < (1 / 4 : ℝ) ^ 2 := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 17 / 18) 26]
          _ = 1 / 16 := by norm_num
      have hle : (17 / 18 : ℝ) ^ 54 ≤ (17 / 18 : ℝ) ^ 52 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
      linarith
    obtain ⟨L', hL'⟩ := Nat.exists_eq_add_of_le' hL1
    have hexp_pos : (0 : ℝ) < (17 / 18 : ℝ) ^ (36 * L + 19) := by positivity
    have h55_le : (17 / 18 : ℝ) ^ 55 ≤ (17 / 18 : ℝ) ^ 54 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    have hpow_le_one : (4 * (17 / 18 : ℝ) ^ 36) ^ L' ≤ 1 :=
      pow_le_one₀ (by positivity) (by linarith)
    calc (n : ℝ) ^ 2 * (17 / 18 : ℝ) ^ (36 * L + 19)
        < (4 * (4 : ℝ) ^ L) * (17 / 18 : ℝ) ^ (36 * L + 19) :=
          mul_lt_mul_of_pos_right hn2_lt hexp_pos
      _ = (16 * (17 / 18 : ℝ) ^ 55) * (4 * (17 / 18 : ℝ) ^ 36) ^ L' := by
          have hexp : 36 * L + 19 = 55 + 36 * L' := by omega
          rw [hexp, hL', pow_add, pow_add, pow_mul]
          have h4mul : (4 : ℝ) ^ L' * (4 : ℝ) ^ 1 = 4 * (4 : ℝ) ^ L' := by ring
          have hmp : (4 : ℝ) ^ L' * ((17 / 18 : ℝ) ^ 36) ^ L' =
              (4 * (17 / 18 : ℝ) ^ 36) ^ L' := (mul_pow _ _ _).symm
          rw [h4mul]
          calc 4 * (4 * (4 : ℝ) ^ L') * ((17 / 18 : ℝ) ^ 55 * ((17 / 18 : ℝ) ^ 36) ^ L')
              = 16 * (17 / 18 : ℝ) ^ 55 * ((4 : ℝ) ^ L' * ((17 / 18 : ℝ) ^ 36) ^ L') := by ring
            _ = (16 * (17 / 18 : ℝ) ^ 55) * (4 * (17 / 18 : ℝ) ^ 36) ^ L' := by rw [hmp]
      _ ≤ (16 * (17 / 18 : ℝ) ^ 54) * 1 :=
          mul_le_mul (by linarith) hpow_le_one (by positivity) (by positivity)
      _ < 1 := by linarith

/-- **Derandomized Normalized Majority Representation (Proposition 2.3 core):**
Every `n × n` Boolean matrix (`n ≥ 1`) with `HasRandCCCost M (1 / 3) c` equals the pointwise
majority of `36 * Nat.log 2 n + 19` deterministic `NormProtocol n c` trees. -/
theorem randComm_derandomize_norm {n c : Nat} (hn : 1 ≤ n) (M : BoolMat n n)
    (hM : HasRandCCCost M (1 / 3) c) :
    ∃ tup : Fin (36 * Nat.log 2 n + 19) → NormProtocol n c,
      ∀ i j : Fin n,
        M i j = decide (18 * Nat.log 2 n + 10 ≤
          (Finset.univ.filter fun r : Fin (36 * Nat.log 2 n + 19) =>
            (tup r).eval i j = true).card) := by
  classical
  obtain ⟨P, hcost, herr⟩ := hM
  let k := 18 * Nat.log 2 n + 9
  let t := 2 * k + 1
  have ht_eq : t = 36 * Nat.log 2 n + 19 := by dsimp only [t, k]; omega
  let Pt := finDistPow P t
  let phiProd : Fin n → Fin n → (Fin t → DetCommProtocol (Fin n) (Fin n) Bool) → ℝ :=
    fun i j tup => ∏ r : Fin t, markovPhi ((tup r).eval i j != M i j)
  let totalPhi : (Fin t → DetCommProtocol (Fin n) (Fin n) Bool) → ℝ :=
    fun tup => ∑ i : Fin n, ∑ j : Fin n, phiProd i j tup
  have hpair_exp : ∀ i j : Fin n, Pt.expect (phiProd i j) ≤ (17 / 18 : ℝ) ^ t := by
    intro i j
    dsimp only [Pt, phiProd]
    rw [finDistPow_expect_prod P (fun π => markovPhi (π.eval i j != M i j)) t]
    have hnn : 0 ≤ P.expect fun π => markovPhi (π.eval i j != M i j) := by
      rw [← P.expect_const 0]
      exact P.expect_le_expect fun e _ => by
        dsimp only [markovPhi]; split_ifs <;> norm_num
    exact pow_le_pow_left₀ hnn (expect_markovPhi_le P M i j (herr i j)) t
  have htot_lt : Pt.expect totalPhi < 1 := by
    dsimp only [totalPhi]
    rw [Pt.expect_finset_sum]
    calc ∑ i : Fin n, Pt.expect (fun tup => ∑ j : Fin n, phiProd i j tup)
        = ∑ i : Fin n, ∑ j : Fin n, Pt.expect (phiProd i j) := by
          refine Finset.sum_congr rfl fun i _ => Pt.expect_finset_sum Finset.univ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (17 / 18 : ℝ) ^ t :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair_exp i j
      _ = (n : ℝ) ^ 2 * (17 / 18 : ℝ) ^ (36 * Nat.log 2 n + 19) := by
          simp [ht_eq, Finset.sum_const, nsmul_eq_mul]; ring
      _ < 1 := markov_amp_num_bound hn
  obtain ⟨e, he_mem, he_lt⟩ := finDist_exists_lt_one Pt htot_lt
  have hsup : ∀ r : Fin t, (e.2 r).ccCost ≤ c := by
    intro r
    obtain ⟨e₀, he₀, hr⟩ := finDistPow_mem_entries P t e he_mem r
    rw [← hr]
    exact (P.ccCost_le_cost e₀ he₀).trans hcost
  let eFin : Fin (36 * Nat.log 2 n + 19) ≃ Fin t := finCongr ht_eq.symm
  let tupDet : Fin (36 * Nat.log 2 n + 19) → DetCommProtocol (Fin n) (Fin n) Bool :=
    fun r => e.2 (eFin r)
  have hsup' : ∀ r : Fin (36 * Nat.log 2 n + 19), (tupDet r).ccCost ≤ c :=
    fun r => hsup (eFin r)
  let tupNorm : Fin (36 * Nat.log 2 n + 19) → NormProtocol n c :=
    fun r => NormProtocol.normalize c (tupDet r) (hsup' r)
  refine ⟨tupNorm, fun i j => ?_⟩
  have hphi_lt : phiProd i j e.2 < 1 := by
    have hle : phiProd i j e.2 ≤ totalPhi e.2 := by
      have hrow : phiProd i j e.2 ≤ ∑ j' : Fin n, phiProd i j' e.2 :=
        Finset.single_le_sum (f := fun j' => phiProd i j' e.2)
          (fun j' _ => Finset.prod_nonneg fun r _ => by
            dsimp only [markovPhi]; split_ifs <;> norm_num) (Finset.mem_univ j)
      have hcol : (∑ j' : Fin n, phiProd i j' e.2) ≤ ∑ i' : Fin n, ∑ j' : Fin n, phiProd i' j' e.2 :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, phiProd i' j' e.2)
          (fun i' _ => Finset.sum_nonneg fun j' _ =>
            Finset.prod_nonneg fun r _ => by dsimp only [markovPhi]; split_ifs <;> norm_num)
          (Finset.mem_univ i)
      exact hrow.trans hcol
    linarith
  have hmaj_lt : (Finset.univ.filter fun r : Fin t =>
      ((e.2 r).eval i j != M i j) = true).card < k + 1 := by
    by_contra hge
    have hge' : k + 1 ≤ (Finset.univ.filter fun r : Fin t =>
        ((e.2 r).eval i j != M i j) = true).card := by omega
    have h1 := one_le_prod_markovPhi_of_maj_err rfl (fun r => (e.2 r).eval i j != M i j) hge'
    exact not_lt_of_ge h1 hphi_lt
  have hmaj_lt' : (Finset.univ.filter fun r : Fin (36 * Nat.log 2 n + 19) =>
      ((tupNorm r).eval i j != M i j) = true).card < 18 * Nat.log 2 n + 10 := by
    have hcard_eq : (Finset.univ.filter fun r : Fin (36 * Nat.log 2 n + 19) =>
          ((tupNorm r).eval i j != M i j) = true).card =
        (Finset.univ.filter fun r : Fin t =>
          ((e.2 r).eval i j != M i j) = true).card := by
      refine Finset.card_nbij' (fun r => eFin r) (fun r => eFin.symm r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        simpa [tupNorm, tupDet] using hr
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        simpa [tupNorm, tupDet] using hr
      · intro r _; exact eFin.symm_apply_apply r
      · intro r _; exact eFin.apply_symm_apply r
    rw [hcard_eq]
    exact hmaj_lt
  let Tset := Finset.univ.filter fun r : Fin (36 * Nat.log 2 n + 19) => (tupNorm r).eval i j = true
  let Fset := Finset.univ.filter fun r : Fin (36 * Nat.log 2 n + 19) => (tupNorm r).eval i j = false
  have hTF_disj : Disjoint Tset Fset := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
  have hTF_univ : Tset ∪ Fset = Finset.univ := by
    ext r; simp only [Tset, Fset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases (tupNorm r).eval i j <;> simp
  have hTF_card : Tset.card + Fset.card = 36 * Nat.log 2 n + 19 := by
    rw [← Finset.card_union_of_disjoint hTF_disj, hTF_univ, Finset.card_univ, Fintype.card_fin]
  cases hMij : M i j
  · have herr_eq : (Finset.univ.filter fun r : Fin (36 * Nat.log 2 n + 19) =>
        ((tupNorm r).eval i j != M i j) = true) = Tset := by
      ext r; simp [Tset, hMij]
    rw [herr_eq] at hmaj_lt'
    have hfalse : ¬ (18 * Nat.log 2 n + 10 ≤ Tset.card) := by omega
    exact (decide_eq_false hfalse).symm
  · have herr_eq : (Finset.univ.filter fun r : Fin (36 * Nat.log 2 n + 19) =>
        ((tupNorm r).eval i j != M i j) = true) = Fset := by
      ext r; simp [Fset, hMij]
    rw [herr_eq] at hmaj_lt'
    have htrue : 18 * Nat.log 2 n + 10 ≤ Tset.card := by omega
    exact (decide_eq_true htrue).symm

/-- **Proposition 2.3 (Counting Matrices with Bounded Randomized Communication):**
The number of `n × n` Boolean matrices `M` with `randCCThird M ≤ c` is at most
`2 ^ ((n + 2) * 2 ^ c * (36 * Nat.log 2 n + 19))`. -/
theorem prop2_3_randCC_matrix_count_le (n c : Nat) :
    (Finset.univ.filter fun M : BoolMat n n => randCCThird M ≤ c).card ≤
      2 ^ ((n + 2) * 2 ^ c * (36 * Nat.log 2 n + 19)) := by
  classical
  by_cases hn : n = 0
  · subst hn
    have hcard : (Finset.univ.filter fun M : BoolMat 0 0 => randCCThird M ≤ c).card ≤ 1 := by
      have h1 := Finset.card_filter_le (Finset.univ : Finset (BoolMat 0 0)) (fun M => randCCThird M ≤ c)
      simpa using h1
    exact hcard.trans Nat.one_le_two_pow
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    let decode : (Fin (36 * Nat.log 2 n + 19) → NormProtocol n c) → BoolMat n n :=
      fun tup i j => decide (18 * Nat.log 2 n + 10 ≤
        (Finset.univ.filter fun r : Fin (36 * Nat.log 2 n + 19) =>
          (tup r).eval i j = true).card)
    have hsub : (Finset.univ.filter fun M : BoolMat n n => randCCThird M ≤ c) ⊆
        Finset.univ.image decode := by
      intro M hM
      have hc : randCCThird M ≤ c := (Finset.mem_filter.mp hM).2
      have hhas : HasRandCCCost M (1 / 3) c :=
        hasRandCCCost_mono_cost (randCC_spec M (by norm_num)) hc
      obtain ⟨tup, htup⟩ := randComm_derandomize_norm hn1 M hhas
      refine Finset.mem_image.mpr ⟨tup, Finset.mem_univ tup, ?_⟩
      ext i j
      exact (htup i j).symm
    calc (Finset.univ.filter fun M : BoolMat n n => randCCThird M ≤ c).card
        ≤ (Finset.univ.image decode).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (36 * Nat.log 2 n + 19) → NormProtocol n c)).card :=
          Finset.card_image_le
      _ = (Fintype.card (NormProtocol n c)) ^ (36 * Nat.log 2 n + 19) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      _ ≤ (2 ^ ((n + 2) * 2 ^ c)) ^ (36 * Nat.log 2 n + 19) :=
          Nat.pow_le_pow_left (card_normProtocol_le n c) _
      _ = 2 ^ ((n + 2) * 2 ^ c * (36 * Nat.log 2 n + 19)) := by rw [← Nat.pow_mul]

/-! ## Section 4: Row-Zeroing Discrete Intermediate Value Theorem -/

/-- Replace row `i₀` of `M` by all-`false`. -/
def zeroRow {m n : Nat} (M : BoolMat m n) (i₀ : Fin m) : BoolMat m n :=
  fun i j => if i = i₀ then false else M i j

/-- Replace all rows `i` with `i.val < k` by all-`false`. -/
def zeroRowsPrefix {m n : Nat} (M : BoolMat m n) (k : Nat) : BoolMat m n :=
  fun i j => if i.val < k then false else M i j

/-- Zeroing rows monotonically reduces `true` entries (`zeroRowsPrefix M k i j = true → M i j = true`). -/
theorem zeroRowsPrefix_le {m n : Nat} (M : BoolMat m n) (k : Nat) (i : Fin m) (j : Fin n)
    (h : zeroRowsPrefix M k i j = true) : M i j = true := by
  dsimp only [zeroRowsPrefix] at h
  by_cases hlt : i.val < k <;> simp [hlt] at h
  exact h

/-- At `k = 0`, `zeroRowsPrefix M 0 = M`. -/
theorem zeroRowsPrefix_zero {m n : Nat} (M : BoolMat m n) : zeroRowsPrefix M 0 = M := by
  ext i j
  simp [zeroRowsPrefix]

/-- At `k = m`, `zeroRowsPrefix M m` is identically `false`. -/
theorem zeroRowsPrefix_full {m n : Nat} (M : BoolMat m n) :
    zeroRowsPrefix M m = fun _ _ => false := by
  ext i j
  simp [zeroRowsPrefix, i.isLt]

/-- `zeroRowsPrefix M (k + 1)` equals `zeroRow (zeroRowsPrefix M k) ⟨k, hk⟩` when `k < m`. -/
theorem zeroRowsPrefix_succ {m n : Nat} (M : BoolMat m n) {k : Nat} (hk : k < m) :
    zeroRowsPrefix M (k + 1) = zeroRow (zeroRowsPrefix M k) ⟨k, hk⟩ := by
  ext i j
  dsimp only [zeroRowsPrefix, zeroRow]
  by_cases hi : i.val = k
  · have hfin : i = ⟨k, hk⟩ := Fin.ext hi
    simp [hfin]
  · have hne : i ≠ ⟨k, hk⟩ := fun h => hi (congrArg Fin.val h)
    have hiff : i.val < k + 1 ↔ i.val < k := by omega
    simp [hne, hiff]

/-- Modifying a single row `i₀` can increase `R(M)` from `R(zeroRow M i₀)` to at most
`max (R(zeroRow M i₀) + 1) 2`. -/
theorem zeroRow_randCCThird_step {m n : Nat} (M : BoolMat m n) (i₀ : Fin m) :
    randCCThird M ≤ max (randCCThird (zeroRow M i₀) + 1) 2 := by
  classical
  obtain ⟨P, hcost, herr⟩ := randCC_spec (zeroRow M i₀) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  let rowProto : DetCommProtocol (Fin m) (Fin n) Bool :=
    .bob (fun j => M i₀ j) (.leaf false) (.leaf true)
  let liftDet : DetCommProtocol (Fin m) (Fin n) Bool → DetCommProtocol (Fin m) (Fin n) Bool :=
    fun π => .alice (fun i => decide (i = i₀)) π rowProto
  let P' : RandCommProtocol (Fin m) (Fin n) Bool := P.map liftDet
  have hcost' : P'.cost ≤ max (randCCThird (zeroRow M i₀) + 1) 2 := by
    refine RandCommProtocol.cost_le_of_all P' _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hc₀ : e₀.2.ccCost ≤ randCCThird (zeroRow M i₀) :=
      (P.ccCost_le_cost e₀ he₀).trans hcost
    have hrow_cost : rowProto.ccCost = 1 := by simp [rowProto, DetCommProtocol.ccCost]
    dsimp only [liftDet, DetCommProtocol.ccCost]
    rw [hrow_cost]
    omega
  have herr' : ∀ i j, P'.fnErrProb M i j ≤ 1 / 3 := by
    intro i j
    dsimp only [RandCommProtocol.fnErrProb, P']
    rw [FinDist.expect_map]
    by_cases hi : i = i₀
    · subst hi
      refine le_of_eq_of_le ?_ (by norm_num : (0 : ℝ) ≤ 1 / 3)
      trans P.expect (fun _ => (0 : ℝ))
      · refine P.expect_congr fun e _ => ?_
        dsimp only [liftDet, rowProto, DetCommProtocol.eval]
        by_cases hM : M i j = true <;> simp [hM]
      · exact P.expect_const 0
    · have hzm : zeroRow M i₀ i j = M i j := by simp [zeroRow, hi]
      refine le_trans (le_of_eq ?_) (herr i j)
      dsimp only [RandCommProtocol.fnErrProb]
      refine P.expect_congr fun e _ => ?_
      dsimp only [liftDet, DetCommProtocol.eval]
      simp [hi, hzm]
  exact randCC_le_of_has ⟨P', hcost', herr'⟩

/-- Adjacent prefix-zeroed matrices satisfy `R(M_k) ≤ max (R(M_{k+1}) + 1) 2`. -/
theorem zeroRowsPrefix_step {m n : Nat} (M : BoolMat m n) {k : Nat} (hk : k < m) :
    randCCThird (zeroRowsPrefix M k) ≤ max (randCCThird (zeroRowsPrefix M (k + 1)) + 1) 2 := by
  rw [zeroRowsPrefix_succ M hk]
  exact zeroRow_randCCThird_step (zeroRowsPrefix M k) ⟨k, hk⟩

/-- **Row-Zeroing Discrete Intermediate Value Theorem:**
For any `w ≥ 2` with `w ≤ R(M)`, there exists `k ≤ m` such that `R(zeroRowsPrefix M k) = w`. -/
theorem row_zeroing_discrete_ivt {m n : Nat} (M : BoolMat m n) (w : Nat)
    (hw2 : 2 ≤ w) (hwM : w ≤ randCCThird M) :
    ∃ k ≤ m, randCCThird (zeroRowsPrefix M k) = w := by
  classical
  let S : Finset Nat := (Finset.range (m + 1)).filter fun k => randCCThird (zeroRowsPrefix M k) ≤ w
  have hm_mem : m ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩
    rw [zeroRowsPrefix_full, randCCThird_zero_mat]
    omega
  have hS_ne : S.Nonempty := ⟨m, hm_mem⟩
  let k := S.min' hS_ne
  have hk_mem : k ∈ S := Finset.min'_mem S hS_ne
  have hk_range : k < m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_le_w : randCCThird (zeroRowsPrefix M k) ≤ w := (Finset.mem_filter.mp hk_mem).2
  refine ⟨k, Nat.le_of_lt_succ hk_range, ?_⟩
  by_cases hk0 : k = 0
  · rw [hk0, zeroRowsPrefix_zero] at hk_le_w ⊢
    omega
  · have hkm : k - 1 < m := by omega
    have hk1_not : k - 1 ∉ S := by
      intro hmem
      have hmin := Finset.min'_le S (k - 1) hmem
      omega
    have hk1_gt : w < randCCThird (zeroRowsPrefix M (k - 1)) := by
      by_contra hle
      have hle' : randCCThird (zeroRowsPrefix M (k - 1)) ≤ w := by omega
      exact hk1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle'⟩)
    have hstep := zeroRowsPrefix_step M hkm
    have hsucc : k - 1 + 1 = k := by omega
    rw [hsucc] at hstep
    omega

end PNP.HHH21DiscrepancyMatrixCore
