/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.RandomizedQueryAndCommCore
import PNP.CommunicationComplexityClassesCore

/-!
# Distributed Estimation Core, Naive Sampling, and Efron–Stein Debiasing (`GMRSW25` §§1.2, 2.1)

This module formalizes the foundational distributed estimation model (`EE_{f,ε}`) and the
variance-reduction / Efron–Stein debiasing machinery from Section 2.1 of Parikshit Gopalan,
Raghu Meka, Prasad Raghavendra, Mihir Singhal, and Avi Wigderson, *The communication complexity
of distributed estimation* (`https://arxiv.org/abs/2511.21015`,
`doi:10.48550/arXiv.2511.21015`):

1. **Distributed Estimation (`EE_{f,ε}`) on `FinDist` & `InputDist`:**
   - Target expectation `distEstTarget f p q := (p.prod q).expect (fun xy => f xy.1 xy.2)`,
     deterministic composition `detBind`, `PubRandProtocol` to `RandCommProtocol` compilation,
     and public-coin distributed estimation complexity `HasRandEEBound` / `HasRandInputEEBound`.
   - `finVariance`, Chebyshev tail `finDist_chebyshev`, and `Fin (12 * s)` order-statistic
     median amplification (`median12s`) wrapping `majority_amp_two_pow` for real-valued protocols.
2. **Quantized Local Sampling & Baseline Random Sampling (`Algorithm 1`, `Theorem 2.1`):**
   - `finDistIid` i.i.d. product distributions with exact coordinate (`iid_expect_coord`) and
     pair (`iid_expect_pair`) factorization, plus quantized uniform-coin approximation
     `quantizeFinDist` (`≤ 2 |X| / M` error).
   - **Algorithm 1 / Theorem 2.1 (`thm2_1_random_sampling_ub`):** any `[-1, 1]`-bounded function
     with a `c`-bit two-way `O(ε)`-additive protocol admits an `O~(c / ε^2)`-bit distributed
     estimation protocol.
3. **Efron–Stein Debiaser `g(x, y)`, One-Way Estimator (`Lemma 2.5`), & Variance Bound
   (`Lemma 2.3`, `Lemma 2.6`, `f(x,y) = 2x - 1` Separation):**
   - Defines `efronSteinDebias p q f x y = E_{a∼p}[f a y] + E_{b∼q}[f x b] - f x y`.
   - Proves **Lemma 2.3 (`lemma2_3_row_col_unbiased`):** row-wise and column-wise unbiasedness.
   - Proves **Lemma 2.6 (`lemma2_6_grid_estimator_variance`):** exact `Var[z] ≤ 16 / k^2` via
     annihilation of all three off-diagonal covariance blocks, contrasted with the `1 / k`
     variance of the naive `k × k` estimator on `f(x, y) = 2x - 1`
     (`naive_grid_separation_two_x_sub_one`).
   - Defines explicit one-way protocols (`PubOneWayAliceProto`, `PubOneWayBobProto`) and scalar
     rounding (`roundUnitBits`, `⌈log₂(80/ε)⌉`), proving **Lemma 2.5
     (`lemma2_5_one_way_g_estimator`)** with distinct inner sample count `k_inner = O(1/ε^2)`.
-/

set_option autoImplicit false

namespace PNP.GMRSWDistributedEstimationCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore
open PNP.RandomizedQueryAndCommCore
open PNP.CommunicationComplexityClassesCore

/-! ## Section 1: Distributed Estimation `EE_{f,ε}` & Protocol Combinators -/

section DistEstModel

/-- Target expectation `𝔼_{x ∼ p, y ∼ q}[f(x, y)]` for distributed estimation `EE_{f,ε}`. -/
def distEstTarget {X Y : Type} (f : X → Y → ℝ) (p : FinDist X) (q : FinDist Y) : ℝ :=
  (p.prod q).expect (fun xy => f xy.1 xy.2)

/-- Iterated expectation formula for `distEstTarget`. -/
theorem distEstTarget_eq_iter {X Y : Type} (f : X → Y → ℝ) (p : FinDist X) (q : FinDist Y) :
    distEstTarget f p q = p.expect fun x => q.expect fun y => f x y := by
  unfold distEstTarget
  exact FinDist.expect_prod p q (fun xy => f xy.1 xy.2)

/-- Linearity of `FinDist.expect` under pointwise addition. -/
theorem finDist_expect_add {α : Type} (D : FinDist α) (g₁ g₂ : α → ℝ) :
    D.expect (fun a => g₁ a + g₂ a) = D.expect g₁ + D.expect g₂ := by
  unfold FinDist.expect
  induction D.entries with
  | nil => simp
  | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- Linearity of `FinDist.expect` under pointwise subtraction. -/
theorem finDist_expect_sub {α : Type} (D : FinDist α) (g₁ g₂ : α → ℝ) :
    D.expect (fun a => g₁ a - g₂ a) = D.expect g₁ - D.expect g₂ := by
  have h : (fun a => g₁ a - g₂ a) = fun a => g₁ a + (-1) * g₂ a := by
    funext a; ring
  rw [h, finDist_expect_add, D.expect_const_mul]
  ring

/-- Symmetry of product expectations (`D₁.expect (D₂.expect g) = D₂.expect (D₁.expect (swap g))`). -/
theorem finDist_expect_prod_comm {α β : Type} (D₁ : FinDist α) (D₂ : FinDist β)
    (g : α → β → ℝ) :
    D₁.expect (fun a => D₂.expect fun b => g a b) =
      D₂.expect (fun b => D₁.expect fun a => g a b) := by
  have haux : ∀ L : List (ℝ × α),
      (L.map fun e => e.1 * D₂.expect (fun b => g e.2 b)).sum =
        D₂.expect (fun b => (L.map fun e => e.1 * g e.2 b).sum) := by
    intro L
    induction L with
    | nil =>
        simp only [List.map_nil, List.sum_nil]
        exact (D₂.expect_const 0).symm
    | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, ← D₂.expect_const_mul, ← finDist_expect_add]
  exact haux D₁.entries

/-- If `|g a| ≤ B` everywhere, then `|D.expect g| ≤ B`. -/
theorem abs_finDist_expect_le {α : Type} (D : FinDist α) (g : α → ℝ) {B : ℝ}
    (hB : ∀ a, |g a| ≤ B) : |D.expect g| ≤ B := by
  rw [abs_le]
  constructor
  · have h1 : D.expect (fun _ => -B) ≤ D.expect g :=
      D.expect_le_expect fun e _ => (abs_le.mp (hB e.2)).1
    rwa [D.expect_const] at h1
  · have h2 : D.expect g ≤ D.expect (fun _ => B) :=
      D.expect_le_expect fun e _ => (abs_le.mp (hB e.2)).2
    rwa [D.expect_const] at h2

/-- Pointwise bound `|f x y| ≤ 1` implies `|distEstTarget f p q| ≤ 1`. -/
theorem abs_distEstTarget_le_one {X Y : Type} (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1)
    (p : FinDist X) (q : FinDist Y) : |distEstTarget f p q| ≤ 1 :=
  abs_finDist_expect_le (p.prod q) (fun xy => f xy.1 xy.2) fun xy => hf xy.1 xy.2

/-- Sub-additivity of `FinDist.prob` under Boolean OR. -/
theorem finDist_prob_or_le {α : Type} (D : FinDist α) (P Q : α → Bool) :
    D.prob (fun a => P a || Q a) ≤ D.prob P + D.prob Q := by
  unfold FinDist.prob
  rw [← finDist_expect_add]
  refine D.expect_le_expect fun e _ => ?_
  by_cases hP : P e.2 = true <;> by_cases hQ : Q e.2 = true <;> simp [hP, hQ]

/-- Monotonicity of `FinDist.prob` under pointwise implication. -/
theorem finDist_prob_mono {α : Type} (D : FinDist α) {P Q : α → Bool}
    (h : ∀ a, P a = true → Q a = true) : D.prob P ≤ D.prob Q := by
  unfold FinDist.prob
  refine D.expect_le_expect fun e _ => ?_
  by_cases hp : P e.2 = true
  · simp [hp, h e.2 hp]
  · cases Q e.2 <;> simp [hp]

/-- Union bound on `FinDist.prob` over a finite family of bad events `Fin k`. -/
theorem finDist_prob_exists_le {α : Type} (D : FinDist α) (k : Nat) (B : Fin k → α → Bool) :
    D.prob (fun a => (List.finRange k).any fun i => B i a) ≤
      ∑ i : Fin k, D.prob (B i) := by
  unfold FinDist.prob
  rw [← D.expect_finset_sum]
  refine D.expect_le_expect fun e _ => ?_
  by_cases hany : (List.finRange k).any (fun i => B i e.2) = true
  · simp only [hany, ↓reduceIte]
    obtain ⟨i₀, _, hi₀⟩ := List.any_eq_true.mp hany
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ (if B i e.2 = true then (1 : ℝ) else 0) := fun i _ => by split_ifs <;> norm_num
    have h1 := Finset.single_le_sum hnonneg (Finset.mem_univ i₀)
    simpa [hi₀] using h1
  · simp only [hany, Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

/-- Clamp a real value to `[-1, 1]`. -/
def clampUnit (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- Clamping to `[-1, 1]` stays inside `[-1, 1]`. -/
theorem abs_clampUnit_le_one (x : ℝ) : |clampUnit x| ≤ 1 := by
  unfold clampUnit
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Clamping never increases distance to any target `μ ∈ [-1, 1]`. -/
theorem abs_clampUnit_sub_le {μ : ℝ} (hμ : |μ| ≤ 1) (x : ℝ) :
    |clampUnit x - μ| ≤ |x - μ| := by
  rcases abs_le.mp hμ with ⟨hlo, hhi⟩
  unfold clampUnit
  rcases le_total 1 x with hx1 | hx1
  · rw [min_eq_left hx1, max_eq_right (by norm_num)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hx1]
    rcases le_total (-1) x with hxm | hxm
    · rw [max_eq_right hxm]
    · rw [max_eq_left hxm]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

/-- Uniform `FinDist` over `Fin N` (`0 < N`). -/
noncomputable def unifFinDist (N : Nat) (hN : 0 < N) : FinDist (Fin N) where
  entries := (List.finRange N).map fun i => ((N : ℝ)⁻¹, i)
  nonneg := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [List.map_map]
    have hconst : ((List.finRange N).map (Prod.fst ∘ fun i => ((N : ℝ)⁻¹, i))).sum =
        (N : ℝ) * (N : ℝ)⁻¹ := by
      have hlen : ((List.finRange N).map (Prod.fst ∘ fun i => ((N : ℝ)⁻¹, i))) =
          List.replicate N ((N : ℝ)⁻¹) := by
        apply List.ext_getElem
        · simp
        · intro i _ _
          simp
      rw [hlen, List.sum_replicate, nsmul_eq_mul]
    rw [hconst, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]

/-- Sum of `List.map g (List.finRange N)` equals `∑ i : Fin N, g i`. -/
theorem list_map_finRange_sum {M : Type*} [AddCommMonoid M] (N : Nat) (g : Fin N → M) :
    ((List.finRange N).map g).sum = ∑ i : Fin N, g i := by
  induction N with
  | zero => simp
  | succ m ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
      congr 1
      rw [List.map_map, ← ih]
      rfl

/-- Expected value under `unifFinDist N hN` is `(∑ i, g i) / N`. -/
theorem unifFinDist_expect {N : Nat} (hN : 0 < N) (g : Fin N → ℝ) :
    (unifFinDist N hN).expect g = (∑ i : Fin N, g i) / (N : ℝ) := by
  unfold unifFinDist FinDist.expect
  rw [List.map_map]
  have hsum : ((List.finRange N).map
      ((fun e : ℝ × Fin N => e.1 * g e.2) ∘ fun i => ((N : ℝ)⁻¹, i))).sum =
      (N : ℝ)⁻¹ * ((List.finRange N).map g).sum := by
    induction List.finRange N with
    | nil => simp
    | cons a rest ih =>
        simp only [List.map_cons, Function.comp_apply, List.sum_cons] at ih ⊢
        rw [ih, mul_add]
  rw [hsum, list_map_finRange_sum, div_eq_inv_mul]

/-- Uniform `FinDist` over an arbitrary finite nonempty type `α`. -/
noncomputable def unifTypeDist (α : Type) [Fintype α] [Nonempty α] : FinDist α :=
  (unifFinDist (Fintype.card α) Fintype.card_pos).map (Fintype.equivFin α).symm

/-- Expected value under `unifTypeDist α` is `(∑ a : α, g a) / Fintype.card α`. -/
theorem unifTypeDist_expect {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) :
    (unifTypeDist α).expect g = (∑ a : α, g a) / (Fintype.card α : ℝ) := by
  unfold unifTypeDist
  rw [FinDist.expect_map, unifFinDist_expect Fintype.card_pos]
  congr 1
  exact Fintype.sum_equiv (Fintype.equivFin α).symm (fun i => g ((Fintype.equivFin α).symm i))
    g (fun _ => rfl)

/-- For positive `M`, `unifTypeDist (Fin M)` and `unifFinDist M hM` have identical expectations. -/
theorem unifTypeDist_fin_expect {M : Nat} (hM : 0 < M) [Nonempty (Fin M)] (g : Fin M → ℝ) :
    (unifTypeDist (Fin M)).expect g = (unifFinDist M hM).expect g := by
  rw [unifTypeDist_expect, unifFinDist_expect hM, Fintype.card_fin]

/-- Product of two `unifTypeDist` equals `unifTypeDist (α × β)` in expectation. -/
theorem unifTypeDist_prod_expect {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (g : α × β → ℝ) :
    ((unifTypeDist α).prod (unifTypeDist β)).expect g = (unifTypeDist (α × β)).expect g := by
  rw [FinDist.expect_prod, unifTypeDist_expect, unifTypeDist_expect]
  simp_rw [unifTypeDist_expect]
  have hsum : (∑ a : α, (∑ b : β, g (a, b)) / (Fintype.card β : ℝ)) / (Fintype.card α : ℝ) =
      (∑ a : α, ∑ b : β, g (a, b)) / ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
    rw [← Finset.sum_div, div_div, mul_comm (Fintype.card β : ℝ)]
  rw [hsum, Fintype.sum_prod_type]
  congr 1
  simp [Fintype.card_prod]

private theorem list_nodup_map_sum {ι : Type} [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    (g : ι → ℝ) :
    (l.map g).sum = ∑ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.nodup_cons] at hl
      have hnot : a ∉ rest.toFinset := by simpa [List.mem_toFinset] using hl.1
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hl.2]

private theorem finset_toList_map_sum {ι : Type} (s : Finset ι) (g : ι → ℝ) :
    (s.toList.map g).sum = ∑ x ∈ s, g x := by
  classical
  rw [list_nodup_map_sum s.toList s.nodup_toList g, s.toList_toFinset]

/-- Convert a finite `InputDist ι` into a `FinDist ι` with identical expectations. -/
noncomputable def inputDistToFinDist {ι : Type} [Fintype ι] (μ : InputDist ι) : FinDist ι where
  entries := (Finset.univ : Finset ι).toList.map fun x => (μ.prob x, x)
  nonneg := by
    intro e he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact μ.nonneg x
  sum_one := by
    rw [List.map_map]
    change ((Finset.univ : Finset ι).toList.map μ.prob).sum = 1
    rw [finset_toList_map_sum]
    exact μ.sum_one

/-- `inputDistToFinDist μ` preserves expectations of all observables `g : ι → ℝ`. -/
theorem inputDistToFinDist_expect {ι : Type} [Fintype ι] (μ : InputDist ι) (g : ι → ℝ) :
    (inputDistToFinDist μ).expect g = μ.expect g := by
  unfold inputDistToFinDist FinDist.expect InputDist.expect
  rw [List.map_map]
  exact finset_toList_map_sum _ _

/-- Sequential composition (`bind`) of deterministic communication protocols. -/
def detBind {X Y α β : Type} (p₁ : DetCommProtocol X Y α) (p₂ : α → DetCommProtocol X Y β) :
    DetCommProtocol X Y β :=
  match p₁ with
  | .leaf a => p₂ a
  | .alice f l r => .alice f (detBind l p₂) (detBind r p₂)
  | .bob g l r => .bob g (detBind l p₂) (detBind r p₂)

/-- Evaluating `detBind p₁ p₂` runs `p₂ (p₁.eval x y)` on `(x, y)`. -/
theorem detBind_eval {X Y α β : Type} (p₁ : DetCommProtocol X Y α)
    (p₂ : α → DetCommProtocol X Y β) (x : X) (y : Y) :
    (detBind p₁ p₂).eval x y = (p₂ (p₁.eval x y)).eval x y := by
  induction p₁ with
  | leaf _ => rfl
  | alice f l r ihl ihr =>
      dsimp only [detBind, DetCommProtocol.eval]
      by_cases h : f x = true <;> simp [h, ihl, ihr]
  | bob g l r ihl ihr =>
      dsimp only [detBind, DetCommProtocol.eval]
      by_cases h : g y = true <;> simp [h, ihl, ihr]

/-- Communication cost of `detBind p₁ p₂` is at most `p₁.ccCost + c₂`. -/
theorem detBind_ccCost_le {X Y α β : Type} (p₁ : DetCommProtocol X Y α)
    (p₂ : α → DetCommProtocol X Y β) {c₂ : Nat} (hc₂ : ∀ a, (p₂ a).ccCost ≤ c₂) :
    (detBind p₁ p₂).ccCost ≤ p₁.ccCost + c₂ := by
  induction p₁ with
  | leaf a => simpa [detBind, DetCommProtocol.ccCost] using hc₂ a
  | alice _ l r ihl ihr =>
      dsimp only [detBind, DetCommProtocol.ccCost]
      omega
  | bob _ l r ihl ihr =>
      dsimp only [detBind, DetCommProtocol.ccCost]
      omega

/-- Sequential list execution of `k` deterministic protocols, returning all `k` outputs. -/
def detSeqList {X Y α : Type} : (k : Nat) → (Fin k → DetCommProtocol X Y α) →
    DetCommProtocol X Y (Fin k → α)
  | 0, _ => .leaf Fin.elim0
  | k + 1, πs =>
      detBind (πs 0) fun a =>
        detBind (detSeqList k (fun i => πs i.succ)) fun as =>
          .leaf (Fin.cases a as)

/-- `detSeqList` collects the exact coordinate evaluations of `πs`. -/
theorem detSeqList_eval {X Y α : Type} :
    ∀ (k : Nat) (πs : Fin k → DetCommProtocol X Y α) (x : X) (y : Y) (i : Fin k),
      (detSeqList k πs).eval x y i = (πs i).eval x y
  | 0, _, _, _, i => i.elim0
  | k + 1, πs, x, y, i => by
      dsimp only [detSeqList]
      rw [detBind_eval, detBind_eval, DetCommProtocol.eval]
      refine Fin.cases rfl (fun j => ?_) i
      exact detSeqList_eval k (fun j => πs j.succ) x y j

/-- `detSeqList` has communication cost at most the sum of the component costs. -/
theorem detSeqList_ccCost_le {X Y α : Type} :
    ∀ (k : Nat) (πs : Fin k → DetCommProtocol X Y α) (c : Nat),
      (∀ i, (πs i).ccCost ≤ c) → (detSeqList k πs).ccCost ≤ k * c
  | 0, _, _, _ => by simp [detSeqList, DetCommProtocol.ccCost]
  | k + 1, πs, c, hc => by
      dsimp only [detSeqList]
      have ih := detSeqList_ccCost_le k (fun i => πs i.succ) c (fun i => hc i.succ)
      have h2 : ∀ a : α, (detBind (detSeqList k fun i => πs i.succ)
          (fun as : Fin k → α => DetCommProtocol.leaf (Fin.cases (motive := fun _ => α) a as))).ccCost ≤
          k * c := fun a =>
        (detBind_ccCost_le (detSeqList k fun i => πs i.succ)
          (fun as : Fin k → α => DetCommProtocol.leaf (Fin.cases (motive := fun _ => α) a as))
          (c₂ := 0) (fun _ => Nat.le_refl 0)).trans (by simpa using ih)
      have h1 := detBind_ccCost_le (πs 0)
        (fun a => detBind (detSeqList k fun i => πs i.succ)
          (fun as : Fin k → α => DetCommProtocol.leaf (Fin.cases (motive := fun _ => α) a as))) h2
      have h0 := hc 0
      exact le_trans h1 (by
        have h := Nat.add_le_add_right h0 (k * c)
        rw [Nat.succ_mul, Nat.add_comm (k * c) c]
        exact h)

/-- Pull back a deterministic protocol along local preprocessors `ϕA` and `ϕB` at zero cost. -/
def detPrecomp {X' Y' X Y α : Type} (ϕA : X' → X) (ϕB : Y' → Y)
    (π : DetCommProtocol X Y α) : DetCommProtocol X' Y' α :=
  match π with
  | .leaf out => .leaf out
  | .alice f l r => .alice (fun x' => f (ϕA x')) (detPrecomp ϕA ϕB l) (detPrecomp ϕA ϕB r)
  | .bob g l r => .bob (fun y' => g (ϕB y')) (detPrecomp ϕA ϕB l) (detPrecomp ϕA ϕB r)

/-- Evaluation of `detPrecomp ϕA ϕB π`. -/
@[simp] theorem detPrecomp_eval {X' Y' X Y α : Type} (ϕA : X' → X) (ϕB : Y' → Y)
    (π : DetCommProtocol X Y α) (x' : X') (y' : Y') :
    (detPrecomp ϕA ϕB π).eval x' y' = π.eval (ϕA x') (ϕB y') := by
  induction π with
  | leaf _ => rfl
  | alice f l r ihl ihr =>
      dsimp only [detPrecomp, DetCommProtocol.eval]
      by_cases h : f (ϕA x') = true <;> simp [h, ihl, ihr]
  | bob g l r ihl ihr =>
      dsimp only [detPrecomp, DetCommProtocol.eval]
      by_cases h : g (ϕB y') = true <;> simp [h, ihl, ihr]

/-- Precomposition preserves communication cost identically. -/
@[simp] theorem detPrecomp_ccCost {X' Y' X Y α : Type} (ϕA : X' → X) (ϕB : Y' → Y)
    (π : DetCommProtocol X Y α) : (detPrecomp ϕA ϕB π).ccCost = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detPrecomp, DetCommProtocol.ccCost, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [detPrecomp, DetCommProtocol.ccCost, ihl, ihr]

/-- Map a deterministic protocol's leaf outputs along `h : α → β`. -/
def detMapOut {X Y α β : Type} (h : α → β) (π : DetCommProtocol X Y α) : DetCommProtocol X Y β :=
  match π with
  | .leaf a => .leaf (h a)
  | .alice f l r => .alice f (detMapOut h l) (detMapOut h r)
  | .bob g l r => .bob g (detMapOut h l) (detMapOut h r)

/-- Evaluation of `detMapOut h π`. -/
@[simp] theorem detMapOut_eval {X Y α β : Type} (h : α → β) (π : DetCommProtocol X Y α)
    (x : X) (y : Y) : (detMapOut h π).eval x y = h (π.eval x y) := by
  induction π with
  | leaf _ => rfl
  | alice f l r ihl ihr =>
      dsimp only [detMapOut, DetCommProtocol.eval]
      by_cases h : f x = true <;> simp [h, ihl, ihr]
  | bob g l r ihl ihr =>
      dsimp only [detMapOut, DetCommProtocol.eval]
      by_cases h : g y = true <;> simp [h, ihl, ihr]

/-- `detMapOut` preserves communication cost identically. -/
@[simp] theorem detMapOut_ccCost {X Y α β : Type} (h : α → β) (π : DetCommProtocol X Y α) :
    (detMapOut h π).ccCost = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detMapOut, DetCommProtocol.ccCost, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [detMapOut, DetCommProtocol.ccCost, ihl, ihr]

/-- Alice's worst-case transmitted bit count along any path of `π`. -/
def detAliceBits {X Y α : Type} : DetCommProtocol X Y α → Nat
  | .leaf _ => 0
  | .alice _ l r => max (detAliceBits l) (detAliceBits r) + 1
  | .bob _ l r => max (detAliceBits l) (detAliceBits r)

/-- Bob's worst-case transmitted bit count along any path of `π`. -/
def detBobBits {X Y α : Type} : DetCommProtocol X Y α → Nat
  | .leaf _ => 0
  | .alice _ l r => max (detBobBits l) (detBobBits r)
  | .bob _ l r => max (detBobBits l) (detBobBits r) + 1

/-- Alice's and Bob's bit budgets each satisfy `≤ π.ccCost`, and `ccCost ≤ alice + bob`. -/
theorem detAliceBits_bobBits_le_ccCost {X Y α : Type} (π : DetCommProtocol X Y α) :
    detAliceBits π ≤ π.ccCost ∧ detBobBits π ≤ π.ccCost ∧
    π.ccCost ≤ detAliceBits π + detBobBits π := by
  induction π with
  | leaf _ => simp [detAliceBits, detBobBits, DetCommProtocol.ccCost]
  | alice _ l r ihl ihr =>
      dsimp only [detAliceBits, detBobBits, DetCommProtocol.ccCost]
      omega
  | bob _ l r ihl ihr =>
      dsimp only [detAliceBits, detBobBits, DetCommProtocol.ccCost]
      omega

/-- Compile a `PubRandProtocol` into a `RandCommProtocol` with identical error rates. -/
noncomputable def pubRandToRandComm {X Y α : Type} (P : PubRandProtocol X Y α) :
    RandCommProtocol X Y α :=
  (unifFinDist P.R P.hR).map P.prot

/-- `pubRandToRandComm P` has communication cost at most `P.cost`. -/
theorem pubRandToRandComm_cost_le {X Y α : Type} (P : PubRandProtocol X Y α) :
    (pubRandToRandComm P).cost ≤ P.cost := by
  refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
  unfold pubRandToRandComm FinDist.map unifFinDist at he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  obtain ⟨r, _, hre⟩ := List.mem_map.mp he₀
  have h2 : e₀.2 = r := by simpa using (congrArg Prod.snd hre).symm
  rw [h2]
  exact P.cost_le r

/-- Probability under `pubRandToRandComm P` equals `countFin / R`. -/
theorem pubRandToRandComm_prob_eq {X Y α : Type} (P : PubRandProtocol X Y α)
    (pred : DetCommProtocol X Y α → Bool) :
    (pubRandToRandComm P).prob pred = (countFin (fun r => pred (P.prot r)) : ℝ) / (P.R : ℝ) := by
  unfold FinDist.prob pubRandToRandComm
  rw [FinDist.expect_map, unifFinDist_expect P.hR]
  congr 1
  unfold countFin
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Public-coin randomized distributed estimation complexity `R̄_{ε, δ}(f) ≤ c`:
there exists a `RandCommProtocol` of cost `≤ c` estimating `distEstTarget f p q` within `ε`
with failure probability at most `δ` on all `p : FinDist X`, `q : FinDist Y`. -/
def HasRandEEBound {X Y : Type} (f : X → Y → ℝ) (ε δ : ℝ) (c : Nat) : Prop :=
  ∃ P : RandCommProtocol (FinDist X) (FinDist Y) ℝ,
    P.cost ≤ c ∧
    ∀ (p : FinDist X) (q : FinDist Y),
      P.prob (fun π => decide (ε < |π.eval p q - distEstTarget f p q|)) ≤ δ

/-- Public-coin randomized distributed estimation on `InputDist X × InputDist Y` with explicit
per-player bit budgets `bA, bB`. -/
def HasRandInputEEBound {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → ℝ) (ε δ : ℝ) (bA bB : Nat) : Prop :=
  ∃ P : RandCommProtocol (InputDist X) (InputDist Y) ℝ,
    (∀ e ∈ P.entries, detAliceBits e.2 ≤ bA ∧ detBobBits e.2 ≤ bB) ∧
    ∀ (μA : InputDist X) (μB : InputDist Y),
      P.prob (fun π => decide (ε < |π.eval μA μB - (inputDistToFinDist μA).expect fun x =>
        (inputDistToFinDist μB).expect fun y => f x y|)) ≤ δ

/-- Any `HasRandEEBound` protocol immediately restricts to `HasRandInputEEBound` with
`bA = bB = c`. -/
theorem hasRandInputEEBound_of_hasRandEEBound {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → ℝ} {ε δ : ℝ} {c : Nat} (h : HasRandEEBound f ε δ c) :
    HasRandInputEEBound f ε δ c c := by
  obtain ⟨P, hcost, herr⟩ := h
  refine ⟨P.map (detPrecomp inputDistToFinDist inputDistToFinDist), ?_, fun μA μB => ?_⟩
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hπ := P.ccCost_le_cost e₀ he₀
    have hd : (detPrecomp (X' := InputDist X) (Y' := InputDist Y)
        inputDistToFinDist inputDistToFinDist e₀.2).ccCost = e₀.2.ccCost :=
      detPrecomp_ccCost _ _ _
    have hb2 := detAliceBits_bobBits_le_ccCost
      (detPrecomp inputDistToFinDist inputDistToFinDist e₀.2)
    dsimp only
    exact ⟨le_trans hb2.1 (hd.le.trans (hπ.trans hcost)),
      le_trans hb2.2.1 (hd.le.trans (hπ.trans hcost))⟩
  · unfold FinDist.prob
    rw [FinDist.expect_map]
    have htar : (inputDistToFinDist μA).expect (fun x => (inputDistToFinDist μB).expect fun y => f x y) =
        distEstTarget f (inputDistToFinDist μA) (inputDistToFinDist μB) :=
      (distEstTarget_eq_iter f _ _).symm
    have heq := herr (inputDistToFinDist μA) (inputDistToFinDist μB)
    unfold FinDist.prob at heq
    simpa only [detPrecomp_eval, htar] using heq

/-- Variance `𝔼[(h - 𝔼[h])^2]` of a real observable `h` under `D : FinDist α`. -/
def finVariance {α : Type} (D : FinDist α) (h : α → ℝ) : ℝ :=
  D.expect fun a => (h a - D.expect h) ^ 2

/-- Variance is nonnegative. -/
theorem finVariance_nonneg {α : Type} (D : FinDist α) (h : α → ℝ) :
    0 ≤ finVariance D h := by
  unfold finVariance
  rw [← D.expect_const 0]
  exact D.expect_le_expect fun e _ => sq_nonneg _

/-- Exact identity `𝔼[(h - c)^2] = Var[h] + (𝔼[h] - c)^2`, so `Var[h] ≤ 𝔼[(h - c)^2]`. -/
theorem finVariance_le_sq_const {α : Type} (D : FinDist α) (h : α → ℝ) (c : ℝ) :
    finVariance D h ≤ D.expect fun a => (h a - c) ^ 2 := by
  unfold finVariance
  set μ := D.expect h
  have h1 : ∀ a, (h a - c) ^ 2 = ((h a - μ) ^ 2 + 2 * (μ - c) * (h a - μ)) + (μ - c) ^ 2 := by
    intro a; ring
  have hexp_eq : D.expect (fun a => (h a - c) ^ 2) =
      D.expect (fun a => (h a - μ) ^ 2) +
        D.expect (fun a => 2 * (μ - c) * (h a - μ)) + (μ - c) ^ 2 := by
    simp_rw [h1]
    rw [finDist_expect_add, finDist_expect_add, D.expect_const]
  have hzero : D.expect (fun a => 2 * (μ - c) * (h a - μ)) = 0 := by
    rw [D.expect_const_mul]
    have hsub0 : D.expect (fun a => h a - μ) = 0 := by
      rw [finDist_expect_sub, D.expect_const]
      exact sub_self μ
    rw [hsub0, mul_zero]
  rw [hexp_eq, hzero, add_zero]
  linarith [sq_nonneg (μ - c)]

/-- Chebyshev / Markov tail bound: for `0 < t`,
`Pr[t ≤ |h - 𝔼[h]|] ≤ Var[h] / t^2`. -/
theorem finDist_chebyshev {α : Type} (D : FinDist α) (h : α → ℝ) {t : ℝ} (ht : 0 < t) :
    D.prob (fun a => decide (t ≤ |h a - D.expect h|)) ≤ finVariance D h / t ^ 2 := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  rw [le_div_iff₀ ht2, mul_comm]
  unfold FinDist.prob
  rw [← D.expect_const_mul]
  refine D.expect_le_expect fun e _ => ?_
  by_cases hle : t ≤ |h e.2 - D.expect h|
  · simp only [hle, decide_true, ↓reduceIte, mul_one]
    have hsq : t ^ 2 ≤ (|h e.2 - D.expect h|) ^ 2 := pow_le_pow_left₀ ht.le hle 2
    simpa [sq_abs] using hsq
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
    exact sq_nonneg _

private theorem list_countP_eq_fin_filter {α : Type} (xs : List α) (p : α → Bool) :
    xs.countP p = (Finset.univ.filter fun i : Fin xs.length => p (xs.get i) = true).card := by
  rw [List.countP_eq_length_filter]
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.length_cons, List.filter_cons]
      by_cases px : p x = true
      · simp only [px, ↓reduceIte, List.length_cons]
        have hsplit : (Finset.univ.filter fun i : Fin (xs.length + 1) =>
            p ((x :: xs).get i) = true) =
            insert 0 ((Finset.univ.filter fun j : Fin xs.length =>
              p (xs.get j) = true).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
          ext i
          cases i using Fin.cases with
          | zero => simp [px]
          | succ j => simp
        rw [hsplit, Finset.card_insert_of_notMem (by simp), Finset.card_map, ih]
      · simp only [px, Bool.false_eq_true, ↓reduceIte]
        have hsplit : (Finset.univ.filter fun i : Fin (xs.length + 1) =>
            p ((x :: xs).get i) = true) =
            (Finset.univ.filter fun j : Fin xs.length =>
              p (xs.get j) = true).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext i
          cases i using Fin.cases with
          | zero => simp [px]
          | succ j => simp
        rw [hsplit, Finset.card_map, ih]

private theorem six_mul_lt_twelve_mul {s : Nat} (hs : 1 ≤ s) : 6 * s < 12 * s := by omega

/-- Order-statistic median of `12 * s` real values (`1 ≤ s`), taking index `6 * s` after sorting. -/
noncomputable def median12s (s : Nat) (hs : 1 ≤ s) (v : Fin (12 * s) → ℝ) : ℝ :=
  let leDec : ℝ → ℝ → Bool := fun a b => @decide (a ≤ b) (Classical.propDecidable _)
  let sorted := (List.ofFn v).mergeSort leDec
  have hlen : sorted.length = 12 * s := by
    simp [sorted, List.length_mergeSort, List.length_ofFn]
  have h6lt : 6 * s < 12 * s := six_mul_lt_twelve_mul hs
  have hlt : 6 * s < sorted.length := hlen.symm ▸ h6lt
  sorted[6 * s]'hlt

/-- **Order-Statistic Median Amplification Correctness:**
If strictly fewer than `6 * s` coordinates `j : Fin (12 * s)` fall outside `[L, R]`, then
`median12s s hs v ∈ [L, R]`. -/
theorem median12s_mem_Icc_of_lt_half_bad {s : Nat} (hs : 1 ≤ s) (v : Fin (12 * s) → ℝ)
    {L R : ℝ} (hbad : (Finset.univ.filter fun j : Fin (12 * s) =>
      decide (v j < L ∨ R < v j)).card < 6 * s) :
    L ≤ median12s s hs v ∧ median12s s hs v ≤ R := by
  classical
  unfold median12s
  dsimp only
  set leDec : ℝ → ℝ → Bool := fun a b =>
    @decide (a ≤ b) (Classical.propDecidable _)
  set sorted := (List.ofFn v).mergeSort leDec
  have hlen : sorted.length = 12 * s := by
    simp [sorted, List.length_mergeSort, List.length_ofFn]
  have hperm : sorted.Perm (List.ofFn v) := List.mergeSort_perm _ _
  have hpair : sorted.Pairwise (· ≤ ·) := by
    have hp := List.pairwise_mergeSort (le := leDec)
      (fun a b c hab hbc => by
        have h1 : a ≤ b := @of_decide_eq_true _ (Classical.propDecidable _) hab
        have h2 : b ≤ c := @of_decide_eq_true _ (Classical.propDecidable _) hbc
        exact @decide_eq_true _ (Classical.propDecidable _) (le_trans h1 h2))
      (fun a b => by
        rcases le_total a b with h | h
        · exact Bool.or_eq_true_iff.mpr (Or.inl (@decide_eq_true _ (Classical.propDecidable _) h))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (@decide_eq_true _ (Classical.propDecidable _) h)))
      (List.ofFn v)
    exact hp.imp fun h => @of_decide_eq_true _ (Classical.propDecidable _) h
  have hcount : ∀ p : ℝ → Bool, sorted.countP p =
      (Finset.univ.filter fun j : Fin (12 * s) => p (v j) = true).card := by
    intro p
    rw [hperm.countP_eq, List.countP_eq_length_filter]
    have hidx : ((List.ofFn v).filter p).length =
        ((List.finRange (12 * s)).filter fun j => p (v j)).length := by
      rw [List.ofFn_eq_map, List.filter_map, List.length_map]
      rfl
    rw [hidx]
    have hnd : ((List.finRange (12 * s)).filter fun j => p (v j)).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext j
    simp
  have hcount_bad : sorted.countP (fun x => decide (x < L ∨ R < x)) < 6 * s := by
    simpa [hcount] using hbad
  have hcount_ge_of_subset : ∀ (p : ℝ → Bool) (idx : Finset (Fin (12 * s))),
      (∀ i ∈ idx, p (sorted[i.val]'(by omega)) = true) →
      idx.card ≤ sorted.countP p := by
    intro p idx hidx
    have hmap : idx.card ≤
        (Finset.univ.filter fun i : Fin sorted.length => p (sorted.get i) = true).card := by
      let f : Fin (12 * s) → Fin sorted.length := fun i => ⟨i.val, by omega⟩
      have hinj : ∀ a ∈ idx, ∀ b ∈ idx, f a = f b → a = b := fun a _ b _ hab =>
        Fin.ext (@congrArg (Fin sorted.length) Nat (f a) (f b) Fin.val hab)
      refine Finset.card_le_card_of_injOn f (fun i hi => ?_) hinj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, f]
      simpa [List.get_eq_getElem] using hidx i hi
    rw [list_countP_eq_fin_filter]
    exact hmap
  constructor
  · by_contra hlt
    push Not at hlt
    let idx := (Finset.univ : Finset (Fin (12 * s))).filter fun i => i.val ≤ 6 * s
    have hidx_card : 6 * s + 1 ≤ idx.card := by
      have hsub : ((Finset.range (6 * s + 1)).attach).image
          (fun k => (⟨k.val, by have := Finset.mem_range.mp k.property; omega⟩ : Fin (12 * s))) ⊆
          idx := by
        intro i hi
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
        simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp k.property)
      have hinj : ∀ a ∈ (Finset.range (6 * s + 1)).attach,
          ∀ b ∈ (Finset.range (6 * s + 1)).attach,
            (⟨a.val, by have := Finset.mem_range.mp a.property; omega⟩ : Fin (12 * s)) =
              ⟨b.val, by have := Finset.mem_range.mp b.property; omega⟩ → a = b :=
        fun a _ b _ hab => Subtype.ext (congrArg Fin.val hab)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach, Finset.card_range] at hc
      exact hc
    have hbad_idx : ∀ i ∈ idx,
        decide (sorted[i.val]'(by omega) < L ∨ R < sorted[i.val]'(by omega)) = true := by
      intro i hi
      have hle : i.val ≤ 6 * s := (Finset.mem_filter.mp hi).2
      have hm : sorted[i.val]'(by omega) ≤ sorted[6 * s]'(by omega) := by
        rcases Nat.eq_or_lt_of_le hle with heq | hlt'
        · simp [heq]
        · exact (List.pairwise_iff_getElem.mp hpair) i.val (6 * s) (by omega) (by omega) hlt'
      exact decide_eq_true (Or.inl (lt_of_le_of_lt hm hlt))
    have hge := hcount_ge_of_subset (fun x => decide (x < L ∨ R < x)) idx hbad_idx
    omega
  · by_contra hgt
    push Not at hgt
    let idx := (Finset.univ : Finset (Fin (12 * s))).filter fun i => 6 * s ≤ i.val
    have hidx_card : 6 * s ≤ idx.card := by
      have hsub : ((Finset.range (6 * s)).attach).image
          (fun k => (⟨6 * s + k.val, by have := Finset.mem_range.mp k.property; omega⟩ : Fin (12 * s))) ⊆
          idx := by
        intro i hi
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
        simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hinj : ∀ a ∈ (Finset.range (6 * s)).attach,
          ∀ b ∈ (Finset.range (6 * s)).attach,
            (⟨6 * s + a.val, by have := Finset.mem_range.mp a.property; omega⟩ : Fin (12 * s)) =
              ⟨6 * s + b.val, by have := Finset.mem_range.mp b.property; omega⟩ → a = b :=
        fun a _ b _ hab => by
          have hval : 6 * s + a.val = 6 * s + b.val := congrArg Fin.val hab
          exact Subtype.ext (by omega)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach, Finset.card_range] at hc
      exact hc
    have hbad_idx : ∀ i ∈ idx,
        decide (sorted[i.val]'(by omega) < L ∨ R < sorted[i.val]'(by omega)) = true := by
      intro i hi
      have hge : 6 * s ≤ i.val := (Finset.mem_filter.mp hi).2
      have hm : sorted[6 * s]'(by omega) ≤ sorted[i.val]'(by omega) := by
        rcases Nat.eq_or_lt_of_le hge with heq | hlt'
        · simp [heq]
        · exact (List.pairwise_iff_getElem.mp hpair) (6 * s) i.val (by omega) (by omega) hlt'
      exact decide_eq_true (Or.inr (lt_of_lt_of_le hgt hm))
    have hge := hcount_ge_of_subset (fun x => decide (x < L ∨ R < x)) idx hbad_idx
    omega

/-- Canonical equivalence between `Fin k → Fin R` and `Fin (R ^ k)`. -/
noncomputable def finFunEquiv (k R : Nat) : (Fin k → Fin R) ≃ Fin (R ^ k) :=
  (Fintype.equivFin (Fin k → Fin R)).trans (finCongr (by simp))

/-- Amplify any `PubRandProtocol` estimating `target x y` within `τ` (`≤ 1/3` error) to `≤ 2^(-s)`
error at `12 * s` cost via `majority_amp_two_pow` and `median12s`. -/
noncomputable def amplifyPubRandReal {X Y : Type} (P : PubRandProtocol X Y ℝ) (s : Nat) (hs : 1 ≤ s) :
    PubRandProtocol X Y ℝ where
  R := P.R ^ (12 * s)
  hR := Nat.pow_pos P.hR
  prot := fun r =>
    let tup := (finFunEquiv (12 * s) P.R).symm r
    detMapOut (median12s s hs) (detSeqList (12 * s) fun j => P.prot (tup j))
  cost := 12 * s * P.cost
  cost_le := fun r => by
    dsimp only
    rw [detMapOut_ccCost]
    exact detSeqList_ccCost_le (12 * s) _ P.cost (fun j => P.cost_le _)

private theorem median12s_amp_count_le {R : Nat} (ev : Fin R → ℝ) (tgt τ : ℝ)
    (herr : 3 * countFin (fun r => decide (τ < |ev r - tgt|)) ≤ R) (s : Nat) (hs : 1 ≤ s)
    (val : Fin (R ^ (12 * s)) → ℝ)
    (hval : ∀ r, val r = median12s s hs fun j => ev ((finFunEquiv (12 * s) R).symm r j)) :
    2 ^ s * countFin (fun r => decide (τ < |val r - tgt|)) ≤ R ^ (12 * s) := by
  classical
  let bad : Fin R → Bool := fun r => decide (τ < |ev r - tgt|)
  have hamp := majority_amp_two_pow bad herr s
  let e := finFunEquiv (12 * s) R
  have hsub : countFin (fun r => decide (τ < |val r - tgt|)) ≤
      (Finset.univ.filter fun tup : Fin (12 * s) → Fin R =>
        6 * s ≤ (Finset.univ.filter fun j : Fin (12 * s) => bad (tup j) = true).card).card := by
    refine Finset.card_le_card_of_injOn e.symm (fun r hr => ?_) (fun a _ b _ h => e.symm.injective h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have hgt : τ < |median12s s hs (fun j => ev (e.symm r j)) - tgt| := by
      rw [← hval r]; exact of_decide_eq_true hr
    by_contra hlt
    have hlt' : (Finset.univ.filter fun j : Fin (12 * s) => bad (e.symm r j) = true).card < 6 * s :=
      not_le.mp hlt
    have hmed := median12s_mem_Icc_of_lt_half_bad hs (fun j => ev (e.symm r j))
      (L := tgt - τ) (R := tgt + τ) (by
        have hfeq : (Finset.univ.filter fun j : Fin (12 * s) =>
            decide (ev (e.symm r j) < tgt - τ ∨ tgt + τ < ev (e.symm r j))) =
            (Finset.univ.filter fun j : Fin (12 * s) => bad (e.symm r j) = true) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, decide_eq_true_eq]
          constructor
          · rintro (h | h) <;> rw [lt_abs] <;> [right; left] <;> linarith
          · intro h
            rcases lt_abs.mp h with h1 | h1
            · right; linarith
            · left; linarith
        rw [hfeq]; exact hlt')
    have habs : |median12s s hs (fun j => ev (e.symm r j)) - tgt| ≤ τ := by
      rw [abs_le]; constructor <;> linarith
    linarith
  exact le_trans (Nat.mul_le_mul_left (2 ^ s) hsub) hamp

/-- Correctness of `amplifyPubRandReal`: if `3 * Pr[τ < |P(x, y) - target x y|] ≤ 1`, then
`2 ^ s * Pr[τ < |amplifyPubRandReal(x, y) - target x y|] ≤ 1`. -/
theorem amplifyPubRandReal_err {X Y : Type} (P : PubRandProtocol X Y ℝ) (target : X → Y → ℝ)
    {τ : ℝ}
    (herr : ∀ x y, 3 * countFin (fun r => decide (τ < |(P.prot r).eval x y - target x y|)) ≤ P.R)
    (s : Nat) (hs : 1 ≤ s) (x : X) (y : Y) :
    2 ^ s * countFin (fun r => decide (τ < |((amplifyPubRandReal P s hs).prot r).eval x y - target x y|)) ≤
      (amplifyPubRandReal P s hs).R := by
  refine median12s_amp_count_le (fun r => (P.prot r).eval x y) (target x y) τ (herr x y) s hs _ fun r => ?_
  dsimp only [amplifyPubRandReal]
  rw [detMapOut_eval]
  congr 1
  funext j
  exact detSeqList_eval (12 * s) _ x y j

end DistEstModel

/-! ## Section 2: `FinDist` I.I.D. Sampling, Quantization, and Algorithm 1 (`Theorem 2.1`) -/

section SamplingAndAlg1

/-- Independent `k`-fold i.i.d. product distribution over `Fin k → α`. -/
noncomputable def finDistIid {α : Type} : (k : Nat) → FinDist α → FinDist (Fin k → α)
  | 0, _ => FinDist.pure Fin.elim0
  | k + 1, D => (D.prod (finDistIid k D)).map fun p => Fin.cases p.1 p.2

/-- Expectation recurrence for `finDistIid (k + 1) D`. -/
theorem finDistIid_succ_expect {α : Type} (k : Nat) (D : FinDist α)
    (F : (Fin (k + 1) → α) → ℝ) :
    (finDistIid (k + 1) D).expect F =
      D.expect fun x => (finDistIid k D).expect fun xs => F (Fin.cases x xs) := by
  conv_lhs => unfold finDistIid
  rw [FinDist.expect_map, FinDist.expect_prod]

/-- Congruence for `finDistIid` under expectation equivalence on the base distribution. -/
theorem finDistIid_congr_expect {α : Type} {D₁ D₂ : FinDist α}
    (h : ∀ g : α → ℝ, D₁.expect g = D₂.expect g) :
    ∀ (k : Nat) (F : (Fin k → α) → ℝ),
      (finDistIid k D₁).expect F = (finDistIid k D₂).expect F
  | 0, F => by simp [finDistIid]
  | k + 1, F => by
      rw [finDistIid_succ_expect, finDistIid_succ_expect]
      have hsub : ∀ x : α,
          (finDistIid k D₁).expect (fun xs => F (Fin.cases x xs)) =
            (finDistIid k D₂).expect (fun xs => F (Fin.cases x xs)) := fun x =>
        finDistIid_congr_expect h k (fun xs => F (Fin.cases x xs))
      simp_rw [hsub]
      exact h _

/-- Mapping a base distribution commutes with `finDistIid`. -/
theorem finDistIid_map_expect {α β : Type} (h : α → β) :
    ∀ (k : Nat) (D : FinDist α) (F : (Fin k → β) → ℝ),
      (finDistIid k (D.map h)).expect F =
        (finDistIid k D).expect fun xs => F (fun i => h (xs i))
  | 0, D, F => by
      simp only [finDistIid, FinDist.expect_pure]
      congr 1
      funext i
      exact i.elim0
  | k + 1, D, F => by
      rw [finDistIid_succ_expect, finDistIid_succ_expect, FinDist.expect_map]
      refine D.expect_congr fun e _ => ?_
      rw [finDistIid_map_expect h k D (fun ys => F (Fin.cases (h e.2) ys))]
      refine (finDistIid k D).expect_congr fun e' _ => ?_
      congr 1
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- Uniform distribution on `Fin k → α` agrees with `finDistIid k (unifTypeDist α)` in expectation. -/
theorem unifTypeDist_fun_expect {α : Type} [Fintype α] [Nonempty α] :
    ∀ (k : Nat) (F : (Fin k → α) → ℝ),
      (unifTypeDist (Fin k → α)).expect F = (finDistIid k (unifTypeDist α)).expect F
  | 0, F => by
      rw [unifTypeDist_expect]
      have hcard : Fintype.card (Fin 0 → α) = 1 := by simp
      have hsum : (∑ f : Fin 0 → α, F f) = F Fin.elim0 := by
        have huniq : ∀ f : Fin 0 → α, f = Fin.elim0 := fun f => funext fun i => i.elim0
        rw [Fintype.sum_eq_single Fin.elim0 (fun f hf => absurd (huniq f) hf)]
      rw [hsum, hcard, Nat.cast_one, div_one]
      simp [finDistIid]
  | k + 1, F => by
      rw [unifTypeDist_expect, finDistIid_succ_expect, unifTypeDist_expect]
      simp_rw [← unifTypeDist_fun_expect k, unifTypeDist_expect]
      let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨_, _⟩ => rfl }
      have hsum : (∑ f : Fin (k + 1) → α, F f) =
          ∑ a : α, ∑ xs : Fin k → α, F (Fin.cases a xs) := by
        rw [Fintype.sum_equiv e (fun f => F f) (fun p => F (Fin.cases p.1 p.2))
          (fun f => by
            dsimp only [e]
            congr 1
            funext i
            cases i using Fin.cases with
            | zero => rfl
            | succ j => rfl)]
        exact Fintype.sum_prod_type _
      have hcard : (Fintype.card (Fin (k + 1) → α) : ℝ) =
          (Fintype.card α : ℝ) * (Fintype.card (Fin k → α) : ℝ) := by
        simp [pow_succ']
      rw [hsum, hcard, ← Finset.sum_div, div_div, mul_comm (Fintype.card (Fin k → α) : ℝ)]

/-- Marginal expectation of a single coordinate under `finDistIid`. -/
theorem iid_expect_coord {α : Type} (D : FinDist α) (h : α → ℝ) :
    ∀ (k : Nat) (i : Fin k), (finDistIid k D).expect (fun xs => h (xs i)) = D.expect h
  | 0, i => i.elim0
  | k + 1, i => by
      rw [finDistIid_succ_expect]
      cases i using Fin.cases with
      | zero =>
          simp_rw [Fin.cases_zero, (finDistIid k D).expect_const]
      | succ j =>
          simp_rw [Fin.cases_succ, iid_expect_coord D h k j, D.expect_const]

/-- Independence factorization for distinct coordinates `i ≠ j` under `finDistIid`. -/
theorem iid_expect_pair {α : Type} (D : FinDist α) (h₁ h₂ : α → ℝ) :
    ∀ (k : Nat) (i j : Fin k), i ≠ j →
      (finDistIid k D).expect (fun xs => h₁ (xs i) * h₂ (xs j)) = D.expect h₁ * D.expect h₂
  | 0, i, _, _ => i.elim0
  | k + 1, i, j, hij => by
      rw [finDistIid_succ_expect]
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' =>
              simp only [Fin.cases_zero, Fin.cases_succ]
              simp_rw [FinDist.expect_const_mul, iid_expect_coord D h₂ k j',
                mul_comm _ (D.expect h₂), D.expect_const_mul]
      | succ i' =>
          cases j using Fin.cases with
          | zero =>
              simp_rw [Fin.cases_zero, Fin.cases_succ]
              have hcon : (fun x => (finDistIid k D).expect fun xs => h₁ (xs i') * h₂ x) =
                  fun x => D.expect h₁ * h₂ x := by
                funext x
                have hmul : (fun xs : Fin k → α => h₁ (xs i') * h₂ x) =
                    fun xs => h₂ x * h₁ (xs i') := funext fun xs => mul_comm _ _
                rw [hmul, FinDist.expect_const_mul, iid_expect_coord D h₁ k i', mul_comm]
              simp_rw [hcon, FinDist.expect_const_mul]
          | succ j' =>
              have hij' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
              simp_rw [Fin.cases_succ, iid_expect_pair D h₁ h₂ k i' j' hij', D.expect_const]

/-- Expectation of the diagonal empirical sample mean `(1/k) ∑_i h(x_i, y_i)`. -/
theorem iid_sample_mean_expect {X Y : Type} (p : FinDist X) (q : FinDist Y)
    (h : X → Y → ℝ) {k : Nat} (hk : 1 ≤ k) :
    ((finDistIid k p).prod (finDistIid k q)).expect
        (fun xy => (∑ i : Fin k, h (xy.1 i) (xy.2 i)) / (k : ℝ)) =
      (p.prod q).expect (fun xy => h xy.1 xy.2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [FinDist.expect_prod]
  have hdiv : ∀ xs : Fin k → X,
      (finDistIid k q).expect (fun ys => (∑ i : Fin k, h (xs i) (ys i)) / (k : ℝ)) =
        (∑ i : Fin k, q.expect (fun y => h (xs i) y)) / (k : ℝ) := by
    intro xs
    simp_rw [div_eq_inv_mul, FinDist.expect_const_mul, FinDist.expect_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => iid_expect_coord q (fun y => h (xs i) y) k i
  simp_rw [hdiv, div_eq_inv_mul, FinDist.expect_const_mul, FinDist.expect_finset_sum]
  have hterm : ∀ i : Fin k, (finDistIid k p).expect (fun xs => q.expect fun y => h (xs i) y) =
      (p.prod q).expect (fun xy => h xy.1 xy.2) := fun i => by
    rw [iid_expect_coord p (fun x => q.expect fun y => h x y) k i, FinDist.expect_prod]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hk0]

/-- Variance of the diagonal empirical sample mean `(1/k) ∑_i h(x_i, y_i)` is at most `1 / k`
when `|h x y| ≤ 1`. -/
theorem iid_sample_mean_variance_le {X Y : Type} (p : FinDist X) (q : FinDist Y)
    (h : X → Y → ℝ) (hh : ∀ x y, |h x y| ≤ 1) {k : Nat} (hk : 1 ≤ k) :
    finVariance ((finDistIid k p).prod (finDistIid k q))
      (fun xy => (∑ i : Fin k, h (xy.1 i) (xy.2 i)) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let μ := (p.prod q).expect (fun xy => h xy.1 xy.2)
  let hHat : X → Y → ℝ := fun x y => h x y - μ
  have hmean : ((finDistIid k p).prod (finDistIid k q)).expect
      (fun xy => (∑ i : Fin k, h (xy.1 i) (xy.2 i)) / (k : ℝ)) = μ :=
    iid_sample_mean_expect p q h hk
  unfold finVariance
  dsimp only
  rw [hmean]
  have hsub : ∀ (xs : Fin k → X) (ys : Fin k → Y),
      ((∑ i : Fin k, h (xs i) (ys i)) / (k : ℝ) - μ) ^ 2 =
        (∑ i : Fin k, ∑ j : Fin k, hHat (xs i) (ys i) * hHat (xs j) (ys j)) / (k : ℝ) ^ 2 := by
    intro xs ys
    have h1 : (∑ i : Fin k, h (xs i) (ys i)) / (k : ℝ) - μ =
        (∑ i : Fin k, hHat (xs i) (ys i)) / (k : ℝ) := by
      have hsum : (∑ i : Fin k, hHat (xs i) (ys i)) =
          (∑ i : Fin k, h (xs i) (ys i)) - (k : ℝ) * μ := by
        simp only [hHat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]
      field_simp [ne_of_gt hk_pos]
    rw [h1, div_pow, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hcon : ((finDistIid k p).prod (finDistIid k q)).expect
      (fun xy => (∑ i : Fin k, ∑ j : Fin k, hHat (xy.1 i) (xy.2 i) * hHat (xy.1 j) (xy.2 j)) /
        (k : ℝ) ^ 2) =
      (∑ i : Fin k, ∑ j : Fin k, ((finDistIid k p).prod (finDistIid k q)).expect
        (fun xy => hHat (xy.1 i) (xy.2 i) * hHat (xy.1 j) (xy.2 j))) / (k : ℝ) ^ 2 := by
    simp_rw [div_eq_inv_mul, FinDist.expect_const_mul, FinDist.expect_finset_sum]
  rw [show (fun xy : (Fin k → X) × (Fin k → Y) =>
      ((∑ i : Fin k, h (xy.1 i) (xy.2 i)) / (k : ℝ) - μ) ^ 2) =
      fun xy => (∑ i : Fin k, ∑ j : Fin k, hHat (xy.1 i) (xy.2 i) * hHat (xy.1 j) (xy.2 j)) /
        (k : ℝ) ^ 2 from funext fun xy => hsub xy.1 xy.2, hcon]
  have hterm : ∀ i j : Fin k,
      ((finDistIid k p).prod (finDistIid k q)).expect
        (fun xy => hHat (xy.1 i) (xy.2 i) * hHat (xy.1 j) (xy.2 j)) ≤
        if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hid : ((finDistIid k p).prod (finDistIid k q)).expect
          (fun xy => hHat (xy.1 i) (xy.2 i) * hHat (xy.1 i) (xy.2 i)) =
          (p.prod q).expect (fun xy => (h xy.1 xy.2 - μ) ^ 2) := by
        rw [FinDist.expect_prod]
        have hq : ∀ xs : Fin k → X,
            (finDistIid k q).expect (fun ys => hHat (xs i) (ys i) * hHat (xs i) (ys i)) =
            q.expect fun y => (h (xs i) y - μ) ^ 2 := fun xs => by
          simp_rw [← sq]
          exact iid_expect_coord q (fun y => (h (xs i) y - μ) ^ 2) k i
        simp_rw [hq]
        rw [iid_expect_coord p (fun x => q.expect fun y => (h x y - μ) ^ 2) k i, FinDist.expect_prod]
      rw [hid]
      have hvar : (p.prod q).expect (fun xy => (h xy.1 xy.2 - μ) ^ 2) =
          (p.prod q).expect (fun xy => h xy.1 xy.2 ^ 2) - μ ^ 2 := by
        have h2 : ∀ xy : X × Y, (h xy.1 xy.2 - μ) ^ 2 =
            h xy.1 xy.2 ^ 2 + (-2 * μ * h xy.1 xy.2 + μ ^ 2) := fun xy => by ring
        simp_rw [h2]
        rw [finDist_expect_add, finDist_expect_add, (p.prod q).expect_const_mul,
          (p.prod q).expect_const]
        change (p.prod q).expect (fun xy => h xy.1 xy.2 ^ 2) + (-2 * μ * μ + μ ^ 2) = _
        ring
      rw [hvar]
      have hsq1 : (p.prod q).expect (fun xy => h xy.1 xy.2 ^ 2) ≤ 1 := by
        rw [← (p.prod q).expect_const 1]
        exact (p.prod q).expect_le_expect fun e _ => by
          have := hh e.2.1 e.2.2
          rw [abs_le] at this
          nlinarith
      linarith [sq_nonneg μ]
    · simp only [hij, ↓reduceIte]
      rw [FinDist.expect_prod]
      have hq : ∀ xs : Fin k → X,
          (finDistIid k q).expect (fun ys => hHat (xs i) (ys i) * hHat (xs j) (ys j)) =
          q.expect (hHat (xs i)) * q.expect (hHat (xs j)) := fun xs =>
        iid_expect_pair q (hHat (xs i)) (hHat (xs j)) k i j hij
      simp_rw [hq]
      rw [iid_expect_pair p (fun x => q.expect (hHat x)) (fun x => q.expect (hHat x)) k i j hij]
      have hz : p.expect (fun x => q.expect (hHat x)) = 0 := by
        have hadd : ∀ x, q.expect (hHat x) = q.expect (h x) - μ := fun x => by
          simp only [hHat]
          rw [finDist_expect_sub, q.expect_const]
        simp_rw [hadd]
        rw [finDist_expect_sub, p.expect_const, ← FinDist.expect_prod p q (fun xy => h xy.1 xy.2)]
        exact sub_self μ
      rw [hz, mul_zero]
  have hsum_le : (∑ i : Fin k, ∑ j : Fin k, ((finDistIid k p).prod (finDistIid k q)).expect
      (fun xy => hHat (xy.1 i) (xy.2 i) * hHat (xy.1 j) (xy.2 j))) ≤ (k : ℝ) := by
    calc (∑ i : Fin k, ∑ j : Fin k, _)
        ≤ ∑ i : Fin k, ∑ j : Fin k, (if i = j then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (k : ℝ) := by simp
  calc _ ≤ (k : ℝ) / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
    _ = 1 / (k : ℝ) := by field_simp [ne_of_gt hk_pos]

private noncomputable def listPmf {X : Type} (L : List (ℝ × X)) (x : X) : ℝ :=
  let _ := Classical.decEq X
  ((L.filter (fun e => decide (e.2 = x))).map Prod.fst).sum

private theorem listPmf_nonneg {X : Type} (L : List (ℝ × X)) (hL : ∀ e ∈ L, 0 ≤ e.1) (x : X) :
    0 ≤ listPmf L x := by
  classical
  unfold listPmf
  induction L with
  | nil => simp
  | cons e rest ih =>
      have hrest := ih (fun a ha => hL a (List.mem_cons_of_mem e ha))
      simp only [List.filter_cons]
      by_cases he : decide (e.2 = x) = true
      · simp only [he, ↓reduceIte, List.map_cons, List.sum_cons]
        exact add_nonneg (hL e List.mem_cons_self) hrest
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        exact hrest

private theorem sum_listPmf {X : Type} [Fintype X] (L : List (ℝ × X)) :
    ∑ x : X, listPmf L x = (L.map Prod.fst).sum := by
  classical
  unfold listPmf
  induction L with
  | nil => simp
  | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      have hsplit : ∀ x : X,
          (((if decide (e.2 = x) = true then e :: rest.filter (fun a => decide (a.2 = x))
              else rest.filter (fun a => decide (a.2 = x))).map Prod.fst).sum) =
            (if x = e.2 then e.1 else 0) +
              ((rest.filter (fun a => decide (a.2 = x))).map Prod.fst).sum := by
        intro x
        by_cases hx : x = e.2
        · subst hx; simp
        · have hd : decide (e.2 = x) = false := decide_eq_false (Ne.symm hx)
          simp [hd, hx]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih]

private theorem sum_listPmf_mul {X : Type} [Fintype X] (L : List (ℝ × X)) (h : X → ℝ) :
    (L.map fun e => e.1 * h e.2).sum = ∑ x : X, listPmf L x * h x := by
  classical
  unfold listPmf
  induction L with
  | nil => simp
  | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      have hsplit : ∀ x : X,
          (((if decide (e.2 = x) = true then e :: rest.filter (fun a => decide (a.2 = x))
              else rest.filter (fun a => decide (a.2 = x))).map Prod.fst).sum * h x) =
            (if x = e.2 then e.1 * h e.2 else 0) +
              ((rest.filter (fun a => decide (a.2 = x))).map Prod.fst).sum * h x := by
        intro x
        by_cases hx : x = e.2
        · subst hx; simp [add_mul]
        · have hd : decide (e.2 = x) = false := decide_eq_false (Ne.symm hx)
          simp [hd, hx]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Quantize an arbitrary `p : FinDist X` (`[Fintype X] [Nonempty X]`) onto a fixed uniform coin
space `Fin M` (`0 < M`) using `slotList`, incurring TV/expectation error `≤ 2 * |X| / M`. -/
noncomputable def quantizeSlots {X : Type} [Fintype X] [Nonempty X]
    (p : FinDist X) (M : Nat) : List (Fin (Fintype.card X)) :=
  let N := Fintype.card X
  let eX := Fintype.equivFin X
  let counts : Fin N → Nat := fun i => Nat.floor ((M : ℝ) * listPmf p.entries (eX.symm i))
  let excess : Nat := M - ∑ i : Fin N, counts i
  let alloc : Fin N → Nat := fun i => if i.val = 0 then counts i + excess else counts i
  (List.finRange N).flatMap (fun i => List.replicate (alloc i) i)

private theorem quantizeSlots_length {X : Type} [Fintype X] [Nonempty X]
    (p : FinDist X) (M : Nat) : (quantizeSlots p M).length = M := by
  classical
  unfold quantizeSlots
  dsimp only
  set N := Fintype.card X
  have hN : 0 < N := Fintype.card_pos
  set eX := Fintype.equivFin X
  set counts : Fin N → Nat := fun i => Nat.floor ((M : ℝ) * listPmf p.entries (eX.symm i))
  set excess : Nat := M - ∑ i : Fin N, counts i
  set alloc : Fin N → Nat := fun i => if i.val = 0 then counts i + excess else counts i
  have hsum_counts : ∑ i : Fin N, counts i ≤ M := by
    have hle : (∑ i : Fin N, (counts i : ℝ)) ≤ (M : ℝ) := by
      calc (∑ i : Fin N, (counts i : ℝ))
          ≤ ∑ i : Fin N, (M : ℝ) * listPmf p.entries (eX.symm i) :=
            Finset.sum_le_sum fun i _ =>
              Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (listPmf_nonneg _ p.nonneg _))
        _ = (M : ℝ) * ∑ i : Fin N, listPmf p.entries (eX.symm i) := (Finset.mul_sum _ _ _).symm
        _ = (M : ℝ) * ∑ x : X, listPmf p.entries x := by
            congr 1
            exact Fintype.sum_equiv eX.symm (fun i => listPmf p.entries (eX.symm i))
              (listPmf p.entries) (fun _ => rfl)
        _ = (M : ℝ) * (p.entries.map Prod.fst).sum := by rw [sum_listPmf]
        _ = (M : ℝ) := by rw [p.sum_one, mul_one]
    exact_mod_cast hle
  have hlen_flat : ((List.finRange N).flatMap fun i => List.replicate (alloc i) i).length =
      ∑ i : Fin N, alloc i := by
    have haux : ∀ L : List (Fin N), (L.flatMap fun i => List.replicate (alloc i) i).length =
        (L.map alloc).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a rest ih => simp [ih]
    rw [haux]
    exact list_map_finRange_sum N alloc
  rw [hlen_flat]
  let i0 : Fin N := ⟨0, hN⟩
  have hsplit : ∑ i : Fin N, alloc i =
      alloc i0 + ∑ i ∈ Finset.univ.erase i0, alloc i :=
    (Finset.add_sum_erase Finset.univ alloc (Finset.mem_univ i0)).symm
  have hsplit_c : ∑ i : Fin N, counts i =
      counts i0 + ∑ i ∈ Finset.univ.erase i0, counts i :=
    (Finset.add_sum_erase Finset.univ counts (Finset.mem_univ i0)).symm
  have herase : ∑ i ∈ Finset.univ.erase i0, alloc i = ∑ i ∈ Finset.univ.erase i0, counts i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    have hne0 : ¬ i.val = 0 := fun hz => hne (Fin.ext hz)
    simp only [alloc, hne0, ↓reduceIte]
  rw [hsplit, herase]
  have hi0 : alloc i0 = counts i0 + excess := by simp [alloc, i0]
  rw [hi0]
  omega

/-- Deterministic quantized sampler `Fin M → X` approximating `p : FinDist X`. -/
noncomputable def quantizeFinDist {X : Type} [Fintype X] [Nonempty X]
    (p : FinDist X) (M : Nat) (_hM : 0 < M) (m : Fin M) : X :=
  let slots := quantizeSlots p M
  have hlt : m.val < slots.length := by rw [quantizeSlots_length]; exact m.isLt
  (Fintype.equivFin X).symm (slots[m.val]'hlt)

/-- Approximating expectation bound for `quantizeFinDist`:
for any `|h| ≤ 1`, `|((unifFinDist M hM).map (quantizeFinDist p M hM)).expect h - p.expect h|
≤ 2 * |X| / M`. -/
theorem quantizeFinDist_expect_err {X : Type} [Fintype X] [Nonempty X]
    (p : FinDist X) {M : Nat} (hM : 0 < M) (h : X → ℝ) (hh : ∀ x, |h x| ≤ 1) :
    |((unifFinDist M hM).map (quantizeFinDist p M hM)).expect h - p.expect h| ≤
      2 * (Fintype.card X : ℝ) / (M : ℝ) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set N := Fintype.card X
  have hN : 0 < N := Fintype.card_pos
  set eX := Fintype.equivFin X
  set counts : Fin N → Nat := fun i => Nat.floor ((M : ℝ) * listPmf p.entries (eX.symm i))
  set excess : Nat := M - ∑ i : Fin N, counts i
  set alloc : Fin N → Nat := fun i => if i.val = 0 then counts i + excess else counts i
  have hsum_pmf : ∑ i : Fin N, listPmf p.entries (eX.symm i) = 1 := by
    have he := Fintype.sum_equiv eX.symm (fun i => listPmf p.entries (eX.symm i))
      (listPmf p.entries) (fun _ => rfl)
    rw [he, sum_listPmf, p.sum_one]
  have hexcess_lt : excess < N := by
    have hlt : (M : ℝ) - (N : ℝ) < ∑ i : Fin N, (counts i : ℝ) := by
      have h1 : ∀ i : Fin N, (M : ℝ) * listPmf p.entries (eX.symm i) - 1 < (counts i : ℝ) :=
        fun i => by linarith [Nat.lt_floor_add_one ((M : ℝ) * listPmf p.entries (eX.symm i))]
      have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h1 i
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_pmf, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
      exact hs
    have hlt_cast : (M : ℝ) < (((∑ i : Fin N, counts i) + N : Nat) : ℝ) := by
      push_cast; linarith
    have hlt_nat : M < (∑ i : Fin N, counts i) + N := Nat.cast_lt.mp hlt_cast
    omega
  have hmap_expect : ((unifFinDist M hM).map (quantizeFinDist p M hM)).expect h =
      (∑ i : Fin N, (alloc i : ℝ) * h (eX.symm i)) / (M : ℝ) := by
    rw [FinDist.expect_map, unifFinDist_expect hM]
    congr 1
    have hlen : (quantizeSlots p M).length = M := quantizeSlots_length p M
    have hsum_list : (∑ m : Fin M, h (quantizeFinDist p M hM m)) =
        ((quantizeSlots p M).map (fun i => h (eX.symm i))).sum := by
      have hof : (∑ m : Fin M, h (quantizeFinDist p M hM m)) =
          ((List.finRange M).map (fun m => h (quantizeFinDist p M hM m))).sum :=
        (list_map_finRange_sum M _).symm
      rw [hof]
      have hlist_eq : (List.finRange M).map (fun m => h (quantizeFinDist p M hM m)) =
          (quantizeSlots p M).map (fun i => h (eX.symm i)) := by
        apply List.ext_getElem
        · simp [hlen]
        · intro k hk1 hk2
          simp [List.getElem_map, List.getElem_finRange, quantizeFinDist, eX]
      rw [hlist_eq]
    rw [hsum_list]
    unfold quantizeSlots
    dsimp only
    have hflat_sum : ∀ L : List (Fin N),
        ((L.flatMap fun i => List.replicate (alloc i) i).map (fun i => h (eX.symm i))).sum =
          (L.map fun i => (alloc i : ℝ) * h (eX.symm i)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
            List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons, ih]
    rw [hflat_sum]
    exact list_map_finRange_sum N (fun i => (alloc i : ℝ) * h (eX.symm i))
  have hp_expect : p.expect h = ∑ i : Fin N, listPmf p.entries (eX.symm i) * h (eX.symm i) := by
    unfold FinDist.expect
    rw [sum_listPmf_mul]
    exact (Fintype.sum_equiv eX.symm (fun i => listPmf p.entries (eX.symm i) * h (eX.symm i))
      (fun x => listPmf p.entries x * h x) (fun _ => rfl)).symm
  rw [hmap_expect, hp_expect]
  have hdiff : (∑ i : Fin N, (alloc i : ℝ) * h (eX.symm i)) / (M : ℝ) -
      ∑ i : Fin N, listPmf p.entries (eX.symm i) * h (eX.symm i) =
      ∑ i : Fin N, ((alloc i : ℝ) / (M : ℝ) - listPmf p.entries (eX.symm i)) * h (eX.symm i) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  have htri := Finset.abs_sum_le_sum_abs
    (fun i : Fin N => ((alloc i : ℝ) / (M : ℝ) - listPmf p.entries (eX.symm i)) * h (eX.symm i))
    Finset.univ
  have hmul : ∑ i : Fin N,
      |((alloc i : ℝ) / (M : ℝ) - listPmf p.entries (eX.symm i)) * h (eX.symm i)| ≤
      ∑ i : Fin N, |(alloc i : ℝ) / (M : ℝ) - listPmf p.entries (eX.symm i)| := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hh _)
  let i0 : Fin N := ⟨0, hN⟩
  have hsplit : ∑ i : Fin N, |(alloc i : ℝ) / (M : ℝ) - listPmf p.entries (eX.symm i)| =
      |(alloc i0 : ℝ) / (M : ℝ) - listPmf p.entries (eX.symm i0)| +
        ∑ i ∈ Finset.univ.erase i0, |(alloc i : ℝ) / (M : ℝ) - listPmf p.entries (eX.symm i)| :=
    (Finset.add_sum_erase Finset.univ
      (fun i => |(alloc i : ℝ) / (M : ℝ) - listPmf p.entries (eX.symm i)|)
      (Finset.mem_univ i0)).symm
  have hi0_bd : |(alloc i0 : ℝ) / (M : ℝ) - listPmf p.entries (eX.symm i0)| ≤ (N : ℝ) / (M : ℝ) := by
    have hfl : (counts i0 : ℝ) ≤ (M : ℝ) * listPmf p.entries (eX.symm i0) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (listPmf_nonneg _ p.nonneg _))
    have hfu : (M : ℝ) * listPmf p.entries (eX.symm i0) - 1 < (counts i0 : ℝ) := by
      linarith [Nat.lt_floor_add_one ((M : ℝ) * listPmf p.entries (eX.symm i0))]
    have halloc0 : (alloc i0 : ℝ) = (counts i0 : ℝ) + (excess : ℝ) := by
      simp [alloc, i0]
    have hex_le : (excess : ℝ) ≤ (N : ℝ) - 1 := by
      have hle : excess ≤ N - 1 := Nat.le_pred_of_lt hexcess_lt
      have hcast : (excess : ℝ) ≤ ((N - 1 : Nat) : ℝ) := by exact_mod_cast hle
      rwa [Nat.cast_sub hN, Nat.cast_one] at hcast
    rw [halloc0, abs_le]
    constructor
    · have h1 : (M : ℝ) * listPmf p.entries (eX.symm i0) - (N : ℝ) ≤ (counts i0 : ℝ) + (excess : ℝ) := by
        linarith [show (0 : ℝ) ≤ (excess : ℝ) by positivity]
      have h2 := div_le_div_of_nonneg_right h1 hM_pos.le
      have h3 : ((M : ℝ) * listPmf p.entries (eX.symm i0) - (N : ℝ)) / (M : ℝ) =
          listPmf p.entries (eX.symm i0) - (N : ℝ) / (M : ℝ) := by
        field_simp [ne_of_gt hM_pos]
      linarith
    · have h1 : (counts i0 : ℝ) + (excess : ℝ) ≤ (M : ℝ) * listPmf p.entries (eX.symm i0) + (N : ℝ) := by
        linarith
      have h2 := div_le_div_of_nonneg_right h1 hM_pos.le
      have h3 : ((M : ℝ) * listPmf p.entries (eX.symm i0) + (N : ℝ)) / (M : ℝ) =
          listPmf p.entries (eX.symm i0) + (N : ℝ) / (M : ℝ) := by
        field_simp [ne_of_gt hM_pos]
      linarith
  have hi_bd : ∀ i ∈ Finset.univ.erase i0,
      |(alloc i : ℝ) / (M : ℝ) - listPmf p.entries (eX.symm i)| ≤ 1 / (M : ℝ) := by
    intro i hi
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    have hne0 : ¬ i.val = 0 := fun hz => hne (Fin.ext hz)
    have halloc_i : alloc i = counts i := by simp only [alloc, hne0, ↓reduceIte]
    have hfl : (counts i : ℝ) ≤ (M : ℝ) * listPmf p.entries (eX.symm i) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (listPmf_nonneg _ p.nonneg _))
    have hfu : (M : ℝ) * listPmf p.entries (eX.symm i) - 1 < (counts i : ℝ) := by
      linarith [Nat.lt_floor_add_one ((M : ℝ) * listPmf p.entries (eX.symm i))]
    have hup : (counts i : ℝ) ≤ (M : ℝ) * listPmf p.entries (eX.symm i) + 1 := by linarith
    rw [halloc_i, abs_le]
    constructor
    · have h2 := div_le_div_of_nonneg_right hfu.le hM_pos.le
      have h3 : ((M : ℝ) * listPmf p.entries (eX.symm i) - 1) / (M : ℝ) =
          listPmf p.entries (eX.symm i) - 1 / (M : ℝ) := by field_simp [ne_of_gt hM_pos]
      linarith
    · have h2 := div_le_div_of_nonneg_right hup hM_pos.le
      have h3 : ((M : ℝ) * listPmf p.entries (eX.symm i) + 1) / (M : ℝ) =
          listPmf p.entries (eX.symm i) + 1 / (M : ℝ) := by field_simp [ne_of_gt hM_pos]
      linarith
  have hsum_er : ∑ i ∈ Finset.univ.erase i0,
      |(alloc i : ℝ) / (M : ℝ) - listPmf p.entries (eX.symm i)| ≤ ((N - 1 : Nat) : ℝ) / (M : ℝ) := by
    calc ∑ i ∈ Finset.univ.erase i0, _
        ≤ ∑ _i ∈ Finset.univ.erase i0, 1 / (M : ℝ) := Finset.sum_le_sum hi_bd
      _ = ((Finset.univ.erase i0).card : ℝ) * (1 / (M : ℝ)) := by simp
      _ = ((N - 1 : Nat) : ℝ) / (M : ℝ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
          ring
  have hcomb : (N : ℝ) / (M : ℝ) + ((N - 1 : Nat) : ℝ) / (M : ℝ) ≤ 2 * (N : ℝ) / (M : ℝ) := by
    have hN1 : ((N - 1 : Nat) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hdiv := div_le_div_of_nonneg_right hN1 hM_pos.le
    rw [show 2 * (N : ℝ) / (M : ℝ) = (N : ℝ) / (M : ℝ) + (N : ℝ) / (M : ℝ) by ring]
    linarith
  linarith [htri, hmul, hsplit, hi0_bd, hsum_er, hcomb]

/-- Product-distribution error for quantized `p_M` and `q_M` on bounded `f` (`|f| ≤ 1`). -/
theorem quantizeFinDist_prod_err {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (p : FinDist X) (q : FinDist Y) {M : Nat} (hM : 0 < M)
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) :
    let pM := (unifFinDist M hM).map (quantizeFinDist p M hM)
    let qM := (unifFinDist M hM).map (quantizeFinDist q M hM)
    |distEstTarget f pM qM - distEstTarget f p q| ≤
      2 * ((Fintype.card X : ℝ) + Fintype.card Y) / (M : ℝ) := by
  intro pM qM
  rw [distEstTarget_eq_iter, distEstTarget_eq_iter]
  have hX : |pM.expect (fun x => qM.expect fun y => f x y) -
      p.expect (fun x => qM.expect fun y => f x y)| ≤ 2 * (Fintype.card X : ℝ) / (M : ℝ) :=
    quantizeFinDist_expect_err p hM (fun x => qM.expect fun y => f x y) fun x =>
      abs_finDist_expect_le qM (f x) (hf x)
  have hY : |p.expect (fun x => qM.expect fun y => f x y) -
      p.expect (fun x => q.expect fun y => f x y)| ≤ 2 * (Fintype.card Y : ℝ) / (M : ℝ) := by
    rw [finDist_expect_prod_comm p qM, finDist_expect_prod_comm p q]
    exact quantizeFinDist_expect_err q hM (fun y => p.expect fun x => f x y) fun y =>
      abs_finDist_expect_le p (fun x => f x y) (fun x => hf x y)
  have htri : |pM.expect (fun x => qM.expect fun y => f x y) -
      p.expect (fun x => q.expect fun y => f x y)| ≤
      |pM.expect (fun x => qM.expect fun y => f x y) -
        p.expect (fun x => qM.expect fun y => f x y)| +
      |p.expect (fun x => qM.expect fun y => f x y) -
        p.expect (fun x => q.expect fun y => f x y)| :=
    abs_sub_le _ _ _
  linarith [show (2 * (Fintype.card X : ℝ) / (M : ℝ) + 2 * (Fintype.card Y : ℝ) / (M : ℝ) =
      2 * ((Fintype.card X : ℝ) + Fintype.card Y) / (M : ℝ)) by ring]

/-- **Algorithm 1 / Theorem 2.1 (`thm2_1_random_sampling_ub`, `GMRSW25` §2):**
Given any function `f : X → Y → ℝ` (`|f| ≤ 1`) and a public-coin two-way protocol `P` of cost `c`
estimating `f(x, y)` within `ε / 4` with error probability `≤ 1 / 3`, Algorithm 1 solves `EE_{f,ε}`
with failure probability `≤ 1 / 8 ≤ 1 / 3` using at most `k * (12 * s * c)` bits, where
`k = ⌈64 / ε^2⌉` and `s = ⌈log₂(16 * k)⌉ + 1` (`O~(R(f) / ε^2)`). -/
theorem thm2_1_random_sampling_ub {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    {c : Nat} (P : PubRandProtocol X Y ℝ) (hc : P.cost ≤ c)
    (herr : ∀ x y, 3 * countFin (fun r => decide (ε / 4 < |(P.prot r).eval x y - f x y|)) ≤ P.R) :
    let k := Nat.ceil (64 / ε ^ 2)
    let s := Nat.clog 2 (16 * k) + 1
    HasRandEEBound f ε (1 / 8) (k * (12 * s * c)) := by
  intro k s
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hk_ge : 64 / ε ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hs_pos : 1 ≤ s := Nat.le_add_left 1 _
  have hs_pow : 16 * k ≤ 2 ^ s := by
    have h1 : 16 * k ≤ 2 ^ Nat.clog 2 (16 * k) := Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ Nat.clog 2 (16 * k) ≤ 2 ^ s :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    exact le_trans h1 h2
  let Pamp := amplifyPubRandReal P s hs_pos
  let M := Nat.ceil (20 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge : 20 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε ≤ (M : ℝ) := by
    have hceil : 20 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε ≤
        (Nat.ceil (20 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) : ℝ) := Nat.le_ceil _
    rw [show (M : ℝ) = (Nat.ceil (20 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) : ℝ) + 1 by
      simp [M]]
    linarith
  let : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  let : Nonempty (Fin Pamp.R) := ⟨⟨0, Pamp.hR⟩⟩
  let Seed := ((Fin k → Fin M) × (Fin k → Fin M)) × (Fin k → Fin Pamp.R)
  let protoOf : Seed → DetCommProtocol (FinDist X) (FinDist Y) ℝ := fun ⟨⟨u, v⟩, r⟩ =>
    detMapOut (fun vs => (∑ i : Fin k, vs i) / (k : ℝ))
      (detSeqList k fun i =>
        detPrecomp (fun p => quantizeFinDist p M hM_pos (u i))
          (fun q => quantizeFinDist q M hM_pos (v i)) (Pamp.prot (r i)))
  let Q : RandCommProtocol (FinDist X) (FinDist Y) ℝ := (unifTypeDist Seed).map protoOf
  refine ⟨Q, ?_, fun p q => ?_⟩
  · refine RandCommProtocol.cost_le_of_all Q _ fun e he => ?_
    obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    dsimp only [protoOf]
    rw [detMapOut_ccCost]
    refine detSeqList_ccCost_le k _ (12 * s * c) fun i => ?_
    rw [detPrecomp_ccCost]
    exact le_trans (Pamp.cost_le (e₀.2.2 i)) (Nat.mul_le_mul_left (12 * s) hc)
  · unfold FinDist.prob
    rw [FinDist.expect_map]
    dsimp only [Seed]
    rw [← unifTypeDist_prod_expect, FinDist.expect_prod]
    let pM := (unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos)
    let qM := (unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)
    have hquant : |distEstTarget f pM qM - distEstTarget f p q| ≤ ε / 10 := by
      have hq := quantizeFinDist_prod_err p q hM_pos f hf
      have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hmul : 2 * ((Fintype.card X : ℝ) + Fintype.card Y) ≤ (ε / 10) * (M : ℝ) := by
        have h1 : 20 * ((Fintype.card X : ℝ) + Fintype.card Y) ≤ (M : ℝ) * ε :=
          (div_le_iff₀ hε0).mp hM_ge
        linarith
      exact le_trans hq ((div_le_iff₀ hM_real).mpr hmul)
    have hr_bound : ∀ (uv : (Fin k → Fin M) × (Fin k → Fin M)),
        (unifTypeDist (Fin k → Fin Pamp.R)).expect
          (fun r => if decide (ε < |(protoOf (uv, r)).eval p q - distEstTarget f p q|) = true
            then 1 else 0) ≤
        if ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (uv.1 i))
            (quantizeFinDist q M hM_pos (uv.2 i))) / (k : ℝ) - distEstTarget f pM qM|
          then 1 else (1 / 16 : ℝ) := by
      intro uv
      let xs := fun i => quantizeFinDist p M hM_pos (uv.1 i)
      let ys := fun i => quantizeFinDist q M hM_pos (uv.2 i)
      by_cases houter : ε / 2 ≤ |(∑ i : Fin k, f (xs i) (ys i)) / (k : ℝ) - distEstTarget f pM qM|
      · have houter' : ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (uv.1 i))
            (quantizeFinDist q M hM_pos (uv.2 i))) / (k : ℝ) - distEstTarget f pM qM| := houter
        simp only [houter', ↓reduceIte]
        calc (unifTypeDist (Fin k → Fin Pamp.R)).expect
              (fun r => if decide (ε < |(protoOf (uv, r)).eval p q - distEstTarget f p q|) = true
                then (1 : ℝ) else 0)
            ≤ (unifTypeDist (Fin k → Fin Pamp.R)).expect (fun _ => 1) :=
              (unifTypeDist (Fin k → Fin Pamp.R)).expect_le_expect fun _ _ => by
                split_ifs <;> norm_num
          _ = 1 := (unifTypeDist (Fin k → Fin Pamp.R)).expect_const 1
      · have houter' : ¬ ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (uv.1 i))
            (quantizeFinDist q M hM_pos (uv.2 i))) / (k : ℝ) - distEstTarget f pM qM| := houter
        simp only [houter', ↓reduceIte]
        push Not at houter
        have hsub_imp : ∀ r : Fin k → Fin Pamp.R,
            (ε < |(protoOf (uv, r)).eval p q - distEstTarget f p q|) →
            ((List.finRange k).any fun i =>
              decide (ε / 4 < |(Pamp.prot (r i)).eval (xs i) (ys i) - f (xs i) (ys i)|)) = true := by
          intro r hr
          by_contra hnone
          have hall : ∀ i : Fin k,
              |(Pamp.prot (r i)).eval (xs i) (ys i) - f (xs i) (ys i)| ≤ ε / 4 := by
            intro i
            by_contra hgt
            push Not at hgt
            apply hnone
            exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hgt⟩
          have heval : (protoOf (uv, r)).eval p q =
              (∑ i : Fin k, (Pamp.prot (r i)).eval (xs i) (ys i)) / (k : ℝ) := by
            dsimp only [protoOf]
            rw [detMapOut_eval]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [detSeqList_eval, detPrecomp_eval]
          have havg : |(protoOf (uv, r)).eval p q -
              (∑ i : Fin k, f (xs i) (ys i)) / (k : ℝ)| ≤ ε / 4 := by
            have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
            have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_pos hk_pos_r
            rw [heval, ← sub_div, ← Finset.sum_sub_distrib, abs_div, hk_abs, div_le_iff₀ hk_pos_r]
            calc |∑ i : Fin k, ((Pamp.prot (r i)).eval (xs i) (ys i) - f (xs i) (ys i))|
                ≤ ∑ i : Fin k, |(Pamp.prot (r i)).eval (xs i) (ys i) - f (xs i) (ys i)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i : Fin k, (ε / 4) := Finset.sum_le_sum fun i _ => hall i
              _ = (ε / 4) * (k : ℝ) := by simp [mul_comm]
          have htri := abs_sub_le ((protoOf (uv, r)).eval p q)
            ((∑ i : Fin k, f (xs i) (ys i)) / (k : ℝ)) (distEstTarget f pM qM)
          have htri2 := abs_sub_le ((protoOf (uv, r)).eval p q)
            (distEstTarget f pM qM) (distEstTarget f p q)
          linarith
        have hprob_le : (unifTypeDist (Fin k → Fin Pamp.R)).expect
            (fun r => if decide (ε < |(protoOf (uv, r)).eval p q - distEstTarget f p q|) = true
              then 1 else 0) ≤
            (unifTypeDist (Fin k → Fin Pamp.R)).prob
              (fun r => (List.finRange k).any fun i =>
                decide (ε / 4 < |(Pamp.prot (r i)).eval (xs i) (ys i) - f (xs i) (ys i)|)) := by
          unfold FinDist.prob
          refine (unifTypeDist (Fin k → Fin Pamp.R)).expect_le_expect fun e _ => ?_
          by_cases hgt : ε < |(protoOf (uv, e.2)).eval p q - distEstTarget f p q|
          · simp [hgt, hsub_imp e.2 hgt]
          · have hdf : decide (ε < |(protoOf (uv, e.2)).eval p q - distEstTarget f p q|) = false :=
              decide_eq_false hgt
            simp [hdf]
            split_ifs <;> norm_num
        have hunion : (unifTypeDist (Fin k → Fin Pamp.R)).prob
            (fun r => (List.finRange k).any fun i =>
              decide (ε / 4 < |(Pamp.prot (r i)).eval (xs i) (ys i) - f (xs i) (ys i)|)) ≤
            ∑ i : Fin k, (unifTypeDist (Fin k → Fin Pamp.R)).prob
              (fun r => decide (ε / 4 < |(Pamp.prot (r i)).eval (xs i) (ys i) - f (xs i) (ys i)|)) :=
          finDist_prob_exists_le _ k _
        have hcoord : ∀ i : Fin k, (unifTypeDist (Fin k → Fin Pamp.R)).prob
            (fun r => decide (ε / 4 < |(Pamp.prot (r i)).eval (xs i) (ys i) - f (xs i) (ys i)|)) ≤
            1 / (16 * (k : ℝ)) := by
          intro i
          unfold FinDist.prob
          rw [unifTypeDist_fun_expect,
            iid_expect_coord (unifTypeDist (Fin Pamp.R))
              (fun r => if decide (ε / 4 < |(Pamp.prot r).eval (xs i) (ys i) - f (xs i) (ys i)|) = true
                then (1 : ℝ) else 0) k i,
            unifTypeDist_expect, Fintype.card_fin]
          have hamp := amplifyPubRandReal_err P f herr s hs_pos (xs i) (ys i)
          have hcnt : (∑ a : Fin Pamp.R, if decide (ε / 4 < |(Pamp.prot a).eval (xs i) (ys i) -
              f (xs i) (ys i)|) = true then (1 : ℝ) else 0) =
              (countFin (fun a => decide (ε / 4 < |(Pamp.prot a).eval (xs i) (ys i) -
                f (xs i) (ys i)|)) : ℝ) := by
            unfold countFin
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hcnt]
          have hamp_r : (2 : ℝ) ^ s * (countFin (fun a => decide (ε / 4 < |(Pamp.prot a).eval (xs i) (ys i) -
              f (xs i) (ys i)|)) : ℝ) ≤ (Pamp.R : ℝ) := by exact_mod_cast hamp
          have hpow_r : 16 * (k : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hs_pow
          have hR_pos : (0 : ℝ) < (Pamp.R : ℝ) := Nat.cast_pos.mpr Pamp.hR
          have hk16_pos : (0 : ℝ) < 16 * (k : ℝ) := by positivity
          rw [div_le_div_iff₀ hR_pos hk16_pos]
          calc _ * (16 * (k : ℝ)) ≤ _ * (2 : ℝ) ^ s :=
                mul_le_mul_of_nonneg_left hpow_r (Nat.cast_nonneg _)
            _ = (2 : ℝ) ^ s * _ := mul_comm _ _
            _ ≤ (Pamp.R : ℝ) := hamp_r
            _ = 1 * (Pamp.R : ℝ) := (one_mul _).symm
        have hsum16 : ∑ i : Fin k, (unifTypeDist (Fin k → Fin Pamp.R)).prob
            (fun r => decide (ε / 4 < |(Pamp.prot (r i)).eval (xs i) (ys i) - f (xs i) (ys i)|)) ≤
            1 / 16 := by
          calc _ ≤ ∑ _i : Fin k, 1 / (16 * (k : ℝ)) := Finset.sum_le_sum fun i _ => hcoord i
            _ = (k : ℝ) * (1 / (16 * (k : ℝ))) := by simp
            _ = 1 / 16 := by field_simp [show (k : ℝ) ≠ 0 by positivity]
        exact le_trans hprob_le (le_trans hunion hsum16)
    have huv_step : (unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M))).expect
        (fun uv => (unifTypeDist (Fin k → Fin Pamp.R)).expect
          (fun r => if decide (ε < |(protoOf (uv, r)).eval p q - distEstTarget f p q|) = true
            then 1 else 0)) ≤
        (unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M))).expect
          (fun uv => if ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (uv.1 i))
              (quantizeFinDist q M hM_pos (uv.2 i))) / (k : ℝ) - distEstTarget f pM qM|
            then 1 else (1 / 16 : ℝ)) :=
      (unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M))).expect_le_expect fun e _ =>
        hr_bound e.2
    have hsplit_rhs : (unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M))).expect
        (fun uv => if ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (uv.1 i))
            (quantizeFinDist q M hM_pos (uv.2 i))) / (k : ℝ) - distEstTarget f pM qM|
          then 1 else (1 / 16 : ℝ)) ≤
        (unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M))).prob
          (fun uv => decide (ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (uv.1 i))
              (quantizeFinDist q M hM_pos (uv.2 i))) / (k : ℝ) - distEstTarget f pM qM|)) +
        (1 / 16 : ℝ) := by
      unfold FinDist.prob
      rw [← (unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M))).expect_const (1 / 16 : ℝ),
        ← finDist_expect_add]
      refine (unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M))).expect_le_expect fun e _ => ?_
      by_cases h : ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (e.2.1 i))
          (quantizeFinDist q M hM_pos (e.2.2 i))) / (k : ℝ) - distEstTarget f pM qM|
      · simp [h]
      · simp [h, FinDist.expect_const]
    have houter_prob : (unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M))).prob
        (fun uv => decide (ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (uv.1 i))
            (quantizeFinDist q M hM_pos (uv.2 i))) / (k : ℝ) - distEstTarget f pM qM|)) ≤
        1 / 16 := by
      unfold FinDist.prob
      rw [← unifTypeDist_prod_expect, FinDist.expect_prod, unifTypeDist_fun_expect]
      have hcomm : (finDistIid k (unifTypeDist (Fin M))).expect
          (fun u => (unifTypeDist (Fin k → Fin M)).expect
            (fun v => if decide (ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (u i))
                (quantizeFinDist q M hM_pos (v i))) / (k : ℝ) - distEstTarget f pM qM|) = true
              then 1 else 0)) =
          ((finDistIid k pM).prod (finDistIid k qM)).expect
            (fun xy => if decide (ε / 2 ≤ |(∑ i : Fin k, f (xy.1 i) (xy.2 i)) / (k : ℝ) -
                distEstTarget f pM qM|) = true then 1 else 0) := by
        simp_rw [unifTypeDist_fun_expect]
        rw [FinDist.expect_prod]
        have hq : ∀ u : Fin k → Fin M,
            (finDistIid k (unifTypeDist (Fin M))).expect
              (fun v => if decide (ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (u i))
                  (quantizeFinDist q M hM_pos (v i))) / (k : ℝ) - distEstTarget f pM qM|) = true
                then 1 else 0) =
            (finDistIid k qM).expect
              (fun ys => if decide (ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (u i))
                  (ys i)) / (k : ℝ) - distEstTarget f pM qM|) = true then 1 else 0) := fun u => by
          rw [finDistIid_congr_expect (unifTypeDist_fin_expect hM_pos) k]
          exact (finDistIid_map_expect (quantizeFinDist q M hM_pos) k (unifFinDist M hM_pos)
            (fun ys => if decide (ε / 2 ≤ |(∑ i : Fin k, f (quantizeFinDist p M hM_pos (u i))
              (ys i)) / (k : ℝ) - distEstTarget f pM qM|) = true then 1 else 0)).symm
        simp_rw [hq]
        rw [finDistIid_congr_expect (unifTypeDist_fin_expect hM_pos) k]
        exact (finDistIid_map_expect (quantizeFinDist p M hM_pos) k (unifFinDist M hM_pos)
          (fun xs => (finDistIid k qM).expect fun ys =>
            if decide (ε / 2 ≤ |(∑ i : Fin k, f (xs i) (ys i)) / (k : ℝ) -
              distEstTarget f pM qM|) = true then 1 else 0)).symm
      rw [hcomm]
      have hmean : ((finDistIid k pM).prod (finDistIid k qM)).expect
          (fun xy => (∑ i : Fin k, f (xy.1 i) (xy.2 i)) / (k : ℝ)) = distEstTarget f pM qM :=
        iid_sample_mean_expect pM qM f hk_pos
      have hcheb := finDist_chebyshev ((finDistIid k pM).prod (finDistIid k qM))
        (fun xy => (∑ i : Fin k, f (xy.1 i) (xy.2 i)) / (k : ℝ)) (by linarith : 0 < ε / 2)
      rw [hmean] at hcheb
      have hvar := iid_sample_mean_variance_le pM qM f hf hk_pos
      have hcheb_le : finVariance ((finDistIid k pM).prod (finDistIid k qM))
          (fun xy => (∑ i : Fin k, f (xy.1 i) (xy.2 i)) / (k : ℝ)) / (ε / 2) ^ 2 ≤ 1 / 16 := by
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        have hε2_pos : 0 < (ε / 2) ^ 2 := by positivity
        calc _ ≤ (1 / (k : ℝ)) / (ε / 2) ^ 2 := div_le_div_of_nonneg_right hvar hε2_pos.le
          _ = 4 / ((k : ℝ) * ε ^ 2) := by field_simp [ne_of_gt hk_pos_r, ne_of_gt hε0]; norm_num
          _ ≤ 4 / 64 := by
              have hmul : 64 ≤ (k : ℝ) * ε ^ 2 := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp hk_ge
              exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmul
          _ = 1 / 16 := by norm_num
      exact le_trans hcheb hcheb_le
    linarith [huv_step, hsplit_rhs, houter_prob]

end SamplingAndAlg1

/-! ## Section 3: Efron–Stein Debiasing (`g`), `Lemmas 2.3, 2.5, 2.6`, & `2x - 1` Separation -/

section EfronSteinDebias

/-- Efron–Stein top-degree debiasing estimator (`GMRSW25` Eq. `(2)`):
`g(x, y) = 𝔼_{a ∼ p}[f(a, y)] + 𝔼_{b ∼ q}[f(x, b)] - f(x, y)`. -/
def efronSteinDebias {X Y : Type} (p : FinDist X) (q : FinDist Y) (f : X → Y → ℝ)
    (x : X) (y : Y) : ℝ :=
  p.expect (fun a => f a y) + q.expect (fun b => f x b) - f x y

/-- Pointwise bound `|g(x, y)| ≤ 3` whenever `|f| ≤ 1`. -/
theorem efronSteinDebias_abs_le {X Y : Type} (p : FinDist X) (q : FinDist Y)
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) (x : X) (y : Y) :
    |efronSteinDebias p q f x y| ≤ 3 := by
  unfold efronSteinDebias
  have h1 : |p.expect fun a => f a y| ≤ 1 := abs_finDist_expect_le p (fun a => f a y) fun a => hf a y
  have h2 : |q.expect fun b => f x b| ≤ 1 := abs_finDist_expect_le q (fun b => f x b) fun b => hf x b
  have h3 := hf x y
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

/-- **Lemma 2.3 (`lemma2_3_row_col_unbiased`, `GMRSW25`):**
`efronSteinDebias p q f` is unbiased along every row (`y` fixed, `a ∼ p`), every column
(`x` fixed, `b ∼ q`), and over `p × q`. -/
theorem lemma2_3_row_col_unbiased {X Y : Type} (p : FinDist X) (q : FinDist Y) (f : X → Y → ℝ) :
    (∀ y : Y, p.expect (fun a => efronSteinDebias p q f a y) = distEstTarget f p q) ∧
    (∀ x : X, q.expect (fun b => efronSteinDebias p q f x b) = distEstTarget f p q) ∧
    ((p.prod q).expect (fun xy => efronSteinDebias p q f xy.1 xy.2) = distEstTarget f p q) := by
  have hrow : ∀ y : Y, p.expect (fun a => efronSteinDebias p q f a y) = distEstTarget f p q := by
    intro y
    unfold efronSteinDebias
    rw [finDist_expect_sub, finDist_expect_add, p.expect_const, distEstTarget_eq_iter,
      finDist_expect_prod_comm]
    ring
  have hcol : ∀ x : X, q.expect (fun b => efronSteinDebias p q f x b) = distEstTarget f p q := by
    intro x
    unfold efronSteinDebias
    rw [finDist_expect_sub, finDist_expect_add, q.expect_const, distEstTarget_eq_iter,
      finDist_expect_prod_comm]
    ring
  refine ⟨hrow, hcol, ?_⟩
  rw [FinDist.expect_prod]
  simp_rw [hcol, p.expect_const]

/-- Grid average estimator `z = (1 / k^2) ∑_{i, j} g(x_i, y_j)` of `Lemma 2.6`. -/
noncomputable def gridDebiasEst {X Y : Type} (p : FinDist X) (q : FinDist Y) (f : X → Y → ℝ)
    (k : Nat) (xs : Fin k → X) (ys : Fin k → Y) : ℝ :=
  (∑ i : Fin k, ∑ j : Fin k, efronSteinDebias p q f (xs i) (ys j)) / (k : ℝ) ^ 2

/-- **Lemma 2.6 (`lemma2_6_grid_estimator_variance`, `GMRSW25`):**
For any `k ≥ 1` and `|f| ≤ 1`, `z = (1 / k^2) ∑_{i,j} g(x_i, y_j)` is unbiased (`𝔼[z] = 𝔼_{p,q}[f]`)
and satisfies `Var[z] ≤ 16 / k^2` because all three off-diagonal covariance blocks vanish by
row/column unbiasedness (`Lemma 2.3`). -/
theorem lemma2_6_grid_estimator_variance {X Y : Type} (p : FinDist X) (q : FinDist Y)
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {k : Nat} (hk : 1 ≤ k) :
    ((finDistIid k p).prod (finDistIid k q)).expect
        (fun xy => gridDebiasEst p q f k xy.1 xy.2) = distEstTarget f p q ∧
    finVariance ((finDistIid k p).prod (finDistIid k q))
        (fun xy => gridDebiasEst p q f k xy.1 xy.2) ≤ 16 / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
  have h23 := lemma2_3_row_col_unbiased p q f
  let μ := distEstTarget f p q
  let gHat : X → Y → ℝ := fun x y => efronSteinDebias p q f x y - μ
  have hmean : ((finDistIid k p).prod (finDistIid k q)).expect
      (fun xy => gridDebiasEst p q f k xy.1 xy.2) = μ := by
    unfold gridDebiasEst
    rw [FinDist.expect_prod]
    have hq : ∀ xs : Fin k → X,
        (finDistIid k q).expect (fun ys =>
          (∑ i : Fin k, ∑ j : Fin k, efronSteinDebias p q f (xs i) (ys j)) / (k : ℝ) ^ 2) =
          (∑ i : Fin k, ∑ _j : Fin k, μ) / (k : ℝ) ^ 2 := by
      intro xs
      simp_rw [div_eq_inv_mul, FinDist.expect_const_mul, FinDist.expect_finset_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [iid_expect_coord q (fun y => efronSteinDebias p q f (xs i) y) k j, h23.2.1 (xs i)]
    simp_rw [hq]
    rw [(finDistIid k p).expect_const]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hk_pos]
  refine ⟨hmean, ?_⟩
  unfold finVariance
  rw [hmean]
  have hsub : ∀ xs ys,
      (gridDebiasEst p q f k xs ys - μ) ^ 2 =
        (∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
          gHat (xs i) (ys j) * gHat (xs i') (ys j')) / (k : ℝ) ^ 4 := by
    intro xs ys
    have h1 : gridDebiasEst p q f k xs ys - μ =
        (∑ i : Fin k, ∑ j : Fin k, gHat (xs i) (ys j)) / (k : ℝ) ^ 2 := by
      unfold gridDebiasEst
      have hsum : (∑ i : Fin k, ∑ j : Fin k, gHat (xs i) (ys j)) =
          (∑ i : Fin k, ∑ j : Fin k, efronSteinDebias p q f (xs i) (ys j)) - (k : ℝ) ^ 2 * μ := by
        simp only [gHat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum]
      field_simp [ne_of_gt hk2_pos]
    rw [h1, div_pow, show ((k : ℝ) ^ 2) ^ 2 = (k : ℝ) ^ 4 by ring, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => Finset.mul_sum _ _ _
  have hcon : ((finDistIid k p).prod (finDistIid k q)).expect
      (fun xy => (∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
        gHat (xy.1 i) (xy.2 j) * gHat (xy.1 i') (xy.2 j')) / (k : ℝ) ^ 4) =
      (∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
        ((finDistIid k p).prod (finDistIid k q)).expect
          (fun xy => gHat (xy.1 i) (xy.2 j) * gHat (xy.1 i') (xy.2 j'))) / (k : ℝ) ^ 4 := by
    simp_rw [div_eq_inv_mul, FinDist.expect_const_mul, FinDist.expect_finset_sum]
  rw [show (fun xy : (Fin k → X) × (Fin k → Y) => (gridDebiasEst p q f k xy.1 xy.2 - μ) ^ 2) =
      fun xy => (∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
        gHat (xy.1 i) (xy.2 j) * gHat (xy.1 i') (xy.2 j')) / (k : ℝ) ^ 4 from
      funext fun xy => hsub xy.1 xy.2, hcon]
  have hrow0 : ∀ y : Y, p.expect (fun x => gHat x y) = 0 := fun y => by
    simp only [gHat, finDist_expect_sub, p.expect_const, h23.1 y]
    exact sub_self μ
  have hcol0 : ∀ x : X, q.expect (fun y => gHat x y) = 0 := fun x => by
    simp only [gHat, finDist_expect_sub, q.expect_const, h23.2.1 x]
    exact sub_self μ
  have hgHat_bd : ∀ x y, |gHat x y| ≤ 4 := fun x y => by
    have h1 := efronSteinDebias_abs_le p q f hf x y
    have h2 : |μ| ≤ 1 := abs_distEstTarget_le_one f hf p q
    exact le_trans (abs_sub _ _) (by linarith)
  have hterm : ∀ i j i' j' : Fin k,
      ((finDistIid k p).prod (finDistIid k q)).expect
        (fun xy => gHat (xy.1 i) (xy.2 j) * gHat (xy.1 i') (xy.2 j')) ≤
        if i = i' ∧ j = j' then 16 else 0 := by
    intro i j i' j'
    by_cases hij : i = i' ∧ j = j'
    · rcases hij with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [← ((finDistIid k p).prod (finDistIid k q)).expect_const 16]
      exact ((finDistIid k p).prod (finDistIid k q)).expect_le_expect fun e _ => by
        have hbd := hgHat_bd (e.2.1 i) (e.2.2 j)
        rw [abs_le] at hbd
        nlinarith
    · simp only [hij, ↓reduceIte]
      by_cases hj : j = j'
      · have hi : i ≠ i' := fun h => hij ⟨h, hj⟩
        subst hj
        rw [FinDist.expect_prod, finDist_expect_prod_comm]
        have hp : ∀ ys : Fin k → Y,
            (finDistIid k p).expect (fun xs => gHat (xs i) (ys j) * gHat (xs i') (ys j)) = 0 := by
          intro ys
          rw [iid_expect_pair p (fun x => gHat x (ys j)) (fun x => gHat x (ys j)) k i i' hi,
            hrow0 (ys j), mul_zero]
        simp_rw [hp, (finDistIid k q).expect_const]
        exact le_rfl
      · rw [FinDist.expect_prod]
        have hq : ∀ xs : Fin k → X,
            (finDistIid k q).expect (fun ys => gHat (xs i) (ys j) * gHat (xs i') (ys j')) = 0 := by
          intro xs
          rw [iid_expect_pair q (gHat (xs i)) (gHat (xs i')) k j j' hj, hcol0 (xs i), zero_mul]
        simp_rw [hq, (finDistIid k p).expect_const]
        exact le_rfl
  have hsum_le : (∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
      ((finDistIid k p).prod (finDistIid k q)).expect
        (fun xy => gHat (xy.1 i) (xy.2 j) * gHat (xy.1 i') (xy.2 j'))) ≤ 16 * (k : ℝ) ^ 2 := by
    calc _ ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
            (if i = i' ∧ j = j' then (16 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => hterm i j i' j'
      _ = 16 * (k : ℝ) ^ 2 := by
          have hinner : ∀ i j : Fin k,
              (∑ i' : Fin k, ∑ j' : Fin k, (if i = i' ∧ j = j' then (16 : ℝ) else 0)) = 16 := by
            intro i j
            have hi' : ∀ i' : Fin k, (∑ j' : Fin k, (if i = i' ∧ j = j' then (16 : ℝ) else 0)) =
                if i = i' then 16 else 0 := fun i' => by
              by_cases hii' : i = i'
              · subst hii'; simp
              · simp [hii']
            simp_rw [hi', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc _ ≤ (16 * (k : ℝ) ^ 2) / (k : ℝ) ^ 4 := div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = 16 / (k : ℝ) ^ 2 := by field_simp [ne_of_gt hk_pos]

/-- **Variance Separation on `f(x, y) = 2x - 1` (`naive_grid_separation_two_x_sub_one`,
`GMRSW25` §2.1):**
Under uniform `p = q = unifTypeDist Bool`, the naive `k × k` estimator
`z₁ = (1 / k^2) ∑_{i, j} f(x_i, y_j)` has variance `1 / k` (`Θ(1 / k)`), whereas the Efron–Stein
debiaser `g(x, y)` vanishes identically (`g ≡ 0`), giving `Var[z] = 0 ≤ 16 / k^2`. -/
theorem naive_grid_separation_two_x_sub_one {k : Nat} (hk : 1 ≤ k) :
    let f : Bool → Bool → ℝ := fun x _ => if x then 1 else -1
    let p := unifTypeDist Bool
    let q := unifTypeDist Bool
    let z₁ : (Fin k → Bool) × (Fin k → Bool) → ℝ :=
      fun xy => (∑ i : Fin k, ∑ j : Fin k, f (xy.1 i) (xy.2 j)) / (k : ℝ) ^ 2
    distEstTarget f p q = 0 ∧
    finVariance ((finDistIid k p).prod (finDistIid k q)) z₁ = 1 / (k : ℝ) ∧
    (∀ x y : Bool, efronSteinDebias p q f x y = 0) ∧
    finVariance ((finDistIid k p).prod (finDistIid k q))
      (fun xy => gridDebiasEst p q f k xy.1 xy.2) = 0 := by
  intro f p q z₁
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp_f : ∀ y : Bool, p.expect (fun x => f x y) = 0 := fun y => by
    rw [unifTypeDist_expect, Fintype.card_bool]
    simp [f]
  have htarget : distEstTarget f p q = 0 := by
    rw [distEstTarget_eq_iter, finDist_expect_prod_comm]
    simp_rw [hp_f, q.expect_const]
  have hg0 : ∀ x y : Bool, efronSteinDebias p q f x y = 0 := fun x y => by
    unfold efronSteinDebias
    rw [hp_f y, q.expect_const]
    ring
  have hvar_g : finVariance ((finDistIid k p).prod (finDistIid k q))
      (fun xy => gridDebiasEst p q f k xy.1 xy.2) = 0 := by
    unfold finVariance gridDebiasEst
    simp [hg0, FinDist.expect_const]
  have hz1_eq : ∀ xs ys, z₁ (xs, ys) = (∑ i : Fin k, f (xs i) true) / (k : ℝ) := by
    intro xs ys
    dsimp only [z₁, f]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (∑ i : Fin k, (k : ℝ) * if xs i = true then (1 : ℝ) else -1) =
        (k : ℝ) * ∑ i : Fin k, if xs i = true then (1 : ℝ) else -1 := (Finset.mul_sum _ _ _).symm
    rw [hmul]
    field_simp [ne_of_gt hk_pos]
  have hz1_mean : ((finDistIid k p).prod (finDistIid k q)).expect z₁ = 0 := by
    rw [FinDist.expect_prod]
    simp_rw [show ∀ xs ys, z₁ (xs, ys) = (∑ i : Fin k, f (xs i) true) / (k : ℝ) from hz1_eq,
      (finDistIid k q).expect_const, div_eq_inv_mul, FinDist.expect_const_mul,
      FinDist.expect_finset_sum]
    have hc : ∀ i : Fin k, (finDistIid k p).expect (fun xs => f (xs i) true) = 0 := fun i => by
      rw [iid_expect_coord p (fun x => f x true) k i, hp_f true]
    simp [hc]
  have hvar_z1 : finVariance ((finDistIid k p).prod (finDistIid k q)) z₁ = 1 / (k : ℝ) := by
    unfold finVariance
    rw [hz1_mean]
    simp_rw [sub_zero, show ∀ xy : (Fin k → Bool) × (Fin k → Bool), z₁ xy =
        (∑ i : Fin k, f (xy.1 i) true) / (k : ℝ) from fun xy => hz1_eq xy.1 xy.2]
    rw [FinDist.expect_prod]
    simp_rw [(finDistIid k q).expect_const]
    have hsq : ∀ xs : Fin k → Bool,
        ((∑ i : Fin k, f (xs i) true) / (k : ℝ)) ^ 2 =
          (∑ i : Fin k, ∑ j : Fin k, f (xs i) true * f (xs j) true) / (k : ℝ) ^ 2 := by
      intro xs
      rw [div_pow, sq, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hsq, div_eq_inv_mul, FinDist.expect_const_mul, FinDist.expect_finset_sum]
    have hterm : ∀ i j : Fin k,
        (finDistIid k p).expect (fun xs => f (xs i) true * f (xs j) true) =
          if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have h1 : ∀ xs : Fin k → Bool, f (xs i) true * f (xs i) true = 1 := fun xs => by
          cases xs i <;> simp [f]
        simp_rw [h1, (finDistIid k p).expect_const]
      · simp only [hij, ↓reduceIte]
        rw [iid_expect_pair p (fun x => f x true) (fun x => f x true) k i j hij, hp_f true, mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [ne_of_gt hk_pos]
  exact ⟨htarget, hvar_z1, hg0, hvar_g⟩

/-- Public-coin one-way communication protocol where Alice sends `cost` bits (`Fin (2 ^ cost)`)
and Bob outputs a value in `α` from the message and his private input `y`. -/
structure PubOneWayAliceProto (X Y α : Type) where
  -- Number of public random outcomes (`0 < R`).
  R : Nat
  -- Nonemptiness witness for the coin space.
  hR : 0 < R
  -- Message length in bits (`0` bits allowed).
  cost : Nat
  -- Alice's encoding function.
  msg : Fin R → X → Fin (2 ^ cost)
  -- Bob's decoding function.
  dec : Fin R → Fin (2 ^ cost) → Y → α

/-- Evaluate a `PubOneWayAliceProto` at public coin `r` and inputs `(x, y)`. -/
def PubOneWayAliceProto.eval {X Y α : Type} (P : PubOneWayAliceProto X Y α)
    (r : Fin P.R) (x : X) (y : Y) : α :=
  P.dec r (P.msg r x) y

/-- Public-coin one-way communication protocol where Bob sends `cost` bits (`Fin (2 ^ cost)`)
and Alice outputs a value in `α`. -/
structure PubOneWayBobProto (X Y α : Type) where
  -- Number of public random outcomes (`0 < R`).
  R : Nat
  -- Nonemptiness witness for the coin space.
  hR : 0 < R
  -- Message length in bits (`0` bits allowed).
  cost : Nat
  -- Bob's encoding function.
  msg : Fin R → Y → Fin (2 ^ cost)
  -- Alice's decoding function.
  dec : Fin R → Fin (2 ^ cost) → X → α

/-- Evaluate a `PubOneWayBobProto` at public coin `r` and inputs `(x, y)`. -/
def PubOneWayBobProto.eval {X Y α : Type} (P : PubOneWayBobProto X Y α)
    (r : Fin P.R) (x : X) (y : Y) : α :=
  P.dec r (P.msg r y) x

/-- Alice-side bit encoding of `getX x < 2 ^ b` in `b` Alice bits. -/
def encodeFinBits {X Y α : Type} (getX : X → Nat) :
    (b : Nat) → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, k => k 0
  | b + 1, k =>
      .alice (fun x => decide (Nat.testBit (getX x) b))
        (encodeFinBits getX b (fun m => k m))
        (encodeFinBits getX b (fun m => k (m + 2 ^ b)))

/-- Cost of `encodeFinBits getX b k` is at most `b + sup_m (k m).ccCost`. -/
theorem encodeFinBits_ccCost_le {X Y α : Type} (getX : X → Nat) :
    ∀ (b : Nat) (k : Nat → DetCommProtocol X Y α) (c₂ : Nat),
      (∀ m, (k m).ccCost ≤ c₂) → (encodeFinBits getX b k).ccCost ≤ b + c₂
  | 0, k, c₂, hc => by simpa [encodeFinBits] using hc 0
  | b + 1, k, c₂, hc => by
      dsimp only [encodeFinBits, DetCommProtocol.ccCost]
      have h1 := encodeFinBits_ccCost_le getX b (fun m => k m) c₂ (fun m => hc m)
      have h2 := encodeFinBits_ccCost_le getX b (fun m => k (m + 2 ^ b)) c₂
        (fun m => hc (m + 2 ^ b))
      omega

private theorem lt_two_eq_zero_or_one {n : Nat} (hn : n < 2) : n = 0 ∨ n = 1 := by omega

/-- Exact decoding correctness of `encodeFinBits` for any `getX x < 2 ^ b`. -/
theorem encodeFinBits_eval {X Y α : Type} (getX : X → Nat) :
    ∀ (b : Nat) (k : Nat → DetCommProtocol X Y α) (x : X) (y : Y),
      getX x < 2 ^ b →
      (encodeFinBits getX b k).eval x y = (k (getX x)).eval x y
  | 0, k, x, y, hx => by
      have hx0 : getX x = 0 := by omega
      simp [encodeFinBits, hx0]
  | b + 1, k, x, y, hx => by
      dsimp only [encodeFinBits, DetCommProtocol.eval]
      have hlow : getX x % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hdiv : getX x / 2 ^ b < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        simpa [Nat.pow_succ, Nat.mul_comm] using hx
      have hq01 : getX x / 2 ^ b = 0 ∨ getX x / 2 ^ b = 1 := lt_two_eq_zero_or_one hdiv
      have hbit : Nat.testBit (getX x) b = decide (getX x / 2 ^ b = 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        rcases hq01 with hq | hq <;> simp [hq]
      by_cases hb : Nat.testBit (getX x) b = true
      · have hq1 : getX x / 2 ^ b = 1 := of_decide_eq_true (hbit ▸ hb)
        have hdecomp : getX x = getX x % 2 ^ b + 2 ^ b := by
          have := Nat.div_add_mod (getX x) (2 ^ b)
          rw [hq1, mul_one, add_comm] at this
          exact this.symm
        simp [hb]
        have hcong : ∀ (b' : Nat) (f₁ f₂ : X → Nat) (k₁ : Nat → DetCommProtocol X Y α),
            (∀ i < b', Nat.testBit (f₁ x) i = Nat.testBit (f₂ x) i) →
            (encodeFinBits f₁ b' k₁).eval x y = (encodeFinBits f₂ b' k₁).eval x y := by
          intro b'
          induction b' with
          | zero => intro _ _ _ _; rfl
          | succ m ihm =>
              intro f₁ f₂ k₁ hbits
              dsimp only [encodeFinBits, DetCommProtocol.eval]
              simp only [hbits m (Nat.lt_succ_self m)]
              by_cases htm : Nat.testBit (f₂ x) m = true
              · simp [htm]
                exact ihm f₁ f₂ _ fun i hi => hbits i (Nat.lt_succ_of_lt hi)
              · simp [htm]
                exact ihm f₁ f₂ _ fun i hi => hbits i (Nat.lt_succ_of_lt hi)
        rw [hcong b getX (fun z => getX z % 2 ^ b) (fun m => k (m + 2 ^ b)) (fun i hi => by
          simp [Nat.testBit_mod_two_pow, hi])]
        rw [encodeFinBits_eval (fun z => getX z % 2 ^ b) b (fun m => k (m + 2 ^ b)) x y hlow]
        rw [← hdecomp]
      · have hbf : Nat.testBit (getX x) b = false := Bool.eq_false_iff.mpr hb
        have hq0 : getX x / 2 ^ b = 0 := by
          have hdec : decide (getX x / 2 ^ b = 1) = false := hbit ▸ hbf
          rcases hq01 with h0 | h1
          · exact h0
          · simp [h1] at hdec
        have hlt : getX x < 2 ^ b := by
          have := Nat.div_add_mod (getX x) (2 ^ b)
          rw [hq0, mul_zero, zero_add] at this
          rw [← this]
          exact Nat.mod_lt _ (Nat.pow_pos (by decide))
        simp [hbf]
        exact encodeFinBits_eval getX b k x y hlt

/-- Swap Alice and Bob roles in a deterministic communication protocol at zero cost. -/
def detSwap {X Y α : Type} : DetCommProtocol X Y α → DetCommProtocol Y X α
  | .leaf a => .leaf a
  | .alice f l r => .bob f (detSwap l) (detSwap r)
  | .bob g l r => .alice g (detSwap l) (detSwap r)

/-- Evaluating `detSwap π` on `(y, x)` equals evaluating `π` on `(x, y)`. -/
@[simp] theorem detSwap_eval {X Y α : Type} (π : DetCommProtocol X Y α) (x : X) (y : Y) :
    (detSwap π).eval y x = π.eval x y := by
  induction π with
  | leaf _ => rfl
  | alice f l r ihl ihr =>
      dsimp only [detSwap, DetCommProtocol.eval]
      by_cases h : f x = true <;> simp [h, ihl, ihr]
  | bob g l r ihl ihr =>
      dsimp only [detSwap, DetCommProtocol.eval]
      by_cases h : g y = true <;> simp [h, ihl, ihr]

/-- `detSwap` preserves communication cost identically. -/
@[simp] theorem detSwap_ccCost {X Y α : Type} (π : DetCommProtocol X Y α) :
    (detSwap π).ccCost = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detSwap, DetCommProtocol.ccCost, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [detSwap, DetCommProtocol.ccCost, ihl, ihr]

/-- Bob-side bit encoding of `getY y < 2 ^ b` in `b` Bob bits. -/
def encodeFinBitsBob {X Y α : Type} (getY : Y → Nat) (b : Nat)
    (k : Nat → DetCommProtocol X Y α) : DetCommProtocol X Y α :=
  detSwap (encodeFinBits getY b (fun m => detSwap (k m)))

/-- Cost of `encodeFinBitsBob getY b k` is at most `b + sup_m (k m).ccCost`. -/
theorem encodeFinBitsBob_ccCost_le {X Y α : Type} (getY : Y → Nat) (b : Nat)
    (k : Nat → DetCommProtocol X Y α) (c₂ : Nat) (hc : ∀ m, (k m).ccCost ≤ c₂) :
    (encodeFinBitsBob getY b k).ccCost ≤ b + c₂ := by
  unfold encodeFinBitsBob
  rw [detSwap_ccCost]
  exact encodeFinBits_ccCost_le getY b _ c₂ (fun m => by rw [detSwap_ccCost]; exact hc m)

/-- Exact decoding correctness of `encodeFinBitsBob` for any `getY y < 2 ^ b`. -/
theorem encodeFinBitsBob_eval {X Y α : Type} (getY : Y → Nat) (b : Nat)
    (k : Nat → DetCommProtocol X Y α) (x : X) (y : Y) (hy : getY y < 2 ^ b) :
    (encodeFinBitsBob getY b k).eval x y = (k (getY y)).eval x y := by
  unfold encodeFinBitsBob
  rw [detSwap_eval, encodeFinBits_eval getY b _ y x hy, detSwap_eval]

/-- Scalar rounding grid index in `Fin (2 ^ b)` for `u ∈ [-1, 1]`. -/
noncomputable def roundUnitIdx (b : Nat) (u : ℝ) : Nat :=
  let t := (clampUnit u + 1) / 2
  min (2 ^ b - 1) (Nat.floor (t * (2 ^ b : ℝ)))

/-- Reconstructed scalar in `[-1, 1]` from `b`-bit index `m`. -/
noncomputable def decodeUnitIdx (b m : Nat) : ℝ :=
  2 * (((m : ℝ) + 1 / 2) / (2 ^ b : ℝ)) - 1

/-- `roundUnitIdx b u < 2 ^ b` unconditionally for all `b : Nat` and `u : ℝ`. -/
theorem roundUnitIdx_lt (b : Nat) (u : ℝ) : roundUnitIdx b u < 2 ^ b := by
  unfold roundUnitIdx
  dsimp only
  have hpow : 0 < 2 ^ b := Nat.pow_pos (by decide)
  exact Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hpow (by decide))

/-- `[GMRSW25-E7]` Scalar rounding error: for `b = Nat.clog 2 (Nat.ceil (80 / ε))` (`0 < ε`),
`|decodeUnitIdx b (roundUnitIdx b u) - clampUnit u| ≤ ε / 80`. -/
theorem roundUnit_err {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    let b := Nat.clog 2 (Nat.ceil (80 / ε))
    |decodeUnitIdx b (roundUnitIdx b u) - clampUnit u| ≤ ε / 80 := by
  intro b
  have hpow_ge : 80 / ε ≤ (2 ^ b : ℝ) := by
    have h1 : Nat.ceil (80 / ε) ≤ 2 ^ b := Nat.le_pow_clog (by decide) _
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hpow_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hcu := abs_le.mp (abs_clampUnit_le_one u)
  set t := (clampUnit u + 1) / 2
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have ht_eq : clampUnit u = 2 * t - 1 := by dsimp only [t]; ring
  have hdecode : decodeUnitIdx b (roundUnitIdx b u) - clampUnit u =
      2 * ((((roundUnitIdx b u : ℝ) + 1 / 2) / (2 ^ b : ℝ)) - t) := by
    unfold decodeUnitIdx
    rw [ht_eq]
    ring
  rw [hdecode, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm_bd : |((roundUnitIdx b u : ℝ) + 1 / 2) / (2 ^ b : ℝ) - t| ≤ 1 / (2 * (2 ^ b : ℝ)) := by
    unfold roundUnitIdx
    dsimp only
    by_cases htop : Nat.floor (t * (2 ^ b : ℝ)) < 2 ^ b
    · have hmin : min (2 ^ b - 1) (Nat.floor (t * (2 ^ b : ℝ))) = Nat.floor (t * (2 ^ b : ℝ)) := by
        exact min_eq_right (Nat.le_pred_of_lt htop)
      rw [hmin]
      have hfl : (Nat.floor (t * (2 ^ b : ℝ)) : ℝ) ≤ t * (2 ^ b : ℝ) :=
        Nat.floor_le (mul_nonneg ht0 hpow_pos.le)
      have hfu : t * (2 ^ b : ℝ) < (Nat.floor (t * (2 ^ b : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [abs_le]
      constructor
      · have hnum : -(1 / 2 : ℝ) ≤ ((Nat.floor (t * (2 ^ b : ℝ)) : ℝ) + 1 / 2) - t * (2 ^ b : ℝ) := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hnum hpow_pos.le
        have h1 : (((Nat.floor (t * (2 ^ b : ℝ)) : ℝ) + 1 / 2) - t * (2 ^ b : ℝ)) / (2 ^ b : ℝ) =
            ((Nat.floor (t * (2 ^ b : ℝ)) : ℝ) + 1 / 2) / (2 ^ b : ℝ) - t := by
          field_simp [ne_of_gt hpow_pos]
        have h2 : -(1 / 2 : ℝ) / (2 ^ b : ℝ) = -(1 / (2 * (2 ^ b : ℝ))) := by ring
        linarith
      · have hnum : ((Nat.floor (t * (2 ^ b : ℝ)) : ℝ) + 1 / 2) - t * (2 ^ b : ℝ) ≤ 1 / 2 := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hnum hpow_pos.le
        have h1 : (((Nat.floor (t * (2 ^ b : ℝ)) : ℝ) + 1 / 2) - t * (2 ^ b : ℝ)) / (2 ^ b : ℝ) =
            ((Nat.floor (t * (2 ^ b : ℝ)) : ℝ) + 1 / 2) / (2 ^ b : ℝ) - t := by
          field_simp [ne_of_gt hpow_pos]
        have h2 : (1 / 2 : ℝ) / (2 ^ b : ℝ) = 1 / (2 * (2 ^ b : ℝ)) := by ring
        linarith
    · rw [not_lt] at htop
      have hmin : min (2 ^ b - 1) (Nat.floor (t * (2 ^ b : ℝ))) = 2 ^ b - 1 :=
        min_eq_left (le_trans (Nat.sub_le _ 1) htop)
      rw [hmin]
      have ht_ge : (2 ^ b : ℝ) ≤ t * (2 ^ b : ℝ) := by
        have hcast : (2 ^ b : ℝ) ≤ (Nat.floor (t * (2 ^ b : ℝ)) : ℝ) := by exact_mod_cast htop
        exact le_trans hcast (Nat.floor_le (mul_nonneg ht0 hpow_pos.le))
      have ht_eq1 : t = 1 := by
        have : 1 ≤ t := by nlinarith
        linarith
      rw [ht_eq1]
      have hpow1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      have hcast : ((2 ^ b - 1 : Nat) : ℝ) = (2 ^ b : ℝ) - 1 := by
        rw [Nat.cast_sub hpow1]; norm_num
      rw [hcast]
      have heq : (((2 ^ b : ℝ) - 1 + 1 / 2) / (2 ^ b : ℝ) - 1) = -(1 / (2 * (2 ^ b : ℝ))) := by
        field_simp [ne_of_gt hpow_pos]
        ring
      rw [heq, abs_neg, abs_of_pos (by positivity)]
  have hinv : 1 / (2 ^ b : ℝ) ≤ ε / 80 := by
    rw [one_div_le hpow_pos (by positivity)]
    linarith [hpow_ge]
  calc 2 * |((roundUnitIdx b u : ℝ) + 1 / 2) / (2 ^ b : ℝ) - t|
      ≤ 2 * (1 / (2 * (2 ^ b : ℝ))) := mul_le_mul_of_nonneg_left hm_bd (by norm_num)
    _ = 1 / (2 ^ b : ℝ) := by ring
    _ ≤ ε / 80 := hinv

private theorem foldl_pack_lt_and_extract {B : Nat} (hB : 0 < B) :
    ∀ (L : Nat) (d : Fin L → Nat), (∀ j, d j < B) →
      let code := (List.finRange L).foldl (fun acc j => acc * B + d j) 0
      code < B ^ L ∧ ∀ j : Fin L, (code / B ^ (L - 1 - j.val)) % B = d j := by
  intro L
  have hgen : ∀ (n : Nat) (d : Fin n → Nat), (∀ j, d j < B) →
      ∀ init : Nat,
        (List.finRange n).foldl (fun acc j => acc * B + d j) init =
          init * B ^ n + (List.finRange n).foldl (fun acc j => acc * B + d j) 0 ∧
        (List.finRange n).foldl (fun acc j => acc * B + d j) 0 < B ^ n := by
    intro n
    induction n with
    | zero =>
        intro d _ init
        simp
    | succ m ih =>
        intro d hd init
        simp_rw [List.finRange_succ, List.foldl_cons, List.foldl_map, zero_mul, zero_add]
        have h1 := ih (fun j => d j.succ) (fun j => hd j.succ) (init * B + d 0)
        have h2 := ih (fun j => d j.succ) (fun j => hd j.succ) (d 0)
        have hpow : B ^ (m + 1) = B * B ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        constructor
        · rw [h1.1, h2.1, hpow]
          ring
        · rw [h2.1, hpow]
          have hd0 := hd 0
          have hrem := h2.2
          nlinarith [Nat.mul_pos hB (Nat.pow_pos hB (n := m))]
  suffices hex : ∀ (L : Nat) (d : Fin L → Nat), (∀ j, d j < B) →
      ∀ j : Fin L, ((List.finRange L).foldl (fun acc j => acc * B + d j) 0 /
        B ^ (L - 1 - j.val)) % B = d j from
    fun d hd => ⟨(hgen L d hd 0).2, hex L d hd⟩
  intro L
  induction L with
  | zero => intro _ _ j; exact j.elim0
  | succ m ih =>
      intro d hd j
      rw [List.finRange_succ, List.foldl_cons, List.foldl_map, zero_mul, zero_add]
      have hsplit := hgen m (fun i => d i.succ) (fun i => hd i.succ) (d 0)
      rw [hsplit.1]
      cases j using Fin.cases with
      | zero =>
          simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
          have hlt := hsplit.2
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos hB),
            Nat.div_eq_of_lt hlt, zero_add]
          exact Nat.mod_eq_of_lt (hd 0)
      | succ j' =>
          have hj' : j'.val < m := j'.isLt
          have hpow_eq : (m + 1 - 1 - j'.succ.val) = m - 1 - j'.val := by
            simp only [Fin.val_succ]; omega
          rw [hpow_eq]
          have hexp : m - 1 - j'.val < m := by omega
          have hdiv_pow : d 0 * B ^ m = B ^ (m - 1 - j'.val) * (d 0 * B ^ (j'.val + 1)) := by
            have hpa : B ^ m = B ^ (m - 1 - j'.val) * B ^ (j'.val + 1) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpa]; ring
          rw [hdiv_pow, Nat.mul_add_div (Nat.pow_pos hB),
            show d 0 * B ^ (j'.val + 1) = B * (d 0 * B ^ j'.val) by rw [Nat.pow_succ]; ring,
            Nat.mul_add_mod]
          exact ih (fun i => d i.succ) (fun i => hd i.succ) j'

/-- Amplify a `PubOneWayAliceProto` by `12 * s` (`majority_amp_two_pow` + `median12s`), preserving
strict one-way structure (`Alice` sends `12 * s * P.cost` bits, `Bob` decodes locally). -/
noncomputable def amplifyOneWayAlice {X Y : Type} (P : PubOneWayAliceProto X Y ℝ)
    (s : Nat) (hs : 1 ≤ s) : PubOneWayAliceProto X Y ℝ where
  R := P.R ^ (12 * s)
  hR := Nat.pow_pos P.hR
  cost := 12 * s * P.cost
  msg := fun r x =>
    let tup := (finFunEquiv (12 * s) P.R).symm r
    let code := (List.finRange (12 * s)).foldl
      (fun acc j => acc * 2 ^ P.cost + (P.msg (tup j) x).val) 0
    ⟨code % 2 ^ (12 * s * P.cost), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  dec := fun r m y =>
    let tup := (finFunEquiv (12 * s) P.R).symm r
    let digits : Fin (12 * s) → Fin (2 ^ P.cost) := fun j =>
      let powRest := (2 ^ P.cost) ^ (12 * s - 1 - j.val)
      ⟨(m.val / powRest) % 2 ^ P.cost, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    median12s s hs fun j => P.dec (tup j) (digits j) y

/-- Exact evaluation of `amplifyOneWayAlice P s hs`: computes `median12s` of the `12 * s` runs. -/
theorem amplifyOneWayAlice_eval {X Y : Type} (P : PubOneWayAliceProto X Y ℝ)
    (s : Nat) (hs : 1 ≤ s) (r : Fin (P.R ^ (12 * s))) (x : X) (y : Y) :
    (amplifyOneWayAlice P s hs).eval r x y =
      median12s s hs fun j => P.eval ((finFunEquiv (12 * s) P.R).symm r j) x y := by
  unfold PubOneWayAliceProto.eval amplifyOneWayAlice
  dsimp only
  set tup := (finFunEquiv (12 * s) P.R).symm r
  have hB : 0 < 2 ^ P.cost := Nat.pow_pos (by decide)
  have hpack := foldl_pack_lt_and_extract hB (12 * s) (fun j => (P.msg (tup j) x).val)
    (fun j => (P.msg (tup j) x).isLt)
  have hpow : (2 ^ P.cost) ^ (12 * s) = 2 ^ (12 * s * P.cost) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  have hmod : ((List.finRange (12 * s)).foldl (fun acc j => acc * 2 ^ P.cost +
      (P.msg (tup j) x).val) 0) % 2 ^ (12 * s * P.cost) =
      (List.finRange (12 * s)).foldl (fun acc j => acc * 2 ^ P.cost + (P.msg (tup j) x).val) 0 :=
    Nat.mod_eq_of_lt (hpow ▸ hpack.1)
  congr 1
  funext j
  have hex : (⟨(((List.finRange (12 * s)).foldl (fun acc j => acc * 2 ^ P.cost +
      (P.msg (tup j) x).val) 0) % 2 ^ (12 * s * P.cost)) / (2 ^ P.cost) ^ (12 * s - 1 - j.val) %
      2 ^ P.cost, Nat.mod_lt _ hB⟩ : Fin (2 ^ P.cost)) = P.msg (tup j) x := by
    apply Fin.ext
    rw [hmod]
    exact hpack.2 j
  rw [hex]

/-- Exponential error bound for `amplifyOneWayAlice`: `≤ 2^(-s)` error at `12 * s * P.cost` bits. -/
theorem amplifyOneWayAlice_err {X Y : Type} (P : PubOneWayAliceProto X Y ℝ) (f : X → Y → ℝ)
    {τ : ℝ}
    (herr : ∀ x y, 3 * countFin (fun r => decide (τ < |P.eval r x y - f x y|)) ≤ P.R)
    (s : Nat) (hs : 1 ≤ s) (x : X) (y : Y) :
    2 ^ s * countFin (fun r => decide (τ < |(amplifyOneWayAlice P s hs).eval r x y - f x y|)) ≤
      (amplifyOneWayAlice P s hs).R :=
  median12s_amp_count_le (fun r => P.eval r x y) (f x y) τ (herr x y) s hs _
    (fun r => amplifyOneWayAlice_eval P s hs r x y)

/-- Swap players on a `PubOneWayBobProto` to get a `PubOneWayAliceProto`. -/
def PubOneWayBobProto.swap {X Y α : Type} (P : PubOneWayBobProto X Y α) :
    PubOneWayAliceProto Y X α where
  R := P.R
  hR := P.hR
  cost := P.cost
  msg := P.msg
  dec := P.dec

/-- Amplify a `PubOneWayBobProto` by `12 * s` (`Bob` sends `12 * s * P.cost` bits, `Alice` decodes). -/
noncomputable def amplifyOneWayBob {X Y : Type} (P : PubOneWayBobProto X Y ℝ)
    (s : Nat) (hs : 1 ≤ s) : PubOneWayBobProto X Y ℝ :=
  let Pswap := amplifyOneWayAlice P.swap s hs
  { R := Pswap.R
    hR := Pswap.hR
    cost := Pswap.cost
    msg := Pswap.msg
    dec := Pswap.dec }

/-- Exponential error bound for `amplifyOneWayBob`: `≤ 2^(-s)` error at `12 * s * P.cost` bits. -/
theorem amplifyOneWayBob_err {X Y : Type} (P : PubOneWayBobProto X Y ℝ) (f : X → Y → ℝ)
    {τ : ℝ}
    (herr : ∀ x y, 3 * countFin (fun r => decide (τ < |P.eval r x y - f x y|)) ≤ P.R)
    (s : Nat) (hs : 1 ≤ s) (x : X) (y : Y) :
    2 ^ s * countFin (fun r => decide (τ < |(amplifyOneWayBob P s hs).eval r x y - f x y|)) ≤
      (amplifyOneWayBob P s hs).R := by
  have herr' : ∀ y x, 3 * countFin (fun r => decide (τ < |P.swap.eval r y x - f x y|)) ≤ P.swap.R :=
    fun y x => herr x y
  exact amplifyOneWayAlice_err P.swap (fun y x => f x y) herr' s hs y x

private theorem amp_count_expect_le {R s : Nat} (hR : 0 < R) [Nonempty (Fin R)]
    {bad : Fin R → Bool} {den : ℝ}
    (hden_pos : 0 < den) (hamp : 2 ^ s * countFin bad ≤ R) (hs_pow : den ≤ (2 : ℝ) ^ s) :
    (unifTypeDist (Fin R)).expect (fun r => if bad r = true then (1 : ℝ) else 0) ≤ 1 / den := by
  rw [unifTypeDist_expect, Fintype.card_fin]
  have hcnt : (∑ r : Fin R, if bad r = true then (1 : ℝ) else 0) = (countFin bad : ℝ) := by
    unfold countFin
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcnt]
  have hamp_r : (2 : ℝ) ^ s * (countFin bad : ℝ) ≤ (R : ℝ) := by exact_mod_cast hamp
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [div_le_div_iff₀ hR_pos hden_pos]
  calc (countFin bad : ℝ) * den ≤ (countFin bad : ℝ) * (2 : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left hs_pow (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ s * (countFin bad : ℝ) := mul_comm _ _
    _ ≤ (R : ℝ) := hamp_r
    _ = 1 * (R : ℝ) := (one_mul _).symm

private theorem iid_quant_cheb_le_40 {Z : Type} [Fintype Z] [Nonempty Z]
    (μ : FinDist Z) (g : Z → ℝ) (hg : ∀ z, |g z| ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) {k_inner M : Nat} (hk_pos : 1 ≤ k_inner) (hM_pos : 0 < M)
    [Nonempty (Fin M)] (hk_ge : 16000 / ε ^ 2 ≤ (k_inner : ℝ)) :
    let μM := (unifFinDist M hM_pos).map (quantizeFinDist μ M hM_pos)
    (unifTypeDist (Fin k_inner → Fin M)).prob (fun u =>
      decide (ε / 16 ≤ |(∑ r : Fin k_inner, g (quantizeFinDist μ M hM_pos (u r))) / (k_inner : ℝ) -
        μM.expect g|)) ≤ 1 / 40 := by
  intro μM
  unfold FinDist.prob
  rw [unifTypeDist_fun_expect, finDistIid_congr_expect (unifTypeDist_fin_expect hM_pos) k_inner]
  rw [← finDistIid_map_expect (quantizeFinDist μ M hM_pos) k_inner (unifFinDist M hM_pos)
    (fun zs => if decide (ε / 16 ≤ |(∑ r : Fin k_inner, g (zs r)) / (k_inner : ℝ) -
      μM.expect g|) = true then (1 : ℝ) else 0)]
  have hch := finDist_chebyshev (finDistIid k_inner μM)
    (fun zs => (∑ r : Fin k_inner, g (zs r)) / (k_inner : ℝ)) (by linarith : 0 < ε / 16)
  have hmn : (finDistIid k_inner μM).expect (fun zs => (∑ r : Fin k_inner, g (zs r)) /
      (k_inner : ℝ)) = μM.expect g := by
    have h1 := iid_sample_mean_expect μM (FinDist.pure ()) (fun z _ => g z) hk_pos
    rw [FinDist.expect_prod] at h1
    dsimp only at h1
    simp_rw [(finDistIid k_inner (FinDist.pure ())).expect_const, FinDist.expect_prod,
      FinDist.expect_pure] at h1
    exact h1
  have hvr : finVariance (finDistIid k_inner μM) (fun zs => (∑ r : Fin k_inner, g (zs r)) /
      (k_inner : ℝ)) ≤ 1 / (k_inner : ℝ) := by
    have hv := iid_sample_mean_variance_le μM (FinDist.pure ()) (fun z _ => g z)
      (fun z _ => hg z) hk_pos
    unfold finVariance at hv ⊢
    rw [FinDist.expect_prod, FinDist.expect_prod] at hv
    dsimp only at hv
    simp_rw [(finDistIid k_inner (FinDist.pure ())).expect_const] at hv
    exact hv
  rw [hmn] at hch
  have hle40 : finVariance (finDistIid k_inner μM) (fun zs => (∑ r : Fin k_inner, g (zs r)) /
      (k_inner : ℝ)) / (ε / 16) ^ 2 ≤ 1 / 40 := by
    have hk_r : (0 : ℝ) < (k_inner : ℝ) := Nat.cast_pos.mpr hk_pos
    have hε2 : 0 < (ε / 16) ^ 2 := by positivity
    calc _ ≤ (1 / (k_inner : ℝ)) / (ε / 16) ^ 2 := div_le_div_of_nonneg_right hvr hε2.le
      _ = 256 / ((k_inner : ℝ) * ε ^ 2) := by field_simp [ne_of_gt hk_r, ne_of_gt hε0]; ring
      _ ≤ 256 / 16000 := by
          have hmul : 16000 ≤ (k_inner : ℝ) * ε ^ 2 :=
            (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp hk_ge
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmul
      _ ≤ 1 / 40 := by norm_num
  exact le_trans hch hle40

/-- Two-party deterministic protocol where players run `tree` (`cost` bits) and Bob outputs
`out (tree.eval x y) y : α` using his private input `y` and the shared transcript leaf. -/
structure BobOutDetProto (X Y Leaf α : Type) where
  -- Interactive deterministic protocol generating the shared transcript leaf.
  tree : DetCommProtocol X Y Leaf
  -- Bob's local output function at each leaf.
  out : Leaf → Y → α

/-- Evaluate a `BobOutDetProto` on inputs `(x, y)`. -/
def BobOutDetProto.eval {X Y Leaf α : Type} (P : BobOutDetProto X Y Leaf α)
    (x : X) (y : Y) : α :=
  P.out (P.tree.eval x y) y

/-- Communication cost of a `BobOutDetProto`. -/
def BobOutDetProto.ccCost {X Y Leaf α : Type} (P : BobOutDetProto X Y Leaf α) : Nat :=
  P.tree.ccCost

/-- Compile a `BobOutDetProto X Y Leaf ℝ` into a `DetCommProtocol X Y ℝ` by having Bob announce
his clamped output rounded to `b` bits (`total cost ≤ P.ccCost + b`). -/
noncomputable def BobOutDetProto.toDetCommRounded {X Y Leaf : Type}
    (P : BobOutDetProto X Y Leaf ℝ) (b : Nat) : DetCommProtocol X Y ℝ :=
  detBind P.tree fun lf =>
    encodeFinBitsBob (fun y => roundUnitIdx b (P.out lf y)) b fun m =>
      .leaf (decodeUnitIdx b (m % 2 ^ b))

/-- Communication cost of `BobOutDetProto.toDetCommRounded` is at most `P.ccCost + b`. -/
theorem BobOutDetProto.toDetCommRounded_ccCost_le {X Y Leaf : Type}
    (P : BobOutDetProto X Y Leaf ℝ) (b : Nat) :
    (P.toDetCommRounded b).ccCost ≤ P.ccCost + b := by
  unfold BobOutDetProto.toDetCommRounded BobOutDetProto.ccCost
  refine detBind_ccCost_le P.tree _ fun lf => ?_
  have h0 : ∀ m : Nat,
      (DetCommProtocol.leaf (decodeUnitIdx b (m % 2 ^ b)) : DetCommProtocol X Y ℝ).ccCost ≤ 0 :=
    fun _ => Nat.le_refl 0
  simpa using encodeFinBitsBob_ccCost_le (fun y => roundUnitIdx b (P.out lf y)) b
    (fun m => .leaf (decodeUnitIdx b (m % 2 ^ b))) 0 h0

/-- Evaluation error of `BobOutDetProto.toDetCommRounded` relative to `clampUnit (P.eval x y)` is
at most `ε / 80` for `b = Nat.clog 2 (Nat.ceil (80 / ε))`. -/
theorem BobOutDetProto.toDetCommRounded_eval_err {X Y Leaf : Type}
    (P : BobOutDetProto X Y Leaf ℝ) {ε : ℝ} (hε : 0 < ε) (x : X) (y : Y) :
    let b := Nat.clog 2 (Nat.ceil (80 / ε))
    |(P.toDetCommRounded b).eval x y - clampUnit (P.eval x y)| ≤ ε / 80 := by
  intro b
  unfold BobOutDetProto.toDetCommRounded BobOutDetProto.eval
  rw [detBind_eval]
  have hlt : roundUnitIdx b (P.out (P.tree.eval x y) y) < 2 ^ b := roundUnitIdx_lt b _
  rw [encodeFinBitsBob_eval _ b _ x y hlt, DetCommProtocol.eval, Nat.mod_eq_of_lt hlt]
  exact roundUnit_err hε _

-- Decode a packed Bob one-way message bitstring against input `a`.
private noncomputable def lemma25BobDecB {X Y : Type} (PBa : PubOneWayBobProto X Y ℝ)
    (rB : Fin PBa.R) (mB : Nat) (a : X) : ℝ :=
  PBa.dec rB ⟨mB % 2 ^ PBa.cost, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ a

-- Decode a packed Alice one-way message bitstring against input `b`.
private noncomputable def lemma25BobDecA {X Y : Type} (PAa : PubOneWayAliceProto X Y ℝ)
    (rA : Fin PAa.R) (mA : Nat) (b : Y) : ℝ :=
  PAa.dec rA ⟨mA % 2 ^ PAa.cost, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ b

-- Standalone Lemma 2.5 deterministic protocol parameterized over opaque `PAa` and `PBa`.
private noncomputable def lemma25BobProto {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (PAa : PubOneWayAliceProto X Y ℝ) (PBa : PubOneWayBobProto X Y ℝ)
    (p : FinDist X) (q : FinDist Y) (k_inner M : Nat) (hM_pos : 0 < M) (b_scalar : Nat)
    (u v : Fin k_inner → Fin M) (rA : Fin PAa.R) (rB : Fin PBa.R) :
    BobOutDetProto X Y (Nat × Nat) ℝ where
  tree := encodeFinBitsBob (fun y => (PBa.msg rB y).val) PBa.cost fun mB =>
    encodeFinBits (fun _ =>
        let aEst := (∑ r : Fin k_inner,
          lemma25BobDecB PBa rB mB (quantizeFinDist p M hM_pos (u r))) / (k_inner : ℝ)
        roundUnitIdx b_scalar aEst)
      b_scalar fun mA =>
        encodeFinBits (fun x => (PAa.msg rA x).val) PAa.cost fun mPA =>
          .leaf (mA, mPA)
  out := fun lf y =>
    let sA := decodeUnitIdx b_scalar (lf.1 % 2 ^ b_scalar)
    let bEst := (∑ r : Fin k_inner,
      lemma25BobDecA PAa rA lf.2 (quantizeFinDist q M hM_pos (v r))) / (k_inner : ℝ)
    let fEst := lemma25BobDecA PAa rA lf.2 y
    sA + bEst - fEst

private theorem lemma25BobProto_ccCost_le {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (PAa : PubOneWayAliceProto X Y ℝ) (PBa : PubOneWayBobProto X Y ℝ)
    (p : FinDist X) (q : FinDist Y) (k_inner M : Nat) (hM_pos : 0 < M) (b_scalar : Nat)
    (u v : Fin k_inner → Fin M) (rA : Fin PAa.R) (rB : Fin PBa.R) :
    (lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB).ccCost ≤
      PBa.cost + b_scalar + PAa.cost := by
  unfold BobOutDetProto.ccCost lemma25BobProto
  dsimp only
  rw [Nat.add_assoc]
  refine encodeFinBitsBob_ccCost_le _ PBa.cost _ (b_scalar + PAa.cost) fun _ => ?_
  refine encodeFinBits_ccCost_le _ b_scalar _ PAa.cost fun _ => ?_
  exact encodeFinBits_ccCost_le _ PAa.cost _ 0 fun _ => Nat.le_refl 0

private theorem lemma25BobProto_eval {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (PAa : PubOneWayAliceProto X Y ℝ) (PBa : PubOneWayBobProto X Y ℝ)
    (p : FinDist X) (q : FinDist Y) (k_inner M : Nat) (hM_pos : 0 < M) (b_scalar : Nat)
    (u v : Fin k_inner → Fin M) (rA : Fin PAa.R) (rB : Fin PBa.R) (x : X) (y : Y) :
    (lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB).eval x y =
      decodeUnitIdx b_scalar (roundUnitIdx b_scalar
        ((∑ r : Fin k_inner, PBa.eval rB (quantizeFinDist p M hM_pos (u r)) y) /
          (k_inner : ℝ))) +
      (∑ r : Fin k_inner, PAa.eval rA x (quantizeFinDist q M hM_pos (v r))) / (k_inner : ℝ) -
      PAa.eval rA x y := by
  unfold BobOutDetProto.eval lemma25BobProto
  dsimp only
  have hmB : (PBa.msg rB y).val < 2 ^ PBa.cost := (PBa.msg rB y).isLt
  rw [encodeFinBitsBob_eval _ PBa.cost _ x y hmB]
  have hmA : roundUnitIdx b_scalar
      ((∑ r : Fin k_inner, lemma25BobDecB PBa rB (PBa.msg rB y).val
        (quantizeFinDist p M hM_pos (u r))) / (k_inner : ℝ)) < 2 ^ b_scalar :=
    roundUnitIdx_lt b_scalar _
  rw [encodeFinBits_eval _ b_scalar _ x y hmA]
  have hmPA : (PAa.msg rA x).val < 2 ^ PAa.cost := (PAa.msg rA x).isLt
  rw [encodeFinBits_eval _ PAa.cost _ x y hmPA, DetCommProtocol.eval]
  dsimp only
  have hdecB : ∀ a, lemma25BobDecB PBa rB (PBa.msg rB y).val a = PBa.eval rB a y := fun a => by
    unfold lemma25BobDecB PubOneWayBobProto.eval
    simp [Nat.mod_eq_of_lt hmB]
  have hdecA : ∀ b, lemma25BobDecA PAa rA (PAa.msg rA x).val b = PAa.eval rA x b := fun b => by
    unfold lemma25BobDecA PubOneWayAliceProto.eval
    simp [Nat.mod_eq_of_lt hmPA]
  simp_rw [Nat.mod_eq_of_lt hmA, hdecB, hdecA]

private theorem expect_ite_le_one {α : Type} (D : FinDist α) (p : α → Bool) :
    D.expect (fun a => if p a = true then (1 : ℝ) else 0) ≤ 1 := by
  calc D.expect (fun a => if p a = true then (1 : ℝ) else 0)
      ≤ D.expect (fun _ => 1) := D.expect_le_expect fun _ _ => by split_ifs <;> norm_num
    _ = 1 := D.expect_const 1

private theorem lemma25_bob_prob_le {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {ε : ℝ} (hε0 : 0 < ε)
    (PAa : PubOneWayAliceProto X Y ℝ) (PBa : PubOneWayBobProto X Y ℝ)
    (p : FinDist X) (q : FinDist Y)
    {k_inner M b_scalar : Nat} (hk_pos : 1 ≤ k_inner) (hM_pos : 0 < M)
    [Nonempty (Fin M)] [Nonempty (Fin PAa.R)] [Nonempty (Fin PBa.R)]
    (hround_b : ∀ u : ℝ, |decodeUnitIdx b_scalar (roundUnitIdx b_scalar u) - clampUnit u| ≤ ε / 80)
    (hk_ge : 16000 / ε ^ 2 ≤ (k_inner : ℝ))
    (hM_ge : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε ≤ (M : ℝ))
    (hPAa : ∀ x y, (unifTypeDist (Fin PAa.R)).expect
        (fun r => if decide (ε / 16 < |PAa.eval r x y - f x y|) = true then (1 : ℝ) else 0) ≤
      1 / (40 * (2 * (k_inner : ℝ) + 1)))
    (hPBa : ∀ x y, (unifTypeDist (Fin PBa.R)).expect
        (fun r => if decide (ε / 16 < |PBa.eval r x y - f x y|) = true then (1 : ℝ) else 0) ≤
      1 / (40 * (2 * (k_inner : ℝ) + 1)))
    (τ : ℝ) (hτ : 28 / 80 * ε ≤ τ) (x : X) (y : Y) :
    ((unifTypeDist ((Fin k_inner → Fin M) × (Fin k_inner → Fin M) × Fin PAa.R × Fin PBa.R)).map
      fun ⟨u, v, rA, rB⟩ => lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB).prob
      (fun π => decide (τ < |π.eval x y - efronSteinDebias p q f x y|)) ≤ 1 / 10 := by
  let pM := (unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos)
  let qM := (unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)
  have hqA : |pM.expect (fun a => f a y) - p.expect (fun a => f a y)| ≤ ε / 80 := by
    have hq := quantizeFinDist_expect_err p hM_pos (fun a => f a y) (fun a => hf a y)
    have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hmul : 2 * (Fintype.card X : ℝ) ≤ (ε / 80) * (M : ℝ) := by
      have h1 : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) ≤ (M : ℝ) * ε :=
        (div_le_iff₀ hε0).mp hM_ge
      have hY_nn : (0 : ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
      linarith
    exact le_trans hq ((div_le_iff₀ hM_r).mpr hmul)
  have hqB : |qM.expect (fun b => f x b) - q.expect (fun b => f x b)| ≤ ε / 80 := by
    have hq := quantizeFinDist_expect_err q hM_pos (fun b => f x b) (fun b => hf x b)
    have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hmul : 2 * (Fintype.card Y : ℝ) ≤ (ε / 80) * (M : ℝ) := by
      have h1 : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) ≤ (M : ℝ) * ε :=
        (div_le_iff₀ hε0).mp hM_ge
      have hX_nn : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
      linarith
    exact le_trans hq ((div_le_iff₀ hM_r).mpr hmul)
  unfold FinDist.prob
  rw [FinDist.expect_map, ← unifTypeDist_prod_expect, FinDist.expect_prod]
  simp_rw [← unifTypeDist_prod_expect, FinDist.expect_prod]
  simp_rw [← unifTypeDist_prod_expect, FinDist.expect_prod]
  have hr_le1 : ∀ (u v : Fin k_inner → Fin M),
      (unifTypeDist (Fin PAa.R)).expect (fun rA =>
        (unifTypeDist (Fin PBa.R)).expect fun rB =>
          if decide (τ < |(lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB).eval x y -
              efronSteinDebias p q f x y|) = true then (1 : ℝ) else 0) ≤ 1 := by
    intro u v
    calc (unifTypeDist (Fin PAa.R)).expect (fun rA =>
          (unifTypeDist (Fin PBa.R)).expect fun rB =>
            if decide (τ < |(lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB).eval x y -
                efronSteinDebias p q f x y|) = true then (1 : ℝ) else 0)
        ≤ (unifTypeDist (Fin PAa.R)).expect (fun _ => 1) :=
          (unifTypeDist (Fin PAa.R)).expect_le_expect fun rA _ =>
            expect_ite_le_one (unifTypeDist (Fin PBa.R)) _
      _ = 1 := (unifTypeDist (Fin PAa.R)).expect_const 1
  have hr_bd : ∀ (u v : Fin k_inner → Fin M),
      (unifTypeDist (Fin PAa.R)).expect (fun rA =>
        (unifTypeDist (Fin PBa.R)).expect fun rB =>
          if decide (τ < |(lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB).eval x y -
              efronSteinDebias p q f x y|) = true then 1 else 0) ≤
      (if ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u r)) y) /
          (k_inner : ℝ) - pM.expect (fun a => f a y)| then 1 else 0) +
      (if ε / 16 ≤ |(∑ r : Fin k_inner, f x (quantizeFinDist q M hM_pos (v r))) /
          (k_inner : ℝ) - qM.expect (fun b => f x b)| then 1 else 0) +
      ((2 * (k_inner : ℝ) + 1) / (40 * (2 * (k_inner : ℝ) + 1))) := by
    intro u v
    let as := fun r => quantizeFinDist p M hM_pos (u r)
    let bs := fun r => quantizeFinDist q M hM_pos (v r)
    by_cases hu : ε / 16 ≤ |(∑ r : Fin k_inner, f (as r) y) / (k_inner : ℝ) -
        pM.expect (fun a => f a y)|
    · have hu' : ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u r)) y) /
          (k_inner : ℝ) - pM.expect (fun a => f a y)| := hu
      simp only [hu', ↓reduceIte]
      have hpos2 : (0 : ℝ) ≤ (if ε / 16 ≤ |(∑ r : Fin k_inner, f x (bs r)) /
          (k_inner : ℝ) - qM.expect (fun b => f x b)| then (1 : ℝ) else 0) +
          (2 * (k_inner : ℝ) + 1) / (40 * (2 * (k_inner : ℝ) + 1)) := by
        split_ifs <;> positivity
      linarith [hr_le1 u v]
    · by_cases hv : ε / 16 ≤ |(∑ r : Fin k_inner, f x (bs r)) / (k_inner : ℝ) -
          qM.expect (fun b => f x b)|
      · have hu' : ¬ ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u r)) y) /
            (k_inner : ℝ) - pM.expect (fun a => f a y)| := hu
        have hv' : ε / 16 ≤ |(∑ r : Fin k_inner, f x (quantizeFinDist q M hM_pos (v r))) /
            (k_inner : ℝ) - qM.expect (fun b => f x b)| := hv
        simp only [hu', hv', ↓reduceIte]
        have hpos2 : (0 : ℝ) ≤ (2 * (k_inner : ℝ) + 1) / (40 * (2 * (k_inner : ℝ) + 1)) := by
          positivity
        linarith [hr_le1 u v]
      · have hu' : ¬ ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u r)) y) /
            (k_inner : ℝ) - pM.expect (fun a => f a y)| := hu
        have hv' : ¬ ε / 16 ≤ |(∑ r : Fin k_inner, f x (quantizeFinDist q M hM_pos (v r))) /
            (k_inner : ℝ) - qM.expect (fun b => f x b)| := hv
        simp only [hu', hv', ↓reduceIte, zero_add]
        push Not at hu hv
        have himp : ∀ (rA : Fin PAa.R) (rB : Fin PBa.R),
            decide (τ < |(lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB).eval x y -
              efronSteinDebias p q f x y|) = true →
            ((if decide (ε / 16 < |PAa.eval rA x y - f x y|) = true then (1 : ℝ) else 0) +
             ∑ r : Fin k_inner, if decide (ε / 16 < |PAa.eval rA x (bs r) - f x (bs r)|) = true
               then (1 : ℝ) else 0) +
            (∑ r : Fin k_inner, if decide (ε / 16 < |PBa.eval rB (as r) y - f (as r) y|) = true
               then (1 : ℝ) else 0) ≥ 1 := by
          intro rA rB hgt
          by_contra hlt
          push Not at hlt
          have h00 : (0 : ℝ) ≤ if decide (ε / 16 < |PAa.eval rA x y - f x y|) = true
              then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have h01 : (0 : ℝ) ≤ ∑ r : Fin k_inner, if decide (ε / 16 < |PAa.eval rA x (bs r) -
              f x (bs r)|) = true then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have h02 : (0 : ℝ) ≤ ∑ r : Fin k_inner, if decide (ε / 16 < |PBa.eval rB (as r) y -
              f (as r) y|) = true then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hd_f : |PAa.eval rA x y - f x y| ≤ ε / 16 := by
            by_contra h1; push Not at h1
            have hge : 1 ≤ ((if decide (ε / 16 < |PAa.eval rA x y - f x y|) = true then (1 : ℝ) else 0) +
                ∑ r : Fin k_inner, if decide (ε / 16 < |PAa.eval rA x (bs r) - f x (bs r)|) = true
                  then (1 : ℝ) else 0) +
                (∑ r : Fin k_inner, if decide (ε / 16 < |PBa.eval rB (as r) y - f (as r) y|) = true
                  then (1 : ℝ) else 0) := by simp [h1]; linarith
            linarith
          have hd_b : ∀ r : Fin k_inner, |PAa.eval rA x (bs r) - f x (bs r)| ≤ ε / 16 := by
            intro r; by_contra h1; push Not at h1
            have hs1 : (1 : ℝ) ≤ ∑ r' : Fin k_inner, if decide (ε / 16 < |PAa.eval rA x (bs r') -
                f x (bs r')|) = true then 1 else 0 := by
              have hnon : ∀ r' ∈ (Finset.univ : Finset (Fin k_inner)),
                  0 ≤ (if decide (ε / 16 < |PAa.eval rA x (bs r') - f x (bs r')|) = true
                    then (1 : ℝ) else 0) := fun _ _ => by split_ifs <;> norm_num
              simpa [h1] using Finset.single_le_sum hnon (Finset.mem_univ r)
            linarith
          have hd_a : ∀ r : Fin k_inner, |PBa.eval rB (as r) y - f (as r) y| ≤ ε / 16 := by
            intro r; by_contra h1; push Not at h1
            have hs2 : (1 : ℝ) ≤ ∑ r' : Fin k_inner, if decide (ε / 16 < |PBa.eval rB (as r') y -
                f (as r') y|) = true then 1 else 0 := by
              have hnon : ∀ r' ∈ (Finset.univ : Finset (Fin k_inner)),
                  0 ≤ (if decide (ε / 16 < |PBa.eval rB (as r') y - f (as r') y|) = true
                    then (1 : ℝ) else 0) := fun _ _ => by split_ifs <;> norm_num
              simpa [h1] using Finset.single_le_sum hnon (Finset.mem_univ r)
            linarith
          have hk_r : (0 : ℝ) < (k_inner : ℝ) := Nat.cast_pos.mpr hk_pos
          have hk_abs : |(k_inner : ℝ)| = (k_inner : ℝ) := abs_of_pos hk_r
          have ha_avg : |(∑ r : Fin k_inner, PBa.eval rB (as r) y) / (k_inner : ℝ) -
              (∑ r : Fin k_inner, f (as r) y) / (k_inner : ℝ)| ≤ ε / 16 := by
            rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, hk_abs, div_le_iff₀ hk_r]
            calc _ ≤ ∑ r : Fin k_inner, |PBa.eval rB (as r) y - f (as r) y| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _r : Fin k_inner, (ε / 16) := Finset.sum_le_sum fun r _ => hd_a r
              _ = (ε / 16) * (k_inner : ℝ) := by simp [mul_comm]
          have hb_avg : |(∑ r : Fin k_inner, PAa.eval rA x (bs r)) / (k_inner : ℝ) -
              (∑ r : Fin k_inner, f x (bs r)) / (k_inner : ℝ)| ≤ ε / 16 := by
            rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, hk_abs, div_le_iff₀ hk_r]
            calc _ ≤ ∑ r : Fin k_inner, |PAa.eval rA x (bs r) - f x (bs r)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _r : Fin k_inner, (ε / 16) := Finset.sum_le_sum fun r _ => hd_b r
              _ = (ε / 16) * (k_inner : ℝ) := by simp [mul_comm]
          have ha_clamp : |clampUnit ((∑ r : Fin k_inner, PBa.eval rB (as r) y) / (k_inner : ℝ)) -
              p.expect (fun a => f a y)| ≤
              |(∑ r : Fin k_inner, PBa.eval rB (as r) y) / (k_inner : ℝ) -
                p.expect (fun a => f a y)| :=
            abs_clampUnit_sub_le (abs_finDist_expect_le p (fun a => f a y) fun a => hf a y) _
          have hround := hround_b ((∑ r : Fin k_inner, PBa.eval rB (as r) y) / (k_inner : ℝ))
          have htot_lt : |(lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB).eval x y -
              efronSteinDebias p q f x y| ≤ 28 / 80 * ε := by
            rw [lemma25BobProto_eval PAa PBa p q k_inner M hM_pos b_scalar u v rA rB x y]
            unfold efronSteinDebias
            have h_a1 : |decodeUnitIdx b_scalar (roundUnitIdx b_scalar
                ((∑ r : Fin k_inner, PBa.eval rB (as r) y) / (k_inner : ℝ))) -
                p.expect (fun a => f a y)| ≤ ε / 80 + ε / 16 + ε / 16 + ε / 80 := by
              have t1 := abs_sub_le
                (decodeUnitIdx b_scalar (roundUnitIdx b_scalar
                  ((∑ r : Fin k_inner, PBa.eval rB (as r) y) / (k_inner : ℝ))))
                (clampUnit ((∑ r : Fin k_inner, PBa.eval rB (as r) y) / (k_inner : ℝ)))
                (p.expect fun a => f a y)
              have t2 := abs_sub_le ((∑ r : Fin k_inner, PBa.eval rB (as r) y) / (k_inner : ℝ))
                ((∑ r : Fin k_inner, f (as r) y) / (k_inner : ℝ)) (pM.expect fun a => f a y)
              have t3 := abs_sub_le ((∑ r : Fin k_inner, PBa.eval rB (as r) y) / (k_inner : ℝ))
                (pM.expect fun a => f a y) (p.expect fun a => f a y)
              linarith
            have h_b1 : |(∑ r : Fin k_inner, PAa.eval rA x (bs r)) / (k_inner : ℝ) -
                q.expect (fun b => f x b)| ≤ ε / 16 + ε / 16 + ε / 80 := by
              have t1 := abs_sub_le ((∑ r : Fin k_inner, PAa.eval rA x (bs r)) / (k_inner : ℝ))
                ((∑ r : Fin k_inner, f x (bs r)) / (k_inner : ℝ)) (qM.expect fun b => f x b)
              have t2 := abs_sub_le ((∑ r : Fin k_inner, PAa.eval rA x (bs r)) / (k_inner : ℝ))
                (qM.expect fun b => f x b) (q.expect fun b => f x b)
              linarith
            set dA := decodeUnitIdx b_scalar (roundUnitIdx b_scalar
              ((∑ r : Fin k_inner, PBa.eval rB (as r) y) / (k_inner : ℝ))) - p.expect (fun a => f a y)
            set dB := (∑ r : Fin k_inner, PAa.eval rA x (bs r)) / (k_inner : ℝ) -
              q.expect (fun b => f x b)
            set dF := PAa.eval rA x y - f x y
            have heq_diff : (decodeUnitIdx b_scalar (roundUnitIdx b_scalar
                ((∑ r : Fin k_inner, PBa.eval rB (as r) y) / (k_inner : ℝ))) +
                (∑ r : Fin k_inner, PAa.eval rA x (bs r)) / (k_inner : ℝ) - PAa.eval rA x y) -
                (p.expect (fun a => f a y) + q.expect (fun b => f x b) - f x y) =
                (dA + dB) - dF := by dsimp only [dA, dB, dF]; ring
            rw [heq_diff]
            have t4 : |(dA + dB) - dF| ≤ |dA + dB| + |dF| := abs_sub (dA + dB) dF
            have t5 : |dA + dB| ≤ |dA| + |dB| := abs_add_le dA dB
            linarith
          have := of_decide_eq_true hgt
          linarith
        have hprob_sum : (unifTypeDist (Fin PAa.R)).expect (fun rA =>
            (unifTypeDist (Fin PBa.R)).expect fun rB =>
              if decide (τ < |(lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB).eval x y -
                  efronSteinDebias p q f x y|) = true then (1 : ℝ) else 0) ≤
            (unifTypeDist (Fin PAa.R)).expect (fun rA =>
              (if decide (ε / 16 < |PAa.eval rA x y - f x y|) = true then (1 : ℝ) else 0) +
              ∑ r : Fin k_inner, if decide (ε / 16 < |PAa.eval rA x (bs r) - f x (bs r)|) = true
                then (1 : ℝ) else 0) +
            (unifTypeDist (Fin PBa.R)).expect (fun rB =>
              ∑ r : Fin k_inner, if decide (ε / 16 < |PBa.eval rB (as r) y - f (as r) y|) = true
                then (1 : ℝ) else 0) := by
          have h1 : (unifTypeDist (Fin PAa.R)).expect (fun rA =>
              (if decide (ε / 16 < |PAa.eval rA x y - f x y|) = true then (1 : ℝ) else 0) +
              ∑ r : Fin k_inner, if decide (ε / 16 < |PAa.eval rA x (bs r) - f x (bs r)|) = true
                then (1 : ℝ) else 0) =
              (unifTypeDist (Fin PAa.R)).expect (fun rA =>
                (unifTypeDist (Fin PBa.R)).expect fun _ =>
                  (if decide (ε / 16 < |PAa.eval rA x y - f x y|) = true then (1 : ℝ) else 0) +
                  ∑ r : Fin k_inner, if decide (ε / 16 < |PAa.eval rA x (bs r) - f x (bs r)|) = true
                    then (1 : ℝ) else 0) :=
            (unifTypeDist (Fin PAa.R)).expect_congr fun _ _ =>
              ((unifTypeDist (Fin PBa.R)).expect_const _).symm
          have h2 : (unifTypeDist (Fin PBa.R)).expect (fun rB =>
              ∑ r : Fin k_inner, if decide (ε / 16 < |PBa.eval rB (as r) y - f (as r) y|) = true
                then (1 : ℝ) else 0) =
              (unifTypeDist (Fin PAa.R)).expect (fun _ =>
                (unifTypeDist (Fin PBa.R)).expect fun rB =>
                  ∑ r : Fin k_inner, if decide (ε / 16 < |PBa.eval rB (as r) y - f (as r) y|) = true
                    then (1 : ℝ) else 0) :=
            ((unifTypeDist (Fin PAa.R)).expect_const _).symm
          rw [h1, h2, ← finDist_expect_add]
          refine (unifTypeDist (Fin PAa.R)).expect_le_expect fun rA _ => ?_
          rw [← finDist_expect_add]
          refine (unifTypeDist (Fin PBa.R)).expect_le_expect fun rB _ => ?_
          by_cases hd : decide (τ < |(lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar
              u v rA.2 rB.2).eval x y - efronSteinDebias p q f x y|) = true
          · simp only [hd, ↓reduceIte]
            exact himp rA.2 rB.2 hd
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            have hnn1 : (0 : ℝ) ≤ if decide (ε / 16 < |PAa.eval rA.2 x y - f x y|) = true
                then 1 else 0 := by split_ifs <;> norm_num
            have hnn2 : (0 : ℝ) ≤ ∑ r : Fin k_inner, if decide (ε / 16 < |PAa.eval rA.2 x (bs r) -
                f x (bs r)|) = true then 1 else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            have hnn3 : (0 : ℝ) ≤ ∑ r : Fin k_inner, if decide (ε / 16 < |PBa.eval rB.2 (as r) y -
                f (as r) y|) = true then 1 else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            linarith
        rw [finDist_expect_add, FinDist.expect_finset_sum] at hprob_sum
        rw [FinDist.expect_finset_sum] at hprob_sum
        have hb1 := hPAa x y
        have hb2 : ∑ r : Fin k_inner, (unifTypeDist (Fin PAa.R)).expect (fun rA =>
            if decide (ε / 16 < |PAa.eval rA x (bs r) - f x (bs r)|) = true then (1 : ℝ) else 0) ≤
            (k_inner : ℝ) * (1 / (40 * (2 * (k_inner : ℝ) + 1))) := by
          calc _ ≤ ∑ _r : Fin k_inner, 1 / (40 * (2 * (k_inner : ℝ) + 1)) :=
                Finset.sum_le_sum fun r _ => hPAa x (bs r)
            _ = (k_inner : ℝ) * (1 / (40 * (2 * (k_inner : ℝ) + 1))) := by simp
        have hb3 : ∑ r : Fin k_inner, (unifTypeDist (Fin PBa.R)).expect (fun rB =>
            if decide (ε / 16 < |PBa.eval rB (as r) y - f (as r) y|) = true then (1 : ℝ) else 0) ≤
            (k_inner : ℝ) * (1 / (40 * (2 * (k_inner : ℝ) + 1))) := by
          calc _ ≤ ∑ _r : Fin k_inner, 1 / (40 * (2 * (k_inner : ℝ) + 1)) :=
                Finset.sum_le_sum fun r _ => hPBa (as r) y
            _ = (k_inner : ℝ) * (1 / (40 * (2 * (k_inner : ℝ) + 1))) := by simp
        linarith [show 1 / (40 * (2 * (k_inner : ℝ) + 1)) +
            (k_inner : ℝ) * (1 / (40 * (2 * (k_inner : ℝ) + 1))) +
            (k_inner : ℝ) * (1 / (40 * (2 * (k_inner : ℝ) + 1))) =
            (2 * (k_inner : ℝ) + 1) / (40 * (2 * (k_inner : ℝ) + 1)) by ring]
  have hstep_uv : (unifTypeDist (Fin k_inner → Fin M)).expect (fun u =>
      (unifTypeDist (Fin k_inner → Fin M)).expect fun v =>
        (unifTypeDist (Fin PAa.R)).expect fun rA =>
          (unifTypeDist (Fin PBa.R)).expect fun rB =>
            if decide (τ < |(lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB).eval x y -
                efronSteinDebias p q f x y|) = true then (1 : ℝ) else 0) ≤
      (unifTypeDist (Fin k_inner → Fin M)).prob (fun u =>
        decide (ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u r)) y) /
          (k_inner : ℝ) - pM.expect (fun a => f a y)|)) +
      (unifTypeDist (Fin k_inner → Fin M)).prob (fun v =>
        decide (ε / 16 ≤ |(∑ r : Fin k_inner, f x (quantizeFinDist q M hM_pos (v r))) /
          (k_inner : ℝ) - qM.expect (fun b => f x b)|)) +
      (2 * (k_inner : ℝ) + 1) / (40 * (2 * (k_inner : ℝ) + 1)) := by
    have hle : (unifTypeDist (Fin k_inner → Fin M)).expect (fun u =>
        (unifTypeDist (Fin k_inner → Fin M)).expect fun v =>
          (unifTypeDist (Fin PAa.R)).expect fun rA =>
            (unifTypeDist (Fin PBa.R)).expect fun rB =>
              if decide (τ < |(lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB).eval x y -
                  efronSteinDebias p q f x y|) = true then (1 : ℝ) else 0) ≤
        (unifTypeDist (Fin k_inner → Fin M)).expect (fun u =>
          (unifTypeDist (Fin k_inner → Fin M)).expect fun v =>
            (if ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u r)) y) /
                (k_inner : ℝ) - pM.expect (fun a => f a y)| then (1 : ℝ) else 0) +
            (if ε / 16 ≤ |(∑ r : Fin k_inner, f x (quantizeFinDist q M hM_pos (v r))) /
                (k_inner : ℝ) - qM.expect (fun b => f x b)| then (1 : ℝ) else 0) +
            (2 * (k_inner : ℝ) + 1) / (40 * (2 * (k_inner : ℝ) + 1))) :=
      (unifTypeDist (Fin k_inner → Fin M)).expect_le_expect fun u _ =>
        (unifTypeDist (Fin k_inner → Fin M)).expect_le_expect fun v _ => hr_bd u.2 v.2
    let gU : (Fin k_inner → Fin M) → ℝ := fun u =>
      if ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u r)) y) /
        (k_inner : ℝ) - pM.expect (fun a => f a y)| then (1 : ℝ) else 0
    let gV : (Fin k_inner → Fin M) → ℝ := fun v =>
      if ε / 16 ≤ |(∑ r : Fin k_inner, f x (quantizeFinDist q M hM_pos (v r))) /
        (k_inner : ℝ) - qM.expect (fun b => f x b)| then (1 : ℝ) else 0
    let c40 : ℝ := (2 * (k_inner : ℝ) + 1) / (40 * (2 * (k_inner : ℝ) + 1))
    have heq_rhs : (unifTypeDist (Fin k_inner → Fin M)).expect (fun u =>
        (unifTypeDist (Fin k_inner → Fin M)).expect fun v => gU u + gV v + c40) =
        (unifTypeDist (Fin k_inner → Fin M)).prob (fun u =>
          decide (ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u r)) y) /
            (k_inner : ℝ) - pM.expect (fun a => f a y)|)) +
        (unifTypeDist (Fin k_inner → Fin M)).prob (fun v =>
          decide (ε / 16 ≤ |(∑ r : Fin k_inner, f x (quantizeFinDist q M hM_pos (v r))) /
            (k_inner : ℝ) - qM.expect (fun b => f x b)|)) + c40 := by
      have hi1 : ∀ u : Fin k_inner → Fin M,
          (unifTypeDist (Fin k_inner → Fin M)).expect (fun v => gU u + gV v + c40) =
          gU u + ((unifTypeDist (Fin k_inner → Fin M)).expect gV + c40) := by
        intro u
        rw [finDist_expect_add, finDist_expect_add, (unifTypeDist (Fin k_inner → Fin M)).expect_const,
          (unifTypeDist (Fin k_inner → Fin M)).expect_const, add_assoc]
      have heq1 : (unifTypeDist (Fin k_inner → Fin M)).expect (fun u =>
          (unifTypeDist (Fin k_inner → Fin M)).expect fun v => gU u + gV v + c40) =
          (unifTypeDist (Fin k_inner → Fin M)).expect (fun u =>
            gU u + ((unifTypeDist (Fin k_inner → Fin M)).expect gV + c40)) :=
        (unifTypeDist (Fin k_inner → Fin M)).expect_congr fun u _ => hi1 u.2
      rw [heq1, finDist_expect_add, (unifTypeDist (Fin k_inner → Fin M)).expect_const, ← add_assoc]
      congr 1; congr 1
      · unfold FinDist.prob
        refine (unifTypeDist (Fin k_inner → Fin M)).expect_congr fun u _ => ?_
        by_cases h : ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u.2 r)) y) /
            (k_inner : ℝ) - pM.expect (fun a => f a y)| <;> simp [gU, h]
      · unfold FinDist.prob
        refine (unifTypeDist (Fin k_inner → Fin M)).expect_congr fun v _ => ?_
        by_cases h : ε / 16 ≤ |(∑ r : Fin k_inner, f x (quantizeFinDist q M hM_pos (v.2 r))) /
            (k_inner : ℝ) - qM.expect (fun b => f x b)| <;> simp [gV, h]
    exact hle.trans_eq heq_rhs
  have hu_cheb : (unifTypeDist (Fin k_inner → Fin M)).prob (fun u =>
      decide (ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u r)) y) /
        (k_inner : ℝ) - pM.expect (fun a => f a y)|)) ≤ 1 / 40 :=
    iid_quant_cheb_le_40 p (fun a => f a y) (fun a => hf a y) hε0 hk_pos hM_pos hk_ge
  have hv_cheb : (unifTypeDist (Fin k_inner → Fin M)).prob (fun v =>
      decide (ε / 16 ≤ |(∑ r : Fin k_inner, f x (quantizeFinDist q M hM_pos (v r))) /
        (k_inner : ℝ) - qM.expect (fun b => f x b)|)) ≤ 1 / 40 :=
    iid_quant_cheb_le_40 q (fun b => f x b) (fun b => hf x b) hε0 hk_pos hM_pos hk_ge
  have h40_eq : (2 * (k_inner : ℝ) + 1) / (40 * (2 * (k_inner : ℝ) + 1)) = 1 / 40 := by
    have hne : 2 * (k_inner : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  linarith [hstep_uv, hu_cheb, hv_cheb, h40_eq]

/-- **Lemma 2.5 (`lemma2_5_one_way_g_estimator`, `GMRSW25` §2.1):**
Given `f : X → Y → ℝ` (`|f| ≤ 1`) and `O(ε)`-additive one-way protocols `P_A` (Alice->Bob, cost `≤ c_A`)
and `P_B` (Bob->Alice, cost `≤ c_B`) with accuracy `τ = ε / 16` and failure probability `≤ 1 / 3`,
there exists a `BobOutDetProto` distribution estimating `efronSteinDebias p q f x y` within `ε / 2`
with failure probability `≤ 1 / 10` (`0.1`) using `12 * s_25 * (c_A + c_B) + b_scalar` bits
(and `12 * s_25 * (c_A + c_B) + 2 * b_scalar` bits as a full `RandCommProtocol`), with distinct
inner sample size `k_inner = ⌈16000 / ε^2⌉ + 1`. -/
theorem lemma2_5_one_way_g_estimator {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    {cA cB : Nat} (PA : PubOneWayAliceProto X Y ℝ) (PB : PubOneWayBobProto X Y ℝ)
    (hcA : PA.cost ≤ cA) (hcB : PB.cost ≤ cB)
    (hPA : ∀ x y, 3 * countFin (fun r => decide (ε / 16 < |PA.eval r x y - f x y|)) ≤ PA.R)
    (hPB : ∀ x y, 3 * countFin (fun r => decide (ε / 16 < |PB.eval r x y - f x y|)) ≤ PB.R)
    (p : FinDist X) (q : FinDist Y) :
    let k_inner := Nat.ceil (16000 / ε ^ 2) + 1
    let s_inner := Nat.clog 2 (40 * (2 * k_inner + 1)) + 1
    let b_scalar := Nat.clog 2 (Nat.ceil (80 / ε))
    (∃ P : FinDist (BobOutDetProto X Y (Nat × Nat) ℝ),
      (∀ e ∈ P.entries, e.2.ccCost ≤ 12 * s_inner * (cA + cB) + b_scalar) ∧
      ∀ x y, P.prob (fun π => decide (ε / 2 < |π.eval x y - efronSteinDebias p q f x y|)) ≤
        1 / 10) ∧
    (∃ Q : RandCommProtocol X Y ℝ,
      Q.cost ≤ 12 * s_inner * (cA + cB) + 2 * b_scalar ∧
      ∀ x y, Q.prob (fun π => decide (ε / 2 < |π.eval x y - efronSteinDebias p q f x y|)) ≤
        1 / 10) := by
  intro k_inner s_inner b_scalar
  have hk_pos : 1 ≤ k_inner := Nat.le_add_left 1 _
  have hk_ge : 16000 / ε ^ 2 ≤ (k_inner : ℝ) := by
    have hceil : 16000 / ε ^ 2 ≤ (Nat.ceil (16000 / ε ^ 2) : ℝ) := Nat.le_ceil _
    rw [show (k_inner : ℝ) = (Nat.ceil (16000 / ε ^ 2) : ℝ) + 1 by simp [k_inner]]
    linarith
  have hs_pos : 1 ≤ s_inner := Nat.le_add_left 1 _
  have hs_pow : 40 * (2 * k_inner + 1) ≤ 2 ^ s_inner :=
    le_trans (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  let PAa := amplifyOneWayAlice PA s_inner hs_pos
  let PBa := amplifyOneWayBob PB s_inner hs_pos
  let M := Nat.ceil (160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε ≤ (M : ℝ) := by
    have hceil : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε ≤
        (Nat.ceil (160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) : ℝ) := Nat.le_ceil _
    rw [show (M : ℝ) = (Nat.ceil (160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) : ℝ) + 1 by
      simp [M]]
    linarith
  have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  have : Nonempty (Fin PAa.R) := ⟨⟨0, PAa.hR⟩⟩
  have : Nonempty (Fin PBa.R) := ⟨⟨0, PBa.hR⟩⟩
  let Seed := (Fin k_inner → Fin M) × (Fin k_inner → Fin M) × Fin PAa.R × Fin PBa.R
  let protoBobOf : Seed → BobOutDetProto X Y (Nat × Nat) ℝ := fun ⟨u, v, rA, rB⟩ =>
    lemma25BobProto PAa PBa p q k_inner M hM_pos b_scalar u v rA rB
  have hcost_bob : ∀ sd : Seed, (protoBobOf sd).ccCost ≤ 12 * s_inner * (cA + cB) + b_scalar := by
    rintro ⟨u, v, rA, rB⟩
    have hc := lemma25BobProto_ccCost_le PAa PBa p q k_inner M hM_pos b_scalar u v rA rB
    have hPA_c : PAa.cost ≤ 12 * s_inner * cA := Nat.mul_le_mul_left _ hcA
    have hPB_c : PBa.cost ≤ 12 * s_inner * cB := Nat.mul_le_mul_left _ hcB
    calc (protoBobOf ⟨u, v, rA, rB⟩).ccCost
        ≤ PBa.cost + b_scalar + PAa.cost := hc
      _ ≤ 12 * s_inner * cB + b_scalar + 12 * s_inner * cA :=
          Nat.add_le_add (Nat.add_le_add hPB_c (le_refl b_scalar)) hPA_c
      _ = 12 * s_inner * (cA + cB) + b_scalar := by ring
  have hPAa : ∀ x y, (unifTypeDist (Fin PAa.R)).expect
      (fun r => if decide (ε / 16 < |PAa.eval r x y - f x y|) = true then (1 : ℝ) else 0) ≤
      1 / (40 * (2 * (k_inner : ℝ) + 1)) := fun x y =>
    amp_count_expect_le PAa.hR (by positivity)
      (amplifyOneWayAlice_err PA f hPA s_inner hs_pos x y) (by exact_mod_cast hs_pow)
  have hPBa : ∀ x y, (unifTypeDist (Fin PBa.R)).expect
      (fun r => if decide (ε / 16 < |PBa.eval r x y - f x y|) = true then (1 : ℝ) else 0) ≤
      1 / (40 * (2 * (k_inner : ℝ) + 1)) := fun x y =>
    amp_count_expect_le PBa.hR (by positivity)
      (amplifyOneWayBob_err PB f hPB s_inner hs_pos x y) (by exact_mod_cast hs_pow)
  let P : FinDist (BobOutDetProto X Y (Nat × Nat) ℝ) := (unifTypeDist Seed).map protoBobOf
  have hP_prob : ∀ τ : ℝ, 28 / 80 * ε ≤ τ → ∀ x y,
      P.prob (fun π => decide (τ < |π.eval x y - efronSteinDebias p q f x y|)) ≤ 1 / 10 :=
    fun τ hτ x y => lemma25_bob_prob_le f hf hε0 PAa PBa p q hk_pos hM_pos
      (fun u => roundUnit_err hε0 u) hk_ge hM_ge hPAa hPBa τ hτ x y
  refine ⟨⟨P, fun e he => ?_, hP_prob (ε / 2) (by linarith)⟩, ?_⟩
  · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    exact hcost_bob e₀.2
  · refine ⟨P.map fun π => detMapOut (fun z => 3 * z)
        (BobOutDetProto.toDetCommRounded
          { tree := π.tree, out := fun lf y => π.out lf y / 3 } b_scalar),
      ?_, fun x y => ?_⟩
    · refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      rw [detMapOut_ccCost]
      have hc1 := BobOutDetProto.toDetCommRounded_ccCost_le
        { tree := e₀.2.tree, out := fun lf y => e₀.2.out lf y / 3 } b_scalar
      have hc2 : e₀.2.ccCost ≤ 12 * s_inner * (cA + cB) + b_scalar := by
        obtain ⟨e₁, _, he₁⟩ := List.mem_map.mp he₀
        exact (congrArg Prod.snd he₁.symm) ▸ hcost_bob e₁.2
      change _ ≤ _; dsimp only [BobOutDetProto.ccCost] at hc1 hc2
      exact le_trans hc1 (le_trans (Nat.add_le_add_right hc2 b_scalar) (by rw [Nat.add_assoc, ← Nat.two_mul]))
    · unfold FinDist.prob; rw [FinDist.expect_map]
      refine le_trans ?_ (hP_prob (28 / 80 * ε) (le_refl _) x y)
      unfold FinDist.prob; refine P.expect_le_expect fun e _ => ?_
      by_cases hgt : decide (ε / 2 < |(detMapOut (fun z => 3 * z) (BobOutDetProto.toDetCommRounded
          { tree := e.2.tree, out := fun lf y => e.2.out lf y / 3 }
            b_scalar)).eval x y - efronSteinDebias p q f x y|) = true
      · simp only [hgt, ↓reduceIte]
        have hgt' : ε / 2 < |3 * (BobOutDetProto.toDetCommRounded
            { tree := e.2.tree, out := fun lf y => e.2.out lf y / 3 }
              b_scalar).eval x y - efronSteinDebias p q f x y| := by
          simpa [detMapOut_eval] using of_decide_eq_true hgt
        let P3 : BobOutDetProto X Y (Nat × Nat) ℝ :=
          { tree := e.2.tree, out := fun lf y => e.2.out lf y / 3 }
        have herr_rd := BobOutDetProto.toDetCommRounded_eval_err P3 hε0 x y
        have hg_bd : |efronSteinDebias p q f x y / 3| ≤ 1 := by
          have := efronSteinDebias_abs_le p q f hf x y
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          linarith
        have hclamp := abs_clampUnit_sub_le hg_bd (P3.eval x y)
        have h3 : |3 * (P3.toDetCommRounded b_scalar).eval x y - efronSteinDebias p q f x y| ≤
            3 * (ε / 80) + |e.2.eval x y - efronSteinDebias p q f x y| := by
          have heq1 : 3 * (P3.toDetCommRounded b_scalar).eval x y - efronSteinDebias p q f x y =
              3 * ((P3.toDetCommRounded b_scalar).eval x y - clampUnit (P3.eval x y)) +
              3 * (clampUnit (P3.eval x y) - efronSteinDebias p q f x y / 3) := by ring
          have heq2 : 3 * (P3.eval x y - efronSteinDebias p q f x y / 3) =
              e.2.eval x y - efronSteinDebias p q f x y := by
            dsimp only [P3, BobOutDetProto.eval]; ring
          have htri := abs_add_le
            (3 * ((P3.toDetCommRounded b_scalar).eval x y - clampUnit (P3.eval x y)))
            (3 * (clampUnit (P3.eval x y) - efronSteinDebias p q f x y / 3))
          rw [heq1]
          have hmul1 : |3 * ((P3.toDetCommRounded b_scalar).eval x y - clampUnit (P3.eval x y))| ≤
              3 * (ε / 80) := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            exact mul_le_mul_of_nonneg_left herr_rd (by norm_num)
          have hmul2 : |3 * (clampUnit (P3.eval x y) - efronSteinDebias p q f x y / 3)| ≤
              |e.2.eval x y - efronSteinDebias p q f x y| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            calc 3 * |clampUnit (P3.eval x y) - efronSteinDebias p q f x y / 3|
                ≤ 3 * |P3.eval x y - efronSteinDebias p q f x y / 3| :=
                  mul_le_mul_of_nonneg_left hclamp (by norm_num)
              _ = |3 * (P3.eval x y - efronSteinDebias p q f x y / 3)| := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
              _ = |e.2.eval x y - efronSteinDebias p q f x y| := by rw [heq2]
          linarith [htri, hmul1, hmul2]
        have hgt28 : 28 / 80 * ε < |e.2.eval x y - efronSteinDebias p q f x y| := by linarith
        simp [hgt28]
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num

end EfronSteinDebias

end PNP.GMRSWDistributedEstimationCore
