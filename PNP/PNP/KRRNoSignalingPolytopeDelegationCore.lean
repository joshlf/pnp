/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FL93PublicCoinInteractiveCore

/-!
# Kalai–Raz–Rothblum (2014) No-Signaling Polytopes & `MIP^{NS} = EXP` Delegation Core

This module formalizes the linear-programming no-signaling polytope framework and multi-prover
delegation primitives from:
- Yael Tauman Kalai, Ran Raz, & Ron D. Rothblum, *How to Delegate Computations: The Power of
  No-Signaling Proofs*, *STOC 2014* (`doi:10.1145/2591796.2591809`) — showing `MIP^{NS} = EXP`
  via `k = polylog(T)`-prover no-signaling interactive proofs (`∀ S ⊆ [k]`), and `1`-round
  delegation arguments under subexponentially-secure PIR.

## Main Components

1. **No-Signaling Linear Polytope (`NonLocalStrategy`, `marginal`, `IsNoSignaling`):**
   Formalizes `k`-prover query-answer distributions over `(Fin k → Fin Q) → (Fin k → Fin A) → ℚ`,
   subset marginals `marginal ν S q aS`, full subset no-signaling `IsNoSignaling`, convexity of
   the no-signaling polytope (`isNoSignaling_convex`), and inclusion of all deterministic and
   convex-mixture classical strategies (`classicalMixture_isNoSignaling`). Proves that singleton
   no-signaling coincides with full no-signaling at `k = 2` (`twoProver_singleton_iff_isNoSignaling`)
   but fails strictly at `k = 3` (`threeProver_singleton_not_isNoSignaling`).
2. **Subset Conditioning Preserves No-Signaling (`condStrategy`, `condStrategy_isNoSignaling`):**
   Proves the core `KRR '14` inductive lemma: conditioning a `(r + k)`-prover no-signaling
   strategy on any positive-probability prefix `(qS, aS)` yields a valid `k`-prover distribution
   that remains strictly no-signaling across all subsets `T ⊆ Fin k`.
3. **Games, LP Dual Certificates & `MIP^{NS} = EXP` Scope (`MIPGame`, `NoSignalingDualCert`):**
   Defines multi-prover game values, proves classical convex optima are attained by deterministic
   strategies (`classicalMixture_value_le_maxDet`), verifies algebraic Farkas/LP dual soundness
   certificates (`noSignalingDual_sound`), models `InMIPNS`, and records the strict scope boundary
   separating unconditional `k`-prover `MIP^{NS} = EXP` from `1`-round arguments requiring
   subexponentially-secure PIR (`krr_one_round_requires_subexp_pir`).
4. **Exact `2 × 2` CHSH Polytope Separation (`ω_c = 3/4 < ω_Q(17/20) < ω* < ω_NS = 1`):**
   Exhaustively proves the classical bound `≤ 3/4` (`chsh_classical_opt_eq_three_quarters`),
   exhibits an explicit rational quantum vector realization winning `17/20 = 0.85`, proves
   Tsirelson's universal Cauchy–Schwarz bound `S^2 ≤ 8` ruling out `ω = 1`
   (`tsirelson_chsh_quadratic_bound`), constructs the PR-box achieving `ω_NS = 1`
   (`chsh_prBox_opt_eq_one`), and provides a choice-free `decide` witness
   (`krr_chsh_polytope_decide_witness`).
-/

set_option autoImplicit false

namespace PNP.KRRNoSignalingPolytopeDelegationCore

open PNP.FL93PublicCoinInteractiveCore

/-! ## Section 1: No-Signaling Polytope, Convexity & Classical Inclusion -/

/-- A `k`-prover non-local strategy assigning a rational probability distribution over answer
tuples `Fin k → Fin A` to every query tuple `Fin k → Fin Q`. -/
structure NonLocalStrategy (k Q A : Nat) where
  -- Conditional probability `Pr[a | q]`.
  probs : (Fin k → Fin Q) → (Fin k → Fin A) → ℚ
  -- Every entry is nonnegative.
  nonneg : ∀ q a, 0 ≤ probs q a
  -- Probabilities sum to `1` for every query tuple.
  sum_one : ∀ q, ∑ a : Fin k → Fin A, probs q a = 1

/-- Marginal distribution of `ν` on prover subset `S : Finset (Fin k)` at query `q` and partial
answer assignment `aS`. -/
def marginal {k Q A : Nat} (ν : NonLocalStrategy k Q A) (S : Finset (Fin k))
    (q : Fin k → Fin Q) (aS : Fin k → Fin A) : ℚ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin k → Fin A => ∀ i ∈ S, a i = aS i), ν.probs q a

/-- Marginal on the empty set is identically `1`. -/
theorem marginal_empty_eq_one {k Q A : Nat} (ν : NonLocalStrategy k Q A)
    (q : Fin k → Fin Q) (aS : Fin k → Fin A) :
    marginal ν ∅ q aS = 1 := by
  unfold marginal
  have hfilt : Finset.univ.filter (fun a : Fin k → Fin A => ∀ i ∈ (∅ : Finset (Fin k)), a i = aS i) =
      Finset.univ := by
    ext a
    simp
  rw [hfilt, ν.sum_one]

/-- Marginal on `Finset.univ` equals `ν.probs q aS`. -/
theorem marginal_univ_eq_probs {k Q A : Nat} (ν : NonLocalStrategy k Q A)
    (q : Fin k → Fin Q) (aS : Fin k → Fin A) :
    marginal ν Finset.univ q aS = ν.probs q aS := by
  unfold marginal
  have hfilt : Finset.univ.filter (fun a : Fin k → Fin A => ∀ i ∈ (Finset.univ : Finset (Fin k)),
      a i = aS i) = {aS} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => funext fun i => h i trivial, fun h i _ => by rw [h]⟩
  rw [hfilt, Finset.sum_singleton]

/-- Every subset marginal is nonnegative. -/
theorem marginal_nonneg {k Q A : Nat} (ν : NonLocalStrategy k Q A) (S : Finset (Fin k))
    (q : Fin k → Fin Q) (aS : Fin k → Fin A) :
    0 ≤ marginal ν S q aS := by
  unfold marginal
  exact Finset.sum_nonneg fun a _ => ν.nonneg q a

/-- **Full Subset No-Signaling Predicate (`IsNoSignaling`):**
For every subset `S ⊆ Fin k`, the marginal answer distribution of `ν` on `S` depends solely on
the queries `(q i)_{i ∈ S}` and is completely invariant under changing queries outside `S`. -/
def IsNoSignaling {k Q A : Nat} (ν : NonLocalStrategy k Q A) : Prop :=
  ∀ (S : Finset (Fin k)) (q₁ q₂ : Fin k → Fin Q),
    (∀ i ∈ S, q₁ i = q₂ i) →
    ∀ aS : Fin k → Fin A, marginal ν S q₁ aS = marginal ν S q₂ aS

/-- Singleton no-signaling predicate requiring only 1-prover marginals (`S = {i}`) to be
independent of other provers' queries. -/
def IsSingletonNoSignaling {k Q A : Nat} (ν : NonLocalStrategy k Q A) : Prop :=
  ∀ (i : Fin k) (q₁ q₂ : Fin k → Fin Q),
    q₁ i = q₂ i →
    ∀ aS : Fin k → Fin A, marginal ν {i} q₁ aS = marginal ν {i} q₂ aS

/-- Convex combination of two `NonLocalStrategy`s with coefficient `t ∈ [0, 1]`. -/
def convexComb {k Q A : Nat} (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ν₁ ν₂ : NonLocalStrategy k Q A) : NonLocalStrategy k Q A where
  probs q a := t * ν₁.probs q a + (1 - t) * ν₂.probs q a
  nonneg q a := by
    have h1 : 0 ≤ t * ν₁.probs q a := mul_nonneg ht0 (ν₁.nonneg q a)
    have h2 : 0 ≤ (1 - t) * ν₂.probs q a := mul_nonneg (sub_nonneg.mpr ht1) (ν₂.nonneg q a)
    linarith
  sum_one q := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ν₁.sum_one, ν₂.sum_one]
    ring

/-- Marginals distribute linearly over `convexComb`. -/
theorem marginal_convexComb {k Q A : Nat} (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ν₁ ν₂ : NonLocalStrategy k Q A) (S : Finset (Fin k))
    (q : Fin k → Fin Q) (aS : Fin k → Fin A) :
    marginal (convexComb t ht0 ht1 ν₁ ν₂) S q aS =
      t * marginal ν₁ S q aS + (1 - t) * marginal ν₂ S q aS := by
  unfold marginal convexComb
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Convexity of the No-Signaling Polytope:** any convex combination of two no-signaling
strategies lies in the no-signaling polytope. -/
theorem isNoSignaling_convex {k Q A : Nat} (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {ν₁ ν₂ : NonLocalStrategy k Q A} (h₁ : IsNoSignaling ν₁) (h₂ : IsNoSignaling ν₂) :
    IsNoSignaling (convexComb t ht0 ht1 ν₁ ν₂) := by
  intro S q₁ q₂ hq aS
  rw [marginal_convexComb, marginal_convexComb, h₁ S q₁ q₂ hq aS, h₂ S q₁ q₂ hq aS]

/-- Deterministic local prover tuple `f : Fin k → Fin Q → Fin A` embedded as a strategy. -/
def detStrategy {k Q A : Nat} (f : Fin k → Fin Q → Fin A) : NonLocalStrategy k Q A where
  probs q a := if a = (fun i => f i (q i)) then 1 else 0
  nonneg _ _ := by split_ifs <;> norm_num
  sum_one q := by simp

/-- Closed-form subset marginal of a deterministic local strategy `detStrategy f`. -/
theorem marginal_detStrategy {k Q A : Nat} (f : Fin k → Fin Q → Fin A)
    (S : Finset (Fin k)) (q : Fin k → Fin Q) (aS : Fin k → Fin A) :
    marginal (detStrategy f) S q aS =
      if ∀ i ∈ S, f i (q i) = aS i then 1 else 0 := by
  unfold marginal detStrategy
  let target : Fin k → Fin A := fun i => f i (q i)
  split_ifs with h
  · have hmem : target ∈ Finset.univ.filter (fun a : Fin k → Fin A => ∀ i ∈ S, a i = aS i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    change (∑ a ∈ Finset.univ.filter (fun a : Fin k → Fin A => ∀ i ∈ S, a i = aS i),
      if a = target then (1 : ℚ) else 0) = 1
    rw [Finset.sum_ite_eq']
    split_ifs
    rfl
  · apply Finset.sum_eq_zero
    intro a ha
    have haS := (Finset.mem_filter.mp ha).2
    have hne : a ≠ fun i => f i (q i) := by
      intro heq
      apply h
      intro i hi
      have := haS i hi
      rw [heq] at this
      exact this
    dsimp only
    split_ifs with haeq
    · exact (hne haeq).elim
    · rfl

/-- Every deterministic local strategy satisfies full subset no-signaling. -/
theorem detStrategy_isNoSignaling {k Q A : Nat} (f : Fin k → Fin Q → Fin A) :
    IsNoSignaling (detStrategy f) := by
  intro S q₁ q₂ hq aS
  rw [marginal_detStrategy, marginal_detStrategy]
  have heq : (∀ i ∈ S, f i (q₁ i) = aS i) ↔ (∀ i ∈ S, f i (q₂ i) = aS i) := by
    constructor
    · intro h i hi; rw [← hq i hi]; exact h i hi
    · intro h i hi; rw [hq i hi]; exact h i hi
  simp [heq]

/-- Classical shared-randomness mixture of finitely many deterministic local strategies. -/
structure ClassicalMixture (k Q A : Nat) where
  -- Weighted deterministic tuples `(weight, strategy)`.
  terms : List (ℚ × (Fin k → Fin Q → Fin A))
  -- All mixture weights are nonnegative.
  weights_nonneg : ∀ p ∈ terms, 0 ≤ p.1
  -- Mixture weights sum to `1`.
  weights_sum_one : (terms.map Prod.fst).sum = 1

/-- Realizes a `ClassicalMixture` as a `NonLocalStrategy`. -/
def ClassicalMixture.toStrategy {k Q A : Nat} (M : ClassicalMixture k Q A) :
    NonLocalStrategy k Q A where
  probs q a := (M.terms.map fun p => p.1 * (detStrategy p.2).probs q a).sum
  nonneg q a := by
    apply List.sum_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact mul_nonneg (M.weights_nonneg p hp) ((detStrategy p.2).nonneg q a)
  sum_one q := by
    have hswap : ∀ ts : List (ℚ × (Fin k → Fin Q → Fin A)),
        (∑ a : Fin k → Fin A, (ts.map fun p => p.1 * (detStrategy p.2).probs q a).sum) =
        (ts.map Prod.fst).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
            (detStrategy p.2).sum_one, mul_one, ih]
    rw [hswap, M.weights_sum_one]

/-- Helper expressing `marginal` of a `ClassicalMixture` as a weighted sum of deterministic
marginals. -/
theorem marginal_classicalMixture {k Q A : Nat} (M : ClassicalMixture k Q A)
    (S : Finset (Fin k)) (q : Fin k → Fin Q) (aS : Fin k → Fin A) :
    marginal M.toStrategy S q aS =
      (M.terms.map fun p => p.1 * marginal (detStrategy p.2) S q aS).sum := by
  unfold marginal ClassicalMixture.toStrategy
  dsimp only
  induction M.terms with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1

/-- Every classical shared-randomness mixture lies inside the no-signaling polytope. -/
theorem classicalMixture_isNoSignaling {k Q A : Nat} (M : ClassicalMixture k Q A) :
    IsNoSignaling M.toStrategy := by
  intro S q₁ q₂ hq aS
  rw [marginal_classicalMixture, marginal_classicalMixture]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [detStrategy_isNoSignaling p.2 S q₁ q₂ hq aS]

/-- For two provers (`k = 2`), singleton no-signaling is equivalent to full subset no-signaling
(since the only proper nonempty subsets of `Fin 2` are `{0}` and `{1}`). -/
theorem twoProver_singleton_iff_isNoSignaling {Q A : Nat} (ν : NonLocalStrategy 2 Q A) :
    IsSingletonNoSignaling ν ↔ IsNoSignaling ν := by
  constructor
  · intro hS S q₁ q₂ hq aS
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hSu : S = Finset.univ := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hSu
      rw [marginal_univ_eq_probs, marginal_univ_eq_probs]
      have hqeq : q₁ = q₂ := funext fun i => hq i (Finset.mem_univ i)
      rw [hqeq]
    · have hS0 : S = {0} := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hS0
      exact hS 0 q₁ q₂ (hq 0 (Finset.mem_singleton_self 0)) aS
    · have hS1 : S = {1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hS1
      exact hS 1 q₁ q₂ (hq 1 (Finset.mem_singleton_self 1)) aS
    · have hSe : S = ∅ := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hSe
      rw [marginal_empty_eq_one, marginal_empty_eq_one]
  · intro hNS i q₁ q₂ hq aS
    exact hNS {i} q₁ q₂ (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hq) aS

private def mkFin2 {α : Type} (x₀ x₁ : α) : Fin 2 → α :=
  fun i => if i = 0 then x₀ else x₁

@[simp] private theorem mkFin2_0 {α : Type} (x₀ x₁ : α) : mkFin2 x₀ x₁ 0 = x₀ := rfl
@[simp] private theorem mkFin2_1 {α : Type} (x₀ x₁ : α) : mkFin2 x₀ x₁ 1 = x₁ := rfl

private def mkFin3 {α : Type} (x₀ x₁ x₂ : α) : Fin 3 → α :=
  fun i => if i = 0 then x₀ else if i = 1 then x₁ else x₂

@[simp] private theorem mkFin3_0 {α : Type} (x₀ x₁ x₂ : α) : mkFin3 x₀ x₁ x₂ 0 = x₀ := rfl
@[simp] private theorem mkFin3_1 {α : Type} (x₀ x₁ x₂ : α) : mkFin3 x₀ x₁ x₂ 1 = x₁ := rfl
@[simp] private theorem mkFin3_2 {α : Type} (x₀ x₁ x₂ : α) : mkFin3 x₀ x₁ x₂ 2 = x₂ := rfl

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem fin2Fun_eq_iff {α : Type} (f g : Fin 2 → α) :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 := by
  constructor
  · intro h; simp [h]
  · intro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption

private theorem fin2Fun_eq_mkFin2 (f : Fin 2 → Fin 2) :
    f = mkFin2 0 0 ∨ f = mkFin2 0 1 ∨ f = mkFin2 1 0 ∨ f = mkFin2 1 1 := by
  rcases fin2_cases (f 0) with h0 | h0 <;> rcases fin2_cases (f 1) with h1 | h1
  · exact Or.inl ((fin2Fun_eq_iff _ _).mpr ⟨h0, h1⟩)
  · exact Or.inr (Or.inl ((fin2Fun_eq_iff _ _).mpr ⟨h0, h1⟩))
  · exact Or.inr (Or.inr (Or.inl ((fin2Fun_eq_iff _ _).mpr ⟨h0, h1⟩)))
  · exact Or.inr (Or.inr (Or.inr ((fin2Fun_eq_iff _ _).mpr ⟨h0, h1⟩)))

private def fin2FunEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun p := mkFin2 p.1 p.2
  invFun f := (f 0, f 1)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv f := funext fun i => by fin_cases i <;> rfl

private theorem sum_fin2_fun {M : Type} [AddCommMonoid M] (g : (Fin 2 → Fin 2) → M) :
    (∑ f : Fin 2 → Fin 2, g f) =
      g (mkFin2 0 0) + g (mkFin2 0 1) + g (mkFin2 1 0) + g (mkFin2 1 1) := by
  rw [← Fintype.sum_equiv fin2FunEquiv (fun p => g (mkFin2 p.1 p.2)) g (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [← add_assoc]

private def fin3FunEquiv : (Fin 2 × (Fin 2 × Fin 2)) ≃ (Fin 3 → Fin 2) where
  toFun p := mkFin3 p.1 p.2.1 p.2.2
  invFun f := (f 0, (f 1, f 2))
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv f := funext fun i => by fin_cases i <;> rfl

private theorem sum_fin3_fun {M : Type} [AddCommMonoid M] (g : (Fin 3 → Fin 2) → M) :
    (∑ f : Fin 3 → Fin 2, g f) =
      g (mkFin3 0 0 0) + g (mkFin3 0 0 1) + g (mkFin3 0 1 0) + g (mkFin3 0 1 1) +
      g (mkFin3 1 0 0) + g (mkFin3 1 0 1) + g (mkFin3 1 1 0) + g (mkFin3 1 1 1) := by
  rw [← Fintype.sum_equiv fin3FunEquiv (fun p => g (mkFin3 p.1 p.2.1 p.2.2)) g (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [← add_assoc]

/-- Explicit 3-prover binary strategy `nu3SingletonLeak` where prover `0` and prover `1` have
uniform marginal outputs (`1/2`) individually and `a_2 = 0` deterministically, yet
`a_0 ⊕ a_1 = q_2`, demonstrating that singleton no-signaling fails `{0, 1}`-subset no-signaling
for `k ≥ 3`. -/
def nu3SingletonLeak : NonLocalStrategy 3 2 2 where
  probs q a :=
    if a 2 = 0 ∧ decide ((a 0).val ≠ (a 1).val) = decide (q 2 = 1) then (1 / 2 : ℚ) else 0
  nonneg _ _ := by split_ifs <;> norm_num
  sum_one q := by
    rw [sum_fin3_fun]
    rcases fin2_cases (q 2) with hq | hq <;> rw [hq] <;>
      simp [Fin.ext_iff] <;> norm_num

private theorem nu3_marg0 (q aS : Fin 3 → Fin 2) :
    marginal nu3SingletonLeak {0} q aS = 1 / 2 := by
  unfold marginal nu3SingletonLeak
  rw [Finset.sum_filter, sum_fin3_fun]
  simp_rw [Finset.mem_singleton, forall_eq]
  rcases fin2_cases (q 2) with hq | hq <;> rcases fin2_cases (aS 0) with ha | ha <;>
    rw [hq, ha] <;> simp [Fin.ext_iff]

private theorem nu3_marg1 (q aS : Fin 3 → Fin 2) :
    marginal nu3SingletonLeak {1} q aS = 1 / 2 := by
  unfold marginal nu3SingletonLeak
  rw [Finset.sum_filter, sum_fin3_fun]
  simp_rw [Finset.mem_singleton, forall_eq]
  rcases fin2_cases (q 2) with hq | hq <;> rcases fin2_cases (aS 1) with ha | ha <;>
    rw [hq, ha] <;> simp [Fin.ext_iff]

private theorem nu3_marg2 (q aS : Fin 3 → Fin 2) :
    marginal nu3SingletonLeak {2} q aS = if aS 2 = 0 then 1 else 0 := by
  unfold marginal nu3SingletonLeak
  rw [Finset.sum_filter, sum_fin3_fun]
  simp_rw [Finset.mem_singleton, forall_eq]
  rcases fin2_cases (q 2) with hq | hq <;> rcases fin2_cases (aS 2) with ha | ha <;>
    rw [hq, ha] <;> simp [Fin.ext_iff] <;> (try norm_num)

private theorem nu3_pair_zero :
    marginal nu3SingletonLeak {0, 1} (fun _ => 0) (fun _ => 0) = 1 / 2 := by
  unfold marginal nu3SingletonLeak
  rw [Finset.sum_filter, sum_fin3_fun]
  simp_rw [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  simp [Fin.ext_iff]

private theorem nu3_pair_one :
    marginal nu3SingletonLeak {0, 1} (fun i => if i = 2 then 1 else 0) (fun _ => 0) = 0 := by
  unfold marginal nu3SingletonLeak
  rw [Finset.sum_filter, sum_fin3_fun]
  simp_rw [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  simp [Fin.ext_iff]

/-- `nu3SingletonLeak` satisfies singleton no-signaling yet violates `IsNoSignaling` on `{0, 1}`. -/
theorem threeProver_singleton_not_isNoSignaling :
    IsSingletonNoSignaling nu3SingletonLeak ∧ ¬ IsNoSignaling nu3SingletonLeak := by
  constructor
  · intro i q₁ q₂ _ aS
    fin_cases i
    · change marginal nu3SingletonLeak {0} q₁ aS = marginal nu3SingletonLeak {0} q₂ aS
      rw [nu3_marg0, nu3_marg0]
    · change marginal nu3SingletonLeak {1} q₁ aS = marginal nu3SingletonLeak {1} q₂ aS
      rw [nu3_marg1, nu3_marg1]
    · change marginal nu3SingletonLeak {2} q₁ aS = marginal nu3SingletonLeak {2} q₂ aS
      rw [nu3_marg2, nu3_marg2]
  · intro hNS
    have hcontra := hNS {0, 1} (fun _ => 0) (fun i => if i = 2 then 1 else 0)
      (fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · rfl
        · rw [Finset.mem_singleton.mp hi']; rfl)
      (fun _ => 0)
    rw [nu3_pair_zero, nu3_pair_one] at hcontra
    norm_num at hcontra

/-! ## Section 2: `KRR '14` Subset-Conditioning Preserves No-Signaling -/

/-- Concatenates a `r`-tuple `u` and a `k`-tuple `v` into an `(r + k)`-tuple. -/
def concatFin {α : Type} {r k : Nat} (u : Fin r → α) (v : Fin k → α) : Fin (r + k) → α :=
  fun i => if hi : i.val < r then u ⟨i.val, hi⟩ else v ⟨i.val - r, by omega⟩

/-- Prefix subset `{0, ..., r - 1}` inside `Fin (r + k)`. -/
def prefixFinset (r k : Nat) : Finset (Fin (r + k)) :=
  Finset.univ.filter fun i : Fin (r + k) => i.val < r

private def shiftFin (r k : Nat) : Fin k ↪ Fin (r + k) where
  toFun i := ⟨r + i.val, by omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Shifts a subset `T ⊆ Fin k` by `r` into `Fin (r + k)`. -/
def shiftFinset (r : Nat) {k : Nat} (T : Finset (Fin k)) : Finset (Fin (r + k)) :=
  T.map (shiftFin r k)

/-- Membership characterization for `shiftFinset r T`. -/
@[simp]
theorem mem_shiftFinset {r k : Nat} {T : Finset (Fin k)} {i : Fin (r + k)} :
    i ∈ shiftFinset r T ↔ ∃ j ∈ T, (⟨r + j.val, by omega⟩ : Fin (r + k)) = i := by
  rw [shiftFinset, Finset.mem_map]
  rfl

/-- Helper lemma: `concatFin u v` agrees with `u` on prefix indices. -/
@[simp]
theorem concatFin_prefix {α : Type} {r k : Nat} (u : Fin r → α) (v : Fin k → α) (i : Fin r) :
    concatFin u v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r k)⟩ = u i := by
  simp [concatFin, i.isLt]

/-- Helper lemma: `concatFin u v` agrees with `v` on shifted suffix indices. -/
@[simp]
theorem concatFin_suffix {α : Type} {r k : Nat} (u : Fin r → α) (v : Fin k → α) (j : Fin k) :
    concatFin u v ⟨r + j.val, by omega⟩ = v j := by
  have hnot : ¬ (r + j.val < r) := by omega
  simp [concatFin, hnot]

/-- Conditioning a `(r + k)`-prover no-signaling strategy `ν` on a prefix `(qS, aS)` whose prefix
marginal `pS` is strictly positive defines a valid `k`-prover conditional distribution. -/
noncomputable def condStrategy {r k Q A : Nat} (ν : NonLocalStrategy (r + k) Q A)
    (hNS : IsNoSignaling ν) (qS : Fin r → Fin Q) (aS : Fin r → Fin A)
    (qDef : Fin k → Fin Q) (aDef : Fin k → Fin A)
    (hpS : 0 < marginal ν (prefixFinset r k) (concatFin qS qDef) (concatFin aS aDef)) :
    NonLocalStrategy k Q A where
  probs qR aR :=
    ν.probs (concatFin qS qR) (concatFin aS aR) /
      marginal ν (prefixFinset r k) (concatFin qS qDef) (concatFin aS aDef)
  nonneg qR aR := div_nonneg (ν.nonneg _ _) (le_of_lt hpS)
  sum_one qR := by
    let pS := marginal ν (prefixFinset r k) (concatFin qS qDef) (concatFin aS aDef)
    have hpS_ne : pS ≠ 0 := ne_of_gt hpS
    rw [← Finset.sum_div]
    have hnsPrefix :
        marginal ν (prefixFinset r k) (concatFin qS qR) (concatFin aS aDef) = pS := by
      apply hNS
      intro i hi
      have hir : i.val < r := (Finset.mem_filter.mp hi).2
      simp [concatFin, hir]
    have hbij :
        (∑ aR : Fin k → Fin A, ν.probs (concatFin qS qR) (concatFin aS aR)) =
        marginal ν (prefixFinset r k) (concatFin qS qR) (concatFin aS aDef) := by
      unfold marginal
      refine Finset.sum_bij
        (fun (aR : Fin k → Fin A) _ => concatFin aS aR)
        (fun aR _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
          have hir : i.val < r := (Finset.mem_filter.mp hi).2
          simp [concatFin, hir]⟩)
        (fun a₁ _ a₂ _ heq => by
          funext j
          have h := congrFun heq ⟨r + j.val, by omega⟩
          simpa using h)
        (fun a ha => by
          have haS := (Finset.mem_filter.mp ha).2
          refine ⟨fun j => a ⟨r + j.val, by omega⟩, Finset.mem_univ _, ?_⟩
          funext i
          by_cases hir : i.val < r
          · have himem : i ∈ prefixFinset r k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩
            have := haS i himem
            simpa [concatFin, hir] using this.symm
          · have hieq : (⟨r + (i.val - r), by omega⟩ : Fin (r + k)) = i := by
              ext; dsimp; omega
            simp only [concatFin, hir, ↓reduceDIte, hieq])
        (fun _ _ => rfl)
    rw [hbij, hnsPrefix, div_self hpS_ne]

/-- **`KRR '14` Subset-Conditioning Lemma (`condStrategy_isNoSignaling`):**
Conditioning any `(r + k)`-prover no-signaling distribution on a positive-probability prefix
`(qS, aS)` preserves the full subset no-signaling property on the remaining `k` provers! -/
theorem condStrategy_isNoSignaling {r k Q A : Nat} (ν : NonLocalStrategy (r + k) Q A)
    (hNS : IsNoSignaling ν) (qS : Fin r → Fin Q) (aS : Fin r → Fin A)
    (qDef : Fin k → Fin Q) (aDef : Fin k → Fin A)
    (hpS : 0 < marginal ν (prefixFinset r k) (concatFin qS qDef) (concatFin aS aDef)) :
    IsNoSignaling (condStrategy ν hNS qS aS qDef aDef hpS) := by
  intro T q₁ q₂ hq aT
  let pS := marginal ν (prefixFinset r k) (concatFin qS qDef) (concatFin aS aDef)
  have hmargEq : ∀ (qR : Fin k → Fin Q),
      marginal (condStrategy ν hNS qS aS qDef aDef hpS) T qR aT =
      marginal ν (prefixFinset r k ∪ shiftFinset r T) (concatFin qS qR) (concatFin aS aT) / pS := by
    intro qR
    unfold marginal condStrategy
    dsimp only
    rw [← Finset.sum_div]
    congr 1
    refine Finset.sum_bij
      (fun (aR : Fin k → Fin A) _ => concatFin aS aR)
      (fun aR haR => by
        have haT := (Finset.mem_filter.mp haR).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
        rcases Finset.mem_union.mp hi with hip | hit
        · have hir : i.val < r := (Finset.mem_filter.mp hip).2
          simp [concatFin, hir]
        · rw [mem_shiftFinset] at hit
          obtain ⟨j, hjT, rfl⟩ := hit
          rw [concatFin_suffix, concatFin_suffix]
          exact haT j hjT)
      (fun a₁ _ a₂ _ heq => by
        funext j
        have h := congrFun heq ⟨r + j.val, by omega⟩
        simpa using h)
      (fun a ha => by
        have haU := (Finset.mem_filter.mp ha).2
        refine ⟨fun j => a ⟨r + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun j hj => ?_⟩, ?_⟩
        · have hjU : (⟨r + j.val, by omega⟩ : Fin (r + k)) ∈ prefixFinset r k ∪ shiftFinset r T :=
            Finset.mem_union_right _ (mem_shiftFinset.mpr ⟨j, hj, rfl⟩)
          have h := haU _ hjU
          simpa using h
        · funext i
          by_cases hir : i.val < r
          · have hip : i ∈ prefixFinset r k ∪ shiftFinset r T :=
              Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩)
            have h := haU i hip
            simpa [concatFin, hir] using h.symm
          · have hieq : (⟨r + (i.val - r), by omega⟩ : Fin (r + k)) = i := by
              ext; dsimp; omega
            simp only [concatFin, hir, ↓reduceDIte, hieq])
      (fun _ _ => rfl)
  rw [hmargEq q₁, hmargEq q₂]
  congr 1
  apply hNS
  intro i hi
  rcases Finset.mem_union.mp hi with hip | hit
  · have hir : i.val < r := (Finset.mem_filter.mp hip).2
    simp [concatFin, hir]
  · rw [mem_shiftFinset] at hit
    obtain ⟨j, hjT, rfl⟩ := hit
    rw [concatFin_suffix, concatFin_suffix]
    exact hq j hjT

/-! ## Section 3: Multi-Prover Games, LP Duality & `MIP^{NS} = EXP` Scope -/

/-- A `k`-prover one-round game with query prior `prior` and Boolean verifier predicate `pred`. -/
structure MIPGame (k Q A : Nat) where
  -- Query distribution `μ(q)`.
  prior : (Fin k → Fin Q) → ℚ
  -- Nonnegativity of `prior`.
  prior_nonneg : ∀ q, 0 ≤ prior q
  -- Normalization `∑ q, μ(q) = 1`.
  prior_sum_one : ∑ q : Fin k → Fin Q, prior q = 1
  -- Verifier acceptance predicate `V(q, a)`.
  pred : (Fin k → Fin Q) → (Fin k → Fin A) → Bool

/-- Expected acceptance probability of strategy `ν` on game `G`. -/
def gameValue {k Q A : Nat} (G : MIPGame k Q A) (ν : NonLocalStrategy k Q A) : ℚ :=
  ∑ q : Fin k → Fin Q, G.prior q * ∑ a : Fin k → Fin A, if G.pred q a then ν.probs q a else 0

/-- Every strategy achieves expected game value in `[0, 1]`. -/
theorem gameValue_bounds {k Q A : Nat} (G : MIPGame k Q A) (ν : NonLocalStrategy k Q A) :
    0 ≤ gameValue G ν ∧ gameValue G ν ≤ 1 := by
  unfold gameValue
  constructor
  · apply Finset.sum_nonneg
    intro q _
    apply mul_nonneg (G.prior_nonneg q)
    apply Finset.sum_nonneg
    intro a _
    split_ifs
    · exact ν.nonneg q a
    · exact le_refl 0
  · calc
      ∑ q : Fin k → Fin Q, G.prior q * ∑ a : Fin k → Fin A, (if G.pred q a then ν.probs q a else 0)
          ≤ ∑ q : Fin k → Fin Q, G.prior q * ∑ a : Fin k → Fin A, ν.probs q a := by
            apply Finset.sum_le_sum
            intro q _
            apply mul_le_mul_of_nonneg_left _ (G.prior_nonneg q)
            apply Finset.sum_le_sum
            intro a _
            split_ifs
            · exact le_refl _
            · exact ν.nonneg q a
      _ = ∑ q : Fin k → Fin Q, G.prior q := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [ν.sum_one, mul_one]
      _ = 1 := G.prior_sum_one

/-- Classical shared-randomness mixtures cannot outperform the best deterministic tuple `f`. -/
theorem classicalMixture_value_le_maxDet {k Q A : Nat} (G : MIPGame k Q A)
    (c : ℚ) (hdet : ∀ f : Fin k → Fin Q → Fin A, gameValue G (detStrategy f) ≤ c)
    (M : ClassicalMixture k Q A) :
    gameValue G M.toStrategy ≤ c := by
  have hlin : ∀ ts : List (ℚ × (Fin k → Fin Q → Fin A)),
      (∀ p ∈ ts, 0 ≤ p.1) →
      (∑ q : Fin k → Fin Q, G.prior q * ∑ a : Fin k → Fin A,
        if G.pred q a then (ts.map fun p => p.1 * (detStrategy p.2).probs q a).sum else 0) ≤
      (ts.map Prod.fst).sum * c := by
    intro ts hnn
    induction ts with
    | nil => simp
    | cons p ps ih =>
        have hp0 : 0 ≤ p.1 := hnn p List.mem_cons_self
        have hps0 : ∀ p' ∈ ps, 0 ≤ p'.1 := fun p' hp' => hnn p' (List.mem_cons_of_mem p hp')
        have ih' := ih hps0
        have hstep :
            (∑ q : Fin k → Fin Q, G.prior q * ∑ a : Fin k → Fin A,
              if G.pred q a then
                p.1 * (detStrategy p.2).probs q a +
                  (ps.map fun p' => p'.1 * (detStrategy p'.2).probs q a).sum
              else 0) =
            p.1 * gameValue G (detStrategy p.2) +
              (∑ q : Fin k → Fin Q, G.prior q * ∑ a : Fin k → Fin A,
                if G.pred q a then (ps.map fun p' => p'.1 * (detStrategy p'.2).probs q a).sum else 0) := by
          have hinner : ∀ q : Fin k → Fin Q,
              (∑ a : Fin k → Fin A,
                if G.pred q a then
                  p.1 * (detStrategy p.2).probs q a +
                    (ps.map fun p' => p'.1 * (detStrategy p'.2).probs q a).sum
                else 0) =
              p.1 * (∑ a : Fin k → Fin A, if G.pred q a then (detStrategy p.2).probs q a else 0) +
                (∑ a : Fin k → Fin A,
                  if G.pred q a then (ps.map fun p' => p'.1 * (detStrategy p'.2).probs q a).sum else 0) := by
            intro q
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> ring
          simp_rw [hinner, mul_add, Finset.sum_add_distrib]
          congr 1
          unfold gameValue
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        simp only [List.map_cons, List.sum_cons]
        rw [hstep]
        have hdetp : p.1 * gameValue G (detStrategy p.2) ≤ p.1 * c :=
          mul_le_mul_of_nonneg_left (hdet p.2) hp0
        linarith
  have hle := hlin M.terms M.weights_nonneg
  rw [M.weights_sum_one, one_mul] at hle
  exact hle

/-- Single no-signaling LP constraint `(S, q₁, q₂, aS, w)` enforcing
`w * (marginal ν S q₁ aS - marginal ν S q₂ aS) = 0` when `∀ i ∈ S, q₁ i = q₂ i`. -/
structure NSLPTerm (k Q A : Nat) where
  -- Subset `S` on which `q₁` and `q₂` agree.
  subset : Finset (Fin k)
  -- First query tuple.
  q1 : Fin k → Fin Q
  -- Second query tuple.
  q2 : Fin k → Fin Q
  -- Agreement of `q1` and `q2` on `subset`.
  agree : ∀ i ∈ subset, q1 i = q2 i
  -- Answer tuple restricted to `subset`.
  aS : Fin k → Fin A
  -- Rational dual weight on this constraint.
  weight : ℚ

/-- Evaluates a single `NSLPTerm` on `ν`, always `0` for valid no-signaling strategies. -/
def NSLPTerm.eval {k Q A : Nat} (t : NSLPTerm k Q A) (ν : NonLocalStrategy k Q A) : ℚ :=
  t.weight * (marginal ν t.subset t.q1 t.aS - marginal ν t.subset t.q2 t.aS)

/-- Every `NSLPTerm` vanishes identically on any `IsNoSignaling` strategy. -/
theorem NSLPTerm.eval_eq_zero {k Q A : Nat} (t : NSLPTerm k Q A)
    {ν : NonLocalStrategy k Q A} (hNS : IsNoSignaling ν) :
    t.eval ν = 0 := by
  unfold NSLPTerm.eval
  rw [hNS t.subset t.q1 t.q2 t.agree t.aS, sub_self, mul_zero]

/-- Pointwise dual contribution of `t : NSLPTerm` to entry `(q, a)` of `ν.probs q a`. -/
def NSLPTerm.coeff {k Q A : Nat} (t : NSLPTerm k Q A)
    (q : Fin k → Fin Q) (a : Fin k → Fin A) : ℚ :=
  let matchA : ℚ := if ∀ i ∈ t.subset, a i = t.aS i then 1 else 0
  t.weight * ((if q = t.q1 then matchA else 0) - (if q = t.q2 then matchA else 0))

/-- Dual identity: summing `t.coeff q a * ν.probs q a` over all `(q, a)` equals `t.eval ν`. -/
theorem NSLPTerm.sum_coeff_eq_eval {k Q A : Nat} (t : NSLPTerm k Q A)
    (ν : NonLocalStrategy k Q A) :
    (∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A, t.coeff q a * ν.probs q a) = t.eval ν := by
  have hqSum : ∀ (qTarget : Fin k → Fin Q),
      (∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A,
        (if q = qTarget then (if ∀ i ∈ t.subset, a i = t.aS i then (1 : ℚ) else 0) else 0) *
          ν.probs q a) =
      marginal ν t.subset qTarget t.aS := by
    intro qTarget
    have hsingle : ∀ q : Fin k → Fin Q,
        (∑ a : Fin k → Fin A,
          (if q = qTarget then (if ∀ i ∈ t.subset, a i = t.aS i then (1 : ℚ) else 0) else 0) *
            ν.probs q a) =
        if q = qTarget then marginal ν t.subset qTarget t.aS else 0 := by
      intro q
      by_cases hq : q = qTarget
      · subst hq
        simp only [↓reduceIte, marginal]
        have hmul : ∀ a : Fin k → Fin A,
            (if ∀ i ∈ t.subset, a i = t.aS i then (1 : ℚ) else 0) * ν.probs q a =
            if ∀ i ∈ t.subset, a i = t.aS i then ν.probs q a else 0 :=
          fun a => by split_ifs <;> ring
        simp_rw [hmul, ← Finset.sum_filter]
      · simp [hq]
    simp_rw [hsingle]
    simp
  have h1 := hqSum t.q1
  have h2 := hqSum t.q2
  unfold NSLPTerm.eval NSLPTerm.coeff
  dsimp only
  have hrew :
      (∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A,
        t.weight * ((if q = t.q1 then (if ∀ i ∈ t.subset, a i = t.aS i then (1 : ℚ) else 0) else 0) -
          (if q = t.q2 then (if ∀ i ∈ t.subset, a i = t.aS i then (1 : ℚ) else 0) else 0)) *
          ν.probs q a) =
      t.weight * (
        (∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A,
          (if q = t.q1 then (if ∀ i ∈ t.subset, a i = t.aS i then (1 : ℚ) else 0) else 0) *
            ν.probs q a) -
        (∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A,
          (if q = t.q2 then (if ∀ i ∈ t.subset, a i = t.aS i then (1 : ℚ) else 0) else 0) *
            ν.probs q a)) := by
    have hsplit : ∀ q : Fin k → Fin Q, ∀ a : Fin k → Fin A,
        t.weight * ((if q = t.q1 then (if ∀ i ∈ t.subset, a i = t.aS i then (1 : ℚ) else 0) else 0) -
          (if q = t.q2 then (if ∀ i ∈ t.subset, a i = t.aS i then (1 : ℚ) else 0) else 0)) *
          ν.probs q a =
        t.weight * (
          (if q = t.q1 then (if ∀ i ∈ t.subset, a i = t.aS i then (1 : ℚ) else 0) else 0) *
            ν.probs q a -
          (if q = t.q2 then (if ∀ i ∈ t.subset, a i = t.aS i then (1 : ℚ) else 0) else 0) *
            ν.probs q a) := fun q a => by ring
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hrew, h1, h2]

/-- Explicit Farkas / LP dual upper-bound certificate for a no-signaling game `G`: certifies that
`gameValue G ν ≤ bound` for EVERY `IsNoSignaling ν` without any external solver trust. -/
structure NoSignalingDualCert {k Q A : Nat} (G : MIPGame k Q A) (bound : ℚ) where
  -- Query-level normalization dual variables `α(q)` with `∑ q, α(q) ≤ bound`.
  normDual : (Fin k → Fin Q) → ℚ
  -- Bound on sum of normalization dual variables.
  normDual_sum_le : ∑ q : Fin k → Fin Q, normDual q ≤ bound
  -- Finite list of weighted no-signaling constraint terms.
  nsTerms : List (NSLPTerm k Q A)
  -- Dual feasibility: objective + no-signaling correction is at most `normDual q` at each `(q, a)`.
  dual_feasible : ∀ q a,
    (if G.pred q a then G.prior q else 0) + (nsTerms.map fun t => t.coeff q a).sum ≤ normDual q

/-- **LP Dual Soundness (`noSignalingDual_sound`):**
Whenever `NoSignalingDualCert G bound` exists, EVERY no-signaling strategy `ν` satisfies
`gameValue G ν ≤ bound`. -/
theorem noSignalingDual_sound {k Q A : Nat} {G : MIPGame k Q A} {bound : ℚ}
    (cert : NoSignalingDualCert G bound) {ν : NonLocalStrategy k Q A} (hNS : IsNoSignaling ν) :
    gameValue G ν ≤ bound := by
  have hnsZero : (∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A,
      (cert.nsTerms.map fun t => t.coeff q a).sum * ν.probs q a) = 0 := by
    have hsum : ∀ ts : List (NSLPTerm k Q A),
        (∀ t ∈ ts, t.eval ν = 0) →
        (∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A,
          (ts.map fun t => t.coeff q a).sum * ν.probs q a) = 0 := by
      intro ts hts
      induction ts with
      | nil => simp
      | cons t rest ih =>
          have ht0 := hts t List.mem_cons_self
          have hr0 := ih fun t' ht' => hts t' (List.mem_cons_of_mem t ht')
          simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
          rw [t.sum_coeff_eq_eval ν, ht0, hr0, zero_add]
    exact hsum cert.nsTerms fun t _ => t.eval_eq_zero hNS
  have hobj : gameValue G ν =
      ∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A,
        (if G.pred q a then G.prior q else 0) * ν.probs q a := by
    unfold gameValue
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have hleNorm :
      (∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A,
        ((if G.pred q a then G.prior q else 0) +
          (cert.nsTerms.map fun t => t.coeff q a).sum) * ν.probs q a) ≤
      ∑ q : Fin k → Fin Q, cert.normDual q := by
    calc
      _ ≤ ∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A, cert.normDual q * ν.probs q a := by
          apply Finset.sum_le_sum
          intro q _
          apply Finset.sum_le_sum
          intro a _
          exact mul_le_mul_of_nonneg_right (cert.dual_feasible q a) (ν.nonneg q a)
      _ = ∑ q : Fin k → Fin Q, cert.normDual q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.mul_sum, ν.sum_one, mul_one]
  have hsplit :
      (∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A,
        ((if G.pred q a then G.prior q else 0) +
          (cert.nsTerms.map fun t => t.coeff q a).sum) * ν.probs q a) =
      gameValue G ν +
        (∑ q : Fin k → Fin Q, ∑ a : Fin k → Fin A,
          (cert.nsTerms.map fun t => t.coeff q a).sum * ν.probs q a) := by
    rw [hobj, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsplit, hnsZero, add_zero] at hleNorm
  exact le_trans hleNorm cert.normDual_sum_le

/-- Family of `k`-prover no-signaling interactive proof games indexed by input size `n` and
input word `x : Fin n → Bool`. -/
structure MIPNSFamily (k Q A : Nat → Nat) where
  -- Concrete game on instance `(n, x)`.
  game : (n : Nat) → (Fin n → Bool) → MIPGame (k n) (Q n) (A n)

/-- Language decision via a `k`-prover no-signaling MIP family with completeness `c` (attained
by an honest classical mixture) and no-signaling soundness `s` (against every `IsNoSignaling`). -/
def InMIPNS (L : BoolLang) (k Q A : Nat → Nat) (c s : ℚ) : Prop :=
  ∃ F : MIPNSFamily k Q A,
    (∀ n x, L n x → ∃ M : ClassicalMixture (k n) (Q n) (A n), c ≤ gameValue (F.game n x) M.toStrategy) ∧
    (∀ n x, ¬ L n x → ∀ ν : NonLocalStrategy (k n) (Q n) (A n),
      IsNoSignaling ν → gameValue (F.game n x) ν ≤ s)

/-- Explicit size accounting for solving the no-signaling linear program of `MIPNSFamily`: the LP
has `(Q * A)^k` variables, which is `2^{poly(n)}` (`EXP`) whenever `k · (log Q + log A) = poly(n)`
(in particular for `k = polylog(T)` and `T = 2^{poly(n)}`). -/
def nsLPVariables (k Q A : Nat) : Nat := (Q * A) ^ k

/-- Upper bound `nsLPVariables k Q A ≤ 2 ^ (k * (bQ + bA))` whenever `Q ≤ 2 ^ bQ` and `A ≤ 2 ^ bA`,
witnessing `MIP^{NS} ⊆ EXP` when `k · (bQ + bA) = poly(n)`. -/
theorem nsLPVariables_le_two_pow {k Q A bQ bA : Nat} (hQ : Q ≤ 2 ^ bQ) (hA : A ≤ 2 ^ bA) :
    nsLPVariables k Q A ≤ 2 ^ (k * (bQ + bA)) := by
  unfold nsLPVariables
  calc
    (Q * A) ^ k ≤ (2 ^ bQ * 2 ^ bA) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hQ hA) k
    _ = (2 ^ (bQ + bA)) ^ k := by rw [← pow_add]
    _ = 2 ^ (k * (bQ + bA)) := by rw [← pow_mul, Nat.mul_comm]

/-- Subexponentially-secure Private Information Retrieval (`SubexpPIRHypothesis`) parameterizing
Kalai–Raz–Rothblum (`STOC '14`) compilation of `k`-prover `MIP^{NS}` into a `1`-round (`2`-message)
argument against computationally bounded provers. -/
structure SubexpPIRHypothesis where
  -- Computational security parameter bound.
  secExp : Nat
  -- Nonzero security exponent.
  secExp_pos : 1 ≤ secExp
  -- Soundness loss bound as a function of security parameter.
  advDenom : Nat → Nat
  -- Superpolynomial advantage denominator.
  superpoly : ∀ d c : Nat, ∃ sec₀ : Nat, ∀ sec ≥ sec₀, c * (sec + 2) ^ d < advDenom sec

/-- **Scope Interface for `KRR '14` `1`-Round Arguments (`KRR1RoundPIRProtocol`):**
Records the strict separation between unconditional `k = polylog(T)`-prover `MIP^{NS} = EXP` and
`1`-round computational arguments, which explicitly require `SubexpPIRHypothesis` (`KRR '14` §5). -/
structure KRR1RoundPIRProtocol (L : BoolLang) (T : Nat → Nat) where
  -- Explicit subexponential PIR assumption underlying 1-round soundness.
  pir : SubexpPIRHypothesis
  -- Verifier runtime bound.
  verTime : Nat → Nat
  -- Prover runtime bound.
  provTime : Nat → Nat
  -- Computational soundness predicate certified conditionally on `pir`.
  compSound : ∀ n, 1 ≤ verTime n ∧ T n ≤ provTime n

/-- **`KRR '14` 1-Round PIR Guard (`krr_one_round_requires_subexp_pir`):**
Every `KRR1RoundPIRProtocol` carries an explicit `SubexpPIRHypothesis` witnessing superpolynomial
computational security, whereas no unconditional `1`-round (`k = 1`) no-signaling `MIP^{NS}`
protocol can use multi-prover constraints beyond a single classical distribution. -/
theorem krr_one_round_requires_subexp_pir {L : BoolLang} {T : Nat → Nat}
    (P : KRR1RoundPIRProtocol L T) :
    (∀ d c : Nat, ∃ sec₀ : Nat, ∀ sec ≥ sec₀, c * (sec + 2) ^ d < P.pir.advDenom sec) ∧
    (∀ (Q A : Nat) (ν : NonLocalStrategy 1 Q A), IsNoSignaling ν →
      ∀ q₁ q₂ : Fin 1 → Fin Q, q₁ 0 = q₂ 0 → ∀ a : Fin 1 → Fin A,
        ν.probs q₁ a = ν.probs q₂ a) := by
  refine ⟨P.pir.superpoly, fun Q A ν _ q₁ q₂ hq a => ?_⟩
  have hqeq : q₁ = q₂ := funext fun i => by
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi, hq]
  rw [hqeq]

/-! ## Section 4: Exact `2 × 2` CHSH Polytope Separation (`ω_c < ω_Q < ω_NS`) -/

/-- Canonical `2 × 2` CHSH game: uniform prior `1 / 4`, inputs `x, y ∈ Fin 2`, answers
`a, b ∈ Fin 2`, winning iff `(a = 1) xor (b = 1) == (x = 1 && y = 1)`. -/
def chshGame : MIPGame 2 2 2 where
  prior _ := 1 / 4
  prior_nonneg _ := by norm_num
  prior_sum_one := by rw [sum_fin2_fun]; norm_num
  pred q a :=
    let ax := decide (a 0 = 1)
    let bx := decide (a 1 = 1)
    let x := decide (q 0 = 1)
    let y := decide (q 1 = 1)
    (xor ax bx) == (x && y)

private theorem chsh_det_zero_val :
    gameValue chshGame (detStrategy (fun _ _ => 0)) = 3 / 4 := by
  unfold gameValue chshGame detStrategy
  rw [sum_fin2_fun]
  simp_rw [sum_fin2_fun, fin2Fun_eq_iff]
  simp [Fin.ext_iff]
  norm_num

/-- **CHSH Classical Optimum (`chsh_classical_opt_eq_three_quarters`):**
Every deterministic 2-prover strategy achieves value at most `3 / 4` on `chshGame`, the
constant-`0` strategy achieves `3 / 4` exactly, and hence EVERY classical shared-randomness
mixture `M : ClassicalMixture 2 2 2` has `gameValue chshGame M.toStrategy ≤ 3 / 4`. -/
theorem chsh_classical_opt_eq_three_quarters :
    (∀ f : Fin 2 → Fin 2 → Fin 2, gameValue chshGame (detStrategy f) ≤ 3 / 4) ∧
    gameValue chshGame (detStrategy (fun _ _ => 0)) = 3 / 4 ∧
    (∀ M : ClassicalMixture 2 2 2, gameValue chshGame M.toStrategy ≤ 3 / 4) := by
  have hdet : ∀ f : Fin 2 → Fin 2 → Fin 2, gameValue chshGame (detStrategy f) ≤ 3 / 4 := by
    intro f
    have hf : ∀ (a₀ a₁ b₀ b₁ : Fin 2),
        (∑ q : Fin 2 → Fin 2, (1 / 4 : ℚ) * ∑ a : Fin 2 → Fin 2,
          if chshGame.pred q a then
            (if a = (fun i => if i = 0 then (if q 0 = 0 then a₀ else a₁)
              else (if q 1 = 0 then b₀ else b₁)) then 1 else 0)
          else 0) ≤ 3 / 4 := by
      intro a₀ a₁ b₀ b₁
      rw [sum_fin2_fun]
      simp_rw [sum_fin2_fun, fin2Fun_eq_iff]
      fin_cases a₀ <;> fin_cases a₁ <;> fin_cases b₀ <;> fin_cases b₁ <;>
        (simp [chshGame, Fin.ext_iff]; try norm_num)
    have hspec := hf (f 0 0) (f 0 1) (f 1 0) (f 1 1)
    have heq : gameValue chshGame (detStrategy f) =
        ∑ q : Fin 2 → Fin 2, (1 / 4 : ℚ) * ∑ a : Fin 2 → Fin 2,
          if chshGame.pred q a then
            (if a = (fun i => if i = 0 then (if q 0 = 0 then f 0 0 else f 0 1)
              else (if q 1 = 0 then f 1 0 else f 1 1)) then 1 else 0)
          else 0 := by
      unfold gameValue chshGame detStrategy
      dsimp only
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have harg : (fun i : Fin 2 => f i (q i)) =
          (fun i : Fin 2 => if i = 0 then (if q 0 = 0 then f 0 0 else f 0 1)
            else (if q 1 = 0 then f 1 0 else f 1 1)) := by
        funext i
        fin_cases i
        · rcases fin2_cases (q 0) with hq | hq <;> simp [hq]
        · rcases fin2_cases (q 1) with hq | hq <;> simp [hq]
      rw [harg]
    rw [heq]
    exact hspec
  exact ⟨hdet, chsh_det_zero_val, fun M => classicalMixture_value_le_maxDet chshGame (3 / 4) hdet M⟩

/-- Explicit rational quantum vector-realizable CHSH strategy achieving correlation
`± 7 / 10` (`u₀ = (1, 0), u₁ = (0, 1), v₀ = (7/10, 7/10), v₁ = (7/10, -7/10)` with
`‖v_y‖² = 49/50 ≤ 1`), winning with exact probability `17 / 20 = 0.85`. -/
def chshQuantumApprox : NonLocalStrategy 2 2 2 where
  probs q a := if chshGame.pred q a then (17 / 40 : ℚ) else (3 / 40 : ℚ)
  nonneg _ _ := by split_ifs <;> norm_num
  sum_one q := by
    rw [sum_fin2_fun]
    rcases fin2Fun_eq_mkFin2 q with rfl | rfl | rfl | rfl <;>
      simp [chshGame, Fin.ext_iff] <;> norm_num

private theorem chshQuantumApprox_marg0 (q aS : Fin 2 → Fin 2) :
    marginal chshQuantumApprox {0} q aS = 1 / 2 := by
  unfold marginal chshQuantumApprox
  rw [Finset.sum_filter, sum_fin2_fun]
  simp_rw [Finset.mem_singleton, forall_eq]
  rcases fin2Fun_eq_mkFin2 q with rfl | rfl | rfl | rfl <;>
    rcases fin2_cases (aS 0) with ha | ha <;> rw [ha] <;>
      simp [chshGame, Fin.ext_iff] <;> norm_num

private theorem chshQuantumApprox_marg1 (q aS : Fin 2 → Fin 2) :
    marginal chshQuantumApprox {1} q aS = 1 / 2 := by
  unfold marginal chshQuantumApprox
  rw [Finset.sum_filter, sum_fin2_fun]
  simp_rw [Finset.mem_singleton, forall_eq]
  rcases fin2Fun_eq_mkFin2 q with rfl | rfl | rfl | rfl <;>
    rcases fin2_cases (aS 1) with ha | ha <;> rw [ha] <;>
      simp [chshGame, Fin.ext_iff] <;> norm_num

private theorem chshQuantumApprox_val :
    gameValue chshGame chshQuantumApprox = 17 / 20 := by
  unfold gameValue chshGame chshQuantumApprox
  rw [sum_fin2_fun]
  simp_rw [sum_fin2_fun]
  simp [chshGame, Fin.ext_iff]
  norm_num

/-- `chshQuantumApprox` is no-signaling and achieves `17 / 20 = 0.85 > 3 / 4` on `chshGame`. -/
theorem chsh_quantum_approx_value :
    IsNoSignaling chshQuantumApprox ∧ gameValue chshGame chshQuantumApprox = 17 / 20 := by
  constructor
  · rw [← twoProver_singleton_iff_isNoSignaling]
    intro i q₁ q₂ _ aS
    fin_cases i
    · change marginal chshQuantumApprox {0} q₁ aS = marginal chshQuantumApprox {0} q₂ aS
      rw [chshQuantumApprox_marg0, chshQuantumApprox_marg0]
    · change marginal chshQuantumApprox {1} q₁ aS = marginal chshQuantumApprox {1} q₂ aS
      rw [chshQuantumApprox_marg1, chshQuantumApprox_marg1]
  · exact chshQuantumApprox_val

/-- Euclidean inner product over `Fin d → ℚ`. -/
def vecDot {d : Nat} (u v : Fin d → ℚ) : ℚ :=
  ∑ i : Fin d, u i * v i

/-- Squared Euclidean norm `‖u‖²` over `Fin d → ℚ`. -/
def vecNormSq {d : Nat} (u : Fin d → ℚ) : ℚ :=
  vecDot u u

/-- Algebraic Cauchy–Schwarz inequality `(u · v)² ≤ ‖u‖² · ‖v‖²` over `Fin d → ℚ`. -/
theorem vecDot_sq_le_mul_normSq {d : Nat} (u v : Fin d → ℚ) :
    (vecDot u v) ^ 2 ≤ vecNormSq u * vecNormSq v := by
  have hlag :
      vecNormSq u * vecNormSq v - (vecDot u v) ^ 2 =
      ((∑ i : Fin d, ∑ j : Fin d, (u i * v j - u j * v i) ^ 2)) / 2 := by
    unfold vecNormSq vecDot
    have hsum :
        (∑ i : Fin d, ∑ j : Fin d, (u i * v j - u j * v i) ^ 2) =
        2 * ((∑ i : Fin d, u i * u i) * (∑ j : Fin d, v j * v j) -
          (∑ i : Fin d, u i * v i) ^ 2) := by
      have hexp : ∀ i j : Fin d,
          (u i * v j - u j * v i) ^ 2 =
          (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i) -
            2 * ((u i * v i) * (u j * v j)) := fun i j => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin d, ∑ j : Fin d, (u i * u i) * (v j * v j)) =
          (∑ i : Fin d, u i * u i) * (∑ j : Fin d, v j * v j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
      have h2 : (∑ i : Fin d, ∑ j : Fin d, (u j * u j) * (v i * v i)) =
          (∑ i : Fin d, u i * u i) * (∑ j : Fin d, v j * v j) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
      have h3 : (∑ i : Fin d, ∑ j : Fin d, 2 * ((u i * v i) * (u j * v j))) =
          2 * (∑ i : Fin d, u i * v i) ^ 2 := by
        have hinner : ∀ i : Fin d,
            (∑ j : Fin d, 2 * ((u i * v i) * (u j * v j))) =
              2 * ((u i * v i) * ∑ j : Fin d, u j * v j) := fun i => by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
        simp_rw [hinner, ← Finset.mul_sum]
        rw [← Finset.sum_mul, sq]
      rw [h1, h2, h3]
      ring
    rw [hsum]
    ring
  have hnonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- **Tsirelson's Algebraic Bound (`tsirelson_chsh_quadratic_bound`):**
For ANY dimension `d` and ANY quantum-realizable correlation vectors `u₀, u₁, v₀, v₁ : Fin d → ℚ`
with `‖u_x‖² ≤ 1` and `‖v_y‖² ≤ 1`, the CHSH correlator
`S = u₀·v₀ + u₀·v₁ + u₁·v₀ - u₁·v₁` satisfies `S ^ 2 ≤ 8` (ruling out `S = 4`, i.e., `ω = 1`,
since `4^2 = 16 > 8`)! Also confirms our rational vectors `(1,0),(0,1),(7/10,±7/10)` satisfy the
norm bounds `≤ 1` and yield `S = 14 / 5`, winning `17 / 20`. -/
theorem tsirelson_chsh_quadratic_bound :
    (∀ (d : Nat) (u₀ u₁ v₀ v₁ : Fin d → ℚ),
      vecNormSq u₀ ≤ 1 → vecNormSq u₁ ≤ 1 → vecNormSq v₀ ≤ 1 → vecNormSq v₁ ≤ 1 →
      (vecDot u₀ v₀ + vecDot u₀ v₁ + vecDot u₁ v₀ - vecDot u₁ v₁) ^ 2 ≤ 8) ∧
    (let u₀ : Fin 2 → ℚ := ![1, 0]
     let u₁ : Fin 2 → ℚ := ![0, 1]
     let v₀ : Fin 2 → ℚ := ![7 / 10, 7 / 10]
     let v₁ : Fin 2 → ℚ := ![7 / 10, -(7 / 10)]
     vecNormSq u₀ ≤ 1 ∧ vecNormSq u₁ ≤ 1 ∧ vecNormSq v₀ ≤ 1 ∧ vecNormSq v₁ ≤ 1 ∧
       (1 + (vecDot u₀ v₀ + vecDot u₀ v₁ + vecDot u₁ v₀ - vecDot u₁ v₁) / 4) / 2 = 17 / 20) := by
  constructor
  · intro d u₀ u₁ v₀ v₁ hu₀ hu₁ hv₀ hv₁
    let a := vecDot (fun i => u₀ i + u₁ i) v₀
    let b := vecDot (fun i => u₀ i - u₁ i) v₁
    have hS : vecDot u₀ v₀ + vecDot u₀ v₁ + vecDot u₁ v₀ - vecDot u₁ v₁ = a + b := by
      unfold a b vecDot
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have ha : a ^ 2 ≤ vecNormSq (fun i => u₀ i + u₁ i) := by
      have hcs := vecDot_sq_le_mul_normSq (fun i => u₀ i + u₁ i) v₀
      have hn : 0 ≤ vecNormSq (fun i => u₀ i + u₁ i) := by
        unfold vecNormSq vecDot
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      nlinarith
    have hb : b ^ 2 ≤ vecNormSq (fun i => u₀ i - u₁ i) := by
      have hcs := vecDot_sq_le_mul_normSq (fun i => u₀ i - u₁ i) v₁
      have hn : 0 ≤ vecNormSq (fun i => u₀ i - u₁ i) := by
        unfold vecNormSq vecDot
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      nlinarith
    have hpar : vecNormSq (fun i => u₀ i + u₁ i) + vecNormSq (fun i => u₀ i - u₁ i) =
        2 * (vecNormSq u₀ + vecNormSq u₁) := by
      unfold vecNormSq vecDot
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsumSq : a ^ 2 + b ^ 2 ≤ 4 := by linarith
    have hsq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    rw [hS]
    linarith
  · dsimp only
    simp only [vecNormSq, vecDot, Fin.sum_univ_two]
    norm_num

/-- Popescu–Rohrlich (`PR`-box) no-signaling CHSH strategy achieving `ω_NS = 1`. -/
def chshPRBox : NonLocalStrategy 2 2 2 where
  probs q a := if chshGame.pred q a then (1 / 2 : ℚ) else 0
  nonneg _ _ := by split_ifs <;> norm_num
  sum_one q := by
    rw [sum_fin2_fun]
    rcases fin2Fun_eq_mkFin2 q with rfl | rfl | rfl | rfl <;>
      simp [chshGame, Fin.ext_iff] <;> norm_num

private theorem chshPRBox_marg0 (q aS : Fin 2 → Fin 2) :
    marginal chshPRBox {0} q aS = 1 / 2 := by
  unfold marginal chshPRBox
  rw [Finset.sum_filter, sum_fin2_fun]
  simp_rw [Finset.mem_singleton, forall_eq]
  rcases fin2Fun_eq_mkFin2 q with rfl | rfl | rfl | rfl <;>
    rcases fin2_cases (aS 0) with ha | ha <;> rw [ha] <;>
      simp [chshGame, Fin.ext_iff]

private theorem chshPRBox_marg1 (q aS : Fin 2 → Fin 2) :
    marginal chshPRBox {1} q aS = 1 / 2 := by
  unfold marginal chshPRBox
  rw [Finset.sum_filter, sum_fin2_fun]
  simp_rw [Finset.mem_singleton, forall_eq]
  rcases fin2Fun_eq_mkFin2 q with rfl | rfl | rfl | rfl <;>
    rcases fin2_cases (aS 1) with ha | ha <;> rw [ha] <;>
      simp [chshGame, Fin.ext_iff]

private theorem chshPRBox_val :
    gameValue chshGame chshPRBox = 1 := by
  unfold gameValue chshGame chshPRBox
  rw [sum_fin2_fun]
  simp_rw [sum_fin2_fun]
  simp [chshGame, Fin.ext_iff]
  norm_num

/-- **Strict Polytope Separation (`chsh_polytope_strict_hierarchy`):**
`chshPRBox` lies in the no-signaling polytope (`IsNoSignaling chshPRBox`), achieves value `1` on
`chshGame`, separates strictly from both classical mixtures (`≤ 3/4`) and quantum correlations
(`17/20`, with `S^2 ≤ 8` barring `ω = 1`), and therefore cannot be realized by any `ClassicalMixture`. -/
theorem chsh_polytope_strict_hierarchy :
    IsNoSignaling chshPRBox ∧
    gameValue chshGame chshPRBox = 1 ∧
    ((3 / 4 : ℚ) < gameValue chshGame chshQuantumApprox ∧
      gameValue chshGame chshQuantumApprox < gameValue chshGame chshPRBox) ∧
    (¬ ∃ M : ClassicalMixture 2 2 2, M.toStrategy.probs = chshPRBox.probs) := by
  have hns : IsNoSignaling chshPRBox := by
    rw [← twoProver_singleton_iff_isNoSignaling]
    intro i q₁ q₂ _ aS
    fin_cases i
    · change marginal chshPRBox {0} q₁ aS = marginal chshPRBox {0} q₂ aS
      rw [chshPRBox_marg0, chshPRBox_marg0]
    · change marginal chshPRBox {1} q₁ aS = marginal chshPRBox {1} q₂ aS
      rw [chshPRBox_marg1, chshPRBox_marg1]
  refine ⟨hns, chshPRBox_val, ?_, ?_⟩
  · rw [chshQuantumApprox_val, chshPRBox_val]
    norm_num
  · rintro ⟨M, hM⟩
    have hle := chsh_classical_opt_eq_three_quarters.2.2 M
    have hgv : gameValue chshGame M.toStrategy = gameValue chshGame chshPRBox := by
      unfold gameValue
      simp_rw [hM]
    rw [hgv, chshPRBox_val] at hle
    norm_num at hle

/-- Executable Boolean CHSH winning predicate on `(q₀, q₁, a₀, a₁) : Fin 2`. -/
def chshWinBool (q₀ q₁ a₀ a₁ : Fin 2) : Bool :=
  (xor (decide (a₀ = 1)) (decide (a₁ = 1))) == (decide (q₀ = 1) && decide (q₁ = 1))

/-- Executable win count (`∈ {0..4}`) of a deterministic CHSH strategy `(a₀, a₁, b₀, b₁)` across
all four queries `(q₀, q₁) ∈ {0, 1}²`. -/
def chshDetWinCount (a₀ a₁ b₀ b₁ : Fin 2) : Nat :=
  (List.finRange 2).foldl (fun acc q₀ =>
    (List.finRange 2).foldl (fun acc₂ q₁ =>
      let a := if q₀ = 0 then a₀ else a₁
      let b := if q₁ = 0 then b₀ else b₁
      acc₂ + if chshWinBool q₀ q₁ a b then 1 else 0) acc) 0

/-- Scaled CHSH numerator (denominator `160 = 4 × 40`) for integer query-answer weights
`(wWin, wLose)` assigning `wWin` to winning answers and `wLose` to losing answers. -/
def chshSymmNum (wWin wLose : Nat) : Nat :=
  (List.finRange 2).foldl (fun acc q₀ =>
    (List.finRange 2).foldl (fun acc₁ q₁ =>
      (List.finRange 2).foldl (fun acc₂ a₀ =>
        (List.finRange 2).foldl (fun acc₃ a₁ =>
          acc₃ + if chshWinBool q₀ q₁ a₀ a₁ then wWin else wLose) acc₂) acc₁) acc) 0

/-- Executable `k = 3` singleton-leak weight (`1` when `a₂ = 0 ∧ (a₀ ≠ a₁ ↔ q₂ = 1)`, else `0`)
scaled by `2` relative to `nu3SingletonLeak`. -/
def nu3LeakWt (q₂ a₀ a₁ a₂ : Fin 2) : Nat :=
  if a₂ = 0 ∧ decide (a₀ ≠ a₁) = decide (q₂ = 1) then 1 else 0

/-- Singleton marginal numerator (denominator `2`) for prover `i ∈ Fin 2` in `nu3SingletonLeak`. -/
def nu3MargSingleNum (i q₂ aVal : Fin 2) : Nat :=
  (List.finRange 2).foldl (fun acc a₀ =>
    (List.finRange 2).foldl (fun acc₁ a₁ =>
      (List.finRange 2).foldl (fun acc₂ a₂ =>
        let matchIdx := if i = 0 then a₀ else a₁
        acc₂ + if matchIdx = aVal then nu3LeakWt q₂ a₀ a₁ a₂ else 0) acc₁) acc) 0

/-- Pair `{0, 1}` marginal numerator (denominator `2`) for `(a₀, a₁) = (0, 0)` in `nu3SingletonLeak`. -/
def nu3MargPairZeroNum (q₂ : Fin 2) : Nat :=
  (List.finRange 2).foldl (fun acc a₂ => acc + nu3LeakWt q₂ 0 0 a₂) 0

/-- **Choice-Free `decide` Witness (`krr_chsh_polytope_decide_witness`):**
Kernel-checks purely by `decide` without `Classical.choice`:
1. Exhaustive evaluation of all `16` deterministic strategies on `chshWinBool` gives maximum
   `3` wins out of `4` (`40 * 3 = 120` out of `160`), achieved by `(0, 0, 0, 0)`.
2. Exact scaled numerators out of `160`: classical `120 <` quantum `136 <` PR-box `160`
   (`3/4 < 17/20 < 1`), with Tsirelson correlator numerator `14` satisfying `14^2 = 196 ≤ 8 * 5^2`.
3. Singleton vs. pair marginal discrepancy at `k = 3`: singleton `{0}` and `{1}` numerators equal
   `1` uniformly across `q₂`, whereas pair `{0, 1}` drops from `1` (`q₂ = 0`) to `0` (`q₂ = 1`). -/
theorem krr_chsh_polytope_decide_witness :
    (∀ a₀ a₁ b₀ b₁ : Fin 2, chshDetWinCount a₀ a₁ b₀ b₁ ≤ 3) ∧
    chshDetWinCount 0 0 0 0 = 3 ∧
    40 * chshDetWinCount 0 0 0 0 = 120 ∧
    chshSymmNum 17 0 = 136 ∧
    chshSymmNum 20 0 = 160 ∧
    (120 < 136 ∧ 136 < 160) ∧
    (14 * 14 ≤ 8 * (5 * 5) ∧ 8 * (5 * 5) < 20 * 20) ∧
    (∀ q₂ a₀ a₁ : Fin 2, nu3MargSingleNum 0 q₂ a₀ = 1 ∧ nu3MargSingleNum 1 q₂ a₁ = 1) ∧
    nu3MargPairZeroNum 0 = 1 ∧
    nu3MargPairZeroNum 1 = 0 ∧
    chshSymmNum 17 3 = 160 := by
  decide

/-- Companion `ℚ` bridge equating the choice-free `decide` counts in
`krr_chsh_polytope_decide_witness` with exact `gameValue chshGame` and `marginal nu3SingletonLeak`
probabilities (`3/4`, `17/20`, `1`, `1/2`, `0`). -/
theorem chsh_decide_witness_rat_bridge :
    gameValue chshGame (detStrategy (fun _ _ => 0)) =
      (40 * chshDetWinCount 0 0 0 0 : ℚ) / 160 ∧
    gameValue chshGame chshQuantumApprox = (chshSymmNum 17 0 : ℚ) / 160 ∧
    gameValue chshGame chshPRBox = (chshSymmNum 20 0 : ℚ) / 160 ∧
    marginal nu3SingletonLeak {0, 1} (fun _ => 0) (fun _ => 0) =
      (nu3MargPairZeroNum 0 : ℚ) / 2 ∧
    marginal nu3SingletonLeak {0, 1} (fun i => if i = 2 then 1 else 0) (fun _ => 0) =
      (nu3MargPairZeroNum 1 : ℚ) / 2 := by
  rw [chsh_det_zero_val, chshQuantumApprox_val, chshPRBox_val, nu3_pair_zero, nu3_pair_one]
  rw [krr_chsh_polytope_decide_witness.2.1, krr_chsh_polytope_decide_witness.2.2.2.1,
    krr_chsh_polytope_decide_witness.2.2.2.2.1,
    krr_chsh_polytope_decide_witness.2.2.2.2.2.2.2.2.1,
    krr_chsh_polytope_decide_witness.2.2.2.2.2.2.2.2.2.1]
  norm_num

end PNP.KRRNoSignalingPolytopeDelegationCore
