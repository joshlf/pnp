/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FormulaHomogenizationAndSetMultilitCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Extended Set-Multilinear Formulas, Syntactic Cover Rank, and Raz Theorem 5

This module formalizes **extended set-multilinear formulas (`ExtSMFormula`)**, **syntactic cover
rank (`synRank`)**, the **heavy-level path pigeonhole decomposition**, and **Theorem 5** of
Ran Raz (*STOC* 2010, `doi:10.1145/1806689.1806780`; *J. ACM* **60**(6), Art. 40, 2013,
`doi:10.1145/2535928`):

1. **Order-`r` Tensors & Exact Tensor Rank (`Section 1`):**
   - Defines canonical index pairing `smVar r n : Fin r → Fin n → Fin (r * n)` and block projection
     `smPart r n : Fin (r * n) → Fin r`, order-`r` tensors `OrderRTensor R r n := (Fin r → Fin n) → R`,
     associated set-multilinear polynomial `polyOfTensor A`, and exact `orderRTensorRank A` over
     any commutative semiring `R`.
2. **Extended Set-Multilinear Formulas & `synRank` (`Section 2`):**
   - Extends `SMFormula` with arbitrary set-multilinear tensor leaves `.tensorLeaf B P` charged at
     cover rank `n ^ (B.card - 1)` (`synRank`), proving `hasTensorRankOn_le_synRank` (every valid
     `ExtSMFormula` has tensor rank at most its `synRank`).
3. **Heavy-Level Path Pigeonhole Decomposition (`Section 3`):**
   - Walks from root to a heavy block subset `V` with `|V| ≥ r / 2 ^ (c' + 2)` (whenever
     `2 ^ (c' + 2) ≤ r`), proving by pigeonhole on `leafSize ≤ n ^ c'` (`2 ≤ n`) that at least
     one heavy step drops `leafSize` by strictly less than `n`.
4. **Optimal-Cap Cover Rank & Raz Theorem 5 (`Section 4`):**
   - Defines `smOptRank` capping addition gates by `n ^ (|B| - 1)` and compiles any valid
     `SMFormula` into an equivalent `ExtSMFormula` with `synRank = smOptRank`.
   - Proves by `+`-flattening (`smFlattenAdd`) and convex-entropy exponent decay
     `δ(s, k) = max 1 (k / (4 * s ^ logb n 4))` that every valid `SMFormula` with `s ≤ n ^ c`
     and `2 ≤ n` achieves `orderRTensorRank ≤ (n : ℝ) ^ (r - r / 2 ^ (2 * c + 2))`, and exports
     pure-`Nat` formula-size lower bounds for high-rank tensors.
-/

namespace PNP.ExtendedSetMultilinearSynRankCore

open scoped BigOperators
open PNP.ArithmeticFormulaCentroidBalancingCore
open PNP.FormulaHomogenizationAndSetMultilitCore

/-! ## Section 1: Block Partition (`smVar`, `smPart`), Order-`r` Tensors & Tensor Rank -/

/-- Canonical flat variable index `(p, i) ↦ p * n + i` for block `p : Fin r` and local index
`i : Fin n` inside `Fin (r * n)`. -/
def smVar (r n : Nat) (p : Fin r) (i : Fin n) : Fin (r * n) :=
  ⟨p.1 * n + i.1, by
    have hp : p.1 + 1 ≤ r := p.isLt
    have hi : i.1 < n := i.isLt
    have hmul : (p.1 + 1) * n ≤ r * n := Nat.mul_le_mul_right n hp
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- Block projection `smPart r n idx = idx / n` mapping each `idx : Fin (r * n)` to its block in
`Fin r`. -/
def smPart (r n : Nat) (idx : Fin (r * n)) : Fin r :=
  ⟨idx.1 / n, by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at idx; exact idx.elim0
    · have hlt : idx.1 < n * r := Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm r n)
      exact Nat.div_lt_of_lt_mul hlt⟩

/-- `smPart r n (smVar r n p i) = p`. -/
@[simp] theorem smPart_smVar (r n : Nat) (p : Fin r) (i : Fin n) :
    smPart r n (smVar r n p i) = p := by
  ext
  simp only [smPart, smVar]
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := i.isLt; omega)
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i.isLt,
    Nat.zero_add]

/-- Injectivity of `smVar r n` in both block and index coordinates. -/
theorem smVar_inj {r n : Nat} {p₁ p₂ : Fin r} {i₁ i₂ : Fin n}
    (h : smVar r n p₁ i₁ = smVar r n p₂ i₂) : p₁ = p₂ ∧ i₁ = i₂ := by
  have hp : p₁ = p₂ := by
    have := congrArg (smPart r n) h
    simpa [smPart_smVar] using this
  subst hp
  refine ⟨rfl, ?_⟩
  ext
  have hval := congrArg Fin.val h
  simp only [smVar] at hval
  omega

/-- Every flat variable `idx : Fin (r * n)` equals `smVar r n (smPart r n idx) i` for a unique
local coordinate `i : Fin n`. -/
theorem eq_smVar_of_smPart {r n : Nat} (idx : Fin (r * n)) :
    ∃ i : Fin n, smVar r n (smPart r n idx) i = idx := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by
    subst h0; simp at idx; exact idx.elim0)
  refine ⟨⟨idx.1 % n, Nat.mod_lt _ hn⟩, ?_⟩
  ext
  simp only [smVar, smPart]
  rw [Nat.mul_comm (idx.1 / n) n, Nat.div_add_mod]

/-- Order-`r` tensor of dimension `n × ... × n` over coefficient semiring `R`. -/
abbrev OrderRTensor (R : Type*) (r n : Nat) : Type _ :=
  (Fin r → Fin n) → R

/-- Set-multilinear basis monomial `∏_{p : Fin r} X_{smVar p (f p)}` as a finitely supported
exponent map `Fin (r * n) →₀ Nat`. -/
noncomputable def tensorBasisMonom (r n : Nat) (f : Fin r → Fin n) : Fin (r * n) →₀ Nat :=
  ∑ p : Fin r, Finsupp.single (smVar r n p (f p)) 1

private theorem tensorBasisMonom_apply (r n : Nat) (f : Fin r → Fin n) (p : Fin r) (i : Fin n) :
    tensorBasisMonom r n f (smVar r n p i) = if f p = i then 1 else 0 := by
  unfold tensorBasisMonom
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p]
  · simp only [Finsupp.single_apply]
    by_cases hfi : f p = i
    · simp [hfi]
    · have hne : smVar r n p (f p) ≠ smVar r n p i := fun h => hfi (smVar_inj h).2
      simp [hfi, hne]
  · intro q _ hqp
    simp only [Finsupp.single_apply]
    split_ifs with h
    · exfalso; exact hqp (smVar_inj h).1
    · rfl
  · intro hnot; exact absurd (Finset.mem_univ p) hnot

private theorem tensorBasisMonom_inj {r n : Nat} {f₁ f₂ : Fin r → Fin n}
    (h : tensorBasisMonom r n f₁ = tensorBasisMonom r n f₂) : f₁ = f₂ := by
  funext p
  have h1 := congrFun (congrArg DFunLike.coe h) (smVar r n p (f₁ p))
  simp only [tensorBasisMonom_apply, ↓reduceIte] at h1
  by_contra hne
  have hne' : f₂ p ≠ f₁ p := Ne.symm hne
  simp [hne'] at h1

private theorem prod_X_smVar_eq_monomial {R : Type*} [CommSemiring R] {r n : Nat}
    (f : Fin r → Fin n) :
    (∏ p : Fin r, (MvPolynomial.X (smVar r n p (f p)) : MvPolynomial (Fin (r * n)) R)) =
      MvPolynomial.monomial (tensorBasisMonom r n f) (1 : R) := by
  classical
  change (∏ p ∈ (Finset.univ : Finset (Fin r)),
      MvPolynomial.monomial (Finsupp.single (smVar r n p (f p)) 1) (1 : R)) =
    MvPolynomial.monomial (∑ p ∈ (Finset.univ : Finset (Fin r)),
      Finsupp.single (smVar r n p (f p)) 1) 1
  have hgen : ∀ S : Finset (Fin r),
      (∏ p ∈ S, (MvPolynomial.monomial (Finsupp.single (smVar r n p (f p)) 1) (1 : R))) =
        MvPolynomial.monomial (∑ p ∈ S, Finsupp.single (smVar r n p (f p)) 1) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          MvPolynomial.monomial_mul_monomial, mul_one]
  exact hgen Finset.univ

/-- Formal multivariate polynomial `∑_f A(f) ∏_p X_{p, f(p)}` associated to an order-`r`
tensor `A : OrderRTensor R r n`. -/
noncomputable def polyOfTensor {R : Type*} [CommSemiring R] {r n : Nat}
    (A : OrderRTensor R r n) : MvPolynomial (Fin (r * n)) R :=
  ∑ f : Fin r → Fin n,
    MvPolynomial.C (A f) * ∏ p : Fin r, MvPolynomial.X (smVar r n p (f p))

/-- Coefficient extraction: `(polyOfTensor A).coeff (tensorBasisMonom r n f) = A f`. -/
@[simp] theorem coeff_polyOfTensor {R : Type*} [CommSemiring R] {r n : Nat}
    (A : OrderRTensor R r n) (f : Fin r → Fin n) :
    (polyOfTensor A).coeff (tensorBasisMonom r n f) = A f := by
  classical
  unfold polyOfTensor
  simp_rw [prod_X_smVar_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g _ hne
    have hne_m : tensorBasisMonom r n g ≠ tensorBasisMonom r n f := fun h =>
      hne (tensorBasisMonom_inj h)
    simp [hne_m]
  · intro hnot; exact absurd (Finset.mem_univ f) hnot

/-- `polyOfTensor` is injective on tensors `OrderRTensor R r n`. -/
theorem polyOfTensor_inj {R : Type*} [CommSemiring R] {r n : Nat}
    {A B : OrderRTensor R r n} (h : polyOfTensor A = polyOfTensor B) : A = B := by
  funext f
  have hc := congrArg (fun P : MvPolynomial (Fin (r * n)) R =>
    P.coeff (tensorBasisMonom r n f)) h
  simpa [coeff_polyOfTensor] using hc

/-- Every `polyOfTensor A` is set-multilinear on `Finset.univ` under `smPart r n`. -/
theorem polyOfTensor_isSetMultilin {R : Type*} [CommSemiring R] {r n : Nat}
    (A : OrderRTensor R r n) :
    IsSetMultilinPoly (smPart r n) Finset.univ (polyOfTensor A) := by
  classical
  intro m hm
  have hc : (polyOfTensor A).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  unfold polyOfTensor at hc
  simp_rw [prod_X_smVar_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hfm : tensorBasisMonom r n f = m := by
    by_contra hne; exact hf (by simp [hne])
  subst hfm
  refine ⟨fun i hi => by simp at hi, fun b _ => ?_⟩
  simp only [blockVarCount]
  have hin : ∀ idx : Fin (r * n),
      (if smPart r n idx = b then tensorBasisMonom r n f idx else 0) =
        if idx = smVar r n b (f b) then 1 else 0 := by
    intro idx
    obtain ⟨i, hi⟩ := eq_smVar_of_smPart idx
    rw [← hi, smPart_smVar, tensorBasisMonom_apply]
    by_cases hp : smPart r n idx = b
    · subst hp
      by_cases hfi : f (smPart r n idx) = i
      · have heq : smVar r n (smPart r n idx) i = smVar r n (smPart r n idx) (f (smPart r n idx)) :=
          by rw [hfi]
        simp [hfi, heq]
      · have hne : smVar r n (smPart r n idx) i ≠ smVar r n (smPart r n idx) (f (smPart r n idx)) :=
          fun h => hfi (smVar_inj h).2.symm
        simp [hfi, hne]
    · have hne : smVar r n (smPart r n idx) i ≠ smVar r n b (f b) :=
        fun h => hp (smVar_inj h).1
      simp [hp, hne]
  simp_rw [hin]
  rw [Finset.sum_eq_single (smVar r n b (f b))]
  · simp
  · intro idx _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Rank-1 set-multilinear tensor polynomial supported on block set `B : Finset (Fin r)`:
`c * ∏_{p ∈ B} (∑_{i : Fin n} u(p, i) * X_{smVar p i})`. -/
noncomputable def rankOneSM {R : Type*} [CommSemiring R] {r n : Nat}
    (c : R) (u : Fin r → Fin n → R) (B : Finset (Fin r)) :
    MvPolynomial (Fin (r * n)) R :=
  MvPolynomial.C c * ∏ p ∈ B, ∑ i : Fin n, MvPolynomial.C (u p i) *
    MvPolynomial.X (smVar r n p i)

/-- `HasTensorRankOn B P k`: polynomial `P` decomposes into a sum of `k` rank-1 polynomials on
block subset `B`. -/
def HasTensorRankOn {R : Type*} [CommSemiring R] {r n : Nat}
    (B : Finset (Fin r)) (P : MvPolynomial (Fin (r * n)) R) (k : Nat) : Prop :=
  ∃ (c : Fin k → R) (u : Fin k → Fin r → Fin n → R),
    P = ∑ t : Fin k, rankOneSM (c t) (u t) B

/-- `HasTensorRankAtMost A k`: order-`r` tensor `A` has rank at most `k`, i.e., `A` is a sum of `k`
outer products `c_t * ∏_p u_t(p, f(p))`. -/
def HasTensorRankAtMost {R : Type*} [CommSemiring R] {r n : Nat}
    (A : OrderRTensor R r n) (k : Nat) : Prop :=
  ∃ (c : Fin k → R) (u : Fin k → Fin r → Fin n → R),
    ∀ f : Fin r → Fin n, A f = ∑ t : Fin k, c t * ∏ p : Fin r, u t p (f p)

/-- Rank-1 tensor polynomial on `Finset.univ` expands explicitly via `polyOfTensor`. -/
theorem rankOneSM_univ_eq_polyOfTensor {R : Type*} [CommSemiring R] {r n : Nat}
    (c : R) (u : Fin r → Fin n → R) :
    rankOneSM c u Finset.univ = polyOfTensor (fun f => c * ∏ p : Fin r, u p (f p)) := by
  classical
  unfold rankOneSM polyOfTensor
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hprod : (∏ p : Fin r, MvPolynomial.C (u p (f p)) * MvPolynomial.X (smVar r n p (f p))) =
      MvPolynomial.C (∏ p : Fin r, u p (f p)) *
        ∏ p : Fin r, MvPolynomial.X (smVar r n p (f p)) := by
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hprod, ← mul_assoc, ← map_mul]

/-- Exact equivalence between polynomial tensor rank `HasTensorRankOn Finset.univ (polyOfTensor A) k`
and tensor outer-product rank `HasTensorRankAtMost A k`. -/
theorem hasTensorRankOn_univ_iff {R : Type*} [CommSemiring R] {r n : Nat}
    (A : OrderRTensor R r n) (k : Nat) :
    HasTensorRankOn Finset.univ (polyOfTensor A) k ↔ HasTensorRankAtMost A k := by
  constructor
  · rintro ⟨c, u, hP⟩
    refine ⟨c, u, fun f => ?_⟩
    have hpoly : polyOfTensor A =
        polyOfTensor (fun f' => ∑ t : Fin k, c t * ∏ p : Fin r, u t p (f' p)) := by
      rw [hP]
      simp_rw [rankOneSM_univ_eq_polyOfTensor]
      unfold polyOfTensor
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp_rw [← Finset.sum_mul, ← map_sum]
    exact congrFun (polyOfTensor_inj hpoly) f
  · rintro ⟨c, u, hA⟩
    refine ⟨c, u, ?_⟩
    have hfun : A = fun f' => ∑ t : Fin k, c t * ∏ p : Fin r, u t p (f' p) := funext hA
    conv_lhs => rw [hfun]
    simp_rw [rankOneSM_univ_eq_polyOfTensor]
    unfold polyOfTensor
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp_rw [← Finset.sum_mul, ← map_sum]

/-- Every finite order-`r` tensor `A : OrderRTensor R r n` admits a trivial decomposition of rank
`n ^ r`. -/
theorem exists_hasTensorRankAtMost {R : Type*} [CommSemiring R] {r n : Nat}
    (A : OrderRTensor R r n) : ∃ k : Nat, HasTensorRankAtMost A k := by
  classical
  let e := Fintype.equivFin (Fin r → Fin n)
  refine ⟨Fintype.card (Fin r → Fin n), fun t => A (e.symm t),
    fun t p i => if i = e.symm t p then 1 else 0, fun f => ?_⟩
  rw [Fintype.sum_equiv e.symm
    (fun t => A (e.symm t) * ∏ p : Fin r, (if f p = e.symm t p then 1 else 0))
    (fun g => A g * ∏ p : Fin r, (if f p = g p then 1 else 0))
    (fun _ => rfl)]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g _ hne
    have hdiff : ∃ p : Fin r, g p ≠ f p := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hdiff with ⟨p, hp⟩
    have hprod0 : (∏ q : Fin r, (if f q = g q then (1 : R) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) (by simp [Ne.symm hp])
    simp [hprod0]
  · intro hnot; exact absurd (Finset.mem_univ f) hnot

/-- Exact **Order-`r` Tensor Rank (`orderRTensorRank A`)**: minimum number of rank-1 outer
products summing to `A`. -/
noncomputable def orderRTensorRank {R : Type*} [CommSemiring R] {r n : Nat}
    (A : OrderRTensor R r n) : Nat :=
  letI := Classical.decPred (HasTensorRankAtMost A)
  Nat.find (exists_hasTensorRankAtMost A)

/-- Padding a rank-`k` decomposition with zero scalars yields a rank-`k'` decomposition for
any `k ≤ k'`. -/
theorem hasTensorRankAtMost_mono {R : Type*} [CommSemiring R] {r n k k' : Nat}
    {A : OrderRTensor R r n} (hle : k ≤ k') (hk : HasTensorRankAtMost A k) :
    HasTensorRankAtMost A k' := by
  rcases hk with ⟨c, u, hA⟩
  refine ⟨fun t => if ht : t.1 < k then c ⟨t.1, ht⟩ else 0,
    fun t => if ht : t.1 < k then u ⟨t.1, ht⟩ else fun _ _ => 0, fun f => ?_⟩
  rw [hA f]
  let P : Fin k' → Prop := fun t => t.1 < k
  have hsplit : (∑ t : Fin k',
      (if ht : t.1 < k then c ⟨t.1, ht⟩ else 0) *
        ∏ p : Fin r, (if ht : t.1 < k then u ⟨t.1, ht⟩ else fun _ _ => 0) p (f p)) =
      (∑ t ∈ Finset.univ.filter P,
        (if ht : t.1 < k then c ⟨t.1, ht⟩ else 0) *
          ∏ p : Fin r, (if ht : t.1 < k then u ⟨t.1, ht⟩ else fun _ _ => 0) p (f p)) +
      (∑ t ∈ Finset.univ.filter (fun t => ¬ P t),
        (if ht : t.1 < k then c ⟨t.1, ht⟩ else 0) *
          ∏ p : Fin r, (if ht : t.1 < k then u ⟨t.1, ht⟩ else fun _ _ => 0) p (f p)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ P _).symm
  have hzero : (∑ t ∈ Finset.univ.filter (fun t => ¬ P t),
      (if ht : t.1 < k then c ⟨t.1, ht⟩ else 0) *
        ∏ p : Fin r, (if ht : t.1 < k then u ⟨t.1, ht⟩ else fun _ _ => 0) p (f p)) = 0 :=
    Finset.sum_eq_zero fun t ht => by
      have hnot : ¬ t.1 < k := (Finset.mem_filter.mp ht).2
      simp [hnot]
  have hflt : (∑ t ∈ Finset.univ.filter P,
      (if ht : t.1 < k then c ⟨t.1, ht⟩ else 0) *
        ∏ p : Fin r, (if ht : t.1 < k then u ⟨t.1, ht⟩ else fun _ _ => 0) p (f p)) =
      ∑ t : Fin k, c t * ∏ p : Fin r, u t p (f p) := by
    refine (Finset.sum_bij
      (fun (t : Fin k) _ => (⟨t.1, Nat.lt_of_lt_of_le t.isLt hle⟩ : Fin k'))
      (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
      (fun t₁ _ t₂ _ h => Fin.ext (congrArg (fun x : Fin k' => x.1) h))
      (fun t ht => ⟨⟨t.1, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun t _ => by simp [t.isLt])).symm
  rw [hsplit, hzero, add_zero, hflt]

/-- Exact characterization `orderRTensorRank A ≤ k ↔ HasTensorRankAtMost A k`. -/
theorem orderRTensorRank_le_iff {R : Type*} [CommSemiring R] {r n k : Nat}
    (A : OrderRTensor R r n) : orderRTensorRank A ≤ k ↔ HasTensorRankAtMost A k := by
  classical
  constructor
  · intro hle
    exact hasTensorRankAtMost_mono hle (Nat.find_spec (exists_hasTensorRankAtMost A))
  · intro hk
    exact Nat.find_min' (exists_hasTensorRankAtMost A) hk

/-- Strict lower-bound characterization `k < orderRTensorRank A ↔ ¬ HasTensorRankAtMost A k`. -/
theorem lt_orderRTensorRank_iff {R : Type*} [CommSemiring R] {r n k : Nat}
    (A : OrderRTensor R r n) : k < orderRTensorRank A ↔ ¬ HasTensorRankAtMost A k := by
  rw [← not_le, orderRTensorRank_le_iff]

/-! ## Section 2: Extended Set-Multilinear Formulas & Syntactic Cover Rank (`synRank`) -/

/-- **Extended Set-Multilinear Formula (`ExtSMFormula R r n`):**
Set-multilinear formula supporting arbitrary nonempty set-multilinear tensor leaves
`.tensorLeaf B P` charged at cover rank `n ^ (B.card - 1)`. -/
inductive ExtSMFormula (R : Type*) [CommSemiring R] (r n : Nat) where
  -- Zero leaf tagged at block set `S : Finset (Fin r)`.
  | zero : Finset (Fin r) → ExtSMFormula R r n
  -- Scalar constant leaf `c : R` (empty block set `∅`).
  | const : R → ExtSMFormula R r n
  -- Input variable leaf `X_idx` for `idx : Fin (r * n)`.
  | var : Fin (r * n) → ExtSMFormula R r n
  -- General set-multilinear tensor leaf `P` on block set `B`.
  | tensorLeaf : Finset (Fin r) → MvPolynomial (Fin (r * n)) R → ExtSMFormula R r n
  -- Binary addition gate `a + b`.
  | add : ExtSMFormula R r n → ExtSMFormula R r n → ExtSMFormula R r n
  -- Binary multiplication gate `a * b`.
  | mul : ExtSMFormula R r n → ExtSMFormula R r n → ExtSMFormula R r n

namespace ExtSMFormula

/-- Syntactic block subset `blocks Φ : Finset (Fin r)` of an `ExtSMFormula R r n`. -/
def blocks {R : Type*} [CommSemiring R] {r n : Nat} : ExtSMFormula R r n → Finset (Fin r)
  | .zero S => S
  | .const _ => ∅
  | .var idx => {smPart r n idx}
  | .tensorLeaf B _ => B
  | .add a _ => a.blocks
  | .mul a b => a.blocks ∪ b.blocks

/-- Syntactic validity discipline for `ExtSMFormula R r n`: tensor leaves are nonempty and
set-multilinear on their block set, `.add` merges equal block sets, and `.mul` multiplies disjoint
block sets. -/
def Valid {R : Type*} [CommSemiring R] {r n : Nat} : ExtSMFormula R r n → Prop
  | .zero _ => True
  | .const _ => True
  | .var _ => True
  | .tensorLeaf B P => B.Nonempty ∧ IsSetMultilinPoly (smPart r n) B P
  | .add a b => a.Valid ∧ b.Valid ∧ a.blocks = b.blocks
  | .mul a b => a.Valid ∧ b.Valid ∧ Disjoint a.blocks b.blocks

/-- Syntactic cover rank (`synRank`) of an `ExtSMFormula R r n`: `0` on `.zero`, `1` on `.const`
and `.var`, `n ^ (B.card - 1)` on `.tensorLeaf B P`, additive at `.add`, multiplicative at
`.mul`. -/
def synRank {R : Type*} [CommSemiring R] {r : Nat} (n : Nat) : ExtSMFormula R r n → Nat
  | .zero _ => 0
  | .const _ => 1
  | .var _ => 1
  | .tensorLeaf B _ => n ^ (B.card - 1)
  | .add a b => a.synRank n + b.synRank n
  | .mul a b => a.synRank n * b.synRank n

/-- Formal multivariate polynomial computed by `Φ : ExtSMFormula R r n`. -/
noncomputable def toMvPoly {R : Type*} [CommSemiring R] {r n : Nat} :
    ExtSMFormula R r n → MvPolynomial (Fin (r * n)) R
  | .zero _ => 0
  | .const c => MvPolynomial.C c
  | .var idx => MvPolynomial.X idx
  | .tensorLeaf _ P => P
  | .add a b => a.toMvPoly + b.toMvPoly
  | .mul a b => a.toMvPoly * b.toMvPoly

end ExtSMFormula

private theorem hasTensorRankOn_zero {R : Type*} [CommSemiring R] {r n : Nat}
    (B : Finset (Fin r)) : HasTensorRankOn B (0 : MvPolynomial (Fin (r * n)) R) 0 :=
  ⟨Fin.elim0, Fin.elim0, by simp⟩

private theorem hasTensorRankOn_const {R : Type*} [CommSemiring R] {r n : Nat}
    (c : R) :
    HasTensorRankOn (∅ : Finset (Fin r)) (MvPolynomial.C c : MvPolynomial (Fin (r * n)) R) 1 :=
  ⟨fun _ => c, fun _ _ _ => 0, by simp [rankOneSM]⟩

private theorem hasTensorRankOn_var {R : Type*} [CommSemiring R] {r n : Nat}
    (idx : Fin (r * n)) :
    HasTensorRankOn ({smPart r n idx} : Finset (Fin r))
      (MvPolynomial.X idx : MvPolynomial (Fin (r * n)) R) 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := eq_smVar_of_smPart idx
  refine ⟨fun _ => 1, fun _ _ i => if i = i₀ then 1 else 0, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    rankOneSM, map_one, one_mul, Finset.prod_singleton]
  rw [Finset.sum_eq_single i₀]
  · simp [hi₀]
  · intro i _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ i₀) hnot

private theorem hasTensorRankOn_add {R : Type*} [CommSemiring R] {r n k₁ k₂ : Nat}
    {B : Finset (Fin r)} {P₁ P₂ : MvPolynomial (Fin (r * n)) R}
    (h1 : HasTensorRankOn B P₁ k₁) (h2 : HasTensorRankOn B P₂ k₂) :
    HasTensorRankOn B (P₁ + P₂) (k₁ + k₂) := by
  rcases h1 with ⟨c₁, u₁, rfl⟩
  rcases h2 with ⟨c₂, u₂, rfl⟩
  let split := finSumFinEquiv (m := k₁) (n := k₂)
  refine ⟨fun t => match split.symm t with | Sum.inl a => c₁ a | Sum.inr b => c₂ b,
    fun t => match split.symm t with | Sum.inl a => u₁ a | Sum.inr b => u₂ b, ?_⟩
  have hsum_type :
      (∑ s : Fin k₁ ⊕ Fin k₂,
        rankOneSM (match s with | Sum.inl a => c₁ a | Sum.inr b => c₂ b)
          (match s with | Sum.inl a => u₁ a | Sum.inr b => u₂ b) B) =
      (∑ t : Fin k₁, rankOneSM (c₁ t) (u₁ t) B) +
        (∑ t : Fin k₂, rankOneSM (c₂ t) (u₂ t) B) := by
    simp [Fintype.sum_sum_type]
  rw [← hsum_type]
  exact (Fintype.sum_equiv split.symm
    (fun t => rankOneSM
      (match split.symm t with | Sum.inl a => c₁ a | Sum.inr b => c₂ b)
      (match split.symm t with | Sum.inl a => u₁ a | Sum.inr b => u₂ b) B)
    (fun s => rankOneSM
      (match s with | Sum.inl a => c₁ a | Sum.inr b => c₂ b)
      (match s with | Sum.inl a => u₁ a | Sum.inr b => u₂ b) B)
    (fun _ => rfl)).symm

private theorem hasTensorRankOn_mul {R : Type*} [CommSemiring R] {r n k₁ k₂ : Nat}
    {B₁ B₂ : Finset (Fin r)} {P₁ P₂ : MvPolynomial (Fin (r * n)) R}
    (hdisj : Disjoint B₁ B₂)
    (h1 : HasTensorRankOn B₁ P₁ k₁) (h2 : HasTensorRankOn B₂ P₂ k₂) :
    HasTensorRankOn (B₁ ∪ B₂) (P₁ * P₂) (k₁ * k₂) := by
  classical
  rcases h1 with ⟨c₁, u₁, rfl⟩
  rcases h2 with ⟨c₂, u₂, rfl⟩
  let e := finProdFinEquiv (m := k₁) (n := k₂)
  refine ⟨fun t => c₁ (e.symm t).1 * c₂ (e.symm t).2,
    fun t p i => if p ∈ B₁ then u₁ (e.symm t).1 p i else u₂ (e.symm t).2 p i, ?_⟩
  symm
  rw [Fintype.sum_equiv e.symm
    (fun t => rankOneSM (c₁ (e.symm t).1 * c₂ (e.symm t).2)
      (fun p i => if p ∈ B₁ then u₁ (e.symm t).1 p i else u₂ (e.symm t).2 p i) (B₁ ∪ B₂))
    (fun ab : Fin k₁ × Fin k₂ => rankOneSM (c₁ ab.1 * c₂ ab.2)
      (fun p i => if p ∈ B₁ then u₁ ab.1 p i else u₂ ab.2 p i) (B₁ ∪ B₂))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  symm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold rankOneSM
  rw [map_mul, Finset.prod_union hdisj]
  have hB1 : ∏ p ∈ B₁, ∑ i : Fin n,
      MvPolynomial.C (if p ∈ B₁ then u₁ a p i else u₂ b p i) * MvPolynomial.X (smVar r n p i) =
      ∏ p ∈ B₁, ∑ i : Fin n, MvPolynomial.C (u₁ a p i) * MvPolynomial.X (smVar r n p i) :=
    Finset.prod_congr rfl fun p hp => Finset.sum_congr rfl fun i _ => by simp [hp]
  have hB2 : ∏ p ∈ B₂, ∑ i : Fin n,
      MvPolynomial.C (if p ∈ B₁ then u₁ a p i else u₂ b p i) * MvPolynomial.X (smVar r n p i) =
      ∏ p ∈ B₂, ∑ i : Fin n, MvPolynomial.C (u₂ b p i) * MvPolynomial.X (smVar r n p i) :=
    Finset.prod_congr rfl fun p hp => Finset.sum_congr rfl fun i _ => by
      have hp1 : p ∉ B₁ := Finset.disjoint_right.mp hdisj hp
      simp [hp1]
  rw [hB1, hB2]
  ring

private theorem isSetMultilinMonom_on_blocks_iff {r n : Nat} {B : Finset (Fin r)}
    {m : Fin (r * n) →₀ Nat} :
    IsSetMultilinMonom (smPart r n) B m ↔
      ∃ f : B → Fin n,
        m = ∑ p : B, Finsupp.single (smVar r n p.1 (f p)) 1 := by
  classical
  constructor
  · rintro ⟨hout, hin⟩
    have huniq : ∀ p : B, ∃ i : Fin n,
        ∀ j : Fin n, m (smVar r n p.1 j) = if j = i then 1 else 0 := by
      intro p
      have hcnt := hin p.1 p.2
      simp only [blockVarCount] at hcnt
      have hne0 : ∃ idx : Fin (r * n), (if smPart r n idx = p.1 then m idx else 0) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : (∑ idx : Fin (r * n), if smPart r n idx = p.1 then m idx else 0) = 0 :=
          Finset.sum_eq_zero fun idx _ => hall idx
        omega
      rcases hne0 with ⟨idx₀, hidx₀⟩
      have hp0 : smPart r n idx₀ = p.1 := by
        by_contra hne; apply hidx₀; simp [hne]
      have hm0 : m idx₀ ≠ 0 := by
        by_contra h0; apply hidx₀; simp [h0]
      obtain ⟨i₀, hi₀⟩ := eq_smVar_of_smPart idx₀
      rw [hp0] at hi₀
      have hle0 : m idx₀ ≤ 1 := by
        have hs := Finset.single_le_sum
          (f := fun idx : Fin (r * n) => if smPart r n idx = p.1 then m idx else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx₀)
        simp only [hp0, ↓reduceIte] at hs
        omega
      have hm_eq1 : m idx₀ = 1 := by omega
      refine ⟨i₀, fun j => ?_⟩
      by_cases hj : j = i₀
      · subst hj; rw [hi₀, hm_eq1]; simp
      · have hne_idx : idx₀ ≠ smVar r n p.1 j := by
          intro h; apply hj; rw [← hi₀] at h; exact (smVar_inj h).2.symm
        have hpair : ({idx₀, smVar r n p.1 j} : Finset (Fin (r * n))) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun idx : Fin (r * n) => if smPart r n idx = p.1 then m idx else 0)
          hpair (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne_idx] at hsum
        simp only [hp0, smPart_smVar, ↓reduceIte] at hsum
        have h0' : m (smVar r n p.1 j) = 0 := by omega
        simp [hj, h0']
    choose f hf using huniq
    refine ⟨f, ?_⟩
    ext idx
    obtain ⟨j, hj⟩ := eq_smVar_of_smPart idx
    rw [Finsupp.finsetSum_apply]
    by_cases hmem : smPart r n idx ∈ B
    · have hsingle :
          (∑ p : B, Finsupp.single (smVar r n p.1 (f p)) 1 (smVar r n (smPart r n idx) j)) =
            if j = f ⟨smPart r n idx, hmem⟩ then 1 else 0 := by
        rw [Finset.sum_eq_single ⟨smPart r n idx, hmem⟩]
        · simp only [Finsupp.single_apply]
          by_cases hfj : f ⟨smPart r n idx, hmem⟩ = j
          · simp [hfj]
          · have hne : smVar r n (smPart r n idx) (f ⟨smPart r n idx, hmem⟩) ≠
                smVar r n (smPart r n idx) j := fun h => hfj (smVar_inj h).2
            simp [hne, Ne.symm hfj]
        · intro q _ hq
          simp only [Finsupp.single_apply]
          split_ifs with h
          · exfalso; apply hq; exact Subtype.ext (smVar_inj h).1
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hm_eq := hf ⟨smPart r n idx, hmem⟩ j
      rw [hj] at hm_eq hsingle
      exact hm_eq.trans hsingle.symm
    · have h0 := hout idx hmem
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      simp only [Finsupp.single_apply]
      split_ifs with h
      · exfalso; apply hmem; exact (h ▸ smPart_smVar r n p.1 (f p)) ▸ p.2
      · rfl
  · rintro ⟨f, rfl⟩
    refine ⟨fun idx hi => ?_, fun b hb => ?_⟩
    · rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      simp only [Finsupp.single_apply]
      split_ifs with h
      · exfalso; apply hi; rw [← h, smPart_smVar]; exact p.2
      · rfl
    · simp only [blockVarCount, Finsupp.finsetSum_apply]
      have hite : ∀ x : Fin (r * n),
          (if smPart r n x = b then ∑ i : B, (Finsupp.single (smVar r n i.1 (f i)) 1) x else 0) =
            ∑ i : B, if smPart r n x = b then (Finsupp.single (smVar r n i.1 (f i)) 1) x else 0 :=
        fun x => by split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_comm, Finset.sum_eq_single ⟨b, hb⟩]
      · rw [Finset.sum_eq_single (smVar r n b (f ⟨b, hb⟩))]
        · simp [smPart_smVar]
        · intro idx _ hne; simp [hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro p _ hp
        refine Finset.sum_eq_zero fun idx _ => ?_
        simp only [Finsupp.single_apply]
        split_ifs with h₁ h₂
        · subst h₂; exfalso; apply hp; exact Subtype.ext (by simpa [smPart_smVar] using h₁)
        · rfl
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ (⟨b, hb⟩ : B)) hnot

private theorem hasTensorRankOn_tensorLeaf {R : Type*} [CommSemiring R] {r n : Nat}
    {B : Finset (Fin r)} (hB : B.Nonempty)
    {P : MvPolynomial (Fin (r * n)) R} (hP : IsSetMultilinPoly (smPart r n) B P) :
    HasTensorRankOn B P (n ^ (B.card - 1)) := by
  classical
  let p₀ : Fin r := hB.choose
  have hp₀ : p₀ ∈ B := hB.choose_spec
  let B' : Finset (Fin r) := B.erase p₀
  have hp₀' : p₀ ∉ B' := Finset.notMem_erase p₀ B
  have hB_ins : insert p₀ B' = B := Finset.insert_erase hp₀
  have hcard' : B'.card = B.card - 1 := Finset.card_erase_of_mem hp₀
  have he_card : Fintype.card (B' → Fin n) = n ^ (B.card - 1) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hcard']
  obtain ⟨e⟩ : Nonempty ((B' → Fin n) ≃ Fin (n ^ (B.card - 1))) :=
    ⟨Fintype.equivFinOfCardEq he_card⟩
  let liftF : (B' → Fin n) → Fin n → Fin r → Fin n := fun g i p =>
    if hp : p ∈ B' then g ⟨p, hp⟩ else i
  let monOf : (B' → Fin n) → Fin n → Fin (r * n) →₀ Nat := fun g i =>
    ∑ p : B, Finsupp.single (smVar r n p.1 (liftF g i p.1)) 1
  let uFn : Fin (n ^ (B.card - 1)) → Fin r → Fin n → R := fun t p i =>
    if p = p₀ then P.coeff (monOf (e.symm t) i)
    else if hp : p ∈ B' then (if i = e.symm t ⟨p, hp⟩ then 1 else 0)
    else 0
  refine ⟨fun _ => (1 : R), uFn, ?_⟩
  have hcast : (∑ t : Fin (n ^ (B.card - 1)), rankOneSM (1 : R) (uFn t) B) =
      ∑ g : B' → Fin n,
        (∑ i : Fin n, MvPolynomial.C (P.coeff (monOf g i)) * MvPolynomial.X (smVar r n p₀ i)) *
          ∏ p : B', MvPolynomial.X (smVar r n p.1 (g p)) := by
    rw [Fintype.sum_equiv e.symm
      (fun t => rankOneSM (1 : R) (uFn t) B)
      (fun g => (∑ i : Fin n, MvPolynomial.C (P.coeff (monOf g i)) *
          MvPolynomial.X (smVar r n p₀ i)) *
        ∏ p : B', MvPolynomial.X (smVar r n p.1 (g p)))
      (fun t => by
        unfold rankOneSM uFn
        simp only [map_one, one_mul]
        have hsplit : ∀ g : Fin r → MvPolynomial (Fin (r * n)) R,
            (∏ p ∈ B, g p) = g p₀ * ∏ p ∈ B', g p := by
          intro g
          have hmul : (∏ p ∈ insert p₀ B', g p) = g p₀ * ∏ p ∈ B', g p :=
            Finset.prod_insert hp₀'
          simpa [hB_ins] using hmul
        rw [hsplit]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by simp
        · rw [← Finset.prod_coe_sort B']
          refine Finset.prod_congr rfl fun p _ => ?_
          have hne : p.1 ≠ p₀ := fun h => hp₀' (h ▸ p.2)
          rw [Finset.sum_eq_single (e.symm t p)]
          · simp [hne, p.2]
          · intro i _ hni
            simp [hne, p.2, hni]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot)]
  rw [hcast]
  have hterm : ∀ g : B' → Fin n,
      (∑ i : Fin n, MvPolynomial.C (P.coeff (monOf g i)) * MvPolynomial.X (smVar r n p₀ i)) *
        ∏ p : B', MvPolynomial.X (smVar r n p.1 (g p)) =
      ∑ i : Fin n, MvPolynomial.monomial (monOf g i) (P.coeff (monOf g i)) := by
    intro g
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprod_B' : (∏ p : B', (MvPolynomial.X (smVar r n p.1 (g p)) :
          MvPolynomial (Fin (r * n)) R)) =
        ∏ p ∈ B', MvPolynomial.X (smVar r n p (liftF g i p)) := by
      rw [← Finset.prod_coe_sort B']
      refine Finset.prod_congr rfl fun p _ => by simp [liftF, p.2]
    have hprod_eq : (MvPolynomial.C (P.coeff (monOf g i)) * MvPolynomial.X (smVar r n p₀ i)) *
        ∏ p : B', MvPolynomial.X (smVar r n p.1 (g p)) =
        MvPolynomial.C (P.coeff (monOf g i)) *
          ∏ p ∈ B, MvPolynomial.X (smVar r n p (liftF g i p)) := by
      rw [hprod_B', ← hB_ins, Finset.prod_insert hp₀', mul_assoc]
      simp [liftF, hp₀']
    rw [hprod_eq]
    have hmon : (∏ p ∈ B, (MvPolynomial.X (smVar r n p (liftF g i p)) :
          MvPolynomial (Fin (r * n)) R)) =
        MvPolynomial.monomial (monOf g i) (1 : R) := by
      rw [← Finset.prod_coe_sort B]
      have hgen : ∀ S : Finset B,
          (∏ p ∈ S, (MvPolynomial.X (smVar r n p.1 (liftF g i p.1)) :
            MvPolynomial (Fin (r * n)) R)) =
          MvPolynomial.monomial
            (∑ p ∈ S, Finsupp.single (smVar r n p.1 (liftF g i p.1)) 1) (1 : R) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
              MvPolynomial.monomial_mul_monomial, mul_one]
      simpa [monOf] using hgen Finset.univ
    rw [hmon, MvPolynomial.C_mul_monomial, mul_one]
  simp_rw [hterm]
  ext m
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ P.support
  · obtain ⟨f, hf⟩ := isSetMultilinMonom_on_blocks_iff.mp (hP m hm)
    let g₀ : B' → Fin n := fun p => f ⟨p.1, Finset.mem_of_mem_erase p.2⟩
    let i₀ : Fin n := f ⟨p₀, hp₀⟩
    have hm_eq : monOf g₀ i₀ = m := by
      rw [hf]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hpB' : p.1 ∈ B'
      · simp [liftF, hpB', g₀]
      · have hp_eq : p.1 = p₀ := by
          by_contra hne; exact hpB' (Finset.mem_erase.mpr ⟨hne, p.2⟩)
        have hp_sub : p = ⟨p₀, hp₀⟩ := Subtype.ext hp_eq
        rw [hp_sub]
        simp [liftF, hp₀', i₀]
    rw [Finset.sum_eq_single g₀]
    · rw [Finset.sum_eq_single i₀]
      · simp [hm_eq]
      · intro i _ hni
        split_ifs with h
        · exfalso; apply hni
          have hc := congrFun (congrArg DFunLike.coe (h.trans hm_eq.symm)) (smVar r n p₀ i)
          rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hc
          have h1 : (∑ p : B, Finsupp.single (smVar r n p.1 (liftF g₀ i p.1)) 1 (smVar r n p₀ i)) =
              1 := by
            rw [Finset.sum_eq_single ⟨p₀, hp₀⟩]
            · simp [liftF, hp₀']
            · intro p _ hne
              simp only [Finsupp.single_apply]
              split_ifs with h'
              · exfalso; apply hne; exact Subtype.ext (smVar_inj h').1
              · rfl
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          have h2 : (∑ p : B, Finsupp.single (smVar r n p.1 (liftF g₀ i₀ p.1)) 1 (smVar r n p₀ i)) =
              if i₀ = i then 1 else 0 := by
            rw [Finset.sum_eq_single ⟨p₀, hp₀⟩]
            · simp only [liftF, hp₀', ↓reduceDIte, Finsupp.single_apply]
              by_cases hii : i₀ = i
              · simp [hii]
              · have hne : smVar r n p₀ i₀ ≠ smVar r n p₀ i := fun heq => hii (smVar_inj heq).2
                simp [hii, hne]
            · intro p _ hne
              simp only [Finsupp.single_apply]
              split_ifs with h'
              · exfalso; apply hne; exact Subtype.ext (smVar_inj h').1
              · rfl
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [h1, h2] at hc
          by_cases hii : i₀ = i
          · exact hii.symm
          · simp [hii] at hc
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · intro g _ hng
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · exfalso; apply hng
        ext ⟨p, hp⟩
        have hc := congrFun (congrArg DFunLike.coe (h.trans hm_eq.symm)) (smVar r n p (g ⟨p, hp⟩))
        rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hc
        have hpB : p ∈ B := Finset.mem_of_mem_erase hp
        have h1 : (∑ q : B, Finsupp.single (smVar r n q.1 (liftF g i q.1)) 1
            (smVar r n p (g ⟨p, hp⟩))) = 1 := by
          rw [Finset.sum_eq_single ⟨p, hpB⟩]
          · simp [liftF, hp]
          · intro q _ hne
            simp only [Finsupp.single_apply]
            split_ifs with h'
            · exfalso; apply hne; exact Subtype.ext (smVar_inj h').1
            · rfl
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have h2 : (∑ q : B, Finsupp.single (smVar r n q.1 (liftF g₀ i₀ q.1)) 1
            (smVar r n p (g ⟨p, hp⟩))) = if g₀ ⟨p, hp⟩ = g ⟨p, hp⟩ then 1 else 0 := by
          rw [Finset.sum_eq_single ⟨p, hpB⟩]
          · simp only [liftF, hp, ↓reduceDIte, Finsupp.single_apply]
            by_cases hgg : g₀ ⟨p, hp⟩ = g ⟨p, hp⟩
            · simp [hgg]
            · have hne : smVar r n p (g₀ ⟨p, hp⟩) ≠ smVar r n p (g ⟨p, hp⟩) :=
                fun heq => hgg (smVar_inj heq).2
              simp [hgg, hne]
          · intro q _ hne
            simp only [Finsupp.single_apply]
            split_ifs with h'
            · exfalso; apply hne; exact Subtype.ext (smVar_inj h').1
            · rfl
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [h1, h2] at hc
        by_cases hgg : g₀ ⟨p, hp⟩ = g ⟨p, hp⟩
        · exact congrArg Fin.val hgg.symm
        · simp [hgg] at hc
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ g₀) hnot
  · have hP0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hP0]
    symm
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · subst h; exact MvPolynomial.notMem_support_iff.mp hm
    · rfl

/-- **Syntactic Cover Rank Soundness (`hasTensorRankOn_le_synRank`):**
Every valid `ExtSMFormula R r n` computes a polynomial with tensor rank at most `Φ.synRank n` on
block set `Φ.blocks`. -/
theorem hasTensorRankOn_le_synRank {R : Type*} [CommSemiring R] {r n : Nat} :
    ∀ {Φ : ExtSMFormula R r n}, Φ.Valid →
      HasTensorRankOn Φ.blocks Φ.toMvPoly (Φ.synRank n)
  | .zero S, _ => hasTensorRankOn_zero S
  | .const c, _ => hasTensorRankOn_const c
  | .var idx, _ => hasTensorRankOn_var idx
  | .tensorLeaf _ _, ⟨hB, hP⟩ => hasTensorRankOn_tensorLeaf hB hP
  | .add a b, ⟨ha, hb, heq⟩ => by
      have ha' := hasTensorRankOn_le_synRank ha
      have hb' := heq ▸ hasTensorRankOn_le_synRank hb
      exact hasTensorRankOn_add ha' hb'
  | .mul a b, ⟨ha, hb, hdisj⟩ =>
      hasTensorRankOn_mul hdisj (hasTensorRankOn_le_synRank ha) (hasTensorRankOn_le_synRank hb)

/-- Corollary for `orderRTensorRank`: if a valid `ExtSMFormula` has `blocks = Finset.univ` and
`toMvPoly = polyOfTensor A`, then `orderRTensorRank A ≤ Φ.synRank n`. -/
theorem orderRTensorRank_le_synRank {R : Type*} [CommSemiring R] {r n : Nat}
    {Φ : ExtSMFormula R r n} {A : OrderRTensor R r n}
    (hval : Φ.Valid) (hblk : Φ.blocks = Finset.univ) (hpol : Φ.toMvPoly = polyOfTensor A) :
    orderRTensorRank A ≤ Φ.synRank n := by
  have htr := hasTensorRankOn_le_synRank hval
  rw [hblk, hpol, hasTensorRankOn_univ_iff] at htr
  exact (orderRTensorRank_le_iff A).mpr htr

/-! ## Section 3: Heavy-Level Path Pigeonhole Decomposition -/

/-- One step along a heavy block-cardinality path in an `SMFormula`: at `.add` takes the heavier
`leafSize` child; at `.mul` takes the child covering at least half the variable blocks. -/
def heavyStep {R : Type*} {r N : Nat} (part : Fin N → Fin r) :
    SMFormula R r N → SMFormula R r N
  | .zero S => .zero S
  | .const c => .const c
  | .var i => .var i
  | .add a b => if b.leafSize ≤ a.leafSize then a else b
  | .mul a b => if (b.blocks part).card ≤ (a.blocks part).card then a else b

private theorem heavyStep_valid {R : Type*} {r N : Nat} (part : Fin N → Fin r)
    {u : SMFormula R r N} (hu : u.Valid part) : (heavyStep part u).Valid part := by
  cases u with
  | zero _ | const _ | var _ => exact hu
  | add a b =>
      dsimp only [heavyStep]
      split_ifs <;> [exact hu.1; exact hu.2.1]
  | mul a b =>
      dsimp only [heavyStep]
      split_ifs <;> [exact hu.1; exact hu.2.1]

private theorem heavyStep_blocks_half_le {R : Type*} {r N : Nat} (part : Fin N → Fin r)
    {u : SMFormula R r N} (hu : u.Valid part) :
    (u.blocks part).card ≤ 2 * ((heavyStep part u).blocks part).card := by
  cases u with
  | zero _ | const _ | var _ => simp [heavyStep]; omega
  | add a b =>
      dsimp only [heavyStep, SMFormula.blocks]
      split_ifs
      · omega
      · rw [hu.2.2]; omega
  | mul a b =>
      dsimp only [heavyStep, SMFormula.blocks]
      have hcard := Finset.card_union_le (a.blocks part) (b.blocks part)
      split_ifs with h <;> omega

/-- **Heavy-Level Path Pigeonhole Decomposition (`heavy_level_path_pigeonhole_decomposition`):**
Given any valid `SMFormula R r N` `Φ` with `Φ.blocks part = Finset.univ`, `Φ.leafSize ≤ n ^ c'`,
and `2 ≤ n`, iterating `heavyStep` yields subformulas `u j := (heavyStep part)^[j] Φ` such that:
1. `V := (u (c' + 1)).blocks part` satisfies `r / 2 ^ (c' + 2) ≤ r / 2 ^ (c' + 1) ≤ V.card`, and
2. by pigeonhole on `n ^ c' ≥ (u 0).leafSize ≥ ... ≥ (u (c' + 1)).leafSize ≥ 1`, there exists a
   step `j < c' + 1` whose `leafSize` drops by strictly less than `n`:
   `(u j).leafSize < n * (u (j + 1)).leafSize` with `r / 2 ^ (c' + 2) ≤ ((u j).blocks part).card`. -/
theorem heavy_level_path_pigeonhole_decomposition {R : Type*} {r N c' n : Nat}
    (part : Fin N → Fin r) (Φ : SMFormula R r N)
    (hval : Φ.Valid part) (hblk : Φ.blocks part = Finset.univ)
    (hsz : Φ.leafSize ≤ n ^ c') (hn : 2 ≤ n) :
    let u : Nat → SMFormula R r N := fun j => (heavyStep part)^[j] Φ
    let V := (u (c' + 1)).blocks part
    (∀ j, (u j).Valid part ∧ r ≤ 2 ^ j * ((u j).blocks part).card) ∧
    (r / 2 ^ (c' + 2) ≤ V.card ∧ r / 2 ^ (c' + 1) ≤ V.card) ∧
    ∃ j < c' + 1,
      (u j).leafSize < n * (u (j + 1)).leafSize ∧
      r / 2 ^ (c' + 2) ≤ ((u j).blocks part).card := by
  intro u V
  have hinv : ∀ j : Nat, (u j).Valid part ∧ r ≤ 2 ^ j * ((u j).blocks part).card := by
    intro j
    induction j with
    | zero =>
        refine ⟨hval, ?_⟩
        simp [u, hblk]
    | succ j ih =>
        have hstep : u (j + 1) = heavyStep part (u j) := by
          simp [u, Function.iterate_succ_apply']
        refine ⟨hstep ▸ heavyStep_valid part ih.1, ?_⟩
        rw [hstep]
        have h2 := heavyStep_blocks_half_le part ih.1
        calc
          r ≤ 2 ^ j * ((u j).blocks part).card := ih.2
          _ ≤ 2 ^ j * (2 * ((heavyStep part (u j)).blocks part).card) :=
              Nat.mul_le_mul_left _ h2
          _ = 2 ^ (j + 1) * ((heavyStep part (u j)).blocks part).card := by
              rw [Nat.pow_succ]; ring
  have hV1 : r / 2 ^ (c' + 1) ≤ V.card := by
    have hpow := (hinv (c' + 1)).2
    exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hpow)
  have hV2 : r / 2 ^ (c' + 2) ≤ V.card :=
    (Nat.div_le_div_left (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
      (Nat.pow_pos (by omega))).trans hV1
  have hpig : ∃ j < c' + 1, (u j).leafSize < n * (u (j + 1)).leafSize := by
    by_contra hall
    push Not at hall
    have hchain : ∀ k ≤ c' + 1, n ^ k * (u k).leafSize ≤ (u 0).leafSize := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          have hstep := hall k (by omega)
          have ih' := ih (by omega)
          calc
            n ^ (k + 1) * (u (k + 1)).leafSize = n ^ k * (n * (u (k + 1)).leafSize) := by
                rw [Nat.pow_succ]; ring
            _ ≤ n ^ k * (u k).leafSize := Nat.mul_le_mul_left _ hstep
            _ ≤ (u 0).leafSize := ih'
    have hfin := hchain (c' + 1) (le_refl _)
    have hu0 : (u 0).leafSize = Φ.leafSize := rfl
    have hpos : 1 ≤ (u (c' + 1)).leafSize := SMFormula.leafSize_pos _
    have hbig : n ^ (c' + 1) ≤ n ^ c' := by
      calc
        n ^ (c' + 1) = n ^ (c' + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ n ^ (c' + 1) * (u (c' + 1)).leafSize := Nat.mul_le_mul_left _ hpos
        _ ≤ (u 0).leafSize := hfin
        _ ≤ n ^ c' := hu0 ▸ hsz
    have hpow_lt : n ^ c' < n ^ (c' + 1) := by
      rw [Nat.pow_succ]
      have : 1 ≤ n ^ c' := Nat.one_le_pow c' n (by omega)
      nlinarith
    omega
  rcases hpig with ⟨j, hj, hlt⟩
  have hVj : r / 2 ^ (c' + 2) ≤ ((u j).blocks part).card := by
    have hj1 : r / 2 ^ j ≤ ((u j).blocks part).card :=
      Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using (hinv j).2)
    have hdiv : r / 2 ^ (c' + 2) ≤ r / 2 ^ j :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
        (Nat.pow_pos (by omega))
    exact hdiv.trans hj1
  exact ⟨hinv, ⟨hV2, hV1⟩, ⟨j, hj, hlt, hVj⟩⟩

/-! ## Section 4: Optimal-Cap Cover Rank & Raz Theorem 5 -/

/-- Optimal-cap cover rank recurrence `smOptRank part n Φ` on a syntactic set-multilinear
formula: caps addition gates at `n ^ ((a.blocks part).card - 1)` and multiplies across `.mul`. -/
def smOptRank {R : Type*} {r N : Nat} (part : Fin N → Fin r) (n : Nat) :
    SMFormula R r N → Nat
  | .zero _ => 0
  | .const _ => 1
  | .var _ => 1
  | .add a b => min (n ^ ((a.blocks part).card - 1)) (smOptRank part n a + smOptRank part n b)
  | .mul a b => smOptRank part n a * smOptRank part n b

private theorem isSetMultilinPoly_empty_eq_C {R : Type*} [CommSemiring R] {r N : Nat}
    (part : Fin N → Fin r) {P : MvPolynomial (Fin N) R}
    (hP : IsSetMultilinPoly part ∅ P) : P = MvPolynomial.C (P.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · have h0 : P.coeff m = 0 := by
      by_contra hne
      have hsm := hP m (MvPolynomial.mem_support_iff.mpr hne)
      apply hm
      ext i
      exact hsm.1 i (Finset.notMem_empty _)
    simp [h0, MvPolynomial.coeff_C, Ne.symm hm]

/-- Compile any `SMFormula R r (r * n)` into an `ExtSMFormula R r n` attaining exact cover rank
`synRank n = smOptRank (smPart r n) n`. -/
noncomputable def smToOptExt {R : Type*} [CommSemiring R] {r n : Nat} :
    SMFormula R r (r * n) → ExtSMFormula R r n
  | .zero S => .zero S
  | .const c => .const c
  | .var idx => .var idx
  | .add a b =>
      let B := a.blocks (smPart r n)
      if n ^ (B.card - 1) ≤ smOptRank (smPart r n) n a + smOptRank (smPart r n) n b then
        if B.Nonempty then .tensorLeaf B (a.toMvPoly + b.toMvPoly)
        else .const ((a.toMvPoly + b.toMvPoly).coeff 0)
      else .add (smToOptExt a) (smToOptExt b)
  | .mul a b => .mul (smToOptExt a) (smToOptExt b)

/-- Exact equivalence and rank match for `smToOptExt`. -/
theorem smToOptExt_spec {R : Type*} [CommSemiring R] {r n : Nat} :
    ∀ {Φ : SMFormula R r (r * n)}, Φ.Valid (smPart r n) →
      (smToOptExt Φ).Valid ∧
      (smToOptExt Φ).blocks = Φ.blocks (smPart r n) ∧
      (smToOptExt Φ).toMvPoly = Φ.toMvPoly ∧
      (smToOptExt Φ).synRank n = smOptRank (smPart r n) n Φ
  | .zero _, _ => ⟨trivial, rfl, rfl, rfl⟩
  | .const _, _ => ⟨trivial, rfl, rfl, rfl⟩
  | .var _, _ => ⟨trivial, rfl, rfl, rfl⟩
  | .add a b, ⟨ha, hb, heq⟩ => by
      obtain ⟨hva, hba, hpa, hra⟩ := smToOptExt_spec ha
      obtain ⟨hvb, hbb, hpb, hrb⟩ := smToOptExt_spec hb
      have hsm_ab : IsSetMultilinPoly (smPart r n) (a.blocks (smPart r n))
          (a.toMvPoly + b.toMvPoly) := by
        intro m hm
        classical
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact SMFormula.toMvPoly_isSetMultilin ha m h1
        · exact heq ▸ SMFormula.toMvPoly_isSetMultilin hb m h2
      dsimp only [smToOptExt, smOptRank]
      split_ifs with hcap hne
      · refine ⟨⟨hne, hsm_ab⟩, rfl, rfl, ?_⟩
        simp [ExtSMFormula.synRank, hcap]
      · have hB0 : a.blocks (smPart r n) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hpol : MvPolynomial.C ((a.toMvPoly + b.toMvPoly).coeff 0) =
            a.toMvPoly + b.toMvPoly :=
          (isSetMultilinPoly_empty_eq_C (smPart r n) (hB0 ▸ hsm_ab)).symm
        rw [hB0] at hcap
        simp only [Finset.card_empty, Nat.zero_sub, pow_zero] at hcap
        refine ⟨trivial, hB0.symm, hpol, ?_⟩
        simp [ExtSMFormula.synRank, hB0, hcap]
      · refine ⟨⟨hva, hvb, hba.trans (heq.trans hbb.symm)⟩, hba,
          by simp [ExtSMFormula.toMvPoly, SMFormula.toMvPoly, hpa, hpb], ?_⟩
        simp only [ExtSMFormula.synRank, hra, hrb]
        omega
  | .mul a b, ⟨ha, hb, hdisj⟩ => by
      obtain ⟨hva, hba, hpa, hra⟩ := smToOptExt_spec ha
      obtain ⟨hvb, hbb, hpb, hrb⟩ := smToOptExt_spec hb
      exact ⟨⟨hva, hvb, by simpa [hba, hbb] using hdisj⟩,
        by simp [smToOptExt, ExtSMFormula.blocks, SMFormula.blocks, hba, hbb],
        by simp [smToOptExt, ExtSMFormula.toMvPoly, SMFormula.toMvPoly, hpa, hpb],
        by simp [smToOptExt, ExtSMFormula.synRank, smOptRank, hra, hrb]⟩

/-- Flatten top-level `+` gates of an `SMFormula` into a list of non-addition subformulas. -/
def smFlattenAdd {R : Type*} {r N : Nat} : SMFormula R r N → List (SMFormula R r N)
  | .add a b => smFlattenAdd a ++ smFlattenAdd b
  | Φ => [Φ]

private theorem smFlattenAdd_leafSize_sum {R : Type*} {r N : Nat} :
    ∀ Φ : SMFormula R r N, ((smFlattenAdd Φ).map SMFormula.leafSize).sum = Φ.leafSize
  | .add a b => by
      simp only [smFlattenAdd, List.map_append, List.sum_append, SMFormula.leafSize,
        smFlattenAdd_leafSize_sum a, smFlattenAdd_leafSize_sum b]
  | .zero _ | .const _ | .var _ | .mul _ _ => by simp [smFlattenAdd, SMFormula.leafSize]

private theorem smFlattenAdd_optRank_le_sum {R : Type*} {r N : Nat} (part : Fin N → Fin r)
    (n : Nat) :
    ∀ Φ : SMFormula R r N, smOptRank part n Φ ≤ ((smFlattenAdd Φ).map (smOptRank part n)).sum
  | .add a b => by
      simp only [smFlattenAdd, List.map_append, List.sum_append, smOptRank]
      have ha := smFlattenAdd_optRank_le_sum part n a
      have hb := smFlattenAdd_optRank_le_sum part n b
      omega
  | .zero _ | .const _ | .var _ | .mul _ _ => by simp [smFlattenAdd, smOptRank]

private theorem smFlattenAdd_mem_spec {R : Type*} {r N : Nat} (part : Fin N → Fin r) :
    ∀ {Φ : SMFormula R r N}, Φ.Valid part →
      ∀ t ∈ smFlattenAdd Φ, t.Valid part ∧ t.blocks part = Φ.blocks part ∧ t.leafSize ≤ Φ.leafSize
  | .add a b, ⟨ha, hb, heq⟩, t, ht => by
      rcases List.mem_append.mp ht with h1 | h2
      · obtain ⟨htv, htb, htl⟩ := smFlattenAdd_mem_spec part ha t h1
        exact ⟨htv, htb, htl.trans (by simp [SMFormula.leafSize])⟩
      · obtain ⟨htv, htb, htl⟩ := smFlattenAdd_mem_spec part hb t h2
        exact ⟨htv, htb.trans heq.symm, htl.trans (by simp [SMFormula.leafSize])⟩
  | .zero _, hval, t, ht => by
      simp only [smFlattenAdd, List.mem_singleton] at ht; subst ht
      exact ⟨hval, rfl, le_refl _⟩
  | .const _, hval, t, ht => by
      simp only [smFlattenAdd, List.mem_singleton] at ht; subst ht
      exact ⟨hval, rfl, le_refl _⟩
  | .var _, hval, t, ht => by
      simp only [smFlattenAdd, List.mem_singleton] at ht; subst ht
      exact ⟨hval, rfl, le_refl _⟩
  | .mul _ _, hval, t, ht => by
      simp only [smFlattenAdd, List.mem_singleton] at ht; subst ht
      exact ⟨hval, rfl, le_refl _⟩

private theorem smFlattenAdd_mem_leafSize_lt_of_add {R : Type*} {r N : Nat}
    {a b t : SMFormula R r N} (ht : t ∈ smFlattenAdd (SMFormula.add a b)) :
    t.leafSize < (SMFormula.add a b).leafSize := by
  simp only [smFlattenAdd, List.mem_append] at ht
  simp only [SMFormula.leafSize]
  have ha := a.leafSize_pos
  have hb := b.leafSize_pos
  rcases ht with h1 | h2
  · have hle : t.leafSize ≤ a.leafSize := by
      have := smFlattenAdd_leafSize_sum a
      have hmem : t.leafSize ∈ (smFlattenAdd a).map SMFormula.leafSize :=
        List.mem_map.mpr ⟨t, h1, rfl⟩
      rw [← this]
      exact List.le_sum_of_mem hmem
    omega
  · have hle : t.leafSize ≤ b.leafSize := by
      have := smFlattenAdd_leafSize_sum b
      have hmem : t.leafSize ∈ (smFlattenAdd b).map SMFormula.leafSize :=
        List.mem_map.mpr ⟨t, h2, rfl⟩
      rw [← this]
      exact List.le_sum_of_mem hmem
    omega

private theorem smOptRank_le_one_of_blocks_empty {R : Type*} {r N : Nat} (part : Fin N → Fin r)
    (n : Nat) : ∀ {Φ : SMFormula R r N}, Φ.Valid part → Φ.blocks part = ∅ → smOptRank part n Φ ≤ 1
  | .zero _, _, _ => by simp [smOptRank]
  | .const _, _, _ => by simp [smOptRank]
  | .var i, _, hb => by
      simp only [SMFormula.blocks] at hb
      exact absurd (Finset.mem_singleton_self (part i)) (hb ▸ Finset.notMem_empty _)
  | .add a b, _, hb => by
      simp only [SMFormula.blocks] at hb
      simp [smOptRank, hb]
  | .mul a b, ⟨ha, hb, _⟩, hab => by
      simp only [SMFormula.blocks, Finset.union_eq_empty] at hab
      have h1 := smOptRank_le_one_of_blocks_empty part n ha hab.1
      have h2 := smOptRank_le_one_of_blocks_empty part n hb hab.2
      simp only [smOptRank]
      exact Nat.mul_le_mul h1 h2

private theorem smOptRank_le_pow_card_sub_one {R : Type*} {r N : Nat} (part : Fin N → Fin r)
    {n : Nat} (hn : 1 ≤ n) :
    ∀ {Φ : SMFormula R r N}, Φ.Valid part →
      smOptRank part n Φ ≤ n ^ ((Φ.blocks part).card - 1)
  | .zero _, _ => Nat.zero_le _
  | .const _, _ => by simpa [smOptRank] using Nat.one_le_pow _ n hn
  | .var _, _ => by simp [smOptRank, SMFormula.blocks]
  | .add _ _, _ => Nat.min_le_left _ _
  | .mul a b, ⟨ha, hb, hdisj⟩ => by
      have hcard : (a.blocks part ∪ b.blocks part).card =
          (a.blocks part).card + (b.blocks part).card := Finset.card_union_of_disjoint hdisj
      by_cases ha0 : (a.blocks part).card = 0
      · have hbe : a.blocks part = ∅ := Finset.card_eq_zero.mp ha0
        have h1 := smOptRank_le_one_of_blocks_empty part n ha hbe
        have h2 := smOptRank_le_pow_card_sub_one part hn hb
        simp only [smOptRank, SMFormula.blocks]
        rw [hcard, ha0, Nat.zero_add]
        exact (Nat.mul_le_mul_right _ h1).trans (by simpa using h2)
      · by_cases hb0 : (b.blocks part).card = 0
        · have hbe : b.blocks part = ∅ := Finset.card_eq_zero.mp hb0
          have h1 := smOptRank_le_pow_card_sub_one part hn ha
          have h2 := smOptRank_le_one_of_blocks_empty part n hb hbe
          simp only [smOptRank, SMFormula.blocks]
          rw [hcard, hb0, Nat.add_zero]
          exact (Nat.mul_le_mul_left _ h2).trans (by simpa using h1)
        · have h1 := smOptRank_le_pow_card_sub_one part hn ha
          have h2 := smOptRank_le_pow_card_sub_one part hn hb
          simp only [smOptRank, SMFormula.blocks]
          have hmul : smOptRank part n a * smOptRank part n b ≤
              n ^ ((a.blocks part).card - 1 + ((b.blocks part).card - 1)) := by
            rw [Nat.pow_add]
            exact Nat.mul_le_mul h1 h2
          rw [hcard]
          exact hmul.trans (Nat.pow_le_pow_right hn (by omega))

/-- Deficit exponent `δ(n, s, k) := max 1 (k / (4 * s ^ logb n 4))` controlling the rank savings
`n ^ (k - δ(n, s, k))` in Raz Theorem 5. -/
noncomputable def razDelta (n s k : Nat) : ℝ :=
  max (1 : ℝ) ((k : ℝ) / (4 * (s : ℝ) ^ Real.logb (n : ℝ) 4))

private theorem one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hsq : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
    calc
      (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 := by nlinarith
      _ = Real.exp (2 * (-(1 / 2 : ℝ))) := by rw [← Real.exp_nat_mul]; simp
      _ = Real.exp (-1) := by ring_nf
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hexp_le : Real.exp 1 ≤ 4 := by
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h1 : (1 / 4 : ℝ) * Real.exp 1 ≤ 1 := by
      calc
        (1 / 4 : ℝ) * Real.exp 1 ≤ (Real.exp 1)⁻¹ * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hsq hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp_le
  simpa using hlog

private theorem add_one_le_four_rpow {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ (4 : ℝ) ^ x := by
  have hlog : x ≤ x * Real.log 4 := le_mul_of_one_le_right hx one_le_log_four
  have hexp : 1 + x * Real.log 4 ≤ Real.exp (x * Real.log 4) := by
    linarith [Real.add_one_le_exp (x * Real.log 4)]
  have hrpow : Real.exp (x * Real.log 4) = (4 : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
  linarith

private theorem four_rpow_logb_eq {n : Nat} (hn : 2 ≤ n) {s s0 : Nat}
    (hs : 1 ≤ s) (hs0 : 1 ≤ s0) :
    ((s : ℝ) / (s0 : ℝ)) ^ Real.logb (n : ℝ) 4 =
      (4 : ℝ) ^ Real.logb (n : ℝ) ((s : ℝ) / (s0 : ℝ)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hs0_pos : (0 : ℝ) < (s0 : ℝ) := by exact_mod_cast hs0
  have hratio_pos : (0 : ℝ) < (s : ℝ) / (s0 : ℝ) := div_pos hs_pos hs0_pos
  let β := Real.logb (n : ℝ) ((s : ℝ) / (s0 : ℝ))
  have hpow : (n : ℝ) ^ β = (s : ℝ) / (s0 : ℝ) := Real.rpow_logb hnpos hn1.ne' hratio_pos
  calc
    ((s : ℝ) / (s0 : ℝ)) ^ Real.logb (n : ℝ) 4
        = ((n : ℝ) ^ β) ^ Real.logb (n : ℝ) 4 := by rw [hpow]
    _ = (n : ℝ) ^ (β * Real.logb (n : ℝ) 4) := by rw [← Real.rpow_mul hnpos.le]
    _ = ((n : ℝ) ^ Real.logb (n : ℝ) 4) ^ β := by rw [mul_comm, Real.rpow_mul hnpos.le]
    _ = (4 : ℝ) ^ β := by rw [Real.rpow_logb hnpos hn1.ne' (by norm_num : (0 : ℝ) < 4)]

private theorem razDelta_anti_s {n s₁ s₂ k : Nat} (hn : 2 ≤ n) (hs₁ : 1 ≤ s₁)
    (hs : s₁ ≤ s₂) : razDelta n s₂ k ≤ razDelta n s₁ k := by
  unfold razDelta
  refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
  have hlog_nonneg : 0 ≤ Real.logb (n : ℝ) 4 :=
    Real.logb_nonneg (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
  have hs1_pos : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs_le : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
  have hrpow_le : (s₁ : ℝ) ^ Real.logb (n : ℝ) 4 ≤ (s₂ : ℝ) ^ Real.logb (n : ℝ) 4 :=
    Real.rpow_le_rpow hs1_pos.le hs_le hlog_nonneg
  have hden_pos : 0 < 4 * (s₁ : ℝ) ^ Real.logb (n : ℝ) 4 := by positivity
  exact div_le_div_of_nonneg_left (by positivity) hden_pos (by nlinarith)

/-- **Core Exponential-Entropy Rank Inequality (`smOptRank_le_rpow_razDelta`):**
For every valid `SMFormula R r N` `Φ` with `1 ≤ |(Φ.blocks part)|` and `2 ≤ n`:
`(smOptRank part n Φ : ℝ) ≤ (n : ℝ) ^ ((Φ.blocks part).card - razDelta n Φ.leafSize (Φ.blocks part).card)`. -/
theorem smOptRank_le_rpow_razDelta {R : Type*} {r N n : Nat} (part : Fin N → Fin r)
    (hn : 2 ≤ n) :
    ∀ (Φ : SMFormula R r N), Φ.Valid part → 1 ≤ (Φ.blocks part).card →
      (smOptRank part n Φ : ℝ) ≤
        (n : ℝ) ^ (((Φ.blocks part).card : ℝ) - razDelta n Φ.leafSize (Φ.blocks part).card) := by
  intro Φ
  induction hm : Φ.leafSize using Nat.strongRecOn generalizing Φ with
  | ind m ih =>
      intro hval hblk
      subst hm
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog_nonneg : 0 ≤ Real.logb (n : ℝ) 4 := Real.logb_nonneg hn1 (by norm_num)
      by_cases hδ1 : ((Φ.blocks part).card : ℝ) ≤ 4 * (Φ.leafSize : ℝ) ^ Real.logb (n : ℝ) 4
      · have hδ_eq : razDelta n Φ.leafSize (Φ.blocks part).card = 1 := by
          unfold razDelta
          rw [max_eq_left]
          have hden : 0 < 4 * (Φ.leafSize : ℝ) ^ Real.logb (n : ℝ) 4 := by
            have hls_pos : (0 : ℝ) < (Φ.leafSize : ℝ) := by exact_mod_cast Φ.leafSize_pos
            positivity
          exact (div_le_one hden).mpr hδ1
        rw [hδ_eq]
        have hnat := smOptRank_le_pow_card_sub_one part (by omega : 1 ≤ n) hval
        have hnatR : (smOptRank part n Φ : ℝ) ≤ (n : ℝ) ^ ((Φ.blocks part).card - 1) := by
          exact_mod_cast hnat
        have hcast_exp : (((Φ.blocks part).card - 1 : Nat) : ℝ) = ((Φ.blocks part).card : ℝ) - 1 := by
          rw [Nat.cast_sub hblk, Nat.cast_one]
        rwa [← Real.rpow_natCast, hcast_exp] at hnatR
      · have hδ_gt : (1 : ℝ) <
            ((Φ.blocks part).card : ℝ) / (4 * (Φ.leafSize : ℝ) ^ Real.logb (n : ℝ) 4) := by
          have hden : 0 < 4 * (Φ.leafSize : ℝ) ^ Real.logb (n : ℝ) 4 := by
            have hls_pos : (0 : ℝ) < (Φ.leafSize : ℝ) := by exact_mod_cast Φ.leafSize_pos
            positivity
          exact (one_lt_div hden).mpr (lt_of_not_ge hδ1)
        have hδ_eq : razDelta n Φ.leafSize (Φ.blocks part).card =
            ((Φ.blocks part).card : ℝ) / (4 * (Φ.leafSize : ℝ) ^ Real.logb (n : ℝ) 4) :=
          max_eq_right hδ_gt.le
        have hcard_ge2 : 2 ≤ (Φ.blocks part).card := by
          by_contra hc
          have hc1 : (Φ.blocks part).card = 1 := by omega
          have hls_ge1 : (1 : ℝ) ≤ (Φ.leafSize : ℝ) := by exact_mod_cast Φ.leafSize_pos
          have hr1 : (1 : ℝ) ≤ (Φ.leafSize : ℝ) ^ Real.logb (n : ℝ) 4 :=
            Real.one_le_rpow hls_ge1 hlog_nonneg
          rw [hc1, Nat.cast_one] at hδ_gt
          have hden4 : (4 : ℝ) ≤ 4 * (Φ.leafSize : ℝ) ^ Real.logb (n : ℝ) 4 := by nlinarith
          have hle1 : (1 : ℝ) / (4 * (Φ.leafSize : ℝ) ^ Real.logb (n : ℝ) 4) ≤ 1 :=
            (div_le_one (by linarith)).mpr (by linarith)
          linarith
        cases Φ with
        | zero S =>
            simp only [smOptRank, Nat.cast_zero]
            exact Real.rpow_nonneg hnpos.le _
        | const _ =>
            simp [SMFormula.blocks] at hblk
        | var _ =>
            simp [SMFormula.blocks] at hcard_ge2
        | add a b =>
            have hflat_mem := smFlattenAdd_mem_spec part hval
            have hsum_opt := smFlattenAdd_optRank_le_sum part n (SMFormula.add a b)
            have hsum_ls := smFlattenAdd_leafSize_sum (SMFormula.add a b)
            have hterm_le : ∀ t ∈ smFlattenAdd (SMFormula.add a b),
                (smOptRank part n t : ℝ) ≤
                  ((t.leafSize : ℝ) / ((SMFormula.add a b).leafSize : ℝ)) *
                    (n : ℝ) ^ ((((SMFormula.add a b).blocks part).card : ℝ) -
                      razDelta n (SMFormula.add a b).leafSize ((SMFormula.add a b).blocks part).card) := by
              intro t ht
              have hlt : t.leafSize < (SMFormula.add a b).leafSize :=
                smFlattenAdd_mem_leafSize_lt_of_add ht
              obtain ⟨htv, htb, _⟩ := hflat_mem t ht
              have ih_t := ih t.leafSize hlt t rfl htv (by rw [htb]; exact hblk)
              rw [htb] at ih_t
              have hs_pos : (0 : ℝ) < ((SMFormula.add a b).leafSize : ℝ) := by
                exact_mod_cast (SMFormula.add a b).leafSize_pos
              have hts_pos : (0 : ℝ) < (t.leafSize : ℝ) := by exact_mod_cast t.leafSize_pos
              have hratio_ge1 : (1 : ℝ) ≤ ((SMFormula.add a b).leafSize : ℝ) / (t.leafSize : ℝ) :=
                (one_le_div hts_pos).mpr (by exact_mod_cast hlt.le)
              let β := Real.logb (n : ℝ) (((SMFormula.add a b).leafSize : ℝ) / (t.leafSize : ℝ))
              have hβ_nonneg : 0 ≤ β := Real.logb_nonneg hn1 hratio_ge1
              have hfour_pow : (((SMFormula.add a b).leafSize : ℝ) / (t.leafSize : ℝ)) ^
                    Real.logb (n : ℝ) 4 = (4 : ℝ) ^ β :=
                four_rpow_logb_eq hn (SMFormula.add a b).leafSize_pos t.leafSize_pos
              have hstep_δ : razDelta n (SMFormula.add a b).leafSize ((SMFormula.add a b).blocks part).card +
                    β ≤ razDelta n t.leafSize ((SMFormula.add a b).blocks part).card := by
                have hden_t : 0 < 4 * (t.leafSize : ℝ) ^ Real.logb (n : ℝ) 4 := by positivity
                have hmul_div :
                    (((SMFormula.add a b).blocks part).card : ℝ) /
                        (4 * (t.leafSize : ℝ) ^ Real.logb (n : ℝ) 4) =
                    razDelta n (SMFormula.add a b).leafSize ((SMFormula.add a b).blocks part).card *
                      (4 : ℝ) ^ β := by
                  rw [hδ_eq, ← hfour_pow, Real.div_rpow hs_pos.le hts_pos.le]
                  field_simp
                have hle_max :
                    razDelta n (SMFormula.add a b).leafSize ((SMFormula.add a b).blocks part).card *
                      (4 : ℝ) ^ β ≤
                    razDelta n t.leafSize ((SMFormula.add a b).blocks part).card := by
                  rw [← hmul_div]
                  exact le_max_right _ _
                have h1_le_δ : (1 : ℝ) ≤
                    razDelta n (SMFormula.add a b).leafSize ((SMFormula.add a b).blocks part).card :=
                  le_max_left _ _
                have h4β := add_one_le_four_rpow hβ_nonneg
                nlinarith
              have hexp_le : (((SMFormula.add a b).blocks part).card : ℝ) -
                    razDelta n t.leafSize ((SMFormula.add a b).blocks part).card ≤
                  (((SMFormula.add a b).blocks part).card : ℝ) -
                    razDelta n (SMFormula.add a b).leafSize ((SMFormula.add a b).blocks part).card - β := by
                linarith
              have hrpow_le := Real.rpow_le_rpow_of_exponent_le hn1.le hexp_le
              have hsplit : (n : ℝ) ^ ((((SMFormula.add a b).blocks part).card : ℝ) -
                    razDelta n (SMFormula.add a b).leafSize ((SMFormula.add a b).blocks part).card - β) =
                  ((t.leafSize : ℝ) / ((SMFormula.add a b).leafSize : ℝ)) *
                    (n : ℝ) ^ ((((SMFormula.add a b).blocks part).card : ℝ) -
                      razDelta n (SMFormula.add a b).leafSize ((SMFormula.add a b).blocks part).card) := by
                rw [sub_eq_add_neg, Real.rpow_add hnpos, Real.rpow_neg hnpos.le,
                  Real.rpow_logb hnpos hn1.ne' (div_pos hs_pos hts_pos)]
                field_simp
              exact ih_t.trans (hrpow_le.trans_eq hsplit)
            have hsum_cast : (smOptRank part n (SMFormula.add a b) : ℝ) ≤
                ((smFlattenAdd (SMFormula.add a b)).map (fun t => (smOptRank part n t : ℝ))).sum := by
              have hcast_list : ∀ xs : List (SMFormula R r N),
                  (xs.map (fun t => (smOptRank part n t : ℝ))).sum =
                    ((xs.map (smOptRank part n)).sum : ℝ) := by
                intro xs; induction xs with | nil => simp | cons u us ihs => simp [ihs]
              rw [hcast_list]
              exact_mod_cast hsum_opt
            have hls_cast : ((smFlattenAdd (SMFormula.add a b)).map (fun t => (t.leafSize : ℝ))).sum =
                ((SMFormula.add a b).leafSize : ℝ) := by
              have hcast_list : ∀ xs : List (SMFormula R r N),
                  (xs.map (fun t => (t.leafSize : ℝ))).sum = ((xs.map SMFormula.leafSize).sum : ℝ) := by
                intro xs; induction xs with | nil => simp | cons u us ihs => simp [ihs]
              rw [hcast_list]
              exact_mod_cast hsum_ls
            have hs_ne0 : ((SMFormula.add a b).leafSize : ℝ) ≠ 0 := by
              have : 0 < (SMFormula.add a b).leafSize := (SMFormula.add a b).leafSize_pos
              exact_mod_cast this.ne'
            have hsum_le_of_forall : ∀ (xs : List (SMFormula R r N)) (f g : SMFormula R r N → ℝ),
                (∀ t ∈ xs, f t ≤ g t) → (xs.map f).sum ≤ (xs.map g).sum := by
              intro xs f g hfg
              induction xs with
              | nil => simp
              | cons u us ihs =>
                  simp only [List.map_cons, List.sum_cons]
                  exact add_le_add (hfg u (by simp)) (ihs (fun w hw => hfg w (by simp [hw])))
            have hlist_le := hsum_le_of_forall (smFlattenAdd (SMFormula.add a b))
              (fun t => (smOptRank part n t : ℝ))
              (fun t => ((t.leafSize : ℝ) / ((SMFormula.add a b).leafSize : ℝ)) *
                (n : ℝ) ^ ((((SMFormula.add a b).blocks part).card : ℝ) -
                  razDelta n (SMFormula.add a b).leafSize ((SMFormula.add a b).blocks part).card))
              hterm_le
            have hlist_fact : ∀ (xs : List (SMFormula R r N)) (C : ℝ),
                (xs.map (fun t => ((t.leafSize : ℝ) / ((SMFormula.add a b).leafSize : ℝ)) * C)).sum =
                ((xs.map (fun t => (t.leafSize : ℝ))).sum / ((SMFormula.add a b).leafSize : ℝ)) * C := by
              intro xs C
              induction xs with
              | nil => simp
              | cons u us ihs =>
                  simp only [List.map_cons, List.sum_cons, ihs]
                  ring
            rw [hlist_fact, hls_cast, div_self hs_ne0, one_mul] at hlist_le
            exact hsum_cast.trans hlist_le
        | mul a b =>
            have hlt_a : a.leafSize < (SMFormula.mul a b).leafSize := by
              simp [SMFormula.leafSize, b.leafSize_pos]
            have hlt_b : b.leafSize < (SMFormula.mul a b).leafSize := by
              simp [SMFormula.leafSize, a.leafSize_pos]
            have hcard_ab : ((SMFormula.mul a b).blocks part).card =
                (a.blocks part).card + (b.blocks part).card :=
              Finset.card_union_of_disjoint hval.2.2
            by_cases ha0 : (a.blocks part).card = 0
            · have ha_emp : a.blocks part = ∅ := Finset.card_eq_zero.mp ha0
              have ha_opt : smOptRank part n a ≤ 1 :=
                smOptRank_le_one_of_blocks_empty part n hval.1 ha_emp
              have hkb : 1 ≤ (b.blocks part).card := by rw [hcard_ab, ha0] at hblk; omega
              have ih_b := ih b.leafSize hlt_b b rfl hval.2.1 hkb
              have heq_k : ((SMFormula.mul a b).blocks part).card = (b.blocks part).card := by
                rw [hcard_ab, ha0, Nat.zero_add]
              have hδ_anti : razDelta n (SMFormula.mul a b).leafSize ((SMFormula.mul a b).blocks part).card ≤
                  razDelta n b.leafSize (b.blocks part).card := by
                rw [heq_k]
                exact razDelta_anti_s hn b.leafSize_pos hlt_b.le
              have hexp : ((b.blocks part).card : ℝ) - razDelta n b.leafSize (b.blocks part).card ≤
                  (((SMFormula.mul a b).blocks part).card : ℝ) -
                    razDelta n (SMFormula.mul a b).leafSize ((SMFormula.mul a b).blocks part).card := by
                rw [heq_k] at hδ_anti ⊢
                linarith
              calc
                (smOptRank part n (SMFormula.mul a b) : ℝ)
                    = (smOptRank part n a : ℝ) * (smOptRank part n b : ℝ) := by
                      simp [smOptRank]
                _ ≤ 1 * (smOptRank part n b : ℝ) :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast ha_opt) (Nat.cast_nonneg _)
                _ ≤ (n : ℝ) ^ ((b.blocks part).card - razDelta n b.leafSize (b.blocks part).card) := by
                      simpa using ih_b
                _ ≤ (n : ℝ) ^ (((SMFormula.mul a b).blocks part).card -
                      razDelta n (SMFormula.mul a b).leafSize ((SMFormula.mul a b).blocks part).card) :=
                      Real.rpow_le_rpow_of_exponent_le hn1.le hexp
            · by_cases hb0 : (b.blocks part).card = 0
              · have hb_emp : b.blocks part = ∅ := Finset.card_eq_zero.mp hb0
                have hb_opt : smOptRank part n b ≤ 1 :=
                  smOptRank_le_one_of_blocks_empty part n hval.2.1 hb_emp
                have hka : 1 ≤ (a.blocks part).card := by rw [hcard_ab, hb0] at hblk; omega
                have ih_a := ih a.leafSize hlt_a a rfl hval.1 hka
                have heq_k : ((SMFormula.mul a b).blocks part).card = (a.blocks part).card := by
                  rw [hcard_ab, hb0, Nat.add_zero]
                have hδ_anti : razDelta n (SMFormula.mul a b).leafSize ((SMFormula.mul a b).blocks part).card ≤
                    razDelta n a.leafSize (a.blocks part).card := by
                  rw [heq_k]
                  exact razDelta_anti_s hn a.leafSize_pos hlt_a.le
                have hexp : ((a.blocks part).card : ℝ) - razDelta n a.leafSize (a.blocks part).card ≤
                    (((SMFormula.mul a b).blocks part).card : ℝ) -
                      razDelta n (SMFormula.mul a b).leafSize ((SMFormula.mul a b).blocks part).card := by
                  rw [heq_k] at hδ_anti ⊢
                  linarith
                calc
                  (smOptRank part n (SMFormula.mul a b) : ℝ)
                      = (smOptRank part n a : ℝ) * (smOptRank part n b : ℝ) := by
                        simp [smOptRank]
                  _ ≤ (smOptRank part n a : ℝ) * 1 :=
                        mul_le_mul_of_nonneg_left (by exact_mod_cast hb_opt) (Nat.cast_nonneg _)
                  _ ≤ (n : ℝ) ^ ((a.blocks part).card - razDelta n a.leafSize (a.blocks part).card) := by
                        simpa using ih_a
                  _ ≤ (n : ℝ) ^ (((SMFormula.mul a b).blocks part).card -
                        razDelta n (SMFormula.mul a b).leafSize ((SMFormula.mul a b).blocks part).card) :=
                        Real.rpow_le_rpow_of_exponent_le hn1.le hexp
              · have hka : 1 ≤ (a.blocks part).card := Nat.pos_of_ne_zero ha0
                have hkb : 1 ≤ (b.blocks part).card := Nat.pos_of_ne_zero hb0
                have ih_a := ih a.leafSize hlt_a a rfl hval.1 hka
                have ih_b := ih b.leafSize hlt_b b rfl hval.2.1 hkb
                have hδ_sum : razDelta n (SMFormula.mul a b).leafSize ((SMFormula.mul a b).blocks part).card ≤
                    razDelta n a.leafSize (a.blocks part).card +
                      razDelta n b.leafSize (b.blocks part).card := by
                  have hsa_pos : (0 : ℝ) < (a.leafSize : ℝ) := by exact_mod_cast a.leafSize_pos
                  have hsb_pos : (0 : ℝ) < (b.leafSize : ℝ) := by exact_mod_cast b.leafSize_pos
                  have hpa : (a.leafSize : ℝ) ^ Real.logb (n : ℝ) 4 ≤
                      ((SMFormula.mul a b).leafSize : ℝ) ^ Real.logb (n : ℝ) 4 :=
                    Real.rpow_le_rpow hsa_pos.le (by exact_mod_cast hlt_a.le) hlog_nonneg
                  have hpb : (b.leafSize : ℝ) ^ Real.logb (n : ℝ) 4 ≤
                      ((SMFormula.mul a b).leafSize : ℝ) ^ Real.logb (n : ℝ) 4 :=
                    Real.rpow_le_rpow hsb_pos.le (by exact_mod_cast hlt_b.le) hlog_nonneg
                  have hqa : ((a.blocks part).card : ℝ) /
                        (4 * ((SMFormula.mul a b).leafSize : ℝ) ^ Real.logb (n : ℝ) 4) ≤
                      razDelta n a.leafSize (a.blocks part).card :=
                    le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                      (by positivity) (by nlinarith)) (le_max_right _ _)
                  have hqb : ((b.blocks part).card : ℝ) /
                        (4 * ((SMFormula.mul a b).leafSize : ℝ) ^ Real.logb (n : ℝ) 4) ≤
                      razDelta n b.leafSize (b.blocks part).card :=
                    le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                      (by positivity) (by nlinarith)) (le_max_right _ _)
                  have hsum_k : (((SMFormula.mul a b).blocks part).card : ℝ) =
                      ((a.blocks part).card : ℝ) + (b.blocks part).card := by
                    rw [hcard_ab, Nat.cast_add]
                  rw [hδ_eq, hsum_k, add_div]
                  linarith
                have hexp : (((a.blocks part).card : ℝ) - razDelta n a.leafSize (a.blocks part).card) +
                      (((b.blocks part).card : ℝ) - razDelta n b.leafSize (b.blocks part).card) ≤
                    (((SMFormula.mul a b).blocks part).card : ℝ) -
                      razDelta n (SMFormula.mul a b).leafSize ((SMFormula.mul a b).blocks part).card := by
                  have hsum_k : (((SMFormula.mul a b).blocks part).card : ℝ) =
                      ((a.blocks part).card : ℝ) + (b.blocks part).card := by
                    rw [hcard_ab, Nat.cast_add]
                  rw [hsum_k]; linarith
                calc
                  (smOptRank part n (SMFormula.mul a b) : ℝ)
                      = (smOptRank part n a : ℝ) * (smOptRank part n b : ℝ) := by
                        simp [smOptRank]
                  _ ≤ (n : ℝ) ^ ((a.blocks part).card - razDelta n a.leafSize (a.blocks part).card) *
                        (n : ℝ) ^ ((b.blocks part).card - razDelta n b.leafSize (b.blocks part).card) :=
                        mul_le_mul ih_a ih_b (Nat.cast_nonneg _) (by positivity)
                  _ = (n : ℝ) ^ (((a.blocks part).card - razDelta n a.leafSize (a.blocks part).card) +
                        ((b.blocks part).card - razDelta n b.leafSize (b.blocks part).card)) := by
                        rw [← Real.rpow_add hnpos]
                  _ ≤ (n : ℝ) ^ (((SMFormula.mul a b).blocks part).card -
                        razDelta n (SMFormula.mul a b).leafSize ((SMFormula.mul a b).blocks part).card) :=
                        Real.rpow_le_rpow_of_exponent_le hn1.le hexp

/-- **Raz Theorem 5 (`raz_thm5_smFormula_tensorRank_le`):**
For every valid set-multilinear formula `M : SMFormula R r (r * n)` computing `polyOfTensor A` on
all `r` blocks (`1 ≤ r`, `2 ≤ n`) of leaf size `M.leafSize ≤ n ^ c`:
`orderRTensorRank A ≤ n ^ (r - r / 2 ^ (2 * c + 2))` (in `ℝ`). -/
theorem raz_thm5_smFormula_tensorRank_le {R : Type*} [CommSemiring R] {r n c : Nat}
    (hr : 1 ≤ r) (hn : 2 ≤ n) (A : OrderRTensor R r n) (M : SMFormula R r (r * n))
    (hval : M.Valid (smPart r n)) (hblk : M.blocks (smPart r n) = Finset.univ)
    (hpol : M.toMvPoly = polyOfTensor A) (hsz : M.leafSize ≤ n ^ c) :
    (orderRTensorRank A : ℝ) ≤ (n : ℝ) ^ ((r : ℝ) - (r : ℝ) / (2 : ℝ) ^ (2 * c + 2)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hopt_spec := smToOptExt_spec hval
  have hrank_le : orderRTensorRank A ≤ smOptRank (smPart r n) n M := by
    rw [← hopt_spec.2.2.2]
    exact orderRTensorRank_le_synRank hopt_spec.1 (hopt_spec.2.1.trans hblk)
      (hopt_spec.2.2.1.trans hpol)
  have hrank_cast : (orderRTensorRank A : ℝ) ≤ (smOptRank (smPart r n) n M : ℝ) := by
    exact_mod_cast hrank_le
  have hcard : (M.blocks (smPart r n)).card = r := by rw [hblk, Finset.card_fin]
  have hdelta_bound := smOptRank_le_rpow_razDelta (smPart r n) hn M hval (by rw [hcard]; exact hr)
  rw [hcard] at hdelta_bound
  have hlog_nonneg : 0 ≤ Real.logb (n : ℝ) 4 := Real.logb_nonneg hn1 (by norm_num)
  have hs_pos : (0 : ℝ) < (M.leafSize : ℝ) := by exact_mod_cast M.leafSize_pos
  have hs_le : (M.leafSize : ℝ) ≤ ((n : ℝ) ^ c) := by exact_mod_cast hsz
  have hrpow_s : (M.leafSize : ℝ) ^ Real.logb (n : ℝ) 4 ≤ (4 : ℝ) ^ c := by
    calc
      (M.leafSize : ℝ) ^ Real.logb (n : ℝ) 4
          ≤ ((n : ℝ) ^ c) ^ Real.logb (n : ℝ) 4 :=
            Real.rpow_le_rpow hs_pos.le hs_le hlog_nonneg
      _ = ((n : ℝ) ^ (c : ℝ)) ^ Real.logb (n : ℝ) 4 := by rw [Real.rpow_natCast]
      _ = (n : ℝ) ^ ((c : ℝ) * Real.logb (n : ℝ) 4) := by rw [← Real.rpow_mul hnpos.le]
      _ = ((n : ℝ) ^ Real.logb (n : ℝ) 4) ^ (c : ℝ) := by rw [mul_comm, Real.rpow_mul hnpos.le]
      _ = (4 : ℝ) ^ (c : ℝ) := by rw [Real.rpow_logb hnpos hn1.ne' (by norm_num : (0 : ℝ) < 4)]
      _ = (4 : ℝ) ^ c := Real.rpow_natCast 4 c
  have h4pow : 4 * (4 : ℝ) ^ c = (2 : ℝ) ^ (2 * c + 2) := by
    have h4 : (4 : ℝ) ^ c = (2 : ℝ) ^ (2 * c) := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_mul]
    rw [h4, pow_add]
    ring
  have hden_le : 4 * (M.leafSize : ℝ) ^ Real.logb (n : ℝ) 4 ≤ (2 : ℝ) ^ (2 * c + 2) := by
    nlinarith
  have hδ_lb : (r : ℝ) / (2 : ℝ) ^ (2 * c + 2) ≤ razDelta n M.leafSize r := by
    refine le_trans ?_ (le_max_right _ _)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg r) (by positivity) hden_le
  have hexp_le : (r : ℝ) - razDelta n M.leafSize r ≤ (r : ℝ) - (r : ℝ) / (2 : ℝ) ^ (2 * c + 2) := by
    linarith
  exact hrank_cast.trans (hdelta_bound.trans (Real.rpow_le_rpow_of_exponent_le hn1.le hexp_le))

/-- **Pure-`Nat` Formula-Size Lower Bound Bridge (`raz_thm5_formula_size_lb_of_tensorRank_rpow_gt`):**
Combines `raz_thm3_balanced_setMultilin` with `raz_thm5_smFormula_tensorRank_le`: for any general
`{+, *}` arithmetic formula `F : ArithFormula R (r * n)` computing `polyOfTensor A` (`1 ≤ r`,
`2 ≤ n`), if `(n : ℝ) ^ (r - r / 2 ^ (2 * c + 2)) < (orderRTensorRank A : ℝ)`, then
`n ^ c < (2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2)` strictly in `Nat`. -/
theorem raz_thm5_formula_size_lb_of_tensorRank_rpow_gt {R : Type*} [CommSemiring R]
    {r n c : Nat} (hr : 1 ≤ r) (hn : 2 ≤ n) (A : OrderRTensor R r n)
    (F : ArithFormula R (r * n)) (hpol : F.toMvPoly = polyOfTensor A)
    (hrank : (n : ℝ) ^ ((r : ℝ) - (r : ℝ) / (2 : ℝ) ^ (2 * c + 2)) < (orderRTensorRank A : ℝ)) :
    n ^ c < (2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2) := by
  have hM := raz_thm3_balanced_setMultilin (smPart r n) F
  let B := balanceFormula F
  let M := setMultilin (smPart r n) B Finset.univ
  have hM_pol : M.toMvPoly = polyOfTensor A :=
    (hM.2.2.1 (hpol ▸ polyOfTensor_isSetMultilin A)).trans hpol
  by_contra hnot
  have hle : (2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2) ≤ n ^ c :=
    Nat.le_of_not_lt hnot
  have hM_le : M.leafSize ≤ n ^ c := hM.2.2.2.2.1.trans hle
  have hub := raz_thm5_smFormula_tensorRank_le hr hn A M hM.1 hM.2.1 hM_pol hM_le
  linarith

/-- Same-target rank bound stated directly on a general `{+, *}` formula `F : ArithFormula R (r * n)`
computing `polyOfTensor A` whose balanced set-multilinearization satisfies
`(2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2) ≤ n ^ c`. -/
theorem raz_thm5_arithFormula_tensorRank_ub {R : Type*} [CommSemiring R]
    {r n c : Nat} (hr : 1 ≤ r) (hn : 2 ≤ n) (A : OrderRTensor R r n)
    (F : ArithFormula R (r * n)) (hpol : F.toMvPoly = polyOfTensor A)
    (hsz : (2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2) ≤ n ^ c) :
    (orderRTensorRank A : ℝ) ≤ (n : ℝ) ^ ((r : ℝ) - (r : ℝ) / (2 : ℝ) ^ (2 * c + 2)) := by
  have hM := raz_thm3_balanced_setMultilin (smPart r n) F
  let B := balanceFormula F
  let M := setMultilin (smPart r n) B Finset.univ
  have hM_pol : M.toMvPoly = polyOfTensor A :=
    (hM.2.2.1 (hpol ▸ polyOfTensor_isSetMultilin A)).trans hpol
  exact raz_thm5_smFormula_tensorRank_le hr hn A M hM.1 hM.2.1 hM_pol
    (hM.2.2.2.2.1.trans hsz)

end PNP.ExtendedSetMultilinearSynRankCore
