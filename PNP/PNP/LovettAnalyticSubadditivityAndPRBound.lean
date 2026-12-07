/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AnalyticRankAndBiasCore
import PNP.EGOWSubadditiveRankMeasureCore

/-!
# Lovett Analytic-Rank Subadditivity and Partition-Rank Lower Bound

This module formalizes the core structural theorems of Lovett (*Discrete Analysis* 2019:7,
`doi:10.19086/da.8654`) over arbitrary finite fields `𝔽_q`:

1. **Bias Multiplicativity & Analytic-Rank Subadditivity (`Section 1`):**
   - Proves `biasQ_add_ge_mul`: `biasQ A * biasQ B ≤ biasQ (A + B)` for every pair of tensors
     `A, B : MTensor F dims` (`d ≥ 1`, and specifically `(d + 1)` modes) by induction on the number
     of modes using the character-average coupling identity on head contractions `restrictHead`.
   - Deduces `analyticRank_add_le`: `analyticRank (A + B) ≤ analyticRank A + analyticRank B`,
     and finite-sum subadditivity `analyticRank_sum_le`.
2. **Partition Rank and `analyticRank ≤ partitionRank` (`Section 2`):**
   - Defines `IsPartitionRankOne`, `HasPartitionRankAtMost`, and `partitionRank` for `(d + 2)`-tensors
     via proper nonempty bipartitions `(S, Sᶜ)` of the modes `Fin (d + 2)`.
   - Proves `partitionRank` satisfies subadditivity, zero characterization, scalar monotonicity, and
     the universal upper bound `partitionRank T ≤ dims 0`.
   - Proves via finite-field linear algebra (`finrank_range_add_finrank_ker`) that every
     partition-rank-`1` tensor has `biasQ T ≥ |F|⁻¹`, hence `analyticRank T ≤ 1`, and by
     subadditivity concludes **Lovett's theorem** `analyticRank T ≤ partitionRank T`.
3. **`SubadditiveMeasure` Instantiation & Tensor-Rank Bridge (`Section 3`):**
   - Instantiates `PNP.EGOWSubadditiveRankMeasureCore.SubadditiveMeasure` via
     `analyticRankCeil T := Nat.ceil (analyticRank T)` (and also for `partitionRank`), bridging
     analytic rank directly into `SubadditiveMeasure.subadditive_lb_mul` / `subadditive_lb_div`
     and proving `analyticRank T ≤ tensorRank` (`HasTensorRankAtMost T r → analyticRank T ≤ r`).

**Prior-art credit:** Related Lean 4 formalizations of Lovett's `analyticRank ≤ partitionRank`
appear in `https://github.com/google-deepmind/formal-papers` (`91adefe6`, released 2026-12-05:
`AnalyticRank.lean`, `AnalyticPartitionRank.lean`). Non-duplicated additions here include
`EGOWSubadditiveRankMeasureCore.SubadditiveMeasure` instantiation via `Nat.ceil` and the direct
`HasTensorRankAtMost` bridge (`TensorSpace` / `rankOneTensor`).
-/

namespace PNP.LovettAnalyticSubadditivityAndPRBound

open scoped BigOperators
open PNP.AnalyticRankAndBiasCore
open PNP.EGOWSubadditiveRankMeasureCore

/-! ## Section 1: Lovett's Bias-Multiplicativity and Analytic-Rank Subadditivity -/

/-- For `1`-mode tensors (`dims : Fin 1 → Nat`), `prefixCard F dims = 1`. -/
private theorem prefixCard_fin1 {F : Type*} [Field F] [Fintype F] (dims : Fin 1 → Nat) :
    prefixCard F dims = 1 := by
  simp [prefixCard]

/-- A `1`-mode tensor (`dims : Fin 1 → Nat`) has `biasQ T = 1` if `T = 0` and `0` otherwise. -/
theorem biasQ_fin1_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {dims : Fin 1 → Nat} (T : MTensor F dims) :
    biasQ T = if T = 0 then 1 else 0 := by
  have hpc : prefixCard F dims = 1 := prefixCard_fin1 dims
  have hslice : ∀ x' : (j : Fin 0) → Fin (dims j.castSucc) → F,
      sliceLast T x' = fun i =>
        T (fun m => Fin.cast (congrArg dims (Fin.eq_zero m).symm) i) := by
    intro x'
    funext i
    dsimp only [sliceLast]
    have huniq : Unique ((j : Fin 0) → Fin (dims j.castSucc)) := inferInstance
    rw [Fintype.sum_unique]
    have hidx : snocIdx (default : (j : Fin 0) → Fin (dims j.castSucc)) i =
        fun m => Fin.cast (congrArg dims (Fin.eq_zero m).symm) i := by
      funext m
      have hm : m = 0 := Fin.eq_zero m
      subst hm
      change Fin.snoc (α := fun r => Fin (dims r))
        (default : (j : Fin 0) → Fin (dims j.castSucc)) i (Fin.last 0) = i
      rw [Fin.snoc_last]
    rw [hidx, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have hcond : ∀ x' : (j : Fin 0) → Fin (dims j.castSucc) → F, sliceLast T x' = 0 ↔ T = 0 := by
    intro x'
    rw [hslice x']
    constructor
    · intro h
      funext idx
      have h0 := congrFun h (idx 0)
      have hidx : (fun m => Fin.cast (congrArg dims (Fin.eq_zero m).symm) (idx 0)) = idx := by
        funext m
        have hm : m = 0 := Fin.eq_zero m
        subst hm
        rfl
      rw [hidx] at h0
      exact h0
    · intro h
      subst h
      rfl
  rw [biasQ, hpc, zeroFiberCount]
  by_cases hT : T = 0
  · subst hT
    simp only [↓reduceIte]
    have hcard : (Finset.univ.filter fun x' : (j : Fin 0) → Fin (dims j.castSucc) → F =>
        sliceLast (0 : MTensor F dims) x' = 0).card = 1 := by
      rw [Finset.filter_true_of_mem (fun x' _ => (hcond x').mpr rfl)]
      simp
    simpa using hcard
  · simp only [hT, ↓reduceIte]
    have hcard : (Finset.univ.filter fun x' : (j : Fin 0) → Fin (dims j.castSucc) → F =>
        sliceLast T x' = 0).card = 0 := by
      rw [Finset.filter_false_of_mem (fun x' _ => by simp [hcond x', hT])]
      simp
    simpa using hcard

/-- Base case (`d = 0`, i.e., `1`-mode tensors) of bias multiplicativity under addition. -/
theorem biasQ_add_ge_mul_fin1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {dims : Fin 1 → Nat} (A B : MTensor F dims) :
    biasQ A * biasQ B ≤ biasQ (A + B) := by
  rw [biasQ_fin1_eq A, biasQ_fin1_eq B, biasQ_fin1_eq (A + B)]
  by_cases hA : A = 0 <;> by_cases hB : B = 0
  · subst hA; subst hB; simp
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]; split_ifs <;> norm_num

/-- **Character-Sum Coupling Lemma (Lovett '19, Lemma 2.1):**
For any `(d + 2)`-tensors `A, B : MTensor F dims`, the average of `biasQ (restrictHead A u) *
biasQ (restrictHead B u)` over `u : Fin (dims 0) → F` is at least `biasQ A * biasQ B`. -/
theorem avg_biasQ_restrictHead_mul_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (A B : MTensor F dims) :
    biasQ A * biasQ B ≤
      (∑ u : Fin (dims 0) → F, biasQ (restrictHead A u) * biasQ (restrictHead B u)) /
        ((Fintype.card F ^ dims 0 : Nat) : ℚ) := by
  let χ := finiteFieldStdChar F
  have hχ : χ ≠ 1 := finiteFieldStdChar_ne_one F
  let Q0 : Nat := Fintype.card F ^ dims 0
  let M : Nat := Fintype.card F ^ (∑ j : Fin (d + 1), dims j.succ)
  let X' := (j : Fin (d + 1)) → (Fin (dims j.succ) → F)
  have hQ0_pos : 0 < Q0 := Nat.pow_pos Fintype.card_pos
  have hM_pos : 0 < M := Nat.pow_pos Fintype.card_pos
  have hM_eq : suffixCardHead F dims = M := rfl
  have heval_sum : ∀ (u : Fin (dims 0) → F) (y z : X'),
      evalMTensor (restrictHead A u) y + evalMTensor (restrictHead B u) z =
        ∑ i : Fin (dims 0), (sliceHead A y i + sliceHead B z i) * u i := by
    intro u y z
    rw [evalMTensor_restrictHead, evalMTensor_restrictHead]
    rw [evalMTensor_eq_sum_sliceHead A (consArg u y)]
    rw [evalMTensor_eq_sum_sliceHead B (consArg u z)]
    have hy : (fun j : Fin (d + 1) => consArg u y j.succ) = y := by
      ext j r; rfl
    have hz : (fun j : Fin (d + 1) => consArg u z j.succ) = z := by
      ext j r; rfl
    rw [hy, hz]
    simp only [consArg, Fin.cons_zero, add_mul, Finset.sum_add_distrib]
  have hLHS :
      (∑ u : Fin (dims 0) → F,
        (∑ y : X', χ (evalMTensor (restrictHead A u) y)) *
          (∑ z : X', χ (evalMTensor (restrictHead B u) z))) =
      ((M : ℂ) ^ 2) *
        (∑ u : Fin (dims 0) → F,
          ((biasQ (restrictHead A u) * biasQ (restrictHead B u) : ℚ) : ℂ)) := by
    have hterm : ∀ u : Fin (dims 0) → F,
        (∑ y : X', χ (evalMTensor (restrictHead A u) y)) *
            (∑ z : X', χ (evalMTensor (restrictHead B u) z)) =
          ((M : ℂ) ^ 2) *
            ((biasQ (restrictHead A u) * biasQ (restrictHead B u) : ℚ) : ℂ) := by
      intro u
      have hA := charAvg_eq_biasQ hχ (restrictHead A u)
      have hB := charAvg_eq_biasQ hχ (restrictHead B u)
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      have hA' : (∑ y : X', χ (evalMTensor (restrictHead A u) y)) =
          (M : ℂ) * (biasQ (restrictHead A u) : ℂ) := by
        rw [(div_eq_iff hMne).mp hA, mul_comm]
      have hB' : (∑ z : X', χ (evalMTensor (restrictHead B u) z)) =
          (M : ℂ) * (biasQ (restrictHead B u) : ℂ) := by
        rw [(div_eq_iff hMne).mp hB, mul_comm]
      rw [hA', hB']
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  have hRHS :
      (∑ u : Fin (dims 0) → F,
        (∑ y : X', χ (evalMTensor (restrictHead A u) y)) *
          (∑ z : X', χ (evalMTensor (restrictHead B u) z))) =
      ((Q0 * (Finset.univ.filter fun p : X' × X' =>
        sliceHead A p.1 + sliceHead B p.2 = 0).card : Nat) : ℂ) := by
    have hprod : ∀ u : Fin (dims 0) → F,
        (∑ y : X', χ (evalMTensor (restrictHead A u) y)) *
            (∑ z : X', χ (evalMTensor (restrictHead B u) z)) =
          ∑ p : X' × X', χ (∑ i : Fin (dims 0), (sliceHead A p.1 i + sliceHead B p.2 i) * u i) := by
      intro u
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      rw [← AddChar.map_add_eq_mul, heval_sum]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    have hinner : ∀ p : X' × X',
        (∑ u : Fin (dims 0) → F,
          χ (∑ i : Fin (dims 0), (sliceHead A p.1 i + sliceHead B p.2 i) * u i)) =
        if sliceHead A p.1 + sliceHead B p.2 = 0 then (Q0 : ℂ) else 0 := by
      intro p
      exact sum_char_linear_functional hχ (sliceHead A p.1 + sliceHead B p.2)
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  have hcard_eq :
      (Q0 : ℚ) * ((Finset.univ.filter fun p : X' × X' =>
        sliceHead A p.1 + sliceHead B p.2 = 0).card : ℚ) =
      ((M : ℚ) ^ 2) *
        (∑ u : Fin (dims 0) → F, biasQ (restrictHead A u) * biasQ (restrictHead B u)) := by
    have hC : (((Q0 : ℚ) * ((Finset.univ.filter fun p : X' × X' =>
          sliceHead A p.1 + sliceHead B p.2 = 0).card : ℚ)) : ℂ) =
        ((((M : ℚ) ^ 2 *
          (∑ u : Fin (dims 0) → F, biasQ (restrictHead A u) * biasQ (restrictHead B u))) : ℚ) : ℂ) := by
      have h1 : (((Q0 * (Finset.univ.filter fun p : X' × X' =>
          sliceHead A p.1 + sliceHead B p.2 = 0).card : Nat) : ℂ)) =
          ((M : ℂ) ^ 2) *
            (∑ u : Fin (dims 0) → F,
              ((biasQ (restrictHead A u) * biasQ (restrictHead B u) : ℚ) : ℂ)) :=
        hRHS.symm.trans hLHS
      simpa using h1
    exact_mod_cast hC
  have hsub :
      (Finset.univ.filter fun y : X' => sliceHead A y = 0) ×ˢ
        (Finset.univ.filter fun z : X' => sliceHead B z = 0) ⊆
      Finset.univ.filter fun p : X' × X' => sliceHead A p.1 + sliceHead B p.2 = 0 := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ p, by rw [hp.1.2, hp.2.2, zero_add]⟩
  have hcard_le :
      zeroFiberCountHead A * zeroFiberCountHead B ≤
        (Finset.univ.filter fun p : X' × X' => sliceHead A p.1 + sliceHead B p.2 = 0).card := by
    rw [zeroFiberCountHead, zeroFiberCountHead, ← Finset.card_product]
    exact Finset.card_le_card hsub
  have hcard_le_Q :
      (Q0 : ℚ) * ((zeroFiberCountHead A : ℚ) * (zeroFiberCountHead B : ℚ)) ≤
        ((M : ℚ) ^ 2) *
          (∑ u : Fin (dims 0) → F, biasQ (restrictHead A u) * biasQ (restrictHead B u)) := by
    rw [← hcard_eq]
    have h1 : Q0 * (zeroFiberCountHead A * zeroFiberCountHead B) ≤
        Q0 * (Finset.univ.filter fun p : X' × X' => sliceHead A p.1 + sliceHead B p.2 = 0).card :=
      Nat.mul_le_mul_left Q0 hcard_le
    exact_mod_cast h1
  have hQ0_posQ : (0 : ℚ) < (Q0 : ℚ) := by exact_mod_cast hQ0_pos
  have hM_posQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
  have hbiasA : biasQ A = (zeroFiberCountHead A : ℚ) / (M : ℚ) := by
    rw [← biasQHead_eq_biasQ, biasQHead, hM_eq]
  have hbiasB : biasQ B = (zeroFiberCountHead B : ℚ) / (M : ℚ) := by
    rw [← biasQHead_eq_biasQ, biasQHead, hM_eq]
  rw [hbiasA, hbiasB]
  rw [le_div_iff₀ hQ0_posQ]
  have hdiv : ((zeroFiberCountHead A : ℚ) / (M : ℚ)) * ((zeroFiberCountHead B : ℚ) / (M : ℚ)) * (Q0 : ℚ) =
      ((Q0 : ℚ) * ((zeroFiberCountHead A : ℚ) * (zeroFiberCountHead B : ℚ))) / ((M : ℚ) ^ 2) := by
    ring
  rw [hdiv, div_le_iff₀ (pow_pos hM_posQ 2)]
  linarith [hcard_le_Q]

/-- **Lovett's Bias Multiplicativity Theorem (Lovett '19, Theorem 1.2):**
For every `d ≥ 0` and all `(d + 1)`-tensors `A, B : MTensor F dims`,
`biasQ A * biasQ B ≤ biasQ (A + B)`. -/
theorem biasQ_add_ge_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ {d : Nat} {dims : Fin (d + 1) → Nat} (A B : MTensor F dims),
      biasQ A * biasQ B ≤ biasQ (A + B)
  | 0, _, A, B => biasQ_add_ge_mul_fin1 A B
  | d + 1, dims, A, B => by
      have havg := avg_biasQ_restrictHead_mul_ge A B
      have hstep :
          (∑ u : Fin (dims 0) → F, biasQ (restrictHead A u) * biasQ (restrictHead B u)) ≤
            ∑ u : Fin (dims 0) → F, biasQ (restrictHead (A + B) u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [restrictHead_add]
        exact biasQ_add_ge_mul (restrictHead A u) (restrictHead B u)
      have hQ0_pos : (0 : ℚ) ≤ ((Fintype.card F ^ dims 0 : Nat) : ℚ) := by positivity
      have hdiv_le :
          (∑ u : Fin (dims 0) → F, biasQ (restrictHead A u) * biasQ (restrictHead B u)) /
              ((Fintype.card F ^ dims 0 : Nat) : ℚ) ≤
            (∑ u : Fin (dims 0) → F, biasQ (restrictHead (A + B) u)) /
              ((Fintype.card F ^ dims 0 : Nat) : ℚ) :=
        div_le_div_of_nonneg_right hstep hQ0_pos
      rw [← biasQ_eq_avg_restrictHead (A + B)] at hdiv_le
      exact havg.trans hdiv_le

/-- **Lovett's Analytic-Rank Subadditivity Theorem (Lovett '19, Theorem 1.2):**
For any `(d + 2)`-tensors `A, B : MTensor F dims` over a finite field `F`,
`analyticRank (A + B) ≤ analyticRank A + analyticRank B`. -/
theorem analyticRank_add_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (A B : MTensor F dims) :
    analyticRank (A + B) ≤ analyticRank A + analyticRank B := by
  have hmulQ : biasQ A * biasQ B ≤ biasQ (A + B) := biasQ_add_ge_mul A B
  have hmulR : (biasQ A : ℝ) * (biasQ B : ℝ) ≤ (biasQ (A + B) : ℝ) := by
    exact_mod_cast hmulQ
  have hposA : (0 : ℝ) < (biasQ A : ℝ) := by exact_mod_cast biasQ_pos A
  have hposB : (0 : ℝ) < (biasQ B : ℝ) := by exact_mod_cast biasQ_pos B
  have hlog_mono :
      Real.log ((biasQ A : ℝ) * (biasQ B : ℝ)) ≤ Real.log (biasQ (A + B) : ℝ) :=
    Real.log_le_log (mul_pos hposA hposB) hmulR
  rw [Real.log_mul hposA.ne' hposB.ne'] at hlog_mono
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hlogq : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq
  dsimp only [analyticRank, Real.logb]
  have hneg : -Real.log (biasQ (A + B) : ℝ) ≤
      -Real.log (biasQ A : ℝ) + -Real.log (biasQ B : ℝ) := by linarith
  have hdiv := div_le_div_of_nonneg_right hneg hlogq.le
  rw [add_div] at hdiv
  simpa [neg_div] using hdiv

/-- Finite-sum subadditivity of analytic rank:
`analyticRank (∑ i ∈ s, T i) ≤ ∑ i ∈ s, analyticRank (T i)`. -/
theorem analyticRank_sum_le {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (s : Finset ι) (T : ι → MTensor F dims) :
    analyticRank (∑ i ∈ s, T i) ≤ ∑ i ∈ s, analyticRank (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticRank_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      calc analyticRank (T a + ∑ i ∈ s, T i)
          ≤ analyticRank (T a) + analyticRank (∑ i ∈ s, T i) :=
              analyticRank_add_le (T a) (∑ i ∈ s, T i)
        _ ≤ analyticRank (T a) + ∑ i ∈ s, analyticRank (T i) := by
              linarith [ih]

/-! ## Section 2: Partition Rank and `analyticRank ≤ partitionRank` -/

/-- A `(d + 2)`-tensor `T : MTensor F dims` has **partition rank at most `1`** (or equals a
partition-rank-`1` tensor) when there exists a proper nonempty mode subset `S ⊆ Fin (d + 2)`
(`S.Nonempty ∧ Sᶜ.Nonempty`) and subtensors `A` on `S`, `B` on `Sᶜ` such that
`T idx = A (idx|_S) * B (idx|_{Sᶜ})`. Note that `0` satisfies `IsPartitionRankOne` cleanly via
`A = 0`, `B = 0`, matching EGOW/Lovett's convention for rank-1 generators. -/
def IsPartitionRankOne {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) : Prop :=
  ∃ (S : Finset (Fin (d + 2))),
    S.Nonempty ∧ Sᶜ.Nonempty ∧
    ∃ (A : ((m : {m : Fin (d + 2) // m ∈ S}) → Fin (dims m.1)) → F)
      (B : ((m : {m : Fin (d + 2) // m ∈ Sᶜ}) → Fin (dims m.1)) → F),
      ∀ idx : (m : Fin (d + 2)) → Fin (dims m),
        T idx = A (fun m => idx m.1) * B (fun m => idx m.1)

/-- `HasPartitionRankAtMost T r` holds when `T` is a sum of `r` partition-rank-`1` tensors. -/
def HasPartitionRankAtMost {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) (r : Nat) : Prop :=
  ∃ parts : Fin r → MTensor F dims, (∀ t, IsPartitionRankOne (parts t)) ∧ T = ∑ t : Fin r, parts t

/-- `IsPartitionRankOne` is closed under scalar multiplication. -/
theorem isPartitionRankOne_smul {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (c : F) {T : MTensor F dims} (hT : IsPartitionRankOne T) :
    IsPartitionRankOne (c • T) := by
  rcases hT with ⟨S, hS, hSc, A, B, hprod⟩
  refine ⟨S, hS, hSc, (fun idxS => c * A idxS), B, fun idx => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hprod idx, mul_assoc]

/-- The zero tensor has partition rank at most `0`. -/
theorem hasPartitionRankAtMost_zero {F : Type*} [CommSemiring F] {d : Nat}
    {dims : Fin (d + 2) → Nat} : HasPartitionRankAtMost (0 : MTensor F dims) 0 :=
  ⟨Fin.elim0, fun t => Fin.elim0 t, by simp⟩

/-- If `HasPartitionRankAtMost T 0`, then `T = 0`. -/
theorem eq_zero_of_hasPartitionRankAtMost_zero {F : Type*} [CommSemiring F] {d : Nat}
    {dims : Fin (d + 2) → Nat} {T : MTensor F dims} (h : HasPartitionRankAtMost T 0) :
    T = 0 := by
  rcases h with ⟨_, _, rfl⟩
  simp

/-- Monotonicity of `HasPartitionRankAtMost` under increasing `r`. -/
theorem hasPartitionRankAtMost_mono {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    {T : MTensor F dims} {r r' : Nat} (h : HasPartitionRankAtMost T r) (hle : r ≤ r') :
    HasPartitionRankAtMost T r' := by
  rcases h with ⟨parts, h1, rfl⟩
  have hzero : IsPartitionRankOne (0 : MTensor F dims) := by
    refine ⟨{0}, Finset.singleton_nonempty 0, ?_, 0, 0, fun _ => by simp⟩
    refine ⟨1, ?_⟩
    simp
  refine ⟨fun t : Fin r' => if ht : t.1 < r then parts ⟨t.1, ht⟩ else 0, ?_, ?_⟩
  · intro t
    dsimp only
    split_ifs with ht
    · exact h1 ⟨t.1, ht⟩
    · exact hzero
  · symm
    have hsum :
        (∑ t : Fin r', if ht : t.1 < r then parts ⟨t.1, ht⟩ else 0) =
          ∑ t ∈ (Finset.univ : Finset (Fin r')).filter (fun t : Fin r' => t.1 < r),
            if ht : t.1 < r then parts ⟨t.1, ht⟩ else 0 := by
      rw [← Finset.sum_filter_of_ne (p := fun t : Fin r' => t.1 < r)
        (f := fun t : Fin r' => if ht : t.1 < r then parts ⟨t.1, ht⟩ else 0)]
      intro t _ hne
      by_contra hnot
      exact hne (dite_eq_right (fun h => absurd h hnot))
    rw [hsum]
    symm
    refine Finset.sum_bij (fun (t : Fin r) _ => Fin.castLE hle t) ?_ ?_ ?_ ?_
    · intro t _
      simp
    · intro _ _ _ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ⟨⟨t.1, ht⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro t _
      simp [t.2]

/-- Subadditivity of `HasPartitionRankAtMost`: if `A` has partition rank `≤ r₁` and `B` has
partition rank `≤ r₂`, then `A + B` has partition rank `≤ r₁ + r₂`. -/
theorem hasPartitionRankAtMost_add {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    {A B : MTensor F dims} {r₁ r₂ : Nat}
    (hA : HasPartitionRankAtMost A r₁) (hB : HasPartitionRankAtMost B r₂) :
    HasPartitionRankAtMost (A + B) (r₁ + r₂) := by
  rcases hA with ⟨pA, hpA, rfl⟩
  rcases hB with ⟨pB, hpB, rfl⟩
  refine ⟨Fin.append pA pB, ?_, ?_⟩
  · intro t
    refine Fin.addCases ?_ ?_ t
    · intro i; simpa [Fin.append_left] using hpA i
    · intro j; simpa [Fin.append_right] using hpB j
  · rw [Fin.sum_univ_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.append_right]

/-- Every `(d + 2)`-tensor `T : MTensor F dims` admits a partition-rank decomposition of size at
most `dims 0` (by splitting along mode `0`). -/
theorem exists_hasPartitionRankAtMost {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) : ∃ r, HasPartitionRankAtMost T r ∧ r ≤ dims 0 := by
  refine ⟨dims 0, ?_, le_rfl⟩
  let S : Finset (Fin (d + 2)) := {0}
  have hS : S.Nonempty := Finset.singleton_nonempty 0
  have hSc : Sᶜ.Nonempty := ⟨1, by simp [S]⟩
  let parts : Fin (dims 0) → MTensor F dims := fun a idx =>
    if idx 0 = a then T idx else 0
  refine ⟨parts, ?_, ?_⟩
  · intro a
    let A : ((m : {m : Fin (d + 2) // m ∈ S}) → Fin (dims m.1)) → F := fun idxS =>
      if idxS ⟨0, Finset.mem_singleton_self 0⟩ = a then 1 else 0
    let B : ((m : {m : Fin (d + 2) // m ∈ Sᶜ}) → Fin (dims m.1)) → F := fun idxSc =>
      T (fun m => if hm : m = 0 then hm.symm ▸ a else idxSc ⟨m, by simp [S, hm]⟩)
    refine ⟨S, hS, hSc, A, B, fun idx => ?_⟩
    dsimp only [parts, A, B]
    by_cases h0 : idx 0 = a
    · simp only [h0, ↓reduceIte, one_mul]
      congr 1
      funext m
      split_ifs with hm
      · cases hm; exact h0
      · rfl
    · simp [h0]
  · funext idx
    rw [Finset.sum_apply, Finset.sum_eq_single (idx 0)]
    · simp [parts]
    · intro a _ hne
      simp [parts, hne.symm]
    · intro hm; exact absurd (Finset.mem_univ (idx 0)) hm

/-- **Partition Rank** of a `(d + 2)`-tensor `T : MTensor F dims`, defined as the minimum `r`
for which `HasPartitionRankAtMost T r` holds. -/
noncomputable def partitionRank {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) : Nat :=
  @Nat.find (fun r => HasPartitionRankAtMost T r) (Classical.decPred _)
    (let ⟨r, hr, _⟩ := exists_hasPartitionRankAtMost T; ⟨r, hr⟩)

/-- `T` admits a partition-rank decomposition of size `partitionRank T`. -/
theorem hasPartitionRankAtMost_partitionRank {F : Type*} [CommRing F] {d : Nat}
    {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    HasPartitionRankAtMost T (partitionRank T) :=
  @Nat.find_spec (fun r => HasPartitionRankAtMost T r) (Classical.decPred _) _

/-- Characterization `partitionRank T ≤ r ↔ HasPartitionRankAtMost T r`. -/
theorem partitionRank_le_iff {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    {T : MTensor F dims} {r : Nat} :
    partitionRank T ≤ r ↔ HasPartitionRankAtMost T r := by
  constructor
  · intro hle
    exact hasPartitionRankAtMost_mono (hasPartitionRankAtMost_partitionRank T) hle
  · intro h
    exact @Nat.find_min' (fun k => HasPartitionRankAtMost T k) (Classical.decPred _) _ r h

/-- Universal upper bound `partitionRank T ≤ dims 0`. -/
theorem partitionRank_le_dims_zero {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) : partitionRank T ≤ dims 0 := by
  rcases exists_hasPartitionRankAtMost T with ⟨r, hr, hle⟩
  exact (partitionRank_le_iff.mpr hr).trans hle

/-- `partitionRank 0 = 0`. -/
@[simp] theorem partitionRank_zero {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat} :
    partitionRank (0 : MTensor F dims) = 0 :=
  Nat.eq_zero_of_le_zero (partitionRank_le_iff.mpr hasPartitionRankAtMost_zero)

/-- `partitionRank T = 0 ↔ T = 0`. -/
theorem partitionRank_eq_zero_iff {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) : partitionRank T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have h0 : HasPartitionRankAtMost T 0 := partitionRank_le_iff.mp h.le
    exact eq_zero_of_hasPartitionRankAtMost_zero h0
  · intro h; subst h; exact partitionRank_zero

/-- Partition rank is subadditive: `partitionRank (A + B) ≤ partitionRank A + partitionRank B`. -/
theorem partitionRank_add_le {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (A B : MTensor F dims) : partitionRank (A + B) ≤ partitionRank A + partitionRank B :=
  partitionRank_le_iff.mpr
    (hasPartitionRankAtMost_add
      (hasPartitionRankAtMost_partitionRank A) (hasPartitionRankAtMost_partitionRank B))

/-- Partition rank is monotone under scalar multiplication (`partitionRank (c • T) ≤ partitionRank T`). -/
theorem partitionRank_smul_le {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (c : F) (T : MTensor F dims) : partitionRank (c • T) ≤ partitionRank T := by
  rcases hasPartitionRankAtMost_partitionRank T with ⟨parts, hp, hsum⟩
  refine partitionRank_le_iff.mpr ⟨fun t => c • parts t, fun t => isPartitionRankOne_smul c (hp t), ?_⟩
  conv_lhs => rw [hsum]
  rw [Finset.smul_sum]

/-- Nonzero scalar multiplication preserves partition rank (`partitionRank (c • T) = partitionRank T`). -/
theorem partitionRank_smul_eq {F : Type*} [Field F] {d : Nat} {dims : Fin (d + 2) → Nat}
    {c : F} (hc : c ≠ 0) (T : MTensor F dims) :
    partitionRank (c • T) = partitionRank T := by
  apply le_antisymm (partitionRank_smul_le c T)
  have hinv := partitionRank_smul_le c⁻¹ (c • T)
  rw [inv_smul_smul₀ hc] at hinv
  exact hinv

/-- Every partition-rank-`1` tensor has `biasQ T ≥ |F|⁻¹`, proven directly from nullity-rank on
any coordinate vector inside a nonempty factor `S`. -/
theorem biasQ_isPartitionRankOne_ge_inv_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} {T : MTensor F dims} (hT : IsPartitionRankOne T) :
    (Fintype.card F : ℚ)⁻¹ ≤ biasQ T := by
  classical
  rcases hT with ⟨S, hS, hSc, A, B, hprod⟩
  obtain ⟨m₁, hm₁⟩ := hS
  obtain ⟨m₀, hm₀⟩ := hSc
  have hm₀_not_S : m₀ ∉ S := Finset.mem_compl.mp hm₀
  have hm₁_ne_m₀ : m₁ ≠ m₀ := fun heq => hm₀_not_S (heq ▸ hm₁)
  obtain ⟨j₁, rfl⟩ := Fin.exists_succAbove_eq hm₁_ne_m₀
  -- Map each `m ∈ S` to its unique `Fin (d + 1)` index `idxOfMode m` with `m₀.succAbove (idxOfMode m) = m.1`.
  let idxOfMode (m : {m : Fin (d + 2) // m ∈ S}) : Fin (d + 1) :=
    (Fin.exists_succAbove_eq (fun (heq : m.1 = m₀) => hm₀_not_S (heq ▸ m.2))).choose
  have hidxOfMode (m : {m : Fin (d + 2) // m ∈ S}) : m₀.succAbove (idxOfMode m) = m.1 :=
    (Fin.exists_succAbove_eq (fun (heq : m.1 = m₀) => hm₀_not_S (heq ▸ m.2))).choose_spec
  -- Define `evalA` on `(m : {m // m ∈ S}) → Fin (dims m.1) → F`.
  let evalA : ((m : {m : Fin (d + 2) // m ∈ S}) → Fin (dims m.1) → F) → F :=
    fun xS => ∑ idxS : ((m : {m : Fin (d + 2) // m ∈ S}) → Fin (dims m.1)),
      A idxS * ∏ m : {m : Fin (d + 2) // m ∈ S}, xS m (idxS m)
  -- Define restriction of `x' : (j : Fin (d + 1)) → Fin (dims (m₀.succAbove j)) → F` to `S`.
  let projS :
      ((j : Fin (d + 1)) → Fin (dims (m₀.succAbove j)) → F) →
      ((m : {m : Fin (d + 2) // m ∈ S}) → Fin (dims m.1) → F) :=
    fun x' m i => x' (idxOfMode m) (Fin.cast (congrArg dims (hidxOfMode m).symm) i)
  -- Show that whenever `evalA (projS x') = 0`, we have `sliceAt T m₀ x' = 0`.
  have hslice_zero_of_evalA :
      ∀ x' : (j : Fin (d + 1)) → Fin (dims (m₀.succAbove j)) → F,
        evalA (projS x') = 0 → sliceAt T m₀ x' = 0 := by
    intro x' hzero
    let e := piSplitAtMode m₀ (fun m => Fin (dims m) → F)
    have he_succ : ∀ (u : Fin (dims m₀) → F) (j : Fin (d + 1)) (r : Fin (dims (m₀.succAbove j))),
        e.symm (u, x') (m₀.succAbove j) r = x' j r := by
      intro u j r; simp [e, piSplitAtMode]
    have he_mode : ∀ (u : Fin (dims m₀) → F) (m : {m : Fin (d + 2) // m ∈ S}) (y : Fin (dims m.1)),
        (e.symm (u, x')) m.1 y = projS x' m y := by
      intro u m y
      dsimp only [projS]
      have hmv : ∀ (mv : Fin (d + 2)) (y' : Fin (dims mv)) (j : Fin (d + 1))
          (h : m₀.succAbove j = mv),
          (e.symm (u, x')) mv y' = x' j (Fin.cast (congrArg dims h.symm) y') := by
        intro mv y' j h
        subst h
        exact he_succ u j y'
      exact hmv m.1 y (idxOfMode m) (hidxOfMode m)
    have hmult : ∀ u : Fin (dims m₀) → F,
        evalMTensor T (e.symm (u, x')) =
          evalA (projS x') *
            (∑ idxSc : ((m : {m : Fin (d + 2) // m ∈ Sᶜ}) → Fin (dims m.1)),
              B idxSc * ∏ m : {m : Fin (d + 2) // m ∈ Sᶜ}, e.symm (u, x') m.1 (idxSc m)) := by
      intro u
      let eIdx :
          ((m : Fin (d + 2)) → Fin (dims m)) ≃
            ((m : {m : Fin (d + 2) // m ∈ S}) → Fin (dims m.1)) ×
            ((m : {m : Fin (d + 2) // m ∈ Sᶜ}) → Fin (dims m.1)) :=
        { toFun := fun idx => (fun m => idx m.1, fun m => idx m.1)
          invFun := fun p m =>
            if hm : m ∈ S then p.1 ⟨m, hm⟩ else p.2 ⟨m, Finset.mem_compl.mpr hm⟩
          left_inv := fun idx => by
            funext m; dsimp only; split_ifs <;> rfl
          right_inv := fun p => by
            rcases p with ⟨pS, pSc⟩
            refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
            · simp [m.2]
            · simp [Finset.mem_compl.mp m.2] }
      dsimp only [evalMTensor, evalA]
      rw [← Equiv.sum_comp eIdx.symm, Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idxS _ => Finset.sum_congr rfl fun idxSc _ => ?_
      have hTval : T (eIdx.symm (idxS, idxSc)) = A idxS * B idxSc := by
        rw [hprod]
        have h1 : (fun m : {m // m ∈ S} => eIdx.symm (idxS, idxSc) m.1) = idxS := by
          ext m; simp [eIdx, m.2]
        have h2 : (fun m : {m // m ∈ Sᶜ} => eIdx.symm (idxS, idxSc) m.1) = idxSc := by
          ext m; simp [eIdx, Finset.mem_compl.mp m.2]
        rw [h1, h2]
      have hprod_val :
          (∏ m : Fin (d + 2), e.symm (u, x') m (eIdx.symm (idxS, idxSc) m)) =
            (∏ m : {m : Fin (d + 2) // m ∈ S}, projS x' m (idxS m)) *
              (∏ m : {m : Fin (d + 2) // m ∈ Sᶜ}, e.symm (u, x') m.1 (idxSc m)) := by
        let f : Fin (d + 2) → F := fun m => e.symm (u, x') m (eIdx.symm (idxS, idxSc) m)
        have hsplit : (∏ m : Fin (d + 2), f m) =
            (∏ m ∈ S, f m) * (∏ m ∈ Sᶜ, f m) :=
          (Finset.prod_mul_prod_compl S f).symm
        change (∏ m : Fin (d + 2), f m) = _
        rw [hsplit]
        refine congrArg₂ (· * ·) ?_ ?_
        · rw [← Finset.prod_coe_sort S f]
          refine Finset.prod_congr rfl fun m _ => ?_
          have hidxS : eIdx.symm (idxS, idxSc) m.1 = idxS m := by simp [eIdx, m.2]
          dsimp only [f]
          rw [hidxS]
          exact he_mode u m (idxS m)
        · rw [← Finset.prod_coe_sort Sᶜ f]
          refine Finset.prod_congr rfl fun m _ => ?_
          have hidxSc : eIdx.symm (idxS, idxSc) m.1 = idxSc m := by
            simp [eIdx, Finset.mem_compl.mp m.2]
          dsimp only [f]
          rw [hidxSc]
      rw [hTval, hprod_val]
      ring
    funext i
    let ei : Fin (dims m₀) → F := fun r => if r = i then 1 else 0
    have hev : evalMTensor T (e.symm (ei, x')) = sliceAt T m₀ x' i := by
      rw [evalMTensor_eq_sum_sliceAt T m₀]
      have h1 : e.symm (ei, x') m₀ = ei := by simp [e, piSplitAtMode]
      have h2 : (fun j : Fin (d + 1) => e.symm (ei, x') (m₀.succAbove j)) = x' := by
        ext j r; exact he_succ ei j r
      rw [h1, h2]
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro r _ hr; simp [ei, hr]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [← hev, hmult ei, hzero, zero_mul]
    rfl
  -- Count `x'` satisfying `evalA (projS x') = 0` by splitting off coordinate `j₁`.
  let eArg : ((j : Fin (d + 1)) → Fin (dims (m₀.succAbove j)) → F) ≃
      (Fin (dims (m₀.succAbove j₁)) → F) × ((j : { j : Fin (d + 1) // j ≠ j₁ }) →
        Fin (dims (m₀.succAbove j.1)) → F) :=
    { toFun := fun x' => (x' j₁, fun j => x' j.1)
      invFun := fun p j => if h : j = j₁ then h.symm ▸ p.1 else p.2 ⟨j, h⟩
      left_inv := fun x' => by
        ext j r
        dsimp only
        split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun p => by
        rcases p with ⟨v, x''⟩
        refine Prod.ext ?_ ?_
        · ext r; simp
        · ext j r; simp [j.2] }
  have hcount :
      Fintype.card F *
          (Finset.univ.filter fun x' : (j : Fin (d + 1)) → Fin (dims (m₀.succAbove j)) → F =>
            evalA (projS x') = 0).card ≥
        prefixCardAt F dims m₀ := by
    have hsplit :
        (Finset.univ.filter fun x' : (j : Fin (d + 1)) → Fin (dims (m₀.succAbove j)) → F =>
          evalA (projS x') = 0).card =
        ∑ x'' : ((j : { j : Fin (d + 1) // j ≠ j₁ }) → Fin (dims (m₀.succAbove j.1)) → F),
          (Finset.univ.filter fun v : Fin (dims (m₀.succAbove j₁)) → F =>
            evalA (projS (eArg.symm (v, x''))) = 0).card := by
      have hbij :
          (Finset.univ.filter fun x' : (j : Fin (d + 1)) → Fin (dims (m₀.succAbove j)) → F =>
            evalA (projS x') = 0).card =
          (Finset.univ.sigma fun x'' :
              ((j : { j : Fin (d + 1) // j ≠ j₁ }) → Fin (dims (m₀.succAbove j.1)) → F) =>
            Finset.univ.filter fun v : Fin (dims (m₀.succAbove j₁)) → F =>
              evalA (projS (eArg.symm (v, x''))) = 0).card := by
        refine Finset.card_bij
          (fun x' _ => ⟨(eArg x').2, (eArg x').1⟩)
          (fun x' hx' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
            have hinv : eArg.symm ((eArg x').1, (eArg x').2) = x' := eArg.left_inv x'
            change evalA (projS (eArg.symm ((eArg x').1, (eArg x').2))) = 0
            rw [hinv]
            exact hx')
          (fun x₁ _ x₂ _ h => by
            have h1 : (eArg x₁).2 = (eArg x₂).2 := congrArg Sigma.fst h
            have h2 : (eArg x₁).1 = (eArg x₂).1 := eq_of_heq (Sigma.ext_iff.mp h).2
            exact eArg.injective (Prod.ext h2 h1))
          (fun p hp => by
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
            refine ⟨eArg.symm (p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, ?_⟩
            rw [eArg.apply_symm_apply])
      rw [hbij, Finset.card_sigma]
    -- For every fixed `x''`, `v ↦ evalA (projS (eArg.symm (v, x'')))` is an `F`-linear functional!
    have hlinear : ∀ x'' : ((j : { j : Fin (d + 1) // j ≠ j₁ }) → Fin (dims (m₀.succAbove j.1)) → F),
        Fintype.card F *
            (Finset.univ.filter fun v : Fin (dims (m₀.succAbove j₁)) → F =>
              evalA (projS (eArg.symm (v, x''))) = 0).card ≥
          Fintype.card (Fin (dims (m₀.succAbove j₁)) → F) := by
      intro x''
      let m1S : { m : Fin (d + 2) // m ∈ S } := ⟨m₀.succAbove j₁, hm₁⟩
      have hidx_m1S : idxOfMode m1S = j₁ :=
        Fin.succAbove_right_injective (hidxOfMode m1S)
      have hproj_split : ∀ (v : Fin (dims (m₀.succAbove j₁)) → F),
          (projS (eArg.symm (v, x'')) m1S = v) ∧
          (∀ m : { m : Fin (d + 2) // m ∈ S }, m ≠ m1S →
            projS (eArg.symm (v, x'')) m = projS (eArg.symm (0, x'')) m) := by
        intro v
        constructor
        · ext i
          dsimp only [projS]
          have hmv : ∀ (j : Fin (d + 1)) (hj : j = j₁) (i' : Fin (dims (m₀.succAbove j))),
              eArg.symm (v, x'') j i' = v (Fin.cast (congrArg (dims ∘ m₀.succAbove) hj) i') := by
            intro j hj i'
            subst hj
            simp [eArg]
          rw [hmv (idxOfMode m1S) hidx_m1S _]
          rfl
        · intro m hm
          have hne_idx : idxOfMode m ≠ j₁ := by
            intro heq
            apply hm
            apply Subtype.ext
            have := hidxOfMode m
            rw [heq] at this
            exact this.symm
          ext i
          dsimp only [projS, eArg]
          simp [hne_idx]
      let cVec : Fin (dims (m₀.succAbove j₁)) → F := fun i =>
        ∑ idxS ∈ Finset.univ.filter (fun idxS : ((m : {m // m ∈ S}) → Fin (dims m.1)) =>
            idxS m1S = i),
          A idxS * ∏ m ∈ Finset.univ.erase m1S, projS (eArg.symm (0, x'')) m (idxS m)
      have heval_lin : ∀ v : Fin (dims (m₀.succAbove j₁)) → F,
          evalA (projS (eArg.symm (v, x''))) =
            ∑ i : Fin (dims (m₀.succAbove j₁)), cVec i * v i := by
        intro v
        dsimp only [evalA]
        have hterm : ∀ idxS : ((m : {m // m ∈ S}) → Fin (dims m.1)),
            A idxS * ∏ m : {m // m ∈ S}, projS (eArg.symm (v, x'')) m (idxS m) =
              (A idxS * ∏ m ∈ Finset.univ.erase m1S, projS (eArg.symm (0, x'')) m (idxS m)) *
                v (idxS m1S) := by
          intro idxS
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m1S)]
          have h1 : projS (eArg.symm (v, x'')) m1S (idxS m1S) = v (idxS m1S) :=
            congrFun (hproj_split v).1 (idxS m1S)
          have h2 : (∏ m ∈ Finset.univ.erase m1S, projS (eArg.symm (v, x'')) m (idxS m)) =
              ∏ m ∈ Finset.univ.erase m1S, projS (eArg.symm (0, x'')) m (idxS m) :=
            Finset.prod_congr rfl fun m hm =>
              congrFun ((hproj_split v).2 m (Finset.mem_erase.mp hm).1) (idxS m)
          rw [h1, h2]
          ring
        simp_rw [hterm]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun idxS => idxS m1S)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [cVec]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun idxS hidxS => ?_
        rw [(Finset.mem_filter.mp hidxS).2]
      let L : (Fin (dims (m₀.succAbove j₁)) → F) →ₗ[F] F :=
        { toFun := fun v => ∑ i : Fin (dims (m₀.succAbove j₁)), cVec i * v i
          map_add' := fun u w => by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      have hcard_ker :
          (Finset.univ.filter fun v : Fin (dims (m₀.succAbove j₁)) → F =>
            evalA (projS (eArg.symm (v, x''))) = 0).card =
          Fintype.card (LinearMap.ker L) := by
        refine Finset.card_bij
          (fun v hv => ⟨v, by
            rw [LinearMap.mem_ker]
            change ∑ i : Fin (dims (m₀.succAbove j₁)), cVec i * v i = 0
            rw [← heval_lin v]
            exact (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun v _ => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [heval_lin]
            exact v.2⟩, rfl⟩)
      rw [hcard_ker, Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L)]
      have hnull := LinearMap.finrank_range_add_finrank_ker L
      have hrange : Module.finrank F (LinearMap.range L) ≤ 1 := by
        have h1 : Module.finrank F (LinearMap.range L) ≤ Module.finrank F F :=
          Submodule.finrank_le (LinearMap.range L)
        simpa using h1
      have hfin_le : Module.finrank F (Fin (dims (m₀.succAbove j₁)) → F) ≤
          1 + Module.finrank F (LinearMap.ker L) := by
        omega
      have hpow_le : Fintype.card F ^ Module.finrank F (Fin (dims (m₀.succAbove j₁)) → F) ≤
          Fintype.card F ^ (1 + Module.finrank F (LinearMap.ker L)) :=
        Nat.pow_le_pow_right Fintype.card_pos hfin_le
      rw [← Module.card_eq_pow_finrank (K := F) (V := Fin (dims (m₀.succAbove j₁)) → F)] at hpow_le
      rw [pow_add, pow_one] at hpow_le
      exact hpow_le
    rw [hsplit, Finset.mul_sum]
    have hsum_ge :
        ∑ x'' : ((j : { j : Fin (d + 1) // j ≠ j₁ }) → Fin (dims (m₀.succAbove j.1)) → F),
            Fintype.card (Fin (dims (m₀.succAbove j₁)) → F) ≤
          ∑ x'' : ((j : { j : Fin (d + 1) // j ≠ j₁ }) → Fin (dims (m₀.succAbove j.1)) → F),
            Fintype.card F *
              (Finset.univ.filter fun v : Fin (dims (m₀.succAbove j₁)) → F =>
                evalA (projS (eArg.symm (v, x''))) = 0).card :=
      Finset.sum_le_sum fun x'' _ => hlinear x''
    have hprod_card :
        (∑ _x'' : ((j : { j : Fin (d + 1) // j ≠ j₁ }) → Fin (dims (m₀.succAbove j.1)) → F),
            Fintype.card (Fin (dims (m₀.succAbove j₁)) → F)) =
          prefixCardAt F dims m₀ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have heq_card :
          Fintype.card ((j : Fin (d + 1)) → Fin (dims (m₀.succAbove j)) → F) =
            Fintype.card ((Fin (dims (m₀.succAbove j₁)) → F) ×
              ((j : { j : Fin (d + 1) // j ≠ j₁ }) → Fin (dims (m₀.succAbove j.1)) → F)) :=
        Fintype.card_congr eArg
      rw [Fintype.card_prod] at heq_card
      have hlhs : Fintype.card ((j : Fin (d + 1)) → Fin (dims (m₀.succAbove j)) → F) =
          prefixCardAt F dims m₀ := by
        simp [prefixCardAt, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
      rw [← hlhs, heq_card, mul_comm]
    rw [hprod_card] at hsum_ge
    exact hsum_ge
  have hzf_ge :
      (Finset.univ.filter fun x' : (j : Fin (d + 1)) → Fin (dims (m₀.succAbove j)) → F =>
        evalA (projS x') = 0).card ≤ zeroFiberCountAt T m₀ := by
    rw [zeroFiberCountAt]
    refine Finset.card_le_card fun x' hx' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
    exact hslice_zero_of_evalA x' hx'
  have hq_zf : prefixCardAt F dims m₀ ≤ Fintype.card F * zeroFiberCountAt T m₀ :=
    hcount.trans (Nat.mul_le_mul_left _ hzf_ge)
  rw [← biasQAt_eq_biasQ T m₀, biasQAt]
  have hq_pos : (0 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos
  have hpc_pos : (0 : ℚ) < (prefixCardAt F dims m₀ : ℚ) := by
    exact_mod_cast prefixCardAt_pos F dims m₀
  rw [inv_eq_one_div, div_le_div_iff₀ hq_pos hpc_pos]
  have hmul_le : (prefixCardAt F dims m₀ : ℚ) ≤ (Fintype.card F : ℚ) * (zeroFiberCountAt T m₀ : ℚ) := by
    exact_mod_cast hq_zf
  linarith [hmul_le]

/-- Every partition-rank-`1` tensor has analytic rank at most `1`. -/
theorem analyticRank_isPartitionRankOne_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} {T : MTensor F dims} (hT : IsPartitionRankOne T) :
    analyticRank T ≤ 1 := by
  have hqrat : (Fintype.card F : ℚ)⁻¹ ≤ biasQ T :=
    biasQ_isPartitionRankOne_ge_inv_card hT
  have hinv : ((Fintype.card F : ℝ)⁻¹) ≤ (biasQ T : ℝ) := by
    have h1 : (((Fintype.card F : ℚ)⁻¹ : ℚ) : ℝ) ≤ (biasQ T : ℝ) := by exact_mod_cast hqrat
    simpa using h1
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := lt_trans zero_lt_one hq
  have hlogq : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq
  have hlog : Real.log ((Fintype.card F : ℝ)⁻¹) ≤ Real.log (biasQ T : ℝ) :=
    Real.log_le_log (inv_pos.mpr hq_pos) hinv
  rw [Real.log_inv] at hlog
  dsimp only [analyticRank, Real.logb]
  rw [← neg_div, div_le_one hlogq]
  linarith

/-- Bias bound via partition rank: `biasQ T ≥ |F|^(-partitionRank T)`. -/
theorem biasQ_ge_inv_pow_partitionRank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    ((Fintype.card F : ℚ) ^ partitionRank T)⁻¹ ≤ biasQ T := by
  rcases hasPartitionRankAtMost_partitionRank T with ⟨parts, hparts, hsum⟩
  have hgen : ∀ (r : Nat) (ps : Fin r → MTensor F dims),
      (∀ t, IsPartitionRankOne (ps t)) →
      ((Fintype.card F : ℚ) ^ r)⁻¹ ≤ biasQ (∑ t : Fin r, ps t) := by
    intro r
    induction r with
    | zero =>
        intro ps _
        simp [biasQ_zero]
    | succ r ih =>
        intro ps hps
        rw [Fin.sum_univ_succ]
        have hmul := biasQ_add_ge_mul (ps 0) (∑ i : Fin r, ps i.succ)
        have h0 := biasQ_isPartitionRankOne_ge_inv_card (hps 0)
        have htail := ih (fun i => ps i.succ) (fun i => hps i.succ)
        have hnonneg0 : (0 : ℚ) ≤ ((Fintype.card F : ℚ)⁻¹) := by positivity
        have hnonneg1 : (0 : ℚ) ≤ biasQ (∑ i : Fin r, ps i.succ) := (biasQ_pos _).le
        have hpow : ((Fintype.card F : ℚ) ^ (r + 1))⁻¹ =
            (Fintype.card F : ℚ)⁻¹ * ((Fintype.card F : ℚ) ^ r)⁻¹ := by
          rw [pow_succ', mul_inv]
        rw [hpow]
        exact (mul_le_mul h0 htail (by positivity) (biasQ_pos _).le).trans hmul
  conv_rhs => rw [hsum]
  exact hgen (partitionRank T) parts hparts

/-- **Lovett's Theorem (`analyticRank ≤ partitionRank`, Lovett '19, Theorem 1.5):**
For every `(d + 2)`-tensor `T : MTensor F dims` over a finite field `F`,
`analyticRank T ≤ (partitionRank T : ℝ)`. -/
theorem analyticRank_le_partitionRank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    analyticRank T ≤ (partitionRank T : ℝ) := by
  rcases hasPartitionRankAtMost_partitionRank T with ⟨parts, hparts, hsum⟩
  conv_lhs => rw [hsum]
  calc analyticRank (∑ t : Fin (partitionRank T), parts t)
      ≤ ∑ t : Fin (partitionRank T), analyticRank (parts t) :=
          analyticRank_sum_le Finset.univ parts
    _ ≤ ∑ _t : Fin (partitionRank T), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => analyticRank_isPartitionRankOne_le_one (hparts t)
    _ = (partitionRank T : ℝ) := by simp

/-! ## Section 3: Instantiating `EGOWSubadditiveRankMeasureCore.SubadditiveMeasure` -/

/-- Integer ceiling of analytic rank, `⌈analyticRank T⌉₊`. -/
noncomputable def analyticRankCeil {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) : Nat :=
  Nat.ceil (analyticRank T)

/-- `analyticRankCeil 0 = 0`. -/
@[simp] theorem analyticRankCeil_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} :
    analyticRankCeil (0 : MTensor F dims) = 0 := by
  simp [analyticRankCeil, analyticRank_zero]

/-- `analyticRankCeil` is subadditive: `⌈ar(A + B)⌉ ≤ ⌈ar(A)⌉ + ⌈ar(B)⌉`. -/
theorem analyticRankCeil_add_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (A B : MTensor F dims) :
    analyticRankCeil (A + B) ≤ analyticRankCeil A + analyticRankCeil B := by
  dsimp only [analyticRankCeil]
  exact (Nat.ceil_mono (analyticRank_add_le A B)).trans
    (Nat.ceil_add_le (analyticRank A) (analyticRank B))

/-- `analyticRankCeil` is scalar-monotone: `⌈ar(c • T)⌉ ≤ ⌈ar(T)⌉`. -/
theorem analyticRankCeil_smul_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (c : F) (T : MTensor F dims) :
    analyticRankCeil (c • T) ≤ analyticRankCeil T :=
  Nat.ceil_mono (analyticRank_smul_le c T)

/-- `analyticRankCeil T ≤ partitionRank T` (since `partitionRank T` is an integer). -/
theorem analyticRankCeil_le_partitionRank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    analyticRankCeil T ≤ partitionRank T :=
  Nat.ceil_le.mpr (analyticRank_le_partitionRank T)

/-- **Analytic-Rank `SubadditiveMeasure` Instance:**
On `TensorSpace F (d + 2) n` (= `MTensor F (fun _ => n)`), `T ↦ Nat.ceil (analyticRank T)`
satisfies the full `EGOWSubadditiveRankMeasureCore.SubadditiveMeasure` interface! -/
noncomputable def analyticRankSubadditiveMeasure (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d n : Nat) :
    SubadditiveMeasure F (TensorSpace F (d + 2) n) where
  val := fun T => analyticRankCeil (T : MTensor F (fun _ : Fin (d + 2) => n))
  zero_eq := analyticRankCeil_zero
  add_le := fun A B => analyticRankCeil_add_le A B
  smul_le := fun c T => analyticRankCeil_smul_le c T

/-- **Partition-Rank `SubadditiveMeasure` Instance** on `TensorSpace F (d + 2) n`. -/
noncomputable def partitionRankSubadditiveMeasure (F : Type*) [CommRing F] (d n : Nat) :
    SubadditiveMeasure F (TensorSpace F (d + 2) n) where
  val := fun T => partitionRank (T : MTensor F (fun _ : Fin (d + 2) => n))
  zero_eq := partitionRank_zero
  add_le := fun A B => partitionRank_add_le A B
  smul_le := fun c T => partitionRank_smul_le c T

/-- Every rank-`1` tensor (`EGOWSubadditiveRankMeasureCore.rankOneTensor`) on `d + 2` modes is
partition-rank-`1` (`S = {0}`). -/
theorem rankOneTensor_isPartitionRankOne {F : Type*} [CommSemiring F] {d n : Nat}
    (v : Fin (d + 2) → Fin n → F) :
    IsPartitionRankOne (rankOneTensor v : MTensor F (fun _ : Fin (d + 2) => n)) := by
  let S : Finset (Fin (d + 2)) := {0}
  refine ⟨S, Finset.singleton_nonempty 0, ⟨1, by simp [S]⟩,
    (fun idxS => v 0 (idxS ⟨0, Finset.mem_singleton_self 0⟩)),
    (fun idxSc => ∏ m : {m : Fin (d + 2) // m ∈ Sᶜ}, v m.1 (idxSc m)),
    fun idx => ?_⟩
  dsimp only [rankOneTensor]
  rw [Fin.prod_univ_succ (fun m : Fin (d + 2) => v m (idx m))]
  congr 1
  let e : Fin (d + 1) ≃ { m : Fin (d + 2) // m ∈ Sᶜ } :=
    { toFun := fun j => ⟨j.succ, by simp [S]⟩
      invFun := fun m => ⟨m.1.1 - 1, by
        have hne : m.1 ≠ 0 := by simpa [S] using Finset.mem_compl.mp m.2
        omega⟩
      left_inv := fun j => by ext; simp
      right_inv := fun m => by
        apply Subtype.ext
        apply Fin.ext
        have hne : m.1 ≠ 0 := by simpa [S] using Finset.mem_compl.mp m.2
        have hmpos : 0 < m.1.1 := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
        simp only [Fin.val_succ]
        omega }
  exact Fintype.prod_equiv e (fun j => v j.succ (idx j.succ))
    (fun m => v m.1 (idx m.1)) (fun _ => rfl)

/-- Every rank-`r` tensor (`HasTensorRankAtMost T r`) has `partitionRank T ≤ r` and hence
`analyticRank T ≤ r` (and `analyticRankCeil T ≤ r`). -/
theorem analyticRank_le_of_hasTensorRankAtMost {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d n r : Nat} {T : TensorSpace F (d + 2) n} (hT : HasTensorRankAtMost T r) :
    partitionRank (T : MTensor F (fun _ : Fin (d + 2) => n)) ≤ r ∧
    analyticRank (T : MTensor F (fun _ : Fin (d + 2) => n)) ≤ (r : ℝ) ∧
    analyticRankCeil (T : MTensor F (fun _ : Fin (d + 2) => n)) ≤ r := by
  rcases hT with ⟨vs, rfl⟩
  have hpr : partitionRank (∑ t : Fin r, (rankOneTensor (vs t) :
      MTensor F (fun _ : Fin (d + 2) => n))) ≤ r :=
    partitionRank_le_iff.mpr
      ⟨fun t => rankOneTensor (vs t), fun t => rankOneTensor_isPartitionRankOne (vs t), rfl⟩
  have har : analyticRank (∑ t : Fin r, (rankOneTensor (vs t) :
      MTensor F (fun _ : Fin (d + 2) => n))) ≤ (r : ℝ) :=
    (analyticRank_le_partitionRank _).trans (by exact_mod_cast hpr)
  have hceil : analyticRankCeil (∑ t : Fin r, (rankOneTensor (vs t) :
      MTensor F (fun _ : Fin (d + 2) => n))) ≤ r :=
    Nat.ceil_le.mpr har
  exact ⟨hpr, har, hceil⟩

end PNP.LovettAnalyticSubadditivityAndPRBound
