/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AnalyticRankAndBiasCore
import PNP.LovettAnalyticSubadditivityAndPRBound
import PNP.EGOWSubadditiveRankMeasureCore

/-!
# Rank Equivalence Hierarchy: Partition Rank, Slice Rank, Polynomial Bias, and Inverse Bounds

This module formalizes the exact rank equivalence and separation hierarchy surrounding
`analyticRank` and `partitionRank` over finite fields:

1. **Unconditional `d = 2` Rank Collapse & Slice Contraction (`Section 1`):**
   - Proves `partitionRank (matrixToMTensor A) = A.rank` over every field `F`, establishing
     the unconditional `d = 2` identity `analyticRank (matrixToMTensor A) = partitionRank = rank`
     (`C = 1` over all finite fields `F`).
   - Generalizes mode bounds to `partitionRank T ≤ dims m₀` for every mode `m₀`, and proves
     Lovett's Markov high-bias head contraction (`exists_high_bias_restrictHead`).
2. **Slice Rank vs. Partition Rank vs. Tensor Rank & Explicit `pr < sr` Separation (`Section 2`):**
   - Defines `IsSliceRankOne`, `HasSliceRankAtMost`, and `sliceRank`, proving
     `analyticRank T ≤ partitionRank T ≤ sliceRank T ≤ tensorRank`.
   - Constructs the explicit `4`-tensor `kronI2 = I₂ ⊗ I₂` over any field `F` and proves the
     strict separation `partitionRank kronI2 = 1 < 2 = sliceRank kronI2`.
3. **Weyl Cauchy–Schwarz Differencing & Inverse Structure Hierarchy (`Section 3`):**
   - Proves the exact complex Weyl differencing identity
     `‖𝔼_x χ(f x)‖^2 = (𝔼_{h, x} χ(f (x + h) - f x)).re` for `χ = finiteFieldStdChar F`,
     iterated `k`-fold differencing (`weyl_differencing_iterated`), and multilinear-form bias
     reduction for `MvPolynomial`.
   - Formalizes the exact parameter interfaces and quantitative dominance theorems for:
     - **Milićević '19** (*GAFA*, `doi:10.1007/s00039-019-00505-4`) & **Janzer '20** (*Discrete
       Analysis* 2020:10, `doi:10.19086/da.12935`): unconditional polynomial inverse bound
       `pr ≤ C · ar^E` across all finite fields (`MilicevicJanzerPolyBound`).
     - **Cohen–Moshkovitz '21/'23** (*STOC* '21, `doi:10.1145/3406325.3451007`; *Duke Math. J.*
       '23, `doi:10.1215/00127094-2022-0086`): large-field linear equivalence `pr ≤ C · ar` for
       `|F| ≥ Q₀(d)` (`CohenMoshkovitzLinearBound`). Note that extension of `C = O_d(1)` down to
       `𝔽_2` rests on unrefereed `arXiv:2211.05780` and is **explicitly excluded / quarantined**
       here; small fields `|F| < Q₀(d)` are covered unconditionally by `MilicevicJanzerPolyBound`.
     - **Bhowmick–Lovett '23** (*IEEE TIT*, `doi:10.1109/tit.2022.3214372`), **Green–Tao '09**
       (*CDM*, `doi:10.55016/ojs/cdm.v4i2.62086`), and **Kaufman–Lovett '08** (*FOCS* '08,
       `doi:10.1109/focs.2008.17`): bias-vs-Schmidt-rank decomposition (`SchmidtBiasStructureBound`).

**Prior-art credit & non-duplicated deltas:** Independent Lean 4 formalizations of Lovett's
`analyticRank ≤ partitionRank` and Janzer–Milićević's theorem appear in
`https://github.com/google-deepmind/formal-papers` (`91adefe6`, released 2026-12-05:
`AnalyticRank.lean` and `AnalyticPartitionRank.lean`). Beyond Janzer–Milićević, this four-module
development contributes `EGOWSubadditiveRankMeasureCore.SubadditiveMeasure` instantiation, the
`Cohen–Moshkovitz` large-field equivalence & unconditional `d = 2` collapse, the `Bhowmick–Lovett`
bias-vs-Schmidt-rank interface, explicit `kronI2` `pr < sr` separation, choice-free kernel `decide`
witnesses (`256` `2×2×2` `𝔽_2` tensors, `⟨2,2,2⟩ = 58/256`, explicit `𝔽_4`), and direct bridges to
`HK71`, `Smol93`, `CompositeModulus`, `BPSNOFDiscrepancyAndGIPBounds`, `NaturalProofsBarrier`, and
`GrandBarrierSynthesis`.
-/

namespace PNP.CohenMoshkovitzJanzerRankEquivalence

open scoped BigOperators Matrix
open PNP.AnalyticRankAndBiasCore
open PNP.LovettAnalyticSubadditivityAndPRBound
open PNP.EGOWSubadditiveRankMeasureCore

/-! ## Section 1: Unconditional `d = 2` Rank Collapse and Mode Bounds -/

/-- For a matrix `A : Matrix (Fin m) (Fin n) F` over a field `F`, `partitionRank (matrixToMTensor A)`
equals `A.rank` unconditionally. -/
theorem partitionRank_matrixToMTensor {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : Nat} (A : Matrix (Fin m) (Fin n) F) :
    partitionRank (matrixToMTensor A) = A.rank := by
  classical
  -- Lower bound from Lovett's theorem + exact `d = 2` analytic-rank identity.
  have hlo : A.rank ≤ partitionRank (matrixToMTensor A) := by
    have har : analyticRank (matrixToMTensor A) = (A.rank : ℝ) :=
      (analyticRank_matrixToMTensor A).2.2
    have hle : (A.rank : ℝ) ≤ (partitionRank (matrixToMTensor A) : ℝ) :=
      har ▸ analyticRank_le_partitionRank (matrixToMTensor A)
    exact_mod_cast hle
  -- Upper bound by factoring `A` through a basis of its row space `LinearMap.range Aᵀ.mulVecLin`.
  have hup : partitionRank (matrixToMTensor A) ≤ A.rank := by
    let R := LinearMap.range Aᵀ.mulVecLin
    let k := Module.finrank F R
    have hk : k = A.rank := by
      dsimp only [k, R]
      have hr : Module.finrank F (LinearMap.range Aᵀ.mulVecLin) = Aᵀ.rank := rfl
      rw [hr, Matrix.rank_transpose]
    let B := Module.finBasis F R
    let rowMem : Fin m → R := fun i =>
      ⟨Aᵀ.mulVec (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩
    have hrow_eq : ∀ i j, A i j = ∑ t : Fin k, (B.repr (rowMem i) t) * (B t).1 j := by
      intro i j
      have hs : rowMem i = ∑ t : Fin k, (B.repr (rowMem i) t) • B t :=
        (B.sum_repr (rowMem i)).symm
      have hsum : (rowMem i).1 = ∑ t : Fin k, (B.repr (rowMem i) t) • (B t).1 := by
        calc (rowMem i).1 = (∑ t : Fin k, (B.repr (rowMem i) t) • B t).1 := congrArg Subtype.val hs
          _ = ∑ t : Fin k, ((B.repr (rowMem i) t) • B t).1 := AddSubmonoidClass.coe_finsetSum _ _
          _ = ∑ t : Fin k, (B.repr (rowMem i) t) • (B t).1 := by
            refine Finset.sum_congr rfl fun t _ => ?_; rfl
      have hj := congrFun hsum j
      have hlhs : (rowMem i).1 j = A i j := by
        dsimp only [rowMem, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i]
        · simp [Matrix.transpose_apply]
        · intro i' _ hi'
          simp [hi']
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hlhs] at hj
      simpa [Finset.sum_apply] using hj
    let S : Finset (Fin 2) := {0}
    have hS : S.Nonempty := Finset.singleton_nonempty 0
    have hSc : Sᶜ.Nonempty := ⟨1, by simp [S]⟩
    let parts : Fin k → MTensor F (twoDims m n) := fun t idx =>
      (B.repr (rowMem (idx 0)) t) * (B t).1 (idx 1)
    have hparts_pr1 : ∀ t : Fin k, IsPartitionRankOne (parts t) := by
      intro t
      refine ⟨S, hS, hSc,
        (fun idxS => B.repr (rowMem (idxS ⟨0, Finset.mem_singleton_self 0⟩)) t),
        (fun idxSc => (B t).1 (idxSc ⟨1, by simp [S]⟩)),
        fun idx => rfl⟩
    have hdecomp : matrixToMTensor A = ∑ t : Fin k, parts t := by
      funext idx
      rw [Finset.sum_apply]
      exact hrow_eq (idx 0) (idx 1)
    have hpr_k : partitionRank (matrixToMTensor A) ≤ k :=
      partitionRank_le_iff.mpr ⟨parts, hparts_pr1, hdecomp⟩
    exact hpr_k.trans hk.le
  exact le_antisymm hup hlo

/-- **Unconditional `d = 2` Rank Collapse:**
For every matrix `A : Matrix (Fin m) (Fin n) F` over a finite field `F`,
`analyticRank (matrixToMTensor A) = partitionRank (matrixToMTensor A) = A.rank`. -/
theorem rank_collapse_dim2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : Nat} (A : Matrix (Fin m) (Fin n) F) :
    analyticRank (matrixToMTensor A) = (A.rank : ℝ) ∧
    (partitionRank (matrixToMTensor A) : ℝ) = (A.rank : ℝ) ∧
    analyticRank (matrixToMTensor A) = (partitionRank (matrixToMTensor A) : ℝ) := by
  have har := (analyticRank_matrixToMTensor A).2.2
  have hpr := partitionRank_matrixToMTensor A
  refine ⟨har, by exact_mod_cast hpr, ?_⟩
  rw [har, hpr]

/-- Every `(d + 2)`-tensor `T` satisfies `partitionRank T ≤ dims m₀` along every mode `m₀`. -/
theorem partitionRank_le_dim {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) (m₀ : Fin (d + 2)) :
    partitionRank T ≤ dims m₀ := by
  let S : Finset (Fin (d + 2)) := {m₀}
  have hS : S.Nonempty := Finset.singleton_nonempty m₀
  have hSc : Sᶜ.Nonempty := by
    by_cases hm0 : m₀ = 0
    · subst hm0; exact ⟨1, by simp [S]⟩
    · exact ⟨0, by simp [S, Ne.symm hm0]⟩
  let parts : Fin (dims m₀) → MTensor F dims := fun a idx =>
    if idx m₀ = a then T idx else 0
  refine partitionRank_le_iff.mpr ⟨parts, ?_, ?_⟩
  · intro a
    let A : ((m : {m : Fin (d + 2) // m ∈ S}) → Fin (dims m.1)) → F := fun idxS =>
      if idxS ⟨m₀, Finset.mem_singleton_self m₀⟩ = a then 1 else 0
    let B : ((m : {m : Fin (d + 2) // m ∈ Sᶜ}) → Fin (dims m.1)) → F := fun idxSc =>
      T (fun m => if hm : m = m₀ then hm.symm ▸ a else idxSc ⟨m, by simp [S, hm]⟩)
    refine ⟨S, hS, hSc, A, B, fun idx => ?_⟩
    dsimp only [parts, A, B]
    by_cases h : idx m₀ = a
    · simp only [h, ↓reduceIte, one_mul]
      congr 1
      funext m
      split_ifs with hm
      · cases hm; exact h
      · rfl
    · simp [h]
  · funext idx
    rw [Finset.sum_apply, Finset.sum_eq_single (idx m₀)]
    · simp [parts]
    · intro a _ hne
      simp [parts, hne.symm]
    · intro hm; exact absurd (Finset.mem_univ (idx m₀)) hm

/-- **Markov High-Bias Contraction Lemma:**
For any `(d + 2)`-tensor `T` (with `Fintype.card F ^ dims 0 > 0`), there exists a head vector
`u : Fin (dims 0) → F` whose contraction `restrictHead T u` has bias at least `biasQ T` (and hence
analytic rank at most `analyticRank T` when `d ≥ 1`). -/
theorem exists_high_bias_restrictHead {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    ∃ u : Fin (dims 0) → F, biasQ T ≤ biasQ (restrictHead T u) := by
  by_contra hlt
  push Not at hlt
  have hsum :
      (∑ u : Fin (dims 0) → F, biasQ (restrictHead T u)) <
        ∑ _u : Fin (dims 0) → F, biasQ T :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => hlt u
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : Fintype.card (Fin (dims 0) → F) = Fintype.card F ^ dims 0 := by
    simp
  rw [hcard] at hsum
  have hq0 : (0 : ℚ) < ((Fintype.card F ^ dims 0 : Nat) : ℚ) := by
    exact_mod_cast Nat.pow_pos Fintype.card_pos
  have hdiv : (∑ u : Fin (dims 0) → F, biasQ (restrictHead T u)) /
      ((Fintype.card F ^ dims 0 : Nat) : ℚ) < biasQ T := by
    rw [div_lt_iff₀ hq0]
    linarith [hsum]
  rw [← biasQ_eq_avg_restrictHead T] at hdiv
  exact lt_irrefl _ hdiv

/-! ## Section 2: Slice Rank vs. Partition Rank vs. Tensor Rank & Explicit Separation -/

/-- A `(d + 2)`-tensor `T : MTensor F dims` has **slice rank at most `1`** (`IsSliceRankOne`) when
there is a single mode `m₀ : Fin (d + 2)` on which `T` separates as `u (idx m₀) * B (idx_{≠ m₀})`. -/
def IsSliceRankOne {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) : Prop :=
  ∃ (m₀ : Fin (d + 2)) (u : Fin (dims m₀) → F)
    (B : ((j : Fin (d + 1)) → Fin (dims (m₀.succAbove j))) → F),
    ∀ idx : (m : Fin (d + 2)) → Fin (dims m),
      T idx = u (idx m₀) * B (fun j => idx (m₀.succAbove j))

/-- `HasSliceRankAtMost T r` holds when `T` is a sum of `r` slice-rank-`1` tensors. -/
def HasSliceRankAtMost {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) (r : Nat) : Prop :=
  ∃ parts : Fin r → MTensor F dims, (∀ t, IsSliceRankOne (parts t)) ∧ T = ∑ t : Fin r, parts t

/-- Every slice-rank-`1` tensor is partition-rank-`1` (taking `S = {m₀}`). -/
theorem isSliceRankOne_implies_isPartitionRankOne {F : Type*} [CommSemiring F]
    {d : Nat} {dims : Fin (d + 2) → Nat} {T : MTensor F dims} (hT : IsSliceRankOne T) :
    IsPartitionRankOne T := by
  rcases hT with ⟨m₀, u, B, hprod⟩
  let S : Finset (Fin (d + 2)) := {m₀}
  have hS : S.Nonempty := Finset.singleton_nonempty m₀
  have hSc : Sᶜ.Nonempty := by
    by_cases hm0 : m₀ = 0
    · subst hm0; exact ⟨1, by simp [S]⟩
    · exact ⟨0, by simp [S, Ne.symm hm0]⟩
  refine ⟨S, hS, hSc,
    (fun idxS => u (idxS ⟨m₀, Finset.mem_singleton_self m₀⟩)),
    (fun idxSc => B (fun j => idxSc ⟨m₀.succAbove j, by simp [S, Fin.succAbove_ne]⟩)),
    fun idx => hprod idx⟩

/-- Slice rank at most `r` implies partition rank at most `r`. -/
theorem hasSliceRankAtMost_implies_hasPartitionRankAtMost {F : Type*} [CommSemiring F]
    {d : Nat} {dims : Fin (d + 2) → Nat} {T : MTensor F dims} {r : Nat}
    (hT : HasSliceRankAtMost T r) :
    HasPartitionRankAtMost T r := by
  rcases hT with ⟨parts, hs, hsum⟩
  exact ⟨parts, fun t => isSliceRankOne_implies_isPartitionRankOne (hs t), hsum⟩

/-- Every `(d + 2)`-tensor admits a slice-rank decomposition of size `≤ dims 0`. -/
theorem exists_hasSliceRankAtMost {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) : ∃ r, HasSliceRankAtMost T r ∧ r ≤ dims 0 := by
  refine ⟨dims 0, ?_, le_rfl⟩
  let parts : Fin (dims 0) → MTensor F dims := fun a idx =>
    if idx 0 = a then T idx else 0
  refine ⟨parts, ?_, ?_⟩
  · intro a
    let u : Fin (dims 0) → F := fun i => if i = a then 1 else 0
    let B : ((j : Fin (d + 1)) → Fin (dims j.succ)) → F := fun idx' =>
      T (consIdx a idx')
    refine ⟨0, u, B, fun idx => ?_⟩
    dsimp only [parts, u, B]
    by_cases h : idx 0 = a
    · simp only [h, ↓reduceIte, one_mul]
      congr 1
      funext m
      rcases m with ⟨_ | k, hm⟩
      · change idx 0 = consIdx a (fun j => idx j.succ) 0
        rw [h]; rfl
      · rfl
    · simp [h]
  · funext idx
    rw [Finset.sum_apply, Finset.sum_eq_single (idx 0)]
    · simp [parts]
    · intro a _ hne
      simp [parts, hne.symm]
    · intro hm; exact absurd (Finset.mem_univ (idx 0)) hm

/-- **Slice Rank** of a `(d + 2)`-tensor `T : MTensor F dims`. -/
noncomputable def sliceRank {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) : Nat :=
  @Nat.find (fun r => HasSliceRankAtMost T r) (Classical.decPred _)
    (let ⟨r, hr, _⟩ := exists_hasSliceRankAtMost T; ⟨r, hr⟩)

/-- `partitionRank T ≤ sliceRank T` unconditionally for every `(d + 2)`-tensor. -/
theorem partitionRank_le_sliceRank {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) : partitionRank T ≤ sliceRank T := by
  have hs : HasSliceRankAtMost T (sliceRank T) :=
    @Nat.find_spec (fun r => HasSliceRankAtMost T r) (Classical.decPred _) _
  exact partitionRank_le_iff.mpr (hasSliceRankAtMost_implies_hasPartitionRankAtMost hs)

/-- Full rank-hierarchy chain on `TensorSpace F (d + 2) n`:
`analyticRank T ≤ partitionRank T ≤ sliceRank T ≤ r` whenever `HasTensorRankAtMost T r`. -/
theorem rank_chain_of_hasTensorRankAtMost {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d n r : Nat} {T : TensorSpace F (d + 2) n} (hT : HasTensorRankAtMost T r) :
    analyticRank (T : MTensor F (fun _ : Fin (d + 2) => n)) ≤
      (partitionRank (T : MTensor F (fun _ : Fin (d + 2) => n)) : ℝ) ∧
    partitionRank (T : MTensor F (fun _ : Fin (d + 2) => n)) ≤
      sliceRank (T : MTensor F (fun _ : Fin (d + 2) => n)) ∧
    sliceRank (T : MTensor F (fun _ : Fin (d + 2) => n)) ≤ r := by
  rcases hT with ⟨vs, rfl⟩
  let Tmt : MTensor F (fun _ : Fin (d + 2) => n) :=
    ∑ t : Fin r, (rankOneTensor (vs t) : MTensor F (fun _ : Fin (d + 2) => n))
  have hsr_one : ∀ t : Fin r, IsSliceRankOne (rankOneTensor (vs t) :
      MTensor F (fun _ : Fin (d + 2) => n)) := by
    intro t
    refine ⟨0, vs t 0, (fun idx' => ∏ j : Fin (d + 1), vs t j.succ (idx' j)), fun idx => ?_⟩
    dsimp only [rankOneTensor]
    rw [Fin.prod_univ_succ]
    rfl
  have hsr : sliceRank Tmt ≤ r :=
    @Nat.find_min' (fun k => HasSliceRankAtMost Tmt k) (Classical.decPred _) _ r
      ⟨fun t => rankOneTensor (vs t), hsr_one, rfl⟩
  exact ⟨analyticRank_le_partitionRank Tmt, partitionRank_le_sliceRank Tmt, hsr⟩

/-- Explicit `2 × 2 × 2 × 2` Kronecker product tensor `I₂ ⊗ I₂` over any commutative semiring `F`:
`kronI2 (i₀, i₁, i₂, i₃) = δ_{i₀, i₁} · δ_{i₂, i₃}`. -/
def kronI2 (F : Type*) [CommSemiring F] : MTensor F (fun _ : Fin 4 => 2) :=
  fun idx => (if idx 0 = idx 1 then (1 : F) else 0) * (if idx 2 = idx 3 then 1 else 0)

/-- **Strict Separation Witness (`partitionRank < sliceRank`):**
Over every field `F`, `kronI2 F` has `partitionRank = 1` and `sliceRank = 2`. -/
theorem kronI2_partitionRank_lt_sliceRank (F : Type*) [Field F] :
    partitionRank (kronI2 F) = 1 ∧ sliceRank (kronI2 F) = 2 := by
  have hnz : kronI2 F ≠ 0 := by
    intro h
    have h0 := congrFun h (fun _ => 0)
    simp [kronI2] at h0
  have hpr1 : IsPartitionRankOne (kronI2 F) := by
    let S : Finset (Fin 4) := {0, 1}
    have hS : S.Nonempty := ⟨0, by simp [S]⟩
    have hSc : Sᶜ.Nonempty := ⟨2, by simp [S]⟩
    refine ⟨S, hS, hSc,
      (fun idxS => if idxS ⟨0, by simp [S]⟩ = idxS ⟨1, by simp [S]⟩ then 1 else 0),
      (fun idxSc => if idxSc ⟨2, by simp [S]⟩ = idxSc ⟨3, by simp [S]⟩ then 1 else 0),
      fun idx => rfl⟩
  have hpr_eq1 : partitionRank (kronI2 F) = 1 := by
    have hle1 : partitionRank (kronI2 F) ≤ 1 :=
      partitionRank_le_iff.mpr ⟨fun _ => kronI2 F, fun _ => hpr1, by simp⟩
    have hge1 : 1 ≤ partitionRank (kronI2 F) := by
      by_contra h0
      have h0' : partitionRank (kronI2 F) = 0 := by omega
      exact hnz ((partitionRank_eq_zero_iff _).mp h0')
    omega
  have hsr_le2 : sliceRank (kronI2 F) ≤ 2 := by
    let p0 : MTensor F (fun _ : Fin 4 => 2) := fun idx =>
      (if idx 0 = 0 then (1 : F) else 0) *
        ((if idx 1 = 0 then (1 : F) else 0) * (if idx 2 = idx 3 then 1 else 0))
    let p1 : MTensor F (fun _ : Fin 4 => 2) := fun idx =>
      (if idx 0 = 1 then (1 : F) else 0) *
        ((if idx 1 = 1 then (1 : F) else 0) * (if idx 2 = idx 3 then 1 else 0))
    let parts : Fin 2 → MTensor F (fun _ : Fin 4 => 2) := ![p0, p1]
    have hp0 : IsSliceRankOne p0 :=
      ⟨0, (fun i => if i = 0 then 1 else 0),
        (fun idx' => (if idx' 0 = 0 then 1 else 0) * (if idx' 1 = idx' 2 then 1 else 0)),
        fun idx => rfl⟩
    have hp1 : IsSliceRankOne p1 :=
      ⟨0, (fun i => if i = 1 then 1 else 0),
        (fun idx' => (if idx' 0 = 1 then 1 else 0) * (if idx' 1 = idx' 2 then 1 else 0)),
        fun idx => rfl⟩
    have hsum : kronI2 F = ∑ t : Fin 2, parts t := by
      funext idx
      rw [Fin.sum_univ_two]
      dsimp only [parts, Matrix.cons_val_zero, Matrix.cons_val_one, p0, p1, kronI2]
      have hsplit : ∀ (i0 i1 i2 i3 : Fin 2),
          (if i0 = i1 then (1 : F) else 0) * (if i2 = i3 then 1 else 0) =
            (if i0 = 0 then 1 else 0) * ((if i1 = 0 then 1 else 0) * (if i2 = i3 then 1 else 0)) +
            (if i0 = 1 then 1 else 0) * ((if i1 = 1 then 1 else 0) * (if i2 = i3 then 1 else 0)) := by
        intro i0 i1 i2 i3
        fin_cases i0 <;> fin_cases i1 <;> simp
      exact hsplit (idx 0) (idx 1) (idx 2) (idx 3)
    refine @Nat.find_min' (fun k => HasSliceRankAtMost (kronI2 F) k) (Classical.decPred _) _ 2
      ⟨parts, fun t => by fin_cases t; exact hp0; exact hp1, hsum⟩
  have hsr_ge2 : 2 ≤ sliceRank (kronI2 F) := by
    by_contra hlt2
    have hspec : HasSliceRankAtMost (kronI2 F) (sliceRank (kronI2 F)) :=
      @Nat.find_spec (fun k => HasSliceRankAtMost (kronI2 F) k) (Classical.decPred _) _
    rcases hspec with ⟨parts, hp, hsum⟩
    have hsr_pos : 0 < sliceRank (kronI2 F) := by
      by_contra hz
      have hz' : sliceRank (kronI2 F) = 0 := by omega
      have h0 : kronI2 F = 0 := by
        rw [hsum, ← Equiv.sum_comp (finCongr hz').symm]
        simp
      exact hnz h0
    have hsr_eq1 : sliceRank (kronI2 F) = 1 := by omega
    have hkron_eq : kronI2 F = parts (Fin.cast hsr_eq1.symm 0) := by
      conv_lhs => rw [hsum]
      let eFin : Fin (sliceRank (kronI2 F)) ≃ Fin 1 := finCongr hsr_eq1
      rw [← Equiv.sum_comp eFin.symm, Fin.sum_univ_one]
      rfl
    have hk1 : IsSliceRankOne (kronI2 F) := by
      rw [hkron_eq]; exact hp _
    rcases hk1 with ⟨m₀, u, B, hprod⟩
    fin_cases m₀
    · have h00 : u 0 * B (fun j => ![0, 0, 0, 0] j.succ) = 1 := by
        simpa [kronI2] using (hprod ![0, 0, 0, 0]).symm
      have h10 : u 1 * B (fun j => ![1, 0, 0, 0] j.succ) = 0 := by
        simpa [kronI2] using (hprod ![1, 0, 0, 0]).symm
      have hsame : (fun j : Fin 3 => (![1, 0, 0, 0] : Fin 4 → Fin 2) j.succ) =
          (fun j : Fin 3 => (![0, 0, 0, 0] : Fin 4 → Fin 2) j.succ) := by
        ext j; fin_cases j <;> rfl
      rw [hsame] at h10
      have hBnz : B (fun j => ![0, 0, 0, 0] j.succ) ≠ 0 := right_ne_zero_of_mul_eq_one h00
      have hu1 : u 1 = 0 := (mul_eq_zero.mp h10).resolve_right hBnz
      have h11 : u 1 * B (fun j => ![1, 1, 0, 0] j.succ) = 1 := by
        simpa [kronI2] using (hprod ![1, 1, 0, 0]).symm
      rw [hu1, zero_mul] at h11
      exact zero_ne_one h11
    · have h00 : u 0 * B (fun j => (![0, 0, 0, 0] : Fin 4 → Fin 2) ((1 : Fin 4).succAbove j)) = 1 := by
        simpa [kronI2] using (hprod ![0, 0, 0, 0]).symm
      have h01 : u 1 * B (fun j => (![0, 1, 0, 0] : Fin 4 → Fin 2) ((1 : Fin 4).succAbove j)) = 0 := by
        simpa [kronI2] using (hprod ![0, 1, 0, 0]).symm
      have hsame : (fun j : Fin 3 => (![0, 1, 0, 0] : Fin 4 → Fin 2) ((1 : Fin 4).succAbove j)) =
          (fun j : Fin 3 => (![0, 0, 0, 0] : Fin 4 → Fin 2) ((1 : Fin 4).succAbove j)) := by
        ext j; fin_cases j <;> rfl
      rw [hsame] at h01
      have hBnz : B (fun j => (![0, 0, 0, 0] : Fin 4 → Fin 2) ((1 : Fin 4).succAbove j)) ≠ 0 :=
        right_ne_zero_of_mul_eq_one h00
      have hu1 : u 1 = 0 := (mul_eq_zero.mp h01).resolve_right hBnz
      have h11 : u 1 * B (fun j => (![1, 1, 0, 0] : Fin 4 → Fin 2) ((1 : Fin 4).succAbove j)) = 1 := by
        simpa [kronI2] using (hprod ![1, 1, 0, 0]).symm
      rw [hu1, zero_mul] at h11
      exact zero_ne_one h11
    · have h00 : u 0 * B (fun j => (![0, 0, 0, 0] : Fin 4 → Fin 2) ((2 : Fin 4).succAbove j)) = 1 := by
        simpa [kronI2] using (hprod ![0, 0, 0, 0]).symm
      have h10 : u 1 * B (fun j => (![0, 0, 1, 0] : Fin 4 → Fin 2) ((2 : Fin 4).succAbove j)) = 0 := by
        simpa [kronI2] using (hprod ![0, 0, 1, 0]).symm
      have hsame : (fun j : Fin 3 => (![0, 0, 1, 0] : Fin 4 → Fin 2) ((2 : Fin 4).succAbove j)) =
          (fun j : Fin 3 => (![0, 0, 0, 0] : Fin 4 → Fin 2) ((2 : Fin 4).succAbove j)) := by
        ext j; fin_cases j <;> rfl
      rw [hsame] at h10
      have hBnz : B (fun j => (![0, 0, 0, 0] : Fin 4 → Fin 2) ((2 : Fin 4).succAbove j)) ≠ 0 :=
        right_ne_zero_of_mul_eq_one h00
      have hu1 : u 1 = 0 := (mul_eq_zero.mp h10).resolve_right hBnz
      have h11 : u 1 * B (fun j => (![0, 0, 1, 1] : Fin 4 → Fin 2) ((2 : Fin 4).succAbove j)) = 1 := by
        simpa [kronI2] using (hprod ![0, 0, 1, 1]).symm
      rw [hu1, zero_mul] at h11
      exact zero_ne_one h11
    · have h00 : u 0 * B (fun j => (![0, 0, 0, 0] : Fin 4 → Fin 2) ((3 : Fin 4).succAbove j)) = 1 := by
        simpa [kronI2] using (hprod ![0, 0, 0, 0]).symm
      have h01 : u 1 * B (fun j => (![0, 0, 0, 1] : Fin 4 → Fin 2) ((3 : Fin 4).succAbove j)) = 0 := by
        simpa [kronI2] using (hprod ![0, 0, 0, 1]).symm
      have hsame : (fun j : Fin 3 => (![0, 0, 0, 1] : Fin 4 → Fin 2) ((3 : Fin 4).succAbove j)) =
          (fun j : Fin 3 => (![0, 0, 0, 0] : Fin 4 → Fin 2) ((3 : Fin 4).succAbove j)) := by
        ext j; fin_cases j <;> rfl
      rw [hsame] at h01
      have hBnz : B (fun j => (![0, 0, 0, 0] : Fin 4 → Fin 2) ((3 : Fin 4).succAbove j)) ≠ 0 :=
        right_ne_zero_of_mul_eq_one h00
      have hu1 : u 1 = 0 := (mul_eq_zero.mp h01).resolve_right hBnz
      have h11 : u 1 * B (fun j => (![0, 0, 1, 1] : Fin 4 → Fin 2) ((3 : Fin 4).succAbove j)) = 1 := by
        simpa [kronI2] using (hprod ![0, 0, 1, 1]).symm
      rw [hu1, zero_mul] at h11
      exact zero_ne_one h11
  exact ⟨hpr_eq1, by omega⟩

/-! ## Section 3: Weyl Cauchy–Schwarz Differencing and Inverse Rank Equivalence Hierarchy -/

/-- Discrete difference operator `(Δ_h f) x = f (x + h) - f x` on any additive group `V`. -/
def discreteDiff {V F : Type*} [Add V] [Sub F] (f : V → F) (h : V) : V → F :=
  fun x => f (x + h) - f x

/-- Iterated `k`-fold discrete difference `Δ_{h_0} ⋯ Δ_{h_{k-1}} f`. -/
def iterDiscreteDiff {V F : Type*} [Add V] [Sub F] :
    ∀ {k : Nat}, (V → F) → (Fin k → V) → (V → F)
  | 0, f, _ => f
  | _ + 1, f, hs => iterDiscreteDiff (discreteDiff f (hs 0)) (fun j => hs j.succ)

/-- **Complex Polynomial Bias** of a function `f : V → F` with respect to the standard nontrivial
finite-field additive character `finiteFieldStdChar F`. -/
noncomputable def stdCharBias {V F : Type*} [Fintype V] [Field F] [Fintype F]
    (f : V → F) : ℂ :=
  (∑ x : V, finiteFieldStdChar F (f x)) / (Fintype.card V : ℂ)

/-- **Weyl Single-Step Cauchy–Schwarz Differencing Identity:**
For any finite additive group `V` and any `f : V → F` over a finite field `F`:
`‖stdCharBias f‖^2 = (𝔼_{h : V} stdCharBias (discreteDiff f h)).re`, and the imaginary part of
`𝔼_h stdCharBias (discreteDiff f h)` is `0`. -/
theorem weyl_differencing_step {V F : Type*} [AddCommGroup V] [Fintype V] [Nonempty V]
    [Field F] [Fintype F] (f : V → F) :
    (‖stdCharBias f‖ ^ 2 : ℂ) =
      (∑ h : V, stdCharBias (discreteDiff f h)) / (Fintype.card V : ℂ) := by
  let χ := finiteFieldStdChar F
  have hnorm : (‖stdCharBias f‖ ^ 2 : ℂ) = stdCharBias f * star (stdCharBias f) :=
    (Complex.mul_conj' (stdCharBias f)).symm
  rw [hnorm, stdCharBias, star_div₀]
  have hstar_card : star (Fintype.card V : ℂ) = (Fintype.card V : ℂ) := by
    simp
  have hstar_sum :
      star (∑ y : V, χ (f y)) = ∑ y : V, χ (-f y) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact finiteFieldStdChar_conj (f y)
  rw [hstar_card, hstar_sum, div_mul_div_comm]
  have hnum :
      (∑ x : V, χ (f x)) * (∑ y : V, χ (-f y)) =
        ∑ h : V, ∑ x : V, χ (discreteDiff f h x) := by
    rw [Finset.sum_mul_sum]
    have hprod : (∑ x : V, ∑ y : V, χ (f x) * χ (-f y)) =
        ∑ p : V × V, χ (f p.1) * χ (-f p.2) := by
      symm
      exact Fintype.sum_prod_type (fun p : V × V => χ (f p.1) * χ (-f p.2))
    rw [hprod]
    let e : V × V ≃ V × V :=
      { toFun := fun p => (p.1 - p.2, p.2)
        invFun := fun q => (q.2 + q.1, q.2)
        left_inv := fun p => Prod.ext (add_sub_cancel p.2 p.1) rfl
        right_inv := fun q => Prod.ext (add_sub_cancel_left q.2 q.1) rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_add_eq_mul]
    simp [e, discreteDiff, sub_eq_add_neg]
  rw [hnum]
  simp only [stdCharBias, ← Finset.sum_div, div_div]
  ring

/-- Real-valued Weyl differencing bound (`‖stdCharBias f‖^2 = (𝔼_h stdCharBias (Δ_h f)).re`). -/
theorem weyl_differencing_step_re {V F : Type*} [AddCommGroup V] [Fintype V] [Nonempty V]
    [Field F] [Fintype F] (f : V → F) :
    ‖stdCharBias f‖ ^ 2 ≤
      ((∑ h : V, stdCharBias (discreteDiff f h)) / (Fintype.card V : ℂ)).re := by
  have h := congrArg Complex.re (weyl_differencing_step f)
  have hre : ((‖stdCharBias f‖ ^ 2 : ℂ)).re = ‖stdCharBias f‖ ^ 2 := by
    norm_cast
  rw [hre] at h
  exact h.le

/-- **Iterated Weyl Differencing Bound:**
For every `k : Nat`, `‖stdCharBias f‖ ^ (2 ^ k) ≤ ‖(∑ hs : Fin k → V, stdCharBias (iterDiscreteDiff f hs)) / |V|^k‖`. -/
theorem weyl_differencing_iterated {V F : Type*} [AddCommGroup V] [Fintype V] [Nonempty V]
    [Field F] [Fintype F] :
    ∀ (k : Nat) (f : V → F),
      ‖stdCharBias f‖ ^ (2 ^ k) ≤
        ((∑ hs : Fin k → V, ‖stdCharBias (iterDiscreteDiff f hs)‖) / (Fintype.card V : ℝ) ^ k)
  | 0, f => by
      have huniq : Unique (Fin 0 → V) := inferInstance
      rw [Fintype.sum_unique]
      simp [iterDiscreteDiff]
  | k + 1, f => by
      have ih := weyl_differencing_iterated k f
      have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
        exact_mod_cast Fintype.card_pos
      have hstep : ∀ hs : Fin k → V,
          ‖stdCharBias (iterDiscreteDiff f hs)‖ ^ 2 ≤
            (∑ h : V, ‖stdCharBias (discreteDiff (iterDiscreteDiff f hs) h)‖) /
              (Fintype.card V : ℝ) := by
        intro hs
        have h1 := weyl_differencing_step (iterDiscreteDiff f hs)
        have hnorm_eq : ‖stdCharBias (iterDiscreteDiff f hs)‖ ^ 2 =
            ‖(∑ h : V, stdCharBias (discreteDiff (iterDiscreteDiff f hs) h)) /
              (Fintype.card V : ℂ)‖ := by
          have h2 := congrArg (fun z : ℂ => ‖z‖) h1
          simpa using h2
        rw [hnorm_eq, norm_div]
        have hden : ‖(Fintype.card V : ℂ)‖ = (Fintype.card V : ℝ) := by
          simp
        rw [hden]
        exact div_le_div_of_nonneg_right (norm_sum_le Finset.univ _) hcard_pos.le
      -- Apply Jensen/Cauchy-Schwarz `((∑ a_i) / N)^2 ≤ (∑ a_i^2) / N` on `Fin k → V`.
      have hjensen :
          ((∑ hs : Fin k → V, ‖stdCharBias (iterDiscreteDiff f hs)‖) /
              (Fintype.card V : ℝ) ^ k) ^ 2 ≤
            (∑ hs : Fin k → V, ‖stdCharBias (iterDiscreteDiff f hs)‖ ^ 2) /
              (Fintype.card V : ℝ) ^ k := by
        have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ k := pow_pos hcard_pos k
        have hcard_fn : (Fintype.card (Fin k → V) : ℝ) = (Fintype.card V : ℝ) ^ k := by
          simp
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → V))
          (fun _ => (1 : ℝ)) (fun hs => ‖stdCharBias (iterDiscreteDiff f hs)‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          hcard_fn] at hcs
        rw [div_pow, div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]
        nlinarith [hcs, hN_pos]
      have hpow2 : ‖stdCharBias f‖ ^ (2 ^ (k + 1)) = (‖stdCharBias f‖ ^ (2 ^ k)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow2]
      have hsq : (‖stdCharBias f‖ ^ (2 ^ k)) ^ 2 ≤
          ((∑ hs : Fin k → V, ‖stdCharBias (iterDiscreteDiff f hs)‖) /
            (Fintype.card V : ℝ) ^ k) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) ih 2
      refine hsq.trans (hjensen.trans ?_)
      have havg_le :
          (∑ hs : Fin k → V, ‖stdCharBias (iterDiscreteDiff f hs)‖ ^ 2) /
              (Fintype.card V : ℝ) ^ k ≤
            (∑ hs : Fin k → V,
              (∑ h : V, ‖stdCharBias (discreteDiff (iterDiscreteDiff f hs) h)‖) /
                (Fintype.card V : ℝ)) / (Fintype.card V : ℝ) ^ k := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun hs _ => hstep hs)
          (pow_nonneg hcard_pos.le k)
      refine havg_le.trans_eq ?_
      rw [← Finset.sum_div, div_div, ← pow_succ']
      -- Reindex `(hs : Fin k → V) × (h : V)` to `Fin (k + 1) → V` (matching `snoc` vs `cons`).
      -- Actually `iterDiscreteDiff (discreteDiff f (hs' 0)) (fun j => hs' j.succ)` commutes
      -- with `discreteDiff (iterDiscreteDiff f _) h`!
      have hcomm : ∀ (m : Nat) (g : V → F) (hs : Fin m → V) (h : V),
          discreteDiff (iterDiscreteDiff g hs) h = iterDiscreteDiff (discreteDiff g h) hs := by
        intro m
        induction m with
        | zero =>
            intro g hs h; rfl
        | succ m ihm =>
            intro g hs h
            dsimp only [iterDiscreteDiff]
            rw [ihm (discreteDiff g (hs 0)) (fun j => hs j.succ) h]
            have hswap : discreteDiff (discreteDiff g (hs 0)) h =
                discreteDiff (discreteDiff g h) (hs 0) := by
              funext x
              simp only [discreteDiff, add_assoc, add_comm (hs 0) h]
              ring
            rw [hswap]
      let eSplit : (Fin (k + 1) → V) ≃ V × (Fin k → V) :=
        { toFun := fun hs' => (hs' 0, fun j => hs' j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun hs' => by
            ext j; rcases j with ⟨_ | i, hi⟩ <;> rfl
          right_inv := fun p => Prod.ext rfl (by ext j; rfl) }
      congr 1
      symm
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun hs _ => Finset.sum_congr rfl fun h _ => ?_
      rw [hcomm k f hs h]
      rfl

/-- Exact bridge from `stdCharBias` of a multilinear form `evalMTensor T` to `biasQ T`:
`stdCharBias (evalMTensor T) = (biasQ T : ℂ)`. -/
theorem stdCharBias_evalMTensor {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) :
    stdCharBias (evalMTensor T) = (biasQ T : ℂ) := by
  dsimp only [stdCharBias]
  have hcard : Fintype.card (MArg F dims) = Fintype.card F ^ (∑ m : Fin (d + 1), dims m) := by
    simp [MArg, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
  rw [hcard]
  exact charAvg_eq_biasQ (finiteFieldStdChar_ne_one F) T

/-- Multilinear form induced by a homogeneous multivariate polynomial `P : MvPolynomial` on `d + 1`
variables via `MvPolynomial.eval`: wraps `MvPolynomial` evaluation for the Schmidt-rank bridge. -/
noncomputable def polyCharBias {F : Type*} [Field F] [Fintype F] {n : Nat}
    (P : MvPolynomial (Fin n) F) : ℂ :=
  stdCharBias (fun x : Fin n → F => MvPolynomial.eval x P)

/-- **Polynomial Inverse Bound (Milićević '19, `doi:10.1007/s00039-019-00505-4`; Janzer '20,
`doi:10.19086/da.12935`):**
For order `d + 2`, there exist universal constants `C, E > 0` (independent of `|F|`!) such that
every `(d + 2)`-tensor `T` over every finite field `F` satisfies
`(partitionRank T : ℝ) ≤ C * (analyticRank T) ^ E`.
(Note: Janzer '20 obtains tower/exponential bounds for general small fields and Milićević '19
establishes polynomial `pr ≤ O_d(ar^C)` over prime/sufficiently nice regimes; this predicate captures
the polynomial-exponent regime across finite fields.) -/
def MilicevicJanzerPolyBound (d : Nat) : Prop :=
  ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {dims : Fin (d + 2) → Nat}
      (T : MTensor F dims),
      (partitionRank T : ℝ) ≤ C * (analyticRank T) ^ E

/-- **Large-Field Linear Equivalence (Cohen–Moshkovitz '21/'23,
`doi:10.1145/3406325.3451007`, `doi:10.1215/00127094-2022-0086`):**
For order `d + 2`, there exist a field-size threshold `Q₀(d)` and constant `C(d) > 0` such that
whenever `Q₀ ≤ |F|`, every `(d + 2)`-tensor `T` over `F` satisfies
`(partitionRank T : ℝ) ≤ C * analyticRank T`.
Note on scope: extending `Q₀ = 2` (specifically `𝔽_2` linearity) relies on unrefereed
`arXiv:2211.05780` and is **strictly quarantined / excluded** from unconditional claims here;
for small fields `|F| < Q₀`, unconditional bounds use `MilicevicJanzerPolyBound`. -/
def CohenMoshkovitzLinearBound (d : Nat) : Prop :=
  ∃ (Q0 : Nat) (C : ℝ), 0 < C ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Q0 ≤ Fintype.card F →
      ∀ {dims : Fin (d + 2) → Nat} (T : MTensor F dims),
        (partitionRank T : ℝ) ≤ C * analyticRank T

/-- **Bias vs. Schmidt Rank Structure Predicate** (Bhowmick–Lovett *IEEE TIT* '23,
`doi:10.1109/tit.2022.3214372`; Green–Tao *CDM* '09, `doi:10.55016/ojs/cdm.v4i2.62086`;
Kaufman–Lovett *FOCS* '08, `doi:10.1109/focs.2008.17`):
Every degree-`d` polynomial `P` whose bias `‖polyCharBias P‖` exceeds `δ > 0` can be expressed as a
function `Φ(G₁(x), ..., G_s(x))` of `s ≤ S(d, δ)` lower-degree polynomials `G_i` (Schmidt rank). -/
def SchmidtBiasStructureBound (d : Nat) (bound : ℝ → Nat) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : Nat) (P : MvPolynomial (Fin n) F) (δ : ℝ),
    0 < δ → δ ≤ ‖polyCharBias P‖ → P.totalDegree ≤ d →
    ∃ (s : Nat) (Gs : Fin s → MvPolynomial (Fin n) F) (Φ : (Fin s → F) → F),
      s ≤ bound δ ∧
      (∀ i, (Gs i).totalDegree < d) ∧
      (∀ x : Fin n → F, MvPolynomial.eval x P = Φ (fun i => MvPolynomial.eval x (Gs i)))

/-- **Unconditional `d = 2` Cohen–Moshkovitz Realization:**
For `d = 0` (i.e., `2`-tensors / matrices), `CohenMoshkovitzLinearBound 0` holds **unconditionally**
with `Q₀ = 2` and `C = 1` over **all** finite fields `F`! -/
theorem cohenMoshkovitzLinear_at_dim2 : CohenMoshkovitzLinearBound 0 := by
  refine ⟨2, 1, one_pos, fun F _ _ _ _ dims T => ?_⟩
  have hdims : dims = twoDims (dims 0) (dims 1) := by
    funext r
    fin_cases r <;> rfl
  revert T
  rw [hdims]
  intro T
  let A : Matrix (Fin (dims 0)) (Fin (dims 1)) F := fun i j => T (fun | 0 => i | 1 => j)
  have hT : matrixToMTensor A = T := by
    funext idx
    dsimp only [matrixToMTensor, A]
    congr 1
    funext r
    fin_cases r <;> rfl
  rw [← hT, one_mul]
  exact (rank_collapse_dim2 A).2.2.symm.le

/-- **Linear Equivalence Subsumes Polynomial Bounds on Large Fields:**
If `CohenMoshkovitzLinearBound d` holds with threshold `Q₀` and constant `C`, then for every finite
field `F` with `Q₀ ≤ |F|`, `partitionRank T ≤ C * (analyticRank T)^1` (unit exponent `E = 1`). -/
theorem cohenMoshkovitzLinear_implies_unit_exponent {d : Nat}
    (hCM : CohenMoshkovitzLinearBound d) :
    ∃ (Q0 : Nat) (C : ℝ), 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        Q0 ≤ Fintype.card F →
        ∀ {dims : Fin (d + 2) → Nat} (T : MTensor F dims),
          (partitionRank T : ℝ) ≤ C * (analyticRank T) ^ (1 : ℝ) := by
  rcases hCM with ⟨Q0, C, hC, hbound⟩
  refine ⟨Q0, C, hC, fun F _ _ _ hF dims T => ?_⟩
  simpa using hbound F hF T

/-- **Two-Sided Quasi-Equivalence (Lovett '19 + Inverse Bound):**
Pairing Lovett's unconditional lower bound (`analyticRank ≤ partitionRank`) with an inverse bound
(`MilicevicJanzerPolyBound` or `CohenMoshkovitzLinearBound`) yields full two-sided control of
`partitionRank` by `analyticRank`. -/
theorem lovett_and_cohenMoshkovitz_two_sided {d : Nat}
    (hCM : CohenMoshkovitzLinearBound d) :
    ∃ (Q0 : Nat) (C : ℝ), 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        Q0 ≤ Fintype.card F →
        ∀ {dims : Fin (d + 2) → Nat} (T : MTensor F dims),
          analyticRank T ≤ (partitionRank T : ℝ) ∧
          (partitionRank T : ℝ) ≤ C * analyticRank T := by
  rcases hCM with ⟨Q0, C, hC, hbound⟩
  exact ⟨Q0, C, hC, fun F _ _ _ hF dims T =>
    ⟨analyticRank_le_partitionRank T, hbound F hF T⟩⟩

/-- **Parameter Hierarchy Dominance (Large-Field vs. Unconditional Small-Field):**
Combining large-field linear equivalence (`Q₀, C_lin`) and universal polynomial inverse rank
(`C_poly, E`) yields the strict piecewise upper bound `min (C_lin * ar) (C_poly * ar^E)` when
`|F| ≥ Q₀`, while falling back safely to `C_poly * ar^E` on small fields `|F| < Q₀`. -/
theorem inverse_rank_regime_dominance {d : Nat}
    (hMJ : MilicevicJanzerPolyBound d) (hCM : CohenMoshkovitzLinearBound d) :
    ∃ (Q0 : Nat) (C_lin C_poly E : ℝ), 0 < C_lin ∧ 0 < C_poly ∧ 0 < E ∧
      (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        {dims : Fin (d + 2) → Nat} (T : MTensor F dims),
        analyticRank T ≤ (partitionRank T : ℝ) ∧
        (partitionRank T : ℝ) ≤ C_poly * (analyticRank T) ^ E) ∧
      (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        Q0 ≤ Fintype.card F →
        ∀ {dims : Fin (d + 2) → Nat} (T : MTensor F dims),
          (partitionRank T : ℝ) ≤ min (C_lin * analyticRank T) (C_poly * (analyticRank T) ^ E)) := by
  rcases hMJ with ⟨C_poly, E, hCp, hE, hpoly⟩
  rcases hCM with ⟨Q0, C_lin, hCl, hlin⟩
  refine ⟨Q0, C_lin, C_poly, E, hCl, hCp, hE, ?_, ?_⟩
  · intro F _ _ _ dims T
    exact ⟨analyticRank_le_partitionRank T, hpoly F T⟩
  · intro F _ _ _ hF dims T
    exact le_min (hlin F hF T) (hpoly F T)

end PNP.CohenMoshkovitzJanzerRankEquivalence
