/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CHHS23PointLineCRTProtocolCore
import PNP.CommunicationComplexityClassesCore
import PNP.DeterministicQueryLiftingCore
import PNP.XORCommFourierSparsityCore

/-!
# `RankOne_n`: `𝔽₂`-Rank-`≤ 1` Core, Exact Count `R_n`, `BPP₀` Protocol, & `D^{eq} ≤ 2n` (`GHR '25`)

This module formalizes the foundational problem definition, exact combinatorial count,
constant-cost randomized parity-decision-tree / communication upper bound (`Theorem 6`),
and linear deterministic Equality-oracle upper bound (`Proposition 7`) from Sections 1, 2,
and 4 of Mika Göös, Nathaniel Harms, and Artur Riazanov (*Equality Is Far Weaker Than
Constant-Cost Communication*, *APPROX/RANDOM 2025*, LIPIcs Vol. 353, pp. 58:1–58:14,
`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.58`):

1. **Boolean `n × n` Matrices & `𝔽₂`-Rank-`≤ 1` Characterization (`Section 1`):**
   - Bridges flat bit vectors `Assignment (n * n) = Fin (n * n) → Bool` with
     `Matrix (Fin n) (Fin n) Bool` via `unflatMat` / `flatMat`.
   - Defines `IsRankOneBoolMat M` (`∃ a b, ∀ i j, M i j = (a i && b j)`), proves equivalence
     to `𝔽₂`-matrix rank `≤ 1` (`isRankOneBoolMat_iff_rank_le_one`), and proves the row-equality
     characterization (`isRankOneBoolMat_iff_rows_eq`) used by Equality-oracle protocols.
   - Defines `rankOneBool n` and the XOR-lifted two-party problem
     `rankOneComm n := xorLift (rankOneBool n)`.
2. **Exact Rank-`≤ 1` Count `R_n = (2^n - 1)^2 + 1` & Frobenius Energy (`Section 2`):**
   - Corrects the overcount `2^{2n}` (caused by empty rectangles `(∅, B)` and `(A, ∅)` collapsing
     to the single zero matrix) to the exact cardinality `rankOneCount n = (2 ^ n - 1) ^ 2 + 1`
     (`card_rankOneBool_eq`) and exact Frobenius energy `‖M‖_F^2 = 2^{n^2} · R_n`
     (`frobNormSq_rankOneComm`).
3. **Constant-Cost Randomized Parity Decision Tree & Communication (`Theorem 6`, `Section 3`):**
   - Implements the `2 × 2` random parity projection (`A₁, A₂, B₁, B₂ ⊆ [n]`): accepts
     `rk(M) ≤ 1` with probability `1` and rejects `rk(M) ≥ 2` with probability `≥ 9 / 64`
     (proved via uniform fibers onto `𝔽₂`-linear column/row spaces and `(5K - 4)(K - 4) ≥ 0`
     for `K ≥ 4`).
   - Amplifies across `8` independent trials (`(55 / 64)^8 < 3 / 10 < 1 / 3`), giving a
     randomized parity decision tree of depth `32`, `HasCoRPCost (rankOneComm n) 64`, and
     `HasBPPCost (rankOneComm n) 64` (plus exact `(55 / 64)^8` error witness).
4. **Equality-Oracle Upper Bound & Non-Uniform Communication Classes (`Proposition 7`, `Section 4`):**
   - Constructs a deterministic Equality-oracle protocol of depth `≤ 2 * n` computing
     `rankOneComm n` (`hasDeqCost_rankOne_le_two_n`).
   - Defines `HasNDeqCost`, `HasNDeqTotalCost`, `InBPP0cc`, `InCoRP0cc`, `InPEqcc`, `InNPEqcc`,
     and `rankOneFamily`, proving `rankOneFamily ∈ InBPP0cc` and `rankOneFamily ∈ InBPPcc`.

## References

- Mika Göös, Nathaniel Harms, and Artur Riazanov (2025), *Equality Is Far Weaker Than
  Constant-Cost Communication*, *APPROX/RANDOM 2025*, LIPIcs Vol. 353, pp. 58:1–58:14,
  `https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.58`.
- Alexander Sherstov and Andrey Storozhenko (2024), *The communication complexity of
  approximating matrix rank*, *IEEE FOCS 2024*, pp. 433–462.
-/

set_option autoImplicit false

namespace PNP.GHR25RankOneEqualityCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasCoRPCost HasBPPCost
  hasCoRP_to_hasBPP CommFamily PolylogCost polylogCost_const polylogCost_of_le
  InBPPcc InCoRPcc)
open PNP.CHHS23PointLineCRTProtocolCore (boolMat DetEqProtocol HasDeqCost HasUPeqCost
  hasDeqCost_to_hasUPeqCost)
open PNP.XORCommFourierSparsityCore (vecZero vecUnit vecXor vecZMod f2Dot f2Dot_comm
  f2Dot_xor_left f2Dot_xor_right f2Dot_zero_left xorShiftEquiv sum_xor_shift
  xorLift ParityDT HasPDTDepth hasCCCost_xorLift_le_two_mul_pdt)

/-! ## Section 1: `n × n` Boolean Matrices and `𝔽₂`-Rank-`≤ 1` Characterization -/

/-- Unflatten a bit vector `x : Assignment (n * n)` into an `n × n` Boolean matrix. -/
def unflatMat {n : ℕ} (x : Assignment (n * n)) : Matrix (Fin n) (Fin n) Bool :=
  fun i j => x (finProdFinEquiv (i, j))

/-- Flatten an `n × n` Boolean matrix `M` into a bit vector in `Assignment (n * n)`. -/
def flatMat {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) : Assignment (n * n) :=
  fun k => let p := finProdFinEquiv.symm k; M p.1 p.2

/-- `unflatMat (flatMat M) = M`. -/
@[simp] theorem unflatMat_flatMat {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :
    unflatMat (flatMat M) = M := by
  ext i j
  simp [unflatMat, flatMat]

/-- `flatMat (unflatMat x) = x`. -/
@[simp] theorem flatMat_unflatMat {n : ℕ} (x : Assignment (n * n)) :
    flatMat (unflatMat x) = x := by
  funext k
  dsimp only [flatMat, unflatMat]
  rw [finProdFinEquiv.apply_symm_apply]

/-- Equivalence between `Assignment (n * n)` and `Matrix (Fin n) (Fin n) Bool`. -/
def matFlatEquiv (n : ℕ) : Assignment (n * n) ≃ Matrix (Fin n) (Fin n) Bool where
  toFun := unflatMat
  invFun := flatMat
  left_inv := flatMat_unflatMat
  right_inv := unflatMat_flatMat

/-- Unflattening commutes with entrywise XOR. -/
@[simp] theorem unflatMat_vecXor {n : ℕ} (x y : Assignment (n * n)) (i j : Fin n) :
    unflatMat (vecXor x y) i j = xor (unflatMat x i j) (unflatMat y i j) :=
  rfl

/-- Rank-`≤ 1` outer-product matrix formed by row selector `a` and column selector `b`. -/
def rectMat {n : ℕ} (a b : Fin n → Bool) : Matrix (Fin n) (Fin n) Bool :=
  fun i j => a i && b j

/-- Combinatorial rank-`≤ 1` predicate: `M` is an outer product `a ⊗ b` of two Boolean vectors. -/
def IsRankOneBoolMat {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) : Prop :=
  ∃ a b : Fin n → Bool, ∀ i j : Fin n, M i j = (a i && b j)

/-- Embed an `n × n` Boolean matrix into `Matrix (Fin n) (Fin n) (ZMod 2)`. -/
def matToZMod {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if M i j then 1 else 0

/-- Entrywise XOR of Boolean matrices corresponds to addition in `Matrix (Fin n) (Fin n) (ZMod 2)`. -/
theorem matToZMod_xor {n : ℕ} (A B : Matrix (Fin n) (Fin n) Bool) :
    matToZMod (fun i j => xor (A i j) (B i j)) = matToZMod A + matToZMod B := by
  ext i j
  dsimp only [matToZMod, Matrix.add_apply]
  by_cases hA : A i j = true <;> by_cases hB : B i j = true <;> simp [hA, hB]
  decide

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_col_in_span_of_finrank_le_one {F E : Type*} [Field F]
    [AddCommGroup E] [Module F E] [Module.Finite F E]
    (W : Submodule F E) (hW : Module.finrank F W ≤ 1)
    {v₀ v : E} (hv₀ : v₀ ∈ W) (hv₀_ne : v₀ ≠ 0) (hv : v ∈ W) :
    v ∈ Submodule.span F {v₀} := by
  have hle : Submodule.span F {v₀} ≤ W :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀)
  have hfin : Module.finrank F (Submodule.span F {v₀}) = 1 :=
    finrank_span_singleton hv₀_ne
  have hfinW : Module.finrank F W = 1 := by
    have h1 : Module.finrank F (Submodule.span F {v₀}) ≤ Module.finrank F W :=
      Submodule.finrank_mono hle
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)) ▸ hv

private theorem rank_le_one_col_in_span {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hrank : A.rank ≤ 1) (j₀ j : Fin n) (hc₀_ne : (fun r => A r j₀) ≠ 0) :
    (fun r => A r j) ∈ Submodule.span (ZMod 2) {fun r => A r j₀} := by
  let c₀ : Fin n → ZMod 2 := fun r => A r j₀
  let c : Fin n → ZMod 2 := fun r => A r j
  have hc₀_mem : c₀ ∈ LinearMap.range A.mulVecLin := by
    refine ⟨Pi.single j₀ 1, ?_⟩
    ext r
    simp [c₀, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hc_mem : c ∈ LinearMap.range A.mulVecLin := by
    refine ⟨Pi.single j 1, ?_⟩
    ext r
    simp [c, Matrix.mulVec, dotProduct, Pi.single_apply]
  exact zmod2_col_in_span_of_finrank_le_one (LinearMap.range A.mulVecLin) hrank hc₀_mem hc₀_ne hc_mem

/-- Exact equivalence between combinatorial `IsRankOneBoolMat M` and `𝔽₂`-matrix rank `≤ 1`. -/
theorem isRankOneBoolMat_iff_rank_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :
    IsRankOneBoolMat M ↔ (matToZMod M).rank ≤ 1 := by
  constructor
  · rintro ⟨a, b, hab⟩
    have hmat : matToZMod M =
        Matrix.vecMulVec (fun i => if a i then (1 : ZMod 2) else 0)
          (fun j => if b j then (1 : ZMod 2) else 0) := by
      ext i j
      dsimp only [matToZMod, Matrix.vecMulVec_apply]
      rw [hab i j]
      cases a i <;> cases b j <;> decide
    rw [hmat]
    exact Matrix.rank_vecMulVec_le _ _
  · intro hrank
    by_cases hall : ∀ i j : Fin n, M i j = false
    · refine ⟨fun _ => false, fun _ => false, fun i j => ?_⟩
      simp [hall i j]
    · push Not at hall
      obtain ⟨i₀, j₀, hij0⟩ := hall
      have hij0_t : M i₀ j₀ = true := Bool.eq_true_of_not_eq_false hij0
      refine ⟨fun i => M i j₀, fun j => M i₀ j, fun i j => ?_⟩
      let c₀ : Fin n → ZMod 2 := fun r => matToZMod M r j₀
      let c : Fin n → ZMod 2 := fun r => matToZMod M r j
      have hc₀_ne : c₀ ≠ 0 := by
        intro h0
        have hi := congrFun h0 i₀
        simp [c₀, matToZMod, hij0_t] at hi
      have hc_span : c ∈ Submodule.span (ZMod 2) {c₀} :=
        rank_le_one_col_in_span (matToZMod M) hrank j₀ j hc₀_ne
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hc_span
      have hα_i₀ : α * c₀ i₀ = c i₀ := congrFun hα i₀
      have hα_i : α * c₀ i = c i := congrFun hα i
      have hc₀_i₀ : c₀ i₀ = 1 := by simp [c₀, matToZMod, hij0_t]
      rw [hc₀_i₀, mul_one] at hα_i₀
      rw [hα_i₀] at hα_i
      dsimp only [c, c₀, matToZMod] at hα_i
      cases h1 : M i₀ j <;> cases h2 : M i j₀ <;> cases h3 : M i j <;>
        simp [h1, h2, h3] at hα_i ⊢

/-- Row-equality characterization: `IsRankOneBoolMat M` holds iff all nonzero rows of `M`
are identical. -/
theorem isRankOneBoolMat_iff_rows_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :
    IsRankOneBoolMat M ↔
      ∀ i j : Fin n, (∃ c, M i c = true) → (∃ c, M j c = true) → ∀ c, M i c = M j c := by
  constructor
  · rintro ⟨a, b, hab⟩ i j ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ c
    rw [hab i c₁] at hc₁
    rw [hab j c₂] at hc₂
    have hai : a i = true := (Bool.and_eq_true _ _ |>.mp hc₁).1
    have haj : a j = true := (Bool.and_eq_true _ _ |>.mp hc₂).1
    rw [hab i c, hab j c, hai, haj]
  · intro hrows
    classical
    by_cases hzero : ∀ i c : Fin n, M i c = false
    · refine ⟨fun _ => false, fun _ => false, fun i j => ?_⟩
      simp [hzero i j]
    · push Not at hzero
      obtain ⟨i₀, c₀, hi₀c₀⟩ := hzero
      have hi₀_nz : ∃ c, M i₀ c = true := ⟨c₀, Bool.eq_true_of_not_eq_false hi₀c₀⟩
      refine ⟨fun i => decide (∃ c, M i c = true), fun j => M i₀ j, fun i j => ?_⟩
      by_cases hi : ∃ c, M i c = true
      · simp only [hi, decide_true, Bool.true_and]
        exact hrows i i₀ hi hi₀_nz j
      · have hnot : ¬ ∃ c, M i c = true := hi
        have hfalse : M i j = false := Bool.eq_false_iff.mpr fun h => hi ⟨j, h⟩
        simp only [decide_eq_false_iff_not.mpr hnot, hfalse]
        rfl

private def rowsEqBool {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      if ((List.finRange n).any fun c => M i c) && ((List.finRange n).any fun c => M j c)
      then (List.finRange n).all fun c => M i c == M j c
      else true

private theorem rowsEqBool_eq_true_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :
    rowsEqBool M = true ↔
      ∀ i j : Fin n, (∃ c, M i c = true) → (∃ c, M j c = true) → ∀ c, M i c = M j c := by
  simp only [rowsEqBool, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h i j ⟨c1, hc1⟩ ⟨c2, hc2⟩ c
    have hij := h i j
    have hcond : (((List.finRange n).any fun x => M i x) &&
        ((List.finRange n).any fun x => M j x)) = true := by
      simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
      exact ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩
    split at hij
    · rw [List.all_eq_true] at hij
      exact beq_iff_eq.mp (hij c (List.mem_finRange c))
    · next hneg => exact absurd hcond hneg
  · intro h i j
    split
    · next hcond =>
      simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and] at hcond
      rw [List.all_eq_true]
      intro c _
      exact beq_iff_eq.mpr (h i j hcond.1 hcond.2 c)
    · rfl

/-- Decidability of `IsRankOneBoolMat` via the finite row-equality characterization. -/
instance instDecidableIsRankOneBoolMat {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :
    Decidable (IsRankOneBoolMat M) :=
  decidable_of_iff (rowsEqBool M = true)
    ((rowsEqBool_eq_true_iff M).trans (isRankOneBoolMat_iff_rows_eq M).symm)

/-- Decidable Boolean indicator `f(M) = 1 ↔ rk_{𝔽₂}(M) ≤ 1` on `Assignment (n * n)`. -/
def rankOneBool (n : ℕ) (x : Assignment (n * n)) : Bool :=
  decide (IsRankOneBoolMat (unflatMat x))

/-- Characterization of `rankOneBool n x = true`. -/
theorem rankOneBool_eq_true_iff {n : ℕ} (x : Assignment (n * n)) :
    rankOneBool n x = true ↔ IsRankOneBoolMat (unflatMat x) := by
  simp [rankOneBool]

/-- Characterization of `rankOneBool n x = true` via `𝔽₂`-matrix rank. -/
theorem rankOneBool_eq_true_iff_rank {n : ℕ} (x : Assignment (n * n)) :
    rankOneBool n x = true ↔ (matToZMod (unflatMat x)).rank ≤ 1 := by
  rw [rankOneBool_eq_true_iff, isRankOneBoolMat_iff_rank_le_one]

/-- The XOR-lifted two-party communication problem `RankOne_n(A, B) = [rk_{𝔽₂}(A ⊕ B) ≤ 1]`. -/
def rankOneComm (n : ℕ) : Assignment (n * n) → Assignment (n * n) → Bool :=
  xorLift (rankOneBool n)

/-- `RankOne_n` matrix is symmetric: `rankOneComm n x y = rankOneComm n y x`. -/
theorem rankOneComm_symm (n : ℕ) (x y : Assignment (n * n)) :
    rankOneComm n x y = rankOneComm n y x := by
  dsimp only [rankOneComm, xorLift]
  rw [PNP.XORCommFourierSparsityCore.vecXor_comm x y]

/-- `RankOne_n(x, y) = true` iff `(matToZMod (unflatMat x) + matToZMod (unflatMat y)).rank ≤ 1`. -/
theorem rankOneComm_eq_true_iff_rank {n : ℕ} (x y : Assignment (n * n)) :
    rankOneComm n x y = true ↔
      (matToZMod (unflatMat x) + matToZMod (unflatMat y)).rank ≤ 1 := by
  dsimp only [rankOneComm, xorLift]
  rw [rankOneBool_eq_true_iff_rank]
  have hmat : unflatMat (vecXor x y) =
      fun i j => xor (unflatMat x i j) (unflatMat y i j) := by
    ext i j; rfl
  rw [hmat, matToZMod_xor]

/-- A `2 × 2` Boolean matrix has `𝔽₂`-rank `≤ 1` iff `M 0 0 && M 1 1 = M 0 1 && M 1 0`. -/
theorem isRankOneBoolMat_two_iff (M : Matrix (Fin 2) (Fin 2) Bool) :
    IsRankOneBoolMat M ↔ (M 0 0 && M 1 1) = (M 0 1 && M 1 0) := by
  rw [isRankOneBoolMat_iff_rows_eq]
  constructor
  · intro h
    by_cases h0 : ∃ c, M 0 c = true
    · by_cases h1 : ∃ c, M 1 c = true
      · have h01 := h 0 1 h0 h1 0
        have h02 := h 0 1 h0 h1 1
        rw [h01, h02, Bool.and_comm (M 1 0) (M 1 1)]
      · push Not at h1
        have h10 : M 1 0 = false := Bool.eq_false_iff.mpr (h1 0)
        have h11 : M 1 1 = false := Bool.eq_false_iff.mpr (h1 1)
        simp [h10, h11]
    · push Not at h0
      have h00 : M 0 0 = false := Bool.eq_false_iff.mpr (h0 0)
      have h01 : M 0 1 = false := Bool.eq_false_iff.mpr (h0 1)
      simp [h00, h01]
  · intro heq i j hi hj c
    fin_cases i <;> fin_cases j <;> fin_cases c
    · rfl
    · rfl
    · obtain ⟨c1, hc1⟩ := hi
      obtain ⟨c2, hc2⟩ := hj
      fin_cases c1 <;> fin_cases c2 <;>
        cases h00 : M 0 0 <;> cases h01 : M 0 1 <;> cases h10 : M 1 0 <;> cases h11 : M 1 1 <;>
        simp_all
    · obtain ⟨c1, hc1⟩ := hi
      obtain ⟨c2, hc2⟩ := hj
      fin_cases c1 <;> fin_cases c2 <;>
        cases h00 : M 0 0 <;> cases h01 : M 0 1 <;> cases h10 : M 1 0 <;> cases h11 : M 1 1 <;>
        simp_all
    · obtain ⟨c1, hc1⟩ := hi
      obtain ⟨c2, hc2⟩ := hj
      fin_cases c1 <;> fin_cases c2 <;>
        cases h00 : M 0 0 <;> cases h01 : M 0 1 <;> cases h10 : M 1 0 <;> cases h11 : M 1 1 <;>
        simp_all
    · obtain ⟨c1, hc1⟩ := hi
      obtain ⟨c2, hc2⟩ := hj
      fin_cases c1 <;> fin_cases c2 <;>
        cases h00 : M 0 0 <;> cases h01 : M 0 1 <;> cases h10 : M 1 0 <;> cases h11 : M 1 1 <;>
        simp_all
    · rfl
    · rfl

/-! ## Section 2: Exact Rank-`≤ 1` Count `R_n = (2^n - 1)^2 + 1` and Frobenius Norm -/

/-- Exact number of `n × n` matrices over `𝔽₂` of rank at most `1`:
`R_n = (2^n - 1)^2 + 1` (`1` zero matrix plus `(2^n - 1)^2` nonzero outer products). -/
def rankOneCount (n : ℕ) : ℕ :=
  (2 ^ n - 1) ^ 2 + 1

private theorem rectMat_ne_zero_iff {n : ℕ} (a b : Fin n → Bool) :
    rectMat a b ≠ (fun _ _ => false) ↔ (a ≠ fun _ => false) ∧ (b ≠ fun _ => false) := by
  constructor
  · intro hne
    constructor
    · intro ha
      apply hne; ext i j; simp [rectMat, ha]
    · intro hb
      apply hne; ext i j; simp [rectMat, hb]
  · rintro ⟨ha, hb⟩ heq
    have ha' : ∃ i, a i = true := by
      by_contra h
      push Not at h
      exact ha (funext fun i => Bool.eq_false_iff.mpr (h i))
    have hb' : ∃ j, b j = true := by
      by_contra h
      push Not at h
      exact hb (funext fun j => Bool.eq_false_iff.mpr (h j))
    obtain ⟨i, hi⟩ := ha'
    obtain ⟨j, hj⟩ := hb'
    have h0 := congrFun (congrFun heq i) j
    simp [rectMat, hi, hj] at h0

private theorem rectMat_injOn_nonzero {n : ℕ}
    {a₁ b₁ a₂ b₂ : Fin n → Bool}
    (ha₁ : a₁ ≠ fun _ => false) (hb₁ : b₁ ≠ fun _ => false)
    (heq : rectMat a₁ b₁ = rectMat a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha₁' : ∃ i, a₁ i = true := by
    by_contra h; push Not at h; exact ha₁ (funext fun i => Bool.eq_false_iff.mpr (h i))
  have hb₁' : ∃ j, b₁ j = true := by
    by_contra h; push Not at h; exact hb₁ (funext fun j => Bool.eq_false_iff.mpr (h j))
  obtain ⟨i₀, hi₀⟩ := ha₁'
  obtain ⟨j₀, hj₀⟩ := hb₁'
  have hj₀_eq : rectMat a₁ b₁ i₀ j₀ = rectMat a₂ b₂ i₀ j₀ := congrFun (congrFun heq i₀) j₀
  simp only [rectMat, hi₀, hj₀, Bool.true_and] at hj₀_eq
  have ha₂i₀ : a₂ i₀ = true := (Bool.and_eq_true _ _ |>.mp hj₀_eq.symm).1
  have hb₂j₀ : b₂ j₀ = true := (Bool.and_eq_true _ _ |>.mp hj₀_eq.symm).2
  constructor
  · funext i
    have hi := congrFun (congrFun heq i) j₀
    simpa [rectMat, hj₀, hb₂j₀] using hi
  · funext j
    have hj := congrFun (congrFun heq i₀) j
    simpa [rectMat, hi₀, ha₂i₀] using hj

/-- Exact cardinality of `{M ∈ {0, 1}^{n × n} : rk_{𝔽₂}(M) ≤ 1}` equals
`rankOneCount n = (2 ^ n - 1) ^ 2 + 1`. -/
theorem card_rankOneBool_eq (n : ℕ) :
    (Finset.univ.filter fun x : Assignment (n * n) => rankOneBool n x = true).card =
      rankOneCount n := by
  classical
  let nzVec := Finset.univ.filter fun a : Fin n → Bool => a ≠ fun _ => false
  have hnz_card : nzVec.card = 2 ^ n - 1 := by
    have hcomp : nzVec = Finset.univ.erase (fun _ => false) := by
      ext a; simp [nzVec]
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let S := Finset.univ.filter fun x : Assignment (n * n) => rankOneBool n x = true
  let S_nz := S.erase (vecZero (n * n))
  have hzero_mem : vecZero (n * n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rankOneBool_eq_true_iff]
    refine ⟨fun _ => false, fun _ => false, fun i j => ?_⟩
    simp [unflatMat, vecZero]
  have hS_card : S.card = S_nz.card + 1 :=
    (Finset.card_erase_add_one hzero_mem).symm
  have hS_nz_card : S_nz.card = (nzVec ×ˢ nzVec).card := by
    refine Finset.card_bij
      (fun (p : (Fin n → Bool) × (Fin n → Bool)) _ => flatMat (rectMat p.1 p.2))
      ?_ ?_ ?_ |>.symm
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_product, nzVec, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro heq
        have h1 : rectMat a b = (fun _ _ => false) := by
          have := congrArg unflatMat heq
          rw [unflatMat_flatMat] at this
          ext i j
          have hij := congrFun (congrFun this i) j
          simpa [unflatMat, vecZero] using hij
        exact ((rectMat_ne_zero_iff a b).mpr hp) h1
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rankOneBool_eq_true_iff]
        exact ⟨a, b, fun i j => by simp [rectMat]⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      simp only [Finset.mem_product, nzVec, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hmat : rectMat a₁ b₁ = rectMat a₂ b₂ := by
        have := congrArg unflatMat heq
        simpa using this
      obtain ⟨ha, hb⟩ := rectMat_injOn_nonzero hp₁.1 hp₁.2 hmat
      exact Prod.ext ha hb
    · intro x hx
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rankOneBool_eq_true_iff] at hmem
      obtain ⟨a, b, hab⟩ := hmem
      have hmat : rectMat a b = unflatMat x := by
        ext i j; exact (hab i j).symm
      have hnz_mat : rectMat a b ≠ (fun _ _ => false) := by
        intro h0
        apply hne
        funext k
        have := congrFun (congrFun hmat (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
        have h0' := congrFun (congrFun h0 (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
        simp only [unflatMat, finProdFinEquiv.apply_symm_apply] at this
        rw [h0'] at this
        exact this.symm
      have hp := (rectMat_ne_zero_iff a b).mp hnz_mat
      refine ⟨(a, b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · simp [nzVec, hp.1]
      · simp [nzVec, hp.2]
      · rw [hmat, flatMat_unflatMat]
  rw [hS_card, hS_nz_card, Finset.card_product, hnz_card]
  dsimp only [rankOneCount]
  ring

/-- `1 ≤ rankOneCount n` for all `n`. -/
theorem one_le_rankOneCount (n : ℕ) : 1 ≤ rankOneCount n := by
  dsimp only [rankOneCount]; omega

/-- For `n ≥ 2`, `2 ^ (2 * n) ≤ 2 * rankOneCount n`. -/
theorem two_pow_le_two_mul_rankOneCount {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (2 * n) ≤ 2 * rankOneCount n := by
  have h2n : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  dsimp only [rankOneCount]
  have hpow : 2 ^ (2 * n) = (2 ^ n) ^ 2 := by rw [Nat.mul_comm, Nat.pow_mul]
  rw [hpow]
  zify [show 1 ≤ 2 ^ n by omega]
  nlinarith

/-- For `n ≥ 3`, `3 * 2 ^ (2 * n) ≤ 4 * rankOneCount n`. -/
theorem three_mul_two_pow_le_four_mul_rankOneCount {n : ℕ} (hn : 3 ≤ n) :
    3 * 2 ^ (2 * n) ≤ 4 * rankOneCount n := by
  have h2n : 8 ≤ 2 ^ n := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  dsimp only [rankOneCount]
  have hpow : 2 ^ (2 * n) = (2 ^ n) ^ 2 := by rw [Nat.mul_comm, Nat.pow_mul]
  rw [hpow]
  zify [show 1 ≤ 2 ^ n by omega]
  nlinarith

/-- For `n ≥ 6`, `31 * 2 ^ (2 * n) ≤ 32 * rankOneCount n`. -/
theorem thirtyone_mul_two_pow_le_thirtytwo_mul_rankOneCount {n : ℕ} (hn : 6 ≤ n) :
    31 * 2 ^ (2 * n) ≤ 32 * rankOneCount n := by
  have h2n : 64 ≤ 2 ^ n := by
    calc 64 = 2 ^ 6 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  dsimp only [rankOneCount]
  have hpow : 2 ^ (2 * n) = (2 ^ n) ^ 2 := by rw [Nat.mul_comm, Nat.pow_mul]
  rw [hpow]
  zify [show 1 ≤ 2 ^ n by omega]
  nlinarith

/-- For `n ≥ 11`, `1023 * 2 ^ (2 * n) ≤ 1024 * rankOneCount n`. -/
theorem ratio_rankOneCount_ge_1023_1024 {n : ℕ} (hn : 11 ≤ n) :
    1023 * 2 ^ (2 * n) ≤ 1024 * rankOneCount n := by
  have h2n : 2048 ≤ 2 ^ n := by
    calc 2048 = 2 ^ 11 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  dsimp only [rankOneCount]
  have hpow : 2 ^ (2 * n) = (2 ^ n) ^ 2 := by rw [Nat.mul_comm, Nat.pow_mul]
  rw [hpow]
  zify [show 1 ≤ 2 ^ n by omega]
  nlinarith

/-- Exact count of `1`-entries in `rankOneComm n`: `2^{n^2} · R_n`. -/
theorem card_rankOneComm_ones (n : ℕ) :
    (∑ x : Assignment (n * n),
      (Finset.univ.filter fun y : Assignment (n * n) => rankOneComm n x y = true).card) =
      2 ^ (n * n) * rankOneCount n := by
  have hrow : ∀ x : Assignment (n * n),
      (Finset.univ.filter fun y : Assignment (n * n) => rankOneComm n x y = true).card =
        rankOneCount n := by
    intro x
    rw [← card_rankOneBool_eq n]
    refine Finset.card_bij (fun y _ => vecXor x y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ heq
      have := congrArg (vecXor x) heq
      simpa using this
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨vecXor x z, ?_, ?_⟩
      · simpa [rankOneComm, xorLift] using hz
      · simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul]

/-- Exact Frobenius norm squared of `boolMat (rankOneComm n)`: `2^{n^2} · R_n`. -/
theorem frobNormSq_rankOneComm (n : ℕ) :
    ∑ x : Assignment (n * n), ∑ y : Assignment (n * n),
      (boolMat (rankOneComm n) x y) ^ 2 = (2 ^ (n * n) : ℝ) * (rankOneCount n : ℝ) := by
  have hsq : ∀ x y : Assignment (n * n),
      (boolMat (rankOneComm n) x y) ^ 2 = if rankOneComm n x y = true then (1 : ℝ) else 0 := by
    intro x y
    dsimp only [boolMat]
    cases rankOneComm n x y <;> simp
  simp_rw [hsq, Finset.sum_boole]
  have hnat : (∑ x : Assignment (n * n),
      ((Finset.univ.filter fun y => rankOneComm n x y = true).card : ℝ)) =
      (2 ^ (n * n) : ℝ) * (rankOneCount n : ℝ) := by
    exact_mod_cast card_rankOneComm_ones n
  exact hnat

/-! ## Section 3: Constant-Cost Randomized Parity Decision Tree & Communication (`Theorem 6`) -/

/-- Random trial parameter type `(A₁, A₂, B₁, B₂)` of subset indicators of `Fin n`. -/
abbrev TrialQuad (n : ℕ) : Type :=
  (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)

/-- Parity query vector `S_{A, B}` summing entries `(i, j)` with `A i = true` and `B j = true`. -/
def rectQueryVec {n : ℕ} (A B : Fin n → Bool) : Assignment (n * n) :=
  flatMat (rectMat A B)

/-- Inner product `f2Dot (rectQueryVec A B) x` equals the `𝔽₂`-sum `∑_{i, j} A_i B_j M_{i,j}`. -/
theorem f2Dot_rectQueryVec {n : ℕ} (A B : Fin n → Bool) (x : Assignment (n * n)) :
    (if f2Dot (rectQueryVec A B) x then (1 : ZMod 2) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        (if A i then (1 : ZMod 2) else 0) * matToZMod (unflatMat x) i j *
          (if B j then (1 : ZMod 2) else 0) := by
  have hvec : ∀ k : Fin (n * n),
      vecZMod (rectQueryVec A B) k =
        if (A (finProdFinEquiv.symm k).1 && B (finProdFinEquiv.symm k).2) = true then 1 else 0 := by
    intro k
    rfl
  dsimp only [f2Dot, matToZMod, dotProduct]
  simp_rw [hvec]
  have hdot : (∑ k : Fin (n * n),
      (if (A (finProdFinEquiv.symm k).1 && B (finProdFinEquiv.symm k).2) = true then
          (1 : ZMod 2) else 0) *
        vecZMod x k) =
      ∑ p : Fin n × Fin n,
        (if A p.1 = true then (1 : ZMod 2) else 0) * (if unflatMat x p.1 p.2 = true then 1 else 0) *
          (if B p.2 = true then (1 : ZMod 2) else 0) := by
    rw [← Equiv.sum_comp finProdFinEquiv.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    set p := finProdFinEquiv.symm k
    have hx : vecZMod x k = if unflatMat x p.1 p.2 = true then 1 else 0 := by
      simp only [vecZMod, unflatMat, p, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hx]
    by_cases hA : A p.1 = true <;> by_cases hB : B p.2 = true <;>
      by_cases hM : unflatMat x p.1 p.2 = true <;> simp [hA, hB, hM]
  rw [hdot, Fintype.sum_prod_type]
  set s : ZMod 2 := ∑ i : Fin n, ∑ j : Fin n,
    (if A i = true then (1 : ZMod 2) else 0) * (if unflatMat x i j = true then 1 else 0) *
      (if B j = true then (1 : ZMod 2) else 0)
  rcases zmod2_eq_zero_or_one s with hs | hs
  · rw [hs]; decide
  · rw [hs]; decide

/-- The projected `2 × 2` matrix `C_{α, β} = ⊕_{(i, j) ∈ A_α × B_β} M_{i, j}`. -/
def projTwoByTwo {n : ℕ} (q : TrialQuad n) (x : Assignment (n * n)) :
    Matrix (Fin 2) (Fin 2) Bool
  | 0, 0 => f2Dot (rectQueryVec q.1 q.2.2.1) x
  | 0, 1 => f2Dot (rectQueryVec q.1 q.2.2.2) x
  | 1, 0 => f2Dot (rectQueryVec q.2.1 q.2.2.1) x
  | 1, 1 => f2Dot (rectQueryVec q.2.1 q.2.2.2) x

/-- Single-trial `4`-query parity decision tree computing `[rk(C) ≤ 1]`. -/
def singleTrialPDT {n : ℕ} (q : TrialQuad n) : ParityDT (n * n) Bool :=
  .branch (rectQueryVec q.1 q.2.2.1) fun c00 =>
    .branch (rectQueryVec q.1 q.2.2.2) fun c01 =>
      .branch (rectQueryVec q.2.1 q.2.2.1) fun c10 =>
        .branch (rectQueryVec q.2.1 q.2.2.2) fun c11 =>
          .leaf (decide ((c00 && c11) = (c01 && c10)))

/-- Depth of `singleTrialPDT` is `4`. -/
theorem singleTrialPDT_depth {n : ℕ} (q : TrialQuad n) :
    (singleTrialPDT q).depth = 4 := by
  simp [singleTrialPDT, ParityDT.depth]

/-- Exact evaluation semantics of `singleTrialPDT`. -/
theorem singleTrialPDT_eval {n : ℕ} (q : TrialQuad n) (x : Assignment (n * n)) :
    (singleTrialPDT q).eval x = decide (IsRankOneBoolMat (projTwoByTwo q x)) := by
  dsimp only [singleTrialPDT, ParityDT.eval]
  have h00 : f2Dot (rectQueryVec q.1 q.2.2.1) x = projTwoByTwo q x 0 0 := rfl
  have h01 : f2Dot (rectQueryVec q.1 q.2.2.2) x = projTwoByTwo q x 0 1 := rfl
  have h10 : f2Dot (rectQueryVec q.2.1 q.2.2.1) x = projTwoByTwo q x 1 0 := rfl
  have h11 : f2Dot (rectQueryVec q.2.1 q.2.2.2) x = projTwoByTwo q x 1 1 := rfl
  rw [h00, h01, h10, h11, decide_eq_decide]
  exact (isRankOneBoolMat_two_iff (projTwoByTwo q x)).symm

private def replaceTruePDT {m : ℕ} : ParityDT m Bool → ParityDT m Bool → ParityDT m Bool
  | .leaf true, nxt => nxt
  | .leaf false, _ => .leaf false
  | .branch a k, nxt => .branch a fun b => replaceTruePDT (k b) nxt

/-- Sequential composition of `t` trials returning `true` iff every trial returns `true`. -/
def repeatAllPDT {n : ℕ} : (t : ℕ) → (Fin t → TrialQuad n) → ParityDT (n * n) Bool
  | 0, _ => .leaf true
  | t + 1, qs =>
      let head := singleTrialPDT (qs 0)
      let tail := repeatAllPDT t (fun i => qs i.succ)
      replaceTruePDT head tail

private theorem replaceTruePDT_eval {m : ℕ} (p₁ p₂ : ParityDT m Bool) (x : Assignment m) :
    (replaceTruePDT p₁ p₂).eval x = (p₁.eval x && p₂.eval x) := by
  induction p₁ with
  | leaf out => cases out <;> simp [replaceTruePDT, ParityDT.eval]
  | branch a k ih =>
      simp only [replaceTruePDT, ParityDT.eval]
      exact ih (f2Dot a x)

private theorem replaceTruePDT_depth {m : ℕ} (p₁ p₂ : ParityDT m Bool) :
    (replaceTruePDT p₁ p₂).depth ≤ p₁.depth + p₂.depth := by
  induction p₁ with
  | leaf out => cases out <;> simp [replaceTruePDT, ParityDT.depth]
  | branch a k ih =>
      have hF := ih false
      have hT := ih true
      simp only [replaceTruePDT, ParityDT.depth]
      omega

/-- Evaluation of `repeatAllPDT t qs`: `true` iff every trial `i` accepts `x`. -/
theorem repeatAllPDT_eval {n : ℕ} :
    ∀ (t : ℕ) (qs : Fin t → TrialQuad n) (x : Assignment (n * n)),
      (repeatAllPDT t qs).eval x = decide (∀ i : Fin t, (singleTrialPDT (qs i)).eval x = true)
  | 0, _, _ => by simp [repeatAllPDT, ParityDT.eval]
  | t + 1, qs, x => by
      dsimp only [repeatAllPDT]
      rw [replaceTruePDT_eval, repeatAllPDT_eval t (fun i => qs i.succ) x]
      by_cases h0 : (singleTrialPDT (qs 0)).eval x = true
      · simp only [h0, Bool.true_and, decide_eq_decide]
        constructor
        · intro h i
          refine Fin.cases h0 ?_ i
          exact h
        · intro h i
          exact h i.succ
      · have h0f : (singleTrialPDT (qs 0)).eval x = false := Bool.eq_false_iff.mpr h0
        rw [h0f, Bool.false_and]
        symm
        rw [decide_eq_false_iff_not]
        intro hall
        exact h0 (hall 0)

/-- Depth of `repeatAllPDT t qs` is at most `4 * t`. -/
theorem repeatAllPDT_depth {n : ℕ} :
    ∀ (t : ℕ) (qs : Fin t → TrialQuad n), (repeatAllPDT t qs).depth ≤ 4 * t
  | 0, _ => by simp [repeatAllPDT, ParityDT.depth]
  | t + 1, qs => by
      dsimp only [repeatAllPDT]
      have h1 := replaceTruePDT_depth (singleTrialPDT (qs 0)) (repeatAllPDT t fun i => qs i.succ)
      have h2 := singleTrialPDT_depth (qs 0)
      have h3 := repeatAllPDT_depth t (fun i => qs i.succ)
      omega

/-- Rank-`≤ 1` inputs pass every projection `singleTrialPDT q`. -/
theorem singleTrialPDT_true_of_rankOne {n : ℕ} (q : TrialQuad n) {x : Assignment (n * n)}
    (hx : rankOneBool n x = true) : (singleTrialPDT q).eval x = true := by
  rw [singleTrialPDT_eval, decide_eq_true_eq, isRankOneBoolMat_two_iff]
  rw [rankOneBool_eq_true_iff] at hx
  obtain ⟨a, b, hab⟩ := hx
  have hentry : ∀ A B : Fin n → Bool,
      (if f2Dot (rectQueryVec A B) x then (1 : ZMod 2) else 0) =
        (∑ i : Fin n, (if A i then (1 : ZMod 2) else 0) * (if a i then 1 else 0)) *
          (∑ j : Fin n, (if b j then (1 : ZMod 2) else 0) * (if B j then 1 else 0)) := by
    intro A B
    rw [f2Dot_rectQueryVec]
    have hterm : ∀ i j : Fin n,
        (if A i then (1 : ZMod 2) else 0) * matToZMod (unflatMat x) i j *
            (if B j then (1 : ZMod 2) else 0) =
          ((if A i then (1 : ZMod 2) else 0) * (if a i then 1 else 0)) *
            ((if b j then (1 : ZMod 2) else 0) * (if B j then 1 else 0)) := by
      intro i j
      dsimp only [matToZMod]
      rw [hab i j]
      cases A i <;> cases a i <;> cases b j <;> cases B j <;> decide
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  let α : Fin 2 → ZMod 2 := fun r =>
    let A := if r = 0 then q.1 else q.2.1
    ∑ i : Fin n, (if A i then (1 : ZMod 2) else 0) * (if a i then 1 else 0)
  let β : Fin 2 → ZMod 2 := fun c =>
    let B := if c = 0 then q.2.2.1 else q.2.2.2
    ∑ j : Fin n, (if b j then (1 : ZMod 2) else 0) * (if B j then 1 else 0)
  have heq_zmod : (if (projTwoByTwo q x 0 0 && projTwoByTwo q x 1 1) then (1 : ZMod 2) else 0) =
      (if (projTwoByTwo q x 0 1 && projTwoByTwo q x 1 0) then (1 : ZMod 2) else 0) := by
    have hm : ∀ r c : Fin 2,
        (if projTwoByTwo q x r c then (1 : ZMod 2) else 0) = α r * β c := by
      intro r c
      have h2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z => by omega
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      rcases h2 r with rfl | rfl <;> rcases h2 c with rfl | rfl
      · dsimp only [projTwoByTwo, α, β]
        simp only [ite_true]
        exact hentry q.1 q.2.2.1
      · dsimp only [projTwoByTwo, α, β]
        simp only [h10, ite_true, ite_false]
        exact hentry q.1 q.2.2.2
      · dsimp only [projTwoByTwo, α, β]
        simp only [h10, ite_true, ite_false]
        exact hentry q.2.1 q.2.2.1
      · dsimp only [projTwoByTwo, α, β]
        simp only [h10, ite_false]
        exact hentry q.2.1 q.2.2.2
    have hmul : ∀ u v : Bool,
        (if (u && v) then (1 : ZMod 2) else 0) =
          (if u then (1 : ZMod 2) else 0) * (if v then (1 : ZMod 2) else 0) := by
      intro u v; cases u <;> cases v <;> decide
    rw [hmul, hmul, hm 0 0, hm 1 1, hm 0 1, hm 1 0]
    ring
  cases hL : (projTwoByTwo q x 0 0 && projTwoByTwo q x 1 1) <;>
    cases hR : (projTwoByTwo q x 0 1 && projTwoByTwo q x 1 0) <;>
    simp_all

/-- Linear-algebraic fiber-counting helper: every vector in the range of a linear map between
finite `ZMod 2`-modules has equal fiber cardinality `|V| / |range f|`. -/
private theorem card_fiber_linearMap_eq {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [DecidableEq V] [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
    (f : V →ₗ[ZMod 2] W) {w : W} (hw : w ∈ LinearMap.range f) :
    (Finset.univ.filter fun v : V => f v = w).card =
      (Finset.univ.filter fun v : V => f v = 0).card := by
  obtain ⟨v₀, rfl⟩ := hw
  refine Finset.card_bij (fun v _ => v - v₀) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [map_sub, hv, sub_self]
  · intro v₁ _ v₂ _ heq
    have := congrArg (· + v₀) heq
    simpa [sub_add_cancel] using this
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine ⟨v + v₀, ?_, add_sub_cancel_right v v₀⟩
    rw [map_add, hv, zero_add]

/-- Polynomial inequality `3 K^2 ≤ 8 (K - 1) (K - 2)` for all `K ≥ 4`. -/
private theorem three_mul_sq_le_eight_mul_pred {K : ℕ} (hK : 4 ≤ K) :
    3 * K ^ 2 ≤ 8 * (K - 1) * (K - 2) := by
  have h1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
  have h2 : ((K - 2 : ℕ) : ℤ) = (K : ℤ) - 2 := by omega
  zify
  rw [h1, h2]
  nlinarith [show (4 : ℤ) ≤ K by omega]

/-- Linear-map column-space evaluation of `matToZMod (unflatMat x)`. -/
private def colSpaceMap {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  M.mulVecLin

private theorem zmod2_fiber_product_card {n : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    let Rng : Finset (Fin n → ZMod 2) := Finset.univ.image φ
    let kerSize : ℕ := (Finset.univ.filter fun u : Fin n → ZMod 2 => φ u = 0).card
    Fintype.card (Fin n → ZMod 2) = Rng.card * kerSize := by
  intro Rng kerSize
  have hpart : (Finset.univ : Finset (Fin n → ZMod 2)) =
      Rng.biUnion (fun w => Finset.univ.filter fun u => φ u = w) := by
    ext u
    simp only [Rng, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      true_and, true_iff]
    exact ⟨φ u, ⟨u, rfl⟩, rfl⟩
  have hdisj : (Rng : Set (Fin n → ZMod 2)).PairwiseDisjoint
      (fun w => Finset.univ.filter fun u => φ u = w) := by
    intro w₁ _ w₂ _ hne s hs₁ hs₂ u hu
    have hu₁ := (Finset.mem_filter.mp (hs₁ hu)).2
    have hu₂ := (Finset.mem_filter.mp (hs₂ hu)).2
    exact absurd (hu₁.symm.trans hu₂) hne
  rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
  have hcongr : ∀ w ∈ Rng, (Finset.univ.filter fun u => φ u = w).card = kerSize := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u₀, _, rfl⟩
    exact card_fiber_linearMap_eq φ ⟨u₀, rfl⟩
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]

private theorem zmod2_range_card_ge_four {n : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (hfin_ge2 : 2 ≤ Module.finrank (ZMod 2) (LinearMap.range φ)) :
    4 ≤ (Finset.univ.image φ).card := by
  let Rng : Finset (Fin n → ZMod 2) := Finset.univ.image φ
  change 4 ≤ Rng.card
  by_contra hlt
  push Not at hlt
  have h0_mem : (0 : Fin n → ZMod 2) ∈ Rng :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, map_zero φ⟩
  have hex0 : ∃ v₀ ∈ Rng, v₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hbot : LinearMap.range φ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rcases hv with ⟨u, rfl⟩
      exact hnone (φ u) (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
    rw [hbot, finrank_bot] at hfin_ge2
    omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hex0
  have hsub_span : LinearMap.range φ ≤ Submodule.span (ZMod 2) {v₀} := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · by_cases hvv0 : v = v₀
      · subst hvv0; exact Submodule.subset_span (Set.mem_singleton _)
      · rcases hv with ⟨u, hu⟩
        rcases Finset.mem_image.mp hv₀_mem with ⟨u₀, _, hu₀⟩
        have hv_mem : v ∈ Rng := Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩
        have hv_add_mem : v + v₀ ∈ Rng :=
          Finset.mem_image.mpr ⟨u + u₀, Finset.mem_univ _, by rw [map_add, hu, hu₀]⟩
        have h4 : ({0, v₀, v, v + v₀} : Finset (Fin n → ZMod 2)) ⊆ Rng := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact h0_mem
          · exact hv₀_mem
          · exact hv_mem
          · exact hv_add_mem
        have hne_add0 : v + v₀ ≠ 0 := by
          intro h
          apply hvv0
          have heq := congrArg (fun z => z - v₀) h
          have hsub2 : v + v₀ - v₀ = v := add_sub_cancel_right v v₀
          have hsub0 : (0 : Fin n → ZMod 2) - v₀ = v₀ := by
            funext i
            rcases zmod2_eq_zero_or_one (v₀ i) with h0i | h1i
            · simp [h0i]
            · simp [h1i]
          rw [hsub2, hsub0] at heq
          exact heq
        have hne_add_v0 : v + v₀ ≠ v₀ := fun h => hv0 (add_eq_right.mp h)
        have hne_add_v : v + v₀ ≠ v := fun h => hv₀_ne (add_eq_left.mp h)
        have hcard4 : ({0, v₀, v, v + v₀} : Finset (Fin n → ZMod 2)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm hne_add_v]
          · simp [Ne.symm hvv0, Ne.symm hne_add_v0]
          · simp [Ne.symm hv₀_ne, Ne.symm hv0, Ne.symm hne_add0]
        have hle := Finset.card_le_card h4
        rw [hcard4] at hle
        omega
  have hfin1 : Module.finrank (ZMod 2) (LinearMap.range φ) ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v₀}) :=
    Submodule.finrank_mono hsub_span
  have hfin_sp : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v₀}) = 1 :=
    finrank_span_singleton hv₀_ne
  omega

/-- Every rank-`≥ 2` input `x` fails `singleTrialPDT q` for at least `9 / 64` of `q : TrialQuad n`. -/
theorem singleTrialPDT_reject_prob_of_rank_ge_two {n : ℕ} {x : Assignment (n * n)}
    (hx : rankOneBool n x = false) :
    9 * Fintype.card (TrialQuad n) ≤
      64 * (Finset.univ.filter fun q : TrialQuad n => (singleTrialPDT q).eval x = false).card := by
  classical
  have hrk_gt : 1 < (matToZMod (unflatMat x)).rank := by
    by_contra hle
    push Not at hle
    have ht := (rankOneBool_eq_true_iff_rank x).mpr hle
    rw [hx] at ht
    cases ht
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := matToZMod (unflatMat x)
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := M.mulVecLin
  let Rng : Finset (Fin n → ZMod 2) := Finset.univ.image φ
  let kerSize : ℕ := (Finset.univ.filter fun u : Fin n → ZMod 2 => φ u = 0).card
  have hfib_sum : Fintype.card (Fin n → ZMod 2) = Rng.card * kerSize :=
    zmod2_fiber_product_card φ
  have hRng_ge4 : 4 ≤ Rng.card :=
    zmod2_range_card_ge_four φ hrk_gt
  -- Count pairs `(B₁, B₂)` whose column projections `(v₁, v₂)` are nonzero and distinct.
  let goodB : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    Finset.univ.filter fun p =>
      let v₁ := φ (vecZMod p.1)
      let v₂ := φ (vecZMod p.2)
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ v₁ ≠ v₂
  have hgoodB_card :
      3 * Fintype.card ((Fin n → Bool) × (Fin n → Bool)) ≤ 8 * goodB.card := by
    let goodV : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
      (Rng ×ˢ Rng).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2
    have hgoodV_card : goodV.card = (Rng.card - 1) * (Rng.card - 2) := by
      let RngNz := Rng.erase 0
      have h0_mem : (0 : Fin n → ZMod 2) ∈ Rng :=
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, map_zero φ⟩
      have hRngNz_card : RngNz.card = Rng.card - 1 := Finset.card_erase_of_mem h0_mem
      have hpartV : goodV = RngNz.biUnion fun v₁ =>
          (RngNz.erase v₁).map ⟨fun v₂ => (v₁, v₂), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨v₁, v₂⟩
        simp only [goodV, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map, RngNz, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hv₁, hv₂⟩, h1, h2, h12⟩
          exact ⟨v₁, ⟨h1, hv₁⟩, v₂, ⟨h12.symm, h2, hv₂⟩, rfl⟩
        · rintro ⟨u₁, ⟨hu1, hu1r⟩, u₂, ⟨hu12, hu2, hu2r⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨hu1r, hu2r⟩, hu1, hu2, Ne.symm hu12⟩
      have hdisjV : (RngNz : Set (Fin n → ZMod 2)).PairwiseDisjoint fun v₁ =>
          (RngNz.erase v₁).map ⟨fun v₂ => (v₁, v₂), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        intro u₁ _ u₂ _ hne s hs₁ hs₂ p hp
        rcases Finset.mem_map.mp (hs₁ hp) with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp (hs₂ hp) with ⟨_, _, h2⟩
        exact absurd (Prod.mk.inj h2).1.symm hne
      rw [hpartV, Finset.card_biUnion hdisjV]
      have hsub : ∀ v₁ ∈ RngNz,
          ((RngNz.erase v₁).map
            ⟨fun v₂ => (v₁, v₂), fun _ _ h => (Prod.mk.inj h).2⟩).card = Rng.card - 2 := by
        intro v₁ hv₁
        rw [Finset.card_map, Finset.card_erase_of_mem hv₁, hRngNz_card]
        omega
      rw [Finset.sum_congr rfl hsub, Finset.sum_const, smul_eq_mul, hRngNz_card]
    have hgoodB_eq : goodB.card = goodV.card * (kerSize * kerSize) := by
      have hmap : goodB = goodV.biUnion fun vw =>
          ((Finset.univ.filter fun B₁ : Fin n → Bool => φ (vecZMod B₁) = vw.1) ×ˢ
            (Finset.univ.filter fun B₂ : Fin n → Bool => φ (vecZMod B₂) = vw.2)) := by
        ext ⟨B₁, B₂⟩
        simp only [goodB, goodV, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_product, Rng, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2, h12⟩
          refine ⟨(φ (vecZMod B₁), φ (vecZMod B₂)), ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, h1, h2, h12⟩,
            ⟨rfl, rfl⟩⟩
        · rintro ⟨⟨v₁, v₂⟩, ⟨_, h1, h2, h12⟩, ⟨e1, e2⟩⟩
          rw [e1, e2]; exact ⟨h1, h2, h12⟩
      have hdisjB : (goodV : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))).PairwiseDisjoint
          fun vw =>
            ((Finset.univ.filter fun B₁ : Fin n → Bool => φ (vecZMod B₁) = vw.1) ×ˢ
              (Finset.univ.filter fun B₂ : Fin n → Bool => φ (vecZMod B₂) = vw.2)) := by
        intro vw₁ _ vw₂ _ hne s hs₁ hs₂ ⟨B₁, B₂⟩ hp
        have h1 := Finset.mem_product.mp (hs₁ hp)
        have h2 := Finset.mem_product.mp (hs₂ hp)
        have e1 : vw₁.1 = vw₂.1 :=
          (Finset.mem_filter.mp h1.1).2.symm.trans (Finset.mem_filter.mp h2.1).2
        have e2 : vw₁.2 = vw₂.2 :=
          (Finset.mem_filter.mp h1.2).2.symm.trans (Finset.mem_filter.mp h2.2).2
        exact absurd (Prod.ext e1 e2) hne
      rw [hmap, Finset.card_biUnion hdisjB]
      have hfibB : ∀ vw ∈ goodV,
          ((Finset.univ.filter fun B₁ : Fin n → Bool => φ (vecZMod B₁) = vw.1) ×ˢ
            (Finset.univ.filter fun B₂ : Fin n → Bool => φ (vecZMod B₂) = vw.2)).card =
            kerSize * kerSize := by
        intro ⟨v₁, v₂⟩ hvw
        have hv12 := (Finset.mem_filter.mp hvw).1
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv12
        rw [Finset.card_product]
        have hc1 : (Finset.univ.filter fun B₁ : Fin n → Bool => φ (vecZMod B₁) = v₁).card =
            kerSize := by
          rcases Finset.mem_image.mp hv1 with ⟨u₁, _, rfl⟩
          have hfib := card_fiber_linearMap_eq φ ⟨u₁, rfl⟩
          change (Finset.univ.filter fun B₁ : Fin n → Bool => φ (vecZMod B₁) = φ u₁).card =
            (Finset.univ.filter fun u : Fin n → ZMod 2 => φ u = 0).card
          rw [← hfib]
          refine Finset.card_bij (fun B _ => vecZMod B) ?_ ?_ ?_
          · intro B hB; simpa using hB
          · intro B₁ _ B₂ _ h; exact (PNP.XORCommFourierSparsityCore.vecZModEquiv n).injective h
          · intro u hu
            refine ⟨(PNP.XORCommFourierSparsityCore.vecZModEquiv n).symm u, ?_,
              (PNP.XORCommFourierSparsityCore.vecZModEquiv n).apply_symm_apply u⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            change φ ((PNP.XORCommFourierSparsityCore.vecZModEquiv n)
              ((PNP.XORCommFourierSparsityCore.vecZModEquiv n).symm u)) = φ u₁
            rw [(PNP.XORCommFourierSparsityCore.vecZModEquiv n).apply_symm_apply u]
            exact hu
        have hc2 : (Finset.univ.filter fun B₂ : Fin n → Bool => φ (vecZMod B₂) = v₂).card =
            kerSize := by
          rcases Finset.mem_image.mp hv2 with ⟨u₂, _, rfl⟩
          have hfib := card_fiber_linearMap_eq φ ⟨u₂, rfl⟩
          change (Finset.univ.filter fun B₂ : Fin n → Bool => φ (vecZMod B₂) = φ u₂).card =
            (Finset.univ.filter fun u : Fin n → ZMod 2 => φ u = 0).card
          rw [← hfib]
          refine Finset.card_bij (fun B _ => vecZMod B) ?_ ?_ ?_
          · intro B hB; simpa using hB
          · intro B₁ _ B₂ _ h; exact (PNP.XORCommFourierSparsityCore.vecZModEquiv n).injective h
          · intro u hu
            refine ⟨(PNP.XORCommFourierSparsityCore.vecZModEquiv n).symm u, ?_,
              (PNP.XORCommFourierSparsityCore.vecZModEquiv n).apply_symm_apply u⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            change φ ((PNP.XORCommFourierSparsityCore.vecZModEquiv n)
              ((PNP.XORCommFourierSparsityCore.vecZModEquiv n).symm u)) = φ u₂
            rw [(PNP.XORCommFourierSparsityCore.vecZModEquiv n).apply_symm_apply u]
            exact hu
        rw [hc1, hc2]
      rw [Finset.sum_congr rfl hfibB, Finset.sum_const, smul_eq_mul]
    have hcard_prod : Fintype.card ((Fin n → Bool) × (Fin n → Bool)) =
        (Rng.card * kerSize) ^ 2 := by
      have hc : Fintype.card (Fin n → Bool) = Fintype.card (Fin n → ZMod 2) := by
        simp
      rw [Fintype.card_prod, hc, hfib_sum, sq]
    rw [hcard_prod, hgoodB_eq, hgoodV_card]
    have hineq := three_mul_sq_le_eight_mul_pred hRng_ge4
    nlinarith
  -- For each `(B₁, B₂) ∈ goodB`, the row-projection map onto `(Fin 2 → ZMod 2)` is surjective,
  -- so at least `3/8` of `(A₁, A₂)` pairs yield rank-2 `2 × 2` projections.
  have hgoodA_of_goodB : ∀ p ∈ goodB,
      3 * Fintype.card ((Fin n → Bool) × (Fin n → Bool)) ≤
        8 * (Finset.univ.filter fun a : (Fin n → Bool) × (Fin n → Bool) =>
          (singleTrialPDT (a.1, a.2, p.1, p.2)).eval x = false).card := by
    intro ⟨B₁, B₂⟩ hpB
    have hB_spec := (Finset.mem_filter.mp hpB).2
    dsimp only at hB_spec
    set v₁ := φ (vecZMod B₁)
    set v₂ := φ (vecZMod B₂)
    have hv12 : v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ v₁ ≠ v₂ := hB_spec
    let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
      { toFun := fun a => fun c => if c = 0 then dotProduct a v₁ else dotProduct a v₂
        map_add' := fun a₁ a₂ => by ext c; fin_cases c <;> simp [add_dotProduct]
        map_smul' := fun r a => by ext c; fin_cases c <;> simp [smul_dotProduct] }
    have hψ_surj : LinearMap.range ψ = ⊤ := by
      -- Two distinct nonzero vectors `v₁, v₂` over `ZMod 2` yield basis preimages for `(1, 0)` and `(0, 1)`.
      have hbasis : (∃ a₁₀ : Fin n → ZMod 2, ψ a₁₀ = fun c => if c = 0 then 1 else 0) ∧
          (∃ a₀₁ : Fin n → ZMod 2, ψ a₀₁ = fun c => if c = 0 then 0 else 1) := by
        have hne12 : ∃ k : Fin n, v₁ k ≠ v₂ k := by
          by_contra hall
          push Not at hall
          exact hv12.2.2 (funext hall)
        have hnz1 : ∃ i₀ : Fin n, v₁ i₀ = 1 := by
          by_contra hall
          push Not at hall
          apply hv12.1
          funext i
          rcases zmod2_eq_zero_or_one (v₁ i) with h0 | h1
          · exact h0
          · exact absurd h1 (hall i)
        have hnz2 : ∃ j₀ : Fin n, v₂ j₀ = 1 := by
          by_contra hall
          push Not at hall
          apply hv12.2.1
          funext j
          rcases zmod2_eq_zero_or_one (v₂ j) with h0 | h1
          · exact h0
          · exact absurd h1 (hall j)
        obtain ⟨k, hk⟩ := hne12
        obtain ⟨i₀, hi₀⟩ := hnz1
        obtain ⟨j₀, hj₀⟩ := hnz2
        have heval : ∀ i : Fin n, ψ (Pi.single i 1) = fun c => if c = 0 then v₁ i else v₂ i := by
          intro i
          ext c
          fin_cases c <;> simp [ψ, dotProduct, Pi.single_apply]
        rcases zmod2_eq_zero_or_one (v₁ k) with hk1 | hk1 <;>
          rcases zmod2_eq_zero_or_one (v₂ k) with hk2 | hk2
        · exact absurd (hk1.trans hk2.symm) hk
        · -- `v₁ k = 0, v₂ k = 1`, so `e_k` gives `(0, 1)`.
          have ha01 : ψ (Pi.single k 1) = fun c => if c = 0 then 0 else 1 := by
            rw [heval k]; ext c; fin_cases c <;> simp [hk1, hk2]
          refine ⟨?_, ⟨Pi.single k 1, ha01⟩⟩
          rcases zmod2_eq_zero_or_one (v₂ i₀) with h20 | h21
          · refine ⟨Pi.single i₀ 1, ?_⟩
            rw [heval i₀]; ext c; fin_cases c <;> simp [hi₀, h20]
          · refine ⟨Pi.single i₀ 1 + Pi.single k 1, ?_⟩
            rw [map_add, heval i₀, heval k]
            ext c; fin_cases c <;> simp [hi₀, h21, hk1, hk2]; decide
        · -- `v₁ k = 1, v₂ k = 0`, so `e_k` gives `(1, 0)`.
          have ha10 : ψ (Pi.single k 1) = fun c => if c = 0 then 1 else 0 := by
            rw [heval k]; ext c; fin_cases c <;> simp [hk1, hk2]
          refine ⟨⟨Pi.single k 1, ha10⟩, ?_⟩
          rcases zmod2_eq_zero_or_one (v₁ j₀) with h10 | h11
          · refine ⟨Pi.single j₀ 1, ?_⟩
            rw [heval j₀]; ext c; fin_cases c <;> simp [h10, hj₀]
          · refine ⟨Pi.single j₀ 1 + Pi.single k 1, ?_⟩
            rw [map_add, heval j₀, heval k]
            ext c; fin_cases c <;> simp [h11, hj₀, hk1, hk2]; decide
        · exact absurd (hk1.trans hk2.symm) hk
      obtain ⟨⟨a₁₀, ha₁₀⟩, ⟨a₀₁, ha₀₁⟩⟩ := hbasis
      rw [LinearMap.range_eq_top]
      intro r
      refine ⟨r 0 • a₁₀ + r 1 • a₀₁, ?_⟩
      rw [map_add, map_smul, map_smul, ha₁₀, ha₀₁]
      ext c
      fin_cases c <;> simp
    let kerψ : ℕ := (Finset.univ.filter fun u : Fin n → ZMod 2 => ψ u = 0).card
    have hfib_ψ : Fintype.card (Fin n → ZMod 2) = 4 * kerψ := by
      have hpart : (Finset.univ : Finset (Fin n → ZMod 2)) =
          (Finset.univ : Finset (Fin 2 → ZMod 2)).biUnion
            (fun w => Finset.univ.filter fun u => ψ u = w) := by
        ext u; simp
      have hdisj : ((Finset.univ : Finset (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2)).PairwiseDisjoint
          (fun w => Finset.univ.filter fun u => ψ u = w) := by
        intro w₁ _ w₂ _ hne s hs₁ hs₂ u hu
        exact absurd ((Finset.mem_filter.mp (hs₁ hu)).2.symm.trans
          (Finset.mem_filter.mp (hs₂ hu)).2) hne
      rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
      have hc : ∀ w ∈ (Finset.univ : Finset (Fin 2 → ZMod 2)),
          (Finset.univ.filter fun u => ψ u = w).card = kerψ := by
        intro w _
        exact card_fiber_linearMap_eq ψ (hψ_surj ▸ Submodule.mem_top)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, smul_eq_mul]
      norm_num
    -- Count `(A₁, A₂)` mapping to the 6 rank-2 pairs `(r₁, r₂)` in `(Fin 2 → ZMod 2)^2`.
    let goodR : Finset ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :=
      Finset.univ.filter fun rs =>
        rs.1 0 * rs.2 1 ≠ rs.1 1 * rs.2 0
    have hgoodR_card : goodR.card = 6 := by decide
    let goodA : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
      Finset.univ.filter fun a => (singleTrialPDT (a.1, a.2, B₁, B₂)).eval x = false
    have hsubA : (goodR.biUnion fun rs =>
        ((Finset.univ.filter fun A₁ : Fin n → Bool => ψ (vecZMod A₁) = rs.1) ×ˢ
          (Finset.univ.filter fun A₂ : Fin n → Bool => ψ (vecZMod A₂) = rs.2))) ⊆ goodA := by
      intro ⟨A₁, A₂⟩ ha
      rcases Finset.mem_biUnion.mp ha with ⟨⟨r₁, r₂⟩, hrs, hmem⟩
      have hr_det := (Finset.mem_filter.mp hrs).2
      rcases Finset.mem_product.mp hmem with ⟨hm1, hm2⟩
      have e1 : ψ (vecZMod A₁) = r₁ := (Finset.mem_filter.mp hm1).2
      have e2 : ψ (vecZMod A₂) = r₂ := (Finset.mem_filter.mp hm2).2
      simp only [goodA, Finset.mem_filter, Finset.mem_univ, true_and, singleTrialPDT_eval,
        decide_eq_false_iff_not, isRankOneBoolMat_two_iff]
      have hm_entry : ∀ r c : Fin 2,
          (if projTwoByTwo (A₁, A₂, B₁, B₂) x r c then (1 : ZMod 2) else 0) =
            (if r = 0 then r₁ c else r₂ c) := by
        intro r c
        have hdot_v : ∀ A B : Fin n → Bool,
            (if f2Dot (rectQueryVec A B) x then (1 : ZMod 2) else 0) =
              dotProduct (vecZMod A) (φ (vecZMod B)) := by
          intro A B
          rw [f2Dot_rectQueryVec]
          dsimp only [φ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, vecZMod]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases A i <;> cases B j <;> simp [M]
        fin_cases r <;> fin_cases c
        · rw [← e1]; exact hdot_v A₁ B₁
        · rw [← e1]; exact hdot_v A₁ B₂
        · rw [← e2]; exact hdot_v A₂ B₁
        · rw [← e2]; exact hdot_v A₂ B₂
      intro hbool
      apply hr_det
      have hz := congrArg (fun b : Bool => if b then (1 : ZMod 2) else 0) hbool
      have hmul : ∀ u v : Bool,
          (if (u && v) then (1 : ZMod 2) else 0) =
            (if u then (1 : ZMod 2) else 0) * (if v then (1 : ZMod 2) else 0) := by
        intro u v; cases u <;> cases v <;> decide
      rw [hmul, hmul, hm_entry 0 0, hm_entry 1 1, hm_entry 0 1, hm_entry 1 0] at hz
      simpa using hz
    have hdisjA : (goodR : Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).PairwiseDisjoint
        fun rs =>
          ((Finset.univ.filter fun A₁ : Fin n → Bool => ψ (vecZMod A₁) = rs.1) ×ˢ
            (Finset.univ.filter fun A₂ : Fin n → Bool => ψ (vecZMod A₂) = rs.2)) := by
      intro rs₁ _ rs₂ _ hne s hs₁ hs₂ ⟨A₁, A₂⟩ hp
      have h1 := Finset.mem_product.mp (hs₁ hp)
      have h2 := Finset.mem_product.mp (hs₂ hp)
      exact absurd (Prod.ext
        ((Finset.mem_filter.mp h1.1).2.symm.trans (Finset.mem_filter.mp h2.1).2)
        ((Finset.mem_filter.mp h1.2).2.symm.trans (Finset.mem_filter.mp h2.2).2)) hne
    have hcard_le := Finset.card_le_card hsubA
    rw [Finset.card_biUnion hdisjA] at hcard_le
    have hfib_size : ∀ rs ∈ goodR,
        ((Finset.univ.filter fun A₁ : Fin n → Bool => ψ (vecZMod A₁) = rs.1) ×ˢ
          (Finset.univ.filter fun A₂ : Fin n → Bool => ψ (vecZMod A₂) = rs.2)).card =
          kerψ * kerψ := by
      intro ⟨r₁, r₂⟩ _
      rw [Finset.card_product]
      have hf : ∀ r : Fin 2 → ZMod 2,
          (Finset.univ.filter fun A : Fin n → Bool => ψ (vecZMod A) = r).card = kerψ := by
        intro r
        change (Finset.univ.filter fun A : Fin n → Bool => ψ (vecZMod A) = r).card =
          (Finset.univ.filter fun u : Fin n → ZMod 2 => ψ u = 0).card
        rw [← card_fiber_linearMap_eq ψ (hψ_surj ▸ Submodule.mem_top)]
        refine Finset.card_bij (fun A _ => vecZMod A) ?_ ?_ ?_
        · intro A hA; simpa using hA
        · intro A₁ _ A₂ _ h; exact (PNP.XORCommFourierSparsityCore.vecZModEquiv n).injective h
        · intro u hu
          refine ⟨(PNP.XORCommFourierSparsityCore.vecZModEquiv n).symm u, ?_,
            (PNP.XORCommFourierSparsityCore.vecZModEquiv n).apply_symm_apply u⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          change ψ ((PNP.XORCommFourierSparsityCore.vecZModEquiv n)
            ((PNP.XORCommFourierSparsityCore.vecZModEquiv n).symm u)) = r
          rw [(PNP.XORCommFourierSparsityCore.vecZModEquiv n).apply_symm_apply u]
          exact hu
      rw [hf r₁, hf r₂]
    rw [Finset.sum_congr rfl hfib_size, Finset.sum_const, smul_eq_mul, hgoodR_card] at hcard_le
    have hcardA_prod : Fintype.card ((Fin n → Bool) × (Fin n → Bool)) = (4 * kerψ) ^ 2 := by
      have hc : Fintype.card (Fin n → Bool) = Fintype.card (Fin n → ZMod 2) := by simp
      rw [Fintype.card_prod, hc, hfib_ψ, sq]
    rw [hcardA_prod]
    nlinarith
  -- Combine `hgoodB_card` and `hgoodA_of_goodB` over `TrialQuad n`.
  let badQ : Finset (TrialQuad n) :=
    Finset.univ.filter fun q => (singleTrialPDT q).eval x = false
  have hbadQ_eq : badQ.card =
      ∑ p : (Fin n → Bool) × (Fin n → Bool),
        (Finset.univ.filter fun a : (Fin n → Bool) × (Fin n → Bool) =>
          (singleTrialPDT (a.1, a.2, p.1, p.2)).eval x = false).card := by
    have hbij : badQ.card =
        (Finset.univ.filter fun pa : ((Fin n → Bool) × (Fin n → Bool)) ×
            ((Fin n → Bool) × (Fin n → Bool)) =>
          (singleTrialPDT (pa.2.1, pa.2.2, pa.1.1, pa.1.2)).eval x = false).card := by
      refine Finset.card_bij (fun q _ => ((q.2.2.1, q.2.2.2), (q.1, q.2.1))) ?_ ?_ ?_
      · intro ⟨a1, a2, b1, b2⟩ hq
        simpa [badQ] using hq
      · intro ⟨a1, a2, b1, b2⟩ _ ⟨a1', a2', b1', b2'⟩ _ heq
        rcases Prod.mk.inj heq with ⟨hb, ha⟩
        rcases Prod.mk.inj hb with ⟨rfl, rfl⟩
        rcases Prod.mk.inj ha with ⟨rfl, rfl⟩
        rfl
      · intro ⟨⟨b1, b2⟩, ⟨a1, a2⟩⟩ hp
        exact ⟨(a1, a2, b1, b2), by simpa [badQ] using hp, rfl⟩
    rw [hbij]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
  have hsum_ge :
      3 * Fintype.card ((Fin n → Bool) × (Fin n → Bool)) * goodB.card ≤ 8 * badQ.card := by
    rw [hbadQ_eq]
    have hsub_sum : ∑ p ∈ goodB,
        3 * Fintype.card ((Fin n → Bool) × (Fin n → Bool)) ≤
        ∑ p ∈ goodB,
          8 * (Finset.univ.filter fun a : (Fin n → Bool) × (Fin n → Bool) =>
            (singleTrialPDT (a.1, a.2, p.1, p.2)).eval x = false).card :=
      Finset.sum_le_sum fun p hp => hgoodA_of_goodB p hp
    rw [Finset.sum_const, smul_eq_mul, mul_comm goodB.card _] at hsub_sum
    have hle_all : ∑ p ∈ goodB,
        8 * (Finset.univ.filter fun a : (Fin n → Bool) × (Fin n → Bool) =>
          (singleTrialPDT (a.1, a.2, p.1, p.2)).eval x = false).card ≤
        8 * ∑ p : (Fin n → Bool) × (Fin n → Bool),
          (Finset.univ.filter fun a : (Fin n → Bool) × (Fin n → Bool) =>
            (singleTrialPDT (a.1, a.2, p.1, p.2)).eval x = false).card := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left 8 (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    exact hsub_sum.trans hle_all
  have hcard_tq : Fintype.card (TrialQuad n) =
      Fintype.card ((Fin n → Bool) × (Fin n → Bool)) *
        Fintype.card ((Fin n → Bool) × (Fin n → Bool)) := by
    simp [TrialQuad, Fintype.card_prod]
    ring
  rw [hcard_tq]
  nlinarith

/-- Randomized parity decision tree complexity bound with explicit error parameter `eps` (`≥ 0`):
a uniform distribution over `R > 0` parity decision trees of depth `≤ d` with two-sided error
rate at most `eps`. -/
def HasRandPDTCostEps {m : ℕ} (f : Assignment m → Bool) (d : ℕ) (eps : ℝ) : Prop :=
  ∃ (R : ℕ) (_hR : 0 < R) (trees : Fin R → ParityDT m Bool),
    (∀ r, (trees r).depth ≤ d) ∧
    ∀ x : Assignment m,
      (countFin (fun r => (trees r).eval x != f x) : ℝ) ≤ eps * (R : ℝ)

/-- **Theorem 6 (Explicit `(55 / 64) ^ 8` Error Randomized PDT and CoRP Cost):**
`rankOneBool n` has a one-sided-error randomized parity decision tree of depth `≤ 32`
(each tree having `≤ 2 ^ 32` leaves) with acceptance probability `1` on `1`-inputs and false
acceptance probability at most `(55 / 64) ^ 8 < 3 / 10 < 1 / 3` on `0`-inputs. -/
theorem rankOneBool_hasCoRPPDT_32_eps (n : ℕ) :
    ∃ (R : ℕ) (_hR : 0 < R) (trees : Fin R → ParityDT (n * n) Bool),
      (∀ r, (trees r).depth ≤ 32) ∧
      (∀ x, rankOneBool n x = true → ∀ r, (trees r).eval x = true) ∧
      (∀ x, rankOneBool n x = false →
        64 ^ 8 * countFin (fun r => (trees r).eval x) ≤ 55 ^ 8 * R) := by
  classical
  let e : Fin (Fintype.card (Fin 8 → TrialQuad n)) ≃ (Fin 8 → TrialQuad n) :=
    (Fintype.equivFin (Fin 8 → TrialQuad n)).symm
  let R : ℕ := Fintype.card (Fin 8 → TrialQuad n)
  have hR : 0 < R := Fintype.card_pos
  refine ⟨R, hR, fun r => repeatAllPDT 8 (e r), ?_, ?_, ?_⟩
  · intro r
    exact (repeatAllPDT_depth 8 (e r)).trans (by norm_num)
  · intro x hx r
    rw [repeatAllPDT_eval, decide_eq_true_eq]
    intro i
    exact singleTrialPDT_true_of_rankOne (e r i) hx
  · intro x hx
    have hprob := singleTrialPDT_reject_prob_of_rank_ge_two hx
    let good1 : Finset (TrialQuad n) :=
      Finset.univ.filter fun q => (singleTrialPDT q).eval x = true
    let bad1 : Finset (TrialQuad n) :=
      Finset.univ.filter fun q => (singleTrialPDT q).eval x = false
    have hsum1 : good1.card + bad1.card = Fintype.card (TrialQuad n) := by
      have hdisj : Disjoint good1 bad1 := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have e1 := (Finset.mem_filter.mp hq1).2
        have e2 := (Finset.mem_filter.mp hq2).2
        rw [e1] at e2; cases e2
      have hunion : good1 ∪ bad1 = Finset.univ := by
        ext q
        simp only [good1, bad1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases (singleTrialPDT q).eval x <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hprob' : 9 * Fintype.card (TrialQuad n) ≤ 64 * bad1.card := by
      convert hprob
    have hgood1_le : 64 * good1.card ≤ 55 * Fintype.card (TrialQuad n) := by omega
    have hcnt_eq : countFin (fun r => (repeatAllPDT 8 (e r)).eval x) = good1.card ^ 8 := by
      dsimp only [countFin]
      have hbij : (Finset.univ.filter fun r : Fin R => (repeatAllPDT 8 (e r)).eval x = true).card =
          (Finset.univ.filter fun qs : Fin 8 → TrialQuad n => ∀ i : Fin 8, qs i ∈ good1).card := by
        refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, repeatAllPDT_eval,
            decide_eq_true_eq] at hr ⊢
          intro i
          simp [good1, hr i]
        · intro r₁ _ r₂ _ heq
          exact e.injective heq
        · intro qs hqs
          refine ⟨e.symm qs, ?_, e.apply_symm_apply qs⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, repeatAllPDT_eval,
            decide_eq_true_eq] at hqs ⊢
          rw [e.apply_symm_apply qs]
          intro i
          exact (Finset.mem_filter.mp (hqs i)).2
      rw [hbij]
      have hfun_card : (Finset.univ.filter fun qs : Fin 8 → TrialQuad n =>
            ∀ i : Fin 8, qs i ∈ good1).card = Fintype.card (Fin 8 → {q : TrialQuad n // q ∈ good1}) := by
        refine Finset.card_bij
          (fun qs hqs i => ⟨qs i, (Finset.mem_filter.mp hqs).2 i⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro qs₁ _ qs₂ _ heq
          funext i
          exact congrArg Subtype.val (congrFun heq i)
        · intro f _
          refine ⟨fun i => (f i).1, ?_, by funext i; rfl⟩
          simp
      rw [hfun_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hR_eq : R = Fintype.card (TrialQuad n) ^ 8 := by
      dsimp only [R]; rw [Fintype.card_fun, Fintype.card_fin]
    rw [hcnt_eq, hR_eq, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hgood1_le 8

/-- **Theorem 6 (Approximate Spectral Norm Bound Witness):**
`rankOneBool n` satisfies `HasRandPDTCostEps (rankOneBool n) 32 ((55 : ℝ) ^ 8 / 64 ^ 8)`. -/
theorem rankOneBool_hasRandPDTCost_eps (n : ℕ) :
    HasRandPDTCostEps (rankOneBool n) 32 ((55 : ℝ) ^ 8 / 64 ^ 8) := by
  obtain ⟨R, hR, trees, hdep, h1, h0⟩ := rankOneBool_hasCoRPPDT_32_eps n
  refine ⟨R, hR, trees, hdep, fun x => ?_⟩
  cases hx : rankOneBool n x
  · have hbad : countFin (fun r => (trees r).eval x != false) = countFin (fun r => (trees r).eval x) := by
      dsimp only [countFin]
      congr 1
      ext r
      cases (trees r).eval x <;> simp
    rw [hbad]
    have hnat := h0 x hx
    have hreal : (64 : ℝ) ^ 8 * (countFin (fun r => (trees r).eval x) : ℝ) ≤ (55 : ℝ) ^ 8 * (R : ℝ) := by
      exact_mod_cast hnat
    have hpos : (0 : ℝ) < 64 ^ 8 := by norm_num
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  · have hzero : countFin (fun r => (trees r).eval x != true) = 0 := by
      dsimp only [countFin]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      simp [h1 x hx r]
    rw [hzero]
    simp only [Nat.cast_zero]
    positivity

/-- **Theorem 6 (One-Sided Public-Coin `coRP` Cost `≤ 64`):**
`HasCoRPCost (rankOneComm n) 64` for every `n : ℕ`. -/
theorem hasCoRPCost_rankOne_le_64 (n : ℕ) : HasCoRPCost (rankOneComm n) 64 := by
  obtain ⟨R, hR, trees, hdep, h1, h0⟩ := rankOneBool_hasCoRPPDT_32_eps n
  refine ⟨{
    R := R
    hR := hR
    prot := fun r => (trees r).toDetCommProtocol
    cost := 64
    cost_le := fun r =>
      (ParityDT.toDetCommProtocol_ccCost_le (trees r)).trans (by have := hdep r; omega)
  }, le_rfl, ?_, ?_⟩
  · intro x y hxy r
    rw [ParityDT.toDetCommProtocol_eval]
    exact h1 (vecXor x y) hxy r
  · intro x y hxy
    have hev : ∀ r, (trees r).toDetCommProtocol.eval x y = (trees r).eval (vecXor x y) :=
      fun r => ParityDT.toDetCommProtocol_eval (trees r) x y
    simp_rw [hev]
    have hnat := h0 (vecXor x y) hxy
    have h3 : 3 * 55 ^ 8 ≤ 64 ^ 8 := by decide
    have h1' : 3 * 64 ^ 8 * countFin (fun r => (trees r).eval (vecXor x y)) ≤
        3 * (55 ^ 8 * R) := by omega
    have h2' : 3 * (55 ^ 8 * R) ≤ 64 ^ 8 * R := by
      calc 3 * (55 ^ 8 * R) = (3 * 55 ^ 8) * R := by ring
        _ ≤ 64 ^ 8 * R := Nat.mul_le_mul_right R h3
    have hcomb : 64 ^ 8 * (3 * countFin (fun r => (trees r).eval (vecXor x y))) ≤
        64 ^ 8 * R := by linarith
    exact Nat.le_of_mul_le_mul_left hcomb (by decide)

/-- **Theorem 6 (Two-Sided `BPP` Cost `≤ 64`):**
`HasBPPCost (rankOneComm n) 64` for every `n : ℕ`. -/
theorem hasBPPCost_rankOne_le_64 (n : ℕ) : HasBPPCost (rankOneComm n) 64 :=
  hasCoRP_to_hasBPP (hasCoRPCost_rankOne_le_64 n)

/-- **Theorem 6 (Explicit `(55 / 64)^8` Error `PubRandProtocol`):**
There exists a public-coin protocol for `rankOneComm n` of cost `≤ 64` whose two-sided error
probability on every input `(x, y)` is at most `(55 / 64) ^ 8 < 3 / 10 < 1 / 3`. -/
theorem hasBPPCost_rankOne_eps (n : ℕ) :
    ∃ π : PubRandProtocol (Assignment (n * n)) (Assignment (n * n)) Bool,
      π.cost ≤ 64 ∧
      ∀ x y, (countFin (fun r => (π.prot r).eval x y != rankOneComm n x y) : ℝ) ≤
        ((55 : ℝ) ^ 8 / 64 ^ 8) * (π.R : ℝ) := by
  obtain ⟨R, hR, trees, hdep, h1, h0⟩ := rankOneBool_hasCoRPPDT_32_eps n
  refine ⟨{
    R := R
    hR := hR
    prot := fun r => (trees r).toDetCommProtocol
    cost := 64
    cost_le := fun r =>
      (ParityDT.toDetCommProtocol_ccCost_le (trees r)).trans (by have := hdep r; omega)
  }, le_rfl, fun x y => ?_⟩
  have hev : ∀ r, (trees r).toDetCommProtocol.eval x y = (trees r).eval (vecXor x y) :=
    fun r => ParityDT.toDetCommProtocol_eval (trees r) x y
  simp_rw [hev]
  change (countFin (fun r => (trees r).eval (vecXor x y) != rankOneBool n (vecXor x y)) : ℝ) ≤ _
  cases hxy : rankOneBool n (vecXor x y)
  · have hbad : countFin (fun r => (trees r).eval (vecXor x y) != false) =
        countFin (fun r => (trees r).eval (vecXor x y)) := by
      dsimp only [countFin]; congr 1; ext r; cases (trees r).eval (vecXor x y) <;> simp
    rw [hbad]
    have hreal : (64 : ℝ) ^ 8 * (countFin (fun r => (trees r).eval (vecXor x y)) : ℝ) ≤
        (55 : ℝ) ^ 8 * (R : ℝ) := by exact_mod_cast h0 (vecXor x y) hxy
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 64 ^ 8)]
    linarith
  · have hzero : countFin (fun r => (trees r).eval (vecXor x y) != true) = 0 := by
      dsimp only [countFin]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      simp [h1 (vecXor x y) hxy r]
    rw [hzero]
    simp only [Nat.cast_zero]
    positivity

/-! ## Section 4: `Proposition 7` (`D^{Eq} ≤ 2n`), `NDEq`, & Communication Complexity Classes -/

/-- Row `i` of `unflatMat x`. -/
private def rowOf {n : ℕ} (x : Assignment (n * n)) (i : Fin n) : Fin n → Bool :=
  fun j => unflatMat x i j

/-- XOR of row `j` and row `i₀` of `unflatMat x`. -/
private def rowXorOf {n : ℕ} (x : Assignment (n * n)) (j i₀ : Fin n) : Fin n → Bool :=
  fun c => xor (unflatMat x j c) (unflatMat x i₀ c)

/-- Phase 2 of `Proposition 7`: given first nonzero difference row `i₀`, verify every
subsequent row `j ≥ k` of `A ⊕ B` is either zero or equal to row `i₀` of `A ⊕ B`. -/
private def eqCheckRowsFrom (n : ℕ) (i₀ : Fin n) :
    (rem : ℕ) → DetEqProtocol (Assignment (n * n)) (Assignment (n * n))
  | 0 => .leaf true
  | rem + 1 =>
      if hlt : n - (rem + 1) < n then
        let j : Fin n := ⟨n - (rem + 1), hlt⟩
        .eqNode (fun x => rowOf x j) (fun y => rowOf y j)
          (.eqNode (fun x => rowXorOf x j i₀) (fun y => rowXorOf y j i₀)
            (.leaf false)
            (eqCheckRowsFrom n i₀ rem))
          (eqCheckRowsFrom n i₀ rem)
      else
        .leaf true

/-- Phase 1 of `Proposition 7`: scan rows `0 .. n - 1` of `A ⊕ B` to locate the first
nonzero row `i₀`, then transition to `eqCheckRowsFrom`. -/
private def eqFindFirstDiffRow (n : ℕ) :
    (rem : ℕ) → DetEqProtocol (Assignment (n * n)) (Assignment (n * n))
  | 0 => .leaf true
  | rem + 1 =>
      if hlt : n - (rem + 1) < n then
        let i : Fin n := ⟨n - (rem + 1), hlt⟩
        .eqNode (fun x => rowOf x i) (fun y => rowOf y i)
          (eqCheckRowsFrom n i rem)
          (eqFindFirstDiffRow n rem)
      else
        .leaf true

private theorem eqCheckRowsFrom_depth (n : ℕ) (i₀ : Fin n) :
    ∀ rem : ℕ, (eqCheckRowsFrom n i₀ rem).depth ≤ 2 * rem
  | 0 => by simp [eqCheckRowsFrom, DetEqProtocol.depth]
  | rem + 1 => by
      dsimp only [eqCheckRowsFrom]
      split
      · have ih := eqCheckRowsFrom_depth n i₀ rem
        simp only [DetEqProtocol.depth]
        omega
      · simp [DetEqProtocol.depth]

private theorem eqFindFirstDiffRow_depth (n : ℕ) :
    ∀ rem : ℕ, (eqFindFirstDiffRow n rem).depth ≤ 2 * rem
  | 0 => by simp [eqFindFirstDiffRow, DetEqProtocol.depth]
  | rem + 1 => by
      dsimp only [eqFindFirstDiffRow]
      split
      · have ih1 := eqCheckRowsFrom_depth n ⟨n - (rem + 1), by assumption⟩ rem
        have ih2 := eqFindFirstDiffRow_depth n rem
        simp only [DetEqProtocol.depth]
        omega
      · simp [DetEqProtocol.depth]

private theorem rowOf_eq_iff {n : ℕ} (x y : Assignment (n * n)) (j : Fin n) :
    rowOf x j = rowOf y j ↔ ∀ c : Fin n, unflatMat (vecXor x y) j c = false := by
  constructor
  · intro h c
    have hc := congrFun h c
    simp only [rowOf] at hc
    simp [unflatMat_vecXor, hc]
  · intro h
    funext c
    have hc := h c
    simp only [unflatMat_vecXor] at hc
    cases hx : unflatMat x j c <;> cases hy : unflatMat y j c <;> simp_all [rowOf]

private theorem rowXorOf_eq_iff {n : ℕ} (x y : Assignment (n * n)) (j i₀ : Fin n) :
    rowXorOf x j i₀ = rowXorOf y j i₀ ↔
      ∀ c : Fin n, unflatMat (vecXor x y) j c = unflatMat (vecXor x y) i₀ c := by
  constructor
  · intro h c
    have hc := congrFun h c
    simp only [rowXorOf] at hc
    simp only [unflatMat_vecXor]
    cases hxj : unflatMat x j c <;> cases hyj : unflatMat y j c <;>
      cases hxi : unflatMat x i₀ c <;> cases hyi : unflatMat y i₀ c <;> simp_all
  · intro h
    funext c
    have hc := h c
    simp only [unflatMat_vecXor] at hc
    simp only [rowXorOf]
    cases hxj : unflatMat x j c <;> cases hyj : unflatMat y j c <;>
      cases hxi : unflatMat x i₀ c <;> cases hyi : unflatMat y i₀ c <;> simp_all

private theorem eqCheckRowsFrom_eval {n : ℕ} (i₀ : Fin n) (rem : ℕ) (hrem : rem ≤ n)
    (x y : Assignment (n * n)) :
    (eqCheckRowsFrom n i₀ rem).eval x y = true ↔
      ∀ j : Fin n, n - rem ≤ j.val →
        (∀ c, unflatMat (vecXor x y) j c = false) ∨
        (∀ c, unflatMat (vecXor x y) j c = unflatMat (vecXor x y) i₀ c) := by
  induction rem with
  | zero =>
      simp only [eqCheckRowsFrom, DetEqProtocol.eval, Nat.sub_zero, true_iff]
      intro j hj
      omega
  | succ rem ih =>
      have hlt : n - (rem + 1) < n := by omega
      dsimp only [eqCheckRowsFrom]
      split
      · next hlt' =>
        dsimp only [DetEqProtocol.eval]
        set j₀ : Fin n := ⟨n - (rem + 1), hlt'⟩
        by_cases heq : rowOf x j₀ = rowOf y j₀
        · simp only [heq, ↓reduceIte, ih (by omega)]
          have hj₀ := (rowOf_eq_iff x y j₀).mp heq
          constructor
          · intro h j hj
            by_cases hjeq : j.val = n - (rem + 1)
            · have : j = j₀ := Fin.ext hjeq
              subst this; exact Or.inl hj₀
            · exact h j (by omega)
          · intro h j hj
            exact h j (by omega)
        · simp only [heq, ↓reduceIte]
          have hj₀_ne := mt (rowOf_eq_iff x y j₀).mpr heq
          by_cases hxeq : rowXorOf x j₀ i₀ = rowXorOf y j₀ i₀
          · simp only [hxeq, ↓reduceIte, ih (by omega)]
            have hj₀ := (rowXorOf_eq_iff x y j₀ i₀).mp hxeq
            constructor
            · intro h j hj
              by_cases hjeq : j.val = n - (rem + 1)
              · have : j = j₀ := Fin.ext hjeq
                subst this; exact Or.inr hj₀
              · exact h j (by omega)
            · intro h j hj
              exact h j (by omega)
          · simp only [hxeq, ↓reduceIte]
            have hj₀_xne := mt (rowXorOf_eq_iff x y j₀ i₀).mpr hxeq
            simp only [Bool.false_eq_true, false_iff]
            intro hall
            rcases hall j₀ (by dsimp [j₀]; omega) with h0 | h1
            · exact hj₀_ne h0
            · exact hj₀_xne h1
      · next hge => exact absurd hlt hge

private theorem eqFindFirstDiffRow_eval (n : ℕ) (rem : ℕ) (hrem : rem ≤ n)
    (x y : Assignment (n * n))
    (hprev : ∀ i : Fin n, i.val < n - rem → ∀ c, unflatMat (vecXor x y) i c = false) :
    (eqFindFirstDiffRow n rem).eval x y = true ↔ rankOneComm n x y = true := by
  induction rem with
  | zero =>
      simp only [eqFindFirstDiffRow, DetEqProtocol.eval, true_iff]
      dsimp only [rankOneComm, xorLift]
      rw [rankOneBool_eq_true_iff]
      refine ⟨fun _ => false, fun _ => false, fun i c => ?_⟩
      simp [hprev i i.isLt c]
  | succ rem ih =>
      have hlt : n - (rem + 1) < n := by omega
      dsimp only [eqFindFirstDiffRow]
      split
      · next hlt' =>
        dsimp only [DetEqProtocol.eval]
        set i₀ : Fin n := ⟨n - (rem + 1), hlt'⟩
        by_cases heq : rowOf x i₀ = rowOf y i₀
        · simp only [heq, ↓reduceIte]
          apply ih (by omega)
          intro i hi c
          by_cases hieq : i.val = n - (rem + 1)
          · have : i = i₀ := Fin.ext hieq
            subst this; exact (rowOf_eq_iff x y i₀).mp heq c
          · exact hprev i (by omega) c
        · simp only [heq, ↓reduceIte, eqCheckRowsFrom_eval i₀ rem (by omega)]
          have hi₀_nz : ∃ c, unflatMat (vecXor x y) i₀ c = true := by
            by_contra hnone
            push Not at hnone
            apply heq
            exact (rowOf_eq_iff x y i₀).mpr fun c => Bool.eq_false_iff.mpr (hnone c)
          dsimp only [rankOneComm, xorLift]
          rw [rankOneBool_eq_true_iff, isRankOneBoolMat_iff_rows_eq]
          constructor
          · intro hchk i j hi hj c
            have hrow_i : ∀ c, unflatMat (vecXor x y) i c = unflatMat (vecXor x y) i₀ c := by
              by_cases hi_lt : i.val < n - (rem + 1)
              · obtain ⟨c1, hc1⟩ := hi
                have := hprev i hi_lt c1
                rw [this] at hc1; cases hc1
              · by_cases hi_eq : i.val = n - (rem + 1)
                · have hie : i = i₀ := Fin.ext hi_eq
                  rw [hie]; intro _; rfl
                · rcases hchk i (by omega) with h0 | h1
                  · obtain ⟨c1, hc1⟩ := hi; rw [h0 c1] at hc1; cases hc1
                  · exact h1
            have hrow_j : ∀ c, unflatMat (vecXor x y) j c = unflatMat (vecXor x y) i₀ c := by
              by_cases hj_lt : j.val < n - (rem + 1)
              · obtain ⟨c1, hc1⟩ := hj
                have := hprev j hj_lt c1
                rw [this] at hc1; cases hc1
              · by_cases hj_eq : j.val = n - (rem + 1)
                · have hje : j = i₀ := Fin.ext hj_eq
                  rw [hje]; intro _; rfl
                · rcases hchk j (by omega) with h0 | h1
                  · obtain ⟨c1, hc1⟩ := hj; rw [h0 c1] at hc1; cases hc1
                  · exact h1
            rw [hrow_i c, hrow_j c]
          · intro hrows j hj
            by_cases hj_nz : ∃ c, unflatMat (vecXor x y) j c = true
            · exact Or.inr (hrows j i₀ hj_nz hi₀_nz)
            · push Not at hj_nz
              exact Or.inl fun c => Bool.eq_false_iff.mpr (hj_nz c)
      · next hge => exact absurd hlt hge

/-- **Proposition 7 (`D^{Eq}(RankOne_n) ≤ 2n`):**
For every `n : ℕ`, `rankOneComm n` admits a deterministic Equality-oracle protocol of depth
at most `2 * n`. -/
theorem hasDeqCost_rankOne_le_two_n (n : ℕ) : HasDeqCost (rankOneComm n) (2 * n) := by
  refine ⟨eqFindFirstDiffRow n n, eqFindFirstDiffRow_depth n n, fun x y => ?_⟩
  have hiff := eqFindFirstDiffRow_eval n n le_rfl x y (fun i hi => by omega)
  cases hev : (eqFindFirstDiffRow n n).eval x y <;> cases hfn : rankOneComm n x y
  · rfl
  · exact absurd (hiff.mpr hfn) (by simp [hev])
  · exact absurd (hiff.mp hev) (by simp [hfn])
  · rfl

/-- Nondeterministic Equality-oracle protocol cost `HasNDeqCost f m d`: there exist `2^m`
deterministic Equality-oracle trees of depth `≤ d` covering `f⁻¹(true)`. -/
def HasNDeqCost {X Y : Type} (f : X → Y → Bool) (m d : ℕ) : Prop :=
  ∃ prots : Fin (2 ^ m) → DetEqProtocol X Y,
    (∀ i, (prots i).depth ≤ d) ∧
    (∀ x y, f x y = true ↔ ∃ i : Fin (2 ^ m), (prots i).eval x y = true)

/-- Total nondeterministic Equality-oracle cost `NDEq(f) ≤ t`: there exist `m + d ≤ t` with
`HasNDeqCost f m d`. -/
def HasNDeqTotalCost {X Y : Type} (f : X → Y → Bool) (t : ℕ) : Prop :=
  ∃ m d : ℕ, m + d ≤ t ∧ HasNDeqCost f m d

/-- Every `HasUPeqCost f m d` bound implies `HasNDeqCost f m d`. -/
theorem hasUPeqCost_to_hasNDeqCost {X Y : Type} {f : X → Y → Bool} {m d : ℕ}
    (h : HasUPeqCost f m d) : HasNDeqCost f m d :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩

/-- Every deterministic `HasDeqCost f d` bound implies `HasNDeqCost f 0 d` and
`HasNDeqTotalCost f d`. -/
theorem hasDeqCost_to_hasNDeqCost {X Y : Type} {f : X → Y → Bool} {d : ℕ}
    (h : HasDeqCost f d) : HasNDeqCost f 0 d :=
  hasUPeqCost_to_hasNDeqCost (hasDeqCost_to_hasUPeqCost h)

/-- Constant-cost randomized communication class `BPP₀^{cc}`: `R_{1/3}(F_n) ≤ O(1)`. -/
def InBPP0cc (F : CommFamily) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, HasBPPCost (F.fn n) c

/-- Constant-cost one-sided randomized communication class `coRP₀^{cc}`: `R^{10}(F_n) ≤ O(1)`. -/
def InCoRP0cc (F : CommFamily) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, HasCoRPCost (F.fn n) c

/-- Efficient deterministic Equality-oracle class `P^{Eq}` (`D^{Eq}(F_n) ≤ polylog(inputBits n)`). -/
def InPEqcc (F : CommFamily) : Prop :=
  ∃ cost : ℕ → ℕ, PolylogCost F.inputBits cost ∧ ∀ n : ℕ, HasDeqCost (F.fn n) (cost n)

/-- Efficient nondeterministic Equality-oracle class `NP^{Eq}`
(`NDEq(F_n) ≤ polylog(inputBits n)`). -/
def InNPEqcc (F : CommFamily) : Prop :=
  ∃ cost : ℕ → ℕ, PolylogCost F.inputBits cost ∧ ∀ n : ℕ, HasNDeqTotalCost (F.fn n) (cost n)

/-- `InCoRP0cc F` implies `InBPP0cc F`. -/
theorem inCoRP0cc_to_inBPP0cc {F : CommFamily} (h : InCoRP0cc F) : InBPP0cc F :=
  let ⟨c, hc⟩ := h
  ⟨c, fun n => hasCoRP_to_hasBPP (hc n)⟩

/-- `InBPP0cc F` implies `InBPPcc F`. -/
theorem inBPP0cc_to_inBPPcc {F : CommFamily} (h : InBPP0cc F) : InBPPcc F :=
  let ⟨c, hc⟩ := h
  ⟨fun _ => c, polylogCost_const F.inputBits c, hc⟩

/-- `InCoRP0cc F` implies `InCoRPcc F`. -/
theorem inCoRP0cc_to_inCoRPcc {F : CommFamily} (h : InCoRP0cc F) : InCoRPcc F :=
  let ⟨c, hc⟩ := h
  ⟨fun _ => c, polylogCost_const F.inputBits c, hc⟩

/-- `InPEqcc F` implies `InNPEqcc F`. -/
theorem inPEqcc_to_inNPEqcc {F : CommFamily} (h : InPEqcc F) : InNPEqcc F := by
  obtain ⟨cost, hpoly, hd⟩ := h
  exact ⟨cost, hpoly, fun n => ⟨0, cost n, le_of_eq (Nat.zero_add _), hasDeqCost_to_hasNDeqCost (hd n)⟩⟩

/-- Canonical communication family for `RankOne_n` on `n^2`-bit inputs (`n ∈ ℕ`). -/
noncomputable def rankOneFamily : CommFamily where
  X n := Assignment (n * n)
  Y n := Assignment (n * n)
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n * n
  cardX_le n := by simp [Assignment]
  cardY_le n := by simp [Assignment]
  fn n := rankOneComm n

/-- `rankOneFamily ∈ InCoRP0cc` (constant `64`-bit cost). -/
theorem rankOneFamily_in_coRP0cc : InCoRP0cc rankOneFamily :=
  ⟨64, hasCoRPCost_rankOne_le_64⟩

/-- `rankOneFamily ∈ InBPP0cc` (constant `64`-bit cost). -/
theorem rankOneFamily_in_BPP0cc : InBPP0cc rankOneFamily :=
  ⟨64, hasBPPCost_rankOne_le_64⟩

/-- `rankOneFamily ∈ InBPPcc`. -/
theorem rankOneFamily_in_BPPcc : InBPPcc rankOneFamily :=
  inBPP0cc_to_inBPPcc rankOneFamily_in_BPP0cc

end PNP.GHR25RankOneEqualityCore
