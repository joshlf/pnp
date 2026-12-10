/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.XORCommFourierSparsityCore
import PNP.HHLAffineSubspaceFourierCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Refuting Greedy Folding Approaches to the XOR Log-Rank Conjecture (`HHLO '24`, Sec. 3)

This module formalizes the subspace-addressing construction and greedy-folding counterexamples
from Hatami, Hosseini, Lovett, and Ostuni, *Refuting Approaches to the Log-Rank Conjecture for
XOR Functions*, ICALP 2024 (`https://doi.org/10.4230/LIPIcs.ICALP.2024.82`), arXiv:2312.09400v2
(`https://doi.org/10.48550/arXiv.2312.09400`), ECCC `TR23-203`
(`https://eccc.weizmann.ac.il/report/2023/203/`):

1. **Product `𝔽₂^{m+K}` Coordinates & Affine Subspace Indicators (`Fact 2.1`):**
   - Defines explicit product projections `splitX`, `splitY`, `joinXY`, and `xyEquiv` on
     `Assignment (m + K)` with exact multiplicative Walsh-character and Fourier-transform
     factorization (`walshCharF_joinXY`, `fourierCoeff_prodFn`).
   - Proves `fact2_1_fourierCoeff_affineInd` (`1_{V+a}̂(α) = 2^{-codim V} χ_α(a)` for `α ∈ V^⊥`
     and `0` otherwise) via `PNP.HHLAffineSubspaceFourierCore.sum_walshCharF_subspace`.
2. **Pure `Finset`-Counting Existence Proof (`Lemma 2.3 / 3.4`, Strict `k ≥ 3`):**
   - Replaces probabilistic measure arguments with exact finite tuple counting over
     `SubspaceTuple k` (`(a_i, v_i^1, ..., v_i^{2k})` in `𝔽₂^{7k}` for `i < 2^k`):
     (a) `dim(V_i) = 2k`, (b) disjointness `A_i ∩ A_j = ∅`, (c) trivial intersection
     `V_i ∩ V_j = {0}`, and (d) bounded dual load `|{i : v ∈ V_i^⊥}| ≤ 7` for `v ≠ 0`.
   - Enforces the strict parameter guard `3 ≤ k` (`4 < 2^k` fails at `k = 1, 2`).
3. **Fourier Support Lower Bound & Repaired Folding Bound (`Claims 2.4–2.6`, `Thms 1.3 / 2.1 / 3.1`):**
   - Proves `|S| ≥ 2^{6k}` (`claim2_4_fourierSparsity_ge`), exact orthogonal affine intersection
     `|(W₁^⊥) ∩ (W₂^⊥ + x)| = 2^{n - dim W₁ - dim W₂}` (`claim2_5_orthComp_affine_inter_card`),
     and the repaired `4`-piece decomposition `A ∪ B ∪ B' ∪ C` restoring the omitted
     `B' = Q ∩ (P + γ)` term in Case 2 (`|B| + |B'| ≤ 2^{5k} + 2^{5k} = 2^{5k+1} ≤ 2^{5k+4}`,
     Case 1 `≤ 15 · 2^{5k} ≤ 2^{5k+4}`, Case 3 `≤ 2 · 2^{3k} ≤ 2^{5k+4}`).
   - Connects the counterexample to `XORCommFourierSparsityCore.xorMatrix_rank_eq_fourierSparsity`,
     `HasCCCost` (`6k ≤ D^{cc}(f ∘ ⊕)`), `HasPDTDepth f (7k + 1)`, and hyperplane parity-restriction
     sparsity drop (`greedy_parities_drop_le_folding`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TR23203LogRankRefutationXOR

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth HasDTDepth HasCCCost)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor
    vecZMod_injective vecXor_comm vecXor_assoc vecXor_self vecXor_zero_left vecXor_zero_right
    vecXor_cancel_right vecXor_cancel_left vecXor_eq_zero_iff sum_xor_shift
    f2Dot f2Dot_comm f2Dot_zero_left f2Dot_zero_right f2Dot_xor_left f2Dot_xor_right
    f2Dot_unit_left f2Dot_unit_right walshSignF walshSignF_xor walshSignF_mul_self
    walshCharF walshCharF_comm walshCharF_zero_left walshCharF_zero_right walshCharF_mul_left
    walshCharF_mul_right walshCharF_mul_self card_assignment sum_walshCharF sum_walshCharF_mul
    fourierCoeff fourierCoeff_add fourierCoeff_neg fourierCoeff_smul fourierCoeff_sub
    fourierCoeff_const fourierCoeff_walshChar fourierSupport fourierSparsity mem_fourierSupport
    boolZeroOne boolSign xorLift xorMatrix xorMatrix_rank_eq_fourierSparsity
    log2_fourierSparsity_le_ccCost ParityDT HasPDTDepth hasDTDepth_implies_hasPDTDepth
    hasCCCost_xorLift_le_two_mul_pdt)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceCodim subspaceDim_add_subspaceCodim
    orthComp mem_orthComp dotDualEquiv subspaceLinearEquiv
    subspaceDim_orthComp subspaceDim_add_orthComp orthComp_orthComp card_linearSubspace
    card_orthComp subspaceEmbed vecZMod_subspaceEmbed_mem subspaceEmbed_injective
    mem_subspace_iff_exists_subspaceEmbed
    adjointProj adjointProj_eq_zero_iff sum_walshCharF_subspace restrictFn
    fourierCoeff_restrictFn)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Product `𝔽₂^{m+K}` Coordinates & Product Fourier Factorization -/

/-- Extract the first `m` coordinates from an assignment in `Assignment (m + K)`. -/
def splitX {m K : Nat} (z : Assignment (m + K)) : Assignment m :=
  fun i => z (Fin.castAdd K i)

/-- Extract the last `K` coordinates from an assignment in `Assignment (m + K)`. -/
def splitY {m K : Nat} (z : Assignment (m + K)) : Assignment K :=
  fun j => z (Fin.natAdd m j)

/-- Combine `x : Assignment m` and `y : Assignment K` into `Assignment (m + K)`. -/
def joinXY {m K : Nat} (x : Assignment m) (y : Assignment K) : Assignment (m + K) :=
  fun idx => if h : idx.1 < m then x ⟨idx.1, h⟩ else y ⟨idx.1 - m, by omega⟩

/-- Projection `splitX` recovers `x` from `joinXY x y`. -/
@[simp] theorem splitX_joinXY {m K : Nat} (x : Assignment m) (y : Assignment K) :
    splitX (joinXY x y) = x := by
  funext i
  dsimp only [splitX, joinXY, Fin.castAdd, Fin.castLE]
  simp [i.isLt]

/-- Projection `splitY` recovers `y` from `joinXY x y`. -/
@[simp] theorem splitY_joinXY {m K : Nat} (x : Assignment m) (y : Assignment K) :
    splitY (joinXY x y) = y := by
  funext j
  dsimp only [splitY, joinXY, Fin.natAdd]
  have hnot : ¬ m + j.1 < m := by omega
  simp [hnot]

/-- Reconstructing from `splitX z` and `splitY z` yields `z` identically. -/
@[simp] theorem joinXY_split {m K : Nat} (z : Assignment (m + K)) :
    joinXY (splitX z) (splitY z) = z := by
  funext idx
  dsimp only [joinXY, splitX, splitY]
  by_cases h : idx.1 < m
  · simp [h, Fin.castAdd, Fin.castLE]
  · simp only [h, ↓reduceDIte]
    congr 1
    ext
    dsimp [Fin.natAdd]
    omega

/-- Explicit equivalence `Assignment m × Assignment K ≃ Assignment (m + K)`. -/
def xyEquiv (m K : Nat) : Assignment m × Assignment K ≃ Assignment (m + K) where
  toFun p := joinXY p.1 p.2
  invFun z := (splitX z, splitY z)
  left_inv p := by ext <;> simp
  right_inv z := joinXY_split z

/-- `joinXY` maps `(vecZero m, vecZero K)` to `vecZero (m + K)`. -/
@[simp] theorem joinXY_zero (m K : Nat) :
    joinXY (vecZero m) (vecZero K) = vecZero (m + K) := by
  funext idx
  dsimp only [joinXY, vecZero]
  split_ifs <;> rfl

/-- `splitX` maps `vecZero (m + K)` to `vecZero m`. -/
@[simp] theorem splitX_zero (m K : Nat) : splitX (vecZero (m + K) : Assignment (m + K)) = vecZero m :=
  rfl

/-- `splitY` maps `vecZero (m + K)` to `vecZero K`. -/
@[simp] theorem splitY_zero (m K : Nat) : splitY (vecZero (m + K) : Assignment (m + K)) = vecZero K :=
  rfl

/-- `joinXY` distributes over `vecXor`. -/
@[simp] theorem joinXY_xor {m K : Nat} (x₁ x₂ : Assignment m) (y₁ y₂ : Assignment K) :
    joinXY (vecXor x₁ x₂) (vecXor y₁ y₂) = vecXor (joinXY x₁ y₁) (joinXY x₂ y₂) := by
  funext idx
  dsimp only [joinXY, vecXor]
  split_ifs <;> rfl

/-- `splitX` distributes over `vecXor`. -/
@[simp] theorem splitX_xor {m K : Nat} (z₁ z₂ : Assignment (m + K)) :
    splitX (vecXor z₁ z₂) = vecXor (splitX z₁) (splitX z₂) := rfl

/-- `splitY` distributes over `vecXor`. -/
@[simp] theorem splitY_xor {m K : Nat} (z₁ z₂ : Assignment (m + K)) :
    splitY (vecXor z₁ z₂) = vecXor (splitY z₁) (splitY z₂) := rfl

/-- Standard basis vector `vecUnit K i` is never `vecZero K`. -/
theorem vecUnit_ne_vecZero {K : Nat} (i : Fin K) : vecUnit K i ≠ vecZero K := by
  intro h
  have h1 := congrFun h i
  simp [vecUnit, vecZero] at h1

/-- Standard basis map `vecUnit K : Fin K → Assignment K` is injective. -/
theorem vecUnit_injective (K : Nat) : Function.Injective (vecUnit K) := by
  intro i j h
  have h1 := congrFun h i
  simp [vecUnit] at h1
  exact h1

private theorem decide_zmod2_add_eq_xor' (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Mod-2 inner product splits additively across `joinXY`. -/
theorem f2Dot_joinXY {m K : Nat} (α x : Assignment m) (β y : Assignment K) :
    f2Dot (joinXY α β) (joinXY x y) = xor (f2Dot α x) (f2Dot β y) := by
  dsimp only [f2Dot]
  have hsum : dotProduct (vecZMod (joinXY α β)) (vecZMod (joinXY x y)) =
      dotProduct (vecZMod α) (vecZMod x) + dotProduct (vecZMod β) (vecZMod y) := by
    dsimp only [dotProduct]
    rw [Fin.sum_univ_add]
    have hx : ∑ i : Fin m, vecZMod (joinXY α β) (Fin.castAdd K i) *
        vecZMod (joinXY x y) (Fin.castAdd K i) =
        ∑ i : Fin m, vecZMod α i * vecZMod x i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change vecZMod (splitX (joinXY α β)) i * vecZMod (splitX (joinXY x y)) i = _
      simp
    have hy : ∑ j : Fin K, vecZMod (joinXY α β) (Fin.natAdd m j) *
        vecZMod (joinXY x y) (Fin.natAdd m j) =
        ∑ j : Fin K, vecZMod β j * vecZMod y j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change vecZMod (splitY (joinXY α β)) j * vecZMod (splitY (joinXY x y)) j = _
      simp
    rw [hx, hy]
  rw [hsum, decide_zmod2_add_eq_xor']

/-- Walsh characters factor multiplicatively across `joinXY`. -/
theorem walshCharF_joinXY (F : Type) [Ring F] {m K : Nat}
    (α x : Assignment m) (β y : Assignment K) :
    walshCharF F (joinXY α β) (joinXY x y) = walshCharF F α x * walshCharF F β y := by
  dsimp only [walshCharF]
  rw [f2Dot_joinXY, walshSignF_xor]

/-- Product-function Fourier factorization: if `g (joinXY x y) = g₁ x * g₂ y`, then
`ĝ(joinXY α β) = g₁̂(α) * g₂̂(β)`. -/
theorem fourierCoeff_prodFn {F : Type} [Field F] {m K : Nat}
    (g : Assignment (m + K) → F) (g₁ : Assignment m → F) (g₂ : Assignment K → F)
    (hprod : ∀ x y, g (joinXY x y) = g₁ x * g₂ y)
    (α : Assignment m) (β : Assignment K) :
    fourierCoeff F g (joinXY α β) = fourierCoeff F g₁ α * fourierCoeff F g₂ β := by
  dsimp only [fourierCoeff]
  rw [← Equiv.sum_comp (xyEquiv m K), Fintype.sum_prod_type]
  have hsum : ∑ x : Assignment m, ∑ y : Assignment K,
      g ((xyEquiv m K) (x, y)) * walshCharF F (joinXY α β) ((xyEquiv m K) (x, y)) =
      (∑ x : Assignment m, g₁ x * walshCharF F α x) *
        (∑ y : Assignment K, g₂ y * walshCharF F β y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [xyEquiv, Equiv.coe_fn_mk]
    rw [hprod x y, walshCharF_joinXY]
    ring
  rw [hsum, pow_add, mul_inv]
  ring

/-- Fourier coefficient of a function depending only on the `splitX` block. -/
theorem fourierCoeff_liftX {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m K : Nat}
    (g₁ : Assignment m → F) (α : Assignment m) (β : Assignment K) :
    fourierCoeff F (fun z => g₁ (splitX z)) (joinXY α β) =
      if β = vecZero K then fourierCoeff F g₁ α else 0 := by
  have h := fourierCoeff_prodFn (fun z => g₁ (splitX z)) g₁ (fun _ => (1 : F))
    (fun x y => by simp) α β
  rw [h, fourierCoeff_const h2 (1 : F) β]
  split_ifs <;> simp

/-- Fourier coefficient of `g₁(x) * (-1)^{y_i}` vanishes unless `β = e_i`. -/
theorem fourierCoeff_liftX_mul_coord {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m K : Nat}
    (g₁ : Assignment m → F) (i : Fin K) (α : Assignment m) (β : Assignment K) :
    fourierCoeff F (fun z => g₁ (splitX z) * walshSignF F (splitY z i)) (joinXY α β) =
      if β = vecUnit K i then fourierCoeff F g₁ α else 0 := by
  have h := fourierCoeff_prodFn
    (fun z => g₁ (splitX z) * walshSignF F (splitY z i))
    g₁ (fun y => walshCharF F (vecUnit K i) y)
    (fun x y => by simp [walshCharF, f2Dot_unit_left]) α β
  rw [h, fourierCoeff_walshChar h2 (vecUnit K i) β]
  split_ifs <;> simp

/-! ## Section 2: Affine Subspace Indicator Fourier Formula (`Fact 2.1`) -/

section
open Classical

/-- `{0, 1}` indicator of the affine subspace `V + a` in `Assignment m` over `ℚ`. -/
noncomputable def affineInd (m : Nat) (V : LinearSubspace m) (a : Assignment m)
    (x : Assignment m) : ℚ :=
  if vecZMod (vecXor x a) ∈ V then 1 else 0

/-- Character sum over a linear subspace `V` expressed as an indicator sum over `Assignment m`. -/
theorem sum_linearSubspace_walshCharF {m : Nat} (V : LinearSubspace m) (α : Assignment m) :
    (∑ x : Assignment m, (if vecZMod x ∈ V then (1 : ℚ) else 0) *
        walshCharF ℚ α x) =
      if vecZMod α ∈ orthComp V then (2 ^ subspaceDim V : ℚ) else 0 := by
  have hleft :
      (∑ x : Assignment m, (if vecZMod x ∈ V then (1 : ℚ) else 0) * walshCharF ℚ α x) =
        ∑ x ∈ Finset.univ.filter (fun x : Assignment m => vecZMod x ∈ V), walshCharF ℚ α x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have hbij :
      (∑ u : Assignment (subspaceDim V), walshCharF ℚ α (subspaceEmbed V u)) =
        ∑ x ∈ Finset.univ.filter (fun x : Assignment m => vecZMod x ∈ V), walshCharF ℚ α x := by
    refine Finset.sum_bij (fun u _ => subspaceEmbed V u) ?_ ?_ ?_ ?_
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact vecZMod_subspaceEmbed_mem V u
    · intro u₁ _ u₂ _ h
      exact subspaceEmbed_injective V h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨u, hu⟩ := (mem_subspace_iff_exists_subspaceEmbed V x).mp hx
      exact ⟨u, Finset.mem_univ u, hu⟩
    · intro _ _; rfl
  rw [hleft, ← hbij]
  exact sum_walshCharF_subspace (by norm_num : (2 : ℚ) ≠ 0) V α

/-- **`Fact 2.1` (`fact2_1_fourierCoeff_affineInd`):**
For `A = V + a ⊆ 𝔽₂^m`, `1_Â(α) = 2^{-codim V} χ_α(a)` when `α ∈ V^⊥`, and `0` otherwise. -/
theorem fact2_1_fourierCoeff_affineInd {m : Nat} (V : LinearSubspace m) (a α : Assignment m) :
    fourierCoeff ℚ (affineInd m V a) α =
      if vecZMod α ∈ orthComp V then
        (2 ^ m : ℚ)⁻¹ * (2 ^ subspaceDim V : ℚ) * walshCharF ℚ α a
      else 0 := by
  dsimp only [fourierCoeff, affineInd]
  have hsq : walshCharF ℚ α a * walshCharF ℚ α a = 1 := by
    dsimp only [walshCharF, walshSignF]
    cases f2Dot α a <;> norm_num
  have hshift :
      (∑ x : Assignment m, (if vecZMod (vecXor x a) ∈ V then (1 : ℚ) else 0) * walshCharF ℚ α x) =
        walshCharF ℚ α a *
          ∑ u : Assignment m, (if vecZMod u ∈ V then (1 : ℚ) else 0) * walshCharF ℚ α u := by
    rw [← sum_xor_shift a (fun u =>
      (if vecZMod u ∈ V then (1 : ℚ) else 0) * walshCharF ℚ α u)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc (if vecZMod (vecXor x a) ∈ V then (1 : ℚ) else 0) * walshCharF ℚ α x
        = (if vecZMod (vecXor x a) ∈ V then (1 : ℚ) else 0) * walshCharF ℚ α x * 1 := (mul_one _).symm
      _ = (if vecZMod (vecXor x a) ∈ V then (1 : ℚ) else 0) * walshCharF ℚ α x *
            (walshCharF ℚ α a * walshCharF ℚ α a) := by rw [hsq]
      _ = walshCharF ℚ α a *
            ((if vecZMod (vecXor x a) ∈ V then (1 : ℚ) else 0) *
              (walshCharF ℚ α x * walshCharF ℚ α a)) := by ring
      _ = walshCharF ℚ α a *
            ((if vecZMod (vecXor x a) ∈ V then (1 : ℚ) else 0) *
              walshCharF ℚ α (vecXor x a)) := by rw [walshCharF_mul_right ℚ α x a]
  rw [hshift, sum_linearSubspace_walshCharF V α]
  split_ifs with hmem
  · ring
  · simp

/-- Support membership of `1_{V + a}` equals `vecZMod α ∈ orthComp V`. -/
theorem fourierCoeff_affineInd_ne_zero_iff {m : Nat} (V : LinearSubspace m) (a α : Assignment m) :
    fourierCoeff ℚ (affineInd m V a) α ≠ 0 ↔ vecZMod α ∈ orthComp V := by
  rw [fact2_1_fourierCoeff_affineInd V a α]
  split_ifs with hmem
  · refine ⟨fun _ => hmem, fun _ => ?_⟩
    have h1 : (2 ^ m : ℚ)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero m (by norm_num))
    have h2 : (2 ^ subspaceDim V : ℚ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3 : walshCharF ℚ α a ≠ 0 := by
      dsimp only [walshCharF, walshSignF]
      cases f2Dot α a <;> norm_num
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  · simp [hmem]

/-! ## Section 3: Pure `Fin`-Counting Derandomization of `Lemma 2.3 / 3.4` (`k ≥ 3`) -/

section FinCountingHelpers

private def piSplitEquiv {I : Type*} [DecidableEq I] (A : I → Type*) (j : I) :
    (∀ i, A i) ≃ A j × (∀ i : { i : I // i ≠ j }, A i.1) where
  toFun f := (f j, fun i => f i.1)
  invFun p i := if h : i = j then h ▸ p.1 else p.2 ⟨i, h⟩
  left_inv f := by
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨a, g⟩
    refine Prod.ext (by simp) ?_
    funext x
    have hne : x.1 ≠ j := x.2
    simp [hne]

private theorem piSplitEquiv_symm_update {I : Type*} [DecidableEq I] (A : I → Type*) (j : I)
    (f : ∀ i, A i) (a : A j) :
    (piSplitEquiv A j).symm (a, fun i => f i.1) = Function.update f j a := by
  funext i
  dsimp only [piSplitEquiv, Equiv.coe_fn_symm_mk]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private theorem pi_coord_card_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → Type*) [∀ i, Fintype (A i)] (j : I) (P : (∀ i, A i) → Prop)
    [DecidablePred P] (C : Nat)
    (hslice : ∀ f : ∀ i, A i,
      (Finset.univ.filter fun a : A j => P (Function.update f j a)).card ≤ C) :
    (Finset.univ.filter P).card * Fintype.card (A j) ≤ C * Fintype.card (∀ i, A i) := by
  classical
  by_cases hne_j : Nonempty (A j)
  · let e := piSplitEquiv A j
    have hcard_eq : (Finset.univ.filter P).card =
        ∑ g : (∀ i : { i : I // i ≠ j }, A i.1),
          (Finset.univ.filter fun a : A j => P (e.symm (a, g))).card := by
      have h1 : (Finset.univ.filter P).card =
          (Finset.univ.filter fun p : A j × (∀ i : { i : I // i ≠ j }, A i.1) =>
            P (e.symm p)).card := by
        refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          simpa [e] using hf
        · intro f₁ _ f₂ _ h
          exact e.injective h
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨e.symm p, by simp [hp], e.apply_symm_apply p⟩
      rw [h1]
      have hsum := Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
        (s := Finset.univ.filter fun p : A j × (∀ i : { i : I // i ≠ j }, A i.1) =>
          P (e.symm p))
        (t := (Finset.univ : Finset (∀ i : { i : I // i ≠ j }, A i.1)))
        (fun _ _ => Finset.mem_univ _)
      rw [hsum]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases p with ⟨a, g'⟩
        dsimp only at hp
        rcases hp with ⟨hpP, rfl⟩
        exact hpP
      · intro p₁ hp₁ p₂ hp₂ ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext ha (hp₁.2.trans hp₂.2.symm)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨(a, g), by simp [ha], rfl⟩
    have hsum_le :
        (∑ g : (∀ i : { i : I // i ≠ j }, A i.1),
          (Finset.univ.filter fun a : A j => P (e.symm (a, g))).card) ≤
        C * Fintype.card (∀ i : { i : I // i ≠ j }, A i.1) := by
      have hrow : ∀ g : (∀ i : { i : I // i ≠ j }, A i.1),
          (Finset.univ.filter fun a : A j => P (e.symm (a, g))).card ≤ C := by
        intro g
        let f₀ : ∀ i, A i := fun i =>
          if h : i = j then (e.symm (hne_j.some, g) i) else g ⟨i, h⟩
        have hupd : ∀ a : A j, e.symm (a, g) = Function.update f₀ j a := by
          intro a
          have heq : (fun i : { i : I // i ≠ j } => f₀ i.1) = g := by
            funext i
            simp [f₀, i.2]
          have := piSplitEquiv_symm_update A j f₀ a
          simpa [e, heq] using this
        calc (Finset.univ.filter fun a : A j => P (e.symm (a, g))).card
            = (Finset.univ.filter fun a : A j => P (Function.update f₀ j a)).card := by
                congr 1; ext a; simp [hupd]
          _ ≤ C := hslice f₀
      calc ∑ g : (∀ i : { i : I // i ≠ j }, A i.1),
              (Finset.univ.filter fun a : A j => P (e.symm (a, g))).card
          ≤ ∑ _g : (∀ i : { i : I // i ≠ j }, A i.1), C := Finset.sum_le_sum fun g _ => hrow g
        _ = C * Fintype.card (∀ i : { i : I // i ≠ j }, A i.1) := by
              simp [Finset.sum_const, mul_comm]
    have hprod : Fintype.card (∀ i, A i) =
        Fintype.card (A j) * Fintype.card (∀ i : { i : I // i ≠ j }, A i.1) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    rw [hcard_eq]
    calc (∑ g : (∀ i : { i : I // i ≠ j }, A i.1),
            (Finset.univ.filter fun a : A j => P (e.symm (a, g))).card) * Fintype.card (A j)
        ≤ (C * Fintype.card (∀ i : { i : I // i ≠ j }, A i.1)) * Fintype.card (A j) :=
            Nat.mul_le_mul_right _ hsum_le
      _ = C * (Fintype.card (A j) * Fintype.card (∀ i : { i : I // i ≠ j }, A i.1)) := by ring
      _ = C * Fintype.card (∀ i, A i) := by rw [← hprod]
  · have h0 : Fintype.card (A j) = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne_j)
    rw [h0, mul_zero]
    exact Nat.zero_le _

private theorem pi_subset_coord_card_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → Type*) [∀ i, Fintype (A i)] (S : ∀ i, Finset (A i))
    (hS : ∀ i, 2 * (S i).card ≤ Fintype.card (A i)) :
    ∀ J : Finset I,
      2 ^ J.card * (Finset.univ.filter fun f : ∀ i, A i => ∀ i ∈ J, f i ∈ S i).card ≤
        Fintype.card (∀ i, A i) := by
  intro J
  induction J using Finset.induction with
  | empty =>
      simp
  | @insert j J hj ih =>
      rw [Finset.card_insert_of_notMem hj, pow_succ]
      let e := piSplitEquiv A j
      have hsplit_card :
          (Finset.univ.filter fun f : ∀ i, A i => ∀ i ∈ insert j J, f i ∈ S i).card =
            (S j).card *
              (Finset.univ.filter fun g : ∀ i : { i : I // i ≠ j }, A i.1 =>
                ∀ i (hi : i ∈ J), g ⟨i, fun h => hj (h ▸ hi)⟩ ∈ S i).card := by
        have h1 :
            (Finset.univ.filter fun f : ∀ i, A i => ∀ i ∈ insert j J, f i ∈ S i).card =
              (Finset.univ.filter fun p : A j × (∀ i : { i : I // i ≠ j }, A i.1) =>
                p.1 ∈ S j ∧ ∀ i (hi : i ∈ J), p.2 ⟨i, fun h => hj (h ▸ hi)⟩ ∈ S i).card := by
          refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hf ⊢
            exact ⟨hf j (Or.inl rfl), fun i hi => hf i (Or.inr hi)⟩
          · intro f₁ _ f₂ _ h
            exact e.injective h
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            intro i hi
            rcases hi with rfl | hiJ
            · simp [e, piSplitEquiv, hp.1]
            · have hne : i ≠ j := fun h => hj (h ▸ hiJ)
              simp [e, piSplitEquiv, hne, hp.2 i hiJ]
        rw [h1, ← Finset.card_product]
        congr 1
        ext p
        simp [Finset.mem_product, Finset.mem_filter]
      have hJ_card :
          (Finset.univ.filter fun f : ∀ i, A i => ∀ i ∈ J, f i ∈ S i).card =
            Fintype.card (A j) *
              (Finset.univ.filter fun g : ∀ i : { i : I // i ≠ j }, A i.1 =>
                ∀ i (hi : i ∈ J), g ⟨i, fun h => hj (h ▸ hi)⟩ ∈ S i).card := by
        have h1 :
            (Finset.univ.filter fun f : ∀ i, A i => ∀ i ∈ J, f i ∈ S i).card =
              (Finset.univ.filter fun p : A j × (∀ i : { i : I // i ≠ j }, A i.1) =>
                ∀ i (hi : i ∈ J), p.2 ⟨i, fun h => hj (h ▸ hi)⟩ ∈ S i).card := by
          refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
            intro i hi
            exact hf i hi
          · intro f₁ _ f₂ _ h
            exact e.injective h
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro i hi
            have hne : i ≠ j := fun h => hj (h ▸ hi)
            simp [e, piSplitEquiv, hne, hp i hi]
        rw [h1, ← Finset.card_univ (α := A j), ← Finset.card_product]
        congr 1
        ext p
        simp [Finset.mem_product, Finset.mem_filter]
      rw [hsplit_card]
      set gCard := (Finset.univ.filter fun g : ∀ i : { i : I // i ≠ j }, A i.1 =>
        ∀ i (hi : i ∈ J), g ⟨i, fun h => hj (h ▸ hi)⟩ ∈ S i).card
      calc (2 ^ J.card * 2) * ((S j).card * gCard)
          = 2 ^ J.card * ((2 * (S j).card) * gCard) := by ring
        _ ≤ 2 ^ J.card * (Fintype.card (A j) * gCard) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hS j))
        _ = 2 ^ J.card * (Finset.univ.filter fun f : ∀ i, A i => ∀ i ∈ J, f i ∈ S i).card := by
            rw [hJ_card]
        _ ≤ Fintype.card (∀ i, A i) := ih

end FinCountingHelpers

/-- Configuration tuple indexing `2^k` affine subspaces `A_i = V_i + a_i ⊆ 𝔽₂^{7k}`
spanned by `2k` vectors `v_i^0, ..., v_i^{2k-1}` and shift `a_i`. -/
def SubspaceTuple (k : Nat) : Type :=
  Fin (2 ^ k) → (Assignment (7 * k) × (Fin (2 * k) → Assignment (7 * k)))

noncomputable instance instFintypeSubspaceTuple (k : Nat) : Fintype (SubspaceTuple k) := by
  dsimp only [SubspaceTuple]
  infer_instance

/-- Translation shift `a_i ∈ 𝔽₂^{7k}` of the `i`-th affine subspace in `ω`. -/
def tupleShift {k : Nat} (ω : SubspaceTuple k) (i : Fin (2 ^ k)) : Assignment (7 * k) :=
  (ω i).1

/-- Spanning generator tuple `(v_i^r)_{r < 2k}` in `𝔽₂^{7k}` for `V_i`. -/
def tupleVecs {k : Nat} (ω : SubspaceTuple k) (i : Fin (2 ^ k)) :
    Fin (2 * k) → Assignment (7 * k) :=
  (ω i).2

/-- Linear subspace `V_i = span { v_i^0, ..., v_i^{2k-1} } ⊆ 𝔽₂^{7k}` determined by `ω`. -/
noncomputable def tupleSubspace {k : Nat} (ω : SubspaceTuple k) (i : Fin (2 ^ k)) :
    LinearSubspace (7 * k) :=
  Submodule.span (ZMod 2) (Set.range fun r => vecZMod (tupleVecs ω i r))

/-- Membership in the `i`-th affine subspace `A_i = V_i + a_i`. -/
def inTupleAffine {k : Nat} (ω : SubspaceTuple k) (i : Fin (2 ^ k))
    (x : Assignment (7 * k)) : Prop :=
  vecZMod (vecXor x (tupleShift ω i)) ∈ tupleSubspace ω i

/-- All four conditions of `HHLO '24` Lemma 2.3 / 3.4 for a subspace configuration `ω`:
(a) every `V_i` has full dimension `2k` (via linear independence of generators),
(b) the affine subspaces `A_i` are pairwise disjoint,
(c) the linear subspaces `V_i` intersect trivially (`V_i ∩ V_j = {0}` for `i ≠ j`),
(d) every nonzero `v ∈ 𝔽₂^{7k}` lies in at most `7` orthogonal complements `V_i^⊥`. -/
structure GoodSubspaceTuple {k : Nat} (ω : SubspaceTuple k) : Prop where
  indep : ∀ i : Fin (2 ^ k), LinearIndependent (ZMod 2) (fun r => vecZMod (tupleVecs ω i r))
  disjoint_affine : ∀ i j : Fin (2 ^ k), i ≠ j → ∀ x : Assignment (7 * k),
    ¬ (inTupleAffine ω i x ∧ inTupleAffine ω j x)
  disjoint_linear : ∀ i j : Fin (2 ^ k), i ≠ j →
    tupleSubspace ω i ⊓ tupleSubspace ω j = ⊥
  orth_load : ∀ v : Fin (7 * k) → ZMod 2, v ≠ 0 →
    (Finset.univ.filter fun i : Fin (2 ^ k) => v ∈ orthComp (tupleSubspace ω i)).card ≤ 7

/-- Every `GoodSubspaceTuple` has exact subspace dimension `dim(V_i) = 2k` and `codim(V_i) = 5k`. -/
theorem GoodSubspaceTuple.dim_eq {k : Nat} {ω : SubspaceTuple k} (hω : GoodSubspaceTuple ω)
    (i : Fin (2 ^ k)) :
    subspaceDim (tupleSubspace ω i) = 2 * k ∧ subspaceCodim (tupleSubspace ω i) = 5 * k := by
  have hdim : subspaceDim (tupleSubspace ω i) = 2 * k := by
    dsimp only [subspaceDim, tupleSubspace]
    rw [finrank_span_eq_card (hω.indep i), Fintype.card_fin]
  have hsum := subspaceDim_add_subspaceCodim (tupleSubspace ω i)
  refine ⟨hdim, by omega⟩

private abbrev tupleTag (k : Nat) : Type :=
  Fin (2 ^ k) × Option (Fin (2 * k))

private instance instFintypeTupleTag (k : Nat) : Fintype (tupleTag k) := by
  dsimp only [tupleTag]; infer_instance

private instance instDecidableEqTupleTag (k : Nat) : DecidableEq (tupleTag k) := by
  dsimp only [tupleTag]; infer_instance

private def tupleToFlat (k : Nat) :
    SubspaceTuple k ≃ (tupleTag k → Assignment (7 * k)) where
  toFun ω p := match p.2 with
    | none => (ω p.1).1
    | some r => (ω p.1).2 r
  invFun f i := (f (i, none), fun r => f (i, some r))
  left_inv ω := by funext i; rfl
  right_inv f := by
    funext p
    rcases p with ⟨i, (_ | r)⟩ <;> rfl

private theorem card_subspaceTuple (k : Nat) :
    Fintype.card (SubspaceTuple k) = Fintype.card (tupleTag k → Assignment (7 * k)) :=
  Fintype.card_congr (tupleToFlat k)

private theorem card_subspaceTuple_pos (k : Nat) : 0 < Fintype.card (SubspaceTuple k) :=
  Fintype.card_pos_iff.mpr ⟨fun _ => (vecZero (7 * k), fun _ => vecZero (7 * k))⟩

private theorem linearDependent_has_prefix_mem {m d : Nat} (v : Fin d → Assignment m)
    (hdep : ¬ LinearIndependent (ZMod 2) (fun r => vecZMod (v r))) :
    ∃ r : Fin d, vecZMod (v r) ∈
      Submodule.span (ZMod 2) (Set.range fun j : Fin r.1 => vecZMod (v ⟨j.1, Nat.lt_trans j.2 r.isLt⟩)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum, r₀, hr₀⟩ := hdep
  let S : Finset (Fin d) := Finset.univ.filter fun r => c r ≠ 0
  have hS : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
  let r := S.max' hS
  have hr_mem : r ∈ S := Finset.max'_mem S hS
  have hcr : c r ≠ 0 := (Finset.mem_filter.mp hr_mem).2
  have hcr1 : c r = 1 := by
    have hlt := ZMod.val_lt (c r)
    have hv : (c r).val ≠ 0 := fun h0 => hcr (by rw [← ZMod.natCast_zmod_val (c r), h0]; simp)
    have hv1 : (c r).val = 1 := by omega
    rw [← ZMod.natCast_zmod_val (c r), hv1]
    simp
  have hbelow : ∀ j : Fin d, r < j → c j = 0 := by
    intro j hj
    by_contra hnz
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩
    have hle := Finset.le_max' S j hjS
    exact Nat.not_lt_of_ge hle hj
  have hsplit : ∑ j : Fin d, c j • vecZMod (v j) =
      (∑ j : Fin r.1, c ⟨j.1, Nat.lt_trans j.2 r.isLt⟩ •
        vecZMod (v ⟨j.1, Nat.lt_trans j.2 r.isLt⟩)) + vecZMod (v r) := by
    have hzero : ∀ j : Fin d, r < j → c j • vecZMod (v j) = 0 := fun j hj => by
      rw [hbelow j hj, zero_smul]
    have hsplitFin : ∑ j : Fin d, c j • vecZMod (v j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j ≤ r), c j • vecZMod (v j) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hzero j hnot
    rw [hsplitFin]
    have hfilter_eq : Finset.univ.filter (fun j : Fin d => j ≤ r) =
        insert r (Finset.univ.filter fun j : Fin d => j < r) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      omega
    rw [hfilter_eq, Finset.sum_insert (by simp), hcr1, one_smul, add_comm]
    congr 1
    refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j _
      exact ⟨⟨j.1, Nat.lt_trans j.2 r.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro j _; rfl
  rw [hsum] at hsplit
  have heq : vecZMod (v r) = ∑ j : Fin r.1, c ⟨j.1, Nat.lt_trans j.2 r.isLt⟩ •
      vecZMod (v ⟨j.1, Nat.lt_trans j.2 r.isLt⟩) := by
    have := congrArg (fun z => z + vecZMod (v r)) hsplit
    rw [zero_add] at this
    have h2v : ∀ z : Fin m → ZMod 2, z + z = 0 := fun z => by
      ext p; exact CharTwo.add_self_eq_zero (z p)
    rw [add_assoc, h2v, add_zero] at this
    exact this
  refine ⟨r, ?_⟩
  rw [heq]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem card_span_range_le {m r : Nat} (u : Fin r → Fin m → ZMod 2) :
    (Finset.univ.filter fun w : Assignment m =>
      vecZMod w ∈ Submodule.span (ZMod 2) (Set.range u)).card ≤ 2 ^ r := by
  let f : (Fin r → ZMod 2) → Assignment m := fun c => zmodToVec (∑ j : Fin r, c j • u j)
  have hsub : (Finset.univ.filter fun w : Assignment m =>
      vecZMod w ∈ Submodule.span (ZMod 2) (Set.range u)) ⊆ Finset.univ.image f := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, hc⟩ := hw
    refine Finset.mem_image.mpr ⟨c, Finset.mem_univ c, ?_⟩
    apply vecZMod_injective
    dsimp only [f]
    have hr : vecZMod (zmodToVec (∑ j : Fin r, c j • u j)) = ∑ j : Fin r, c j • u j :=
      (vecZModEquiv m).right_inv _
    rw [hr, hc]
  calc (Finset.univ.filter fun w : Assignment m =>
          vecZMod w ∈ Submodule.span (ZMod 2) (Set.range u)).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin r → ZMod 2)).card := Finset.card_image_le
    _ = 2 ^ r := by simp [ZMod.card]

private theorem mem_span_range_iff_exists_coeffs {m d : Nat} (v : Fin d → Assignment m)
    (z : Fin m → ZMod 2) :
    z ∈ Submodule.span (ZMod 2) (Set.range fun r => vecZMod (v r)) ↔
      ∃ c : Fin d → ZMod 2, z = ∑ r : Fin d, c r • vecZMod (v r) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩

private theorem badA_card_bound (k : Nat) :
    (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ i : Fin (2 ^ k), LinearIndependent (ZMod 2) (fun r => vecZMod (tupleVecs ω i r))).card *
      2 ^ (7 * k) ≤ 2 ^ k * 2 ^ (2 * k) * Fintype.card (SubspaceTuple k) := by
  let e := tupleToFlat k
  let N := Fintype.card (SubspaceTuple k)
  let piece (i : Fin (2 ^ k)) (r : Fin (2 * k)) : Finset (SubspaceTuple k) :=
    Finset.univ.filter fun ω =>
      vecZMod (tupleVecs ω i r) ∈ Submodule.span (ZMod 2)
        (Set.range fun j : Fin r.1 => vecZMod (tupleVecs ω i ⟨j.1, Nat.lt_trans j.2 r.isLt⟩))
  have hcover : (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ i : Fin (2 ^ k), LinearIndependent (ZMod 2) (fun r => vecZMod (tupleVecs ω i r))) ⊆
      Finset.univ.biUnion fun i : Fin (2 ^ k) =>
        Finset.univ.biUnion fun r : Fin (2 * k) => piece i r := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hω
    obtain ⟨i, hi⟩ := hω
    obtain ⟨r, hr⟩ := linearDependent_has_prefix_mem (tupleVecs ω i) hi
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hr⟩⟩⟩
  have hpiece : ∀ i : Fin (2 ^ k), ∀ r : Fin (2 * k),
      (piece i r).card * 2 ^ (7 * k) ≤ 2 ^ r.1 * N := by
    intro i r
    let P : (tupleTag k → Assignment (7 * k)) → Prop := fun f =>
      vecZMod (f (i, some r)) ∈ Submodule.span (ZMod 2)
        (Set.range fun j : Fin r.1 => vecZMod (f (i, some ⟨j.1, Nat.lt_trans j.2 r.isLt⟩)))
    have hcard_eq : (piece i r).card = (Finset.univ.filter P).card := by
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact hω
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        refine ⟨e.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply f⟩
        dsimp only [piece, tupleVecs, e, tupleToFlat]
        exact hf
    have hslice : ∀ f : tupleTag k → Assignment (7 * k),
        (Finset.univ.filter fun a : Assignment (7 * k) =>
          P (Function.update f (i, some r) a)).card ≤ 2 ^ r.1 := by
      intro f
      have hne : ∀ j : Fin r.1,
          ((i, some ⟨j.1, Nat.lt_trans j.2 r.isLt⟩) : tupleTag k) ≠ (i, some r) := by
        intro j h
        have h1 : (⟨j.1, Nat.lt_trans j.2 r.isLt⟩ : Fin (2 * k)) = r :=
          Option.some.inj (Prod.ext_iff.mp h).2
        have h2 := congrArg Fin.val h1
        exact Nat.ne_of_lt j.isLt h2
      have hcongr :
          (Finset.univ.filter fun a : Assignment (7 * k) =>
            P (Function.update f (i, some r) a)) =
          Finset.univ.filter fun a : Assignment (7 * k) =>
            vecZMod a ∈ Submodule.span (ZMod 2)
              (Set.range fun j : Fin r.1 =>
                vecZMod (f (i, some ⟨j.1, Nat.lt_trans j.2 r.isLt⟩))) := by
        ext a
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
        have hrng : (Set.range fun j : Fin r.1 =>
            vecZMod (Function.update f (i, some r) a (i, some ⟨j.1, Nat.lt_trans j.2 r.isLt⟩))) =
            Set.range fun j : Fin r.1 =>
              vecZMod (f (i, some ⟨j.1, Nat.lt_trans j.2 r.isLt⟩)) := by
          congr 1; funext j; rw [Function.update_of_ne (hne j)]
        rw [hrng]
      rw [hcongr]
      exact card_span_range_le _
    have hpi := pi_coord_card_le (fun _ : tupleTag k => Assignment (7 * k)) (i, some r) P (2 ^ r.1) hslice
    rw [hcard_eq]
    simpa [N, card_subspaceTuple, card_assignment] using hpi
  have hsum_r : ∀ i : Fin (2 ^ k),
      (∑ r : Fin (2 * k), (piece i r).card) * 2 ^ (7 * k) ≤ 2 ^ (2 * k) * N := by
    intro i
    rw [Finset.sum_mul]
    calc ∑ r : Fin (2 * k), (piece i r).card * 2 ^ (7 * k)
        ≤ ∑ r : Fin (2 * k), 2 ^ r.1 * N := Finset.sum_le_sum fun r _ => hpiece i r
      _ = (∑ r : Fin (2 * k), 2 ^ r.1) * N := by rw [← Finset.sum_mul]
      _ ≤ 2 ^ (2 * k) * N := by
          refine Nat.mul_le_mul_right N ?_
          rw [Fin.sum_univ_eq_sum_range (fun x => 2 ^ x) (2 * k)]
          have hgeom : ∑ x ∈ Finset.range (2 * k), 2 ^ x + 1 = 2 ^ (2 * k) := by
            clear hpiece hcover
            induction (2 * k) with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, pow_succ, mul_two]; omega
          omega
  have huni : (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ i : Fin (2 ^ k), LinearIndependent (ZMod 2) (fun r => vecZMod (tupleVecs ω i r))).card ≤
      ∑ i : Fin (2 ^ k), ∑ r : Fin (2 * k), (piece i r).card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le))
  calc (Finset.univ.filter fun ω : SubspaceTuple k =>
          ¬ ∀ i : Fin (2 ^ k), LinearIndependent (ZMod 2) (fun r => vecZMod (tupleVecs ω i r))).card *
          2 ^ (7 * k)
      ≤ (∑ i : Fin (2 ^ k), ∑ r : Fin (2 * k), (piece i r).card) * 2 ^ (7 * k) :=
          Nat.mul_le_mul_right _ huni
    _ = ∑ i : Fin (2 ^ k), (∑ r : Fin (2 * k), (piece i r).card) * 2 ^ (7 * k) := by
          rw [Finset.sum_mul]
    _ ≤ ∑ _i : Fin (2 ^ k), 2 ^ (2 * k) * N := Finset.sum_le_sum fun i _ => hsum_r i
    _ = 2 ^ k * 2 ^ (2 * k) * N := by
          simp [Finset.sum_const, mul_assoc]

private theorem badB_card_bound (k : Nat) :
    (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ i j : Fin (2 ^ k), i ≠ j → ∀ x : Assignment (7 * k),
        ¬ (inTupleAffine ω i x ∧ inTupleAffine ω j x)).card *
      2 ^ (7 * k) ≤ 2 ^ (6 * k) * Fintype.card (SubspaceTuple k) := by
  let e := tupleToFlat k
  let N := Fintype.card (SubspaceTuple k)
  let piece (i j : Fin (2 ^ k)) (c₁ c₂ : Fin (2 * k) → ZMod 2) : Finset (SubspaceTuple k) :=
    Finset.univ.filter fun ω =>
      vecZMod (tupleShift ω i) + ∑ r : Fin (2 * k), c₁ r • vecZMod (tupleVecs ω i r) =
      vecZMod (tupleShift ω j) + ∑ r : Fin (2 * k), c₂ r • vecZMod (tupleVecs ω j r)
  have hcover : (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ i j : Fin (2 ^ k), i ≠ j → ∀ x : Assignment (7 * k),
        ¬ (inTupleAffine ω i x ∧ inTupleAffine ω j x)) ⊆
      (Finset.univ.filter fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2).biUnion fun p =>
        Finset.univ.biUnion fun c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2) =>
          piece p.1 p.2 c.1 c.2 := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hω
    obtain ⟨i, j, hij, x, hxi, hxj⟩ := hω
    obtain ⟨c₁, hc₁⟩ := (mem_span_range_iff_exists_coeffs (tupleVecs ω i) _).mp hxi
    obtain ⟨c₂, hc₂⟩ := (mem_span_range_iff_exists_coeffs (tupleVecs ω j) _).mp hxj
    have hadd : vecZMod (tupleShift ω i) + ∑ r : Fin (2 * k), c₁ r • vecZMod (tupleVecs ω i r) =
        vecZMod (tupleShift ω j) + ∑ r : Fin (2 * k), c₂ r • vecZMod (tupleVecs ω j r) := by
      have h1 : vecZMod x = vecZMod (tupleShift ω i) + ∑ r : Fin (2 * k), c₁ r • vecZMod (tupleVecs ω i r) := by
        rw [← hc₁, vecZMod_xor]
        have hs : vecZMod (tupleShift ω i) + vecZMod (tupleShift ω i) = 0 := by
          ext q; exact CharTwo.add_self_eq_zero _
        calc vecZMod x = vecZMod x + (vecZMod (tupleShift ω i) + vecZMod (tupleShift ω i)) := by
              rw [hs, add_zero]
          _ = vecZMod (tupleShift ω i) + (vecZMod x + vecZMod (tupleShift ω i)) := by ring
      have h2 : vecZMod x = vecZMod (tupleShift ω j) + ∑ r : Fin (2 * k), c₂ r • vecZMod (tupleVecs ω j r) := by
        rw [← hc₂, vecZMod_xor]
        have hs : vecZMod (tupleShift ω j) + vecZMod (tupleShift ω j) = 0 := by
          ext q; exact CharTwo.add_self_eq_zero _
        calc vecZMod x = vecZMod x + (vecZMod (tupleShift ω j) + vecZMod (tupleShift ω j)) := by
              rw [hs, add_zero]
          _ = vecZMod (tupleShift ω j) + (vecZMod x + vecZMod (tupleShift ω j)) := by ring
      exact h1.symm.trans h2
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_biUnion.mpr ⟨(c₁, c₂), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hadd⟩⟩⟩
  have hpiece : ∀ i j : Fin (2 ^ k), i ≠ j →
      ∀ c₁ c₂ : Fin (2 * k) → ZMod 2, (piece i j c₁ c₂).card * 2 ^ (7 * k) ≤ N := by
    intro i j hij c₁ c₂
    let P : (tupleTag k → Assignment (7 * k)) → Prop := fun f =>
      vecZMod (f (i, none)) + ∑ r : Fin (2 * k), c₁ r • vecZMod (f (i, some r)) =
      vecZMod (f (j, none)) + ∑ r : Fin (2 * k), c₂ r • vecZMod (f (j, some r))
    have hcard_eq : (piece i j c₁ c₂).card = (Finset.univ.filter P).card := by
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact hω
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        refine ⟨e.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply f⟩
        dsimp only [piece, tupleShift, tupleVecs, e, tupleToFlat]
        exact hf
    have hslice : ∀ f : tupleTag k → Assignment (7 * k),
        (Finset.univ.filter fun a : Assignment (7 * k) =>
          P (Function.update f (i, none) a)).card ≤ 1 := by
      intro f
      refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ => ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      have hne_ir : ∀ r : Fin (2 * k), ((i, some r) : tupleTag k) ≠ (i, none) := fun r h => by
        cases (Prod.ext_iff.mp h).2
      have hne_j : ((j, none) : tupleTag k) ≠ (i, none) := fun h =>
        hij (Prod.ext_iff.mp h).1.symm
      have hne_jr : ∀ r : Fin (2 * k), ((j, some r) : tupleTag k) ≠ (i, none) := fun r h => by
        cases (Prod.ext_iff.mp h).2
      rw [Function.update_self] at ha₁ ha₂
      simp_rw [Function.update_of_ne (hne_ir _), Function.update_of_ne hne_j,
        Function.update_of_ne (hne_jr _)] at ha₁ ha₂
      have hsum_eq : vecZMod a₁ + ∑ r : Fin (2 * k), c₁ r • vecZMod (f (i, some r)) =
          vecZMod a₂ + ∑ r : Fin (2 * k), c₁ r • vecZMod (f (i, some r)) :=
        ha₁.trans ha₂.symm
      exact vecZMod_injective _ (add_right_cancel hsum_eq)
    have hpi := pi_coord_card_le (fun _ : tupleTag k => Assignment (7 * k)) (i, none) P 1 hslice
    rw [hcard_eq]
    simpa [N, card_subspaceTuple, card_assignment] using hpi
  have huni : (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ i j : Fin (2 ^ k), i ≠ j → ∀ x : Assignment (7 * k),
        ¬ (inTupleAffine ω i x ∧ inTupleAffine ω j x)).card ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2),
        ∑ c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2), (piece p.1 p.2 c.1 c.2).card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
  calc (Finset.univ.filter fun ω : SubspaceTuple k =>
          ¬ ∀ i j : Fin (2 ^ k), i ≠ j → ∀ x : Assignment (7 * k),
            ¬ (inTupleAffine ω i x ∧ inTupleAffine ω j x)).card * 2 ^ (7 * k)
      ≤ (∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2),
          ∑ c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2),
            (piece p.1 p.2 c.1 c.2).card) * 2 ^ (7 * k) := Nat.mul_le_mul_right _ huni
    _ = ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2),
          ∑ c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2),
            (piece p.1 p.2 c.1 c.2).card * 2 ^ (7 * k) := by
          simp only [Finset.sum_mul]
    _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2),
          ∑ _c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2), N := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun c _ => ?_
          exact hpiece p.1 p.2 (Finset.mem_filter.mp hp).2 c.1 c.2
    _ ≤ (2 ^ k * 2 ^ k) * (2 ^ (2 * k) * 2 ^ (2 * k)) * N := by
          have hp_le : (Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2)).card ≤
              2 ^ k * 2 ^ k :=
            (Finset.card_filter_le _ _).trans (by simp)
          have hc_eq : (Finset.univ : Finset ((Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2))).card =
              2 ^ (2 * k) * 2 ^ (2 * k) := by
            simp [ZMod.card]
          simp only [Finset.sum_const, nsmul_eq_mul, hc_eq]
          calc (Finset.univ.filter fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2).card *
                  (2 ^ (2 * k) * 2 ^ (2 * k) * N)
              ≤ (2 ^ k * 2 ^ k) * (2 ^ (2 * k) * 2 ^ (2 * k) * N) :=
                  Nat.mul_le_mul_right _ hp_le
            _ = (2 ^ k * 2 ^ k) * (2 ^ (2 * k) * 2 ^ (2 * k)) * N := by ring
    _ = 2 ^ (6 * k) * N := by
          have hexp : 2 ^ k * 2 ^ k * (2 ^ (2 * k) * 2 ^ (2 * k)) = 2 ^ (6 * k) := by
            simp only [← pow_add]; congr 1; omega
          rw [hexp]

private theorem badC_card_bound (k : Nat) :
    (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ i j : Fin (2 ^ k), i ≠ j → tupleSubspace ω i ⊓ tupleSubspace ω j = ⊥).card *
      2 ^ (7 * k) ≤ 2 ^ (6 * k) * Fintype.card (SubspaceTuple k) := by
  let e := tupleToFlat k
  let N := Fintype.card (SubspaceTuple k)
  let piece (i j : Fin (2 ^ k)) (c₁ c₂ : Fin (2 * k) → ZMod 2) : Finset (SubspaceTuple k) :=
    Finset.univ.filter fun ω =>
      ∑ r : Fin (2 * k), c₁ r • vecZMod (tupleVecs ω i r) =
      ∑ r : Fin (2 * k), c₂ r • vecZMod (tupleVecs ω j r)
  have hcover : (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ i j : Fin (2 ^ k), i ≠ j → tupleSubspace ω i ⊓ tupleSubspace ω j = ⊥) ⊆
      (Finset.univ.filter fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2).biUnion fun p =>
        (Finset.univ.filter fun c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2) =>
          c.1 ≠ 0).biUnion fun c =>
            piece p.1 p.2 c.1 c.2 := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hω
    obtain ⟨i, j, hij, hne_bot⟩ := hω
    have hnz_exists : ∃ z, z ∈ tupleSubspace ω i ⊓ tupleSubspace ω j ∧ z ≠ 0 := by
      by_contra hnone
      apply hne_bot
      rw [eq_bot_iff]
      intro z hz
      by_contra hznz
      exact hnone ⟨z, hz, hznz⟩
    obtain ⟨z, ⟨hzi, hzj⟩, hznz⟩ := hnz_exists
    obtain ⟨c₁, hc₁⟩ := (mem_span_range_iff_exists_coeffs (tupleVecs ω i) z).mp hzi
    obtain ⟨c₂, hc₂⟩ := (mem_span_range_iff_exists_coeffs (tupleVecs ω j) z).mp hzj
    have hc₁_nz : c₁ ≠ 0 := by
      intro h0; apply hznz; rw [hc₁, h0]; simp
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_biUnion.mpr ⟨(c₁, c₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁_nz⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hc₁.symm.trans hc₂⟩⟩⟩
  have hpiece : ∀ i j : Fin (2 ^ k), i ≠ j →
      ∀ c₁ c₂ : Fin (2 * k) → ZMod 2, c₁ ≠ 0 → (piece i j c₁ c₂).card * 2 ^ (7 * k) ≤ N := by
    intro i j hij c₁ c₂ hc₁_nz
    have hex_r : ∃ r₀ : Fin (2 * k), c₁ r₀ ≠ 0 := by
      by_contra hnone; apply hc₁_nz; funext r; by_contra hnr; exact hnone ⟨r, hnr⟩
    obtain ⟨r₀, hr₀⟩ := hex_r
    have hr₀1 : c₁ r₀ = 1 := by
      have hlt := ZMod.val_lt (c₁ r₀)
      have hv : (c₁ r₀).val ≠ 0 := fun h0 => hr₀ (by rw [← ZMod.natCast_zmod_val (c₁ r₀), h0]; simp)
      have hv1 : (c₁ r₀).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (c₁ r₀), hv1]; simp
    let P : (tupleTag k → Assignment (7 * k)) → Prop := fun f =>
      ∑ r : Fin (2 * k), c₁ r • vecZMod (f (i, some r)) =
      ∑ r : Fin (2 * k), c₂ r • vecZMod (f (j, some r))
    have hcard_eq : (piece i j c₁ c₂).card = (Finset.univ.filter P).card := by
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact hω
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        refine ⟨e.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply f⟩
        dsimp only [piece, tupleVecs, e, tupleToFlat]
        exact hf
    have hslice : ∀ f : tupleTag k → Assignment (7 * k),
        (Finset.univ.filter fun a : Assignment (7 * k) =>
          P (Function.update f (i, some r₀) a)).card ≤ 1 := by
      intro f
      refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ => ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      have hne_j : ∀ r : Fin (2 * k), ((j, some r) : tupleTag k) ≠ (i, some r₀) := fun r h =>
        hij (Prod.ext_iff.mp h).1.symm
      have hne_i : ∀ r : Fin (2 * k), r ≠ r₀ → ((i, some r) : tupleTag k) ≠ (i, some r₀) := fun r hr h =>
        hr (Option.some.inj (Prod.ext_iff.mp h).2)
      have hsplit1 : (∑ r : Fin (2 * k), c₁ r • vecZMod (Function.update f (i, some r₀) a₁ (i, some r))) =
          vecZMod a₁ + ∑ r ∈ Finset.univ.erase r₀, c₁ r • vecZMod (f (i, some r)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), Function.update_self, hr₀1, one_smul]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Function.update_of_ne (hne_i r (Finset.mem_erase.mp hr).1)]
      have hsplit2 : (∑ r : Fin (2 * k), c₁ r • vecZMod (Function.update f (i, some r₀) a₂ (i, some r))) =
          vecZMod a₂ + ∑ r ∈ Finset.univ.erase r₀, c₁ r • vecZMod (f (i, some r)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), Function.update_self, hr₀1, one_smul]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Function.update_of_ne (hne_i r (Finset.mem_erase.mp hr).1)]
      have hrhs1 : (∑ r : Fin (2 * k), c₂ r • vecZMod (Function.update f (i, some r₀) a₁ (j, some r))) =
          ∑ r : Fin (2 * k), c₂ r • vecZMod (f (j, some r)) :=
        Finset.sum_congr rfl fun r _ => by rw [Function.update_of_ne (hne_j r)]
      have hrhs2 : (∑ r : Fin (2 * k), c₂ r • vecZMod (Function.update f (i, some r₀) a₂ (j, some r))) =
          ∑ r : Fin (2 * k), c₂ r • vecZMod (f (j, some r)) :=
        Finset.sum_congr rfl fun r _ => by rw [Function.update_of_ne (hne_j r)]
      rw [hsplit1, hrhs1] at ha₁
      rw [hsplit2, hrhs2] at ha₂
      exact vecZMod_injective _ (add_right_cancel (ha₁.trans ha₂.symm))
    have hpi := pi_coord_card_le (fun _ : tupleTag k => Assignment (7 * k)) (i, some r₀) P 1 hslice
    rw [hcard_eq]
    simpa [N, card_subspaceTuple, card_assignment] using hpi
  have huni : (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ i j : Fin (2 ^ k), i ≠ j → tupleSubspace ω i ⊓ tupleSubspace ω j = ⊥).card ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2),
        ∑ c ∈ Finset.univ.filter (fun c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2) => c.1 ≠ 0),
          (piece p.1 p.2 c.1 c.2).card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
  calc (Finset.univ.filter fun ω : SubspaceTuple k =>
          ¬ ∀ i j : Fin (2 ^ k), i ≠ j → tupleSubspace ω i ⊓ tupleSubspace ω j = ⊥).card * 2 ^ (7 * k)
      ≤ (∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2),
          ∑ c ∈ Finset.univ.filter (fun c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2) => c.1 ≠ 0),
            (piece p.1 p.2 c.1 c.2).card) * 2 ^ (7 * k) := Nat.mul_le_mul_right _ huni
    _ = ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2),
          ∑ c ∈ Finset.univ.filter (fun c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2) => c.1 ≠ 0),
            (piece p.1 p.2 c.1 c.2).card * 2 ^ (7 * k) := by
          simp only [Finset.sum_mul]
    _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2),
          ∑ _c ∈ Finset.univ.filter (fun c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2) => c.1 ≠ 0), N := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun c hc => ?_
          exact hpiece p.1 p.2 (Finset.mem_filter.mp hp).2 c.1 c.2 (Finset.mem_filter.mp hc).2
    _ ≤ (2 ^ k * 2 ^ k) * (2 ^ (2 * k) * 2 ^ (2 * k)) * N := by
          have hp_le : (Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2)).card ≤
              2 ^ k * 2 ^ k :=
            (Finset.card_filter_le _ _).trans (by simp)
          have hc_le : (Finset.univ.filter fun c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2) =>
              c.1 ≠ 0).card ≤ 2 ^ (2 * k) * 2 ^ (2 * k) :=
            (Finset.card_filter_le _ _).trans (by simp [ZMod.card])
          simp only [Finset.sum_const, smul_eq_mul]
          calc (Finset.univ.filter fun p : Fin (2 ^ k) × Fin (2 ^ k) => p.1 ≠ p.2).card *
                  ((Finset.univ.filter fun c : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2) =>
                    c.1 ≠ 0).card * N)
              ≤ (2 ^ k * 2 ^ k) * ((2 ^ (2 * k) * 2 ^ (2 * k)) * N) :=
                  Nat.mul_le_mul hp_le (Nat.mul_le_mul_right N hc_le)
            _ = (2 ^ k * 2 ^ k) * (2 ^ (2 * k) * 2 ^ (2 * k)) * N := by ring
    _ = 2 ^ (6 * k) * N := by
          have hexp : 2 ^ k * 2 ^ k * (2 ^ (2 * k) * 2 ^ (2 * k)) = 2 ^ (6 * k) := by
            simp only [← pow_add]; congr 1; omega
          rw [hexp]

private theorem orth_half_card {m : Nat} (v : Fin m → ZMod 2) (hv : v ≠ 0) :
    2 * (Finset.univ.filter fun w : Assignment m => dotProduct v (vecZMod w) = 0).card ≤ 2 ^ m := by
  classical
  have hex : ∃ p : Fin m, v p ≠ 0 := by
    by_contra hnone; apply hv; funext p; by_contra hnp; exact hnone ⟨p, hnp⟩
  obtain ⟨p, hp⟩ := hex
  have hp1 : v p = 1 := by
    have hlt := ZMod.val_lt (v p)
    have hv0 : (v p).val ≠ 0 := fun h0 => hp (by rw [← ZMod.natCast_zmod_val (v p), h0]; simp)
    have hv1 : (v p).val = 1 := by omega
    rw [← ZMod.natCast_zmod_val (v p), hv1]; simp
  let flip : Assignment m → Assignment m := fun w q => if q = p then !w q else w q
  let S₀ := Finset.univ.filter fun w : Assignment m => dotProduct v (vecZMod w) = 0
  let S₁ := Finset.univ.filter fun w : Assignment m => dotProduct v (vecZMod w) ≠ 0
  have hflip_dot : ∀ w : Assignment m, dotProduct v (vecZMod (flip w)) = dotProduct v (vecZMod w) + 1 := by
    intro w
    dsimp only [dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    have hrest : ∑ q ∈ Finset.univ.erase p, v q * vecZMod (flip w) q =
        ∑ q ∈ Finset.univ.erase p, v q * vecZMod w q := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hnq : q ≠ p := (Finset.mem_erase.mp hq).1
      dsimp only [flip, vecZMod]
      simp [hnq]
    have hhead : v p * vecZMod (flip w) p = v p * vecZMod w p + 1 := by
      have hfp : flip w p = !w p := by simp [flip]
      dsimp only [vecZMod]
      rw [hfp, hp1, one_mul, one_mul]
      cases w p
      · simp
      · simp [CharTwo.add_self_eq_zero]
    rw [hrest, hhead]
    ring
  have hcard_le : S₀.card ≤ S₁.card := by
    refine Finset.card_le_card_of_injOn flip ?_ ?_
    · intro w hw
      simp only [S₀, S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [hflip_dot w, hw, zero_add]
      exact one_ne_zero
    · intro w₁ _ w₂ _ h
      funext q
      have hq := congrFun h q
      dsimp only [flip] at hq
      by_cases hqp : q = p
      · simp only [hqp, ↓reduceIte] at hq
        have hbw : w₁ p = w₂ p := by cases h1 : w₁ p <;> cases h2 : w₂ p <;> simp_all
        subst hqp
        exact hbw
      · simpa [hqp] using hq
  have hsum : S₀.card + S₁.card = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint, ← card_assignment m]
    · congr 1
      ext w
      simp [S₀, S₁, Classical.em]
    · rw [Finset.disjoint_left]
      intro w hw0 hw1
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hw0 hw1
      exact hw1 hw0
  change 2 * S₀.card ≤ 2 ^ m
  omega

private theorem badD_card_bound (k : Nat) :
    (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ v : Fin (7 * k) → ZMod 2, v ≠ 0 →
        (Finset.univ.filter fun i : Fin (2 ^ k) =>
          v ∈ orthComp (tupleSubspace ω i)).card ≤ 7).card *
      2 ^ k < Fintype.card (SubspaceTuple k) := by
  let e := tupleToFlat k
  let N := Fintype.card (SubspaceTuple k)
  let piece (v : Fin (7 * k) → ZMod 2) (T : Finset (Fin (2 ^ k))) : Finset (SubspaceTuple k) :=
    Finset.univ.filter fun ω => ∀ i ∈ T, ∀ r : Fin (2 * k), dotProduct v (vecZMod (tupleVecs ω i r)) = 0
  have hcover : (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ v : Fin (7 * k) → ZMod 2, v ≠ 0 →
        (Finset.univ.filter fun i : Fin (2 ^ k) =>
          v ∈ orthComp (tupleSubspace ω i)).card ≤ 7) ⊆
      (Finset.univ.filter fun v : Fin (7 * k) → ZMod 2 => v ≠ 0).biUnion fun v =>
        (Finset.univ.powersetCard 8 : Finset (Finset (Fin (2 ^ k)))).biUnion fun T =>
          piece v T := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hω
    obtain ⟨v, hv, hgt⟩ := hω
    let F := Finset.univ.filter fun i : Fin (2 ^ k) => v ∈ orthComp (tupleSubspace ω i)
    have hgt' : 8 ≤ F.card := hgt
    obtain ⟨T, hTF, hTcard⟩ := Finset.exists_subset_card_eq hgt'
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
      Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, ?_⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hiT r => ?_⟩
    have hiF : i ∈ F := hTF hiT
    rw [Finset.mem_filter] at hiF
    exact hiF.2 (vecZMod (tupleVecs ω i r)) (Submodule.subset_span ⟨r, rfl⟩)
  have hpiece : ∀ v : Fin (7 * k) → ZMod 2, v ≠ 0 →
      ∀ T ∈ (Finset.univ.powersetCard 8 : Finset (Finset (Fin (2 ^ k)))),
        2 ^ (16 * k) * (piece v T).card ≤ N := by
    intro v hv T hT
    have hT8 : T.card = 8 := (Finset.mem_powersetCard.mp hT).2
    let J : Finset (tupleTag k) := T.biUnion fun i => Finset.univ.map ⟨fun r => (i, some r), fun r₁ r₂ h =>
      Option.some.inj (Prod.ext_iff.mp h).2⟩
    have hJ_card : J.card = 16 * k := by
      rw [Finset.card_biUnion]
      · simp [hT8]; ring
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_map.mp hp₁ with ⟨r₁, _, rfl⟩
        rcases Finset.mem_map.mp hp₂ with ⟨r₂, _, h2⟩
        exact hne (Prod.ext_iff.mp h2).1.symm
    let S : tupleTag k → Finset (Assignment (7 * k)) := fun _ =>
      Finset.univ.filter fun w : Assignment (7 * k) => dotProduct v (vecZMod w) = 0
    have hS : ∀ p : tupleTag k, 2 * (S p).card ≤ Fintype.card (Assignment (7 * k)) := fun _ => by
      rw [card_assignment]; exact orth_half_card v hv
    have hcard_eq : (piece v T).card =
        (Finset.univ.filter fun f : tupleTag k → Assignment (7 * k) => ∀ p ∈ J, f p ∈ S p).card := by
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨i, hiT, hp'⟩
        rcases Finset.mem_map.mp hp' with ⟨r, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω i hiT r⟩
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        refine ⟨e.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hiT r => ?_⟩, e.apply_symm_apply f⟩
        have hmemJ : (i, some r) ∈ J := Finset.mem_biUnion.mpr ⟨i, hiT, Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
        have hmemS := hf (i, some r) hmemJ
        rw [Finset.mem_filter] at hmemS
        dsimp only [tupleVecs, e, tupleToFlat]
        exact hmemS.2
    have hsub := pi_subset_coord_card_le (fun _ : tupleTag k => Assignment (7 * k)) S hS J
    rw [hJ_card, ← card_subspaceTuple] at hsub
    refine le_trans (Nat.mul_le_mul_left (2 ^ (16 * k)) ?_) hsub
    rw [hcard_eq]
    refine Finset.card_le_card_of_injOn (fun f => f) (fun f hf => ?_) (fun _ _ _ _ h => h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hf
  have hv_card_lt : (Finset.univ.filter fun v : Fin (7 * k) → ZMod 2 => v ≠ 0).card < 2 ^ (7 * k) := by
    have hne0 : (0 : Fin (7 * k) → ZMod 2) ∈ (Finset.univ : Finset (Fin (7 * k) → ZMod 2)) := Finset.mem_univ _
    have hsub : (Finset.univ.filter fun v : Fin (7 * k) → ZMod 2 => v ≠ 0) ⊂
        (Finset.univ : Finset (Fin (7 * k) → ZMod 2)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have h0 : (0 : Fin (7 * k) → ZMod 2) ∈ Finset.univ.filter (fun v : Fin (7 * k) → ZMod 2 => v ≠ 0) := by
        rw [heq]; exact Finset.mem_univ _
      simp at h0
    have hlt := Finset.card_lt_card hsub
    simpa [ZMod.card] using hlt
  have hT_card_le : (Finset.univ.powersetCard 8 : Finset (Finset (Fin (2 ^ k)))).card ≤ 2 ^ (8 * k) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc Nat.choose (2 ^ k) 8 ≤ (2 ^ k) ^ 8 := Nat.choose_le_pow (2 ^ k) 8
      _ = 2 ^ (8 * k) := by rw [← pow_mul]; ring_nf
  have huni : (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ v : Fin (7 * k) → ZMod 2, v ≠ 0 →
        (Finset.univ.filter fun i : Fin (2 ^ k) =>
          v ∈ orthComp (tupleSubspace ω i)).card ≤ 7).card ≤
      ∑ v ∈ Finset.univ.filter (fun v : Fin (7 * k) → ZMod 2 => v ≠ 0),
        ∑ T ∈ (Finset.univ.powersetCard 8 : Finset (Finset (Fin (2 ^ k)))), (piece v T).card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
  have hN_pos : 0 < N := card_subspaceTuple_pos k
  have h16 : 2 ^ (16 * k) * (Finset.univ.filter fun ω : SubspaceTuple k =>
      ¬ ∀ v : Fin (7 * k) → ZMod 2, v ≠ 0 →
        (Finset.univ.filter fun i : Fin (2 ^ k) =>
          v ∈ orthComp (tupleSubspace ω i)).card ≤ 7).card < 2 ^ (15 * k) * N := by
    calc 2 ^ (16 * k) * (Finset.univ.filter fun ω : SubspaceTuple k =>
            ¬ ∀ v : Fin (7 * k) → ZMod 2, v ≠ 0 →
              (Finset.univ.filter fun i : Fin (2 ^ k) =>
                v ∈ orthComp (tupleSubspace ω i)).card ≤ 7).card
        ≤ 2 ^ (16 * k) *
            ∑ v ∈ Finset.univ.filter (fun v : Fin (7 * k) → ZMod 2 => v ≠ 0),
              ∑ T ∈ (Finset.univ.powersetCard 8 : Finset (Finset (Fin (2 ^ k)))), (piece v T).card :=
            Nat.mul_le_mul_left _ huni
      _ = ∑ v ∈ Finset.univ.filter (fun v : Fin (7 * k) → ZMod 2 => v ≠ 0),
            ∑ T ∈ (Finset.univ.powersetCard 8 : Finset (Finset (Fin (2 ^ k)))),
              2 ^ (16 * k) * (piece v T).card := by
            simp only [Finset.mul_sum]
      _ ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin (7 * k) → ZMod 2 => v ≠ 0),
            ∑ _T ∈ (Finset.univ.powersetCard 8 : Finset (Finset (Fin (2 ^ k)))), N := by
            refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun T hT => ?_
            exact hpiece v (Finset.mem_filter.mp hv).2 T hT
      _ = (Finset.univ.filter fun v : Fin (7 * k) → ZMod 2 => v ≠ 0).card *
            ((Finset.univ.powersetCard 8 : Finset (Finset (Fin (2 ^ k)))).card * N) := by
            simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ (Finset.univ.filter fun v : Fin (7 * k) → ZMod 2 => v ≠ 0).card * (2 ^ (8 * k) * N) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right N hT_card_le)
      _ < 2 ^ (7 * k) * (2 ^ (8 * k) * N) :=
            Nat.mul_lt_mul_of_pos_right hv_card_lt (Nat.mul_pos (pow_pos (by decide) _) hN_pos)
      _ = 2 ^ (15 * k) * N := by
            have hexp : 2 ^ (7 * k) * 2 ^ (8 * k) = 2 ^ (15 * k) := by
              rw [← pow_add]; congr 1; omega
            rw [← mul_assoc, hexp]
  have h16eq : 2 ^ (16 * k) = 2 ^ (15 * k) * 2 ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [h16eq, mul_assoc] at h16
  rw [mul_comm (2 ^ k)] at h16
  exact Nat.lt_of_mul_lt_mul_left h16

/-- **`Lemma 2.3` (`Lemma 3.4` in arXiv v2) via Pure `Finset` Counting (`k ≥ 3`):**
For every `k ≥ 3`, strictly fewer than `|SubspaceTuple k|` configurations violate any of (a)–(d),
establishing existence of a `GoodSubspaceTuple ω` without measure theory. -/
theorem lemma2_3_exists_goodSubspaceTuple {k : Nat} (hk : 3 ≤ k) :
    ∃ ω : SubspaceTuple k, GoodSubspaceTuple ω := by
  let badA := Finset.univ.filter fun ω : SubspaceTuple k =>
    ¬ ∀ i : Fin (2 ^ k), LinearIndependent (ZMod 2) (fun r => vecZMod (tupleVecs ω i r))
  let badB := Finset.univ.filter fun ω : SubspaceTuple k =>
    ¬ ∀ i j : Fin (2 ^ k), i ≠ j → ∀ x : Assignment (7 * k),
      ¬ (inTupleAffine ω i x ∧ inTupleAffine ω j x)
  let badC := Finset.univ.filter fun ω : SubspaceTuple k =>
    ¬ ∀ i j : Fin (2 ^ k), i ≠ j → tupleSubspace ω i ⊓ tupleSubspace ω j = ⊥
  let badD := Finset.univ.filter fun ω : SubspaceTuple k =>
    ¬ ∀ v : Fin (7 * k) → ZMod 2, v ≠ 0 →
      (Finset.univ.filter fun i : Fin (2 ^ k) => v ∈ orthComp (tupleSubspace ω i)).card ≤ 7
  let N := Fintype.card (SubspaceTuple k)
  have hA : badA.card * 2 ^ k ≤ N := by
    have h := badA_card_bound k
    have h7 : 2 ^ (7 * k) = 2 ^ (3 * k) * 2 ^ (4 * k) := by rw [← pow_add]; congr 1; omega
    have h3 : 2 ^ k * 2 ^ (2 * k) = 2 ^ (3 * k) := by rw [← pow_add]; congr 1; omega
    rw [h3, h7] at h
    have hle4 : badA.card * 2 ^ (4 * k) ≤ N := by
      have : 2 ^ (3 * k) * (badA.card * 2 ^ (4 * k)) ≤ 2 ^ (3 * k) * N := by
        calc 2 ^ (3 * k) * (badA.card * 2 ^ (4 * k))
            = badA.card * (2 ^ (3 * k) * 2 ^ (4 * k)) := by ring
          _ ≤ 2 ^ (3 * k) * N := h
      exact Nat.le_of_mul_le_mul_left this (pow_pos (by norm_num) _)
    calc badA.card * 2 ^ k ≤ badA.card * 2 ^ (4 * k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ N := hle4
  have hB : badB.card * 2 ^ k ≤ N := by
    have h := badB_card_bound k
    have h7 : 2 ^ (7 * k) = 2 ^ (6 * k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
    rw [h7] at h
    have : 2 ^ (6 * k) * (badB.card * 2 ^ k) ≤ 2 ^ (6 * k) * N := by
      calc 2 ^ (6 * k) * (badB.card * 2 ^ k)
          = badB.card * (2 ^ (6 * k) * 2 ^ k) := by ring
        _ ≤ 2 ^ (6 * k) * N := h
    exact Nat.le_of_mul_le_mul_left this (pow_pos (by norm_num) _)
  have hC : badC.card * 2 ^ k ≤ N := by
    have h := badC_card_bound k
    have h7 : 2 ^ (7 * k) = 2 ^ (6 * k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
    rw [h7] at h
    have : 2 ^ (6 * k) * (badC.card * 2 ^ k) ≤ 2 ^ (6 * k) * N := by
      calc 2 ^ (6 * k) * (badC.card * 2 ^ k)
          = badC.card * (2 ^ (6 * k) * 2 ^ k) := by ring
        _ ≤ 2 ^ (6 * k) * N := h
    exact Nat.le_of_mul_le_mul_left this (pow_pos (by norm_num) _)
  have hD : badD.card * 2 ^ k < N := badD_card_bound k
  have hsum : (badA ∪ badB ∪ badC ∪ badD).card * 2 ^ k < 4 * N := by
    have hle : (badA ∪ badB ∪ badC ∪ badD).card ≤
        badA.card + badB.card + badC.card + badD.card := by
      have h1 := Finset.card_union_le (badA ∪ badB ∪ badC) badD
      have h2 := Finset.card_union_le (badA ∪ badB) badC
      have h3 := Finset.card_union_le badA badB
      omega
    calc (badA ∪ badB ∪ badC ∪ badD).card * 2 ^ k
        ≤ (badA.card + badB.card + badC.card + badD.card) * 2 ^ k := Nat.mul_le_mul_right _ hle
      _ = badA.card * 2 ^ k + badB.card * 2 ^ k + badC.card * 2 ^ k + badD.card * 2 ^ k := by ring
      _ < N + N + N + N := by omega
      _ = 4 * N := by ring
  have h4le : 4 * N ≤ 2 ^ k * N := Nat.mul_le_mul_right N
    (le_trans (by norm_num : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hk))
  have hlt_univ : (badA ∪ badB ∪ badC ∪ badD).card < N := by
    rw [mul_comm (2 ^ k) N] at h4le
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hsum h4le)
  have hne_univ : badA ∪ badB ∪ badC ∪ badD ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ] at hlt_univ
    exact Nat.lt_irrefl _ hlt_univ
  have hex : ∃ ω : SubspaceTuple k, ω ∉ badA ∪ badB ∪ badC ∪ badD := by
    by_contra hnone
    apply hne_univ
    ext ω
    simp only [Finset.mem_univ, iff_true]
    by_contra hnot
    exact hnone ⟨ω, hnot⟩
  obtain ⟨ω, hω⟩ := hex
  simp only [Finset.mem_union, not_or] at hω
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · by_contra h; exact hω.1.1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · by_contra h; exact hω.1.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · by_contra h; exact hω.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · by_contra h; exact hω.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- Guard witness for `Lemma 2.3`: the union-bound factor `4 < 2^k` fails at `k = 1` (`4 ≥ 2`)
and `k = 2` (`4 ≥ 4`), and holds strictly for every `k ≥ 3`. -/
theorem lemma2_3_parameter_guard_sharp :
    ¬ (4 < 2 ^ 1) ∧ ¬ (4 < 2 ^ 2) ∧ ∀ k : Nat, 3 ≤ k → 4 < 2 ^ k := by
  refine ⟨by norm_num, by norm_num, fun k hk => ?_⟩
  exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hk)

/-! ## Section 4: Subspace Addressing Function, `Claim 2.4–2.6`, & `Theorem 1.3 / 2.1 / 3.1` -/

/-- The subspace-addressing Boolean function `f : Assignment (7k + 2^k) → Bool`:
returns `y_i` when `x ∈ A_i = V_i + a_i` (disjoint across `i`) and `false` (`+1`) otherwise. -/
noncomputable def subspaceAddrFn {k : Nat} (ω : SubspaceTuple k)
    (z : Assignment (7 * k + 2 ^ k)) : Bool :=
  decide (∃ i : Fin (2 ^ k), inTupleAffine ω i (splitX z) ∧ splitY z i = true)

/-- Exact signed algebraic decomposition of `subspaceAddrFn` for any `GoodSubspaceTuple`:
`f_±(x, y) = 1 + ∑_{i < 2^k} 1_{A_i}(x) · ((-1)^{y_i} - 1)`. -/
theorem boolSign_subspaceAddrFn_eq {k : Nat} {ω : SubspaceTuple k} (hω : GoodSubspaceTuple ω)
    (z : Assignment (7 * k + 2 ^ k)) :
    boolSign ℚ (subspaceAddrFn ω) z =
      1 + ∑ i : Fin (2 ^ k),
        affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i) (splitX z) *
          (walshSignF ℚ (splitY z i) - 1) := by
  classical
  by_cases hex : ∃ i₀ : Fin (2 ^ k), inTupleAffine ω i₀ (splitX z)
  · obtain ⟨i₀, hi₀⟩ := hex
    have huniq : ∀ j : Fin (2 ^ k), inTupleAffine ω j (splitX z) → j = i₀ := by
      intro j hj
      by_contra hne
      exact hω.disjoint_affine j i₀ hne (splitX z) ⟨hj, hi₀⟩
    have hbool : subspaceAddrFn ω z = splitY z i₀ := by
      dsimp only [subspaceAddrFn]
      cases hy : splitY z i₀ with
      | true =>
          rw [decide_eq_true_iff]
          exact ⟨i₀, hi₀, hy⟩
      | false =>
          rw [decide_eq_false_iff_not]
          rintro ⟨j, hj, hyj⟩
          rw [huniq j hj, hy] at hyj
          cases hyj
    have hsum : (∑ i : Fin (2 ^ k),
        affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i) (splitX z) *
          (walshSignF ℚ (splitY z i) - 1)) =
        walshSignF ℚ (splitY z i₀) - 1 := by
      rw [Finset.sum_eq_single i₀]
      · have h1 : affineInd (7 * k) (tupleSubspace ω i₀) (tupleShift ω i₀) (splitX z) = 1 := by
          dsimp only [affineInd]
          split_ifs with h'
          · rfl
          · exact False.elim (h' hi₀)
        rw [h1, one_mul]
      · intro j _ hne
        have hnot : ¬ inTupleAffine ω j (splitX z) := fun hj => hne (huniq j hj)
        have h0 : affineInd (7 * k) (tupleSubspace ω j) (tupleShift ω j) (splitX z) = 0 := by
          dsimp only [affineInd]
          split_ifs with h'
          · exact False.elim (hnot h')
          · rfl
        rw [h0, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
    dsimp only [boolSign]
    rw [hbool, hsum]
    ring
  · have hbool : subspaceAddrFn ω z = false := by
      dsimp only [subspaceAddrFn]
      rw [decide_eq_false_iff_not]
      rintro ⟨i, hi, _⟩
      exact hex ⟨i, hi⟩
    have hsum : (∑ i : Fin (2 ^ k),
        affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i) (splitX z) *
          (walshSignF ℚ (splitY z i) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i) (splitX z) = 0 := by
        dsimp only [affineInd]
        split_ifs with h'
        · exact False.elim (hex ⟨i, h'⟩)
        · rfl
      rw [h0, zero_mul]
    dsimp only [boolSign]
    rw [hbool, hsum, add_zero]
    rfl

private theorem fourierCoeff_subspaceAddrFn_eq {k : Nat} {ω : SubspaceTuple k}
    (hω : GoodSubspaceTuple ω) (α : Assignment (7 * k)) (β : Assignment (2 ^ k)) :
    fourierCoeff ℚ (boolSign ℚ (subspaceAddrFn ω)) (joinXY α β) =
      (if α = vecZero (7 * k) ∧ β = vecZero (2 ^ k) then 1 else 0) +
      ∑ i : Fin (2 ^ k),
        ((if β = vecUnit (2 ^ k) i then
            fourierCoeff ℚ (affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i)) α else 0) -
         (if β = vecZero (2 ^ k) then
            fourierCoeff ℚ (affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i)) α else 0)) := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hfn : boolSign ℚ (subspaceAddrFn ω) = fun z =>
      (1 : ℚ) + ∑ i : Fin (2 ^ k),
        (affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i) (splitX z) *
          walshSignF ℚ (splitY z i) -
         affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i) (splitX z)) := by
    funext z
    rw [boolSign_subspaceAddrFn_eq hω z]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hfn, fourierCoeff_add]
  have hconst : fourierCoeff ℚ (fun _ : Assignment (7 * k + 2 ^ k) => (1 : ℚ)) (joinXY α β) =
      if α = vecZero (7 * k) ∧ β = vecZero (2 ^ k) then 1 else 0 := by
    rw [fourierCoeff_const h2 (1 : ℚ) (joinXY α β)]
    have heq : (joinXY α β = vecZero (7 * k + 2 ^ k)) ↔ (α = vecZero (7 * k) ∧ β = vecZero (2 ^ k)) := by
      constructor
      · intro h
        exact ⟨by simpa using congrArg splitX h, by simpa using congrArg splitY h⟩
      · rintro ⟨rfl, rfl⟩; simp
    simp [heq]
  have hsum_fc : ∀ (s : Finset (Fin (2 ^ k)))
      (term : Fin (2 ^ k) → Assignment (7 * k + 2 ^ k) → ℚ),
      fourierCoeff ℚ (fun z => ∑ i ∈ s, term i z) (joinXY α β) =
        ∑ i ∈ s, fourierCoeff ℚ (term i) (joinXY α β) := by
    intro s term
    classical
    induction s using Finset.induction with
    | empty =>
        simp [fourierCoeff_const h2 0]
    | @insert i s hi ih =>
        have hstep : (fun z => ∑ j ∈ insert i s, term j z) =
            fun z => term i z + ∑ j ∈ s, term j z := by
          funext z; exact Finset.sum_insert hi
        rw [hstep, fourierCoeff_add, ih, Finset.sum_insert hi]
  rw [hconst, hsum_fc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fourierCoeff_sub,
    fourierCoeff_liftX_mul_coord h2 (affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i)) i α β,
    fourierCoeff_liftX h2 (affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i)) α β]

/-- **`Claim 2.4` (`Claim 3.5` in arXiv v2):**
Every `(α, e_i)` with `α ∈ V_i^⊥` belongs to `supp(f̂)`, yielding `|supp(f̂)| ≥ 2^{6k}`. -/
theorem claim2_4_fourierSparsity_ge {k : Nat} {ω : SubspaceTuple k} (hω : GoodSubspaceTuple ω) :
    2 ^ (6 * k) ≤ fourierSparsity ℚ (boolSign ℚ (subspaceAddrFn ω)) := by
  classical
  let slice (i : Fin (2 ^ k)) : Finset (Assignment (7 * k + 2 ^ k)) :=
    (Finset.univ.filter fun α : Assignment (7 * k) => vecZMod α ∈ orthComp (tupleSubspace ω i)).image
      (fun α => joinXY α (vecUnit (2 ^ k) i))
  have hsub : Finset.univ.biUnion slice ⊆ fourierSupport ℚ (boolSign ℚ (subspaceAddrFn ω)) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i₀, _, hz_sl⟩
    rcases Finset.mem_image.mp hz_sl with ⟨α, hα, rfl⟩
    rw [Finset.mem_filter] at hα
    rw [mem_fourierSupport, fourierCoeff_subspaceAddrFn_eq hω α (vecUnit (2 ^ k) i₀)]
    have hc0 : (if α = vecZero (7 * k) ∧ vecUnit (2 ^ k) i₀ = vecZero (2 ^ k) then (1 : ℚ) else 0) = 0 := by
      simp [vecUnit_ne_vecZero i₀]
    rw [hc0, zero_add, Finset.sum_eq_single i₀]
    · simp only [↓reduceIte, vecUnit_ne_vecZero i₀, sub_zero]
      exact (fourierCoeff_affineInd_ne_zero_iff (tupleSubspace ω i₀) (tupleShift ω i₀) α).mpr hα.2
    · intro j _ hne
      have hne_u : vecUnit (2 ^ k) i₀ ≠ vecUnit (2 ^ k) j := fun h => hne (vecUnit_injective (2 ^ k) h).symm
      simp [hne_u, vecUnit_ne_vecZero i₀]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
  have hdisj : ∀ i₁ ∈ (Finset.univ : Finset (Fin (2 ^ k))),
      ∀ i₂ ∈ (Finset.univ : Finset (Fin (2 ^ k))), i₁ ≠ i₂ → Disjoint (slice i₁) (slice i₂) := by
    intro i₁ _ i₂ _ hne
    rw [Finset.disjoint_left]
    intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨α₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨α₂, _, heq⟩
    have hy : vecUnit (2 ^ k) i₂ = vecUnit (2 ^ k) i₁ := by
      simpa using congrArg splitY heq
    exact hne (vecUnit_injective (2 ^ k) hy).symm
  have hslice_card : ∀ i : Fin (2 ^ k), (slice i).card = 2 ^ (5 * k) := by
    intro i
    rw [Finset.card_image_of_injective _ (fun α₁ α₂ h => by simpa using congrArg splitX h)]
    have hbij : (Finset.univ.filter fun α : Assignment (7 * k) =>
        vecZMod α ∈ orthComp (tupleSubspace ω i)).card =
        Fintype.card (orthComp (tupleSubspace ω i)) := by
      refine Finset.card_bij (fun α h => ⟨vecZMod α, (Finset.mem_filter.mp h).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro α₁ _ α₂ _ h; exact vecZMod_injective _ (Subtype.ext_iff.mp h)
      · rintro ⟨w, hw⟩ _
        have hw' : vecZMod (zmodToVec w) = w := (vecZModEquiv (7 * k)).right_inv w
        exact ⟨zmodToVec w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [hw'] using hw⟩, by simp [hw']⟩
    rw [hbij, card_orthComp, (hω.dim_eq i).2]
  have hsum_card : (Finset.univ.biUnion slice).card = 2 ^ (6 * k) := by
    rw [Finset.card_biUnion hdisj]
    simp_rw [hslice_card]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← pow_add]
    congr 1
    omega
  exact hsum_card ▸ Finset.card_le_card hsub

-- Canonical `P` set `⋃ i, V_i^⊥ × {0}` in `Assignment (7k + 2^k)`.
private noncomputable def setP {k : Nat} (ω : SubspaceTuple k) : Finset (Assignment (7 * k + 2 ^ k)) :=
  Finset.univ.filter fun z =>
    splitY z = vecZero (2 ^ k) ∧ ∃ i : Fin (2 ^ k), vecZMod (splitX z) ∈ orthComp (tupleSubspace ω i)

-- Canonical `Q` set `⋃ i, V_i^⊥ × {e_i}` in `Assignment (7k + 2^k)`.
private noncomputable def setQ {k : Nat} (ω : SubspaceTuple k) : Finset (Assignment (7 * k + 2 ^ k)) :=
  Finset.univ.filter fun z =>
    ∃ i : Fin (2 ^ k), splitY z = vecUnit (2 ^ k) i ∧ vecZMod (splitX z) ∈ orthComp (tupleSubspace ω i)

private theorem fourierSupport_subspaceAddrFn_subset {k : Nat} {ω : SubspaceTuple k}
    (hω : GoodSubspaceTuple ω) :
    fourierSupport ℚ (boolSign ℚ (subspaceAddrFn ω)) ⊆ setP ω ∪ setQ ω := by
  classical
  intro z hz
  rw [mem_fourierSupport] at hz
  rw [← joinXY_split z, fourierCoeff_subspaceAddrFn_eq hω (splitX z) (splitY z)] at hz
  by_cases h0 : splitY z = vecZero (2 ^ k)
  · apply Finset.mem_union_left
    simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨h0, ?_⟩
    by_cases hx0 : splitX z = vecZero (7 * k)
    · refine ⟨⟨0, pow_pos (by norm_num) k⟩, ?_⟩
      rw [hx0, vecZMod_zero]
      exact Submodule.zero_mem _
    · by_contra hnone
      push Not at hnone
      apply hz
      have hterm0 : ∀ i : Fin (2 ^ k),
          fourierCoeff ℚ (affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i)) (splitX z) = 0 := by
        intro i
        by_contra hc
        exact hnone i ((fourierCoeff_affineInd_ne_zero_iff _ _ _).mp hc)
      simp [hx0, h0, hterm0, fun i => (vecUnit_ne_vecZero i).symm]
  · by_cases hunit : ∃ i₀ : Fin (2 ^ k), splitY z = vecUnit (2 ^ k) i₀
    · obtain ⟨i₀, hi₀⟩ := hunit
      apply Finset.mem_union_right
      simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨i₀, hi₀, ?_⟩
      by_contra hnot
      apply hz
      have hterm_i0 :
          fourierCoeff ℚ (affineInd (7 * k) (tupleSubspace ω i₀) (tupleShift ω i₀)) (splitX z) = 0 := by
        by_contra hc
        exact hnot ((fourierCoeff_affineInd_ne_zero_iff _ _ _).mp hc)
      have hsum0 : (∑ i : Fin (2 ^ k),
          ((if splitY z = vecUnit (2 ^ k) i then
              fourierCoeff ℚ (affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i)) (splitX z) else 0) -
           (if splitY z = vecZero (2 ^ k) then
              fourierCoeff ℚ (affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i)) (splitX z) else 0))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hii₀ : i = i₀
        · subst hii₀; simp [h0, hi₀, hterm_i0]
        · have hne : splitY z ≠ vecUnit (2 ^ k) i := by
            rw [hi₀]; intro h; exact hii₀ (vecUnit_injective (2 ^ k) h).symm
          simp [h0, hne]
      have hite0 : (if splitX z = vecZero (7 * k) ∧ splitY z = vecZero (2 ^ k) then (1 : ℚ) else 0) = 0 := by
        split_ifs with h'
        · exact False.elim (h0 h'.2)
        · rfl
      rw [hite0, zero_add]
      exact hsum0
    · exfalso
      apply hz
      push Not at hunit
      have hsum0 : (∑ i : Fin (2 ^ k),
          ((if splitY z = vecUnit (2 ^ k) i then
              fourierCoeff ℚ (affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i)) (splitX z) else 0) -
           (if splitY z = vecZero (2 ^ k) then
              fourierCoeff ℚ (affineInd (7 * k) (tupleSubspace ω i) (tupleShift ω i)) (splitX z) else 0))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [h0, hunit i]
      have hite0 : (if splitX z = vecZero (7 * k) ∧ splitY z = vecZero (2 ^ k) then (1 : ℚ) else 0) = 0 := by
        split_ifs with h'
        · exact False.elim (h0 h'.2)
        · rfl
      rw [hite0, zero_add]
      exact hsum0

private def evalOnSubspaceLocal {n : Nat} (V : LinearSubspace n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) where
  toFun w :=
    { toFun := fun v => dotProduct w v.1
      map_add' := fun v₁ v₂ => dotProduct_add w v₁.1 v₂.1
      map_smul' := fun c v => dotProduct_smul c w v.1 }
  map_add' w₁ w₂ := by apply LinearMap.ext; intro v; exact add_dotProduct w₁ w₂ v.1
  map_smul' c w := by apply LinearMap.ext; intro v; exact smul_dotProduct c w v.1

private noncomputable def evalPairLinear {n : Nat} (W₁ W₂ : LinearSubspace n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (W₁ →ₗ[ZMod 2] ZMod 2) × (W₂ →ₗ[ZMod 2] ZMod 2) where
  toFun w := (evalOnSubspaceLocal W₁ w, evalOnSubspaceLocal W₂ w)
  map_add' w₁ w₂ := by ext <;> simp
  map_smul' c w := by ext <;> simp

private noncomputable def supDirectEquiv {n : Nat} {W₁ W₂ : LinearSubspace n}
    (hdisj : W₁ ⊓ W₂ = ⊥) :
    (W₁ × W₂) ≃ₗ[ZMod 2] ↥(W₁ ⊔ W₂) where
  toFun p := ⟨p.1.1 + p.2.1, (W₁ ⊔ W₂).add_mem (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩
  invFun v := by
    classical
    let w₁ := Classical.choose (Submodule.mem_sup.mp v.2)
    have hw₁ := Classical.choose_spec (Submodule.mem_sup.mp v.2)
    let w₂ := Classical.choose hw₁.2
    have hw₂ := Classical.choose_spec hw₁.2
    exact (⟨w₁, hw₁.1⟩, ⟨w₂, hw₂.1⟩)
  left_inv p := by
    classical
    rcases p with ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
    have hmem : v₁ + v₂ ∈ W₁ ⊔ W₂ :=
      (W₁ ⊔ W₂).add_mem (Submodule.mem_sup_left hv₁) (Submodule.mem_sup_right hv₂)
    let w₁ := Classical.choose (Submodule.mem_sup.mp hmem)
    have hw₁ := Classical.choose_spec (Submodule.mem_sup.mp hmem)
    let w₂ := Classical.choose hw₁.2
    have hw₂ := Classical.choose_spec hw₁.2
    have hadd : w₁ + w₂ = v₁ + v₂ := hw₂.2
    have hdiff : w₁ - v₁ = v₂ - w₂ := by
      have := congrArg (fun z => z - v₁ - w₂) hadd
      abel_nf at this ⊢
      exact this
    have hmem1 : w₁ - v₁ ∈ W₁ := Submodule.sub_mem _ hw₁.1 hv₁
    have hmem2 : w₁ - v₁ ∈ W₂ := by rw [hdiff]; exact Submodule.sub_mem _ hv₂ hw₂.1
    have h0 : w₁ - v₁ = 0 := by
      have hm : w₁ - v₁ ∈ W₁ ⊓ W₂ := ⟨hmem1, hmem2⟩
      rw [hdisj] at hm
      exact hm
    have hq1 : w₁ = v₁ := sub_eq_zero.mp h0
    have hq2 : w₂ = v₂ := by
      rw [hq1] at hdiff
      have h0' : v₂ - w₂ = 0 := by rw [← hdiff, sub_self]
      exact (sub_eq_zero.mp h0').symm
    exact Prod.ext (Subtype.ext hq1) (Subtype.ext hq2)
  right_inv v := by
    classical
    have hw₁ := Classical.choose_spec (Submodule.mem_sup.mp v.2)
    have hw₂ := Classical.choose_spec hw₁.2
    exact Subtype.ext hw₂.2
  map_add' p₁ p₂ := by ext; dsimp; abel
  map_smul' c p := Subtype.ext (smul_add c p.1.1 p.2.1).symm

private theorem evalPairLinear_surjective {n : Nat} {W₁ W₂ : LinearSubspace n}
    (hdisj : W₁ ⊓ W₂ = ⊥) :
    Function.Surjective (evalPairLinear W₁ W₂) := by
  rintro ⟨φ₁, φ₂⟩
  let dEquiv := supDirectEquiv hdisj
  let φ_pair : (W₁ × W₂) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun p => φ₁ p.1 + φ₂ p.2
      map_add' := fun p₁ p₂ => by simp; ring
      map_smul' := fun c p => by simp; ring }
  let φ_sup : ↥(W₁ ⊔ W₂) →ₗ[ZMod 2] ZMod 2 := φ_pair.comp dEquiv.symm.toLinearMap
  obtain ⟨U, hU⟩ := (W₁ ⊔ W₂).exists_isCompl
  let proj : (Fin n → ZMod 2) →ₗ[ZMod 2] ↥(W₁ ⊔ W₂) := (W₁ ⊔ W₂).projectionOnto U hU
  let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ_sup.comp proj
  let w : Fin n → ZMod 2 := (dotDualEquiv n).symm ψ
  refine ⟨w, ?_⟩
  have heval_on_sup : ∀ v : ↥(W₁ ⊔ W₂), dotProduct w v.1 = φ_sup v := by
    intro v
    have heq : dotDualEquiv n w v.1 = ψ v.1 := by
      dsimp only [w]
      rw [(dotDualEquiv n).apply_symm_apply ψ]
    change dotDualEquiv n w v.1 = _
    rw [heq]
    dsimp only [ψ, LinearMap.comp_apply, proj]
    congr 1
    exact Submodule.projectionOnto_apply_left hU v
  ext x
  · have h := heval_on_sup ⟨x.1, Submodule.mem_sup_left x.2⟩
    have hd : dEquiv.symm ⟨x.1, Submodule.mem_sup_left x.2⟩ = (x, 0) := by
      apply dEquiv.injective
      rw [dEquiv.apply_symm_apply]
      exact Subtype.ext (add_zero x.1).symm
    change dotProduct w x.1 = φ₁ x
    rw [h]
    dsimp only [φ_sup, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, φ_pair,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [hd]
    simp
  · have h := heval_on_sup ⟨x.1, Submodule.mem_sup_right x.2⟩
    have hd : dEquiv.symm ⟨x.1, Submodule.mem_sup_right x.2⟩ = (0, x) := by
      apply dEquiv.injective
      rw [dEquiv.apply_symm_apply]
      exact Subtype.ext (zero_add x.1).symm
    change dotProduct w x.1 = φ₂ x
    rw [h]
    dsimp only [φ_sup, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, φ_pair,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [hd]
    simp

/-- **`Claim 2.5` (`Claim 3.6` in arXiv v2):**
If `W₁ ∩ W₂ = {0}` in `𝔽₂^n`, then for every shift `x`, `|W₁^⊥ ∩ (W₂^⊥ + x)| = 2^{n - dim W₁ - dim W₂}`. -/
theorem claim2_5_orthComp_affine_inter_card {n : Nat} (W₁ W₂ : LinearSubspace n)
    (hdisj : W₁ ⊓ W₂ = ⊥) (x : Assignment n) :
    (Finset.univ.filter fun w : Assignment n =>
      vecZMod w ∈ orthComp W₁ ∧ vecZMod (vecXor w x) ∈ orthComp W₂).card =
      2 ^ (n - subspaceDim W₁ - subspaceDim W₂) := by
  let Φ := evalPairLinear W₁ W₂
  have hsurj : Function.Surjective Φ := evalPairLinear_surjective hdisj
  let target : (W₁ →ₗ[ZMod 2] ZMod 2) × (W₂ →ₗ[ZMod 2] ZMod 2) :=
    (0, evalOnSubspaceLocal W₂ (vecZMod x))
  obtain ⟨w₀, hw₀⟩ := hsurj target
  have hmem_iff : ∀ w : Assignment n,
      (vecZMod w ∈ orthComp W₁ ∧ vecZMod (vecXor w x) ∈ orthComp W₂) ↔
        vecZMod w - w₀ ∈ LinearMap.ker Φ := by
    intro w
    rw [LinearMap.mem_ker, map_sub, hw₀]
    constructor
    · rintro ⟨h1, h2⟩
      have he1 : evalOnSubspaceLocal W₁ (vecZMod w) = 0 := by
        ext ⟨v, hv⟩; exact h1 v hv
      have he2 : evalOnSubspaceLocal W₂ (vecZMod w) = evalOnSubspaceLocal W₂ (vecZMod x) := by
        ext ⟨v, hv⟩
        have hdot := h2 v hv
        rw [vecZMod_xor, add_dotProduct] at hdot
        dsimp only [evalOnSubspaceLocal, LinearMap.coe_mk, AddHom.coe_mk]
        have hadd : dotProduct (vecZMod w) v + dotProduct (vecZMod x) v = 0 := hdot
        calc dotProduct (vecZMod w) v = dotProduct (vecZMod w) v +
              (dotProduct (vecZMod x) v + dotProduct (vecZMod x) v) := by
              rw [CharTwo.add_self_eq_zero, add_zero]
          _ = (dotProduct (vecZMod w) v + dotProduct (vecZMod x) v) + dotProduct (vecZMod x) v := by ring
          _ = dotProduct (vecZMod x) v := by rw [hadd, zero_add]
      refine Prod.ext ?_ ?_
      · dsimp only [Φ, evalPairLinear, target]; simp [he1]
      · dsimp only [Φ, evalPairLinear, target]; simp [he2]
    · intro hsub
      have hΦ : Φ (vecZMod w) = target := sub_eq_zero.mp hsub
      have h1 : evalOnSubspaceLocal W₁ (vecZMod w) = 0 := congrArg Prod.fst hΦ
      have h2 : evalOnSubspaceLocal W₂ (vecZMod w) = evalOnSubspaceLocal W₂ (vecZMod x) :=
        congrArg Prod.snd hΦ
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · exact congrFun (congrArg DFunLike.coe h1) ⟨v, hv⟩
      · rw [vecZMod_xor, add_dotProduct]
        have heq := congrFun (congrArg DFunLike.coe h2) ⟨v, hv⟩
        dsimp only [evalOnSubspaceLocal, LinearMap.coe_mk, AddHom.coe_mk] at heq
        rw [heq]
        exact CharTwo.add_self_eq_zero _
  have hbij : (Finset.univ.filter fun w : Assignment n =>
      vecZMod w ∈ orthComp W₁ ∧ vecZMod (vecXor w x) ∈ orthComp W₂).card =
      Fintype.card (LinearMap.ker Φ) := by
    refine Finset.card_bij (fun w hw => ⟨vecZMod w - w₀, (hmem_iff w).mp (Finset.mem_filter.mp hw).2⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w₁ _ w₂ _ h
      exact vecZMod_injective _ (sub_left_injective (Subtype.ext_iff.mp h))
    · rintro ⟨u, hu⟩ _
      refine ⟨zmodToVec (u + w₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff _).mpr ?_⟩, ?_⟩
      · simpa [(vecZModEquiv n).right_inv] using hu
      · ext; simp [(vecZModEquiv n).right_inv]
  have hdual_finrank : ∀ (W : LinearSubspace n),
      Module.finrank (ZMod 2) (W →ₗ[ZMod 2] ZMod 2) = subspaceDim W := by
    intro W
    let eW : (W →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (Fin (subspaceDim W) → ZMod 2) :=
      { toFun := fun φ => (dotDualEquiv (subspaceDim W)).symm (φ.comp (subspaceLinearEquiv W).toLinearMap)
        invFun := fun v => (dotDualEquiv (subspaceDim W) v).comp (subspaceLinearEquiv W).symm.toLinearMap
        left_inv := fun φ => by
          apply LinearMap.ext; intro v
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [(dotDualEquiv (subspaceDim W)).apply_symm_apply]
          simp
        right_inv := fun v => by
          ext i
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          have hcomp : ((dotDualEquiv (subspaceDim W) v).comp
              (subspaceLinearEquiv W).symm.toLinearMap).comp (subspaceLinearEquiv W).toLinearMap =
              dotDualEquiv (subspaceDim W) v := by
            apply LinearMap.ext; intro u; simp
          rw [hcomp, (dotDualEquiv (subspaceDim W)).symm_apply_apply]
        map_add' := fun _ _ => by ext; rfl
        map_smul' := fun _ _ => by ext; rfl }
    rw [eW.finrank_eq]
    simp
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker Φ) = n - subspaceDim W₁ - subspaceDim W₂ := by
    have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker Φ)
    have hq := (Φ.quotKerEquivOfSurjective hsurj).finrank_eq
    rw [hq, Module.finrank_prod, hdual_finrank W₁, hdual_finrank W₂, Module.finrank_fin_fun] at hsum
    have hsup_dim : subspaceDim W₁ + subspaceDim W₂ ≤ n := by
      have hle := Submodule.finrank_le (W₁ ⊔ W₂)
      rw [Module.finrank_fin_fun] at hle
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
      rw [hdisj, finrank_bot, add_zero] at hadd
      dsimp only [subspaceDim]
      omega
    omega
  rw [hbij, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker Φ), ZMod.card 2, hker_dim]

open Classical in
private theorem orthComp_card_eq {k : Nat} {ω : SubspaceTuple k} (hω : GoodSubspaceTuple ω)
    (i : Fin (2 ^ k)) :
    (Finset.univ.filter fun w : Assignment (7 * k) =>
      vecZMod w ∈ orthComp (tupleSubspace ω i)).card = 2 ^ (5 * k) := by
  have hbij : (Finset.univ.filter fun w : Assignment (7 * k) =>
      vecZMod w ∈ orthComp (tupleSubspace ω i)).card = Fintype.card (orthComp (tupleSubspace ω i)) := by
    refine Finset.card_bij (fun w hw => ⟨vecZMod w, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w₁ _ w₂ _ h; exact vecZMod_injective _ (Subtype.ext_iff.mp h)
    · rintro ⟨w, hw⟩ _
      have hw' : vecZMod (zmodToVec w) = w := (vecZModEquiv (7 * k)).right_inv w
      exact ⟨zmodToVec w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [hw'] using hw⟩, by simp [hw']⟩
  rw [hbij, card_orthComp, (hω.dim_eq i).2]

private theorem folding_shift_eq_inter_card {n : Nat} (S : Finset (Assignment n))
    (γ₁ γ₂ : Assignment n) :
    ((S.image (vecXor · γ₁)) ∩ (S.image (vecXor · γ₂))).card =
      (S ∩ (S.image (vecXor · (vecXor γ₁ γ₂)))).card := by
  refine Finset.card_bij (fun z _ => vecXor z γ₁) ?_ ?_ ?_
  · intro z hz
    rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
    rcases Finset.mem_image.mp h1 with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨s₂, hs₂, hs2eq⟩
    refine Finset.mem_inter.mpr ⟨by simpa [vecXor_cancel_right] using hs₁, Finset.mem_image.mpr ⟨s₂, hs₂, ?_⟩⟩
    calc vecXor s₂ (vecXor γ₁ γ₂)
        = vecXor (vecXor s₂ γ₂) γ₁ := by rw [vecXor_comm γ₁ γ₂, vecXor_assoc]
      _ = vecXor (vecXor s₁ γ₁) γ₁ := by rw [hs2eq]
  · intro z₁ _ z₂ _ h
    calc z₁ = vecXor (vecXor z₁ γ₁) γ₁ := (vecXor_cancel_right z₁ γ₁).symm
      _ = vecXor (vecXor z₂ γ₁) γ₁ := by rw [h]
      _ = z₂ := vecXor_cancel_right z₂ γ₁
  · intro s hs
    rcases Finset.mem_inter.mp hs with ⟨hsS, hsIm⟩
    rcases Finset.mem_image.mp hsIm with ⟨s₂, hs₂, hs2eq⟩
    refine ⟨vecXor s γ₁, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨s, hsS, rfl⟩,
      Finset.mem_image.mpr ⟨s₂, hs₂, ?_⟩⟩, vecXor_cancel_right s γ₁⟩
    calc vecXor s₂ γ₂ = vecXor s₂ (vecXor (vecXor γ₂ γ₁) γ₁) := by rw [vecXor_cancel_right]
      _ = vecXor s₂ (vecXor (vecXor γ₁ γ₂) γ₁) := by rw [vecXor_comm γ₂ γ₁]
      _ = vecXor (vecXor s₂ (vecXor γ₁ γ₂)) γ₁ := (vecXor_assoc s₂ _ γ₁).symm
      _ = vecXor s γ₁ := by rw [hs2eq]

private theorem xor_unit_classify {K : Nat} (β : Assignment K)
    (h1 : ∃ i : Fin K, β = vecUnit K i ∨ β = vecZero K)
    (h2 : ∃ j : Fin K, β = vecUnit K j ∨ β = vecZero K) :
    β = vecZero K ∨ ∃ i : Fin K, β = vecUnit K i := by
  rcases h1 with ⟨i, rfl | rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl rfl

private theorem vecXor_vecUnit_ne_vecZero {K : Nat} {i j : Fin K} (hne : i ≠ j) :
    vecXor (vecUnit K i) (vecUnit K j) ≠ vecZero K := by
  intro h
  have hi := congrFun h i
  simp [vecXor, vecUnit, vecZero, hne] at hi

private theorem vecXor_vecUnit_ne_vecUnit {K : Nat} {i j r : Fin K} (hne : i ≠ j) :
    vecXor (vecUnit K i) (vecUnit K j) ≠ vecUnit K r := by
  intro h
  by_cases hri : r = i
  · subst hri
    have hj := congrFun h j
    simp [vecXor, vecUnit, hne.symm] at hj
  · have hi := congrFun h i
    simp [vecXor, vecUnit, hne, Ne.symm hri] at hi

private theorem vecXor_vecUnit_eq_pair {K : Nat} {i j i₀ j₀ : Fin K}
    (hij : i ≠ j) (hi₀j₀ : i₀ ≠ j₀)
    (h : vecXor (vecUnit K i) (vecUnit K j) = vecXor (vecUnit K i₀) (vecUnit K j₀)) :
    (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀) := by
  have hi := congrFun h i
  simp only [vecXor, vecUnit, ↓reduceIte, beq_self_eq_true] at hi
  have hijf : (i = j) ↔ False := iff_false_intro hij
  simp only [hijf, ↓reduceIte, Bool.xor_false] at hi
  by_cases hii₀ : i = i₀
  · subst hii₀
    left
    refine ⟨rfl, ?_⟩
    have hj := congrFun h j
    simp only [vecXor, vecUnit, ↓reduceIte] at hj
    have hjif : (j = i) ↔ False := iff_false_intro hij.symm
    simp only [hjif, ↓reduceIte, Bool.false_xor] at hj
    by_cases hjj₀ : j = j₀
    · exact hjj₀
    · simp [hjj₀, hij.symm] at hj
  · have hii₀f : (i = i₀) ↔ False := iff_false_intro hii₀
    simp only [hii₀f, ↓reduceIte, Bool.false_xor] at hi
    have hij₀ : i = j₀ := by by_contra hc; simp [hc] at hi
    subst hij₀
    right
    refine ⟨rfl, ?_⟩
    have hj := congrFun h j
    simp only [vecXor, vecUnit, ↓reduceIte] at hj
    have hjif : (j = i) ↔ False := iff_false_intro hij.symm
    simp only [hjif, ↓reduceIte, Bool.false_xor] at hj
    by_cases hji₀ : j = i₀
    · exact hji₀
    · simp [hji₀, hij.symm] at hj

/-- **Repaired `[HHLO24-E1]` Case 2 Bound (`claim2_6_case2_restored_B_prime`):**
When `|γ_y| = 1` (`γ_y = e_{i₀}`), `(P ∪ Q) ∩ ((P + γ) ∪ (Q + γ))` decomposes into
`A = ∅`, `C = ∅`, `B = P ∩ (Q + γ) ⊆ (V_{i₀}^⊥ + γ_x) × {0}`, and the restored piece
`B' = Q ∩ (P + γ) ⊆ V_{i₀}^⊥ × {e_{i₀}}`, yielding `|B| + |B'| ≤ 2^{5k} + 2^{5k} = 2^{5k+1}`. -/
theorem claim2_6_case2_restored_B_prime {k : Nat} {ω : SubspaceTuple k} (hω : GoodSubspaceTuple ω)
    (γ : Assignment (7 * k + 2 ^ k)) (i₀ : Fin (2 ^ k)) (hγy : splitY γ = vecUnit (2 ^ k) i₀) :
    let P := setP ω
    let Q := setQ ω
    let B := P ∩ Q.image (vecXor · γ)
    let B' := Q ∩ P.image (vecXor · γ)
    B.card ≤ 2 ^ (5 * k) ∧ B'.card ≤ 2 ^ (5 * k) ∧ (B ∪ B').card ≤ 2 ^ (5 * k + 1) := by
  classical
  intro P Q B B'
  let sliceX := Finset.univ.filter fun w : Assignment (7 * k) =>
    vecZMod w ∈ orthComp (tupleSubspace ω i₀)
  have hB_sub : B ⊆ sliceX.image (fun w => joinXY (vecXor w (splitX γ)) (vecZero (2 ^ k))) := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzP, hzQg⟩
    simp only [P, setP, Finset.mem_filter, Finset.mem_univ, true_and] at hzP
    rcases Finset.mem_image.mp hzQg with ⟨q, hqQ, hqz⟩
    simp only [Q, setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hqQ
    rcases hqQ with ⟨j, hqy, hqx⟩
    have hj_eq : j = i₀ := by
      have hy0 : splitY (vecXor q γ) = vecZero (2 ^ k) := hqz ▸ hzP.1
      rw [splitY_xor, hqy, hγy, vecXor_eq_zero_iff] at hy0
      exact vecUnit_injective (2 ^ k) hy0
    subst hj_eq
    refine Finset.mem_image.mpr ⟨splitX q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqx⟩, ?_⟩
    rw [← hqz, ← joinXY_split (vecXor q γ), splitX_xor, splitY_xor, hqy, hγy, vecXor_self]
  have hB'_sub : B' ⊆ sliceX.image (fun w => joinXY w (vecUnit (2 ^ k) i₀)) := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzQ, hzPg⟩
    simp only [Q, setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hzQ
    rcases hzQ with ⟨i, hzy, hzx⟩
    rcases Finset.mem_image.mp hzPg with ⟨p, hpP, hpz⟩
    simp only [P, setP, Finset.mem_filter, Finset.mem_univ, true_and] at hpP
    have hi_eq : i = i₀ := by
      have hy : splitY z = vecUnit (2 ^ k) i₀ := by
        rw [← hpz, splitY_xor, hpP.1, vecXor_zero_left, hγy]
      rw [hzy] at hy
      exact vecUnit_injective (2 ^ k) hy
    subst hi_eq
    refine Finset.mem_image.mpr ⟨splitX z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx⟩, ?_⟩
    rw [← hzy, joinXY_split]
  have hB_card : B.card ≤ 2 ^ (5 * k) :=
    (Finset.card_le_card hB_sub).trans (Finset.card_image_le.trans (orthComp_card_eq hω i₀).le)
  have hB'_card : B'.card ≤ 2 ^ (5 * k) :=
    (Finset.card_le_card hB'_sub).trans (Finset.card_image_le.trans (orthComp_card_eq hω i₀).le)
  refine ⟨hB_card, hB'_card, (Finset.card_union_le B B').trans ?_⟩
  rw [pow_succ, mul_two]
  omega

/-- **`Claim 2.6` (`Claim 3.7` in arXiv v2) with Repaired `4`-Piece Decomposition `[HHLO24-E1]`:**
For every `GoodSubspaceTuple ω` and all distinct `γ₁, γ₂ ∈ 𝔽₂^{7k + 2^k}`,
`|(S + γ₁) ∩ (S + γ₂)| ≤ 2^{5k+4}`, decomposing `S ∩ (S + γ)` into all four pieces
`A = P ∩ (P + γ)`, `B = P ∩ (Q + γ)`, `B' = Q ∩ (P + γ)`, and `C = Q ∩ (Q + γ)`. -/
theorem claim2_6_folding_bound_repaired {k : Nat} {ω : SubspaceTuple k} (hω : GoodSubspaceTuple ω)
    (γ₁ γ₂ : Assignment (7 * k + 2 ^ k)) (hne : γ₁ ≠ γ₂) :
    let S := fourierSupport ℚ (boolSign ℚ (subspaceAddrFn ω))
    ((S.image (vecXor · γ₁)) ∩ (S.image (vecXor · γ₂))).card ≤ 2 ^ (5 * k + 4) := by
  classical
  intro S
  rw [folding_shift_eq_inter_card S γ₁ γ₂]
  let γ := vecXor γ₁ γ₂
  have hγ_nz : γ ≠ vecZero (7 * k + 2 ^ k) := by
    intro h0; exact hne ((vecXor_eq_zero_iff γ₁ γ₂).mp h0)
  by_cases hne_int : (S ∩ S.image (vecXor · γ)).Nonempty
  · obtain ⟨s₁, hs₁⟩ := hne_int
    rcases Finset.mem_inter.mp hs₁ with ⟨hs₁S, hs₁Im⟩
    rcases Finset.mem_image.mp hs₁Im with ⟨s₂, hs₂S, hs2eq⟩
    have hγ_eq : γ = vecXor s₁ s₂ := by
      calc γ = vecXor s₂ (vecXor s₂ γ) := (vecXor_cancel_left s₂ γ).symm
        _ = vecXor s₂ s₁ := by rw [hs2eq]
        _ = vecXor s₁ s₂ := vecXor_comm s₂ s₁
    have hs₁PQ := fourierSupport_subspaceAddrFn_subset hω hs₁S
    have hs₂PQ := fourierSupport_subspaceAddrFn_subset hω hs₂S
    have hsub_4 : S ∩ S.image (vecXor · γ) ⊆
        ((setP ω ∩ (setP ω).image (vecXor · γ)) ∪ (setP ω ∩ (setQ ω).image (vecXor · γ))) ∪
        ((setQ ω ∩ (setP ω).image (vecXor · γ)) ∪ (setQ ω ∩ (setQ ω).image (vecXor · γ))) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzS, hzIm⟩
      rcases Finset.mem_image.mp hzIm with ⟨w, hwS, hwz⟩
      have hzPQ := fourierSupport_subspaceAddrFn_subset hω hzS
      have hwPQ := fourierSupport_subspaceAddrFn_subset hω hwS
      rcases Finset.mem_union.mp hzPQ with hzP | hzQ <;> rcases Finset.mem_union.mp hwPQ with hwP | hwQ
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hzP, Finset.mem_image.mpr ⟨w, hwP, hwz⟩⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hzP, Finset.mem_image.mpr ⟨w, hwQ, hwz⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hzQ, Finset.mem_image.mpr ⟨w, hwP, hwz⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hzQ, Finset.mem_image.mpr ⟨w, hwQ, hwz⟩⟩))
    have hy1 : splitY s₁ = vecZero (2 ^ k) ∨ ∃ i : Fin (2 ^ k), splitY s₁ = vecUnit (2 ^ k) i := by
      rcases Finset.mem_union.mp hs₁PQ with hP | hQ
      · simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        exact Or.inl hP.1
      · simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        rcases hQ with ⟨i, hi, _⟩
        exact Or.inr ⟨i, hi⟩
    have hy2 : splitY s₂ = vecZero (2 ^ k) ∨ ∃ j : Fin (2 ^ k), splitY s₂ = vecUnit (2 ^ k) j := by
      rcases Finset.mem_union.mp hs₂PQ with hP | hQ
      · simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        exact Or.inl hP.1
      · simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        rcases hQ with ⟨j, hj, _⟩
        exact Or.inr ⟨j, hj⟩
    have hγy_eq : splitY γ = vecXor (splitY s₁) (splitY s₂) := by rw [hγ_eq, splitY_xor]
    have hcard_4 : (S ∩ S.image (vecXor · γ)).card ≤
        (setP ω ∩ (setP ω).image (vecXor · γ)).card +
        (setP ω ∩ (setQ ω).image (vecXor · γ)).card +
        (setQ ω ∩ (setP ω).image (vecXor · γ)).card +
        (setQ ω ∩ (setQ ω).image (vecXor · γ)).card := by
      have h1 := Finset.card_le_card hsub_4
      have h2 := Finset.card_union_le
        ((setP ω ∩ (setP ω).image (vecXor · γ)) ∪ (setP ω ∩ (setQ ω).image (vecXor · γ)))
        ((setQ ω ∩ (setP ω).image (vecXor · γ)) ∪ (setQ ω ∩ (setQ ω).image (vecXor · γ)))
      have h3 := Finset.card_union_le (setP ω ∩ (setP ω).image (vecXor · γ))
        (setP ω ∩ (setQ ω).image (vecXor · γ))
      have h4 := Finset.card_union_le (setQ ω ∩ (setP ω).image (vecXor · γ))
        (setQ ω ∩ (setQ ω).image (vecXor · γ))
      omega
    have hcases_y : splitY γ = vecZero (2 ^ k) ∨
        (∃ i₀ : Fin (2 ^ k), splitY γ = vecUnit (2 ^ k) i₀) ∨
        (∃ i₀ j₀ : Fin (2 ^ k), i₀ ≠ j₀ ∧ splitY γ = vecXor (vecUnit (2 ^ k) i₀) (vecUnit (2 ^ k) j₀)) := by
      rcases hy1 with hy10 | ⟨i, hy1u⟩ <;> rcases hy2 with hy20 | ⟨j, hy2u⟩
      · left; rw [hγy_eq, hy10, hy20, vecXor_self]
      · right; left; exact ⟨j, by rw [hγy_eq, hy10, hy2u, vecXor_zero_left]⟩
      · right; left; exact ⟨i, by rw [hγy_eq, hy1u, hy20, vecXor_zero_right]⟩
      · by_cases hij : i = j
        · left; subst hij; rw [hγy_eq, hy1u, hy2u, vecXor_self]
        · right; right; exact ⟨i, j, hij, by rw [hγy_eq, hy1u, hy2u]⟩
    rcases hcases_y with hγy0 | ⟨i₀, hγy1⟩ | ⟨i₀, j₀, hij₀, hγy2⟩
    · -- Case 1: `γ_y = 0`, `γ_x ≠ 0`
      have hγx_nz : splitX γ ≠ vecZero (7 * k) := by
        intro hx0; apply hγ_nz; rw [← joinXY_split γ, hx0, hγy0, joinXY_zero]
      have hB_empty : setP ω ∩ (setQ ω).image (vecXor · γ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzP, hzQg⟩
        simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hzP
        rcases Finset.mem_image.mp hzQg with ⟨q, hqQ, hqz⟩
        simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hqQ
        rcases hqQ with ⟨j, hqy, _⟩
        have hy0 : splitY (vecXor q γ) = vecZero (2 ^ k) := hqz ▸ hzP.1
        rw [splitY_xor, hqy, hγy0, vecXor_zero_right] at hy0
        exact vecUnit_ne_vecZero j hy0
      have hB'_empty : setQ ω ∩ (setP ω).image (vecXor · γ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzQ, hzPg⟩
        simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hzQ
        rcases hzQ with ⟨i, hzy, _⟩
        rcases Finset.mem_image.mp hzPg with ⟨p, hpP, hpz⟩
        simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hpP
        have hy0 : splitY z = vecZero (2 ^ k) := by rw [← hpz, splitY_xor, hpP.1, hγy0, vecXor_self]
        rw [hzy] at hy0
        exact vecUnit_ne_vecZero i hy0
      let pairInter (i j : Fin (2 ^ k)) : Finset (Assignment (7 * k)) :=
        Finset.univ.filter fun w =>
          vecZMod w ∈ orthComp (tupleSubspace ω i) ∧ vecZMod (vecXor w (splitX γ)) ∈ orthComp (tupleSubspace ω j)
      have hA_sub : setP ω ∩ (setP ω).image (vecXor · γ) ⊆
          (Finset.univ.biUnion fun i : Fin (2 ^ k) =>
            (Finset.univ.filter fun j : Fin (2 ^ k) => i ≠ j).biUnion fun j =>
              (pairInter i j).image (fun w => joinXY w (vecZero (2 ^ k)))) ∪
          ((Finset.univ.filter fun i : Fin (2 ^ k) => vecZMod (splitX γ) ∈ orthComp (tupleSubspace ω i)).biUnion
            fun i => (pairInter i i).image (fun w => joinXY w (vecZero (2 ^ k)))) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzP, hzPg⟩
        simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hzP
        rcases hzP with ⟨hzy, i, hi⟩
        rcases Finset.mem_image.mp hzPg with ⟨p, hpP, hpz⟩
        simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hpP
        rcases hpP with ⟨_, j, hj⟩
        have hpx : splitX p = vecXor (splitX z) (splitX γ) := by
          rw [← hpz, splitX_xor, vecXor_cancel_right]
        rw [hpx] at hj
        by_cases hij : i = j
        · subst hij
          apply Finset.mem_union_right
          have hγ_mem : vecZMod (splitX γ) ∈ orthComp (tupleSubspace ω i) := by
            have hadd : vecZMod (splitX γ) = vecZMod (splitX z) + vecZMod (vecXor (splitX z) (splitX γ)) := by
              ext q
              simp only [vecZMod_xor, Pi.add_apply]
              have hs : vecZMod (splitX z) q + vecZMod (splitX z) q = 0 := CharTwo.add_self_eq_zero _
              calc vecZMod (splitX γ) q
                  = (vecZMod (splitX z) q + vecZMod (splitX z) q) + vecZMod (splitX γ) q := by
                      rw [hs, zero_add]
                _ = vecZMod (splitX z) q + (vecZMod (splitX z) q + vecZMod (splitX γ) q) := by ring
            rw [hadd]
            exact Submodule.add_mem _ hi hj
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ_mem⟩,
            Finset.mem_image.mpr ⟨splitX z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩, ?_⟩⟩
          rw [← hzy, joinXY_split]
        · apply Finset.mem_union_left
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
              Finset.mem_image.mpr ⟨splitX z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩, ?_⟩⟩⟩
          rw [← hzy, joinXY_split]
      have hC_sub : setQ ω ∩ (setQ ω).image (vecXor · γ) ⊆
          (Finset.univ.filter fun i : Fin (2 ^ k) => vecZMod (splitX γ) ∈ orthComp (tupleSubspace ω i)).biUnion
            fun i => (pairInter i i).image (fun w => joinXY w (vecUnit (2 ^ k) i)) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzQ, hzQg⟩
        simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hzQ
        rcases hzQ with ⟨i, hzy, hi⟩
        rcases Finset.mem_image.mp hzQg with ⟨q, hqQ, hqz⟩
        simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hqQ
        rcases hqQ with ⟨j, hqy, hj⟩
        have hij : j = i := by
          have hy : splitY z = vecUnit (2 ^ k) j := by
            rw [← hqz, splitY_xor, hqy, hγy0, vecXor_zero_right]
          rw [hzy] at hy
          exact vecUnit_injective (2 ^ k) hy.symm
        subst hij
        have hqx : splitX q = vecXor (splitX z) (splitX γ) := by
          rw [← hqz, splitX_xor, vecXor_cancel_right]
        rw [hqx] at hj
        have hγ_mem : vecZMod (splitX γ) ∈ orthComp (tupleSubspace ω j) := by
          have hadd : vecZMod (splitX γ) = vecZMod (splitX z) + vecZMod (vecXor (splitX z) (splitX γ)) := by
            rw [vecZMod_xor]
            ext p
            have hs : vecZMod (splitX z) p + vecZMod (splitX z) p = 0 := CharTwo.add_self_eq_zero _
            calc vecZMod (splitX γ) p
                = (vecZMod (splitX z) p + vecZMod (splitX z) p) + vecZMod (splitX γ) p := by rw [hs, zero_add]
              _ = vecZMod (splitX z) p + (vecZMod (splitX z) p + vecZMod (splitX γ) p) := by ring
          rw [hadd]
          exact Submodule.add_mem _ hi hj
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ_mem⟩,
          Finset.mem_image.mpr ⟨splitX z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩, ?_⟩⟩
        rw [← hzy, joinXY_split]
      have hpair_ne : ∀ i j : Fin (2 ^ k), i ≠ j → (pairInter i j).card = 2 ^ (3 * k) := by
        intro i j hij
        have h := claim2_5_orthComp_affine_inter_card (tupleSubspace ω i) (tupleSubspace ω j)
          (hω.disjoint_linear i j hij) (splitX γ)
        rw [(hω.dim_eq i).1, (hω.dim_eq j).1] at h
        have h3k : 7 * k - 2 * k - 2 * k = 3 * k := by omega
        rw [h3k] at h
        exact h
      have hpair_diag : ∀ i : Fin (2 ^ k), (pairInter i i).card ≤ 2 ^ (5 * k) := by
        intro i
        have hsub : pairInter i i ⊆
            Finset.univ.filter (fun w : Assignment (7 * k) => vecZMod w ∈ orthComp (tupleSubspace ω i)) := by
          intro w hw; simp only [pairInter, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1
        exact (Finset.card_le_card hsub).trans (orthComp_card_eq hω i).le
      have hload : (Finset.univ.filter fun i : Fin (2 ^ k) =>
          vecZMod (splitX γ) ∈ orthComp (tupleSubspace ω i)).card ≤ 7 :=
        hω.orth_load (vecZMod (splitX γ)) (fun h0 => hγx_nz (vecZMod_injective _ (h0.trans (vecZMod_zero _).symm)))
      have hA_card : (setP ω ∩ (setP ω).image (vecXor · γ)).card ≤ 2 ^ (5 * k) + 7 * 2 ^ (5 * k) := by
        refine (Finset.card_le_card hA_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
        · refine (Finset.card_biUnion_le).trans ?_
          calc ∑ i : Fin (2 ^ k), ((Finset.univ.filter fun j : Fin (2 ^ k) => i ≠ j).biUnion fun j =>
                  (pairInter i j).image (fun w => joinXY w (vecZero (2 ^ k)))).card
              ≤ ∑ i : Fin (2 ^ k), ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) => i ≠ j),
                  ((pairInter i j).image (fun w => joinXY w (vecZero (2 ^ k)))).card :=
                  Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin (2 ^ k), ∑ _j : Fin (2 ^ k), 2 ^ (3 * k) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  refine (Finset.sum_le_sum fun j hj => Finset.card_image_le.trans
                    (hpair_ne i j (Finset.mem_filter.mp hj).2).le).trans ?_
                  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = 2 ^ (5 * k) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                  rw [← mul_assoc, ← pow_add, ← pow_add]
                  congr 1; omega
        · refine (Finset.card_biUnion_le).trans ?_
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) => vecZMod (splitX γ) ∈ orthComp (tupleSubspace ω i)),
                  ((pairInter i i).image (fun w => joinXY w (vecZero (2 ^ k)))).card
              ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) => vecZMod (splitX γ) ∈ orthComp (tupleSubspace ω i)),
                  2 ^ (5 * k) := Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (hpair_diag i)
            _ ≤ 7 * 2 ^ (5 * k) := by
                  simp only [Finset.sum_const, smul_eq_mul]
                  exact Nat.mul_le_mul_right _ hload
      have hC_card : (setQ ω ∩ (setQ ω).image (vecXor · γ)).card ≤ 7 * 2 ^ (5 * k) := by
        refine (Finset.card_le_card hC_sub).trans ((Finset.card_biUnion_le).trans ?_)
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) => vecZMod (splitX γ) ∈ orthComp (tupleSubspace ω i)),
                ((pairInter i i).image (fun w => joinXY w (vecUnit (2 ^ k) i))).card
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) => vecZMod (splitX γ) ∈ orthComp (tupleSubspace ω i)),
                2 ^ (5 * k) := Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (hpair_diag i)
          _ ≤ 7 * 2 ^ (5 * k) := by
                simp only [Finset.sum_const, smul_eq_mul]
                exact Nat.mul_le_mul_right _ hload
      have h15 : 15 * 2 ^ (5 * k) ≤ 2 ^ (5 * k + 4) := by
        have hpow : 2 ^ (5 * k + 4) = 16 * 2 ^ (5 * k) := by rw [pow_add]; ring
        rw [hpow]; exact Nat.mul_le_mul_right _ (by norm_num)
      rw [hB_empty, hB'_empty] at hcard_4
      simp only [Finset.card_empty] at hcard_4
      change (S ∩ S.image (vecXor · γ)).card ≤ 2 ^ (5 * k + 4)
      omega
    · -- Case 2: `γ_y = e_{i₀}` (`A = ∅`, `C = ∅`, restored `|B| + |B'| ≤ 2^{5k+1}`)
      have hA_empty : setP ω ∩ (setP ω).image (vecXor · γ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzP, hzPg⟩
        simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hzP
        rcases Finset.mem_image.mp hzPg with ⟨p, hpP, hpz⟩
        simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hpP
        have hy : splitY z = vecUnit (2 ^ k) i₀ := by rw [← hpz, splitY_xor, hpP.1, hγy1, vecXor_zero_left]
        rw [hzP.1] at hy
        exact (vecUnit_ne_vecZero i₀).symm hy
      have hC_empty : setQ ω ∩ (setQ ω).image (vecXor · γ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzQ, hzQg⟩
        simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hzQ
        rcases hzQ with ⟨i, hzy, _⟩
        rcases Finset.mem_image.mp hzQg with ⟨q, hqQ, hqz⟩
        simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hqQ
        rcases hqQ with ⟨j, hqy, _⟩
        have hy : vecUnit (2 ^ k) i = vecXor (vecUnit (2 ^ k) j) (vecUnit (2 ^ k) i₀) := by
          rw [← hzy, ← hqz, splitY_xor, hqy, hγy1]
        by_cases hji₀ : j = i₀
        · subst hji₀; rw [vecXor_self] at hy; exact vecUnit_ne_vecZero i hy
        · exact (vecXor_vecUnit_ne_vecUnit hji₀) hy.symm
      have h2B := claim2_6_case2_restored_B_prime hω γ i₀ hγy1
      have h5k4 : 2 * 2 ^ (5 * k) ≤ 2 ^ (5 * k + 4) := by
        have hpow : 2 ^ (5 * k + 4) = 16 * 2 ^ (5 * k) := by rw [pow_add]; ring
        rw [hpow]; exact Nat.mul_le_mul_right _ (by norm_num)
      rw [hA_empty, hC_empty] at hcard_4
      simp only [Finset.card_empty] at hcard_4
      change (S ∩ S.image (vecXor · γ)).card ≤ 2 ^ (5 * k + 4)
      omega
    · -- Case 3: `γ_y = e_{i₀} + e_{j₀}` (`i₀ ≠ j₀`) -> `A = B = B' = ∅`, `|C| ≤ 2 * 2^{3k}`
      have hA_empty : setP ω ∩ (setP ω).image (vecXor · γ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzP, hzPg⟩
        simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hzP
        rcases Finset.mem_image.mp hzPg with ⟨p, hpP, hpz⟩
        simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hpP
        have hy : splitY z = vecXor (vecUnit (2 ^ k) i₀) (vecUnit (2 ^ k) j₀) := by
          rw [← hpz, splitY_xor, hpP.1, hγy2, vecXor_zero_left]
        rw [hzP.1] at hy
        exact (vecXor_vecUnit_ne_vecZero hij₀) hy.symm
      have hB_empty : setP ω ∩ (setQ ω).image (vecXor · γ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzP, hzQg⟩
        simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hzP
        rcases Finset.mem_image.mp hzQg with ⟨q, hqQ, hqz⟩
        simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hqQ
        rcases hqQ with ⟨j, hqy, _⟩
        have hy : vecUnit (2 ^ k) j = vecXor (vecUnit (2 ^ k) i₀) (vecUnit (2 ^ k) j₀) := by
          have hy0 : splitY (vecXor q γ) = vecZero (2 ^ k) := hqz ▸ hzP.1
          rw [splitY_xor, hqy, hγy2, vecXor_eq_zero_iff] at hy0
          exact hy0
        exact (vecXor_vecUnit_ne_vecUnit hij₀) hy.symm
      have hB'_empty : setQ ω ∩ (setP ω).image (vecXor · γ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzQ, hzPg⟩
        simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hzQ
        rcases hzQ with ⟨i, hzy, _⟩
        rcases Finset.mem_image.mp hzPg with ⟨p, hpP, hpz⟩
        simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and] at hpP
        have hy : vecUnit (2 ^ k) i = vecXor (vecUnit (2 ^ k) i₀) (vecUnit (2 ^ k) j₀) := by
          rw [← hzy, ← hpz, splitY_xor, hpP.1, vecXor_zero_left, hγy2]
        exact (vecXor_vecUnit_ne_vecUnit hij₀) hy.symm
      let pairInter (a b : Fin (2 ^ k)) : Finset (Assignment (7 * k)) :=
        Finset.univ.filter fun w =>
          vecZMod w ∈ orthComp (tupleSubspace ω a) ∧ vecZMod (vecXor w (splitX γ)) ∈ orthComp (tupleSubspace ω b)
      have hC_sub : setQ ω ∩ (setQ ω).image (vecXor · γ) ⊆
          (pairInter i₀ j₀).image (fun w => joinXY w (vecUnit (2 ^ k) i₀)) ∪
          (pairInter j₀ i₀).image (fun w => joinXY w (vecUnit (2 ^ k) j₀)) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzQ, hzQg⟩
        simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hzQ
        rcases hzQ with ⟨i, hzy, hi⟩
        rcases Finset.mem_image.mp hzQg with ⟨q, hqQ, hqz⟩
        simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and] at hqQ
        rcases hqQ with ⟨j, hqy, hj⟩
        have hy_pair : vecXor (vecUnit (2 ^ k) i) (vecUnit (2 ^ k) j) =
            vecXor (vecUnit (2 ^ k) i₀) (vecUnit (2 ^ k) j₀) := by
          have hyz : splitY z = vecXor (splitY q) (splitY γ) := by rw [← hqz, splitY_xor]
          rw [hzy, hqy, hγy2] at hyz
          calc vecXor (vecUnit (2 ^ k) i) (vecUnit (2 ^ k) j)
              = vecXor (vecXor (vecUnit (2 ^ k) j) (vecXor (vecUnit (2 ^ k) i₀) (vecUnit (2 ^ k) j₀)))
                  (vecUnit (2 ^ k) j) := by rw [hyz]
            _ = vecXor (vecUnit (2 ^ k) i₀) (vecUnit (2 ^ k) j₀) := by
                rw [vecXor_comm (vecUnit (2 ^ k) j), vecXor_assoc, vecXor_self, vecXor_zero_right]
        have hij : i ≠ j := by
          intro heq; subst heq; rw [vecXor_self] at hy_pair
          exact (vecXor_vecUnit_ne_vecZero hij₀) hy_pair.symm
        have hqx : splitX q = vecXor (splitX z) (splitX γ) := by
          rw [← hqz, splitX_xor, vecXor_cancel_right]
        rw [hqx] at hj
        rcases vecXor_vecUnit_eq_pair hij hij₀ hy_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨splitX z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩, ?_⟩
          rw [← hzy, joinXY_split]
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨splitX z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩, ?_⟩
          rw [← hzy, joinXY_split]
      have hp1 : (pairInter i₀ j₀).card = 2 ^ (3 * k) := by
        have h := claim2_5_orthComp_affine_inter_card (tupleSubspace ω i₀) (tupleSubspace ω j₀)
          (hω.disjoint_linear i₀ j₀ hij₀) (splitX γ)
        rw [(hω.dim_eq i₀).1, (hω.dim_eq j₀).1] at h
        have h3k : 7 * k - 2 * k - 2 * k = 3 * k := by omega
        rwa [h3k] at h
      have hp2 : (pairInter j₀ i₀).card = 2 ^ (3 * k) := by
        have h := claim2_5_orthComp_affine_inter_card (tupleSubspace ω j₀) (tupleSubspace ω i₀)
          (hω.disjoint_linear j₀ i₀ hij₀.symm) (splitX γ)
        rw [(hω.dim_eq j₀).1, (hω.dim_eq i₀).1] at h
        have h3k : 7 * k - 2 * k - 2 * k = 3 * k := by omega
        rwa [h3k] at h
      have hC_card : (setQ ω ∩ (setQ ω).image (vecXor · γ)).card ≤ 2 * 2 ^ (3 * k) := by
        refine (Finset.card_le_card hC_sub).trans ((Finset.card_union_le _ _).trans ?_)
        have h1 : ((pairInter i₀ j₀).image (fun w => joinXY w (vecUnit (2 ^ k) i₀))).card ≤ 2 ^ (3 * k) :=
          Finset.card_image_le.trans hp1.le
        have h2 : ((pairInter j₀ i₀).image (fun w => joinXY w (vecUnit (2 ^ k) j₀))).card ≤ 2 ^ (3 * k) :=
          Finset.card_image_le.trans hp2.le
        omega
      have h2le : 2 * 2 ^ (3 * k) ≤ 2 ^ (5 * k + 4) := by
        have h1 : 2 * 2 ^ (3 * k) ≤ 2 ^ (3 * k + 1) := by rw [pow_succ, mul_comm]
        exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [hA_empty, hB_empty, hB'_empty] at hcard_4
      simp only [Finset.card_empty] at hcard_4
      change (S ∩ S.image (vecXor · γ)).card ≤ 2 ^ (5 * k + 4)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne_int
    rw [hne_int, Finset.card_empty]
    exact Nat.zero_le _

/-- **`Theorem 1.3 / 2.1` (`Theorem 3.1` in arXiv v2 — Refutation of Greedy Folding):**
For every `k ≥ 3`, setting `n = 7k + 2^k`, there exists a Boolean function `f : Assignment n → Bool`
whose Fourier sparsity satisfies `|S| ≥ 2^{6k}` (`log₂ rank(M_{f∘⊕}) ≥ 6k`), yet every distinct
pair `γ₁ ≠ γ₂` folds at most `|(S + γ₁) ∩ (S + γ₂)| ≤ 2^{5k+4} = O(|S|^{5/6})` modes. -/
theorem theorem2_1_greedy_folding_refutation {k : Nat} (hk : 3 ≤ k) :
    ∃ f : Assignment (7 * k + 2 ^ k) → Bool,
      2 ^ (6 * k) ≤ fourierSparsity ℚ (boolSign ℚ f) ∧
      2 ^ (6 * k) ≤ (xorMatrix (boolSign ℚ f)).rank ∧
      (∀ γ₁ γ₂ : Assignment (7 * k + 2 ^ k), γ₁ ≠ γ₂ →
        (((fourierSupport ℚ (boolSign ℚ f)).image (vecXor · γ₁)) ∩
         ((fourierSupport ℚ (boolSign ℚ f)).image (vecXor · γ₂))).card ≤ 2 ^ (5 * k + 4)) := by
  obtain ⟨ω, hω⟩ := lemma2_3_exists_goodSubspaceTuple hk
  refine ⟨subspaceAddrFn ω, claim2_4_fourierSparsity_ge hω, ?_,
    fun γ₁ γ₂ hne => claim2_6_folding_bound_repaired hω γ₁ γ₂ hne⟩
  rw [xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ (subspaceAddrFn ω))]
  exact claim2_4_fourierSparsity_ge hω

private noncomputable def subspaceAddrDTAux {k : Nat} (ω : SubspaceTuple k) :
    ∀ (idx : Nat), Assignment (7 * k) → QueryDT (7 * k + 2 ^ k) Bool :=
  fun idx xAcc =>
    if h : idx < 7 * k then
      .branch (Fin.castAdd (2 ^ k) ⟨idx, h⟩) fun b =>
        subspaceAddrDTAux ω (idx + 1) (fun j => if j.1 = idx then b else xAcc j)
    else
      if hEx : ∃ i : Fin (2 ^ k), inTupleAffine ω i xAcc then
        .branch (Fin.natAdd (7 * k) (Classical.choose hEx)) .leaf
      else
        .leaf false
termination_by idx => 7 * k - idx

private theorem subspaceAddrDTAux_depth {k : Nat} (ω : SubspaceTuple k) (idx : Nat)
    (xAcc : Assignment (7 * k)) :
    dtDepth (subspaceAddrDTAux ω idx xAcc) ≤ (7 * k - idx) + 1 := by
  classical
  by_cases h : idx < 7 * k
  · rw [subspaceAddrDTAux]
    simp only [h, ↓reduceDIte, dtDepth]
    have hF := subspaceAddrDTAux_depth ω (idx + 1) (fun j => if j.1 = idx then false else xAcc j)
    have hT := subspaceAddrDTAux_depth ω (idx + 1) (fun j => if j.1 = idx then true else xAcc j)
    omega
  · rw [subspaceAddrDTAux]
    simp only [h, ↓reduceDIte]
    split_ifs <;> simp [dtDepth]
termination_by 7 * k - idx

private theorem subspaceAddrDTAux_eval {k : Nat} {ω : SubspaceTuple k} (hω : GoodSubspaceTuple ω)
    (idx : Nat) (xAcc : Assignment (7 * k)) (z : Assignment (7 * k + 2 ^ k))
    (hagree : ∀ j : Fin (7 * k), j.1 < idx → xAcc j = splitX z j) :
    (subspaceAddrDTAux ω idx xAcc).eval z = subspaceAddrFn ω z := by
  classical
  by_cases h : idx < 7 * k
  · rw [subspaceAddrDTAux]
    simp only [h, ↓reduceDIte, PNP.QueryTFNP.QueryDT.eval]
    refine subspaceAddrDTAux_eval hω (idx + 1) _ z fun j hj => ?_
    by_cases hji : j.1 = idx
    · simp only [hji, ↓reduceIte]
      have hj_eq : (⟨idx, h⟩ : Fin (7 * k)) = j := Fin.ext hji.symm
      rw [hj_eq]
      rfl
    · simp only [hji, ↓reduceIte]
      exact hagree j (by omega)
  · rw [subspaceAddrDTAux]
    simp only [h, ↓reduceDIte]
    have hx : xAcc = splitX z := funext fun j => hagree j (by omega)
    rw [hx]
    split_ifs with hEx
    · have hi₀ := Classical.choose_spec hEx
      let i₀ := Classical.choose hEx
      change z (Fin.natAdd (7 * k) i₀) = subspaceAddrFn ω z
      have heq : splitY z i₀ = z (Fin.natAdd (7 * k) i₀) := rfl
      rw [← heq]
      dsimp only [subspaceAddrFn]
      symm
      cases hy : splitY z i₀ with
      | true =>
          rw [decide_eq_true_iff]
          exact ⟨i₀, hi₀, hy⟩
      | false =>
          rw [decide_eq_false_iff_not]
          rintro ⟨j, hj, hyj⟩
          have hji : j = i₀ := by
            by_contra hne
            exact hω.disjoint_affine j i₀ hne (splitX z) ⟨hj, hi₀⟩
          rw [hji, hy] at hyj
          cases hyj
    · dsimp only [subspaceAddrFn, PNP.QueryTFNP.QueryDT.eval]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨i, hi, _⟩
      exact hEx ⟨i, hi⟩
termination_by 7 * k - idx

/-- Section 5 PDT upper bound for `subspaceAddrFn`: querying the `7k` address bits and one
addressed `y_i` bit solves `f` in `HasDTDepth ≤ 7k + 1` and `HasPDTDepth ≤ 7k + 1`. -/
theorem subspaceAddrFn_hasDT_and_PDT_depth {k : Nat} {ω : SubspaceTuple k}
    (hω : GoodSubspaceTuple ω) :
    HasDTDepth (subspaceAddrFn ω) (7 * k + 1) ∧
    HasPDTDepth (subspaceAddrFn ω) (7 * k + 1) ∧
    HasCCCost (xorLift (subspaceAddrFn ω)) (2 * (7 * k + 1)) := by
  have hdt : HasDTDepth (subspaceAddrFn ω) (7 * k + 1) :=
    ⟨subspaceAddrDTAux ω 0 (vecZero (7 * k)),
      by simpa using subspaceAddrDTAux_depth ω 0 (vecZero (7 * k)),
      fun z => subspaceAddrDTAux_eval hω 0 (vecZero (7 * k)) z (fun j hj => by omega)⟩
  have hpdt : HasPDTDepth (subspaceAddrFn ω) (7 * k + 1) := hasDTDepth_implies_hasPDTDepth hdt
  exact ⟨hdt, hpdt, hasCCCost_xorLift_le_two_mul_pdt hpdt⟩

/-- Communication lower bound `6k ≤ D^{cc}(f ∘ ⊕)` via `XORCommFourierSparsityCore`. -/
theorem subspaceAddrFn_ccCost_lb {k : Nat} {ω : SubspaceTuple k} (hω : GoodSubspaceTuple ω)
    {c : Nat} (hcc : HasCCCost (xorLift (subspaceAddrFn ω)) c) :
    6 * k ≤ c := by
  have hlog := (log2_fourierSparsity_le_ccCost hcc).1
  have hsp := claim2_4_fourierSparsity_ge hω
  have hmono : 6 * k ≤ Nat.log 2 (fourierSparsity ℚ (boolSign ℚ (subspaceAddrFn ω))) := by
    calc 6 * k = Nat.log 2 (2 ^ (6 * k)) := (Nat.log_pow (by norm_num : 1 < 2) (6 * k)).symm
      _ ≤ Nat.log 2 (fourierSparsity ℚ (boolSign ℚ (subspaceAddrFn ω))) := Nat.log_mono_right hsp
  omega

/-- Every nonzero hyperplane parity restriction drops Fourier sparsity by at most the folding
intersection `|S ∩ (S + γ)|`: `|S| ≤ |supp(f|_{γ^⊥ + a})| + |S ∩ (S + γ)|`. -/
theorem greedy_parities_drop_le_folding {n : Nat} (f : Assignment n → Bool)
    (γ : Assignment n) (_hγ : γ ≠ vecZero n) (a : Assignment n) :
    let V := orthComp (Submodule.span (ZMod 2) {vecZMod γ})
    let S := fourierSupport ℚ (boolSign ℚ f)
    fourierSparsity ℚ (boolSign ℚ f) ≤
      fourierSparsity ℚ (boolSign ℚ (restrictFn f V a)) +
        (S ∩ (S.image (vecXor · γ))).card := by
  classical
  intro V S
  have horthV : orthComp V = Submodule.span (ZMod 2) {vecZMod γ} := orthComp_orthComp _
  let S_keep := S.filter fun s => vecXor s γ ∉ S
  have hfiber : ∀ s ∈ S_keep,
      ∀ s' ∈ S, adjointProj V s' = adjointProj V s → s' = s := by
    intro s hs s' hs' heq
    have hxor_zero : adjointProj V (vecXor s' s) = vecZero (subspaceDim V) := by
      rw [PNP.HHLAffineSubspaceFourierCore.adjointProj_xor, heq, vecXor_self]
    have hmem_orth : vecZMod (vecXor s' s) ∈ orthComp V :=
      (adjointProj_eq_zero_iff V (vecXor s' s)).mp hxor_zero
    rw [horthV, Submodule.mem_span_singleton] at hmem_orth
    obtain ⟨c, hc⟩ := hmem_orth
    have hc01 : c = 0 ∨ c = 1 := by
      have hlt := ZMod.val_lt c
      by_cases h0 : c.val = 0
      · left; rw [← ZMod.natCast_zmod_val c, h0]; simp
      · right
        have h1 : c.val = 1 := by omega
        rw [← ZMod.natCast_zmod_val c, h1]; simp
    rcases hc01 with rfl | rfl
    · rw [zero_smul] at hc
      have h0 : vecXor s' s = vecZero n := vecZMod_injective n (hc.symm.trans (vecZMod_zero n).symm)
      exact (vecXor_eq_zero_iff s' s).mp h0
    · rw [one_smul] at hc
      have heq_γ : vecXor s' s = γ := vecZMod_injective n hc.symm
      have hs'_eq : s' = vecXor s γ := by
        calc s' = vecXor (vecXor s' s) s := (vecXor_cancel_right s' s).symm
          _ = vecXor γ s := by rw [heq_γ]
          _ = vecXor s γ := vecXor_comm γ s
      rw [hs'_eq] at hs'
      exact False.elim ((Finset.mem_filter.mp hs).2 hs')
  have hmaps : ∀ s ∈ S_keep, adjointProj V s ∈ fourierSupport ℚ (boolSign ℚ (restrictFn f V a)) := by
    intro s hs
    rw [mem_fourierSupport]
    have hres : boolSign ℚ (restrictFn f V a) = restrictFn (boolSign ℚ f) V a := rfl
    rw [hres, fourierCoeff_restrictFn (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ f) V a (adjointProj V s)]
    have hsum_single :
        (∑ s' ∈ Finset.univ.filter (fun s' => adjointProj V s' = adjointProj V s),
          walshCharF ℚ s' a * fourierCoeff ℚ (boolSign ℚ f) s') =
        walshCharF ℚ s a * fourierCoeff ℚ (boolSign ℚ f) s := by
      rw [Finset.sum_eq_single s]
      · intro s' hs' hne
        have hadj : adjointProj V s' = adjointProj V s := (Finset.mem_filter.mp hs').2
        have hnotS : s' ∉ S := fun hs'S => hne (hfiber s hs s' hs'S hadj)
        have hcoeff0 : fourierCoeff ℚ (boolSign ℚ f) s' = 0 := by
          by_contra hnz; exact hnotS ((mem_fourierSupport _ _).mpr hnz)
        rw [hcoeff0, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩))
    rw [hsum_single]
    have hw : walshCharF ℚ s a ≠ 0 := by
      dsimp only [walshCharF, walshSignF]; cases f2Dot s a <;> norm_num
    have hcf : fourierCoeff ℚ (boolSign ℚ f) s ≠ 0 :=
      (mem_fourierSupport _ _).mp (Finset.mem_filter.mp hs).1
    exact mul_ne_zero hw hcf
  have hkeep_le : S_keep.card ≤ fourierSparsity ℚ (boolSign ℚ (restrictFn f V a)) := by
    refine Finset.card_le_card_of_injOn (adjointProj V)
      (fun s hs => hmaps s hs)
      (fun s₁ hs₁ s₂ hs₂ heq => (hfiber s₁ hs₁ s₂ (Finset.mem_filter.mp hs₂).1 heq.symm).symm)
  have hsplit : S.card ≤ S_keep.card + (S ∩ (S.image (vecXor · γ))).card := by
    have hsub : S ⊆ S_keep ∪ (S ∩ (S.image (vecXor · γ))) := by
      intro s hs
      by_cases hmem : vecXor s γ ∈ S
      · apply Finset.mem_union_right
        refine Finset.mem_inter.mpr ⟨hs, Finset.mem_image.mpr ⟨vecXor s γ, hmem, vecXor_cancel_right s γ⟩⟩
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hs, hmem⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change S.card ≤ fourierSparsity ℚ (boolSign ℚ (restrictFn f V a)) + (S ∩ (S.image (vecXor · γ))).card
  omega

/-- Concrete `Remark 1.4` greedy-folding obstruction for `subspaceAddrFn`: every hyperplane
parity query `γ ≠ 0` drops Fourier sparsity by at most `2^{5k+4}`, forcing `≥ 2^{k-4} - 1`
steps from `|S| ≥ 2^{6k}` down to a constant function (`|S| = 1`). -/
theorem subspaceAddrFn_greedy_step_drop_le {k : Nat} {ω : SubspaceTuple k}
    (hω : GoodSubspaceTuple ω) (γ : Assignment (7 * k + 2 ^ k))
    (hγ : γ ≠ vecZero (7 * k + 2 ^ k)) (a : Assignment (7 * k + 2 ^ k)) :
    let V := orthComp (Submodule.span (ZMod 2) {vecZMod γ})
    fourierSparsity ℚ (boolSign ℚ (subspaceAddrFn ω)) ≤
      fourierSparsity ℚ (boolSign ℚ (restrictFn (subspaceAddrFn ω) V a)) + 2 ^ (5 * k + 4) := by
  have h1 := greedy_parities_drop_le_folding (subspaceAddrFn ω) γ hγ a
  have h2 := claim2_6_folding_bound_repaired hω (vecZero (7 * k + 2 ^ k)) γ hγ.symm
  have him0 : (fourierSupport ℚ (boolSign ℚ (subspaceAddrFn ω))).image (vecXor · (vecZero (7 * k + 2 ^ k))) =
      fourierSupport ℚ (boolSign ℚ (subspaceAddrFn ω)) := by
    ext z
    simp [vecXor_zero_right]
  dsimp only at h2
  rw [him0] at h2
  omega

end

end PNP.TR23203LogRankRefutationXOR
