/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import PNP.KLMY21SparsityMBSAndNonBoolExtensions
import PNP.LovettDiscrepancyAndRankCore
import PNP.CommunicationComplexityClassesCore

/-!
# Log-Rank Theorem and Deterministic Lifting for AND-Functions (KLMY '21)

This module formalizes Sections 4 and 6 of Knop, Lovett, McGuire, and Yuan (*STOC 2021*,
`doi:10.1145/3406325.3450999`):

1. **AND-Lift & Exact Rank = Sparsity Identity (`Claim 4.1`):**
   Proves `klmy21_claim_4_1_rank_eq_spar : matRank (andLift f) = spar fR` via the explicit
   invertible Möbius factorization `boolMatrix (andLift f) = V * D * Vᵀ`.
2. **AND-Decision Trees, `0`-Decision Trees, & Sparsity/L1 Bounds (`Claims 4.2–4.4`, `Ex 4.5`):**
   - `klmy21_claim_4_2_pcc_le_two_anddt`: `P^{cc}(f_∧) ≤ 2 · P^{∧-dt}(f)`.
   - `klmy21_claim_4_3_spar_and_l1_le_three_pow_anddt`: anchored at depth `0`, proves both
     `spar(f) ≤ 3^d` and `‖f‖₁ ≤ 3^d` for any depth-`d` AND-decision tree.
   - `klmy21_claim_4_4_zeroDT_le_anddt` and `klmy21_claim_4_4_anddt_le_zeroDT_mul_clog`:
     `P^{0-dt}(f) ≤ P^{∧-dt}(f) ≤ P^{0-dt}(f) · ⌈log₂(n + 1)⌉`.
   - `klmy21_example_4_5_zeroDT_vs_anddt`: for `n ≥ 3`, `example45Fn n` has `0`-depth `≤ 2` and
     exact sparsity `2n - 3`, forcing `2n - 3 ≤ 3^d` for any depth-`d` AND-decision tree.
3. **Log-Rank Theorem for ALL AND-Functions (`Lemma 4.6`, `Theorem 1.2`, `Claim 6.4`):**
   - `klmy21_lemma_4_6_zeroDT_le_fmbs_log`: repaired direct `|M(f')|` tracking proving
     `P^{0-dt}(f) ≤ ⌊FMBS(f) · ln |M(f)|⌋ + 1` (and `0` if `|M(f)| = 0`).
   - `klmy21_theorem_1_2_log_rank_and_functions`: `P^{∧-dt}(f) = O((log r)⁵ log n)` and
     `P^{cc}(f_∧) = O((log r)⁵ log n)` where `r = matRank (andLift f) = spar(f)`.
   - `klmy21_claim_6_4_l1_norm_bound`: `spar(f) ≤ ‖f‖₁ ≤ 3^{(8 L⁵ + 1) · ⌈log₂(n + 1)⌉}`.
4. **Unique-Disjointness Embedding, Public Razborov '92 Corruption Bound, Repaired Polarized
   `Corollary 4.9`, Deterministic AND-Lifting (`Theorem 1.3`), & `Example 6.3`:**
   - `klmy21_claim_4_7_embed_udisj_true`, `klmy21_claim_4_7_embed_udisj_false`, and
     `klmy21_claim_4_7_embed_udisj`: polarized and unpolarized `UDISJ_k` embeddings.
   - Public self-contained Razborov (1992) corruption lower bounds on `UDISJ_{192r - 1}` for
     `N¹` (`udisj_n1_lb`), `P^{cc}` (`udisj_cc_lb`), and `BPP^{cc}` (`udisj_bpp_lb`) — strictly
     negation-closed and polarized classes only.
   - Repaired `Corollary 4.9`: `MBS(f) = O(P^{cc}(f_∧))`, `MBS(f) = O(BPP^{cc}(f_∧))`,
     `MBS₁(f) = O(N¹(f_∧))`, `MBS₀(f) = O(N⁰(f_∧))`, plus the explicit `OR_n` counterexample
     (`klmy21_cor_4_9_np_counterexample`) showing `MBS(OR_n) = n` while
     `N¹((OR_n)_∧) ≤ ⌈log₂ n⌉`.
   - `klmy21_theorem_1_3_deterministic_and_lifting`:
     `P^{∧-dt}(f) ≤ (6 · (192 C + 958)² · C + 1) · ⌈log₂(n + 1)⌉` for `C = P^{cc}(f_∧)`.
   - `klmy21_example_6_3_threshold_bpp_vs_spar`: for `n ≥ 2`, `|x| ≥ n - 1` has exact sparsity
     `n + 1` yet `BPP^{cc}(f_∧) ≤ 8`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.KLMY21ANDLogRankAndLiftingTheorem

open Finset Matrix
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal bitVal_true bitVal_false mono mono_eq_ite mono_empty
  mono_mul)
open PNP.DeterministicQueryLiftingCore (QueryDT dtComputeFn DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore (BoolRect MonoRectCover UnambigRectPartition
  HasN1Cost HasN0Cost HasBPPCost PubRandProtocol negFn hasN0Cost_iff_hasN1Cost_neg
  hasBPP_neg hasCC_to_hasU1 hasU1_to_hasN1 detComm_to_unambigRectPartition countFin
  countFin_add_countFin_not majority_amp_two_pow majorityProtocol majorityProtocol_eval
  majorityProtocol_ccCost_le finPowEquiv protMapOut protMapOut_eval protMapOut_ccCost)
open PNP.LovettDiscrepancyAndRankCore (boolMatrix matRank mehlhorn_schmidt_rank_le_two_pow_ccCost)
open PNP.KLMY21MonomialHittingSetLPAndMBS
open PNP.KLMY21SparsityMBSAndNonBoolExtensions

/-! ## Section 1: AND-Lift and Claim 4.1 (`matRank (andLift f) = spar f`) -/

section Claim41

variable {n : ℕ}

/-- The two-party AND-lifted Boolean function `f_∧(x, y) = f(x ∧ y)`. -/
def andLift (f : Assignment n → Bool) : Assignment n → Assignment n → Bool :=
  fun x y => f (assignAnd x y)

/-- Alternating sum over the powerset of a finite set `K`: equals `1` if `K = ∅` and `0` otherwise. -/
theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (K : Finset α) :
    ∑ A ∈ K.powerset, (-1 : ℝ) ^ A.card = if K = ∅ then 1 else 0 := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hneg : ∑ A ∈ s.powerset, (-1 : ℝ) ^ (insert a A).card =
            - ∑ A ∈ s.powerset, (-1 : ℝ) ^ A.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun A hA => ?_
          have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
          rw [Finset.card_insert_of_notMem haA, pow_succ]; ring
        rw [hneg, add_neg_cancel, ite_eq_right (Finset.insert_ne_empty a s)]
      · intro A hA B hB hEq
        have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
        have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
        have := congrArg (fun T => T.erase a) hEq
        rwa [Finset.erase_insert haA, Finset.erase_insert haB] at this
    · rw [Finset.disjoint_left]
      intro A hA hImg
      rcases Finset.mem_image.mp hImg with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))

/-- Rank of a real diagonal matrix equals the number of nonzero diagonal entries. -/
theorem rank_diagonal_eq_card_support {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal d).rank = (Finset.univ.filter fun i : ι => d i ≠ 0).card := by
  classical
  let supp : Finset ι := Finset.univ.filter fun i => d i ≠ 0
  have hmem : ∀ v : ι → ℝ,
      v ∈ LinearMap.range (Matrix.diagonal d).mulVecLin ↔ ∀ i : ι, d i = 0 → v i = 0 := by
    intro v
    constructor
    · rintro ⟨x, rfl⟩ i hi
      simp [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, hi]
    · intro hv
      refine ⟨fun i => if d i = 0 then 0 else (d i)⁻¹ * v i, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
      by_cases hi : d i = 0
      · simp [hi, hv i hi]
      · simp only [hi, ↓reduceIte]
        rw [← mul_assoc, mul_inv_cancel₀ hi, one_mul]
  let e : LinearMap.range (Matrix.diagonal d).mulVecLin ≃ₗ[ℝ] (supp → ℝ) :=
    { toFun := fun v i => v.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w =>
        ⟨fun i => if hi : i ∈ supp then w ⟨i, hi⟩ else 0,
          (hmem _).mpr fun i hi => by
            have hnot : i ∉ supp := by simp [supp, hi]
            simp [hnot]⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        ext i
        dsimp only
        by_cases hi : i ∈ supp
        · simp [hi]
        · have hd0 : d i = 0 := by
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            exact hi
          simp [hi, (hmem v).mp hv i hd0]
      right_inv := fun w => by
        ext ⟨i, hi⟩
        simp [hi] }
  rw [Matrix.rank, LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]

/-- **KLMY '21 Claim 4.1 (`klmy21_claim_4_1_rank_eq_spar`):**
For every Boolean function `f : {0, 1}^n → Bool`, the real rank of the communication matrix of
`f_∧(x, y) = f(x ∧ y)` equals its multilinear monomial sparsity `spar(f)`. -/
theorem klmy21_claim_4_1_rank_eq_spar (f : Assignment n → Bool) :
    matRank (andLift f) = spar (fun x => bitVal ℝ (f x)) := by
  classical
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
  let V : Matrix (Assignment n) (Finset (Fin n)) ℝ := Matrix.of fun x S => mono ℝ S x
  let D : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := Matrix.diagonal (mlCoeff fR)
  let U : Matrix (Finset (Fin n)) (Assignment n) ℝ := Matrix.of fun S x =>
    if assignToSet x ⊆ S then (-1 : ℝ) ^ (S.card - (assignToSet x).card) else 0
  have hfac : boolMatrix (andLift f) = V * D * Vᵀ := by
    ext x y
    simp only [boolMatrix, andLift, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      V, D, Matrix.diagonal_apply]
    have hinner : ∀ S : Finset (Fin n),
        (∑ T : Finset (Fin n), mono ℝ T x * if T = S then mlCoeff fR T else 0) =
          mono ℝ S x * mlCoeff fR S := by
      intro S
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ S) h
    simp_rw [hinner]
    have hsum : ∑ S : Finset (Fin n), mono ℝ S x * mlCoeff fR S * mono ℝ S y =
        ∑ S : Finset (Fin n), mlCoeff fR S * mono ℝ S (assignAnd x y) :=
      Finset.sum_congr rfl fun S _ => by rw [mono_assignAnd]; ring
    rw [hsum, ← mlCoeff_eval fR (assignAnd x y)]
    rfl
  have hUV : U * V = 1 := by
    ext S T
    simp only [Matrix.mul_apply, U, V, Matrix.of_apply, Matrix.one_apply]
    have hsum_set : ∑ x : Assignment n,
          (if assignToSet x ⊆ S then (-1 : ℝ) ^ (S.card - (assignToSet x).card) else 0) *
            mono ℝ T x =
        ∑ R : Finset (Fin n),
          if T ⊆ R ∧ R ⊆ S then (-1 : ℝ) ^ (S.card - R.card) else 0 := by
      refine Finset.sum_bij (fun x _ => assignToSet x) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ hEq
        have := congrArg setToAssign hEq
        simpa [setToAssign_assignToSet] using this
      · intro R _; exact ⟨setToAssign R, Finset.mem_univ _, assignToSet_setToAssign R⟩
      · intro x _
        rw [mono_eq_ite_subset]
        by_cases h1 : assignToSet x ⊆ S <;> by_cases h2 : T ⊆ assignToSet x <;> simp [h1, h2]
    rw [hsum_set]
    by_cases hTS : T ⊆ S
    · have hbij : (∑ R : Finset (Fin n),
          if T ⊆ R ∧ R ⊆ S then (-1 : ℝ) ^ (S.card - R.card) else 0) =
          ∑ A ∈ (S \ T).powerset, (-1 : ℝ) ^ A.card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun R _ => S \ R) ?_ ?_ ?_ ?_
        · intro R hR
          obtain ⟨hTR, hRS⟩ := (Finset.mem_filter.mp hR).2
          rw [Finset.mem_powerset]
          intro i hi
          obtain ⟨hiS, hiR⟩ := Finset.mem_sdiff.mp hi
          exact Finset.mem_sdiff.mpr ⟨hiS, fun hiT => hiR (hTR hiT)⟩
        · intro R₁ hR₁ R₂ hR₂ hEq
          have h1 := (Finset.mem_filter.mp hR₁).2.2
          have h2 := (Finset.mem_filter.mp hR₂).2.2
          calc R₁ = S \ (S \ R₁) := (Finset.sdiff_sdiff_eq_self h1).symm
            _ = S \ (S \ R₂) := by rw [hEq]
            _ = R₂ := Finset.sdiff_sdiff_eq_self h2
        · intro A hA
          have hAsub : A ⊆ S \ T := Finset.mem_powerset.mp hA
          have hAS : A ⊆ S := hAsub.trans Finset.sdiff_subset
          refine ⟨S \ A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.sdiff_subset⟩,
            Finset.sdiff_sdiff_eq_self hAS⟩
          intro i hiT
          exact Finset.mem_sdiff.mpr ⟨hTS hiT, fun hiA => (Finset.mem_sdiff.mp (hAsub hiA)).2 hiT⟩
        · intro R hR
          rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hR).2.2]
      rw [hbij, sum_powerset_neg_one_pow]
      by_cases hEq : S = T
      · subst hEq; simp
      · have hne : S \ T ≠ ∅ := fun h => hEq (Finset.Subset.antisymm
          (Finset.sdiff_eq_empty_iff_subset.mp h) hTS)
        rw [ite_eq_right hne, ite_eq_right hEq]
    · have hne : S ≠ T := fun h => hTS (h ▸ Finset.Subset.refl T)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun R _ => ?_
      have hnot : ¬ (T ⊆ R ∧ R ⊆ S) := fun h => hTS (h.1.trans h.2)
      simp [hnot]
  have hVtUt : Vᵀ * Uᵀ = 1 := by
    rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  have hD_eq : D = U * boolMatrix (andLift f) * Uᵀ := by
    symm
    calc U * boolMatrix (andLift f) * Uᵀ
        = U * (V * D * Vᵀ) * Uᵀ := by rw [hfac]
      _ = (U * V) * D * (Vᵀ * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hUV, hVtUt, Matrix.one_mul, Matrix.mul_one]
  have hle1 : (boolMatrix (andLift f)).rank ≤ D.rank := by
    rw [hfac]
    exact (Matrix.rank_mul_le_left (V * D) Vᵀ).trans (Matrix.rank_mul_le_right V D)
  have hle2 : D.rank ≤ (boolMatrix (andLift f)).rank := by
    rw [hD_eq]
    exact (Matrix.rank_mul_le_left (U * boolMatrix (andLift f)) Uᵀ).trans
      (Matrix.rank_mul_le_right U (boolMatrix (andLift f)))
  unfold matRank
  rw [le_antisymm hle1 hle2, rank_diagonal_eq_card_support]
  rfl

end Claim41

/-! ## Section 2: `ANDDT`, `zeroDepth`, Claims 4.2–4.4, and Example 4.5 -/

section ANDDTAndZeroDT

variable {n : ℕ}

/-- An AND-decision tree over `n` Boolean variables outputting values in `α`: each internal node
queries the conjunction `⋀_{i ∈ S} x_i` of a subset `S ⊆ Fin n`. -/
inductive ANDDT (n : ℕ) (α : Type) where
  -- Leaf outputting a constant value `out`.
  | leaf (out : α) : ANDDT n α
  -- Internal node branching on `∀ i ∈ S, x i = true`.
  | branch (S : Finset (Fin n)) (onFalse onTrue : ANDDT n α) : ANDDT n α

/-- Evaluation of an `ANDDT` on input `x : Assignment n`. -/
def ANDDT.eval {α : Type} : ANDDT n α → Assignment n → α
  | .leaf out, _ => out
  | .branch S fB tB, x => if ∀ i ∈ S, x i = true then tB.eval x else fB.eval x

/-- Worst-case query depth of an `ANDDT`. -/
def ANDDT.depth {α : Type} : ANDDT n α → ℕ
  | .leaf _ => 0
  | .branch _ fB tB => max fB.depth tB.depth + 1

/-- Predicate `P^{∧-dt}(f) ≤ d`: `f` is computed by an `ANDDT` of depth at most `d`. -/
def HasANDDTDepth {α : Type} (f : Assignment n → α) (d : ℕ) : Prop :=
  ∃ t : ANDDT n α, t.depth ≤ d ∧ ∀ x : Assignment n, t.eval x = f x

/-- Monotonicity of `HasANDDTDepth` in the depth bound `d`. -/
theorem HasANDDTDepth.mono {α : Type} {f : Assignment n → α} {d₁ d₂ : ℕ}
    (h : HasANDDTDepth f d₁) (hle : d₁ ≤ d₂) : HasANDDTDepth f d₂ := by
  obtain ⟨t, ht, heval⟩ := h
  exact ⟨t, ht.trans hle, heval⟩

/-- Compile an `ANDDT` into a two-party deterministic communication protocol for `f_∧(x, y)` using
at most `2` bits per AND-query (Alice sends `⋀_{i ∈ S} x_i`; if `true`, Bob sends `⋀_{i ∈ S} y_i`). -/
def anddtToProtocol {α : Type} : ANDDT n α → DetCommProtocol (Assignment n) (Assignment n) α
  | .leaf out => .leaf out
  | .branch S fB tB =>
      .alice (fun x => decide (∀ i ∈ S, x i = true))
        (anddtToProtocol fB)
        (.bob (fun y => decide (∀ i ∈ S, y i = true))
          (anddtToProtocol fB)
          (anddtToProtocol tB))

/-- `anddtToProtocol t` evaluates identically to `t.eval (assignAnd x y)`. -/
theorem anddtToProtocol_eval {α : Type} (t : ANDDT n α) (x y : Assignment n) :
    (anddtToProtocol t).eval x y = t.eval (assignAnd x y) := by
  induction t with
  | leaf out => rfl
  | branch S fB tB ihF ihT =>
    dsimp only [anddtToProtocol, DetCommProtocol.eval, ANDDT.eval]
    by_cases hx : ∀ i ∈ S, x i = true
    · simp only [decide_eq_true hx, ↓reduceIte]
      by_cases hy : ∀ i ∈ S, y i = true
      · simp only [decide_eq_true hy, ↓reduceIte, ihT]
        rw [ite_eq_left]
        intro i hi; simp [assignAnd, hx i hi, hy i hi]
      · simp only [decide_eq_false hy, Bool.false_eq_true, ↓reduceIte, ihF]
        rw [ite_eq_right]
        intro hall
        exact hy fun i hi => by
          have := hall i hi; simp [assignAnd] at this; exact this.2
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, ihF]
      rw [ite_eq_right]
      intro hall
      exact hx fun i hi => by
        have := hall i hi; simp [assignAnd] at this; exact this.1

/-- `anddtToProtocol t` has communication cost at most `2 * t.depth`. -/
theorem anddtToProtocol_ccCost {α : Type} (t : ANDDT n α) :
    (anddtToProtocol t).ccCost ≤ 2 * t.depth := by
  induction t with
  | leaf _ => simp [anddtToProtocol, DetCommProtocol.ccCost, ANDDT.depth]
  | branch _ fB tB ihF ihT =>
    simp only [anddtToProtocol, DetCommProtocol.ccCost, ANDDT.depth]
    omega

/-- **KLMY '21 Claim 4.2 (`klmy21_claim_4_2_pcc_le_two_anddt`):**
Every AND-decision tree of depth `d` computing `f` compiles to a deterministic communication
protocol of cost at most `2 * d` computing `f_∧`. -/
theorem klmy21_claim_4_2_pcc_le_two_anddt {f : Assignment n → Bool} {d : ℕ}
    (h : HasANDDTDepth f d) : HasCCCost (andLift f) (2 * d) := by
  obtain ⟨t, ht, heval⟩ := h
  refine ⟨anddtToProtocol t, (anddtToProtocol_ccCost t).trans (by omega), fun x y => ?_⟩
  rw [anddtToProtocol_eval, heval]
  rfl

/-- Helper: `mlL1Norm` is subadditive under pointwise addition. -/
theorem mlL1Norm_add_le (f g : Assignment n → ℝ) :
    mlL1Norm (fun x => f x + g x) ≤ mlL1Norm f + mlL1Norm g := by
  unfold mlL1Norm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [mlCoeff_add]
  exact abs_add_le _ _

/-- Helper: negating a function preserves its multilinear `L₁` norm. -/
theorem mlL1Norm_neg (f : Assignment n → ℝ) :
    mlL1Norm (fun x => -f x) = mlL1Norm f := by
  unfold mlL1Norm
  refine Finset.sum_congr rfl fun S _ => ?_
  have hneg : mlCoeff (fun x => -f x) S = -mlCoeff f S := by
    have h1 := mlCoeff_const_mul (-1 : ℝ) f S
    simpa using h1
  rw [hneg, abs_neg]

/-- Helper: multiplying by a single monomial `mono ℝ S` never increases sparsity or `mlL1Norm`. -/
theorem spar_and_l1_mul_mono_le (S : Finset (Fin n)) (g : Assignment n → ℝ) :
    spar (fun x => mono ℝ S x * g x) ≤ spar g ∧
    mlL1Norm (fun x => mono ℝ S x * g x) ≤ mlL1Norm g := by
  classical
  have hmono_spar : spar (mono ℝ S) ≤ 1 := by
    have hrep : ∀ x : Assignment n, mono ℝ S x =
        ∑ T : Finset (Fin n), (if T = S then (1 : ℝ) else 0) * mono ℝ T x := by
      intro x
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ S) h
    have hcoeff : mlCoeff (mono ℝ S) = fun T => if T = S then 1 else 0 :=
      (mlCoeff_unique hrep).symm
    have hsub : mlSupport (mono ℝ S) ⊆ {S} := by
      intro T hT; rw [mem_mlSupport, hcoeff] at hT; rw [Finset.mem_singleton]
      by_contra hne; exact hT (by simp [hne])
    exact (Finset.card_le_card hsub).trans (by simp)
  have hspar : spar (fun x => mono ℝ S x * g x) ≤ spar g :=
    (spar_mul_le (mono ℝ S) g).trans (by simpa using Nat.mul_le_mul_right (spar g) hmono_spar)
  let c : Finset (Fin n) → ℝ := fun U =>
    ∑ T ∈ Finset.univ.filter (fun T => S ∪ T = U), mlCoeff g T
  have hrep : ∀ x : Assignment n,
      mono ℝ S x * g x = ∑ U : Finset (Fin n), c U * mono ℝ U x := by
    intro x
    rw [mlCoeff_eval g x, Finset.mul_sum]
    have hmul : ∑ T : Finset (Fin n), mono ℝ S x * (mlCoeff g T * mono ℝ T x) =
        ∑ T : Finset (Fin n), mlCoeff g T * mono ℝ (S ∪ T) x :=
      Finset.sum_congr rfl fun T _ => by rw [← mono_mul ℝ S T x]; ring
    rw [hmul]
    have hgroup : ∑ U : Finset (Fin n), c U * mono ℝ U x =
        ∑ U : Finset (Fin n),
          ∑ T ∈ Finset.univ.filter (fun T => S ∪ T = U), mlCoeff g T * mono ℝ (S ∪ T) x := by
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp only [c]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
    rw [hgroup, ← Finset.sum_fiberwise_of_maps_to (g := fun T : Finset (Fin n) => S ∪ T)
      (fun _ _ => Finset.mem_univ _)]
  have hcoeff : mlCoeff (fun x => mono ℝ S x * g x) = c := (mlCoeff_unique hrep).symm
  have hl1 : mlL1Norm (fun x => mono ℝ S x * g x) ≤ mlL1Norm g := by
    unfold mlL1Norm
    rw [hcoeff]
    calc ∑ U : Finset (Fin n), |c U|
        ≤ ∑ U : Finset (Fin n), ∑ T ∈ Finset.univ.filter (fun T => S ∪ T = U), |mlCoeff g T| :=
          Finset.sum_le_sum fun U _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ T : Finset (Fin n), |mlCoeff g T| :=
          Finset.sum_fiberwise_of_maps_to (g := fun T : Finset (Fin n) => S ∪ T)
            (fun _ _ => Finset.mem_univ _) _
  exact ⟨hspar, hl1⟩

/-- Step inequality for Claim 4.3: combining two functions via an AND-query `S` satisfies
`spar ≤ 2 * spar fBR + spar tBR` and `mlL1Norm ≤ 2 * mlL1Norm fBR + mlL1Norm tBR`. -/
private theorem claim_4_3_branch_step (S : Finset (Fin n)) (fBR tBR : Assignment n → ℝ) :
    let h : Assignment n → ℝ := fun x => (fBR x + mono ℝ S x * tBR x) + -(mono ℝ S x * fBR x)
    spar h ≤ spar fBR + spar tBR + spar fBR ∧
    mlL1Norm h ≤ mlL1Norm fBR + mlL1Norm tBR + mlL1Norm fBR := by
  intro h
  have hneg_spar : spar (fun x => -(mono ℝ S x * fBR x)) ≤ spar fBR := by
    have h1 := spar_const_mul_le (-1 : ℝ) (fun x => mono ℝ S x * fBR x)
    have h2 : (fun x => -(mono ℝ S x * fBR x)) =
        (fun x => (-1 : ℝ) * (mono ℝ S x * fBR x)) := funext fun _ => by ring
    rw [h2]
    exact h1.trans (spar_and_l1_mul_mono_le S fBR).1
  have hspar : spar h ≤ spar fBR + spar tBR + spar fBR := by
    calc spar h
        ≤ spar (fun x => fBR x + mono ℝ S x * tBR x) +
            spar (fun x => -(mono ℝ S x * fBR x)) := spar_add_le _ _
      _ ≤ (spar fBR + spar (fun x => mono ℝ S x * tBR x)) + spar fBR :=
          Nat.add_le_add (spar_add_le _ _) hneg_spar
      _ ≤ (spar fBR + spar tBR) + spar fBR :=
          Nat.add_le_add_right (Nat.add_le_add_left (spar_and_l1_mul_mono_le S tBR).1 _) _
  have hl1 : mlL1Norm h ≤ mlL1Norm fBR + mlL1Norm tBR + mlL1Norm fBR := by
    have h1 := mlL1Norm_add_le (fun x => fBR x + mono ℝ S x * tBR x)
      (fun x => -(mono ℝ S x * fBR x))
    have h2 := mlL1Norm_add_le fBR (fun x => mono ℝ S x * tBR x)
    have h3 := mlL1Norm_neg (fun x => mono ℝ S x * fBR x)
    have h4 := (spar_and_l1_mul_mono_le S tBR).2
    have h5 := (spar_and_l1_mul_mono_le S fBR).2
    linarith
  exact ⟨hspar, hl1⟩

/-- **KLMY '21 Claim 4.3 (Anchored at `d = 0`, proving both Sparsity and `L₁` bounds):**
If `f : {0, 1}^n → Bool` is computed by an AND-decision tree of depth `d`, then
`spar(f) ≤ 3 ^ d` and `‖f‖₁ ≤ 3 ^ d`. -/
theorem klmy21_claim_4_3_spar_and_l1_le_three_pow_anddt {f : Assignment n → Bool} {d : ℕ}
    (h : HasANDDTDepth f d) :
    let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
    spar fR ≤ 3 ^ d ∧ mlL1Norm fR ≤ (3 : ℝ) ^ d := by
  intro fR
  obtain ⟨t, ht, heval⟩ := h
  have htree : ∀ u : ANDDT n Bool,
      spar (fun x => bitVal ℝ (u.eval x)) ≤ 3 ^ u.depth ∧
      mlL1Norm (fun x => bitVal ℝ (u.eval x)) ≤ (3 : ℝ) ^ u.depth := by
    intro u
    induction u with
    | leaf b =>
      have hspar : spar (fun _ : Assignment n => bitVal ℝ b) ≤ 1 := spar_const_le _
      have hl1 : mlL1Norm (fun _ : Assignment n => bitVal ℝ b) ≤ 1 := by
        have hrep : ∀ x : Assignment n, bitVal ℝ b =
            ∑ S : Finset (Fin n), (if S = ∅ then bitVal ℝ b else 0) * mono ℝ S x := by
          intro x
          rw [Finset.sum_eq_single ∅]
          · simp
          · intro S _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hcoeff : mlCoeff (fun _ : Assignment n => bitVal ℝ b) =
            fun S => if S = ∅ then bitVal ℝ b else 0 := (mlCoeff_unique hrep).symm
        unfold mlL1Norm
        rw [hcoeff, Finset.sum_eq_single ∅]
        · cases b <;> simp [bitVal]
        · intro S _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simpa [ANDDT.eval, ANDDT.depth] using And.intro hspar hl1
    | branch S fB tB ihF ihT =>
      let fBR : Assignment n → ℝ := fun x => bitVal ℝ (fB.eval x)
      let tBR : Assignment n → ℝ := fun x => bitVal ℝ (tB.eval x)
      have hdecomp : (fun x => bitVal ℝ ((ANDDT.branch S fB tB).eval x)) =
          fun x => (fBR x + mono ℝ S x * tBR x) + -(mono ℝ S x * fBR x) := by
        funext x
        dsimp only [ANDDT.eval, fBR, tBR]
        rw [mono_eq_ite]
        by_cases hS : ∀ i ∈ S, x i = true
        · rw [ite_eq_left hS, ite_eq_left hS]; ring
        · rw [ite_eq_right hS, ite_eq_right hS]; ring
      rw [hdecomp]
      have hstep := claim_4_3_branch_step S fBR tBR
      have hpowF : 3 ^ fB.depth ≤ 3 ^ max fB.depth tB.depth :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have hpowT : 3 ^ tB.depth ≤ 3 ^ max fB.depth tB.depth :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      have hpowFR : (3 : ℝ) ^ fB.depth ≤ (3 : ℝ) ^ max fB.depth tB.depth := by exact_mod_cast hpowF
      have hpowTR : (3 : ℝ) ^ tB.depth ≤ (3 : ℝ) ^ max fB.depth tB.depth := by exact_mod_cast hpowT
      simp only [ANDDT.depth, pow_succ]
      constructor
      · have h1 : spar fBR ≤ 3 ^ fB.depth := ihF.1
        have h2 : spar tBR ≤ 3 ^ tB.depth := ihT.1
        have h3 := hstep.1
        omega
      · have h1 : mlL1Norm fBR ≤ (3 : ℝ) ^ fB.depth := ihF.2
        have h2 : mlL1Norm tBR ≤ (3 : ℝ) ^ tB.depth := ihT.2
        have h3 := hstep.2
        linarith
  have hfun : fR = fun x => bitVal ℝ (t.eval x) := funext fun x => by simp [fR, heval x]
  rw [hfun]
  have h1 := (htree t).1.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 3) ht)
  have h2 : mlL1Norm (fun x => bitVal ℝ (t.eval x)) ≤ (3 : ℝ) ^ d := by
    have hpow : ((3 ^ t.depth : ℕ) : ℝ) ≤ ((3 ^ d : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) ht
    exact (htree t).2.trans (by simpa using hpow)
  exact ⟨h1, h2⟩

/-- The `0`-depth of a standard Boolean query decision tree `QueryDT n α`: the maximum number of
`false`-branches taken along any root-to-leaf path. -/
def zeroDepth {α : Type} : QueryDT n α → ℕ
  | .leaf _ => 0
  | .branch _ k => max (zeroDepth (k false) + 1) (zeroDepth (k true))

/-- Predicate `P^{0-dt}(f) ≤ d`: `f` is computed by a standard decision tree of `0`-depth `≤ d`. -/
def HasZeroDTDepth {α : Type} (f : Assignment n → α) (d : ℕ) : Prop :=
  ∃ t : QueryDT n α, zeroDepth t ≤ d ∧ dtComputeFn t f

/-- Monotonicity of `HasZeroDTDepth` in the depth bound `d`. -/
theorem HasZeroDTDepth.mono {α : Type} {f : Assignment n → α} {d₁ d₂ : ℕ}
    (h : HasZeroDTDepth f d₁) (hle : d₁ ≤ d₂) : HasZeroDTDepth f d₂ := by
  obtain ⟨t, ht, hcomp⟩ := h
  exact ⟨t, ht.trans hle, hcomp⟩

/-- Sequential simulation of an AND-query on a list of variables `L`: branches to `fB` on the first
`false` bit and to `tB` if all bits in `L` are `true`. -/
def simANDList {α : Type} : List (Fin n) → QueryDT n α → QueryDT n α → QueryDT n α
  | [], _, tB => tB
  | i :: rest, fB, tB => .branch i (fun b => if b then simANDList rest fB tB else fB)

/-- Evaluation of `simANDList`. -/
theorem simANDList_eval {α : Type} (L : List (Fin n)) (fB tB : QueryDT n α) (x : Assignment n) :
    (simANDList L fB tB).eval x = if ∀ i ∈ L, x i = true then tB.eval x else fB.eval x := by
  induction L with
  | nil => simp [simANDList]
  | cons i rest ih =>
    dsimp only [simANDList, PNP.QueryTFNP.QueryDT.eval]
    cases hx : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right]
      intro hall; have := hall i List.mem_cons_self; rw [hx] at this; cases this
    · simp only [↓reduceIte, ih]
      by_cases hrest : ∀ j ∈ rest, x j = true
      · rw [ite_eq_left hrest, ite_eq_left]
        intro j hj; rcases List.mem_cons.mp hj with rfl | hj'; exacts [hx, hrest j hj']
      · rw [ite_eq_right hrest, ite_eq_right]
        intro hall; exact hrest fun j hj => hall j (List.mem_cons_of_mem i hj)

/-- `0`-depth bound for `simANDList`. -/
theorem zeroDepth_simANDList_le {α : Type} (L : List (Fin n)) (fB tB : QueryDT n α) :
    zeroDepth (simANDList L fB tB) ≤ max (zeroDepth fB + 1) (zeroDepth tB) := by
  induction L with
  | nil => simp [simANDList]
  | cons i rest ih =>
    dsimp only [simANDList, zeroDepth]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- Compile an `ANDDT` into a `QueryDT` preserving depth as `0`-depth. -/
noncomputable def anddtToZeroDT {α : Type} : ANDDT n α → QueryDT n α
  | .leaf out => .leaf out
  | .branch S fB tB => simANDList S.toList (anddtToZeroDT fB) (anddtToZeroDT tB)

/-- **KLMY '21 Claim 4.4 (Direction 1: `P^{0-dt}(f) ≤ P^{∧-dt}(f)`):** -/
theorem klmy21_claim_4_4_zeroDT_le_anddt {α : Type} {f : Assignment n → α} {d : ℕ}
    (h : HasANDDTDepth f d) : HasZeroDTDepth f d := by
  obtain ⟨t, ht, heval⟩ := h
  have hsim : ∀ u : ANDDT n α, zeroDepth (anddtToZeroDT u) ≤ u.depth ∧
      ∀ x : Assignment n, (anddtToZeroDT u).eval x = u.eval x := by
    intro u
    induction u with
    | leaf out => exact ⟨Nat.le_refl 0, fun _ => rfl⟩
    | branch S fB tB ihF ihT =>
      constructor
      · dsimp only [anddtToZeroDT, ANDDT.depth]
        have h1 := zeroDepth_simANDList_le S.toList (anddtToZeroDT fB) (anddtToZeroDT tB)
        omega
      · intro x
        dsimp only [anddtToZeroDT, ANDDT.eval]
        rw [simANDList_eval, ihF.2 x, ihT.2 x]
        have hiff : (∀ i ∈ S.toList, x i = true) ↔ (∀ i ∈ S, x i = true) := by
          simp [Finset.mem_toList]
        by_cases hS : ∀ i ∈ S, x i = true
        · rw [ite_eq_left (hiff.mpr hS), ite_eq_left hS]
        · rw [ite_eq_right (fun h' => hS (hiff.mp h')), ite_eq_right hS]
  exact ⟨anddtToZeroDT t, (hsim t).1.trans ht, fun x => (hsim t).2 x |>.trans (heval x)⟩

/-- Prune repeated queries from a `QueryDT n α` given partial knowledge `known : Fin n → Option Bool`. -/
def pruneQueryDT {α : Type} (known : Fin n → Option Bool) : QueryDT n α → QueryDT n α
  | .leaf a => .leaf a
  | .branch i k =>
      match known i with
      | some b => pruneQueryDT known (k b)
      | none =>
          .branch i fun b =>
            pruneQueryDT (fun j => if j = i then some b else known j) (k b)

/-- `pruneQueryDT` preserves evaluation on every assignment consistent with `known`. -/
theorem pruneQueryDT_eval {α : Type} (t : QueryDT n α) :
    ∀ (known : Fin n → Option Bool) (x : Assignment n),
      (∀ i b, known i = some b → x i = b) →
      (pruneQueryDT known t).eval x = t.eval x := by
  induction t with
  | leaf a => intro _ _ _; rfl
  | branch i k ih =>
    intro known x hcons
    cases hki : known i with
    | some b =>
      have hxb : x i = b := hcons i b hki
      simp only [pruneQueryDT, hki, PNP.QueryTFNP.QueryDT.eval, hxb]
      exact ih b known x hcons
    | none =>
      simp only [pruneQueryDT, hki, PNP.QueryTFNP.QueryDT.eval]
      refine ih (x i) (fun j => if j = i then some (x i) else known j) x fun j b hj => ?_
      by_cases hji : j = i
      · subst hji; simp at hj; exact hj
      · simp [hji] at hj; exact hcons j b hj

/-- Pruning never increases `zeroDepth`. -/
theorem zeroDepth_pruneQueryDT_le {α : Type} (t : QueryDT n α) :
    ∀ known : Fin n → Option Bool, zeroDepth (pruneQueryDT known t) ≤ zeroDepth t := by
  induction t with
  | leaf _ => intro _; exact Nat.le_refl 0
  | branch i k ih =>
    intro known
    cases hki : known i with
    | some b =>
      simp only [pruneQueryDT, hki]
      have h1 := ih b known
      cases b <;> dsimp only [zeroDepth] <;> omega
    | none =>
      simp only [pruneQueryDT, hki, zeroDepth]
      have hF := ih false (fun j => if j = i then some false else known j)
      have hT := ih true (fun j => if j = i then some true else known j)
      omega

/-- Extract the all-`true` spine of a `QueryDT`: returns the list of `(i, falseBranch)` pairs
queried along the all-`true` path together with the all-`true` leaf output. -/
def trueSpine {α : Type} : QueryDT n α → List (Fin n × QueryDT n α) × α
  | .leaf a => ([], a)
  | .branch i k =>
      let res := trueSpine (k true)
      ((i, k false) :: res.1, res.2)

/-- Every `false`-branch hanging off the `trueSpine` has `zeroDepth + 1 ≤ zeroDepth t`. -/
theorem trueSpine_zeroDepth_lt {α : Type} (t : QueryDT n α) :
    ∀ p ∈ (trueSpine t).1, zeroDepth p.2 + 1 ≤ zeroDepth t := by
  induction t with
  | leaf _ => intro _ h; simp [trueSpine] at h
  | branch i k ih =>
    intro p hp
    dsimp only [trueSpine] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · dsimp only [zeroDepth]; omega
    · have h1 := ih true p hp'
      dsimp only [zeroDepth]; omega

/-- The length of the all-`true` spine of `pruneQueryDT known t` is at most the number of unknown
variables `{i | known i = none}`. -/
theorem trueSpine_pruneQueryDT_length_le {α : Type} (t : QueryDT n α) :
    ∀ known : Fin n → Option Bool,
      (trueSpine (pruneQueryDT known t)).1.length ≤
        (Finset.univ.filter fun i : Fin n => known i = none).card := by
  induction t with
  | leaf _ => intro _; simp [pruneQueryDT, trueSpine]
  | branch i k ih =>
    intro known
    cases hki : known i with
    | some b => simp only [pruneQueryDT, hki]; exact ih b known
    | none =>
      simp only [pruneQueryDT, hki, trueSpine, List.length_cons]
      let known' : Fin n → Option Bool := fun j => if j = i then some true else known j
      have hsub : (trueSpine (pruneQueryDT (fun j => if j = i then some true else known j)
          (k true))).1.length ≤
          (Finset.univ.filter fun j : Fin n => known' j = none).card := ih true known'
      have hcard : (Finset.univ.filter fun j : Fin n => known' j = none).card + 1 =
          (Finset.univ.filter fun j : Fin n => known j = none).card := by
        have heq : (Finset.univ.filter fun j : Fin n => known' j = none) =
            (Finset.univ.filter fun j : Fin n => known j = none).erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, known']
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        have himem : i ∈ Finset.univ.filter fun j : Fin n => known j = none :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
        rw [heq, Finset.card_erase_add_one himem]
      omega

/-- Evaluation of a `QueryDT` expressed directly via its `trueSpine`: evaluates the first `false`
branch along the spine, or outputs the all-`true` leaf if all spine variables are `true`. -/
def evalSpineList {α : Type} (x : Assignment n) : List (Fin n × QueryDT n α) → α → α
  | [], a => a
  | (i, sub) :: rest, a => if x i = true then evalSpineList x rest a else sub.eval x

/-- `t.eval x` agrees with `evalSpineList x (trueSpine t).1 (trueSpine t).2`. -/
theorem eval_eq_evalSpineList {α : Type} (t : QueryDT n α) (x : Assignment n) :
    t.eval x = evalSpineList x (trueSpine t).1 (trueSpine t).2 := by
  induction t with
  | leaf _ => rfl
  | branch i k ih =>
    dsimp only [PNP.QueryTFNP.QueryDT.eval, trueSpine, evalSpineList]
    cases hx : x i
    · simp
    · simp [ih true]

/-- Binary-search `ANDDT` over a list of `(var, subtree)` pairs with fallback `tail`: finds the
first `false` coordinate using at most `Nat.clog 2 (xs.length + 1)` AND-queries. -/
def binSearchANDDT {α : Type} : List (Fin n × ANDDT n α) → ANDDT n α → ANDDT n α
  | xs, tail =>
    if h0 : xs.length = 0 then tail
    else
      let k := xs.length / 2
      have hk : k < xs.length := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      let S : Finset (Fin n) := ((xs.take (k + 1)).map Prod.fst).toFinset
      let leftTree := binSearchANDDT (xs.take k) (xs[k]'hk).2
      let rightTree := binSearchANDDT (xs.drop (k + 1)) tail
      .branch S leftTree rightTree
termination_by xs _ => xs.length
decreasing_by
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega

/-- Evaluation of a list of `(var, ANDDT)` pairs matching `evalSpineList`. -/
def evalANDList {α : Type} (x : Assignment n) : List (Fin n × ANDDT n α) → ANDDT n α → α
  | [], tail => tail.eval x
  | (i, sub) :: rest, tail => if x i = true then evalANDList x rest tail else sub.eval x

/-- Helper: splitting `evalANDList` at index `k < xs.length`. -/
theorem evalANDList_split {α : Type} (x : Assignment n) :
    ∀ (xs : List (Fin n × ANDDT n α)) (k : ℕ) (hk : k < xs.length) (tail : ANDDT n α),
      evalANDList x xs tail =
        if ∀ p ∈ xs.take (k + 1), x p.1 = true then
          evalANDList x (xs.drop (k + 1)) tail
        else
          evalANDList x (xs.take k) (xs[k]'hk).2
  | [], _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | (i, sub) :: rest, 0, _, tail => by
    dsimp only [evalANDList, List.take, List.drop, List.getElem_cons_zero]
    cases hx : x i <;> simp [evalANDList, hx]
  | (i, sub) :: rest, k + 1, hk, tail => by
    have hk' : k < rest.length := by simpa using hk
    dsimp only [evalANDList, List.take, List.drop, List.getElem_cons_succ]
    cases hx : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ ∀ p ∈ (i, sub) :: rest.take (k + 1), x p.1 = true := fun hall => by
        have := hall (i, sub) List.mem_cons_self; rw [hx] at this; cases this
      rw [ite_eq_right hnot]
    · simp only [↓reduceIte, evalANDList_split x rest k hk' tail]
      by_cases hrest : ∀ p ∈ rest.take (k + 1), x p.1 = true
      · have hall : ∀ p ∈ (i, sub) :: rest.take (k + 1), x p.1 = true := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'; exacts [hx, hrest p hp']
        rw [ite_eq_left hrest, ite_eq_left hall]
      · have hnot : ¬ ∀ p ∈ (i, sub) :: rest.take (k + 1), x p.1 = true := fun hall =>
          hrest fun p hp => hall p (List.mem_cons_of_mem _ hp)
        rw [ite_eq_right hrest, ite_eq_right hnot]

/-- `binSearchANDDT` computes `evalANDList` identically on all inputs. -/
theorem binSearchANDDT_eval {α : Type} :
    ∀ (m : ℕ) (xs : List (Fin n × ANDDT n α)) (_hm : xs.length ≤ m)
      (tail : ANDDT n α) (x : Assignment n),
      (binSearchANDDT xs tail).eval x = evalANDList x xs tail := by
  intro m
  induction m with
  | zero =>
    intro xs hm tail x
    have h0 : xs.length = 0 := Nat.le_zero.mp hm
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    rw [binSearchANDDT]; simp [evalANDList]
  | succ m ih =>
    intro xs hm tail x
    rw [binSearchANDDT]
    split_ifs with h0
    · have hnil : xs = [] := List.eq_nil_of_length_eq_zero h0
      subst hnil; simp [evalANDList]
    · set k := xs.length / 2
      have hk : k < xs.length := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hlenL : (xs.take k).length ≤ m := by rw [List.length_take]; omega
      have hlenR : (xs.drop (k + 1)).length ≤ m := by rw [List.length_drop]; omega
      dsimp only [ANDDT.eval]
      rw [ih (xs.take k) hlenL (xs[k]'hk).2 x, ih (xs.drop (k + 1)) hlenR tail x,
        evalANDList_split x xs k hk tail]
      have hiff : (∀ i ∈ ((xs.take (k + 1)).map Prod.fst).toFinset, x i = true) ↔
          ∀ p ∈ xs.take (k + 1), x p.1 = true := by
        simp only [List.mem_toFinset, List.mem_map]
        constructor
        · intro hall p hp; exact hall p.1 ⟨p, hp, rfl⟩
        · rintro hall _ ⟨p, hp, rfl⟩; exact hall p hp
      by_cases h1 : ∀ p ∈ xs.take (k + 1), x p.1 = true
      · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (fun h' => h1 (hiff.mp h')), ite_eq_right h1]

/-- Depth bound for `binSearchANDDT`: adds at most `Nat.clog 2 (xs.length + 1)` to the maximum
subtree depth. -/
theorem binSearchANDDT_depth_le {α : Type} :
    ∀ (m : ℕ) (xs : List (Fin n × ANDDT n α)) (_hm : xs.length ≤ m)
      (tail : ANDDT n α) (D : ℕ),
      tail.depth ≤ D → (∀ p ∈ xs, p.2.depth ≤ D) →
      (binSearchANDDT xs tail).depth ≤ Nat.clog 2 (xs.length + 1) + D := by
  intro m
  induction m with
  | zero =>
    intro xs hm tail D htail _
    have h0 : xs.length = 0 := Nat.le_zero.mp hm
    rw [binSearchANDDT, dite_eq_left h0]
    omega
  | succ m ih =>
    intro xs hm tail D htail hxs
    rw [binSearchANDDT]
    split_ifs with h0
    · omega
    · set k := xs.length / 2
      have hk : k < xs.length := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hlenL : (xs.take k).length ≤ m := by rw [List.length_take]; omega
      have hlenR : (xs.drop (k + 1)).length ≤ m := by rw [List.length_drop]; omega
      have hD_k : (xs[k]'hk).2.depth ≤ D := hxs (xs[k]'hk) (List.getElem_mem hk)
      have hL := ih (xs.take k) hlenL (xs[k]'hk).2 D hD_k
        (fun p hp => hxs p (List.mem_of_mem_take hp))
      have hR := ih (xs.drop (k + 1)) hlenR tail D htail
        (fun p hp => hxs p (List.mem_of_mem_drop hp))
      have hclog_step : Nat.clog 2 (xs.length + 1) =
          Nat.clog 2 ((xs.length + 1 + 1) / 2) + 1 :=
        Nat.clog_of_one_lt (by decide) (by omega)
      have hL_clog : Nat.clog 2 ((xs.take k).length + 1) ≤ Nat.clog 2 ((xs.length + 1 + 1) / 2) :=
        Nat.clog_mono_right 2 (by rw [List.length_take]; omega)
      have hR_clog : Nat.clog 2 ((xs.drop (k + 1)).length + 1) ≤
          Nat.clog 2 ((xs.length + 1 + 1) / 2) :=
        Nat.clog_mono_right 2 (by rw [List.length_drop]; omega)
      dsimp only [ANDDT.depth]
      change max (binSearchANDDT (xs.take k) (xs[k]'hk).2).depth
        (binSearchANDDT (xs.drop (k + 1)) tail).depth + 1 ≤ Nat.clog 2 (xs.length + 1) + D
      omega

/-- **KLMY '21 Claim 4.4 (Direction 2: `P^{∧-dt}(f) ≤ P^{0-dt}(f) · ⌈log₂(n + 1)⌉`):** -/
theorem klmy21_claim_4_4_anddt_le_zeroDT_mul_clog {α : Type} {f : Assignment n → α} {d : ℕ}
    (h : HasZeroDTDepth f d) : HasANDDTDepth f (d * Nat.clog 2 (n + 1)) := by
  classical
  have hbuild : ∀ d' : ℕ, ∀ t : QueryDT n α, zeroDepth t ≤ d' →
      ∃ u : ANDDT n α, u.depth ≤ d' * Nat.clog 2 (n + 1) ∧
        ∀ x : Assignment n, u.eval x = t.eval x := by
    intro d'
    induction d' with
    | zero =>
      intro t ht
      cases t with
      | leaf a => exact ⟨.leaf a, by simp [ANDDT.depth], fun _ => rfl⟩
      | branch _ _ => dsimp only [zeroDepth] at ht; omega
    | succ d' ih =>
      intro t ht
      let tp := pruneQueryDT (fun _ => none) t
      have htp_eval : ∀ x, tp.eval x = t.eval x := fun x =>
        pruneQueryDT_eval t (fun _ => none) x fun _ _ h => by cases h
      have htp_zd : zeroDepth tp ≤ d' + 1 := (zeroDepth_pruneQueryDT_le t _).trans ht
      have hspine_len : (trueSpine tp).1.length ≤ n := by
        have h1 := trueSpine_pruneQueryDT_length_le t (fun _ => none)
        simpa using h1
      have hsub_ex : ∀ p : Fin n × QueryDT n α, p ∈ (trueSpine tp).1 →
          ∃ u : ANDDT n α, u.depth ≤ d' * Nat.clog 2 (n + 1) ∧
            ∀ x : Assignment n, u.eval x = p.2.eval x := by
        intro p hp
        have hlt := trueSpine_zeroDepth_lt tp p hp
        exact ih p.2 (by omega)
      let convPair : (Fin n × QueryDT n α) → (Fin n × ANDDT n α) := fun p =>
        if hp : p ∈ (trueSpine tp).1 then (p.1, Classical.choose (hsub_ex p hp))
        else (p.1, .leaf (trueSpine tp).2)
      let xs : List (Fin n × ANDDT n α) := (trueSpine tp).1.map convPair
      let u : ANDDT n α := binSearchANDDT xs (.leaf (trueSpine tp).2)
      have hxs_len : xs.length ≤ n := by rw [List.length_map]; exact hspine_len
      have hxs_depth : ∀ q ∈ xs, q.2.depth ≤ d' * Nat.clog 2 (n + 1) := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        dsimp only [convPair]
        rw [dite_eq_left hp]
        exact (Classical.choose_spec (hsub_ex p hp)).1
      have hu_depth : u.depth ≤ (d' + 1) * Nat.clog 2 (n + 1) := by
        have h1 := binSearchANDDT_depth_le xs.length xs le_rfl (.leaf (trueSpine tp).2)
          (d' * Nat.clog 2 (n + 1)) (Nat.zero_le _) hxs_depth
        have h2 : Nat.clog 2 (xs.length + 1) ≤ Nat.clog 2 (n + 1) :=
          Nat.clog_mono_right 2 (by omega)
        calc u.depth ≤ Nat.clog 2 (xs.length + 1) + d' * Nat.clog 2 (n + 1) := h1
          _ ≤ Nat.clog 2 (n + 1) + d' * Nat.clog 2 (n + 1) := Nat.add_le_add_right h2 _
          _ = (d' + 1) * Nat.clog 2 (n + 1) := by ring
      have hu_eval : ∀ x : Assignment n, u.eval x = t.eval x := by
        intro x
        rw [← htp_eval x, eval_eq_evalSpineList tp x]
        dsimp only [u]
        rw [binSearchANDDT_eval xs.length xs le_rfl (.leaf (trueSpine tp).2) x]
        have hmap_eval : ∀ L : List (Fin n × QueryDT n α),
            (∀ p ∈ L, p ∈ (trueSpine tp).1) →
            evalANDList x (L.map convPair) (.leaf (trueSpine tp).2) =
              evalSpineList x L (trueSpine tp).2 := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons p rest ihL =>
            intro hmem
            have hp : p ∈ (trueSpine tp).1 := hmem p List.mem_cons_self
            rw [List.map_cons]
            dsimp only [convPair]
            rw [dite_eq_left hp]
            dsimp only [evalANDList, evalSpineList]
            by_cases hx : x p.1 = true
            · rw [ite_eq_left hx, ite_eq_left hx]
              exact ihL fun q hq => hmem q (List.mem_cons_of_mem p hq)
            · rw [ite_eq_right hx, ite_eq_right hx]
              exact (Classical.choose_spec (hsub_ex p hp)).2 x
        exact hmap_eval (trueSpine tp).1 fun _ h => h
      exact ⟨u, hu_depth, hu_eval⟩
  obtain ⟨t, ht, hcomp⟩ := h
  obtain ⟨u, hu_d, hu_e⟩ := hbuild d t ht
  exact ⟨u, hu_d, fun x => (hu_e x).trans (hcomp x)⟩

/-- **Example 4.5 (`example45Fn n`, with corrected `z_{ind(z)+1}`):**
Outputs `true` if `z = 1^n` or `z = 1^{n-1} 0`, and `z_{ind(z)+1}` where `ind(z)` is the first
index with `z i = false`. Equivalently: `z_0 = ⋯ = z_{n-2} = true` OR there exists `k < n - 1`
with `∀ j < k, z j = true`, `z k = false`, and `z (k + 1) = true`. -/
def example45Fn (n : ℕ) (z : Assignment n) : Bool :=
  decide ((∀ j : Fin n, j.val < n - 1 → z j = true) ∨
    ∃ k : Fin n, ∃ hk : k.val + 1 < n,
      (∀ j : Fin n, j.val < k.val → z j = true) ∧
      z k = false ∧ z ⟨k.val + 1, hk⟩ = true)

/-- Explicit `0`-depth `2` decision tree for `example45Fn n`. -/
def example45Tree (n : ℕ) : (k : ℕ) → QueryDT n Bool
  | k =>
    if hk : k + 1 < n then
      .branch ⟨k, by omega⟩ fun b =>
        if b then example45Tree n (k + 1)
        else .branch ⟨k + 1, hk⟩ fun b2 => .leaf b2
    else .leaf true
termination_by k => n - k
decreasing_by omega

/-- Exact verification of **KLMY '21 Example 4.5** for every `n ≥ 3`:
1. `HasZeroDTDepth (example45Fn n) 2`;
2. `spar(example45Fn n) = 2 * n - 3` (exact cancellation of `z_0 ⋯ z_{n-2}`);
3. any AND-decision tree of depth `d` computing `example45Fn n` satisfies `2 * n - 3 ≤ 3 ^ d`. -/
theorem klmy21_example_4_5_zeroDT_vs_anddt {n : ℕ} (hn : 3 ≤ n) :
    let fR : Assignment n → ℝ := fun z => bitVal ℝ (example45Fn n z)
    HasZeroDTDepth (example45Fn n) 2 ∧
    spar fR = 2 * n - 3 ∧
    ∀ d : ℕ, HasANDDTDepth (example45Fn n) d → 2 * n - 3 ≤ 3 ^ d := by
  classical
  intro fR
  -- Part 1: `zeroDepth (example45Tree n 0) ≤ 2` and it computes `example45Fn n`.
  have htree_zd : ∀ m k : ℕ, n - k ≤ m → zeroDepth (example45Tree n k) ≤ 2 := by
    intro m
    induction m with
    | zero =>
      intro k hm
      rw [example45Tree, dite_eq_right (by omega)]; simp [zeroDepth]
    | succ m ih =>
      intro k hm
      rw [example45Tree]
      split_ifs with hk
      · dsimp only [zeroDepth]
        have hT := ih (k + 1) (by omega)
        have hF : zeroDepth (.branch (⟨k + 1, hk⟩ : Fin n) fun b2 => .leaf b2) = 1 := by
          simp [zeroDepth]
        simp only [Bool.false_eq_true, ↓reduceIte, hF]
        omega
      · simp [zeroDepth]
  have htree_eval : ∀ m k : ℕ, n - k ≤ m → ∀ z : Assignment n,
      (∀ j : Fin n, j.val < k → z j = true) →
      (example45Tree n k).eval z = example45Fn n z := by
    intro m
    induction m with
    | zero =>
      intro k hm z hall
      rw [example45Tree, dite_eq_right (by omega)]
      dsimp only [PNP.QueryTFNP.QueryDT.eval, example45Fn]
      symm; exact decide_eq_true (Or.inl fun j hj => hall j (by omega))
    | succ m ih =>
      intro k hm z hall
      rw [example45Tree]
      split_ifs with hk
      · dsimp only [PNP.QueryTFNP.QueryDT.eval]
        cases hzk : z ⟨k, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, PNP.QueryTFNP.QueryDT.eval]
          dsimp only [example45Fn]
          cases hzk1 : z ⟨k + 1, hk⟩
          · symm; refine decide_eq_false ?_
            rintro (hall1 | ⟨k', hk', hallk', hzk'f, hzk'1⟩)
            · have := hall1 ⟨k, by omega⟩ (by dsimp; omega); rw [hzk] at this; cases this
            · have hk_eq : k'.val = k := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have := hall k' hlt; rw [hzk'f] at this; cases this
                · have := hallk' ⟨k, by omega⟩ hgt; rw [hzk] at this; cases this
              have hfin : (⟨k'.val + 1, hk'⟩ : Fin n) = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
              rw [hfin, hzk1] at hzk'1; cases hzk'1
          · symm; exact decide_eq_true (Or.inr ⟨⟨k, by omega⟩, hk, hall, hzk, hzk1⟩)
        · simp only [↓reduceIte]
          refine ih (k + 1) (by omega) z fun j hj => ?_
          by_cases hjk : j.val < k
          · exact hall j hjk
          · have hfin : j = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [hfin]
      · dsimp only [PNP.QueryTFNP.QueryDT.eval, example45Fn]
        symm; exact decide_eq_true (Or.inl fun j hj => hall j (by omega))
  have hzd : HasZeroDTDepth (example45Fn n) 2 :=
    ⟨example45Tree n 0, htree_zd n 0 (by omega), fun z => htree_eval n 0 (by omega) z (fun _ h => by omega)⟩
  -- Part 2: Exact multilinear expansion and `spar fR = 2 * n - 3`.
  let pref : ℕ → Finset (Fin n) := fun m => Finset.univ.filter fun j : Fin n => j.val < m
  let Qset : Fin (n - 1) → Finset (Fin n) := fun k =>
    insert ⟨k.val + 1, by omega⟩ (pref k.val)
  let Pset : Finset (Finset (Fin n)) :=
    ((Finset.range (n + 1)).filter fun m => 2 ≤ m ∧ m ≠ n - 1).image pref
  let Qimg : Finset (Finset (Fin n)) := Finset.univ.image Qset
  have hpref_card : ∀ m ≤ n, (pref m).card = m := by
    intro m hm
    have hbij : (pref m).card = (Finset.range m).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
      · intro a ha
        have hlt := Finset.mem_range.mp ha
        exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hpref_inj : Set.InjOn pref ((Finset.range (n + 1)).filter fun m => 2 ≤ m ∧ m ≠ n - 1) := by
    intro m₁ hm₁ m₂ hm₂ hEq
    have h1 : m₁ ≤ n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hm₁).1; omega
    have h2 : m₂ ≤ n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1; omega
    have hc := congrArg Finset.card hEq
    rwa [hpref_card m₁ h1, hpref_card m₂ h2] at hc
  have hQ_not_pref : ∀ (k : Fin (n - 1)) (m : ℕ), Qset k ≠ pref m := by
    intro k m hEq
    have hmem1 : (⟨k.val + 1, by omega⟩ : Fin n) ∈ pref m :=
      hEq ▸ Finset.mem_insert_self _ _
    have hlt1 : k.val + 1 < m := (Finset.mem_filter.mp hmem1).2
    have hmemk : (⟨k.val, by omega⟩ : Fin n) ∈ pref m :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    rw [← hEq] at hmemk
    rcases Finset.mem_insert.mp hmemk with h1 | h2
    · have := congrArg Fin.val h1; dsimp at this; omega
    · have := (Finset.mem_filter.mp h2).2; dsimp at this; omega
  have hQ_inj : Function.Injective Qset := by
    intro k₁ k₂ hEq
    have hcard : ∀ k : Fin (n - 1), (Qset k).card = k.val + 1 := by
      intro k
      have hnot : (⟨k.val + 1, by omega⟩ : Fin n) ∉ pref k.val := by
        simp [pref]
      rw [Finset.card_insert_of_notMem hnot, hpref_card k.val (by omega)]
    have hc := congrArg Finset.card hEq
    rw [hcard k₁, hcard k₂] at hc
    exact Fin.ext (by omega)
  have hdisjQP : Disjoint Qimg Pset := by
    rw [Finset.disjoint_left]
    intro S hQ hP
    rcases Finset.mem_image.mp hQ with ⟨k, _, rfl⟩
    rcases Finset.mem_image.mp hP with ⟨m, _, hm⟩
    exact hQ_not_pref k m hm.symm
  let c : Finset (Fin n) → ℝ := fun S =>
    if S ∈ Qimg then 1 else if S ∈ Pset then -1 else 0
  have hrep : ∀ z : Assignment n, fR z = ∑ S : Finset (Fin n), c S * mono ℝ S z := by
    intro z
    have hsum_c : ∑ S : Finset (Fin n), c S * mono ℝ S z =
        mono ℝ (pref (n - 1)) z +
          ∑ k : Fin (n - 1), (mono ℝ (Qset k) z - mono ℝ (pref (k.val + 2)) z) := by
      have hsplit : ∑ S : Finset (Fin n), c S * mono ℝ S z =
          ∑ S ∈ Qimg ∪ Pset, c S * mono ℝ S z := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
        simp only [Finset.mem_union, not_or] at hnot
        dsimp only [c]; rw [ite_eq_right hnot.1, ite_eq_right hnot.2, zero_mul]
      rw [hsplit, Finset.sum_union hdisjQP]
      have hQsum : ∑ S ∈ Qimg, c S * mono ℝ S z = ∑ k : Fin (n - 1), mono ℝ (Qset k) z := by
        rw [Finset.sum_image (fun _ _ _ _ h => hQ_inj h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hmem : Qset k ∈ Qimg := Finset.mem_image_of_mem Qset (Finset.mem_univ k)
        dsimp only [c]; rw [ite_eq_left hmem, one_mul]
      have hPsum : ∑ S ∈ Pset, c S * mono ℝ S z =
          mono ℝ (pref (n - 1)) z - ∑ k : Fin (n - 1), mono ℝ (pref (k.val + 2)) z := by
        rw [Finset.sum_image hpref_inj]
        have hval : ∑ m ∈ (Finset.range (n + 1)).filter (fun m => 2 ≤ m ∧ m ≠ n - 1),
              c (pref m) * mono ℝ (pref m) z =
            - ∑ m ∈ (Finset.range (n + 1)).filter (fun m => 2 ≤ m ∧ m ≠ n - 1),
              mono ℝ (pref m) z := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hnotQ : pref m ∉ Qimg := by
            intro h; rcases Finset.mem_image.mp h with ⟨k, _, hk⟩; exact hQ_not_pref k m hk
          have hmemP : pref m ∈ Pset := Finset.mem_image_of_mem pref hm
          dsimp only [c]; rw [ite_eq_right hnotQ, ite_eq_left hmemP]; ring
        rw [hval]
        have hall : ∑ k : Fin (n - 1), mono ℝ (pref (k.val + 2)) z =
            mono ℝ (pref (n - 1)) z +
              ∑ m ∈ (Finset.range (n + 1)).filter (fun m => 2 ≤ m ∧ m ≠ n - 1),
                mono ℝ (pref m) z := by
          have hset : (Finset.range (n + 1)).filter (fun m => 2 ≤ m) =
              insert (n - 1) ((Finset.range (n + 1)).filter (fun m => 2 ≤ m ∧ m ≠ n - 1)) := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
            omega
          have hnotmem : n - 1 ∉ (Finset.range (n + 1)).filter (fun m => 2 ≤ m ∧ m ≠ n - 1) := by
            simp
          rw [← Finset.sum_insert (f := fun m => mono ℝ (pref m) z) hnotmem, ← hset]
          refine Finset.sum_bij (fun k _ => k.val + 2) ?_ ?_ ?_ ?_
          · intro k _; simp only [Finset.mem_filter, Finset.mem_range]; omega
          · intro k₁ _ k₂ _ hEq; exact Fin.ext (by omega)
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_range] at hm
            exact ⟨⟨m - 2, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
          · intro _ _; rfl
        linarith
      rw [hQsum, hPsum, Finset.sum_sub_distrib]; ring
    rw [hsum_c]
    have hterm_k : ∀ k : Fin (n - 1),
        mono ℝ (Qset k) z - mono ℝ (pref (k.val + 2)) z =
          if (∀ j : Fin n, j.val < k.val → z j = true) ∧
             z ⟨k.val, by omega⟩ = false ∧ z ⟨k.val + 1, by omega⟩ = true
          then 1 else 0 := by
      intro k
      have hP2_eq : pref (k.val + 2) = insert ⟨k.val, by omega⟩ (Qset k) := by
        ext j
        simp only [pref, Qset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnotk : (⟨k.val, by omega⟩ : Fin n) ∉ Qset k := by
        simp only [Qset, pref, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff]
        omega
      have hm2 : mono ℝ (pref (k.val + 2)) z =
          bitVal ℝ (z ⟨k.val, by omega⟩) * mono ℝ (Qset k) z := by
        rw [hP2_eq]; unfold mono; exact Finset.prod_insert hnotk
      rw [hm2, mono_eq_ite]
      have hQiff : (∀ j ∈ Qset k, z j = true) ↔
          (∀ j : Fin n, j.val < k.val → z j = true) ∧ z ⟨k.val + 1, by omega⟩ = true := by
        constructor
        · intro hall
          exact ⟨fun j hj => hall j (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)),
            hall ⟨k.val + 1, by omega⟩ (Finset.mem_insert_self _ _)⟩
        · rintro ⟨h1, h2⟩ j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact h2
          · exact h1 j (Finset.mem_filter.mp hj').2
      cases hzk : z ⟨k.val, by omega⟩
      · simp only [bitVal_false, zero_mul, sub_zero]
        by_cases hQ : ∀ j ∈ Qset k, z j = true
        · have hQ' := hQiff.mp hQ
          rw [ite_eq_left hQ, ite_eq_left ⟨hQ'.1, by trivial, hQ'.2⟩]
        · rw [ite_eq_right hQ, ite_eq_right fun h => hQ (hQiff.mpr ⟨h.1, h.2.2⟩)]
      · simp [bitVal_true]
    simp_rw [hterm_k]
    by_cases hall1 : ∀ j : Fin n, j.val < n - 1 → z j = true
    · have hm1 : mono ℝ (pref (n - 1)) z = 1 := by
        rw [mono_eq_ite, ite_eq_left]
        intro j hj; exact hall1 j (Finset.mem_filter.mp hj).2
      have hsum0 : ∑ k : Fin (n - 1),
          (if (∀ j : Fin n, j.val < k.val → z j = true) ∧
              z ⟨k.val, by omega⟩ = false ∧ z ⟨k.val + 1, by omega⟩ = true
           then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have ht := hall1 ⟨k.val, by omega⟩ k.isLt
          simp [ht]
      rw [hm1, hsum0, add_zero]
      have hf : example45Fn n z = true := decide_eq_true (Or.inl hall1)
      simp [fR, hf, bitVal]
    · have hm0 : mono ℝ (pref (n - 1)) z = 0 := by
        rw [mono_eq_ite, ite_eq_right]
        intro hall; exact hall1 fun j hj => hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      rw [hm0, zero_add]
      by_cases hex : ∃ k : Fin (n - 1),
          (∀ j : Fin n, j.val < k.val → z j = true) ∧
          z ⟨k.val, by omega⟩ = false ∧ z ⟨k.val + 1, by omega⟩ = true
      · obtain ⟨k₀, hk₀⟩ := hex
        have huniq : ∀ k : Fin (n - 1), k ≠ k₀ →
            ¬ ((∀ j : Fin n, j.val < k.val → z j = true) ∧
               z ⟨k.val, by omega⟩ = false ∧ z ⟨k.val + 1, by omega⟩ = true) := by
          intro k hne hk
          have hvalne : k.val ≠ k₀.val := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hvalne with hlt | hgt
          · have := hk₀.1 ⟨k.val, by omega⟩ hlt; rw [hk.2.1] at this; cases this
          · have := hk.1 ⟨k₀.val, by omega⟩ hgt; rw [hk₀.2.1] at this; cases this
        rw [Finset.sum_eq_single k₀]
        · rw [ite_eq_left hk₀]
          have hk0lt : k₀.val + 1 < n := by have := k₀.isLt; omega
          have hf : example45Fn n z = true :=
            decide_eq_true (Or.inr ⟨⟨k₀.val, by omega⟩, hk0lt, hk₀.1, hk₀.2.1, hk₀.2.2⟩)
          simp [fR, hf, bitVal]
        · intro k _ hne; simp [huniq k hne]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      · have hsum0 : ∑ k : Fin (n - 1),
            (if (∀ j : Fin n, j.val < k.val → z j = true) ∧
                z ⟨k.val, by omega⟩ = false ∧ z ⟨k.val + 1, by omega⟩ = true
             then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hnot : ¬ ((∀ j : Fin n, j.val < k.val → z j = true) ∧
                z ⟨k.val, by omega⟩ = false ∧ z ⟨k.val + 1, by omega⟩ = true) :=
              fun h => hex ⟨k, h⟩
            simp [hnot]
        rw [hsum0]
        have hf : example45Fn n z = false := by
          refine decide_eq_false ?_
          rintro (h1 | ⟨k, hk, h2, h3, h4⟩)
          · exact hall1 h1
          · exact hex ⟨⟨k.val, by omega⟩, h2, h3, h4⟩
        simp [fR, hf, bitVal]
  have hcoeff : mlCoeff fR = c := (mlCoeff_unique hrep).symm
  have hspar : spar fR = 2 * n - 3 := by
    have hsupp : mlSupport fR = Qimg ∪ Pset := by
      ext S
      simp only [mem_mlSupport, hcoeff, Finset.mem_union, c]
      by_cases hQ : S ∈ Qimg
      · rw [ite_eq_left hQ]; simp [hQ]
      · by_cases hP : S ∈ Pset
        · rw [ite_eq_right hQ, ite_eq_left hP]; simp [hP]
        · rw [ite_eq_right hQ, ite_eq_right hP]; simp [hQ, hP]
    have hQcard : Qimg.card = n - 1 := by
      rw [Finset.card_image_of_injective _ hQ_inj, Finset.card_univ, Fintype.card_fin]
    have hPcard : Pset.card = n - 2 := by
      rw [Finset.card_image_of_injOn hpref_inj]
      have hset : (Finset.range (n + 1)).filter (fun m => 2 ≤ m ∧ m ≠ n - 1) =
          ((Finset.range (n + 1)).filter (fun m => 2 ≤ m)).erase (n - 1) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      have hmem : n - 1 ∈ (Finset.range (n + 1)).filter (fun m => 2 ≤ m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      have hge2 : ((Finset.range (n + 1)).filter (fun m => 2 ≤ m)).card = n - 1 := by
        have hbij : ((Finset.range (n + 1)).filter (fun m => 2 ≤ m)).card =
            (Finset.range (n - 1)).card := by
          refine Finset.card_bij (fun m _ => m - 2) ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
          · intro m₁ hm₁ m₂ hm₂ hEq
            have h1 := (Finset.mem_filter.mp hm₁).2
            have h2 := (Finset.mem_filter.mp hm₂).2
            omega
          · intro a ha
            have hlt := Finset.mem_range.mp ha
            exact ⟨a + 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        rw [hbij, Finset.card_range]
      rw [hset, Finset.card_erase_of_mem hmem, hge2]; omega
    rw [spar, hsupp, Finset.card_union_of_disjoint hdisjQP, hQcard, hPcard]; omega
  refine ⟨hzd, hspar, fun d hd => ?_⟩
  have hle := (klmy21_claim_4_3_spar_and_l1_le_three_pow_anddt hd).1
  change spar fR ≤ 3 ^ d at hle
  omega

end ANDDTAndZeroDT

/-! ## Section 3: Repaired Lemma 4.6, Theorem 1.2 (Log-Rank for AND-Functions), & Claim 6.4 -/

section Theorem12

variable {n : ℕ}

/-- Variables appearing in at least one nonconstant monomial of `g`. -/
noncomputable def activeVars (g : Assignment n → ℝ) : Finset (Fin n) :=
  (nonconstMonos g).biUnion id

/-- Restricting coordinate `i` to either `false` or `true` eliminates `i` from `activeVars` and
never introduces new active variables. -/
theorem activeVars_restrictBit_subset_erase (g : Assignment n → ℝ) (i : Fin n) (b : Bool) :
    activeVars (restrictBit g i b) ⊆ (activeVars g).erase i := by
  classical
  intro j hj
  rcases Finset.mem_biUnion.mp hj with ⟨S, hSM, hjS⟩
  have hSsupp : S ∈ mlSupport (restrictBit g i b) := (Finset.mem_erase.mp hSM).2
  rw [mem_mlSupport] at hSsupp
  cases b
  · rw [mlCoeff_restrictBit_false] at hSsupp
    have hiS : i ∉ S := fun h => hSsupp (by simp [h])
    have hgS : mlCoeff g S ≠ 0 := by simpa [hiS] using hSsupp
    have hji : j ≠ i := fun h => hiS (h ▸ hjS)
    refine Finset.mem_erase.mpr ⟨hji, Finset.mem_biUnion.mpr ⟨S, ?_, hjS⟩⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hSM).1, (mem_mlSupport g S).mpr hgS⟩
  · rw [mlCoeff_restrictBit_true] at hSsupp
    have hiS : i ∉ S := fun h => hSsupp (by simp [h])
    have hsum : mlCoeff g S + mlCoeff g (insert i S) ≠ 0 := by simpa [hiS] using hSsupp
    have hji : j ≠ i := fun h => hiS (h ▸ hjS)
    refine Finset.mem_erase.mpr ⟨hji, ?_⟩
    by_cases hc1 : mlCoeff g S ≠ 0
    · exact Finset.mem_biUnion.mpr ⟨S,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hSM).1, (mem_mlSupport g S).mpr hc1⟩, hjS⟩
    · push Not at hc1
      have hc2 : mlCoeff g (insert i S) ≠ 0 := by rwa [hc1, zero_add] at hsum
      exact Finset.mem_biUnion.mpr ⟨insert i S,
        Finset.mem_erase.mpr ⟨Finset.insert_ne_empty i S, (mem_mlSupport g _).mpr hc2⟩,
        Finset.mem_insert_of_mem hjS⟩

/-- Inductive `0`-decision-tree builder driven by `activeVars.card` and decay of `|M(f)|`. -/
private theorem exists_zeroDT_of_decay {K : ℝ} (hK : 1 ≤ K) :
    ∀ (vars : ℕ) (t : ℕ) (f : Assignment n → Bool),
      let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
      (activeVars fR).card ≤ vars →
      fhsc fR ≤ K →
      ((nonconstMonos fR).card = 0 ∨
        (1 - 1 / K) ^ t * ((nonconstMonos fR).card : ℝ) < 1) →
      HasZeroDTDepth f t := by
  intro vars
  induction vars with
  | zero =>
    intro t f fR hvars _ _
    have hM0 : nonconstMonos fR = ∅ := by
      by_contra hne
      obtain ⟨S, hSM⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hSne : S.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hSM).1
      obtain ⟨i, hiS⟩ := hSne
      have hiA : i ∈ activeVars fR := Finset.mem_biUnion.mpr ⟨S, hSM, hiS⟩
      have hpos : 0 < (activeVars fR).card := Finset.card_pos.mpr ⟨i, hiA⟩
      omega
    have hconst := (nonconstMonos_empty_iff_const fR).mp hM0
    refine ⟨.leaf (f (assignZero n)), Nat.zero_le t, fun x => ?_⟩
    dsimp only [PNP.QueryTFNP.QueryDT.eval]
    have hEq := hconst x
    change bitVal ℝ (f x) = bitVal ℝ (f (assignZero n)) at hEq
    cases hfx : f x <;> cases hf0 : f (assignZero n) <;> simp_all [bitVal]
  | succ vars ih =>
    intro t f fR hvars hfhsc hdec
    by_cases hM0 : (nonconstMonos fR).card = 0
    · have hconst := (nonconstMonos_empty_iff_const fR).mp (Finset.card_eq_zero.mp hM0)
      refine ⟨.leaf (f (assignZero n)), Nat.zero_le t, fun x => ?_⟩
      dsimp only [PNP.QueryTFNP.QueryDT.eval]
      have hEq := hconst x
      change bitVal ℝ (f x) = bitVal ℝ (f (assignZero n)) at hEq
      cases hfx : f x <;> cases hf0 : f (assignZero n) <;> simp_all [bitVal]
    · have hMne : (nonconstMonos fR).Nonempty := Finset.card_pos.mp (by omega)
      have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
      have hbase_nn : 0 ≤ 1 - 1 / K := by
        have : 1 / K ≤ 1 := (div_le_one hKpos).mpr hK
        linarith
      have hlt : (1 - 1 / K) ^ t * ((nonconstMonos fR).card : ℝ) < 1 := by
        rcases hdec with h0 | hlt'
        · exact absurd h0 hM0
        · exact hlt'
      cases t with
      | zero =>
        simp only [pow_zero, one_mul] at hlt
        have hge1 : (1 : ℝ) ≤ ((nonconstMonos fR).card : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ (nonconstMonos fR).card)
        linarith
      | succ t' =>
        obtain ⟨_, _, i, hi_hit⟩ := claim_3_6_heavy_hitting_coord fR hMne
        have hfhsc0_le : fhscAt fR (assignZero n) ≤ K :=
          (fhscAt_le_fhsc fR (assignZero n)).trans hfhsc
        have hi_hitK : ((nonconstMonos fR).card : ℝ) ≤
            K * (((nonconstMonos fR).filter fun S => i ∈ S).card : ℝ) :=
          hi_hit.trans (mul_le_mul_of_nonneg_right hfhsc0_le (Nat.cast_nonneg _))
        have hi_active : i ∈ activeVars fR := by
          have hpos : 0 < ((nonconstMonos fR).filter fun S => i ∈ S).card := by
            by_contra h0'
            have h0'' : ((nonconstMonos fR).filter fun S => i ∈ S).card = 0 := by omega
            rw [h0'', Nat.cast_zero, mul_zero] at hi_hitK
            have hMpos : (0 : ℝ) < ((nonconstMonos fR).card : ℝ) := by
              exact_mod_cast (by omega : 0 < (nonconstMonos fR).card)
            linarith
          obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
          exact Finset.mem_biUnion.mpr ⟨S, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
        let f0 : Assignment n → Bool := fun x => f (fun j => if j = i then false else x j)
        let f1 : Assignment n → Bool := fun x => f (fun j => if j = i then true else x j)
        have hf0R : (fun x => bitVal ℝ (f0 x)) = restrictBit fR i false := rfl
        have hf1R : (fun x => bitVal ℝ (f1 x)) = restrictBit fR i true := rfl
        have hvars0 : (activeVars (fun x => bitVal ℝ (f0 x))).card ≤ vars := by
          rw [hf0R]
          have h1 := Finset.card_le_card (activeVars_restrictBit_subset_erase fR i false)
          rw [Finset.card_erase_of_mem hi_active] at h1
          omega
        have hvars1 : (activeVars (fun x => bitVal ℝ (f1 x))).card ≤ vars := by
          rw [hf1R]
          have h1 := Finset.card_le_card (activeVars_restrictBit_subset_erase fR i true)
          rw [Finset.card_erase_of_mem hi_active] at h1
          omega
        have hfhsc0 : fhsc (fun x => bitVal ℝ (f0 x)) ≤ K := by
          rw [hf0R]; exact (claim_3_7_fhsc_restrictBit_le fR i false).trans hfhsc
        have hfhsc1 : fhsc (fun x => bitVal ℝ (f1 x)) ≤ K := by
          rw [hf1R]; exact (claim_3_7_fhsc_restrictBit_le fR i true).trans hfhsc
        -- `f0` drops `|M|` by `(1 - 1 / K)`.
        have hdrop0 : ((nonconstMonos (restrictBit fR i false)).card : ℝ) ≤
            (1 - 1 / K) * ((nonconstMonos fR).card : ℝ) := by
          rw [nonconstMonos_restrictBit_false]
          have hsplit : ((nonconstMonos fR).filter fun S => i ∉ S).card +
              ((nonconstMonos fR).filter fun S => i ∈ S).card = (nonconstMonos fR).card := by
            have hd : Disjoint ((nonconstMonos fR).filter fun S => i ∉ S)
                ((nonconstMonos fR).filter fun S => i ∈ S) :=
              Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
            rw [← Finset.card_union_of_disjoint hd]
            congr 1; ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have hsplitR : (((nonconstMonos fR).filter fun S => i ∉ S).card : ℝ) +
              (((nonconstMonos fR).filter fun S => i ∈ S).card : ℝ) =
              ((nonconstMonos fR).card : ℝ) := by exact_mod_cast hsplit
          have hdiv : ((nonconstMonos fR).card : ℝ) / K ≤
              (((nonconstMonos fR).filter fun S => i ∈ S).card : ℝ) :=
            (div_le_iff₀ hKpos).mpr (by linarith)
          have hmul : (1 - 1 / K) * ((nonconstMonos fR).card : ℝ) =
              ((nonconstMonos fR).card : ℝ) - ((nonconstMonos fR).card : ℝ) / K := by ring
          linarith
        have hdec0 : (nonconstMonos (fun x => bitVal ℝ (f0 x))).card = 0 ∨
            (1 - 1 / K) ^ t' * ((nonconstMonos (fun x => bitVal ℝ (f0 x))).card : ℝ) < 1 := by
          right; rw [hf0R]
          calc (1 - 1 / K) ^ t' * ((nonconstMonos (restrictBit fR i false)).card : ℝ)
              ≤ (1 - 1 / K) ^ t' * ((1 - 1 / K) * ((nonconstMonos fR).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hdrop0 (pow_nonneg hbase_nn t')
            _ = (1 - 1 / K) ^ (t' + 1) * ((nonconstMonos fR).card : ℝ) := by rw [pow_succ]; ring
            _ < 1 := hlt
        have hdec1 : (nonconstMonos (fun x => bitVal ℝ (f1 x))).card = 0 ∨
            (1 - 1 / K) ^ (t' + 1) * ((nonconstMonos (fun x => bitVal ℝ (f1 x))).card : ℝ) < 1 := by
          right; rw [hf1R]
          have hle1 := nonconstMonos_card_restrictBit_true_le fR i
          calc (1 - 1 / K) ^ (t' + 1) * ((nonconstMonos (restrictBit fR i true)).card : ℝ)
              ≤ (1 - 1 / K) ^ (t' + 1) * ((nonconstMonos fR).card : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hle1) (pow_nonneg hbase_nn _)
            _ < 1 := hlt
        obtain ⟨T0, hT0d, hT0e⟩ := ih t' f0 hvars0 hfhsc0 hdec0
        obtain ⟨T1, hT1d, hT1e⟩ := ih (t' + 1) f1 hvars1 hfhsc1 hdec1
        refine ⟨.branch i (fun b => if b then T1 else T0), ?_, fun x => ?_⟩
        · dsimp only [zeroDepth]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · dsimp only [PNP.QueryTFNP.QueryDT.eval]
          cases hxi : x i
          · simp only [Bool.false_eq_true, ↓reduceIte, hT0e x]
            dsimp only [f0]
            congr 1; funext j; by_cases hji : j = i <;> simp [hji, hxi]
          · simp only [↓reduceIte, hT1e x]
            dsimp only [f1]
            congr 1; funext j; by_cases hji : j = i <;> simp [hji, hxi]

/-- **KLMY '21 Lemma 4.6 (Repaired via direct `|M(f')|` tracking):**
For every Boolean function `f : {0, 1}^n → Bool`:
- if `|M(f)| = 0`, then `HasZeroDTDepth f 0`;
- if `|M(f)| ≥ 1`, then `HasZeroDTDepth f (⌊FMBS(f) · ln |M(f)|⌋ + 1)`. -/
theorem klmy21_lemma_4_6_zeroDT_le_fmbs_log (f : Assignment n → Bool) :
    let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
    ((nonconstMonos fR).card = 0 → HasZeroDTDepth f 0) ∧
    (1 ≤ (nonconstMonos fR).card →
      HasZeroDTDepth f (Nat.floor (fmbs fR * Real.log (nonconstMonos fR).card) + 1)) := by
  intro fR
  constructor
  · intro h0
    have hconst := (nonconstMonos_empty_iff_const fR).mp (Finset.card_eq_zero.mp h0)
    refine ⟨.leaf (f (assignZero n)), Nat.le_refl 0, fun x => ?_⟩
    dsimp only [PNP.QueryTFNP.QueryDT.eval]
    have hEq := hconst x
    change bitVal ℝ (f x) = bitVal ℝ (f (assignZero n)) at hEq
    cases hfx : f x <;> cases hf0 : f (assignZero n) <;> simp_all [bitVal]
  · intro hge1
    have hfhsc_eq : fmbs fR = fhsc fR := (claim_2_15_global fR).2.1
    have hMne : (nonconstMonos fR).Nonempty := Finset.card_pos.mp hge1
    have hKge1 : 1 ≤ fmbs fR := by
      rw [hfhsc_eq]
      exact (claim_3_6_heavy_hitting_coord fR hMne).1.trans (fhscAt_le_fhsc fR (assignZero n))
    exact exists_zeroDT_of_decay hKge1 (activeVars fR).card
      (Nat.floor (fmbs fR * Real.log (nonconstMonos fR).card) + 1) f le_rfl
      hfhsc_eq.symm.le (Or.inr (decay_lt_one_of_floor_add_one hKge1 hge1))

/-- **KLMY '21 Theorem 1.2 (Log-Rank Theorem for ALL AND-Functions):**
For every Boolean function `f : {0, 1}^n → Bool` with `r = matRank (andLift f) = spar(f)` and
`L = ⌊3 ln(max 1 r)⌋ + 1`:
1. `r = spar(f)`;
2. `HasZeroDTDepth f (8 * L ^ 5 + 1)`;
3. `HasANDDTDepth f ((8 * L ^ 5 + 1) * Nat.clog 2 (n + 1))`;
4. `HasCCCost (andLift f) (2 * ((8 * L ^ 5 + 1) * Nat.clog 2 (n + 1)))`. -/
theorem klmy21_theorem_1_2_log_rank_and_functions (f : Assignment n → Bool) :
    let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
    let r : ℕ := matRank (andLift f)
    let L : ℕ := Nat.floor (3 * Real.log (max 1 r)) + 1
    r = spar fR ∧
    HasZeroDTDepth f (8 * L ^ 5 + 1) ∧
    HasANDDTDepth f ((8 * L ^ 5 + 1) * Nat.clog 2 (n + 1)) ∧
    HasCCCost (andLift f) (2 * ((8 * L ^ 5 + 1) * Nat.clog 2 (n + 1))) := by
  intro fR r L
  have hr_eq : r = spar fR := klmy21_claim_4_1_rank_eq_spar f
  have h11 := klmy21_theorem_1_1_monomial_hitting_set f
  have hfmbs : fmbs fR ≤ 24 * (L : ℝ) ^ 4 := by simpa [L, hr_eq] using h11.1
  have hzd : HasZeroDTDepth f (8 * L ^ 5 + 1) := by
    by_cases hM0 : (nonconstMonos fR).card = 0
    · exact ((klmy21_lemma_4_6_zeroDT_le_fmbs_log f).1 hM0).mono (Nat.zero_le _)
    · have hM1 : 1 ≤ (nonconstMonos fR).card := by omega
      have hbase := (klmy21_lemma_4_6_zeroDT_le_fmbs_log f).2 hM1
      have hspar1 : 1 ≤ spar fR := hM1.trans (nonconstMonos_card_le_spar fR)
      have hmax_r : max (1 : ℝ) (r : ℝ) = (spar fR : ℝ) := by
        rw [hr_eq]; exact max_eq_right (by exact_mod_cast hspar1)
      have hlog_le : Real.log ((nonconstMonos fR).card : ℝ) ≤ Real.log (spar fR : ℝ) :=
        Real.log_le_log (by exact_mod_cast hM1) (by exact_mod_cast nonconstMonos_card_le_spar fR)
      have hlog_lt : Real.log (spar fR : ℝ) < (L : ℝ) / 3 := by
        have hlt : 3 * Real.log (spar fR : ℝ) < (L : ℝ) := by
          dsimp only [L]; rw [hmax_r, Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one (3 * Real.log (spar fR : ℝ))
        linarith
      have hlog_nn : 0 ≤ Real.log ((nonconstMonos fR).card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hM1)
      have hprod : fmbs fR * Real.log ((nonconstMonos fR).card : ℝ) ≤ (8 * L ^ 5 : ℕ) := by
        have h1 : fmbs fR * Real.log ((nonconstMonos fR).card : ℝ) ≤
            24 * (L : ℝ) ^ 4 * ((L : ℝ) / 3) :=
          mul_le_mul hfmbs (hlog_le.trans hlog_lt.le) hlog_nn (by positivity)
        have h2 : 24 * (L : ℝ) ^ 4 * ((L : ℝ) / 3) = ((8 * L ^ 5 : ℕ) : ℝ) := by push_cast; ring
        linarith
      exact hbase.mono (Nat.add_le_add_right (Nat.floor_le_of_le hprod) 1)
  have handdt : HasANDDTDepth f ((8 * L ^ 5 + 1) * Nat.clog 2 (n + 1)) :=
    klmy21_claim_4_4_anddt_le_zeroDT_mul_clog hzd
  have hcc : HasCCCost (andLift f) (2 * ((8 * L ^ 5 + 1) * Nat.clog 2 (n + 1))) :=
    klmy21_claim_4_2_pcc_le_two_anddt handdt
  exact ⟨hr_eq, hzd, handdt, hcc⟩

/-- **KLMY '21 Claim 6.4 (Multilinear `L₁` Norm vs. Sparsity):**
For every Boolean function `f : {0, 1}^n → Bool` with sparsity `r = spar(f)` and
`L = ⌊3 ln(max 1 r)⌋ + 1`:
`r ≤ ‖f‖₁ ≤ 3 ^ ((8 * L ^ 5 + 1) * ⌈log₂(n + 1)⌉)`. -/
theorem klmy21_claim_6_4_l1_norm_bound (f : Assignment n → Bool) :
    let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
    let L : ℕ := Nat.floor (3 * Real.log (max 1 (spar fR))) + 1
    (spar fR : ℝ) ≤ mlL1Norm fR ∧
    mlL1Norm fR ≤ (3 : ℝ) ^ ((8 * L ^ 5 + 1) * Nat.clog 2 (n + 1)) := by
  intro fR L
  have h12 := klmy21_theorem_1_2_log_rank_and_functions f
  have handdt : HasANDDTDepth f ((8 * L ^ 5 + 1) * Nat.clog 2 (n + 1)) := by
    simpa [L, h12.1] using h12.2.2.1
  exact ⟨spar_le_mlL1Norm_bool f, (klmy21_claim_4_3_spar_and_l1_le_three_pow_anddt handdt).2⟩

end Theorem12

/-! ## Section 4: Polarized `MBS₁`/`MBS₀`, `UDISJ` Embedding, Razborov '92, `Cor 4.9`, `Thm 1.3`, & `Ex 6.3` -/

section LiftingAndUDISJ

variable {n k : ℕ}

/-- Polarized `1`-monotone block sensitivity `MBS₁(f) = max_{f(z) = true} MBS(f, z)`. -/
noncomputable def mbs1 (f : Assignment n → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun z : Assignment n => f z = true).sup
    (mbsAt (fun x => bitVal ℝ (f x)))

/-- Polarized `0`-monotone block sensitivity `MBS₀(f) = max_{f(z) = false} MBS(f, z)`. -/
noncomputable def mbs0 (f : Assignment n → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun z : Assignment n => f z = false).sup
    (mbsAt (fun x => bitVal ℝ (f x)))

/-- `MBS(f) = max(MBS₁(f), MBS₀(f))`. -/
theorem mbs_eq_max_mbs1_mbs0 (f : Assignment n → Bool) :
    mbs (fun x => bitVal ℝ (f x)) = max (mbs1 f) (mbs0 f) := by
  classical
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
  refine le_antisymm ?_ (max_le ?_ ?_)
  · unfold mbs
    refine Finset.sup_le fun z _ => ?_
    cases hfz : f z
    · exact le_max_of_le_right (Finset.le_sup (f := mbsAt fR)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩))
    · exact le_max_of_le_left (Finset.le_sup (f := mbsAt fR)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩))
  · exact Finset.sup_le fun z _ => mbsAt_le_mbs fR z
  · exact Finset.sup_le fun z _ => mbsAt_le_mbs fR z

/-- If `1 ≤ mbs1 f`, then `mbs1 f` is attained at some input `z` with `f z = true`. -/
theorem exists_mbs1_attained {f : Assignment n → Bool} (h : 1 ≤ mbs1 f) :
    ∃ z : Assignment n, f z = true ∧ mbs1 f = mbsAt (fun x => bitVal ℝ (f x)) z := by
  classical
  let S := Finset.univ.filter fun z : Assignment n => f z = true
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : mbs1 f = 0 := by simp [mbs1, S, hempty]
    omega
  obtain ⟨z, hzS, hzEq⟩ := Finset.exists_mem_eq_sup S hne (mbsAt (fun x => bitVal ℝ (f x)))
  exact ⟨z, (Finset.mem_filter.mp hzS).2, hzEq⟩

/-- If `1 ≤ mbs0 f`, then `mbs0 f` is attained at some input `z` with `f z = false`. -/
theorem exists_mbs0_attained {f : Assignment n → Bool} (h : 1 ≤ mbs0 f) :
    ∃ z : Assignment n, f z = false ∧ mbs0 f = mbsAt (fun x => bitVal ℝ (f x)) z := by
  classical
  let S := Finset.univ.filter fun z : Assignment n => f z = false
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : mbs0 f = 0 := by simp [mbs0, S, hempty]
    omega
  obtain ⟨z, hzS, hzEq⟩ := Finset.exists_mem_eq_sup S hne (mbsAt (fun x => bitVal ℝ (f x)))
  exact ⟨z, (Finset.mem_filter.mp hzS).2, hzEq⟩

/-- Predicate asserting that total two-party function `F` agrees with the partial Unique-Disjointness
function `UDISJ_k` on all input pairs `(a, b)` with `|a ∧ b| ∈ {0, 1}` (`true` if `0`, `false` if `1`). -/
def AgreesWithUDISJ (k : ℕ) (F : Assignment k → Assignment k → Bool) : Prop :=
  ∀ a b : Assignment k,
    ((Finset.univ.filter fun i : Fin k => a i = true ∧ b i = true).card = 0 → F a b = true) ∧
    ((Finset.univ.filter fun i : Fin k => a i = true ∧ b i = true).card = 1 → F a b = false)

/-- Helper: `assignAnd (blockEmbed z B a) (blockEmbed z B b)` equals `z` when `a ∧ b = 0` and
`z ∨ B i` when `a ∧ b = {i}`. -/
private theorem blockEmbed_and_udisj (z : Assignment n) (B : Fin k → Finset (Fin n))
    (hdisjB : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂))
    (a b : Assignment k) :
    ((Finset.univ.filter fun t : Fin k => a t = true ∧ b t = true).card = 0 →
      assignAnd (blockEmbed z B a) (blockEmbed z B b) = z) ∧
    (∀ t₀ : Fin k, (Finset.univ.filter fun t : Fin k => a t = true ∧ b t = true) = {t₀} →
      assignAnd (blockEmbed z B a) (blockEmbed z B b) = assignOr z (setToAssign (B t₀))) := by
  classical
  constructor
  · intro h0
    funext i
    simp only [assignAnd, blockEmbed, assignOr, setToAssign]
    cases hzi : z i
    · simp only [Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      by_cases ha : ∃ t : Fin k, a t = true ∧ i ∈ B t
      · right
        obtain ⟨t, hat, hiBt⟩ := ha
        intro t' hbt' hiBt'
        have htt' : t' = t := by
          by_contra hne; exact Finset.disjoint_left.mp (hdisjB t' t hne) hiBt' hiBt
        subst htt'
        have hmem : t' ∈ Finset.univ.filter fun t : Fin k => a t = true ∧ b t = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat, hbt'⟩
        have hpos : 0 < (Finset.univ.filter fun t : Fin k => a t = true ∧ b t = true).card :=
          Finset.card_pos.mpr ⟨t', hmem⟩
        omega
      · left; push Not at ha; exact ha
    · simp
  · intro t₀ ht₀
    funext i
    simp only [assignAnd, blockEmbed, assignOr, setToAssign]
    cases hzi : z i
    · simp only [Bool.false_or]
      have hiff : (i ∈ (Finset.univ.filter fun t : Fin k => a t = true).biUnion B ∧
          i ∈ (Finset.univ.filter fun t : Fin k => b t = true).biUnion B) ↔ i ∈ B t₀ := by
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨t₁, hat₁, hi₁⟩, ⟨t₂, hbt₂, hi₂⟩⟩
          have h12 : t₁ = t₂ := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisjB t₁ t₂ hne) hi₁ hi₂
          subst h12
          have hmem : t₁ ∈ Finset.univ.filter fun t : Fin k => a t = true ∧ b t = true :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat₁, hbt₂⟩
          rw [ht₀, Finset.mem_singleton] at hmem
          exact hmem ▸ hi₁
        · intro hit₀
          have hmem : t₀ ∈ Finset.univ.filter fun t : Fin k => a t = true ∧ b t = true := by
            rw [ht₀]; exact Finset.mem_singleton_self t₀
          obtain ⟨hat₀, hbt₀⟩ := (Finset.mem_filter.mp hmem).2
          exact ⟨⟨t₀, hat₀, hit₀⟩, ⟨t₀, hbt₀, hit₀⟩⟩
      by_cases hi : i ∈ B t₀
      · obtain ⟨h1, h2⟩ := hiff.mpr hi
        simp [h1, h2, hi]
      · have hnot : ¬ (i ∈ (Finset.univ.filter fun t : Fin k => a t = true).biUnion B ∧
            i ∈ (Finset.univ.filter fun t : Fin k => b t = true).biUnion B) := fun h => hi (hiff.mp h)
        by_cases h1 : i ∈ (Finset.univ.filter fun t : Fin k => a t = true).biUnion B
        · have h2 : i ∉ (Finset.univ.filter fun t : Fin k => b t = true).biUnion B :=
            fun h2 => hnot ⟨h1, h2⟩
          simp [h1, h2, hi]
        · simp [h1, hi]
    · simp

/-- **KLMY '21 Claim 4.7 (`1`-polarized, ZERO negation):**
If `1 ≤ k ≤ MBS₁(f)`, then `f_∧` embeds `UDISJ_k` directly without negating `f`. -/
theorem klmy21_claim_4_7_embed_udisj_true {f : Assignment n → Bool} {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ mbs1 f) :
    ∃ x y : Assignment k → Assignment n,
      AgreesWithUDISJ k (fun a b => andLift f (x a) (y b)) := by
  obtain ⟨z, hfz, hzEq⟩ := exists_mbs1_attained (hk1.trans hkm)
  obtain ⟨B, hBW, hBdisj⟩ := indexed_of_le_mbsAt (hzEq ▸ hkm)
  refine ⟨blockEmbed z B, blockEmbed z B, fun a b => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
  · dsimp only [andLift]
    rw [(blockEmbed_and_udisj z B hBdisj a b).1 h0, hfz]
  · obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp h1
    dsimp only [andLift]
    rw [(blockEmbed_and_udisj z B hBdisj a b).2 t₀ ht₀]
    have hne := ((mem_sensBlocks (fun x => bitVal ℝ (f x)) z (B t₀)).mp (hBW t₀)).2
    cases hval : f (assignOr z (setToAssign (B t₀)))
    · rfl
    · exfalso; simp [hfz, hval] at hne

/-- **KLMY '21 Claim 4.7 (`0`-polarized, explicit negation):**
If `1 ≤ k ≤ MBS₀(f)`, then `¬(f_∧)` embeds `UDISJ_k`. -/
theorem klmy21_claim_4_7_embed_udisj_false {f : Assignment n → Bool} {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ mbs0 f) :
    ∃ x y : Assignment k → Assignment n,
      AgreesWithUDISJ k (fun a b => negFn (andLift f) (x a) (y b)) := by
  obtain ⟨z, hfz, hzEq⟩ := exists_mbs0_attained (hk1.trans hkm)
  obtain ⟨B, hBW, hBdisj⟩ := indexed_of_le_mbsAt (hzEq ▸ hkm)
  refine ⟨blockEmbed z B, blockEmbed z B, fun a b => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
  · dsimp only [negFn, andLift]
    rw [(blockEmbed_and_udisj z B hBdisj a b).1 h0, hfz]; rfl
  · obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp h1
    dsimp only [negFn, andLift]
    rw [(blockEmbed_and_udisj z B hBdisj a b).2 t₀ ht₀]
    have hne := ((mem_sensBlocks (fun x => bitVal ℝ (f x)) z (B t₀)).mp (hBW t₀)).2
    cases hval : f (assignOr z (setToAssign (B t₀)))
    · exfalso; simp [hfz, hval] at hne
    · rfl

/-- **KLMY '21 Claim 4.7 (Unpolarized Form):**
If `1 ≤ k ≤ MBS(f)`, there exist maps `x, y : {0, 1}^k → {0, 1}^n` and a polarity bit `c : Bool`
such that `f_∧(x(a), y(b)) ⊕ c` agrees with `UDISJ_k(a, b)`. -/
theorem klmy21_claim_4_7_embed_udisj {f : Assignment n → Bool} {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ mbs (fun x => bitVal ℝ (f x))) :
    ∃ (x y : Assignment k → Assignment n) (c : Bool),
      AgreesWithUDISJ k (fun a b => xor (andLift f (x a) (y b)) c) := by
  rw [mbs_eq_max_mbs1_mbs0] at hkm
  rcases le_max_iff.mp hkm with h1 | h0
  · obtain ⟨x, y, hU⟩ := klmy21_claim_4_7_embed_udisj_true hk1 h1
    exact ⟨x, y, false, by simpa using hU⟩
  · obtain ⟨x, y, hU⟩ := klmy21_claim_4_7_embed_udisj_false hk1 h0
    refine ⟨x, y, true, ?_⟩
    simpa [negFn, Bool.xor_true] using hU

/-! ### Self-Contained Public Razborov (1992) Corruption Lower Bounds on `UDISJ_{192r - 1}` -/

/-- Universe size `192 * r - 1` for Razborov's hard `UDISJ` distribution. -/
abbrev udisjU (r : ℕ) : ℕ := 192 * r - 1

/-- Subset size `k = 48 * r` for Razborov's hard `UDISJ` distribution. -/
abbrev udisjK (r : ℕ) : ℕ := 48 * r

/-- Disjoint `k`-subset pairs `D₀` on `Fin (192r - 1)`. -/
def udisjD0 (r : ℕ) : Finset (Finset (Fin (udisjU r)) × Finset (Fin (udisjU r))) :=
  ((Finset.univ.powersetCard (udisjK r)) ×ˢ (Finset.univ.powersetCard (udisjK r))).filter fun p =>
    Disjoint p.1 p.2

/-- Uniquely-intersecting `k`-subset pairs `D₁` (`|A ∩ B| = 1`) on `Fin (192r - 1)`. -/
def udisjD1 (r : ℕ) : Finset (Finset (Fin (udisjU r)) × Finset (Fin (udisjU r))) :=
  ((Finset.univ.powersetCard (udisjK r)) ×ˢ (Finset.univ.powersetCard (udisjK r))).filter fun p =>
    (p.1 ∩ p.2).card = 1

/-- Set of all `(W, i)` pairs with `|W| = 2k` and `i ∈ W` in `Fin (192r - 1)`. -/
def udisjTSet (r : ℕ) : Finset (Finset (Fin (udisjU r)) × Fin (udisjU r)) :=
  (Finset.univ : Finset (Finset (Fin (udisjU r)) × Fin (udisjU r))).filter fun p =>
    p.1.card = 2 * udisjK r ∧ p.2 ∈ p.1

/-- Swap involution `(W, i) ↦ (insert i Wᶜ, i)` on `udisjTSet r`. -/
def udisjSwap (r : ℕ) (p : Finset (Fin (udisjU r)) × Fin (udisjU r)) :
    Finset (Fin (udisjU r)) × Fin (udisjU r) :=
  (insert p.2 p.1ᶜ, p.2)

private theorem udisjSwap_mem {r : ℕ} (hr : 1 ≤ r)
    {p : Finset (Fin (udisjU r)) × Fin (udisjU r)}
    (hp : p ∈ udisjTSet r) : udisjSwap r p ∈ udisjTSet r := by
  obtain ⟨hW, hi⟩ := (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self _ _⟩
  have hnot : p.2 ∉ p.1ᶜ := by simpa using hi
  dsimp only [udisjSwap]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_compl, Fintype.card_fin, hW]
  dsimp only [udisjU, udisjK]; omega

private theorem udisjSwap_invol {r : ℕ} {p : Finset (Fin (udisjU r)) × Fin (udisjU r)}
    (hp : p ∈ udisjTSet r) : udisjSwap r (udisjSwap r p) = p := by
  obtain ⟨_, hi⟩ := (Finset.mem_filter.mp hp).2
  ext1
  · dsimp only [udisjSwap]
    ext x
    simp only [Finset.mem_insert, Finset.mem_compl]
    by_cases hx : x = p.2
    · subst hx; simp [hi]
    · simp [hx]
  · rfl

private theorem udisjSwap_compl_eq_erase {r : ℕ}
    {p : Finset (Fin (udisjU r)) × Fin (udisjU r)} :
    (udisjSwap r p).1ᶜ = p.1.erase p.2 := by
  ext x
  simp only [udisjSwap, Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or, not_not]

private theorem udisjSwap_erase_eq_compl {r : ℕ}
    {p : Finset (Fin (udisjU r)) × Fin (udisjU r)}
    (hp : p ∈ udisjTSet r) : (udisjSwap r p).1.erase (udisjSwap r p).2 = p.1ᶜ := by
  obtain ⟨_, hi⟩ := (Finset.mem_filter.mp hp).2
  exact Finset.erase_insert (by simpa using hi)

/-- Exact hypergeometric doubling step for `m = 12 * r` and `j + 1 ≤ 4 * r`. -/
private theorem udisj_hypergeom_step {r j : ℕ} (hj : j + 1 ≤ 4 * r) :
    let m := 12 * r
    2 * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j)) ≤
      Nat.choose m (j + 1) * Nat.choose (7 * m) (4 * m - (j + 1)) := by
  intro m
  have h1 : (j + 1) * Nat.choose m (j + 1) = (m - j) * Nat.choose m j := by
    have h := Nat.choose_succ_right_eq m j
    linarith
  have h2 : (4 * m - j) * Nat.choose (7 * m) (4 * m - j) =
      (3 * m + j + 1) * Nat.choose (7 * m) (4 * m - (j + 1)) := by
    have heq : 4 * m - j = (4 * m - (j + 1)) + 1 := by omega
    have hsub : 7 * m - (4 * m - (j + 1)) = 3 * m + j + 1 := by omega
    have h := Nat.choose_succ_right_eq (7 * m) (4 * m - (j + 1))
    rw [← heq, hsub] at h
    linarith
  have hcoef : 2 * ((j + 1) * (3 * m + j + 1)) ≤ (m - j) * (4 * m - j) := by
    have hmj : 8 * r ≤ m - j := by omega
    have h4mj : 44 * r ≤ 4 * m - j := by omega
    have h3mj : 3 * m + j + 1 ≤ 40 * r := by omega
    nlinarith
  have hpos : 0 < (j + 1) * (3 * m + j + 1) := by positivity
  have hprod : ((j + 1) * (3 * m + j + 1)) *
      (2 * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j))) ≤
      ((j + 1) * (3 * m + j + 1)) *
      (Nat.choose m (j + 1) * Nat.choose (7 * m) (4 * m - (j + 1))) := by
    have hlhs : ((j + 1) * (3 * m + j + 1)) *
        (2 * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j))) =
        (2 * ((j + 1) * (3 * m + j + 1))) * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j)) := by
      ring
    have hrhs : ((j + 1) * (3 * m + j + 1)) *
        (Nat.choose m (j + 1) * Nat.choose (7 * m) (4 * m - (j + 1))) =
        ((m - j) * (4 * m - j)) * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j)) := by
      calc ((j + 1) * (3 * m + j + 1)) *
            (Nat.choose m (j + 1) * Nat.choose (7 * m) (4 * m - (j + 1)))
          = ((j + 1) * Nat.choose m (j + 1)) *
            ((3 * m + j + 1) * Nat.choose (7 * m) (4 * m - (j + 1))) := by ring
        _ = ((m - j) * Nat.choose m j) * ((4 * m - j) * Nat.choose (7 * m) (4 * m - j)) := by
            rw [h1, h2]
        _ = ((m - j) * (4 * m - j)) * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j)) := by
            ring
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_right _ hcoef
  exact Nat.le_of_mul_le_mul_left hprod hpos

private theorem udisj_hypergeom_shift {r : ℕ} (j : ℕ) (hj : j < 3 * r) :
    ∀ t : ℕ, t ≤ r →
      2 ^ t * (Nat.choose (12 * r) j * Nat.choose (7 * (12 * r)) (4 * (12 * r) - j)) ≤
        Nat.choose (12 * r) (j + t) * Nat.choose (7 * (12 * r)) (4 * (12 * r) - (j + t))
  | 0, _ => by simp
  | t + 1, ht => by
    have ih := udisj_hypergeom_shift j hj t (by omega)
    have hstep := udisj_hypergeom_step (r := r) (j := j + t) (by omega)
    calc 2 ^ (t + 1) * (Nat.choose (12 * r) j * Nat.choose (7 * (12 * r)) (4 * (12 * r) - j))
        = 2 * (2 ^ t * (Nat.choose (12 * r) j *
            Nat.choose (7 * (12 * r)) (4 * (12 * r) - j))) := by rw [Nat.pow_succ]; ring
      _ ≤ 2 * (Nat.choose (12 * r) (j + t) *
            Nat.choose (7 * (12 * r)) (4 * (12 * r) - (j + t))) := Nat.mul_le_mul_left 2 ih
      _ ≤ Nat.choose (12 * r) (j + t + 1) *
            Nat.choose (7 * (12 * r)) (4 * (12 * r) - (j + t + 1)) := hstep

private theorem udisj_card_inter_eq_choose {α : Type*} [DecidableEq α] (W M : Finset α)
    (hMW : M ⊆ W) (k j : ℕ) (hjk : j ≤ k) :
    ((W.powersetCard k).filter fun A => (A ∩ M).card = j).card =
      Nat.choose M.card j * Nat.choose (W \ M).card (k - j) := by
  let L := (M.powersetCard j) ×ˢ ((W \ M).powersetCard (k - j))
  have hcard : L.card = Nat.choose M.card j * Nat.choose (W \ M).card (k - j) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  rw [← hcard]
  refine Finset.card_bij (fun A _ => (A ∩ M, A \ M)) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAp, hjEq⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAW, hAk⟩ := Finset.mem_powersetCard.mp hAp
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hjEq⟩,
      Finset.mem_powersetCard.mpr ⟨fun x hx => by
        obtain ⟨hxA, hxM⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hAW hxA, hxM⟩, ?_⟩⟩
    have hsplit : (A \ M).card + (A ∩ M).card = A.card := Finset.card_sdiff_add_card_inter A M
    dsimp only; omega
  · intro A₁ _ A₂ _ hEq
    have h1 : A₁ ∩ M = A₂ ∩ M := congrArg Prod.fst hEq
    have h2 : A₁ \ M = A₂ \ M := congrArg Prod.snd hEq
    calc A₁ = (A₁ \ M) ∪ (A₁ ∩ M) := (Finset.sdiff_union_inter A₁ M).symm
      _ = (A₂ \ M) ∪ (A₂ ∩ M) := by rw [h1, h2]
      _ = A₂ := Finset.sdiff_union_inter A₂ M
  · rintro ⟨S, T⟩ hST
    obtain ⟨hSp, hTp⟩ := Finset.mem_product.mp hST
    obtain ⟨hSM, hSc⟩ := Finset.mem_powersetCard.mp hSp
    obtain ⟨hTWM, hTc⟩ := Finset.mem_powersetCard.mp hTp
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT =>
      (Finset.mem_sdiff.mp (hTWM hxT)).2 (hSM hxS)
    have hST_M : (S ∪ T) ∩ M = S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxS | hxT, hxM⟩
        · exact hxS
        · exact absurd hxM (Finset.mem_sdiff.mp (hTWM hxT)).2
      · intro hxS; exact ⟨Or.inl hxS, hSM hxS⟩
    have hST_sdiff : (S ∪ T) \ M = T := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxS | hxT, hxM⟩
        · exact absurd (hSM hxS) hxM
        · exact hxT
      · intro hxT; exact ⟨Or.inr hxT, (Finset.mem_sdiff.mp (hTWM hxT)).2⟩
    refine ⟨S ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩,
      Prod.ext hST_M hST_sdiff⟩
    · exact Finset.union_subset (hSM.trans hMW) (hTWM.trans Finset.sdiff_subset)
    · rw [Finset.card_union_of_disjoint hdisj, hSc, hTc]; omega
    · rw [hST_M, hSc]

private theorem udisj_choose_two_k {k : ℕ} (hk : 1 ≤ k) :
    Nat.choose (2 * k) k = 2 * Nat.choose (2 * k - 1) k := by
  have h1 : (2 * k - 1).succ = 2 * k := by omega
  have h2 : (k - 1).succ = k := by omega
  have hsym : Nat.choose (2 * k - 1) (k - 1) = Nat.choose (2 * k - 1) k := by
    have hch := Nat.choose_symm (show k - 1 ≤ 2 * k - 1 by omega)
    have hsub : 2 * k - 1 - (k - 1) = k := by omega
    rw [hsub] at hch
    exact hch.symm
  have hchoose := Nat.choose_succ_succ (2 * k - 1) (k - 1)
  rw [h1, h2, hsym] at hchoose
  omega

private theorem udisj_card_small_inter_le {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    (W M : Finset α) (hMW : M ⊆ W) (hW : W.card = 8 * (12 * r)) (hM : M.card = 12 * r) :
    let k := 4 * (12 * r)
    2 ^ r * ((W.powersetCard k).filter fun A => (A ∩ M).card < 3 * r).card ≤
      2 * Nat.choose (2 * k - 1) k := by
  intro k
  have hWM : (W \ M).card = 7 * (12 * r) := by
    rw [Finset.card_sdiff_of_subset hMW, hW, hM]; omega
  let bucket : ℕ → Finset (Finset α) := fun j =>
    (W.powersetCard k).filter fun A => (A ∩ M).card = j
  have hsmall_eq : ((W.powersetCard k).filter fun A => (A ∩ M).card < 3 * r).card =
      ∑ j ∈ Finset.range (3 * r), (bucket j).card := by
    have hdisj : (Finset.range (3 * r) : Set ℕ).PairwiseDisjoint bucket := fun j₁ _ j₂ _ hne =>
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext A
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, bucket]
    exact ⟨fun ⟨hA, hlt⟩ => ⟨(A ∩ M).card, hlt, hA, rfl⟩,
      fun ⟨j, hj, hA, heq⟩ => ⟨hA, heq ▸ hj⟩⟩
  have hshift_sum : ∑ j ∈ Finset.range (3 * r), (bucket (j + r)).card ≤
      Nat.choose (2 * k) k := by
    have hdisj : (Finset.range (3 * r) : Set ℕ).PairwiseDisjoint (fun j => bucket (j + r)) :=
      fun j₁ _ j₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (by omega)
    rw [← Finset.card_biUnion hdisj]
    have hsub : (Finset.range (3 * r)).biUnion (fun j => bucket (j + r)) ⊆ W.powersetCard k :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, hW] at hcard_le
    simpa only [show 8 * (12 * r) = 2 * k by dsimp only [k]; omega] using hcard_le
  rw [hsmall_eq, Finset.mul_sum, ← udisj_choose_two_k (by dsimp only [k]; omega)]
  calc ∑ j ∈ Finset.range (3 * r), 2 ^ r * (bucket j).card
      ≤ ∑ j ∈ Finset.range (3 * r), (bucket (j + r)).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjlt := Finset.mem_range.mp hj
        dsimp only [bucket]
        rw [udisj_card_inter_eq_choose W M hMW k j (by dsimp only [k]; omega),
          udisj_card_inter_eq_choose W M hMW k (j + r) (by dsimp only [k]; omega), hM, hWM]
        exact udisj_hypergeom_shift j hjlt r (Nat.le_refl r)
    _ ≤ Nat.choose (2 * k) k := hshift_sum

private def uCntW (r : ℕ) (PA : Finset (Fin (udisjU r)) → Bool) (W : Finset (Fin (udisjU r))) : ℕ :=
  ((W.powersetCard (udisjK r)).filter fun A => PA A = true).card

private def uCnt0 (r : ℕ) (PA : Finset (Fin (udisjU r)) → Bool)
    (W : Finset (Fin (udisjU r))) (i : Fin (udisjU r)) : ℕ :=
  (((W.erase i).powersetCard (udisjK r)).filter fun A => PA A = true).card

private def uCnt1 (r : ℕ) (PA : Finset (Fin (udisjU r)) → Bool)
    (W : Finset (Fin (udisjU r))) (i : Fin (udisjU r)) : ℕ :=
  ((W.powersetCard (udisjK r)).filter fun A => i ∈ A ∧ PA A = true).card

private theorem uCnt0_add_uCnt1 (r : ℕ) (PA : Finset (Fin (udisjU r)) → Bool)
    (W : Finset (Fin (udisjU r))) (i : Fin (udisjU r)) :
    uCnt0 r PA W i + uCnt1 r PA W i = uCntW r PA W := by
  dsimp only [uCnt0, uCnt1, uCntW]
  have h0eq : ((W.erase i).powersetCard (udisjK r)).filter (fun A => PA A = true) =
      (W.powersetCard (udisjK r)).filter (fun A => i ∉ A ∧ PA A = true) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]; tauto
  rw [h0eq]
  have hdisj : Disjoint
      ((W.powersetCard (udisjK r)).filter fun A => i ∉ A ∧ PA A = true)
      ((W.powersetCard (udisjK r)).filter fun A => i ∈ A ∧ PA A = true) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext A; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private theorem sum_uCnt0_over_W {r : ℕ} (PA : Finset (Fin (udisjU r)) → Bool)
    (W : Finset (Fin (udisjU r))) (hW : W.card = 2 * udisjK r) :
    ∑ i ∈ W, uCnt0 r PA W i = udisjK r * uCntW r PA W := by
  have h0eq : ∀ i ∈ W, uCnt0 r PA W i =
      ((W.powersetCard (udisjK r)).filter fun A => PA A = true ∧ i ∉ A).card := by
    intro i _; dsimp only [uCnt0]; congr 1; ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]; tauto
  rw [Finset.sum_congr rfl h0eq]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  dsimp only [uCntW]
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  obtain ⟨hAW, hAk⟩ := Finset.mem_powersetCard.mp hA
  by_cases hPA : PA A = true
  · simp only [hPA, true_and, ↓reduceIte, Nat.mul_one]
    have hfilt : (∑ i ∈ W, if i ∉ A then (1 : ℕ) else 0) = (W \ A).card := by
      rw [← Finset.card_filter]; congr 1; ext i; simp [Finset.mem_sdiff]
    rw [hfilt, Finset.card_sdiff_of_subset hAW, hW, hAk]; omega
  · simp [hPA]

private theorem udisj_bad_elements_lt_m {r : ℕ} (hr : 1 ≤ r)
    (PA : Finset (Fin (udisjU r)) → Bool)
    (W : Finset (Fin (udisjU r))) (hW : W.card = 2 * udisjK r)
    (hnonsparse : 4 * Nat.choose (2 * udisjK r - 1) (udisjK r) < 2 ^ r * uCntW r PA W) :
    (W.filter fun i => 8 * uCnt1 r PA W i < uCntW r PA W).card < 12 * r := by
  by_contra hge
  have hle : 12 * r ≤ (W.filter fun i => 8 * uCnt1 r PA W i < uCntW r PA W).card := by omega
  obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq hle
  have hMW : M ⊆ W := hMsub.trans (Finset.filter_subset _ _)
  have hsum_lt : 8 * ∑ i ∈ M, uCnt1 r PA W i < 12 * r * uCntW r PA W := by
    rw [Finset.mul_sum]
    have hne : M.Nonempty := Finset.card_pos.mp (by omega)
    calc ∑ i ∈ M, 8 * uCnt1 r PA W i
        < ∑ _i ∈ M, uCntW r PA W := Finset.sum_lt_sum_of_nonempty hne fun i hi =>
            (Finset.mem_filter.mp (hMsub hi)).2
      _ = 12 * r * uCntW r PA W := by rw [Finset.sum_const, hMcard, smul_eq_mul]
  have hswap : ∑ i ∈ M, uCnt1 r PA W i =
      ∑ A ∈ (W.powersetCard (udisjK r)).filter (fun A => PA A = true), (A ∩ M).card := by
    dsimp only [uCnt1]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hPA : PA A = true
    · simp only [hPA, and_true, ↓reduceIte]; rw [← Finset.card_filter]
      congr 1; ext i; simp [Finset.mem_inter, and_comm]
    · simp [hPA]
  let Acc := (W.powersetCard (udisjK r)).filter fun A => PA A = true
  let Big := Acc.filter fun A => 3 * r ≤ (A ∩ M).card
  let Small := (W.powersetCard (udisjK r)).filter fun A => (A ∩ M).card < 3 * r
  have hbig_le : 2 * (12 * r) * Big.card ≤ 8 * ∑ i ∈ M, uCnt1 r PA W i := by
    rw [hswap]
    calc 2 * (12 * r) * Big.card = ∑ _A ∈ Big, 8 * (3 * r) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ A ∈ Big, 8 * (A ∩ M).card :=
            Finset.sum_le_sum fun A hA => Nat.mul_le_mul_left 8 (Finset.mem_filter.mp hA).2
      _ = 8 * ∑ A ∈ Big, (A ∩ M).card := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * ∑ A ∈ Acc, (A ∩ M).card :=
            Nat.mul_le_mul_left 8 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have h2big_lt : 2 * Big.card < uCntW r PA W :=
    Nat.lt_of_mul_lt_mul_left (show 12 * r * (2 * Big.card) < 12 * r * uCntW r PA W by linarith)
  have hcov : uCntW r PA W ≤ Big.card + Small.card := by
    have hsub : Acc ⊆ Big ∪ Small := fun A hA => by
      by_cases h3 : 3 * r ≤ (A ∩ M).card
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h3⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, by omega⟩)
    exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hlt2small : uCntW r PA W < 2 * Small.card := by omega
  have htail : 2 ^ r * Small.card ≤ 2 * Nat.choose (2 * udisjK r - 1) (udisjK r) := by
    have h0 := udisj_card_small_inter_le hr W M hMW (by rw [hW]; dsimp only [udisjK]; omega) hMcard
    have hk : 4 * (12 * r) = udisjK r := by dsimp only [udisjK]; omega
    simpa only [hk] using h0
  have hmul_lt : 2 ^ r * uCntW r PA W < 2 ^ r * (2 * Small.card) :=
    Nat.mul_lt_mul_of_pos_left hlt2small (Nat.pow_pos (by decide : 0 < 2))
  have h2small_le : 2 ^ r * (2 * Small.card) ≤ 4 * Nat.choose (2 * udisjK r - 1) (udisjK r) := by
    have : 2 ^ r * (2 * Small.card) = 2 * (2 ^ r * Small.card) := by ring
    have : 4 * Nat.choose (2 * udisjK r - 1) (udisjK r) =
        2 * (2 * Nat.choose (2 * udisjK r - 1) (udisjK r)) := by ring
    omega
  omega

private def udisjW0 (r : ℕ) (PA PB : Finset (Fin (udisjU r)) → Bool) : ℕ :=
  ∑ p ∈ udisjTSet r, uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ

private def udisjW1 (r : ℕ) (PA PB : Finset (Fin (udisjU r)) → Bool) : ℕ :=
  ∑ p ∈ udisjTSet r, uCnt1 r PA p.1 p.2 * uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2

private theorem udisj_abad_bound {r : ℕ} (hr : 1 ≤ r)
    (PA PB : Finset (Fin (udisjU r)) → Bool) :
    let C := Nat.choose (2 * udisjK r - 1) (udisjK r)
    4 * ∑ p ∈ (udisjTSet r).filter (fun p =>
        4 * C < 2 ^ r * uCntW r PA p.1 ∧ 8 * uCnt1 r PA p.1 p.2 < uCntW r PA p.1),
        uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ ≤ udisjW0 r PA PB := by
  intro C
  let T := udisjTSet r
  let isAbad : Finset (Fin (udisjU r)) × Fin (udisjU r) → Prop := fun p =>
    4 * C < 2 ^ r * uCntW r PA p.1 ∧ 8 * uCnt1 r PA p.1 p.2 < uCntW r PA p.1
  let Wset := (Finset.univ : Finset (Finset (Fin (udisjU r)))).filter fun W =>
    W.card = 2 * udisjK r
  have hT_eq : ∀ f : Finset (Fin (udisjU r)) × Fin (udisjU r) → ℕ,
      ∑ p ∈ T, f p = ∑ W ∈ Wset, ∑ i ∈ W, f (W, i) := by
    intro f
    rw [Finset.sum_sigma' Wset (fun W => W) (fun W i => f (W, i))]
    refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hW, hi⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩, hi⟩
    · intro p₁ _ p₂ _ hEq; cases p₁; cases p₂; simp at hEq; exact Prod.ext hEq.1 hEq.2
    · rintro ⟨W, i⟩ hWi
      obtain ⟨hW, hi⟩ := Finset.mem_sigma.mp hWi
      exact ⟨(W, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2, hi⟩, rfl⟩
    · intro _ _; rfl
  change 4 * ∑ p ∈ T.filter isAbad, uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ ≤ udisjW0 r PA PB
  rw [Finset.sum_filter, hT_eq, udisjW0, hT_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun W hW => ?_
  have hWcard : W.card = 2 * udisjK r := (Finset.mem_filter.mp hW).2
  have hsum_all : ∑ i ∈ W, uCnt0 r PA W i * uCntW r PB Wᶜ =
      udisjK r * uCntW r PA W * uCntW r PB Wᶜ := by
    rw [← Finset.sum_mul, sum_uCnt0_over_W PA W hWcard]
  rw [hsum_all]
  by_cases hns : 4 * C < 2 ^ r * uCntW r PA W
  · have hbad_lt := udisj_bad_elements_lt_m hr PA W hWcard hns
    calc 4 * ∑ i ∈ W, (if isAbad (W, i) then uCnt0 r PA W i * uCntW r PB Wᶜ else 0)
        ≤ 4 * ∑ i ∈ W.filter (fun i => 8 * uCnt1 r PA W i < uCntW r PA W),
            uCntW r PA W * uCntW r PB Wᶜ := by
          rw [← Finset.sum_filter]
          refine Nat.mul_le_mul_left 4 ?_
          have hsub : W.filter (fun i => isAbad (W, i)) ⊆
              W.filter (fun i => 8 * uCnt1 r PA W i < uCntW r PA W) := fun i hi =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.2⟩
          calc ∑ i ∈ W.filter (fun i => isAbad (W, i)), uCnt0 r PA W i * uCntW r PB Wᶜ
              ≤ ∑ i ∈ W.filter (fun i => isAbad (W, i)), uCntW r PA W * uCntW r PB Wᶜ :=
                Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _
                  (by have := uCnt0_add_uCnt1 r PA W i; omega)
            _ ≤ _ := Finset.sum_le_sum_of_subset hsub
      _ = 4 * ((W.filter fun i => 8 * uCnt1 r PA W i < uCntW r PA W).card *
            (uCntW r PA W * uCntW r PB Wᶜ)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * ((12 * r) * (uCntW r PA W * uCntW r PB Wᶜ)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.le_of_lt hbad_lt))
      _ = udisjK r * uCntW r PA W * uCntW r PB Wᶜ := by dsimp only [udisjK]; ring
  · have hzero : ∑ i ∈ W, (if isAbad (W, i) then uCnt0 r PA W i * uCntW r PB Wᶜ else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by have : ¬ isAbad (W, i) := fun h => hns h.1; simp [this]
    rw [hzero, Nat.mul_zero]; exact Nat.zero_le _

private theorem udisj_tset_corruption {r : ℕ} (hr : 1 ≤ r)
    (PA PB : Finset (Fin (udisjU r)) → Bool) :
    let C := Nat.choose (2 * udisjK r - 1) (udisjK r)
    2 ^ r * udisjW0 r PA PB ≤ 128 * 2 ^ r * udisjW1 r PA PB + 16 * ((udisjTSet r).card * C ^ 2) := by
  intro C
  let T := udisjTSet r
  have hcnt0_le : ∀ p ∈ T, uCnt0 r PA p.1 p.2 ≤ C := by
    intro p hp
    obtain ⟨hW, hi⟩ := (Finset.mem_filter.mp hp).2
    have hle := Finset.card_filter_le ((p.1.erase p.2).powersetCard (udisjK r)) (fun A => PA A = true)
    rwa [Finset.card_powersetCard, Finset.card_erase_of_mem hi, hW] at hle
  have hcntB0_le : ∀ p ∈ T, uCntW r PB p.1ᶜ ≤ C := by
    intro p hp
    have hW := (Finset.mem_filter.mp hp).2.1
    have hle := Finset.card_filter_le (p.1ᶜ.powersetCard (udisjK r)) (fun B => PB B = true)
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hW] at hle
    have heq : udisjU r - 2 * udisjK r = 2 * udisjK r - 1 := by dsimp only [udisjU, udisjK]; omega
    rwa [heq] at hle
  let isAbad : Finset (Fin (udisjU r)) × Fin (udisjU r) → Prop := fun p =>
    4 * C < 2 ^ r * uCntW r PA p.1 ∧ 8 * uCnt1 r PA p.1 p.2 < uCntW r PA p.1
  let isBbad : Finset (Fin (udisjU r)) × Fin (udisjU r) → Prop := fun p =>
    4 * C < 2 ^ r * uCntW r PB (udisjSwap r p).1 ∧
    8 * uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2 < uCntW r PB (udisjSwap r p).1
  have hAbad_bound := udisj_abad_bound hr PA PB
  have hswap_w0 : udisjW0 r PB PA = udisjW0 r PA PB := by
    dsimp only [udisjW0]
    refine Finset.sum_bij (fun p _ => udisjSwap r p) ?_ ?_ ?_ ?_
    · intro p hp; exact udisjSwap_mem hr hp
    · intro p₁ hp₁ p₂ hp₂ hEq
      have := congrArg (udisjSwap r) hEq
      rwa [udisjSwap_invol hp₁, udisjSwap_invol hp₂] at this
    · intro q hq; exact ⟨udisjSwap r q, udisjSwap_mem hr hq, udisjSwap_invol hq⟩
    · intro p hp
      have h1 : uCnt0 r PA (udisjSwap r p).1 (udisjSwap r p).2 = uCntW r PA p.1ᶜ := by
        dsimp only [uCnt0, uCntW]; rw [udisjSwap_erase_eq_compl hp]
      have h2 : uCntW r PB (udisjSwap r p).1ᶜ = uCnt0 r PB p.1 p.2 := by
        dsimp only [uCnt0, uCntW]; rw [udisjSwap_compl_eq_erase]
      rw [h1, h2, Nat.mul_comm]
  have hBbad_bound : 4 * ∑ p ∈ T.filter isBbad, uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ ≤
      udisjW0 r PA PB := by
    let isAbadB : Finset (Fin (udisjU r)) × Fin (udisjU r) → Prop := fun q =>
      4 * C < 2 ^ r * uCntW r PB q.1 ∧ 8 * uCnt1 r PB q.1 q.2 < uCntW r PB q.1
    have hbij : ∑ p ∈ T.filter isBbad, uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ =
        ∑ q ∈ T.filter isAbadB, uCnt0 r PB q.1 q.2 * uCntW r PA q.1ᶜ := by
      refine Finset.sum_bij (fun p _ => udisjSwap r p) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpT, hbad⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨udisjSwap_mem hr hpT, hbad⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        have := congrArg (udisjSwap r) hEq
        rwa [udisjSwap_invol (Finset.mem_filter.mp hp₁).1,
          udisjSwap_invol (Finset.mem_filter.mp hp₂).1] at this
      · intro q hq
        obtain ⟨hqT, hqbad⟩ := Finset.mem_filter.mp hq
        refine ⟨udisjSwap r q, Finset.mem_filter.mpr ⟨udisjSwap_mem hr hqT, ?_⟩, udisjSwap_invol hqT⟩
        dsimp only [isBbad]; rwa [udisjSwap_invol hqT]
      · intro p hp
        have hpT := (Finset.mem_filter.mp hp).1
        have h1 : uCnt0 r PB (udisjSwap r p).1 (udisjSwap r p).2 = uCntW r PB p.1ᶜ := by
          dsimp only [uCnt0, uCntW]; rw [udisjSwap_erase_eq_compl hpT]
        have h2 : uCntW r PA (udisjSwap r p).1ᶜ = uCnt0 r PA p.1 p.2 := by
          dsimp only [uCnt0, uCntW]; rw [udisjSwap_compl_eq_erase]
        rw [h1, h2, Nat.mul_comm]
    rw [hbij, ← hswap_w0]
    exact udisj_abad_bound hr PB PA
  have hpoint : ∀ p ∈ T,
      2 ^ r * (uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) ≤
        (if isAbad p then 2 ^ r * (uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) else 0) +
        (if isBbad p then 2 ^ r * (uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) else 0) +
        64 * (2 ^ r * (uCnt1 r PA p.1 p.2 * uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2)) +
        8 * C ^ 2 := by
    intro p hp
    by_cases hA : isAbad p
    · simp only [hA, ↓reduceIte]; omega
    · by_cases hB : isBbad p
      · simp only [hB, ↓reduceIte]; omega
      · by_cases hAs : 2 ^ r * uCntW r PA p.1 ≤ 4 * C
        · have h0le : uCnt0 r PA p.1 p.2 ≤ uCntW r PA p.1 := by
            have := uCnt0_add_uCnt1 r PA p.1 p.2; omega
          have hbound : 2 ^ r * (uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) ≤ 4 * C ^ 2 := by
            calc 2 ^ r * (uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ)
                = (2 ^ r * uCnt0 r PA p.1 p.2) * uCntW r PB p.1ᶜ := by ring
              _ ≤ (2 ^ r * uCntW r PA p.1) * C :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ h0le) (hcntB0_le p hp)
              _ ≤ (4 * C) * C := Nat.mul_le_mul_right C hAs
              _ = 4 * C ^ 2 := by ring
          omega
        · by_cases hBs : 2 ^ r * uCntW r PB (udisjSwap r p).1 ≤ 4 * C
          · have hble : uCntW r PB p.1ᶜ ≤ uCntW r PB (udisjSwap r p).1 := by
              have h1 : uCnt0 r PB (udisjSwap r p).1 (udisjSwap r p).2 = uCntW r PB p.1ᶜ := by
                dsimp only [uCnt0, uCntW]; rw [udisjSwap_erase_eq_compl hp]
              have h2 := uCnt0_add_uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2
              omega
            have hbound : 2 ^ r * (uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) ≤ 4 * C ^ 2 := by
              calc 2 ^ r * (uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ)
                  = uCnt0 r PA p.1 p.2 * (2 ^ r * uCntW r PB p.1ᶜ) := by ring
                _ ≤ C * (2 ^ r * uCntW r PB (udisjSwap r p).1) :=
                    Nat.mul_le_mul (hcnt0_le p hp) (Nat.mul_le_mul_left _ hble)
                _ ≤ C * (4 * C) := Nat.mul_le_mul_left C hBs
                _ = 4 * C ^ 2 := by ring
            omega
          · have h0a : uCnt0 r PA p.1 p.2 ≤ 8 * uCnt1 r PA p.1 p.2 := by
              have haGood : uCntW r PA p.1 ≤ 8 * uCnt1 r PA p.1 p.2 := by
                by_contra hlt; exact hA ⟨by omega, by omega⟩
              have := uCnt0_add_uCnt1 r PA p.1 p.2; omega
            have h0b : uCntW r PB p.1ᶜ ≤ 8 * uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2 := by
              have hbGood : uCntW r PB (udisjSwap r p).1 ≤
                  8 * uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2 := by
                by_contra hlt; exact hB ⟨by omega, by omega⟩
              have h1 : uCnt0 r PB (udisjSwap r p).1 (udisjSwap r p).2 = uCntW r PB p.1ᶜ := by
                dsimp only [uCnt0, uCntW]; rw [udisjSwap_erase_eq_compl hp]
              have := uCnt0_add_uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2; omega
            have hmul64 : uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ ≤
                64 * (uCnt1 r PA p.1 p.2 * uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2) := by
              calc _ ≤ (8 * uCnt1 r PA p.1 p.2) *
                    (8 * uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2) := Nat.mul_le_mul h0a h0b
                _ = 64 * (uCnt1 r PA p.1 p.2 *
                    uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2) := by ring
            have hmul2 := Nat.mul_le_mul_left (2 ^ r) hmul64
            have heq : 2 ^ r * (64 * (uCnt1 r PA p.1 p.2 *
                uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2)) =
                64 * (2 ^ r * (uCnt1 r PA p.1 p.2 *
                uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2)) := by ring
            omega
  have hsum_all : 2 ^ r * udisjW0 r PA PB ≤
      2 ^ r * (∑ p ∈ T.filter isAbad, uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) +
      2 ^ r * (∑ p ∈ T.filter isBbad, uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) +
      64 * (2 ^ r * udisjW1 r PA PB) + 8 * (T.card * C ^ 2) := by
    dsimp only [udisjW0, udisjW1]
    rw [Finset.mul_sum]
    calc ∑ p ∈ T, 2 ^ r * (uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ)
        ≤ ∑ p ∈ T,
            ((if isAbad p then 2 ^ r * (uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) else 0) +
             (if isBbad p then 2 ^ r * (uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) else 0) +
             64 * (2 ^ r * (uCnt1 r PA p.1 p.2 * uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2)) +
             8 * C ^ 2) := Finset.sum_le_sum hpoint
      _ = 2 ^ r * (∑ p ∈ T.filter isAbad, uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) +
          2 ^ r * (∑ p ∈ T.filter isBbad, uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) +
          64 * (2 ^ r * ∑ p ∈ T, uCnt1 r PA p.1 p.2 * uCnt1 r PB (udisjSwap r p).1 (udisjSwap r p).2) +
          8 * (T.card * C ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
            Finset.sum_const, smul_eq_mul]
  have h4A : 4 * (2 ^ r * ∑ p ∈ T.filter isAbad, uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) ≤
      2 ^ r * udisjW0 r PA PB := by
    have hA' : 4 * ∑ p ∈ T.filter isAbad, uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ ≤
        udisjW0 r PA PB := hAbad_bound
    have := Nat.mul_le_mul_left (2 ^ r) hA'; linarith
  have h4B : 4 * (2 ^ r * ∑ p ∈ T.filter isBbad, uCnt0 r PA p.1 p.2 * uCntW r PB p.1ᶜ) ≤
      2 ^ r * udisjW0 r PA PB := by
    have := Nat.mul_le_mul_left (2 ^ r) hBbad_bound; linarith
  have h128 : 128 * 2 ^ r * udisjW1 r PA PB = 2 * (64 * (2 ^ r * udisjW1 r PA PB)) := by ring
  have htw_eq : 16 * ((udisjTSet r).card * C ^ 2) = 2 * (8 * (T.card * C ^ 2)) := by
    dsimp only [T]; ring
  omega

private theorem udisjD0_double_count {r : ℕ} (hr : 1 ≤ r)
    (P : Finset (Fin (udisjU r)) → Finset (Fin (udisjU r)) → Bool) :
    ∑ q ∈ udisjTSet r,
        ∑ A ∈ (q.1.erase q.2).powersetCard (udisjK r),
          ∑ B ∈ q.1ᶜ.powersetCard (udisjK r), (if P A B = true then (1 : ℕ) else 0) =
      (udisjK r * Nat.choose (2 * udisjK r - 1) (udisjK r)) *
        ((udisjD0 r).filter fun ab => P ab.1 ab.2 = true).card := by
  let Inc := ((udisjTSet r) ×ˢ (udisjD0 r)).filter fun x =>
    P x.2.1 x.2.2 = true ∧ x.2.1 ⊆ x.1.1.erase x.1.2 ∧ x.2.2 ⊆ x.1.1ᶜ
  have hlhs : ∑ q ∈ udisjTSet r,
      ∑ A ∈ (q.1.erase q.2).powersetCard (udisjK r),
        ∑ B ∈ q.1ᶜ.powersetCard (udisjK r), (if P A B = true then (1 : ℕ) else 0) = Inc.card := by
    have hfib : ∀ q ∈ udisjTSet r,
        ∑ A ∈ (q.1.erase q.2).powersetCard (udisjK r),
          ∑ B ∈ q.1ᶜ.powersetCard (udisjK r), (if P A B = true then (1 : ℕ) else 0) =
        ((udisjD0 r).filter fun ab => P ab.1 ab.2 = true ∧ ab.1 ⊆ q.1.erase q.2 ∧ ab.2 ⊆ q.1ᶜ).card := by
      intro q _
      rw [← Finset.sum_product', ← Finset.card_filter]
      congr 1; ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, udisjD0,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩⟩, hP⟩
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
          (Finset.mem_compl.mp (hBsub hxB)) (Finset.mem_erase.mp (hAsub hxA)).2
        exact ⟨⟨⟨hAcard, hBcard⟩, hdisj⟩, hP, hAsub, hBsub⟩
      · rintro ⟨⟨⟨hAcard, hBcard⟩, _⟩, hP, hAsub, hBsub⟩
        exact ⟨⟨⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩⟩, hP⟩
    rw [Finset.sum_congr rfl hfib]
    dsimp only [Inc]; rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
  have hrhs : Inc.card =
      (udisjK r * Nat.choose (2 * udisjK r - 1) (udisjK r)) *
        ((udisjD0 r).filter fun ab => P ab.1 ab.2 = true).card := by
    dsimp only [Inc]; rw [Finset.card_filter, Finset.sum_product_right]
    have hfib : ∀ ab ∈ udisjD0 r,
        (∑ q ∈ udisjTSet r,
          if P ab.1 ab.2 = true ∧ ab.1 ⊆ q.1.erase q.2 ∧ ab.2 ⊆ q.1ᶜ then (1 : ℕ) else 0) =
        if P ab.1 ab.2 = true then udisjK r * Nat.choose (2 * udisjK r - 1) (udisjK r) else 0 := by
      intro ⟨A, B⟩ hab
      obtain ⟨hAB, hdisj⟩ := Finset.mem_filter.mp hab
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
      have hAc : A.card = udisjK r := (Finset.mem_powersetCard.mp hA).2
      have hBc : B.card = udisjK r := (Finset.mem_powersetCard.mp hB).2
      by_cases hP : P A B = true
      · simp only [hP, true_and, ↓reduceIte]; rw [← Finset.card_filter]
        let R := (A ∪ B)ᶜ
        have hRc : R.card = 2 * udisjK r - 1 := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj, hAc, hBc]
          dsimp only [udisjU, udisjK]; omega
        let Dom := (R.powersetCard (udisjK r)).sigma fun S => S
        have hDom : Dom.card = udisjK r * Nat.choose (2 * udisjK r - 1) (udisjK r) := by
          rw [Finset.card_sigma]
          have hconst : ∀ S ∈ R.powersetCard (udisjK r), S.card = udisjK r := fun _ hS =>
            (Finset.mem_powersetCard.mp hS).2
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
            Finset.card_powersetCard, hRc, Nat.mul_comm]
        rw [← hDom]
        refine Finset.card_bij (fun q _ => ⟨q.1 \ A, q.2⟩) ?_ ?_ ?_
        · intro ⟨W, i⟩ hq
          obtain ⟨hqT, hAe, hBc'⟩ := Finset.mem_filter.mp hq
          obtain ⟨hW, hiW⟩ := (Finset.mem_filter.mp hqT).2
          obtain ⟨hAW, hiA⟩ := Finset.subset_erase.mp hAe
          have hdisjWB : Disjoint W B := Finset.disjoint_left.mpr fun x hxW hxB =>
            (Finset.mem_compl.mp (hBc' hxB)) hxW
          refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx => by
            obtain ⟨hxW, hxA⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_compl.mpr fun hAB' => by
              rcases Finset.mem_union.mp hAB' with hxA' | hxB
              · exact hxA hxA'
              · exact Finset.disjoint_left.mp hdisjWB hxW hxB, ?_⟩,
            Finset.mem_sdiff.mpr ⟨hiW, hiA⟩⟩
          rw [Finset.card_sdiff_of_subset hAW, hW, hAc]; omega
        · intro q₁ hq₁ q₂ hq₂ hEq
          have hA1 := (Finset.subset_erase.mp (Finset.mem_filter.mp hq₁).2.1).1
          have hA2 := (Finset.subset_erase.mp (Finset.mem_filter.mp hq₂).2.1).1
          have h1 : q₁.1 \ A = q₂.1 \ A := congrArg Sigma.fst hEq
          have h2 : q₁.2 = q₂.2 := eq_of_heq (Sigma.mk.inj hEq).2
          have hW : q₁.1 = q₂.1 := by
            calc q₁.1 = (q₁.1 \ A) ∪ A := (Finset.sdiff_union_of_subset hA1).symm
              _ = (q₂.1 \ A) ∪ A := by rw [h1]
              _ = q₂.1 := Finset.sdiff_union_of_subset hA2
          exact Prod.ext hW h2
        · rintro ⟨S, i⟩ hSi
          obtain ⟨hSp, hiS⟩ := Finset.mem_sigma.mp hSi
          obtain ⟨hSR, hSc⟩ := Finset.mem_powersetCard.mp hSp
          have hdisjSA : Disjoint S A := Finset.disjoint_left.mpr fun x hxS hxA =>
            (Finset.mem_compl.mp (hSR hxS)) (Finset.mem_union_left _ hxA)
          have hdisjSB : Disjoint S B := Finset.disjoint_left.mpr fun x hxS hxB =>
            (Finset.mem_compl.mp (hSR hxS)) (Finset.mem_union_right _ hxB)
          refine ⟨(S ∪ A, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            Finset.mem_union_left _ hiS⟩, ?_, ?_⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisjSA, hSc, hAc]; omega
          · exact Finset.subset_erase.mpr ⟨Finset.subset_union_right,
              fun hiA => Finset.disjoint_left.mp hdisjSA hiS hiA⟩
          · intro x hxB
            exact Finset.mem_compl.mpr fun hxSA => by
              rcases Finset.mem_union.mp hxSA with hxS | hxA
              · exact Finset.disjoint_left.mp hdisjSB hxS hxB
              · exact Finset.disjoint_left.mp hdisj hxA hxB
          · ext1
            · exact Finset.union_sdiff_cancel_right hdisjSA
            · exact HEq.rfl
      · simp [hP]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hlhs, hrhs]

private theorem udisjD1_double_count {r : ℕ} (hr : 1 ≤ r)
    (P : Finset (Fin (udisjU r)) → Finset (Fin (udisjU r)) → Bool) :
    ∑ q ∈ udisjTSet r,
        ∑ A ∈ (q.1.powersetCard (udisjK r)).filter (fun A => q.2 ∈ A),
          ∑ B ∈ ((udisjSwap r q).1.powersetCard (udisjK r)).filter (fun B => q.2 ∈ B),
            (if P A B = true then (1 : ℕ) else 0) =
      (2 * Nat.choose (2 * udisjK r - 1) (udisjK r)) *
        ((udisjD1 r).filter fun ab => P ab.1 ab.2 = true).card := by
  let Inc := ((udisjTSet r) ×ˢ (udisjD1 r)).filter fun x =>
    P x.2.1 x.2.2 = true ∧ x.2.1 ⊆ x.1.1 ∧ x.2.2 ⊆ (udisjSwap r x.1).1 ∧
    x.1.2 ∈ x.2.1 ∧ x.1.2 ∈ x.2.2
  have hlhs : ∑ q ∈ udisjTSet r,
      ∑ A ∈ (q.1.powersetCard (udisjK r)).filter (fun A => q.2 ∈ A),
        ∑ B ∈ ((udisjSwap r q).1.powersetCard (udisjK r)).filter (fun B => q.2 ∈ B),
          (if P A B = true then (1 : ℕ) else 0) = Inc.card := by
    have hfib : ∀ q ∈ udisjTSet r,
        ∑ A ∈ (q.1.powersetCard (udisjK r)).filter (fun A => q.2 ∈ A),
          ∑ B ∈ ((udisjSwap r q).1.powersetCard (udisjK r)).filter (fun B => q.2 ∈ B),
            (if P A B = true then (1 : ℕ) else 0) =
        ((udisjD1 r).filter fun ab => P ab.1 ab.2 = true ∧ ab.1 ⊆ q.1 ∧ ab.2 ⊆ (udisjSwap r q).1 ∧
          q.2 ∈ ab.1 ∧ q.2 ∈ ab.2).card := by
      intro q _
      rw [← Finset.sum_product', ← Finset.card_filter]
      congr 1; ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, udisjD1,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨⟨⟨hAW, hAc⟩, hiA⟩, ⟨⟨hBW, hBc⟩, hiB⟩⟩, hP⟩
        have hinter : A ∩ B = {q.2} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxA, hxB⟩
            rcases Finset.mem_insert.mp (hBW hxB) with rfl | hxC
            · rfl
            · exact absurd (hAW hxA) (Finset.mem_compl.mp hxC)
          · rintro rfl; exact ⟨hiA, hiB⟩
        exact ⟨⟨⟨hAc, hBc⟩, by rw [hinter, Finset.card_singleton]⟩, hP, hAW, hBW, hiA, hiB⟩
      · rintro ⟨⟨⟨hAc, hBc⟩, _⟩, hP, hAW, hBW, hiA, hiB⟩
        exact ⟨⟨⟨⟨hAW, hAc⟩, hiA⟩, ⟨⟨hBW, hBc⟩, hiB⟩⟩, hP⟩
    rw [Finset.sum_congr rfl hfib]
    dsimp only [Inc]; rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
  have hrhs : Inc.card =
      (2 * Nat.choose (2 * udisjK r - 1) (udisjK r)) *
        ((udisjD1 r).filter fun ab => P ab.1 ab.2 = true).card := by
    dsimp only [Inc]; rw [Finset.card_filter, Finset.sum_product_right]
    have h2k := udisj_choose_two_k (show 1 ≤ udisjK r by dsimp only [udisjK]; omega)
    have hfib : ∀ ab ∈ udisjD1 r,
        (∑ q ∈ udisjTSet r,
          if P ab.1 ab.2 = true ∧ ab.1 ⊆ q.1 ∧ ab.2 ⊆ (udisjSwap r q).1 ∧
            q.2 ∈ ab.1 ∧ q.2 ∈ ab.2 then (1 : ℕ) else 0) =
        if P ab.1 ab.2 = true then 2 * Nat.choose (2 * udisjK r - 1) (udisjK r) else 0 := by
      intro ⟨A, B⟩ hab
      obtain ⟨hAB, hcard1⟩ := Finset.mem_filter.mp hab
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
      have hAc : A.card = udisjK r := (Finset.mem_powersetCard.mp hA).2
      have hBc : B.card = udisjK r := (Finset.mem_powersetCard.mp hB).2
      obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp hcard1
      have hi0A : i0 ∈ A := (Finset.mem_inter.mp (by rw [hi0_eq]; exact Finset.mem_singleton_self i0)).1
      have hi0B : i0 ∈ B := (Finset.mem_inter.mp (by rw [hi0_eq]; exact Finset.mem_singleton_self i0)).2
      by_cases hP : P A B = true
      · simp only [hP, true_and, ↓reduceIte]; rw [← Finset.card_filter, ← h2k]
        let R := (A ∪ B)ᶜ
        have hRc : R.card = 2 * udisjK r := by
          have hABc := Finset.card_union_add_card_inter A B
          have hAB_le : (A ∪ B).card ≤ udisjU r := by
            simpa only [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
          dsimp only [R]; rw [Finset.card_compl, Fintype.card_fin]
          dsimp only [udisjU, udisjK] at hAc hBc hAB_le hcard1 ⊢; omega
        rw [← hRc, ← Finset.card_powersetCard]
        refine Finset.card_bij (fun q _ => q.1 \ A) ?_ ?_ ?_
        · intro ⟨W, i⟩ hq
          obtain ⟨hqT, hAW, hBS, hiA, hiB⟩ := Finset.mem_filter.mp hq
          obtain ⟨hW, _⟩ := (Finset.mem_filter.mp hqT).2
          have hi_eq : i = i0 := by
            have : i ∈ A ∩ B := Finset.mem_inter.mpr ⟨hiA, hiB⟩
            rw [hi0_eq] at this; exact Finset.mem_singleton.mp this
          subst hi_eq
          refine Finset.mem_powersetCard.mpr ⟨fun x hx => by
            obtain ⟨hxW, hxA⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_compl.mpr fun hAB' => by
              rcases Finset.mem_union.mp hAB' with hxA' | hxB
              · exact hxA hxA'
              · rcases Finset.mem_insert.mp (hBS hxB) with rfl | hxC
                · exact hxA hi0A
                · exact (Finset.mem_compl.mp hxC) hxW, ?_⟩
          rw [Finset.card_sdiff_of_subset hAW, hW, hAc]; omega
        · intro q₁ hq₁ q₂ hq₂ hEq
          obtain ⟨_, hA1, _, hi1A, hi1B⟩ := Finset.mem_filter.mp hq₁
          obtain ⟨_, hA2, _, hi2A, hi2B⟩ := Finset.mem_filter.mp hq₂
          have hq1_i : q₁.2 = i0 := Finset.mem_singleton.mp (hi0_eq ▸ Finset.mem_inter.mpr ⟨hi1A, hi1B⟩)
          have hq2_i : q₂.2 = i0 := Finset.mem_singleton.mp (hi0_eq ▸ Finset.mem_inter.mpr ⟨hi2A, hi2B⟩)
          have hW : q₁.1 = q₂.1 := by
            calc q₁.1 = (q₁.1 \ A) ∪ A := (Finset.sdiff_union_of_subset hA1).symm
              _ = (q₂.1 \ A) ∪ A := by rw [hEq]
              _ = q₂.1 := Finset.sdiff_union_of_subset hA2
          exact Prod.ext hW (hq1_i.trans hq2_i.symm)
        · intro S hSp
          obtain ⟨hSR, hSc⟩ := Finset.mem_powersetCard.mp hSp
          have hdisjSA : Disjoint S A := Finset.disjoint_left.mpr fun x hxS hxA =>
            (Finset.mem_compl.mp (hSR hxS)) (Finset.mem_union_left _ hxA)
          have hdisjSB : Disjoint S B := Finset.disjoint_left.mpr fun x hxS hxB =>
            (Finset.mem_compl.mp (hSR hxS)) (Finset.mem_union_right _ hxB)
          refine ⟨(S ∪ A, i0), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            Finset.mem_union_right _ hi0A⟩, Finset.subset_union_right, ?_, hi0A, hi0B⟩,
            Finset.union_sdiff_cancel_right hdisjSA⟩
          · rw [Finset.card_union_of_disjoint hdisjSA, hSc, hAc]; omega
          · intro x hxB
            by_cases hxi : x = i0
            · subst hxi; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_compl.mpr fun hxSA => ?_)
              rcases Finset.mem_union.mp hxSA with hxS | hxA
              · exact Finset.disjoint_left.mp hdisjSB hxS hxB
              · exact hxi (Finset.mem_singleton.mp (hi0_eq ▸ Finset.mem_inter.mpr ⟨hxA, hxB⟩))
      · simp [hP]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hlhs, hrhs]

/-- **Public Razborov (1992) Rectangle Corruption Bound on `UDISJ_{192r - 1}`:**
For every `r ≥ 1` and every rectangle `R` on `{0, 1}^{192r - 1} × {0, 1}^{192r - 1}`,
`2 ^ r * (k · C · |R ∩ D₀|) ≤ 128 · 2 ^ r * (2 · C · |R ∩ D₁|) + 16 · |TSet| · C²`. -/
theorem udisj_rect_corruption {r : ℕ} (hr : 1 ≤ r)
    (R : BoolRect (Assignment (udisjU r)) (Assignment (udisjU r))) :
    let C := Nat.choose (2 * udisjK r - 1) (udisjK r)
    2 ^ r * ((udisjK r * C) *
        ((udisjD0 r).filter fun ab => R.mem (setToAssign ab.1) (setToAssign ab.2) = true).card) ≤
      128 * 2 ^ r * ((2 * C) *
        ((udisjD1 r).filter fun ab => R.mem (setToAssign ab.1) (setToAssign ab.2) = true).card) +
      16 * ((udisjTSet r).card * C ^ 2) := by
  intro C
  let PA : Finset (Fin (udisjU r)) → Bool := fun A => R.A (setToAssign A)
  let PB : Finset (Fin (udisjU r)) → Bool := fun B => R.B (setToAssign B)
  have h0 : udisjW0 r PA PB = (udisjK r * C) *
      ((udisjD0 r).filter fun ab => R.mem (setToAssign ab.1) (setToAssign ab.2) = true).card := by
    rw [← udisjD0_double_count hr (fun A B => R.mem (setToAssign A) (setToAssign B))]
    dsimp only [udisjW0, uCnt0, uCntW]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    dsimp only [PA, PB, BoolRect.mem]
    by_cases hA : R.A (setToAssign A) = true <;> by_cases hB : R.B (setToAssign B) = true <;>
      simp [hA, hB]
  have h1 : udisjW1 r PA PB = (2 * C) *
      ((udisjD1 r).filter fun ab => R.mem (setToAssign ab.1) (setToAssign ab.2) = true).card := by
    rw [← udisjD1_double_count hr (fun A B => R.mem (setToAssign A) (setToAssign B))]
    dsimp only [udisjW1, uCnt1]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hAeq : ((q.1.powersetCard (udisjK r)).filter fun A => q.2 ∈ A ∧ PA A = true).card =
        ∑ A ∈ (q.1.powersetCard (udisjK r)).filter (fun A => q.2 ∈ A),
          if PA A = true then (1 : ℕ) else 0 := by
      rw [← Finset.card_filter]; congr 1; ext A; simp [and_assoc]
    have hBeq : (((udisjSwap r q).1.powersetCard (udisjK r)).filter
          fun B => (udisjSwap r q).2 ∈ B ∧ PB B = true).card =
        ∑ B ∈ ((udisjSwap r q).1.powersetCard (udisjK r)).filter (fun B => q.2 ∈ B),
          if PB B = true then (1 : ℕ) else 0 := by
      rw [← Finset.card_filter]; congr 1; ext B
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]; dsimp only [udisjSwap]; tauto
    rw [hAeq, hBeq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    dsimp only [PA, PB, BoolRect.mem]
    by_cases hA : R.A (setToAssign A) = true <;> by_cases hB : R.B (setToAssign B) = true <;>
      simp [hA, hB]
  have hcor := udisj_tset_corruption hr PA PB
  rwa [h0, h1] at hcor

/-- Exact normalization identities for `udisjD0 r` and `udisjD1 r`. -/
private theorem udisj_totals {r : ℕ} (hr : 1 ≤ r) :
    let C := Nat.choose (2 * udisjK r - 1) (udisjK r)
    let TW := (udisjTSet r).card * C ^ 2
    (udisjK r * C) * (udisjD0 r).card = TW ∧
    (2 * C) * (udisjD1 r).card = TW ∧
    0 < TW := by
  intro C TW
  have hD0_tot : (udisjK r * C) * (udisjD0 r).card = TW := by
    have h := udisjD0_double_count hr (fun _ _ => true)
    simp only [↓reduceIte, Finset.filter_true] at h
    rw [← h]; dsimp only [TW]; rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hW, hi⟩ := (Finset.mem_filter.mp hq).2
    have hA : ((q.1.erase q.2).powersetCard (udisjK r)).card = C := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hi, hW]
    have hB : (q.1ᶜ.powersetCard (udisjK r)).card = C := by
      rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hW]
      have : udisjU r - 2 * udisjK r = 2 * udisjK r - 1 := by dsimp only [udisjU, udisjK]; omega
      rw [this]
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one, hA, hB, sq]
  have hD1_tot : (2 * C) * (udisjD1 r).card = TW := by
    have h := udisjD1_double_count hr (fun _ _ => true)
    simp only [↓reduceIte, Finset.filter_true] at h
    rw [← h]; dsimp only [TW]; rw [← smul_eq_mul, ← Finset.sum_const]
    have h2C := udisj_choose_two_k (show 1 ≤ udisjK r by dsimp only [udisjK]; omega)
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hW, hi⟩ := (Finset.mem_filter.mp hq).2
    have hA : ((q.1.powersetCard (udisjK r)).filter fun A => q.2 ∈ A).card = C := by
      have hsum := uCnt0_add_uCnt1 r (fun _ => true) q.1 q.2
      have h0 : uCnt0 r (fun _ => true) q.1 q.2 = C := by
        dsimp only [uCnt0]
        simp only [Finset.filter_true, Finset.card_powersetCard, Finset.card_erase_of_mem hi, hW]
        rfl
      have hW' : uCntW r (fun _ => true) q.1 = 2 * C := by
        dsimp only [uCntW]; simp only [Finset.filter_true, Finset.card_powersetCard, hW]
        exact h2C
      have h1eq : uCnt1 r (fun _ => true) q.1 q.2 =
          ((q.1.powersetCard (udisjK r)).filter fun A => q.2 ∈ A).card := by
        dsimp only [uCnt1]; congr 1; ext A; simp
      omega
    have hB : (((udisjSwap r q).1.powersetCard (udisjK r)).filter fun B => q.2 ∈ B).card = C := by
      obtain ⟨hW', hi'⟩ := (Finset.mem_filter.mp (udisjSwap_mem hr hq)).2
      have hi'' : q.2 ∈ (udisjSwap r q).1 := hi'
      have hsum := uCnt0_add_uCnt1 r (fun _ => true) (udisjSwap r q).1 q.2
      have h0 : uCnt0 r (fun _ => true) (udisjSwap r q).1 q.2 = C := by
        dsimp only [uCnt0]
        simp only [Finset.filter_true, Finset.card_powersetCard, Finset.card_erase_of_mem hi'', hW']
        rfl
      have hW'' : uCntW r (fun _ => true) (udisjSwap r q).1 = 2 * C := by
        dsimp only [uCntW]; simp only [Finset.filter_true, Finset.card_powersetCard, hW']
        exact h2C
      have h1eq : uCnt1 r (fun _ => true) (udisjSwap r q).1 q.2 =
          (((udisjSwap r q).1.powersetCard (udisjK r)).filter fun B => q.2 ∈ B).card := by
        dsimp only [uCnt1]; congr 1; ext B; simp
      omega
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one, hA, hB, sq]
  have hTW_pos : 0 < TW := by
    have hCpos : 0 < C := Nat.choose_pos (by dsimp only [udisjK]; omega)
    have hTpos : 0 < (udisjTSet r).card := by
      have hle : 2 * udisjK r ≤ (Finset.univ : Finset (Fin (udisjU r))).card := by
        rw [Finset.card_univ, Fintype.card_fin]; dsimp only [udisjU, udisjK]; omega
      obtain ⟨W, _, hWc⟩ := Finset.exists_subset_card_eq hle
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hWc]; dsimp only [udisjK]; omega)
      exact Finset.card_pos.mpr ⟨(W, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWc, hi⟩⟩
    exact Nat.mul_pos hTpos (Nat.pow_pos hCpos)
  exact ⟨hD0_tot, hD1_tot, hTW_pos⟩

private theorem udisj_eval_on_D0_D1 {r : ℕ}
    {F : Assignment (udisjU r) → Assignment (udisjU r) → Bool}
    (hU : AgreesWithUDISJ (udisjU r) F) :
    (∀ ab ∈ udisjD0 r, F (setToAssign ab.1) (setToAssign ab.2) = true) ∧
    (∀ ab ∈ udisjD1 r, F (setToAssign ab.1) (setToAssign ab.2) = false) := by
  have hinter_eq : ∀ A B : Finset (Fin (udisjU r)),
      (Finset.univ.filter fun i : Fin (udisjU r) =>
        setToAssign A i = true ∧ setToAssign B i = true) = A ∩ B := by
    intro A B; ext i; simp [setToAssign]
  constructor
  · intro ab hab
    have hdisj : Disjoint ab.1 ab.2 := (Finset.mem_filter.mp hab).2
    refine (hU (setToAssign ab.1) (setToAssign ab.2)).1 ?_
    rw [hinter_eq, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
  · intro ab hab
    have hcard1 : (ab.1 ∩ ab.2).card = 1 := (Finset.mem_filter.mp hab).2
    refine (hU (setToAssign ab.1) (setToAssign ab.2)).2 ?_
    rwa [hinter_eq]

/-- **Unconditional `N¹` Lower Bound on `UDISJ_{192r - 1}` (`udisj_n1_lb`):**
For every `r ≥ 1` and every total extension `F` agreeing with `UDISJ_{192r - 1}`,
`HasN1Cost F c → r ≤ c + 4`. -/
theorem udisj_n1_lb {r c : ℕ} (hr : 1 ≤ r)
    {F : Assignment (udisjU r) → Assignment (udisjU r) → Bool}
    (hU : AgreesWithUDISJ (udisjU r) F) (hn1 : HasN1Cost F c) :
    r ≤ c + 4 := by
  classical
  obtain ⟨cov, hcov_sz⟩ := hn1
  let C := Nat.choose (2 * udisjK r - 1) (udisjK r)
  let TW := (udisjTSet r).card * C ^ 2
  obtain ⟨hD0_tot, _, hTW_pos⟩ := udisj_totals hr
  obtain ⟨hF0, hF1⟩ := udisj_eval_on_D0_D1 hU
  have hcov_card : (udisjD0 r).card ≤ ∑ i : Fin cov.rects.length,
      ((udisjD0 r).filter fun ab =>
        (cov.rects[i.val]'i.isLt).mem (setToAssign ab.1) (setToAssign ab.2) = true).card := by
    have hsub : udisjD0 r ⊆ Finset.univ.biUnion fun i : Fin cov.rects.length =>
        (udisjD0 r).filter fun ab =>
          (cov.rects[i.val]'i.isLt).mem (setToAssign ab.1) (setToAssign ab.2) = true := by
      intro ab hab
      obtain ⟨rect, hrect, hmem⟩ := cov.covers (setToAssign ab.1) (setToAssign ab.2) (hF0 ab hab)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrect
      exact Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hab, hmem⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hrect_zero : ∀ i : Fin cov.rects.length,
      ((udisjD1 r).filter fun ab =>
        (cov.rects[i.val]'i.isLt).mem (setToAssign ab.1) (setToAssign ab.2) = true).card = 0 := by
    intro i
    refine Finset.card_eq_zero.mpr ?_
    ext ab
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hab hmem
    have ht := cov.mono _ (List.getElem_mem i.isLt) _ _ hmem
    rw [hF1 ab hab] at ht; cases ht
  have hpow_le : 2 ^ r * TW ≤ 2 ^ (c + 4) * TW := by
    calc 2 ^ r * TW
        = 2 ^ r * ((udisjK r * C) * (udisjD0 r).card) := by rw [hD0_tot]
      _ ≤ 2 ^ r * ((udisjK r * C) * ∑ i : Fin cov.rects.length,
            ((udisjD0 r).filter fun ab =>
              (cov.rects[i.val]'i.isLt).mem (setToAssign ab.1) (setToAssign ab.2) = true).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcov_card)
      _ = ∑ i : Fin cov.rects.length, 2 ^ r * ((udisjK r * C) *
            ((udisjD0 r).filter fun ab =>
              (cov.rects[i.val]'i.isLt).mem (setToAssign ab.1) (setToAssign ab.2) = true).card) := by
            rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ _i : Fin cov.rects.length, 16 * TW := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hcor := udisj_rect_corruption hr (cov.rects[i.val]'i.isLt)
            rw [hrect_zero i] at hcor
            simpa [TW] using hcor
      _ = cov.size * (16 * TW) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl
      _ ≤ 2 ^ c * (16 * TW) := Nat.mul_le_mul_right _ hcov_sz
      _ = 2 ^ (c + 4) * TW := by rw [Nat.pow_add]; ring
  have h2le : 2 ^ r ≤ 2 ^ (c + 4) := Nat.le_of_mul_le_mul_right hpow_le hTW_pos
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2le

/-- **Unconditional `P^{cc}` Lower Bound on `UDISJ_{192r - 1}` (`udisj_cc_lb`):**
`HasCCCost F c → r ≤ c + 4`. -/
theorem udisj_cc_lb {r c : ℕ} (hr : 1 ≤ r)
    {F : Assignment (udisjU r) → Assignment (udisjU r) → Bool}
    (hU : AgreesWithUDISJ (udisjU r) F) (hcc : HasCCCost F c) :
    r ≤ c + 4 :=
  udisj_n1_lb hr hU (hasU1_to_hasN1 (hasCC_to_hasU1 hcc))

/-- **Unconditional `BPP^{cc}` Lower Bound on `UDISJ_{192r - 1}` (`udisj_bpp_lb`):**
Directly amplifies `HasBPPCost F c` by `120` independent repetitions (`s = 10`, error `≤ 1 / 1024`)
and applies Razborov's corruption bound, proving `r ≤ 120 * c + 6`. -/
theorem udisj_bpp_lb {r c : ℕ} (hr : 1 ≤ r)
    {F : Assignment (udisjU r) → Assignment (udisjU r) → Bool}
    (hU : AgreesWithUDISJ (udisjU r) F) (hbpp : HasBPPCost F c) :
    r ≤ 120 * c + 6 := by
  classical
  obtain ⟨π, hcost, herr⟩ := hbpp
  let C := Nat.choose (2 * udisjK r - 1) (udisjK r)
  let TW := (udisjTSet r).card * C ^ 2
  obtain ⟨hD0_tot, hD1_tot, hTW_pos⟩ := udisj_totals hr
  obtain ⟨hF0, hF1⟩ := udisj_eval_on_D0_D1 hU
  -- Amplify error from `1 / 3` to `1 / 1024` using `120 = 12 * 10` independent trials.
  let R' := π.R ^ 120
  have hR'pos : 0 < R' := Nat.pow_pos π.hR
  let eR := finPowEquiv π.R 120
  let prot' : Fin R' → DetCommProtocol (Assignment (udisjU r)) (Assignment (udisjU r)) Bool :=
    fun rIdx => majorityProtocol 60 fun j => π.prot (eR rIdx j)
  have hcost' : ∀ rIdx : Fin R', (prot' rIdx).ccCost ≤ 120 * c := fun rIdx =>
    majorityProtocol_ccCost_le 60 _ fun j => (π.cost_le (eR rIdx j)).trans hcost
  have herr_true : ∀ x y, F x y = true →
      1024 * countFin (fun rIdx => !(prot' rIdx).eval x y) ≤ R' := by
    intro x y ht
    let bad : Fin π.R → Bool := fun r0 => (π.prot r0).eval x y != F x y
    have hbad3 : 3 * countFin bad ≤ π.R := herr x y
    have hamp := majority_amp_two_pow bad hbad3 10
    have hle : countFin (fun rIdx => !(prot' rIdx).eval x y) ≤
        (Finset.univ.filter fun tup : Fin 120 → Fin π.R =>
          60 ≤ (Finset.univ.filter fun j : Fin 120 => bad (tup j) = true).card).card := by
      dsimp only [countFin]
      rw [← Finset.card_image_of_injective _ eR.injective]
      refine Finset.card_le_card fun tup htup => ?_
      obtain ⟨rIdx, hrIdx, rfl⟩ := Finset.mem_image.mp htup
      have hfalse := (Finset.mem_filter.mp hrIdx).2
      dsimp only [prot'] at hfalse
      rw [majorityProtocol_eval] at hfalse
      have hlt : ¬ (60 ≤ (Finset.univ.filter fun j : Fin 120 =>
          (π.prot (eR rIdx j)).eval x y = true).card) := by
        intro hge; simp [hge] at hfalse
      have htot := countFin_add_countFin_not (fun j : Fin 120 => (π.prot (eR rIdx j)).eval x y)
      dsimp only [countFin] at htot
      have heq_bad : (Finset.univ.filter fun j : Fin 120 => bad (eR rIdx j) = true) =
          (Finset.univ.filter fun j : Fin 120 => (!(π.prot (eR rIdx j)).eval x y) = true) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, ht]
        cases (π.prot (eR rIdx j)).eval x y <;> simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq_bad]
      omega
    exact (Nat.mul_le_mul_left 1024 hle).trans hamp
  have herr_false : ∀ x y, F x y = false →
      1024 * countFin (fun rIdx => (prot' rIdx).eval x y) ≤ R' := by
    intro x y hf
    let bad : Fin π.R → Bool := fun r0 => (π.prot r0).eval x y != F x y
    have hbad3 : 3 * countFin bad ≤ π.R := herr x y
    have hamp := majority_amp_two_pow bad hbad3 10
    have hle : countFin (fun rIdx => (prot' rIdx).eval x y) ≤
        (Finset.univ.filter fun tup : Fin 120 → Fin π.R =>
          60 ≤ (Finset.univ.filter fun j : Fin 120 => bad (tup j) = true).card).card := by
      dsimp only [countFin]
      rw [← Finset.card_image_of_injective _ eR.injective]
      refine Finset.card_le_card fun tup htup => ?_
      obtain ⟨rIdx, hrIdx, rfl⟩ := Finset.mem_image.mp htup
      have htrue := (Finset.mem_filter.mp hrIdx).2
      dsimp only [prot'] at htrue
      rw [majorityProtocol_eval] at htrue
      have hge := decide_eq_true_eq.mp htrue
      have heq_bad : (Finset.univ.filter fun j : Fin 120 => bad (eR rIdx j) = true) =
          (Finset.univ.filter fun j : Fin 120 => (π.prot (eR rIdx j)).eval x y = true) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, hf]
        cases (π.prot (eR rIdx j)).eval x y <;> simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq_bad]
      exact hge
    exact (Nat.mul_le_mul_left 1024 hle).trans hamp
  let acc0 : Fin R' → ℕ := fun rIdx =>
    ((udisjD0 r).filter fun ab => (prot' rIdx).eval (setToAssign ab.1) (setToAssign ab.2) = true).card
  let acc1 : Fin R' → ℕ := fun rIdx =>
    ((udisjD1 r).filter fun ab => (prot' rIdx).eval (setToAssign ab.1) (setToAssign ab.2) = true).card
  let W0 : Fin R' → ℕ := fun rIdx => (udisjK r * C) * acc0 rIdx
  let W1 : Fin R' → ℕ := fun rIdx => (2 * C) * acc1 rIdx
  have hsum0 : 1023 * R' * TW ≤ 1024 * ∑ rIdx : Fin R', W0 rIdx := by
    have hacc0 : 1023 * R' * (udisjD0 r).card ≤ 1024 * ∑ rIdx : Fin R', acc0 rIdx := by
      have hswap : ∑ rIdx : Fin R', acc0 rIdx =
          ∑ ab ∈ udisjD0 r, countFin (fun rIdx =>
            (prot' rIdx).eval (setToAssign ab.1) (setToAssign ab.2)) := by
        simp only [acc0, countFin, Finset.card_filter]; rw [Finset.sum_comm]
      rw [hswap, Finset.mul_sum]
      calc 1023 * R' * (udisjD0 r).card
          = ∑ _ab ∈ udisjD0 r, 1023 * R' := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ ab ∈ udisjD0 r, 1024 * countFin (fun rIdx =>
              (prot' rIdx).eval (setToAssign ab.1) (setToAssign ab.2)) := by
            refine Finset.sum_le_sum fun ab hab => ?_
            have h1 := herr_true _ _ (hF0 ab hab)
            have hcomp := countFin_add_countFin_not (fun rIdx : Fin R' =>
              (prot' rIdx).eval (setToAssign ab.1) (setToAssign ab.2))
            omega
    calc 1023 * R' * TW
        = 1023 * R' * ((udisjK r * C) * (udisjD0 r).card) := by rw [hD0_tot]
      _ = (udisjK r * C) * (1023 * R' * (udisjD0 r).card) := by ring
      _ ≤ (udisjK r * C) * (1024 * ∑ rIdx : Fin R', acc0 rIdx) := Nat.mul_le_mul_left _ hacc0
      _ = 1024 * ∑ rIdx : Fin R', W0 rIdx := by dsimp only [W0]; rw [← Finset.mul_sum]; ring
  have hsum1 : 1024 * ∑ rIdx : Fin R', W1 rIdx ≤ R' * TW := by
    have hacc1 : 1024 * ∑ rIdx : Fin R', acc1 rIdx ≤ R' * (udisjD1 r).card := by
      have hswap : ∑ rIdx : Fin R', acc1 rIdx =
          ∑ ab ∈ udisjD1 r, countFin (fun rIdx =>
            (prot' rIdx).eval (setToAssign ab.1) (setToAssign ab.2)) := by
        simp only [acc1, countFin, Finset.card_filter]; rw [Finset.sum_comm]
      rw [hswap, Finset.mul_sum]
      calc ∑ ab ∈ udisjD1 r, 1024 * countFin (fun rIdx =>
            (prot' rIdx).eval (setToAssign ab.1) (setToAssign ab.2))
          ≤ ∑ _ab ∈ udisjD1 r, R' := Finset.sum_le_sum fun ab hab => herr_false _ _ (hF1 ab hab)
        _ = R' * (udisjD1 r).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hD1' : (2 * C) * (udisjD1 r).card = TW := hD1_tot
    dsimp only [W1]; rw [← Finset.mul_sum, ← hD1']
    calc 1024 * ((2 * C) * ∑ rIdx : Fin R', acc1 rIdx)
        = (2 * C) * (1024 * ∑ rIdx : Fin R', acc1 rIdx) := by ring
      _ ≤ (2 * C) * (R' * (udisjD1 r).card) := Nat.mul_le_mul_left _ hacc1
      _ = R' * ((2 * C) * (udisjD1 r).card) := by ring
  have hdiff : R' * TW + 4 * (128 * ∑ rIdx : Fin R', W1 rIdx) ≤ 4 * ∑ rIdx : Fin R', W0 rIdx := by
    have hmul : 256 * (R' * TW + 4 * (128 * ∑ rIdx : Fin R', W1 rIdx)) ≤
        256 * (4 * ∑ rIdx : Fin R', W0 rIdx) := by
      have h1 : 256 * (4 * (128 * ∑ rIdx : Fin R', W1 rIdx)) =
          128 * (1024 * ∑ rIdx : Fin R', W1 rIdx) := by ring
      have h2 : 256 * (4 * ∑ rIdx : Fin R', W0 rIdx) = 1024 * ∑ rIdx : Fin R', W0 rIdx := by ring
      have h3 : 128 * (1024 * ∑ rIdx : Fin R', W1 rIdx) ≤ 128 * (R' * TW) :=
        Nat.mul_le_mul_left 128 hsum1
      have h4 : 256 * (R' * TW) + 128 * (R' * TW) ≤ 1023 * R' * TW := by
        have : 256 * (R' * TW) + 128 * (R' * TW) = 384 * (R' * TW) := by ring
        have : 1023 * R' * TW = 1023 * (R' * TW) := by ring
        omega
      rw [Nat.mul_add, h1, h2]
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 256)
  have hex_r : ∃ rIdx : Fin R', TW + 4 * (128 * W1 rIdx) ≤ 4 * W0 rIdx := by
    by_contra hno
    push Not at hno
    have hne : (Finset.univ : Finset (Fin R')).Nonempty := ⟨⟨0, hR'pos⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun rIdx _ => hno rIdx
    have hlhs : ∑ rIdx : Fin R', 4 * W0 rIdx = 4 * ∑ rIdx : Fin R', W0 rIdx :=
      (Finset.mul_sum _ _ _).symm
    have hrhs : ∑ rIdx : Fin R', (TW + 4 * (128 * W1 rIdx)) =
        R' * TW + 4 * (128 * ∑ rIdx : Fin R', W1 rIdx) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlhs, hrhs] at hlt; omega
  obtain ⟨rStar, hrStar⟩ := hex_r
  let πStar := prot' rStar
  obtain ⟨P, hP_sz⟩ := detComm_to_unambigRectPartition true (f := πStar.eval)
    ⟨πStar, hcost' rStar, fun _ _ => rfl⟩
  have hpart_count : ∀ S : Finset (Finset (Fin (udisjU r)) × Finset (Fin (udisjU r))),
      (S.filter fun ab => πStar.eval (setToAssign ab.1) (setToAssign ab.2) = true).card =
      ∑ i : Fin P.rects.length,
        (S.filter fun ab =>
          (P.rects[i.val]'i.isLt).mem (setToAssign ab.1) (setToAssign ab.2) = true).card := by
    intro S
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.rects.length))
        (fun i : Fin P.rects.length =>
          S.filter fun ab =>
            (P.rects[i.val]'i.isLt).mem (setToAssign ab.1) (setToAssign ab.2) = true) :=
      fun i _ j _ hne => Finset.disjoint_filter.mpr fun ab _ h1 h2 => by
        have hf := P.disjoint i.val j.val i.isLt j.isLt (fun h => hne (Fin.ext h))
          (setToAssign ab.1) (setToAssign ab.2) h1
        rw [h2] at hf; cases hf
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext ab
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨habS, hπ⟩
      obtain ⟨rect, hrect, hmem⟩ := P.covers (setToAssign ab.1) (setToAssign ab.2) hπ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrect
      exact ⟨⟨i, hi⟩, habS, hmem⟩
    · rintro ⟨i, habS, hmem⟩
      exact ⟨habS, P.mono _ (List.getElem_mem i.isLt) _ _ hmem⟩
  have hcor_sum : 2 ^ r * W0 rStar ≤ 128 * 2 ^ r * W1 rStar + 16 * P.size * TW := by
    dsimp only [W0, W1, acc0, acc1, MonoRectCover.size]
    rw [hpart_count (udisjD0 r), hpart_count (udisjD1 r), Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    calc ∑ i : Fin P.rects.length, 2 ^ r * ((udisjK r * C) *
            ((udisjD0 r).filter fun ab =>
              (P.rects[i.val]'i.isLt).mem (setToAssign ab.1) (setToAssign ab.2) = true).card)
        ≤ ∑ i : Fin P.rects.length, (128 * 2 ^ r * ((2 * C) *
            ((udisjD1 r).filter fun ab =>
              (P.rects[i.val]'i.isLt).mem (setToAssign ab.1) (setToAssign ab.2) = true).card) +
            16 * TW) :=
            Finset.sum_le_sum fun i _ => udisj_rect_corruption hr (P.rects[i.val]'i.isLt)
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]; ring
  have hpow_le : 2 ^ r * TW ≤ 2 ^ (120 * c + 6) * TW := by
    have h4cor : 4 * (2 ^ r * W0 rStar) ≤ 4 * (128 * 2 ^ r * W1 rStar + 16 * P.size * TW) :=
      Nat.mul_le_mul_left 4 hcor_sum
    have h4star : 2 ^ r * (TW + 4 * (128 * W1 rStar)) ≤ 2 ^ r * (4 * W0 rStar) :=
      Nat.mul_le_mul_left (2 ^ r) hrStar
    have h64 : 2 ^ r * TW ≤ 64 * P.size * TW := by linarith
    calc 2 ^ r * TW ≤ 64 * P.size * TW := h64
      _ ≤ 64 * 2 ^ (120 * c) * TW :=
          Nat.mul_le_mul_right TW (Nat.mul_le_mul_left 64 hP_sz)
      _ = 2 ^ (120 * c + 6) * TW := by rw [Nat.pow_add]; ring
  have h2le : 2 ^ r ≤ 2 ^ (120 * c + 6) := Nat.le_of_mul_le_mul_right hpow_le hTW_pos
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2le

/-! ### Pullback Combinators and Repaired Polarized Corollary 4.9 -/

/-- Pull back a `DetCommProtocol` along input maps `φ : X' → X` and `ψ : Y' → Y`. -/
def pullbackProtocol {X X' Y Y' α : Type} (φ : X' → X) (ψ : Y' → Y) :
    DetCommProtocol X Y α → DetCommProtocol X' Y' α
  | .leaf out => .leaf out
  | .alice f l r => .alice (f ∘ φ) (pullbackProtocol φ ψ l) (pullbackProtocol φ ψ r)
  | .bob g l r => .bob (g ∘ ψ) (pullbackProtocol φ ψ l) (pullbackProtocol φ ψ r)

private theorem pullbackProtocol_eval {X X' Y Y' α : Type} (φ : X' → X) (ψ : Y' → Y)
    (π : DetCommProtocol X Y α) (x' : X') (y' : Y') :
    (pullbackProtocol φ ψ π).eval x' y' = π.eval (φ x') (ψ y') := by
  induction π with
  | leaf _ => rfl
  | alice f l r ihL ihR =>
    dsimp only [pullbackProtocol, DetCommProtocol.eval, Function.comp]
    rw [ihL, ihR]
  | bob g l r ihL ihR =>
    dsimp only [pullbackProtocol, DetCommProtocol.eval, Function.comp]
    rw [ihL, ihR]

private theorem pullbackProtocol_ccCost {X X' Y Y' α : Type} (φ : X' → X) (ψ : Y' → Y)
    (π : DetCommProtocol X Y α) : (pullbackProtocol φ ψ π).ccCost = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihL ihR => simp [pullbackProtocol, DetCommProtocol.ccCost, ihL, ihR]
  | bob _ _ _ ihL ihR => simp [pullbackProtocol, DetCommProtocol.ccCost, ihL, ihR]

/-- Pullback of `HasN1Cost` along product embeddings. -/
theorem hasN1Cost_pullback {X X' Y Y' : Type} {F : X → Y → Bool} {c : ℕ}
    (φ : X' → X) (ψ : Y' → Y) (h : HasN1Cost F c) :
    HasN1Cost (fun x' y' => F (φ x') (ψ y')) c := by
  obtain ⟨cov, hsz⟩ := h
  refine ⟨{
    rects := cov.rects.map fun R => ⟨R.A ∘ φ, R.B ∘ ψ⟩
    mono := fun r hr x' y' hmem => by
      rcases List.mem_map.mp hr with ⟨R, hR, rfl⟩
      exact cov.mono R hR (φ x') (ψ y') hmem
    covers := fun x' y' hf => by
      obtain ⟨R, hR, hmem⟩ := cov.covers (φ x') (ψ y') hf
      exact ⟨⟨R.A ∘ φ, R.B ∘ ψ⟩, List.mem_map.mpr ⟨R, hR, rfl⟩, hmem⟩
  }, by simpa [MonoRectCover.size] using hsz⟩

/-- Pullback of `HasCCCost` along product embeddings. -/
theorem hasCCCost_pullback {X X' Y Y' : Type} {F : X → Y → Bool} {c : ℕ}
    (φ : X' → X) (ψ : Y' → Y) (h : HasCCCost F c) :
    HasCCCost (fun x' y' => F (φ x') (ψ y')) c := by
  obtain ⟨π, hcost, hcomp⟩ := h
  exact ⟨pullbackProtocol φ ψ π, by rw [pullbackProtocol_ccCost]; exact hcost,
    fun x' y' => by rw [pullbackProtocol_eval, hcomp]⟩

/-- Pullback of `HasBPPCost` along product embeddings. -/
theorem hasBPPCost_pullback {X X' Y Y' : Type} {F : X → Y → Bool} {c : ℕ}
    (φ : X' → X) (ψ : Y' → Y) (h : HasBPPCost F c) :
    HasBPPCost (fun x' y' => F (φ x') (ψ y')) c := by
  obtain ⟨π, hcost, herr⟩ := h
  refine ⟨{
    R := π.R
    hR := π.hR
    prot := fun r => pullbackProtocol φ ψ (π.prot r)
    cost := π.cost
    cost_le := fun r => by rw [pullbackProtocol_ccCost]; exact π.cost_le r
  }, hcost, fun x' y' => ?_⟩
  have heq : countFin (fun r => (pullbackProtocol φ ψ (π.prot r)).eval x' y' != F (φ x') (ψ y')) =
      countFin (fun r => (π.prot r).eval (φ x') (ψ y') != F (φ x') (ψ y')) := by
    dsimp only [countFin]; congr 1; ext r; simp [pullbackProtocol_eval]
  rw [heq]; exact herr (φ x') (ψ y')

/-- **Repaired KLMY '21 Corollary 4.9 (`N¹`-polarized):**
`HasN1Cost (andLift f) c → MBS₁(f) ≤ 192 * c + 958`. -/
theorem klmy21_cor_4_9_mbs1_le_n1 {f : Assignment n → Bool} {c : ℕ}
    (hn1 : HasN1Cost (andLift f) c) : mbs1 f ≤ 192 * c + 958 := by
  by_contra hgt
  set r := (mbs1 f + 1) / 192
  have hr1 : 1 ≤ r := by omega
  have hle : udisjU r ≤ mbs1 f := by dsimp only [udisjU, r]; omega
  obtain ⟨x, y, hU⟩ := klmy21_claim_4_7_embed_udisj_true (by dsimp only [udisjU]; omega) hle
  have hrb := udisj_n1_lb hr1 hU (hasN1Cost_pullback x y hn1)
  omega

/-- **Repaired KLMY '21 Corollary 4.9 (`N⁰`-polarized):**
`HasN0Cost (andLift f) c → MBS₀(f) ≤ 192 * c + 958`. -/
theorem klmy21_cor_4_9_mbs0_le_n0 {f : Assignment n → Bool} {c : ℕ}
    (hn0 : HasN0Cost (andLift f) c) : mbs0 f ≤ 192 * c + 958 := by
  have hn1neg : HasN1Cost (negFn (andLift f)) c :=
    (hasN0Cost_iff_hasN1Cost_neg (andLift f) c).mp hn0
  by_contra hgt
  set r := (mbs0 f + 1) / 192
  have hr1 : 1 ≤ r := by omega
  have hle : udisjU r ≤ mbs0 f := by dsimp only [udisjU, r]; omega
  obtain ⟨x, y, hU⟩ := klmy21_claim_4_7_embed_udisj_false (by dsimp only [udisjU]; omega) hle
  have hrb := udisj_n1_lb hr1 hU (hasN1Cost_pullback x y hn1neg)
  omega

/-- **Repaired KLMY '21 Corollary 4.9 (`max(N¹, N⁰)`):**
`MBS(f) ≤ 192 * max c₁ c₀ + 958` whenever `HasN1Cost (andLift f) c₁` and `HasN0Cost (andLift f) c₀`. -/
theorem klmy21_cor_4_9_mbs_le_max_n1_n0 {f : Assignment n → Bool} {c₁ c₀ : ℕ}
    (h1 : HasN1Cost (andLift f) c₁) (h0 : HasN0Cost (andLift f) c₀) :
    mbs (fun x => bitVal ℝ (f x)) ≤ 192 * max c₁ c₀ + 958 := by
  rw [mbs_eq_max_mbs1_mbs0]
  have hm1 := klmy21_cor_4_9_mbs1_le_n1 h1
  have hm0 := klmy21_cor_4_9_mbs0_le_n0 h0
  omega

/-- **KLMY '21 Corollary 4.9 (`P^{cc}`):**
`HasCCCost (andLift f) c → MBS(f) ≤ 192 * c + 958`. -/
theorem klmy21_cor_4_9_mbs_le_pcc {f : Assignment n → Bool} {c : ℕ}
    (hcc : HasCCCost (andLift f) c) :
    mbs (fun x => bitVal ℝ (f x)) ≤ 192 * c + 958 := by
  have h1 : HasN1Cost (andLift f) c := hasU1_to_hasN1 (hasCC_to_hasU1 hcc)
  have h0 : HasN0Cost (andLift f) c := by
    rw [hasN0Cost_iff_hasN1Cost_neg]
    obtain ⟨π, hcost, hcomp⟩ := hcc
    exact hasU1_to_hasN1 (hasCC_to_hasU1 ⟨protMapOut (!·) π, by rw [protMapOut_ccCost]; exact hcost,
      fun x y => by rw [protMapOut_eval, hcomp]; rfl⟩)
  simpa using klmy21_cor_4_9_mbs_le_max_n1_n0 h1 h0

/-- **KLMY '21 Corollary 4.9 (`BPP^{cc}`):**
`HasBPPCost (andLift f) c → MBS(f) ≤ 23040 * c + 1342`. -/
theorem klmy21_cor_4_9_mbs_le_bppcc {f : Assignment n → Bool} {c : ℕ}
    (hbpp : HasBPPCost (andLift f) c) :
    mbs (fun x => bitVal ℝ (f x)) ≤ 23040 * c + 1342 := by
  rw [mbs_eq_max_mbs1_mbs0]
  refine max_le ?_ ?_
  · by_contra hgt
    set r := (mbs1 f + 1) / 192
    have hr1 : 1 ≤ r := by omega
    have hle : udisjU r ≤ mbs1 f := by dsimp only [udisjU, r]; omega
    obtain ⟨x, y, hU⟩ := klmy21_claim_4_7_embed_udisj_true (by dsimp only [udisjU]; omega) hle
    have hrb := udisj_bpp_lb hr1 hU (hasBPPCost_pullback x y hbpp)
    omega
  · by_contra hgt
    set r := (mbs0 f + 1) / 192
    have hr1 : 1 ≤ r := by omega
    have hle : udisjU r ≤ mbs0 f := by dsimp only [udisjU, r]; omega
    obtain ⟨x, y, hU⟩ := klmy21_claim_4_7_embed_udisj_false (by dsimp only [udisjU]; omega) hle
    have hrb := udisj_bpp_lb hr1 hU (hasBPPCost_pullback x y (hasBPP_neg hbpp))
    omega

/-- **Exact Counterexample to Unrepaired Corollary 4.9 for `NP^{cc}` (`N¹`):**
For every `n ≥ 1`, `orFn n` satisfies `MBS(OR_n) = n` while `N¹((OR_n)_∧) ≤ ⌈log₂ n⌉` (showing
that `NP^{cc}` cannot upper-bound `MBS(f)` without polarity restriction to `MBS₁`). -/
theorem klmy21_cor_4_9_np_counterexample {n : ℕ} (_hn : 1 ≤ n) :
    mbs (fun x => bitVal ℝ (orFn n x)) = n ∧
    HasN1Cost (andLift (orFn n)) (Nat.clog 2 n) := by
  refine ⟨(orFn_mbs_and_hsc n).1, ?_⟩
  let rects : List (BoolRect (Assignment n) (Assignment n)) :=
    (List.finRange n).map fun i => ⟨fun x => x i, fun y => y i⟩
  refine ⟨{
    rects := rects
    mono := fun R hR x y hmem => by
      rcases List.mem_map.mp hR with ⟨i, _, rfl⟩
      simp only [BoolRect.mem, Bool.and_eq_true] at hmem
      dsimp only [andLift, orFn]
      exact decide_eq_true ⟨i, by simp [assignAnd, hmem.1, hmem.2]⟩
    covers := fun x y hf => by
      dsimp only [andLift, orFn] at hf
      obtain ⟨i, hi⟩ := of_decide_eq_true hf
      simp only [assignAnd, Bool.and_eq_true] at hi
      exact ⟨⟨fun u => u i, fun v => v i⟩,
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
        by simp [BoolRect.mem, hi.1, hi.2]⟩
  }, ?_⟩
  dsimp only [MonoRectCover.size, rects]
  rw [List.length_map, List.length_finRange]
  exact Nat.le_pow_clog (by decide : 1 < 2) n

/-! ### Theorem 1.3 (Deterministic AND-Lifting) and Example 6.3 (`BPP^{cc}` vs. Sparsity) -/

/-- **KLMY '21 Theorem 1.3 (Deterministic Lifting Theorem for AND-Functions):**
For every Boolean function `f : {0, 1}^n → Bool`, if `HasCCCost (andLift f) C`, then `f` is
computed by:
1. a `0`-decision tree of depth at most `6 * (192 * C + 958) ^ 2 * C + 1`;
2. an AND-decision tree of depth at most
   `(6 * (192 * C + 958) ^ 2 * C + 1) * Nat.clog 2 (n + 1)` (`= O(C³ · log n)`). -/
theorem klmy21_theorem_1_3_deterministic_and_lifting {f : Assignment n → Bool} {C : ℕ}
    (hcc : HasCCCost (andLift f) C) :
    HasZeroDTDepth f (6 * (192 * C + 958) ^ 2 * C + 1) ∧
    HasANDDTDepth f ((6 * (192 * C + 958) ^ 2 * C + 1) * Nat.clog 2 (n + 1)) := by
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
  have hspar_le : spar fR ≤ 2 ^ C := by
    rw [← klmy21_claim_4_1_rank_eq_spar f]
    exact mehlhorn_schmidt_rank_le_two_pow_ccCost hcc
  have hmbs_le : mbs fR ≤ 192 * C + 958 := klmy21_cor_4_9_mbs_le_pcc hcc
  have hfmbs_le : fmbs fR ≤ 6 * ((192 * C + 958 : ℕ) : ℝ) ^ 2 := by
    have h1 := lemma_3_2_fmbs_le_six_mbs_sq fR
    have h2 : (mbs fR : ℝ) ≤ ((192 * C + 958 : ℕ) : ℝ) := by exact_mod_cast hmbs_le
    have hsq : (mbs fR : ℝ) ^ 2 ≤ ((192 * C + 958 : ℕ) : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (mbs fR)]
    linarith
  have hzd : HasZeroDTDepth f (6 * (192 * C + 958) ^ 2 * C + 1) := by
    by_cases hM0 : (nonconstMonos fR).card = 0
    · exact ((klmy21_lemma_4_6_zeroDT_le_fmbs_log f).1 hM0).mono (Nat.zero_le _)
    · have hM1 : 1 ≤ (nonconstMonos fR).card := by omega
      have hbase := (klmy21_lemma_4_6_zeroDT_le_fmbs_log f).2 hM1
      have hMle : (nonconstMonos fR).card ≤ 2 ^ C := (nonconstMonos_card_le_spar fR).trans hspar_le
      have hlog2 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
          _ = 1 := Real.log_exp 1
      have hlog_le : Real.log ((nonconstMonos fR).card : ℝ) ≤ (C : ℝ) := by
        have h1 : Real.log ((nonconstMonos fR).card : ℝ) ≤ Real.log (((2 ^ C : ℕ) : ℝ)) :=
          Real.log_le_log (by exact_mod_cast hM1) (by exact_mod_cast hMle)
        have h2 : Real.log (((2 ^ C : ℕ) : ℝ)) = (C : ℝ) * Real.log 2 := by
          push_cast; exact Real.log_pow 2 C
        have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
        nlinarith
      have hlog_nn : 0 ≤ Real.log ((nonconstMonos fR).card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hM1)
      have hprod : fmbs fR * Real.log ((nonconstMonos fR).card : ℝ) ≤
          ((6 * (192 * C + 958) ^ 2 * C : ℕ) : ℝ) := by
        have h1 : fmbs fR * Real.log ((nonconstMonos fR).card : ℝ) ≤
            6 * ((192 * C + 958 : ℕ) : ℝ) ^ 2 * (C : ℝ) :=
          mul_le_mul hfmbs_le hlog_le hlog_nn (by positivity)
        have h2 : 6 * ((192 * C + 958 : ℕ) : ℝ) ^ 2 * (C : ℝ) =
            ((6 * (192 * C + 958) ^ 2 * C : ℕ) : ℝ) := by push_cast; ring
        linarith
      exact hbase.mono (Nat.add_le_add_right (Nat.floor_le_of_le hprod) 1)
  exact ⟨hzd, klmy21_claim_4_4_anddt_le_zeroDT_mul_clog hzd⟩

/-- **Example 6.3 (`threshNMinus1 n`):** the threshold function `|x| ≥ n - 1` on `{0, 1}^n`. -/
def threshNMinus1 (n : ℕ) (x : Assignment n) : Bool :=
  decide (n - 1 ≤ (Finset.univ.filter fun i : Fin n => x i = true).card)

/-- Sequential conjunction of two deterministic Boolean communication protocols. -/
private def seqAndProt {X Y : Type} (p1 p2 : DetCommProtocol X Y Bool) : DetCommProtocol X Y Bool :=
  match p1 with
  | .leaf b => if b then p2 else .leaf false
  | .alice f l r => .alice f (seqAndProt l p2) (seqAndProt r p2)
  | .bob g l r => .bob g (seqAndProt l p2) (seqAndProt r p2)

private theorem seqAndProt_eval {X Y : Type} (p1 p2 : DetCommProtocol X Y Bool) (x : X) (y : Y) :
    (seqAndProt p1 p2).eval x y = (p1.eval x y && p2.eval x y) := by
  induction p1 with
  | leaf b => cases b <;> rfl
  | alice f l r ihL ihR =>
    dsimp only [seqAndProt, DetCommProtocol.eval]
    rw [ihL, ihR]
    cases f x <;> rfl
  | bob g l r ihL ihR =>
    dsimp only [seqAndProt, DetCommProtocol.eval]
    rw [ihL, ihR]
    cases g y <;> rfl

private theorem seqAndProt_ccCost {X Y : Type} (p1 p2 : DetCommProtocol X Y Bool) :
    (seqAndProt p1 p2).ccCost ≤ p1.ccCost + p2.ccCost := by
  induction p1 with
  | leaf b => cases b <;> simp [seqAndProt, DetCommProtocol.ccCost]
  | alice _ l r ihL ihR => simp only [seqAndProt, DetCommProtocol.ccCost] at ihL ihR ⊢; omega
  | bob _ l r ihL ihR => simp only [seqAndProt, DetCommProtocol.ccCost] at ihL ihR ⊢; omega

/-- Exact verification of **KLMY '21 Example 6.3** (with corrected `BPP^{cc}(f_∧)`):
For every `n ≥ 2`, `threshNMinus1 n` has exact multilinear sparsity `n + 1` yet admits a
public-coin randomized communication protocol for `andLift (threshNMinus1 n)` of constant cost `8`. -/
theorem klmy21_example_6_3_threshold_bpp_vs_spar {n : ℕ} (hn : 2 ≤ n) :
    spar (fun x => bitVal ℝ (threshNMinus1 n x)) = n + 1 ∧
    HasBPPCost (andLift (threshNMinus1 n)) 8 := by
  classical
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (threshNMinus1 n x)
  -- Part 1: Exact multilinear expansion `∑_j mono(univ.erase j) - (n - 1) * mono(univ)`.
  let Eimg : Finset (Finset (Fin n)) := Finset.univ.image fun j : Fin n => Finset.univ.erase j
  have hE_inj : Function.Injective (fun j : Fin n => Finset.univ.erase j) := by
    intro j₁ j₂ hEq
    dsimp only at hEq
    by_contra hne
    have hmem : j₁ ∈ Finset.univ.erase j₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
    rw [← hEq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have huniv_notE : (Finset.univ : Finset (Fin n)) ∉ Eimg := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have hc := congrArg Finset.card hj
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hc
    omega
  let c : Finset (Fin n) → ℝ := fun S =>
    if S = Finset.univ then -((n - 1 : ℕ) : ℝ) else if S ∈ Eimg then 1 else 0
  have hrep : ∀ x : Assignment n, fR x = ∑ S : Finset (Fin n), c S * mono ℝ S x := by
    intro x
    have hsplit : ∑ S : Finset (Fin n), c S * mono ℝ S x =
        -((n - 1 : ℕ) : ℝ) * mono ℝ Finset.univ x +
          ∑ j : Fin n, mono ℝ (Finset.univ.erase j) x := by
      have hsub : ∑ S : Finset (Fin n), c S * mono ℝ S x =
          ∑ S ∈ insert Finset.univ Eimg, c S * mono ℝ S x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
        simp only [Finset.mem_insert, not_or] at hnot
        dsimp only [c]; rw [ite_eq_right hnot.1, ite_eq_right hnot.2, zero_mul]
      rw [hsub, Finset.sum_insert huniv_notE, Finset.sum_image (fun _ _ _ _ h => hE_inj h)]
      have h1 : c Finset.univ * mono ℝ Finset.univ x =
          -((n - 1 : ℕ) : ℝ) * mono ℝ Finset.univ x := by simp [c]
      have h2 : ∑ j : Fin n, c (Finset.univ.erase j) * mono ℝ (Finset.univ.erase j) x =
          ∑ j : Fin n, mono ℝ (Finset.univ.erase j) x :=
        Finset.sum_congr rfl fun j _ => by
          have hne : Finset.univ.erase j ≠ Finset.univ := fun h => by
            have := Finset.mem_erase.mp (h.symm ▸ Finset.mem_univ j); exact this.1 rfl
          have hmem : Finset.univ.erase j ∈ Eimg :=
            Finset.mem_image_of_mem _ (Finset.mem_univ j)
          dsimp only [c]; rw [ite_eq_right hne, ite_eq_left hmem, one_mul]
      rw [h1, h2]
    rw [hsplit]
    let Z := Finset.univ.filter fun i : Fin n => x i = false
    have hZ_add : (Finset.univ.filter fun i : Fin n => x i = true).card + Z.card = n := by
      have hd : Disjoint (Finset.univ.filter fun i : Fin n => x i = true) Z :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; cases h2
      rw [← Finset.card_union_of_disjoint hd]
      have hu : (Finset.univ.filter fun i : Fin n => x i = true) ∪ Z = Finset.univ := by
        ext i; simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases x i <;> simp
      rw [hu, Finset.card_univ, Fintype.card_fin]
    by_cases hZ0 : Z.card = 0
    · have hall : ∀ i : Fin n, x i = true := fun i => by
        by_contra hnot
        have hmem : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hnot⟩
        have hpos : 0 < Z.card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have hmU : mono ℝ Finset.univ x = 1 := by
        rw [mono_eq_ite, ite_eq_left (fun i _ => hall i)]
      have hmE : ∀ j : Fin n, mono ℝ (Finset.univ.erase j) x = 1 := fun j => by
        rw [mono_eq_ite, ite_eq_left (fun i _ => hall i)]
      have hf : threshNMinus1 n x = true := decide_eq_true (by omega)
      simp only [fR, hf, bitVal_true, hmU, mul_one, hmE, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hcast]; ring
    · by_cases hZ1 : Z.card = 1
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hZ1
        have hj₀Z : j₀ ∈ Z := by rw [hj₀]; exact Finset.mem_singleton_self j₀
        have hj₀f : x j₀ = false := (Finset.mem_filter.mp hj₀Z).2
        have hother : ∀ i : Fin n, i ≠ j₀ → x i = true := fun i hne => by
          by_contra hnot
          have hmem : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hnot⟩
          rw [hj₀, Finset.mem_singleton] at hmem; exact hne hmem
        have hmU : mono ℝ Finset.univ x = 0 := by
          rw [mono_eq_ite, ite_eq_right]
          intro hall; have := hall j₀ (Finset.mem_univ j₀); rw [hj₀f] at this; cases this
        have hsumE : ∑ j : Fin n, mono ℝ (Finset.univ.erase j) x = 1 := by
          rw [Finset.sum_eq_single j₀]
          · rw [mono_eq_ite, ite_eq_left]
            intro i hi; exact hother i (Finset.mem_erase.mp hi).1
          · intro j _ hne
            rw [mono_eq_ite, ite_eq_right]
            intro hall
            have := hall j₀ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩)
            rw [hj₀f] at this; cases this
          · intro h; exact absurd (Finset.mem_univ j₀) h
        have hf : threshNMinus1 n x = true := decide_eq_true (by omega)
        simp [fR, hf, bitVal_true, hmU, hsumE]
      · have hZ2 : 2 ≤ Z.card := by omega
        obtain ⟨j₁, hj₁, j₂, hj₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < Z.card)
        have hj₁f : x j₁ = false := (Finset.mem_filter.mp hj₁).2
        have hj₂f : x j₂ = false := (Finset.mem_filter.mp hj₂).2
        have hmU : mono ℝ Finset.univ x = 0 := by
          rw [mono_eq_ite, ite_eq_right]
          intro hall; have := hall j₁ (Finset.mem_univ j₁); rw [hj₁f] at this; cases this
        have hmE : ∀ j : Fin n, mono ℝ (Finset.univ.erase j) x = 0 := fun j => by
          rw [mono_eq_ite, ite_eq_right]
          intro hall
          by_cases h1 : j = j₁
          · subst h1
            have := hall j₂ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ j₂⟩)
            rw [hj₂f] at this; cases this
          · have := hall j₁ (Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ j₁⟩)
            rw [hj₁f] at this; cases this
        have hf : threshNMinus1 n x = false := decide_eq_false (by omega)
        simp [fR, hf, bitVal_false, hmU, hmE]
  have hcoeff : mlCoeff fR = c := (mlCoeff_unique hrep).symm
  have hspar : spar fR = n + 1 := by
    have hsupp : mlSupport fR = insert Finset.univ Eimg := by
      ext S
      simp only [mem_mlSupport, hcoeff, Finset.mem_insert, c]
      by_cases hU : S = Finset.univ
      · rw [ite_eq_left hU]
        have hne0 : -((n - 1 : ℕ) : ℝ) ≠ 0 := by
          have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
          linarith
        simp [hU, hne0]
      · by_cases hE : S ∈ Eimg
        · rw [ite_eq_right hU, ite_eq_left hE]; simp [hE]
        · rw [ite_eq_right hU, ite_eq_right hE]; simp [hU, hE]
    rw [spar, hsupp, Finset.card_insert_of_notMem huniv_notE,
      Finset.card_image_of_injective _ hE_inj, Finset.card_univ, Fintype.card_fin]
  -- Part 2: `8`-bit public-coin randomized protocol for `andLift (threshNMinus1 n)`.
  let trialTest (S : Finset (Fin n)) (z : Assignment n) : Bool :=
    decide (∀ i ∈ S, z i = true) || decide (∀ i ∈ Sᶜ, z i = true)
  let trialProt (S : Finset (Fin n)) :
      DetCommProtocol (Assignment n) (Assignment n) Bool :=
    .alice (fun x => decide (∀ i ∈ S, x i = true))
      (.alice (fun x => decide (∀ i ∈ Sᶜ, x i = true))
        (.leaf false)
        (.bob (fun y => decide (∀ i ∈ Sᶜ, y i = true)) (.leaf false) (.leaf true)))
      (.bob (fun y => decide (∀ i ∈ S, y i = true))
        (.alice (fun x => decide (∀ i ∈ Sᶜ, x i = true))
          (.leaf false)
          (.bob (fun y => decide (∀ i ∈ Sᶜ, y i = true)) (.leaf false) (.leaf true)))
        (.leaf true))
  have htrial_cost : ∀ S : Finset (Fin n), (trialProt S).ccCost ≤ 4 := fun S => by
    simp [trialProt, DetCommProtocol.ccCost]
  have htrial_eval : ∀ S x y, (trialProt S).eval x y = trialTest S (assignAnd x y) := by
    intro S x y
    have hdec : ∀ T : Finset (Fin n),
        decide (∀ i ∈ T, assignAnd x y i = true) =
        (decide (∀ i ∈ T, x i = true) && decide (∀ i ∈ T, y i = true)) := fun T => by
      have hiff : (∀ i ∈ T, assignAnd x y i = true) ↔
          (∀ i ∈ T, x i = true) ∧ (∀ i ∈ T, y i = true) := by
        simp only [assignAnd, Bool.and_eq_true, forall_and]
      by_cases hxT : ∀ i ∈ T, x i = true <;> by_cases hyT : ∀ i ∈ T, y i = true
      · rw [decide_eq_true (hiff.mpr ⟨hxT, hyT⟩), decide_eq_true hxT, decide_eq_true hyT]; rfl
      · rw [decide_eq_false (fun h => hyT (hiff.mp h).2), decide_eq_true hxT,
          decide_eq_false hyT]; rfl
      · rw [decide_eq_false (fun h => hxT (hiff.mp h).1), decide_eq_false hxT]; rfl
      · rw [decide_eq_false (fun h => hxT (hiff.mp h).1), decide_eq_false hxT]; rfl
    dsimp only [trialProt, DetCommProtocol.eval, trialTest]
    rw [hdec S, hdec Sᶜ]
    have hbool : ∀ a b c d : Bool,
        (if a = true then
          (if b = true then true
           else if c = true then (if d = true then true else false) else false)
         else if c = true then (if d = true then true else false) else false) =
        ((a && b) || (c && d)) := by
      intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
    exact hbool _ _ _ _
  let eSet : Fin (2 ^ n) ≃ Finset (Fin n) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let R := 2 ^ n * 2 ^ n
  have hRpos : 0 < R := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  let splitR : Fin R ≃ Fin (2 ^ n) × Fin (2 ^ n) :=
    { toFun := fun idx =>
        (⟨idx.val / 2 ^ n, Nat.div_lt_of_lt_mul idx.isLt⟩,
         ⟨idx.val % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
      invFun := fun p => ⟨p.1.val * 2 ^ n + p.2.val, by
        have h1 : p.1.val + 1 ≤ 2 ^ n := p.1.isLt
        have h2 : p.2.val < 2 ^ n := p.2.isLt
        dsimp only [R]; nlinarith⟩
      left_inv := fun idx => Fin.ext (by
        dsimp only; rw [Nat.mul_comm (idx.val / 2 ^ n), Nat.div_add_mod])
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (Fin.ext (by
          dsimp only
          rw [Nat.mul_comm a.val, Nat.mul_add_div (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt b.isLt, add_zero]))
        (Fin.ext (by
          dsimp only
          rw [Nat.mul_comm a.val, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt])) }
  let prot : Fin R → DetCommProtocol (Assignment n) (Assignment n) Bool := fun idx =>
    let p := splitR idx
    seqAndProt (trialProt (eSet p.1)) (trialProt (eSet p.2))
  have hbpp : HasBPPCost (andLift (threshNMinus1 n)) 8 := by
    refine ⟨{
      R := R
      hR := hRpos
      prot := prot
      cost := 8
      cost_le := fun idx =>
        (seqAndProt_ccCost _ _).trans (by
          have h1 := htrial_cost (eSet (splitR idx).1)
          have h2 := htrial_cost (eSet (splitR idx).2)
          omega)
    }, le_rfl, fun x y => ?_⟩
    set z := assignAnd x y
    let Z := Finset.univ.filter fun i : Fin n => z i = false
    have hZ_add : (Finset.univ.filter fun i : Fin n => z i = true).card + Z.card = n := by
      have hd : Disjoint (Finset.univ.filter fun i : Fin n => z i = true) Z :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; cases h2
      rw [← Finset.card_union_of_disjoint hd]
      have hu : (Finset.univ.filter fun i : Fin n => z i = true) ∪ Z = Finset.univ := by
        ext i; simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases z i <;> simp
      rw [hu, Finset.card_univ, Fintype.card_fin]
    by_cases hgood : n - 1 ≤ (Finset.univ.filter fun i : Fin n => z i = true).card
    · have hf : andLift (threshNMinus1 n) x y = true := decide_eq_true hgood
      have htrial_all : ∀ S : Finset (Fin n), trialTest S z = true := by
        intro S
        dsimp only [trialTest]
        by_cases hS : ∀ i ∈ S, z i = true
        · rw [decide_eq_true hS]; rfl
        · push Not at hS
          obtain ⟨i₀, hi₀S, hi₀not⟩ := hS
          have hi₀Z : i₀ ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hi₀not⟩
          have hC : ∀ i ∈ Sᶜ, z i = true := by
            intro i hiC
            by_contra hnot
            have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hnot⟩
            have hne : i ≠ i₀ := fun h => (Finset.mem_compl.mp hiC) (h ▸ hi₀S)
            have h2 : 2 ≤ Z.card := by
              have hsub : ({i, i₀} : Finset (Fin n)) ⊆ Z := by
                intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
                · exact hiZ
                · rw [Finset.mem_singleton.mp ht']; exact hi₀Z
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair hne] at hc; exact hc
            omega
          rw [decide_eq_true hC, Bool.or_true]
      have h0 : countFin (fun idx : Fin R => (prot idx).eval x y != andLift (threshNMinus1 n) x y) = 0 := by
        dsimp only [countFin]
        refine Finset.card_eq_zero.mpr ?_
        ext idx
        simp [prot, seqAndProt_eval, htrial_eval, z, htrial_all, hf]
      dsimp only
      rw [h0]
      omega
    · have hf : andLift (threshNMinus1 n) x y = false := decide_eq_false hgood
      have hZ2 : 2 ≤ Z.card := by omega
      obtain ⟨i₀, hi₀, j₀, hj₀, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Z.card)
      have hi₀f : z i₀ = false := (Finset.mem_filter.mp hi₀).2
      have hj₀f : z j₀ = false := (Finset.mem_filter.mp hj₀).2
      -- Bound single-trial false positives by `2^n / 2` via the involution `S ↦ symmDiff S {i₀}`.
      let badS : Finset (Finset (Fin n)) := Finset.univ.filter fun S => trialTest S z = true
      have hbadS_le : 2 * badS.card ≤ 2 ^ n := by
        let flip : Finset (Fin n) → Finset (Fin n) := fun S =>
          if i₀ ∈ S then S.erase i₀ else insert i₀ S
        have hflip_invol : ∀ S, flip (flip S) = S := fun S => by
          dsimp only [flip]
          by_cases h : i₀ ∈ S
          · simp [h, Finset.insert_erase h]
          · simp [h, Finset.erase_insert h]
        have hflip_inj : Function.Injective flip := fun S₁ S₂ h => by
          have := congrArg flip h; rwa [hflip_invol, hflip_invol] at this
        have hdisj : Disjoint badS (badS.image flip) := by
          rw [Finset.disjoint_left]
          intro S hS hImg
          rcases Finset.mem_image.mp hImg with ⟨T, hT, rfl⟩
          have hTgood : trialTest T z = true := (Finset.mem_filter.mp hT).2
          have hFgood : trialTest (flip T) z = true := (Finset.mem_filter.mp hS).2
          have hsame : ∀ U : Finset (Fin n), trialTest U z = true → (i₀ ∈ U ↔ j₀ ∈ U) := by
            intro U hU
            dsimp only [trialTest] at hU
            rcases Bool.or_eq_true_iff.mp hU with h1 | h2
            · have hall := of_decide_eq_true h1
              have hi : i₀ ∉ U := fun h => by have := hall i₀ h; rw [hi₀f] at this; cases this
              have hj : j₀ ∉ U := fun h => by have := hall j₀ h; rw [hj₀f] at this; cases this
              simp [hi, hj]
            · have hall := of_decide_eq_true h2
              have hi : i₀ ∈ U := by
                by_contra h; have := hall i₀ (Finset.mem_compl.mpr h); rw [hi₀f] at this; cases this
              have hj : j₀ ∈ U := by
                by_contra h; have := hall j₀ (Finset.mem_compl.mpr h); rw [hj₀f] at this; cases this
              simp [hi, hj]
          have h1 := hsame T hTgood
          have h2 := hsame (flip T) hFgood
          have hj_flip : j₀ ∈ flip T ↔ j₀ ∈ T := by
            dsimp only [flip]
            by_cases hi : i₀ ∈ T
            · simp [hi, hne.symm]
            · simp [hi, hne.symm]
          have hi_flip : i₀ ∈ flip T ↔ i₀ ∉ T := by
            dsimp only [flip]
            by_cases hi : i₀ ∈ T
            · simp [hi]
            · simp [hi]
          tauto
        have hcard_le : (badS ∪ badS.image flip).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
          Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hflip_inj,
          Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hcard_le
        omega
      -- Two independent trials have `err ≤ badS.card^2`, so `4 * err ≤ R` (hence `3 * err ≤ R`).
      have herr_eq : countFin (fun idx : Fin R => (prot idx).eval x y != andLift (threshNMinus1 n) x y) =
          badS.card * badS.card := by
        dsimp only [countFin]
        rw [← Finset.card_product badS badS]
        refine Finset.card_bij (fun idx _ => (eSet (splitR idx).1, eSet (splitR idx).2)) ?_ ?_ ?_
        · intro idx hidx
          have htrue := (Finset.mem_filter.mp hidx).2
          simp only [prot, seqAndProt_eval, htrial_eval, z, hf, bne_iff_ne, ne_eq,
            Bool.not_eq_false, Bool.and_eq_true] at htrue
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue.1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue.2⟩⟩
        · intro idx₁ _ idx₂ _ hEq
          have h1 := eSet.injective (congrArg Prod.fst hEq)
          have h2 := eSet.injective (congrArg Prod.snd hEq)
          exact splitR.injective (Prod.ext h1 h2)
        · rintro ⟨S₁, S₂⟩ hS
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hS
          refine ⟨splitR.symm (eSet.symm S₁, eSet.symm S₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp only [prot, seqAndProt_eval, htrial_eval, z, hf, bne_iff_ne, ne_eq,
              Bool.not_eq_false, Bool.and_eq_true, Equiv.apply_symm_apply]
            exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
          · simp
      dsimp only
      rw [herr_eq]
      have h4 : 4 * (badS.card * badS.card) ≤ R := by
        calc 4 * (badS.card * badS.card)
            = (2 * badS.card) * (2 * badS.card) := by ring
          _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hbadS_le hbadS_le
          _ = R := rfl
      omega
  exact ⟨hspar, hbpp⟩

end LiftingAndUDISJ

end PNP.KLMY21ANDLogRankAndLiftingTheorem
