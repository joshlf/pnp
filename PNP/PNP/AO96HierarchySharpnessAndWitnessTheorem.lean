/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AO96GapLAndDeterminantEquivCore
import PNP.AO96PLBooleanClosureAndHierarchyCore
import PNP.Cook85NC1ReducibilityCore
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allender–Ogihara (1996): Master Theorems, Sharpness Boundaries, and Executable Witnesses

Packages the main results of Eric Allender & Mitsunori Ogihara, *Relationships among `PL`, `#L`,
and the Determinant*, *RAIRO - Theoretical Informatics and Applications* 30(1):1–21 (1996,
`doi:10.1051/ita/1996300100011`; conference version: *9th IEEE Structure in Complexity Theory
Conference (SCT '94)*, pp. 267–278, `doi:10.1109/sct.1994.315797`) together with structural
sharpness theorems and kernel-verified executable `decide` witnesses:

1. **Master Theorems (`Section 1`):**
   - `ao96_gapL_characterization_master`: unites `GapL = #L - #L = {SignedDAG pathSum}`, the
     acyclic `(I - A)` minor reduction `GapL ≤ det`, the Mahajan–Vinay clow-sequence identity
     `(clowDAG M).pathSum = M.det` and `det ∈ GapL`, and full ring/sum/product/magnitude closures
     of `GapL`.
   - `ao96_counting_logspace_hierarchy_and_PL_closure_master`: unites `NL ⊆ co-C=L`,
     `co-NL ⊆ C=L`, `C=L ∪ co-C=L ⊆ PL ⊆ NC²`, `GapL ⊆ NC²`, `C=L` closure under `∧`/`∨`, and
     full Boolean truth-table closure of `PL` under `¬`, `∧`, `∨`, and constant-arity `btt`.

2. **Structural Sharpness Boundaries (`Section 2`):**
   - `sharpL_nonneg_vs_det_neg_one`: proves no nonnegative `#L` `CountingDAG` can realize
     `det !![0, 1; 1, 0] = -1`, showing subtraction (`#L - #L`) is strictly necessary for `GapL`.
   - `newman_odd_shift_necessity`: proves that unshifted `a = 0` causes a strict false positive
     `andSignPoly m 0 b > 0` for every `1 ≤ b ≤ 2^m`, whereas the odd shift `a' = 2a - 1 = -1`
     enforces `andSignPoly m (-1) (2b - 1) < 0`.
   - `clow_involution_cancels_explicit_pair`: exhibits an explicit non-cycle-cover clow sequence
     on `Fin 2` paired with a distinct partner under `clowInvolution` whose signed weights cancel.

3. **Kernel-Checked Executable `decide` Witnesses (`Section 3`):**
   - `witnessMat3_clowDAG_eq_det`: concrete `3 × 3` integer matrix verifying
     `(clowDAG witnessMat3).pathSum = witnessMat3.det = 2`.
   - `witnessSignedDAG_minor_and_sinkLoop`: concrete 4-vertex signed DAG verifying both the
     `(I - A)` minor identity and the 4th power of `sinkLoopMatrix`.
   - `witness_andSignPoly_exhaustive_m2`: exhaustive `decide` verification of exact sign
     separation across all `64` nonzero pairs `(a, b) ∈ ([-4, 4] \ {0})²`, plus the explicit
     unshifted false positive at `(0, 1)`.
-/

namespace PNP.AO96HierarchySharpnessAndWitness

open scoped BigOperators
open Matrix
open PNP.AO96GapLAndDeterminantEquiv
open PNP.AO96PLBooleanClosureAndHierarchy
open PNP.Cook85NC1Reducibility

/-! ## Section 1: Flagship Master Theorems -/

/-- **Allender–Ogihara (1996) `GapL = {det}` & Algebraic Closure Master Theorem
(`ao96_gapL_characterization_master`):**
Unites:
1. Signed-DAG characterization of `GapL` (`inGapL_iff_signedDAGTemplate`),
2. `GapL ≤ det` via the acyclic `(I - A)` minor identity (`gapL_reduces_to_det`),
3. `det ∈ GapL` via the Mahajan–Vinay clow-sequence DAG (`clowDAG_pathSum_eq_det`, `det_in_gapL`),
4. Full closure of `GapL` under `#L` embedding, constants, addition, negation, subtraction,
   multiplication, fixed powers, and polynomial-bit magnitude bounds. -/
theorem ao96_gapL_characterization_master :
    (∀ {inLen : ℕ → ℕ} (f : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ),
      InGapL inLen f ↔
        ∃ T : (n : ℕ) → SignedDAGTemplate (inLen n),
          PolyBound inLen (fun n => (T n).numVerts) ∧
          ∀ n x, (T n).evalPathSum x = f n x) ∧
    (∀ G : SignedDAG, G.pathSum = (-1 : ℤ) ^ (G.numVerts - 1) * G.pathDetMatrix.det) ∧
    (∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ), (clowDAG M).pathSum = M.det) ∧
    (∀ {inLen dim W : ℕ → ℕ}, PolyBound inLen dim → PolyBound inLen W →
      (hlen : ∀ n, dim n * dim n * W n ≤ inLen n) →
      InGapL inLen (fun n x => (detMatrixFromBits (dim n) (W n) (hlen n) x).det)) ∧
    (∀ {inLen : ℕ → ℕ} {f g : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ},
      InGapL inLen f → InGapL inLen g →
      InGapL inLen (fun n x => f n x + g n x) ∧
      InGapL inLen (fun n x => f n x - g n x) ∧
      InGapL inLen (fun n x => f n x * g n x) ∧
      (∀ k : ℕ, InGapL inLen (fun n x => (f n x) ^ k)) ∧
      (∃ B : ℕ → ℕ, PolyBound inLen B ∧ ∀ n x, |f n x| < (2 : ℤ) ^ B n)) :=
  ⟨fun f => inGapL_iff_signedDAGTemplate _ f,
   fun G => gapL_reduces_to_det G,
   fun M => clowDAG_pathSum_eq_det M,
   fun hdim hW hlen => det_in_gapL hdim hW hlen,
   fun hf hg => ⟨gapL_add hf hg, gapL_sub hf hg, gapL_mul hf hg,
     fun k => gapL_pow hf k, gapL_abs_le_two_pow hf⟩⟩

/-- **Allender–Ogihara (1996) Counting Logspace Hierarchy & `PL` Boolean Closure Master Theorem
(`ao96_counting_logspace_hierarchy_and_PL_closure_master`):**
Unites:
1. `NL ⊆ co-C=L ⊆ PL` and `co-NL ⊆ C=L ⊆ PL`,
2. `C=L` closure under conjunction and disjunction,
3. Full `PL` closure under complementation, intersection, union, and arbitrary constant-arity
   Boolean truth tables (`ao96_PL_closed_under_const_btt`),
4. Parallel upper bounds `GapL ⊆ NC²` and `NL ⊆ C=L ∪ co-C=L ⊆ PL ⊆ NC²`. -/
theorem ao96_counting_logspace_hierarchy_and_PL_closure_master {inLen : ℕ → ℕ} :
    (∀ L, InNL inLen L → InCoCeqL inLen L) ∧
    (∀ L, InCoNL inLen L → InCeqL inLen L) ∧
    (∀ L, InCeqL inLen L → InPL inLen L) ∧
    (∀ L, InCoCeqL inLen L → InPL inLen L) ∧
    (∀ L₁ L₂, InCeqL inLen L₁ → InCeqL inLen L₂ → InCeqL inLen (fun n x => L₁ n x ∧ L₂ n x)) ∧
    (∀ L₁ L₂, InCeqL inLen L₁ → InCeqL inLen L₂ → InCeqL inLen (fun n x => L₁ n x ∨ L₂ n x)) ∧
    (∀ L, InPL inLen L → InPL inLen (fun n x => ¬ L n x)) ∧
    (∀ L₁ L₂, InPL inLen L₁ → InPL inLen L₂ → InPL inLen (fun n x => L₁ n x ∧ L₂ n x)) ∧
    (∀ L₁ L₂, InPL inLen L₁ → InPL inLen L₂ → InPL inLen (fun n x => L₁ n x ∨ L₂ n x)) ∧
    (∀ (k : ℕ) (B : (Fin k → Bool) → Bool)
      (L : Fin k → (n : ℕ) → (Fin (inLen n) → Bool) → Prop)
      [∀ i n x, Decidable (L i n x)],
      (∀ i, InPL inLen (L i)) →
      InPL inLen (fun n x => B (fun i => decide (L i n x)) = true)) ∧
    (∀ f, InGapL inLen f →
      ∃ W : ℕ → ℕ, PolyBound inLen W ∧ (∀ n, 2 ≤ W n) ∧
        (∀ n x, |f n x| < (2 : ℤ) ^ (W n - 1)) ∧
        InNC2 { inLen := inLen, outLen := W, eval := fun n x => intToBits (W n) (f n x) }) ∧
    (∀ (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) [∀ n x, Decidable (L n x)],
      InPL inLen L → InNC2 (langToBoolProblem L)) :=
  ⟨fun _ => inNL_subset_inCoCeqL,
   fun _ => inCoNL_subset_inCeqL,
   fun _ => inCeqL_subset_inPL,
   fun _ => inCoCeqL_subset_inPL,
   fun _ _ => inCeqL_and,
   fun _ _ => inCeqL_or,
   fun _ => inPL_compl,
   fun _ _ => inPL_and,
   fun _ _ => inPL_or,
   fun k B L _ hL => ao96_PL_closed_under_const_btt k B L hL,
   fun _ => ao96_gapL_in_NC2,
   fun _ _ => ao96_PL_subset_NC2⟩

/-! ## Section 2: Structural Sharpness Boundaries -/

/-- The `2 × 2` transposition matrix `[[0, 1], [1, 0]]` with determinant `-1`. -/
def swapMat2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; 1, 0]

/-- **`#L` Non-Negativity vs. Negative Determinant Sharpness (`sharpL_nonneg_vs_det_neg_one`):**
`swapMat2.det = -1 < 0`, so no nonnegative `CountingDAG` can realize `swapMat2.det` as its path
sum — demonstrating why `GapL = #L - #L` (signed differences) is strictly required to capture the
determinant. -/
theorem sharpL_nonneg_vs_det_neg_one :
    swapMat2.det = -1 ∧
    ∀ G : CountingDAG, (G.pathSum : ℤ) ≠ swapMat2.det := by
  have hdet : swapMat2.det = -1 := by decide
  refine ⟨hdet, fun G heq => ?_⟩
  have hnn : (0 : ℤ) ≤ (G.pathSum : ℤ) := Nat.cast_nonneg _
  omega

/-- **Necessity of the Odd Shift `2f - 1` in Newman Conjunction (`newman_odd_shift_necessity`):**
Without the odd shift, `a = 0` collapses `Q_m(0) - Q_m(-0) = 0`, causing a strict false positive
`andSignPoly m 0 b > 0` for every `1 ≤ b ≤ 2^m` (even though `¬ (0 < 0 ∧ 0 < b)`). Applying the
odd shift `a' = 2 * 0 - 1 = -1` and `b' = 2 * b - 1` restores exact negative separation
`andSignPoly m (-1) (2 * b - 1) < 0` for every `1 ≤ b` with `2 * b - 1 ≤ 2^m`. -/
theorem newman_odd_shift_necessity (m : ℕ) {b : ℤ} (hb1 : 1 ≤ b) (hbm : b ≤ (2 : ℤ) ^ m) :
    0 < andSignPoly m 0 b ∧
    (2 * b - 1 ≤ (2 : ℤ) ^ m → andSignPoly m (-1) (2 * b - 1) < 0) := by
  constructor
  · unfold andSignPoly
    have hQ0 : 0 < newmanQ m 0 := by
      unfold newmanQ newmanPoly
      refine pow_pos (Finset.prod_pos fun i _ => ?_) 3
      have : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
      linarith
    have hbb := newmanQ_pos_bounds m hb1 hbm
    have hsimp :
        2 * (newmanQ m 0 - newmanQ m (-0)) * (newmanQ m b + newmanQ m (-b)) +
        2 * (newmanQ m 0 + newmanQ m (-0)) * (newmanQ m b - newmanQ m (-b)) -
        (newmanQ m 0 + newmanQ m (-0)) * (newmanQ m b + newmanQ m (-b)) =
        2 * newmanQ m 0 * (2 * (newmanQ m b - newmanQ m (-b)) -
          (newmanQ m b + newmanQ m (-b))) := by
      rw [neg_zero]; ring
    rw [hsimp]
    have hpos_rhs : 0 < 2 * (newmanQ m b - newmanQ m (-b)) - (newmanQ m b + newmanQ m (-b)) := by
      linarith [hbb.1, hbb.2.1]
    exact mul_pos (by linarith) hpos_rhs
  · intro hb2
    have h2m : (1 : ℤ) ≤ (2 : ℤ) ^ m := by exact_mod_cast Nat.one_le_pow m 2 (by decide)
    have hiff := andSignPoly_pos_iff m (a := -1) (b := 2 * b - 1)
      (by omega) (by omega) (by rw [abs_neg, abs_one]; exact h2m)
      (by rw [abs_of_pos (by omega)]; exact hb2)
    have hnot : ¬ (0 < andSignPoly m (-1) (2 * b - 1)) := by
      intro hpos; have := hiff.mp hpos; omega
    have hne : andSignPoly m (-1) (2 * b - 1) ≠ 0 := by
      unfold andSignPoly
      set Da := newmanQ m (-1) - newmanQ m (-(-1))
      set Sa := newmanQ m (-1) + newmanQ m (-(-1))
      set Db := newmanQ m (2 * b - 1) - newmanQ m (-(2 * b - 1))
      set Sb := newmanQ m (2 * b - 1) + newmanQ m (-(2 * b - 1))
      have hba := newmanQ_neg_bounds m (x := -1) (by linarith) (le_refl (-1))
      have hbb := newmanQ_pos_bounds m (x := 2 * b - 1) (by omega) hb2
      have h182 : 182 * (2 * Da * Sb + 2 * Sa * Db - Sa * Sb) =
          26 * (14 * Da) * Sb + 28 * Sa * (13 * Db) - 182 * Sa * Sb := by ring
      have hlt : 182 * (2 * Da * Sb + 2 * Sa * Db - Sa * Sb) < 0 := by
        rw [h182]; nlinarith [hba.1, hba.2.1, hbb.1, hbb.2.2]
      linarith
    omega

/-- Explicit non-cycle-cover clow sequence on `Fin 2` consisting of two copies of the singleton
clow `(0)`? No: strictly increasing heads prevent two `(0)`s, so the minimal non-cycle-cover on
`Fin 2` is the single length-2 self-loop clow `[(0, [1])]`? That IS a cycle cover; the minimal
non-cycle-cover on `Fin 3` is `[(0, [1, 1])]` (visiting `1` twice, omitting `2`). -/
def nonCycleCover3 : ClowSeq 3 where
  clows := [⟨⟨0, by decide⟩, [⟨1, by decide⟩, ⟨1, by decide⟩], by decide⟩]
  hHeads := by decide
  hLen := by decide

/-- **Explicit Mahajan–Vinay Involution Cancellation (`clow_involution_cancels_explicit_pair`):**
On `Fin 3`, `nonCycleCover3` (the non-simple clow `0 → 1 → 1 → 0`) is paired with a distinct
non-cycle-cover `clowInvolution nonCycleCover3` (splitting off the loop `(1)` into two clows
`[(0, [1]), (1, [])]`) whose signed weights cancel identically for every `3 × 3` matrix `M`. -/
theorem clow_involution_cancels_explicit_pair (M : Matrix (Fin 3) (Fin 3) ℤ) :
    ¬ nonCycleCover3.IsCycleCover ∧
    clowInvolution nonCycleCover3 ≠ nonCycleCover3 ∧
    nonCycleCover3.signedWeight M + (clowInvolution nonCycleCover3).signedWeight M = 0 ∧
    clowInvolution (clowInvolution nonCycleCover3) = nonCycleCover3 := by
  have hnc : ¬ nonCycleCover3.IsCycleCover := by decide
  have hp := clowInvolution_props M nonCycleCover3 hnc
  exact ⟨hnc, hp.1, by rw [hp.2.2.1]; ring, hp.2.2.2⟩

/-! ## Section 3: Kernel-Checked Executable `decide` Witnesses -/

/-- Concrete `3 × 3` signed integer matrix `[[2, -1, 3], [0, 4, -2], [1, 5, -1]]` with
determinant `2`. -/
def witnessMat3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -1, 3; 0, 4, -2; 1, 5, -1]

/-- Executable `decide` verification of the Mahajan–Vinay clow-DAG identity on `witnessMat3`:
`(clowDAG witnessMat3).pathSum = 2 = witnessMat3.det` (evaluated on the 29-vertex clow DAG). -/
theorem witnessMat3_clowDAG_eq_det :
    (clowDAG witnessMat3).numVerts = 29 ∧
    (clowDAG witnessMat3).pathSum = 2 ∧
    witnessMat3.det = 2 ∧
    (clowDAG witnessMat3).pathSum = witnessMat3.det := by
  refine ⟨by decide, by decide, by decide, clowDAG_pathSum_eq_det witnessMat3⟩

/-- Concrete 4-vertex strictly forward `SignedDAG` with mixed `+1`/`-1` edge weights
(`0 → 1 (+1), 0 → 2 (-1), 1 → 2 (+1), 1 → 3 (+1), 2 → 3 (-1), 0 → 3 (+1)`). -/
def witnessSignedDAG : SignedDAG where
  numVerts := 4
  hPos := by decide
  weight := fun u v =>
    match u.val, v.val with
    | 0, 1 => 1
    | 0, 2 => -1
    | 0, 3 => 1
    | 1, 2 => 1
    | 1, 3 => 1
    | 2, 3 => -1
    | _, _ => 0
  hForward := by decide

/-- Executable `decide` verification of the `(I - A)` minor identity (`GapL ≤ det`) and the
`sinkLoopMatrix` 4th-power identity on `witnessSignedDAG` (whose signed path sum is `2`). -/
theorem witnessSignedDAG_minor_and_sinkLoop :
    witnessSignedDAG.pathSum = 2 ∧
    (-1 : ℤ) ^ (witnessSignedDAG.numVerts - 1) * witnessSignedDAG.pathDetMatrix.det = 2 ∧
    (sinkLoopMatrix witnessSignedDAG ^ 4) ⟨0, by decide⟩ ⟨3, by decide⟩ = 2 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [← gapL_reduces_to_det witnessSignedDAG]; decide
  · exact (sinkLoopMatrix_pow_pathSum witnessSignedDAG (le_refl 4)).trans (by decide)

/-- Exhaustive `decide` verification of `andSignPoly 2 a b > 0 ↔ a > 0 ∧ b > 0` across all
`64` nonzero integer pairs `(a, b) ∈ ([-4, 4] \ {0})²`, plus the unshifted zero false positive
at `(0, 1)` and odd-shifted correction at `(-1, 1)`. -/
theorem witness_andSignPoly_exhaustive_m2 :
    (∀ a ∈ ([-4, -3, -2, -1, 1, 2, 3, 4] : List ℤ),
      ∀ b ∈ ([-4, -3, -2, -1, 1, 2, 3, 4] : List ℤ),
        (0 < andSignPoly 2 a b ↔ 0 < a ∧ 0 < b)) ∧
    0 < andSignPoly 2 0 1 ∧
    andSignPoly 2 (-1) 1 < 0 := by
  decide

end PNP.AO96HierarchySharpnessAndWitness
