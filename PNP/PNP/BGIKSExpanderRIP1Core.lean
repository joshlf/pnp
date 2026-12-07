/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbalanced Expander `RIP-1`, Signed `ℓ₁`-NSP (`ε < 1/6`), & `0–1` `ℓ₂`-`RIP` `Ω(k²)` Obstruction

This module formalizes the combinatorial compressed-sensing core of Radu Berinde, Anna C. Gilbert,
Piotr Indyk, Howard Karloff, and Martin J. Strauss (*"Combining geometry and combinatorics: A
unified approach to sparse signal recovery"*, *46th Annual Allerton Conference on Communication,
Control, and Computing*, pp. 798–805, 2008, `doi:10.1109/ALLERTON.2008.4797639`), together with
the elementary `0–1` `ℓ₂`-`RIP` `Ω(k²)` impossibility barrier and comparisons to deterministic
coherence and additive-combinatorial `ℓ₂`-`RIP` matrices:

1. **Vector Norms, Bipartite Expanders, & `BGIKS '08` `RIP-1` (`Section 1` – `Section 2`):**
   - Defines `l1Norm`, `l2NormSq`, `l2Norm`, `IsKSparse`, `IsVertexExpander`, `expanderMatrix`,
     and `HasRIP1`.
   - Proves `bgiks08_expander_rip1`: every `(k, (1 - ε) * |D|)`-unbalanced bipartite vertex
     expander `Γ : L → D → R` (`0 ≤ ε`) induces a binary-incidence matrix `A_Γ` satisfying
     `(1 - 2 * ε) * d * ‖x‖₁ ≤ ‖A_Γ x‖₁ ≤ d * ‖x‖₁` for all `k`-sparse vectors `x : L → ℝ`.
2. **Signed `ℓ₁`-Nullspace Property (`NSP-1`) & Strict `ε < 1/6` Guard (`Section 3`):**
   - Proves `bgiks08_expander_signed_l1_nsp`: every `(2 * k, (1 - ε) * |D|)`-vertex expander with
     `0 < |D|`, `0 ≤ ε`, and **strictly `ε < 1 / 6`** satisfies `HasSignedL1NSP` of order `k` with
     constant `ρ = 2 * ε / (1 - 4 * ε) < 1`.
   - Deduces `bgiks08_l1_basis_pursuit_recovery`: `ℓ₁`-minimization recovers every signal up to
     `((2 * (1 - 2 * ε)) / (1 - 6 * ε)) * ‖x_{S^c}‖₁` (exact recovery for `k`-sparse signals).
   - Establishes the strict `ε < 1 / 6` boundary (`bgiks_rho_eq_one_at_one_sixth`,
     `counterexampleMat1Sixth_rip1`, `counterexampleMat1Sixth_nsp_fails_strict`): at `ε = 1 / 6`,
     `ρ = 1` and a concrete `6 × 7` matrix satisfying exact `(2, (1 - 2 * (1/6)) * 6)`-`RIP-1`
     violates strict `NSP-1` and `ℓ₁`-uniqueness.
3. **Explicit `𝔽₁₉` Quadratic Expander Witness (`Section 4`):**
   - Constructs `quadPolyGraph` over any finite field `F` (`(a₀, a₁, a₂) ↦ fun α => (α, P(α))`),
     proves vertex expansion `(q - (K - 1)) * |S| ≤ |Γ(S)|`, and specializes to `F = ZMod 19`
     (`N = 6859`, `m = 361`, `d = 19`, `k = 2`, `ε = 3 / 19 < 1 / 6`, `ρ = 6 / 7 < 1`).
4. **Elementary `0–1` `ℓ₂`-`RIP` `Ω(k²)` Obstruction, `n * d_min ≥ k * m` Guard, & Contrasts
   (`Section 5`):**
   - Proves `zeroOne_l2_rip_omega_k_sq`: every `0–1` matrix `B : Fin m → Fin n → ℝ` with
     `2 ≤ k ≤ n`, `0 ≤ δ < 1`, `HasRIP2 B k δ s` (`s > 0`), and **mandatory `n * dMin B ≥ k * m`**
     satisfies `(1 - δ) ^ 2 * (k - 1) ^ 2 ≤ 2 * δ * (1 + δ) * m`.
   - Proves `identity_escapes_zeroOne_l2_rip_guard`: square `I_k` achieves `(k, 0)`-`RIP-2` at
     `m = k` specifically because `n * dMin (I_k) = k < k ^ 2 = k * m`.
   - Proves the `Welch '74` coherence lower bound (`doi:10.1109/TIT.1974.1055219`), `DeVore '07`
     polynomial-matrix coherence & `(k, (k - 1) * r / p)`-`RIP-2` (`doi:10.1016/j.jco.2007.04.002`),
     and the `BDFKK '11` flat-to-signed-`RIP-2` upgrade (`doi:10.1215/00127094-1384809`), while
     keeping optimal explicit `m = O(k * polylog n)` `ℓ₂`-`RIP` explicitly open.

## Prior-Art Credit

This formalization complements without duplicating:
- `https://github.com/google-deepmind/formal-papers` (`UnbalancedExpander.lean`, `SparseRecovery/*`);
- `https://github.com/cslib-community/cslib-frontier` (`NullSpaceAndCoherence.lean`,
  `Expander/Bipartite.lean`, `SparkAndGelfandWidth.lean` `commit/d6b58461`, and `WelchBound.lean` /
  `WelchAndDeVoreCoherence.lean` `commit/274855f4`);
- `https://github.com/TauCetiProject/TauCeti` (`RestrictedIsometry.lean`);
- `https://github.com/facebookresearch/atlas-lean` (`SparseRecoveryRIP.lean`).
-/

set_option autoImplicit false

namespace PNP.BGIKSExpanderRIP1Core

open scoped BigOperators

/-! ## Section 1: Vector Norms, Sparsity, & Bipartite Expander Incidence Matrices -/

section NormsAndOperators

/-- Support finset `{ j | x j ≠ 0 }` of a vector `x : L → ℝ`. -/
noncomputable def supportSet {L : Type} [Fintype L] (x : L → ℝ) : Finset L := by
  classical
  exact Finset.univ.filter fun j => x j ≠ 0

/-- Predicate asserting `x : L → ℝ` has at most `k` nonzero entries (`|supp(x)| ≤ k`). -/
def IsKSparse {L : Type} [Fintype L] (x : L → ℝ) (k : Nat) : Prop :=
  (supportSet x).card ≤ k

/-- The `ℓ₁`-norm `∑ j, |x j|` of `x : L → ℝ`. -/
def l1Norm {L : Type} [Fintype L] (x : L → ℝ) : ℝ :=
  ∑ j : L, |x j|

/-- The squared `ℓ₂`-norm `∑ j, (x j) ^ 2` of `x : L → ℝ`. -/
def l2NormSq {L : Type} [Fintype L] (x : L → ℝ) : ℝ :=
  ∑ j : L, (x j) ^ 2

/-- The Euclidean `ℓ₂`-norm `√(∑ j, (x j) ^ 2)` of `x : L → ℝ`. -/
noncomputable def l2Norm {L : Type} [Fintype L] (x : L → ℝ) : ℝ :=
  Real.sqrt (l2NormSq x)

/-- Matrix-vector product `(A x)_i = ∑ j, A i j * x j`. -/
def matrixMulVec {L R : Type} [Fintype L] (A : R → L → ℝ) (x : L → ℝ) : R → ℝ :=
  fun i => ∑ j : L, A i j * x j

/-- Right-side neighborhood `Γ(S) = { Γ x d | x ∈ S, d ∈ D }` of a left subset `S : Finset L`. -/
def neighborSet {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (S : Finset L) : Finset R :=
  S.biUnion fun x => Finset.univ.image (Γ x)

/-- Rational bipartite `(K, A)`-vertex expansion: every `S ⊆ L` of size `≤ K` satisfies
`A * |S| ≤ |Γ(S)|`. -/
def IsVertexExpander {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (K : Nat) (A : ℚ) : Prop :=
  ∀ S : Finset L, S.card ≤ K → A * (S.card : ℚ) ≤ ((neighborSet Γ S).card : ℚ)

/-- Incidence matrix `A_Γ` of a left-`d`-regular bipartite graph `Γ : L → D → R`:
entry `(i, j)` counts `{ d : D | Γ j d = i }`. -/
def expanderMatrix {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) : R → L → ℝ :=
  fun i j => ((Finset.univ.filter fun d : D => Γ j d = i).card : ℝ)

/-- Direct edge-sum action `(A_Γ x)_i = ∑ j, ∑ d, if Γ j d = i then x j else 0`. -/
def expanderMulVec {L D R : Type} [Fintype L] [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (x : L → ℝ) : R → ℝ :=
  fun i => ∑ j : L, ∑ d : D, if Γ j d = i then x j else 0

/-- Membership characterization for `supportSet x`. -/
theorem mem_supportSet_iff {L : Type} [Fintype L] (x : L → ℝ) (j : L) :
    j ∈ supportSet x ↔ x j ≠ 0 := by
  classical
  simp [supportSet]

/-- Membership characterization for `neighborSet Γ S`. -/
theorem mem_neighborSet_iff {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (S : Finset L) (r : R) :
    r ∈ neighborSet Γ S ↔ ∃ x ∈ S, ∃ d : D, Γ x d = r := by
  unfold neighborSet
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]

/-- Monotonicity of `neighborSet Γ` under subset inclusion. -/
theorem neighborSet_mono {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) {A B : Finset L} (h : A ⊆ B) :
    neighborSet Γ A ⊆ neighborSet Γ B := by
  intro r hr
  rcases (mem_neighborSet_iff Γ A r).mp hr with ⟨x, hx, d, rfl⟩
  exact (mem_neighborSet_iff Γ B (Γ x d)).mpr ⟨x, h hx, d, rfl⟩

/-- Upper bound `|neighborSet Γ S| ≤ |S| * |D|`. -/
theorem card_neighborSet_le {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (S : Finset L) :
    (neighborSet Γ S).card ≤ S.card * Fintype.card D := by
  calc
    (neighborSet Γ S).card ≤ ∑ x ∈ S, (Finset.univ.image (Γ x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, Fintype.card D :=
      Finset.sum_le_sum fun x _ => le_trans Finset.card_image_le (by simp)
    _ = S.card * Fintype.card D := by simp

/-- Monotonicity of `IsVertexExpander` in the expansion factor. -/
theorem IsVertexExpander.mono_factor {L D R : Type} [Fintype D] [DecidableEq R]
    {Γ : L → D → R} {K : Nat} {A₁ A₂ : ℚ}
    (h : IsVertexExpander Γ K A₁) (hle : A₂ ≤ A₁) :
    IsVertexExpander Γ K A₂ :=
  fun S hS => le_trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) (h S hS)

/-- Monotonicity of `IsVertexExpander` in the subset-size threshold `K`. -/
theorem IsVertexExpander.mono_K {L D R : Type} [Fintype D] [DecidableEq R]
    {Γ : L → D → R} {K₁ K₂ : Nat} {A : ℚ}
    (h : IsVertexExpander Γ K₁ A) (hle : K₂ ≤ K₁) :
    IsVertexExpander Γ K₂ A :=
  fun S hS => h S (le_trans hS hle)

/-- Exact equality `matrixMulVec (expanderMatrix Γ) x = expanderMulVec Γ x`. -/
theorem expanderMulVec_eq_matrixMulVec {L D R : Type} [Fintype L] [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (x : L → ℝ) :
    expanderMulVec Γ x = matrixMulVec (expanderMatrix Γ) x := by
  funext i
  unfold expanderMulVec matrixMulVec expanderMatrix
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- Nonnegativity of `l1Norm x`. -/
theorem l1Norm_nonneg {L : Type} [Fintype L] (x : L → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `l1Norm x = 0` iff `x = 0`. -/
theorem l1Norm_eq_zero_iff {L : Type} [Fintype L] (x : L → ℝ) :
    l1Norm x = 0 ↔ x = 0 := by
  unfold l1Norm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (x j))]
  simp only [Finset.mem_univ, abs_eq_zero, forall_true_left]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

/-- Nonnegativity of `l2NormSq x`. -/
theorem l2NormSq_nonneg {L : Type} [Fintype L] (x : L → ℝ) : 0 ≤ l2NormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `l2NormSq x = 0` iff `x = 0`. -/
theorem l2NormSq_eq_zero_iff {L : Type} [Fintype L] (x : L → ℝ) :
    l2NormSq x = 0 ↔ x = 0 := by
  unfold l2NormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))]
  simp only [Finset.mem_univ, sq_eq_zero_iff, forall_true_left]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

/-- Nonnegativity of `l2Norm x`. -/
theorem l2Norm_nonneg {L : Type} [Fintype L] (x : L → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {L : Type} [Fintype L] (x y : L → ℝ) :
    l1Norm (fun j => x j + y j) ≤ l1Norm x + l1Norm y := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_add_le (x j) (y j)

/-- Linearity of `matrixMulVec A`. -/
theorem matrixMulVec_add {L R : Type} [Fintype L] (A : R → L → ℝ) (x y : L → ℝ) :
    matrixMulVec A (fun j => x j + y j) = fun i => matrixMulVec A x i + matrixMulVec A y i := by
  funext i
  unfold matrixMulVec
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `matrixMulVec A`. -/
theorem matrixMulVec_sub {L R : Type} [Fintype L] (A : R → L → ℝ) (x y : L → ℝ) :
    matrixMulVec A (fun j => x j - y j) = fun i => matrixMulVec A x i - matrixMulVec A y i := by
  funext i
  unfold matrixMulVec
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- Scalar linearity of `matrixMulVec A`. -/
theorem matrixMulVec_smul {L R : Type} [Fintype L] (A : R → L → ℝ) (c : ℝ) (x : L → ℝ) :
    matrixMulVec A (fun j => c * x j) = fun i => c * matrixMulVec A x i := by
  funext i
  unfold matrixMulVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Cauchy–Schwarz upper bound `l1Norm x ≤ √(|L|) * l2Norm x`. -/
theorem l1Norm_le_sqrt_card_mul_l2Norm {L : Type} [Fintype L] (x : L → ℝ) :
    l1Norm x ≤ Real.sqrt (Fintype.card L : ℝ) * l2Norm x := by
  have hsq : (l1Norm x) ^ 2 ≤ (Fintype.card L : ℝ) * l2NormSq x := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset L)
      (fun _ => (1 : ℝ)) (fun j => |x j|)
    simpa [l1Norm, l2NormSq, sq_abs] using hcs
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (l1Norm_nonneg x), Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt
  exact hsqrt

/-- `l2NormSq x ≤ (l1Norm x) ^ 2` since `∑ x_j^2 ≤ (∑ |x_j|)^2`. -/
theorem l2NormSq_le_l1Norm_sq {L : Type} [Fintype L] (x : L → ℝ) :
    l2NormSq x ≤ (l1Norm x) ^ 2 := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset L)) (f := fun j => |x j|)
    (fun j _ => abs_nonneg (x j))
  simpa [l2NormSq, l1Norm, sq_abs] using h

/-- Restrict `x : L → ℝ` to `S : Finset L`. -/
def restrictVec {L : Type} [DecidableEq L] (x : L → ℝ) (S : Finset L) : L → ℝ :=
  fun j => if j ∈ S then x j else 0

/-- `restrictVec x S` is supported inside `S`, hence `S.card`-sparse. -/
theorem restrictVec_isKSparse {L : Type} [Fintype L] [DecidableEq L]
    (x : L → ℝ) (S : Finset L) :
    IsKSparse (restrictVec x S) S.card := by
  unfold IsKSparse supportSet restrictVec
  refine Finset.card_le_card fun j hj => ?_
  classical
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  by_contra hnot
  simp [hnot] at hj

/-- `l1Norm` split along `S` and `Sᶜ`. -/
theorem l1Norm_eq_sum_add_compl {L : Type} [Fintype L] [DecidableEq L]
    (x : L → ℝ) (S : Finset L) :
    l1Norm x = (∑ j ∈ S, |x j|) + (∑ j ∈ Finset.univ \ S, |x j|) := by
  unfold l1Norm
  have hunion : S ∪ (Finset.univ \ S) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj]

/-- `l1Norm` of `restrictVec x S` equals `∑ j ∈ S, |x j|`. -/
theorem l1Norm_restrictVec {L : Type} [Fintype L] [DecidableEq L]
    (x : L → ℝ) (S : Finset L) :
    l1Norm (restrictVec x S) = ∑ j ∈ S, |x j| := by
  unfold l1Norm restrictVec
  have h1 : ∀ j : L, |if j ∈ S then x j else 0| = if j ∈ S then |x j| else 0 := fun j => by
    split_ifs <;> simp
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]

/-- `l1Norm` of `restrictVec x (Finset.univ \ S)` equals `∑ j ∈ Finset.univ \ S, |x j|`. -/
theorem l1Norm_compl_restrictVec {L : Type} [Fintype L] [DecidableEq L]
    (x : L → ℝ) (S : Finset L) :
    l1Norm (restrictVec x (Finset.univ \ S)) = ∑ j ∈ Finset.univ \ S, |x j| :=
  l1Norm_restrictVec x (Finset.univ \ S)

/-- Splitting `x = restrictVec x S + restrictVec x (univ \ S)`. -/
theorem restrictVec_add_compl {L : Type} [Fintype L] [DecidableEq L]
    (x : L → ℝ) (S : Finset L) (j : L) :
    restrictVec x S j + restrictVec x (Finset.univ \ S) j = x j := by
  unfold restrictVec
  by_cases hj : j ∈ S <;> simp [hj]

/-- Restriction of `expanderMatrix Γ` output to `neighborSet Γ (supportSet x)`. -/
theorem expanderMulVec_eq_zero_of_not_mem_neighborSet {L D R : Type}
    [Fintype L] [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (x : L → ℝ) {r : R} (hr : r ∉ neighborSet Γ (supportSet x)) :
    expanderMulVec Γ x r = 0 := by
  unfold expanderMulVec
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun d _ => ?_
  split_ifs with heq
  · by_cases hxj : x j = 0
    · exact hxj
    · exfalso
      apply hr
      exact (mem_neighborSet_iff Γ (supportSet x) r).mpr
        ⟨j, (mem_supportSet_iff x j).mpr hxj, d, heq⟩
  · rfl

/-- Upper bound `‖A_Γ x‖₁ ≤ |D| * ‖x‖₁` valid for EVERY vector `x : L → ℝ`. -/
theorem expanderMulVec_l1Norm_le {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [DecidableEq R]
    (Γ : L → D → R) (x : L → ℝ) :
    l1Norm (expanderMulVec Γ x) ≤ (Fintype.card D : ℝ) * l1Norm x := by
  unfold l1Norm expanderMulVec
  calc
    ∑ i : R, |∑ j : L, ∑ d : D, if Γ j d = i then x j else 0|
        ≤ ∑ i : R, ∑ j : L, ∑ d : D, |if Γ j d = i then x j else 0| := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j : L, ∑ d : D, ∑ i : R, (if Γ j d = i then |x j| else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
    _ = ∑ j : L, ∑ _d : D, |x j| := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_eq_single (Γ j d)]
          · simp
          · intro i _ hne; simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
    _ = (Fintype.card D : ℝ) * ∑ j : L, |x j| := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

end NormsAndOperators

/-! ## Section 2: `BGIKS '08` Expander `RIP-1` (`(1 - 2ε) d ‖x‖₁ ≤ ‖A_Γ x‖₁ ≤ d ‖x‖₁`) -/

section BGIKSRIP1

/-- Restricted Isometry Property in `ℓ₁` (`HasRIP1 A k ε d`): every `k`-sparse vector `x`
satisfies `(1 - 2 * ε) * d * ‖x‖₁ ≤ ‖A x‖₁ ≤ d * ‖x‖₁`. -/
def HasRIP1 {L R : Type} [Fintype L] [Fintype R]
    (A : R → L → ℝ) (k : Nat) (ε d : ℝ) : Prop :=
  ∀ x : L → ℝ, IsKSparse x k →
    (1 - 2 * ε) * d * l1Norm x ≤ l1Norm (matrixMulVec A x) ∧
    l1Norm (matrixMulVec A x) ≤ d * l1Norm x

private noncomputable def insertByAbsDesc {L : Type} (w : L → ℝ) (a : L) : List L → List L
  | [] => [a]
  | b :: bs =>
      have : Decidable (w b ≤ w a) := Classical.propDecidable _
      if w b ≤ w a then a :: b :: bs else b :: insertByAbsDesc w a bs

private noncomputable def sortByDesc {L : Type} (w : L → ℝ) : List L → List L
  | [] => []
  | a :: as => insertByAbsDesc w a (sortByDesc w as)

private theorem insertByAbsDesc_perm {L : Type} (w : L → ℝ) (a : L) :
    ∀ l : List L, (insertByAbsDesc w a l).Perm (a :: l)
  | [] => List.Perm.refl [a]
  | b :: bs => by
      dsimp only [insertByAbsDesc]
      split_ifs
      · exact List.Perm.refl _
      · exact (insertByAbsDesc_perm w a bs).cons b |>.trans (List.Perm.swap b a bs).symm

private theorem sortByDesc_perm {L : Type} (w : L → ℝ) :
    ∀ l : List L, (sortByDesc w l).Perm l
  | [] => List.Perm.refl []
  | a :: as => (insertByAbsDesc_perm w a (sortByDesc w as)).trans ((sortByDesc_perm w as).cons a)

private theorem insertByAbsDesc_pairwise {L : Type} (w : L → ℝ) (a : L) :
    ∀ {l : List L}, l.Pairwise (fun u v => w v ≤ w u) →
      (insertByAbsDesc w a l).Pairwise (fun u v => w v ≤ w u)
  | [], _ => List.pairwise_singleton _ _
  | b :: bs, hpair => by
      dsimp only [insertByAbsDesc]
      split_ifs with hba
      · refine List.pairwise_cons.mpr ⟨fun u hu => ?_, hpair⟩
        rcases List.mem_cons.mp hu with rfl | hbs
        · exact hba
        · exact le_trans ((List.pairwise_cons.mp hpair).1 u hbs) hba
      · have hab : w a ≤ w b := le_of_not_ge hba
        have hrec := insertByAbsDesc_pairwise w a (List.pairwise_cons.mp hpair).2
        refine List.pairwise_cons.mpr ⟨fun u hu => ?_, hrec⟩
        have hperm := insertByAbsDesc_perm w a bs
        rcases List.mem_cons.mp (hperm.mem_iff.mp hu) with rfl | hbs
        · exact hab
        · exact (List.pairwise_cons.mp hpair).1 u hbs

private theorem sortByDesc_pairwise {L : Type} (w : L → ℝ) :
    ∀ l : List L, (sortByDesc w l).Pairwise (fun u v => w v ≤ w u)
  | [] => List.Pairwise.nil
  | a :: as => insertByAbsDesc_pairwise w a (sortByDesc_pairwise w as)

private theorem pairwise_le_of_fin {L : Type} (w : L → ℝ) :
    ∀ (ls : List L), ls.Pairwise (fun u v => w v ≤ w u) →
      ∀ (i j : Fin ls.length), i ≤ j → w (ls[j.1]'j.isLt) ≤ w (ls[i.1]'i.isLt)
  | [], _, i, _, _ => Fin.elim0 i
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _ => le_rfl
  | _ :: as, hp, ⟨0, _⟩, ⟨j + 1, hj⟩, _ => by
      have hj' : j < as.length := Nat.lt_of_succ_lt_succ hj
      exact (List.pairwise_cons.mp hp).1 (as[j]'hj') (List.getElem_mem hj')
  | _ :: _, _, ⟨i + 1, _⟩, ⟨0, _⟩, hij => absurd hij (Nat.not_succ_le_zero i)
  | _ :: as, hp, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij =>
      pairwise_le_of_fin w as (List.pairwise_cons.mp hp).2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.le_of_succ_le_succ hij)

private theorem sum_list_eq_sum_fin {L : Type} (f : L → ℝ) :
    ∀ ls : List L, (ls.map f).sum = ∑ i : Fin ls.length, f (ls[i.1]'i.isLt)
  | [] => by simp
  | a :: as => by
      rw [List.map_cons, List.sum_cons, sum_list_eq_sum_fin f as]
      change f a + ∑ i : Fin as.length, f (as[i.1]'i.isLt) =
        ∑ i : Fin (as.length + 1), f ((a :: as)[i.1]'i.isLt)
      exact (Fin.sum_univ_succ (fun i : Fin (as.length + 1) => f ((a :: as)[i.1]'i.isLt))).symm

private theorem sum_finset_eq_sum_toList_map {L : Type} (S : Finset L) (f : L → ℝ) :
    (∑ j ∈ S, f j) = (S.toList.map f).sum :=
  (Finset.sum_map_toList S f).symm

private noncomputable def stepDiff {s : Nat} (w : Fin s → ℝ) (t : Fin s) : ℝ :=
  if h : t.1 + 1 < s then w t - w ⟨t.1 + 1, h⟩ else w t

private theorem stepDiff_nonneg {s : Nat} (w : Fin s → ℝ)
    (hnn : ∀ u, 0 ≤ w u) (hdec : ∀ u v, u ≤ v → w v ≤ w u) (t : Fin s) :
    0 ≤ stepDiff w t := by
  dsimp only [stepDiff]
  split_ifs with h
  · exact sub_nonneg.mpr (hdec t ⟨t.1 + 1, h⟩ (Nat.le_succ t.1))
  · exact hnn t

private theorem sum_stepDiff_tailAux (s : Nat) (w : Fin s → ℝ) :
    ∀ (d : Nat) (u : Fin s), s - u.1 = d →
      (∑ t : Fin s, if u ≤ t then stepDiff w t else 0) = w u
  | 0, u, hd => by omega
  | 1, u, hd => by
      have hu1 : u.1 + 1 = s := by omega
      have hfun : (fun t : Fin s => if u ≤ t then stepDiff w t else 0) =
          fun t : Fin s => if t = u then stepDiff w t else 0 := by
        funext t
        have hiff : u ≤ t ↔ t = u := ⟨fun h => by ext; omega, fun h => h ▸ le_rfl⟩
        simp [hiff]
      rw [hfun, Finset.sum_ite_eq']
      simp [stepDiff, hu1]
  | d + 2, u, hd => by
      have hu_lt : u.1 + 1 < s := by omega
      let u1 : Fin s := ⟨u.1 + 1, hu_lt⟩
      have hih := sum_stepDiff_tailAux s w (d + 1) u1 (by simp [u1]; omega)
      have h1 : (∑ t : Fin s, if u ≤ t then stepDiff w t else 0) =
          stepDiff w u + ∑ t ∈ Finset.univ.erase u, if u ≤ t then stepDiff w t else 0 := by
        rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin s)) _ (Finset.mem_univ u)]
        simp
      have h2 : (∑ t ∈ Finset.univ.erase u, if u ≤ t then stepDiff w t else 0) =
          ∑ t ∈ Finset.univ.erase u, if u1 ≤ t then stepDiff w t else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : t ≠ u := (Finset.mem_erase.mp ht).1
        have hiff : (u ≤ t) ↔ (u1 ≤ t) := by
          simp only [Fin.le_def, u1]
          have htu : t.1 ≠ u.1 := fun h => hne (Fin.ext h)
          omega
        simp [hiff]
      have h3 : (∑ t : Fin s, if u1 ≤ t then stepDiff w t else 0) =
          ∑ t ∈ Finset.univ.erase u, if u1 ≤ t then stepDiff w t else 0 := by
        rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin s)) _ (Finset.mem_univ u)]
        have hnot : ¬ (u1 ≤ u) := by simp [Fin.le_def, u1]
        simp [hnot]
      rw [h1, h2, ← h3, hih]
      simp [stepDiff, hu_lt, u1]

/-- **Abel Summation by Parts Upper Bound:**
If `w : Fin s → ℝ` is nonnegative and non-increasing, and every prefix sum `∑_{u < t} a u ≤ c * t`
with `0 ≤ c`, then `∑ u, a u * w u ≤ c * ∑ u, w u`. -/
theorem abel_summation_noninc_le {s : Nat} (a w : Fin s → ℝ) (c : ℝ)
    (hnn : ∀ u, 0 ≤ w u) (hdec : ∀ u v, u ≤ v → w v ≤ w u)
    (hpref : ∀ t : Nat, t ≤ s → (∑ u : Fin s, if u.1 < t then a u else 0) ≤ c * (t : ℝ)) :
    (∑ u : Fin s, a u * w u) ≤ c * (∑ u : Fin s, w u) := by
  have hw_eq : ∀ u : Fin s, w u = ∑ t : Fin s, if u ≤ t then stepDiff w t else 0 := fun u =>
    (sum_stepDiff_tailAux s w (s - u.1) u rfl).symm
  have h1 : (∑ u : Fin s, a u * w u) =
      ∑ t : Fin s, stepDiff w t * (∑ u : Fin s, if u.1 < t.1 + 1 then a u else 0) := by
    conv_lhs =>
      arg 2; ext u
      rw [hw_eq u, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [mul_ite, mul_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hiff : u ≤ t ↔ u.1 < t.1 + 1 := by simp only [Fin.le_def]; omega
    by_cases h : u ≤ t
    · have h' : u.1 < t.1 + 1 := hiff.mp h
      simp [h, h', mul_comm]
    · have h' : ¬ (u.1 < t.1 + 1) := fun ht => h (hiff.mpr ht)
      simp [h, h']
  have h2 : (∑ t : Fin s, stepDiff w t * (∑ u : Fin s, if u.1 < t.1 + 1 then a u else 0)) ≤
      ∑ t : Fin s, stepDiff w t * (c * ((t.1 + 1 : Nat) : ℝ)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    exact mul_le_mul_of_nonneg_left (hpref (t.1 + 1) t.isLt) (stepDiff_nonneg w hnn hdec t)
  have h3 : (∑ t : Fin s, stepDiff w t * (c * ((t.1 + 1 : Nat) : ℝ))) =
      c * (∑ u : Fin s, w u) := by
    have hcard : ∀ t : Fin s, ((t.1 + 1 : Nat) : ℝ) = ∑ u : Fin s, if u ≤ t then (1 : ℝ) else 0 := by
      intro t
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_nat : (Finset.univ.filter fun u : Fin s => u ≤ t).card = t.1 + 1 := by
        have hbi : (Finset.univ.filter fun u : Fin s => u ≤ t).card = (Finset.range (t.1 + 1)).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
          · intro u hu
            have hut : u ≤ t := (Finset.mem_filter.mp hu).2
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hut)
          · intro u₁ _ u₂ _ h; exact Fin.ext h
          · intro k hk
            have hk_lt : k < t.1 + 1 := Finset.mem_range.mp hk
            refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            change k ≤ t.1; omega
        rw [hbi, Finset.card_range]
      exact_mod_cast hcard_nat.symm
    calc (∑ t : Fin s, stepDiff w t * (c * ((t.1 + 1 : Nat) : ℝ)))
        = ∑ t : Fin s, c * (stepDiff w t * ((t.1 + 1 : Nat) : ℝ)) := by
          refine Finset.sum_congr rfl fun t _ => by ring
      _ = c * ∑ t : Fin s, stepDiff w t * ((t.1 + 1 : Nat) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = c * ∑ t : Fin s, stepDiff w t * ∑ u : Fin s, (if u ≤ t then (1 : ℝ) else 0) := by
          congr 1; refine Finset.sum_congr rfl fun t _ => by rw [hcard t]
      _ = c * ∑ t : Fin s, ∑ u : Fin s, (if u ≤ t then stepDiff w t else 0) := by
          congr 1; refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      _ = c * ∑ u : Fin s, ∑ t : Fin s, (if u ≤ t then stepDiff w t else 0) := by
          congr 1; exact Finset.sum_comm
      _ = c * ∑ u : Fin s, w u := by
          congr 1; refine Finset.sum_congr rfl fun u _ => hw_eq u |>.symm
  exact le_trans (le_of_eq h1) (le_trans h2 (le_of_eq h3))

private noncomputable def firstEdgeForRight {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (ls : List L) (S : Finset L)
    (hls : ∀ x, x ∈ ls ↔ x ∈ S)
    (r : R) (hr : r ∈ neighborSet Γ S) : Fin ls.length × D := by
  classical
  have hnonempty :
      (Finset.univ.filter fun t : Fin ls.length => ∃ d : D, Γ (ls[t.1]'t.isLt) d = r).Nonempty := by
    rcases (mem_neighborSet_iff Γ S r).mp hr with ⟨x, hxS, d, hGd⟩
    rcases List.mem_iff_getElem.mp ((hls x).mpr hxS) with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hGd⟩⟩⟩
  let P := Finset.univ.filter fun t : Fin ls.length => ∃ d : D, Γ (ls[t.1]'t.isLt) d = r
  let t₀ := P.min' hnonempty
  have ht₀_prop : ∃ d : D, Γ (ls[t₀.1]'t₀.isLt) d = r :=
    (Finset.mem_filter.mp (Finset.min'_mem P hnonempty)).2
  exact (t₀, Classical.choose ht₀_prop)

private theorem firstEdgeForRight_spec {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (ls : List L) (S : Finset L)
    (hls : ∀ x, x ∈ ls ↔ x ∈ S)
    (r : R) (hr : r ∈ neighborSet Γ S) :
    Γ (ls[(firstEdgeForRight Γ ls S hls r hr).1.1]'(firstEdgeForRight Γ ls S hls r hr).1.isLt)
      (firstEdgeForRight Γ ls S hls r hr).2 = r ∧
    ∀ t : Fin ls.length, (∃ d : D, Γ (ls[t.1]'t.isLt) d = r) →
      (firstEdgeForRight Γ ls S hls r hr).1 ≤ t := by
  classical
  unfold firstEdgeForRight
  set P := Finset.univ.filter fun t : Fin ls.length => ∃ d : D, Γ (ls[t.1]'t.isLt) d = r
  have hne : P.Nonempty := by
    rcases (mem_neighborSet_iff Γ S r).mp hr with ⟨x, hxS, d, hGd⟩
    rcases List.mem_iff_getElem.mp ((hls x).mpr hxS) with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hGd⟩⟩⟩
  have hmin_mem := Finset.min'_mem P hne
  have hex : ∃ d : D, Γ (ls[(P.min' hne).1]'(P.min' hne).isLt) d = r :=
    (Finset.mem_filter.mp hmin_mem).2
  refine ⟨Classical.choose_spec hex, ?_⟩
  intro t ht
  exact Finset.min'_le P t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)

/-- **BGIKS '08 Theorem 1 (`RIP-1`, `doi:10.1109/ALLERTON.2008.4797639`):**
Every `(k, (1 - ε) * |D|)`-unbalanced bipartite vertex expander `Γ : L → D → R` with `0 ≤ ε`
induces the binary incidence matrix `expanderMatrix Γ` satisfying
`(1 - 2 * ε) * |D| * ‖x‖₁ ≤ ‖A_Γ x‖₁ ≤ |D| * ‖x‖₁` for all `k`-sparse vectors `x : L → ℝ`. -/
theorem bgiks08_expander_rip1 {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [DecidableEq R]
    {Γ : L → D → R} {k : Nat} {ε : ℚ} (_hε : 0 ≤ ε)
    (hexp : IsVertexExpander Γ k ((1 - ε) * (Fintype.card D : ℚ))) :
    HasRIP1 (expanderMatrix Γ) k (ε : ℝ) (Fintype.card D : ℝ) := by
  classical
  intro x hx_sparse
  rw [← expanderMulVec_eq_matrixMulVec]
  refine ⟨?_, expanderMulVec_l1Norm_le Γ x⟩
  let S := supportSet x
  let ls := sortByDesc (fun a => |x a|) S.toList
  have hperm : ls.Perm S.toList := sortByDesc_perm (fun a => |x a|) S.toList
  have hnodup : ls.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hpair : ls.Pairwise (fun u v => |x v| ≤ |x u|) := sortByDesc_pairwise (fun a => |x a|) S.toList
  have hls_iff : ∀ a, a ∈ ls ↔ a ∈ S := fun a => by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hlen_eq : ls.length = S.card := by
    rw [hperm.length_eq, Finset.length_toList]
  have hlen_le_k : ls.length ≤ k := by rw [hlen_eq]; exact hx_sparse
  let s := ls.length
  let w : Fin s → ℝ := fun u => |x (ls[u.1]'u.isLt)|
  let E₁ : Finset (Fin s × D) := (neighborSet Γ S).attach.image fun r =>
    firstEdgeForRight Γ ls S hls_iff r.1 r.2
  let E₂ : Finset (Fin s × D) := Finset.univ \ E₁
  have hE₁_inj : ∀ r₁ r₂ : { r : R // r ∈ neighborSet Γ S },
      firstEdgeForRight Γ ls S hls_iff r₁.1 r₁.2 = firstEdgeForRight Γ ls S hls_iff r₂.1 r₂.2 →
      r₁ = r₂ := by
    intro r₁ r₂ heq
    let e₁ := firstEdgeForRight Γ ls S hls_iff r₁.1 r₁.2
    let e₂ := firstEdgeForRight Γ ls S hls_iff r₂.1 r₂.2
    have h1 : Γ (ls[e₁.1.1]'e₁.1.isLt) e₁.2 = r₁.1 :=
      (firstEdgeForRight_spec Γ ls S hls_iff r₁.1 r₁.2).1
    have h2 : Γ (ls[e₂.1.1]'e₂.1.isLt) e₂.2 = r₂.1 :=
      (firstEdgeForRight_spec Γ ls S hls_iff r₂.1 r₂.2).1
    have hval : r₁.1 = r₂.1 := by
      rw [← h1, ← h2]
      have hfst : e₁.1 = e₂.1 := congrArg Prod.fst heq
      have hsnd : e₁.2 = e₂.2 := congrArg Prod.snd heq
      rw [hfst, hsnd]
    exact Subtype.ext hval
  have hE₁_mem_iff : ∀ e : Fin s × D, e ∈ E₁ ↔
      ∃ hr : Γ (ls[e.1.1]'e.1.isLt) e.2 ∈ neighborSet Γ S,
        firstEdgeForRight Γ ls S hls_iff (Γ (ls[e.1.1]'e.1.isLt) e.2) hr = e := by
    intro e
    constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨⟨r, hr⟩, _, heq⟩
      have hspec := (firstEdgeForRight_spec Γ ls S hls_iff r hr).1
      have hsame : Γ (ls[e.1.1]'e.1.isLt) e.2 = r := by
        rw [← heq]; exact hspec
      have hr' : Γ (ls[e.1.1]'e.1.isLt) e.2 ∈ neighborSet Γ S := by
        rw [hsame]; exact hr
      refine ⟨hr', ?_⟩
      simp only [hsame]
      exact heq
    · rintro ⟨hr, heq⟩
      exact Finset.mem_image.mpr ⟨⟨_, hr⟩, Finset.mem_attach _ _, heq⟩
  have hE₂_pref : ∀ t : Nat, t ≤ s →
      (∑ u : Fin s, if u.1 < t then ((Finset.univ.filter fun d : D => (u, d) ∈ E₂).card : ℝ) else 0) ≤
        ((ε : ℝ) * (Fintype.card D : ℝ)) * (t : ℝ) := by
    intro t hts
    let prefS : Finset L := (Finset.univ.filter fun u : Fin s => u.1 < t).image fun u => ls[u.1]'u.isLt
    have hfilt_card : (Finset.univ.filter fun u : Fin s => u.1 < t).card = t := by
      have hbi : (Finset.univ.filter fun u : Fin s => u.1 < t).card = (Finset.range t).card := by
        refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
        · intro u₁ _ u₂ _ h; exact Fin.ext h
        · intro x hx
          have hx_lt : x < t := Finset.mem_range.mp hx
          exact ⟨⟨x, lt_of_lt_of_le hx_lt hts⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt⟩, rfl⟩
      rw [hbi, Finset.card_range]
    have hpref_card : prefS.card = t := by
      rw [Finset.card_image_of_injective _ (fun u v huv => Fin.ext (hnodup.getElem_inj_iff.mp huv))]
      exact hfilt_card
    have hpref_sub : prefS ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
      exact (hls_iff _).mp (List.getElem_mem u.isLt)
    have hE₁_pref_card : (E₁.filter fun e : Fin s × D => e.1.1 < t).card = (neighborSet Γ prefS).card := by
      have hbi : (E₁.filter fun e : Fin s × D => e.1.1 < t) =
          (neighborSet Γ prefS).attach.image fun r =>
            firstEdgeForRight Γ ls S hls_iff r.1 (neighborSet_mono Γ hpref_sub r.2) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨he₁, helt⟩
          rcases (hE₁_mem_iff e).mp he₁ with ⟨_, heq⟩
          refine ⟨Γ (ls[e.1.1]'e.1.isLt) e.2, ?_, ?_⟩
          · exact (mem_neighborSet_iff Γ prefS _).mpr
              ⟨ls[e.1.1]'e.1.isLt,
               Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, helt⟩, rfl⟩,
               e.2, rfl⟩
          · exact heq
        · rintro ⟨r, hrp, rfl⟩
          have hrS : r ∈ neighborSet Γ S := neighborSet_mono Γ hpref_sub hrp
          refine ⟨Finset.mem_image.mpr ⟨⟨r, hrS⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
          rcases (mem_neighborSet_iff Γ prefS r).mp hrp with ⟨y, hyp, d, rfl⟩
          rcases Finset.mem_image.mp hyp with ⟨u, hu, rfl⟩
          have hu_lt : u.1 < t := (Finset.mem_filter.mp hu).2
          have hle := (firstEdgeForRight_spec Γ ls S hls_iff (Γ (ls[u.1]'u.isLt) d) hrS).2 u ⟨d, rfl⟩
          exact lt_of_le_of_lt hle hu_lt
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ heq
        have hval : (⟨r₁.1, neighborSet_mono Γ hpref_sub r₁.2⟩ : { r : R // r ∈ neighborSet Γ S }) =
            ⟨r₂.1, neighborSet_mono Γ hpref_sub r₂.2⟩ := hE₁_inj _ _ heq
        exact Subtype.ext (congrArg (fun x : { r : R // r ∈ neighborSet Γ S } => x.1) hval)
    have hsplit : (E₁.filter fun e : Fin s × D => e.1.1 < t).card +
        (E₂.filter fun e : Fin s × D => e.1.1 < t).card = t * Fintype.card D := by
      have hdisj : Disjoint (E₁.filter fun e : Fin s × D => e.1.1 < t)
          (E₂.filter fun e : Fin s × D => e.1.1 < t) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [Finset.mem_filter, E₂, Finset.mem_sdiff] at he1 he2
        exact he2.1.2 he1.1
      have hunion : (E₁.filter fun e : Fin s × D => e.1.1 < t) ∪
          (E₂.filter fun e : Fin s × D => e.1.1 < t) =
          (Finset.univ : Finset (Fin s × D)).filter fun e => e.1.1 < t := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E₂, Finset.mem_sdiff]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hprod : ((Finset.univ : Finset (Fin s × D)).filter fun e => e.1.1 < t) =
          (Finset.univ.filter fun u : Fin s => u.1 < t) ×ˢ (Finset.univ : Finset D) := by
        ext ⟨u, d⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, hfilt_card]
    have hE₂_card_eq : (E₂.filter fun e : Fin s × D => e.1.1 < t).card =
        ∑ u : Fin s, if u.1 < t then (Finset.univ.filter fun d : D => (u, d) ∈ E₂).card else 0 := by
      have hbi : (E₂.filter fun e : Fin s × D => e.1.1 < t) =
          (Finset.univ.filter fun u : Fin s => u.1 < t).biUnion fun u =>
            (Finset.univ.filter fun d : D => (u, d) ∈ E₂).image fun d => (u, d) := by
        ext ⟨u, d⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨fun ⟨h2, hu⟩ => ⟨u, hu, d, h2, rfl⟩,
          fun ⟨u', hu', d', h2, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨h2, hu'⟩⟩
      rw [hbi, Finset.card_biUnion]
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_image_of_injective]
        intro d₁ d₂ h; exact (Prod.mk.inj h).2
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨u, d⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
        exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    have hexp_t := hexp prefS (by rw [hpref_card]; exact le_trans hts hlen_le_k)
    rw [hpref_card] at hexp_t
    have hq_le : ((E₂.filter fun e : Fin s × D => e.1.1 < t).card : ℚ) ≤
        ε * (Fintype.card D : ℚ) * (t : ℚ) := by
      have hnat_q : ((neighborSet Γ prefS).card : ℚ) +
          ((E₂.filter fun e : Fin s × D => e.1.1 < t).card : ℚ) =
          (t : ℚ) * (Fintype.card D : ℚ) := by
        rw [← hE₁_pref_card]
        exact_mod_cast hsplit
      linarith
    have hr_le : ((E₂.filter fun e : Fin s × D => e.1.1 < t).card : ℝ) ≤
        ((ε : ℝ) * (Fintype.card D : ℝ)) * (t : ℝ) := by
      exact_mod_cast hq_le
    calc (∑ u : Fin s, if u.1 < t then ((Finset.univ.filter fun d : D => (u, d) ∈ E₂).card : ℝ) else 0)
        = ((∑ u : Fin s, if u.1 < t then (Finset.univ.filter fun d : D => (u, d) ∈ E₂).card else 0 : Nat) : ℝ) := by
          push_cast; simp
      _ = ((E₂.filter fun e : Fin s × D => e.1.1 < t).card : ℝ) := by rw [hE₂_card_eq]
      _ ≤ ((ε : ℝ) * (Fintype.card D : ℝ)) * (t : ℝ) := hr_le
  have hsum_w_eq : (∑ u : Fin s, w u) = l1Norm x := by
    have hs1 : (∑ j ∈ S, |x j|) = l1Norm x := by
      unfold l1Norm
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hjS
      have h0 : x j = 0 := by
        by_contra hxj
        exact hjS ((mem_supportSet_iff x j).mpr hxj)
      simp [h0]
    rw [← hs1, sum_finset_eq_sum_toList_map S (fun j => |x j|), ← (hperm.map _).sum_eq,
      sum_list_eq_sum_fin]
  have hE₂_weight : (∑ e ∈ E₂, w e.1) ≤ (ε : ℝ) * (Fintype.card D : ℝ) * l1Norm x := by
    have hsplit_E₂ : (∑ e ∈ E₂, w e.1) =
        ∑ u : Fin s, ((Finset.univ.filter fun d : D => (u, d) ∈ E₂).card : ℝ) * w u := by
      have hbi : E₂ = (Finset.univ : Finset (Fin s)).biUnion fun u =>
          (Finset.univ.filter fun d : D => (u, d) ∈ E₂).image fun d => (u, d) := by
        ext ⟨u, d⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun h => ⟨u, d, h, rfl⟩,
          fun ⟨u', d', h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_image]
        · simp [Finset.sum_const, nsmul_eq_mul]
        · intro d₁ _ d₂ _ h; exact (Prod.mk.inj h).2
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨u, d⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
        exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    rw [hsplit_E₂, ← hsum_w_eq]
    exact abel_summation_noninc_le (fun u => ((Finset.univ.filter fun d : D => (u, d) ∈ E₂).card : ℝ))
      w ((ε : ℝ) * (Fintype.card D : ℝ)) (fun u => abs_nonneg _)
      (fun u v huv => pairwise_le_of_fin (fun a => |x a|) ls hpair u v huv) hE₂_pref
  have hmul_eq_ls : ∀ r : R,
      expanderMulVec Γ x r =
        ∑ e : Fin s × D, if Γ (ls[e.1.1]'e.1.isLt) e.2 = r then x (ls[e.1.1]'e.1.isLt) else 0 := by
    intro r
    unfold expanderMulVec
    have hS_sum : (∑ j : L, ∑ d : D, if Γ j d = r then x j else 0) =
        ∑ j ∈ S, ∑ d : D, if Γ j d = r then x j else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hjS
      have hxj : x j = 0 := by
        by_contra hne
        exact hjS ((mem_supportSet_iff x j).mpr hne)
      simp [hxj]
    rw [hS_sum, sum_finset_eq_sum_toList_map S (fun j => ∑ d : D, if Γ j d = r then x j else 0),
      ← (hperm.map _).sum_eq, sum_list_eq_sum_fin, Fintype.sum_prod_type]
  have htotal_w : (∑ e ∈ E₁, w e.1) + (∑ e ∈ E₂, w e.1) = (Fintype.card D : ℝ) * l1Norm x := by
    have hunion : E₁ ∪ E₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ E₁)
    have hdisj : Disjoint E₁ E₂ := disjoint_sdiff_self_right
    rw [← Finset.sum_union hdisj, hunion, Fintype.sum_prod_type]
    have hconst : ∑ u : Fin s, ∑ _d : D, w u = (Fintype.card D : ℝ) * ∑ u : Fin s, w u := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    rw [hconst, hsum_w_eq]
  have hlower_each : ∀ r : R, ∀ hr : r ∈ neighborSet Γ S,
      w (firstEdgeForRight Γ ls S hls_iff r hr).1 -
        (∑ e ∈ E₂, if Γ (ls[e.1.1]'e.1.isLt) e.2 = r then w e.1 else 0) ≤
      |expanderMulVec Γ x r| := by
    intro r hr
    let e₀ := firstEdgeForRight Γ ls S hls_iff r hr
    have he₀_E₁ : e₀ ∈ E₁ := Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩
    have he₀_hit : Γ (ls[e₀.1.1]'e₀.1.isLt) e₀.2 = r :=
      (firstEdgeForRight_spec Γ ls S hls_iff r hr).1
    have hE₁_only : ∀ e ∈ E₁, Γ (ls[e.1.1]'e.1.isLt) e.2 = r → e = e₀ := by
      intro e he₁ hehit
      rcases (hE₁_mem_iff e).mp he₁ with ⟨hr', heq⟩
      rw [← heq]
      simp only [hehit]; rfl
    rw [hmul_eq_ls r]
    have hunion : E₁ ∪ E₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ E₁)
    have hdisj : Disjoint E₁ E₂ := disjoint_sdiff_self_right
    rw [← hunion, Finset.sum_union hdisj]
    have hE₁_term : (∑ e ∈ E₁, if Γ (ls[e.1.1]'e.1.isLt) e.2 = r then x (ls[e.1.1]'e.1.isLt) else 0) =
        x (ls[e₀.1.1]'e₀.1.isLt) := by
      rw [Finset.sum_eq_single e₀]
      · simp [he₀_hit]
      · intro e he₁ hne
        split_ifs with hh
        · exact absurd (hE₁_only e he₁ hh) hne
        · rfl
      · intro hnot; exact absurd he₀_E₁ hnot
    rw [hE₁_term]
    let rest := ∑ e ∈ E₂, if Γ (ls[e.1.1]'e.1.isLt) e.2 = r then x (ls[e.1.1]'e.1.isLt) else 0
    have hrev : |x (ls[e₀.1.1]'e₀.1.isLt)| - |rest| ≤ |x (ls[e₀.1.1]'e₀.1.isLt) + rest| := by
      have htri := abs_add_le (x (ls[e₀.1.1]'e₀.1.isLt) + rest) (-rest)
      simp only [add_neg_cancel_right, abs_neg] at htri
      linarith
    have hrest_le : |rest| ≤ ∑ e ∈ E₂, if Γ (ls[e.1.1]'e.1.isLt) e.2 = r then w e.1 else 0 := by
      calc |rest| ≤ ∑ e ∈ E₂, |if Γ (ls[e.1.1]'e.1.isLt) e.2 = r then x (ls[e.1.1]'e.1.isLt) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ e ∈ E₂, if Γ (ls[e.1.1]'e.1.isLt) e.2 = r then w e.1 else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs <;> simp [w]
    linarith [hrev, hrest_le]
  have hsum_lower :
      (∑ e ∈ E₁, w e.1) - (∑ e ∈ E₂, w e.1) ≤ l1Norm (expanderMulVec Γ x) := by
    have hE₁_sum : (∑ r ∈ neighborSet Γ S,
        if hr : r ∈ neighborSet Γ S then w (firstEdgeForRight Γ ls S hls_iff r hr).1 else 0) =
        ∑ e ∈ E₁, w e.1 := by
      rw [← Finset.sum_attach (neighborSet Γ S) (fun r =>
          if hr : r ∈ neighborSet Γ S then w (firstEdgeForRight Γ ls S hls_iff r hr).1 else 0)]
      have h1 : (∑ r ∈ (neighborSet Γ S).attach,
          if hr : r.1 ∈ neighborSet Γ S then w (firstEdgeForRight Γ ls S hls_iff r.1 hr).1 else 0) =
          ∑ r ∈ (neighborSet Γ S).attach, w (firstEdgeForRight Γ ls S hls_iff r.1 r.2).1 := by
        refine Finset.sum_congr rfl fun r _ => by simp [r.2]
      rw [h1]
      symm
      exact Finset.sum_image (f := fun e : Fin s × D => w e.1) fun r₁ _ r₂ _ heq => hE₁_inj r₁ r₂ heq
    have hE₂_sum : (∑ r ∈ neighborSet Γ S,
        ∑ e ∈ E₂, if Γ (ls[e.1.1]'e.1.isLt) e.2 = r then w e.1 else 0) =
        ∑ e ∈ E₂, w e.1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (Γ (ls[e.1.1]'e.1.isLt) e.2)]
      · simp
      · intro r _ hne; simp [hne.symm]
      · intro hnot
        exfalso
        apply hnot
        exact (mem_neighborSet_iff Γ S _).mpr
          ⟨ls[e.1.1]'e.1.isLt, (hls_iff _).mp (List.getElem_mem e.1.isLt), e.2, rfl⟩
    have hsub : (∑ r ∈ neighborSet Γ S,
        if hr : r ∈ neighborSet Γ S then w (firstEdgeForRight Γ ls S hls_iff r hr).1 else 0) -
        (∑ r ∈ neighborSet Γ S, ∑ e ∈ E₂, if Γ (ls[e.1.1]'e.1.isLt) e.2 = r then w e.1 else 0) ≤
        ∑ r ∈ neighborSet Γ S, |expanderMulVec Γ x r| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun r hr => ?_
      simp only [hr, ↓reduceDIte]
      exact hlower_each r hr
    rw [hE₁_sum, hE₂_sum] at hsub
    refine le_trans hsub ?_
    unfold l1Norm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  linarith [htotal_w, hE₂_weight, hsum_lower]

end BGIKSRIP1

/-! ## Section 3: Signed `ℓ₁`-NSP (`ρ = 2ε / (1 - 4ε)`), Strict `ε < 1/6` Guard, & Basis Pursuit -/

section SignedNSPAndGuard

/-- Signed `ℓ₁`-nullspace property (`HasSignedL1NSP A k ρ`): every vector `v` in `ker(A)` and
every `S` of size `≤ k` satisfy `∑_{j ∈ S} |v j| ≤ ρ * ∑_{j ∉ S} |v j|`. -/
def HasSignedL1NSP {L R : Type} [Fintype L] [DecidableEq L]
    (A : R → L → ℝ) (k : Nat) (ρ : ℝ) : Prop :=
  ∀ v : L → ℝ, matrixMulVec A v = 0 → ∀ S : Finset L, S.card ≤ k →
    (∑ j ∈ S, |v j|) ≤ ρ * (∑ j ∈ Finset.univ \ S, |v j|)

private def listSliceFinset {L : Type} [DecidableEq L] (ls : List L) (start len : Nat) : Finset L :=
  (Finset.univ.filter fun i : Fin ls.length => start ≤ i.1 ∧ i.1 < start + len).image
    fun i => ls[i.1]'i.isLt

private theorem listSliceFinset_card_le {L : Type} [DecidableEq L]
    (ls : List L) (start len : Nat) :
    (listSliceFinset ls start len).card ≤ len := by
  unfold listSliceFinset
  refine le_trans Finset.card_image_le ?_
  have hle : (Finset.univ.filter fun i : Fin ls.length => start ≤ i.1 ∧ i.1 < start + len).card ≤
      (Finset.Ico start (start + len)).card :=
    Finset.card_le_card_of_injOn (fun i : Fin ls.length => i.1)
      (fun i hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
  simpa [Nat.card_Ico] using hle

private theorem listSliceFinset_card_eq {L : Type} [DecidableEq L]
    (ls : List L) (hnodup : ls.Nodup) (start len : Nat) (hle : start + len ≤ ls.length) :
    (listSliceFinset ls start len).card = len := by
  unfold listSliceFinset
  rw [Finset.card_image_of_injective _ (fun u v huv => Fin.ext (hnodup.getElem_inj_iff.mp huv))]
  have hbi : (Finset.univ.filter fun i : Fin ls.length => start ≤ i.1 ∧ i.1 < start + len).card =
      (Finset.Ico start (start + len)).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro x hx
      have hx_ico := Finset.mem_Ico.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hx_ico.2 hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ico⟩, rfl⟩
  rw [hbi, Nat.card_Ico]
  omega

private theorem listSliceFinset_disjoint {L : Type} [DecidableEq L]
    (ls : List L) (hnodup : ls.Nodup) (k a b : Nat) (_hk : 0 < k) (hne : a ≠ b) :
    Disjoint (listSliceFinset ls (a * k) k) (listSliceFinset ls (b * k) k) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rcases Finset.mem_image.mp hxa with ⟨ia, hia, rfl⟩
  rcases Finset.mem_image.mp hxb with ⟨ib, hib, heq⟩
  have hia' := (Finset.mem_filter.mp hia).2
  have hib' := (Finset.mem_filter.mp hib).2
  have hi_eq : ia = ib := Fin.ext (hnodup.getElem_inj_iff.mp heq.symm)
  subst hi_eq
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hmul : a * k + k ≤ b * k := by
      have h1 : (a + 1) * k ≤ b * k := Nat.mul_le_mul_right k hab
      rw [Nat.succ_mul] at h1; exact h1
    omega
  · have hmul : b * k + k ≤ a * k := by
      have h1 : (b + 1) * k ≤ a * k := Nat.mul_le_mul_right k hba
      rw [Nat.succ_mul] at h1; exact h1
    omega

/-- **Top-`k` Coordinate Sum Dominance:**
If `T₀` collects the first `k` elements of a list `ls` sorted descending by `|v ·|`, then for
every `S : Finset L` with `S.card ≤ k`, `∑ j ∈ S, |v j| ≤ ∑ j ∈ T₀, |v j|`. -/
theorem topK_sum_abs_ge {L : Type} [Fintype L] [DecidableEq L]
    (v : L → ℝ) (ls : List L) (hnodup : ls.Nodup)
    (hls : ∀ j : L, j ∈ ls)
    (hpair : ls.Pairwise (fun a b => |v b| ≤ |v a|))
    (k : Nat) (hk : k ≤ ls.length) (S : Finset L) (hSk : S.card ≤ k) :
    (∑ j ∈ S, |v j|) ≤ ∑ j ∈ listSliceFinset ls 0 k, |v j| := by
  let T₀ := listSliceFinset ls 0 k
  have hT₀_card : T₀.card = k := listSliceFinset_card_eq ls hnodup 0 k (by omega)
  have hsplitS : S = (S ∩ T₀) ∪ (S \ T₀) := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hsplitT : T₀ = (S ∩ T₀) ∪ (T₀ \ S) := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisjST : Disjoint (S ∩ T₀) (S \ T₀) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisjTS : Disjoint (S ∩ T₀) (T₀ \ S) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hcard_diff : (S \ T₀).card ≤ (T₀ \ S).card := by
    have hs1 : (S ∩ T₀).card + (S \ T₀).card = S.card := Finset.card_inter_add_card_sdiff S T₀
    have ht1 : (T₀ ∩ S).card + (T₀ \ S).card = T₀.card := Finset.card_inter_add_card_sdiff T₀ S
    rw [Finset.inter_comm] at ht1
    omega
  have hpointwise : ∀ j ∈ S \ T₀, ∀ u ∈ T₀ \ S, |v j| ≤ |v u| := by
    intro j hj u hu
    have hj_not : j ∉ T₀ := (Finset.mem_sdiff.mp hj).2
    have hu_in : u ∈ T₀ := (Finset.mem_sdiff.mp hu).1
    rcases Finset.mem_image.mp hu_in with ⟨iu, hiu, rfl⟩
    have hiu_lt : iu.1 < k := by simpa using (Finset.mem_filter.mp hiu).2
    rcases List.mem_iff_getElem.mp (hls j) with ⟨ij, hij, rfl⟩
    have hij_ge : k ≤ ij := by
      by_contra hlt
      apply hj_not
      refine Finset.mem_image.mpr ⟨⟨ij, hij⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact ⟨Nat.zero_le ij, by rw [Nat.zero_add]; exact Nat.lt_of_not_le hlt⟩
    have hle_fin : iu ≤ ⟨ij, hij⟩ :=
      show iu.1 ≤ ij from Nat.le_of_lt (lt_of_lt_of_le hiu_lt hij_ge)
    exact pairwise_le_of_fin (fun a => |v a|) ls hpair iu ⟨ij, hij⟩ hle_fin
  have hdiff_le : (∑ j ∈ S \ T₀, |v j|) ≤ ∑ u ∈ T₀ \ S, |v u| := by
    by_cases hne : (S \ T₀).Nonempty
    · have hTne : (T₀ \ S).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hne.card_pos hcard_diff)
      set M := ((T₀ \ S).image (fun u => |v u|)).min' (Finset.Nonempty.image hTne _)
      have hle_M : ∀ j ∈ S \ T₀, |v j| ≤ M := fun j hj => by
        have hmem := Finset.min'_mem ((T₀ \ S).image fun u => |v u|) (Finset.Nonempty.image hTne _)
        rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
        change |v u| = M at heq
        rw [← heq]
        exact hpointwise j hj u hu
      have hM_le : ∀ u ∈ T₀ \ S, M ≤ |v u| := fun u hu =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)
      have hM_nn : 0 ≤ M := by
        have hmem := Finset.min'_mem ((T₀ \ S).image fun u => |v u|) (Finset.Nonempty.image hTne _)
        rcases Finset.mem_image.mp hmem with ⟨u, _, heq⟩
        change |v u| = M at heq
        rw [← heq]; exact abs_nonneg _
      calc (∑ j ∈ S \ T₀, |v j|) ≤ ∑ _j ∈ S \ T₀, M := Finset.sum_le_sum hle_M
        _ = ((S \ T₀).card : ℝ) * M := by simp
        _ ≤ ((T₀ \ S).card : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_diff) hM_nn
        _ = ∑ _u ∈ T₀ \ S, M := by simp
        _ ≤ ∑ u ∈ T₀ \ S, |v u| := Finset.sum_le_sum hM_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  change (∑ j ∈ S, |v j|) ≤ ∑ j ∈ T₀, |v j|
  conv_lhs => rw [hsplitS, Finset.sum_union hdisjST]
  conv_rhs => rw [hsplitT, Finset.sum_union hdisjTS]
  linarith

/-- **BGIKS '08 Theorem 10 (`NSP-1` with Strict `ε < 1 / 6` Guard, `doi:10.1109/ALLERTON.2008.4797639`):**
Every `(2 * k, (1 - ε) * |D|)`-unbalanced bipartite vertex expander `Γ : L → D → R` with `0 < |D|`,
`0 ≤ ε`, and **strictly `ε < 1 / 6`** satisfies the signed `ℓ₁`-nullspace property of order `k`
with contraction constant `ρ = 2 * ε / (1 - 4 * ε) < 1`. -/
theorem bgiks08_expander_signed_l1_nsp {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [DecidableEq L] [DecidableEq R]
    {Γ : L → D → R} {k : Nat} {ε : ℚ}
    (hD : 0 < Fintype.card D) (hε0 : 0 ≤ ε) (hε16 : ε < 1 / 6)
    (hexp : IsVertexExpander Γ (2 * k) ((1 - ε) * (Fintype.card D : ℚ))) :
    HasSignedL1NSP (expanderMatrix Γ) k (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) ∧
    0 ≤ (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) ∧
    (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) < 1 := by
  have hε_r0 : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε0
  have hε_r16 : (ε : ℝ) < 1 / 6 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hε16
  have hden_pos : (0 : ℝ) < 1 - 4 * (ε : ℝ) := by linarith
  have hrho_nn : 0 ≤ 2 * (ε : ℝ) / (1 - 4 * (ε : ℝ)) := div_nonneg (by linarith) hden_pos.le
  have hrho_lt1 : 2 * (ε : ℝ) / (1 - 4 * (ε : ℝ)) < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  refine ⟨?_, hrho_nn, hrho_lt1⟩
  intro v hv S hSk
  by_cases hLk : Fintype.card L ≤ k
  · have hv_sp : IsKSparse v (2 * k) := by
      unfold IsKSparse supportSet
      exact le_trans (Finset.card_le_univ _) (by omega)
    have hrip := (bgiks08_expander_rip1 hε0 hexp v hv_sp).1
    rw [hv] at hrip
    have hzero : l1Norm (0 : R → ℝ) = 0 := by simp [l1Norm]
    rw [hzero] at hrip
    have hc_pos : 0 < (1 - 2 * (ε : ℝ)) * (Fintype.card D : ℝ) :=
      mul_pos (by linarith) (Nat.cast_pos.mpr hD)
    have hmul0 : (1 - 2 * (ε : ℝ)) * (Fintype.card D : ℝ) * l1Norm v ≤
        ((1 - 2 * (ε : ℝ)) * (Fintype.card D : ℝ)) * 0 := by
      simpa using hrip
    have hv_le0 : l1Norm v ≤ 0 := le_of_mul_le_mul_left hmul0 hc_pos
    have hv0 : l1Norm v = 0 := le_antisymm hv_le0 (l1Norm_nonneg v)
    have hv_eq0 : v = 0 := (l1Norm_eq_zero_iff v).mp hv0
    simp [hv_eq0]
  · have hkl : k < Fintype.card L := Nat.lt_of_not_le hLk
    by_cases hk0 : k = 0
    · subst hk0
      have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hSk)
      subst hSe
      simp only [Finset.sum_empty]
      exact mul_nonneg hrho_nn (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      classical
      let ls := sortByDesc (fun a => |v a|) (Finset.univ : Finset L).toList
      have hperm : ls.Perm (Finset.univ : Finset L).toList :=
        sortByDesc_perm (fun a => |v a|) (Finset.univ : Finset L).toList
      have hnodup : ls.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
      have hls_all : ∀ j : L, j ∈ ls := fun j =>
        (hperm.mem_iff).mpr (Finset.mem_toList.mpr (Finset.mem_univ j))
      have hpair : ls.Pairwise (fun a b => |v b| ≤ |v a|) :=
        sortByDesc_pairwise (fun a => |v a|) (Finset.univ : Finset L).toList
      have hlen_eq : ls.length = Fintype.card L := by
        rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
      let T0 := listSliceFinset ls 0 k
      let T : Nat → Finset L := fun ℓ => listSliceFinset ls (ℓ * k) k
      have hT0_eq : T 0 = T0 := by simp [T, T0]
      have hT0_card : T0.card = k := listSliceFinset_card_eq ls hnodup 0 k (by omega)
      let M := (ls.length + k - 1) / k
      have hM_pos : 1 ≤ M := by
        dsimp [M]
        exact Nat.div_pos (by omega) hk1
      have hM_cov : ∀ i : Fin ls.length,
          ∃ ℓ ∈ Finset.range M, i.1 ∈ Finset.Ico (ℓ * k) (ℓ * k + k) := by
        intro i
        have hi_lt_succ : i.1 < i.1 / k * k + k := by
          have h := Nat.lt_mul_div_succ i.1 hk1
          rw [Nat.mul_add, mul_one, Nat.mul_comm k _] at h
          exact h
        refine ⟨i.1 / k, Finset.mem_range.mpr ?_,
          Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self i.1 k, hi_lt_succ⟩⟩
        have h1 : i.1 < ls.length := i.isLt
        have hlt_eq : i.1 / k + 1 = (i.1 + k) / k := (Nat.add_div_right i.1 hk1).symm
        have hle_div : (i.1 + k) / k ≤ (ls.length + k - 1) / k :=
          Nat.div_le_div_right (by omega)
        dsimp [M]
        omega
      have hT_full_prev : ∀ ℓ : Nat, 1 ≤ ℓ → ℓ < M → (T (ℓ - 1)).card = k := by
        intro ℓ hℓ1 hℓM
        refine listSliceFinset_card_eq ls hnodup ((ℓ - 1) * k) k ?_
        have hsucc : ℓ + 1 ≤ M := Nat.succ_le_of_lt hℓM
        have hmul1 : (ℓ + 1) * k ≤ M * k := Nat.mul_le_mul_right k hsucc
        have hmul2 : M * k ≤ ls.length + k - 1 := Nat.div_mul_le_self (ls.length + k - 1) k
        have hmul3 : (ℓ - 1) * k + k = ℓ * k := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ1
          simp [Nat.add_mul]
        rw [Nat.succ_mul] at hmul1
        omega
      have hT_union : (Finset.range M).biUnion T = Finset.univ := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
        rcases List.mem_iff_getElem.mp (hls_all j) with ⟨i, hi, rfl⟩
        rcases hM_cov ⟨i, hi⟩ with ⟨ℓ, hℓM, hi_ico⟩
        refine ⟨ℓ, Finset.mem_range.mp hℓM, Finset.mem_image.mpr ⟨⟨i, hi⟩, ?_, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hi_ico⟩
      have hT_compl : Finset.univ \ T0 = (Finset.Ico 1 M).biUnion T := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ico]
        constructor
        · intro hj_not
          have hj_u : j ∈ (Finset.range M).biUnion T := by rw [hT_union]; exact Finset.mem_univ j
          rcases Finset.mem_biUnion.mp hj_u with ⟨ℓ, hℓM, hjℓ⟩
          have hℓ0 : ℓ ≠ 0 := by
            intro h0; subst h0; rw [hT0_eq] at hjℓ; exact hj_not hjℓ
          exact ⟨ℓ, ⟨Nat.pos_of_ne_zero hℓ0, Finset.mem_range.mp hℓM⟩, hjℓ⟩
        · rintro ⟨ℓ, ⟨hℓ1, _⟩, hjℓ⟩ hj0
          have hdisj := listSliceFinset_disjoint ls hnodup k 0 ℓ hk1 (by omega)
          rw [Nat.zero_mul] at hdisj
          exact Finset.disjoint_left.mp hdisj hj0 hjℓ
      have hT_disj : ∀ ℓ₁ ∈ Finset.Ico 1 M, ∀ ℓ₂ ∈ Finset.Ico 1 M, ℓ₁ ≠ ℓ₂ → Disjoint (T ℓ₁) (T ℓ₂) :=
        fun ℓ₁ _ ℓ₂ _ hne => listSliceFinset_disjoint ls hnodup k ℓ₁ ℓ₂ hk1 hne
      let A_edge : Nat → Finset (L × D) := fun ℓ =>
        (T ℓ ×ˢ (Finset.univ : Finset D)).filter fun p => Γ p.1 p.2 ∈ neighborSet Γ T0
      have hA_card : ∀ ℓ : Nat, 1 ≤ ℓ →
          ((A_edge ℓ).card : ℝ) ≤ 2 * (ε : ℝ) * (Fintype.card D : ℝ) * (k : ℝ) := by
        intro ℓ hℓ1
        let B_edge : Finset (L × D) :=
          (T ℓ ×ˢ (Finset.univ : Finset D)).filter fun p => Γ p.1 p.2 ∉ neighborSet Γ T0
        have hAB : (A_edge ℓ).card + B_edge.card = (T ℓ).card * Fintype.card D := by
          have hdisj : Disjoint (A_edge ℓ) B_edge := by
            rw [Finset.disjoint_left]; intro p ha hb
            simp only [A_edge, B_edge, Finset.mem_filter] at ha hb
            exact hb.2 ha.2
          have hunion : A_edge ℓ ∪ B_edge = T ℓ ×ˢ (Finset.univ : Finset D) := by
            ext p; simp only [A_edge, B_edge, Finset.mem_union, Finset.mem_filter]; tauto
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_product, Finset.card_univ]
        have hdisjT : Disjoint T0 (T ℓ) := by
          have hd := listSliceFinset_disjoint ls hnodup k 0 ℓ hk1 (by omega)
          simpa [T0, T] using hd
        have hcard_Tℓ : (T ℓ).card ≤ k := listSliceFinset_card_le ls (ℓ * k) k
        have hcard_union : (T0 ∪ T ℓ).card ≤ 2 * k := by
          rw [Finset.card_union_of_disjoint hdisjT, hT0_card]; omega
        have hexp_u := hexp (T0 ∪ T ℓ) hcard_union
        rw [Finset.card_union_of_disjoint hdisjT, hT0_card] at hexp_u
        have hsub_diff : neighborSet Γ (T0 ∪ T ℓ) \ neighborSet Γ T0 ⊆
            B_edge.image (fun p => Γ p.1 p.2) := by
          intro r hr
          rcases Finset.mem_sdiff.mp hr with ⟨hrU, hr0⟩
          rcases (mem_neighborSet_iff Γ (T0 ∪ T ℓ) r).mp hrU with ⟨j, hjU, d, rfl⟩
          rcases Finset.mem_union.mp hjU with hj0 | hjℓ
          · exact absurd ((mem_neighborSet_iff Γ T0 (Γ j d)).mpr ⟨j, hj0, d, rfl⟩) hr0
          · exact Finset.mem_image.mpr ⟨(j, d), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hjℓ, Finset.mem_univ d⟩, hr0⟩, rfl⟩
        have hN0_le : (neighborSet Γ T0).card ≤ k * Fintype.card D := by
          simpa [hT0_card] using card_neighborSet_le Γ T0
        have hq : ((A_edge ℓ).card : ℚ) ≤ ε * (Fintype.card D : ℚ) * ((k + (T ℓ).card : Nat) : ℚ) := by
          have h1 : ((neighborSet Γ (T0 ∪ T ℓ)).card : ℚ) ≤
              ((neighborSet Γ T0).card : ℚ) + (B_edge.card : ℚ) := by
            have hnat : (neighborSet Γ (T0 ∪ T ℓ)).card ≤ (neighborSet Γ T0).card + B_edge.card := by
              have hsub0 : neighborSet Γ T0 ⊆ neighborSet Γ (T0 ∪ T ℓ) :=
                neighborSet_mono Γ Finset.subset_union_left
              have hle1 : (neighborSet Γ (T0 ∪ T ℓ) \ neighborSet Γ T0).card ≤ B_edge.card :=
                le_trans (Finset.card_le_card hsub_diff) Finset.card_image_le
              have hsum := Finset.card_sdiff_add_card_eq_card hsub0
              omega
            exact_mod_cast hnat
          have h2 : ((neighborSet Γ T0).card : ℚ) ≤ (k : ℚ) * (Fintype.card D : ℚ) := by
            exact_mod_cast hN0_le
          have h3 : ((A_edge ℓ).card : ℚ) + (B_edge.card : ℚ) =
              ((T ℓ).card : ℚ) * (Fintype.card D : ℚ) := by exact_mod_cast hAB
          push_cast at hexp_u ⊢
          linarith
        have hq2 : ((A_edge ℓ).card : ℚ) ≤ 2 * ε * (Fintype.card D : ℚ) * (k : ℚ) := by
          have hk_le : ((k + (T ℓ).card : Nat) : ℚ) ≤ (2 * k : ℚ) := by
            have : k + (T ℓ).card ≤ 2 * k := by omega
            exact_mod_cast this
          have hmul : ε * (Fintype.card D : ℚ) * ((k + (T ℓ).card : Nat) : ℚ) ≤
              ε * (Fintype.card D : ℚ) * (2 * (k : ℚ)) :=
            mul_le_mul_of_nonneg_left hk_le (mul_nonneg hε0 (Nat.cast_nonneg _))
          linarith
        exact_mod_cast hq2
      have hblock_dom : ∀ ℓ ∈ Finset.Ico 1 M,
          ∑ p ∈ A_edge ℓ, |v p.1| ≤ 2 * (ε : ℝ) * (Fintype.card D : ℝ) * ∑ u ∈ T (ℓ - 1), |v u| := by
        intro ℓ hℓ
        have hℓ1 : 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
        have hℓM : ℓ < M := (Finset.mem_Ico.mp hℓ).2
        have hprev_card : (T (ℓ - 1)).card = k := hT_full_prev ℓ hℓ1 hℓM
        have hpt : ∀ p ∈ A_edge ℓ, (k : ℝ) * |v p.1| ≤ ∑ u ∈ T (ℓ - 1), |v u| := by
          intro p hp
          have hpT : p.1 ∈ T ℓ := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          rcases Finset.mem_image.mp hpT with ⟨ip, hip, hip_eq⟩
          have hip_lo : ℓ * k ≤ ip.1 := (Finset.mem_filter.mp hip).2.1
          have hle_each : ∀ u ∈ T (ℓ - 1), |v p.1| ≤ |v u| := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨iu, hiu, rfl⟩
            have hiu_hi : iu.1 < (ℓ - 1) * k + k := (Finset.mem_filter.mp hiu).2.2
            have hmul : (ℓ - 1) * k + k = ℓ * k := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ1
              simp [Nat.add_mul]
            rw [← hip_eq]
            exact pairwise_le_of_fin (fun a => |v a|) ls hpair iu ip (by simp only [Fin.le_def]; omega)
          calc (k : ℝ) * |v p.1|
              = ∑ _u ∈ T (ℓ - 1), |v p.1| := by
                rw [Finset.sum_const, hprev_card, nsmul_eq_mul]
            _ ≤ ∑ u ∈ T (ℓ - 1), |v u| := Finset.sum_le_sum hle_each
        have hmul_k : (k : ℝ) * ∑ p ∈ A_edge ℓ, |v p.1| ≤
            (k : ℝ) * (2 * (ε : ℝ) * (Fintype.card D : ℝ) * ∑ u ∈ T (ℓ - 1), |v u|) := by
          calc (k : ℝ) * ∑ p ∈ A_edge ℓ, |v p.1|
              = ∑ p ∈ A_edge ℓ, (k : ℝ) * |v p.1| := Finset.mul_sum _ _ _
            _ ≤ ∑ _p ∈ A_edge ℓ, ∑ u ∈ T (ℓ - 1), |v u| := Finset.sum_le_sum hpt
            _ = ((A_edge ℓ).card : ℝ) * ∑ u ∈ T (ℓ - 1), |v u| := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (ε : ℝ) * (Fintype.card D : ℝ) * (k : ℝ)) * ∑ u ∈ T (ℓ - 1), |v u| :=
                mul_le_mul_of_nonneg_right (hA_card ℓ hℓ1)
                  (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            _ = (k : ℝ) * (2 * (ε : ℝ) * (Fintype.card D : ℝ) * ∑ u ∈ T (ℓ - 1), |v u|) := by ring
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        exact le_of_mul_le_mul_left hmul_k hk_pos
      -- Relate `expanderMulVec Γ (restrictVec v T0)` to `expanderMulVec Γ (restrictVec v (univ \ T0))`.
      have hzero_vec : ∀ r : R, expanderMulVec Γ (restrictVec v T0) r +
          expanderMulVec Γ (restrictVec v (Finset.univ \ T0)) r = 0 := by
        intro r
        have hsum : expanderMulVec Γ (restrictVec v T0) r +
            expanderMulVec Γ (restrictVec v (Finset.univ \ T0)) r = expanderMulVec Γ v r := by
          unfold expanderMulVec
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs
          · exact restrictVec_add_compl v T0 j
          · simp
        rw [hsum, expanderMulVec_eq_matrixMulVec, hv]; rfl
      have hrip0 := (bgiks08_expander_rip1 hε0 hexp (restrictVec v T0)
        (le_trans (restrictVec_isKSparse v T0) (by rw [hT0_card]; omega))).1
      rw [← expanderMulVec_eq_matrixMulVec, l1Norm_restrictVec] at hrip0
      have hnorm0_eq : l1Norm (expanderMulVec Γ (restrictVec v T0)) =
          ∑ r ∈ neighborSet Γ T0, |expanderMulVec Γ (restrictVec v (Finset.univ \ T0)) r| := by
        unfold l1Norm
        rw [← Finset.sum_subset (Finset.subset_univ (neighborSet Γ T0))]
        · refine Finset.sum_congr rfl fun r _ => ?_
          have hneg : expanderMulVec Γ (restrictVec v T0) r =
              - expanderMulVec Γ (restrictVec v (Finset.univ \ T0)) r := by
            linarith [hzero_vec r]
          rw [hneg, abs_neg]
        · intro r _ hr
          have hzero_r := expanderMulVec_eq_zero_of_not_mem_neighborSet Γ (restrictVec v T0)
            (fun hmem => hr (neighborSet_mono Γ (fun j hj => by
              simp only [mem_supportSet_iff, restrictVec] at hj
              by_contra hnot
              simp [hnot] at hj) hmem))
          simp [hzero_r]
      have hupper_compl :
          ∑ r ∈ neighborSet Γ T0, |expanderMulVec Γ (restrictVec v (Finset.univ \ T0)) r| ≤
          ∑ ℓ ∈ Finset.Ico 1 M, ∑ p ∈ A_edge ℓ, |v p.1| := by
        have hstep1 : ∀ r ∈ neighborSet Γ T0,
            |expanderMulVec Γ (restrictVec v (Finset.univ \ T0)) r| ≤
            ∑ ℓ ∈ Finset.Ico 1 M, ∑ p ∈ A_edge ℓ, if Γ p.1 p.2 = r then |v p.1| else 0 := by
          intro r hr
          have heq_r : expanderMulVec Γ (restrictVec v (Finset.univ \ T0)) r =
              ∑ ℓ ∈ Finset.Ico 1 M, ∑ p ∈ A_edge ℓ, if Γ p.1 p.2 = r then v p.1 else 0 := by
            unfold expanderMulVec
            have hfilt_T : (∑ j : L, ∑ d : D, if Γ j d = r then restrictVec v (Finset.univ \ T0) j else 0) =
                ∑ j ∈ Finset.univ \ T0, ∑ d : D, if Γ j d = r then v j else 0 := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ T0))]
              · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun d _ => ?_
                simp [restrictVec, hj]
              · intro j _ hj; simp [restrictVec, hj]
            rw [hfilt_T, hT_compl, Finset.sum_biUnion hT_disj]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            have hbi : ∑ j ∈ T ℓ, ∑ d : D, (if Γ j d = r then v j else 0) =
                ∑ p ∈ T ℓ ×ˢ (Finset.univ : Finset D), if Γ p.1 p.2 = r then v p.1 else 0 := by
              rw [Finset.sum_product]
            rw [hbi, ← Finset.sum_subset (Finset.filter_subset
              (fun p : L × D => Γ p.1 p.2 ∈ neighborSet Γ T0) (T ℓ ×ˢ Finset.univ))]
            intro ⟨j, d⟩ hp hpA
            split_ifs with hh
            · exfalso
              apply hpA
              exact Finset.mem_filter.mpr ⟨hp, by rw [hh]; exact hr⟩
            · rfl
          rw [heq_r]
          calc |∑ ℓ ∈ Finset.Ico 1 M, ∑ p ∈ A_edge ℓ, if Γ p.1 p.2 = r then v p.1 else 0|
              ≤ ∑ ℓ ∈ Finset.Ico 1 M, |∑ p ∈ A_edge ℓ, if Γ p.1 p.2 = r then v p.1 else 0| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ ℓ ∈ Finset.Ico 1 M, ∑ p ∈ A_edge ℓ, |if Γ p.1 p.2 = r then v p.1 else 0| :=
                Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
            _ = ∑ ℓ ∈ Finset.Ico 1 M, ∑ p ∈ A_edge ℓ, if Γ p.1 p.2 = r then |v p.1| else 0 := by
                refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun p _ => ?_
                split_ifs <;> simp
        calc ∑ r ∈ neighborSet Γ T0, |expanderMulVec Γ (restrictVec v (Finset.univ \ T0)) r|
            ≤ ∑ r ∈ neighborSet Γ T0, ∑ ℓ ∈ Finset.Ico 1 M, ∑ p ∈ A_edge ℓ,
                if Γ p.1 p.2 = r then |v p.1| else 0 := Finset.sum_le_sum hstep1
          _ = ∑ ℓ ∈ Finset.Ico 1 M, ∑ r ∈ neighborSet Γ T0, ∑ p ∈ A_edge ℓ,
                if Γ p.1 p.2 = r then |v p.1| else 0 := Finset.sum_comm
          _ = ∑ ℓ ∈ Finset.Ico 1 M, ∑ p ∈ A_edge ℓ, |v p.1| := by
                refine Finset.sum_congr rfl fun ℓ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p hp => ?_
                have hp_mem : Γ p.1 p.2 ∈ neighborSet Γ T0 := (Finset.mem_filter.mp hp).2
                rw [Finset.sum_eq_single (Γ p.1 p.2)]
                · simp
                · intro r _ hne; simp [hne.symm]
                · intro hnot; exact absurd hp_mem hnot
      have hsum_blocks :
          ∑ ℓ ∈ Finset.Ico 1 M, 2 * (ε : ℝ) * (Fintype.card D : ℝ) * ∑ u ∈ T (ℓ - 1), |v u| ≤
          2 * (ε : ℝ) * (Fintype.card D : ℝ) * l1Norm v := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (Nat.cast_nonneg _))
        have hshift : ∑ ℓ ∈ Finset.Ico 1 M, ∑ u ∈ T (ℓ - 1), |v u| =
            ∑ m ∈ Finset.range (M - 1), ∑ u ∈ T m, |v u| := by
          refine Finset.sum_bij (fun ℓ _ => ℓ - 1) ?_ ?_ ?_ ?_
          · intro ℓ hℓ; rw [Finset.mem_range]; have := Finset.mem_Ico.mp hℓ; omega
          · intro a ha b hb hab; have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega
          · intro m hm; rw [Finset.mem_range] at hm
            refine ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        have hsub : Finset.range (M - 1) ⊆ Finset.range M := Finset.range_mono (Nat.sub_le M 1)
        have hdisj_all : ∀ a ∈ Finset.range M, ∀ b ∈ Finset.range M, a ≠ b → Disjoint (T a) (T b) :=
          fun a _ b _ hne => listSliceFinset_disjoint ls hnodup k a b hk1 hne
        calc ∑ ℓ ∈ Finset.Ico 1 M, ∑ u ∈ T (ℓ - 1), |v u|
            = ∑ m ∈ Finset.range (M - 1), ∑ u ∈ T m, |v u| := hshift
          _ ≤ ∑ m ∈ Finset.range M, ∑ u ∈ T m, |v u| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _
          _ = ∑ u ∈ (Finset.range M).biUnion T, |v u| := (Finset.sum_biUnion hdisj_all).symm
          _ = l1Norm v := by rw [hT_union]; rfl
      have hchain : (1 - 2 * (ε : ℝ)) * (Fintype.card D : ℝ) * (∑ j ∈ T0, |v j|) ≤
          2 * (ε : ℝ) * (Fintype.card D : ℝ) * l1Norm v := by
        refine le_trans hrip0 ?_
        rw [hnorm0_eq]
        exact le_trans hupper_compl (le_trans (Finset.sum_le_sum hblock_dom) hsum_blocks)
      have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.mpr hD
      have hdivD : (1 - 2 * (ε : ℝ)) * (∑ j ∈ T0, |v j|) ≤ 2 * (ε : ℝ) * l1Norm v := by
        have hmul : (Fintype.card D : ℝ) * ((1 - 2 * (ε : ℝ)) * (∑ j ∈ T0, |v j|)) ≤
            (Fintype.card D : ℝ) * (2 * (ε : ℝ) * l1Norm v) := by linarith
        exact le_of_mul_le_mul_left hmul hD_pos
      rw [l1Norm_eq_sum_add_compl v T0] at hdivD
      have hT0_nsp : (∑ j ∈ T0, |v j|) ≤
          (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) * (∑ j ∈ Finset.univ \ T0, |v j|) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        linarith
      have hdom := topK_sum_abs_ge v ls hnodup hls_all hpair k (by omega) S hSk
      have hcompl_le : (∑ j ∈ Finset.univ \ T0, |v j|) ≤ ∑ j ∈ Finset.univ \ S, |v j| := by
        have h1 := l1Norm_eq_sum_add_compl v T0
        have h2 := l1Norm_eq_sum_add_compl v S
        linarith
      exact le_trans hdom (le_trans hT0_nsp (mul_le_mul_of_nonneg_left hcompl_le hrho_nn))

/-- **BGIKS '08 `ℓ₁`-Basis-Pursuit Recovery Theorem:**
If `A` satisfies `HasSignedL1NSP A k ρ` with `0 ≤ ρ < 1`, then every `xhat` satisfying
`A xhat = A x` and `‖xhat‖₁ ≤ ‖x‖₁` obeys `‖xhat - x‖₁ ≤ (2 * (1 + ρ) / (1 - ρ)) * ‖x_{S^c}‖₁`
for every `S` of size `≤ k` (and exact recovery `xhat = x` when `x` is `k`-sparse). -/
theorem bgiks08_l1_basis_pursuit_recovery {L R : Type} [Fintype L] [DecidableEq L]
    {A : R → L → ℝ} {k : Nat} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hnsp : HasSignedL1NSP A k ρ)
    {x xhat : L → ℝ} (hAx : matrixMulVec A xhat = matrixMulVec A x) (hl1 : l1Norm xhat ≤ l1Norm x)
    {S : Finset L} (hSk : S.card ≤ k) :
    l1Norm (fun j => xhat j - x j) ≤ (2 * (1 + ρ) / (1 - ρ)) * (∑ j ∈ Finset.univ \ S, |x j|) := by
  let v : L → ℝ := fun j => xhat j - x j
  have hv_ker : matrixMulVec A v = 0 := by
    have hsub : matrixMulVec A v = fun i => matrixMulVec A xhat i - matrixMulVec A x i :=
      matrixMulVec_sub A xhat x
    rw [hsub, hAx]
    funext i; simp
  have hv_nsp := hnsp v hv_ker S hSk
  have hxhat_eq : ∀ j : L, xhat j = x j + v j := fun j => by dsimp [v]; ring
  have hS_tri : (∑ j ∈ S, |x j|) - (∑ j ∈ S, |v j|) ≤ ∑ j ∈ S, |xhat j| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := abs_add_le (xhat j) (-v j)
    have h2 : xhat j + -v j = x j := by rw [hxhat_eq j]; ring
    rw [h2, abs_neg] at h1
    linarith
  have hSc_tri : (∑ j ∈ Finset.univ \ S, |v j|) - (∑ j ∈ Finset.univ \ S, |x j|) ≤
      ∑ j ∈ Finset.univ \ S, |xhat j| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := abs_add_le (xhat j) (-x j)
    have h2 : xhat j + -x j = v j := by rw [hxhat_eq j]; ring
    rw [h2, abs_neg] at h1
    linarith
  have hsplit_x := l1Norm_eq_sum_add_compl x S
  have hsplit_xh := l1Norm_eq_sum_add_compl xhat S
  have hv_compl : (1 - ρ) * (∑ j ∈ Finset.univ \ S, |v j|) ≤ 2 * (∑ j ∈ Finset.univ \ S, |x j|) := by
    linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hv_compl_div : (∑ j ∈ Finset.univ \ S, |v j|) ≤ (2 / (1 - ρ)) * (∑ j ∈ Finset.univ \ S, |x j|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1ρ]
    linarith
  have hv_tot : l1Norm v ≤ (1 + ρ) * (∑ j ∈ Finset.univ \ S, |v j|) := by
    rw [l1Norm_eq_sum_add_compl v S]
    linarith
  calc l1Norm v ≤ (1 + ρ) * (∑ j ∈ Finset.univ \ S, |v j|) := hv_tot
    _ ≤ (1 + ρ) * ((2 / (1 - ρ)) * (∑ j ∈ Finset.univ \ S, |x j|)) :=
        mul_le_mul_of_nonneg_left hv_compl_div (by linarith)
    _ = (2 * (1 + ρ) / (1 - ρ)) * (∑ j ∈ Finset.univ \ S, |x j|) := by ring

/-- **Algebraic Identity for `ε = 1 / 6` Guard & Recovery Constant:**
At `ε = 1 / 6`, `ρ = 2 * ε / (1 - 4 * ε) = 1`; strictly `ε < 1 / 6` is necessary and sufficient
for `ρ < 1` on `0 ≤ ε < 1 / 4`, and gives `2 * (1 + ρ) / (1 - ρ) = 2 * (1 - 2 * ε) / (1 - 6 * ε)`. -/
theorem bgiks_rho_eq_one_at_one_sixth :
    (2 * ((1 : ℚ) / 6) / (1 - 4 * ((1 : ℚ) / 6)) = 1) ∧
    (∀ ε : ℚ, 0 ≤ ε → ε < 1 / 4 → (2 * ε / (1 - 4 * ε) < 1 ↔ ε < 1 / 6)) ∧
    (∀ ε : ℝ, ε < 1 / 6 →
      2 * (1 + 2 * ε / (1 - 4 * ε)) / (1 - 2 * ε / (1 - 4 * ε)) = 2 * (1 - 2 * ε) / (1 - 6 * ε)) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro ε _ h14
    have hden : (0 : ℚ) < 1 - 4 * ε := by linarith
    rw [div_lt_one hden]
    constructor <;> intro h <;> linarith
  · intro ε h16
    have h14 : 1 - 4 * ε ≠ 0 := by linarith
    have h16' : 1 - 6 * ε ≠ 0 := by linarith
    have hnum : 1 + 2 * ε / (1 - 4 * ε) = (1 - 2 * ε) / (1 - 4 * ε) := by
      rw [eq_div_iff h14, add_mul, one_mul, div_mul_cancel₀ _ h14]; ring
    have hden : 1 - 2 * ε / (1 - 4 * ε) = (1 - 6 * ε) / (1 - 4 * ε) := by
      rw [eq_div_iff h14, sub_mul, one_mul, div_mul_cancel₀ _ h14]; ring
    rw [hnum, hden, div_eq_iff (div_ne_zero h16' h14), ← mul_div_assoc, ← mul_div_assoc,
      div_mul_cancel₀ _ h16']

/-- Explicit `6 × 7` counterexample matrix for the `ε = 1 / 6` boundary: column `0` is all `1`s
and column `j + 1` (`j < 6`) is `6 * e_j`. -/
def counterexampleMat1Sixth : Fin 6 → Fin 7 → ℝ :=
  fun i j => if j.1 = 0 then 1 else if j.1 = i.1 + 1 then 6 else 0

/-- `counterexampleMat1Sixth` satisfies exact `2`-`RIP-1` with `ε = 1 / 6` and `d = 6`:
`(1 - 2 * (1 / 6)) * 6 * ‖z‖₁ = 4 * ‖z‖₁ ≤ ‖A z‖₁ ≤ 6 * ‖z‖₁` for every `2`-sparse `z`. -/
theorem counterexampleMat1Sixth_rip1 :
    HasRIP1 counterexampleMat1Sixth 2 (1 / 6 : ℝ) 6 := by
  intro z hz
  have hupp : l1Norm (matrixMulVec counterexampleMat1Sixth z) ≤ 6 * l1Norm z := by
    unfold l1Norm matrixMulVec counterexampleMat1Sixth
    calc ∑ i : Fin 6, |∑ j : Fin 7, (if j.1 = 0 then 1 else if j.1 = i.1 + 1 then 6 else 0) * z j|
        ≤ ∑ i : Fin 6, ∑ j : Fin 7, |(if j.1 = 0 then 1 else if j.1 = i.1 + 1 then 6 else 0) * z j| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 7, ∑ i : Fin 6, (if j.1 = 0 then 1 else if j.1 = i.1 + 1 then (6 : ℝ) else 0) * |z j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp [abs_mul]
      _ = ∑ j : Fin 7, 6 * |z j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          fin_cases j <;> simp [Fin.sum_univ_succ]
      _ = 6 * ∑ j : Fin 7, |z j| := (Finset.mul_sum _ _ _).symm
  refine ⟨?_, hupp⟩
  by_cases hz0 : z 0 = 0
  · have heq : l1Norm (matrixMulVec counterexampleMat1Sixth z) = 6 * l1Norm z := by
      unfold l1Norm matrixMulVec counterexampleMat1Sixth
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp [hz0]
      ring
    linarith [l1Norm_nonneg z]
  · have hsup0 : (0 : Fin 7) ∈ supportSet z := (mem_supportSet_iff z 0).mpr hz0
    have hother : ∃ j₀ : Fin 7, j₀ ≠ 0 ∧ ∀ j : Fin 7, j ≠ 0 → j ≠ j₀ → z j = 0 := by
      let S' := (supportSet z).erase 0
      have hcard : S'.card ≤ 1 := by
        have h1 : S'.card + 1 = (supportSet z).card := Finset.card_erase_add_one hsup0
        have h2 : (supportSet z).card ≤ 2 := hz
        omega
      by_cases hne : S'.Nonempty
      · rcases Finset.card_eq_one.mp (le_antisymm hcard hne.card_pos) with ⟨j₀, hj₀⟩
        refine ⟨j₀, fun h0 => ?_, fun j hj0 hjj0 => ?_⟩
        · have hmem0 : (0 : Fin 7) ∈ S' := by rw [hj₀, h0]; exact Finset.mem_singleton_self 0
          exact (Finset.mem_erase.mp hmem0).1 rfl
        · by_contra hzj
          have hjS : j ∈ S' := Finset.mem_erase.mpr ⟨hj0, (mem_supportSet_iff z j).mpr hzj⟩
          rw [hj₀, Finset.mem_singleton] at hjS
          exact hjj0 hjS
      · refine ⟨⟨1, by decide⟩, by decide, fun j hj0 _ => ?_⟩
        by_contra hzj
        exact hne ⟨j, Finset.mem_erase.mpr ⟨hj0, (mem_supportSet_iff z j).mpr hzj⟩⟩
    rcases hother with ⟨j₀, hj₀_ne, hj_zero⟩
    have hj₀_ge : 1 ≤ j₀.1 := Nat.pos_of_ne_zero fun h => hj₀_ne (Fin.ext h)
    let i₀ : Fin 6 := ⟨j₀.1 - 1, by omega⟩
    have hrest_zero : ∀ j : Fin 7, j ≠ 0 → j ≠ j₀ → z j = 0 := hj_zero
    have hl1_z : l1Norm z = |z 0| + |z j₀| := by
      unfold l1Norm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩)]
      have h0rest : ∑ x ∈ (Finset.univ.erase (0 : Fin 7)).erase j₀, |z x| = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have h1 := Finset.mem_erase.mp hj
          have h2 := Finset.mem_erase.mp h1.2
          simp [hrest_zero j h2.1 h1.1]
      rw [h0rest, add_zero]
    have hAx_i₀ : matrixMulVec counterexampleMat1Sixth z i₀ = z 0 + 6 * z j₀ := by
      unfold matrixMulVec counterexampleMat1Sixth
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩)]
      have h0rest : ∑ x ∈ (Finset.univ.erase (0 : Fin 7)).erase j₀,
          (if x.1 = 0 then (1 : ℝ) else if x.1 = i₀.1 + 1 then 6 else 0) * z x = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have h1 := Finset.mem_erase.mp hj
          have h2 := Finset.mem_erase.mp h1.2
          simp [hrest_zero j h2.1 h1.1]
      have hi0eq : j₀.1 = i₀.1 + 1 := by dsimp [i₀]; omega
      rw [h0rest, add_zero]
      simp [hi0eq]
    have hAx_other : ∀ i : Fin 6, i ≠ i₀ → matrixMulVec counterexampleMat1Sixth z i = z 0 := by
      intro i hi
      unfold matrixMulVec counterexampleMat1Sixth
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩)]
      have h0rest : ∑ x ∈ (Finset.univ.erase (0 : Fin 7)).erase j₀,
          (if x.1 = 0 then (1 : ℝ) else if x.1 = i.1 + 1 then 6 else 0) * z x = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have h1 := Finset.mem_erase.mp hj
          have h2 := Finset.mem_erase.mp h1.2
          simp [hrest_zero j h2.1 h1.1]
      have hj₀_vne : j₀.1 ≠ 0 := by omega
      have hne_i : j₀.1 ≠ i.1 + 1 := fun h => hi (Fin.ext (by dsimp [i₀]; omega))
      rw [h0rest, add_zero]
      simp [hj₀_vne, hne_i]
    have hAx_l1 : l1Norm (matrixMulVec counterexampleMat1Sixth z) = |z 0 + 6 * z j₀| + 5 * |z 0| := by
      unfold l1Norm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hAx_i₀]
      have hsum5 : ∑ i ∈ (Finset.univ : Finset (Fin 6)).erase i₀,
          |matrixMulVec counterexampleMat1Sixth z i| = 5 * |z 0| := by
        have hcongr : ∑ i ∈ (Finset.univ : Finset (Fin 6)).erase i₀,
            |matrixMulVec counterexampleMat1Sixth z i| =
            ∑ _i ∈ (Finset.univ : Finset (Fin 6)).erase i₀, |z 0| :=
          Finset.sum_congr rfl fun i hi => by rw [hAx_other i (Finset.mem_erase.mp hi).1]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [hsum5]
    have htri : 6 * |z j₀| - |z 0| ≤ |z 0 + 6 * z j₀| := by
      have h1 := abs_add_le (z 0 + 6 * z j₀) (-z 0)
      have h2 : z 0 + 6 * z j₀ + -z 0 = 6 * z j₀ := by ring
      rw [h2, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at h1
      linarith
    rw [hAx_l1, hl1_z]
    have hcoef : (1 - 2 * (1 / 6 : ℝ)) * 6 = 4 := by norm_num
    rw [hcoef]
    linarith [abs_nonneg (z 0), abs_nonneg (z j₀)]

/-- **Concrete Counterexample at `ε = 1 / 6`:**
`v = (6, -1, -1, -1, -1, -1, -1)` lies in `ker(counterexampleMat1Sixth)` and attains
`∑_{j ∈ {0}} |v j| = 1 * ∑_{j ∉ {0}} |v j|` (`ρ = 1`, violating `ρ < 1`), so `1`-sparse
`x = (6, 0, ..., 0)` and dense `xhat = (0, 1, 1, 1, 1, 1, 1)` satisfy `A xhat = A x`,
`‖xhat‖₁ = ‖x‖₁ = 6`, and `xhat ≠ x`. -/
theorem counterexampleMat1Sixth_nsp_fails_strict :
    let v : Fin 7 → ℝ := fun j => if j.1 = 0 then 6 else -1
    let x : Fin 7 → ℝ := fun j => if j.1 = 0 then 6 else 0
    let xhat : Fin 7 → ℝ := fun j => if j.1 = 0 then 0 else 1
    matrixMulVec counterexampleMat1Sixth v = 0 ∧
    (∑ j ∈ ({0} : Finset (Fin 7)), |v j|) = (∑ j ∈ Finset.univ \ ({0} : Finset (Fin 7)), |v j|) ∧
    ¬ HasSignedL1NSP counterexampleMat1Sixth 1 (99 / 100 : ℝ) ∧
    IsKSparse x 1 ∧
    matrixMulVec counterexampleMat1Sixth xhat = matrixMulVec counterexampleMat1Sixth x ∧
    l1Norm xhat = l1Norm x ∧
    xhat ≠ x := by
  intro v x xhat
  have hv_ker : matrixMulVec counterexampleMat1Sixth v = 0 := by
    funext i
    unfold matrixMulVec counterexampleMat1Sixth
    fin_cases i <;> simp [v, Fin.sum_univ_succ]
  have hbal : (∑ j ∈ ({0} : Finset (Fin 7)), |v j|) =
      (∑ j ∈ Finset.univ \ ({0} : Finset (Fin 7)), |v j|) := by
    simp [v, Fin.sum_univ_succ]
  have hnot_nsp : ¬ HasSignedL1NSP counterexampleMat1Sixth 1 (99 / 100 : ℝ) := by
    intro h
    have h0 := h v hv_ker {0} (by decide)
    rw [hbal] at h0
    have hpos : (∑ j ∈ Finset.univ \ ({0} : Finset (Fin 7)), |v j|) = 6 := by
      simp [v, Fin.sum_univ_succ]
    rw [hpos] at h0
    linarith
  have hx_sp : IsKSparse x 1 := by
    unfold IsKSparse supportSet
    have hsub : (Finset.univ.filter fun j : Fin 7 => x j ≠ 0) ⊆ {0} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x] at hj
      fin_cases j <;> simp_all
    exact le_trans (Finset.card_le_card hsub) (by decide)
  have hAx_eq : matrixMulVec counterexampleMat1Sixth xhat = matrixMulVec counterexampleMat1Sixth x := by
    funext i
    unfold matrixMulVec counterexampleMat1Sixth
    fin_cases i <;> simp [x, xhat, Fin.sum_univ_succ]
  have hl1_eq : l1Norm xhat = l1Norm x := by
    unfold l1Norm
    simp [x, xhat, Fin.sum_univ_succ]
  have hne : xhat ≠ x := by
    intro heq
    have h0 := congrFun heq 0
    simp [x, xhat] at h0
  exact ⟨hv_ker, hbal, hnot_nsp, hx_sp, hAx_eq, hl1_eq, hne⟩

end SignedNSPAndGuard

/-! ## Section 4: Explicit `𝔽₁₉` Quadratic Expander Witness -/

section F19QuadraticExpander

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Quadratic polynomial evaluation bipartite graph over a field `F`:
left vertices `F × F × F` (representing `a₀ + a₁ X + a₂ X²`), degree `F`, right vertices `F × F`. -/
def quadPolyGraph (F : Type) [Field F] : (F × F × F) → F → (F × F) :=
  fun p α => (α, p.1 + p.2.1 * α + p.2.2 * α ^ 2)

private noncomputable def quadPolyOfTriple {F : Type} [Field F] (p : F × F × F) : Polynomial F :=
  Polynomial.C p.1 + Polynomial.C p.2.1 * Polynomial.X + Polynomial.C p.2.2 * Polynomial.X ^ 2

private theorem quadPolyOfTriple_eval {F : Type} [Field F] (p : F × F × F) (α : F) :
    (quadPolyOfTriple p).eval α = p.1 + p.2.1 * α + p.2.2 * α ^ 2 := by
  unfold quadPolyOfTriple
  simp

private theorem quadPolyOfTriple_natDegree_le {F : Type} [Field F] (p : F × F × F) :
    (quadPolyOfTriple p).natDegree ≤ 2 := by
  unfold quadPolyOfTriple
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)

private theorem quadPolyOfTriple_injective {F : Type} [Field F] :
    Function.Injective (quadPolyOfTriple (F := F)) := by
  intro p q heq
  have h0 : (quadPolyOfTriple p).coeff 0 = (quadPolyOfTriple q).coeff 0 := by rw [heq]
  have h1 : (quadPolyOfTriple p).coeff 1 = (quadPolyOfTriple q).coeff 1 := by rw [heq]
  have h2 : (quadPolyOfTriple p).coeff 2 = (quadPolyOfTriple q).coeff 2 := by rw [heq]
  simp only [quadPolyOfTriple, Polynomial.coeff_add, Polynomial.coeff_C_zero,
    Polynomial.coeff_C_mul, mul_zero, add_zero, Polynomial.coeff_X_pow,
    OfNat.zero_ne_ofNat, ↓reduceIte, Polynomial.coeff_C_succ, Polynomial.coeff_X,
    mul_one, zero_add, Nat.reduceEqDiff] at h0 h1 h2
  rcases p with ⟨p0, p1, p2⟩
  rcases q with ⟨q0, q1, q2⟩
  dsimp only at h0 h1 h2
  rw [h0, h1, h2]

/-- Distinct quadratic triples over a field `F` collide in `quadPolyGraph F` at most `2` times. -/
theorem quadPolyGraph_collision_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p q : F × F × F} (hne : p ≠ q) :
    (Finset.univ.filter fun α : F => quadPolyGraph F p α = quadPolyGraph F q α).card ≤ 2 := by
  have hpoly_ne : quadPolyOfTriple p - quadPolyOfTriple q ≠ 0 :=
    sub_ne_zero.mpr fun h => hne (quadPolyOfTriple_injective h)
  have hdeg : (quadPolyOfTriple p - quadPolyOfTriple q).natDegree ≤ 2 :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (quadPolyOfTriple_natDegree_le p) (quadPolyOfTriple_natDegree_le q))
  have hsub : (Finset.univ.filter fun α : F => quadPolyGraph F p α = quadPolyGraph F q α) ⊆
      (quadPolyOfTriple p - quadPolyOfTriple q).roots.toFinset := by
    intro α hα
    have heq := (Finset.mem_filter.mp hα).2
    have hev : (quadPolyOfTriple p - quadPolyOfTriple q).eval α = 0 := by
      rw [Polynomial.eval_sub, quadPolyOfTriple_eval, quadPolyOfTriple_eval, sub_eq_zero]
      exact congrArg Prod.snd heq
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly_ne).mpr hev)
  calc (Finset.univ.filter fun α : F => quadPolyGraph F p α = quadPolyGraph F q α).card
      ≤ (quadPolyOfTriple p - quadPolyOfTriple q).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (quadPolyOfTriple p - quadPolyOfTriple q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (quadPolyOfTriple p - quadPolyOfTriple q).natDegree := Polynomial.card_roots' _
    _ ≤ 2 := hdeg

/-- General finite-field neighborhood bound for `quadPolyGraph F`:
`|S| * |F| ≤ |neighborSet (quadPolyGraph F) S| + |S| * (|S| - 1)`. -/
theorem quadPolyGraph_neighbor_card_ge {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset (F × F × F)) :
    S.card * Fintype.card F ≤ (neighborSet (quadPolyGraph F) S).card + S.card * (S.card - 1) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hp ih =>
      have hcard_ins : (insert p S).card = S.card + 1 := Finset.card_insert_of_notMem hp
      have hunion_n : neighborSet (quadPolyGraph F) (insert p S) =
          neighborSet (quadPolyGraph F) {p} ∪ neighborSet (quadPolyGraph F) S := by
        simp only [neighborSet, Finset.biUnion_insert, Finset.singleton_biUnion]
      have hp_card : (neighborSet (quadPolyGraph F) {p}).card = Fintype.card F := by
        simp only [neighborSet, Finset.singleton_biUnion]
        rw [Finset.card_image_of_injective]
        · exact Finset.card_univ
        · intro α β h; exact (Prod.mk.inj h).1
      have hinter_sub : neighborSet (quadPolyGraph F) {p} ∩ neighborSet (quadPolyGraph F) S ⊆
          S.biUnion fun q => (Finset.univ.filter fun α : F =>
            quadPolyGraph F p α = quadPolyGraph F q α).image (quadPolyGraph F p) := by
        intro r hr
        rcases Finset.mem_inter.mp hr with ⟨hrp, hrS⟩
        rcases (mem_neighborSet_iff (quadPolyGraph F) {p} r).mp hrp with ⟨p', hp', α, rfl⟩
        have hp'_eq : p' = p := Finset.mem_singleton.mp hp'
        rw [hp'_eq] at hrS ⊢
        rcases (mem_neighborSet_iff (quadPolyGraph F) S (quadPolyGraph F p α)).mp hrS with ⟨q, hqS, β, hqβ⟩
        have hαβ : α = β := (Prod.mk.inj hqβ).1.symm
        rw [← hαβ] at hqβ
        exact Finset.mem_biUnion.mpr ⟨q, hqS, Finset.mem_image.mpr
          ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqβ.symm⟩, rfl⟩⟩
      have hinter_le : (neighborSet (quadPolyGraph F) {p} ∩ neighborSet (quadPolyGraph F) S).card ≤
          2 * S.card := by
        calc (neighborSet (quadPolyGraph F) {p} ∩ neighborSet (quadPolyGraph F) S).card
            ≤ (S.biUnion fun q => (Finset.univ.filter fun α : F =>
                quadPolyGraph F p α = quadPolyGraph F q α).image (quadPolyGraph F p)).card :=
              Finset.card_le_card hinter_sub
          _ ≤ ∑ q ∈ S, ((Finset.univ.filter fun α : F =>
                quadPolyGraph F p α = quadPolyGraph F q α).image (quadPolyGraph F p)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ S, 2 := Finset.sum_le_sum fun q hq =>
              le_trans Finset.card_image_le (quadPolyGraph_collision_le (fun h => hp (h ▸ hq)))
          _ = 2 * S.card := by simp [mul_comm]
      have hcard_u : (neighborSet (quadPolyGraph F) {p}).card +
          (neighborSet (quadPolyGraph F) S).card =
          (neighborSet (quadPolyGraph F) (insert p S)).card +
          (neighborSet (quadPolyGraph F) {p} ∩ neighborSet (quadPolyGraph F) S).card := by
        rw [hunion_n]
        exact (Finset.card_union_add_card_inter _ _).symm
      have hquad : S.card * (S.card - 1) + 2 * S.card = (S.card + 1) * S.card := by
        cases h : S.card with
        | zero => simp
        | succ n => simp; ring
      rw [hcard_ins]
      have hadd1 : (S.card + 1) * S.card = (S.card + 1) * ((S.card + 1) - 1) := by simp
      have hmul_eq : (S.card + 1) * Fintype.card F = S.card * Fintype.card F + Fintype.card F := by
        ring
      omega

/-- Explicit `IsVertexExpander` bound for `quadPolyGraph F` up to size `K`. -/
theorem quadPolyGraph_isVertexExpander {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {K : Nat} (hK : K - 1 ≤ Fintype.card F) :
    IsVertexExpander (quadPolyGraph F) K ((Fintype.card F - (K - 1) : Nat) : ℚ) := by
  intro S hSK
  have h1 := quadPolyGraph_neighbor_card_ge (F := F) S
  have h2 : S.card * (S.card - 1) ≤ S.card * (K - 1) :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hSK 1)
  have h3 : (Fintype.card F - (K - 1)) * S.card ≤ (neighborSet (quadPolyGraph F) S).card := by
    have hsub_mul : (Fintype.card F - (K - 1)) * S.card + S.card * (K - 1) =
        S.card * Fintype.card F := by
      rw [mul_comm (Fintype.card F - (K - 1)), ← Nat.mul_add, Nat.sub_add_cancel hK]
    omega
  exact_mod_cast h3

/-- Explicit `𝔽₁₉` quadratic expander graph (`N = 19³ = 6859` left, `d = 19`, `m = 19² = 361` right). -/
abbrev f19QuadGraph := quadPolyGraph (ZMod 19)

/-- **Explicit `𝔽₁₉` Quadratic Expander Witness:**
For `k = 2` (`2 * k = 4`), `d = 19`, `ε = 3 / 19 < 1 / 6`, `f19QuadGraph`:
1. Is a `(4, 16)`-vertex expander (`16 = (1 - 3 / 19) * 19`);
2. Satisfies `4`-`RIP-1` with `13 * ‖x‖₁ ≤ ‖A x‖₁ ≤ 19 * ‖x‖₁`;
3. Satisfies signed `ℓ₁`-`NSP` of order `2` with constant `ρ = 6 / 7 < 1`;
4. Compresses `19³ = 6859`-dimensional signals to `19² = 361` measurements (`decide` checks);
5. Witnesses `4`-element expansion `|Γ(S₀)| ≥ 64 = 16 * 4` on `S₀ = {(0,0,0),(1,0,0),(0,1,0),(0,0,1)}`. -/
theorem f19_quad_expander_witness :
    IsVertexExpander f19QuadGraph (2 * 2) ((1 - (3 / 19 : ℚ)) * (Fintype.card (ZMod 19) : ℚ)) ∧
    HasRIP1 (expanderMatrix f19QuadGraph) 4 (3 / 19 : ℝ) 19 ∧
    HasSignedL1NSP (expanderMatrix f19QuadGraph) 2 (6 / 7 : ℝ) ∧
    ((3 : ℚ) / 19 < 1 / 6 ∧ 19 ^ 3 = 6859 ∧ 19 ^ 2 = 361 ∧ 361 < 6859) ∧
    (let S₀ : Finset (ZMod 19 × ZMod 19 × ZMod 19) :=
      {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)}
     S₀.card = 4 ∧ 64 ≤ (neighborSet f19QuadGraph S₀).card) := by
  have hcard19 : Fintype.card (ZMod 19) = 19 := ZMod.card 19
  have hexp_nat := quadPolyGraph_isVertexExpander (F := ZMod 19) (K := 2 * 2) (by rw [hcard19]; decide)
  have hexp : IsVertexExpander f19QuadGraph (2 * 2)
      ((1 - (3 / 19 : ℚ)) * (Fintype.card (ZMod 19) : ℚ)) := by
    have hEq : ((Fintype.card (ZMod 19) - (2 * 2 - 1) : Nat) : ℚ) =
        (1 - (3 / 19 : ℚ)) * (Fintype.card (ZMod 19) : ℚ) := by
      rw [hcard19]; norm_num
    rw [← hEq]
    exact hexp_nat
  have hrip := bgiks08_expander_rip1 (ε := (3 / 19 : ℚ)) (by norm_num) hexp
  have h19 : (Fintype.card (ZMod 19) : ℝ) = 19 := by exact_mod_cast hcard19
  have h319 : ((3 / 19 : ℚ) : ℝ) = (3 / 19 : ℝ) := by norm_num
  rw [h19, h319, show (2 * 2 : Nat) = 4 from rfl] at hrip
  have hnsp := (bgiks08_expander_signed_l1_nsp (Γ := f19QuadGraph) (k := 2) (ε := (3 / 19 : ℚ))
    (by rw [hcard19]; decide) (by norm_num) (by norm_num) hexp).1
  have h67 : (2 * ((3 / 19 : ℚ) : ℝ) / (1 - 4 * ((3 / 19 : ℚ) : ℝ))) = (6 / 7 : ℝ) := by norm_num
  rw [h67] at hnsp
  have hcard4 : ({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)} :
      Finset (ZMod 19 × ZMod 19 × ZMod 19)).card = 4 := by
    have hne1 : ((0, 0, 0) : ZMod 19 × ZMod 19 × ZMod 19) ∉
        ({(1, 0, 0), (0, 1, 0), (0, 0, 1)} : Finset _) := by
      simp [Prod.mk.injEq]
    have hne2 : ((1, 0, 0) : ZMod 19 × ZMod 19 × ZMod 19) ∉
        ({(0, 1, 0), (0, 0, 1)} : Finset _) := by
      simp [Prod.mk.injEq]
    have hne3 : ((0, 1, 0) : ZMod 19 × ZMod 19 × ZMod 19) ∉
        ({(0, 0, 1)} : Finset _) := by
      simp [Prod.mk.injEq]
    rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
      Finset.card_insert_of_notMem hne3, Finset.card_singleton]
  have hS₀ : let S₀ : Finset (ZMod 19 × ZMod 19 × ZMod 19) :=
      {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)}
      S₀.card = 4 ∧ 64 ≤ (neighborSet f19QuadGraph S₀).card := by
    refine ⟨hcard4, ?_⟩
    have h4 := hexp {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)} (by rw [hcard4])
    rw [hcard4, hcard19] at h4
    have hq : (64 : ℚ) ≤ ((neighborSet f19QuadGraph {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)}).card : ℚ) := by
      linarith
    exact_mod_cast hq
  exact ⟨hexp, hrip, hnsp, ⟨by norm_num, by decide, by decide, by decide⟩, hS₀⟩

end F19QuadraticExpander

/-! ## Section 5: Elementary `0–1` `ℓ₂`-`RIP` `Ω(k²)` Obstruction, `n * d_min ≥ k * m` Guard, & Contrasts -/

section ZeroOneL2RIPObstruction

/-- Restricted Isometry Property in `ℓ₂` (`HasRIP2 A k δ s`): every `k`-sparse `x` satisfies
`(1 - δ) * s * ‖x‖₂² ≤ ‖A x‖₂² ≤ (1 + δ) * s * ‖x‖₂²`. -/
def HasRIP2 {m n : Nat} (A : Fin m → Fin n → ℝ) (k : Nat) (δ s : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, IsKSparse x k →
    (1 - δ) * s * l2NormSq x ≤ l2NormSq (matrixMulVec A x) ∧
    l2NormSq (matrixMulVec A x) ≤ (1 + δ) * s * l2NormSq x

/-- Predicate asserting every entry of `B : Fin m → Fin n → ℝ` lies in `{0, 1}`. -/
def IsZeroOneMatrix {m n : Nat} (B : Fin m → Fin n → ℝ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, B i j = 0 ∨ B i j = 1

/-- Number of `1`-entries in column `j` of a `0–1` matrix `B`. -/
noncomputable def colWeightNat {m n : Nat} (B : Fin m → Fin n → ℝ) (j : Fin n) : Nat := by
  classical
  exact (Finset.univ.filter fun i : Fin m => B i j = 1).card

/-- Number of `1`-entries in row `i` of a `0–1` matrix `B`. -/
noncomputable def rowWeightNat {m n : Nat} (B : Fin m → Fin n → ℝ) (i : Fin m) : Nat := by
  classical
  exact (Finset.univ.filter fun j : Fin n => B i j = 1).card

/-- Minimum column weight `d_min(B) = min_j colWeightNat B j` (for `0 < n`). -/
noncomputable def dMin {m n : Nat} (B : Fin m → Fin n → ℝ) (hn : 0 < n) : Nat :=
  (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (colWeightNat B)

private theorem dMin_le {m n : Nat} (B : Fin m → Fin n → ℝ) (hn : 0 < n) (j : Fin n) :
    dMin B hn ≤ colWeightNat B j :=
  Finset.inf'_le (colWeightNat B) (Finset.mem_univ j)

private theorem sum_rowWeight_eq_sum_colWeight {m n : Nat} (B : Fin m → Fin n → ℝ) :
    ∑ i : Fin m, rowWeightNat B i = ∑ j : Fin n, colWeightNat B j := by
  classical
  have h1 : ∑ i : Fin m, rowWeightNat B i =
      (Finset.univ.filter fun p : Fin m × Fin n => B p.1 p.2 = 1).card := by
    have hbi : (Finset.univ.filter fun p : Fin m × Fin n => B p.1 p.2 = 1) =
        (Finset.univ : Finset (Fin m)).biUnion fun i =>
          (Finset.univ.filter fun j : Fin n => B i j = 1).image fun j => (i, j) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image]
      exact ⟨fun h => ⟨i, j, h, rfl⟩,
        fun ⟨i', j', h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      rfl
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
      exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  have h2 : ∑ j : Fin n, colWeightNat B j =
      (Finset.univ.filter fun p : Fin m × Fin n => B p.1 p.2 = 1).card := by
    have hbi : (Finset.univ.filter fun p : Fin m × Fin n => B p.1 p.2 = 1) =
        (Finset.univ : Finset (Fin n)).biUnion fun j =>
          (Finset.univ.filter fun i : Fin m => B i j = 1).image fun i => (i, j) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image]
      exact ⟨fun h => ⟨j, i, h, rfl⟩,
        fun ⟨j', i', h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
      rfl
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
      exact hne ((Prod.mk.inj heq1).2.trans (Prod.mk.inj heq2).2.symm)
  rw [h1, h2]

private def indicatorVec {n : Nat} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun j => if j ∈ S then 1 else 0

private theorem indicatorVec_isKSparse {n : Nat} (S : Finset (Fin n)) :
    IsKSparse (indicatorVec S) S.card := by
  unfold IsKSparse supportSet indicatorVec
  refine Finset.card_le_card fun j hj => ?_
  classical
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  by_contra hnot
  simp [hnot] at hj

private theorem indicatorVec_l2NormSq {n : Nat} (S : Finset (Fin n)) :
    l2NormSq (indicatorVec S) = (S.card : ℝ) := by
  unfold l2NormSq indicatorVec
  have h1 : ∀ j : Fin n, (if j ∈ S then (1 : ℝ) else 0) ^ 2 = if j ∈ S then 1 else 0 := fun j => by
    split_ifs <;> norm_num
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem matrixMulVec_zeroOne_indicator_l2NormSq {m n : Nat}
    {B : Fin m → Fin n → ℝ} (h01 : IsZeroOneMatrix B) (S : Finset (Fin n)) :
    l2NormSq (matrixMulVec B (indicatorVec S)) =
      ∑ i : Fin m, (((S ∩ (Finset.univ.filter fun j : Fin n => B i j = 1)).card : Nat) : ℝ) ^ 2 := by
  classical
  unfold l2NormSq matrixMulVec indicatorVec
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum : ∑ j : Fin n, B i j * (if j ∈ S then 1 else 0) =
      (((S ∩ (Finset.univ.filter fun j : Fin n => B i j = 1)).card : Nat) : ℝ) := by
    have hif : ∀ j : Fin n, B i j * (if j ∈ S then 1 else 0) =
        if j ∈ S ∩ (Finset.univ.filter fun j' : Fin n => B i j' = 1) then (1 : ℝ) else 0 := by
      intro j
      rcases h01 i j with h | h <;> by_cases hj : j ∈ S <;> simp [h, hj]
    simp_rw [hif, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]

private theorem card_powersetCard_filter_mem {n k : Nat} (hk : 1 ≤ k) (j : Fin n) :
    ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter fun S => j ∈ S).card =
      Nat.choose (n - 1) (k - 1) := by
  have hbi : ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter fun S => j ∈ S).card =
      ((Finset.univ.erase j).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun S _ => S.erase j) ?_ ?_ ?_
    · intro S hS
      have hS' := Finset.mem_filter.mp hS
      have hSp := Finset.mem_powersetCard.mp hS'.1
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase j hSp.1, by
        rw [Finset.card_erase_of_mem hS'.2, hSp.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro T hT
      have hTp := Finset.mem_powersetCard.mp hT
      have hj_not : j ∉ T := fun h => (Finset.mem_erase.mp (hTp.1 h)).1 rfl
      refine ⟨insert j T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hj_not, hTp.2]; omega⟩,
        Finset.mem_insert_self j T⟩, Finset.erase_insert hj_not⟩
  rw [hbi, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]

private theorem card_powersetCard_filter_mem2 {n k : Nat} (hk : 2 ≤ k) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter fun S => j₁ ∈ S ∧ j₂ ∈ S).card =
      Nat.choose (n - 2) (k - 2) := by
  have hbi : ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter fun S => j₁ ∈ S ∧ j₂ ∈ S).card =
      (((Finset.univ.erase j₁).erase j₂).powersetCard (k - 2)).card := by
    refine Finset.card_bij (fun S _ => (S.erase j₁).erase j₂) ?_ ?_ ?_
    · intro S hS
      have hS' := Finset.mem_filter.mp hS
      have hSp := Finset.mem_powersetCard.mp hS'.1
      have hj₂' : j₂ ∈ S.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, hS'.2.2⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase j₂ (Finset.erase_subset_erase j₁ hSp.1), ?_⟩
      rw [Finset.card_erase_of_mem hj₂', Finset.card_erase_of_mem hS'.2.1, hSp.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      have hj2_1 : j₂ ∈ S₁.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, h1.2⟩
      have hj2_2 : j₂ ∈ S₂.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, h2.2⟩
      have h_er1 : S₁.erase j₁ = S₂.erase j₁ := by
        rw [← Finset.insert_erase hj2_1, ← Finset.insert_erase hj2_2, heq]
      rw [← Finset.insert_erase h1.1, ← Finset.insert_erase h2.1, h_er1]
    · intro T hT
      have hTp := Finset.mem_powersetCard.mp hT
      have hj₂_not : j₂ ∉ T := fun h => (Finset.mem_erase.mp (hTp.1 h)).1 rfl
      have hj₁_not : j₁ ∉ insert j₂ T := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact hne rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hTp.1 h')).2).1 rfl
      refine ⟨insert j₁ (insert j₂ T), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem hj₁_not, Finset.card_insert_of_notMem hj₂_not, hTp.2]; omega⟩,
        Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, ?_⟩
      rw [Finset.erase_insert hj₁_not, Finset.erase_insert hj₂_not]
  rw [hbi, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin,
    Nat.sub_sub]

private theorem sum_powersetCard_inter_sq {n k : Nat} (hk : 2 ≤ k) (A : Finset (Fin n)) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((S ∩ A).card) ^ 2 =
      A.card * Nat.choose (n - 1) (k - 1) + A.card * (A.card - 1) * Nat.choose (n - 2) (k - 2) := by
  have hsq_split : ∀ S : Finset (Fin n),
      ((S ∩ A).card) ^ 2 =
        (S ∩ A).card + ∑ p ∈ A.offDiag, if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 := by
    intro S
    have hoff : (S ∩ A).offDiag.card + (S ∩ A).card = ((S ∩ A).card) ^ 2 := by
      rw [Finset.offDiag_card]
      cases h : (S ∩ A).card with
      | zero => simp
      | succ c =>
          have h1 : (c + 1) * (c + 1) - (c + 1) = (c + 1) * c := by simp [Nat.mul_succ]
          rw [Nat.pow_two, h1]
          ring
    rw [← hoff, add_comm]
    congr 1
    have hfilt : (S ∩ A).offDiag = A.offDiag.filter fun p => p.1 ∈ S ∧ p.2 ∈ S := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_inter, Finset.mem_filter]
      tauto
    rw [hfilt, Finset.sum_boole]
    simp only [Nat.cast_id]
  simp_rw [hsq_split, Finset.sum_add_distrib]
  have h1 : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (S ∩ A).card =
      A.card * Nat.choose (n - 1) (k - 1) := by
    have hsplit : ∀ S : Finset (Fin n),
        (S ∩ A).card = ∑ j ∈ A, if j ∈ S then 1 else 0 := fun S => by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext j
      simp only [Finset.mem_inter, Finset.mem_filter]
      tauto
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    calc ∑ j ∈ A, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (if j ∈ S then 1 else 0)
        = ∑ j ∈ A, Nat.choose (n - 1) (k - 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          exact card_powersetCard_filter_mem (by omega) j
      _ = A.card * Nat.choose (n - 1) (k - 1) := by simp
  have h2 : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ p ∈ A.offDiag, (if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0) =
      A.card * (A.card - 1) * Nat.choose (n - 2) (k - 2) := by
    rw [Finset.sum_comm]
    calc ∑ p ∈ A.offDiag, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0)
        = ∑ _p ∈ A.offDiag, Nat.choose (n - 2) (k - 2) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          exact card_powersetCard_filter_mem2 hk (Finset.mem_offDiag.mp hp).2.2
      _ = A.offDiag.card * Nat.choose (n - 2) (k - 2) := by simp
      _ = A.card * (A.card - 1) * Nat.choose (n - 2) (k - 2) := by
          rw [Finset.offDiag_card]
          congr 1
          cases h : A.card with
          | zero => simp
          | succ c => simp [Nat.mul_succ]
  rw [h1, h2]

private theorem mul_choose_pred_eq {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  rw [Nat.add_one_mul_choose_eq, mul_comm (k' + 1)]

/-- **Elementary `0–1` `ℓ₂`-`RIP` `Ω(k²)` Obstruction (Enforcing `n * d_min ≥ k * m`):**
Every `0–1` matrix `B : Fin m → Fin n → ℝ` satisfying `(k, δ)`-`RIP-2` (`s > 0`, `2 ≤ k ≤ n`,
`0 ≤ δ < 1`) with **`n * dMin B ≥ k * m`** obeys:
1. `0 < δ` (exact `δ = 0` is impossible under the density guard);
2. `(1 - δ) * (k - 1) ≤ 2 * δ * dMin B`;
3. `(1 - δ) ^ 2 * (k - 1) ^ 2 ≤ 2 * δ * (1 + δ) * m` (`m = Ω(k²)`). -/
theorem zeroOne_l2_rip_omega_k_sq {m n k : Nat} (B : Fin m → Fin n → ℝ)
    (h01 : IsZeroOneMatrix B) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {δ s : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hs : 0 < s)
    (hrip : HasRIP2 B k δ s)
    (hguard : n * dMin B (by omega) ≥ k * m) :
    0 < δ ∧
    (1 - δ) * ((k - 1 : Nat) : ℝ) ≤ 2 * δ * (dMin B (by omega) : ℝ) ∧
    (1 - δ) ^ 2 * ((k - 1 : Nat) : ℝ) ^ 2 ≤ 2 * δ * (1 + δ) * (m : ℝ) := by
  classical
  have hn : 0 < n := by omega
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    let x0 : Fin n → ℝ := fun j => if j.1 = 0 then 1 else 0
    have hx0_sp : IsKSparse x0 k := by
      unfold IsKSparse supportSet
      have hsub : (Finset.univ.filter fun j : Fin n => x0 j ≠ 0) ⊆ {⟨0, hn⟩} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x0] at hj
        have hj0 : j.1 = 0 := by
          by_contra hne
          simp [hne] at hj
        exact Finset.mem_singleton.mpr (Fin.ext hj0)
      exact le_trans (Finset.card_le_card hsub) (by simp; omega)
    have hrip0 := (hrip x0 hx0_sp).1
    have hl2_1 : l2NormSq x0 = 1 := by
      unfold l2NormSq x0
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro j _ hne
        have hj0 : j.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [hj0]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hB0 : l2NormSq (matrixMulVec B x0) = 0 := by
      unfold l2NormSq
      exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    rw [hl2_1, hB0] at hrip0
    have : (0 : ℝ) < (1 - δ) * s := mul_pos (by linarith) hs
    linarith
  have hcol_bounds : ∀ j : Fin n, (1 - δ) * s ≤ (colWeightNat B j : ℝ) ∧
      (colWeightNat B j : ℝ) ≤ (1 + δ) * s := by
    intro j
    have h1sp : IsKSparse (indicatorVec {j}) k := by
      have := indicatorVec_isKSparse ({j} : Finset (Fin n))
      rw [Finset.card_singleton] at this
      exact le_trans this (by omega)
    have hr := hrip (indicatorVec {j}) h1sp
    simp only [indicatorVec_l2NormSq, Finset.card_singleton, Nat.cast_one, mul_one] at hr
    have hl2_eq : l2NormSq (matrixMulVec B (indicatorVec {j})) = (colWeightNat B j : ℝ) := by
      rw [matrixMulVec_zeroOne_indicator_l2NormSq h01]
      have hcard1 : ∀ i : Fin m, ({j} ∩ Finset.univ.filter fun j' : Fin n => B i j' = 1).card =
          if B i j = 1 then 1 else 0 := fun i => by
        by_cases hij : B i j = 1
        · simp [hij]
        · have he : ({j} ∩ Finset.univ.filter fun j' : Fin n => B i j' = 1) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
            rcases Finset.mem_inter.mp hu with ⟨hu1, hu2⟩
            rw [Finset.mem_singleton] at hu1; subst hu1
            exact hij (Finset.mem_filter.mp hu2).2
          rw [he]; simp [hij]
      simp_rw [hcard1]
      have hsum_c : ∑ i : Fin m, ((if B i j = 1 then 1 else 0 : Nat) : ℝ) ^ 2 =
          (colWeightNat B j : ℝ) := by
        have hsq : ∀ i : Fin m, ((if B i j = 1 then 1 else 0 : Nat) : ℝ) ^ 2 =
            if i ∈ Finset.univ.filter (fun i' : Fin m => B i' j = 1) then (1 : ℝ) else 0 := fun i => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> norm_num
        simp_rw [hsq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      exact hsum_c
    rw [hl2_eq] at hr
    exact hr
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (colWeightNat B)
  have hdmin_ge : (1 - δ) * s ≤ (dMin B hn : ℝ) := by
    have h1 := (hcol_bounds j_min).1
    change dMin B hn = colWeightNat B j_min at hj_min
    rw [hj_min]
    exact h1
  have hdmin_pos : 0 < (dMin B hn : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hs) hdmin_ge
  -- Step 1: By `n * dMin B ≥ k * m`, some row `i*` has `rowWeightNat B i* ≥ k`.
  have hrow_heavy : ∃ i₀ : Fin m, k ≤ rowWeightNat B i₀ := by
    by_contra hnone
    push Not at hnone
    have hsum_lt : ∑ i : Fin m, rowWeightNat B i < m * k := by
      calc ∑ i : Fin m, rowWeightNat B i ≤ ∑ _i : Fin m, (k - 1) :=
            Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (hnone i)
        _ = m * (k - 1) := by simp
        _ < m * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hsum_ge : m * k ≤ ∑ i : Fin m, rowWeightNat B i := by
      rw [sum_rowWeight_eq_sum_colWeight]
      calc m * k = k * m := Nat.mul_comm m k
        _ ≤ n * dMin B hn := hguard
        _ = ∑ _j : Fin n, dMin B hn := by simp
        _ ≤ ∑ j : Fin n, colWeightNat B j := Finset.sum_le_sum fun j _ => dMin_le B hn j
    omega
  rcases hrow_heavy with ⟨i₀, hi₀⟩
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ.filter fun j : Fin n => B i₀ j = 1) hi₀
  have hS₀_mem : ∀ j ∈ S₀, B i₀ j = 1 := fun j hj => (Finset.mem_filter.mp (hS₀_sub hj)).2
  have hS₀_l2 : (k : ℝ) * (dMin B hn : ℝ) + (k : ℝ) * ((k - 1 : Nat) : ℝ) ≤
      l2NormSq (matrixMulVec B (indicatorVec S₀)) := by
    have hS₀_sp := indicatorVec_isKSparse S₀
    rw [hS₀_card] at hS₀_sp
    unfold l2NormSq matrixMulVec indicatorVec
    have hi₀_term : ((k : ℝ) ^ 2) ≤ (∑ j : Fin n, B i₀ j * (if j ∈ S₀ then 1 else 0)) ^ 2 := by
      have hsum_eq : ∑ j : Fin n, B i₀ j * (if j ∈ S₀ then 1 else 0) = (k : ℝ) := by
        have h1 : ∀ j : Fin n, B i₀ j * (if j ∈ S₀ then 1 else 0) =
            if j ∈ S₀ then (1 : ℝ) else 0 := fun j => by
          by_cases hj : j ∈ S₀
          · simp [hj, hS₀_mem j hj]
          · simp [hj]
        simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS₀_card,
          nsmul_eq_mul, mul_one]
      rw [hsum_eq]
    have hrest_lb : (∑ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
          (∑ j : Fin n, B i j * (if j ∈ S₀ then 1 else 0)) ^ 2) ≥
        ∑ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
          ∑ j ∈ S₀, B i j := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hrewrite : ∑ j : Fin n, B i j * (if j ∈ S₀ then 1 else 0) = ∑ j ∈ S₀, B i j := by
        have hif : ∀ j : Fin n, B i j * (if j ∈ S₀ then 1 else 0) = if j ∈ S₀ then B i j else 0 :=
          fun j => by split_ifs <;> simp
        simp_rw [hif, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hrewrite]
      have hnat_ge : ∑ j ∈ S₀, B i j ≤ (∑ j ∈ S₀, B i j) ^ 2 := by
        have hcount : ∃ c : Nat, ∑ j ∈ S₀, B i j = (c : ℝ) := by
          have : ∑ j ∈ S₀, B i j = ((S₀.filter fun j => B i j = 1).card : ℝ) := by
            have h1 : ∀ j ∈ S₀, B i j =
                if j ∈ S₀.filter (fun j' : Fin n => B i j' = 1) then (1 : ℝ) else 0 := fun j hj => by
              simp only [Finset.mem_filter, hj, true_and]
              rcases h01 i j with h | h <;> simp [h]
            rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, nsmul_eq_mul, mul_one]
          exact ⟨_, this⟩
        rcases hcount with ⟨c, hc⟩
        rw [hc]
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) c
      exact hnat_ge
    have hsplit_i₀ : ∑ i : Fin m, (∑ j : Fin n, B i j * (if j ∈ S₀ then 1 else 0)) ^ 2 =
        (∑ j : Fin n, B i₀ j * (if j ∈ S₀ then 1 else 0)) ^ 2 +
        ∑ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
          (∑ j : Fin n, B i j * (if j ∈ S₀ then 1 else 0)) ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have hcol_sum : ∑ i ∈ (Finset.univ : Finset (Fin m)).erase i₀, ∑ j ∈ S₀, B i j =
        (∑ j ∈ S₀, (colWeightNat B j : ℝ)) - (k : ℝ) := by
      have hi₀_S₀ : ∑ j ∈ S₀, B i₀ j = (k : ℝ) := by
        have h1 : ∀ j ∈ S₀, B i₀ j = (1 : ℝ) := fun j hj => hS₀_mem j hj
        rw [Finset.sum_congr rfl h1, Finset.sum_const, hS₀_card, nsmul_eq_mul, mul_one]
      have htot : ∑ i : Fin m, ∑ j ∈ S₀, B i j = ∑ j ∈ S₀, (colWeightNat B j : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ∀ i : Fin m, B i j =
            if i ∈ Finset.univ.filter (fun i' : Fin m => B i' j = 1) then (1 : ℝ) else 0 := fun i => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases h01 i j with h | h <;> simp [h]
        rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
        (fun i => ∑ j ∈ S₀, B i j) (Finset.mem_univ i₀)
      linarith
    have hdmin_sum : (k : ℝ) * (dMin B hn : ℝ) ≤ ∑ j ∈ S₀, (colWeightNat B j : ℝ) := by
      calc (k : ℝ) * (dMin B hn : ℝ) = ∑ _j ∈ S₀, (dMin B hn : ℝ) := by
            rw [Finset.sum_const, hS₀_card, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S₀, (colWeightNat B j : ℝ) :=
            Finset.sum_le_sum fun j _ => by exact_mod_cast dMin_le B hn j
    have hk_sub : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
      have : 1 ≤ k := by omega
      exact_mod_cast rfl
    rw [hk_sub]
    linarith
  have hS₀_ub := (hrip (indicatorVec S₀) (by simpa [hS₀_card] using indicatorVec_isKSparse S₀)).2
  rw [indicatorVec_l2NormSq, hS₀_card] at hS₀_ub
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdmin_plus_k : (dMin B hn : ℝ) + ((k - 1 : Nat) : ℝ) ≤ (1 + δ) * s := by
    have hmul : (k : ℝ) * ((dMin B hn : ℝ) + ((k - 1 : Nat) : ℝ)) ≤ (k : ℝ) * ((1 + δ) * s) := by
      linarith
    exact le_of_mul_le_mul_left hmul hk_pos_r
  have hk_le_2δs : ((k - 1 : Nat) : ℝ) ≤ 2 * δ * s := by linarith
  have hk1_pos_r : (0 : ℝ) < ((k - 1 : Nat) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact Nat.cast_pos.mpr this
  have hδ_pos : 0 < δ := by
    by_contra hnot
    have h0 : δ = 0 := le_antisymm (le_of_not_gt hnot) hδ0
    subst h0
    linarith
  have hδ_dmin : (1 - δ) * ((k - 1 : Nat) : ℝ) ≤ 2 * δ * (dMin B hn : ℝ) := by
    have h1 : 2 * δ * ((1 - δ) * s) ≤ 2 * δ * (dMin B hn : ℝ) :=
      mul_le_mul_of_nonneg_left hdmin_ge (by linarith)
    have h2 : (1 - δ) * ((k - 1 : Nat) : ℝ) ≤ (1 - δ) * (2 * δ * s) :=
      mul_le_mul_of_nonneg_left hk_le_2δs (by linarith)
    linarith
  -- Step 2: Average `‖B 1_S‖₂²` over all `k`-element subsets `S ⊆ Fin n` + Cauchy-Schwarz.
  let D_nat := ∑ j : Fin n, colWeightNat B j
  let D : ℝ := (D_nat : ℝ)
  have hD_eq_row : D_nat = ∑ i : Fin m, rowWeightNat B i := (sum_rowWeight_eq_sum_colWeight B).symm
  have hD_ge_ndmin : n * dMin B hn ≤ D_nat := by
    dsimp [D_nat]
    calc n * dMin B hn = ∑ _j : Fin n, dMin B hn := by simp
      _ ≤ ∑ j : Fin n, colWeightNat B j := Finset.sum_le_sum fun j _ => dMin_le B hn j
  have havg_sum :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        l2NormSq (matrixMulVec B (indicatorVec S)) ≤
      ((Nat.choose n k : Nat) : ℝ) * ((1 + δ) * s * (k : ℝ)) := by
    calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          l2NormSq (matrixMulVec B (indicatorVec S))
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (1 + δ) * s * (k : ℝ) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSc := (Finset.mem_powersetCard.mp hS).2
          have hup := (hrip (indicatorVec S) (by rw [← hSc]; exact indicatorVec_isKSparse S)).2
          rw [indicatorVec_l2NormSq, hSc] at hup
          exact hup
      _ = ((Nat.choose n k : Nat) : ℝ) * ((1 + δ) * s * (k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have havg_exact :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        l2NormSq (matrixMulVec B (indicatorVec S)) =
      D * (Nat.choose (n - 1) (k - 1) : ℝ) +
        ((∑ i : Fin m, ((rowWeightNat B i : ℝ) ^ 2)) - D) * (Nat.choose (n - 2) (k - 2) : ℝ) := by
    have hrewrite :
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          l2NormSq (matrixMulVec B (indicatorVec S)) =
        (((∑ i : Fin m, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((S ∩ (Finset.univ.filter fun j : Fin n => B i j = 1)).card) ^ 2 : Nat) : ℝ)) := by
      simp_rw [matrixMulVec_zeroOne_indicator_l2NormSq h01]
      rw [Finset.sum_comm]
      push_cast
      rfl
    rw [hrewrite]
    have hinner : ∀ i : Fin m,
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((S ∩ (Finset.univ.filter fun j : Fin n => B i j = 1)).card) ^ 2 =
        rowWeightNat B i * Nat.choose (n - 1) (k - 1) +
          rowWeightNat B i * (rowWeightNat B i - 1) * Nat.choose (n - 2) (k - 2) := fun i =>
      sum_powersetCard_inter_sq hk2 (Finset.univ.filter fun j : Fin n => B i j = 1)
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast
    have hD_sum : (∑ i : Fin m, (rowWeightNat B i : ℝ)) = D := by
      dsimp [D]; rw [hD_eq_row]; push_cast; rfl
    rw [hD_sum]
    have hrr : ∑ i : Fin m, ((rowWeightNat B i : ℝ) * ((rowWeightNat B i - 1 : Nat) : ℝ)) =
        (∑ i : Fin m, (rowWeightNat B i : ℝ) ^ 2) - D := by
      have hterm : ∀ i : Fin m, (rowWeightNat B i : ℝ) * ((rowWeightNat B i - 1 : Nat) : ℝ) =
          (rowWeightNat B i : ℝ) ^ 2 - (rowWeightNat B i : ℝ) := by
        intro i
        cases h : rowWeightNat B i with
        | zero => simp
        | succ r => simp; ring
      simp_rw [hterm, Finset.sum_sub_distrib, hD_sum]
    rw [hrr]
  have hn1_pos : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hmul_comb1 : (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose n k : ℝ) := by
    exact_mod_cast mul_choose_pred_eq hn (by omega)
  have hmul_comb2 : (n : ℝ) * ((n - 1 : Nat) : ℝ) * (Nat.choose (n - 2) (k - 2) : ℝ) =
      (k : ℝ) * ((k - 1 : Nat) : ℝ) * (Nat.choose n k : ℝ) := by
    have ha : (n - 1) * Nat.choose (n - 2) (k - 2) = (k - 1) * Nat.choose (n - 1) (k - 1) := by
      have := mul_choose_pred_eq (n := n - 1) (k := k - 1) (by omega) (by omega)
      simpa [Nat.sub_sub] using this
    have hb := mul_choose_pred_eq hn (by omega : 1 ≤ k)
    have hnat : n * (n - 1) * Nat.choose (n - 2) (k - 2) = k * (k - 1) * Nat.choose n k := by
      calc n * (n - 1) * Nat.choose (n - 2) (k - 2)
          = n * ((n - 1) * Nat.choose (n - 2) (k - 2)) := by ring
        _ = n * ((k - 1) * Nat.choose (n - 1) (k - 1)) := by rw [ha]
        _ = (k - 1) * (n * Nat.choose (n - 1) (k - 1)) := by ring
        _ = (k - 1) * (k * Nat.choose n k) := by rw [hb]
        _ = k * (k - 1) * Nat.choose n k := by ring
    exact_mod_cast hnat
  have hmul_ineq :
      ((k : ℝ) * (Nat.choose n k : ℝ)) *
        (D * ((n - 1 : Nat) : ℝ) + ((∑ i : Fin m, (rowWeightNat B i : ℝ) ^ 2) - D) * ((k - 1 : Nat) : ℝ)) ≤
      ((k : ℝ) * (Nat.choose n k : ℝ)) * ((1 + δ) * s * (n : ℝ) * ((n - 1 : Nat) : ℝ)) := by
    have hLHS :
        ((k : ℝ) * (Nat.choose n k : ℝ)) *
          (D * ((n - 1 : Nat) : ℝ) + ((∑ i : Fin m, (rowWeightNat B i : ℝ) ^ 2) - D) * ((k - 1 : Nat) : ℝ)) =
        (n : ℝ) * ((n - 1 : Nat) : ℝ) *
          (D * (Nat.choose (n - 1) (k - 1) : ℝ) +
            ((∑ i : Fin m, (rowWeightNat B i : ℝ) ^ 2) - D) * (Nat.choose (n - 2) (k - 2) : ℝ)) := by
      calc _ = D * ((n - 1 : Nat) : ℝ) * ((k : ℝ) * (Nat.choose n k : ℝ)) +
            ((∑ i : Fin m, (rowWeightNat B i : ℝ) ^ 2) - D) *
              ((k : ℝ) * ((k - 1 : Nat) : ℝ) * (Nat.choose n k : ℝ)) := by ring
        _ = D * ((n - 1 : Nat) : ℝ) * ((n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ)) +
            ((∑ i : Fin m, (rowWeightNat B i : ℝ) ^ 2) - D) *
              ((n : ℝ) * ((n - 1 : Nat) : ℝ) * (Nat.choose (n - 2) (k - 2) : ℝ)) := by
            rw [hmul_comb1, hmul_comb2]
        _ = _ := by ring
    rw [hLHS, ← havg_exact]
    calc (n : ℝ) * ((n - 1 : Nat) : ℝ) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            l2NormSq (matrixMulVec B (indicatorVec S))
        ≤ (n : ℝ) * ((n - 1 : Nat) : ℝ) *
          (((Nat.choose n k : Nat) : ℝ) * ((1 + δ) * s * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left havg_sum (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = ((k : ℝ) * (Nat.choose n k : ℝ)) * ((1 + δ) * s * (n : ℝ) * ((n - 1 : Nat) : ℝ)) := by ring
  have hkch_pos : 0 < (k : ℝ) * (Nat.choose n k : ℝ) := mul_pos hk_pos_r hch_pos
  have hclean := le_of_mul_le_mul_left hmul_ineq hkch_pos
  have hcs_row : D ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (rowWeightNat B i : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ => (1 : ℝ)) (fun i => (rowWeightNat B i : ℝ))
    have hD_cast : D = ∑ i : Fin m, (rowWeightNat B i : ℝ) := by
      dsimp [D]; rw [hD_eq_row]; push_cast; rfl
    simpa [hD_cast] using h
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hcs_div : D ^ 2 / (m : ℝ) ≤ ∑ i : Fin m, (rowWeightNat B i : ℝ) ^ 2 :=
    (div_le_iff₀ hm_pos_r).mpr (by linarith)
  have hD_split : D * ((n - 1 : Nat) : ℝ) - D * ((k - 1 : Nat) : ℝ) = D * ((n - k : Nat) : ℝ) := by
    have h1 : ((n - 1 : Nat) : ℝ) - ((k - 1 : Nat) : ℝ) = ((n - k : Nat) : ℝ) := by
      have : n - 1 - (k - 1) = n - k := by omega
      have hle : k - 1 ≤ n - 1 := by omega
      rw [← Nat.cast_sub hle, this]
    rw [← mul_sub, h1]
  have hD_ge_r : (n : ℝ) * (dMin B hn : ℝ) ≤ D := by
    simpa [D] using (Nat.cast_le (α := ℝ)).mpr hD_ge_ndmin
  have hD_sq_ge : ((n : ℝ) * (dMin B hn : ℝ)) ^ 2 / (m : ℝ) ≤ D ^ 2 / (m : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hm_pos_r.le
    exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hD_ge_r 2
  have hstep_dmin :
      (n : ℝ) * (dMin B hn : ℝ) * ((n - k : Nat) : ℝ) +
        ((k - 1 : Nat) : ℝ) * (((n : ℝ) * (dMin B hn : ℝ)) ^ 2 / (m : ℝ)) ≤
      (1 + δ) * s * (n : ℝ) * ((n - 1 : Nat) : ℝ) := by
    have h1 : (n : ℝ) * (dMin B hn : ℝ) * ((n - k : Nat) : ℝ) ≤ D * ((n - k : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_right hD_ge_r (Nat.cast_nonneg _)
    have h2 : ((k - 1 : Nat) : ℝ) * (((n : ℝ) * (dMin B hn : ℝ)) ^ 2 / (m : ℝ)) ≤
        ((k - 1 : Nat) : ℝ) * ∑ i : Fin m, (rowWeightNat B i : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (le_trans hD_sq_ge hcs_div) (Nat.cast_nonneg _)
    linarith [hclean, hD_split, h1, h2]
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_ub : (1 + δ) * s ≤ ((1 + δ) / (1 - δ)) * (dMin B hn : ℝ) := by
    have h1d : 0 < 1 - δ := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1d]
    have hmul : (1 + δ) * ((1 - δ) * s) ≤ (1 + δ) * (dMin B hn : ℝ) :=
      mul_le_mul_of_nonneg_left hdmin_ge (by linarith)
    linarith
  have hdiv_n :
      (dMin B hn : ℝ) * ((n - k : Nat) : ℝ) +
        ((k - 1 : Nat) : ℝ) * (n : ℝ) * (dMin B hn : ℝ) ^ 2 / (m : ℝ) ≤
      ((1 + δ) / (1 - δ)) * (dMin B hn : ℝ) * ((n - 1 : Nat) : ℝ) := by
    have hmul_n :
        (n : ℝ) * ((dMin B hn : ℝ) * ((n - k : Nat) : ℝ) +
          ((k - 1 : Nat) : ℝ) * (n : ℝ) * (dMin B hn : ℝ) ^ 2 / (m : ℝ)) ≤
        (n : ℝ) * (((1 + δ) / (1 - δ)) * (dMin B hn : ℝ) * ((n - 1 : Nat) : ℝ)) := by
      calc (n : ℝ) * ((dMin B hn : ℝ) * ((n - k : Nat) : ℝ) +
            ((k - 1 : Nat) : ℝ) * (n : ℝ) * (dMin B hn : ℝ) ^ 2 / (m : ℝ))
          = (n : ℝ) * (dMin B hn : ℝ) * ((n - k : Nat) : ℝ) +
            ((k - 1 : Nat) : ℝ) * (((n : ℝ) * (dMin B hn : ℝ)) ^ 2 / (m : ℝ)) := by ring
        _ ≤ (1 + δ) * s * (n : ℝ) * ((n - 1 : Nat) : ℝ) := hstep_dmin
        _ ≤ ((1 + δ) / (1 - δ)) * (dMin B hn : ℝ) * (n : ℝ) * ((n - 1 : Nat) : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right hs_ub (Nat.cast_nonneg n)
            exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (n - 1))
        _ = (n : ℝ) * (((1 + δ) / (1 - δ)) * (dMin B hn : ℝ) * ((n - 1 : Nat) : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul_n hn_pos_r
  have hdiv_dmin :
      ((n - k : Nat) : ℝ) + ((k - 1 : Nat) : ℝ) * (n : ℝ) * (dMin B hn : ℝ) / (m : ℝ) ≤
      ((1 + δ) / (1 - δ)) * ((n - 1 : Nat) : ℝ) := by
    have hmul_d :
        (dMin B hn : ℝ) * (((n - k : Nat) : ℝ) +
          ((k - 1 : Nat) : ℝ) * (n : ℝ) * (dMin B hn : ℝ) / (m : ℝ)) ≤
        (dMin B hn : ℝ) * (((1 + δ) / (1 - δ)) * ((n - 1 : Nat) : ℝ)) := by
      calc (dMin B hn : ℝ) * (((n - k : Nat) : ℝ) +
            ((k - 1 : Nat) : ℝ) * (n : ℝ) * (dMin B hn : ℝ) / (m : ℝ))
          = (dMin B hn : ℝ) * ((n - k : Nat) : ℝ) +
            ((k - 1 : Nat) : ℝ) * (n : ℝ) * (dMin B hn : ℝ) ^ 2 / (m : ℝ) := by ring
        _ ≤ ((1 + δ) / (1 - δ)) * (dMin B hn : ℝ) * ((n - 1 : Nat) : ℝ) := hdiv_n
        _ = (dMin B hn : ℝ) * (((1 + δ) / (1 - δ)) * ((n - 1 : Nat) : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul_d hdmin_pos
  have h1d : 0 < 1 - δ := by linarith
  have hmul_1d :
      (1 - δ) * ((k - 1 : Nat) : ℝ) * (n : ℝ) * (dMin B hn : ℝ) / (m : ℝ) ≤
      (1 + δ) * ((n - 1 : Nat) : ℝ) - (1 - δ) * ((n - k : Nat) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hdiv_dmin h1d.le
    have h1 : (1 - δ) * ((1 + δ) / (1 - δ) * ((n - 1 : Nat) : ℝ)) =
        (1 + δ) * ((n - 1 : Nat) : ℝ) := by
      field_simp [h1d.ne']
    rw [h1] at hmul
    rw [mul_add] at hmul
    have hmul' : (1 - δ) * ((k - 1 : Nat) : ℝ) * (n : ℝ) * (dMin B hn : ℝ) / (m : ℝ) =
        (1 - δ) * (((k - 1 : Nat) : ℝ) * (n : ℝ) * (dMin B hn : ℝ) / (m : ℝ)) := by ring
    rw [hmul']
    linarith
  have hsub_n : (1 + δ) * ((n - 1 : Nat) : ℝ) - (1 - δ) * ((n - k : Nat) : ℝ) ≤
      (1 + δ) * (n : ℝ) := by
    have hn1_le : ((n - 1 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have h1 : 0 ≤ (1 - δ) * ((n - k : Nat) : ℝ) := mul_nonneg h1d.le (Nat.cast_nonneg _)
    have h2 : (1 + δ) * ((n - 1 : Nat) : ℝ) ≤ (1 + δ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hn1_le (by linarith)
    linarith
  have hm_dmin : (1 - δ) * ((k - 1 : Nat) : ℝ) * (dMin B hn : ℝ) ≤ (1 + δ) * (m : ℝ) := by
    have hdiv_n2 : (1 - δ) * ((k - 1 : Nat) : ℝ) * (dMin B hn : ℝ) / (m : ℝ) ≤ 1 + δ := by
      have hmul_n2 : (n : ℝ) * ((1 - δ) * ((k - 1 : Nat) : ℝ) * (dMin B hn : ℝ) / (m : ℝ)) ≤
          (n : ℝ) * (1 + δ) := by
        calc (n : ℝ) * ((1 - δ) * ((k - 1 : Nat) : ℝ) * (dMin B hn : ℝ) / (m : ℝ))
            = (1 - δ) * ((k - 1 : Nat) : ℝ) * (n : ℝ) * (dMin B hn : ℝ) / (m : ℝ) := by ring
          _ ≤ (1 + δ) * (n : ℝ) := le_trans hmul_1d hsub_n
          _ = (n : ℝ) * (1 + δ) := by ring
      exact le_of_mul_le_mul_left hmul_n2 hn_pos_r
    exact (div_le_iff₀ hm_pos_r).mp hdiv_n2
  have hfinal : (1 - δ) ^ 2 * ((k - 1 : Nat) : ℝ) ^ 2 ≤ 2 * δ * (1 + δ) * (m : ℝ) := by
    calc (1 - δ) ^ 2 * ((k - 1 : Nat) : ℝ) ^ 2
        = ((1 - δ) * ((k - 1 : Nat) : ℝ)) * ((1 - δ) * ((k - 1 : Nat) : ℝ)) := by ring
      _ ≤ ((1 - δ) * ((k - 1 : Nat) : ℝ)) * (2 * δ * (dMin B hn : ℝ)) :=
          mul_le_mul_of_nonneg_left hδ_dmin (mul_nonneg h1d.le (Nat.cast_nonneg _))
      _ = 2 * δ * ((1 - δ) * ((k - 1 : Nat) : ℝ) * (dMin B hn : ℝ)) := by ring
      _ ≤ 2 * δ * ((1 + δ) * (m : ℝ)) := mul_le_mul_of_nonneg_left hm_dmin (by linarith)
      _ = 2 * δ * (1 + δ) * (m : ℝ) := by ring
  exact ⟨hδ_pos, hδ_dmin, hfinal⟩

/-- Identity matrix `I_k : Fin k → Fin k → ℝ`. -/
def identityMat (k : Nat) : Fin k → Fin k → ℝ :=
  fun i j => if i = j then 1 else 0

/-- **Square `I_k` Guard Escape Witness:**
`identityMat k` (`m = n = k`) is `0–1`, achieves exact `(k, 0)`-`RIP-2` at scale `s = 1`, has
`dMin (identityMat k) = 1`, and escapes `Ω(k²)` (`m = k < k²` for `k ≥ 2`) specifically because
`n * dMin (I_k) = k < k² = k * m` violates the `n * d_min ≥ k * m` guard. -/
theorem identity_escapes_zeroOne_l2_rip_guard {k : Nat} (hk : 2 ≤ k) :
    IsZeroOneMatrix (identityMat k) ∧
    HasRIP2 (identityMat k) k 0 1 ∧
    dMin (identityMat k) (by omega) = 1 ∧
    k * dMin (identityMat k) (by omega) < k * k := by
  have h01 : IsZeroOneMatrix (identityMat k) := fun i j => by
    unfold identityMat; split_ifs <;> simp
  have hrip : HasRIP2 (identityMat k) k 0 1 := by
    intro x _
    have hid : matrixMulVec (identityMat k) x = x := by
      funext i
      unfold matrixMulVec identityMat
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hid]
    simp
  have hcol1 : ∀ j : Fin k, colWeightNat (identityMat k) j = 1 := by
    intro j
    classical
    unfold colWeightNat identityMat
    have hfilt : (Finset.univ.filter fun i : Fin k => (if i = j then (1 : ℝ) else 0) = 1) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      split_ifs with hij
      · simp [hij]
      · simp [hij]
    rw [hfilt, Finset.card_singleton]
  have hdmin1 : dMin (identityMat k) (by omega) = 1 := by
    unfold dMin
    have hfun : colWeightNat (identityMat k) = fun _ => 1 := funext hcol1
    rw [hfun]
    exact Finset.inf'_const _ 1
  refine ⟨h01, hrip, hdmin1, ?_⟩
  rw [hdmin1, mul_one]
  exact lt_of_le_of_lt (by omega : k ≤ k * 1) (Nat.mul_lt_mul_of_pos_left hk (by omega))

/-- Inner product `⟨A_{·, j₁}, A_{·, j₂}⟩` of two columns of `A : Fin m → Fin n → ℝ`. -/
def colInner {m n : Nat} (A : Fin m → Fin n → ℝ) (j₁ j₂ : Fin n) : ℝ :=
  ∑ i : Fin m, A i j₁ * A i j₂

/-- Predicate asserting unit columns (`‖A_{·, j}‖₂² = 1`) and pairwise coherence `≤ μ`. -/
def HasBoundedCoherence {m n : Nat} (A : Fin m → Fin n → ℝ) (μ : ℝ) : Prop :=
  (∀ j : Fin n, colInner A j j = 1) ∧
  (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → |colInner A j₁ j₂| ≤ μ)

/-- **Welch (1974) Coherence Lower Bound (`doi:10.1109/TIT.1974.1055219`):**
Any `m × n` matrix with unit columns and pairwise coherence `≤ μ` satisfies
`n ≤ m * (1 + (n - 1) * μ ^ 2)`, equivalently `n - m ≤ m * (n - 1) * μ ^ 2`. -/
theorem welch74_coherence_lower_bound {m n : Nat} (A : Fin m → Fin n → ℝ) {μ : ℝ}
    (hm : 0 < m) (hcoh : HasBoundedCoherence A μ) :
    ((n : ℝ) - (m : ℝ)) ≤ (m : ℝ) * ((n - 1 : Nat) : ℝ) * μ ^ 2 := by
  have hgram_sq :
      (n : ℝ) ^ 2 / (m : ℝ) ≤ ∑ j₁ : Fin n, ∑ j₂ : Fin n, (colInner A j₁ j₂) ^ 2 := by
    have hexpand : ∑ j₁ : Fin n, ∑ j₂ : Fin n, (colInner A j₁ j₂) ^ 2 =
        ∑ i₁ : Fin m, ∑ i₂ : Fin m, (∑ j : Fin n, A i₁ j * A i₂ j) ^ 2 := by
      have h1 : ∀ j₁ j₂ : Fin n, (colInner A j₁ j₂) ^ 2 =
          ∑ i₁ : Fin m, ∑ i₂ : Fin m, (A i₁ j₁ * A i₁ j₂) * (A i₂ j₁ * A i₂ j₂) := fun j₁ j₂ => by
        unfold colInner
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum]
      simp_rw [h1]
      have h2 : ∀ i₁ i₂ : Fin m, (∑ j₁ : Fin n, ∑ j₂ : Fin n, (A i₁ j₁ * A i₁ j₂) * (A i₂ j₁ * A i₂ j₂)) =
          (∑ j : Fin n, A i₁ j * A i₂ j) ^ 2 := fun i₁ i₂ => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => by ring
      have hswap : ∀ f : Fin n → Fin n → Fin m → Fin m → ℝ,
          (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ i₁ : Fin m, ∑ i₂ : Fin m, f j₁ j₂ i₁ i₂) =
            ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ j₁ : Fin n, ∑ j₂ : Fin n, f j₁ j₂ i₁ i₂ := by
        intro f
        calc (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ i₁ : Fin m, ∑ i₂ : Fin m, f j₁ j₂ i₁ i₂)
            = ∑ j₁ : Fin n, ∑ i₁ : Fin m, ∑ j₂ : Fin n, ∑ i₂ : Fin m, f j₁ j₂ i₁ i₂ := by
              refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
          _ = ∑ i₁ : Fin m, ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ i₂ : Fin m, f j₁ j₂ i₁ i₂ :=
              Finset.sum_comm
          _ = ∑ i₁ : Fin m, ∑ j₁ : Fin n, ∑ i₂ : Fin m, ∑ j₂ : Fin n, f j₁ j₂ i₁ i₂ := by
              refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
          _ = ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ j₁ : Fin n, ∑ j₂ : Fin n, f j₁ j₂ i₁ i₂ := by
              refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => h2 i₁ i₂
    have hdiag_ge : ∑ i : Fin m, (∑ j : Fin n, A i j * A i j) ^ 2 ≤
        ∑ i₁ : Fin m, ∑ i₂ : Fin m, (∑ j : Fin n, A i₁ j * A i₂ j) ^ 2 := by
      refine Finset.sum_le_sum fun i₁ _ => ?_
      exact Finset.single_le_sum
        (f := fun i₂ => (∑ j : Fin n, A i₁ j * A i₂ j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i₁)
    have hdiag_sum : ∑ i : Fin m, (∑ j : Fin n, A i j * A i j) = (n : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin n, ∑ i : Fin m, A i j * A i j = ∑ j : Fin n, colInner A j j := rfl
        _ = ∑ _j : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun j _ => hcoh.1 j
        _ = (n : ℝ) := by simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ => (1 : ℝ)) (fun i => ∑ j : Fin n, A i j * A i j)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    rw [hdiag_sum] at hcs
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdiv : (n : ℝ) ^ 2 / (m : ℝ) ≤ ∑ i : Fin m, (∑ j : Fin n, A i j * A i j) ^ 2 :=
      (div_le_iff₀ hm_pos).mpr (by linarith)
    rw [hexpand]
    exact le_trans hdiv hdiag_ge
  have hgram_ub : ∑ j₁ : Fin n, ∑ j₂ : Fin n, (colInner A j₁ j₂) ^ 2 ≤
      (n : ℝ) + (n : ℝ) * ((n - 1 : Nat) : ℝ) * μ ^ 2 := by
    have hsplit : ∀ j₁ : Fin n, ∑ j₂ : Fin n, (colInner A j₁ j₂) ^ 2 =
        1 + ∑ j₂ ∈ (Finset.univ : Finset (Fin n)).erase j₁, (colInner A j₁ j₂) ^ 2 := fun j₁ => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), hcoh.1 j₁, one_pow]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hoff_ub : ∑ j₁ : Fin n, ∑ j₂ ∈ (Finset.univ : Finset (Fin n)).erase j₁, (colInner A j₁ j₂) ^ 2 ≤
        (n : ℝ) * ((n - 1 : Nat) : ℝ) * μ ^ 2 := by
      calc ∑ j₁ : Fin n, ∑ j₂ ∈ (Finset.univ : Finset (Fin n)).erase j₁, (colInner A j₁ j₂) ^ 2
          ≤ ∑ j₁ : Fin n, ∑ _j₂ ∈ (Finset.univ : Finset (Fin n)).erase j₁, μ ^ 2 := by
            refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ hj₂ => ?_
            have hne := (Finset.mem_erase.mp hj₂).1
            have hab := hcoh.2 j₁ j₂ hne.symm
            rw [← sq_abs (colInner A j₁ j₂)]
            exact pow_le_pow_left₀ (abs_nonneg _) hab 2
        _ = (n : ℝ) * ((n - 1 : Nat) : ℝ) * μ ^ 2 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              mul_assoc]
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmul : (n : ℝ) ^ 2 ≤ (m : ℝ) * ((n : ℝ) + (n : ℝ) * ((n - 1 : Nat) : ℝ) * μ ^ 2) := by
    have h1 := le_trans hgram_sq hgram_ub
    calc (n : ℝ) ^ 2 ≤ ((n : ℝ) + (n : ℝ) * ((n - 1 : Nat) : ℝ) * μ ^ 2) * (m : ℝ) :=
          (div_le_iff₀ hm_pos).mp h1
      _ = (m : ℝ) * ((n : ℝ) + (n : ℝ) * ((n - 1 : Nat) : ℝ) * μ ^ 2) := by ring
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.cast_zero, zero_sub, Nat.zero_sub, mul_zero, zero_mul, neg_nonpos]
    exact Nat.cast_nonneg m
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hmul_n : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) * ((m : ℝ) + (m : ℝ) * ((n - 1 : Nat) : ℝ) * μ ^ 2) := by
      linarith
    have := le_of_mul_le_mul_left hmul_n hn_pos
    linarith

/-- **Coherence-to-`RIP-2` Gershgorin Theorem:**
Any matrix `A` with unit columns and nonnegative pairwise coherence `≤ μ` satisfies
`HasRIP2 A k ((k - 1) * μ) 1`. -/
theorem coherence_to_rip2 {m n k : Nat} (A : Fin m → Fin n → ℝ) {μ : ℝ}
    (hμ : 0 ≤ μ) (hcoh : HasBoundedCoherence A μ) :
    HasRIP2 A k ((k - 1 : Nat) * μ) 1 := by
  intro x hx
  let S := supportSet x
  have hS_card : S.card ≤ k := hx
  have hl2_x : l2NormSq x = ∑ j ∈ S, (x j) ^ 2 := by
    unfold l2NormSq
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro j _ hjS
    have h0 : x j = 0 := by by_contra h; exact hjS ((mem_supportSet_iff x j).mpr h)
    simp [h0]
  have hAx_expand : l2NormSq (matrixMulVec A x) =
      l2NormSq x + ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, x j₁ * x j₂ * colInner A j₁ j₂ := by
    have hmul_S : ∀ i : Fin m, matrixMulVec A x i = ∑ j ∈ S, A i j * x j := fun i => by
      unfold matrixMulVec
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hjS
      have h0 : x j = 0 := by by_contra h; exact hjS ((mem_supportSet_iff x j).mpr h)
      simp [h0]
    conv_lhs => unfold l2NormSq
    simp_rw [hmul_S, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j₁; rw [Finset.sum_comm]
    have hterm : ∀ j₁ ∈ S, (∑ j₂ ∈ S, ∑ i : Fin m, A i j₁ * x j₁ * (A i j₂ * x j₂)) =
        (x j₁) ^ 2 + ∑ j₂ ∈ S.erase j₁, x j₁ * x j₂ * colInner A j₁ j₂ := fun j₁ hj₁ => by
      rw [← Finset.add_sum_erase S _ hj₁]
      congr 1
      · have h1 : (∑ i : Fin m, A i j₁ * x j₁ * (A i j₁ * x j₁)) =
            (x j₁) ^ 2 * colInner A j₁ j₁ := by
          unfold colInner
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, hcoh.1 j₁, mul_one]
      · refine Finset.sum_congr rfl fun j₂ _ => ?_
        unfold colInner
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← hl2_x]
  have hoff_abs : |∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, x j₁ * x j₂ * colInner A j₁ j₂| ≤
      ((k - 1 : Nat) : ℝ) * μ * l2NormSq x := by
    have h1 : |∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, x j₁ * x j₂ * colInner A j₁ j₂| ≤
        ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, |x j₁ * x j₂ * colInner A j₁ j₂| :=
      le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    have h2 : ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, |x j₁ * x j₂ * colInner A j₁ j₂| ≤
        μ * ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, |x j₁| * |x j₂| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j₂ hj₂ => ?_
      have hne : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂).1
      rw [abs_mul, abs_mul]
      calc |x j₁| * |x j₂| * |colInner A j₁ j₂|
          ≤ |x j₁| * |x j₂| * μ :=
            mul_le_mul_of_nonneg_left (hcoh.2 j₁ j₂ hne.symm) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = μ * (|x j₁| * |x j₂|) := by ring
    have h3 : 2 * ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, |x j₁| * |x j₂| ≤
        ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, ((x j₁) ^ 2 + (x j₂) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j₂ _ => ?_
      have hsq : 0 ≤ (|x j₁| - |x j₂|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (x j₁), sq_abs (x j₂)]
    have h4 : ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, ((x j₁) ^ 2 + (x j₂) ^ 2) =
        2 * ((S.card - 1 : Nat) : ℝ) * l2NormSq x := by
      have ha : ∑ j₁ ∈ S, ∑ _j₂ ∈ S.erase j₁, (x j₁) ^ 2 = ((S.card - 1 : Nat) : ℝ) * l2NormSq x := by
        rw [hl2_x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem hj₁, nsmul_eq_mul, mul_comm]
      have hb : ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, (x j₂) ^ 2 = ((S.card - 1 : Nat) : ℝ) * l2NormSq x := by
        have hswap : ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, (x j₂) ^ 2 =
            ∑ j₂ ∈ S, ∑ _j₁ ∈ S.erase j₂, (x j₂) ^ 2 := by
          have hif1 : ∀ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, (x j₂) ^ 2 =
              ∑ j₂ ∈ S, if j₁ ≠ j₂ then (x j₂) ^ 2 else 0 := fun j₁ _ => by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j₂; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
          have hif2 : ∀ j₂ ∈ S, ∑ j₁ ∈ S.erase j₂, (x j₂) ^ 2 =
              ∑ j₁ ∈ S, if j₁ ≠ j₂ then (x j₂) ^ 2 else 0 := fun j₂ _ => by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j₁; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
          rw [Finset.sum_congr rfl hif1, Finset.sum_comm, Finset.sum_congr rfl hif2]
        rw [hswap, hl2_x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem hj₂, nsmul_eq_mul, mul_comm]
      simp_rw [Finset.sum_add_distrib, ha, hb]
      ring
    have h5 : ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, |x j₁| * |x j₂| ≤ ((k - 1 : Nat) : ℝ) * l2NormSq x := by
      have hSc : ((S.card - 1 : Nat) : ℝ) ≤ ((k - 1 : Nat) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right hS_card 1
      have h6 : ((S.card - 1 : Nat) : ℝ) * l2NormSq x ≤ ((k - 1 : Nat) : ℝ) * l2NormSq x :=
        mul_le_mul_of_nonneg_right hSc (l2NormSq_nonneg x)
      linarith
    calc |∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, x j₁ * x j₂ * colInner A j₁ j₂|
        ≤ μ * ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, |x j₁| * |x j₂| := le_trans h1 h2
      _ ≤ μ * (((k - 1 : Nat) : ℝ) * l2NormSq x) := mul_le_mul_of_nonneg_left h5 hμ
      _ = ((k - 1 : Nat) : ℝ) * μ * l2NormSq x := by ring
  rw [hAx_expand]
  rcases abs_le.mp hoff_abs with ⟨hlo, hhi⟩
  constructor <;> linarith

/-- **DeVore (2007) Polynomial Evaluation Matrix (`doi:10.1016/j.jco.2007.04.002`):**
Normalized by `1 / √p`, evaluation of degree-`≤ r` polynomials over `ZMod p` on `(α, P(α))`
gives an `(p² × p^{r+1})` matrix with unit columns and coherence `≤ r / p`, hence
`(k, (k - 1) * r / p)`-`RIP-2` (`m = p² ≥ Ω(k² r² / δ²)`). -/
noncomputable def devorePolyMat (p r : Nat) [Fact p.Prime] :
    (ZMod p × ZMod p) → (Fin (r + 1) → ZMod p) → ℝ :=
  fun y c => if y.2 = ∑ i : Fin (r + 1), c i * y.1 ^ i.1 then 1 / Real.sqrt (p : ℝ) else 0

private noncomputable def evalVecPoly {p r : Nat} (c : Fin (r + 1) → ZMod p) : Polynomial (ZMod p) :=
  ∑ i : Fin (r + 1), Polynomial.C (c i) * Polynomial.X ^ i.1

private theorem evalVecPoly_eval {p r : Nat} (c : Fin (r + 1) → ZMod p) (α : ZMod p) :
    (evalVecPoly c).eval α = ∑ i : Fin (r + 1), c i * α ^ i.1 := by
  unfold evalVecPoly
  simp [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]

private theorem evalVecPoly_natDegree_le {p r : Nat} (c : Fin (r + 1) → ZMod p) :
    (evalVecPoly c).natDegree ≤ r := by
  unfold evalVecPoly
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun i _ => ?_
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.lt_succ_iff.mp i.isLt)

private theorem evalVecPoly_injective {p r : Nat} [Fact p.Prime] :
    Function.Injective (evalVecPoly (p := p) (r := r)) := by
  intro c₁ c₂ heq
  funext i
  have hc : (evalVecPoly c₁).coeff i.1 = (evalVecPoly c₂).coeff i.1 := by rw [heq]
  have hcoef : ∀ c : Fin (r + 1) → ZMod p, (evalVecPoly c).coeff i.1 = c i := fun c => by
    unfold evalVecPoly
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  rw [hcoef c₁, hcoef c₂] at hc
  exact hc

/-- **DeVore '07 Coherence & `RIP-2` Theorem (`doi:10.1016/j.jco.2007.04.002`):**
Every distinct pair of coefficient tuples `c₁ ≠ c₂` of degree `≤ r` agrees on at most `r` points of
`ZMod p`, giving unit columns, pairwise coherence `≤ r / p`, and `(k, (k - 1) * r / p)`-`RIP-2`. -/
theorem devore07_poly_matrix_coherence_and_rip2 (p r k : Nat) [Fact p.Prime] :
    (∀ y : ZMod p × ZMod p, ∀ c : Fin (r + 1) → ZMod p,
      devorePolyMat p r y c = 0 ∨ devorePolyMat p r y c = 1 / Real.sqrt (p : ℝ)) ∧
    (∀ c : Fin (r + 1) → ZMod p,
      ∑ y : ZMod p × ZMod p, (devorePolyMat p r y c) ^ 2 = 1) ∧
    (∀ c₁ c₂ : Fin (r + 1) → ZMod p, c₁ ≠ c₂ →
      |∑ y : ZMod p × ZMod p, devorePolyMat p r y c₁ * devorePolyMat p r y c₂| ≤ (r : ℝ) / (p : ℝ)) ∧
    (∀ e : Fin (p * p) ≃ (ZMod p × ZMod p), ∀ eC : Fin (p ^ (r + 1)) ≃ (Fin (r + 1) → ZMod p),
      HasRIP2 (fun i j => devorePolyMat p r (e i) (eC j)) k ((k - 1 : Nat) * ((r : ℝ) / (p : ℝ))) 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hsq_p : (1 / Real.sqrt (p : ℝ)) ^ 2 = 1 / (p : ℝ) := by
    rw [one_div, inv_pow, Real.sq_sqrt hp_pos_r.le, one_div]
  have h01 : ∀ y : ZMod p × ZMod p, ∀ c : Fin (r + 1) → ZMod p,
      devorePolyMat p r y c = 0 ∨ devorePolyMat p r y c = 1 / Real.sqrt (p : ℝ) := fun y c => by
    unfold devorePolyMat; split_ifs <;> simp
  have hunit : ∀ c : Fin (r + 1) → ZMod p,
      ∑ y : ZMod p × ZMod p, (devorePolyMat p r y c) ^ 2 = 1 := fun c => by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ α : ZMod p,
        ∑ β : ZMod p, (devorePolyMat p r (α, β) c) ^ 2 = 1 / (p : ℝ) := fun α => by
      unfold devorePolyMat
      rw [Finset.sum_eq_single (∑ i : Fin (r + 1), c i * α ^ i.1)]
      · simp
      · intro β _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, ZMod.card]
    rw [nsmul_eq_mul, mul_one_div_cancel hp_pos_r.ne']
  have hcoh : ∀ c₁ c₂ : Fin (r + 1) → ZMod p, c₁ ≠ c₂ →
      |∑ y : ZMod p × ZMod p, devorePolyMat p r y c₁ * devorePolyMat p r y c₂| ≤ (r : ℝ) / (p : ℝ) := by
    intro c₁ c₂ hne
    have hpoly_ne : evalVecPoly c₁ - evalVecPoly c₂ ≠ 0 :=
      sub_ne_zero.mpr fun h => hne (evalVecPoly_injective h)
    have hdeg : (evalVecPoly c₁ - evalVecPoly c₂).natDegree ≤ r :=
      le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (evalVecPoly_natDegree_le c₁) (evalVecPoly_natDegree_le c₂))
    let agree := Finset.univ.filter fun α : ZMod p =>
      (∑ i : Fin (r + 1), c₁ i * α ^ i.1) = ∑ i : Fin (r + 1), c₂ i * α ^ i.1
    have hagree_le : agree.card ≤ r := by
      have hsub : agree ⊆ (evalVecPoly c₁ - evalVecPoly c₂).roots.toFinset := by
        intro α hα
        have heq := (Finset.mem_filter.mp hα).2
        have hev : (evalVecPoly c₁ - evalVecPoly c₂).eval α = 0 := by
          rw [Polynomial.eval_sub, evalVecPoly_eval, evalVecPoly_eval, sub_eq_zero]
          exact heq
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly_ne).mpr hev)
      calc agree.card ≤ (evalVecPoly c₁ - evalVecPoly c₂).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (evalVecPoly c₁ - evalVecPoly c₂).roots.card := Multiset.toFinset_card_le _
        _ ≤ (evalVecPoly c₁ - evalVecPoly c₂).natDegree := Polynomial.card_roots' _
        _ ≤ r := hdeg
    have hsum_eq : ∑ y : ZMod p × ZMod p, devorePolyMat p r y c₁ * devorePolyMat p r y c₂ =
        (agree.card : ℝ) / (p : ℝ) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ α : ZMod p,
          ∑ β : ZMod p, devorePolyMat p r (α, β) c₁ * devorePolyMat p r (α, β) c₂ =
          if α ∈ agree then 1 / (p : ℝ) else 0 := fun α => by
        unfold devorePolyMat
        by_cases hα : α ∈ agree
        · have heq := (Finset.mem_filter.mp hα).2
          rw [Finset.sum_eq_single (∑ i : Fin (r + 1), c₁ i * α ^ i.1)]
          · simp only [hα, ↓reduceIte, heq]
            calc (1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ))
                = (1 / Real.sqrt (p : ℝ)) ^ 2 := (sq _).symm
              _ = 1 / (p : ℝ) := hsq_p
          · intro β _ hne'; simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have hne : (∑ i : Fin (r + 1), c₁ i * α ^ i.1) ≠ ∑ i : Fin (r + 1), c₂ i * α ^ i.1 :=
            fun h => hα (Finset.mem_filter.mpr ⟨Finset.mem_univ α, h⟩)
          simp only [hα, ↓reduceIte]
          refine Finset.sum_eq_zero fun β _ => ?_
          split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hne
          · simp
          · simp
          · simp
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_eq, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp_pos_r.le)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hagree_le) hp_pos_r.le
  refine ⟨h01, hunit, hcoh, fun e eC => ?_⟩
  refine coherence_to_rip2 _ (div_nonneg (Nat.cast_nonneg _) hp_pos_r.le) ⟨?_, ?_⟩
  · intro j
    unfold colInner
    rw [Fintype.sum_equiv e (fun i => devorePolyMat p r (e i) (eC j) * devorePolyMat p r (e i) (eC j))
      (fun y => (devorePolyMat p r y (eC j)) ^ 2) (fun i => by rw [sq])]
    exact hunit (eC j)
  · intro j₁ j₂ hne
    unfold colInner
    rw [Fintype.sum_equiv e (fun i => devorePolyMat p r (e i) (eC j₁) * devorePolyMat p r (e i) (eC j₂))
      (fun y => devorePolyMat p r y (eC j₁) * devorePolyMat p r y (eC j₂)) (fun _ => rfl)]
    exact hcoh (eC j₁) (eC j₂) (fun h => hne (eC.injective h))

/-- **BDFKK '11 Flat-to-Signed-`RIP-2` Dyadic Doubling Upgrade (`doi:10.1215/00127094-1384809`):**
If a unit-column matrix `A` satisfies the disjoint flat inner-product bound
`|⟨A 1_{S₁}, A 1_{S₂}⟩| ≤ θ * √(|S₁| * |S₂|)` for all disjoint `S₁, S₂` of size `≤ k`,
then for every `ℓ : Nat` and disjoint `S⁺, S⁻` with `(S⁺).card ≤ min k (2 ^ ℓ)` and
`(S⁻).card ≤ min k (2 ^ ℓ)`:
1. `|‖A 1_S‖₂² - |S|| ≤ ℓ * θ * |S|` for every `|S| ≤ min k (2 ^ ℓ)`;
2. `|‖A (1_{S⁺} - 1_{S⁻})‖₂² - (|S⁺| + |S⁻|)| ≤ (ℓ + 1) * θ * (|S⁺| + |S⁻|)`. -/
theorem bdfkk11_flat_signed_rip {m n k : Nat} (A : Fin m → Fin n → ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ)
    (hunit : ∀ j : Fin n, l2NormSq (matrixMulVec A (indicatorVec {j})) = 1)
    (hflat : ∀ S₁ S₂ : Finset (Fin n), Disjoint S₁ S₂ → S₁.card ≤ k → S₂.card ≤ k →
      |∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i * matrixMulVec A (indicatorVec S₂) i| ≤
        θ * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ))) :
    (∀ ℓ : Nat, ∀ S : Finset (Fin n), S.card ≤ k → S.card ≤ 2 ^ ℓ →
      |l2NormSq (matrixMulVec A (indicatorVec S)) - (S.card : ℝ)| ≤
        (ℓ : ℝ) * θ * (S.card : ℝ)) ∧
    (∀ ℓ : Nat, ∀ S₁ S₂ : Finset (Fin n), Disjoint S₁ S₂ →
      S₁.card ≤ k → S₂.card ≤ k → S₁.card ≤ 2 ^ ℓ → S₂.card ≤ 2 ^ ℓ →
      |l2NormSq (matrixMulVec A (fun j => indicatorVec S₁ j - indicatorVec S₂ j)) -
          ((S₁.card : ℝ) + (S₂.card : ℝ))| ≤
        ((ℓ + 1 : Nat) : ℝ) * θ * ((S₁.card : ℝ) + (S₂.card : ℝ))) := by
  have hamgm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2 * Real.sqrt (a * b) ≤ a + b := fun a b ha hb => by
    rw [Real.sqrt_mul ha]
    have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hsingle : ∀ ℓ : Nat, ∀ S : Finset (Fin n), S.card ≤ k → S.card ≤ 2 ^ ℓ →
      |l2NormSq (matrixMulVec A (indicatorVec S)) - (S.card : ℝ)| ≤
        (ℓ : ℝ) * θ * (S.card : ℝ) := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro S _ hS1
        have hcases : S.card = 0 ∨ S.card = 1 := by simp at hS1; omega
        rcases hcases with h0 | h1
        · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
          subst hSe
          have hind : indicatorVec (∅ : Finset (Fin n)) = 0 := by funext j; simp [indicatorVec]
          rw [hind]
          have hm0 : matrixMulVec A 0 = 0 := by funext i; simp [matrixMulVec]
          rw [hm0]
          simp [l2NormSq]
        · rcases Finset.card_eq_one.mp h1 with ⟨j, rfl⟩
          rw [hunit j, Finset.card_singleton]
          simp
    | succ ℓ ih =>
        intro S hSk hS2
        by_cases hle : S.card ≤ 2 ^ ℓ
        · have h1 := ih S hSk hle
          have h2 : (ℓ : ℝ) * θ * (S.card : ℝ) ≤ ((ℓ + 1 : Nat) : ℝ) * θ * (S.card : ℝ) := by
            have : (ℓ : ℝ) ≤ ((ℓ + 1 : Nat) : ℝ) := by exact_mod_cast Nat.le_succ ℓ
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hθ) (Nat.cast_nonneg _)
          exact le_trans h1 h2
        · have hm_lt : S.card / 2 ≤ S.card := Nat.div_le_self S.card 2
          obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hm_lt
          let S₂ := S \ S₁
          have hS₂_card : S₂.card = S.card - S.card / 2 := by
            have hsum := Finset.card_sdiff_add_card_eq_card hS₁_sub
            change S₂.card + S₁.card = S.card at hsum
            omega
          have hS₁_le : S₁.card ≤ 2 ^ ℓ := by rw [hS₁_card]; rw [Nat.pow_succ] at hS2; omega
          have hS₂_le : S₂.card ≤ 2 ^ ℓ := by rw [hS₂_card]; rw [Nat.pow_succ] at hS2; omega
          have hdisj : Disjoint S₁ S₂ := by
            rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 hx1
          have hunion : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS₁_sub
          have hind_split : indicatorVec S = fun j => indicatorVec S₁ j + indicatorVec S₂ j := by
            funext j
            unfold indicatorVec
            have hmem : j ∈ S ↔ j ∈ S₁ ∨ j ∈ S₂ := by rw [← hunion, Finset.mem_union]
            have hnotboth : ¬(j ∈ S₁ ∧ j ∈ S₂) := fun ⟨h1, h2⟩ =>
              Finset.disjoint_left.mp hdisj h1 h2
            by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp_all
          have hmul_split : matrixMulVec A (indicatorVec S) =
              fun i => matrixMulVec A (indicatorVec S₁) i + matrixMulVec A (indicatorVec S₂) i := by
            rw [hind_split]; exact matrixMulVec_add A _ _
          have hl2_split : l2NormSq (matrixMulVec A (indicatorVec S)) =
              l2NormSq (matrixMulVec A (indicatorVec S₁)) +
              l2NormSq (matrixMulVec A (indicatorVec S₂)) +
              2 * ∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i * matrixMulVec A (indicatorVec S₂) i := by
            unfold l2NormSq
            rw [hmul_split]
            simp_rw [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
            ring
          have hcard_split : (S.card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
            have : S.card = S₁.card + S₂.card := by
              rw [← Finset.card_union_of_disjoint hdisj, hunion]
            exact_mod_cast this
          have hih1 := ih S₁ (by omega) hS₁_le
          have hih2 := ih S₂ (by omega) hS₂_le
          have hc := hflat S₁ S₂ hdisj (by omega) (by omega)
          have h2c : |2 * ∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i *
              matrixMulVec A (indicatorVec S₂) i| ≤ θ * (S.card : ℝ) := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            calc 2 * |∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i *
                  matrixMulVec A (indicatorVec S₂) i|
                ≤ 2 * (θ * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ))) :=
                  mul_le_mul_of_nonneg_left hc (by norm_num)
              _ = θ * (2 * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ))) := by ring
              _ ≤ θ * ((S₁.card : ℝ) + (S₂.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hamgm _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hθ
              _ = θ * (S.card : ℝ) := by rw [hcard_split]
          have htri : |l2NormSq (matrixMulVec A (indicatorVec S)) - (S.card : ℝ)| ≤
              |l2NormSq (matrixMulVec A (indicatorVec S₁)) - (S₁.card : ℝ)| +
              |l2NormSq (matrixMulVec A (indicatorVec S₂)) - (S₂.card : ℝ)| +
              |2 * ∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i *
                matrixMulVec A (indicatorVec S₂) i| := by
            have heq : l2NormSq (matrixMulVec A (indicatorVec S)) - (S.card : ℝ) =
                (l2NormSq (matrixMulVec A (indicatorVec S₁)) - (S₁.card : ℝ)) +
                (l2NormSq (matrixMulVec A (indicatorVec S₂)) - (S₂.card : ℝ)) +
                2 * ∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i *
                  matrixMulVec A (indicatorVec S₂) i := by
              rw [hl2_split, hcard_split]; ring
            rw [heq]
            exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
          have hsum_bd : (ℓ : ℝ) * θ * (S₁.card : ℝ) + (ℓ : ℝ) * θ * (S₂.card : ℝ) + θ * (S.card : ℝ) =
              ((ℓ + 1 : Nat) : ℝ) * θ * (S.card : ℝ) := by
            push_cast; rw [hcard_split]; ring
          linarith
  refine ⟨hsingle, fun ℓ S₁ S₂ hdisj h1k h2k h1l h2l => ?_⟩
  have hmul_sub : matrixMulVec A (fun j => indicatorVec S₁ j - indicatorVec S₂ j) =
      fun i => matrixMulVec A (indicatorVec S₁) i - matrixMulVec A (indicatorVec S₂) i :=
    matrixMulVec_sub A _ _
  have hl2_sub : l2NormSq (matrixMulVec A (fun j => indicatorVec S₁ j - indicatorVec S₂ j)) =
      l2NormSq (matrixMulVec A (indicatorVec S₁)) + l2NormSq (matrixMulVec A (indicatorVec S₂)) -
      2 * ∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i * matrixMulVec A (indicatorVec S₂) i := by
    unfold l2NormSq
    rw [hmul_sub]
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    simp_rw [mul_assoc]
    ring
  have hs1 := hsingle ℓ S₁ h1k h1l
  have hs2 := hsingle ℓ S₂ h2k h2l
  have hc := hflat S₁ S₂ hdisj h1k h2k
  have h2c : |2 * ∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i *
      matrixMulVec A (indicatorVec S₂) i| ≤ θ * ((S₁.card : ℝ) + (S₂.card : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i *
          matrixMulVec A (indicatorVec S₂) i|
        ≤ 2 * (θ * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = θ * (2 * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ))) := by ring
      _ ≤ θ * ((S₁.card : ℝ) + (S₂.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hamgm _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hθ
  have heq : l2NormSq (matrixMulVec A (fun j => indicatorVec S₁ j - indicatorVec S₂ j)) -
        ((S₁.card : ℝ) + (S₂.card : ℝ)) =
      (l2NormSq (matrixMulVec A (indicatorVec S₁)) - (S₁.card : ℝ)) +
      (l2NormSq (matrixMulVec A (indicatorVec S₂)) - (S₂.card : ℝ)) -
      2 * ∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i * matrixMulVec A (indicatorVec S₂) i := by
    rw [hl2_sub]; ring
  have htri : |l2NormSq (matrixMulVec A (fun j => indicatorVec S₁ j - indicatorVec S₂ j)) -
        ((S₁.card : ℝ) + (S₂.card : ℝ))| ≤
      |l2NormSq (matrixMulVec A (indicatorVec S₁)) - (S₁.card : ℝ)| +
      |l2NormSq (matrixMulVec A (indicatorVec S₂)) - (S₂.card : ℝ)| +
      |2 * ∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i * matrixMulVec A (indicatorVec S₂) i| := by
    calc |l2NormSq (matrixMulVec A (fun j => indicatorVec S₁ j - indicatorVec S₂ j)) -
          ((S₁.card : ℝ) + (S₂.card : ℝ))|
        = |(l2NormSq (matrixMulVec A (indicatorVec S₁)) - (S₁.card : ℝ)) +
            (l2NormSq (matrixMulVec A (indicatorVec S₂)) - (S₂.card : ℝ)) +
            (-(2 * ∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i *
              matrixMulVec A (indicatorVec S₂) i))| := by rw [heq]; ring_nf
      _ ≤ |(l2NormSq (matrixMulVec A (indicatorVec S₁)) - (S₁.card : ℝ)) +
            (l2NormSq (matrixMulVec A (indicatorVec S₂)) - (S₂.card : ℝ))| +
            |-(2 * ∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i *
              matrixMulVec A (indicatorVec S₂) i)| := abs_add_le _ _
      _ ≤ |l2NormSq (matrixMulVec A (indicatorVec S₁)) - (S₁.card : ℝ)| +
            |l2NormSq (matrixMulVec A (indicatorVec S₂)) - (S₂.card : ℝ)| +
            |2 * ∑ i : Fin m, matrixMulVec A (indicatorVec S₁) i *
              matrixMulVec A (indicatorVec S₂) i| := by
          rw [abs_neg]
          exact add_le_add (abs_add_le _ _) le_rfl
  have hsum_bd : (ℓ : ℝ) * θ * (S₁.card : ℝ) + (ℓ : ℝ) * θ * (S₂.card : ℝ) +
      θ * ((S₁.card : ℝ) + (S₂.card : ℝ)) =
      ((ℓ + 1 : Nat) : ℝ) * θ * ((S₁.card : ℝ) + (S₂.card : ℝ)) := by
    push_cast; ring
  linarith

/-- Open derandomization gap recorded explicitly: constructing an explicit deterministic
`m × n` matrix satisfying `(k, δ)`-`RIP-2` (`0 < δ < 1/2`) with optimal row count
`m ≤ C * k * (Nat.log 2 (n / k) + 1)` (breaking the `√m` square-root / `BDFKK '11`
`m^{1/2 + ε₀}` ceiling) remains open in this formalization. -/
def ExplicitOptimalL2RIPOpen (C : Nat) : Prop :=
  ∀ n k : Nat, 1 ≤ k → 2 * k ≤ n →
    ∃ m : Nat, m ≤ C * k * (Nat.log 2 (n / k) + 1) ∧
      ∃ A : Fin m → Fin n → ℝ, HasRIP2 A k (1 / 3) 1

end ZeroOneL2RIPObstruction

end PNP.BGIKSExpanderRIP1Core

