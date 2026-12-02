/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Krause–Waack Variation Ranks, Sign-Rank, and Cover–Schläfli Hyperplane Counting

This module establishes the communication-matrix foundations for the Krause–Waack (1991/1995)
variation-rank method and arbitrary-weight depth-2 threshold lower bounds:

1. **Communication Matrices, Real/Field Rank, & Sign-Rank (`Section 1`):**
   - Defines Boolean communication matrices `CommMat X Y := X → Y → Bool`, `{0, 1}` matrix
     embeddings `toMat01` over any semiring/field, `{±1}` sign matrices `toSignMat`, and
     distinct row/column counts `distinctRowCount` / `distinctColCount`.
   - Provides universe-polymorphic constructive factor rank `HasFactorRankU`, subadditivity
     `matrix_rank_add_leU`, and scalar invariance `matrix_rank_smul_leU`.
   - Defines real sign-representation `SignRepresents A M`, bounded sign-rank `HasSignRank M r`,
     and minimal sign-rank `signRank M` (unconditionally bounded by `Fintype.card X` and
     `Fintype.card Y`), with complement, transpose, submatrix pullback, and **arbitrary-weight
     linear threshold closure (`hasSignRank_thr_of_matRank`)**: any real threshold gate combining
     `s` bottom gates of matrix rank `≤ r_j` yields `signRank ≤ (∑ j, r_j) + 1`.

2. **Row Variation Along Orderings & Variation Rank (`Section 2`):**
   - Defines adjacent bit-transition counts `seqVariation` on Boolean lists and `rowVar`
     along a column ordering `e : Fin m ≃ Y`.
   - Proves the exact transition-index bijection counting vectors of length `m ≥ 1` with
     `seqVariation ≤ k`: `2 * ∑_{i ≤ k} C(m - 1, i)` (`card_vec_seqVariation_le`).
   - Proves `rowVar_comp_le_sum` (any Boolean combiner over `s` matrices has variation
     at most the sum of their variations along any shared ordering) and the Krause–Waack
     **variation-to-sign-rank polynomial bound** `hasSignRank_le_orderVar_add_one`: any matrix of
     row variation `≤ k` along some column ordering satisfies `signRank ≤ k + 1` via explicit
     half-integer root polynomials.
   - Connects rank-`1` Boolean rectangles (`HasLinearRectSignRank`) to both `HasOrderVar _ 1`
     and `HasSignRank`.

3. **Unconditional Cover–Schläfli Hyperplane Arrangement Counting (`Section 3`):**
   - Proves over every ordered field `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`)
     both the central hyperplane arrangement bound `cover_schlafli_central_bound`
     (`≤ 2 * ∑_{i=0}^{d-1} C(N - 1, i)`) and the sharp affine hyperplane bound
     `cover_schlafli_affine_bound` (`≤ ∑_{i=0}^d C(N, i)`), via convex interpolation onto
     kernel hyperplanes without topology or general-position assumptions.
   - Derives `signRank_distinctRows_le`, `thr_top_gate_distinct_functions_le`, and the generic
     Krause–Waack `THR ∘ G` gate-count bounds (`thr_gateCount_lb_of_distinctRows`,
     `thr_gateCount_lb_of_matRank`, `thr_gateCount_lb_of_signRank`).

## References

- Matthias Krause and Stephan Waack (1991/1995), *Variation Ranks of Communication Matrices and
  Lower Bounds for Depth-Two Circuits Having Nearly Symmetric Gates with Unbounded Fan-In*,
  *FOCS* 1991, pp. 777–782 (`doi:10.1109/sfcs.1991.185448`); *Math. Systems Theory*
  28(6):553–564, 1995 (`doi:10.1007/bf01204170`).
- Ludwig Schläfli (1852/1901), *Theorie der vielfachen Kontinuität*; Thomas M. Cover (1965),
  *Geometrical and statistical properties of systems of linear inequalities with applications in
  pattern recognition*, IEEE Trans. Electronic Computers EC-14(3):326–334.
- Ramamohan Paturi and Janos Simon (1986), *Probabilistic communication complexity*, J. Comput.
  System Sci. 33(1):106–123.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrauseWaackVariationRankCore

open scoped BigOperators
open Matrix

/-! ## Section 1: Communication Matrices, Matrix Rank, and Sign-Rank -/

/-- A finite two-party Boolean communication matrix over row type `X` and column type `Y`. -/
abbrev CommMat (X Y : Type*) := X → Y → Bool

/-- `{0, 1}` embedding of a Boolean into an arbitrary semiring with `0` and `1`. -/
def boolZeroOne (R : Type*) [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- `{±1}` signed embedding (`true ↦ +1`, `false ↦ -1`) into a ring `R`. -/
def boolSign (R : Type*) [One R] [Neg R] (b : Bool) : R :=
  if b then 1 else -1

/-- `{0, 1}` matrix associated with a Boolean communication matrix `M`. -/
def toMat01 (R : Type*) [Zero R] [One R] {X Y : Type*} (M : CommMat X Y) : Matrix X Y R :=
  Matrix.of fun x y => boolZeroOne R (M x y)

/-- `{±1}` sign matrix (`true ↦ +1`, `false ↦ -1`) associated with `M`. -/
def toSignMat (R : Type*) [One R] [Neg R] {X Y : Type*} (M : CommMat X Y) : Matrix X Y R :=
  Matrix.of fun x y => boolSign R (M x y)

/-- Universe-polymorphic outer-product rank decomposition `A = ∑ t < r, vecMulVec (u t) (v t)`. -/
def HasFactorRankU {X Y F : Type*} [CommSemiring F] (A : Matrix X Y F) (r : Nat) : Prop :=
  ∃ (u : Fin r → X → F) (v : Fin r → Y → F),
    A = ∑ t : Fin r, Matrix.vecMulVec (u t) (v t)

/-- Any matrix admitting a length-`r` factor decomposition over a field has `Matrix.rank ≤ r`. -/
theorem rank_le_of_hasFactorRankU {X Y F : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Field F] {A : Matrix X Y F} {r : Nat} (h : HasFactorRankU A r) : A.rank ≤ r := by
  classical
  obtain ⟨u, v, rfl⟩ := h
  let U : Matrix X (Fin r) F := Matrix.of fun i t => u t i
  let V : Matrix (Fin r) Y F := Matrix.of fun t j => v t j
  have hmul : (∑ t : Fin r, Matrix.vecMulVec (u t) (v t)) = U * V := by
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec, U, V]
  rw [hmul]
  exact (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans (Fintype.card_fin r).le)

/-- Converse of `rank_le_of_hasFactorRankU`: every finite matrix over a field admits an exact
factor decomposition of size `A.rank`. -/
theorem matrix_hasFactorRankU_rank {X Y F : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Field F] (A : Matrix X Y F) :
    HasFactorRankU A A.rank := by
  let R : Submodule F (X → F) := LinearMap.range A.mulVecLin
  have hfin : Module.finrank F R = A.rank := rfl
  let b : Module.Basis (Fin A.rank) F R := Module.finBasisOfFinrankEq F R hfin
  let colMem : ∀ j : Y, A.mulVec (Pi.single j 1) ∈ R := fun j => ⟨Pi.single j 1, rfl⟩
  refine ⟨fun t i => (b t : X → F) i,
          fun t j => b.repr ⟨A.mulVec (Pi.single j 1), colMem j⟩ t, ?_⟩
  ext i j
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hrepr := congrArg (fun v : R => (v : X → F) i)
    (b.sum_repr ⟨A.mulVec (Pi.single j 1), colMem j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hrepr
  have hcol : A.mulVec (Pi.single j 1) i = A i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hcol, ← hrepr]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- Subadditivity of matrix rank over any field: `(A + B).rank ≤ A.rank + B.rank`. -/
theorem matrix_rank_add_leU {X Y F : Type*} [Fintype Y] [Field F]
    (A B : Matrix X Y F) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hsub : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  exact (Submodule.finrank_mono hsub).trans (by omega)

/-- Scalar multiplication cannot increase matrix rank: `(c • A).rank ≤ A.rank`. -/
theorem matrix_rank_smul_leU {X Y F : Type*} [Fintype Y] [Field F]
    (c : F) (A : Matrix X Y F) : (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

/-- Negating a matrix preserves rank: `(-A).rank = A.rank`. -/
theorem matrix_rank_neg_eqU {X Y F : Type*} [Fintype Y] [Field F]
    (A : Matrix X Y F) : (-A).rank = A.rank := by
  have h1 : (-A).rank ≤ A.rank := by
    rw [show -A = (-1 : F) • A by simp]
    exact matrix_rank_smul_leU (-1) A
  have h2 : A.rank ≤ (-A).rank := by
    conv_lhs => rw [show A = (-1 : F) • (-A) by simp]
    exact matrix_rank_smul_leU (-1) (-A)
  exact le_antisymm h1 h2

/-- Number of distinct rows `x ↦ M x` of a finite communication matrix `M`. -/
def distinctRowCount {X Y : Type*} [Fintype X] [Fintype Y] (M : CommMat X Y) : Nat :=
  (Finset.univ.image M).card

/-- Number of distinct columns `y ↦ (fun x => M x y)` of a finite communication matrix `M`. -/
def distinctColCount {X Y : Type*} [Fintype X] [Fintype Y] (M : CommMat X Y) : Nat :=
  (Finset.univ.image (fun y x => M x y)).card

/-- A matrix `A : Matrix X Y ℝ` sign-represents `M` iff every entry is nonzero with the exact
sign of `boolSign ℝ (M x y)` (`true ↦ > 0`, `false ↦ < 0`). -/
def SignRepresents {X Y : Type*} (A : Matrix X Y ℝ) (M : CommMat X Y) : Prop :=
  ∀ x y, (M x y = true → 0 < A x y) ∧ (M x y = false → A x y < 0)

/-- Equivalent multiplicative characterization of `SignRepresents`: `0 < A x y * boolSign ℝ (M x y)`
for every `(x, y)`. -/
theorem signRepresents_iff_mul_pos {X Y : Type*} (A : Matrix X Y ℝ) (M : CommMat X Y) :
    SignRepresents A M ↔ ∀ x y, 0 < A x y * boolSign ℝ (M x y) := by
  constructor
  · intro h x y
    rcases h x y with ⟨ht, hf⟩
    cases hm : M x y with
    | true => simpa [boolSign, hm] using ht hm
    | false =>
        have hlt := hf hm
        simp only [boolSign, hm, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, neg_pos]
        exact hlt
  · intro h x y
    have hp := h x y
    constructor
    · intro ht
      simpa [boolSign, ht] using hp
    · intro hf
      simp only [boolSign, hf, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, neg_pos] at hp
      exact hp

/-- `M` has real sign-rank at most `r` iff some real matrix `A` of rank `≤ r` sign-represents `M`. -/
def HasSignRank {X Y : Type*} [Fintype X] [Fintype Y] (M : CommMat X Y) (r : Nat) : Prop :=
  ∃ A : Matrix X Y ℝ, A.rank ≤ r ∧ SignRepresents A M

/-- `SignRepresents` holds trivially for the `{±1}` matrix `toSignMat ℝ M`. -/
theorem signRepresents_toSignMat {X Y : Type*} (M : CommMat X Y) :
    SignRepresents (toSignMat ℝ M) M := by
  intro x y
  constructor <;> intro h <;> simp [toSignMat, boolSign, h]

/-- Every finite communication matrix has sign-rank at most `Fintype.card X`. -/
theorem hasSignRank_card_rows {X Y : Type*} [Fintype X] [Fintype Y] (M : CommMat X Y) :
    HasSignRank M (Fintype.card X) :=
  ⟨toSignMat ℝ M, Matrix.rank_le_card_height (toSignMat ℝ M), signRepresents_toSignMat M⟩

/-- Every finite communication matrix has sign-rank at most `Fintype.card Y`. -/
theorem hasSignRank_card_cols {X Y : Type*} [Fintype X] [Fintype Y] (M : CommMat X Y) :
    HasSignRank M (Fintype.card Y) :=
  ⟨toSignMat ℝ M, Matrix.rank_le_card_width (toSignMat ℝ M), signRepresents_toSignMat M⟩

section
open Classical

/-- Exact real sign-rank of a finite communication matrix `M`. -/
noncomputable def signRank {X Y : Type*} [Fintype X] [Fintype Y] (M : CommMat X Y) : Nat :=
  Nat.find ⟨Fintype.card X, hasSignRank_card_rows M⟩

/-- `signRank M ≤ r` whenever `HasSignRank M r`. -/
theorem signRank_le {X Y : Type*} [Fintype X] [Fintype Y] {M : CommMat X Y} {r : Nat}
    (h : HasSignRank M r) : signRank M ≤ r :=
  Nat.find_min' ⟨Fintype.card X, hasSignRank_card_rows M⟩ h

/-- The minimal witness `signRank M` itself satisfies `HasSignRank M (signRank M)`. -/
theorem hasSignRank_signRank {X Y : Type*} [Fintype X] [Fintype Y] (M : CommMat X Y) :
    HasSignRank M (signRank M) :=
  Nat.find_spec ⟨Fintype.card X, hasSignRank_card_rows M⟩

end

/-- Lower-bound characterization: if no matrix of rank `< r` sign-represents `M`, then
`r ≤ signRank M`. -/
theorem le_signRank_of_forall_not {X Y : Type*} [Fintype X] [Fintype Y] {M : CommMat X Y}
    {r : Nat} (h : ∀ k < r, ¬ HasSignRank M k) : r ≤ signRank M := by
  by_contra hlt
  have hlt' : signRank M < r := Nat.lt_of_not_ge hlt
  exact h (signRank M) hlt' (hasSignRank_signRank M)

/-- Monotonicity of `HasSignRank` in the rank bound. -/
theorem hasSignRank_mono {X Y : Type*} [Fintype X] [Fintype Y] {M : CommMat X Y} {r r' : Nat}
    (h : HasSignRank M r) (hrr' : r ≤ r') : HasSignRank M r' :=
  let ⟨A, hr, hsig⟩ := h
  ⟨A, hr.trans hrr', hsig⟩

/-- Negating a Boolean communication matrix preserves sign-rank bounds (`SignRepresents (-A) (!M)`). -/
theorem hasSignRank_neg {X Y : Type*} [Fintype X] [Fintype Y] {M : CommMat X Y} {r : Nat}
    (h : HasSignRank M r) : HasSignRank (fun x y => !(M x y)) r := by
  obtain ⟨A, hr, hsig⟩ := h
  refine ⟨-A, (matrix_rank_neg_eqU A).symm ▸ hr, fun x y => ?_⟩
  rcases hsig x y with ⟨ht, hf⟩
  cases hm : M x y <;> simp [hm, ht, hf]

/-- Transposing a communication matrix preserves sign-rank bounds. -/
theorem hasSignRank_transpose {X Y : Type*} [Fintype X] [Fintype Y] {M : CommMat X Y} {r : Nat}
    (h : HasSignRank M r) : HasSignRank (fun y x => M x y) r := by
  obtain ⟨A, hr, hsig⟩ := h
  refine ⟨Aᵀ, ?_, fun y x => hsig x y⟩
  simpa [Matrix.rank_transpose] using hr

/-- Pulling back a communication matrix along arbitrary maps `fX : X' → X` and `fY : Y' → Y`
(including submatrix restriction) never increases sign-rank. -/
theorem hasSignRank_submatrix {X X' Y Y' : Type*} [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] {M : CommMat X Y} (fX : X' → X) (fY : Y' → Y) {r : Nat}
    (h : HasSignRank M r) : HasSignRank (fun x' y' => M (fX x') (fY y')) r := by
  obtain ⟨A, hr, hsig⟩ := h
  refine ⟨A.submatrix fX fY, (Matrix.rank_submatrix_le A fX fY).trans hr,
    fun x' y' => hsig (fX x') (fY y')⟩

/-- Submatrix monotonicity for `signRank`. -/
theorem signRank_submatrix_le {X X' Y Y' : Type*} [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] (M : CommMat X Y) (fX : X' → X) (fY : Y' → Y) :
    signRank (fun x' y' => M (fX x') (fY y')) ≤ signRank M :=
  signRank_le (hasSignRank_submatrix fX fY (hasSignRank_signRank M))

/-- Any constant matrix `Matrix.of (fun _ _ => c)` has rank at most `1`. -/
theorem constMatrix_rank_le_one {X Y F : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Field F]
    (c : F) : (Matrix.of (fun (_ : X) (_ : Y) => c)).rank ≤ 1 := by
  refine rank_le_of_hasFactorRankU ⟨fun _ _ => c, fun _ _ => 1, ?_⟩
  ext x y
  simp [Matrix.vecMulVec_apply]

/-- Helper: matrix rank is subadditive over finite sums. -/
theorem matrix_rank_sum_le {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]
    {ι : Type*} (s : Finset ι) (M : ι → Matrix X Y F) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (matrix_rank_add_leU _ _).trans (Nat.add_le_add_left ih _)

/-- **Arbitrary-Weight Linear Threshold Sign-Rank Bound (`hasSignRank_thr_of_matRank`):**
If `f(x, y) = decide (θ ≤ ∑ j < s, w_j · g_j(x, y))` with unrestricted real weights `w_j : ℝ`
and threshold `θ : ℝ`, where each Boolean gate `g_j` satisfies `(toMat01 ℝ (g j)).rank ≤ r j`,
then `HasSignRank f ((∑ j, r j) + 1)`. -/
theorem hasSignRank_thr_of_matRank {X Y : Type*} [Fintype X] [Fintype Y] {s : Nat}
    (g : Fin s → CommMat X Y) (r : Fin s → Nat)
    (hr : ∀ j, (toMat01 ℝ (g j)).rank ≤ r j)
    (w : Fin s → ℝ) (θ : ℝ) :
    HasSignRank (fun x y => decide (θ ≤ ∑ j : Fin s, w j * boolZeroOne ℝ (g j x y)))
      ((∑ j : Fin s, r j) + 1) := by
  classical
  let evalSum : X → Y → ℝ := fun x y => ∑ j : Fin s, w j * boolZeroOne ℝ (g j x y)
  let f : CommMat X Y := fun x y => decide (θ ≤ evalSum x y)
  let negPts : Finset (X × Y) := Finset.univ.filter (fun p => f p.1 p.2 = false)
  let gapVals : Finset ℝ := negPts.image (fun p => θ - evalSum p.1 p.2)
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ negPts, δ ≤ θ - evalSum p.1 p.2 := by
    by_cases hne : gapVals.Nonempty
    · refine ⟨gapVals.min' hne, ?_,
        fun p hp => Finset.min'_le gapVals _ (Finset.mem_image_of_mem _ hp)⟩
      obtain ⟨p, hp, _⟩ := Finset.mem_image.mp (Finset.min'_mem gapVals hne)
      have hf : f p.1 p.2 = false := (Finset.mem_filter.mp hp).2
      have hlt : evalSum p.1 p.2 < θ := by
        by_contra hge
        have hle : θ ≤ evalSum p.1 p.2 := le_of_not_gt hge
        have ht : f p.1 p.2 = true := decide_eq_true hle
        rw [ht] at hf
        cases hf
      linarith
    · refine ⟨1, zero_lt_one, fun p hp => ?_⟩
      exfalso
      exact hne ⟨θ - evalSum p.1 p.2, Finset.mem_image_of_mem _ hp⟩
  obtain ⟨δ, hδpos, hδle⟩ := hδ
  let θ' : ℝ := θ - δ / 2
  let J : Matrix X Y ℝ := Matrix.of (fun _ _ => -θ')
  let A : Matrix X Y ℝ := (∑ j : Fin s, w j • toMat01 ℝ (g j)) + J
  refine ⟨A, ?_, ?_⟩
  · have hrank_sum : (∑ j : Fin s, w j • toMat01 ℝ (g j)).rank ≤ ∑ j : Fin s, r j := by
      refine (matrix_rank_sum_le Finset.univ (fun j => w j • toMat01 ℝ (g j))).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      exact (matrix_rank_smul_leU (w j) (toMat01 ℝ (g j))).trans (hr j)
    have hrank_J : J.rank ≤ 1 := constMatrix_rank_le_one (-θ')
    exact (matrix_rank_add_leU _ _).trans (Nat.add_le_add hrank_sum hrank_J)
  · intro x y
    have hA : A x y = evalSum x y - θ' := by
      simp [A, J, evalSum, toMat01, Matrix.sum_apply, sub_eq_add_neg]
    rw [hA]
    constructor
    · intro ht
      have hle : θ ≤ evalSum x y := of_decide_eq_true ht
      dsimp only [θ']
      linarith
    · intro hf
      have hmem : (x, y) ∈ negPts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
      have hgap := hδle (x, y) hmem
      dsimp only [θ']
      linarith

/-- Uniform-bound specialization of `hasSignRank_thr_of_matRank` when every bottom gate has
matrix rank at most `R`. -/
theorem hasSignRank_thr_of_uniform_matRank {X Y : Type*} [Fintype X] [Fintype Y] {s R : Nat}
    (g : Fin s → CommMat X Y)
    (hr : ∀ j, (toMat01 ℝ (g j)).rank ≤ R)
    (w : Fin s → ℝ) (θ : ℝ) :
    HasSignRank (fun x y => decide (θ ≤ ∑ j : Fin s, w j * boolZeroOne ℝ (g j x y)))
      (s * R + 1) := by
  have h := hasSignRank_thr_of_matRank g (fun _ => R) hr w θ
  simpa using h

/-- Sign-rank bound for bottom gates combined with `{±1}` values `boolSign ℝ`. -/
theorem hasSignRank_thr_pm_of_matRank {X Y : Type*} [Fintype X] [Fintype Y] {s : Nat}
    (g : Fin s → CommMat X Y) (r : Fin s → Nat)
    (hr : ∀ j, (toMat01 ℝ (g j)).rank ≤ r j)
    (w : Fin s → ℝ) (θ : ℝ) :
    HasSignRank (fun x y => decide (θ ≤ ∑ j : Fin s, w j * boolSign ℝ (g j x y)))
      ((∑ j : Fin s, r j) + 1) := by
  have heq : ∀ x y,
      (∑ j : Fin s, w j * boolSign ℝ (g j x y)) =
        (∑ j : Fin s, (2 * w j) * boolZeroOne ℝ (g j x y)) - ∑ j : Fin s, w j := by
    intro x y
    calc
      ∑ j : Fin s, w j * boolSign ℝ (g j x y)
          = ∑ j : Fin s, ((2 * w j) * boolZeroOne ℝ (g j x y) - w j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              cases hgj : g j x y
              · simp [boolSign, boolZeroOne, hgj]
              · simp [boolSign, boolZeroOne, hgj]; ring
      _ = (∑ j : Fin s, (2 * w j) * boolZeroOne ℝ (g j x y)) - ∑ j : Fin s, w j := by
            rw [Finset.sum_sub_distrib]
  have hfun : (fun x y => decide (θ ≤ ∑ j : Fin s, w j * boolSign ℝ (g j x y))) =
      (fun x y => decide (θ + ∑ j : Fin s, w j ≤
        ∑ j : Fin s, (2 * w j) * boolZeroOne ℝ (g j x y))) := by
    funext x y
    rw [heq x y]
    exact decide_eq_decide.mpr (by constructor <;> intro h <;> linarith)
  rw [hfun]
  exact hasSignRank_thr_of_matRank g r hr (fun j => 2 * w j) (θ + ∑ j : Fin s, w j)

/-! ## Section 2: Row Variation Along Column Orderings and Variation Rank -/

/-- Number of adjacent `0 ↔ 1` transitions in a Boolean list. -/
def seqVariation : List Bool → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a ≠ b then 1 else 0) + seqVariation (b :: rest)

/-- `seqVariation` of any list `l` is at most `l.length - 1`. -/
theorem seqVariation_le_length_sub_one : ∀ l : List Bool, seqVariation l ≤ l.length - 1
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 0
  | _ :: b :: rest => by
      have ih := seqVariation_le_length_sub_one (b :: rest)
      simp only [seqVariation, List.length_cons] at ih ⊢
      split_ifs <;> omega

/-- `seqVariation` on list concatenation increases by at most `1` at the seam. -/
theorem seqVariation_append_le : ∀ l₁ l₂ : List Bool,
    seqVariation (l₁ ++ l₂) ≤ seqVariation l₁ + seqVariation l₂ + 1
  | [], l₂ => by simp [seqVariation]
  | [_], [] => by simp [seqVariation]
  | [_], _ :: _ => by simp [seqVariation]; split_ifs <;> omega
  | _ :: b :: rest, l₂ => by
      have ih := seqVariation_append_le (b :: rest) l₂
      simp only [List.cons_append, seqVariation] at ih ⊢
      omega

/-- Exact transition-index characterization of `seqVariation` on `List.ofFn f`. -/
theorem seqVariation_eq_count_flips : ∀ (m : Nat) (f : Fin m → Bool),
    seqVariation (List.ofFn f) =
      (Finset.univ.filter (fun i : Fin (m - 1) =>
        f ⟨i.1, by omega⟩ ≠ f ⟨i.1 + 1, by omega⟩)).card
  | 0, _ => by simp [seqVariation]
  | 1, f => by simp [seqVariation, Fin.eq_zero]
  | m + 2, f => by
      have ih := seqVariation_eq_count_flips (m + 1) (fun i : Fin (m + 1) => f i.succ)
      rw [List.ofFn_succ, show List.ofFn (fun i : Fin (m + 1) => f i.succ) =
        f 1 :: List.ofFn (fun i : Fin m => f i.succ.succ) from by rw [List.ofFn_succ]; rfl]
      simp only [seqVariation]
      have ih' : seqVariation (f 1 :: List.ofFn (fun i : Fin m => f i.succ.succ)) =
          (Finset.univ.filter (fun i : Fin m =>
            f ⟨i.1 + 1, by omega⟩ ≠ f ⟨i.1 + 2, by omega⟩)).card := by
        simpa [List.ofFn_succ] using ih
      rw [ih']
      have hcard : (Finset.univ.filter (fun i : Fin (m + 1) =>
            f ⟨i.1, by omega⟩ ≠ f ⟨i.1 + 1, by omega⟩)).card =
          (if f 0 ≠ f 1 then 1 else 0) +
            (Finset.univ.filter (fun j : Fin m =>
              f ⟨j.1 + 1, by omega⟩ ≠ f ⟨j.1 + 2, by omega⟩)).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        rfl
      exact hcard.symm

/-- Reconstruct a Boolean vector `Fin (m + 1) → Bool` from its initial bit `b0` and set of
adjacent transition indices `S : Finset (Fin m)`. -/
def vecOfFlips (m : Nat) (b0 : Bool) (S : Finset (Fin m)) (i : Fin (m + 1)) : Bool :=
  xor b0 (decide ((S.filter (fun j : Fin m => j.1 < i.1)).card % 2 = 1))

/-- Set of adjacent transition indices of a vector `f : Fin (m + 1) → Bool`. -/
def flipSet {m : Nat} (f : Fin (m + 1) → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => f i.castSucc ≠ f i.succ)

/-- `vecOfFlips` at index `0` equals `b0`. -/
theorem vecOfFlips_zero (m : Nat) (b0 : Bool) (S : Finset (Fin m)) :
    vecOfFlips m b0 S 0 = b0 := by
  simp [vecOfFlips]

private theorem vecOfFlips_step (m : Nat) (b0 : Bool) (S : Finset (Fin m)) (j : Fin m) :
    vecOfFlips m b0 S j.succ = xor (vecOfFlips m b0 S j.castSucc) (decide (j ∈ S)) := by
  have hfilt : S.filter (fun t : Fin m => t.1 < j.1 + 1) =
      if j ∈ S then insert j (S.filter (fun t : Fin m => t.1 < j.1))
      else S.filter (fun t : Fin m => t.1 < j.1) := by
    ext t
    simp only [Finset.mem_filter]
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro ⟨htS, hlt⟩
        by_cases htj : t = j
        · left; exact htj
        · right
          refine ⟨htS, ?_⟩
          have : t.1 ≠ j.1 := fun h => htj (Fin.ext h)
          omega
      · rintro (rfl | ⟨htS, hlt⟩)
        · exact ⟨hj, Nat.lt_succ_self _⟩
        · exact ⟨htS, Nat.lt_succ_of_lt hlt⟩
    · simp only [hj, ↓reduceIte, Finset.mem_filter]
      constructor
      · intro ⟨htS, hlt⟩
        have hne : t ≠ j := fun h => hj (h ▸ htS)
        have hnev : t.1 ≠ j.1 := fun h => hne (Fin.ext h)
        exact ⟨htS, by omega⟩
      · intro ⟨htS, hlt⟩
        exact ⟨htS, Nat.lt_succ_of_lt hlt⟩
  have hnot : j ∉ S.filter (fun t : Fin m => t.1 < j.1) := by
    simp [Finset.mem_filter]
  dsimp only [vecOfFlips]
  simp only [Fin.val_castSucc, Fin.val_succ, hfilt]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte, Finset.card_insert_of_notMem hnot, decide_true]
    have hlt2 : (S.filter (fun t : Fin m => t.1 < j.1)).card % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [Nat.add_mod]
    cases hm2 : (S.filter (fun t : Fin m => t.1 < j.1)).card % 2 with
    | zero => cases b0 <;> rfl
    | succ r =>
        rw [hm2] at hlt2
        have hr0 : r = 0 := by omega
        subst hr0
        cases b0 <;> rfl
  · simp only [hj, ↓reduceIte, decide_false, Bool.xor_false]

/-- Reconstructing from `(f 0, flipSet f)` recovers `f` identically. -/
theorem vecOfFlips_left_inv {m : Nat} (f : Fin (m + 1) → Bool) :
    vecOfFlips m (f 0) (flipSet f) = f := by
  ext i
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
      have hz : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
      rw [hz, vecOfFlips_zero]
  | succ k ih =>
      have hk' : k < m := by omega
      have hsucc : (⟨k + 1, hk⟩ : Fin (m + 1)) = (⟨k, hk'⟩ : Fin m).succ := rfl
      have hcast : (⟨k, Nat.lt_succ_of_lt hk'⟩ : Fin (m + 1)) =
          (⟨k, hk'⟩ : Fin m).castSucc := rfl
      rw [hsucc, vecOfFlips_step, ← hcast, ih (Nat.lt_succ_of_lt hk')]
      have hmem : (⟨k, hk'⟩ : Fin m) ∈ flipSet f ↔
          f ⟨k, Nat.lt_succ_of_lt hk'⟩ ≠ f ⟨k + 1, hk⟩ := by
        simp only [flipSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      cases h1 : f ⟨k, Nat.lt_succ_of_lt hk'⟩ <;> cases h2 : f ⟨k + 1, hk⟩ <;>
        simp [hmem, h1, h2]

/-- The flip set of `vecOfFlips m b0 S` equals `S`. -/
theorem flipSet_vecOfFlips (m : Nat) (b0 : Bool) (S : Finset (Fin m)) :
    flipSet (vecOfFlips m b0 S) = S := by
  ext j
  simp only [flipSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [vecOfFlips_step]
  by_cases hj : j ∈ S <;> cases vecOfFlips m b0 S j.castSucc <;> simp [hj]

/-- **Exact Counting Formula for Bounded-Variation Binary Vectors (`card_vec_seqVariation_le`):**
For `m ≥ 1`, the number of binary vectors `f : Fin (m + 1) → Bool` with `seqVariation (List.ofFn f) ≤ k`
is **exactly** `2 * ∑ i ∈ Finset.range (k + 1), Nat.choose m i`. -/
theorem card_vec_seqVariation_le (m k : Nat) :
    (Finset.univ.filter (fun f : Fin (m + 1) → Bool =>
      seqVariation (List.ofFn f) ≤ k)).card =
      2 * ∑ i ∈ Finset.range (k + 1), Nat.choose m i := by
  classical
  let s := Finset.univ.filter (fun f : Fin (m + 1) → Bool => seqVariation (List.ofFn f) ≤ k)
  let t := (Finset.univ : Finset Bool) ×ˢ
    (Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ k))
  have hbij : s.card = t.card := by
    refine Finset.card_bij (fun f _ => (f 0, flipSet f)) ?_ ?_ ?_
    · intro f hf
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, seqVariation_eq_count_flips] at hf
      simp only [t, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
      exact hf
    · intro f₁ _ f₂ _ heq
      have h0 : f₁ 0 = f₂ 0 := congrArg Prod.fst heq
      have hS : flipSet f₁ = flipSet f₂ := congrArg Prod.snd heq
      rw [← vecOfFlips_left_inv f₁, ← vecOfFlips_left_inv f₂, h0, hS]
    · intro p hp
      rcases p with ⟨b0, S⟩
      simp only [t, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      refine ⟨vecOfFlips m b0 S, ?_, Prod.ext (vecOfFlips_zero m b0 S) (flipSet_vecOfFlips m b0 S)⟩
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, seqVariation_eq_count_flips]
      change (flipSet (vecOfFlips m b0 S)).card ≤ k
      rwa [flipSet_vecOfFlips]
  rw [hbij]
  simp only [t, Finset.card_product, Fintype.card_bool]
  congr 1
  have hpart : (Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ k)) =
      (Finset.range (k + 1)).biUnion (fun i => (Finset.univ : Finset (Fin m)).powersetCard i) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun S hS₁ hS₂ =>
      hij ((Finset.mem_powersetCard.mp hS₁).2.symm.trans (Finset.mem_powersetCard.mp hS₂).2)

/-- Row variation of `r : Y → Bool` along an explicit column ordering `e : Fin m ≃ Y`. -/
def rowVar {m : Nat} {Y : Type*} (e : Fin m ≃ Y) (r : Y → Bool) : Nat :=
  seqVariation (List.ofFn (fun i => r (e i)))

/-- A communication matrix `M` has order variation at most `k` iff some column ordering
`e : Fin m ≃ Y` gives every row `M x` variation at most `k`. -/
def HasOrderVar {X Y : Type*} [Fintype Y] (M : CommMat X Y) (k : Nat) : Prop :=
  ∃ e : Fin (Fintype.card Y) ≃ Y, ∀ x : X, rowVar e (M x) ≤ k

private theorem list_ofFn_congr {α : Type*} {n m : Nat} (h : n = m)
    (f : Fin n → α) (g : Fin m → α)
    (hfg : ∀ (i : Nat) (hi1 : i < n) (hi2 : i < m), f ⟨i, hi1⟩ = g ⟨i, hi2⟩) :
    List.ofFn f = List.ofFn g := by
  subst h
  have : f = g := funext fun ⟨i, hi⟩ => hfg i hi hi
  rw [this]

/-- **Distinct-Row Bound from Bounded Order Variation (`distinctRowCount_le_of_hasOrderVar`):**
Any communication matrix `M : CommMat X Y` with `m = Fintype.card Y ≥ 1` and `HasOrderVar M k`
has at most `2 * ∑ i ∈ Finset.range (k + 1), Nat.choose (m - 1) i` distinct rows. -/
theorem distinctRowCount_le_of_hasOrderVar {X Y : Type*} [Fintype X] [Fintype Y]
    {M : CommMat X Y} {k : Nat} (hm : 1 ≤ Fintype.card Y) (h : HasOrderVar M k) :
    distinctRowCount M ≤ 2 * ∑ i ∈ Finset.range (k + 1), Nat.choose (Fintype.card Y - 1) i := by
  obtain ⟨e, he⟩ := h
  obtain ⟨m', hm'⟩ : ∃ m', Fintype.card Y = m' + 1 := ⟨Fintype.card Y - 1, by omega⟩
  have hsub : (Finset.univ.image M).image (fun r i => r (e i)) ⊆
      Finset.univ.filter (fun f : Fin (Fintype.card Y) → Bool =>
        seqVariation (List.ofFn f) ≤ k) := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he x⟩
  have hinj : Function.Injective (fun (r : Y → Bool) (i : Fin (Fintype.card Y)) => r (e i)) := by
    intro r₁ r₂ hfun
    ext y
    have hy := congrFun hfun (e.symm y)
    simpa using hy
  calc
    distinctRowCount M = (Finset.univ.image M).card := rfl
    _ = ((Finset.univ.image M).image (fun r i => r (e i))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.filter (fun f : Fin (Fintype.card Y) → Bool =>
          seqVariation (List.ofFn f) ≤ k)).card := Finset.card_le_card hsub
    _ = 2 * ∑ i ∈ Finset.range (k + 1), Nat.choose (Fintype.card Y - 1) i := by
        let eFin : (Fin (Fintype.card Y) → Bool) ≃ (Fin (m' + 1) → Bool) :=
          Equiv.piCongrLeft' (fun _ => Bool) (finCongr hm')
        have hcongr : (Finset.univ.filter (fun f : Fin (Fintype.card Y) → Bool =>
              seqVariation (List.ofFn f) ≤ k)).card =
            (Finset.univ.filter (fun f : Fin (m' + 1) → Bool =>
              seqVariation (List.ofFn f) ≤ k)).card := by
          refine Finset.card_bij (fun f _ => eFin f) ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
            have hof : List.ofFn (eFin f) = List.ofFn f :=
              list_ofFn_congr hm'.symm (eFin f) f (fun _ _ _ => congrArg f (Fin.ext rfl))
            rwa [hof]
          · intro f₁ _ f₂ _ heq
            exact eFin.injective heq
          · intro g hg
            refine ⟨eFin.symm g, ?_, eFin.apply_symm_apply g⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
            have hof : List.ofFn (eFin.symm g) = List.ofFn g :=
              list_ofFn_congr hm' (eFin.symm g) g (fun _ _ _ => congrArg g (Fin.ext rfl))
            rwa [hof]
        rw [hcongr, hm', Nat.add_sub_cancel]
        exact card_vec_seqVariation_le m' k

/-- **Variation-Composition Subadditivity (`rowVar_comp_le_sum`):**
Along any fixed column ordering `e : Fin m ≃ Y`, any Boolean combiner `T : (Fin s → Bool) → Bool`
applied to `s` gate rows `g_j : Y → Bool` has variation at most `∑ j, rowVar e (g j)`. -/
theorem rowVar_comp_le_sum {m s : Nat} {Y : Type*} (e : Fin m ≃ Y)
    (g : Fin s → Y → Bool) (T : (Fin s → Bool) → Bool) :
    rowVar e (fun y => T (fun j => g j y)) ≤ ∑ j : Fin s, rowVar e (g j) := by
  classical
  cases m with
  | zero => simp [rowVar, seqVariation]
  | succ m' =>
      simp only [rowVar, seqVariation_eq_count_flips, Nat.add_sub_cancel]
      have hsub : Finset.univ.filter (fun i : Fin m' =>
            T (fun j => g j (e ⟨i.1, by omega⟩)) ≠ T (fun j => g j (e ⟨i.1 + 1, by omega⟩))) ⊆
          Finset.univ.biUnion (fun j : Fin s =>
            Finset.univ.filter (fun i : Fin m' =>
              g j (e ⟨i.1, by omega⟩) ≠ g j (e ⟨i.1 + 1, by omega⟩))) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hnone
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, not_exists,
          not_not] at hnone
        have hfun : (fun j => g j (e ⟨i.1, by omega⟩)) =
            (fun j => g j (e ⟨i.1 + 1, by omega⟩)) := funext hnone
        exact hi (congrArg T hfun)
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Expanded coefficients of the linear-factor product `∏_{a ∈ l} (a - t)` of degree `≤ l.length`. -/
def linProdCoeffs : List ℝ → Nat → ℝ
  | [], d => if d = 0 then 1 else 0
  | a :: as, d => a * linProdCoeffs as d - if d = 0 then 0 else linProdCoeffs as (d - 1)

/-- Degree truncation: `linProdCoeffs l d = 0` for all `d > l.length`. -/
theorem linProdCoeffs_eq_zero_of_gt : ∀ (l : List ℝ) {d : Nat}, l.length < d →
    linProdCoeffs l d = 0
  | [], d, hd => by
      simp only [List.length_nil] at hd
      simp [linProdCoeffs, Nat.ne_of_gt hd]
  | a :: as, d, hd => by
      simp only [List.length_cons] at hd
      have hd0 : d ≠ 0 := by omega
      have h1 := linProdCoeffs_eq_zero_of_gt as (by omega : as.length < d)
      have h2 := linProdCoeffs_eq_zero_of_gt as (by omega : as.length < d - 1)
      simp [linProdCoeffs, hd0, h1, h2]

/-- Exact evaluation identity: `∑_{d ≤ l.length} linProdCoeffs l d * t^d = ∏_{a ∈ l} (a - t)`. -/
theorem sum_linProdCoeffs_mul_pow : ∀ (l : List ℝ) (t : ℝ),
    ∑ d ∈ Finset.range (l.length + 1), linProdCoeffs l d * t ^ d =
      (l.map (fun a => a - t)).prod
  | [], t => by simp [linProdCoeffs]
  | a :: as, t => by
      have ih := sum_linProdCoeffs_mul_pow as t
      simp only [List.length_cons, List.map_cons, List.prod_cons, ← ih]
      rw [Finset.sum_range_succ (fun d => linProdCoeffs (a :: as) d * t ^ d) (as.length + 1)]
      have htop : linProdCoeffs (a :: as) (as.length + 1) = -linProdCoeffs as as.length := by
        simp [linProdCoeffs, linProdCoeffs_eq_zero_of_gt as (Nat.lt_succ_self _)]
      have hsplit : ∑ d ∈ Finset.range (as.length + 1), linProdCoeffs (a :: as) d * t ^ d =
          a * ∑ d ∈ Finset.range (as.length + 1), linProdCoeffs as d * t ^ d -
            ∑ d ∈ Finset.range as.length, linProdCoeffs as d * t ^ (d + 1) := by
        have hrew : ∑ d ∈ Finset.range (as.length + 1), linProdCoeffs (a :: as) d * t ^ d =
            ∑ d ∈ Finset.range (as.length + 1),
              (a * (linProdCoeffs as d * t ^ d) -
                (if d = 0 then (0 : ℝ) else linProdCoeffs as (d - 1) * t ^ d)) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hd0 : d = 0
          · subst hd0; simp [linProdCoeffs]
          · simp [linProdCoeffs, hd0]; ring
        rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_range_succ']
        simp [pow_succ']
      rw [htop, hsplit]
      have hmul_sum : ∑ d ∈ Finset.range as.length, linProdCoeffs as d * t ^ (d + 1) =
          t * ∑ d ∈ Finset.range as.length, linProdCoeffs as d * t ^ d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [hmul_sum, Finset.sum_range_succ (fun d => linProdCoeffs as d * t ^ d) as.length]
      ring

/-- Evaluation of `∑_{d ≤ k} linProdCoeffs l d * t^d` whenever `l.length ≤ k`. -/
theorem sum_linProdCoeffs_eq_prod_of_le {l : List ℝ} {k : Nat} (hk : l.length ≤ k) (t : ℝ) :
    ∑ d : Fin (k + 1), linProdCoeffs l d.1 * t ^ d.1 = (l.map (fun a => a - t)).prod := by
  rw [Fin.sum_univ_eq_sum_range (fun d => linProdCoeffs l d * t ^ d) (k + 1)]
  have hsplit : Finset.range (k + 1) =
      Finset.range (l.length + 1) ∪ (Finset.range (k + 1) \ Finset.range (l.length + 1)) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_sdiff]
    omega
  rw [hsplit, Finset.sum_union disjoint_sdiff_self_right]
  have hzero : ∑ d ∈ Finset.range (k + 1) \ Finset.range (l.length + 1),
      linProdCoeffs l d * t ^ d = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hd
    rw [linProdCoeffs_eq_zero_of_gt l (by omega), zero_mul]
  rw [hzero, add_zero]
  exact sum_linProdCoeffs_mul_pow l t

private theorem halfIntProd_step (l : List Nat) (hl : l.Nodup) (i : Nat) :
    0 < (l.map (fun (j : Nat) => (j : ℝ) + 1 / 2 - ((i + 1 : Nat) : ℝ))).prod *
        (l.map (fun (j : Nat) => (j : ℝ) + 1 / 2 - (i : ℝ))).prod *
        (if i ∈ l then (-1 : ℝ) else 1) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
      have ih' := ih hrest
      have hfac : ((a : ℝ) + 1 / 2 - ((i + 1 : Nat) : ℝ)) * ((a : ℝ) + 1 / 2 - (i : ℝ)) *
          (if a = i then (-1 : ℝ) else 1) > 0 := by
        by_cases hai : a = i
        · subst hai
          simp only [↓reduceIte]
          push_cast
          norm_num
        · simp only [hai, ↓reduceIte, mul_one]
          rcases lt_or_gt_of_ne hai with hlt | hgt
          · have h1 : (a : ℝ) + 1 / 2 - ((i + 1 : Nat) : ℝ) < 0 := by
              have : (a : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
              push_cast; linarith
            have h2 : (a : ℝ) + 1 / 2 - (i : ℝ) < 0 := by
              have : (a : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
              linarith
            exact mul_pos_of_neg_of_neg h1 h2
          · have h1 : 0 < (a : ℝ) + 1 / 2 - ((i + 1 : Nat) : ℝ) := by
              have : (i : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
              push_cast; linarith
            have h2 : 0 < (a : ℝ) + 1 / 2 - (i : ℝ) := by
              have : (i : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
              linarith
            exact mul_pos h1 h2
      have hmem : (if i ∈ a :: rest then (-1 : ℝ) else 1) =
          (if a = i then (-1 : ℝ) else 1) * (if i ∈ rest then (-1 : ℝ) else 1) := by
        by_cases hai : a = i
        · subst hai
          simp [ha]
        · have hne : i ≠ a := fun h => hai h.symm
          simp [hai, hne]
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hmem]
      have hrew : ((a : ℝ) + 1 / 2 - ((i + 1 : Nat) : ℝ)) *
            (rest.map (fun (j : Nat) => (j : ℝ) + 1 / 2 - ((i + 1 : Nat) : ℝ))).prod *
            (((a : ℝ) + 1 / 2 - (i : ℝ)) *
              (rest.map (fun (j : Nat) => (j : ℝ) + 1 / 2 - (i : ℝ))).prod) *
            ((if a = i then (-1 : ℝ) else 1) * (if i ∈ rest then (-1 : ℝ) else 1)) =
          (((a : ℝ) + 1 / 2 - ((i + 1 : Nat) : ℝ)) * ((a : ℝ) + 1 / 2 - (i : ℝ)) *
            (if a = i then (-1 : ℝ) else 1)) *
          ((rest.map (fun (j : Nat) => (j : ℝ) + 1 / 2 - ((i + 1 : Nat) : ℝ))).prod *
            (rest.map (fun (j : Nat) => (j : ℝ) + 1 / 2 - (i : ℝ))).prod *
            (if i ∈ rest then (-1 : ℝ) else 1)) := by
        ring
      rw [hrew]
      exact mul_pos hfac ih'

/-- **Krause–Waack Variation-to-Sign-Rank Polynomial Bound (`hasSignRank_le_orderVar_add_one`):**
Every communication matrix `M : CommMat X Y` whose row variation along some column ordering is
at most `k` (`HasOrderVar M k`) has real sign-rank at most `k + 1`. -/
theorem hasSignRank_le_orderVar_add_one {X Y : Type*} [Fintype X] [Fintype Y]
    {M : CommMat X Y} {k : Nat} (h : HasOrderVar M k) :
    HasSignRank M (k + 1) := by
  classical
  by_cases hm0 : Fintype.card Y = 0
  · exact hasSignRank_mono (hasSignRank_card_cols M) (by rw [hm0]; exact Nat.zero_le _)
  · have hm_pos : 1 ≤ Fintype.card Y := Nat.pos_of_ne_zero hm0
    let m := Fintype.card Y
    obtain ⟨e, he⟩ := h
    let flips : X → Finset (Fin (m - 1)) := fun x =>
      Finset.univ.filter (fun j : Fin (m - 1) =>
        M x (e ⟨j.1, by omega⟩) ≠ M x (e ⟨j.1 + 1, by omega⟩))
    have hflips_card : ∀ x, (flips x).card ≤ k := fun x => by
      have hx := he x
      dsimp only [rowVar] at hx
      rw [seqVariation_eq_count_flips] at hx
      exact hx
    let natList : X → List Nat := fun x => (flips x).toList.map Fin.val
    have hnat_nodup : ∀ x, (natList x).Nodup := fun x =>
      (Finset.nodup_toList _).map Fin.val_injective
    let rootList : X → List ℝ := fun x => (natList x).map (fun (j : Nat) => (j : ℝ) + 1 / 2)
    have hroot_len : ∀ x, (rootList x).length ≤ k := fun x => by
      simp only [rootList, natList, List.length_map, Finset.length_toList]
      exact hflips_card x
    let A : Matrix X Y ℝ := Matrix.of fun x y =>
      ∑ d : Fin (k + 1),
        (boolSign ℝ (M x (e ⟨0, by omega⟩)) * linProdCoeffs (rootList x) d.1) *
          ((e.symm y).1 : ℝ) ^ d.1
    refine ⟨A, ?_, ?_⟩
    · refine rank_le_of_hasFactorRankU ⟨
        fun d x => boolSign ℝ (M x (e ⟨0, by omega⟩)) * linProdCoeffs (rootList x) d.1,
        fun d y => ((e.symm y).1 : ℝ) ^ d.1, ?_⟩
      ext x y
      simp [A, Matrix.sum_apply, Matrix.vecMulVec_apply]
    · have hprod_sign : ∀ x : X, ∀ i : Nat, (hi : i < m) →
          0 < ((rootList x).map (fun a => a - (i : ℝ))).prod *
            (boolSign ℝ (M x (e ⟨0, by omega⟩)) * boolSign ℝ (M x (e ⟨i, hi⟩))) := by
        intro x i
        induction i with
        | zero =>
            intro _
            have hpos : 0 < ((rootList x).map (fun a => a - (0 : ℝ))).prod := by
              refine List.prod_pos fun q hq => ?_
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
              linarith
            have hsq : boolSign ℝ (M x (e ⟨0, by omega⟩)) *
                boolSign ℝ (M x (e ⟨0, by omega⟩)) = 1 := by
              cases M x (e ⟨0, by omega⟩) <;> simp [boolSign]
            simpa [hsq] using hpos
        | succ i ih =>
            intro hi
            have hi0 : i < m := by omega
            have him : i < m - 1 := by omega
            have ih' := ih hi0
            have hstep := halfIntProd_step (natList x) (hnat_nodup x) i
            have hmap1 : (rootList x).map (fun a => a - ((i + 1 : Nat) : ℝ)) =
                (natList x).map (fun (j : Nat) => (j : ℝ) + 1 / 2 - ((i + 1 : Nat) : ℝ)) := by
              simp [rootList, List.map_map, Function.comp_def]
            have hmap2 : (rootList x).map (fun a => a - (i : ℝ)) =
                (natList x).map (fun (j : Nat) => (j : ℝ) + 1 / 2 - (i : ℝ)) := by
              simp [rootList, List.map_map, Function.comp_def]
            rw [← hmap1, ← hmap2] at hstep
            have hmem_iff : i ∈ natList x ↔ (⟨i, him⟩ : Fin (m - 1)) ∈ flips x := by
              simp only [natList, List.mem_map, Finset.mem_toList]
              constructor
              · rintro ⟨j, hj, rfl⟩
                exact hj
              · intro hmem
                exact ⟨⟨i, him⟩, hmem, rfl⟩
            have hmem_dec : (if i ∈ natList x then (-1 : ℝ) else 1) =
                (if (⟨i, him⟩ : Fin (m - 1)) ∈ flips x then -1 else 1) := by
              by_cases hmem : i ∈ natList x
              · have hmem' : (⟨i, him⟩ : Fin (m - 1)) ∈ flips x := hmem_iff.mp hmem
                simp [hmem, hmem']
              · have hmem' : (⟨i, him⟩ : Fin (m - 1)) ∉ flips x := fun h => hmem (hmem_iff.mpr h)
                simp [hmem, hmem']
            have hflip_bool : boolSign ℝ (M x (e ⟨i + 1, hi⟩)) =
                (if i ∈ natList x then (-1 : ℝ) else 1) * boolSign ℝ (M x (e ⟨i, hi0⟩)) := by
              rw [hmem_dec]
              simp only [flips, Finset.mem_filter, Finset.mem_univ, true_and]
              cases h1 : M x (e ⟨i, hi0⟩) <;> cases h2 : M x (e ⟨i + 1, hi⟩) <;>
                simp [boolSign, h1, h2]
            have hprod_pos : 0 < (((rootList x).map (fun a => a - ((i + 1 : Nat) : ℝ))).prod *
                ((rootList x).map (fun a => a - (i : ℝ))).prod *
                (if i ∈ natList x then (-1 : ℝ) else 1)) *
                (((rootList x).map (fun a => a - (i : ℝ))).prod *
                  (boolSign ℝ (M x (e ⟨0, by omega⟩)) * boolSign ℝ (M x (e ⟨i, hi0⟩)))) :=
              mul_pos hstep ih'
            have hsq_pos : 0 ≤ ((rootList x).map (fun a => a - (i : ℝ))).prod ^ 2 := sq_nonneg _
            have hsq_ne : ((rootList x).map (fun a => a - (i : ℝ))).prod ≠ 0 := by
              intro hz
              rw [hz, zero_mul] at ih'
              exact lt_irrefl 0 ih'
            have hsq_strict : 0 < ((rootList x).map (fun a => a - (i : ℝ))).prod ^ 2 :=
              lt_of_le_of_ne hsq_pos (Ne.symm (pow_ne_zero 2 hsq_ne))
            have hrew : (((rootList x).map (fun a => a - ((i + 1 : Nat) : ℝ))).prod *
                  ((rootList x).map (fun a => a - (i : ℝ))).prod *
                  (if i ∈ natList x then (-1 : ℝ) else 1)) *
                  (((rootList x).map (fun a => a - (i : ℝ))).prod *
                    (boolSign ℝ (M x (e ⟨0, by omega⟩)) * boolSign ℝ (M x (e ⟨i, hi0⟩)))) =
                ((rootList x).map (fun a => a - (i : ℝ))).prod ^ 2 *
                  (((rootList x).map (fun a => a - ((i + 1 : Nat) : ℝ))).prod *
                    (boolSign ℝ (M x (e ⟨0, by omega⟩)) * boolSign ℝ (M x (e ⟨i + 1, hi⟩)))) := by
              rw [hflip_bool]
              ring
            rw [hrew] at hprod_pos
            exact (mul_pos_iff_of_pos_left hsq_strict).mp hprod_pos
      rw [signRepresents_iff_mul_pos]
      intro x y
      have hAeq : A x y = boolSign ℝ (M x (e ⟨0, by omega⟩)) *
          ((rootList x).map (fun a => a - ((e.symm y).1 : ℝ))).prod := by
        simp only [A, Matrix.of_apply]
        rw [← sum_linProdCoeffs_eq_prod_of_le (hroot_len x) ((e.symm y).1 : ℝ),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
      rw [hAeq]
      have heval := hprod_sign x (e.symm y).1 (e.symm y).isLt
      have he_eq : e ⟨(e.symm y).1, (e.symm y).isLt⟩ = y := by simp
      have hpos' : 0 < ((rootList x).map (fun a => a - ((e.symm y).1 : ℝ))).prod *
          (boolSign ℝ (M x (e ⟨0, by omega⟩)) * boolSign ℝ (M x y)) := by
        simpa [he_eq] using heval
      simpa [mul_assoc, mul_left_comm, mul_comm] using hpos'

/-- Every rank-`1` Boolean rectangle `u x && v y` has `1`-variation (`HasOrderVar _ 1`). -/
theorem rectangle_hasOrderVar_one {X Y : Type*} [Fintype Y] (u : X → Bool) (v : Y → Bool) :
    HasOrderVar (fun x y => u x && v y) 1 := by
  classical
  let m := Fintype.card Y
  let Y0 := {y : Y // v y = false}
  let Y1 := {y : Y // v y = true}
  let eSum : Y0 ⊕ Y1 ≃ Y :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun y => if h : v y = false then Sum.inl ⟨y, h⟩
        else Sum.inr ⟨y, Bool.eq_true_of_not_eq_false h⟩
      left_inv := fun s => by
        cases s with
        | inl y0 => simp [y0.2]
        | inr y1 => simp [y1.2]
      right_inv := fun y => by by_cases h : v y = false <;> simp [h] }
  let c0 := Fintype.card Y0
  let c1 := Fintype.card Y1
  have hcard : c0 + c1 = m := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr eSum
  let e0 := (Fintype.equivFin Y0).symm
  let e1 := (Fintype.equivFin Y1).symm
  let eFin : Fin m ≃ Y0 ⊕ Y1 :=
    (finCongr hcard.symm).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr e0 e1))
  let e : Fin m ≃ Y := eFin.trans eSum
  refine ⟨e, fun x => ?_⟩
  by_cases hm0 : m = 0
  · have : IsEmpty (Fin m) := by rw [hm0]; exact Fin.isEmpty
    have heq : List.ofFn (fun i : Fin m => u x && v (e i)) = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp [hm0]
    dsimp only [rowVar]
    rw [heq]
    simp [seqVariation]
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    cases hux : u x with
    | false =>
        dsimp only [rowVar]
        rw [seqVariation_eq_count_flips]
        simp [hux]
    | true =>
        dsimp only [rowVar]
        rw [seqVariation_eq_count_flips]
        have hfalse : ∀ i : Fin m, i.1 < c0 → v (e i) = false := by
          intro i hi
          have hadd : (Fin.cast hcard.symm i : Fin (c0 + c1)) = Fin.castAdd c1 ⟨i.1, hi⟩ := by
            ext; simp
          simp only [e, Equiv.trans_apply, eFin, finCongr_apply, hadd,
            finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
            eSum, Equiv.coe_fn_mk, Sum.elim_inl]
          exact (e0 ⟨i.1, hi⟩).2
        have htrue : ∀ i : Fin m, c0 ≤ i.1 → v (e i) = true := by
          intro i hi
          have hsub : i.1 - c0 < c1 := by omega
          have hadd : (Fin.cast hcard.symm i : Fin (c0 + c1)) =
              Fin.natAdd c0 ⟨i.1 - c0, hsub⟩ := by
            ext; simp; omega
          simp only [e, Equiv.trans_apply, eFin, finCongr_apply, hadd,
            finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
            eSum, Equiv.coe_fn_mk, Sum.elim_inr]
          exact (e1 ⟨i.1 - c0, hsub⟩).2
        have hsub : Finset.univ.filter (fun i : Fin (m - 1) =>
              (u x && v (e ⟨i.1, by omega⟩)) ≠ (u x && v (e ⟨i.1 + 1, by omega⟩))) ⊆
            (if h : c0 - 1 < m - 1 then {⟨c0 - 1, h⟩} else ∅) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hux, Bool.true_and] at hi
          by_cases hlt : i.1 + 1 < c0
          · have ha := hfalse ⟨i.1, by omega⟩ (Nat.lt_of_succ_lt hlt)
            have hb := hfalse ⟨i.1 + 1, by omega⟩ hlt
            rw [ha, hb] at hi
            exact absurd rfl hi
          · by_cases hge : c0 ≤ i.1
            · have ha := htrue ⟨i.1, by omega⟩ hge
              have hb := htrue ⟨i.1 + 1, by omega⟩ (Nat.le_succ_of_le hge)
              rw [ha, hb] at hi
              exact absurd rfl hi
            · have hc0pos : 1 ≤ c0 := by omega
              have hieq : i.1 = c0 - 1 := by omega
              have hc0m : c0 - 1 < m - 1 := by rw [← hieq]; exact i.isLt
              simp only [hc0m, ↓reduceDIte, Finset.mem_singleton]
              exact Fin.ext hieq
        refine (Finset.card_le_card hsub).trans ?_
        split_ifs <;> simp

/-- Every rank-`1` Boolean rectangle `u x && v y` also has matrix rank at most `1` over any field. -/
theorem rectangle_matRank_le_one {X Y F : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Field F]
    (u : X → Bool) (v : Y → Bool) :
    (toMat01 F (fun x y => u x && v y)).rank ≤ 1 := by
  refine rank_le_of_hasFactorRankU ⟨
    fun _ x => boolZeroOne F (u x),
    fun _ y => boolZeroOne F (v y), ?_⟩
  ext x y
  cases hux : u x <;> cases hvy : v y <;>
    simp [toMat01, boolZeroOne, Matrix.vecMulVec_apply, hux, hvy]

/-- **Shared-Ordering Composition (`hasOrderVar_comp_of_joint`):**
If `s` matrices `g : Fin s → CommMat X Y` share a single column ordering `e` in which every row
of every `g j` has variation at most `k`, then **any** Boolean combiner `T : (Fin s → Bool) → Bool`
has `HasOrderVar (fun x y => T (fun j => g j x y)) (s * k)`. -/
theorem hasOrderVar_comp_of_joint {X Y : Type*} [Fintype Y] {s k : Nat}
    (g : Fin s → CommMat X Y) (e : Fin (Fintype.card Y) ≃ Y)
    (he : ∀ j x, rowVar e (g j x) ≤ k) (T : (Fin s → Bool) → Bool) :
    HasOrderVar (fun x y => T (fun j => g j x y)) (s * k) := by
  refine ⟨e, fun x => ?_⟩
  refine (rowVar_comp_le_sum e (fun j => g j x) T).trans ?_
  calc
    ∑ j : Fin s, rowVar e (g j x) ≤ ∑ _j : Fin s, k := Finset.sum_le_sum fun j _ => he j x
    _ = s * k := by simp

/-- Any Boolean combiner over `s` matrices sharing an ordering of row variation `≤ k` has
real sign-rank at most `s * k + 1`. -/
theorem hasSignRank_comp_of_jointOrderVar {X Y : Type*} [Fintype X] [Fintype Y] {s k : Nat}
    (g : Fin s → CommMat X Y) (e : Fin (Fintype.card Y) ≃ Y)
    (he : ∀ j x, rowVar e (g j x) ≤ k) (T : (Fin s → Bool) → Bool) :
    HasSignRank (fun x y => T (fun j => g j x y)) (s * k + 1) :=
  hasSignRank_le_orderVar_add_one (hasOrderVar_comp_of_joint g e he T)

/-- Every `1`-variation matrix `B` (`HasOrderVar B 1`) has real sign-rank at most `2`. -/
theorem hasSignRank_le_two_of_orderVar_one {X Y : Type*} [Fintype X] [Fintype Y]
    {B : CommMat X Y} (h : HasOrderVar B 1) : HasSignRank B 2 :=
  hasSignRank_le_orderVar_add_one h

/-- **Linear Rectangle-Basis Threshold Representation (`HasLinearRectSignRank`):**
`M` is computed by an arbitrary-real-weight linear threshold over `r` Boolean rank-`1`
rectangles `u_j x && v_j y`, each simultaneously having real matrix rank `≤ 1` and `1`-variation
(`HasOrderVar _ 1`). -/
def HasLinearRectSignRank {X Y : Type*} (M : CommMat X Y) (r : Nat) : Prop :=
  ∃ (u : Fin r → X → Bool) (v : Fin r → Y → Bool) (w : Fin r → ℝ) (θ : ℝ),
    ∀ x y, M x y = decide (θ ≤ ∑ j : Fin r, w j * boolZeroOne ℝ (u j x && v j y))

/-- Every `HasLinearRectSignRank M r` decomposition implies `HasSignRank M (r + 1)` AND every
atom `u_j x && v_j y` has order variation `≤ 1`. -/
theorem hasSignRank_of_hasLinearRectSignRank {X Y : Type*} [Fintype X] [Fintype Y]
    {M : CommMat X Y} {r : Nat} (h : HasLinearRectSignRank M r) :
    HasSignRank M (r + 1) ∧
      ∃ (u : Fin r → X → Bool) (v : Fin r → Y → Bool),
        ∀ j, HasOrderVar (fun x y => u j x && v j y) 1 := by
  classical
  obtain ⟨u, v, w, θ, hM⟩ := h
  have hfun : M = fun x y => decide (θ ≤ ∑ j : Fin r, w j * boolZeroOne ℝ (u j x && v j y)) :=
    funext fun x => funext fun y => hM x y
  refine ⟨?_, u, v, fun j => rectangle_hasOrderVar_one (u j) (v j)⟩
  rw [hfun]
  simpa using hasSignRank_thr_of_uniform_matRank (fun j x y => u j x && v j y)
    (fun j => rectangle_matRank_le_one (u j) (v j)) w θ

/-! ## Section 3: Unconditional Cover–Schläfli Hyperplane Arrangement Counting -/

/-- Exact Schläfli–Cover upper bound on the number of open cells (strict sign patterns) formed
by `N` central hyperplanes in a `d`-dimensional vector space. -/
def centralRegionBound (N d : Nat) : Nat :=
  if N = 0 then 1 else if d = 0 then 0 else 2 * ∑ i ∈ Finset.range d, Nat.choose (N - 1) i

/-- Closed-form identity for `centralRegionBound N d` when `N ≥ 1` and `d ≥ 1`. -/
theorem centralRegionBound_pos {N d : Nat} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    centralRegionBound N d = 2 * ∑ i ∈ Finset.range d, Nat.choose (N - 1) i := by
  have hN0 : N ≠ 0 := by omega
  have hd0 : d ≠ 0 := by omega
  simp [centralRegionBound, hN0, hd0]

/-- Pascal recurrence satisfied by `centralRegionBound` for `n ≥ 1, d ≥ 1`. -/
theorem centralRegionBound_pascal {n d : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    centralRegionBound n d + centralRegionBound n (d - 1) = centralRegionBound (n + 1) d := by
  rw [centralRegionBound_pos hn hd, centralRegionBound_pos (by omega : 1 ≤ n + 1) hd,
    Nat.add_sub_cancel n 1]
  cases hd1 : d - 1 with
  | zero =>
      have hd_eq : d = 1 := by omega
      subst hd_eq
      simp [centralRegionBound, show n ≠ 0 by omega]
  | succ k =>
      have hd_eq : d = k + 2 := by omega
      subst hd_eq
      rw [centralRegionBound_pos hn (by omega : 1 ≤ k + 1)]
      have hsplit : ∑ i ∈ Finset.range (k + 2), Nat.choose (n - 1) i =
          Nat.choose (n - 1) 0 + ∑ i ∈ Finset.range (k + 1), Nat.choose (n - 1) (i + 1) := by
        rw [Finset.sum_range_succ']
        ring
      have hsplit_n : ∑ i ∈ Finset.range (k + 2), Nat.choose n i =
          Nat.choose n 0 + ∑ i ∈ Finset.range (k + 1), Nat.choose n (i + 1) := by
        rw [Finset.sum_range_succ']
        ring
      rw [hsplit, hsplit_n]
      have hsum : (∑ i ∈ Finset.range (k + 1), Nat.choose (n - 1) (i + 1)) +
          ∑ i ∈ Finset.range (k + 1), Nat.choose (n - 1) i =
          ∑ i ∈ Finset.range (k + 1), Nat.choose n (i + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hn1 : n - 1 + 1 = n := by omega
        rw [add_comm, ← Nat.choose_succ_succ (n - 1) i, Nat.succ_eq_add_one, hn1]
      simp only [Nat.choose_zero_right] at hsum ⊢
      omega

/-- Strict linear sign-pattern realizability predicate for `N` linear functionals `L` on `V`
over an ordered field `K`. -/
def CentralSignPattern {K V : Type*} [Ring K] [LinearOrder K]
    [AddCommGroup V] [Module K V] {N : Nat} (L : Fin N → V →ₗ[K] K)
    (σ : Fin N → Bool) : Prop :=
  ∃ u : V, ∀ i : Fin N, (σ i = true → 0 < L i u) ∧ (σ i = false → L i u < 0)

/-- Strict affine sign-pattern realizability predicate for `N` affine functionals `L i u + c i`. -/
def AffineSignPattern {K V : Type*} [Ring K] [LinearOrder K]
    [AddCommGroup V] [Module K V] {N : Nat} (L : Fin N → V →ₗ[K] K) (c : Fin N → K)
    (σ : Fin N → Bool) : Prop :=
  ∃ u : V, ∀ i : Fin N, (σ i = true → 0 < L i u + c i) ∧ (σ i = false → L i u + c i < 0)

/-- Helper: any nonzero linear functional `f : V →ₗ[K] K` on a finite-dimensional space over
a field `K` has kernel of dimension `Module.finrank K V - 1`. -/
theorem finrank_ker_eq_sub_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {f : V →ₗ[K] K} (hf : f ≠ 0) :
    Module.finrank K (LinearMap.ker f) = Module.finrank K V - 1 := by
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hne : ∃ v : V, f v ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hf (LinearMap.ext hnone)
    obtain ⟨v, hv⟩ := hne
    refine ⟨(y / f v) • v, ?_⟩
    simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self] at hrk
  omega

section
open Classical

/-- **Cover–Schläfli Central Hyperplane Arrangement Theorem (`cover_schlafli_central_bound`):**
Over every ordered field `K`, `N` central hyperplanes (`N` linear functionals `L : Fin N → V →ₗ[K] K`)
in a finite-dimensional vector space `V` of dimension `d := Module.finrank K V` realize at most
`centralRegionBound N d` strict sign patterns (`2 * ∑_{i=0}^{d-1} C(N - 1, i)` for `N, d ≥ 1`). -/
theorem cover_schlafli_central_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∀ (N : Nat) {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
      (L : Fin N → V →ₗ[K] K),
      (Finset.univ.filter (fun σ : Fin N → Bool => CentralSignPattern L σ)).card ≤
        centralRegionBound N (Module.finrank K V)
  | 0, V, _, _, _, L => by
      calc
        (Finset.univ.filter (fun σ : Fin 0 → Bool => CentralSignPattern L σ)).card
            ≤ (Finset.univ : Finset (Fin 0 → Bool)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
        _ = centralRegionBound 0 (Module.finrank K V) := by simp [centralRegionBound]
  | n + 1, V, _, _, _, L => by
      by_cases hd0 : Module.finrank K V = 0
      · have hzero : ∀ u : V, u = 0 := finrank_zero_iff_forall_zero.mp hd0
        have hempty : Finset.univ.filter (fun σ : Fin (n + 1) → Bool =>
            CentralSignPattern L σ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro σ _ ⟨u, hu⟩
          have hu0 : u = 0 := hzero u
          have h0 := hu 0
          rw [hu0, map_zero] at h0
          cases hσ : σ 0
          · exact lt_irrefl (0 : K) (h0.2 hσ)
          · exact lt_irrefl (0 : K) (h0.1 hσ)
        rw [hempty, Finset.card_empty, hd0]
        simp [centralRegionBound]
      · have hd1 : 1 ≤ Module.finrank K V := Nat.pos_of_ne_zero hd0
        cases n with
        | zero =>
            calc
              (Finset.univ.filter (fun σ : Fin 1 → Bool => CentralSignPattern L σ)).card
                  ≤ (Finset.univ : Finset (Fin 1 → Bool)).card := Finset.card_filter_le _ _
              _ = 2 := by simp
              _ = centralRegionBound 1 (Module.finrank K V) := by
                  rw [centralRegionBound_pos (Nat.le_refl 1) hd1]
                  have h0 : 0 ∈ Finset.range (Module.finrank K V) := Finset.mem_range.mpr hd1
                  rw [Finset.sum_eq_single 0]
                  · simp
                  · intro i _ hi
                    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
                  · intro hnot; exact absurd h0 hnot
        | succ m =>
            let N := m + 1
            let Llast : V →ₗ[K] K := L ⟨N, Nat.lt_succ_self N⟩
            by_cases hL0 : Llast = 0
            · have hempty : Finset.univ.filter (fun σ : Fin (N + 1) → Bool =>
                  CentralSignPattern L σ) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro σ _ ⟨u, hu⟩
                have h0 := hu ⟨N, Nat.lt_succ_self N⟩
                have hzero : L ⟨N, Nat.lt_succ_self N⟩ u = 0 := by
                  change Llast u = 0
                  rw [hL0, LinearMap.zero_apply]
                rw [hzero] at h0
                cases hσ : σ ⟨N, Nat.lt_succ_self N⟩
                · exact lt_irrefl (0 : K) (h0.2 hσ)
                · exact lt_irrefl (0 : K) (h0.1 hσ)
              rw [hempty, Finset.card_empty]
              exact Nat.zero_le _
            · let S := Finset.univ.filter (fun σ : Fin (N + 1) → Bool => CentralSignPattern L σ)
              let dropLast : (Fin (N + 1) → Bool) → (Fin N → Bool) := fun σ i => σ i.castSucc
              let A := (S.filter (fun σ => σ ⟨N, Nat.lt_succ_self N⟩ = false)).image dropLast
              let B := (S.filter (fun σ => σ ⟨N, Nat.lt_succ_self N⟩ = true)).image dropLast
              have hpart : S.card = (A ∪ B).card + (A ∩ B).card := by
                have hdisj : Disjoint (S.filter (fun σ => σ ⟨N, Nat.lt_succ_self N⟩ = false))
                    (S.filter (fun σ => σ ⟨N, Nat.lt_succ_self N⟩ = true)) := by
                  rw [Finset.disjoint_filter]
                  intro σ _ h1 h2
                  rw [h1] at h2
                  cases h2
                have hunion : S = S.filter (fun σ => σ ⟨N, Nat.lt_succ_self N⟩ = false) ∪
                    S.filter (fun σ => σ ⟨N, Nat.lt_succ_self N⟩ = true) := by
                  ext σ
                  simp only [Finset.mem_union, Finset.mem_filter]
                  constructor
                  · intro hσ
                    cases hb : σ ⟨N, Nat.lt_succ_self N⟩
                    · exact Or.inl ⟨hσ, rfl⟩
                    · exact Or.inr ⟨hσ, rfl⟩
                  · rintro (⟨hσ, _⟩ | ⟨hσ, _⟩) <;> exact hσ
                have hinjA : Set.InjOn dropLast
                    (S.filter (fun σ => σ ⟨N, Nat.lt_succ_self N⟩ = false)) := by
                  intro σ₁ h₁ σ₂ h₂ heq
                  ext i
                  rcases i with ⟨k, hk⟩
                  by_cases hkN : k < N
                  · exact congrFun heq ⟨k, hkN⟩
                  · have hk_eq : k = N := by omega
                    subst hk_eq
                    exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
                have hinjB : Set.InjOn dropLast
                    (S.filter (fun σ => σ ⟨N, Nat.lt_succ_self N⟩ = true)) := by
                  intro σ₁ h₁ σ₂ h₂ heq
                  ext i
                  rcases i with ⟨k, hk⟩
                  by_cases hkN : k < N
                  · exact congrFun heq ⟨k, hkN⟩
                  · have hk_eq : k = N := by omega
                    subst hk_eq
                    exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
                calc
                  S.card = (S.filter (fun σ => σ ⟨N, Nat.lt_succ_self N⟩ = false)).card +
                      (S.filter (fun σ => σ ⟨N, Nat.lt_succ_self N⟩ = true)).card := by
                    conv_lhs => rw [hunion]
                    exact Finset.card_union_of_disjoint hdisj
                  _ = A.card + B.card := by
                    rw [Finset.card_image_of_injOn hinjA, Finset.card_image_of_injOn hinjB]
                  _ = (A ∪ B).card + (A ∩ B).card := (Finset.card_union_add_card_inter A B).symm
              let Lpre : Fin N → V →ₗ[K] K := fun i => L i.castSucc
              let Lker : Fin N → (LinearMap.ker Llast) →ₗ[K] K :=
                fun i => (Lpre i).comp (LinearMap.ker Llast).subtype
              have hAB_sub : A ∪ B ⊆
                  Finset.univ.filter (fun τ : Fin N → Bool => CentralSignPattern Lpre τ) := by
                intro τ hτ
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                rcases Finset.mem_union.mp hτ with hA | hB
                · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hA
                  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
                  exact ⟨u, fun i => hu i.castSucc⟩
                · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hB
                  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
                  exact ⟨u, fun i => hu i.castSucc⟩
              have hAB_inter_sub : A ∩ B ⊆
                  Finset.univ.filter (fun τ : Fin N → Bool => CentralSignPattern Lker τ) := by
                intro τ hτ
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                obtain ⟨hA, hB⟩ := Finset.mem_inter.mp hτ
                obtain ⟨σ₁, hσ₁, hτ₁⟩ := Finset.mem_image.mp hA
                obtain ⟨σ₂, hσ₂, hτ₂⟩ := Finset.mem_image.mp hB
                have hσ₁S := Finset.mem_filter.mp hσ₁
                have hσ₂S := Finset.mem_filter.mp hσ₂
                obtain ⟨u₁, hu₁⟩ := (Finset.mem_filter.mp hσ₁S.1).2
                obtain ⟨u₂, hu₂⟩ := (Finset.mem_filter.mp hσ₂S.1).2
                have ha : 0 < -Llast u₁ := neg_pos.mpr ((hu₁ ⟨N, Nat.lt_succ_self N⟩).2 hσ₁S.2)
                have hb : 0 < Llast u₂ := (hu₂ ⟨N, Nat.lt_succ_self N⟩).1 hσ₂S.2
                let a : K := -Llast u₁
                let b : K := Llast u₂
                have hab : 0 < a + b := add_pos ha hb
                let α : K := a / (a + b)
                let β : K := b / (a + b)
                have hα : 0 < α := div_pos ha hab
                have hβ : 0 < β := div_pos hb hab
                let u0 : V := α • u₂ + β • u₁
                have hu0_ker : u0 ∈ LinearMap.ker Llast := by
                  rw [LinearMap.mem_ker]
                  simp only [u0, map_add, map_smul, smul_eq_mul, α, β]
                  have hsum : (a / (a + b)) * b + (b / (a + b)) * (-a) = 0 := by
                    have hne : a + b ≠ 0 := ne_of_gt hab
                    field_simp [hne]
                    ring
                  simpa [a, b] using hsum
                refine ⟨⟨u0, hu0_ker⟩, fun i => ?_⟩
                have h1i : σ₁ i.castSucc = τ i := congrFun hτ₁ i
                have h2i : σ₂ i.castSucc = τ i := congrFun hτ₂ i
                have hval : Lker i ⟨u0, hu0_ker⟩ = α * L i.castSucc u₂ + β * L i.castSucc u₁ := by
                  simp [Lker, Lpre, u0, map_add, map_smul, smul_eq_mul]
                rw [hval]
                constructor
                · intro ht
                  have hp1 : 0 < L i.castSucc u₁ := (hu₁ i.castSucc).1 (h1i.trans ht)
                  have hp2 : 0 < L i.castSucc u₂ := (hu₂ i.castSucc).1 (h2i.trans ht)
                  exact add_pos (mul_pos hα hp2) (mul_pos hβ hp1)
                · intro hf
                  have hn1 : L i.castSucc u₁ < 0 := (hu₁ i.castSucc).2 (h1i.trans hf)
                  have hn2 : L i.castSucc u₂ < 0 := (hu₂ i.castSucc).2 (h2i.trans hf)
                  exact add_neg (mul_neg_of_pos_of_neg hα hn2) (mul_neg_of_pos_of_neg hβ hn1)
              have ih1 := cover_schlafli_central_bound N Lpre
              have ih2 := cover_schlafli_central_bound N Lker
              rw [finrank_ker_eq_sub_one hL0] at ih2
              have hS : S.card ≤ centralRegionBound N (Module.finrank K V) +
                  centralRegionBound N (Module.finrank K V - 1) := by
                rw [hpart]
                exact Nat.add_le_add ((Finset.card_le_card hAB_sub).trans ih1)
                  ((Finset.card_le_card hAB_inter_sub).trans ih2)
              exact hS.trans (le_of_eq (centralRegionBound_pascal (by omega) hd1))

/-- **Sharp Affine Cover–Schläfli Hyperplane Arrangement Theorem (`cover_schlafli_affine_bound`):**
Over every ordered field `K`, `N` affine hyperplanes `L i u + c i = 0` in a `d`-dimensional
vector space `V` realize at most `∑ i ∈ Finset.range (d + 1), Nat.choose N i` strict sign
patterns. Proved by embedding `u ↦ (u, 1)` into `V × K` and applying
`cover_schlafli_central_bound` simultaneously to `(u, 1)` and `(-u, -1)`. -/
theorem cover_schlafli_affine_bound {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    {N : Nat} (L : Fin N → V →ₗ[K] K) (c : Fin N → K) :
    (Finset.univ.filter (fun σ : Fin N → Bool => AffineSignPattern L c σ)).card ≤
      ∑ i ∈ Finset.range (Module.finrank K V + 1), Nat.choose N i := by
  let L' : Fin (N + 1) → (V × K) →ₗ[K] K := fun i =>
    if h : i.1 < N then
      (L ⟨i.1, h⟩).comp (LinearMap.fst K V K) +
        (c ⟨i.1, h⟩) • LinearMap.snd K V K
    else LinearMap.snd K V K
  let S_aff := Finset.univ.filter (fun σ : Fin N → Bool => AffineSignPattern L c σ)
  let S_cen := Finset.univ.filter (fun τ : Fin (N + 1) → Bool => CentralSignPattern L' τ)
  let snocPos : (Fin N → Bool) → (Fin (N + 1) → Bool) := fun σ i =>
    if h : i.1 < N then σ ⟨i.1, h⟩ else true
  let snocNeg : (Fin N → Bool) → (Fin (N + 1) → Bool) := fun σ i =>
    if h : i.1 < N then !(σ ⟨i.1, h⟩) else false
  have hdisj : Disjoint (S_aff.image snocPos) (S_aff.image snocNeg) := by
    rw [Finset.disjoint_left]
    intro τ h1 h2
    obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨σ₂, _, heq⟩ := Finset.mem_image.mp h2
    have hlast := congrFun heq ⟨N, Nat.lt_succ_self N⟩
    simp [snocPos, snocNeg] at hlast
  have hinjPos : Function.Injective snocPos := by
    intro σ₁ σ₂ heq
    ext i
    have hi := congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
    simpa [snocPos, i.isLt] using hi
  have hinjNeg : Function.Injective snocNeg := by
    intro σ₁ σ₂ heq
    ext i
    have hi := congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
    simp only [snocNeg, i.isLt, ↓reduceDIte] at hi
    cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all
  have hsubPos : S_aff.image snocPos ⊆ S_cen := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(u, 1), fun i => ?_⟩⟩
    by_cases hi : i.1 < N
    · have hi' := hu ⟨i.1, hi⟩
      simp only [snocPos, L', hi, ↓reduceDIte, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, mul_one]
      exact hi'
    · simp only [snocPos, L', hi, ↓reduceDIte, LinearMap.snd_apply]
      constructor
      · intro _; exact zero_lt_one
      · intro hfalse; cases hfalse
  have hsubNeg : S_aff.image snocNeg ⊆ S_cen := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(-u, -1), fun i => ?_⟩⟩
    by_cases hi : i.1 < N
    · have hi' := hu ⟨i.1, hi⟩
      simp only [snocNeg, L', hi, ↓reduceDIte, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, map_neg]
      have hneg : -(L ⟨i.1, hi⟩ u) + c ⟨i.1, hi⟩ * (-1) = -(L ⟨i.1, hi⟩ u + c ⟨i.1, hi⟩) := by
        ring
      rw [hneg]
      cases hσi : σ ⟨i.1, hi⟩
      · constructor
        · intro _; exact neg_pos.mpr (hi'.2 hσi)
        · intro hf; simp [hσi] at hf
      · constructor
        · intro ht; simp [hσi] at ht
        · intro _; exact neg_lt_zero.mpr (hi'.1 hσi)
    · simp only [snocNeg, L', hi, ↓reduceDIte, LinearMap.snd_apply]
      constructor
      · intro ht; cases ht
      · intro _; linarith
  have h2card : 2 * S_aff.card ≤ S_cen.card := by
    calc
      2 * S_aff.card = (S_aff.image snocPos).card + (S_aff.image snocNeg).card := by
        rw [Finset.card_image_of_injective _ hinjPos, Finset.card_image_of_injective _ hinjNeg,
          two_mul]
      _ = (S_aff.image snocPos ∪ S_aff.image snocNeg).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ S_cen.card := Finset.card_le_card (Finset.union_subset hsubPos hsubNeg)
  have hcen := cover_schlafli_central_bound (N + 1) L'
  have hdim : Module.finrank K (V × K) = Module.finrank K V + 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hcen' : S_cen.card ≤
      2 * ∑ i ∈ Finset.range (Module.finrank K V + 1), Nat.choose N i := by
    refine hcen.trans (le_of_eq ?_)
    rw [hdim, centralRegionBound_pos (Nat.le_add_left 1 N) (Nat.le_add_left 1 _),
      Nat.add_sub_cancel]
  exact Nat.le_of_mul_le_mul_left (h2card.trans hcen') (by decide)

/-- **Distinct-Row Bound from Sign-Rank (`signRank_distinctRows_le`):**
Any communication matrix `M : CommMat X Y` with `HasSignRank M d` (`1 ≤ d`, `1 ≤ Fintype.card Y`)
has at most `2 * ∑ i ∈ Finset.range d, Nat.choose (Fintype.card Y - 1) i` distinct rows. -/
theorem signRank_distinctRows_le {X Y : Type*} [Fintype X] [Fintype Y]
    {M : CommMat X Y} {d : Nat} (hd : 1 ≤ d) (hm : 1 ≤ Fintype.card Y)
    (h : HasSignRank M d) :
    distinctRowCount M ≤ 2 * ∑ i ∈ Finset.range d, Nat.choose (Fintype.card Y - 1) i := by
  obtain ⟨A, hrank, hsig⟩ := h
  obtain ⟨u, v, hA⟩ := matrix_hasFactorRankU_rank A
  let r := A.rank
  have hr_le : r ≤ d := hrank
  by_cases hr0 : r = 0
  · obtain ⟨y0⟩ := Fintype.card_pos_iff.mp hm
    have hsub : (Finset.univ.image M).card ≤ 1 := by
      have hconst : ∀ x₁ x₂ : X, M x₁ = M x₂ := fun x₁ x₂ => by
        exfalso
        have hA0 : A x₁ y0 = 0 := by
          have := congrArg (fun M => M x₁ y0) hA
          simp [r, hr0] at this
          exact this
        rcases hsig x₁ y0 with ⟨ht, hf⟩
        cases hm1 : M x₁ y0
        · exact lt_irrefl (0 : ℝ) (hA0 ▸ hf hm1)
        · exact lt_irrefl (0 : ℝ) (hA0 ▸ ht hm1)
      by_cases hx : Nonempty X
      · obtain ⟨x0⟩ := hx
        have him : Finset.univ.image M = {M x0} := by
          ext f
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨x, hx⟩ => hx ▸ hconst x x0, fun hf => ⟨x0, hf.symm⟩⟩
        rw [him, Finset.card_singleton]
      · have hX0 : (Finset.univ : Finset X) = ∅ :=
          Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hx)
        simp [hX0]
    have h1 : 1 ≤ 2 * ∑ i ∈ Finset.range d, Nat.choose (Fintype.card Y - 1) i := by
      have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
      have hsum : 1 ≤ ∑ i ∈ Finset.range d, Nat.choose (Fintype.card Y - 1) i := by
        calc
          1 = Nat.choose (Fintype.card Y - 1) 0 := (Nat.choose_zero_right _).symm
          _ ≤ ∑ i ∈ Finset.range d, Nat.choose (Fintype.card Y - 1) i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
      omega
    exact hsub.trans h1
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    let eY := Fintype.equivFin Y
    let L : Fin (Fintype.card Y) → (Fin r → ℝ) →ₗ[ℝ] ℝ := fun j =>
      { toFun := fun w => ∑ k : Fin r, w k * v k (eY.symm j)
        map_add' := fun w₁ w₂ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c w => by
          simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }
    have him_sub : (Finset.univ.image M).image (fun row j => row (eY.symm j)) ⊆
        Finset.univ.filter (fun σ : Fin (Fintype.card Y) → Bool => CentralSignPattern L σ) := by
      intro σ hσ
      obtain ⟨row, hrow, rfl⟩ := Finset.mem_image.mp hσ
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hrow
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun k => u k x, fun j => ?_⟩⟩
      have hAx : L j (fun k => u k x) = A x (eY.symm j) := by
        have := congrArg (fun M => M x (eY.symm j)) hA
        simpa [L, Matrix.sum_apply, Matrix.vecMulVec_apply] using this.symm
      rw [hAx]
      exact hsig x (eY.symm j)
    have hinj : Function.Injective (fun (row : Y → Bool) (j : Fin (Fintype.card Y)) =>
        row (eY.symm j)) := by
      intro r₁ r₂ heq
      ext y
      have hy := congrFun heq (eY y)
      simpa using hy
    have hcen := cover_schlafli_central_bound (Fintype.card Y) L
    have hdim : Module.finrank ℝ (Fin r → ℝ) = r := Module.finrank_fin_fun ℝ
    rw [hdim, centralRegionBound_pos hm hr1] at hcen
    have hsum_mono : ∑ i ∈ Finset.range r, Nat.choose (Fintype.card Y - 1) i ≤
        ∑ i ∈ Finset.range d, Nat.choose (Fintype.card Y - 1) i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_le) (fun _ _ _ => Nat.zero_le _)
    calc
      distinctRowCount M = (Finset.univ.image M).card := rfl
      _ = ((Finset.univ.image M).image (fun row j => row (eY.symm j))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter (fun σ : Fin (Fintype.card Y) → Bool =>
            CentralSignPattern L σ)).card := Finset.card_le_card him_sub
      _ ≤ 2 * ∑ i ∈ Finset.range r, Nat.choose (Fintype.card Y - 1) i := hcen
      _ ≤ 2 * ∑ i ∈ Finset.range d, Nat.choose (Fintype.card Y - 1) i :=
          Nat.mul_le_mul_left 2 hsum_mono

/-- **Fixed-Bottom-Layer Top-`THR` Function Count (`thr_top_gate_distinct_functions_le`):**
For any fixed `s` bottom gates `g : Fin s → CommMat X Y`, as the top threshold weights `w : Fin s → ℝ`
and threshold `θ : ℝ` vary over all of `ℝ^{s+1}`, the number of distinct strictly separated
Boolean functions `X × Y → Bool` realized is bounded by
`centralRegionBound (Fintype.card X * Fintype.card Y) (s + 1)`. -/
theorem thr_top_gate_distinct_functions_le {X Y : Type*} [Fintype X] [Fintype Y]
    {s : Nat} (g : Fin s → CommMat X Y) :
    (Finset.univ.filter (fun F : (X × Y → Bool) =>
      ∃ (w : Fin s → ℝ) (θ : ℝ),
        ∀ p : X × Y, (F p = true → θ < ∑ j : Fin s, w j * boolZeroOne ℝ (g j p.1 p.2)) ∧
          (F p = false → ∑ j : Fin s, w j * boolZeroOne ℝ (g j p.1 p.2) < θ))).card ≤
      centralRegionBound (Fintype.card X * Fintype.card Y) (s + 1) := by
  let eXY := Fintype.equivFin (X × Y)
  let L : Fin (Fintype.card (X × Y)) → ((Fin s → ℝ) × ℝ) →ₗ[ℝ] ℝ := fun idx =>
    { toFun := fun p =>
        (∑ j : Fin s, p.1 j * boolZeroOne ℝ (g j (eXY.symm idx).1 (eXY.symm idx).2)) + p.2
      map_add' := fun p₁ p₂ => by
        simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.smul_snd, RingHom.id_apply]
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _ }
  let S_fns := Finset.univ.filter (fun F : (X × Y → Bool) =>
    ∃ (w : Fin s → ℝ) (θ : ℝ),
      ∀ p : X × Y, (F p = true → θ < ∑ j : Fin s, w j * boolZeroOne ℝ (g j p.1 p.2)) ∧
        (F p = false → ∑ j : Fin s, w j * boolZeroOne ℝ (g j p.1 p.2) < θ))
  have hinj : Function.Injective (fun (F : X × Y → Bool) (idx : Fin (Fintype.card (X × Y))) =>
      F (eXY.symm idx)) := by
    intro F₁ F₂ heq
    ext p
    have hp := congrFun heq (eXY p)
    simpa using hp
  have him_sub : S_fns.image (fun F idx => F (eXY.symm idx)) ⊆
      Finset.univ.filter (fun σ : Fin (Fintype.card (X × Y)) → Bool =>
        CentralSignPattern L σ) := by
    intro σ hσ
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨w, θ, hwθ⟩ := (Finset.mem_filter.mp hF).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(w, -θ), fun idx => ?_⟩⟩
    have hval := hwθ (eXY.symm idx)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro ht; linarith [hval.1 ht]
    · intro hf; linarith [hval.2 hf]
  have hcen := cover_schlafli_central_bound (Fintype.card (X × Y)) L
  have hdim : Module.finrank ℝ ((Fin s → ℝ) × ℝ) = s + 1 := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  have hcard : centralRegionBound (Fintype.card (X × Y)) (s + 1) =
      centralRegionBound (Fintype.card X * Fintype.card Y) (s + 1) := by
    rw [Fintype.card_prod]
  rw [hdim, hcard] at hcen
  calc
    S_fns.card = (S_fns.image (fun F idx => F (eXY.symm idx))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.filter (fun σ : Fin (Fintype.card (X × Y)) → Bool =>
          CentralSignPattern L σ)).card := Finset.card_le_card him_sub
    _ ≤ centralRegionBound (Fintype.card X * Fintype.card Y) (s + 1) := hcen

end

/-- **Generic Distinct-Row Gate-Count Lower Bound (`thr_gateCount_lb_of_distinctRows`):**
If a Boolean combiner `T : (Fin s → Bool) → Bool` computes `M` from `s` bottom gates `g_j`,
each having at most `R` distinct rows (`distinctRowCount (g j) ≤ R`), then
`distinctRowCount M ≤ R ^ s`. -/
theorem thr_gateCount_lb_of_distinctRows {X Y : Type*} [Fintype X] [Fintype Y]
    {s R : Nat} (g : Fin s → CommMat X Y) (hR : ∀ j, distinctRowCount (g j) ≤ R)
    (T : (Fin s → Bool) → Bool) :
    distinctRowCount (fun x y => T (fun j => g j x y)) ≤ R ^ s := by
  let φ : X → (Fin s → (Y → Bool)) := fun x j => g j x
  have him_sub : Finset.univ.image (fun x y => T (fun j => g j x y)) ⊆
      (Finset.univ.image φ).image (fun tuple y => T (fun j => tuple j y)) := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨φ x, Finset.mem_image_of_mem φ (Finset.mem_univ x), rfl⟩
  have hpi : Finset.univ.image φ ⊆
      Fintype.piFinset (fun j : Fin s => Finset.univ.image (g j)) := by
    intro tuple htuple
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp htuple
    rw [Fintype.mem_piFinset]
    intro j
    exact Finset.mem_image_of_mem (g j) (Finset.mem_univ x)
  calc
    distinctRowCount (fun x y => T (fun j => g j x y))
        ≤ ((Finset.univ.image φ).image (fun tuple y => T (fun j => tuple j y))).card :=
          Finset.card_le_card him_sub
    _ ≤ (Finset.univ.image φ).card := Finset.card_image_le
    _ ≤ (Fintype.piFinset (fun j : Fin s => Finset.univ.image (g j))).card :=
          Finset.card_le_card hpi
    _ = ∏ j : Fin s, (Finset.univ.image (g j)).card := Fintype.card_piFinset _
    _ ≤ ∏ _j : Fin s, R := Finset.prod_le_prod fun j _ => hR j
    _ = R ^ s := by simp

/-- **Krause–Waack `THR ∘ G` Gate-Count Bound via Matrix Rank (`thr_gateCount_lb_of_matRank`):**
If an arbitrary-real-weight linear threshold gate combines `s` bottom gates `g_j` each having
matrix rank `(toMat01 ℝ (g j)).rank ≤ R`, then `signRank M ≤ s * R + 1`, and when
`1 ≤ Fintype.card Y`, `distinctRowCount M ≤ 2 * ∑ i ∈ Finset.range (s * R + 1), C(|Y|-1, i)`. -/
theorem thr_gateCount_lb_of_matRank {X Y : Type*} [Fintype X] [Fintype Y]
    {s R : Nat} (g : Fin s → CommMat X Y)
    (hr : ∀ j, (toMat01 ℝ (g j)).rank ≤ R)
    (w : Fin s → ℝ) (θ : ℝ) :
    let M : CommMat X Y := fun x y => decide (θ ≤ ∑ j : Fin s, w j * boolZeroOne ℝ (g j x y))
    signRank M ≤ s * R + 1 ∧
      (1 ≤ Fintype.card Y →
        distinctRowCount M ≤
          2 * ∑ i ∈ Finset.range (s * R + 1), Nat.choose (Fintype.card Y - 1) i) := by
  intro M
  have hsig : HasSignRank M (s * R + 1) := hasSignRank_thr_of_uniform_matRank g hr w θ
  exact ⟨signRank_le hsig, fun hm => signRank_distinctRows_le (Nat.le_add_left 1 _) hm hsig⟩

/-- Corollary: any sign-rank lower bound `D ≤ signRank M` gives `D ≤ s * R + 1` for every
arbitrary-weight `THR` over `s` gates of matrix rank `≤ R`. -/
theorem thr_gateCount_lb_of_signRank {X Y : Type*} [Fintype X] [Fintype Y]
    {s R D : Nat} (g : Fin s → CommMat X Y)
    (hr : ∀ j, (toMat01 ℝ (g j)).rank ≤ R)
    (w : Fin s → ℝ) (θ : ℝ)
    (hD : D ≤ signRank (fun x y => decide (θ ≤ ∑ j : Fin s, w j * boolZeroOne ℝ (g j x y)))) :
    D ≤ s * R + 1 :=
  hD.trans (thr_gateCount_lb_of_matRank g hr w θ).1

end PNP.KrauseWaackVariationRankCore
