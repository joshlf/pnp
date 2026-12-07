/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.TardosNonMonotonePolyCircuitAndGap
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Span Programs (`SP_F`), Monotone Span Programs (`mSP_F`), Duality, & Formula Compilation

This module develops the core linear-algebraic theory of Karchmer–Wigderson (1993) and
Pudlák–Sgall (1997) span programs (`SP_F`) and monotone span programs (`mSP_F`) over arbitrary
fields `F`:

1. **General & Monotone Span Programs (`SpanProgram`, `MonotoneSpanProgram`):**
   - Defines literal-labeled general span programs `SpanProgram R n` over any commutative ring `R`,
     with row matrix `mat : Fin rows → Fin cols → R`, literal row labels `label : Fin rows → Lit n`,
     target vector `target : Fin cols → R`, acceptance `spAccepts`, Boolean evaluation `spEvalBool`,
     and row-count size `S.size = S.rows`.
   - Connects directly to `PNP.GKRSTFNPBlackBoxAndMonotoneSeps.MonotoneSpanProgram` via exact
     size-preserving embeddings (`mspToSpanProgram`, `spToMSP`) and dual-rail reduction
     (`spToDualRailMSP`).

2. **Exact Dual / Orthogonal-Complement Characterization & Quotient Primitives:**
   - Proves over every `[Field F]` the exact dual characterization of rejection for both general
     and monotone span programs (`sp_rejects_iff_dual`, `msp_rejects_iff_dual`):
     `¬ spAccepts S x ↔ ∃ w : Fin S.cols → F, ⟨S.target, w⟩ = 1 ∧ ∀ active rows i, ⟨S.mat i, w⟩ = 0`.
   - Develops finite-dimensional quotient compression (`quotientCoordMap`) to eliminate
     always-active rows without increasing literal-row count (`spQuotientAlwaysActive`,
     `mspQuotientAlwaysActive`), prove exact size-preserving complementation for general span
     programs (`spComplement`, `(spComplement S).size = S.size`), and prove exact size-preserving
     monotone duality (`mspDual`, `(mspDual P).size = P.size`,
     `mspAccepts (mspDual P) x ↔ ¬ mspAccepts P (fun i => !x i)`).

3. **Closure under `AND` / `OR` & Linear-Size Formula Compilation:**
   - Constructs `spAnd`, `spOr`, `mspAnd`, `mspOr` over any `[Field F]` with exact linear row-count
     bounds `≤ size₁ + size₂`.
   - Compiles general Boolean formulas (`BoolFormula n`) linearly into `SpanProgram F n` and
     monotone formulas (`PNP.MonotoneKWAndRazborovBarrier.MonoFormula n`) linearly into
     `MonotoneSpanProgram F n` (`compileBoolFormulaToSP_spec`, `compileMonoFormulaToMSP_spec`).

4. **Linear-Algebraic Evaluation, `SP_{𝔽₂} ⊆ P/poly`, & Linear-Size `Parity` / `MOD_p`:**
   - Proves the exact matrix-rank acceptance criterion (`sp_accepts_iff_rank_eq`) over every field
     `F` and column-rank compression to `cols' ≤ min cols (rows + 1)` (`spCompressCols`).
   - Compiles any `SpanProgram (ZMod 2) n` into an explicit well-formed general Boolean circuit
     `InterpCircuit n` of polynomial size via dual-rail reduction and
     `PNP.TardosNonMonotonePolyCircuitAndGap.mspToGeneralCircuit` (`spF2ToGeneralCircuit_spec`).
   - Constructs explicit linear-size (`2 * k`) `SpanProgram (ZMod p) k` and dual-rail
     `MonotoneSpanProgram (ZMod p) (2 * k)` programs for `MOD_p` and `Parity`.

## Main References

- Mauricio Karchmer and Avi Wigderson (1993), *"On span programs"*, Proc. 8th Structure in
  Complexity Theory Conference, pp. 102–111.
- Pavel Pudlák and Jiří Sgall (1997), *"Algebraic models of computation and interpolation for
  algebraic proof systems"*, in *Proof Complexity and Feasible Arithmetics*, DIMACS Series in
  Discrete Mathematics and Theoretical Computer Science **39**:279–295, `doi:10.1090/dimacs/039/15`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PudlakSgallSpanProgramCore

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps
open PNP.TardosNonMonotonePolyCircuitAndGap

private theorem lit_eval_pos {n : Nat} (v : Fin n) (x : Assignment n) :
    (Lit.mk v true).eval x = x v := by
  dsimp only [Lit.eval]
  cases x v <;> rfl

private theorem lit_eval_neg {n : Nat} (v : Fin n) (x : Assignment n) :
    (Lit.mk v false).eval x = !(x v) := by
  dsimp only [Lit.eval]
  cases x v <;> rfl

/-! ## Section 1: General & Monotone Span Programs (`SpanProgram`, `MonotoneSpanProgram`) -/

/-- Standard inner product `∑ k, u k * v k` on `Fin d → R`. -/
def vecDot {R : Type} [CommRing R] {d : Nat} (u v : Fin d → R) : R :=
  ∑ k : Fin d, u k * v k

/-- **General Span Program (`SpanProgram R n`):**
Over a commutative ring `R` on `n` Boolean inputs, consists of `rows` rows, `cols` columns, a
literal label `label : Fin rows → Lit n` (positive `x_i` or negative `¬x_i`) on each row, a row
matrix `mat : Fin rows → Fin cols → R`, and a target vector `target : Fin cols → R`.
Its size is the row count `rows`. -/
structure SpanProgram (R : Type) [CommRing R] (n : Nat) where
  -- Number of rows (size of the span program).
  rows : Nat
  -- Ambient column dimension.
  cols : Nat
  -- Literal label (`x_i` or `¬x_i`) governing row activation.
  label : Fin rows → Lit n
  -- Row vectors in `R^{cols}`.
  mat : Fin rows → Fin cols → R
  -- Target vector in `R^{cols}`.
  target : Fin cols → R

/-- Row-count size of a `SpanProgram`. -/
def SpanProgram.size {R : Type} [CommRing R] {n : Nat} (S : SpanProgram R n) : Nat :=
  S.rows

/-- Predicate asserting that a `SpanProgram` has a nonzero target vector. -/
def SpanProgram.IsNonzeroTarget {R : Type} [CommRing R] {n : Nat} (S : SpanProgram R n) : Prop :=
  S.target ≠ 0

/-- Predicate asserting that a `MonotoneSpanProgram` has a nonzero target vector. -/
def MonotoneSpanProgram.IsNonzeroTarget {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) : Prop :=
  P.target ≠ 0

/-- Predicate asserting that every row label of a `SpanProgram` is a positive literal `x_i`. -/
def SpanProgram.IsMonotone {R : Type} [CommRing R] {n : Nat} (S : SpanProgram R n) : Prop :=
  ∀ i : Fin S.rows, (S.label i).sign = true

/-- Acceptance predicate `spAccepts S x`: `S.target` lies in the `R`-linear span of the rows
whose literal label evaluates to `true` under `x`. -/
def spAccepts {R : Type} [CommRing R] {n : Nat} (S : SpanProgram R n) (x : Assignment n) : Prop :=
  ∃ coeff : Fin S.rows → R,
    (∀ i : Fin S.rows, (S.label i).eval x = false → coeff i = 0) ∧
    ∀ k : Fin S.cols, (∑ i : Fin S.rows, coeff i * S.mat i k) = S.target k

/-- Total Boolean function `spEvalBool S : Assignment n → Bool` computed by `S`. -/
noncomputable def spEvalBool {R : Type} [CommRing R] {n : Nat}
    (S : SpanProgram R n) (x : Assignment n) : Bool :=
  @decide (spAccepts S x) (Classical.propDecidable _)

/-- `spEvalBool S x = true ↔ spAccepts S x`. -/
theorem spEvalBool_eq_true_iff {R : Type} [CommRing R] {n : Nat}
    (S : SpanProgram R n) (x : Assignment n) :
    spEvalBool S x = true ↔ spAccepts S x := by
  unfold spEvalBool
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

/-- Soundness direction of orthogonal-complement rejection for general `SpanProgram`s over any
commutative ring `R`: if `w` satisfies `⟨S.target, w⟩ ≠ 0` and is orthogonal to every active row,
then `¬ spAccepts S x`. -/
theorem spRejects_of_dual {R : Type} [CommRing R] {n : Nat}
    (S : SpanProgram R n) (x : Assignment n) (w : Fin S.cols → R)
    (htgt : vecDot S.target w ≠ 0)
    (horth : ∀ i : Fin S.rows, (S.label i).eval x = true → vecDot (S.mat i) w = 0) :
    ¬ spAccepts S x := by
  rintro ⟨coeff, hsupp, hspan⟩
  apply htgt
  unfold vecDot
  have h1 : (∑ k : Fin S.cols, S.target k * w k) =
      ∑ k : Fin S.cols, (∑ i : Fin S.rows, coeff i * S.mat i k) * w k :=
    Finset.sum_congr rfl fun k _ => by rw [hspan k]
  rw [h1]
  have h2 : (∑ k : Fin S.cols, (∑ i : Fin S.rows, coeff i * S.mat i k) * w k) =
      ∑ i : Fin S.rows, coeff i * (∑ k : Fin S.cols, S.mat i k * w k) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [h2]
  refine Finset.sum_eq_zero fun i _ => ?_
  cases hact : (S.label i).eval x with
  | false => rw [hsupp i hact, zero_mul]
  | true =>
      have h0 := horth i hact
      unfold vecDot at h0
      rw [h0, mul_zero]

/-- Embed any `MonotoneSpanProgram R n` into a general `SpanProgram R n` with positive literal
labels, preserving `rows`, `cols`, `mat`, and `target`. -/
def mspToSpanProgram {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) : SpanProgram R n where
  rows := P.rows
  cols := P.cols
  label := fun i => ⟨P.label i, true⟩
  mat := P.mat
  target := P.target

/-- `mspToSpanProgram P` has exact size `P.size`. -/
@[simp] theorem mspToSpanProgram_size {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) : (mspToSpanProgram P).size = P.size := rfl

/-- `mspToSpanProgram P` is monotone. -/
theorem mspToSpanProgram_isMonotone {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) : (mspToSpanProgram P).IsMonotone :=
  fun _ => rfl

/-- `mspToSpanProgram P` accepts the exact same inputs as `P`. -/
theorem mspToSpanProgram_accepts_iff {R : Type} [CommRing R] {n : Nat}
    (P : MonotoneSpanProgram R n) (x : Assignment n) :
    spAccepts (mspToSpanProgram P) x ↔ mspAccepts P x := by
  simp only [spAccepts, mspAccepts, mspToSpanProgram, lit_eval_pos]
  exact Iff.rfl

/-- Project a monotone `SpanProgram R n` (`S.IsMonotone`) back to a `MonotoneSpanProgram R n`. -/
def spToMSP {R : Type} [CommRing R] {n : Nat} (S : SpanProgram R n) : MonotoneSpanProgram R n where
  rows := S.rows
  cols := S.cols
  label := fun i => (S.label i).var
  mat := S.mat
  target := S.target

/-- When `S.IsMonotone`, `spToMSP S` accepts the exact same inputs as `S` with identical size. -/
theorem spToMSP_spec {R : Type} [CommRing R] {n : Nat}
    (S : SpanProgram R n) (hmono : S.IsMonotone) :
    (spToMSP S).size = S.size ∧ ∀ x : Assignment n, mspAccepts (spToMSP S) x ↔ spAccepts S x := by
  have hlab : ∀ (i : Fin S.rows) (x : Assignment n), (S.label i).eval x = x (S.label i).var := by
    intro i x
    have hs := hmono i
    cases hli : S.label i with
    | mk v s =>
        simp only [hli] at hs
        subst hs
        exact lit_eval_pos v x
  refine ⟨rfl, fun x => ?_⟩
  simp only [spAccepts, mspAccepts, spToMSP, hlab]
  exact Iff.rfl

/-- Dual-rail Boolean assignment over `2 * n` variables: coordinates `0..n-1` carry `x` and
coordinates `n..2n-1` carry `!x`. -/
def dualRailAssign {n : Nat} (x : Assignment n) : Assignment (2 * n) := fun i =>
  if h : i.val < n then x ⟨i.val, h⟩ else !(x ⟨i.val - n, by omega⟩)

/-- Compile any general `SpanProgram R n` into a `MonotoneSpanProgram R (2 * n)` over dual-rail
inputs, preserving `rows`, `cols`, `mat`, and `target`. -/
def spToDualRailMSP {R : Type} [CommRing R] {n : Nat}
    (S : SpanProgram R n) : MonotoneSpanProgram R (2 * n) where
  rows := S.rows
  cols := S.cols
  label := fun i =>
    if (S.label i).sign then ⟨(S.label i).var.val, by omega⟩
    else ⟨n + (S.label i).var.val, by omega⟩
  mat := S.mat
  target := S.target

/-- Exact semantics of `spToDualRailMSP S`: evaluating on `dualRailAssign x` agrees with `S` on `x`. -/
theorem spToDualRailMSP_accepts_iff {R : Type} [CommRing R] {n : Nat}
    (S : SpanProgram R n) (x : Assignment n) :
    mspAccepts (spToDualRailMSP S) (dualRailAssign x) ↔ spAccepts S x := by
  have hlab : ∀ i : Fin S.rows,
      dualRailAssign x ((spToDualRailMSP S).label i) = (S.label i).eval x := by
    intro i
    dsimp only [spToDualRailMSP, dualRailAssign, Lit.eval]
    cases hs : (S.label i).sign with
    | true =>
        simp only [↓reduceIte, (S.label i).var.isLt, ↓reduceDIte, Fin.eta]
        cases x (S.label i).var <;> rfl
    | false =>
        have hlt : ¬ (n + (S.label i).var.val < n) := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, Nat.add_sub_cancel_left,
          Fin.eta]
        cases x (S.label i).var <;> rfl
  constructor
  · rintro ⟨c, hsupp, hspan⟩
    exact ⟨c, fun i hf => hsupp i (by rw [hlab i]; exact hf), hspan⟩
  · rintro ⟨c, hsupp, hspan⟩
    exact ⟨c, fun i hf => hsupp i (by rw [← hlab i]; exact hf), hspan⟩

/-! ## Section 2: Exact Dual Characterization, Quotient Compression, & Exact Duality -/

/-- Submodule of `Fin S.cols → F` spanned by the rows of `S` active under assignment `x`. -/
def activeRowSpan {F : Type} [Field F] {n : Nat}
    (S : SpanProgram F n) (x : Assignment n) : Submodule F (Fin S.cols → F) :=
  Submodule.span F (Set.range fun i : {i : Fin S.rows // (S.label i).eval x = true} => S.mat i.1)

/-- `spAccepts S x` holds if and only if `S.target` belongs to `activeRowSpan S x`. -/
theorem spAccepts_iff_mem_activeRowSpan {F : Type} [Field F] {n : Nat}
    (S : SpanProgram F n) (x : Assignment n) :
    spAccepts S x ↔ S.target ∈ activeRowSpan S x := by
  classical
  let sAct : Finset (Fin S.rows) := Finset.univ.filter fun i : Fin S.rows => (S.label i).eval x = true
  have hmem_sAct : ∀ i : Fin S.rows, i ∈ sAct ↔ (S.label i).eval x = true := by
    intro i; simp [sAct]
  unfold activeRowSpan
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨coeff, hsupp, hspan⟩
    refine ⟨fun a => coeff a.1, ?_⟩
    funext k
    rw [← hspan k]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (∑ a : {i : Fin S.rows // (S.label i).eval x = true}, coeff a.1 * S.mat a.1 k)
          = ∑ i ∈ sAct, coeff i * S.mat i k := by
            exact (Finset.sum_subtype sAct hmem_sAct (fun i => coeff i * S.mat i k)).symm
      _ = ∑ i : Fin S.rows, coeff i * S.mat i k := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            have hnt : (S.label i).eval x ≠ true := fun ht => hi ((hmem_sAct i).mpr ht)
            have hf : (S.label i).eval x = false := Bool.eq_false_iff.mpr hnt
            rw [hsupp i hf, zero_mul]
  · rintro ⟨c, hc⟩
    refine ⟨fun i => if h : (S.label i).eval x = true then c ⟨i, h⟩ else 0, ?_, ?_⟩
    · intro i hf
      simp [hf]
    · intro k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [← hk]
      calc
        (∑ i : Fin S.rows,
            (if h : (S.label i).eval x = true then c ⟨i, h⟩ else 0) * S.mat i k)
            = ∑ i ∈ sAct,
                (if h : (S.label i).eval x = true then c ⟨i, h⟩ else 0) * S.mat i k := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
              have hnt : (S.label i).eval x ≠ true := fun ht => hi ((hmem_sAct i).mpr ht)
              simp [hnt]
        _ = ∑ a : {i : Fin S.rows // (S.label i).eval x = true},
              (if h : (S.label a.1).eval x = true then c ⟨a.1, h⟩ else 0) * S.mat a.1 k :=
              Finset.sum_subtype sAct hmem_sAct _
        _ = ∑ a : {i : Fin S.rows // (S.label i).eval x = true}, c a * S.mat a.1 k := by
              refine Finset.sum_congr rfl fun a _ => ?_
              simp [a.2]

/-- Over any field `F`, if `v ∉ U` for a submodule `U : Submodule F (Fin d → F)`, there exists a
dual vector `w : Fin d → F` with `⟨v, w⟩ = 1` and `⟨u, w⟩ = 0` for all `u ∈ U`. -/
theorem exists_dual_vec_separating {F : Type} [Field F] {d : Nat}
    (U : Submodule F (Fin d → F)) (v : Fin d → F) (hv : v ∉ U) :
    ∃ w : Fin d → F, vecDot v w = 1 ∧ ∀ u ∈ U, vecDot u w = 0 := by
  classical
  have hq_ne : U.mkQ v ≠ 0 := by
    intro h0
    exact hv ((Submodule.Quotient.mk_eq_zero U).mp h0)
  let b := Module.finBasis F ((Fin d → F) ⧸ U)
  have hrep_ne : b.repr (U.mkQ v) ≠ 0 := fun h0 =>
    hq_ne (b.repr.injective (by rw [h0, map_zero]))
  have hex_j : ∃ j, b.repr (U.mkQ v) j ≠ 0 := by
    by_contra hall
    apply hrep_ne
    ext j
    exact Classical.not_not.mp fun hne => hall ⟨j, hne⟩
  obtain ⟨j, hj⟩ := hex_j
  let g : ((Fin d → F) ⧸ U) →ₗ[F] F := b.coord j
  have hg : g (U.mkQ v) ≠ 0 := hj
  let φ : (Fin d → F) →ₗ[F] F := (g (U.mkQ v))⁻¹ • (g.comp U.mkQ)
  have hφ_v : φ v = 1 := by
    simp only [φ, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hg
  have hφ_U : ∀ u ∈ U, φ u = 0 := by
    intro u hu
    simp only [φ, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    have h0 : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hu
    rw [h0, map_zero, mul_zero]
  let w : Fin d → F := fun k => φ (Pi.single k (1 : F))
  have hφ_eq : ∀ z : Fin d → F, φ z = vecDot z w := by
    intro z
    have hz : z = ∑ k : Fin d, z k • Pi.single k (1 : F) := by
      funext j'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    unfold vecDot w
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
  refine ⟨w, by rw [← hφ_eq v, hφ_v], fun u hu => by rw [← hφ_eq u, hφ_U u hu]⟩

/-- **Exact Dual / Orthogonal-Complement Characterization for General Span Programs
(`sp_rejects_iff_dual`):**
Over any field `F`, `S` rejects `x` if and only if there exists `w : Fin S.cols → F` with
`⟨S.target, w⟩ = 1` orthogonal to every row active on `x`. -/
theorem sp_rejects_iff_dual {F : Type} [Field F] {n : Nat}
    (S : SpanProgram F n) (x : Assignment n) :
    ¬ spAccepts S x ↔
      ∃ w : Fin S.cols → F,
        vecDot S.target w = 1 ∧
        ∀ i : Fin S.rows, (S.label i).eval x = true → vecDot (S.mat i) w = 0 := by
  constructor
  · intro hrej
    have hnotmem : S.target ∉ activeRowSpan S x := by
      rwa [← spAccepts_iff_mem_activeRowSpan]
    obtain ⟨w, h1, hU⟩ := exists_dual_vec_separating (activeRowSpan S x) S.target hnotmem
    refine ⟨w, h1, fun i hi => hU (S.mat i) ?_⟩
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨w, h1, horth⟩
    exact spRejects_of_dual S x w (by rw [h1]; exact one_ne_zero) horth

/-- **Exact Dual / Orthogonal-Complement Characterization for Monotone Span Programs
(`msp_rejects_iff_dual`):**
Over any field `F`, `P` rejects `x` if and only if there exists `w : Fin P.cols → F` with
`⟨P.target, w⟩ = 1` orthogonal to every row active on `x`. -/
theorem msp_rejects_iff_dual {F : Type} [Field F] {n : Nat}
    (P : MonotoneSpanProgram F n) (x : Assignment n) :
    ¬ mspAccepts P x ↔
      ∃ w : Fin P.cols → F,
        vecDot P.target w = 1 ∧
        ∀ i : Fin P.rows, x (P.label i) = true → vecDot (P.mat i) w = 0 := by
  rw [← mspToSpanProgram_accepts_iff, sp_rejects_iff_dual]
  simp only [mspToSpanProgram, lit_eval_pos]

/-- Concrete finite-dimensional quotient coordinate map: given any subspace `W ⊆ (Fin d → F)`
over a field `F`, returns a target dimension `d' ≤ d` and a surjective `F`-linear map
`φ : (Fin d → F) →ₗ[F] (Fin d' → F)` whose kernel is exactly `W`. -/
noncomputable def quotientCoordMap {F : Type} [Field F] {d : Nat}
    (W : Submodule F (Fin d → F)) :
    Σ d' : Nat, ((Fin d → F) →ₗ[F] (Fin d' → F)) :=
  let b := Module.finBasis F ((Fin d → F) ⧸ W)
  ⟨Module.finrank F ((Fin d → F) ⧸ W), b.equivFun.toLinearMap.comp W.mkQ⟩

/-- Exact specification of `quotientCoordMap W`: `d' ≤ d`, `ker φ = W`, and `φ` is surjective. -/
theorem quotientCoordMap_spec {F : Type} [Field F] {d : Nat}
    (W : Submodule F (Fin d → F)) :
    let q := quotientCoordMap W
    q.1 ≤ d ∧ LinearMap.ker q.2 = W ∧ Function.Surjective q.2 := by
  classical
  dsimp only [quotientCoordMap]
  let b := Module.finBasis F ((Fin d → F) ⧸ W)
  have hle : Module.finrank F ((Fin d → F) ⧸ W) ≤ d := by
    have h1 := Submodule.finrank_quotient_le W
    simpa [Module.finrank_fin_fun] using h1
  have hker : LinearMap.ker (b.equivFun.toLinearMap.comp W.mkQ) = W := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hsurj : Function.Surjective (b.equivFun.toLinearMap.comp W.mkQ) :=
    b.equivFun.surjective.comp (Submodule.mkQ_surjective W)
  exact ⟨hle, hker, hsurj⟩

/-- Any linear functional `ψ : (Fin d → F) →ₗ[F] F` vanishing on `W` factors through
`quotientCoordMap W` as `v ↦ vecDot (φ v) w'`. -/
theorem quotientCoordMap_factor_dual {F : Type} [Field F] {d : Nat}
    (W : Submodule F (Fin d → F)) (ψ : (Fin d → F) →ₗ[F] F) (hW : ∀ u ∈ W, ψ u = 0) :
    let q := quotientCoordMap W
    ∃ w' : Fin q.1 → F, ∀ v : Fin d → F, vecDot (q.2 v) w' = ψ v := by
  classical
  dsimp only [quotientCoordMap]
  let b := Module.finBasis F ((Fin d → F) ⧸ W)
  have hle : W ≤ LinearMap.ker ψ := fun u hu => hW u hu
  let ψq : ((Fin d → F) ⧸ W) →ₗ[F] F := W.liftQ ψ hle
  let g : (Fin (Module.finrank F ((Fin d → F) ⧸ W)) → F) →ₗ[F] F :=
    ψq.comp b.equivFun.symm.toLinearMap
  let w' : Fin (Module.finrank F ((Fin d → F) ⧸ W)) → F := fun k => g (Pi.single k (1 : F))
  refine ⟨w', fun v => ?_⟩
  have hdot : ∀ z : Fin (Module.finrank F ((Fin d → F) ⧸ W)) → F, vecDot z w' = g z := by
    intro z
    have hz : z = ∑ k, z k • Pi.single k (1 : F) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hz]
    rw [map_sum]
    unfold vecDot w'
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [hdot]
  change ψq (b.equivFun.symm (b.equivFun (W.mkQ v))) = ψ v
  rw [b.equivFun.symm_apply_apply]
  rfl

/-- Eliminate an arbitrary family of always-active rows `alwaysRows : Fin a → (Fin d → F)` from a
general span program by quotienting out their linear span, leaving the literal-row count unchanged. -/
noncomputable def spQuotientAlwaysActive {F : Type} [Field F] {n a : Nat}
    (S : SpanProgram F n) (alwaysRows : Fin a → (Fin S.cols → F)) : SpanProgram F n :=
  let W := Submodule.span F (Set.range alwaysRows)
  let q := quotientCoordMap W
  { rows := S.rows
    cols := q.1
    label := S.label
    mat := fun i => q.2 (S.mat i)
    target := q.2 S.target }

/-- Exact specification of `spQuotientAlwaysActive`: preserves `size`, compresses `cols ≤ S.cols`,
and accepts `x` iff `S.target` lies in the span of active literal rows plus `alwaysRows`. -/
theorem spQuotientAlwaysActive_spec {F : Type} [Field F] {n a : Nat}
    (S : SpanProgram F n) (alwaysRows : Fin a → (Fin S.cols → F)) :
    let S' := spQuotientAlwaysActive S alwaysRows
    S'.size = S.size ∧ S'.cols ≤ S.cols ∧
    ∀ x : Assignment n,
      spAccepts S' x ↔
        ∃ (c : Fin S.rows → F) (b : Fin a → F),
          (∀ i : Fin S.rows, (S.label i).eval x = false → c i = 0) ∧
          ∀ k : Fin S.cols,
            (∑ i : Fin S.rows, c i * S.mat i k) + (∑ j : Fin a, b j * alwaysRows j k) =
              S.target k := by
  classical
  let W := Submodule.span F (Set.range alwaysRows)
  have hspec := quotientCoordMap_spec W
  refine ⟨rfl, hspec.1, fun x => ?_⟩
  let q := quotientCoordMap W
  have hker : LinearMap.ker q.2 = W := hspec.2.1
  constructor
  · rintro ⟨c, hsupp, hspan⟩
    have hdiff : S.target - ∑ i : Fin S.rows, c i • S.mat i ∈ LinearMap.ker q.2 := by
      rw [LinearMap.mem_ker, map_sub, map_sum]
      funext k
      simp only [Pi.sub_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hk := hspan k
      dsimp only [spQuotientAlwaysActive] at hk
      exact sub_eq_zero.mpr hk.symm
    rw [hker, Submodule.mem_span_range_iff_exists_fun] at hdiff
    obtain ⟨b, hb⟩ := hdiff
    refine ⟨c, b, hsupp, fun k => ?_⟩
    have hk := congrFun hb k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hk
    exact add_eq_of_eq_sub' hk
  · rintro ⟨c, b, hsupp, hspan⟩
    refine ⟨c, hsupp, fun k => ?_⟩
    have hdiff : S.target - ∑ i : Fin S.rows, c i • S.mat i ∈ W := by
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨b, ?_⟩
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      exact eq_sub_of_add_eq' (hspan j)
    have h0 : q.2 (S.target - ∑ i : Fin S.rows, c i • S.mat i) = 0 := by
      rw [← LinearMap.mem_ker, hker]
      exact hdiff
    have h0' : q.2 S.target - ∑ i : Fin S.rows, c i • q.2 (S.mat i) = 0 := by
      simpa [map_sub, map_sum, map_smul] using h0
    let k' : Fin q.1 := k
    have hk0 : q.2 S.target k' - (∑ i : Fin S.rows, c i * q.2 (S.mat i) k') = 0 := by
      have h1 := congrFun h0' k'
      rw [Pi.sub_apply, Pi.zero_apply, Finset.sum_apply] at h1
      simpa only [Pi.smul_apply, smul_eq_mul] using h1
    exact (sub_eq_zero.mp hk0).symm

/-- Monotone counterpart of `spQuotientAlwaysActive`: eliminates always-active rows while
preserving positive variable labels and exact row count. -/
noncomputable def mspQuotientAlwaysActive {F : Type} [Field F] {n a : Nat}
    (P : MonotoneSpanProgram F n) (alwaysRows : Fin a → (Fin P.cols → F)) :
    MonotoneSpanProgram F n :=
  spToMSP (spQuotientAlwaysActive (mspToSpanProgram P) alwaysRows)

/-- Exact specification of `mspQuotientAlwaysActive`. -/
theorem mspQuotientAlwaysActive_spec {F : Type} [Field F] {n a : Nat}
    (P : MonotoneSpanProgram F n) (alwaysRows : Fin a → (Fin P.cols → F)) :
    let P' := mspQuotientAlwaysActive P alwaysRows
    P'.size = P.size ∧ P'.cols ≤ P.cols ∧
    ∀ x : Assignment n,
      mspAccepts P' x ↔
        ∃ (c : Fin P.rows → F) (b : Fin a → F),
          (∀ i : Fin P.rows, x (P.label i) = false → c i = 0) ∧
          ∀ k : Fin P.cols,
            (∑ i : Fin P.rows, c i * P.mat i k) + (∑ j : Fin a, b j * alwaysRows j k) =
              P.target k := by
  have h1 := spQuotientAlwaysActive_spec (mspToSpanProgram P) alwaysRows
  have hmono : (spQuotientAlwaysActive (mspToSpanProgram P) alwaysRows).IsMonotone := fun _ => rfl
  have h2 := spToMSP_spec (spQuotientAlwaysActive (mspToSpanProgram P) alwaysRows) hmono
  dsimp only [mspQuotientAlwaysActive]
  refine ⟨by rw [h2.1, h1.1]; rfl, h1.2.1, fun x => ?_⟩
  rw [h2.2 x, h1.2.2 x]
  simp only [mspToSpanProgram, lit_eval_pos]
  exact Iff.rfl

/-- Helper embedding of `Fin (1 + m) → F` where coordinate `0` stores the target inner product and
coordinates `1 + i` store the `i`-th row inner product. -/
private def dualColVec {F : Type} [Field F] {m d : Nat}
    (mat : Fin m → Fin d → F) (target : Fin d → F) (k : Fin d) : Fin (1 + m) → F :=
  fun j => if h : j.val = 0 then target k else mat ⟨j.val - 1, by omega⟩ k

private def dualRowVec {F : Type} [Field F] {m : Nat} (i : Fin m) : Fin (1 + m) → F :=
  fun j => if j.val = 1 + i.val then (-1 : F) else 0

private def dualTargetVec {F : Type} [Field F] (m : Nat) : Fin (1 + m) → F :=
  fun j => if j.val = 0 then 1 else 0

/-- **Exact Size-Preserving General Span Program Complementation (`spComplement`):**
Constructs a span program of identical size `S.size` computing `¬ spAccepts S x` over any field `F`,
by negating every literal label and quotienting out the column space of `(target, M)`. -/
noncomputable def spComplement {F : Type} [Field F] {n : Nat}
    (S : SpanProgram F n) : SpanProgram F n :=
  let base : SpanProgram F n :=
    { rows := S.rows
      cols := 1 + S.rows
      label := fun i => ⟨(S.label i).var, !(S.label i).sign⟩
      mat := fun i => dualRowVec i
      target := dualTargetVec S.rows }
  spQuotientAlwaysActive base (dualColVec S.mat S.target)

/-- Exact specification of `spComplement`: preserves `size` identically and complements acceptance. -/
theorem spComplement_spec {F : Type} [Field F] {n : Nat} (S : SpanProgram F n) :
    (spComplement S).size = S.size ∧
    ∀ x : Assignment n, spAccepts (spComplement S) x ↔ ¬ spAccepts S x := by
  let base : SpanProgram F n :=
    { rows := S.rows, cols := 1 + S.rows,
      label := fun i => ⟨(S.label i).var, !(S.label i).sign⟩,
      mat := fun i => dualRowVec i, target := dualTargetVec S.rows }
  have hq := spQuotientAlwaysActive_spec base (dualColVec S.mat S.target)
  refine ⟨hq.1, fun x => ?_⟩
  change spAccepts (spQuotientAlwaysActive base (dualColVec S.mat S.target)) x ↔ ¬ spAccepts S x
  rw [hq.2.2 x, sp_rejects_iff_dual]
  have hnegLit : ∀ i : Fin S.rows,
      (Lit.mk (S.label i).var !(S.label i).sign).eval x = !(S.label i).eval x := by
    intro i
    dsimp only [Lit.eval]
    cases (S.label i).sign <;> cases x (S.label i).var <;> rfl
  constructor
  · rintro ⟨c, w, hsupp, hspan⟩
    refine ⟨w, ?_, ?_⟩
    · have h0 := hspan (⟨0, by omega⟩ : Fin (1 + S.rows))
      have hrow0 : (∑ i : Fin S.rows, c i * dualRowVec i ⟨0, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne0 : (0 : Nat) ≠ 1 + i.val := by omega
        simp [dualRowVec, hne0]
      change (∑ i : Fin S.rows, c i * dualRowVec i ⟨0, by omega⟩) +
          (∑ k : Fin S.cols, w k * dualColVec S.mat S.target k ⟨0, by omega⟩) =
          dualTargetVec S.rows ⟨0, by omega⟩ at h0
      rw [hrow0, zero_add] at h0
      unfold vecDot
      simpa [dualColVec, dualTargetVec, mul_comm] using h0
    · intro i hi
      have hci : c i = 0 := hsupp i (by dsimp only [base]; rw [hnegLit, hi]; rfl)
      have hi1 : 1 + i.val < 1 + S.rows := Nat.add_lt_add_left i.isLt 1
      have hrow := hspan (⟨1 + i.val, hi1⟩ : Fin (1 + S.rows))
      have hsum_c : (∑ r : Fin S.rows, c r * dualRowVec r ⟨1 + i.val, hi1⟩) = -c i := by
        rw [Finset.sum_eq_single i]
        · simp [dualRowVec]
        · intro r _ hne
          have hne' : i.val ≠ r.val := fun h => hne (Fin.ext h.symm)
          simp [dualRowVec, hne']
        · intro h; exact absurd (Finset.mem_univ i) h
      change (∑ r : Fin S.rows, c r * dualRowVec r ⟨1 + i.val, hi1⟩) +
          (∑ k : Fin S.cols, w k * dualColVec S.mat S.target k ⟨1 + i.val, hi1⟩) =
          dualTargetVec S.rows ⟨1 + i.val, hi1⟩ at hrow
      rw [hsum_c, hci, neg_zero, zero_add] at hrow
      unfold vecDot
      have hcol : ∀ k : Fin S.cols,
          w k * dualColVec S.mat S.target k ⟨1 + i.val, hi1⟩ = S.mat i k * w k := by
        intro k
        dsimp only [dualColVec]
        have hnz : ¬ (1 + i.val = 0) := by omega
        simp only [hnz, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, mul_comm]
      simp_rw [hcol] at hrow
      have hnz : ¬ (1 + i.val = 0) := by omega
      simpa [dualTargetVec, hnz] using hrow
  · rintro ⟨w, h1, horth⟩
    refine ⟨fun i => vecDot (S.mat i) w, w, ?_, ?_⟩
    · intro i hf
      dsimp only [base] at hf
      have ht : (S.label i).eval x = true := by
        rw [hnegLit] at hf
        cases h : (S.label i).eval x <;> simp_all
      exact horth i ht
    · intro j
      have hjlt : j.val < 1 + S.rows := j.isLt
      change (∑ r : Fin S.rows, vecDot (S.mat r) w * dualRowVec r j) +
          (∑ k : Fin S.cols, w k * dualColVec S.mat S.target k j) = dualTargetVec S.rows j
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj0]
        have hrow0 : (∑ i : Fin S.rows,
            vecDot (S.mat i) w * dualRowVec i ⟨0, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hne0 : (0 : Nat) ≠ 1 + i.val := by omega
            simp [dualRowVec, hne0]
        rw [hrow0, zero_add]
        unfold vecDot at h1
        simpa [dualColVec, dualTargetVec, mul_comm] using h1
      · let i : Fin S.rows := ⟨j.val - 1, by omega⟩
        have hi1 : 1 + i.val < 1 + S.rows := Nat.add_lt_add_left i.isLt 1
        have hji : j = ⟨1 + i.val, hi1⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hji]
        have hsum_c : (∑ r : Fin S.rows,
            vecDot (S.mat r) w * dualRowVec r ⟨1 + i.val, hi1⟩) = -vecDot (S.mat i) w := by
          rw [Finset.sum_eq_single i]
          · simp [dualRowVec]
          · intro r _ hne
            have hne' : i.val ≠ r.val := fun h => hne (Fin.ext h.symm)
            simp [dualRowVec, hne']
          · intro h; exact absurd (Finset.mem_univ i) h
        have hsum_w : (∑ k : Fin S.cols,
            w k * dualColVec S.mat S.target k ⟨1 + i.val, hi1⟩) = vecDot (S.mat i) w := by
          unfold vecDot
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [dualColVec]
          have hnz : ¬ (1 + i.val = 0) := by omega
          simp only [hnz, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, mul_comm]
        rw [hsum_c, hsum_w, neg_add_cancel]
        have hnz : ¬ (1 + i.val = 0) := by omega
        simp [dualTargetVec, hnz]

/-- **Exact Size-Preserving Monotone Span Program Duality (`mspDual`):**
For any `P : MonotoneSpanProgram F n` over any field `F`, constructs `P^d : MonotoneSpanProgram F n`
with identical size `P^d.size = P.size` computing the Boolean dual `x ↦ ¬ mspAccepts P (fun i => !x i)`. -/
noncomputable def mspDual {F : Type} [Field F] {n : Nat}
    (P : MonotoneSpanProgram F n) : MonotoneSpanProgram F n :=
  let base : MonotoneSpanProgram F n :=
    { rows := P.rows
      cols := 1 + P.rows
      label := P.label
      mat := fun i => dualRowVec i
      target := dualTargetVec P.rows }
  mspQuotientAlwaysActive base (dualColVec P.mat P.target)

/-- Exact specification of `mspDual`: preserves `size` identically and computes the monotone dual. -/
theorem mspDual_spec {F : Type} [Field F] {n : Nat} (P : MonotoneSpanProgram F n) :
    (mspDual P).size = P.size ∧
    ∀ x : Assignment n, mspAccepts (mspDual P) x ↔ ¬ mspAccepts P (fun i => !x i) := by
  let base : MonotoneSpanProgram F n :=
    { rows := P.rows, cols := 1 + P.rows, label := P.label,
      mat := fun i => dualRowVec i, target := dualTargetVec P.rows }
  have hq := mspQuotientAlwaysActive_spec base (dualColVec P.mat P.target)
  refine ⟨hq.1, fun x => ?_⟩
  change mspAccepts (mspQuotientAlwaysActive base (dualColVec P.mat P.target)) x ↔
    ¬ mspAccepts P (fun i => !x i)
  rw [hq.2.2 x, msp_rejects_iff_dual]
  constructor
  · rintro ⟨c, w, hsupp, hspan⟩
    refine ⟨w, ?_, ?_⟩
    · have h0 := hspan (⟨0, by omega⟩ : Fin (1 + P.rows))
      have hrow0 : (∑ i : Fin P.rows, c i * dualRowVec i ⟨0, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hne0 : (0 : Nat) ≠ 1 + i.val := by omega
          simp [dualRowVec, hne0]
      change (∑ i : Fin P.rows, c i * dualRowVec i ⟨0, by omega⟩) +
          (∑ k : Fin P.cols, w k * dualColVec P.mat P.target k ⟨0, by omega⟩) =
          dualTargetVec P.rows ⟨0, by omega⟩ at h0
      rw [hrow0, zero_add] at h0
      unfold vecDot
      simpa [dualColVec, dualTargetVec, mul_comm] using h0
    · intro i hi
      have hxf : x (P.label i) = false := by
        cases hx : x (P.label i) <;> simp_all
      have hci : c i = 0 := hsupp i hxf
      have hi1 : 1 + i.val < 1 + P.rows := Nat.add_lt_add_left i.isLt 1
      have hrow := hspan (⟨1 + i.val, hi1⟩ : Fin (1 + P.rows))
      have hsum_c : (∑ r : Fin P.rows, c r * dualRowVec r ⟨1 + i.val, hi1⟩) = -c i := by
        rw [Finset.sum_eq_single i]
        · simp [dualRowVec]
        · intro r _ hne
          have hne' : i.val ≠ r.val := fun h => hne (Fin.ext h.symm)
          simp [dualRowVec, hne']
        · intro h; exact absurd (Finset.mem_univ i) h
      change (∑ r : Fin P.rows, c r * dualRowVec r ⟨1 + i.val, hi1⟩) +
          (∑ k : Fin P.cols, w k * dualColVec P.mat P.target k ⟨1 + i.val, hi1⟩) =
          dualTargetVec P.rows ⟨1 + i.val, hi1⟩ at hrow
      rw [hsum_c, hci, neg_zero, zero_add] at hrow
      unfold vecDot
      have hcol : ∀ k : Fin P.cols,
          w k * dualColVec P.mat P.target k ⟨1 + i.val, hi1⟩ = P.mat i k * w k := by
        intro k
        dsimp only [dualColVec]
        have hnz : ¬ (1 + i.val = 0) := by omega
        simp only [hnz, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, mul_comm]
      simp_rw [hcol] at hrow
      have hnz : ¬ (1 + i.val = 0) := by omega
      simpa [dualTargetVec, hnz] using hrow
  · rintro ⟨w, h1, horth⟩
    refine ⟨fun i => vecDot (P.mat i) w, w, ?_, ?_⟩
    · intro i hxf
      exact horth i (by dsimp only [base] at hxf; simp [hxf])
    · intro j
      have hjlt : j.val < 1 + P.rows := j.isLt
      change (∑ r : Fin P.rows, vecDot (P.mat r) w * dualRowVec r j) +
          (∑ k : Fin P.cols, w k * dualColVec P.mat P.target k j) = dualTargetVec P.rows j
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj0]
        have hrow0 : (∑ i : Fin P.rows,
            vecDot (P.mat i) w * dualRowVec i ⟨0, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hne0 : (0 : Nat) ≠ 1 + i.val := by omega
            simp [dualRowVec, hne0]
        rw [hrow0, zero_add]
        unfold vecDot at h1
        simpa [dualColVec, dualTargetVec, mul_comm] using h1
      · let i : Fin P.rows := ⟨j.val - 1, by omega⟩
        have hi1 : 1 + i.val < 1 + P.rows := Nat.add_lt_add_left i.isLt 1
        have hji : j = ⟨1 + i.val, hi1⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hji]
        have hsum_c : (∑ r : Fin P.rows,
            vecDot (P.mat r) w * dualRowVec r ⟨1 + i.val, hi1⟩) = -vecDot (P.mat i) w := by
          rw [Finset.sum_eq_single i]
          · simp [dualRowVec]
          · intro r _ hne
            have hne' : i.val ≠ r.val := fun h => hne (Fin.ext h.symm)
            simp [dualRowVec, hne']
          · intro h; exact absurd (Finset.mem_univ i) h
        have hsum_w : (∑ k : Fin P.cols,
            w k * dualColVec P.mat P.target k ⟨1 + i.val, hi1⟩) = vecDot (P.mat i) w := by
          unfold vecDot
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [dualColVec]
          have hnz : ¬ (1 + i.val = 0) := by omega
          simp only [hnz, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, mul_comm]
        rw [hsum_c, hsum_w, neg_add_cancel]
        have hnz : ¬ (1 + i.val = 0) := by omega
        simp [dualTargetVec, hnz]

/-! ## Section 3: Closure under `AND` / `OR` & Linear-Size Formula Compilation -/

/-- Constant-`true` `SpanProgram` of size `0` (empty matrix with zero target). -/
def spConstTrue (R : Type) [CommRing R] (n : Nat) : SpanProgram R n where
  rows := 0
  cols := 0
  label := fun i => Fin.elim0 i
  mat := fun i => Fin.elim0 i
  target := fun k => Fin.elim0 k

/-- Constant-`false` `SpanProgram` of size `0` (empty matrix with nonzero target `[1]`). -/
def spConstFalse (R : Type) [CommRing R] (n : Nat) : SpanProgram R n where
  rows := 0
  cols := 1
  label := fun i => Fin.elim0 i
  mat := fun i => Fin.elim0 i
  target := fun _ => 1

/-- Single-literal `SpanProgram` of size `1` accepting iff `l.eval x = true`. -/
def spLit (R : Type) [CommRing R] {n : Nat} (l : Lit n) : SpanProgram R n where
  rows := 1
  cols := 1
  label := fun _ => l
  mat := fun _ _ => 1
  target := fun _ => 1

/-- Exact acceptance of `spConstTrue`. -/
theorem spConstTrue_accepts {R : Type} [CommRing R] {n : Nat} (x : Assignment n) :
    spAccepts (spConstTrue R n) x :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun k => Fin.elim0 k⟩

/-- Over any nontrivial commutative ring `R`, `spConstFalse R n` rejects every input. -/
theorem spConstFalse_rejects {R : Type} [CommRing R] [Nontrivial R] {n : Nat} (x : Assignment n) :
    ¬ spAccepts (spConstFalse R n) x := by
  rintro ⟨_, _, hspan⟩
  have h0 := hspan (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  change (∑ i : Fin 0, _ * _) = (1 : R) at h0
  simp at h0

/-- Over any nontrivial commutative ring `R`, `spLit R l` accepts `x` iff `l.eval x = true`. -/
theorem spLit_accepts_iff {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (l : Lit n) (x : Assignment n) :
    spAccepts (spLit R l) x ↔ l.eval x = true := by
  constructor
  · rintro ⟨c, hsupp, hspan⟩
    cases h : l.eval x with
    | true => rfl
    | false =>
        have h0 := hspan (0 : Fin 1)
        have hc0 : c (0 : Fin 1) = 0 := hsupp (0 : Fin 1) h
        change (∑ i : Fin 1, c i * (1 : R)) = (1 : R) at h0
        rw [Fin.sum_univ_one, hc0, zero_mul] at h0
        exact absurd h0 zero_ne_one
  · intro ht
    refine ⟨fun _ => 1, fun _ hf => ?_, fun _ => by change (∑ _ : Fin 1, (1 : R) * 1) = 1; simp⟩
    change l.eval x = false at hf
    rw [ht] at hf
    cases hf

/-- Direct-sum conjunction `S₁ ∧ S₂` of two general span programs (`size = S₁.size + S₂.size`). -/
def spAnd {R : Type} [CommRing R] {n : Nat}
    (S₁ S₂ : SpanProgram R n) : SpanProgram R n where
  rows := S₁.rows + S₂.rows
  cols := S₁.cols + S₂.cols
  label := fun i =>
    if h : i.val < S₁.rows then S₁.label ⟨i.val, h⟩
    else S₂.label ⟨i.val - S₁.rows, by omega⟩
  mat := fun i k =>
    if hi : i.val < S₁.rows then
      if hk : k.val < S₁.cols then S₁.mat ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0
    else
      if hk : k.val < S₁.cols then 0
      else S₂.mat ⟨i.val - S₁.rows, by omega⟩ ⟨k.val - S₁.cols, by omega⟩
  target := fun k =>
    if hk : k.val < S₁.cols then S₁.target ⟨k.val, hk⟩
    else S₂.target ⟨k.val - S₁.cols, by omega⟩

/-- Exact specification of `spAnd`: exact additive size and exact logical conjunction. -/
theorem spAnd_spec {R : Type} [CommRing R] {n : Nat}
    (S₁ S₂ : SpanProgram R n) :
    (spAnd S₁ S₂).size = S₁.size + S₂.size ∧
    ∀ x : Assignment n, spAccepts (spAnd S₁ S₂) x ↔ spAccepts S₁ x ∧ spAccepts S₂ x := by
  refine ⟨rfl, fun x => ?_⟩
  constructor
  · rintro ⟨c, hsupp, hspan⟩
    dsimp only [spAnd] at c hsupp hspan
    refine ⟨⟨fun i => c (Fin.castAdd S₂.rows i), ?_, ?_⟩,
            ⟨fun j => c (Fin.natAdd S₁.rows j), ?_, ?_⟩⟩
    · intro i hf
      apply hsupp (Fin.castAdd S₂.rows i)
      simp [Fin.castAdd, i.isLt, hf]
    · intro k
      have hk := hspan (Fin.castAdd S₂.cols k)
      change (∑ i : Fin (S₁.rows + S₂.rows), c i * (spAnd S₁ S₂).mat i (Fin.castAdd S₂.cols k)) =
        (spAnd S₁ S₂).target (Fin.castAdd S₂.cols k) at hk
      rw [Fin.sum_univ_add] at hk
      have h2 : (∑ j : Fin S₂.rows,
          c (Fin.natAdd S₁.rows j) * (spAnd S₁ S₂).mat (Fin.natAdd S₁.rows j) (Fin.castAdd S₂.cols k)) =
          0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ (S₁.rows + j.val < S₁.rows) := by omega
        simp [spAnd, Fin.natAdd, Fin.castAdd, hnot, k.isLt]
      rw [h2, add_zero] at hk
      simpa [spAnd, Fin.castAdd, k.isLt] using hk
    · intro j hf
      apply hsupp (Fin.natAdd S₁.rows j)
      have hnot : ¬ (S₁.rows + j.val < S₁.rows) := by omega
      simp [Fin.natAdd, hnot, hf]
    · intro k
      have hk := hspan (Fin.natAdd S₁.cols k)
      change (∑ i : Fin (S₁.rows + S₂.rows), c i * (spAnd S₁ S₂).mat i (Fin.natAdd S₁.cols k)) =
        (spAnd S₁ S₂).target (Fin.natAdd S₁.cols k) at hk
      rw [Fin.sum_univ_add] at hk
      have h1 : (∑ i : Fin S₁.rows,
          c (Fin.castAdd S₂.rows i) * (spAnd S₁ S₂).mat (Fin.castAdd S₂.rows i) (Fin.natAdd S₁.cols k)) =
          0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : ¬ (S₁.cols + k.val < S₁.cols) := by omega
        simp [spAnd, Fin.castAdd, Fin.natAdd, i.isLt, hnot]
      rw [h1, zero_add] at hk
      have hnotk : ¬ (S₁.cols + k.val < S₁.cols) := by omega
      have hcast : ∀ j : Fin S₂.rows,
          (spAnd S₁ S₂).mat (Fin.natAdd S₁.rows j) (Fin.natAdd S₁.cols k) = S₂.mat j k := by
        intro j
        have hnoti : ¬ (S₁.rows + j.val < S₁.rows) := by omega
        simp [spAnd, Fin.natAdd, hnoti, hnotk]
      simp_rw [hcast] at hk
      simpa [spAnd, Fin.natAdd, hnotk] using hk
  · rintro ⟨⟨c₁, hsupp₁, hspan₁⟩, ⟨c₂, hsupp₂, hspan₂⟩⟩
    dsimp only [spAccepts, spAnd]
    refine ⟨fun i => if h : i.val < S₁.rows then c₁ ⟨i.val, h⟩ else c₂ ⟨i.val - S₁.rows, by omega⟩,
      ?_, ?_⟩
    · intro i hf
      by_cases hi : i.val < S₁.rows
      · simp only [hi, ↓reduceDIte] at hf ⊢
        exact hsupp₁ ⟨i.val, hi⟩ hf
      · simp only [hi, ↓reduceDIte] at hf ⊢
        exact hsupp₂ ⟨i.val - S₁.rows, by omega⟩ hf
    · intro k
      rw [Fin.sum_univ_add]
      by_cases hk : k.val < S₁.cols
      · have h2 : (∑ j : Fin S₂.rows,
            (if h : (Fin.natAdd S₁.rows j).val < S₁.rows then c₁ ⟨_, h⟩
             else c₂ ⟨(Fin.natAdd S₁.rows j).val - S₁.rows, by omega⟩) *
              (if hi : (Fin.natAdd S₁.rows j).val < S₁.rows then
                if hk' : k.val < S₁.cols then S₁.mat ⟨_, hi⟩ ⟨_, hk'⟩ else 0
               else
                if hk' : k.val < S₁.cols then 0
                else S₂.mat ⟨(Fin.natAdd S₁.rows j).val - S₁.rows, by omega⟩
                  ⟨k.val - S₁.cols, by omega⟩)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : ¬ (S₁.rows + j.val < S₁.rows) := by omega
          simp [Fin.natAdd, hnot, hk]
        rw [h2, add_zero]
        have h1 : ∀ i : Fin S₁.rows,
            (if h : (Fin.castAdd S₂.rows i).val < S₁.rows then c₁ ⟨_, h⟩
             else c₂ ⟨(Fin.castAdd S₂.rows i).val - S₁.rows, by omega⟩) *
              (if hi : (Fin.castAdd S₂.rows i).val < S₁.rows then
                if hk' : k.val < S₁.cols then S₁.mat ⟨_, hi⟩ ⟨_, hk'⟩ else 0
               else
                if hk' : k.val < S₁.cols then 0
                else S₂.mat ⟨(Fin.castAdd S₂.rows i).val - S₁.rows, by omega⟩
                  ⟨k.val - S₁.cols, by omega⟩) = c₁ i * S₁.mat i ⟨k.val, hk⟩ := by
          intro i
          simp [Fin.castAdd, i.isLt, hk]
        simp_rw [h1]
        simpa [hk] using hspan₁ ⟨k.val, hk⟩
      · have h1 : (∑ i : Fin S₁.rows,
            (if h : (Fin.castAdd S₂.rows i).val < S₁.rows then c₁ ⟨_, h⟩
             else c₂ ⟨(Fin.castAdd S₂.rows i).val - S₁.rows, by omega⟩) *
              (if hi : (Fin.castAdd S₂.rows i).val < S₁.rows then
                if hk' : k.val < S₁.cols then S₁.mat ⟨_, hi⟩ ⟨_, hk'⟩ else 0
               else
                if hk' : k.val < S₁.cols then 0
                else S₂.mat ⟨(Fin.castAdd S₂.rows i).val - S₁.rows, by omega⟩
                  ⟨k.val - S₁.cols, by omega⟩)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [Fin.castAdd, i.isLt, hk]
        rw [h1, zero_add]
        have h2 : ∀ j : Fin S₂.rows,
            (if h : (Fin.natAdd S₁.rows j).val < S₁.rows then c₁ ⟨_, h⟩
             else c₂ ⟨(Fin.natAdd S₁.rows j).val - S₁.rows, by omega⟩) *
              (if hi : (Fin.natAdd S₁.rows j).val < S₁.rows then
                if hk' : k.val < S₁.cols then S₁.mat ⟨_, hi⟩ ⟨_, hk'⟩ else 0
               else
                if hk' : k.val < S₁.cols then 0
                else S₂.mat ⟨(Fin.natAdd S₁.rows j).val - S₁.rows, by omega⟩
                  ⟨k.val - S₁.cols, by omega⟩) =
              c₂ j * S₂.mat j ⟨k.val - S₁.cols, by omega⟩ := by
          intro j
          have hnot : ¬ (S₁.rows + j.val < S₁.rows) := by omega
          simp [Fin.natAdd, hnot, hk]
        simp_rw [h2]
        simpa [hk] using hspan₂ ⟨k.val - S₁.cols, by omega⟩

/-- Helper constructing the shared-target disjunction `S₁ ∨ S₂` given nonzero target coordinates
`k₁`, `k₂`. -/
noncomputable def spOrCore {F : Type} [Field F] {n : Nat}
    (S₁ S₂ : SpanProgram F n) (k₁ : Fin S₁.cols) (k₂ : Fin S₂.cols) : SpanProgram F n :=
  let a₁ := (S₁.target k₁)⁻¹
  let a₂ := (S₂.target k₂)⁻¹
  { rows := S₁.rows + S₂.rows
    cols := 1 + S₁.cols + S₂.cols
    label := fun i =>
      if hi : i.val < S₁.rows then S₁.label ⟨i.val, hi⟩
      else S₂.label ⟨i.val - S₁.rows, by omega⟩
    mat := fun i col =>
      if hi : i.val < S₁.rows then
        let r := S₁.mat ⟨i.val, hi⟩
        if h0 : col.val = 0 then a₁ * r k₁
        else if hcol : col.val < 1 + S₁.cols then
          r ⟨col.val - 1, by omega⟩ - (a₁ * r k₁) * S₁.target ⟨col.val - 1, by omega⟩
        else 0
      else
        let s := S₂.mat ⟨i.val - S₁.rows, by omega⟩
        if h0 : col.val = 0 then a₂ * s k₂
        else if hcol : col.val < 1 + S₁.cols then 0
        else
          s ⟨col.val - (1 + S₁.cols), by omega⟩ -
            (a₂ * s k₂) * S₂.target ⟨col.val - (1 + S₁.cols), by omega⟩
    target := fun col => if col.val = 0 then 1 else 0 }

private theorem spOrCore_spec {F : Type} [Field F] {n : Nat}
    (S₁ S₂ : SpanProgram F n) (k₁ : Fin S₁.cols) (hk₁ : S₁.target k₁ ≠ 0)
    (k₂ : Fin S₂.cols) (hk₂ : S₂.target k₂ ≠ 0) (x : Assignment n) :
    spAccepts (spOrCore S₁ S₂ k₁ k₂) x ↔ spAccepts S₁ x ∨ spAccepts S₂ x := by
  let a₁ := (S₁.target k₁)⁻¹
  let a₂ := (S₂.target k₂)⁻¹
  have ha₁ : a₁ * S₁.target k₁ = 1 := inv_mul_cancel₀ hk₁
  have ha₂ : a₂ * S₂.target k₂ = 1 := inv_mul_cancel₀ hk₂
  constructor
  · rintro ⟨c, hsupp, hspan⟩
    let c' : Fin (S₁.rows + S₂.rows) → F := c
    let c₁ : Fin S₁.rows → F := fun i => c' (Fin.castAdd S₂.rows i)
    let c₂ : Fin S₂.rows → F := fun j => c' (Fin.natAdd S₁.rows j)
    let lam₁ : F := ∑ i : Fin S₁.rows, c₁ i * (a₁ * S₁.mat i k₁)
    let lam₂ : F := ∑ j : Fin S₂.rows, c₂ j * (a₂ * S₂.mat j k₂)
    have hspan' : ∀ col : Fin (1 + S₁.cols + S₂.cols),
        (∑ i : Fin (S₁.rows + S₂.rows), c' i * (spOrCore S₁ S₂ k₁ k₂).mat i col) =
          (spOrCore S₁ S₂ k₁ k₂).target col := hspan
    have hcol0 : lam₁ + lam₂ = 1 := by
      let z0 : Fin (1 + S₁.cols + S₂.cols) := ⟨0, by omega⟩
      have h0 := hspan' z0
      rw [Fin.sum_univ_add] at h0
      have h0_1 : ∀ i : Fin S₁.rows,
          c' (Fin.castAdd S₂.rows i) * (spOrCore S₁ S₂ k₁ k₂).mat (Fin.castAdd S₂.rows i) z0 =
          c₁ i * (a₁ * S₁.mat i k₁) := fun i => by simp [spOrCore, z0, Fin.castAdd, i.isLt, c₁, a₁]
      have h0_2 : ∀ j : Fin S₂.rows,
          c' (Fin.natAdd S₁.rows j) * (spOrCore S₁ S₂ k₁ k₂).mat (Fin.natAdd S₁.rows j) z0 =
          c₂ j * (a₂ * S₂.mat j k₂) := fun j => by
        have hnot : ¬ (S₁.rows + j.val < S₁.rows) := by omega
        simp [spOrCore, z0, Fin.natAdd, hnot, c₂, a₂]
      simp_rw [h0_1, h0_2] at h0
      have ht0 : (spOrCore S₁ S₂ k₁ k₂).target z0 = 1 := by simp [spOrCore, z0]
      rw [ht0] at h0
      exact h0
    have hblk₁ : ∀ col : Fin S₁.cols,
        (∑ i : Fin S₁.rows, c₁ i * S₁.mat i col) = lam₁ * S₁.target col := by
      intro col
      let col1 : Fin (1 + S₁.cols + S₂.cols) := ⟨1 + col.val, by omega⟩
      have hcol := hspan' col1
      rw [Fin.sum_univ_add] at hcol
      have hnz : ¬ (1 + col.val = 0) := by omega
      have hlt : 1 + col.val < 1 + S₁.cols := by omega
      have hzero₂ : (∑ j : Fin S₂.rows,
          c' (Fin.natAdd S₁.rows j) *
            (spOrCore S₁ S₂ k₁ k₂).mat (Fin.natAdd S₁.rows j) col1) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnoti : ¬ (S₁.rows + j.val < S₁.rows) := by omega
        simp [spOrCore, col1, Fin.natAdd, hnoti, hnz, hlt]
      rw [hzero₂, add_zero] at hcol
      have hterm : ∀ i : Fin S₁.rows,
          c' (Fin.castAdd S₂.rows i) *
            (spOrCore S₁ S₂ k₁ k₂).mat (Fin.castAdd S₂.rows i) col1 =
          c₁ i * S₁.mat i col - (c₁ i * (a₁ * S₁.mat i k₁)) * S₁.target col := by
        intro i
        simp only [spOrCore, col1, Fin.val_castAdd, i.isLt, ↓reduceDIte, hnz, ↓reduceIte, hlt,
          Nat.add_sub_cancel_left, Fin.eta, c₁, a₁]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul] at hcol
      have hrhs : (spOrCore S₁ S₂ k₁ k₂).target col1 = 0 := by
        simp [spOrCore, col1, hnz]
      rw [hrhs] at hcol
      exact sub_eq_zero.mp hcol
    have hblk₂ : ∀ col : Fin S₂.cols,
        (∑ j : Fin S₂.rows, c₂ j * S₂.mat j col) = lam₂ * S₂.target col := by
      intro col
      let col2 : Fin (1 + S₁.cols + S₂.cols) := ⟨1 + S₁.cols + col.val, by omega⟩
      have hcol := hspan' col2
      rw [Fin.sum_univ_add] at hcol
      have hnz : ¬ (1 + S₁.cols + col.val = 0) := by omega
      have hnotlt : ¬ (1 + S₁.cols + col.val < 1 + S₁.cols) := by omega
      have hzero₁ : (∑ i : Fin S₁.rows,
          c' (Fin.castAdd S₂.rows i) *
            (spOrCore S₁ S₂ k₁ k₂).mat (Fin.castAdd S₂.rows i) col2) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [spOrCore, col2, Fin.castAdd, i.isLt, hnz, hnotlt]
      rw [hzero₁, zero_add] at hcol
      have hterm : ∀ j : Fin S₂.rows,
          c' (Fin.natAdd S₁.rows j) *
            (spOrCore S₁ S₂ k₁ k₂).mat (Fin.natAdd S₁.rows j) col2 =
          c₂ j * S₂.mat j col - (c₂ j * (a₂ * S₂.mat j k₂)) * S₂.target col := by
        intro j
        have hnoti : ¬ (S₁.rows + j.val < S₁.rows) := by omega
        simp only [spOrCore, col2, Fin.natAdd, hnoti, ↓reduceDIte, hnz, ↓reduceIte, hnotlt,
          Nat.add_sub_cancel_left, Fin.eta, c₂, a₂]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul] at hcol
      have hrhs : (spOrCore S₁ S₂ k₁ k₂).target col2 = 0 := by
        simp [spOrCore, col2, hnz]
      rw [hrhs] at hcol
      exact sub_eq_zero.mp hcol
    by_cases hlam1 : lam₁ ≠ 0
    · left
      refine ⟨fun i => lam₁⁻¹ * c₁ i, ?_, ?_⟩
      · intro i hf
        have hc0 : c₁ i = 0 := by
          apply hsupp (Fin.castAdd S₂.rows i)
          simp [spOrCore, Fin.castAdd, i.isLt, hf]
        dsimp only
        rw [hc0, mul_zero]
      · intro col
        calc
          ∑ i : Fin S₁.rows, (lam₁⁻¹ * c₁ i) * S₁.mat i col
              = lam₁⁻¹ * ∑ i : Fin S₁.rows, c₁ i * S₁.mat i col := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
          _ = lam₁⁻¹ * (lam₁ * S₁.target col) := by rw [hblk₁ col]
          _ = S₁.target col := by rw [← mul_assoc, inv_mul_cancel₀ hlam1, one_mul]
    · have hlam1_zero : lam₁ = 0 := Classical.not_not.mp hlam1
      have hlam2 : lam₂ ≠ 0 := by
        rw [hlam1_zero, zero_add] at hcol0
        rw [hcol0]; exact one_ne_zero
      right
      refine ⟨fun j => lam₂⁻¹ * c₂ j, ?_, ?_⟩
      · intro j hf
        have hc0 : c₂ j = 0 := by
          apply hsupp (Fin.natAdd S₁.rows j)
          have hnoti : ¬ (S₁.rows + j.val < S₁.rows) := by omega
          simp [spOrCore, Fin.natAdd, hnoti, hf]
        dsimp only
        rw [hc0, mul_zero]
      · intro col
        calc
          ∑ j : Fin S₂.rows, (lam₂⁻¹ * c₂ j) * S₂.mat j col
              = lam₂⁻¹ * ∑ j : Fin S₂.rows, c₂ j * S₂.mat j col := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
          _ = lam₂⁻¹ * (lam₂ * S₂.target col) := by rw [hblk₂ col]
          _ = S₂.target col := by rw [← mul_assoc, inv_mul_cancel₀ hlam2, one_mul]
  · rintro (⟨c₁, hsupp₁, hspan₁⟩ | ⟨c₂, hsupp₂, hspan₂⟩)
    · refine ⟨fun i => if hi : i.val < S₁.rows then c₁ ⟨i.val, hi⟩ else 0, ?_, ?_⟩
      · intro i hf
        by_cases hi : i.val < S₁.rows
        · simp only [hi, ↓reduceDIte]
          exact hsupp₁ ⟨i.val, hi⟩ (by simpa [spOrCore, hi] using hf)
        · simp [hi]
      · intro col
        have hcol_lt : col.val < 1 + S₁.cols + S₂.cols := col.isLt
        change (∑ i : Fin (S₁.rows + S₂.rows),
            (if hi : i.val < S₁.rows then c₁ ⟨i.val, hi⟩ else 0) *
              (spOrCore S₁ S₂ k₁ k₂).mat i col) = (if col.val = 0 then 1 else 0)
        rw [Fin.sum_univ_add]
        have h2zero : (∑ j : Fin S₂.rows,
            (if hi : (Fin.natAdd S₁.rows j).val < S₁.rows then c₁ ⟨_, hi⟩ else 0) *
              (spOrCore S₁ S₂ k₁ k₂).mat (Fin.natAdd S₁.rows j) col) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hnot : ¬ (S₁.rows + j.val < S₁.rows) := by omega
            simp [Fin.natAdd, hnot]
        rw [h2zero, add_zero]
        by_cases hc0 : col.val = 0
        · have hsum : (∑ i : Fin S₁.rows,
              (if hi : (Fin.castAdd S₂.rows i).val < S₁.rows then c₁ ⟨_, hi⟩ else 0) *
                (spOrCore S₁ S₂ k₁ k₂).mat (Fin.castAdd S₂.rows i) col) =
              a₁ * (∑ i : Fin S₁.rows, c₁ i * S₁.mat i k₁) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [spOrCore, Fin.val_castAdd, i.isLt, ↓reduceDIte, hc0, ↓reduceIte, Fin.eta, a₁]
            ring
          rw [hsum, hspan₁ k₁, ha₁]
          simp [hc0]
        · by_cases hclt : col.val < 1 + S₁.cols
          · let idx : Fin S₁.cols := ⟨col.val - 1, by omega⟩
            have hsum : (∑ i : Fin S₁.rows,
                (if hi : (Fin.castAdd S₂.rows i).val < S₁.rows then c₁ ⟨_, hi⟩ else 0) *
                  (spOrCore S₁ S₂ k₁ k₂).mat (Fin.castAdd S₂.rows i) col) =
                (∑ i : Fin S₁.rows, c₁ i * S₁.mat i idx) -
                  (a₁ * ∑ i : Fin S₁.rows, c₁ i * S₁.mat i k₁) * S₁.target idx := by
              rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [spOrCore, Fin.val_castAdd, i.isLt, ↓reduceDIte, hc0, ↓reduceIte, hclt,
                Fin.eta, a₁]
              dsimp only [idx]
              ring
            rw [hsum, hspan₁ idx, hspan₁ k₁, ha₁, one_mul, sub_self]
            simp [hc0]
          · have hsum : (∑ i : Fin S₁.rows,
                (if hi : (Fin.castAdd S₂.rows i).val < S₁.rows then c₁ ⟨_, hi⟩ else 0) *
                  (spOrCore S₁ S₂ k₁ k₂).mat (Fin.castAdd S₂.rows i) col) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                simp [spOrCore, Fin.castAdd, i.isLt, hc0, hclt]
            rw [hsum]
            simp [hc0]
    · refine ⟨fun i =>
        if hi : i.val < S₁.rows then 0
        else c₂ ⟨i.val - S₁.rows, by have := i.isLt; dsimp [spOrCore] at this; omega⟩,
        ?_, ?_⟩
      · intro i hf
        have hilt : i.val < S₁.rows + S₂.rows := i.isLt
        by_cases hi : i.val < S₁.rows
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          exact hsupp₂ ⟨i.val - S₁.rows, by omega⟩ (by simpa [spOrCore, hi] using hf)
      · intro col
        have hcol_lt : col.val < 1 + S₁.cols + S₂.cols := col.isLt
        change (∑ i : Fin (S₁.rows + S₂.rows),
            (if hi : i.val < S₁.rows then 0 else c₂ ⟨i.val - S₁.rows, by omega⟩) *
              (spOrCore S₁ S₂ k₁ k₂).mat i col) = (if col.val = 0 then 1 else 0)
        rw [Fin.sum_univ_add]
        have h1zero : (∑ i : Fin S₁.rows,
            (if hi : (Fin.castAdd S₂.rows i).val < S₁.rows then 0
             else c₂ ⟨(Fin.castAdd S₂.rows i).val - S₁.rows, by omega⟩) *
              (spOrCore S₁ S₂ k₁ k₂).mat (Fin.castAdd S₂.rows i) col) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [Fin.castAdd, i.isLt]
        rw [h1zero, zero_add]
        by_cases hc0 : col.val = 0
        · have hsum : (∑ j : Fin S₂.rows,
              (if hi : (Fin.natAdd S₁.rows j).val < S₁.rows then 0
               else c₂ ⟨(Fin.natAdd S₁.rows j).val - S₁.rows, by omega⟩) *
                (spOrCore S₁ S₂ k₁ k₂).mat (Fin.natAdd S₁.rows j) col) =
              a₂ * (∑ j : Fin S₂.rows, c₂ j * S₂.mat j k₂) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hnot : ¬ (S₁.rows + j.val < S₁.rows) := by omega
            simp only [spOrCore, Fin.val_natAdd, hnot, ↓reduceDIte, hc0, ↓reduceIte,
              Nat.add_sub_cancel_left, Fin.eta, a₂]
            ring
          rw [hsum, hspan₂ k₂, ha₂]
          simp [hc0]
        · by_cases hclt : col.val < 1 + S₁.cols
          · have hsum : (∑ j : Fin S₂.rows,
                (if hi : (Fin.natAdd S₁.rows j).val < S₁.rows then 0
                 else c₂ ⟨(Fin.natAdd S₁.rows j).val - S₁.rows, by omega⟩) *
                  (spOrCore S₁ S₂ k₁ k₂).mat (Fin.natAdd S₁.rows j) col) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have hnot : ¬ (S₁.rows + j.val < S₁.rows) := by omega
                simp [spOrCore, Fin.natAdd, hnot, hc0, hclt]
            rw [hsum]
            simp [hc0]
          · let idx : Fin S₂.cols := ⟨col.val - (1 + S₁.cols), by omega⟩
            have hsum : (∑ j : Fin S₂.rows,
                (if hi : (Fin.natAdd S₁.rows j).val < S₁.rows then 0
                 else c₂ ⟨(Fin.natAdd S₁.rows j).val - S₁.rows, by omega⟩) *
                  (spOrCore S₁ S₂ k₁ k₂).mat (Fin.natAdd S₁.rows j) col) =
                (∑ j : Fin S₂.rows, c₂ j * S₂.mat j idx) -
                  (a₂ * ∑ j : Fin S₂.rows, c₂ j * S₂.mat j k₂) * S₂.target idx := by
              rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hnot : ¬ (S₁.rows + j.val < S₁.rows) := by omega
              simp only [spOrCore, Fin.val_natAdd, hnot, ↓reduceDIte, hc0, ↓reduceIte, hclt,
                Nat.add_sub_cancel_left, Fin.eta, a₂]
              dsimp only [idx]
              ring
            rw [hsum, hspan₂ idx, hspan₂ k₂, ha₂, one_mul, sub_self]
            simp [hc0]

/-- Shared-target disjunction `S₁ ∨ S₂` of two span programs over a field `F`, using a single
shared target coordinate when both targets are nonzero (and size `0` when either target is `0`). -/
noncomputable def spOr {F : Type} [Field F] {n : Nat}
    (S₁ S₂ : SpanProgram F n) : SpanProgram F n :=
  if h1 : ∃ k₁ : Fin S₁.cols, S₁.target k₁ ≠ 0 then
    if h2 : ∃ k₂ : Fin S₂.cols, S₂.target k₂ ≠ 0 then
      spOrCore S₁ S₂ (Classical.choose h1) (Classical.choose h2)
    else spConstTrue F n
  else spConstTrue F n

/-- Exact specification of `spOr`: linear row bound `≤ S₁.size + S₂.size` and exact disjunction. -/
theorem spOr_spec {F : Type} [Field F] {n : Nat}
    (S₁ S₂ : SpanProgram F n) :
    (spOr S₁ S₂).size ≤ S₁.size + S₂.size ∧
    ∀ x : Assignment n, spAccepts (spOr S₁ S₂) x ↔ spAccepts S₁ x ∨ spAccepts S₂ x := by
  by_cases h1 : ∃ k₁ : Fin S₁.cols, S₁.target k₁ ≠ 0
  · by_cases h2 : ∃ k₂ : Fin S₂.cols, S₂.target k₂ ≠ 0
    · refine ⟨by simp [spOr, spOrCore, h1, h2, SpanProgram.size], fun x => ?_⟩
      simp only [spOr, h1, h2, ↓reduceDIte]
      exact spOrCore_spec S₁ S₂ (Classical.choose h1) (Classical.choose_spec h1)
        (Classical.choose h2) (Classical.choose_spec h2) x
    · have ht2 : ∀ k : Fin S₂.cols, S₂.target k = 0 := fun k =>
        Classical.not_not.mp fun hne => h2 ⟨k, hne⟩
      refine ⟨by simp [spOr, h1, h2, spConstTrue, SpanProgram.size], fun x => ?_⟩
      simp only [spOr, h1, h2, ↓reduceDIte]
      exact ⟨fun _ => Or.inr ⟨fun _ => 0, fun _ _ => rfl, fun k => by simp [ht2 k]⟩,
        fun _ => spConstTrue_accepts x⟩
  · have ht1 : ∀ k : Fin S₁.cols, S₁.target k = 0 := fun k =>
      Classical.not_not.mp fun hne => h1 ⟨k, hne⟩
    refine ⟨by simp [spOr, h1, spConstTrue, SpanProgram.size], fun x => ?_⟩
    simp only [spOr, h1, ↓reduceDIte]
    exact ⟨fun _ => Or.inl ⟨fun _ => 0, fun _ _ => rfl, fun k => by simp [ht1 k]⟩,
      fun _ => spConstTrue_accepts x⟩

/-- Monotone span program conjunction `P₁ ∧ P₂` with exact additive size `P₁.size + P₂.size`. -/
def mspAnd {R : Type} [CommRing R] {n : Nat}
    (P₁ P₂ : MonotoneSpanProgram R n) : MonotoneSpanProgram R n :=
  spToMSP (spAnd (mspToSpanProgram P₁) (mspToSpanProgram P₂))

/-- Monotone span program disjunction `P₁ ∨ P₂` over a field `F` with size `≤ P₁.size + P₂.size`. -/
noncomputable def mspOr {F : Type} [Field F] {n : Nat}
    (P₁ P₂ : MonotoneSpanProgram F n) : MonotoneSpanProgram F n :=
  spToMSP (spOr (mspToSpanProgram P₁) (mspToSpanProgram P₂))

/-- Exact specification of `mspAnd`. -/
theorem mspAnd_spec {R : Type} [CommRing R] {n : Nat}
    (P₁ P₂ : MonotoneSpanProgram R n) :
    (mspAnd P₁ P₂).size = P₁.size + P₂.size ∧
    ∀ x : Assignment n, mspAccepts (mspAnd P₁ P₂) x ↔ mspAccepts P₁ x ∧ mspAccepts P₂ x := by
  have hmono : (spAnd (mspToSpanProgram P₁) (mspToSpanProgram P₂)).IsMonotone := by
    intro i
    dsimp only [spAnd, mspToSpanProgram]
    split_ifs <;> rfl
  have h1 := spToMSP_spec (spAnd (mspToSpanProgram P₁) (mspToSpanProgram P₂)) hmono
  have h2 := spAnd_spec (mspToSpanProgram P₁) (mspToSpanProgram P₂)
  refine ⟨by rw [mspAnd, h1.1, h2.1]; rfl, fun x => ?_⟩
  rw [mspAnd, h1.2 x, h2.2 x, mspToSpanProgram_accepts_iff, mspToSpanProgram_accepts_iff]

/-- Exact specification of `mspOr`. -/
theorem mspOr_spec {F : Type} [Field F] {n : Nat}
    (P₁ P₂ : MonotoneSpanProgram F n) :
    (mspOr P₁ P₂).size ≤ P₁.size + P₂.size ∧
    ∀ x : Assignment n, mspAccepts (mspOr P₁ P₂) x ↔ mspAccepts P₁ x ∨ mspAccepts P₂ x := by
  have hmono : (spOr (mspToSpanProgram P₁) (mspToSpanProgram P₂)).IsMonotone := by
    by_cases h1 : ∃ k₁ : Fin (mspToSpanProgram P₁).cols, (mspToSpanProgram P₁).target k₁ ≠ 0
    · by_cases h2 : ∃ k₂ : Fin (mspToSpanProgram P₂).cols, (mspToSpanProgram P₂).target k₂ ≠ 0
      · have heq : spOr (mspToSpanProgram P₁) (mspToSpanProgram P₂) =
            spOrCore (mspToSpanProgram P₁) (mspToSpanProgram P₂)
              (Classical.choose h1) (Classical.choose h2) := by
          simp [spOr, h1, h2]
        rw [heq]
        intro i
        dsimp only [spOrCore, mspToSpanProgram]
        split_ifs <;> rfl
      · have heq : spOr (mspToSpanProgram P₁) (mspToSpanProgram P₂) = spConstTrue F n := by
          simp [spOr, h1, h2]
        rw [heq]
        intro i
        exact Fin.elim0 i
    · have heq : spOr (mspToSpanProgram P₁) (mspToSpanProgram P₂) = spConstTrue F n := by
        simp [spOr, h1]
      rw [heq]
      intro i
      exact Fin.elim0 i
  have h1 := spToMSP_spec (spOr (mspToSpanProgram P₁) (mspToSpanProgram P₂)) hmono
  have h2 := spOr_spec (mspToSpanProgram P₁) (mspToSpanProgram P₂)
  refine ⟨by rw [mspOr, h1.1]; exact h2.1, fun x => ?_⟩
  rw [mspOr, h1.2 x, h2.2 x, mspToSpanProgram_accepts_iff, mspToSpanProgram_accepts_iff]

/-- Fan-in-2 general Boolean formula in negation normal form (constants, literals, `and`, `or`). -/
inductive BoolFormula (n : Nat) where
  -- Boolean constant `true` or `false`.
  | const (b : Bool)
  -- Literal `x_i` or `¬x_i`.
  | literal (l : Lit n)
  -- Conjunction `l ∧ r`.
  | and (l r : BoolFormula n)
  -- Disjunction `l ∨ r`.
  | or (l r : BoolFormula n)
  deriving DecidableEq, Repr

/-- Evaluate a `BoolFormula n` on Boolean assignment `x`. -/
def BoolFormula.eval {n : Nat} : BoolFormula n → Assignment n → Bool
  | .const b, _ => b
  | .literal l, x => l.eval x
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Number of literal leaves in a `BoolFormula n`. -/
def BoolFormula.leafCount {n : Nat} : BoolFormula n → Nat
  | .const _ => 0
  | .literal _ => 1
  | .and l r => l.leafCount + r.leafCount
  | .or l r => l.leafCount + r.leafCount

/-- Number of variable leaves in a `MonoFormula n`. -/
def monoFormulaLeafCount {n : Nat} : MonoFormula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .and l r => monoFormulaLeafCount l + monoFormulaLeafCount r
  | .or l r => monoFormulaLeafCount l + monoFormulaLeafCount r

/-- Compile any `BoolFormula n` linearly into a `SpanProgram F n` over any field `F`. -/
noncomputable def compileBoolFormulaToSP (F : Type) [Field F] {n : Nat} :
    BoolFormula n → SpanProgram F n
  | .const true => spConstTrue F n
  | .const false => spConstFalse F n
  | .literal l => spLit F l
  | .and l r => spAnd (compileBoolFormulaToSP F l) (compileBoolFormulaToSP F r)
  | .or l r => spOr (compileBoolFormulaToSP F l) (compileBoolFormulaToSP F r)

/-- Every `BoolFormula n` compiles into a `SpanProgram F n` of exact linear size `≤ φ.leafCount`. -/
theorem compileBoolFormulaToSP_spec (F : Type) [Field F] {n : Nat} (φ : BoolFormula n) :
    (compileBoolFormulaToSP F φ).size ≤ φ.leafCount ∧
    ∀ x : Assignment n, spAccepts (compileBoolFormulaToSP F φ) x ↔ φ.eval x = true := by
  induction φ with
  | const b =>
      cases b with
      | true =>
          exact ⟨Nat.le_refl 0, fun x => ⟨fun _ => rfl, fun _ => spConstTrue_accepts x⟩⟩
      | false =>
          exact ⟨Nat.le_refl 0, fun x =>
            ⟨fun h => False.elim (spConstFalse_rejects x h), fun h => by cases h⟩⟩
  | literal l =>
      exact ⟨Nat.le_refl 1, fun x => spLit_accepts_iff l x⟩
  | and l r ihl ihr =>
      have h := spAnd_spec (compileBoolFormulaToSP F l) (compileBoolFormulaToSP F r)
      refine ⟨by dsimp only [compileBoolFormulaToSP, BoolFormula.leafCount]; rw [h.1]; omega,
        fun x => ?_⟩
      dsimp only [compileBoolFormulaToSP, BoolFormula.eval]
      rw [h.2 x, ihl.2 x, ihr.2 x, Bool.and_eq_true]
  | or l r ihl ihr =>
      have h := spOr_spec (compileBoolFormulaToSP F l) (compileBoolFormulaToSP F r)
      refine ⟨by dsimp only [compileBoolFormulaToSP, BoolFormula.leafCount]; have := h.1; omega,
        fun x => ?_⟩
      dsimp only [compileBoolFormulaToSP, BoolFormula.eval]
      rw [h.2 x, ihl.2 x, ihr.2 x, Bool.or_eq_true]

/-- Compile any `MonoFormula n` linearly into a `MonotoneSpanProgram F n` over any field `F`. -/
noncomputable def compileMonoFormulaToMSP (F : Type) [Field F] {n : Nat} :
    MonoFormula n → MonotoneSpanProgram F n
  | .const true => spToMSP (spConstTrue F n)
  | .const false => spToMSP (spConstFalse F n)
  | .var v => spToMSP (spLit F ⟨v, true⟩)
  | .and l r => mspAnd (compileMonoFormulaToMSP F l) (compileMonoFormulaToMSP F r)
  | .or l r => mspOr (compileMonoFormulaToMSP F l) (compileMonoFormulaToMSP F r)

/-- Every `MonoFormula n` compiles into a `MonotoneSpanProgram F n` of linear size
`≤ monoFormulaLeafCount φ`. -/
theorem compileMonoFormulaToMSP_spec (F : Type) [Field F] {n : Nat} (φ : MonoFormula n) :
    (compileMonoFormulaToMSP F φ).size ≤ monoFormulaLeafCount φ ∧
    ∀ x : Assignment n, mspAccepts (compileMonoFormulaToMSP F φ) x ↔ φ.eval x = true := by
  induction φ with
  | const b =>
      cases b with
      | true =>
          have h := spToMSP_spec (spConstTrue F n) (fun i => Fin.elim0 i)
          exact ⟨Nat.le_refl 0, fun x =>
            ⟨fun _ => rfl, fun _ => (h.2 x).mpr (spConstTrue_accepts x)⟩⟩
      | false =>
          have h := spToMSP_spec (spConstFalse F n) (fun i => Fin.elim0 i)
          exact ⟨Nat.le_refl 0, fun x =>
            ⟨fun ha => False.elim (spConstFalse_rejects x ((h.2 x).mp ha)), fun h => by cases h⟩⟩
  | var v =>
      have h := spToMSP_spec (spLit F ⟨v, true⟩) (fun _ => rfl)
      refine ⟨Nat.le_refl 1, fun x => ?_⟩
      dsimp only [compileMonoFormulaToMSP, MonoFormula.eval]
      rw [h.2 x, spLit_accepts_iff, lit_eval_pos]
  | and l r ihl ihr =>
      have h := mspAnd_spec (compileMonoFormulaToMSP F l) (compileMonoFormulaToMSP F r)
      refine ⟨by dsimp only [compileMonoFormulaToMSP, monoFormulaLeafCount]; rw [h.1]; omega,
        fun x => ?_⟩
      dsimp only [compileMonoFormulaToMSP, MonoFormula.eval]
      rw [h.2 x, ihl.2 x, ihr.2 x, Bool.and_eq_true]
  | or l r ihl ihr =>
      have h := mspOr_spec (compileMonoFormulaToMSP F l) (compileMonoFormulaToMSP F r)
      refine ⟨by dsimp only [compileMonoFormulaToMSP, monoFormulaLeafCount]; have := h.1; omega,
        fun x => ?_⟩
      dsimp only [compileMonoFormulaToMSP, MonoFormula.eval]
      rw [h.2 x, ihl.2 x, ihr.2 x, Bool.or_eq_true]

/-! ## Section 4: Linear-Algebraic Evaluation, `SP_{𝔽₂} ⊆ P/poly`, & Linear-Size `MOD_p` -/

/-- Active transposed matrix `M_x^T : Matrix (Fin S.cols) (Fin S.rows) F` whose `i`-th column is
`S.mat i` if `(S.label i).eval x = true` and `0` otherwise. -/
def activeColMat {F : Type} [Field F] {n : Nat}
    (S : SpanProgram F n) (x : Assignment n) : Matrix (Fin S.cols) (Fin S.rows) F :=
  fun k i => if (S.label i).eval x = true then S.mat i k else 0

/-- Augmented transposed matrix `[M_x^T | target] : Matrix (Fin S.cols) (Fin (S.rows + 1)) F`. -/
def augmentedColMat {F : Type} [Field F] {n : Nat}
    (S : SpanProgram F n) (x : Assignment n) : Matrix (Fin S.cols) (Fin (S.rows + 1)) F :=
  fun k j =>
    if h : j.val < S.rows then activeColMat S x k ⟨j.val, h⟩ else S.target k

/-- **Linear-Algebraic Rank Characterization (`sp_accepts_iff_rank_eq`):**
Over any field `F`, `spAccepts S x` holds if and only if appending `S.target` as an extra column
leaves the matrix rank unchanged: `rank(M_x^T) = rank([M_x^T | target])`. -/
theorem sp_accepts_iff_rank_eq {F : Type} [Field F] {n : Nat}
    (S : SpanProgram F n) (x : Assignment n) :
    spAccepts S x ↔
      Matrix.rank (activeColMat S x) = Matrix.rank (augmentedColMat S x) := by
  classical
  have hrange_act : LinearMap.range (Matrix.mulVecLin (activeColMat S x)) = activeRowSpan S x := by
    ext v
    rw [LinearMap.mem_range]
    let Sv : SpanProgram F n :=
      { rows := S.rows, cols := S.cols, label := S.label, mat := S.mat, target := v }
    have hact_eq : activeRowSpan Sv x = activeRowSpan S x := rfl
    rw [← hact_eq, ← spAccepts_iff_mem_activeRowSpan Sv x]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨fun i => if (S.label i).eval x = true then c i else 0, ?_, ?_⟩
      · intro i hf; simp [Sv, hf]
      · intro k
        simp only [Sv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, activeColMat]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases h : (S.label i).eval x <;> simp [mul_comm]
    · rintro ⟨c, hsupp, hspan⟩
      refine ⟨c, ?_⟩
      funext k
      have hk := hspan k
      dsimp only [Sv] at hk
      rw [← hk]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, activeColMat]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases h : (S.label i).eval x with
      | true => simp [mul_comm]
      | false => simp [hsupp i h]
  have hrange_aug : LinearMap.range (Matrix.mulVecLin (augmentedColMat S x)) =
      activeRowSpan S x ⊔ Submodule.span F {S.target} := by
    ext v
    rw [LinearMap.mem_range, Submodule.mem_sup]
    constructor
    · rintro ⟨c, rfl⟩
      let u : Fin S.cols → F := Matrix.mulVecLin (activeColMat S x) (fun i => c (Fin.castAdd 1 i))
      refine ⟨u, ?_, c ⟨S.rows, Nat.lt_succ_self S.rows⟩ • S.target,
        Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
      · rw [← hrange_act]; exact ⟨_, rfl⟩
      · funext k
        simp only [u, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp [augmentedColMat, Fin.castSucc, Fin.castAdd, i.isLt]
        · simp [augmentedColMat, Fin.last, mul_comm]
    · rintro ⟨u, hu, w, hw, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [← hrange_act, LinearMap.mem_range] at hu
      obtain ⟨c, rfl⟩ := hu
      refine ⟨fun j => if h : j.val < S.rows then c ⟨j.val, h⟩ else a, ?_⟩
      funext k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [augmentedColMat, Fin.castSucc, i.isLt]
      · simp [augmentedColMat, Fin.last, mul_comm]
  have hle_sub : LinearMap.range (Matrix.mulVecLin (activeColMat S x)) ≤
      LinearMap.range (Matrix.mulVecLin (augmentedColMat S x)) := by
    rw [hrange_act, hrange_aug]; exact le_sup_left
  rw [spAccepts_iff_mem_activeRowSpan]
  constructor
  · intro hmem
    have heq : LinearMap.range (Matrix.mulVecLin (augmentedColMat S x)) =
        LinearMap.range (Matrix.mulVecLin (activeColMat S x)) := by
      rw [hrange_act, hrange_aug, sup_eq_left, Submodule.span_singleton_le_iff_mem]
      exact hmem
    unfold Matrix.rank
    rw [heq]
  · intro hrank
    have heq := Submodule.eq_of_le_of_finrank_eq hle_sub hrank
    rw [hrange_act, hrange_aug] at heq
    have hmem_aug : S.target ∈ activeRowSpan S x ⊔ Submodule.span F {S.target} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self S.target)
    rwa [← heq] at hmem_aug

/-- Column-rank compression: reduces the ambient column count of any `SpanProgram F n` over a field
`F` to `cols' ≤ min S.cols (S.rows + 1)` without altering rows, labels, or accepted language. -/
noncomputable def spCompressCols {F : Type} [Field F] {n : Nat}
    (S : SpanProgram F n) : SpanProgram F n :=
  let allVecs : Fin (S.rows + 1) → (Fin S.cols → F) :=
    fun j => if h : j.val < S.rows then S.mat ⟨j.val, h⟩ else S.target
  let U : Submodule F (Fin S.cols → F) := Submodule.span F (Set.range allVecs)
  let b := Module.finBasis F U
  { rows := S.rows
    cols := Module.finrank F U
    label := S.label
    mat := fun i => b.repr ⟨S.mat i, Submodule.subset_span ⟨⟨i.val, by omega⟩, by simp [allVecs, i.isLt]⟩⟩
    target := b.repr ⟨S.target, Submodule.subset_span ⟨⟨S.rows, by omega⟩, by simp [allVecs]⟩⟩ }

/-- Exact specification of `spCompressCols`: preserves `size` and accepted language while bounding
`cols ≤ min S.cols (S.rows + 1)`. -/
theorem spCompressCols_spec {F : Type} [Field F] {n : Nat} (S : SpanProgram F n) :
    let S' := spCompressCols S
    S'.size = S.size ∧ S'.cols ≤ S.cols ∧ S'.cols ≤ S.rows + 1 ∧
    ∀ x : Assignment n, spAccepts S' x ↔ spAccepts S x := by
  classical
  let allVecs : Fin (S.rows + 1) → (Fin S.cols → F) :=
    fun j => if h : j.val < S.rows then S.mat ⟨j.val, h⟩ else S.target
  let U : Submodule F (Fin S.cols → F) := Submodule.span F (Set.range allVecs)
  let b := Module.finBasis F U
  have hcol1 : Module.finrank F U ≤ S.cols := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le U
  have hcol2 : Module.finrank F U ≤ S.rows + 1 := by
    have h1 := finrank_span_le_card (R := F) (Set.range allVecs)
    have h2 : (Set.range allVecs).toFinset.card ≤ S.rows + 1 := by
      have hsub : (Set.range allVecs).toFinset ⊆ Finset.univ.image allVecs := by
        intro v hv
        rw [Set.mem_toFinset, Set.mem_range] at hv
        obtain ⟨j, rfl⟩ := hv
        exact Finset.mem_image_of_mem allVecs (Finset.mem_univ j)
      exact le_trans (Finset.card_le_card hsub)
        (le_trans Finset.card_image_le (by simp))
    exact le_trans h1 h2
  refine ⟨rfl, hcol1, hcol2, fun x => ?_⟩
  let mU : Fin S.rows → U := fun i =>
    ⟨S.mat i, Submodule.subset_span ⟨⟨i.val, by omega⟩, by simp [allVecs, i.isLt]⟩⟩
  let tU : U :=
    ⟨S.target, Submodule.subset_span ⟨⟨S.rows, by omega⟩, by simp [allVecs]⟩⟩
  have hiff_vec : ∀ c : Fin S.rows → F,
      (∀ k : Fin (Module.finrank F U), (∑ i : Fin S.rows, c i * b.repr (mU i) k) = b.repr tU k) ↔
      (∀ k : Fin S.cols, (∑ i : Fin S.rows, c i * S.mat i k) = S.target k) := by
    intro c
    have h1 : (∀ k : Fin (Module.finrank F U),
        (∑ i : Fin S.rows, c i * b.repr (mU i) k) = b.repr tU k) ↔
        b.repr (∑ i : Fin S.rows, c i • mU i) = b.repr tU := by
      rw [map_sum]
      constructor
      · intro h
        ext k
        simpa [Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul] using h k
      · intro h k
        have hk := congrFun (congrArg DFunLike.coe h) k
        simpa [Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul] using hk
    rw [h1, b.repr.injective.eq_iff, Subtype.ext_iff]
    constructor
    · intro h k
      have hk := congrFun h k
      simpa [mU, tU, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, smul_eq_mul] using hk
    · intro h
      funext k
      simpa [mU, tU, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, smul_eq_mul] using h k
  simp only [spAccepts, spCompressCols]
  constructor
  · rintro ⟨c, hsupp, hspan⟩
    exact ⟨c, hsupp, (hiff_vec c).mp hspan⟩
  · rintro ⟨c, hsupp, hspan⟩
    exact ⟨c, hsupp, (hiff_vec c).mpr hspan⟩

/-- Zero-gate dual-rail wire projection mapping `InterpWire (2 * n)` back to `InterpWire n`. -/
private def substDualRailWire (n : Nat) : InterpWire (2 * n) → InterpWire n
  | .const b => .const b
  | .lit i s => if h : i.val < n then .lit ⟨i.val, h⟩ s else .lit ⟨i.val - n, by omega⟩ (!s)
  | .gate idx => .gate idx

private def substDualRailGate (n : Nat) : InterpGate (2 * n) → InterpGate n
  | .not w => .not (substDualRailWire n w)
  | .and l r => .and (substDualRailWire n l) (substDualRailWire n r)
  | .or l r => .or (substDualRailWire n l) (substDualRailWire n r)

/-- **Constructive `SP_{𝔽₂} ⊆ P/poly` Compiler (`spF2ToGeneralCircuit`):**
Compiles ANY general `SpanProgram (ZMod 2) n` into an explicit well-formed general Boolean circuit
`InterpCircuit n` of polynomial size `≤ (S.rows + 1) * (9 * S.cols ^ 2 + 6 * S.cols) + S.cols + 1`
via dual-rail reduction and `TardosNonMonotonePolyCircuitAndGap.mspToGeneralCircuit`. -/
def spF2ToGeneralCircuit {n : Nat} (S : SpanProgram (ZMod 2) n) : InterpCircuit n :=
  let C := mspToGeneralCircuit (spToDualRailMSP S)
  { gates := C.gates.map (substDualRailGate n)
    output := substDualRailWire n C.output }

/-- Exact specification of `spF2ToGeneralCircuit`: produces a well-formed `InterpCircuit n` of
explicit polynomial size computing `spEvalBool S x` on every assignment `x : Assignment n`. -/
theorem spF2ToGeneralCircuit_spec {n : Nat} (S : SpanProgram (ZMod 2) n) :
    let C := spF2ToGeneralCircuit S
    C.WellFormed ∧
    C.size ≤ (S.rows + 1) * (9 * S.cols ^ 2 + 6 * S.cols) + S.cols + 1 ∧
    ∀ x : Assignment n, C.eval x = spEvalBool S x := by
  let M := spToDualRailMSP S
  let C0 := mspToGeneralCircuit M
  have hC0 := mspToGeneralCircuit_spec M
  have hwf_wire : ∀ (k : Nat) (w : InterpWire (2 * n)),
      (substDualRailWire n w).valid k = w.valid k := by
    intro k w
    cases w with
    | const _ => rfl
    | «lit» i s =>
        dsimp only [substDualRailWire]
        split_ifs <;> rfl
    | gate _ => rfl
  have hwf_gate : ∀ (k : Nat) (g : InterpGate (2 * n)),
      (substDualRailGate n g).valid k = g.valid k := by
    intro k g
    cases g <;> simp [substDualRailGate, InterpGate.valid, hwf_wire]
  have hC_wf : (spF2ToGeneralCircuit S).WellFormed := by
    refine ⟨?_, ?_⟩
    · dsimp only [spF2ToGeneralCircuit]
      rw [List.length_map, hwf_wire]
      exact hC0.1.1
    · intro i hi
      dsimp only [spF2ToGeneralCircuit] at hi ⊢
      rw [List.getElem_map, hwf_gate]
      exact hC0.1.2 i (by simpa using hi)
  have hsz : (spF2ToGeneralCircuit S).size ≤
      (S.rows + 1) * (9 * S.cols ^ 2 + 6 * S.cols) + S.cols + 1 := by
    dsimp only [InterpCircuit.size, spF2ToGeneralCircuit]
    rw [List.length_map]
    exact hC0.2.1
  refine ⟨hC_wf, hsz, fun x => ?_⟩
  have hwire_eval : ∀ (acc : List Bool) (w : InterpWire (2 * n)),
      (substDualRailWire n w).eval x acc = w.eval (dualRailAssign x) acc := by
    intro acc w
    cases w with
    | const _ => rfl
    | «lit» i s =>
        dsimp only [substDualRailWire, InterpWire.eval, dualRailAssign]
        by_cases h : i.val < n
        · simp [h]
        · simp only [h, ↓reduceDIte]
          cases x ⟨i.val - n, by omega⟩ <;> cases s <;> rfl
    | gate _ => rfl
  have hgate_eval : ∀ (acc : List Bool) (g : InterpGate (2 * n)),
      (substDualRailGate n g).eval x acc = g.eval (dualRailAssign x) acc := by
    intro acc g
    cases g <;> simp [substDualRailGate, InterpGate.eval, hwire_eval]
  have hgates_eval : ∀ (gs : List (InterpGate (2 * n))) (acc : List Bool),
      evalInterpGates x (gs.map (substDualRailGate n)) acc =
        evalInterpGates (dualRailAssign x) gs acc := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        simp only [List.map_cons, evalInterpGates, List.foldl_cons, hgate_eval]
        exact ih _
  have heval_C : (spF2ToGeneralCircuit S).eval x = C0.eval (dualRailAssign x) := by
    dsimp only [InterpCircuit.eval, spF2ToGeneralCircuit]
    rw [hgates_eval, hwire_eval]
  rw [heval_C, hC0.2.2 (dualRailAssign x)]
  apply Bool.eq_iff_iff.mpr
  rw [mspEvalBool_eq_true_iff, spEvalBool_eq_true_iff]
  exact spToDualRailMSP_accepts_iff S x

/-- **Linear-Size `MOD_p` Span Program (`modPSpanProgram p k`):**
On `k` Boolean inputs over `ZMod p` (`2 ≤ p`), uses `2 * k` rows and `k + 1` columns to accept
`x : Assignment k` iff `∑ i, (if x i then 1 else 0) ≡ 1 (mod p)` (exact `Parity` at `p = 2`). -/
def modPSpanProgram (p k : Nat) : SpanProgram (ZMod p) k where
  rows := 2 * k
  cols := k + 1
  label := fun i =>
    if h : i.val < k then ⟨⟨i.val, h⟩, true⟩ else ⟨⟨i.val - k, by omega⟩, false⟩
  mat := fun i col =>
    if h : i.val < k then
      if col.val = i.val then 1 else if col.val = k then 1 else 0
    else
      if col.val = i.val - k then 1 else 0
  target := fun _ => 1

/-- Exact specification of `modPSpanProgram p k`: linear size `2 * k` computing `MOD_p`. -/
theorem modPSpanProgram_spec (p k : Nat) (hp : 2 ≤ p) :
    let S := modPSpanProgram p k
    S.size = 2 * k ∧
    ∀ x : Assignment k,
      spAccepts S x ↔ (∑ i : Fin k, (if x i then (1 : ZMod p) else 0)) = 1 := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨rfl, fun x => ?_⟩
  have h2k : 2 * k = k + k := by omega
  let e : Fin (k + k) ≃ Fin (2 * k) := finCongr h2k.symm
  constructor
  · rintro ⟨c, hsupp, hspan⟩
    let c' : Fin (2 * k) → ZMod p := c
    have hspan' : ∀ col : Fin (k + 1),
        (∑ r : Fin (2 * k), c' r * (modPSpanProgram p k).mat r col) = 1 := hspan
    have hcoeff : ∀ i : Fin k,
        c' (e (Fin.castAdd k i)) = (if x i then (1 : ZMod p) else 0) := by
      intro i
      let ci : Fin (k + 1) := ⟨i.val, by omega⟩
      have hcol := hspan' ci
      rw [← Equiv.sum_comp e, Fin.sum_univ_add] at hcol
      have h1 : (∑ j : Fin k,
          c' (e (Fin.castAdd k j)) *
            (modPSpanProgram p k).mat (e (Fin.castAdd k j)) ci) =
          c' (e (Fin.castAdd k i)) := by
        rw [Finset.sum_eq_single i]
        · simp [e, ci, modPSpanProgram, i.isLt]
        · intro j _ hne
          have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
          have hnek : i.val ≠ k := by omega
          simp [e, ci, modPSpanProgram, j.isLt, hne', hnek]
        · intro h; exact absurd (Finset.mem_univ i) h
      have h2 : (∑ j : Fin k,
          c' (e (Fin.natAdd k j)) *
            (modPSpanProgram p k).mat (e (Fin.natAdd k j)) ci) =
          c' (e (Fin.natAdd k i)) := by
        rw [Finset.sum_eq_single i]
        · have hnot : ¬ (k + i.val < k) := by omega
          simp [e, ci, modPSpanProgram, hnot]
        · intro j _ hne
          have hnot : ¬ (k + j.val < k) := by omega
          have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
          simp [e, ci, modPSpanProgram, hnot, hne']
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [h1, h2] at hcol
      cases hx : x i with
      | true =>
          have hc2 : c' (e (Fin.natAdd k i)) = 0 := by
            apply hsupp (e (Fin.natAdd k i))
            have hnot : ¬ (k + i.val < k) := by omega
            simp only [modPSpanProgram, e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, hnot,
              ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
            rw [lit_eval_neg, hx]; rfl
          rw [hc2, add_zero] at hcol
          simpa using hcol
      | false =>
          have hc1 : c' (e (Fin.castAdd k i)) = 0 := by
            apply hsupp (e (Fin.castAdd k i))
            simp only [modPSpanProgram, e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, i.isLt,
              ↓reduceDIte, Fin.eta]
            rw [lit_eval_pos, hx]
          simpa using hc1
    let ck : Fin (k + 1) := ⟨k, by omega⟩
    have hlast := hspan' ck
    rw [← Equiv.sum_comp e, Fin.sum_univ_add] at hlast
    have hbot : (∑ j : Fin k,
        c' (e (Fin.natAdd k j)) *
          (modPSpanProgram p k).mat (e (Fin.natAdd k j)) ck) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ (k + j.val < k) := by omega
      have hne : k ≠ j.val := by omega
      simp [e, ck, modPSpanProgram, hnot, hne]
    rw [hbot, add_zero] at hlast
    have htop : (∑ i : Fin k,
        c' (e (Fin.castAdd k i)) *
          (modPSpanProgram p k).mat (e (Fin.castAdd k i)) ck) =
        ∑ i : Fin k, (if x i then (1 : ZMod p) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : k ≠ i.val := by omega
      simp only [modPSpanProgram, ck, e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, i.isLt,
        ↓reduceDIte, hne, ↓reduceIte, mul_one]
      exact hcoeff i
    rw [htop] at hlast
    exact hlast
  · intro hsum
    refine ⟨fun r =>
      if h : r.val < k then (if x ⟨r.val, h⟩ then 1 else 0)
      else (if x ⟨r.val - k, by have := r.isLt; dsimp [modPSpanProgram] at this; omega⟩ then 0 else 1),
      ?_, ?_⟩
    · intro r hf
      have hrlt : r.val < 2 * k := r.isLt
      by_cases hr : r.val < k
      · simp only [modPSpanProgram, hr, ↓reduceDIte] at hf ⊢
        rw [lit_eval_pos] at hf
        simp [hf]
      · simp only [modPSpanProgram, hr, ↓reduceDIte] at hf ⊢
        rw [lit_eval_neg] at hf
        have ht : x ⟨r.val - k, by omega⟩ = true := by
          cases hx : x ⟨r.val - k, by omega⟩ <;> simp_all
        simp [ht]
    · intro col
      have hcol_lt : col.val < k + 1 := col.isLt
      change (∑ r : Fin (2 * k),
          (if h : r.val < k then (if x ⟨r.val, h⟩ then (1 : ZMod p) else 0)
           else (if x ⟨r.val - k, by omega⟩ then 0 else 1)) *
            (modPSpanProgram p k).mat r col) = 1
      rw [← Equiv.sum_comp e, Fin.sum_univ_add]
      by_cases hck : col.val < k
      · let i : Fin k := ⟨col.val, hck⟩
        have h1 : (∑ j : Fin k,
            (if h : (e (Fin.castAdd k j)).val < k then (if x ⟨_, h⟩ then (1 : ZMod p) else 0)
             else (if x ⟨(e (Fin.castAdd k j)).val - k, by omega⟩ then 0 else 1)) *
              (modPSpanProgram p k).mat (e (Fin.castAdd k j)) col) =
            (if x i then 1 else 0) := by
          rw [Finset.sum_eq_single i]
          · simp [e, modPSpanProgram, i, hck]
          · intro j _ hne
            have hne' : col.val ≠ j.val := fun h => hne (Fin.ext h.symm)
            have hnek : col.val ≠ k := by omega
            simp [e, modPSpanProgram, j.isLt, hne', hnek]
          · intro h; exact absurd (Finset.mem_univ i) h
        have h2 : (∑ j : Fin k,
            (if h : (e (Fin.natAdd k j)).val < k then (if x ⟨_, h⟩ then (1 : ZMod p) else 0)
             else (if x ⟨(e (Fin.natAdd k j)).val - k, by omega⟩ then 0 else 1)) *
              (modPSpanProgram p k).mat (e (Fin.natAdd k j)) col) =
            (if x i then 0 else 1) := by
          rw [Finset.sum_eq_single i]
          · have hnot : ¬ (k + i.val < k) := by omega
            simp [e, modPSpanProgram, i, hnot]
          · intro j _ hne
            have hnot : ¬ (k + j.val < k) := by omega
            have hne' : col.val ≠ j.val := fun h => hne (Fin.ext h.symm)
            simp [e, modPSpanProgram, hnot, hne']
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [h1, h2]
        cases x i <;> simp
      · have hceq : col.val = k := by omega
        have hbot : (∑ j : Fin k,
            (if h : (e (Fin.natAdd k j)).val < k then (if x ⟨_, h⟩ then (1 : ZMod p) else 0)
             else (if x ⟨(e (Fin.natAdd k j)).val - k, by omega⟩ then 0 else 1)) *
              (modPSpanProgram p k).mat (e (Fin.natAdd k j)) col) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : ¬ (k + j.val < k) := by omega
          have hne : col.val ≠ j.val := by omega
          simp [e, modPSpanProgram, hnot, hne]
        rw [hbot, add_zero]
        have htop : (∑ j : Fin k,
            (if h : (e (Fin.castAdd k j)).val < k then (if x ⟨_, h⟩ then (1 : ZMod p) else 0)
             else (if x ⟨(e (Fin.castAdd k j)).val - k, by omega⟩ then 0 else 1)) *
              (modPSpanProgram p k).mat (e (Fin.castAdd k j)) col) =
            ∑ j : Fin k, (if x j then (1 : ZMod p) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne : col.val ≠ j.val := by omega
          simp [e, modPSpanProgram, j.isLt, hne, hceq]
        rw [htop, hsum]

/-- Dual-rail **Monotone Span Program (`modPDualRailMSP p k`)** of exact linear size `2 * k`
computing `MOD_p` (and `Parity` at `p = 2`) on the dual-rail slice `dualRailAssign x`. -/
def modPDualRailMSP (p k : Nat) : MonotoneSpanProgram (ZMod p) (2 * k) :=
  spToDualRailMSP (modPSpanProgram p k)

/-- Exact specification of `modPDualRailMSP p k`. -/
theorem modPDualRailMSP_spec (p k : Nat) (hp : 2 ≤ p) :
    (modPDualRailMSP p k).size = 2 * k ∧
    ∀ x : Assignment k,
      mspAccepts (modPDualRailMSP p k) (dualRailAssign x) ↔
        (∑ i : Fin k, (if x i then (1 : ZMod p) else 0)) = 1 := by
  refine ⟨rfl, fun x => ?_⟩
  rw [modPDualRailMSP, spToDualRailMSP_accepts_iff]
  exact (modPSpanProgram_spec p k hp).2 x

end PNP.PudlakSgallSpanProgramCore
