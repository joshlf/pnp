/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Rank
import PNP.Nisan91NonCommABPCore

/-!
# Nisan's Exact Rank Characterization of Non-Commutative ABPs (STOC 1991, Theorem 1)

This module proves **both directions** of Noam Nisan's exact linear-algebraic characterization
of layered non-commutative Algebraic Branching Programs (*STOC 1991*, Theorem 1) over **every**
field `F` (arbitrary characteristic):

1. **Unconditional Rank Lower Bound (`Section 1`):**
   - Using the prefix-suffix matrix factorization `nisanMat B.evalPoly d k = B.prefixMat k * B.suffixMat k`
     from `PNP.Nisan91NonCommABPCore`, proves `nisan91_abp_width_ge_rank`:
     `(nisanMat f d k.val).rank ≤ B.width k` for every layer `k : Fin (d + 1)`, and
     `nisan91_abp_size_ge_sum_ranks`:
     `∑ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ B.totalSize`.

2. **Exact Constructive Converse via Row-Space Transition Synthesis (`Section 2`):**
   - For any homogeneous degree-`d` polynomial `f : NCPoly F n`, defines the layer-`k` row space
     `nisanRowSpace f d k = Submodule.span F (Set.range (nisanMat f d k).row)` of dimension
     `Module.finrank F (nisanRowSpace f d k) = (nisanMat f d k).rank`.
   - Defines the left-derivative prefix-shift linear map `shiftSuffixLinear` sending each row
     `(nisanMat f d k).row u` into `(nisanMat f d (k + 1)).row (wordSnoc u i)`, proves it
     restricts to `nisanRowShift : nisanRowSpace f d k →ₗ[F] nisanRowSpace f d (k + 1)`, and
     synthesizes `nisanMinABP F f d : NCABP F n d` in a basis of `nisanRowSpace f d k`.
   - Proves `nisan91_abp_min_width_exists`: `nisanMinABP F f d` computes `f` with layer-`k`
     width **identically equal** to `(nisanMat f d k.val).rank` for every `k : Fin (d + 1)`
     (including `f = 0` and `d = 0`), and normalizes to a unit-weighted single-source/single-sink
     optimal `NCABP` whenever `1 ≤ d` and `f ≠ 0` (`nisan91_abp_min_singleSourceSink_exists`).

3. **Exact Minimum Size Formula & Formula Lower-Bound Bridge (`Section 3`):**
   - Defines `minNCABPSize F d f` as the infimum of `B.totalSize` over all `NCABP F n d`
     computing `f`, proves `minNCABPSize_eq_sum_ranks`:
     `minNCABPSize F d f = ∑ k : Fin (d + 1), (nisanMat f d k.val).rank`,
     deduces the non-commutative formula size bound `nisan91_formula_size_ge_sum_ranks`, and
     assembles the unified Theorem 1 statement `nisan91_exact_rank_characterization`.
-/

namespace PNP.Nisan91ExactRankCharCore

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore

/-! ## Section 1: Unconditional Matrix-Rank Lower Bound for `NCABP` -/

/-- **Nisan's Layer-`k` Rank Lower Bound (`nisan91_abp_width_ge_rank`):**
Over every field `F`, if a layered `NCABP F n d` `B` computes `f`, then at every layer
`k : Fin (d + 1)`, `(nisanMat f d k.val).rank ≤ B.width k`. -/
theorem nisan91_abp_width_ge_rank {F : Type*} [Field F] {n d : Nat}
    (B : NCABP F n d) {f : NCPoly F n} (hB : B.evalPoly = f) (k : Fin (d + 1)) :
    (nisanMat f d k.val).rank ≤ B.width k := by
  have hk : k.val ≤ d := Nat.le_of_lt_succ k.isLt
  rw [← hB, nisanMat_evalPoly_eq_mul B k.val hk]
  calc
    (B.prefixMat k.val hk * B.suffixMat k.val hk).rank
      ≤ (B.prefixMat k.val hk).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin (B.width ⟨k.val, Nat.lt_succ_of_le hk⟩)) :=
        Matrix.rank_le_card_width (B.prefixMat k.val hk)
    _ = B.width k := by simp

/-- **Nisan's Total-Size Lower Bound (`nisan91_abp_size_ge_sum_ranks`):**
Over every field `F`, every layered `NCABP F n d` computing `f` satisfies
`∑ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ B.totalSize`. -/
theorem nisan91_abp_size_ge_sum_ranks {F : Type*} [Field F] {n d : Nat}
    (B : NCABP F n d) {f : NCPoly F n} (hB : B.evalPoly = f) :
    ∑ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ B.totalSize :=
  Finset.sum_le_sum fun k _ => nisan91_abp_width_ge_rank B hB k

/-! ## Section 2: Constructive Row-Space Synthesis (`nisanMinABP`) -/

/-- Append a single letter `a : Fin n` to the end of a length-`k` word `u : Fin k → Fin n`. -/
def wordSnoc {n k : Nat} (u : Fin k → Fin n) (a : Fin n) : Fin (k + 1) → Fin n :=
  Fin.snoc u a

/-- `List.ofFn (wordSnoc u a) = List.ofFn u ++ [a]`. -/
theorem list_ofFn_wordSnoc {n k : Nat} (u : Fin k → Fin n) (a : Fin n) :
    List.ofFn (wordSnoc u a) = List.ofFn u ++ [a] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [wordSnoc]

/-- Prepend a single letter `a : Fin n` to a length-`(d - (k + 1))` suffix to form a
length-`(d - k)` suffix when `k < d`. -/
def wordConsSuffix {n d k : Nat} (hk : k < d) (a : Fin n)
    (v : Fin (d - (k + 1)) → Fin n) : Fin (d - k) → Fin n :=
  fun j =>
    if hj : j.val = 0 then a
    else v ⟨j.val - 1, by omega⟩

/-- `List.ofFn (wordConsSuffix hk a v) = a :: List.ofFn v`. -/
theorem list_ofFn_wordConsSuffix {n d k : Nat} (hk : k < d) (a : Fin n)
    (v : Fin (d - (k + 1)) → Fin n) :
    List.ofFn (wordConsSuffix hk a v) = a :: List.ofFn v := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    cases i with
    | zero =>
        simp [wordConsSuffix]
    | succ i' =>
        simp [wordConsSuffix]

/-- The row space of `nisanMat f d k` as a submodule of `(Fin (d - k) → Fin n) → F`. -/
def nisanRowSpace {F : Type*} [Field F] {n : Nat}
    (f : NCPoly F n) (d k : Nat) : Submodule F ((Fin (d - k) → Fin n) → F) :=
  Submodule.span F (Set.range (nisanMat f d k).row)

/-- The `F`-dimension of `nisanRowSpace f d k` equals `(nisanMat f d k).rank`. -/
theorem nisanRowSpace_finrank {F : Type*} [Field F] {n : Nat}
    (f : NCPoly F n) (d k : Nat) :
    Module.finrank F (nisanRowSpace f d k) = (nisanMat f d k).rank :=
  ((nisanMat f d k).rank_eq_finrank_span_row).symm

/-- `nisanRowSpace f d k` is finite-dimensional over `F`. -/
instance nisanRowSpace_finite {F : Type*} [Field F] {n : Nat}
    (f : NCPoly F n) (d k : Nat) : Module.Finite F (nisanRowSpace f d k) := by
  unfold nisanRowSpace
  exact Module.Finite.span_of_finite F (Set.finite_range _)

/-- Left-derivative suffix shift linear map sending `g : (Fin (d - k) → Fin n) → F` to
`v ↦ g (wordConsSuffix hk a v)`. -/
def shiftSuffixLinear {F : Type*} [Field F] {n d k : Nat} (hk : k < d) (a : Fin n) :
    ((Fin (d - k) → Fin n) → F) →ₗ[F] ((Fin (d - (k + 1)) → Fin n) → F) where
  toFun g v := g (wordConsSuffix hk a v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Key algebraic identity: `shiftSuffixLinear hk a` maps row `u` of `nisanMat f d k` to row
`wordSnoc u a` of `nisanMat f d (k + 1)`. -/
theorem shiftSuffixLinear_row {F : Type*} [Field F] {n d k : Nat} (hk : k < d)
    (f : NCPoly F n) (a : Fin n) (u : Fin k → Fin n) :
    shiftSuffixLinear (F := F) hk a ((nisanMat f d k).row u) =
      (nisanMat f d (k + 1)).row (wordSnoc u a) := by
  funext v
  simp only [shiftSuffixLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.row_apply, nisanMat]
  rw [list_ofFn_wordConsSuffix hk a v, list_ofFn_wordSnoc u a]
  simp [List.append_assoc]

/-- `shiftSuffixLinear hk a` maps `nisanRowSpace f d k` into `nisanRowSpace f d (k + 1)`. -/
theorem shiftSuffixLinear_maps_rowSpace {F : Type*} [Field F] {n d k : Nat} (hk : k < d)
    (f : NCPoly F n) (a : Fin n) {g : (Fin (d - k) → Fin n) → F}
    (hg : g ∈ nisanRowSpace f d k) :
    shiftSuffixLinear (F := F) hk a g ∈ nisanRowSpace f d (k + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨u, rfl⟩
    rw [shiftSuffixLinear_row hk f a u]
    exact Submodule.subset_span ⟨wordSnoc u a, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- Restricted transition linear map `nisanRowSpace f d k →ₗ[F] nisanRowSpace f d (k + 1)`. -/
def nisanRowShift {F : Type*} [Field F] {n d k : Nat} (hk : k < d)
    (f : NCPoly F n) (a : Fin n) :
    nisanRowSpace f d k →ₗ[F] nisanRowSpace f d (k + 1) where
  toFun x := ⟨shiftSuffixLinear (F := F) hk a x.1, shiftSuffixLinear_maps_rowSpace hk f a x.2⟩
  map_add' x y := Subtype.ext (map_add (shiftSuffixLinear (F := F) hk a) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (shiftSuffixLinear (F := F) hk a) c x.1)

/-- Chosen `F`-basis of `nisanRowSpace f d k` indexed by `Fin (nisanMat f d k).rank`. -/
noncomputable def nisanRowBasis {F : Type*} [Field F] {n : Nat}
    (f : NCPoly F n) (d k : Nat) :
    Module.Basis (Fin (nisanMat f d k).rank) F (nisanRowSpace f d k) :=
  Module.finBasisOfFinrankEq F (nisanRowSpace f d k) (nisanRowSpace_finrank f d k)

/-- The unique empty prefix word `Fin 0 → Fin n`. -/
def emptyWord {n : Nat} : Fin 0 → Fin n := Fin.elim0

/-- The unique empty suffix word `Fin (d - d) → Fin n`. -/
def emptySuffix {n d : Nat} : Fin (d - d) → Fin n :=
  fun j => Fin.elim0 (Fin.cast (Nat.sub_self d) j)

/-- **Constructive Rank-Minimal Layered `NCABP` (`nisanMinABP`):**
Synthesizes a layered `NCABP F n d` for `f : NCPoly F n` whose layer-`k` width is
`(nisanMat f d k.val).rank`, with edges given by the basis coordinates of `nisanRowShift`. -/
noncomputable def nisanMinABP (F : Type*) [Field F] {n : Nat}
    (f : NCPoly F n) (d : Nat) : NCABP F n d where
  width k := (nisanMat f d k.val).rank
  init :=
    (nisanRowBasis f d 0).repr
      ⟨(nisanMat f d 0).row emptyWord, Submodule.subset_span ⟨emptyWord, rfl⟩⟩
  final := fun q => (nisanRowBasis f d d q : (Fin (d - d) → Fin n) → F) emptySuffix
  edge k hk a :=
    Matrix.of fun p q =>
      ((nisanRowBasis f d (k + 1)).repr
        (nisanRowShift hk f a (nisanRowBasis f d k p))) q

/-- Layer-`k` width of `nisanMinABP F f d` equals `(nisanMat f d k.val).rank`. -/
@[simp] theorem nisanMinABP_width_eq_rank (F : Type*) [Field F] {n : Nat}
    (f : NCPoly F n) (d : Nat) (k : Fin (d + 1)) :
    (nisanMinABP F f d).width k = (nisanMat f d k.val).rank := rfl

/-- Total size of `nisanMinABP F f d` equals `∑ k, (nisanMat f d k.val).rank`. -/
theorem nisanMinABP_totalSize_eq_sum_ranks (F : Type*) [Field F] {n : Nat}
    (f : NCPoly F n) (d : Nat) :
    (nisanMinABP F f d).totalSize = ∑ k : Fin (d + 1), (nisanMat f d k.val).rank := rfl

/-- Key invariant: for every `k ≤ d` and every prefix `u : Fin k → Fin n`, the linear
combination of `nisanRowBasis f d k` weighted by `(nisanMinABP F f d).prefixVec k hk u`
reconstructs row `u` of `nisanMat f d k` identically. -/
theorem nisanMinABP_prefixVec_reconstruct {F : Type*} [Field F] {n d : Nat}
    (f : NCPoly F n) : ∀ (k : Nat) (hk : k ≤ d) (u : Fin k → Fin n),
    ∑ q : Fin (nisanMat f d k).rank,
      (nisanMinABP F f d).prefixVec k hk u q •
        (nisanRowBasis f d k q : (Fin (d - k) → Fin n) → F) =
      (nisanMat f d k).row u
  | 0, _, u => by
      have hu : u = emptyWord := by funext i; exact Fin.elim0 i
      subst hu
      have hpre : (nisanMinABP F f d).prefixVec 0 (Nat.zero_le d) emptyWord =
          (nisanMinABP F f d).init := by
        simp [NCABP.prefixVec, NCABP.evalPrefix]
        exact Matrix.vecMul_one _
      rw [hpre]
      have hsum := (nisanRowBasis f d 0).sum_repr
        ⟨(nisanMat f d 0).row emptyWord, Submodule.subset_span ⟨emptyWord, rfl⟩⟩
      have hsum' := congrArg Subtype.val hsum
      simp only [Submodule.coe_sum, SetLike.val_smul] at hsum'
      exact hsum'
  | k + 1, hk, u => by
      let u' : Fin k → Fin n := fun j => u j.castSucc
      let a : Fin n := u ⟨k, Nat.lt_succ_self k⟩
      have hu : wordSnoc u' a = u := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [wordSnoc, a]; rfl
        · intro i; simp [wordSnoc, u']
      have ih := nisanMinABP_prefixVec_reconstruct f k (Nat.le_of_succ_le hk) u'
      have hstep :
          ∀ q : Fin (nisanMat f d (k + 1)).rank,
            (nisanMinABP F f d).prefixVec (k + 1) hk u q =
              ∑ p : Fin (nisanMat f d k).rank,
                (nisanMinABP F f d).prefixVec k (Nat.le_of_succ_le hk) u' p *
                  ((nisanRowBasis f d (k + 1)).repr
                    (nisanRowShift hk f a (nisanRowBasis f d k p))) q := by
        intro q
        unfold NCABP.prefixVec
        rw [NCABP.evalPrefix, ← Matrix.vecMul_vecMul]
        rfl
      calc
        ∑ q : Fin (nisanMat f d (k + 1)).rank,
            (nisanMinABP F f d).prefixVec (k + 1) hk u q •
              (nisanRowBasis f d (k + 1) q : (Fin (d - (k + 1)) → Fin n) → F)
          = ∑ q : Fin (nisanMat f d (k + 1)).rank,
              (∑ p : Fin (nisanMat f d k).rank,
                (nisanMinABP F f d).prefixVec k (Nat.le_of_succ_le hk) u' p *
                  ((nisanRowBasis f d (k + 1)).repr
                    (nisanRowShift hk f a (nisanRowBasis f d k p))) q) •
                (nisanRowBasis f d (k + 1) q : (Fin (d - (k + 1)) → Fin n) → F) := by
            congr 1; funext q; rw [hstep q]
        _ = ∑ q : Fin (nisanMat f d (k + 1)).rank,
              ∑ p : Fin (nisanMat f d k).rank,
                (nisanMinABP F f d).prefixVec k (Nat.le_of_succ_le hk) u' p •
                  (((nisanRowBasis f d (k + 1)).repr
                    (nisanRowShift hk f a (nisanRowBasis f d k p))) q •
                    (nisanRowBasis f d (k + 1) q : (Fin (d - (k + 1)) → Fin n) → F)) := by
            congr 1; funext q
            rw [Finset.sum_smul]
            congr 1; funext p
            rw [mul_smul]
        _ = ∑ p : Fin (nisanMat f d k).rank,
              (nisanMinABP F f d).prefixVec k (Nat.le_of_succ_le hk) u' p •
                ∑ q : Fin (nisanMat f d (k + 1)).rank,
                  ((nisanRowBasis f d (k + 1)).repr
                    (nisanRowShift hk f a (nisanRowBasis f d k p))) q •
                    (nisanRowBasis f d (k + 1) q : (Fin (d - (k + 1)) → Fin n) → F) := by
            rw [Finset.sum_comm]
            congr 1; funext p
            rw [Finset.smul_sum]
        _ = ∑ p : Fin (nisanMat f d k).rank,
              (nisanMinABP F f d).prefixVec k (Nat.le_of_succ_le hk) u' p •
                shiftSuffixLinear (F := F) hk a
                  (nisanRowBasis f d k p : (Fin (d - k) → Fin n) → F) := by
            congr 1; funext p
            congr 1
            have hbasis := congrArg Subtype.val
              ((nisanRowBasis f d (k + 1)).sum_repr
                (nisanRowShift hk f a (nisanRowBasis f d k p)))
            simpa only [Submodule.coe_sum, SetLike.val_smul, nisanRowShift, LinearMap.coe_mk,
              AddHom.coe_mk] using hbasis
        _ = shiftSuffixLinear (F := F) hk a
              (∑ p : Fin (nisanMat f d k).rank,
                (nisanMinABP F f d).prefixVec k (Nat.le_of_succ_le hk) u' p •
                  (nisanRowBasis f d k p : (Fin (d - k) → Fin n) → F)) := by
            simp only [map_sum, map_smul]
        _ = shiftSuffixLinear (F := F) hk a ((nisanMat f d k).row u') := by
            rw [ih]
        _ = (nisanMat f d (k + 1)).row (wordSnoc u' a) :=
            shiftSuffixLinear_row hk f a u'
        _ = (nisanMat f d (k + 1)).row u := by
            rw [hu]

/-- `nisanMinABP F f d` computes `f` whenever `f` is homogeneous of degree `d`. -/
theorem nisanMinABP_evalPoly {F : Type*} [Field F] {n d : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) :
    (nisanMinABP F f d).evalPoly = f := by
  apply eq_of_isHomog_of_ncCoeff_ofFn (nisanMinABP F f d).evalPoly_isHomog hf
  intro w
  rw [NCABP.ncCoeff_evalPoly_ofFn]
  have hrec := congrFun (nisanMinABP_prefixVec_reconstruct f d (le_refl d) w) emptySuffix
  have hLHS :
      (∑ q : Fin (nisanMat f d d).rank,
        (nisanMinABP F f d).prefixVec d (le_refl d) w q •
          (nisanRowBasis f d d q : (Fin (d - d) → Fin n) → F)) emptySuffix =
      (nisanMinABP F f d).evalWordCoeff w := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NCABP.evalWordCoeff,
      Matrix.dotProduct_mulVec]
    rfl
  rw [hLHS] at hrec
  have hRHS : (nisanMat f d d).row w emptySuffix = ncCoeff (List.ofFn w) f := by
    simp only [Matrix.row_apply, nisanMat]
    have hemp : List.ofFn (emptySuffix (n := n) (d := d)) = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp
    rw [hemp, List.append_nil]
  rw [hrec, hRHS]

/-- **Nisan's Constructive Exact-Width Converse (`nisan91_abp_min_width_exists`):**
For every field `F` and every homogeneous degree-`d` polynomial `f : NCPoly F n`, there exists
a layered `NCABP F n d` computing `f` whose layer-`k` width equals `(nisanMat f d k.val).rank`
for every `k : Fin (d + 1)`. -/
theorem nisan91_abp_min_width_exists {F : Type*} [Field F] {n d : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) :
    ∃ B : NCABP F n d,
      B.evalPoly = f ∧
      (∀ k : Fin (d + 1), B.width k = (nisanMat f d k.val).rank) ∧
      B.totalSize = ∑ k : Fin (d + 1), (nisanMat f d k.val).rank :=
  ⟨nisanMinABP F f d, nisanMinABP_evalPoly hf, nisanMinABP_width_eq_rank F f d,
    nisanMinABP_totalSize_eq_sum_ranks F f d⟩

/-- For any nonzero homogeneous degree-`d` polynomial `f`, `(nisanMat f d 0).rank = 1`. -/
theorem nisanMat_rank_zero_eq_one_of_ne_zero {F : Type*} [Field F] {n d : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) (h0 : f ≠ 0) :
    (nisanMat f d 0).rank = 1 := by
  have hle : (nisanMat f d 0).rank ≤ 1 := by
    calc
      (nisanMat f d 0).rank ≤ Fintype.card (Fin 0 → Fin n) :=
        Matrix.rank_le_card_height (nisanMat f d 0)
      _ = 1 := by simp
  have hne : nisanMat f d 0 ≠ 0 := by
    intro hz
    apply h0
    apply eq_of_isHomog_of_ncCoeff_ofFn hf (isHomogNCPoly_zero d)
    intro w
    have hval := congrFun (congrFun hz emptyWord) (fun j => w (Fin.cast (Nat.sub_zero d) j))
    simp only [nisanMat, Matrix.zero_apply] at hval
    have hlist : List.ofFn (emptyWord (n := n)) ++
        List.ofFn (fun j : Fin (d - 0) => w (Fin.cast (Nat.sub_zero d) j)) = List.ofFn w := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    rw [hlist] at hval
    simpa using hval
  have hpos : 0 < (nisanMat f d 0).rank := by
    by_contra hle0
    have hr0 : (nisanMat f d 0).rank = 0 := by omega
    rw [Matrix.rank_eq_finrank_span_row] at hr0
    have hbot : nisanRowSpace f d 0 = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    apply hne
    ext u v
    have hmem : (nisanMat f d 0).row u ∈ (⊥ : Submodule F _) := by
      rw [← hbot]; exact Submodule.subset_span ⟨u, rfl⟩
    rw [Submodule.mem_bot] at hmem
    exact congrFun hmem v
  omega

/-- For any nonzero homogeneous degree-`d` polynomial `f`, `(nisanMat f d d).rank = 1`. -/
theorem nisanMat_rank_deg_eq_one_of_ne_zero {F : Type*} [Field F] {n d : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) (h0 : f ≠ 0) :
    (nisanMat f d d).rank = 1 := by
  have hle : (nisanMat f d d).rank ≤ 1 := by
    calc
      (nisanMat f d d).rank ≤ Fintype.card (Fin (d - d) → Fin n) :=
        Matrix.rank_le_card_width (nisanMat f d d)
      _ = 1 := by simp
  have hne : nisanMat f d d ≠ 0 := by
    intro hz
    apply h0
    apply eq_of_isHomog_of_ncCoeff_ofFn hf (isHomogNCPoly_zero d)
    intro w
    have hval := congrFun (congrFun hz w) emptySuffix
    simp only [nisanMat, Matrix.zero_apply] at hval
    have hemp : List.ofFn (emptySuffix (n := n) (d := d)) = [] := by
      apply List.eq_nil_of_length_eq_zero; simp
    rw [hemp, List.append_nil] at hval
    simpa using hval
  have hpos : 0 < (nisanMat f d d).rank := by
    by_contra hle0
    have hr0 : (nisanMat f d d).rank = 0 := by omega
    rw [Matrix.rank_eq_finrank_span_row] at hr0
    have hbot : nisanRowSpace f d d = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    apply hne
    ext u v
    have hmem : (nisanMat f d d).row u ∈ (⊥ : Submodule F _) := by
      rw [← hbot]; exact Submodule.subset_span ⟨u, rfl⟩
    rw [Submodule.mem_bot] at hmem
    exact congrFun hmem v
  omega

/-- **Optimal Single-Source / Single-Sink Converse (`nisan91_abp_min_singleSourceSink_exists`):**
For every field `F`, degree `1 ≤ d`, and nonzero homogeneous degree-`d` polynomial `f`, there
exists an optimal `NCABP F n d` computing `f` with exact layer widths
`B.width k = (nisanMat f d k.val).rank`, single source `B.width 0 = 1` (`init = 1`), and
single sink `B.width d = 1` (`final = 1`). -/
theorem nisan91_abp_min_singleSourceSink_exists {F : Type*} [Field F] {n d : Nat}
    (hd : 1 ≤ d) {f : NCPoly F n} (hf : IsHomogNCPoly d f) (h0 : f ≠ 0) :
    ∃ B : NCABP F n d,
      B.evalPoly = f ∧
      (∀ k : Fin (d + 1), B.width k = (nisanMat f d k.val).rank) ∧
      B.width ⟨0, Nat.zero_lt_succ d⟩ = 1 ∧
      B.width ⟨d, Nat.lt_succ_self d⟩ = 1 ∧
      (∀ q, B.init q = 1) ∧
      (∀ q, B.final q = 1) := by
  let B := (nisanMinABP F f d).compressEndpoints hd
  refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [NCABP.compressEndpoints_evalPoly, nisanMinABP_evalPoly hf]
  · intro k
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hk0
      rw [hk, NCABP.compressEndpoints_width_zero hd]
      exact (nisanMat_rank_zero_eq_one_of_ne_zero hf h0).symm
    · by_cases hkd : k.val = d
      · have hk : k = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hkd
        rw [hk, NCABP.compressEndpoints_width_last hd]
        exact (nisanMat_rank_deg_eq_one_of_ne_zero hf h0).symm
      · have hgt : 0 < k.val := by omega
        have hlt : k.val < d := by have := k.isLt; omega
        rw [NCABP.compressEndpoints_width_internal hd _ k hgt hlt]
        rfl
  · exact NCABP.compressEndpoints_width_zero hd _
  · exact NCABP.compressEndpoints_width_last hd _
  · exact NCABP.compressEndpoints_init hd _
  · exact NCABP.compressEndpoints_final hd _

/-! ## Section 3: Exact Minimum Size `minNCABPSize` & Formula Lower-Bound Bridge -/

/-- Minimum total vertex count of a layered `NCABP F n d` computing `f : NCPoly F n`. -/
noncomputable def minNCABPSize (F : Type*) [Semiring F] {n : Nat}
    (d : Nat) (f : NCPoly F n) : Nat :=
  sInf { s : Nat | ∃ B : NCABP F n d, B.evalPoly = f ∧ B.totalSize = s }

/-- **Nisan's Exact Minimum Size Identity (`minNCABPSize_eq_sum_ranks`):**
Over every field `F` and every homogeneous degree-`d` polynomial `f : NCPoly F n`,
`minNCABPSize F d f = ∑ k : Fin (d + 1), (nisanMat f d k.val).rank`. -/
theorem minNCABPSize_eq_sum_ranks (F : Type*) [Field F] {n d : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) :
    minNCABPSize F d f = ∑ k : Fin (d + 1), (nisanMat f d k.val).rank := by
  unfold minNCABPSize
  let S : Set Nat := { s : Nat | ∃ B : NCABP F n d, B.evalPoly = f ∧ B.totalSize = s }
  have hmem : (∑ k : Fin (d + 1), (nisanMat f d k.val).rank) ∈ S :=
    ⟨nisanMinABP F f d, nisanMinABP_evalPoly hf, nisanMinABP_totalSize_eq_sum_ranks F f d⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · exact le_csInf ⟨_, hmem⟩ fun s ⟨B, hB, hs⟩ => hs ▸ nisan91_abp_size_ge_sum_ranks B hB

/-- **Non-Commutative Formula Size Rank Bound (`nisan91_formula_size_ge_sum_ranks`):**
Over every field `F`, any non-commutative algebraic formula `φ : NCFormula F n` computing a
homogeneous degree-`d` polynomial `f` satisfies
`∑ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ (d + 1) * φ.size`. -/
theorem nisan91_formula_size_ge_sum_ranks {F : Type*} [Field F] {n d : Nat}
    (φ : NCFormula F n) {f : NCPoly F n} (hφ : φ.eval = f) (hf : IsHomogNCPoly d f) :
    ∑ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ (d + 1) * φ.size := by
  obtain ⟨B, hBeval, hBsize⟩ := ncFormula_to_ncABP_of_isHomog φ hφ hf
  exact (nisan91_abp_size_ge_sum_ranks B hBeval).trans hBsize

/-- **Nisan's Exact Rank Characterization Theorem (STOC 1991, Theorem 1):**
Unites the layerwise rank lower bound, exact constructive converse, exact minimum ABP size
formula, and non-commutative formula size bound over every field `F`. -/
theorem nisan91_exact_rank_characterization (F : Type*) [Field F] {n d : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) :
    (∀ B : NCABP F n d, B.evalPoly = f →
      (∀ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ B.width k) ∧
      ∑ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ B.totalSize) ∧
    (∃ B : NCABP F n d, B.evalPoly = f ∧
      (∀ k : Fin (d + 1), B.width k = (nisanMat f d k.val).rank) ∧
      B.totalSize = ∑ k : Fin (d + 1), (nisanMat f d k.val).rank) ∧
    minNCABPSize F d f = ∑ k : Fin (d + 1), (nisanMat f d k.val).rank ∧
    (∀ φ : NCFormula F n, φ.eval = f →
      ∑ k : Fin (d + 1), (nisanMat f d k.val).rank ≤ (d + 1) * φ.size) :=
  ⟨fun B hB => ⟨nisan91_abp_width_ge_rank B hB, nisan91_abp_size_ge_sum_ranks B hB⟩,
   nisan91_abp_min_width_exists hf,
   minNCABPSize_eq_sum_ranks F hf,
   fun φ hφ => nisan91_formula_size_ge_sum_ranks φ hφ hf⟩

end PNP.Nisan91ExactRankCharCore
