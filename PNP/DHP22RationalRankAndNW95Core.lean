/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DHP22DetCommAndAUY83Core
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Rat.Defs

/-!
# Rational Matrix Rank, Mehlhorn–Schmidt, and the Nisan–Wigderson Rank-Halving Protocol

This module formalizes Boolean communication matrices over `ℚ`, the Mehlhorn–Schmidt rank lower
bound, full-rank square submatrix extraction, exact `ℚ` block rank-nullity, and the
Nisan–Wigderson (*Combinatorica* 1995) rank-halving deterministic protocol construction:

1. **Boolean Matrix Rank over `ℚ` (`boolMatrixQ`, `matRankQ`, `subMatRankQ`):**
   - Represents `f : X → Y → Bool` as a `{0, 1}` matrix over `ℚ` with exact rank `matRankQ f` and
     subrectangle rank `subMatRankQ f A B`.
   - Proves monotonicity, transpose symmetry, rank-`0` characterization, and a `2`-bit
     deterministic protocol for any Boolean function of rank at most `1`.
2. **Mehlhorn–Schmidt Lower Bound (`mehlhorn_schmidt_clog2_rank_le_ccCost`):**
   - Proves `Nat.clog 2 (matRankQ f) ≤ P.ccCost` for every deterministic protocol `P` computing `f`.
3. **Full-Rank Square Submatrices & Row/Column Deduplication (`exists_fullRank_square_submatrix`):**
   - Extracts an `r × r` subrectangle `R × C` of full rank `r = matRankQ f`, yielding row and
     column deduplication of size at most `2 ^ r`.
4. **Block Rank-Nullity & Nisan–Wigderson 1995 (`nisan_wigderson_protocol_of_rect_density`):**
   - Proves `subMatRankQ f (A \ S) T + subMatRankQ f S (B \ T) ≤ subMatRankQ f A B + c` (`c = 0` on
     `false`-monochromatic `S × T`, `c = 1` on `true`-monochromatic `S × T`).
   - Compiles any `2 ^ (-m)` monochromatic-rectangle density witness (`RectDensity f m`) into a
     deterministic protocol of depth at most `2 * L * (m + Nat.clog 2 (2 * matRankQ f + 2)) + 2`,
     where `L = Nat.clog 2 (matRankQ f)`.

## References

- Kurt Mehlhorn and Erik M. Schmidt (1982), *Las Vegas is better than determinism in VLSI and
  distributed computing*, STOC '82, pp. 330–337.
- Noam Nisan and Avi Wigderson (1995), *On rank vs. communication complexity*, Combinatorica
  **15**(4):557–565.
-/

set_option autoImplicit false

namespace PNP.DHP22RationalRankAndNW95Core

open Matrix Module Submodule
open PNP.DHP22DetCommAndAUY83Core

/-! ## Section 1: Rational Boolean Matrices & Submatrix Rank -/

/-- `{0, 1}` matrix representation of a Boolean function `f : X → Y → Bool` over `ℚ`. -/
def boolMatrixQ {X Y : Type} (f : X → Y → Bool) : Matrix X Y ℚ :=
  Matrix.of fun x y => if f x y then 1 else 0

/-- Exact rank over `ℚ` of the Boolean communication matrix `boolMatrixQ f`. -/
noncomputable def matRankQ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) : Nat :=
  (boolMatrixQ f).rank

/-- Exact rank over `ℚ` of the submatrix of `boolMatrixQ f` restricted to `A × B`. -/
noncomputable def subMatRankQ {X Y : Type} (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    Nat :=
  ((boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)).rank

/-- Submatrix rank is monotone under subset inclusion on rows and columns. -/
theorem subMatRankQ_mono {X Y : Type} (f : X → Y → Bool)
    {A A' : Finset X} {B B' : Finset Y} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    subMatRankQ f A' B' ≤ subMatRankQ f A B :=
  Matrix.rank_submatrix_le ((boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y))
    (fun x : A' => (⟨x.1, hA x.2⟩ : A)) (fun y : B' => (⟨y.1, hB y.2⟩ : B))

/-- Restricting to `Finset.univ × Finset.univ` recovers the global rank `matRankQ f`. -/
@[simp]
theorem subMatRankQ_univ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    subMatRankQ f Finset.univ Finset.univ = matRankQ f :=
  Matrix.rank_submatrix (boolMatrixQ f)
    ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
    ⟨Subtype.val, fun y => ⟨y, Finset.mem_univ y⟩, fun _ => rfl, fun _ => rfl⟩

/-- Submatrix rank is bounded by the row count `A.card`. -/
theorem subMatRankQ_le_card_rows {X Y : Type} (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    subMatRankQ f A B ≤ A.card := by
  simpa [subMatRankQ, Fintype.card_coe] using Matrix.rank_le_card_height
    ((boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y))

/-- Submatrix rank is bounded by the column count `B.card`. -/
theorem subMatRankQ_le_card_cols {X Y : Type} (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    subMatRankQ f A B ≤ B.card := by
  simpa [subMatRankQ, Fintype.card_coe] using Matrix.rank_le_card_width
    ((boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y))

/-- Transposing `f` preserves submatrix rank. -/
theorem subMatRankQ_transpose {X Y : Type} (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    subMatRankQ f A B = subMatRankQ (fun y x => f x y) B A := by
  have heq : (((boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y))ᵀ) =
      ((boolMatrixQ fun y x => f x y).submatrix (Subtype.val : B → Y)
        (Subtype.val : A → X)) := by ext y x; rfl
  unfold subMatRankQ; rw [← Matrix.rank_transpose, heq]

/-- A subrectangle on which `f` is identically `false` has rank `0`. -/
theorem subMatRankQ_eq_zero_of_all_false {X Y : Type} (f : X → Y → Bool)
    (A : Finset X) (B : Finset Y) (h : ∀ x ∈ A, ∀ y ∈ B, f x y = false) :
    subMatRankQ f A B = 0 := by
  have hzero : ((boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)) = 0 := by
    ext x y; simp [boolMatrixQ, h x.1 x.2 y.1 y.2]
  unfold subMatRankQ; rw [hzero, Matrix.rank_zero]

/-- Any monochromatic subrectangle has rank at most `1`. -/
theorem subMatRankQ_le_one_of_mono {X Y : Type} (f : X → Y → Bool)
    (A : Finset X) (B : Finset Y) (c : Bool) (h : ∀ x ∈ A, ∀ y ∈ B, f x y = c) :
    subMatRankQ f A B ≤ 1 := by
  cases c with
  | false => rw [subMatRankQ_eq_zero_of_all_false f A B h]; exact Nat.zero_le 1
  | true =>
      have hone : ((boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)) =
          Matrix.vecMulVec (fun _ : A => (1 : ℚ)) (fun _ : B => (1 : ℚ)) := by
        ext x y; simp [boolMatrixQ, h x.1 x.2 y.1 y.2, Matrix.vecMulVec_apply]
      unfold subMatRankQ; rw [hone]; exact Matrix.rank_vecMulVec_le _ _

/-- A subrectangle has rank `0` if and only if every entry in it is `false`. -/
theorem subMatRankQ_eq_zero_iff {X Y : Type} (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    subMatRankQ f A B = 0 ↔ ∀ x ∈ A, ∀ y ∈ B, f x y = false := by
  constructor
  · intro hr x hx y hy; by_contra hne
    have htrue : f x y = true := Bool.eq_true_of_not_eq_false hne
    let M := (boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
    have hunit : M.submatrix (fun _ : Unit => (⟨x, hx⟩ : A)) (fun _ : Unit => (⟨y, hy⟩ : B)) =
        (1 : Matrix Unit Unit ℚ) := by ext _ _; simp [M, boolMatrixQ, htrue]
    have hle : 1 ≤ subMatRankQ f A B := by
      calc 1 = Fintype.card Unit := rfl
        _ = (1 : Matrix Unit Unit ℚ).rank := Matrix.rank_one.symm
        _ = (M.submatrix (fun _ : Unit => (⟨x, hx⟩ : A))
              (fun _ : Unit => (⟨y, hy⟩ : B))).rank := by rw [hunit]
        _ ≤ M.rank := Matrix.rank_submatrix_le _ _ _
    omega
  · exact subMatRankQ_eq_zero_of_all_false f A B

/-- Any subrectangle of rank `0` or `1` is computed on `A × B` by a `2`-bit deterministic
protocol. -/
theorem exists_detProtocol_of_subMatRankQ_le_one {X Y : Type} (f : X → Y → Bool)
    (A : Finset X) (B : Finset Y) (hr : subMatRankQ f A B ≤ 1) :
    ∃ P : DetCommProtocol X Y Bool,
      (∀ x ∈ A, ∀ y ∈ B, P.eval x y = f x y) ∧ P.ccCost ≤ 2 := by
  by_cases hz : subMatRankQ f A B = 0
  · exact ⟨.leaf false, fun x hx y hy => ((subMatRankQ_eq_zero_iff f A B).mp hz x hx y hy).symm,
      Nat.zero_le 2⟩
  · have hpos : ¬ (∀ x ∈ A, ∀ y ∈ B, f x y = false) := fun h =>
      hz ((subMatRankQ_eq_zero_iff f A B).mpr h)
    push Not at hpos
    obtain ⟨x₀, hx₀, y₀, hy₀, htrue_ne⟩ := hpos
    have htrue : f x₀ y₀ = true := Bool.eq_true_of_not_eq_false htrue_ne
    have hrank1 : subMatRankQ f A B = 1 := by omega
    let M := (boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
    have hfin1 : finrank ℚ (span ℚ (Set.range M.row)) = 1 := by
      rw [← Matrix.rank_eq_finrank_span_row]; exact hrank1
    have hrow_ne : M.row ⟨x₀, hx₀⟩ ≠ 0 := fun hzero => by
      have h0 := congrFun hzero ⟨y₀, hy₀⟩; simp [M, boolMatrixQ, htrue] at h0
    have hspan_eq : span ℚ ({M.row ⟨x₀, hx₀⟩} : Set (B → ℚ)) = span ℚ (Set.range M.row) :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨_, rfl⟩)))
        (by rw [finrank_span_singleton hrow_ne, hfin1])
    let P : DetCommProtocol X Y Bool :=
      .alice (fun x => f x y₀) fun ba =>
        if ba then .bob (fun y => f x₀ y) fun bb => .leaf bb else .leaf false
    refine ⟨P, ?_, ?_⟩
    · intro x hx y hy
      have hmem : M.row ⟨x, hx⟩ ∈ span ℚ ({M.row ⟨x₀, hx₀⟩} : Set (B → ℚ)) := by
        rw [hspan_eq]; exact Submodule.subset_span ⟨_, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hcval : c = if f x y₀ then (1 : ℚ) else 0 := by
        simpa [M, boolMatrixQ, htrue] using congrFun hc ⟨y₀, hy₀⟩
      have hprod : (if f x y then (1 : ℚ) else 0) =
          (if f x y₀ then (1 : ℚ) else 0) * (if f x₀ y then (1 : ℚ) else 0) := by
        have hc0 : c * (if f x₀ y then (1 : ℚ) else 0) = (if f x y then (1 : ℚ) else 0) := by
          simpa [M, boolMatrixQ] using congrFun hc ⟨y, hy⟩
        rw [← hc0, hcval]
      dsimp only [P]
      cases hx0 : f x y₀ <;> cases hy0 : f x₀ y <;> cases hxy : f x y <;>
        simp [hx0, hy0, hxy, DetCommProtocol.eval] at hprod ⊢
    · dsimp only [P, DetCommProtocol.ccCost]
      simp only [Bool.false_eq_true, ↓reduceIte, DetCommProtocol.ccCost]; decide

/-- Any global Boolean function `f` with `matRankQ f ≤ 1` has a `2`-bit deterministic protocol. -/
theorem rank_le_one_det_protocol {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hr : matRankQ f ≤ 1) :
    ∃ P : DetCommProtocol X Y Bool, P.ComputesFn f ∧ P.ccCost ≤ 2 := by
  obtain ⟨P, hP, hc⟩ := exists_detProtocol_of_subMatRankQ_le_one f Finset.univ Finset.univ
    (by rw [subMatRankQ_univ]; exact hr)
  exact ⟨P, fun x y => hP x (Finset.mem_univ x) y (Finset.mem_univ y), hc⟩

/-! ## Section 2: Mehlhorn–Schmidt Rank Lower Bound -/

/-- Row-union subadditivity for `subMatRankQ`. -/
theorem subMatRankQ_union_rows_le {X Y : Type} [DecidableEq X] (f : X → Y → Bool)
    (A₀ A₁ : Finset X) (B : Finset Y) :
    subMatRankQ f (A₀ ∪ A₁) B ≤ subMatRankQ f A₀ B + subMatRankQ f A₁ B := by
  let M := (boolMatrixQ f).submatrix (Subtype.val : ↥(A₀ ∪ A₁) → X) (Subtype.val : B → Y)
  let M₀ := (boolMatrixQ f).submatrix (Subtype.val : A₀ → X) (Subtype.val : B → Y)
  let M₁ := (boolMatrixQ f).submatrix (Subtype.val : A₁ → X) (Subtype.val : B → Y)
  have hle : span ℚ (Set.range M.row) ≤
      span ℚ (Set.range M₀.row) ⊔ span ℚ (Set.range M₁.row) := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨⟨x, hx⟩, rfl⟩
    rcases Finset.mem_union.mp hx with hx0 | hx1
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨x, hx0⟩, by ext y; rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨x, hx1⟩, by ext y; rfl⟩)
  unfold subMatRankQ
  rw [Matrix.rank_eq_finrank_span_row M, Matrix.rank_eq_finrank_span_row M₀,
    Matrix.rank_eq_finrank_span_row M₁]
  exact Nat.le_trans (Submodule.finrank_mono hle)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Column-union subadditivity for `subMatRankQ`. -/
theorem subMatRankQ_union_cols_le {X Y : Type} [DecidableEq Y] (f : X → Y → Bool)
    (A : Finset X) (B₀ B₁ : Finset Y) :
    subMatRankQ f A (B₀ ∪ B₁) ≤ subMatRankQ f A B₀ + subMatRankQ f A B₁ := by
  rw [subMatRankQ_transpose f A (B₀ ∪ B₁), subMatRankQ_transpose f A B₀,
    subMatRankQ_transpose f A B₁]
  exact subMatRankQ_union_rows_le (fun y x => f x y) B₀ B₁ A

private theorem add_le_two_pow_succ_max {r r₀ r₁ c₀ c₁ : Nat}
    (hs : r ≤ r₀ + r₁) (h0 : r₀ ≤ 2 ^ c₀) (h1 : r₁ ≤ 2 ^ c₁) :
    r ≤ 2 ^ (1 + max c₀ c₁) := by
  have hF2 : 2 ^ c₀ ≤ 2 ^ max c₀ c₁ := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have hT2 : 2 ^ c₁ ≤ 2 ^ max c₀ c₁ := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_two]; omega

/-- Any deterministic protocol computing `f` on `A × B` bounds `subMatRankQ f A B ≤ 2 ^ P.ccCost`.
-/
theorem subMatRankQ_le_two_pow_ccCost {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} :
    ∀ (P : DetCommProtocol X Y Bool) (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, P.eval x y = f x y) →
      subMatRankQ f A B ≤ 2 ^ P.ccCost
  | .leaf out, A, B, h => by
      simpa [DetCommProtocol.ccCost] using
        subMatRankQ_le_one_of_mono f A B out (fun x hx y hy => (h x hx y hy).symm)
  | .alice send next, A, B, h => by
      let A₀ := A.filter fun x => !send x; let A₁ := A.filter fun x => send x
      have hunion : A = A₀ ∪ A₁ := by
        ext x; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]; cases send x <;> simp
      refine add_le_two_pow_succ_max (by nth_rw 1 [hunion]; exact subMatRankQ_union_rows_le f A₀ A₁ B)
        (subMatRankQ_le_two_pow_ccCost (next false) A₀ B fun x hx y hy => by
          have hx' := Finset.mem_filter.mp hx; have hs : send x = false := by cases hsx : send x <;> simp_all
          simpa [DetCommProtocol.eval, hs] using h x hx'.1 y hy)
        (subMatRankQ_le_two_pow_ccCost (next true) A₁ B fun x hx y hy => by
          have hx' := Finset.mem_filter.mp hx; simpa [DetCommProtocol.eval, hx'.2] using h x hx'.1 y hy)
  | .bob send next, A, B, h => by
      let B₀ := B.filter fun y => !send y; let B₁ := B.filter fun y => send y
      have hunion : B = B₀ ∪ B₁ := by
        ext y; simp only [B₀, B₁, Finset.mem_union, Finset.mem_filter]; cases send y <;> simp
      refine add_le_two_pow_succ_max (by nth_rw 1 [hunion]; exact subMatRankQ_union_cols_le f A B₀ B₁)
        (subMatRankQ_le_two_pow_ccCost (next false) A B₀ fun x hx y hy => by
          have hy' := Finset.mem_filter.mp hy; have hs : send y = false := by cases hsy : send y <;> simp_all
          simpa [DetCommProtocol.eval, hs] using h x hx y hy'.1)
        (subMatRankQ_le_two_pow_ccCost (next true) A B₁ fun x hx y hy => by
          have hy' := Finset.mem_filter.mp hy; simpa [DetCommProtocol.eval, hy'.2] using h x hx y hy'.1)

/-- **Mehlhorn–Schmidt Rank Lower Bound:** Any deterministic communication protocol `P` computing
`f` satisfies `Nat.clog 2 (matRankQ f) ≤ P.ccCost`. -/
theorem mehlhorn_schmidt_clog2_rank_le_ccCost {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool}
    (P : DetCommProtocol X Y Bool) (hP : P.ComputesFn f) :
    Nat.clog 2 (matRankQ f) ≤ P.ccCost := by
  apply Nat.clog_le_of_le_pow
  rw [← subMatRankQ_univ f]
  exact subMatRankQ_le_two_pow_ccCost P Finset.univ Finset.univ (fun x _ y _ => hP x y)

/-! ## Section 3: Full-Rank Square Submatrices & Row/Column Deduplication -/

/-- Extract a subset `R` of rows of `M` whose size equals `M.rank` and whose rows are linearly
independent. -/
theorem exists_row_subset_fullRank {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℚ) :
    ∃ R : Finset m, R.card = M.rank ∧
      LinearIndependent ℚ (M.submatrix (Subtype.val : R → m) id).row := by
  classical
  obtain ⟨b, hb_sub, hb_span, hli⟩ := exists_linearIndependent ℚ (Set.range M.row)
  have hb_fin : b.Finite := hli.setFinite; let _ : Fintype b := hb_fin.fintype
  choose idx hidx using (fun v : b => hb_sub v.2 : ∀ v : b, ∃ i : m, M.row i = v.1)
  have hinj : Function.Injective idx := fun v₁ v₂ heq =>
    Subtype.ext (by rw [← hidx v₁, ← hidx v₂, heq])
  let R : Finset m := Finset.univ.image idx
  have hcard_rank : Fintype.card b = M.rank := by
    have hsp : span ℚ (Set.range (Subtype.val : b → n → ℚ)) = span ℚ b := by simp
    rw [Matrix.rank_eq_finrank_span_row, ← hb_span, ← hsp]; exact (finrank_span_eq_card hli).symm
  have hliR : LinearIndependent ℚ (M.submatrix (Subtype.val : R → m) id).row := by
    have hinv : ∀ r : R, ∃ v : b, idx v = r.1 := fun ⟨_, hr⟩ =>
      let ⟨v, _, hv⟩ := Finset.mem_image.mp hr; ⟨v, hv⟩
    choose toB htoB using hinv
    have htoB_inj : Function.Injective toB := fun r₁ r₂ heq =>
      Subtype.ext (by rw [← htoB r₁, ← htoB r₂, heq])
    have hcomp : (M.submatrix (Subtype.val : R → m) id).row = (Subtype.val ∘ toB) := by
      ext r y; change M.row r.1 y = (toB r).1 y; rw [← htoB r, hidx (toB r)]
    rw [hcomp]; exact hli.comp toB htoB_inj
  exact ⟨R, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard_rank], hliR⟩

/-- Extract a full-rank `r × r` submatrix `R × C` of `boolMatrixQ f` inside `A × B`, where
`r = subMatRankQ f A B`. -/
theorem exists_submatrix_fullRank_square {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    ∃ (R : Finset X) (C : Finset Y), R ⊆ A ∧ C ⊆ B ∧
      R.card = subMatRankQ f A B ∧ C.card = subMatRankQ f A B ∧
      subMatRankQ f R C = subMatRankQ f A B := by
  let M := (boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
  obtain ⟨R₀, hR₀_card, hR₀_li⟩ := exists_row_subset_fullRank M
  let M₁ := M.submatrix (Subtype.val : R₀ → A) id
  have hM₁_rank : M₁.rank = subMatRankQ f A B := by
    rw [hR₀_li.rank_matrix, Fintype.card_coe, hR₀_card]; rfl
  obtain ⟨C₀, hC₀_card, hC₀_li⟩ := exists_row_subset_fullRank M₁ᵀ
  have hC₀_rank : ((M₁ᵀ).submatrix (Subtype.val : C₀ → B) id).rank = subMatRankQ f A B := by
    rw [hC₀_li.rank_matrix, Fintype.card_coe, hC₀_card, Matrix.rank_transpose, hM₁_rank]
  let R : Finset X := R₀.image Subtype.val; let C : Finset Y := C₀.image Subtype.val
  have hRsub : R ⊆ A := fun _ hx => let ⟨a, _, h⟩ := Finset.mem_image.mp hx; h ▸ a.2
  have hCsub : C ⊆ B := fun _ hy => let ⟨b, _, h⟩ := Finset.mem_image.mp hy; h ▸ b.2
  let eR : R₀ ≃ R := ⟨fun a => ⟨a.1, Finset.mem_image_of_mem _ a.2⟩,
    fun x => ⟨⟨x.1, hRsub x.2⟩, let ⟨a, ha, h⟩ := Finset.mem_image.mp x.2
      (Subtype.ext h : a = ⟨x.1, hRsub x.2⟩) ▸ ha⟩, fun _ => rfl, fun _ => rfl⟩
  let eC : C₀ ≃ C := ⟨fun b => ⟨b.1, Finset.mem_image_of_mem _ b.2⟩,
    fun y => ⟨⟨y.1, hCsub y.2⟩, let ⟨b, hb, h⟩ := Finset.mem_image.mp y.2
      (Subtype.ext h : b = ⟨y.1, hCsub y.2⟩) ▸ hb⟩, fun _ => rfl, fun _ => rfl⟩
  have hrank_eq : subMatRankQ f R C = subMatRankQ f A B := by
    have heq : ((M₁ᵀ).submatrix (Subtype.val : C₀ → B) id)ᵀ =
        ((boolMatrixQ f).submatrix (Subtype.val : R → X) (Subtype.val : C → Y)).submatrix eR eC := by
      ext r c; rfl
    rw [← hC₀_rank, ← Matrix.rank_transpose, heq, Matrix.rank_submatrix]; rfl
  exact ⟨R, C, hRsub, hCsub,
    by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hR₀_card,
    by rw [Finset.card_image_of_injective _ Subtype.val_injective, hC₀_card,
        Matrix.rank_transpose, hM₁_rank], hrank_eq⟩

/-- **Full-Rank Square Submatrix:** Any Boolean function `f` of rank `r = matRankQ f` contains an
`r × r` subrectangle `R × C` with `R.card = r`, `C.card = r`, and `subMatRankQ f R C = r`. -/
theorem exists_fullRank_square_submatrix {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) :
    ∃ (R : Finset X) (C : Finset Y),
      R.card = matRankQ f ∧ C.card = matRankQ f ∧ subMatRankQ f R C = matRankQ f := by
  obtain ⟨R, C, _, _, hRc, hCc, hrank⟩ :=
    exists_submatrix_fullRank_square f Finset.univ Finset.univ
  rw [subMatRankQ_univ] at hRc hCc hrank
  exact ⟨R, C, hRc, hCc, hrank⟩

/-- Deduplicate rows of `A × B` down to at most `2 ^ subMatRankQ f A B` representatives while
preserving `f` on every column `y ∈ B`. -/
theorem exists_row_dedup_le_two_pow {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    ∃ (A' : Finset X) (rep : X → X),
      A' ⊆ A ∧ A'.card ≤ 2 ^ subMatRankQ f A B ∧
      (∀ x ∈ A, rep x ∈ A' ∧ ∀ y ∈ B, f x y = f (rep x) y) := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨R, C, hRA, hCB, _, hCc, hRC⟩ := exists_submatrix_fullRank_square f A B
    let M_AB := (boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
    let M_AC := (boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : C → Y)
    have hrk_AC : M_AC.rank = M_AB.rank := by
      have h1 := subMatRankQ_mono f hRA (Finset.Subset.refl C)
      have h2 := subMatRankQ_mono f (Finset.Subset.refl A) hCB
      change subMatRankQ f A C = subMatRankQ f A B; omega
    have hcol_span : span ℚ (Set.range M_AC.col) = span ℚ (Set.range M_AB.col) := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr fun v ⟨⟨c, hc⟩, heq⟩ => heq ▸ Submodule.subset_span ⟨⟨c, hCB hc⟩, rfl⟩)
        (by rw [← Matrix.rank_eq_finrank_span_cols M_AC, ← Matrix.rank_eq_finrank_span_cols M_AB, hrk_AC])
    let sig (x : X) : C → Bool := fun c => f x c.1
    have hsig_eq : ∀ x₁ ∈ A, ∀ x₂ ∈ A, sig x₁ = sig x₂ → ∀ y ∈ B, f x₁ y = f x₂ y := by
      intro x₁ hx₁ x₂ hx₂ hseq y hy
      have hy_mem : M_AB.col ⟨y, hy⟩ ∈ span ℚ (Set.range M_AC.col) :=
        hcol_span ▸ Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy_mem
      have hsum_eq : (∑ c : C, coeff c * M_AC ⟨x₁, hx₁⟩ c) =
          ∑ c : C, coeff c * M_AC ⟨x₂, hx₂⟩ c :=
        Finset.sum_congr rfl fun c _ => by
          have hfx : f x₁ c.1 = f x₂ c.1 := congrFun hseq c
          simp only [M_AC, Matrix.submatrix_apply, boolMatrixQ, Matrix.of_apply, hfx]
      have hhm_eq : M_AB ⟨x₁, hx₁⟩ ⟨y, hy⟩ = M_AB ⟨x₂, hx₂⟩ ⟨y, hy⟩ := by
        have hv1 : (∑ c : C, coeff c * M_AC ⟨x₁, hx₁⟩ c) = M_AB ⟨x₁, hx₁⟩ ⟨y, hy⟩ := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using
            congrFun hcoeff ⟨x₁, hx₁⟩
        have hv2 : (∑ c : C, coeff c * M_AC ⟨x₂, hx₂⟩ c) = M_AB ⟨x₂, hx₂⟩ ⟨y, hy⟩ := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using
            congrFun hcoeff ⟨x₂, hx₂⟩
        rw [← hv1, ← hv2, hsum_eq]
      simp only [M_AB, Matrix.submatrix_apply, boolMatrixQ, Matrix.of_apply] at hhm_eq
      cases hf1 : f x₁ y <;> cases hf2 : f x₂ y <;> simp_all
    let sigs : Finset (C → Bool) := A.image sig
    have hpick : ∀ s ∈ sigs, ∃ x ∈ A, sig x = s := fun s hs => Finset.mem_image.mp hs
    let pickRep (s : C → Bool) : X := if hs : s ∈ sigs then (hpick s hs).choose else hA.choose
    refine ⟨sigs.image pickRep, fun x => pickRep (sig x), ?_, ?_, ?_⟩
    · intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      simp only [pickRep, hs, ↓reduceDIte]; exact (hpick s hs).choose_spec.1
    · calc (sigs.image pickRep).card ≤ sigs.card := Finset.card_image_le
        _ ≤ Fintype.card (C → Bool) := Finset.card_le_univ sigs
        _ = 2 ^ C.card := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        _ = 2 ^ subMatRankQ f A B := by rw [hCc]
    · intro x hx; have hs := Finset.mem_image_of_mem sig hx
      refine ⟨Finset.mem_image_of_mem pickRep hs, ?_⟩
      have hrep : pickRep (sig x) = (hpick (sig x) hs).choose := by
        dsimp only [pickRep]; split_ifs with h
        · rfl
        · exact False.elim (h hs)
      change ∀ y ∈ B, f x y = f (pickRep (sig x)) y; rw [hrep]
      exact hsig_eq x hx _ (hpick (sig x) hs).choose_spec.1 (hpick (sig x) hs).choose_spec.2.symm
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA; subst hAe
    exact ⟨∅, id, Finset.Subset.refl _, by simp, fun _ hx => False.elim (by simp at hx)⟩

/-- Deduplicate columns of `A × B` down to at most `2 ^ subMatRankQ f A B` representatives while
preserving `f` on every row `x ∈ A`. -/
theorem exists_col_dedup_le_two_pow {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    ∃ (B' : Finset Y) (rep : Y → Y),
      B' ⊆ B ∧ B'.card ≤ 2 ^ subMatRankQ f A B ∧
      (∀ y ∈ B, rep y ∈ B' ∧ ∀ x ∈ A, f x y = f x (rep y)) := by
  obtain ⟨B', rep, hB', hcard, hprop⟩ := exists_row_dedup_le_two_pow (fun y x => f x y) B A
  rw [← subMatRankQ_transpose] at hcard; exact ⟨B', rep, hB', hcard, hprop⟩

/-! ## Section 4: Block Rank-Nullity Over `ℚ` -/

private theorem linearIndependent_diff_of_erase {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Type} [AddCommGroup V] [Module ℚ V] {v : ι → V} (hli : LinearIndependent ℚ v)
    (x₀ : ι) :
    LinearIndependent ℚ (fun x : {x : ι // x ≠ x₀} => v x.1 - v x₀) := by
  rw [Fintype.linearIndependent_iff]; intro c hc x
  let g : ι → ℚ := fun z => if hz : z = x₀ then - ∑ y : {x : ι // x ≠ x₀}, c y else c ⟨z, hz⟩
  have hsum_g : ∑ z : ι, g z • v z = 0 := by
    have hsplit := (Finset.add_sum_erase Finset.univ (fun z => g z • v z) (Finset.mem_univ x₀)).symm
    have hbij : ∑ z ∈ Finset.univ.erase x₀, g z • v z =
        ∑ y : {x : ι // x ≠ x₀}, c y • v y.1 :=
      Finset.sum_bij (fun z hz => ⟨z, (Finset.mem_erase.mp hz).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
        (fun y _ => ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩)
        (fun z hz => by simp [g, (Finset.mem_erase.mp hz).1])
    rw [hsplit, hbij]; simp only [g, ↓reduceDIte, neg_smul]
    have hsub : (∑ y : {x : ι // x ≠ x₀}, c y • v y.1) -
        (∑ y : {x : ι // x ≠ x₀}, c y) • v x₀ = 0 := by
      simpa [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul] using hc
    rw [← neg_smul]; simpa [sub_eq_add_neg, add_comm] using hsub
  simpa [g, x.2] using Fintype.linearIndependent_iff.mp hli g hsum_g x.1

private theorem card_sum_le_rank_of_li {ι₁ ι₂ A B : Type} [Fintype ι₁] [Fintype ι₂]
    [Fintype A] [Fintype B] (M : Matrix A B ℚ) (v : (ι₁ ⊕ ι₂) → (B → ℚ))
    (hli : LinearIndependent ℚ v) (hmem : ∀ i, v i ∈ span ℚ (Set.range M.row)) :
    Fintype.card ι₁ + Fintype.card ι₂ ≤ M.rank := by
  let v' : (ι₁ ⊕ ι₂) → span ℚ (Set.range M.row) := fun i => ⟨v i, hmem i⟩
  have hv'_li : LinearIndependent ℚ v' := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    apply Fintype.linearIndependent_iff.mp hli c _ i
    ext b; simpa [v', Finset.sum_apply] using congrFun (congrArg Subtype.val hc) b
  have hle := hv'_li.fintype_card_le_finrank
  rw [Fintype.card_sum, ← Matrix.rank_eq_finrank_span_row M] at hle; exact hle

/-- Exact `ℚ` block rank-nullity inequality for a monochromatic subrectangle `S × T ⊆ A × B`. -/
theorem subMatRankQ_block_le {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y)
    {S : Finset X} {T : Finset Y} (hS : S ⊆ A) (hT : T ⊆ B)
    (color : Bool) (hmono : ∀ x ∈ S, ∀ y ∈ T, f x y = color) :
    subMatRankQ f (A \ S) T + subMatRankQ f S (B \ T) ≤
      subMatRankQ f A B + (if color then 1 else 0) := by
  classical
  let M_P := (boolMatrixQ f).submatrix (Subtype.val : ↥(A \ S) → X) (Subtype.val : T → Y)
  let M_Q := (boolMatrixQ f).submatrix (Subtype.val : S → X) (Subtype.val : ↥(B \ T) → Y)
  let M_AB := (boolMatrixQ f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
  obtain ⟨R_P, hRP_card, hRP_li⟩ := exists_row_subset_fullRank M_P
  obtain ⟨R_Q, hRQ_card, hRQ_li⟩ := exists_row_subset_fullRank M_Q
  change R_P.card = subMatRankQ f (A \ S) T at hRP_card
  change R_Q.card = subMatRankQ f S (B \ T) at hRQ_card
  have hcP_of_vanish : ∀ {I : Type} [Fintype I] (vI : I → (B → ℚ)) (cI : I → ℚ) (cP : R_P → ℚ),
      (∀ i (y : T), vI i ⟨y.1, hT y.2⟩ = 0) →
      (∑ i : I, cI i • vI i) + (∑ x : R_P, cP x • M_AB.row ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩) = 0 →
      ∀ x : R_P, cP x = 0 := by
    intro I _ vI cI cP hvanish hsum
    refine Fintype.linearIndependent_iff.mp hRP_li cP ?_; ext y
    have hy := congrFun hsum ⟨y.1, hT y.2⟩
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
    have hzeroI : (∑ i : I, cI i * vI i ⟨y.1, hT y.2⟩) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hvanish i y, mul_zero]
    rw [hzeroI, zero_add] at hy
    have heq : (∑ x : R_P, cP x * (M_P.submatrix (Subtype.val : R_P → ↥(A \ S)) id).row x y) =
        ∑ x : R_P, cP x * M_AB.row ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩ ⟨y.1, hT y.2⟩ :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [heq, hy]; simp
  cases color with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      let v : (R_Q ⊕ R_P) → (B → ℚ) := fun
        | .inl x => M_AB.row ⟨x.1.1, hS x.1.2⟩
        | .inr x => M_AB.row ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩
      have hv_li : LinearIndependent ℚ v := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hsum : (∑ x : R_Q, c (.inl x) • v (.inl x)) +
            (∑ x : R_P, c (.inr x) • M_AB.row ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩) = 0 := by
          simpa [Fintype.sum_sum_type] using hc
        have hcP := hcP_of_vanish (fun x : R_Q => v (.inl x)) (fun x => c (.inl x))
          (fun x => c (.inr x)) (fun x y => by simp [v, M_AB, boolMatrixQ, hmono x.1.1 x.1.2 y.1 y.2]) hsum
        have hcQ : ∀ x : R_Q, c (.inl x) = 0 := by
          refine Fintype.linearIndependent_iff.mp hRQ_li (fun x => c (.inl x)) ?_; ext y
          have hy := congrFun hsum ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
          have hzeroP : (∑ x : R_P, c (.inr x) * M_AB.row ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩
              ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [hcP x, zero_mul]
          rw [hzeroP, add_zero] at hy
          have heq : (∑ x : R_Q, c (.inl x) * (M_Q.submatrix (Subtype.val : R_Q → S) id).row x y) =
              ∑ x : R_Q, c (.inl x) * v (.inl x) ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ :=
            Finset.sum_congr rfl fun _ _ => rfl
          rw [heq, hy]; simp
        rintro (x | x) <;> [exact hcQ x; exact hcP x]
      have hcard_le := card_sum_le_rank_of_li M_AB v hv_li (by
        rintro (x | x)
        · exact Submodule.subset_span ⟨⟨x.1.1, hS x.1.2⟩, rfl⟩
        · exact Submodule.subset_span ⟨⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩, rfl⟩)
      rw [Fintype.card_coe, Fintype.card_coe] at hcard_le
      change R_Q.card + R_P.card ≤ subMatRankQ f A B at hcard_le; omega
  | true =>
      simp only [↓reduceIte]
      by_cases hRQ_empty : R_Q = ∅
      · have hQ0 : subMatRankQ f S (B \ T) = 0 := by rw [← hRQ_card, hRQ_empty, Finset.card_empty]
        have hP_le : subMatRankQ f (A \ S) T ≤ subMatRankQ f A B :=
          subMatRankQ_mono f Finset.sdiff_subset hT
        omega
      · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hRQ_empty
        let R_Q' := {x : R_Q // x.1 ≠ x₀}
        let v : (R_Q' ⊕ R_P) → (B → ℚ) := fun
          | .inl x => M_AB.row ⟨x.1.1.1, hS x.1.1.2⟩ - M_AB.row ⟨x₀.1, hS x₀.2⟩
          | .inr x => M_AB.row ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩
        have hv_li : LinearIndependent ℚ v := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hsum : (∑ x : R_Q', c (.inl x) • v (.inl x)) +
              (∑ x : R_P, c (.inr x) • M_AB.row ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩) = 0 := by
            simpa [Fintype.sum_sum_type] using hc
          have hcP := hcP_of_vanish (fun x : R_Q' => v (.inl x)) (fun x => c (.inl x))
            (fun x => c (.inr x))
            (fun x y => by simp [v, M_AB, boolMatrixQ, hmono x.1.1.1 x.1.1.2 y.1 y.2,
              hmono x₀.1 x₀.2 y.1 y.2]) hsum
          have hcQ : ∀ x : R_Q', c (.inl x) = 0 := by
            let e : R_Q' ≃ {x : R_Q // x ≠ ⟨x₀, hx₀⟩} :=
              ⟨fun x => ⟨x.1, fun h => x.2 (congrArg Subtype.val h)⟩,
               fun x => ⟨x.1, fun h => x.2 (Subtype.ext h)⟩, fun _ => rfl, fun _ => rfl⟩
            refine Fintype.linearIndependent_iff.mp ((linearIndependent_diff_of_erase hRQ_li
              ⟨x₀, hx₀⟩).comp e e.injective) (fun x => c (.inl x)) ?_; ext y
            have hy := congrFun hsum ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
            simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Function.comp_apply, Pi.sub_apply] at hy ⊢
            have hzeroP : (∑ x : R_P, c (.inr x) * M_AB.row ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩
                ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) = 0 :=
              Finset.sum_eq_zero fun x _ => by rw [hcP x, zero_mul]
            rw [hzeroP, add_zero] at hy
            have heq : (∑ x : R_Q', c (.inl x) *
                ((M_Q.submatrix (Subtype.val : R_Q → S) id).row (e x).1 y -
                 (M_Q.submatrix (Subtype.val : R_Q → S) id).row ⟨x₀, hx₀⟩ y)) =
                ∑ x : R_Q', c (.inl x) * v (.inl x) ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ :=
              Finset.sum_congr rfl fun _ _ => rfl
            rw [heq, hy]; simp
          rintro (x | x) <;> [exact hcQ x; exact hcP x]
        have hcard_le := card_sum_le_rank_of_li M_AB v hv_li (by
          rintro (x | x)
          · exact (span ℚ (Set.range M_AB.row)).sub_mem
              (Submodule.subset_span ⟨⟨x.1.1.1, hS x.1.1.2⟩, rfl⟩)
              (Submodule.subset_span ⟨⟨x₀.1, hS x₀.2⟩, rfl⟩)
          · exact Submodule.subset_span ⟨⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩, rfl⟩)
        have hcard_Q' : Fintype.card R_Q' + 1 = R_Q.card := by
          let e : R_Q' ≃ ↥(R_Q.erase x₀) :=
            ⟨fun x => ⟨x.1.1, Finset.mem_erase.mpr ⟨x.2, x.1.2⟩⟩,
             fun x => ⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩, (Finset.mem_erase.mp x.2).1⟩,
             fun _ => rfl, fun _ => rfl⟩
          rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem hx₀]
          have hpos : 1 ≤ R_Q.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩; omega
        rw [Fintype.card_coe] at hcard_le
        change Fintype.card R_Q' + R_P.card ≤ subMatRankQ f A B at hcard_le; omega

/-! ## Section 5: Elementary Exponential Decay & Nisan–Wigderson 1995 Protocol -/

/-- Rectangle density property at parameter `m`: every nonempty subrectangle `A × B` contains a
nonempty monochromatic subrectangle `S × T` with `A.card * B.card ≤ 2 ^ m * (S.card * T.card)`.
-/
def RectDensity {X Y : Type} (f : X → Y → Bool) (m : Nat) : Prop :=
  ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
    ∃ R : MonoRect X Y f, R.rows ⊆ A ∧ R.cols ⊆ B ∧ R.rows.Nonempty ∧ R.cols.Nonempty ∧
      A.card * B.card ≤ 2 ^ m * (R.rows.card * R.cols.card)

private theorem binom_deg1_nat (a : Nat) :
    ∀ k : Nat, a ^ (k + 1) + (k + 1) * a ^ k ≤ (a + 1) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
      have ih := binom_deg1_nat a k
      have hadd := Nat.add_le_add (Nat.mul_le_mul_left a ih) ih
      have hmul : a * (a + 1) ^ (k + 1) + (a + 1) ^ (k + 1) = (a + 1) ^ (k + 2) := by rw [Nat.pow_succ]; ring
      have heq : a ^ (k + 2) + (k + 2) * a ^ (k + 1) + (k + 1) * a ^ k =
          a * (a ^ (k + 1) + (k + 1) * a ^ k) + (a ^ (k + 1) + (k + 1) * a ^ k) := by
        rw [show a ^ (k + 2) = a * a ^ (k + 1) from by rw [Nat.pow_succ, Nat.mul_comm]]; ring
      exact le_trans (Nat.le_add_right _ _) (heq ▸ hmul ▸ hadd)

private theorem binom_deg2_nat (a : Nat) :
    ∀ k : Nat, 2 * a ^ (k + 2) + 2 * (k + 2) * a ^ (k + 1) + (k + 2) * (k + 1) * a ^ k ≤
      2 * (a + 1) ^ (k + 2)
  | 0 => by simpa [Nat.zero_add, pow_one, pow_zero] using
      (show 2 * (a + 1) ^ 2 = 2 * a ^ 2 + 4 * a + 2 from by ring).ge
  | k + 1 => by
      have hadd := Nat.add_le_add (Nat.mul_le_mul_left a (binom_deg2_nat a k))
        (Nat.mul_le_mul_left 2 (binom_deg1_nat a (k + 1)))
      have hmul : a * (2 * (a + 1) ^ (k + 2)) + 2 * (a + 1) ^ (k + 2) = 2 * (a + 1) ^ (k + 3) := by
        rw [Nat.pow_succ]; ring
      have heq : 2 * a ^ (k + 3) + 2 * (k + 3) * a ^ (k + 2) + (k + 3) * (k + 2) * a ^ (k + 1) =
          a * (2 * a ^ (k + 2) + 2 * (k + 2) * a ^ (k + 1) + (k + 2) * (k + 1) * a ^ k) +
          2 * (a ^ (k + 2) + (k + 2) * a ^ (k + 1)) := by
        rw [show a ^ (k + 3) = a * a ^ (k + 2) from by rw [Nat.pow_succ, Nat.mul_comm]]; ring
      exact heq ▸ hmul ▸ hadd

private theorem binom_deg3_nat (a : Nat) :
    ∀ k : Nat, 6 * a ^ (k + 3) + 6 * (k + 3) * a ^ (k + 2) +
      3 * (k + 3) * (k + 2) * a ^ (k + 1) + (k + 3) * (k + 2) * (k + 1) * a ^ k ≤
      6 * (a + 1) ^ (k + 3)
  | 0 => by simpa [Nat.zero_add, pow_one, pow_zero] using
      (show 6 * (a + 1) ^ 3 = 6 * a ^ 3 + 18 * a ^ 2 + 18 * a + 6 from by ring).ge
  | k + 1 => by
      have hadd := Nat.add_le_add (Nat.mul_le_mul_left a (binom_deg3_nat a k))
        (Nat.mul_le_mul_left 3 (binom_deg2_nat a (k + 1)))
      have hmul : a * (6 * (a + 1) ^ (k + 3)) + 3 * (2 * (a + 1) ^ (k + 3)) = 6 * (a + 1) ^ (k + 4) := by
        rw [Nat.pow_succ]; ring
      have heq : 6 * a ^ (k + 4) + 6 * (k + 4) * a ^ (k + 3) +
            3 * (k + 4) * (k + 3) * a ^ (k + 2) + (k + 4) * (k + 3) * (k + 2) * a ^ (k + 1) =
          a * (6 * a ^ (k + 3) + 6 * (k + 3) * a ^ (k + 2) +
            3 * (k + 3) * (k + 2) * a ^ (k + 1) + (k + 3) * (k + 2) * (k + 1) * a ^ k) +
          3 * (2 * a ^ (k + 3) + 2 * (k + 3) * a ^ (k + 2) + (k + 3) * (k + 2) * a ^ (k + 1)) := by
        rw [show a ^ (k + 4) = a * a ^ (k + 3) from by rw [Nat.pow_succ, Nat.mul_comm]]; ring
      exact heq ▸ hmul ▸ hadd

private theorem binom_deg4_nat (a : Nat) :
    ∀ k : Nat, 24 * a ^ (k + 4) + 24 * (k + 4) * a ^ (k + 3) +
      12 * (k + 4) * (k + 3) * a ^ (k + 2) + 4 * (k + 4) * (k + 3) * (k + 2) * a ^ (k + 1) +
      (k + 4) * (k + 3) * (k + 2) * (k + 1) * a ^ k ≤ 24 * (a + 1) ^ (k + 4)
  | 0 => by simpa [Nat.zero_add, pow_one, pow_zero] using
      (show 24 * (a + 1) ^ 4 = 24 * a ^ 4 + 96 * a ^ 3 + 144 * a ^ 2 + 96 * a + 24 from by ring).ge
  | k + 1 => by
      have hadd := Nat.add_le_add (Nat.mul_le_mul_left a (binom_deg4_nat a k))
        (Nat.mul_le_mul_left 4 (binom_deg3_nat a (k + 1)))
      have hmul : a * (24 * (a + 1) ^ (k + 4)) + 4 * (6 * (a + 1) ^ (k + 4)) = 24 * (a + 1) ^ (k + 5) := by
        rw [Nat.pow_succ]; ring
      have heq : 24 * a ^ (k + 5) + 24 * (k + 5) * a ^ (k + 4) + 12 * (k + 5) * (k + 4) * a ^ (k + 3) +
            4 * (k + 5) * (k + 4) * (k + 3) * a ^ (k + 2) +
            (k + 5) * (k + 4) * (k + 3) * (k + 2) * a ^ (k + 1) =
          a * (24 * a ^ (k + 4) + 24 * (k + 4) * a ^ (k + 3) + 12 * (k + 4) * (k + 3) * a ^ (k + 2) +
            4 * (k + 4) * (k + 3) * (k + 2) * a ^ (k + 1) +
            (k + 4) * (k + 3) * (k + 2) * (k + 1) * a ^ k) +
          4 * (6 * a ^ (k + 4) + 6 * (k + 4) * a ^ (k + 3) + 3 * (k + 4) * (k + 3) * a ^ (k + 2) +
            (k + 4) * (k + 3) * (k + 2) * a ^ (k + 1)) := by
        rw [show a ^ (k + 5) = a * a ^ (k + 4) from by rw [Nat.pow_succ, Nat.mul_comm]]; ring
      exact heq ▸ hmul ▸ hadd

private theorem four_mul_pow_two_mul_lt {M : Nat} (hM : 2 ≤ M) :
    4 * (M - 1) ^ (2 * M) < M ^ (2 * M) := by
  let a := M - 1; have ha : 1 ≤ a := by omega
  have hpoly : 8 * a ^ (2 * a + 2) < 2 * a ^ (2 * a + 2) + 2 * (2 * a + 2) * a ^ (2 * a + 1) +
      (2 * a + 2) * (2 * a + 1) * a ^ (2 * a) := by
    rw [show a ^ (2 * a + 2) = a ^ 2 * a ^ (2 * a) from by rw [Nat.pow_succ, Nat.pow_succ]; ring,
      show a ^ (2 * a + 1) = a * a ^ (2 * a) from by rw [Nat.pow_succ]; ring]
    have hcoeff : 8 * a ^ 2 < 2 * a ^ 2 + 2 * (2 * a + 2) * a + (2 * a + 2) * (2 * a + 1) := by
      let b := a - 1; have hab : a = b + 1 := by omega
      rw [hab, show 2 * (b + 1) ^ 2 + 2 * (2 * (b + 1) + 2) * (b + 1) +
        (2 * (b + 1) + 2) * (2 * (b + 1) + 1) = 8 * (b + 1) ^ 2 + (2 * b ^ 2 + 14 * b + 14) from by
          ring]
      omega
    have hm := Nat.mul_lt_mul_of_pos_right hcoeff (Nat.pow_pos ha (n := 2 * a))
    have hl : 8 * (a ^ 2 * a ^ (2 * a)) = 8 * a ^ 2 * a ^ (2 * a) := by ring
    have hr : 2 * (a ^ 2 * a ^ (2 * a)) + 2 * (2 * a + 2) * (a * a ^ (2 * a)) +
        (2 * a + 2) * (2 * a + 1) * a ^ (2 * a) =
        (2 * a ^ 2 + 2 * (2 * a + 2) * a + (2 * a + 2) * (2 * a + 1)) * a ^ (2 * a) := by ring
    omega
  have hlt : 4 * a ^ (2 * a + 2) < (a + 1) ^ (2 * a + 2) := by
    have := lt_of_lt_of_le hpoly (binom_deg2_nat a (2 * a)); omega
  rw [show M - 1 = a from rfl, show 2 * M = 2 * a + 2 from by omega, show M = a + 1 from by omega]
  exact hlt

private theorem sixteen_mul_pow_three_mul_lt {M : Nat} (hM : 2 ≤ M) :
    16 * (M - 1) ^ (3 * M) < M ^ (3 * M) := by
  let a := M - 1; have ha : 1 ≤ a := by omega
  have hM_eq : M = a + 1 := by omega
  let k := 3 * a - 1; have heq_pow : 3 * M = k + 4 := by omega
  have hpoly : 384 * a ^ (k + 4) < 24 * a ^ (k + 4) + 24 * (k + 4) * a ^ (k + 3) +
      12 * (k + 4) * (k + 3) * a ^ (k + 2) + 4 * (k + 4) * (k + 3) * (k + 2) * a ^ (k + 1) +
      (k + 4) * (k + 3) * (k + 2) * (k + 1) * a ^ k := by
    have hp1 : a ^ (k + 1) = a * a ^ k := by rw [Nat.pow_succ]; ring
    have hp2 : a ^ (k + 2) = a ^ 2 * a ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
    have hp3 : a ^ (k + 3) = a ^ 3 * a ^ k := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring
    have hp4 : a ^ (k + 4) = a ^ 4 * a ^ k := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring
    rw [hp4, hp3, hp2, hp1]
    have hcoeff : 384 * a ^ 4 < 24 * a ^ 4 + 24 * (k + 4) * a ^ 3 +
        12 * (k + 4) * (k + 3) * a ^ 2 + 4 * (k + 4) * (k + 3) * (k + 2) * a +
        (k + 4) * (k + 3) * (k + 2) * (k + 1) := by
      let b := a - 1; have hab : a = b + 1 := by omega
      rw [show k + 4 = 3 * a + 3 from by omega, show k + 3 = 3 * a + 2 from by omega,
        show k + 2 = 3 * a + 1 from by omega, show k + 1 = 3 * a from by omega, hab]
      have hexp : 24 * (b + 1) ^ 4 + 24 * (3 * (b + 1) + 3) * (b + 1) ^ 3 +
          12 * (3 * (b + 1) + 3) * (3 * (b + 1) + 2) * (b + 1) ^ 2 +
          4 * (3 * (b + 1) + 3) * (3 * (b + 1) + 2) * (3 * (b + 1) + 1) * (b + 1) +
          (3 * (b + 1) + 3) * (3 * (b + 1) + 2) * (3 * (b + 1) + 1) * (3 * (b + 1)) =
          384 * (b + 1) ^ 4 + (9 * b ^ 4 + 666 * b ^ 3 + 2247 * b ^ 2 + 2574 * b + 984) := by ring
      rw [hexp]; omega
    have hm := Nat.mul_lt_mul_of_pos_right hcoeff (Nat.pow_pos ha (n := k))
    have hl : 384 * (a ^ 4 * a ^ k) = 384 * a ^ 4 * a ^ k := by ring
    have hr : 24 * (a ^ 4 * a ^ k) + 24 * (k + 4) * (a ^ 3 * a ^ k) +
        12 * (k + 4) * (k + 3) * (a ^ 2 * a ^ k) + 4 * (k + 4) * (k + 3) * (k + 2) * (a * a ^ k) +
        (k + 4) * (k + 3) * (k + 2) * (k + 1) * a ^ k =
        (24 * a ^ 4 + 24 * (k + 4) * a ^ 3 + 12 * (k + 4) * (k + 3) * a ^ 2 +
          4 * (k + 4) * (k + 3) * (k + 2) * a + (k + 4) * (k + 3) * (k + 2) * (k + 1)) * a ^ k := by
      ring
    omega
  have hlt : 16 * a ^ (k + 4) < (a + 1) ^ (k + 4) := by
    have := lt_of_lt_of_le hpoly (binom_deg4_nat a k); omega
  rw [show M - 1 = a from rfl, heq_pow, hM_eq]; exact hlt

private theorem pow_shrink_lt_of_pos_m {m r : Nat} (hm : 1 ≤ m) (hr : 2 ≤ r) :
    2 ^ (2 * r) * (2 ^ m - 1) ^ (2 ^ m * ((3 * r + 1) / 2)) <
      (2 ^ m) ^ (2 ^ m * ((3 * r + 1) / 2)) := by
  let M := 2 ^ m
  have hM : 2 ≤ M := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm)
  have h16 := sixteen_mul_pow_three_mul_lt hM; have h4 := four_mul_pow_two_mul_lt hM
  have hpow_16 : ∀ a : Nat, 2 ^ (4 * a) * (M - 1) ^ (3 * M * a) ≤ M ^ (3 * M * a) := by
    intro a; induction a with
    | zero => simp
    | succ a ih =>
        rw [Nat.mul_add 4, Nat.pow_add, Nat.mul_add (3 * M), Nat.pow_add, Nat.pow_add]
        have hm1 := Nat.mul_le_mul (Nat.le_of_lt h16) ih
        have h1 : 2 ^ (4 * a) * 2 ^ 4 * ((M - 1) ^ (3 * M * a) * (M - 1) ^ (3 * M)) =
            16 * (M - 1) ^ (3 * M) * (2 ^ (4 * a) * (M - 1) ^ (3 * M * a)) := by ring
        have h2 : M ^ (3 * M * a) * M ^ (3 * M) = M ^ (3 * M) * M ^ (3 * M * a) := by ring
        simpa [Nat.mul_one] using h1.symm ▸ h2.symm ▸ hm1
  rcases Nat.even_or_odd r with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have hma : M * (3 * a) = 3 * M + 3 * M * (a - 1) := by
      have : 3 * a = 3 + 3 * (a - 1) := by omega
      rw [this]; ring
    rw [show (3 * (a + a) + 1) / 2 = 3 * a from by omega, show 2 * (a + a) = 4 * a from by omega,
      show 4 * a = 4 + 4 * (a - 1) from by omega, hma, Nat.pow_add, Nat.pow_add, Nat.pow_add]
    have hlt1 := lt_of_le_of_lt (Nat.mul_le_mul_left (16 * (M - 1) ^ (3 * M)) (hpow_16 (a - 1)))
      (Nat.mul_lt_mul_of_pos_right h16 (Nat.pow_pos (by omega)))
    have heq : 2 ^ 4 * 2 ^ (4 * (a - 1)) * ((M - 1) ^ (3 * M) * (M - 1) ^ (3 * M * (a - 1))) =
        16 * (M - 1) ^ (3 * M) * (2 ^ (4 * (a - 1)) * (M - 1) ^ (3 * M * (a - 1))) := by ring
    exact heq ▸ hlt1
  · rw [show (3 * (2 * a + 1) + 1) / 2 = 3 * a + 2 from by omega,
      show 2 * (2 * a + 1) = 4 * a + 2 from by omega, Nat.pow_add,
      show M * (3 * a + 2) = 2 * M + 3 * M * a from by ring, Nat.pow_add, Nat.pow_add]
    have hlt1 := lt_of_le_of_lt (Nat.mul_le_mul_left (4 * (M - 1) ^ (2 * M)) (hpow_16 a))
      (Nat.mul_lt_mul_of_pos_right h4 (Nat.pow_pos (by omega)))
    have heq : 2 ^ (4 * a) * 2 ^ 2 * ((M - 1) ^ (2 * M) * (M - 1) ^ (3 * M * a)) =
        4 * (M - 1) ^ (2 * M) * (2 ^ (4 * a) * (M - 1) ^ (3 * M * a)) := by ring
    exact heq ▸ hlt1

private structure NWStripStep (X Y : Type) [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (rBound : Nat) where
  isAlice : Bool
  A_cur : Finset X
  B_cur : Finset Y
  S : Finset X
  T : Finset Y
  color : Bool
  hSA : S ⊆ A_cur
  hTB : T ⊆ B_cur
  hmono : ∀ x ∈ S, ∀ y ∈ T, f x y = color
  hrank : (if isAlice then subMatRankQ f S (B_cur \ T)
           else subMatRankQ f (A_cur \ S) T) ≤ (rBound + 1) / 2

private theorem nwStrip_sdiff_mul_le {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {m : Nat} {A S : Finset X} {B T : Finset Y} (hS : S ⊆ A) (hT : T ⊆ B) (hAne : A.Nonempty)
    (hdens : A.card * B.card ≤ 2 ^ m * (S.card * T.card)) :
    2 ^ m * (A.card * (B \ T).card) ≤ (2 ^ m - 1) * (A.card * B.card) := by
  have hm1 : A.card * B.card ≤ A.card * (2 ^ m * T.card) := by
    have := Nat.mul_le_mul_left (2 ^ m) (Nat.mul_le_mul_right T.card (Finset.card_le_card hS))
    nlinarith
  have hB_le : B.card ≤ 2 ^ m * T.card := Nat.le_of_mul_le_mul_left hm1 (Finset.card_pos.mpr hAne)
  have hBdiff : 2 ^ m * (B \ T).card ≤ (2 ^ m - 1) * B.card := by
    have h1 : 2 ^ m * (B \ T).card + 2 ^ m * T.card = 2 ^ m * B.card := by
      rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hT]
    have h2 : (2 ^ m - 1) * B.card + B.card = 2 ^ m * B.card := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel Nat.one_le_two_pow]
    omega
  nlinarith

private theorem nwStrip_rec_mul_le {m k a0 b0 a1 b1 ae be : Nat}
    (hrec : (2 ^ m) ^ k * (ae * be) ≤ (2 ^ m - 1) ^ k * (a1 * b1))
    (hstep : 2 ^ m * (a1 * b1) ≤ (2 ^ m - 1) * (a0 * b0)) :
    (2 ^ m) ^ (k + 1) * (ae * be) ≤ (2 ^ m - 1) ^ (k + 1) * (a0 * b0) := by
  have h1 := Nat.mul_le_mul_left (2 ^ m) hrec
  have h2 := Nat.mul_le_mul_left ((2 ^ m - 1) ^ k) hstep
  rw [Nat.pow_succ, Nat.pow_succ]; linarith

private noncomputable def runNWStrip {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (m : Nat) (hm : RectDensity f m) (rCur : Nat) (hr2 : 2 ≤ rCur) :
    ∀ (stepsLeft : Nat) (A : Finset X) (B : Finset Y),
      subMatRankQ f A B ≤ rCur →
      { res : List (NWStripStep X Y f rCur) × Finset X × Finset Y //
        (2 ^ m) ^ stepsLeft * (res.2.1.card * res.2.2.card) ≤
          (2 ^ m - 1) ^ stepsLeft * (A.card * B.card) ∧
        res.1.length ≤ stepsLeft ∧
        (∀ x ∈ A, x ∈ res.2.1 ∨
          ∃ j : Fin res.1.length, res.1[j].isAlice = true ∧ x ∈ res.1[j].S) ∧
        (∀ y ∈ B, y ∈ res.2.2 ∨
          ∃ j : Fin res.1.length, res.1[j].isAlice = false ∧ y ∈ res.1[j].T) ∧
        (∀ x ∈ A, ∀ y ∈ B,
          (x ∈ res.2.1 ∧ y ∈ res.2.2) ∨
          ∃ j : Fin res.1.length,
            let st := res.1[j]
            (∀ j' : Fin res.1.length, j'.val < j.val →
              let st' := res.1[j']
              if st'.isAlice then x ∉ st'.S else y ∉ st'.T) ∧
            x ∈ st.A_cur ∧ y ∈ st.B_cur ∧
            (if st.isAlice then x ∈ st.S else y ∈ st.T)) }
  | 0, A, B, _ =>
      ⟨([], A, B), by simp, by simp, fun _ hx => Or.inl hx, fun _ hy => Or.inl hy,
        fun _ hx _ hy => Or.inl ⟨hx, hy⟩⟩
  | k + 1, A, B, hrAB =>
      if hne : A.Nonempty ∧ B.Nonempty then
        let rect := Classical.choose (hm A B hne.1 hne.2)
        have hspec := Classical.choose_spec (hm A B hne.1 hne.2)
        have hSsub := hspec.1; have hTsub := hspec.2.1
        have hdens := hspec.2.2.2.2
        have hblk := subMatRankQ_block_le f A B hSsub hTsub rect.color rect.isMono
        let rkP := subMatRankQ f (A \ rect.rows) rect.cols
        let rkQ := subMatRankQ f rect.rows (B \ rect.cols)
        if hp : rkP ≤ (rCur + 1) / 2 then
          let st : NWStripStep X Y f rCur :=
            ⟨false, A, B, rect.rows, rect.cols, rect.color, hSsub, hTsub, rect.isMono, hp⟩
          have hrNext := Nat.le_trans (subMatRankQ_mono f (Finset.Subset.refl A) Finset.sdiff_subset) hrAB
          let recRes := runNWStrip f m hm rCur hr2 k A (B \ rect.cols) hrNext
          ⟨(st :: recRes.1.1, recRes.1.2),
            nwStrip_rec_mul_le recRes.2.1 (nwStrip_sdiff_mul_le hSsub hTsub hne.1 hdens),
            by simpa using Nat.succ_le_succ recRes.2.2.1,
            fun x hx => match recRes.2.2.2.1 x hx with
              | .inl h => Or.inl h
              | .inr ⟨j, hA, hS⟩ => Or.inr ⟨⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩, hA, hS⟩,
            fun y hy => if hyT : y ∈ rect.cols then Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, hyT⟩ else
              match recRes.2.2.2.2.1 y (Finset.mem_sdiff.mpr ⟨hy, hyT⟩) with
              | .inl h => Or.inl h
              | .inr ⟨j, hB, hT⟩ => Or.inr ⟨⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩, hB, hT⟩,
            fun x hx y hy => by
              by_cases hyT : y ∈ rect.cols
              · exact Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, fun _ h => False.elim (Nat.not_lt_zero _ h),
                  hx, hy, hyT⟩
              · rcases recRes.2.2.2.2.2 x hx y (Finset.mem_sdiff.mpr ⟨hy, hyT⟩) with
                    h | ⟨j, hjprev, hjA, hjB, hjmem⟩
                · exact Or.inl h
                · refine Or.inr ⟨⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩, ?_, hjA, hjB, hjmem⟩
                  intro j' hj'; cases j' using Fin.cases with
                  | zero => simpa [st] using hyT
                  | succ j'' => exact hjprev j'' (Nat.succ_lt_succ_iff.mp (by simpa using hj'))⟩
        else
          have hq : rkQ ≤ (rCur + 1) / 2 := by
            have hif : (if rect.color then 1 else 0) ≤ 1 := by cases rect.color <;> decide
            have hsum : rkP + rkQ ≤ rCur + 1 := le_trans hblk (Nat.add_le_add hrAB hif)
            omega
          let st : NWStripStep X Y f rCur :=
            ⟨true, A, B, rect.rows, rect.cols, rect.color, hSsub, hTsub, rect.isMono, hq⟩
          have hrNext := Nat.le_trans (subMatRankQ_mono f Finset.sdiff_subset (Finset.Subset.refl B)) hrAB
          let recRes := runNWStrip f m hm rCur hr2 k (A \ rect.rows) B hrNext
          ⟨(st :: recRes.1.1, recRes.1.2),
            nwStrip_rec_mul_le recRes.2.1 (by
              have hdens' : B.card * A.card ≤ 2 ^ m * (rect.cols.card * rect.rows.card) := by
                rw [Nat.mul_comm B.card, Nat.mul_comm rect.cols.card]; exact hdens
              rw [Nat.mul_comm ((A \ rect.rows).card) B.card, Nat.mul_comm A.card B.card]
              exact nwStrip_sdiff_mul_le hTsub hSsub hne.2 hdens'),
            by simpa using Nat.succ_le_succ recRes.2.2.1,
            fun x hx => if hxS : x ∈ rect.rows then Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, hxS⟩ else
              match recRes.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨hx, hxS⟩) with
              | .inl h => Or.inl h
              | .inr ⟨j, hA, hS⟩ => Or.inr ⟨⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩, hA, hS⟩,
            fun y hy => match recRes.2.2.2.2.1 y hy with
              | .inl h => Or.inl h
              | .inr ⟨j, hB, hT⟩ => Or.inr ⟨⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩, hB, hT⟩,
            fun x hx y hy => by
              by_cases hxS : x ∈ rect.rows
              · exact Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, fun _ h => False.elim (Nat.not_lt_zero _ h),
                  hx, hy, hxS⟩
              · rcases recRes.2.2.2.2.2 x (Finset.mem_sdiff.mpr ⟨hx, hxS⟩) y hy with
                    h | ⟨j, hjprev, hjA, hjB, hjmem⟩
                · exact Or.inl h
                · refine Or.inr ⟨⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩, ?_, hjA, hjB, hjmem⟩
                  intro j' hj'; cases j' using Fin.cases with
                  | zero => simpa [st] using hxS
                  | succ j'' => exact hjprev j'' (Nat.succ_lt_succ_iff.mp (by simpa using hj'))⟩
      else
        ⟨([], A, B), by
          have hz : A.card * B.card = 0 := by
            rcases not_and_or.mp hne with hA | hB
            · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp
            · rw [Finset.not_nonempty_iff_eq_empty.mp hB]; simp
          simp [hz], by simp, fun _ hx => Or.inl hx, fun _ hy => Or.inl hy,
          fun _ hx _ hy => False.elim (hne ⟨⟨_, hx⟩, ⟨_, hy⟩⟩)⟩

private def findFirstIdx {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | a :: as => if p a then 0 else findFirstIdx p as + 1

private theorem findFirstIdx_le {α : Type} (p : α → Bool) :
    ∀ L : List α, findFirstIdx p L ≤ L.length
  | [] => Nat.le_refl 0
  | a :: as => by
      dsimp only [findFirstIdx, List.length]; by_cases h : p a = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact Nat.succ_le_succ (findFirstIdx_le p as)

private theorem findFirstIdx_true_of_lt {α : Type} (p : α → Bool) :
    ∀ (L : List α) (h : findFirstIdx p L < L.length), p (L[findFirstIdx p L]'h) = true
  | [], h => by simp at h
  | a :: as, h => by
      dsimp only [findFirstIdx] at h ⊢; by_cases hpa : p a = true
      · simp only [hpa, ↓reduceIte]; exact hpa
      · have hsub : findFirstIdx p as < as.length := by
          simp only [hpa, Bool.false_eq_true, ↓reduceIte, List.length] at h; omega
        simpa [hpa] using findFirstIdx_true_of_lt p as hsub

private theorem findFirstIdx_le_of_true {α : Type} (p : α → Bool) :
    ∀ (L : List α) {j : Nat} (hj : j < L.length), p L[j] = true → findFirstIdx p L ≤ j
  | [], _, hj, _ => by simp at hj
  | a :: _, 0, _, hp => by simp [findFirstIdx, show p a = true from hp]
  | a :: as, j + 1, hjL, hp => by
      dsimp only [findFirstIdx]; by_cases hpa : p a = true
      · simp [hpa]
      · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
        exact Nat.succ_le_succ (findFirstIdx_le_of_true p as (by simpa using hjL) (by simpa using hp))

private theorem findFirstIdx_eq_of_min {α : Type} (p : α → Bool) (L : List α) (j : Fin L.length)
    (hp : p L[j] = true) (hmin : ∀ j' (hj' : j' < j.val), p (L[j']'(lt_trans hj' j.isLt)) = false) :
    findFirstIdx p L = j.val := by
  have hle : findFirstIdx p L ≤ j.val :=
    findFirstIdx_le_of_true p L j.isLt (by simpa [Fin.getElem_fin] using hp)
  by_contra hne
  have hlt : findFirstIdx p L < j.val := Nat.lt_of_le_of_ne hle hne
  have ht := findFirstIdx_true_of_lt p L (lt_trans hlt j.isLt)
  have hf := hmin (findFirstIdx p L) hlt
  rw [ht] at hf; exact absurd hf (by decide)

private theorem lt_findFirstIdx_of_le_false {α : Type} (p : α → Bool) (L : List α)
    (j : Fin L.length)
    (hfalse : ∀ j' (hj' : j' ≤ j.val), p (L[j']'(Nat.lt_of_le_of_lt hj' j.isLt)) = false) :
    j.val < findFirstIdx p L := by
  by_contra hle
  have hle' : findFirstIdx p L ≤ j.val := Nat.le_of_not_lt hle
  have ht := findFirstIdx_true_of_lt p L (Nat.lt_of_le_of_lt hle' j.isLt)
  have hf := hfalse (findFirstIdx p L) hle'
  rw [ht] at hf; exact absurd hf (by decide)

private theorem findFirstIdx_lt_of_exists {α : Type} (p : α → Bool) (L : List α)
    (h : ∃ j : Fin L.length, p L[j] = true) : findFirstIdx p L < L.length :=
  let ⟨j, hj⟩ := h; lt_of_le_of_lt (findFirstIdx_le_of_true p L j.isLt hj) j.isLt

private def firstStepAlice {X Y : Type} [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool}
    {rBound : Nat} (steps : List (NWStripStep X Y f rBound)) (x : X) : Nat :=
  findFirstIdx (fun st => st.isAlice && decide (x ∈ st.S)) steps

private def firstStepBob {X Y : Type} [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool}
    {rBound : Nat} (steps : List (NWStripStep X Y f rBound)) (y : Y) : Nat :=
  findFirstIdx (fun st => !st.isAlice && decide (y ∈ st.T)) steps

private noncomputable def nwStepCont {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} {rCur : Nat} (steps : List (NWStripStep X Y f rCur))
    (recCall : ∀ (S : Finset X) (T : Finset Y), subMatRankQ f S T ≤ (rCur + 1) / 2 →
      DetCommProtocol X Y Bool)
    (jA jB : Nat) : DetCommProtocol X Y Bool :=
  if _hjAB : jA < jB then
    if hlt : jA < steps.length then
      if hal : steps[jA].isAlice then
        .bob (fun y => decide (y ∈ steps[jA].T)) fun inT =>
          if inT then .leaf steps[jA].color
          else recCall steps[jA].S (steps[jA].B_cur \ steps[jA].T) (by simpa [hal] using steps[jA].hrank)
      else .leaf false
    else .leaf false
  else
    if hlt : jB < steps.length then
      if hal : !steps[jB].isAlice then
        .alice (fun x => decide (x ∈ steps[jB].S)) fun inS =>
          if inS then .leaf steps[jB].color
          else recCall (steps[jB].A_cur \ steps[jB].S) steps[jB].T (by
            have hf : steps[jB].isAlice = false := by simpa using hal
            simpa [hf] using steps[jB].hrank)
      else .leaf false
    else .leaf false

private noncomputable def nwRoundProto {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} {rCur : Nat} (steps : List (NWStripStep X Y f rCur))
    (isAempty : Bool) (t : Nat) (repX : X → X) (repY : Y → Y)
    (recCall : ∀ (S : Finset X) (T : Finset Y), subMatRankQ f S T ≤ (rCur + 1) / 2 →
      DetCommProtocol X Y Bool) : DetCommProtocol X Y Bool :=
  let cont := nwStepCont steps recCall
  let inner :=
    if isAempty then
      DetCommProtocol.aliceSendNat (Nat.clog 2 t) (firstStepAlice steps) fun jA =>
        DetCommProtocol.bobSendNat (Nat.clog 2 (t + 1)) (firstStepBob steps) fun jB => cont jA jB
    else
      DetCommProtocol.bobSendNat (Nat.clog 2 t) (firstStepBob steps) fun jB =>
        DetCommProtocol.aliceSendNat (Nat.clog 2 (t + 1)) (firstStepAlice steps) fun jA => cont jA jB
  inner.mapInputs repX repY

private theorem nwRoundProto_ccCost_le {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} {rCur : Nat} (steps : List (NWStripStep X Y f rCur))
    (isAempty : Bool) (t : Nat) (repX : X → X) (repY : Y → Y)
    (recCall : ∀ (S : Finset X) (T : Finset Y), subMatRankQ f S T ≤ (rCur + 1) / 2 →
      DetCommProtocol X Y Bool)
    (B recBound : Nat) (ht : Nat.clog 2 (t + 1) ≤ B)
    (hrec : ∀ S T h, (recCall S T h).ccCost ≤ recBound) :
    (nwRoundProto steps isAempty t repX repY recCall).ccCost ≤ 2 * B + 1 + recBound := by
  have ht0 : Nat.clog 2 t ≤ B := le_trans (Nat.clog_mono_right 2 (Nat.le_succ t)) ht
  have hcont : ∀ jA jB, (nwStepCont steps recCall jA jB).ccCost ≤ 1 + recBound := by
    intro jA jB; unfold nwStepCont
    split_ifs <;> first
      | (simp only [DetCommProtocol.ccCost]; exact Nat.zero_le _)
      | (simp only [DetCommProtocol.ccCost, Bool.false_eq_true, ↓reduceIte, Nat.max_zero]
         exact Nat.add_le_add_left (hrec _ _ _) 1)
  unfold nwRoundProto; rw [DetCommProtocol.mapInputs_ccCost]
  cases isAempty with
  | true =>
      simp only [↓reduceIte]
      have hb := DetCommProtocol.aliceSendNat_ccCost_le (Nat.clog 2 t) (firstStepAlice steps) _
        (Nat.clog 2 (t + 1) + (1 + recBound)) fun jA _ =>
          DetCommProtocol.bobSendNat_ccCost_le (Nat.clog 2 (t + 1)) (firstStepBob steps)
            (fun jB => nwStepCont steps recCall jA jB) (1 + recBound) fun jB _ => hcont jA jB
      omega
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hb := DetCommProtocol.bobSendNat_ccCost_le (Nat.clog 2 t) (firstStepBob steps) _
        (Nat.clog 2 (t + 1) + (1 + recBound)) fun jB _ =>
          DetCommProtocol.aliceSendNat_ccCost_le (Nat.clog 2 (t + 1)) (firstStepAlice steps)
            (fun jA => nwStepCont steps recCall jA jB) (1 + recBound) fun jA _ => hcont jA jB
      omega

private theorem nwRoundProto_eval {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} {rCur : Nat} (steps : List (NWStripStep X Y f rCur))
    (isAempty : Bool) (t : Nat) (repX : X → X) (repY : Y → Y)
    (recCall : ∀ (S : Finset X) (T : Finset Y), subMatRankQ f S T ≤ (rCur + 1) / 2 →
      DetCommProtocol X Y Bool)
    (x : X) (y : Y) (hlen : steps.length ≤ t)
    (hbound : if isAempty then firstStepAlice steps (repX x) < steps.length
              else firstStepBob steps (repY y) < steps.length)
    (j : Fin steps.length)
    (hjprev : ∀ j' : Fin steps.length, j'.val < j.val →
      if steps[j'].isAlice then repX x ∉ steps[j'].S else repY y ∉ steps[j'].T)
    (hjA : repX x ∈ steps[j].A_cur) (hjB : repY y ∈ steps[j].B_cur)
    (hjmem : if steps[j].isAlice then repX x ∈ steps[j].S else repY y ∈ steps[j].T)
    (hrec : ∀ S T h, ∀ x' ∈ S, ∀ y' ∈ T, (recCall S T h).eval x' y' = f x' y') :
    (nwRoundProto steps isAempty t repX repY recCall).eval x y = f (repX x) (repY y) := by
  have hpow_t := Nat.le_pow_clog (by decide : 1 < 2) t
  have hpow_t1 := Nat.le_pow_clog (by decide : 1 < 2) (t + 1)
  have hA_bef : ∀ j' (hj' : j' < j.val), (steps[j']'(lt_trans hj' j.isLt)).isAlice = true →
      repX x ∉ (steps[j']'(lt_trans hj' j.isLt)).S := fun j' hj' hal => by
    simpa [Fin.getElem_fin, hal] using hjprev ⟨j', lt_trans hj' j.isLt⟩ hj'
  have hB_bef : ∀ j' (hj' : j' < j.val), (steps[j']'(lt_trans hj' j.isLt)).isAlice = false →
      repY y ∉ (steps[j']'(lt_trans hj' j.isLt)).T := fun j' hj' hal => by
    simpa [Fin.getElem_fin, hal] using hjprev ⟨j', lt_trans hj' j.isLt⟩ hj'
  have hcont : (nwStepCont steps recCall (firstStepAlice steps (repX x))
      (firstStepBob steps (repY y))).eval (repX x) (repY y) = f (repX x) (repY y) := by
    unfold nwStepCont; cases hal : steps[j].isAlice with
    | true =>
        have hjS : repX x ∈ steps[j].S := by simp only [hal, ↓reduceIte] at hjmem; exact hjmem
        have hfa : firstStepAlice steps (repX x) = j.val :=
          findFirstIdx_eq_of_min _ steps j
            (by simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.getElem_fin]; exact ⟨hal, hjS⟩)
            fun j' hj' => by
              by_cases h1 : (steps[j']'(lt_trans hj' j.isLt)).isAlice = true
              · simp [h1, hA_bef j' hj' h1]
              · simp [h1]
        have hfb : j.val < firstStepBob steps (repY y) :=
          lt_findFirstIdx_of_le_false _ steps j fun j' hj' => by
            rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
            · have h1 : steps[j.val].isAlice = true := hal; simp [h1]
            · by_cases h1 : (steps[j']'(Nat.lt_of_le_of_lt hj' j.isLt)).isAlice = false
              · simp [h1, hB_bef j' hlt h1]
              · simp [h1]
        have hjAB : firstStepAlice steps (repX x) < firstStepBob steps (repY y) := hfa ▸ hfb
        have hlt : firstStepAlice steps (repX x) < steps.length := hfa ▸ j.isLt
        have hal' : steps[firstStepAlice steps (repX x)].isAlice = true := by simp only [hfa]; exact hal
        have hxS' : repX x ∈ steps[firstStepAlice steps (repX x)].S := by simp only [hfa]; exact hjS
        have hyB' : repY y ∈ steps[firstStepAlice steps (repX x)].B_cur := by simp only [hfa]; exact hjB
        simp only [hjAB, ↓reduceDIte, hlt, hal', DetCommProtocol.eval]
        by_cases hyT : repY y ∈ steps[firstStepAlice steps (repX x)].T
        · simp only [hyT, decide_true, ↓reduceIte, DetCommProtocol.eval]
          exact (steps[firstStepAlice steps (repX x)].hmono _ hxS' _ hyT).symm
        · simp only [hyT, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hrec _ _ _ (repX x) hxS' (repY y) (Finset.mem_sdiff.mpr ⟨hyB', hyT⟩)
    | false =>
        have hjT : repY y ∈ steps[j].T := by
          simp only [hal, Bool.false_eq_true, ↓reduceIte] at hjmem; exact hjmem
        have hfb : firstStepBob steps (repY y) = j.val :=
          findFirstIdx_eq_of_min _ steps j
            (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Fin.getElem_fin]
                exact ⟨hal, hjT⟩)
            fun j' hj' => by
              by_cases h1 : (steps[j']'(lt_trans hj' j.isLt)).isAlice = false
              · simp [h1, hB_bef j' hj' h1]
              · simp [h1]
        have hfa : j.val < firstStepAlice steps (repX x) :=
          lt_findFirstIdx_of_le_false _ steps j fun j' hj' => by
            rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
            · have h1 : steps[j.val].isAlice = false := hal; simp [h1]
            · by_cases h1 : (steps[j']'(Nat.lt_of_le_of_lt hj' j.isLt)).isAlice = true
              · simp [h1, hA_bef j' hlt h1]
              · simp [h1]
        have hnot : ¬ (firstStepAlice steps (repX x) < firstStepBob steps (repY y)) := by omega
        have hlt : firstStepBob steps (repY y) < steps.length := hfb ▸ j.isLt
        have h1 : steps[firstStepBob steps (repY y)].isAlice = false := by simp only [hfb]; exact hal
        have hal' : (!steps[firstStepBob steps (repY y)].isAlice) = true := by simp [h1]
        have hyT' : repY y ∈ steps[firstStepBob steps (repY y)].T := by simp only [hfb]; exact hjT
        have hxA' : repX x ∈ steps[firstStepBob steps (repY y)].A_cur := by simp only [hfb]; exact hjA
        simp only [hnot, ↓reduceDIte, hlt, hal', DetCommProtocol.eval]
        by_cases hxS : repX x ∈ steps[firstStepBob steps (repY y)].S
        · simp only [hxS, decide_true, ↓reduceIte, DetCommProtocol.eval]
          exact (steps[firstStepBob steps (repY y)].hmono _ hxS _ hyT').symm
        · simp only [hxS, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hrec _ _ _ (repX x) (Finset.mem_sdiff.mpr ⟨hxA', hxS⟩) (repY y) hyT'
  unfold nwRoundProto; rw [DetCommProtocol.mapInputs_eval]
  cases isAempty with
  | true =>
      simp only [↓reduceIte] at hbound ⊢
      have hfa_lt := lt_of_lt_of_le hbound (le_trans hlen hpow_t)
      have hfb_lt : firstStepBob steps (repY y) < 2 ^ Nat.clog 2 (t + 1) :=
        lt_of_le_of_lt (findFirstIdx_le _ steps) (by omega)
      rw [DetCommProtocol.aliceSendNat_eval _ _ _ (repX x) (repY y) hfa_lt,
        DetCommProtocol.bobSendNat_eval _ _ _ (repX x) (repY y) hfb_lt]; exact hcont
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbound ⊢
      have hfb_lt := lt_of_lt_of_le hbound (le_trans hlen hpow_t)
      have hfa_lt : firstStepAlice steps (repX x) < 2 ^ Nat.clog 2 (t + 1) :=
        lt_of_le_of_lt (findFirstIdx_le _ steps) (by omega)
      rw [DetCommProtocol.bobSendNat_eval _ _ _ (repX x) (repY y) hfb_lt,
        DetCommProtocol.aliceSendNat_eval _ _ _ (repX x) (repY y) hfa_lt]; exact hcont

private noncomputable def nwProtocolAux {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (m : Nat) (hm : RectDensity f m)
    (A : Finset X) (B : Finset Y) : DetCommProtocol X Y Bool :=
  if hr0 : subMatRankQ f A B = 0 then .leaf false
  else if hr1 : subMatRankQ f A B = 1 then
    Classical.choose (exists_detProtocol_of_subMatRankQ_le_one f A B (by omega))
  else
    have hr2 : 2 ≤ subMatRankQ f A B := by omega
    let hA_dedup := Classical.choose_spec (exists_row_dedup_le_two_pow f A B)
    let A_rep := Classical.choose (exists_row_dedup_le_two_pow f A B)
    let repX := Classical.choose hA_dedup
    let hB_dedup := Classical.choose_spec (exists_col_dedup_le_two_pow f A_rep B)
    let B_rep := Classical.choose (exists_col_dedup_le_two_pow f A_rep B)
    let repY := Classical.choose hB_dedup
    let t := 2 ^ m * ((3 * subMatRankQ f A B + 1) / 2)
    have hr_rep : subMatRankQ f A_rep B_rep ≤ subMatRankQ f A B :=
      subMatRankQ_mono f (Classical.choose_spec hA_dedup).1 (Classical.choose_spec hB_dedup).1
    let stripRes := runNWStrip f m hm (subMatRankQ f A B) hr2 t A_rep B_rep hr_rep
    nwRoundProto stripRes.1.1 (decide (stripRes.1.2.1 = ∅)) t repX repY fun S T hle =>
      have _hdec : subMatRankQ f S T < subMatRankQ f A B := by omega
      nwProtocolAux f m hm S T
termination_by subMatRankQ f A B

private theorem nwStrip_empty_after_t {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {m rCur : Nat} (hm : 1 ≤ m ∨ m = 0) (hr2 : 2 ≤ rCur)
    (A_rep : Finset X) (B_rep : Finset Y) (hAc : A_rep.card ≤ 2 ^ rCur) (hBc : B_rep.card ≤ 2 ^ rCur)
    (A_end : Finset X) (B_end : Finset Y)
    (hineq : (2 ^ m) ^ (2 ^ m * ((3 * rCur + 1) / 2)) * (A_end.card * B_end.card) ≤
      (2 ^ m - 1) ^ (2 ^ m * ((3 * rCur + 1) / 2)) * (A_rep.card * B_rep.card)) :
    A_end = ∅ ∨ B_end = ∅ := by
  let t := 2 ^ m * ((3 * rCur + 1) / 2)
  have ht_pos : 1 ≤ t := Nat.le_trans (by omega)
    (Nat.mul_le_mul Nat.one_le_two_pow (by omega : 3 ≤ (3 * rCur + 1) / 2))
  have hprod_le : A_rep.card * B_rep.card ≤ 2 ^ (2 * rCur) := by
    have : 2 ^ rCur * 2 ^ rCur = 2 ^ (2 * rCur) := by rw [← Nat.pow_add, Nat.two_mul]
    rw [← this]; exact Nat.mul_le_mul hAc hBc
  have hlt_zero : A_end.card * B_end.card = 0 := by
    rcases hm with hm1 | rfl
    · have hlt := pow_shrink_lt_of_pos_m hm1 hr2
      have hpow_pos : 0 < (2 ^ m) ^ t := Nat.pow_pos (Nat.two_pow_pos m)
      have hfinal : (2 ^ m) ^ t * (A_end.card * B_end.card) < (2 ^ m) ^ t := by
        have hm1_le := Nat.mul_le_mul_left ((2 ^ m - 1) ^ t) hprod_le
        have hcomm : (2 ^ m - 1) ^ t * 2 ^ (2 * rCur) = 2 ^ (2 * rCur) * (2 ^ m - 1) ^ t := by ring
        exact lt_of_le_of_lt (le_trans hineq hm1_le) (hcomm ▸ hlt)
      by_contra hnz
      have hbad := Nat.le_mul_of_pos_right ((2 ^ m) ^ t) (Nat.pos_of_ne_zero hnz)
      omega
    · have h0 : (2 ^ 0 - 1) ^ t = 0 := by
        simp only [Nat.pow_zero, Nat.sub_self]; exact Nat.zero_pow ht_pos
      have h1 : (2 ^ 0) ^ t = 1 := by simp
      change (2 ^ 0) ^ t * (A_end.card * B_end.card) ≤
        (2 ^ 0 - 1) ^ t * (A_rep.card * B_rep.card) at hineq
      rw [h0, h1, zero_mul, one_mul] at hineq; omega
  rcases Nat.mul_eq_zero.mp hlt_zero with hA | hB
  · exact Or.inl (Finset.card_eq_zero.mp hA)
  · exact Or.inr (Finset.card_eq_zero.mp hB)

private theorem nwProtocolAux_eval {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (m : Nat) (hm : RectDensity f m) :
    ∀ (r : Nat) (A : Finset X) (B : Finset Y), subMatRankQ f A B = r →
      ∀ x ∈ A, ∀ y ∈ B, (nwProtocolAux f m hm A B).eval x y = f x y := by
  intro r; induction r using Nat.strong_induction_on with
  | h r ih =>
    intro A B hr x hx y hy; rw [nwProtocolAux]; split_ifs with hr0 hr1
    · simp only [DetCommProtocol.eval]
      exact ((subMatRankQ_eq_zero_iff f A B).mp hr0 x hx y hy).symm
    · exact (Classical.choose_spec (exists_detProtocol_of_subMatRankQ_le_one f A B (by omega))).1 x hx y hy
    · have hr2 : 2 ≤ subMatRankQ f A B := by omega
      let hA_dedup := Classical.choose_spec (exists_row_dedup_le_two_pow f A B)
      let A_rep := Classical.choose (exists_row_dedup_le_two_pow f A B)
      let repX := Classical.choose hA_dedup; have hAx := Classical.choose_spec hA_dedup
      let hB_dedup := Classical.choose_spec (exists_col_dedup_le_two_pow f A_rep B)
      let B_rep := Classical.choose (exists_col_dedup_le_two_pow f A_rep B)
      let repY := Classical.choose hB_dedup; have hBy := Classical.choose_spec hB_dedup
      obtain ⟨hx_rep, hfx_eq⟩ := hAx.2.2 x hx; obtain ⟨hy_rep, hfy_eq⟩ := hBy.2.2 y hy
      rw [hfx_eq y hy, hfy_eq (repX x) hx_rep]
      let t := 2 ^ m * ((3 * subMatRankQ f A B + 1) / 2)
      let stripRes := runNWStrip f m hm (subMatRankQ f A B) hr2 t A_rep B_rep
        (subMatRankQ_mono f hAx.1 hBy.1)
      have hBc : B_rep.card ≤ 2 ^ subMatRankQ f A B := le_trans hBy.2.1
        (Nat.pow_le_pow_right (by decide) (subMatRankQ_mono f hAx.1 (Finset.Subset.refl B)))
      have hempty := nwStrip_empty_after_t (by omega) hr2 A_rep B_rep hAx.2.1 hBc
        stripRes.1.2.1 stripRes.1.2.2 stripRes.2.1
      have hbound : if decide (stripRes.1.2.1 = ∅) then
          firstStepAlice stripRes.1.1 (repX x) < stripRes.1.1.length
          else firstStepBob stripRes.1.1 (repY y) < stripRes.1.1.length := by
        by_cases hAe : stripRes.1.2.1 = ∅
        · simp only [hAe, decide_true, ↓reduceIte]
          rcases stripRes.2.2.2.1 (repX x) hx_rep with hxend | ⟨j₀, hj0A, hj0S⟩
          · simp [hAe] at hxend
          · exact findFirstIdx_lt_of_exists _ _ ⟨j₀, by
              simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.getElem_fin]; exact ⟨hj0A, hj0S⟩⟩
        · have hBe : stripRes.1.2.2 = ∅ := by
            rcases hempty with h1 | h2 <;> [exact False.elim (hAe h1); exact h2]
          simp only [hAe, decide_false, Bool.false_eq_true, ↓reduceIte]
          rcases stripRes.2.2.2.2.1 (repY y) hy_rep with hyend | ⟨j₀, hj0B, hj0T⟩
          · simp [hBe] at hyend
          · exact findFirstIdx_lt_of_exists _ _ ⟨j₀, by
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Fin.getElem_fin]
              exact ⟨hj0B, hj0T⟩⟩
      rcases stripRes.2.2.2.2.2 (repX x) hx_rep (repY y) hy_rep with
        ⟨h1, h2⟩ | ⟨j, hjprev, hjA, hjB, hjmem⟩
      · rcases hempty with hAe | hBe
        · simp [hAe] at h1
        · simp [hBe] at h2
      · exact nwRoundProto_eval stripRes.1.1 (decide (stripRes.1.2.1 = ∅)) t repX repY _ x y
          stripRes.2.2.1 hbound j hjprev hjA hjB hjmem fun S T _ x' hx' y' hy' =>
            ih _ (by omega : subMatRankQ f S T < r) S T rfl x' hx' y' hy'

private theorem clog_two_mul_step_le {m B C : Nat} (hB : B + 1 ≤ 2 ^ C) :
    Nat.clog 2 (2 ^ m * B + 1) ≤ m + C := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add]; nlinarith [Nat.one_le_two_pow (n := m)]

private theorem nwProtocolAux_ccCost_sub_le {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (m : Nat) (hm : RectDensity f m) (R : Nat) (hR3 : 3 ≤ R) :
    ∀ (k : Nat) (A : Finset X) (B : Finset Y),
      subMatRankQ f A B ≤ 2 ^ k → subMatRankQ f A B ≤ (R + 1) / 2 →
      (nwProtocolAux f m hm A B).ccCost ≤ k * (2 * (m + Nat.clog 2 (2 * R + 2)) - 1) + 2 := by
  intro k; let C := Nat.clog 2 (2 * R + 2)
  have hC1 : 1 ≤ C := Nat.clog_pos (by decide) (by omega)
  have hRC_half : R + 1 ≤ 2 ^ (C - 1) := by
    have h2 : 2 * R + 2 ≤ 2 ^ C := Nat.le_pow_clog (by decide) (2 * R + 2)
    have hCeq : 2 ^ C = 2 * 2 ^ (C - 1) := by
      have : C = (C - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  induction k with
  | zero =>
      intro A B hr2k _; rw [nwProtocolAux]
      have hr1 : subMatRankQ f A B ≤ 1 := by simpa using hr2k
      split_ifs with hr0 hr1'
      · simp [DetCommProtocol.ccCost]
      · exact le_trans (Classical.choose_spec (exists_detProtocol_of_subMatRankQ_le_one f A B (by omega))).2
          (by omega)
      · omega
  | succ k ih =>
      intro A B hr2k hrR; rw [nwProtocolAux]; split_ifs with hr0 hr1
      · simp [DetCommProtocol.ccCost]
      · exact le_trans (Classical.choose_spec (exists_detProtocol_of_subMatRankQ_le_one f A B (by omega))).2
          (by omega)
      · have hb_bound : Nat.clog 2 (2 ^ m * ((3 * subMatRankQ f A B + 1) / 2) + 1) ≤ m + (C - 1) := by
          apply clog_two_mul_step_le
          have hstep : (3 * subMatRankQ f A B + 1) / 2 ≤ R := by omega
          omega
        refine le_trans (nwRoundProto_ccCost_le _ _ _ _ _ _ (m + (C - 1))
          (k * (2 * (m + C) - 1) + 2) hb_bound fun S T hle => ?_) ?_
        · have hk_pow : (2 ^ (k + 1) + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]; omega
          exact ih S T (hk_pow ▸ le_trans hle (by omega)) (le_trans hle (by omega))
        · dsimp only [C]; rw [Nat.add_mul, Nat.one_mul]; omega

private theorem nwProtocolAux_ccCost_top {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (m : Nat) (hm : RectDensity f m) (A : Finset X) (B : Finset Y) :
    (nwProtocolAux f m hm A B).ccCost ≤
      2 * Nat.clog 2 (subMatRankQ f A B) * (m + Nat.clog 2 (2 * subMatRankQ f A B + 2)) + 2 := by
  let R := subMatRankQ f A B; let L := Nat.clog 2 R; let C := Nat.clog 2 (2 * R + 2)
  rw [nwProtocolAux]; split_ifs with hr0 hr1
  · simp [DetCommProtocol.ccCost]
  · exact le_trans (Classical.choose_spec (exists_detProtocol_of_subMatRankQ_le_one f A B (by omega))).2
      (by omega)
  · have hR2 : 2 ≤ R := by omega
    have hL1 : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
    have hC1 : 1 ≤ C := Nat.clog_pos (by decide) (by omega)
    have hRpow : R ≤ 2 ^ L := Nat.le_pow_clog (by decide) R
    have h2Rpow : 2 * R + 2 ≤ 2 ^ C := Nat.le_pow_clog (by decide) (2 * R + 2)
    by_cases hR2eq : R = 2
    · have hL_eq : L = 1 := by simp [L, hR2eq]; decide
      have hC_eq : C = 3 := by simp [C, hR2eq]; decide
      have hb2 : Nat.clog 2 (2 ^ m * ((3 * subMatRankQ f A B + 1) / 2) + 1) ≤ m + 2 := by
        apply clog_two_mul_step_le
        rw [show (3 * subMatRankQ f A B + 1) / 2 = 3 from by change (3 * R + 1) / 2 = 3; omega]; decide
      refine le_trans (nwRoundProto_ccCost_le _ _ _ _ _ _ (m + 2) 2 hb2 fun S T hle => ?_) ?_
      · have hsub1 : subMatRankQ f S T ≤ 1 := by change _ ≤ (R + 1) / 2 at hle; omega
        rw [nwProtocolAux]; split_ifs with hs0 hs1
        · simp [DetCommProtocol.ccCost]
        · exact (Classical.choose_spec (exists_detProtocol_of_subMatRankQ_le_one f S T (by omega))).2
        · omega
      · change 2 * (m + 2) + 1 + 2 ≤ 2 * L * (m + C) + 2; rw [hL_eq, hC_eq]; omega
    · have hR3 : 3 ≤ R := by omega
      have hL2 : 2 ≤ L := by
        by_contra hlt; have hRp := le_trans hRpow (Nat.pow_le_pow_right (by decide) (by omega : L ≤ 1)); omega
      have hb_top : Nat.clog 2 (2 ^ m * ((3 * subMatRankQ f A B + 1) / 2) + 1) ≤ m + C := by
        apply clog_two_mul_step_le; change (3 * R + 1) / 2 + 1 ≤ 2 ^ C; omega
      refine le_trans (nwRoundProto_ccCost_le _ _ _ _ _ _ (m + C) ((L - 1) * (2 * (m + C) - 1) + 2)
        hb_top fun S T hle => ?_) ?_
      · have hk_pow : (2 ^ L + 1) / 2 = 2 ^ (L - 1) := by
          have hLsucc : L = (L - 1) + 1 := by omega
          conv_lhs => rw [hLsucc, Nat.pow_succ, Nat.mul_comm]
          omega
        exact nwProtocolAux_ccCost_sub_le f m hm R hR3 (L - 1) S T
          (hk_pow ▸ le_trans hle (by change (R + 1) / 2 ≤ _; omega)) hle
      · have hL : L = (L - 1) + 1 := by omega
        have hK : 2 * (m + C) = (2 * (m + C) - 1) + 1 := by omega
        change 2 * (m + C) + 1 + ((L - 1) * (2 * (m + C) - 1) + 2) ≤ 2 * L * (m + C) + 2; nlinarith

/-- **Nisan–Wigderson 1995 Protocol Construction:** Given any `2 ^ (-m)` monochromatic-rectangle
density witness for `f : X → Y → Bool`, there exists a deterministic communication protocol `P`
computing `f` with communication cost at most `2 * L * (m + Nat.clog 2 (2 * r + 2)) + 2`, where
`r = matRankQ f` and `L = Nat.clog 2 r`. -/
theorem nisan_wigderson_protocol_of_rect_density {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool} {m : Nat} (hm : RectDensity f m) :
    ∃ P : DetCommProtocol X Y Bool, P.ComputesFn f ∧
      P.ccCost ≤ 2 * Nat.clog 2 (matRankQ f) * (m + Nat.clog 2 (2 * matRankQ f + 2)) + 2 := by
  let P := nwProtocolAux f m hm Finset.univ Finset.univ
  refine ⟨P, fun x y => nwProtocolAux_eval f m hm (subMatRankQ f Finset.univ Finset.univ)
      Finset.univ Finset.univ rfl x (Finset.mem_univ x) y (Finset.mem_univ y), ?_⟩
  simpa [subMatRankQ_univ] using nwProtocolAux_ccCost_top f m hm Finset.univ Finset.univ

/-- Quadratic rank-clog bound for the Nisan–Wigderson rank-halving protocol:
`2 * L * Nat.clog 2 (2 * matRankQ f + 2) + 2 ≤ 10 * L ^ 2` whenever `2 ≤ matRankQ f`. -/
theorem nisan_wigderson_quad_overhead_le {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hr2 : 2 ≤ matRankQ f) :
    2 * Nat.clog 2 (matRankQ f) * Nat.clog 2 (2 * matRankQ f + 2) + 2 ≤
      10 * (Nat.clog 2 (matRankQ f)) ^ 2 := by
  let L := Nat.clog 2 (matRankQ f)
  have hL1 : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hLsq : L ≤ L ^ 2 := by simpa [pow_two] using Nat.le_mul_self L
  have hclog : Nat.clog 2 (2 * matRankQ f + 2) ≤ L + 2 := by
    apply Nat.clog_le_of_le_pow
    have hR : matRankQ f ≤ 2 ^ L := Nat.le_pow_clog (by decide) (matRankQ f)
    have h2 : 2 ≤ 2 ^ L := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hL1)
    have h4 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [Nat.pow_add]; ring
    omega
  nlinarith

end PNP.DHP22RationalRankAndNW95Core
