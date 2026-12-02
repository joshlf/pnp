/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovMatrixMeasureCore
import PNP.RazborovLinearBarrierTheorem
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Monotone Escape from Razborov's `O(n)` Barrier & Super-Polynomial Formula Lower Bounds

This module proves that Alexander A. Razborov's matrix-rank barrier
(`PNP.RazborovLinearBarrierTheorem.razborov_1990_matrix_rank_barrier`) is strictly a
*non-monotone* phenomenon driven by negative literals `¬x_i`: once negative literal rectangles
`R_{i, false}` are disallowed (`MonoFormula n` and `MonoSpanCover F`), Razborov's matrix-rank
measure escapes every polynomial bound over **every** field `F` simultaneously:

1. **Gál's Covering-to-Monotone-Function Compiler (`CoverSystem`, `CoverSystem.monoFn`):**
   - Given any finite sets `U`, `V` and a family of `N` combinatorial rectangles `U_e × V_e`
     covering `U × V`, compiles an explicit monotone Boolean function `S.monoFn : Assignment N → Bool`
     separating `S.rowAssign '' U` (`true`) from `S.colAssign '' V` (`false`), whose positive
     literal rectangles on `U × V` are literally `U_e × V_e` (`CoverSystem.funcMat_posLit`).

2. **Explicit Tensor-Identity-Complement Matrix Family (`escapeMat F d r`):**
   - For parameters `d ≥ 1` (`m = 2 ^ d`) and `r : Nat`, defines the explicit `0`-`1` matrix
     `escapeMat F d r = I_m ⊗ (J_m - I_m)^{⊗ r}` on `EscapeIdx d r = Fin m × (Fin r → Fin m)`
     over an arbitrary field `F`.
   - Constructs an explicit monochromatic rectangle cover `escapeCoverSystem d r` of size
     `N(d, r) = 2 ^ d * (2 * d) ^ r + 2 * d + r * 2 ^ d` (Type 1 all-`1` rectangles via bit
     discrepancies; Type 2a and Type 2b all-`0` rectangles), proving:
     - **Positive literal rank ceiling:** `maxPosLitRank (escapeMat F d r) ≤ 1` over every
       field `F` (`escapeMat_maxPosLitRank_le_one`).
     - **Characteristic-free global rank lower bound:**
       `2 ^ d * (2 ^ d - 1) ^ r ≤ (escapeMat F d r).rank` over **every** field `F`
       (`escapeMat_rank_ge`), proved directly via an explicit family of `2 ^ d * (2 ^ d - 1) ^ r`
       vectors in the column space forming an exact identity submatrix on `CoreIdx d r`.

3. **Concrete Escape, Super-Polynomial Monotone Lower Bounds, & Negated-Literal Blowup:**
   - **Concrete escape (`monotone_escapes_razborov_4n_barrier_concrete`):** At `d = 6, r = 1`,
     `N = 844` variables yet `rank_F(A) ≥ 4032 > 4 * 844` with `maxPosLitRank ≤ 1`, strictly
     defeating Razborov's `4 * N` non-monotone barrier over every field `F`.
   - **Unconditional super-polynomial monotone formula and span-program lower bounds
     (`monotone_superpoly_formula_lb_via_matrix_rank`, `monotone_superpoly_span_cover_lb`):**
     Along the diagonal `r = d` (`N(d, d) = 2^{O(d log d)}` vs. `rank ≥ 2^{d²}`), for every
     `C, k : Nat`, there exists an explicit `d` such that every `MonoFormula (escapeVarCount d d)`
     computing `monoEscapeFn d d` (and every `MonoSpanCover F` over any field `F`) has size
     strictly exceeding `C * (escapeVarCount d d + 2) ^ k`.
   - **Negated-Literal Blowup Dichotomy (`monotone_escape_forces_negated_literal_blowup`):**
     Combining the super-polynomial rank lower bound with `razborov_1990_matrix_rank_barrier`,
     proves that on the exact same matrix `escapeMat F d d` where every positive literal has
     rank `≤ 1`, there **must** exist a variable `e` whose negated literal submatrix
     `(funcMat A πU πV (litFn e false)).rank` exceeds `C * (N + 2) ^ k`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RazborovMonotoneMatrixRankLB

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.RazborovMatrixMeasureCore
open PNP.RazborovLinearBarrierTheorem

/-! ## Section 1: Gál's Rectangle-Cover-to-Monotone-Function Compiler -/

/-- Monotonicity predicate for `n`-variable Boolean functions `Assignment n → Bool`. -/
def IsMonotoneFn {n : Nat} (f : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true

/-- A family of `N` combinatorial rectangles `rowIn e × colIn e` covering `U × V`. -/
structure CoverSystem (U V : Type*) (N : Nat) where
  -- Row membership predicate for rectangle `e`.
  rowIn : Fin N → U → Bool
  -- Column membership predicate for rectangle `e`.
  colIn : Fin N → V → Bool
  -- Every pair `(u, v) ∈ U × V` is covered by at least one rectangle `e`.
  covers : ∀ u v, ∃ e : Fin N, rowIn e u = true ∧ colIn e v = true

/-- Boolean assignment `ũ : Assignment N` encoding which rectangles contain `u`. -/
def CoverSystem.rowAssign {U V : Type*} {N : Nat} (S : CoverSystem U V N) (u : U) : Assignment N :=
  fun e => S.rowIn e u

/-- Boolean assignment `ṽ : Assignment N` encoding which rectangles omit `v`. -/
def CoverSystem.colAssign {U V : Type*} {N : Nat} (S : CoverSystem U V N) (v : V) : Assignment N :=
  fun e => !(S.colIn e v)

/-- Explicit monotone Boolean function compiled from a `CoverSystem U V N`: accepts `x` iff
some `u ∈ U` satisfies `S.rowAssign u ≤ x` coordinatewise. -/
noncomputable def CoverSystem.monoFn {U V : Type*} {N : Nat} [Fintype U]
    (S : CoverSystem U V N) (x : Assignment N) : Bool := by
  classical
  exact decide (∃ u : U, ∀ e : Fin N, S.rowIn e u = true → x e = true)

/-- `CoverSystem.monoFn` is monotone on `Assignment N`. -/
theorem CoverSystem.monoFn_monotone {U V : Type*} {N : Nat} [Fintype U]
    (S : CoverSystem U V N) : IsMonotoneFn S.monoFn := by
  classical
  intro x y hxy hx
  unfold CoverSystem.monoFn at hx ⊢
  rw [decide_eq_true_eq] at hx ⊢
  obtain ⟨u, hu⟩ := hx
  exact ⟨u, fun e he => hxy e (hu e he)⟩

/-- Every row encoding `S.rowAssign u` evaluates `S.monoFn` to `true`. -/
theorem CoverSystem.monoFn_rowAssign {U V : Type*} {N : Nat} [Fintype U]
    (S : CoverSystem U V N) (u : U) : S.monoFn (S.rowAssign u) = true := by
  classical
  unfold CoverSystem.monoFn
  rw [decide_eq_true_eq]
  exact ⟨u, fun _ h => h⟩

/-- Every column encoding `S.colAssign v` evaluates `S.monoFn` to `false`. -/
theorem CoverSystem.monoFn_colAssign {U V : Type*} {N : Nat} [Fintype U]
    (S : CoverSystem U V N) (v : V) : S.monoFn (S.colAssign v) = false := by
  classical
  unfold CoverSystem.monoFn
  rw [decide_eq_false_iff_not]
  rintro ⟨u, hu⟩
  obtain ⟨e, hre, hce⟩ := S.covers u v
  have h1 := hu e hre
  simp [CoverSystem.colAssign, hce] at h1

/-- Positive literal restriction `funcMat A S.rowAssign S.colAssign (litFn e true)` coincides
identically with the cover rectangle restriction `restrictMat A (S.rowIn e) (S.colIn e)`. -/
theorem CoverSystem.funcMat_posLit {U V F : Type*} {N : Nat} [Zero F]
    (S : CoverSystem U V N) (A : Matrix U V F) (e : Fin N) :
    funcMat A S.rowAssign S.colAssign (litFn e true) =
      restrictMat A (S.rowIn e) (S.colIn e) := by
  ext u v
  simp [funcMat, restrictMat, litFn, CoverSystem.rowAssign, CoverSystem.colAssign]

/-! ## Section 2: Explicit Tensor-Identity-Complement Matrix `escapeMat F d r` -/

/-- Row and column index type `Fin (2 ^ d) × (Fin r → Fin (2 ^ d))` of `escapeMat F d r`. -/
abbrev EscapeIdx (d r : Nat) : Type := Fin (2 ^ d) × (Fin r → Fin (2 ^ d))

/-- Explicit `0`-`1` matrix `I_{2^d} ⊗ (J_{2^d} - I_{2^d})^{⊗ r}` over any `[Zero F] [One F]`:
entry `(u, v)` is `1` iff `u.1 = v.1` and `u.2 j ≠ v.2 j` for all `j : Fin r`, and `0` otherwise. -/
def escapeMat (F : Type*) [Zero F] [One F] (d r : Nat) :
    Matrix (EscapeIdx d r) (EscapeIdx d r) F :=
  Matrix.of fun u v => if u.1 = v.1 ∧ ∀ j : Fin r, u.2 j ≠ v.2 j then 1 else 0

/-- Extract bit `b : Fin d` of `x : Fin (2 ^ d)`. -/
def bitOf {d : Nat} (x : Fin (2 ^ d)) (b : Fin d) : Bool :=
  x.val.testBit b.val

/-- Any two distinct elements of `Fin (2 ^ d)` differ in at least one bit position `b : Fin d`. -/
theorem exists_bit_diff {d : Nat} {x y : Fin (2 ^ d)} (hxy : x ≠ y) :
    ∃ b : Fin d, bitOf x b ≠ bitOf y b := by
  by_contra hall
  push Not at hall
  apply hxy
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · exact hall ⟨k, hk⟩
  · have hpow : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hx : x.val < 2 ^ k := Nat.lt_of_lt_of_le x.isLt hpow
    have hy : y.val < 2 ^ k := Nat.lt_of_lt_of_le y.isLt hpow
    rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]

/-- Structured variable index type for the monochromatic rectangle cover of `escapeMat F d r`:
- `Sum.inl (a, bc)`: Type-1 all-`1` rectangle (`u.1 = a = v.1` and bit discrepancies `bc`);
- `Sum.inr (Sum.inl (b, c))`: Type-2a all-`0` rectangle (`u.1` and `v.1` differ at bit `b`);
- `Sum.inr (Sum.inr (j, a))`: Type-2b all-`0` rectangle (`u.2 j = a = v.2 j`). -/
abbrev EscapeVar (d r : Nat) : Type :=
  (Fin (2 ^ d) × (Fin r → Fin d × Bool)) ⊕ ((Fin d × Bool) ⊕ (Fin r × Fin (2 ^ d)))

/-- Exact number of Boolean variables `N(d, r) = 2 ^ d * (2 * d) ^ r + 2 * d + r * 2 ^ d`. -/
def escapeVarCount (d r : Nat) : Nat :=
  2 ^ d * (2 * d) ^ r + 2 * d + r * 2 ^ d

/-- Exact cardinality of `EscapeVar d r` equals `escapeVarCount d r`. -/
theorem card_escapeVar (d r : Nat) : Fintype.card (EscapeVar d r) = escapeVarCount d r := by
  simp only [EscapeVar, escapeVarCount, Fintype.card_sum, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_fin, Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  rw [Nat.mul_comm d 2, Nat.add_assoc]

/-- Canonical equivalence `Fin (escapeVarCount d r) ≃ EscapeVar d r`. -/
noncomputable def escapeVarEquiv (d r : Nat) : Fin (escapeVarCount d r) ≃ EscapeVar d r :=
  (Fintype.equivFinOfCardEq (card_escapeVar d r)).symm

/-- Row predicate on `EscapeIdx d r` for each structured variable `w : EscapeVar d r`. -/
def escapeRowIn {d r : Nat} (w : EscapeVar d r) (u : EscapeIdx d r) : Bool :=
  match w with
  | Sum.inl (a, bc) =>
      decide (u.1 = a ∧ ∀ j : Fin r, bitOf (u.2 j) (bc j).1 = (bc j).2)
  | Sum.inr (Sum.inl (b, c)) =>
      decide (bitOf u.1 b = c)
  | Sum.inr (Sum.inr (j, a)) =>
      decide (u.2 j = a)

/-- Column predicate on `EscapeIdx d r` for each structured variable `w : EscapeVar d r`. -/
def escapeColIn {d r : Nat} (w : EscapeVar d r) (v : EscapeIdx d r) : Bool :=
  match w with
  | Sum.inl (a, bc) =>
      decide (v.1 = a ∧ ∀ j : Fin r, bitOf (v.2 j) (bc j).1 = !((bc j).2))
  | Sum.inr (Sum.inl (b, c)) =>
      decide (bitOf v.1 b = !c)
  | Sum.inr (Sum.inr (j, a)) =>
      decide (v.2 j = a)

/-- The `escapeVarCount d r` rectangles `(escapeRowIn, escapeColIn)` cover `100%` of
`EscapeIdx d r × EscapeIdx d r`. -/
theorem escape_covers (d r : Nat) (u v : EscapeIdx d r) :
    ∃ w : EscapeVar d r, escapeRowIn w u = true ∧ escapeColIn w v = true := by
  by_cases h1 : u.1 = v.1
  · by_cases h2 : ∀ j : Fin r, u.2 j ≠ v.2 j
    · -- All coordinates `j` differ: pick a witness bit `b j` for each `j` (Type-1 rectangle).
      let bc : Fin r → Fin d × Bool := fun j =>
        let b := Classical.choose (exists_bit_diff (h2 j))
        (b, bitOf (u.2 j) b)
      refine ⟨Sum.inl (u.1, bc), ?_, ?_⟩
      · simp [escapeRowIn, bc]
      · simp only [escapeColIn, decide_eq_true_eq]
        refine ⟨h1.symm, fun j => ?_⟩
        have hdiff := Classical.choose_spec (exists_bit_diff (h2 j))
        dsimp only [bc]
        cases hu : bitOf (u.2 j) (Classical.choose (exists_bit_diff (h2 j))) <;>
          cases hv : bitOf (v.2 j) (Classical.choose (exists_bit_diff (h2 j))) <;>
          simp_all
    · -- Some coordinate `j` agrees: covered by Type-2b rectangle.
      push Not at h2
      obtain ⟨j, hj⟩ := h2
      refine ⟨Sum.inr (Sum.inr (j, u.2 j)), ?_, ?_⟩
      · simp [escapeRowIn]
      · simp [escapeColIn, hj]
  · -- First coordinate differs: covered by Type-2a rectangle.
    obtain ⟨b, hdiff⟩ := exists_bit_diff h1
    refine ⟨Sum.inr (Sum.inl (b, bitOf u.1 b)), ?_, ?_⟩
    · simp [escapeRowIn]
    · simp only [escapeColIn, decide_eq_true_eq]
      cases hu : bitOf u.1 b <;> cases hv : bitOf v.1 b <;> simp_all

/-- Explicit `CoverSystem` for `escapeMat F d r` with `escapeVarCount d r` Boolean variables. -/
noncomputable def escapeCoverSystem (d r : Nat) :
    CoverSystem (EscapeIdx d r) (EscapeIdx d r) (escapeVarCount d r) where
  rowIn e u := escapeRowIn (escapeVarEquiv d r e) u
  colIn e v := escapeColIn (escapeVarEquiv d r e) v
  covers u v := by
    obtain ⟨w, hru, hcv⟩ := escape_covers d r u v
    refine ⟨(escapeVarEquiv d r).symm w, ?_, ?_⟩
    · simpa using hru
    · simpa using hcv

/-- Explicit monotone Boolean function `monoEscapeFn d r` on `escapeVarCount d r` variables
compiled from `escapeCoverSystem d r`. -/
noncomputable def monoEscapeFn (d r : Nat) : Assignment (escapeVarCount d r) → Bool :=
  (escapeCoverSystem d r).monoFn

/-- `monoEscapeFn d r` is strictly monotone for all `d, r : Nat`. -/
theorem monoEscapeFn_monotone (d r : Nat) : IsMonotoneFn (monoEscapeFn d r) :=
  (escapeCoverSystem d r).monoFn_monotone

/-- Every positive literal submatrix of `escapeMat F d r` has rank at most `1` over **every**
field `F` (Type-1 rectangles are rank `≤ 1` outer products; Type-2a and Type-2b rectangles are
identically `0`). -/
theorem escapeMat_posLit_rank_le_one (F : Type*) [Field F] (d r : Nat)
    (e : Fin (escapeVarCount d r)) :
    (funcMat (escapeMat F d r) (escapeCoverSystem d r).rowAssign
      (escapeCoverSystem d r).colAssign (litFn e true)).rank ≤ 1 := by
  rw [(escapeCoverSystem d r).funcMat_posLit (escapeMat F d r) e]
  dsimp only [escapeCoverSystem]
  cases hw : escapeVarEquiv d r e with
  | inl p =>
      rcases p with ⟨a, bc⟩
      have hvec : restrictMat (escapeMat F d r) (escapeRowIn (Sum.inl (a, bc)))
          (escapeColIn (Sum.inl (a, bc))) =
          Matrix.vecMulVec
            (fun u => if escapeRowIn (Sum.inl (a, bc)) u then (1 : F) else 0)
            (fun v => if escapeColIn (Sum.inl (a, bc)) v then (1 : F) else 0) := by
        ext u v
        simp only [restrictMat, escapeMat, of_apply, Matrix.vecMulVec_apply]
        cases hru : escapeRowIn (Sum.inl (a, bc)) u with
        | false => simp
        | true =>
            cases hcv : escapeColIn (Sum.inl (a, bc)) v with
            | false => simp
            | true =>
                simp only [Bool.and_self, ↓reduceIte, mul_one]
                simp only [escapeRowIn, escapeColIn, decide_eq_true_eq] at hru hcv
                have hcond : u.1 = v.1 ∧ ∀ j : Fin r, u.2 j ≠ v.2 j := by
                  refine ⟨hru.1.trans hcv.1.symm, fun j heq => ?_⟩
                  have h1 := hru.2 j
                  have h2 := hcv.2 j
                  rw [heq] at h1
                  rw [h1] at h2
                  cases (bc j).2 <;> simp at h2
                simp [hcond]
      rw [hvec]
      exact Matrix.rank_vecMulVec_le _ _
  | inr q =>
      cases q with
      | inl bc =>
          rcases bc with ⟨b, c⟩
          have hzero : restrictMat (escapeMat F d r) (escapeRowIn (Sum.inr (Sum.inl (b, c))))
              (escapeColIn (Sum.inr (Sum.inl (b, c)))) = 0 := by
            ext u v
            simp only [restrictMat, escapeMat, of_apply, Matrix.zero_apply]
            cases hru : escapeRowIn (Sum.inr (Sum.inl (b, c))) u with
            | false => simp
            | true =>
                cases hcv : escapeColIn (Sum.inr (Sum.inl (b, c))) v with
                | false => simp
                | true =>
                    simp only [Bool.and_self, ↓reduceIte]
                    simp only [escapeRowIn, escapeColIn, decide_eq_true_eq] at hru hcv
                    have hne : u.1 ≠ v.1 := by
                      intro heq
                      rw [heq] at hru
                      rw [hru] at hcv
                      cases c <;> simp at hcv
                    simp [hne]
          rw [hzero, Matrix.rank_zero]
          exact Nat.zero_le 1
      | inr ja =>
          rcases ja with ⟨j, a⟩
          have hzero : restrictMat (escapeMat F d r) (escapeRowIn (Sum.inr (Sum.inr (j, a))))
              (escapeColIn (Sum.inr (Sum.inr (j, a)))) = 0 := by
            ext u v
            simp only [restrictMat, escapeMat, of_apply, Matrix.zero_apply]
            cases hru : escapeRowIn (Sum.inr (Sum.inr (j, a))) u with
            | false => simp
            | true =>
                cases hcv : escapeColIn (Sum.inr (Sum.inr (j, a))) v with
                | false => simp
                | true =>
                    simp only [Bool.and_self, ↓reduceIte]
                    simp only [escapeRowIn, escapeColIn, decide_eq_true_eq] at hru hcv
                    have hnot : ¬∀ k : Fin r, u.2 k ≠ v.2 k := fun hall =>
                      hall j (hru.trans hcv.symm)
                    simp [hnot]
          rw [hzero, Matrix.rank_zero]
          exact Nat.zero_le 1

/-- Uniform ceiling `maxPosLitRank (escapeMat F d r) ≤ 1` over **every** field `F`. -/
theorem escapeMat_maxPosLitRank_le_one (F : Type*) [Field F] (d r : Nat) :
    maxPosLitRank (escapeMat F d r) (escapeCoverSystem d r).rowAssign
      (escapeCoverSystem d r).colAssign ≤ 1 :=
  maxPosLitRank_le_of_forall _ _ _ fun e => escapeMat_posLit_rank_le_one F d r e

/-! ### Characteristic-Free Global Rank Lower Bound `2 ^ d * (2 ^ d - 1) ^ r ≤ rank(escapeMat)` -/

/-- Index type `Fin (2 ^ d) × (Fin r → Fin (2 ^ d - 1))` of the explicit linearly independent
family inside the column space of `escapeMat F d r`. -/
abbrev CoreIdx (d r : Nat) : Type := Fin (2 ^ d) × (Fin r → Fin (2 ^ d - 1))

/-- Exact cardinality `Fintype.card (CoreIdx d r) = 2 ^ d * (2 ^ d - 1) ^ r`. -/
theorem card_coreIdx (d r : Nat) : Fintype.card (CoreIdx d r) = 2 ^ d * (2 ^ d - 1) ^ r := by
  simp [CoreIdx]

/-- Last index `2 ^ d - 1` inside `Fin (2 ^ d)` for `1 ≤ d`. -/
def lastFin {d : Nat} (_hd : 1 ≤ d) : Fin (2 ^ d) :=
  ⟨2 ^ d - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩

/-- Embed `Fin (2 ^ d - 1)` into `Fin (2 ^ d)` (strictly below `lastFin hd`). -/
def castCoreFin {d : Nat} (x : Fin (2 ^ d - 1)) : Fin (2 ^ d) :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.sub_le _ _)⟩

/-- Every embedded core coordinate is strictly distinct from `lastFin hd`. -/
theorem castCoreFin_ne_lastFin {d : Nat} (hd : 1 ≤ d) (x : Fin (2 ^ d - 1)) :
    castCoreFin x ≠ lastFin hd := by
  intro h
  have hv := congrArg Fin.val h
  simp only [castCoreFin, lastFin] at hv
  exact Nat.ne_of_lt x.isLt hv

/-- Embed `CoreIdx d r` into `EscapeIdx d r`. -/
def embedCore {d r : Nat} (c : CoreIdx d r) : EscapeIdx d r :=
  (c.1, fun j => castCoreFin (c.2 j))

/-- Single-coordinate linear combination coefficient for `escapeMat`: `+1` at `lastFin hd`,
`-1` at `castCoreFin s`, and `0` elsewhere. -/
def coordCoef (F : Type*) [Ring F] {d : Nat} (hd : 1 ≤ d)
    (s : Fin (2 ^ d - 1)) (x : Fin (2 ^ d)) : F :=
  if x = lastFin hd then 1 else if x = castCoreFin s then -1 else 0

/-- Key 1D cancellation identity: summing `coordCoef` over all `x ≠ castCoreFin u` gives `1`
if `u = s` and `0` if `u ≠ s`, unconditionally over **every** ring `F`. -/
theorem sum_coordCoef_ne (F : Type*) [Ring F] {d : Nat} (hd : 1 ≤ d)
    (u s : Fin (2 ^ d - 1)) :
    (∑ x : Fin (2 ^ d), if castCoreFin u ≠ x then coordCoef F hd s x else 0) =
      if u = s then (1 : F) else 0 := by
  have hlast_ne_u : castCoreFin u ≠ lastFin hd := castCoreFin_ne_lastFin hd u
  have hlast_ne_s : lastFin hd ≠ castCoreFin s := (castCoreFin_ne_lastFin hd s).symm
  have hsplit : ∀ x : Fin (2 ^ d),
      (if castCoreFin u ≠ x then coordCoef F hd s x else 0) =
        (if x = lastFin hd then (1 : F) else 0) +
        (if x = castCoreFin s then (if u = s then (0 : F) else -1) else 0) := by
    intro x
    by_cases hxl : x = lastFin hd
    · subst hxl
      simp [coordCoef, hlast_ne_u, hlast_ne_s]
    · by_cases hxs : x = castCoreFin s
      · subst hxs
        have hne : castCoreFin u ≠ castCoreFin s ↔ u ≠ s := by
          constructor
          · intro h heq; subst heq; exact h rfl
          · intro h heq; exact h (Fin.ext (congrArg (Fin.val : Fin (2 ^ d) → Nat) heq))
        by_cases hus : u = s
        · subst hus; simp [coordCoef, hxl]
        · have hcu : castCoreFin u ≠ castCoreFin s := hne.mpr hus
          simp [coordCoef, hxl, hcu, hus]
      · simp [coordCoef, hxl, hxs]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hus : u = s <;> simp [hus]

/-- Column-combination vector `coefVec F hd c : EscapeIdx d r → F` for each `c : CoreIdx d r`. -/
def coefVec (F : Type*) [CommRing F] {d r : Nat} (hd : 1 ≤ d) (c : CoreIdx d r) :
    EscapeIdx d r → F :=
  fun v => if v.1 = c.1 then ∏ j : Fin r, coordCoef F hd (c.2 j) (v.2 j) else 0

/-- **Exact Identity Submatrix Property (`escapeMat_mulVec_coefVec_embedCore`):**
Over **every** commutative ring `F`, applying `escapeMat F d r` to `coefVec F hd c` and
evaluating at `embedCore c'` yields the Kronecker delta `if c' = c then 1 else 0`. -/
theorem escapeMat_mulVec_coefVec_embedCore (F : Type*) [CommRing F] {d r : Nat} (hd : 1 ≤ d)
    (c c' : CoreIdx d r) :
    (escapeMat F d r).mulVecLin (coefVec F hd c) (embedCore c') =
      if c' = c then 1 else 0 := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, escapeMat, of_apply,
    coefVec, embedCore]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ v₀ : Fin (2 ^ d),
      (∑ v : Fin r → Fin (2 ^ d),
        (if c'.1 = v₀ ∧ ∀ j : Fin r, castCoreFin (c'.2 j) ≠ v j then (1 : F) else 0) *
          (if v₀ = c.1 then ∏ j : Fin r, coordCoef F hd (c.2 j) (v j) else 0)) =
      if v₀ = c.1 then
        if c'.1 = c.1 then
          ∑ v : Fin r → Fin (2 ^ d),
            ∏ j : Fin r, if castCoreFin (c'.2 j) ≠ v j then coordCoef F hd (c.2 j) (v j) else 0
        else 0
      else 0 := by
    intro v₀
    by_cases hv0 : v₀ = c.1
    · subst hv0
      simp only [↓reduceIte]
      by_cases hc1 : c'.1 = c.1
      · simp only [hc1, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hall
        · rw [one_mul]
          exact Finset.prod_congr rfl fun j _ => by simp [hall j]
        · rw [zero_mul]
          push Not at hall
          obtain ⟨j, hj⟩ := hall
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      · simp [hc1]
    · simp [hv0]
  simp_rw [hrow, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hc1 : c'.1 = c.1
  · simp only [hc1, ↓reduceIte]
    rw [(Fintype.prod_sum (fun (j : Fin r) (x : Fin (2 ^ d)) =>
      if castCoreFin (c'.2 j) ≠ x then coordCoef F hd (c.2 j) x else 0)).symm]
    simp_rw [sum_coordCoef_ne F hd]
    by_cases hc2 : c'.2 = c.2
    · have hceq : c' = c := Prod.ext hc1 hc2
      simp only [hc2, ↓reduceIte, hceq, Finset.prod_const_one]
    · have hcne : c' ≠ c := fun h => hc2 (congrArg Prod.snd h)
      have hex : ∃ j : Fin r, c'.2 j ≠ c.2 j := by
        by_contra hall
        push Not at hall
        exact hc2 (funext hall)
      obtain ⟨j, hj⟩ := hex
      simp only [hcne, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · have hcne : c' ≠ c := fun h => hc1 (congrArg Prod.fst h)
    simp [hc1, hcne]

/-- **Characteristic-Free Global Rank Lower Bound (`escapeMat_rank_ge`):**
Over **every** field `F` and for all `d ≥ 1`, `r : Nat`:
`2 ^ d * (2 ^ d - 1) ^ r ≤ (escapeMat F d r).rank`. -/
theorem escapeMat_rank_ge (F : Type*) [Field F] {d : Nat} (hd : 1 ≤ d) (r : Nat) :
    2 ^ d * (2 ^ d - 1) ^ r ≤ (escapeMat F d r).rank := by
  let vecs : CoreIdx d r → LinearMap.range (escapeMat F d r).mulVecLin :=
    fun c => ⟨(escapeMat F d r).mulVecLin (coefVec F hd c), ⟨coefVec F hd c, rfl⟩⟩
  have hli : LinearIndependent F vecs := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum c'
    have hval : (∑ c : CoreIdx d r, g c • (vecs c).1) (embedCore c') = 0 := by
      have h1 : (∑ c : CoreIdx d r, g c • vecs c).1 = 0 := congrArg Subtype.val hsum
      have h2 : (∑ c : CoreIdx d r, g c • vecs c).1 =
          ∑ c : CoreIdx d r, g c • (vecs c).1 := by
        simp [AddSubmonoidClass.coe_finsetSum]
      rw [← h2, h1]; rfl
    rw [Finset.sum_apply] at hval
    simp only [Pi.smul_apply, smul_eq_mul, vecs, escapeMat_mulVec_coefVec_embedCore F hd] at hval
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hval
    exact hval
  have hcard := hli.fintype_card_le_finrank
  rw [card_coreIdx] at hcard
  exact hcard

/-! ## Section 3: Concrete Escape, Super-Polynomial Monotone LBs, & Negated-Literal Blowup -/

/-- **Concrete Monotone Escape from Razborov's `4n` Non-Monotone Barrier
(`monotone_escapes_razborov_4n_barrier_concrete`):**
At `d = 6, r = 1` (`N = escapeVarCount 6 1 = 844` variables), over **every** field `F`,
`monoEscapeFn 6 1` is monotone, `maxPosLitRank (escapeMat F 6 1) ≤ 1`, and
`4 * N < 4032 ≤ (escapeMat F 6 1).rank`, so every `MonoFormula 844` computing `monoEscapeFn 6 1`
has leaf size `≥ 4032 > 4 * 844`. -/
theorem monotone_escapes_razborov_4n_barrier_concrete (F : Type*) [Field F] :
    IsMonotoneFn (monoEscapeFn 6 1) ∧
    escapeVarCount 6 1 = 844 ∧
    maxPosLitRank (escapeMat F 6 1) (escapeCoverSystem 6 1).rowAssign
      (escapeCoverSystem 6 1).colAssign ≤ 1 ∧
    4 * escapeVarCount 6 1 < (escapeMat F 6 1).rank ∧
    ∀ φ : MonoFormula (escapeVarCount 6 1), ComputesMonoFormula φ (monoEscapeFn 6 1) →
      4 * escapeVarCount 6 1 < monoLeafSize φ := by
  have hN : escapeVarCount 6 1 = 844 := by decide
  have hr : 4032 ≤ (escapeMat F 6 1).rank := by
    have h := escapeMat_rank_ge F (d := 6) (by decide) 1
    simpa using h
  have hpos := escapeMat_maxPosLitRank_le_one F 6 1
  have hgt : 4 * escapeVarCount 6 1 < (escapeMat F 6 1).rank := by omega
  refine ⟨monoEscapeFn_monotone 6 1, hN, hpos, hgt, fun φ hφ => ?_⟩
  have hlb := razborov_monotone_matrix_rank_lb (escapeMat F 6 1)
    (escapeCoverSystem 6 1).rowAssign (escapeCoverSystem 6 1).colAssign φ hφ
    (escapeCoverSystem 6 1).monoFn_rowAssign (escapeCoverSystem 6 1).monoFn_colAssign
  have h1 : (escapeMat F 6 1).rank ≤ monoLeafSize φ * 1 :=
    hlb.trans (Nat.mul_le_mul_left _ hpos)
  omega

/-- Elementary exponential-vs-quadratic dominance: `b * (b + 4) < 2 ^ b` for all `b ≥ 6`. -/
private theorem quad_lt_two_pow {b : Nat} (hb : 6 ≤ b) : b * (b + 4) < 2 ^ b := by
  induction b with
  | zero => omega
  | succ m ih =>
      by_cases hm : m < 6
      · have hm5 : m = 5 := by omega
        subst hm5; decide
      · have hm6 : 6 ≤ m := by omega
        have hih := ih hm6
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        have hstep : (m + 1) * (m + 1 + 4) ≤ 2 * (m * (m + 4)) := by nlinarith
        omega

/-- Elementary super-polynomial arithmetic domination for the diagonal family `r = d`:
for every `C, k : Nat`, setting `b := C + k + 6` and `d := 2 ^ b`, we have `1 ≤ d` and
`C * (escapeVarCount d d + 2) ^ k < 2 ^ d * (2 ^ d - 1) ^ d`. -/
theorem escape_superpoly_arith (C k : Nat) :
    let d := 2 ^ (C + k + 6)
    1 ≤ d ∧ C * (escapeVarCount d d + 2) ^ k < 2 ^ d * (2 ^ d - 1) ^ d := by
  set b := C + k + 6
  set d := 2 ^ b
  have hb6 : 6 ≤ b := by omega
  have hd2 : 2 ≤ d := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hd1 : 1 ≤ d := by omega
  refine ⟨hd1, ?_⟩
  -- Lower bound: `2 ^ (d * d) ≤ 2 ^ d * (2 ^ d - 1) ^ d`.
  have hhalf : 2 ^ (d - 1) ≤ 2 ^ d - 1 := by
    have hpow : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
      have hsucc : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hsucc]
      rw [Nat.pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ (d - 1) := Nat.pow_pos (by decide)
    omega
  have hrank_lb : 2 ^ (d * d) ≤ 2 ^ d * (2 ^ d - 1) ^ d := by
    calc 2 ^ (d * d)
        = 2 ^ (d + (d - 1) * d) := by
            congr 1
            have hsucc : d = (d - 1) + 1 := by omega
            calc d * d = ((d - 1) + 1) * d := congrArg (· * d) hsucc
              _ = d + (d - 1) * d := by ring
      _ = 2 ^ d * 2 ^ ((d - 1) * d) := Nat.pow_add 2 d ((d - 1) * d)
      _ = 2 ^ d * (2 ^ (d - 1)) ^ d := by rw [Nat.pow_mul]
      _ ≤ 2 ^ d * (2 ^ d - 1) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhalf d)
  -- Upper bound: `escapeVarCount d d + 2 ≤ (16 * d) ^ d = 2 ^ ((b + 4) * d)`.
  have h16d : 16 * d = 2 ^ (b + 4) := by
    dsimp only [d]
    rw [show 16 = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_comm]
  have hterm1 : d * 2 ^ d ≤ 2 ^ d * (2 * d) ^ d := by
    have hle : d ≤ (2 * d) ^ d :=
      (Nat.le_mul_of_pos_left d (by decide : 0 < 2)).trans
        (Nat.le_self_pow (by omega : d ≠ 0) (2 * d))
    rw [Nat.mul_comm d (2 ^ d)]
    exact Nat.mul_le_mul_left _ hle
  have hterm2 : 2 * d + 2 ≤ 2 ^ d * (2 * d) ^ d := by
    have h1 : 2 * d ≤ (2 * d) ^ d := Nat.le_self_pow (by omega : d ≠ 0) (2 * d)
    have h2 : 2 ≤ 2 ^ d := by
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
      simpa using this
    have h3 : 2 * d + 2 ≤ 2 * (2 * d) := by omega
    calc 2 * d + 2 ≤ 2 * (2 * d) := h3
      _ ≤ 2 ^ d * (2 * d) ^ d := Nat.mul_le_mul h2 h1
  have hN_le : escapeVarCount d d + 2 ≤ 2 ^ ((b + 4) * d) := by
    have hsum : escapeVarCount d d + 2 ≤ 3 * (2 ^ d * (2 * d) ^ d) := by
      unfold escapeVarCount; omega
    have h3_le : 3 ≤ 4 ^ d := by
      have : 4 ^ 1 ≤ 4 ^ d := Nat.pow_le_pow_right (by decide) hd1
      omega
    calc escapeVarCount d d + 2
        ≤ 3 * (2 ^ d * (2 * d) ^ d) := hsum
      _ ≤ 4 ^ d * (2 ^ d * (2 * d) ^ d) := Nat.mul_le_mul_right _ h3_le
      _ = (4 * 2 * (2 * d)) ^ d := by rw [← Nat.mul_assoc, ← Nat.mul_pow, ← Nat.mul_pow]
      _ = (16 * d) ^ d := by congr 1; ring
      _ = (2 ^ (b + 4)) ^ d := by rw [h16d]
      _ = 2 ^ ((b + 4) * d) := by rw [← Nat.pow_mul]
  -- Combine with `C ≤ 2 ^ b` and `b + k * (b + 4) * d < d * d`.
  have hC_le : C < 2 ^ b := by
    have hlt : b < 2 ^ b := Nat.lt_two_pow_self
    omega
  have hexp_lt : b + k * ((b + 4) * d) < d * d := by
    have hq := quad_lt_two_pow hb6
    have hkb : k + 1 ≤ b := by omega
    have h1 : b + k * ((b + 4) * d) ≤ (k + 1) * (b + 4) * d := by
      have : b ≤ (b + 4) * d := by nlinarith
      nlinarith
    have h2 : (k + 1) * (b + 4) * d ≤ b * (b + 4) * d :=
      Nat.mul_le_mul_right d (Nat.mul_le_mul_right (b + 4) hkb)
    have h3 : b * (b + 4) * d < d * d := by
      have hdpos : 0 < d := by omega
      exact Nat.mul_lt_mul_of_pos_right hq hdpos
    omega
  calc C * (escapeVarCount d d + 2) ^ k
      ≤ C * (2 ^ ((b + 4) * d)) ^ k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hN_le k)
    _ = C * 2 ^ (((b + 4) * d) * k) := by rw [← Nat.pow_mul]
    _ = C * 2 ^ (k * ((b + 4) * d)) := by rw [Nat.mul_comm ((b + 4) * d) k]
    _ < 2 ^ b * 2 ^ (k * ((b + 4) * d)) :=
        Nat.mul_lt_mul_of_pos_right hC_le (Nat.pow_pos (by decide))
    _ = 2 ^ (b + k * ((b + 4) * d)) := (Nat.pow_add 2 b _).symm
    _ < 2 ^ (d * d) := Nat.pow_lt_pow_right (by decide) hexp_lt
    _ ≤ 2 ^ d * (2 ^ d - 1) ^ d := hrank_lb

/-- **Super-Polynomial Monotone Formula Lower Bound via Razborov's Matrix-Rank Method
(`monotone_superpoly_formula_lb_via_matrix_rank`):**
Over **every** field `F`, for every constant `C` and polynomial degree `k`, at `d = 2^(C + k + 6)`
(`N = escapeVarCount d d`), the explicit monotone Boolean function `monoEscapeFn d d` satisfies:
- `IsMonotoneFn (monoEscapeFn d d)`,
- `maxPosLitRank (escapeMat F d d) ≤ 1`,
- `C * (N + 2) ^ k < (escapeMat F d d).rank`, and
- **every** `MonoFormula N` computing `monoEscapeFn d d` has `C * (N + 2) ^ k < monoLeafSize φ`. -/
theorem monotone_superpoly_formula_lb_via_matrix_rank (F : Type*) [Field F] (C k : Nat) :
    let d := 2 ^ (C + k + 6)
    let N := escapeVarCount d d
    IsMonotoneFn (monoEscapeFn d d) ∧
    maxPosLitRank (escapeMat F d d) (escapeCoverSystem d d).rowAssign
      (escapeCoverSystem d d).colAssign ≤ 1 ∧
    C * (N + 2) ^ k < (escapeMat F d d).rank ∧
    ∀ φ : MonoFormula N, ComputesMonoFormula φ (monoEscapeFn d d) →
      C * (N + 2) ^ k < monoLeafSize φ := by
  dsimp only
  set d := 2 ^ (C + k + 6)
  have ⟨hd1, harith⟩ := escape_superpoly_arith C k
  have hrank := escapeMat_rank_ge F hd1 d
  have hpos := escapeMat_maxPosLitRank_le_one F d d
  have hgt : C * (escapeVarCount d d + 2) ^ k < (escapeMat F d d).rank :=
    Nat.lt_of_lt_of_le harith hrank
  refine ⟨monoEscapeFn_monotone d d, hpos, hgt, fun φ hφ => ?_⟩
  have hlb := razborov_monotone_matrix_rank_lb (escapeMat F d d)
    (escapeCoverSystem d d).rowAssign (escapeCoverSystem d d).colAssign φ hφ
    (escapeCoverSystem d d).monoFn_rowAssign (escapeCoverSystem d d).monoFn_colAssign
  have h1 : (escapeMat F d d).rank ≤ monoLeafSize φ * 1 :=
    hlb.trans (Nat.mul_le_mul_left _ hpos)
  omega

/-- **Super-Polynomial Monotone Span-Program Lower Bound (`monotone_superpoly_span_cover_lb`):**
Over **every** field `F` and for every `C, k : Nat`, at `d = 2^(C + k + 6)` every
`MonoSpanCover F` for `escapeCoverSystem d d` has size strictly exceeding
`C * (escapeVarCount d d + 2) ^ k`. -/
theorem monotone_superpoly_span_cover_lb (F : Type*) [Field F] (C k : Nat) :
    let d := 2 ^ (C + k + 6)
    ∀ S : MonoSpanCover F (escapeCoverSystem d d).rowAssign (escapeCoverSystem d d).colAssign,
      C * (escapeVarCount d d + 2) ^ k < S.size := by
  dsimp only
  set d := 2 ^ (C + k + 6)
  intro S
  have ⟨hd1, harith⟩ := escape_superpoly_arith C k
  have harith' : C * (escapeVarCount d d + 2) ^ k < 2 ^ d * (2 ^ d - 1) ^ d := harith
  have hrank : 2 ^ d * (2 ^ d - 1) ^ d ≤ (escapeMat F d d).rank := escapeMat_rank_ge F hd1 d
  have hpos := escapeMat_maxPosLitRank_le_one F d d
  have hlb := razborov_monotone_span_cover_lb (escapeMat F d d)
    (escapeCoverSystem d d).rowAssign (escapeCoverSystem d d).colAssign S
  have h1 : (escapeMat F d d).rank ≤ S.size * 1 :=
    hlb.trans (Nat.mul_le_mul_left _ hpos)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le harith' hrank) (by simpa [Nat.mul_one] using h1)

/-- **Negated-Literal Blowup Dichotomy (`monotone_escape_forces_negated_literal_blowup`):**
Direct confrontation between Razborov's non-monotone `4n` barrier (`RazborovLinearBarrierTheorem`)
and the monotone super-polynomial escape on the **exact same** matrix `escapeMat F d d`:
over **every** field `F` and for every `C, k : Nat`, at `d = 2^(4 * C + k + 7)` (`N = escapeVarCount d d`):
1. Every positive literal submatrix has rank `≤ 1`,
2. Yet there **necessarily exists** a variable `e : Fin N` whose **negated literal** submatrix
   `funcMat (escapeMat F d d) πU πV (litFn e false)` has super-polynomial rank
   `> C * (N + 2) ^ k`! -/
theorem monotone_escape_forces_negated_literal_blowup (F : Type*) [Field F] (C k : Nat) :
    let d := 2 ^ ((4 * C + 4) + (k + 1) + 6)
    let N := escapeVarCount d d
    let A := escapeMat F d d
    let πU := (escapeCoverSystem d d).rowAssign
    let πV := (escapeCoverSystem d d).colAssign
    (∀ e : Fin N, (funcMat A πU πV (litFn e true)).rank ≤ 1) ∧
    (∃ e : Fin N, C * (N + 2) ^ k < (funcMat A πU πV (litFn e false)).rank) := by
  dsimp only
  set C' := 4 * C + 4
  set k' := k + 1
  set d := 2 ^ (C' + k' + 6)
  set N := escapeVarCount d d
  set A := escapeMat F d d
  set πU := (escapeCoverSystem d d).rowAssign
  set πV := (escapeCoverSystem d d).colAssign
  refine ⟨fun e => escapeMat_posLit_rank_le_one F d d e, ?_⟩
  have ⟨hd1, harith⟩ := escape_superpoly_arith C' k'
  have harith' : C' * (N + 2) ^ k' < 2 ^ d * (2 ^ d - 1) ^ d := harith
  have hrank : 2 ^ d * (2 ^ d - 1) ^ d ≤ A.rank := escapeMat_rank_ge F hd1 d
  have hbar : A.rank ≤ 4 * N * maxLitRank A πU πV :=
    razborov_1990_matrix_rank_barrier A πU πV
      (escapeCoverSystem d d).monoFn_rowAssign (escapeCoverSystem d d).monoFn_colAssign
  have hNpos : 1 ≤ N := by
    have : 2 * d ≤ escapeVarCount d d := by unfold escapeVarCount; omega
    omega
  -- Show `4 * N * (C * (N + 2) ^ k + 1) ≤ C' * (N + 2) ^ k' < A.rank ≤ 4 * N * maxLitRank`.
  have hmul_bound : 4 * N * (C * (N + 2) ^ k + 1) ≤ C' * (N + 2) ^ k' := by
    have hpow : (N + 2) ^ k' = (N + 2) * (N + 2) ^ k := by
      rw [show k' = k + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hN_le : N ≤ N + 2 := Nat.le_add_right N 2
    have h1 : 1 ≤ (N + 2) ^ k := Nat.pow_pos (by omega)
    calc 4 * N * (C * (N + 2) ^ k + 1)
        ≤ 4 * (N + 2) * (C * (N + 2) ^ k + (N + 2) ^ k) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hN_le) (Nat.add_le_add_left h1 _)
      _ = (4 * C + 4) * ((N + 2) * (N + 2) ^ k) := by ring
  have hmax_gt : C * (N + 2) ^ k + 1 < maxLitRank A πU πV := by
    have hlt : 4 * N * (C * (N + 2) ^ k + 1) < 4 * N * maxLitRank A πU πV := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  -- Since `maxLitRank > 1` and all positive literals have rank `≤ 1`, some negated literal achieves it.
  by_contra hno
  push Not at hno
  have hall : ∀ (e : Fin N) (pos : Bool),
      (funcMat A πU πV (litFn e pos)).rank ≤ C * (N + 2) ^ k + 1 := by
    intro e pos
    cases pos with
    | true =>
        have hpos1 : (funcMat A πU πV (litFn e true)).rank ≤ 1 :=
          escapeMat_posLit_rank_le_one F d d e
        omega
    | false =>
        have hneg : (funcMat A πU πV (litFn e false)).rank ≤ C * (N + 2) ^ k := hno e
        omega
  have hle := maxLitRank_le_of_forall A πU πV hall
  omega

end PNP.RazborovMonotoneMatrixRankLB
