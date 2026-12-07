/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKRSTFNPBlackBoxAndMonotoneSeps
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Monotone Span Programs, the Karchmer–Wigderson Relation, and the Rank Measure

This module develops the basic theory of monotone span programs over an arbitrary field `F`. The
program type is `MonotoneSpanProgram F n` from `PNP.GKRSTFNPBlackBoxAndMonotoneSeps`: a matrix
whose rows are labelled by input variables, together with a target vector. A program accepts `u`
when the target is a linear combination of the rows whose labels `u` sets to `true`. Its size is
the number of rows. The module proves the two facts that turn rank bounds into lower bounds for
monotone span programs and monotone formulas.

1. **The Karchmer–Wigderson relation (Section 1).** `KWRel f x y i` says that coordinate `i`
   answers the monotone game on a `1`-input `x` and a `0`-input `y`: `x i = true` and
   `y i = false`. For monotone `f` the relation is total (`kwRel_total`).
2. **Span and dual characterizations (Section 2).** Acceptance is membership of the target in the
   span of the active rows (`mspAccepts_iff_mem_span`). Rejection is witnessed by a vector `ψ`
   with `⟨target, ψ⟩ = 1` that is orthogonal to every active row (`not_mspAccepts_iff_dual`).
3. **The rank measure (Section 3).** Let `A` be a matrix whose rows are indexed by `1`-inputs and
   whose columns are indexed by `0`-inputs. Let `A_i` be the `KW` restriction that keeps the entry
   `A x y` only when `i` answers the game on `(x, y)`. Then every program accepting the row inputs
   and rejecting the column inputs satisfies `rank A ≤ ∑_r rank A_{label r}`
   (`rank_le_sum_kwRestrict`). In particular `rank A ≤ size * max_i rank A_i`
   (`rank_le_size_mul_of_computes`). This is the rank measure of Razborov, in the form used by Gál
   and by Robere, Pitassi, Rossman, and Cook. The proof writes `A` as a sum, over the rows `r` of
   the program, of diagonal rescalings of `A_{label r}`.
4. **Monotone formulas (Section 4).** A monotone formula with `L` variable leaves is simulated by a
   monotone span program with at most `L` rows over every field (`formula_to_msp`). The programs
   of the two subformulas are glued along a distinguished target column (`orProg`, `andProg`).
   Hence span program lower bounds are formula lower bounds (`formula_lb_of_msp_lb`), and the rank
   measure bounds formula size (`rank_le_varLeaves_mul`) and depth (`rank_le_two_pow_depth_mul`).

## References

- Mauricio Karchmer and Avi Wigderson, *On span programs*, Proceedings of the 8th Annual Structure
  in Complexity Theory Conference (1993), 102–111, `doi:10.1109/SCT.1993.336536`.
- Alexander A. Razborov, *Applications of matrix methods to the theory of lower bounds in
  computational complexity*, Combinatorica 10(1):81–93, 1990, `doi:10.1007/BF02122698`.
- Anna Gál, *A characterization of span program size and improved lower bounds for monotone span
  programs*, Computational Complexity 10(4):277–296, 2001, `doi:10.1007/s000370100001`.
- Robert Robere, Toniann Pitassi, Benjamin Rossman, and Stephen A. Cook, *Exponential lower bounds
  for monotone span programs*, FOCS 2016, 406–415, `doi:10.1109/focs.2016.51`.
-/

namespace PNP.MonotoneSpanProgramAndKWCore

open PNP.FiniteSearch
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps (MonotoneSpanProgram mspAccepts mspRejects_of_dual
  mspAccepts_monotone)

/-! ## Section 1: Monotone functions and the Karchmer–Wigderson relation -/

section KW

variable {n : Nat}

/-- A Boolean function `f` on `n` inputs is **monotone** when raising input bits from `false` to
`true` never turns an accepted input into a rejected one. -/
def IsMonotoneFn (f : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, (∀ i, x i = true → y i = true) → f x = true → f y = true

/-- The **monotone Karchmer–Wigderson relation** `KW_f`: Alice holds `x` with `f x = true`, Bob
holds `y` with `f y = false`, and a valid answer is a coordinate `i` with `x i = true` and
`y i = false`. -/
def KWRel (f : Assignment n → Bool) (x y : Assignment n) (i : Fin n) : Prop :=
  f x = true ∧ f y = false ∧ x i = true ∧ y i = false

/-- The monotone `KW_f` relation is total: for a monotone `f`, every pair of a `1`-input and a
`0`-input has an answer. Otherwise `x ≤ y` coordinatewise and monotonicity forces `f y = true`. -/
theorem kwRel_total {f : Assignment n → Bool} (hf : IsMonotoneFn f) {x y : Assignment n}
    (hx : f x = true) (hy : f y = false) : ∃ i, KWRel f x y i := by
  by_contra h
  have hle : ∀ i, x i = true → y i = true := by
    intro i hi
    by_contra hyi
    exact h ⟨i, hx, hy, hi, by simpa using hyi⟩
  have := hf x y hle hx
  rw [hy] at this
  exact Bool.false_ne_true this

end KW

/-! ## Section 2: Span and dual characterizations of acceptance -/

section Span

variable {F : Type} [Field F] {n : Nat}

/-- The set of rows of `P` whose input label is set to `true` by `u`. -/
def activeRows (P : MonotoneSpanProgram F n) (u : Assignment n) : Set (Fin P.cols → F) :=
  (fun i => P.mat i) '' {i | u (P.label i) = true}

/-- A monotone span program accepts `u` exactly when its target lies in the `F`-linear span of the
rows active on `u`. -/
theorem mspAccepts_iff_mem_span (P : MonotoneSpanProgram F n) (u : Assignment n) :
    mspAccepts P u ↔ P.target ∈ Submodule.span F (activeRows P u) := by
  constructor
  · rintro ⟨c, hsupp, hsum⟩
    have htgt : P.target = ∑ i : Fin P.rows, c i • P.mat i := by
      funext k
      rw [← hsum k, Finset.sum_apply]
      rfl
    rw [htgt]
    refine Submodule.sum_mem _ fun i _ => ?_
    cases hu : u (P.label i) with
    | false => rw [hsupp i hu, zero_smul]; exact Submodule.zero_mem _
    | true => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hu, rfl⟩)
  · intro hmem
    obtain ⟨l, hl, hlc⟩ := (Finsupp.mem_span_image_iff_linearCombination F).mp hmem
    refine ⟨fun i => l i, fun i hi => ?_, fun k => ?_⟩
    · by_contra hne
      have : i ∈ (l.support : Set (Fin P.rows)) := by simpa using hne
      have := hl this
      simp [hi] at this
    · rw [← hlc, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp [Finset.sum_apply]

/-- Every linear functional on `Fin c → F` is the dot product with its values on the standard
basis vectors. -/
private theorem dual_apply_eq_dot {c : Nat} (f : Module.Dual F (Fin c → F)) (v : Fin c → F) :
    f v = ∑ k : Fin c, v k * f (Pi.single k 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ f v]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- **Dual rejection certificate.** If a monotone span program rejects `u`, there is a vector `ψ`
with `⟨target, ψ⟩ = 1` that is orthogonal to every row active on `u`. -/
theorem exists_dual_of_not_mspAccepts (P : MonotoneSpanProgram F n) (u : Assignment n)
    (h : ¬ mspAccepts P u) :
    ∃ ψ : Fin P.cols → F, (∑ k, P.target k * ψ k) = 1 ∧
      ∀ i, u (P.label i) = true → (∑ k, P.mat i k * ψ k) = 0 := by
  rw [mspAccepts_iff_mem_span] at h
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨fun k => (f P.target)⁻¹ * f (Pi.single k 1), ?_, fun i hi => ?_⟩
  · have : (∑ k, P.target k * ((f P.target)⁻¹ * f (Pi.single k 1))) =
        (f P.target)⁻¹ * f P.target := by
      rw [dual_apply_eq_dot f P.target, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, inv_mul_cancel₀ hf]
  · have hmem : f (P.mat i) ∈ (Submodule.span F (activeRows P u)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, hi, rfl⟩)
    rw [hmap, Submodule.mem_bot] at hmem
    have : (∑ k, P.mat i k * ((f P.target)⁻¹ * f (Pi.single k 1))) =
        (f P.target)⁻¹ * f (P.mat i) := by
      rw [dual_apply_eq_dot f (P.mat i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hmem, mul_zero]

/-- **Duality for monotone span programs.** `P` rejects `u` exactly when some vector has inner
product `1` with the target and is orthogonal to every row active on `u`. -/
theorem not_mspAccepts_iff_dual (P : MonotoneSpanProgram F n) (u : Assignment n) :
    ¬ mspAccepts P u ↔ ∃ ψ : Fin P.cols → F, (∑ k, P.target k * ψ k) = 1 ∧
      ∀ i, u (P.label i) = true → (∑ k, P.mat i k * ψ k) = 0 := by
  refine ⟨exists_dual_of_not_mspAccepts P u, fun ⟨ψ, h1, h0⟩ => ?_⟩
  exact mspRejects_of_dual P u ψ (by rw [h1]; exact one_ne_zero) h0

end Span

/-! ## Section 3: The rank measure lower bound for monotone span programs -/

section Rank

variable {F : Type} [Field F] {n : Nat}

/-- Matrix rank is subadditive: `rank (A + B) ≤ rank A + rank B`. -/
theorem matrix_rank_add_le {m k : Type} [Fintype m] [Fintype k] (A B : Matrix m k F) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank F (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank F
          ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin : Submodule F (m → F)) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

/-- Matrix rank is subadditive over finite sums. -/
theorem matrix_rank_sum_le {m k ι : Type} [Fintype m] [Fintype k] (s : Finset ι)
    (M : ι → Matrix m k F) : (∑ r ∈ s, M r).rank ≤ ∑ r ∈ s, (M r).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Scaling the rows and columns of a matrix by diagonal matrices cannot increase its rank. -/
theorem rank_diagonal_mul_mul_diagonal_le {m k : Type} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] (a : m → F) (B : Matrix m k F) (b : k → F) :
    (Matrix.diagonal a * B * Matrix.diagonal b).rank ≤ B.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The **`KW` restriction** `A_i` of a matrix `A` whose rows are indexed by `1`-inputs `xs x` and
whose columns are indexed by `0`-inputs `ys y`: it keeps the entry `A x y` when coordinate `i`
answers the Karchmer–Wigderson game on `(xs x, ys y)` (that is, `xs x i = true` and
`ys y i = false`) and is zero elsewhere. -/
def kwRestrict {X Y : Type} (xs : X → Assignment n) (ys : Y → Assignment n) (A : Matrix X Y F)
    (i : Fin n) : Matrix X Y F :=
  Matrix.of fun x y => if xs x i = true ∧ ys y i = false then A x y else 0

/-- **Rank decomposition behind the rank measure.** Let `P` accept every `xs x` and reject every
`ys y`. Then every matrix `A` indexed by these inputs satisfies
`rank A ≤ ∑_r rank A_{label r}`, a sum over the rows `r` of `P`.

Accepting coefficient vectors `c_x` and rejecting dual vectors `ψ_y` give
`1 = ∑_r c_x(r) ⟨row r, ψ_y⟩`. Term `r` vanishes unless `label r` answers the `KW` game on
`(xs x, ys y)`, so `A = ∑_r diag(c_·(r)) · A_{label r} · diag(⟨row r, ψ_·⟩)`. -/
theorem rank_le_sum_kwRestrict {X Y : Type} [Fintype X] [Fintype Y]
    (P : MonotoneSpanProgram F n) (xs : X → Assignment n) (ys : Y → Assignment n)
    (A : Matrix X Y F) (hx : ∀ x, mspAccepts P (xs x)) (hy : ∀ y, ¬ mspAccepts P (ys y)) :
    A.rank ≤ ∑ r : Fin P.rows, (kwRestrict xs ys A (P.label r)).rank := by
  classical
  choose c hc_supp hc_sum using hx
  choose ψ hψ1 hψ0 using fun y => exists_dual_of_not_mspAccepts P (ys y) (hy y)
  let b : Fin P.rows → Y → F := fun r y => ∑ k, P.mat r k * ψ y k
  have hdecomp : A = ∑ r : Fin P.rows, Matrix.diagonal (fun x => c x r) *
      kwRestrict xs ys A (P.label r) * Matrix.diagonal (b r) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have key : ∀ r, c x r * kwRestrict xs ys A (P.label r) x y * b r y =
        A x y * (c x r * b r y) := by
      intro r
      by_cases h1 : xs x (P.label r) = true
      · by_cases h2 : ys y (P.label r) = false
        · simp only [kwRestrict, Matrix.of_apply, h1, h2, and_self, ite_true]
          ring
        · have hb : b r y = 0 := hψ0 y r (by simpa using h2)
          simp [hb]
      · have hc0 : c x r = 0 := hc_supp x r (by simpa using h1)
        simp [hc0]
    rw [Finset.sum_congr rfl fun r _ => key r, ← Finset.mul_sum]
    have hone : ∑ r, c x r * b r y = 1 := by
      calc ∑ r, c x r * b r y = ∑ k, (∑ r, c x r * P.mat r k) * ψ y k := by
            simp only [b, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ k, P.target k * ψ y k := by simp only [hc_sum x]
        _ = 1 := hψ1 y
    rw [hone, mul_one]
  calc A.rank = (∑ r : Fin P.rows, Matrix.diagonal (fun x => c x r) *
        kwRestrict xs ys A (P.label r) * Matrix.diagonal (b r)).rank := congrArg Matrix.rank hdecomp
    _ ≤ ∑ r : Fin P.rows, (Matrix.diagonal (fun x => c x r) *
        kwRestrict xs ys A (P.label r) * Matrix.diagonal (b r)).rank := matrix_rank_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun r _ => rank_diagonal_mul_mul_diagonal_le _ _ _

/-- `P` **computes** `f` when it accepts exactly the inputs on which `f` is `true`. -/
def MSPComputes (P : MonotoneSpanProgram F n) (f : Assignment n → Bool) : Prop :=
  ∀ u, mspAccepts P u ↔ f u = true

/-- A function computed by a monotone span program is monotone. -/
theorem MSPComputes.isMonotone {P : MonotoneSpanProgram F n} {f : Assignment n → Bool}
    (hP : MSPComputes P f) : IsMonotoneFn f :=
  fun x y hle hx => (hP y).mp (mspAccepts_monotone P hle ((hP x).mpr hx))

/-- `f` has a monotone span program over `F` with at most `s` rows. -/
def MSPSizeLE (F : Type) [Field F] (f : Assignment n → Bool) (s : Nat) : Prop :=
  ∃ P : MonotoneSpanProgram F n, MSPComputes P f ∧ P.size ≤ s

/-- **Razborov's rank measure bounds monotone span program size** (in the form used by Gál and by
Robere, Pitassi, Rossman, and Cook). If `P` computes `f`, the rows of `A` are indexed by
`1`-inputs, the columns by `0`-inputs, and every `KW` restriction `A_i` has rank at most `ρ`,
then `rank A ≤ size P * ρ`. -/
theorem rank_le_size_mul_of_computes {X Y : Type} [Fintype X] [Fintype Y]
    {P : MonotoneSpanProgram F n} {f : Assignment n → Bool} (hP : MSPComputes P f)
    (xs : X → Assignment n) (ys : Y → Assignment n) (hxs : ∀ x, f (xs x) = true)
    (hys : ∀ y, f (ys y) = false) (A : Matrix X Y F) {ρ : Nat}
    (hρ : ∀ i, (kwRestrict xs ys A i).rank ≤ ρ) : A.rank ≤ P.size * ρ := by
  have hx : ∀ x, mspAccepts P (xs x) := fun x => (hP _).mpr (hxs x)
  have hy : ∀ y, ¬ mspAccepts P (ys y) := fun y h => by
    have := (hP _).mp h
    rw [hys y] at this
    exact Bool.false_ne_true this
  calc A.rank ≤ ∑ r : Fin P.rows, (kwRestrict xs ys A (P.label r)).rank :=
        rank_le_sum_kwRestrict P xs ys A hx hy
    _ ≤ ∑ _r : Fin P.rows, ρ := Finset.sum_le_sum fun r _ => hρ _
    _ = P.size * ρ := by simp [MonotoneSpanProgram.size]

end Rank

/-! ## Section 4: Simulating monotone formulas by monotone span programs -/

section Formula

variable {F : Type} [Field F] {n : Nat}

/-- A **normalized span program** with row index type `ρ` and column index type `Option κ`.
Its target is the unit vector at the distinguished column `none`. -/
structure NormSpanProgram (F : Type) [Field F] (n : Nat) (ρ κ : Type) where
  -- The input variable labelling each row.
  label : ρ → Fin n
  -- The row vectors.
  mat : ρ → Option κ → F

/-- A normalized span program accepts `u` when a combination of the rows active on `u` equals the
unit vector at column `none`. -/
def NormSpanProgram.Accepts {ρ κ : Type} [Fintype ρ] (P : NormSpanProgram F n ρ κ)
    (u : Assignment n) : Prop :=
  ∃ c : ρ → F, (∀ i, u (P.label i) = false → c i = 0) ∧
    (∑ i, c i * P.mat i none) = 1 ∧ ∀ k, (∑ i, c i * P.mat i (some k)) = 0

/-- The one-row program for the variable `x_v`: a single row `(1)` labelled by `v`. -/
def leafProg (v : Fin n) : NormSpanProgram F n Unit Empty where
  label := fun _ => v
  mat := fun _ _ => 1

/-- The one-row program for `x_v` accepts exactly the inputs with `u v = true`. -/
theorem leafProg_accepts_iff (v : Fin n) (u : Assignment n) :
    (leafProg (F := F) v).Accepts u ↔ u v = true := by
  constructor
  · rintro ⟨c, hsupp, hone, -⟩
    by_contra h
    have h0 : c () = 0 := hsupp () (by simpa [leafProg] using h)
    simp [leafProg, h0] at hone
  · intro h
    refine ⟨fun _ => 1, fun _ hf => ?_, by simp [leafProg], fun k => k.elim⟩
    simp [leafProg, h] at hf

/-- Embed a row of the left program into the columns of the disjunction: the distinguished column
is shared and the remaining columns are kept apart. -/
def orEmbL {κ₁ κ₂ : Type} (w : Option κ₁ → F) : Option (κ₁ ⊕ κ₂) → F
  | none => w none
  | some (Sum.inl k) => w (some k)
  | some (Sum.inr _) => 0

/-- Embed a row of the right program into the columns of the disjunction. -/
def orEmbR {κ₁ κ₂ : Type} (w : Option κ₂ → F) : Option (κ₁ ⊕ κ₂) → F
  | none => w none
  | some (Sum.inl _) => 0
  | some (Sum.inr k) => w (some k)

/-- The **disjunction** of two normalized span programs: the rows of both, sharing only the
distinguished column. -/
def orProg {ρ₁ ρ₂ κ₁ κ₂ : Type} (P : NormSpanProgram F n ρ₁ κ₁) (Q : NormSpanProgram F n ρ₂ κ₂) :
    NormSpanProgram F n (ρ₁ ⊕ ρ₂) (κ₁ ⊕ κ₂) where
  label := Sum.elim P.label Q.label
  mat := Sum.elim (fun i => orEmbL (P.mat i)) (fun j => orEmbR (Q.mat j))

/-- The disjunction program accepts exactly when one of its two parts accepts. If the left
combination hits the distinguished column with a nonzero weight, rescaling it gives a left
acceptance; otherwise the right combination alone hits it with weight `1`. -/
theorem orProg_accepts_iff {ρ₁ ρ₂ κ₁ κ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
    (P : NormSpanProgram F n ρ₁ κ₁) (Q : NormSpanProgram F n ρ₂ κ₂) (u : Assignment n) :
    (orProg P Q).Accepts u ↔ P.Accepts u ∨ Q.Accepts u := by
  constructor
  · rintro ⟨c, hsupp, hone, hzero⟩
    simp only [orProg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, orEmbL, orEmbR] at hone
    have hl : ∀ k, (∑ i, c (Sum.inl i) * P.mat i (some k)) = 0 := by
      intro k
      have := hzero (Sum.inl k)
      simpa [orProg, Fintype.sum_sum_type, orEmbL, orEmbR] using this
    have hr : ∀ k, (∑ j, c (Sum.inr j) * Q.mat j (some k)) = 0 := by
      intro k
      have := hzero (Sum.inr k)
      simpa [orProg, Fintype.sum_sum_type, orEmbL, orEmbR] using this
    by_cases hs : (∑ i, c (Sum.inl i) * P.mat i none) = 0
    · right
      refine ⟨fun j => c (Sum.inr j), fun j hj => hsupp (Sum.inr j) hj, ?_, hr⟩
      rw [hs, zero_add] at hone
      exact hone
    · left
      refine ⟨fun i => (∑ i, c (Sum.inl i) * P.mat i none)⁻¹ * c (Sum.inl i), fun i hi => ?_,
        ?_, fun k => ?_⟩
      · show (∑ i, c (Sum.inl i) * P.mat i none)⁻¹ * c (Sum.inl i) = 0
        rw [hsupp (Sum.inl i) hi, mul_zero]
      · simp only [mul_assoc, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hs
      · simp only [mul_assoc, ← Finset.mul_sum, hl k, mul_zero]
  · rintro (⟨c, hsupp, hone, hzero⟩ | ⟨c, hsupp, hone, hzero⟩)
    · refine ⟨Sum.elim c 0, fun i hi => ?_, ?_, fun k => ?_⟩
      · cases i with
        | inl i => exact hsupp i hi
        | inr j => rfl
      · simpa [orProg, Fintype.sum_sum_type, orEmbL, orEmbR] using hone
      · cases k with
        | inl k => simpa [orProg, Fintype.sum_sum_type, orEmbL, orEmbR] using hzero k
        | inr k => simp [orProg, Fintype.sum_sum_type, orEmbL, orEmbR]
    · refine ⟨Sum.elim 0 c, fun i hi => ?_, ?_, fun k => ?_⟩
      · cases i with
        | inl i => rfl
        | inr j => exact hsupp j hi
      · simpa [orProg, Fintype.sum_sum_type, orEmbL, orEmbR] using hone
      · cases k with
        | inl k => simp [orProg, Fintype.sum_sum_type, orEmbL, orEmbR]
        | inr k => simpa [orProg, Fintype.sum_sum_type, orEmbL, orEmbR] using hzero k

/-- Embed a row of the left program into the columns of the conjunction. The left distinguished
column is copied into the right block's distinguished column. -/
def andEmbL {κ₁ κ₂ : Type} (w : Option κ₁ → F) : Option (κ₁ ⊕ Option κ₂) → F
  | none => w none
  | some (Sum.inl k) => w (some k)
  | some (Sum.inr none) => w none
  | some (Sum.inr (some _)) => 0

/-- Embed a row of the right program, negated, into the right block of the conjunction. -/
def andEmbR {κ₁ κ₂ : Type} (w : Option κ₂ → F) : Option (κ₁ ⊕ Option κ₂) → F
  | none => 0
  | some (Sum.inl _) => 0
  | some (Sum.inr o) => -w o

/-- The **conjunction** of two normalized span programs. Reaching the target forces the left rows
to reach the left target, and the copied left weight must then be cancelled by the right rows
reaching the right target. -/
def andProg {ρ₁ ρ₂ κ₁ κ₂ : Type} (P : NormSpanProgram F n ρ₁ κ₁) (Q : NormSpanProgram F n ρ₂ κ₂) :
    NormSpanProgram F n (ρ₁ ⊕ ρ₂) (κ₁ ⊕ Option κ₂) where
  label := Sum.elim P.label Q.label
  mat := Sum.elim (fun i => andEmbL (P.mat i)) (fun j => andEmbR (Q.mat j))

/-- The conjunction program accepts exactly when both parts accept. -/
theorem andProg_accepts_iff {ρ₁ ρ₂ κ₁ κ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
    (P : NormSpanProgram F n ρ₁ κ₁) (Q : NormSpanProgram F n ρ₂ κ₂) (u : Assignment n) :
    (andProg P Q).Accepts u ↔ P.Accepts u ∧ Q.Accepts u := by
  constructor
  · rintro ⟨c, hsupp, hone, hzero⟩
    simp only [andProg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, andEmbL, andEmbR,
      mul_zero, Finset.sum_const_zero, add_zero] at hone
    have hl : ∀ k, (∑ i, c (Sum.inl i) * P.mat i (some k)) = 0 := by
      intro k
      simpa [andProg, Fintype.sum_sum_type, andEmbL, andEmbR] using hzero (Sum.inl k)
    have hrn : (∑ j, c (Sum.inr j) * Q.mat j none) = 1 := by
      have := hzero (Sum.inr none)
      simp only [andProg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, andEmbL, andEmbR,
        hone, mul_neg, Finset.sum_neg_distrib] at this
      linear_combination -this
    have hr : ∀ k, (∑ j, c (Sum.inr j) * Q.mat j (some k)) = 0 := by
      intro k
      have := hzero (Sum.inr (some k))
      simp only [andProg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, andEmbL, andEmbR,
        mul_zero, Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib,
        neg_eq_zero] at this
      exact this
    exact ⟨⟨fun i => c (Sum.inl i), fun i hi => hsupp (Sum.inl i) hi, hone, hl⟩,
      ⟨fun j => c (Sum.inr j), fun j hj => hsupp (Sum.inr j) hj, hrn, hr⟩⟩
  · rintro ⟨⟨c, hsupp, hone, hzero⟩, ⟨d, hdsupp, hdone, hdzero⟩⟩
    refine ⟨Sum.elim c d, fun i hi => ?_, ?_, fun k => ?_⟩
    · cases i with
      | inl i => exact hsupp i hi
      | inr j => exact hdsupp j hi
    · simpa [andProg, Fintype.sum_sum_type, andEmbL, andEmbR] using hone
    · rcases k with k | _ | k
      · simpa [andProg, Fintype.sum_sum_type, andEmbL, andEmbR] using hzero k
      · simp [andProg, Fintype.sum_sum_type, andEmbL, andEmbR, hone, hdone]
      · simp [andProg, Fintype.sum_sum_type, andEmbL, andEmbR, hdzero k]

/-- Re-index a normalized span program by `Fin` rows and columns, producing a
`MonotoneSpanProgram` whose target is the unit vector at the image of `none`. -/
noncomputable def NormSpanProgram.toMSP {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (P : NormSpanProgram F n ρ κ) : MonotoneSpanProgram F n where
  rows := Fintype.card ρ
  cols := Fintype.card (Option κ)
  label := fun i => P.label ((Fintype.equivFin ρ).symm i)
  mat := fun i k => P.mat ((Fintype.equivFin ρ).symm i) ((Fintype.equivFin (Option κ)).symm k)
  target := fun k => Option.elim ((Fintype.equivFin (Option κ)).symm k) 1 (fun _ => 0)

/-- Re-indexing preserves acceptance. -/
theorem NormSpanProgram.toMSP_accepts_iff {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (P : NormSpanProgram F n ρ κ) (u : Assignment n) :
    mspAccepts P.toMSP u ↔ P.Accepts u := by
  have hsum : ∀ (c : Fin (Fintype.card ρ) → F) (o : Option κ),
      (∑ i : Fin (Fintype.card ρ), c i * P.mat ((Fintype.equivFin ρ).symm i) o) =
        ∑ i : ρ, c (Fintype.equivFin ρ i) * P.mat i o := by
    intro c o
    rw [← Equiv.sum_comp (Fintype.equivFin ρ)]
    simp
  constructor
  · rintro ⟨c, hsupp, hspan⟩
    have hspan' : ∀ k : Fin (Fintype.card (Option κ)),
        (∑ i : Fin (Fintype.card ρ),
          c i * P.mat ((Fintype.equivFin ρ).symm i) ((Fintype.equivFin (Option κ)).symm k)) =
        Option.elim ((Fintype.equivFin (Option κ)).symm k) 1 (fun _ => 0) := hspan
    refine ⟨fun i => c (Fintype.equivFin ρ i), fun i hi => hsupp _ ?_, ?_, fun k => ?_⟩
    · simpa [NormSpanProgram.toMSP] using hi
    · have h1 := hspan' (Fintype.equivFin (Option κ) none)
      rw [Equiv.symm_apply_apply] at h1
      exact (hsum (fun i => c i) none).symm.trans h1
    · have h1 := hspan' (Fintype.equivFin (Option κ) (some k))
      rw [Equiv.symm_apply_apply] at h1
      exact (hsum (fun i => c i) (some k)).symm.trans h1
  · rintro ⟨c, hsupp, hone, hzero⟩
    refine ⟨fun i => c ((Fintype.equivFin ρ).symm i), fun i hi => hsupp _ ?_, fun k => ?_⟩
    · simpa [NormSpanProgram.toMSP] using hi
    · show (∑ i : Fin (Fintype.card ρ), c ((Fintype.equivFin ρ).symm i) *
          P.mat ((Fintype.equivFin ρ).symm i) ((Fintype.equivFin (Option κ)).symm k)) =
        Option.elim ((Fintype.equivFin (Option κ)).symm k) 1 (fun _ => 0)
      rw [hsum (fun i => c ((Fintype.equivFin ρ).symm i))]
      simp only [Equiv.symm_apply_apply]
      rcases (Fintype.equivFin (Option κ)).symm k with _ | k'
      · simpa using hone
      · simpa using hzero k'

/-- The number of variable leaves of a monotone formula; constant leaves are free. -/
def varLeaves : MonoFormula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .and l r => varLeaves l + varLeaves r
  | .or l r => varLeaves l + varLeaves r

/-- A formula of depth `d` has at most `2 ^ d` variable leaves. -/
theorem varLeaves_le_two_pow_depth (φ : MonoFormula n) : varLeaves φ ≤ 2 ^ φ.depth := by
  induction φ with
  | const _ => simp [varLeaves]
  | var _ => simp [varLeaves, MonoFormula.depth]
  | and l r ihl ihr =>
      simp only [varLeaves, MonoFormula.depth, pow_succ]
      have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      omega
  | or l r ihl ihr =>
      simp only [varLeaves, MonoFormula.depth, pow_succ]
      have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      omega

/-- Every monotone formula is constant or is computed by a normalized span program with at most
one row per variable leaf. -/
theorem formula_normProg (F : Type) [Field F] (φ : MonoFormula n) :
    (∀ u, φ.eval u = true) ∨ (∀ u, φ.eval u = false) ∨
      ∃ (ρ κ : Type) (_ : Fintype ρ) (_ : Fintype κ) (P : NormSpanProgram F n ρ κ),
        Fintype.card ρ ≤ varLeaves φ ∧ ∀ u, P.Accepts u ↔ φ.eval u = true := by
  induction φ with
  | const b =>
      cases b
      · exact Or.inr (Or.inl fun _ => rfl)
      · exact Or.inl fun _ => rfl
  | var v =>
      refine Or.inr (Or.inr ⟨Unit, Empty, inferInstance, inferInstance, leafProg v, by
        simp [varLeaves], fun u => ?_⟩)
      rw [leafProg_accepts_iff]
      rfl
  | and l r ihl ihr =>
      rcases ihl with hl | hl | ⟨ρ₁, κ₁, i₁, j₁, P, hP, hPu⟩
      · rcases ihr with hr | hr | ⟨ρ₂, κ₂, i₂, j₂, Q, hQ, hQu⟩
        · exact Or.inl fun u => by simp [MonoFormula.eval, hl u, hr u]
        · exact Or.inr (Or.inl fun u => by simp [MonoFormula.eval, hr u])
        · refine Or.inr (Or.inr ⟨ρ₂, κ₂, i₂, j₂, Q, by simp [varLeaves]; omega, fun u => ?_⟩)
          simp [MonoFormula.eval, hl u, hQu u]
      · exact Or.inr (Or.inl fun u => by simp [MonoFormula.eval, hl u])
      · rcases ihr with hr | hr | ⟨ρ₂, κ₂, i₂, j₂, Q, hQ, hQu⟩
        · refine Or.inr (Or.inr ⟨ρ₁, κ₁, i₁, j₁, P, by simp [varLeaves]; omega, fun u => ?_⟩)
          simp [MonoFormula.eval, hr u, hPu u]
        · exact Or.inr (Or.inl fun u => by simp [MonoFormula.eval, hr u])
        · refine Or.inr (Or.inr ⟨ρ₁ ⊕ ρ₂, κ₁ ⊕ Option κ₂, inferInstance, inferInstance,
            andProg P Q, by simp [varLeaves, Fintype.card_sum]; omega, fun u => ?_⟩)
          rw [andProg_accepts_iff, hPu, hQu]
          simp [MonoFormula.eval]
  | or l r ihl ihr =>
      rcases ihl with hl | hl | ⟨ρ₁, κ₁, i₁, j₁, P, hP, hPu⟩
      · exact Or.inl fun u => by simp [MonoFormula.eval, hl u]
      · rcases ihr with hr | hr | ⟨ρ₂, κ₂, i₂, j₂, Q, hQ, hQu⟩
        · exact Or.inl fun u => by simp [MonoFormula.eval, hr u]
        · exact Or.inr (Or.inl fun u => by simp [MonoFormula.eval, hl u, hr u])
        · refine Or.inr (Or.inr ⟨ρ₂, κ₂, i₂, j₂, Q, by simp [varLeaves]; omega, fun u => ?_⟩)
          simp [MonoFormula.eval, hl u, hQu u]
      · rcases ihr with hr | hr | ⟨ρ₂, κ₂, i₂, j₂, Q, hQ, hQu⟩
        · exact Or.inl fun u => by simp [MonoFormula.eval, hr u]
        · refine Or.inr (Or.inr ⟨ρ₁, κ₁, i₁, j₁, P, by simp [varLeaves]; omega, fun u => ?_⟩)
          simp [MonoFormula.eval, hr u, hPu u]
        · refine Or.inr (Or.inr ⟨ρ₁ ⊕ ρ₂, κ₁ ⊕ κ₂, inferInstance, inferInstance,
            orProg P Q, by simp [varLeaves, Fintype.card_sum]; omega, fun u => ?_⟩)
          rw [orProg_accepts_iff, hPu, hQu]
          simp [MonoFormula.eval]

/-- The empty program with no columns: it accepts every input. -/
def constTrueMSP : MonotoneSpanProgram F n where
  rows := 0
  cols := 0
  label := Fin.elim0
  mat := Fin.elim0
  target := Fin.elim0

/-- The empty program with one column and target `1`: it rejects every input. -/
def constFalseMSP : MonotoneSpanProgram F n where
  rows := 0
  cols := 1
  label := Fin.elim0
  mat := Fin.elim0
  target := fun _ => 1

/-- **Monotone formulas are simulated by monotone span programs over every field.** A monotone
formula with `L` variable leaves yields a monotone span program with at most `L` rows computing the
same function. This is the classical Karchmer–Wigderson simulation, built by gluing the programs
of the two subformulas along their distinguished columns. -/
theorem formula_to_msp (F : Type) [Field F] (φ : MonoFormula n) :
    MSPSizeLE F φ.eval (varLeaves φ) := by
  rcases formula_normProg F φ with h | h | ⟨ρ, κ, _, _, P, hP, hPu⟩
  · refine ⟨constTrueMSP, fun u => ⟨fun _ => h u, fun _ => ?_⟩, by
      simp [constTrueMSP, MonotoneSpanProgram.size]⟩
    exact ⟨Fin.elim0, fun i => i.elim0, fun k => k.elim0⟩
  · refine ⟨constFalseMSP, fun u => ⟨fun ⟨c, _, hs⟩ => ?_, fun hu => ?_⟩, by
      simp [constFalseMSP, MonotoneSpanProgram.size]⟩
    · have h0 : (∑ i : Fin 0, c i * (Fin.elim0 i : Fin 1 → F) ⟨0, Nat.zero_lt_one⟩) = 1 :=
        hs ⟨0, Nat.zero_lt_one⟩
      simp at h0
    · rw [h u] at hu
      exact absurd hu Bool.false_ne_true
  · exact ⟨P.toMSP, fun u => (P.toMSP_accepts_iff u).trans (hPu u), by
      simpa [NormSpanProgram.toMSP, MonotoneSpanProgram.size] using hP⟩

/-- **Monotone span program lower bounds transfer to monotone formulas.** If every monotone span
program over `F` computing `f` has at least `s` rows, then every monotone formula computing `f` has
at least `s` variable leaves. -/
theorem formula_lb_of_msp_lb {f : Assignment n → Bool} {s : Nat}
    (hlb : ∀ P : MonotoneSpanProgram F n, MSPComputes P f → s ≤ P.size)
    (φ : MonoFormula n) (hφ : ∀ u, φ.eval u = f u) : s ≤ varLeaves φ := by
  obtain ⟨P, hP, hsize⟩ := formula_to_msp F φ
  exact (hlb P fun u => (hP u).trans (by rw [hφ u])).trans hsize

/-- **Rank measure for monotone formulas.** Under the hypotheses of the span program rank measure,
every monotone formula computing `f` has at least `rank A / ρ` variable leaves:
`rank A ≤ varLeaves φ * ρ`. -/
theorem rank_le_varLeaves_mul {X Y : Type} [Fintype X] [Fintype Y] {f : Assignment n → Bool}
    (φ : MonoFormula n) (hφ : ∀ u, φ.eval u = f u) (xs : X → Assignment n)
    (ys : Y → Assignment n) (hxs : ∀ x, f (xs x) = true) (hys : ∀ y, f (ys y) = false)
    (A : Matrix X Y F) {ρ : Nat} (hρ : ∀ i, (kwRestrict xs ys A i).rank ≤ ρ) :
    A.rank ≤ varLeaves φ * ρ := by
  obtain ⟨P, hP, hsize⟩ := formula_to_msp F φ
  have hPf : MSPComputes P f := fun u => (hP u).trans (by rw [hφ u])
  exact (rank_le_size_mul_of_computes hPf xs ys hxs hys A hρ).trans
    (Nat.mul_le_mul_right _ hsize)

/-- **Rank measure for monotone formula depth.** Under the same hypotheses,
`rank A ≤ 2 ^ depth φ * ρ`, so a rank ratio of `2 ^ D` forces monotone depth at least `D`. -/
theorem rank_le_two_pow_depth_mul {X Y : Type} [Fintype X] [Fintype Y] {f : Assignment n → Bool}
    (φ : MonoFormula n) (hφ : ∀ u, φ.eval u = f u) (xs : X → Assignment n)
    (ys : Y → Assignment n) (hxs : ∀ x, f (xs x) = true) (hys : ∀ y, f (ys y) = false)
    (A : Matrix X Y F) {ρ : Nat} (hρ : ∀ i, (kwRestrict xs ys A i).rank ≤ ρ) :
    A.rank ≤ 2 ^ φ.depth * ρ :=
  (rank_le_varLeaves_mul φ hφ xs ys hxs hys A hρ).trans
    (Nat.mul_le_mul_right _ (varLeaves_le_two_pow_depth φ))

end Formula

end PNP.MonotoneSpanProgramAndKWCore
