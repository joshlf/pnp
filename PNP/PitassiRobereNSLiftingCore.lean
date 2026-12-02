/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneSpanProgramAndKWCore

/-!
# Lifting Algebraic Gaps to Monotone Span Program Lower Bounds

This module mechanizes the lifting framework of Robere, Pitassi, Rossman, and Cook (FOCS 2016)
and Pitassi and Robere (STOC 2017). The framework turns algebraic properties of an unsatisfiable
constraint problem into lower bounds for monotone span programs over any field `F`. The rank
measure from `PNP.MonotoneSpanProgramAndKWCore` connects the two.

1. **Lifted search problems and the lifted monotone function (Section 1).** A `LocalCSP N C` has
   constraints with small scopes and arbitrary sets of bad scope assignments. For a gadget
   `g : X₀ → Y₀ → Bool`, Alice holds `x : Fin N → X₀`, Bob holds `y : Fin N → Y₀`, and the lifted
   search problem `Search(Φ) ∘ g^N` asks for a constraint violated by `liftZ g x y`. The variables
   of the lifted function `liftedFn Φ X₀` are pairs `⟨c, ξ⟩` of a constraint and Alice symbols on
   its scope. Every Alice input is a `1`-input. When `Φ` is unsatisfiable, every Bob input is a
   `0`-input (`liftedFn_bobInput`). A Karchmer–Wigderson answer names a violated constraint
   (`kw_answer_solves_lifted_search`).
2. **The lifting reduction (Section 2).** For `h : {0,1}^N → F`, the pattern matrix has entry
   `h (liftZ g x y)` at `(x, y)`. Each `KW` restriction of a pattern matrix factors through the
   pattern matrices of the restrictions `h|_{scope c ← β}` to bad scope assignments
   (`kwRestrict_pattern_eq`). Hence every program separating the lifted search problem satisfies
   `rank (patternMatrix g h) ≤ size * ρ`, where `ρ` bounds the summed restriction ranks
   (`rank_pattern_le_size_mul_of_separates`).
3. **Rank upper bounds (Section 3).** If `h` is a combination of the monomials in a family `S`,
   then `rank (patternMatrix g h) ≤ ∑_{T ∈ S} |X₀| ^ |T|` (`rank_pattern_le_of_rep`).
4. **The index gadget lifts degree to rank (Section 4).** With `Ind_{q+1}(a, b) = b a`, any
   monomial `K` with nonzero coefficient forces `rank (patternMatrix Ind h) ≥ q ^ |K|` over every
   field (`rank_pattern_index_ge`). The proof restricts to a square submatrix. Explicit triangular
   row and column operations turn this submatrix into a diagonal matrix.
5. **The algebraic-gap lifting theorem (Section 5).** An `AlgebraicGapWitness` with parameters
   `(D, d, M)` is a function with a degree-`D` monomial whose restrictions to bad scope assignments
   have at most `M` monomials of degree at most `d`. Every program separating
   `Search(Φ) ∘ Ind_{q+1}^N` then satisfies `q ^ D ≤ size * (B * (M * (q + 1) ^ d))`
   (`gap_lifting_of_separates`, `gap_lifting`). The same bound holds for monotone formula size and
   for `2 ^ depth` (`gap_lifting_formula`, `gap_lifting_depth`).
6. **Nullstellensatz degree (Section 6).** `NSRefutation F Φ d` is a degree-`d` Nullstellensatz
   refutation in multilinear form on the Boolean cube. A refutation of degree `d` caps the degree
   of every function whose restrictions have degree at most `d'` at `d + w + d'`
   (`hasDegLE_of_nsRefutation`). Consequently every algebraic gap witness satisfies
   `D ≤ d + w + d'` (`gap_degree_le_of_nsRefutation`). Gap witnesses therefore certify
   Nullstellensatz degree lower bounds, and the degree of a gap is at most the Nullstellensatz
   degree up to additive width terms.

## Scope

The converse step of Pitassi and Robere, which produces gap witnesses from Nullstellensatz degree
lower bounds, is not mechanized here. The lifting theorem above is stated for an explicitly given
gap witness.

## References

- Robert Robere, Toniann Pitassi, Benjamin Rossman, and Stephen A. Cook, *Exponential lower bounds
  for monotone span programs*, FOCS 2016, 406–415, `doi:10.1109/focs.2016.51`.
- Toniann Pitassi and Robert Robere, *Strongly exponential lower bounds for monotone computation*,
  STOC 2017, 1246–1255, `doi:10.1145/3055399.3055478`.
- Alexander A. Razborov, *Applications of matrix methods to the theory of lower bounds in
  computational complexity*, Combinatorica 10(1):81–93, 1990, `doi:10.1007/BF02122698`.
-/

namespace PNP.PitassiRobereNSLiftingCore

open PNP.FiniteSearch
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps (MonotoneSpanProgram mspAccepts)
open PNP.MonotoneSpanProgramAndKWCore

/-! ## Section 1: Local constraint problems, gadgets, and the lifted monotone function -/

section Lifted

/-- A **local constraint satisfaction problem** on `N` Boolean variables with constraint index
type `C`. Constraint `c` reads the variables in `scope c` and is violated by the scope assignments
`β` with `bad c β = true`. A CNF is the special case where each clause has exactly one bad scope
assignment. -/
structure LocalCSP (N : Nat) (C : Type) where
  -- The variables read by each constraint.
  scope : C → Finset (Fin N)
  -- The scope assignments that violate each constraint.
  bad : (c : C) → (scope c → Bool) → Bool

variable {N : Nat} {C : Type}

/-- The restriction of a total assignment `z` to the scope of constraint `c`. -/
def LocalCSP.restrict (Φ : LocalCSP N C) (c : C) (z : Fin N → Bool) : Φ.scope c → Bool :=
  fun i => z i

/-- Assignment `z` **violates** constraint `c`. -/
def LocalCSP.Violates (Φ : LocalCSP N C) (z : Fin N → Bool) (c : C) : Prop :=
  Φ.bad c (Φ.restrict c z) = true

/-- Violation of a constraint is decidable. -/
instance LocalCSP.decidableViolates (Φ : LocalCSP N C) (z : Fin N → Bool) (c : C) :
    Decidable (Φ.Violates z c) :=
  inferInstanceAs (Decidable (Φ.bad c (Φ.restrict c z) = true))

/-- `Φ` is **unsatisfiable**: every assignment violates some constraint. The search problem
`Search(Φ)` asks for such a violated constraint. -/
def LocalCSP.Unsat (Φ : LocalCSP N C) : Prop :=
  ∀ z : Fin N → Bool, ∃ c, Φ.Violates z c

variable {X₀ Y₀ : Type}

/-- The Boolean assignment obtained by applying the gadget `g` blockwise: block `i` holds Alice's
symbol `x i` and Bob's symbol `y i`. The lifted search problem `Search(Φ) ∘ g^N` asks for a
constraint violated by `liftZ g x y`. -/
def liftZ (g : X₀ → Y₀ → Bool) (x : Fin N → X₀) (y : Fin N → Y₀) : Fin N → Bool :=
  fun i => g (x i) (y i)

/-- The input variables of the lifted monotone function: a constraint `c` together with an
assignment of Alice symbols to its scope. -/
abbrev LiftVar (Φ : LocalCSP N C) (X₀ : Type) : Type :=
  Σ c : C, (Φ.scope c → X₀)

variable [Fintype C] [Fintype X₀] [DecidableEq X₀]

/-- The number of input variables of the lifted monotone function. -/
abbrev liftNumVars (Φ : LocalCSP N C) (X₀ : Type) [Fintype X₀] [DecidableEq X₀] : Nat :=
  Fintype.card (LiftVar Φ X₀)

/-- Alice's bit at variable `⟨c, ξ⟩`: whether `ξ` agrees with `x` on the scope of `c`. -/
def aliceBit (Φ : LocalCSP N C) (x : Fin N → X₀) (v : LiftVar Φ X₀) : Bool :=
  decide (∀ i, v.2 i = x i)

/-- Bob's bit at variable `⟨c, ξ⟩`: whether the gadget outputs on `(ξ, y)` satisfy `c`. -/
def bobBit (Φ : LocalCSP N C) (g : X₀ → Y₀ → Bool) (y : Fin N → Y₀) (v : LiftVar Φ X₀) : Bool :=
  !Φ.bad v.1 (fun i => g (v.2 i) (y i))

/-- Alice's input `x` as a Boolean assignment to the lifted variables. -/
noncomputable def aliceInput (Φ : LocalCSP N C) (x : Fin N → X₀) : Assignment (liftNumVars Φ X₀) :=
  fun j => aliceBit Φ x ((Fintype.equivFin (LiftVar Φ X₀)).symm j)

/-- Bob's input `y` as a Boolean assignment to the lifted variables. -/
noncomputable def bobInput (Φ : LocalCSP N C) (g : X₀ → Y₀ → Bool) (y : Fin N → Y₀) :
    Assignment (liftNumVars Φ X₀) :=
  fun j => bobBit Φ g y ((Fintype.equivFin (LiftVar Φ X₀)).symm j)

/-- Alice's input read at the encoding of a lifted variable `v` is Alice's bit at `v`. -/
theorem aliceInput_equivFin (Φ : LocalCSP N C) (x : Fin N → X₀) (v : LiftVar Φ X₀) :
    aliceInput Φ x (Fintype.equivFin (LiftVar Φ X₀) v) = aliceBit Φ x v := by
  unfold aliceInput
  rw [Equiv.symm_apply_apply]

/-- Bob's input read at the encoding of a lifted variable `v` is Bob's bit at `v`. -/
theorem bobInput_equivFin (Φ : LocalCSP N C) (g : X₀ → Y₀ → Bool) (y : Fin N → Y₀)
    (v : LiftVar Φ X₀) : bobInput Φ g y (Fintype.equivFin (LiftVar Φ X₀) v) = bobBit Φ g y v := by
  unfold bobInput
  rw [Equiv.symm_apply_apply]

/-- The **lifted monotone function** `f_{Φ,X₀}` (the monotone `CSP-SAT` function). It accepts `w`
when `w` contains the full pattern `aliceInput x` of some Alice input `x`. -/
noncomputable def liftedFn (Φ : LocalCSP N C) (X₀ : Type) [Fintype X₀] [DecidableEq X₀]
    (w : Assignment (liftNumVars Φ X₀)) : Bool :=
  @decide (∃ x : Fin N → X₀, ∀ j, aliceInput Φ x j = true → w j = true)
    (Classical.propDecidable _)

/-- Unfolding `liftedFn`. -/
theorem liftedFn_eq_true_iff (Φ : LocalCSP N C) (w : Assignment (liftNumVars Φ X₀)) :
    liftedFn Φ X₀ w = true ↔ ∃ x : Fin N → X₀, ∀ j, aliceInput Φ x j = true → w j = true := by
  unfold liftedFn
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

/-- The lifted function is monotone. -/
theorem liftedFn_isMonotone (Φ : LocalCSP N C) : IsMonotoneFn (liftedFn Φ X₀) := by
  intro w w' hle hw
  rw [liftedFn_eq_true_iff] at hw ⊢
  obtain ⟨x, hx⟩ := hw
  exact ⟨x, fun j hj => hle j (hx j hj)⟩

/-- Every Alice input is a `1`-input of the lifted function. -/
theorem liftedFn_aliceInput (Φ : LocalCSP N C) (x : Fin N → X₀) :
    liftedFn Φ X₀ (aliceInput Φ x) = true :=
  (liftedFn_eq_true_iff Φ _).mpr ⟨x, fun _ h => h⟩

/-- When `Φ` is unsatisfiable, every Bob input is a `0`-input of the lifted function, whatever the
gadget. If `aliceInput x ≤ bobInput y`, the constraint violated by `liftZ g x y` yields a lifted
variable on which Alice's bit is `1` and Bob's bit is `0`. -/
theorem liftedFn_bobInput {Φ : LocalCSP N C} (hU : Φ.Unsat) (g : X₀ → Y₀ → Bool)
    (y : Fin N → Y₀) : liftedFn Φ X₀ (bobInput Φ g y) = false := by
  by_contra hne
  have htrue : liftedFn Φ X₀ (bobInput Φ g y) = true := by simpa using hne
  obtain ⟨x, hx⟩ := (liftedFn_eq_true_iff Φ _).mp htrue
  obtain ⟨c, hc⟩ := hU (liftZ g x y)
  have ha : aliceInput Φ x (Fintype.equivFin (LiftVar Φ X₀) ⟨c, fun i => x i⟩) = true := by
    rw [aliceInput_equivFin]
    simp [aliceBit]
  have hb := hx _ ha
  rw [bobInput_equivFin] at hb
  have hc' : Φ.bad c (fun i => g (x i) (y i)) = true := hc
  simp [bobBit, hc'] at hb

/-- **Karchmer–Wigderson answers solve the lifted search problem.** A coordinate on which Alice's
bit is `1` and Bob's bit is `0` names a constraint violated by `liftZ g x y`. -/
theorem kw_answer_solves_lifted_search (Φ : LocalCSP N C) (g : X₀ → Y₀ → Bool)
    (x : Fin N → X₀) (y : Fin N → Y₀) (j : Fin (liftNumVars Φ X₀))
    (ha : aliceInput Φ x j = true) (hb : bobInput Φ g y j = false) :
    Φ.Violates (liftZ g x y) ((Fintype.equivFin (LiftVar Φ X₀)).symm j).1 := by
  set v := (Fintype.equivFin (LiftVar Φ X₀)).symm j
  have hag : ∀ i, v.2 i = x i := by simpa [aliceInput, aliceBit, v] using ha
  have hbad : Φ.bad v.1 (fun i => g (v.2 i) (y i)) = true := by
    simpa [bobInput, bobBit, v] using hb
  have heq : (fun i => g (v.2 i) (y i)) = Φ.restrict v.1 (liftZ g x y) := by
    funext i
    simp [LocalCSP.restrict, liftZ, hag i]
  rw [heq] at hbad
  exact hbad

end Lifted

/-! ## Section 2: Pattern matrices and the lifting reduction -/

section Reduction

variable {F : Type} [Field F] {N : Nat} {C : Type} [Fintype C]
variable {X₀ Y₀ : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Y₀]

/-- The **pattern matrix** of `h : {0,1}^N → F` under the gadget `g`: rows are Alice inputs, columns
are Bob inputs, and the entry at `(x, y)` is `h (liftZ g x y)`. -/
def patternMatrix (g : X₀ → Y₀ → Bool) (h : (Fin N → Bool) → F) :
    Matrix (Fin N → X₀) (Fin N → Y₀) F :=
  Matrix.of fun x y => h (liftZ g x y)

/-- Overwrite the scope of constraint `c` in `z` with the scope assignment `β`. -/
def override (Φ : LocalCSP N C) (c : C) (β : Φ.scope c → Bool) (z : Fin N → Bool) :
    Fin N → Bool :=
  fun i => if hi : i ∈ Φ.scope c then β ⟨i, hi⟩ else z i

/-- The scope assignments violating constraint `c`. -/
def badPatterns (Φ : LocalCSP N C) (c : C) : Finset (Φ.scope c → Bool) :=
  Finset.univ.filter fun β => Φ.bad c β = true

/-- The **restriction rank** of `h` at constraint `c`: the sum, over the bad scope assignments `β`
of `c`, of the rank of the pattern matrix of the restriction `h|_{scope c ← β}`. -/
noncomputable def restrictionRank (Φ : LocalCSP N C) (g : X₀ → Y₀ → Bool)
    (h : (Fin N → Bool) → F) (c : C) : Nat :=
  ∑ β ∈ badPatterns Φ c, (patternMatrix g (fun z => h (override Φ c β z))).rank

/-- **Factorization of a `KW` restriction of a pattern matrix.** At the lifted variable
`v = ⟨c, ξ⟩`, the restriction of `patternMatrix g h` is a sum over bad scope assignments `β` of
diagonally scaled pattern matrices of `h|_{scope c ← β}`. The row scaling selects `x` agreeing
with `ξ`; the column scaling selects `y` with gadget outputs `β` on the scope. -/
theorem kwRestrict_pattern_eq (Φ : LocalCSP N C) (g : X₀ → Y₀ → Bool) (h : (Fin N → Bool) → F)
    (v : LiftVar Φ X₀) [DecidableEq (Fin N → X₀)] [DecidableEq (Fin N → Y₀)] :
    kwRestrict (aliceInput Φ) (bobInput Φ g) (patternMatrix g h)
        (Fintype.equivFin (LiftVar Φ X₀) v) =
      ∑ β ∈ badPatterns Φ v.1,
        Matrix.diagonal (fun x : Fin N → X₀ => if ∀ i, v.2 i = x i then (1 : F) else 0) *
          patternMatrix g (fun z => h (override Φ v.1 β z)) *
          Matrix.diagonal (fun y : Fin N → Y₀ =>
            if (fun i => g (v.2 i) (y i)) = β then (1 : F) else 0) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [kwRestrict, Matrix.of_apply, aliceInput_equivFin, bobInput_equivFin]
  simp only [aliceBit, bobBit, patternMatrix, Matrix.of_apply, decide_eq_true_eq,
    Bool.not_eq_false']
  by_cases ha : ∀ i, v.2 i = x i
  · have hβ : (fun i : Φ.scope v.1 => g (v.2 i) (y i)) = fun i : Φ.scope v.1 => g (x i) (y i) :=
      funext fun i => by rw [ha i]
    have hov : override Φ v.1 (fun i : Φ.scope v.1 => g (x i) (y i)) (liftZ g x y) =
        liftZ g x y := by
      funext i
      unfold override
      split_ifs with hi
      · rfl
      · rfl
    rw [hβ]
    by_cases hb : Φ.bad v.1 (fun i : Φ.scope v.1 => g (x i) (y i)) = true
    · rw [ite_eq_left ⟨ha, hb⟩, Finset.sum_eq_single (fun i : Φ.scope v.1 => g (x i) (y i))]
      · simp [hov, ha]
      · intro β _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd (by simp [badPatterns, hb]) hnot
    · rw [ite_eq_right (fun h => hb h.2)]
      refine (Finset.sum_eq_zero fun β hβ' => ?_).symm
      have hne : (fun i : Φ.scope v.1 => g (x i) (y i)) ≠ β := by
        rintro rfl
        simp [badPatterns] at hβ'
        exact hb hβ'
      simp [hne]
  · rw [ite_eq_right (fun h => ha h.1)]
    refine (Finset.sum_eq_zero fun β _ => ?_).symm
    have ha' : ¬ ∀ (a : Fin N) (b : a ∈ Φ.scope v.1), v.2 ⟨a, b⟩ = x a :=
      fun hall => ha fun i => hall i.1 i.2
    simp [ha']

/-- The rank of each `KW` restriction of a pattern matrix is at most the restriction rank of its
constraint. -/
theorem rank_kwRestrict_pattern_le (Φ : LocalCSP N C) (g : X₀ → Y₀ → Bool)
    (h : (Fin N → Bool) → F) (j : Fin (liftNumVars Φ X₀)) :
    (kwRestrict (aliceInput Φ) (bobInput Φ g) (patternMatrix g h) j).rank ≤
      restrictionRank Φ g h ((Fintype.equivFin (LiftVar Φ X₀)).symm j).1 := by
  classical
  set v := (Fintype.equivFin (LiftVar Φ X₀)).symm j
  have hj : j = Fintype.equivFin (LiftVar Φ X₀) v := by simp [v]
  rw [hj, kwRestrict_pattern_eq]
  refine (matrix_rank_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  exact rank_diagonal_mul_mul_diagonal_le _ _ _

/-- `P` **separates** the lifted search problem `Search(Φ) ∘ g^N`: it accepts every Alice input and
rejects every Bob input. Every program computing the lifted function separates it, but a separating
program may compute a different monotone function. -/
def MSPSeparatesLift (Φ : LocalCSP N C) (g : X₀ → Y₀ → Bool)
    (P : MonotoneSpanProgram F (liftNumVars Φ X₀)) : Prop :=
  (∀ x, mspAccepts P (aliceInput Φ x)) ∧ ∀ y, ¬ mspAccepts P (bobInput Φ g y)

omit [Fintype Y₀] in
/-- When `Φ` is unsatisfiable, a program computing the lifted function separates the lifted search
problem for every gadget. -/
theorem separatesLift_of_computes {Φ : LocalCSP N C} (hU : Φ.Unsat) (g : X₀ → Y₀ → Bool)
    {P : MonotoneSpanProgram F (liftNumVars Φ X₀)} (hP : MSPComputes P (liftedFn Φ X₀)) :
    MSPSeparatesLift Φ g P := by
  refine ⟨fun x => (hP _).mpr (liftedFn_aliceInput Φ x), fun y h => ?_⟩
  have := (hP _).mp h
  rw [liftedFn_bobInput hU g y] at this
  exact Bool.false_ne_true this

/-- **Lifting reduction (rank measure of the lifted search problem).** Let `P` be a monotone span
program over `F` separating `Search(Φ) ∘ g^N`. If every restriction rank of `h` is at most `ρ`, then
`rank (patternMatrix g h) ≤ size P * ρ`. -/
theorem rank_pattern_le_size_mul_of_separates {Φ : LocalCSP N C} (g : X₀ → Y₀ → Bool)
    {P : MonotoneSpanProgram F (liftNumVars Φ X₀)} (hP : MSPSeparatesLift Φ g P)
    (h : (Fin N → Bool) → F) {ρ : Nat} (hρ : ∀ c, restrictionRank Φ g h c ≤ ρ) :
    (patternMatrix g h).rank ≤ P.size * ρ := by
  calc (patternMatrix g h).rank
      ≤ ∑ r : Fin P.rows, (kwRestrict (aliceInput Φ) (bobInput Φ g) (patternMatrix g h)
          (P.label r)).rank := rank_le_sum_kwRestrict P _ _ _ hP.1 hP.2
    _ ≤ ∑ _r : Fin P.rows, ρ :=
        Finset.sum_le_sum fun r _ => (rank_kwRestrict_pattern_le Φ g h _).trans (hρ _)
    _ = P.size * ρ := by simp [MonotoneSpanProgram.size]

/-- **Lifting reduction (rank measure of the lifted function).** Let `Φ` be unsatisfiable and let
`P` compute the lifted function `f_{Φ,X₀}`. For any gadget `g`, if every restriction rank of `h` is
at most `ρ`, then `rank (patternMatrix g h) ≤ size P * ρ`. -/
theorem rank_pattern_le_size_mul {Φ : LocalCSP N C} (hU : Φ.Unsat) (g : X₀ → Y₀ → Bool)
    {P : MonotoneSpanProgram F (liftNumVars Φ X₀)} (hP : MSPComputes P (liftedFn Φ X₀))
    (h : (Fin N → Bool) → F) {ρ : Nat} (hρ : ∀ c, restrictionRank Φ g h c ≤ ρ) :
    (patternMatrix g h).rank ≤ P.size * ρ :=
  rank_pattern_le_size_mul_of_separates g (separatesLift_of_computes hU g hP) h hρ

end Reduction

/-! ## Section 3: Monomial representations and upper bounds on pattern ranks -/

section Upper

variable {F : Type} [Field F] {N : Nat} {X₀ Y₀ : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Y₀]

/-- The multilinear monomial `∏_{i ∈ T} z_i`, evaluated on a Boolean point. -/
def boolMonomial (T : Finset (Fin N)) (z : Fin N → Bool) : F :=
  ∏ i ∈ T, if z i then 1 else 0

/-- `h` has a **monomial representation** supported on the family `S`: on the Boolean cube it
agrees with `∑_{T ∈ S} coef T * ∏_{i ∈ T} z_i`. -/
def HasMonomialRep (h : (Fin N → Bool) → F) (S : Finset (Finset (Fin N))) : Prop :=
  ∃ coef : Finset (Fin N) → F, ∀ z, h z = ∑ T ∈ S, coef T * boolMonomial T z

/-- Multiplying a matrix by a scalar cannot increase its rank. -/
theorem rank_smul_le {m k : Type} [Fintype m] [Fintype k] [DecidableEq m] (a : F)
    (M : Matrix m k F) : (a • M).rank ≤ M.rank := by
  have : a • M = Matrix.diagonal (fun _ => a) * M := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [this]
  exact Matrix.rank_mul_le_right _ _

/-- **Pattern matrices of monomials have small rank.** For any gadget with Alice alphabet `X₀`,
the pattern matrix of `∏_{i ∈ T} z_i` is a sum of `|X₀| ^ |T|` rank-one matrices, one for each
Alice assignment `a` to `T`. -/
theorem rank_pattern_boolMonomial_le (g : X₀ → Y₀ → Bool) (T : Finset (Fin N)) :
    (patternMatrix g (boolMonomial (F := F) T)).rank ≤ Fintype.card X₀ ^ T.card := by
  classical
  have hdecomp : patternMatrix g (boolMonomial (F := F) T) =
      ∑ a : T → X₀, Matrix.vecMulVec
        (fun x : Fin N → X₀ => if (fun i : T => x i) = a then (1 : F) else 0)
        (fun y : Fin N → Y₀ => ∏ i : T, if g (a i) (y i) then (1 : F) else 0) := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [Matrix.vecMulVec_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, patternMatrix, Matrix.of_apply, boolMonomial, liftZ]
    exact (Finset.prod_coe_sort T fun i => if g (x i) (y i) then (1 : F) else 0).symm
  rw [hdecomp]
  calc _ ≤ ∑ a : T → X₀, (Matrix.vecMulVec
        (fun x : Fin N → X₀ => if (fun i : T => x i) = a then (1 : F) else 0)
        (fun y : Fin N → Y₀ => ∏ i : T, if g (a i) (y i) then (1 : F) else 0)).rank :=
        matrix_rank_sum_le _ _
    _ ≤ ∑ _a : T → X₀, 1 := Finset.sum_le_sum fun a _ => Matrix.rank_vecMulVec_le _ _
    _ = Fintype.card X₀ ^ T.card := by simp

/-- **Rank upper bound from a monomial representation.** If `h` is represented on the family `S`,
then `rank (patternMatrix g h) ≤ ∑_{T ∈ S} |X₀| ^ |T|`. -/
theorem rank_pattern_le_of_rep (g : X₀ → Y₀ → Bool) {h : (Fin N → Bool) → F}
    {S : Finset (Finset (Fin N))} (hrep : HasMonomialRep h S) :
    (patternMatrix g h).rank ≤ ∑ T ∈ S, Fintype.card X₀ ^ T.card := by
  classical
  obtain ⟨coef, hcoef⟩ := hrep
  have hdecomp : patternMatrix g h = ∑ T ∈ S, coef T • patternMatrix g (boolMonomial (F := F) T) := by
    ext x y
    simp [patternMatrix, Matrix.sum_apply, hcoef]
  rw [hdecomp]
  refine (matrix_rank_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
  exact (rank_smul_le _ _).trans (rank_pattern_boolMonomial_le g T)

/-- A representation with at most `M` monomials, each of degree at most `d`, gives
`rank (patternMatrix g h) ≤ M * |X₀| ^ d`. -/
theorem rank_pattern_le_of_degree (g : X₀ → Y₀ → Bool) {h : (Fin N → Bool) → F}
    {S : Finset (Finset (Fin N))} (hrep : HasMonomialRep h S) {d M : Nat}
    (hdeg : ∀ T ∈ S, T.card ≤ d) (hM : S.card ≤ M) (hX : 0 < Fintype.card X₀) :
    (patternMatrix g h).rank ≤ M * Fintype.card X₀ ^ d := by
  calc (patternMatrix g h).rank ≤ ∑ T ∈ S, Fintype.card X₀ ^ T.card := rank_pattern_le_of_rep g hrep
    _ ≤ ∑ _T ∈ S, Fintype.card X₀ ^ d :=
        Finset.sum_le_sum fun T hT => Nat.pow_le_pow_right hX (hdeg T hT)
    _ = S.card * Fintype.card X₀ ^ d := by simp
    _ ≤ M * Fintype.card X₀ ^ d := Nat.mul_le_mul_right _ hM

end Upper

/-! ## Section 4: The index gadget lifts degree to rank -/

section IndexGadget

variable {F : Type} [Field F] {N : Nat} {q : Nat}

/-- The **index gadget** `Ind_{q+1}`: Alice holds a pointer `a : Fin (q + 1)`, Bob holds a table
`b : Fin (q + 1) → Bool`, and the output is the table entry `b a`. -/
def indexGadget (q : Nat) (a : Fin (q + 1)) (b : Fin (q + 1) → Bool) : Bool :=
  b a

/-- The row-operation kernel that subtracts row `0` from every nonzero row. -/
def rowKer (a x : Fin (q + 1)) : F :=
  (if x = a then 1 else 0) - (if a ≠ 0 ∧ x = 0 then 1 else 0)

/-- The column-operation kernel that subtracts column `0` from every nonzero column. -/
def colKer (b a : Fin (q + 1)) : F :=
  (if b = a then 1 else 0) - (if a ≠ 0 ∧ b = 0 then 1 else 0)

/-- The kernel of the index gadget on Bob's tables that are zero or a single unit vector:
table `b = 0` is the all-false table and table `b ≠ 0` is the indicator of position `b`. -/
def ptrKer (x b : Fin (q + 1)) : F :=
  if b ≠ 0 ∧ x = b then 1 else 0

/-- Applying the row kernel to a vector `φ` subtracts `φ 0` from every nonzero coordinate. -/
theorem sum_rowKer_mul (a : Fin (q + 1)) (φ : Fin (q + 1) → F) :
    ∑ x, rowKer a x * φ x = φ a - if a ≠ 0 then φ 0 else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [rowKer, ite_mul]
  · simp [rowKer, ha, sub_mul, ite_mul, Finset.sum_sub_distrib]

/-- Applying the column kernel to a vector `ψ` subtracts `ψ 0` from every nonzero coordinate. -/
theorem sum_mul_colKer (a : Fin (q + 1)) (ψ : Fin (q + 1) → F) :
    ∑ b, ψ b * colKer b a = ψ a - if a ≠ 0 then ψ 0 else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [colKer, mul_ite]
  · simp [colKer, ha, mul_sub, mul_ite, Finset.sum_sub_distrib]

/-- The pointer kernel vanishes at the zero pointer. -/
theorem ptrKer_zero_left (b : Fin (q + 1)) : (ptrKer 0 b : F) = 0 := by
  unfold ptrKer
  split_ifs with h
  · exact absurd h.2.symm h.1
  · rfl

/-- The pointer kernel vanishes at the all-false table. -/
theorem ptrKer_zero_right (a : Fin (q + 1)) : (ptrKer a 0 : F) = 0 := by
  simp [ptrKer]

/-- The row and column operations fix the pointer kernel. -/
theorem coord_ptrKer (a a' : Fin (q + 1)) :
    ∑ b, ∑ x, rowKer a x * ptrKer x b * colKer b a' = (ptrKer a a' : F) := by
  have h1 : ∀ b, ∑ x, rowKer a x * ptrKer x b * colKer b a' = (ptrKer a b : F) * colKer b a' := by
    intro b
    rw [← Finset.sum_mul, sum_rowKer_mul a (fun x => (ptrKer x b : F)), ptrKer_zero_left]
    simp
  simp_rw [h1]
  rw [sum_mul_colKer a' (fun b => (ptrKer a b : F)), ptrKer_zero_right]
  simp

/-- The row and column operations turn the all-ones kernel into the unit matrix at `(0, 0)`. -/
theorem coord_one (a a' : Fin (q + 1)) :
    ∑ b, ∑ x, rowKer a x * (1 : F) * colKer b a' =
      (if a = 0 then 1 else 0) * (if a' = 0 then 1 else 0) := by
  have h1 : ∀ b, ∑ x, rowKer a x * (1 : F) * colKer b a' =
      (if a = 0 then 1 else 0) * colKer b a' := by
    intro b
    rw [← Finset.sum_mul, sum_rowKer_mul a (fun _ => (1 : F))]
    by_cases ha : a = 0 <;> simp [ha]
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  have := sum_mul_colKer a' (fun _ => (1 : F))
  simp only [one_mul] at this
  rw [this]
  by_cases ha' : a' = 0 <;> simp [ha']

/-- **Product kernels multiply coordinatewise.** For matrices on `ι → α` whose entries are
products of one-coordinate kernels, the `(a, a')` entry of `P * K * R` is the product over
coordinates of the one-coordinate entries of `p_i * k_i * r_i`. -/
theorem prod_kernel_mul_apply {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p k r : ι → α → α → F) (a a' : ι → α) :
    ((Matrix.of fun a x : ι → α => ∏ i, p i (a i) (x i)) *
        (Matrix.of fun x b : ι → α => ∏ i, k i (x i) (b i)) *
        (Matrix.of fun b a' : ι → α => ∏ i, r i (b i) (a' i))) a a' =
      ∏ i, ∑ b₀, ∑ x₀, p i (a i) x₀ * k i x₀ b₀ * r i b₀ (a' i) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- The one-coordinate kernel of the monomial `∏_{i ∈ T} z_i` on the index-gadget submatrix. -/
def termKer (T : Finset (Fin N)) (i : Fin N) (x b : Fin (q + 1)) : F :=
  if i ∈ T then ptrKer x b else 1

/-- The one-coordinate entry after row and column operations. -/
def diagKer (T : Finset (Fin N)) (i : Fin N) (a a' : Fin (q + 1)) : F :=
  if i ∈ T then ptrKer a a' else (if a = 0 then 1 else 0) * (if a' = 0 then 1 else 0)

/-- The row and column operations act on each one-coordinate kernel as `diagKer`. -/
theorem coord_termKer (T : Finset (Fin N)) (i : Fin N) (a a' : Fin (q + 1)) :
    ∑ b, ∑ x, rowKer a x * termKer (F := F) T i x b * colKer b a' = diagKer T i a a' := by
  by_cases hi : i ∈ T
  · simp only [termKer, diagKer, hi, ↓reduceIte]
    exact coord_ptrKer a a'
  · simp only [termKer, diagKer, hi, ↓reduceIte]
    exact coord_one (F := F) a a'

/-- `diagKer` vanishes off the diagonal. -/
theorem diagKer_eq_zero_of_ne (T : Finset (Fin N)) (i : Fin N) {a a' : Fin (q + 1)}
    (h : a ≠ a') : diagKer (F := F) T i a a' = 0 := by
  unfold diagKer ptrKer
  split_ifs with h1 h2 h3 h4 <;> simp_all

/-- **The index gadget lifts degree to rank over every field.** Suppose that on the Boolean cube
`h = ∑_{T ∈ S} coef T * ∏_{i ∈ T} z_i` and that `K ∈ S` has `coef K ≠ 0`. Then the pattern matrix
of `h` under the index gadget `Ind_{q+1}` has rank at least `q ^ |K|`.

Restrict Alice's pointers to vanish off `K`, and Bob's tables to vanish off `K` and to be zero or
a unit vector on `K`. Monomials not contained in `K` vanish on this submatrix. Subtracting the
zero pointer from the others (rows) and the zero table from the others (columns) diagonalizes
each one-coordinate kernel, so the submatrix becomes diagonal, with the entry `coef K` at each
pointer vector that is nonzero on all of `K`. -/
theorem rank_pattern_index_ge {h : (Fin N → Bool) → F} {S : Finset (Finset (Fin N))}
    {coef : Finset (Fin N) → F} (hrep : ∀ z, h z = ∑ T ∈ S, coef T * boolMonomial T z)
    {K : Finset (Fin N)} (hK : K ∈ S) (hcoef : coef K ≠ 0) :
    q ^ K.card ≤ (patternMatrix (indexGadget q) h).rank := by
  classical
  let rowMap : (K → Fin (q + 1)) → (Fin N → Fin (q + 1)) :=
    fun a i => if hi : i ∈ K then a ⟨i, hi⟩ else 0
  let colMap : (K → Fin (q + 1)) → (Fin N → Fin (q + 1) → Bool) :=
    fun b i => if hi : i ∈ K then (fun t => decide (b ⟨i, hi⟩ ≠ 0 ∧ t = b ⟨i, hi⟩))
      else fun _ => false
  let M := (patternMatrix (indexGadget q) h).submatrix rowMap colMap
  let Pm : Matrix (K → Fin (q + 1)) (K → Fin (q + 1)) F :=
    Matrix.of fun a x => ∏ i, rowKer (a i) (x i)
  let Qm : Matrix (K → Fin (q + 1)) (K → Fin (q + 1)) F :=
    Matrix.of fun b a' => ∏ i, colKer (b i) (a' i)
  let term : Finset (Fin N) → Matrix (K → Fin (q + 1)) (K → Fin (q + 1)) F :=
    fun T => Matrix.of fun x b => ∏ i : K, termKer T i.1 (x i) (b i)
  let S' := S.filter (· ⊆ K)
  -- Step 1: the submatrix is a combination of the monomials contained in `K`.
  have hM : M = ∑ T ∈ S', coef T • term T := by
    ext x b
    simp only [M, Matrix.submatrix_apply, patternMatrix, Matrix.of_apply, hrep, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, S', Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with hTK
    · congr 1
      unfold boolMonomial
      let f : Fin N → F := fun i => if i ∈ T then
        (if liftZ (indexGadget q) (rowMap x) (colMap b) i = true then (1 : F) else 0) else 1
      calc (∏ i ∈ T, if liftZ (indexGadget q) (rowMap x) (colMap b) i = true then (1 : F) else 0)
          = ∏ i ∈ T, f i := Finset.prod_congr rfl fun i hi => by simp [f, hi]
        _ = ∏ i ∈ K, f i := Finset.prod_subset hTK fun i _ hi => by simp [f, hi]
        _ = ∏ i : K, f i.1 := (Finset.prod_coe_sort K f).symm
        _ = ∏ i : K, termKer T i.1 (x i) (b i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            have hz : liftZ (indexGadget q) (rowMap x) (colMap b) i.1 =
                decide (b i ≠ 0 ∧ x i = b i) := by
              simp [liftZ, indexGadget, rowMap, colMap, i.2]
            simp only [f, termKer, ptrKer, hz, decide_eq_true_eq]
    · obtain ⟨i, hiT, hiK⟩ := Finset.not_subset.mp hTK
      have : boolMonomial (F := F) T (liftZ (indexGadget q) (rowMap x) (colMap b)) = 0 := by
        unfold boolMonomial
        refine Finset.prod_eq_zero hiT ?_
        simp [liftZ, indexGadget, colMap, hiK]
      rw [this, mul_zero]
  -- Step 2: the row and column operations diagonalize the submatrix.
  let d : (K → Fin (q + 1)) → F := fun a => ∑ T ∈ S', coef T * ∏ i : K, diagKer T i.1 (a i) (a i)
  have hdiag : Pm * M * Qm = Matrix.diagonal d := by
    rw [hM, Matrix.mul_sum, Matrix.sum_mul]
    ext a a'
    rw [Matrix.sum_apply]
    have hterm : ∀ T, (Pm * (coef T • term T) * Qm) a a' =
        coef T * ∏ i : K, diagKer T i.1 (a i) (a' i) := by
      intro T
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      congr 1
      exact (prod_kernel_mul_apply (F := F) (fun _ : K => rowKer) (fun i : K => termKer T i.1)
        (fun _ : K => colKer) a a').trans
        (Finset.prod_congr rfl fun i _ => coord_termKer T i.1 (a i) (a' i))
    simp only [hterm]
    by_cases haa : a = a'
    · subst haa
      simp [d]
    · rw [Matrix.diagonal_apply_ne _ haa]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp haa
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (diagKer_eq_zero_of_ne T i.1 hi), mul_zero]
  -- Step 3: the diagonal entry at a pointer vector nonzero on all of `K` is `coef K`.
  have hd : ∀ a : K → Fin (q + 1), (∀ i, a i ≠ 0) → d a = coef K := by
    intro a ha
    have hKS' : K ∈ S' := Finset.mem_filter.mpr ⟨hK, subset_refl K⟩
    simp only [d]
    rw [Finset.sum_eq_single K]
    · have : ∏ i : K, diagKer (F := F) K i.1 (a i) (a i) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [diagKer, ptrKer, i.2, ha i]
      rw [this, mul_one]
    · intro T hT hTK
      have hTsub : T ⊆ K := (Finset.mem_filter.mp hT).2
      obtain ⟨i, hiK, hiT⟩ : ∃ i ∈ K, i ∉ T :=
        Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTK⟩)
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨i, hiK⟩)
        (by simp [diagKer, hiT, ha ⟨i, hiK⟩]), mul_zero]
    · intro hnot
      exact absurd hKS' hnot
  -- Step 4: count.
  have hcount : Fintype.card {a : K → Fin (q + 1) // ∀ i, a i ≠ 0} = q ^ K.card := by
    rw [Fintype.card_congr
      (Equiv.subtypePiEquivPi (p := fun (_ : K) (t : Fin (q + 1)) => t ≠ 0))]
    simp [Fintype.card_subtype_compl]
  calc q ^ K.card = Fintype.card {a : K → Fin (q + 1) // ∀ i, a i ≠ 0} := hcount.symm
    _ ≤ Fintype.card {a : K → Fin (q + 1) // d a ≠ 0} :=
        Fintype.card_le_of_injective (fun a => ⟨a.1, by rw [hd a.1 a.2]; exact hcoef⟩)
          (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
    _ = (Matrix.diagonal d).rank := (Matrix.rank_diagonal d).symm
    _ = (Pm * M * Qm).rank := by rw [hdiag]
    _ ≤ M.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ ≤ (patternMatrix (indexGadget q) h).rank := Matrix.rank_submatrix_le _ _ _

end IndexGadget

/-! ## Section 5: The algebraic-gap lifting theorem -/

section GapLifting

variable {F : Type} [Field F] {N : Nat} {C : Type} [Fintype C]

/-- An **algebraic gap witness** for `Φ` over `F` with parameters `(D, d, M)`. It is a function `h`
on the Boolean cube with a representation containing a monomial of degree `D` with nonzero
coefficient. Its restriction to each bad scope assignment of each constraint has a representation
with at most `M` monomials, each of degree at most `d`. -/
structure AlgebraicGapWitness (F : Type) [Field F] (Φ : LocalCSP N C) (D d M : Nat) where
  -- The witness function on the Boolean cube.
  h : (Fin N → Bool) → F
  -- The monomial family of the global representation.
  S : Finset (Finset (Fin N))
  -- The coefficients of the global representation.
  coef : Finset (Fin N) → F
  -- The global representation.
  rep : ∀ z, h z = ∑ T ∈ S, coef T * boolMonomial T z
  -- The high-degree monomial.
  K : Finset (Fin N)
  -- The high-degree monomial occurs in the representation.
  K_mem : K ∈ S
  -- The high-degree monomial has degree `D`.
  K_card : K.card = D
  -- The high-degree monomial has a nonzero coefficient.
  coef_K : coef K ≠ 0
  -- Every restriction to a bad scope assignment has a small low-degree representation.
  restrict_rep : ∀ c, ∀ β ∈ badPatterns Φ c, ∃ S' : Finset (Finset (Fin N)),
    HasMonomialRep (fun z => h (override Φ c β z)) S' ∧ (∀ T ∈ S', T.card ≤ d) ∧ S'.card ≤ M

/-- The number of input variables of the lifted function is `∑_c |X₀| ^ |scope c|`. -/
theorem liftNumVars_eq (Φ : LocalCSP N C) (X₀ : Type) [Fintype X₀] [DecidableEq X₀] :
    liftNumVars Φ X₀ = ∑ c, Fintype.card X₀ ^ (Φ.scope c).card := by
  simp [liftNumVars, Fintype.card_sigma]

/-- **Lifting theorem for algebraic gaps (Pitassi–Robere and Robere–Pitassi–Rossman–Cook, rank
form), separating version.** Let `Φ` have at most `B` bad scope assignments per constraint, and let
`W` be an algebraic gap witness with parameters `(D, d, M)`. Then every monotone span program over
`F` that separates `Search(Φ) ∘ Ind_{q+1}^N` satisfies `q ^ D ≤ size P * (B * (M * (q + 1) ^ d))`.

The index gadget lifts the degree-`D` monomial to rank at least `q ^ D`
(`rank_pattern_index_ge`). Each restriction has rank at most `M * (q + 1) ^ d`
(`rank_pattern_le_of_degree`). The lifting reduction (`rank_pattern_le_size_mul_of_separates`)
compares the two. -/
theorem gap_lifting_of_separates {Φ : LocalCSP N C} {D d M : Nat}
    (W : AlgebraicGapWitness F Φ D d M) {B : Nat} (hB : ∀ c, (badPatterns Φ c).card ≤ B) (q : Nat)
    {P : MonotoneSpanProgram F (liftNumVars Φ (Fin (q + 1)))}
    (hP : MSPSeparatesLift Φ (indexGadget q) P) :
    q ^ D ≤ P.size * (B * (M * (q + 1) ^ d)) := by
  have hlow := rank_pattern_index_ge (q := q) W.rep W.K_mem W.coef_K
  have hρ : ∀ c, restrictionRank Φ (indexGadget q) W.h c ≤ B * (M * (q + 1) ^ d) := by
    intro c
    unfold restrictionRank
    calc ∑ β ∈ badPatterns Φ c,
          (patternMatrix (indexGadget q) (fun z => W.h (override Φ c β z))).rank
        ≤ ∑ _β ∈ badPatterns Φ c, M * (q + 1) ^ d := Finset.sum_le_sum fun β hβ => by
          obtain ⟨S', hrep, hdeg, hM⟩ := W.restrict_rep c β hβ
          simpa using rank_pattern_le_of_degree (indexGadget q) hrep hdeg hM (by simp)
      _ = (badPatterns Φ c).card * (M * (q + 1) ^ d) := by simp
      _ ≤ B * (M * (q + 1) ^ d) := Nat.mul_le_mul_right _ (hB c)
  have hup := rank_pattern_le_size_mul_of_separates (indexGadget q) hP W.h hρ
  rw [W.K_card] at hlow
  exact hlow.trans hup

/-- **Lifting theorem for algebraic gaps, computing version.** If `Φ` is unsatisfiable, then every
monotone span program over `F` computing the lifted function `f_{Φ, Fin (q + 1)}` satisfies
`q ^ D ≤ size P * (B * (M * (q + 1) ^ d))`. -/
theorem gap_lifting {Φ : LocalCSP N C} (hU : Φ.Unsat) {D d M : Nat}
    (W : AlgebraicGapWitness F Φ D d M) {B : Nat} (hB : ∀ c, (badPatterns Φ c).card ≤ B) (q : Nat)
    {P : MonotoneSpanProgram F (liftNumVars Φ (Fin (q + 1)))}
    (hP : MSPComputes P (liftedFn Φ (Fin (q + 1)))) :
    q ^ D ≤ P.size * (B * (M * (q + 1) ^ d)) :=
  gap_lifting_of_separates W hB q (separatesLift_of_computes hU (indexGadget q) hP)

/-- **Gap lifting for monotone formulas.** Under the hypotheses of `gap_lifting`, every monotone
formula computing the lifted function has at least `q ^ D / (B * M * (q + 1) ^ d)` variable
leaves. -/
theorem gap_lifting_formula {Φ : LocalCSP N C} (hU : Φ.Unsat) {D d M : Nat}
    (W : AlgebraicGapWitness F Φ D d M) {B : Nat} (hB : ∀ c, (badPatterns Φ c).card ≤ B) (q : Nat)
    (φ : PNP.MonotoneKWAndRazborovBarrier.MonoFormula (liftNumVars Φ (Fin (q + 1))))
    (hφ : ∀ u, φ.eval u = liftedFn Φ (Fin (q + 1)) u) :
    q ^ D ≤ varLeaves φ * (B * (M * (q + 1) ^ d)) := by
  obtain ⟨P, hP, hsize⟩ := formula_to_msp F φ
  have hPf : MSPComputes P (liftedFn Φ (Fin (q + 1))) := fun u => (hP u).trans (by rw [hφ u])
  exact (gap_lifting hU W hB q hPf).trans (Nat.mul_le_mul_right _ hsize)

/-- **Gap lifting for monotone formula depth.** Under the same hypotheses,
`q ^ D ≤ 2 ^ depth φ * (B * (M * (q + 1) ^ d))`. -/
theorem gap_lifting_depth {Φ : LocalCSP N C} (hU : Φ.Unsat) {D d M : Nat}
    (W : AlgebraicGapWitness F Φ D d M) {B : Nat} (hB : ∀ c, (badPatterns Φ c).card ≤ B) (q : Nat)
    (φ : PNP.MonotoneKWAndRazborovBarrier.MonoFormula (liftNumVars Φ (Fin (q + 1))))
    (hφ : ∀ u, φ.eval u = liftedFn Φ (Fin (q + 1)) u) :
    q ^ D ≤ 2 ^ φ.depth * (B * (M * (q + 1) ^ d)) :=
  (gap_lifting_formula hU W hB q φ hφ).trans
    (Nat.mul_le_mul_right _ (varLeaves_le_two_pow_depth φ))

end GapLifting

/-! ## Section 6: Nullstellensatz refutations and the degree of algebraic gaps -/

section Nullstellensatz

variable {F : Type} [Field F] {N : Nat} {C : Type} [Fintype C]

/-- `h` has **degree at most `e`** on the Boolean cube: some monomial representation of `h` uses
only monomials of degree at most `e`. -/
def HasDegLE (h : (Fin N → Bool) → F) (e : Nat) : Prop :=
  ∃ S : Finset (Finset (Fin N)), (∀ T ∈ S, T.card ≤ e) ∧ HasMonomialRep h S

/-- Degree bounds are monotone in the bound. -/
theorem HasDegLE.mono {h : (Fin N → Bool) → F} {e e' : Nat} (hh : HasDegLE h e) (hle : e ≤ e') :
    HasDegLE h e' := by
  obtain ⟨S, hS, hrep⟩ := hh
  exact ⟨S, fun T hT => (hS T hT).trans hle, hrep⟩

/-- The zero function has every degree bound. -/
theorem hasDegLE_zero (e : Nat) : HasDegLE (fun _ : Fin N → Bool => (0 : F)) e :=
  ⟨∅, by simp, ⟨fun _ => 0, by simp⟩⟩

/-- A scaled monomial of degree at most `e` has degree at most `e`. -/
theorem hasDegLE_monomial (a : F) {V : Finset (Fin N)} {e : Nat} (hV : V.card ≤ e) :
    HasDegLE (fun z => a * boolMonomial V z) e :=
  ⟨{V}, by simpa using hV, ⟨fun _ => a, by simp⟩⟩

/-- Degree bounds are closed under addition. -/
theorem HasDegLE.add {f g : (Fin N → Bool) → F} {e : Nat} (hf : HasDegLE f e)
    (hg : HasDegLE g e) : HasDegLE (fun z => f z + g z) e := by
  classical
  obtain ⟨Sf, hSf, cf, hcf⟩ := hf
  obtain ⟨Sg, hSg, cg, hcg⟩ := hg
  refine ⟨Sf ∪ Sg, fun T hT => ?_, fun T => (if T ∈ Sf then cf T else 0) +
    (if T ∈ Sg then cg T else 0), fun z => ?_⟩
  · rcases Finset.mem_union.mp hT with h | h
    · exact hSf T h
    · exact hSg T h
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right, ← hcf, ← hcg]

/-- Degree bounds are closed under finite sums. -/
theorem hasDegLE_sum {ι : Type} (s : Finset ι) {f : ι → (Fin N → Bool) → F} {e : Nat}
    (hf : ∀ i ∈ s, HasDegLE (f i) e) : HasDegLE (fun z => ∑ i ∈ s, f i z) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDegLE_zero (F := F) (N := N) e
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert ha] using h1.add h2

/-- On the Boolean cube, the product of two monomials is the monomial of the union. -/
theorem boolMonomial_mul (T U : Finset (Fin N)) (z : Fin N → Bool) :
    (boolMonomial T z : F) * boolMonomial U z = boolMonomial (T ∪ U) z := by
  classical
  by_cases hall : ∀ i ∈ T ∪ U, z i = true
  · have hT : (boolMonomial T z : F) = 1 := Finset.prod_eq_one fun i hi => by
      simp [hall i (Finset.mem_union_left U hi)]
    have hU : (boolMonomial U z : F) = 1 := Finset.prod_eq_one fun i hi => by
      simp [hall i (Finset.mem_union_right T hi)]
    have hTU : (boolMonomial (T ∪ U) z : F) = 1 := Finset.prod_eq_one fun i hi => by
      simp [hall i hi]
    rw [hT, hU, hTU, one_mul]
  · push Not at hall
    obtain ⟨i, hi, hzi⟩ := hall
    have hzi' : z i = false := by simpa using hzi
    have hTU : (boolMonomial (T ∪ U) z : F) = 0 :=
      Finset.prod_eq_zero hi (by simp [hzi'])
    rw [hTU]
    rcases Finset.mem_union.mp hi with h | h
    · rw [show (boolMonomial T z : F) = 0 from Finset.prod_eq_zero h (by simp [hzi']), zero_mul]
    · rw [show (boolMonomial U z : F) = 0 from Finset.prod_eq_zero h (by simp [hzi']), mul_zero]

/-- Degree bounds add under multiplication. -/
theorem HasDegLE.mul {f g : (Fin N → Bool) → F} {e₁ e₂ : Nat} (hf : HasDegLE f e₁)
    (hg : HasDegLE g e₂) : HasDegLE (fun z => f z * g z) (e₁ + e₂) := by
  classical
  obtain ⟨Sf, hSf, cf, hcf⟩ := hf
  obtain ⟨Sg, hSg, cg, hcg⟩ := hg
  have hexp : (fun z => f z * g z) = fun z => ∑ T ∈ Sf, ∑ U ∈ Sg,
      (cf T * cg U) * boolMonomial (T ∪ U) z := by
    funext z
    rw [hcf z, hcg z, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
    rw [← boolMonomial_mul]
    ring
  rw [hexp]
  refine hasDegLE_sum Sf fun T hT => hasDegLE_sum Sg fun U hU => hasDegLE_monomial _ ?_
  exact (Finset.card_union_le T U).trans (Nat.add_le_add (hSf T hT) (hSg U hU))

/-- Degree bounds add over finite products. -/
theorem hasDegLE_prod {ι : Type} (s : Finset ι) {f : ι → (Fin N → Bool) → F}
    (hf : ∀ i ∈ s, HasDegLE (f i) 1) : HasDegLE (fun z => ∏ i ∈ s, f i z) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨{∅}, by simp, ⟨fun _ => 1, fun z => by simp [boolMonomial]⟩⟩
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have := h1.mul h2
      simpa [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm] using this

/-- The indicator that `z` agrees with `β` on the scope of `c`. -/
def scopeInd (Φ : LocalCSP N C) (c : C) (β : Φ.scope c → Bool) (z : Fin N → Bool) : F :=
  ∏ i : Φ.scope c, if z i = β i then 1 else 0

omit [Fintype C] in
/-- The scope indicator of a constraint has degree at most the size of its scope. -/
theorem hasDegLE_scopeInd (Φ : LocalCSP N C) (c : C) (β : Φ.scope c → Bool) :
    HasDegLE (scopeInd (F := F) Φ c β) (Φ.scope c).card := by
  classical
  have := hasDegLE_prod (F := F) (N := N) (Finset.univ : Finset (Φ.scope c))
    (f := fun i z => if z i = β i then (1 : F) else 0) fun i _ => by
      by_cases hb : β i = true
      · refine ⟨{{i.1}}, by simp, ⟨fun _ => 1, fun z => ?_⟩⟩
        cases hz : z i.1 <;> simp [boolMonomial, hz, hb]
      · refine ⟨{∅, {i.1}}, by simp, ⟨fun T => if T = ∅ then 1 else -1, fun z => ?_⟩⟩
        have hne : (∅ : Finset (Fin N)) ≠ {i.1} := by simp
        rw [Finset.sum_pair hne]
        cases hz : z i.1 <;> simp_all [boolMonomial]
  have hcard : (Finset.univ : Finset (Φ.scope c)).card = (Φ.scope c).card := by simp
  rw [hcard] at this
  exact this

/-- The indicator that `z` violates constraint `c`. -/
def violInd (Φ : LocalCSP N C) (c : C) (z : Fin N → Bool) : F :=
  if Φ.Violates z c then 1 else 0

/-- A **Nullstellensatz refutation of degree `d`** of `Φ` over `F`, in multilinear form on the
Boolean cube: coefficient functions `p_c` with `∑_c p_c · [c violated] = 1` and each product
`p_c · [c violated]` of degree at most `d`. For a CNF, `[c violated]` is the clause polynomial
`∏_{ℓ ∈ c} (1 - ℓ)`, and the Boolean axioms `z_i ^ 2 = z_i` of the Hilbert form are absorbed by
multilinearization, which cannot raise degree. -/
def NSRefutation (F : Type) [Field F] (Φ : LocalCSP N C) (d : Nat) : Prop :=
  ∃ p : C → (Fin N → Bool) → F, (∀ z, ∑ c, p c z * violInd Φ c z = 1) ∧
    ∀ c, HasDegLE (fun z => p c z * violInd Φ c z) d

omit [Fintype C] in
/-- Splitting `[c violated] · h` over the bad scope assignments of `c`. -/
theorem violInd_mul_eq_sum (Φ : LocalCSP N C) (c : C) (h : (Fin N → Bool) → F)
    (z : Fin N → Bool) :
    violInd Φ c z * h z =
      ∑ β ∈ badPatterns Φ c, scopeInd Φ c β z * h (override Φ c β z) := by
  classical
  have hind : ∀ β : Φ.scope c → Bool, (scopeInd Φ c β z : F) =
      if Φ.restrict c z = β then 1 else 0 := by
    intro β
    unfold scopeInd
    by_cases hβ : Φ.restrict c z = β
    · rw [ite_eq_left hβ]
      exact Finset.prod_eq_one fun i _ => by simp [← hβ, LocalCSP.restrict]
    · rw [ite_eq_right hβ]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [LocalCSP.restrict] at hi; simp [hi])
  have hov : override Φ c (Φ.restrict c z) z = z := by
    funext i
    unfold override
    split_ifs <;> rfl
  simp only [hind, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  unfold violInd LocalCSP.Violates
  by_cases hb : Φ.bad c (Φ.restrict c z) = true
  · simp [badPatterns, hb, hov]
  · simp [badPatterns, hb]

/-- **Algebraic gaps have degree at most NS degree plus width plus restriction degree.** If `Φ`
has a Nullstellensatz refutation of degree `d`, every constraint has scope size at most `w`, and
every restriction of `h` to a bad scope assignment has degree at most `d'`, then `h` has degree
at most `d + (w + d')`. Multiply `h` by `1 = ∑_c p_c [c violated]` and split each product over the
bad scope assignments. -/
theorem hasDegLE_of_nsRefutation {Φ : LocalCSP N C} {d w d' : Nat} (hNS : NSRefutation F Φ d)
    (hw : ∀ c, (Φ.scope c).card ≤ w) {h : (Fin N → Bool) → F}
    (hres : ∀ c, ∀ β ∈ badPatterns Φ c, HasDegLE (fun z => h (override Φ c β z)) d') :
    HasDegLE h (d + (w + d')) := by
  obtain ⟨p, hsum, hdeg⟩ := hNS
  have hexp : h = fun z => ∑ c, (p c z * violInd Φ c z) *
      ∑ β ∈ badPatterns Φ c, scopeInd Φ c β z * h (override Φ c β z) := by
    funext z
    calc h z = (∑ c, p c z * violInd Φ c z) * h z := by rw [hsum z, one_mul]
      _ = ∑ c, (p c z * violInd Φ c z) * (violInd Φ c z * h z) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          unfold violInd
          split_ifs <;> ring
      _ = _ := by simp only [violInd_mul_eq_sum]
  rw [hexp]
  refine hasDegLE_sum _ fun c _ => (hdeg c).mul ?_
  refine hasDegLE_sum _ fun β hβ => ?_
  exact ((hasDegLE_scopeInd Φ c β).mul (hres c β hβ)).mono (Nat.add_le_add_right (hw c) _)

/-- A function of degree at most `e` has an index-gadget pattern matrix of rank at most
`2 ^ N * (q + 1) ^ e`. -/
theorem rank_pattern_index_le_of_hasDegLE {h : (Fin N → Bool) → F} {e : Nat}
    (hh : HasDegLE h e) (q : Nat) :
    (patternMatrix (indexGadget q) h).rank ≤ 2 ^ N * (q + 1) ^ e := by
  obtain ⟨S, hS, hrep⟩ := hh
  have hcard : S.card ≤ 2 ^ N := by
    calc S.card ≤ (Finset.univ : Finset (Finset (Fin N))).card :=
          Finset.card_le_card (Finset.subset_univ S)
      _ = 2 ^ N := by simp
  simpa using rank_pattern_le_of_degree (indexGadget q) hrep hS hcard (by simp)

/-- **Algebraic gap witnesses certify Nullstellensatz degree lower bounds.** If `Φ` has width at
most `w` and an algebraic gap witness with parameters `(D, d', M)`, then `Φ` has no
Nullstellensatz refutation of degree `d` unless `D ≤ d + w + d'`.

The proof avoids uniqueness of multilinear representations. A degree-`d` refutation would give `h`
degree at most `e = d + w + d'`, so `rank (patternMatrix (indexGadget q) h) ≤ 2 ^ N * (q + 1) ^ e`
for every `q`. The degree-`D` monomial forces this rank to be at least `q ^ D`, which is impossible
at `q = 2 ^ (N + e) + 1` when `D > e`. -/
theorem gap_degree_le_of_nsRefutation {Φ : LocalCSP N C} {d w : Nat} (hNS : NSRefutation F Φ d)
    (hw : ∀ c, (Φ.scope c).card ≤ w) {D d' M : Nat} (W : AlgebraicGapWitness F Φ D d' M) :
    D ≤ d + w + d' := by
  by_contra hlt
  push Not at hlt
  set e := d + (w + d') with he
  have hDe : e + 1 ≤ D := by omega
  have hdeg : HasDegLE W.h e := hasDegLE_of_nsRefutation hNS hw fun c β hβ => by
    obtain ⟨S', hrep, hS', -⟩ := W.restrict_rep c β hβ
    exact ⟨S', hS', hrep⟩
  set q := 2 ^ (N + e) + 1 with hq
  have hlow := rank_pattern_index_ge (q := q) W.rep W.K_mem W.coef_K
  have hup := rank_pattern_index_le_of_hasDegLE hdeg q
  rw [W.K_card] at hlow
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.le_add_left 1 _
  have h1 : q ^ (e + 1) ≤ q ^ D := Nat.pow_le_pow_right hq1 hDe
  have h2 : (q + 1) ^ e ≤ 2 ^ e * q ^ e := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) e
  have hchain : q * q ^ e ≤ 2 ^ (N + e) * q ^ e := by
    calc q * q ^ e = q ^ (e + 1) := by ring
      _ ≤ 2 ^ N * (q + 1) ^ e := h1.trans (hlow.trans hup)
      _ ≤ 2 ^ N * (2 ^ e * q ^ e) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (N + e) * q ^ e := by rw [pow_add]; ring
  have hpos : 0 < q ^ e := pow_pos hq1 e
  have := Nat.le_of_mul_le_mul_right hchain hpos
  omega

end Nullstellensatz

end PNP.PitassiRobereNSLiftingCore
