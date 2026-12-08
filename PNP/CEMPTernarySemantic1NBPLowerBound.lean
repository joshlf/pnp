/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SemanticReadOnceNBPRectangleCore
import PNP.AlgebrizationBarrier
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Ternary `|D| = 3` Semantic `1-NBP` Exponential Lower Bound (CEMP '16)

This module proves an unconditional `2^{\Omega(n)}` size lower bound for **ternary semantic
read-once nondeterministic branching programs** (`SemanticNBP n 3` satisfying
`IsSemanticReadOnceAccept`), matching Cook, Edmonds, Medabalimi, and Pitassi (2016,
`doi:10.4230/LIPIcs.ICALP.2016.36`):

1. **`ZMod 3` Quadratic Forms & Coordinate Sensitivity (`Section 1`):**
   Defines explicit `r = 900` quadratic forms `quadEval` over `ZMod 3` whose first coordinate `j = 0`
   contains the full diagonal sum `∑ i, x i * x i`. Using Schwartz–Zippel over `ZMod 3`
   (`PNP.AlgebrizationBarrier.schwartzZippel_exists_nonzero_of_deg_lt isPrimeModulus_3`), proves
   that no accepting fiber of `quadEval` can be constant along any coordinate `i`, forcing every
   consistent accepting path of a semantic `1-NBP` to query all `n` variables (`p.length = n`).
2. **Disjoint-Cut Bilinearity & Constructive `F_3` Dual-Basis Counting (`Section 2`):**
   Proves elementary linear-independence extraction (`|V| ≥ 3^t`), constructive dual-basis
   orthogonalization over `ZMod 3` (via `a * a = 1` for `a ≠ 0`), and an exact bijection (`Equiv`)
   showing that any `(d, cp)` pair of linearly independent differences across disjoint sets `(S, T)`
   kills `3^{r * d * cp}` fraction of quadratic-form matrices.
3. **Matrix Existence & Fiber Pigeonhole (`Section 3`):**
   Proves by finite union bound that for `n ≥ 7000` (`q = n / 1000`), there exists a deterministic
   choice of matrix `A` and target vector `c : Fin 900 → ZMod 3` (`hardTernaryFn n`) with
   `|(hardTernaryFn n)⁻¹(true)| * 3^900 ≥ 3^n` and no large biclique (`≥ 3^q × 3^{40q}`) across
   balanced partitions.
4. **Two-Cut `2^{\Omega(n)}` Semantic `1-NBP` Lower Bound (`Section 4`):**
   Combines `twoCut_partition_decompose` from `PNP.SemanticReadOnceNBPRectangleCore` with exact
   `add_pow` binomial and two-step trinomial bounds (`(7 + 9 + 9)^n = 25^n`) across all four cut
   cases to prove `2 ^ (n / 1020000) ≤ P.numVertices` unconditionally for every `n : Nat` (and
   `2 ^ (n / 2000) ≤ P.numVertices` for `n ≥ 1020000`).
-/

namespace PNP.CEMPTernarySemantic1NBPLowerBound

open PNP.SemanticReadOnce
open PNP.AlgebrizationBarrier

/-! ## Section 1: `ZMod 3` Arithmetic, Quadratic Forms, and Sensitivity -/

/-- Number of simultaneous `ZMod 3` quadratic forms used to define `hardTernaryFn n`. -/
@[irreducible] def cempNumForms : Nat := 900

instance : NeZero cempNumForms := ⟨by unfold cempNumForms; decide⟩

/-- Every nonzero element of `ZMod 3` is its own multiplicative inverse (`a * a = 1`). -/
theorem zmod3_sq_eq_one {a : ZMod 3} (ha : a ≠ 0) : a * a = 1 := by
  have h : ∀ x : ZMod 3, x = 0 ∨ x * x = 1 := by decide
  rcases h a with rfl | h1
  · exact absurd rfl ha
  · exact h1

/-- Canonical injection from `Fin 3` to `ZMod 3`. -/
def toZMod3 (x : Fin 3) : ZMod 3 := ⟨x.1, x.2⟩

/-- Canonical inverse projection from `ZMod 3` to `Fin 3`. -/
def ofZMod3 (z : ZMod 3) : Fin 3 := ⟨z.val, z.isLt⟩

/-- `ofZMod3 (toZMod3 x) = x`. -/
@[simp] theorem ofZMod3_toZMod3 (x : Fin 3) : ofZMod3 (toZMod3 x) = x := by
  ext; rfl

/-- `toZMod3 (ofZMod3 z) = z`. -/
@[simp] theorem toZMod3_ofZMod3 (z : ZMod 3) : toZMod3 (ofZMod3 z) = z :=
  Fin.ext rfl

/-- Pointwise lifting of `Fin n → Fin 3` to `Fin n → ZMod 3`. -/
def toZMod3Vec {n : Nat} (x : Fin n → Fin 3) : Fin n → ZMod 3 :=
  fun i => toZMod3 (x i)

/-- Pointwise projection of `Fin n → ZMod 3` to `Fin n → Fin 3`. -/
def ofZMod3Vec {n : Nat} (y : Fin n → ZMod 3) : Fin n → Fin 3 :=
  fun i => ofZMod3 (y i)

/-- Equivalence `(Fin n → Fin 3) ≃ (Fin n → ZMod 3)`. -/
def fin3VecEquivZMod3 (n : Nat) : (Fin n → Fin 3) ≃ (Fin n → ZMod 3) where
  toFun := toZMod3Vec
  invFun := ofZMod3Vec
  left_inv x := funext fun i => ofZMod3_toZMod3 (x i)
  right_inv y := funext fun i => toZMod3_ofZMod3 (y i)

/-- Ordered index pairs `(a, b)` with `a < b` in `Fin n`. -/
abbrev EdgePair (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

/-- System of `cempNumForms` upper-triangular quadratic forms over `ZMod 3` on `n` variables. -/
abbrev QuadMatrix (n : Nat) := Fin cempNumForms → EdgePair n → ZMod 3

/-- Evaluate the `j`-th quadratic form on `x : Fin n → ZMod 3`. Form `j = 0` adds the full
diagonal sum `∑ i, x i * x i` so that no fiber of `quadEval A` can ever be constant along any
single coordinate. -/
def quadEval {n : Nat} (A : QuadMatrix n) (j : Fin cempNumForms)
    (x : Fin n → ZMod 3) : ZMod 3 :=
  (if j.1 = 0 then ∑ i : Fin n, x i * x i else 0) +
    ∑ p : EdgePair n, A j p * x p.1.1 * x p.1.2

/-- Symmetric off-diagonal lookup for `A j` on unordered distinct indices `a, b`. -/
def symEntry {n : Nat} (A : QuadMatrix n) (j : Fin cempNumForms) (a b : Fin n) : ZMod 3 :=
  if h1 : a < b then A j ⟨(a, b), h1⟩
  else if h2 : b < a then A j ⟨(b, a), h2⟩
  else 0

/-- Any quadratic form `quadEval A 0` varied along a single coordinate `i` equals a monic degree-2
univariate polynomial over `ZMod 3`, so by Schwartz–Zippel
(`schwartzZippel_exists_nonzero_of_deg_lt isPrimeModulus_3`) no fiber `quadEval A 0 · = t` can hold
simultaneously for all `v : ZMod 3`. -/
theorem quadEval_zero_not_constant_on_coord {n : Nat} (A : QuadMatrix n)
    (y : Fin n → ZMod 3) (i : Fin n) (t : ZMod 3) :
    ∃ v : ZMod 3, quadEval A 0 (Function.update y i v) ≠ t := by
  let diagRest : ZMod 3 := ∑ j : Fin n, if j = i then 0 else y j * y j
  let linCoeff : ZMod 3 := ∑ p : EdgePair n,
    if p.1.1 = i then A 0 p * y p.1.2
    else if p.1.2 = i then A 0 p * y p.1.1
    else 0
  let constEdges : ZMod 3 := ∑ p : EdgePair n,
    if p.1.1 ≠ i ∧ p.1.2 ≠ i then A 0 p * y p.1.1 * y p.1.2 else 0
  let c0 : ZMod 3 := diagRest + constEdges - t
  let P : PolyTower 3 1 := PolyTower.poly
    [PolyTower.scalar c0, PolyTower.scalar linCoeff, PolyTower.scalar 1]
  have hP_nz : P.isZero = false := by
    dsimp only [P, PolyTower.isZero]
    have h1 : decide ((1 : ZMod 3) = 0) = false := by decide
    simp only [List.all_cons, List.all_nil, Bool.and_true, h1, Bool.and_false]
  have hP_deg : P.totalDeg < 3 := by
    change PolyTower.listTotalDeg PolyTower.totalDeg 0
      [PolyTower.scalar c0, PolyTower.scalar linCoeff, PolyTower.scalar 1] < 3
    simp only [PolyTower.listTotalDeg, PolyTower.isZero, PolyTower.totalDeg]
    have h1 : decide ((1 : ZMod 3) = 0) = false := by decide
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> omega
  rcases schwartzZippel_exists_nonzero_of_deg_lt isPrimeModulus_3 P hP_nz hP_deg with ⟨w, hw⟩
  refine ⟨w 0, fun heq => hw ?_⟩
  have hdiag : (∑ j : Fin n, Function.update y i (w 0) j * Function.update y i (w 0) j) =
      diagRest + w 0 * w 0 := by
    have hsep : (∑ j : Fin n, Function.update y i (w 0) j * Function.update y i (w 0) j) =
        ∑ j : Fin n, ((if j = i then w 0 * w 0 else 0) +
          (if j = i then 0 else y j * y j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update, hj]
    rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i (fun _ => w 0 * w 0)]
    simp [Finset.mem_univ, diagRest, add_comm]
  have hedges : (∑ p : EdgePair n,
        A 0 p * Function.update y i (w 0) p.1.1 * Function.update y i (w 0) p.1.2) =
      constEdges + w 0 * linCoeff := by
    have hterm : ∀ p : EdgePair n,
        A 0 p * Function.update y i (w 0) p.1.1 * Function.update y i (w 0) p.1.2 =
        (if p.1.1 ≠ i ∧ p.1.2 ≠ i then A 0 p * y p.1.1 * y p.1.2 else 0) +
          w 0 * (if p.1.1 = i then A 0 p * y p.1.2
            else if p.1.2 = i then A 0 p * y p.1.1 else 0) := by
      intro p
      have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      by_cases h1 : p.1.1 = i <;> by_cases h2 : p.1.2 = i
      · exact absurd (h1.trans h2.symm) hne
      · simp [Function.update, h1, h2]; ring
      · simp [Function.update, h1, h2]; ring
      · simp [Function.update, h1, h2]
    rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_add_distrib, ← Finset.mul_sum]
  have heval : P.eval w = quadEval A 0 (Function.update y i (w 0)) - t := by
    have hp : P.eval w = c0 + w 0 * (linCoeff + w 0 * (1 + w 0 * 0)) := rfl
    rw [hp]
    unfold quadEval
    have hj0 : ((0 : Fin cempNumForms).1 = 0) := Nat.zero_mod cempNumForms
    rw [ite_eq_left_of_eq_true _ _ (eq_true hj0), hdiag, hedges]
    dsimp only [c0]
    ring
  rw [heval, heq, sub_self]

/-- Any semantic `1-NBP` accepting a subset of `{x | quadEval A 0 (toZMod3Vec x) = t}` forces
every consistent accepting path to query all `n` coordinates (`p.length = n`). -/
theorem all_vars_queried_of_quadEval {n : Nat} {P : SemanticNBP n 3}
    {f : (Fin n → Fin 3) → Bool} (hacc : Accepts P f) (hsem : IsSemanticReadOnceAccept P)
    (A : QuadMatrix n) (t : ZMod 3)
    (hf : ∀ x, f x = true → quadEval A 0 (toZMod3Vec x) = t) :
    ∀ x p, AcceptsPath P x p → p.length = n := by
  intro x p hp
  have hro : PathReadOnce p := hsem x p hp
  have huniv : PathVars p = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    by_contra hi_not
    rcases quadEval_zero_not_constant_on_coord A (toZMod3Vec x) i t with ⟨v, hv⟩
    let x' : Fin n → Fin 3 := Function.update x i (ofZMod3 v)
    have hcons' : PathConsistent x' p := by
      intro e he
      have he_ne : e.var ≠ i := fun h => hi_not (h ▸ mem_pathVars_iff.mpr ⟨e, he, rfl⟩)
      dsimp only [x']
      rw [Function.update_of_ne he_ne]
      exact hp.2 e he
    have hfx' : f x' = true := (hacc x').mpr ⟨p, hp.1, hcons'⟩
    have hupd : toZMod3Vec x' = Function.update (toZMod3Vec x) i v := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [toZMod3Vec, x']
      · simp [toZMod3Vec, x', Function.update, hj]
    exact hv (hupd ▸ hf x' hfx')
  rw [← pathVars_card_of_readOnce hro, huniv, Finset.card_univ, Fintype.card_fin]

/-! ## Section 2: Disjoint-Cut Bilinearity, `F_3` Independence & Dual-Basis Counting -/

/-- Disjoint glue of `u : S → ZMod 3`, `v : T → ZMod 3`, and background `w : Fin n → ZMod 3`. -/
def glueZMod3 {n : Nat} (S T : Finset (Fin n)) (u : S → ZMod 3) (v : T → ZMod 3)
    (w : Fin n → ZMod 3) : Fin n → ZMod 3 :=
  fun i => if hiS : i ∈ S then u ⟨i, hiS⟩ else if hiT : i ∈ T then v ⟨i, hiT⟩ else w i

/-- Map a disjoint pair `(a, b) ∈ S × T` to its canonical ordered `EdgePair n`. -/
def pairToEdge {n : Nat} {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    (a : S) (b : T) : EdgePair n :=
  if h1 : a.1 < b.1 then ⟨(a.1, b.1), h1⟩
  else ⟨(b.1, a.1), lt_of_le_of_ne (not_lt.mp h1)
    (fun eq : b.1 = a.1 => Finset.disjoint_left.mp hdisj a.2 (by rw [← eq]; exact b.2))⟩

/-- Partial inverse mapping an `EdgePair n` back into `S × T` if its endpoints span `S` and `T`. -/
def invPair {n : Nat} (S T : Finset (Fin n)) (p : EdgePair n) : Option (S × T) :=
  if h1 : p.1.1 ∈ S ∧ p.1.2 ∈ T then some (⟨p.1.1, h1.1⟩, ⟨p.1.2, h1.2⟩)
  else if h2 : p.1.2 ∈ S ∧ p.1.1 ∈ T then some (⟨p.1.2, h2.1⟩, ⟨p.1.1, h2.2⟩)
  else none

private theorem invPair_pairToEdge {n : Nat} {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    (a : S) (b : T) : invPair S T (pairToEdge hdisj a b) = some (a, b) := by
  unfold invPair pairToEdge
  by_cases h1 : a.1 < b.1
  · simp [h1, a.2, b.2]
  · have hbS : b.1 ∉ S := fun h => Finset.disjoint_left.mp hdisj h b.2
    simp [h1, a.2, b.2, hbS]

private theorem pairToEdge_inj {n : Nat} {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    {a1 a2 : S} {b1 b2 : T} (h : pairToEdge hdisj a1 b1 = pairToEdge hdisj a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hinv := congrArg (invPair S T) h
  rw [invPair_pairToEdge hdisj a1 b1, invPair_pairToEdge hdisj a2 b2] at hinv
  injection hinv with heq
  exact Prod.ext_iff.mp heq

private theorem invPair_eq_some_iff {n : Nat} {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    (p : EdgePair n) (a : S) (b : T) :
    invPair S T p = some (a, b) ↔ p = pairToEdge hdisj a b := by
  constructor
  · intro h
    unfold invPair at h
    by_cases h1 : p.1.1 ∈ S ∧ p.1.2 ∈ T
    · rw [dite_eq_left_of_eq_true (eq_true h1)] at h
      injection h with hp
      have ha : p.1.1 = a.1 := congrArg (fun x => x.1.1) hp
      have hb : p.1.2 = b.1 := congrArg (fun x => x.2.1) hp
      have hlt : a.1 < b.1 := ha ▸ hb ▸ p.2
      unfold pairToEdge
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      apply Subtype.ext; apply Prod.ext <;> [exact ha; exact hb]
    · rw [dite_eq_right_of_eq_false (eq_false h1)] at h
      by_cases h2 : p.1.2 ∈ S ∧ p.1.1 ∈ T
      · rw [dite_eq_left_of_eq_true (eq_true h2)] at h
        injection h with hp
        have ha : p.1.2 = a.1 := congrArg (fun x => x.1.1) hp
        have hb : p.1.1 = b.1 := congrArg (fun x => x.2.1) hp
        have hlt : b.1 < a.1 := ha ▸ hb ▸ p.2
        have hnot : ¬ a.1 < b.1 := Nat.not_lt_of_gt hlt
        unfold pairToEdge
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        apply Subtype.ext; apply Prod.ext <;> [exact hb; exact ha]
      · rw [dite_eq_right_of_eq_false (eq_false h2)] at h
        cases h
  · intro h
    subst h
    exact invPair_pairToEdge hdisj a b

/-- `symEntry` agrees with `A j (pairToEdge hdisj a b)` on disjoint `(a, b) ∈ S × T`. -/
private theorem symEntry_pairToEdge {n : Nat} {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    (A : QuadMatrix n) (j : Fin cempNumForms) (a : S) (b : T) :
    symEntry A j a.1 b.1 = A j (pairToEdge hdisj a b) := by
  unfold symEntry pairToEdge
  by_cases h1 : a.1 < b.1
  · simp [h1]
  · have hne : b.1 ≠ a.1 := fun eq => Finset.disjoint_left.mp hdisj a.2 (eq ▸ b.2)
    have h2 : b.1 < a.1 := lt_of_le_of_ne (not_lt.mp h1) hne
    simp [h1, h2]

/-- Bilinear cross-difference identity across disjoint coordinate sets `S` and `T`. -/
theorem quadEval_cross_diff {n : Nat} {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    (A : QuadMatrix n) (j : Fin cempNumForms)
    (u1 u2 : S → ZMod 3) (v1 v2 : T → ZMod 3) (w : Fin n → ZMod 3) :
    quadEval A j (glueZMod3 S T u1 v1 w) - quadEval A j (glueZMod3 S T u2 v1 w) -
      quadEval A j (glueZMod3 S T u1 v2 w) + quadEval A j (glueZMod3 S T u2 v2 w) =
      ∑ a : S, ∑ b : T, symEntry A j a.1 b.1 * (u1 a - u2 a) * (v1 b - v2 b) := by
  have hdiag : ∀ i : Fin n,
      glueZMod3 S T u1 v1 w i * glueZMod3 S T u1 v1 w i -
      glueZMod3 S T u2 v1 w i * glueZMod3 S T u2 v1 w i -
      glueZMod3 S T u1 v2 w i * glueZMod3 S T u1 v2 w i +
      glueZMod3 S T u2 v2 w i * glueZMod3 S T u2 v2 w i = 0 := by
    intro i
    by_cases hiS : i ∈ S
    · simp [glueZMod3, hiS]
    · by_cases hiT : i ∈ T
      · simp [glueZMod3, hiS, hiT]
      · simp [glueZMod3, hiS, hiT]
  have hdiag_sum :
      (if j.1 = 0 then ∑ i : Fin n, glueZMod3 S T u1 v1 w i * glueZMod3 S T u1 v1 w i else 0) -
      (if j.1 = 0 then ∑ i : Fin n, glueZMod3 S T u2 v1 w i * glueZMod3 S T u2 v1 w i else 0) -
      (if j.1 = 0 then ∑ i : Fin n, glueZMod3 S T u1 v2 w i * glueZMod3 S T u1 v2 w i else 0) +
      (if j.1 = 0 then ∑ i : Fin n, glueZMod3 S T u2 v2 w i * glueZMod3 S T u2 v2 w i else 0) =
        0 := by
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]
      have hs : (∑ i : Fin n, glueZMod3 S T u1 v1 w i * glueZMod3 S T u1 v1 w i) -
          (∑ i : Fin n, glueZMod3 S T u2 v1 w i * glueZMod3 S T u2 v1 w i) -
          (∑ i : Fin n, glueZMod3 S T u1 v2 w i * glueZMod3 S T u1 v2 w i) +
          (∑ i : Fin n, glueZMod3 S T u2 v2 w i * glueZMod3 S T u2 v2 w i) =
          ∑ i : Fin n, (glueZMod3 S T u1 v1 w i * glueZMod3 S T u1 v1 w i -
            glueZMod3 S T u2 v1 w i * glueZMod3 S T u2 v1 w i -
            glueZMod3 S T u1 v2 w i * glueZMod3 S T u1 v2 w i +
            glueZMod3 S T u2 v2 w i * glueZMod3 S T u2 v2 w i) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hs]
      exact Finset.sum_eq_zero fun i _ => hdiag i
    · simp [hj]
  have hterm : ∀ p : EdgePair n,
      A j p * glueZMod3 S T u1 v1 w p.1.1 * glueZMod3 S T u1 v1 w p.1.2 -
      A j p * glueZMod3 S T u2 v1 w p.1.1 * glueZMod3 S T u2 v1 w p.1.2 -
      A j p * glueZMod3 S T u1 v2 w p.1.1 * glueZMod3 S T u1 v2 w p.1.2 +
      A j p * glueZMod3 S T u2 v2 w p.1.1 * glueZMod3 S T u2 v2 w p.1.2 =
        match invPair S T p with
        | some (a, b) => symEntry A j a.1 b.1 * (u1 a - u2 a) * (v1 b - v2 b)
        | none => 0 := by
    intro p
    unfold invPair
    by_cases h1 : p.1.1 ∈ S ∧ p.1.2 ∈ T
    · have hp2_not_S : p.1.2 ∉ S := fun hs => Finset.disjoint_left.mp hdisj hs h1.2
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp only [glueZMod3, h1.1, h1.2, hp2_not_S, ↓reduceDIte]
      have hsym : symEntry A j p.1.1 p.1.2 = A j p := by
        unfold symEntry
        rw [dite_eq_left_of_eq_true (eq_true p.2)]
      rw [hsym]; ring
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : p.1.2 ∈ S ∧ p.1.1 ∈ T
      · have hp1_not_S : p.1.1 ∉ S := fun hs => Finset.disjoint_left.mp hdisj hs h2.2
        rw [dite_eq_left_of_eq_true (eq_true h2)]
        simp only [glueZMod3, h2.1, h2.2, hp1_not_S, ↓reduceDIte]
        have hsym : symEntry A j p.1.2 p.1.1 = A j p := by
          unfold symEntry
          have hnot : ¬ p.1.2 < p.1.1 := Nat.not_lt_of_gt p.2
          rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true p.2)]
        rw [hsym]; ring
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        by_cases hS1 : p.1.1 ∈ S <;> by_cases hS2 : p.1.2 ∈ S <;>
          by_cases hT1 : p.1.1 ∈ T <;> by_cases hT2 : p.1.2 ∈ T <;>
          simp [glueZMod3, hS1, hS2, hT1, hT2] at h1 h2 ⊢
  have hedges :
      (∑ p : EdgePair n, A j p * glueZMod3 S T u1 v1 w p.1.1 * glueZMod3 S T u1 v1 w p.1.2) -
      (∑ p : EdgePair n, A j p * glueZMod3 S T u2 v1 w p.1.1 * glueZMod3 S T u2 v1 w p.1.2) -
      (∑ p : EdgePair n, A j p * glueZMod3 S T u1 v2 w p.1.1 * glueZMod3 S T u1 v2 w p.1.2) +
      (∑ p : EdgePair n, A j p * glueZMod3 S T u2 v2 w p.1.1 * glueZMod3 S T u2 v2 w p.1.2) =
      ∑ a : S, ∑ b : T, symEntry A j a.1 b.1 * (u1 a - u2 a) * (v1 b - v2 b) := by
    have hsplit : (∑ p : EdgePair n,
          A j p * glueZMod3 S T u1 v1 w p.1.1 * glueZMod3 S T u1 v1 w p.1.2) -
        (∑ p : EdgePair n, A j p * glueZMod3 S T u2 v1 w p.1.1 * glueZMod3 S T u2 v1 w p.1.2) -
        (∑ p : EdgePair n, A j p * glueZMod3 S T u1 v2 w p.1.1 * glueZMod3 S T u1 v2 w p.1.2) +
        (∑ p : EdgePair n, A j p * glueZMod3 S T u2 v2 w p.1.1 * glueZMod3 S T u2 v2 w p.1.2) =
        ∑ p : EdgePair n, match invPair S T p with
          | some (a, b) => symEntry A j a.1 b.1 * (u1 a - u2 a) * (v1 b - v2 b)
          | none => 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => hterm p
    rw [hsplit]
    let img : Finset (EdgePair n) :=
      (Finset.univ : Finset (S × T)).image (fun ab => pairToEdge hdisj ab.1 ab.2)
    have hsub : (∑ p : EdgePair n, match invPair S T p with
          | some (a, b) => symEntry A j a.1 b.1 * (u1 a - u2 a) * (v1 b - v2 b)
          | none => 0) =
        ∑ p ∈ img, match invPair S T p with
          | some (a, b) => symEntry A j a.1 b.1 * (u1 a - u2 a) * (v1 b - v2 b)
          | none => 0 := by
      refine (Finset.sum_subset (Finset.subset_univ img) fun p _ hp => ?_).symm
      cases hinv : invPair S T p with
      | none => rfl
      | some ab =>
          exfalso
          have hpeq := (invPair_eq_some_iff hdisj p ab.1 ab.2).mp hinv
          exact hp (Finset.mem_image.mpr ⟨ab, Finset.mem_univ ab, hpeq.symm⟩)
    rw [hsub, Finset.sum_image]
    · rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [invPair_pairToEdge hdisj ab.1 ab.2]
    · intro x _ y _ hxy
      have := pairToEdge_inj hdisj hxy
      exact Prod.ext this.1 this.2
  unfold quadEval
  calc _ = ((if j.1 = 0 then ∑ i, glueZMod3 S T u1 v1 w i * glueZMod3 S T u1 v1 w i else 0) -
          (if j.1 = 0 then ∑ i, glueZMod3 S T u2 v1 w i * glueZMod3 S T u2 v1 w i else 0) -
          (if j.1 = 0 then ∑ i, glueZMod3 S T u1 v2 w i * glueZMod3 S T u1 v2 w i else 0) +
          (if j.1 = 0 then ∑ i, glueZMod3 S T u2 v2 w i * glueZMod3 S T u2 v2 w i else 0)) +
          ((∑ p : EdgePair n, A j p * glueZMod3 S T u1 v1 w p.1.1 * glueZMod3 S T u1 v1 w p.1.2) -
          (∑ p : EdgePair n, A j p * glueZMod3 S T u2 v1 w p.1.1 * glueZMod3 S T u2 v1 w p.1.2) -
          (∑ p : EdgePair n, A j p * glueZMod3 S T u1 v2 w p.1.1 * glueZMod3 S T u1 v2 w p.1.2) +
          (∑ p : EdgePair n, A j p * glueZMod3 S T u2 v2 w p.1.1 * glueZMod3 S T u2 v2 w p.1.2)) := by
            ring
    _ = 0 + ∑ a : S, ∑ b : T, symEntry A j a.1 b.1 * (u1 a - u2 a) * (v1 b - v2 b) := by
          rw [hdiag_sum, hedges]
    _ = _ := zero_add _

/-- Linear independence predicate for `k` vectors in `I → ZMod 3`. -/
def IsZMod3LinIndep {I : Type} [Fintype I] {k : Nat} (u : Fin k → I → ZMod 3) : Prop :=
  ∀ α : Fin k → ZMod 3, (fun a => ∑ i : Fin k, α i * u i a) = 0 → α = 0

/-- Restricting a linearly independent `k + 1`-tuple to its first `k` vectors preserves linear
independence. -/
private theorem isZMod3LinIndep_castSucc {I : Type} [Fintype I] {k : Nat}
    {u : Fin (k + 1) → I → ZMod 3} (hu : IsZMod3LinIndep u) :
    IsZMod3LinIndep (fun i : Fin k => u i.castSucc) := by
  intro α hsum
  let α' : Fin (k + 1) → ZMod 3 := Fin.snoc α 0
  have hsum' : (fun a => ∑ i : Fin (k + 1), α' i * u i a) = 0 := by
    funext a
    rw [Fin.sum_univ_castSucc]
    have h0 : α' (Fin.last k) = 0 := by simp [α', Fin.snoc_last]
    have hs : ∀ i : Fin k, α' i.castSucc = α i := fun i => by simp [α', Fin.snoc_castSucc]
    simp only [hs, h0, zero_mul, add_zero]
    exact congrFun hsum a
  have hzero := hu α' hsum'
  funext i
  have := congrFun hzero i.castSucc
  simpa [α', Fin.snoc_castSucc] using this

/-- Linear independence extraction over `I → ZMod 3`: every finite set `V` of size `≥ 3 ^ t`
contains an anchor vector `u0 ∈ V` and `t` vectors `u 0, ..., u (t-1) ∈ V` whose differences
`fun i => u i - u0` are linearly independent over `ZMod 3`. -/
theorem extract_linIndep_diffs {I : Type} [Fintype I] [DecidableEq I]
    (V : Finset (I → ZMod 3)) (t : Nat) (hcard : 3 ^ t ≤ V.card) :
    ∃ (u0 : I → ZMod 3) (u : Fin t → I → ZMod 3),
      u0 ∈ V ∧ (∀ i, u i ∈ V) ∧ IsZMod3LinIndep (fun i a => u i a - u0 a) := by
  have hne : V.Nonempty := by
    have hpos : 0 < V.card := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < 3)) hcard
    exact Finset.card_pos.mp hpos
  rcases hne with ⟨u0, hu0⟩
  let V0 : Finset (I → ZMod 3) := V.image (fun x => fun a => x a - u0 a)
  have hV0_card : V0.card = V.card := by
    apply Finset.card_image_of_injective V
    intro x y hxy
    funext a
    have := congrFun hxy a
    exact sub_left_inj.mp this
  have hprefix : ∀ (k : Nat), k ≤ t →
      ∃ (d : Fin k → I → ZMod 3), (∀ i, d i ∈ V0) ∧ IsZMod3LinIndep d := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun α _ => funext fun i => Fin.elim0 i⟩
    | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨d0, hd0_mem, hd0_ind⟩
        let spanSet : Finset (I → ZMod 3) :=
          (Finset.univ : Finset (Fin k → ZMod 3)).image
            (fun α => fun a => ∑ i : Fin k, α i * d0 i a)
        have hspan_card : spanSet.card ≤ 3 ^ k := by
          calc spanSet.card ≤ (Finset.univ : Finset (Fin k → ZMod 3)).card :=
                Finset.card_image_le
            _ = 3 ^ k := by simp [Finset.card_univ, ZMod.card]
        have hlt_V0 : spanSet.card < V0.card := by
          have hpow_le : 3 ^ k < 3 ^ t :=
            Nat.pow_lt_pow_right (by omega : 1 < 3) hk
          omega
        have hex_diff : (V0 \ spanSet).Nonempty := by
          rw [← Finset.card_pos]
          have := Finset.card_sdiff_add_card_inter V0 spanSet
          have hinter : (V0 ∩ spanSet).card ≤ spanSet.card := Finset.card_le_card Finset.inter_subset_right
          omega
        rcases hex_diff with ⟨w, hw_sdiff⟩
        rw [Finset.mem_sdiff] at hw_sdiff
        rcases hw_sdiff with ⟨hw_V0, hw_not_span⟩
        refine ⟨Fin.snoc d0 w, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [Fin.snoc_last] using hw_V0
          · simpa [Fin.snoc_castSucc] using hd0_mem j
        · intro α hα
          by_cases hlast : α (Fin.last k) = 0
          · have hsum0 : (fun a => ∑ i : Fin k, α i.castSucc * d0 i a) = 0 := by
              funext a
              have ha := congrFun hα a
              rw [Fin.sum_univ_castSucc] at ha
              simpa [Fin.snoc_castSucc, Fin.snoc_last, hlast] using ha
            have hα0 := hd0_ind (fun i => α i.castSucc) hsum0
            funext i
            refine Fin.lastCases hlast (fun j => congrFun hα0 j) i
          · exfalso
            have hinv := zmod3_sq_eq_one hlast
            let β : Fin k → ZMod 3 := fun i => - (α (Fin.last k) * α i.castSucc)
            have hw_eq : w = fun a => ∑ i : Fin k, β i * d0 i a := by
              funext a
              have ha := congrFun hα a
              rw [Fin.sum_univ_castSucc] at ha
              simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply] at ha
              have hha : α (Fin.last k) * ((∑ i : Fin k, α i.castSucc * d0 i a) +
                  α (Fin.last k) * w a) = 0 := by
                rw [ha, mul_zero]
              rw [mul_add, ← mul_assoc, hinv, one_mul, Finset.mul_sum] at hha
              have hw_sub : w a = - ∑ i : Fin k, α (Fin.last k) * (α i.castSucc * d0 i a) :=
                eq_neg_of_add_eq_zero_right hha
              rw [hw_sub, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [β]; ring
            apply hw_not_span
            exact Finset.mem_image.mpr ⟨β, Finset.mem_univ β, hw_eq.symm⟩
  rcases hprefix t (le_refl t) with ⟨d, hd_mem, hd_ind⟩
  have hlift : ∀ i : Fin t, ∃ ui ∈ V, (fun a => ui a - u0 a) = d i := by
    intro i
    rcases Finset.mem_image.mp (hd_mem i) with ⟨ui, hui, heq⟩
    exact ⟨ui, hui, heq⟩
  choose u hu_mem hu_eq using hlift
  refine ⟨u0, u, hu0, hu_mem, ?_⟩
  have heq_fn : (fun i a => u i a - u0 a) = d := funext hu_eq
  rw [heq_fn]
  exact hd_ind

/-- Constructive dual basis over `ZMod 3`: every `t` linearly independent vectors
`u : Fin t → I → ZMod 3` admit dual functionals `d : Fin t → I → ZMod 3` satisfying
`∑ a, d i a * u j a = if i = j then 1 else 0`. -/
theorem exists_zmod3_dual_basis {I : Type} [Fintype I] [DecidableEq I]
    {t : Nat} (u : Fin t → I → ZMod 3) (hu : IsZMod3LinIndep u) :
    ∃ d : Fin t → I → ZMod 3, ∀ i j : Fin t,
      (∑ a : I, d i a * u j a) = if i = j then 1 else 0 := by
  induction t with
  | zero =>
      exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ k ih =>
      let uHead : Fin k → I → ZMod 3 := fun i => u i.castSucc
      have huHead : IsZMod3LinIndep uHead := isZMod3LinIndep_castSucc hu
      rcases ih uHead huHead with ⟨d', hd'⟩
      let w : I → ZMod 3 := u (Fin.last k)
      let proj : Fin k → ZMod 3 := fun j => ∑ a : I, d' j a * w a
      let wOrtho : I → ZMod 3 := fun a => w a - ∑ j : Fin k, proj j * uHead j a
      have hwOrtho_nz : wOrtho ≠ 0 := by
        intro hz
        let α : Fin (k + 1) → ZMod 3 := Fin.snoc (fun j => -proj j) 1
        have hsum : (fun a => ∑ i : Fin (k + 1), α i * u i a) = 0 := by
          funext a
          rw [Fin.sum_univ_castSucc]
          simp only [α, Fin.snoc_castSucc, Fin.snoc_last, one_mul, neg_mul,
            Finset.sum_neg_distrib]
          have hza := congrFun hz a
          simp only [wOrtho, w, uHead, Pi.zero_apply] at hza
          have hw_eq : u (Fin.last k) a = ∑ j : Fin k, proj j * u j.castSucc a :=
            eq_of_sub_eq_zero hza
          simp only [Pi.zero_apply]
          rw [hw_eq, neg_add_cancel]
        have hzero := hu α hsum
        have h10 : (1 : ZMod 3) = 0 := by
          simpa [α, Fin.snoc_last] using congrFun hzero (Fin.last k)
        exact absurd h10 (by decide)
      have hex_a0 : ∃ a0 : I, wOrtho a0 ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hwOrtho_nz (funext hnone)
      rcases hex_a0 with ⟨a0, ha0⟩
      let c0 : ZMod 3 := wOrtho a0
      have hc0 : c0 * wOrtho a0 = 1 := zmod3_sq_eq_one ha0
      let delta : I → ZMod 3 := fun a => if a = a0 then c0 else 0
      let corr : Fin k → ZMod 3 := fun j => ∑ b : I, delta b * uHead j b
      let dNew : I → ZMod 3 := fun a => delta a - ∑ j : Fin k, corr j * d' j a
      have hdNew_head : ∀ j0 : Fin k, (∑ a : I, dNew a * uHead j0 a) = 0 := by
        intro j0
        have h1 : (∑ a : I, dNew a * uHead j0 a) =
            (∑ a : I, delta a * uHead j0 a) -
            ∑ a : I, ∑ j : Fin k, corr j * (d' j a * uHead j0 a) := by
          simp only [dNew, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
        rw [h1, Finset.sum_comm]
        have hinner : (∑ j : Fin k, ∑ a : I, corr j * (d' j a * uHead j0 a)) =
            ∑ j : Fin k, corr j * (if j = j0 then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, hd' j j0]
        rw [hinner]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          corr, sub_self]
      have hd'_wOrtho : ∀ j : Fin k, (∑ a : I, d' j a * wOrtho a) = 0 := by
        intro j
        have h1 : (∑ a : I, d' j a * wOrtho a) =
            (∑ a : I, d' j a * w a) - ∑ a : I, ∑ j' : Fin k, proj j' * (d' j a * uHead j' a) := by
          simp only [wOrtho, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j' _ => by ring
        rw [h1, Finset.sum_comm]
        have hinner : (∑ j' : Fin k, ∑ a : I, proj j' * (d' j a * uHead j' a)) =
            ∑ j' : Fin k, proj j' * (if j = j' then 1 else 0) := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [← Finset.mul_sum, hd' j j']
        rw [hinner]
        have hite : (∑ j' : Fin k, proj j' * (if j = j' then (1 : ZMod 3) else 0)) = proj j := by
          simp only [mul_ite, mul_one, mul_zero]
          have : (fun j' : Fin k => if j = j' then proj j' else 0) =
              fun j' : Fin k => if j' = j then proj j' else 0 := by
            funext j'; by_cases h : j = j' <;> simp [h, eq_comm]
          rw [this, Finset.sum_ite_eq' Finset.univ j proj]
          simp [Finset.mem_univ]
        rw [hite, show (∑ a : I, d' j a * w a) = proj j from rfl, sub_self]
      have hdNew_wOrtho : (∑ a : I, dNew a * wOrtho a) = 1 := by
        have h1 : (∑ a : I, dNew a * wOrtho a) =
            (∑ a : I, delta a * wOrtho a) - ∑ a : I, ∑ j : Fin k, corr j * (d' j a * wOrtho a) := by
          simp only [dNew, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
        rw [h1, Finset.sum_comm]
        have hzero : (∑ j : Fin k, ∑ a : I, corr j * (d' j a * wOrtho a)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [← Finset.mul_sum, hd'_wOrtho j, mul_zero]
        rw [hzero, sub_zero]
        have hdsum : (∑ a : I, delta a * wOrtho a) = c0 * wOrtho a0 := by
          have : (fun a : I => delta a * wOrtho a) =
              fun a : I => if a = a0 then c0 * wOrtho a else 0 := by
            funext a; by_cases ha : a = a0 <;> simp [delta, ha]
          rw [this, Finset.sum_ite_eq' Finset.univ a0 (fun a => c0 * wOrtho a)]
          simp [Finset.mem_univ]
        exact hdsum.trans hc0
      have hdNew_w : (∑ a : I, dNew a * w a) = 1 := by
        have hw_eq : ∀ a : I, w a = wOrtho a + ∑ j : Fin k, proj j * uHead j a := by
          intro a; simp only [wOrtho]; ring
        have h1 : (∑ a : I, dNew a * w a) =
            (∑ a : I, dNew a * wOrtho a) + ∑ a : I, ∑ j : Fin k, proj j * (dNew a * uHead j a) := by
          simp only [hw_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h1, hdNew_wOrtho, Finset.sum_comm]
        have hzero : (∑ j : Fin k, ∑ a : I, proj j * (dNew a * uHead j a)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [← Finset.mul_sum, hdNew_head j, mul_zero]
        rw [hzero, add_zero]
      let dFinal : Fin (k + 1) → I → ZMod 3 :=
        Fin.snoc (fun i a => d' i a - proj i * dNew a) dNew
      refine ⟨dFinal, fun i j => ?_⟩
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp [dFinal, Fin.snoc_last, w, hdNew_w]
        · have hij : Fin.last k ≠ j'.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last j')
          simp only [dFinal, Fin.snoc_last, hij, ↓reduceIte]
          exact hdNew_head j'
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · have hij : i'.castSucc ≠ Fin.last k := Fin.ne_of_lt (Fin.castSucc_lt_last i')
          simp only [dFinal, Fin.snoc_castSucc, hij, ↓reduceIte]
          have h1 : (∑ a : I, (d' i' a - proj i' * dNew a) * w a) =
              (∑ a : I, d' i' a * w a) - proj i' * (∑ a : I, dNew a * w a) := by
            simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
          rw [h1, hdNew_w, mul_one, show (∑ a : I, d' i' a * w a) = proj i' from rfl, sub_self]
        · have hcast : (i'.castSucc = j'.castSucc) ↔ (i' = j') := Fin.castSucc_inj
          simp only [dFinal, Fin.snoc_castSucc, hcast]
          have h1 : (∑ a : I, (d' i' a - proj i' * dNew a) * uHead j' a) =
              (∑ a : I, d' i' a * uHead j' a) - proj i' * (∑ a : I, dNew a * uHead j' a) := by
            simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
          rw [h1, hdNew_head j', mul_zero, sub_zero]
          exact hd' i' j'

open Classical in
/-- Exact bilinear-form zero kernel count: given disjoint subsets `S, T` and linearly independent
differences `δ : Fin d → S → ZMod 3` and `ν : Fin cp → T → ZMod 3`, the number of quadratic-form
matrices `A` satisfying `∀ j i k, (∑ a : S, ∑ b : T, symEntry A j a.1 b.1 * δ i a * ν k b) = 0`
satisfies `card * 3 ^ (cempNumForms * d * cp) = 3 ^ (cempNumForms * Fintype.card (EdgePair n))`. -/
theorem count_quadMatrix_vanishing_bilin {n d cp : Nat}
    {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    (δ : Fin d → S → ZMod 3) (hδ : IsZMod3LinIndep δ)
    (ν : Fin cp → T → ZMod 3) (hν : IsZMod3LinIndep ν) :
    let evalBil : QuadMatrix n → Fin cempNumForms → Fin d → Fin cp → ZMod 3 :=
      fun A j i k => ∑ a : S, ∑ b : T, symEntry A j a.1 b.1 * δ i a * ν k b
    let ZeroSet := Finset.univ.filter fun A : QuadMatrix n => ∀ j i k, evalBil A j i k = 0
    ZeroSet.card * 3 ^ (cempNumForms * d * cp) = 3 ^ (cempNumForms * Fintype.card (EdgePair n)) := by
  classical
  intro evalBil ZeroSet
  rcases exists_zmod3_dual_basis δ hδ with ⟨δs, hδs⟩
  rcases exists_zmod3_dual_basis ν hν with ⟨νs, hνs⟩
  let lift : (Fin cempNumForms → Fin d → Fin cp → ZMod 3) → QuadMatrix n :=
    fun C j p => match invPair S T p with
      | some (a, b) => ∑ i : Fin d, ∑ k : Fin cp, C j i k * δs i a * νs k b
      | none => 0
  have hsym_lift : ∀ C j (a : S) (b : T),
      symEntry (lift C) j a.1 b.1 = ∑ i : Fin d, ∑ k : Fin cp, C j i k * δs i a * νs k b := by
    intro C j a b
    rw [symEntry_pairToEdge hdisj]
    dsimp only [lift]
    rw [invPair_pairToEdge hdisj a b]
  have heval_add : ∀ A B j i k, evalBil (A + B) j i k = evalBil A j i k + evalBil B j i k := by
    intro A B j i k
    have hsym_add : ∀ a b : Fin n, symEntry (A + B) j a b = symEntry A j a b + symEntry B j a b := by
      intro a b
      unfold symEntry
      by_cases h1 : a < b
      · simp [h1]
      · by_cases h2 : b < a
        · simp [h1, h2]
        · simp [h1, h2]
    dsimp only [evalBil]
    simp only [hsym_add, add_mul, Finset.sum_add_distrib]
  have heval_sub : ∀ A B j i k, evalBil (A - B) j i k = evalBil A j i k - evalBil B j i k := by
    intro A B j i k
    have hsym_sub : ∀ a b : Fin n, symEntry (A - B) j a b = symEntry A j a b - symEntry B j a b := by
      intro a b
      unfold symEntry
      by_cases h1 : a < b
      · simp [h1]
      · by_cases h2 : b < a
        · simp [h1, h2]
        · simp [h1, h2]
    dsimp only [evalBil]
    simp only [hsym_sub, sub_mul, Finset.sum_sub_distrib]
  have heval_lift : ∀ C j i0 k0, evalBil (lift C) j i0 k0 = C j i0 k0 := by
    intro C j i0 k0
    dsimp only [evalBil]
    have hterm : ∀ (a : S) (b : T),
        symEntry (lift C) j a.1 b.1 * δ i0 a * ν k0 b =
        ∑ i : Fin d, ∑ k : Fin cp, C j i k * (δs i a * δ i0 a) * (νs k b * ν k0 b) := by
      intro a b
      rw [hsym_lift C j a b, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap1 : (∑ b : T, ∑ a : S, ∑ i : Fin d, ∑ k : Fin cp,
          C j i k * (δs i a * δ i0 a) * (νs k b * ν k0 b)) =
        ∑ i : Fin d, ∑ k : Fin cp,
          C j i k * (∑ a : S, δs i a * δ i0 a) * (∑ b : T, νs k b * ν k0 b) := by
      rw [Finset.sum_comm]
      have h1 : (∑ a : S, ∑ b : T, ∑ i : Fin d, ∑ k : Fin cp,
            C j i k * (δs i a * δ i0 a) * (νs k b * ν k0 b)) =
          ∑ a : S, ∑ i : Fin d, ∑ k : Fin cp,
            C j i k * (δs i a * δ i0 a) * (∑ b : T, νs k b * ν k0 b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap1]
    have hred : (∑ i : Fin d, ∑ k : Fin cp,
          C j i k * (∑ a : S, δs i a * δ i0 a) * (∑ b : T, νs k b * ν k0 b)) =
        ∑ i : Fin d, ∑ k : Fin cp,
          if i = i0 then (if k = k0 then C j i k else 0) else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hδs i i0, hνs k k0]
      by_cases hi : i = i0 <;> by_cases hk : k = k0 <;> simp [hi, hk]
    rw [hred]
    have hinner_k : ∀ i : Fin d,
        (∑ k : Fin cp, if i = i0 then (if k = k0 then C j i k else 0) else 0) =
          if i = i0 then C j i k0 else 0 := by
      intro i
      by_cases hi : i = i0
      · simp [hi]
      · simp [hi]
    simp_rw [hinner_k]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let eqv : QuadMatrix n ≃ {A : QuadMatrix n // A ∈ ZeroSet} ×
      (Fin cempNumForms → Fin d → Fin cp → ZMod 3) :=
    { toFun := fun A =>
        (⟨A - lift (evalBil A), by
          dsimp only [ZeroSet]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j i k => by
            rw [heval_sub, heval_lift, sub_self]⟩⟩, evalBil A)
      invFun := fun p => p.1.1 + lift p.2
      left_inv := fun A => by simp [sub_add_cancel]
      right_inv := fun ⟨⟨A0, hA0⟩, C⟩ => by
        have h0 : evalBil A0 = 0 := by
          funext j i k
          exact (Finset.mem_filter.mp hA0).2 j i k
        have hev : evalBil (A0 + lift C) = C := by
          funext j i k
          rw [heval_add, h0, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, zero_add, heval_lift]
        apply Prod.ext
        · apply Subtype.ext
          simp only [hev, add_sub_cancel_right]
        · exact hev }
  have hcard_eq := Fintype.card_congr eqv
  rw [Fintype.card_prod, Fintype.card_coe ZeroSet] at hcard_eq
  have hleft : Fintype.card (QuadMatrix n) = 3 ^ (cempNumForms * Fintype.card (EdgePair n)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← Nat.pow_mul, mul_comm]
  have hright : Fintype.card (Fin cempNumForms → Fin d → Fin cp → ZMod 3) =
      3 ^ (cempNumForms * d * cp) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← Nat.pow_mul]
    congr 1; ring
  rw [hleft, hright] at hcard_eq
  exact hcard_eq.symm

/-- Exact count of `EdgePair n`: at most `n * (n - 1) / 2`, or simply `Card ≤ n ^ 2`.
We need only exact cancellation of `3 ^ (cempNumForms * Fintype.card (EdgePair n))` on both sides. -/
private theorem pow_cancel_right {a b c : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b :=
  Nat.eq_of_mul_eq_mul_right hc h

/-! ## Section 3: Matrix Existence, Good Biclique Avoidance & Fiber Pigeonhole -/

/-- Exact cut sizes for the CEMP '16 three-part partition: block unit `q = n / 1000`,
`m1 = 280 * q`, `m2 = 360 * q`, `d = q`, `cp = 40 * q`. -/
def cempBlock (n : Nat) : Nat := n / 1000

/-- First cut size `m1 = 280 * (n / 1000)`. -/
def cempM1 (n : Nat) : Nat := 280 * cempBlock n

/-- Second cut size `m2 = 360 * (n / 1000)`. -/
def cempM2 (n : Nat) : Nat := 360 * cempBlock n

/-- Third cut size `m3 = n - (m1 + m2) = 360 * q + n % 1000`. -/
def cempM3 (n : Nat) : Nat := n - (cempM1 n + cempM2 n)

/-- Small independence threshold `d = n / 1000`. -/
def cempD (n : Nat) : Nat := cempBlock n

/-- Large independence threshold `cp = 40 * (n / 1000)`. -/
def cempCP (n : Nat) : Nat := 40 * cempBlock n

/-- Valid biclique-avoiding `QuadMatrix n`: for every subset `S` of size `m1`, `m2`, or `m3`,
there do not exist `d + 1` vectors on `S` and `cp + 1` vectors on `univ \ S` whose differences are
linearly independent and whose `900` bilinear forms vanish identically. -/
def NonBadQuad {n : Nat} (A : QuadMatrix n) : Prop :=
  ∀ (S : Finset (Fin n)), S.card = cempM1 n ∨ S.card = cempM2 n ∨ S.card = cempM3 n →
    ∀ (u0 : S → ZMod 3) (u : Fin (cempD n) → S → ZMod 3),
      IsZMod3LinIndep (fun i a => u i a - u0 a) →
      ∀ (v0 : (Finset.univ \ S : Finset (Fin n)) → ZMod 3)
        (v : Fin (cempCP n) → (Finset.univ \ S : Finset (Fin n)) → ZMod 3),
        IsZMod3LinIndep (fun k b => v k b - v0 b) →
        ¬ (∀ j i k, (∑ a : S, ∑ b : (Finset.univ \ S : Finset (Fin n)),
          symEntry A j a.1 b.1 * (u i a - u0 a) * (v k b - v0 b)) = 0)

/-- Arithmetic exponent margin for matrix existence (`7 ≤ n / 1000`). -/
private theorem bad_quad_exponent_lt {n : Nat} (hq : 7 ≤ cempBlock n) :
    let q := cempBlock n
    let rem := n % 1000
    (280 * q) * (q + 1) + (720 * q + rem) * (40 * q + 1) + (700 * q + 700 + 1) <
      900 * q * (40 * q) ∧
    (360 * q) * (q + 1) + (640 * q + rem) * (40 * q + 1) + (700 * q + 700 + 1) <
      900 * q * (40 * q) ∧
    (360 * q + rem) * (q + 1) + (640 * q) * (40 * q + 1) + (700 * q + 700 + 1) <
      900 * q * (40 * q) := by
  intro q rem
  have hrem : rem ≤ 999 := Nat.lt_succ_iff.mp (Nat.mod_lt n (by omega))
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [hq, hrem]
  · nlinarith [hq, hrem]
  · nlinarith [hq, hrem]

/-- Pure `Nat` comparison `2^n ≤ 3^(700*q + 700)`. -/
private theorem two_pow_le_three_pow {n : Nat} :
    2 ^ n ≤ 3 ^ (700 * cempBlock n + 700) := by
  have h210 : 2 ^ 10 ≤ 3 ^ 7 := by decide
  have hn : n ≤ 1000 * cempBlock n + 1000 := by
    have hdiv := Nat.div_add_mod n 1000
    have hmod := Nat.mod_lt n (by omega : 0 < 1000)
    change 1000 * cempBlock n + n % 1000 = n at hdiv
    omega
  calc 2 ^ n ≤ 2 ^ (1000 * cempBlock n + 1000) := Nat.pow_le_pow_right (by omega) hn
    _ = (2 ^ 10) ^ (100 * cempBlock n + 100) := by
        rw [← Nat.pow_mul]; congr 1; ring
    _ ≤ (3 ^ 7) ^ (100 * cempBlock n + 100) := Nat.pow_le_pow_left h210 _
    _ = 3 ^ (700 * cempBlock n + 700) := by
        rw [← Nat.pow_mul]; congr 1; ring

open Classical in
/-- For any `S : Finset (Fin n)` of size `m`, the union bound over bad `(u0, u, v0, v)` tuples
counts at most `3 ^ (|S| * (d + 1) + (n - |S|) * (cp + 1))` bad fractions of `QuadMatrix n`. -/
private theorem bad_quad_fixed_S_card {n : Nat} (S : Finset (Fin n)) :
    let T := (Finset.univ \ S : Finset (Fin n))
    let E := Fintype.card (EdgePair n)
    let BadS := Finset.univ.filter fun A : QuadMatrix n =>
      ∃ (u0 : S → ZMod 3) (u : Fin (cempD n) → S → ZMod 3),
        IsZMod3LinIndep (fun i a => u i a - u0 a) ∧
        ∃ (v0 : T → ZMod 3) (v : Fin (cempCP n) → T → ZMod 3),
          IsZMod3LinIndep (fun k b => v k b - v0 b) ∧
          (∀ j i k, (∑ a : S, ∑ b : T,
            symEntry A j a.1 b.1 * (u i a - u0 a) * (v k b - v0 b)) = 0)
    BadS.card * 3 ^ (cempNumForms * cempD n * cempCP n) ≤
      3 ^ (S.card * (cempD n + 1) + T.card * (cempCP n + 1)) * 3 ^ (cempNumForms * E) := by
  classical
  intro T E BadS
  let UType := {p : (S → ZMod 3) × (Fin (cempD n) → S → ZMod 3) //
    IsZMod3LinIndep (fun i a => p.2 i a - p.1 a)}
  let VType := {q : (T → ZMod 3) × (Fin (cempCP n) → T → ZMod 3) //
    IsZMod3LinIndep (fun k b => q.2 k b - q.1 b)}
  let fiber : UType × VType → Finset (QuadMatrix n) := fun ⟨⟨⟨u0, u⟩, _⟩, ⟨⟨v0, v⟩, _⟩⟩ =>
    Finset.univ.filter fun A : QuadMatrix n =>
      ∀ j i k, (∑ a : S, ∑ b : T, symEntry A j a.1 b.1 * (u i a - u0 a) * (v k b - v0 b)) = 0
  have hsub : BadS ⊆ (Finset.univ : Finset (UType × VType)).biUnion fiber := by
    intro A hA
    dsimp only [BadS] at hA
    rw [Finset.mem_filter] at hA
    rcases hA.2 with ⟨u0, u, hu, v0, v, hv, hzero⟩
    rw [Finset.mem_biUnion]
    exact ⟨(⟨(u0, u), hu⟩, ⟨(v0, v), hv⟩), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
  have hcard_le : BadS.card ≤ ∑ uv : UType × VType, (fiber uv).card :=
    Nat.le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hdisjST : Disjoint S T := Finset.disjoint_right.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
  have hfiber_mul : ∀ uv : UType × VType,
      (fiber uv).card * 3 ^ (cempNumForms * cempD n * cempCP n) = 3 ^ (cempNumForms * E) := by
    rintro ⟨⟨⟨u0, u⟩, hu⟩, ⟨⟨v0, v⟩, hv⟩⟩
    exact count_quadMatrix_vanishing_bilin hdisjST _ hu _ hv
  have hmul : BadS.card * 3 ^ (cempNumForms * cempD n * cempCP n) ≤
      (Finset.univ : Finset (UType × VType)).card * 3 ^ (cempNumForms * E) := by
    calc BadS.card * 3 ^ (cempNumForms * cempD n * cempCP n)
        ≤ (∑ uv : UType × VType, (fiber uv).card) * 3 ^ (cempNumForms * cempD n * cempCP n) :=
          Nat.mul_le_mul_right _ hcard_le
      _ = ∑ uv : UType × VType, (fiber uv).card * 3 ^ (cempNumForms * cempD n * cempCP n) :=
          Finset.sum_mul _ _ _
      _ = ∑ _uv : UType × VType, 3 ^ (cempNumForms * E) :=
          Finset.sum_congr rfl fun uv _ => hfiber_mul uv
      _ = (Finset.univ : Finset (UType × VType)).card * 3 ^ (cempNumForms * E) := by simp
  have huv_card : (Finset.univ : Finset (UType × VType)).card ≤
      3 ^ (S.card * (cempD n + 1) + T.card * (cempCP n + 1)) := by
    have hU : Fintype.card UType ≤ 3 ^ (S.card * (cempD n + 1)) := by
      calc Fintype.card UType ≤ Fintype.card ((S → ZMod 3) × (Fin (cempD n) → S → ZMod 3)) :=
            Fintype.card_subtype_le _
        _ = 3 ^ (S.card * (cempD n + 1)) := by
            simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
              ZMod.card, ← Nat.pow_mul, ← Nat.pow_add]
            congr 1; ring
    have hV : Fintype.card VType ≤ 3 ^ (T.card * (cempCP n + 1)) := by
      calc Fintype.card VType ≤ Fintype.card ((T → ZMod 3) × (Fin (cempCP n) → T → ZMod 3)) :=
            Fintype.card_subtype_le _
        _ = 3 ^ (T.card * (cempCP n + 1)) := by
            simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
              ZMod.card, ← Nat.pow_mul, ← Nat.pow_add]
            congr 1; ring
    calc (Finset.univ : Finset (UType × VType)).card
        = Fintype.card UType * Fintype.card VType := by rw [Finset.card_univ, Fintype.card_prod]
      _ ≤ 3 ^ (S.card * (cempD n + 1)) * 3 ^ (T.card * (cempCP n + 1)) :=
          Nat.mul_le_mul hU hV
      _ = 3 ^ (S.card * (cempD n + 1) + T.card * (cempCP n + 1)) := (Nat.pow_add 3 _ _).symm
  exact Nat.le_trans hmul (Nat.mul_le_mul_right _ huv_card)

open Classical in
/-- For every `n` with `7 ≤ n / 1000` (`n ≥ 7000`), there exists a `QuadMatrix n` satisfying
`NonBadQuad A`. -/
theorem exists_nonBadQuad {n : Nat} (hq : 7 ≤ cempBlock n) :
    ∃ A : QuadMatrix n, NonBadQuad A := by
  classical
  let E := Fintype.card (EdgePair n)
  let Good := Finset.univ.filter fun S : Finset (Fin n) =>
    S.card = cempM1 n ∨ S.card = cempM2 n ∨ S.card = cempM3 n
  let BadS : Finset (Fin n) → Finset (QuadMatrix n) := fun S =>
    Finset.univ.filter fun A : QuadMatrix n =>
      ∃ (u0 : S → ZMod 3) (u : Fin (cempD n) → S → ZMod 3),
        IsZMod3LinIndep (fun i a => u i a - u0 a) ∧
        ∃ (v0 : (Finset.univ \ S : Finset (Fin n)) → ZMod 3)
          (v : Fin (cempCP n) → (Finset.univ \ S : Finset (Fin n)) → ZMod 3),
          IsZMod3LinIndep (fun k b => v k b - v0 b) ∧
          (∀ j i k, (∑ a : S, ∑ b : (Finset.univ \ S : Finset (Fin n)),
            symEntry A j a.1 b.1 * (u i a - u0 a) * (v k b - v0 b)) = 0)
  let AllBad : Finset (QuadMatrix n) := Good.biUnion BadS
  have hS_bd : ∀ S ∈ Good, (BadS S).card * 3 ^ (cempNumForms * cempD n * cempCP n) <
      3 ^ (cempNumForms * cempD n * cempCP n - (700 * cempBlock n + 700 + 1)) *
        3 ^ (cempNumForms * E) := by
    intro S hS
    have hcard_disj := (Finset.mem_filter.mp hS).2
    have hT_card : (Finset.univ \ S : Finset (Fin n)).card = n - S.card := by
      rw [Finset.card_sdiff]
      simp [Finset.inter_univ]
    have hfix := bad_quad_fixed_S_card S
    have hm1_sum : n = 1000 * cempBlock n + n % 1000 := by
      have := Nat.div_add_mod n 1000
      change 1000 * cempBlock n + n % 1000 = n at this
      exact this.symm
    have hmarg := bad_quad_exponent_lt hq
    have hexp_lt : S.card * (cempD n + 1) + (Finset.univ \ S : Finset (Fin n)).card *
        (cempCP n + 1) + (700 * cempBlock n + 700 + 1) <
        cempNumForms * cempD n * cempCP n := by
      rw [hT_card]
      unfold cempNumForms at *
      dsimp only [cempM1, cempM2, cempM3, cempD, cempCP] at *
      rcases hcard_disj with h1 | h2 | h3
      · rw [h1, show n - 280 * cempBlock n = 720 * cempBlock n + n % 1000 by omega]
        exact hmarg.1
      · rw [h2, show n - 360 * cempBlock n = 640 * cempBlock n + n % 1000 by omega]
        exact hmarg.2.1
      · rw [h3, show 280 * cempBlock n + 360 * cempBlock n = 640 * cempBlock n by ring,
          show n - 640 * cempBlock n = 360 * cempBlock n + n % 1000 by omega,
          show n - (360 * cempBlock n + n % 1000) = 640 * cempBlock n by omega]
        exact hmarg.2.2
    have hpow_lt : 3 ^ (S.card * (cempD n + 1) +
          (Finset.univ \ S : Finset (Fin n)).card * (cempCP n + 1)) <
        3 ^ (cempNumForms * cempD n * cempCP n - (700 * cempBlock n + 700 + 1)) :=
      Nat.pow_lt_pow_right (by omega : 1 < 3) (by omega)
    exact lt_of_le_of_lt hfix (Nat.mul_lt_mul_of_pos_right hpow_lt
      (Nat.pow_pos (by omega : 0 < 3)))
  have hGood_le : Good.card ≤ 3 ^ (700 * cempBlock n + 700 + 1) := by
    have hsubG : Good ⊆ (Finset.univ : Finset (Finset (Fin n))) := Finset.subset_univ _
    calc Good.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_card hsubG
      _ = 2 ^ n := by simp
      _ ≤ 3 ^ (700 * cempBlock n + 700) := two_pow_le_three_pow
      _ ≤ 3 ^ (700 * cempBlock n + 700 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hAll_lt : AllBad.card * 3 ^ (cempNumForms * cempD n * cempCP n) <
      3 ^ (cempNumForms * cempD n * cempCP n) * 3 ^ (cempNumForms * E) := by
    by_cases hGne : Good.Nonempty
    · have hlt_sum : (∑ S ∈ Good, (BadS S).card * 3 ^ (cempNumForms * cempD n * cempCP n)) <
          ∑ _S ∈ Good, 3 ^ (cempNumForms * cempD n * cempCP n - (700 * cempBlock n + 700 + 1)) *
            3 ^ (cempNumForms * E) :=
        Finset.sum_lt_sum (fun S hS => le_of_lt (hS_bd S hS))
          ⟨hGne.choose, hGne.choose_spec, hS_bd _ hGne.choose_spec⟩
      calc AllBad.card * 3 ^ (cempNumForms * cempD n * cempCP n)
          ≤ (∑ S ∈ Good, (BadS S).card) * 3 ^ (cempNumForms * cempD n * cempCP n) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ S ∈ Good, (BadS S).card * 3 ^ (cempNumForms * cempD n * cempCP n) :=
            Finset.sum_mul _ _ _
        _ < Good.card * (3 ^ (cempNumForms * cempD n * cempCP n - (700 * cempBlock n + 700 + 1)) *
              3 ^ (cempNumForms * E)) := by simpa using hlt_sum
        _ ≤ 3 ^ (700 * cempBlock n + 700 + 1) *
              (3 ^ (cempNumForms * cempD n * cempCP n - (700 * cempBlock n + 700 + 1)) *
                3 ^ (cempNumForms * E)) :=
            Nat.mul_le_mul_right _ hGood_le
        _ = 3 ^ (cempNumForms * cempD n * cempCP n) * 3 ^ (cempNumForms * E) := by
            rw [← Nat.mul_assoc, ← Nat.pow_add]
            have hle_exp : 700 * cempBlock n + 700 + 1 ≤ cempNumForms * cempD n * cempCP n := by
              have hmarg := bad_quad_exponent_lt hq
              unfold cempNumForms at *; dsimp only [cempD, cempCP] at *; omega
            rw [Nat.add_sub_cancel' hle_exp]
    · rw [Finset.not_nonempty_iff_eq_empty] at hGne
      have hAe : AllBad = ∅ := by simp [AllBad, hGne]
      rw [hAe, Finset.card_empty, Nat.zero_mul]
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hlt_total : AllBad.card < (Finset.univ : Finset (QuadMatrix n)).card := by
    have huniv_card : (Finset.univ : Finset (QuadMatrix n)).card = 3 ^ (cempNumForms * E) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        ← Nat.pow_mul, mul_comm]
    rw [huniv_card]
    have hpos : 0 < 3 ^ (cempNumForms * cempD n * cempCP n) := Nat.pow_pos (by omega)
    rw [mul_comm (3 ^ (cempNumForms * cempD n * cempCP n))] at hAll_lt
    exact Nat.lt_of_mul_lt_mul_right hAll_lt
  have hdiff_ne : (Finset.univ \ AllBad).Nonempty := by
    rw [← Finset.card_pos]
    have hdisj := Finset.card_sdiff_add_card_inter Finset.univ AllBad
    have hinter : Finset.univ ∩ AllBad = AllBad := Finset.univ_inter AllBad
    rw [hinter] at hdisj
    omega
  rcases hdiff_ne with ⟨A, hA⟩
  rw [Finset.mem_sdiff] at hA
  refine ⟨A, fun S hS u0 u hu v0 v hv hzero => hA.2 ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, u0, u, hu, v0, v, hv, hzero⟩⟩

open Classical in
/-- Fiber pigeonhole: for any `A : QuadMatrix n`, there exists a target `c : Fin cempNumForms → ZMod 3`
whose solution set `{x : Fin n → Fin 3 | ∀ j, quadEval A j (toZMod3Vec x) = c j}` has cardinality
at least `3 ^ n / 3 ^ cempNumForms` (explicitly `3 ^ n ≤ 3 ^ cempNumForms * fiber.card`). -/
theorem exists_large_quad_fiber (n : Nat) (A : QuadMatrix n) :
    ∃ c : Fin cempNumForms → ZMod 3,
      3 ^ n ≤ 3 ^ cempNumForms *
        (Finset.univ.filter fun x : Fin n → Fin 3 => ∀ j, quadEval A j (toZMod3Vec x) = c j).card := by
  classical
  let fiber : (Fin cempNumForms → ZMod 3) → Finset (Fin n → Fin 3) := fun c =>
    Finset.univ.filter fun x : Fin n → Fin 3 => ∀ j, quadEval A j (toZMod3Vec x) = c j
  have hcover : (Finset.univ : Finset (Fin n → Fin 3)) ⊆
      (Finset.univ : Finset (Fin cempNumForms → ZMod 3)).biUnion fiber := by
    intro x _
    rw [Finset.mem_biUnion]
    exact ⟨fun j => quadEval A j (toZMod3Vec x), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
  have hsum : 3 ^ n ≤ ∑ c : Fin cempNumForms → ZMod 3, (fiber c).card := by
    have hcard : (Finset.univ : Finset (Fin n → Fin 3)).card = 3 ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hcard ▸ Nat.le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  by_contra hnone
  push Not at hnone
  have hlt : ∑ c : Fin cempNumForms → ZMod 3, (fiber c).card < 3 ^ n := by
    have hsum_lt : (∑ c : Fin cempNumForms → ZMod 3, 3 ^ cempNumForms * (fiber c).card) <
        ∑ _c : Fin cempNumForms → ZMod 3, 3 ^ n :=
      Finset.sum_lt_sum (fun c _ => le_of_lt (hnone c)) ⟨fun _ => 0, Finset.mem_univ _, hnone _⟩
    have hleft : (∑ c : Fin cempNumForms → ZMod 3, 3 ^ cempNumForms * (fiber c).card) =
        3 ^ cempNumForms * ∑ c : Fin cempNumForms → ZMod 3, (fiber c).card :=
      (Finset.mul_sum _ _ _).symm
    have hright : (∑ _c : Fin cempNumForms → ZMod 3, 3 ^ n) =
        3 ^ cempNumForms * 3 ^ n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        smul_eq_mul]
    rw [hleft, hright] at hsum_lt
    exact Nat.lt_of_mul_lt_mul_left hsum_lt
  exact Nat.lt_irrefl _ (lt_of_le_of_lt hsum hlt)

/-- Deterministic CEMP '16 hard quadratic-form matrix on `n` ternary variables (`7 ≤ n / 1000`). -/
noncomputable def cempHardMatrix (n : Nat) : QuadMatrix n :=
  if h : 7 ≤ cempBlock n then (exists_nonBadQuad h).choose else fun _ _ => 0

/-- Deterministic target output vector `c : Fin 900 → ZMod 3` for `hardTernaryFn n`. -/
noncomputable def cempHardTarget (n : Nat) : Fin cempNumForms → ZMod 3 :=
  (exists_large_quad_fiber n (cempHardMatrix n)).choose

open Classical in
/-- **Explicit CEMP '16 Hard Ternary Function (`hardTernaryFn n`):**
Tests whether `quadEval (cempHardMatrix n) j (toZMod3Vec x) = cempHardTarget n j` for all
`j : Fin 900`. Completely deterministic in `n`, with `|(hardTernaryFn n)⁻¹(true)| ≥ 3^{n - 900}`
and biclique avoidance across all three partition sizes when `7 ≤ n / 1000`. -/
noncomputable def hardTernaryFn (n : Nat) (x : Fin n → Fin 3) : Bool :=
  decide (∀ j, quadEval (cempHardMatrix n) j (toZMod3Vec x) = cempHardTarget n j)

open Classical in
/-- Specification of `hardTernaryFn n`: fiber lower bound and (for `n ≥ 7000`) `NonBadQuad`. -/
theorem hardTernaryFn_spec (n : Nat) :
    (∀ x, hardTernaryFn n x = true ↔
      ∀ j, quadEval (cempHardMatrix n) j (toZMod3Vec x) = cempHardTarget n j) ∧
    (3 ^ n ≤ 3 ^ cempNumForms *
      (Finset.univ.filter fun x => hardTernaryFn n x = true).card) ∧
    (7 ≤ cempBlock n → NonBadQuad (cempHardMatrix n)) := by
  refine ⟨fun x => ?_, ?_, fun hq => ?_⟩
  · unfold hardTernaryFn
    rw [decide_eq_true_eq]
  · have hf := (exists_large_quad_fiber n (cempHardMatrix n)).choose_spec
    have heq_set : (Finset.univ.filter fun x : Fin n → Fin 3 => hardTernaryFn n x = true) =
        Finset.univ.filter fun x : Fin n → Fin 3 =>
          ∀ j, quadEval (cempHardMatrix n) j (toZMod3Vec x) = cempHardTarget n j := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hardTernaryFn, decide_eq_true_eq]
    change 3 ^ n ≤ 3 ^ cempNumForms * _
    rw [heq_set]
    exact hf
  · unfold cempHardMatrix
    rw [dite_eq_left_of_eq_true (eq_true hq)]
    exact (exists_nonBadQuad hq).choose_spec

/-! ## Section 4: Two-Cut Biclique Bound & `2^{\Omega(n)}` Ternary `1-NBP` Lower Bound -/

/-- Single-term `add_pow` binomial bound: `Nat.choose n m * x ^ m * y ^ (n - m) ≤ (x + y) ^ n`. -/
private theorem choose_mul_pow_le_add_pow {n m x y : Nat} (hm : m ≤ n) :
    Nat.choose n m * x ^ m * y ^ (n - m) ≤ (x + y) ^ n := by
  have hsum := add_pow x y n
  simp only [Nat.cast_id] at hsum
  have hterm : x ^ m * y ^ (n - m) * Nat.choose n m ≤
      ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * Nat.choose n k :=
    Finset.single_le_sum (f := fun k => x ^ k * y ^ (n - k) * Nat.choose n k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  rw [← hsum] at hterm
  calc Nat.choose n m * x ^ m * y ^ (n - m)
      = x ^ m * y ^ (n - m) * Nat.choose n m := by ring
    _ ≤ (x + y) ^ n := hterm

/-- Number of ordered disjoint pairs `(S1, S2)` with `S1.card = m1` and `S2.card = m2` in `Fin n`
is at most `Nat.choose n m1 * Nat.choose (n - m1) m2`. -/
private theorem ordered_disjoint_pairs_card_le (n m1 m2 : Nat) :
    let Pairs := Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
      p.1.card = m1 ∧ p.2.card = m2 ∧ Disjoint p.1 p.2
    Pairs.card ≤ Nat.choose n m1 * Nat.choose (n - m1) m2 := by
  classical
  intro Pairs
  let fib : Finset (Fin n) → Finset (Finset (Fin n) × Finset (Fin n)) := fun S1 =>
    (Finset.powersetCard m2 (Finset.univ \ S1)).map
      ⟨fun S2 => (S1, S2), fun _ _ h => (Prod.ext_iff.mp h).2⟩
  have hsub : Pairs ⊆ (Finset.powersetCard m1 (Finset.univ : Finset (Fin n))).biUnion fib := by
    rintro ⟨S1, S2⟩ hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨hc1, hc2, hdisj⟩
    rw [Finset.mem_biUnion]
    refine ⟨S1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc1⟩, ?_⟩
    rw [Finset.mem_map]
    refine ⟨S2, Finset.mem_powersetCard.mpr ⟨?_, hc2⟩, rfl⟩
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj hi⟩
  have hcard_fib : ∀ S1 ∈ Finset.powersetCard m1 (Finset.univ : Finset (Fin n)),
      (fib S1).card = Nat.choose (n - m1) m2 := by
    intro S1 hS1
    have hc1 := (Finset.mem_powersetCard.mp hS1).2
    dsimp only [fib]
    rw [Finset.card_map, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, hc1]
  calc Pairs.card ≤ ((Finset.powersetCard m1 Finset.univ).biUnion fib).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ S1 ∈ Finset.powersetCard m1 Finset.univ, (fib S1).card := Finset.card_biUnion_le
    _ = ∑ _S1 ∈ Finset.powersetCard m1 Finset.univ, Nat.choose (n - m1) m2 :=
        Finset.sum_congr rfl hcard_fib
    _ = Nat.choose n m1 * Nat.choose (n - m1) m2 := by
        simp [Finset.card_powersetCard]

/-- Trinomial `(7 + 9 + 9)^n = 25^n` upper bound for Case 4 (`m1 + m2 ≤ n`). -/
private theorem trinomial_bound_case4 {n m1 m2 : Nat} (hm : m1 + m2 ≤ n) :
    Nat.choose n m1 * Nat.choose (n - m1) m2 * 7 ^ m1 * 9 ^ (n - m1) ≤ 25 ^ n := by
  have hm2 : m2 ≤ n - m1 := by omega
  have hm1 : m1 ≤ n := by omega
  have h1 : Nat.choose (n - m1) m2 * 9 ^ m2 * 9 ^ (n - m1 - m2) ≤ 18 ^ (n - m1) := by
    simpa only [show 9 + 9 = 18 by rfl] using choose_mul_pow_le_add_pow (x := 9) (y := 9) hm2
  have h9 : 9 ^ m2 * 9 ^ (n - m1 - m2) = 9 ^ (n - m1) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hm2]
  rw [mul_assoc (Nat.choose (n - m1) m2), h9] at h1
  have h2 : Nat.choose n m1 * Nat.choose (n - m1) m2 * 7 ^ m1 * 9 ^ (n - m1) ≤
      Nat.choose n m1 * 7 ^ m1 * 18 ^ (n - m1) := by
    calc Nat.choose n m1 * Nat.choose (n - m1) m2 * 7 ^ m1 * 9 ^ (n - m1)
        = Nat.choose n m1 * 7 ^ m1 * (Nat.choose (n - m1) m2 * 9 ^ (n - m1)) := by ring
      _ ≤ Nat.choose n m1 * 7 ^ m1 * 18 ^ (n - m1) := Nat.mul_le_mul_left _ h1
  have h3 : Nat.choose n m1 * 7 ^ m1 * 18 ^ (n - m1) ≤ 25 ^ n := by
    simpa only [show 7 + 18 = 25 by rfl] using choose_mul_pow_le_add_pow (x := 7) (y := 18) hm1
  exact le_trans h2 h3

open Classical in
/-- Segment acceptance lifted from `Fin 3` to `ZMod 3`. -/
noncomputable def SegmentAcceptsZMod3 {n : Nat} (P : SemanticNBP n 3) (u v : Fin P.numVertices)
    (S : Finset (Fin n)) : Finset (S → ZMod 3) :=
  Finset.univ.filter fun a : S → ZMod 3 =>
    (fun i : S => ofZMod3 (a i)) ∈ SegmentAccepts P u v S

open Classical in
/-- Complement fiber of `(S1, S3)` decompositions covering `univ \ S2` around a middle vertex pair
`(v1, v2)`. Any element `b ∈ MiddleCompFiber P v1 v2 S2` composes with any
`a2 ∈ SegmentAcceptsZMod3 P v1 v2 S2` to an accepted input of `P`. -/
noncomputable def MiddleCompFiber {n : Nat} (P : SemanticNBP n 3) (v1 v2 : Fin P.numVertices)
    (S2 : Finset (Fin n)) : Finset ((Finset.univ \ S2 : Finset (Fin n)) → ZMod 3) :=
  Finset.univ.filter fun b =>
    ∃ (S1 S3 : Finset (Fin n)),
      S1.card = cempM1 n ∧ S3.card = cempM3 n ∧ Disjoint S1 S2 ∧ Disjoint S1 S3 ∧
      Disjoint S2 S3 ∧ S1 ∪ S2 ∪ S3 = Finset.univ ∧
      (∃ a1 : S1 → Fin 3, a1 ∈ SegmentAccepts P P.start v1 S1 ∧
        ∀ (i : S1) (hiT : i.1 ∈ Finset.univ \ S2), a1 i = ofZMod3 (b ⟨i.1, hiT⟩)) ∧
      (∃ a3 : S3 → Fin 3, a3 ∈ SegmentAccepts P v2 P.accept S3 ∧
        ∀ (k : S3) (hkT : k.1 ∈ Finset.univ \ S2), a3 k = ofZMod3 (b ⟨k.1, hkT⟩))

/-- Gluing `(a1 : S1 → ZMod 3)` (`P.start ~> v`) with `(b : univ \ S1 → ZMod 3)` (`v ~> P.accept`)
produces an accepted input for `hardTernaryFn n`. -/
private theorem glue_two_seg_accepts {n : Nat} {P : SemanticNBP n 3}
    (hacc : Accepts P (hardTernaryFn n))
    (v : Fin P.numVertices) (S : Finset (Fin n))
    {a : S → ZMod 3} (ha : a ∈ SegmentAcceptsZMod3 P P.start v S)
    {b : (Finset.univ \ S : Finset (Fin n)) → ZMod 3}
    (hb : b ∈ SegmentAcceptsZMod3 P v P.accept (Finset.univ \ S)) :
    ∀ j, quadEval (cempHardMatrix n) j (glueZMod3 S (Finset.univ \ S) a b 0) =
      cempHardTarget n j := by
  classical
  unfold SegmentAcceptsZMod3 at ha hb
  rw [Finset.mem_filter] at ha hb
  rcases ha.2 with ⟨p1, hw1, _, hpv1, hpa1⟩
  rcases hb.2 with ⟨p2, hw2, _, hpv2, hpa2⟩
  let zZ := glueZMod3 S (Finset.univ \ S) a b 0
  let z := ofZMod3Vec zZ
  have hc1 : PathConsistent z p1 := by
    intro e he
    have hiS : e.var ∈ S := hpv1 ▸ mem_pathVars_iff.mpr ⟨e, he, rfl⟩
    have hpar := hpa1 e he
    dsimp only [z, ofZMod3Vec, zZ, glueZMod3]
    rw [dite_eq_left_of_eq_true (eq_true hiS)]
    exact hpar.2
  have hc2 : PathConsistent z p2 := by
    intro e he
    have hiT : e.var ∈ (Finset.univ \ S : Finset (Fin n)) := by
      rw [← hpv2]; exact mem_pathVars_iff.mpr ⟨e, he, rfl⟩
    have hinS : e.var ∉ S := (Finset.mem_sdiff.mp hiT).2
    have hpar := hpa2 e he
    dsimp only [z, ofZMod3Vec, zZ, glueZMod3]
    rw [dite_eq_right_of_eq_false (eq_false hinS), dite_eq_left_of_eq_true (eq_true hiT)]
    exact hpar.2
  have hfx : hardTernaryFn n z = true :=
    (hacc z).mpr ⟨p1 ++ p2, hw1.append hw2, pathConsistent_append.mpr ⟨hc1, hc2⟩⟩
  have hz_eq : toZMod3Vec z = zZ := by
    funext i
    simp [z, ofZMod3Vec, toZMod3Vec]
  intro j
  have hgoal := ((hardTernaryFn_spec n).1 z).mp hfx j
  rwa [hz_eq] at hgoal

/-- Gluing `(a2 : S2 → ZMod 3)` (`v1 ~> v2`) with `(b ∈ MiddleCompFiber P v1 v2 S2)` produces
an accepted input for `hardTernaryFn n`. -/
private theorem glue_middle_fiber_accepts {n : Nat} {P : SemanticNBP n 3}
    (hacc : Accepts P (hardTernaryFn n))
    (v1 v2 : Fin P.numVertices) (S2 : Finset (Fin n))
    {a2 : S2 → ZMod 3} (ha2 : a2 ∈ SegmentAcceptsZMod3 P v1 v2 S2)
    {b : (Finset.univ \ S2 : Finset (Fin n)) → ZMod 3}
    (hb : b ∈ MiddleCompFiber P v1 v2 S2) :
    ∀ j, quadEval (cempHardMatrix n) j (glueZMod3 S2 (Finset.univ \ S2) a2 b 0) =
      cempHardTarget n j := by
  classical
  unfold SegmentAcceptsZMod3 at ha2
  unfold MiddleCompFiber at hb
  rw [Finset.mem_filter] at ha2 hb
  rcases ha2.2 with ⟨p2, hw2, _, hpv2, hpa2⟩
  rcases hb.2 with ⟨S1, S3, _, _, h12, _, h23, _, ⟨a1, hseg1, ha1_eq⟩, ⟨a3, hseg3, ha3_eq⟩⟩
  rcases hseg1 with ⟨p1, hw1, _, hpv1, hpa1⟩
  rcases hseg3 with ⟨p3, hw3, _, hpv3, hpa3⟩
  let zZ := glueZMod3 S2 (Finset.univ \ S2) a2 b 0
  let z := ofZMod3Vec zZ
  have hc1 : PathConsistent z p1 := by
    intro e he
    have hi1 : e.var ∈ S1 := hpv1 ▸ mem_pathVars_iff.mpr ⟨e, he, rfl⟩
    have hin2 : e.var ∉ S2 := Finset.disjoint_left.mp h12 hi1
    have hiT : e.var ∈ (Finset.univ \ S2 : Finset (Fin n)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hin2⟩
    have hpar := hpa1 e he
    dsimp only [z, ofZMod3Vec, zZ, glueZMod3]
    rw [dite_eq_right_of_eq_false (eq_false hin2), dite_eq_left_of_eq_true (eq_true hiT),
      ← ha1_eq ⟨e.var, hpar.1⟩ hiT]
    exact hpar.2
  have hc2 : PathConsistent z p2 := by
    intro e he
    have hi2 : e.var ∈ S2 := hpv2 ▸ mem_pathVars_iff.mpr ⟨e, he, rfl⟩
    have hpar := hpa2 e he
    dsimp only [z, ofZMod3Vec, zZ, glueZMod3]
    rw [dite_eq_left_of_eq_true (eq_true hi2)]
    exact hpar.2
  have hc3 : PathConsistent z p3 := by
    intro e he
    have hi3 : e.var ∈ S3 := hpv3 ▸ mem_pathVars_iff.mpr ⟨e, he, rfl⟩
    have hin2 : e.var ∉ S2 := Finset.disjoint_right.mp h23 hi3
    have hiT : e.var ∈ (Finset.univ \ S2 : Finset (Fin n)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hin2⟩
    have hpar := hpa3 e he
    dsimp only [z, ofZMod3Vec, zZ, glueZMod3]
    rw [dite_eq_right_of_eq_false (eq_false hin2), dite_eq_left_of_eq_true (eq_true hiT),
      ← ha3_eq ⟨e.var, hpar.1⟩ hiT]
    exact hpar.2
  have hfx : hardTernaryFn n z = true :=
    (hacc z).mpr ⟨p1 ++ p2 ++ p3, (hw1.append hw2).append hw3,
      pathConsistent_append.mpr ⟨pathConsistent_append.mpr ⟨hc1, hc2⟩, hc3⟩⟩
  have hz_eq : toZMod3Vec z = zZ := by
    funext i
    simp [z, ofZMod3Vec, toZMod3Vec]
  intro j
  have hgoal := ((hardTernaryFn_spec n).1 z).mp hfx j
  rwa [hz_eq] at hgoal

/-- Biclique size exclusion: under `NonBadQuad (cempHardMatrix n)`, for any subset `S` of size
`m1`, `m2`, or `m3`, if a pair of fibers `(A_S, B_T)` glues inside the accepting fiber of
`hardTernaryFn n` and `3 ^ (cempD n) ≤ A_S.card`, then `B_T.card < 3 ^ (cempCP n)`. -/
private theorem nonBadQuad_fiber_lt {n : Nat} (hq : 7 ≤ cempBlock n)
    (S : Finset (Fin n)) (hS : S.card = cempM1 n ∨ S.card = cempM2 n ∨ S.card = cempM3 n)
    (A_S : Finset (S → ZMod 3))
    (B_T : Finset ((Finset.univ \ S : Finset (Fin n)) → ZMod 3))
    (hglue : ∀ a ∈ A_S, ∀ b ∈ B_T, ∀ j,
      quadEval (cempHardMatrix n) j (glueZMod3 S (Finset.univ \ S) a b 0) =
        cempHardTarget n j)
    (hA_large : 3 ^ (cempD n) ≤ A_S.card) :
    B_T.card < 3 ^ (cempCP n) := by
  classical
  by_contra hB_large
  rw [not_lt] at hB_large
  rcases extract_linIndep_diffs A_S (cempD n) hA_large with ⟨u0, u, hu0, hu, hδ⟩
  rcases extract_linIndep_diffs B_T (cempCP n) hB_large with ⟨v0, v, hv0, hv, hν⟩
  apply ((hardTernaryFn_spec n).2.2 hq) S hS u0 u hδ v0 v hν
  intro j i k
  have h11 := hglue (u i) (hu i) (v k) (hv k) j
  have h01 := hglue u0 hu0 (v k) (hv k) j
  have h10 := hglue (u i) (hu i) v0 hv0 j
  have h00 := hglue u0 hu0 v0 hv0 j
  have hdisjST : Disjoint S (Finset.univ \ S : Finset (Fin n)) :=
    Finset.disjoint_right.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
  have hdiff := quadEval_cross_diff hdisjST (cempHardMatrix n) j
    (u i) u0 (v k) v0 0
  rw [h11, h01, h10, h00] at hdiff
  simpa using hdiff.symm

/-- Case-wise `Nat` arithmetic bounds over `25`-variable blocks (`block = 1000 = 40 * 25`). -/
private theorem cemp_block_40_ineqs :
    let X : Nat := 25 ^ 25
    let Y1 : Nat := 3 ^ 25 * 7 ^ 7 * 18 ^ 18
    let Y2 : Nat := 3 ^ 25 * 9 ^ 9 * 16 ^ 16
    let Y4 : Nat := 3 ^ 25 * 7 ^ 7 * 9 ^ 18
    2 * (X * 3 ^ 8) ≤ Y1 ∧ 2 ^ 40 ≥ 16 ∧
    8 * (X * 3 ^ 10) ≤ 7 * Y2 ∧ 16 * 7 ^ 40 ≤ 8 ^ 40 ∧
    117 * X ≤ 100 * Y4 ∧ 16 * 27 * 100 ^ 40 ≤ 117 ^ 40 ∧
    3 ^ 10 ≤ 2 ^ 16 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Unified 40-block `Nat` upper bounds across all four cut cases for `n = 1000 * q + rem`. -/
private theorem cemp_four_case_nat_bounds {n : Nat} (hq : 1020 ≤ cempBlock n) :
    let V := 2 ^ (n / 2000)
    4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM1 n) * 3 ^ (cempM1 n + cempCP n)) <
      3 ^ n ∧
    4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM2 n) * 3 ^ (cempM2 n + cempCP n)) <
      3 ^ n ∧
    4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM3 n) * 3 ^ (cempM3 n + cempCP n)) <
      3 ^ n ∧
    4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM1 n) *
        Nat.choose (n - cempM1 n) (cempM2 n) * 3 ^ (3 * cempD n)) < 3 ^ n := by
  intro V
  let q := cempBlock n
  let rem := n % 1000
  have hrem_lt : rem < 1000 := Nat.mod_lt n (by omega)
  have hdiv : 1000 * q + rem = n := Nat.div_add_mod n 1000
  have hV_sq : V ^ 2 ≤ 2 ^ (q + 1) := by
    dsimp only [V]
    rw [← Nat.pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    have hn_div : n / 2000 ≤ (q + 1) / 2 := by omega
    omega
  have hpow3 : ∀ {a b : Nat}, a ≤ b → 3 ^ a ≤ 3 ^ b := fun h =>
    Nat.pow_le_pow_right (by decide : 0 < 3) h
  have h3_1900 : 3 ^ (10 * 190) ≤ 2 ^ (16 * 190) := by
    have hbase := cemp_block_40_ineqs.2.2.2.2.2.2
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left hbase 190
  have hhead : 4 * 3 ^ (cempNumForms + rem) * V ^ 2 < 16 ^ q := by
    have hrem_le : 3 ^ (cempNumForms + rem) ≤ 3 ^ (10 * 190) :=
      hpow3 (by unfold cempNumForms; omega)
    have h2_bd : 4 * 2 ^ (16 * 190) * 2 ^ (q + 1) < 16 ^ q := by
      rw [show 16 ^ q = 2 ^ (4 * q) by rw [show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_mul]]
      have h2pow_alg : ∀ (e : Nat), 4 * 2 ^ e * 2 ^ (q + 1) = 2 ^ (q + (e + 3)) := fun e => by
        rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add, ← Nat.pow_add]
        exact congrArg (2 ^ ·) (by omega)
      rw [h2pow_alg (16 * 190)]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hmul : 4 * 3 ^ (cempNumForms + rem) * V ^ 2 ≤ 4 * 2 ^ (16 * 190) * 2 ^ (q + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (le_trans hrem_le h3_1900)) hV_sq
    exact lt_of_le_of_lt hmul h2_bd
  have hhead0 : 4 * 3 ^ cempNumForms * V ^ 2 < 16 ^ q := by
    have h0 : 3 ^ cempNumForms ≤ 3 ^ (cempNumForms + rem) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h0)) hhead
  have hm1_le : cempM1 n ≤ n := by unfold cempM1; omega
  have hm2_le : cempM2 n ≤ n := by unfold cempM2; omega
  have hm3_le : cempM3 n ≤ n := by unfold cempM3; omega
  have hm12_le : cempM1 n + cempM2 n ≤ n := by unfold cempM1 cempM2; omega
  have hb1 := choose_mul_pow_le_add_pow (x := 7) (y := 18) hm1_le
  have hb2 := choose_mul_pow_le_add_pow (x := 9) (y := 16) hm2_le
  have hb3 := choose_mul_pow_le_add_pow (x := 9) (y := 16) hm3_le
  have hb4 := trinomial_bound_case4 hm12_le
  rw [show 7 + 18 = 25 by rfl] at hb1
  rw [show 9 + 16 = 25 by rfl] at hb2
  rw [show 9 + 16 = 25 by rfl] at hb3
  obtain ⟨h25_1, h2_40, h25_2, h8_40, h25_4, h117_40, _⟩ := cemp_block_40_ineqs
  have hcase1 : 16 ^ q * (25 ^ (1000 * q) * 3 ^ (320 * q)) ≤
      (3 ^ 1000 * 7 ^ 280 * 18 ^ 720) ^ q := by
    have hstep : 16 * (25 ^ 1000 * 3 ^ 320) ≤ 3 ^ 1000 * 7 ^ 280 * 18 ^ 720 := by
      have hpow40 : 2 ^ 40 * (25 ^ 25 * 3 ^ 8) ^ 40 ≤ (3 ^ 25 * 7 ^ 7 * 18 ^ 18) ^ 40 := by
        calc 2 ^ 40 * (25 ^ 25 * 3 ^ 8) ^ 40
            = (2 * (25 ^ 25 * 3 ^ 8)) ^ 40 := (Nat.mul_pow _ _ _).symm
          _ ≤ (3 ^ 25 * 7 ^ 7 * 18 ^ 18) ^ 40 := Nat.pow_le_pow_left h25_1 40
      have h16_40 : 16 * (25 ^ 25 * 3 ^ 8) ^ 40 ≤ (3 ^ 25 * 7 ^ 7 * 18 ^ 18) ^ 40 :=
        le_trans (Nat.mul_le_mul_right _ h2_40) hpow40
      have hl : 25 ^ 1000 * 3 ^ 320 = (25 ^ 25 * 3 ^ 8) ^ 40 := by
        rw [show (1000 : Nat) = 25 * 40 from rfl, show (320 : Nat) = 8 * 40 from rfl,
          Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
      have hr : 3 ^ 1000 * 7 ^ 280 * 18 ^ 720 = (3 ^ 25 * 7 ^ 7 * 18 ^ 18) ^ 40 := by
        rw [show (1000 : Nat) = 25 * 40 from rfl, show (280 : Nat) = 7 * 40 from rfl,
          show (720 : Nat) = 18 * 40 from rfl,
          Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow, ← Nat.mul_pow]
      rwa [← hl, ← hr] at h16_40
    calc 16 ^ q * (25 ^ (1000 * q) * 3 ^ (320 * q))
        = (16 * (25 ^ 1000 * 3 ^ 320)) ^ q := by
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      _ ≤ (3 ^ 1000 * 7 ^ 280 * 18 ^ 720) ^ q := Nat.pow_le_pow_left hstep q
  have hcase2 : 16 ^ q * (25 ^ (1000 * q) * 3 ^ (400 * q)) ≤
      (3 ^ 1000 * 9 ^ 360 * 16 ^ 640) ^ q := by
    have hstep : 16 * (25 ^ 1000 * 3 ^ 400) ≤ 3 ^ 1000 * 9 ^ 360 * 16 ^ 640 := by
      have hpow40 : 8 ^ 40 * (25 ^ 25 * 3 ^ 10) ^ 40 ≤
          7 ^ 40 * (3 ^ 25 * 9 ^ 9 * 16 ^ 16) ^ 40 := by
        calc 8 ^ 40 * (25 ^ 25 * 3 ^ 10) ^ 40
            = (8 * (25 ^ 25 * 3 ^ 10)) ^ 40 := (Nat.mul_pow _ _ _).symm
          _ ≤ (7 * (3 ^ 25 * 9 ^ 9 * 16 ^ 16)) ^ 40 := Nat.pow_le_pow_left h25_2 40
          _ = 7 ^ 40 * (3 ^ 25 * 9 ^ 9 * 16 ^ 16) ^ 40 := Nat.mul_pow _ _ _
      have h16_7 : 16 * 7 ^ 40 * (25 ^ 25 * 3 ^ 10) ^ 40 ≤
          7 ^ 40 * (3 ^ 25 * 9 ^ 9 * 16 ^ 16) ^ 40 :=
        le_trans (Nat.mul_le_mul_right _ h8_40) hpow40
      have hfin : 16 * (25 ^ 25 * 3 ^ 10) ^ 40 ≤ (3 ^ 25 * 9 ^ 9 * 16 ^ 16) ^ 40 := by
        have h7pos : 0 < 7 ^ 40 := Nat.pow_pos (by omega)
        refine Nat.le_of_mul_le_mul_left ?_ h7pos
        calc 7 ^ 40 * (16 * (25 ^ 25 * 3 ^ 10) ^ 40)
            = 16 * 7 ^ 40 * (25 ^ 25 * 3 ^ 10) ^ 40 := by ac_rfl
          _ ≤ 7 ^ 40 * (3 ^ 25 * 9 ^ 9 * 16 ^ 16) ^ 40 := h16_7
      have hl : 25 ^ 1000 * 3 ^ 400 = (25 ^ 25 * 3 ^ 10) ^ 40 := by
        rw [show (1000 : Nat) = 25 * 40 from rfl, show (400 : Nat) = 10 * 40 from rfl,
          Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
      have hr : 3 ^ 1000 * 9 ^ 360 * 16 ^ 640 = (3 ^ 25 * 9 ^ 9 * 16 ^ 16) ^ 40 := by
        rw [show (1000 : Nat) = 25 * 40 from rfl, show (360 : Nat) = 9 * 40 from rfl,
          show (640 : Nat) = 16 * 40 from rfl,
          Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow, ← Nat.mul_pow]
      rwa [← hl, ← hr] at hfin
    calc 16 ^ q * (25 ^ (1000 * q) * 3 ^ (400 * q))
        = (16 * (25 ^ 1000 * 3 ^ 400)) ^ q := by
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      _ ≤ (3 ^ 1000 * 9 ^ 360 * 16 ^ 640) ^ q := Nat.pow_le_pow_left hstep q
  have hcase4 : 16 ^ q * (25 ^ (1000 * q) * 3 ^ (3 * q)) ≤
      (3 ^ 1000 * 7 ^ 280 * 9 ^ 720) ^ q := by
    have hstep : 16 * 27 * 25 ^ 1000 ≤ 3 ^ 1000 * 7 ^ 280 * 9 ^ 720 := by
      have hpow40 : 16 * 27 * 100 ^ 40 * (25 ^ 25) ^ 40 ≤
          100 ^ 40 * (3 ^ 25 * 7 ^ 7 * 9 ^ 18) ^ 40 := by
        calc 16 * 27 * 100 ^ 40 * (25 ^ 25) ^ 40
            ≤ 117 ^ 40 * (25 ^ 25) ^ 40 := Nat.mul_le_mul_right _ h117_40
          _ = (117 * 25 ^ 25) ^ 40 := (Nat.mul_pow _ _ _).symm
          _ ≤ (100 * (3 ^ 25 * 7 ^ 7 * 9 ^ 18)) ^ 40 := Nat.pow_le_pow_left h25_4 40
          _ = 100 ^ 40 * (3 ^ 25 * 7 ^ 7 * 9 ^ 18) ^ 40 := Nat.mul_pow _ _ _
      have hfin : 16 * 27 * (25 ^ 25) ^ 40 ≤ (3 ^ 25 * 7 ^ 7 * 9 ^ 18) ^ 40 := by
        have h100pos : 0 < 100 ^ 40 := Nat.pow_pos (by omega)
        refine Nat.le_of_mul_le_mul_left ?_ h100pos
        calc 100 ^ 40 * (16 * 27 * (25 ^ 25) ^ 40)
            = 16 * 27 * 100 ^ 40 * (25 ^ 25) ^ 40 := by ac_rfl
          _ ≤ 100 ^ 40 * (3 ^ 25 * 7 ^ 7 * 9 ^ 18) ^ 40 := hpow40
      have hl : 25 ^ 1000 = (25 ^ 25) ^ 40 := by
        rw [show (1000 : Nat) = 25 * 40 from rfl, Nat.pow_mul]
      have hr : 3 ^ 1000 * 7 ^ 280 * 9 ^ 720 = (3 ^ 25 * 7 ^ 7 * 9 ^ 18) ^ 40 := by
        rw [show (1000 : Nat) = 25 * 40 from rfl, show (280 : Nat) = 7 * 40 from rfl,
          show (720 : Nat) = 18 * 40 from rfl,
          Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow, ← Nat.mul_pow]
      rwa [← hl, ← hr] at hfin
    calc 16 ^ q * (25 ^ (1000 * q) * 3 ^ (3 * q))
        = (16 * 27 * 25 ^ 1000) ^ q := by
          rw [show (27 : Nat) = 3 ^ 3 by rfl, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul,
            ← Nat.pow_mul]
          ac_rfl
      _ ≤ (3 ^ 1000 * 7 ^ 280 * 9 ^ 720) ^ q := Nat.pow_le_pow_left hstep q
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case 1
    let W := 7 ^ cempM1 n * 18 ^ (n - cempM1 n)
    have hpos_m : 0 < 25 ^ (1000 * q) * 3 ^ (320 * q) * 25 ^ rem :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
        (Nat.pow_pos (by omega))
    have hlhs_le : 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM1 n) *
          3 ^ (cempM1 n + cempCP n)) * W ≤
        (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ (1000 * q) * 3 ^ (320 * q) * 25 ^ rem) := by
      calc 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM1 n) *
              3 ^ (cempM1 n + cempCP n)) * W
          = (4 * 3 ^ cempNumForms * V ^ 2) *
              ((Nat.choose n (cempM1 n) * 7 ^ cempM1 n * 18 ^ (n - cempM1 n)) *
                3 ^ (cempM1 n + cempCP n)) := by dsimp only [W]; ac_rfl
        _ ≤ (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ n * 3 ^ (320 * q)) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul hb1 ?_)
            dsimp only [cempM1, cempCP]; exact le_of_eq (congrArg (3 ^ ·) (by omega))
        _ = (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ (1000 * q) * 3 ^ (320 * q) * 25 ^ rem) := by
            rw [show n = 1000 * q + rem from hdiv.symm, Nat.pow_add]; ac_rfl
    have hrhs_eq : (3 ^ 1000 * 7 ^ 280 * 18 ^ 720) ^ q * 54 ^ rem = 3 ^ n * W := by
      have hm1q : cempM1 n = 280 * q := rfl
      dsimp only [W]
      rw [hm1q, show n - 280 * q = 720 * q + rem by omega, show n = 1000 * q + rem from hdiv.symm,
        Nat.pow_add (3 : Nat), Nat.pow_add (18 : Nat), show (54 : Nat) = 3 * 18 by rfl,
        Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
        ← Nat.pow_mul (3 : Nat) 1000 q, ← Nat.pow_mul (7 : Nat) 280 q,
        ← Nat.pow_mul (18 : Nat) 720 q]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hlt_w : 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM1 n) *
          3 ^ (cempM1 n + cempCP n)) * W < 3 ^ n * W := by
      calc _ ≤ (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ (1000 * q) * 3 ^ (320 * q) * 25 ^ rem) :=
            hlhs_le
        _ < 16 ^ q * (25 ^ (1000 * q) * 3 ^ (320 * q) * 25 ^ rem) :=
            Nat.mul_lt_mul_of_pos_right hhead0 hpos_m
        _ = 16 ^ q * (25 ^ (1000 * q) * 3 ^ (320 * q)) * 25 ^ rem := by ac_rfl
        _ ≤ (3 ^ 1000 * 7 ^ 280 * 18 ^ 720) ^ q * 54 ^ rem :=
            Nat.mul_le_mul hcase1 (Nat.pow_le_pow_left (by omega) rem)
        _ = 3 ^ n * W := hrhs_eq
    exact Nat.lt_of_mul_lt_mul_right hlt_w
  · -- Case 2
    let W := 9 ^ cempM2 n * 16 ^ (n - cempM2 n)
    have hpos_m : 0 < 25 ^ (1000 * q) * 3 ^ (400 * q) * 25 ^ rem :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
        (Nat.pow_pos (by omega))
    have hlhs_le : 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM2 n) *
          3 ^ (cempM2 n + cempCP n)) * W ≤
        (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ (1000 * q) * 3 ^ (400 * q) * 25 ^ rem) := by
      calc 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM2 n) *
              3 ^ (cempM2 n + cempCP n)) * W
          = (4 * 3 ^ cempNumForms * V ^ 2) *
              ((Nat.choose n (cempM2 n) * 9 ^ cempM2 n * 16 ^ (n - cempM2 n)) *
                3 ^ (cempM2 n + cempCP n)) := by dsimp only [W]; ac_rfl
        _ ≤ (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ n * 3 ^ (400 * q)) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul hb2 ?_)
            dsimp only [cempM2, cempCP]; exact le_of_eq (congrArg (3 ^ ·) (by omega))
        _ = (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ (1000 * q) * 3 ^ (400 * q) * 25 ^ rem) := by
            rw [show n = 1000 * q + rem from hdiv.symm, Nat.pow_add]; ac_rfl
    have hrhs_eq : (3 ^ 1000 * 9 ^ 360 * 16 ^ 640) ^ q * 48 ^ rem = 3 ^ n * W := by
      have hm2q : cempM2 n = 360 * q := rfl
      dsimp only [W]
      rw [hm2q, show n - 360 * q = 640 * q + rem by omega, show n = 1000 * q + rem from hdiv.symm,
        Nat.pow_add (3 : Nat), Nat.pow_add (16 : Nat), show (48 : Nat) = 3 * 16 by rfl,
        Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
        ← Nat.pow_mul (3 : Nat) 1000 q, ← Nat.pow_mul (9 : Nat) 360 q,
        ← Nat.pow_mul (16 : Nat) 640 q]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hlt_w : 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM2 n) *
          3 ^ (cempM2 n + cempCP n)) * W < 3 ^ n * W := by
      calc _ ≤ (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ (1000 * q) * 3 ^ (400 * q) * 25 ^ rem) :=
            hlhs_le
        _ < 16 ^ q * (25 ^ (1000 * q) * 3 ^ (400 * q) * 25 ^ rem) :=
            Nat.mul_lt_mul_of_pos_right hhead0 hpos_m
        _ = 16 ^ q * (25 ^ (1000 * q) * 3 ^ (400 * q)) * 25 ^ rem := by ac_rfl
        _ ≤ (3 ^ 1000 * 9 ^ 360 * 16 ^ 640) ^ q * 48 ^ rem :=
            Nat.mul_le_mul hcase2 (Nat.pow_le_pow_left (by omega) rem)
        _ = 3 ^ n * W := hrhs_eq
    exact Nat.lt_of_mul_lt_mul_right hlt_w
  · -- Case 3
    let W := 9 ^ cempM3 n * 16 ^ (n - cempM3 n)
    have hpos_m : 0 < 25 ^ (1000 * q) * 3 ^ (400 * q) * 25 ^ rem :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
        (Nat.pow_pos (by omega))
    have hm3_eq : cempM3 n = 360 * q + rem := by
      dsimp only [cempM3, cempM1, cempM2]; omega
    have hlhs_le : 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM3 n) *
          3 ^ (cempM3 n + cempCP n)) * W ≤
        (4 * 3 ^ (cempNumForms + rem) * V ^ 2) *
          (25 ^ (1000 * q) * 3 ^ (400 * q) * 25 ^ rem) := by
      calc 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM3 n) *
              3 ^ (cempM3 n + cempCP n)) * W
          = (4 * 3 ^ cempNumForms * V ^ 2) *
              ((Nat.choose n (cempM3 n) * 9 ^ cempM3 n * 16 ^ (n - cempM3 n)) *
                3 ^ (cempM3 n + cempCP n)) := by dsimp only [W]; ac_rfl
        _ ≤ (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ n * 3 ^ (400 * q + rem)) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul hb3 ?_)
            rw [hm3_eq]; dsimp only [cempCP]; exact le_of_eq (congrArg (3 ^ ·) (by omega))
        _ = (4 * 3 ^ (cempNumForms + rem) * V ^ 2) *
              (25 ^ (1000 * q) * 3 ^ (400 * q) * 25 ^ rem) := by
            rw [show n = 1000 * q + rem from hdiv.symm, Nat.pow_add (25 : Nat),
              show 400 * q + rem = rem + 400 * q by omega, Nat.pow_add (3 : Nat),
              Nat.pow_add (3 : Nat)]
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hrhs_eq : (3 ^ 1000 * 9 ^ 360 * 16 ^ 640) ^ q * 27 ^ rem = 3 ^ n * W := by
      dsimp only [W]
      rw [hm3_eq, show n - (360 * q + rem) = 640 * q by omega,
        show n = 1000 * q + rem from hdiv.symm, Nat.pow_add (3 : Nat), Nat.pow_add (9 : Nat),
        show (27 : Nat) = 3 * 9 by rfl, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
        ← Nat.pow_mul (3 : Nat) 1000 q, ← Nat.pow_mul (9 : Nat) 360 q,
        ← Nat.pow_mul (16 : Nat) 640 q]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hlt_w : 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM3 n) *
          3 ^ (cempM3 n + cempCP n)) * W < 3 ^ n * W := by
      calc _ ≤ (4 * 3 ^ (cempNumForms + rem) * V ^ 2) *
              (25 ^ (1000 * q) * 3 ^ (400 * q) * 25 ^ rem) := hlhs_le
        _ < 16 ^ q * (25 ^ (1000 * q) * 3 ^ (400 * q) * 25 ^ rem) :=
            Nat.mul_lt_mul_of_pos_right hhead hpos_m
        _ = 16 ^ q * (25 ^ (1000 * q) * 3 ^ (400 * q)) * 25 ^ rem := by ac_rfl
        _ ≤ (3 ^ 1000 * 9 ^ 360 * 16 ^ 640) ^ q * 27 ^ rem :=
            Nat.mul_le_mul hcase2 (Nat.pow_le_pow_left (by omega) rem)
        _ = 3 ^ n * W := hrhs_eq
    exact Nat.lt_of_mul_lt_mul_right hlt_w
  · -- Case 4
    let W := 7 ^ cempM1 n * 9 ^ (n - cempM1 n)
    have hpos_m : 0 < 25 ^ (1000 * q) * 3 ^ (3 * q) * 25 ^ rem :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
        (Nat.pow_pos (by omega))
    have hlhs_le : 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM1 n) *
          Nat.choose (n - cempM1 n) (cempM2 n) * 3 ^ (3 * cempD n)) * W ≤
        (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ (1000 * q) * 3 ^ (3 * q) * 25 ^ rem) := by
      calc 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM1 n) *
              Nat.choose (n - cempM1 n) (cempM2 n) * 3 ^ (3 * cempD n)) * W
          = (4 * 3 ^ cempNumForms * V ^ 2) *
              ((Nat.choose n (cempM1 n) * Nat.choose (n - cempM1 n) (cempM2 n) *
                7 ^ cempM1 n * 9 ^ (n - cempM1 n)) * 3 ^ (3 * q)) := by
              dsimp only [W, cempD, q]; ac_rfl
        _ ≤ (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ n * 3 ^ (3 * q)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb4)
        _ = (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ (1000 * q) * 3 ^ (3 * q) * 25 ^ rem) := by
            rw [show n = 1000 * q + rem from hdiv.symm, Nat.pow_add]; ac_rfl
    have hrhs_eq : (3 ^ 1000 * 7 ^ 280 * 9 ^ 720) ^ q * 27 ^ rem = 3 ^ n * W := by
      have hm1q : cempM1 n = 280 * q := rfl
      dsimp only [W]
      rw [hm1q, show n - 280 * q = 720 * q + rem by omega, show n = 1000 * q + rem from hdiv.symm,
        Nat.pow_add (3 : Nat), Nat.pow_add (9 : Nat), show (27 : Nat) = 3 * 9 by rfl,
        Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
        ← Nat.pow_mul (3 : Nat) 1000 q, ← Nat.pow_mul (7 : Nat) 280 q,
        ← Nat.pow_mul (9 : Nat) 720 q]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hlt_w : 4 * 3 ^ cempNumForms * (V ^ 2 * Nat.choose n (cempM1 n) *
          Nat.choose (n - cempM1 n) (cempM2 n) * 3 ^ (3 * cempD n)) * W < 3 ^ n * W := by
      calc _ ≤ (4 * 3 ^ cempNumForms * V ^ 2) * (25 ^ (1000 * q) * 3 ^ (3 * q) * 25 ^ rem) :=
            hlhs_le
        _ < 16 ^ q * (25 ^ (1000 * q) * 3 ^ (3 * q) * 25 ^ rem) :=
            Nat.mul_lt_mul_of_pos_right hhead0 hpos_m
        _ = 16 ^ q * (25 ^ (1000 * q) * 3 ^ (3 * q)) * 25 ^ rem := by ac_rfl
        _ ≤ (3 ^ 1000 * 7 ^ 280 * 9 ^ 720) ^ q * 27 ^ rem :=
            Nat.mul_le_mul hcase4 (Nat.pow_le_pow_left (by omega) rem)
        _ = 3 ^ n * W := hrhs_eq
    exact Nat.lt_of_mul_lt_mul_right hlt_w

/-- Injectivity of restriction onto a partition `(S, univ \ S)`. -/
private theorem finset_restrict_pair_inj {n : Nat} (S : Finset (Fin n)) :
    Function.Injective (fun x : Fin n → Fin 3 =>
      ((fun i : S => toZMod3 (x i.1)),
       (fun j : (Finset.univ \ S : Finset (Fin n)) => toZMod3 (x j.1)))) := by
  intro x y hxy
  funext i
  by_cases hi : i ∈ S
  · have h1 := congrFun (Prod.ext_iff.mp hxy).1 ⟨i, hi⟩
    have := congrArg ofZMod3 h1
    simpa using this
  · have hiT : i ∈ (Finset.univ \ S : Finset (Fin n)) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    have h2 := congrFun (Prod.ext_iff.mp hxy).2 ⟨i, hiT⟩
    have := congrArg ofZMod3 h2
    simpa using this

/-- Injectivity of restriction onto a `3`-part partition `(S1, S2, S3)`. -/
private theorem finset_restrict_triple_inj {n : Nat} {S1 S2 S3 : Finset (Fin n)}
    (huniv : S1 ∪ S2 ∪ S3 = Finset.univ) :
    Function.Injective (fun x : Fin n → Fin 3 =>
      ((fun i : S1 => toZMod3 (x i.1)),
       (fun j : S2 => toZMod3 (x j.1)),
       (fun k : S3 => toZMod3 (x k.1)))) := by
  intro x y hxy
  funext i
  have hmem : i ∈ S1 ∪ S2 ∪ S3 := huniv ▸ Finset.mem_univ i
  rcases Finset.mem_union.mp hmem with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · have := congrArg ofZMod3 (congrFun (Prod.ext_iff.mp hxy).1 ⟨i, h1⟩)
      simpa using this
    · have := congrArg ofZMod3 (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp hxy).2).1 ⟨i, h2⟩)
      simpa using this
  · have := congrArg ofZMod3 (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp hxy).2).2 ⟨i, h3⟩)
    simpa using this

/-- Upper bound `Fintype.card (S → ZMod 3) = 3 ^ S.card`. -/
private theorem card_zmod3_fun {n : Nat} (S : Finset (Fin n)) :
    (Finset.univ : Finset (S → ZMod 3)).card = 3 ^ S.card := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card]

/-- **CEMP '16 Exponential Lower Bound for Ternary Semantic `1-NBP` (asymptotic form):**
For every `n ≥ 1020000`, every ternary semantic read-once nondeterministic branching program
(`SemanticNBP n 3` satisfying `IsSemanticReadOnceAccept P`) computing `hardTernaryFn n` has at least
`2 ^ (n / 2000)` vertices. -/
theorem cemp16_ternary_semantic_1nbp_lb_large {n : Nat} (hn : 1020000 ≤ n)
    {P : SemanticNBP n 3} (hacc : Accepts P (hardTernaryFn n))
    (hsem : IsSemanticReadOnceAccept P) :
    2 ^ (n / 2000) ≤ P.numVertices := by
  classical
  have hq : 1020 ≤ cempBlock n := by unfold cempBlock; omega
  have hq7 : 7 ≤ cempBlock n := by omega
  by_contra hltV
  rw [not_le] at hltV
  have hV_le : P.numVertices ≤ 2 ^ (n / 2000) := le_of_lt hltV
  have hV_pos : 1 ≤ P.numVertices := Nat.lt_of_le_of_lt (Nat.zero_le _) P.start.isLt
  have hspec := hardTernaryFn_spec n
  have hlen_n : ∀ x p, AcceptsPath P x p → p.length = n :=
    all_vars_queried_of_quadEval hacc hsem (cempHardMatrix n) (cempHardTarget n 0)
      (fun x hx => (hspec.1 x).mp hx 0)
  have hm12 : cempM1 n + cempM2 n ≤ n := by unfold cempM1 cempM2 cempBlock; omega
  have hdecomp := (twoCut_partition_decompose hacc hsem hm12).1
  let AcceptInputs := Finset.univ.filter fun x : Fin n → Fin 3 => hardTernaryFn n x = true
  let fib1 : Fin P.numVertices × Finset (Fin n) → Finset (Fin n → Fin 3) := fun (v1, S1) =>
    if 3 ^ cempD n ≤ (SegmentAcceptsZMod3 P P.start v1 S1).card then
      AcceptInputs.filter fun x =>
        (fun i : S1 => toZMod3 (x i.1)) ∈ SegmentAcceptsZMod3 P P.start v1 S1 ∧
        (fun j : (Finset.univ \ S1 : Finset (Fin n)) => toZMod3 (x j.1)) ∈
          SegmentAcceptsZMod3 P v1 P.accept (Finset.univ \ S1)
    else ∅
  let fib2 : (Fin P.numVertices × Fin P.numVertices) × Finset (Fin n) → Finset (Fin n → Fin 3) :=
    fun ((v1, v2), S2) =>
      if 3 ^ cempD n ≤ (SegmentAcceptsZMod3 P v1 v2 S2).card then
        AcceptInputs.filter fun x =>
          (fun i : S2 => toZMod3 (x i.1)) ∈ SegmentAcceptsZMod3 P v1 v2 S2 ∧
          (fun j : (Finset.univ \ S2 : Finset (Fin n)) => toZMod3 (x j.1)) ∈
            MiddleCompFiber P v1 v2 S2
      else ∅
  let fib3 : Fin P.numVertices × Finset (Fin n) → Finset (Fin n → Fin 3) := fun (v2, S3) =>
    if 3 ^ cempD n ≤ (SegmentAcceptsZMod3 P v2 P.accept S3).card then
      AcceptInputs.filter fun x =>
        (fun i : S3 => toZMod3 (x i.1)) ∈ SegmentAcceptsZMod3 P v2 P.accept S3 ∧
        (fun j : (Finset.univ \ S3 : Finset (Fin n)) => toZMod3 (x j.1)) ∈
          SegmentAcceptsZMod3 P P.start v2 (Finset.univ \ S3)
    else ∅
  let DisjPairs := Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
    p.1.card = cempM1 n ∧ p.2.card = cempM2 n ∧ Disjoint p.1 p.2
  let fib4 : (Fin P.numVertices × Fin P.numVertices) × (Finset (Fin n) × Finset (Fin n)) →
      Finset (Fin n → Fin 3) := fun ((v1, v2), (S1, S2)) =>
    let S3 := Finset.univ \ (S1 ∪ S2)
    if (SegmentAcceptsZMod3 P P.start v1 S1).card < 3 ^ cempD n ∧
       (SegmentAcceptsZMod3 P v1 v2 S2).card < 3 ^ cempD n ∧
       (SegmentAcceptsZMod3 P v2 P.accept S3).card < 3 ^ cempD n then
      AcceptInputs.filter fun x =>
        (fun i : S1 => toZMod3 (x i.1)) ∈ SegmentAcceptsZMod3 P P.start v1 S1 ∧
        (fun j : S2 => toZMod3 (x j.1)) ∈ SegmentAcceptsZMod3 P v1 v2 S2 ∧
        (fun k : S3 => toZMod3 (x k.1)) ∈ SegmentAcceptsZMod3 P v2 P.accept S3
    else ∅
  let Idx1 := (Finset.univ : Finset (Fin P.numVertices)).product
    (Finset.powersetCard (cempM1 n) (Finset.univ : Finset (Fin n)))
  let Idx2 := (Finset.univ : Finset (Fin P.numVertices × Fin P.numVertices)).product
    (Finset.powersetCard (cempM2 n) (Finset.univ : Finset (Fin n)))
  let Idx3 := (Finset.univ : Finset (Fin P.numVertices)).product
    (Finset.powersetCard (cempM3 n) (Finset.univ : Finset (Fin n)))
  let Idx4 := (Finset.univ : Finset (Fin P.numVertices × Fin P.numVertices)).product DisjPairs
  let C1 := Idx1.biUnion fib1
  let C2 := Idx2.biUnion fib2
  let C3 := Idx3.biUnion fib3
  let C4 := Idx4.biUnion fib4
  have hcover : AcceptInputs ⊆ C1 ∪ C2 ∪ C3 ∪ C4 := by
    intro x hx
    have hfx : hardTernaryFn n x = true := (Finset.mem_filter.mp hx).2
    rcases (hacc x).mp hfx with ⟨p, hp⟩
    rcases hdecomp x ⟨p, hp, hlen_n x p hp⟩ with
      ⟨v1, v2, S1, S2, S3, hc1, hc2, hc3, h12, h13, h23, huniv, hs1, hs2, hs3⟩
    have hx1 : (fun i : S1 => toZMod3 (x i.1)) ∈ SegmentAcceptsZMod3 P P.start v1 S1 := by
      unfold SegmentAcceptsZMod3
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using hs1⟩
    have hx2 : (fun i : S2 => toZMod3 (x i.1)) ∈ SegmentAcceptsZMod3 P v1 v2 S2 := by
      unfold SegmentAcceptsZMod3
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using hs2⟩
    have hx3 : (fun i : S3 => toZMod3 (x i.1)) ∈ SegmentAcceptsZMod3 P v2 P.accept S3 := by
      unfold SegmentAcceptsZMod3
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using hs3⟩
    have hS23_eq : S2 ∪ S3 = Finset.univ \ S1 := by
      ext i
      have hu : i ∈ S1 ∪ S2 ∪ S3 := huniv ▸ Finset.mem_univ i
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu ⊢
      constructor
      · intro h
        rcases h with h2 | h3
        · exact Finset.disjoint_right.mp h12 h2
        · exact Finset.disjoint_right.mp h13 h3
      · intro hi1
        rcases hu with (h1 | h2) | h3
        · exact absurd h1 hi1
        · exact Or.inl h2
        · exact Or.inr h3
    have hS12_eq : S1 ∪ S2 = Finset.univ \ S3 := by
      ext i
      have hu : i ∈ S1 ∪ S2 ∪ S3 := huniv ▸ Finset.mem_univ i
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu ⊢
      constructor
      · intro h
        rcases h with h1 | h2
        · exact Finset.disjoint_left.mp h13 h1
        · exact Finset.disjoint_left.mp h23 h2
      · intro hi3
        rcases hu with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd h3 hi3
    have hS3_eq : S3 = Finset.univ \ (S1 ∪ S2) := by
      rw [hS12_eq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
    by_cases hbig1 : 3 ^ cempD n ≤ (SegmentAcceptsZMod3 P P.start v1 S1).card
    · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      refine ⟨(v1, S1), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc1⟩⟩, ?_⟩
      dsimp only [fib1]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbig1), Finset.mem_filter]
      refine ⟨hx, hx1, ?_⟩
      unfold SegmentAcceptsZMod3
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hs2 with ⟨p2, hw2, hro2, hpv2, hpa2⟩
      rcases hs3 with ⟨p3, hw3, hro3, hpv3, hpa3⟩
      refine ⟨p2 ++ p3, hw2.append hw3, pathReadOnce_append_iff.mpr ⟨hro2, hro3,
        by rw [hpv2, hpv3]; exact h23⟩, ?_, ?_⟩
      · rw [PathVars, List.map_append, List.toFinset_append]
        exact (congrArg₂ (· ∪ ·) hpv2 hpv3).trans hS23_eq
      · intro e he
        rw [List.mem_append] at he
        rcases he with hm2 | hm3
        · have heS2 : e.var ∈ S2 := hpv2 ▸ mem_pathVars_iff.mpr ⟨e, hm2, rfl⟩
          have heT1 : e.var ∈ (Finset.univ \ S1 : Finset (Fin n)) :=
            hS23_eq ▸ Finset.mem_union_left S3 heS2
          refine ⟨heT1, ?_⟩
          simpa using (hpa2 e hm2).2
        · have heS3 : e.var ∈ S3 := hpv3 ▸ mem_pathVars_iff.mpr ⟨e, hm3, rfl⟩
          have heT1 : e.var ∈ (Finset.univ \ S1 : Finset (Fin n)) :=
            hS23_eq ▸ Finset.mem_union_right S2 heS3
          refine ⟨heT1, ?_⟩
          simpa using (hpa3 e hm3).2
    · by_cases hbig2 : 3 ^ cempD n ≤ (SegmentAcceptsZMod3 P v1 v2 S2).card
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨((v1, v2), S2), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc2⟩⟩, ?_⟩
        dsimp only [fib2]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hbig2), Finset.mem_filter]
        refine ⟨hx, hx2, ?_⟩
        unfold MiddleCompFiber
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, S1, S3, hc1, hc3, h12, h13, h23, huniv, ?_, ?_⟩
        · exact ⟨(fun i : S1 => x i.1), hs1, fun i hiT => by simp⟩
        · exact ⟨(fun k : S3 => x k.1), hs3, fun k hkT => by simp⟩
      · by_cases hbig3 : 3 ^ cempD n ≤ (SegmentAcceptsZMod3 P v2 P.accept S3).card
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨(v2, S3), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc3⟩⟩, ?_⟩
          dsimp only [fib3]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hbig3), Finset.mem_filter]
          refine ⟨hx, hx3, ?_⟩
          unfold SegmentAcceptsZMod3
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hs1 with ⟨p1, hw1, hro1, hpv1, hpa1⟩
          rcases hs2 with ⟨p2, hw2, hro2, hpv2, hpa2⟩
          refine ⟨p1 ++ p2, hw1.append hw2, pathReadOnce_append_iff.mpr ⟨hro1, hro2,
            by rw [hpv1, hpv2]; exact h12⟩, ?_, ?_⟩
          · rw [PathVars, List.map_append, List.toFinset_append]
            exact (congrArg₂ (· ∪ ·) hpv1 hpv2).trans hS12_eq
          · intro e he
            rw [List.mem_append] at he
            rcases he with hm1 | hm2
            · have heS1 : e.var ∈ S1 := hpv1 ▸ mem_pathVars_iff.mpr ⟨e, hm1, rfl⟩
              have heT3 : e.var ∈ (Finset.univ \ S3 : Finset (Fin n)) :=
                hS12_eq ▸ Finset.mem_union_left S2 heS1
              refine ⟨heT3, ?_⟩
              simpa using (hpa1 e hm1).2
            · have heS2 : e.var ∈ S2 := hpv2 ▸ mem_pathVars_iff.mpr ⟨e, hm2, rfl⟩
              have heT3 : e.var ∈ (Finset.univ \ S3 : Finset (Fin n)) :=
                hS12_eq ▸ Finset.mem_union_right S1 heS2
              refine ⟨heT3, ?_⟩
              simpa using (hpa2 e hm2).2
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨((v1, v2), (S1, S2)), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1, hc2, h12⟩⟩, ?_⟩
          have hcond : (SegmentAcceptsZMod3 P P.start v1 S1).card < 3 ^ cempD n ∧
              (SegmentAcceptsZMod3 P v1 v2 S2).card < 3 ^ cempD n ∧
              (SegmentAcceptsZMod3 P v2 P.accept (Finset.univ \ (S1 ∪ S2))).card < 3 ^ cempD n :=
            ⟨not_le.mp hbig1, not_le.mp hbig2, hS3_eq ▸ not_le.mp hbig3⟩
          dsimp only [fib4]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Finset.mem_filter]
          refine ⟨hx, hx1, hx2, ?_⟩
          rw [← hS3_eq]
          exact hx3
  -- Bounding C1, C2, C3, C4
  have hC1_le : C1.card ≤ P.numVertices ^ 2 * Nat.choose n (cempM1 n) *
      3 ^ (cempM1 n + cempCP n) := by
    have hfib1 : ∀ p ∈ Idx1, (fib1 p).card ≤ 3 ^ (cempM1 n + cempCP n) := by
      rintro ⟨v1, S1⟩ hp
      have hc1 : S1.card = cempM1 n :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      dsimp only [fib1]
      by_cases hb : 3 ^ cempD n ≤ (SegmentAcceptsZMod3 P P.start v1 S1).card
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        have hB : (SegmentAcceptsZMod3 P v1 P.accept (Finset.univ \ S1)).card < 3 ^ cempCP n :=
          nonBadQuad_fiber_lt hq7 S1 (Or.inl hc1) _ _
            (fun a ha b hb_mem j => glue_two_seg_accepts hacc v1 S1 ha hb_mem j) hb
        have hA : (SegmentAcceptsZMod3 P P.start v1 S1).card ≤ 3 ^ cempM1 n := by
          calc (SegmentAcceptsZMod3 P P.start v1 S1).card
              ≤ (Finset.univ : Finset (S1 → ZMod 3)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = 3 ^ S1.card := card_zmod3_fun S1
            _ = 3 ^ cempM1 n := by rw [hc1]
        have hinj : (AcceptInputs.filter fun x =>
              (fun i : S1 => toZMod3 (x i.1)) ∈ SegmentAcceptsZMod3 P P.start v1 S1 ∧
              (fun j : (Finset.univ \ S1 : Finset (Fin n)) => toZMod3 (x j.1)) ∈
                SegmentAcceptsZMod3 P v1 P.accept (Finset.univ \ S1)).card ≤
            ((SegmentAcceptsZMod3 P P.start v1 S1).product
              (SegmentAcceptsZMod3 P v1 P.accept (Finset.univ \ S1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun x => ((fun i : S1 => toZMod3 (x i.1)),
              (fun j : (Finset.univ \ S1 : Finset (Fin n)) => toZMod3 (x j.1))))
            (fun x hx => by
              have hfx := (Finset.mem_filter.mp hx).2
              exact Finset.mem_product.mpr hfx)
            (fun x _ y _ hxy => finset_restrict_pair_inj S1 hxy)
        simp only [Finset.product_eq_sprod, Finset.card_product] at hinj
        calc _ ≤ (SegmentAcceptsZMod3 P P.start v1 S1).card *
                (SegmentAcceptsZMod3 P v1 P.accept (Finset.univ \ S1)).card := hinj
          _ ≤ 3 ^ cempM1 n * 3 ^ cempCP n := Nat.mul_le_mul hA (le_of_lt hB)
          _ = 3 ^ (cempM1 n + cempCP n) := (Nat.pow_add 3 _ _).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]; simp
    have hidx1 : Idx1.card = P.numVertices * Nat.choose n (cempM1 n) := by
      simp [Idx1, Finset.card_product, Finset.card_powersetCard]
    calc C1.card ≤ ∑ p ∈ Idx1, (fib1 p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Idx1, 3 ^ (cempM1 n + cempCP n) := Finset.sum_le_sum hfib1
      _ = Idx1.card * 3 ^ (cempM1 n + cempCP n) := by simp
      _ = P.numVertices * Nat.choose n (cempM1 n) * 3 ^ (cempM1 n + cempCP n) := by rw [hidx1]
      _ ≤ P.numVertices ^ 2 * Nat.choose n (cempM1 n) * 3 ^ (cempM1 n + cempCP n) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
          nlinarith [hV_pos]
  have hC2_le : C2.card ≤ P.numVertices ^ 2 * Nat.choose n (cempM2 n) *
      3 ^ (cempM2 n + cempCP n) := by
    have hfib2 : ∀ p ∈ Idx2, (fib2 p).card ≤ 3 ^ (cempM2 n + cempCP n) := by
      rintro ⟨⟨v1, v2⟩, S2⟩ hp
      have hc2 : S2.card = cempM2 n :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      dsimp only [fib2]
      by_cases hb : 3 ^ cempD n ≤ (SegmentAcceptsZMod3 P v1 v2 S2).card
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        have hB : (MiddleCompFiber P v1 v2 S2).card < 3 ^ cempCP n :=
          nonBadQuad_fiber_lt hq7 S2 (Or.inr (Or.inl hc2)) _ _
            (fun a ha b hb_mem j => glue_middle_fiber_accepts hacc v1 v2 S2 ha hb_mem j) hb
        have hA : (SegmentAcceptsZMod3 P v1 v2 S2).card ≤ 3 ^ cempM2 n := by
          calc (SegmentAcceptsZMod3 P v1 v2 S2).card
              ≤ (Finset.univ : Finset (S2 → ZMod 3)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = 3 ^ S2.card := card_zmod3_fun S2
            _ = 3 ^ cempM2 n := by rw [hc2]
        have hinj : (AcceptInputs.filter fun x =>
              (fun i : S2 => toZMod3 (x i.1)) ∈ SegmentAcceptsZMod3 P v1 v2 S2 ∧
              (fun j : (Finset.univ \ S2 : Finset (Fin n)) => toZMod3 (x j.1)) ∈
                MiddleCompFiber P v1 v2 S2).card ≤
            ((SegmentAcceptsZMod3 P v1 v2 S2).product (MiddleCompFiber P v1 v2 S2)).card := by
          refine Finset.card_le_card_of_injOn
            (fun x => ((fun i : S2 => toZMod3 (x i.1)),
              (fun j : (Finset.univ \ S2 : Finset (Fin n)) => toZMod3 (x j.1))))
            (fun x hx => by
              have hfx := (Finset.mem_filter.mp hx).2
              exact Finset.mem_product.mpr hfx)
            (fun x _ y _ hxy => finset_restrict_pair_inj S2 hxy)
        simp only [Finset.product_eq_sprod, Finset.card_product] at hinj
        calc _ ≤ (SegmentAcceptsZMod3 P v1 v2 S2).card * (MiddleCompFiber P v1 v2 S2).card := hinj
          _ ≤ 3 ^ cempM2 n * 3 ^ cempCP n := Nat.mul_le_mul hA (le_of_lt hB)
          _ = 3 ^ (cempM2 n + cempCP n) := (Nat.pow_add 3 _ _).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]; simp
    have hidx2 : Idx2.card = P.numVertices ^ 2 * Nat.choose n (cempM2 n) := by
      simp [Idx2, Finset.card_product, Finset.card_powersetCard, pow_two]
    calc C2.card ≤ ∑ p ∈ Idx2, (fib2 p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Idx2, 3 ^ (cempM2 n + cempCP n) := Finset.sum_le_sum hfib2
      _ = Idx2.card * 3 ^ (cempM2 n + cempCP n) := by simp
      _ = P.numVertices ^ 2 * Nat.choose n (cempM2 n) * 3 ^ (cempM2 n + cempCP n) := by rw [hidx2]
  have hC3_le : C3.card ≤ P.numVertices ^ 2 * Nat.choose n (cempM3 n) *
      3 ^ (cempM3 n + cempCP n) := by
    have hfib3 : ∀ p ∈ Idx3, (fib3 p).card ≤ 3 ^ (cempM3 n + cempCP n) := by
      rintro ⟨v2, S3⟩ hp
      have hc3 : S3.card = cempM3 n :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      dsimp only [fib3]
      by_cases hb : 3 ^ cempD n ≤ (SegmentAcceptsZMod3 P v2 P.accept S3).card
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        have hglue3 : ∀ a ∈ SegmentAcceptsZMod3 P v2 P.accept S3,
            ∀ b ∈ SegmentAcceptsZMod3 P P.start v2 (Finset.univ \ S3), ∀ j,
              quadEval (cempHardMatrix n) j (glueZMod3 S3 (Finset.univ \ S3) a b 0) =
                cempHardTarget n j := by
          intro a ha b hb_mem j
          have hswap : glueZMod3 S3 (Finset.univ \ S3) a b 0 =
              glueZMod3 (Finset.univ \ S3) S3 b a 0 := by
            funext i
            by_cases hi : i ∈ S3
            · have hin : i ∉ (Finset.univ \ S3 : Finset (Fin n)) := fun h =>
                (Finset.mem_sdiff.mp h).2 hi
              simp [glueZMod3, hi, hin]
            · have hiT : i ∈ (Finset.univ \ S3 : Finset (Fin n)) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
              simp [glueZMod3, hi, hiT]
          have hS3_self : S3 = Finset.univ \ (Finset.univ \ S3) :=
            (Finset.sdiff_sdiff_eq_self (Finset.subset_univ S3)).symm
          let a' : (Finset.univ \ (Finset.univ \ S3) : Finset (Fin n)) → ZMod 3 :=
            fun i => a ⟨i.1, Classical.byContradiction fun hnot =>
              (Finset.mem_sdiff.mp i.2).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)⟩
          have ha' : a' ∈ SegmentAcceptsZMod3 P v2 P.accept (Finset.univ \ (Finset.univ \ S3)) := by
            unfold SegmentAcceptsZMod3 at ha ⊢
            rw [Finset.mem_filter] at ha ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases ha.2 with ⟨p, hw, hro, hpv, hpa⟩
            refine ⟨p, hw, hro, by rw [hpv, ← hS3_self], fun e he => ?_⟩
            have hpe := hpa e he
            exact ⟨by rw [← hS3_self]; exact hpe.1, by simpa [a'] using hpe.2⟩
          have hgoal := glue_two_seg_accepts hacc v2 (Finset.univ \ S3) hb_mem ha' j
          have hge_eq : glueZMod3 (Finset.univ \ S3) (Finset.univ \ (Finset.univ \ S3)) b a' 0 =
              glueZMod3 S3 (Finset.univ \ S3) a b 0 := by
            funext i
            by_cases hi : i ∈ S3
            · have hin : i ∉ (Finset.univ \ S3 : Finset (Fin n)) := fun h =>
                (Finset.mem_sdiff.mp h).2 hi
              have hiTT : i ∈ (Finset.univ \ (Finset.univ \ S3) : Finset (Fin n)) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hin⟩
              simp [glueZMod3, hi, hin, a']
            · have hiT : i ∈ (Finset.univ \ S3 : Finset (Fin n)) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
              simp [glueZMod3, hi, hiT]
          exact hge_eq ▸ hgoal
        have hB : (SegmentAcceptsZMod3 P P.start v2 (Finset.univ \ S3)).card < 3 ^ cempCP n :=
          nonBadQuad_fiber_lt hq7 S3 (Or.inr (Or.inr hc3)) _ _ hglue3 hb
        have hA : (SegmentAcceptsZMod3 P v2 P.accept S3).card ≤ 3 ^ cempM3 n := by
          calc (SegmentAcceptsZMod3 P v2 P.accept S3).card
              ≤ (Finset.univ : Finset (S3 → ZMod 3)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = 3 ^ S3.card := card_zmod3_fun S3
            _ = 3 ^ cempM3 n := by rw [hc3]
        have hinj : (AcceptInputs.filter fun x =>
              (fun i : S3 => toZMod3 (x i.1)) ∈ SegmentAcceptsZMod3 P v2 P.accept S3 ∧
              (fun j : (Finset.univ \ S3 : Finset (Fin n)) => toZMod3 (x j.1)) ∈
                SegmentAcceptsZMod3 P P.start v2 (Finset.univ \ S3)).card ≤
            ((SegmentAcceptsZMod3 P v2 P.accept S3).product
              (SegmentAcceptsZMod3 P P.start v2 (Finset.univ \ S3))).card := by
          refine Finset.card_le_card_of_injOn
            (fun x => ((fun i : S3 => toZMod3 (x i.1)),
              (fun j : (Finset.univ \ S3 : Finset (Fin n)) => toZMod3 (x j.1))))
            (fun x hx => by
              have hfx := (Finset.mem_filter.mp hx).2
              exact Finset.mem_product.mpr hfx)
            (fun x _ y _ hxy => finset_restrict_pair_inj S3 hxy)
        simp only [Finset.product_eq_sprod, Finset.card_product] at hinj
        calc _ ≤ (SegmentAcceptsZMod3 P v2 P.accept S3).card *
                (SegmentAcceptsZMod3 P P.start v2 (Finset.univ \ S3)).card := hinj
          _ ≤ 3 ^ cempM3 n * 3 ^ cempCP n := Nat.mul_le_mul hA (le_of_lt hB)
          _ = 3 ^ (cempM3 n + cempCP n) := (Nat.pow_add 3 _ _).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]; simp
    have hidx3 : Idx3.card = P.numVertices * Nat.choose n (cempM3 n) := by
      simp [Idx3, Finset.card_product, Finset.card_powersetCard]
    calc C3.card ≤ ∑ p ∈ Idx3, (fib3 p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Idx3, 3 ^ (cempM3 n + cempCP n) := Finset.sum_le_sum hfib3
      _ = Idx3.card * 3 ^ (cempM3 n + cempCP n) := by simp
      _ = P.numVertices * Nat.choose n (cempM3 n) * 3 ^ (cempM3 n + cempCP n) := by rw [hidx3]
      _ ≤ P.numVertices ^ 2 * Nat.choose n (cempM3 n) * 3 ^ (cempM3 n + cempCP n) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
          nlinarith [hV_pos]
  have hC4_le : C4.card ≤ P.numVertices ^ 2 * Nat.choose n (cempM1 n) *
      Nat.choose (n - cempM1 n) (cempM2 n) * 3 ^ (3 * cempD n) := by
    have hfib4 : ∀ p ∈ Idx4, (fib4 p).card ≤ 3 ^ (3 * cempD n) := by
      rintro ⟨⟨v1, v2⟩, ⟨S1, S2⟩⟩ _
      dsimp only [fib4]
      by_cases hc : (SegmentAcceptsZMod3 P P.start v1 S1).card < 3 ^ cempD n ∧
          (SegmentAcceptsZMod3 P v1 v2 S2).card < 3 ^ cempD n ∧
          (SegmentAcceptsZMod3 P v2 P.accept (Finset.univ \ (S1 ∪ S2))).card < 3 ^ cempD n
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        let S3 := Finset.univ \ (S1 ∪ S2)
        have huniv : S1 ∪ S2 ∪ S3 = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        have hinj : (AcceptInputs.filter fun x =>
              (fun i : S1 => toZMod3 (x i.1)) ∈ SegmentAcceptsZMod3 P P.start v1 S1 ∧
              (fun j : S2 => toZMod3 (x j.1)) ∈ SegmentAcceptsZMod3 P v1 v2 S2 ∧
              (fun k : S3 => toZMod3 (x k.1)) ∈ SegmentAcceptsZMod3 P v2 P.accept S3).card ≤
            ((SegmentAcceptsZMod3 P P.start v1 S1).product
              ((SegmentAcceptsZMod3 P v1 v2 S2).product
                (SegmentAcceptsZMod3 P v2 P.accept S3))).card := by
          refine Finset.card_le_card_of_injOn
            (fun x => ((fun i : S1 => toZMod3 (x i.1)),
              (fun j : S2 => toZMod3 (x j.1)),
              (fun k : S3 => toZMod3 (x k.1))))
            (fun x hx => by
              have hfx := (Finset.mem_filter.mp hx).2
              exact Finset.mem_product.mpr ⟨hfx.1, Finset.mem_product.mpr ⟨hfx.2.1, hfx.2.2⟩⟩)
            (fun x _ y _ hxy => finset_restrict_triple_inj huniv hxy)
        simp only [Finset.product_eq_sprod, Finset.card_product] at hinj
        have hm := Nat.mul_le_mul (le_of_lt hc.1)
          (Nat.mul_le_mul (le_of_lt hc.2.1) (le_of_lt hc.2.2))
        have hpow : 3 ^ cempD n * (3 ^ cempD n * 3 ^ cempD n) = 3 ^ (3 * cempD n) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
        exact le_trans hinj (hpow ▸ hm)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; simp
    have hidx4 : Idx4.card ≤ P.numVertices ^ 2 * Nat.choose n (cempM1 n) *
        Nat.choose (n - cempM1 n) (cempM2 n) := by
      have hpairs := ordered_disjoint_pairs_card_le n (cempM1 n) (cempM2 n)
      calc Idx4.card = P.numVertices ^ 2 * DisjPairs.card := by
            simp [Idx4, Finset.card_product, pow_two]
        _ ≤ P.numVertices ^ 2 * (Nat.choose n (cempM1 n) * Nat.choose (n - cempM1 n) (cempM2 n)) :=
            Nat.mul_le_mul_left _ hpairs
        _ = P.numVertices ^ 2 * Nat.choose n (cempM1 n) *
              Nat.choose (n - cempM1 n) (cempM2 n) := by ring
    calc C4.card ≤ ∑ p ∈ Idx4, (fib4 p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Idx4, 3 ^ (3 * cempD n) := Finset.sum_le_sum hfib4
      _ = Idx4.card * 3 ^ (3 * cempD n) := by simp
      _ ≤ P.numVertices ^ 2 * Nat.choose n (cempM1 n) *
            Nat.choose (n - cempM1 n) (cempM2 n) * 3 ^ (3 * cempD n) :=
          Nat.mul_le_mul_right _ hidx4
  have hV_sq_le : P.numVertices ^ 2 ≤ (2 ^ (n / 2000)) ^ 2 := Nat.pow_le_pow_left hV_le 2
  obtain ⟨hbnd1, hbnd2, hbnd3, hbnd4⟩ := cemp_four_case_nat_bounds hq
  have h1_lt : 4 * 3 ^ cempNumForms * C1.card < 3 ^ n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hC1_le
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hV_sq_le)))) hbnd1
  have h2_lt : 4 * 3 ^ cempNumForms * C2.card < 3 ^ n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hC2_le
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hV_sq_le)))) hbnd2
  have h3_lt : 4 * 3 ^ cempNumForms * C3.card < 3 ^ n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hC3_le
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hV_sq_le)))) hbnd3
  have h4_lt : 4 * 3 ^ cempNumForms * C4.card < 3 ^ n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hC4_le
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hV_sq_le))))) hbnd4
  have hsum_acc : AcceptInputs.card ≤ C1.card + C2.card + C3.card + C4.card := by
    calc AcceptInputs.card ≤ (C1 ∪ C2 ∪ C3 ∪ C4).card := Finset.card_le_card hcover
      _ ≤ (C1 ∪ C2 ∪ C3).card + C4.card := Finset.card_union_le _ _
      _ ≤ (C1 ∪ C2).card + C3.card + C4.card := by
          have := Finset.card_union_le (C1 ∪ C2) C3; omega
      _ ≤ C1.card + C2.card + C3.card + C4.card := by
          have := Finset.card_union_le C1 C2; omega
  have htot_lt : 4 * 3 ^ cempNumForms * AcceptInputs.card < 4 * 3 ^ n := by
    calc 4 * 3 ^ cempNumForms * AcceptInputs.card
        ≤ 4 * 3 ^ cempNumForms * (C1.card + C2.card + C3.card + C4.card) :=
          Nat.mul_le_mul_left _ hsum_acc
      _ = 4 * 3 ^ cempNumForms * C1.card + 4 * 3 ^ cempNumForms * C2.card +
          4 * 3 ^ cempNumForms * C3.card + 4 * 3 ^ cempNumForms * C4.card := by ring
      _ < 3 ^ n + 3 ^ n + 3 ^ n + 3 ^ n := by omega
      _ = 4 * 3 ^ n := by ring
  have hfib_ge := hspec.2.1
  have hbad : 4 * 3 ^ n ≤ 4 * 3 ^ cempNumForms * AcceptInputs.card := by
    calc 4 * 3 ^ n ≤ 4 * (3 ^ cempNumForms * AcceptInputs.card) := by
          exact Nat.mul_le_mul_left 4 hfib_ge
      _ = 4 * 3 ^ cempNumForms * AcceptInputs.card := by ring
  omega

/-- **CEMP '16 Unconditional `2^{\Omega(n)}` Ternary Semantic `1-NBP` Lower Bound:**
For every `n : Nat` (unconditionally, with zero external assumptions) and every ternary semantic
read-once nondeterministic branching program `P : SemanticNBP n 3` (`IsSemanticReadOnceAccept P`)
computing `hardTernaryFn n`, `2 ^ (n / 1020000) ≤ P.numVertices`. -/
theorem cemp16_ternary_semantic_1nbp_lb (n : Nat) {P : SemanticNBP n 3}
    (hacc : Accepts P (hardTernaryFn n)) (hsem : IsSemanticReadOnceAccept P) :
    2 ^ (n / 1020000) ≤ P.numVertices := by
  by_cases hn : 1020000 ≤ n
  · have hbig := cemp16_ternary_semantic_1nbp_lb_large hn hacc hsem
    have hexp : n / 1020000 ≤ n / 2000 := Nat.div_le_div_left (by omega) (by omega)
    exact le_trans (Nat.pow_le_pow_right (by omega) hexp) hbig
  · have hzero : n / 1020000 = 0 := Nat.div_eq_of_lt (not_le.mp hn)
    rw [hzero, Nat.pow_zero]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) P.start.isLt

end PNP.CEMPTernarySemantic1NBPLowerBound

