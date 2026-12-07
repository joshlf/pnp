/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ReichardtTwoReflectionsUpperBound

/-!
# The Formula Compiler, Learning Graphs, and Element Distinctness

This module builds dual adversary solutions, and hence span programs and quantum query
algorithms, from two combinatorial sources: Boolean formulas and learning graphs.

* B. W. Reichardt and R. Špalek, *Span-program-based quantum algorithm for evaluating
  formulas*, STOC 2008 (`doi:10.1145/1374376.1374394`), *Theory Comput.* 8 (2012)
  (`doi:10.4086/toc.2012.v008a013`, `arXiv:0710.2630`); B. W. Reichardt, *Span-program-based
  quantum algorithm for evaluating unbalanced formulas*, TQC 2011 (`arXiv:0907.1622`,
  `doi:10.1007/978-3-642-54429-3_6`).
* A. Belovs, *Span programs for functions with constant-sized 1-certificates*, STOC 2012
  (`doi:10.1145/2213977.2213985`, `arXiv:1105.4024`); A. Belovs, *Learning-graph-based quantum
  algorithm for k-distinctness*, FOCS 2012 (`doi:10.1109/focs.2012.18`, `arXiv:1205.1534`).

## The formula compiler

`Formula.exists_dual`: for every formula `φ` with `L(φ)` leaves and every `t > 0` there is a dual
adversary solution with objective `≤ t` on `1`-inputs and `≤ L(φ)/t` on `0`-inputs. Literals use
`√t` and `1/√t`; a conjunction splits `t` between its children in proportion to their leaf
sizes and takes the direct sum of their solutions on `1`-inputs; a disjunction keeps `t` and takes
the direct sum on `0`-inputs. With `t = √L` this gives witness size `√L(φ)`
(`Formula.exists_dual_sqrt`), the query bound `Q(φ) = O(√L(φ))` (`Formula.query_bound`, through
`PNP.ReichardtTwoReflectionsUpperBound`), and the quadratic formula-size lower bound
`L(f) ≥ ADV^±(f)²` (`formula_leaves_ge_adv_sq`). The method is capped at `n²`
(`adv_sq_le_card_sq`, from `ADV^± ≤ n`); for `OR_n` it certifies the optimal `n`
(`orFn_formula_leaves`).

## Learning graphs

A learning graph assigns nonnegative weights `w(S, j)` to the edges `S → S ∪ {j}` of the subset
lattice of the variables, and to each `1`-input `x` a unit flow from `∅` that is absorbed only at
sets containing a `1`-certificate for `x` (`LGFlow`). Its complexity is governed by the flow
costs `∑ p²/w` and the total weight `∑ w`. The key fact is the **cut identity**
(`LGFlow.cut`): for a `0`-input `y`, the flow crossing edges along which `x` and `y` first
disagree is exactly `1`. Belovs's compilation (`LearningGraph.toDual`) turns this into a dual
adversary solution, giving `ADV^± ≤ LG` over every alphabet (`LearningGraph.adv_le`) and
`Q = O(LG)` for Boolean inputs (`LearningGraph.query_bound`). The learning graph `orLG`
certifies `ADV^±(OR_n) ≤ √n`.

## Element distinctness

`edFn n α` is symbol-query element distinctness: inputs are strings in `α^n` and the value is
`true` when two positions carry the same symbol. Belovs's three-stage learning graph `edLG` loads
`r` positions avoiding the collision with uniform flow, then the two colliding positions. Flow
conservation (`ed_conserve`) uses the identities `k · C(m, k-1)(m-k+1)⁻¹ = C(m, k)⁻¹`; the cost
bound (`edFlow_cost`) uses `C(n, k)(n-k)(n-k-1) = n(n-1) C(n-2, k)`; the total weight is exactly
`3r` (`edW_weight`). Consequently every adversary certificate for `ED_n` has ratio `≤ 7r`
whenever `n² ≤ r³` and `2r + 4 ≤ n` (`ed_adv_le`), in particular `≤ 7 ⌈n^{2/3}⌉` for `n ≥ 64`
(`ed_adv_le_ceil_two_thirds`).

## Scope

The element-distinctness bound is a bound on the adversary quantity over the symbol alphabet
`α`. The compilation of learning graphs into query algorithms is formalized only for Boolean
inputs, so the `O(n^{2/3})` quantum algorithm for symbol-query element distinctness is not
derived here. This symbol-query problem must not be confused with the Boolean encoding of element
distinctness, whose classical span-program size lower bounds are a different matter not treated
here. All statements are relativizing query-complexity statements.
-/

set_option linter.unusedSectionVars false

namespace PNP.BelovsLearningGraphsAndFormulaUB

open Finset
open PNP.QuantumSpanProgramDualityCore
open PNP.ReichardtTwoReflectionsUpperBound

/-! ## Section 1: Rescaling dual adversary solutions -/

section Scaling

variable {V α K : Type*} [Fintype V] [DecidableEq α] [Fintype K]

/-- Rescale a real dual solution: `1`-input vectors are multiplied by `c` and `0`-input vectors
divided by `c`. -/
noncomputable def scaleDual (f : (V → α) → Bool) (u : (V → α) → V → K → ℝ) (c : ℝ) :
    (V → α) → V → K → ℝ :=
  fun x i k => if f x = true then c * u x i k else c⁻¹ * u x i k

/-- **Rescaling trades the two objectives**: `(A, B) ↦ (c² A, B / c²)`. -/
theorem dualWithin_scale {f : (V → α) → Bool} {u : (V → α) → V → K → ℝ} {A B : ℝ}
    (h : DualWithin f u A B) {c : ℝ} (hc : c ≠ 0) :
    DualWithin f (scaleDual f u c) (c ^ 2 * A) (B / c ^ 2) := by
  refine ⟨fun x y hx hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← h.1 x y hx hy]
    unfold dualPairing
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [scaleDual, hx, hy, Bool.false_eq_true, ↓reduceIte]
    field_simp
  · have : dualNorm (scaleDual f u c) x = c ^ 2 * dualNorm u x := by
      simp only [dualNorm, scaleDual, hx, ↓reduceIte, Finset.mul_sum, norm_mul, mul_pow,
        Real.norm_eq_abs, sq_abs]
    rw [this]; exact mul_le_mul_of_nonneg_left (h.2.1 x hx) (sq_nonneg c)
  · have : dualNorm (scaleDual f u c) x = dualNorm u x / c ^ 2 := by
      simp only [dualNorm, scaleDual, hx, Bool.false_eq_true, ↓reduceIte, Finset.sum_div,
        norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [div_eq_inv_mul]
    rw [this]; exact div_le_div_of_nonneg_right (h.2.2 x hx) (sq_nonneg c)

/-- **Balancing dual solutions**: objectives `(A, B)` with `A, B > 0` rescale to `√(A B)` on
both sides. -/
theorem dualWithin_balance {f : (V → α) → Bool} {u : (V → α) → V → K → ℝ} {A B : ℝ}
    (h : DualWithin f u A B) (hA : 0 < A) (hB : 0 < B) :
    ∃ c : ℝ, c ≠ 0 ∧ DualWithin f (scaleDual f u c) (Real.sqrt (A * B)) (Real.sqrt (A * B)) := by
  set t := Real.sqrt (B / A) with ht
  have htpos : 0 < t := Real.sqrt_pos.2 (div_pos hB hA)
  have hc : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 htpos).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
  refine ⟨Real.sqrt t, hc, (dualWithin_scale h hc).mono (le_of_eq ?_) (le_of_eq ?_)⟩
  · rw [hsq, ht, show A * B = B / A * A ^ 2 by field_simp,
      Real.sqrt_mul (div_pos hB hA).le, Real.sqrt_sq hA.le]
  · rw [hsq, ht, div_eq_iff (Real.sqrt_pos.2 (div_pos hB hA)).ne', ← Real.sqrt_mul
      (mul_pos hA hB).le, show A * B * (B / A) = B ^ 2 by field_simp, Real.sqrt_sq hB.le]

end Scaling

/-! ## Section 2: Direct sums of dual solutions with selectors -/

section DirectSum

variable {V α K₁ K₂ : Type*} [Fintype V] [DecidableEq α] [Fintype K₁] [Fintype K₂]

/-- The direct sum of two dual solutions, switched on by selectors `a` and `b`. -/
def dualSum (u₁ : (V → α) → V → K₁ → ℝ) (u₂ : (V → α) → V → K₂ → ℝ) (a b : (V → α) → Bool) :
    (V → α) → V → K₁ ⊕ K₂ → ℝ :=
  fun x i => Sum.elim (fun k => if a x = true then u₁ x i k else 0)
    (fun k => if b x = true then u₂ x i k else 0)

/-- The pairing of a direct sum is the sum of the selected pairings. -/
theorem dualPairing_dualSum (u₁ : (V → α) → V → K₁ → ℝ) (u₂ : (V → α) → V → K₂ → ℝ)
    (a b : (V → α) → Bool) (x y : V → α) :
    dualPairing (dualSum u₁ u₂ a b) x y =
      (if a x = true ∧ a y = true then dualPairing u₁ x y else 0) +
        (if b x = true ∧ b y = true then dualPairing u₂ x y else 0) := by
  unfold dualPairing dualSum
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  congr 1
  · by_cases ha : a x = true <;> by_cases hb : a y = true <;> simp [ha, hb]
  · by_cases ha : b x = true <;> by_cases hb : b y = true <;> simp [ha, hb]

/-- The objective of a direct sum is the sum of the selected objectives. -/
theorem dualNorm_dualSum (u₁ : (V → α) → V → K₁ → ℝ) (u₂ : (V → α) → V → K₂ → ℝ)
    (a b : (V → α) → Bool) (x : V → α) :
    dualNorm (dualSum u₁ u₂ a b) x =
      (if a x = true then dualNorm u₁ x else 0) + (if b x = true then dualNorm u₂ x else 0) := by
  unfold dualNorm dualSum
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  congr 1
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

end DirectSum

/-! ## Section 3: The Reichardt–Špalek formula compiler -/

section Formulas

/-- Boolean formulas over the variables `V`, with literals at the leaves. -/
inductive Formula (V : Type) : Type
  -- The literal `x_v = b`.
  | lit : V → Bool → Formula V
  -- Conjunction.
  | and : Formula V → Formula V → Formula V
  -- Disjunction.
  | or : Formula V → Formula V → Formula V

namespace Formula

variable {V : Type}

/-- The value of a formula on an input. -/
def eval : Formula V → (V → Bool) → Bool
  | lit v b, x => decide (x v = b)
  | and φ ψ, x => φ.eval x && ψ.eval x
  | or φ ψ, x => φ.eval x || ψ.eval x

/-- The leaf size `L(φ)`. -/
def leaves : Formula V → ℕ
  | lit _ _ => 1
  | and φ ψ => φ.leaves + ψ.leaves
  | or φ ψ => φ.leaves + ψ.leaves

/-- Every formula has at least one leaf. -/
theorem leaves_pos : ∀ φ : Formula V, 0 < φ.leaves
  | lit _ _ => Nat.one_pos
  | and φ _ => Nat.add_pos_left φ.leaves_pos _
  | or φ _ => Nat.add_pos_left φ.leaves_pos _

end Formula

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The dual solution for a literal: `√t` on `1`-inputs and `1/√t` on `0`-inputs, supported on
the literal's variable. -/
noncomputable def litDual (v : V) (b : Bool) (t : ℝ) : (V → Bool) → V → Unit → ℝ :=
  fun x i _ => if i = v then (if x v = b then Real.sqrt t else (Real.sqrt t)⁻¹) else 0

/-- A literal has a dual solution with objectives `(t, 1/t)`. -/
theorem litDual_within (v : V) (b : Bool) {t : ℝ} (ht : 0 < t) :
    DualWithin (Formula.lit v b).eval (litDual v b t) t (1 / t) := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hnorm : ∀ x, dualNorm (litDual v b t) x =
      (if x v = b then Real.sqrt t else (Real.sqrt t)⁻¹) ^ 2 := by
    intro x
    unfold dualNorm litDual
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  refine ⟨fun x y hx hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Formula.eval, decide_eq_true_eq, decide_eq_false_iff_not] at hx hy
    unfold dualPairing litDual
    rw [Finset.sum_eq_single v]
    · simp [hx, hy, hs]
    · intro i _ hi; simp [hi]
    · intro hv; exfalso; apply hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hx]; exact fun h => hy h.symm
  · simp only [Formula.eval, decide_eq_true_eq] at hx
    rw [hnorm]; simp only [hx, ↓reduceIte]; rw [Real.sq_sqrt ht.le]
  · simp only [Formula.eval, decide_eq_false_iff_not] at hx
    rw [hnorm]; simp only [hx, ↓reduceIte]; rw [inv_pow, Real.sq_sqrt ht.le, one_div]

/-- **The Reichardt–Špalek formula compiler.** Every formula `φ` has, for every `t > 0`, a dual
adversary solution with objective `≤ t` on `1`-inputs and `≤ L(φ) / t` on `0`-inputs.
Conjunctions split `t` in proportion to the leaf sizes of their children and add the
`1`-input objectives; disjunctions keep `t` and add the `0`-input objectives. -/
theorem Formula.exists_dual (φ : Formula V) : ∀ t : ℝ, 0 < t →
    ∃ (K : Type) (_ : Fintype K) (u : (V → Bool) → V → K → ℝ),
      DualWithin φ.eval u t (φ.leaves / t) := by
  induction φ with
  | lit v b =>
    intro t ht
    exact ⟨Unit, inferInstance, litDual v b t, by simpa [Formula.leaves, one_div] using litDual_within v b ht⟩
  | and φ ψ ihφ ihψ =>
    intro t ht
    have hL1 : (0 : ℝ) < φ.leaves := by exact_mod_cast φ.leaves_pos
    have hL2 : (0 : ℝ) < ψ.leaves := by exact_mod_cast ψ.leaves_pos
    set L : ℝ := φ.leaves + ψ.leaves with hL
    have hLpos : 0 < L := by positivity
    obtain ⟨K₁, _, u₁, h₁⟩ := ihφ (t * φ.leaves / L) (by positivity)
    obtain ⟨K₂, _, u₂, h₂⟩ := ihψ (t * ψ.leaves / L) (by positivity)
    have e₁ : (φ.leaves : ℝ) / (t * φ.leaves / L) = L / t := by field_simp
    have e₂ : (ψ.leaves : ℝ) / (t * ψ.leaves / L) = L / t := by field_simp
    rw [e₁] at h₁
    rw [e₂] at h₂
    refine ⟨K₁ ⊕ K₂, inferInstance,
      dualSum u₁ u₂ (fun x => !φ.eval x || ψ.eval x) (fun x => φ.eval x), ?_, ?_, ?_⟩
    · intro x y hx hy
      simp only [Formula.eval, Bool.and_eq_true] at hx
      rw [dualPairing_dualSum]
      cases hφy : φ.eval y
      · simp [hx.1, hx.2, h₁.1 x y hx.1 hφy]
      · have hψy : ψ.eval y = false := by simpa [Formula.eval, hφy] using hy
        simp [hx.1, hx.2, hψy, h₂.1 x y hx.2 hψy]
    · intro x hx
      simp only [Formula.eval, Bool.and_eq_true] at hx
      rw [dualNorm_dualSum]
      simp only [hx.1, hx.2, Bool.not_true, Bool.false_or, ↓reduceIte]
      have := add_le_add (h₁.2.1 x hx.1) (h₂.2.1 x hx.2)
      refine this.trans (le_of_eq ?_)
      field_simp
      simp [hL]
    · intro x hx
      rw [dualNorm_dualSum]
      cases hφx : φ.eval x
      · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true,
          add_zero]
        simpa [Formula.leaves, hL] using h₁.2.2 x hφx
      · have hψx : ψ.eval x = false := by simpa [Formula.eval, hφx] using hx
        simp only [hψx, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          zero_add]
        simpa [Formula.leaves, hL] using h₂.2.2 x hψx
  | or φ ψ ihφ ihψ =>
    intro t ht
    obtain ⟨K₁, _, u₁, h₁⟩ := ihφ t ht
    obtain ⟨K₂, _, u₂, h₂⟩ := ihψ t ht
    refine ⟨K₁ ⊕ K₂, inferInstance,
      dualSum u₁ u₂ (fun x => φ.eval x || !ψ.eval x) (fun x => !φ.eval x), ?_, ?_, ?_⟩
    · intro x y hx hy
      simp only [Formula.eval, Bool.or_eq_false_iff] at hy
      rw [dualPairing_dualSum]
      cases hφx : φ.eval x
      · have hψx : ψ.eval x = true := by simpa [Formula.eval, hφx] using hx
        simp [hψx, hy.1, hy.2, h₂.1 x y hψx hy.2]
      · simp [hy.1, hy.2, h₁.1 x y hφx hy.1]
    · intro x hx
      rw [dualNorm_dualSum]
      cases hφx : φ.eval x
      · have hψx : ψ.eval x = true := by simpa [Formula.eval, hφx] using hx
        simp only [hψx, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, zero_add]
        exact h₂.2.1 x hψx
      · simp only [Bool.true_or, ↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero]
        exact h₁.2.1 x hφx
    · intro x hx
      simp only [Formula.eval, Bool.or_eq_false_iff] at hx
      rw [dualNorm_dualSum]
      simp only [hx.1, hx.2, Bool.not_false, Bool.or_true, ↓reduceIte]
      have := add_le_add (h₁.2.2 x hx.1) (h₂.2.2 x hx.2)
      refine this.trans (le_of_eq ?_)
      simp only [Formula.leaves, Nat.cast_add]
      ring

end Formulas

/-! ## Section 4: Formula consequences -/

section FormulaCorollaries

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Every formula has a dual solution, hence a span program, of witness size `√L(φ)`.** -/
theorem Formula.exists_dual_sqrt (φ : Formula V) :
    ∃ (K : Type) (_ : Fintype K) (u : (V → Bool) → V → K → ℝ),
      DualWithin φ.eval u (Real.sqrt φ.leaves) (Real.sqrt φ.leaves) := by
  have hL : (0 : ℝ) < φ.leaves := by exact_mod_cast φ.leaves_pos
  obtain ⟨K, _, u, h⟩ := φ.exists_dual (Real.sqrt φ.leaves) (Real.sqrt_pos.2 hL)
  refine ⟨K, inferInstance, u, h.mono le_rfl (le_of_eq ?_)⟩
  rw [div_eq_iff (Real.sqrt_pos.2 hL).ne', Real.mul_self_sqrt hL.le]

/-- **`Q(φ) = O(√L(φ))`** (Reichardt–Špalek, Reichardt). Every formula of leaf size `L` is
decided with error `≤ 1/4` by a two-reflections walk of length `≤ 4 √L + 8`. -/
theorem Formula.query_bound (φ : Formula V) :
    ∃ (K : Type) (_ : Fintype K) (u : (V → Bool) → V → K → ℝ) (T : ℕ),
      (T : ℝ) ≤ 4 * Real.sqrt φ.leaves + 8 ∧ ∀ x,
        (φ.eval x = true →
          3 / 4 ≤ accProb (ofDual φ.eval u) (scaleOf (Real.sqrt φ.leaves)) x T) ∧
        (φ.eval x = false →
          accProb (ofDual φ.eval u) (scaleOf (Real.sqrt φ.leaves)) x T ≤ 1 / 4) := by
  have hL : (0 : ℝ) < φ.leaves := by exact_mod_cast φ.leaves_pos
  obtain ⟨K, _, u, h⟩ := φ.exists_dual_sqrt
  obtain ⟨T, hT, hc⟩ := query_algorithm_of_dual (Real.sqrt_pos.2 hL) h
  exact ⟨K, inferInstance, u, T, hT, hc⟩

/-- **The quadratic formula-size lower bound** `L(f) ≥ ADV^±(f)²`. Every formula computing `f`
has at least `r²` leaves whenever `r ≥ 0` is certified by a negative-weight adversary
certificate. -/
theorem formula_leaves_ge_adv_sq [Nonempty V] {f : (V → Bool) → Bool} {r : ℝ}
    (hr : AdvLowerBound f r) (hr0 : 0 ≤ r) (φ : Formula V) (hφ : ∀ x, φ.eval x = f x) :
    r ^ 2 ≤ φ.leaves := by
  have hf : φ.eval = f := funext hφ
  obtain ⟨K, _, u, h⟩ := φ.exists_dual_sqrt
  rw [hf] at h
  have := hr.le_of_dual h
  calc r ^ 2 ≤ Real.sqrt φ.leaves ^ 2 := pow_le_pow_left₀ hr0 this 2
    _ = φ.leaves := Real.sq_sqrt (Nat.cast_nonneg _)

/-- **The `n²` ceiling of the adversary formula-size method.** For `n`-variable functions every
adversary certificate has ratio `≤ n`, so the bound `L(f) ≥ ADV^±(f)²` never certifies more than
`n²` leaves (far below the `n^{3 - o(1)}` formula lower bounds of Håstad for explicit
functions). -/
theorem adv_sq_le_card_sq {n : ℕ} {f : (Fin n → Bool) → Bool} {r : ℝ} (hr : AdvLowerBound f r)
    (hr0 : 0 ≤ r) : r ^ 2 ≤ (n : ℝ) ^ 2 :=
  pow_le_pow_left₀ hr0 hr.le_card 2

/-- **`OR_n` needs `n` leaves, and the adversary method certifies exactly that.** Every formula
for `OR_n` has at least `n` leaves, from the certificate `ADV^±(OR_n) ≥ √n`. -/
theorem orFn_formula_leaves {n : ℕ} (hn : 0 < n) (φ : Formula (Fin n))
    (hφ : ∀ x, φ.eval x = orFn n x) : (n : ℝ) ≤ φ.leaves := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := formula_leaves_ge_adv_sq (orFn_advLowerBound hn) (Real.sqrt_nonneg _) φ hφ
  rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at this

end FormulaCorollaries

/-! ## Section 5: Learning graphs -/

section LearningGraphs

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-- The restriction of `z` to the set `S` (`none` outside `S`). -/
def mask (S : Finset V) (z : V → α) : V → Option α := fun i => if i ∈ S then some (z i) else none

/-- Two inputs have the same restriction to `S` exactly when they agree on `S`. -/
theorem mask_eq_iff {S : Finset V} {x y : V → α} : mask S x = mask S y ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro h i hi; have := congrFun h i; simpa [mask, hi] using this
  · intro h; funext i; by_cases hi : i ∈ S <;> simp [mask, hi, h i]

/-- Agreement on `insert j S` is agreement on `S` and at `j`. -/
theorem mask_insert_eq_iff {S : Finset V} {j : V} {x y : V → α} :
    mask (insert j S) x = mask (insert j S) y ↔ mask S x = mask S y ∧ x j = y j := by
  simp only [mask_eq_iff, Finset.mem_insert, forall_eq_or_imp]; tauto

/-- A unit flow for the `1`-input `x` in a learning graph with edge weights `w`: the edge
`S → S ∪ {j}` carries flow `p S j`, one unit enters at `∅`, flow is conserved, and it leaves
only at vertices `T` that contain a `1`-certificate for `x` (every input agreeing with `x` on
`T` is a `1`-input). Flow uses only edges of positive weight. -/
structure LGFlow (f : (V → α) → Bool) (w : Finset V → V → ℝ) (x : V → α) where
  -- The flow on the edge `S → S ∪ {j}`.
  p : Finset V → V → ℝ
  -- The flow absorbed at each vertex.
  sink : Finset V → ℝ
  -- Conservation: inflow plus the unit source at `∅` equals outflow plus absorption.
  conserve : ∀ T, (∑ S, ∑ j, if insert j S = T then p S j else 0) + (if T = ∅ then 1 else 0) =
    (∑ j, p T j) + sink T
  -- Flow is absorbed only at vertices containing a `1`-certificate for `x`.
  sink_cert : ∀ T, sink T ≠ 0 → ∀ z, (∀ i ∈ T, z i = x i) → f z = true
  -- Flow uses only edges of positive weight.
  supp : ∀ S j, p S j ≠ 0 → 0 < w S j

/-- The positive complexity `∑_e p_e² / w_e` of a flow. -/
noncomputable def LGFlow.cost {f : (V → α) → Bool} {w : Finset V → V → ℝ} {x : V → α}
    (F : LGFlow f w x) : ℝ :=
  ∑ S, ∑ j, F.p S j ^ 2 / w S j

/-- The negative complexity `∑_e w_e` of a learning graph. -/
def lgWeight (w : Finset V → V → ℝ) : ℝ := ∑ S, ∑ j, w S j

/-- **The cut identity.** For a unit flow for the `1`-input `x` and any `0`-input `y`, the flow
through edges `S → S ∪ {j}` with `x, y` agreeing on `S` but differing at `j` is exactly `1`:
the agreement indicator is `1` at the source, `0` at every sink, and never increases along an
edge. -/
theorem LGFlow.cut {f : (V → α) → Bool} {w : Finset V → V → ℝ} {x : V → α}
    (F : LGFlow f w x) {y : V → α} (hy : f y = false) :
    ∑ S, ∑ j, (if mask S x = mask S y ∧ x j ≠ y j then F.p S j else 0) = 1 := by
  set φ : Finset V → ℝ := fun S => if mask S x = mask S y then 1 else 0 with hφ
  have h1 : ∀ S j, (if mask S x = mask S y ∧ x j ≠ y j then F.p S j else 0) =
      F.p S j * φ S - F.p S j * φ (insert j S) := by
    intro S j
    simp only [hφ, mask_insert_eq_iff]
    by_cases hS : mask S x = mask S y <;> by_cases hj : x j = y j <;> simp [hS, hj]
  have h2 : ∑ S, ∑ j, F.p S j * φ (insert j S) =
      ∑ T, φ T * ∑ S, ∑ j, (if insert j S = T then F.p S j else 0) := by
    have : ∀ S j, F.p S j * φ (insert j S) =
        ∑ T, φ T * (if insert j S = T then F.p S j else 0) := by
      intro S j
      rw [Finset.sum_eq_single (insert j S)]
      · simp [mul_comm]
      · intro T _ hT; simp [Ne.symm hT]
      · simp
    simp_rw [this, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun S _ => Finset.sum_comm, Finset.sum_comm]
  have h3 : ∀ T, φ T * F.sink T = 0 := by
    intro T
    by_cases hs : F.sink T = 0
    · simp [hs]
    · have : mask T x ≠ mask T y := by
        intro heq
        have := F.sink_cert T hs y fun i hi => ((mask_eq_iff.1 heq) i hi).symm
        rw [hy] at this; exact Bool.false_ne_true this
      simp [hφ, this]
  have h4 : φ ∅ = 1 := by
    have : mask (∅ : Finset V) x = mask ∅ y := mask_eq_iff.2 (by simp)
    simp [hφ, this]
  calc ∑ S, ∑ j, (if mask S x = mask S y ∧ x j ≠ y j then F.p S j else 0)
      = ∑ S, ∑ j, (F.p S j * φ S - F.p S j * φ (insert j S)) := by simp_rw [h1]
    _ = ∑ S, φ S * ∑ j, F.p S j -
          ∑ T, φ T * ∑ S, ∑ j, (if insert j S = T then F.p S j else 0) := by
        rw [← h2]
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = ∑ T, φ T * ((if T = ∅ then 1 else 0) - F.sink T) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun T _ => ?_
        have := F.conserve T
        rw [← mul_sub]
        congr 1
        linarith
    _ = 1 := by
        simp only [mul_sub, h3, sub_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, h4]

/-- A learning graph for `f`: nonnegative edge weights and a unit flow for every `1`-input. -/
structure LearningGraph (f : (V → α) → Bool) where
  -- The weight of the edge `S → S ∪ {j}`.
  w : Finset V → V → ℝ
  -- Weights are nonnegative.
  w_nonneg : ∀ S j, 0 ≤ w S j
  -- A unit flow for every `1`-input.
  flow : ∀ x, f x = true → LGFlow f w x

namespace LearningGraph

variable {f : (V → α) → Bool}

/-- The flow of a `1`-input (zero on `0`-inputs). -/
noncomputable def flowP (G : LearningGraph f) (x : V → α) : Finset V → V → ℝ :=
  if hx : f x = true then (G.flow x hx).p else 0

/-- On `1`-inputs `flowP` is the chosen flow. -/
theorem flowP_eq (G : LearningGraph f) {x : V → α} (hx : f x = true) :
    G.flowP x = (G.flow x hx).p := by
  unfold flowP; split_ifs; rfl

/-- **Belovs's compilation of a learning graph into a dual adversary solution.** The vector of
input `x` at variable `j` has one coordinate per edge `S → S ∪ {j}` and restriction `a` of an
input to `S`: on a `1`-input it is `p_x(S, j) / √w(S, j)` at `a = x|_S`, on a `0`-input it is
`√w(S, j)` at `a = x|_S`. -/
noncomputable def toDual (G : LearningGraph f) :
    (V → α) → V → (Finset V × (V → Option α)) → ℝ :=
  fun x j q => if q.2 = mask q.1 x then
    (if f x = true then G.flowP x q.1 j / Real.sqrt (G.w q.1 j) else Real.sqrt (G.w q.1 j))
  else 0

/-- Summing a product of two point masses. -/
theorem sum_ite_mul_ite {β : Type*} [Fintype β] [DecidableEq β] (m₁ m₂ : β) (c d : ℝ) :
    ∑ a, (if a = m₁ then c else 0) * (if a = m₂ then d else 0) =
      if m₁ = m₂ then c * d else 0 := by
  rw [Finset.sum_eq_single m₁]
  · by_cases h : m₁ = m₂ <;> simp [h]
  · intro a _ ha; simp [ha]
  · simp

/-- The squared norm of a point mass. -/
theorem sum_ite_sq {β : Type*} [Fintype β] [DecidableEq β] (m : β) (c : ℝ) :
    ∑ a, ‖(if a = m then c else 0)‖ ^ 2 = c ^ 2 := by
  rw [Finset.sum_eq_single m]
  · simp
  · intro a _ ha; simp [ha]
  · simp

/-- **Learning graphs give dual adversary solutions**: objective `≤ A` on `1`-inputs when every
flow has cost `≤ A`, and `≤ B` on `0`-inputs when the total weight is `≤ B`. -/
theorem dualWithin_toDual (G : LearningGraph f) {A B : ℝ}
    (hA : ∀ x (hx : f x = true), (G.flow x hx).cost ≤ A) (hB : lgWeight G.w ≤ B) :
    DualWithin f G.toDual A B := by
  refine ⟨fun x y hx hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hpw : ∀ S j, G.flowP x S j / Real.sqrt (G.w S j) * Real.sqrt (G.w S j) =
        G.flowP x S j := by
      intro S j
      rw [G.flowP_eq hx]
      by_cases hp : (G.flow x hx).p S j = 0
      · simp [hp]
      · have := (G.flow x hx).supp S j hp
        exact div_mul_cancel₀ _ (Real.sqrt_pos.2 this).ne'
    have hinner : ∀ j, ∑ q : Finset V × (V → Option α), G.toDual x j q * G.toDual y j q =
        ∑ S, if mask S x = mask S y then G.flowP x S j else 0 := by
      intro j
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [toDual, hx, hy, Bool.false_eq_true, ↓reduceIte]
      rw [sum_ite_mul_ite]
      split_ifs <;> simp [hpw]
    unfold dualPairing
    simp_rw [hinner]
    rw [Finset.sum_filter]
    calc ∑ j, (if x j ≠ y j then ∑ S, (if mask S x = mask S y then G.flowP x S j else 0) else 0)
        = ∑ j, ∑ S, (if mask S x = mask S y ∧ x j ≠ y j then (G.flow x hx).p S j else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h2 : x j = y j
          · simp [h2]
          · simp only [ne_eq, h2, not_false_eq_true, ↓reduceIte, and_true, G.flowP_eq hx]
      _ = ∑ S, ∑ j, (if mask S x = mask S y ∧ x j ≠ y j then (G.flow x hx).p S j else 0) :=
          Finset.sum_comm
      _ = 1 := (G.flow x hx).cut hy
  · refine le_trans (le_of_eq ?_) (hA x hx)
    have hq : ∀ j S, ∑ a : V → Option α, ‖G.toDual x j (S, a)‖ ^ 2 =
        (G.flow x hx).p S j ^ 2 / G.w S j := by
      intro j S
      simp only [toDual, hx, ↓reduceIte]
      rw [sum_ite_sq, div_pow, Real.sq_sqrt (G.w_nonneg S j), G.flowP_eq hx]
    unfold dualNorm LGFlow.cost
    simp_rw [Fintype.sum_prod_type, hq]
    exact Finset.sum_comm
  · refine le_trans (le_of_eq ?_) hB
    have hq : ∀ j S, ∑ a : V → Option α, ‖G.toDual x j (S, a)‖ ^ 2 = G.w S j := by
      intro j S
      simp only [toDual, hx, Bool.false_eq_true, ↓reduceIte]
      rw [sum_ite_sq, Real.sq_sqrt (G.w_nonneg S j)]
    unfold dualNorm lgWeight
    simp_rw [Fintype.sum_prod_type, hq]
    exact Finset.sum_comm

end LearningGraph

/-- **`ADV^± ≤ LG`** (Belovs). A learning graph with flow costs `≤ A` and total weight `≤ B`
bounds every negative-weight adversary certificate by its complexity `√(A B)`. This holds over
any input alphabet. -/
theorem LearningGraph.adv_le [Nonempty V] {f : (V → α) → Bool} (G : LearningGraph f) {A B : ℝ}
    (hA0 : 0 < A) (hB0 : 0 < B) (hA : ∀ x (hx : f x = true), (G.flow x hx).cost ≤ A)
    (hB : lgWeight G.w ≤ B) {r : ℝ} (hr : AdvLowerBound f r) : r ≤ Real.sqrt (A * B) := by
  obtain ⟨c, _, h⟩ := dualWithin_balance (G.dualWithin_toDual hA hB) hA0 hB0
  exact hr.le_of_dual h

end LearningGraphs

/-! ## Section 6: Learning graphs give query algorithms (Boolean inputs) -/

section LearningGraphAlgorithms

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`Q(f) = O(LG(f))`** (Belovs, Boolean inputs). A learning graph with flow costs `≤ A` and
total weight `≤ B` yields a bounded-error two-reflections algorithm with walk length
`≤ 4 √(A B) + 8`. -/
theorem LearningGraph.query_bound {f : (V → Bool) → Bool} (G : LearningGraph f) {A B : ℝ}
    (hA0 : 0 < A) (hB0 : 0 < B) (hA : ∀ x (hx : f x = true), (G.flow x hx).cost ≤ A)
    (hB : lgWeight G.w ≤ B) :
    ∃ (c : ℝ) (T : ℕ), (T : ℝ) ≤ 4 * Real.sqrt (A * B) + 8 ∧ ∀ x,
      (f x = true →
        3 / 4 ≤ accProb (ofDual f (scaleDual f G.toDual c)) (scaleOf (Real.sqrt (A * B))) x T) ∧
      (f x = false →
        accProb (ofDual f (scaleDual f G.toDual c)) (scaleOf (Real.sqrt (A * B))) x T ≤ 1 / 4) := by
  obtain ⟨c, _, h⟩ := dualWithin_balance (G.dualWithin_toDual hA hB) hA0 hB0
  obtain ⟨T, hT, hc⟩ := query_algorithm_of_dual (Real.sqrt_pos.2 (mul_pos hA0 hB0)) h
  exact ⟨c, T, hT, hc⟩

end LearningGraphAlgorithms

/-! ## Section 7: The learning graph for `OR_n` -/

section OrLearningGraph

variable {n : ℕ}

/-- The flow for an `OR_n` `1`-input with `x_i = 1`: one unit along `∅ → {i}`. -/
noncomputable def orFlow (x : Fin n → Bool) (i : Fin n) (hi : x i = true) :
    LGFlow (orFn n) (fun S _ => if S = ∅ then 1 else 0) x where
  p S j := if S = ∅ ∧ j = i then 1 else 0
  sink T := if T = {i} then 1 else 0
  conserve T := by
    have hin : (∑ S : Finset (Fin n), ∑ j, if insert j S = T then
        (if S = ∅ ∧ j = i then (1 : ℝ) else 0) else 0) = if T = {i} then 1 else 0 := by
      rw [Finset.sum_eq_single ∅]
      · rw [Finset.sum_eq_single i]
        · by_cases hT : T = {i}
          · subst hT; simp
          · simp [hT, Ne.symm hT]
        · intro j _ hj; simp [hj]
        · simp
      · intro S _ hS
        exact Finset.sum_eq_zero fun j _ => by simp [hS]
      · simp
    have hout : (∑ j, if T = ∅ ∧ j = i then (1 : ℝ) else 0) = if T = ∅ then 1 else 0 := by
      by_cases hT : T = ∅
      · simp [hT]
      · simp [hT]
    rw [hin, hout, add_comm]
  sink_cert T hT z hz := by
    have hTi : T = {i} := by by_contra h; exact hT (by simp [h])
    subst hTi
    have : z i = true := by rw [hz i (Finset.mem_singleton_self i), hi]
    simp only [orFn, decide_eq_true_eq]; exact ⟨i, this⟩
  supp S j hp := by
    have hS : S = ∅ := by by_contra h; exact hp (by simp [h])
    simp [hS]

/-- The learning graph for `OR_n`: weight `1` on the edges `∅ → {j}`. -/
noncomputable def orLG (n : ℕ) : LearningGraph (orFn n) where
  w S _ := if S = ∅ then 1 else 0
  w_nonneg S _ := by split_ifs <;> norm_num
  flow x hx := orFlow x (Classical.choose (by simpa [orFn] using hx : ∃ i, x i = true))
    (Classical.choose_spec (by simpa [orFn] using hx : ∃ i, x i = true))

/-- The flow `orFlow` has cost `1`. -/
theorem orFlow_cost (x : Fin n → Bool) (i : Fin n) (hi : x i = true) :
    (orFlow x i hi).cost = 1 := by
  unfold LGFlow.cost
  rw [Finset.sum_eq_single ∅]
  · rw [Finset.sum_eq_single i]
    · simp [orFlow]
    · intro j _ hj; simp [orFlow, hj]
    · simp
  · intro S _ hS
    exact Finset.sum_eq_zero fun j _ => by simp [orFlow, hS]
  · simp

/-- Every flow of `orLG n` has cost `1`. -/
theorem orLG_cost (x : Fin n → Bool) (hx : orFn n x = true) : ((orLG n).flow x hx).cost = 1 :=
  orFlow_cost _ _ (Classical.choose_spec (by simpa [orFn] using hx : ∃ i, x i = true))

/-- The total weight of `orLG n` is `n`. -/
theorem orLG_weight : lgWeight (orLG n).w = n := by
  unfold lgWeight
  rw [Finset.sum_eq_single ∅]
  · simp [orLG]
  · intro S _ hS; simp [orLG, hS]
  · simp

/-- **`LG(OR_n) ≤ √n`**: the learning graph `orLG n` has complexity `√(1 · n)`, so
`ADV^±(OR_n) ≤ √n`, matching `orFn_advLowerBound`. -/
theorem orLG_adv_le (hn : 0 < n) {r : ℝ} (hr : AdvLowerBound (orFn n) r) : r ≤ Real.sqrt n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := (orLG n).adv_le one_pos (by exact_mod_cast hn : (0 : ℝ) < n)
    (fun x hx => (orLG_cost x hx).le) orLG_weight.le hr
  simpa using h

end OrLearningGraph

/-! ## Section 8: Inflow through a vertex -/

section Inflow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The inflow into `T` of a flow that never uses an edge `S → S ∪ {j}` with `j ∈ S` is the sum,
over `j ∈ T`, of the flow on the edge `T \ {j} → T`. -/
theorem inflow_eq_sum_erase (p : Finset V → V → ℝ) (hp : ∀ S j, j ∈ S → p S j = 0)
    (T : Finset V) :
    ∑ S, ∑ j, (if insert j S = T then p S j else 0) = ∑ j ∈ T, p (T.erase j) j := by
  rw [Finset.sum_comm]
  have key : ∀ j, ∑ S, (if insert j S = T then p S j else 0) =
      if j ∈ T then p (T.erase j) j else 0 := by
    intro j
    by_cases hj : j ∈ T
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single (T.erase j)]
      · simp [Finset.insert_erase hj]
      · intro S _ hS
        by_cases hjS : j ∈ S
        · simp [hp S j hjS]
        · have : insert j S ≠ T := by
            intro h; apply hS; rw [← h, Finset.erase_insert hjS]
          simp [this]
      · simp
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun S _ => ?_
      have : insert j S ≠ T := fun h => hj (h ▸ Finset.mem_insert_self j S)
      simp [this]
  simp_rw [key]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end Inflow

/-! ## Section 9: Element distinctness, `ADV^±(ED_n) = O(n^{2/3})` -/

section ElementDistinctness

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- Element distinctness on `n` symbols from the alphabet `α`: some two positions carry the same
symbol. -/
def edFn (n : ℕ) (α : Type*) [DecidableEq α] (x : Fin n → α) : Bool :=
  decide (∃ a b, a ≠ b ∧ x a = x b)

/-- The stage-one edge value `1 / (C(m, k) (m - k))`. -/
noncomputable def cI (m k : ℕ) : ℝ := 1 / ((m.choose k : ℝ) * ((m - k : ℕ) : ℝ))

/-- The weights of Belovs's element-distinctness learning graph on `n = m + 2` positions with
parameter `r`: stage one (sets of size `k < r`) has weight `1 / (C(n, k)(n - k))` per edge, and
stages two and three (sets of size `r` and `r + 1`) have weight `r / (C(n, s)(n - s))`. -/
noncomputable def edW (m r : ℕ) (S : Finset (Fin (m + 2))) (j : Fin (m + 2)) : ℝ :=
  if j ∈ S then 0
  else if S.card < r then cI (m + 2) S.card
  else if S.card = r then r * cI (m + 2) r
  else if S.card = r + 1 then r * cI (m + 2) (r + 1)
  else 0

variable (m r : ℕ) (a b : Fin (m + 2))

/-- Stage one of the flow for a collision `(a, b)`: uniform over all orders of loading `r`
positions other than `a` and `b`. -/
noncomputable def pI (S : Finset (Fin (m + 2))) (j : Fin (m + 2)) : ℝ :=
  if a ∉ S ∧ b ∉ S ∧ S.card < r ∧ j ≠ a ∧ j ≠ b ∧ j ∉ S then cI m S.card else 0

/-- Stage two: load `a`. -/
noncomputable def pII (S : Finset (Fin (m + 2))) (j : Fin (m + 2)) : ℝ :=
  if a ∉ S ∧ b ∉ S ∧ S.card = r ∧ j = a then 1 / (m.choose r : ℝ) else 0

/-- Stage three: load `b`. -/
noncomputable def pIII (S : Finset (Fin (m + 2))) (j : Fin (m + 2)) : ℝ :=
  if a ∈ S ∧ b ∉ S ∧ S.card = r + 1 ∧ j = b then 1 / (m.choose r : ℝ) else 0

/-- The absorption at the sets containing the collision. -/
noncomputable def edSink (T : Finset (Fin (m + 2))) : ℝ :=
  if a ∈ T ∧ b ∈ T ∧ T.card = r + 2 then 1 / (m.choose r : ℝ) else 0

end ElementDistinctness

section ElementDistinctness

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- `n (n - 1) C(n - 2, k) = C(n, k) (n - k) (n - 1 - k)`, with `n = m + 2`. -/
theorem choose_two_step (m k : ℕ) :
    (m + 2).choose k * (m + 2 - k) * (m + 1 - k) = (m + 2) * (m + 1) * m.choose k := by
  have h1 := Nat.choose_mul_succ_eq m k
  have h2 := Nat.choose_mul_succ_eq (m + 1) k
  calc (m + 2).choose k * (m + 2 - k) * (m + 1 - k)
      = (m + 1).choose k * (m + 2) * (m + 1 - k) := by rw [h2]
    _ = (m + 1).choose k * (m + 1 - k) * (m + 2) := by ring
    _ = m.choose k * (m + 1) * (m + 2) := by rw [← h1]
    _ = (m + 2) * (m + 1) * m.choose k := by ring

/-- `k · cI(m, k - 1) = 1 / C(m, k)` for `1 ≤ k ≤ m`. -/
theorem mul_cI_pred {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (k : ℝ) * cI m (k - 1) = 1 / (m.choose k : ℝ) := by
  have h := Nat.choose_succ_right_eq m (k - 1)
  rw [Nat.sub_add_cancel hk1] at h
  have hc : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hc' : (0 : ℝ) < m.choose (k - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hd : (0 : ℝ) < ((m - (k - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - (k - 1))
  have hR : (m.choose k : ℝ) * k = m.choose (k - 1) * ((m - (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  unfold cI
  field_simp
  linarith

/-- `(m - k) · cI(m, k) = 1 / C(m, k)` for `k < m`. -/
theorem sub_mul_cI {m k : ℕ} (hkm : k < m) :
    ((m - k : ℕ) : ℝ) * cI m k = 1 / (m.choose k : ℝ) := by
  have hd : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - k)
  unfold cI
  field_simp

variable (m r : ℕ) (a b : Fin (m + 2))

/-- No stage of the flow uses an edge `S → S ∪ {j}` with `j ∈ S`. -/
theorem edP_mem (S : Finset (Fin (m + 2))) (j : Fin (m + 2)) (hj : j ∈ S) :
    pI m r a b S j + pII m r a b S j + pIII m r a b S j = 0 := by
  unfold pI pII pIII
  have h1 : ¬ (a ∉ S ∧ b ∉ S ∧ S.card < r ∧ j ≠ a ∧ j ≠ b ∧ j ∉ S) := fun h => h.2.2.2.2.2 hj
  have h2 : ¬ (a ∉ S ∧ b ∉ S ∧ S.card = r ∧ j = a) := fun h => h.1 (h.2.2.2 ▸ hj)
  have h3 : ¬ (a ∈ S ∧ b ∉ S ∧ S.card = r + 1 ∧ j = b) := fun h => h.2.1 (h.2.2.2 ▸ hj)
  simp [h1, h2, h3]

/-- Stage-one inflow. -/
theorem inflow_pI (T : Finset (Fin (m + 2))) :
    ∑ j ∈ T, pI m r a b (T.erase j) j =
      if a ∉ T ∧ b ∉ T ∧ T.card ≤ r then (T.card : ℝ) * cI m (T.card - 1) else 0 := by
  by_cases hT : a ∉ T ∧ b ∉ T ∧ T.card ≤ r
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hT)]
    rw [Finset.sum_congr rfl (g := fun _ => cI m (T.card - 1)), Finset.sum_const, nsmul_eq_mul]
    intro j hj
    have hpos : 1 ≤ T.card := Finset.card_pos.2 ⟨j, hj⟩
    unfold pI
    rw [Finset.card_erase_of_mem hj]
    refine ite_eq_left_of_eq_true _ _ (eq_true ⟨fun h => hT.1 (Finset.mem_of_mem_erase h),
      fun h => hT.2.1 (Finset.mem_of_mem_erase h), by omega, fun h => hT.1 (h ▸ hj),
      fun h => hT.2.1 (h ▸ hj), Finset.notMem_erase j T⟩)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hT)]
    refine Finset.sum_eq_zero fun j hj => ?_
    unfold pI
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rintro ⟨h1, h2, h3, h4, h5, -⟩
    rw [Finset.card_erase_of_mem hj] at h3
    exact hT ⟨fun ha => h1 (Finset.mem_erase.2 ⟨Ne.symm h4, ha⟩),
      fun hb => h2 (Finset.mem_erase.2 ⟨Ne.symm h5, hb⟩), by omega⟩

/-- Stage-two inflow. -/
theorem inflow_pII (hab : a ≠ b) (T : Finset (Fin (m + 2))) :
    ∑ j ∈ T, pII m r a b (T.erase j) j =
      if a ∈ T ∧ b ∉ T ∧ T.card = r + 1 then 1 / (m.choose r : ℝ) else 0 := by
  by_cases ha : a ∈ T
  · rw [Finset.sum_eq_single_of_mem a ha]
    · have hpos : 1 ≤ T.card := Finset.card_pos.2 ⟨a, ha⟩
      have hc : T.card - 1 = r ↔ T.card = r + 1 := by omega
      have hb : b ∈ T.erase a ↔ b ∈ T := by simp [Finset.mem_erase, Ne.symm hab]
      unfold pII
      simp only [Finset.notMem_erase, not_false_eq_true, Finset.card_erase_of_mem ha, hc, hb,
        and_true, true_and, ha]
    · intro j _ hj
      unfold pII
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hj h.2.2.2)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => ha h.1)]
    refine Finset.sum_eq_zero fun j hj => ?_
    unfold pII
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h => ha (h.2.2.2 ▸ hj))

/-- Stage-three inflow. -/
theorem inflow_pIII (hab : a ≠ b) (T : Finset (Fin (m + 2))) :
    ∑ j ∈ T, pIII m r a b (T.erase j) j =
      if a ∈ T ∧ b ∈ T ∧ T.card = r + 2 then 1 / (m.choose r : ℝ) else 0 := by
  by_cases hb : b ∈ T
  · rw [Finset.sum_eq_single_of_mem b hb]
    · have hpos : 1 ≤ T.card := Finset.card_pos.2 ⟨b, hb⟩
      have hc : T.card - 1 = r + 1 ↔ T.card = r + 2 := by omega
      have ha : a ∈ T.erase b ↔ a ∈ T := by simp [Finset.mem_erase, hab]
      unfold pIII
      simp only [Finset.notMem_erase, not_false_eq_true, Finset.card_erase_of_mem hb, hc, ha,
        and_true, true_and, hb]
    · intro j _ hj
      unfold pIII
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hj h.2.2.2)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hb h.2.1)]
    refine Finset.sum_eq_zero fun j hj => ?_
    unfold pIII
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (h.2.2.2 ▸ hj))

/-- Stage-one outflow. -/
theorem outflow_pI (hab : a ≠ b) (T : Finset (Fin (m + 2))) :
    ∑ j, pI m r a b T j =
      if a ∉ T ∧ b ∉ T ∧ T.card < r then ((m - T.card : ℕ) : ℝ) * cI m T.card else 0 := by
  by_cases hT : a ∉ T ∧ b ∉ T ∧ T.card < r
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hT)]
    have hrw : ∀ j, pI m r a b T j = if j ∈ (insert a (insert b T))ᶜ then cI m T.card else 0 := by
      intro j
      unfold pI
      by_cases hj : j ∈ (insert a (insert b T))ᶜ
      · have hj' : j ≠ a ∧ j ≠ b ∧ j ∉ T := by simpa using hj
        simp only [hj, ↓reduceIte]
        exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hT.1, hT.2.1, hT.2.2, hj'⟩)
      · have hj' : ¬ (j ≠ a ∧ j ≠ b ∧ j ∉ T) := by simpa using hj
        simp only [hj, ↓reduceIte]
        exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hj' h.2.2.2)
    simp_rw [hrw]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
      Finset.card_insert_of_notMem (by simp [hab, hT.1]), Finset.card_insert_of_notMem hT.2.1,
      Fintype.card_fin]
    congr 2
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hT)]
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold pI
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hT ⟨h.1, h.2.1, h.2.2.1⟩)

/-- Stage-two outflow. -/
theorem outflow_pII (T : Finset (Fin (m + 2))) :
    ∑ j, pII m r a b T j =
      if a ∉ T ∧ b ∉ T ∧ T.card = r then 1 / (m.choose r : ℝ) else 0 := by
  rw [Finset.sum_eq_single a]
  · unfold pII; simp
  · intro j _ hj; unfold pII; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hj h.2.2.2)
  · simp

/-- Stage-three outflow. -/
theorem outflow_pIII (T : Finset (Fin (m + 2))) :
    ∑ j, pIII m r a b T j =
      if a ∈ T ∧ b ∉ T ∧ T.card = r + 1 then 1 / (m.choose r : ℝ) else 0 := by
  rw [Finset.sum_eq_single b]
  · unfold pIII; simp
  · intro j _ hj; unfold pIII; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hj h.2.2.2)
  · simp

/-- **Flow conservation** for the element-distinctness flow. -/
theorem ed_conserve (hab : a ≠ b) (hr : 1 ≤ r) (hrm : r ≤ m) (T : Finset (Fin (m + 2))) :
    (∑ S, ∑ j, if insert j S = T then
        pI m r a b S j + pII m r a b S j + pIII m r a b S j else 0) +
      (if T = ∅ then 1 else 0) =
    (∑ j, (pI m r a b T j + pII m r a b T j + pIII m r a b T j)) + edSink m r a b T := by
  rw [inflow_eq_sum_erase _ (edP_mem m r a b), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, inflow_pI, inflow_pII m r a b hab,
    inflow_pIII m r a b hab, outflow_pI m r a b hab, outflow_pII, outflow_pIII]
  unfold edSink
  have hTm : ∀ (_ : a ∉ T) (_ : b ∉ T), T.card ≤ m := by
    intro ha hb
    have : T ⊆ (insert a {b})ᶜ := by
      intro x hx; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> contradiction
    have := Finset.card_le_card this
    rw [Finset.card_compl, Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton,
      Fintype.card_fin] at this
    omega
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
  · have hne : T ≠ ∅ := Finset.ne_empty_of_mem ha
    simp [ha, hb, hne]
  · have hne : T ≠ ∅ := Finset.ne_empty_of_mem ha
    simp [ha, hb, hne]
  · have hne : T ≠ ∅ := Finset.ne_empty_of_mem hb
    simp [ha, hb, hne]
  · have hk := hTm ha hb
    simp only [ha, hb, not_false_eq_true, true_and, false_and, and_false, ↓reduceIte, add_zero]
    rcases Nat.eq_zero_or_pos T.card with h0 | h0
    · have hT : T = ∅ := Finset.card_eq_zero.1 h0
      have hr0 : (0 : ℕ) < r := hr
      simp only [hT, Finset.card_empty, zero_le, ↓reduceIte, Nat.cast_zero, zero_mul, hr0,
        Nat.sub_zero]
      have h1 : (m : ℝ) * cI m 0 = 1 := by
        have := sub_mul_cI (m := m) (k := 0) (by omega); simpa using this
      rw [h1]
      simp [show (0 : ℕ) ≠ r by omega]
    · have hne : T ≠ ∅ := Finset.nonempty_iff_ne_empty.1 (Finset.card_pos.1 h0)
      simp only [hne, ↓reduceIte, add_zero]
      rcases lt_trichotomy T.card r with hlt | heq | hgt
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt.le), ite_eq_left_of_eq_true _ _ (eq_true hlt),
          ite_eq_right_of_eq_false _ _ (eq_false hlt.ne), mul_cI_pred h0 hk, sub_mul_cI (by omega),
          add_zero]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true heq.le), ite_eq_right_of_eq_false _ _ (eq_false heq.not_lt),
          ite_eq_left_of_eq_true _ _ (eq_true heq), mul_cI_pred h0 hk, zero_add, heq]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 hgt)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false hgt.ne'), add_zero]

end ElementDistinctness

section ElementDistinctnessGraph

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- `cI n k > 0` for `k < n`. -/
theorem cI_pos {n k : ℕ} (hk : k < n) : 0 < cI n k := by
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have hd : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  unfold cI; positivity

variable (m r : ℕ)

/-- The element-distinctness weights are nonnegative. -/
theorem edW_nonneg (S : Finset (Fin (m + 2))) (j : Fin (m + 2)) : 0 ≤ edW m r S j := by
  unfold edW cI
  split_ifs <;> positivity

variable (a b : Fin (m + 2))

/-- The flow uses only edges of positive weight. -/
theorem ed_supp (hr : 1 ≤ r) (hrm : r ≤ m) (S : Finset (Fin (m + 2))) (j : Fin (m + 2))
    (hp : pI m r a b S j + pII m r a b S j + pIII m r a b S j ≠ 0) : 0 < edW m r S j := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  by_cases h1 : a ∉ S ∧ b ∉ S ∧ S.card < r ∧ j ≠ a ∧ j ≠ b ∧ j ∉ S
  · unfold edW
    simp only [h1.2.2.2.2.2, h1.2.2.1, ↓reduceIte]
    exact cI_pos (by omega)
  by_cases h2 : a ∉ S ∧ b ∉ S ∧ S.card = r ∧ j = a
  · unfold edW
    have hjS : j ∉ S := h2.2.2.2 ▸ h2.1
    simp only [hjS, h2.2.2.1, lt_irrefl, ↓reduceIte]
    exact mul_pos hr' (cI_pos (by omega))
  by_cases h3 : a ∈ S ∧ b ∉ S ∧ S.card = r + 1 ∧ j = b
  · unfold edW
    have hjS : j ∉ S := h3.2.2.2 ▸ h3.2.1
    simp only [hjS, h3.2.2.1, ↓reduceIte, show ¬ r + 1 < r by omega, show r + 1 ≠ r by omega]
    exact mul_pos hr' (cI_pos (by omega))
  exfalso; apply hp
  unfold pI pII pIII
  simp [h1, h2, h3]

/-- **Belovs's element-distinctness flow** for a collision `x_a = x_b`: uniform over the ways
of loading `r` other positions, then `a`, then `b`. -/
noncomputable def edFlow (hab : a ≠ b) (hr : 1 ≤ r) (hrm : r ≤ m) (x : Fin (m + 2) → α)
    (hx : x a = x b) : LGFlow (edFn (m + 2) α) (edW m r) x where
  p S j := pI m r a b S j + pII m r a b S j + pIII m r a b S j
  sink := edSink m r a b
  conserve := ed_conserve m r a b hab hr hrm
  sink_cert T hT z hz := by
    have h : a ∈ T ∧ b ∈ T := by
      by_contra h'
      apply hT
      unfold edSink
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => h' ⟨h.1, h.2.1⟩)
    simp only [edFn, decide_eq_true_eq]
    exact ⟨a, b, hab, by rw [hz a h.1, hz b h.2, hx]⟩
  supp S j hp := ed_supp m r a b hr hrm S j hp

/-- The three stages never overlap, so the squared flow splits. -/
theorem edP_sq (S : Finset (Fin (m + 2))) (j : Fin (m + 2)) :
    (pI m r a b S j + pII m r a b S j + pIII m r a b S j) ^ 2 =
      pI m r a b S j ^ 2 + pII m r a b S j ^ 2 + pIII m r a b S j ^ 2 := by
  have h12 : pI m r a b S j * pII m r a b S j = 0 := by
    unfold pI pII
    by_cases h : j = a
    · simp [h]
    · simp [h]
  have h13 : pI m r a b S j * pIII m r a b S j = 0 := by
    unfold pI pIII
    by_cases h : j = b
    · simp [h]
    · simp [h]
  have h23 : pII m r a b S j * pIII m r a b S j = 0 := by
    unfold pII pIII
    by_cases h : a ∈ S
    · simp [h]
    · simp [h]
  nlinarith [h12, h13, h23]

/-- Sums over the sets avoiding `a` and `b`, grouped by cardinality. -/
theorem sum_avoid (hab : a ≠ b) (g : ℕ → ℝ) :
    ∑ S : Finset (Fin (m + 2)), (if a ∉ S ∧ b ∉ S then g S.card else 0) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * g k := by
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun S : Finset (Fin (m + 2)) => a ∉ S ∧ b ∉ S) =
      ((Finset.univ.erase a).erase b).powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hb⟩ x hx
      exact ⟨fun h => hb (h ▸ hx), fun h => ha (h ▸ hx), trivial⟩
    · intro h
      exact ⟨fun ha => (h ha).2.1 rfl, fun hb => (h hb).1 rfl⟩
  have hcard : ((Finset.univ.erase a).erase b).card = m := by
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hab]), Finset.card_erase_of_mem
      (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hset, Finset.sum_powerset_apply_card, hcard]
  simp only [nsmul_eq_mul]

/-- `C(m+2, k)(m+2-k) ≤ 4 C(m, k)(m-k)` for `k < r` and `2r + 2 ≤ m`. -/
theorem stageI_ratio {k : ℕ} (hk : k < r) (hrm : 2 * r + 2 ≤ m) :
    (m + 2).choose k * (m + 2 - k) ≤ 4 * (m.choose k * (m - k)) := by
  have h := choose_two_step m k
  have hpos : 0 < m + 1 - k := by omega
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [h]
  have h1 : m + 2 ≤ 2 * (m - k) := by omega
  have h2 : m + 1 ≤ 2 * (m + 1 - k) := by omega
  calc (m + 2) * (m + 1) * m.choose k ≤ (2 * (m - k)) * (2 * (m + 1 - k)) * m.choose k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = 4 * (m.choose k * (m - k)) * (m + 1 - k) := by ring

/-- Stage-one cost of a single vertex. -/
theorem stageI_vertex (hab : a ≠ b) (hrm : 2 * r + 2 ≤ m) (S : Finset (Fin (m + 2))) :
    ∑ j, pI m r a b S j ^ 2 / edW m r S j ≤
      if a ∉ S ∧ b ∉ S then (if S.card < r then 4 / (m.choose S.card : ℝ) else 0) else 0 := by
  by_cases hT : a ∉ S ∧ b ∉ S ∧ S.card < r
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hT.1, hT.2.1⟩),
      ite_eq_left_of_eq_true _ _ (eq_true hT.2.2)]
    have hrw : ∀ j, pI m r a b S j ^ 2 / edW m r S j =
        if j ∈ (insert a (insert b S))ᶜ then cI m S.card ^ 2 / cI (m + 2) S.card else 0 := by
      intro j
      unfold pI
      by_cases hj : j ∈ (insert a (insert b S))ᶜ
      · have hj' : j ≠ a ∧ j ≠ b ∧ j ∉ S := by simpa using hj
        simp only [hj, ↓reduceIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hT.1, hT.2.1, hT.2.2, hj'⟩)]
        unfold edW
        simp only [hj'.2.2, hT.2.2, ↓reduceIte]
      · have hj' : ¬ (j ≠ a ∧ j ≠ b ∧ j ∉ S) := by simpa using hj
        simp only [hj, ↓reduceIte]
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hj' h.2.2.2)]
        simp
    simp_rw [hrw]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
      Finset.card_insert_of_notMem (by simp [hab, hT.1]), Finset.card_insert_of_notMem hT.2.1,
      Fintype.card_fin]
    have hk := hT.2.2
    have hkm : S.card < m := by omega
    have hnat := stageI_ratio m r hk hrm
    have hc : (0 : ℝ) < m.choose S.card := by exact_mod_cast Nat.choose_pos hkm.le
    have hc2 : (0 : ℝ) < (m + 2).choose S.card := by exact_mod_cast Nat.choose_pos (by omega)
    have hd : (0 : ℝ) < ((m - S.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - S.card)
    have hd2 : (0 : ℝ) < ((m + 2 - S.card : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < m + 2 - S.card)
    have hR : ((m + 2).choose S.card : ℝ) * ((m + 2 - S.card : ℕ) : ℝ) ≤
        4 * ((m.choose S.card : ℝ) * ((m - S.card : ℕ) : ℝ)) := by exact_mod_cast hnat
    have hEq : ((m - S.card : ℕ) : ℝ) * (cI m S.card ^ 2 / cI (m + 2) S.card) =
        ((m + 2).choose S.card : ℝ) * ((m + 2 - S.card : ℕ) : ℝ) /
          ((m.choose S.card : ℝ) ^ 2 * ((m - S.card : ℕ) : ℝ)) := by
      unfold cI; field_simp
    rw [show m + 2 - (S.card + 1 + 1) = m - S.card by omega, hEq,
      div_le_div_iff₀ (by positivity) hc]
    have hm := mul_le_mul_of_nonneg_right hR hc.le
    nlinarith [hm]
  · rw [show (∑ j, pI m r a b S j ^ 2 / edW m r S j) = 0 from
      Finset.sum_eq_zero fun j _ => by
        unfold pI
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hT ⟨h.1, h.2.1, h.2.2.1⟩)]
        simp]
    split_ifs <;> positivity

end ElementDistinctnessGraph

section ElementDistinctnessCost

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable (m r : ℕ) (a b : Fin (m + 2))

/-- Stage-two cost of a single vertex. -/
theorem stageII_vertex (S : Finset (Fin (m + 2))) :
    ∑ j, pII m r a b S j ^ 2 / edW m r S j =
      if a ∉ S ∧ b ∉ S then
        (if S.card = r then (1 / (m.choose r : ℝ)) ^ 2 / (r * cI (m + 2) r) else 0)
      else 0 := by
  rw [Finset.sum_eq_single a]
  · by_cases h : a ∉ S ∧ b ∉ S ∧ S.card = r
    · rw [show pII m r a b S a = 1 / (m.choose r : ℝ) by
          unfold pII; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1, h.2.1, h.2.2, rfl⟩),
        show edW m r S a = r * cI (m + 2) r by
          unfold edW; simp only [h.1, h.2.2, lt_irrefl, ↓reduceIte],
        ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1, h.2.1⟩),
        ite_eq_left_of_eq_true _ _ (eq_true h.2.2)]
    · rw [show pII m r a b S a = 0 by
          unfold pII
          exact ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩)]
      split_ifs with h1 h2
      · exact absurd ⟨h1.1, h1.2, h2⟩ h
      · simp
      · simp
  · intro j _ hj
    unfold pII
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hj h.2.2.2)]
    simp
  · simp

/-- Stage-three cost of a single vertex. -/
theorem stageIII_vertex (S : Finset (Fin (m + 2))) :
    ∑ j, pIII m r a b S j ^ 2 / edW m r S j =
      if a ∈ S ∧ b ∉ S then
        (if S.card = r + 1 then (1 / (m.choose r : ℝ)) ^ 2 / (r * cI (m + 2) (r + 1)) else 0)
      else 0 := by
  rw [Finset.sum_eq_single b]
  · by_cases h : a ∈ S ∧ b ∉ S ∧ S.card = r + 1
    · rw [show pIII m r a b S b = 1 / (m.choose r : ℝ) by
          unfold pIII; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1, h.2.1, h.2.2, rfl⟩),
        show edW m r S b = r * cI (m + 2) (r + 1) by
          unfold edW
          simp only [h.2.1, h.2.2, ↓reduceIte, show ¬ r + 1 < r by omega,
            show r + 1 ≠ r by omega],
        ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1, h.2.1⟩),
        ite_eq_left_of_eq_true _ _ (eq_true h.2.2)]
    · rw [show pIII m r a b S b = 0 by
          unfold pIII
          exact ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩)]
      split_ifs with h1 h2
      · exact absurd ⟨h1.1, h1.2, h2⟩ h
      · simp
      · simp
  · intro j _ hj
    unfold pIII
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hj h.2.2.2)]
    simp
  · simp

/-- Sums over the sets containing `a` but not `b`, shifted to the sets avoiding both. -/
theorem sum_contain_avoid (hab : a ≠ b) (g : ℕ → ℝ) :
    ∑ S : Finset (Fin (m + 2)), (if a ∈ S ∧ b ∉ S then g S.card else 0) =
      ∑ S : Finset (Fin (m + 2)), (if a ∉ S ∧ b ∉ S then g (S.card + 1) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun S => S.erase a) (fun S => insert a S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨Finset.notMem_erase a S, fun h => hS.2 (Finset.mem_of_mem_erase h)⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    refine ⟨Finset.mem_insert_self a S, ?_⟩
    simp only [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hab, hS.2⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.insert_erase hS.1
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.erase_insert hS.1
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have := Finset.card_pos.2 ⟨a, hS.1⟩
    rw [Finset.card_erase_of_mem hS.1, Nat.sub_add_cancel this]

/-- `C(n, k)(n - k) cI(n, k) = 1` for `k < n`. -/
theorem choose_mul_cI {n k : ℕ} (hk : k < n) :
    (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * cI n k = 1 := by
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have hd : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  unfold cI; field_simp

/-- **The flow cost bound** `4 r + 2 n / r + n (n - 1) / (r (r + 1))` for `n = m + 2`. -/
theorem edFlow_cost (hab : a ≠ b) (hr : 1 ≤ r) (hrm : 2 * r + 2 ≤ m) (x : Fin (m + 2) → α)
    (hx : x a = x b) :
    (edFlow m r a b hab hr (by omega) x hx).cost ≤
      4 * r + 2 * (m + 2) / r + (m + 2) * (m + 1) / (r * (r + 1)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold LGFlow.cost
  simp only [edFlow]
  simp_rw [edP_sq, add_div, Finset.sum_add_distrib]
  -- Stage one.
  have h1 : ∑ S : Finset (Fin (m + 2)), ∑ j, pI m r a b S j ^ 2 / edW m r S j ≤ 4 * r := by
    calc ∑ S : Finset (Fin (m + 2)), ∑ j, pI m r a b S j ^ 2 / edW m r S j
        ≤ ∑ S : Finset (Fin (m + 2)), (if a ∉ S ∧ b ∉ S then
            (if S.card < r then 4 / (m.choose S.card : ℝ) else 0) else 0) :=
          Finset.sum_le_sum fun S _ => stageI_vertex m r a b hab hrm S
      _ = ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℝ) * (if k < r then 4 / (m.choose k : ℝ) else 0) :=
          sum_avoid m a b hab (fun k => if k < r then 4 / (m.choose k : ℝ) else 0)
      _ = ∑ k ∈ Finset.range (m + 1), (if k < r then (4 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          split_ifs with hkr
          · have hc : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos (by omega)
            field_simp
          · simp
      _ = 4 * r := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have : (Finset.range (m + 1)).filter (· < r) = Finset.range r := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [this, Finset.card_range]; ring
  -- Stage two.
  have h2 : ∑ S : Finset (Fin (m + 2)), ∑ j, pII m r a b S j ^ 2 / edW m r S j ≤
      2 * (m + 2) / r := by
    simp_rw [stageII_vertex]
    rw [sum_avoid m a b hab (fun k => if k = r then
      (1 / (m.choose r : ℝ)) ^ 2 / (r * cI (m + 2) r) else 0)]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
      show r < m + 1 by omega, ↓reduceIte]
    have hnat : (m + 2).choose r * (m + 2 - r) ≤ 2 * (m + 2) * m.choose r := by
      have h := choose_two_step m r
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < m + 1 - r)
      rw [h]
      calc (m + 2) * (m + 1) * m.choose r ≤ (m + 2) * (2 * (m + 1 - r)) * m.choose r :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2 * (m + 2) * m.choose r * (m + 1 - r) := by ring
    have hR : ((m + 2).choose r : ℝ) * ((m + 2 - r : ℕ) : ℝ) ≤ 2 * (m + 2) * m.choose r := by
      exact_mod_cast hnat
    have hc : (0 : ℝ) < m.choose r := by exact_mod_cast Nat.choose_pos (by omega)
    have hc2 : (0 : ℝ) < (m + 2).choose r := by exact_mod_cast Nat.choose_pos (by omega)
    have hd2 : (0 : ℝ) < ((m + 2 - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 2 - r)
    have hEq : (m.choose r : ℝ) * ((1 / (m.choose r : ℝ)) ^ 2 / (r * cI (m + 2) r)) =
        ((m + 2).choose r : ℝ) * ((m + 2 - r : ℕ) : ℝ) / (r * m.choose r) := by
      unfold cI; field_simp
    rw [hEq, div_le_div_iff₀ (by positivity) hr']
    nlinarith [mul_le_mul_of_nonneg_right hR hr'.le]
  -- Stage three.
  have h3 : ∑ S : Finset (Fin (m + 2)), ∑ j, pIII m r a b S j ^ 2 / edW m r S j =
      (m + 2) * (m + 1) / (r * (r + 1)) := by
    simp_rw [stageIII_vertex]
    rw [sum_contain_avoid m a b hab (fun k => if k = r + 1 then
      (1 / (m.choose r : ℝ)) ^ 2 / (r * cI (m + 2) (r + 1)) else 0)]
    simp only [Nat.add_right_cancel_iff]
    rw [sum_avoid m a b hab (fun k => if k = r then
      (1 / (m.choose r : ℝ)) ^ 2 / (r * cI (m + 2) (r + 1)) else 0)]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
      show r < m + 1 by omega, ↓reduceIte]
    have hnat : (m + 2).choose (r + 1) * (m + 2 - (r + 1)) * (r + 1) =
        (m + 2) * (m + 1) * m.choose r := by
      have h := Nat.choose_succ_right_eq (m + 2) r
      have h2 := choose_two_step m r
      calc (m + 2).choose (r + 1) * (m + 2 - (r + 1)) * (r + 1)
          = (m + 2).choose (r + 1) * (r + 1) * (m + 1 - r) := by
            rw [show m + 2 - (r + 1) = m + 1 - r by omega]; ring
        _ = (m + 2).choose r * (m + 2 - r) * (m + 1 - r) := by rw [h]
        _ = (m + 2) * (m + 1) * m.choose r := h2
    have hR : ((m + 2).choose (r + 1) : ℝ) * ((m + 2 - (r + 1) : ℕ) : ℝ) * (r + 1) =
        (m + 2) * (m + 1) * m.choose r := by exact_mod_cast hnat
    have hc : (0 : ℝ) < m.choose r := by exact_mod_cast Nat.choose_pos (by omega)
    have hc2 : (0 : ℝ) < (m + 2).choose (r + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    have hd2 : (0 : ℝ) < ((m + 2 - (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < m + 2 - (r + 1))
    have hEq : (m.choose r : ℝ) * ((1 / (m.choose r : ℝ)) ^ 2 / (r * cI (m + 2) (r + 1))) =
        ((m + 2).choose (r + 1) : ℝ) * ((m + 2 - (r + 1) : ℕ) : ℝ) / (r * m.choose r) := by
      unfold cI; field_simp
    rw [hEq, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (r : ℝ) * hR
  rw [h3]
  linarith

/-- The total weight of the element-distinctness learning graph is `3 r`. -/
theorem edW_weight (hr : 1 ≤ r) (hrm : r + 2 ≤ m + 2) : lgWeight (edW m r) = 3 * r := by
  set w' : ℕ → ℝ := fun k => if k < r then cI (m + 2) k else if k = r then r * cI (m + 2) r
    else if k = r + 1 then r * cI (m + 2) (r + 1) else 0 with hw'
  have hrow : ∀ S : Finset (Fin (m + 2)), ∑ j, edW m r S j = ((m + 2 - S.card : ℕ) : ℝ) * w' S.card := by
    intro S
    have : ∀ j, edW m r S j = if j ∈ Sᶜ then w' S.card else 0 := by
      intro j
      unfold edW
      by_cases hj : j ∈ S
      · simp [hj]
      · simp only [hj, ↓reduceIte, Finset.mem_compl, not_false_eq_true, hw']
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
      Fintype.card_fin]
  unfold lgWeight
  simp_rw [hrow]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun k =>
    ((m + 2 - k : ℕ) : ℝ) * w' k), Finset.card_univ, Fintype.card_fin]
  have hterm : ∀ k ∈ Finset.range (m + 2 + 1),
      (m + 2).choose k • (((m + 2 - k : ℕ) : ℝ) * w' k) =
        (if k < r then 1 else 0) + (if k = r then (r : ℝ) else 0) +
          (if k = r + 1 then (r : ℝ) else 0) := by
    intro k _
    rw [nsmul_eq_mul, ← mul_assoc]
    by_cases h1 : k < r
    · simp only [hw', h1, ↓reduceIte, show k ≠ r by omega, show k ≠ r + 1 by omega, add_zero]
      exact choose_mul_cI (by omega)
    by_cases h2 : k = r
    · subst h2
      simp only [hw', lt_irrefl, ↓reduceIte, show k ≠ k + 1 by omega, add_zero, zero_add]
      rw [show ((m + 2).choose k : ℝ) * ((m + 2 - k : ℕ) : ℝ) * (k * cI (m + 2) k) =
        k * (((m + 2).choose k : ℝ) * ((m + 2 - k : ℕ) : ℝ) * cI (m + 2) k) by ring,
        choose_mul_cI (by omega), mul_one]
    by_cases h3 : k = r + 1
    · subst h3
      simp only [hw', h1, h2, ↓reduceIte, zero_add]
      rw [show ((m + 2).choose (r + 1) : ℝ) * ((m + 2 - (r + 1) : ℕ) : ℝ) *
          (r * cI (m + 2) (r + 1)) = r * (((m + 2).choose (r + 1) : ℝ) *
          ((m + 2 - (r + 1) : ℕ) : ℝ) * cI (m + 2) (r + 1)) by ring,
        choose_mul_cI (by omega), mul_one]
    · simp [hw', h1, h2, h3]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range, show r < m + 2 + 1 by omega, show r + 1 < m + 2 + 1 by omega,
    ↓reduceIte]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.range (m + 2 + 1)).filter (· < r) = Finset.range r := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]; ring

end ElementDistinctnessCost

section ElementDistinctnessBound

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **Belovs's learning graph for element distinctness** on `n = m + 2` symbols, with
parameter `r`: every `1`-input routes its unit of flow through the collision it contains. -/
noncomputable def edLG (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) : LearningGraph (edFn (m + 2) α) where
  w := edW m r
  w_nonneg := edW_nonneg m r
  flow x hx :=
    have h : ∃ a b, a ≠ b ∧ x a = x b := by simpa [edFn] using hx
    edFlow m r (Classical.choose h) (Classical.choose (Classical.choose_spec h))
      (Classical.choose_spec (Classical.choose_spec h)).1 hr hrm x
      (Classical.choose_spec (Classical.choose_spec h)).2

/-- **The element-distinctness learning graph as a dual adversary solution**: objective
`≤ 4 r + 2 n / r + n (n - 1) / (r (r + 1))` on `1`-inputs and `≤ 3 r` on `0`-inputs. -/
theorem ed_dualWithin (r : ℕ) (hr : 1 ≤ r) (hrm : 2 * r + 2 ≤ m) :
    DualWithin (edFn (m + 2) α) (edLG (α := α) m r hr (by omega)).toDual
      (4 * r + 2 * (m + 2) / r + (m + 2) * (m + 1) / (r * (r + 1))) (3 * r) :=
  (edLG m r hr (by omega)).dualWithin_toDual (fun x hx => by
      have h : ∃ a b, a ≠ b ∧ x a = x b := by simpa [edFn] using hx
      exact edFlow_cost m r _ _ (Classical.choose_spec (Classical.choose_spec h)).1 hr hrm x
        (Classical.choose_spec (Classical.choose_spec h)).2)
    (edW_weight m r hr (by omega)).le

/-- **`ADV^±(ED_n) = O(n^{2/3})`** (Belovs). For `n = m + 2` symbols and any `r ≥ 1` with
`2 r + 2 ≤ m` and `n² ≤ r³` (for instance `r = ⌈n^{2/3}⌉` once `n ≥ 64`), every
negative-weight adversary certificate for symbol-query element distinctness has ratio at most
`7 r`. -/
theorem ed_adv_le (r : ℕ) (hr : 1 ≤ r) (hrm : 2 * r + 2 ≤ m) (hcube : (m + 2) ^ 2 ≤ r ^ 3)
    {q : ℝ} (hq : AdvLowerBound (edFn (m + 2) α) q) : q ≤ 7 * r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hcube' : ((m : ℝ) + 2) ^ 2 ≤ (r : ℝ) ^ 3 := by exact_mod_cast hcube
  have hrn : (r : ℝ) ≤ m + 2 := by exact_mod_cast (by omega : r ≤ m + 2)
  have hsq : (m : ℝ) + 2 ≤ (r : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) < m + 2 := by positivity
    have : ((m : ℝ) + 2) * (m + 2) ≤ (r : ℝ) ^ 2 * (m + 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hrn (sq_nonneg (r : ℝ))]
    exact le_of_mul_le_mul_right this hpos
  have hA : 4 * (r : ℝ) + 2 * (m + 2) / r + (m + 2) * (m + 1) / (r * (r + 1)) ≤ 7 * r := by
    have e2 : 2 * ((m : ℝ) + 2) / r ≤ 2 * r := by
      rw [div_le_iff₀ hr']; nlinarith
    have e3 : ((m : ℝ) + 2) * (m + 1) / (r * (r + 1)) ≤ r := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have h := (ed_dualWithin (α := α) r hr hrm).mono hA (by linarith : (3 : ℝ) * r ≤ 7 * r)
  exact hq.le_of_dual h

/-- **`ADV^±(ED_n) ≤ 7 ⌈n^{2/3}⌉`** for `n ≥ 64`. With `r` the least integer satisfying
`n² ≤ r³` (so `(r - 1)³ < n²`, i.e. `r = ⌈n^{2/3}⌉`), every negative-weight adversary
certificate for element distinctness on `n` symbols has ratio at most `7 r`. -/
theorem ed_adv_le_ceil_two_thirds (hm : 62 ≤ m) :
    ∃ r : ℕ, (m + 2) ^ 2 ≤ r ^ 3 ∧ (r - 1) ^ 3 < (m + 2) ^ 2 ∧
      ∀ q : ℝ, AdvLowerBound (edFn (m + 2) α) q → q ≤ 7 * r := by
  have hex : ∃ r : ℕ, (m + 2) ^ 2 ≤ r ^ 3 :=
    ⟨m + 2, Nat.pow_le_pow_right (by omega) (by omega)⟩
  classical
  set r := Nat.find hex with hrdef
  have hr3 : (m + 2) ^ 2 ≤ r ^ 3 := Nat.find_spec hex
  have hr1 : 1 ≤ r := by
    by_contra h
    have : r = 0 := by omega
    rw [this] at hr3; simp at hr3
  have hmin : (r - 1) ^ 3 < (m + 2) ^ 2 := by
    have := Nat.find_min hex (show r - 1 < r by omega)
    omega
  have hrm : 2 * r + 2 ≤ m := by
    by_contra h
    obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel] at hmin
    have hms : m ≤ 2 * s + 3 := by omega
    have hs30 : 30 ≤ s := by omega
    have h1 : (m + 2) ^ 2 ≤ (2 * s + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * s + 5) ^ 2 ≤ s ^ 3 := by nlinarith
    omega
  exact ⟨r, hr3, hmin, fun q hq => ed_adv_le r hr1 hrm hr3 hq⟩

end ElementDistinctnessBound

end PNP.BelovsLearningGraphsAndFormulaUB
