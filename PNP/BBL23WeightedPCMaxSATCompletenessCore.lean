/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BBL23WeightedPolynomialCalculusCore

/-!
# Weighted Polynomial Calculus MaxSAT Completeness & the `q = 2` `sum`-Only Dichotomy

This module formalizes all-field `(x, H)`-saturation MaxSAT completeness (`Section 4` & `Section 6`)
and the exact `q = 2` `sum`-only MaxSAT completeness dichotomy for Weighted Polynomial Calculus
`wPC_{F_q, N}`, following Ilario Bonacina, Maria Luisa Bonet, and Jordi Levy,
*"Polynomial Calculus for MaxSAT"*, *SAT 2023* (LIPIcs Vol. 271, Art. 5, pp. 5:1–5:17,
`https://doi.org/10.4230/LIPIcs.SAT.2023.5`) and *Artificial Intelligence* Vol. 334
(2024, Art. 104208, `https://doi.org/10.1016/j.artint.2024.104208`):

1. **Unified Boolean Coordinate Systems & All-`F_q` Variable-Dependence Equivalences
   (`BoolCoordSystem`, `[BBL23-E6]`):**
   - Unifies `H_bool Fq (Fin n)`, `H_twin Fq n`, and `∅` over `ZMod 2` under `BoolCoordSystem`.
   - Proves the 6-way equivalence characterizing coordinate independence modulo `H_bool` over every
     finite field `Fq` (`bbl23_e6_indep_equivalences`), including syntactic variable elimination via
     `restrictVar0`, multilinear slope vanishing, and the repaired all-`F_q` multiplicative formula
     `f ≡_{H_bool} f^{q-2} * f_{x_i=0} * f_{x_i=1}` (together with the `ZMod 3` `f = 2` refutation
     `bbl23_e6_f3_naive_product_formula_false` of naive `f ≡_H f_{x=0} * f_{x=1}`).
2. **Positive-Weight Normalization (`[BBL23-E3]`), Repaired `≤` Potential (`[BBL23-E1]`), &
   All-`F_q` `(x_i, H)`-Saturation Completeness (`Lemmas 4.4 & 6.3`, `Lemma 4.5`,
   `Theorems 4.1 & 6.2`):**
   - Proves the `[BBL23-E3]` zero-weight premature-halt witness (`bbl23_e3_zero_weight_premature_halt`)
     and the `[BBL23-E1]` `0 ≠ 2` potential-equality counterexample on
     `{[1 + x y, 1], [1 + y + x y, 1]}` (`bbl23_e1_potential_equality_fails_zero_ne_two`) paired
     with the repaired `≤` inequality (`bbl23_e1_repaired_potential_le`).
   - Proves constructive all-`F_q` `(x_i, H)`-saturation (`wpcN_saturate_coord`,
     `wpcN_saturate_hBool_syntactic`), multi-variable prefix elimination (`wpcN_saturate_prefix`,
     `Lemma 4.5` with `[BBL23-E4]` `addContext`), and unconditional MaxSAT completeness over all
     finite fields `Fq` (`wpcN_boolCoord_complete`, `wpcN_hBool_complete`, `wpcN_hTwin_complete`,
     `wpcN_f2_empty_complete`, and `wpcN_general_complete`).
3. **Step-Derivability Independence (`[BBL23-E7]`) & the `sum`-Only `q = 2` Completeness Dichotomy
   (`[P2-BBL23-Fq]`):**
   - Proves `split`-only `wPC_{F_q, N}` is incomplete over every finite field `Fq`
     (`wpcN_splitOnly_not_complete`), and `sum`-only `wPC_{F_2, N}` cannot derive `[x y, 1]` from
     `{[x, 1]}` (`wpcN_f2_sumOnly_cannot_derive_xy`), yet 2-step Boolean-uncrossing `sum`-only
     `wPC_{F_q, N}` IS `100%` MaxSAT-complete whenever `|Fq| = 2` (`wpcN_f2_sumOnly_complete`,
     `wpcN_card_eq_two_sumOnly_complete`).
   - Proves that for **every finite field `Fq` of order `q ≥ 3`**, `sum`-only `wPC_{F_q, N}` is
     **NOT** MaxSAT-complete (`wpcN_fq_ge3_sumOnly_not_complete`, plus `[x + 1, 1]` for odd `q ≥ 3`
     in `wpcN_fq_odd_sumOnly_x_add_one_counterexample`), yielding the exact all-field equivalence
     `SumOnlyMaxSATComplete Fq ↔ Fintype.card Fq = 2`
     (`bbl23_sumOnly_maxsat_complete_iff_card_eq_two`).
-/

namespace PNP.BBL23WeightedPCMaxSATCompletenessCore

open MvPolynomial
open PNP.BBL23WeightedPolynomialCalculusCore

noncomputable section

private theorem perm_by_count {α : Type} {l₁ l₂ : List α}
    (h : ∀ [DecidableEq α] (x : α), l₁.count x = l₂.count x) : l₁.Perm l₂ := by
  classical
  exact List.perm_iff_count.mpr h

/-- Every finite field `Fq` has cardinality at least `2` (`0 ≠ 1`). -/
theorem two_le_card_field (Fq : Type) [Field Fq] [Fintype Fq] : 2 ≤ Fintype.card Fq :=
  Fintype.one_lt_card

/-! ## Section 1: `BoolCoordSystem` & All-`F_q` Variable-Dependence Equivalences (`[BBL23-E6]`) -/

/-- Canonical embedding of Boolean vectors `Fin n → Bool` into `{0, 1}^n ⊆ (Fin n → Fq)`. -/
def boolEmbed {Fq : Type} [CommRing Fq] {n : Nat} (b : Fin n → Bool) : Fin n → Fq :=
  fun i => if b i then 1 else 0

/-- Every `boolEmbed b` satisfies `H_bool Fq (Fin n)`. -/
theorem hCompat_boolEmbed {Fq : Type} [Field Fq] {n : Nat} (b : Fin n → Bool) :
    HCompat (H_bool Fq (Fin n)) (boolEmbed b) := by
  rw [hCompat_hBool_iff]
  intro i
  dsimp only [boolEmbed]
  cases b i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Over any field `Fq`, `HCompat (H_bool Fq (Fin n)) α` holds iff `α = boolEmbed b` for some
Boolean assignment `b : Fin n → Bool`. -/
theorem hCompat_hBool_fin_iff {Fq : Type} [Field Fq] {n : Nat} (α : Fin n → Fq) :
    HCompat (H_bool Fq (Fin n)) α ↔ ∃ b : Fin n → Bool, α = boolEmbed b := by
  rw [hCompat_hBool_iff]
  constructor
  · intro h
    classical
    refine ⟨fun i => decide (α i = 1), funext fun i => ?_⟩
    rcases h i with h0 | h1
    · have hne : (0 : Fq) ≠ 1 := zero_ne_one
      simp [boolEmbed, h0, hne]
    · simp [boolEmbed, h1]
  · rintro ⟨b, rfl⟩
    exact (hCompat_hBool_iff _).mp (hCompat_boolEmbed b)

/-- Unified Boolean coordinate presentation for a hard constraint set `H ⊆ Fq[σ]` whose compatible
assignments are parametrized by the Boolean hypercube `Fin n → Bool`. -/
structure BoolCoordSystem (Fq : Type) [Field Fq] (σ : Type) (n : Nat) where
  -- Underlying hard polynomial constraint set `H`.
  H : Set (MvPolynomial σ Fq)
  -- Embedding from Boolean truth assignments `Fin n → Bool` to `H`-compatible field assignments.
  embed : (Fin n → Bool) → (σ → Fq)
  -- Coordinate indicator polynomial for coordinate `i : Fin n` (`1` when `b i = true`, `0` else).
  coordPoly : Fin n → MvPolynomial σ Fq
  -- Every embedded Boolean vector is `H`-compatible.
  embed_compat : ∀ b : Fin n → Bool, HCompat H (embed b)
  -- Every `H`-compatible assignment arises from some Boolean vector `b : Fin n → Bool`.
  compat_iff : ∀ α : σ → Fq, HCompat H α ↔ ∃ b : Fin n → Bool, α = embed b
  -- Evaluating `coordPoly i` at `embed b` recovers the `{0, 1}` value of `b i`.
  eval_coordPoly : ∀ (b : Fin n → Bool) (i : Fin n),
    MvPolynomial.eval (embed b) (coordPoly i) = if b i then 1 else 0

/-- Every `BoolCoordSystem` has at least one `H`-compatible assignment (`embed (fun _ => false)`). -/
theorem BoolCoordSystem.exists_hCompat {Fq σ : Type} [Field Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) : ∃ α : σ → Fq, HCompat sys.H α :=
  ⟨sys.embed (fun _ => false), sys.embed_compat _⟩

/-- `BoolCoordSystem` instance for standard Boolean axioms `H_bool Fq (Fin n)` over any field `Fq`. -/
def boolCoord_hBool (Fq : Type) [Field Fq] (n : Nat) : BoolCoordSystem Fq (Fin n) n where
  H := H_bool Fq (Fin n)
  embed := boolEmbed
  coordPoly := MvPolynomial.X
  embed_compat := hCompat_boolEmbed
  compat_iff := hCompat_hBool_fin_iff
  eval_coordPoly := fun b i => by simp [boolEmbed]

/-- `BoolCoordSystem` instance for twin-variable Boolean axioms `H_twin Fq n` over any field `Fq`. -/
def boolCoord_hTwin (Fq : Type) [Field Fq] (n : Nat) : BoolCoordSystem Fq (TwinVar n) n where
  H := H_twin Fq n
  embed := twinAssign
  coordPoly := fun i => MvPolynomial.X (i, true)
  embed_compat := hCompat_twinAssign
  compat_iff := hCompat_hTwin_iff
  eval_coordPoly := fun b i => by simp [twinAssign]

/-- `BoolCoordSystem` instance for empty hard constraints `H = ∅` over `ZMod 2` (`Section 4`). -/
def boolCoord_f2_empty (n : Nat) : BoolCoordSystem (ZMod 2) (Fin n) n where
  H := ∅
  embed := boolEmbed
  coordPoly := MvPolynomial.X
  embed_compat := fun b => hCompat_empty (boolEmbed b)
  compat_iff := fun α => by
    constructor
    · intro _
      refine ⟨fun i => decide (α i = 1), funext fun i => ?_⟩
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 (α i) with h0 | h1
      · simp [boolEmbed, h0]
      · simp [boolEmbed, h1]
    · intro _
      exact hCompat_empty α
  eval_coordPoly := fun b i => by simp [boolEmbed]

/-- Semantic independence of `f : MvPolynomial σ Fq` from coordinate `i : Fin n` modulo `sys.H`:
flipping `b i` leaves `eval (sys.embed b) f` invariant across the Boolean hypercube. -/
def IndepOfCoord {Fq σ : Type} [Field Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (i : Fin n) (f : MvPolynomial σ Fq) : Prop :=
  ∀ (b : Fin n → Bool) (v : Bool),
    MvPolynomial.eval (sys.embed (Function.update b i v)) f = MvPolynomial.eval (sys.embed b) f

/-- Equivalent `false = true` characterization of `IndepOfCoord`. -/
theorem indepOfCoord_iff_false_eq_true {Fq σ : Type} [Field Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (i : Fin n) (f : MvPolynomial σ Fq) :
    IndepOfCoord sys i f ↔
      ∀ b : Fin n → Bool,
        MvPolynomial.eval (sys.embed (Function.update b i false)) f =
          MvPolynomial.eval (sys.embed (Function.update b i true)) f := by
  constructor
  · intro h b
    rw [h b false, h b true]
  · intro h b v
    have hself : Function.update b i (b i) = b := Function.update_eq_self i b
    cases hb : b i <;> cases v
    · rw [← hb, hself]
    · rw [← h b, ← hb, hself]
    · rw [h b, ← hb, hself]
    · rw [← hb, hself]

/-- Substitution setting variable `X i ↦ 0` (`f_{x_i = 0}`) on `MvPolynomial (Fin n) Fq`. -/
def restrictVar0 {Fq : Type} [CommRing Fq] {n : Nat} (i : Fin n)
    (f : MvPolynomial (Fin n) Fq) : MvPolynomial (Fin n) Fq :=
  MvPolynomial.bind₁ (fun j : Fin n => if j = i then 0 else MvPolynomial.X j) f

/-- Substitution setting variable `X i ↦ 1` (`f_{x_i = 1}`) on `MvPolynomial (Fin n) Fq`. -/
def restrictVar1 {Fq : Type} [CommRing Fq] {n : Nat} (i : Fin n)
    (f : MvPolynomial (Fin n) Fq) : MvPolynomial (Fin n) Fq :=
  MvPolynomial.bind₁ (fun j : Fin n => if j = i then 1 else MvPolynomial.X j) f

/-- Evaluating `MvPolynomial.bind₁ g f` at `α` composes `eval α ∘ g`. -/
private theorem eval_bind₁_eq {Fq σ τ : Type} [CommRing Fq]
    (g : σ → MvPolynomial τ Fq) (f : MvPolynomial σ Fq) (α : τ → Fq) :
    MvPolynomial.eval α (MvPolynomial.bind₁ g f) =
      MvPolynomial.eval (fun j => MvPolynomial.eval α (g j)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p j ihp => simp [ihp]

/-- Evaluating `restrictVar0 i f` at `α` equals evaluating `f` at `Function.update α i 0`. -/
@[simp] theorem eval_restrictVar0 {Fq : Type} [CommRing Fq] {n : Nat}
    (i : Fin n) (f : MvPolynomial (Fin n) Fq) (α : Fin n → Fq) :
    MvPolynomial.eval α (restrictVar0 i f) = MvPolynomial.eval (Function.update α i 0) f := by
  dsimp only [restrictVar0]
  rw [eval_bind₁_eq]
  have hfun : (fun j : Fin n => MvPolynomial.eval α (if j = i then 0 else MvPolynomial.X j)) =
      Function.update α i 0 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hfun]

/-- Evaluating `restrictVar1 i f` at `α` equals evaluating `f` at `Function.update α i 1`. -/
@[simp] theorem eval_restrictVar1 {Fq : Type} [CommRing Fq] {n : Nat}
    (i : Fin n) (f : MvPolynomial (Fin n) Fq) (α : Fin n → Fq) :
    MvPolynomial.eval α (restrictVar1 i f) = MvPolynomial.eval (Function.update α i 1) f := by
  dsimp only [restrictVar1]
  rw [eval_bind₁_eq]
  have hfun : (fun j : Fin n => MvPolynomial.eval α (if j = i then 1 else MvPolynomial.X j)) =
      Function.update α i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hfun]

/-- `restrictVar0 i f` contains no syntactic occurrence of variable `i` (`i ∉ (restrictVar0 i f).vars`). -/
theorem not_mem_vars_restrictVar0 {Fq : Type} [CommRing Fq] [Nontrivial Fq] {n : Nat}
    (i : Fin n) (f : MvPolynomial (Fin n) Fq) :
    i ∉ (restrictVar0 i f).vars := by
  classical
  dsimp only [restrictVar0]
  intro hmem
  have hsub := MvPolynomial.vars_bind₁
    (fun j : Fin n => if j = i then (0 : MvPolynomial (Fin n) Fq) else MvPolynomial.X j) f hmem
  rw [Finset.mem_biUnion] at hsub
  rcases hsub with ⟨j, _, hj⟩
  by_cases hji : j = i
  · subst hji; simp at hj
  · simp only [hji, ↓reduceIte, MvPolynomial.vars_X, Finset.mem_singleton] at hj
    exact hji hj.symm

/-- `restrictVar1 i f` contains no syntactic occurrence of variable `i` (`i ∉ (restrictVar1 i f).vars`). -/
theorem not_mem_vars_restrictVar1 {Fq : Type} [CommRing Fq] [Nontrivial Fq] {n : Nat}
    (i : Fin n) (f : MvPolynomial (Fin n) Fq) :
    i ∉ (restrictVar1 i f).vars := by
  classical
  dsimp only [restrictVar1]
  intro hmem
  have hsub := MvPolynomial.vars_bind₁
    (fun j : Fin n => if j = i then (1 : MvPolynomial (Fin n) Fq) else MvPolynomial.X j) f hmem
  rw [Finset.mem_biUnion] at hsub
  rcases hsub with ⟨j, _, hj⟩
  by_cases hji : j = i
  · subst hji; simp at hj
  · simp only [hji, ↓reduceIte, MvPolynomial.vars_X, Finset.mem_singleton] at hj
    exact hji hj.symm

/-- Any polynomial `g` with `i ∉ g.vars` evaluates identically under `Function.update α i v`. -/
theorem eval_update_of_not_mem_vars {Fq : Type} [CommRing Fq] {n : Nat}
    {i : Fin n} {g : MvPolynomial (Fin n) Fq} (hi : i ∉ g.vars)
    (α : Fin n → Fq) (v : Fq) :
    MvPolynomial.eval (Function.update α i v) g = MvPolynomial.eval α g := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hjv : j ∈ g.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨d, hd, hj⟩
  have hji : j ≠ i := fun h => hi (h ▸ hjv)
  simp [hji]

/-- Multilinear Shannon decomposition modulo `H_bool Fq (Fin n)` over every field `Fq`:
`f ≡_{H_bool} (1 - X i) * f_{x_i=0} + X i * f_{x_i=1}`. -/
theorem hEquiv_hBool_multilinear_decomp {Fq : Type} [Field Fq] {n : Nat}
    (i : Fin n) (f : MvPolynomial (Fin n) Fq) :
    HEquiv (H_bool Fq (Fin n)) f
      ((1 - MvPolynomial.X i) * restrictVar0 i f + MvPolynomial.X i * restrictVar1 i f) := by
  intro α hα
  have h01 := (hCompat_hBool_iff α).mp hα i
  simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_X,
    eval_restrictVar0, eval_restrictVar1]
  rcases h01 with h0 | h1
  · have hup : Function.update α i 0 = α := by
      ext j; by_cases hj : j = i <;> simp [hj, h0]
    rw [h0, hup]; ring
  · have hup : Function.update α i 1 = α := by
      ext j; by_cases hj : j = i <;> simp [hj, h1]
    rw [h1, hup]; ring

/-- Updating an `H_bool`-compatible assignment at `i` with `0` or `1` preserves `H_bool`-compatibility. -/
theorem hCompat_hBool_update_zero_one {Fq : Type} [Field Fq] {n : Nat}
    {α : Fin n → Fq} (hα : HCompat (H_bool Fq (Fin n)) α) (i : Fin n) :
    HCompat (H_bool Fq (Fin n)) (Function.update α i 0) ∧
      HCompat (H_bool Fq (Fin n)) (Function.update α i 1) := by
  have hall := (hCompat_hBool_iff α).mp hα
  refine ⟨(hCompat_hBool_iff _).mpr fun j => ?_, (hCompat_hBool_iff _).mpr fun j => ?_⟩
  · by_cases hj : j = i
    · subst hj; simp
    · simpa [hj] using hall j
  · by_cases hj : j = i
    · subst hj; simp
    · simpa [hj] using hall j

/-- **`[BBL23-E6]` Complete 6-Way All-`F_q` Variable-Dependence Equivalence
(`bbl23_e6_indep_equivalences`):**
Over EVERY finite field `Fq` (`q ≥ 2`), the following six conditions on `f ∈ Fq[x_0, ..., x_{n-1}]`
and coordinate `i : Fin n` are mutually equivalent modulo `H_bool Fq (Fin n)`:
1. Semantic coordinate independence `IndepOfCoord (boolCoord_hBool Fq n) i f`.
2. Existence of a syntactically `x_i`-free representative `g` (`i ∉ g.vars`) with `f ≡_{H_bool} g`.
3. `f_{x_i=0} ≡_{H_bool} f_{x_i=1}`.
4. `f ≡_{H_bool} f_{x_i=0} ∧ f ≡_{H_bool} f_{x_i=1}`.
5. Vanishing multilinear `X i`-slope `f_{x_i=1} - f_{x_i=0} ≡_{H_bool} 0`.
6. The repaired all-`F_q` multiplicative identity
   `f ≡_{H_bool} f^{|Fq| - 2} * f_{x_i=0} * f_{x_i=1}` (which reduces at `|Fq| = 2` to
   `f ≡_{H_bool} f_{x_i=0} * f_{x_i=1}`). -/
theorem bbl23_e6_indep_equivalences {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (i : Fin n) (f : MvPolynomial (Fin n) Fq) :
    (IndepOfCoord (boolCoord_hBool Fq n) i f ↔
      (∃ g : MvPolynomial (Fin n) Fq, i ∉ g.vars ∧ HEquiv (H_bool Fq (Fin n)) f g)) ∧
    (IndepOfCoord (boolCoord_hBool Fq n) i f ↔
      HEquiv (H_bool Fq (Fin n)) (restrictVar0 i f) (restrictVar1 i f)) ∧
    (IndepOfCoord (boolCoord_hBool Fq n) i f ↔
      (HEquiv (H_bool Fq (Fin n)) f (restrictVar0 i f) ∧
        HEquiv (H_bool Fq (Fin n)) f (restrictVar1 i f))) ∧
    (IndepOfCoord (boolCoord_hBool Fq n) i f ↔
      HEquiv (H_bool Fq (Fin n)) (restrictVar1 i f - restrictVar0 i f) 0) ∧
    (IndepOfCoord (boolCoord_hBool Fq n) i f ↔
      HEquiv (H_bool Fq (Fin n)) f
        (f ^ (Fintype.card Fq - 2) * restrictVar0 i f * restrictVar1 i f)) := by
  have hcard2 : 2 ≤ Fintype.card Fq := two_le_card_field Fq
  have h_embed_up0 : ∀ b : Fin n → Bool,
      Function.update (boolEmbed (Fq := Fq) b) i 0 = boolEmbed (Function.update b i false) := by
    intro b; ext j; by_cases hj : j = i <;> simp [boolEmbed, hj]
  have h_embed_up1 : ∀ b : Fin n → Bool,
      Function.update (boolEmbed (Fq := Fq) b) i 1 = boolEmbed (Function.update b i true) := by
    intro b; ext j; by_cases hj : j = i <;> simp [boolEmbed, hj]
  -- Equivalence 1 <-> 3 first
  have h13 : IndepOfCoord (boolCoord_hBool Fq n) i f ↔
      HEquiv (H_bool Fq (Fin n)) (restrictVar0 i f) (restrictVar1 i f) := by
    rw [indepOfCoord_iff_false_eq_true]
    constructor
    · intro hind α hα
      obtain ⟨b, rfl⟩ := (hCompat_hBool_fin_iff α).mp hα
      rw [eval_restrictVar0, eval_restrictVar1, h_embed_up0, h_embed_up1]
      exact hind b
    · intro heq b
      have h := heq (boolEmbed b) (hCompat_boolEmbed b)
      rwa [eval_restrictVar0, eval_restrictVar1, h_embed_up0, h_embed_up1] at h
  -- Equivalence 1 <-> 4
  have h14 : IndepOfCoord (boolCoord_hBool Fq n) i f ↔
      (HEquiv (H_bool Fq (Fin n)) f (restrictVar0 i f) ∧
        HEquiv (H_bool Fq (Fin n)) f (restrictVar1 i f)) := by
    constructor
    · intro hind
      refine ⟨fun α hα => ?_, fun α hα => ?_⟩
      · obtain ⟨b, rfl⟩ := (hCompat_hBool_fin_iff α).mp hα
        rw [eval_restrictVar0, h_embed_up0]
        exact (hind b false).symm
      · obtain ⟨b, rfl⟩ := (hCompat_hBool_fin_iff α).mp hα
        rw [eval_restrictVar1, h_embed_up1]
        exact (hind b true).symm
    · rintro ⟨hf0, hf1⟩
      exact h13.mpr (hf0.symm.trans hf1)
  -- Equivalence 1 <-> 2
  have h12 : IndepOfCoord (boolCoord_hBool Fq n) i f ↔
      (∃ g : MvPolynomial (Fin n) Fq, i ∉ g.vars ∧ HEquiv (H_bool Fq (Fin n)) f g) := by
    constructor
    · intro hind
      exact ⟨restrictVar0 i f, not_mem_vars_restrictVar0 i f, (h14.mp hind).1⟩
    · rintro ⟨g, hng, hfg⟩
      rw [indepOfCoord_iff_false_eq_true]
      intro b
      have hbf : HCompat (H_bool Fq (Fin n)) (boolEmbed (Function.update b i false)) :=
        hCompat_boolEmbed _
      have hbt : HCompat (H_bool Fq (Fin n)) (boolEmbed (Function.update b i true)) :=
        hCompat_boolEmbed _
      dsimp only [boolCoord_hBool]
      rw [hfg _ hbf, hfg _ hbt, ← h_embed_up0, ← h_embed_up1,
        eval_update_of_not_mem_vars hng, eval_update_of_not_mem_vars hng]
  -- Equivalence 3 <-> 5
  have h15 : IndepOfCoord (boolCoord_hBool Fq n) i f ↔
      HEquiv (H_bool Fq (Fin n)) (restrictVar1 i f - restrictVar0 i f) 0 := by
    rw [h13]
    constructor
    · intro h α hα
      simp only [map_sub, map_zero, h α hα, sub_self]
    · intro h α hα
      have hs := h α hα
      simp only [map_sub, map_zero] at hs
      exact (sub_eq_zero.mp hs).symm
  -- Equivalence 1 <-> 6 (the repaired all-F_q multiplicative identity!)
  have h16 : IndepOfCoord (boolCoord_hBool Fq n) i f ↔
      HEquiv (H_bool Fq (Fin n)) f
        (f ^ (Fintype.card Fq - 2) * restrictVar0 i f * restrictVar1 i f) := by
    constructor
    · intro hind α hα
      obtain ⟨hf0, hf1⟩ := h14.mp hind
      simp only [map_mul, map_pow, ← hf0 α hα, ← hf1 α hα]
      set v := MvPolynomial.eval α f
      have hexp : v ^ (Fintype.card Fq - 2) * v * v = v ^ Fintype.card Fq := by
        calc v ^ (Fintype.card Fq - 2) * v * v
            = v ^ ((Fintype.card Fq - 2) + 2) := by
              rw [← pow_succ, ← pow_succ]
          _ = v ^ Fintype.card Fq := by congr 1; omega
      rw [hexp, FiniteField.pow_card v]
    · intro hmult
      rw [h13]
      intro α hα
      obtain ⟨hα0, hα1⟩ := hCompat_hBool_update_zero_one hα i
      set a := MvPolynomial.eval (Function.update α i 0) f
      set b := MvPolynomial.eval (Function.update α i 1) f
      have hev00 : MvPolynomial.eval (Function.update α i 0) (restrictVar0 i f) = a := by
        simp [a]
      have hev01 : MvPolynomial.eval (Function.update α i 0) (restrictVar1 i f) = b := by
        simp [b]
      have hev10 : MvPolynomial.eval (Function.update α i 1) (restrictVar0 i f) = a := by
        simp [a]
      have hev11 : MvPolynomial.eval (Function.update α i 1) (restrictVar1 i f) = b := by
        simp [b]
      have eqA : a = a ^ (Fintype.card Fq - 2) * a * b := by
        have h0 := hmult (Function.update α i 0) hα0
        simpa only [map_mul, map_pow, hev00, hev01] using h0
      have eqB : b = b ^ (Fintype.card Fq - 2) * a * b := by
        have h1 := hmult (Function.update α i 1) hα1
        simpa only [map_mul, map_pow, hev10, hev11] using h1
      simp only [eval_restrictVar0, eval_restrictVar1]
      change a = b
      by_cases ha : a = 0
      · have hb0 : b = 0 := by rw [eqB, ha, mul_zero, zero_mul]
        rw [ha, hb0]
      · have hpow_a : a ^ (Fintype.card Fq - 2) * a = 1 := by
          have hexp : a ^ (Fintype.card Fq - 2) * a = a ^ (Fintype.card Fq - 1) := by
            rw [← pow_succ]; congr 1; omega
          rw [hexp, FiniteField.pow_card_sub_one_eq_one a ha]
        calc a = (a ^ (Fintype.card Fq - 2) * a) * b := eqA
          _ = 1 * b := by rw [hpow_a]
          _ = b := one_mul b
  exact ⟨h12, h13, h14, h15, h16⟩

/-- **`[BBL23-E6]` `ZMod 3` Counterexample to Unadjusted `f ≡_H f_{x=0} * f_{x=1}`
(`bbl23_e6_f3_naive_product_formula_false`):**
Over `ZMod 3` (`q = 3`), the constant polynomial `f = 2` on `Fin 1` is independent of variable `0`
(`0 ∉ f.vars`), yet `f ≢_{H_bool} f_{x_0=0} * f_{x_0=1}` (`2 ≠ 2 * 2 = 1` in `ZMod 3`), whereas the
repaired `f^{q-2} * f_{x_0=0} * f_{x_0=1}` evaluates to `2^1 * 2 * 2 = 8 = 2`! -/
theorem bbl23_e6_f3_naive_product_formula_false :
    let f : MvPolynomial (Fin 1) (ZMod 3) := MvPolynomial.C 2
    (0 : Fin 1) ∉ f.vars ∧
      IndepOfCoord (boolCoord_hBool (ZMod 3) 1) 0 f ∧
      ¬ HEquiv (H_bool (ZMod 3) (Fin 1)) f (restrictVar0 0 f * restrictVar1 0 f) ∧
      HEquiv (H_bool (ZMod 3) (Fin 1)) f
        (f ^ (Fintype.card (ZMod 3) - 2) * restrictVar0 0 f * restrictVar1 0 f) := by
  dsimp only
  have hnovar : (0 : Fin 1) ∉ (MvPolynomial.C (2 : ZMod 3) : MvPolynomial (Fin 1) (ZMod 3)).vars := by
    simp
  have hind : IndepOfCoord (boolCoord_hBool (ZMod 3) 1) 0 (MvPolynomial.C 2) := by
    intro b v; simp
  have hnot : ¬ HEquiv (H_bool (ZMod 3) (Fin 1)) (MvPolynomial.C 2)
      (restrictVar0 0 (MvPolynomial.C 2) * restrictVar1 0 (MvPolynomial.C 2)) := by
    intro h
    have h0 := h (boolEmbed (fun _ => false)) (hCompat_boolEmbed _)
    simp only [map_mul, eval_restrictVar0, eval_restrictVar1, MvPolynomial.eval_C] at h0
    revert h0; decide
  have hrep := ((bbl23_e6_indep_equivalences (Fq := ZMod 3) (n := 1) 0 (MvPolynomial.C 2)).2.2.2.2).mp hind
  exact ⟨hnovar, hind, hnot, hrep⟩

/-! ## Section 2: `[BBL23-E3]`, `[BBL23-E1]`, & All-`F_q` `(x_i, H)`-Saturation Completeness -/

/-- **`[BBL23-E3]` Zero-Weight Premature-Halt Witness (`bbl23_e3_zero_weight_premature_halt`):**
In `S = [⟨X 0, 0⟩, ⟨X 0 + 1, 0⟩]` over any finite field `Fq`, BOTH items genuinely depend on
coordinate `0`, yet every item has weight `0`, demonstrating why `(0-fold)` stripping of zero-weight
items is mandatory before extracting a positive-weight saturation pivot `w > 0`. -/
theorem bbl23_e3_zero_weight_premature_halt (Fq : Type) [Field Fq] :
    let S : List (WPoly Fq (Fin 1)) := [⟨MvPolynomial.X 0, 0⟩, ⟨MvPolynomial.X 0 + 1, 0⟩]
    AllNonnegWeights S ∧
      (∀ p ∈ S, p.weight = 0) ∧
      (∀ p ∈ S, ¬ IndepOfCoord (boolCoord_hBool Fq 1) 0 p.poly) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact (allNonnegWeights_cons _ _).mpr ⟨le_rfl,
      (allNonnegWeights_cons _ []).mpr ⟨le_rfl, allNonnegWeights_nil⟩⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · intro p hp hind
    have hft := (indepOfCoord_iff_false_eq_true (boolCoord_hBool Fq 1) 0 p.poly).mp hind
      (fun _ => false)
    have hup_f : Function.update (fun _ : Fin 1 => false) 0 false = (fun _ => false) := by
      ext j; rw [Subsingleton.elim j 0]; rfl
    have hup_t : Function.update (fun _ : Fin 1 => false) 0 true = (fun _ => true) := by
      ext j; rw [Subsingleton.elim j 0]; rfl
    rw [hup_f, hup_t] at hft
    dsimp only [boolCoord_hBool] at hft
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [MvPolynomial.eval_X, boolEmbed] at hft
      exact zero_ne_one hft
    · simp [boolEmbed] at hft

/-- **`[BBL23-E1]` Potential Equality Failure (`0 ≠ 2`) on `{[1 + x y, 1], [1 + y + x y, 1]}`
(`bbl23_e1_potential_equality_fails_zero_ne_two`):**
Applying `wpcN_f2_sum2` to `S_pos = [⟨1 + x y, 1⟩, ⟨1 + y + x y, 1⟩]` over `ZMod 2` modulo
`H_bool (ZMod 2) (Fin 2)` produces `[y, 1], [1 + y, 2]`, BOTH of which are independent of `x = X 0`
(leaving `S_next_pos = []`). At `α = (0, 0)`, extracting `h = y` gives
`costAssignNat α S_next_pos + costAssignNat α [⟨y, 1⟩] = 0 ≠ 2 = costAssignNat α S_pos`. -/
theorem bbl23_e1_potential_equality_fails_zero_ne_two :
    let H := H_bool (ZMod 2) (Fin 2)
    let x : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
    let S_pos : List (WPoly (ZMod 2) (Fin 2)) := [⟨1 + x * y, 1⟩, ⟨1 + y + x * y, 1⟩]
    let S_next_neg : List (WPoly (ZMod 2) (Fin 2)) := [⟨1 + y, 2⟩]
    let S_next_pos : List (WPoly (ZMod 2) (Fin 2)) := []
    let α₀ : Fin 2 → ZMod 2 := fun _ => 0
    Nonempty (WPCNDeriv H S_pos (S_next_neg ++ S_next_pos ++ [⟨y, 1⟩])) ∧
      IndepOfCoord (boolCoord_hBool (ZMod 2) 2) 0 y ∧
      IndepOfCoord (boolCoord_hBool (ZMod 2) 2) 0 (1 + y) ∧
      HCompat H α₀ ∧
      costAssignNat α₀ S_next_pos + costAssignNat α₀ [⟨y, 1⟩] = 0 ∧
      costAssignNat α₀ S_pos = 2 ∧
      costAssignNat α₀ S_next_pos + costAssignNat α₀ [⟨y, 1⟩] ≠ costAssignNat α₀ S_pos := by
  dsimp only
  let H := H_bool (ZMod 2) (Fin 2)
  let x : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  have h2 : (0 : Int) ≤ 2 := Int.zero_le_ofNat 2
  have heq_sum : HEquiv H ((1 + x * y) + (1 + y + x * y)) y := by
    intro α _
    dsimp only [x, y]
    simp only [map_add, map_mul, map_one, MvPolynomial.eval_X]
    generalize α 0 = a0; generalize α 1 = a1
    revert a0 a1; decide
  have heq_prod : HEquiv H ((1 + x * y) * (1 + y + x * y)) (1 + y) := by
    intro α hα
    obtain ⟨b, rfl⟩ := (hCompat_hBool_fin_iff α).mp hα
    dsimp only [x, y]
    simp only [map_add, map_mul, map_one, MvPolynomial.eval_X, boolEmbed]
    generalize b 0 = b0; generalize b 1 = b1
    revert b0 b1; decide
  let ds := wpcN_f2_sum2 H (1 + x * y) (1 + y + x * y) h1 allNonnegWeights_nil
  have hmid1 : AllNonnegWeights ([⟨y, 1⟩, ⟨(1 + x * y) * (1 + y + x * y), 2⟩] :
      List (WPoly (ZMod 2) (Fin 2))) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ []).mpr ⟨h2, allNonnegWeights_nil⟩⟩
  have hp1 : ([⟨y, 1⟩, ⟨(1 + x * y) * (1 + y + x * y), 2⟩] : List (WPoly (ZMod 2) (Fin 2))).Perm
      [⟨(1 + x * y) * (1 + y + x * y), 2⟩, ⟨y, 1⟩] := List.Perm.swap _ _ []
  have hmid2 : AllNonnegWeights ([⟨1 + y, 2⟩, ⟨y, 1⟩] : List (WPoly (ZMod 2) (Fin 2))) :=
    (allNonnegWeights_cons _ _).mpr ⟨h2, (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩⟩
  let d_witness : WPCNDeriv H [⟨1 + x * y, 1⟩, ⟨1 + y + x * y, 1⟩] [⟨1 + y, 2⟩, ⟨y, 1⟩] :=
    ds.append
      (.step ⟨.hEquiv _ y 1 _ heq_sum, ds.rhs_nonneg, hmid1⟩
        (.step ⟨.foldUnfold (.perm hp1), hmid1, hmid1.perm hp1⟩
          (.step ⟨.hEquiv _ (1 + y) 2 _ heq_prod, hmid1.perm hp1, hmid2⟩
            (.refl _ hmid2))))
  have hind_y : IndepOfCoord (boolCoord_hBool (ZMod 2) 2) 0 y := by
    intro b v
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp [boolCoord_hBool, boolEmbed, y, h01]
  have hind_1y : IndepOfCoord (boolCoord_hBool (ZMod 2) 2) 0 (1 + y) := by
    intro b v
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp [boolCoord_hBool, boolEmbed, y, h01]
  have hα0 : HCompat H (fun _ : Fin 2 => (0 : ZMod 2)) := by
    rw [hCompat_hBool_iff]; intro _; exact Or.inl rfl
  have hcost_lhs : costAssignNat (fun _ : Fin 2 => (0 : ZMod 2)) ([] : List (WPoly (ZMod 2) (Fin 2))) +
      costAssignNat (fun _ : Fin 2 => (0 : ZMod 2)) [⟨y, 1⟩] = 0 := by
    dsimp only [costAssignNat, itemCostNat, y]
    simp only [MvPolynomial.eval_X]
    decide
  have hcost_rhs : costAssignNat (fun _ : Fin 2 => (0 : ZMod 2))
      [⟨1 + x * y, 1⟩, ⟨1 + y + x * y, 1⟩] = 2 := by
    dsimp only [costAssignNat, itemCostNat, x, y]
    simp only [map_add, map_mul, map_one, MvPolynomial.eval_X]
    decide
  refine ⟨⟨d_witness⟩, hind_y, hind_1y, hα0, hcost_lhs, hcost_rhs, ?_⟩
  rw [hcost_lhs, hcost_rhs]
  decide

/-- **`[BBL23-E1]` Repaired `≤` Saturation Potential Lemma (`bbl23_e1_repaired_potential_le`):**
Whenever a saturation step derives `S_pos ⊢ S_next_neg ++ S_next_pos ++ [⟨h, w⟩]` in `wPC_{F_q, N}`
(where `S_next_neg` collects any newly `x_i`-independent polynomials absorbed into `S^-`),
`costAssignNat α S_next_pos + costAssignNat α [⟨h, w⟩] ≤ costAssignNat α S_pos` holds on EVERY
`H`-compatible assignment `α` (with strict `<` whenever `costAssignNat α S_next_neg > 0`). -/
theorem bbl23_e1_repaired_potential_le {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {H : Set (MvPolynomial σ Fq)}
    {S_pos S_next_neg S_next_pos : List (WPoly Fq σ)} {h : MvPolynomial σ Fq} {w : Int}
    (hw : 0 ≤ w)
    (d : WPCNDeriv H S_pos (S_next_neg ++ S_next_pos ++ [⟨h, w⟩]))
    {α : σ → Fq} (hα : HCompat H α) :
    costAssignNat α S_next_pos + costAssignNat α [⟨h, w⟩] ≤ costAssignNat α S_pos := by
  have heq := wpcNDeriv_costAssignNat d hα
  rw [costAssignNat_append, costAssignNat_append] at heq
  have _ := hw
  omega

/-- All-`F_q` Fermat `{0, 1}`-Indicator Step in `wPC_{F_q, N}` (`wpcN_to_indicator`):
Over EVERY finite field `Fq` (`q ≥ 2`), `1` `split` step on `g = f^{q-2}` + `hEquiv` + `zeroPolyFold`
converts `[f, w]` (`0 ≤ w`) into its `{0, 1}`-valued Fermat indicator `[f^{q-1}, w]` (`4` steps). -/
def wpcN_to_indicator {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (f : MvPolynomial σ Fq) {w : Int} (hw : 0 ≤ w)
    {rest : List (WPoly Fq σ)} (hrest : AllNonnegWeights rest) :
    WPCNDeriv H (⟨f, w⟩ :: rest) (⟨f ^ (Fintype.card Fq - 1), w⟩ :: rest) := by
  have hcard2 : 2 ≤ Fintype.card Fq := two_le_card_field Fq
  let g := f ^ (Fintype.card Fq - 2)
  have hmul_eq : HEquiv H (f * g) (f ^ (Fintype.card Fq - 1)) := by
    intro α _
    dsimp only [g]
    have hpow : f * f ^ (Fintype.card Fq - 2) = f ^ (Fintype.card Fq - 1) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    rw [hpow]
  have hcomp_zero : HEquiv H (f * (g ^ (Fintype.card Fq - 1) - 1)) 0 := by
    intro α _
    dsimp only [g]
    simp only [map_mul, map_sub, map_pow, map_one, map_zero]
    by_cases hf : MvPolynomial.eval α f = 0
    · simp [hf]
    · have hg : (MvPolynomial.eval α f) ^ (Fintype.card Fq - 2) ≠ 0 := pow_ne_zero _ hf
      rw [FiniteField.pow_card_sub_one_eq_one _ hg, sub_self, mul_zero]
  let T := f * (g ^ (Fintype.card Fq - 1) - 1)
  have hL0 : AllNonnegWeights (⟨f, w⟩ :: rest) := (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩
  have hL1 : AllNonnegWeights (⟨f * g, w⟩ :: ⟨T, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩
  have hp1 : (⟨f * g, w⟩ :: ⟨T, w⟩ :: rest).Perm (⟨T, w⟩ :: ⟨f * g, w⟩ :: rest) :=
    List.Perm.swap _ _ rest
  have hL2 := hL1.perm hp1
  have hL3 : AllNonnegWeights (⟨0, w⟩ :: ⟨f * g, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩
  have hL4 : AllNonnegWeights (⟨f * g, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩
  have hL5 : AllNonnegWeights (⟨f ^ (Fintype.card Fq - 1), w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩
  exact .step ⟨.split f g w rest, hL0, hL1⟩
    (.step ⟨.foldUnfold (.perm hp1), hL1, hL2⟩
      (.step ⟨.hEquiv T 0 w _ hcomp_zero, hL2, hL3⟩
        (.step ⟨.foldUnfold (.zeroPolyFold w _), hL3, hL4⟩
          (.step ⟨.hEquiv (f * g) _ w rest hmul_eq, hL4, hL5⟩
            (.refl _ hL5)))))

/-- Predicate stating that `p : MvPolynomial σ Fq` takes only values `0` or `1` on `HCompat H`. -/
def IsBoolValued {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) (p : MvPolynomial σ Fq) : Prop :=
  ∀ α : σ → Fq, HCompat H α → MvPolynomial.eval α p = 0 ∨ MvPolynomial.eval α p = 1

/-- For every polynomial `f` over a finite field `Fq`, `f^{|Fq| - 1}` is `{0, 1}`-valued on every `H`. -/
theorem isBoolValued_pow_card_sub_one {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (H : Set (MvPolynomial σ Fq)) (f : MvPolynomial σ Fq) :
    IsBoolValued H (f ^ (Fintype.card Fq - 1)) := by
  intro α _
  rw [map_pow, pow_card_sub_one_indicator (MvPolynomial.eval α f)]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Pointwise dominance of `{0, 1}`-valued polynomials on `HCompat H`: `v(α) = 1 → u(α) = 1`. -/
def BoolDominates {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) (u v : MvPolynomial σ Fq) : Prop :=
  ∀ α : σ → Fq, HCompat H α → MvPolynomial.eval α v = 1 → MvPolynomial.eval α u = 1

/-- Unfold a single non-negative item `⟨f, (k : Int)⟩` into `k` unit-weight copies `List.replicate k ⟨f, 1⟩`
using only `(0-fold)` (when `k = 0`, `[BBL23-E3]`) and `(unfold)` (`IsSumOnly` and `IsSplitOnly`). -/
def wpcN_unfold_natWeight {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (f : MvPolynomial σ Fq) (k : Nat)
    {rest : List (WPoly Fq σ)} (hrest : AllNonnegWeights rest) :
    { d : WPCNDeriv H (⟨f, (k : Int)⟩ :: rest) (List.replicate k (⟨f, 1⟩ : WPoly Fq σ) ++ rest) //
      d.toWPCZDeriv.IsSumOnly ∧ d.toWPCZDeriv.IsSplitOnly } := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  induction k with
  | zero =>
      have hL0 : AllNonnegWeights (⟨f, (0 : Int)⟩ :: rest) :=
        (allNonnegWeights_cons _ _).mpr ⟨le_rfl, hrest⟩
      exact ⟨.step ⟨.foldUnfold (.zeroWeightFold f rest), hL0, hrest⟩ (.refl rest hrest),
        ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | succ m ih =>
      obtain ⟨d_sub, hsum_sub, hspl_sub⟩ := ih
      have hm_nn : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
      have hsucc_nn : (0 : Int) ≤ ((m + 1 : Nat) : Int) := Int.natCast_nonneg (m + 1)
      have hcast : ((m + 1 : Nat) : Int) = 1 + (m : Int) := by push_cast; omega
      have hL0 : AllNonnegWeights (⟨f, ((m + 1 : Nat) : Int)⟩ :: rest) :=
        (allNonnegWeights_cons _ _).mpr ⟨hsucc_nn, hrest⟩
      have hL1 : AllNonnegWeights (⟨f, 1⟩ :: ⟨f, (m : Int)⟩ :: rest) :=
        (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨hm_nn, hrest⟩⟩
      have hrep_nn : AllNonnegWeights (List.replicate m (⟨f, 1⟩ : WPoly Fq σ) ++ rest) :=
        d_sub.rhs_nonneg
      have hp_f : (⟨f, 1⟩ :: ⟨f, (m : Int)⟩ :: rest).Perm
          ((⟨f, (m : Int)⟩ :: rest) ++ [⟨f, 1⟩]) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      let d_lifted := d_sub.addContext [⟨f, 1⟩]
        ((allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩)
      have hp_b : ((List.replicate m (⟨f, 1⟩ : WPoly Fq σ) ++ rest) ++
          ([⟨f, 1⟩] : List (WPoly Fq σ))).Perm
          (⟨f, 1⟩ :: (List.replicate m (⟨f, 1⟩ : WPoly Fq σ) ++ rest)) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      have hfin_nn : AllNonnegWeights
          (⟨f, 1⟩ :: (List.replicate m (⟨f, 1⟩ : WPoly Fq σ) ++ rest)) :=
        (allNonnegWeights_cons _ _).mpr ⟨h1, hrep_nn⟩
      have hunf_st : FoldUnfoldStep (⟨f, ((m + 1 : Nat) : Int)⟩ :: rest)
          (⟨f, 1⟩ :: ⟨f, (m : Int)⟩ :: rest) := by
        rw [hcast]
        exact FoldUnfoldStep.unfold f 1 (m : Int) rest
      let d_tot : WPCNDeriv H (⟨f, ((m + 1 : Nat) : Int)⟩ :: rest)
          (List.replicate (m + 1) (⟨f, 1⟩ : WPoly Fq σ) ++ rest) :=
        (WPCNDeriv.step ⟨.foldUnfold hunf_st, hL0, hL1⟩
          (.step ⟨.foldUnfold (.perm hp_f), hL1, hL1.perm hp_f⟩ d_lifted)).append
          (WPCNDeriv.step ⟨.foldUnfold (.perm hp_b), d_lifted.rhs_nonneg, hfin_nn⟩
            (.refl _ hfin_nn))
      refine ⟨d_tot, ?_, ?_⟩
      · dsimp only [d_tot, d_lifted]
        rw [WPCNDeriv.toWPCZDeriv_append]
        refine WPCZDeriv.isSumOnly_append ?_ ⟨trivial, trivial⟩
        refine ⟨trivial, trivial, ?_⟩
        rw [WPCNDeriv.toWPCZDeriv_addContext]
        exact WPCZDeriv.isSumOnly_addContext _ hsum_sub
      · dsimp only [d_tot, d_lifted]
        rw [WPCNDeriv.toWPCZDeriv_append]
        refine WPCZDeriv.isSplitOnly_append ?_ ⟨trivial, trivial⟩
        refine ⟨trivial, trivial, ?_⟩
        rw [WPCNDeriv.toWPCZDeriv_addContext]
        exact WPCZDeriv.isSplitOnly_addContext _ hspl_sub

/-- Unit-weight polynomial list obtained by stripping `w = 0` (`[BBL23-E3]`) and replicating each
`w > 0` item `w.toNat` times. -/
def flattenPolys {Fq σ : Type} [CommRing Fq] : List (WPoly Fq σ) → List (MvPolynomial σ Fq)
  | [] => []
  | item :: rest => List.replicate item.weight.toNat item.poly ++ flattenPolys rest

/-- Unit-weight `WPoly` encoding `[⟨p, 1⟩ : p ∈ ps]` defined by structural recursion. -/
@[reducible] def unitWPolys {Fq σ : Type} [CommRing Fq] : List (MvPolynomial σ Fq) → List (WPoly Fq σ)
  | [] => []
  | p :: ps => ⟨p, 1⟩ :: unitWPolys ps

/-- `unitWPolys` distributes over list concatenation. -/
@[simp] theorem unitWPolys_append {Fq σ : Type} [CommRing Fq]
    (xs ys : List (MvPolynomial σ Fq)) :
    unitWPolys (xs ++ ys) = unitWPolys xs ++ unitWPolys ys := by
  induction xs with
  | nil => rfl
  | cons x tl ih => dsimp only [unitWPolys, List.cons_append]; rw [ih]

/-- `unitWPolys` commutes with `List.replicate`. -/
@[simp] theorem unitWPolys_replicate {Fq σ : Type} [CommRing Fq]
    (k : Nat) (p : MvPolynomial σ Fq) :
    unitWPolys (List.replicate k p) = List.replicate k (⟨p, 1⟩ : WPoly Fq σ) := by
  induction k with
  | zero => rfl
  | succ m ih => dsimp only [List.replicate_succ, unitWPolys]; rw [ih]

/-- Every `unitWPolys ps` has non-negative weights (`= 1`). -/
theorem unitWPolys_nonneg {Fq σ : Type} [CommRing Fq] (ps : List (MvPolynomial σ Fq)) :
    AllNonnegWeights (unitWPolys ps) := by
  induction ps with
  | nil => exact allNonnegWeights_nil
  | cons p tl ih =>
      exact (allNonnegWeights_cons _ _).mpr ⟨Int.zero_le_ofNat 1, ih⟩

/-- `WPCNDeriv.castLeft` preserves `IsSumOnly`. -/
theorem isSumOnly_castLeft {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₀' L₁ : List (WPoly Fq σ)}
    (h : L₀' = L₀) {d : WPCNDeriv H L₀ L₁} (hs : d.toWPCZDeriv.IsSumOnly) :
    (d.castLeft h).toWPCZDeriv.IsSumOnly := by
  cases h; exact hs

/-- `WPCNDeriv.castRight` preserves `IsSumOnly`. -/
theorem isSumOnly_castRight {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₁' : List (WPoly Fq σ)}
    (h : L₁ = L₁') {d : WPCNDeriv H L₀ L₁} (hs : d.toWPCZDeriv.IsSumOnly) :
    (d.castRight h).toWPCZDeriv.IsSumOnly := by
  cases h; exact hs

/-- `WPCNDeriv.castLeft` preserves `IsSplitOnly`. -/
theorem isSplitOnly_castLeft {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₀' L₁ : List (WPoly Fq σ)}
    (h : L₀' = L₀) {d : WPCNDeriv H L₀ L₁} (hs : d.toWPCZDeriv.IsSplitOnly) :
    (d.castLeft h).toWPCZDeriv.IsSplitOnly := by
  cases h; exact hs

/-- `WPCNDeriv.castRight` preserves `IsSplitOnly`. -/
theorem isSplitOnly_castRight {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₁' : List (WPoly Fq σ)}
    (h : L₁ = L₁') {d : WPCNDeriv H L₀ L₁} (hs : d.toWPCZDeriv.IsSplitOnly) :
    (d.castRight h).toWPCZDeriv.IsSplitOnly := by
  cases h; exact hs

/-- Constructive `[BBL23-E3]` zero-weight stripping and unit-weight flattening in `wPC_{F_q, N}`
(using ONLY structural `0-fold`, `unfold`, and `perm`, hence simultaneously `IsSumOnly` and
`IsSplitOnly`!). -/
def wpcN_to_unitWPolys {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (F : List (WPoly Fq σ)) (hF : AllNonnegWeights F) :
    { d : WPCNDeriv H F (unitWPolys (flattenPolys F)) //
      d.toWPCZDeriv.IsSumOnly ∧ d.toWPCZDeriv.IsSplitOnly } := by
  induction F with
  | nil =>
      exact ⟨.refl [] allNonnegWeights_nil, trivial, trivial⟩
  | cons item rest ih =>
      obtain ⟨hitem_nn, hrest_nn⟩ := (allNonnegWeights_cons item rest).mp hF
      obtain ⟨d_rest, hsum_r, hspl_r⟩ := ih hrest_nn
      have hitem_nn_single : AllNonnegWeights [item] :=
        (allNonnegWeights_cons _ []).mpr ⟨hitem_nn, allNonnegWeights_nil⟩
      have hp_f : (item :: rest).Perm (rest ++ [item]) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      let d_tail := d_rest.addContext [item] hitem_nn_single
      have hp_b : (unitWPolys (flattenPolys rest) ++ [item]).Perm
          (item :: unitWPolys (flattenPolys rest)) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      have hmid_nn : AllNonnegWeights (item :: unitWPolys (flattenPolys rest)) :=
        (allNonnegWeights_cons _ _).mpr ⟨hitem_nn, unitWPolys_nonneg _⟩
      have hw_eq : (item.weight.toNat : Int) = item.weight := Int.toNat_of_nonneg hitem_nn
      have hitem_eq : (⟨item.poly, (item.weight.toNat : Int)⟩ : WPoly Fq σ) = item := by
        cases item; dsimp only at hw_eq ⊢; rw [hw_eq]
      obtain ⟨d_unf_raw, hsum_u, hspl_u⟩ := wpcN_unfold_natWeight H item.poly item.weight.toNat
        (unitWPolys_nonneg (flattenPolys rest))
      have hlhs_eq : (item :: unitWPolys (flattenPolys rest)) =
          (⟨item.poly, (item.weight.toNat : Int)⟩ :: unitWPolys (flattenPolys rest)) := by
        rw [hitem_eq]
      have hrhs_eq : (List.replicate item.weight.toNat (⟨item.poly, 1⟩ : WPoly Fq σ) ++
          unitWPolys (flattenPolys rest)) =
          unitWPolys (flattenPolys (item :: rest)) := by
        simp [flattenPolys]
      let d_pre : WPCNDeriv H (item :: rest) (item :: unitWPolys (flattenPolys rest)) :=
        (WPCNDeriv.step ⟨.foldUnfold (.perm hp_f), hF, hF.perm hp_f⟩ d_tail).append
          (WPCNDeriv.step ⟨.foldUnfold (.perm hp_b), d_tail.rhs_nonneg, hmid_nn⟩
            (.refl _ hmid_nn))
      let d_unf : WPCNDeriv H (item :: unitWPolys (flattenPolys rest))
          (unitWPolys (flattenPolys (item :: rest))) :=
        (d_unf_raw.castLeft hlhs_eq).castRight hrhs_eq
      refine ⟨d_pre.append d_unf, ?_, ?_⟩
      · rw [WPCNDeriv.toWPCZDeriv_append]
        refine WPCZDeriv.isSumOnly_append ?_ ?_
        · dsimp only [d_pre, d_tail]
          rw [WPCNDeriv.toWPCZDeriv_append]
          refine WPCZDeriv.isSumOnly_append ⟨trivial, ?_⟩ ⟨trivial, trivial⟩
          rw [WPCNDeriv.toWPCZDeriv_addContext]
          exact WPCZDeriv.isSumOnly_addContext _ hsum_r
        · exact isSumOnly_castRight hrhs_eq (isSumOnly_castLeft hlhs_eq hsum_u)
      · rw [WPCNDeriv.toWPCZDeriv_append]
        refine WPCZDeriv.isSplitOnly_append ?_ ?_
        · dsimp only [d_pre, d_tail]
          rw [WPCNDeriv.toWPCZDeriv_append]
          refine WPCZDeriv.isSplitOnly_append ⟨trivial, ?_⟩ ⟨trivial, trivial⟩
          rw [WPCNDeriv.toWPCZDeriv_addContext]
          exact WPCZDeriv.isSplitOnly_addContext _ hspl_r
        · exact isSplitOnly_castRight hrhs_eq (isSplitOnly_castLeft hlhs_eq hspl_u)

/-- Convert every polynomial in `unitWPolys ps` to its `{0, 1}`-valued Fermat indicator
`p^{|Fq| - 1}` in `wPC_{F_q, N}`. -/
def wpcN_unitWPolys_to_indicators {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (ps : List (MvPolynomial σ Fq)) :
    WPCNDeriv H (unitWPolys ps) (unitWPolys (ps.map (fun p => p ^ (Fintype.card Fq - 1)))) := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  induction ps with
  | nil => exact .refl [] allNonnegWeights_nil
  | cons p rest ih =>
      let p1 : WPoly Fq σ := ⟨p, 1⟩
      have hp1_nn : AllNonnegWeights [p1] :=
        (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
      have hL0 : AllNonnegWeights (p1 :: unitWPolys rest) :=
        (allNonnegWeights_cons _ _).mpr ⟨h1, unitWPolys_nonneg rest⟩
      let outRest := unitWPolys (rest.map (fun q => q ^ (Fintype.card Fq - 1)))
      have hout_nn : AllNonnegWeights outRest := unitWPolys_nonneg _
      have hp_f : (p1 :: unitWPolys rest).Perm (unitWPolys rest ++ [p1]) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      let d_tail := ih.addContext [p1] hp1_nn
      have hp_b : (outRest ++ [p1]).Perm (p1 :: outRest) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      have hmid_nn : AllNonnegWeights (p1 :: outRest) :=
        (allNonnegWeights_cons _ _).mpr ⟨h1, hout_nn⟩
      let d_ind := wpcN_to_indicator H p h1 hout_nn
      have hcons_in : unitWPolys (p :: rest) = p1 :: unitWPolys rest := rfl
      have hcons_out : (⟨p ^ (Fintype.card Fq - 1), 1⟩ :: outRest) =
          unitWPolys ((p :: rest).map (fun q => q ^ (Fintype.card Fq - 1))) := rfl
      exact (((WPCNDeriv.step ⟨.foldUnfold (.perm hp_f), hL0, hL0.perm hp_f⟩ d_tail).append
        (WPCNDeriv.step ⟨.foldUnfold (.perm hp_b), d_tail.rhs_nonneg, hmid_nn⟩
          d_ind)).castLeft hcons_in).castRight hcons_out

/-- **All-`F_q` Guarded `{0, 1}` Boolean Uncrossing in `wPC_{F_q, N}` (`wpcN_guarded_bool_uncross`):**
For ANY guard `G` (`IsBoolValued H G`, e.g., `G = 1`, `G = z`, or `G = 1 - z`) and ANY `{0, 1}`-valued
polynomials `U, V` (`IsBoolValued H U`, `IsBoolValued H V`) over ANY finite field `Fq`:
`[G * U, 1], [G * V, 1] ⊢_{wPC_{F_q, N}} [G * (U + V - U * V), 1], [G * (U * V), 1]`,
preserving `{0, 1}`-valuedness and `BoolDominates H (U + V - U * V) (U * V)`. -/
def wpcN_guarded_bool_uncross {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {G U V : MvPolynomial σ Fq}
    (hU : IsBoolValued H U) (hV : IsBoolValued H V)
    {rest : List (WPoly Fq σ)} (hrest : AllNonnegWeights rest) :
    WPCNDeriv H (⟨G * U, 1⟩ :: ⟨G * V, 1⟩ :: rest)
      (⟨G * (U + V - U * V), 1⟩ :: ⟨G * (U * V), 1⟩ :: rest) := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  have _ := hV
  -- Swap [G*V, 1] to head and split on U:
  -- [(G*V)*U, 1] ≡ [G*(U*V), 1], and [(G*V)*(U^{q-1} - 1), 1] ≡ [-1 * (G*V*(1 - U)), 1]
  have hp0 : (⟨G * U, 1⟩ :: ⟨G * V, 1⟩ :: rest).Perm (⟨G * V, 1⟩ :: ⟨G * U, 1⟩ :: rest) :=
    List.Perm.swap _ _ rest
  have hL0 : AllNonnegWeights (⟨G * U, 1⟩ :: ⟨G * V, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩
  have hL0' := hL0.perm hp0
  let T := (G * V) * (U ^ (Fintype.card Fq - 1) - 1)
  have heq_and : HEquiv H ((G * V) * U) (G * (U * V)) := fun α _ => by simp only [map_mul]; ring
  have heq_comp : HEquiv H T (MvPolynomial.C (-1 : Fq) * (G * V * (1 - U))) := by
    intro α hα
    dsimp only [T]
    simp only [map_mul, map_sub, map_pow, map_one, map_neg]
    rcases hU α hα with hu0 | hu1
    · rw [hu0, zero_pow_card_sub_one Fq]; ring
    · rw [hu1, FiniteField.pow_card_sub_one_eq_one (1 : Fq) one_ne_zero]; ring
  have hL1 : AllNonnegWeights (⟨(G * V) * U, 1⟩ :: ⟨T, 1⟩ :: ⟨G * U, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1,
      (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩⟩
  have hp1 : (⟨(G * V) * U, 1⟩ :: ⟨T, 1⟩ :: ⟨G * U, 1⟩ :: rest).Perm
      (⟨T, 1⟩ :: ⟨(G * V) * U, 1⟩ :: ⟨G * U, 1⟩ :: rest) := List.Perm.swap _ _ _
  have hL2 := hL1.perm hp1
  have htail_unsc : AllNonnegWeights ((⟨(G * V) * U, 1⟩ : WPoly Fq σ) :: ⟨G * U, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩
  have hL3 : AllNonnegWeights
      (⟨MvPolynomial.C (-1 : Fq) * (G * V * (1 - U)), 1⟩ :: ⟨(G * V) * U, 1⟩ :: ⟨G * U, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, htail_unsc⟩
  have hneg1 : (-1 : Fq) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let d_unsc := wpcN_unscale_nonzero H hneg1 (G * V * (1 - U)) h1 htail_unsc
  have hp2 : (⟨G * V * (1 - U), 1⟩ :: ⟨(G * V) * U, 1⟩ :: ⟨G * U, 1⟩ :: rest).Perm
      (⟨(G * V) * U, 1⟩ :: ⟨G * U, 1⟩ :: ⟨G * V * (1 - U), 1⟩ :: rest) :=
    perm_by_count fun _ => by simp only [List.count_cons]; omega
  have hL4 := d_unsc.rhs_nonneg.perm hp2
  have hL5 : AllNonnegWeights
      (⟨G * (U * V), 1⟩ :: ⟨G * U, 1⟩ :: ⟨G * V * (1 - U), 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1,
      (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩⟩
  have hp3 : (⟨G * (U * V), 1⟩ :: ⟨G * U, 1⟩ :: ⟨G * V * (1 - U), 1⟩ :: rest).Perm
      (⟨G * U, 1⟩ :: ⟨G * V * (1 - U), 1⟩ :: ⟨G * (U * V), 1⟩ :: rest) :=
    perm_by_count fun _ => by simp only [List.count_cons]; omega
  have hL6 := hL5.perm hp3
  -- Disjoint sum of [G * U, 1] and [G * V * (1 - U), 1] -> [G * (U + V - U * V), 1]
  have hdisj : HEquiv H ((G * U) * (G * V * (1 - U))) 0 := by
    intro α hα
    simp only [map_mul, map_sub, map_one, map_zero]
    rcases hU α hα with hu0 | hu1
    · simp [hu0]
    · simp [hu1]
  have heq_or : HEquiv H (G * U + G * V * (1 - U)) (G * (U + V - U * V)) :=
    fun α _ => by simp only [map_add, map_mul, map_sub, map_one]; ring
  have htail_ds : AllNonnegWeights ((⟨G * (U * V), 1⟩ : WPoly Fq σ) :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩
  let d_ds := wpcN_disjoint_sum hdisj h1 htail_ds
  have hL7 : AllNonnegWeights (⟨G * (U + V - U * V), 1⟩ :: ⟨G * (U * V), 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, htail_ds⟩
  exact (WPCNDeriv.step ⟨.foldUnfold (.perm hp0), hL0, hL0'⟩
    (.step ⟨.split (G * V) U 1 _, hL0', hL1⟩
      (.step ⟨.foldUnfold (.perm hp1), hL1, hL2⟩
        (.step ⟨.hEquiv T _ 1 _ heq_comp, hL2, hL3⟩ d_unsc)))).append
    ((WPCNDeriv.step ⟨.foldUnfold (.perm hp2), d_unsc.rhs_nonneg, hL4⟩
      (.step ⟨.hEquiv _ _ 1 _ heq_and, hL4, hL5⟩
        (.step ⟨.foldUnfold (.perm hp3), hL5, hL6⟩ d_ds))).append
      (WPCNDeriv.step ⟨.hEquiv _ _ 1 _ heq_or, d_ds.rhs_nonneg, hL7⟩ (.refl _ hL7)))

/-- Algebraic properties of `{0, 1}` OR (`U + V - U * V`) and AND (`U * V`) over ANY field `Fq`. -/
theorem isBoolValued_or_and {Fq σ : Type} [CommRing Fq]
    {H : Set (MvPolynomial σ Fq)} {U V : MvPolynomial σ Fq}
    (hU : IsBoolValued H U) (hV : IsBoolValued H V) :
    IsBoolValued H (U + V - U * V) ∧
      IsBoolValued H (U * V) ∧
      (∀ α : σ → Fq, HCompat H α →
        (MvPolynomial.eval α (U + V - U * V) = 1 ↔
          MvPolynomial.eval α U = 1 ∨ MvPolynomial.eval α V = 1)) ∧
      (∀ α : σ → Fq, HCompat H α →
        (MvPolynomial.eval α (U * V) = 1 ↔
          MvPolynomial.eval α U = 1 ∧ MvPolynomial.eval α V = 1)) := by
  have h01_ne : ∀ {x : Fq}, (1 : Fq) = 0 → x = x := fun _ => rfl
  refine ⟨fun α hα => ?_, fun α hα => ?_, fun α hα => ?_, fun α hα => ?_⟩
  · simp only [map_sub, map_add, map_mul]
    rcases hU α hα with hu | hu <;> rcases hV α hα with hv | hv <;> simp [hu, hv]
  · simp only [map_mul]
    rcases hU α hα with hu | hu <;> rcases hV α hα with hv | hv <;> simp [hu, hv]
  · simp only [map_sub, map_add, map_mul]
    rcases hU α hα with hu | hu <;> rcases hV α hα with hv | hv <;> simp [hu, hv]
  · simp only [map_mul]
    rcases hU α hα with hu | hu <;> rcases hV α hα with hv | hv <;> simp [hu, hv]

/-- Inductive predicate stating that `chain : List (MvPolynomial σ Fq)` is a `{0, 1}`-valued
pointwise descending chain `h₁ ≥ h₂ ≥ ... ≥ h_m` on `HCompat H`. -/
def IsSortedBoolChain {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) : List (MvPolynomial σ Fq) → Prop
  | [] => True
  | [h] => IsBoolValued H h
  | h₁ :: h₂ :: rest =>
      IsBoolValued H h₁ ∧ BoolDominates H h₁ h₂ ∧ IsSortedBoolChain H (h₂ :: rest)

/-- Every element in an `IsSortedBoolChain H chain` satisfies `IsBoolValued H`. -/
theorem isBoolValued_of_mem_sortedBoolChain {Fq σ : Type} [CommRing Fq]
    {H : Set (MvPolynomial σ Fq)} {chain : List (MvPolynomial σ Fq)}
    (hsort : IsSortedBoolChain H chain) :
    ∀ p ∈ chain, IsBoolValued H p := by
  match chain with
  | [] => intro _ hm; cases hm
  | [h] =>
      intro p hm
      simp only [List.mem_singleton] at hm
      subst hm; exact hsort
  | h₁ :: h₂ :: rest =>
      obtain ⟨hb1, _, htail⟩ := hsort
      intro p hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact hb1
      · exact isBoolValued_of_mem_sortedBoolChain htail p hrest

/-- Pure polynomial output of 1-pass guarded Boolean uncrossing insertion into `chain`. -/
@[reducible] def insertBoolChainPolys {Fq σ : Type} [CommRing Fq]
    (u : MvPolynomial σ Fq) : List (MvPolynomial σ Fq) → List (MvPolynomial σ Fq)
  | [] => [u]
  | h :: cs => (u + h - u * h) :: insertBoolChainPolys (u * h) cs

/-- Length of `insertBoolChainPolys u chain` is `chain.length + 1`. -/
@[simp] theorem length_insertBoolChainPolys {Fq σ : Type} [CommRing Fq]
    (u : MvPolynomial σ Fq) (chain : List (MvPolynomial σ Fq)) :
    (insertBoolChainPolys u chain).length = chain.length + 1 := by
  induction chain generalizing u with
  | nil => rfl
  | cons h cs ih => simp [insertBoolChainPolys, ih]

/-- Guarded `unitWPolys` encoding `[⟨G * p, 1⟩ : p ∈ ps]` defined by structural recursion. -/
@[reducible] def guardedUnitWPolys {Fq σ : Type} [CommRing Fq]
    (G : MvPolynomial σ Fq) : List (MvPolynomial σ Fq) → List (WPoly Fq σ)
  | [] => []
  | p :: ps => ⟨G * p, 1⟩ :: guardedUnitWPolys G ps

/-- `guardedUnitWPolys 1 ps` coincides identically with `unitWPolys ps`. -/
@[simp] theorem guardedUnitWPolys_one {Fq σ : Type} [CommRing Fq]
    (ps : List (MvPolynomial σ Fq)) :
    guardedUnitWPolys (1 : MvPolynomial σ Fq) ps = unitWPolys ps := by
  induction ps with
  | nil => rfl
  | cons p tl ih => dsimp only [guardedUnitWPolys, unitWPolys]; rw [one_mul, ih]

/-- Every `guardedUnitWPolys G ps` has non-negative weights (`= 1`). -/
theorem guardedUnitWPolys_nonneg {Fq σ : Type} [CommRing Fq]
    (G : MvPolynomial σ Fq) (ps : List (MvPolynomial σ Fq)) :
    AllNonnegWeights (guardedUnitWPolys G ps) := by
  induction ps with
  | nil => exact allNonnegWeights_nil
  | cons p tl ih =>
      exact (allNonnegWeights_cons _ _).mpr ⟨Int.zero_le_ofNat 1, ih⟩

/-- `insertBoolChainPolys` preserves `IsSortedBoolChain` and coordinate independence! -/
theorem insertBoolChainPolys_sorted {Fq σ : Type} [Field Fq]
    {H : Set (MvPolynomial σ Fq)} {u : MvPolynomial σ Fq} {chain : List (MvPolynomial σ Fq)}
    (hu : IsBoolValued H u) (hchain : IsSortedBoolChain H chain) :
    IsSortedBoolChain H (insertBoolChainPolys u chain) ∧
      ∀ h_head rest, insertBoolChainPolys u chain = h_head :: rest →
        ∀ α : σ → Fq, HCompat H α →
          (MvPolynomial.eval α h_head = 1 ↔
            MvPolynomial.eval α u = 1 ∨
              ∃ c₀ c_tail, chain = c₀ :: c_tail ∧ MvPolynomial.eval α c₀ = 1) := by
  induction chain generalizing u with
  | nil =>
      dsimp only [insertBoolChainPolys, IsSortedBoolChain]
      refine ⟨hu, fun h_head rest heq α _ => ?_⟩
      injection heq with hh _
      subst hh
      simp
  | cons h cs ih =>
      have hh : IsBoolValued H h :=
        isBoolValued_of_mem_sortedBoolChain hchain h List.mem_cons_self
      obtain ⟨hor_b, hand_b, hor_iff, hand_iff⟩ := isBoolValued_or_and hu hh
      have hcs_sort : IsSortedBoolChain H cs := by
        cases cs with
        | nil => trivial
        | cons h₂ tail => exact hchain.2.2
      obtain ⟨hsub_sort, hsub_head⟩ := ih hand_b hcs_sort
      dsimp only [insertBoolChainPolys]
      have hne : insertBoolChainPolys (u * h) cs ≠ [] := by
        intro hemp
        have hlen := length_insertBoolChainPolys (u * h) cs
        rw [hemp] at hlen; simp at hlen
      cases hsub_eq : insertBoolChainPolys (u * h) cs with
      | nil => exact False.elim (hne hsub_eq)
      | cons sub_hd sub_tl =>
          have hdom : BoolDominates H (u + h - u * h) sub_hd := by
            intro α hα h1
            have hiff := (hsub_head sub_hd sub_tl hsub_eq α hα).mp h1
            rw [hor_iff α hα]
            rcases hiff with hand1 | ⟨c₀, c_tail, hcs_eq, hc0_1⟩
            · exact Or.inr ((hand_iff α hα).mp hand1).2
            · subst hcs_eq
              have hdom_h : BoolDominates H h c₀ := hchain.2.1
              exact Or.inr (hdom_h α hα hc0_1)
          have hfull_sort : IsSortedBoolChain H ((u + h - u * h) :: sub_hd :: sub_tl) := by
            rw [hsub_eq] at hsub_sort
            exact ⟨hor_b, hdom, hsub_sort⟩
          refine ⟨hfull_sort, fun h_head rest heq α hα => ?_⟩
          injection heq with hh_eq _
          subst hh_eq
          rw [hor_iff α hα]
          constructor
          · rintro (hu1 | hh1)
            · exact Or.inl hu1
            · exact Or.inr ⟨h, cs, rfl, hh1⟩
          · rintro (hu1 | ⟨c₀, c_tail, hcons, hc0⟩)
            · exact Or.inl hu1
            · injection hcons with hc_eq _
              subst hc_eq
              exact Or.inr hc0

/-- `insertBoolChainPolys` preserves `IndepOfCoord sys i`. -/
theorem indepOfCoord_insertBoolChainPolys {Fq σ : Type} [Field Fq] {n : Nat}
    {sys : BoolCoordSystem Fq σ n} {i : Fin n}
    {u : MvPolynomial σ Fq} {chain : List (MvPolynomial σ Fq)}
    (hu : IndepOfCoord sys i u) (hchain : ∀ p ∈ chain, IndepOfCoord sys i p) :
    ∀ q ∈ insertBoolChainPolys u chain, IndepOfCoord sys i q := by
  induction chain generalizing u with
  | nil =>
      intro q hq
      simp only [insertBoolChainPolys, List.mem_singleton] at hq
      subst hq; exact hu
  | cons h cs ih =>
      have hh : IndepOfCoord sys i h := hchain h List.mem_cons_self
      have hcs : ∀ p ∈ cs, IndepOfCoord sys i p :=
        fun p hp => hchain p (List.mem_cons_of_mem _ hp)
      have hor_ind : IndepOfCoord sys i (u + h - u * h) := by
        intro b v
        simp only [map_sub, map_add, map_mul, hu b v, hh b v]
      have hand_ind : IndepOfCoord sys i (u * h) := by
        intro b v
        simp only [map_mul, hu b v, hh b v]
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact hor_ind
      · exact ih hand_ind hcs q hrest

/-- Lift a `WPCNDeriv` past a single passive head element `x` (`x :: L₀ ⊢ x :: L₁`). -/
def wpcN_cons_head {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} (x : WPoly Fq σ) (hx : 0 ≤ x.weight)
    {L₀ L₁ : List (WPoly Fq σ)} (d : WPCNDeriv H L₀ L₁) :
    { d' : WPCNDeriv H (x :: L₀) (x :: L₁) //
      (d.toWPCZDeriv.IsSumOnly → d'.toWPCZDeriv.IsSumOnly) ∧
        (d.toWPCZDeriv.IsSplitOnly → d'.toWPCZDeriv.IsSplitOnly) } := by
  have hx_nn : AllNonnegWeights [x] := (allNonnegWeights_cons _ []).mpr ⟨hx, allNonnegWeights_nil⟩
  have h0_nn : AllNonnegWeights (x :: L₀) := (allNonnegWeights_cons _ _).mpr ⟨hx, d.lhs_nonneg⟩
  have h1_nn : AllNonnegWeights (x :: L₁) := (allNonnegWeights_cons _ _).mpr ⟨hx, d.rhs_nonneg⟩
  have hp_f : (x :: L₀).Perm (L₀ ++ [x]) :=
    perm_by_count fun _ => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
  let d_ctx := d.addContext [x] hx_nn
  have hp_b : (L₁ ++ [x]).Perm (x :: L₁) :=
    perm_by_count fun _ => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
  let d_full : WPCNDeriv H (x :: L₀) (x :: L₁) :=
    (WPCNDeriv.step ⟨.foldUnfold (.perm hp_f), h0_nn, h0_nn.perm hp_f⟩ d_ctx).append
      (WPCNDeriv.step ⟨.foldUnfold (.perm hp_b), d_ctx.rhs_nonneg, h1_nn⟩ (.refl _ h1_nn))
  refine ⟨d_full, fun hsum => ?_, fun hspl => ?_⟩
  · dsimp only [d_full, d_ctx]
    rw [WPCNDeriv.toWPCZDeriv_append]
    refine WPCZDeriv.isSumOnly_append ⟨trivial, ?_⟩ ⟨trivial, trivial⟩
    rw [WPCNDeriv.toWPCZDeriv_addContext]
    exact WPCZDeriv.isSumOnly_addContext _ hsum
  · dsimp only [d_full, d_ctx]
    rw [WPCNDeriv.toWPCZDeriv_append]
    refine WPCZDeriv.isSplitOnly_append ⟨trivial, ?_⟩ ⟨trivial, trivial⟩
    rw [WPCNDeriv.toWPCZDeriv_addContext]
    exact WPCZDeriv.isSplitOnly_addContext _ hspl

/-- Constructive `wPC_{F_q, N}` derivation implementing `insertBoolChainPolys` under guard `G`. -/
def wpcN_guarded_insertBoolChain {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} (G : MvPolynomial σ Fq)
    {u : MvPolynomial σ Fq} (hu : IsBoolValued H u)
    (chain : List (MvPolynomial σ Fq)) (hchain : IsSortedBoolChain H chain) :
    WPCNDeriv H (⟨G * u, 1⟩ :: guardedUnitWPolys G chain)
      (guardedUnitWPolys G (insertBoolChainPolys u chain)) := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  induction chain generalizing u with
  | nil =>
      exact .refl _ (guardedUnitWPolys_nonneg G [u])
  | cons h cs ih =>
      have hh : IsBoolValued H h :=
        isBoolValued_of_mem_sortedBoolChain hchain h List.mem_cons_self
      have hand_b : IsBoolValued H (u * h) := (isBoolValued_or_and hu hh).2.1
      have hcs_sort : IsSortedBoolChain H cs := by
        cases cs with
        | nil => trivial
        | cons h₂ tail => exact hchain.2.2
      let d_unc := wpcN_guarded_bool_uncross (G := G) hu hh (guardedUnitWPolys_nonneg G cs)
      let d_sub := ih hand_b hcs_sort
      let d_sub_cons := (wpcN_cons_head ⟨G * (u + h - u * h), 1⟩ h1 d_sub).1
      exact d_unc.append d_sub_cons

/-- Pure polynomial output of sorting a list of `{0, 1}`-valued polynomials into a descending chain. -/
@[reducible] def sortBoolChainPolys {Fq σ : Type} [CommRing Fq] :
    List (MvPolynomial σ Fq) → List (MvPolynomial σ Fq)
  | [] => []
  | u :: us => insertBoolChainPolys u (sortBoolChainPolys us)

/-- `sortBoolChainPolys` preserves list length, `IsSortedBoolChain`, and `IndepOfCoord`. -/
theorem sortBoolChainPolys_props {Fq σ : Type} [Field Fq]
    {H : Set (MvPolynomial σ Fq)} {us : List (MvPolynomial σ Fq)}
    (hus : ∀ u ∈ us, IsBoolValued H u) :
    (sortBoolChainPolys us).length = us.length ∧
      IsSortedBoolChain H (sortBoolChainPolys us) := by
  induction us with
  | nil => exact ⟨rfl, trivial⟩
  | cons u rest ih =>
      obtain ⟨hlen, hsort⟩ := ih (fun x hx => hus x (List.mem_cons_of_mem _ hx))
      have hu : IsBoolValued H u := hus u List.mem_cons_self
      dsimp only [sortBoolChainPolys]
      exact ⟨by rw [length_insertBoolChainPolys, hlen]; rfl,
        (insertBoolChainPolys_sorted hu hsort).1⟩

/-- `sortBoolChainPolys` preserves `IndepOfCoord sys i`. -/
theorem indepOfCoord_sortBoolChainPolys {Fq σ : Type} [Field Fq] {n : Nat}
    {sys : BoolCoordSystem Fq σ n} {i : Fin n} {us : List (MvPolynomial σ Fq)}
    (hus : ∀ u ∈ us, IndepOfCoord sys i u) :
    ∀ q ∈ sortBoolChainPolys us, IndepOfCoord sys i q := by
  induction us with
  | nil => intro _ hm; cases hm
  | cons u rest ih =>
      exact indepOfCoord_insertBoolChainPolys (hus u List.mem_cons_self)
        (ih fun x hx => hus x (List.mem_cons_of_mem _ hx))

/-- Constructive `wPC_{F_q, N}` derivation sorting `guardedUnitWPolys G us` into
`guardedUnitWPolys G (sortBoolChainPolys us)` over ANY finite field `Fq`. -/
def wpcN_guarded_sortBoolChain {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} (G : MvPolynomial σ Fq)
    (us : List (MvPolynomial σ Fq)) (hus : ∀ u ∈ us, IsBoolValued H u) :
    WPCNDeriv H (guardedUnitWPolys G us) (guardedUnitWPolys G (sortBoolChainPolys us)) := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  induction us with
  | nil => exact .refl [] allNonnegWeights_nil
  | cons u rest ih =>
      have hu : IsBoolValued H u := hus u List.mem_cons_self
      have hrest : ∀ x ∈ rest, IsBoolValued H x :=
        fun x hx => hus x (List.mem_cons_of_mem _ hx)
      let d_tail := (wpcN_cons_head ⟨G * u, 1⟩ h1 (ih hrest)).1
      let d_ins := wpcN_guarded_insertBoolChain G hu (sortBoolChainPolys rest)
        (sortBoolChainPolys_props hrest).2
      exact d_tail.append d_ins

/-- In any `IsSortedBoolChain H chain`, if `costAssignNat α (unitWPolys chain) = r` at an
`H`-compatible assignment `α`, then the first `r` elements of `chain` evaluate to `1` and the
remaining elements evaluate to `0` (`costAssignNat` = exact threshold rank!). -/
theorem sortedBoolChain_eval_eq_one_iff_idx_lt {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    [Nontrivial Fq] {H : Set (MvPolynomial σ Fq)} {chain : List (MvPolynomial σ Fq)}
    (hsort : IsSortedBoolChain H chain) {α : σ → Fq} (hα : HCompat H α) :
    ∀ k : Nat, (hk : k < chain.length) →
      (MvPolynomial.eval α (chain[k]) = 1 ↔ k < costAssignNat α (unitWPolys chain)) := by
  induction chain with
  | nil => intro k hk; simp at hk
  | cons h cs ih =>
      have hh_b : IsBoolValued H h :=
        isBoolValued_of_mem_sortedBoolChain hsort h List.mem_cons_self
      have hcs_sort : IsSortedBoolChain H cs := by
        cases cs with
        | nil => trivial
        | cons h₂ tail => exact hsort.2.2
      have hcost_cons : costAssignNat α (unitWPolys (h :: cs)) =
          (if MvPolynomial.eval α h = 1 then 1 else 0) + costAssignNat α (unitWPolys cs) := by
        dsimp only [unitWPolys, List.map_cons]
        rw [costAssignNat_cons]
        dsimp only [itemCostNat]
        rcases hh_b α hα with h0 | h1
        · have h01 : (0 : Fq) ≠ 1 := zero_ne_one
          simp [h0, h01]
        · have h10 : (1 : Fq) ≠ 0 := one_ne_zero
          simp [h1, h10]
      rcases hh_b α hα with hh0 | hh1
      · -- Head is 0 => EVERY element in cs must also be 0 by chain dominance!
        have hall0 : ∀ q ∈ cs, MvPolynomial.eval α q = 0 := by
          clear ih hcost_cons
          induction cs generalizing h with
          | nil => intro _ hm; cases hm
          | cons h₂ tl ih_z =>
              have hdom : BoolDominates H h h₂ := hsort.2.1
              have hh2_b : IsBoolValued H h₂ :=
                isBoolValued_of_mem_sortedBoolChain hcs_sort h₂ List.mem_cons_self
              have hh2_0 : MvPolynomial.eval α h₂ = 0 := by
                rcases hh2_b α hα with h0 | h1
                · exact h0
                · have := hdom α hα h1
                  rw [hh0] at this
                  exact False.elim (zero_ne_one this)
              intro q hq
              rcases List.mem_cons.mp hq with rfl | htl
              · exact hh2_0
              · have htl_sort : IsSortedBoolChain H tl := by
                  cases tl with
                  | nil => trivial
                  | cons _ _ => exact hcs_sort.2.2
                exact ih_z (h := h₂) hcs_sort hh2_b htl_sort hh2_0 q htl
        have hcs_cost0 : costAssignNat α (unitWPolys cs) = 0 := by
          clear ih hcost_cons hsort hcs_sort hh_b hh0
          induction cs with
          | nil => rfl
          | cons q qs ih_c =>
              have hq0 := hall0 q List.mem_cons_self
              dsimp only [unitWPolys, List.map_cons]
              rw [costAssignNat_cons, ih_c (fun x hx => hall0 x (List.mem_cons_of_mem _ hx))]
              simp [itemCostNat, hq0]
        intro k hk
        have h01 : (0 : Fq) ≠ 1 := zero_ne_one
        have hne1 : MvPolynomial.eval α h ≠ 1 := hh0 ▸ h01
        simp only [hcost_cons, hne1, ↓reduceIte, hcs_cost0, zero_add]
        cases k with
        | zero => simp [hh0, h01]
        | succ m =>
            have hm : m < cs.length := Nat.lt_of_succ_lt_succ hk
            have hqm0 : MvPolynomial.eval α (cs[m]) = 0 := hall0 _ (List.getElem_mem hm)
            simp [hqm0, h01]
      · -- Head is 1 => cost = 1 + cost(cs), index 0 is true, index m+1 delegates to ih!
        intro k hk
        simp only [hcost_cons, hh1, ↓reduceIte]
        cases k with
        | zero =>
            simp only [List.getElem_cons_zero, hh1, true_iff]
            omega
        | succ m =>
            have hm : m < cs.length := Nat.lt_of_succ_lt_succ hk
            simp only [List.getElem_cons_succ, ih hcs_sort m hm]
            omega

/-- Multilinear Boolean hypercube interpolation polynomial over `sys : BoolCoordSystem Fq σ n` for
any truth-table function `φ : (Fin n → Bool) → Fq`. -/
def interpBool {Fq σ : Type} [Field Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (φ : (Fin n → Bool) → Fq) : MvPolynomial σ Fq :=
  ∑ b : Fin n → Bool, MvPolynomial.C (φ b) *
    ∏ j : Fin n, (if b j then sys.coordPoly j else 1 - sys.coordPoly j)

/-- Evaluating `interpBool sys φ` at `sys.embed b₀` recovers `φ b₀` identically. -/
@[simp] theorem eval_interpBool {Fq σ : Type} [Field Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (φ : (Fin n → Bool) → Fq) (b₀ : Fin n → Bool) :
    MvPolynomial.eval (sys.embed b₀) (interpBool sys φ) = φ b₀ := by
  dsimp only [interpBool]
  rw [map_sum]
  have hterm : ∀ b : Fin n → Bool,
      MvPolynomial.eval (sys.embed b₀)
        (MvPolynomial.C (φ b) *
          ∏ j : Fin n, (if b j then sys.coordPoly j else 1 - sys.coordPoly j)) =
      if b = b₀ then φ b₀ else 0 := by
    intro b
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    by_cases hbb : b = b₀
    · subst hbb
      have hprod1 : (∏ j : Fin n,
          MvPolynomial.eval (sys.embed b)
            (if b j then sys.coordPoly j else 1 - sys.coordPoly j)) = 1 := by
        apply Finset.prod_eq_one
        intro j _
        cases hb : b j <;> simp [hb, sys.eval_coordPoly]
      simp [hprod1]
    · have hex : ∃ j : Fin n, b j ≠ b₀ j := by
        by_contra hall
        push Not at hall
        exact hbb (funext hall)
      rcases hex with ⟨j₀, hj₀⟩
      have hprod0 : (∏ j : Fin n,
          MvPolynomial.eval (sys.embed b₀)
            (if b j then sys.coordPoly j else 1 - sys.coordPoly j)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j₀)
        cases hb : b j₀ <;> cases hb0 : b₀ j₀
        · exact False.elim (hj₀ (hb.trans hb0.symm))
        · simp [sys.eval_coordPoly, hb0]
        · simp [sys.eval_coordPoly, hb0]
        · exact False.elim (hj₀ (hb.trans hb0.symm))
      simp [hbb, hprod0]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Co-factor projection of `p` setting coordinate `i` to `v : Bool` inside `BoolCoordSystem`:
`cofactorBool sys i v p` is independent of coordinate `i` (`IndepOfCoord sys i`) and agrees with `p`
on `Function.update b i v`. -/
def cofactorBool {Fq σ : Type} [Field Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (i : Fin n) (v : Bool) (p : MvPolynomial σ Fq) :
    MvPolynomial σ Fq :=
  interpBool sys (fun b => MvPolynomial.eval (sys.embed (Function.update b i v)) p)

/-- Properties of `cofactorBool sys i v p`: exact evaluation, `IndepOfCoord`, and `IsBoolValued`. -/
theorem cofactorBool_props {Fq σ : Type} [Field Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (i : Fin n) (v : Bool) {p : MvPolynomial σ Fq}
    (hp : IsBoolValued sys.H p) :
    (∀ b : Fin n → Bool,
      MvPolynomial.eval (sys.embed b) (cofactorBool sys i v p) =
        MvPolynomial.eval (sys.embed (Function.update b i v)) p) ∧
      IndepOfCoord sys i (cofactorBool sys i v p) ∧
      IsBoolValued sys.H (cofactorBool sys i v p) := by
  refine ⟨fun b => eval_interpBool sys _ b, fun b w => ?_, fun α hα => ?_⟩
  · simp only [cofactorBool, eval_interpBool, Function.update_idem]
  · obtain ⟨b, rfl⟩ := (sys.compat_iff α).mp hα
    rw [cofactorBool, eval_interpBool]
    exact hp _ (sys.embed_compat _)

/-- Polarize a single `{0, 1}`-valued item `[p, 1]` along coordinate `i` (`z = sys.coordPoly i`):
`[p, 1] ⊢_{wPC_{F_q, N}} [z * cofactorBool sys i true p, 1], [(1 - z) * cofactorBool sys i false p, 1]`. -/
def wpcN_polarize_item {Fq σ : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (i : Fin n) (p : MvPolynomial σ Fq)
    {rest : List (WPoly Fq σ)} (hrest : AllNonnegWeights rest) :
    WPCNDeriv sys.H (⟨p, 1⟩ :: rest)
      (⟨sys.coordPoly i * cofactorBool sys i true p, 1⟩ ::
        ⟨(1 - sys.coordPoly i) * cofactorBool sys i false p, 1⟩ :: rest) := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  let z := sys.coordPoly i
  let P1 := cofactorBool sys i true p
  let P0 := cofactorBool sys i false p
  let T := p * (z ^ (Fintype.card Fq - 1) - 1)
  have heq_1 : HEquiv sys.H (p * z) (z * P1) := by
    intro α hα
    obtain ⟨b, rfl⟩ := (sys.compat_iff α).mp hα
    dsimp only [z, P1, cofactorBool]
    simp only [map_mul, sys.eval_coordPoly, eval_interpBool]
    cases hb : b i
    · simp
    · have hup : Function.update b i true = b := by
        ext j; by_cases hj : j = i <;> simp [hj, hb]
      rw [hup]; ring
  have heq_0 : HEquiv sys.H T (MvPolynomial.C (-1 : Fq) * ((1 - z) * P0)) := by
    intro α hα
    obtain ⟨b, rfl⟩ := (sys.compat_iff α).mp hα
    dsimp only [T, z, P0, cofactorBool]
    simp only [map_mul, map_sub, map_pow, map_one, map_neg, sys.eval_coordPoly, eval_interpBool]
    cases hb : b i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hup : Function.update b i false = b := by
        ext j; by_cases hj : j = i <;> simp [hj, hb]
      rw [hup, zero_pow_card_sub_one Fq]; ring
    · simp only [↓reduceIte]
      rw [FiniteField.pow_card_sub_one_eq_one (1 : Fq) one_ne_zero]; ring
  have hL0 : AllNonnegWeights (⟨p, 1⟩ :: rest) := (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩
  have hL1 : AllNonnegWeights (⟨p * z, 1⟩ :: ⟨T, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩
  have hp1 : (⟨p * z, 1⟩ :: ⟨T, 1⟩ :: rest).Perm (⟨T, 1⟩ :: ⟨p * z, 1⟩ :: rest) :=
    List.Perm.swap _ _ rest
  have hL2 := hL1.perm hp1
  have htail_u : AllNonnegWeights ((⟨p * z, 1⟩ : WPoly Fq σ) :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩
  have hL3 : AllNonnegWeights (⟨MvPolynomial.C (-1 : Fq) * ((1 - z) * P0), 1⟩ :: ⟨p * z, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, htail_u⟩
  have hneg1 : (-1 : Fq) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let d_unsc := wpcN_unscale_nonzero sys.H hneg1 ((1 - z) * P0) h1 htail_u
  have hp2 : (⟨(1 - z) * P0, 1⟩ :: ⟨p * z, 1⟩ :: rest).Perm
      (⟨p * z, 1⟩ :: ⟨(1 - z) * P0, 1⟩ :: rest) := List.Perm.swap _ _ rest
  have hL4 := d_unsc.rhs_nonneg.perm hp2
  have hL5 : AllNonnegWeights (⟨z * P1, 1⟩ :: ⟨(1 - z) * P0, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩
  exact (WPCNDeriv.step ⟨.split p z 1 rest, hL0, hL1⟩
    (.step ⟨.foldUnfold (.perm hp1), hL1, hL2⟩
      (.step ⟨.hEquiv T _ 1 _ heq_0, hL2, hL3⟩ d_unsc))).append
    (WPCNDeriv.step ⟨.foldUnfold (.perm hp2), d_unsc.rhs_nonneg, hL4⟩
      (.step ⟨.hEquiv (p * z) (z * P1) 1 _ heq_1, hL4, hL5⟩ (.refl _ hL5)))

/-- Polarize an entire list `unitWPolys ps` into
`guardedUnitWPolys z (ps.map (cofactorBool sys i true)) ++
 guardedUnitWPolys (1 - z) (ps.map (cofactorBool sys i false))`. -/
def wpcN_polarize_list {Fq σ : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (i : Fin n) (ps : List (MvPolynomial σ Fq)) :
    WPCNDeriv sys.H (unitWPolys ps)
      (guardedUnitWPolys (sys.coordPoly i) (ps.map (cofactorBool sys i true)) ++
        guardedUnitWPolys (1 - sys.coordPoly i) (ps.map (cofactorBool sys i false))) := by
  let z := sys.coordPoly i
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  induction ps with
  | nil => exact .refl [] allNonnegWeights_nil
  | cons p rest ih =>
      let L_t := guardedUnitWPolys z (rest.map (cofactorBool sys i true))
      let L_f := guardedUnitWPolys (1 - z) (rest.map (cofactorBool sys i false))
      have hrest_out_nn : AllNonnegWeights (L_t ++ L_f) :=
        (allNonnegWeights_append _ _).mpr
          ⟨guardedUnitWPolys_nonneg _ _, guardedUnitWPolys_nonneg _ _⟩
      let d_tail := (wpcN_cons_head ⟨p, 1⟩ h1 ih).1
      let d_pol := wpcN_polarize_item sys i p hrest_out_nn
      let w1 : WPoly Fq σ := ⟨z * cofactorBool sys i true p, 1⟩
      let w0 : WPoly Fq σ := ⟨(1 - z) * cofactorBool sys i false p, 1⟩
      have hp_arrange : (w1 :: w0 :: (L_t ++ L_f)).Perm ((w1 :: L_t) ++ (w0 :: L_f)) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons]; omega
      have hfin_nn := d_pol.rhs_nonneg.perm hp_arrange
      exact (d_tail.append d_pol).append
        (WPCNDeriv.step ⟨.foldUnfold (.perm hp_arrange), d_pol.rhs_nonneg, hfin_nn⟩
          (.refl _ hfin_nn))

/-- Cross-half pairing step for `(x_i, H)`-saturation: combines `[z * P, 1]` and `[(1 - z) * Q, 1]`
(`IsBoolValued sys.H P`, `IsBoolValued sys.H Q`) into `[P * Q, 1]` (independent of coordinate `i`!)
plus polarized residuals `[z * (P * (1 - Q)), 1]` and `[(1 - z) * (Q * (1 - P)), 1]`. -/
def wpcN_pair_half_item {Fq σ : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (i : Fin n)
    {P Q : MvPolynomial σ Fq} (hP : IsBoolValued sys.H P) (hQ : IsBoolValued sys.H Q)
    {rest : List (WPoly Fq σ)} (hrest : AllNonnegWeights rest) :
    WPCNDeriv sys.H
      (⟨sys.coordPoly i * P, 1⟩ :: ⟨(1 - sys.coordPoly i) * Q, 1⟩ :: rest)
      (⟨P * Q, 1⟩ ::
        ⟨sys.coordPoly i * (P * (1 - Q)), 1⟩ ::
        ⟨(1 - sys.coordPoly i) * (Q * (1 - P)), 1⟩ :: rest) := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  let z := sys.coordPoly i
  let zb := 1 - z
  have hneg1 : (-1 : Fq) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  -- 1. Split [z * P, 1] on Q -> [z * (P * Q), 1], [z * (P * (1 - Q)), 1]
  let T1 := (z * P) * (Q ^ (Fintype.card Fq - 1) - 1)
  have heq_t1 : HEquiv sys.H T1 (MvPolynomial.C (-1 : Fq) * (z * (P * (1 - Q)))) := by
    intro α hα
    dsimp only [T1]
    simp only [map_mul, map_sub, map_pow, map_one, map_neg]
    rcases hQ α hα with hq0 | hq1
    · rw [hq0, zero_pow_card_sub_one Fq]; ring
    · rw [hq1, FiniteField.pow_card_sub_one_eq_one (1 : Fq) one_ne_zero]; ring
  have heq_m1 : HEquiv sys.H ((z * P) * Q) (z * (P * Q)) := fun α _ => by simp only [map_mul]; ring
  have htail1 : AllNonnegWeights ((⟨zb * Q, 1⟩ : WPoly Fq σ) :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩
  have hL0 : AllNonnegWeights (⟨z * P, 1⟩ :: ⟨zb * Q, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, htail1⟩
  have hL1 : AllNonnegWeights (⟨(z * P) * Q, 1⟩ :: ⟨T1, 1⟩ :: ⟨zb * Q, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, htail1⟩⟩
  have hp1 : (⟨(z * P) * Q, 1⟩ :: ⟨T1, 1⟩ :: ⟨zb * Q, 1⟩ :: rest).Perm
      (⟨T1, 1⟩ :: ⟨(z * P) * Q, 1⟩ :: ⟨zb * Q, 1⟩ :: rest) := List.Perm.swap _ _ _
  have htail1_u : AllNonnegWeights ((⟨(z * P) * Q, 1⟩ : WPoly Fq σ) :: ⟨zb * Q, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, htail1⟩
  have hL2 : AllNonnegWeights
      (⟨MvPolynomial.C (-1 : Fq) * (z * (P * (1 - Q))), 1⟩ ::
        ⟨(z * P) * Q, 1⟩ :: ⟨zb * Q, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, htail1_u⟩
  let d_u1 := wpcN_unscale_nonzero sys.H hneg1 (z * (P * (1 - Q))) h1 htail1_u
  have hp2 : (⟨z * (P * (1 - Q)), 1⟩ :: ⟨(z * P) * Q, 1⟩ :: ⟨zb * Q, 1⟩ :: rest).Perm
      (⟨(z * P) * Q, 1⟩ :: ⟨zb * Q, 1⟩ :: ⟨z * (P * (1 - Q)), 1⟩ :: rest) :=
    perm_by_count fun _ => by simp only [List.count_cons]; omega
  have hL3 : AllNonnegWeights
      (⟨z * (P * Q), 1⟩ :: ⟨zb * Q, 1⟩ :: ⟨z * (P * (1 - Q)), 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1,
      (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩⟩
  have hp3 : (⟨z * (P * Q), 1⟩ :: ⟨zb * Q, 1⟩ :: ⟨z * (P * (1 - Q)), 1⟩ :: rest).Perm
      (⟨zb * Q, 1⟩ :: ⟨z * (P * Q), 1⟩ :: ⟨z * (P * (1 - Q)), 1⟩ :: rest) := List.Perm.swap _ _ _
  let d_part1 : WPCNDeriv sys.H (⟨z * P, 1⟩ :: ⟨zb * Q, 1⟩ :: rest)
      (⟨zb * Q, 1⟩ :: ⟨z * (P * Q), 1⟩ :: ⟨z * (P * (1 - Q)), 1⟩ :: rest) :=
    (WPCNDeriv.step ⟨.split (z * P) Q 1 _, hL0, hL1⟩
      (.step ⟨.foldUnfold (.perm hp1), hL1, hL1.perm hp1⟩
        (.step ⟨.hEquiv T1 _ 1 _ heq_t1, hL1.perm hp1, hL2⟩ d_u1))).append
      (WPCNDeriv.step ⟨.foldUnfold (.perm hp2), d_u1.rhs_nonneg, d_u1.rhs_nonneg.perm hp2⟩
        (.step ⟨.hEquiv _ (z * (P * Q)) 1 _ heq_m1, d_u1.rhs_nonneg.perm hp2, hL3⟩
          (.step ⟨.foldUnfold (.perm hp3), hL3, hL3.perm hp3⟩ (.refl _ (hL3.perm hp3)))))
  -- 2. Split [zb * Q, 1] on P -> [zb * (P * Q), 1], [zb * (Q * (1 - P)), 1]
  let rest2 : List (WPoly Fq σ) := ⟨z * (P * Q), 1⟩ :: ⟨z * (P * (1 - Q)), 1⟩ :: rest
  have hrest2 : AllNonnegWeights rest2 :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩
  let T2 := (zb * Q) * (P ^ (Fintype.card Fq - 1) - 1)
  have heq_t2 : HEquiv sys.H T2 (MvPolynomial.C (-1 : Fq) * (zb * (Q * (1 - P)))) := by
    intro α hα
    dsimp only [T2]
    simp only [map_mul, map_sub, map_pow, map_one, map_neg]
    rcases hP α hα with hp0 | hp1_v
    · rw [hp0, zero_pow_card_sub_one Fq]; ring
    · rw [hp1_v, FiniteField.pow_card_sub_one_eq_one (1 : Fq) one_ne_zero]; ring
  have heq_m2 : HEquiv sys.H ((zb * Q) * P) (zb * (P * Q)) :=
    fun α _ => by simp only [map_mul]; ring
  have hM1 : AllNonnegWeights (⟨(zb * Q) * P, 1⟩ :: ⟨T2, 1⟩ :: rest2) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest2⟩⟩
  have hq1 : (⟨(zb * Q) * P, 1⟩ :: ⟨T2, 1⟩ :: rest2).Perm
      (⟨T2, 1⟩ :: ⟨(zb * Q) * P, 1⟩ :: rest2) := List.Perm.swap _ _ _
  have htail2_u : AllNonnegWeights ((⟨(zb * Q) * P, 1⟩ : WPoly Fq σ) :: rest2) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, hrest2⟩
  have hM2 : AllNonnegWeights
      (⟨MvPolynomial.C (-1 : Fq) * (zb * (Q * (1 - P))), 1⟩ :: ⟨(zb * Q) * P, 1⟩ :: rest2) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, htail2_u⟩
  let d_u2 := wpcN_unscale_nonzero sys.H hneg1 (zb * (Q * (1 - P))) h1 htail2_u
  have hq2 : (⟨zb * (Q * (1 - P)), 1⟩ :: ⟨(zb * Q) * P, 1⟩ :: rest2).Perm
      (⟨(zb * Q) * P, 1⟩ :: ⟨z * (P * Q), 1⟩ ::
        ⟨z * (P * (1 - Q)), 1⟩ :: ⟨zb * (Q * (1 - P)), 1⟩ :: rest) := by
    dsimp only [rest2]
    exact perm_by_count fun _ => by simp only [List.count_cons]; omega
  let tail_fin : List (WPoly Fq σ) :=
    ⟨z * (P * (1 - Q)), 1⟩ :: ⟨zb * (Q * (1 - P)), 1⟩ :: rest
  have htail_fin : AllNonnegWeights tail_fin :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩
  have hM3 : AllNonnegWeights (⟨zb * (P * Q), 1⟩ :: ⟨z * (P * Q), 1⟩ :: tail_fin) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, htail_fin⟩⟩
  -- 3. Disjoint sum of [zb * (P * Q), 1] and [z * (P * Q), 1] -> [P * Q, 1]!
  have hdisj_z : HEquiv sys.H ((zb * (P * Q)) * (z * (P * Q))) 0 := by
    intro α hα
    obtain ⟨b, rfl⟩ := (sys.compat_iff α).mp hα
    dsimp only [zb, z]
    simp only [map_mul, map_sub, map_one, map_zero, sys.eval_coordPoly]
    cases b i <;> simp
  have hadd_z : HEquiv sys.H (zb * (P * Q) + z * (P * Q)) (P * Q) :=
    fun α _ => by dsimp only [zb]; simp only [map_add, map_mul, map_sub, map_one]; ring
  let d_ds := wpcN_disjoint_sum hdisj_z h1 htail_fin
  have hM4 : AllNonnegWeights (⟨P * Q, 1⟩ :: tail_fin) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, htail_fin⟩
  exact d_part1.append
    ((WPCNDeriv.step ⟨.split (zb * Q) P 1 rest2, d_part1.rhs_nonneg, hM1⟩
      (.step ⟨.foldUnfold (.perm hq1), hM1, hM1.perm hq1⟩
        (.step ⟨.hEquiv T2 _ 1 _ heq_t2, hM1.perm hq1, hM2⟩ d_u2))).append
      ((WPCNDeriv.step ⟨.foldUnfold (.perm hq2), d_u2.rhs_nonneg, d_u2.rhs_nonneg.perm hq2⟩
        (.step ⟨.hEquiv _ (zb * (P * Q)) 1 _ heq_m2, d_u2.rhs_nonneg.perm hq2, hM3⟩ d_ds)).append
        (WPCNDeriv.step ⟨.hEquiv _ (P * Q) 1 tail_fin hadd_z, d_ds.rhs_nonneg, hM4⟩
          (.refl _ hM4))))

/-- Coordinate-independent `R` output of pairing two equal-length sorted chains `Ps` and `Qs`. -/
@[reducible] def pairChainsR {Fq σ : Type} [CommRing Fq] :
    List (MvPolynomial σ Fq) → List (MvPolynomial σ Fq) → List (WPoly Fq σ)
  | P :: Ps, Q :: Qs => ⟨P * Q, 1⟩ :: pairChainsR Ps Qs
  | _, _ => []

/-- Polarized residual `T` output of pairing two equal-length sorted chains `Ps` and `Qs`. -/
@[reducible] def pairChainsT {Fq σ : Type} [Field Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (i : Fin n) :
    List (MvPolynomial σ Fq) → List (MvPolynomial σ Fq) → List (WPoly Fq σ)
  | P :: Ps, Q :: Qs =>
      ⟨sys.coordPoly i * (P * (1 - Q)), 1⟩ ::
        ⟨(1 - sys.coordPoly i) * (Q * (1 - P)), 1⟩ ::
        pairChainsT sys i Ps Qs
  | [], Qs => guardedUnitWPolys (1 - sys.coordPoly i) Qs
  | Ps, [] => guardedUnitWPolys (sys.coordPoly i) Ps

/-- Constructive `wPC_{F_q, N}` derivation pairing `guardedUnitWPolys z Ps` and
`guardedUnitWPolys (1 - z) Qs` into `pairChainsR Ps Qs ++ pairChainsT sys i Ps Qs`. -/
def wpcN_pairChains {Fq σ : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (i : Fin n)
    (Ps Qs : List (MvPolynomial σ Fq))
    (hPs : ∀ P ∈ Ps, IsBoolValued sys.H P) (hQs : ∀ Q ∈ Qs, IsBoolValued sys.H Q) :
    WPCNDeriv sys.H
      (guardedUnitWPolys (sys.coordPoly i) Ps ++ guardedUnitWPolys (1 - sys.coordPoly i) Qs)
      (pairChainsR Ps Qs ++ pairChainsT sys i Ps Qs) := by
  let z := sys.coordPoly i
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  induction Ps generalizing Qs with
  | nil =>
      exact WPCNDeriv.refl (H := sys.H) _ (guardedUnitWPolys_nonneg _ Qs)
  | cons P Ps_tl ih =>
      cases Qs with
      | nil =>
          have hnil_eq : guardedUnitWPolys z (P :: Ps_tl) ++ [] =
              guardedUnitWPolys z (P :: Ps_tl) := List.append_nil _
          exact (WPCNDeriv.refl (H := sys.H) _
            (guardedUnitWPolys_nonneg z (P :: Ps_tl))).castLeft hnil_eq
      | cons Q Qs_tl =>
          have hP : IsBoolValued sys.H P := hPs P List.mem_cons_self
          have hQ : IsBoolValued sys.H Q := hQs Q List.mem_cons_self
          let rest_in := guardedUnitWPolys z Ps_tl ++ guardedUnitWPolys (1 - z) Qs_tl
          have hrest_in_nn : AllNonnegWeights rest_in :=
            (allNonnegWeights_append _ _).mpr
              ⟨guardedUnitWPolys_nonneg _ _, guardedUnitWPolys_nonneg _ _⟩
          have hp_front : (guardedUnitWPolys z (P :: Ps_tl) ++
              guardedUnitWPolys (1 - z) (Q :: Qs_tl)).Perm
              (⟨z * P, 1⟩ :: ⟨(1 - z) * Q, 1⟩ :: rest_in) := by
            dsimp only [guardedUnitWPolys, rest_in]
            exact perm_by_count fun _ => by
              simp only [List.count_append, List.count_cons]; omega
          have hL0 : AllNonnegWeights
              (guardedUnitWPolys z (P :: Ps_tl) ++ guardedUnitWPolys (1 - z) (Q :: Qs_tl)) :=
            (allNonnegWeights_append _ _).mpr
              ⟨guardedUnitWPolys_nonneg _ _, guardedUnitWPolys_nonneg _ _⟩
          let d_hd := wpcN_pair_half_item sys i hP hQ hrest_in_nn
          let d_sub := ih Qs_tl
            (fun x hx => hPs x (List.mem_cons_of_mem _ hx))
            (fun x hx => hQs x (List.mem_cons_of_mem _ hx))
          let w_pq : WPoly Fq σ := ⟨P * Q, 1⟩
          let w_t1 : WPoly Fq σ := ⟨z * (P * (1 - Q)), 1⟩
          let w_t0 : WPoly Fq σ := ⟨(1 - z) * (Q * (1 - P)), 1⟩
          let d_sub1 := (wpcN_cons_head w_t0 h1 d_sub).1
          let d_sub2 := (wpcN_cons_head w_t1 h1 d_sub1).1
          let d_sub3 := (wpcN_cons_head w_pq h1 d_sub2).1
          have hp_back : (w_pq :: w_t1 :: w_t0 ::
              (pairChainsR Ps_tl Qs_tl ++ pairChainsT sys i Ps_tl Qs_tl)).Perm
              (pairChainsR (P :: Ps_tl) (Q :: Qs_tl) ++
                pairChainsT sys i (P :: Ps_tl) (Q :: Qs_tl)) := by
            dsimp only [pairChainsR, pairChainsT, w_pq, w_t1, w_t0, z]
            exact perm_by_count fun _ => by
              simp only [List.count_append, List.count_cons]; omega
          have hfin_nn := d_sub3.rhs_nonneg.perm hp_back
          exact ((WPCNDeriv.step ⟨.foldUnfold (.perm hp_front), hL0, hL0.perm hp_front⟩
            d_hd).append d_sub3).append
            (WPCNDeriv.step ⟨.foldUnfold (.perm hp_back), d_sub3.rhs_nonneg, hfin_nn⟩
              (.refl _ hfin_nn))

/-- Exact min-cost theorem for `pairChainsR` and `pairChainsT` on sorted `{0, 1}` chains `Ps, Qs`:
at every Boolean assignment `b : Fin n → Bool`, `costAssignNat (sys.embed b) (pairChainsR Ps Qs)`
equals `min (cost(unitWPolys Ps)) (cost(unitWPolys Qs))`, and on the minimizing branch `v : Bool`
the residual `pairChainsT sys i Ps Qs` has `costAssignNat = 0`! -/
theorem pairChains_cost_eq_min {Fq σ : Type} [Field Fq] [DecidableEq Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (i : Fin n)
    {Ps Qs : List (MvPolynomial σ Fq)} (hlen : Ps.length = Qs.length)
    (hPs_sort : IsSortedBoolChain sys.H Ps) (hQs_sort : IsSortedBoolChain sys.H Qs)
    (hPs_ind : ∀ P ∈ Ps, IndepOfCoord sys i P) (hQs_ind : ∀ Q ∈ Qs, IndepOfCoord sys i Q)
    (b : Fin n → Bool) :
    costAssignNat (sys.embed b) (pairChainsR Ps Qs) =
      min (costAssignNat (sys.embed b) (unitWPolys Ps))
        (costAssignNat (sys.embed b) (unitWPolys Qs)) ∧
    ∃ v : Bool,
      costAssignNat (sys.embed (Function.update b i v)) (pairChainsT sys i Ps Qs) = 0 := by
  have hα : HCompat sys.H (sys.embed b) := sys.embed_compat b
  -- First prove costAssignNat (pairChainsR Ps Qs) = min (cost Ps) (cost Qs) by counting k < len
  have hR_min : ∀ (As Bs : List (MvPolynomial σ Fq)), As.length = Bs.length →
      IsSortedBoolChain sys.H As → IsSortedBoolChain sys.H Bs →
      costAssignNat (sys.embed b) (pairChainsR As Bs) =
        min (costAssignNat (sys.embed b) (unitWPolys As))
          (costAssignNat (sys.embed b) (unitWPolys Bs)) := by
    intro As
    induction As with
    | nil =>
        intro Bs hL _ _
        cases Bs with
        | nil => rfl
        | cons _ _ => simp at hL
    | cons A As_tl ih =>
        intro Bs hL hA_s hB_s
        cases Bs with
        | nil => simp at hL
        | cons B Bs_tl =>
            have hL_tl : As_tl.length = Bs_tl.length := Nat.succ.inj hL
            have hA_b : IsBoolValued sys.H A :=
              isBoolValued_of_mem_sortedBoolChain hA_s A List.mem_cons_self
            have hB_b : IsBoolValued sys.H B :=
              isBoolValued_of_mem_sortedBoolChain hB_s B List.mem_cons_self
            have hAs_s : IsSortedBoolChain sys.H As_tl := by
              cases As_tl with | nil => trivial | cons _ _ => exact hA_s.2.2
            have hBs_s : IsSortedBoolChain sys.H Bs_tl := by
              cases Bs_tl with | nil => trivial | cons _ _ => exact hB_s.2.2
            have hrec := ih Bs_tl hL_tl hAs_s hBs_s
            dsimp only [pairChainsR, unitWPolys, List.map_cons]
            rw [costAssignNat_cons, costAssignNat_cons, costAssignNat_cons, hrec]
            dsimp only [itemCostNat]
            rw [map_mul]
            have hA0_imp : MvPolynomial.eval (sys.embed b) A = 0 →
                costAssignNat (sys.embed b) (unitWPolys As_tl) = 0 := by
              intro hA0
              by_contra hne
              have hpos : 0 < costAssignNat (sys.embed b) (unitWPolys (A :: As_tl)) := by
                dsimp only [unitWPolys, List.map_cons]
                rw [costAssignNat_cons]; omega
              have h1 := (sortedBoolChain_eval_eq_one_iff_idx_lt hA_s hα 0
                (Nat.zero_lt_succ _)).mpr hpos
              simp only [List.getElem_cons_zero] at h1
              exact zero_ne_one (hA0.symm.trans h1)
            have hB0_imp : MvPolynomial.eval (sys.embed b) B = 0 →
                costAssignNat (sys.embed b) (unitWPolys Bs_tl) = 0 := by
              intro hB0
              by_contra hne
              have hpos : 0 < costAssignNat (sys.embed b) (unitWPolys (B :: Bs_tl)) := by
                dsimp only [unitWPolys, List.map_cons]
                rw [costAssignNat_cons]; omega
              have h1 := (sortedBoolChain_eval_eq_one_iff_idx_lt hB_s hα 0
                (Nat.zero_lt_succ _)).mpr hpos
              simp only [List.getElem_cons_zero] at h1
              exact zero_ne_one (hB0.symm.trans h1)
            have h10 : (1 : Fq) ≠ 0 := one_ne_zero
            rcases hA_b _ hα with ha0 | ha1 <;> rcases hB_b _ hα with hb0 | hb1
            · simp [ha0, hb0, hA0_imp ha0, hB0_imp hb0]
            · simp [ha0, hb1, hA0_imp ha0]
            · simp [ha1, hb0, hB0_imp hb0]
            · have h1t : (1 : Int).toNat = 1 := rfl
              simp only [ha1, hb1, mul_one, h10, ↓reduceIte, h1t]
              omega
  refine ⟨hR_min Ps Qs hlen hPs_sort hQs_sort, ?_⟩
  -- Choose v = true if cost(Ps) ≤ cost(Qs) (so at b_true, z = 1 and P_k = 1 -> Q_k = 1!),
  -- else choose v = false (so at b_false, 1 - z = 1 and Q_k = 1 -> P_k = 1!)
  by_cases hle : costAssignNat (sys.embed b) (unitWPolys Ps) ≤
      costAssignNat (sys.embed b) (unitWPolys Qs)
  · refine ⟨true, ?_⟩
    -- At update b i true: 1 - z = 0, and whenever P_k = 1 (k < cost Ps ≤ cost Qs), Q_k = 1 so 1 - Q_k = 0!
    have himp : ∀ k : Nat, (hkP : k < Ps.length) → (hkQ : k < Qs.length) →
        MvPolynomial.eval (sys.embed b) (Ps[k]) *
          (1 - MvPolynomial.eval (sys.embed b) (Qs[k])) = 0 := by
      intro k hkP hkQ
      have hPk_b : IsBoolValued sys.H (Ps[k]) :=
        isBoolValued_of_mem_sortedBoolChain hPs_sort _ (List.getElem_mem hkP)
      rcases hPk_b _ hα with hp0 | hp1
      · simp [hp0]
      · have hltP : k < costAssignNat (sys.embed b) (unitWPolys Ps) :=
          (sortedBoolChain_eval_eq_one_iff_idx_lt hPs_sort hα k hkP).mp hp1
        have hltQ : k < costAssignNat (sys.embed b) (unitWPolys Qs) := Nat.lt_of_lt_of_le hltP hle
        have hq1 : MvPolynomial.eval (sys.embed b) (Qs[k]) = 1 :=
          (sortedBoolChain_eval_eq_one_iff_idx_lt hQs_sort hα k hkQ).mpr hltQ
        simp [hq1]
    -- Show every item in pairChainsT evaluates to 0 at update b i true
    have hallT0 : ∀ (As Bs : List (MvPolynomial σ Fq)), As.length = Bs.length →
        (∀ A ∈ As, IndepOfCoord sys i A) → (∀ B ∈ Bs, IndepOfCoord sys i B) →
        (∀ k : Nat, (hkA : k < As.length) → (hkB : k < Bs.length) →
          MvPolynomial.eval (sys.embed b) (As[k]) *
            (1 - MvPolynomial.eval (sys.embed b) (Bs[k])) = 0) →
        costAssignNat (sys.embed (Function.update b i true)) (pairChainsT sys i As Bs) = 0 := by
      intro As
      induction As with
      | nil =>
          intro Bs hL _ _ _
          cases Bs with
          | nil => rfl
          | cons _ _ => simp at hL
      | cons A As_tl ih_t =>
          intro Bs hL hAi hBi hzero
          cases Bs with
          | nil => simp at hL
          | cons B Bs_tl =>
              dsimp only [pairChainsT]
              rw [costAssignNat_cons, costAssignNat_cons]
              have htail0 := ih_t Bs_tl (Nat.succ.inj hL)
                (fun x hx => hAi x (List.mem_cons_of_mem _ hx))
                (fun x hx => hBi x (List.mem_cons_of_mem _ hx))
                (fun k hkA hkB => hzero (k + 1) (Nat.succ_lt_succ hkA) (Nat.succ_lt_succ hkB))
              rw [htail0]
              have hz_true : MvPolynomial.eval (sys.embed (Function.update b i true))
                  (sys.coordPoly i) = 1 := by
                simp [sys.eval_coordPoly]
              have hA_ev := hAi A List.mem_cons_self b true
              have hB_ev := hBi B List.mem_cons_self b true
              have h0_ab := hzero 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              simp only [List.getElem_cons_zero] at h0_ab
              dsimp only [itemCostNat]
              simp only [map_mul, map_sub, map_one, hz_true, hA_ev, hB_ev, h0_ab,
                mul_zero, sub_self, zero_mul, ↓reduceIte]
    exact hallT0 Ps Qs hlen hPs_ind hQs_ind himp
  · refine ⟨false, ?_⟩
    have hle' : costAssignNat (sys.embed b) (unitWPolys Qs) ≤
        costAssignNat (sys.embed b) (unitWPolys Ps) := by omega
    have himp : ∀ k : Nat, (hkP : k < Ps.length) → (hkQ : k < Qs.length) →
        MvPolynomial.eval (sys.embed b) (Qs[k]) *
          (1 - MvPolynomial.eval (sys.embed b) (Ps[k])) = 0 := by
      intro k hkP hkQ
      have hQk_b : IsBoolValued sys.H (Qs[k]) :=
        isBoolValued_of_mem_sortedBoolChain hQs_sort _ (List.getElem_mem hkQ)
      rcases hQk_b _ hα with hq0 | hq1
      · simp [hq0]
      · have hltQ : k < costAssignNat (sys.embed b) (unitWPolys Qs) :=
          (sortedBoolChain_eval_eq_one_iff_idx_lt hQs_sort hα k hkQ).mp hq1
        have hltP : k < costAssignNat (sys.embed b) (unitWPolys Ps) := Nat.lt_of_lt_of_le hltQ hle'
        have hp1 : MvPolynomial.eval (sys.embed b) (Ps[k]) = 1 :=
          (sortedBoolChain_eval_eq_one_iff_idx_lt hPs_sort hα k hkP).mpr hltP
        simp [hp1]
    have hallT0 : ∀ (As Bs : List (MvPolynomial σ Fq)), As.length = Bs.length →
        (∀ A ∈ As, IndepOfCoord sys i A) → (∀ B ∈ Bs, IndepOfCoord sys i B) →
        (∀ k : Nat, (hkA : k < As.length) → (hkB : k < Bs.length) →
          MvPolynomial.eval (sys.embed b) (Bs[k]) *
            (1 - MvPolynomial.eval (sys.embed b) (As[k])) = 0) →
        costAssignNat (sys.embed (Function.update b i false)) (pairChainsT sys i As Bs) = 0 := by
      intro As
      induction As with
      | nil =>
          intro Bs hL _ _ _
          cases Bs with
          | nil => rfl
          | cons _ _ => simp at hL
      | cons A As_tl ih_t =>
          intro Bs hL hAi hBi hzero
          cases Bs with
          | nil => simp at hL
          | cons B Bs_tl =>
              dsimp only [pairChainsT]
              rw [costAssignNat_cons, costAssignNat_cons]
              have htail0 := ih_t Bs_tl (Nat.succ.inj hL)
                (fun x hx => hAi x (List.mem_cons_of_mem _ hx))
                (fun x hx => hBi x (List.mem_cons_of_mem _ hx))
                (fun k hkA hkB => hzero (k + 1) (Nat.succ_lt_succ hkA) (Nat.succ_lt_succ hkB))
              rw [htail0]
              have hz_false : MvPolynomial.eval (sys.embed (Function.update b i false))
                  (sys.coordPoly i) = 0 := by
                simp [sys.eval_coordPoly]
              have hA_ev := hAi A List.mem_cons_self b false
              have hB_ev := hBi B List.mem_cons_self b false
              have h0_ba := hzero 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              simp only [List.getElem_cons_zero] at h0_ba
              dsimp only [itemCostNat]
              simp only [map_mul, map_sub, map_one, hz_false, hA_ev, hB_ev, h0_ba,
                mul_zero, zero_mul, ↓reduceIte]
    exact hallT0 Ps Qs hlen hPs_ind hQs_ind himp

/-- **`Lemmas 4.4 & 6.3` (All-`F_q` `(x_i, H)`-Saturation Theorem — `wpcN_saturate_coord`):**
For EVERY finite field `Fq`, EVERY `sys : BoolCoordSystem Fq σ n`, EVERY coordinate `i : Fin n`,
and EVERY non-negative multiset `S` (`AllNonnegWeights S`), there exist `R, T : List (WPoly Fq σ)`
and a `wPC_{F_q, N}` derivation `S ⊢ R ++ T` such that:
1. Every polynomial in `R` is independent of coordinate `i` (`IndepOfCoord sys i`) and preserves
   all prior coordinate independences `IndepOfCoord sys j` (`j ≠ i`) already satisfied by `S`.
2. For every Boolean assignment `b : Fin n → Bool`,
   `costAssignNat (sys.embed b) R = min (cost(update b i false, S)) (cost(update b i true, S))`.
3. For every `b : Fin n → Bool`, there exists `v : Bool` such that the extension `b' = update b i v`
   achieves `costAssignNat (sys.embed b') T = 0` and
   `costAssignNat (sys.embed b') (R ++ T) = costAssignNat (sys.embed b') R`. -/
theorem wpcN_saturate_coord {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (i : Fin n)
    (S : List (WPoly Fq σ)) (hS : AllNonnegWeights S) :
    ∃ (R T : List (WPoly Fq σ)) (_d : WPCNDeriv sys.H S (R ++ T)),
      AllNonnegWeights R ∧
      AllNonnegWeights T ∧
      (∀ item ∈ R, IndepOfCoord sys i item.poly) ∧
      (∀ j : Fin n, (∀ item ∈ S, IndepOfCoord sys j item.poly) →
        ∀ item ∈ R, IndepOfCoord sys j item.poly) ∧
      (∀ b : Fin n → Bool,
        costAssignNat (sys.embed b) R =
          min (costAssignNat (sys.embed (Function.update b i false)) S)
            (costAssignNat (sys.embed (Function.update b i true)) S)) ∧
      (∀ b : Fin n → Bool, ∃ v : Bool,
        costAssignNat (sys.embed (Function.update b i v)) T = 0 ∧
        costAssignNat (sys.embed (Function.update b i v)) (R ++ T) =
          costAssignNat (sys.embed (Function.update b i v)) R) := by
  let z := sys.coordPoly i
  -- 1. Flatten weights to unit items and normalize to {0, 1} Fermat indicators
  let d_flat := (wpcN_to_unitWPolys sys.H S hS).1
  let ps0 := flattenPolys S
  let ps := ps0.map (fun p => p ^ (Fintype.card Fq - 1))
  let d_ind := wpcN_unitWPolys_to_indicators sys.H ps0
  have hps_bool : ∀ p ∈ ps, IsBoolValued sys.H p := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact isBoolValued_pow_card_sub_one sys.H q
  -- 2. Polarize along coordinate i into z-guarded and (1 - z)-guarded lists
  let d_pol := wpcN_polarize_list sys i ps
  let As_raw := ps.map (cofactorBool sys i true)
  let Bs_raw := ps.map (cofactorBool sys i false)
  have hAs_bool : ∀ A ∈ As_raw, IsBoolValued sys.H A := by
    intro A hA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
    exact (cofactorBool_props sys i true (hps_bool p hp)).2.2
  have hBs_bool : ∀ B ∈ Bs_raw, IsBoolValued sys.H B := by
    intro B hB
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hB
    exact (cofactorBool_props sys i false (hps_bool p hp)).2.2
  have hAs_ind : ∀ A ∈ As_raw, IndepOfCoord sys i A := by
    intro A hA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
    exact (cofactorBool_props sys i true (hps_bool p hp)).2.1
  have hBs_ind : ∀ B ∈ Bs_raw, IndepOfCoord sys i B := by
    intro B hB
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hB
    exact (cofactorBool_props sys i false (hps_bool p hp)).2.1
  -- 3. Sort both guarded chains
  let Ps := sortBoolChainPolys As_raw
  let Qs := sortBoolChainPolys Bs_raw
  let d_sortA := wpcN_guarded_sortBoolChain z As_raw hAs_bool
  let d_sortB := wpcN_guarded_sortBoolChain (1 - z) Bs_raw hBs_bool
  let d_sortA_ctx := d_sortA.addContext (guardedUnitWPolys (1 - z) Bs_raw)
    (guardedUnitWPolys_nonneg _ _)
  have hp_swap_halves : (guardedUnitWPolys z Ps ++ guardedUnitWPolys (1 - z) Bs_raw).Perm
      (guardedUnitWPolys (1 - z) Bs_raw ++ guardedUnitWPolys z Ps) :=
    List.perm_append_comm
  let d_sortB_ctx := d_sortB.addContext (guardedUnitWPolys z Ps) (guardedUnitWPolys_nonneg _ _)
  have hp_swap_back : (guardedUnitWPolys (1 - z) Qs ++ guardedUnitWPolys z Ps).Perm
      (guardedUnitWPolys z Ps ++ guardedUnitWPolys (1 - z) Qs) :=
    List.perm_append_comm
  have hPs_bool : ∀ P ∈ Ps, IsBoolValued sys.H P :=
    isBoolValued_of_mem_sortedBoolChain (sortBoolChainPolys_props hAs_bool).2
  have hQs_bool : ∀ Q ∈ Qs, IsBoolValued sys.H Q :=
    isBoolValued_of_mem_sortedBoolChain (sortBoolChainPolys_props hBs_bool).2
  -- 4. Pair sorted chains Ps and Qs into R = pairChainsR Ps Qs and T = pairChainsT sys i Ps Qs
  let d_pair := wpcN_pairChains sys i Ps Qs hPs_bool hQs_bool
  let R := pairChainsR Ps Qs
  let T := pairChainsT sys i Ps Qs
  let d_total : WPCNDeriv sys.H S (R ++ T) :=
    d_flat.append
      (d_ind.append
        (d_pol.append
          (d_sortA_ctx.append
            ((WPCNDeriv.step ⟨.foldUnfold (.perm hp_swap_halves), d_sortA_ctx.rhs_nonneg,
                d_sortA_ctx.rhs_nonneg.perm hp_swap_halves⟩ d_sortB_ctx).append
              (WPCNDeriv.step ⟨.foldUnfold (.perm hp_swap_back), d_sortB_ctx.rhs_nonneg,
                  d_sortB_ctx.rhs_nonneg.perm hp_swap_back⟩ d_pair)))))
  have hRT_nn := d_total.rhs_nonneg
  obtain ⟨hR_nn, hT_nn⟩ := (allNonnegWeights_append R T).mp hRT_nn
  have hPs_ind : ∀ P ∈ Ps, IndepOfCoord sys i P := indepOfCoord_sortBoolChainPolys hAs_ind
  have hQs_ind : ∀ Q ∈ Qs, IndepOfCoord sys i Q := indepOfCoord_sortBoolChainPolys hBs_ind
  have hR_ind_of : ∀ (j : Fin n), (∀ P ∈ Ps, IndepOfCoord sys j P) →
      (∀ Q ∈ Qs, IndepOfCoord sys j Q) → ∀ item ∈ R, IndepOfCoord sys j item.poly := by
    intro j hjP hjQ
    have hrec : ∀ (As Bs : List (MvPolynomial σ Fq)),
        (∀ A ∈ As, IndepOfCoord sys j A) → (∀ B ∈ Bs, IndepOfCoord sys j B) →
        ∀ item ∈ pairChainsR As Bs, IndepOfCoord sys j item.poly := by
      intro As
      induction As with
      | nil => intro Bs _ _ _ hm; cases Bs <;> cases hm
      | cons A As_tl ih_r =>
          intro Bs hA hB item hm
          cases Bs with
          | nil => cases hm
          | cons B Bs_tl =>
              rcases List.mem_cons.mp hm with rfl | htl
              · intro b v
                dsimp only
                rw [map_mul, hA A List.mem_cons_self b v,
                  hB B List.mem_cons_self b v, ← map_mul]
              · exact ih_r Bs_tl (fun x hx => hA x (List.mem_cons_of_mem _ hx))
                  (fun x hx => hB x (List.mem_cons_of_mem _ hx)) item htl
    exact hrec Ps Qs hjP hjQ
  have hR_ind_i : ∀ item ∈ R, IndepOfCoord sys i item.poly :=
    hR_ind_of i hPs_ind hQs_ind
  -- Prior coordinate independence preservation j
  have hR_pres_j : ∀ j : Fin n, (∀ item ∈ S, IndepOfCoord sys j item.poly) →
      ∀ item ∈ R, IndepOfCoord sys j item.poly := by
    intro j hjS
    by_cases hji : j = i
    · subst hji; exact hR_ind_i
    · have hflat_j : ∀ (L : List (WPoly Fq σ)),
          (∀ item ∈ L, IndepOfCoord sys j item.poly) →
          ∀ q ∈ flattenPolys L, IndepOfCoord sys j q := by
        intro L
        induction L with
        | nil => intro _ _ hm; cases hm
        | cons it tl ih_s =>
            intro hL q hq
            simp only [flattenPolys, List.mem_append, List.mem_replicate] at hq
            rcases hq with ⟨_, rfl⟩ | htl
            · exact hL it List.mem_cons_self
            · exact ih_s (fun x hx => hL x (List.mem_cons_of_mem _ hx)) q htl
      have hps0_j : ∀ q ∈ ps0, IndepOfCoord sys j q := hflat_j S hjS
      have hps_j : ∀ p ∈ ps, IndepOfCoord sys j p := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        intro b v
        simp only [map_pow, hps0_j q hq b v]
      have hcof_j : ∀ (v_i : Bool) {p : MvPolynomial σ Fq}, IndepOfCoord sys j p →
          IndepOfCoord sys j (cofactorBool sys i v_i p) := by
        intro v_i p hpj b v_j
        simp only [cofactorBool, eval_interpBool]
        have hcomm : Function.update (Function.update b j v_j) i v_i =
            Function.update (Function.update b i v_i) j v_j :=
          Function.update_comm hji v_j v_i b
        rw [hcomm, hpj (Function.update b i v_i) v_j]
      have hAs_j : ∀ A ∈ As_raw, IndepOfCoord sys j A := by
        intro A hA
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
        exact hcof_j true (hps_j p hp)
      have hBs_j : ∀ B ∈ Bs_raw, IndepOfCoord sys j B := by
        intro B hB
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hB
        exact hcof_j false (hps_j p hp)
      exact hR_ind_of j (indepOfCoord_sortBoolChainPolys hAs_j)
        (indepOfCoord_sortBoolChainPolys hBs_j)
  -- Cost comparison between unitWPolys Ps (resp. Qs) and S at update b i true (resp. false)
  have hlen_PQ : Ps.length = Qs.length := by
    rw [(sortBoolChainPolys_props hAs_bool).1, (sortBoolChainPolys_props hBs_bool).1]
    simp [As_raw, Bs_raw]
  have hcost_Ps : ∀ b : Fin n → Bool,
      costAssignNat (sys.embed b) (unitWPolys Ps) =
        costAssignNat (sys.embed (Function.update b i true)) S := by
    intro b
    have hsortA := wpcNDeriv_costAssignNat (wpcN_guarded_sortBoolChain (1 : MvPolynomial σ Fq)
      As_raw hAs_bool) (sys.embed_compat b)
    rw [guardedUnitWPolys_one, guardedUnitWPolys_one] at hsortA
    rw [hsortA]
    have hAs_cost : costAssignNat (sys.embed b) (unitWPolys As_raw) =
        costAssignNat (sys.embed (Function.update b i true)) (unitWPolys ps) := by
      dsimp only [As_raw]
      clear * - sys i b
      induction ps with
      | nil => rfl
      | cons p tl ih =>
          simp only [List.map_cons, unitWPolys] at ih ⊢
          rw [costAssignNat_cons, costAssignNat_cons, ih]
          simp [itemCostNat, cofactorBool]
    rw [hAs_cost]
    have hup_c := sys.embed_compat (Function.update b i true)
    rw [wpcNDeriv_costAssignNat d_ind hup_c, wpcNDeriv_costAssignNat d_flat hup_c]
  have hcost_Qs : ∀ b : Fin n → Bool,
      costAssignNat (sys.embed b) (unitWPolys Qs) =
        costAssignNat (sys.embed (Function.update b i false)) S := by
    intro b
    have hsortB := wpcNDeriv_costAssignNat (wpcN_guarded_sortBoolChain (1 : MvPolynomial σ Fq)
      Bs_raw hBs_bool) (sys.embed_compat b)
    rw [guardedUnitWPolys_one, guardedUnitWPolys_one] at hsortB
    rw [hsortB]
    have hBs_cost : costAssignNat (sys.embed b) (unitWPolys Bs_raw) =
        costAssignNat (sys.embed (Function.update b i false)) (unitWPolys ps) := by
      dsimp only [Bs_raw]
      clear * - sys i b
      induction ps with
      | nil => rfl
      | cons p tl ih =>
          simp only [List.map_cons, unitWPolys] at ih ⊢
          rw [costAssignNat_cons, costAssignNat_cons, ih]
          simp [itemCostNat, cofactorBool]
    rw [hBs_cost]
    have hup_c := sys.embed_compat (Function.update b i false)
    rw [wpcNDeriv_costAssignNat d_ind hup_c, wpcNDeriv_costAssignNat d_flat hup_c]
  refine ⟨R, T, d_total, hR_nn, hT_nn, hR_ind_i, hR_pres_j, fun b => ?_, fun b => ?_⟩
  · have hpmin := (pairChains_cost_eq_min sys i hlen_PQ
      (sortBoolChainPolys_props hAs_bool).2 (sortBoolChainPolys_props hBs_bool).2
      hPs_ind hQs_ind b).1
    rw [hpmin, hcost_Ps b, hcost_Qs b, Nat.min_comm]
  · obtain ⟨v, hv0⟩ := (pairChains_cost_eq_min sys i hlen_PQ
      (sortBoolChainPolys_props hAs_bool).2 (sortBoolChainPolys_props hBs_bool).2
      hPs_ind hQs_ind b).2
    refine ⟨v, hv0, ?_⟩
    rw [costAssignNat_append, hv0, Nat.add_zero]

/-- Syntactic `(x_i, H_bool)`-Saturation Corollary (`wpcN_saturate_hBool_syntactic`):
On `H_bool Fq (Fin n)`, every item in the saturated core `R` can be rewritten via `restrictVar0 i`
so that variable `i` does not occur syntactically (`i ∉ item.poly.vars`)! -/
theorem wpcN_saturate_hBool_syntactic {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n : Nat} (i : Fin n) (S : List (WPoly Fq (Fin n))) (hS : AllNonnegWeights S) :
    ∃ (R T : List (WPoly Fq (Fin n))) (_d : WPCNDeriv (H_bool Fq (Fin n)) S (R ++ T)),
      AllNonnegWeights R ∧
      AllNonnegWeights T ∧
      (∀ item ∈ R, i ∉ item.poly.vars) ∧
      (∀ b : Fin n → Bool,
        costAssignNat (boolEmbed b) R =
          min (costAssignNat (boolEmbed (Function.update b i false)) S)
            (costAssignNat (boolEmbed (Function.update b i true)) S)) ∧
      (∀ b : Fin n → Bool, ∃ v : Bool,
        costAssignNat (boolEmbed (Function.update b i v)) T = 0) := by
  obtain ⟨R₀, T, d₀, hR₀_nn, hT_nn, hR₀_ind, _, hmin, hzero⟩ :=
    wpcN_saturate_coord (boolCoord_hBool Fq n) i S hS
  -- Replace each item.poly in R₀ with restrictVar0 i item.poly via hEquiv!
  have hstrip : ∀ (L : List (WPoly Fq (Fin n))), AllNonnegWeights L →
      (∀ it ∈ L, IndepOfCoord (boolCoord_hBool Fq n) i it.poly) →
      ∃ (L' : List (WPoly Fq (Fin n))) (_d' : WPCNDeriv (H_bool Fq (Fin n)) L L'),
        AllNonnegWeights L' ∧
        (∀ it ∈ L', i ∉ it.poly.vars) ∧
        (∀ b : Fin n → Bool, costAssignNat (boolEmbed b) L' = costAssignNat (boolEmbed b) L) := by
    intro L
    induction L with
    | nil =>
        intro _ _
        exact ⟨[], .refl [] allNonnegWeights_nil, allNonnegWeights_nil,
          fun _ hm => False.elim (List.not_mem_nil hm), fun _ => rfl⟩
    | cons it tl ih =>
        intro hL_nn hL_ind
        obtain ⟨hit_nn, htl_nn⟩ := (allNonnegWeights_cons _ _).mp hL_nn
        obtain ⟨tl', d_tl, htl'_nn, htl'_vars, htl'_cost⟩ :=
          ih htl_nn (fun x hx => hL_ind x (List.mem_cons_of_mem _ hx))
        have hit_ind := hL_ind it List.mem_cons_self
        have heq0 : HEquiv (H_bool Fq (Fin n)) it.poly (restrictVar0 i it.poly) :=
          ((bbl23_e6_indep_equivalences i it.poly).2.2.1.mp hit_ind).1
        let it' : WPoly Fq (Fin n) := ⟨restrictVar0 i it.poly, it.weight⟩
        let d_cons := (wpcN_cons_head it hit_nn d_tl).1
        have hout_nn : AllNonnegWeights (it' :: tl') :=
          (allNonnegWeights_cons _ _).mpr ⟨hit_nn, htl'_nn⟩
        let d_step : WPCNDeriv (H_bool Fq (Fin n)) (it :: tl') (it' :: tl') :=
          WPCNDeriv.step ⟨.hEquiv it.poly (restrictVar0 i it.poly) it.weight tl' heq0,
            d_cons.rhs_nonneg, hout_nn⟩ (.refl _ hout_nn)
        refine ⟨it' :: tl', d_cons.append d_step, hout_nn, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact not_mem_vars_restrictVar0 i it.poly
          · exact htl'_vars x hrest
        · intro b
          exact wpcNDeriv_costAssignNat (d_cons.append d_step) (hCompat_boolEmbed b)
  obtain ⟨R, dR, hR_nn, hR_vars, hR_cost⟩ := hstrip R₀ hR₀_nn hR₀_ind
  let d_full := d₀.append (dR.addContext T hT_nn)
  refine ⟨R, T, d_full, hR_nn, hT_nn, hR_vars, fun b => ?_, fun b => ?_⟩
  · dsimp only [boolCoord_hBool] at hmin
    rw [hR_cost b, hmin b]
  · obtain ⟨v, hv, _⟩ := hzero b
    exact ⟨v, hv⟩

/-- **`Lemma 4.5` (Multi-Coordinate Prefix Elimination with `[BBL23-E4]` `addContext` —
`wpcN_saturate_prefix`):**
Eliminating the first `k` coordinates (`j.val < k`, `k ≤ n`) threads inactive layers `T` via
`WPCNDeriv.addContext` (`[BBL23-E4]`), deriving `F ⊢ R_k ++ T_k` where every item in `R_k` is
independent of all coordinates `< k`, every `b` has `costAssignNat (sys.embed b) R_k` bounded below
by `costH sys.H F`, and every partial assignment on `{k, ..., n - 1}` extends to a `0`-cost
assignment on `T_k` (attaining `costAssignNat (sys.embed b*) F = costAssignNat (sys.embed b*) R_k`). -/
theorem wpcN_saturate_prefix {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (F : List (WPoly Fq σ)) (hF : AllNonnegWeights F) :
    ∀ k : Nat, k ≤ n →
      ∃ (R T : List (WPoly Fq σ)) (_d : WPCNDeriv sys.H F (R ++ T)),
        AllNonnegWeights R ∧
        AllNonnegWeights T ∧
        (∀ (j : Fin n), j.val < k → ∀ item ∈ R, IndepOfCoord sys j item.poly) ∧
        (∀ b : Fin n → Bool, ∃ b' : Fin n → Bool,
          (∀ (j : Fin n), k ≤ j.val → b' j = b j) ∧
          costAssignNat (sys.embed b') F = costAssignNat (sys.embed b) R) := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨F, [], ?_, hF, allNonnegWeights_nil, ?_, ?_⟩
      · simpa only [List.append_nil] using WPCNDeriv.refl (H := sys.H) F hF
      · intro j hj; omega
      · intro b; exact ⟨b, fun _ _ => rfl, rfl⟩
  | succ m ih =>
      intro hmn
      obtain ⟨R_m, T_m, d_m, hRm_nn, hTm_nn, hRm_ind, hRm_ext⟩ := ih (Nat.le_of_succ_le hmn)
      let i_m : Fin n := ⟨m, hmn⟩
      obtain ⟨R_next, T_step, d_step, hRn_nn, hTs_nn, hRn_i, hRn_pres, hRn_min, _⟩ :=
        wpcN_saturate_coord sys i_m R_m hRm_nn
      -- Thread passive context T_m via [BBL23-E4] addContext!
      let d_lifted := d_step.addContext T_m hTm_nn
      have hassoc : (R_next ++ T_step) ++ T_m = R_next ++ (T_step ++ T_m) :=
        List.append_assoc R_next T_step T_m
      let d_next : WPCNDeriv sys.H F (R_next ++ (T_step ++ T_m)) :=
        d_m.append (d_lifted.castRight hassoc)
      have hTnext_nn : AllNonnegWeights (T_step ++ T_m) :=
        (allNonnegWeights_append _ _).mpr ⟨hTs_nn, hTm_nn⟩
      refine ⟨R_next, T_step ++ T_m, d_next, hRn_nn, hTnext_nn, ?_, ?_⟩
      · intro j hj item hitem
        by_cases hjm : j.val = m
        · have hjeq : j = i_m := Fin.ext hjm
          subst hjeq
          exact hRn_i item hitem
        · have hjlt : j.val < m := by omega
          exact hRn_pres j (hRm_ind j hjlt) item hitem
      · intro b
        rw [hRn_min b]
        by_cases hle : costAssignNat (sys.embed (Function.update b i_m false)) R_m ≤
            costAssignNat (sys.embed (Function.update b i_m true)) R_m
        · rw [Nat.min_eq_left hle]
          obtain ⟨b', hb'_hi, hb'_cost⟩ := hRm_ext (Function.update b i_m false)
          refine ⟨b', fun j hjk => ?_, hb'_cost⟩
          have hjm : m ≤ j.val := by omega
          have hjne : j ≠ i_m := fun h => by subst h; dsimp only [i_m] at hjk; omega
          rw [hb'_hi j hjm, Function.update_of_ne hjne]
        · have hle' : costAssignNat (sys.embed (Function.update b i_m true)) R_m ≤
              costAssignNat (sys.embed (Function.update b i_m false)) R_m := by omega
          rw [Nat.min_eq_right hle']
          obtain ⟨b', hb'_hi, hb'_cost⟩ := hRm_ext (Function.update b i_m true)
          refine ⟨b', fun j hjk => ?_, hb'_cost⟩
          have hjm : m ≤ j.val := by omega
          have hjne : j ≠ i_m := fun h => by subst h; dsimp only [i_m] at hjk; omega
          rw [hb'_hi j hjm, Function.update_of_ne hjne]

/-- Fold `c` identical copies `List.replicate c ⟨1, 1⟩` at the head of `rest` into `⟨1, (c : Int)⟩ :: rest`
in `wPC_{F_q, N}` (using `zeroWeightUnfold 1` when `c = 0`, and `fold` when `c ≥ 1`; simultaneously
`IsSumOnly` AND `IsSplitOnly`). -/
def wpcN_fold_ones {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (c : Nat)
    {rest : List (WPoly Fq σ)} (hrest : AllNonnegWeights rest) :
    { d : WPCNDeriv H (List.replicate c (⟨1, 1⟩ : WPoly Fq σ) ++ rest) (⟨1, (c : Int)⟩ :: rest) //
      d.toWPCZDeriv.IsSumOnly ∧ d.toWPCZDeriv.IsSplitOnly } := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  induction c with
  | zero =>
      have hout : AllNonnegWeights (⟨1, (0 : Int)⟩ :: rest) :=
        (allNonnegWeights_cons _ _).mpr ⟨le_rfl, hrest⟩
      exact ⟨.step ⟨.foldUnfold (.zeroWeightUnfold 1 rest), hrest, hout⟩ (.refl _ hout),
        ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | succ m ih =>
      obtain ⟨d_sub, hsum_s, hspl_s⟩ := ih
      obtain ⟨d_cons, hcons_flags⟩ := wpcN_cons_head (⟨1, 1⟩ : WPoly Fq σ) h1 d_sub
      have hm_nn : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
      have hsucc_nn : (0 : Int) ≤ ((m + 1 : Nat) : Int) := Int.natCast_nonneg (m + 1)
      have hL1 : AllNonnegWeights (⟨1, 1⟩ :: ⟨1, (m : Int)⟩ :: rest) :=
        (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨hm_nn, hrest⟩⟩
      have hL2 : AllNonnegWeights (⟨1, ((m + 1 : Nat) : Int)⟩ :: rest) :=
        (allNonnegWeights_cons _ _).mpr ⟨hsucc_nn, hrest⟩
      have hcast : (1 : Int) + (m : Int) = ((m + 1 : Nat) : Int) := by push_cast; omega
      have hfold_st : FoldUnfoldStep (⟨1, 1⟩ :: ⟨1, (m : Int)⟩ :: rest)
          (⟨1, ((m + 1 : Nat) : Int)⟩ :: rest) := by
        rw [← hcast]
        exact FoldUnfoldStep.fold 1 1 (m : Int) rest
      refine ⟨d_cons.append (.step ⟨.foldUnfold hfold_st, hL1, hL2⟩ (.refl _ hL2)), ?_, ?_⟩
      · rw [WPCNDeriv.toWPCZDeriv_append]
        exact WPCZDeriv.isSumOnly_append (hcons_flags.1 hsum_s) ⟨trivial, trivial⟩
      · rw [WPCNDeriv.toWPCZDeriv_append]
        exact WPCZDeriv.isSplitOnly_append (hcons_flags.2 hspl_s) ⟨trivial, trivial⟩

/-- Any two Boolean vectors `b₁, b₂ : Fin n → Bool` transform into one another by updating
coordinates `< k` once `b₁ j = b₂ j` holds for all `j ≥ k`. -/
private theorem eval_eq_of_all_indep {Fq σ : Type} [Field Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) {p : MvPolynomial σ Fq}
    (hind : ∀ i : Fin n, IndepOfCoord sys i p) (b₁ b₂ : Fin n → Bool) :
    MvPolynomial.eval (sys.embed b₁) p = MvPolynomial.eval (sys.embed b₂) p := by
  have hstep : ∀ k : Nat, k ≤ n → ∀ c : Fin n → Bool,
      (∀ j : Fin n, k ≤ j.val → c j = b₂ j) →
      MvPolynomial.eval (sys.embed c) p = MvPolynomial.eval (sys.embed b₂) p := by
    intro k
    induction k with
    | zero =>
        intro _ c hc
        have heq : c = b₂ := funext fun j => hc j (Nat.zero_le _)
        rw [heq]
    | succ m ih =>
        intro hmn c hc
        let i_m : Fin n := ⟨m, hmn⟩
        let c' := Function.update c i_m (b₂ i_m)
        have hev : MvPolynomial.eval (sys.embed c') p = MvPolynomial.eval (sys.embed c) p :=
          hind i_m c (b₂ i_m)
        rw [← hev]
        apply ih (Nat.le_of_succ_le hmn) c'
        intro j hjm
        by_cases hjeq : j.val = m
        · have hj : j = i_m := Fin.ext hjeq
          subst hj; simp [c']
        · have hjgt : m + 1 ≤ j.val := by omega
          have hjne : j ≠ i_m := fun h => by subst h; exact hjeq rfl
          dsimp only [c']
          rw [Function.update_of_ne hjne]
          exact hc j hjgt
  exact hstep n (Nat.le_refl n) b₁ (fun j hj => False.elim (Nat.not_lt.mpr hj j.isLt))

/-- Extract `[1, c]` from an all-coordinate-independent multiset `R` whose constant cost on
`sys.embed` is `≥ c`. -/
theorem wpcN_extract_constant_cost {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] {n : Nat}
    (sys : BoolCoordSystem Fq σ n) (R : List (WPoly Fq σ)) (hR : AllNonnegWeights R)
    (hind : ∀ (i : Fin n) (item : WPoly Fq σ), item ∈ R → IndepOfCoord sys i item.poly)
    {c : Nat} (hc : c ≤ costAssignNat (sys.embed (fun _ => false)) R) :
    ∃ (rest : List (WPoly Fq σ)) (_d : WPCNDeriv sys.H R (⟨1, (c : Int)⟩ :: rest)),
      AllNonnegWeights rest := by
  let b0 : Fin n → Bool := fun _ => false
  -- Flatten R to unitWPolys us; every u in us is independent of all coordinates!
  let d_flat := (wpcN_to_unitWPolys sys.H R hR).1
  let us := flattenPolys R
  have hflat_ind : ∀ (L : List (WPoly Fq σ)),
      (∀ (i : Fin n) (item : WPoly Fq σ), item ∈ L → IndepOfCoord sys i item.poly) →
      ∀ u ∈ flattenPolys L, ∀ i : Fin n, IndepOfCoord sys i u := by
    intro L
    induction L with
    | nil => intro _ _ hm; cases hm
    | cons it tl ih =>
        intro hL u hu i
        simp only [flattenPolys, List.mem_append, List.mem_replicate] at hu
        rcases hu with ⟨_, rfl⟩ | htl
        · exact hL i it List.mem_cons_self
        · exact ih (fun j x hx => hL j x (List.mem_cons_of_mem _ hx)) u htl i
  have hus_ind : ∀ u ∈ us, ∀ i : Fin n, IndepOfCoord sys i u := hflat_ind R hind
  -- Filter nonzero polynomials in us and rewrite each nonzero polynomial to 1 via hEquiv!
  have hconv : ∀ (xs : List (MvPolynomial σ Fq)),
      (∀ u ∈ xs, ∀ i : Fin n, IndepOfCoord sys i u) →
      ∃ (k : Nat) (_d_xs : WPCNDeriv sys.H (unitWPolys xs)
          (List.replicate k (⟨1, 1⟩ : WPoly Fq σ))),
        k = costAssignNat (sys.embed b0) (unitWPolys xs) := by
    intro xs
    induction xs with
    | nil =>
        intro _
        exact ⟨0, .refl [] allNonnegWeights_nil, rfl⟩
    | cons u tl ih =>
        intro hxs_ind
        have hu_ind : ∀ i : Fin n, IndepOfCoord sys i u := hxs_ind u List.mem_cons_self
        obtain ⟨k_tl, d_tl, hk_tl⟩ :=
          ih (fun x hx i => hxs_ind x (List.mem_cons_of_mem _ hx) i)
        have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
        let d_cons := (wpcN_cons_head ⟨u, 1⟩ h1 d_tl).1
        have hrep_nn : AllNonnegWeights (List.replicate k_tl (⟨1, 1⟩ : WPoly Fq σ)) := by
          intro x hx
          rw [List.mem_replicate] at hx
          rw [hx.2]; exact h1
        by_cases hu0 : MvPolynomial.eval (sys.embed b0) u = 0
        · have heq0 : HEquiv sys.H u 0 := by
            intro α hα
            obtain ⟨b, rfl⟩ := (sys.compat_iff α).mp hα
            rw [eval_eq_of_all_indep sys hu_ind b b0, hu0, map_zero]
          have hL_z : AllNonnegWeights (⟨0, 1⟩ :: List.replicate k_tl (⟨1, 1⟩ : WPoly Fq σ)) :=
            (allNonnegWeights_cons _ _).mpr ⟨h1, hrep_nn⟩
          let d_drop : WPCNDeriv sys.H
              (⟨u, 1⟩ :: List.replicate k_tl (⟨1, 1⟩ : WPoly Fq σ))
              (List.replicate k_tl (⟨1, 1⟩ : WPoly Fq σ)) :=
            .step ⟨.hEquiv u 0 1 _ heq0, d_cons.rhs_nonneg, hL_z⟩
              (.step ⟨.foldUnfold (.zeroPolyFold 1 _), hL_z, hrep_nn⟩ (.refl _ hrep_nn))
          refine ⟨k_tl, d_cons.append d_drop, ?_⟩
          dsimp only [unitWPolys]
          rw [costAssignNat_cons, ← hk_tl]
          simp [itemCostNat, hu0]
        · -- u(b0) = v ≠ 0, so u ≡_H C v, and unscaling v gives [1, 1]!
          set v := MvPolynomial.eval (sys.embed b0) u
          have heq_v : HEquiv sys.H u (MvPolynomial.C v * 1) := by
            intro α hα
            obtain ⟨b, rfl⟩ := (sys.compat_iff α).mp hα
            rw [eval_eq_of_all_indep sys hu_ind b b0]
            simp [v]
          have hL_v : AllNonnegWeights
              (⟨MvPolynomial.C v * 1, 1⟩ :: List.replicate k_tl (⟨1, 1⟩ : WPoly Fq σ)) :=
            (allNonnegWeights_cons _ _).mpr ⟨h1, hrep_nn⟩
          let d_unsc := wpcN_unscale_nonzero sys.H hu0 1 h1 hrep_nn
          let d_one : WPCNDeriv sys.H
              (⟨u, 1⟩ :: List.replicate k_tl (⟨1, 1⟩ : WPoly Fq σ))
              (List.replicate (k_tl + 1) (⟨1, 1⟩ : WPoly Fq σ)) :=
            .step ⟨.hEquiv u (MvPolynomial.C v * 1) 1 _ heq_v, d_cons.rhs_nonneg, hL_v⟩ d_unsc
          refine ⟨k_tl + 1, d_cons.append d_one, ?_⟩
          have h1t : (1 : Int).toNat = 1 := rfl
          dsimp only [unitWPolys, itemCostNat]
          rw [costAssignNat_cons, ← hk_tl]
          dsimp only [itemCostNat]
          split_ifs with hz
          · exact False.elim (hu0 hz)
          · simp only [h1t]; omega
  obtain ⟨k_tot, d_ones, hk_tot⟩ := hconv us hus_ind
  have hcost_flat := wpcNDeriv_costAssignNat d_flat (sys.embed_compat b0)
  have hck : c ≤ k_tot := by rw [hk_tot, hcost_flat]; exact hc
  have hsplit_rep : List.replicate k_tot (⟨1, 1⟩ : WPoly Fq σ) =
      List.replicate c (⟨1, 1⟩ : WPoly Fq σ) ++
        List.replicate (k_tot - c) (⟨1, 1⟩ : WPoly Fq σ) := by
    rw [← List.replicate_add]
    congr 1; omega
  have hrem_nn : AllNonnegWeights (List.replicate (k_tot - c) (⟨1, 1⟩ : WPoly Fq σ)) := by
    intro x hx
    rw [List.mem_replicate] at hx
    rw [hx.2]; exact Int.zero_le_ofNat 1
  let d_fold := (wpcN_fold_ones sys.H c hrem_nn).1
  exact ⟨List.replicate (k_tot - c) (⟨1, 1⟩ : WPoly Fq σ),
    (d_flat.append (d_ones.castRight hsplit_rep)).append d_fold, hrem_nn⟩

/-- **`Theorems 4.1 & 6.2` via `(x, H)`-Saturation (`wpcN_boolCoord_complete`):**
For EVERY finite field `Fq`, EVERY `sys : BoolCoordSystem Fq σ n` (`[Fintype σ]`), EVERY
non-negative weighted polynomial instance `F` (`AllNonnegWeights F`), and EVERY `c : Nat` with
`(c : WithTop Nat) ≤ costH sys.H F`, `(x, H)`-saturation derives `[1, c]` in `wPC_{F_q, N}`! -/
theorem wpcN_boolCoord_complete {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Fintype σ] {n : Nat} (sys : BoolCoordSystem Fq σ n)
    (F : List (WPoly Fq σ)) (hF : AllNonnegWeights F)
    {c : Nat} (hc : (c : WithTop Nat) ≤ costH sys.H F) :
    Nonempty (WPCNProofOf sys.H F ⟨1, (c : Int)⟩) := by
  obtain ⟨R_n, T_n, d_sat, hRn_nn, hTn_nn, hRn_ind, hRn_ext⟩ :=
    wpcN_saturate_prefix sys F hF n (Nat.le_refl n)
  have hall_ind : ∀ (i : Fin n) (item : WPoly Fq σ), item ∈ R_n → IndepOfCoord sys i item.poly :=
    fun i item hitem => hRn_ind i i.isLt item hitem
  obtain ⟨b_opt, _, hb_opt_eq⟩ := hRn_ext (fun _ => false)
  have hc_le_bopt : c ≤ costAssignNat (sys.embed b_opt) F :=
    (coe_le_costH_iff sys.H F c).mp hc (sys.embed b_opt) (sys.embed_compat b_opt)
  have hc_le_Rn : c ≤ costAssignNat (sys.embed (fun _ => false)) R_n := by
    rw [← hb_opt_eq]; exact hc_le_bopt
  obtain ⟨rest_R, d_ext, hrest_R_nn⟩ :=
    wpcN_extract_constant_cost sys R_n hRn_nn hall_ind hc_le_Rn
  let d_lifted := d_ext.addContext T_n hTn_nn
  have hassoc : (⟨1, (c : Int)⟩ :: rest_R) ++ T_n = ⟨1, (c : Int)⟩ :: (rest_R ++ T_n) := rfl
  exact ⟨⟨rest_R ++ T_n, d_sat.append (d_lifted.castRight hassoc)⟩⟩

/-- **`Theorem 6.2` / `Theorem 4.1` for `H_bool` (`wpcN_hBool_complete`):**
`wPC_{F_q, N}` is sound and MaxSAT-complete under `H_bool Fq (Fin n)` over EVERY finite field `Fq`:
`(c : WithTop Nat) ≤ costH (H_bool Fq (Fin n)) F ↔ Nonempty (WPCNProofOf (H_bool Fq (Fin n)) F ⟨1, c⟩)`. -/
theorem wpcN_hBool_complete {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] {n : Nat}
    (F : List (WPoly Fq (Fin n))) (hF : AllNonnegWeights F) (c : Nat) :
    (c : WithTop Nat) ≤ costH (H_bool Fq (Fin n)) F ↔
      Nonempty (WPCNProofOf (H_bool Fq (Fin n)) F ⟨1, (c : Int)⟩) := by
  constructor
  · exact wpcN_boolCoord_complete (boolCoord_hBool Fq n) F hF
  · rintro ⟨π⟩
    exact wpcN_sound_costH π

/-- **`Theorem 6.2` / `Theorem 4.1` for `H_twin` (`wpcN_hTwin_complete`):**
`wPC_{F_q, N}` is sound and MaxSAT-complete under `H_twin Fq n` over EVERY finite field `Fq`. -/
theorem wpcN_hTwin_complete {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] {n : Nat}
    (F : List (WPoly Fq (TwinVar n))) (hF : AllNonnegWeights F) (c : Nat) :
    (c : WithTop Nat) ≤ costH (H_twin Fq n) F ↔
      Nonempty (WPCNProofOf (H_twin Fq n) F ⟨1, (c : Int)⟩) := by
  constructor
  · exact wpcN_boolCoord_complete (boolCoord_hTwin Fq n) F hF
  · rintro ⟨π⟩
    exact wpcN_sound_costH π

/-- **`Theorem 4.1` for `H = ∅` over `ZMod 2` (`wpcN_f2_empty_complete`):**
`wPC_{ZMod 2, N}` is sound and MaxSAT-complete even for empty hard constraints `H = ∅`. -/
theorem wpcN_f2_empty_complete {n : Nat}
    (F : List (WPoly (ZMod 2) (Fin n))) (hF : AllNonnegWeights F) (c : Nat) :
    (c : WithTop Nat) ≤ costH (∅ : Set (MvPolynomial (Fin n) (ZMod 2))) F ↔
      Nonempty (WPCNProofOf (∅ : Set (MvPolynomial (Fin n) (ZMod 2))) F ⟨1, (c : Int)⟩) := by
  constructor
  · exact wpcN_boolCoord_complete (boolCoord_f2_empty n) F hF
  · rintro ⟨π⟩
    exact wpcN_sound_costH π

/-- Extract `[1, c]` via an `IsSumOnly` derivation from any sorted `{0, 1}` chain `unitWPolys chain`
whose cost on every `H`-compatible assignment is `≥ c`. -/
theorem wpcN_extract_from_sortedChain {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {H : Set (MvPolynomial σ Fq)} {α₀ : σ → Fq} (hα₀ : HCompat H α₀)
    {chain : List (MvPolynomial σ Fq)} (hchain_sort : IsSortedBoolChain H chain)
    {c : Nat} (hc_all : ∀ α : σ → Fq, HCompat H α → c ≤ costAssignNat α (unitWPolys chain)) :
    ∃ d_ext : WPCNDeriv H (unitWPolys chain) (⟨1, (c : Int)⟩ :: unitWPolys (chain.drop c)),
      d_ext.toWPCZDeriv.IsSumOnly := by
  have hcost_le_len : ∀ xs : List (MvPolynomial σ Fq),
      costAssignNat α₀ (unitWPolys xs) ≤ xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
        have h1t : (1 : Int).toNat = 1 := rfl
        dsimp only [unitWPolys]
        rw [costAssignNat_cons]
        dsimp only [itemCostNat]
        split_ifs
        · simp only [List.length_cons]; omega
        · simp only [h1t, List.length_cons]; omega
  have hclen : c ≤ chain.length := Nat.le_trans (hc_all α₀ hα₀) (hcost_le_len chain)
  have htake_eq1 : ∀ k : Nat, (hk : k < c) →
      HEquiv H (chain[k]'(Nat.lt_of_lt_of_le hk hclen)) 1 := by
    intro k hk α hα
    have hk_lt : k < costAssignNat α (unitWPolys chain) := Nat.lt_of_lt_of_le hk (hc_all α hα)
    rw [(sortedBoolChain_eval_eq_one_iff_idx_lt hchain_sort hα k
      (Nat.lt_of_lt_of_le hk hclen)).mpr hk_lt, map_one]
  have hall_take1 : ∀ p ∈ chain.take c, HEquiv H p 1 := by
    intro p hp
    obtain ⟨⟨k, hk_len⟩, rfl⟩ := List.mem_iff_get.mp hp
    have hk_c : k < c := by
      have htl := List.length_take_le c chain
      omega
    simpa [List.getElem_take] using htake_eq1 k hk_c
  have hto_ones : ∀ (xs : List (MvPolynomial σ Fq)), (∀ p ∈ xs, HEquiv H p 1) →
      ∃ d_xs : WPCNDeriv H (unitWPolys xs) (List.replicate xs.length (⟨1, 1⟩ : WPoly Fq σ)),
        d_xs.toWPCZDeriv.IsSumOnly := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨.refl [] allNonnegWeights_nil, trivial⟩
    | cons p tl ih =>
        intro hall
        obtain ⟨d_tl, hsum_tl⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
        obtain ⟨d_c, hc_f⟩ := wpcN_cons_head ⟨p, 1⟩ h1 d_tl
        have hrep : AllNonnegWeights (List.replicate (tl.length + 1) (⟨1, 1⟩ : WPoly Fq σ)) := by
          intro x hx; rw [List.mem_replicate] at hx; rw [hx.2]; exact h1
        let d_st : WPCNDeriv H (⟨p, 1⟩ :: List.replicate tl.length (⟨1, 1⟩ : WPoly Fq σ))
            (List.replicate (tl.length + 1) (⟨1, 1⟩ : WPoly Fq σ)) :=
          .step ⟨.hEquiv p 1 1 _ (hall p List.mem_cons_self), d_c.rhs_nonneg, hrep⟩
            (.refl _ hrep)
        refine ⟨d_c.append d_st, ?_⟩
        rw [WPCNDeriv.toWPCZDeriv_append]
        exact WPCZDeriv.isSumOnly_append (hc_f.1 hsum_tl) ⟨trivial, trivial⟩
  obtain ⟨d_ones_take, hsum_take⟩ := hto_ones (chain.take c) hall_take1
  have hrep_eq : List.replicate (chain.take c).length (⟨1, 1⟩ : WPoly Fq σ) =
      List.replicate c (⟨1, 1⟩ : WPoly Fq σ) := by
    rw [List.length_take_of_le hclen]
  let d_ones_c := d_ones_take.castRight hrep_eq
  have hsum_ones_c : d_ones_c.toWPCZDeriv.IsSumOnly :=
    isSumOnly_castRight hrep_eq hsum_take
  have hmap_split : unitWPolys chain =
      unitWPolys (chain.take c) ++ unitWPolys (chain.drop c) := by
    conv_lhs => rw [(List.take_append_drop c chain).symm]
    rw [unitWPolys_append]
  let d_lifted := d_ones_c.addContext (unitWPolys (chain.drop c)) (unitWPolys_nonneg _)
  have hsum_lifted : d_lifted.toWPCZDeriv.IsSumOnly := by
    dsimp only [d_lifted]
    rw [WPCNDeriv.toWPCZDeriv_addContext]
    exact WPCZDeriv.isSumOnly_addContext _ hsum_ones_c
  obtain ⟨d_fold, hsum_fold, _⟩ := wpcN_fold_ones H c (unitWPolys_nonneg (chain.drop c))
  let d_ext := (d_lifted.append d_fold).castLeft hmap_split
  refine ⟨d_ext, isSumOnly_castLeft hmap_split ?_⟩
  rw [WPCNDeriv.toWPCZDeriv_append]
  exact WPCZDeriv.isSumOnly_append hsum_lifted hsum_fold

/-- **General All-`H` All-`F_q` MaxSAT Completeness of `wPC_{F_q, N}` (`wpcN_general_complete`):**
Over EVERY finite field `Fq`, finite variable set `σ`, and satisfiable hard constraint set
`H ⊆ Fq[σ]` (`∃ α, HCompat H α`), `wPC_{F_q, N}` derives `[1, c]` iff `(c : WithTop Nat) ≤ costH H F`. -/
theorem wpcN_general_complete {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Fintype σ]
    {H : Set (MvPolynomial σ Fq)} (hsat : ∃ α : σ → Fq, HCompat H α)
    (F : List (WPoly Fq σ)) (hF : AllNonnegWeights F) (c : Nat) :
    (c : WithTop Nat) ≤ costH H F ↔ Nonempty (WPCNProofOf H F ⟨1, (c : Int)⟩) := by
  constructor
  · intro hc
    rcases hsat with ⟨α₀, hα₀⟩
    let d_flat := (wpcN_to_unitWPolys H F hF).1
    let ps0 := flattenPolys F
    let ps := ps0.map (fun p => p ^ (Fintype.card Fq - 1))
    let d_ind := wpcN_unitWPolys_to_indicators H ps0
    have hps_b : ∀ p ∈ ps, IsBoolValued H p := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact isBoolValued_pow_card_sub_one H q
    let chain := sortBoolChainPolys ps
    let d_sort_g := wpcN_guarded_sortBoolChain (1 : MvPolynomial σ Fq) ps hps_b
    let d_sort : WPCNDeriv H (unitWPolys ps) (unitWPolys chain) :=
      (d_sort_g.castLeft (guardedUnitWPolys_one ps).symm).castRight (guardedUnitWPolys_one chain)
    let d_chain := d_flat.append (d_ind.append d_sort)
    have hc_all : ∀ α : σ → Fq, HCompat H α → c ≤ costAssignNat α (unitWPolys chain) := by
      intro α hα
      rw [wpcNDeriv_costAssignNat d_chain hα]
      exact (coe_le_costH_iff H F c).mp hc α hα
    obtain ⟨d_ext, _⟩ :=
      wpcN_extract_from_sortedChain hα₀ (sortBoolChainPolys_props hps_b).2 hc_all
    exact ⟨⟨unitWPolys (chain.drop c), d_chain.append d_ext⟩⟩
  · rintro ⟨π⟩
    exact wpcN_sound_costH π

/-! ## Section 3: `[BBL23-E7]` & `[P2-BBL23-Fq]` (`sum`-Only MaxSAT Completeness IFF `q = 2`) -/

/-- Total weight of items in `L` that are nonzero at BOTH `α₀` and `α₁` (used to prove all-field
`split`-only incompleteness in `wPC_{F_q, N}`). -/
def fullSupportWeight {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α₀ α₁ : σ → Fq) : List (WPoly Fq σ) → Int
  | [] => 0
  | item :: rest =>
      (if MvPolynomial.eval α₀ item.poly ≠ 0 ∧ MvPolynomial.eval α₁ item.poly ≠ 0 then
        item.weight
      else 0) + fullSupportWeight α₀ α₁ rest

/-- `fullSupportWeight` is invariant under list permutation. -/
theorem fullSupportWeight_perm {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α₀ α₁ : σ → Fq) {L₁ L₂ : List (WPoly Fq σ)} (hp : L₁.Perm L₂) :
    fullSupportWeight α₀ α₁ L₁ = fullSupportWeight α₀ α₁ L₂ := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [fullSupportWeight, ih]
  | swap _ _ _ => simp only [fullSupportWeight]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- If `AllNonnegWeights L`, then `0 ≤ fullSupportWeight α₀ α₁ L`. -/
theorem fullSupportWeight_nonneg {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α₀ α₁ : σ → Fq) {L : List (WPoly Fq σ)} (hL : AllNonnegWeights L) :
    0 ≤ fullSupportWeight α₀ α₁ L := by
  induction L with
  | nil => exact le_rfl
  | cons it tl ih =>
      obtain ⟨hit, htl⟩ := (allNonnegWeights_cons _ _).mp hL
      have hrec := ih htl
      dsimp only [fullSupportWeight]
      split_ifs <;> omega

/-- Every `IsSplitOnly` `WPCNStep` is monotone non-increasing with respect to `fullSupportWeight`! -/
theorem wpcNStep_isSplitOnly_fullSupportWeight_le {Fq σ : Type} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {H : Set (MvPolynomial σ Fq)}
    {α₀ α₁ : σ → Fq} (hα₀ : HCompat H α₀) (hα₁ : HCompat H α₁)
    {L₁ L₂ : List (WPoly Fq σ)} (st : WPCNStep H L₁ L₂) (hspl : st.step.IsSplitOnly) :
    fullSupportWeight α₀ α₁ L₂ ≤ fullSupportWeight α₀ α₁ L₁ := by
  rcases st with ⟨zst, hL1, _⟩
  cases zst with
  | foldUnfold fu =>
      cases fu with
      | fold f u w rest =>
          dsimp only [fullSupportWeight]; split_ifs <;> omega
      | unfold f u w rest =>
          dsimp only [fullSupportWeight]; split_ifs <;> omega
      | zeroWeightFold f rest =>
          dsimp only [fullSupportWeight]; split_ifs <;> omega
      | zeroWeightUnfold f rest =>
          dsimp only [fullSupportWeight]; split_ifs <;> omega
      | zeroPolyFold w rest =>
          dsimp only [fullSupportWeight]; simp
      | zeroPolyUnfold w rest =>
          dsimp only [fullSupportWeight]; simp
      | perm hp =>
          rw [fullSupportWeight_perm α₀ α₁ hp]
  | hEquiv f g w rest heq =>
      simp only [fullSupportWeight, heq α₀ hα₀, heq α₁ hα₁]
      exact le_rfl
  | split f g w rest =>
      have hw : 0 ≤ w := ((allNonnegWeights_cons _ _).mp hL1).1
      dsimp only [fullSupportWeight]
      simp only [map_mul, map_sub, map_pow, map_one]
      split_ifs with h1 h2 h3 h3' h2' h3''
      · exfalso
        have hg0 : MvPolynomial.eval α₀ g ≠ 0 := right_ne_zero_of_mul h1.1
        have hzero : MvPolynomial.eval α₀ f *
            (MvPolynomial.eval α₀ g ^ (Fintype.card Fq - 1) - 1) = 0 := by
          rw [FiniteField.pow_card_sub_one_eq_one _ hg0, sub_self, mul_zero]
        exact h2.1 hzero
      · exfalso
        have hg0 : MvPolynomial.eval α₀ g ≠ 0 := right_ne_zero_of_mul h1.1
        have hzero : MvPolynomial.eval α₀ f *
            (MvPolynomial.eval α₀ g ^ (Fintype.card Fq - 1) - 1) = 0 := by
          rw [FiniteField.pow_card_sub_one_eq_one _ hg0, sub_self, mul_zero]
        exact h2.1 hzero
      · omega
      · exfalso
        exact h3' ⟨left_ne_zero_of_mul h1.1, left_ne_zero_of_mul h1.2⟩
      · omega
      · exfalso
        exact h3'' ⟨left_ne_zero_of_mul h2'.1, left_ne_zero_of_mul h2'.2⟩
      · omega
      · omega
  | sum _ _ _ _ =>
      exact False.elim hspl

/-- Multi-step monotonicity of `fullSupportWeight` across any `IsSplitOnly` `WPCNDeriv`. -/
theorem wpcNDeriv_isSplitOnly_fullSupportWeight_le {Fq σ : Type} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {H : Set (MvPolynomial σ Fq)}
    {α₀ α₁ : σ → Fq} (hα₀ : HCompat H α₀) (hα₁ : HCompat H α₁)
    {L₁ L₂ : List (WPoly Fq σ)} (d : WPCNDeriv H L₁ L₂) (hspl : d.toWPCZDeriv.IsSplitOnly) :
    fullSupportWeight α₀ α₁ L₂ ≤ fullSupportWeight α₀ α₁ L₁ := by
  induction d with
  | refl _ => exact le_rfl
  | step st rest ih =>
      exact le_trans (ih hspl.2) (wpcNStep_isSplitOnly_fullSupportWeight_le hα₀ hα₁ st hspl.1)

/-- **`[BBL23-E7]` Part 1: `split`-Only Incompleteness in `wPC_{F_q, N}` (`wpcN_splitOnly_not_complete`):**
Over EVERY finite field `Fq`, `F = [⟨X 0, 1⟩, ⟨1 - X 0, 1⟩]` under `H_bool Fq (Fin 1)` has
`costH = 1` (over `ZMod 2`, `1 - X 0 = X 0 + 1`), yet admits NO `IsSplitOnly` `wPC_{F_q, N}`
derivation of `[1, 1]`. -/
theorem wpcN_splitOnly_not_complete (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    let H := H_bool Fq (Fin 1)
    let F : List (WPoly Fq (Fin 1)) := [⟨MvPolynomial.X 0, 1⟩, ⟨1 - MvPolynomial.X 0, 1⟩]
    costH H F = (1 : WithTop Nat) ∧
      ¬ ∃ π : WPCNProofOf H F ⟨1, 1⟩, π.deriv.toWPCZDeriv.IsSplitOnly := by
  dsimp only
  let H := H_bool Fq (Fin 1)
  let F : List (WPoly Fq (Fin 1)) := [⟨MvPolynomial.X 0, 1⟩, ⟨1 - MvPolynomial.X 0, 1⟩]
  let α₀ : Fin 1 → Fq := boolEmbed (fun _ => false)
  let α₁ : Fin 1 → Fq := boolEmbed (fun _ => true)
  have hα₀ : HCompat H α₀ := hCompat_boolEmbed _
  have hα₁ : HCompat H α₁ := hCompat_boolEmbed _
  have hcost1 : ∀ α : Fin 1 → Fq, HCompat H α → costAssignNat α F = 1 := by
    intro α hα
    have h01 := (hCompat_hBool_iff α).mp hα 0
    dsimp only [F, costAssignNat, itemCostNat]
    simp only [map_sub, map_one, MvPolynomial.eval_X]
    have h10 : (1 : Fq) ≠ 0 := one_ne_zero
    rcases h01 with h0 | h1
    · simp [h0, h10]
    · simp [h1, h10]
  have hcostH : costH H F = (1 : WithTop Nat) := by
    apply le_antisymm
    · calc costH H F ≤ (costAssignNat α₀ F : WithTop Nat) := costH_le_costAssignNat F hα₀
        _ = (1 : WithTop Nat) := by rw [hcost1 α₀ hα₀]; rfl
    · exact (coe_le_costH_iff H F 1).mpr fun α hα => by rw [hcost1 α hα]
  refine ⟨hcostH, ?_⟩
  rintro ⟨π, hspl⟩
  have hle := wpcNDeriv_isSplitOnly_fullSupportWeight_le hα₀ hα₁ π.deriv hspl
  have hinit : fullSupportWeight α₀ α₁ F = 0 := by
    simp [F, fullSupportWeight, α₀, α₁, boolEmbed]
  have hfin : 1 ≤ fullSupportWeight α₀ α₁ (⟨1, 1⟩ :: π.rest) := by
    dsimp only [fullSupportWeight]
    have h10 : (1 : Fq) ≠ 0 := one_ne_zero
    simp only [map_one, ne_eq, h10, not_false_eq_true, and_self, ↓reduceIte]
    have hrest := fullSupportWeight_nonneg α₀ α₁
      ((allNonnegWeights_cons _ _).mp π.deriv.rhs_nonneg).2
    omega
  dsimp only [F] at hinit
  omega

/-- Over `ZMod 2`, `1 - X 0 = X 0 + 1`, giving the literal `{[x, 1], [x + 1, 1]}` `split`-only
counterexample in `wPC_{ZMod 2, N}` (`[BBL23-E7]`). -/
theorem wpcN_f2_splitOnly_x_and_x_add_one_not_complete :
    let H := H_bool (ZMod 2) (Fin 1)
    let F : List (WPoly (ZMod 2) (Fin 1)) := [⟨MvPolynomial.X 0, 1⟩, ⟨MvPolynomial.X 0 + 1, 1⟩]
    costH H F = (1 : WithTop Nat) ∧
      ¬ ∃ π : WPCNProofOf H F ⟨1, 1⟩, π.deriv.toWPCZDeriv.IsSplitOnly := by
  dsimp only
  have heq : (1 - (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))) = MvPolynomial.X 0 + 1 := by
    have h2 : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
      change (MvPolynomial.C (2 : ZMod 2) : MvPolynomial (Fin 1) (ZMod 2)) = 0
      have h20 : (2 : ZMod 2) = 0 := rfl
      rw [h20, map_zero]
    linear_combination -h2 * (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
  rw [← heq]
  exact wpcN_splitOnly_not_complete (ZMod 2)

/-- Total weight of `H`-nonzero polynomials (`¬ HEquiv H item.poly 0`) in `L`. -/
noncomputable def nonzeroPolyWeight {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) : List (WPoly Fq σ) → Int
  | [] => 0
  | item :: rest => by
      classical
      exact (if ¬ HEquiv H item.poly 0 then item.weight else 0) + nonzeroPolyWeight H rest

/-- Cons simplification for `nonzeroPolyWeight`. -/
theorem nonzeroPolyWeight_cons {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) (item : WPoly Fq σ) (rest : List (WPoly Fq σ)) :
    nonzeroPolyWeight H (item :: rest) =
      (by classical exact if ¬ HEquiv H item.poly 0 then item.weight else 0) +
        nonzeroPolyWeight H rest := rfl

/-- `nonzeroPolyWeight` is invariant under list permutation. -/
theorem nonzeroPolyWeight_perm {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) {L₁ L₂ : List (WPoly Fq σ)} (hp : L₁.Perm L₂) :
    nonzeroPolyWeight H L₁ = nonzeroPolyWeight H L₂ := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => rw [nonzeroPolyWeight_cons, nonzeroPolyWeight_cons, ih]
  | swap _ _ _ =>
      rw [nonzeroPolyWeight_cons, nonzeroPolyWeight_cons,
        nonzeroPolyWeight_cons, nonzeroPolyWeight_cons]
      omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- If `AllNonnegWeights L`, then `0 ≤ nonzeroPolyWeight H L`. -/
theorem nonzeroPolyWeight_nonneg {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) {L : List (WPoly Fq σ)} (hL : AllNonnegWeights L) :
    0 ≤ nonzeroPolyWeight H L := by
  classical
  induction L with
  | nil => exact le_rfl
  | cons it tl ih =>
      obtain ⟨hit, htl⟩ := (allNonnegWeights_cons _ _).mp hL
      have hrec := ih htl
      rw [nonzeroPolyWeight_cons]
      split_ifs <;> omega

/-- **Unified `IsSingletonSupport` Invariant (`[BBL23-E7]` & Cold-P2 `[P2-BBL23-Fq]`):**
Total weight of `H`-nonzero items in `L` is `≤ 1`, and every positive-weight `H`-nonzero item in
`L` is `H`-equivalent to `f₀`. -/
def IsSingletonSupport {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) (f₀ : MvPolynomial σ Fq) (L : List (WPoly Fq σ)) : Prop :=
  AllNonnegWeights L ∧
    nonzeroPolyWeight H L ≤ 1 ∧
    ∀ item ∈ L, 0 < item.weight → ¬ HEquiv H item.poly 0 → HEquiv H item.poly f₀

/-- Every `IsSumOnly` `WPCNStep` preserves `IsSingletonSupport H f₀` over EVERY finite field `Fq`! -/
theorem wpcNStep_isSumOnly_preserves_singletonSupport {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {f₀ : MvPolynomial σ Fq}
    {L₁ L₂ : List (WPoly Fq σ)} (st : WPCNStep H L₁ L₂) (hsum : st.step.IsSumOnly)
    (hinv : IsSingletonSupport H f₀ L₁) :
    IsSingletonSupport H f₀ L₂ := by
  classical
  obtain ⟨_, htot_le, heq_f0⟩ := hinv
  rcases st with ⟨zst, hL1, hL2⟩
  refine ⟨hL2, ?_, ?_⟩
  · -- Part 1: nonzeroPolyWeight H L₂ ≤ 1
    cases zst with
    | foldUnfold fu =>
        cases fu with
        | fold f u w rest =>
            simp only [nonzeroPolyWeight_cons] at htot_le ⊢
            split_ifs at htot_le ⊢ <;> omega
        | unfold f u w rest =>
            simp only [nonzeroPolyWeight_cons] at htot_le ⊢
            split_ifs at htot_le ⊢ <;> omega
        | zeroWeightFold f rest =>
            simp only [nonzeroPolyWeight_cons, ite_self, zero_add] at htot_le
            exact htot_le
        | zeroWeightUnfold f rest =>
            simp only [nonzeroPolyWeight_cons, ite_self, zero_add]
            exact htot_le
        | zeroPolyFold w rest =>
            have h0 : HEquiv H (0 : MvPolynomial σ Fq) 0 := HEquiv.refl H 0
            simp only [nonzeroPolyWeight_cons, h0, not_true_eq_false, ↓reduceIte, zero_add] at htot_le
            exact htot_le
        | zeroPolyUnfold w rest =>
            have h0 : HEquiv H (0 : MvPolynomial σ Fq) 0 := HEquiv.refl H 0
            simp only [nonzeroPolyWeight_cons, h0, not_true_eq_false, ↓reduceIte, zero_add]
            exact htot_le
        | perm hp =>
            rwa [← nonzeroPolyWeight_perm H hp]
    | hEquiv f g w rest heq =>
        have hiff : HEquiv H f 0 ↔ HEquiv H g 0 :=
          ⟨fun hf => heq.symm.trans hf, fun hg => heq.trans hg⟩
        simp only [nonzeroPolyWeight_cons, hiff] at htot_le ⊢
        exact htot_le
    | split _ _ _ _ =>
        exact False.elim hsum
    | sum f g w rest =>
        have hw : 0 ≤ w := ((allNonnegWeights_cons _ _).mp hL1).1
        have hrest_nn : AllNonnegWeights rest :=
          ((allNonnegWeights_cons _ _).mp ((allNonnegWeights_cons _ _).mp hL1).2).2
        have hrest_ge := nonzeroPolyWeight_nonneg H hrest_nn
        simp only [nonzeroPolyWeight_cons] at htot_le ⊢
        by_cases hw0 : w = 0
        · subst hw0
          simp only [ite_self, zero_add] at htot_le ⊢
          exact htot_le
        · have hw1 : 1 ≤ w := by omega
          by_cases hf0 : HEquiv H f 0
          · have hfg0 : HEquiv H (f * g) 0 := fun α hα => by
              simp [map_mul, hf0 α hα]
            have hth0 : HEquiv H (f * ((f + g) ^ (Fintype.card Fq - 1) - 1)) 0 := fun α hα => by
              simp [map_mul, hf0 α hα]
            have hadd_iff : HEquiv H (f + g) 0 ↔ HEquiv H g 0 := by
              constructor
              · intro h α hα
                have hs := h α hα
                simp only [map_add, hf0 α hα, map_zero, zero_add] at hs
                exact hs
              · intro h α hα
                simp [map_add, hf0 α hα, h α hα]
            simp only [hf0, hfg0, hth0, hadd_iff, not_true_eq_false, ↓reduceIte,
              zero_add] at htot_le ⊢
            exact htot_le
          · -- Since f ≢_H 0 and w ≥ 1, g MUST satisfy g ≡_H 0 (otherwise w + w + rest ≥ 2 > 1)!
            have hg0 : HEquiv H g 0 := by
              by_contra hgn0
              simp only [hf0, hgn0, not_false_eq_true, ↓reduceIte] at htot_le
              omega
            have hfg0 : HEquiv H (f * g) 0 := fun α hα => by
              simp [map_mul, hg0 α hα]
            have hth0 : HEquiv H (f * ((f + g) ^ (Fintype.card Fq - 1) - 1)) 0 := by
              intro α hα
              have hfg_add : MvPolynomial.eval α (f + g) = MvPolynomial.eval α f := by
                simp [map_add, hg0 α hα]
              simp only [map_mul, map_sub, map_pow, map_one, hfg_add]
              simpa [map_mul, map_sub, map_pow, map_one] using
                hEquiv_mul_pow_card_sub_one_sub_one H f α hα
            have hadd_n0 : ¬ HEquiv H (f + g) 0 := by
              intro h
              apply hf0
              intro α hα
              have hs := h α hα
              simp only [map_add, hg0 α hα, map_zero, add_zero] at hs
              exact hs
            simp only [hf0, hg0, hfg0, hth0, hadd_n0, not_true_eq_false, not_false_eq_true,
              ↓reduceIte, zero_add] at htot_le ⊢
            exact htot_le
  · -- Part 2: every positive-weight H-nonzero item in L₂ is H-equivalent to f₀
    intro item hmem hpos hn0
    cases zst with
    | foldUnfold fu =>
        cases fu with
        | fold f u w rest =>
            have hu : 0 ≤ u := ((allNonnegWeights_cons _ _).mp hL1).1
            have hw : 0 ≤ w :=
              ((allNonnegWeights_cons _ _).mp ((allNonnegWeights_cons _ _).mp hL1).2).1
            rcases List.mem_cons.mp hmem with rfl | hrest
            · by_cases hu0 : 0 < u
              · exact heq_f0 ⟨f, u⟩ List.mem_cons_self hu0 hn0
              · have hw_pos : 0 < w := by dsimp only at hpos; omega
                exact heq_f0 ⟨f, w⟩ (List.mem_cons_of_mem _ List.mem_cons_self) hw_pos hn0
            · exact heq_f0 item
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)) hpos hn0
        | unfold f u w rest =>
            have hu : 0 ≤ u := ((allNonnegWeights_cons _ _).mp hL2).1
            have hw : 0 ≤ w :=
              ((allNonnegWeights_cons _ _).mp ((allNonnegWeights_cons _ _).mp hL2).2).1
            rcases List.mem_cons.mp hmem with rfl | hmem2
            · exact heq_f0 ⟨f, u + w⟩ List.mem_cons_self (by dsimp only at hpos ⊢; omega) hn0
            · rcases List.mem_cons.mp hmem2 with rfl | hrest
              · exact heq_f0 ⟨f, u + w⟩ List.mem_cons_self
                  (by dsimp only at hpos ⊢; omega) hn0
              · exact heq_f0 item (List.mem_cons_of_mem _ hrest) hpos hn0
        | zeroWeightFold f rest =>
            exact heq_f0 item (List.mem_cons_of_mem _ hmem) hpos hn0
        | zeroWeightUnfold f rest =>
            rcases List.mem_cons.mp hmem with rfl | hrest
            · dsimp only at hpos; omega
            · exact heq_f0 item hrest hpos hn0
        | zeroPolyFold w rest =>
            exact heq_f0 item (List.mem_cons_of_mem _ hmem) hpos hn0
        | zeroPolyUnfold w rest =>
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact False.elim (hn0 (HEquiv.refl H 0))
            · exact heq_f0 item hrest hpos hn0
        | perm hp =>
            exact heq_f0 item (hp.symm.subset hmem) hpos hn0
    | hEquiv f g w rest heq =>
        rcases List.mem_cons.mp hmem with rfl | hrest
        · have hfn0 : ¬ HEquiv H f 0 := fun hf => hn0 (heq.symm.trans hf)
          exact heq.symm.trans (heq_f0 ⟨f, w⟩ List.mem_cons_self hpos hfn0)
        · exact heq_f0 item (List.mem_cons_of_mem _ hrest) hpos hn0
    | split _ _ _ _ =>
        exact False.elim hsum
    | sum f g w rest =>
        have hrest_nn : AllNonnegWeights rest :=
          ((allNonnegWeights_cons _ _).mp ((allNonnegWeights_cons _ _).mp hL1).2).2
        have hrest_ge := nonzeroPolyWeight_nonneg H hrest_nn
        simp only [nonzeroPolyWeight_cons] at htot_le
        rcases List.mem_cons.mp hmem with rfl | hm2
        · -- item = ⟨f + g, w⟩
          dsimp only at hpos hn0 ⊢
          by_cases hf0 : HEquiv H f 0
          · have hgn0 : ¬ HEquiv H g 0 := fun hg => hn0 fun α hα => by
              simp [map_add, hf0 α hα, hg α hα]
            have hgf0 := heq_f0 ⟨g, w⟩
              (List.mem_cons_of_mem _ List.mem_cons_self) hpos hgn0
            intro α hα
            simp [map_add, hf0 α hα, hgf0 α hα]
          · have hg0 : HEquiv H g 0 := by
              by_contra hgn0
              simp only [hf0, hgn0, not_false_eq_true, ↓reduceIte] at htot_le
              omega
            have hff0 := heq_f0 ⟨f, w⟩ List.mem_cons_self hpos hf0
            intro α hα
            simp [map_add, hff0 α hα, hg0 α hα]
        · rcases List.mem_cons.mp hm2 with rfl | hm3
          · -- item = ⟨f * g, w⟩: impossible because f ≡ 0 or g ≡ 0!
            dsimp only at hpos hn0
            exfalso
            by_cases hf0 : HEquiv H f 0
            · exact hn0 fun α hα => by simp [map_mul, hf0 α hα]
            · have hg0 : HEquiv H g 0 := by
                by_contra hgn0
                simp only [hf0, hgn0, not_false_eq_true, ↓reduceIte] at htot_le
                omega
              exact hn0 fun α hα => by simp [map_mul, hg0 α hα]
          · rcases List.mem_cons.mp hm3 with rfl | hrest
            · -- item = ⟨f * ((f + g)^{q-1} - 1), w⟩: also ≡_H 0!
              dsimp only at hpos hn0
              exfalso
              by_cases hf0 : HEquiv H f 0
              · exact hn0 fun α hα => by simp [map_mul, hf0 α hα]
              · have hg0 : HEquiv H g 0 := by
                  by_contra hgn0
                  simp only [hf0, hgn0, not_false_eq_true, ↓reduceIte] at htot_le
                  omega
                apply hn0
                intro α hα
                have hfg_add : MvPolynomial.eval α (f + g) = MvPolynomial.eval α f := by
                  simp [map_add, hg0 α hα]
                simp only [map_mul, map_sub, map_pow, map_one, hfg_add]
                simpa [map_mul, map_sub, map_pow, map_one] using
                  hEquiv_mul_pow_card_sub_one_sub_one H f α hα
            · exact heq_f0 item
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)) hpos hn0

/-- Multi-step invariance of `IsSingletonSupport H f₀` across any `IsSumOnly` `WPCNDeriv`. -/
theorem wpcNDeriv_isSumOnly_preserves_singletonSupport {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {f₀ : MvPolynomial σ Fq}
    {L₁ L₂ : List (WPoly Fq σ)} (d : WPCNDeriv H L₁ L₂) (hsum : d.toWPCZDeriv.IsSumOnly)
    (hinv : IsSingletonSupport H f₀ L₁) :
    IsSingletonSupport H f₀ L₂ := by
  induction d with
  | refl _ => exact hinv
  | step st rest ih =>
      exact ih hsum.2 (wpcNStep_isSumOnly_preserves_singletonSupport st hsum.1 hinv)

/-- **`[BBL23-E7]` Part 2: Step-Derivability Independence of `split` from `sum` in `wPC_{F_2, N}`
(`wpcN_f2_sumOnly_cannot_derive_xy`):**
In `wPC_{ZMod 2, N}` (under `H_bool (ZMod 2) (Fin 2)`), `1` `split` step derives `[X 0 * X 1, 1]`
from `[⟨X 0, 1⟩]`, whereas **NO** `IsSumOnly` `wPC_{ZMod 2, N}` derivation can derive
`[X 0 * X 1, 1]` from `[⟨X 0, 1⟩]`! -/
theorem wpcN_f2_sumOnly_cannot_derive_xy :
    let H := H_bool (ZMod 2) (Fin 2)
    let x : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
    Nonempty (WPCNProofOf H [⟨x, 1⟩] ⟨x * y, 1⟩) ∧
      ¬ ∃ π : WPCNProofOf H [⟨x, 1⟩] ⟨x * y, 1⟩, π.deriv.toWPCZDeriv.IsSumOnly := by
  dsimp only
  let H := H_bool (ZMod 2) (Fin 2)
  let x : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  -- 1. 1-step split derivation exists!
  have hL0 : AllNonnegWeights ([⟨x, 1⟩] : List (WPoly (ZMod 2) (Fin 2))) :=
    (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
  have hL1 : AllNonnegWeights
      ([⟨x * y, 1⟩, ⟨x * (y ^ (Fintype.card (ZMod 2) - 1) - 1), 1⟩] :
        List (WPoly (ZMod 2) (Fin 2))) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩⟩
  let π_split : WPCNProofOf H [⟨x, 1⟩] ⟨x * y, 1⟩ :=
    ⟨[⟨x * (y ^ (Fintype.card (ZMod 2) - 1) - 1), 1⟩],
      .step ⟨.split x y 1 [], hL0, hL1⟩ (.refl _ hL1)⟩
  refine ⟨⟨π_split⟩, ?_⟩
  -- 2. No IsSumOnly derivation exists by IsSingletonSupport!
  rintro ⟨π, hsum⟩
  have hx_n0 : ¬ HEquiv H x 0 := by
    intro h
    have h10 := h (boolEmbed (fun i => i == 0)) (hCompat_boolEmbed _)
    dsimp only [x] at h10
    simp only [MvPolynomial.eval_X, map_zero, boolEmbed] at h10
    revert h10; decide
  have hinit : IsSingletonSupport H x [⟨x, 1⟩] := by
    refine ⟨hL0, ?_, ?_⟩
    · classical
      simp [nonzeroPolyWeight, hx_n0]
    · intro item hm _ _
      simp only [List.mem_singleton] at hm
      subst hm; exact HEquiv.refl H x
  have hfin := wpcNDeriv_isSumOnly_preserves_singletonSupport π.deriv hsum hinit
  have hxy_n0 : ¬ HEquiv H (x * y) 0 := by
    intro h
    have h11 := h (boolEmbed (fun _ => true)) (hCompat_boolEmbed _)
    dsimp only [x, y] at h11
    simp only [map_mul, MvPolynomial.eval_X, map_zero, boolEmbed] at h11
    revert h11; decide
  have hxy_eq_x : HEquiv H (x * y) x :=
    hfin.2.2 ⟨x * y, 1⟩ List.mem_cons_self Int.zero_lt_one hxy_n0
  have hev := hxy_eq_x (boolEmbed (fun i => i == 0)) (hCompat_boolEmbed _)
  dsimp only [x, y] at hev
  simp only [map_mul, MvPolynomial.eval_X, boolEmbed] at hev
  revert hev; decide

/-- Over ANY finite field `Fq` with `Fintype.card Fq = 2`, every element `x : Fq` is `0` or `1`,
and `(1 : Fq) + 1 = 0`. -/
theorem card_eq_two_elem_zero_or_one_and_char_two {Fq : Type} [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 2) :
    (∀ x : Fq, x = 0 ∨ x = 1) ∧ ((1 : Fq) + 1 = 0) := by
  classical
  have hsub : ({(0 : Fq), 1} : Finset Fq) ⊆ Finset.univ := Finset.subset_univ _
  have hpair_card : ({(0 : Fq), 1} : Finset Fq).card = 2 :=
    Finset.card_pair zero_ne_one
  have huniv_eq : ({(0 : Fq), 1} : Finset Fq) = Finset.univ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_univ, hcard, hpair_card])
  have hall : ∀ x : Fq, x = 0 ∨ x = 1 := by
    intro x
    have hx : x ∈ ({(0 : Fq), 1} : Finset Fq) := by rw [huniv_eq]; exact Finset.mem_univ x
    simpa using hx
  refine ⟨hall, ?_⟩
  rcases hall ((1 : Fq) + 1) with h0 | h1
  · exact h0
  · exfalso
    have : (1 : Fq) = 0 := by linear_combination h1
    exact one_ne_zero this

/-- **2-Step `sum`-Only Boolean Uncrossing when `|Fq| = 2` (`wpcN_card_two_sumOnly_uncross`):**
For ANY finite field `Fq` with `Fintype.card Fq = 2` and ANY hard set `H`, TWO `sum` steps (plus
structural `hEquiv`, `fold`/`unfold`, `zeroPolyFold`) derive
`[f, 1], [g, 1] ⊢_{sum} [f + g - f * g, 1], [f * g, 1]` (`IsSumOnly`!). -/
def wpcN_card_two_sumOnly_uncross {Fq σ : Type} [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 2) (H : Set (MvPolynomial σ Fq))
    (f g : MvPolynomial σ Fq)
    {rest : List (WPoly Fq σ)} (hrest : AllNonnegWeights rest) :
    { d : WPCNDeriv H (⟨f, 1⟩ :: ⟨g, 1⟩ :: rest)
        (⟨f + g - f * g, 1⟩ :: ⟨f * g, 1⟩ :: rest) //
      d.toWPCZDeriv.IsSumOnly } := by
  obtain ⟨hall01, h11_0⟩ := card_eq_two_elem_zero_or_one_and_char_two hcard
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  -- Step 1: sum f g 1 rest -> [f + g, 1], [f * g, 1], [T, 1] :: rest, where T ≡_H f * g!
  let T := f * ((f + g) ^ (Fintype.card Fq - 1) - 1)
  have heq_T : HEquiv H T (f * g) := by
    intro α _
    dsimp only [T]
    have hq1 : Fintype.card Fq - 1 = 1 := by omega
    rw [hq1, pow_one]
    simp only [map_mul, map_sub, map_add, map_one]
    rcases hall01 (MvPolynomial.eval α f) with hf | hf <;>
      rcases hall01 (MvPolynomial.eval α g) with hg | hg
    · simp [hf, hg]
    · simp [hf]
    · simp [hf, hg]
    · rw [hf, hg, h11_0]; linear_combination -h11_0
  have hL0 : AllNonnegWeights (⟨f, 1⟩ :: ⟨g, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩
  have hL1 : AllNonnegWeights (⟨f + g, 1⟩ :: ⟨f * g, 1⟩ :: ⟨T, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1,
      (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩⟩
  have hp1 : (⟨f + g, 1⟩ :: ⟨f * g, 1⟩ :: ⟨T, 1⟩ :: rest).Perm
      (⟨T, 1⟩ :: ⟨f + g, 1⟩ :: ⟨f * g, 1⟩ :: rest) :=
    perm_by_count fun _ => by simp only [List.count_cons]; omega
  have hL2 := hL1.perm hp1
  have hL3 : AllNonnegWeights (⟨f * g, 1⟩ :: ⟨f + g, 1⟩ :: ⟨f * g, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1,
      (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩⟩
  -- Step 2: Disjoint sum on [f * g, 1] and [f + g, 1]!
  -- Notice (f * g) * (f + g) ≡_H 0 because in char 2 on {0, 1}, (a*b)*(a+b): if a=1,b=1 then a+b=0!
  have hdisj : HEquiv H ((f * g) * (f + g)) 0 := by
    intro α _
    simp only [map_mul, map_add, map_zero]
    rcases hall01 (MvPolynomial.eval α f) with hf | hf <;>
      rcases hall01 (MvPolynomial.eval α g) with hg | hg
    · simp [hf, hg]
    · simp [hf]
    · simp [hg]
    · rw [hf, hg, h11_0, mul_zero]
  have heq_or : HEquiv H (f * g + (f + g)) (f + g - f * g) := by
    intro α _
    simp only [map_add, map_sub, map_mul]
    rcases hall01 (MvPolynomial.eval α f) with hf | hf <;>
      rcases hall01 (MvPolynomial.eval α g) with hg | hg
    · simp [hf, hg]
    · simp [hf, hg]
    · simp [hf, hg]
    · rw [hf, hg]; linear_combination h11_0
  have htail_ds : AllNonnegWeights ((⟨f * g, 1⟩ : WPoly Fq σ) :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩
  let d_ds := wpcN_disjoint_sum hdisj h1 htail_ds
  have hd_ds_sum : d_ds.toWPCZDeriv.IsSumOnly := by
    dsimp only [d_ds, wpcN_disjoint_sum, WPCNDeriv.toWPCZDeriv, WPCZDeriv.IsSumOnly, WPCZStep.IsSumOnly]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have hL4 : AllNonnegWeights (⟨f + g - f * g, 1⟩ :: ⟨f * g, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, htail_ds⟩
  let d_tot : WPCNDeriv H (⟨f, 1⟩ :: ⟨g, 1⟩ :: rest)
      (⟨f + g - f * g, 1⟩ :: ⟨f * g, 1⟩ :: rest) :=
    (WPCNDeriv.step ⟨.sum f g 1 rest, hL0, hL1⟩
      (.step ⟨.foldUnfold (.perm hp1), hL1, hL2⟩
        (.step ⟨.hEquiv T (f * g) 1 _ heq_T, hL2, hL3⟩ d_ds))).append
      (WPCNDeriv.step ⟨.hEquiv _ _ 1 _ heq_or, d_ds.rhs_nonneg, hL4⟩ (.refl _ hL4))
  refine ⟨d_tot, ?_⟩
  dsimp only [d_tot]
  rw [WPCNDeriv.toWPCZDeriv_append]
  exact WPCZDeriv.isSumOnly_append ⟨trivial, trivial, trivial, hd_ds_sum⟩ ⟨trivial, trivial⟩

/-- 1-pass `IsSumOnly` chain insertion when `Fintype.card Fq = 2`. -/
def wpcN_card_two_sumOnly_insertChain {Fq σ : Type} [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 2) (H : Set (MvPolynomial σ Fq))
    (u : MvPolynomial σ Fq) (chain : List (MvPolynomial σ Fq)) :
    { d : WPCNDeriv H (⟨u, 1⟩ :: unitWPolys chain) (unitWPolys (insertBoolChainPolys u chain)) //
      d.toWPCZDeriv.IsSumOnly } := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  induction chain generalizing u with
  | nil =>
      exact ⟨.refl _ (unitWPolys_nonneg [u]), trivial⟩
  | cons h cs ih =>
      obtain ⟨d_unc, hsum_u⟩ :=
        wpcN_card_two_sumOnly_uncross hcard H u h (unitWPolys_nonneg cs)
      obtain ⟨d_sub, hsum_s⟩ := ih (u * h)
      obtain ⟨d_cons, hcons_f⟩ := wpcN_cons_head ⟨u + h - u * h, 1⟩ h1 d_sub
      refine ⟨d_unc.append d_cons, ?_⟩
      rw [WPCNDeriv.toWPCZDeriv_append]
      exact WPCZDeriv.isSumOnly_append hsum_u (hcons_f.1 hsum_s)

/-- Full `IsSumOnly` chain sort when `Fintype.card Fq = 2`. -/
def wpcN_card_two_sumOnly_sortChain {Fq σ : Type} [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 2) (H : Set (MvPolynomial σ Fq))
    (us : List (MvPolynomial σ Fq)) :
    { d : WPCNDeriv H (unitWPolys us) (unitWPolys (sortBoolChainPolys us)) //
      d.toWPCZDeriv.IsSumOnly } := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  induction us with
  | nil => exact ⟨.refl [] allNonnegWeights_nil, trivial⟩
  | cons u rest ih =>
      obtain ⟨d_tl, hsum_tl⟩ := ih
      obtain ⟨d_cons, hcons_f⟩ := wpcN_cons_head ⟨u, 1⟩ h1 d_tl
      obtain ⟨d_ins, hsum_ins⟩ :=
        wpcN_card_two_sumOnly_insertChain hcard H u (sortBoolChainPolys rest)
      refine ⟨d_cons.append d_ins, ?_⟩
      rw [WPCNDeriv.toWPCZDeriv_append]
      exact WPCZDeriv.isSumOnly_append (hcons_f.1 hsum_tl) hsum_ins

/-- **`[BBL23-E7]` Part 3: `100%` `sum`-Only MaxSAT Completeness of `wPC_{F_q, N}` Whenever
`Fintype.card Fq = 2` (`wpcN_card_eq_two_sumOnly_complete`):**
Whenever `|Fq| = 2` and `∃ α, HCompat H α`, EVERY valid MaxSAT lower bound `(c : WithTop Nat) ≤ costH H F`
admits a strictly `IsSumOnly` (`split`-free!) `wPC_{F_q, N}` derivation of `[1, c]`! -/
theorem wpcN_card_eq_two_sumOnly_complete {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Fintype σ] (hcard : Fintype.card Fq = 2)
    {H : Set (MvPolynomial σ Fq)} (hsat : ∃ α : σ → Fq, HCompat H α)
    (F : List (WPoly Fq σ)) (hF : AllNonnegWeights F)
    {c : Nat} (hc : (c : WithTop Nat) ≤ costH H F) :
    ∃ π : WPCNProofOf H F ⟨1, (c : Int)⟩, π.deriv.toWPCZDeriv.IsSumOnly := by
  obtain ⟨hall01, _⟩ := card_eq_two_elem_zero_or_one_and_char_two hcard
  rcases hsat with ⟨α₀, hα₀⟩
  obtain ⟨d_flat, hsum_flat, _⟩ := wpcN_to_unitWPolys H F hF
  let us := flattenPolys F
  have hus_b : ∀ u ∈ us, IsBoolValued H u := fun u _ α _ => hall01 (MvPolynomial.eval α u)
  let chain := sortBoolChainPolys us
  obtain ⟨d_sort, hsum_sort⟩ := wpcN_card_two_sumOnly_sortChain hcard H us
  let d_chain := d_flat.append d_sort
  have hsum_chain : d_chain.toWPCZDeriv.IsSumOnly := by
    dsimp only [d_chain]
    rw [WPCNDeriv.toWPCZDeriv_append]
    exact WPCZDeriv.isSumOnly_append hsum_flat hsum_sort
  have hc_all : ∀ α : σ → Fq, HCompat H α → c ≤ costAssignNat α (unitWPolys chain) := by
    intro α hα
    rw [wpcNDeriv_costAssignNat d_chain hα]
    exact (coe_le_costH_iff H F c).mp hc α hα
  obtain ⟨d_ext, hsum_ext⟩ :=
    wpcN_extract_from_sortedChain hα₀ (sortBoolChainPolys_props hus_b).2 hc_all
  refine ⟨⟨unitWPolys (chain.drop c), d_chain.append d_ext⟩, ?_⟩
  rw [WPCNDeriv.toWPCZDeriv_append]
  exact WPCZDeriv.isSumOnly_append hsum_chain hsum_ext

/-- Specialization of `wpcN_card_eq_two_sumOnly_complete` to `Fq = ZMod 2` (`[BBL23-E7]`). -/
theorem wpcN_f2_sumOnly_complete {σ : Type} [Fintype σ]
    {H : Set (MvPolynomial σ (ZMod 2))} (hsat : ∃ α : σ → ZMod 2, HCompat H α)
    (F : List (WPoly (ZMod 2) σ)) (hF : AllNonnegWeights F)
    {c : Nat} (hc : (c : WithTop Nat) ≤ costH H F) :
    ∃ π : WPCNProofOf H F ⟨1, (c : Int)⟩, π.deriv.toWPCZDeriv.IsSumOnly :=
  wpcN_card_eq_two_sumOnly_complete (by decide) hsat F hF hc

/-- Whenever `3 ≤ Fintype.card Fq`, there exists an element `c : Fq` with `c ≠ 0` and `c ≠ 1`. -/
theorem exists_ne_zero_ne_one_of_three_le_card {Fq : Type} [Field Fq] [Fintype Fq]
    (hcard : 3 ≤ Fintype.card Fq) : ∃ c : Fq, c ≠ 0 ∧ c ≠ 1 := by
  classical
  have hpair_card : ({(0 : Fq), 1} : Finset Fq).card = 2 := Finset.card_pair zero_ne_one
  have hlt : ({(0 : Fq), 1} : Finset Fq).card < (Finset.univ : Finset Fq).card := by
    rw [Finset.card_univ, hpair_card]; omega
  obtain ⟨c, _, hc_nmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_nmem
  exact ⟨c, hc_nmem⟩

/-- **Cold-P2 `[P2-BBL23-Fq]` All-Field Incompleteness of `sum`-Only `wPC_{F_q, N}` for ALL `q ≥ 3`
(`wpcN_fq_ge3_sumOnly_not_complete`):**
For **EVERY** finite field `Fq` with `3 ≤ Fintype.card Fq` (both odd `q ≥ 3` AND characteristic-`2`
extensions `GF(2^k)` for `k ≥ 2`!), there is a single-item 1-variable Boolean instance
`F = [⟨C (c - 1) * X 0 + 1, 1⟩]` (`c ∈ Fq \ {0, 1}`) under `H_bool Fq (Fin 1)` with
`costH = 1` that admits **NO** `IsSumOnly` `wPC_{F_q, N}` derivation of `[1, 1]`! -/
theorem wpcN_fq_ge3_sumOnly_not_complete {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hcard : 3 ≤ Fintype.card Fq) :
    ∃ (f₀ : MvPolynomial (Fin 1) Fq),
      costH (H_bool Fq (Fin 1)) [⟨f₀, 1⟩] = (1 : WithTop Nat) ∧
      Nonempty (WPCNProofOf (H_bool Fq (Fin 1)) [⟨f₀, 1⟩] ⟨1, 1⟩) ∧
      ¬ ∃ π : WPCNProofOf (H_bool Fq (Fin 1)) [⟨f₀, 1⟩] ⟨1, 1⟩, π.deriv.toWPCZDeriv.IsSumOnly := by
  obtain ⟨c, hc0, hc1⟩ := exists_ne_zero_ne_one_of_three_le_card hcard
  let H := H_bool Fq (Fin 1)
  let f₀ : MvPolynomial (Fin 1) Fq := MvPolynomial.C (c - 1) * MvPolynomial.X 0 + 1
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  have hF_nn : AllNonnegWeights ([⟨f₀, 1⟩] : List (WPoly Fq (Fin 1))) :=
    (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
  let α₀ : Fin 1 → Fq := boolEmbed (fun _ => false)
  let α₁ : Fin 1 → Fq := boolEmbed (fun _ => true)
  have hα₀ : HCompat H α₀ := hCompat_boolEmbed _
  have hα₁ : HCompat H α₁ := hCompat_boolEmbed _
  have hev0 : MvPolynomial.eval α₀ f₀ = 1 := by
    simp [f₀, α₀, boolEmbed]
  have hev1 : MvPolynomial.eval α₁ f₀ = c := by
    simp only [f₀, α₁, boolEmbed, map_add, map_mul, map_one,
      MvPolynomial.eval_C, MvPolynomial.eval_X, ↓reduceIte]
    ring
  have hcost_all : ∀ α : Fin 1 → Fq, HCompat H α → costAssignNat α [⟨f₀, 1⟩] = 1 := by
    intro α hα
    obtain ⟨b, rfl⟩ := (hCompat_hBool_fin_iff α).mp hα
    cases hb : b 0
    · have hb_eq : b = (fun _ => false) := by ext j; rw [Subsingleton.elim j 0]; exact hb
      rw [hb_eq]
      simp [costAssignNat, itemCostNat, α₀, hev0, one_ne_zero]
    · have hb_eq : b = (fun _ => true) := by ext j; rw [Subsingleton.elim j 0]; exact hb
      rw [hb_eq]
      simp [costAssignNat, itemCostNat, α₁, hev1, hc0]
  have hcostH : costH H [⟨f₀, 1⟩] = (1 : WithTop Nat) := by
    apply le_antisymm
    · calc costH H [⟨f₀, 1⟩] ≤ (costAssignNat α₀ [⟨f₀, 1⟩] : WithTop Nat) :=
          costH_le_costAssignNat [⟨f₀, 1⟩] hα₀
        _ = (1 : WithTop Nat) := by rw [hcost_all α₀ hα₀]; rfl
    · exact (coe_le_costH_iff H [⟨f₀, 1⟩] 1).mpr fun α hα => by rw [hcost_all α hα]
  have hfull : Nonempty (WPCNProofOf H [⟨f₀, 1⟩] ⟨1, 1⟩) :=
    (wpcN_hBool_complete [⟨f₀, 1⟩] hF_nn 1).mp (by rw [hcostH]; rfl)
  refine ⟨f₀, hcostH, hfull, ?_⟩
  rintro ⟨π, hsum⟩
  have hf0_n0 : ¬ HEquiv H f₀ 0 := by
    intro h
    have h0 := h α₀ hα₀
    rw [hev0, map_zero] at h0
    exact one_ne_zero h0
  have hinit : IsSingletonSupport H f₀ [⟨f₀, 1⟩] := by
    refine ⟨hF_nn, ?_, ?_⟩
    · classical
      simp [nonzeroPolyWeight, hf0_n0]
    · intro item hm _ _
      simp only [List.mem_singleton] at hm
      subst hm; exact HEquiv.refl H f₀
  have hfin := wpcNDeriv_isSumOnly_preserves_singletonSupport π.deriv hsum hinit
  have h1_n0 : ¬ HEquiv H (1 : MvPolynomial (Fin 1) Fq) 0 := by
    intro h
    have h0 := h α₀ hα₀
    simp only [map_one, map_zero] at h0
    exact one_ne_zero h0
  have h1_eq_f0 : HEquiv H 1 f₀ :=
    hfin.2.2 ⟨1, 1⟩ List.mem_cons_self Int.zero_lt_one h1_n0
  have h1c := h1_eq_f0 α₁ hα₁
  rw [map_one, hev1] at h1c
  exact hc1 h1c.symm

/-- **Literal `F = {[x + 1, 1]}` Counterexample for Every Odd-Characteristic Finite Field (`(2 : Fq) ≠ 0`,
`[P2-BBL23-Fq]` — `wpcN_fq_odd_sumOnly_x_add_one_counterexample`):**
Whenever `(2 : Fq) ≠ 0` (every finite field of odd order `q ≥ 3`, e.g., `ZMod 3`),
`F = [⟨X 0 + 1, 1⟩]` under `H_bool Fq (Fin 1)` has `costH = 1` (`f(0) = 1`, `f(1) = 2 ≠ 0`) and
admits NO `IsSumOnly` `wPC_{F_q, N}` derivation of `[1, 1]`! -/
theorem wpcN_fq_odd_sumOnly_x_add_one_counterexample {Fq : Type} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (h2 : (2 : Fq) ≠ 0) :
    let H := H_bool Fq (Fin 1)
    let F : List (WPoly Fq (Fin 1)) := [⟨MvPolynomial.X 0 + 1, 1⟩]
    costH H F = (1 : WithTop Nat) ∧
      ¬ ∃ π : WPCNProofOf H F ⟨1, 1⟩, π.deriv.toWPCZDeriv.IsSumOnly := by
  dsimp only
  let H := H_bool Fq (Fin 1)
  let f₀ : MvPolynomial (Fin 1) Fq := MvPolynomial.X 0 + 1
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  have hF_nn : AllNonnegWeights ([⟨f₀, 1⟩] : List (WPoly Fq (Fin 1))) :=
    (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
  let α₀ : Fin 1 → Fq := boolEmbed (fun _ => false)
  let α₁ : Fin 1 → Fq := boolEmbed (fun _ => true)
  have hα₀ : HCompat H α₀ := hCompat_boolEmbed _
  have hα₁ : HCompat H α₁ := hCompat_boolEmbed _
  have hev0 : MvPolynomial.eval α₀ f₀ = 1 := by simp [f₀, α₀, boolEmbed]
  have hev1 : MvPolynomial.eval α₁ f₀ = 2 := by
    simp only [f₀, α₁, boolEmbed, map_add, map_one, MvPolynomial.eval_X, ↓reduceIte]
    norm_num
  have hcost_all : ∀ α : Fin 1 → Fq, HCompat H α → costAssignNat α [⟨f₀, 1⟩] = 1 := by
    intro α hα
    obtain ⟨b, rfl⟩ := (hCompat_hBool_fin_iff α).mp hα
    cases hb : b 0
    · have hb_eq : b = (fun _ => false) := by ext j; rw [Subsingleton.elim j 0]; exact hb
      rw [hb_eq]; simp [costAssignNat, itemCostNat, α₀, hev0, one_ne_zero]
    · have hb_eq : b = (fun _ => true) := by ext j; rw [Subsingleton.elim j 0]; exact hb
      rw [hb_eq]; simp [costAssignNat, itemCostNat, α₁, hev1, h2]
  have hcostH : costH H [⟨f₀, 1⟩] = (1 : WithTop Nat) := by
    apply le_antisymm
    · calc costH H [⟨f₀, 1⟩] ≤ (costAssignNat α₀ [⟨f₀, 1⟩] : WithTop Nat) :=
          costH_le_costAssignNat [⟨f₀, 1⟩] hα₀
        _ = (1 : WithTop Nat) := by rw [hcost_all α₀ hα₀]; rfl
    · exact (coe_le_costH_iff H [⟨f₀, 1⟩] 1).mpr fun α hα => by rw [hcost_all α hα]
  refine ⟨hcostH, ?_⟩
  rintro ⟨π, hsum⟩
  have hf0_n0 : ¬ HEquiv H f₀ 0 := by
    intro h; have h0 := h α₀ hα₀; rw [hev0, map_zero] at h0; exact one_ne_zero h0
  have hinit : IsSingletonSupport H f₀ [⟨f₀, 1⟩] := by
    refine ⟨hF_nn, ?_, ?_⟩
    · classical simp [nonzeroPolyWeight, hf0_n0]
    · intro item hm _ _; simp only [List.mem_singleton] at hm; subst hm; exact HEquiv.refl H f₀
  have hfin := wpcNDeriv_isSumOnly_preserves_singletonSupport π.deriv hsum hinit
  have h1_n0 : ¬ HEquiv H (1 : MvPolynomial (Fin 1) Fq) 0 := by
    intro h; have h0 := h α₀ hα₀; simp at h0
  have h1_eq_f0 := hfin.2.2 ⟨1, 1⟩ List.mem_cons_self Int.zero_lt_one h1_n0 α₁ hα₁
  rw [map_one, hev1] at h1_eq_f0
  have h10 : (1 : Fq) = 0 := by linear_combination -h1_eq_f0
  exact one_ne_zero h10

/-- Predicate stating that `sum`-only `wPC_{F_q, N}` is MaxSAT-complete on all `H_bool Fq (Fin n)`
Boolean MaxSAT instances (`n : Nat`). -/
def SumOnlyMaxSATComplete (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] : Prop :=
  ∀ (n : Nat) (F : List (WPoly Fq (Fin n))), AllNonnegWeights F →
    ∀ (c : Nat), (c : WithTop Nat) ≤ costH (H_bool Fq (Fin n)) F →
      ∃ π : WPCNProofOf (H_bool Fq (Fin n)) F ⟨1, (c : Int)⟩, π.deriv.toWPCZDeriv.IsSumOnly

/-- **The Exact `q = 2` `sum`-Only MaxSAT Completeness Dichotomy
(`bbl23_sumOnly_maxsat_complete_iff_card_eq_two`, `[BBL23-E7]` + `[P2-BBL23-Fq]`):**
Over ANY finite field `Fq`, `sum`-only (`split`-free) `wPC_{F_q, N}` is MaxSAT-complete **if and
only if `Fintype.card Fq = 2`**! -/
theorem bbl23_sumOnly_maxsat_complete_iff_card_eq_two
    (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    SumOnlyMaxSATComplete Fq ↔ Fintype.card Fq = 2 := by
  constructor
  · intro hcomp
    have h2 : 2 ≤ Fintype.card Fq := two_le_card_field Fq
    by_contra hne2
    have h3 : 3 ≤ Fintype.card Fq := by omega
    obtain ⟨f₀, hcost, _, hnot⟩ := wpcN_fq_ge3_sumOnly_not_complete (Fq := Fq) h3
    have hF_nn : AllNonnegWeights ([⟨f₀, 1⟩] : List (WPoly Fq (Fin 1))) :=
      (allNonnegWeights_cons _ []).mpr ⟨Int.zero_le_ofNat 1, allNonnegWeights_nil⟩
    have hex := hcomp 1 [⟨f₀, 1⟩] hF_nn 1 (by rw [hcost]; rfl)
    exact hnot hex
  · intro hcard n F hF c hc
    exact wpcN_card_eq_two_sumOnly_complete hcard
      ⟨boolEmbed (fun _ => false), hCompat_boolEmbed _⟩ F hF hc

end

end PNP.BBL23WeightedPCMaxSATCompletenessCore
