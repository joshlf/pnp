/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CILM18NonCommPinningAndDivCore

/-!
# CILM '18 Repaired 4-Case Monotone Alignment Core (`Lemma 10`)

This module formalizes the repaired 4-case simple monotone alignment theorem (`Lemma 10`) for
Marco L. Carmosino, Russell Impagliazzo, Shachar Lovett, and Ivan Mihajlin, *Hardness
Amplification for Non-Commutative Arithmetic Circuits*, *33rd Computational Complexity Conference
(CCC 2018)*, LIPIcs Vol. 102, pp. 12:1–12:16 (`doi:10.4230/LIPIcs.CCC.2018.12`; ECCC `TR18-095`,
`https://eccc.weizmann.ac.il/report/2018/095/`).

All results hold over arbitrary semirings `[Semiring F]` (including `F = Nat`, proving
monotonicity, and every field of characteristic `0, 2, 3, 5, p`).

## Main Components

1. **Prefix, Suffix, and Incomplete Cyclic Word Partition (`Section 1`):**
   - Defines `Prefix3 m` (`1 + m + m²` prefixes including empty `nil`), `Suffix3 m`
     (`1 + m + m²` suffixes including empty `nil`), and `Incomp3 m`
     (`1 + 3m + 3m² + 2m³ + m⁴` cyclic words containing no 3-aligned subword), together with
     exact `Fintype` cardinalities and word injectivity.
2. **Alignment Projections `gammaIncomp` / `gammaBody` and Unique Decomposition (`Sections 2–3`):**
   - Proves `cyclicDecomp_eq`, `cyclicDecomp_body`, and `cyclicDecomp_incomp`, establishing
     that every cyclic word uniquely decomposes into either an incomplete word `ρ : Incomp3 m`
     or a triple `(σ : Prefix3 m, body, τ : Suffix3 m)` with nonempty 3-aligned `body`.
3. **Repaired 4-Case `Lemma 10` Recurrence and Counterexample `[CILM18-E5]` (`Section 4`):**
   - Proves `gammaIncomp_mul` and the complete 4-case `gammaBody_mul` identity (`B × B`,
     `B × I`, `I × B`, `I × I → aligned`) over any `[Semiring F]`.
   - Proves `cilm18_E5_lemma10_omitted_terms_counterexample`, refuting the paper's restricted
     3-sum formula that omits both `aligned × aligned` and `I × I → aligned` terms.
4. **Monotone `AlignedCircuit3` Compilation (`Section 5`):**
   - Defines `AlignedCircuit3 F m` (leaves `.const c` and `.triple d₀ d₁ d₂`, binary `.add`
     and `.mul`, every gate provably `IsAligned3Poly`) together with exact size-preserving
     decoding `toDecodedCircuit : NCCircuit F (m ^ 3)`.
   - Proves `cilm18_lemma10_simple_monotone_alignment`, compiling any `PinnedCircuit3 F m` of
     size `s` into an `AlignedCircuit3 F m` of size `O(s · (m + 1)^12)` computing the same
     3-aligned polynomial over any `[Semiring F]`.
-/

set_option autoImplicit false

namespace PNP.CILM18SimpleMonotoneAlignmentCore

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.CILM18NonCommPinningAndDivCore

/-! ## Section 1: Alignment Prefixes, Suffixes, and Incomplete Cyclic Words -/

/-- Valid alignment prefixes `P₀ = { [], [y_{2, j}], [y_{1, j₁}, y_{2, j₂}] }` (including the
empty prefix `nil`, repairing `[CILM18-E5]`). -/
inductive Prefix3 (m : Nat) : Type where
  /- Empty prefix `[]`. -/
  | nil : Prefix3 m
  /- Length-1 prefix `[y_{2, j}]`. -/
  | layer2 (j : Fin m) : Prefix3 m
  /- Length-2 prefix `[y_{1, j₁}, y_{2, j₂}]`. -/
  | layer12 (j₁ j₂ : Fin m) : Prefix3 m
  deriving DecidableEq

/-- Valid alignment suffixes `S₀ = { [], [y_{0, j}], [y_{0, j₀}, y_{1, j₁}] }` (including the
empty suffix `nil`, repairing `[CILM18-E5]`). -/
inductive Suffix3 (m : Nat) : Type where
  /- Empty suffix `[]`. -/
  | nil : Suffix3 m
  /- Length-1 suffix `[y_{0, j}]`. -/
  | layer0 (j : Fin m) : Suffix3 m
  /- Length-2 suffix `[y_{0, j₀}, y_{1, j₁}]`. -/
  | layer01 (j₀ j₁ : Fin m) : Suffix3 m
  deriving DecidableEq

/-- Complete classification of cyclic words containing no 3-aligned `y_0 y_1 y_2` subword
(lengths `0..4`, `1 + 3m + 3m² + 2m³ + m⁴` words total). -/
inductive Incomp3 (m : Nat) : Type where
  /- Empty word `[]`. -/
  | nil : Incomp3 m
  /- Length-1 word `[y_{0, j₀}]`. -/
  | l0 (j₀ : Fin m) : Incomp3 m
  /- Length-1 word `[y_{1, j₁}]`. -/
  | l1 (j₁ : Fin m) : Incomp3 m
  /- Length-1 word `[y_{2, j₂}]`. -/
  | l2 (j₂ : Fin m) : Incomp3 m
  /- Length-2 word `[y_{0, j₀}, y_{1, j₁}]`. -/
  | l01 (j₀ j₁ : Fin m) : Incomp3 m
  /- Length-2 word `[y_{1, j₁}, y_{2, j₂}]`. -/
  | l12 (j₁ j₂ : Fin m) : Incomp3 m
  /- Length-2 word `[y_{2, j₂}, y_{0, j₀}]`. -/
  | l20 (j₂ j₀ : Fin m) : Incomp3 m
  /- Length-3 incomplete word `[y_{1, j₁}, y_{2, j₂}, y_{0, j₀}]`. -/
  | l120 (j₁ j₂ j₀ : Fin m) : Incomp3 m
  /- Length-3 incomplete word `[y_{2, j₂}, y_{0, j₀}, y_{1, j₁}]`. -/
  | l201 (j₂ j₀ j₁ : Fin m) : Incomp3 m
  /- Length-4 incomplete word `[y_{1, j₁}, y_{2, j₂}, y_{0, j₀}, y_{1, j₁'}]`. -/
  | l1201 (j₁ j₂ j₀ j₁' : Fin m) : Incomp3 m
  deriving DecidableEq

/-- Word realization of `Prefix3 m`. -/
def Prefix3.toWord {m : Nat} : Prefix3 m → List (Fin (3 * m))
  | .nil => []
  | .layer2 j => [yIdx m 2 j]
  | .layer12 j₁ j₂ => [yIdx m 1 j₁, yIdx m 2 j₂]

/-- Word realization of `Suffix3 m`. -/
def Suffix3.toWord {m : Nat} : Suffix3 m → List (Fin (3 * m))
  | .nil => []
  | .layer0 j => [yIdx m 0 j]
  | .layer01 j₀ j₁ => [yIdx m 0 j₀, yIdx m 1 j₁]

/-- Word realization of `Incomp3 m`. -/
def Incomp3.toWord {m : Nat} : Incomp3 m → List (Fin (3 * m))
  | .nil => []
  | .l0 j₀ => [yIdx m 0 j₀]
  | .l1 j₁ => [yIdx m 1 j₁]
  | .l2 j₂ => [yIdx m 2 j₂]
  | .l01 j₀ j₁ => [yIdx m 0 j₀, yIdx m 1 j₁]
  | .l12 j₁ j₂ => [yIdx m 1 j₁, yIdx m 2 j₂]
  | .l20 j₂ j₀ => [yIdx m 2 j₂, yIdx m 0 j₀]
  | .l120 j₁ j₂ j₀ => [yIdx m 1 j₁, yIdx m 2 j₂, yIdx m 0 j₀]
  | .l201 j₂ j₀ j₁ => [yIdx m 2 j₂, yIdx m 0 j₀, yIdx m 1 j₁]
  | .l1201 j₁ j₂ j₀ j₁' => [yIdx m 1 j₁, yIdx m 2 j₂, yIdx m 0 j₀, yIdx m 1 j₁']

/-- Equivalence establishing `Fintype (Prefix3 m)` with cardinality `1 + m + m²`. -/
def prefix3Equiv (m : Nat) : Prefix3 m ≃ Unit ⊕ Fin m ⊕ (Fin m × Fin m) where
  toFun
    | .nil => Sum.inl ()
    | .layer2 j => Sum.inr (Sum.inl j)
    | .layer12 j₁ j₂ => Sum.inr (Sum.inr (j₁, j₂))
  invFun
    | Sum.inl () => .nil
    | Sum.inr (Sum.inl j) => .layer2 j
    | Sum.inr (Sum.inr (j₁, j₂)) => .layer12 j₁ j₂
  left_inv p := by cases p <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (j | ⟨j₁, j₂⟩) <;> rfl

/-- `Fintype` instance for `Prefix3 m`. -/
instance (m : Nat) : Fintype (Prefix3 m) :=
  Fintype.ofEquiv _ (prefix3Equiv m).symm

/-- Equivalence establishing `Fintype (Suffix3 m)` with cardinality `1 + m + m²`. -/
def suffix3Equiv (m : Nat) : Suffix3 m ≃ Unit ⊕ Fin m ⊕ (Fin m × Fin m) where
  toFun
    | .nil => Sum.inl ()
    | .layer0 j => Sum.inr (Sum.inl j)
    | .layer01 j₀ j₁ => Sum.inr (Sum.inr (j₀, j₁))
  invFun
    | Sum.inl () => .nil
    | Sum.inr (Sum.inl j) => .layer0 j
    | Sum.inr (Sum.inr (j₀, j₁)) => .layer01 j₀ j₁
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (j | ⟨j₀, j₁⟩) <;> rfl

/-- `Fintype` instance for `Suffix3 m`. -/
instance (m : Nat) : Fintype (Suffix3 m) :=
  Fintype.ofEquiv _ (suffix3Equiv m).symm

/-- Equivalence establishing `Fintype (Incomp3 m)` with cardinality `1 + 3m + 3m² + 2m³ + m⁴`. -/
def incomp3Equiv (m : Nat) :
    Incomp3 m ≃
      ((Unit ⊕ (Fin m ⊕ Fin m ⊕ Fin m)) ⊕
        ((Fin m × Fin m) ⊕ (Fin m × Fin m) ⊕ (Fin m × Fin m))) ⊕
      (((Fin m × Fin m × Fin m) ⊕ (Fin m × Fin m × Fin m)) ⊕
        (Fin m × Fin m × Fin m × Fin m)) where
  toFun
    | .nil => Sum.inl (Sum.inl (Sum.inl ()))
    | .l0 a => Sum.inl (Sum.inl (Sum.inr (Sum.inl a)))
    | .l1 a => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl a))))
    | .l2 a => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr a))))
    | .l01 a b => Sum.inl (Sum.inr (Sum.inl (a, b)))
    | .l12 a b => Sum.inl (Sum.inr (Sum.inr (Sum.inl (a, b))))
    | .l20 a b => Sum.inl (Sum.inr (Sum.inr (Sum.inr (a, b))))
    | .l120 a b c => Sum.inr (Sum.inl (Sum.inl (a, b, c)))
    | .l201 a b c => Sum.inr (Sum.inl (Sum.inr (a, b, c)))
    | .l1201 a b c d => Sum.inr (Sum.inr (a, b, c, d))
  invFun
    | Sum.inl (Sum.inl (Sum.inl ())) => .nil
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl a))) => .l0 a
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl a)))) => .l1 a
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr a)))) => .l2 a
    | Sum.inl (Sum.inr (Sum.inl (a, b))) => .l01 a b
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (a, b)))) => .l12 a b
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (a, b)))) => .l20 a b
    | Sum.inr (Sum.inl (Sum.inl (a, b, c))) => .l120 a b c
    | Sum.inr (Sum.inl (Sum.inr (a, b, c))) => .l201 a b c
    | Sum.inr (Sum.inr (a, b, c, d)) => .l1201 a b c d
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ((((⟨⟩ | (a | a | a)) | (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩))) |
      ((⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c, d⟩)) <;> rfl

/-- `Fintype` instance for `Incomp3 m`. -/
instance (m : Nat) : Fintype (Incomp3 m) :=
  Fintype.ofEquiv _ (incomp3Equiv m).symm

/-- Exact cardinality of `Prefix3 m`: `1 + m + m ^ 2`. -/
theorem card_prefix3 (m : Nat) : Fintype.card (Prefix3 m) = 1 + m + m ^ 2 := by
  rw [Fintype.card_congr (prefix3Equiv m)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Exact cardinality of `Suffix3 m`: `1 + m + m ^ 2`. -/
theorem card_suffix3 (m : Nat) : Fintype.card (Suffix3 m) = 1 + m + m ^ 2 := by
  rw [Fintype.card_congr (suffix3Equiv m)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Exact cardinality of `Incomp3 m`: `1 + 3 * m + 3 * m ^ 2 + 2 * m ^ 3 + m ^ 4`. -/
theorem card_incomp3 (m : Nat) :
    Fintype.card (Incomp3 m) = 1 + 3 * m + 3 * m ^ 2 + 2 * m ^ 3 + m ^ 4 := by
  rw [Fintype.card_congr (incomp3Equiv m)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

/-- `Prefix3.toWord` is injective. -/
theorem Prefix3.toWord_injective {m : Nat} : Function.Injective (@Prefix3.toWord m) := by
  intro p₁ p₂ h
  cases p₁ <;> cases p₂ <;> simp only [toWord, List.cons.injEq, and_true, reduceCtorEq] at h
  · rfl
  · exact congrArg Prefix3.layer2 (yIdx_injective h).2
  · exact False.elim h.2
  · exact False.elim h.2
  · exact congrArg₂ Prefix3.layer12 (yIdx_injective h.1).2 (yIdx_injective h.2).2

/-- `Suffix3.toWord` is injective. -/
theorem Suffix3.toWord_injective {m : Nat} : Function.Injective (@Suffix3.toWord m) := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> simp only [toWord, List.cons.injEq, and_true, reduceCtorEq] at h
  · rfl
  · exact congrArg Suffix3.layer0 (yIdx_injective h).2
  · exact False.elim h.2
  · exact False.elim h.2
  · exact congrArg₂ Suffix3.layer01 (yIdx_injective h.1).2 (yIdx_injective h.2).2

/-- `Incomp3.toWord` is injective. -/
theorem Incomp3.toWord_injective {m : Nat} : Function.Injective (@Incomp3.toWord m) := by
  intro r₁ r₂ h
  cases r₁ <;> cases r₂ <;>
    simp only [toWord, List.cons.injEq, and_true, and_false, reduceCtorEq] at h
  · rfl
  · exact congrArg Incomp3.l0 (yIdx_injective h).2
  · exact absurd (yIdx_injective h).1 (by decide)
  · exact absurd (yIdx_injective h).1 (by decide)
  · exact absurd (yIdx_injective h).1 (by decide)
  · exact congrArg Incomp3.l1 (yIdx_injective h).2
  · exact absurd (yIdx_injective h).1 (by decide)
  · exact absurd (yIdx_injective h).1 (by decide)
  · exact absurd (yIdx_injective h).1 (by decide)
  · exact congrArg Incomp3.l2 (yIdx_injective h).2
  · exact congrArg₂ Incomp3.l01 (yIdx_injective h.1).2 (yIdx_injective h.2).2
  · exact absurd (yIdx_injective h.1).1 (by decide)
  · exact absurd (yIdx_injective h.1).1 (by decide)
  · exact absurd (yIdx_injective h.1).1 (by decide)
  · exact congrArg₂ Incomp3.l12 (yIdx_injective h.1).2 (yIdx_injective h.2).2
  · exact absurd (yIdx_injective h.1).1 (by decide)
  · exact absurd (yIdx_injective h.1).1 (by decide)
  · exact absurd (yIdx_injective h.1).1 (by decide)
  · exact congrArg₂ Incomp3.l20 (yIdx_injective h.1).2 (yIdx_injective h.2).2
  · have h1 := (yIdx_injective h.1).2
    have h2 := (yIdx_injective h.2.1).2
    have h3 := (yIdx_injective h.2.2).2
    subst h1; subst h2; subst h3; rfl
  · exact absurd (yIdx_injective h.1).1 (by decide)
  · exact absurd (yIdx_injective h.1).1 (by decide)
  · have h1 := (yIdx_injective h.1).2
    have h2 := (yIdx_injective h.2.1).2
    have h3 := (yIdx_injective h.2.2).2
    subst h1; subst h2; subst h3; rfl
  · have h1 := (yIdx_injective h.1).2
    have h2 := (yIdx_injective h.2.1).2
    have h3 := (yIdx_injective h.2.2.1).2
    have h4 := (yIdx_injective h.2.2.2).2
    subst h1; subst h2; subst h3; subst h4; rfl

/-- Every `Incomp3 m` word is cyclic. -/
theorem Incomp3.toWord_isCyclic3 {m : Nat} (ρ : Incomp3 m) : isCyclic3 ρ.toWord = true := by
  cases ρ <;> simp [toWord, isCyclic3, nextLayer]

/-- Every `Prefix3 m` word has length at most `2`. -/
theorem Prefix3.toWord_length_le {m : Nat} (σ : Prefix3 m) : σ.toWord.length ≤ 2 := by
  cases σ <;> simp [toWord]

/-- Every `Suffix3 m` word has length at most `2`. -/
theorem Suffix3.toWord_length_le {m : Nat} (τ : Suffix3 m) : τ.toWord.length ≤ 2 := by
  cases τ <;> simp [toWord]

/-- Every `Incomp3 m` word has length at most `4`. -/
theorem Incomp3.toWord_length_le {m : Nat} (ρ : Incomp3 m) : ρ.toWord.length ≤ 4 := by
  cases ρ <;> simp [toWord]

/-! ## Section 2: Alignment Projections `gammaIncomp` and `gammaBody` -/

/-- Wrapping a word in `FreeMonoid` by fixed prefix `p` and suffix `s`. -/
def wrapFM {n : Nat} (p s : List (Fin n)) (u : FreeMonoid (Fin n)) : FreeMonoid (Fin n) :=
  FreeMonoid.ofList p * u * FreeMonoid.ofList s

/-- `wrapFM p s` is injective. -/
theorem wrapFM_injective {n : Nat} (p s : List (Fin n)) : Function.Injective (wrapFM p s) := by
  intro u₁ u₂ h
  have hl : p ++ FreeMonoid.toList u₁ ++ s = p ++ FreeMonoid.toList u₂ ++ s :=
    FreeMonoid.ofList.injective h
  have hl1 : p ++ FreeMonoid.toList u₁ = p ++ FreeMonoid.toList u₂ :=
    List.append_cancel_right hl
  exact FreeMonoid.toList.injective (List.append_cancel_left hl1)

/-- Scalar incomplete-word coefficient `Γ_ρ(f) = coeff(ρ, f)` (`Lemma 10`). -/
def gammaIncomp {F : Type*} [Semiring F] {m : Nat}
    (ρ : Incomp3 m) (f : NCPoly F (3 * m)) : F :=
  ncCoeff ρ.toWord f

/-- Aligned-body projection `Γ_{σ, τ}(f)` (`Lemma 10`, repaired for empty prefix/suffix):
retains every nonempty 3-aligned body `b` occurring in `f` as `σ ++ b ++ τ`. -/
noncomputable def gammaBody {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (f : NCPoly F (3 * m)) : NCPoly F (3 * m) :=
  MonoidAlgebra.ofCoeff
    ((f.coeff.comapDomain (wrapFM σ.toWord τ.toWord) (wrapFM_injective _ _).injOn).filter
      (fun u => isPosAligned3Word (FreeMonoid.toList u) = true))

/-- `ncMonomial w 0 = 0`. -/
@[simp] private theorem ncMonomial_zero_coeff {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) : ncMonomial w (0 : F) = 0 := by
  apply ncCoeff_ext; intro u; simp

/-- `ncConst 0 = 0`. -/
@[simp] private theorem ncConst_zero_eq {F : Type*} [Semiring F] {n : Nat} :
    (ncConst (0 : F) : NCPoly F n) = 0 :=
  ncMonomial_zero_coeff []

/-- Word coefficient of `gammaBody σ τ f`. -/
@[simp] theorem ncCoeff_gammaBody {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (f : NCPoly F (3 * m)) (w : List (Fin (3 * m))) :
    ncCoeff w (gammaBody σ τ f) =
      if isPosAligned3Word w = true then ncCoeff (σ.toWord ++ w ++ τ.toWord) f else 0 := by
  unfold ncCoeff gammaBody
  rw [MonoidAlgebra.coeff_ofCoeff]
  by_cases h : isPosAligned3Word w = true
  · simp only [h, ↓reduceIte]
    rw [Finsupp.filter_apply_pos (p := fun u => isPosAligned3Word (FreeMonoid.toList u) = true)
      (a := FreeMonoid.ofList w) _ h]
    rw [Finsupp.comapDomain_apply]
    rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [Finsupp.filter_apply_neg (p := fun u => isPosAligned3Word (FreeMonoid.toList u) = true)
      (a := FreeMonoid.ofList w) _ h]

/-- Every `gammaBody σ τ f` is a 3-aligned polynomial (supported on nonempty 3-aligned words). -/
theorem gammaBody_isAligned3 {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (f : NCPoly F (3 * m)) :
    IsAligned3Poly (gammaBody σ τ f) := by
  intro w hw
  rw [ncCoeff_gammaBody] at hw
  by_cases h : isPosAligned3Word w = true
  · simp [isAligned3Word, isPosAligned3Word] at h ⊢; exact Or.inr h
  · simp [h] at hw

/-- `gammaIncomp` sends `0` to `0`. -/
@[simp] theorem gammaIncomp_zero {F : Type*} [Semiring F] {m : Nat} (ρ : Incomp3 m) :
    gammaIncomp ρ (0 : NCPoly F (3 * m)) = 0 :=
  ncCoeff_zero _

/-- `gammaIncomp` preserves addition. -/
@[simp] theorem gammaIncomp_add {F : Type*} [Semiring F] {m : Nat}
    (ρ : Incomp3 m) (f g : NCPoly F (3 * m)) :
    gammaIncomp ρ (f + g) = gammaIncomp ρ f + gammaIncomp ρ g :=
  ncCoeff_add _ f g

/-- `gammaIncomp` commutes with finite sums. -/
theorem gammaIncomp_sum {F : Type*} [Semiring F] {m : Nat} {ι : Type*}
    (ρ : Incomp3 m) (s : Finset ι) (f : ι → NCPoly F (3 * m)) :
    gammaIncomp ρ (∑ i ∈ s, f i) = ∑ i ∈ s, gammaIncomp ρ (f i) :=
  ncCoeff_sum s f ρ.toWord

/-- `gammaBody` sends `0` to `0`. -/
@[simp] theorem gammaBody_zero {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) :
    gammaBody σ τ (0 : NCPoly F (3 * m)) = 0 := by
  apply ncCoeff_ext; intro w; simp

/-- `gammaBody` preserves addition. -/
@[simp] theorem gammaBody_add {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (f g : NCPoly F (3 * m)) :
    gammaBody σ τ (f + g) = gammaBody σ τ f + gammaBody σ τ g := by
  apply ncCoeff_ext; intro w
  by_cases h : isPosAligned3Word w = true <;> simp [h]

/-- `gammaBody` commutes with finite sums. -/
theorem gammaBody_sum {F : Type*} [Semiring F] {m : Nat} {ι : Type*}
    (σ : Prefix3 m) (τ : Suffix3 m) (s : Finset ι) (f : ι → NCPoly F (3 * m)) :
    gammaBody σ τ (∑ i ∈ s, f i) = ∑ i ∈ s, gammaBody σ τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `gammaBody` vanishes on constants `ncConst c`. -/
@[simp] theorem gammaBody_ncConst {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (c : F) :
    gammaBody σ τ (ncConst c) = 0 := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_gammaBody, ncCoeff_zero]
  by_cases hw : isPosAligned3Word w = true
  · simp only [hw, ↓reduceIte, ncCoeff_ncConst]
    have hne : σ.toWord ++ w ++ τ.toWord ≠ [] := by
      intro h
      have h1 : σ.toWord ++ w = [] := (List.append_eq_nil_iff.mp h).1
      have hw0 : w = [] := (List.append_eq_nil_iff.mp h1).2
      rw [hw0] at hw; simp [isPosAligned3Word, isPinned3Word] at hw
    simp only [hne, ↓reduceIte]
  · simp [hw]

/-- `gammaBody` vanishes on single variables `ncVar F v`. -/
@[simp] theorem gammaBody_ncVar {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (v : Fin (3 * m)) :
    gammaBody σ τ (ncVar F v) = 0 := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_gammaBody, ncCoeff_zero]
  by_cases hw : isPosAligned3Word w = true
  · simp only [hw, ↓reduceIte]
    obtain ⟨u, hu_ne, rfl⟩ := (isPosAligned3Word_iff_exists_liftWord w).mp hw
    have hlen : 3 ≤ (σ.toWord ++ liftWord u ++ τ.toWord).length := by
      simp only [List.length_append, liftWord_length]
      cases u with
      | nil => exact absurd rfl hu_ne
      | cons _ _ => simp; omega
    have hne : [v] ≠ σ.toWord ++ liftWord u ++ τ.toWord := by
      intro h; have hl := congrArg List.length h
      simp only [List.length_singleton] at hl; omega
    simp only [ncVar, ncCoeff_ncMonomial, hne, ↓reduceIte]
  · simp [hw]

/-- Every 3-aligned polynomial splits as `ncConst (gammaIncomp .nil f) + gammaBody .nil .nil f`. -/
theorem isAligned3Poly_eq_gamma_add {F : Type*} [Semiring F] {m : Nat}
    {f : NCPoly F (3 * m)} (hf : IsAligned3Poly f) :
    ncConst (gammaIncomp .nil f) + gammaBody .nil .nil f = f := by
  apply ncCoeff_ext; intro w
  cases w with
  | nil => simp [gammaIncomp, Incomp3.toWord, isPosAligned3Word, isPinned3Word]
  | cons v rest =>
      simp only [ncCoeff_add, ncCoeff_ncConst, reduceCtorEq, ↓reduceIte, zero_add,
        ncCoeff_gammaBody, Prefix3.toWord, Suffix3.toWord, List.nil_append, List.append_nil]
      by_cases h : isPosAligned3Word (v :: rest) = true
      · simp only [h, ↓reduceIte]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        symm; by_contra hne
        have hal := hf (v :: rest) hne
        unfold isAligned3Word at hal
        simp at hal
        exact h hal

/-! ## Section 3: Unique Cyclic Word Decomposition and Single-Monomial Reduction -/

/-- Unique decomposition of any cyclic word `w` into either an incomplete word `Incomp3 m` or
`(σ : Prefix3 m, body, τ : Suffix3 m)` with `isPosAligned3Word body = true`. -/
def cyclicDecomp {m : Nat} (w : List (Fin (3 * m))) :
    Incomp3 m ⊕ (Prefix3 m × List (Fin (3 * m)) × Suffix3 m) :=
  match w with
  | [] => Sum.inl .nil
  | v₀ :: r₀ =>
      let (σ, rest) : Prefix3 m × List (Fin (3 * m)) :=
        match (yLayer v₀).val, r₀ with
        | 0, _ => (.nil, v₀ :: r₀)
        | 2, _ => (.layer2 (yDigit v₀), r₀)
        | 1, [] => (.nil, [v₀])
        | 1, v₁ :: r₁ => (.layer12 (yDigit v₀) (yDigit v₁), r₁)
        | _, _ => (.nil, v₀ :: r₀)
      if yLayer v₀ = 1 ∧ r₀.isEmpty then Sum.inl (.l1 (yDigit v₀))
      else
        let q := rest.length / 3
        if q = 0 then
          match σ, rest with
          | .nil, [a] => Sum.inl (.l0 (yDigit a))
          | .nil, [a, b] => Sum.inl (.l01 (yDigit a) (yDigit b))
          | .layer2 a, [] => Sum.inl (.l2 a)
          | .layer2 a, [b] => Sum.inl (.l20 a (yDigit b))
          | .layer2 a, [b, c] => Sum.inl (.l201 a (yDigit b) (yDigit c))
          | .layer12 a b, [] => Sum.inl (.l12 a b)
          | .layer12 a b, [c] => Sum.inl (.l120 a b (yDigit c))
          | .layer12 a b, [c, d] => Sum.inl (.l1201 a b (yDigit c) (yDigit d))
          | _, _ => Sum.inl .nil
        else
          let body := rest.take (3 * q)
          let tail := rest.drop (3 * q)
          let τ : Suffix3 m :=
            match tail with
            | [] => .nil
            | [a] => .layer0 (yDigit a)
            | [a, b] => .layer01 (yDigit a) (yDigit b)
            | _ => .nil
          Sum.inr (σ, body, τ)

/-- Helper: any cyclic word starting at layer `0` splits into an aligned prefix and a `Suffix3 m`. -/
private theorem cyclic_layer0_split {m : Nat} (rest : List (Fin (3 * m)))
    (hc : isCyclic3 rest = true)
    (h0 : ∀ (hne : rest ≠ []), yLayer (rest.head hne) = 0) :
    (rest.length / 3 = 0 →
      rest = [] ∨
      (∃ a, rest = [yIdx m 0 a]) ∨
      (∃ a b, rest = [yIdx m 0 a, yIdx m 1 b])) ∧
    (rest.length / 3 ≠ 0 →
      isPosAligned3Word (rest.take (3 * (rest.length / 3))) = true ∧
      ∃ τ : Suffix3 m, rest.drop (3 * (rest.length / 3)) = τ.toWord) := by
  have aux : ∀ n (s : List (Fin (3 * m))), s.length = n → isCyclic3 s = true →
      (∀ (hne : s ≠ []), yLayer (s.head hne) = 0) →
      (s.length / 3 = 0 →
        s = [] ∨ (∃ a, s = [yIdx m 0 a]) ∨ (∃ a b, s = [yIdx m 0 a, yIdx m 1 b])) ∧
      (s.length / 3 ≠ 0 →
        isPosAligned3Word (s.take (3 * (s.length / 3))) = true ∧
        ∃ τ : Suffix3 m, s.drop (3 * (s.length / 3)) = τ.toWord) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro s hs hcs hs0
        cases s with
        | nil =>
            exact ⟨fun _ => Or.inl rfl, fun h => by simp at h⟩
        | cons v₀ r₀ =>
            have hl0 : yLayer v₀ = 0 := hs0 (List.cons_ne_nil v₀ r₀)
            have hv0 : v₀ = yIdx m 0 (yDigit v₀) := by rw [← hl0, yIdx_yLayer_yDigit]
            cases r₀ with
            | nil =>
                refine ⟨fun _ => Or.inr (Or.inl ⟨yDigit v₀, by rw [← hv0]⟩),
                  fun h => by simp at h⟩
            | cons v₁ r₁ =>
                simp only [isCyclic3, Bool.and_eq_true, beq_iff_eq] at hcs
                have hl1 : yLayer v₁ = 1 := by rw [hcs.1, hl0]; rfl
                have hv1 : v₁ = yIdx m 1 (yDigit v₁) := by rw [← hl1, yIdx_yLayer_yDigit]
                cases r₁ with
                | nil =>
                    refine ⟨fun _ => Or.inr (Or.inr ⟨yDigit v₀, yDigit v₁, by rw [← hv0, ← hv1]⟩),
                      fun h => by simp at h⟩
                | cons v₂ r₂ =>
                    have hcs2 := hcs.2
                    simp only [isCyclic3, Bool.and_eq_true, beq_iff_eq] at hcs2
                    have hl2 : yLayer v₂ = 2 := by rw [hcs2.1, hl1]; rfl
                    have hv2 : v₂ = yIdx m 2 (yDigit v₂) := by rw [← hl2, yIdx_yLayer_yDigit]
                    have hlen_ge : (v₀ :: v₁ :: v₂ :: r₂).length / 3 = r₂.length / 3 + 1 := by
                      simp only [List.length_cons]; omega
                    refine ⟨fun h0 => by omega, fun _ => ?_⟩
                    rw [hlen_ge, Nat.mul_add, Nat.mul_one, Nat.add_comm]
                    have htake : (v₀ :: v₁ :: v₂ :: r₂).take (3 + 3 * (r₂.length / 3)) =
                        [v₀, v₁, v₂] ++ r₂.take (3 * (r₂.length / 3)) := by
                      change ([v₀, v₁, v₂] ++ r₂).take (3 + 3 * (r₂.length / 3)) = _
                      rw [List.take_append, List.take_of_length_le (by simp)]; simp
                    have hdrop : (v₀ :: v₁ :: v₂ :: r₂).drop (3 + 3 * (r₂.length / 3)) =
                        r₂.drop (3 * (r₂.length / 3)) := by
                      change ([v₀, v₁, v₂] ++ r₂).drop (3 + 3 * (r₂.length / 3)) = _
                      rw [List.drop_append]; simp
                    rw [htake, hdrop]
                    have hblk : isPosAligned3Word [v₀, v₁, v₂] = true := by
                      rw [hv0, hv1, hv2]
                      simp [isPosAligned3Word, isPinned3Word, isCyclic3, nextLayer]
                    cases r₂ with
                    | nil =>
                        exact ⟨by simpa using hblk, .nil, by simp [Suffix3.toWord]⟩
                    | cons v₃ r₃ =>
                        have hcs3 := hcs2.2
                        simp only [isCyclic3, Bool.and_eq_true, beq_iff_eq] at hcs3
                        have hl3 : yLayer v₃ = 0 := by rw [hcs3.1, hl2]; rfl
                        have hlt : (v₃ :: r₃).length < n := by
                          subst hs; simp only [List.length_cons]; omega
                        have hr := ih (v₃ :: r₃).length hlt (v₃ :: r₃) rfl hcs3.2 (fun _ => hl3)
                        by_cases hq : (v₃ :: r₃).length / 3 = 0
                        · rw [hq, Nat.mul_zero, List.take_zero, List.drop_zero, List.append_nil]
                          refine ⟨hblk, ?_⟩
                          rcases hr.1 hq with hnil | ⟨a, ha⟩ | ⟨a, b, hab⟩
                          · exact ⟨.nil, hnil⟩
                          · exact ⟨.layer0 a, ha⟩
                          · exact ⟨.layer01 a b, hab⟩
                        · obtain ⟨hpos, τ, hτ⟩ := hr.2 hq
                          have hne_take :
                              (v₃ :: r₃).take (3 * ((v₃ :: r₃).length / 3)) ≠ [] := by
                            intro he; rw [he] at hpos
                            simp [isPosAligned3Word, isPinned3Word] at hpos
                          have hpos_all : isPosAligned3Word
                              ([v₀, v₁, v₂] ++
                                (v₃ :: r₃).take (3 * ((v₃ :: r₃).length / 3))) = true := by
                            unfold isPosAligned3Word at hblk hpos ⊢
                            rw [isPinned3Word_append_of_ne_nil (List.cons_ne_nil _ _) hne_take]
                            exact ⟨2, hblk, hpos⟩
                          exact ⟨hpos_all, τ, hτ⟩
  exact aux rest.length rest rfl hc h0

/-- Exact correctness of `cyclicDecomp`: every cyclic word `w` is either `ρ.toWord` for a unique
`ρ : Incomp3 m` or `σ.toWord ++ body ++ τ.toWord` with `isPosAligned3Word body = true`. -/
theorem cyclicDecomp_eq {m : Nat} (w : List (Fin (3 * m))) (hc : isCyclic3 w = true) :
    match cyclicDecomp w with
    | Sum.inl ρ => w = ρ.toWord
    | Sum.inr (σ, body, τ) =>
        isPosAligned3Word body = true ∧ w = σ.toWord ++ body ++ τ.toWord := by
  cases w with
  | nil => rfl
  | cons v₀ r₀ =>
      have hlayer : yLayer v₀ = 0 ∨ yLayer v₀ = 1 ∨ yLayer v₀ = 2 := by
        have hlt := (yLayer v₀).isLt; omega
      rcases hlayer with hl0 | hl0 | hl0
      · have hsp := cyclic_layer0_split (v₀ :: r₀) hc (fun _ => hl0)
        unfold cyclicDecomp; dsimp only; rw [hl0]
        simp only [Fin.val_zero, Fin.isValue,
          show ¬ ((0 : Fin 3) = 1 ∧ r₀.isEmpty = true) by simp, ↓reduceIte]
        by_cases hq : (v₀ :: r₀).length / 3 = 0
        · simp only [hq, ↓reduceIte]
          rcases hsp.1 hq with hnil | ⟨a, ha⟩ | ⟨a, b, hab⟩
          · exact absurd hnil (List.cons_ne_nil _ _)
          · rw [ha]; simp [Incomp3.toWord]
          · rw [hab]; simp [Incomp3.toWord]
        · simp only [hq, ↓reduceIte]
          obtain ⟨hpos, τ, hτ⟩ := hsp.2 hq
          have hτ_eq : (match (v₀ :: r₀).drop (3 * ((v₀ :: r₀).length / 3)) with
              | [] => Suffix3.nil
              | [a] => .layer0 (yDigit a)
              | [a, b] => .layer01 (yDigit a) (yDigit b)
              | _ => .nil) = τ := by
            rw [hτ]; cases τ <;> simp [Suffix3.toWord]
          rw [hτ_eq]
          refine ⟨hpos, ?_⟩
          rw [Prefix3.toWord, List.nil_append, ← hτ, List.take_append_drop]
      · have hv0 : v₀ = yIdx m 1 (yDigit v₀) := by rw [← hl0, yIdx_yLayer_yDigit]
        cases r₀ with
        | nil =>
            unfold cyclicDecomp; dsimp only; rw [hl0]
            simp only [List.isEmpty_nil, and_self, ↓reduceIte, Incomp3.toWord]
            rw [← hv0]
        | cons v₁ r₁ =>
            simp only [isCyclic3, Bool.and_eq_true, beq_iff_eq] at hc
            have hl1 : yLayer v₁ = 2 := by rw [hc.1, hl0]; rfl
            have hv1 : v₁ = yIdx m 2 (yDigit v₁) := by rw [← hl1, yIdx_yLayer_yDigit]
            have hcr1 : isCyclic3 r₁ = true := by
              cases r₁ with
              | nil => rfl
              | cons v₂ r₂ =>
                  have := hc.2; simp only [isCyclic3, Bool.and_eq_true] at this; exact this.2
            have hr1_0 : ∀ hne : r₁ ≠ [], yLayer (r₁.head hne) = 0 := by
              intro hne
              cases r₁ with
              | nil => exact absurd rfl hne
              | cons v₂ r₂ =>
                  have := hc.2
                  simp only [isCyclic3, Bool.and_eq_true, beq_iff_eq] at this
                  simp only [List.head_cons]; rw [this.1, hl1]; rfl
            have hsp := cyclic_layer0_split r₁ hcr1 hr1_0
            unfold cyclicDecomp; dsimp only; rw [hl0]
            simp only [Fin.val_one, List.isEmpty_cons, Bool.false_eq_true, and_false, ↓reduceIte]
            by_cases hq : r₁.length / 3 = 0
            · simp only [hq, ↓reduceIte]
              rcases hsp.1 hq with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
              · simp only [Incomp3.toWord, ← hv0, ← hv1]
              · simp only [Incomp3.toWord, yDigit_yIdx, ← hv0, ← hv1]
              · simp only [Incomp3.toWord, yDigit_yIdx, ← hv0, ← hv1]
            · simp only [hq, ↓reduceIte]
              obtain ⟨hpos, τ, hτ⟩ := hsp.2 hq
              have hτ_eq : (match r₁.drop (3 * (r₁.length / 3)) with
                  | [] => Suffix3.nil
                  | [a] => .layer0 (yDigit a)
                  | [a, b] => .layer01 (yDigit a) (yDigit b)
                  | _ => .nil) = τ := by
                rw [hτ]; cases τ <;> simp [Suffix3.toWord]
              rw [hτ_eq]
              refine ⟨hpos, ?_⟩
              rw [Prefix3.toWord, ← hv0, ← hv1, List.append_assoc, ← hτ, List.take_append_drop]
              rfl
      · have hv0 : v₀ = yIdx m 2 (yDigit v₀) := by rw [← hl0, yIdx_yLayer_yDigit]
        have hcr0 : isCyclic3 r₀ = true := by
          cases r₀ with
          | nil => rfl
          | cons v₁ r₁ =>
              simp only [isCyclic3, Bool.and_eq_true] at hc; exact hc.2
        have hr0_0 : ∀ hne : r₀ ≠ [], yLayer (r₀.head hne) = 0 := by
          intro hne
          cases r₀ with
          | nil => exact absurd rfl hne
          | cons v₁ r₁ =>
              simp only [isCyclic3, Bool.and_eq_true, beq_iff_eq] at hc
              simp only [List.head_cons]; rw [hc.1, hl0]; rfl
        have hsp := cyclic_layer0_split r₀ hcr0 hr0_0
        unfold cyclicDecomp; dsimp only; rw [hl0]
        simp only [Fin.val_two, Fin.isValue,
          show ¬ ((2 : Fin 3) = 1 ∧ r₀.isEmpty = true) by simp, ↓reduceIte]
        by_cases hq : r₀.length / 3 = 0
        · simp only [hq, ↓reduceIte]
          rcases hsp.1 hq with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
          · simp only [Incomp3.toWord, ← hv0]
          · simp only [Incomp3.toWord, yDigit_yIdx, ← hv0]
          · simp only [Incomp3.toWord, yDigit_yIdx, ← hv0]
        · simp only [hq, ↓reduceIte]
          obtain ⟨hpos, τ, hτ⟩ := hsp.2 hq
          have hτ_eq : (match r₀.drop (3 * (r₀.length / 3)) with
              | [] => Suffix3.nil
              | [a] => .layer0 (yDigit a)
              | [a, b] => .layer01 (yDigit a) (yDigit b)
              | _ => .nil) = τ := by
            rw [hτ]; cases τ <;> simp [Suffix3.toWord]
          rw [hτ_eq]
          refine ⟨hpos, ?_⟩
          rw [Prefix3.toWord, ← hv0, List.append_assoc, ← hτ, List.take_append_drop]
          rfl

/-- Uniqueness of `(σ, body, τ)` decomposition under `cyclicDecomp`. -/
theorem cyclicDecomp_body {m : Nat} (σ : Prefix3 m) (body : List (Fin (3 * m))) (τ : Suffix3 m)
    (hb : isPosAligned3Word body = true) :
    cyclicDecomp (σ.toWord ++ body ++ τ.toWord) = Sum.inr (σ, body, τ) := by
  obtain ⟨u, hu_ne, rfl⟩ := (isPosAligned3Word_iff_exists_liftWord body).mp hb
  have hlen_u : 1 ≤ u.length := by
    cases u with
    | nil => exact absurd rfl hu_ne
    | cons _ _ => simp
  have hlen_t : τ.toWord.length < 3 := by cases τ <;> simp [Suffix3.toWord]
  have hdiv : (liftWord u ++ τ.toWord).length / 3 = u.length := by
    rw [List.length_append, liftWord_length]; omega
  have htake : (liftWord u ++ τ.toWord).take (3 * u.length) = liftWord u := by
    rw [← liftWord_length u, List.take_left]
  have hdrop : (liftWord u ++ τ.toWord).drop (3 * u.length) = τ.toWord := by
    rw [← liftWord_length u, List.drop_left]
  have hτ_match : (match τ.toWord with
      | [] => Suffix3.nil
      | [a] => .layer0 (yDigit a)
      | [a, b] => .layer01 (yDigit a) (yDigit b)
      | _ => .nil) = τ := by cases τ <;> simp [Suffix3.toWord]
  cases σ with
  | nil =>
      cases u with
      | nil => exact absurd rfl hu_ne
      | cons x xs =>
          have hcons : Prefix3.nil.toWord ++ liftWord (x :: xs) ++ τ.toWord =
              yIdx m 0 (xToDigits x).1 ::
                ([yIdx m 1 (xToDigits x).2.1, yIdx m 2 (xToDigits x).2.2] ++
                  liftWord xs ++ τ.toWord) := by
            simp [Prefix3.toWord, liftWord_cons, liftVarWord]
          have hfull : yIdx m 0 (xToDigits x).1 ::
                ([yIdx m 1 (xToDigits x).2.1, yIdx m 2 (xToDigits x).2.2] ++
                  liftWord xs ++ τ.toWord) = liftWord (x :: xs) ++ τ.toWord := by
            simpa [Prefix3.toWord] using hcons.symm
          rw [hcons]; unfold cyclicDecomp; dsimp only
          rw [yLayer_yIdx, hfull]
          simp only [Fin.val_zero, Fin.isValue, show ¬ ((0 : Fin 3) = 1 ∧
              ([yIdx m 1 (xToDigits x).2.1, yIdx m 2 (xToDigits x).2.2] ++
                liftWord xs ++ τ.toWord).isEmpty = true) by simp, ↓reduceIte, hdiv,
            show (x :: xs).length ≠ 0 by simp, htake, hdrop, hτ_match]
  | layer2 j =>
      have hcons : (Prefix3.layer2 j).toWord ++ liftWord u ++ τ.toWord =
          yIdx m 2 j :: (liftWord u ++ τ.toWord) := by simp [Prefix3.toWord]
      rw [hcons]; unfold cyclicDecomp; dsimp only
      rw [yLayer_yIdx, yDigit_yIdx]
      simp only [Fin.val_two, Fin.isValue,
        show ¬ ((2 : Fin 3) = 1 ∧ (liftWord u ++ τ.toWord).isEmpty = true) by simp,
        ↓reduceIte, hdiv, show u.length ≠ 0 by omega, htake, hdrop, hτ_match]
  | layer12 j₁ j₂ =>
      have hcons : (Prefix3.layer12 j₁ j₂).toWord ++ liftWord u ++ τ.toWord =
          yIdx m 1 j₁ :: yIdx m 2 j₂ :: (liftWord u ++ τ.toWord) := by simp [Prefix3.toWord]
      rw [hcons]; unfold cyclicDecomp; dsimp only
      rw [yLayer_yIdx]
      simp only [Fin.val_one, yDigit_yIdx, List.isEmpty_cons, Bool.false_eq_true, and_false,
        ↓reduceIte, hdiv, show u.length ≠ 0 by omega, htake, hdrop, hτ_match]

/-- `cyclicDecomp ρ.toWord = Sum.inl ρ` for every `ρ : Incomp3 m`. -/
theorem cyclicDecomp_incomp {m : Nat} (ρ : Incomp3 m) :
    cyclicDecomp ρ.toWord = Sum.inl ρ := by
  cases ρ <;> simp [Incomp3.toWord, cyclicDecomp, yLayer_yIdx, yDigit_yIdx]

/-- Every `Incomp3 m` word cannot equal `σ.toWord ++ body ++ τ.toWord` with nonempty aligned `body`. -/
theorem incomp_ne_body {m : Nat} (ρ : Incomp3 m) (σ : Prefix3 m)
    (body : List (Fin (3 * m))) (τ : Suffix3 m) (hb : isPosAligned3Word body = true) :
    ρ.toWord ≠ σ.toWord ++ body ++ τ.toWord := by
  intro h
  have hc := congrArg cyclicDecomp h
  rw [cyclicDecomp_incomp, cyclicDecomp_body σ body τ hb] at hc
  exact Sum.inl_ne_inr hc

/-- No `Incomp3 m` word contains any nonempty 3-aligned contiguous subword. -/
theorem incomp_no_posAligned_subword {m : Nat} (ρ : Incomp3 m) (p b s : List (Fin (3 * m)))
    (hb : isPosAligned3Word b = true) : ρ.toWord ≠ p ++ b ++ s := by
  intro heq
  obtain ⟨wu, hwu_ne, rfl⟩ := (isPosAligned3Word_iff_exists_liftWord b).mp hb
  cases wu with
  | nil => exact absurd rfl hwu_ne
  | cons x xs =>
      have hlen := congrArg List.length heq
      simp only [List.length_append, liftWord_length, List.length_cons] at hlen
      have hbw : liftWord (x :: xs) =
          yIdx m 0 (xToDigits x).1 :: yIdx m 1 (xToDigits x).2.1 ::
            yIdx m 2 (xToDigits x).2.2 :: liftWord xs := by
        simp [liftWord_cons, liftVarWord]
      rw [hbw] at heq
      cases ρ with
      | nil | l0 _ | l1 _ | l2 _ | l01 _ _ | l12 _ _ | l20 _ _ =>
          simp only [Incomp3.toWord, List.length_nil, List.length_cons] at hlen; omega
      | l120 j₁ j₂ j₀ =>
          simp only [Incomp3.toWord, List.length_cons, List.length_nil] at hlen
          have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hp0, List.nil_append] at heq
          have hh := congrArg (fun l => l.head?.map yLayer) heq
          simp [Incomp3.toWord, yLayer_yIdx] at hh
      | l201 j₂ j₀ j₁ =>
          simp only [Incomp3.toWord, List.length_cons, List.length_nil] at hlen
          have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hp0, List.nil_append] at heq
          have hh := congrArg (fun l => l.head?.map yLayer) heq
          simp [Incomp3.toWord, yLayer_yIdx] at hh
      | l1201 j₁ j₂ j₀ j₁' =>
          simp only [Incomp3.toWord, List.length_cons, List.length_nil] at hlen
          cases p with
          | nil =>
              rw [List.nil_append] at heq
              have hh := congrArg (fun l => l.head?.map yLayer) heq
              simp [Incomp3.toWord, yLayer_yIdx] at hh
          | cons a pr =>
              have hpr0 : pr = [] := List.eq_nil_of_length_eq_zero (by
                simp only [List.length_cons] at hlen; omega)
              rw [hpr0] at heq
              have h2 := congrArg (fun l => (l.drop 1).head?.map yLayer) heq
              simp [Incomp3.toWord, yLayer_yIdx] at h2

/-- Every word `σ.toWord ++ b ++ τ.toWord` with nonempty 3-aligned `b` is cyclic. -/
theorem body_toWord_isCyclic3 {m : Nat} (σ : Prefix3 m) (b : List (Fin (3 * m))) (τ : Suffix3 m)
    (hb : isPosAligned3Word b = true) : isCyclic3 (σ.toWord ++ b ++ τ.toWord) = true := by
  obtain ⟨wu, hwu_ne, rfl⟩ := (isPosAligned3Word_iff_exists_liftWord b).mp hb
  cases wu with
  | nil => exact absurd rfl hwu_ne
  | cons x xs =>
      have hlift : isPinned3Word 0 2 (liftWord (x :: xs)) = true :=
        (isPosAligned3Word_iff_exists_liftWord _).mpr ⟨x :: xs, List.cons_ne_nil _ _, rfl⟩
      have hlift_ne : liftWord (x :: xs) ≠ [] := by simp [liftWord_cons, liftVarWord]
      have hlift_c : isCyclic3 (liftWord (x :: xs)) = true := by
        cases hlw : liftWord (x :: xs) with
        | nil => exact absurd hlw hlift_ne
        | cons a as => rw [hlw] at hlift; simp [isPinned3Word] at hlift; exact hlift.2
      have hσc : isCyclic3 (σ.toWord ++ liftWord (x :: xs)) = true := by
        rw [isCyclic3_append_iff]
        refine ⟨by cases σ <;> simp [Prefix3.toWord, isCyclic3, nextLayer], hlift_c,
          fun hσne _ => ?_⟩
        have hhd : yLayer ((liftWord (x :: xs)).head hlift_ne) = 0 := by
          simp [liftWord_cons, liftVarWord]
        rw [hhd]
        cases σ with
        | nil => exact absurd rfl hσne
        | layer2 _ => simp [Prefix3.toWord, nextLayer]
        | layer12 _ _ => simp [Prefix3.toWord, nextLayer]
      rw [isCyclic3_append_iff]
      refine ⟨hσc, by cases τ <;> simp [Suffix3.toWord, isCyclic3, nextLayer], fun _ hτne => ?_⟩
      have hlast : yLayer ((σ.toWord ++ liftWord (x :: xs)).getLast
          (List.append_ne_nil_of_right_ne_nil _ hlift_ne)) = 2 := by
        rw [List.getLast_append_of_ne_nil _ hlift_ne]
        revert hlift_ne hlift
        generalize liftWord (x :: xs) = lw
        intro hpin hne
        cases lw with
        | nil => exact absurd rfl hne
        | cons a as =>
            simp only [isPinned3Word, Bool.and_eq_true, beq_iff_eq] at hpin
            exact hpin.1.2
      rw [hlast]
      cases τ with
      | nil => exact absurd rfl hτne
      | layer0 _ => simp [Suffix3.toWord, nextLayer]
      | layer01 _ _ => simp [Suffix3.toWord, nextLayer]

/-- Any cyclic word ending at layer `2` (or empty) splits as `σ.toWord ++ mid` with aligned `mid`. -/
private theorem cyclic_layer2_end_split {m : Nat} (w : List (Fin (3 * m)))
    (hc : isCyclic3 w = true)
    (h2 : ∀ (hne : w ≠ []), yLayer (w.getLast hne) = 2) :
    ∃ (σ : Prefix3 m) (mid : List (Fin (3 * m))),
      isAligned3Word mid = true ∧ w = σ.toWord ++ mid := by
  have hd := cyclicDecomp_eq w hc
  cases hdec : cyclicDecomp w with
  | inl ρ =>
      rw [hdec] at hd; subst hd
      cases ρ with
      | nil => exact ⟨.nil, [], rfl, rfl⟩
      | l2 j => exact ⟨.layer2 j, [], rfl, by simp [Incomp3.toWord, Prefix3.toWord]⟩
      | l12 j₁ j₂ => exact ⟨.layer12 j₁ j₂, [], rfl, by simp [Incomp3.toWord, Prefix3.toWord]⟩
      | l0 j₀ =>
          have h := h2 (by simp [Incomp3.toWord]); simp [Incomp3.toWord] at h
      | l1 j₁ =>
          have h := h2 (by simp [Incomp3.toWord]); simp [Incomp3.toWord] at h
      | l01 j₀ j₁ =>
          have h := h2 (by simp [Incomp3.toWord]); simp [Incomp3.toWord] at h
      | l20 j₂ j₀ =>
          have h := h2 (by simp [Incomp3.toWord]); simp [Incomp3.toWord] at h
      | l120 j₁ j₂ j₀ =>
          have h := h2 (by simp [Incomp3.toWord]); simp [Incomp3.toWord] at h
      | l201 j₂ j₀ j₁ =>
          have h := h2 (by simp [Incomp3.toWord]); simp [Incomp3.toWord] at h
      | l1201 j₁ j₂ j₀ j₁' =>
          have h := h2 (by simp [Incomp3.toWord]); simp [Incomp3.toWord] at h
  | inr p =>
      rcases p with ⟨σ, body, τ⟩
      rw [hdec] at hd
      obtain ⟨hb, rfl⟩ := hd
      cases τ with
      | nil =>
          refine ⟨σ, body, ?_, by simp [Suffix3.toWord]⟩
          unfold isAligned3Word; rw [show isPinned3Word 0 2 body = true from hb]; simp
      | layer0 j =>
          have h := h2 (List.append_ne_nil_of_right_ne_nil _ (by simp [Suffix3.toWord]))
          rw [List.getLast_append_of_ne_nil _ (by simp [Suffix3.toWord])] at h
          simp [Suffix3.toWord] at h
      | layer01 j₀ j₁ =>
          have h := h2 (List.append_ne_nil_of_right_ne_nil _ (by simp [Suffix3.toWord]))
          rw [List.getLast_append_of_ne_nil _ (by simp [Suffix3.toWord])] at h
          simp [Suffix3.toWord] at h

/-- A polynomial `f` is cyclic-supported if every word with nonzero coefficient satisfies `isCyclic3`. -/
def IsCyclic3Poly {F : Type*} [Semiring F] {m : Nat} (f : NCPoly F (3 * m)) : Prop :=
  ∀ w : List (Fin (3 * m)), ncCoeff w f ≠ 0 → isCyclic3 w = true

/-- Every 3-pinned polynomial of any type `t : PinType` is cyclic-supported. -/
theorem IsPinned3Poly.isCyclic3 {F : Type*} [Semiring F] {m : Nat} {t : PinType}
    {f : NCPoly F (3 * m)} (hf : IsPinned3Poly t f) : IsCyclic3Poly f := by
  intro w hw
  have hp := hf w hw
  cases t with
  | empty =>
      cases w with
      | nil => rfl
      | cons _ _ => simp [isPinTypeWord] at hp
  | span a b =>
      cases w with
      | nil => simp [isPinTypeWord, isPinned3Word] at hp
      | cons v rest =>
          simp only [isPinTypeWord, isPinned3Word, Bool.and_eq_true] at hp
          exact hp.2

/-- Product of two `ncMonomial`s concatenates their words and multiplies their coefficients. -/
theorem ncMonomial_mul_ncMonomial {F : Type*} [Semiring F] {n : Nat}
    (w₁ w₂ : List (Fin n)) (c₁ c₂ : F) :
    ncMonomial w₁ c₁ * ncMonomial w₂ c₂ = ncMonomial (w₁ ++ w₂) (c₁ * c₂) := by
  unfold ncMonomial
  rw [MonoidAlgebra.single_mul_single]
  rfl

/-- `ncMonomial` distributes over finite sums of coefficients. -/
theorem ncMonomial_sum {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (w : List (Fin n)) (s : Finset ι) (c : ι → F) :
    ncMonomial w (∑ i ∈ s, c i) = ∑ i ∈ s, ncMonomial w (c i) := by
  apply ncCoeff_ext; intro u
  rw [ncCoeff_sum]
  by_cases h : w = u
  · subst h; simp
  · simp [h]

/-- Finite support decomposition of any non-commutative polynomial into `ncMonomial`s. -/
theorem eq_sum_support_ncMonomial {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    f = ∑ x ∈ f.coeff.support, ncMonomial (FreeMonoid.toList x) (f.coeff x) := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_sum]
  by_cases hmem : FreeMonoid.ofList w ∈ f.coeff.support
  · rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
    · rw [ncCoeff_ncMonomial]; simp [ncCoeff]
    · intro x _ hne
      rw [ncCoeff_ncMonomial]
      have hne' : FreeMonoid.toList x ≠ w := fun h => hne (by rw [← h]; rfl)
      simp [hne']
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp hmem
    · intro x hx
      rw [ncCoeff_ncMonomial]
      have hne' : FreeMonoid.toList x ≠ w := fun h =>
        hmem (by
          have heq : x = FreeMonoid.ofList w := by rw [← h]; rfl
          exact heq ▸ hx)
      simp [hne']

/-- `gammaIncomp` on a single incomplete monomial. -/
private theorem gammaIncomp_ncMonomial_incomp {F : Type*} [Semiring F] {m : Nat}
    (ρ r : Incomp3 m) (c : F) :
    gammaIncomp ρ (ncMonomial r.toWord c) = if ρ = r then c else 0 := by
  unfold gammaIncomp; rw [ncCoeff_ncMonomial]
  by_cases h : ρ = r
  · subst h; simp
  · have hne : r.toWord ≠ ρ.toWord := fun heq => h (Incomp3.toWord_injective heq).symm
    simp only [h, hne, ↓reduceIte]

/-- `gammaIncomp` vanishes on any single body monomial `σ ++ b ++ τ`. -/
private theorem gammaIncomp_ncMonomial_body {F : Type*} [Semiring F] {m : Nat}
    (ρ : Incomp3 m) (σ : Prefix3 m) (b : List (Fin (3 * m))) (τ : Suffix3 m)
    (hb : isPosAligned3Word b = true) (c : F) :
    gammaIncomp ρ (ncMonomial (σ.toWord ++ b ++ τ.toWord) c) = 0 := by
  unfold gammaIncomp; rw [ncCoeff_ncMonomial]
  have hne : σ.toWord ++ b ++ τ.toWord ≠ ρ.toWord := (incomp_ne_body ρ σ b τ hb).symm
  simp only [hne, ↓reduceIte]

/-- `gammaBody` vanishes on any single incomplete monomial. -/
private theorem gammaBody_ncMonomial_incomp {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (r : Incomp3 m) (c : F) :
    gammaBody σ τ (ncMonomial r.toWord c) = 0 := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_gammaBody, ncCoeff_zero]
  by_cases hw : isPosAligned3Word w = true
  · simp only [hw, ↓reduceIte, ncCoeff_ncMonomial]
    have hne : r.toWord ≠ σ.toWord ++ w ++ τ.toWord := incomp_ne_body r σ w τ hw
    simp only [hne, ↓reduceIte]
  · simp [hw]

/-- `gammaBody` on a single body monomial `σ₀ ++ b₀ ++ τ₀`. -/
private theorem gammaBody_ncMonomial_body {F : Type*} [Semiring F] {m : Nat}
    (σ σ₀ : Prefix3 m) (τ τ₀ : Suffix3 m) (b₀ : List (Fin (3 * m)))
    (hb₀ : isPosAligned3Word b₀ = true) (c : F) :
    gammaBody σ τ (ncMonomial (σ₀.toWord ++ b₀ ++ τ₀.toWord) c) =
      if σ = σ₀ ∧ τ = τ₀ then ncMonomial b₀ c else 0 := by
  apply ncCoeff_ext; intro w
  by_cases hw : isPosAligned3Word w = true
  · rw [ncCoeff_gammaBody]
    simp only [hw, ↓reduceIte, ncCoeff_ncMonomial]
    by_cases hst : σ = σ₀ ∧ τ = τ₀
    · rcases hst with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, ncCoeff_ncMonomial]
      by_cases hwb : b₀ = w
      · subst hwb; simp
      · have hne : σ.toWord ++ b₀ ++ τ.toWord ≠ σ.toWord ++ w ++ τ.toWord := by
          intro heq
          have h1 := List.append_cancel_right heq
          exact hwb (List.append_cancel_left h1)
        simp only [hwb, hne, ↓reduceIte]
    · simp only [hst, ↓reduceIte, ncCoeff_zero]
      have hne : σ₀.toWord ++ b₀ ++ τ₀.toWord ≠ σ.toWord ++ w ++ τ.toWord := by
        intro heq
        have hc := congrArg cyclicDecomp heq
        rw [cyclicDecomp_body σ₀ b₀ τ₀ hb₀, cyclicDecomp_body σ w τ hw] at hc
        have hp := Sum.inr.inj hc
        exact hst ⟨(congrArg Prod.fst hp).symm, (congrArg (fun x => x.2.2) hp).symm⟩
      simp only [hne, ↓reduceIte]
  · rw [ncCoeff_gammaBody]
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    by_cases hst : σ = σ₀ ∧ τ = τ₀
    · simp only [hst, and_self, ↓reduceIte]
      rw [ncCoeff_ncMonomial]
      have hne : b₀ ≠ w := fun h => hw (h ▸ hb₀)
      simp only [hne, ↓reduceIte]
    · simp only [hst, ↓reduceIte, ncCoeff_zero]

/-- `gammaBody` vanishes on any non-cyclic single monomial. -/
private theorem gammaBody_ncMonomial_of_not_cyclic {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (w : List (Fin (3 * m)))
    (hnc : isCyclic3 w ≠ true) (c : F) :
    gammaBody σ τ (ncMonomial w c) = 0 := by
  apply ncCoeff_ext; intro b
  rw [ncCoeff_gammaBody, ncCoeff_zero]
  by_cases hb : isPosAligned3Word b = true
  · simp only [hb, ↓reduceIte, ncCoeff_ncMonomial]
    have hne : w ≠ σ.toWord ++ b ++ τ.toWord := fun h =>
      hnc (h ▸ body_toWord_isCyclic3 σ b τ hb)
    simp only [hne, ↓reduceIte]
  · simp [hb]

/-- Appending a `isPosAligned3Word` and an `isAligned3Word` yields a `isPosAligned3Word`. -/
private theorem isPosAligned3Word_append_aligned {m : Nat} {b a : List (Fin (3 * m))}
    (hb : isPosAligned3Word b = true) (ha : isAligned3Word a = true) :
    isPosAligned3Word (b ++ a) = true := by
  have hba : isAligned3Word b = true := by
    unfold isAligned3Word; rw [show isPinned3Word 0 2 b = true from hb]; simp
  have hal : isAligned3Word (b ++ a) = true := isAligned3Word_append hba ha
  have hne : b ++ a ≠ [] := by
    intro h; have h1 := (List.append_eq_nil_iff.mp h).1
    rw [h1] at hb; simp [isPosAligned3Word, isPinned3Word] at hb
  cases hlist : b ++ a with
  | nil => exact absurd hlist hne
  | cons _ _ =>
      rw [hlist] at hal; unfold isAligned3Word at hal
      simp at hal
      exact hal

/-- Prepending an `isAligned3Word` to a `isPosAligned3Word` yields a `isPosAligned3Word`. -/
private theorem isPosAligned3Word_aligned_append {m : Nat} {a b : List (Fin (3 * m))}
    (ha : isAligned3Word a = true) (hb : isPosAligned3Word b = true) :
    isPosAligned3Word (a ++ b) = true := by
  have hbb : isAligned3Word b = true := by
    unfold isAligned3Word; rw [show isPinned3Word 0 2 b = true from hb]; simp
  have hal : isAligned3Word (a ++ b) = true := isAligned3Word_append ha hbb
  have hne : a ++ b ≠ [] := by
    intro h; have h2 := (List.append_eq_nil_iff.mp h).2
    rw [h2] at hb; simp [isPosAligned3Word, isPinned3Word] at hb
  cases hlist : a ++ b with
  | nil => exact absurd hlist hne
  | cons _ _ =>
      rw [hlist] at hal; unfold isAligned3Word at hal
      simp at hal
      exact hal

/-- Nonempty 3-aligned words are nonempty, start at layer `0`, and end at layer `2`. -/
private theorem posAligned_ne_head_last {m : Nat} {b : List (Fin (3 * m))}
    (hb : isPosAligned3Word b = true) :
    ∃ hne : b ≠ [], yLayer (b.head hne) = 0 ∧ yLayer (b.getLast hne) = 2 := by
  cases b with
  | nil => simp [isPosAligned3Word, isPinned3Word] at hb
  | cons a as =>
      refine ⟨List.cons_ne_nil a as, ?_, ?_⟩
      · simp only [isPosAligned3Word, isPinned3Word, Bool.and_eq_true, beq_iff_eq] at hb
        exact hb.1.1
      · simp only [isPosAligned3Word, isPinned3Word, Bool.and_eq_true, beq_iff_eq] at hb
        exact hb.1.2

/-! ## Section 4: Repaired 4-Case `Lemma 10` Recurrence and Counterexample `[CILM18-E5]` -/

/-- **Repaired `Lemma 10` Incomplete-Word Product Identity (`gammaIncomp_mul`):**
For any cyclic-supported `u, v` over ANY `[Semiring F]`,
`Γ_ρ(u * v) = ∑_{d, e ∈ Incomp3 m : d ++ e = ρ} Γ_d(u) * Γ_e(v)`. -/
theorem gammaIncomp_mul {F : Type*} [Semiring F] {m : Nat}
    {u v : NCPoly F (3 * m)} (hu : IsCyclic3Poly u) (hv : IsCyclic3Poly v) (ρ : Incomp3 m) :
    gammaIncomp ρ (u * v) =
      ∑ d : Incomp3 m, ∑ e : Incomp3 m,
        if d.toWord ++ e.toWord = ρ.toWord then gammaIncomp d u * gammaIncomp e v else 0 := by
  have hmono : ∀ (wu wv : List (Fin (3 * m))) (cu cv : F),
      isCyclic3 wu = true → isCyclic3 wv = true →
      gammaIncomp ρ (ncMonomial wu cu * ncMonomial wv cv) =
        ∑ d : Incomp3 m, ∑ e : Incomp3 m,
          if d.toWord ++ e.toWord = ρ.toWord then
            gammaIncomp d (ncMonomial wu cu) * gammaIncomp e (ncMonomial wv cv)
          else 0 := by
    intro wu wv cu cv hcu hcv
    rw [ncMonomial_mul_ncMonomial]
    have hdu := cyclicDecomp_eq wu hcu
    have hdv := cyclicDecomp_eq wv hcv
    cases hcu_dec : cyclicDecomp wu with
    | inl d₀ =>
        rw [hcu_dec] at hdu; subst hdu
        cases hcv_dec : cyclicDecomp wv with
        | inl e₀ =>
            rw [hcv_dec] at hdv; subst hdv
            symm
            rw [Finset.sum_eq_single d₀]
            · rw [Finset.sum_eq_single e₀]
              · simp only [gammaIncomp_ncMonomial_incomp, ↓reduceIte]
                unfold gammaIncomp; rw [ncCoeff_ncMonomial]
              · intro e _ hne
                simp [gammaIncomp_ncMonomial_incomp, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro d _ hne
              apply Finset.sum_eq_zero; intro e _
              simp [gammaIncomp_ncMonomial_incomp, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        | inr p =>
            rcases p with ⟨sv, bv, τv⟩
            rw [hcv_dec] at hdv
            obtain ⟨hbv, rfl⟩ := hdv
            have hlhs : gammaIncomp ρ
                (ncMonomial (d₀.toWord ++ (sv.toWord ++ bv ++ τv.toWord)) (cu * cv)) = 0 := by
              unfold gammaIncomp; rw [ncCoeff_ncMonomial]
              have hne : d₀.toWord ++ (sv.toWord ++ bv ++ τv.toWord) ≠ ρ.toWord := by
                intro h
                exact incomp_no_posAligned_subword ρ (d₀.toWord ++ sv.toWord) bv τv.toWord hbv
                  (by simpa [List.append_assoc] using h.symm)
              simp only [hne, ↓reduceIte]
            rw [hlhs]; symm
            apply Finset.sum_eq_zero; intro d _
            apply Finset.sum_eq_zero; intro e _
            rw [gammaIncomp_ncMonomial_body e sv bv τv hbv]
            simp
    | inr p =>
        rcases p with ⟨σu, bu, tu⟩
        rw [hcu_dec] at hdu
        obtain ⟨hbu, rfl⟩ := hdu
        have hlhs : gammaIncomp ρ
            (ncMonomial (σu.toWord ++ bu ++ tu.toWord ++ wv) (cu * cv)) = 0 := by
          unfold gammaIncomp; rw [ncCoeff_ncMonomial]
          have hne : σu.toWord ++ bu ++ tu.toWord ++ wv ≠ ρ.toWord := by
            intro h
            exact incomp_no_posAligned_subword ρ σu.toWord bu (tu.toWord ++ wv) hbu
              (by simpa [List.append_assoc] using h.symm)
          simp only [hne, ↓reduceIte]
        rw [hlhs]; symm
        apply Finset.sum_eq_zero; intro d _
        apply Finset.sum_eq_zero; intro e _
        rw [gammaIncomp_ncMonomial_body d σu bu tu hbu]
        simp
  -- Lift from single cyclic monomials to arbitrary cyclic-supported `u, v`:
  conv_lhs => rw [eq_sum_support_ncMonomial u, eq_sum_support_ncMonomial v]
  conv_rhs =>
    arg 2; ext d; arg 2; ext e
    rw [eq_sum_support_ncMonomial u, eq_sum_support_ncMonomial v]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, gammaIncomp_sum]
  have hterm :
      ∑ x ∈ u.coeff.support, ∑ y ∈ v.coeff.support,
          gammaIncomp ρ (ncMonomial (FreeMonoid.toList x) (u.coeff x) *
            ncMonomial (FreeMonoid.toList y) (v.coeff y)) =
        ∑ x ∈ u.coeff.support, ∑ y ∈ v.coeff.support,
          ∑ d : Incomp3 m, ∑ e : Incomp3 m,
            if d.toWord ++ e.toWord = ρ.toWord then
              gammaIncomp d (ncMonomial (FreeMonoid.toList x) (u.coeff x)) *
                gammaIncomp e (ncMonomial (FreeMonoid.toList y) (v.coeff y))
            else 0 := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hcx : isCyclic3 (FreeMonoid.toList x) = true :=
      hu _ (by simpa [ncCoeff] using Finsupp.mem_support_iff.mp hx)
    have hcy : isCyclic3 (FreeMonoid.toList y) = true :=
      hv _ (by simpa [ncCoeff] using Finsupp.mem_support_iff.mp hy)
    exact hmono _ _ _ _ hcx hcy
  rw [hterm]
  conv_rhs =>
    arg 2; ext d; arg 2; ext e
    rw [Finset.sum_mul]
  -- Pull `(d, e)` outside `(x, y)`:
  conv_lhs =>
    arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_lhs =>
    arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hde : d.toWord ++ e.toWord = ρ.toWord
  · simp only [hde, ↓reduceIte, Finset.mul_sum]
  · simp only [hde, ↓reduceIte, Finset.sum_const_zero]

/-- **Repaired 4-Case `Lemma 10` Body Product RHS (`gammaBodyMulRHS`):**
Combines all 4 monotone cases over ANY `[Semiring F]`:
1. `B × B` (`aligned × aligned` + `S × P`),
2. `B × I` (`body × incomplete`),
3. `I × B` (`incomplete × body`),
4. `I × I → aligned` (`incomplete × incomplete` forming a nonempty 3-aligned body). -/
noncomputable def gammaBodyMulRHS {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (u v : NCPoly F (3 * m)) : NCPoly F (3 * m) :=
  (∑ tu : Suffix3 m, ∑ sv : Prefix3 m,
      if isAligned3Word (tu.toWord ++ sv.toWord) = true then
        gammaBody σ tu u * ncMonomial (tu.toWord ++ sv.toWord) 1 * gammaBody sv τ v
      else 0) +
  (∑ tu : Suffix3 m, ∑ iv : Incomp3 m,
      let w₂ := tu.toWord ++ iv.toWord
      if isCyclic3 w₂ = true ∧ τ.toWord.length ≤ w₂.length ∧
          w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
          isAligned3Word (w₂.take (w₂.length - τ.toWord.length)) = true then
        gammaBody σ tu u * ncMonomial (w₂.take (w₂.length - τ.toWord.length)) (gammaIncomp iv v)
      else 0) +
  (∑ iu : Incomp3 m, ∑ sv : Prefix3 m,
      let w₂ := iu.toWord ++ sv.toWord
      if isCyclic3 w₂ = true ∧ σ.toWord.length ≤ w₂.length ∧
          w₂.take σ.toWord.length = σ.toWord ∧
          isAligned3Word (w₂.drop σ.toWord.length) = true then
        ncMonomial (w₂.drop σ.toWord.length) (gammaIncomp iu u) * gammaBody sv τ v
      else 0) +
  (∑ iu : Incomp3 m, ∑ iv : Incomp3 m,
      let w₂ := iu.toWord ++ iv.toWord
      if isCyclic3 w₂ = true ∧
          σ.toWord.length + τ.toWord.length + 3 ≤ w₂.length ∧
          w₂.take σ.toWord.length = σ.toWord ∧
          w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
          isPosAligned3Word ((w₂.drop σ.toWord.length).take
            (w₂.length - σ.toWord.length - τ.toWord.length)) = true then
        ncMonomial ((w₂.drop σ.toWord.length).take
          (w₂.length - σ.toWord.length - τ.toWord.length))
          (gammaIncomp iu u * gammaIncomp iv v)
      else 0)

/-- `gammaBodyMulRHS` distributes over finite sums in its first argument `u`. -/
private theorem gammaBodyMulRHS_sum_left {F : Type*} [Semiring F] {m : Nat} {ι : Type*}
    (σ : Prefix3 m) (τ : Suffix3 m) (s : Finset ι) (f : ι → NCPoly F (3 * m))
    (v : NCPoly F (3 * m)) :
    gammaBodyMulRHS σ τ (∑ i ∈ s, f i) v = ∑ i ∈ s, gammaBodyMulRHS σ τ (f i) v := by
  unfold gammaBodyMulRHS
  simp only [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tu _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sv _ => ?_
    split_ifs
    · simp_rw [gammaBody_sum, Finset.sum_mul]
    · simp
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tu _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iv _ => ?_
    split_ifs
    · simp_rw [gammaBody_sum, Finset.sum_mul]
    · simp
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iu _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sv _ => ?_
    split_ifs
    · simp_rw [gammaIncomp_sum, ncMonomial_sum, Finset.sum_mul]
    · simp
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iu _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iv _ => ?_
    split_ifs
    · simp_rw [gammaIncomp_sum, Finset.sum_mul, ncMonomial_sum]
    · simp

/-- `gammaBodyMulRHS` distributes over finite sums in its second argument `v`. -/
private theorem gammaBodyMulRHS_sum_right {F : Type*} [Semiring F] {m : Nat} {ι : Type*}
    (σ : Prefix3 m) (τ : Suffix3 m) (u : NCPoly F (3 * m))
    (s : Finset ι) (g : ι → NCPoly F (3 * m)) :
    gammaBodyMulRHS σ τ u (∑ i ∈ s, g i) = ∑ i ∈ s, gammaBodyMulRHS σ τ u (g i) := by
  unfold gammaBodyMulRHS
  simp only [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tu _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sv _ => ?_
    split_ifs
    · simp_rw [gammaBody_sum, Finset.mul_sum]
    · simp
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tu _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iv _ => ?_
    split_ifs
    · simp_rw [gammaIncomp_sum, ncMonomial_sum, Finset.mul_sum]
    · simp
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iu _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sv _ => ?_
    split_ifs
    · simp_rw [gammaBody_sum, Finset.mul_sum]
    · simp
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iu _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iv _ => ?_
    split_ifs
    · simp_rw [gammaIncomp_sum, Finset.mul_sum, ncMonomial_sum]
    · simp

/-- Last layer of a `Suffix3` following a positively aligned body. -/
private def Suffix3.lastLayer {m : Nat} : Suffix3 m → Fin 3
  | .nil => 2
  | .layer0 _ => 0
  | .layer01 _ _ => 1

/-- First layer of a `Prefix3` preceding a positively aligned body. -/
private def Prefix3.headLayer {m : Nat} : Prefix3 m → Fin 3
  | .nil => 0
  | .layer2 _ => 2
  | .layer12 _ _ => 1

/-- Last layer of `(σu ++ bu ++ tu)` when `bu` is positively aligned. -/
private theorem yLayer_getLast_body {m : Nat} (σu : Prefix3 m) (bu : List (Fin (3 * m)))
    (tu : Suffix3 m) (hbu_ne : bu ≠ []) (hbu_last : yLayer (bu.getLast hbu_ne) = 2)
    (hneL : σu.toWord ++ bu ++ tu.toWord ≠ []) :
    yLayer ((σu.toWord ++ bu ++ tu.toWord).getLast hneL) = tu.lastLayer := by
  cases tu with
  | nil =>
      simp only [Suffix3.toWord, Suffix3.lastLayer, List.append_nil]
      rw [List.getLast_append_of_ne_nil _ hbu_ne]; exact hbu_last
  | layer0 j =>
      simp only [Suffix3.toWord, Suffix3.lastLayer]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp only [List.getLast_singleton, yLayer_yIdx]
  | layer01 j₀ j₁ =>
      simp only [Suffix3.toWord, Suffix3.lastLayer]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp only [List.getLast_cons_cons, List.getLast_singleton, yLayer_yIdx]

/-- First layer of `(sv ++ bv ++ τv)` when `bv` is positively aligned. -/
private theorem yLayer_head_body {m : Nat} (sv : Prefix3 m) (bv : List (Fin (3 * m)))
    (τv : Suffix3 m) (hbv_ne : bv ≠ []) (hbv_head : yLayer (bv.head hbv_ne) = 0)
    (hneR : sv.toWord ++ bv ++ τv.toWord ≠ []) :
    yLayer ((sv.toWord ++ bv ++ τv.toWord).head hneR) = sv.headLayer := by
  cases sv with
  | nil =>
      simp only [Prefix3.toWord, Prefix3.headLayer, List.nil_append]
      rw [List.head_append_of_ne_nil hbv_ne]; exact hbv_head
  | layer2 j =>
      simp only [Prefix3.toWord, Prefix3.headLayer, List.cons_append, List.nil_append,
        List.head_cons, yLayer_yIdx]
  | layer12 j₁ j₂ =>
      simp only [Prefix3.toWord, Prefix3.headLayer, List.cons_append, List.nil_append,
        List.head_cons, yLayer_yIdx]

/-- Adjacent cyclic layers across a suffix-prefix seam force `t0 ++ s0` to be 3-aligned. -/
private theorem isAligned3Word_of_headLayer_eq_nextLayer {m : Nat}
    (t0 : Suffix3 m) (s0 : Prefix3 m) (hs : s0.headLayer = nextLayer t0.lastLayer) :
    isAligned3Word (t0.toWord ++ s0.toWord) = true := by
  cases t0 with
  | nil =>
      cases s0 with
      | nil => rfl
      | layer2 _ => simp [Prefix3.headLayer, Suffix3.lastLayer, nextLayer] at hs
      | layer12 _ _ => simp [Prefix3.headLayer, Suffix3.lastLayer, nextLayer] at hs
  | layer0 j0 =>
      cases s0 with
      | nil => simp [Prefix3.headLayer, Suffix3.lastLayer, nextLayer] at hs
      | layer2 _ => simp [Prefix3.headLayer, Suffix3.lastLayer, nextLayer] at hs
      | layer12 j1 j2 =>
          simp [Suffix3.toWord, Prefix3.toWord, isAligned3Word, isPinned3Word,
            isCyclic3, nextLayer]
  | layer01 j0 j1 =>
      cases s0 with
      | nil => simp [Prefix3.headLayer, Suffix3.lastLayer, nextLayer] at hs
      | layer2 j2 =>
          simp [Suffix3.toWord, Prefix3.toWord, isAligned3Word, isPinned3Word,
            isCyclic3, nextLayer]
      | layer12 _ _ => simp [Prefix3.headLayer, Suffix3.lastLayer, nextLayer] at hs

/-- Quadrant 1 (`B × B`) of `gammaBody_mul_monomial`. -/
private theorem gammaBody_mul_BB {F : Type*} [Semiring F] {m : Nat}
    (σ σu sv : Prefix3 m) (τ tu τv : Suffix3 m)
    (bu bv : List (Fin (3 * m))) (hbu : isPosAligned3Word bu = true)
    (hbv : isPosAligned3Word bv = true) (cu cv : F) :
    gammaBody σ τ (ncMonomial ((σu.toWord ++ bu ++ tu.toWord) ++ (sv.toWord ++ bv ++ τv.toWord))
        (cu * cv)) =
      gammaBodyMulRHS σ τ (ncMonomial (σu.toWord ++ bu ++ tu.toWord) cu)
        (ncMonomial (sv.toWord ++ bv ++ τv.toWord) cv) := by
  unfold gammaBodyMulRHS
  have hq2 : (∑ tu' : Suffix3 m, ∑ iv : Incomp3 m,
      let w₂ := tu'.toWord ++ iv.toWord
      if isCyclic3 w₂ = true ∧ τ.toWord.length ≤ w₂.length ∧
          w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
          isAligned3Word (w₂.take (w₂.length - τ.toWord.length)) = true then
        gammaBody σ tu' (ncMonomial (σu.toWord ++ bu ++ tu.toWord) cu) *
          ncMonomial (w₂.take (w₂.length - τ.toWord.length))
            (gammaIncomp iv (ncMonomial (sv.toWord ++ bv ++ τv.toWord) cv))
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro tu' _
    apply Finset.sum_eq_zero; intro iv _
    rw [gammaIncomp_ncMonomial_body iv sv bv τv hbv]
    simp only [ncMonomial_zero_coeff, mul_zero, ite_self]
  have hq3 : (∑ iu : Incomp3 m, ∑ sv' : Prefix3 m,
      let w₂ := iu.toWord ++ sv'.toWord
      if isCyclic3 w₂ = true ∧ σ.toWord.length ≤ w₂.length ∧
          w₂.take σ.toWord.length = σ.toWord ∧
          isAligned3Word (w₂.drop σ.toWord.length) = true then
        ncMonomial (w₂.drop σ.toWord.length)
          (gammaIncomp iu (ncMonomial (σu.toWord ++ bu ++ tu.toWord) cu)) *
          gammaBody sv' τ (ncMonomial (sv.toWord ++ bv ++ τv.toWord) cv)
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro iu _
    apply Finset.sum_eq_zero; intro sv' _
    rw [gammaIncomp_ncMonomial_body iu σu bu tu hbu]
    simp only [ncMonomial_zero_coeff, zero_mul, ite_self]
  have hq4 : (∑ iu : Incomp3 m, ∑ iv : Incomp3 m,
      let w₂ := iu.toWord ++ iv.toWord
      if isCyclic3 w₂ = true ∧
          σ.toWord.length + τ.toWord.length + 3 ≤ w₂.length ∧
          w₂.take σ.toWord.length = σ.toWord ∧
          w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
          isPosAligned3Word ((w₂.drop σ.toWord.length).take
            (w₂.length - σ.toWord.length - τ.toWord.length)) = true then
        ncMonomial ((w₂.drop σ.toWord.length).take
          (w₂.length - σ.toWord.length - τ.toWord.length))
          (gammaIncomp iu (ncMonomial (σu.toWord ++ bu ++ tu.toWord) cu) *
            gammaIncomp iv (ncMonomial (sv.toWord ++ bv ++ τv.toWord) cv))
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro iu _
    apply Finset.sum_eq_zero; intro iv _
    rw [gammaIncomp_ncMonomial_body iu σu bu tu hbu]
    simp only [zero_mul, ncMonomial_zero_coeff, ite_self]
  rw [hq2, hq3, hq4, add_zero, add_zero, add_zero]
  have hq1 : (∑ tu' : Suffix3 m, ∑ sv' : Prefix3 m,
      if isAligned3Word (tu'.toWord ++ sv'.toWord) = true then
        gammaBody σ tu' (ncMonomial (σu.toWord ++ bu ++ tu.toWord) cu) *
          ncMonomial (tu'.toWord ++ sv'.toWord) 1 *
          gammaBody sv' τ (ncMonomial (sv.toWord ++ bv ++ τv.toWord) cv)
      else 0) =
      if isAligned3Word (tu.toWord ++ sv.toWord) = true then
        if σ = σu ∧ τ = τv then
          ncMonomial (bu ++ (tu.toWord ++ sv.toWord) ++ bv) (cu * cv)
        else 0
      else 0 := by
    rw [Finset.sum_eq_single tu]
    · rw [Finset.sum_eq_single sv]
      · by_cases hal : isAligned3Word (tu.toWord ++ sv.toWord) = true
        · simp only [hal, ↓reduceIte]
          rw [gammaBody_ncMonomial_body σ σu tu tu bu hbu,
            gammaBody_ncMonomial_body sv sv τ τv bv hbv]
          by_cases hσ : σ = σu <;> by_cases hτ : τ = τv <;>
            simp [hσ, hτ, ncMonomial_mul_ncMonomial]
        · simp [hal]
      · intro sv' _ hne
        rw [gammaBody_ncMonomial_body sv' sv τ τv bv hbv]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro tu' _ hne
      apply Finset.sum_eq_zero; intro sv' _
      rw [gammaBody_ncMonomial_body σ σu tu' tu bu hbu]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hq1]
  by_cases hal : isAligned3Word (tu.toWord ++ sv.toWord) = true
  · simp only [hal, ↓reduceIte]
    have hbv_al : isAligned3Word bv = true := by
      unfold isAligned3Word; rw [show isPinned3Word 0 2 bv = true from hbv]; simp
    have hmid : isPosAligned3Word (bu ++ (tu.toWord ++ sv.toWord) ++ bv) = true :=
      isPosAligned3Word_append_aligned (isPosAligned3Word_append_aligned hbu hal) hbv_al
    have hword : σu.toWord ++ bu ++ tu.toWord ++ (sv.toWord ++ bv ++ τv.toWord) =
        σu.toWord ++ (bu ++ (tu.toWord ++ sv.toWord) ++ bv) ++ τv.toWord := by
      simp [List.append_assoc]
    rw [hword, gammaBody_ncMonomial_body σ σu τ τv _ hmid]
  · simp only [hal, Bool.false_eq_true, ↓reduceIte]
    apply gammaBody_ncMonomial_of_not_cyclic
    intro hcyc
    have hsp := (isCyclic3_append_iff
      (σu.toWord ++ bu ++ tu.toWord) (sv.toWord ++ bv ++ τv.toWord)).mp hcyc
    obtain ⟨hbu_ne, _, hbu_last⟩ := posAligned_ne_head_last hbu
    obtain ⟨hbv_ne, hbv_head, _⟩ := posAligned_ne_head_last hbv
    have hneL : σu.toWord ++ bu ++ tu.toWord ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ hbu_ne) _
    have hneR : sv.toWord ++ bv ++ τv.toWord ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ hbv_ne) _
    have hstep := hsp.2.2 hneL hneR
    have hlastL := yLayer_getLast_body σu bu tu hbu_ne hbu_last hneL
    have hheadR := yLayer_head_body sv bv τv hbv_ne hbv_head hneR
    rw [hlastL, hheadR] at hstep
    exact hal (isAligned3Word_of_headLayer_eq_nextLayer tu sv hstep)

/-- Quadrant 2 (`B × I`) of `gammaBody_mul_monomial`. -/
private theorem gammaBody_mul_BI {F : Type*} [Semiring F] {m : Nat}
    (σ σu : Prefix3 m) (τ tu : Suffix3 m) (bu : List (Fin (3 * m)))
    (hbu : isPosAligned3Word bu = true) (iv : Incomp3 m) (cu cv : F) :
    gammaBody σ τ (ncMonomial ((σu.toWord ++ bu ++ tu.toWord) ++ iv.toWord) (cu * cv)) =
      gammaBodyMulRHS σ τ (ncMonomial (σu.toWord ++ bu ++ tu.toWord) cu)
        (ncMonomial iv.toWord cv) := by
  unfold gammaBodyMulRHS
  have hq1 : (∑ tu' : Suffix3 m, ∑ sv' : Prefix3 m,
      if isAligned3Word (tu'.toWord ++ sv'.toWord) = true then
        gammaBody σ tu' (ncMonomial (σu.toWord ++ bu ++ tu.toWord) cu) *
          ncMonomial (tu'.toWord ++ sv'.toWord) 1 *
          gammaBody sv' τ (ncMonomial iv.toWord cv)
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro tu' _
    apply Finset.sum_eq_zero; intro sv' _
    rw [gammaBody_ncMonomial_incomp]; simp
  have hq3 : (∑ iu : Incomp3 m, ∑ sv' : Prefix3 m,
      let w₂ := iu.toWord ++ sv'.toWord
      if isCyclic3 w₂ = true ∧ σ.toWord.length ≤ w₂.length ∧
          w₂.take σ.toWord.length = σ.toWord ∧
          isAligned3Word (w₂.drop σ.toWord.length) = true then
        ncMonomial (w₂.drop σ.toWord.length)
          (gammaIncomp iu (ncMonomial (σu.toWord ++ bu ++ tu.toWord) cu)) *
          gammaBody sv' τ (ncMonomial iv.toWord cv)
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro iu _
    apply Finset.sum_eq_zero; intro sv' _
    rw [gammaBody_ncMonomial_incomp]; simp
  have hq4 : (∑ iu : Incomp3 m, ∑ iv' : Incomp3 m,
      let w₂ := iu.toWord ++ iv'.toWord
      if isCyclic3 w₂ = true ∧
          σ.toWord.length + τ.toWord.length + 3 ≤ w₂.length ∧
          w₂.take σ.toWord.length = σ.toWord ∧
          w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
          isPosAligned3Word ((w₂.drop σ.toWord.length).take
            (w₂.length - σ.toWord.length - τ.toWord.length)) = true then
        ncMonomial ((w₂.drop σ.toWord.length).take
          (w₂.length - σ.toWord.length - τ.toWord.length))
          (gammaIncomp iu (ncMonomial (σu.toWord ++ bu ++ tu.toWord) cu) *
            gammaIncomp iv' (ncMonomial iv.toWord cv))
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro iu _
    apply Finset.sum_eq_zero; intro iv' _
    rw [gammaIncomp_ncMonomial_body iu σu bu tu hbu]; simp
  rw [hq1, hq3, hq4, zero_add, add_zero, add_zero]
  let w₂ := tu.toWord ++ iv.toWord
  have hq2 : (∑ tu' : Suffix3 m, ∑ iv' : Incomp3 m,
      let w₂' := tu'.toWord ++ iv'.toWord
      if isCyclic3 w₂' = true ∧ τ.toWord.length ≤ w₂'.length ∧
          w₂'.drop (w₂'.length - τ.toWord.length) = τ.toWord ∧
          isAligned3Word (w₂'.take (w₂'.length - τ.toWord.length)) = true then
        gammaBody σ tu' (ncMonomial (σu.toWord ++ bu ++ tu.toWord) cu) *
          ncMonomial (w₂'.take (w₂'.length - τ.toWord.length))
            (gammaIncomp iv' (ncMonomial iv.toWord cv))
      else 0) =
      if isCyclic3 w₂ = true ∧ τ.toWord.length ≤ w₂.length ∧
          w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
          isAligned3Word (w₂.take (w₂.length - τ.toWord.length)) = true then
        if σ = σu then
          ncMonomial (bu ++ w₂.take (w₂.length - τ.toWord.length)) (cu * cv)
        else 0
      else 0 := by
    rw [Finset.sum_eq_single tu]
    · rw [Finset.sum_eq_single iv]
      · by_cases hcond : isCyclic3 w₂ = true ∧ τ.toWord.length ≤ w₂.length ∧
            w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
            isAligned3Word (w₂.take (w₂.length - τ.toWord.length)) = true
        · simp only [w₂] at hcond ⊢
          simp only [hcond]
          rw [gammaBody_ncMonomial_body σ σu tu tu bu hbu, gammaIncomp_ncMonomial_incomp]
          by_cases hσ : σ = σu <;> simp [hσ, ncMonomial_mul_ncMonomial]
        · simp only [w₂] at hcond ⊢
          simp only [hcond, ite_false]
      · intro iv' _ hne
        rw [gammaIncomp_ncMonomial_incomp]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro tu' _ hne
      apply Finset.sum_eq_zero; intro iv' _
      rw [gammaBody_ncMonomial_body σ σu tu' tu bu hbu]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hq2]
  by_cases hcond : isCyclic3 w₂ = true ∧ τ.toWord.length ≤ w₂.length ∧
      w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
      isAligned3Word (w₂.take (w₂.length - τ.toWord.length)) = true
  · simp only [hcond]
    have hmid : isPosAligned3Word (bu ++ w₂.take (w₂.length - τ.toWord.length)) = true :=
      isPosAligned3Word_append_aligned hbu hcond.2.2.2
    have hw2_eq : w₂ = w₂.take (w₂.length - τ.toWord.length) ++ τ.toWord := by
      conv_lhs => rw [← List.take_append_drop (w₂.length - τ.toWord.length) w₂]
      rw [hcond.2.2.1]
    have hword : σu.toWord ++ bu ++ tu.toWord ++ iv.toWord =
        σu.toWord ++ (bu ++ w₂.take (w₂.length - τ.toWord.length)) ++ τ.toWord := by
      have h1 : σu.toWord ++ bu ++ tu.toWord ++ iv.toWord = σu.toWord ++ bu ++ w₂ := by
        dsimp only [w₂]; simp [List.append_assoc]
      rw [h1, hw2_eq]; simp [List.append_assoc]
    rw [hword, gammaBody_ncMonomial_body σ σu τ τ _ hmid]; simp
  · simp only [hcond, ite_false]
    by_cases hcyc : isCyclic3 (σu.toWord ++ bu ++ tu.toWord ++ iv.toWord) = true
    · have h1 : σu.toWord ++ bu ++ tu.toWord ++ iv.toWord = (σu.toWord ++ bu) ++ w₂ := by
        dsimp only [w₂]; simp [List.append_assoc]
      rw [h1] at hcyc
      have hsp := (isCyclic3_append_iff (σu.toWord ++ bu) w₂).mp hcyc
      obtain ⟨hbu_ne, _, hbu_last⟩ := posAligned_ne_head_last hbu
      have hbu_last' : yLayer ((σu.toWord ++ bu).getLast
          (List.append_ne_nil_of_right_ne_nil _ hbu_ne)) = 2 := by
        rw [List.getLast_append_of_ne_nil _ hbu_ne]; exact hbu_last
      have hw2_0 : ∀ hne : w₂ ≠ [], yLayer (w₂.head hne) = 0 := by
        intro hne
        have h := hsp.2.2 (List.append_ne_nil_of_right_ne_nil _ hbu_ne) hne
        rw [hbu_last'] at h; exact h
      have hsplit := cyclic_layer0_split w₂ hsp.2.1 hw2_0
      have hex : ∃ (mid : List (Fin (3 * m))) (τ' : Suffix3 m),
          isAligned3Word mid = true ∧ w₂ = mid ++ τ'.toWord := by
        by_cases hq : w₂.length / 3 = 0
        · rcases hsplit.1 hq with hnil | ⟨a, ha⟩ | ⟨a, b, hab⟩
          · exact ⟨[], .nil, rfl, hnil⟩
          · exact ⟨[], .layer0 a, rfl, ha⟩
          · exact ⟨[], .layer01 a b, rfl, hab⟩
        · obtain ⟨hpos, τ', hτ'⟩ := hsplit.2 hq
          have hal : isAligned3Word (w₂.take (3 * (w₂.length / 3))) = true := by
            unfold isAligned3Word; rw [show isPinned3Word 0 2 _ = true from hpos]; simp
          exact ⟨w₂.take (3 * (w₂.length / 3)), τ', hal, by rw [← hτ', List.take_append_drop]⟩
      obtain ⟨mid, τ', hmid_al, hw2_eq⟩ := hex
      have hpos : isPosAligned3Word (bu ++ mid) = true :=
        isPosAligned3Word_append_aligned hbu hmid_al
      have hword : σu.toWord ++ bu ++ tu.toWord ++ iv.toWord =
          σu.toWord ++ (bu ++ mid) ++ τ'.toWord := by
        rw [h1, hw2_eq]; simp [List.append_assoc]
      rw [hword, gammaBody_ncMonomial_body σ σu τ τ' _ hpos]
      have hτ_ne : τ ≠ τ' := by
        intro hτeq; subst hτeq; apply hcond
        have hlen : w₂.length = mid.length + τ.toWord.length := by
          rw [hw2_eq, List.length_append]
        refine ⟨hsp.2.1, by omega, ?_, ?_⟩
        · rw [show w₂.length - τ.toWord.length = mid.length by omega, hw2_eq, List.drop_left]
        · rw [show w₂.length - τ.toWord.length = mid.length by omega, hw2_eq, List.take_left]
          exact hmid_al
      simp only [hτ_ne, and_false, ite_false]
    · exact gammaBody_ncMonomial_of_not_cyclic σ τ _ hcyc _

/-- Quadrant 3 (`I × B`) of `gammaBody_mul_monomial`. -/
private theorem gammaBody_mul_IB {F : Type*} [Semiring F] {m : Nat}
    (σ sv : Prefix3 m) (τ τv : Suffix3 m) (iu : Incomp3 m)
    (bv : List (Fin (3 * m))) (hbv : isPosAligned3Word bv = true) (cu cv : F) :
    gammaBody σ τ (ncMonomial (iu.toWord ++ (sv.toWord ++ bv ++ τv.toWord)) (cu * cv)) =
      gammaBodyMulRHS σ τ (ncMonomial iu.toWord cu)
        (ncMonomial (sv.toWord ++ bv ++ τv.toWord) cv) := by
  unfold gammaBodyMulRHS
  have hq1 : (∑ tu' : Suffix3 m, ∑ sv' : Prefix3 m,
      if isAligned3Word (tu'.toWord ++ sv'.toWord) = true then
        gammaBody σ tu' (ncMonomial iu.toWord cu) *
          ncMonomial (tu'.toWord ++ sv'.toWord) 1 *
          gammaBody sv' τ (ncMonomial (sv.toWord ++ bv ++ τv.toWord) cv)
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro tu' _
    apply Finset.sum_eq_zero; intro sv' _
    rw [gammaBody_ncMonomial_incomp]; simp
  have hq2 : (∑ tu' : Suffix3 m, ∑ iv' : Incomp3 m,
      let w₂' := tu'.toWord ++ iv'.toWord
      if isCyclic3 w₂' = true ∧ τ.toWord.length ≤ w₂'.length ∧
          w₂'.drop (w₂'.length - τ.toWord.length) = τ.toWord ∧
          isAligned3Word (w₂'.take (w₂'.length - τ.toWord.length)) = true then
        gammaBody σ tu' (ncMonomial iu.toWord cu) *
          ncMonomial (w₂'.take (w₂'.length - τ.toWord.length))
            (gammaIncomp iv' (ncMonomial (sv.toWord ++ bv ++ τv.toWord) cv))
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro tu' _
    apply Finset.sum_eq_zero; intro iv' _
    rw [gammaBody_ncMonomial_incomp]; simp
  have hq4 : (∑ iu' : Incomp3 m, ∑ iv' : Incomp3 m,
      let w₂' := iu'.toWord ++ iv'.toWord
      if isCyclic3 w₂' = true ∧
          σ.toWord.length + τ.toWord.length + 3 ≤ w₂'.length ∧
          w₂'.take σ.toWord.length = σ.toWord ∧
          w₂'.drop (w₂'.length - τ.toWord.length) = τ.toWord ∧
          isPosAligned3Word ((w₂'.drop σ.toWord.length).take
            (w₂'.length - σ.toWord.length - τ.toWord.length)) = true then
        ncMonomial ((w₂'.drop σ.toWord.length).take
          (w₂'.length - σ.toWord.length - τ.toWord.length))
          (gammaIncomp iu' (ncMonomial iu.toWord cu) *
            gammaIncomp iv' (ncMonomial (sv.toWord ++ bv ++ τv.toWord) cv))
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro iu' _
    apply Finset.sum_eq_zero; intro iv' _
    rw [gammaIncomp_ncMonomial_body iv' sv bv τv hbv]; simp
  rw [hq1, hq2, hq4, zero_add, zero_add, add_zero]
  let w₂ := iu.toWord ++ sv.toWord
  have hq3 : (∑ iu' : Incomp3 m, ∑ sv' : Prefix3 m,
      let w₂' := iu'.toWord ++ sv'.toWord
      if isCyclic3 w₂' = true ∧ σ.toWord.length ≤ w₂'.length ∧
          w₂'.take σ.toWord.length = σ.toWord ∧
          isAligned3Word (w₂'.drop σ.toWord.length) = true then
        ncMonomial (w₂'.drop σ.toWord.length) (gammaIncomp iu' (ncMonomial iu.toWord cu)) *
          gammaBody sv' τ (ncMonomial (sv.toWord ++ bv ++ τv.toWord) cv)
      else 0) =
      if isCyclic3 w₂ = true ∧ σ.toWord.length ≤ w₂.length ∧
          w₂.take σ.toWord.length = σ.toWord ∧
          isAligned3Word (w₂.drop σ.toWord.length) = true then
        if τ = τv then
          ncMonomial (w₂.drop σ.toWord.length ++ bv) (cu * cv)
        else 0
      else 0 := by
    rw [Finset.sum_eq_single iu]
    · rw [Finset.sum_eq_single sv]
      · by_cases hcond : isCyclic3 w₂ = true ∧ σ.toWord.length ≤ w₂.length ∧
            w₂.take σ.toWord.length = σ.toWord ∧
            isAligned3Word (w₂.drop σ.toWord.length) = true
        · simp only [w₂] at hcond ⊢
          simp only [hcond]
          rw [gammaIncomp_ncMonomial_incomp, gammaBody_ncMonomial_body sv sv τ τv bv hbv]
          by_cases hτ : τ = τv <;> simp [hτ, ncMonomial_mul_ncMonomial]
        · simp only [w₂] at hcond ⊢
          simp only [hcond, ite_false]
      · intro sv' _ hne
        rw [gammaBody_ncMonomial_body sv' sv τ τv bv hbv]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro iu' _ hne
      apply Finset.sum_eq_zero; intro sv' _
      rw [gammaIncomp_ncMonomial_incomp]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hq3]
  by_cases hcond : isCyclic3 w₂ = true ∧ σ.toWord.length ≤ w₂.length ∧
      w₂.take σ.toWord.length = σ.toWord ∧
      isAligned3Word (w₂.drop σ.toWord.length) = true
  · simp only [hcond]
    have hmid : isPosAligned3Word (w₂.drop σ.toWord.length ++ bv) = true :=
      isPosAligned3Word_aligned_append hcond.2.2.2 hbv
    have hw2_eq : w₂ = σ.toWord ++ w₂.drop σ.toWord.length := by
      conv_lhs => rw [← List.take_append_drop σ.toWord.length w₂]
      rw [hcond.2.2.1]
    have hword : iu.toWord ++ (sv.toWord ++ bv ++ τv.toWord) =
        σ.toWord ++ (w₂.drop σ.toWord.length ++ bv) ++ τv.toWord := by
      have h1 : iu.toWord ++ (sv.toWord ++ bv ++ τv.toWord) = w₂ ++ (bv ++ τv.toWord) := by
        dsimp only [w₂]; simp [List.append_assoc]
      rw [h1, hw2_eq]; simp [List.append_assoc]
    rw [hword, gammaBody_ncMonomial_body σ σ τ τv _ hmid]; simp
  · simp only [hcond, ite_false]
    by_cases hcyc : isCyclic3 (iu.toWord ++ (sv.toWord ++ bv ++ τv.toWord)) = true
    · have h1 : iu.toWord ++ (sv.toWord ++ bv ++ τv.toWord) = w₂ ++ (bv ++ τv.toWord) := by
        dsimp only [w₂]; simp [List.append_assoc]
      rw [h1] at hcyc
      have hsp := (isCyclic3_append_iff w₂ (bv ++ τv.toWord)).mp hcyc
      obtain ⟨hbv_ne, hbv_head, _⟩ := posAligned_ne_head_last hbv
      have hbv_head' : yLayer ((bv ++ τv.toWord).head
          (List.append_ne_nil_of_left_ne_nil hbv_ne _)) = 0 := by
        rw [List.head_append_of_ne_nil hbv_ne]; exact hbv_head
      have hw2_2 : ∀ hne : w₂ ≠ [], yLayer (w₂.getLast hne) = 2 := by
        intro hne
        have h := hsp.2.2 hne (List.append_ne_nil_of_left_ne_nil hbv_ne _)
        rw [hbv_head'] at h
        have h3 := congrArg prevLayer h
        rw [prevLayer_nextLayer] at h3; exact h3.symm
      obtain ⟨σ', mid, hmid_al, hw2_eq⟩ := cyclic_layer2_end_split w₂ hsp.1 hw2_2
      have hpos : isPosAligned3Word (mid ++ bv) = true :=
        isPosAligned3Word_aligned_append hmid_al hbv
      have hword : iu.toWord ++ (sv.toWord ++ bv ++ τv.toWord) =
          σ'.toWord ++ (mid ++ bv) ++ τv.toWord := by
        rw [h1, hw2_eq]; simp [List.append_assoc]
      rw [hword, gammaBody_ncMonomial_body σ σ' τ τv _ hpos]
      have hσ_ne : σ ≠ σ' := by
        intro hσeq; subst hσeq; apply hcond
        have hlen : w₂.length = σ.toWord.length + mid.length := by
          rw [hw2_eq, List.length_append]
        refine ⟨hsp.1, by omega, ?_, ?_⟩
        · rw [hw2_eq, List.take_left]
        · rw [hw2_eq, List.drop_left]; exact hmid_al
      simp only [hσ_ne, false_and, ite_false]
    · exact gammaBody_ncMonomial_of_not_cyclic σ τ _ hcyc _

/-- Quadrant 4 (`I × I → aligned`) of `gammaBody_mul_monomial`. -/
private theorem gammaBody_mul_II {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (iu iv : Incomp3 m) (cu cv : F) :
    gammaBody σ τ (ncMonomial (iu.toWord ++ iv.toWord) (cu * cv)) =
      gammaBodyMulRHS σ τ (ncMonomial iu.toWord cu) (ncMonomial iv.toWord cv) := by
  unfold gammaBodyMulRHS
  have hq1 : (∑ tu' : Suffix3 m, ∑ sv' : Prefix3 m,
      if isAligned3Word (tu'.toWord ++ sv'.toWord) = true then
        gammaBody σ tu' (ncMonomial iu.toWord cu) *
          ncMonomial (tu'.toWord ++ sv'.toWord) 1 *
          gammaBody sv' τ (ncMonomial iv.toWord cv)
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro tu' _
    apply Finset.sum_eq_zero; intro sv' _
    rw [gammaBody_ncMonomial_incomp]; simp
  have hq2 : (∑ tu' : Suffix3 m, ∑ iv' : Incomp3 m,
      let w₂' := tu'.toWord ++ iv'.toWord
      if isCyclic3 w₂' = true ∧ τ.toWord.length ≤ w₂'.length ∧
          w₂'.drop (w₂'.length - τ.toWord.length) = τ.toWord ∧
          isAligned3Word (w₂'.take (w₂'.length - τ.toWord.length)) = true then
        gammaBody σ tu' (ncMonomial iu.toWord cu) *
          ncMonomial (w₂'.take (w₂'.length - τ.toWord.length))
            (gammaIncomp iv' (ncMonomial iv.toWord cv))
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro tu' _
    apply Finset.sum_eq_zero; intro iv' _
    rw [gammaBody_ncMonomial_incomp]; simp
  have hq3 : (∑ iu' : Incomp3 m, ∑ sv' : Prefix3 m,
      let w₂' := iu'.toWord ++ sv'.toWord
      if isCyclic3 w₂' = true ∧ σ.toWord.length ≤ w₂'.length ∧
          w₂'.take σ.toWord.length = σ.toWord ∧
          isAligned3Word (w₂'.drop σ.toWord.length) = true then
        ncMonomial (w₂'.drop σ.toWord.length) (gammaIncomp iu' (ncMonomial iu.toWord cu)) *
          gammaBody sv' τ (ncMonomial iv.toWord cv)
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro iu' _
    apply Finset.sum_eq_zero; intro sv' _
    rw [gammaBody_ncMonomial_incomp]; simp
  rw [hq1, hq2, hq3, zero_add, zero_add, zero_add]
  let w₂ := iu.toWord ++ iv.toWord
  have hq4 : (∑ iu' : Incomp3 m, ∑ iv' : Incomp3 m,
      let w₂' := iu'.toWord ++ iv'.toWord
      if isCyclic3 w₂' = true ∧
          σ.toWord.length + τ.toWord.length + 3 ≤ w₂'.length ∧
          w₂'.take σ.toWord.length = σ.toWord ∧
          w₂'.drop (w₂'.length - τ.toWord.length) = τ.toWord ∧
          isPosAligned3Word ((w₂'.drop σ.toWord.length).take
            (w₂'.length - σ.toWord.length - τ.toWord.length)) = true then
        ncMonomial ((w₂'.drop σ.toWord.length).take
          (w₂'.length - σ.toWord.length - τ.toWord.length))
          (gammaIncomp iu' (ncMonomial iu.toWord cu) *
            gammaIncomp iv' (ncMonomial iv.toWord cv))
      else 0) =
      if isCyclic3 w₂ = true ∧
          σ.toWord.length + τ.toWord.length + 3 ≤ w₂.length ∧
          w₂.take σ.toWord.length = σ.toWord ∧
          w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
          isPosAligned3Word ((w₂.drop σ.toWord.length).take
            (w₂.length - σ.toWord.length - τ.toWord.length)) = true then
        ncMonomial ((w₂.drop σ.toWord.length).take
          (w₂.length - σ.toWord.length - τ.toWord.length)) (cu * cv)
      else 0 := by
    rw [Finset.sum_eq_single iu]
    · rw [Finset.sum_eq_single iv]
      · dsimp only [w₂]
        rw [gammaIncomp_ncMonomial_incomp, gammaIncomp_ncMonomial_incomp]
        simp
      · intro iv' _ hne
        rw [gammaIncomp_ncMonomial_incomp iv' iv cv]
        simp only [hne, ↓reduceIte, mul_zero, ncMonomial_zero_coeff, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro iu' _ hne
      apply Finset.sum_eq_zero; intro iv' _
      rw [gammaIncomp_ncMonomial_incomp iu' iu cu]
      simp only [hne, ↓reduceIte, zero_mul, ncMonomial_zero_coeff, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hq4]
  by_cases hcond : isCyclic3 w₂ = true ∧
      σ.toWord.length + τ.toWord.length + 3 ≤ w₂.length ∧
      w₂.take σ.toWord.length = σ.toWord ∧
      w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
      isPosAligned3Word ((w₂.drop σ.toWord.length).take
        (w₂.length - σ.toWord.length - τ.toWord.length)) = true
  · simp only [hcond]
    let mid := (w₂.drop σ.toWord.length).take
      (w₂.length - σ.toWord.length - τ.toWord.length)
    have hw2_eq : w₂ = σ.toWord ++ mid ++ τ.toWord := by
      have hlen := hcond.2.1
      have h1 : σ.toWord ++ w₂.drop σ.toWord.length = w₂ := by
        have ht : w₂.take σ.toWord.length = σ.toWord := hcond.2.2.1
        calc σ.toWord ++ w₂.drop σ.toWord.length
            = w₂.take σ.toWord.length ++ w₂.drop σ.toWord.length := by rw [ht]
          _ = w₂ := List.take_append_drop σ.toWord.length w₂
      have h2 : mid ++ (w₂.drop σ.toWord.length).drop
          (w₂.length - σ.toWord.length - τ.toWord.length) = w₂.drop σ.toWord.length :=
        List.take_append_drop _ _
      have h3 : (w₂.drop σ.toWord.length).drop
          (w₂.length - σ.toWord.length - τ.toWord.length) = τ.toWord := by
        rw [List.drop_drop,
          show σ.toWord.length + (w₂.length - σ.toWord.length - τ.toWord.length) =
            w₂.length - τ.toWord.length by omega]
        exact hcond.2.2.2.1
      rw [h3] at h2
      rw [List.append_assoc, h2, h1]
    change gammaBody σ τ (ncMonomial w₂ (cu * cv)) = ncMonomial mid (cu * cv)
    rw [hw2_eq, gammaBody_ncMonomial_body σ σ τ τ mid hcond.2.2.2.2]; simp
  · simp only [hcond, ite_false]
    by_cases hcyc : isCyclic3 w₂ = true
    · have hdec := cyclicDecomp_eq w₂ hcyc
      cases hd : cyclicDecomp w₂ with
      | inl ρ =>
          rw [hd] at hdec
          change gammaBody σ τ (ncMonomial w₂ (cu * cv)) = 0
          rw [hdec]; exact gammaBody_ncMonomial_incomp σ τ ρ _
      | inr p =>
          rcases p with ⟨σ', body, τ'⟩
          rw [hd] at hdec
          obtain ⟨hb, hw2_eq⟩ := hdec
          change gammaBody σ τ (ncMonomial w₂ (cu * cv)) = 0
          rw [hw2_eq, gammaBody_ncMonomial_body σ σ' τ τ' body hb]
          have hne : ¬ (σ = σ' ∧ τ = τ') := by
            rintro ⟨rfl, rfl⟩
            apply hcond
            obtain ⟨bu, hbu_ne, rfl⟩ := (isPosAligned3Word_iff_exists_liftWord body).mp hb
            have hblen : 3 ≤ (liftWord bu).length := by
              rw [liftWord_length]
              cases bu with
              | nil => exact absurd rfl hbu_ne
              | cons _ _ => simp only [List.length_cons]; omega
            have hlen : w₂.length =
                σ.toWord.length + (liftWord bu).length + τ.toWord.length := by
              rw [hw2_eq, List.length_append, List.length_append]
            refine ⟨hcyc, by omega, ?_, ?_, ?_⟩
            · rw [hw2_eq, List.append_assoc, List.take_left]
            · have hsub : w₂.length - τ.toWord.length = (σ.toWord ++ liftWord bu).length := by
                rw [hlen, List.length_append]; omega
              rw [hsub, hw2_eq, List.drop_left]
            · have hsub2 : w₂.length - σ.toWord.length - τ.toWord.length = (liftWord bu).length := by
                omega
              rw [hsub2, hw2_eq, List.append_assoc, List.drop_left, List.take_left]
              exact hb
          simp only [hne, ite_false]
    · exact gammaBody_ncMonomial_of_not_cyclic σ τ w₂ hcyc _

/-- Single-monomial core of `gammaBody_mul` dispatching to the 4 `(B/I) × (B/I)` quadrants. -/
private theorem gammaBody_mul_monomial {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (wu wv : List (Fin (3 * m))) (cu cv : F)
    (hcu : isCyclic3 wu = true) (hcv : isCyclic3 wv = true) :
    gammaBody σ τ (ncMonomial wu cu * ncMonomial wv cv) =
      gammaBodyMulRHS σ τ (ncMonomial wu cu) (ncMonomial wv cv) := by
  rw [ncMonomial_mul_ncMonomial]
  have hdu := cyclicDecomp_eq wu hcu
  have hdv := cyclicDecomp_eq wv hcv
  cases hcu_dec : cyclicDecomp wu with
  | inr pu =>
      rcases pu with ⟨σu, bu, tu⟩
      rw [hcu_dec] at hdu; obtain ⟨hbu, rfl⟩ := hdu
      cases hcv_dec : cyclicDecomp wv with
      | inr pv =>
          rcases pv with ⟨sv, bv, τv⟩
          rw [hcv_dec] at hdv; obtain ⟨hbv, rfl⟩ := hdv
          exact gammaBody_mul_BB σ σu sv τ tu τv bu bv hbu hbv cu cv
      | inl iv =>
          rw [hcv_dec] at hdv; subst hdv
          exact gammaBody_mul_BI σ σu τ tu bu hbu iv cu cv
  | inl iu =>
      rw [hcu_dec] at hdu; subst hdu
      cases hcv_dec : cyclicDecomp wv with
      | inr pv =>
          rcases pv with ⟨sv, bv, τv⟩
          rw [hcv_dec] at hdv; obtain ⟨hbv, rfl⟩ := hdv
          exact gammaBody_mul_IB σ sv τ τv iu bv hbv cu cv
      | inl iv =>
          rw [hcv_dec] at hdv; subst hdv
          exact gammaBody_mul_II σ τ iu iv cu cv

/-- **Repaired 4-Case `Lemma 10` Body Product Identity (`gammaBody_mul`):**
Over EVERY semiring `F` (all characteristics `0, 2, 3, 5, p`, and monotone over `Nat`),
whenever `u` and `v` are cyclic-supported, `gammaBody σ τ (u * v) = gammaBodyMulRHS σ τ u v`. -/
theorem gammaBody_mul {F : Type*} [Semiring F] {m : Nat}
    {u v : NCPoly F (3 * m)} (hu : IsCyclic3Poly u) (hv : IsCyclic3Poly v)
    (σ : Prefix3 m) (τ : Suffix3 m) :
    gammaBody σ τ (u * v) = gammaBodyMulRHS σ τ u v := by
  conv_lhs => rw [eq_sum_support_ncMonomial u, eq_sum_support_ncMonomial v]
  conv_rhs => rw [eq_sum_support_ncMonomial u, eq_sum_support_ncMonomial v]
  rw [Finset.sum_mul, gammaBodyMulRHS_sum_left]
  simp_rw [Finset.mul_sum, gammaBody_sum, gammaBodyMulRHS_sum_right]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  have hcx : isCyclic3 (FreeMonoid.toList x) = true :=
    hu _ (by simpa [ncCoeff] using Finsupp.mem_support_iff.mp hx)
  have hcy : isCyclic3 (FreeMonoid.toList y) = true :=
    hv _ (by simpa [ncCoeff] using Finsupp.mem_support_iff.mp hy)
  exact gammaBody_mul_monomial σ τ _ _ _ _ hcx hcy

/-- Paper's restricted 3-sum `Lemma 10` formula omitting both `aligned × aligned`
(`tu = nil, sv = nil`) and `I × I → aligned` (Case 4). -/
noncomputable def paperLemma10RestrictedRHS {F : Type*} [Semiring F] {m : Nat}
    (σ : Prefix3 m) (τ : Suffix3 m) (u v : NCPoly F (3 * m)) : NCPoly F (3 * m) :=
  (∑ tu : Suffix3 m, ∑ sv : Prefix3 m,
      if tu ≠ .nil ∧ sv ≠ .nil ∧ isAligned3Word (tu.toWord ++ sv.toWord) = true then
        gammaBody σ tu u * ncMonomial (tu.toWord ++ sv.toWord) 1 * gammaBody sv τ v
      else 0) +
  (∑ tu : Suffix3 m, ∑ iv : Incomp3 m,
      let w₂ := tu.toWord ++ iv.toWord
      if isCyclic3 w₂ = true ∧ τ.toWord.length ≤ w₂.length ∧
          w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
          isAligned3Word (w₂.take (w₂.length - τ.toWord.length)) = true then
        gammaBody σ tu u * ncMonomial (w₂.take (w₂.length - τ.toWord.length)) (gammaIncomp iv v)
      else 0) +
  (∑ iu : Incomp3 m, ∑ sv : Prefix3 m,
      let w₂ := iu.toWord ++ sv.toWord
      if isCyclic3 w₂ = true ∧ σ.toWord.length ≤ w₂.length ∧
          w₂.take σ.toWord.length = σ.toWord ∧
          isAligned3Word (w₂.drop σ.toWord.length) = true then
        ncMonomial (w₂.drop σ.toWord.length) (gammaIncomp iu u) * gammaBody sv τ v
      else 0)

/-- **Counterexample `[CILM18-E5]` (`cilm18_E5_lemma10_omitted_terms_counterexample`):**
Over EVERY nontrivial semiring `F` (`char(F) = 0, 2, 3, 5, p` and `Nat`) and `0 < m`,
the paper's restricted 3-sum `Lemma 10` formula fails in BOTH omitted regimes:
1. `aligned × aligned`: `u = v = y_{0,0} y_{1,0} y_{2,0}` gives nonzero `gammaBody .nil .nil (u * v)`
   whereas `paperLemma10RestrictedRHS .nil .nil u v = 0`.
2. `I × I → aligned`: `u = y_{0,0}` and `v = y_{1,0} y_{2,0}` give nonzero
   `gammaBody .nil .nil (u * v) = y_{0,0} y_{1,0} y_{2,0}` whereas
   `paperLemma10RestrictedRHS .nil .nil u v = 0`. -/
theorem cilm18_E5_lemma10_omitted_terms_counterexample {F : Type*} [Semiring F] [Nontrivial F]
    {m : Nat} (hm : 0 < m) :
    let j0 : Fin m := ⟨0, hm⟩
    let u₁ : NCPoly F (3 * m) := ncMonomial [yIdx m 0 j0, yIdx m 1 j0, yIdx m 2 j0] 1
    let u₂ : NCPoly F (3 * m) := ncMonomial [yIdx m 0 j0] 1
    let v₂ : NCPoly F (3 * m) := ncMonomial [yIdx m 1 j0, yIdx m 2 j0] 1
    (gammaBody .nil .nil (u₁ * u₁) ≠ paperLemma10RestrictedRHS .nil .nil u₁ u₁) ∧
    (gammaBody .nil .nil (u₂ * v₂) ≠ paperLemma10RestrictedRHS .nil .nil u₂ v₂) := by
  intro j0 u₁ u₂ v₂
  have hb1 : isPosAligned3Word [yIdx m 0 j0, yIdx m 1 j0, yIdx m 2 j0] = true := by
    simp [isPosAligned3Word, isPinned3Word, isCyclic3, nextLayer]
  constructor
  · -- Part 1: `aligned × aligned`
    have hu1_eq : u₁ = ncMonomial
        (Prefix3.nil.toWord ++ [yIdx m 0 j0, yIdx m 1 j0, yIdx m 2 j0] ++ Suffix3.nil.toWord) 1 := by
      simp [u₁, Prefix3.toWord, Suffix3.toWord]
    have hrhs0 : paperLemma10RestrictedRHS .nil .nil u₁ u₁ = 0 := by
      unfold paperLemma10RestrictedRHS
      have h1 : (∑ tu : Suffix3 m, ∑ sv : Prefix3 m,
          if tu ≠ .nil ∧ sv ≠ .nil ∧ isAligned3Word (tu.toWord ++ sv.toWord) = true then
            gammaBody .nil tu u₁ * ncMonomial (tu.toWord ++ sv.toWord) 1 * gammaBody sv .nil u₁
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro tu _
        apply Finset.sum_eq_zero; intro sv _
        split_ifs with h
        · rw [hu1_eq, gammaBody_ncMonomial_body .nil .nil tu .nil _ hb1]
          simp [h.1]
        · rfl
      have h2 : (∑ tu : Suffix3 m, ∑ iv : Incomp3 m,
          let w₂ := tu.toWord ++ iv.toWord
          if isCyclic3 w₂ = true ∧ (Suffix3.nil : Suffix3 m).toWord.length ≤ w₂.length ∧
              w₂.drop (w₂.length - (Suffix3.nil : Suffix3 m).toWord.length) =
                (Suffix3.nil : Suffix3 m).toWord ∧
              isAligned3Word (w₂.take (w₂.length - (Suffix3.nil : Suffix3 m).toWord.length)) =
                true then
            gammaBody .nil tu u₁ *
              ncMonomial (w₂.take (w₂.length - (Suffix3.nil : Suffix3 m).toWord.length))
                (gammaIncomp iv u₁)
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro tu _
        apply Finset.sum_eq_zero; intro iv _
        rw [hu1_eq, gammaIncomp_ncMonomial_body iv .nil _ .nil hb1]
        simp
      have h3 : (∑ iu : Incomp3 m, ∑ sv : Prefix3 m,
          let w₂ := iu.toWord ++ sv.toWord
          if isCyclic3 w₂ = true ∧ (Prefix3.nil : Prefix3 m).toWord.length ≤ w₂.length ∧
              w₂.take (Prefix3.nil : Prefix3 m).toWord.length =
                (Prefix3.nil : Prefix3 m).toWord ∧
              isAligned3Word (w₂.drop (Prefix3.nil : Prefix3 m).toWord.length) = true then
            ncMonomial (w₂.drop (Prefix3.nil : Prefix3 m).toWord.length) (gammaIncomp iu u₁) *
              gammaBody sv .nil u₁
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro iu _
        apply Finset.sum_eq_zero; intro sv _
        rw [hu1_eq, gammaIncomp_ncMonomial_body iu .nil _ .nil hb1]
        simp
      rw [h1, h2, h3, add_zero, add_zero]
    rw [hrhs0]
    intro heq
    have hcoeff := congrArg
      (ncCoeff ([yIdx m 0 j0, yIdx m 1 j0, yIdx m 2 j0] ++
        [yIdx m 0 j0, yIdx m 1 j0, yIdx m 2 j0])) heq
    have hb2 : isPosAligned3Word
        ([yIdx m 0 j0, yIdx m 1 j0, yIdx m 2 j0] ++
          [yIdx m 0 j0, yIdx m 1 j0, yIdx m 2 j0]) = true :=
      isPosAligned3Word_append_aligned hb1
        (by unfold isAligned3Word; rw [show isPinned3Word 0 2 _ = true from hb1]; simp)
    simp only [u₁, ncMonomial_mul_ncMonomial, ncCoeff_gammaBody, hb2, ↓reduceIte,
      Prefix3.toWord, Suffix3.toWord, List.nil_append, List.append_nil,
      ncCoeff_ncMonomial, ncCoeff_zero, one_mul] at hcoeff
    exact one_ne_zero hcoeff
  · -- Part 2: `I × I → aligned`
    have hu2_eq : u₂ = ncMonomial (Incomp3.l0 j0).toWord 1 := rfl
    have hv2_eq : v₂ = ncMonomial (Incomp3.l12 j0 j0).toWord 1 := rfl
    have hrhs0 : paperLemma10RestrictedRHS .nil .nil u₂ v₂ = 0 := by
      unfold paperLemma10RestrictedRHS
      have h1 : (∑ tu : Suffix3 m, ∑ sv : Prefix3 m,
          if tu ≠ .nil ∧ sv ≠ .nil ∧ isAligned3Word (tu.toWord ++ sv.toWord) = true then
            gammaBody .nil tu u₂ * ncMonomial (tu.toWord ++ sv.toWord) 1 * gammaBody sv .nil v₂
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro tu _
        apply Finset.sum_eq_zero; intro sv _
        rw [hu2_eq, gammaBody_ncMonomial_incomp]
        simp
      have h2 : (∑ tu : Suffix3 m, ∑ iv : Incomp3 m,
          let w₂ := tu.toWord ++ iv.toWord
          if isCyclic3 w₂ = true ∧ (Suffix3.nil : Suffix3 m).toWord.length ≤ w₂.length ∧
              w₂.drop (w₂.length - (Suffix3.nil : Suffix3 m).toWord.length) =
                (Suffix3.nil : Suffix3 m).toWord ∧
              isAligned3Word (w₂.take (w₂.length - (Suffix3.nil : Suffix3 m).toWord.length)) =
                true then
            gammaBody .nil tu u₂ *
              ncMonomial (w₂.take (w₂.length - (Suffix3.nil : Suffix3 m).toWord.length))
                (gammaIncomp iv v₂)
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro tu _
        apply Finset.sum_eq_zero; intro iv _
        rw [hu2_eq, gammaBody_ncMonomial_incomp]
        simp
      have h3 : (∑ iu : Incomp3 m, ∑ sv : Prefix3 m,
          let w₂ := iu.toWord ++ sv.toWord
          if isCyclic3 w₂ = true ∧ (Prefix3.nil : Prefix3 m).toWord.length ≤ w₂.length ∧
              w₂.take (Prefix3.nil : Prefix3 m).toWord.length =
                (Prefix3.nil : Prefix3 m).toWord ∧
              isAligned3Word (w₂.drop (Prefix3.nil : Prefix3 m).toWord.length) = true then
            ncMonomial (w₂.drop (Prefix3.nil : Prefix3 m).toWord.length) (gammaIncomp iu u₂) *
              gammaBody sv .nil v₂
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro iu _
        apply Finset.sum_eq_zero; intro sv _
        rw [hv2_eq, gammaBody_ncMonomial_incomp]
        simp
      rw [h1, h2, h3, add_zero, add_zero]
    rw [hrhs0]
    intro heq
    have hcoeff := congrArg (ncCoeff [yIdx m 0 j0, yIdx m 1 j0, yIdx m 2 j0]) heq
    simp only [u₂, v₂, ncMonomial_mul_ncMonomial, List.cons_append, List.nil_append,
      ncCoeff_gammaBody, hb1, ↓reduceIte, Prefix3.toWord, Suffix3.toWord, List.append_nil,
      ncCoeff_ncMonomial, ncCoeff_zero, one_mul] at hcoeff
    exact one_ne_zero hcoeff

/-! ## Section 5: Monotone `AlignedCircuit3` and `cilm18_lemma10_simple_monotone_alignment` -/

/-- Gates of a 3-aligned non-commutative arithmetic circuit over `F` (`3 * m` variables):
every leaf is either a constant `c` or a 3-aligned triple `y_{0, d₀} y_{1, d₁} y_{2, d₂}`, and
internal gates are binary addition and non-commutative multiplication (manifestly monotone over
`F = Nat` and valid over every `[Semiring F]`). -/
inductive AlignedGate3 (F : Type*) (m k : Nat) : Type _ where
  /- Constant gate `ncConst c`. -/
  | const (c : F) : AlignedGate3 F m k
  /- Aligned triple gate `y_{0, d₀} * y_{1, d₁} * y_{2, d₂}`. -/
  | triple (d₀ d₁ d₂ : Fin m) : AlignedGate3 F m k
  /- Binary addition gate `g_a + g_b`. -/
  | add (a b : Fin k) : AlignedGate3 F m k
  /- Binary non-commutative multiplication gate `g_a * g_b`. -/
  | mul (a b : Fin k) : AlignedGate3 F m k

/-- Append-only 3-aligned circuit tape over `F` (`3 * m` variables). -/
structure AlignedTape3 (F : Type*) (m : Nat) : Type _ where
  /- Number of gates in the tape. -/
  size : Nat
  /- Gate at each wire `k : Fin size`, referencing only earlier wires `Fin k.val`. -/
  gates : ∀ k : Fin size, AlignedGate3 F m k.val

/-- Evaluates wire `k < T.size` of an `AlignedTape3`. -/
noncomputable def AlignedTape3.evalGateAux {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) : ∀ (k : Nat), k < T.size → NCPoly F (3 * m) :=
  fun k hk =>
    match T.gates ⟨k, hk⟩ with
    | .const c => ncConst c
    | .triple d₀ d₁ d₂ => ncMonomial [yIdx m 0 d₀, yIdx m 1 d₁, yIdx m 2 d₂] 1
    | .add a b =>
        T.evalGateAux a.val (Nat.lt_trans a.isLt hk) +
        T.evalGateAux b.val (Nat.lt_trans b.isLt hk)
    | .mul a b =>
        T.evalGateAux a.val (Nat.lt_trans a.isLt hk) *
        T.evalGateAux b.val (Nat.lt_trans b.isLt hk)
termination_by k => k

/-- Evaluates wire `v : Fin T.size` of an `AlignedTape3`. -/
noncomputable def AlignedTape3.evalGate {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) (v : Fin T.size) : NCPoly F (3 * m) :=
  T.evalGateAux v.val v.isLt

/-- One-step unfolding equation for `AlignedTape3.evalGateAux`. -/
private theorem AlignedTape3.evalGateAux_unfold {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) (k : Nat) (hk : k < T.size) :
    T.evalGateAux k hk =
      match T.gates ⟨k, hk⟩ with
      | .const c => ncConst c
      | .triple d₀ d₁ d₂ => ncMonomial [yIdx m 0 d₀, yIdx m 1 d₁, yIdx m 2 d₂] 1
      | .add a b =>
          T.evalGateAux a.val (Nat.lt_trans a.isLt hk) +
          T.evalGateAux b.val (Nat.lt_trans b.isLt hk)
      | .mul a b =>
          T.evalGateAux a.val (Nat.lt_trans a.isLt hk) *
          T.evalGateAux b.val (Nat.lt_trans b.isLt hk) := by
  rw [AlignedTape3.evalGateAux]

/-- Every wire of an `AlignedTape3` computes a 3-aligned polynomial. -/
theorem AlignedTape3.evalGate_isAligned3 {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) (v : Fin T.size) : IsAligned3Poly (T.evalGate v) := by
  have aux : ∀ k (hk : k < T.size), IsAligned3Poly (T.evalGateAux k hk) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        rw [AlignedTape3.evalGateAux_unfold]
        cases hgate : T.gates ⟨k, hk⟩ with
        | const c =>
            intro w hw
            rw [ncCoeff_ncConst] at hw
            by_cases h0 : w = []
            · subst h0; rfl
            · simp [h0] at hw
        | triple d₀ d₁ d₂ =>
            intro w hw
            rw [ncCoeff_ncMonomial] at hw
            by_cases h0 : [yIdx m 0 d₀, yIdx m 1 d₁, yIdx m 2 d₂] = w
            · rw [← h0]; simp [isAligned3Word, isPinned3Word, isCyclic3, nextLayer]
            · simp [h0] at hw
        | add a b =>
            exact isAligned3Poly_add (ih a.val a.isLt _) (ih b.val b.isLt _)
        | mul a b =>
            exact isAligned3Poly_mul (ih a.val a.isLt _) (ih b.val b.isLt _)
  exact aux v.val v.isLt

/-- Index-cast transport on `AlignedGate3`. -/
def alignedGate3Cast {F : Type*} {m k₁ k₂ : Nat} (h : k₁ = k₂) :
    AlignedGate3 F m k₁ → AlignedGate3 F m k₂
  | .const c => .const c
  | .triple d₀ d₁ d₂ => .triple d₀ d₁ d₂
  | .add a b => .add ⟨a.val, h ▸ a.isLt⟩ ⟨b.val, h ▸ b.isLt⟩
  | .mul a b => .mul ⟨a.val, h ▸ a.isLt⟩ ⟨b.val, h ▸ b.isLt⟩

/-- Appends one `AlignedGate3` to an `AlignedTape3`. -/
def AlignedTape3.push {F : Type*} {m : Nat} (T : AlignedTape3 F m)
    (g : AlignedGate3 F m T.size) : AlignedTape3 F m where
  size := T.size + 1
  gates k :=
    if hk : k.val < T.size then
      T.gates ⟨k.val, hk⟩
    else
      alignedGate3Cast (by have := k.isLt; omega) g

/-- Pushing a gate preserves the semantics of all earlier wires. -/
theorem AlignedTape3.push_evalGate_castSucc {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) (g : AlignedGate3 F m T.size) (v : Fin T.size) :
    (T.push g).evalGate ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ = T.evalGate v := by
  have aux : ∀ k (hk : k < T.size),
      (T.push g).evalGateAux k (Nat.lt_succ_of_lt hk) = T.evalGateAux k hk := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        rw [AlignedTape3.evalGateAux_unfold (T.push g) k (Nat.lt_succ_of_lt hk),
          AlignedTape3.evalGateAux_unfold T k hk]
        have hg : (T.push g).gates ⟨k, Nat.lt_succ_of_lt hk⟩ = T.gates ⟨k, hk⟩ := by
          simp [AlignedTape3.push, hk]
        rw [hg]
        cases T.gates ⟨k, hk⟩ with
        | const _ => rfl
        | triple _ _ _ => rfl
        | add a b => dsimp only; rw [ih a.val a.isLt _, ih b.val b.isLt _]
        | mul a b => dsimp only; rw [ih a.val a.isLt _, ih b.val b.isLt _]
  exact aux v.val v.isLt

/-- Semantics of the newly pushed top wire of `T.push g`. -/
theorem AlignedTape3.push_evalGate_last {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) (g : AlignedGate3 F m T.size) :
    (T.push g).evalGate ⟨T.size, Nat.lt_succ_self T.size⟩ =
      match g with
      | .const c => ncConst c
      | .triple d₀ d₁ d₂ => ncMonomial [yIdx m 0 d₀, yIdx m 1 d₁, yIdx m 2 d₂] 1
      | .add a b => T.evalGate a + T.evalGate b
      | .mul a b => T.evalGate a * T.evalGate b := by
  unfold AlignedTape3.evalGate
  rw [AlignedTape3.evalGateAux_unfold (T.push g) T.size (Nat.lt_succ_self T.size)]
  have hg : (T.push g).gates ⟨T.size, Nat.lt_succ_self T.size⟩ = alignedGate3Cast rfl g := by
    simp [AlignedTape3.push]
  rw [hg]
  cases g with
  | const c => rfl
  | triple d₀ d₁ d₂ => rfl
  | add a b =>
      dsimp only [alignedGate3Cast]
      change (T.push (.add a b)).evalGate ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ +
          (T.push (.add a b)).evalGate ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ =
        T.evalGate a + T.evalGate b
      rw [T.push_evalGate_castSucc _ a, T.push_evalGate_castSucc _ b]
  | mul a b =>
      dsimp only [alignedGate3Cast]
      change (T.push (.mul a b)).evalGate ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ *
          (T.push (.mul a b)).evalGate ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ =
        T.evalGate a * T.evalGate b
      rw [T.push_evalGate_castSucc _ a, T.push_evalGate_castSucc _ b]

/-- Top-wire evaluation specialization for `.const`. -/
@[simp] theorem AlignedTape3.push_evalGate_const {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) (c : F) :
    (T.push (.const c)).evalGate ⟨T.size, Nat.lt_succ_self T.size⟩ = ncConst c :=
  T.push_evalGate_last (.const c)

/-- Top-wire evaluation specialization for `.triple`. -/
@[simp] theorem AlignedTape3.push_evalGate_triple {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) (d₀ d₁ d₂ : Fin m) :
    (T.push (.triple d₀ d₁ d₂)).evalGate ⟨T.size, Nat.lt_succ_self T.size⟩ =
      ncMonomial [yIdx m 0 d₀, yIdx m 1 d₁, yIdx m 2 d₂] 1 :=
  T.push_evalGate_last (.triple d₀ d₁ d₂)

/-- Top-wire evaluation specialization for `.add`. -/
@[simp] theorem AlignedTape3.push_evalGate_add {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) (a b : Fin T.size) :
    (T.push (.add a b)).evalGate ⟨T.size, Nat.lt_succ_self T.size⟩ =
      T.evalGate a + T.evalGate b :=
  T.push_evalGate_last (.add a b)

/-- Top-wire evaluation specialization for `.mul`. -/
@[simp] theorem AlignedTape3.push_evalGate_mul {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) (a b : Fin T.size) :
    (T.push (.mul a b)).evalGate ⟨T.size, Nat.lt_succ_self T.size⟩ =
      T.evalGate a * T.evalGate b :=
  T.push_evalGate_last (.mul a b)

/-- A complete 3-aligned non-commutative arithmetic circuit with designated output wire. -/
structure AlignedCircuit3 (F : Type*) (m : Nat) : Type _ extends AlignedTape3 F m where
  /- Designated output wire. -/
  out : Fin size

/-- Output polynomial of an `AlignedCircuit3`. -/
noncomputable def AlignedCircuit3.evalOut {F : Type*} [Semiring F] {m : Nat}
    (A : AlignedCircuit3 F m) : NCPoly F (3 * m) :=
  A.toAlignedTape3.evalGate A.out

/-- Exact size-preserving decoder from `AlignedCircuit3 F m` to `NCCircuit F (m ^ 3)`, mapping
each triple gate `y_{0, d₀} y_{1, d₁} y_{2, d₂}` directly to variable `x_{digitsToX (d₀, d₁, d₂)}`. -/
def AlignedCircuit3.toDecodedCircuit {F : Type*} {m : Nat} (A : AlignedCircuit3 F m) :
    NCCircuit F (m ^ 3) where
  size := A.size
  gate k :=
    match A.gates k with
    | .const c => .const c
    | .triple d₀ d₁ d₂ => .var (digitsToX (d₀, d₁, d₂))
    | .add a b => .add a b
    | .mul a b => .mul a b
  out := A.out

/-- `AlignedCircuit3.toDecodedCircuit` evaluates to `decodePoly3 m A.evalOut` over any `[CommSemiring F]`. -/
theorem AlignedCircuit3.toDecodedCircuit_evalOut {F : Type*} [CommSemiring F] {m : Nat}
    (A : AlignedCircuit3 F m) :
    A.toDecodedCircuit.evalOut = decodePoly3 m A.evalOut := by
  have aux : ∀ k (hk : k < A.size),
      A.toDecodedCircuit.evalGate ⟨k, hk⟩ = decodePoly3 m (A.toAlignedTape3.evalGate ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hgate_eq := A.toAlignedTape3.evalGateAux_unfold k hk
        unfold AlignedTape3.evalGate
        rw [hgate_eq]
        cases hg : A.gates ⟨k, hk⟩ with
        | const c =>
            have hdec : A.toDecodedCircuit.gate ⟨k, hk⟩ = .const c := by
              simp [AlignedCircuit3.toDecodedCircuit, hg]
            rw [A.toDecodedCircuit.evalGate_const ⟨k, hk⟩ c hdec, decodePoly3_ncConst]
        | triple d₀ d₁ d₂ =>
            dsimp only
            have hdec : A.toDecodedCircuit.gate ⟨k, hk⟩ = .var (digitsToX (d₀, d₁, d₂)) := by
              simp [AlignedCircuit3.toDecodedCircuit, hg]
            rw [A.toDecodedCircuit.evalGate_var ⟨k, hk⟩ _ hdec]
            have hmon : ncMonomial [yIdx m 0 d₀, yIdx m 1 d₁, yIdx m 2 d₂] (1 : F) =
                ncVar F (yIdx m 0 d₀) * ncVar F (yIdx m 1 d₁) * ncVar F (yIdx m 2 d₂) := by
              simp [ncVar, ncMonomial_mul_ncMonomial]
            rw [hmon, decodePoly3_triple]
        | add a b =>
            dsimp only
            have hdec : A.toDecodedCircuit.gate ⟨k, hk⟩ = .add a b := by
              simp [AlignedCircuit3.toDecodedCircuit, hg]
            rw [A.toDecodedCircuit.evalGate_add ⟨k, hk⟩ a b hdec,
              ih a.val a.isLt (Nat.lt_trans a.isLt hk),
              ih b.val b.isLt (Nat.lt_trans b.isLt hk), decodePoly3_add]
            rfl
        | mul a b =>
            dsimp only
            have hdec : A.toDecodedCircuit.gate ⟨k, hk⟩ = .mul a b := by
              simp [AlignedCircuit3.toDecodedCircuit, hg]
            rw [A.toDecodedCircuit.evalGate_mul ⟨k, hk⟩ a b hdec,
              ih a.val a.isLt (Nat.lt_trans a.isLt hk),
              ih b.val b.isLt (Nat.lt_trans b.isLt hk),
              ← decodePoly3_mul_of_isAligned3
                (A.toAlignedTape3.evalGate_isAligned3 ⟨a.val, Nat.lt_trans a.isLt hk⟩)
                (A.toAlignedTape3.evalGate_isAligned3 ⟨b.val, Nat.lt_trans b.isLt hk⟩)]
            rfl
  exact aux A.out.val A.out.isLt

/-- Computable inverse to `liftWord` on 3-aligned words, reading triples of digits. -/
def unliftWord {m : Nat} : List (Fin (3 * m)) → List (Fin (m ^ 3))
  | v₀ :: v₁ :: v₂ :: rest => digitsToX (yDigit v₀, yDigit v₁, yDigit v₂) :: unliftWord rest
  | _ => []

/-- `liftWord (unliftWord (liftWord u)) = liftWord u`. -/
private theorem liftWord_unliftWord_liftWord {m : Nat} (u : List (Fin (m ^ 3))) :
    liftWord (unliftWord (liftWord u)) = liftWord u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
      simp only [liftWord_cons, liftVarWord, List.cons_append, List.nil_append, unliftWord,
        yDigit_yIdx, ih]
      simp [digitsToX_xToDigits]

/-- `liftWord (unliftWord w) = w` for every 3-aligned word `w`. -/
theorem liftWord_unliftWord_of_isAligned3 {m : Nat} {w : List (Fin (3 * m))}
    (hw : isAligned3Word w = true) : liftWord (unliftWord w) = w := by
  obtain ⟨u, rfl⟩ := (isAligned3Word_iff_exists_liftWord w).mp hw
  exact liftWord_unliftWord_liftWord u

/-- Length of `unliftWord w` is at most `w.length / 3`. -/
theorem unliftWord_length {m : Nat} (w : List (Fin (3 * m))) :
    (unliftWord w).length = w.length / 3 := by
  match w with
  | [] => simp [unliftWord]
  | [_] => simp [unliftWord]
  | [_, _] => simp [unliftWord]
  | _ :: _ :: _ :: rest =>
      simp only [unliftWord, List.length_cons, unliftWord_length rest]
      omega

/- Pushes `ncMonomial (liftWord u) c` onto an `AlignedTape3` using `1 + 2 * u.length` gates. -/
private noncomputable def pushAlignedMonomial {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) (u : List (Fin (m ^ 3))) (c : F) :
    Σ' (T' : AlignedTape3 F m) (w : Fin T'.size) (hsz : T'.size = T.size + (1 + 2 * u.length)),
      (∀ v : Fin T.size, T'.evalGate ⟨v.val, by omega⟩ = T.evalGate v) ∧
      T'.evalGate w = ncMonomial (liftWord u) c := by
  induction u with
  | nil =>
      refine ⟨T.push (.const c), ⟨T.size, Nat.lt_succ_self T.size⟩, rfl, ?_, ?_⟩
      · intro v; exact T.push_evalGate_castSucc _ v
      · rw [T.push_evalGate_last]; rfl
  | cons x xs ih =>
      obtain ⟨T1, wxs, hsz1, hpres1, hev1⟩ := ih
      let d := xToDigits x
      let T2 := T1.push (.triple d.1 d.2.1 d.2.2)
      have hsz2 : T2.size = T1.size + 1 := rfl
      let wx : Fin T2.size := ⟨T1.size, Nat.lt_succ_self T1.size⟩
      let wxs2 : Fin T2.size := ⟨wxs.val, Nat.lt_succ_of_lt wxs.isLt⟩
      let T3 := T2.push (.mul wx wxs2)
      have hsz3 : T3.size = T.size + (1 + 2 * (x :: xs).length) := by
        simp only [T3, T2, AlignedTape3.push, List.length_cons]; omega
      refine ⟨T3, ⟨T2.size, Nat.lt_succ_self T2.size⟩, hsz3, ?_, ?_⟩
      · intro v
        have h1 : T3.evalGate ⟨v.val, by omega⟩ = T2.evalGate ⟨v.val, by omega⟩ :=
          T2.push_evalGate_castSucc _ ⟨v.val, by omega⟩
        have h2 : T2.evalGate ⟨v.val, by omega⟩ = T1.evalGate ⟨v.val, by omega⟩ :=
          T1.push_evalGate_castSucc _ ⟨v.val, by omega⟩
        exact h1.trans (h2.trans (hpres1 v))
      · dsimp only [T3]
        rw [T2.push_evalGate_mul]
        have hwx : T2.evalGate wx = ncMonomial (liftVarWord x) 1 := by
          dsimp only [T2, wx]; rw [T1.push_evalGate_triple]; rfl
        have hwxs : T2.evalGate wxs2 = ncMonomial (liftWord xs) c := by
          dsimp only [T2, wxs2]; rw [T1.push_evalGate_castSucc _ wxs, hev1]
        rw [hwx, hwxs, ncMonomial_mul_ncMonomial, one_mul, liftWord_cons]

/- Generic list-sum emitter on `AlignedTape3` carrying a base-tape extension invariant:
pushes `(l.map val).sum` using at most `1 + (K + 1) * l.length` gates. -/
private noncomputable def pushSumList {F : Type*} [Semiring F] {m : Nat} {α : Type*}
    (T_base : AlignedTape3 F m) (K : Nat) (val : α → NCPoly F (3 * m))
    (emit : ∀ (T0 : AlignedTape3 F m) (hble : T_base.size ≤ T0.size)
        (_hbpres : ∀ x : Fin T_base.size,
          T0.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hble⟩ = T_base.evalGate x)
        (a : α),
      Σ' (T' : AlignedTape3 F m) (w : Fin T'.size) (_hsz : T'.size ≤ T0.size + K)
        (hle : T0.size ≤ T'.size),
        (∀ v : Fin T0.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T0.evalGate v) ∧
        T'.evalGate w = val a)
    (T : AlignedTape3 F m) (hbleT : T_base.size ≤ T.size)
    (hbpresT : ∀ x : Fin T_base.size,
      T.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hbleT⟩ = T_base.evalGate x)
    (l : List α) :
    Σ' (T' : AlignedTape3 F m) (w : Fin T'.size)
      (_hsz : T'.size ≤ T.size + (1 + (K + 1) * l.length)) (hle : T.size ≤ T'.size),
      (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
      T'.evalGate w = (l.map val).sum := by
  induction l with
  | nil =>
      refine ⟨T.push (.const 0), ⟨T.size, Nat.lt_succ_self T.size⟩,
        by simp [AlignedTape3.push], Nat.le_succ T.size, ?_, ?_⟩
      · intro v; exact T.push_evalGate_castSucc _ v
      · rw [T.push_evalGate_last]; simp
  | cons x xs ih =>
      obtain ⟨T1, wxs, hsz1, hle1, hpres1, hev1⟩ := ih
      have hble1 : T_base.size ≤ T1.size := le_trans hbleT hle1
      have hbpres1 : ∀ b : Fin T_base.size,
          T1.evalGate ⟨b.val, Nat.lt_of_lt_of_le b.isLt hble1⟩ = T_base.evalGate b := fun b =>
        (hpres1 ⟨b.val, Nat.lt_of_lt_of_le b.isLt hbleT⟩).trans (hbpresT b)
      obtain ⟨T2, wx, hsz2, hle2, hpres2, hev2⟩ := emit T1 hble1 hbpres1 x
      let wxs2 : Fin T2.size := ⟨wxs.val, Nat.lt_of_lt_of_le wxs.isLt hle2⟩
      let T3 := T2.push (.add wx wxs2)
      have hsz3 : T3.size ≤ T.size + (1 + (K + 1) * (x :: xs).length) := by
        simp only [T3, AlignedTape3.push, List.length_cons]
        have hmul : (K + 1) * (xs.length + 1) = (K + 1) * xs.length + K + 1 := by ring
        omega
      have hle3 : T.size ≤ T3.size :=
        le_trans (le_trans hle1 hle2) (Nat.le_succ T2.size)
      refine ⟨T3, ⟨T2.size, Nat.lt_succ_self T2.size⟩, hsz3, hle3, ?_, ?_⟩
      · intro v
        have h1 : T3.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle3⟩ =
            T2.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt (le_trans hle1 hle2)⟩ :=
          T2.push_evalGate_castSucc _ ⟨v.val, Nat.lt_of_lt_of_le v.isLt (le_trans hle1 hle2)⟩
        have h2 : T2.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt (le_trans hle1 hle2)⟩ =
            T1.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle1⟩ :=
          hpres2 ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle1⟩
        exact h1.trans (h2.trans (hpres1 v))
      · dsimp only [T3]
        rw [T2.push_evalGate_add, hev2]
        have hwxs2 : T2.evalGate wxs2 = (xs.map val).sum := (hpres2 wxs).trans hev1
        rw [hwxs2]; simp [List.map_cons, List.sum_cons]

/-- Helper converting a `Finset.toList` map-sum to a `Finset.sum`. -/
private theorem list_map_sum_toList {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  have h : (s.toList.map f).sum = ((s.toList : Multiset α).map f).sum := by simp
  rw [h, Finset.coe_toList]; rfl

/-- Helper: per-pair `(σ, τ)` gate upper bound for `Lemma 10` compilation. -/
def lemma10PerPairBound (m : Nat) : Nat :=
  8 * (Fintype.card (Suffix3 m) + Fintype.card (Incomp3 m)) *
    (Fintype.card (Prefix3 m) + Fintype.card (Incomp3 m)) + 16

/-- Helper: per-pinned-gate upper bound for `Lemma 10` compilation. -/
def lemma10PerGateBound (m : Nat) : Nat :=
  Fintype.card (Prefix3 m) * Fintype.card (Suffix3 m) * lemma10PerPairBound m + 1

/-- Polynomial bound `lemma10PerGateBound m ≤ 16000 * (m + 1) ^ 12`. -/
theorem lemma10PerGateBound_le (m : Nat) :
    lemma10PerGateBound m ≤ 16000 * (m + 1) ^ 12 := by
  unfold lemma10PerGateBound lemma10PerPairBound
  rw [card_prefix3, card_suffix3, card_incomp3]
  have h1 : 1 + m + m ^ 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
  have h2 : (1 + m + m ^ 2) + (1 + 3 * m + 3 * m ^ 2 + 2 * m ^ 3 + m ^ 4) ≤
      12 * (m + 1) ^ 4 := by
    have ha : m ^ 3 ≤ (m + 1) ^ 4 := by nlinarith
    have hb : m ^ 4 ≤ (m + 1) ^ 4 := by nlinarith
    have hc : m ^ 2 ≤ (m + 1) ^ 4 := by nlinarith
    have hd : m ≤ (m + 1) ^ 4 := by nlinarith
    have he : 1 ≤ (m + 1) ^ 4 := by nlinarith
    nlinarith
  have h12 : (1 + m + m ^ 2) * (1 + m + m ^ 2) ≤ 9 * (m + 1) ^ 4 := by
    nlinarith [Nat.mul_le_mul h1 h1]
  have hsq : ((1 + m + m ^ 2) + (1 + 3 * m + 3 * m ^ 2 + 2 * m ^ 3 + m ^ 4)) *
      ((1 + m + m ^ 2) + (1 + 3 * m + 3 * m ^ 2 + 2 * m ^ 3 + m ^ 4)) ≤
      144 * (m + 1) ^ 8 := by
    have hm2 := Nat.mul_le_mul h2 h2
    calc _ ≤ (12 * (m + 1) ^ 4) * (12 * (m + 1) ^ 4) := hm2
      _ = 144 * (m + 1) ^ 8 := by ring
  have hpos : 1 ≤ (m + 1) ^ 8 := by
    have : 1 ≤ m + 1 := Nat.succ_pos m
    exact Nat.one_le_pow 8 (m + 1) this
  have hpos12 : 1 ≤ (m + 1) ^ 12 := by
    have : 1 ≤ m + 1 := Nat.succ_pos m
    exact Nat.one_le_pow 12 (m + 1) this
  have hinner :
      8 * ((1 + m + m ^ 2) + (1 + 3 * m + 3 * m ^ 2 + 2 * m ^ 3 + m ^ 4)) *
          ((1 + m + m ^ 2) + (1 + 3 * m + 3 * m ^ 2 + 2 * m ^ 3 + m ^ 4)) + 16 ≤
        1168 * (m + 1) ^ 8 := by
    have : 8 * ((1 + m + m ^ 2) + (1 + 3 * m + 3 * m ^ 2 + 2 * m ^ 3 + m ^ 4)) *
        ((1 + m + m ^ 2) + (1 + 3 * m + 3 * m ^ 2 + 2 * m ^ 3 + m ^ 4)) =
        8 * (((1 + m + m ^ 2) + (1 + 3 * m + 3 * m ^ 2 + 2 * m ^ 3 + m ^ 4)) *
          ((1 + m + m ^ 2) + (1 + 3 * m + 3 * m ^ 2 + 2 * m ^ 3 + m ^ 4))) := by ring
    omega
  have hprod := Nat.mul_le_mul h12 hinner
  calc _ ≤ (9 * (m + 1) ^ 4) * (1168 * (m + 1) ^ 8) + 1 := by omega
    _ = 10512 * (m + 1) ^ 12 + 1 := by ring
    _ ≤ 16000 * (m + 1) ^ 12 := by omega

/- Emits `gammaBodyMulRHS σ τ u v` onto `T` given wires for `gammaBody _ _ u` and `gammaBody _ _ v`,
using at most `lemma10PerPairBound m` gates. -/
private noncomputable def pushGammaBodyMulPair {F : Type*} [Semiring F] {m : Nat}
    (T : AlignedTape3 F m) (u v : NCPoly F (3 * m))
    (wu : Prefix3 m → Suffix3 m → Fin T.size)
    (wv : Prefix3 m → Suffix3 m → Fin T.size)
    (hwu : ∀ σ' τ', T.evalGate (wu σ' τ') = gammaBody σ' τ' u)
    (hwv : ∀ σ' τ', T.evalGate (wv σ' τ') = gammaBody σ' τ' v)
    (σ : Prefix3 m) (τ : Suffix3 m) :
    Σ' (T' : AlignedTape3 F m) (w : Fin T'.size)
      (_hsz : T'.size ≤ T.size + lemma10PerPairBound m) (hle : T.size ≤ T'.size),
      (∀ x : Fin T.size, T'.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hle⟩ = T.evalGate x) ∧
      T'.evalGate w = gammaBodyMulRHS σ τ u v := by
  -- Quadrant 1: `B × B`
  let val1 : Suffix3 m × Prefix3 m → NCPoly F (3 * m) := fun p =>
    if isAligned3Word (p.1.toWord ++ p.2.toWord) = true then
      gammaBody σ p.1 u * ncMonomial (p.1.toWord ++ p.2.toWord) 1 * gammaBody p.2 τ v
    else 0
  let l1 : List (Suffix3 m × Prefix3 m) := (Finset.univ : Finset (Suffix3 m × Prefix3 m)).toList
  have hl1 : l1.length = Fintype.card (Suffix3 m) * Fintype.card (Prefix3 m) := by
    simp [l1, Finset.length_toList, Fintype.card_prod]
  let r1 := pushSumList T 7 val1 (fun T0 hble0 hbpres0 p => by
    by_cases hal : isAligned3Word (p.1.toWord ++ p.2.toWord) = true
    · have hlen_u : (unliftWord (p.1.toWord ++ p.2.toWord)).length ≤ 1 := by
        rw [unliftWord_length, List.length_append]
        have := p.1.toWord_length_le; have := p.2.toWord_length_le; omega
      obtain ⟨T1, wmid, hsz1, hpres1, hev1⟩ :=
        pushAlignedMonomial T0 (unliftWord (p.1.toWord ++ p.2.toWord)) (1 : F)
      have hle1 : T0.size ≤ T1.size := by omega
      let wu1 : Fin T1.size := ⟨(wu σ p.1).val, Nat.lt_of_lt_of_le (wu σ p.1).isLt (le_trans hble0 hle1)⟩
      let T2 := T1.push (.mul wu1 wmid)
      let wleft : Fin T2.size := ⟨T1.size, Nat.lt_succ_self T1.size⟩
      let wv2 : Fin T2.size :=
        ⟨(wv p.2 τ).val, Nat.lt_of_lt_of_le (wv p.2 τ).isLt
          (le_trans (le_trans hble0 hle1) (Nat.le_succ T1.size))⟩
      let T3 := T2.push (.mul wleft wv2)
      have hsz3 : T3.size ≤ T0.size + 7 := by simp only [T3, T2, AlignedTape3.push]; omega
      have hle3 : T0.size ≤ T3.size := by simp only [T3, T2, AlignedTape3.push]; omega
      refine ⟨T3, ⟨T2.size, Nat.lt_succ_self T2.size⟩, hsz3, hle3, ?_, ?_⟩
      · intro x
        have e1 := T2.push_evalGate_castSucc (.mul wleft wv2) ⟨x.val, by simp [T2, AlignedTape3.push]; omega⟩
        have e2 := T1.push_evalGate_castSucc (.mul wu1 wmid) ⟨x.val, by omega⟩
        exact e1.trans (e2.trans (hpres1 x))
      · dsimp only [T3]
        rw [T2.push_evalGate_mul]
        have eleft : T2.evalGate wleft = gammaBody σ p.1 u * ncMonomial (p.1.toWord ++ p.2.toWord) 1 := by
          dsimp only [T2, wleft]
          rw [T1.push_evalGate_mul, hev1, liftWord_unliftWord_of_isAligned3 hal]
          have hwu1 : T1.evalGate wu1 = gammaBody σ p.1 u := by
            have := (hpres1 ⟨(wu σ p.1).val, Nat.lt_of_lt_of_le (wu σ p.1).isLt hble0⟩).trans
              (hbpres0 (wu σ p.1))
            simpa [wu1, hwu] using this
          rw [hwu1]
        have ev2 : T2.evalGate wv2 = gammaBody p.2 τ v := by
          dsimp only [T2, wv2]
          have e1 := T1.push_evalGate_castSucc (.mul wu1 wmid)
            ⟨(wv p.2 τ).val, Nat.lt_of_lt_of_le (wv p.2 τ).isLt (le_trans hble0 hle1)⟩
          have e2 := (hpres1 ⟨(wv p.2 τ).val, Nat.lt_of_lt_of_le (wv p.2 τ).isLt hble0⟩).trans
            (hbpres0 (wv p.2 τ))
          simpa [hwv] using e1.trans e2
        rw [eleft, ev2]; simp [val1, hal]
    · exact ⟨T0.push (.const 0), ⟨T0.size, Nat.lt_succ_self T0.size⟩,
        by simp [AlignedTape3.push], Nat.le_succ _, fun x => T0.push_evalGate_castSucc _ x,
        by rw [T0.push_evalGate_const]; simp [val1, hal]⟩) T le_rfl (fun _ => rfl) l1
  obtain ⟨T1, w1, hsz1, hle1, hpres1, hev1⟩ := r1
  -- Quadrant 2: `B × I`
  let val2 : Suffix3 m × Incomp3 m → NCPoly F (3 * m) := fun p =>
    let w₂ := p.1.toWord ++ p.2.toWord
    if isCyclic3 w₂ = true ∧ τ.toWord.length ≤ w₂.length ∧
        w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
        isAligned3Word (w₂.take (w₂.length - τ.toWord.length)) = true then
      gammaBody σ p.1 u * ncMonomial (w₂.take (w₂.length - τ.toWord.length)) (gammaIncomp p.2 v)
    else 0
  let l2 : List (Suffix3 m × Incomp3 m) := (Finset.univ : Finset (Suffix3 m × Incomp3 m)).toList
  have hl2 : l2.length = Fintype.card (Suffix3 m) * Fintype.card (Incomp3 m) := by
    simp [l2, Finset.length_toList, Fintype.card_prod]
  let r2 := pushSumList T 7 val2 (fun T0 hble0 hbpres0 p => by
    let w₂ := p.1.toWord ++ p.2.toWord
    by_cases hcond : isCyclic3 w₂ = true ∧ τ.toWord.length ≤ w₂.length ∧
        w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
        isAligned3Word (w₂.take (w₂.length - τ.toWord.length)) = true
    · let mid := w₂.take (w₂.length - τ.toWord.length)
      have hlen_u : (unliftWord mid).length ≤ 2 := by
        rw [unliftWord_length]
        have h1 : mid.length ≤ w₂.length := by simp [mid]
        have h2 : w₂.length ≤ 6 := by
          dsimp only [w₂]; rw [List.length_append]
          have := p.1.toWord_length_le; have := p.2.toWord_length_le; omega
        omega
      obtain ⟨Ta, wmid, hsza, hpresa, heva⟩ :=
        pushAlignedMonomial T0 (unliftWord mid) (gammaIncomp p.2 v)
      have hlea : T0.size ≤ Ta.size := by omega
      let wua : Fin Ta.size := ⟨(wu σ p.1).val, Nat.lt_of_lt_of_le (wu σ p.1).isLt (le_trans hble0 hlea)⟩
      let Tb := Ta.push (.mul wua wmid)
      have hszb : Tb.size ≤ T0.size + 7 := by simp only [Tb, AlignedTape3.push]; omega
      have hleb : T0.size ≤ Tb.size := by simp only [Tb, AlignedTape3.push]; omega
      refine ⟨Tb, ⟨Ta.size, Nat.lt_succ_self Ta.size⟩, hszb, hleb, ?_, ?_⟩
      · intro x
        exact (Ta.push_evalGate_castSucc _ ⟨x.val, by omega⟩).trans (hpresa x)
      · dsimp only [Tb]
        rw [Ta.push_evalGate_mul, heva, liftWord_unliftWord_of_isAligned3 hcond.2.2.2]
        have hwua : Ta.evalGate wua = gammaBody σ p.1 u := by
          have := (hpresa ⟨(wu σ p.1).val, Nat.lt_of_lt_of_le (wu σ p.1).isLt hble0⟩).trans
            (hbpres0 (wu σ p.1))
          simpa [wua, hwu] using this
        rw [hwua]; dsimp only [val2]; dsimp only [w₂] at hcond
        exact (ite_eq_left_iff.mpr fun h => absurd hcond h).symm
    · exact ⟨T0.push (.const 0), ⟨T0.size, Nat.lt_succ_self T0.size⟩,
        by simp [AlignedTape3.push], Nat.le_succ _, fun x => T0.push_evalGate_castSucc _ x, by
          rw [T0.push_evalGate_const, ncConst_zero_eq]
          dsimp only [val2]; dsimp only [w₂] at hcond
          exact (ite_eq_right_iff.mpr fun h => absurd h hcond).symm⟩) T1 hle1 hpres1 l2
  obtain ⟨T2, w2, hsz2, hle2, hpres2, hev2⟩ := r2
  have hble2 : T.size ≤ T2.size := le_trans hle1 hle2
  have hbpres2 : ∀ x : Fin T.size,
      T2.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hble2⟩ = T.evalGate x := fun x =>
    (hpres2 ⟨x.val, Nat.lt_of_lt_of_le x.isLt hle1⟩).trans (hpres1 x)
  -- Quadrant 3: `I × B`
  let val3 : Incomp3 m × Prefix3 m → NCPoly F (3 * m) := fun p =>
    let w₂ := p.1.toWord ++ p.2.toWord
    if isCyclic3 w₂ = true ∧ σ.toWord.length ≤ w₂.length ∧
        w₂.take σ.toWord.length = σ.toWord ∧
        isAligned3Word (w₂.drop σ.toWord.length) = true then
      ncMonomial (w₂.drop σ.toWord.length) (gammaIncomp p.1 u) * gammaBody p.2 τ v
    else 0
  let l3 : List (Incomp3 m × Prefix3 m) := (Finset.univ : Finset (Incomp3 m × Prefix3 m)).toList
  have hl3 : l3.length = Fintype.card (Incomp3 m) * Fintype.card (Prefix3 m) := by
    simp [l3, Finset.length_toList, Fintype.card_prod]
  let r3 := pushSumList T 7 val3 (fun T0 hble0 hbpres0 p => by
    let w₂ := p.1.toWord ++ p.2.toWord
    by_cases hcond : isCyclic3 w₂ = true ∧ σ.toWord.length ≤ w₂.length ∧
        w₂.take σ.toWord.length = σ.toWord ∧
        isAligned3Word (w₂.drop σ.toWord.length) = true
    · let mid := w₂.drop σ.toWord.length
      have hlen_u : (unliftWord mid).length ≤ 2 := by
        rw [unliftWord_length]
        have h1 : mid.length ≤ w₂.length := by simp [mid]
        have h2 : w₂.length ≤ 6 := by
          dsimp only [w₂]; rw [List.length_append]
          have := p.1.toWord_length_le; have := p.2.toWord_length_le; omega
        omega
      obtain ⟨Ta, wmid, hsza, hpresa, heva⟩ :=
        pushAlignedMonomial T0 (unliftWord mid) (gammaIncomp p.1 u)
      have hlea : T0.size ≤ Ta.size := by omega
      let wva : Fin Ta.size := ⟨(wv p.2 τ).val, Nat.lt_of_lt_of_le (wv p.2 τ).isLt (le_trans hble0 hlea)⟩
      let Tb := Ta.push (.mul wmid wva)
      have hszb : Tb.size ≤ T0.size + 7 := by simp only [Tb, AlignedTape3.push]; omega
      have hleb : T0.size ≤ Tb.size := by simp only [Tb, AlignedTape3.push]; omega
      refine ⟨Tb, ⟨Ta.size, Nat.lt_succ_self Ta.size⟩, hszb, hleb, ?_, ?_⟩
      · intro x
        exact (Ta.push_evalGate_castSucc _ ⟨x.val, by omega⟩).trans (hpresa x)
      · dsimp only [Tb]
        rw [Ta.push_evalGate_mul, heva, liftWord_unliftWord_of_isAligned3 hcond.2.2.2]
        have hwva : Ta.evalGate wva = gammaBody p.2 τ v := by
          have := (hpresa ⟨(wv p.2 τ).val, Nat.lt_of_lt_of_le (wv p.2 τ).isLt hble0⟩).trans
            (hbpres0 (wv p.2 τ))
          simpa [wva, hwv] using this
        rw [hwva]; dsimp only [val3]; dsimp only [w₂] at hcond
        exact (ite_eq_left_iff.mpr fun h => absurd hcond h).symm
    · exact ⟨T0.push (.const 0), ⟨T0.size, Nat.lt_succ_self T0.size⟩,
        by simp [AlignedTape3.push], Nat.le_succ _, fun x => T0.push_evalGate_castSucc _ x, by
          rw [T0.push_evalGate_const, ncConst_zero_eq]
          dsimp only [val3]; dsimp only [w₂] at hcond
          exact (ite_eq_right_iff.mpr fun h => absurd h hcond).symm⟩) T2 hble2 hbpres2 l3
  obtain ⟨T3, w3, hsz3, hle3, hpres3, hev3⟩ := r3
  have hble3 : T.size ≤ T3.size := le_trans hble2 hle3
  have hbpres3 : ∀ x : Fin T.size,
      T3.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hble3⟩ = T.evalGate x := fun x =>
    (hpres3 ⟨x.val, Nat.lt_of_lt_of_le x.isLt hble2⟩).trans (hbpres2 x)
  -- Quadrant 4: `I × I → aligned`
  let val4 : Incomp3 m × Incomp3 m → NCPoly F (3 * m) := fun p =>
    let w₂ := p.1.toWord ++ p.2.toWord
    if isCyclic3 w₂ = true ∧
        σ.toWord.length + τ.toWord.length + 3 ≤ w₂.length ∧
        w₂.take σ.toWord.length = σ.toWord ∧
        w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
        isPosAligned3Word ((w₂.drop σ.toWord.length).take
          (w₂.length - σ.toWord.length - τ.toWord.length)) = true then
      ncMonomial ((w₂.drop σ.toWord.length).take
        (w₂.length - σ.toWord.length - τ.toWord.length))
        (gammaIncomp p.1 u * gammaIncomp p.2 v)
    else 0
  let l4 : List (Incomp3 m × Incomp3 m) := (Finset.univ : Finset (Incomp3 m × Incomp3 m)).toList
  have hl4 : l4.length = Fintype.card (Incomp3 m) * Fintype.card (Incomp3 m) := by
    simp [l4, Finset.length_toList, Fintype.card_prod]
  let r4 := pushSumList T 7 val4 (fun T0 _ _ p => by
    let w₂ := p.1.toWord ++ p.2.toWord
    by_cases hcond : isCyclic3 w₂ = true ∧
        σ.toWord.length + τ.toWord.length + 3 ≤ w₂.length ∧
        w₂.take σ.toWord.length = σ.toWord ∧
        w₂.drop (w₂.length - τ.toWord.length) = τ.toWord ∧
        isPosAligned3Word ((w₂.drop σ.toWord.length).take
          (w₂.length - σ.toWord.length - τ.toWord.length)) = true
    · let mid := (w₂.drop σ.toWord.length).take (w₂.length - σ.toWord.length - τ.toWord.length)
      have hmid_al : isAligned3Word mid = true := by
        unfold isAligned3Word
        have hp : isPinned3Word 0 2 mid = true := hcond.2.2.2.2
        rw [hp]; simp
      have hlen_u : (unliftWord mid).length ≤ 2 := by
        rw [unliftWord_length]
        have h1 : mid.length ≤ (w₂.drop σ.toWord.length).length := by simp [mid]
        have h2 : (w₂.drop σ.toWord.length).length ≤ w₂.length := by simp
        have h3 : w₂.length ≤ 8 := by
          dsimp only [w₂]; rw [List.length_append]
          have := p.1.toWord_length_le; have := p.2.toWord_length_le; omega
        omega
      obtain ⟨Ta, wmid, hsza, hpresa, heva⟩ :=
        pushAlignedMonomial T0 (unliftWord mid) (gammaIncomp p.1 u * gammaIncomp p.2 v)
      have hszb : Ta.size ≤ T0.size + 7 := by omega
      have hleb : T0.size ≤ Ta.size := by omega
      refine ⟨Ta, wmid, hszb, hleb, hpresa, ?_⟩
      rw [heva, liftWord_unliftWord_of_isAligned3 hmid_al]
      dsimp only [val4]; dsimp only [w₂] at hcond
      exact (ite_eq_left_iff.mpr fun h => absurd hcond h).symm
    · exact ⟨T0.push (.const 0), ⟨T0.size, Nat.lt_succ_self T0.size⟩,
        by simp [AlignedTape3.push], Nat.le_succ _, fun x => T0.push_evalGate_castSucc _ x, by
          rw [T0.push_evalGate_const, ncConst_zero_eq]
          dsimp only [val4]; dsimp only [w₂] at hcond
          exact (ite_eq_right_iff.mpr fun h => absurd h hcond).symm⟩) T3 hble3 hbpres3 l4
  obtain ⟨T4, w4, hsz4, hle4, hpres4, hev4⟩ := r4
  -- Sum the 4 quadrant wires: `((w1 + w2) + w3) + w4`
  let w1_4 : Fin T4.size := ⟨w1.val, Nat.lt_of_lt_of_le w1.isLt (le_trans (le_trans hle2 hle3) hle4)⟩
  let w2_4 : Fin T4.size := ⟨w2.val, Nat.lt_of_lt_of_le w2.isLt (le_trans hle3 hle4)⟩
  let w3_4 : Fin T4.size := ⟨w3.val, Nat.lt_of_lt_of_le w3.isLt hle4⟩
  let T5 := T4.push (.add w1_4 w2_4)
  let w12_5 : Fin T5.size := ⟨T4.size, Nat.lt_succ_self T4.size⟩
  let w3_5 : Fin T5.size := ⟨w3_4.val, Nat.lt_succ_of_lt w3_4.isLt⟩
  let T6 := T5.push (.add w12_5 w3_5)
  let w123_6 : Fin T6.size := ⟨T5.size, Nat.lt_succ_self T5.size⟩
  let w4_6 : Fin T6.size := ⟨w4.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt w4.isLt)⟩
  let T7 := T6.push (.add w123_6 w4_6)
  have hsz7 : T7.size ≤ T.size + lemma10PerPairBound m := by
    unfold lemma10PerPairBound
    simp only [T7, T6, T5, AlignedTape3.push]
    have hprod :
        8 * (Fintype.card (Suffix3 m) + Fintype.card (Incomp3 m)) *
          (Fintype.card (Prefix3 m) + Fintype.card (Incomp3 m)) =
        8 * l1.length + 8 * l2.length + 8 * l3.length + 8 * l4.length := by
      rw [hl1, hl2, hl3, hl4]; ring
    omega
  have hle7 : T.size ≤ T7.size := by
    simp only [T7, T6, T5, AlignedTape3.push]; omega
  refine ⟨T7, ⟨T6.size, Nat.lt_succ_self T6.size⟩, hsz7, hle7, ?_, ?_⟩
  · intro x
    have e7 := T6.push_evalGate_castSucc (.add w123_6 w4_6)
      ⟨x.val, by simp [T6, T5, AlignedTape3.push]; omega⟩
    have e6 := T5.push_evalGate_castSucc (.add w12_5 w3_5)
      ⟨x.val, by simp [T5, AlignedTape3.push]; omega⟩
    have e5 := T4.push_evalGate_castSucc (.add w1_4 w2_4)
      ⟨x.val, Nat.lt_of_lt_of_le x.isLt (le_trans hble3 hle4)⟩
    have e4 := hpres4 ⟨x.val, Nat.lt_of_lt_of_le x.isLt hble3⟩
    exact e7.trans (e6.trans (e5.trans (e4.trans (hbpres3 x))))
  · dsimp only [T7]
    rw [T6.push_evalGate_add]
    have ew4 : T6.evalGate w4_6 = (l4.map val4).sum := by
      dsimp only [T6, T5, w4_6]
      have e1 := T5.push_evalGate_castSucc (.add w12_5 w3_5) ⟨w4.val, Nat.lt_succ_of_lt w4.isLt⟩
      have e2 := T4.push_evalGate_castSucc (.add w1_4 w2_4) w4
      exact e1.trans (e2.trans hev4)
    have ew123 : T6.evalGate w123_6 =
        (l1.map val1).sum + (l2.map val2).sum + (l3.map val3).sum := by
      dsimp only [T6, w123_6]
      rw [T5.push_evalGate_add]
      have ew3 : T5.evalGate w3_5 = (l3.map val3).sum := by
        dsimp only [T5, w3_5]
        exact (T4.push_evalGate_castSucc _ w3_4).trans ((hpres4 w3).trans hev3)
      have ew12 : T5.evalGate w12_5 = (l1.map val1).sum + (l2.map val2).sum := by
        dsimp only [T5, w12_5]
        rw [T4.push_evalGate_add]
        have ew1 : T4.evalGate w1_4 = (l1.map val1).sum :=
          (hpres4 ⟨w1.val, Nat.lt_of_lt_of_le w1.isLt (le_trans hle2 hle3)⟩).trans
            ((hpres3 ⟨w1.val, Nat.lt_of_lt_of_le w1.isLt hle2⟩).trans
              ((hpres2 w1).trans hev1))
        have ew2 : T4.evalGate w2_4 = (l2.map val2).sum :=
          (hpres4 ⟨w2.val, Nat.lt_of_lt_of_le w2.isLt hle3⟩).trans
            ((hpres3 w2).trans hev2)
        rw [ew1, ew2]
      rw [ew12, ew3]
    rw [ew123, ew4]
    rw [list_map_sum_toList, list_map_sum_toList, list_map_sum_toList, list_map_sum_toList]
    simp only [Fintype.sum_prod_type]
    rfl

/- Iteratively emits one aligned wire per `(σ, τ)` in a list `ps` on `AlignedTape3`. -/
private noncomputable def pushPairBatch {F : Type*} [Semiring F] {m : Nat}
    (T_base : AlignedTape3 F m) (B : Nat) (val : Prefix3 m × Suffix3 m → NCPoly F (3 * m))
    (emit : ∀ (T0 : AlignedTape3 F m) (hble : T_base.size ≤ T0.size)
        (_hbpres : ∀ x : Fin T_base.size,
          T0.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hble⟩ = T_base.evalGate x)
        (p : Prefix3 m × Suffix3 m),
      Σ' (T' : AlignedTape3 F m) (w : Fin T'.size) (_hsz : T'.size ≤ T0.size + B)
        (hle : T0.size ≤ T'.size),
        (∀ v : Fin T0.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T0.evalGate v) ∧
        T'.evalGate w = val p)
    (T : AlignedTape3 F m) (hbleT : T_base.size ≤ T.size)
    (hbpresT : ∀ x : Fin T_base.size,
      T.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hbleT⟩ = T_base.evalGate x)
    (ps : List (Prefix3 m × Suffix3 m)) :
    Σ' (T' : AlignedTape3 F m) (_hsz : T'.size ≤ T.size + B * ps.length) (hle : T.size ≤ T'.size)
      (wire : ∀ p ∈ ps, Fin T'.size),
      (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
      (∀ p (hp : p ∈ ps), T'.evalGate (wire p hp) = val p) := by
  induction ps with
  | nil =>
      exact ⟨T, by simp, le_rfl, fun _ h => absurd h (List.not_mem_nil),
        fun _ => rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | cons p rest ih =>
      obtain ⟨T1, hsz1, hle1, wire1, hpres1, hev1⟩ := ih
      have hble1 : T_base.size ≤ T1.size := le_trans hbleT hle1
      have hbpres1 : ∀ x : Fin T_base.size,
          T1.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hble1⟩ = T_base.evalGate x := fun x =>
        (hpres1 ⟨x.val, Nat.lt_of_lt_of_le x.isLt hbleT⟩).trans (hbpresT x)
      obtain ⟨T2, wp, hsz2, hle2, hpres2, hevp⟩ := emit T1 hble1 hbpres1 p
      have hsz_out : T2.size ≤ T.size + B * (p :: rest).length := by
        simp only [List.length_cons]
        have hmul : B * (rest.length + 1) = B * rest.length + B := by ring
        omega
      have hle_out : T.size ≤ T2.size := le_trans hle1 hle2
      let wire2 : ∀ q ∈ p :: rest, Fin T2.size := fun q hq =>
        if hqp : q = p then wp
        else
          have hqr : q ∈ rest := (List.mem_cons.mp hq).resolve_left hqp
          ⟨(wire1 q hqr).val, Nat.lt_of_lt_of_le (wire1 q hqr).isLt hle2⟩
      refine ⟨T2, hsz_out, hle_out, wire2, ?_, ?_⟩
      · intro v
        exact (hpres2 ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle1⟩).trans (hpres1 v)
      · intro q hq
        dsimp only [wire2]
        by_cases hqp : q = p
        · subst hqp; simp [hevp]
        · simp only [hqp, ↓reduceDIte]
          have hqr : q ∈ rest := (List.mem_cons.mp hq).resolve_left hqp
          exact (hpres2 (wire1 q hqr)).trans (hev1 q hqr)

/- Compiles the first `k ≤ P.size` gates of a `PinnedCircuit3 F m` into an `AlignedTape3 F m`
computing `gammaBody σ τ (P.evalGate v)` for every `v < k` and every `(σ, τ)`. -/
private noncomputable def compileAlignedPrefix {F : Type*} [Semiring F] {m : Nat}
    (P : PinnedCircuit3 F m) : ∀ (k : Nat) (_hk : k ≤ P.size),
    Σ' (T : AlignedTape3 F m)
      (wire : Fin k → Prefix3 m → Suffix3 m → Fin T.size)
      (_hsz : T.size ≤ k * lemma10PerGateBound m),
      ∀ (v : Fin k) (σ : Prefix3 m) (τ : Suffix3 m),
        T.evalGate (wire v σ τ) = gammaBody σ τ (P.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt _hk⟩)
  | 0, _ =>
      ⟨⟨0, fun k => Fin.elim0 k⟩, fun v => Fin.elim0 v, by simp, fun v => Fin.elim0 v⟩
  | k + 1, hk => by
      have hk_lt : k < P.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      obtain ⟨T0, wire0, hsz0, hev0⟩ := compileAlignedPrefix P k (Nat.le_of_lt hk_lt)
      let allPairs : List (Prefix3 m × Suffix3 m) :=
        (Finset.univ : Finset (Prefix3 m × Suffix3 m)).toList
      have hall_mem : ∀ p : Prefix3 m × Suffix3 m, p ∈ allPairs := fun p =>
        Finset.mem_toList.mpr (Finset.mem_univ p)
      have hall_len : allPairs.length = Fintype.card (Prefix3 m) * Fintype.card (Suffix3 m) := by
        simp [allPairs, Finset.length_toList, Fintype.card_prod]
      cases hgate : P.gate ⟨k, hk_lt⟩ with
      | const c =>
          let T1 := T0.push (.const 0)
          have hsz1 : T1.size ≤ (k + 1) * lemma10PerGateBound m := by
            have h1 : 1 ≤ lemma10PerGateBound m := by unfold lemma10PerGateBound; omega
            simp only [T1, AlignedTape3.push, Nat.add_mul, Nat.one_mul]; omega
          let wire1 : Fin (k + 1) → Prefix3 m → Suffix3 m → Fin T1.size := fun v σ τ =>
            if hv : v.val < k then
              ⟨(wire0 ⟨v.val, hv⟩ σ τ).val, Nat.lt_succ_of_lt (wire0 ⟨v.val, hv⟩ σ τ).isLt⟩
            else ⟨T0.size, Nat.lt_succ_self T0.size⟩
          refine ⟨T1, wire1, hsz1, fun v σ τ => ?_⟩
          dsimp only [wire1]
          by_cases hv : v.val < k
          · simp only [hv, ↓reduceDIte]
            exact (T0.push_evalGate_castSucc _ _).trans (hev0 ⟨v.val, hv⟩ σ τ)
          · have hvk : v.val = k := by omega
            simp only [hv, ↓reduceDIte]
            dsimp only [T1]; rw [T0.push_evalGate_const]
            have hpeq : P.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ = ncConst c := by
              have hfeq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin P.size) = ⟨k, hk_lt⟩ :=
                Fin.ext hvk
              rw [hfeq]; unfold PinnedTape3.evalGate
              rw [PinnedTape3.evalGateAux]; simp [hgate]
            rw [hpeq, gammaBody_ncConst]; simp
      | zero t =>
          let T1 := T0.push (.const 0)
          have hsz1 : T1.size ≤ (k + 1) * lemma10PerGateBound m := by
            have h1 : 1 ≤ lemma10PerGateBound m := by unfold lemma10PerGateBound; omega
            simp only [T1, AlignedTape3.push, Nat.add_mul, Nat.one_mul]; omega
          let wire1 : Fin (k + 1) → Prefix3 m → Suffix3 m → Fin T1.size := fun v σ τ =>
            if hv : v.val < k then
              ⟨(wire0 ⟨v.val, hv⟩ σ τ).val, Nat.lt_succ_of_lt (wire0 ⟨v.val, hv⟩ σ τ).isLt⟩
            else ⟨T0.size, Nat.lt_succ_self T0.size⟩
          refine ⟨T1, wire1, hsz1, fun v σ τ => ?_⟩
          dsimp only [wire1]
          by_cases hv : v.val < k
          · simp only [hv, ↓reduceDIte]
            exact (T0.push_evalGate_castSucc _ _).trans (hev0 ⟨v.val, hv⟩ σ τ)
          · have hvk : v.val = k := by omega
            simp only [hv, ↓reduceDIte]
            dsimp only [T1]; rw [T0.push_evalGate_const]
            have hpeq : P.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ = 0 := by
              have hfeq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin P.size) = ⟨k, hk_lt⟩ :=
                Fin.ext hvk
              rw [hfeq]; unfold PinnedTape3.evalGate
              rw [PinnedTape3.evalGateAux]; simp [hgate]
            rw [hpeq, gammaBody_zero]; simp
      | var a j =>
          let T1 := T0.push (.const 0)
          have hsz1 : T1.size ≤ (k + 1) * lemma10PerGateBound m := by
            have h1 : 1 ≤ lemma10PerGateBound m := by unfold lemma10PerGateBound; omega
            simp only [T1, AlignedTape3.push, Nat.add_mul, Nat.one_mul]; omega
          let wire1 : Fin (k + 1) → Prefix3 m → Suffix3 m → Fin T1.size := fun v σ τ =>
            if hv : v.val < k then
              ⟨(wire0 ⟨v.val, hv⟩ σ τ).val, Nat.lt_succ_of_lt (wire0 ⟨v.val, hv⟩ σ τ).isLt⟩
            else ⟨T0.size, Nat.lt_succ_self T0.size⟩
          refine ⟨T1, wire1, hsz1, fun v σ τ => ?_⟩
          dsimp only [wire1]
          by_cases hv : v.val < k
          · simp only [hv, ↓reduceDIte]
            exact (T0.push_evalGate_castSucc _ _).trans (hev0 ⟨v.val, hv⟩ σ τ)
          · have hvk : v.val = k := by omega
            simp only [hv, ↓reduceDIte]
            dsimp only [T1]; rw [T0.push_evalGate_const]
            have hpeq : P.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ = ncVar F (yIdx m a j) := by
              have hfeq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin P.size) = ⟨k, hk_lt⟩ :=
                Fin.ext hvk
              rw [hfeq]; unfold PinnedTape3.evalGate
              rw [PinnedTape3.evalGateAux]; simp [hgate]
            rw [hpeq, gammaBody_ncVar]; simp
      | add t a b =>
          let val : Prefix3 m × Suffix3 m → NCPoly F (3 * m) := fun p =>
            gammaBody p.1 p.2 (P.evalGate ⟨k, hk_lt⟩)
          have hadd_eq : P.evalGate ⟨k, hk_lt⟩ =
              P.evalGate ⟨a.val, Nat.lt_trans a.isLt hk_lt⟩ +
                P.evalGate ⟨b.val, Nat.lt_trans b.isLt hk_lt⟩ := by
            unfold PinnedTape3.evalGate; rw [PinnedTape3.evalGateAux]; simp [hgate]
          let batch := pushPairBatch T0 1 val (fun Ta hblea hbpresa p => by
            let wa : Fin Ta.size :=
              ⟨(wire0 a p.1 p.2).val, Nat.lt_of_lt_of_le (wire0 a p.1 p.2).isLt hblea⟩
            let wb : Fin Ta.size :=
              ⟨(wire0 b p.1 p.2).val, Nat.lt_of_lt_of_le (wire0 b p.1 p.2).isLt hblea⟩
            refine ⟨Ta.push (.add wa wb), ⟨Ta.size, Nat.lt_succ_self Ta.size⟩,
              le_rfl, Nat.le_succ Ta.size, fun x => Ta.push_evalGate_castSucc _ x, ?_⟩
            rw [Ta.push_evalGate_add]
            have ha := (hbpresa (wire0 a p.1 p.2)).trans (hev0 a p.1 p.2)
            have hb := (hbpresa (wire0 b p.1 p.2)).trans (hev0 b p.1 p.2)
            rw [show Ta.evalGate wa = _ from ha, show Ta.evalGate wb = _ from hb]
            simp [val, hadd_eq]) T0 le_rfl (fun _ => rfl) allPairs
          obtain ⟨T1, hsz1, hle1, wbatch, hpres1, hevb1⟩ := batch
          have hsz_out : T1.size ≤ (k + 1) * lemma10PerGateBound m := by
            rw [hall_len, Nat.one_mul] at hsz1
            have h1 : Fintype.card (Prefix3 m) * Fintype.card (Suffix3 m) ≤
                lemma10PerGateBound m := by
              unfold lemma10PerGateBound lemma10PerPairBound
              have : 1 ≤ 8 * (Fintype.card (Suffix3 m) + Fintype.card (Incomp3 m)) *
                  (Fintype.card (Prefix3 m) + Fintype.card (Incomp3 m)) + 16 := by omega
              nlinarith
            rw [Nat.add_mul, Nat.one_mul]; omega
          let wire1 : Fin (k + 1) → Prefix3 m → Suffix3 m → Fin T1.size := fun v σ τ =>
            if hv : v.val < k then
              ⟨(wire0 ⟨v.val, hv⟩ σ τ).val, Nat.lt_of_lt_of_le (wire0 ⟨v.val, hv⟩ σ τ).isLt hle1⟩
            else wbatch (σ, τ) (hall_mem (σ, τ))
          refine ⟨T1, wire1, hsz_out, fun v σ τ => ?_⟩
          dsimp only [wire1]
          by_cases hv : v.val < k
          · simp only [hv, ↓reduceDIte]
            exact (hpres1 (wire0 ⟨v.val, hv⟩ σ τ)).trans (hev0 ⟨v.val, hv⟩ σ τ)
          · have hvk : v.val = k := by omega
            simp only [hv, ↓reduceDIte]
            have hfeq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin P.size) = ⟨k, hk_lt⟩ :=
              Fin.ext hvk
            rw [hfeq]; exact hevb1 (σ, τ) (hall_mem (σ, τ))
      | mul t a b =>
          let u := P.evalGate ⟨a.val, Nat.lt_trans a.isLt hk_lt⟩
          let v := P.evalGate ⟨b.val, Nat.lt_trans b.isLt hk_lt⟩
          have hmul_eq : P.evalGate ⟨k, hk_lt⟩ = u * v := by
            unfold PinnedTape3.evalGate; rw [PinnedTape3.evalGateAux]; simp [hgate]; rfl
          have hu_cyc : IsCyclic3Poly u :=
            IsPinned3Poly.isCyclic3
              (P.toPinnedTape3.evalGate_isPinned3 ⟨a.val, Nat.lt_trans a.isLt hk_lt⟩)
          have hv_cyc : IsCyclic3Poly v :=
            IsPinned3Poly.isCyclic3
              (P.toPinnedTape3.evalGate_isPinned3 ⟨b.val, Nat.lt_trans b.isLt hk_lt⟩)
          let val : Prefix3 m × Suffix3 m → NCPoly F (3 * m) := fun p =>
            gammaBody p.1 p.2 (P.evalGate ⟨k, hk_lt⟩)
          let batch := pushPairBatch T0 (lemma10PerPairBound m) val (fun Ta hblea hbpresa p => by
            let wu : Prefix3 m → Suffix3 m → Fin Ta.size := fun σ' τ' =>
              ⟨(wire0 a σ' τ').val, Nat.lt_of_lt_of_le (wire0 a σ' τ').isLt hblea⟩
            let wv : Prefix3 m → Suffix3 m → Fin Ta.size := fun σ' τ' =>
              ⟨(wire0 b σ' τ').val, Nat.lt_of_lt_of_le (wire0 b σ' τ').isLt hblea⟩
            have hwu : ∀ σ' τ', Ta.evalGate (wu σ' τ') = gammaBody σ' τ' u := fun σ' τ' =>
              (hbpresa (wire0 a σ' τ')).trans (hev0 a σ' τ')
            have hwv : ∀ σ' τ', Ta.evalGate (wv σ' τ') = gammaBody σ' τ' v := fun σ' τ' =>
              (hbpresa (wire0 b σ' τ')).trans (hev0 b σ' τ')
            obtain ⟨Tb, wb, hszb, hleb, hpresb, hevb⟩ :=
              pushGammaBodyMulPair Ta u v wu wv hwu hwv p.1 p.2
            refine ⟨Tb, wb, hszb, hleb, hpresb, ?_⟩
            rw [hevb, ← gammaBody_mul hu_cyc hv_cyc p.1 p.2, ← hmul_eq])
            T0 le_rfl (fun _ => rfl) allPairs
          obtain ⟨T1, hsz1, hle1, wbatch, hpres1, hevb1⟩ := batch
          have hsz_out : T1.size ≤ (k + 1) * lemma10PerGateBound m := by
            rw [hall_len] at hsz1
            have h1 : lemma10PerPairBound m *
                (Fintype.card (Prefix3 m) * Fintype.card (Suffix3 m)) ≤
                lemma10PerGateBound m := by
              unfold lemma10PerGateBound; nlinarith
            rw [Nat.add_mul, Nat.one_mul]; omega
          let wire1 : Fin (k + 1) → Prefix3 m → Suffix3 m → Fin T1.size := fun v σ τ =>
            if hv : v.val < k then
              ⟨(wire0 ⟨v.val, hv⟩ σ τ).val, Nat.lt_of_lt_of_le (wire0 ⟨v.val, hv⟩ σ τ).isLt hle1⟩
            else wbatch (σ, τ) (hall_mem (σ, τ))
          refine ⟨T1, wire1, hsz_out, fun v σ τ => ?_⟩
          dsimp only [wire1]
          by_cases hv : v.val < k
          · simp only [hv, ↓reduceDIte]
            exact (hpres1 (wire0 ⟨v.val, hv⟩ σ τ)).trans (hev0 ⟨v.val, hv⟩ σ τ)
          · have hvk : v.val = k := by omega
            simp only [hv, ↓reduceDIte]
            have hfeq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin P.size) = ⟨k, hk_lt⟩ :=
              Fin.ext hvk
            rw [hfeq]; exact hevb1 (σ, τ) (hall_mem (σ, τ))

/-- Constructive `Lemma 10` compiler producing an `AlignedCircuit3 F m` from any `PinnedCircuit3 F m`
over ANY `[Semiring F]` (manifestly monotone over `F = Nat`). -/
noncomputable def cilm18_lemma10_simple_monotone_alignment_build {F : Type*} [Semiring F] {m : Nat}
    (P : PinnedCircuit3 F m) : AlignedCircuit3 F m :=
  let res := compileAlignedPrefix P P.size le_rfl
  let T0 := res.1
  let wire := res.2.1
  let T1 := T0.push (.const (gammaIncomp .nil P.evalOut))
  let wConst : Fin T1.size := ⟨T0.size, Nat.lt_succ_self T0.size⟩
  let wBodyE : Fin T1.size :=
    ⟨(wire P.outEmpty .nil .nil).val, Nat.lt_succ_of_lt (wire P.outEmpty .nil .nil).isLt⟩
  let T2 := T1.push (.add wConst wBodyE)
  let wCE : Fin T2.size := ⟨T1.size, Nat.lt_succ_self T1.size⟩
  let wBodyS : Fin T2.size :=
    ⟨(wire P.outSpan .nil .nil).val,
      Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (wire P.outSpan .nil .nil).isLt)⟩
  let T3 := T2.push (.add wCE wBodyS)
  { toAlignedTape3 := T3
    out := ⟨T2.size, Nat.lt_succ_self T2.size⟩ }

/-- **Repaired 4-Case Monotone `Lemma 10` (`cilm18_lemma10_simple_monotone_alignment`):**
Over EVERY commutative semiring `F` (including `F = Nat` for monotone arithmetic circuits and
every field of characteristic `0, 2, 3, 5, p`), any `PinnedCircuit3 F m` of size `s` computing a
3-aligned polynomial `P.evalOut` compiles into a 3-aligned `AlignedCircuit3 F m` of polynomial
size `≤ 16000 * (m + 1) ^ 12 * s + 3` such that `A.evalOut = P.evalOut` and
`A.toDecodedCircuit.evalOut = decodePoly3 m P.evalOut`. -/
theorem cilm18_lemma10_simple_monotone_alignment {F : Type*} [CommSemiring F] {m : Nat}
    (P : PinnedCircuit3 F m) (hf : IsAligned3Poly P.evalOut) :
    let A := cilm18_lemma10_simple_monotone_alignment_build P
    A.size ≤ 16000 * (m + 1) ^ 12 * P.size + 3 ∧
    A.evalOut = P.evalOut ∧
    A.toDecodedCircuit.evalOut = decodePoly3 m P.evalOut := by
  dsimp only [cilm18_lemma10_simple_monotone_alignment_build]
  set res := compileAlignedPrefix P P.size le_rfl
  set T0 := res.1
  set wire := res.2.1
  have hsz0 : T0.size ≤ P.size * lemma10PerGateBound m := res.2.2.1
  have hev0 := res.2.2.2
  have hsz_bound : T0.size + 3 ≤ 16000 * (m + 1) ^ 12 * P.size + 3 := by
    have hmul := Nat.mul_le_mul_left P.size (lemma10PerGateBound_le m)
    have : P.size * (16000 * (m + 1) ^ 12) = 16000 * (m + 1) ^ 12 * P.size := by ring
    omega
  set T1 := T0.push (.const (gammaIncomp .nil P.evalOut))
  set wBodyE : Fin T1.size :=
    ⟨(wire P.outEmpty .nil .nil).val, Nat.lt_succ_of_lt (wire P.outEmpty .nil .nil).isLt⟩
  set T2 := T1.push (.add ⟨T0.size, Nat.lt_succ_self T0.size⟩ wBodyE)
  set wBodyS : Fin T2.size :=
    ⟨(wire P.outSpan .nil .nil).val,
      Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (wire P.outSpan .nil .nil).isLt)⟩
  set T3 := T2.push (.add ⟨T1.size, Nat.lt_succ_self T1.size⟩ wBodyS)
  have hev_out : T3.evalGate ⟨T2.size, Nat.lt_succ_self T2.size⟩ = P.evalOut := by
    dsimp only [T3]
    rw [T2.push_evalGate_add]
    have e1 : T2.evalGate ⟨T1.size, Nat.lt_succ_self T1.size⟩ =
        T1.evalGate ⟨T0.size, Nat.lt_succ_self T0.size⟩ + T1.evalGate wBodyE := by
      dsimp only [T2]; exact T1.push_evalGate_add _ _
    have e2 : T2.evalGate wBodyS =
        T1.evalGate ⟨(wire P.outSpan .nil .nil).val,
          Nat.lt_succ_of_lt (wire P.outSpan .nil .nil).isLt⟩ := by
      dsimp only [T2, wBodyS]
      exact T1.push_evalGate_castSucc _
        ⟨(wire P.outSpan .nil .nil).val, Nat.lt_succ_of_lt (wire P.outSpan .nil .nil).isLt⟩
    have e3 : T1.evalGate ⟨(wire P.outSpan .nil .nil).val,
          Nat.lt_succ_of_lt (wire P.outSpan .nil .nil).isLt⟩ =
        T0.evalGate (wire P.outSpan .nil .nil) := by
      dsimp only [T1]; exact T0.push_evalGate_castSucc _ (wire P.outSpan .nil .nil)
    have e4 : T1.evalGate ⟨T0.size, Nat.lt_succ_self T0.size⟩ =
        ncConst (gammaIncomp .nil P.evalOut) := by
      dsimp only [T1]; exact T0.push_evalGate_const _
    have e5 : T1.evalGate wBodyE = T0.evalGate (wire P.outEmpty .nil .nil) := by
      dsimp only [T1, wBodyE]; exact T0.push_evalGate_castSucc _ (wire P.outEmpty .nil .nil)
    rw [e1, e2, e3, e4, e5, hev0 P.outEmpty .nil .nil, hev0 P.outSpan .nil .nil]
    rw [add_assoc, ← gammaBody_add]
    change ncConst (gammaIncomp .nil P.evalOut) + gammaBody .nil .nil P.evalOut = P.evalOut
    exact isAligned3Poly_eq_gamma_add hf
  refine ⟨hsz_bound, hev_out, ?_⟩
  rw [AlignedCircuit3.toDecodedCircuit_evalOut]
  exact congrArg (decodePoly3 m) hev_out

end PNP.CILM18SimpleMonotoneAlignmentCore
