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
import Mathlib.Tactic.FinCases
import PNP.Nisan91NonCommABPCore
import PNP.HWYNCStructureAndTensorDecompCore

/-!
# CILM '18 Non-Commutative Variable Lifting, Layer Pinning, and Division Core

This module builds the algebraic and structural circuit foundations for Marco L. Carmosino,
Russell Impagliazzo, Shachar Lovett, and Ivan Mihajlin, *Hardness Amplification for
Non-Commutative Arithmetic Circuits*, *33rd Computational Complexity Conference (CCC 2018)*,
LIPIcs Vol. 102, pp. 12:1–12:16 (`doi:10.4230/LIPIcs.CCC.2018.12`; ECCC `TR18-095`,
`https://eccc.weizmann.ac.il/report/2018/095/`).

All constructions work over arbitrary semirings, commutative semirings, and fields of every
characteristic (`char(F) = 0, 2, 3, 5, p`), with zero characteristic-zero assumptions.

## Main Components

1. **Base-`m` Variable Lifting `L_3(f)` and Exact Decoding (`Section 1`):**
   - Encodes layered variables `y_{a, j}` (`a : Fin 3`, `j : Fin m`) as `Fin (3 * m)` via
     `finProdFinEquiv`, and base-`m` triples `(d₀, d₁, d₂) : Fin m × Fin m × Fin m` as
     `Fin (m ^ 3)` via `xTripleEquiv m`.
   - Defines the algebra homomorphism `liftPoly3 m : NCPoly F (m ^ 3) →ₐ[F] NCPoly F (3 * m)`
     mapping each variable `x_i` to `y_{0, d₀} * y_{1, d₁} * y_{2, d₂}` and its exact left-inverse
     projection `decodePoly3 m : NCPoly F (3 * m) → NCPoly F (m ^ 3)`, proving degree tripling
     and exact multiplicativity of `decodePoly3 m` on 3-aligned polynomials.
2. **3-Pinned Words, 3-Aligned Words, and 10-Type Partition (`Section 2`):**
   - Formalizes cyclic `Z/3`-ordered words (`isCyclic3`), nonempty `(a, b)`-pinned words
     (`isPinned3Word`), 3-aligned words (`isAligned3Word`, characterized exactly as the image of
     `liftWord`), and the 10-class partition `PinType` (empty word `.empty` plus the 9 nonempty
     endpoint pairs `.span a b`) with exact multiplication compatibility `PinMulCompat`.
3. **Non-Commutative Left/Right Division and Layer-Pinning Operators (`Section 3`):**
   - Defines `divLeft v f` and `divRight f v` via `Finsupp.comapDomain` over any `[Semiring F]`,
     proves exact partition-of-unity identities over layers, and defines the left/right
     layer-pinning operators `lambdaOp` and `rhoOp` together with their middle cancellation
     identity `sum_rhoOp_mul_lambdaOp_eq` (used in `Lemma 12`).
4. **Repaired 10-Wire `Lemma 9` and Counterexample `[CILM18-E1]` (`Section 4`):**
   - Defines `deltaPin t f`, proves the exact 10-wire product recurrence (`deltaPin_mul_empty`,
     `deltaPin_mul_span`), refutes the paper's 9-wire formula omitting scalar cross-terms
     (`cilm18_E1_lemma9_nine_wire_counterexample`), and compiles any general `NCCircuit F (3 * m)`
     of size `s` into a typed 10-wire `PinnedCircuit3 F m` of size at most `82 * s`
     (`cilm18_lemma9_general_to_pinned`).

Repaired 4-case monotone `Lemma 10` (`gammaBody`, `AlignedCircuit3`, and counterexample
`[CILM18-E5]`) is formalized in the companion module `PNP.CILM18SimpleMonotoneAlignmentCore`.
-/

set_option autoImplicit false

namespace PNP.CILM18NonCommPinningAndDivCore

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.HWYNCStructureAndTensorDecompCore

/-! ## Section 1: Layered Variable Indexing, Base-`m` Lifting `L_3(f)`, and Exact Decoding -/

/-- Cyclic successor on layer indices `Fin 3`: `0 ↦ 1 ↦ 2 ↦ 0`. -/
def nextLayer : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩

/-- Cyclic predecessor on layer indices `Fin 3`: `0 ↦ 2 ↦ 1 ↦ 0`. -/
def prevLayer : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

/-- `prevLayer (nextLayer a) = a`. -/
@[simp] theorem prevLayer_nextLayer (a : Fin 3) : prevLayer (nextLayer a) = a := by
  fin_cases a <;> rfl

/-- `nextLayer (prevLayer a) = a`. -/
@[simp] theorem nextLayer_prevLayer (a : Fin 3) : nextLayer (prevLayer a) = a := by
  fin_cases a <;> rfl

/-- `nextLayer` is injective. -/
theorem nextLayer_injective : Function.Injective nextLayer :=
  Function.LeftInverse.injective prevLayer_nextLayer

/-- Layered variable index `y_{a, j}` embedded into `Fin (3 * m)`. -/
def yIdx (m : Nat) (a : Fin 3) (j : Fin m) : Fin (3 * m) :=
  finProdFinEquiv (a, j)

/-- Layer index `a : Fin 3` of a layered variable `v : Fin (3 * m)`. -/
def yLayer {m : Nat} (v : Fin (3 * m)) : Fin 3 :=
  (finProdFinEquiv.symm v).1

/-- Digit index `j : Fin m` of a layered variable `v : Fin (3 * m)`. -/
def yDigit {m : Nat} (v : Fin (3 * m)) : Fin m :=
  (finProdFinEquiv.symm v).2

/-- Extracting the layer of `yIdx m a j` returns `a`. -/
@[simp] theorem yLayer_yIdx (m : Nat) (a : Fin 3) (j : Fin m) :
    yLayer (yIdx m a j) = a := by
  simp [yLayer, yIdx]

/-- Extracting the digit of `yIdx m a j` returns `j`. -/
@[simp] theorem yDigit_yIdx (m : Nat) (a : Fin 3) (j : Fin m) :
    yDigit (yIdx m a j) = j := by
  simp [yDigit, yIdx]

/-- Reassembling a layered variable from its layer and digit recovers it verbatim. -/
@[simp] theorem yIdx_yLayer_yDigit {m : Nat} (v : Fin (3 * m)) :
    yIdx m (yLayer v) (yDigit v) = v := by
  exact finProdFinEquiv.apply_symm_apply v

/-- `yIdx m` is injective in `(a, j)`. -/
theorem yIdx_injective {m : Nat} {a₁ a₂ : Fin 3} {j₁ j₂ : Fin m}
    (h : yIdx m a₁ j₁ = yIdx m a₂ j₂) : a₁ = a₂ ∧ j₁ = j₂ := by
  have hpair := finProdFinEquiv.injective h
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

/-- Equivalence between base-`m` digit triples `Fin m × Fin m × Fin m` and `Fin (m ^ 3)`. -/
def xTripleEquiv (m : Nat) : Fin m × Fin m × Fin m ≃ Fin (m ^ 3) :=
  ((Equiv.refl (Fin m)).prodCongr finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

/-- Base-`m` digit triple `(d₀, d₁, d₂)` of a variable `x : Fin (m ^ 3)`. -/
def xToDigits {m : Nat} (x : Fin (m ^ 3)) : Fin m × Fin m × Fin m :=
  (xTripleEquiv m).symm x

/-- Variable `x : Fin (m ^ 3)` encoded by a base-`m` digit triple `(d₀, d₁, d₂)`. -/
def digitsToX {m : Nat} (d : Fin m × Fin m × Fin m) : Fin (m ^ 3) :=
  xTripleEquiv m d

/-- `xToDigits (digitsToX d) = d`. -/
@[simp] theorem xToDigits_digitsToX {m : Nat} (d : Fin m × Fin m × Fin m) :
    xToDigits (digitsToX d) = d :=
  (xTripleEquiv m).symm_apply_apply d

/-- `digitsToX (xToDigits x) = x`. -/
@[simp] theorem digitsToX_xToDigits {m : Nat} (x : Fin (m ^ 3)) :
    digitsToX (xToDigits x) = x :=
  (xTripleEquiv m).apply_symm_apply x

/-- The length-3 layered word `[y_{0, d₀}, y_{1, d₁}, y_{2, d₂}]` lifting variable `x : Fin (m ^ 3)`. -/
def liftVarWord {m : Nat} (x : Fin (m ^ 3)) : List (Fin (3 * m)) :=
  let d := xToDigits x
  [yIdx m 0 d.1, yIdx m 1 d.2.1, yIdx m 2 d.2.2]

/-- Length of `liftVarWord x` is always `3`. -/
@[simp] theorem liftVarWord_length {m : Nat} (x : Fin (m ^ 3)) :
    (liftVarWord x).length = 3 := rfl

/-- `liftVarWord` is injective on `Fin (m ^ 3)`. -/
theorem liftVarWord_injective {m : Nat} : Function.Injective (@liftVarWord m) := by
  intro x₁ x₂ h
  simp only [liftVarWord, List.cons.injEq, and_true] at h
  have h0 := (yIdx_injective h.1).2
  have h1 := (yIdx_injective h.2.1).2
  have h2 := (yIdx_injective h.2.2).2
  have hd : xToDigits x₁ = xToDigits x₂ := Prod.ext h0 (Prod.ext h1 h2)
  simpa using congrArg digitsToX hd

/-- Lifting a word over `Fin (m ^ 3)` to its 3-aligned word over `Fin (3 * m)`. -/
def liftWord {m : Nat} (w : List (Fin (m ^ 3))) : List (Fin (3 * m)) :=
  w.flatMap liftVarWord

/-- `liftWord [] = []`. -/
@[simp] theorem liftWord_nil {m : Nat} : liftWord ([] : List (Fin (m ^ 3))) = [] := rfl

/-- `liftWord (x :: w) = liftVarWord x ++ liftWord w`. -/
@[simp] theorem liftWord_cons {m : Nat} (x : Fin (m ^ 3)) (w : List (Fin (m ^ 3))) :
    liftWord (x :: w) = liftVarWord x ++ liftWord w := rfl

/-- `liftWord` distributes over word concatenation. -/
theorem liftWord_append {m : Nat} (u v : List (Fin (m ^ 3))) :
    liftWord (u ++ v) = liftWord u ++ liftWord v :=
  List.flatMap_append

/-- `liftWord` triples word length. -/
theorem liftWord_length {m : Nat} (w : List (Fin (m ^ 3))) :
    (liftWord w).length = 3 * w.length := by
  induction w with
  | nil => simp
  | cons x t ih =>
      simp only [liftWord_cons, List.length_append, liftVarWord_length, ih, List.length_cons]
      omega

/-- `liftWord` is injective on words over `Fin (m ^ 3)`. -/
theorem liftWord_injective {m : Nat} : Function.Injective (@liftWord m) := by
  intro u
  induction u with
  | nil =>
      intro v hv
      cases v with
      | nil => rfl
      | cons y ys => simp [liftWord_cons, liftVarWord] at hv
  | cons x xs ih =>
      intro v hv
      cases v with
      | nil => simp [liftWord_cons, liftVarWord] at hv
      | cons y ys =>
          simp only [liftWord_cons, liftVarWord, List.cons_append, List.nil_append,
            List.cons.injEq] at hv
          rcases hv with ⟨h0, h1, h2, htail⟩
          have hxy : x = y := liftVarWord_injective (by
            simp only [liftVarWord, List.cons.injEq, and_true]
            exact ⟨h0, h1, h2⟩)
          exact congrArg₂ List.cons hxy (ih htail)

/-- Lifting map on `FreeMonoid (Fin (m ^ 3)) → FreeMonoid (Fin (3 * m))`. -/
def liftFreeMonoid {m : Nat} (u : FreeMonoid (Fin (m ^ 3))) : FreeMonoid (Fin (3 * m)) :=
  FreeMonoid.ofList (liftWord (FreeMonoid.toList u))

/-- `liftFreeMonoid` is injective. -/
theorem liftFreeMonoid_injective {m : Nat} : Function.Injective (@liftFreeMonoid m) := by
  intro u v h
  have hl : liftWord (FreeMonoid.toList u) = liftWord (FreeMonoid.toList v) :=
    FreeMonoid.ofList.injective h
  exact FreeMonoid.toList.injective (liftWord_injective hl)

/-- Base-`m` variable lifting `L_3 : F⟨X⟩ →ₐ[F] F⟨Y⟩` (`Definition 3`, `r = 3`), mapping each
variable `x_i` to `y_{0, d₀} * y_{1, d₁} * y_{2, d₂}` over any commutative semiring `F`. -/
noncomputable def liftPoly3 {F : Type*} [CommSemiring F] (m : Nat) :
    NCPoly F (m ^ 3) →ₐ[F] NCPoly F (3 * m) :=
  MonoidAlgebra.lift F (NCPoly F (3 * m)) (FreeMonoid (Fin (m ^ 3)))
    (FreeMonoid.lift fun x =>
      let d := xToDigits x
      ncVar F (yIdx m 0 d.1) * ncVar F (yIdx m 1 d.2.1) * ncVar F (yIdx m 2 d.2.2))

/-- `liftPoly3` fixes scalar constants `ncConst c`. -/
@[simp] theorem liftPoly3_ncConst {F : Type*} [CommSemiring F] (m : Nat) (c : F) :
    liftPoly3 m (ncConst c : NCPoly F (m ^ 3)) = ncConst c := by
  unfold liftPoly3 ncConst ncMonomial
  rw [MonoidAlgebra.lift_single]
  have h1 : FreeMonoid.ofList ([] : List (Fin (m ^ 3))) = 1 := rfl
  rw [h1, map_one]
  change c • (1 : NCPoly F (3 * m)) = MonoidAlgebra.single (1 : FreeMonoid (Fin (3 * m))) c
  rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- `liftPoly3` maps a single variable `x` to `ncMonomial (liftVarWord x) 1`. -/
@[simp] theorem liftPoly3_ncVar {F : Type*} [CommSemiring F] (m : Nat) (x : Fin (m ^ 3)) :
    liftPoly3 m (ncVar F x) = ncMonomial (liftVarWord x) 1 := by
  unfold liftPoly3 ncVar ncMonomial
  rw [MonoidAlgebra.lift_single, one_smul]
  change FreeMonoid.lift
    (fun z =>
      let d := xToDigits z
      ncVar F (yIdx m 0 d.1) * ncVar F (yIdx m 1 d.2.1) * ncVar F (yIdx m 2 d.2.2))
    (FreeMonoid.of x) = _
  rw [FreeMonoid.lift_eval_of]
  simp only [ncVar, ncMonomial_mul_ncMonomial, one_mul, liftVarWord, List.cons_append,
    List.nil_append]
  rfl

/-- `liftPoly3` maps any single monomial `c · w` to `c · liftWord w`. -/
theorem liftPoly3_ncMonomial {F : Type*} [CommSemiring F] (m : Nat)
    (w : List (Fin (m ^ 3))) (c : F) :
    liftPoly3 m (ncMonomial w c) = ncMonomial (liftWord w) c := by
  induction w generalizing c with
  | nil =>
      simpa [ncConst, liftWord_nil] using liftPoly3_ncConst (F := F) m c
  | cons x t ih =>
      have hmul : ncMonomial (x :: t) c = ncVar F x * ncMonomial t c := by
        rw [ncVar, ncMonomial_mul_ncMonomial, one_mul]; rfl
      rw [hmul, map_mul, liftPoly3_ncVar, ih, ncMonomial_mul_ncMonomial, one_mul, liftWord_cons]

/-- Word coefficient of `liftPoly3 m f` on any lifted word `liftWord w` equals `ncCoeff w f`. -/
@[simp] theorem ncCoeff_liftPoly3_liftWord {F : Type*} [CommSemiring F] (m : Nat)
    (f : NCPoly F (m ^ 3)) (w : List (Fin (m ^ 3))) :
    ncCoeff (liftWord w) (liftPoly3 m f) = ncCoeff w f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih1 ih2 => simp [map_add, ih1, ih2]
  | single u a =>
      change ncCoeff (liftWord w) (liftPoly3 m (ncMonomial (FreeMonoid.toList u) a)) =
        ncCoeff w (ncMonomial (FreeMonoid.toList u) a)
      rw [liftPoly3_ncMonomial, ncCoeff_ncMonomial, ncCoeff_ncMonomial]
      by_cases h : FreeMonoid.toList u = w
      · subst h; simp
      · have h' : liftWord (FreeMonoid.toList u) ≠ liftWord w := fun he => h (liftWord_injective he)
        simp [h, h']

/-- Word coefficient of `liftPoly3 m f` vanishes on every word outside the range of `liftWord`. -/
theorem ncCoeff_liftPoly3_eq_zero_of_not_mem {F : Type*} [CommSemiring F] (m : Nat)
    (f : NCPoly F (m ^ 3)) {u : List (Fin (3 * m))} (hu : ∀ w, u ≠ liftWord w) :
    ncCoeff u (liftPoly3 m f) = 0 := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih1 ih2 => simp [map_add, ih1, ih2]
  | single v a =>
      change ncCoeff u (liftPoly3 m (ncMonomial (FreeMonoid.toList v) a)) = 0
      rw [liftPoly3_ncMonomial, ncCoeff_ncMonomial]
      have hne : liftWord (FreeMonoid.toList v) ≠ u := fun he => hu _ he.symm
      simp [hne]

/-- Exact decoding operator `decodePoly3 m : NCPoly F (3 * m) → NCPoly F (m ^ 3)`, extracting
the coefficient on `liftWord w` for every word `w : List (Fin (m ^ 3))`. -/
noncomputable def decodePoly3 {F : Type*} [Semiring F] (m : Nat)
    (f : NCPoly F (3 * m)) : NCPoly F (m ^ 3) :=
  MonoidAlgebra.ofCoeff (f.coeff.comapDomain liftFreeMonoid liftFreeMonoid_injective.injOn)

/-- Word coefficient of `decodePoly3 m f` on `w` equals `ncCoeff (liftWord w) f`. -/
@[simp] theorem ncCoeff_decodePoly3 {F : Type*} [Semiring F] (m : Nat)
    (f : NCPoly F (3 * m)) (w : List (Fin (m ^ 3))) :
    ncCoeff w (decodePoly3 m f) = ncCoeff (liftWord w) f := by
  change (f.coeff.comapDomain liftFreeMonoid liftFreeMonoid_injective.injOn) (FreeMonoid.ofList w) =
    f.coeff (FreeMonoid.ofList (liftWord w))
  rw [Finsupp.comapDomain_apply]
  rfl

/-- `decodePoly3 m 0 = 0`. -/
@[simp] theorem decodePoly3_zero {F : Type*} [Semiring F] (m : Nat) :
    decodePoly3 m (0 : NCPoly F (3 * m)) = 0 := by
  apply ncCoeff_ext; intro w; simp

/-- `decodePoly3 m` preserves addition. -/
@[simp] theorem decodePoly3_add {F : Type*} [Semiring F] (m : Nat)
    (f g : NCPoly F (3 * m)) :
    decodePoly3 m (f + g) = decodePoly3 m f + decodePoly3 m g := by
  apply ncCoeff_ext; intro w; simp

/-- `decodePoly3 m` preserves subtraction over a ring. -/
@[simp] theorem decodePoly3_sub {F : Type*} [Ring F] (m : Nat)
    (f g : NCPoly F (3 * m)) :
    decodePoly3 m (f - g) = decodePoly3 m f - decodePoly3 m g := by
  apply ncCoeff_ext; intro w; simp

/-- `decodePoly3 m` preserves negation over a ring. -/
@[simp] theorem decodePoly3_neg {F : Type*} [Ring F] (m : Nat)
    (f : NCPoly F (3 * m)) :
    decodePoly3 m (-f) = -decodePoly3 m f := by
  apply ncCoeff_ext; intro w; simp

/-- `decodePoly3 m` preserves scalar multiplication. -/
@[simp] theorem decodePoly3_smul {F : Type*} [Semiring F] (m : Nat)
    (c : F) (f : NCPoly F (3 * m)) :
    decodePoly3 m (c • f) = c • decodePoly3 m f := by
  apply ncCoeff_ext; intro w; simp

/-- `decodePoly3 m` preserves finite sums. -/
theorem decodePoly3_sum {F : Type*} [Semiring F] (m : Nat) {ι : Type*}
    (s : Finset ι) (g : ι → NCPoly F (3 * m)) :
    decodePoly3 m (∑ i ∈ s, g i) = ∑ i ∈ s, decodePoly3 m (g i) := by
  apply ncCoeff_ext; intro w
  simp [ncCoeff_sum]

/-- `decodePoly3 m` is an exact left inverse to `liftPoly3 m`. -/
@[simp] theorem decodePoly3_liftPoly3 {F : Type*} [CommSemiring F] (m : Nat)
    (f : NCPoly F (m ^ 3)) :
    decodePoly3 m (liftPoly3 m f) = f := by
  apply ncCoeff_ext; intro w; simp

/-- `decodePoly3 m` fixes scalar constants `ncConst c`. -/
@[simp] theorem decodePoly3_ncConst {F : Type*} [Semiring F] (m : Nat) (c : F) :
    decodePoly3 m (ncConst c : NCPoly F (3 * m)) = ncConst c := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_decodePoly3, ncCoeff_ncConst, ncCoeff_ncConst]
  cases w with
  | nil => simp [liftWord_nil]
  | cons x t => simp [liftWord_cons, liftVarWord]

/-- `decodePoly3 m` decodes a single lifted triple `y_{0, d₀} y_{1, d₁} y_{2, d₂}` to `ncVar`. -/
@[simp] theorem decodePoly3_triple {F : Type*} [Semiring F] (m : Nat)
    (d₀ d₁ d₂ : Fin m) :
    decodePoly3 m
      (ncVar F (yIdx m 0 d₀) * ncVar F (yIdx m 1 d₁) * ncVar F (yIdx m 2 d₂)) =
      ncVar F (digitsToX (d₀, d₁, d₂)) := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_decodePoly3, ncCoeff_ncVar]
  have hmul :
      (ncVar F (yIdx m 0 d₀) * ncVar F (yIdx m 1 d₁) * ncVar F (yIdx m 2 d₂) : NCPoly F (3 * m)) =
        ncMonomial (liftVarWord (digitsToX (d₀, d₁, d₂))) 1 := by
    simp only [ncVar, ncMonomial_mul_ncMonomial, one_mul, liftVarWord, xToDigits_digitsToX,
      List.cons_append, List.nil_append]
  rw [hmul, ncCoeff_ncMonomial]
  have hlw : liftVarWord (digitsToX (d₀, d₁, d₂)) = liftWord [digitsToX (d₀, d₁, d₂)] := by
    simp [liftWord_cons, liftWord_nil]
  rw [hlw]
  by_cases h : w = [digitsToX (d₀, d₁, d₂)]
  · subst h; simp
  · have h' : liftWord [digitsToX (d₀, d₁, d₂)] ≠ liftWord w :=
      fun he => h (liftWord_injective he).symm
    simp only [h, h', ↓reduceIte]

/-! ## Section 2: 3-Pinned Words, 3-Aligned Words, and 10-Type Partition (`PinType`) -/

/-- Decidable check that a word over `Fin (3 * m)` follows cyclic `Z/3` layer order:
every adjacent pair `(v₁, v₂)` satisfies `yLayer v₂ = nextLayer (yLayer v₁)`. -/
def isCyclic3 {m : Nat} : List (Fin (3 * m)) → Bool
  | [] => true
  | [_] => true
  | v₁ :: v₂ :: rest => (yLayer v₂ == nextLayer (yLayer v₁)) && isCyclic3 (v₂ :: rest)

/-- Decidable check that a word `w` is nonempty, cyclic, starts in layer `a`, and ends in layer `b`. -/
def isPinned3Word {m : Nat} (a b : Fin 3) : List (Fin (3 * m)) → Bool
  | [] => false
  | v :: rest =>
      (yLayer v == a) && (yLayer ((v :: rest).getLast (List.cons_ne_nil v rest)) == b) &&
        isCyclic3 (v :: rest)

/-- Decidable check that a word `w` is 3-aligned: either empty or `(0, 2)`-pinned. -/
def isAligned3Word {m : Nat} (w : List (Fin (3 * m))) : Bool :=
  w.isEmpty || isPinned3Word 0 2 w

/-- Decidable check that a word `w` is nonempty 3-aligned (`(0, 2)`-pinned). -/
def isPosAligned3Word {m : Nat} (w : List (Fin (3 * m))) : Bool :=
  isPinned3Word 0 2 w

/-- The 10 disjoint pinning types: the empty-word scalar class `.empty` and the 9 nonempty
endpoint-pair classes `.span a b` for `a, b : Fin 3` (repairing `[CILM18-E1]` / `[CILM18-E2]`). -/
inductive PinType : Type where
  | empty : PinType
  | span (a b : Fin 3) : PinType
  deriving DecidableEq

/-- Decidable membership of a word `w` in pinning class `t : PinType`. -/
def isPinTypeWord {m : Nat} : PinType → List (Fin (3 * m)) → Bool
  | .empty, w => w.isEmpty
  | .span a b, w => isPinned3Word a b w

/-- Multiplication compatibility between 10-wire pinning types: scalar `.empty` preserves any
pinning type, while two nonempty types `.span a b` and `.span c d` multiply iff `c = nextLayer b`. -/
def PinMulCompat : PinType → PinType → PinType → Prop
  | .empty, t₂, t => t = t₂
  | t₁, .empty, t => t = t₁
  | .span a b, .span c d, t => c = nextLayer b ∧ t = .span a d

/-- A polynomial `f : NCPoly F (3 * m)` is 3-pinned of type `t : PinType` if every word with
nonzero coefficient lies in class `t`. -/
def IsPinned3Poly {F : Type*} [Semiring F] {m : Nat} (t : PinType)
    (f : NCPoly F (3 * m)) : Prop :=
  ∀ w : List (Fin (3 * m)), ncCoeff w f ≠ 0 → isPinTypeWord t w = true

/-- A polynomial `f : NCPoly F (3 * m)` is 3-aligned if every word with nonzero coefficient is
3-aligned (`[]` or `(0, 2)`-pinned). -/
def IsAligned3Poly {F : Type*} [Semiring F] {m : Nat} (f : NCPoly F (3 * m)) : Prop :=
  ∀ w : List (Fin (3 * m)), ncCoeff w f ≠ 0 → isAligned3Word w = true

/-- Splitting a cyclic concatenation `u ++ v` yields cyclic `u` and `v` with matching junction. -/
theorem isCyclic3_append_iff {m : Nat} (u v : List (Fin (3 * m))) :
    isCyclic3 (u ++ v) = true ↔
      isCyclic3 u = true ∧ isCyclic3 v = true ∧
        ∀ (hu : u ≠ []) (hv : v ≠ []),
          yLayer (v.head hv) = nextLayer (yLayer (u.getLast hu)) := by
  induction u with
  | nil => simp [isCyclic3]
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases v with
          | nil => simp [isCyclic3]
          | cons b bs =>
              simp [isCyclic3, and_comm]
      | cons a₂ tl =>
          change isCyclic3 (a :: a₂ :: (tl ++ v)) = true ↔ _
          simp only [isCyclic3, Bool.and_eq_true, beq_iff_eq]
          change (yLayer a₂ = nextLayer (yLayer a) ∧ isCyclic3 ((a₂ :: tl) ++ v) = true) ↔ _
          rw [ih]
          constructor
          · rintro ⟨h12, hc1, hc2, hj⟩
            refine ⟨⟨h12, hc1⟩, hc2, fun _ hv => ?_⟩
            simpa [List.getLast_cons (List.cons_ne_nil a₂ tl)] using hj (List.cons_ne_nil a₂ tl) hv
          · rintro ⟨⟨h12, hc1⟩, hc2, hj⟩
            refine ⟨h12, hc1, hc2, fun _ hv => ?_⟩
            simpa [List.getLast_cons (List.cons_ne_nil a₂ tl)] using
              hj (List.cons_ne_nil a (a₂ :: tl)) hv

/-- Nonempty pinned word characterization for concatenation `u ++ v` of two nonempty words. -/
theorem isPinned3Word_append_of_ne_nil {m : Nat} {a b : Fin 3}
    {u v : List (Fin (3 * m))} (hu : u ≠ []) (hv : v ≠ []) :
    isPinned3Word a b (u ++ v) = true ↔
      ∃ t : Fin 3, isPinned3Word a t u = true ∧ isPinned3Word (nextLayer t) b v = true := by
  cases u with
  | nil => exact absurd rfl hu
  | cons x xs =>
      cases v with
      | nil => exact absurd rfl hv
      | cons y ys =>
          simp only [List.cons_append, isPinned3Word, Bool.and_eq_true, beq_iff_eq]
          have hlast : (x :: (xs ++ y :: ys)).getLast (List.cons_ne_nil _ _) =
              (y :: ys).getLast (List.cons_ne_nil y ys) :=
            List.getLast_append_of_ne_nil (l := x :: xs)
              (List.cons_ne_nil x (xs ++ y :: ys)) (List.cons_ne_nil y ys)
          rw [hlast]
          change (yLayer x = a ∧ yLayer ((y :: ys).getLast (List.cons_ne_nil y ys)) = b) ∧
              isCyclic3 ((x :: xs) ++ (y :: ys)) = true ↔ _
          rw [isCyclic3_append_iff]
          constructor
          · rintro ⟨⟨hx, hy⟩, hcu, hcv, hj⟩
            refine ⟨yLayer ((x :: xs).getLast (List.cons_ne_nil x xs)),
              ⟨⟨hx, rfl⟩, hcu⟩, ⟨⟨?_, hy⟩, hcv⟩⟩
            exact hj (List.cons_ne_nil x xs) (List.cons_ne_nil y ys)
          · rintro ⟨t, ⟨⟨hx, hlast⟩, hcu⟩, ⟨⟨hfirst, hy⟩, hcv⟩⟩
            refine ⟨⟨hx, hy⟩, hcu, hcv, fun _ _ => ?_⟩
            simp [hfirst, hlast]

/-- Every nonempty `(0, 2)`-pinned word is uniquely `liftWord w` for a nonempty `w`. -/
theorem isPosAligned3Word_iff_exists_liftWord {m : Nat} (u : List (Fin (3 * m))) :
    isPosAligned3Word u = true ↔ ∃ w : List (Fin (m ^ 3)), w ≠ [] ∧ u = liftWord w := by
  unfold isPosAligned3Word
  constructor
  · -- Strong induction on length of `u`
    intro hu
    have aux : ∀ n (s : List (Fin (3 * m))), s.length = n → isPinned3Word 0 2 s = true →
        ∃ w : List (Fin (m ^ 3)), w ≠ [] ∧ s = liftWord w := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro s hs hpin
          cases s with
          | nil => simp [isPinned3Word] at hpin
          | cons v₀ r₀ =>
              cases r₀ with
              | nil =>
                  simp only [isPinned3Word, isCyclic3, Bool.and_eq_true, beq_iff_eq,
                    List.getLast_singleton] at hpin
                  have : (0 : Fin 3) = 2 := hpin.1.1.symm.trans hpin.1.2
                  exact absurd this (by decide)
              | cons v₁ r₁ =>
                  cases r₁ with
                  | nil =>
                      simp only [isPinned3Word, isCyclic3, Bool.and_eq_true, beq_iff_eq,
                        List.getLast_cons (List.cons_ne_nil v₁ []), List.getLast_singleton] at hpin
                      have h0 : yLayer v₀ = 0 := hpin.1.1
                      have h1 : yLayer v₁ = 2 := hpin.1.2
                      have h1' : yLayer v₁ = nextLayer (yLayer v₀) := hpin.2.1
                      rw [h0] at h1'
                      have : (2 : Fin 3) = 1 := h1.symm.trans h1'
                      exact absurd this (by decide)
                  | cons v₂ r₂ =>
                      simp only [isPinned3Word, isCyclic3, Bool.and_eq_true, beq_iff_eq] at hpin
                      have hl0 : yLayer v₀ = 0 := hpin.1.1
                      have hl1 : yLayer v₁ = 1 := by
                        have := hpin.2.1; rw [hl0] at this; exact this
                      have hl2 : yLayer v₂ = 2 := by
                        have := hpin.2.2.1; rw [hl1] at this; exact this
                      let x : Fin (m ^ 3) := digitsToX (yDigit v₀, yDigit v₁, yDigit v₂)
                      have hv0 : v₀ = yIdx m 0 (yDigit v₀) := by rw [← hl0, yIdx_yLayer_yDigit]
                      have hv1 : v₁ = yIdx m 1 (yDigit v₁) := by rw [← hl1, yIdx_yLayer_yDigit]
                      have hv2 : v₂ = yIdx m 2 (yDigit v₂) := by rw [← hl2, yIdx_yLayer_yDigit]
                      have hpref : [v₀, v₁, v₂] = liftVarWord x := by
                        simp only [liftVarWord, x, xToDigits_digitsToX, List.cons.injEq, and_true]
                        exact ⟨hv0, hv1, hv2⟩
                      cases r₂ with
                      | nil =>
                          refine ⟨[x], List.cons_ne_nil _ _, ?_⟩
                          simp only [liftWord_cons, liftWord_nil, List.append_nil, ← hpref]
                      | cons v₃ r₃ =>
                          have hl3 : yLayer v₃ = 0 := by
                            have hc := hpin.2.2.2
                            simp only [isCyclic3, Bool.and_eq_true, beq_iff_eq] at hc
                            have := hc.1; rw [hl2] at this; exact this
                          have hcr3 : isCyclic3 (v₃ :: r₃) = true := by
                            have hc := hpin.2.2.2
                            simp only [isCyclic3, Bool.and_eq_true] at hc
                            exact hc.2
                          have hlast3 :
                              yLayer ((v₃ :: r₃).getLast (List.cons_ne_nil v₃ r₃)) = 2 := by
                            have hL := hpin.1.2
                            simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hL
                          have hpin3 : isPinned3Word 0 2 (v₃ :: r₃) = true := by
                            simp only [isPinned3Word, Bool.and_eq_true, beq_iff_eq]
                            exact ⟨⟨hl3, hlast3⟩, hcr3⟩
                          have hlt : (v₃ :: r₃).length < n := by
                            subst hs; simp only [List.length_cons]; omega
                          obtain ⟨wt, _, hwt⟩ := ih (v₃ :: r₃).length hlt (v₃ :: r₃) rfl hpin3
                          refine ⟨x :: wt, List.cons_ne_nil _ _, ?_⟩
                          rw [liftWord_cons, ← hpref, ← hwt]
                          rfl
    exact aux u.length u rfl hu
  · rintro ⟨w, hw, rfl⟩
    induction w with
    | nil => exact absurd rfl hw
    | cons x xs ih =>
        cases xs with
        | nil =>
            simp only [liftWord_cons, liftWord_nil, List.append_nil, liftVarWord,
              isPinned3Word, isCyclic3, Bool.and_eq_true, beq_iff_eq,
              List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
              yLayer_yIdx, nextLayer]
            decide
        | cons y ys =>
            have hne1 : liftVarWord x ≠ [] := by simp [liftVarWord]
            have hne2 : liftWord (y :: ys) ≠ [] := by simp [liftWord_cons, liftVarWord]
            rw [liftWord_cons, isPinned3Word_append_of_ne_nil hne1 hne2]
            refine ⟨2, ?_, ih (List.cons_ne_nil y ys)⟩
            simp only [liftVarWord, isPinned3Word, isCyclic3, Bool.and_eq_true, beq_iff_eq,
              List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
              yLayer_yIdx, nextLayer]
            decide

/-- Exact characterization of 3-aligned words: `isAligned3Word u = true ↔ ∃ w, u = liftWord w`. -/
theorem isAligned3Word_iff_exists_liftWord {m : Nat} (u : List (Fin (3 * m))) :
    isAligned3Word u = true ↔ ∃ w : List (Fin (m ^ 3)), u = liftWord w := by
  unfold isAligned3Word
  rw [Bool.or_eq_true, List.isEmpty_iff]
  constructor
  · rintro (rfl | hpos)
    · exact ⟨[], rfl⟩
    · obtain ⟨w, _, hw⟩ := (isPosAligned3Word_iff_exists_liftWord u).mp hpos
      exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    cases w with
    | nil => exact Or.inl rfl
    | cons x xs =>
        exact Or.inr ((isPosAligned3Word_iff_exists_liftWord _).mpr
          ⟨x :: xs, List.cons_ne_nil _ _, rfl⟩)

/-- Concatenation of two 3-aligned words is 3-aligned. -/
theorem isAligned3Word_append {m : Nat} {u v : List (Fin (3 * m))}
    (hu : isAligned3Word u = true) (hv : isAligned3Word v = true) :
    isAligned3Word (u ++ v) = true := by
  obtain ⟨wu, rfl⟩ := (isAligned3Word_iff_exists_liftWord u).mp hu
  obtain ⟨wv, rfl⟩ := (isAligned3Word_iff_exists_liftWord v).mp hv
  exact (isAligned3Word_iff_exists_liftWord _).mpr ⟨wu ++ wv, (liftWord_append wu wv).symm⟩

/-- Every lifted polynomial `liftPoly3 m f` is 3-aligned. -/
theorem liftPoly3_isAligned3 {F : Type*} [CommSemiring F] (m : Nat) (f : NCPoly F (m ^ 3)) :
    IsAligned3Poly (liftPoly3 m f) := by
  intro u hu
  rw [isAligned3Word_iff_exists_liftWord]
  by_contra hnot
  exact hu (ncCoeff_liftPoly3_eq_zero_of_not_mem m f fun w hw => hnot ⟨w, hw⟩)

/-- Clean proof of degree tripling for `liftPoly3 m`. -/
theorem liftPoly3_isHomog_deg {F : Type*} [CommSemiring F] {m d : Nat} {f : NCPoly F (m ^ 3)}
    (hf : IsHomogNCPoly d f) : IsHomogNCPoly (3 * d) (liftPoly3 m f) := by
  intro u hu
  have hal := liftPoly3_isAligned3 m f u hu
  obtain ⟨w, rfl⟩ := (isAligned3Word_iff_exists_liftWord u).mp hal
  rw [ncCoeff_liftPoly3_liftWord] at hu
  rw [liftWord_length, hf w hu]

/-- `IsAligned3Poly` is closed under zero, addition, scalar multiplication, and multiplication. -/
theorem isAligned3Poly_zero {F : Type*} [Semiring F] {m : Nat} :
    IsAligned3Poly (0 : NCPoly F (3 * m)) := by
  intro w hw; simp at hw

/-- Sum of two 3-aligned polynomials is 3-aligned. -/
theorem isAligned3Poly_add {F : Type*} [Semiring F] {m : Nat} {f g : NCPoly F (3 * m)}
    (hf : IsAligned3Poly f) (hg : IsAligned3Poly g) : IsAligned3Poly (f + g) := by
  intro w hw
  rw [ncCoeff_add] at hw
  by_contra hna
  have h1 : ncCoeff w f = 0 := by by_contra h; exact hna (hf w h)
  have h2 : ncCoeff w g = 0 := by by_contra h; exact hna (hg w h)
  rw [h1, h2, add_zero] at hw
  exact hw rfl

/-- Scalar multiple of a 3-aligned polynomial is 3-aligned. -/
theorem isAligned3Poly_smul {F : Type*} [Semiring F] {m : Nat} {f : NCPoly F (3 * m)}
    (c : F) (hf : IsAligned3Poly f) : IsAligned3Poly (c • f) := by
  intro w hw
  rw [ncCoeff_smul] at hw
  have hne : ncCoeff w f ≠ 0 := fun h => hw (by simp [h])
  exact hf w hne

/-- Product of two 3-aligned polynomials is 3-aligned. -/
theorem isAligned3Poly_mul {F : Type*} [Semiring F] {m : Nat} {f g : NCPoly F (3 * m)}
    (hf : IsAligned3Poly f) (hg : IsAligned3Poly g) : IsAligned3Poly (f * g) := by
  intro w hw
  rw [ncCoeff_mul] at hw
  by_contra hna
  apply hw
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : ncCoeff (w.take k.val) f = 0
  · simp [h1]
  · by_cases h2 : ncCoeff (w.drop k.val) g = 0
    · simp [h2]
    · exfalso
      have ha1 := hf _ h1
      have ha2 := hg _ h2
      have ha := isAligned3Word_append ha1 ha2
      rw [List.take_append_drop] at ha
      exact hna ha

/-- Exact inverse of `liftPoly3 m` on all 3-aligned polynomials:
`IsAligned3Poly f → liftPoly3 m (decodePoly3 m f) = f`. -/
theorem liftPoly3_decodePoly3_of_isAligned3 {F : Type*} [CommSemiring F] {m : Nat}
    {f : NCPoly F (3 * m)} (hf : IsAligned3Poly f) :
    liftPoly3 m (decodePoly3 m f) = f := by
  apply ncCoeff_ext; intro u
  by_cases hal : isAligned3Word u = true
  · obtain ⟨w, rfl⟩ := (isAligned3Word_iff_exists_liftWord u).mp hal
    simp
  · have hnot : ∀ w, u ≠ liftWord w := by
      intro w hw; exact hal ((isAligned3Word_iff_exists_liftWord u).mpr ⟨w, hw⟩)
    rw [ncCoeff_liftPoly3_eq_zero_of_not_mem m _ hnot]
    symm
    by_contra hne
    exact hal (hf u hne)

/-- Exact multiplicativity of `decodePoly3 m` on 3-aligned polynomials over any `[CommSemiring F]`. -/
theorem decodePoly3_mul_of_isAligned3 {F : Type*} [CommSemiring F] {m : Nat}
    {f g : NCPoly F (3 * m)} (hf : IsAligned3Poly f) (hg : IsAligned3Poly g) :
    decodePoly3 m (f * g) = decodePoly3 m f * decodePoly3 m g := by
  have hf' := liftPoly3_decodePoly3_of_isAligned3 hf
  have hg' := liftPoly3_decodePoly3_of_isAligned3 hg
  calc
    decodePoly3 m (f * g)
        = decodePoly3 m (liftPoly3 m (decodePoly3 m f) * liftPoly3 m (decodePoly3 m g)) := by
            rw [hf', hg']
    _ = decodePoly3 m (liftPoly3 m (decodePoly3 m f * decodePoly3 m g)) := by
            rw [map_mul]
    _ = decodePoly3 m f * decodePoly3 m g := decodePoly3_liftPoly3 m _

/-! ## Section 3: Non-Commutative Division (`divLeft`, `divRight`) and Layer-Pinning (`λ`, `ρ`) -/

/-- Left-cons map `w ↦ v :: w` on `FreeMonoid (Fin n)`. -/
def consLeftFM {n : Nat} (v : Fin n) (u : FreeMonoid (Fin n)) : FreeMonoid (Fin n) :=
  FreeMonoid.of v * u

/-- `consLeftFM v` is injective. -/
theorem consLeftFM_injective {n : Nat} (v : Fin n) : Function.Injective (consLeftFM v) := by
  intro u₁ u₂ h
  have hl := FreeMonoid.ofList.injective h
  exact FreeMonoid.toList.injective (List.cons.inj hl).2

/-- Right-snoc map `w ↦ w ++ [v]` on `FreeMonoid (Fin n)`. -/
def snocRightFM {n : Nat} (v : Fin n) (u : FreeMonoid (Fin n)) : FreeMonoid (Fin n) :=
  u * FreeMonoid.of v

/-- `snocRightFM v` is injective. -/
theorem snocRightFM_injective {n : Nat} (v : Fin n) : Function.Injective (snocRightFM v) := by
  intro u₁ u₂ h
  have hl : FreeMonoid.toList u₁ ++ [v] = FreeMonoid.toList u₂ ++ [v] :=
    FreeMonoid.ofList.injective h
  exact FreeMonoid.toList.injective (List.append_inj_left' hl rfl)

/-- Non-commutative left division `v ÷_L f`: strips leading variable `v` and discards all other
monomials (`Section 4.2`), defined over any `[Semiring F]`. -/
noncomputable def divLeft {F : Type*} [Semiring F] {n : Nat}
    (v : Fin n) (f : NCPoly F n) : NCPoly F n :=
  MonoidAlgebra.ofCoeff (f.coeff.comapDomain (consLeftFM v) (consLeftFM_injective v).injOn)

/-- Non-commutative right division `f ÷_R v`: strips trailing variable `v` and discards all other
monomials (`Section 4.2`), defined over any `[Semiring F]`. -/
noncomputable def divRight {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (v : Fin n) : NCPoly F n :=
  MonoidAlgebra.ofCoeff (f.coeff.comapDomain (snocRightFM v) (snocRightFM_injective v).injOn)

/-- Word coefficient of `divLeft v f` on `w` equals `ncCoeff (v :: w) f`. -/
@[simp] theorem ncCoeff_divLeft {F : Type*} [Semiring F] {n : Nat}
    (v : Fin n) (f : NCPoly F n) (w : List (Fin n)) :
    ncCoeff w (divLeft v f) = ncCoeff (v :: w) f := by
  change (f.coeff.comapDomain (consLeftFM v) (consLeftFM_injective v).injOn) (FreeMonoid.ofList w) =
    f.coeff (FreeMonoid.ofList (v :: w))
  rw [Finsupp.comapDomain_apply]
  rfl

/-- Word coefficient of `divRight f v` on `w` equals `ncCoeff (w ++ [v]) f`. -/
@[simp] theorem ncCoeff_divRight {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (v : Fin n) (w : List (Fin n)) :
    ncCoeff w (divRight f v) = ncCoeff (w ++ [v]) f := by
  change (f.coeff.comapDomain (snocRightFM v) (snocRightFM_injective v).injOn) (FreeMonoid.ofList w) =
    f.coeff (FreeMonoid.ofList (w ++ [v]))
  rw [Finsupp.comapDomain_apply]
  rfl

/-- `divLeft` on `0`. -/
@[simp] theorem divLeft_zero {F : Type*} [Semiring F] {n : Nat} (v : Fin n) :
    divLeft v (0 : NCPoly F n) = 0 := by
  apply ncCoeff_ext; intro w; simp

/-- `divLeft` preserves addition. -/
@[simp] theorem divLeft_add {F : Type*} [Semiring F] {n : Nat}
    (v : Fin n) (f g : NCPoly F n) :
    divLeft v (f + g) = divLeft v f + divLeft v g := by
  apply ncCoeff_ext; intro w; simp

/-- `divLeft` preserves scalar multiplication. -/
@[simp] theorem divLeft_smul {F : Type*} [Semiring F] {n : Nat}
    (v : Fin n) (c : F) (f : NCPoly F n) :
    divLeft v (c • f) = c • divLeft v f := by
  apply ncCoeff_ext; intro w; simp

/-- `divLeft` preserves finite sums. -/
theorem divLeft_sum {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (v : Fin n) (s : Finset ι) (g : ι → NCPoly F n) :
    divLeft v (∑ i ∈ s, g i) = ∑ i ∈ s, divLeft v (g i) := by
  apply ncCoeff_ext; intro w; simp [ncCoeff_sum]

/-- `divRight` on `0`. -/
@[simp] theorem divRight_zero {F : Type*} [Semiring F] {n : Nat} (v : Fin n) :
    divRight (0 : NCPoly F n) v = 0 := by
  apply ncCoeff_ext; intro w; simp

/-- `divRight` preserves addition. -/
@[simp] theorem divRight_add {F : Type*} [Semiring F] {n : Nat}
    (f g : NCPoly F n) (v : Fin n) :
    divRight (f + g) v = divRight f v + divRight g v := by
  apply ncCoeff_ext; intro w; simp

/-- `divRight` preserves scalar multiplication. -/
@[simp] theorem divRight_smul {F : Type*} [Semiring F] {n : Nat}
    (c : F) (f : NCPoly F n) (v : Fin n) :
    divRight (c • f) v = c • divRight f v := by
  apply ncCoeff_ext; intro w; simp

/-- `divRight` preserves finite sums. -/
theorem divRight_sum {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (s : Finset ι) (g : ι → NCPoly F n) (v : Fin n) :
    divRight (∑ i ∈ s, g i) v = ∑ i ∈ s, divRight (g i) v := by
  apply ncCoeff_ext; intro w; simp [ncCoeff_sum]

/-- `divLeft` and `divRight` commute on every polynomial having no words of length `≤ 1`
(in particular on every `.span 2 0` polynomial, whose words all have length `≥ 2`). -/
theorem divLeft_divRight_comm {F : Type*} [Semiring F] {n : Nat}
    (v₁ v₂ : Fin n) (f : NCPoly F n) :
    divLeft v₁ (divRight f v₂) = divRight (divLeft v₁ f) v₂ := by
  apply ncCoeff_ext; intro w
  simp [List.cons_append]

/-- Left division distributes over a product `f * g` whenever `f` has zero constant term! -/
theorem divLeft_mul_of_const_zero {F : Type*} [Semiring F] {n : Nat}
    (v : Fin n) {f g : NCPoly F n} (hf : ncCoeff [] f = 0) :
    divLeft v (f * g) = divLeft v f * g := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_divLeft, ncCoeff_mul, ncCoeff_mul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, List.take_zero, hf, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, ncCoeff_divLeft]

/-- Right division distributes over a product `f * g` whenever `g` has zero constant term! -/
theorem divRight_mul_of_const_zero {F : Type*} [Semiring F] {n : Nat}
    (v : Fin n) {f g : NCPoly F n} (hg : ncCoeff [] g = 0) :
    divRight (f * g) v = f * divRight g v := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_divRight, ncCoeff_mul, ncCoeff_mul]
  have hlen : (w ++ [v]).length = w.length + 1 := by simp
  rw [Fin.sum_univ_castSucc]
  have hlast : ncCoeff ((w ++ [v]).drop (w ++ [v]).length) g = 0 := by
    simpa using hg
  have hlast_term :
      ncCoeff ((w ++ [v]).take (Fin.last (w ++ [v]).length).val) f *
        ncCoeff ((w ++ [v]).drop (Fin.last (w ++ [v]).length).val) g = 0 := by
    simp [Fin.val_last, hg]
  rw [hlast_term, add_zero]
  have hsum :
      (∑ i : Fin (w ++ [v]).length,
          ncCoeff ((w ++ [v]).take i.val) f * ncCoeff ((w ++ [v]).drop i.val) g) =
        ∑ k : Fin (w.length + 1),
          ncCoeff (w.take k.val) f * ncCoeff (w.drop k.val ++ [v]) g := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
    have hi : i.val ≤ w.length := by omega
    simp only [finCongr_apply, Fin.val_cast, List.take_append_of_le_length hi,
      List.drop_append_of_le_length hi]
  simpa [ncCoeff_divRight] using hsum

/-- Word coefficient of `ncVar F v * f`. -/
@[simp] theorem ncCoeff_ncVar_mul {F : Type*} [Semiring F] {n : Nat}
    (v : Fin n) (f : NCPoly F n) (w : List (Fin n)) :
    ncCoeff w (ncVar F v * f) =
      match w with
      | [] => 0
      | a :: rest => if a = v then ncCoeff rest f else 0 := by
  rw [ncCoeff_mul]
  cases w with
  | nil => simp
  | cons a rest =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.take_zero, ncCoeff_ncVar, reduceCtorEq, ↓reduceIte, zero_mul,
        zero_add, List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true]
      have hrest :
          (∑ i : Fin rest.length,
              (if a = v ∧ List.take (i.val + 1) rest = [] then (1 : F) else 0) *
                ncCoeff (List.drop (i.val + 1) rest) f) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hne : List.take (i.val + 1) rest ≠ [] := by
          intro h
          have hl := congrArg List.length h
          rw [List.length_take, List.length_nil] at hl
          have hi : i.val < rest.length := i.isLt
          omega
        simp only [hne, and_false, ↓reduceIte, zero_mul]
      rw [hrest, add_zero]
      by_cases ha : a = v <;> simp [ha]

/-- Word coefficient of `f * ncVar F v`. -/
@[simp] theorem ncCoeff_mul_ncVar {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (v : Fin n) (w : List (Fin n)) :
    ncCoeff w (f * ncVar F v) =
      match w with
      | [] => 0
      | a :: rest =>
          if (a :: rest).getLast (List.cons_ne_nil a rest) = v then
            ncCoeff (a :: rest).dropLast f
          else 0 := by
  rw [ncCoeff_mul]
  cases w with
  | nil => simp
  | cons a rest =>
      have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
      have hidx : rest.length < (a :: rest).length + 1 := by simp
      rw [Finset.sum_eq_single ⟨rest.length, hidx⟩]
      · have hdrop : (a :: rest).drop rest.length = [(a :: rest).getLast hne] := by
          have hrev := List.dropLast_append_getLast hne
          have hlen : (a :: rest).dropLast.length = rest.length := by
            simp [List.length_dropLast]
          conv_lhs => rw [← hrev, ← hlen, List.drop_left]
        have htake : (a :: rest).take rest.length = (a :: rest).dropLast := by
          have hrev := List.dropLast_append_getLast hne
          have hlen : (a :: rest).dropLast.length = rest.length := by
            simp [List.length_dropLast]
          conv_lhs => rw [← hrev, ← hlen, List.take_left]
        rw [htake, hdrop, ncCoeff_ncVar]
        by_cases hlast : (a :: rest).getLast hne = v <;> simp [hlast]
      · intro k _ hk
        rw [ncCoeff_ncVar]
        have hklt : k.val < rest.length + 2 := by
          have := k.isLt; simp only [List.length_cons] at this; exact this
        have hne' : (a :: rest).drop k.val ≠ [v] := by
          intro h
          have hl : ((a :: rest).drop k.val).length = 1 := by rw [h]; rfl
          rw [List.length_drop] at hl
          have hcons : (a :: rest).length = rest.length + 1 := rfl
          apply hk
          apply Fin.ext
          dsimp only
          omega
        simp only [hne', ↓reduceIte, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Partition of unity on the left of a layer-`a` starting polynomial:
`∑ k : Fin m, y_{a, k} * (y_{a, k} ÷_L f) = f`. -/
theorem sum_mul_divLeft_eq {F : Type*} [Semiring F] {m : Nat} {a b : Fin 3}
    {f : NCPoly F (3 * m)} (hf : IsPinned3Poly (.span a b) f) :
    (∑ k : Fin m, ncVar F (yIdx m a k) * divLeft (yIdx m a k) f) = f := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_sum]
  cases w with
  | nil =>
      have h0 : ncCoeff [] f = 0 := by
        by_contra hne
        have hp := hf [] hne
        simp [isPinTypeWord, isPinned3Word] at hp
      simp [h0]
  | cons v rest =>
      by_cases hva : yLayer v = a
      · rw [Finset.sum_eq_single (yDigit v)]
        · have hv : v = yIdx m a (yDigit v) := by rw [← hva, yIdx_yLayer_yDigit]
          rw [ncCoeff_ncVar_mul]
          dsimp only
          rw [ncCoeff_divLeft]
          simp only [eq_true hv, ↓reduceIte]
          rw [← hv]
        · intro k _ hk
          simp only [ncCoeff_ncVar_mul, ncCoeff_divLeft]
          have hne : v ≠ yIdx m a k := by
            intro h
            exact hk (by rw [h, yDigit_yIdx])
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have h0 : ncCoeff (v :: rest) f = 0 := by
          by_contra hne
          have hp := hf (v :: rest) hne
          simp only [isPinTypeWord, isPinned3Word, Bool.and_eq_true, beq_iff_eq] at hp
          exact hva hp.1.1
        rw [h0]
        apply Finset.sum_eq_zero; intro k _
        simp only [ncCoeff_ncVar_mul]
        have hne : v ≠ yIdx m a k := fun h => hva (by simp [h])
        simp [hne]

/-- Partition of unity on the right of a layer-`b` ending polynomial:
`∑ k : Fin m, (f ÷_R y_{b, k}) * y_{b, k} = f`. -/
theorem sum_divRight_mul_eq {F : Type*} [Semiring F] {m : Nat} {a b : Fin 3}
    {f : NCPoly F (3 * m)} (hf : IsPinned3Poly (.span a b) f) :
    (∑ k : Fin m, divRight f (yIdx m b k) * ncVar F (yIdx m b k)) = f := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_sum]
  cases w with
  | nil =>
      have h0 : ncCoeff [] f = 0 := by
        by_contra hne
        have hp := hf [] hne
        simp [isPinTypeWord, isPinned3Word] at hp
      simp [h0]
  | cons v rest =>
      have hne : v :: rest ≠ [] := List.cons_ne_nil v rest
      by_cases hlast : yLayer ((v :: rest).getLast hne) = b
      · rw [Finset.sum_eq_single (yDigit ((v :: rest).getLast hne))]
        · have hv : (v :: rest).getLast hne = yIdx m b (yDigit ((v :: rest).getLast hne)) := by
            rw [← hlast, yIdx_yLayer_yDigit]
          rw [ncCoeff_mul_ncVar]
          simp only [eq_true hv, ↓reduceIte, ncCoeff_divRight]
          rw [← hv, List.dropLast_append_getLast hne]
        · intro k _ hk
          rw [ncCoeff_mul_ncVar]
          have hneq : (v :: rest).getLast hne ≠ yIdx m b k := by
            intro h
            exact hk (by rw [h, yDigit_yIdx])
          simp only [hneq, ↓reduceIte]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have h0 : ncCoeff (v :: rest) f = 0 := by
          by_contra hne'
          have hp := hf (v :: rest) hne'
          simp only [isPinTypeWord, isPinned3Word, Bool.and_eq_true, beq_iff_eq] at hp
          exact hlast hp.1.2
        rw [h0]
        apply Finset.sum_eq_zero; intro k _
        rw [ncCoeff_mul_ncVar]
        have hneq : (v :: rest).getLast hne ≠ yIdx m b k := fun h => hlast (by simp [h])
        simp only [hneq, ↓reduceIte]

/-- Indicator scalar `δ(i) = 1` if `i = 0`, `0` otherwise (in `Fin m` with `0 < m`). -/
def deltaZero {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m) (i : Fin m) : F :=
  if i = ⟨0, hm⟩ then 1 else 0

/-- Left layer-pinning operator `λ(a, i)` (`Lemma 12`):
`λ(0, i) p = δ(i) • p`, `λ(1, i) p = y_{0, i} * p`, `λ(2, i) p = y_{2, i} ÷_L p`. -/
noncomputable def lambdaOp {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    (a : Fin 3) (i : Fin m) (p : NCPoly F (3 * m)) : NCPoly F (3 * m) :=
  match a with
  | ⟨0, _⟩ => deltaZero (F := F) hm i • p
  | ⟨1, _⟩ => ncVar F (yIdx m 0 i) * p
  | ⟨2, _⟩ => divLeft (yIdx m 2 i) p

/-- Right layer-pinning operator `ρ(b, j)` (`Lemma 12`):
`ρ(0, j) p = p ÷_R y_{0, j}`, `ρ(1, j) p = p * y_{2, j}`, `ρ(2, j) p = δ(j) • p`. -/
noncomputable def rhoOp {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    (b : Fin 3) (j : Fin m) (p : NCPoly F (3 * m)) : NCPoly F (3 * m) :=
  match b with
  | ⟨0, _⟩ => divRight p (yIdx m 0 j)
  | ⟨1, _⟩ => p * ncVar F (yIdx m 2 j)
  | ⟨2, _⟩ => deltaZero (F := F) hm j • p

/-- `lambdaOp` preserves `0`. -/
@[simp] theorem lambdaOp_zero {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    (a : Fin 3) (i : Fin m) : lambdaOp hm a i (0 : NCPoly F (3 * m)) = 0 := by
  fin_cases a <;> simp [lambdaOp]

/-- `lambdaOp` preserves addition. -/
@[simp] theorem lambdaOp_add {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    (a : Fin 3) (i : Fin m) (p q : NCPoly F (3 * m)) :
    lambdaOp hm a i (p + q) = lambdaOp hm a i p + lambdaOp hm a i q := by
  fin_cases a <;> simp [lambdaOp, smul_add, mul_add]

/-- `lambdaOp` preserves scalar multiplication over a commutative semiring. -/
@[simp] theorem lambdaOp_smul {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    (a : Fin 3) (i : Fin m) (c : F) (p : NCPoly F (3 * m)) :
    lambdaOp hm a i (c • p) = c • lambdaOp hm a i p := by
  fin_cases a
  · exact smul_comm _ _ _
  · exact mul_smul_comm _ _ _
  · exact divLeft_smul _ _ _

/-- `lambdaOp` preserves finite sums. -/
theorem lambdaOp_sum {F : Type*} [Semiring F] {m : Nat} {ι : Type*} (hm : 0 < m)
    (a : Fin 3) (i : Fin m) (s : Finset ι) (g : ι → NCPoly F (3 * m)) :
    lambdaOp hm a i (∑ k ∈ s, g k) = ∑ k ∈ s, lambdaOp hm a i (g k) := by
  fin_cases a
  · exact Finset.smul_sum
  · exact Finset.mul_sum _ _ _
  · exact divLeft_sum _ _ _

/-- `rhoOp` preserves `0`. -/
@[simp] theorem rhoOp_zero {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    (b : Fin 3) (j : Fin m) : rhoOp hm b j (0 : NCPoly F (3 * m)) = 0 := by
  fin_cases b <;> simp [rhoOp]

/-- `rhoOp` preserves addition. -/
@[simp] theorem rhoOp_add {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    (b : Fin 3) (j : Fin m) (p q : NCPoly F (3 * m)) :
    rhoOp hm b j (p + q) = rhoOp hm b j p + rhoOp hm b j q := by
  fin_cases b <;> simp [rhoOp, smul_add, add_mul]

/-- `rhoOp` preserves scalar multiplication over a commutative semiring. -/
@[simp] theorem rhoOp_smul {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    (b : Fin 3) (j : Fin m) (c : F) (p : NCPoly F (3 * m)) :
    rhoOp hm b j (c • p) = c • rhoOp hm b j p := by
  fin_cases b
  · exact divRight_smul _ _ _
  · exact smul_mul_assoc _ _ _
  · exact smul_comm _ _ _

/-- `rhoOp` preserves finite sums. -/
theorem rhoOp_sum {F : Type*} [Semiring F] {m : Nat} {ι : Type*} (hm : 0 < m)
    (b : Fin 3) (j : Fin m) (s : Finset ι) (g : ι → NCPoly F (3 * m)) :
    rhoOp hm b j (∑ k ∈ s, g k) = ∑ k ∈ s, rhoOp hm b j (g k) := by
  fin_cases b
  · exact divRight_sum _ _ _
  · exact Finset.sum_mul _ _ _
  · exact Finset.smul_sum

/-- Every `.span a b`-pinned polynomial has zero constant term. -/
theorem ncCoeff_nil_eq_zero_of_isPinned3_span {F : Type*} [Semiring F] {m : Nat}
    {a b : Fin 3} {f : NCPoly F (3 * m)} (hf : IsPinned3Poly (.span a b) f) :
    ncCoeff [] f = 0 := by
  by_contra hne
  have hp := hf [] hne
  simp [isPinTypeWord, isPinned3Word] at hp

/-- `lambdaOp hm a i` commutes with right multiplication by any `q` whenever `p` has zero constant term. -/
theorem lambdaOp_mul {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    (a : Fin 3) (i : Fin m) {p q : NCPoly F (3 * m)} (hp : ncCoeff [] p = 0) :
    lambdaOp hm a i (p * q) = lambdaOp hm a i p * q := by
  match a with
  | ⟨0, _⟩ => exact (smul_mul_assoc (deltaZero (F := F) hm i) p q).symm
  | ⟨1, _⟩ => exact (mul_assoc (ncVar F (yIdx m 0 i)) p q).symm
  | ⟨2, _⟩ => exact divLeft_mul_of_const_zero (yIdx m 2 i) hp

/-- `rhoOp hm b j` commutes with left multiplication by any `p` whenever `q` has zero constant term. -/
theorem rhoOp_mul {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    (b : Fin 3) (j : Fin m) {p q : NCPoly F (3 * m)} (hq : ncCoeff [] q = 0) :
    rhoOp hm b j (p * q) = p * rhoOp hm b j q := by
  match b with
  | ⟨0, _⟩ => exact divRight_mul_of_const_zero (yIdx m 0 j) hq
  | ⟨1, _⟩ => exact mul_assoc p q (ncVar F (yIdx m 2 j))
  | ⟨2, _⟩ => exact (mul_smul_comm (deltaZero (F := F) hm j) p q).symm

/-- `lambdaOp hm a i` and `rhoOp hm b j` commute on every polynomial having zero constant term. -/
theorem lambdaOp_rhoOp_comm {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    (a b : Fin 3) (i j : Fin m) {p : NCPoly F (3 * m)} (hp : ncCoeff [] p = 0) :
    lambdaOp hm a i (rhoOp hm b j p) = rhoOp hm b j (lambdaOp hm a i p) := by
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => exact (divRight_smul (deltaZero (F := F) hm i) p (yIdx m 0 j)).symm
  | ⟨0, _⟩, ⟨1, _⟩ => exact (smul_mul_assoc (deltaZero (F := F) hm i) p (ncVar F (yIdx m 2 j))).symm
  | ⟨0, _⟩, ⟨2, _⟩ => exact smul_comm (deltaZero (F := F) hm i) (deltaZero (F := F) hm j) p
  | ⟨1, _⟩, ⟨0, _⟩ => exact (divRight_mul_of_const_zero (yIdx m 0 j) hp).symm
  | ⟨1, _⟩, ⟨1, _⟩ => exact (mul_assoc (ncVar F (yIdx m 0 i)) p (ncVar F (yIdx m 2 j))).symm
  | ⟨1, _⟩, ⟨2, _⟩ => exact mul_smul_comm (deltaZero (F := F) hm j) (ncVar F (yIdx m 0 i)) p
  | ⟨2, _⟩, ⟨0, _⟩ => exact divLeft_divRight_comm (yIdx m 2 i) (yIdx m 0 j) p
  | ⟨2, _⟩, ⟨1, _⟩ => exact divLeft_mul_of_const_zero (yIdx m 2 i) hp
  | ⟨2, _⟩, ⟨2, _⟩ => exact divLeft_smul (yIdx m 2 i) (deltaZero (F := F) hm j) p

/-- Key cancellation identity of `Lemma 12`: for any `u` of type `.span a b` and `v` of type
`.span (nextLayer b) d`, summing `(ρ(b, k) u) * (λ(nextLayer b, k) v)` over `k : Fin m`
recovers `u * v` identically! -/
theorem sum_rhoOp_mul_lambdaOp_eq {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    {a b d : Fin 3} {u v : NCPoly F (3 * m)}
    (hu : IsPinned3Poly (.span a b) u) (hv : IsPinned3Poly (.span (nextLayer b) d) v) :
    (∑ k : Fin m, rhoOp hm b k u * lambdaOp hm (nextLayer b) k v) = u * v := by
  match b with
  | ⟨0, _⟩ =>
    simp only [nextLayer, rhoOp, lambdaOp]
    have hu' : IsPinned3Poly (.span a 0) u := hu
    have hassoc :
        (∑ k : Fin m, divRight u (yIdx m 0 k) * (ncVar F (yIdx m 0 k) * v)) =
          (∑ k : Fin m, divRight u (yIdx m 0 k) * ncVar F (yIdx m 0 k)) * v := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => (mul_assoc ..).symm
    rw [hassoc, sum_divRight_mul_eq hu']
  | ⟨1, _⟩ =>
    simp only [nextLayer, rhoOp, lambdaOp]
    have hv' : IsPinned3Poly (.span 2 d) v := hv
    have hassoc :
        (∑ k : Fin m, u * ncVar F (yIdx m 2 k) * divLeft (yIdx m 2 k) v) =
          u * ∑ k : Fin m, ncVar F (yIdx m 2 k) * divLeft (yIdx m 2 k) v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => mul_assoc ..
    rw [hassoc, sum_mul_divLeft_eq hv']
  | ⟨2, _⟩ =>
    simp only [nextLayer, rhoOp, lambdaOp]
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp [deltaZero]
    · intro k _ hk; simp [deltaZero, hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `lambdaOp hm a i (rhoOp hm b j p)` is 3-aligned whenever `p` is `.span a b`-pinned! -/
theorem lambdaOp_rhoOp_isAligned3 {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    {a b : Fin 3} (i j : Fin m) {p : NCPoly F (3 * m)} (hp : IsPinned3Poly (.span a b) p) :
    IsAligned3Poly (lambdaOp hm a i (rhoOp hm b j p)) := by
  intro w hw
  have hconst_p : ncCoeff [] p = 0 := ncCoeff_nil_eq_zero_of_isPinned3_span hp
  -- Show `w = []` or `isPinned3Word 0 2 w = true` by case analysis on `(a, b)`
  fin_cases a <;> fin_cases b <;> dsimp only at hw hp ⊢
  · -- (0, 0): `δ(i) • (p ÷_R y_{0, j})`
    simp only [lambdaOp, rhoOp, ncCoeff_smul, ncCoeff_divRight] at hw
    have hne : ncCoeff (w ++ [yIdx m 0 j]) p ≠ 0 := fun h => hw (by simp [h])
    have hpin := hp _ hne
    cases w with
    | nil => simp [isAligned3Word]
    | cons v rest =>
        simp only [isAligned3Word, List.isEmpty_cons, Bool.false_or]
        simp only [isPinTypeWord, isPinned3Word, Bool.and_eq_true, beq_iff_eq,
          List.cons_append] at hpin
        have hcp := (isCyclic3_append_iff (v :: rest) [yIdx m 0 j]).mp hpin.2
        have hlast_next :
            yLayer (yIdx m 0 j) =
              nextLayer (yLayer ((v :: rest).getLast (List.cons_ne_nil v rest))) :=
          hcp.2.2 (List.cons_ne_nil v rest) (List.cons_ne_nil _ _)
        rw [yLayer_yIdx] at hlast_next
        have hlast : yLayer ((v :: rest).getLast (List.cons_ne_nil v rest)) = 2 := by
          have := congrArg prevLayer hlast_next
          rw [prevLayer_nextLayer] at this
          exact this.symm
        simp only [isPinned3Word, Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨hpin.1.1, hlast⟩, hcp.1⟩
  · -- (0, 1): `δ(i) • (p * y_{2, j})`
    simp only [lambdaOp, rhoOp, ncCoeff_smul, ncCoeff_mul_ncVar] at hw
    cases w with
    | nil => simp [isAligned3Word]
    | cons v rest =>
        have hne : v :: rest ≠ [] := List.cons_ne_nil v rest
        dsimp only at hw
        split_ifs at hw with h2
        · have hnz : ncCoeff (v :: rest).dropLast p ≠ 0 := fun h => hw (by simp [h])
          have hpin := hp _ hnz
          have hdl_ne : (v :: rest).dropLast ≠ [] := by
            intro he; rw [he] at hnz; exact hnz hconst_p
          have hdecomp : (v :: rest).dropLast ++ [yIdx m 2 j] = v :: rest := by
            rw [← h2, List.dropLast_append_getLast hne]
          have hpin2 : isPinned3Word 0 2 ((v :: rest).dropLast ++ [yIdx m 2 j]) = true := by
            rw [isPinned3Word_append_of_ne_nil hdl_ne (List.cons_ne_nil _ _)]
            refine ⟨1, hpin, ?_⟩
            simp [isPinned3Word, isCyclic3, nextLayer]
          rw [hdecomp] at hpin2
          simp [isAligned3Word, hpin2]
        · simp at hw
  · -- (0, 2): `δ(i) • (δ(j) • p)`
    simp only [lambdaOp, rhoOp, ncCoeff_smul] at hw
    have hnz : ncCoeff w p ≠ 0 := fun h => hw (by simp [h])
    have hpin := hp w hnz
    simp [isAligned3Word, isPinTypeWord] at hpin ⊢
    exact Or.inr hpin
  · -- (1, 0): `y_{0, i} * (p ÷_R y_{0, j})`
    simp only [lambdaOp, rhoOp, ncCoeff_ncVar_mul, ncCoeff_divRight] at hw
    cases w with
    | nil => simp at hw
    | cons v rest =>
        by_cases hv : v = yIdx m 0 i
        · simp only [hv, ↓reduceIte] at hw
          have hpin := hp _ hw
          cases rest with
          | nil =>
              simp only [isPinTypeWord, isPinned3Word, List.nil_append, Bool.and_eq_true,
                beq_iff_eq, yLayer_yIdx] at hpin
              exact absurd hpin.1.1 (by decide)
          | cons u tl =>
              simp only [isPinTypeWord, isPinned3Word, List.cons_append, Bool.and_eq_true,
                beq_iff_eq] at hpin
              have hcp := (isCyclic3_append_iff (u :: tl) [yIdx m 0 j]).mp hpin.2
              have hfirst : yLayer u = 1 := hpin.1.1
              have hlast_next :
                  yLayer (yIdx m 0 j) =
                    nextLayer (yLayer ((u :: tl).getLast (List.cons_ne_nil u tl))) :=
                hcp.2.2 (List.cons_ne_nil u tl) (List.cons_ne_nil _ _)
              rw [yLayer_yIdx] at hlast_next
              have hlast : yLayer ((u :: tl).getLast (List.cons_ne_nil u tl)) = 2 := by
                have := congrArg prevLayer hlast_next
                rw [prevLayer_nextLayer] at this
                exact this.symm
              have hpin_u : isPinned3Word 1 2 (u :: tl) = true := by
                simp only [isPinned3Word, Bool.and_eq_true, beq_iff_eq]
                exact ⟨⟨hfirst, hlast⟩, hcp.1⟩
              have hpin_all : isPinned3Word 0 2 ([yIdx m 0 i] ++ (u :: tl)) = true := by
                rw [isPinned3Word_append_of_ne_nil (List.cons_ne_nil _ _) (List.cons_ne_nil u tl)]
                exact ⟨0, by simp [isPinned3Word, isCyclic3], hpin_u⟩
              simp only [isAligned3Word, hv, List.isEmpty_cons, Bool.false_or]
              exact hpin_all
        · simp [hv] at hw
  · -- (1, 1): `y_{0, i} * (p * y_{2, j})`
    simp only [lambdaOp, rhoOp, ncCoeff_ncVar_mul, ncCoeff_mul_ncVar] at hw
    cases w with
    | nil => simp at hw
    | cons v rest =>
        by_cases hv : v = yIdx m 0 i
        · simp only [hv, ↓reduceIte] at hw
          cases rest with
          | nil => simp at hw
          | cons u tl =>
              have hne : u :: tl ≠ [] := List.cons_ne_nil u tl
              dsimp only at hw
              split_ifs at hw with h2
              · have hpin := hp _ hw
                have hdl_ne : (u :: tl).dropLast ≠ [] := by
                  intro he; rw [he] at hw; exact hw hconst_p
                have hpin_r : isPinned3Word 1 2 (u :: tl) = true := by
                  rw [← List.dropLast_append_getLast hne, h2,
                    isPinned3Word_append_of_ne_nil hdl_ne (List.cons_ne_nil _ _)]
                  exact ⟨1, hpin, by simp [isPinned3Word, isCyclic3, nextLayer]⟩
                have hpin_all : isPinned3Word 0 2 ([yIdx m 0 i] ++ (u :: tl)) = true := by
                  rw [isPinned3Word_append_of_ne_nil (List.cons_ne_nil _ _) hne]
                  exact ⟨0, by simp [isPinned3Word, isCyclic3], hpin_r⟩
                simp only [isAligned3Word, hv, List.isEmpty_cons, Bool.false_or]
                exact hpin_all
              · simp at hw
        · simp [hv] at hw
  · -- (1, 2): `y_{0, i} * (δ(j) • p)`
    simp only [lambdaOp, rhoOp, ncCoeff_ncVar_mul, ncCoeff_smul] at hw
    cases w with
    | nil => simp at hw
    | cons v rest =>
        by_cases hv : v = yIdx m 0 i
        · simp only [hv, ↓reduceIte] at hw
          have hnz : ncCoeff rest p ≠ 0 := fun h => hw (by simp [h])
          have hpin := hp rest hnz
          have hrest_ne : rest ≠ [] := by intro he; rw [he] at hnz; exact hnz hconst_p
          have hpin_all : isPinned3Word 0 2 ([yIdx m 0 i] ++ rest) = true := by
            rw [isPinned3Word_append_of_ne_nil (List.cons_ne_nil _ _) hrest_ne]
            exact ⟨0, by simp [isPinned3Word, isCyclic3], hpin⟩
          simp only [isAligned3Word, hv, List.isEmpty_cons, Bool.false_or]
          exact hpin_all
        · simp [hv] at hw
  · -- (2, 0): `y_{2, i} ÷_L (p ÷_R y_{0, j})`
    simp only [lambdaOp, rhoOp, ncCoeff_divLeft, ncCoeff_divRight] at hw
    have hpin := hp _ hw
    cases w with
    | nil => simp [isAligned3Word]
    | cons v rest =>
        simp only [isAligned3Word, List.isEmpty_cons, Bool.false_or]
        simp only [isPinTypeWord, isPinned3Word, List.cons_append, Bool.and_eq_true,
          beq_iff_eq] at hpin
        have hcp0 := (isCyclic3_append_iff (yIdx m 2 i :: v :: rest) [yIdx m 0 j]).mp hpin.2
        have hfirst : yLayer v = 0 := by
          have hc := hcp0.1
          simp only [isCyclic3, Bool.and_eq_true, beq_iff_eq, yLayer_yIdx, nextLayer] at hc
          exact hc.1
        have hcv : isCyclic3 (v :: rest) = true := by
          have hc := hcp0.1
          simp only [isCyclic3, Bool.and_eq_true] at hc
          exact hc.2
        have hlast_next :
            yLayer (yIdx m 0 j) =
              nextLayer (yLayer ((v :: rest).getLast (List.cons_ne_nil v rest))) := by
          have := hcp0.2.2 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          simpa [List.getLast_cons (List.cons_ne_nil v rest)] using this
        rw [yLayer_yIdx] at hlast_next
        have hlast : yLayer ((v :: rest).getLast (List.cons_ne_nil v rest)) = 2 := by
          have := congrArg prevLayer hlast_next
          rw [prevLayer_nextLayer] at this
          exact this.symm
        simp only [isPinned3Word, Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨hfirst, hlast⟩, hcv⟩
  · -- (2, 1): `y_{2, i} ÷_L (p * y_{2, j})`
    simp only [lambdaOp, rhoOp, ncCoeff_divLeft, ncCoeff_mul_ncVar] at hw
    have hne : yIdx m 2 i :: w ≠ [] := List.cons_ne_nil _ _
    cases w with
    | nil => simp [isAligned3Word]
    | cons v rest =>
        have hne2 : v :: rest ≠ [] := List.cons_ne_nil v rest
        split_ifs at hw with h2
        · have hlast : (v :: rest).getLast hne2 = yIdx m 2 j := by
            simpa [List.getLast_cons hne2] using h2
          have hpin := hp _ hw
          have hdl_cons :
              (yIdx m 2 i :: v :: rest).dropLast = yIdx m 2 i :: (v :: rest).dropLast := rfl
          rw [hdl_cons] at hpin
          cases hdl : (v :: rest).dropLast with
          | nil =>
              rw [hdl] at hpin
              simp only [isPinTypeWord, isPinned3Word, Bool.and_eq_true, beq_iff_eq,
                List.getLast_singleton, yLayer_yIdx] at hpin
              exact absurd hpin.1.2 (by decide)
          | cons u tl =>
              rw [hdl] at hpin
              simp only [isPinTypeWord, isPinned3Word, isCyclic3, Bool.and_eq_true, beq_iff_eq,
                yLayer_yIdx, nextLayer, List.getLast_cons (List.cons_ne_nil u tl)] at hpin
              have hpin_dl : isPinned3Word 0 1 (u :: tl) = true := by
                simp only [isPinned3Word, Bool.and_eq_true, beq_iff_eq]
                exact ⟨⟨hpin.2.1, hpin.1.2⟩, hpin.2.2⟩
              have hpin_all : isPinned3Word 0 2 (v :: rest) = true := by
                rw [← List.dropLast_append_getLast hne2, hdl, hlast,
                  isPinned3Word_append_of_ne_nil (List.cons_ne_nil u tl) (List.cons_ne_nil _ _)]
                exact ⟨1, hpin_dl, by simp [isPinned3Word, isCyclic3, nextLayer]⟩
              simp [isAligned3Word, hpin_all]
        · simp at hw
  · -- (2, 2): `y_{2, i} ÷_L (δ(j) • p)`
    simp only [lambdaOp, rhoOp, ncCoeff_divLeft, ncCoeff_smul] at hw
    have hnz : ncCoeff (yIdx m 2 i :: w) p ≠ 0 := fun h => hw (by simp [h])
    have hpin := hp _ hnz
    cases w with
    | nil => simp [isAligned3Word]
    | cons v rest =>
        simp only [isAligned3Word, List.isEmpty_cons, Bool.false_or]
        simp only [isPinTypeWord, isPinned3Word, isCyclic3, Bool.and_eq_true, beq_iff_eq,
          yLayer_yIdx, nextLayer, List.getLast_cons (List.cons_ne_nil v rest)] at hpin
        simp only [isPinned3Word, Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨hpin.2.1, hpin.1.2⟩, hpin.2.2⟩

/-! ## Section 4: Repaired 10-Wire `Lemma 9` (`deltaPin`, `PinnedCircuit3`, `[CILM18-E1]`) -/

/-- Exact projection `Δ_t(f)` retaining only monomials in pinning class `t : PinType`
(either `.empty` or `.span a b`), over any `[Semiring F]`. -/
noncomputable def deltaPin {F : Type*} [Semiring F] {m : Nat}
    (t : PinType) (f : NCPoly F (3 * m)) : NCPoly F (3 * m) :=
  MonoidAlgebra.ofCoeff (f.coeff.filter (fun u => isPinTypeWord t (FreeMonoid.toList u) = true))

/-- Word coefficient of `deltaPin t f`. -/
@[simp] theorem ncCoeff_deltaPin {F : Type*} [Semiring F] {m : Nat}
    (t : PinType) (f : NCPoly F (3 * m)) (w : List (Fin (3 * m))) :
    ncCoeff w (deltaPin t f) = if isPinTypeWord t w = true then ncCoeff w f else 0 := by
  by_cases h : isPinTypeWord t w = true <;> simp [ncCoeff, deltaPin, h]

/-- `deltaPin t f` is 3-pinned of type `t`. -/
theorem deltaPin_isPinned3 {F : Type*} [Semiring F] {m : Nat}
    (t : PinType) (f : NCPoly F (3 * m)) : IsPinned3Poly t (deltaPin t f) := by
  intro w hw
  rw [ncCoeff_deltaPin] at hw
  by_contra hne
  simp [hne] at hw

/-- `deltaPin t` preserves `0`. -/
@[simp] theorem deltaPin_zero {F : Type*} [Semiring F] {m : Nat} (t : PinType) :
    deltaPin t (0 : NCPoly F (3 * m)) = 0 := by
  apply ncCoeff_ext; intro w; simp

/-- `deltaPin t` preserves addition. -/
@[simp] theorem deltaPin_add {F : Type*} [Semiring F] {m : Nat}
    (t : PinType) (f g : NCPoly F (3 * m)) :
    deltaPin t (f + g) = deltaPin t f + deltaPin t g := by
  apply ncCoeff_ext; intro w
  by_cases h : isPinTypeWord t w = true <;> simp [h]

/-- `deltaPin` on a scalar constant `ncConst c`. -/
@[simp] theorem deltaPin_ncConst {F : Type*} [Semiring F] {m : Nat}
    (t : PinType) (c : F) :
    deltaPin t (ncConst c : NCPoly F (3 * m)) =
      if t = .empty then ncConst c else 0 := by
  apply ncCoeff_ext; intro w
  cases t with
  | empty =>
      cases w with
      | nil => simp [isPinTypeWord]
      | cons _ _ => simp [isPinTypeWord]
  | span a b =>
      cases w with
      | nil => simp [isPinTypeWord, isPinned3Word]
      | cons _ _ => simp [isPinTypeWord]

/-- `deltaPin` on a single variable `ncVar F v`. -/
@[simp] theorem deltaPin_ncVar {F : Type*} [Semiring F] {m : Nat}
    (t : PinType) (v : Fin (3 * m)) :
    deltaPin t (ncVar F v) =
      if t = .span (yLayer v) (yLayer v) then ncVar F v else 0 := by
  apply ncCoeff_ext; intro w
  cases t with
  | empty =>
      cases w with
      | nil => simp [isPinTypeWord]
      | cons _ _ => simp [isPinTypeWord]
  | span a b =>
      by_cases hw : w = [v]
      · subst hw
        have hpin : isPinned3Word a b [v] = true ↔ yLayer v = a ∧ yLayer v = b := by
          simp [isPinned3Word, isCyclic3]
        by_cases h : PinType.span a b = PinType.span (yLayer v) (yLayer v)
        · rcases PinType.span.inj h with ⟨rfl, rfl⟩
          simp [isPinTypeWord, hpin]
        · have hne : ¬ (yLayer v = a ∧ yLayer v = b) := by
            rintro ⟨rfl, rfl⟩; exact h rfl
          simp [isPinTypeWord, h, hpin, hne]
      · by_cases h : PinType.span a b = PinType.span (yLayer v) (yLayer v) <;>
          simp [hw, h]

/-- Every 3-aligned polynomial splits as `Δ_ε(f) + Δ_{0, 2}(f)`. -/
theorem isAligned3Poly_eq_deltaPin_add {F : Type*} [Semiring F] {m : Nat}
    {f : NCPoly F (3 * m)} (hf : IsAligned3Poly f) :
    deltaPin .empty f + deltaPin (.span 0 2) f = f := by
  apply ncCoeff_ext; intro w
  cases w with
  | nil => simp [isPinTypeWord, isPinned3Word]
  | cons v rest =>
      simp only [ncCoeff_add, ncCoeff_deltaPin, isPinTypeWord, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, zero_add]
      by_cases hpin : isPinned3Word 0 2 (v :: rest) = true
      · simp [hpin]
      · simp only [hpin]
        symm
        by_contra hne
        have hal := hf (v :: rest) hne
        simp [isAligned3Word, hpin] at hal

/-- **Repaired `Lemma 9` Empty-Word Product Identity:** `Δ_ε(u * v) = Δ_ε(u) * Δ_ε(v)`. -/
theorem deltaPin_mul_empty {F : Type*} [Semiring F] {m : Nat}
    (u v : NCPoly F (3 * m)) :
    deltaPin .empty (u * v) = deltaPin .empty u * deltaPin .empty v := by
  apply ncCoeff_ext; intro w
  cases w with
  | nil =>
      simp [isPinTypeWord, ncCoeff_mul]
  | cons a rest =>
      simp only [ncCoeff_deltaPin, isPinTypeWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      symm
      rw [ncCoeff_mul]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk0 : k.val = 0
      · simp [hk0, isPinTypeWord]
      · have hne : ((a :: rest).take k.val).isEmpty = false := by
          cases htk : k.val with
          | zero => exact absurd htk hk0
          | succ j => simp
        simp [isPinTypeWord, hne]

/-- **Repaired 10-Wire `Lemma 9` Span Product Identity (`[CILM18-E1]` Repair):**
Over ANY `[Semiring F]` (all characteristics `0, 2, 3, 5, p`),
`Δ_{a, b}(u * v) = Δ_ε(u) Δ_{a, b}(v) + Δ_{a, b}(u) Δ_ε(v) + ∑_t Δ_{a, t}(u) Δ_{t+1, b}(v)`. -/
theorem deltaPin_mul_span {F : Type*} [Semiring F] {m : Nat}
    (a b : Fin 3) (u v : NCPoly F (3 * m)) :
    deltaPin (.span a b) (u * v) =
      deltaPin .empty u * deltaPin (.span a b) v +
        deltaPin (.span a b) u * deltaPin .empty v +
        ∑ t : Fin 3, deltaPin (.span a t) u * deltaPin (.span (nextLayer t) b) v := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_deltaPin, ncCoeff_add, ncCoeff_add, ncCoeff_sum]
  by_cases hpin : isPinned3Word a b w = true
  · simp only [isPinTypeWord, hpin, ↓reduceIte]
    cases w with
    | nil => simp [isPinned3Word] at hpin
    | cons x xs =>
        -- Split `∑_{k=0}^{L+1}` into `k = 0`, `k = L + 1`, and `1 ≤ k ≤ L`
        rw [ncCoeff_mul, Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.take_zero, List.drop_zero, List.length_cons]
        rw [Fin.sum_univ_castSucc]
        have hterm0 :
            ncCoeff [] u * ncCoeff (x :: xs) v =
              ncCoeff (x :: xs) (deltaPin .empty u * deltaPin (.span a b) v) := by
          rw [ncCoeff_mul, Fin.sum_univ_succ]
          have hzero :
              (∑ i : Fin (x :: xs).length,
                  ncCoeff ((x :: xs).take i.succ.val) (deltaPin .empty u) *
                    ncCoeff ((x :: xs).drop i.succ.val) (deltaPin (.span a b) v)) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            simp [ncCoeff_deltaPin, isPinTypeWord]
          rw [hzero, add_zero]
          simp only [Fin.val_zero, List.take_zero, List.drop_zero, ncCoeff_deltaPin, isPinTypeWord,
            List.isEmpty_nil, ↓reduceIte, hpin]
        have htermL :
            ncCoeff ((x :: xs).take (Fin.last xs.length).succ.val) u *
              ncCoeff ((x :: xs).drop (Fin.last xs.length).succ.val) v =
              ncCoeff (x :: xs) (deltaPin (.span a b) u * deltaPin .empty v) := by
          have hlt : (Fin.last xs.length).succ.val = (x :: xs).length := by simp
          rw [hlt, List.take_length, List.drop_length]
          rw [ncCoeff_mul, Fin.sum_univ_castSucc]
          have hzero :
              (∑ i : Fin (x :: xs).length,
                  ncCoeff ((x :: xs).take i.castSucc.val) (deltaPin (.span a b) u) *
                    ncCoeff ((x :: xs).drop i.castSucc.val) (deltaPin .empty v)) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have hne : ((x :: xs).drop i.val).isEmpty = false := by
              rw [List.isEmpty_eq_false_iff_exists_mem]
              have hlen : 0 < ((x :: xs).drop i.val).length := by
                rw [List.length_drop]; omega
              rcases List.exists_mem_of_length_pos hlen with ⟨z, hz⟩
              exact ⟨z, hz⟩
            simp [ncCoeff_deltaPin, isPinTypeWord, hne]
          rw [hzero, zero_add]
          simp [Fin.val_last, ncCoeff_deltaPin, isPinTypeWord, hpin]
        have hmid :
            (∑ i : Fin xs.length,
                ncCoeff ((x :: xs).take i.castSucc.succ.val) u *
                  ncCoeff ((x :: xs).drop i.castSucc.succ.val) v) =
              ∑ t : Fin 3,
                ncCoeff (x :: xs) (deltaPin (.span a t) u * deltaPin (.span (nextLayer t) b) v) := by
          have hinner : ∀ t : Fin 3,
              ncCoeff (x :: xs) (deltaPin (.span a t) u * deltaPin (.span (nextLayer t) b) v) =
                ∑ i : Fin xs.length,
                  if isPinned3Word a t ((x :: xs).take (i.val + 1)) = true ∧
                      isPinned3Word (nextLayer t) b ((x :: xs).drop (i.val + 1)) = true then
                    ncCoeff ((x :: xs).take (i.val + 1)) u * ncCoeff ((x :: xs).drop (i.val + 1)) v
                  else 0 := by
            intro t
            rw [ncCoeff_mul, Fin.sum_univ_succ]
            have hfirst0 :
                ncCoeff ((x :: xs).take (0 : Fin ((x :: xs).length + 1)).val) (deltaPin (.span a t) u) *
                  ncCoeff ((x :: xs).drop (0 : Fin ((x :: xs).length + 1)).val)
                    (deltaPin (.span (nextLayer t) b) v) = 0 := by
              simp [ncCoeff_deltaPin, isPinTypeWord, isPinned3Word]
            rw [hfirst0, zero_add]
            simp only [List.length_cons]
            rw [Fin.sum_univ_castSucc]
            have hlast0 :
                ncCoeff ((x :: xs).take (Fin.last xs.length).succ.val) (deltaPin (.span a t) u) *
                  ncCoeff ((x :: xs).drop (Fin.last xs.length).succ.val)
                    (deltaPin (.span (nextLayer t) b) v) = 0 := by
              have hlt : (Fin.last xs.length).succ.val = (x :: xs).length := by simp
              rw [hlt, List.drop_length]
              simp [ncCoeff_deltaPin, isPinTypeWord, isPinned3Word]
            rw [hlast0, add_zero]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Fin.val_succ, Fin.val_castSucc, ncCoeff_deltaPin, isPinTypeWord]
            split_ifs <;> simp_all
          simp_rw [hinner]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Fin.val_succ, Fin.val_castSucc]
          have hu_ne : (x :: xs).take (i.val + 1) ≠ [] := by simp
          have hv_ne : (x :: xs).drop (i.val + 1) ≠ [] := by
            intro he
            have hl := congrArg List.length he
            rw [List.length_drop, List.length_nil] at hl
            simp only [List.length_cons] at hl
            omega
          have happ : (x :: xs).take (i.val + 1) ++ (x :: xs).drop (i.val + 1) = x :: xs :=
            List.take_append_drop _ _
          have hpin_app : isPinned3Word a b ((x :: xs).take (i.val + 1) ++ (x :: xs).drop (i.val + 1)) = true := by
            rw [happ]; exact hpin
          obtain ⟨t₀, ht1, ht2⟩ := (isPinned3Word_append_of_ne_nil hu_ne hv_ne).mp hpin_app
          symm
          rw [Finset.sum_eq_single t₀]
          · simp only [ht1, ht2, and_self, ↓reduceIte]
          · intro t _ hne
            have hnot : ¬ (isPinned3Word a t ((x :: xs).take (i.val + 1)) = true ∧
                isPinned3Word (nextLayer t) b ((x :: xs).drop (i.val + 1)) = true) := by
              rintro ⟨h1, _⟩
              apply hne
              cases htk : (x :: xs).take (i.val + 1) with
              | nil => exact absurd htk hu_ne
              | cons z zs =>
                  rw [htk] at h1 ht1
                  simp only [isPinned3Word, Bool.and_eq_true, beq_iff_eq] at h1 ht1
                  exact h1.1.2.symm.trans ht1.1.2
            simp only [hnot, ↓reduceIte]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hterm0, hmid, htermL]
        rw [add_assoc, add_comm (ncCoeff (x :: xs) (deltaPin (.span a b) u * deltaPin .empty v)),
          ← add_assoc]
  · -- `w` is NOT `(a, b)`-pinned: every term on the RHS vanishes on `w`!
    simp only [isPinTypeWord, hpin]
    have h1 : ncCoeff w (deltaPin .empty u * deltaPin (.span a b) v) = 0 := by
      rw [ncCoeff_mul]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk0 : k.val = 0
      · simp [hk0, ncCoeff_deltaPin, isPinTypeWord, hpin]
      · have hne : (w.take k.val).isEmpty = false := by
          have hklt : k.val < w.length + 1 := k.isLt
          cases w with
          | nil => simp only [List.length_nil] at hklt; omega
          | cons y ys =>
              cases hk : k.val with
              | zero => exact absurd hk hk0
              | succ j => simp
        simp [ncCoeff_deltaPin, isPinTypeWord, hne]
    have h2 : ncCoeff w (deltaPin (.span a b) u * deltaPin .empty v) = 0 := by
      rw [ncCoeff_mul]
      apply Finset.sum_eq_zero; intro k _
      by_cases hkL : k.val = w.length
      · simp [hkL, ncCoeff_deltaPin, isPinTypeWord, hpin]
      · have hne : (w.drop k.val).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff_exists_mem]
          have hlen : 0 < (w.drop k.val).length := by rw [List.length_drop]; omega
          rcases List.exists_mem_of_length_pos hlen with ⟨z, hz⟩
          exact ⟨z, hz⟩
        simp [ncCoeff_deltaPin, isPinTypeWord, hne]
    have h3 :
        (∑ t : Fin 3,
            ncCoeff w (deltaPin (.span a t) u * deltaPin (.span (nextLayer t) b) v)) = 0 := by
      apply Finset.sum_eq_zero; intro t _
      rw [ncCoeff_mul]
      apply Finset.sum_eq_zero; intro k _
      by_cases hL : isPinned3Word a t (w.take k.val) = true
      · by_cases hR : isPinned3Word (nextLayer t) b (w.drop k.val) = true
        · exfalso
          have hu_ne : w.take k.val ≠ [] := by
            intro he; rw [he] at hL; simp [isPinned3Word] at hL
          have hv_ne : w.drop k.val ≠ [] := by
            intro he; rw [he] at hR; simp [isPinned3Word] at hR
          have hp := (isPinned3Word_append_of_ne_nil hu_ne hv_ne).mpr ⟨t, hL, hR⟩
          rw [List.take_append_drop] at hp
          exact hpin hp
        · simp [ncCoeff_deltaPin, isPinTypeWord, hR]
      · simp [ncCoeff_deltaPin, isPinTypeWord, hL]
    rw [h1, h2, h3, add_zero, add_zero]
    simp

/-- The paper's published 9-wire `Lemma 9` product RHS (`∑_t Δ_{a,t}(u) * Δ_{t+1,b}(v)`), which
omits the scalar empty-word cross-terms `Δ_ε(u) Δ_{a,b}(v) + Δ_{a,b}(u) Δ_ε(v)`. -/
noncomputable def paperLemma9NineWireRHS {F : Type*} [Semiring F] {m : Nat}
    (a b : Fin 3) (u v : NCPoly F (3 * m)) : NCPoly F (3 * m) :=
  ∑ t : Fin 3, deltaPin (.span a t) u * deltaPin (.span (nextLayer t) b) v

/-- **Counterexample `[CILM18-E1]` (`cilm18_E1_lemma9_nine_wire_counterexample`):**
Over EVERY nontrivial semiring `F` (every field of characteristic `0, 2, 3, 5, p`) and every
`m ≥ 1`, on `u = 1 + y_{0, 0}` and `v = y_{0, 0} y_{1, 0} y_{2, 0}`, the published 9-wire
formula `paperLemma9NineWireRHS 0 2 u v` gives coefficient `0` on `y_{0,0} y_{1,0} y_{2,0}`,
whereas the true projection `Δ_{0, 2}(u * v)` has coefficient `1 ≠ 0`! -/
theorem cilm18_E1_lemma9_nine_wire_counterexample {F : Type*} [Semiring F] [Nontrivial F]
    {m : Nat} (hm : 0 < m) :
    let z0 : Fin m := ⟨0, hm⟩
    let u : NCPoly F (3 * m) := ncConst 1 + ncVar F (yIdx m 0 z0)
    let v : NCPoly F (3 * m) :=
      ncVar F (yIdx m 0 z0) * ncVar F (yIdx m 1 z0) * ncVar F (yIdx m 2 z0)
    let w : List (Fin (3 * m)) := [yIdx m 0 z0, yIdx m 1 z0, yIdx m 2 z0]
    ncCoeff w (deltaPin (.span 0 2) (u * v)) = 1 ∧
      ncCoeff w (paperLemma9NineWireRHS 0 2 u v) = 0 ∧
      deltaPin (.span 0 2) (u * v) ≠ paperLemma9NineWireRHS 0 2 u v := by
  intro z0 u v w
  have hv_mon : v = ncMonomial w 1 := by
    simp only [v, w, ncVar, ncMonomial_mul_ncMonomial, one_mul, List.cons_append, List.nil_append]
  have hw_pin : isPinned3Word 0 2 w = true := by
    simp [w, isPinned3Word, isCyclic3, nextLayer]
  have hu_span : ∀ t : Fin 3,
      deltaPin (.span 0 t) u = if t = 0 then ncVar F (yIdx m 0 z0) else 0 := by
    intro t
    simp only [u, deltaPin_add, deltaPin_ncConst, reduceCtorEq, ↓reduceIte, zero_add,
      deltaPin_ncVar, yLayer_yIdx]
    by_cases ht : t = 0
    · subst ht; simp
    · have hne : PinType.span 0 t ≠ PinType.span 0 0 := fun h => ht (PinType.span.inj h).2
      simp [ht, hne]
  have hv_span1 : deltaPin (.span 1 2) v = 0 := by
    apply ncCoeff_ext; intro w'
    rw [ncCoeff_deltaPin, hv_mon, ncCoeff_ncMonomial]
    by_cases he : w = w'
    · subst he
      simp [isPinTypeWord, isPinned3Word, w]
    · simp [he]
  have hrhs_zero : paperLemma9NineWireRHS 0 2 u v = 0 := by
    unfold paperLemma9NineWireRHS
    rw [Fin.sum_univ_three]
    simp [hu_span, nextLayer, hv_span1]
  have hlhs_one : ncCoeff w (deltaPin (.span 0 2) (u * v)) = 1 := by
    rw [deltaPin_mul_span, show (∑ t : Fin 3,
        deltaPin (.span 0 t) u * deltaPin (.span (nextLayer t) 2) v) =
        paperLemma9NineWireRHS 0 2 u v from rfl, hrhs_zero, add_zero]
    have hu0 : deltaPin .empty u = ncConst 1 := by
      simp [u, deltaPin_add, deltaPin_ncConst, deltaPin_ncVar]
    have hu02 : deltaPin (.span 0 2) u = 0 := by
      simpa using hu_span 2
    have hv02 : deltaPin (.span 0 2) v = ncMonomial w 1 := by
      apply ncCoeff_ext; intro w'
      rw [ncCoeff_deltaPin, hv_mon, ncCoeff_ncMonomial]
      by_cases he : w = w'
      · subst he; simp [isPinTypeWord, hw_pin]
      · simp [he]
    rw [hu0, hu02, zero_mul, add_zero, hv02]
    change ncCoeff w (ncMonomial [] (1 : F) * ncMonomial w 1) = 1
    rw [ncMonomial_mul_ncMonomial, List.nil_append, one_mul, ncCoeff_ncMonomial]
    simp
  refine ⟨hlhs_one, by simp [hrhs_zero], ?_⟩
  intro heq
  have h01 : (1 : F) = 0 := by
    rw [← hlhs_one, heq, hrhs_zero, ncCoeff_zero]
  exact one_ne_zero h01

/-! ### Reusable Acyclic DAG Tape (`NCTape`) and Typed 10-Wire `PinnedCircuit3` -/

/-- A topologically ordered acyclic tape of `NCGate`s (without designated output), supporting
O(1) wire-preserving gate appending (`push`) for clean constructive circuit compilers. -/
structure NCTape (F : Type*) (n : Nat) : Type _ where
  /- Number of gates currently on the tape. -/
  size : Nat
  /- Gate at each topological index `v : Fin size`. -/
  gate : (v : Fin size) → NCGate F n v.val

/-- Evaluate gate `k` of an `NCTape` by structural recursion on `k : Nat`. -/
noncomputable def NCTape.evalGateAux {F : Type*} [Semiring F] {n : Nat}
    (T : NCTape F n) : (k : Nat) → (hk : k < T.size) → NCPoly F n
  | k, hk =>
      match T.gate ⟨k, hk⟩ with
      | .const c => ncConst c
      | .var i => ncVar F i
      | .add a b =>
          T.evalGateAux a.val (Nat.lt_trans a.isLt hk) +
            T.evalGateAux b.val (Nat.lt_trans b.isLt hk)
      | .mul a b =>
          T.evalGateAux a.val (Nat.lt_trans a.isLt hk) *
            T.evalGateAux b.val (Nat.lt_trans b.isLt hk)

/-- The non-commutative polynomial computed at gate `v` of `T`. -/
noncomputable def NCTape.evalGate {F : Type*} [Semiring F] {n : Nat}
    (T : NCTape F n) (v : Fin T.size) : NCPoly F n :=
  T.evalGateAux v.val v.isLt

/-- Cast wire index bound of an `NCGate` across an equality `k₁ = k₂`. -/
def ncGateCast {F : Type*} {n k₁ k₂ : Nat} (h : k₁ = k₂) : NCGate F n k₁ → NCGate F n k₂
  | .const c => .const c
  | .var i => .var i
  | .add a b => .add (a.cast h) (b.cast h)
  | .mul a b => .mul (a.cast h) (b.cast h)

/-- `ncGateCast rfl g = g`. -/
@[simp] theorem ncGateCast_rfl {F : Type*} {n k : Nat} (g : NCGate F n k) :
    ncGateCast rfl g = g := by
  cases g <;> rfl

/-- Append one new gate `g` to an `NCTape`. -/
def NCTape.push {F : Type*} {n : Nat} (T : NCTape F n) (g : NCGate F n T.size) : NCTape F n where
  size := T.size + 1
  gate v :=
    if h : v.val < T.size then
      T.gate ⟨v.val, h⟩
    else
      ncGateCast (show T.size = v.val by omega) g

/-- `NCTape.push` increments size by `1`. -/
@[simp] theorem NCTape.push_size {F : Type*} {n : Nat} (T : NCTape F n) (g : NCGate F n T.size) :
    (T.push g).size = T.size + 1 := rfl

/-- Unfolding equation for `NCTape.evalGateAux` at any tape `T`. -/
private theorem NCTape.evalGateAux_unfold {F : Type*} [Semiring F] {n : Nat}
    (T : NCTape F n) (k : Nat) (hk : k < T.size) :
    T.evalGateAux k hk =
      match T.gate ⟨k, hk⟩ with
      | .const c => ncConst c
      | .var i => ncVar F i
      | .add a b =>
          T.evalGateAux a.val (Nat.lt_trans a.isLt hk) +
            T.evalGateAux b.val (Nat.lt_trans b.isLt hk)
      | .mul a b =>
          T.evalGateAux a.val (Nat.lt_trans a.isLt hk) *
            T.evalGateAux b.val (Nat.lt_trans b.isLt hk) := by
  rw [evalGateAux]

/-- `NCTape.push` preserves the polynomial evaluated at every earlier gate `v : Fin T.size`. -/
theorem NCTape.push_evalGate_castSucc {F : Type*} [Semiring F] {n : Nat}
    (T : NCTape F n) (g : NCGate F n T.size) (v : Fin T.size) :
    (T.push g).evalGate v.castSucc = T.evalGate v := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
      unfold evalGate
      change (T.push g).evalGateAux k (Nat.lt_succ_of_lt hk) = T.evalGateAux k hk
      rw [NCTape.evalGateAux_unfold (T.push g) k (Nat.lt_succ_of_lt hk),
        NCTape.evalGateAux_unfold T k hk]
      have hgate : (T.push g).gate ⟨k, Nat.lt_succ_of_lt hk⟩ = T.gate ⟨k, hk⟩ := by
        simp [push, hk]
      rw [hgate]
      cases T.gate ⟨k, hk⟩ with
      | const c => rfl
      | var i => rfl
      | add a b =>
          exact congrArg₂ (· + ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
          exact congrArg₂ (· * ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))

/-- Evaluation of the newly pushed gate at index `Fin.last T.size`. -/
theorem NCTape.push_evalGate_last {F : Type*} [Semiring F] {n : Nat}
    (T : NCTape F n) (g : NCGate F n T.size) :
    (T.push g).evalGate (Fin.last T.size) =
      match g with
      | .const c => ncConst c
      | .var i => ncVar F i
      | .add a b => T.evalGate a + T.evalGate b
      | .mul a b => T.evalGate a * T.evalGate b := by
  unfold evalGate
  change (T.push g).evalGateAux T.size (Nat.lt_succ_self T.size) = _
  rw [NCTape.evalGateAux_unfold (T.push g) T.size (Nat.lt_succ_self T.size)]
  have hgate : (T.push g).gate ⟨T.size, Nat.lt_succ_self T.size⟩ = g := by
    simp [push]
  rw [hgate]
  cases g with
  | const c => rfl
  | var i => rfl
  | add a b =>
      exact congrArg₂ (· + ·)
        (push_evalGate_castSucc T (.add a b) a)
        (push_evalGate_castSucc T (.add a b) b)
  | mul a b =>
      exact congrArg₂ (· * ·)
        (push_evalGate_castSucc T (.mul a b) a)
        (push_evalGate_castSucc T (.mul a b) b)

/-- Freeze an `NCTape` with a designated output wire `out` into an `NCCircuit`. -/
def NCTape.toCircuit {F : Type*} {n : Nat} (T : NCTape F n) (out : Fin T.size) :
    NCCircuit F n where
  size := T.size
  gate := T.gate
  out := out

/-- Evaluating `(T.toCircuit out).evalGate v` agrees identically with `T.evalGate v`. -/
theorem NCTape.toCircuit_evalGate {F : Type*} [Semiring F] {n : Nat}
    (T : NCTape F n) (out v : Fin T.size) :
    (T.toCircuit out).evalGate v = T.evalGate v := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
      unfold NCCircuit.evalGate NCTape.evalGate
      rw [NCCircuit.evalGateAux]
      conv_rhs => unfold NCTape.evalGateAux
      dsimp only [toCircuit]
      cases T.gate ⟨k, hk⟩ with
      | const c => rfl
      | var i => rfl
      | add a b =>
          exact congrArg₂ (· + ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
          exact congrArg₂ (· * ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))

/-- Evaluating `(T.toCircuit out).evalOut` agrees identically with `T.evalGate out`. -/
theorem NCTape.toCircuit_evalOut {F : Type*} [Semiring F] {n : Nat}
    (T : NCTape F n) (out : Fin T.size) :
    (T.toCircuit out).evalOut = T.evalGate out :=
  T.toCircuit_evalGate out out

/-- A single gate in a typed 10-wire 3-pinned non-commutative circuit at topological index `k`. -/
inductive PinnedGate3 (F : Type*) (m k : Nat) : Type _ where
  /- Constant scalar gate `c · 1` (type `.empty`). -/
  | const (c : F)
  /- Typed zero gate `0` of any pinning type `t : PinType`. -/
  | zero (t : PinType)
  /- Layered input variable `y_{a, j}` (type `.span a a`). -/
  | var (a : Fin 3) (j : Fin m)
  /- Typed addition of two earlier gates of the same type. -/
  | add (t : PinType) (u v : Fin k)
  /- Typed multiplication of two earlier gates with compatible pinning types. -/
  | mul (t : PinType) (u v : Fin k)

/-- Syntactic pinning type of a `PinnedGate3`. -/
def PinnedGate3.pinType {F : Type*} {m k : Nat} : PinnedGate3 F m k → PinType
  | .const _ => .empty
  | .zero t => t
  | .var a _ => .span a a
  | .add t _ _ => t
  | .mul t _ _ => t

/-- A typed 10-wire 3-pinned DAG tape over `3 * m` layered variables, carrying syntactic
well-typedness at every addition and multiplication gate (`PinMulCompat`). -/
structure PinnedTape3 (F : Type*) (m : Nat) : Type _ where
  /- Number of pinned gates. -/
  size : Nat
  /- Gate at each topological index. -/
  gate : (v : Fin size) → PinnedGate3 F m v.val
  /- Every addition gate combines gates of matching type, and every multiplication gate obeys
  `PinMulCompat`. -/
  wellTyped : ∀ v : Fin size,
    match gate v with
    | .const _ => True
    | .zero _ => True
    | .var _ _ => True
    | .add t a b =>
        (gate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩).pinType = t ∧
        (gate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩).pinType = t
    | .mul t a b =>
        PinMulCompat
          (gate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩).pinType
          (gate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩).pinType
          t

/-- Pinning type of gate `v` in a `PinnedTape3`. -/
def PinnedTape3.gtype {F : Type*} {m : Nat} (T : PinnedTape3 F m) (v : Fin T.size) : PinType :=
  (T.gate v).pinType

/-- Evaluate gate `k` of a `PinnedTape3` in `NCPoly F (3 * m)`. -/
noncomputable def PinnedTape3.evalGateAux {F : Type*} [Semiring F] {m : Nat}
    (T : PinnedTape3 F m) : (k : Nat) → (hk : k < T.size) → NCPoly F (3 * m)
  | k, hk =>
      match T.gate ⟨k, hk⟩ with
      | .const c => ncConst c
      | .zero _ => 0
      | .var a j => ncVar F (yIdx m a j)
      | .add _ a b =>
          T.evalGateAux a.val (Nat.lt_trans a.isLt hk) +
            T.evalGateAux b.val (Nat.lt_trans b.isLt hk)
      | .mul _ a b =>
          T.evalGateAux a.val (Nat.lt_trans a.isLt hk) *
            T.evalGateAux b.val (Nat.lt_trans b.isLt hk)

/-- The non-commutative polynomial evaluated at gate `v` of `T : PinnedTape3 F m`. -/
noncomputable def PinnedTape3.evalGate {F : Type*} [Semiring F] {m : Nat}
    (T : PinnedTape3 F m) (v : Fin T.size) : NCPoly F (3 * m) :=
  T.evalGateAux v.val v.isLt

/-- Product of two pinned polynomials with `PinMulCompat t₁ t₂ t` is pinned of type `t`. -/
theorem isPinned3Poly_mul_of_compat {F : Type*} [Semiring F] {m : Nat}
    {t₁ t₂ t : PinType} {f g : NCPoly F (3 * m)}
    (hf : IsPinned3Poly t₁ f) (hg : IsPinned3Poly t₂ g) (hc : PinMulCompat t₁ t₂ t) :
    IsPinned3Poly t (f * g) := by
  intro w hw
  rw [ncCoeff_mul] at hw
  by_contra hnot
  apply hw
  apply Finset.sum_eq_zero; intro k _
  by_cases h1 : ncCoeff (w.take k.val) f = 0
  · simp [h1]
  · by_cases h2 : ncCoeff (w.drop k.val) g = 0
    · simp [h2]
    · exfalso
      have hp1 := hf _ h1
      have hp2 := hg _ h2
      cases t₁ with
      | empty =>
          simp only [PinMulCompat] at hc; subst hc
          simp only [isPinTypeWord, List.isEmpty_iff] at hp1
          have hw_eq : w.drop k.val = w := by
            have := List.take_append_drop k.val w
            rw [hp1, List.nil_append] at this
            exact this
          rw [hw_eq] at hp2
          exact hnot hp2
      | span a b =>
          cases t₂ with
          | empty =>
              simp only [PinMulCompat] at hc; subst hc
              simp only [isPinTypeWord, List.isEmpty_iff] at hp2
              have hw_eq : w.take k.val = w := by
                have := List.take_append_drop k.val w
                rw [hp2, List.append_nil] at this
                exact this
              rw [hw_eq] at hp1
              exact hnot hp1
          | span c d =>
              rcases hc with ⟨rfl, rfl⟩
              have hu_ne : w.take k.val ≠ [] := by
                intro he; rw [he] at hp1; simp [isPinTypeWord, isPinned3Word] at hp1
              have hv_ne : w.drop k.val ≠ [] := by
                intro he; rw [he] at hp2; simp [isPinTypeWord, isPinned3Word] at hp2
              have hp := (isPinned3Word_append_of_ne_nil hu_ne hv_ne).mpr ⟨b, hp1, hp2⟩
              rw [List.take_append_drop] at hp
              exact hnot hp

/-- Every gate `v` of a well-typed `PinnedTape3` computes a 3-pinned polynomial of type `T.gtype v`. -/
theorem PinnedTape3.evalGate_isPinned3 {F : Type*} [Semiring F] {m : Nat}
    (T : PinnedTape3 F m) (v : Fin T.size) :
    IsPinned3Poly (T.gtype v) (T.evalGate v) := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
      have hwt := T.wellTyped ⟨k, hk⟩
      unfold gtype evalGate
      rw [evalGateAux]
      cases hg : T.gate ⟨k, hk⟩ with
      | const c =>
          intro w hw
          rw [ncCoeff_ncConst] at hw
          by_cases he : w = []
          · subst he; simp [PinnedGate3.pinType, isPinTypeWord]
          · simp [he] at hw
      | zero t =>
          intro w hw; simp at hw
      | var a j =>
          intro w hw
          rw [ncCoeff_ncVar] at hw
          by_cases he : w = [yIdx m a j]
          · subst he; simp [PinnedGate3.pinType, isPinTypeWord, isPinned3Word, isCyclic3]
          · simp [he] at hw
      | add t a b =>
          simp only [hg] at hwt
          have ha := ih a.val a.isLt (Nat.lt_trans a.isLt hk)
          have hb := ih b.val b.isLt (Nat.lt_trans b.isLt hk)
          unfold gtype at ha hb
          rw [hwt.1] at ha; rw [hwt.2] at hb
          intro w hw
          rw [ncCoeff_add] at hw
          by_contra hnot
          have h1 : ncCoeff w (T.evalGateAux a.val (Nat.lt_trans a.isLt hk)) = 0 := by
            by_contra h; exact hnot (ha w h)
          have h2 : ncCoeff w (T.evalGateAux b.val (Nat.lt_trans b.isLt hk)) = 0 := by
            by_contra h; exact hnot (hb w h)
          rw [h1, h2, add_zero] at hw
          exact hw rfl
      | mul t a b =>
          simp only [hg] at hwt
          have ha := ih a.val a.isLt (Nat.lt_trans a.isLt hk)
          have hb := ih b.val b.isLt (Nat.lt_trans b.isLt hk)
          exact isPinned3Poly_mul_of_compat ha hb hwt

/-- Cast wire index bound of a `PinnedGate3` across an equality `k₁ = k₂`. -/
def pinnedGate3Cast {F : Type*} {m k₁ k₂ : Nat} (h : k₁ = k₂) :
    PinnedGate3 F m k₁ → PinnedGate3 F m k₂
  | .const c => .const c
  | .zero t => .zero t
  | .var a j => .var a j
  | .add t u v => .add t (u.cast h) (v.cast h)
  | .mul t u v => .mul t (u.cast h) (v.cast h)

/-- `pinnedGate3Cast rfl g = g`. -/
@[simp] theorem pinnedGate3Cast_rfl {F : Type*} {m k : Nat} (g : PinnedGate3 F m k) :
    pinnedGate3Cast rfl g = g := by
  cases g <;> rfl

/-- Append a well-typed gate to a `PinnedTape3`. -/
def PinnedTape3.push {F : Type*} {m : Nat} (T : PinnedTape3 F m)
    (g : PinnedGate3 F m T.size)
    (hg : match g with
      | .const _ => True
      | .zero _ => True
      | .var _ _ => True
      | .add t a b => T.gtype a = t ∧ T.gtype b = t
      | .mul t a b => PinMulCompat (T.gtype a) (T.gtype b) t) : PinnedTape3 F m where
  size := T.size + 1
  gate v :=
    if h : v.val < T.size then T.gate ⟨v.val, h⟩
    else pinnedGate3Cast (show T.size = v.val by omega) g
  wellTyped v := by
    by_cases h : v.val < T.size
    · simp only [h, ↓reduceDIte]
      have hwt := T.wellTyped ⟨v.val, h⟩
      cases hgv : T.gate ⟨v.val, h⟩ with
      | const _ => trivial
      | zero _ => trivial
      | var _ _ => trivial
      | add t a b =>
          simp only [hgv] at hwt
          have ha : a.val < T.size := Nat.lt_trans a.isLt h
          have hb : b.val < T.size := Nat.lt_trans b.isLt h
          simpa [ha, hb] using hwt
      | mul t a b =>
          simp only [hgv] at hwt
          have ha : a.val < T.size := Nat.lt_trans a.isLt h
          have hb : b.val < T.size := Nat.lt_trans b.isLt h
          simpa [ha, hb] using hwt
    · have heq : v.val = T.size := by omega
      rcases v with ⟨k, hk⟩
      dsimp only at heq h
      subst heq
      simp only [lt_self_iff_false, ↓reduceDIte, pinnedGate3Cast_rfl]
      cases g with
      | const _ => trivial
      | zero _ => trivial
      | var _ _ => trivial
      | add t a b => simpa [a.isLt, b.isLt, gtype] using hg
      | mul t a b => simpa [a.isLt, b.isLt, gtype] using hg

/-- `PinnedTape3.push` increments `size` by `1`. -/
@[simp] theorem PinnedTape3.push_size {F : Type*} {m : Nat}
    (T : PinnedTape3 F m) (g : PinnedGate3 F m T.size) (hg) :
    (T.push g hg).size = T.size + 1 := rfl

/-- Pushing a gate preserves `gtype` on all earlier indices. -/
@[simp] theorem PinnedTape3.push_gtype_castSucc {F : Type*} {m : Nat}
    (T : PinnedTape3 F m) (g : PinnedGate3 F m T.size) (hg) (v : Fin T.size) :
    (T.push g hg).gtype v.castSucc = T.gtype v := by
  simp [push, gtype, v.isLt]

/-- `gtype` of the newly pushed gate is `g.pinType`. -/
@[simp] theorem PinnedTape3.push_gtype_last {F : Type*} {m : Nat}
    (T : PinnedTape3 F m) (g : PinnedGate3 F m T.size) (hg) :
    (T.push g hg).gtype (Fin.last T.size) = g.pinType := by
  simp [push, gtype]

/- Helper evaluating a `PinnedGate3` directly against a `PinnedTape3`. -/
private noncomputable def evalPinnedGateOn {F : Type*} [Semiring F] {m : Nat}
    (T : PinnedTape3 F m) : PinnedGate3 F m T.size → NCPoly F (3 * m)
  | .const c => ncConst c
  | .zero _ => 0
  | .var a j => ncVar F (yIdx m a j)
  | .add _ a b => T.evalGate a + T.evalGate b
  | .mul _ a b => T.evalGate a * T.evalGate b

/-- Unfolding equation for `PinnedTape3.evalGateAux` at any tape `T`. -/
private theorem PinnedTape3.evalGateAux_unfold {F : Type*} [Semiring F] {m : Nat}
    (T : PinnedTape3 F m) (k : Nat) (hk : k < T.size) :
    T.evalGateAux k hk =
      match T.gate ⟨k, hk⟩ with
      | .const c => ncConst c
      | .zero _ => 0
      | .var a j => ncVar F (yIdx m a j)
      | .add _ a b =>
          T.evalGateAux a.val (Nat.lt_trans a.isLt hk) +
            T.evalGateAux b.val (Nat.lt_trans b.isLt hk)
      | .mul _ a b =>
          T.evalGateAux a.val (Nat.lt_trans a.isLt hk) *
            T.evalGateAux b.val (Nat.lt_trans b.isLt hk) := by
  rw [evalGateAux]

/-- Pushing a gate preserves `evalGate` on all earlier indices. -/
theorem PinnedTape3.push_evalGate_castSucc {F : Type*} [Semiring F] {m : Nat}
    (T : PinnedTape3 F m) (g : PinnedGate3 F m T.size) (hg) (v : Fin T.size) :
    (T.push g hg).evalGate v.castSucc = T.evalGate v := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
      unfold evalGate
      change (T.push g hg).evalGateAux k (Nat.lt_succ_of_lt hk) = T.evalGateAux k hk
      rw [PinnedTape3.evalGateAux_unfold (T.push g hg) k (Nat.lt_succ_of_lt hk),
        PinnedTape3.evalGateAux_unfold T k hk]
      have hgate : (T.push g hg).gate ⟨k, Nat.lt_succ_of_lt hk⟩ = T.gate ⟨k, hk⟩ := by
        simp [push, hk]
      rw [hgate]
      cases T.gate ⟨k, hk⟩ with
      | const c => rfl
      | zero _ => rfl
      | var a j => rfl
      | add _ a b =>
          exact congrArg₂ (· + ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))
      | mul _ a b =>
          exact congrArg₂ (· * ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))

/-- Evaluation of the newly pushed gate in `PinnedTape3`. -/
theorem PinnedTape3.push_evalGate_last {F : Type*} [Semiring F] {m : Nat}
    (T : PinnedTape3 F m) (g : PinnedGate3 F m T.size) (hg) :
    (T.push g hg).evalGate (Fin.last T.size) = evalPinnedGateOn T g := by
  unfold evalGate
  change (T.push g hg).evalGateAux T.size (Nat.lt_succ_self T.size) = _
  rw [PinnedTape3.evalGateAux_unfold (T.push g hg) T.size (Nat.lt_succ_self T.size)]
  have hgate : (T.push g hg).gate ⟨T.size, Nat.lt_succ_self T.size⟩ = g := by
    simp [push]
  rw [hgate]
  cases g with
  | const c => rfl
  | zero _ => rfl
  | var a j => rfl
  | add _ a b =>
      exact congrArg₂ (· + ·)
        (push_evalGate_castSucc T _ hg a)
        (push_evalGate_castSucc T _ hg b)
  | mul _ a b =>
      exact congrArg₂ (· * ·)
        (push_evalGate_castSucc T _ hg a)
        (push_evalGate_castSucc T _ hg b)

/-- A 10-wire 3-pinned circuit for a 3-aligned polynomial `f = Δ_ε(f) + Δ_{0, 2}(f)`:
a `PinnedTape3` together with its designated `.empty` and `.span 0 2` output wires. -/
structure PinnedCircuit3 (F : Type*) (m : Nat) : Type _ extends PinnedTape3 F m where
  /- Output wire for the scalar empty-word component `Δ_ε(f)`. -/
  outEmpty : Fin size
  /- Output wire for the nonempty `(0, 2)`-pinned component `Δ_{0, 2}(f)`. -/
  outSpan : Fin size
  /- `outEmpty` has pinning type `.empty`. -/
  outEmpty_type : (gate outEmpty).pinType = .empty
  /- `outSpan` has pinning type `.span 0 2`. -/
  outSpan_type : (gate outSpan).pinType = .span 0 2

/-- Output polynomial of a `PinnedCircuit3`: sum of its `.empty` and `.span 0 2` output wires. -/
noncomputable def PinnedCircuit3.evalOut {F : Type*} [Semiring F] {m : Nat}
    (P : PinnedCircuit3 F m) : NCPoly F (3 * m) :=
  P.evalGate P.outEmpty + P.evalGate P.outSpan

/-- Enumerate the 10 pinning types cleanly as `Fin 10`. -/
def pinTypeOfFin : Fin 10 → PinType
  | ⟨0, _⟩ => .empty
  | ⟨1, _⟩ => .span 0 0
  | ⟨2, _⟩ => .span 0 1
  | ⟨3, _⟩ => .span 0 2
  | ⟨4, _⟩ => .span 1 0
  | ⟨5, _⟩ => .span 1 1
  | ⟨6, _⟩ => .span 1 2
  | ⟨7, _⟩ => .span 2 0
  | ⟨8, _⟩ => .span 2 1
  | ⟨9, _⟩ => .span 2 2

/-- Inverse index `PinType → Fin 10`. -/
def finOfPinType : PinType → Fin 10
  | .empty => ⟨0, by decide⟩
  | .span ⟨0, _⟩ ⟨0, _⟩ => ⟨1, by decide⟩
  | .span ⟨0, _⟩ ⟨1, _⟩ => ⟨2, by decide⟩
  | .span ⟨0, _⟩ ⟨2, _⟩ => ⟨3, by decide⟩
  | .span ⟨1, _⟩ ⟨0, _⟩ => ⟨4, by decide⟩
  | .span ⟨1, _⟩ ⟨1, _⟩ => ⟨5, by decide⟩
  | .span ⟨1, _⟩ ⟨2, _⟩ => ⟨6, by decide⟩
  | .span ⟨2, _⟩ ⟨0, _⟩ => ⟨7, by decide⟩
  | .span ⟨2, _⟩ ⟨1, _⟩ => ⟨8, by decide⟩
  | .span ⟨2, _⟩ ⟨2, _⟩ => ⟨9, by decide⟩

/-- `pinTypeOfFin (finOfPinType t) = t`. -/
@[simp] theorem pinTypeOfFin_finOfPinType (t : PinType) :
    pinTypeOfFin (finOfPinType t) = t := by
  cases t with
  | empty => rfl
  | span a b => fin_cases a <;> fin_cases b <;> rfl

/-- Helper lifting wire indices inside a `PinnedGate3` across a monotone tape extension. -/
private def PinnedGate3.castLE {F : Type*} {m k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    PinnedGate3 F m k₁ → PinnedGate3 F m k₂
  | .const c => .const c
  | .zero t => .zero t
  | .var a j => .var a j
  | .add t u v => .add t (u.castLE h) (v.castLE h)
  | .mul t u v => .mul t (u.castLE h) (v.castLE h)

private theorem PinnedGate3.castLE_pinType {F : Type*} {m k₁ k₂ : Nat} (h : k₁ ≤ k₂)
    (g : PinnedGate3 F m k₁) : (g.castLE h).pinType = g.pinType := by
  cases g <;> rfl

private theorem evalPinnedGateOn_castLE {F : Type*} [Semiring F] {m : Nat}
    {T₀ T₁ : PinnedTape3 F m} (hle : T₀.size ≤ T₁.size)
    (heq : ∀ v : Fin T₀.size, T₁.evalGate (v.castLE hle) = T₀.evalGate v)
    (g : PinnedGate3 F m T₀.size) :
    evalPinnedGateOn T₁ (g.castLE hle) = evalPinnedGateOn T₀ g := by
  cases g with
  | const _ => rfl
  | zero _ => rfl
  | var _ _ => rfl
  | add _ a b => exact congrArg₂ (· + ·) (heq a) (heq b)
  | mul _ a b => exact congrArg₂ (· * ·) (heq a) (heq b)

/- Helper appending one `(a, b)` multiplication-projection gadget (`9` gates: `5` muls + `4` adds)
for `Δ_{a, b}(u * v)` onto a `PinnedTape3`. -/
private noncomputable def pushMulSpan {F : Type*} [Semiring F] {m : Nat} (T : PinnedTape3 F m)
    (a b : Fin 3)
    (uW vW : PinType → Fin T.size)
    (huT : ∀ t, T.gtype (uW t) = t)
    (hvT : ∀ t, T.gtype (vW t) = t) :
    Σ' (T' : PinnedTape3 F m) (out : Fin T'.size) (hsz : T'.size = T.size + 9),
      T'.gtype out = .span a b ∧
      (∀ v : Fin T.size, T'.gtype (v.castLE (by omega)) = T.gtype v) ∧
      (∀ v : Fin T.size, T'.evalGate (v.castLE (by omega)) = T.evalGate v) ∧
      T'.evalGate out =
        T.evalGate (uW .empty) * T.evalGate (vW (.span a b)) +
          T.evalGate (uW (.span a b)) * T.evalGate (vW .empty) +
          (T.evalGate (uW (.span a 0)) * T.evalGate (vW (.span 1 b)) +
            T.evalGate (uW (.span a 1)) * T.evalGate (vW (.span 2 b)) +
            T.evalGate (uW (.span a 2)) * T.evalGate (vW (.span 0 b))) := by
  let T1 := T.push (.mul (.span a b) (uW .empty) (vW (.span a b)))
    (by simp [huT, hvT, PinMulCompat])
  have h1gt : ∀ v : Fin T.size, T1.gtype v.castSucc = T.gtype v :=
    PinnedTape3.push_gtype_castSucc T _ _
  have h1ev : ∀ v : Fin T.size, T1.evalGate v.castSucc = T.evalGate v :=
    PinnedTape3.push_evalGate_castSucc T _ _
  let T2 := T1.push (.mul (.span a b) (uW (.span a b)).castSucc (vW .empty).castSucc)
    (by dsimp only; rw [h1gt, h1gt, huT, hvT]; trivial)
  have h2gt : ∀ v : Fin (T.size + 1), T2.gtype v.castSucc = T1.gtype v :=
    PinnedTape3.push_gtype_castSucc T1 _ _
  have h2ev : ∀ v : Fin (T.size + 1), T2.evalGate v.castSucc = T1.evalGate v :=
    PinnedTape3.push_evalGate_castSucc T1 _ _
  let T3 := T2.push (.mul (.span a b) (uW (.span a 0)).castSucc.castSucc (vW (.span 1 b)).castSucc.castSucc)
    (by dsimp only; rw [h2gt, h2gt, h1gt, h1gt, huT, hvT]; exact ⟨rfl, rfl⟩)
  have h3gt : ∀ v : Fin (T.size + 2), T3.gtype v.castSucc = T2.gtype v :=
    PinnedTape3.push_gtype_castSucc T2 _ _
  have h3ev : ∀ v : Fin (T.size + 2), T3.evalGate v.castSucc = T2.evalGate v :=
    PinnedTape3.push_evalGate_castSucc T2 _ _
  let T4 := T3.push (.mul (.span a b)
      (uW (.span a 1)).castSucc.castSucc.castSucc (vW (.span 2 b)).castSucc.castSucc.castSucc)
    (by dsimp only; rw [h3gt, h3gt, h2gt, h2gt, h1gt, h1gt, huT, hvT]; exact ⟨rfl, rfl⟩)
  have h4gt : ∀ v : Fin (T.size + 3), T4.gtype v.castSucc = T3.gtype v :=
    PinnedTape3.push_gtype_castSucc T3 _ _
  have h4ev : ∀ v : Fin (T.size + 3), T4.evalGate v.castSucc = T3.evalGate v :=
    PinnedTape3.push_evalGate_castSucc T3 _ _
  let T5 := T4.push (.mul (.span a b)
      (uW (.span a 2)).castSucc.castSucc.castSucc.castSucc
      (vW (.span 0 b)).castSucc.castSucc.castSucc.castSucc)
    (by dsimp only; rw [h4gt, h4gt, h3gt, h3gt, h2gt, h2gt, h1gt, h1gt, huT, hvT]; exact ⟨rfl, rfl⟩)
  have h5gt : ∀ v : Fin (T.size + 4), T5.gtype v.castSucc = T4.gtype v :=
    PinnedTape3.push_gtype_castSucc T4 _ _
  have h5ev : ∀ v : Fin (T.size + 4), T5.evalGate v.castSucc = T4.evalGate v :=
    PinnedTape3.push_evalGate_castSucc T4 _ _
  let p1 : Fin (T.size + 5) := ((((Fin.last T.size : Fin (T.size + 1)).castSucc).castSucc).castSucc).castSucc
  let p2 : Fin (T.size + 5) := (((Fin.last (T.size + 1) : Fin (T.size + 2)).castSucc).castSucc).castSucc
  let p3 : Fin (T.size + 5) := ((Fin.last (T.size + 2) : Fin (T.size + 3)).castSucc).castSucc
  let p4 : Fin (T.size + 5) := (Fin.last (T.size + 3) : Fin (T.size + 4)).castSucc
  let p5 : Fin (T.size + 5) := Fin.last (T.size + 4)
  have hp1T : T5.gtype p1 = .span a b := by
    dsimp only [p1]; rw [h5gt, h4gt, h3gt, h2gt]; exact PinnedTape3.push_gtype_last T _ _
  have hp2T : T5.gtype p2 = .span a b := by
    dsimp only [p2]; rw [h5gt, h4gt, h3gt]; exact PinnedTape3.push_gtype_last T1 _ _
  have hp3T : T5.gtype p3 = .span a b := by
    dsimp only [p3]; rw [h5gt, h4gt]; exact PinnedTape3.push_gtype_last T2 _ _
  have hp4T : T5.gtype p4 = .span a b := by
    dsimp only [p4]; rw [h5gt]; exact PinnedTape3.push_gtype_last T3 _ _
  have hp5T : T5.gtype p5 = .span a b := by
    dsimp only [p5]; exact PinnedTape3.push_gtype_last T4 _ _
  let T6 := T5.push (.add (.span a b) p1 p2) ⟨hp1T, hp2T⟩
  have h6gt : ∀ v : Fin (T.size + 5), T6.gtype v.castSucc = T5.gtype v :=
    PinnedTape3.push_gtype_castSucc T5 _ _
  have h6ev : ∀ v : Fin (T.size + 5), T6.evalGate v.castSucc = T5.evalGate v :=
    PinnedTape3.push_evalGate_castSucc T5 _ _
  let T7 := T6.push (.add (.span a b) p3.castSucc p4.castSucc)
    ⟨(h6gt p3).trans hp3T, (h6gt p4).trans hp4T⟩
  have h7gt : ∀ v : Fin (T.size + 6), T7.gtype v.castSucc = T6.gtype v :=
    PinnedTape3.push_gtype_castSucc T6 _ _
  have h7ev : ∀ v : Fin (T.size + 6), T7.evalGate v.castSucc = T6.evalGate v :=
    PinnedTape3.push_evalGate_castSucc T6 _ _
  let s34 : Fin (T.size + 7) := Fin.last (T.size + 6)
  let T8 := T7.push (.add (.span a b) s34 p5.castSucc.castSucc)
    ⟨PinnedTape3.push_gtype_last T6 _ _, (h7gt _).trans ((h6gt p5).trans hp5T)⟩
  have h8gt : ∀ v : Fin (T.size + 7), T8.gtype v.castSucc = T7.gtype v :=
    PinnedTape3.push_gtype_castSucc T7 _ _
  have h8ev : ∀ v : Fin (T.size + 7), T8.evalGate v.castSucc = T7.evalGate v :=
    PinnedTape3.push_evalGate_castSucc T7 _ _
  let s12 : Fin (T.size + 8) := ((Fin.last (T.size + 5) : Fin (T.size + 6)).castSucc).castSucc
  let s345 : Fin (T.size + 8) := Fin.last (T.size + 7)
  let T9 := T8.push (.add (.span a b) s12 s345)
    ⟨(h8gt _).trans ((h7gt _).trans (PinnedTape3.push_gtype_last T5 _ _)),
      PinnedTape3.push_gtype_last T7 _ _⟩
  have h9gt : ∀ v : Fin (T.size + 8), T9.gtype v.castSucc = T8.gtype v :=
    PinnedTape3.push_gtype_castSucc T8 _ _
  have h9ev : ∀ v : Fin (T.size + 8), T9.evalGate v.castSucc = T8.evalGate v :=
    PinnedTape3.push_evalGate_castSucc T8 _ _
  have hsz9 : T9.size = T.size + 9 := rfl
  refine ⟨T9, Fin.last (T.size + 8), hsz9, PinnedTape3.push_gtype_last T8 _ _, ?_, ?_, ?_⟩
  · intro v
    exact (h9gt _).trans ((h8gt _).trans ((h7gt _).trans ((h6gt _).trans
      ((h5gt _).trans ((h4gt _).trans ((h3gt _).trans ((h2gt _).trans (h1gt v))))))))
  · intro v
    exact (h9ev _).trans ((h8ev _).trans ((h7ev _).trans ((h6ev _).trans
      ((h5ev _).trans ((h4ev _).trans ((h3ev _).trans ((h2ev _).trans (h1ev v))))))))
  · have he1 : T5.evalGate p1 = T.evalGate (uW .empty) * T.evalGate (vW (.span a b)) := by
      dsimp only [p1]; rw [h5ev, h4ev, h3ev, h2ev]; exact PinnedTape3.push_evalGate_last T _ _
    have he2 : T5.evalGate p2 = T.evalGate (uW (.span a b)) * T.evalGate (vW .empty) := by
      dsimp only [p2]; rw [h5ev, h4ev, h3ev]
      exact (PinnedTape3.push_evalGate_last T1 _ _).trans (congrArg₂ (· * ·) (h1ev _) (h1ev _))
    have he3 : T5.evalGate p3 = T.evalGate (uW (.span a 0)) * T.evalGate (vW (.span 1 b)) := by
      dsimp only [p3]; rw [h5ev, h4ev]
      exact (PinnedTape3.push_evalGate_last T2 _ _).trans
        (congrArg₂ (· * ·) ((h2ev _).trans (h1ev _)) ((h2ev _).trans (h1ev _)))
    have he4 : T5.evalGate p4 = T.evalGate (uW (.span a 1)) * T.evalGate (vW (.span 2 b)) := by
      dsimp only [p4]; rw [h5ev]
      exact (PinnedTape3.push_evalGate_last T3 _ _).trans
        (congrArg₂ (· * ·) ((h3ev _).trans ((h2ev _).trans (h1ev _)))
          ((h3ev _).trans ((h2ev _).trans (h1ev _))))
    have he5 : T5.evalGate p5 = T.evalGate (uW (.span a 2)) * T.evalGate (vW (.span 0 b)) := by
      dsimp only [p5]
      exact (PinnedTape3.push_evalGate_last T4 _ _).trans
        (congrArg₂ (· * ·) ((h4ev _).trans ((h3ev _).trans ((h2ev _).trans (h1ev _))))
          ((h4ev _).trans ((h3ev _).trans ((h2ev _).trans (h1ev _)))))
    have htop : T9.evalGate (Fin.last (T.size + 8)) = T8.evalGate s12 + T8.evalGate s345 :=
      PinnedTape3.push_evalGate_last T8 _ _
    have hs12 : T8.evalGate s12 = T5.evalGate p1 + T5.evalGate p2 := by
      dsimp only [s12]; rw [h8ev, h7ev]; exact PinnedTape3.push_evalGate_last T5 _ _
    have hs34 : T7.evalGate s34 = T5.evalGate p3 + T5.evalGate p4 := by
      dsimp only [s34]
      exact (PinnedTape3.push_evalGate_last T6 _ _).trans (congrArg₂ (· + ·) (h6ev p3) (h6ev p4))
    have hs345 : T8.evalGate s345 = T5.evalGate p3 + T5.evalGate p4 + T5.evalGate p5 := by
      dsimp only [s345]
      exact (PinnedTape3.push_evalGate_last T7 _ _).trans
        (congrArg₂ (· + ·) hs34 ((h7ev _).trans (h6ev p5)))
    rw [htop, hs12, hs345, he1, he2, he3, he4, he5]

/- Shared 10-gate block appender for `.const`, `.var`, and `.add` gates in repaired `Lemma 9`. -/
private noncomputable def pushTenBlock {F : Type*} [Semiring F] {m : Nat} (T0 : PinnedTape3 F m)
    (mkG : Fin 10 → PinnedGate3 F m T0.size)
    (hpt : ∀ i : Fin 10, (mkG i).pinType = pinTypeOfFin i)
    (hwt : ∀ i : Fin 10,
      match mkG i with
      | .const _ => True
      | .zero _ => True
      | .var _ _ => True
      | .add t a b => T0.gtype a = t ∧ T0.gtype b = t
      | .mul t a b => PinMulCompat (T0.gtype a) (T0.gtype b) t)
    (val : Fin 10 → NCPoly F (3 * m))
    (hval : ∀ i : Fin 10, evalPinnedGateOn T0 (mkG i) = val i) :
    (j : Nat) → (hj : j ≤ 10) →
    Σ' (T : PinnedTape3 F m) (cur : Fin j → Fin T.size) (hsz : T.size = T0.size + j),
      (∀ v : Fin T0.size, T.gtype (v.castLE (by omega)) = T0.gtype v) ∧
      (∀ v : Fin T0.size, T.evalGate (v.castLE (by omega)) = T0.evalGate v) ∧
      (∀ i : Fin j, T.gtype (cur i) = pinTypeOfFin ⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩) ∧
      (∀ i : Fin j, T.evalGate (cur i) = val ⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩)
  | 0, _ =>
      ⟨T0, fun i => Fin.elim0 i, rfl, fun _ => rfl, fun _ => rfl,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | j + 1, hj => by
      obtain ⟨Tj, curj, hszj, hgtj, hevj, hcgj, hcev⟩ :=
        pushTenBlock T0 mkG hpt hwt val hval j (Nat.le_of_succ_le hj)
      have hle : T0.size ≤ Tj.size := by omega
      let g0 := mkG ⟨j, hj⟩
      let g := g0.castLE hle
      have hgw : match g with
          | .const _ => True
          | .zero _ => True
          | .var _ _ => True
          | .add t a b => Tj.gtype a = t ∧ Tj.gtype b = t
          | .mul t a b => PinMulCompat (Tj.gtype a) (Tj.gtype b) t := by
        have hw0 := hwt ⟨j, hj⟩
        dsimp only [g, g0]
        cases hgg : mkG ⟨j, hj⟩ with
        | const _ => trivial
        | zero _ => trivial
        | var _ _ => trivial
        | add t a b =>
            simp only [hgg] at hw0
            exact ⟨(hgtj a).trans hw0.1, (hgtj b).trans hw0.2⟩
        | mul t a b =>
            simp only [hgg] at hw0
            simpa [PinnedGate3.castLE, hgtj a, hgtj b] using hw0
      let T' := Tj.push g hgw
      have hsz' : T'.size = T0.size + (j + 1) := by
        simp only [T', PinnedTape3.push_size, hszj]; omega
      refine ⟨T', fun i => if hi : i.val < j then (curj ⟨i.val, hi⟩).castSucc else Fin.last Tj.size,
        hsz', ?_, ?_, ?_, ?_⟩
      · intro v
        exact (PinnedTape3.push_gtype_castSucc Tj g hgw (v.castLE hle)).trans (hgtj v)
      · intro v
        exact (PinnedTape3.push_evalGate_castSucc Tj g hgw (v.castLE hle)).trans (hevj v)
      · intro i
        by_cases hi : i.val < j
        · simp only [hi, ↓reduceDIte, T', PinnedTape3.push_gtype_castSucc]; exact hcgj ⟨i.val, hi⟩
        · have heq : i.val = j := by omega
          simp only [hi, ↓reduceDIte, T', PinnedTape3.push_gtype_last, g,
            PinnedGate3.castLE_pinType, g0, hpt]
          congr 1; exact Fin.ext heq.symm
      · intro i
        by_cases hi : i.val < j
        · simp only [hi, ↓reduceDIte, T', PinnedTape3.push_evalGate_castSucc]
          exact hcev ⟨i.val, hi⟩
        · have heq : i.val = j := by omega
          have hfi : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩ : Fin 10) = ⟨j, hj⟩ := Fin.ext heq
          rw [hfi]
          simp only [hi, ↓reduceDIte, T']
          rw [PinnedTape3.push_evalGate_last, evalPinnedGateOn_castLE hle hevj g0]
          exact hval ⟨j, hj⟩

/- Prefix-compilation invariant for repaired 10-wire `Lemma 9`: after compiling the first `k`
gates of `C : NCCircuit F (3 * m)`, we hold a `PinnedTape3` of size `≤ 82 * k` with a wire
`wire v t` computing `deltaPin t (C.evalGate v)` for every `v < k` and `t : PinType`. -/
private noncomputable def compilePinnedPrefix {F : Type*} [Semiring F] {m : Nat} (C : NCCircuit F (3 * m)) :
    (k : Nat) → (hk : k ≤ C.size) →
    Σ' (T : PinnedTape3 F m) (wire : Fin k → PinType → Fin T.size),
      T.size ≤ 82 * k ∧
      (∀ v t, T.gtype (wire v t) = t) ∧
      (∀ (v : Fin k) (t : PinType),
        T.evalGate (wire v t) = deltaPin t (C.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩))
  | 0, _ =>
      ⟨⟨0, fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩,
        fun v => Fin.elim0 v, Nat.zero_le _, fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩
  | k + 1, hk => by
      obtain ⟨T0, w0, hsz0, hgt0, hev0⟩ := compilePinnedPrefix C k (Nat.le_of_succ_le hk)
      cases hgate : C.gate ⟨k, hk⟩ with
      | const c =>
          let mkG : Fin 10 → PinnedGate3 F m T0.size := fun i =>
            if i.val = 0 then .const c else .zero (pinTypeOfFin i)
          obtain ⟨T10, cur10, hsz10, hgt10, hev10, hcg10, hcev10⟩ :=
            pushTenBlock T0 mkG
              (fun i => by
                dsimp only [mkG]
                by_cases h0 : i.val = 0
                · simp only [h0, ↓reduceIte, PinnedGate3.pinType]
                  have hi0 : i = ⟨0, by decide⟩ := Fin.ext h0
                  rw [hi0]; rfl
                · simp only [h0, ↓reduceIte, PinnedGate3.pinType])
              (fun i => by dsimp only [mkG]; split_ifs <;> trivial)
              (fun i => deltaPin (pinTypeOfFin i) (ncConst c))
              (fun i => by
                dsimp only [mkG]
                by_cases h0 : i.val = 0
                · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h0
                  subst hi0; simp [pinTypeOfFin, evalPinnedGateOn]
                · simp only [h0, ↓reduceIte, evalPinnedGateOn, deltaPin_ncConst]
                  have hne : pinTypeOfFin i ≠ .empty := by
                    fin_cases i <;> simp [pinTypeOfFin] at h0 ⊢
                  simp [hne])
              10 le_rfl
          have hle10 : T0.size ≤ T10.size := by omega
          refine ⟨T10, fun v t =>
              if hv : v.val < k then (w0 ⟨v.val, hv⟩ t).castLE hle10
              else cur10 (finOfPinType t),
            by omega, ?_, ?_⟩
          · intro v t
            by_cases hv : v.val < k
            · simp only [hv, ↓reduceDIte]; rw [hgt10]; exact hgt0 ⟨v.val, hv⟩ t
            · simp only [hv, ↓reduceDIte]; simpa using hcg10 (finOfPinType t)
          · intro v t
            by_cases hv : v.val < k
            · simp only [hv, ↓reduceDIte]; rw [hev10]; exact hev0 ⟨v.val, hv⟩ t
            · have hvk : v.val = k := by omega
              simp only [hv, ↓reduceDIte]
              have hcg : C.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ = ncConst c := by
                have hveq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin C.size) = ⟨k, hk⟩ :=
                  Fin.ext hvk
                rw [hveq]; exact C.evalGate_const ⟨k, hk⟩ c hgate
              rw [hcg]; simpa using hcev10 (finOfPinType t)
      | var x =>
          let mkG : Fin 10 → PinnedGate3 F m T0.size := fun i =>
            if pinTypeOfFin i = .span (yLayer x) (yLayer x) then .var (yLayer x) (yDigit x)
            else .zero (pinTypeOfFin i)
          obtain ⟨T10, cur10, hsz10, hgt10, hev10, hcg10, hcev10⟩ :=
            pushTenBlock T0 mkG
              (fun i => by
                dsimp only [mkG]
                by_cases h0 : pinTypeOfFin i = .span (yLayer x) (yLayer x)
                · simp only [h0, ↓reduceIte, PinnedGate3.pinType]
                · simp only [h0, ↓reduceIte, PinnedGate3.pinType])
              (fun i => by dsimp only [mkG]; split_ifs <;> trivial)
              (fun i => deltaPin (pinTypeOfFin i) (ncVar F x))
              (fun i => by dsimp only [mkG]; split_ifs with h0 <;> simp [evalPinnedGateOn, deltaPin_ncVar, h0])
              10 le_rfl
          have hle10 : T0.size ≤ T10.size := by omega
          refine ⟨T10, fun v t =>
              if hv : v.val < k then (w0 ⟨v.val, hv⟩ t).castLE hle10
              else cur10 (finOfPinType t),
            by omega, ?_, ?_⟩
          · intro v t
            by_cases hv : v.val < k
            · simp only [hv, ↓reduceDIte]; rw [hgt10]; exact hgt0 ⟨v.val, hv⟩ t
            · simp only [hv, ↓reduceDIte]; simpa using hcg10 (finOfPinType t)
          · intro v t
            by_cases hv : v.val < k
            · simp only [hv, ↓reduceDIte]; rw [hev10]; exact hev0 ⟨v.val, hv⟩ t
            · have hvk : v.val = k := by omega
              simp only [hv, ↓reduceDIte]
              have hcg : C.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ = ncVar F x := by
                have hveq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin C.size) = ⟨k, hk⟩ :=
                  Fin.ext hvk
                rw [hveq]; exact C.evalGate_var ⟨k, hk⟩ x hgate
              rw [hcg]; simpa using hcev10 (finOfPinType t)
      | add a b =>
          let mkG : Fin 10 → PinnedGate3 F m T0.size := fun i =>
            .add (pinTypeOfFin i) (w0 a (pinTypeOfFin i)) (w0 b (pinTypeOfFin i))
          obtain ⟨T10, cur10, hsz10, hgt10, hev10, hcg10, hcev10⟩ :=
            pushTenBlock T0 mkG
              (fun _ => rfl)
              (fun i => ⟨hgt0 a (pinTypeOfFin i), hgt0 b (pinTypeOfFin i)⟩)
              (fun i => T0.evalGate (w0 a (pinTypeOfFin i)) + T0.evalGate (w0 b (pinTypeOfFin i)))
              (fun _ => rfl)
              10 le_rfl
          have hle10 : T0.size ≤ T10.size := by omega
          refine ⟨T10, fun v t =>
              if hv : v.val < k then (w0 ⟨v.val, hv⟩ t).castLE hle10
              else cur10 (finOfPinType t),
            by omega, ?_, ?_⟩
          · intro v t
            by_cases hv : v.val < k
            · simp only [hv, ↓reduceDIte]; rw [hgt10]; exact hgt0 ⟨v.val, hv⟩ t
            · simp only [hv, ↓reduceDIte]; simpa using hcg10 (finOfPinType t)
          · intro v t
            by_cases hv : v.val < k
            · simp only [hv, ↓reduceDIte]; rw [hev10]; exact hev0 ⟨v.val, hv⟩ t
            · have hvk : v.val = k := by omega
              simp only [hv, ↓reduceDIte]
              have hcg : C.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ =
                  C.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩ +
                    C.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩ := by
                have hveq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin C.size) = ⟨k, hk⟩ :=
                  Fin.ext hvk
                rw [hveq]; exact C.evalGate_add ⟨k, hk⟩ a b hgate
              rw [hcg, deltaPin_add]
              have he := hcev10 (finOfPinType t)
              simp only [Fin.eta, pinTypeOfFin_finOfPinType] at he
              rw [he, hev0 a t, hev0 b t]
      | mul a b =>
          let T1 := T0.push (.mul .empty (w0 a .empty) (w0 b .empty))
            (by dsimp only; rw [hgt0, hgt0]; trivial)
          let rec addMulSpans : (j : Nat) → (hj : j ≤ 9) →
              Σ' (T : PinnedTape3 F m) (cur : Fin (j + 1) → Fin T.size)
                (hsz : T.size = T0.size + 1 + 9 * j),
                (∀ (v : Fin T0.size), T.gtype (v.castLE (by omega)) = T0.gtype v) ∧
                (∀ (v : Fin T0.size), T.evalGate (v.castLE (by omega)) = T0.evalGate v) ∧
                (∀ i : Fin (j + 1), T.gtype (cur i) = pinTypeOfFin ⟨i.val, by omega⟩) ∧
                (∀ i : Fin (j + 1),
                  T.evalGate (cur i) =
                    deltaPin (pinTypeOfFin ⟨i.val, by omega⟩)
                      (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩ *
                        C.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩))
            | 0, _ =>
                ⟨T1, fun _ => Fin.last T0.size, rfl,
                  fun v => PinnedTape3.push_gtype_castSucc T0 _ _ v,
                  fun v => PinnedTape3.push_evalGate_castSucc T0 _ _ v,
                  fun i => by
                    have hi0 : i.val = 0 := by omega
                    have hfi : (⟨i.val, by omega⟩ : Fin 10) = ⟨0, by decide⟩ := Fin.ext hi0
                    rw [hfi]; exact PinnedTape3.push_gtype_last T0 _ _,
                  fun i => by
                    have hi0 : i.val = 0 := by omega
                    have hfi : (⟨i.val, by omega⟩ : Fin 10) = ⟨0, by decide⟩ := Fin.ext hi0
                    rw [hfi]
                    dsimp only [T1]
                    rw [PinnedTape3.push_evalGate_last]
                    change T0.evalGate (w0 a .empty) * T0.evalGate (w0 b .empty) = _
                    rw [hev0 a .empty, hev0 b .empty]
                    exact (deltaPin_mul_empty _ _).symm⟩
            | j + 1, hj => by
                obtain ⟨Tj, curj, hszj, hgtj, hevj, hcgj, hcev⟩ := addMulSpans j (Nat.le_of_succ_le hj)
                have hle0j : T0.size ≤ Tj.size := by omega
                let r : Fin 3 := ⟨j / 3, by omega⟩
                let s : Fin 3 := ⟨j % 3, Nat.mod_lt j (by decide)⟩
                have hpt_rs : pinTypeOfFin ⟨j + 1, by omega⟩ = .span r s := by
                  have hlt : j < 9 := hj
                  dsimp only [r, s]
                  interval_cases j <;> rfl
                obtain ⟨T', out, hsz', houtT, hgt', hev', houtEv⟩ :=
                  pushMulSpan Tj r s
                    (fun t => (w0 a t).castLE hle0j)
                    (fun t => (w0 b t).castLE hle0j)
                    (fun t => (hgtj (w0 a t)).trans (hgt0 a t))
                    (fun t => (hgtj (w0 b t)).trans (hgt0 b t))
                have hlej' : Tj.size ≤ T'.size := by omega
                have hsz_next : T'.size = T0.size + 1 + 9 * (j + 1) := by omega
                refine ⟨T', fun i =>
                    if hi : i.val < j + 1 then (curj ⟨i.val, hi⟩).castLE hlej' else out,
                  hsz_next, ?_, ?_, ?_, ?_⟩
                · intro v
                  exact (hgt' (v.castLE hle0j)).trans (hgtj v)
                · intro v
                  exact (hev' (v.castLE hle0j)).trans (hevj v)
                · intro i
                  by_cases hi : i.val < j + 1
                  · simp only [hi, ↓reduceDIte]; exact (hgt' (curj ⟨i.val, hi⟩)).trans (hcgj ⟨i.val, hi⟩)
                  · have heq : i.val = j + 1 := by omega
                    simp only [hi, ↓reduceDIte, houtT]
                    have hfi : (⟨i.val, by omega⟩ : Fin 10) = ⟨j + 1, by omega⟩ := Fin.ext heq
                    rw [hfi, hpt_rs]
                · intro i
                  by_cases hi : i.val < j + 1
                  · simp only [hi, ↓reduceDIte]; exact (hev' (curj ⟨i.val, hi⟩)).trans (hcev ⟨i.val, hi⟩)
                  · have heq : i.val = j + 1 := by omega
                    simp only [hi, ↓reduceDIte]
                    have hfi : (⟨i.val, by omega⟩ : Fin 10) = ⟨j + 1, by omega⟩ := Fin.ext heq
                    rw [hfi, hpt_rs, deltaPin_mul_span, Fin.sum_univ_three, houtEv]
                    simp only [hevj, hev0, nextLayer, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          obtain ⟨T82, cur10, hsz82, hgt82, hev82, hcg82, hcev82⟩ := addMulSpans 9 le_rfl
          have hle82 : T0.size ≤ T82.size := by omega
          refine ⟨T82, fun v t =>
              if hv : v.val < k then (w0 ⟨v.val, hv⟩ t).castLE hle82
              else cur10 (finOfPinType t),
            by omega, ?_, ?_⟩
          · intro v t
            by_cases hv : v.val < k
            · simp only [hv, ↓reduceDIte]; exact (hgt82 _).trans (hgt0 ⟨v.val, hv⟩ t)
            · simp only [hv, ↓reduceDIte]; simpa using hcg82 (finOfPinType t)
          · intro v t
            by_cases hv : v.val < k
            · simp only [hv, ↓reduceDIte]; exact (hev82 _).trans (hev0 ⟨v.val, hv⟩ t)
            · have hvk : v.val = k := by omega
              simp only [hv, ↓reduceDIte]
              have hcg : C.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ =
                  C.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩ *
                    C.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩ := by
                have hveq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin C.size) = ⟨k, hk⟩ :=
                  Fin.ext hvk
                rw [hveq]; exact C.evalGate_mul ⟨k, hk⟩ a b hgate
              rw [hcg]; simpa using hcev82 (finOfPinType t)

/-- **Repaired 10-Wire `Lemma 9` (`cilm18_lemma9_general_to_pinned`):**
Every general non-commutative circuit `C : NCCircuit F (3 * m)` of size `s` computing a
3-aligned polynomial `f` compiles constructively into a well-typed 10-wire `PinnedCircuit3 F m`
of size at most `82 * s` computing `f = Δ_ε(f) + Δ_{0, 2}(f)` over ANY `[Semiring F]`. -/
noncomputable def cilm18_lemma9_general_to_pinned_build {F : Type*} [Semiring F] {m : Nat}
    (C : NCCircuit F (3 * m)) : PinnedCircuit3 F m :=
  let res := compilePinnedPrefix C C.size le_rfl
  { toPinnedTape3 := res.1
    outEmpty := res.2.1 C.out .empty
    outSpan := res.2.1 C.out (.span 0 2)
    outEmpty_type := res.2.2.2.1 C.out .empty
    outSpan_type := res.2.2.2.1 C.out (.span 0 2) }

/-- Correctness and exact `≤ 82 * C.size` size bound of `cilm18_lemma9_general_to_pinned_build`. -/
theorem cilm18_lemma9_general_to_pinned {F : Type*} [Semiring F] {m : Nat}
    (C : NCCircuit F (3 * m)) (hf : IsAligned3Poly C.evalOut) :
    let P := cilm18_lemma9_general_to_pinned_build C
    P.size ≤ 82 * C.size ∧ P.evalOut = C.evalOut := by
  dsimp only [cilm18_lemma9_general_to_pinned_build]
  set res := compilePinnedPrefix C C.size le_rfl
  refine ⟨res.2.2.1, ?_⟩
  unfold PinnedCircuit3.evalOut
  have h1 := res.2.2.2.2 C.out .empty
  have h2 := res.2.2.2.2 C.out (.span 0 2)
  change res.1.evalGate (res.2.1 C.out .empty) + res.1.evalGate (res.2.1 C.out (.span 0 2)) = _
  rw [h1, h2]
  exact isAligned3Poly_eq_deltaPin_add hf

end PNP.CILM18NonCommPinningAndDivCore
