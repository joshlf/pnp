/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.ROABPAndEvalDimensionCore
import PNP.GraphKColoringCNFCore

/-!
# Expander Evaluation Dimension, Multilinear Depth-3 Superposition, & ROABP Core (`KNS '16 / '20`)

This module builds the core algebraic and combinatorial machinery for the two-way exponential
separation between Read-Once Oblivious Algebraic Branching Programs (`ROABP`) and multilinear
depth-three (`ΣΠΣ`) circuits due to Neeraj Kayal, Vineet Nair, and Chandan Saha (*STACS 2016*,
LIPIcs Vol. 47, pp. 46:1–46:15, `doi:10.4230/LIPIcs.STACS.2016.46`; *ACM Transactions on
Computation Theory* 12(1), Article 2, pp. 1–27, 2020, `doi:10.1145/3369928`; `ECCC TR15-154`):

1. **Multilinear, Set-Multilinear, & `t`-Superposition `ΣΠΣ` Circuits (`Section 1`):**
   - Formalizes affine linear forms (`AffLinearForm F n`), syntactic multilinear `ΣΠΣ` circuits
     (`Depth3SPSCircuit F n`, `IsMultilinearSPS`), set-multilinear `ΣΠΣ` circuits
     (`IsSetMultilinearSPS`, `HasSingletonColors`), and superpositions of `t` set-multilinear
     depth-three circuits (`IsSuperpositionBasePartition`, `HasSuperpositionBaseSets`, Definitions
     3–5), together with simple-projection closure (`Depth3SPSCircuit.simpleProj`).
2. **`NP`-Hardness of Base-Set Recovery (`Section 2`, Observation 1 / STACS Observation 6):**
   - Constructs the explicit polynomial-size reduction `colorSuperposCircuit F G` from `t`-coloring
     of any simple graph `G : SimpleGraphSpec n` to `t`-set-multilinear superposition, proving
     `HasSuperpositionBaseSets (colorSuperposCircuit F G) t ↔ IsKColorable G t` over every field
     `F`, together with the `3`-coloring to `t`-coloring apex-clique reduction (`addApexClique`)
     for all `t ≥ 3`.
3. **Evaluation Dimension `Evaldim_S` Over Arbitrary Fields (`Section 3`, Lemmas 8, 11, 12):**
   - Defines `partialEval`, `evalSubspace`, and `evalDim F S g` over an arbitrary `[Field F]`
     (Definition 6 / STACS Definition 13), proving finite-dimensionality, subadditivity
     (`kns16_lemma8_evalDim_add`), monotonicity under `S`-fixing substitutions and `S \ Z := 0`
     restrictions, exact characteristic-free subset Möbius evaluation dimension `2 ^ Y.card`
     (`kns16_lemma11_evalDim_multilinear_indep`), the unified zero-substitution partially-touched
     product lower bound (`evalDim_partially_touched_product_lb`), the ROABP width upper bound
     (`kns16_lemma12_roabp_evalDim_le`, bridging live `PNP.ROABPAndEvalDimension.ROABP`), and the
     direct matrix-rank bridge `(evalMatrix B.order (t := i) P).rank ≤ evalDim F S P`.
4. **Sharp Constant-Width Threshold (`Section 4`, Observation 3 / STACS Observation 8):**
   - Proves via alternating path/even-cycle decomposition of two partial matchings that **every**
     multilinear `ΣΠΣ` circuit over any `[Field F]` with top fan-in `≤ 2` and `≤ 2` variables per
     linear form compiles to an exact width-`6` `ROABP F n 6`
     (`kns16_obs3_topFanIn2_atMost2Vars_width6_roabp`).
5. **Regular Bipartite Perfect-Matching Decomposition (`Section 5`, Lemma 10 / STACS Lemma 21):**
   - Proves via Hall's Marriage Theorem that every `d`-regular bipartite graph on `Fin n ⊔ Fin n`
     decomposes into `d` pairwise edge-disjoint perfect matchings (`bipartite_regular_matching_decomp`).

## Scope & Prior Art
- All results hold over an arbitrary field `[Field F]` (including positive characteristics `2` and
  `3`) without assuming characteristic zero.
- Bridges directly to `PNP.ROABPAndEvalDimensionCore` (`ROABP`, `VarOrder`, `evalMatrix`) and
  `PNP.GraphKColoringCNFCore` (`IsProperKColoring`, `IsKColorable`).
-/

set_option autoImplicit false

namespace PNP.KNS16ExpanderEvalDimROABPCore

open scoped BigOperators
open Matrix
open PNP.ROABPAndEvalDimension
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.GraphKColoringCNFCore (IsProperKColoring IsKColorable)

/-! ## Section 1: Multilinear & Set-Multilinear `ΣΠΣ` Circuits and `t`-Superposition -/

section Depth3Circuits

/-- An affine linear form `const + ∑_{v : Fin n} coeff v * x_v` over a ring `F`. -/
structure AffLinearForm (F : Type) (n : Nat) where
  const : F
  coeff : Fin n → F

/-- Canonical `MvPolynomial (Fin n) F` denoted by an `AffLinearForm F n`. -/
noncomputable def AffLinearForm.toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (ℓ : AffLinearForm F n) : MvPolynomial (Fin n) F :=
  MvPolynomial.C ℓ.const + ∑ v : Fin n, MvPolynomial.C (ℓ.coeff v) * MvPolynomial.X v

/-- Set of variables appearing with nonzero coefficient in an affine linear form `ℓ`. -/
noncomputable def AffLinearForm.varSupport {F : Type} [Zero F] {n : Nat}
    (ℓ : AffLinearForm F n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v : Fin n => ℓ.coeff v ≠ 0

/-- Membership characterization for `AffLinearForm.varSupport`. -/
@[simp] theorem AffLinearForm.mem_varSupport {F : Type} [Zero F] {n : Nat}
    (ℓ : AffLinearForm F n) (v : Fin n) :
    v ∈ ℓ.varSupport ↔ ℓ.coeff v ≠ 0 := by
  classical
  unfold AffLinearForm.varSupport
  simp

/-- Bottom fan-in (number of nonzero terms, including the constant term) of an affine linear form. -/
noncomputable def AffLinearForm.supportSize {F : Type} [Zero F] {n : Nat}
    (ℓ : AffLinearForm F n) : Nat := by
  classical
  exact ℓ.varSupport.card + if ℓ.const = 0 then 0 else 1

/-- Constant affine linear form `c`. -/
def AffLinearForm.ofConst {F : Type} [Zero F] {n : Nat} (c : F) : AffLinearForm F n where
  const := c
  coeff := fun _ => 0

/-- Single-variable affine linear form `x_v`. -/
def AffLinearForm.ofVar {F : Type} [Zero F] [One F] {n : Nat} (v : Fin n) : AffLinearForm F n where
  const := 0
  coeff := fun w => if w = v then 1 else 0

/-- Sum of two variables `x_u + x_v` (for `u ≠ v`). -/
def AffLinearForm.sumTwoVars {F : Type} [Zero F] [One F] {n : Nat} (u v : Fin n) :
    AffLinearForm F n where
  const := 0
  coeff := fun w => if w = u ∨ w = v then 1 else 0

/-- Affine linear form `1 + x_u + x_v` (for distinct `u, v`). -/
def AffLinearForm.oneAddTwoVars {F : Type} [Zero F] [One F] {n : Nat} (u v : Fin n) :
    AffLinearForm F n where
  const := 1
  coeff := fun w => if w = u ∨ w = v then 1 else 0

/-- Affine linear form `1 + x_a + x_b + x_c` (for pairwise distinct `a, b, c`). -/
def AffLinearForm.oneAddThreeVars {F : Type} [Zero F] [One F] {n : Nat} (a b c : Fin n) :
    AffLinearForm F n where
  const := 1
  coeff := fun w => if w = a ∨ w = b ∨ w = c then 1 else 0

/-- `toMvPoly` of `AffLinearForm.ofConst`. -/
@[simp] theorem AffLinearForm.toMvPoly_ofConst {F : Type} [CommSemiring F] {n : Nat} (c : F) :
    (AffLinearForm.ofConst (n := n) c).toMvPoly = MvPolynomial.C c := by
  simp [AffLinearForm.toMvPoly, AffLinearForm.ofConst]

/-- `toMvPoly` of `AffLinearForm.ofVar`. -/
@[simp] theorem AffLinearForm.toMvPoly_ofVar {F : Type} [CommSemiring F] {n : Nat} (v : Fin n) :
    (AffLinearForm.ofVar (F := F) v).toMvPoly = MvPolynomial.X v := by
  unfold AffLinearForm.toMvPoly AffLinearForm.ofVar
  simp only [map_zero, zero_add]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hbv
    simp [hbv]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

/-- `toMvPoly` of `AffLinearForm.oneAddTwoVars` for distinct `u ≠ v`. -/
theorem AffLinearForm.toMvPoly_oneAddTwoVars {F : Type} [CommSemiring F] {n : Nat}
    {u v : Fin n} (huv : u ≠ v) :
    (AffLinearForm.oneAddTwoVars (F := F) u v).toMvPoly =
      1 + MvPolynomial.X u + MvPolynomial.X v := by
  unfold AffLinearForm.toMvPoly AffLinearForm.oneAddTwoVars
  simp only [map_one]
  have hsum : (∑ w : Fin n,
      MvPolynomial.C (if w = u ∨ w = v then (1 : F) else 0) * MvPolynomial.X w) =
      MvPolynomial.X u + MvPolynomial.X v := by
    rw [← Finset.sum_subset (s₁ := ({u, v} : Finset (Fin n))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair huv]
      simp
    · intro w _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
  rw [hsum, add_assoc]

/-- `toMvPoly` of `AffLinearForm.oneAddThreeVars` for pairwise distinct `a, b, c`. -/
theorem AffLinearForm.toMvPoly_oneAddThreeVars {F : Type} [CommSemiring F] {n : Nat}
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (AffLinearForm.oneAddThreeVars (F := F) a b c).toMvPoly =
      1 + MvPolynomial.X a + MvPolynomial.X b + MvPolynomial.X c := by
  unfold AffLinearForm.toMvPoly AffLinearForm.oneAddThreeVars
  simp only [map_one]
  have hsum : (∑ w : Fin n,
      MvPolynomial.C (if w = a ∨ w = b ∨ w = c then (1 : F) else 0) * MvPolynomial.X w) =
      MvPolynomial.X a + MvPolynomial.X b + MvPolynomial.X c := by
    rw [← Finset.sum_subset (s₁ := ({a, b, c} : Finset (Fin n))) (Finset.subset_univ _)]
    · have ha_not : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
      rw [Finset.sum_insert ha_not, Finset.sum_pair hbc]
      simp [add_assoc]
    · intro w _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2.1, hw.2.2]
  rw [hsum]
  ring

/-- `varSupport` of `AffLinearForm.ofVar` over any nontrivial ring. -/
theorem AffLinearForm.varSupport_ofVar {F : Type} [Zero F] [One F] [NeZero (1 : F)] {n : Nat}
    (v : Fin n) : (AffLinearForm.ofVar (F := F) v).varSupport = {v} := by
  ext w
  simp [AffLinearForm.ofVar, one_ne_zero]

/-- `varSupport` of `AffLinearForm.sumTwoVars` over any nontrivial ring. -/
theorem AffLinearForm.varSupport_sumTwoVars {F : Type} [Zero F] [One F] [NeZero (1 : F)] {n : Nat}
    (u v : Fin n) : (AffLinearForm.sumTwoVars (F := F) u v).varSupport = {u, v} := by
  ext w
  simp only [AffLinearForm.mem_varSupport, AffLinearForm.sumTwoVars, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h : w = u ∨ w = v
  · simp [h, one_ne_zero]
  · simp [h]

/-- `varSupport` of `AffLinearForm.oneAddTwoVars` over any nontrivial ring. -/
theorem AffLinearForm.varSupport_oneAddTwoVars {F : Type} [Zero F] [One F] [NeZero (1 : F)]
    {n : Nat} (u v : Fin n) :
    (AffLinearForm.oneAddTwoVars (F := F) u v).varSupport = {u, v} := by
  ext w
  simp only [AffLinearForm.mem_varSupport, AffLinearForm.oneAddTwoVars, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h : w = u ∨ w = v
  · simp [h, one_ne_zero]
  · simp [h]

/-- `varSupport` of `AffLinearForm.oneAddThreeVars` over any nontrivial ring. -/
theorem AffLinearForm.varSupport_oneAddThreeVars {F : Type} [Zero F] [One F] [NeZero (1 : F)]
    {n : Nat} (a b c : Fin n) :
    (AffLinearForm.oneAddThreeVars (F := F) a b c).varSupport = {a, b, c} := by
  ext w
  simp only [AffLinearForm.mem_varSupport, AffLinearForm.oneAddThreeVars, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h : w = a ∨ w = b ∨ w = c
  · simp [h, one_ne_zero]
  · simp [h]

/-- Exact `supportSize` of `AffLinearForm.oneAddTwoVars` for `u ≠ v`. -/
theorem AffLinearForm.supportSize_oneAddTwoVars {F : Type} [Zero F] [One F] [NeZero (1 : F)]
    {n : Nat} {u v : Fin n} (huv : u ≠ v) :
    (AffLinearForm.oneAddTwoVars (F := F) u v).supportSize = 3 := by
  classical
  unfold AffLinearForm.supportSize
  rw [AffLinearForm.varSupport_oneAddTwoVars, Finset.card_pair huv]
  simp [AffLinearForm.oneAddTwoVars, one_ne_zero]

/-- Exact `supportSize` of `AffLinearForm.oneAddThreeVars` for pairwise distinct `a, b, c`. -/
theorem AffLinearForm.supportSize_oneAddThreeVars {F : Type} [Zero F] [One F] [NeZero (1 : F)]
    {n : Nat} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (AffLinearForm.oneAddThreeVars (F := F) a b c).supportSize = 4 := by
  classical
  unfold AffLinearForm.supportSize
  rw [AffLinearForm.varSupport_oneAddThreeVars]
  have ha : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
  rw [Finset.card_insert_of_notMem ha, Finset.card_pair hbc]
  simp [AffLinearForm.oneAddThreeVars, one_ne_zero]

/-- Polynomial represented by a single product gate (list of affine linear forms). -/
noncomputable def prodGatePoly {F : Type} [CommSemiring F] {n : Nat}
    (P : List (AffLinearForm F n)) : MvPolynomial (Fin n) F :=
  (P.map AffLinearForm.toMvPoly).prod

/-- **Depth-Three `ΣΠΣ` Arithmetic Circuit (`Depth3SPSCircuit F n`):**
Sum of `topFanIn` product gates, each a product of affine linear forms over `F[x_0, ..., x_{n-1}]`. -/
structure Depth3SPSCircuit (F : Type) (n : Nat) where
  gates : List (List (AffLinearForm F n))

/-- Top fan-in (number of product gates) of a `ΣΠΣ` circuit. -/
def Depth3SPSCircuit.topFanIn {F : Type} {n : Nat} (C : Depth3SPSCircuit F n) : Nat :=
  C.gates.length

/-- Wire count (total number of edges across all three layers) of a `ΣΠΣ` circuit:
`topFanIn + ∑_{P ∈ gates} (P.length + ∑_{ℓ ∈ P} ℓ.supportSize)`. -/
noncomputable def Depth3SPSCircuit.wireCount {F : Type} [Zero F] {n : Nat}
    (C : Depth3SPSCircuit F n) : Nat :=
  C.gates.length + (C.gates.map fun P => P.length + (P.map AffLinearForm.supportSize).sum).sum

/-- Polynomial computed by a `ΣΠΣ` circuit `C`. -/
noncomputable def Depth3SPSCircuit.toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : Depth3SPSCircuit F n) : MvPolynomial (Fin n) F :=
  (C.gates.map prodGatePoly).sum

/-- Syntactic multilinearity of a single product gate: distinct linear factors have pairwise
disjoint variable supports. -/
def IsMultilinearGate {F : Type} [Zero F] {n : Nat} (P : List (AffLinearForm F n)) : Prop :=
  ∀ (i j : Fin P.length), i ≠ j → Disjoint (P[i.val].varSupport) (P[j.val].varSupport)

/-- **Syntactic Multilinear Depth-Three (`ΣΠΣ`) Circuit (KNS Definition 3):**
Every product gate multiplies affine linear forms on pairwise disjoint subsets of variables. -/
def IsMultilinearSPS {F : Type} [Zero F] {n : Nat} (C : Depth3SPSCircuit F n) : Prop :=
  ∀ P ∈ C.gates, IsMultilinearGate P

/-- **Set-Multilinear Depth-Three (`ΣΠΣ`) Circuit (KNS Definition 4):**
Every product gate has `colors.length` factors whose variable supports lie inside the pairwise
disjoint color sets `colors`. -/
def IsSetMultilinearSPS {F : Type} [Zero F] {n : Nat} (C : Depth3SPSCircuit F n)
    (colors : List (Finset (Fin n))) : Prop :=
  (∀ (i j : Fin colors.length), i ≠ j → Disjoint colors[i.val] colors[j.val]) ∧
  ∀ P ∈ C.gates, ∃ hlen : P.length = colors.length,
    ∀ (j : Fin P.length), P[j.val].varSupport ⊆ colors[j.val]'(hlen ▸ j.isLt)

/-- Singleton-color predicate on a color partition (`|X_j| = 1` for every color `X_j`). -/
def HasSingletonColors {n : Nat} (colors : List (Finset (Fin n))) : Prop :=
  ∀ S ∈ colors, S.card = 1

/-- Every set-multilinear `ΣΠΣ` circuit is syntactically multilinear. -/
theorem IsSetMultilinearSPS.isMultilinear {F : Type} [Zero F] {n : Nat}
    {C : Depth3SPSCircuit F n} {colors : List (Finset (Fin n))}
    (hsm : IsSetMultilinearSPS C colors) : IsMultilinearSPS C := by
  intro P hP i j hij
  obtain ⟨hlen, hsub⟩ := hsm.2 P hP
  have hdisj := hsm.1 ⟨i.val, hlen ▸ i.isLt⟩ ⟨j.val, hlen ▸ j.isLt⟩
    (fun heq => hij (Fin.ext (Fin.mk.inj heq)))
  exact Disjoint.mono (hsub i) (hsub j) hdisj

/-- **Superposition of `t` Set-Multilinear `ΣΠΣ` Circuits with Singleton Colors (KNS Definition 5):**
`C` is syntactically multilinear and the variable partition `col : Fin n → Fin t` into `t` base sets
`Y_c = {v | col v = c}` ensures that no linear form in `C` contains two distinct variables from the
same base set `Y_c`. -/
def IsSuperpositionBasePartition {F : Type} [Zero F] {n : Nat}
    (C : Depth3SPSCircuit F n) (t : Nat) (col : Fin n → Fin t) : Prop :=
  IsMultilinearSPS C ∧
  ∀ P ∈ C.gates, ∀ ℓ ∈ P, ∀ u v : Fin n,
    u ∈ ℓ.varSupport → v ∈ ℓ.varSupport → col u = col v → u = v

/-- Existence of `t` base sets witnessing that `C` is a superposition of `t` set-multilinear
depth-three circuits with singleton colors. -/
def HasSuperpositionBaseSets {F : Type} [Zero F] {n : Nat}
    (C : Depth3SPSCircuit F n) (t : Nat) : Prop :=
  ∃ col : Fin n → Fin t, IsSuperpositionBasePartition C t col

/-- Projecting an affine linear form `ℓ` onto base set `Y_c = {v | col v = c}` by substituting
`x_w := α w` for all `w` outside `Y_c`. -/
def AffLinearForm.projectToBaseSet {F : Type} [CommSemiring F] {n t : Nat}
    (col : Fin n → Fin t) (c : Fin t) (α : Fin n → F) (ℓ : AffLinearForm F n) :
    AffLinearForm F n where
  const := ℓ.const + ∑ w ∈ Finset.univ.filter (fun w : Fin n => col w ≠ c), ℓ.coeff w * α w
  coeff := fun v => if col v = c then ℓ.coeff v else 0

/-- Rearranging a product gate of a `t`-superposition circuit after projecting `X \ Y_c` yields a
singleton-color set-multilinear gate over `Y_c = {v | col v = c}`: for every base-set variable
`v ∈ Y_c`, at most one linear factor depends on `v`, and each factor depends on at most one
variable in `Y_c`. -/
theorem superposition_project_singleton_colors {F : Type} [Field F] {n t : Nat}
    {C : Depth3SPSCircuit F n} {col : Fin n → Fin t}
    (hsup : IsSuperpositionBasePartition C t col) (c : Fin t) (α : Fin n → F) :
    ∀ P ∈ C.gates,
      (∀ ℓ ∈ P, ((ℓ.projectToBaseSet col c α).varSupport).card ≤ 1) ∧
      (∀ (i j : Fin P.length), i ≠ j →
        Disjoint (P[i.val].projectToBaseSet col c α).varSupport
          (P[j.val].projectToBaseSet col c α).varSupport) := by
  intro P hP
  refine ⟨fun ℓ hℓ => ?_, fun i j hij => ?_⟩
  · rw [Finset.card_le_one]
    intro u hu v hv
    simp only [AffLinearForm.mem_varSupport, AffLinearForm.projectToBaseSet] at hu hv
    by_cases huc : col u = c
    · by_cases hvc : col v = c
      · simp only [huc, ↓reduceIte] at hu
        simp only [hvc, ↓reduceIte] at hv
        exact hsup.2 P hP ℓ hℓ u v ((AffLinearForm.mem_varSupport ℓ u).mpr hu)
          ((AffLinearForm.mem_varSupport ℓ v).mpr hv) (huc.trans hvc.symm)
      · simp [hvc] at hv
    · simp [huc] at hu
  · have hdisj := hsup.1 P hP i j hij
    refine Disjoint.mono ?_ ?_ hdisj
    · intro v hv
      simp only [AffLinearForm.mem_varSupport, AffLinearForm.projectToBaseSet] at hv ⊢
      by_cases hvc : col v = c
      · simpa [hvc] using hv
      · simp [hvc] at hv
    · intro v hv
      simp only [AffLinearForm.mem_varSupport, AffLinearForm.projectToBaseSet] at hv ⊢
      by_cases hvc : col v = c
      · simpa [hvc] using hv
      · simp [hvc] at hv

/-- A **simple projection** maps each source variable `v : Fin m` either to a field constant
`Sum.inl c` or to a target variable `Sum.inr w` (`w : Fin n`), with no two distinct source
variables mapped to the same target variable. -/
structure SimpleProjection (F : Type) (m n : Nat) where
  mapVar : Fin m → F ⊕ Fin n
  var_inj : ∀ v₁ v₂ : Fin m, ∀ w : Fin n, mapVar v₁ = Sum.inr w → mapVar v₂ = Sum.inr w → v₁ = v₂

/-- Induced `F`-algebra homomorphism `MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin n) F` of a
simple projection. -/
noncomputable def SimpleProjection.toAlgHom {F : Type} [CommSemiring F] {m n : Nat}
    (π : SimpleProjection F m n) : MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval fun v =>
    match π.mapVar v with
    | Sum.inl c => MvPolynomial.C c
    | Sum.inr w => MvPolynomial.X w

/-- Apply a simple projection to an affine linear form `ℓ : AffLinearForm F m`. -/
noncomputable def AffLinearForm.applySimpleProj {F : Type} [CommSemiring F] {m n : Nat}
    (π : SimpleProjection F m n) (ℓ : AffLinearForm F m) : AffLinearForm F n := by
  classical
  exact
    { const := ℓ.const + ∑ v : Fin m, match π.mapVar v with
        | Sum.inl c => ℓ.coeff v * c
        | Sum.inr _ => 0
      coeff := fun w => ∑ v : Fin m, if π.mapVar v = Sum.inr w then ℓ.coeff v else 0 }

/-- `toMvPoly` commutes with `AffLinearForm.applySimpleProj`. -/
theorem AffLinearForm.toMvPoly_applySimpleProj {F : Type} [CommSemiring F] {m n : Nat}
    (π : SimpleProjection F m n) (ℓ : AffLinearForm F m) :
    (ℓ.applySimpleProj π).toMvPoly = π.toAlgHom ℓ.toMvPoly := by
  classical
  unfold AffLinearForm.applySimpleProj AffLinearForm.toMvPoly SimpleProjection.toAlgHom
  have hX : (∑ w : Fin n,
      MvPolynomial.C (∑ v : Fin m, if π.mapVar v = Sum.inr w then ℓ.coeff v else 0) *
        MvPolynomial.X w) =
      ∑ v : Fin m, match π.mapVar v with
        | Sum.inl _ => 0
        | Sum.inr w => MvPolynomial.C (ℓ.coeff v) * MvPolynomial.X w := by
    simp_rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases hv : π.mapVar v with
    | inl c => simp
    | inr w₀ =>
        rw [Finset.sum_eq_single w₀]
        · simp
        · intro w _ hne
          have : (Sum.inr w₀ : F ⊕ Fin n) ≠ Sum.inr w := fun h => hne (Sum.inr.inj h).symm
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ w₀) hmem
  rw [hX]
  simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  cases π.mapVar v <;> simp [map_mul]

/-- Support of a projected linear form lies in the image of the original variable support. -/
theorem AffLinearForm.varSupport_applySimpleProj {F : Type} [CommSemiring F] {m n : Nat}
    (π : SimpleProjection F m n) (ℓ : AffLinearForm F m) {w : Fin n}
    (hw : w ∈ (ℓ.applySimpleProj π).varSupport) :
    ∃ v : Fin m, v ∈ ℓ.varSupport ∧ π.mapVar v = Sum.inr w := by
  classical
  simp only [AffLinearForm.mem_varSupport, AffLinearForm.applySimpleProj] at hw
  have hex : ∃ v ∈ (Finset.univ : Finset (Fin m)),
      (if π.mapVar v = Sum.inr w then ℓ.coeff v else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (Finset.sum_eq_zero fun v hv => hall v hv)
  obtain ⟨v, _, hv⟩ := hex
  by_cases hmap : π.mapVar v = Sum.inr w
  · refine ⟨v, ?_, hmap⟩
    simp only [AffLinearForm.mem_varSupport]
    simpa [hmap] using hv
  · simp [hmap] at hv

/-- Apply a simple projection to an entire `ΣΠΣ` circuit, preserving `topFanIn` and
`IsMultilinearSPS`. -/
noncomputable def Depth3SPSCircuit.applySimpleProj {F : Type} [CommSemiring F] {m n : Nat}
    (π : SimpleProjection F m n) (C : Depth3SPSCircuit F m) : Depth3SPSCircuit F n where
  gates := C.gates.map fun P => P.map (AffLinearForm.applySimpleProj π)

/-- `applySimpleProj` preserves `topFanIn`. -/
@[simp] theorem Depth3SPSCircuit.topFanIn_applySimpleProj {F : Type} [CommSemiring F] {m n : Nat}
    (π : SimpleProjection F m n) (C : Depth3SPSCircuit F m) :
    (C.applySimpleProj π).topFanIn = C.topFanIn := by
  simp [Depth3SPSCircuit.applySimpleProj, Depth3SPSCircuit.topFanIn]

/-- `applySimpleProj` commutes with `Depth3SPSCircuit.toMvPoly`. -/
theorem Depth3SPSCircuit.toMvPoly_applySimpleProj {F : Type} [CommSemiring F] {m n : Nat}
    (π : SimpleProjection F m n) (C : Depth3SPSCircuit F m) :
    (C.applySimpleProj π).toMvPoly = π.toAlgHom C.toMvPoly := by
  unfold Depth3SPSCircuit.applySimpleProj Depth3SPSCircuit.toMvPoly
  rw [List.map_map, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro P _
  simp only [Function.comp_apply, prodGatePoly, List.map_map, map_list_prod]
  congr 1
  apply List.map_congr_left
  intro ℓ _
  exact AffLinearForm.toMvPoly_applySimpleProj π ℓ

/-- `applySimpleProj` preserves syntactic multilinearity (`IsMultilinearSPS`). -/
theorem Depth3SPSCircuit.isMultilinear_applySimpleProj {F : Type} [CommSemiring F] {m n : Nat}
    (π : SimpleProjection F m n) {C : Depth3SPSCircuit F m}
    (hml : IsMultilinearSPS C) : IsMultilinearSPS (C.applySimpleProj π) := by
  intro P' hP'
  unfold Depth3SPSCircuit.applySimpleProj at hP'
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
  intro i j hij
  rw [Finset.disjoint_left]
  intro w hwi hwj
  have hi_lt : i.val < P.length := by simpa using i.isLt
  have hj_lt : j.val < P.length := by simpa using j.isLt
  simp only [List.getElem_map] at hwi hwj
  obtain ⟨vi, hvi_supp, hvi_map⟩ := AffLinearForm.varSupport_applySimpleProj π P[i.val] hwi
  obtain ⟨vj, hvj_supp, hvj_map⟩ := AffLinearForm.varSupport_applySimpleProj π P[j.val] hwj
  have hv_eq : vi = vj := π.var_inj vi vj w hvi_map hvj_map
  subst hv_eq
  have hdisj := hml P hP ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩
    (fun h => hij (Fin.ext (Fin.mk.inj h)))
  exact Finset.disjoint_left.mp hdisj hvi_supp hvj_supp

end Depth3Circuits

/-! ## Section 2: `NP`-Hardness of `t`-Set-Multilinear Superposition (`Observation 1 / 6`) -/

section Observation1Coloring

/-- Canonical list of undirected edges `(u, v)` (`u < v`) of `G : SimpleGraphSpec n`. -/
def undirEdgesList {n : Nat} (G : SimpleGraphSpec n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun u =>
    (List.finRange n).map fun v => (u, v)).filter fun p =>
      decide (p.1.val < p.2.val) && G.adj p.1 p.2

/-- Membership characterization for `undirEdgesList`. -/
theorem mem_undirEdgesList_iff {n : Nat} (G : SimpleGraphSpec n) (u v : Fin n) :
    (u, v) ∈ undirEdgesList G ↔ u.val < v.val ∧ G.adj u v = true := by
  unfold undirEdgesList
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hlt, hadj⟩
    exact ⟨hlt, hadj⟩
  · rintro ⟨hlt, hadj⟩
    exact ⟨⟨u, v, rfl⟩, hlt, hadj⟩

/-- Length upper bound `(undirEdgesList G).length ≤ n * n`. -/
theorem undirEdgesList_length_le {n : Nat} (G : SimpleGraphSpec n) :
    (undirEdgesList G).length ≤ n * n := by
  unfold undirEdgesList
  calc
    (((List.finRange n).flatMap fun u =>
        (List.finRange n).map fun v => (u, v)).filter _).length
        ≤ ((List.finRange n).flatMap fun u =>
            (List.finRange n).map fun v => (u, v)).length := List.length_filter_le _ _
    _ = n * n := by
        simp [List.length_flatMap, List.map_const', List.sum_replicate]

/-- **KNS Observation 1 / STACS Observation 6 Reduction Circuit (`colorSuperposCircuit F G`):**
Product gate `∏_{u : Fin n} x_u` plus one single-factor product gate `(x_u + x_v)` for each
undirected edge `(u, v)` of `G`. -/
def colorSuperposCircuit (F : Type) [Zero F] [One F] {n : Nat}
    (G : SimpleGraphSpec n) : Depth3SPSCircuit F n where
  gates :=
    ((List.finRange n).map (AffLinearForm.ofVar (F := F))) ::
      (undirEdgesList G).map fun e => [AffLinearForm.sumTwoVars (F := F) e.1 e.2]

/-- `colorSuperposCircuit F G` is syntactically multilinear over any nontrivial ring `F`. -/
theorem colorSuperposCircuit_isMultilinear (F : Type) [Zero F] [One F] [NeZero (1 : F)]
    {n : Nat} (G : SimpleGraphSpec n) :
    IsMultilinearSPS (colorSuperposCircuit F G) := by
  intro P hP
  unfold colorSuperposCircuit at hP
  rcases List.mem_cons.mp hP with rfl | htail
  · intro i j hij
    have hi : i.val < n := by simpa using i.isLt
    have hj : j.val < n := by simpa using j.isLt
    simp only [List.getElem_map, List.getElem_finRange]
    rw [AffLinearForm.varSupport_ofVar, AffLinearForm.varSupport_ofVar, Finset.disjoint_singleton]
    intro hEq
    have hv := congrArg (Fin.val : Fin n → Nat) hEq
    simp only [Fin.val_cast] at hv
    exact hij (Fin.ext hv)
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp htail
    intro i j hij
    have hi : i.val = 0 := by have h := i.isLt; simp only [List.length_singleton] at h; omega
    have hj : j.val = 0 := by have h := j.isLt; simp only [List.length_singleton] at h; omega
    exact absurd (Fin.ext (hi.trans hj.symm)) hij

/-- Polynomial top fan-in bound `(colorSuperposCircuit F G).topFanIn ≤ 1 + n * n`. -/
theorem colorSuperposCircuit_topFanIn_le (F : Type) [Zero F] [One F] {n : Nat}
    (G : SimpleGraphSpec n) :
    (colorSuperposCircuit F G).topFanIn ≤ 1 + n * n := by
  unfold colorSuperposCircuit Depth3SPSCircuit.topFanIn
  simp only [List.length_cons, List.length_map]
  have hle := undirEdgesList_length_le G
  omega

/-- **KNS Observation 1 / STACS Observation 6 (`kns16_obs1_superposition_iff_kColorable`):**
For every simple graph `G : SimpleGraphSpec n`, every `t : Nat`, and every nontrivial ring `F`
(in particular every `[Field F]`), `colorSuperposCircuit F G` is a superposition of `t`
set-multilinear depth-three circuits with singleton colors if and only if `G` is `t`-colorable. -/
theorem kns16_obs1_superposition_iff_kColorable (F : Type) [Zero F] [One F] [NeZero (1 : F)]
    {n : Nat} (G : SimpleGraphSpec n) (t : Nat) :
    HasSuperpositionBaseSets (colorSuperposCircuit F G) t ↔ IsKColorable G t := by
  constructor
  · rintro ⟨col, _, hcol⟩
    refine ⟨col, ?_⟩
    intro u v hadj
    have hne : u ≠ v := by
      rintro rfl
      rw [G.irrefl u] at hadj
      exact Bool.noConfusion hadj
    have hlt_or : u.val < v.val ∨ v.val < u.val := by
      have : u.val ≠ v.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with huv | hvu
    · have hmem_e : (u, v) ∈ undirEdgesList G := (mem_undirEdgesList_iff G u v).mpr ⟨huv, hadj⟩
      have hgate : [AffLinearForm.sumTwoVars (F := F) u v] ∈ (colorSuperposCircuit F G).gates :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(u, v), hmem_e, rfl⟩)
      intro heq
      have hu : u ∈ (AffLinearForm.sumTwoVars (F := F) u v).varSupport := by
        rw [AffLinearForm.varSupport_sumTwoVars]; simp
      have hv : v ∈ (AffLinearForm.sumTwoVars (F := F) u v).varSupport := by
        rw [AffLinearForm.varSupport_sumTwoVars]; simp
      exact hne (hcol _ hgate _ List.mem_cons_self u v hu hv heq)
    · have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
      have hmem_e : (v, u) ∈ undirEdgesList G := (mem_undirEdgesList_iff G v u).mpr ⟨hvu, hadj'⟩
      have hgate : [AffLinearForm.sumTwoVars (F := F) v u] ∈ (colorSuperposCircuit F G).gates :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(v, u), hmem_e, rfl⟩)
      intro heq
      have hu : u ∈ (AffLinearForm.sumTwoVars (F := F) v u).varSupport := by
        rw [AffLinearForm.varSupport_sumTwoVars]; simp
      have hv : v ∈ (AffLinearForm.sumTwoVars (F := F) v u).varSupport := by
        rw [AffLinearForm.varSupport_sumTwoVars]; simp
      exact hne (hcol _ hgate _ List.mem_cons_self u v hu hv heq)
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, colorSuperposCircuit_isMultilinear F G, ?_⟩
    intro P hP ℓ hℓ u v hu hv hcol
    unfold colorSuperposCircuit at hP
    rcases List.mem_cons.mp hP with rfl | htail
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hℓ
      rw [AffLinearForm.varSupport_ofVar] at hu hv
      simp only [Finset.mem_singleton] at hu hv
      exact hu.trans hv.symm
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp htail
      have hℓ_eq : ℓ = AffLinearForm.sumTwoVars (F := F) e.1 e.2 := by
        simpa using hℓ
      subst hℓ_eq
      rw [AffLinearForm.varSupport_sumTwoVars] at hu hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hadj : G.adj e.1 e.2 = true := ((mem_undirEdgesList_iff G e.1 e.2).mp he).2
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact absurd hcol (hχ e.1 e.2 hadj)
      · exact absurd hcol.symm (hχ e.1 e.2 hadj)
      · rfl

/-- Join of `G : SimpleGraphSpec n` with a clique `K_r` of `r` universal apex vertices, reducing
`3`-colorability to `(3 + r)`-colorability (`t`-colorability for all `t ≥ 3`). -/
def addApexClique {n : Nat} (G : SimpleGraphSpec n) (r : Nat) : SimpleGraphSpec (n + r) where
  adj u v :=
    if hu : u.val < n then
      if hv : v.val < n then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else true
    else
      if v.val < n then true else decide (u ≠ v)
  symm u v := by
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, ↓reduceDIte]
      exact G.symm _ _
    · simp [hu, hv]
    · simp [hu, hv]
    · simp only [hu, hv, ↓reduceDIte, ↓reduceIte]
      by_cases huv : u = v
      · simp [huv]
      · simp [huv, Ne.symm huv]
  irrefl u := by
    by_cases hu : u.val < n
    · simp only [hu, ↓reduceDIte]
      exact G.irrefl _
    · simp [hu]

/-- Exact equivalence `IsKColorable G k ↔ IsKColorable (addApexClique G r) (k + r)` for all
`k, r : Nat`. -/
theorem isKColorable_addApexClique_iff {n : Nat} (G : SimpleGraphSpec n) (k r : Nat) :
    IsKColorable G k ↔ IsKColorable (addApexClique G r) (k + r) := by
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨fun u =>
      if hu : u.val < n then ⟨(χ ⟨u.val, hu⟩).val, by have := (χ ⟨u.val, hu⟩).isLt; omega⟩
      else ⟨k + (u.val - n), by have := u.isLt; omega⟩, ?_⟩
    intro u v hadj
    unfold addApexClique at hadj
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, ↓reduceDIte] at hadj ⊢
      intro heq
      have hv_eq : (χ ⟨u.val, hu⟩).val = (χ ⟨v.val, hv⟩).val := Fin.mk.inj heq
      exact hχ ⟨u.val, hu⟩ ⟨v.val, hv⟩ hadj (Fin.ext hv_eq)
    · simp only [hu, hv, ↓reduceDIte]
      intro heq
      have hval := congrArg Fin.val heq
      have hlt := (χ ⟨u.val, hu⟩).isLt
      dsimp at hval
      omega
    · simp only [hu, hv, ↓reduceDIte]
      intro heq
      have hval := congrArg Fin.val heq
      have hlt := (χ ⟨v.val, hv⟩).isLt
      dsimp at hval
      omega
    · simp only [hu, hv, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq] at hadj
      simp only [hu, hv, ↓reduceDIte]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      exact hadj (Fin.ext (by omega))
  · rintro ⟨χ, hχ⟩
    -- The `r` apex vertices receive `r` pairwise distinct colors in `Fin (k + r)`.
    let apexColor : Fin r → Fin (k + r) := fun j => χ ⟨n + j.val, by omega⟩
    have hapex_inj : Function.Injective apexColor := by
      intro a b hab
      by_contra hne
      have hadj : (addApexClique G r).adj ⟨n + a.val, by omega⟩ ⟨n + b.val, by omega⟩ = true := by
        unfold addApexClique
        have ha : ¬ (n + a.val < n) := by omega
        have hb : ¬ (n + b.val < n) := by omega
        simp only [ha, hb, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq]
        intro hEq
        have := congrArg Fin.val hEq
        dsimp at this
        exact hne (Fin.ext (by omega))
      exact hχ _ _ hadj hab
    let apexSet : Finset (Fin (k + r)) := Finset.univ.image apexColor
    have hapex_card : apexSet.card = r := by
      rw [Finset.card_image_of_injective _ hapex_inj, Finset.card_univ, Fintype.card_fin]
    let remSet : Finset (Fin (k + r)) := Finset.univ \ apexSet
    have hrem_card : remSet.card = k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hapex_card]
      omega
    have hrem_equiv : remSet ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hrem_card])
    have hnot_apex : ∀ u : Fin n, χ ⟨u.val, by omega⟩ ∈ remSet := by
      intro u
      simp only [remSet, apexSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        not_exists]
      intro j hj
      have hadj : (addApexClique G r).adj ⟨u.val, by omega⟩ ⟨n + j.val, by omega⟩ = true := by
        unfold addApexClique
        have hu : u.val < n := u.isLt
        have hj' : ¬ (n + j.val < n) := by omega
        simp [hu, hj']
      exact hχ _ _ hadj hj.symm
    refine ⟨fun u => hrem_equiv ⟨χ ⟨u.val, by omega⟩, hnot_apex u⟩, ?_⟩
    intro u v hadj heq
    have hsub := hrem_equiv.injective heq
    have hcol : χ ⟨u.val, by omega⟩ = χ ⟨v.val, by omega⟩ := congrArg Subtype.val hsub
    have hadj' : (addApexClique G r).adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = true := by
      unfold addApexClique
      simp [u.isLt, v.isLt, hadj]
    exact hχ _ _ hadj' hcol

/-- **Full `3`-Coloring Reduction to `t`-Superposition for Every `t ≥ 3`:**
Composing `addApexClique G (t - 3)` with `colorSuperposCircuit F` gives an explicit polynomial-size
reduction from `3`-colorability to `t`-set-multilinear superposition for every `t ≥ 3`. -/
theorem kns16_obs1_threeColor_reduces_to_tSuperposition (F : Type) [Zero F] [One F] [NeZero (1 : F)]
    {n : Nat} (G : SimpleGraphSpec n) {t : Nat} (ht : 3 ≤ t) :
    IsKColorable G 3 ↔ HasSuperpositionBaseSets (colorSuperposCircuit F (addApexClique G (t - 3))) t := by
  have h3 : 3 + (t - 3) = t := by omega
  rw [isKColorable_addApexClique_iff G 3 (t - 3), h3]
  exact (kns16_obs1_superposition_iff_kColorable F (addApexClique G (t - 3)) t).symm

end Observation1Coloring

/-! ## Section 3: Evaluation Dimension `Evaldim_S` Over Arbitrary Fields (`Lemmas 8, 11, 12`) -/

section EvaluationDimension

/-- Partial evaluation of `MvPolynomial (Fin n) F` substituting `x_v := α v` for all `v ∈ S` and
leaving `x_v` untouched for `v ∉ S`. -/
noncomputable def partialEval {F : Type} [CommSemiring F] {n : Nat}
    (S : Finset (Fin n)) (α : Fin n → F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval fun v => if v ∈ S then MvPolynomial.C (α v) else MvPolynomial.X v

/-- Action of `partialEval` on a variable `X v`. -/
@[simp] theorem partialEval_X {F : Type} [CommSemiring F] {n : Nat}
    (S : Finset (Fin n)) (α : Fin n → F) (v : Fin n) :
    partialEval S α (MvPolynomial.X v) =
      if v ∈ S then MvPolynomial.C (α v) else MvPolynomial.X v := by
  simp [partialEval]

/-- Action of `partialEval` on a constant `C c`. -/
@[simp] theorem partialEval_C {F : Type} [CommSemiring F] {n : Nat}
    (S : Finset (Fin n)) (α : Fin n → F) (c : F) :
    partialEval S α (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [partialEval]

/-- Polynomial `p` depends only on variables in `U` (`p ∈ MvPolynomial.supported F U` formulated
directly via `MvPolynomial.vars p ⊆ U`). -/
def VarsSubset {F : Type} [CommSemiring F] {n : Nat} (U : Finset (Fin n))
    (p : MvPolynomial (Fin n) F) : Prop :=
  ∀ v ∈ p.vars, v ∈ U

/-- Any `aeval f` fixing every variable occurring in `q` fixes `q`. -/
private theorem aeval_eq_self_of_vars {F : Type} [CommSemiring F] {n : Nat}
    (q : MvPolynomial (Fin n) F) (f : Fin n → MvPolynomial (Fin n) F)
    (hf : ∀ v ∈ q.vars, f v = MvPolynomial.X v) : MvPolynomial.aeval f q = q := by
  classical
  rw [q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hmon : MvPolynomial.monomial d (q.coeff d) =
      MvPolynomial.C (q.coeff d) * ∏ v : Fin n, (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ d v := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    intro v; simp
  rw [hmon, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hdv : d v = 0
  · simp [hdv]
  · have hv_mem : v ∈ q.vars := (MvPolynomial.mem_vars_iff_mem_support v).mpr
      ⟨d, hd, Finsupp.mem_support_iff.mpr hdv⟩
    rw [map_pow, MvPolynomial.aeval_X, hf v hv_mem]

/-- If `p` has no variables in `S`, then `partialEval S α p = p`. -/
theorem partialEval_eq_self_of_disjoint {F : Type} [CommSemiring F] {n : Nat}
    {S : Finset (Fin n)} (α : Fin n → F) {p : MvPolynomial (Fin n) F}
    (hdisj : ∀ v ∈ p.vars, v ∉ S) :
    partialEval S α p = p :=
  aeval_eq_self_of_vars p _ fun v hv => by simp [hdisj v hv]

/-- Restricting exponent vector `d : Fin n →₀ Nat` to coordinates outside `S`. -/
noncomputable def restrictOutside {n : Nat} (S : Finset (Fin n)) (d : Fin n →₀ Nat) :
    Fin n →₀ Nat := by
  classical
  exact Finsupp.equivFunOnFinite.symm fun v => if v ∈ S then 0 else d v

/-- `partialEval S α` on a monomial scales `monomial (restrictOutside S d) 1`. -/
theorem partialEval_monomial {F : Type} [CommSemiring F] {n : Nat}
    (S : Finset (Fin n)) (α : Fin n → F) (d : Fin n →₀ Nat) (c : F) :
    partialEval S α (MvPolynomial.monomial d c) =
      (c * ∏ v ∈ S, α v ^ d v) • MvPolynomial.monomial (restrictOutside S d) (1 : F) := by
  classical
  have hprod : MvPolynomial.monomial d c =
      MvPolynomial.C c * ∏ v : Fin n, (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ d v := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    intro v; simp
  have hprod_out : MvPolynomial.monomial (restrictOutside S d) (1 : F) =
      ∏ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ S),
        (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ d v := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
    · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin n => v ∉ S)]
      have hS : (∏ v ∈ Finset.univ.filter (fun v : Fin n => ¬ v ∉ S),
          (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ restrictOutside S d v) = 1 := by
        refine Finset.prod_eq_one fun v hv => ?_
        have hmem : v ∈ S := by simpa using (Finset.mem_filter.mp hv).2
        simp [restrictOutside, hmem]
      rw [hS, mul_one]
      refine Finset.prod_congr rfl fun v hv => ?_
      have hnmem : v ∉ S := (Finset.mem_filter.mp hv).2
      simp [restrictOutside, hnmem]
    · intro v; simp
  rw [hprod, map_mul, partialEval_C, map_prod]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin n => v ∈ S)]
  have h1 : (∏ v ∈ Finset.univ.filter (fun v : Fin n => v ∈ S),
      partialEval S α ((MvPolynomial.X v : MvPolynomial (Fin n) F) ^ d v)) =
      MvPolynomial.C (∏ v ∈ S, α v ^ d v) := by
    have hf : Finset.univ.filter (fun v : Fin n => v ∈ S) = S := by ext v; simp
    rw [hf, map_prod]
    refine Finset.prod_congr rfl fun v hv => ?_
    simp [hv]
  have h2 : (∏ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ S),
      partialEval S α ((MvPolynomial.X v : MvPolynomial (Fin n) F) ^ d v)) =
      MvPolynomial.monomial (restrictOutside S d) (1 : F) := by
    rw [hprod_out]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hnmem : v ∉ S := (Finset.mem_filter.mp hv).2
    simp [hnmem]
  rw [h1, h2, ← mul_assoc, ← map_mul, MvPolynomial.C_mul']

/-- **Evaluation Subspace (`evalSubspace F S g`):**
The `F`-linear span `{ g|_{∀ v ∈ S, x_v = α v} : α : Fin n → F }` inside `MvPolynomial (Fin n) F`
(KNS Definition 6 / STACS Definition 13). -/
noncomputable def evalSubspace (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (g : MvPolynomial (Fin n) F) :
    Submodule F (MvPolynomial (Fin n) F) :=
  Submodule.span F (Set.range fun α : Fin n → F => partialEval S α g)

/-- `evalSubspace F S g` is contained in the finite-dimensional span of `{X^{d|_{Sᶜ}} : d ∈ supp g}`. -/
theorem evalSubspace_le_supportSpan (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (g : MvPolynomial (Fin n) F) :
    evalSubspace F S g ≤
      Submodule.span F (Set.image (fun d =>
        MvPolynomial.monomial (restrictOutside S d) (1 : F)) (g.support : Set (Fin n →₀ Nat))) := by
  rw [evalSubspace, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  dsimp only
  rw [show partialEval S α g = partialEval S α (∑ d ∈ g.support, MvPolynomial.monomial d (g.coeff d))
    from congrArg _ g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [partialEval_monomial]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hd))

/-- Every `evalSubspace F S g` is finite-dimensional over `F`. -/
instance evalSubspace_finite (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (g : MvPolynomial (Fin n) F) :
    Module.Finite F (evalSubspace F S g) := by
  have hfin : Module.Finite F
      (Submodule.span F (Set.image (fun d =>
        MvPolynomial.monomial (restrictOutside S d) (1 : F)) (g.support : Set (Fin n →₀ Nat)))) :=
    FiniteDimensional.span_of_finite F ((Finset.finite_toSet g.support).image _)
  exact Module.Finite.of_injective
    (Submodule.inclusion (evalSubspace_le_supportSpan F S g))
    (Submodule.inclusion_injective _)

/-- **Evaluation Dimension (`evalDim F S g`, KNS Definition 6 / STACS Definition 13):**
`dim_F (span_F { g|_{S = α} : α : S → F })` over an arbitrary `[Field F]`. -/
noncomputable def evalDim (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (g : MvPolynomial (Fin n) F) : Nat :=
  Module.finrank F (evalSubspace F S g)

/-- **KNS Lemma 8(1) / STACS Lemma 15(1) (`kns16_lemma8_evalDim_add`):**
Evaluation dimension is subadditive: `evalDim F S (g₁ + g₂) ≤ evalDim F S g₁ + evalDim F S g₂`. -/
theorem kns16_lemma8_evalDim_add (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (g₁ g₂ : MvPolynomial (Fin n) F) :
    evalDim F S (g₁ + g₂) ≤ evalDim F S g₁ + evalDim F S g₂ := by
  have hle : evalSubspace F S (g₁ + g₂) ≤ evalSubspace F S g₁ ⊔ evalSubspace F S g₂ := by
    rw [evalSubspace, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    dsimp only
    rw [map_add]
    exact Submodule.add_mem_sup
      (Submodule.subset_span ⟨α, rfl⟩)
      (Submodule.subset_span ⟨α, rfl⟩)
  unfold evalDim
  calc
    Module.finrank F (evalSubspace F S (g₁ + g₂))
        ≤ Module.finrank F ↥(evalSubspace F S g₁ ⊔ evalSubspace F S g₂) :=
      Submodule.finrank_mono hle
    _ ≤ Module.finrank F (evalSubspace F S g₁) + Module.finrank F (evalSubspace F S g₂) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (evalSubspace F S g₁) (evalSubspace F S g₂)
      omega

/-- Monotonicity of `evalDim` under any `F`-algebra endomorphism `φ` fixing every `v ∈ S` and
sending every `v ∉ S` into `F[Sᶜ]`. -/
theorem evalDim_le_of_fixing_hom (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F)
    (hfix : ∀ v ∈ S, φ (MvPolynomial.X v) = MvPolynomial.X v)
    (hout : ∀ v ∉ S, ∀ w ∈ (φ (MvPolynomial.X v)).vars, w ∉ S)
    (g : MvPolynomial (Fin n) F) :
    evalDim F S (φ g) ≤ evalDim F S g := by
  have hcomm : ∀ α : Fin n → F, partialEval S α (φ g) = φ (partialEval S α g) := by
    intro α
    have hcomp : (partialEval S α).comp φ = φ.comp (partialEval S α) := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, partialEval_X]
      by_cases hv : v ∈ S
      · simp [hv, hfix v hv]
      · simp only [hv, ↓reduceIte]
        exact partialEval_eq_self_of_disjoint α (hout v hv)
    exact congrArg (fun f => f g) hcomp
  have hle : evalSubspace F S (φ g) ≤ Submodule.map φ.toLinearMap (evalSubspace F S g) := by
    rw [evalSubspace, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    dsimp only
    rw [hcomm α]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨α, rfl⟩)
  unfold evalDim
  calc
    Module.finrank F (evalSubspace F S (φ g))
        ≤ Module.finrank F ↥(Submodule.map φ.toLinearMap (evalSubspace F S g)) :=
      Submodule.finrank_mono hle
    _ ≤ Module.finrank F (evalSubspace F S g) :=
      Submodule.finrank_map_le φ.toLinearMap (evalSubspace F S g)

/-- Restricting `S \ Z := 0` (for `Z ⊆ S`) cannot increase evaluation dimension:
`evalDim F Z (partialEval (S \ Z) 0 g) ≤ evalDim F S g`. -/
theorem evalDim_subset_zero_le (F : Type) [Field F] {n : Nat}
    {Z S : Finset (Fin n)} (hZS : Z ⊆ S) (g : MvPolynomial (Fin n) F) :
    evalDim F Z (partialEval (S \ Z) 0 g) ≤ evalDim F S g := by
  classical
  have hle : evalSubspace F Z (partialEval (S \ Z) 0 g) ≤ evalSubspace F S g := by
    rw [evalSubspace, Submodule.span_le]
    rintro _ ⟨β, rfl⟩
    dsimp only
    let α : Fin n → F := fun v => if v ∈ Z then β v else 0
    have hcomp : (partialEval Z β).comp (partialEval (S \ Z) 0) = partialEval S α := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, partialEval_X]
      by_cases hvZ : v ∈ Z
      · have hvS : v ∈ S := hZS hvZ
        have hnot : v ∉ S \ Z := by simp [hvZ]
        simp [hvZ, hvS, hnot, α]
      · by_cases hvS : v ∈ S
        · have hmem : v ∈ S \ Z := Finset.mem_sdiff.mpr ⟨hvS, hvZ⟩
          simp [hvZ, hvS, hmem, α]
        · have hnot : v ∉ S \ Z := by simp [hvS]
          simp [hvZ, hvS, hnot]
    have heq : partialEval Z β (partialEval (S \ Z) 0 g) = partialEval S α g :=
      congrArg (fun f => f g) hcomp
    rw [heq]
    exact Submodule.subset_span ⟨α, rfl⟩
  exact Submodule.finrank_mono hle

/-- Subset Möbius inversion identity over any commutative ring `R` on `Y.powerset`. -/
theorem finset_mobius_inversion {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {α : Type} [DecidableEq α] (g : Finset α → M) (A : Finset α) :
    ∑ B ∈ A.powerset, ((-1 : R) ^ (A.card - B.card)) • (∑ T ∈ B.powerset, g T) = g A := by
  classical
  simp_rw [Finset.smul_sum]
  have hswap :
      (∑ B ∈ A.powerset, ∑ T ∈ B.powerset, ((-1 : R) ^ (A.card - B.card)) • g T) =
      ∑ T ∈ A.powerset, (∑ B ∈ A.powerset.filter (fun B => T ⊆ B),
        (-1 : R) ^ (A.card - B.card)) • g T := by
    have h1 : ∀ B ∈ A.powerset,
        ∑ T ∈ B.powerset, ((-1 : R) ^ (A.card - B.card)) • g T =
        ∑ T ∈ A.powerset, if T ⊆ B then ((-1 : R) ^ (A.card - B.card)) • g T else 0 := by
      intro B hB
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hTB => ⟨hTB.trans (Finset.mem_powerset.mp hB), hTB⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_smul, ← Finset.sum_filter]
  rw [hswap]
  rw [Finset.sum_eq_single A]
  · have hfilt : A.powerset.filter (fun B => A ⊆ B) = {A} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
    rw [hfilt]
    simp
  · intro T hT hne
    have hTA : T ⊆ A := Finset.mem_powerset.mp hT
    have hne_sdiff : (A \ T).Nonempty := Finset.sdiff_nonempty.mpr fun hAT =>
      hne (Finset.Subset.antisymm hTA hAT)
    have hbij : (∑ B ∈ A.powerset.filter (fun B => T ⊆ B), (-1 : R) ^ (A.card - B.card)) =
        ∑ D ∈ (A \ T).powerset, (-1 : R) ^ D.card := by
      refine Finset.sum_bij (fun B _ => A \ B) ?_ ?_ ?_ ?_
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
        exact Finset.sdiff_subset_sdiff le_rfl hB.2
      · intro B₁ hB₁ B₂ hB₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hB₁ hB₂
        have h1 := Finset.sdiff_sdiff_eq_self hB₁.1
        have h2 := Finset.sdiff_sdiff_eq_self hB₂.1
        rw [← h1, ← h2, heq]
      · intro D hD
        have hDsub : D ⊆ A \ T := Finset.mem_powerset.mp hD
        have hDA : D ⊆ A := hDsub.trans Finset.sdiff_subset
        have hDT : Disjoint D T := Disjoint.mono_left hDsub Finset.sdiff_disjoint
        refine ⟨A \ D, ?_, Finset.sdiff_sdiff_eq_self hDA⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.sdiff_subset, Finset.subset_sdiff.mpr ⟨hTA, hDT.symm⟩⟩
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_powerset] at hB
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB.1]
    rw [hbij]
    have hzero : (∑ D ∈ (A \ T).powerset, (-1 : R) ^ D.card) = 0 := by
      have hpow : (∑ D ∈ (A \ T).powerset, (-1 : R) ^ D.card) =
          ∏ _x ∈ (A \ T), ((-1 : R) + (1 : R)) := by
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun D _ => ?_
        simp
      rw [hpow, neg_add_cancel]
      exact Finset.prod_eq_zero hne_sdiff.choose_spec rfl
    rw [hzero, zero_smul]
  · intro hA
    exact absurd (Finset.mem_powerset_self A) hA

/-- **KNS Lemma 11 / STACS Lemma 22 (`kns16_lemma11_evalDim_multilinear_indep`):**
Over every `[Field F]`, if `{ g T : T ∈ Y.powerset }` is an `F`-linearly independent family of
polynomials avoiding all variables in `Y`, then
`evalDim F Y (∑ T ∈ Y.powerset, (∏ y ∈ T, X y) * g T) = 2 ^ Y.card`. -/
theorem kns16_lemma11_evalDim_multilinear_indep (F : Type) [Field F] {n : Nat}
    (Y : Finset (Fin n)) (g : Finset (Fin n) → MvPolynomial (Fin n) F)
    (hfree : ∀ T ∈ Y.powerset, ∀ v ∈ (g T).vars, v ∉ Y)
    (hindep : LinearIndependent F (fun T : Y.powerset => g T.val)) :
    evalDim F Y (∑ T ∈ Y.powerset, (∏ y ∈ T, MvPolynomial.X y) * g T) = 2 ^ Y.card := by
  classical
  let P : MvPolynomial (Fin n) F := ∑ T ∈ Y.powerset, (∏ y ∈ T, MvPolynomial.X y) * g T
  have heval_formula : ∀ α : Fin n → F,
      partialEval Y α P = ∑ T ∈ Y.powerset, (∏ y ∈ T, α y) • g T := by
    intro α
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [map_mul, map_prod, partialEval_eq_self_of_disjoint α (hfree T hT)]
    have hprod : (∏ y ∈ T, partialEval Y α (MvPolynomial.X y)) = MvPolynomial.C (∏ y ∈ T, α y) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun y hy => ?_
      have hyY : y ∈ Y := Finset.mem_powerset.mp hT hy
      simp [hyY]
    rw [hprod, MvPolynomial.C_mul']
  -- Exact equality of subspaces `evalSubspace F Y P = span { g T | T ∈ Y.powerset }`.
  have hsub_eq : evalSubspace F Y P = Submodule.span F (Set.range fun T : Y.powerset => g T.val) := by
    apply le_antisymm
    · rw [evalSubspace, Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      dsimp only
      rw [heval_formula α]
      refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨T, hT⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨A, hA⟩, rfl⟩
      dsimp only
      have hmob := finset_mobius_inversion (R := F) g A
      rw [← hmob]
      refine Submodule.sum_mem _ fun B hB => Submodule.smul_mem _ _ ?_
      have hBY : B ⊆ Y := (Finset.mem_powerset.mp hB).trans (Finset.mem_powerset.mp hA)
      let αB : Fin n → F := fun v => if v ∈ B then 1 else 0
      have hvalB : partialEval Y αB P = ∑ T ∈ B.powerset, g T := by
        rw [heval_formula αB]
        rw [← Finset.sum_subset (Finset.powerset_mono.mpr hBY)]
        · refine Finset.sum_congr rfl fun T hT => ?_
          have h1 : (∏ y ∈ T, αB y) = 1 := Finset.prod_eq_one fun y hy => by
            simp [αB, Finset.mem_powerset.mp hT hy]
          rw [h1, one_smul]
        · intro T _ hnot
          have hex : ∃ y ∈ T, y ∉ B := by
            by_contra hall
            push Not at hall
            exact hnot (Finset.mem_powerset.mpr hall)
          obtain ⟨y, hyT, hyB⟩ := hex
          have h0 : (∏ w ∈ T, αB w) = 0 := Finset.prod_eq_zero hyT (by simp [αB, hyB])
          rw [h0, zero_smul]
      rw [← hvalB]
      exact Submodule.subset_span ⟨αB, rfl⟩
  unfold evalDim
  change Module.finrank F (evalSubspace F Y P) = 2 ^ Y.card
  rw [hsub_eq, finrank_span_eq_card hindep]
  have hcard_p : Fintype.card Y.powerset = Y.powerset.card := Fintype.card_coe Y.powerset
  rw [hcard_p, Finset.card_powerset]

/-- Helper: variables of `MvPolynomial.X v` are contained in `{v}`. -/
theorem vars_X_subset {F : Type} [CommSemiring F] {n : Nat} (v : Fin n) :
    (MvPolynomial.X v : MvPolynomial (Fin n) F).vars ⊆ {v} := by
  classical
  intro w hw
  obtain ⟨d, hd, hdw⟩ := (MvPolynomial.mem_vars_iff_mem_support w).mp hw
  rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_monomial] at hd
  have hdeq : d = Finsupp.single v 1 := by
    by_contra hne; simp [Ne.symm hne] at hd
  subst hdeq
  have hwv : w = v := by simp at hdw; exact hdw
  exact Finset.mem_singleton.mpr hwv

/-- Helper: variables of a finite product are contained in the union of factor variables. -/
theorem vars_prod_subset_biUnion {F : Type} [CommSemiring F] {n : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) :
    (∏ i ∈ s, f i).vars ⊆ s.biUnion fun i => (f i).vars := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.biUnion_insert]
      exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union_right ih)

/-- Helper: distinct multilinear monomials `∏ i ∈ T, X (v i)` for injective `v : I → Fin n` are
`F`-linearly independent over any `[Field F]`. -/
theorem linearIndependent_prod_X_powerset {F : Type} [Field F] {n : Nat}
    {I : Finset (Fin n)} (v : Fin n → Fin n)
    (hv_inj : Set.InjOn v (I : Set (Fin n))) :
    LinearIndependent F (fun T : I.powerset =>
      (∏ i ∈ I \ T.val, (MvPolynomial.X (v i) : MvPolynomial (Fin n) F))) := by
  classical
  let degOf (T : I.powerset) : Fin n →₀ Nat :=
    Finsupp.equivFunOnFinite.symm fun w => if w ∈ (I \ T.val).image v then 1 else 0
  have hmon : ∀ T : I.powerset,
      (∏ i ∈ I \ T.val, (MvPolynomial.X (v i) : MvPolynomial (Fin n) F)) =
      MvPolynomial.monomial (degOf T) (1 : F) := by
    intro T
    have hprod_img : (∏ i ∈ I \ T.val, (MvPolynomial.X (v i) : MvPolynomial (Fin n) F)) =
        ∏ w ∈ (I \ T.val).image v, MvPolynomial.X w :=
      (Finset.prod_image fun a ha b hb hab =>
        hv_inj (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab).symm
    rw [hprod_img, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w : Fin n => w ∈ (I \ T.val).image v)]
    have hf1 : Finset.univ.filter (fun w : Fin n => w ∈ (I \ T.val).image v) = (I \ T.val).image v := by
      ext w; simp
    rw [hf1]
    have h1 : (∏ w ∈ (I \ T.val).image v, (MvPolynomial.X w : MvPolynomial (Fin n) F) ^ degOf T w) =
        ∏ w ∈ (I \ T.val).image v, MvPolynomial.X w :=
      Finset.prod_congr rfl fun w hw => by
        have hdw : degOf T w = 1 := by change (if w ∈ (I \ T.val).image v then 1 else 0) = 1; simp [hw]
        rw [hdw, pow_one]
    have h2 : (∏ w ∈ Finset.univ.filter (fun w : Fin n => w ∉ (I \ T.val).image v),
        (MvPolynomial.X w : MvPolynomial (Fin n) F) ^ degOf T w) = 1 :=
      Finset.prod_eq_one fun w hw => by
        have hdw : degOf T w = 0 := by
          change (if w ∈ (I \ T.val).image v then 1 else 0) = 0; simp [(Finset.mem_filter.mp hw).2]
        rw [hdw, pow_zero]
    rw [h1, h2, mul_one]
  have hdeg_inj : Function.Injective degOf := by
    intro T₁ T₂ hEq
    have himg : (I \ T₁.val).image v = (I \ T₂.val).image v := by
      ext w
      have hval : (if w ∈ (I \ T₁.val).image v then (1 : Nat) else 0) =
          (if w ∈ (I \ T₂.val).image v then 1 else 0) := congrArg (fun d : Fin n →₀ Nat => d w) hEq
      by_cases h1 : w ∈ (I \ T₁.val).image v <;> by_cases h2 : w ∈ (I \ T₂.val).image v <;>
        simp [h1, h2] at hval ⊢
    have hsdiff : I \ T₁.val = I \ T₂.val := by
      ext i; constructor <;> intro hi
      · obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem v hi)
        exact (hv_inj (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hi).1 hjv) ▸ hj
      · obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_image_of_mem v hi)
        exact (hv_inj (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hi).1 hjv) ▸ hj
    apply Subtype.ext
    rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp T₁.property),
      ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp T₂.property), hsdiff]
  rw [linearIndependent_iff']
  intro s c hsum T hT
  have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (degOf T)) hsum
  simp only [map_sum, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_smul, smul_eq_mul,
    map_zero] at hcoeff
  rw [Finset.sum_eq_single T] at hcoeff
  · simp [hmon T, MvPolynomial.coeff_monomial] at hcoeff; exact hcoeff
  · intro T' _ hne
    have hne' : degOf T' ≠ degOf T := fun h => hne (hdeg_inj h)
    simp [hmon T', MvPolynomial.coeff_monomial, hne']
  · exact fun hnot => absurd hT hnot

/-- **Unified Zero-Substitution Partially-Touched Product Lower Bound
(`evalDim_partially_touched_product_lb`):**
Over every `[Field F]`, suppose `P = (∏ i ∈ I, (1 + X (z i) + X (v i) + r i)) * f` where:
- `z` injects `I` onto `Z = I.image z`,
- `v` injects `I` into `Zᶜ`,
- every `r i` avoids both `Z` and `I.image v`,
- `f ≠ 0` avoids `Z`.
Then applying the `Z`-fixing ring automorphism `X (v i) ↦ X (v i) - (1 + r i)` and Lemma 11 yields
`2 ^ I.card ≤ evalDim F Z P`. -/
theorem evalDim_partially_touched_product_lb (F : Type) [Field F] {n : Nat}
    (I : Finset (Fin n)) (z v : Fin n → Fin n)
    (r : Fin n → MvPolynomial (Fin n) F) (f : MvPolynomial (Fin n) F)
    (hz_inj : Set.InjOn z (I : Set (Fin n)))
    (hv_inj : Set.InjOn v (I : Set (Fin n)))
    (hv_notZ : ∀ i ∈ I, v i ∉ I.image z)
    (hr_avoid : ∀ i ∈ I, ∀ w ∈ (r i).vars, w ∉ I.image z ∧ w ∉ I.image v)
    (hf_avoid : ∀ w ∈ f.vars, w ∉ I.image z)
    (hf_ne : f ≠ 0) :
    2 ^ I.card ≤ evalDim F (I.image z)
      ((∏ i ∈ I, (1 + MvPolynomial.X (z i) + MvPolynomial.X (v i) + r i)) * f) := by
  classical
  let Z : Finset (Fin n) := I.image z
  let V : Finset (Fin n) := I.image v
  let preV (w : Fin n) : MvPolynomial (Fin n) F :=
    if h : ∃ i ∈ I, v i = w then 1 + r (Classical.choose h) else 0
  have hpreV_eq : ∀ i ∈ I, preV (v i) = 1 + r i := by
    intro i hi
    have hex : ∃ j ∈ I, v j = v i := ⟨i, hi, rfl⟩
    dsimp only [preV]; simp only [hex, ↓reduceDIte]
    rw [hv_inj (Classical.choose_spec hex).1 hi (Classical.choose_spec hex).2]
  have hpreV_vars : ∀ w : Fin n, ∀ u ∈ (preV w).vars, u ∉ Z ∧ u ∉ V := by
    intro w u hu
    dsimp only [preV] at hu
    split_ifs at hu with hex
    · have hsub := MvPolynomial.vars_add_subset (1 : MvPolynomial (Fin n) F) (r (Classical.choose hex)) hu
      simp only [MvPolynomial.vars_one, Finset.empty_union] at hsub
      exact hr_avoid _ (Classical.choose_spec hex).1 u hsub
    · simp at hu
  let φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
    MvPolynomial.aeval fun w => MvPolynomial.X w - preV w
  let ψ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
    MvPolynomial.aeval fun w => MvPolynomial.X w + preV w
  have hpreV_notV : ∀ w u, u ∈ (preV w).vars → preV u = 0 := fun w u hu => by
    have hnot : ¬ ∃ i ∈ I, v i = u := fun ⟨i, hi, heq⟩ =>
      (hpreV_vars w u hu).2 (Finset.mem_image.mpr ⟨i, hi, heq⟩)
    simp [preV, hnot]
  have hφ_preV : ∀ w : Fin n, φ (preV w) = preV w := fun w =>
    aeval_eq_self_of_vars (preV w) _ fun u hu => by simp [hpreV_notV w u hu]
  have hψ_preV : ∀ w : Fin n, ψ (preV w) = preV w := fun w =>
    aeval_eq_self_of_vars (preV w) _ fun u hu => by simp [hpreV_notV w u hu]
  have hψφ : ∀ p : MvPolynomial (Fin n) F, ψ (φ p) = p := fun p => by
    have hcomp : ψ.comp φ = AlgHom.id F (MvPolynomial (Fin n) F) := MvPolynomial.algHom_ext fun w => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, MvPolynomial.aeval_X, map_sub]
      rw [hψ_preV w]; simp [ψ]
    exact congrArg (fun h => h p) hcomp
  have hφ_fixZ : ∀ w ∈ Z, φ (MvPolynomial.X w) = MvPolynomial.X w := fun w hw => by
    have hnot : ¬ ∃ i ∈ I, v i = w := fun ⟨i, hi, heq⟩ => hv_notZ i hi (heq ▸ hw)
    simp [φ, preV, hnot]
  have hφ_outZ : ∀ w ∉ Z, ∀ u ∈ (φ (MvPolynomial.X w)).vars, u ∉ Z := by
    intro w hw u hu
    simp only [φ, MvPolynomial.aeval_X, sub_eq_add_neg] at hu
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset (MvPolynomial.X w) (-preV w) hu) with h1 | h2
    · exact (Finset.mem_singleton.mp (vars_X_subset w h1)) ▸ hw
    · rw [MvPolynomial.vars_neg] at h2; exact (hpreV_vars w u h2).1
  have hφ_le : evalDim F Z
      (φ ((∏ i ∈ I, (1 + MvPolynomial.X (z i) + MvPolynomial.X (v i) + r i)) * f)) ≤
      evalDim F Z ((∏ i ∈ I, (1 + MvPolynomial.X (z i) + MvPolynomial.X (v i) + r i)) * f) :=
    evalDim_le_of_fixing_hom F Z φ hφ_fixZ hφ_outZ _
  have hφ_r : ∀ i ∈ I, φ (r i) = r i := fun i hi => by
    have h1 := hφ_preV (v i); rw [hpreV_eq i hi, map_add, map_one] at h1; exact add_left_cancel h1
  have hφ_prod : φ ((∏ i ∈ I, (1 + MvPolynomial.X (z i) + MvPolynomial.X (v i) + r i)) * f) =
      (∏ i ∈ I, (MvPolynomial.X (z i) + MvPolynomial.X (v i))) * φ f := by
    rw [map_mul, map_prod]; congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [map_add, map_add, map_add, map_one, hφ_fixZ (z i) (Finset.mem_image_of_mem z hi), hφ_r i hi]
    have hv_eq : φ (MvPolynomial.X (v i)) = MvPolynomial.X (v i) - (1 + r i) := by
      simp [φ, hpreV_eq i hi]
    rw [hv_eq]; ring
  have hφf_ne : φ f ≠ 0 := fun h0 => hf_ne (by have := hψφ f; rw [h0, map_zero] at this; exact this.symm)
  have hφf_avoid : ∀ u ∈ (φ f).vars, u ∉ Z := by
    intro u hu
    rw [f.as_sum, map_sum] at hu
    obtain ⟨d, hd, hud⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hu)
    have hmon : MvPolynomial.monomial d (f.coeff d) =
        MvPolynomial.C (f.coeff d) * ∏ w : Fin n, (MvPolynomial.X w : MvPolynomial (Fin n) F) ^ d w := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]; intro w; simp
    rw [hmon, map_mul, map_prod] at hud
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hud) with hC | hP
    · simp [φ] at hC
    · obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion _ _ hP)
      by_cases hdw : d w = 0
      · simp [hdw] at huw
      · have hw_f : w ∈ f.vars := (MvPolynomial.mem_vars_iff_mem_support w).mpr
          ⟨d, hd, Finsupp.mem_support_iff.mpr hdw⟩
        rw [map_pow] at huw
        exact hφ_outZ w (hf_avoid w hw_f) u (MvPolynomial.vars_pow _ _ huw)
  -- Expand `(∏ i ∈ I, (X (z i) + X (v i))) * φ f` over `Z.powerset` and apply Lemma 11.
  let eZ : Finset (Fin n) → Finset (Fin n) := fun S => I.filter fun i => z i ∈ S
  let gCoef : Finset (Fin n) → MvPolynomial (Fin n) F := fun S =>
    (∏ i ∈ I \ eZ S, MvPolynomial.X (v i)) * φ f
  have heZ_img : ∀ T ∈ I.powerset, eZ (T.image z) = T := by
    intro T hT
    ext i
    simp only [eZ, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hiI, j, hjT, hjz⟩
      have hji : j = i := hz_inj (Finset.mem_powerset.mp hT hjT) hiI hjz
      exact hji ▸ hjT
    · intro hiT
      exact ⟨Finset.mem_powerset.mp hT hiT, i, hiT, rfl⟩
  have himg_eZ : ∀ S ∈ Z.powerset, (eZ S).image z = S := by
    intro S hS
    ext w
    simp only [Finset.mem_image, eZ, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hiS⟩, rfl⟩
      exact hiS
    · intro hwS
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hS hwS)
      exact ⟨i, ⟨hiI, hwS⟩, rfl⟩
  have hexpand :
      (∏ i ∈ I, (MvPolynomial.X (z i) + MvPolynomial.X (v i))) * φ f =
      ∑ S ∈ Z.powerset, (∏ w ∈ S, MvPolynomial.X w) * gCoef S := by
    rw [Finset.prod_add, Finset.sum_mul]
    refine Finset.sum_bij (fun T _ => T.image z) ?_ ?_ ?_ ?_
    · intro T hT
      exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hT))
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [← heZ_img T₁ hT₁, ← heZ_img T₂ hT₂, heq]
    · intro S hS
      refine ⟨eZ S, Finset.mem_powerset.mpr (Finset.filter_subset _ I), himg_eZ S hS⟩
    · intro T hT
      dsimp only [gCoef]
      rw [heZ_img T hT]
      have hzprod : (∏ w ∈ T.image z, (MvPolynomial.X w : MvPolynomial (Fin n) F)) =
          ∏ i ∈ T, MvPolynomial.X (z i) :=
        Finset.prod_image fun a ha b hb hab =>
          hz_inj (Finset.mem_powerset.mp hT ha) (Finset.mem_powerset.mp hT hb) hab
      rw [hzprod, mul_assoc]
  have hg_avoid : ∀ S ∈ Z.powerset, ∀ u ∈ (gCoef S).vars, u ∉ Z := by
    intro S _ u hu
    have hmul := MvPolynomial.vars_mul _ _ hu
    rcases Finset.mem_union.mp hmul with h1 | h2
    · obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion _ _ h1)
      have huv : u = v i := Finset.mem_singleton.mp (vars_X_subset (v i) hui)
      exact huv ▸ hv_notZ i (Finset.mem_sdiff.mp hi).1
    · exact hφf_avoid u h2
  have hg_indep : LinearIndependent F (fun S : Z.powerset => gCoef S.val) := by
    have hbase := linearIndependent_prod_X_powerset (F := F) (I := I) v hv_inj
    -- Multiply linearly independent monomials by nonzero `φ f` in the integral domain `MvPolynomial`.
    rw [linearIndependent_iff'] at hbase ⊢
    intro s c hsum S hS
    have hfactor : (∑ x ∈ s, c x • gCoef x.val) =
        (∑ x ∈ s, c x • (∏ i ∈ I \ eZ x.val, (MvPolynomial.X (v i) : MvPolynomial (Fin n) F))) *
          φ f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [gCoef]
      rw [smul_mul_assoc]
    rw [hfactor] at hsum
    have hzero : (∑ x ∈ s, c x •
        (∏ i ∈ I \ eZ x.val, (MvPolynomial.X (v i) : MvPolynomial (Fin n) F))) = 0 :=
      (mul_eq_zero.mp hsum).resolve_right hφf_ne
    -- Reindex via bijection `S ↦ ⟨eZ S, _⟩ : Z.powerset ≃ I.powerset`.
    let ePow : Z.powerset → I.powerset := fun x =>
      ⟨eZ x.val, Finset.mem_powerset.mpr (Finset.filter_subset _ I)⟩
    have hePow_inj : Function.Injective ePow := by
      intro x y hxy
      apply Subtype.ext
      have hval : eZ x.val = eZ y.val := congrArg Subtype.val hxy
      rw [← himg_eZ x.val x.property, ← himg_eZ y.val y.property, hval]
    let c' : I.powerset → F := fun T =>
      if h : ∃ x ∈ s, ePow x = T then c (Classical.choose h) else 0
    have hc'_eq : ∀ x ∈ s, c' (ePow x) = c x := by
      intro x hx
      have hex : ∃ y ∈ s, ePow y = ePow x := ⟨x, hx, rfl⟩
      dsimp only [c']
      simp only [hex, ↓reduceDIte]
      have hch := Classical.choose_spec hex
      rw [hePow_inj hch.2]
    have hsum' : ∑ T ∈ s.image ePow, c' T •
        (∏ i ∈ I \ T.val, (MvPolynomial.X (v i) : MvPolynomial (Fin n) F)) = 0 := by
      rw [Finset.sum_image (fun a _ b _ hab => hePow_inj hab)]
      refine (Finset.sum_congr rfl fun x hx => ?_).trans hzero
      rw [hc'_eq x hx]
    have hc0 := hbase (s.image ePow) c' hsum' (ePow S) (Finset.mem_image_of_mem ePow hS)
    rwa [hc'_eq S hS] at hc0
  have hZcard : Z.card = I.card := Finset.card_image_of_injOn hz_inj
  have hlem11 := kns16_lemma11_evalDim_multilinear_indep F Z gCoef hg_avoid hg_indep
  rw [hZcard] at hlem11
  rw [hφ_prod, hexpand] at hφ_le
  rw [hlem11] at hφ_le
  exact hφ_le

/-- Helper: variables appearing in `B.evalLayerList MvPolynomial.C MvPolynomial.X ks` belong to
`ks.map B.order.posToVar`. -/
theorem evalLayerList_vars_subset {F : Type} [CommRing F] {n w : Nat}
    (B : ROABP F n w) (ks : List (Fin n)) (i j : Fin w) :
    ∀ v ∈ (B.evalLayerList MvPolynomial.C MvPolynomial.X ks i j).vars,
      ∃ k ∈ ks, B.order.posToVar k = v := by
  induction ks generalizing i j with
  | nil =>
      intro v hv
      unfold ROABP.evalLayerList prodMatList at hv
      simp only [List.map_nil, Matrix.one_apply] at hv
      by_cases hij : i = j <;> simp [hij] at hv
  | cons k ks ih =>
      intro v hv
      change v ∈ ((evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar k)) (B.layers k) *
        B.evalLayerList MvPolynomial.C MvPolynomial.X ks) i j).vars at hv
      rw [Matrix.mul_apply] at hv
      obtain ⟨r, _, hvr⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv)
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvr) with hhead | htail
      · have hmp : ∀ (mp : MatPoly F w) (a b : Fin w) (u : Fin n),
            u ∈ (evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar k)) mp a b).vars →
            u = B.order.posToVar k := by
          intro mp
          induction mp with
          | nil => intro a b u hu; simp [evalMatPoly] at hu
          | cons A As ihmp =>
              intro a b u hu
              simp only [evalMatPoly, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
                smul_eq_mul] at hu
              rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with hA | hAs
              · simp at hA
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hAs) with hX | hrec
                · exact Finset.mem_singleton.mp (vars_X_subset _ hX)
                · exact ihmp a b u hrec
        exact ⟨k, List.mem_cons_self, (hmp (B.layers k) i r v hhead).symm⟩
      · obtain ⟨k', hk', hkv⟩ := ih r j v htail
        exact ⟨k', List.mem_cons_of_mem k hk', hkv⟩

/-- Prefix variable subset `S_i = { B.order.posToVar k : k.val < i }` of an `ROABP`. -/
def roabpPrefixSet {n : Nat} (σ : VarOrder n) (i : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => (σ.varToPos v).val < i

/-- Exact cardinality `(roabpPrefixSet σ i).card = i` for every `i ≤ n`. -/
theorem roabpPrefixSet_card {n : Nat} (σ : VarOrder n) {i : Nat} (hi : i ≤ n) :
    (roabpPrefixSet σ i).card = i := by
  unfold roabpPrefixSet
  calc
    (Finset.univ.filter fun v : Fin n => (σ.varToPos v).val < i).card
        = (Finset.univ : Finset (Fin i)).card := by
          refine Finset.card_bij (fun v hv =>
            ⟨(σ.varToPos v).val, (Finset.mem_filter.mp hv).2⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro a _ b _ hab
            have hval := congrArg Fin.val hab
            exact σ.varToPos_injective (Fin.ext hval)
          · intro j _
            refine ⟨σ.posToVar ⟨j.val, Nat.lt_of_lt_of_le j.isLt hi⟩, ?_, ?_⟩
            · simp [σ.left_inv, j.isLt]
            · apply Fin.ext; simp [σ.left_inv]
    _ = i := by simp

/-- **KNS Lemma 12 / STACS Lemma 23 (`kns16_lemma12_roabp_evalDim_le`):**
Over every `[Field F]`, if `B : ROABP F n w` computes `g` (`B.toMvPoly = g`), then for every
`i ≤ n`, the prefix variable set `S = roabpPrefixSet B.order i` has `S.card = i` and
`evalDim F S g ≤ w`. -/
theorem kns16_lemma12_roabp_evalDim_le {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (i : Nat) (hi : i ≤ n) :
    (roabpPrefixSet B.order i).card = i ∧ evalDim F (roabpPrefixSet B.order i) B.toMvPoly ≤ w := by
  classical
  refine ⟨roabpPrefixSet_card B.order hi, ?_⟩
  let S := roabpPrefixSet B.order i
  let suffVec : Fin w → MvPolynomial (Fin n) F :=
    (B.evalLayerList MvPolynomial.C MvPolynomial.X ((List.finRange n).drop i)) *ᵥ
      (fun j => MvPolynomial.C (B.final j))
  have hsuff_disj : ∀ q : Fin w, ∀ v ∈ (suffVec q).vars, v ∉ S := by
    intro q v hv
    dsimp only [suffVec] at hv
    rw [Matrix.mulVec] at hv
    obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv)
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvj) with hL | hC
    · obtain ⟨k, hk, rfl⟩ := evalLayerList_vars_subset B ((List.finRange n).drop i) q j v hL
      obtain ⟨idx, _, hidx⟩ := List.mem_iff_getElem.mp hk
      simp only [List.getElem_drop, List.getElem_finRange] at hidx
      have hkval : k.val = i + idx := (congrArg Fin.val hidx).symm
      simp only [S, roabpPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and,
        B.order.left_inv]
      omega
    · simp at hC
  have hpref_in : ∀ (α : Fin n → F),
      partialEval S α B.toMvPoly ∈ Submodule.span F (Set.range suffVec) := by
    intro α
    unfold ROABP.toMvPoly
    rw [B.evalHom_split MvPolynomial.C MvPolynomial.X i]
    simp only [dotProduct, map_sum, map_mul]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [partialEval_eq_self_of_disjoint α (hsuff_disj q)]
    -- The prefix coordinate evaluates under `partialEval S α` to a constant `C (c_q)`.
    have hpref_const : ∃ c : F,
        partialEval S α
          (vecMul (fun a => MvPolynomial.C (B.init a))
            (B.evalLayerList MvPolynomial.C MvPolynomial.X ((List.finRange n).take i)) q) =
        MvPolynomial.C c := by
      have hmat_const : ∀ ks : List (Fin n), (∀ k ∈ ks, k.val < i) →
          ∀ a b : Fin w, ∃ c : F,
            partialEval S α (B.evalLayerList MvPolynomial.C MvPolynomial.X ks a b) =
              MvPolynomial.C c := by
        intro ks
        induction ks with
        | nil =>
            intro _ a b
            refine ⟨if a = b then 1 else 0, ?_⟩
            unfold ROABP.evalLayerList prodMatList
            simp only [List.map_nil, Matrix.one_apply]
            by_cases hab : a = b <;> simp [hab]
        | cons k ks ih =>
            intro hlt a b
            have hk_lt : k.val < i := hlt k List.mem_cons_self
            have hkS : B.order.posToVar k ∈ S := by
              simp [S, roabpPrefixSet, B.order.left_inv, hk_lt]
            have hhead_const : ∀ (mp : MatPoly F w) (u v : Fin w), ∃ c : F,
                partialEval S α
                  (evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar k)) mp u v) =
                MvPolynomial.C c := by
              intro mp
              induction mp with
              | nil => intro u v; exact ⟨0, by simp [evalMatPoly]⟩
              | cons A As ihmp =>
                  intro u v
                  obtain ⟨c', hc'⟩ := ihmp u v
                  refine ⟨A u v + α (B.order.posToVar k) * c', ?_⟩
                  simp only [evalMatPoly, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
                    smul_eq_mul, map_add, map_mul, partialEval_C, partialEval_X, hkS, ↓reduceIte,
                    hc']
            have hih := ih (fun k' hk' => hlt k' (List.mem_cons_of_mem k hk'))
            change ∃ c : F, partialEval S α
              ((evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar k)) (B.layers k) *
                B.evalLayerList MvPolynomial.C MvPolynomial.X ks) a b) = MvPolynomial.C c
            rw [Matrix.mul_apply, map_sum]
            choose c₁ hc₁ using fun r => hhead_const (B.layers k) a r
            choose c₂ hc₂ using fun r => hih r b
            refine ⟨∑ r : Fin w, c₁ r * c₂ r, ?_⟩
            rw [map_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [map_mul, hc₁ r, hc₂ r, map_mul]
      have htake_lt : ∀ k ∈ (List.finRange n).take i, k.val < i := by
        intro k hk
        obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hk
        have hidx_lt : idx < i := by simp at hidx_len; omega
        simp only [List.getElem_take, List.getElem_finRange] at hidx_eq
        have := congrArg Fin.val hidx_eq
        dsimp at this; omega
      choose cmat hcmat using fun a => hmat_const ((List.finRange n).take i) htake_lt a q
      refine ⟨∑ a : Fin w, B.init a * cmat a, ?_⟩
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, partialEval_C]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcmat a]
    obtain ⟨c, hc⟩ := hpref_const
    rw [hc, MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  have hle : evalSubspace F S B.toMvPoly ≤ Submodule.span F (Set.range suffVec) := by
    rw [evalSubspace, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact hpref_in α
  have hfin_span : Module.Finite F (Submodule.span F (Set.range suffVec)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range suffVec)
  unfold evalDim
  calc
    Module.finrank F (evalSubspace F S B.toMvPoly)
        ≤ Module.finrank F ↥(Submodule.span F (Set.range suffVec)) :=
      Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin w) := finrank_range_le_card suffVec
    _ = w := Fintype.card_fin w

/-- **Bridge to Live Nisan Evaluation Matrix (`evalMatrix_rank_le_evalDim`):**
Over every `[Field F]`, at every cut `i ≤ n` of any `VarOrder n` `σ`, the rank of the Boolean
prefix-suffix matrix `evalMatrix σ (t := i) P` from `PNP.ROABPAndEvalDimensionCore` is bounded
above by `evalDim F (roabpPrefixSet σ i) P`. -/
theorem evalMatrix_rank_le_evalDim {F : Type} [Field F] {n : Nat}
    (σ : VarOrder n) (i : Nat) (P : MvPolynomial (Fin n) F) :
    (evalMatrix σ (t := i) P).rank ≤ evalDim F (roabpPrefixSet σ i) P := by
  classical
  let S := roabpPrefixSet σ i
  let suffAssign (v : Fin (2 ^ (n - i))) : Fin n → F := fun var =>
    let k := σ.varToPos var
    if i ≤ k.val then
      if (v.val / 2 ^ (k.val - i)) % 2 = 1 then 1 else 0
    else 0
  let prefAssign (u : Fin (2 ^ i)) : Fin n → F := fun var =>
    let k := σ.varToPos var
    if k.val < i then
      if (u.val / 2 ^ k.val) % 2 = 1 then 1 else 0
    else 0
  let evalRowMap : MvPolynomial (Fin n) F →ₗ[F] (Fin (2 ^ (n - i)) → F) :=
    { toFun := fun q v => MvPolynomial.eval (suffAssign v) q
      map_add' := fun p q => by ext v; simp
      map_smul' := fun c p => by ext v; simp }
  have hrow_eq : ∀ (u : Fin (2 ^ i)) (v : Fin (2 ^ (n - i))),
      evalMatrix σ (t := i) P u v = evalRowMap (partialEval S (prefAssign u) P) v := by
    intro u v
    simp only [evalMatrix, Matrix.of_apply, evalRowMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hcomp : (MvPolynomial.eval (suffAssign v)).comp (partialEval S (prefAssign u)).toRingHom =
        MvPolynomial.eval (combineSplitAssign (F := F) σ u v) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro var
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, partialEval_X,
          MvPolynomial.eval_X]
        by_cases hvar : (σ.varToPos var).val < i
        · have hmem : var ∈ S := by simp [S, roabpPrefixSet, hvar]
          simp [hmem, prefAssign, combineSplitAssign, hvar]
        · have hnot : var ∉ S := by simp [S, roabpPrefixSet, hvar]
          have hge : i ≤ (σ.varToPos var).val := Nat.le_of_not_lt hvar
          simp [hnot, suffAssign, combineSplitAssign, hvar, hge]
    exact (congrArg (fun f => f P) hcomp).symm
  -- Every row of `evalMatrix` lies in the image of `evalSubspace F S P` under `evalRowMap`.
  have hrow_sub : Submodule.span F (Set.range (evalMatrix σ (t := i) P)) ≤
      Submodule.map evalRowMap (evalSubspace F S P) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    refine ⟨partialEval S (prefAssign u) P, Submodule.subset_span ⟨prefAssign u, rfl⟩, ?_⟩
    ext v
    exact (hrow_eq u v).symm
  -- Matrix rank equals row-space finrank (`rank = rank Mᵀ = finrank (range Mᵀ.mulVecLin)`).
  have hrank_eq : (evalMatrix σ (t := i) P).rank =
      Module.finrank F (Submodule.span F (Set.range (evalMatrix σ (t := i) P))) := by
    rw [← Matrix.rank_transpose, Matrix.rank, Matrix.range_mulVecLin]
    rfl
  rw [hrank_eq]
  unfold evalDim
  calc
    Module.finrank F (Submodule.span F (Set.range (evalMatrix σ (t := i) P)))
        ≤ Module.finrank F (Submodule.map evalRowMap (evalSubspace F S P)) :=
          Submodule.finrank_mono hrow_sub
    _ ≤ Module.finrank F (evalSubspace F S P) :=
          Submodule.finrank_map_le evalRowMap (evalSubspace F S P)

end EvaluationDimension

/-! ## Section 4: Sharp Constant-Width Tightness (`Observation 3 / 8`, Width `≤ 6` ROABP) -/

section Observation3Width6ROABP

/-- A partial involution `m : Fin n → Option (Fin n)` representing a matching on `Fin n`. -/
structure PartialMatching (n : Nat) where
  mate : Fin n → Option (Fin n)
  irrefl : ∀ u : Fin n, mate u ≠ some u
  symm : ∀ u v : Fin n, mate u = some v → mate v = some u

/-- Block type in the 2-matching union decomposition: either an alternating path (all `m₁` and `m₂`
edges adjacent) or an even cycle of length `2k ≥ 4` (all `m₁` edges adjacent, all `m₂` edges
adjacent except the single wrap-around edge between head and last). -/
inductive MatchingBlockKind
  | path
  | evenCycle
  deriving DecidableEq

/-- A single vertex-disjoint alternating component block in `Fin n`. -/
structure MatchingBlock (n : Nat) where
  verts : List (Fin n)
  kind : MatchingBlockKind

/-- Adjacency predicate in a list `L`: `u` and `v` occur at consecutive positions `r` and `r + 1`. -/
def AdjInList {n : Nat} (L : List (Fin n)) (u v : Fin n) : Prop :=
  ∃ (r : Nat) (h1 : r < L.length) (h2 : r + 1 < L.length),
    (L[r] = u ∧ L[r + 1] = v) ∨ (L[r] = v ∧ L[r + 1] = u)

/-- A valid 2-matching block decomposition on a closed subset `U : Finset (Fin n)`:
every block is nonempty and nodup, all `m₁`-edges are adjacent in their block, and every `m₂`-edge
is either adjacent in its block or the unique `(head, last)` wrap-around edge of an `evenCycle`
block (of length `≥ 4`, with even length and head/last `m₁`-matched to index `1` and `len - 2`). -/
def IsValidMatchingBlock {n : Nat} (m₁ m₂ : PartialMatching n) (B : MatchingBlock n) : Prop :=
  B.verts.Nodup ∧
  0 < B.verts.length ∧
  (∀ u ∈ B.verts, ∀ v, m₁.mate u = some v → v ∈ B.verts ∧ AdjInList B.verts u v) ∧
  (∀ u ∈ B.verts, ∀ v, m₂.mate u = some v → v ∈ B.verts ∧
    (AdjInList B.verts u v ∨
      (B.kind = .evenCycle ∧ 4 ≤ B.verts.length ∧
        ∃ (h0 : 0 < B.verts.length) (hl : B.verts.length - 1 < B.verts.length),
          (B.verts[0] = u ∧ B.verts[B.verts.length - 1] = v) ∨
          (B.verts[0] = v ∧ B.verts[B.verts.length - 1] = u))))

/-- Edge selector at index `r` along an alternating walk starting with `s`. -/
private def altDir (s : Bool) (r : Nat) : Bool := if r % 2 = 0 then s else !s

private theorem altDir_succ (s : Bool) (r : Nat) : altDir s (r + 1) = !altDir s r := by
  unfold altDir
  by_cases h : r % 2 = 0
  · have h1 : (r + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (r + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem altDir_pred (s : Bool) {r : Nat} (hr : 0 < r) : altDir s (r - 1) = !altDir s r := by
  have h := altDir_succ s (r - 1)
  rw [show r - 1 + 1 = r by omega] at h
  cases h1 : altDir s (r - 1) <;> cases h2 : altDir s r <;> simp_all

/-- Selected partial matching edge at direction `b`. -/
private def stepMate {n : Nat} (m₁ m₂ : PartialMatching n) (b : Bool) (u : Fin n) : Option (Fin n) :=
  if b then m₁.mate u else m₂.mate u

private theorem stepMate_symm {n : Nat} (m₁ m₂ : PartialMatching n) (b : Bool) (u v : Fin n)
    (h : stepMate m₁ m₂ b u = some v) : stepMate m₁ m₂ b v = some u := by
  cases b <;> [exact m₂.symm u v h; exact m₁.symm u v h]

private theorem stepMate_irrefl {n : Nat} (m₁ m₂ : PartialMatching n) (b : Bool) (u : Fin n) :
    stepMate m₁ m₂ b u ≠ some u := by
  cases b <;> [exact m₂.irrefl u; exact m₁.irrefl u]

/-- Shared maximal simple alternating walk from `u₀` inside a closed subset `U`:
every interior vertex has both `m₁` and `m₂` edges along consecutive entries, and the final vertex
either has no outgoing edge in the next alternating direction or closes back to `u₀` in direction
`!startWithFirst`. -/
private theorem maximal_alt_path {n : Nat} (m₁ m₂ : PartialMatching n)
    (U : Finset (Fin n))
    (hclosed : ∀ u ∈ U, (∀ v, m₁.mate u = some v → v ∈ U) ∧ (∀ v, m₂.mate u = some v → v ∈ U))
    (u₀ : Fin n) (hu₀ : u₀ ∈ U) (s : Bool) :
    ∃ L : List (Fin n),
      L.Nodup ∧ ∃ hpos : 0 < L.length,
        L[0] = u₀ ∧ (∀ x ∈ L, x ∈ U) ∧
        (∀ (r : Nat) (hr : r + 1 < L.length),
          stepMate m₁ m₂ (altDir s r) L[r] = some L[r + 1]) ∧
        (stepMate m₁ m₂ (altDir s (L.length - 1)) L[L.length - 1] = none ∨
          (altDir s (L.length - 1) = !s ∧
            stepMate m₁ m₂ (!s) L[L.length - 1] = some u₀)) := by
  classical
  let GoodPath (L : List (Fin n)) : Prop :=
    L.Nodup ∧ ∃ hne : 0 < L.length,
      L[0] = u₀ ∧ (∀ x ∈ L, x ∈ U) ∧
      (∀ (r : Nat) (hr : r + 1 < L.length), stepMate m₁ m₂ (altDir s r) L[r] = some L[r + 1])
  have hbase : GoodPath [u₀] :=
    ⟨List.nodup_singleton u₀, by simp, rfl, by simpa using hu₀, fun r hr => by simp at hr⟩
  have hlen_le : ∀ L, GoodPath L → L.length ≤ U.card := by
    intro L hL
    have hsub : L.toFinset ⊆ U := fun x hx => hL.2.choose_spec.2.1 x (List.mem_toFinset.mp hx)
    rw [← List.toFinset_card_of_nodup hL.1]
    exact Finset.card_le_card hsub
  let S : Finset Nat := (Finset.range (U.card + 1)).filter fun k => ∃ L, GoodPath L ∧ L.length = k
  have hSne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.one_le_card.mpr ⟨u₀, hu₀⟩)), [u₀], hbase, rfl⟩⟩
  obtain ⟨L, hL_good, hLM⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hL_max : ∀ L', GoodPath L' → L'.length ≤ L.length := fun L' hL' => by
    rw [hLM]
    exact Finset.le_max' S L'.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L' hL')), L', hL', rfl⟩)
  obtain ⟨hL_nd, hL_pos, hL_head, hL_inU, hL_step⟩ := hL_good
  refine ⟨L, hL_nd, hL_pos, hL_head, hL_inU, hL_step, ?_⟩
  let lastIdx := L.length - 1
  have hlast_lt : lastIdx < L.length := by omega
  let nextDir : Bool := altDir s lastIdx
  cases hv : stepMate m₁ m₂ nextDir L[lastIdx] with
  | none => exact Or.inl rfl
  | some v =>
      -- `v` must lie in `L`, otherwise `L ++ [v]` contradicts maximality of `L`.
      have hvL : v ∈ L := by
        by_contra hnot
        have hvU : v ∈ U := by
          have hmem := hL_inU L[lastIdx] (List.getElem_mem _)
          cases hnd : nextDir
          · exact (hclosed _ hmem).2 v (by simpa [stepMate, hnd] using hv)
          · exact (hclosed _ hmem).1 v (by simpa [stepMate, hnd] using hv)
        have hgood' : GoodPath (L ++ [v]) := by
          refine ⟨List.nodup_append.mpr ⟨hL_nd, List.nodup_singleton v, fun a ha b hb => ?_⟩,
            by simp, ?_, ?_, ?_⟩
          · rintro rfl; exact hnot ((List.mem_singleton.mp hb) ▸ ha)
          · simp [List.getElem_append_left hL_pos, hL_head]
          · intro x hx
            rcases List.mem_append.mp hx with hxL | hxv
            · exact hL_inU x hxL
            · exact (List.mem_singleton.mp hxv) ▸ hvU
          · intro r hr
            simp only [List.length_append, List.length_singleton] at hr
            by_cases hrl : r + 1 < L.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hrl]
              exact hL_step r hrl
            · have hr_eq : r = lastIdx := by omega
              subst hr_eq
              rw [List.getElem_append_left hlast_lt]
              have hidx_eq : lastIdx + 1 = L.length := by omega
              simp only [hidx_eq, List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_cons_zero]
              exact hv
        have hle := hL_max (L ++ [v]) hgood'
        simp at hle
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hvL
      have hj_ne_last : j ≠ lastIdx := by
        rintro rfl; exact stepMate_irrefl m₁ m₂ nextDir L[lastIdx] (hj_eq.symm ▸ hv)
      have hback : stepMate m₁ m₂ nextDir L[j] = some L[lastIdx] :=
        stepMate_symm m₁ m₂ nextDir _ _ (hj_eq.symm ▸ hv)
      have hj0 : j = 0 := by
        by_contra hj_ne0
        have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_ne0
        have hjp1_lt : j + 1 < L.length := by omega
        have hjm1_lt : j - 1 + 1 < L.length := by omega
        by_cases hpar : nextDir = altDir s j
        · rw [hpar] at hback
          have heq : L[lastIdx] = L[j + 1] := Option.some.inj (hback.symm.trans (hL_step j hjp1_lt))
          have hidx : lastIdx = j + 1 := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hL_nd)
            (a₁ := ⟨lastIdx, hlast_lt⟩) (a₂ := ⟨j + 1, hjp1_lt⟩) heq)
          have hcontra : altDir s (j + 1) = altDir s j := by simpa [nextDir, hidx] using hpar
          rw [altDir_succ] at hcontra
          cases hdj : altDir s j <;> simp [hdj] at hcontra
        · have hpar_prev : nextDir = altDir s (j - 1) := by
            rw [altDir_pred s hj_pos]
            cases h1 : nextDir <;> cases h2 : altDir s j <;> simp_all
          have hprev := stepMate_symm m₁ m₂ _ _ _ (hL_step (j - 1) hjm1_lt)
          have hprev' : stepMate m₁ m₂ (altDir s (j - 1)) L[j] = some L[j - 1] := by
            simpa [show j - 1 + 1 = j by omega] using hprev
          rw [hpar_prev] at hback
          have heq : L[lastIdx] = L[j - 1] := Option.some.inj (hback.symm.trans hprev')
          have hidx : lastIdx = j - 1 := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hL_nd)
            (a₁ := ⟨lastIdx, hlast_lt⟩) (a₂ := ⟨j - 1, by omega⟩) heq)
          omega
      subst hj0
      have hv_u0 : v = u₀ := hj_eq.symm.trans hL_head
      have hdir_opp : nextDir = !s := by
        by_contra hne
        have hdir_eq : nextDir = s := by cases h1 : nextDir <;> cases h2 : s <;> simp_all
        have h1_lt : 1 < L.length := by omega
        have h01 : stepMate m₁ m₂ s L[0] = some L[1] := by simpa [altDir] using hL_step 0 h1_lt
        rw [hdir_eq] at hback
        have heq : L[lastIdx] = L[1] := Option.some.inj (hback.symm.trans h01)
        have hidx : lastIdx = 1 := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hL_nd)
          (a₁ := ⟨lastIdx, hlast_lt⟩) (a₂ := ⟨1, h1_lt⟩) heq)
        have h1 : altDir s 1 = !s := by simp [altDir]
        have h2 : altDir s 1 = s := by simpa [nextDir, hidx] using hdir_eq
        rw [h1] at h2; cases s <;> cases h2
      exact Or.inr ⟨hdir_opp, by simpa [hdir_opp, hv_u0] using hv⟩

/-- Helper: trace the maximal simple alternating path starting from `u₀` when the incoming edge
direction `!startWithFirst` is absent at `u₀`. -/
private theorem altWalk_path_from_endpoint {n : Nat} (m₁ m₂ : PartialMatching n)
    (U : Finset (Fin n))
    (hclosed : ∀ u ∈ U, (∀ v, m₁.mate u = some v → v ∈ U) ∧ (∀ v, m₂.mate u = some v → v ∈ U))
    (u₀ : Fin n) (hu₀ : u₀ ∈ U) (startWithFirst : Bool)
    (hmissing : if startWithFirst then m₂.mate u₀ = none else m₁.mate u₀ = none) :
    ∃ L : List (Fin n),
      L.Nodup ∧ 0 < L.length ∧ (∀ x ∈ L, x ∈ U) ∧
      (∀ u ∈ L, ∀ v, m₁.mate u = some v → v ∈ L ∧ AdjInList L u v) ∧
      (∀ u ∈ L, ∀ v, m₂.mate u = some v → v ∈ L ∧ AdjInList L u v) := by
  obtain ⟨L, hL_nd, hL_pos, hL_head, hL_inU, hL_step, hL_end⟩ :=
    maximal_alt_path m₁ m₂ U hclosed u₀ hu₀ startWithFirst
  have hmiss : stepMate m₁ m₂ (!startWithFirst) u₀ = none := by
    cases startWithFirst <;> simpa [stepMate] using hmissing
  have hlast_none : stepMate m₁ m₂ (altDir startWithFirst (L.length - 1)) L[L.length - 1] = none := by
    rcases hL_end with hnone | ⟨_, hclose⟩
    · exact hnone
    · have hback := stepMate_symm m₁ m₂ _ _ _ hclose
      rw [hmiss] at hback; cases hback
  have hall_step : ∀ (b : Bool) (u : Fin n), u ∈ L → ∀ v, stepMate m₁ m₂ b u = some v →
      v ∈ L ∧ AdjInList L u v := by
    intro b u hu v hv
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hu
    by_cases hfwd : b = altDir startWithFirst j
    · by_cases hj_last : j = L.length - 1
      · subst hj_last; rw [hfwd, hlast_none] at hv; cases hv
      · have hjp1 : j + 1 < L.length := by omega
        have hv_eq : v = L[j + 1] :=
          Option.some.inj ((hfwd ▸ hv).symm.trans (hL_step j hjp1))
        subst hv_eq
        exact ⟨List.getElem_mem _, j, hj_lt, hjp1, Or.inl ⟨rfl, rfl⟩⟩
    · by_cases hj0 : j = 0
      · subst hj0
        have hb : b = !startWithFirst := by
          simp only [altDir, Nat.zero_mod, ↓reduceIte] at hfwd
          cases b <;> cases startWithFirst <;> simp_all
        rw [hL_head, hb, hmiss] at hv; cases hv
      · have hjm1 : j - 1 + 1 < L.length := by omega
        have hprev := stepMate_symm m₁ m₂ _ _ _ (hL_step (j - 1) hjm1)
        have hidx : j - 1 + 1 = j := by omega
        have hb : b = altDir startWithFirst (j - 1) := by
          rw [altDir_pred startWithFirst (by omega)]
          cases h1 : b <;> cases h2 : altDir startWithFirst j <;> simp_all
        have hprev' : stepMate m₁ m₂ b L[j] = some L[j - 1] := by simpa [hidx, ← hb] using hprev
        have hv_eq : v = L[j - 1] := Option.some.inj (hv.symm.trans hprev')
        subst hv_eq
        refine ⟨List.getElem_mem _, j - 1, by omega, hjm1, Or.inr ⟨rfl, ?_⟩⟩
        congr 1
  exact ⟨L, hL_nd, hL_pos, hL_inU, fun u hu v hv => hall_step true u hu v hv,
    fun u hu v hv => hall_step false u hu v hv⟩

/-- Helper: trace a closed alternating even cycle when every vertex in `U` has both `m₁` and `m₂`
mates defined. -/
private theorem altWalk_cycle_of_all_matched {n : Nat} (m₁ m₂ : PartialMatching n)
    (U : Finset (Fin n))
    (hclosed : ∀ u ∈ U, (∀ v, m₁.mate u = some v → v ∈ U) ∧ (∀ v, m₂.mate u = some v → v ∈ U))
    (hall : ∀ u ∈ U, m₁.mate u ≠ none ∧ m₂.mate u ≠ none)
    (u₀ : Fin n) (hu₀ : u₀ ∈ U) :
    ∃ B : MatchingBlock n,
      IsValidMatchingBlock m₁ m₂ B ∧ ∀ x ∈ B.verts, x ∈ U := by
  obtain ⟨L, hL_nd, hL_pos, hL_head, hL_inU, hL_step, hL_end⟩ :=
    maximal_alt_path m₁ m₂ U hclosed u₀ hu₀ true
  let lastIdx := L.length - 1
  have hlast_lt : lastIdx < L.length := by omega
  have hnot_none : stepMate m₁ m₂ (altDir true lastIdx) L[lastIdx] ≠ none := by
    have hmem := hL_inU L[lastIdx] (List.getElem_mem _)
    cases h : altDir true lastIdx
    · exact (hall _ hmem).2
    · exact (hall _ hmem).1
  obtain ⟨hdir_false, hm2_u0⟩ := hL_end.resolve_left hnot_none
  have hm2_close : m₂.mate L[lastIdx] = some L[0] := by simpa [stepMate, hL_head] using hm2_u0
  have hlast_odd : (L.length - 1) % 2 = 1 := by
    unfold altDir at hdir_false; split_ifs at hdir_false with h <;> [cases hdir_false; omega]
  have hlen_even : L.length % 2 = 0 := by omega
  have hlen_ge2 : 2 ≤ L.length := by omega
  have hinterior : ∀ (b : Bool) (r : Nat) (hr : r < L.length),
      (b = altDir true r ∧ r < lastIdx) ∨ (b ≠ altDir true r ∧ 0 < r) →
      ∀ w, stepMate m₁ m₂ b L[r] = some w → w ∈ L ∧ AdjInList L L[r] w := by
    intro b r hr hcase w hw
    rcases hcase with ⟨hb, hlt⟩ | ⟨hb, hpos⟩
    · have hrp1 : r + 1 < L.length := by omega
      have hw_eq : w = L[r + 1] := Option.some.inj ((hb ▸ hw).symm.trans (hL_step r hrp1))
      subst hw_eq
      exact ⟨List.getElem_mem _, r, hr, hrp1, Or.inl ⟨rfl, rfl⟩⟩
    · have hrm1 : r - 1 + 1 < L.length := by omega
      have hprev := stepMate_symm m₁ m₂ _ _ _ (hL_step (r - 1) hrm1)
      have hb' : b = altDir true (r - 1) := by
        rw [altDir_pred true hpos]; cases h1 : b <;> cases h2 : altDir true r <;> simp_all
      have hprev' : stepMate m₁ m₂ b L[r] = some L[r - 1] := by
        simpa [show r - 1 + 1 = r by omega, ← hb'] using hprev
      have hw_eq : w = L[r - 1] := Option.some.inj (hw.symm.trans hprev')
      subst hw_eq
      refine ⟨List.getElem_mem _, r - 1, by omega, hrm1, Or.inr ⟨rfl, ?_⟩⟩
      congr 1; omega
  have hm1_adj : ∀ u ∈ L, ∀ w, m₁.mate u = some w → w ∈ L ∧ AdjInList L u w := by
    intro u hu w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hu
    refine hinterior true r hr ?_ w hw
    by_cases h : r % 2 = 0
    · exact Or.inl ⟨by simp [altDir, h], by dsimp only [lastIdx]; omega⟩
    · exact Or.inr ⟨by simp [altDir, h], by omega⟩
  let kind : MatchingBlockKind := if 4 ≤ L.length then .evenCycle else .path
  refine ⟨⟨L, kind⟩, ⟨hL_nd, hL_pos, hm1_adj, fun u hu w hw => ?_⟩, hL_inU⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hu
  by_cases hr0 : r = 0
  · subst hr0
    have hw_eq : w = L[lastIdx] := Option.some.inj (hw.symm.trans (m₂.symm _ _ hm2_close))
    subst hw_eq
    refine ⟨List.getElem_mem _, ?_⟩
    by_cases hlen2 : L.length = 2
    · have h01 : 0 + 1 < L.length := by omega
      have hidx : (0 + 1 : Nat) = lastIdx := by dsimp only [lastIdx]; omega
      exact Or.inl ⟨0, hL_pos, h01, Or.inl ⟨rfl, by simp [hidx]⟩⟩
    · have h4 : 4 ≤ L.length := by omega
      exact Or.inr ⟨by simp [kind, h4], h4, hL_pos, hlast_lt, Or.inl ⟨rfl, rfl⟩⟩
  · by_cases hrl : r = lastIdx
    · subst hrl
      have hw_eq : w = L[0] := Option.some.inj (hw.symm.trans hm2_close)
      subst hw_eq
      refine ⟨List.getElem_mem _, ?_⟩
      by_cases hlen2 : L.length = 2
      · have h01 : 0 + 1 < L.length := by omega
        have hidx : (0 + 1 : Nat) = lastIdx := by dsimp only [lastIdx]; omega
        exact Or.inl ⟨0, hL_pos, h01, Or.inr ⟨rfl, by simp [hidx]⟩⟩
      · have h4 : 4 ≤ L.length := by omega
        exact Or.inr ⟨by simp [kind, h4], h4, hL_pos, hlast_lt, Or.inr ⟨rfl, rfl⟩⟩
    · have hr' : r < L.length := hr
      have hr_lt : r < lastIdx := by dsimp only [lastIdx] at hrl ⊢; omega
      obtain ⟨hwL, hadj⟩ := hinterior false r hr (by
        by_cases h : r % 2 = 0
        · exact Or.inr ⟨by simp [altDir, h], by omega⟩
        · exact Or.inl ⟨by simp [altDir, h], hr_lt⟩) w hw
      exact ⟨hwL, Or.inl hadj⟩

/-- Full 2-matching union decomposition of `Fin n` into pairwise disjoint valid alternating
path and even-cycle blocks covering every vertex of `Fin n`. -/
theorem twoMatching_block_decomposition {n : Nat} (m₁ m₂ : PartialMatching n) :
    ∃ blocks : List (MatchingBlock n),
      (∀ B ∈ blocks, IsValidMatchingBlock m₁ m₂ B) ∧
      (blocks.flatMap MatchingBlock.verts).Nodup ∧
      ∀ u : Fin n, u ∈ blocks.flatMap MatchingBlock.verts := by
  classical
  suffices hgen : ∀ (k : Nat) (U : Finset (Fin n)), U.card = k →
      (∀ u ∈ U, (∀ v, m₁.mate u = some v → v ∈ U) ∧ (∀ v, m₂.mate u = some v → v ∈ U)) →
      ∃ blocks : List (MatchingBlock n),
        (∀ B ∈ blocks, IsValidMatchingBlock m₁ m₂ B) ∧
        (blocks.flatMap MatchingBlock.verts).Nodup ∧
        ∀ u : Fin n, u ∈ blocks.flatMap MatchingBlock.verts ↔ u ∈ U by
    obtain ⟨blocks, hval, hnd, hmem⟩ :=
      hgen n Finset.univ (Fintype.card_fin n) (fun _ _ => ⟨fun _ _ => Finset.mem_univ _,
        fun _ _ => Finset.mem_univ _⟩)
    exact ⟨blocks, hval, hnd, fun u => (hmem u).mpr (Finset.mem_univ u)⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro U hcard hclosed
      by_cases hU : U = ∅
      · subst hU
        exact ⟨[], (fun _ h => nomatch h), List.nodup_nil, (fun _ => by simp)⟩
      · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
        -- Extract one closed valid block `B` inside `U`.
        have hexB : ∃ B : MatchingBlock n, IsValidMatchingBlock m₁ m₂ B ∧ ∀ x ∈ B.verts, x ∈ U := by
          by_cases hend : ∃ u ∈ U, m₁.mate u = none ∨ m₂.mate u = none
          · obtain ⟨u₀, hu₀, hnone⟩ := hend
            rcases hnone with hm1 | hm2
            · obtain ⟨L, hnd, hpos, hinU, hm1', hm2'⟩ :=
                altWalk_path_from_endpoint m₁ m₂ U hclosed u₀ hu₀ false (by simpa using hm1)
              exact ⟨⟨L, .path⟩, ⟨hnd, hpos, hm1', fun u hu v hv =>
                ⟨(hm2' u hu v hv).1, Or.inl (hm2' u hu v hv).2⟩⟩, hinU⟩
            · obtain ⟨L, hnd, hpos, hinU, hm1', hm2'⟩ :=
                altWalk_path_from_endpoint m₁ m₂ U hclosed u₀ hu₀ true (by simpa using hm2)
              exact ⟨⟨L, .path⟩, ⟨hnd, hpos, hm1', fun u hu v hv =>
                ⟨(hm2' u hu v hv).1, Or.inl (hm2' u hu v hv).2⟩⟩, hinU⟩
          · push Not at hend
            obtain ⟨u₀, hu₀⟩ := hUne
            exact altWalk_cycle_of_all_matched m₁ m₂ U hclosed hend u₀ hu₀
        obtain ⟨B, hB_val, hB_inU⟩ := hexB
        let U' : Finset (Fin n) := U \ B.verts.toFinset
        have hB_closed : ∀ u ∈ B.verts,
            (∀ v, m₁.mate u = some v → v ∈ B.verts) ∧
            (∀ v, m₂.mate u = some v → v ∈ B.verts) :=
          fun u hu => ⟨fun v hv => (hB_val.2.2.1 u hu v hv).1,
            fun v hv => (hB_val.2.2.2 u hu v hv).1⟩
        have hU'_closed : ∀ u ∈ U',
            (∀ v, m₁.mate u = some v → v ∈ U') ∧ (∀ v, m₂.mate u = some v → v ∈ U') := by
          intro u hu
          have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
          have hu_notB : u ∉ B.verts := by
            intro hmem; exact (Finset.mem_sdiff.mp hu).2 (List.mem_toFinset.mpr hmem)
          refine ⟨fun v hv => Finset.mem_sdiff.mpr ⟨(hclosed u huU).1 v hv, fun hvB =>
            hu_notB ((hB_closed v (List.mem_toFinset.mp hvB)).1 u (m₁.symm u v hv))⟩,
            fun v hv => Finset.mem_sdiff.mpr ⟨(hclosed u huU).2 v hv, fun hvB =>
            hu_notB ((hB_closed v (List.mem_toFinset.mp hvB)).2 u (m₂.symm u v hv))⟩⟩
        have hU'_lt : U'.card < k := by
          have hsub : B.verts.toFinset ⊆ U := fun x hx => hB_inU x (List.mem_toFinset.mp hx)
          have hpos : 0 < B.verts.toFinset.card := by
            rw [List.toFinset_card_of_nodup hB_val.1]
            exact hB_val.2.1
          rw [← hcard]
          have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
          dsimp only [U']
          omega
        obtain ⟨rest, hrest_val, hrest_nd, hrest_mem⟩ := ih U'.card hU'_lt U' rfl hU'_closed
        refine ⟨B :: rest, ?_, ?_, ?_⟩
        · intro B' hB'
          rcases List.mem_cons.mp hB' with rfl | htl
          · exact hB_val
          · exact hrest_val B' htl
        · simp only [List.flatMap_cons]
          refine List.nodup_append.mpr ⟨hB_val.1, hrest_nd, fun a ha b hb => ?_⟩
          rintro rfl
          have ha' := (hrest_mem a).mp hb
          exact (Finset.mem_sdiff.mp ha').2 (List.mem_toFinset.mpr ha)
        · intro u
          simp only [List.flatMap_cons, List.mem_append, hrest_mem]
          constructor
          · rintro (huB | hu')
            · exact hB_inU u huB
            · exact (Finset.mem_sdiff.mp hu').1
          · intro huU
            by_cases huB : u ∈ B.verts
            · exact Or.inl huB
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨huU, fun h => huB (List.mem_toFinset.mp h)⟩)

/-- Construct a `VarOrder n` from any nodup full-coverage list `L : List (Fin n)`. -/
noncomputable def varOrderOfList {n : Nat} (L : List (Fin n)) (hnd : L.Nodup)
    (hcov : ∀ u : Fin n, u ∈ L) : VarOrder n := by
  classical
  have hlen : L.length = n := by
    have hset : L.toFinset = Finset.univ := by ext u; simp [hcov u]
    rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_univ, Fintype.card_fin]
  let posToVar : Fin n → Fin n := fun k => L[k.val]'(by omega)
  have hinj : Function.Injective posToVar := fun a b hab =>
    Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab))
  let eqv : Fin n ≃ Fin n := Equiv.ofBijective posToVar (Finite.injective_iff_bijective.mp hinj)
  exact
    { posToVar := eqv
      varToPos := eqv.symm
      left_inv := eqv.symm_apply_apply
      right_inv := eqv.apply_symm_apply }

-- Underlying mate map for `gateToPartialMatching`.
private noncomputable def gatePairOf {F : Type} [Zero F] {n : Nat}
    (P : List (AffLinearForm F n)) (u : Fin n) : Option (Fin n) := by
  classical
  exact if h : ∃ (i : Fin P.length) (v : Fin n), v ≠ u ∧ P[i.val].varSupport = {u, v} then
    some (Classical.choose (Classical.choose_spec h))
  else none

private theorem gatePairOf_iff {F : Type} [Zero F] {n : Nat}
    (P : List (AffLinearForm F n)) (hml : IsMultilinearGate P) (u v : Fin n) :
    gatePairOf P u = some v ↔ v ≠ u ∧ ∃ i : Fin P.length, P[i.val].varSupport = {u, v} := by
  classical
  unfold gatePairOf
  split_ifs with hex
  · constructor
    · intro heq
      have hv := Option.some.inj heq
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      rw [hv] at hspec
      exact ⟨hspec.1, Classical.choose hex, hspec.2⟩
    · rintro ⟨hne, i, hi⟩
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      set i₀ := Classical.choose hex
      set v₀ := Classical.choose (Classical.choose_spec hex)
      have hi_eq : i₀ = i := by
        by_contra hne_i
        have hu1 : u ∈ P[i₀.val].varSupport := by rw [hspec.2]; simp
        have hu2 : u ∈ P[i.val].varSupport := by rw [hi]; simp
        exact Finset.disjoint_left.mp (hml i₀ i hne_i) hu1 hu2
      have hspec' : v₀ ≠ u ∧ P[i.val].varSupport = {u, v₀} := hi_eq ▸ hspec
      have hset : ({u, v₀} : Finset (Fin n)) = {u, v} := hspec'.2.symm.trans hi
      have hv₀_mem : v₀ ∈ ({u, v} : Finset (Fin n)) := hset ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀_mem
      rw [hv₀_mem.resolve_left hspec'.1]
  · constructor
    · intro h; cases h
    · rintro ⟨hne, i, hi⟩; exact absurd ⟨i, v, hne, hi⟩ hex

/-- Extract the partial matching induced by the 2-variable factors of a multilinear gate `P`
whose factors each have `varSupport.card ≤ 2`. -/
noncomputable def gateToPartialMatching {F : Type} [Zero F] {n : Nat}
    (P : List (AffLinearForm F n)) (hml : IsMultilinearGate P)
    (_hcard : ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2) : PartialMatching n where
  mate := gatePairOf P
  irrefl := fun u h => ((gatePairOf_iff P hml u u).mp h).1 rfl
  symm := fun u v h => by
    obtain ⟨hne, i, hi⟩ := (gatePairOf_iff P hml u v).mp h
    exact (gatePairOf_iff P hml v u).mpr ⟨Ne.symm hne, i, by rw [hi, Finset.pair_comm]⟩

/-- Characterization of 2-variable linear forms: if `ℓ.varSupport = {u, v}` with `u ≠ v`, then
`ℓ.toMvPoly = C ℓ.const + C (ℓ.coeff u) * X u + C (ℓ.coeff v) * X v`. -/
theorem AffLinearForm.toMvPoly_of_varSupport_pair {F : Type} [CommSemiring F] {n : Nat}
    (ℓ : AffLinearForm F n) {u v : Fin n} (huv : u ≠ v) (hsupp : ℓ.varSupport = {u, v}) :
    ℓ.toMvPoly =
      MvPolynomial.C ℓ.const + MvPolynomial.C (ℓ.coeff u) * MvPolynomial.X u +
        MvPolynomial.C (ℓ.coeff v) * MvPolynomial.X v := by
  unfold AffLinearForm.toMvPoly
  have hsum : (∑ w : Fin n, MvPolynomial.C (ℓ.coeff w) * MvPolynomial.X w) =
      MvPolynomial.C (ℓ.coeff u) * MvPolynomial.X u +
        MvPolynomial.C (ℓ.coeff v) * MvPolynomial.X v := by
    rw [← Finset.sum_subset (s₁ := ({u, v} : Finset (Fin n))) (Finset.subset_univ _)]
    · exact Finset.sum_pair huv
    · intro w _ hw
      have h0 : ℓ.coeff w = 0 := by
        by_contra hne
        have hmem : w ∈ ℓ.varSupport := (AffLinearForm.mem_varSupport ℓ w).mpr hne
        rw [hsupp] at hmem
        exact hw hmem
      simp [h0]
  rw [hsum, add_assoc]

/-- Characterization of 1-variable linear forms: if `ℓ.varSupport = {u}`, then
`ℓ.toMvPoly = C ℓ.const + C (ℓ.coeff u) * X u`. -/
theorem AffLinearForm.toMvPoly_of_varSupport_singleton {F : Type} [CommSemiring F] {n : Nat}
    (ℓ : AffLinearForm F n) {u : Fin n} (hsupp : ℓ.varSupport = {u}) :
    ℓ.toMvPoly = MvPolynomial.C ℓ.const + MvPolynomial.C (ℓ.coeff u) * MvPolynomial.X u := by
  unfold AffLinearForm.toMvPoly
  have hsum : (∑ w : Fin n, MvPolynomial.C (ℓ.coeff w) * MvPolynomial.X w) =
      MvPolynomial.C (ℓ.coeff u) * MvPolynomial.X u := by
    rw [Finset.sum_eq_single u]
    · intro w _ hne
      have h0 : ℓ.coeff w = 0 := by
        by_contra hnz
        have hmem : w ∈ ℓ.varSupport := (AffLinearForm.mem_varSupport ℓ w).mpr hnz
        rw [hsupp, Finset.mem_singleton] at hmem
        exact hne hmem
      simp [h0]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [hsum]

/-- Characterization of 0-variable linear forms: if `ℓ.varSupport = ∅`, then
`ℓ.toMvPoly = C ℓ.const`. -/
theorem AffLinearForm.toMvPoly_of_varSupport_empty {F : Type} [CommSemiring F] {n : Nat}
    (ℓ : AffLinearForm F n) (hsupp : ℓ.varSupport = ∅) :
    ℓ.toMvPoly = MvPolynomial.C ℓ.const := by
  unfold AffLinearForm.toMvPoly
  have hsum : (∑ w : Fin n, MvPolynomial.C (ℓ.coeff w) * MvPolynomial.X w) = 0 :=
    Finset.sum_eq_zero fun w _ => by
      have h0 : ℓ.coeff w = 0 := by
        by_contra hnz
        have hmem : w ∈ ℓ.varSupport := (AffLinearForm.mem_varSupport ℓ w).mpr hnz
        rw [hsupp] at hmem
        exact Finset.notMem_empty w hmem
      simp [h0]
  rw [hsum, add_zero]

/-- Helper: `2 × 2` matrix polynomial `[A₀, A₁]` with specified entries. -/
private def mkMat2 {F : Type} (a00 a01 a10 a11 : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => a00
    | 0, 1 => a01
    | 1, 0 => a10
    | _, _ => a11

/-- Helper: `4 × 4` block-diagonal replication `diag(M, M)` of a `2 × 2` matrix `M`. -/
private def dupMat2To4 {F : Type} [Zero F] (M : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < 2 then 0 else M ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

private theorem dupMat2To4_mul {F : Type} [CommRing F] (A B : Matrix (Fin 2) (Fin 2) F) :
    dupMat2To4 A * dupMat2To4 B = dupMat2To4 (A * B) := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [dupMat2To4, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply]

private theorem dupMat2To4_one {F : Type} [CommRing F] :
    dupMat2To4 (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dupMat2To4]

private theorem evalMatPoly_dup {F S : Type} [CommRing F] [CommRing S]
    (ι : F →+* S) (s : S) (mp : MatPoly F 2) :
    evalMatPoly ι s (mp.map dupMat2To4) = dupMat2To4 (evalMatPoly ι s mp) := by
  induction mp with
  | nil =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [evalMatPoly, dupMat2To4]
  | cons A As ih =>
      simp only [List.map_cons, evalMatPoly, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [dupMat2To4]

/-- General unit-decomposition evaluation lemma for any `ROABP F n w` (`0 < w`) whose initial
and final vectors are concentrated on track `0`. -/
private theorem roabp_eval_of_units {F : Type} [CommRing F] {n w : Nat}
    (hw : 0 < w) (B : ROABP F n w) (c₀ : F)
    (hinit : B.init = fun a => if a.val = 0 then c₀ else 0)
    (hfin : B.final = fun a => if a.val = 0 then 1 else 0)
    (units : List (List (Fin n))) (hflat : units.flatten = List.finRange n)
    (fac : List (Fin n) → MvPolynomial (Fin n) F)
    (hunit : ∀ u ∈ units, ∀ p : MvPolynomial (Fin n) F,
      vecMul (fun a : Fin w => if a.val = 0 then p else 0)
        (B.evalLayerList MvPolynomial.C MvPolynomial.X u) =
      fun a : Fin w => if a.val = 0 then p * fac u else 0) :
    B.toMvPoly = MvPolynomial.C c₀ * (units.map fac).prod := by
  have hfold : ∀ (us : List (List (Fin n))),
      (∀ u ∈ us, ∀ p : MvPolynomial (Fin n) F,
        vecMul (fun a : Fin w => if a.val = 0 then p else 0)
          (B.evalLayerList MvPolynomial.C MvPolynomial.X u) =
        fun a : Fin w => if a.val = 0 then p * fac u else 0) →
      ∀ p : MvPolynomial (Fin n) F,
        vecMul (fun a : Fin w => if a.val = 0 then p else 0)
          (B.evalLayerList MvPolynomial.C MvPolynomial.X us.flatten) =
        fun a : Fin w => if a.val = 0 then p * (us.map fac).prod else 0 := by
    intro us
    induction us with
    | nil =>
        intro _ p
        simp [ROABP.evalLayerList, prodMatList]
    | cons u us ih =>
        intro hu p
        simp only [List.flatten_cons, List.map_cons, List.prod_cons]
        rw [ROABP.evalLayerList, List.map_append, prodMatList_append, ← Matrix.vecMul_vecMul]
        change vecMul (vecMul (fun a : Fin w => if a.val = 0 then p else 0)
            (B.evalLayerList MvPolynomial.C MvPolynomial.X u))
          (B.evalLayerList MvPolynomial.C MvPolynomial.X us.flatten) = _
        rw [hu u List.mem_cons_self p, ih (fun u' hu' => hu u' (List.mem_cons_of_mem u hu')) (p * fac u)]
        funext a; split_ifs <;> ring
  unfold ROABP.toMvPoly ROABP.evalHom
  rw [← hflat]
  have hinit' : (fun i : Fin w => (MvPolynomial.C (B.init i) : MvPolynomial (Fin n) F)) =
      fun i : Fin w => if i.val = 0 then MvPolynomial.C c₀ else 0 := by
    funext i; rw [hinit]; by_cases h : i.val = 0 <;> simp [h]
  have hfin' : (fun j : Fin w => (MvPolynomial.C (B.final j) : MvPolynomial (Fin n) F)) =
      fun j : Fin w => if j.val = 0 then (1 : MvPolynomial (Fin n) F) else 0 := by
    funext j; rw [hfin]; by_cases h : j.val = 0 <;> simp [h]
  rw [hinit', hfin', hfold units hunit (MvPolynomial.C c₀)]
  unfold dotProduct
  rw [Finset.sum_eq_single (⟨0, hw⟩ : Fin w)]
  · simp
  · intro b _ hne
    have hbv : b.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [hbv]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Dropping a head element distinct from `u, v` preserves adjacency. -/
private theorem AdjInList.of_cons_ne {n : Nat} {x : Fin n} {xs : List (Fin n)} {u v : Fin n}
    (hu : u ≠ x) (hv : v ≠ x) (h : AdjInList (x :: xs) u v) : AdjInList xs u v := by
  obtain ⟨r, hr1, hr2, hp⟩ := h
  cases r with
  | zero =>
      simp only [List.getElem_cons_zero] at hp
      rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1.symm hu
      · exact absurd h1.symm hv
  | succ r' =>
      simp only [List.length_cons] at hr1 hr2
      exact ⟨r', by omega, by omega, by simpa using hp⟩

/-- Dropping a last element distinct from `u, v` preserves adjacency. -/
private theorem AdjInList.of_concat_ne {n : Nat} {xs : List (Fin n)} {x u v : Fin n}
    (hu : u ≠ x) (hv : v ≠ x) (h : AdjInList (xs ++ [x]) u v) : AdjInList xs u v := by
  obtain ⟨r, hr1, hr2, hp⟩ := h
  simp only [List.length_append, List.length_singleton] at hr1 hr2
  have hlt : r + 1 < xs.length := by
    by_contra hge
    have hreq : r + 1 = xs.length := by omega
    let ys := xs ++ [x]
    have hlast : ys[r + 1]'(by simp [ys]; omega) = x := by simp [ys, hreq]
    rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hv (h2.symm.trans hlast)
    · exact hu (h2.symm.trans hlast)
  refine ⟨r, by omega, hlt, ?_⟩
  simpa [List.getElem_append_left (by omega : r < xs.length), List.getElem_append_left hlt] using hp

/-- Split a list of positions into consecutive `m`-matched pairs `[k₁, k₂]` and unmatched singletons `[k]`. -/
private def pairSplit {n : Nat} (m : PartialMatching n) (σ : VarOrder n) :
    List (Fin n) → List (List (Fin n))
  | [] => []
  | [k] => [[k]]
  | k₁ :: k₂ :: rest =>
      if m.mate (σ.posToVar k₁) = some (σ.posToVar k₂) then
        [k₁, k₂] :: pairSplit m σ rest
      else
        [k₁] :: pairSplit m σ (k₂ :: rest)

private theorem pairSplit_flatten {n : Nat} (m : PartialMatching n) (σ : VarOrder n)
    (ks : List (Fin n)) : (pairSplit m σ ks).flatten = ks := by
  match ks with
  | [] => rfl
  | [k] => rfl
  | k₁ :: k₂ :: rest =>
      unfold pairSplit
      split_ifs
      · simp [pairSplit_flatten m σ rest]
      · simp [pairSplit_flatten m σ (k₂ :: rest)]

/-- Every unit emitted by `pairSplit` on a closed adjacent nodup slice `ks` is either a matched
pair `[k₁, k₂]` (`m (σ k₁) = some (σ k₂)`) or an unmatched singleton `[k]` (`m (σ k) = none`). -/
private theorem pairSplit_spec {n : Nat} (m : PartialMatching n) (σ : VarOrder n)
    (ks : List (Fin n)) (hnd : ks.Nodup)
    (hclosed : ∀ k ∈ ks, ∀ v : Fin n, m.mate (σ.posToVar k) = some v →
      ∃ k' ∈ ks, σ.posToVar k' = v ∧ AdjInList (ks.map σ.posToVar) (σ.posToVar k) v) :
    ∀ u ∈ pairSplit m σ ks,
      (∃ k₁ k₂ : Fin n, u = [k₁, k₂] ∧ m.mate (σ.posToVar k₁) = some (σ.posToVar k₂)) ∨
      (∃ k : Fin n, u = [k] ∧ m.mate (σ.posToVar k) = none) := by
  match ks with
  | [] => intro u hu; simp [pairSplit] at hu
  | [k] =>
      intro u hu
      simp only [pairSplit, List.mem_singleton] at hu
      subst hu; right; refine ⟨k, rfl, ?_⟩
      cases hm : m.mate (σ.posToVar k) with
      | none => rfl
      | some v =>
          obtain ⟨k', hk', rfl, _⟩ := hclosed k List.mem_cons_self v hm
          have hkk' : k' = k := by simpa using hk'
          subst hkk'; exact absurd hm (m.irrefl _)
  | k₁ :: k₂ :: rest =>
      intro u hu
      unfold pairSplit at hu
      have hnd_cons := List.nodup_cons.mp hnd
      have hnd_cons2 := List.nodup_cons.mp hnd_cons.2
      split_ifs at hu with hpair
      · rcases List.mem_cons.mp hu with rfl | htl
        · exact Or.inl ⟨k₁, k₂, rfl, hpair⟩
        · refine pairSplit_spec m σ rest hnd_cons2.2 ?_ u htl
          intro k hk v hv
          obtain ⟨k', hk', hkv, hadj⟩ :=
            hclosed k (List.mem_cons_of_mem k₁ (List.mem_cons_of_mem k₂ hk)) v hv
          have hk_ne1 : k ≠ k₁ := fun h => hnd_cons.1 (List.mem_cons_of_mem k₂ (h ▸ hk))
          have hk_ne2 : k ≠ k₂ := fun h => hnd_cons2.1 (h ▸ hk)
          have hk'_ne1 : k' ≠ k₁ := by
            rintro rfl
            exact hk_ne2 (σ.posToVar_injective (Option.some.inj ((m.symm _ _ (hkv ▸ hv)).symm.trans hpair)))
          have hk'_ne2 : k' ≠ k₂ := by
            rintro rfl
            exact hk_ne1 (σ.posToVar_injective
              (Option.some.inj ((m.symm _ _ (hkv ▸ hv)).symm.trans (m.symm _ _ hpair))))
          have hk'_rest : k' ∈ rest :=
            (List.mem_cons.mp ((List.mem_cons.mp hk').resolve_left hk'_ne1)).resolve_left hk'_ne2
          have hadj1 : AdjInList ((k₂ :: rest).map σ.posToVar) (σ.posToVar k) v :=
            AdjInList.of_cons_ne (fun h => hk_ne1 (σ.posToVar_injective h))
              (fun h => hk'_ne1 (σ.posToVar_injective (hkv.trans h))) (by simpa using hadj)
          have hadj2 : AdjInList (rest.map σ.posToVar) (σ.posToVar k) v :=
            AdjInList.of_cons_ne (fun h => hk_ne2 (σ.posToVar_injective h))
              (fun h => hk'_ne2 (σ.posToVar_injective (hkv.trans h))) (by simpa using hadj1)
          exact ⟨k', hk'_rest, hkv, hadj2⟩
      · have hk1_none : m.mate (σ.posToVar k₁) = none := by
          cases hm : m.mate (σ.posToVar k₁) with
          | none => rfl
          | some v =>
              obtain ⟨k', _, _, r, hr1, hr2, hadj⟩ := hclosed k₁ List.mem_cons_self v hm
              let ms := (k₁ :: k₂ :: rest).map σ.posToVar
              have hnd_map : ms.Nodup := hnd.map σ.posToVar_injective
              have hidx0 : ∀ (idx : Nat) (hidx : idx < ms.length),
                  ms[idx] = σ.posToVar k₁ → idx = 0 := fun idx hidx heq =>
                Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd_map)
                  (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨0, by simp [ms]⟩) (by simpa [ms] using heq))
              rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hr0 : r = 0 := hidx0 r hr1 h1
                subst hr0
                simp only [List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero] at h2
                exact absurd (h2 ▸ hm) hpair
              · have hr0 : r + 1 = 0 := hidx0 (r + 1) hr2 h2
                omega
        rcases List.mem_cons.mp hu with rfl | htl
        · exact Or.inr ⟨k₁, rfl, hk1_none⟩
        · refine pairSplit_spec m σ (k₂ :: rest) hnd_cons.2 ?_ u htl
          intro k hk v hv
          obtain ⟨k', hk', hkv, hadj⟩ := hclosed k (List.mem_cons_of_mem k₁ hk) v hv
          have hk_ne1 : k ≠ k₁ := fun h => hnd_cons.1 (h ▸ hk)
          have hk'_ne1 : k' ≠ k₁ := by
            rintro rfl; have h1 := m.symm _ _ (hkv ▸ hv); rw [hk1_none] at h1; cases h1
          have hk'_tl : k' ∈ k₂ :: rest := (List.mem_cons.mp hk').resolve_left hk'_ne1
          have hadj1 : AdjInList ((k₂ :: rest).map σ.posToVar) (σ.posToVar k) v :=
            AdjInList.of_cons_ne (fun h => hk_ne1 (σ.posToVar_injective h))
              (fun h => hk'_ne1 (σ.posToVar_injective (hkv.trans h))) (by simpa using hadj)
          exact ⟨k', hk'_tl, hkv, hadj1⟩

/-- Every nonempty factor `P[i]` of a multilinear gate `P` with `≤ 2` vars/factor has a unique
canonical index, and `prodGatePoly P = C constProd * ∏_{nonempty} P[i].toMvPoly`. -/
private theorem prodGatePoly_eq_const_mul_nonempty {F : Type} [CommSemiring F] {n : Nat}
    (P : List (AffLinearForm F n)) :
    prodGatePoly P =
      MvPolynomial.C ((Finset.univ.filter fun i : Fin P.length => P[i.val].varSupport = ∅).prod
        fun i => P[i.val].const) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin P.length => P[i.val].varSupport.Nonempty),
        P[i.val].toMvPoly := by
  classical
  unfold prodGatePoly
  have hofFn : List.ofFn (fun i : Fin P.length => P[i.val].toMvPoly) =
      P.map AffLinearForm.toMvPoly := List.ofFn_getElem_eq_map P AffLinearForm.toMvPoly
  rw [← hofFn, List.prod_ofFn]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin P.length => P[i.val].varSupport = ∅)]
  congr 1
  · rw [map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    exact AffLinearForm.toMvPoly_of_varSupport_empty P[i.val] (Finset.mem_filter.mp hi).2
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp [Finset.nonempty_iff_ne_empty]

/-- Distinct elements of a list of lists with nodup flattening are pairwise disjoint. -/
private theorem list_flatten_nodup_disjoint {α : Type*} :
    ∀ (us : List (List α)) (a b : Nat) (ha : a < us.length) (hb : b < us.length),
      a ≠ b → us.flatten.Nodup → ∀ x, x ∈ us[a] → x ∉ us[b]
  | [], a, _, ha, _, _, _, _, _, _ => absurd ha (Nat.not_lt_zero a)
  | v :: vs, a, b, ha, hb, hab, hnd, x, hxa, hxb => by
      simp only [List.flatten_cons] at hnd
      have hd := List.nodup_append.mp hnd
      cases a with
      | zero =>
          cases b with
          | zero => exact hab rfl
          | succ b' =>
              exact hd.2.2 x hxa x (List.mem_flatten.mpr
                ⟨vs[b']'(by simp at hb; omega), List.getElem_mem _, hxb⟩) rfl
      | succ a' =>
          cases b with
          | zero =>
              exact hd.2.2 x hxb x (List.mem_flatten.mpr
                ⟨vs[a']'(by simp at ha; omega), List.getElem_mem _, hxa⟩) rfl
          | succ b' =>
              exact list_flatten_nodup_disjoint vs a' b' (by simpa using ha) (by simpa using hb)
                (by omega) hd.2.1 x hxa hxb

/-- Distinct elements of a list whose `flatMap f` is nodup have disjoint `f`-images. -/
private theorem list_flatMap_nodup_disjoint {α β : Type*} (bs : List α) (f : α → List β)
    (hnd : (bs.flatMap f).Nodup) {B₁ B₂ : α} (hB₁ : B₁ ∈ bs) (hB₂ : B₂ ∈ bs) (hne : B₁ ≠ B₂) :
    ∀ x ∈ f B₁, x ∉ f B₂ := by
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hB₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hB₂
  have hi_ne : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
  have hfm : bs.flatMap f = (bs.map f).flatten := by
    clear hnd hB₁ hB₂ hne i₁ hi₁ i₂ hi₂ hi_ne
    induction bs with | nil => rfl | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]
  rw [hfm] at hnd
  intro x hx1 hx2
  exact list_flatten_nodup_disjoint (bs.map f) i₁ i₂ (by simpa using hi₁) (by simpa using hi₂)
    hi_ne hnd x (by rw [List.getElem_map]; exact hx1) (by rw [List.getElem_map]; exact hx2)

/-- Block-duplication `dupMat2To4` commutes with `prodMatList`. -/
private theorem prodMatList_map_dup {S : Type} [CommRing S] :
    ∀ ms : List (Matrix (Fin 2) (Fin 2) S),
      prodMatList (ms.map dupMat2To4) = dupMat2To4 (prodMatList ms)
  | [] => dupMat2To4_one.symm
  | M :: ms => by
      simp only [List.map_cons, prodMatList, prodMatList_map_dup ms, dupMat2To4_mul]

-- Unique factor index containing variable `u` inside a gate `P` (if any).
private noncomputable def factorAt {F : Type} [Zero F] {n : Nat}
    (P : List (AffLinearForm F n)) (u : Fin n) : Option (Fin P.length) := by
  classical
  exact if h : ∃ i : Fin P.length, u ∈ P[i.val].varSupport then some (Classical.choose h) else none

private theorem factorAt_uniq {F : Type} [Zero F] {n : Nat}
    (P : List (AffLinearForm F n)) (hml : IsMultilinearGate P)
    (u : Fin n) (i : Fin P.length) (hi : u ∈ P[i.val].varSupport) :
    factorAt P u = some i := by
  classical
  unfold factorAt
  split_ifs with hex
  · have hch := Classical.choose_spec hex
    by_contra hne
    have hne' : Classical.choose hex ≠ i := fun h => hne (congrArg some h)
    exact Finset.disjoint_left.mp (hml _ i hne') hch hi
  · exact absurd ⟨i, hi⟩ hex

private theorem factorAt_none {F : Type} [Zero F] {n : Nat}
    (P : List (AffLinearForm F n)) (u : Fin n) (hnone : factorAt P u = none) :
    ∀ i : Fin P.length, u ∉ P[i.val].varSupport := by
  classical
  intro i hi
  unfold factorAt at hnone
  split_ifs at hnone with hex
  exact hex ⟨i, hi⟩

private theorem factorAt_some_mem {F : Type} [Zero F] {n : Nat}
    (P : List (AffLinearForm F n)) (u : Fin n) (i : Fin P.length) (h : factorAt P u = some i) :
    u ∈ P[i.val].varSupport := by
  classical
  unfold factorAt at h
  split_ifs at h with hex
  rw [← Option.some.inj h]; exact Classical.choose_spec hex

/-- Characterization of `gateToPartialMatching` edges in terms of 2-variable linear forms. -/
private theorem gateToPartialMatching_mate_iff {F : Type} [Zero F] {n : Nat}
    (P : List (AffLinearForm F n)) (hml : IsMultilinearGate P)
    (hcard : ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2) (u v : Fin n) :
    (gateToPartialMatching P hml hcard).mate u = some v ↔
      v ≠ u ∧ ∃ i : Fin P.length, P[i.val].varSupport = {u, v} :=
  gatePairOf_iff P hml u v

-- Indices of nonempty factors of `P` whose variables all lie at positions in `u`.
private noncomputable def unitFactorSet {F : Type} [Zero F] {n : Nat}
    (P : List (AffLinearForm F n)) (σ : VarOrder n) (u : List (Fin n)) : Finset (Fin P.length) :=
  by
    classical
    exact Finset.univ.filter fun i =>
      P[i.val].varSupport.Nonempty ∧ ∀ v ∈ P[i.val].varSupport, σ.varToPos v ∈ u

-- Product of all nonempty factors of `P` supported completely within position list `u`.
private noncomputable def unitFactorProd {F : Type} [CommSemiring F] {n : Nat}
    (P : List (AffLinearForm F n)) (σ : VarOrder n) (u : List (Fin n)) : MvPolynomial (Fin n) F :=
  ∏ i ∈ unitFactorSet P σ u, P[i.val].toMvPoly

/-- For any list `us` of pairwise-disjoint position blocks (`us.flatten.Nodup`), the product of
`unitFactorProd P σ` over `us` equals the product over all factors contained in some `u ∈ us`. -/
private theorem prod_unitFactorProd_of_nodup {F : Type} [CommSemiring F] {n : Nat}
    (P : List (AffLinearForm F n)) (σ : VarOrder n)
    (us : List (List (Fin n))) (hnd : us.flatten.Nodup) :
    (us.map (unitFactorProd P σ)).prod =
      ∏ i ∈ Finset.univ.filter (fun i : Fin P.length => ∃ u ∈ us, i ∈ unitFactorSet P σ u),
        P[i.val].toMvPoly := by
  classical
  have hfold : ∀ (vs : List (List (Fin n))), vs.flatten.Nodup →
      (vs.map (unitFactorProd P σ)).prod =
      ∏ i ∈ vs.foldr (fun v acc => unitFactorSet P σ v ∪ acc) ∅, P[i.val].toMvPoly := by
    intro vs
    induction vs with
    | nil => intro _; simp
    | cons v vs ih =>
        intro hndv
        simp only [List.flatten_cons] at hndv
        have hd := List.nodup_append.mp hndv
        simp only [List.map_cons, List.prod_cons, List.foldr_cons]
        rw [ih hd.2.1, unitFactorProd, ← Finset.prod_union]
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have hmem_f : ∀ (ws : List (List (Fin n))),
            i ∈ ws.foldr (fun w acc => unitFactorSet P σ w ∪ acc) ∅ →
            ∃ w ∈ ws, i ∈ unitFactorSet P σ w := by
          intro ws
          induction ws with
          | nil => intro h; simp at h
          | cons w ws ihw =>
              intro h; simp only [List.foldr_cons, Finset.mem_union] at h
              rcases h with h1 | h2
              · exact ⟨w, List.mem_cons_self, h1⟩
              · obtain ⟨w', hw', hiw'⟩ := ihw h2; exact ⟨w', List.mem_cons_of_mem w hw', hiw'⟩
        obtain ⟨w, hw, hiw⟩ := hmem_f vs hi2
        simp only [unitFactorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hiw
        obtain ⟨x, hx⟩ := hi1.1
        exact hd.2.2 _ (hi1.2 x hx) _ (List.mem_flatten.mpr ⟨w, hw, hiw.2 x hx⟩) rfl
  rw [hfold us hnd]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext i
  have hiff : ∀ (ws : List (List (Fin n))),
      i ∈ ws.foldr (fun w acc => unitFactorSet P σ w ∪ acc) ∅ ↔
      ∃ w ∈ ws, i ∈ unitFactorSet P σ w := by
    intro ws; induction ws with | nil => simp | cons w ws ihw => simp [ihw]
  simp [hiff]

/-- If a `pairSplit` unit `u` (either a matched pair or an unmatched singleton) contains one
variable of a `≤ 2`-variable multilinear factor `P[i]`, it contains ALL variables of `P[i]`. -/
private theorem pair_unit_covers_factor {F : Type} [Zero F] {n : Nat}
    (P : List (AffLinearForm F n)) (hml : IsMultilinearGate P)
    (hcard : ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2) (σ : VarOrder n)
    (u : List (Fin n))
    (hspec : (∃ k₁ k₂ : Fin n, u = [k₁, k₂] ∧
        (gateToPartialMatching P hml hcard).mate (σ.posToVar k₁) = some (σ.posToVar k₂)) ∨
      (∃ k : Fin n, u = [k] ∧
        (gateToPartialMatching P hml hcard).mate (σ.posToVar k) = none))
    (i : Fin P.length) {v₀ : Fin n} (hv₀ : v₀ ∈ P[i.val].varSupport)
    (hv₀_u : σ.varToPos v₀ ∈ u) :
    ∀ v ∈ P[i.val].varSupport, σ.varToPos v ∈ u := by
  intro v hv
  by_cases hvv₀ : v = v₀
  · exact hvv₀ ▸ hv₀_u
  · have hcard_i : P[i.val].varSupport.card ≤ 2 := hcard _ (List.getElem_mem _)
    have hsub : ({v₀, v} : Finset (Fin n)) ⊆ P[i.val].varSupport := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc2 : ({v₀, v} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hvv₀)
    have hsupp : P[i.val].varSupport = {v₀, v} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hpair := (gateToPartialMatching_mate_iff P hml hcard v₀ v).mpr ⟨hvv₀, i, hsupp⟩
    rcases hspec with ⟨k₁, k₂, rfl, hpm⟩ | ⟨k, rfl, hpm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₀_u ⊢
      rcases hv₀_u with h1 | h2
      · right
        have hkv : σ.posToVar k₁ = v₀ := by rw [← h1, σ.right_inv]
        have := Option.some.inj ((hkv ▸ hpm).symm.trans hpair)
        rw [← this, σ.left_inv]
      · left
        have hkv : σ.posToVar k₂ = v₀ := by rw [← h2, σ.right_inv]
        have hsym := (gateToPartialMatching P hml hcard).symm _ _ hpm
        have := Option.some.inj ((hkv ▸ hsym).symm.trans hpair)
        rw [← this, σ.left_inv]
    · have hk : k = σ.varToPos v₀ := (by simpa using hv₀_u : σ.varToPos v₀ = k).symm
      rw [hk, σ.right_inv, hpair] at hpm; cases hpm

-- Shared width-`2` layer matrix polynomial for adjacent-pair/singleton units of a `≤ 2`-var gate.
private noncomputable def adjLayerMat2 {F : Type} [CommRing F] {n : Nat}
    (P : List (AffLinearForm F n)) (σ : VarOrder n) (adjUnits : List (List (Fin n)))
    (k : Fin n) : MatPoly F 2 :=
  haveI : Decidable (∃ k₂ : Fin n, [k, k₂] ∈ adjUnits) := Classical.propDecidable _
  match factorAt P (σ.posToVar k) with
  | none => [mkMat2 1 0 0 0]
  | some i =>
      let ℓ := P[i.val]
      if ℓ.varSupport.card = 1 then
        [mkMat2 ℓ.const 0 0 0, mkMat2 (ℓ.coeff (σ.posToVar k)) 0 0 0]
      else if ∃ k₂ : Fin n, [k, k₂] ∈ adjUnits then
        [mkMat2 ℓ.const 1 0 0, mkMat2 (ℓ.coeff (σ.posToVar k)) 0 0 0]
      else
        [mkMat2 1 0 0 0, mkMat2 0 0 (ℓ.coeff (σ.posToVar k)) 0]

/-- Shared width-`2` evaluation lemma: on every unit `u ∈ adjUnits`, multiplying the evaluated
`adjLayerMat2` matrices along `u` produces `mkMat2 (unitFactorProd P σ u) 0 0 0`. -/
private theorem adjUnits_mat2_eval {F : Type} [Field F] {n : Nat}
    (P : List (AffLinearForm F n)) (hml : IsMultilinearGate P)
    (hcard : ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2) (σ : VarOrder n)
    (adjUnits : List (List (Fin n))) (hnd : adjUnits.flatten.Nodup)
    (hspec : ∀ u ∈ adjUnits,
      (∃ k₁ k₂ : Fin n, u = [k₁, k₂] ∧
        (gateToPartialMatching P hml hcard).mate (σ.posToVar k₁) = some (σ.posToVar k₂)) ∨
      (∃ k : Fin n, u = [k] ∧
        (gateToPartialMatching P hml hcard).mate (σ.posToVar k) = none))
    {u : List (Fin n)} (hu : u ∈ adjUnits) :
    prodMatList (u.map fun k =>
      evalMatPoly MvPolynomial.C (MvPolynomial.X (σ.posToVar k)) (adjLayerMat2 P σ adjUnits k)) =
      mkMat2 (unitFactorProd P σ u) 0 0 0 := by
  classical
  rcases hspec u hu with ⟨k₁, k₂, rfl, hpair⟩ | ⟨k, rfl, hnone⟩
  · obtain ⟨hne, i, hi_supp⟩ := (gateToPartialMatching_mate_iff P hml hcard _ _).mp hpair
    have hk1_in : σ.posToVar k₁ ∈ P[i.val].varSupport := by rw [hi_supp]; simp
    have hk2_in : σ.posToVar k₂ ∈ P[i.val].varSupport := by rw [hi_supp]; simp
    have hfac1 : factorAt P (σ.posToVar k₁) = some i := factorAt_uniq P hml _ i hk1_in
    have hfac2 : factorAt P (σ.posToVar k₂) = some i := factorAt_uniq P hml _ i hk2_in
    have hcard_ne1 : P[i.val].varSupport.card ≠ 1 := by
      rw [hi_supp, Finset.card_pair hne.symm]; omega
    have hl1 : ∃ k', [k₁, k'] ∈ adjUnits := ⟨k₂, hu⟩
    have hnotl2 : ¬ ∃ k', [k₂, k'] ∈ adjUnits := by
      rintro ⟨k₃, hk₃⟩
      have hne_u : [k₁, k₂] ≠ [k₂, k₃] := fun h =>
        hne (congrArg σ.posToVar (List.cons.inj h).1).symm
      obtain ⟨idx₁, hidx₁, heq₁⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨idx₂, hidx₂, heq₂⟩ := List.mem_iff_getElem.mp hk₃
      have hidx_ne : idx₁ ≠ idx₂ := fun h => hne_u (heq₁.symm.trans (h ▸ heq₂))
      exact list_flatten_nodup_disjoint adjUnits idx₁ idx₂ hidx₁ hidx₂ hidx_ne hnd k₂
        (by rw [heq₁]; simp) (by rw [heq₂]; simp)
    have hfac_eq : unitFactorProd P σ [k₁, k₂] = P[i.val].toMvPoly := by
      unfold unitFactorProd
      have hfilt : unitFactorSet P σ [k₁, k₂] = {i} := by
        ext j
        simp only [unitFactorSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨v, hv⟩, hall⟩
          have hv_in := hall v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_in
          by_contra hji
          rcases hv_in with h1 | h2
          · exact Finset.disjoint_left.mp (hml j i hji)
              (by rw [← σ.right_inv v, h1] at hv; exact hv) hk1_in
          · exact Finset.disjoint_left.mp (hml j i hji)
              (by rw [← σ.right_inv v, h2] at hv; exact hv) hk2_in
        · rintro rfl
          refine ⟨⟨_, hk1_in⟩, fun v hv => ?_⟩
          rw [hi_supp, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> simp [σ.left_inv]
      rw [hfilt, Finset.prod_singleton]
    rw [hfac_eq, AffLinearForm.toMvPoly_of_varSupport_pair P[i.val] hne.symm hi_supp]
    have hm1 : adjLayerMat2 P σ adjUnits k₁ =
        [mkMat2 P[i.val].const 1 0 0, mkMat2 (P[i.val].coeff (σ.posToVar k₁)) 0 0 0] := by
      unfold adjLayerMat2; rw [hfac1]; dsimp only
      simp only [hcard_ne1, ↓reduceIte, hl1]
    have hm2 : adjLayerMat2 P σ adjUnits k₂ =
        [mkMat2 1 0 0 0, mkMat2 0 0 (P[i.val].coeff (σ.posToVar k₂)) 0] := by
      unfold adjLayerMat2; rw [hfac2]; dsimp only
      simp only [hcard_ne1, ↓reduceIte, hnotl2]
    simp only [List.map_cons, List.map_nil, prodMatList, Matrix.mul_one, hm1, hm2, evalMatPoly_pair]
    apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;>
      simp [mkMat2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · cases hfac : factorAt P (σ.posToVar k) with
    | none =>
        have hnot_mem := factorAt_none P (σ.posToVar k) hfac
        have hfac_eq : unitFactorProd P σ [k] = 1 := by
          unfold unitFactorProd
          have hfilt : unitFactorSet P σ [k] = ∅ := by
            ext j
            simp only [unitFactorSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro ⟨v, hv⟩ hall
            have hv_eq : v = σ.posToVar k := by
              rw [← σ.right_inv v, show σ.varToPos v = k by simpa using hall v hv]
            exact hnot_mem j (hv_eq ▸ hv)
          rw [hfilt, Finset.prod_empty]
        rw [hfac_eq]
        have hm0 : adjLayerMat2 P σ adjUnits k = [mkMat2 1 0 0 0] := by
          unfold adjLayerMat2; rw [hfac]
        simp only [List.map_singleton, prodMatList, Matrix.mul_one, hm0, evalMatPoly_singleton]
        ext r s; fin_cases r <;> fin_cases s <;> simp [mkMat2]
    | some i =>
        have hk_in : σ.posToVar k ∈ P[i.val].varSupport := factorAt_some_mem P _ i hfac
        have hc1 : P[i.val].varSupport.card = 1 := by
          have hle := hcard P[i.val] (List.getElem_mem _)
          have hpos : 1 ≤ P[i.val].varSupport.card := Finset.one_le_card.mpr ⟨_, hk_in⟩
          by_contra hne1
          have hc2 : P[i.val].varSupport.card = 2 := by omega
          obtain ⟨u, v, huv, hsupp⟩ := Finset.card_eq_two.mp hc2
          have hmem : σ.posToVar k ∈ ({u, v} : Finset (Fin n)) := hsupp ▸ hk_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · have hpair := (gateToPartialMatching_mate_iff P hml hcard _ v).mpr
              ⟨h1 ▸ huv.symm, i, h1 ▸ hsupp⟩
            rw [hnone] at hpair; cases hpair
          · have hpair := (gateToPartialMatching_mate_iff P hml hcard _ u).mpr
              ⟨h2 ▸ huv, i, by rw [hsupp, h2, Finset.pair_comm]⟩
            rw [hnone] at hpair; cases hpair
        have hsupp : P[i.val].varSupport = {σ.posToVar k} := by
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
          exact (Finset.mem_singleton.mp (hw ▸ hk_in)) ▸ hw
        have hfac_eq : unitFactorProd P σ [k] = P[i.val].toMvPoly := by
          unfold unitFactorProd
          have hfilt : unitFactorSet P σ [k] = {i} := by
            ext j
            simp only [unitFactorSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨⟨v, hv⟩, hall⟩
              have hv_eq : v = σ.posToVar k := by
                rw [← σ.right_inv v, show σ.varToPos v = k by simpa using hall v hv]
              by_contra hji
              exact Finset.disjoint_left.mp (hml j i hji) (hv_eq ▸ hv) hk_in
            · rintro rfl
              refine ⟨⟨_, hk_in⟩, fun v hv => ?_⟩
              rw [hsupp, Finset.mem_singleton] at hv
              subst hv; simp [σ.left_inv]
          rw [hfilt, Finset.prod_singleton]
        rw [hfac_eq, AffLinearForm.toMvPoly_of_varSupport_singleton P[i.val] hsupp]
        have hm1 : adjLayerMat2 P σ adjUnits k =
            [mkMat2 P[i.val].const 0 0 0, mkMat2 (P[i.val].coeff (σ.posToVar k)) 0 0 0] := by
          unfold adjLayerMat2; rw [hfac]; dsimp only; simp only [hc1, ↓reduceIte]
        simp only [List.map_singleton, prodMatList, Matrix.mul_one, hm1, evalMatPoly_pair]
        ext r s; fin_cases r <;> fin_cases s <;> simp [mkMat2, mul_comm]

/-- Helper: build a width-`2` ROABP for `P₁` and a width-`4` ROABP for `P₂` sharing the exact
variable ordering `σ` produced by `twoMatching_block_decomposition`, and combine them via
`ROABP.add` to obtain a width-`6` ROABP. -/
private theorem pair_gates_width6_roabp {F : Type} [Field F] {n : Nat}
    (P₁ P₂ : List (AffLinearForm F n))
    (hml₁ : IsMultilinearGate P₁) (hcard₁ : ∀ ℓ ∈ P₁, ℓ.varSupport.card ≤ 2)
    (hml₂ : IsMultilinearGate P₂) (hcard₂ : ∀ ℓ ∈ P₂, ℓ.varSupport.card ≤ 2) :
    ∃ B : ROABP F n 6, B.toMvPoly = prodGatePoly P₁ + prodGatePoly P₂ := by
  classical
  let m₁ := gateToPartialMatching P₁ hml₁ hcard₁
  let m₂ := gateToPartialMatching P₂ hml₂ hcard₂
  obtain ⟨blocks, hblocks_val, hflat_nd, hflat_cov⟩ := twoMatching_block_decomposition m₁ m₂
  let L : List (Fin n) := blocks.flatMap MatchingBlock.verts
  let σ : VarOrder n := varOrderOfList L hflat_nd hflat_cov
  have hL_len : L.length = n := by
    have hset : L.toFinset = Finset.univ := by ext u; simp [L, hflat_cov u]
    rw [← List.toFinset_card_of_nodup hflat_nd, hset, Finset.card_univ, Fintype.card_fin]
  let blockPosList (B : MatchingBlock n) : List (Fin n) := B.verts.map σ.varToPos
  have hblocks_pos_flat : (blocks.map blockPosList).flatten = List.finRange n := by
    have hmap : ∀ bs : List (MatchingBlock n),
        (bs.map blockPosList).flatten = (bs.flatMap MatchingBlock.verts).map σ.varToPos := by
      intro bs; induction bs with | nil => rfl | cons B bs ih => simp [blockPosList, ih]
    rw [hmap blocks]
    apply List.ext_getElem
    · simp [L, hL_len]
    · intro idx h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      have hidx_n : idx < n := by simpa [L, hL_len] using h1
      have hL_eq : L[idx]'(by simpa [L] using h1) = σ.posToVar ⟨idx, hidx_n⟩ := rfl
      change σ.varToPos (L[idx]'(by simpa [L] using h1)) = ⟨idx, hidx_n⟩
      rw [hL_eq, σ.left_inv]
  have hblockPos_map : ∀ B : MatchingBlock n, (blockPosList B).map σ.posToVar = B.verts := fun B => by
    simp [blockPosList, List.map_map, Function.comp_def, σ.right_inv]
  have hdisj_blocks : ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ → ∀ x ∈ B₁.verts, x ∉ B₂.verts :=
    fun _ hB₁ _ hB₂ hne => list_flatMap_nodup_disjoint blocks MatchingBlock.verts hflat_nd hB₁ hB₂ hne
  -- **Part A: Width-2 ROABP for `P₁` under ordering `σ`.**
  let units₁ : List (List (Fin n)) := (blocks.map fun B => pairSplit m₁ σ (blockPosList B)).flatten
  have hunits₁_flat : units₁.flatten = List.finRange n := by
    rw [← hblocks_pos_flat]
    have hgen : ∀ bs : List (MatchingBlock n),
        ((bs.map fun B => pairSplit m₁ σ (blockPosList B)).flatten).flatten =
        (bs.map blockPosList).flatten := by
      intro bs; induction bs with
      | nil => rfl
      | cons B bs ih => simp only [List.map_cons, List.flatten_cons, List.flatten_append, pairSplit_flatten, ih]
    exact hgen blocks
  have hunits₁_spec : ∀ u ∈ units₁,
      (∃ k₁ k₂ : Fin n, u = [k₁, k₂] ∧ m₁.mate (σ.posToVar k₁) = some (σ.posToVar k₂)) ∨
      (∃ k : Fin n, u = [k] ∧ m₁.mate (σ.posToVar k) = none) := by
    intro u hu
    obtain ⟨us, hus, hu_in⟩ := List.mem_flatten.mp hu
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hus
    have hval := hblocks_val B hB
    refine pairSplit_spec m₁ σ (blockPosList B) (hval.1.map σ.varToPos_injective) ?_ u hu_in
    intro k hk v hv
    have hkB : σ.posToVar k ∈ B.verts := by
      rw [← hblockPos_map B]; exact List.mem_map_of_mem hk
    obtain ⟨hvB, hadj⟩ := hval.2.2.1 _ hkB v hv
    refine ⟨σ.varToPos v, List.mem_map_of_mem hvB, σ.right_inv v, ?_⟩
    rwa [hblockPos_map B]
  let constProd₁ : F :=
    (Finset.univ.filter fun i : Fin P₁.length => P₁[i.val].varSupport = ∅).prod fun i => P₁[i.val].const
  let B₁ : ROABP F n 2 :=
    { order := σ
      init := fun a => if a.val = 0 then constProd₁ else 0
      layers := adjLayerMat2 P₁ σ units₁
      final := fun a => if a.val = 0 then 1 else 0 }
  have hB₁_eval : B₁.toMvPoly = prodGatePoly P₁ := by
    have hnd₁ : units₁.flatten.Nodup := hunits₁_flat ▸ List.nodup_finRange n
    have hunit₁ : ∀ u ∈ units₁, ∀ p : MvPolynomial (Fin n) F,
        vecMul (fun a : Fin 2 => if a.val = 0 then p else 0)
          (B₁.evalLayerList MvPolynomial.C MvPolynomial.X u) =
        fun a : Fin 2 => if a.val = 0 then p * unitFactorProd P₁ σ u else 0 := by
      intro u hu p
      have hev : B₁.evalLayerList MvPolynomial.C MvPolynomial.X u =
          mkMat2 (unitFactorProd P₁ σ u) 0 0 0 :=
        adjUnits_mat2_eval P₁ hml₁ hcard₁ σ units₁ hnd₁ hunits₁_spec hu
      rw [hev]
      funext a; fin_cases a <;> simp [Matrix.vecMul, dotProduct, mkMat2]
    rw [roabp_eval_of_units (by omega) B₁ constProd₁ rfl rfl units₁ hunits₁_flat
        (unitFactorProd P₁ σ) hunit₁,
      prod_unitFactorProd_of_nodup P₁ σ units₁ hnd₁, prodGatePoly_eq_const_mul_nonempty P₁]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, unitFactorSet]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · rintro ⟨v₀, hv₀⟩
      obtain ⟨u, hu, hv₀_u⟩ := List.mem_flatten.mp (hunits₁_flat ▸ List.mem_finRange (σ.varToPos v₀))
      exact ⟨u, hu, ⟨v₀, hv₀⟩, pair_unit_covers_factor P₁ hml₁ hcard₁ σ u (hunits₁_spec u hu) i hv₀ hv₀_u⟩
  -- **Part B: Width-4 ROABP for `P₂` under the exact same ordering `σ`.**
  let isWrapBlock (B : MatchingBlock n) : Prop :=
    4 ≤ B.verts.length ∧
    ∃ (h0 : 0 < B.verts.length) (hl : B.verts.length - 1 < B.verts.length),
      m₂.mate B.verts[0] = some B.verts[B.verts.length - 1]
  let blockMidPos (B : MatchingBlock n) : List (Fin n) := ((blockPosList B).tail).dropLast
  let blockUnits2 (B : MatchingBlock n) : List (List (Fin n)) :=
    if isWrapBlock B then [blockPosList B] else pairSplit m₂ σ (blockPosList B)
  let units₂ : List (List (Fin n)) := (blocks.map blockUnits2).flatten
  have hunits₂_flat : units₂.flatten = List.finRange n := by
    rw [← hblocks_pos_flat]
    have hgen : ∀ bs : List (MatchingBlock n),
        ((bs.map blockUnits2).flatten).flatten = (bs.map blockPosList).flatten := by
      intro bs; induction bs with
      | nil => rfl
      | cons B bs ih =>
          simp only [List.map_cons, List.flatten_cons, List.flatten_append, ih, blockUnits2]
          split_ifs
          · simp
          · rw [pairSplit_flatten]
    exact hgen blocks
  have hnonwrap_adj : ∀ B ∈ blocks, ¬ isWrapBlock B →
      ∀ k ∈ blockPosList B, ∀ v : Fin n, m₂.mate (σ.posToVar k) = some v →
        ∃ k' ∈ blockPosList B, σ.posToVar k' = v ∧
          AdjInList ((blockPosList B).map σ.posToVar) (σ.posToVar k) v := by
    intro B hB hnot k hk v hv
    have hval := hblocks_val B hB
    have hkB : σ.posToVar k ∈ B.verts := by rw [← hblockPos_map B]; exact List.mem_map_of_mem hk
    obtain ⟨hvB, hcases⟩ := hval.2.2.2 _ hkB v hv
    refine ⟨σ.varToPos v, List.mem_map_of_mem hvB, σ.right_inv v, ?_⟩
    rw [hblockPos_map B]
    rcases hcases with hadj | ⟨_, hlen4, h0, hl, hpair⟩
    · exact hadj
    · exfalso; apply hnot; refine ⟨hlen4, h0, hl, ?_⟩
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hv
      · rw [h1, h2]; exact m₂.symm _ _ hv
  have hwrap_split : ∀ B ∈ blocks, ∀ hwrap : isWrapBlock B,
      ∃ (k₀ k₁ : Fin n),
        blockPosList B = [k₀] ++ blockMidPos B ++ [k₁] ∧
        σ.posToVar k₀ = B.verts[0]'(by have := hwrap.1; omega) ∧
        σ.posToVar k₁ = B.verts[B.verts.length - 1]'(by have := hwrap.1; omega) ∧
        m₂.mate (σ.posToVar k₀) = some (σ.posToVar k₁) ∧
        (blockMidPos B).Nodup ∧
        (∀ k ∈ blockMidPos B, ∀ v : Fin n, m₂.mate (σ.posToVar k) = some v →
          ∃ k' ∈ blockMidPos B, σ.posToVar k' = v ∧
            AdjInList ((blockMidPos B).map σ.posToVar) (σ.posToVar k) v) := by
    intro B hB hwrap
    have hval := hblocks_val B hB
    obtain ⟨hlen4, h0, hl, hm2_end⟩ := hwrap
    let k₀ : Fin n := σ.varToPos B.verts[0]
    let k₁ : Fin n := σ.varToPos B.verts[B.verts.length - 1]
    have hpos_len : (blockPosList B).length = B.verts.length := by simp [blockPosList]
    have hsplit : blockPosList B = [k₀] ++ blockMidPos B ++ [k₁] := by
      apply List.ext_getElem
      · simp [blockMidPos, hpos_len]; omega
      · intro idx h1 h2
        have hidx_lt : idx < B.verts.length := by simpa [hpos_len] using h1
        have hmid_len : (blockMidPos B).length = B.verts.length - 2 := by
          simp [blockMidPos, hpos_len]; omega
        by_cases hidx0 : idx = 0
        · subst hidx0; simp [blockPosList, k₀]
        · by_cases hidxL : idx = B.verts.length - 1
          · subst hidxL
            rw [List.getElem_append_right (by simp [hmid_len]; omega)]
            simp [blockPosList, k₁]
          · rw [List.getElem_append_left (by simp [hmid_len]; omega)]
            let lhs := [k₀] ++ blockMidPos B
            let mid := blockMidPos B
            have hcons : lhs[idx]'(by simp [lhs, hmid_len]; omega) =
                mid[idx - 1]'(by simp [mid, hmid_len]; omega) := by
              cases idx with
              | zero => exact absurd rfl hidx0
              | succ idx' => simp [lhs, mid]
            let bpos := blockPosList B
            change bpos[idx] = lhs[idx]'(by simp [lhs, hmid_len]; omega)
            rw [hcons]
            simp [bpos, mid, blockMidPos, List.getElem_dropLast, List.getElem_tail, blockPosList]
            congr 2; omega
    have hnd_pos : (blockPosList B).Nodup := hval.1.map σ.varToPos_injective
    rw [hsplit] at hnd_pos
    have hd1 := List.nodup_append.mp hnd_pos
    have hd2 := List.nodup_append.mp hd1.1
    have hmid_nd : (blockMidPos B).Nodup := hd2.2.1
    have hk0_not_mid : k₀ ∉ blockMidPos B := fun hm => hd2.2.2 k₀ List.mem_cons_self k₀ hm rfl
    have hk1_not_mid : k₁ ∉ blockMidPos B := fun hm =>
      hd1.2.2 k₁ (List.mem_append_right _ hm) k₁ List.mem_cons_self rfl
    have hm2_k0 : m₂.mate (σ.posToVar k₀) = some (σ.posToVar k₁) := by
      simpa [k₀, k₁, σ.right_inv] using hm2_end
    refine ⟨k₀, k₁, hsplit, σ.right_inv _, σ.right_inv _, hm2_k0, hmid_nd, ?_⟩
    intro k hk v hv
    have hk_inB : k ∈ blockPosList B := by rw [hsplit]; simp [hk]
    have hkB : σ.posToVar k ∈ B.verts := by rw [← hblockPos_map B]; exact List.mem_map_of_mem hk_inB
    obtain ⟨hvB, hcases⟩ := hval.2.2.2 _ hkB v hv
    let k' : Fin n := σ.varToPos v
    have hk'_inB : k' ∈ blockPosList B := List.mem_map_of_mem hvB
    have hk'_ne0 : k' ≠ k₀ := fun heq => by
      have hsym := m₂.symm _ _ (show m₂.mate (σ.posToVar k) = some (σ.posToVar k₀) by
        rw [← heq]; simpa [k', σ.right_inv] using hv)
      exact hk1_not_mid ((σ.posToVar_injective (Option.some.inj (hsym.symm.trans hm2_k0))) ▸ hk)
    have hk'_ne1 : k' ≠ k₁ := fun heq => by
      have hsym := m₂.symm _ _ (show m₂.mate (σ.posToVar k) = some (σ.posToVar k₁) by
        rw [← heq]; simpa [k', σ.right_inv] using hv)
      have hEq := σ.posToVar_injective (Option.some.inj (hsym.symm.trans (m₂.symm _ _ hm2_k0)))
      exact hk0_not_mid (hEq ▸ hk)
    have hk'_mid : k' ∈ blockMidPos B := by
      rw [hsplit] at hk'_inB
      simp only [List.mem_append, List.mem_singleton] at hk'_inB
      rcases hk'_inB with (h0' | hm) | h1'
      · exact absurd h0' hk'_ne0
      · exact hm
      · exact absurd h1' hk'_ne1
    have hk_ne0 : k ≠ k₀ := fun h => hk0_not_mid (h ▸ hk)
    have hk_ne1 : k ≠ k₁ := fun h => hk1_not_mid (h ▸ hk)
    have hadjB : AdjInList B.verts (σ.posToVar k) v := by
      rcases hcases with hadj | ⟨_, _, _, _, hpair⟩
      · exact hadj
      · exfalso
        rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hk_ne0 (by rw [← σ.left_inv k, ← h1])
        · exact hk_ne1 (by rw [← σ.left_inv k, ← h2])
    have hB_map : B.verts = σ.posToVar k₀ :: ((blockMidPos B).map σ.posToVar ++ [σ.posToVar k₁]) := by
      rw [← hblockPos_map B, hsplit]; simp
    rw [hB_map] at hadjB
    have hadj1 := AdjInList.of_cons_ne (fun h => hk_ne0 (σ.posToVar_injective h))
      (fun h => hk'_ne0 (σ.posToVar_injective ((σ.right_inv v).trans h))) hadjB
    have hadj2 := AdjInList.of_concat_ne (fun h => hk_ne1 (σ.posToVar_injective h))
      (fun h => hk'_ne1 (σ.posToVar_injective ((σ.right_inv v).trans h))) hadj1
    exact ⟨k', hk'_mid, σ.right_inv v, hadj2⟩
  let adjUnits2 : List (List (Fin n)) :=
    (blocks.map fun B =>
      if isWrapBlock B then pairSplit m₂ σ (blockMidPos B) else pairSplit m₂ σ (blockPosList B)).flatten
  let isWrapStart2 (k : Fin n) : Prop :=
    ∃ B ∈ blocks, isWrapBlock B ∧ ∃ h0 : 0 < B.verts.length, σ.posToVar k = B.verts[0]
  let isWrapEnd2 (k : Fin n) : Prop :=
    ∃ B ∈ blocks, isWrapBlock B ∧ ∃ hl : B.verts.length - 1 < B.verts.length,
      σ.posToVar k = B.verts[B.verts.length - 1]
  let mkStartMat (c a : F) : MatPoly F 4 :=
    [ Matrix.of (fun r s : Fin 4 =>
        if r.val = 0 ∧ s.val = 0 then c else if r.val = 0 ∧ s.val = 2 then 1 else 0),
      Matrix.of (fun r s : Fin 4 => if r.val = 0 ∧ s.val = 0 then a else 0) ]
  let mkEndMat (b : F) : MatPoly F 4 :=
    [ Matrix.of (fun r s : Fin 4 => if r.val = 0 ∧ s.val = 0 then 1 else 0),
      Matrix.of (fun r s : Fin 4 => if r.val = 2 ∧ s.val = 0 then b else 0) ]
  let layerMat2 (k : Fin n) : MatPoly F 4 :=
    if isWrapStart2 k then
      match factorAt P₂ (σ.posToVar k) with
      | some i => mkStartMat P₂[i.val].const (P₂[i.val].coeff (σ.posToVar k))
      | none => (adjLayerMat2 P₂ σ adjUnits2 k).map dupMat2To4
    else if isWrapEnd2 k then
      match factorAt P₂ (σ.posToVar k) with
      | some i => mkEndMat (P₂[i.val].coeff (σ.posToVar k))
      | none => (adjLayerMat2 P₂ σ adjUnits2 k).map dupMat2To4
    else
      (adjLayerMat2 P₂ σ adjUnits2 k).map dupMat2To4
  let constProd₂ : F :=
    (Finset.univ.filter fun i : Fin P₂.length => P₂[i.val].varSupport = ∅).prod fun i => P₂[i.val].const
  let B₂ : ROABP F n 4 :=
    { order := σ
      init := fun a => if a.val = 0 then constProd₂ else 0
      layers := layerMat2
      final := fun a => if a.val = 0 then 1 else 0 }
  have hadj2_nd : adjUnits2.flatten.Nodup := by
    have hsub : ∀ bs : List (MatchingBlock n), (bs.map blockPosList).flatten.Nodup →
        ((bs.map fun B => if isWrapBlock B then pairSplit m₂ σ (blockMidPos B)
          else pairSplit m₂ σ (blockPosList B)).flatten).flatten.Nodup ∧
        ∀ x ∈ ((bs.map fun B => if isWrapBlock B then pairSplit m₂ σ (blockMidPos B)
          else pairSplit m₂ σ (blockPosList B)).flatten).flatten,
          x ∈ (bs.map blockPosList).flatten := by
      intro bs; induction bs with
      | nil => intro _; exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
      | cons B bs ih =>
          intro hnd; simp only [List.map_cons, List.flatten_cons] at hnd ⊢
          have hd := List.nodup_append.mp hnd
          obtain ⟨ih_nd, ih_mem⟩ := ih hd.2.1
          have hmid_sub : ∀ x ∈ blockMidPos B, x ∈ blockPosList B := fun _ hx =>
            List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
          split_ifs
          · simp only [List.flatten_append, pairSplit_flatten]
            exact ⟨List.nodup_append.mpr ⟨List.Nodup.sublist (List.dropLast_sublist _) hd.1.tail, ih_nd,
              fun a ha b hb => hd.2.2 a (hmid_sub a ha) b (ih_mem b hb)⟩, fun x hx =>
              (List.mem_append.mp hx).elim (fun h => List.mem_append_left _ (hmid_sub x h))
                (fun h => List.mem_append_right _ (ih_mem x h))⟩
          · simp only [List.flatten_append, pairSplit_flatten]
            exact ⟨List.nodup_append.mpr ⟨hd.1, ih_nd, fun a ha b hb =>
              hd.2.2 a ha b (ih_mem b hb)⟩, fun x hx =>
              (List.mem_append.mp hx).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (ih_mem x h))⟩
    exact (hsub blocks (hblocks_pos_flat ▸ List.nodup_finRange n)).1
  have hadj2_spec : ∀ u ∈ adjUnits2,
      (∃ k₁ k₂ : Fin n, u = [k₁, k₂] ∧ m₂.mate (σ.posToVar k₁) = some (σ.posToVar k₂)) ∨
      (∃ k : Fin n, u = [k] ∧ m₂.mate (σ.posToVar k) = none) := by
    intro u hu
    obtain ⟨us, hus, hu_in⟩ := List.mem_flatten.mp hu
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hus
    split_ifs at hu_in with hwrap
    · obtain ⟨_, _, _, _, _, _, hmid_nd, hmid_adj⟩ := hwrap_split B hB hwrap
      exact pairSplit_spec m₂ σ (blockMidPos B) hmid_nd hmid_adj u hu_in
    · exact pairSplit_spec m₂ σ (blockPosList B)
        ((hblocks_val B hB).1.map σ.varToPos_injective) (hnonwrap_adj B hB hwrap) u hu_in
  have hadj2_no_wrap : ∀ u ∈ adjUnits2, ∀ k ∈ u, ¬ isWrapStart2 k ∧ ¬ isWrapEnd2 k := by
    intro u hu k hk
    obtain ⟨us, hus, hu_in⟩ := List.mem_flatten.mp hu
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hus
    have hk_in_slice : k ∈ (if isWrapBlock B then blockMidPos B else blockPosList B) := by
      split_ifs at hu_in ⊢
      · rw [← pairSplit_flatten m₂ σ (blockMidPos B)]; exact List.mem_flatten.mpr ⟨u, hu_in, hk⟩
      · rw [← pairSplit_flatten m₂ σ (blockPosList B)]; exact List.mem_flatten.mpr ⟨u, hu_in, hk⟩
    have hk_inB : σ.posToVar k ∈ B.verts := by
      have hk_pos : k ∈ blockPosList B := by
        split_ifs at hk_in_slice
        · exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hk_in_slice)
        · exact hk_in_slice
      rw [← hblockPos_map B]; exact List.mem_map_of_mem hk_pos
    constructor
    · rintro ⟨B', hB', hwrap', h0', heq⟩
      by_cases hBB' : B = B'
      · subst hBB'
        simp only [hwrap', ↓reduceIte] at hk_in_slice
        obtain ⟨k₀, k₁, hsp, hk0_v, _, _, _, _⟩ := hwrap_split B hB hwrap'
        have hk0_eq : k = k₀ := σ.posToVar_injective (heq.trans hk0_v.symm)
        have hnd_pos : (blockPosList B).Nodup := (hblocks_val B hB).1.map σ.varToPos_injective
        rw [hsp] at hnd_pos
        have hd := List.nodup_append.mp (List.nodup_append.mp hnd_pos).1
        exact hd.2.2 k₀ List.mem_cons_self k₀ (hk0_eq ▸ hk_in_slice) rfl
      · exact hdisj_blocks B hB B' hB' hBB' (σ.posToVar k) hk_inB (heq ▸ List.getElem_mem _)
    · rintro ⟨B', hB', hwrap', hl', heq⟩
      by_cases hBB' : B = B'
      · subst hBB'
        simp only [hwrap', ↓reduceIte] at hk_in_slice
        obtain ⟨k₀, k₁, hsp, _, hk1_v, _, _, _⟩ := hwrap_split B hB hwrap'
        have hk1_eq : k = k₁ := σ.posToVar_injective (heq.trans hk1_v.symm)
        have hnd_pos : (blockPosList B).Nodup := (hblocks_val B hB).1.map σ.varToPos_injective
        rw [hsp] at hnd_pos
        have hd := List.nodup_append.mp hnd_pos
        exact hd.2.2 k₁ (List.mem_append_right _ (hk1_eq ▸ hk_in_slice)) k₁ List.mem_cons_self rfl
      · exact hdisj_blocks B hB B' hB' hBB' (σ.posToVar k) hk_inB (heq ▸ List.getElem_mem _)
  have hadj2_eval : ∀ u ∈ adjUnits2,
      B₂.evalLayerList MvPolynomial.C MvPolynomial.X u =
        dupMat2To4 (mkMat2 (unitFactorProd P₂ σ u) 0 0 0) := by
    intro u hu
    have hmap : u.map (fun k => evalMatPoly MvPolynomial.C (MvPolynomial.X (σ.posToVar k)) (B₂.layers k)) =
        (u.map fun k => evalMatPoly MvPolynomial.C (MvPolynomial.X (σ.posToVar k))
          (adjLayerMat2 P₂ σ adjUnits2 k)).map dupMat2To4 := by
      rw [List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have hno := hadj2_no_wrap u hu k hk
      simp only [Function.comp_def, B₂, layerMat2, hno.1, hno.2, ↓reduceIte, evalMatPoly_dup]
    unfold ROABP.evalLayerList
    rw [hmap, prodMatList_map_dup, adjUnits_mat2_eval P₂ hml₂ hcard₂ σ adjUnits2 hadj2_nd hadj2_spec hu]
  have hB₂_eval : B₂.toMvPoly = prodGatePoly P₂ := by
    have hnd₂ : units₂.flatten.Nodup := hunits₂_flat ▸ List.nodup_finRange n
    have hunit₂ : ∀ u ∈ units₂, ∀ p : MvPolynomial (Fin n) F,
        vecMul (fun a : Fin 4 => if a.val = 0 then p else 0)
          (B₂.evalLayerList MvPolynomial.C MvPolynomial.X u) =
        fun a : Fin 4 => if a.val = 0 then p * unitFactorProd P₂ σ u else 0 := by
      intro u hu p
      obtain ⟨us, hus, hu_in⟩ := List.mem_flatten.mp hu
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hus
      dsimp only [blockUnits2] at hu_in
      split_ifs at hu_in with hwrap
      · have hu_eq : u = blockPosList B := by simpa using hu_in
        subst hu_eq
        obtain ⟨k₀, k₁, hsp, hk0_vert, hk1_vert, hm2_end, hmid_nd, hmid_adj⟩ :=
          hwrap_split B hB hwrap
        obtain ⟨hne, i_close, hi_supp⟩ := (gateToPartialMatching_mate_iff P₂ hml₂ hcard₂ _ _).mp hm2_end
        have hk0_in : σ.posToVar k₀ ∈ P₂[i_close.val].varSupport := by rw [hi_supp]; simp
        have hk1_in : σ.posToVar k₁ ∈ P₂[i_close.val].varSupport := by rw [hi_supp]; simp
        have hfac0 := factorAt_uniq P₂ hml₂ _ _ hk0_in
        have hfac1 := factorAt_uniq P₂ hml₂ _ _ hk1_in
        have hlen4 := hwrap.1
        have hws0 : isWrapStart2 k₀ := ⟨B, hB, hwrap, by omega, hk0_vert⟩
        have hwe1 : isWrapEnd2 k₁ := ⟨B, hB, hwrap, by omega, hk1_vert⟩
        have hnot_ws1 : ¬ isWrapStart2 k₁ := by
          rintro ⟨B', hB', _, _, heq⟩
          by_cases hBB' : B = B'
          · subst hBB'; exact hne (heq.trans hk0_vert.symm)
          · exact hdisj_blocks B hB B' hB' hBB' (σ.posToVar k₁)
              (hk1_vert ▸ List.getElem_mem _) (heq ▸ List.getElem_mem _)
        let midUnits := pairSplit m₂ σ (blockMidPos B)
        have hmid_mem : ∀ v ∈ midUnits, v ∈ adjUnits2 := fun v hv =>
          List.mem_flatten.mpr ⟨midUnits, List.mem_map.mpr ⟨B, hB, by simp [midUnits, hwrap]⟩, hv⟩
        have hmid_ne : midUnits ≠ [] := by
          intro hemp
          have h0 : (blockMidPos B).length = 0 := by
            rw [← pairSplit_flatten m₂ σ (blockMidPos B)]
            change midUnits.flatten.length = 0; rw [hemp]; rfl
          have : (blockMidPos B).length = B.verts.length - 2 := by
            simp [blockMidPos, blockPosList]; omega
          omega
        have hmid_eval : B₂.evalLayerList MvPolynomial.C MvPolynomial.X (blockMidPos B) =
            dupMat2To4 (mkMat2 (midUnits.map (unitFactorProd P₂ σ)).prod 0 0 0) := by
          rw [← pairSplit_flatten m₂ σ (blockMidPos B)]
          have hfold_dup : ∀ (vs : List (List (Fin n))), vs ≠ [] → (∀ v ∈ vs, v ∈ adjUnits2) →
              B₂.evalLayerList MvPolynomial.C MvPolynomial.X vs.flatten =
              dupMat2To4 (mkMat2 (vs.map (unitFactorProd P₂ σ)).prod 0 0 0) := by
            intro vs
            induction vs with
            | nil => intro h; exact absurd rfl h
            | cons v vs ihv =>
                intro _ hmem
                cases vs with
                | nil => simpa [List.flatten_cons] using hadj2_eval v (hmem v List.mem_cons_self)
                | cons v' vs' =>
                    simp only [List.flatten_cons, List.map_cons, List.prod_cons]
                    rw [ROABP.evalLayerList, List.map_append, prodMatList_append]
                    change B₂.evalLayerList MvPolynomial.C MvPolynomial.X v *
                      B₂.evalLayerList MvPolynomial.C MvPolynomial.X (v' :: vs').flatten = _
                    rw [hadj2_eval v (hmem v List.mem_cons_self),
                      ihv (List.cons_ne_nil _ _) (fun w hw => hmem w (List.mem_cons_of_mem v hw)),
                      dupMat2To4_mul]
                    congr 1; ext r s; fin_cases r <;> fin_cases s <;>
                      simp [mkMat2, Matrix.mul_apply, Fin.sum_univ_two]
          exact hfold_dup midUnits hmid_ne hmid_mem
        have hfac_block : unitFactorProd P₂ σ (blockPosList B) =
            P₂[i_close.val].toMvPoly * (midUnits.map (unitFactorProd P₂ σ)).prod := by
          have hnd_mid : midUnits.flatten.Nodup := by rw [pairSplit_flatten]; exact hmid_nd
          rw [prod_unitFactorProd_of_nodup P₂ σ midUnits hnd_mid]
          have hmid_set : Finset.univ.filter (fun j : Fin P₂.length =>
              ∃ w ∈ midUnits, j ∈ unitFactorSet P₂ σ w) = unitFactorSet P₂ σ (blockMidPos B) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨w, hw, hjw⟩
              simp only [unitFactorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hjw ⊢
              exact ⟨hjw.1, fun v hv => by
                rw [← pairSplit_flatten m₂ σ (blockMidPos B)]
                exact List.mem_flatten.mpr ⟨w, hw, hjw.2 v hv⟩⟩
            · intro hj
              simp only [unitFactorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              obtain ⟨v₀, hv₀⟩ := hj.1
              have hv₀_flat : σ.varToPos v₀ ∈ midUnits.flatten := by
                rw [pairSplit_flatten]; exact hj.2 v₀ hv₀
              obtain ⟨w, hw, hv₀_w⟩ := List.mem_flatten.mp hv₀_flat
              refine ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, ?_⟩⟩
              exact pair_unit_covers_factor P₂ hml₂ hcard₂ σ w
                (pairSplit_spec m₂ σ (blockMidPos B) hmid_nd hmid_adj w hw) j hv₀ hv₀_w
          rw [hmid_set]
          have hset_eq : unitFactorSet P₂ σ (blockPosList B) =
              insert i_close (unitFactorSet P₂ σ (blockMidPos B)) := by
            ext j
            simp only [unitFactorSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hne_j, hall⟩
              by_cases hji : j = i_close
              · exact Or.inl hji
              · right
                refine ⟨hne_j, fun v hv => ?_⟩
                have hv_in := hall v hv
                rw [hsp] at hv_in
                simp only [List.mem_append, List.mem_singleton] at hv_in
                rcases hv_in with (h0' | hm) | h1'
                · exfalso; exact Finset.disjoint_left.mp (hml₂ j i_close hji)
                    (by rw [← σ.right_inv v, h0'] at hv; exact hv) hk0_in
                · exact hm
                · exfalso; exact Finset.disjoint_left.mp (hml₂ j i_close hji)
                    (by rw [← σ.right_inv v, h1'] at hv; exact hv) hk1_in
            · rintro (rfl | ⟨hne_j, hall⟩)
              · refine ⟨⟨_, hk0_in⟩, fun v hv => ?_⟩
                rw [hi_supp, Finset.mem_insert, Finset.mem_singleton] at hv
                rw [hsp]; rcases hv with rfl | rfl <;> simp [σ.left_inv]
              · exact ⟨hne_j, fun v hv => by rw [hsp]; simp [hall v hv]⟩
          have hi_not : i_close ∉ unitFactorSet P₂ σ (blockMidPos B) := by
            simp only [unitFactorSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
            intro _ hall
            have hk0_m := hall (σ.posToVar k₀) hk0_in
            rw [σ.left_inv] at hk0_m
            have hnd_pos : (blockPosList B).Nodup := (hblocks_val B hB).1.map σ.varToPos_injective
            rw [hsp] at hnd_pos
            exact (List.nodup_append.mp (List.nodup_append.mp hnd_pos).1).2.2
              k₀ List.mem_cons_self k₀ hk0_m rfl
          unfold unitFactorProd
          rw [hset_eq, Finset.prod_insert hi_not]
        rw [hsp, ROABP.evalLayerList, List.map_append, List.map_append, prodMatList_append,
          prodMatList_append]
        change vecMul (fun a : Fin 4 => if a.val = 0 then p else 0)
          (B₂.evalLayerList MvPolynomial.C MvPolynomial.X [k₀] *
           B₂.evalLayerList MvPolynomial.C MvPolynomial.X (blockMidPos B) *
           B₂.evalLayerList MvPolynomial.C MvPolynomial.X [k₁]) = _
        have hstart_ev : B₂.evalLayerList MvPolynomial.C MvPolynomial.X [k₀] =
            evalMatPoly MvPolynomial.C (MvPolynomial.X (σ.posToVar k₀))
              (mkStartMat P₂[i_close.val].const (P₂[i_close.val].coeff (σ.posToVar k₀))) := by
          simp only [ROABP.evalLayerList, List.map_singleton, prodMatList, Matrix.mul_one,
            B₂, layerMat2, hws0, ↓reduceIte, hfac0]
        have hend_ev : B₂.evalLayerList MvPolynomial.C MvPolynomial.X [k₁] =
            evalMatPoly MvPolynomial.C (MvPolynomial.X (σ.posToVar k₁))
              (mkEndMat (P₂[i_close.val].coeff (σ.posToVar k₁))) := by
          simp only [ROABP.evalLayerList, List.map_singleton, prodMatList, Matrix.mul_one,
            B₂, layerMat2, hnot_ws1, hwe1, ↓reduceIte, hfac1]
        rw [hstart_ev, hmid_eval, hend_ev, ← hsp, hfac_block,
          AffLinearForm.toMvPoly_of_varSupport_pair P₂[i_close.val] hne.symm hi_supp]
        funext a; (fin_cases a <;>
          simp [Matrix.vecMul, dotProduct, mkStartMat, mkEndMat, dupMat2To4, mkMat2,
            evalMatPoly_pair, Matrix.mul_apply, Fin.sum_univ_four, -mul_eq_mul_left_iff]); ring
      · have hu_adj : u ∈ adjUnits2 := List.mem_flatten.mpr
          ⟨pairSplit m₂ σ (blockPosList B), List.mem_map.mpr ⟨B, hB, by simp [hwrap]⟩, hu_in⟩
        rw [hadj2_eval u hu_adj]
        funext a; fin_cases a <;>
          simp [Matrix.vecMul, dotProduct, dupMat2To4, mkMat2, Fin.sum_univ_four]
    rw [roabp_eval_of_units (by omega) B₂ constProd₂ rfl rfl units₂ hunits₂_flat
        (unitFactorProd P₂ σ) hunit₂,
      prod_unitFactorProd_of_nodup P₂ σ units₂ hnd₂, prodGatePoly_eq_const_mul_nonempty P₂]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, unitFactorSet]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · rintro ⟨v₀, hv₀⟩
      obtain ⟨u, hu, hv₀_u⟩ := List.mem_flatten.mp (hunits₂_flat ▸ List.mem_finRange (σ.varToPos v₀))
      refine ⟨u, hu, ⟨v₀, hv₀⟩, ?_⟩
      obtain ⟨us, hus, hu_in⟩ := List.mem_flatten.mp hu
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hus
      dsimp only [blockUnits2] at hu_in
      split_ifs at hu_in with hwrap
      · have hu_eq : u = blockPosList B := by simpa using hu_in
        subst hu_eq
        intro v hv
        by_cases hvv₀ : v = v₀
        · exact hvv₀ ▸ hv₀_u
        · have hcard_i := hcard₂ P₂[i.val] (List.getElem_mem i.isLt)
          have hsub : ({v₀, v} : Finset (Fin n)) ⊆ P₂[i.val].varSupport := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hc2 : ({v₀, v} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hvv₀)
          have hsupp : P₂[i.val].varSupport = {v₀, v} :=
            (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hpair := (gateToPartialMatching_mate_iff P₂ hml₂ hcard₂ v₀ v).mpr ⟨hvv₀, i, hsupp⟩
          have hv₀B : v₀ ∈ B.verts := by
            have : σ.posToVar (σ.varToPos v₀) ∈ (blockPosList B).map σ.posToVar :=
              List.mem_map_of_mem hv₀_u
            simpa [σ.right_inv, hblockPos_map B] using this
          exact List.mem_map_of_mem ((hblocks_val B hB).2.2.2 v₀ hv₀B v hpair).1
      · exact pair_unit_covers_factor P₂ hml₂ hcard₂ σ u
          (pairSplit_spec m₂ σ (blockPosList B)
            ((hblocks_val B hB).1.map σ.varToPos_injective) (hnonwrap_adj B hB hwrap) u hu_in)
          i hv₀ hv₀_u
  refine ⟨B₁.add B₂ rfl, ?_⟩
  change (B₁.add B₂ rfl).evalHom MvPolynomial.C MvPolynomial.X = prodGatePoly P₁ + prodGatePoly P₂
  rw [ROABP.evalHom_add B₁ B₂ rfl MvPolynomial.C MvPolynomial.X]
  exact congrArg₂ (· + ·) hB₁_eval hB₂_eval

/-- **KNS Observation 3 / STACS Observation 8 (`kns16_obs3_topFanIn2_atMost2Vars_width6_roabp`):**
Every multilinear `ΣΠΣ` circuit `C` over an arbitrary `[Field F]` with top fan-in at most `2` and
at most `2` variables per linear form is computed by a width-`6` `ROABP F n 6` (proving that both
parameters in Main Theorem 1 — increasing top fan-in from `2` to `3` or variables per linear form
from `2` to `3` — exhibit a sharp `6 → 2^{Ω(n)}` phase transition). -/
theorem kns16_obs3_topFanIn2_atMost2Vars_width6_roabp {F : Type} [Field F] {n : Nat}
    (C : Depth3SPSCircuit F n)
    (hml : IsMultilinearSPS C)
    (hfan : C.topFanIn ≤ 2)
    (hvars : ∀ P ∈ C.gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2) :
    ∃ B : ROABP F n 6, B.toMvPoly = C.toMvPoly := by
  cases hg : C.gates with
  | nil =>
      have h0 : C.toMvPoly = 0 := by simp [Depth3SPSCircuit.toMvPoly, hg]
      let B0 : ROABP F n 6 :=
        { order := VarOrder.id n
          init := fun _ => 0
          layers := fun _ => [1]
          final := fun _ => 0 }
      refine ⟨B0, ?_⟩
      rw [h0]
      unfold ROABP.toMvPoly ROABP.evalHom
      simp [B0, dotProduct]
  | cons P₁ rest =>
      cases rest with
      | nil =>
          let P₀ : List (AffLinearForm F n) := [AffLinearForm.ofConst 0]
          have hml₀ : IsMultilinearGate P₀ := by
            intro i j hij
            have hi : i.val = 0 := by
              have h := i.isLt; simp only [P₀, List.length_singleton] at h; omega
            have hj : j.val = 0 := by
              have h := j.isLt; simp only [P₀, List.length_singleton] at h; omega
            exact absurd (Fin.ext (hi.trans hj.symm)) hij
          have hcard₀ : ∀ ℓ ∈ P₀, ℓ.varSupport.card ≤ 2 := by
            intro ℓ hℓ
            have : ℓ = AffLinearForm.ofConst 0 := by simpa [P₀] using hℓ
            subst this
            have hemp : (AffLinearForm.ofConst (F := F) (n := n) 0).varSupport = ∅ := by
              ext v; simp [AffLinearForm.ofConst]
            simp [hemp]
          obtain ⟨B, hB⟩ := pair_gates_width6_roabp P₁ P₀
            (hml P₁ (by simp [hg])) (hvars P₁ (by simp [hg])) hml₀ hcard₀
          refine ⟨B, ?_⟩
          have hP0 : prodGatePoly P₀ = 0 := by simp [P₀, prodGatePoly]
          rw [hB, hP0, add_zero]
          simp [Depth3SPSCircuit.toMvPoly, hg]
      | cons P₂ tail =>
          cases tail with
          | nil =>
              obtain ⟨B, hB⟩ := pair_gates_width6_roabp P₁ P₂
                (hml P₁ (by simp [hg])) (hvars P₁ (by simp [hg]))
                (hml P₂ (by simp [hg])) (hvars P₂ (by simp [hg]))
              refine ⟨B, ?_⟩
              rw [hB]
              simp [Depth3SPSCircuit.toMvPoly, hg]
          | cons P₃ more =>
              unfold Depth3SPSCircuit.topFanIn at hfan
              rw [hg] at hfan
              simp at hfan

end Observation3Width6ROABP

/-! ## Section 5: Regular Bipartite Perfect-Matching Decomposition (`Lemma 10 / 21`) -/

section BipartiteMatchingDecomposition

/-- **KNS Lemma 10 / STACS Lemma 21 (`bipartite_regular_matching_decomp`):**
Every `d`-regular bipartite graph on `Fin n ⊔ Fin n` (represented by an adjacency predicate
`adj : Fin n → Fin n → Bool` where every left vertex and every right vertex has exact degree `d`)
decomposes into `d` pairwise edge-disjoint perfect matchings `π : Fin d → Equiv.Perm (Fin n)`
covering every edge of `adj`. Proved directly via Hall's Marriage Theorem. -/
theorem bipartite_regular_matching_decomp {n : Nat} :
    ∀ (d : Nat) (adj : Fin n → Fin n → Bool),
      (∀ u : Fin n, (Finset.univ.filter fun v : Fin n => adj u v = true).card = d) →
      (∀ v : Fin n, (Finset.univ.filter fun u : Fin n => adj u v = true).card = d) →
      ∃ π : Fin d → Equiv.Perm (Fin n),
        (∀ c : Fin d, ∀ u : Fin n, adj u (π c u) = true) ∧
        (∀ c₁ c₂ : Fin d, c₁ ≠ c₂ → ∀ u : Fin n, π c₁ u ≠ π c₂ u) ∧
        (∀ u v : Fin n, adj u v = true ↔ ∃ c : Fin d, π c u = v) := by
  classical
  intro d
  induction d with
  | zero =>
      intro adj hL _
      refine ⟨Fin.elim0, fun c => c.elim0, fun c => c.elim0, fun u v => ?_⟩
      constructor
      · intro huv
        have hpos : 0 < (Finset.univ.filter fun w : Fin n => adj u w = true).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩⟩
        rw [hL u] at hpos; omega
      · rintro ⟨c, _⟩; exact c.elim0
  | succ d ih =>
      intro adj hL hR
      let N (u : Fin n) : Finset (Fin n) := Finset.univ.filter fun v => adj u v = true
      have hhall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion N).card := by
        intro s
        let E : Finset (Fin n × Fin n) :=
          (s ×ˢ (s.biUnion N)).filter fun p => adj p.1 p.2 = true
        have hE_left : E.card = s.card * (d + 1) := by
          have hbi : E = s.biUnion fun u => (N u).image fun v => (u, v) := by
            ext ⟨u, v⟩
            simp only [E, N, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
              Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨⟨hu, _⟩, huv⟩ => ⟨u, hu, v, huv, rfl⟩, fun ⟨u', hu', v', hv', heq⟩ => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨⟨hu', ⟨u', hu', hv'⟩⟩, hv'⟩⟩
          rw [hbi, Finset.card_biUnion]
          · simp_rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2, N, hL,
              Finset.sum_const, smul_eq_mul]
          · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
            intro p hp1 hp2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
            obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
            exact hne (Prod.mk.inj heq).1.symm
        have hE_right : E.card ≤ (s.biUnion N).card * (d + 1) := by
          have hsub : E ⊆ (s.biUnion N).biUnion fun v =>
              (Finset.univ.filter fun u : Fin n => adj u v = true).image fun u => (u, v) := by
            intro ⟨u, v⟩ hp; simp only [E, Finset.mem_filter, Finset.mem_product] at hp
            exact Finset.mem_biUnion.mpr ⟨v, hp.1.2,
              Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp.2⟩, rfl⟩⟩
          calc E.card
              ≤ ((s.biUnion N).biUnion fun v =>
                  (Finset.univ.filter fun u : Fin n => adj u v = true).image fun u => (u, v)).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ v ∈ s.biUnion N,
                  ((Finset.univ.filter fun u : Fin n => adj u v = true).image fun u => (u, v)).card :=
                Finset.card_biUnion_le
            _ = (s.biUnion N).card * (d + 1) := by
                simp_rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, hR,
                  Finset.sum_const, smul_eq_mul]
        have hmul : s.card * (d + 1) ≤ (s.biUnion N).card * (d + 1) := hE_left ▸ hE_right
        exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos d)
      obtain ⟨f, hf_inj, hf_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hhall
      let π₀ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hπ₀_adj : ∀ u : Fin n, adj u (π₀ u) = true := fun u =>
        (Finset.mem_filter.mp (hf_mem u)).2
      let adj' : Fin n → Fin n → Bool := fun u v => adj u v && decide (π₀ u ≠ v)
      have hL' : ∀ u : Fin n, (Finset.univ.filter fun v : Fin n => adj' u v = true).card = d := by
        intro u
        have hfilt : (Finset.univ.filter fun v : Fin n => adj' u v = true) =
            (Finset.univ.filter fun v : Fin n => adj u v = true).erase (π₀ u) := by
          ext v
          simp only [adj', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩⟩
        have hmem_u : π₀ u ∈ Finset.univ.filter fun v : Fin n => adj u v = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ₀_adj u⟩
        rw [hfilt, Finset.card_erase_of_mem hmem_u, hL u]
        omega
      have hR' : ∀ v : Fin n, (Finset.univ.filter fun u : Fin n => adj' u v = true).card = d := by
        intro v
        have hfilt : (Finset.univ.filter fun u : Fin n => adj' u v = true) =
            (Finset.univ.filter fun u : Fin n => adj u v = true).erase (π₀.symm v) := by
          ext u
          simp only [adj', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨fun h => h2 (by rw [h, Equiv.apply_symm_apply]), h1⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2, fun h => h1 (by rw [← h, Equiv.symm_apply_apply])⟩
        have hmem_symm : π₀.symm v ∈ Finset.univ.filter fun u : Fin n => adj u v = true := by
          simpa [Equiv.apply_symm_apply] using hπ₀_adj (π₀.symm v)
        rw [hfilt, Finset.card_erase_of_mem hmem_symm, hR v]
        omega
      obtain ⟨π_rest, hrest_adj, hrest_disj, hrest_iff⟩ := ih adj' hL' hR'
      let π : Fin (d + 1) → Equiv.Perm (Fin n) := Fin.cases π₀ π_rest
      refine ⟨π, ?_, ?_, ?_⟩
      · intro c u
        refine Fin.cases ?_ ?_ c
        · exact hπ₀_adj u
        · intro c'
          have h := hrest_adj c' u
          simp only [adj', Bool.and_eq_true] at h
          exact h.1
      · intro c₁ c₂ hne u
        revert hne
        refine Fin.cases (motive := fun c₁ => c₁ ≠ c₂ → π c₁ u ≠ π c₂ u) ?_ (fun c₁' => ?_) c₁
        · refine Fin.cases (motive := fun c₂ => 0 ≠ c₂ → π 0 u ≠ π c₂ u)
            (fun h => absurd rfl h) (fun c₂' _ => ?_) c₂
          have h := hrest_adj c₂' u
          simp only [adj', Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.2
        · refine Fin.cases (motive := fun c₂ => c₁'.succ ≠ c₂ → π c₁'.succ u ≠ π c₂ u)
            (fun _ => ?_) (fun c₂' h => ?_) c₂
          · have h := hrest_adj c₁' u
            simp only [adj', Bool.and_eq_true, decide_eq_true_eq] at h
            exact Ne.symm h.2
          · exact hrest_disj c₁' c₂' (fun heq => h (congrArg Fin.succ heq)) u
      · intro u v
        constructor
        · intro huv
          by_cases h0 : π₀ u = v
          · exact ⟨0, h0⟩
          · have huv' : adj' u v = true := by simp [adj', huv, h0]
            obtain ⟨c', hc'⟩ := (hrest_iff u v).mp huv'
            exact ⟨c'.succ, hc'⟩
        · rintro ⟨c, rfl⟩
          refine Fin.cases (hπ₀_adj u) (fun c' => ?_) c
          have h := hrest_adj c' u
          simp only [adj', Bool.and_eq_true] at h
          exact h.1

end BipartiteMatchingDecomposition

end PNP.KNS16ExpanderEvalDimROABPCore

