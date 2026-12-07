/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous Depth-3 Circuits, Linear Ideals, and Ideal Matchings (`SS11IdealMatchingCore`)

This module establishes the algebraic foundations for Nitin Saxena and C. Seshadhri,
*"An Almost Optimal Rank Bound for Depth-3 Identities"*, *SIAM Journal on Computing*,
Vol. 40, Issue 1, pp. 200–224 (2011), `doi:10.1137/090770679` (preliminary version in
*CCC '09*, pp. 137–148, `doi:10.1109/ccc.2009.20`), over an arbitrary field `𝔽`.

## Main Contents

1. **Homogeneous linear forms and `ΣΠΣ(k, d)` circuits (Section 1):**
   - `linForm v` encodes a homogeneous linear form `∑ i, v i · X i` in `MvPolynomial (Fin n) 𝔽`.
   - `ProdGate 𝔽 n d` represents a multiplication gate `c · ∏_j linForm v_j` of degree at most `d`
     with nonzero linear factors, and `SPSCircuit 𝔽 n k d := Fin k → ProdGate 𝔽 n d` represents a
     homogeneous depth-3 circuit of top fan-in `k` and degree bound `d`.
   - `IsZero`, `IsSimple`, `IsMinimal`, `circuitSpan`, and `circuitRank` capture exact identity,
     simplicity, minimality, and vector-space rank.
2. **Linear-map polynomial homomorphisms and exact linear-ideal quotients (Section 2):**
   - `linAlgHom L` lifts any linear map `L : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)` to an `𝔽`-algebra
     homomorphism `MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] MvPolynomial (Fin m) 𝔽` sending
     `linForm v ↦ linForm (L v)`, preserving composition, identities, and injectivity.
   - For any subspace `W : Submodule 𝔽 (Fin n → 𝔽)`, `evalModSpan W` projects onto
     `MvPolynomial (Fin (n - Module.finrank 𝔽 W)) 𝔽` with kernel identically equal to the linear
     ideal `linearIdeal W = Ideal.span (linForm '' W)` (`mem_linearIdeal_iff_evalModSpan_eq_zero`),
     proving `linearIdeal W` is prime (`isPrime_linearIdeal`) and every nonzero `linForm v` is
     prime (`prime_linForm`).
   - Disjointness `W ⊓ B = ⊥` implies `evalModSpan W` is injective on the polynomial subalgebra
     `subalgebraOfSubspace B` (`evalModSpan_injective_on_subalgebra`), yielding subalgebra factor
     closure (`factors_mem_of_evalGate_mem_subalgebra`) and equal-degree homogeneity for minimal
     zero circuits (`minimal_zero_all_same_degree`).
3. **Saxena–Seshadhri ideal matchings (Section 3):**
   - `MatchMod W u v` holds when `∃ c ≠ 0, u - c • v ∈ W` (equivalently, `linForm u` and
     `linForm v` are associates modulo `linearIdeal W`).
   - `multMod W L v` counts the factors of `L` matched to `v` modulo `W`, and `IdealMatching W L₁ L₂`
     expresses a bijective factor pairing modulo `W`.
   - `multMod_eq_of_evalModSpan_eq` and `ss11_two_gate_matching_mod_ideal` prove that whenever a
     zero `ΣΠΣ(k, d)` identity collapses modulo `linearIdeal W` to two surviving gates `T_a, T_b`,
     those two gates have a complete bijective ideal matching modulo `W`.
-/

set_option autoImplicit false

namespace PNP.SS11

open scoped BigOperators
open MvPolynomial

variable {𝔽 : Type*} [Field 𝔽]

/-! ## Section 1: Homogeneous Linear Forms and `ΣΠΣ(k, d)` Circuits -/

section LinearForms

/-- The homogeneous linear form `∑ i, v i · X i` in `MvPolynomial (Fin n) 𝔽` associated with a
coefficient vector `v : Fin n → 𝔽`. -/
noncomputable def linForm {n : Nat} (v : Fin n → 𝔽) : MvPolynomial (Fin n) 𝔽 :=
  ∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i

/-- The zero vector defines the zero linear form. -/
@[simp] theorem linForm_zero {n : Nat} : linForm (0 : Fin n → 𝔽) = 0 := by
  simp [linForm]

/-- `linForm` preserves vector addition. -/
theorem linForm_add {n : Nat} (u v : Fin n → 𝔽) :
    linForm (u + v) = linForm u + linForm v := by
  simp only [linForm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `linForm` preserves scalar multiplication. -/
theorem linForm_smul {n : Nat} (c : 𝔽) (v : Fin n → 𝔽) :
    linForm (c • v) = MvPolynomial.C c * linForm v := by
  simp only [linForm, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

/-- `linForm` preserves negation. -/
theorem linForm_neg {n : Nat} (v : Fin n → 𝔽) :
    linForm (-v) = -linForm v := by
  simp only [linForm, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

/-- `linForm` preserves vector subtraction. -/
theorem linForm_sub {n : Nat} (u v : Fin n → 𝔽) :
    linForm (u - v) = linForm u - linForm v := by
  rw [sub_eq_add_neg, linForm_add, linForm_neg, ← sub_eq_add_neg]

/-- `linForm` distributes over finite sums of vectors. -/
theorem linForm_sum {n : Nat} {ι : Type*} (s : Finset ι) (f : ι → Fin n → 𝔽) :
    linForm (∑ i ∈ s, f i) = ∑ i ∈ s, linForm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, linForm_add, ih, Finset.sum_insert ha]

/-- The standard basis vector `Pi.single i 1` maps to the indeterminate `X i`. -/
@[simp] theorem linForm_single {n : Nat} (i : Fin n) :
    linForm (Pi.single i (1 : 𝔽)) = MvPolynomial.X i := by
  classical
  simp only [linForm]
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Extracting the degree-1 coefficient of `X i` from `linForm v` recovers `v i`. -/
@[simp] theorem coeff_single_linForm {n : Nat} (v : Fin n → 𝔽) (i : Fin n) :
    (linForm v).coeff (Finsupp.single i 1) = v i := by
  classical
  simp only [linForm, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, mul_one]
  · intro j _ hji
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have hne : Finsupp.single j (1 : Nat) ≠ Finsupp.single i 1 := by
      intro h
      have := congrArg (fun f => f j) h
      simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji] at this
    simp [hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `linForm` is injective on coefficient vectors `Fin n → 𝔽`. -/
theorem linForm_injective {n : Nat} : Function.Injective (linForm (𝔽 := 𝔽) (n := n)) := by
  intro u v h
  funext i
  have := congrArg (fun p : MvPolynomial (Fin n) 𝔽 => p.coeff (Finsupp.single i 1)) h
  simpa using this

/-- A linear form vanishes iff its coefficient vector is zero. -/
@[simp] theorem linForm_eq_zero_iff {n : Nat} (v : Fin n → 𝔽) :
    linForm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    exact linForm_injective (h.trans linForm_zero.symm)
  · intro h
    rw [h, linForm_zero]

/-- Nonzero coefficient vectors produce nonzero linear forms. -/
theorem linForm_ne_zero {n : Nat} {v : Fin n → 𝔽} (hv : v ≠ 0) : linForm v ≠ 0 :=
  mt (linForm_eq_zero_iff v).mp hv

/-- Evaluating `linForm v` at `x : Fin n → 𝔽` computes the dot product `∑ i, v i * x i`. -/
theorem eval_linForm {n : Nat} (v x : Fin n → 𝔽) :
    MvPolynomial.eval x (linForm v) = ∑ i : Fin n, v i * x i := by
  simp [linForm]

/-- Every linear form is homogeneous of degree `1`. -/
theorem isHomogeneous_linForm {n : Nat} (v : Fin n → 𝔽) :
    (linForm v).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  have hC : (MvPolynomial.C (v i) : MvPolynomial (Fin n) 𝔽).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin n) (v i)
  have hX : (MvPolynomial.X i : MvPolynomial (Fin n) 𝔽).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X 𝔽 i
  simpa using hC.mul hX

/-- A product of `L.length` linear forms is homogeneous of degree `L.length`. -/
theorem isHomogeneous_prod_linForm {n : Nat} (L : List (Fin n → 𝔽)) :
    (L.map linForm).prod.IsHomogeneous L.length := by
  induction L with
  | nil =>
    simpa using MvPolynomial.isHomogeneous_one (Fin n) 𝔽
  | cons v rest ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have h := (isHomogeneous_linForm v).mul ih
    rwa [add_comm] at h

/-- A product of nonzero linear forms with a nonzero scalar coefficient is nonzero. -/
theorem prod_linForm_ne_zero {n : Nat} (L : List (Fin n → 𝔽))
    (hL : ∀ v ∈ L, v ≠ 0) : (L.map linForm).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (linForm_ne_zero (hL v (List.mem_cons_self ..)))
      (ih (fun w hw => hL w (List.mem_cons_of_mem v hw)))

end LinearForms

section Circuits

/-- A homogeneous multiplication gate of degree at most `d` over `𝔽` in `n` variables, given by a
scalar coefficient `coeff` and a list `factors` of at most `d` nonzero linear forms. -/
structure ProdGate (𝔽 : Type*) [Field 𝔽] (n d : Nat) where
  -- Leading scalar coefficient of the multiplication gate.
  coeff : 𝔽
  -- List of nonzero linear forms multiplied together in the gate.
  factors : List (Fin n → 𝔽)
  -- Degree bound: the gate multiplies at most `d` linear forms.
  factors_len_le : factors.length ≤ d
  -- Every linear factor of the gate is nonzero.
  factors_ne_zero : ∀ v ∈ factors, v ≠ 0

/-- Polynomial computed by a multiplication gate `T`. -/
noncomputable def evalGate {n d : Nat} (T : ProdGate 𝔽 n d) : MvPolynomial (Fin n) 𝔽 :=
  MvPolynomial.C T.coeff * (T.factors.map linForm).prod

/-- A multiplication gate is homogeneous of degree `T.factors.length`. -/
theorem isHomogeneous_evalGate {n d : Nat} (T : ProdGate 𝔽 n d) :
    (evalGate T).IsHomogeneous T.factors.length := by
  have hC : (MvPolynomial.C T.coeff : MvPolynomial (Fin n) 𝔽).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin n) T.coeff
  simpa [evalGate] using hC.mul (isHomogeneous_prod_linForm T.factors)

/-- A multiplication gate computes the zero polynomial iff its scalar coefficient is zero. -/
theorem evalGate_eq_zero_iff {n d : Nat} (T : ProdGate 𝔽 n d) :
    evalGate T = 0 ↔ T.coeff = 0 := by
  simp only [evalGate, mul_eq_zero, MvPolynomial.C_eq_zero]
  exact or_iff_left (prod_linForm_ne_zero T.factors T.factors_ne_zero)

/-- A homogeneous `ΣΠΣ(k, d)` depth-3 arithmetic circuit over `𝔽` in `n` variables. -/
abbrev SPSCircuit (𝔽 : Type*) [Field 𝔽] (n k d : Nat) := Fin k → ProdGate 𝔽 n d

/-- Polynomial computed by a `ΣΠΣ(k, d)` circuit `C`. -/
noncomputable def evalPoly {n k d : Nat} (C : SPSCircuit 𝔽 n k d) : MvPolynomial (Fin n) 𝔽 :=
  ∑ i : Fin k, evalGate (C i)

/-- A `ΣΠΣ(k, d)` circuit is a zero identity if it computes the zero polynomial. -/
def IsZero {n k d : Nat} (C : SPSCircuit 𝔽 n k d) : Prop :=
  evalPoly C = 0

/-- A `ΣΠΣ(k, d)` circuit is simple if no nonzero linear form divides every multiplication gate. -/
def IsSimple {n k d : Nat} (C : SPSCircuit 𝔽 n k d) : Prop :=
  ∀ v : Fin n → 𝔽, v ≠ 0 → ¬ ∀ i : Fin k, linForm v ∣ evalGate (C i)

/-- A `ΣΠΣ(k, d)` circuit is minimal if no nonempty proper subset of its gates sums to zero. -/
def IsMinimal {n k d : Nat} (C : SPSCircuit 𝔽 n k d) : Prop :=
  ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, evalGate (C i) ≠ 0

/-- The set of all linear-form coefficient vectors appearing in any gate of `C`. -/
def circuitForms {n k d : Nat} (C : SPSCircuit 𝔽 n k d) : Set (Fin n → 𝔽) :=
  {v | ∃ i : Fin k, v ∈ (C i).factors}

/-- The `𝔽`-subspace spanned by all linear forms appearing in `C`. -/
noncomputable def circuitSpan {n k d : Nat} (C : SPSCircuit 𝔽 n k d) :
    Submodule 𝔽 (Fin n → 𝔽) :=
  Submodule.span 𝔽 (circuitForms C)

/-- The rank of a `ΣΠΣ(k, d)` circuit `C`, defined as the `𝔽`-dimension of the span of all linear
forms appearing in `C`. -/
noncomputable def circuitRank {n k d : Nat} (C : SPSCircuit 𝔽 n k d) : Nat :=
  Module.finrank 𝔽 (circuitSpan C)

/-- If a subspace `B` contains every linear factor of every gate of `C`, then `circuitRank C` is
at most `Module.finrank 𝔽 B`. -/
theorem circuitRank_le_of_factors_subset {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (B : Submodule 𝔽 (Fin n → 𝔽))
    (hB : ∀ (i : Fin k) (v : Fin n → 𝔽), v ∈ (C i).factors → v ∈ B) :
    circuitRank C ≤ Module.finrank 𝔽 B := by
  have hle : circuitSpan C ≤ B := by
    rw [circuitSpan, Submodule.span_le]
    rintro v ⟨i, hi⟩
    exact hB i v hi
  exact Submodule.finrank_mono hle

/-- Every gate in a minimal circuit with `k ≥ 2` is nonzero (equivalently has nonzero coefficient). -/
theorem minimal_gate_coeff_ne_zero {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (hk : 2 ≤ k) (hmin : IsMinimal C) (i : Fin k) : (C i).coeff ≠ 0 := by
  have hne : ({i} : Finset (Fin k)) ≠ Finset.univ := by
    intro h
    have hcard : ({i} : Finset (Fin k)).card = (Finset.univ : Finset (Fin k)).card :=
      congrArg Finset.card h
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hsum := hmin {i} (Finset.singleton_nonempty i) hne
  rw [Finset.sum_singleton] at hsum
  exact mt (evalGate_eq_zero_iff (C i)).mpr hsum

/-- Every gate in a minimal zero circuit has the exact same degree (number of linear factors). -/
theorem minimal_zero_all_same_degree {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (hzero : IsZero C) (hmin : IsMinimal C) (i j : Fin k) :
    (C i).factors.length = (C j).factors.length := by
  classical
  let deg₀ := (C i).factors.length
  let S : Finset (Fin k) := Finset.univ.filter (fun l => (C l).factors.length = deg₀)
  have hiS : i ∈ S := by simp [S, deg₀]
  have hS_ne : S.Nonempty := ⟨i, hiS⟩
  have hsum_zero : ∑ l ∈ S, evalGate (C l) = 0 := by
    have hcomp : MvPolynomial.homogeneousComponent deg₀ (evalPoly C) = 0 := by
      rw [hzero, map_zero]
    rw [evalPoly, map_sum] at hcomp
    have hterm : ∀ l : Fin k,
        MvPolynomial.homogeneousComponent deg₀ (evalGate (C l)) =
          if (C l).factors.length = deg₀ then evalGate (C l) else 0 := by
      intro l
      rw [MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_evalGate (C l))]
      by_cases hl : (C l).factors.length = deg₀
      · simp [hl]
      · simp [hl, Ne.symm hl]
    simp_rw [hterm] at hcomp
    rwa [← Finset.sum_filter] at hcomp
  have hSuniv : S = Finset.univ := by
    by_contra hne
    exact hmin S hS_ne hne hsum_zero
  have hjS : j ∈ S := by
    rw [hSuniv]
    exact Finset.mem_univ j
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, deg₀] at hjS
  exact hjS.symm

end Circuits

/-! ## Section 2: Linear-Map Algebra Homomorphisms and Exact Linear-Ideal Quotients -/

section LinearIdealQuotient

/-- The `𝔽`-algebra homomorphism `MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] MvPolynomial (Fin m) 𝔽` induced by
a linear map `L : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)` on linear forms. -/
noncomputable def linAlgHom {n m : Nat} (L : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)) :
    MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] MvPolynomial (Fin m) 𝔽 :=
  MvPolynomial.aeval (fun i => linForm (L (Pi.single i 1)))

/-- `linAlgHom L` maps `X i` to `linForm (L (Pi.single i 1))`. -/
@[simp] theorem linAlgHom_X {n m : Nat} (L : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)) (i : Fin n) :
    linAlgHom L (MvPolynomial.X i) = linForm (L (Pi.single i 1)) := by
  simp [linAlgHom]

/-- `linAlgHom L` maps every linear form `linForm v` directly to `linForm (L v)`. -/
@[simp] theorem linAlgHom_linForm {n m : Nat} (L : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽))
    (v : Fin n → 𝔽) : linAlgHom L (linForm v) = linForm (L v) := by
  classical
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : 𝔽) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    linAlgHom L (linForm v)
        = ∑ i : Fin n, MvPolynomial.C (v i) * linForm (L (Pi.single i 1)) := by
          simp [linForm, linAlgHom]
    _ = ∑ i : Fin n, linForm (v i • L (Pi.single i 1)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [linForm_smul]
    _ = linForm (∑ i : Fin n, v i • L (Pi.single i 1)) := (linForm_sum _ _).symm
    _ = linForm (L (∑ i : Fin n, v i • Pi.single i 1)) := by
          simp only [map_sum, map_smul]
    _ = linForm (L v) := by rw [← hv]

/-- `linAlgHom` preserves the identity linear map. -/
theorem linAlgHom_id {n : Nat} :
    linAlgHom (LinearMap.id : (Fin n → 𝔽) →ₗ[𝔽] (Fin n → 𝔽)) = AlgHom.id 𝔽 _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp

/-- `linAlgHom` preserves composition of linear maps. -/
theorem linAlgHom_comp {n m p : Nat} (L₂ : (Fin m → 𝔽) →ₗ[𝔽] (Fin p → 𝔽))
    (L₁ : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)) :
    linAlgHom (L₂.comp L₁) = (linAlgHom L₂).comp (linAlgHom L₁) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp

/-- Any injective linear map induces an injective `𝔽`-algebra homomorphism on polynomials. -/
theorem linAlgHom_injective {n m : Nat} {L : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)}
    (hL : Function.Injective L) : Function.Injective (linAlgHom L) := by
  obtain ⟨R, hRL⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  have hcomp : (linAlgHom R).comp (linAlgHom L) = AlgHom.id 𝔽 _ := by
    rw [← linAlgHom_comp, hRL, linAlgHom_id]
  intro p q hpq
  have h1 := congrArg (linAlgHom R) hpq
  have h2 : (linAlgHom R) (linAlgHom L p) = p := AlgHom.congr_fun hcomp p
  have h3 : (linAlgHom R) (linAlgHom L q) = q := AlgHom.congr_fun hcomp q
  rwa [h2, h3] at h1

/-- Any linear equivalence induces an `𝔽`-algebra equivalence on multivariate polynomials. -/
noncomputable def linAlgEquiv {n m : Nat} (e : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin m → 𝔽)) :
    MvPolynomial (Fin n) 𝔽 ≃ₐ[𝔽] MvPolynomial (Fin m) 𝔽 :=
  AlgEquiv.ofAlgHom (linAlgHom e.toLinearMap) (linAlgHom e.symm.toLinearMap)
    (by rw [← linAlgHom_comp]; convert linAlgHom_id; ext v; simp)
    (by rw [← linAlgHom_comp]; convert linAlgHom_id; ext v; simp)

/-- The ideal in `MvPolynomial (Fin n) 𝔽` generated by all linear forms in a subspace `W`. -/
noncomputable def linearIdeal {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) :
    Ideal (MvPolynomial (Fin n) 𝔽) :=
  Ideal.span (linForm '' (W : Set (Fin n → 𝔽)))

/-- The polynomial subalgebra generated by all linear forms in a subspace `B`. -/
noncomputable def subalgebraOfSubspace {n : Nat} (B : Submodule 𝔽 (Fin n → 𝔽)) :
    Subalgebra 𝔽 (MvPolynomial (Fin n) 𝔽) :=
  Algebra.adjoin 𝔽 (linForm '' (B : Set (Fin n → 𝔽)))

/-- Dimension identity for the quotient of `Fin n → 𝔽` by a subspace `W`. -/
theorem finrank_quotient_eq_sub {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) :
    Module.finrank 𝔽 ((Fin n → 𝔽) ⧸ W) = n - Module.finrank 𝔽 W := by
  have h := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at h
  omega

/-- A canonical surjective linear map `(Fin n → 𝔽) →ₗ[𝔽] (Fin (n - finrank W) → 𝔽)` whose kernel
is identically `W`. -/
noncomputable def quotMap {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) :
    (Fin n → 𝔽) →ₗ[𝔽] (Fin (n - Module.finrank 𝔽 W) → 𝔽) :=
  let b := (Module.finBasis 𝔽 ((Fin n → 𝔽) ⧸ W)).reindex
    (finCongr (finrank_quotient_eq_sub W))
  b.equivFun.toLinearMap.comp W.mkQ

/-- The kernel of `quotMap W` is identically `W`. -/
theorem ker_quotMap {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) :
    LinearMap.ker (quotMap W) = W := by
  unfold quotMap
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _), Submodule.ker_mkQ]

/-- `quotMap W v = 0` iff `v ∈ W`. -/
@[simp] theorem quotMap_eq_zero_iff {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (v : Fin n → 𝔽) :
    quotMap W v = 0 ↔ v ∈ W := by
  rw [← LinearMap.mem_ker, ker_quotMap]

/-- `quotMap W` is surjective. -/
theorem quotMap_surjective {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) :
    Function.Surjective (quotMap W) := by
  unfold quotMap
  exact ((Module.finBasis 𝔽 ((Fin n → 𝔽) ⧸ W)).reindex
    (finCongr (finrank_quotient_eq_sub W))).equivFun.surjective.comp (Submodule.mkQ_surjective W)

/-- Exact linear-ideal quotient reduction `MvPolynomial (Fin n) 𝔽 →ₐ[𝔽]
MvPolynomial (Fin (n - finrank W)) 𝔽` annihilating `W`. -/
noncomputable def evalModSpan {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) :
    MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] MvPolynomial (Fin (n - Module.finrank 𝔽 W)) 𝔽 :=
  linAlgHom (quotMap W)

/-- `evalModSpan W` maps `linForm v` to `linForm (quotMap W v)`. -/
@[simp] theorem evalModSpan_linForm {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (v : Fin n → 𝔽) :
    evalModSpan W (linForm v) = linForm (quotMap W v) :=
  linAlgHom_linForm (quotMap W) v

/-- `evalModSpan W` fixes constant polynomials `MvPolynomial.C c`. -/
@[simp] theorem evalModSpan_C {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (c : 𝔽) :
    evalModSpan W (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [evalModSpan, linAlgHom]

/-- `evalModSpan W` maps a product of linear forms to the product of projected linear forms. -/
theorem evalModSpan_prod_linForm {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (L : List (Fin n → 𝔽)) :
    evalModSpan W (L.map linForm).prod = ((L.map (quotMap W)).map linForm).prod := by
  induction L with
  | nil => simp
  | cons v rest ih => simp [ih]

/-- `evalModSpan W (linForm v) = 0` iff `v ∈ W`. -/
@[simp] theorem evalModSpan_linForm_eq_zero_iff {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (v : Fin n → 𝔽) : evalModSpan W (linForm v) = 0 ↔ v ∈ W := by
  rw [evalModSpan_linForm, linForm_eq_zero_iff, quotMap_eq_zero_iff]

/-- Every element of `linearIdeal W` lies in the kernel of `evalModSpan W`. -/
theorem evalModSpan_eq_zero_of_mem_linearIdeal {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    {p : MvPolynomial (Fin n) 𝔽} (hp : p ∈ linearIdeal W) : evalModSpan W p = 0 := by
  have hle : linearIdeal W ≤ RingHom.ker (evalModSpan W).toRingHom := by
    rw [linearIdeal, Ideal.span_le]
    rintro _ ⟨v, hv, rfl⟩
    change evalModSpan W (linForm v) = 0
    exact (evalModSpan_linForm_eq_zero_iff W v).mpr hv
  exact hle hp

/-- Coordinate projection killing the left variables `Sum.inl` of `MvPolynomial (Fin r ⊕ Fin m) 𝔽`
has kernel contained in the ideal generated by `{X (Sum.inl i)}`. -/
private theorem mem_span_inl_of_kill_inl_eq_zero {r m : Nat}
    {p : MvPolynomial (Fin r ⊕ Fin m) 𝔽}
    (hp : MvPolynomial.aeval (Sum.elim (fun _ : Fin r => (0 : MvPolynomial (Fin m) 𝔽))
      MvPolynomial.X) p = 0) :
    p ∈ Ideal.span (Set.range (fun i : Fin r => (MvPolynomial.X (Sum.inl i) :
      MvPolynomial (Fin r ⊕ Fin m) 𝔽))) := by
  classical
  let φ : MvPolynomial (Fin r ⊕ Fin m) 𝔽 →ₐ[𝔽] MvPolynomial (Fin m) 𝔽 :=
    MvPolynomial.aeval (Sum.elim (fun _ : Fin r => (0 : MvPolynomial (Fin m) 𝔽)) MvPolynomial.X)
  let I : Ideal (MvPolynomial (Fin r ⊕ Fin m) 𝔽) :=
    Ideal.span (Set.range (fun i : Fin r => (MvPolynomial.X (Sum.inl i) :
      MvPolynomial (Fin r ⊕ Fin m) 𝔽)))
  have hmono_zero : ∀ d : (Fin r ⊕ Fin m) →₀ Nat,
      (∃ i : Fin r, d (Sum.inl i) ≠ 0) →
      MvPolynomial.monomial d (p.coeff d) ∈ I ∧ φ (MvPolynomial.monomial d (p.coeff d)) = 0 := by
    intro d ⟨i, hi⟩
    have hmul : MvPolynomial.monomial d (p.coeff d) =
        MvPolynomial.X (Sum.inl i) *
          MvPolynomial.monomial (d - Finsupp.single (Sum.inl i) 1) (p.coeff d) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      have hd_eq : d = Finsupp.single (Sum.inl i) 1 + (d - Finsupp.single (Sum.inl i) 1) := by
        ext s
        rw [Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hs : s = Sum.inl i
        · subst hs
          rw [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hs]
          omega
      rw [← hd_eq]
    constructor
    · rw [hmul]
      exact Ideal.mul_mem_right _ I (Ideal.subset_span ⟨i, rfl⟩)
    · rw [hmul, map_mul]
      simp [φ]
  have hmono_inr : ∀ d : (Fin r ⊕ Fin m) →₀ Nat,
      (∀ i : Fin r, d (Sum.inl i) = 0) →
      φ (MvPolynomial.monomial d (p.coeff d)) =
        MvPolynomial.monomial (d.comapDomain Sum.inr (Sum.inr_injective.injOn)) (p.coeff d) := by
    intro d hd
    have hprod : MvPolynomial.monomial d (p.coeff d) =
        MvPolynomial.C (p.coeff d) *
          ∏ j ∈ d.support, MvPolynomial.X j ^ d j := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
    rw [hprod, map_mul, map_prod]
    have hφC : φ (MvPolynomial.C (p.coeff d)) = MvPolynomial.C (p.coeff d) := by
      simp [φ]
    rw [hφC]
    have hsupp : ∀ s ∈ d.support, ∃ j : Fin m, s = Sum.inr j := by
      intro s hs
      cases s with
      | inl i =>
        exfalso
        exact (Finsupp.mem_support_iff.mp hs) (hd i)
      | inr j => exact ⟨j, rfl⟩
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    refine Finset.prod_bij (fun s hs => (hsupp s hs).choose) ?_ ?_ ?_ ?_
    · intro s hs
      have hspec := (hsupp s hs).choose_spec
      rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
      rw [← hspec]
      exact Finsupp.mem_support_iff.mp hs
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [(hsupp s₁ hs₁).choose_spec, (hsupp s₂ hs₂).choose_spec, heq]
    · intro j hj
      refine ⟨Sum.inr j, ?_, ?_⟩
      · rw [Finsupp.mem_support_iff] at hj ⊢
        simpa [Finsupp.comapDomain_apply] using hj
      · exact Sum.inr_injective ((hsupp (Sum.inr j) (by
          rw [Finsupp.mem_support_iff] at hj ⊢
          simpa [Finsupp.comapDomain_apply] using hj)).choose_spec).symm
    · intro s hs
      have hspec := (hsupp s hs).choose_spec
      rw [map_pow]
      conv_lhs => rw [hspec]
      simp only [φ, MvPolynomial.aeval_X, Sum.elim_inr, Finsupp.comapDomain_apply]
  rw [p.as_sum]
  refine Ideal.sum_mem I fun d hd => ?_
  by_cases h : ∃ i : Fin r, d (Sum.inl i) ≠ 0
  · exact (hmono_zero d h).1
  · push Not at h
    exfalso
    have hcoeff0 : (φ p).coeff (d.comapDomain Sum.inr Sum.inr_injective.injOn) = 0 := by
      rw [hp]
      simp
    rw [p.as_sum, map_sum, MvPolynomial.coeff_sum] at hcoeff0
    have heq_d : ∑ e ∈ p.support,
        (φ (MvPolynomial.monomial e (p.coeff e))).coeff
          (d.comapDomain Sum.inr Sum.inr_injective.injOn) = p.coeff d := by
      rw [Finset.sum_eq_single d]
      · rw [hmono_inr d h, MvPolynomial.coeff_monomial]
        simp
      · intro e _ hed
        by_cases he : ∃ i : Fin r, e (Sum.inl i) ≠ 0
        · rw [(hmono_zero e he).2]
          simp
        · push Not at he
          rw [hmono_inr e he, MvPolynomial.coeff_monomial]
          have hne : e.comapDomain Sum.inr Sum.inr_injective.injOn ≠
              d.comapDomain Sum.inr Sum.inr_injective.injOn := by
            intro hcomap
            apply hed
            ext s
            cases s with
            | inl i => rw [he i, h i]
            | inr j =>
              have hj := congrArg (fun f => f j) hcomap
              simpa [Finsupp.comapDomain_apply] using hj
          simp [hne]
      · intro hnd
        exact absurd hd hnd
    rw [heq_d] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp hd) hcoeff0

/-- **Exact Linear-Ideal Kernel Theorem:** `evalModSpan W p = 0` holds iff `p` lies in the linear
ideal `linearIdeal W = Ideal.span (linForm '' W)`. -/
theorem mem_linearIdeal_iff_evalModSpan_eq_zero {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (p : MvPolynomial (Fin n) 𝔽) :
    p ∈ linearIdeal W ↔ evalModSpan W p = 0 := by
  constructor
  · exact evalModSpan_eq_zero_of_mem_linearIdeal W
  · intro hp
    classical
    obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
    let r := Module.finrank 𝔽 W
    let m := n - r
    have hm : Module.finrank 𝔽 U = m := by
      have hsum : Module.finrank 𝔽 W + Module.finrank 𝔽 U = Module.finrank 𝔽 (Fin n → 𝔽) := by
        rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl W U hWU).finrank_eq]
      rw [Module.finrank_fin_fun] at hsum
      omega
    let bW : Module.Basis (Fin r) 𝔽 W := Module.finBasis 𝔽 W
    let bU : Module.Basis (Fin m) 𝔽 U := (Module.finBasis 𝔽 U).reindex (finCongr hm)
    let eWU : (Fin n → 𝔽) ≃ₗ[𝔽] W × U := (Submodule.prodEquivOfIsCompl W U hWU).symm
    let eCoord : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin r ⊕ Fin m → 𝔽) :=
      eWU.trans ((bW.equivFun.prodCongr bU.equivFun).trans (LinearEquiv.sumArrowLequivProdArrow _ _ 𝔽 𝔽).symm)
    let Φ : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] MvPolynomial (Fin r ⊕ Fin m) 𝔽 :=
      MvPolynomial.aeval (fun i => ∑ s : Fin r ⊕ Fin m,
        MvPolynomial.C (eCoord (Pi.single i 1) s) * MvPolynomial.X s)
    let Φinv : MvPolynomial (Fin r ⊕ Fin m) 𝔽 →ₐ[𝔽] MvPolynomial (Fin n) 𝔽 :=
      MvPolynomial.aeval (fun s => linForm (eCoord.symm (Pi.single s 1)))
    have hΦinv_Φ : Φinv.comp Φ = AlgHom.id 𝔽 _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      have hxi : Φ (MvPolynomial.X i) =
          ∑ s : Fin r ⊕ Fin m, MvPolynomial.C (eCoord (Pi.single i 1) s) * MvPolynomial.X s := by
        simp [Φ]
      rw [hxi, map_sum]
      have hsum : ∑ s : Fin r ⊕ Fin m,
          MvPolynomial.C (eCoord (Pi.single i 1) s) * linForm (eCoord.symm (Pi.single s 1)) =
          linForm (eCoord.symm (∑ s : Fin r ⊕ Fin m, eCoord (Pi.single i 1) s • Pi.single s 1)) := by
        simp_rw [← linForm_smul, ← linForm_sum, map_sum, map_smul]
      have hterm : ∀ s : Fin r ⊕ Fin m,
          Φinv (MvPolynomial.C (eCoord (Pi.single i 1) s) * MvPolynomial.X s) =
            MvPolynomial.C (eCoord (Pi.single i 1) s) * linForm (eCoord.symm (Pi.single s 1)) := by
        intro s
        simp [Φinv]
      simp_rw [hterm]
      rw [hsum]
      have hvec : ∑ s : Fin r ⊕ Fin m, eCoord (Pi.single i 1) s • Pi.single s (1 : 𝔽) =
          eCoord (Pi.single i 1) := by
        funext t; simp [Finset.sum_apply, Pi.single_apply]
      rw [hvec, LinearEquiv.symm_apply_apply, linForm_single]
    let π_inr : (Fin r ⊕ Fin m → 𝔽) →ₗ[𝔽] (Fin m → 𝔽) :=
      { toFun := fun f j => f (Sum.inr j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_π : LinearMap.ker (π_inr.comp eCoord.toLinearMap) = W := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
      change (fun j : Fin m => bU.equivFun (eWU v).2 j) = 0 ↔ v ∈ W
      have h1 : (fun j : Fin m => bU.equivFun (eWU v).2 j) = 0 ↔ (eWU v).2 = 0 := by
        constructor
        · intro h
          exact bU.equivFun.injective (by simpa using h)
        · intro h
          rw [h, map_zero]
      rw [h1]
      constructor
      · intro h2
        have hv : v = ((eWU v).1 : Fin n → 𝔽) + ((eWU v).2 : Fin n → 𝔽) := by
          have := (Submodule.prodEquivOfIsCompl W U hWU).apply_symm_apply v
          exact this.symm
        rw [hv, h2, Submodule.coe_zero, add_zero]
        exact (eWU v).1.2
      · intro hv
        have heq : Submodule.prodEquivOfIsCompl W U hWU (⟨v, hv⟩, 0) = v := by
          change v + 0 = v
          exact add_zero v
        have hsymm : eWU v = (⟨v, hv⟩, 0) :=
          (Submodule.prodEquivOfIsCompl W U hWU).symm_apply_eq.mpr heq.symm
        rw [hsymm]
    have hsurj_π : Function.Surjective (π_inr.comp eCoord.toLinearMap) := by
      intro y
      refine ⟨eCoord.symm (Sum.elim 0 y), ?_⟩
      simp [π_inr]
    have hfactor : ∃ E : (Fin m → 𝔽) ≃ₗ[𝔽] (Fin m → 𝔽),
        E.toLinearMap.comp (π_inr.comp eCoord.toLinearMap) = quotMap W := by
      let hq1 := (π_inr.comp eCoord.toLinearMap).quotKerEquivOfSurjective hsurj_π
      let hq2 := (quotMap W).quotKerEquivOfSurjective (quotMap_surjective W)
      have heq_ker : LinearMap.ker (π_inr.comp eCoord.toLinearMap) = LinearMap.ker (quotMap W) := by
        rw [hker_π, ker_quotMap]
      let E : (Fin m → 𝔽) ≃ₗ[𝔽] (Fin m → 𝔽) :=
        hq1.symm.trans ((Submodule.quotEquivOfEq _ _ heq_ker).trans hq2)
      refine ⟨E, ?_⟩
      apply LinearMap.ext
      intro v
      have h1 : hq1.symm ((π_inr.comp eCoord.toLinearMap) v) = Submodule.Quotient.mk v := by
        apply hq1.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      change hq2 (Submodule.quotEquivOfEq _ _ heq_ker
        (hq1.symm ((π_inr.comp eCoord.toLinearMap) v))) = quotMap W v
      rw [h1]
      rfl
    obtain ⟨E, hE⟩ := hfactor
    let killInl : MvPolynomial (Fin r ⊕ Fin m) 𝔽 →ₐ[𝔽] MvPolynomial (Fin m) 𝔽 :=
      MvPolynomial.aeval (Sum.elim (fun _ : Fin r => (0 : MvPolynomial (Fin m) 𝔽)) MvPolynomial.X)
    have hkill_Φ : killInl.comp Φ = linAlgHom (π_inr.comp eCoord.toLinearMap) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [Φ, killInl, linForm, π_inr]
    have hkill_eq : killInl (Φ p) = 0 := by
      have hEalg : (linAlgEquiv E).toAlgHom.comp (killInl.comp Φ) = evalModSpan W := by
        rw [hkill_Φ]
        change (linAlgHom E.toLinearMap).comp (linAlgHom (π_inr.comp eCoord.toLinearMap)) =
          evalModSpan W
        rw [← linAlgHom_comp, hE]
        rfl
      have hzero : (linAlgEquiv E) (killInl (Φ p)) = 0 := by
        have := AlgHom.congr_fun hEalg p
        simpa [hp] using this
      exact (linAlgEquiv E).injective (by simpa using hzero)
    have hmem_inl := mem_span_inl_of_kill_inl_eq_zero hkill_eq
    have hp_eq : p = Φinv (Φ p) := (AlgHom.congr_fun hΦinv_Φ p).symm
    rw [hp_eq]
    have hmap_le : Ideal.map Φinv.toRingHom
        (Ideal.span (Set.range (fun i : Fin r =>
          (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin m) 𝔽)))) ≤ linearIdeal W := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change Φinv (MvPolynomial.X (Sum.inl i)) ∈ linearIdeal W
      simp only [Φinv, MvPolynomial.aeval_X]
      apply Ideal.subset_span
      refine ⟨eCoord.symm (Pi.single (Sum.inl i) 1), ?_, rfl⟩
      change eCoord.symm (Pi.single (Sum.inl i) 1) ∈ W
      rw [← hker_π, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      funext j
      simp [π_inr]
    exact hmap_le (Ideal.mem_map_of_mem Φinv.toRingHom hmem_inl)

/-- Every linear ideal `linearIdeal W` is a prime ideal of `MvPolynomial (Fin n) 𝔽`. -/
theorem isPrime_linearIdeal {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) :
    (linearIdeal W).IsPrime := by
  have hker : linearIdeal W = RingHom.ker (evalModSpan W).toRingHom := by
    ext p
    exact mem_linearIdeal_iff_evalModSpan_eq_zero W p
  rw [hker]
  exact RingHom.ker_isPrime (evalModSpan W).toRingHom

/-- The linear ideal generated by a single vector `v` equals `Ideal.span {linForm v}`. -/
theorem linearIdeal_span_singleton {n : Nat} (v : Fin n → 𝔽) :
    linearIdeal (Submodule.span 𝔽 {v}) = Ideal.span {linForm v} := by
  apply le_antisymm
  · rw [linearIdeal, Ideal.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [linForm_smul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨v, Submodule.subset_span (Set.mem_singleton v), rfl⟩

/-- Divisibility by `linForm v` is equivalent to vanishing under `evalModSpan (span {v})`. -/
theorem linForm_dvd_iff_evalModSpan_eq_zero {n : Nat} (v : Fin n → 𝔽)
    (p : MvPolynomial (Fin n) 𝔽) :
    linForm v ∣ p ↔ evalModSpan (Submodule.span 𝔽 {v}) p = 0 := by
  rw [← Ideal.mem_span_singleton, ← linearIdeal_span_singleton,
    mem_linearIdeal_iff_evalModSpan_eq_zero]

/-- Every nonzero homogeneous linear form `linForm v` is a prime element of `MvPolynomial (Fin n) 𝔽`. -/
theorem prime_linForm {n : Nat} {v : Fin n → 𝔽} (hv : v ≠ 0) :
    Prime (linForm v) := by
  refine ⟨linForm_ne_zero hv, ?_, ?_⟩
  · intro hu
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have h1 : evalModSpan (Submodule.span 𝔽 {v}) (linForm v * q) =
        evalModSpan (Submodule.span 𝔽 {v}) 1 := congrArg _ hq
    rw [map_mul, (evalModSpan_linForm_eq_zero_iff _ v).mpr
      (Submodule.subset_span (Set.mem_singleton v)), zero_mul, map_one] at h1
    exact zero_ne_one h1
  · intro a b hab
    rw [linForm_dvd_iff_evalModSpan_eq_zero, map_mul, mul_eq_zero] at hab
    simpa only [← linForm_dvd_iff_evalModSpan_eq_zero] using hab

/-- `linForm v ∣ linForm u` holds (for `v ≠ 0`) iff `u` is a scalar multiple of `v`. -/
theorem linForm_dvd_linForm_iff {n : Nat} {v u : Fin n → 𝔽} :
    linForm v ∣ linForm u ↔ ∃ c : 𝔽, c • v = u := by
  rw [linForm_dvd_iff_evalModSpan_eq_zero, evalModSpan_linForm_eq_zero_iff,
    Submodule.mem_span_singleton]

/-- A nonzero linear form divides a product of linear forms iff it is a scalar multiple of one of
the factors. -/
theorem linForm_dvd_prod_iff {n : Nat} {v : Fin n → 𝔽} (hv : v ≠ 0) (L : List (Fin n → 𝔽)) :
    linForm v ∣ (L.map linForm).prod ↔ ∃ w ∈ L, ∃ c : 𝔽, c • v = w := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, false_and, exists_false, iff_false]
    intro h
    exact (prime_linForm hv).not_isUnit (isUnit_of_dvd_one h)
  | cons w rest ih =>
    simp only [List.map_cons, List.prod_cons, (prime_linForm hv).dvd_mul, ih,
      linForm_dvd_linForm_iff, List.mem_cons]
    constructor
    · rintro (hc | ⟨u, hu, hc⟩)
      · exact ⟨w, Or.inl rfl, hc⟩
      · exact ⟨u, Or.inr hu, hc⟩
    · rintro ⟨u, rfl | hu, hc⟩
      · exact Or.inl hc
      · exact Or.inr ⟨u, hu, hc⟩

/-- A nonzero linear form divides a nonzero multiplication gate iff it divides one of its factors. -/
theorem linForm_dvd_evalGate_iff {n d : Nat} {v : Fin n → 𝔽} (hv : v ≠ 0)
    {T : ProdGate 𝔽 n d} (hc : T.coeff ≠ 0) :
    linForm v ∣ evalGate T ↔ ∃ w ∈ T.factors, ∃ c : 𝔽, c ≠ 0 ∧ c • v = w := by
  have hunit : IsUnit (MvPolynomial.C T.coeff : MvPolynomial (Fin n) 𝔽) :=
    (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
  rw [evalGate, hunit.dvd_mul_left, linForm_dvd_prod_iff hv]
  constructor
  · rintro ⟨w, hw, c, hcw⟩
    refine ⟨w, hw, c, ?_, hcw⟩
    intro hc0
    rw [hc0, zero_smul] at hcw
    exact T.factors_ne_zero w hw hcw.symm
  · rintro ⟨w, hw, c, _, hcw⟩
    exact ⟨w, hw, c, hcw⟩

/-- **Disjoint Subspace Injectivity Theorem:** If `W ⊓ B = ⊥`, then `evalModSpan W` is injective
when restricted to the polynomial subalgebra `subalgebraOfSubspace B`. -/
theorem evalModSpan_injective_on_subalgebra {n : Nat} (W B : Submodule 𝔽 (Fin n → 𝔽))
    (hWB : W ⊓ B = ⊥) {p : MvPolynomial (Fin n) 𝔽} (hp : p ∈ subalgebraOfSubspace B)
    (h0 : evalModSpan W p = 0) : p = 0 := by
  classical
  let b := Module.finBasis 𝔽 B
  let L : (Fin (Module.finrank 𝔽 B) → 𝔽) →ₗ[𝔽] (Fin n → 𝔽) :=
    B.subtype.comp b.equivFun.symm.toLinearMap
  have hL_inj : Function.Injective L :=
    (Submodule.injective_subtype B).comp b.equivFun.symm.injective
  have hL_range : LinearMap.range L = B := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Submodule.coe_subtype, L]
    constructor
    · rintro ⟨f, rfl⟩
      exact (b.equivFun.symm f).2
    · intro hv
      exact ⟨b.equivFun ⟨v, hv⟩, by simp⟩
  have hsub_le : subalgebraOfSubspace B ≤ (linAlgHom L).range := by
    rw [subalgebraOfSubspace, Algebra.adjoin_le_iff]
    rintro _ ⟨v, hv, rfl⟩
    have hmem : v ∈ LinearMap.range L := by rwa [hL_range]
    obtain ⟨u, rfl⟩ := hmem
    exact ⟨linForm u, linAlgHom_linForm L u⟩
  obtain ⟨q, rfl⟩ := hsub_le hp
  have hcomp_inj : Function.Injective ((quotMap W).comp L) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, LinearMap.comp_apply, quotMap_eq_zero_iff] at hu
    have hLuB : L u ∈ B := (b.equivFun.symm u).2
    have hLu0 : L u = 0 := by
      have hmem : L u ∈ W ⊓ B := ⟨hu, hLuB⟩
      rw [hWB] at hmem
      exact (Submodule.mem_bot 𝔽).mp hmem
    exact hL_inj (by simpa using hLu0)
  have hq0 : q = 0 := by
    apply linAlgHom_injective hcomp_inj
    rw [linAlgHom_comp, AlgHom.comp_apply, map_zero]
    exact h0
  rw [hq0, map_zero]

/-- If every factor of `T` lies in `B`, then `evalGate T` belongs to `subalgebraOfSubspace B`. -/
theorem evalGate_mem_subalgebraOfSubspace {n d : Nat} {T : ProdGate 𝔽 n d}
    {B : Submodule 𝔽 (Fin n → 𝔽)} (hB : ∀ v ∈ T.factors, v ∈ B) :
    evalGate T ∈ subalgebraOfSubspace B := by
  rw [evalGate]
  refine Subalgebra.mul_mem _ ?_ ?_
  · exact Subalgebra.algebraMap_mem _ T.coeff
  · generalize T.factors = L at hB ⊢
    induction L with
    | nil => exact Subalgebra.one_mem _
    | cons v rest ih =>
      simp only [List.map_cons, List.prod_cons]
      refine Subalgebra.mul_mem _
        (Algebra.subset_adjoin ⟨v, hB v (List.mem_cons.mpr (Or.inl rfl)), rfl⟩) ?_
      exact ih (fun w hw => hB w (List.mem_cons_of_mem v hw))

/-- If a nonzero multiplication gate `T` evaluates into `subalgebraOfSubspace B`, then every linear
factor of `T` lies in `B`. -/
theorem factors_mem_of_evalGate_mem_subalgebra {n d : Nat} {T : ProdGate 𝔽 n d}
    {B : Submodule 𝔽 (Fin n → 𝔽)} (hc : T.coeff ≠ 0)
    (hmem : evalGate T ∈ subalgebraOfSubspace B) :
    ∀ v ∈ T.factors, v ∈ B := by
  intro v hv
  by_contra hvB
  have hdisj : Submodule.span 𝔽 {v} ⊓ B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w ⟨hw1, hw2⟩
    have hw1' : w ∈ Submodule.span 𝔽 {v} := hw1
    rw [Submodule.mem_span_singleton] at hw1'
    obtain ⟨c, rfl⟩ := hw1'
    by_cases hc0 : c = 0
    · simp [hc0]
    · exfalso
      have : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [this] at hvB
      exact hvB (B.smul_mem c⁻¹ hw2)
  have hzero : evalModSpan (Submodule.span 𝔽 {v}) (evalGate T) = 0 := by
    rw [← linForm_dvd_iff_evalModSpan_eq_zero, linForm_dvd_evalGate_iff (T.factors_ne_zero v hv) hc]
    exact ⟨v, hv, 1, one_ne_zero, one_smul 𝔽 v⟩
  have hT0 : evalGate T = 0 :=
    evalModSpan_injective_on_subalgebra (Submodule.span 𝔽 {v}) B hdisj hmem hzero
  exact hc ((evalGate_eq_zero_iff T).mp hT0)

/-- If `W₁ ≤ W₂`, then `evalModSpan W₂` factors through `evalModSpan W₁` via an `𝔽`-algebra
homomorphism. -/
theorem evalModSpan_factors_through {n : Nat} {W₁ W₂ : Submodule 𝔽 (Fin n → 𝔽)} (hW : W₁ ≤ W₂) :
    ∃ π : MvPolynomial (Fin (n - Module.finrank 𝔽 W₁)) 𝔽 →ₐ[𝔽]
      MvPolynomial (Fin (n - Module.finrank 𝔽 W₂)) 𝔽,
      π.comp (evalModSpan W₁) = evalModSpan W₂ := by
  have hker : LinearMap.ker (quotMap W₁) ≤ LinearMap.ker (quotMap W₂) := by
    rwa [ker_quotMap, ker_quotMap]
  let q1 := (quotMap W₁).quotKerEquivOfSurjective (quotMap_surjective W₁)
  let L : (Fin (n - Module.finrank 𝔽 W₁) → 𝔽) →ₗ[𝔽] (Fin (n - Module.finrank 𝔽 W₂) → 𝔽) :=
    (Submodule.liftQ (LinearMap.ker (quotMap W₁)) (quotMap W₂) hker).comp q1.symm.toLinearMap
  have hL : L.comp (quotMap W₁) = quotMap W₂ := by
    apply LinearMap.ext
    intro v
    have h1 : q1.symm (quotMap W₁ v) = Submodule.Quotient.mk v := by
      apply q1.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    change (Submodule.liftQ (LinearMap.ker (quotMap W₁)) (quotMap W₂) hker)
      (q1.symm (quotMap W₁ v)) = quotMap W₂ v
    rw [h1]
    rfl
  refine ⟨linAlgHom L, ?_⟩
  change (linAlgHom L).comp (linAlgHom (quotMap W₁)) = linAlgHom (quotMap W₂)
  rw [← linAlgHom_comp, hL]

/-- `evalModSpan W` vanishes on a product of linear forms iff some factor lies in `W`. -/
theorem evalModSpan_prod_eq_zero_iff {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (L : List (Fin n → 𝔽)) :
    evalModSpan W (L.map linForm).prod = 0 ↔ ∃ v ∈ L, v ∈ W := by
  induction L with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, mul_eq_zero,
      evalModSpan_linForm_eq_zero_iff, ih, List.mem_cons]
    constructor
    · rintro (hv | ⟨w, hw, hwW⟩)
      · exact ⟨v, Or.inl rfl, hv⟩
      · exact ⟨w, Or.inr hw, hwW⟩
    · rintro ⟨w, rfl | hw, hwW⟩
      · exact Or.inl hwW
      · exact Or.inr ⟨w, hw, hwW⟩

/-- `evalModSpan W (evalGate T) = 0` iff `T.coeff = 0` or some factor of `T` lies in `W`. -/
theorem evalModSpan_evalGate_eq_zero_iff {n d : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (T : ProdGate 𝔽 n d) :
    evalModSpan W (evalGate T) = 0 ↔ T.coeff = 0 ∨ ∃ v ∈ T.factors, v ∈ W := by
  simp only [evalGate, map_mul, evalModSpan_C, mul_eq_zero, MvPolynomial.C_eq_zero,
    evalModSpan_prod_eq_zero_iff]

end LinearIdealQuotient

/-! ## Section 3: Saxena–Seshadhri Ideal Matchings -/

section IdealMatchings

/-- Two linear forms `u, v : Fin n → 𝔽` are matched modulo a subspace `W` if `u - c • v ∈ W`
for some nonzero scalar `c : 𝔽`. -/
def MatchMod {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (u v : Fin n → 𝔽) : Prop :=
  ∃ c : 𝔽, c ≠ 0 ∧ u - c • v ∈ W

/-- `MatchMod W` is reflexive. -/
theorem matchMod_refl {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (v : Fin n → 𝔽) :
    MatchMod W v v :=
  ⟨1, one_ne_zero, by simp⟩

/-- `MatchMod W` is symmetric. -/
theorem matchMod_symm {n : Nat} {W : Submodule 𝔽 (Fin n → 𝔽)} {u v : Fin n → 𝔽}
    (h : MatchMod W u v) : MatchMod W v u := by
  obtain ⟨c, hc, huv⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  have h1 : (-c⁻¹) • (u - c • v) ∈ W := W.smul_mem (-c⁻¹) huv
  have heq : (-c⁻¹) • (u - c • v) = v - c⁻¹ • u := by
    rw [smul_sub, neg_smul, neg_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    abel
  rwa [heq] at h1

/-- `MatchMod W` is transitive. -/
theorem matchMod_trans {n : Nat} {W : Submodule 𝔽 (Fin n → 𝔽)} {u v w : Fin n → 𝔽}
    (h₁ : MatchMod W u v) (h₂ : MatchMod W v w) : MatchMod W u w := by
  obtain ⟨c₁, hc₁, huv⟩ := h₁
  obtain ⟨c₂, hc₂, hvw⟩ := h₂
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
  have hmem : (u - c₁ • v) + c₁ • (v - c₂ • w) ∈ W :=
    W.add_mem huv (W.smul_mem c₁ hvw)
  have heq : (u - c₁ • v) + c₁ • (v - c₂ • w) = u - (c₁ * c₂) • w := by
    rw [smul_sub, smul_smul]
    abel
  rwa [heq] at hmem

/-- `MatchMod` is monotone with respect to subspace inclusion. -/
theorem matchMod_mono {n : Nat} {W₁ W₂ : Submodule 𝔽 (Fin n → 𝔽)} (hW : W₁ ≤ W₂)
    {u v : Fin n → 𝔽} (h : MatchMod W₁ u v) : MatchMod W₂ u v := by
  obtain ⟨c, hc, huv⟩ := h
  exact ⟨c, hc, hW huv⟩

/-- Modulo `W`, `MatchMod W u v` is equivalent to `quotMap W u = c • quotMap W v` for `c ≠ 0`. -/
theorem matchMod_iff_quotMap {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (u v : Fin n → 𝔽) :
    MatchMod W u v ↔ ∃ c : 𝔽, c ≠ 0 ∧ quotMap W u = c • quotMap W v := by
  simp only [MatchMod, ← quotMap_eq_zero_iff W, map_sub, map_smul, sub_eq_zero]

/-- For `u, v ∉ W`, `MatchMod W u v` holds iff `evalModSpan W (linForm v)` divides
`evalModSpan W (linForm u)`. -/
theorem matchMod_iff_dvd_evalModSpan {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    {u v : Fin n → 𝔽} (hu : u ∉ W) :
    MatchMod W u v ↔ evalModSpan W (linForm v) ∣ evalModSpan W (linForm u) := by
  rw [evalModSpan_linForm, evalModSpan_linForm, linForm_dvd_linForm_iff, matchMod_iff_quotMap]
  constructor
  · rintro ⟨c, _, heq⟩
    exact ⟨c, heq.symm⟩
  · rintro ⟨c, heq⟩
    refine ⟨c, ?_, heq.symm⟩
    intro hc0
    rw [hc0, zero_smul] at heq
    exact hu ((quotMap_eq_zero_iff W u).mp heq.symm)

/-- For `u ∉ W`, `MatchMod W u v` holds iff `W ⊔ span {u} = W ⊔ span {v}`. -/
theorem matchMod_iff_sup_span_eq {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    {u v : Fin n → 𝔽} (hu : u ∉ W) :
    MatchMod W u v ↔ W ⊔ Submodule.span 𝔽 {u} = W ⊔ Submodule.span 𝔽 {v} := by
  constructor
  · rintro ⟨c, hc, huv⟩
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hu_eq : u = (u - c • v) + c • v := by abel
      rw [hu_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left huv)
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v))))
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hv_eq : v = (-c⁻¹) • (u - c • v) + c⁻¹ • u := by
        rw [smul_sub, neg_smul, neg_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
        abel
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (W.smul_mem (-c⁻¹) huv))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c⁻¹ (Submodule.subset_span (Set.mem_singleton u))))
  · intro heq
    have hu_mem : u ∈ W ⊔ Submodule.span 𝔽 {v} := by
      rw [← heq]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton u))
    rw [Submodule.mem_sup] at hu_mem
    obtain ⟨w, hw, y, hy, hwy⟩ := hu_mem
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    refine ⟨c, ?_, ?_⟩
    · intro hc0
      rw [hc0, zero_smul, add_zero] at hwy
      exact hu (hwy ▸ hw)
    · have : u - c • v = w := by rw [← hwy]; abel
      rwa [this]

/-- Multiplicity of the `W`-equivalence class of `v` inside a list `L` of linear forms. -/
noncomputable def multMod {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (L : List (Fin n → 𝔽)) (v : Fin n → 𝔽) : Nat :=
  letI := Classical.decPred (fun u => MatchMod W u v)
  (L.filter (fun u => decide (MatchMod W u v))).length

/-- `multMod` on the empty list is zero. -/
@[simp] theorem multMod_nil {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (v : Fin n → 𝔽) :
    multMod W [] v = 0 := by
  simp [multMod]

/-- `multMod` on `u :: L` adds `1` when `MatchMod W u v`. -/
theorem multMod_cons_of_match {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) {u v : Fin n → 𝔽}
    (L : List (Fin n → 𝔽)) (h : MatchMod W u v) :
    multMod W (u :: L) v = multMod W L v + 1 := by
  unfold multMod
  simp [h]

/-- `multMod` on `u :: L` is unchanged when `¬ MatchMod W u v`. -/
theorem multMod_cons_of_not_match {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) {u v : Fin n → 𝔽}
    (L : List (Fin n → 𝔽)) (h : ¬ MatchMod W u v) :
    multMod W (u :: L) v = multMod W L v := by
  unfold multMod
  simp [h]

/-- `multMod` is invariant under list permutation. -/
theorem multMod_perm {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) {L₁ L₂ : List (Fin n → 𝔽)}
    (hp : L₁.Perm L₂) (v : Fin n → 𝔽) : multMod W L₁ v = multMod W L₂ v := by
  unfold multMod
  exact (hp.filter _).length_eq

/-- `multMod` is additive over list concatenation. -/
theorem multMod_append {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (L₁ L₂ : List (Fin n → 𝔽))
    (v : Fin n → 𝔽) : multMod W (L₁ ++ L₂) v = multMod W L₁ v + multMod W L₂ v := by
  unfold multMod
  simp [List.filter_append]

/-- Matched targets yield identical `multMod` counts. -/
theorem multMod_congr {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (L : List (Fin n → 𝔽))
    {v₁ v₂ : Fin n → 𝔽} (h : MatchMod W v₁ v₂) : multMod W L v₁ = multMod W L v₂ := by
  induction L with
  | nil => rfl
  | cons u rest ih =>
    have hiff : MatchMod W u v₁ ↔ MatchMod W u v₂ :=
      ⟨fun h1 => matchMod_trans h1 h, fun h2 => matchMod_trans h2 (matchMod_symm h)⟩
    by_cases h1 : MatchMod W u v₁
    · rw [multMod_cons_of_match W rest h1, multMod_cons_of_match W rest (hiff.mp h1), ih]
    · rw [multMod_cons_of_not_match W rest h1,
        multMod_cons_of_not_match W rest (mt hiff.mpr h1), ih]

/-- `multMod W L v > 0` iff `L` contains a factor matched to `v` modulo `W`. -/
theorem multMod_pos_iff {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (L : List (Fin n → 𝔽))
    (v : Fin n → 𝔽) : 0 < multMod W L v ↔ ∃ u ∈ L, MatchMod W u v := by
  induction L with
  | nil => simp
  | cons u rest ih =>
    by_cases h : MatchMod W u v
    · rw [multMod_cons_of_match W rest h]
      exact ⟨fun _ => ⟨u, List.mem_cons.mpr (Or.inl rfl), h⟩, fun _ => Nat.succ_pos _⟩
    · rw [multMod_cons_of_not_match W rest h, ih]
      constructor
      · rintro ⟨w, hw, hwm⟩
        exact ⟨w, List.mem_cons_of_mem u hw, hwm⟩
      · rintro ⟨w, hw, hwm⟩
        rcases List.mem_cons.mp hw with rfl | hwr
        · exact absurd hwm h
        · exact ⟨w, hwr, hwm⟩

/-- `multMod W L v` is at most `L.length`. -/
theorem multMod_le_length {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (L : List (Fin n → 𝔽))
    (v : Fin n → 𝔽) : multMod W L v ≤ L.length := by
  unfold multMod
  exact List.length_filter_le _ _

/-- **Saxena–Seshadhri Ideal Matching:** Two lists `L₁, L₂` of linear forms have an ideal
matching modulo `W` if there is a permutation `L₂'` of `L₂` pairing elements pairwise via
`MatchMod W`. -/
def IdealMatching {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽)) (L₁ L₂ : List (Fin n → 𝔽)) : Prop :=
  ∃ L₂' : List (Fin n → 𝔽), L₂.Perm L₂' ∧ List.Forall₂ (MatchMod W) L₁ L₂'

/-- Removing one element from a list matching `u` decreases `multMod` at `u` by `1` and leaves all
unmatched classes unchanged. -/
private theorem exists_perm_cons_of_mem {α : Type*} {a : α} {L : List α} (ha : a ∈ L) :
    ∃ rest : List α, L.Perm (a :: rest) := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact ⟨xs, List.Perm.refl _⟩
    · obtain ⟨rest, hperm⟩ := ih hxs
      exact ⟨x :: rest, (hperm.cons x).trans (List.Perm.swap a x rest)⟩

/-- **Unique Factorization for Products of Linear Forms Modulo `W`:** If two nonzero scalar
multiples of products of linear forms outside `W` agree after `evalModSpan W`, then their factor
lists have a complete bijective `IdealMatching W`. -/
theorem idealMatching_of_evalModSpan_eq {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    {c₁ c₂ : 𝔽} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {L₁ L₂ : List (Fin n → 𝔽)}
    (hL₁ : ∀ v ∈ L₁, v ∉ W) (hL₂ : ∀ v ∈ L₂, v ∉ W)
    (heq : evalModSpan W (MvPolynomial.C c₁ * (L₁.map linForm).prod) =
      evalModSpan W (MvPolynomial.C c₂ * (L₂.map linForm).prod)) :
    IdealMatching W L₁ L₂ := by
  induction L₁ generalizing c₁ c₂ L₂ with
  | nil =>
    cases L₂ with
    | nil => exact ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
    | cons w rest =>
      exfalso
      have hw : quotMap W w ≠ 0 := mt (quotMap_eq_zero_iff W w).mp (hL₂ w (List.mem_cons_self ..))
      have hdvd : linForm (quotMap W w) ∣
          evalModSpan W (MvPolynomial.C c₁ * (([] : List (Fin n → 𝔽)).map linForm).prod) := by
        rw [heq]
        simp only [List.map_cons, List.prod_cons, map_mul, evalModSpan_linForm]
        exact ⟨evalModSpan W (MvPolynomial.C c₂) * evalModSpan W (rest.map linForm).prod, by ring⟩
      simp only [List.map_nil, List.prod_nil, mul_one, evalModSpan_C] at hdvd
      have hunit : IsUnit (MvPolynomial.C c₁ : MvPolynomial (Fin (n - Module.finrank 𝔽 W)) 𝔽) :=
        (isUnit_iff_ne_zero.mpr hc₁).map MvPolynomial.C
      exact (prime_linForm hw).not_isUnit (isUnit_of_dvd_unit hdvd hunit)
  | cons u rest₁ ih =>
    have hu : quotMap W u ≠ 0 := mt (quotMap_eq_zero_iff W u).mp (hL₁ u (List.mem_cons_self ..))
    have hdvd : linForm (quotMap W u) ∣
        ((L₂.map (quotMap W)).map linForm).prod := by
      have hd1 : linForm (quotMap W u) ∣
          MvPolynomial.C c₂ * ((L₂.map (quotMap W)).map linForm).prod := by
        rw [← evalModSpan_prod_linForm W L₂]
        have heq' : evalModSpan W (MvPolynomial.C c₂ * (L₂.map linForm).prod) =
            MvPolynomial.C c₂ * evalModSpan W (L₂.map linForm).prod := by
          rw [map_mul, evalModSpan_C]
        rw [← heq', ← heq]
        simp only [List.map_cons, List.prod_cons, map_mul, evalModSpan_linForm]
        exact ⟨evalModSpan W (MvPolynomial.C c₁) * evalModSpan W (rest₁.map linForm).prod, by ring⟩
      have hunit : IsUnit (MvPolynomial.C c₂ : MvPolynomial (Fin (n - Module.finrank 𝔽 W)) 𝔽) :=
        (isUnit_iff_ne_zero.mpr hc₂).map MvPolynomial.C
      exact hunit.dvd_mul_left.mp hd1
    rw [linForm_dvd_prod_iff hu] at hdvd
    obtain ⟨qw, hqw, α, hα⟩ := hdvd
    rw [List.mem_map] at hqw
    obtain ⟨w, hwL₂, rfl⟩ := hqw
    have hwW : w ∉ W := hL₂ w hwL₂
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hα
      exact hwW ((quotMap_eq_zero_iff W w).mp hα.symm)
    have hmatch : MatchMod W u w := by
      rw [matchMod_iff_quotMap]
      refine ⟨α⁻¹, inv_ne_zero hα0, ?_⟩
      rw [← hα, smul_smul, inv_mul_cancel₀ hα0, one_smul]
    obtain ⟨rest₂, hperm⟩ := exists_perm_cons_of_mem hwL₂
    have hprod_perm : (L₂.map linForm).prod = linForm w * (rest₂.map linForm).prod := by
      have hp := (hperm.map linForm).prod_eq
      simpa using hp
    have heq_cancel : evalModSpan W (MvPolynomial.C c₁ * (rest₁.map linForm).prod) =
        evalModSpan W (MvPolynomial.C (c₂ * α) * (rest₂.map linForm).prod) := by
      have hlin : evalModSpan W (linForm w) = MvPolynomial.C α * evalModSpan W (linForm u) := by
        rw [evalModSpan_linForm, evalModSpan_linForm, ← hα, linForm_smul]
      have heq2 : evalModSpan W (linForm u) *
          evalModSpan W (MvPolynomial.C c₁ * (rest₁.map linForm).prod) =
          evalModSpan W (linForm u) *
          evalModSpan W (MvPolynomial.C (c₂ * α) * (rest₂.map linForm).prod) := by
        have hL : evalModSpan W (MvPolynomial.C c₁ * ((u :: rest₁).map linForm).prod) =
            evalModSpan W (linForm u) *
              evalModSpan W (MvPolynomial.C c₁ * (rest₁.map linForm).prod) := by
          simp only [List.map_cons, List.prod_cons, map_mul]
          ring
        have hR : evalModSpan W (MvPolynomial.C c₂ * (L₂.map linForm).prod) =
            evalModSpan W (linForm u) *
              evalModSpan W (MvPolynomial.C (c₂ * α) * (rest₂.map linForm).prod) := by
          rw [hprod_perm, map_mul, map_mul, hlin, map_mul, evalModSpan_C, evalModSpan_C, map_mul]
          ring
        rw [← hL, ← hR, heq]
      rw [evalModSpan_linForm] at heq2
      exact mul_left_cancel₀ (linForm_ne_zero hu) heq2
    have hrest₁ : ∀ v ∈ rest₁, v ∉ W := fun v hv => hL₁ v (List.mem_cons_of_mem u hv)
    have hrest₂ : ∀ v ∈ rest₂, v ∉ W := fun v hv =>
      hL₂ v (hperm.mem_iff.mpr (List.mem_cons_of_mem w hv))
    obtain ⟨L₂'', hperm₂, hfor₂⟩ := ih hc₁ (mul_ne_zero hc₂ hα0) hrest₁ hrest₂ heq_cancel
    exact ⟨w :: L₂'', hperm.trans (hperm₂.cons w), List.Forall₂.cons hmatch hfor₂⟩

/-- An ideal matching modulo `W` implies identical `multMod W` counts for every vector `v`. -/
theorem multMod_eq_of_idealMatching {n : Nat} {W : Submodule 𝔽 (Fin n → 𝔽)}
    {L₁ L₂ : List (Fin n → 𝔽)} (hm : IdealMatching W L₁ L₂) (v : Fin n → 𝔽) :
    multMod W L₁ v = multMod W L₂ v := by
  obtain ⟨L₂', hperm, hfor⟩ := hm
  rw [multMod_perm W hperm]
  clear hperm
  induction hfor with
  | nil => rfl
  | @cons a b l₁ l₂ huv _ ih =>
    have hiff : MatchMod W a v ↔ MatchMod W b v :=
      ⟨fun h1 => matchMod_trans (matchMod_symm huv) h1, fun h2 => matchMod_trans huv h2⟩
    by_cases hmv : MatchMod W b v
    · rw [multMod_cons_of_match W l₁ (hiff.mpr hmv), multMod_cons_of_match W l₂ hmv, ih]
    · rw [multMod_cons_of_not_match W l₁ (mt hiff.mp hmv),
        multMod_cons_of_not_match W l₂ hmv, ih]

/-- Equal `multMod W` counts across all vectors outside `W` imply an `IdealMatching W`. -/
theorem idealMatching_of_multMod_eq {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    {L₁ L₂ : List (Fin n → 𝔽)} (hL₁ : ∀ v ∈ L₁, v ∉ W) (hL₂ : ∀ v ∈ L₂, v ∉ W)
    (hmult : ∀ v : Fin n → 𝔽, v ∉ W → multMod W L₁ v = multMod W L₂ v) :
    IdealMatching W L₁ L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => exact ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
    | cons w rest =>
      exfalso
      have hw := hL₂ w (List.mem_cons_self ..)
      have h0 := hmult w hw
      rw [multMod_nil, multMod_cons_of_match W rest (matchMod_refl W w)] at h0
      omega
  | cons u rest₁ ih =>
    have hu := hL₁ u (List.mem_cons_self ..)
    have hpos : 0 < multMod W L₂ u := by
      rw [← hmult u hu, multMod_cons_of_match W rest₁ (matchMod_refl W u)]
      exact Nat.succ_pos _
    obtain ⟨w, hwL₂, hwu⟩ := (multMod_pos_iff W L₂ u).mp hpos
    obtain ⟨rest₂, hperm⟩ := exists_perm_cons_of_mem hwL₂
    have hrest₁ : ∀ v ∈ rest₁, v ∉ W := fun v hv => hL₁ v (List.mem_cons_of_mem u hv)
    have hrest₂ : ∀ v ∈ rest₂, v ∉ W := fun v hv =>
      hL₂ v (hperm.mem_iff.mpr (List.mem_cons_of_mem w hv))
    have hmult' : ∀ v : Fin n → 𝔽, v ∉ W → multMod W rest₁ v = multMod W rest₂ v := by
      intro v hv
      have h1 := hmult v hv
      rw [multMod_perm W hperm] at h1
      have hiff : MatchMod W u v ↔ MatchMod W w v :=
        ⟨fun h => matchMod_trans hwu h, fun h => matchMod_trans (matchMod_symm hwu) h⟩
      by_cases hmv : MatchMod W w v
      · rw [multMod_cons_of_match W rest₁ (hiff.mpr hmv),
          multMod_cons_of_match W rest₂ hmv] at h1
        omega
      · rw [multMod_cons_of_not_match W rest₁ (mt hiff.mp hmv),
          multMod_cons_of_not_match W rest₂ hmv] at h1
        exact h1
    obtain ⟨L₂'', hperm₂, hfor₂⟩ := ih hrest₁ hrest₂ hmult'
    exact ⟨w :: L₂'', hperm.trans (hperm₂.cons w), List.Forall₂.cons (matchMod_symm hwu) hfor₂⟩

/-- **Fundamental Two-Gate Ideal-Matching Theorem (Saxena–Seshadhri 2011):** Whenever a zero
`ΣΠΣ(k, d)` circuit `C` collapses modulo `linearIdeal W` so that every gate other than `a` and `b`
(`a ≠ b`) vanishes into `linearIdeal W` and gate `a` survives (`evalModSpan W (evalGate (C a)) ≠ 0`),
then gate `b` also survives and `(C a).factors` and `(C b).factors` have a complete bijective
`IdealMatching W`. -/
theorem ss11_two_gate_matching_mod_ideal {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (hzero : IsZero C) (W : Submodule 𝔽 (Fin n → 𝔽)) {a b : Fin k} (hab : a ≠ b)
    (hkill : ∀ i : Fin k, i ≠ a → i ≠ b → evalModSpan W (evalGate (C i)) = 0)
    (ha : evalModSpan W (evalGate (C a)) ≠ 0) :
    evalModSpan W (evalGate (C b)) ≠ 0 ∧ IdealMatching W (C a).factors (C b).factors := by
  have hsum : evalModSpan W (evalGate (C a)) + evalModSpan W (evalGate (C b)) = 0 := by
    have hz : evalModSpan W (evalPoly C) = 0 := by rw [hzero, map_zero]
    rw [evalPoly, map_sum] at hz
    have hsplit : ∑ i : Fin k, evalModSpan W (evalGate (C i)) =
        evalModSpan W (evalGate (C a)) + evalModSpan W (evalGate (C b)) := by
      rw [← Finset.sum_subset (Finset.subset_univ {a, b})]
      · rw [Finset.sum_pair hab]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hkill i hi.1 hi.2
    rwa [hsplit] at hz
  have hb : evalModSpan W (evalGate (C b)) ≠ 0 := by
    intro hb0
    rw [hb0, add_zero] at hsum
    exact ha hsum
  have ha_parts : (C a).coeff ≠ 0 ∧ ∀ v ∈ (C a).factors, v ∉ W := by
    have h := mt (evalModSpan_evalGate_eq_zero_iff W (C a)).mpr ha
    push Not at h
    exact h
  have hb_parts : (C b).coeff ≠ 0 ∧ ∀ v ∈ (C b).factors, v ∉ W := by
    have h := mt (evalModSpan_evalGate_eq_zero_iff W (C b)).mpr hb
    push Not at h
    exact h
  have heq : evalModSpan W (MvPolynomial.C (C a).coeff * ((C a).factors.map linForm).prod) =
      evalModSpan W (MvPolynomial.C (-(C b).coeff) * ((C b).factors.map linForm).prod) := by
    have h1 : evalModSpan W (evalGate (C a)) = -evalModSpan W (evalGate (C b)) :=
      eq_neg_of_add_eq_zero_left hsum
    simpa [evalGate, map_neg, neg_mul] using h1
  exact ⟨hb, idealMatching_of_evalModSpan_eq W ha_parts.1 (neg_ne_zero.mpr hb_parts.1)
    ha_parts.2 hb_parts.2 heq⟩

end IdealMatchings

end PNP.SS11
