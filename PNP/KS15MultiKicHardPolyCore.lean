/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KNS16ExpanderEvalDimROABPCore
import PNP.IdealProofSystemAndValiant
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-`k`-ic Depth-Three Circuits, Evaluation Dimension, & Hard Polynomial Core (`KS '15`)

This module formalizes the core definitions, evaluation-dimension calculus, explicit `VNP` hard
polynomial `ks15HardPoly`, and Vandermonde Kronecker full-rank theorem of Neeraj Kayal and Chandan
Saha (*Multi-k-ic Depth Three Circuit Lower Bound*, *32nd Symposium on Theoretical Aspects of
Computer Science (STACS 2015)*, LIPIcs **30**, pp. 527–539,
`doi:10.4230/LIPIcs.STACS.2015.527`):

1. **Syntactic Multi-`k`-ic Depth-Three Circuits (`Section 1`, Definition 1):**
   - Formalizes `occCount`, `IsMultiKicGate`, `IsMultiKicSPS`, and `MultiKicDepth3Circuit F N k`
     atop `PNP.KNS16ExpanderEvalDimROABPCore.Depth3SPSCircuit`, proving exact equivalence at
     `k = 1` with `KNS16ExpanderEvalDimROABPCore.IsMultilinearSPS`
     (`isMultiKicSPS_one_iff_isMultilinearSPS`) and closure under `SimpleProjection` and `u`-bit
     evaluations (`evalUGate`).
2. **Evaluation Dimension Submultiplicativity & Factor Bounds (`Section 2`, Lemma 4):**
   - Bridges directly to `KNS16ExpanderEvalDimROABPCore.evalDim` (`evalSubspace`, `partialEval`,
     `kns16_lemma8_evalDim_add`, `evalMatrix_rank_le_evalDim`), proving submultiplicativity
     (`ks15_lemma4_evalDim_mul`), `≤ 2` per linear form, `≤ 1` for `≤ 1`-variable linear forms
     (handling zeroed linear forms cleanly via `≤ 1`), `≤ 2 ^ P.length`, and the individual-degree
     monomial product upper bound `∏ v ∈ S, (p.degreeOf v + 1)`.
3. **Explicit Hard Polynomial `ks15HardPoly` & Constructive `InVNP` Witness (`Section 3`, Eq. (1)):**
   - Defines `fA`, `uSelector`, `ks15HardPoly F k n`, and `ks15PolyFamily R k : PolyFamily R`,
     proving `evalUAlgHom_ks15HardPoly : evalUAlgHom A (ks15HardPoly F k n) = fA F k n A` over
     every commutative ring, proving `ks15PolyFamily_inVNP` via a characteristic-free `O(n^2)`
     rank-DP `AlgBuilder`, and witnessing why the STACS '15 bare `u_A` selector without
     `∏_{i ∉ A} (1 - u_i)` fails `g_{u_A = 1} = f_A` (`stacs15_bare_uA_selector_fails`).
4. **Vandermonde Kronecker Rank & Finite-Field Counterexample (`Section 4`, Lemma 5):**
   - Proves `ks15_lemma5_evalDim_hardPoly` (`evalDim F A (evalUAlgHom A (ks15HardPoly F k n)) =
     (k + 1) ^ min |A| |Aᶜ|`) over every field `F` with `|F| ≥ k + 1` (either `[Infinite F]` or
     `k + 1 ≤ Fintype.card F`), together with explicit `ZMod 2` (`k = 2`) counterexamples showing
     that `k + 1 ≤ |F|` is essential.
-/

set_option autoImplicit false

namespace PNP.KS15MultiKicHardPolyCore

open scoped BigOperators
open Matrix
open PNP.KNS16ExpanderEvalDimROABPCore
open PNP.IdealProofSystem

/-! ## Section 1: Syntactic Multi-`k`-ic Depth-Three Circuits (`Definition 1`) -/

section MultiKicCircuits

/-- Number of affine linear forms in product gate `P` in which variable `v : Fin N` occurs with
nonzero coefficient. -/
noncomputable def occCount {F : Type} [Zero F] {N : Nat}
    (P : List (AffLinearForm F N)) (v : Fin N) : Nat := by
  classical
  exact P.countP (fun ℓ => decide (ℓ.coeff v ≠ 0))

/-- `occCount` distributes additively over list append. -/
theorem occCount_append {F : Type} [Zero F] {N : Nat}
    (P₁ P₂ : List (AffLinearForm F N)) (v : Fin N) :
    occCount (P₁ ++ P₂) v = occCount P₁ v + occCount P₂ v := by
  classical
  unfold occCount
  exact List.countP_append

/-- Filtering a gate list does not increase variable occurrence counts. -/
theorem occCount_filter_le {F : Type} [Zero F] {N : Nat}
    (p : AffLinearForm F N → Bool) (P : List (AffLinearForm F N)) (v : Fin N) :
    occCount (P.filter p) v ≤ occCount P v := by
  classical
  unfold occCount
  induction P with
  | nil => simp
  | cons ℓ P ih =>
      by_cases hp : p ℓ = true
      · rw [List.filter_cons_of_pos hp, List.countP_cons, List.countP_cons]
        omega
      · rw [List.filter_cons_of_neg hp, List.countP_cons]
        omega

/-- Every linear form's `toMvPoly` has individual degree `≤ 1` in every variable, and `0` when
its coefficient vanishes. -/
theorem affLinearForm_degreeOf_le {F : Type} [CommSemiring F] {N : Nat}
    (ℓ : AffLinearForm F N) (v : Fin N) :
    ℓ.toMvPoly.degreeOf v ≤ by classical exact if ℓ.coeff v ≠ 0 then 1 else 0 := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun d hd => ?_
  unfold AffLinearForm.toMvPoly at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hC | hSum
  · have hd0 : d = 0 := by
      have hmem := MvPolynomial.mem_support_iff.mp hC
      by_contra hne
      simp [MvPolynomial.coeff_C, Ne.symm hne] at hmem
    subst hd0; simp
  · obtain ⟨w, _, hdw⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hSum)
    have hmul := MvPolynomial.support_mul _ _ hdw
    rcases Finset.mem_add.mp hmul with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    have hd₁_0 : d₁ = 0 := by
      have hmem := MvPolynomial.mem_support_iff.mp hd₁
      by_contra hne
      simp [MvPolynomial.coeff_C, Ne.symm hne] at hmem
    have hcw : ℓ.coeff w ≠ 0 := by
      intro hc0
      simp [hc0] at hd₁
    subst hd₁_0
    have hd₂_x : d₂ = Finsupp.single w 1 := by
      have hmem := MvPolynomial.mem_support_iff.mp hd₂
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hmem
      by_contra hne
      simp [Ne.symm hne] at hmem
    subst hd₂_x
    simp only [zero_add, Finsupp.single_apply]
    by_cases hwv : w = v
    · subst hwv
      simp [hcw]
    · simp [hwv]

/-- Individual degree of a product gate polynomial `prodGatePoly P` in variable `v` is at most
`occCount P v`. -/
theorem prodGatePoly_degreeOf_le_occCount {F : Type} [CommSemiring F] {N : Nat}
    (P : List (AffLinearForm F N)) (v : Fin N) :
    (prodGatePoly P).degreeOf v ≤ occCount P v := by
  classical
  unfold prodGatePoly occCount
  induction P with
  | nil => simp
  | cons ℓ P ih =>
      simp only [List.map_cons, List.prod_cons, List.countP_cons]
      refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
      have hℓ := affLinearForm_degreeOf_le ℓ v
      by_cases hc : ℓ.coeff v ≠ 0
      · have hℓ' : (AffLinearForm.toMvPoly ℓ).degreeOf v ≤ 1 := hℓ.trans (by simp [hc])
        have hc' : decide (ℓ.coeff v ≠ 0) = true := decide_eq_true hc
        rw [hc']
        simp only [↓reduceIte]
        omega
      · have hℓ' : (AffLinearForm.toMvPoly ℓ).degreeOf v ≤ 0 := hℓ.trans (by simp [hc])
        have hc' : decide (ℓ.coeff v ≠ 0) = false := decide_eq_false hc
        rw [hc']
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

/-- Syntactic multi-`k`-ic predicate on a single product gate (KS '15 Definition 1): every
variable appears in at most `k` affine linear polynomials of `P`. -/
def IsMultiKicGate {F : Type} [Zero F] {N : Nat} (k : Nat)
    (P : List (AffLinearForm F N)) : Prop :=
  ∀ v : Fin N, occCount P v ≤ k

/-- Syntactic multi-`k`-ic predicate on a depth-three circuit `C` (KS '15 Definition 1). -/
def IsMultiKicSPS {F : Type} [Zero F] {N : Nat} (k : Nat) (C : Depth3SPSCircuit F N) : Prop :=
  ∀ P ∈ C.gates, IsMultiKicGate k P

/-- **Multi-`k`-ic Depth-Three Arithmetic Circuit (`MultiKicDepth3Circuit F N k`):**
A depth-three `ΣΠΣ` circuit in which every variable appears in at most `k` affine linear forms of
each product gate (Definition 1 of Kayal–Saha, *STACS* '15). -/
structure MultiKicDepth3Circuit (F : Type) [Zero F] (N k : Nat) where
  -- Underlying depth-three `ΣΠΣ` circuit.
  circuit : Depth3SPSCircuit F N
  -- Syntactic multi-`k`-icity invariant on all product gates.
  isMultiKic : IsMultiKicSPS k circuit

/-- Top fan-in (number of product gates) of a `MultiKicDepth3Circuit`. -/
def MultiKicDepth3Circuit.topFanIn {F : Type} [Zero F] {N k : Nat}
    (C : MultiKicDepth3Circuit F N k) : Nat :=
  C.circuit.topFanIn

/-- Wire count of a `MultiKicDepth3Circuit`. -/
noncomputable def MultiKicDepth3Circuit.wireCount {F : Type} [Zero F] {N k : Nat}
    (C : MultiKicDepth3Circuit F N k) : Nat :=
  C.circuit.wireCount

/-- Polynomial computed by a `MultiKicDepth3Circuit`. -/
noncomputable def MultiKicDepth3Circuit.toMvPoly {F : Type} [CommSemiring F] {N k : Nat}
    (C : MultiKicDepth3Circuit F N k) : MvPolynomial (Fin N) F :=
  C.circuit.toMvPoly

/-- List `countP` equals the cardinality of the matching filtered `Finset (Fin L.length)`. -/
theorem list_countP_eq_card_fin {α : Type} (p : α → Bool) (L : List α) :
    L.countP p = (Finset.univ.filter fun i : Fin L.length => p (L[i.val]) = true).card := by
  have hsum : ∀ (M : List α), M.countP p = ∑ i : Fin M.length, if p (M[i.val]) = true then 1 else 0 := by
    intro M
    induction M with
    | nil => simp
    | cons a M ih =>
        rw [List.countP_cons]
        let am : List α := a :: M
        change M.countP p + (if p a = true then 1 else 0) =
          ∑ i : Fin (M.length + 1), if p (am[i.val]) = true then 1 else 0
        rw [Fin.sum_univ_succ]
        simp only [am, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, ← ih]
        exact Nat.add_comm _ _
  have hlen : (Finset.univ.filter fun i : Fin L.length => p (L[i.val]) = true).card =
      ∑ i : Fin L.length, if p (L[i.val]) = true then 1 else 0 := Finset.card_filter _ _
  rw [hlen]
  exact hsum L

/-- **Bridge to `KNS16ExpanderEvalDimROABPCore.IsMultilinearSPS`:**
A depth-three circuit is syntactically multi-`1`-ic if and only if it is syntactically
multilinear (`IsMultilinearSPS`). -/
theorem isMultiKicSPS_one_iff_isMultilinearSPS {F : Type} [Zero F] {N : Nat}
    (C : Depth3SPSCircuit F N) :
    IsMultiKicSPS 1 C ↔ IsMultilinearSPS C := by
  classical
  constructor
  · intro hk P hP i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hocc : occCount P v ≤ 1 := hk P hP v
    unfold occCount at hocc
    rw [list_countP_eq_card_fin] at hocc
    have hi_mem : i ∈ Finset.univ.filter (fun t : Fin P.length =>
        decide (P[t.val].coeff v ≠ 0) = true) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact (AffLinearForm.mem_varSupport P[i.val] v).mp hvi
    have hj_mem : j ∈ Finset.univ.filter (fun t : Fin P.length =>
        decide (P[t.val].coeff v ≠ 0) = true) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact (AffLinearForm.mem_varSupport P[j.val] v).mp hvj
    exact hij (Finset.card_le_one.mp hocc i hi_mem j hj_mem)
  · intro hml P hP v
    unfold occCount
    rw [list_countP_eq_card_fin, Finset.card_le_one]
    intro i hi j hj
    by_contra hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi hj
    have hdisj := hml P hP i j hne
    exact Finset.disjoint_left.mp hdisj
      ((AffLinearForm.mem_varSupport P[i.val] v).mpr hi)
      ((AffLinearForm.mem_varSupport P[j.val] v).mpr hj)

/-- Simple projections preserve `IsMultiKicGate k`. -/
theorem isMultiKicGate_applySimpleProj {F : Type} [CommSemiring F] {m N k : Nat}
    (π : SimpleProjection F m N) {P : List (AffLinearForm F m)} (hP : IsMultiKicGate k P) :
    IsMultiKicGate k (P.map (AffLinearForm.applySimpleProj π)) := by
  classical
  intro w
  by_cases hex : ∃ v : Fin m, π.mapVar v = Sum.inr w
  · obtain ⟨v₀, hv₀⟩ := hex
    have hle : ∀ Q : List (AffLinearForm F m),
        occCount (Q.map (AffLinearForm.applySimpleProj π)) w ≤ occCount Q v₀ := by
      intro Q
      unfold occCount
      rw [List.countP_map]
      induction Q with
      | nil => simp
      | cons ℓ Q ih =>
          rw [List.countP_cons, List.countP_cons]
          dsimp only [Function.comp_apply]
          by_cases hc : (ℓ.applySimpleProj π).coeff w ≠ 0
          · have hsup := AffLinearForm.varSupport_applySimpleProj π ℓ
              ((AffLinearForm.mem_varSupport _ w).mpr hc)
            obtain ⟨v', hv'_sup, hv'_map⟩ := hsup
            have hv_eq : v' = v₀ := π.var_inj v' v₀ w hv'_map hv₀
            subst hv_eq
            have hcv0 : ℓ.coeff v' ≠ 0 := (AffLinearForm.mem_varSupport ℓ v').mp hv'_sup
            have hleft : (if decide ((ℓ.applySimpleProj π).coeff w ≠ 0) = true then 1 else 0) = 1 := by
              split_ifs with h
              · rfl
              · exact absurd hc (fun h' => h (decide_eq_true h'))
            have hright : (if decide (ℓ.coeff v' ≠ 0) = true then 1 else 0) = 1 := by
              split_ifs with h
              · rfl
              · exact absurd hcv0 (fun h' => h (decide_eq_true h'))
            rw [hleft, hright]
            exact Nat.add_le_add_right ih 1
          · have hfalse : decide ((ℓ.applySimpleProj π).coeff w ≠ 0) = false := decide_eq_false hc
            have hzero1 : (if decide ((ℓ.applySimpleProj π).coeff w ≠ 0) = true then 1 else 0) = 0 := by
              split_ifs with h
              · simp [hfalse] at h
              · rfl
            rw [hzero1, Nat.add_zero]
            exact ih.trans (Nat.le_add_right _ _)
    exact (hle P).trans (hP v₀)
  · have hzero : ∀ Q : List (AffLinearForm F m),
        Q.countP ((fun ℓ => decide (ℓ.coeff w ≠ 0)) ∘ AffLinearForm.applySimpleProj π) = 0 := by
      intro Q
      induction Q with
      | nil => simp
      | cons ℓ Q ih =>
          rw [List.countP_cons]
          dsimp only [Function.comp_apply]
          have hc : ¬ (ℓ.applySimpleProj π).coeff w ≠ 0 := fun hne => by
            obtain ⟨v, _, hv⟩ := AffLinearForm.varSupport_applySimpleProj π ℓ
              ((AffLinearForm.mem_varSupport _ w).mpr hne)
            exact hex ⟨v, hv⟩
          have hfalse : decide ((ℓ.applySimpleProj π).coeff w ≠ 0) = false := decide_eq_false hc
          have hzero1 : (if decide ((ℓ.applySimpleProj π).coeff w ≠ 0) = true then 1 else 0) = 0 := by
            split_ifs with h
            · simp [hfalse] at h
            · rfl
          rw [hzero1, Nat.add_zero]
          exact ih
    have hzeroP : occCount (P.map (AffLinearForm.applySimpleProj π)) w = 0 := by
      unfold occCount
      rw [List.countP_map]
      exact hzero P
    rw [hzeroP]
    exact Nat.zero_le k

/-- Simple projections preserve `MultiKicDepth3Circuit F N k` and top fan-in. -/
noncomputable def MultiKicDepth3Circuit.applySimpleProj {F : Type} [CommSemiring F] {m N k : Nat}
    (π : SimpleProjection F m N) (C : MultiKicDepth3Circuit F m k) :
    MultiKicDepth3Circuit F N k where
  circuit := C.circuit.applySimpleProj π
  isMultiKic := fun P' hP' => by
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
    exact isMultiKicGate_applySimpleProj π (C.isMultiKic P hP)

/-- `MultiKicDepth3Circuit.applySimpleProj` commutes with `toMvPoly`. -/
theorem MultiKicDepth3Circuit.toMvPoly_applySimpleProj {F : Type} [CommSemiring F] {m N k : Nat}
    (π : SimpleProjection F m N) (C : MultiKicDepth3Circuit F m k) :
    (C.applySimpleProj π).toMvPoly = π.toAlgHom C.toMvPoly :=
  C.circuit.toMvPoly_applySimpleProj π

end MultiKicCircuits

/-! ## Section 2: Evaluation Dimension Submultiplicativity & Bounds (`Lemma 4`) -/

section EvalDimBounds

/-- **KS '15 Lemma 4(1) (`ks15_lemma4_evalDim_add`):**
Subadditivity of `evalDim` over an arbitrary field `F`, directly wrapping
`PNP.KNS16ExpanderEvalDimROABPCore.kns16_lemma8_evalDim_add`. -/
theorem ks15_lemma4_evalDim_add (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (f g : MvPolynomial (Fin n) F) :
    evalDim F S (f + g) ≤ evalDim F S f + evalDim F S g :=
  kns16_lemma8_evalDim_add F S f g

/-- **KS '15 Lemma 4(2) (`ks15_lemma4_evalDim_mul`):**
Evaluation dimension is submultiplicative over any field `[Field F]`:
`evalDim F S (f * g) ≤ evalDim F S f * evalDim F S g`. -/
theorem ks15_lemma4_evalDim_mul (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (f g : MvPolynomial (Fin n) F) :
    evalDim F S (f * g) ≤ evalDim F S f * evalDim F S g := by
  classical
  let bf := Module.finBasis F (evalSubspace F S f)
  let bg := Module.finBasis F (evalSubspace F S g)
  let prodVec : Fin (evalDim F S f) × Fin (evalDim F S g) → MvPolynomial (Fin n) F :=
    fun p => (bf p.1).1 * (bg p.2).1
  have hle : evalSubspace F S (f * g) ≤ Submodule.span F (Set.range prodVec) := by
    rw [evalSubspace, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    dsimp only
    rw [map_mul]
    have hf_mem : partialEval S α f ∈ evalSubspace F S f := Submodule.subset_span ⟨α, rfl⟩
    have hg_mem : partialEval S α g ∈ evalSubspace F S g := Submodule.subset_span ⟨α, rfl⟩
    have hf_eq : partialEval S α f =
        ∑ i : Fin (evalDim F S f), bf.repr ⟨partialEval S α f, hf_mem⟩ i • (bf i).1 := by
      have hr := congrArg (Subtype.val : evalSubspace F S f → MvPolynomial (Fin n) F)
        (bf.sum_repr ⟨partialEval S α f, hf_mem⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at hr
      exact hr.symm
    have hg_eq : partialEval S α g =
        ∑ j : Fin (evalDim F S g), bg.repr ⟨partialEval S α g, hg_mem⟩ j • (bg j).1 := by
      have hr := congrArg (Subtype.val : evalSubspace F S g → MvPolynomial (Fin n) F)
        (bg.sum_repr ⟨partialEval S α g, hg_mem⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at hr
      exact hr.symm
    rw [hf_eq, hg_eq, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hfin_span : Module.Finite F (Submodule.span F (Set.range prodVec)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range prodVec)
  unfold evalDim
  calc
    Module.finrank F (evalSubspace F S (f * g))
        ≤ Module.finrank F ↥(Submodule.span F (Set.range prodVec)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (evalDim F S f) × Fin (evalDim F S g)) := finrank_range_le_card prodVec
    _ = evalDim F S f * evalDim F S g := by simp

private theorem evalDim_singleton_span_le_one (F : Type) [Field F] {n : Nat}
    {S : Finset (Fin n)} {p v : MvPolynomial (Fin n) F}
    (hle : evalSubspace F S p ≤ Submodule.span F {v}) :
    evalDim F S p ≤ 1 := by
  let vec : Fin 1 → MvPolynomial (Fin n) F := fun _ => v
  have hle' : evalSubspace F S p ≤ Submodule.span F (Set.range vec) := by
    refine hle.trans (Submodule.span_le.mpr ?_)
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hfin : Module.Finite F (Submodule.span F (Set.range vec)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range vec)
  unfold evalDim
  calc
    Module.finrank F (evalSubspace F S p)
        ≤ Module.finrank F ↥(Submodule.span F (Set.range vec)) := Submodule.finrank_mono hle'
    _ ≤ Fintype.card (Fin 1) := finrank_range_le_card vec
    _ = 1 := Fintype.card_fin 1

/-- Subadditivity of `evalDim` over a list sum. -/
theorem evalDim_list_sum_le (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) {α : Type} (L : List α) (f : α → MvPolynomial (Fin n) F) :
    evalDim F S (L.map f).sum ≤ (L.map fun a => evalDim F S (f a)).sum := by
  induction L with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      have hz : evalSubspace F S (0 : MvPolynomial (Fin n) F) = ⊥ := by
        apply le_antisymm
        · rw [evalSubspace, Submodule.span_le]
          rintro _ ⟨α, rfl⟩
          simp
        · exact bot_le
      unfold evalDim
      rw [hz, finrank_bot]
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (ks15_lemma4_evalDim_add F S (f a) (L.map f).sum).trans (Nat.add_le_add_left ih _)

/-- Submultiplicativity of `evalDim` over a list product. -/
theorem evalDim_list_prod_le (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) {α : Type} (L : List α) (f : α → MvPolynomial (Fin n) F) :
    evalDim F S (L.map f).prod ≤ (L.map fun a => evalDim F S (f a)).prod := by
  induction L with
  | nil =>
      simp only [List.map_nil, List.prod_nil]
      refine evalDim_singleton_span_le_one F (v := 1) ?_
      rw [evalSubspace, Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      simp
  | cons a L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (ks15_lemma4_evalDim_mul F S (f a) (L.map f).prod).trans (Nat.mul_le_mul_left _ ih)

/-- Any polynomial avoiding all variables of `S` has `evalDim F S f ≤ 1`. -/
theorem evalDim_disjoint_le_one (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (f : MvPolynomial (Fin n) F) (hdisj : ∀ v ∈ f.vars, v ∉ S) :
    evalDim F S f ≤ 1 := by
  refine evalDim_singleton_span_le_one F (v := f) ?_
  rw [evalSubspace, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  dsimp only
  rw [partialEval_eq_self_of_disjoint α hdisj]
  exact Submodule.subset_span (Set.mem_singleton f)

/-- Every affine linear form `ℓ` has `evalDim F S ℓ.toMvPoly ≤ 2`. -/
theorem evalDim_affLinearForm_le_two (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (ℓ : AffLinearForm F n) :
    evalDim F S ℓ.toMvPoly ≤ 2 := by
  let nonSPoly : MvPolynomial (Fin n) F :=
    ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ S), MvPolynomial.C (ℓ.coeff v) * MvPolynomial.X v
  let vec : Fin 2 → MvPolynomial (Fin n) F := fun i => if i = 0 then 1 else nonSPoly
  have hle : evalSubspace F S ℓ.toMvPoly ≤ Submodule.span F (Set.range vec) := by
    rw [evalSubspace, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    dsimp only
    have heq : partialEval S α ℓ.toMvPoly =
        (ℓ.const + ∑ v ∈ S, ℓ.coeff v * α v) • vec 0 + (1 : F) • vec 1 := by
      unfold AffLinearForm.toMvPoly
      rw [map_add, partialEval_C, map_sum]
      have hsplit : (∑ v : Fin n, partialEval S α (MvPolynomial.C (ℓ.coeff v) * MvPolynomial.X v)) =
          MvPolynomial.C (∑ v ∈ S, ℓ.coeff v * α v) + nonSPoly := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin n => v ∈ S)]
        have hfS : Finset.univ.filter (fun v : Fin n => v ∈ S) = S := by ext v; simp
        rw [hfS]
        congr 1
        · rw [map_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [map_mul, partialEval_C, partialEval_X]
          simp only [hv, ↓reduceIte, ← map_mul]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hnv : v ∉ S := (Finset.mem_filter.mp hv).2
          rw [map_mul, partialEval_C, partialEval_X]
          simp only [hnv, ↓reduceIte]
      rw [hsplit, ← add_assoc, ← map_add]
      simp [vec, nonSPoly, MvPolynomial.smul_eq_C_mul]
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hfin : Module.Finite F (Submodule.span F (Set.range vec)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range vec)
  unfold evalDim
  calc
    Module.finrank F (evalSubspace F S ℓ.toMvPoly)
        ≤ Module.finrank F ↥(Submodule.span F (Set.range vec)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin 2) := finrank_range_le_card vec
    _ = 2 := Fintype.card_fin 2

/-- Every affine linear form whose variable support is contained in `S` has `evalDim F S ℓ.toMvPoly ≤ 1`. -/
theorem evalDim_affLinearForm_le_one_of_subset (F : Type) [Field F] {n : Nat}
    {S : Finset (Fin n)} {ℓ : AffLinearForm F n} (hsub : ℓ.varSupport ⊆ S) :
    evalDim F S ℓ.toMvPoly ≤ 1 := by
  refine evalDim_singleton_span_le_one F (v := 1) ?_
  rw [evalSubspace, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  dsimp only
  have heq : partialEval S α ℓ.toMvPoly =
      (ℓ.const + ∑ v : Fin n, ℓ.coeff v * α v) • (1 : MvPolynomial (Fin n) F) := by
    unfold AffLinearForm.toMvPoly
    rw [map_add, partialEval_C, map_sum, MvPolynomial.smul_eq_C_mul, mul_one, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : ℓ.coeff v = 0
    · simp [hv]
    · have hvS : v ∈ S := hsub ((AffLinearForm.mem_varSupport ℓ v).mpr hv)
      rw [map_mul, partialEval_C, partialEval_X]
      simp only [hvS, ↓reduceIte, ← map_mul]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton 1))

/-- Every affine linear form whose variable support is disjoint from `S` has `evalDim F S ℓ.toMvPoly ≤ 1`. -/
theorem evalDim_affLinearForm_le_one_of_disjoint (F : Type) [Field F] {n : Nat}
    {S : Finset (Fin n)} {ℓ : AffLinearForm F n} (hdisj : Disjoint ℓ.varSupport S) :
    evalDim F S ℓ.toMvPoly ≤ 1 := by
  refine evalDim_disjoint_le_one F S ℓ.toMvPoly ?_
  intro v hv hvS
  unfold AffLinearForm.toMvPoly at hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv) with hC | hSum
  · simp at hC
  · obtain ⟨w, _, hvw⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hSum)
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvw) with hCw | hXw
    · simp at hCw
    · have hweq : v = w := Finset.mem_singleton.mp (vars_X_subset w hXw)
      subst hweq
      have hc : ℓ.coeff v ≠ 0 := by
        intro hc0
        simp [hc0] at hvw
      exact Finset.disjoint_left.mp hdisj ((AffLinearForm.mem_varSupport ℓ v).mpr hc) hvS

/-- **Linear Form Support `≤ 1` Bound (`[KS15-E3]` `Claim 7` Fix):**
Any affine linear form with at most `1` variable satisfies `evalDim F S ℓ.toMvPoly ≤ 1`
(including `0` when `ℓ` vanishes identically). -/
theorem evalDim_affLinearForm_le_one_of_card_le_one (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) {ℓ : AffLinearForm F n} (hcard : ℓ.varSupport.card ≤ 1) :
    evalDim F S ℓ.toMvPoly ≤ 1 := by
  by_cases h0 : ℓ.varSupport = ∅
  · exact evalDim_affLinearForm_le_one_of_disjoint F (by simp [h0])
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have heq : ℓ.varSupport = {v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hv, fun w hw => Finset.card_le_one.mp hcard w hw v hv⟩
    by_cases hvS : v ∈ S
    · exact evalDim_affLinearForm_le_one_of_subset F (by rw [heq]; simpa using hvS)
    · exact evalDim_affLinearForm_le_one_of_disjoint F (by rw [heq]; simpa using hvS)

/-- Every product gate `P` satisfies `evalDim F S (prodGatePoly P) ≤ 2 ^ P.length`. -/
theorem evalDim_prodGatePoly_le_two_pow (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (P : List (AffLinearForm F n)) :
    evalDim F S (prodGatePoly P) ≤ 2 ^ P.length := by
  unfold prodGatePoly
  calc
    evalDim F S (P.map AffLinearForm.toMvPoly).prod
        ≤ (P.map fun ℓ => evalDim F S ℓ.toMvPoly).prod := evalDim_list_prod_le F S P _
    _ ≤ (P.map fun _ => (2 : Nat)).prod := by
          induction P with
          | nil => simp
          | cons ℓ P ih =>
              simp only [List.map_cons, List.prod_cons]
              exact Nat.mul_le_mul (evalDim_affLinearForm_le_two F S ℓ) ih
    _ = 2 ^ P.length := by simp [List.map_const', List.prod_replicate]

/-- Any product gate whose factors each have `varSupport.card ≤ 1` has `evalDim ≤ 1`
(not `= 1`, cleanly handling factors that vanish identically). -/
theorem evalDim_prodGatePoly_le_one_of_card_le_one (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (P : List (AffLinearForm F n))
    (h1 : ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 1) :
    evalDim F S (prodGatePoly P) ≤ 1 := by
  unfold prodGatePoly
  calc
    evalDim F S (P.map AffLinearForm.toMvPoly).prod
        ≤ (P.map fun ℓ => evalDim F S ℓ.toMvPoly).prod := evalDim_list_prod_le F S P _
    _ ≤ (P.map fun _ => (1 : Nat)).prod := by
          induction P with
          | nil => simp
          | cons ℓ P ih =>
              simp only [List.map_cons, List.prod_cons]
              exact Nat.mul_le_mul
                (evalDim_affLinearForm_le_one_of_card_le_one F S (h1 ℓ List.mem_cons_self))
                (ih fun ℓ' hℓ' => h1 ℓ' (List.mem_cons_of_mem _ hℓ'))
    _ = 1 := by simp [List.map_const', List.prod_replicate]

private theorem coeff_supp_le_degreeOf {F : Type} [CommSemiring F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (v : Fin n) {d : Fin n →₀ Nat} (hd : d ∈ p.support) :
    d v ≤ p.degreeOf v := by
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun m : Fin n →₀ Nat => m v) hd

/-- **Individual-Degree Monomial Evaluation-Dimension Bound:**
Over every `[Field F]`, `evalDim F S p ≤ ∏ v ∈ S, (p.degreeOf v + 1)`. -/
theorem evalDim_le_prod_degreeOf_add_one (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    evalDim F S p ≤ ∏ v ∈ S, (p.degreeOf v + 1) := by
  classical
  let EType := (v : S) → Fin (p.degreeOf v.1 + 1)
  let coeffPoly (e : EType) : MvPolynomial (Fin n) F :=
    ∑ d ∈ p.support.filter (fun d => ∀ v : S, d v.1 = (e v).val),
      MvPolynomial.monomial (restrictOutside S d) (p.coeff d)
  let bucketOf (d : Fin n →₀ Nat) : EType := fun v =>
    ⟨min (d v.1) (p.degreeOf v.1), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hle : evalSubspace F S p ≤ Submodule.span F (Set.range coeffPoly) := by
    rw [evalSubspace, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    dsimp only
    have hsplit : partialEval S α p =
        ∑ e : EType, (∏ v : S, α v.1 ^ (e v).val) • coeffPoly e := by
      have hp_sum : partialEval S α p = ∑ d ∈ p.support,
          (∏ v ∈ S, α v ^ d v) • MvPolynomial.monomial (restrictOutside S d) (p.coeff d) := by
        rw [show partialEval S α p = partialEval S α (∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d))
          from congrArg _ p.as_sum, map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [partialEval_monomial, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial,
          smul_eq_mul, smul_eq_mul]
        congr 1
        ring
      rw [hp_sum]
      have hfib : (∑ d ∈ p.support,
          (∏ v ∈ S, α v ^ d v) • MvPolynomial.monomial (restrictOutside S d) (p.coeff d)) =
          ∑ e : EType, ∑ d ∈ p.support.filter (fun d => ∀ v : S, d v.1 = (e v).val),
            (∏ v : S, α v.1 ^ (e v).val) • MvPolynomial.monomial (restrictOutside S d) (p.coeff d) := by
        symm
        have hfw := Finset.sum_fiberwise_of_maps_to (s := p.support) (t := (Finset.univ : Finset EType))
          (g := bucketOf) (fun _ _ => Finset.mem_univ _)
          (fun d => (∏ v ∈ S, α v ^ d v) • MvPolynomial.monomial (restrictOutside S d) (p.coeff d))
        rw [← hfw]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hfilt : p.support.filter (fun d => ∀ v : S, d v.1 = (e v).val) =
            p.support.filter (fun d => bucketOf d = e) := by
          ext d
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hd, hall⟩
            refine ⟨hd, funext fun v => Fin.ext ?_⟩
            have hle_deg := coeff_supp_le_degreeOf p v.1 hd
            have hev_le : (e v).val ≤ p.degreeOf v.1 := by rw [← hall v]; exact hle_deg
            simp [bucketOf, hall v, Nat.min_eq_left hev_le]
          · rintro ⟨hd, heq⟩
            refine ⟨hd, fun v => ?_⟩
            have hle_deg := coeff_supp_le_degreeOf p v.1 hd
            have hmin := congrArg Fin.val (congrFun heq v)
            dsimp [bucketOf] at hmin
            rwa [Nat.min_eq_left hle_deg] at hmin
        rw [hfilt]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_mem : d ∈ p.support := (Finset.mem_filter.mp hd).1
        have heq_fn := (Finset.mem_filter.mp hd).2
        have he_eq : ∀ v : S, d v.1 = (e v).val := fun v => by
          have hle_deg := coeff_supp_le_degreeOf p v.1 hd_mem
          have hmin := congrArg Fin.val (congrFun heq_fn v)
          dsimp [bucketOf] at hmin
          rwa [Nat.min_eq_left hle_deg] at hmin
        have hprod : (∏ v : S, α v.1 ^ (e v).val) = ∏ v ∈ S, α v ^ d v := by
          rw [← Finset.prod_coe_sort S]
          exact Finset.prod_congr rfl fun v _ => by rw [he_eq v]
        rw [hprod]
      rw [hfib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.smul_sum]
    rw [hsplit]
    exact Submodule.sum_mem _ fun e _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  have hfin : Module.Finite F (Submodule.span F (Set.range coeffPoly)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range coeffPoly)
  unfold evalDim
  calc
    Module.finrank F (evalSubspace F S p)
        ≤ Module.finrank F ↥(Submodule.span F (Set.range coeffPoly)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card EType := finrank_range_le_card coeffPoly
    _ = ∏ v : S, (p.degreeOf v.1 + 1) := by simp [EType]
    _ = ∏ v ∈ S, (p.degreeOf v + 1) := Finset.prod_coe_sort S (fun v => p.degreeOf v + 1)

/-- Over any `[Fintype F]`, `evalDim F S p ≤ (Fintype.card F) ^ S.card`. -/
theorem evalDim_le_card_pow (F : Type) [Field F] [Fintype F] {n : Nat}
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    evalDim F S p ≤ (Fintype.card F) ^ S.card := by
  classical
  let f : (S → F) → MvPolynomial (Fin n) F := fun β =>
    partialEval S (fun v => if hv : v ∈ S then β ⟨v, hv⟩ else 0) p
  have hle : evalSubspace F S p ≤ Submodule.span F (Set.range f) := by
    rw [evalSubspace, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    dsimp only
    let β : S → F := fun v => α v.1
    have heq : partialEval S α p = f β := by
      have hcomp : partialEval S α = partialEval S (fun v => if hv : v ∈ S then β ⟨v, hv⟩ else 0) := by
        apply MvPolynomial.algHom_ext
        intro v
        by_cases hv : v ∈ S <;> simp [hv, β]
      exact congrArg (fun φ => φ p) hcomp
    rw [heq]
    exact Submodule.subset_span ⟨β, rfl⟩
  have hfin : Module.Finite F (Submodule.span F (Set.range f)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range f)
  unfold evalDim
  calc
    Module.finrank F (evalSubspace F S p)
        ≤ Module.finrank F ↥(Submodule.span F (Set.range f)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (S → F) := finrank_range_le_card f
    _ = (Fintype.card F) ^ S.card := by simp

end EvalDimBounds

/-! ## Section 3: Explicit Hard Polynomial `ks15HardPoly` & `InVNP` Witness -/

section HardPoly

/-- Index of selector variable `u_i` (`i : Fin (2 * n)`) inside `Fin (4 * n)`. -/
def uVar {n : Nat} (i : Fin (2 * n)) : Fin (4 * n) := ⟨i.val, by omega⟩

/-- Index of primary variable `x_i` (`i : Fin (2 * n)`) inside `Fin (4 * n)`. -/
def xVar {n : Nat} (i : Fin (2 * n)) : Fin (4 * n) := ⟨2 * n + i.val, by omega⟩

/-- `uVar` is injective. -/
theorem uVar_injective {n : Nat} : Function.Injective (uVar (n := n)) := fun _ _ h =>
  Fin.ext (by simpa [uVar] using congrArg (Fin.val : Fin (4 * n) → Nat) h)

/-- `xVar` is injective. -/
theorem xVar_injective {n : Nat} : Function.Injective (xVar (n := n)) := fun _ _ h => by
  have hv := congrArg Fin.val h
  dsimp [xVar] at hv
  exact Fin.ext (by omega)

/-- `uVar` and `xVar` are disjoint. -/
theorem uVar_ne_xVar {n : Nat} (i j : Fin (2 * n)) : uVar i ≠ xVar j := fun h => by
  have hv := congrArg Fin.val h
  dsimp [uVar, xVar] at hv
  omega

/-- Balanced size `min |A| |Aᶜ|` for `A : Finset (Fin (2 * n))`. -/
def mA (n : Nat) (A : Finset (Fin (2 * n))) : Nat :=
  min A.card (Finset.univ \ A).card

/-- `r`-th smallest element of `A` (`r < mA n A`). -/
def pA (n : Nat) (A : Finset (Fin (2 * n))) (r : Fin (mA n A)) : Fin (2 * n) :=
  A.orderEmbOfFin rfl ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩

/-- `r`-th smallest element of `Finset.univ \ A` (`r < mA n A`). -/
def qA (n : Nat) (A : Finset (Fin (2 * n))) (r : Fin (mA n A)) : Fin (2 * n) :=
  (Finset.univ \ A).orderEmbOfFin rfl ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩

/-- `pA n A` maps injectively into `A`. -/
theorem pA_mem {n : Nat} (A : Finset (Fin (2 * n))) (r : Fin (mA n A)) : pA n A r ∈ A :=
  Finset.orderEmbOfFin_mem A rfl _

/-- `qA n A` maps injectively into `Finset.univ \ A` (hence outside `A`). -/
theorem qA_not_mem {n : Nat} (A : Finset (Fin (2 * n))) (r : Fin (mA n A)) : qA n A r ∉ A :=
  (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ A) rfl _)).2

/-- `pA n A` is injective. -/
theorem pA_injective {n : Nat} (A : Finset (Fin (2 * n))) : Function.Injective (pA n A) :=
  fun _ _ h => Fin.ext (Fin.mk.inj ((A.orderEmbOfFin rfl).injective h))

/-- `qA n A` is injective. -/
theorem qA_injective {n : Nat} (A : Finset (Fin (2 * n))) : Function.Injective (qA n A) :=
  fun _ _ h => Fin.ext (Fin.mk.inj (((Finset.univ \ A).orderEmbOfFin rfl).injective h))

/-- Every `mA n A` is bounded by `n` (since `|A| + |Aᶜ| = 2 * n`). -/
theorem mA_le_n {n : Nat} (A : Finset (Fin (2 * n))) : mA n A ≤ n := by
  have hsum : A.card + (Finset.univ \ A).card = 2 * n := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : A.card ≤ 2 * n := by simpa using Finset.card_le_univ A
    omega
  unfold mA
  omega

/-- Slice polynomial `f_A(x) = ∏_{r < m_A} ∑_{e ≤ k} x_{p_A(r)}^e x_{q_A(r)}^e` over
`Fin (2 * n)`. -/
noncomputable def fA (F : Type) [CommSemiring F] (k n : Nat) (A : Finset (Fin (2 * n))) :
    MvPolynomial (Fin (2 * n)) F :=
  ∏ r : Fin (mA n A), ∑ e : Fin (k + 1),
    (MvPolynomial.X (pA n A r) * MvPolynomial.X (qA n A r)) ^ e.val

/-- Tuple expansion of `f_A` matching KS '15 Eq. (1):
`f_A(x) = ∑_{e : Fin m → Fin (k+1)} ∏_{r < m} x_{p_A(r)}^{e_r} x_{q_A(r)}^{e_r}`. -/
theorem fA_eq_sum_tuples (F : Type) [CommSemiring F] (k n : Nat) (A : Finset (Fin (2 * n))) :
    fA F k n A = ∑ e : Fin (mA n A) → Fin (k + 1),
      ∏ r : Fin (mA n A), MvPolynomial.X (pA n A r) ^ (e r).val *
        MvPolynomial.X (qA n A r) ^ (e r).val := by
  unfold fA
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.prod_congr rfl fun r _ => ?_
  exact mul_pow _ _ _

/-- Complete selector monomial `u_A · ∏_{i ∉ A} (1 - u_i)` isolating `A` under `{0, 1}`
substitution `u_i = ⟦i ∈ A⟧`. -/
noncomputable def uSelector (F : Type) [CommRing F] (n : Nat) (A : Finset (Fin (2 * n))) :
    MvPolynomial (Fin (4 * n)) F :=
  (∏ i ∈ A, MvPolynomial.X (uVar i)) *
    (∏ i ∈ Finset.univ \ A, (1 - MvPolynomial.X (uVar i)))

/-- **Explicit KS '15 Hard Polynomial `ks15HardPoly F k n` (`4 * n` variables):**
`g(u, x) = ∑_{A ⊆ [2n]} uSelector_A(u) · f_A(x)` (matching KS '15 Eq. (1) with full `{0, 1}`
indicator `uSelector` so `g_{u_A = 1} = f_A` holds literally for every `A`). -/
noncomputable def ks15HardPoly (F : Type) [CommRing F] (k n : Nat) :
    MvPolynomial (Fin (4 * n)) F :=
  ∑ A : Finset (Fin (2 * n)), uSelector F n A * MvPolynomial.rename xVar (fA F k n A)

/-- Algebra homomorphism substituting `u_i := 1` for `i ∈ A` and `u_i := 0` for `i ∉ A`, leaving
`x_0, ..., x_{2n-1}` intact as variables in `MvPolynomial (Fin (2 * n)) F`. -/
noncomputable def evalUAlgHom {F : Type} [CommRing F] {n : Nat}
    (A : Finset (Fin (2 * n))) :
    MvPolynomial (Fin (4 * n)) F →ₐ[F] MvPolynomial (Fin (2 * n)) F :=
  MvPolynomial.aeval fun v =>
    if h : v.val < 2 * n then
      if (⟨v.val, h⟩ : Fin (2 * n)) ∈ A then 1 else 0
    else
      MvPolynomial.X ⟨v.val - 2 * n, by omega⟩

/-- Action of `evalUAlgHom A` on a constant `MvPolynomial.C c`. -/
@[simp] theorem evalUAlgHom_C {F : Type} [CommRing F] {n : Nat}
    (A : Finset (Fin (2 * n))) (c : F) :
    evalUAlgHom A (MvPolynomial.C c : MvPolynomial (Fin (4 * n)) F) = MvPolynomial.C c := by
  simp [evalUAlgHom]

/-- Action of `evalUAlgHom A` on `uVar i`. -/
@[simp] theorem evalUAlgHom_uVar {F : Type} [CommRing F] {n : Nat}
    (A : Finset (Fin (2 * n))) (i : Fin (2 * n)) :
    evalUAlgHom A (MvPolynomial.X (uVar i) : MvPolynomial (Fin (4 * n)) F) =
      if i ∈ A then 1 else 0 := by
  simp [evalUAlgHom, uVar, i.isLt]

/-- Action of `evalUAlgHom A` on `xVar i`. -/
@[simp] theorem evalUAlgHom_xVar {F : Type} [CommRing F] {n : Nat}
    (A : Finset (Fin (2 * n))) (i : Fin (2 * n)) :
    evalUAlgHom A (MvPolynomial.X (xVar i) : MvPolynomial (Fin (4 * n)) F) =
      MvPolynomial.X i := by
  have hnot : ¬ (2 * n + i.val < 2 * n) := by omega
  simp [evalUAlgHom, xVar, hnot]

/-- Action of `evalUAlgHom A` on `MvPolynomial.rename xVar p`. -/
theorem evalUAlgHom_rename_xVar {F : Type} [CommRing F] {n : Nat}
    (A : Finset (Fin (2 * n))) (p : MvPolynomial (Fin (2 * n)) F) :
    evalUAlgHom A (MvPolynomial.rename xVar p) = p := by
  have hcomp : (evalUAlgHom A).comp (MvPolynomial.rename (R := F) xVar) =
      AlgHom.id F (MvPolynomial (Fin (2 * n)) F) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact congrArg (fun φ => φ p) hcomp

/-- Action of `evalUAlgHom A` on `uSelector F n B`: `1` if `B = A`, `0` if `B ≠ A`. -/
theorem evalUAlgHom_uSelector {F : Type} [CommRing F] {n : Nat}
    (A B : Finset (Fin (2 * n))) :
    evalUAlgHom A (uSelector F n B) = if B = A then 1 else 0 := by
  unfold uSelector
  rw [map_mul, map_prod, map_prod]
  by_cases hBA : B = A
  · subst hBA
    simp only [↓reduceIte]
    have h1 : (∏ i ∈ B, evalUAlgHom B (MvPolynomial.X (uVar i) : MvPolynomial (Fin (4 * n)) F)) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hi]
    have h2 : (∏ i ∈ Finset.univ \ B, evalUAlgHom B (1 - MvPolynomial.X (uVar i) : MvPolynomial (Fin (4 * n)) F)) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hni : i ∉ B := (Finset.mem_sdiff.mp hi).2
        simp [map_sub, map_one, hni]
    rw [h1, h2, mul_one]
  · simp only [hBA, ↓reduceIte]
    have hex : (∃ i ∈ B, i ∉ A) ∨ (∃ i ∈ A, i ∉ B) := by
      by_contra hnone
      push Not at hnone
      exact hBA (Finset.Subset.antisymm (fun i hi => hnone.1 i hi) (fun i hi => hnone.2 i hi))
    rcases hex with ⟨i, hiB, hiA⟩ | ⟨i, hiA, hiB⟩
    · have h0 : (∏ j ∈ B, evalUAlgHom A (MvPolynomial.X (uVar j) : MvPolynomial (Fin (4 * n)) F)) = 0 :=
        Finset.prod_eq_zero hiB (by simp [hiA])
      rw [h0, zero_mul]
    · have hi_sdiff : i ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiB⟩
      have h0 : (∏ j ∈ Finset.univ \ B,
          evalUAlgHom A (1 - MvPolynomial.X (uVar j) : MvPolynomial (Fin (4 * n)) F)) = 0 :=
        Finset.prod_eq_zero hi_sdiff (by simp [map_sub, map_one, hiA])
      rw [h0, mul_zero]

/-- **Exact Projection Identity (`evalUAlgHom_ks15HardPoly`):**
Over every commutative ring `F`, setting `u_i = 1` for `i ∈ A` and `u_i = 0` for `i ∉ A`
evaluates `ks15HardPoly F k n` to `fA F k n A`. -/
theorem evalUAlgHom_ks15HardPoly (F : Type) [CommRing F] (k n : Nat)
    (A : Finset (Fin (2 * n))) :
    evalUAlgHom A (ks15HardPoly F k n) = fA F k n A := by
  unfold ks15HardPoly
  rw [map_sum]
  rw [Finset.sum_eq_single A]
  · rw [map_mul, evalUAlgHom_uSelector]
    simp only [↓reduceIte, one_mul]
    exact evalUAlgHom_rename_xVar A (fA F k n A)
  · intro B _ hBA
    rw [map_mul, evalUAlgHom_uSelector]
    simp only [hBA, ↓reduceIte, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ A) hmem

/-- **STACS '15 Eq. (1) Selector Defect Witness (`stacs15_bare_uA_selector_fails`):**
Without the `∏_{i ∉ A} (1 - u_i)` factor, the bare sum `∑_{B} u_B · f_B(x)` evaluates under
`u_A = 1` at `n = 1, A = {0}` to `1 + fA ℚ k 1 {0} ≠ fA ℚ k 1 {0}` because `B = ∅` survives. -/
theorem stacs15_bare_uA_selector_fails (k : Nat) :
    let bareG : MvPolynomial (Fin 4) ℚ :=
      ∑ B : Finset (Fin 2), (∏ i ∈ B, MvPolynomial.X (uVar i)) * MvPolynomial.rename xVar (fA ℚ k 1 B)
    evalUAlgHom ({0} : Finset (Fin 2)) bareG ≠ fA ℚ k 1 {0} := by
  intro bareG heq
  have hsum : evalUAlgHom (n := 1) ({0} : Finset (Fin (2 * 1))) bareG = 1 + fA ℚ k 1 {0} := by
    dsimp only [bareG]
    rw [map_sum]
    have hterm : ∀ B : Finset (Fin 2),
        evalUAlgHom (n := 1) ({0} : Finset (Fin (2 * 1)))
          ((∏ i ∈ B, MvPolynomial.X (uVar (n := 1) i)) *
            MvPolynomial.rename (R := ℚ) (xVar (n := 1)) (fA ℚ k 1 B)) =
        if B ⊆ ({0} : Finset (Fin 2)) then fA ℚ k 1 B else 0 := by
      intro B
      rw [map_mul, map_prod, evalUAlgHom_rename_xVar]
      by_cases hsub : B ⊆ ({0} : Finset (Fin 2))
      · simp only [hsub, ↓reduceIte]
        have h1 : (∏ i ∈ B, evalUAlgHom (n := 1) ({0} : Finset (Fin (2 * 1)))
            (MvPolynomial.X (uVar (n := 1) i) : MvPolynomial (Fin (4 * 1)) ℚ)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            rw [evalUAlgHom_uVar]
            simp [hsub hi]
        rw [h1, one_mul]
      · simp only [hsub, ↓reduceIte]
        obtain ⟨i, hiB, hi0⟩ := Finset.not_subset.mp hsub
        have h0 : (∏ j ∈ B, evalUAlgHom (n := 1) ({0} : Finset (Fin (2 * 1)))
            (MvPolynomial.X (uVar (n := 1) j) : MvPolynomial (Fin (4 * 1)) ℚ)) = 0 :=
          Finset.prod_eq_zero hiB (by rw [evalUAlgHom_uVar]; simp [hi0])
        rw [h0, zero_mul]
    simp_rw [hterm]
    have hpow : ({∅, {0}} : Finset (Finset (Fin 2))) = ({0} : Finset (Fin 2)).powerset := by decide
    rw [← Finset.sum_filter, show (Finset.univ.filter fun B : Finset (Fin 2) => B ⊆ {0}) =
        ({0} : Finset (Fin 2)).powerset by ext B; simp, ← hpow]
    rw [Finset.sum_pair (by decide)]
    have hf0 : fA ℚ k 1 ∅ = 1 := by
      unfold fA
      have hm0 : mA 1 (∅ : Finset (Fin 2)) = 0 := by simp [mA]
      refine Finset.prod_eq_one fun r _ => ?_
      exact absurd (lt_of_lt_of_eq r.isLt hm0) (Nat.not_lt_zero _)
    rw [hf0]
  rw [hsum] at heq
  have h10 : (1 : MvPolynomial (Fin 2) ℚ) = 0 := by
    have := congrArg (fun p => p - fA ℚ k 1 {0}) heq
    simp at this
  have hev := congrArg (MvPolynomial.eval (fun _ => 0)) h10
  simp at hev

/-- Substituting `u_A = 1` into an affine linear form `ℓ : AffLinearForm F (4 * n)` produces an
affine linear form in `x_0, ..., x_{2n-1}` whose variable support is `xSupport ℓ`. -/
def restrictX {F : Type} [CommSemiring F] {n : Nat}
    (A : Finset (Fin (2 * n))) (ℓ : AffLinearForm F (4 * n)) : AffLinearForm F (2 * n) where
  const := ℓ.const + ∑ i ∈ A, ℓ.coeff (uVar i)
  coeff := fun i => ℓ.coeff (xVar i)

/-- The `x`-variable support of `ℓ : AffLinearForm F (4 * n)` (independent of `A`). -/
noncomputable def xSupport {F : Type} [Zero F] {n : Nat}
    (ℓ : AffLinearForm F (4 * n)) : Finset (Fin (2 * n)) := by
  classical
  exact Finset.univ.filter fun i : Fin (2 * n) => ℓ.coeff (xVar i) ≠ 0

/-- `varSupport` of `restrictX A ℓ` is literally `xSupport ℓ`, independent of `A`. -/
@[simp] theorem varSupport_restrictX {F : Type} [CommSemiring F] {n : Nat}
    (A : Finset (Fin (2 * n))) (ℓ : AffLinearForm F (4 * n)) :
    (restrictX A ℓ).varSupport = xSupport ℓ := by
  ext i
  rw [AffLinearForm.mem_varSupport]
  unfold xSupport
  simp [restrictX]

/-- `evalUAlgHom A` commutes with `AffLinearForm.toMvPoly` via `restrictX A`. -/
theorem evalUAlgHom_affLinearForm {F : Type} [CommRing F] {n : Nat}
    (A : Finset (Fin (2 * n))) (ℓ : AffLinearForm F (4 * n)) :
    evalUAlgHom A ℓ.toMvPoly = (restrictX A ℓ).toMvPoly := by
  unfold AffLinearForm.toMvPoly restrictX
  rw [map_add, evalUAlgHom_C, map_sum]
  have hsplit : (∑ v : Fin (4 * n), evalUAlgHom A (MvPolynomial.C (ℓ.coeff v) * MvPolynomial.X v)) =
      (∑ i : Fin (2 * n), evalUAlgHom A (MvPolynomial.C (ℓ.coeff (uVar i)) * MvPolynomial.X (uVar i))) +
      (∑ i : Fin (2 * n), evalUAlgHom A (MvPolynomial.C (ℓ.coeff (xVar i)) * MvPolynomial.X (xVar i))) := by
    let e : Fin (2 * n) ⊕ Fin (2 * n) ≃ Fin (4 * n) :=
      { toFun := Sum.elim uVar xVar
        invFun := fun v => if h : v.val < 2 * n then Sum.inl ⟨v.val, h⟩
          else Sum.inr ⟨v.val - 2 * n, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl i => simp [uVar, i.isLt]
          | inr i =>
              have hnot : ¬ (2 * n + i.val < 2 * n) := by omega
              simp [xVar, hnot]
        right_inv := fun v => by
          by_cases hv : v.val < 2 * n
          · simp [hv, uVar]
          · simp only [hv, ↓reduceDIte, Sum.elim_inr, xVar]
            apply Fin.ext; dsimp; omega }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
    rfl
  rw [hsplit]
  have hu : (∑ i : Fin (2 * n),
      evalUAlgHom A (MvPolynomial.C (ℓ.coeff (uVar i)) * MvPolynomial.X (uVar i))) =
      MvPolynomial.C (∑ i ∈ A, ℓ.coeff (uVar i)) := by
    rw [map_sum]
    have h1 : ∀ i : Fin (2 * n),
        (MvPolynomial.C (ℓ.coeff (uVar i)) : MvPolynomial (Fin (2 * n)) F) *
          evalUAlgHom A (MvPolynomial.X (uVar i) : MvPolynomial (Fin (4 * n)) F) =
        MvPolynomial.C (if i ∈ A then ℓ.coeff (uVar i) else 0) := by
      intro i
      rw [evalUAlgHom_uVar]
      split_ifs <;> simp
    simp_rw [map_mul, evalUAlgHom_C, h1]
    rw [← map_sum, ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun i : Fin (2 * n) => i ∈ A) = A by ext i; simp]
    exact map_sum MvPolynomial.C _ A
  have hx : (∑ i : Fin (2 * n),
      evalUAlgHom A (MvPolynomial.C (ℓ.coeff (xVar i)) * MvPolynomial.X (xVar i))) =
      ∑ i : Fin (2 * n), MvPolynomial.C (ℓ.coeff (xVar i)) * MvPolynomial.X i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, evalUAlgHom_C, evalUAlgHom_xVar]
  rw [hu, hx, ← add_assoc, ← map_add]

/-- Substituting `u_A = 1` into a product gate `P : List (AffLinearForm F (4 * n))`. -/
def evalUGate {F : Type} [CommSemiring F] {n : Nat}
    (A : Finset (Fin (2 * n))) (P : List (AffLinearForm F (4 * n))) : List (AffLinearForm F (2 * n)) :=
  P.map (restrictX A)

/-- `evalUAlgHom A (prodGatePoly P) = prodGatePoly (evalUGate A P)`. -/
theorem evalUAlgHom_prodGatePoly {F : Type} [CommRing F] {n : Nat}
    (A : Finset (Fin (2 * n))) (P : List (AffLinearForm F (4 * n))) :
    evalUAlgHom A (prodGatePoly P) = prodGatePoly (evalUGate A P) := by
  unfold prodGatePoly evalUGate
  rw [map_list_prod]
  have hmap : P.map (fun ℓ => evalUAlgHom A ℓ.toMvPoly) =
      (P.map (restrictX A)).map AffLinearForm.toMvPoly := by
    rw [List.map_map]
    exact List.map_congr_left fun ℓ _ => evalUAlgHom_affLinearForm A ℓ
  exact congrArg List.prod (by simpa [List.map_map] using hmap)

/-- `occCount` of `evalUGate A P` at `i : Fin (2 * n)` equals `occCount P (xVar i)`. -/
theorem occCount_evalUGate {F : Type} [CommSemiring F] {n : Nat}
    (A : Finset (Fin (2 * n))) (P : List (AffLinearForm F (4 * n))) (i : Fin (2 * n)) :
    occCount (evalUGate A P) i = occCount P (xVar i) := by
  classical
  unfold occCount evalUGate
  rw [List.countP_map]
  rfl

/-- `evalUGate A` preserves multi-`k`-icity onto `Fin (2 * n)`. -/
theorem isMultiKicGate_evalUGate {F : Type} [CommSemiring F] {n k : Nat}
    (A : Finset (Fin (2 * n))) {P : List (AffLinearForm F (4 * n))} (hP : IsMultiKicGate k P) :
    IsMultiKicGate k (evalUGate A P) := by
  intro i
  rw [occCount_evalUGate]
  exact hP (xVar i)

/-- **Valiant `PolyFamily` Packaging (`ks15PolyFamily R k`):**
Universal `R`-algebra evaluation functional computing `ks15HardPoly` at every `n : Nat`. -/
noncomputable def ks15PolyFamily (R : Type) [CommRing R] (k : Nat) : PolyFamily R where
  numVars n := 4 * n
  evalHom {_S} _ _ι n v :=
    ∑ A : Finset (Fin (2 * n)),
      (∏ i ∈ A, v (uVar i)) * (∏ i ∈ Finset.univ \ A, (1 - v (uVar i))) *
      (∏ r : Fin (mA n A), ∑ e : Fin (k + 1), (v (xVar (pA n A r)) * v (xVar (qA n A r))) ^ e.val)
  map_evalHom {_S _T} _ _ ι φ n v := by
    simp only [map_sum, map_mul, map_prod, map_sub, map_one, map_pow]

/-- At every `n : Nat`, `(ks15PolyFamily R k).evalHom MvPolynomial.C n MvPolynomial.X` agrees
identically with `ks15HardPoly R k n`. -/
theorem ks15PolyFamily_toMvPoly_eq (R : Type) [CommRing R] (k n : Nat) :
    (ks15PolyFamily R k).evalHom MvPolynomial.C n MvPolynomial.X = ks15HardPoly R k n := by
  dsimp only [ks15PolyFamily, ks15HardPoly, uSelector, fA]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [map_prod, map_sum, map_pow, map_mul, MvPolynomial.rename_X]
  rfl

/-! ### Constructive `AlgBuilder` Rank-DP Witness for `ks15PolyFamily ∈ InVNP` -/

private theorem foldl_max_le (d : Nat) (xs : List Nat) (h : ∀ y ∈ xs, y ≤ d) :
    xs.foldl max 0 ≤ d := by
  have hgen : ∀ (a : Nat), a ≤ d → xs.foldl max a ≤ d := by
    induction xs with
    | nil => intro a ha; exact ha
    | cons y ys ih =>
        intro a ha
        simp only [List.foldl_cons]
        exact ih (fun z hz => h z (List.mem_cons_of_mem y hz)) _ (max_le ha (h y List.mem_cons_self))
  exact hgen 0 (Nat.zero_le d)

private def countTruePrefix {M : Nat} (a : Fin M → Bool) (j : Nat) : Nat :=
  ((Finset.univ : Finset (Fin M)).filter fun i => i.val < j ∧ a i = true).card

private theorem countTruePrefix_zero {M : Nat} (a : Fin M → Bool) : countTruePrefix a 0 = 0 := by
  simp [countTruePrefix]

private theorem countTruePrefix_succ {M : Nat} (a : Fin M → Bool) {j : Nat} (hj : j < M) :
    countTruePrefix a (j + 1) = countTruePrefix a j + if a ⟨j, hj⟩ = true then 1 else 0 := by
  unfold countTruePrefix
  set s := (Finset.univ : Finset (Fin M)).filter fun i => i.val < j ∧ a i = true
  set s' := (Finset.univ : Finset (Fin M)).filter fun i => i.val < j + 1 ∧ a i = true
  have hnot : (⟨j, hj⟩ : Fin M) ∉ s := by simp [s]
  by_cases ha : a ⟨j, hj⟩ = true
  · have heq : s' = insert ⟨j, hj⟩ s := by
      ext i
      simp only [s', s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hai⟩
        by_cases hij : i.val = j
        · exact Or.inl (Fin.ext hij)
        · exact Or.inr ⟨by omega, hai⟩
      · rintro (rfl | ⟨hlt, hai⟩)
        · exact ⟨by simp, ha⟩
        · exact ⟨by omega, hai⟩
    rw [heq, Finset.card_insert_of_notMem hnot]
    simp only [ha, ↓reduceIte]
  · have heq : s' = s := by
      ext i
      simp only [s', s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hai⟩
        have hne : i.val ≠ j := fun h => ha (by have : i = ⟨j, hj⟩ := Fin.ext h; rwa [← this])
        exact ⟨by omega, hai⟩
      · rintro ⟨hlt, hai⟩
        exact ⟨by omega, hai⟩
    rw [heq]
    simp only [ha, Bool.false_eq_true, ↓reduceIte, add_zero]

private theorem orderEmbOfFin_eq_iff_countTruePrefix {M n : Nat} (a : Fin M → Bool)
    (hA : ((Finset.univ : Finset (Fin M)).filter fun i => a i = true).card = n)
    (r : Fin n) (j : Fin M) :
    ((Finset.univ : Finset (Fin M)).filter fun i => a i = true).orderEmbOfFin hA r = j ↔
      a j = true ∧ countTruePrefix a j.val = r.val := by
  set A := (Finset.univ : Finset (Fin M)).filter fun i => a i = true
  let emb := A.orderEmbOfFin hA
  have hcount_emb : ∀ t : Fin n, countTruePrefix a (emb t).val = t.val := by
    intro t
    have hbij : (Finset.univ.filter fun s : Fin n => s < t).image emb =
        (Finset.univ : Finset (Fin M)).filter fun i => i.val < (emb t).val ∧ a i = true := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hst, rfl⟩
        exact ⟨emb.strictMono hst, (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem A hA s)).2⟩
      · rintro ⟨hlt, hai⟩
        have hmemR : i ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
        obtain ⟨s, rfl⟩ := hmemR
        exact ⟨s, emb.lt_iff_lt.mp hlt, rfl⟩
    unfold countTruePrefix
    rw [← hbij, Finset.card_image_of_injective _ emb.injective]
    have heq : (Finset.univ.filter fun s : Fin n => s < t) =
        (Finset.range t.val).attach.image fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) t.isLt⟩ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hst => ⟨s.val, hst, Fin.ext rfl⟩, fun ⟨_, hxt, hs⟩ => hs ▸ hxt⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  constructor
  · rintro rfl
    exact ⟨(Finset.mem_filter.mp (Finset.orderEmbOfFin_mem A hA r)).2, hcount_emb r⟩
  · rintro ⟨haj, hcnt⟩
    have hmemR : j ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩
    obtain ⟨t, rfl⟩ := hmemR
    rw [Fin.ext ((hcount_emb t).symm.trans hcnt)]

private def emitRow {R : Type} {N m : Nat} (b : AlgBuilder R N)
    (f : AlgBuilder R N → Fin m → AlgBuilder R N × Nat) : AlgBuilder R N × (Fin m → Nat) :=
  go m (le_refl m) b (fun _ => 0)
where
  go : (k : Nat) → k ≤ m → AlgBuilder R N → (Fin m → Nat) → AlgBuilder R N × (Fin m → Nat)
    | 0, _, b, ws => (b, ws)
    | k + 1, hk, b, ws =>
        let (b₁, ws₁) := go k (by omega) b ws
        let idx : Fin m := ⟨k, hk⟩
        let (b₂, w) := f b₁ idx
        (b₂, fun i => if i = idx then w else ws₁ i)

private theorem emitRow_spec {R S : Type} [CommRing R] [CommRing S] {N m : Nat}
    (b₀ : AlgBuilder R N) (f : AlgBuilder R N → Fin m → AlgBuilder R N × Nat)
    (Gstep Dstep : Nat) (val : Fin m → S) (ι : R →+* S) (x : Fin N → S)
    (hf : ∀ (b : AlgBuilder R N) (i : Fin m), b₀.IsPrefix b →
      b.IsPrefix (f b i).1 ∧
      (f b i).1.gates.length ≤ b.gates.length + Gstep ∧
      (f b i).2 < (f b i).1.gates.length ∧
      (f b i).1.evalWire ι x (f b i).2 = val i ∧
      (f b i).1.wireDeg (f b i).2 ≤ Dstep) :
    b₀.IsPrefix (emitRow b₀ f).1 ∧
    (emitRow b₀ f).1.gates.length ≤ b₀.gates.length + m * Gstep ∧
    (∀ i : Fin m, (emitRow b₀ f).2 i < (emitRow b₀ f).1.gates.length ∧
      (emitRow b₀ f).1.evalWire ι x ((emitRow b₀ f).2 i) = val i ∧
      (emitRow b₀ f).1.wireDeg ((emitRow b₀ f).2 i) ≤ Dstep) := by
  have hgo : ∀ (k : Nat) (hk : k ≤ m),
      let res := emitRow.go f k hk b₀ (fun _ => 0)
      b₀.IsPrefix res.1 ∧
      res.1.gates.length ≤ b₀.gates.length + k * Gstep ∧
      (∀ i : Fin m, i.val < k →
        res.2 i < res.1.gates.length ∧
        res.1.evalWire ι x (res.2 i) = val i ∧
        res.1.wireDeg (res.2 i) ≤ Dstep) := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact ⟨AlgBuilder.IsPrefix.refl b₀, by simp [emitRow.go], fun i hi => by omega⟩
    | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        set res₁ := emitRow.go f k (by omega) b₀ (fun _ => 0)
        let idx : Fin m := ⟨k, hk⟩
        have hstep := hf res₁.1 idx hprev.1
        have hgo_eq : emitRow.go f (k + 1) hk b₀ (fun _ => 0) =
            let (b₂, w) := f res₁.1 idx
            (b₂, fun i => if i = idx then w else res₁.2 i) := rfl
        rw [hgo_eq]
        dsimp only
        refine ⟨hprev.1.trans hstep.1, ?_, fun i hi => ?_⟩
        · have h1 := hprev.2.1
          have h2 := hstep.2.1
          rw [Nat.succ_mul]
          omega
        · by_cases heq : i = idx
          · subst heq
            simp only [↓reduceIte]
            exact ⟨hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2⟩
          · have hlt : i.val < k := by
              have hne : i.val ≠ k := fun h => heq (Fin.ext h)
              omega
            have hpi := hprev.2.2 i hlt
            simp only [heq, ↓reduceIte]
            exact ⟨lt_of_lt_of_le hpi.1 hstep.1.length_le,
              (hstep.1.evalWire_eq hpi.1 ι x).trans hpi.2.1,
              (hstep.1.wireDeg_eq hpi.1).trans_le hpi.2.2⟩
  have hfull := hgo m (le_refl m)
  exact ⟨hfull.1, hfull.2.1, fun i => hfull.2.2 i i.isLt⟩

private def buildRankDP {R : Type} {N M n : Nat} (b₀ : AlgBuilder R N)
    (aW oneSubAW : Fin M → Nat) :
    (j : Nat) → j ≤ M →
      AlgBuilder R N × (Fin (n + 1) → Nat) × (Fin M → Fin n → Nat)
  | 0, _ => (b₀, fun r => if r.val = 0 then 1 else 0, fun _ _ => 0)
  | j + 1, hj =>
      let (b₁, dp, isR) := buildRankDP b₀ aW oneSubAW j (by omega)
      let jj : Fin M := ⟨j, hj⟩
      let (b₂, rankRow) := emitRow b₁ fun b r => b.emitMul (aW jj) (dp ⟨r.val, by omega⟩)
      let (b₃, nextDP) := emitRow b₂ fun b r =>
        if hr : r.val = 0 then
          b.emitMul (oneSubAW jj) (dp 0)
        else
          let s1 := b.emitMul (aW jj) (dp ⟨r.val - 1, by omega⟩)
          let s2 := s1.1.emitMul (oneSubAW jj) (dp r)
          s2.1.emitAdd s1.2 s2.2
      (b₃, nextDP, fun i r => if i = jj then rankRow r else isR i r)

private theorem buildRankDP_spec {R S : Type} [CommRing R] [CommRing S] {N M n : Nat}
    {b₀ : AlgBuilder R N} (hs₀ : b₀.Seeded) (aW oneSubAW : Fin M → Nat)
    (a : Fin M → Bool) (ι : R →+* S) (x : Fin N → S)
    (haW : ∀ i : Fin M, aW i < b₀.gates.length ∧
      b₀.evalWire ι x (aW i) = (if a i then 1 else 0) ∧ b₀.wireDeg (aW i) ≤ 1)
    (h1aW : ∀ i : Fin M, oneSubAW i < b₀.gates.length ∧
      b₀.evalWire ι x (oneSubAW i) = (if a i then 0 else 1) ∧ b₀.wireDeg (oneSubAW i) ≤ 1) :
    ∀ (j : Nat) (hj : j ≤ M),
      let res := buildRankDP b₀ aW oneSubAW j hj
      b₀.IsPrefix res.1 ∧
      res.1.gates.length ≤ b₀.gates.length + j * (4 * n + 3) ∧
      (∀ r : Fin (n + 1),
        res.2.1 r < res.1.gates.length ∧
        res.1.evalWire ι x (res.2.1 r) = (if countTruePrefix a j = r.val then 1 else 0) ∧
        res.1.wireDeg (res.2.1 r) ≤ j) ∧
      (∀ (i : Fin M) (r : Fin n), i.val < j →
        res.2.2 i r < res.1.gates.length ∧
        res.1.evalWire ι x (res.2.2 i r) =
          (if a i = true ∧ countTruePrefix a i.val = r.val then 1 else 0) ∧
        res.1.wireDeg (res.2.2 i r) ≤ j)
  | 0, _ => by
      have hb := hs₀.base_wires ι x
      refine ⟨AlgBuilder.IsPrefix.refl b₀, by simp [buildRankDP], fun r => ?_, fun i _ hi => by omega⟩
      dsimp only [buildRankDP]
      by_cases hr : r.val = 0
      · simp only [hr, ↓reduceIte, countTruePrefix_zero]
        exact ⟨by omega, hb.2.2.1, by rw [hb.2.2.2.2.2.1]⟩
      · have hne : ¬ (countTruePrefix a 0 = r.val) := by rw [countTruePrefix_zero]; omega
        simp only [hr, hne, ↓reduceIte]
        exact ⟨by omega, hb.2.1, by rw [hb.2.2.2.2.1]⟩
  | j + 1, hj => by
      have ih := buildRankDP_spec (n := n) hs₀ aW oneSubAW a ι x haW h1aW j (by omega)
      set res₁ := buildRankDP b₀ aW oneSubAW j (by omega)
      let jj : Fin M := ⟨j, hj⟩
      have hrow := emitRow_spec res₁.1 (fun b (r : Fin n) => b.emitMul (aW jj) (res₁.2.1 ⟨r.val, by omega⟩))
        1 (j + 1) (fun r => if a jj = true ∧ countTruePrefix a j = r.val then 1 else 0) ι x
        (fun b r hpre => by
          have hm := b.emitMul_spec (aW jj) (res₁.2.1 ⟨r.val, by omega⟩) ι x
          have hpre0 : b₀.IsPrefix b := ih.1.trans hpre
          have ha := haW jj
          have hdp := ih.2.2.1 ⟨r.val, by omega⟩
          refine ⟨hm.1, by rw [hm.2.1], hm.2.2.1, ?_, ?_⟩
          · rw [hm.2.2.2.1, hpre0.evalWire_eq ha.1, ha.2.1, hpre.evalWire_eq hdp.1, hdp.2.1]
            by_cases h1 : a jj = true <;> by_cases h2 : countTruePrefix a j = r.val <;> simp [h1, h2]
          · rw [hm.2.2.2.2, hpre0.wireDeg_eq ha.1, hpre.wireDeg_eq hdp.1]
            have := ha.2.2; have := hdp.2.2; omega)
      set res₂ := emitRow res₁.1 fun b (r : Fin n) => b.emitMul (aW jj) (res₁.2.1 ⟨r.val, by omega⟩)
      have hnext := emitRow_spec res₂.1
        (fun b (r : Fin (n + 1)) =>
          if hr : r.val = 0 then b.emitMul (oneSubAW jj) (res₁.2.1 0)
          else
            let s1 := b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)
            let s2 := s1.1.emitMul (oneSubAW jj) (res₁.2.1 r)
            s2.1.emitAdd s1.2 s2.2)
        3 (j + 1) (fun r => if countTruePrefix a (j + 1) = r.val then 1 else 0) ι x
        (fun b r hpre => by
          have hpre1 : res₁.1.IsPrefix b := hrow.1.trans hpre
          have hpre0 : b₀.IsPrefix b := ih.1.trans hpre1
          have hcnt := countTruePrefix_succ a hj
          by_cases hr : r.val = 0
          · simp only [hr, ↓reduceDIte]
            have hm := b.emitMul_spec (oneSubAW jj) (res₁.2.1 0) ι x
            have h1a := h1aW jj; have hdp0 := ih.2.2.1 0
            refine ⟨hm.1, by rw [hm.2.1]; omega, hm.2.2.1, ?_, ?_⟩
            · rw [hm.2.2.2.1, hpre0.evalWire_eq h1a.1, h1a.2.1, hpre1.evalWire_eq hdp0.1,
                hdp0.2.1, hcnt]
              change (if a jj = true then (0 : S) else 1) *
                (if countTruePrefix a j = 0 then 1 else 0) = _
              by_cases ha : a jj = true <;> by_cases hc : countTruePrefix a j = 0 <;> simp [ha, hc, jj]
            · rw [hm.2.2.2.2, hpre0.wireDeg_eq h1a.1, hpre1.wireDeg_eq hdp0.1]
              have := h1a.2.2; have := hdp0.2.2; omega
          · simp only [hr, ↓reduceDIte]
            have s1 := b.emitMul_spec (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩) ι x
            have s2 := (b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)).1.emitMul_spec
              (oneSubAW jj) (res₁.2.1 r) ι x
            have s3 := ((b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)).1.emitMul
              (oneSubAW jj) (res₁.2.1 r)).1.emitAdd_spec
              (b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)).2
              ((b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)).1.emitMul
                (oneSubAW jj) (res₁.2.1 r)).2 ι x
            have ha := haW jj; have h1a := h1aW jj
            have hdp_m := ih.2.2.1 ⟨r.val - 1, by omega⟩; have hdp_r := ih.2.2.1 r
            refine ⟨s1.1.trans (s2.1.trans s3.1), by rw [s3.2.1, s2.2.1, s1.2.1], s3.2.2.1, ?_, ?_⟩
            · rw [s3.2.2.2.1, s2.1.evalWire_eq s1.2.2.1, s1.2.2.2.1, s2.2.2.2.1,
                hpre0.evalWire_eq ha.1, ha.2.1, hpre1.evalWire_eq hdp_m.1, hdp_m.2.1,
                (hpre0.trans s1.1).evalWire_eq h1a.1, h1a.2.1,
                (hpre1.trans s1.1).evalWire_eq hdp_r.1, hdp_r.2.1, hcnt]
              by_cases hc1 : a jj = true
              · have hiff : countTruePrefix a j + 1 = r.val ↔ countTruePrefix a j = r.val - 1 := by omega
                have hr1 : r.val - 1 + 1 = r.val := by omega
                by_cases hc2 : countTruePrefix a j = r.val - 1 <;> simp [hc1, hc2, hiff, hr1, jj]
              · by_cases hc2 : countTruePrefix a j = r.val <;> simp [hc1, hc2, jj]
            · rw [s3.2.2.2.2, s2.1.wireDeg_eq s1.2.2.1, s1.2.2.2.2, s2.2.2.2.2,
                hpre0.wireDeg_eq ha.1, hpre1.wireDeg_eq hdp_m.1,
                (hpre0.trans s1.1).wireDeg_eq h1a.1, (hpre1.trans s1.1).wireDeg_eq hdp_r.1]
              have := ha.2.2; have := h1a.2.2; have := hdp_m.2.2; have := hdp_r.2.2; omega)
      have hrec_eq : buildRankDP b₀ aW oneSubAW (j + 1) hj =
          let (b₃, nextDP) := emitRow res₂.1 fun b (r : Fin (n + 1)) =>
            if hr : r.val = 0 then b.emitMul (oneSubAW jj) (res₁.2.1 0)
            else
              let s1 := b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)
              let s2 := s1.1.emitMul (oneSubAW jj) (res₁.2.1 r)
              s2.1.emitAdd s1.2 s2.2
          (b₃, nextDP, fun i r => if i = jj then res₂.2 r else res₁.2.2 i r) := rfl
      rw [hrec_eq]
      dsimp only
      refine ⟨ih.1.trans (hrow.1.trans hnext.1), ?_, hnext.2.2, fun i r hi => ?_⟩
      · have h1 := ih.2.1; have h2 := hrow.2.1; have h3 := hnext.2.1
        calc (emitRow res₂.1 _).1.gates.length
            ≤ res₂.1.gates.length + (n + 1) * 3 := h3
          _ ≤ (res₁.1.gates.length + n * 1) + (n + 1) * 3 := by omega
          _ ≤ (b₀.gates.length + j * (4 * n + 3)) + n + (n + 1) * 3 := by omega
          _ = b₀.gates.length + (j + 1) * (4 * n + 3) := by ring
      · by_cases hij : i = jj
        · subst hij
          simp only [↓reduceIte]
          have hri := hrow.2.2 r
          exact ⟨lt_of_lt_of_le hri.1 hnext.1.length_le,
            (hnext.1.evalWire_eq hri.1 ι x).trans hri.2.1,
            (hnext.1.wireDeg_eq hri.1).trans_le hri.2.2⟩
        · have hlt : i.val < j := by
            have hne : i.val ≠ j := fun h => hij (Fin.ext h)
            omega
          have hpi := ih.2.2.2 i r hlt
          have hpre13 := hrow.1.trans hnext.1
          simp only [hij, ↓reduceIte]
          exact ⟨lt_of_lt_of_le hpi.1 hpre13.length_le,
            (hpre13.evalWire_eq hpi.1 ι x).trans hpi.2.1,
            (hpre13.wireDeg_eq hpi.1).trans_le (hpi.2.2.trans (by omega))⟩

private def emitNatPow {R : Type} {N : Nat} (b : AlgBuilder R N) (w : Nat) : Nat → AlgBuilder R N × Nat
  | 0 => (b, 1)
  | d + 1 =>
      let s := emitNatPow b w d
      s.1.emitMul w s.2

private theorem emitNatPow_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    {b : AlgBuilder R N} (hs : b.Seeded) {w : Nat} (hw : w < b.gates.length)
    (ι : R →+* S) (x : Fin N → S) :
    ∀ d : Nat,
      b.IsPrefix (emitNatPow b w d).1 ∧
      (emitNatPow b w d).1.gates.length = b.gates.length + d ∧
      (emitNatPow b w d).2 < (emitNatPow b w d).1.gates.length ∧
      (emitNatPow b w d).1.evalWire ι x (emitNatPow b w d).2 = (b.evalWire ι x w) ^ d ∧
      (emitNatPow b w d).1.wireDeg (emitNatPow b w d).2 ≤ d * b.wireDeg w
  | 0 => by
      have hb := hs.base_wires ι x
      dsimp only [emitNatPow]
      refine ⟨AlgBuilder.IsPrefix.refl b, rfl, by omega, ?_, ?_⟩
      · rw [hb.2.2.1, pow_zero]
      · rw [hb.2.2.2.2.2.1]; simp
  | d + 1 => by
      have ih := emitNatPow_spec hs hw ι x d
      have hm := (emitNatPow b w d).1.emitMul_spec w (emitNatPow b w d).2 ι x
      dsimp only [emitNatPow]
      refine ⟨ih.1.trans hm.1, by rw [hm.2.1, ih.2.1]; ring, hm.2.2.1, ?_, ?_⟩
      · rw [hm.2.2.2.1, ih.1.evalWire_eq hw ι x, ih.2.2.2.1, pow_succ']
      · rw [hm.2.2.2.2, ih.1.wireDeg_eq hw, Nat.succ_mul]
        have := ih.2.2.2.2
        omega

private def buildFactorPoly {R : Type} {N : Nat} (b : AlgBuilder R N) (w : Nat) (k : Nat) :
    AlgBuilder R N × Nat :=
  let (b₁, powWires) := emitRow b fun b' (e : Fin (k + 1)) => emitNatPow b' w e.val
  b₁.emitSum ((List.finRange (k + 1)).map powWires)

private theorem buildFactorPoly_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    {b : AlgBuilder R N} (hs : b.Seeded) {w : Nat} (hw : w < b.gates.length)
    (k : Nat) (ι : R →+* S) (x : Fin N → S) :
    b.IsPrefix (buildFactorPoly b w k).1 ∧
    (buildFactorPoly b w k).1.gates.length ≤ b.gates.length + (k + 1) * (k + 1) ∧
    (buildFactorPoly b w k).2 < (buildFactorPoly b w k).1.gates.length ∧
    (buildFactorPoly b w k).1.evalWire ι x (buildFactorPoly b w k).2 =
      ∑ e : Fin (k + 1), (b.evalWire ι x w) ^ e.val ∧
    (buildFactorPoly b w k).1.wireDeg (buildFactorPoly b w k).2 ≤ k * b.wireDeg w := by
  have hrow := emitRow_spec b (fun b' (e : Fin (k + 1)) => emitNatPow b' w e.val) k
    (k * b.wireDeg w) (fun e => (b.evalWire ι x w) ^ e.val) ι x
    (fun b' e hpre => by
      have hspec := emitNatPow_spec (hs.mono hpre) (lt_of_lt_of_le hw hpre.length_le) ι x e.val
      refine ⟨hspec.1, by have := hspec.2.1; omega, hspec.2.2.1, ?_, ?_⟩
      · rw [hspec.2.2.2.1, hpre.evalWire_eq hw]
      · exact hspec.2.2.2.2.trans (by
          rw [hpre.wireDeg_eq hw]
          exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp e.isLt)))
  set r1 := emitRow b fun b' (e : Fin (k + 1)) => emitNatPow b' w e.val
  have hsum := AlgBuilder.emitSum_spec ((List.finRange (k + 1)).map r1.2) (hs.mono hrow.1)
    (fun idx hidx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hidx
      exact (hrow.2.2 e).1)
    ι x
  dsimp only [buildFactorPoly]
  refine ⟨hrow.1.trans hsum.1, ?_, hsum.2.2.1, ?_, ?_⟩
  · rw [hsum.2.1]
    simp only [List.length_map, List.length_finRange]
    have h1 := hrow.2.1
    linarith [show (k + 1) * k + (k + 1) = (k + 1) * (k + 1) by ring]
  · rw [hsum.2.2.2.1, List.map_map]
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun e _ => (hrow.2.2 e).2.1
  · exact hsum.2.2.2.2 _ fun w' hw' => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw'
      exact (hrow.2.2 e).2.2

private theorem orderEmbOfFin_congr {α : Type} [LinearOrder α]
    {s t : Finset α} (hst : s = t) (i : Fin s.card) (j : Fin t.card) (hij : i.val = j.val) :
    s.orderEmbOfFin rfl i = t.orderEmbOfFin rfl j := by
  subst hst
  have hij' : i = j := Fin.ext hij
  subst hij'
  rfl

private def buildSingleFactor {R : Type} {N M n : Nat} (b : AlgBuilder R N)
    (xW : Fin M → Nat) (isRIn isROut : Fin M → Fin n → Nat) (k : Nat) (r : Fin n) :
    AlgBuilder R N × Nat :=
  let (ba, pTerms) := emitRow b fun b' (i : Fin M) => b'.emitMul (isRIn i r) (xW i)
  let (bb, pW) := ba.emitSum ((List.finRange M).map pTerms)
  let (bc, qTerms) := emitRow bb fun b' (i : Fin M) => b'.emitMul (isROut i r) (xW i)
  let (bd, qW) := bc.emitSum ((List.finRange M).map qTerms)
  let (be, pqW) := bd.emitMul pW qW
  buildFactorPoly be pqW k

private theorem buildSingleFactor_spec {R S : Type} [CommRing R] [CommRing S] {N n : Nat}
    {b₀ b_dp : AlgBuilder R N} (hs₀ : b₀.Seeded) (hb0 : b₀.IsPrefix b_dp)
    (xW : Fin (2 * n) → Nat) (isRIn isROut : Fin (2 * n) → Fin n → Nat)
    (v : Fin (4 * n) → S) (e : PNP.FiniteSearch.Assignment (2 * n)) (k : Nat) (r : Fin n)
    (ι : R →+* S) (xInp : Fin N → S)
    (hxW : ∀ i : Fin (2 * n), xW i < b_dp.gates.length ∧
      b_dp.evalWire ι xInp (xW i) = v (xVar i) ∧ b_dp.wireDeg (xW i) ≤ 1)
    (hIn : ∀ i : Fin (2 * n), isRIn i r < b_dp.gates.length ∧
      b_dp.evalWire ι xInp (isRIn i r) =
        (if e i = true ∧ countTruePrefix e i.val = r.val then 1 else 0) ∧
      b_dp.wireDeg (isRIn i r) ≤ 2 * n)
    (hOut : ∀ i : Fin (2 * n), isROut i r < b_dp.gates.length ∧
      b_dp.evalWire ι xInp (isROut i r) =
        (if (!e i) = true ∧ countTruePrefix (fun t => !e t) i.val = r.val then 1 else 0) ∧
      b_dp.wireDeg (isROut i r) ≤ 2 * n) :
    let A := Finset.univ.filter fun i : Fin (2 * n) => e i = true
    let facVal := if hr : r.val < mA n A then
      ∑ d : Fin (k + 1), (v (xVar (pA n A ⟨r.val, hr⟩)) * v (xVar (qA n A ⟨r.val, hr⟩))) ^ d.val
      else 1
    b_dp.IsPrefix (buildSingleFactor b_dp xW isRIn isROut k r).1 ∧
    (buildSingleFactor b_dp xW isRIn isROut k r).1.gates.length ≤
      b_dp.gates.length + (8 * n + (k + 1) * (k + 1) + 1) ∧
    (buildSingleFactor b_dp xW isRIn isROut k r).2 <
      (buildSingleFactor b_dp xW isRIn isROut k r).1.gates.length ∧
    (buildSingleFactor b_dp xW isRIn isROut k r).1.evalWire ι xInp
      (buildSingleFactor b_dp xW isRIn isROut k r).2 = facVal ∧
    (buildSingleFactor b_dp xW isRIn isROut k r).1.wireDeg
      (buildSingleFactor b_dp xW isRIn isROut k r).2 ≤ k * (4 * n + 2) := by
  intro A facVal
  have hpTerms := emitRow_spec b_dp (fun b' (i : Fin (2 * n)) => b'.emitMul (isRIn i r) (xW i))
    1 (2 * n + 1) (fun i => (if e i = true ∧ countTruePrefix e i.val = r.val then 1 else 0) * v (xVar i))
    ι xInp (fun b' i hpb => by
      have hm := b'.emitMul_spec (isRIn i r) (xW i) ι xInp
      have hin := hIn i; have hx := hxW i
      refine ⟨hm.1, by rw [hm.2.1], hm.2.2.1, ?_, ?_⟩
      · rw [hm.2.2.2.1, hpb.evalWire_eq hin.1, hpb.evalWire_eq hx.1, hin.2.1, hx.2.1]
      · rw [hm.2.2.2.2, hpb.wireDeg_eq hin.1, hpb.wireDeg_eq hx.1]
        have := hin.2.2; have := hx.2.2; omega)
  set ra := emitRow b_dp fun b' (i : Fin (2 * n)) => b'.emitMul (isRIn i r) (xW i)
  have hpSum := AlgBuilder.emitSum_spec ((List.finRange (2 * n)).map ra.2)
    (hs₀.mono (hb0.trans hpTerms.1)) (fun w hw => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact (hpTerms.2.2 i).1) ι xInp
  set rb := ra.1.emitSum ((List.finRange (2 * n)).map ra.2)
  have hpre_rb : b_dp.IsPrefix rb.1 := hpTerms.1.trans hpSum.1
  have hqTerms := emitRow_spec rb.1 (fun b' (i : Fin (2 * n)) => b'.emitMul (isROut i r) (xW i))
    1 (2 * n + 1)
    (fun i => (if (!e i) = true ∧ countTruePrefix (fun t => !e t) i.val = r.val then 1 else 0) * v (xVar i))
    ι xInp (fun b' i hqb => by
      have hm := b'.emitMul_spec (isROut i r) (xW i) ι xInp
      have hout := hOut i; have hx := hxW i
      refine ⟨hm.1, by rw [hm.2.1], hm.2.2.1, ?_, ?_⟩
      · rw [hm.2.2.2.1, (hpre_rb.trans hqb).evalWire_eq hout.1, (hpre_rb.trans hqb).evalWire_eq hx.1,
          hout.2.1, hx.2.1]
      · rw [hm.2.2.2.2, (hpre_rb.trans hqb).wireDeg_eq hout.1, (hpre_rb.trans hqb).wireDeg_eq hx.1]
        have := hout.2.2; have := hx.2.2; omega)
  set rc := emitRow rb.1 fun b' (i : Fin (2 * n)) => b'.emitMul (isROut i r) (xW i)
  have hqSum := AlgBuilder.emitSum_spec ((List.finRange (2 * n)).map rc.2)
    (hs₀.mono (hb0.trans (hpre_rb.trans hqTerms.1))) (fun w hw => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact (hqTerms.2.2 i).1) ι xInp
  set rd := rc.1.emitSum ((List.finRange (2 * n)).map rc.2)
  have hm := rd.1.emitMul_spec rb.2 rd.2 ι xInp
  set re := rd.1.emitMul rb.2 rd.2
  have hfacP := buildFactorPoly_spec (hs₀.mono (hb0.trans (hpre_rb.trans (hqTerms.1.trans (hqSum.1.trans hm.1)))))
    hm.2.2.1 k ι xInp
  have hres : buildSingleFactor b_dp xW isRIn isROut k r = buildFactorPoly re.1 re.2 k := rfl
  rw [hres]
  refine ⟨hpre_rb.trans (hqTerms.1.trans (hqSum.1.trans (hm.1.trans hfacP.1))), ?_, hfacP.2.2.1, ?_, ?_⟩
  · have h1 := hpTerms.2.1; have h2 := hpSum.2.1; have h3 := hqTerms.2.1
    have h4 := hqSum.2.1; have h5 := hm.2.1; have h6 := hfacP.2.1
    simp only [List.length_map, List.length_finRange] at h2 h4
    omega
  · rw [hfacP.2.2.2.1, hm.2.2.2.1, (hqTerms.1.trans hqSum.1).evalWire_eq hpSum.2.2.1,
      hpSum.2.2.2.1, hqSum.2.2.2.1, List.map_map, List.map_map]
    let notA := Finset.univ.filter fun i : Fin (2 * n) => (!e i) = true
    have hnotA_eq : notA = Finset.univ \ A := by ext i; simp [notA, A]
    have hp_eval : (((List.finRange (2 * n)).map (ra.1.evalWire ι xInp ∘ ra.2)).sum) =
        if hrA : r.val < A.card then v (xVar (A.orderEmbOfFin rfl ⟨r.val, hrA⟩)) else 0 := by
      simp only [Function.comp_def]
      rw [← Fin.sum_univ_def]
      have hcongr : (∑ i : Fin (2 * n), ra.1.evalWire ι xInp (ra.2 i)) =
          ∑ i : Fin (2 * n), if e i = true ∧ countTruePrefix e i.val = r.val then v (xVar i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hpTerms.2.2 i).2.1]
        split_ifs <;> simp
      rw [hcongr]
      by_cases hrA : r.val < A.card
      · simp only [hrA, ↓reduceDIte]
        let target := A.orderEmbOfFin rfl ⟨r.val, hrA⟩
        rw [Finset.sum_eq_single target]
        · have hiff := (orderEmbOfFin_eq_iff_countTruePrefix e rfl ⟨r.val, hrA⟩ target).mp rfl
          simp only [hiff, and_self, ↓reduceIte]
          rfl
        · intro i _ hne
          by_cases hc : e i = true ∧ countTruePrefix e i.val = r.val
          · exact absurd ((orderEmbOfFin_eq_iff_countTruePrefix e rfl ⟨r.val, hrA⟩ i).mpr hc).symm hne
          · simp only [hc, ↓reduceIte]
        · intro hmem; exact absurd (Finset.mem_univ target) hmem
      · simp only [hrA, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hc : e i = true ∧ countTruePrefix e i.val = r.val
        · have hlt : countTruePrefix e i.val < A.card := by
            have hsub : (Finset.univ.filter fun j : Fin (2 * n) => j.val < i.val ∧ e j = true) ⊂ A := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun j hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hj ⊢; exact hj.2, ?_⟩
              intro heq
              have hi_mem : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc.1⟩
              rw [← heq] at hi_mem
              simp at hi_mem
            exact Finset.card_lt_card hsub
          omega
        · simp only [hc, ↓reduceIte]
    have hq_eval : (((List.finRange (2 * n)).map (rc.1.evalWire ι xInp ∘ rc.2)).sum) =
        if hrB : r.val < notA.card then v (xVar (notA.orderEmbOfFin rfl ⟨r.val, hrB⟩)) else 0 := by
      simp only [Function.comp_def]
      rw [← Fin.sum_univ_def]
      have hcongr : (∑ i : Fin (2 * n), rc.1.evalWire ι xInp (rc.2 i)) =
          ∑ i : Fin (2 * n), if (!e i) = true ∧ countTruePrefix (fun t => !e t) i.val = r.val
            then v (xVar i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hqTerms.2.2 i).2.1]
        split_ifs <;> simp
      rw [hcongr]
      by_cases hrB : r.val < notA.card
      · simp only [hrB, ↓reduceDIte]
        let target := notA.orderEmbOfFin rfl ⟨r.val, hrB⟩
        rw [Finset.sum_eq_single target]
        · have hiff := (orderEmbOfFin_eq_iff_countTruePrefix (fun t => !e t) rfl ⟨r.val, hrB⟩ target).mp rfl
          simp only [hiff, and_self, ↓reduceIte]
          rfl
        · intro i _ hne
          by_cases hc : (!e i) = true ∧ countTruePrefix (fun t => !e t) i.val = r.val
          · exact absurd ((orderEmbOfFin_eq_iff_countTruePrefix (fun t => !e t) rfl ⟨r.val, hrB⟩ i).mpr hc).symm hne
          · simp only [hc, ↓reduceIte]
        · intro hmem; exact absurd (Finset.mem_univ target) hmem
      · simp only [hrB, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hc : (!e i) = true ∧ countTruePrefix (fun t => !e t) i.val = r.val
        · have hlt : countTruePrefix (fun t => !e t) i.val < notA.card := by
            have hsub : (Finset.univ.filter fun j : Fin (2 * n) => j.val < i.val ∧ (!e j) = true) ⊂ notA := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun j hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, notA] at hj ⊢; exact hj.2, ?_⟩
              intro heq
              have hi_mem : i ∈ notA := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc.1⟩
              rw [← heq] at hi_mem
              simp at hi_mem
            exact Finset.card_lt_card hsub
          omega
        · simp only [hc, ↓reduceIte]
    rw [hp_eval, hq_eval]
    by_cases hr : r.val < mA n A
    · have hrA : r.val < A.card := lt_of_lt_of_le hr (min_le_left _ _)
      have hrB : r.val < notA.card := by rw [hnotA_eq]; exact lt_of_lt_of_le hr (min_le_right _ _)
      simp only [hrA, hrB, facVal, hr, ↓reduceDIte]
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      have hnot_eq : notA.orderEmbOfFin rfl ⟨r.val, hrB⟩ = qA n A ⟨r.val, hr⟩ :=
        orderEmbOfFin_congr hnotA_eq ⟨r.val, hrB⟩ ⟨r.val, lt_of_lt_of_le hr (min_le_right _ _)⟩ rfl
      rw [hnot_eq]; rfl
    · have hne_prod : (if hrA : r.val < A.card then v (xVar (A.orderEmbOfFin rfl ⟨r.val, hrA⟩)) else 0) *
          (if hrB : r.val < notA.card then v (xVar (notA.orderEmbOfFin rfl ⟨r.val, hrB⟩)) else 0) = 0 := by
        have hor : A.card ≤ r.val ∨ notA.card ≤ r.val := by rw [hnotA_eq]; unfold mA at hr; omega
        rcases hor with hA | hB
        · simp [not_lt.mpr hA]
        · simp [not_lt.mpr hB]
      rw [hne_prod]
      simp only [facVal, hr, ↓reduceDIte]
      rw [Fin.sum_univ_succ]
      simp
  · refine hfacP.2.2.2.2.trans (Nat.mul_le_mul_left k ?_)
    rw [hm.2.2.2.2, (hqTerms.1.trans hqSum.1).wireDeg_eq hpSum.2.2.1]
    have hp_deg := hpSum.2.2.2.2 (2 * n + 1) fun w' hw' => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw'; exact (hpTerms.2.2 i).2.2
    have hq_deg := hqSum.2.2.2.2 (2 * n + 1) fun w' hw' => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw'; exact (hqTerms.2.2 i).2.2
    omega

private def buildKS15WitnessCircuit (R : Type) [CommRing R] (k n : Nat) :
    AlgCircuit R (4 * n + 2 * n) :=
  let b₀ := AlgBuilder.init R (4 * n + 2 * n)
  let (b₁, uW) := emitRow b₀ fun b (i : Fin (2 * n)) => b.emitVar ⟨(uVar i).val, by omega⟩
  let (b₂, xW) := emitRow b₁ fun b (i : Fin (2 * n)) => b.emitVar ⟨(xVar i).val, by omega⟩
  let (b₃, aW) := emitRow b₂ fun b (i : Fin (2 * n)) => b.emitVar ⟨4 * n + i.val, by omega⟩
  let (b₄, oneSubAW) := emitRow b₃ fun b (i : Fin (2 * n)) => b.emitOneSub (aW i)
  let (b₅, uSelFactors) := emitRow b₄ fun b (i : Fin (2 * n)) =>
    let s1 := b.emitMul (aW i) (uW i)
    let s2 := s1.1.emitOneSub (uW i)
    let s3 := s2.1.emitMul (oneSubAW i) s2.2
    s3.1.emitAdd s1.2 s3.2
  let (b₆, uSelW) := b₅.emitProd ((List.finRange (2 * n)).map uSelFactors)
  let (b₇, _, isRIn) := buildRankDP b₆ aW oneSubAW (2 * n) (le_refl _)
  let (b₈, _, isROut) := buildRankDP b₇ oneSubAW aW (2 * n) (le_refl _)
  let (b₉, facWires) := emitRow b₈ fun b (r : Fin n) =>
    buildSingleFactor b xW isRIn isROut k r
  let (b₁₀, facProdW) := b₉.emitProd ((List.finRange n).map facWires)
  let (b₁₁, outW) := b₁₀.emitMul uSelW facProdW
  b₁₁.toCircuit outW

private theorem buildKS15WitnessCircuit_all {R S : Type} [CommRing R] [CommRing S] (k n : Nat)
    (ι : R →+* S) (v : Fin (4 * n) → S) (e : PNP.FiniteSearch.Assignment (2 * n)) :
    (buildKS15WitnessCircuit R k n).size ≤ (100 * k ^ 2 + 120 * k + 100) * (n + 2) ^ 2 + 1 ∧
    (buildKS15WitnessCircuit R k n).formalDegree ≤ (8 * k + 8) * (n + 2) ^ 2 ∧
    let A := Finset.univ.filter fun i : Fin (2 * n) => e i = true
    (buildKS15WitnessCircuit R k n).evalHom ι (concatBoolWitness v e) =
      (∏ i ∈ A, v (uVar i)) * (∏ i ∈ Finset.univ \ A, (1 - v (uVar i))) *
      (∏ r : Fin (mA n A), ∑ d : Fin (k + 1),
        (v (xVar (pA n A r)) * v (xVar (qA n A r))) ^ d.val) := by
  set b₀ := AlgBuilder.init R (4 * n + 2 * n)
  have hs₀ : b₀.Seeded := (AlgBuilder.init_seeded R (4 * n + 2 * n)).1
  have hl₀ : b₀.gates.length = 3 := (AlgBuilder.init_seeded R (4 * n + 2 * n)).2
  let xInp := concatBoolWitness v e
  have hx_u : ∀ i : Fin (2 * n), xInp ⟨(uVar i).val, by omega⟩ = v (uVar i) := fun i => by
    simp [xInp, concatBoolWitness, uVar, show i.val < 4 * n by omega]
  have hx_x : ∀ i : Fin (2 * n), xInp ⟨(xVar i).val, by omega⟩ = v (xVar i) := fun i => by
    simp [xInp, concatBoolWitness, xVar, show 2 * n + i.val < 4 * n by omega]
  have hx_a : ∀ i : Fin (2 * n), xInp ⟨4 * n + i.val, by omega⟩ = if e i then 1 else 0 := fun i => by
    simp [xInp, concatBoolWitness, show ¬ (4 * n + i.val < 4 * n) by omega]
  have huW := emitRow_spec b₀ (fun b (i : Fin (2 * n)) => b.emitVar ⟨(uVar i).val, by omega⟩)
    1 1 (fun i => v (uVar i)) ι xInp (fun b i _ => by
      have hm := b.emitVar_spec ⟨(uVar i).val, by omega⟩ ι xInp
      exact ⟨hm.1, by rw [hm.2.1], hm.2.2.1, hm.2.2.2.1.trans (hx_u i), by rw [hm.2.2.2.2]⟩)
  set r1 := emitRow b₀ fun b (i : Fin (2 * n)) => b.emitVar ⟨(uVar i).val, by omega⟩
  have hxW := emitRow_spec r1.1 (fun b (i : Fin (2 * n)) => b.emitVar ⟨(xVar i).val, by omega⟩)
    1 1 (fun i => v (xVar i)) ι xInp (fun b i _ => by
      have hm := b.emitVar_spec ⟨(xVar i).val, by omega⟩ ι xInp
      exact ⟨hm.1, by rw [hm.2.1], hm.2.2.1, hm.2.2.2.1.trans (hx_x i), by rw [hm.2.2.2.2]⟩)
  set r2 := emitRow r1.1 fun b (i : Fin (2 * n)) => b.emitVar ⟨(xVar i).val, by omega⟩
  have haW := emitRow_spec r2.1 (fun b (i : Fin (2 * n)) => b.emitVar ⟨4 * n + i.val, by omega⟩)
    1 1 (fun i => if e i then 1 else 0) ι xInp (fun b i _ => by
      have hm := b.emitVar_spec ⟨4 * n + i.val, by omega⟩ ι xInp
      exact ⟨hm.1, by rw [hm.2.1], hm.2.2.1, hm.2.2.2.1.trans (hx_a i), by rw [hm.2.2.2.2]⟩)
  set r3 := emitRow r2.1 fun b (i : Fin (2 * n)) => b.emitVar ⟨4 * n + i.val, by omega⟩
  have h1aW := emitRow_spec r3.1 (fun b (i : Fin (2 * n)) => b.emitOneSub (r3.2 i))
    2 1 (fun i => if e i then 0 else 1) ι xInp (fun b i hpre => by
      have hpre0 : b₀.IsPrefix b := huW.1.trans (hxW.1.trans (haW.1.trans hpre))
      have hm := b.emitOneSub_spec (hs₀.mono hpre0) (r3.2 i) ι xInp
      have hai := haW.2.2 i
      refine ⟨hm.1, by rw [hm.2.1], hm.2.2.1, ?_, ?_⟩
      · rw [hm.2.2.2.1, hpre.evalWire_eq hai.1, hai.2.1]
        cases e i <;> simp
      · rw [hm.2.2.2.2, hpre.wireDeg_eq hai.1]; exact hai.2.2)
  set r4 := emitRow r3.1 fun b (i : Fin (2 * n)) => b.emitOneSub (r3.2 i)
  have huSelFac := emitRow_spec r4.1 (fun b (i : Fin (2 * n)) =>
      let s1 := b.emitMul (r3.2 i) (r1.2 i)
      let s2 := s1.1.emitOneSub (r1.2 i)
      let s3 := s2.1.emitMul (r4.2 i) s2.2
      s3.1.emitAdd s1.2 s3.2)
    5 2 (fun i => if e i then v (uVar i) else 1 - v (uVar i)) ι xInp (fun b i hpre => by
      have hpre3 : r3.1.IsPrefix b := h1aW.1.trans hpre
      have hpre1 : r1.1.IsPrefix b := hxW.1.trans (haW.1.trans hpre3)
      have hpre0 : b₀.IsPrefix b := huW.1.trans hpre1
      have hu := huW.2.2 i; have ha := haW.2.2 i; have h1a := h1aW.2.2 i
      let s1W := b.emitMul (r3.2 i) (r1.2 i)
      let s2W := s1W.1.emitOneSub (r1.2 i)
      let s3W := s2W.1.emitMul (r4.2 i) s2W.2
      have s1 := b.emitMul_spec (r3.2 i) (r1.2 i) ι xInp
      have s2 := s1W.1.emitOneSub_spec (hs₀.mono (hpre0.trans s1.1)) (r1.2 i) ι xInp
      have s3 := s2W.1.emitMul_spec (r4.2 i) s2W.2 ι xInp
      have s4 := s3W.1.emitAdd_spec s1W.2 s3W.2 ι xInp
      refine ⟨s1.1.trans (s2.1.trans (s3.1.trans s4.1)), by rw [s4.2.1, s3.2.1, s2.2.1, s1.2.1], s4.2.2.1, ?_, ?_⟩
      · rw [s4.2.2.2.1, (s2.1.trans s3.1).evalWire_eq s1.2.2.1, s1.2.2.2.1, s3.2.2.2.1,
          (hpre.trans (s1.1.trans s2.1)).evalWire_eq h1a.1, h1a.2.1,
          s2.2.2.2.1, (hpre1.trans s1.1).evalWire_eq hu.1,
          hpre3.evalWire_eq ha.1, ha.2.1, hpre1.evalWire_eq hu.1, hu.2.1]
        cases e i <;> simp
      · rw [s4.2.2.2.2, (s2.1.trans s3.1).wireDeg_eq s1.2.2.1, s1.2.2.2.2, s3.2.2.2.2,
          (hpre.trans (s1.1.trans s2.1)).wireDeg_eq h1a.1, s2.2.2.2.2,
          (hpre1.trans s1.1).wireDeg_eq hu.1, hpre3.wireDeg_eq ha.1, hpre1.wireDeg_eq hu.1]
        have := hu.2.2; have := ha.2.2; have := h1a.2.2; omega)
  set r5 := emitRow r4.1 _
  have hpre05 : b₀.IsPrefix r5.1 :=
    huW.1.trans (hxW.1.trans (haW.1.trans (h1aW.1.trans huSelFac.1)))
  have huSelProd := AlgBuilder.emitProd_spec ((List.finRange (2 * n)).map r5.2) (hs₀.mono hpre05)
    (fun w hw => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact (huSelFac.2.2 i).1)
    ι xInp
  set r6 := r5.1.emitProd ((List.finRange (2 * n)).map r5.2)
  have hpre06 : b₀.IsPrefix r6.1 := hpre05.trans huSelProd.1
  have hpre36 : r3.1.IsPrefix r6.1 := h1aW.1.trans (huSelFac.1.trans huSelProd.1)
  have hpre46 : r4.1.IsPrefix r6.1 := huSelFac.1.trans huSelProd.1
  have hdpIn := buildRankDP_spec (n := n) (hs₀.mono hpre06) r3.2 r4.2 e ι xInp
    (fun i => ⟨lt_of_lt_of_le (haW.2.2 i).1 hpre36.length_le,
      (hpre36.evalWire_eq (haW.2.2 i).1 ι xInp).trans (haW.2.2 i).2.1,
      (hpre36.wireDeg_eq (haW.2.2 i).1).trans_le (haW.2.2 i).2.2⟩)
    (fun i => ⟨lt_of_lt_of_le (h1aW.2.2 i).1 hpre46.length_le,
      (hpre46.evalWire_eq (h1aW.2.2 i).1 ι xInp).trans (h1aW.2.2 i).2.1,
      (hpre46.wireDeg_eq (h1aW.2.2 i).1).trans_le (h1aW.2.2 i).2.2⟩)
    (2 * n) (le_refl _)
  set r7 := buildRankDP r6.1 r3.2 r4.2 (2 * n) (le_refl _)
  have hpre07 : b₀.IsPrefix r7.1 := hpre06.trans hdpIn.1
  have hpre37 : r3.1.IsPrefix r7.1 := hpre36.trans hdpIn.1
  have hpre47 : r4.1.IsPrefix r7.1 := hpre46.trans hdpIn.1
  have hdpOut := buildRankDP_spec (n := n) (hs₀.mono hpre07) r4.2 r3.2 (fun i => !e i) ι xInp
    (fun i => ⟨lt_of_lt_of_le (h1aW.2.2 i).1 hpre47.length_le,
      (hpre47.evalWire_eq (h1aW.2.2 i).1 ι xInp).trans (by rw [(h1aW.2.2 i).2.1]; cases e i <;> rfl),
      (hpre47.wireDeg_eq (h1aW.2.2 i).1).trans_le (h1aW.2.2 i).2.2⟩)
    (fun i => ⟨lt_of_lt_of_le (haW.2.2 i).1 hpre37.length_le,
      (hpre37.evalWire_eq (haW.2.2 i).1 ι xInp).trans (by rw [(haW.2.2 i).2.1]; cases e i <;> rfl),
      (hpre37.wireDeg_eq (haW.2.2 i).1).trans_le (haW.2.2 i).2.2⟩)
    (2 * n) (le_refl _)
  set r8 := buildRankDP r7.1 r4.2 r3.2 (2 * n) (le_refl _)
  have hpre08 : b₀.IsPrefix r8.1 := hpre07.trans hdpOut.1
  have hpre28 : r2.1.IsPrefix r8.1 := (haW.1.trans hpre37).trans hdpOut.1
  let A := Finset.univ.filter fun i : Fin (2 * n) => e i = true
  let facVal : Fin n → S := fun r =>
    if hr : r.val < mA n A then
      ∑ d : Fin (k + 1), (v (xVar (pA n A ⟨r.val, hr⟩)) * v (xVar (qA n A ⟨r.val, hr⟩))) ^ d.val
    else 1
  have hfac := emitRow_spec r8.1 (fun b (r : Fin n) => buildSingleFactor b r2.2 r7.2.2 r8.2.2 k r)
    (8 * n + (k + 1) * (k + 1) + 1) (k * (4 * n + 2)) facVal ι xInp (fun b r hpre => by
      have hx' : ∀ i : Fin (2 * n), r2.2 i < b.gates.length ∧
          b.evalWire ι xInp (r2.2 i) = v (xVar i) ∧ b.wireDeg (r2.2 i) ≤ 1 := fun i =>
        ⟨lt_of_lt_of_le (hxW.2.2 i).1 (hpre28.trans hpre).length_le,
          ((hpre28.trans hpre).evalWire_eq (hxW.2.2 i).1 ι xInp).trans (hxW.2.2 i).2.1,
          ((hpre28.trans hpre).wireDeg_eq (hxW.2.2 i).1).trans_le (hxW.2.2 i).2.2⟩
      have hIn' : ∀ i : Fin (2 * n), r7.2.2 i r < b.gates.length ∧
          b.evalWire ι xInp (r7.2.2 i r) =
            (if e i = true ∧ countTruePrefix e i.val = r.val then 1 else 0) ∧
          b.wireDeg (r7.2.2 i r) ≤ 2 * n := fun i =>
        ⟨lt_of_lt_of_le (hdpIn.2.2.2 i r i.isLt).1 (hdpOut.1.trans hpre).length_le,
          ((hdpOut.1.trans hpre).evalWire_eq (hdpIn.2.2.2 i r i.isLt).1 ι xInp).trans
            (hdpIn.2.2.2 i r i.isLt).2.1,
          ((hdpOut.1.trans hpre).wireDeg_eq (hdpIn.2.2.2 i r i.isLt).1).trans_le
            (hdpIn.2.2.2 i r i.isLt).2.2⟩
      have hOut' : ∀ i : Fin (2 * n), r8.2.2 i r < b.gates.length ∧
          b.evalWire ι xInp (r8.2.2 i r) =
            (if (!e i) = true ∧ countTruePrefix (fun t => !e t) i.val = r.val then 1 else 0) ∧
          b.wireDeg (r8.2.2 i r) ≤ 2 * n := fun i =>
        ⟨lt_of_lt_of_le (hdpOut.2.2.2 i r i.isLt).1 hpre.length_le,
          (hpre.evalWire_eq (hdpOut.2.2.2 i r i.isLt).1 ι xInp).trans
            (hdpOut.2.2.2 i r i.isLt).2.1,
          (hpre.wireDeg_eq (hdpOut.2.2.2 i r i.isLt).1).trans_le
            (hdpOut.2.2.2 i r i.isLt).2.2⟩
      exact buildSingleFactor_spec hs₀ (hpre08.trans hpre) r2.2 r7.2.2 r8.2.2 v e k r ι xInp hx' hIn' hOut')
  set r9 := emitRow r8.1 _
  have hpre09 : b₀.IsPrefix r9.1 := hpre08.trans hfac.1
  have hfacProd := AlgBuilder.emitProd_spec ((List.finRange n).map r9.2) (hs₀.mono hpre09)
    (fun w hw => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw; exact (hfac.2.2 r).1)
    ι xInp
  set r10 := r9.1.emitProd ((List.finRange n).map r9.2)
  have hout := r10.1.emitMul_spec r6.2 r10.2 ι xInp
  have hres : buildKS15WitnessCircuit R k n = (r10.1.emitMul r6.2 r10.2).1.toCircuit (r10.1.emitMul r6.2 r10.2).2 := rfl
  rw [hres]
  refine ⟨?_, ?_, ?_⟩
  · change (r10.1.emitMul r6.2 r10.2).1.gates.length + 1 ≤ _
    have hs1 := huW.2.1; have hs2 := hxW.2.1; have hs3 := haW.2.1; have hs4 := h1aW.2.1
    have hs5 := huSelFac.2.1; have hs6 := huSelProd.2.1; have hs7 := hdpIn.2.1; have hs8 := hdpOut.2.1
    have hs9 := hfac.2.1; have hs10 := hfacProd.2.1; have hs11 := hout.2.1
    simp only [List.length_map, List.length_finRange] at hs6 hs10
    have htotal : (r10.1.emitMul r6.2 r10.2).1.gates.length + 1 ≤
        3 + 2 * n * 1 + 2 * n * 1 + 2 * n * 1 + 2 * n * 2 + 2 * n * 5 + 2 * n +
        2 * n * (4 * n + 3) + 2 * n * (4 * n + 3) + n * (8 * n + (k + 1) * (k + 1) + 1) + n + 1 + 1 := by
      omega
    have hnsq : n ≤ (n + 2) ^ 2 := by nlinarith only
    have hk1 : n * ((k + 1) * (k + 1)) ≤ (n + 2) ^ 2 * ((k + 1) * (k + 1)) :=
      Nat.mul_le_mul_right _ hnsq
    have hother : 3 + 2 * n * 1 + 2 * n * 1 + 2 * n * 1 + 2 * n * 2 + 2 * n * 5 + 2 * n +
        2 * n * (4 * n + 3) + 2 * n * (4 * n + 3) + n * (8 * n + 1) + n + 1 + 1 ≤
        99 * (n + 2) ^ 2 + 1 := by
      nlinarith only
    have hcoeff : k ^ 2 + 2 * k + 100 ≤ 100 * k ^ 2 + 120 * k + 100 := by omega
    have hrhs := Nat.mul_le_mul_right ((n + 2) ^ 2) hcoeff
    calc (r10.1.emitMul r6.2 r10.2).1.gates.length + 1
        ≤ (3 + 2 * n * 1 + 2 * n * 1 + 2 * n * 1 + 2 * n * 2 + 2 * n * 5 + 2 * n +
            2 * n * (4 * n + 3) + 2 * n * (4 * n + 3) + n * (8 * n + 1) + n + 1 + 1) +
            n * ((k + 1) * (k + 1)) := by
          refine htotal.trans_eq (by ring)
      _ ≤ (99 * (n + 2) ^ 2 + 1) + (n + 2) ^ 2 * ((k + 1) * (k + 1)) := Nat.add_le_add hother hk1
      _ = (k ^ 2 + 2 * k + 100) * (n + 2) ^ 2 + 1 := by ring
      _ ≤ (100 * k ^ 2 + 120 * k + 100) * (n + 2) ^ 2 + 1 := Nat.add_le_add_right hrhs 1
  · change (r10.1.emitMul r6.2 r10.2).1.wireDeg (r10.1.emitMul r6.2 r10.2).2 ≤ _
    rw [hout.2.2.2.2, (hdpIn.1.trans (hdpOut.1.trans (hfac.1.trans hfacProd.1))).wireDeg_eq huSelProd.2.2.1]
    have hdU : r6.1.wireDeg r6.2 ≤ (2 * n) * 2 := by
      simpa [List.length_map, List.length_finRange] using
        huSelProd.2.2.2.2 2 (fun w hw => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact (huSelFac.2.2 i).2.2)
    have hdF : r10.1.wireDeg r10.2 ≤ n * (k * (4 * n + 2)) := by
      simpa [List.length_map, List.length_finRange] using
        hfacProd.2.2.2.2 (k * (4 * n + 2)) (fun w hw => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw; exact (hfac.2.2 r).2.2)
    have hsum_deg : r6.1.wireDeg r6.2 + r10.1.wireDeg r10.2 ≤ (2 * n) * 2 + n * (k * (4 * n + 2)) :=
      Nat.add_le_add hdU hdF
    refine hsum_deg.trans (by nlinarith only)
  · change (r10.1.emitMul r6.2 r10.2).1.evalWire ι xInp (r10.1.emitMul r6.2 r10.2).2 = _
    rw [hout.2.2.2.1, (hdpIn.1.trans (hdpOut.1.trans (hfac.1.trans hfacProd.1))).evalWire_eq huSelProd.2.2.1,
      huSelProd.2.2.2.1, hfacProd.2.2.2.1, List.map_map, List.map_map]
    have hu_prod : (((List.finRange (2 * n)).map (r5.1.evalWire ι xInp ∘ r5.2)).prod) =
        (∏ i ∈ A, v (uVar i)) * (∏ i ∈ Finset.univ \ A, (1 - v (uVar i))) := by
      rw [← Fin.prod_univ_def]
      simp only [Function.comp_def]
      have hcongr : (∏ i : Fin (2 * n), r5.1.evalWire ι xInp (r5.2 i)) =
          ∏ i : Fin (2 * n), if i ∈ A then v (uVar i) else 1 - v (uVar i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [(huSelFac.2.2 i).2.1]
        simp [A]
      rw [hcongr, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 * n) => i ∈ A)]
      have hfA : Finset.univ.filter (fun i : Fin (2 * n) => i ∈ A) = A := by ext i; simp
      have hfNot : Finset.univ.filter (fun i : Fin (2 * n) => i ∉ A) = Finset.univ \ A := by ext i; simp
      rw [hfA, hfNot]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [hi]
      · exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
    have hf_prod : (((List.finRange n).map (r9.1.evalWire ι xInp ∘ r9.2)).prod) =
        ∏ r : Fin (mA n A), ∑ d : Fin (k + 1),
          (v (xVar (pA n A r)) * v (xVar (qA n A r))) ^ d.val := by
      rw [← Fin.prod_univ_def]
      simp only [Function.comp_def]
      have hcongr : (∏ r : Fin n, r9.1.evalWire ι xInp (r9.2 r)) = ∏ r : Fin n, facVal r :=
        Finset.prod_congr rfl fun r _ => (hfac.2.2 r).2.1
      rw [hcongr]
      have hm_le : mA n A ≤ n := mA_le_n A
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin n => r.val < mA n A)]
      have hone : (∏ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.val < mA n A), facVal r) = 1 :=
        Finset.prod_eq_one fun r hr => by
          have hnot : ¬ r.val < mA n A := (Finset.mem_filter.mp hr).2
          simp [facVal, hnot]
      rw [hone, mul_one]
      refine Finset.prod_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (mA n A) → Nat) h))
        (fun r _ => ⟨⟨r.val, lt_of_lt_of_le r.isLt hm_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
        (fun r hr => by simp [facVal, (Finset.mem_filter.mp hr).2])
    rw [hu_prod, hf_prod, mul_assoc]

private theorem buildKS15WitnessCircuit_spec (R : Type) [CommRing R] (k n : Nat) :
    (buildKS15WitnessCircuit R k n).size ≤ (100 * k ^ 2 + 120 * k + 100) * (n + 2) ^ 2 + 1 ∧
    (buildKS15WitnessCircuit R k n).formalDegree ≤ (8 * k + 8) * (n + 2) ^ 2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (v : Fin (4 * n) → S)
      (e : PNP.FiniteSearch.Assignment (2 * n)),
      let A := Finset.univ.filter fun i : Fin (2 * n) => e i = true
      (buildKS15WitnessCircuit R k n).evalHom ι (concatBoolWitness v e) =
        (∏ i ∈ A, v (uVar i)) * (∏ i ∈ Finset.univ \ A, (1 - v (uVar i))) *
        (∏ r : Fin (mA n A), ∑ d : Fin (k + 1),
          (v (xVar (pA n A r)) * v (xVar (qA n A r))) ^ d.val) :=
  ⟨(buildKS15WitnessCircuit_all k n (RingHom.id R) (fun _ => 0) (fun _ => false)).1,
   (buildKS15WitnessCircuit_all k n (RingHom.id R) (fun _ => 0) (fun _ => false)).2.1,
   fun ι v e => (buildKS15WitnessCircuit_all k n ι v e).2.2⟩

private theorem allAssignments_nodup (m : Nat) : (allAssignments m).Nodup := by
  induction m with
  | zero => simp [allAssignments]
  | succ m ih =>
      simp only [allAssignments, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => funext fun i => by simpa [consAssign] using congrFun h i.succ),
        ih.map (fun _ _ h => funext fun i => by simpa [consAssign] using congrFun h i.succ), ?_⟩
      intro a ha b hb
      obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e₂, _, rfl⟩ := List.mem_map.mp hb
      intro h0
      have hfst := congrFun h0 0
      simp [consAssign] at hfst

/-- **`ks15PolyFamily R k ∈ InVNP R` (`ks15PolyFamily_inVNP`):**
For every fixed `k : Nat` and every commutative ring `R`, the explicit `4n`-variate polynomial
family `ks15PolyFamily R k` belongs to Valiant's class `InVNP R`, witnessed by `2n` Boolean
witness variables, circuit size `O(k^2 n^2)`, and syntactic formal degree `O(k n^2)`. -/
theorem ks15PolyFamily_inVNP (R : Type) [CommRing R] (k : Nat) :
    InVNP R (ks15PolyFamily R k) := by
  refine ⟨⟨4, 1, fun n => by dsimp [ks15PolyFamily]; rw [pow_one]; omega⟩,
    (fun n => 2 * n), (fun n => buildKS15WitnessCircuit R k n),
    (100 * k ^ 2 + 120 * k + 101), 2, (8 * k + 8), 2,
    ⟨2, 1, fun n => by dsimp only; rw [pow_one]; omega⟩,
    fun n => ?_, fun n => ?_, fun {S} _ ι n v => ?_⟩
  · have hspec := (buildKS15WitnessCircuit_spec R k n).1
    have h1 : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 (n + 2) (by omega)
    calc (buildKS15WitnessCircuit R k n).size
        ≤ (100 * k ^ 2 + 120 * k + 100) * (n + 2) ^ 2 + 1 := hspec
      _ ≤ (100 * k ^ 2 + 120 * k + 100) * (n + 2) ^ 2 + (n + 2) ^ 2 := Nat.add_le_add_left h1 _
      _ = (100 * k ^ 2 + 120 * k + 101) * (n + 2) ^ 2 := by ring
  · exact (buildKS15WitnessCircuit_spec R k n).2.1
  · dsimp only [ks15PolyFamily]
    have hsum_eval :
        ((allAssignments (2 * n)).map fun e =>
          (buildKS15WitnessCircuit R k n).evalHom ι (concatBoolWitness v e)).sum =
        ∑ e : PNP.FiniteSearch.Assignment (2 * n),
          (buildKS15WitnessCircuit R k n).evalHom ι (concatBoolWitness v e) := by
      have hnd := allAssignments_nodup (2 * n)
      have hlen := allAssignments_length (2 * n)
      have hmem_all : ∀ e : PNP.FiniteSearch.Assignment (2 * n), e ∈ allAssignments (2 * n) := by
        intro e
        have hsub : (allAssignments (2 * n)).toFinset = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact List.mem_toFinset.mp (hsub ▸ Finset.mem_univ e)
      rw [← List.sum_toFinset _ hnd]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp [hmem_all e]
    rw [hsum_eval]
    let eqv : PNP.FiniteSearch.Assignment (2 * n) ≃ Finset (Fin (2 * n)) :=
      { toFun := fun e => Finset.univ.filter fun i => e i = true
        invFun := fun A i => decide (i ∈ A)
        left_inv := fun e => funext fun i => by by_cases h : e i = true <;> simp [h]
        right_inv := fun A => by ext i; simp }
    symm
    rw [← Fintype.sum_equiv eqv _ _ (fun e => ?_)]
    dsimp only [eqv, Equiv.coe_fn_mk]
    exact (buildKS15WitnessCircuit_spec R k n).2.2 ι v e

end HardPoly

/-! ## Section 4: Vandermonde Kronecker Rank & Finite-Field Counterexample (`[KS15-E1]`, `Lemma 5`) -/

section Lemma5Vandermonde

/-- An injection `Fin (k + 1) ↪ F` exists whenever `F` is infinite. -/
noncomputable def embeddingOfInfinite (F : Type) [Infinite F] (k : Nat) : Fin (k + 1) ↪ F :=
  ⟨fun i => Infinite.natEmbedding F i.val, fun _ _ h =>
    Fin.ext ((Infinite.natEmbedding F).injective h)⟩

/-- An injection `Fin (k + 1) ↪ F` exists whenever `[Fintype F]` satisfies `k + 1 ≤ Fintype.card F`. -/
noncomputable def embeddingOfFintype (F : Type) [Fintype F] {k : Nat}
    (hF : k + 1 ≤ Fintype.card F) : Fin (k + 1) ↪ F :=
  ⟨fun i => (Fintype.equivFin F).symm ⟨i.val, lt_of_lt_of_le i.isLt hF⟩, fun _ _ h =>
    Fin.ext (Fin.mk.inj ((Fintype.equivFin F).symm.injective h))⟩

/-- **Explicit Kronecker Vandermonde Matrix (`kroneckerVandermonde pts m`):**
The `(k + 1)^m × (k + 1)^m` matrix `(V^{⊗ m})_{a, e} = ∏_{r < m} pts(a_r)^{e_r}` over any
field `F`. -/
def kroneckerVandermonde {F : Type} [CommSemiring F] {k : Nat}
    (pts : Fin (k + 1) → F) (m : Nat) :
    Matrix (Fin m → Fin (k + 1)) (Fin m → Fin (k + 1)) F :=
  Matrix.of fun a e => ∏ r : Fin m, pts (a r) ^ (e r).val

/-- **Kronecker Inverse Identity (`kroneckerVandermonde_left_inv`):**
Whenever `pts : Fin (k + 1) ↪ F` has `k + 1` distinct field points, `kroneckerVandermonde pts m`
has an explicit left Kronecker inverse `(V⁻¹)^{⊗ m}`, hence full rank `(k + 1)^m`. -/
theorem kroneckerVandermonde_left_inv {F : Type} [Field F] {k : Nat}
    (pts : Fin (k + 1) ↪ F) (m : Nat) :
    let V : Matrix (Fin (k + 1)) (Fin (k + 1)) F := Matrix.vandermonde pts
    let W : Matrix (Fin m → Fin (k + 1)) (Fin m → Fin (k + 1)) F :=
      Matrix.of fun d a => ∏ r : Fin m, (V⁻¹) (d r) (a r)
    W * kroneckerVandermonde pts m = 1 := by
  classical
  intro V W
  have hV_det : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr pts.injective
  have hWV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV_det)
  ext d e
  rw [Matrix.mul_apply]
  have hterm : (∑ a : Fin m → Fin (k + 1), W d a * kroneckerVandermonde pts m a e) =
      ∑ a : Fin m → Fin (k + 1), ∏ r : Fin m, (V⁻¹) (d r) (a r) * V (a r) (e r) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [W, kroneckerVandermonde, V, Matrix.vandermonde]
    exact Finset.prod_mul_distrib.symm
  rw [hterm, ← Fintype.prod_sum (f := fun r i => (V⁻¹) (d r) i * V i (e r))]
  have hprod_id : (∏ r : Fin m, ∑ i : Fin (k + 1), (V⁻¹) (d r) i * V i (e r)) =
      ∏ r : Fin m, if d r = e r then (1 : F) else 0 := by
    refine Finset.prod_congr rfl fun r _ => ?_
    have hrow := congrFun (congrFun hWV (d r)) (e r)
    rw [Matrix.mul_apply, Matrix.one_apply] at hrow
    exact hrow
  rw [hprod_id]
  by_cases hde : d = e
  · subst hde
    simp
  · have hex : ∃ r : Fin m, d r ≠ e r := Function.ne_iff.mp hde
    obtain ⟨r, hr⟩ := hex
    rw [Matrix.one_apply_ne hde]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- **KS '15 Lemma 5 (`evalDim_fA_eq`):**
For every `A : Finset (Fin (2 * n))` and every field `F` admitting an injection
`pts : Fin (k + 1) ↪ F`, `evalDim F A (fA F k n A) = (k + 1) ^ min A.card (Finset.univ \ A).card`. -/
theorem evalDim_fA_eq {F : Type} [Field F] {k n : Nat} (pts : Fin (k + 1) ↪ F)
    (A : Finset (Fin (2 * n))) :
    evalDim F A (fA F k n A) = (k + 1) ^ min A.card (Finset.univ \ A).card := by
  classical
  let m := mA n A
  let EIdx := Fin m → Fin (k + 1)
  let monom : EIdx → MvPolynomial (Fin (2 * n)) F := fun e =>
    ∏ r : Fin m, MvPolynomial.X (qA n A r) ^ (e r).val
  have heval_form : ∀ α : Fin (2 * n) → F,
      partialEval A α (fA F k n A) =
        ∑ e : EIdx, (∏ r : Fin m, α (pA n A r) ^ (e r).val) • monom e := by
    intro α
    rw [fA_eq_sum_tuples, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_prod]
    have hmul : (∏ r : Fin m, partialEval A α
        (MvPolynomial.X (pA n A r) ^ (e r).val * MvPolynomial.X (qA n A r) ^ (e r).val)) =
        MvPolynomial.C (∏ r : Fin m, α (pA n A r) ^ (e r).val) * monom e := by
      have hfac : ∀ r : Fin m, partialEval A α
          (MvPolynomial.X (pA n A r) ^ (e r).val * MvPolynomial.X (qA n A r) ^ (e r).val) =
          MvPolynomial.C (α (pA n A r) ^ (e r).val) * MvPolynomial.X (qA n A r) ^ (e r).val := fun r => by
        rw [map_mul, map_pow, map_pow, partialEval_X, partialEval_X]
        simp only [pA_mem A r, qA_not_mem A r, ↓reduceIte, ← map_pow]
      simp_rw [hfac, Finset.prod_mul_distrib, ← map_prod]
      rfl
    rw [hmul, MvPolynomial.C_mul']
  have hsub_eq : evalSubspace F A (fA F k n A) = Submodule.span F (Set.range monom) := by
    apply le_antisymm
    · rw [evalSubspace, Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      dsimp only
      rw [heval_form α]
      exact Submodule.sum_mem _ fun e _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨d, rfl⟩
      let V : Matrix (Fin (k + 1)) (Fin (k + 1)) F := Matrix.vandermonde pts
      have hWV := kroneckerVandermonde_left_inv pts m
      let α_of : EIdx → Fin (2 * n) → F := fun a v =>
        if h : ∃ r : Fin m, pA n A r = v then pts (a (Classical.choose h)) else 0
      have hα_apply : ∀ (a : EIdx) (r : Fin m), α_of a (pA n A r) = pts (a r) := by
        intro a r
        have hex : ∃ s : Fin m, pA n A s = pA n A r := ⟨r, rfl⟩
        dsimp only [α_of]
        simp only [hex, ↓reduceDIte]
        rw [pA_injective A (Classical.choose_spec hex)]
      have hlin : (∑ a : EIdx, (∏ r : Fin m, (V⁻¹) (d r) (a r)) •
          partialEval A (α_of a) (fA F k n A)) = monom d := by
        simp_rw [heval_form, hα_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single d]
        · have hcoeff : (∑ a : EIdx, (∏ r : Fin m, (V⁻¹) (d r) (a r)) *
              (∏ r : Fin m, pts (a r) ^ (d r).val)) = 1 := by
            have hrow := congrFun (congrFun hWV d) d
            simpa [kroneckerVandermonde, Matrix.mul_apply, Matrix.one_apply] using hrow
          rw [← Finset.sum_smul, hcoeff, one_smul]
        · intro e _ hed
          have hcoeff : (∑ a : EIdx, (∏ r : Fin m, (V⁻¹) (d r) (a r)) *
              (∏ r : Fin m, pts (a r) ^ (e r).val)) = 0 := by
            have hrow := congrFun (congrFun hWV d) e
            simpa [kroneckerVandermonde, Matrix.mul_apply, Matrix.one_apply, hed.symm] using hrow
          rw [← Finset.sum_smul, hcoeff, zero_smul]
        · intro hmem
          exact absurd (Finset.mem_univ d) hmem
      rw [← hlin]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨α_of a, rfl⟩)
  have hdeg_inj : Function.Injective (fun e : EIdx =>
      (Finsupp.equivFunOnFinite.symm fun v : Fin (2 * n) =>
        if h : ∃ r : Fin m, qA n A r = v then (e (Classical.choose h)).val else 0 : Fin (2 * n) →₀ Nat)) := by
    intro e₁ e₂ heq
    funext r
    apply Fin.ext
    have hval := congrArg (fun f : Fin (2 * n) →₀ Nat => f (qA n A r)) heq
    have hex : ∃ s : Fin m, qA n A s = qA n A r := ⟨r, rfl⟩
    have hch : Classical.choose hex = r := qA_injective A (Classical.choose_spec hex)
    change (if h : ∃ s : Fin m, qA n A s = qA n A r then (e₁ (Classical.choose h)).val else 0) =
        (if h : ∃ s : Fin m, qA n A s = qA n A r then (e₂ (Classical.choose h)).val else 0) at hval
    simp only [hex, ↓reduceDIte, hch] at hval
    exact hval
  have hmon_eq : ∀ e : EIdx, monom e = MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun v : Fin (2 * n) =>
        if h : ∃ r : Fin m, qA n A r = v then (e (Classical.choose h)).val else 0) (1 : F) := by
    intro e
    let deg : Fin (2 * n) →₀ Nat := Finsupp.equivFunOnFinite.symm fun v =>
      if h : ∃ r : Fin m, qA n A r = v then (e (Classical.choose h)).val else 0
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp)]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin (2 * n) => v ∈ Finset.univ.image (qA n A))]
    have h1 : (∏ v ∈ Finset.univ.filter (fun v : Fin (2 * n) => v ∈ Finset.univ.image (qA n A)),
        (MvPolynomial.X v : MvPolynomial (Fin (2 * n)) F) ^ deg v) = monom e := by
      have hf : Finset.univ.filter (fun v : Fin (2 * n) => v ∈ Finset.univ.image (qA n A)) =
          Finset.univ.image (qA n A) := by ext v; simp
      rw [hf, Finset.prod_image (fun a _ b _ hab => qA_injective A hab)]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hex : ∃ s : Fin m, qA n A s = qA n A r := ⟨r, rfl⟩
      have hch : Classical.choose hex = r := qA_injective A (Classical.choose_spec hex)
      have hdv : deg (qA n A r) = (e r).val := by
        change (if h : ∃ s : Fin m, qA n A s = qA n A r then (e (Classical.choose h)).val else 0) = (e r).val
        simp [hex, hch]
      rw [hdv]
    have h2 : (∏ v ∈ Finset.univ.filter (fun v : Fin (2 * n) => v ∉ Finset.univ.image (qA n A)),
        (MvPolynomial.X v : MvPolynomial (Fin (2 * n)) F) ^ deg v) = 1 :=
      Finset.prod_eq_one fun v hv => by
        have hnot : ¬ ∃ s : Fin m, qA n A s = v := by
          rintro ⟨s, hs⟩
          exact (Finset.mem_filter.mp hv).2 (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩)
        have hdv : deg v = 0 := by
          change (if h : ∃ s : Fin m, qA n A s = v then (e (Classical.choose h)).val else 0) = 0
          simp [hnot]
        rw [hdv, pow_zero]
    rw [h1, h2, mul_one]
  have hindep : LinearIndependent F monom := by
    rw [linearIndependent_iff']
    intro s c hsum d hd
    have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom
      (Finsupp.equivFunOnFinite.symm fun v : Fin (2 * n) =>
        if h : ∃ r : Fin m, qA n A r = v then (d (Classical.choose h)).val else 0)) hsum
    simp only [map_sum, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_smul, smul_eq_mul,
      map_zero] at hcoeff
    rw [Finset.sum_eq_single d] at hcoeff
    · simp only [hmon_eq d, MvPolynomial.coeff_monomial, ↓reduceIte, mul_one] at hcoeff
      exact hcoeff
    · intro e _ hne
      have hne' :
          (Finsupp.equivFunOnFinite.symm fun v : Fin (2 * n) =>
            if h : ∃ r : Fin m, qA n A r = v then (e (Classical.choose h)).val else 0) ≠
          (Finsupp.equivFunOnFinite.symm fun v : Fin (2 * n) =>
            if h : ∃ r : Fin m, qA n A r = v then (d (Classical.choose h)).val else 0) :=
        fun h => hne (hdeg_inj h)
      rw [hmon_eq e, MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h hne'), mul_zero]
    · exact fun hnot => absurd hd hnot
  unfold evalDim
  rw [hsub_eq, finrank_span_eq_card hindep]
  simp [EIdx, m, mA]

/-- **KS '15 Lemma 5 (`ks15_lemma5_evalDim_hardPoly_of_embedding`, `[KS15-E1]` Repaired):**
Over any field `F` with `|F| ≥ k + 1` (witnessed by `pts : Fin (k + 1) ↪ F`),
`evalDim F A (evalUAlgHom A (ks15HardPoly F k n)) = (k + 1) ^ min |A| |Aᶜ|`. -/
theorem ks15_lemma5_evalDim_hardPoly_of_embedding (F : Type) [Field F] {k n : Nat}
    (pts : Fin (k + 1) ↪ F) (A : Finset (Fin (2 * n))) :
    evalDim F A (evalUAlgHom A (ks15HardPoly F k n)) =
      (k + 1) ^ min A.card (Finset.univ \ A).card := by
  rw [evalUAlgHom_ks15HardPoly]
  exact evalDim_fA_eq pts A

/-- Infinite-field specialization of **KS '15 Lemma 5**. -/
theorem ks15_lemma5_evalDim_hardPoly_infinite (F : Type) [Field F] [Infinite F]
    (k n : Nat) (A : Finset (Fin (2 * n))) :
    evalDim F A (evalUAlgHom A (ks15HardPoly F k n)) =
      (k + 1) ^ min A.card (Finset.univ \ A).card :=
  ks15_lemma5_evalDim_hardPoly_of_embedding F (embeddingOfInfinite F k) A

/-- Finite-field specialization of **KS '15 Lemma 5** (`k + 1 ≤ Fintype.card F`). -/
theorem ks15_lemma5_evalDim_hardPoly_fintype (F : Type) [Field F] [Fintype F]
    {k : Nat} (hF : k + 1 ≤ Fintype.card F) (n : Nat) (A : Finset (Fin (2 * n))) :
    evalDim F A (evalUAlgHom A (ks15HardPoly F k n)) =
      (k + 1) ^ min A.card (Finset.univ \ A).card :=
  ks15_lemma5_evalDim_hardPoly_of_embedding F (embeddingOfFintype F hF) A

/-- **`[KS15-E1]` Finite-Field Counterexample (`ZMod 2`, `k = 2`):**
Over `𝔽₂` (`Fintype.card (ZMod 2) = 2 < 3 = k + 1`), KS '15 Lemma 5 fails strictly at both
`n = 1, A = {0}` (`evalDim ≤ 2 < 3`) and `n = 2, A = {0, 1}` (`evalDim ≤ 4 < 9`). -/
theorem ks15_e1_zmod2_counterexample :
    evalDim (ZMod 2) ({0} : Finset (Fin 2)) (evalUAlgHom ({0} : Finset (Fin 2)) (ks15HardPoly (ZMod 2) 2 1)) <
      (2 + 1) ^ min ({0} : Finset (Fin 2)).card (Finset.univ \ ({0} : Finset (Fin 2))).card ∧
    evalDim (ZMod 2) ({0, 1} : Finset (Fin 4))
        (evalUAlgHom ({0, 1} : Finset (Fin 4)) (ks15HardPoly (ZMod 2) 2 2)) <
      (2 + 1) ^ min ({0, 1} : Finset (Fin 4)).card (Finset.univ \ ({0, 1} : Finset (Fin 4))).card := by
  constructor
  · have hle := evalDim_le_card_pow (ZMod 2) ({0} : Finset (Fin 2))
      (evalUAlgHom ({0} : Finset (Fin 2)) (ks15HardPoly (ZMod 2) 2 1))
    rw [ZMod.card] at hle
    have hcard : ({0} : Finset (Fin 2)).card = 1 := by decide
    have hmin : min ({0} : Finset (Fin 2)).card (Finset.univ \ ({0} : Finset (Fin 2))).card = 1 := by
      decide
    rw [hcard] at hle
    rw [hmin]
    omega
  · have hle := evalDim_le_card_pow (ZMod 2) ({0, 1} : Finset (Fin 4))
      (evalUAlgHom ({0, 1} : Finset (Fin 4)) (ks15HardPoly (ZMod 2) 2 2))
    rw [ZMod.card] at hle
    have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    have hmin : min ({0, 1} : Finset (Fin 4)).card (Finset.univ \ ({0, 1} : Finset (Fin 4))).card = 2 := by
      decide
    rw [hcard] at hle
    rw [hmin]
    omega

end Lemma5Vandermonde

end PNP.KS15MultiKicHardPolyCore
