/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AFSSV16InterleavingAndReadKPIT
import PNP.NonCommutativeFormulaAndABPCore
import PNP.ROABPAndEvalDimensionCore
import PNP.RazShpilkaDeterministicNCPIT
import PNP.Schutz61EquivAndKleeneTheorem
import PNP.Schutz61WeightedAutomataCore

/-!
# Rational Identity Testing for ABPs with Inverses of Affine Linear Forms (`ACDM20` Theorem 1)

This module formalizes Section 3 (`Lemma 10`, `Lemma 11`, `Claim 12`, `Claim 13`, and `Theorem 1`)
of V. Arvind, Abhranil Chatterjee, Rajit Datta, and Partha Mukhopadhyay, *"A Special Case of
Rational Identity Testing and the Brešar-Klep Theorem"* (*MFCS 2020*, LIPIcs Vol. 170,
pp. 10:1–10:14, `https://doi.org/10.4230/LIPIcs.MFCS.2020.10`), with zero external black boxes:

1. **Affine Linear Forms & Moment-Curve Shift (`Lemma 10`, `acdm20_lemma10_moment_curve`):**
   - Formalizes affine linear forms `AffineLF F n`, linear shifts `x_j ↦ α_j - x_j`, and an
     explicit `nr + 1`-point moment curve hitting every list of `r` nonzero affine linear forms
     over any field `F` with `|F| ≥ n * r + 1`.
2. **Generalized Layered ABPs with Inverted Affine Linear Forms (`InvLinearABP`):**
   - Models multi-edge layered ABPs whose edges carry either an affine linear form `L` or its
     multiplicative inverse `L⁻¹`, explicitly enforcing `ValidInvForms` (`L ≠ 0` on every `.inv`
     edge so the domain of definition is nonempty).
   - Evaluates `InvLinearABP` in any `F`-algebra `S` (`evalInAlg`), defines matrix identity
     (`IsZeroInFreeSkewField`: nonempty domain and zero matrix output at every defined matrix
     substitution), and constructs the `ε`-free `WFA (Fin n) F W` (`shiftedWFA`, `W = s`) via
     exact nilpotent `ε`-elimination (`A₀ ^ (2 * d + 1) = 0`, `Claim 12`).
3. **Zero-Analysis `Claim 13` over `M_t(F⟦T⟧)` (`acdm20_claim13_eval_nonzero_iff_wfa_nonzero`):**
   - Replaces the paper's analytic Neumann-series spectral-norm argument (`Fact 1` over `ℚ`) by a
     formal `PowerSeries` inverse `(I_t - T • N)⁻¹ = ∑_{k ≥ 0} T^k N^k` in `M_t(F⟦T⟧)` paired
     with polynomial denominator clearing `D(T) = ∏_e det(I_t - T • N_e) ∈ F[T]`, holding over
     every `[Field F]` without spectral-norm or analytic hypotheses.
   - Uses Schützenberger's theorem (`Schutz61EquivAndKleeneTheorem.wfaSeries_eq_zero_iff_lt`) and
     the `(|w| + 1) × (|w| + 1)` path automaton to prove exact equivalence (`Lemma 11`,
     `acdm20_lemma11_zero_iff_wfa_zero`).
4. **Deterministic White-Box & Black-Box `Theorem 1` (`acdm20_thm1_whitebox_pit`,
   `acdm20_thm1_blackbox_pit`):**
   - White-box: compiles each length-`ℓ < W` slice of `shiftedWFA` to `HomogNCABP F n ℓ W` and
     runs `RazShpilkaDeterministicNCPIT.razShpilkaZeroTest` in `poly(n, s)` field operations.
   - Black-box: compiles each length-`ℓ < W` slice to a shared-order `SetMultilinear` `ROABP`
     of width `2 * W` and evaluates `A` on `W × W` superdiagonal nilpotent matrices `α_i I_W - h_i`
     built from `AFSSV16InterleavingAndReadKPIT.ggRoabpHittingSet` in `(ns)^{O(log(ns))}` queries.
-/

set_option autoImplicit false

namespace PNP.ACDM20InverseLinearABPRITCore

open scoped BigOperators Matrix Polynomial
open PNP.NonCommutativeFormulaAndABP
open PNP.RazShpilkaDeterministicNCPIT
open PNP.ROABPAndEvalDimension
open PNP.AFSSV16InterleavingAndReadKPIT
open PNP.Schutz61WeightedAutomataCore
open PNP.Schutz61EquivAndKleeneTheorem

/-! ## Section 1: Affine Linear Forms, Moment Curve (`Lemma 10`), and Shift Maps -/

section AffineLinearForms

/-- An `n`-variate affine linear form `const + ∑ i, coeff i * x_i` over `F`. -/
structure AffineLF (F : Type*) (n : Nat) where
  -- Constant term `c₀`.
  const : F
  -- Variable coefficients `c₁, ..., c_n`.
  coeff : Fin n → F
  deriving DecidableEq

/-- Pointwise scalar evaluation of an `AffineLF F n` at `x : Fin n → F`. -/
def AffineLF.eval {F : Type*} [CommSemiring F] {n : Nat} (L : AffineLF F n) (x : Fin n → F) :
    F :=
  L.const + ∑ i : Fin n, L.coeff i * x i

/-- Universal `F`-algebra evaluation of an `AffineLF F n` at `x : Fin n → S`. -/
def AffineLF.evalAlg {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S] {n : Nat}
    (L : AffineLF F n) (x : Fin n → S) : S :=
  algebraMap F S L.const + ∑ i : Fin n, algebraMap F S (L.coeff i) * x i

/-- Specialization of `AffineLF.evalAlg` to the base ring `F` equals `AffineLF.eval`. -/
@[simp]
theorem AffineLF.evalAlg_self {F : Type*} [CommRing F] {n : Nat} (L : AffineLF F n)
    (x : Fin n → F) : L.evalAlg x = L.eval x := by
  simp [AffineLF.evalAlg, AffineLF.eval]

/-- `F`-algebra homomorphisms commute with `AffineLF.evalAlg`. -/
theorem AffineLF.map_evalAlg {F S T : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    [Ring T] [Algebra F T] {n : Nat} (ψ : S →ₐ[F] T) (L : AffineLF F n) (x : Fin n → S) :
    ψ (L.evalAlg x) = L.evalAlg (fun i => ψ (x i)) := by
  simp only [AffineLF.evalAlg, map_add, map_sum, map_mul, AlgHom.commutes]

/-- Predicate asserting that `L : AffineLF F n` is not the identically zero affine form. -/
def AffineLF.IsNonzero {F : Type*} [Zero F] {n : Nat} (L : AffineLF F n) : Prop :=
  L.const ≠ 0 ∨ ∃ i : Fin n, L.coeff i ≠ 0

/-- Linear shift `x_j ↦ α_j - x_j` applied to an affine linear form `L`. -/
def AffineLF.shift {F : Type*} [CommRing F] {n : Nat} (α : Fin n → F) (L : AffineLF F n) :
    AffineLF F n where
  const := L.eval α
  coeff := fun i => -L.coeff i

/-- Evaluating `L.shift α` at `x` equals evaluating `L` at `α - x`. -/
theorem AffineLF.shift_evalAlg {F S : Type*} [CommRing F] [Ring S] [Algebra F S] {n : Nat}
    (α : Fin n → F) (L : AffineLF F n) (x : Fin n → S) :
    (L.shift α).evalAlg x = L.evalAlg (fun i => algebraMap F S (α i) - x i) := by
  simp only [AffineLF.shift, AffineLF.evalAlg, AffineLF.eval, map_add, map_sum, map_mul,
    mul_sub, map_neg, neg_mul]
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel

/-- Normalized homogeneous linear form `L̃(x) = ∑ (L.coeff i / L.eval α) * x_i` after shifting by
`α` so that `(L.shift α)(x) = L(α) * (1 - L̃(x))`. -/
def AffineLF.normalizedHomCoeff {F : Type*} [Field F] {n : Nat} (α : Fin n → F)
    (L : AffineLF F n) (i : Fin n) : F :=
  L.coeff i / L.eval α

/-- Universal `F`-algebra evaluation of the homogeneous form `L̃(x)`. -/
def AffineLF.evalNormHomAlg {F S : Type*} [Field F] [Ring S] [Algebra F S] {n : Nat}
    (L : AffineLF F n) (α : Fin n → F) (x : Fin n → S) : S :=
  ∑ i : Fin n, algebraMap F S (L.normalizedHomCoeff α i) * x i

/-- `F`-algebra homomorphisms commute with `AffineLF.evalNormHomAlg`. -/
theorem AffineLF.map_evalNormHomAlg {F S T : Type*} [Field F] [Ring S] [Algebra F S]
    [Ring T] [Algebra F T] {n : Nat} (ψ : S →ₐ[F] T) (L : AffineLF F n) (α : Fin n → F)
    (x : Fin n → S) :
    ψ (L.evalNormHomAlg α x) = L.evalNormHomAlg α (fun i => ψ (x i)) := by
  simp only [AffineLF.evalNormHomAlg, map_sum, map_mul, AlgHom.commutes]

/-- Key algebraic factorization `(L.shift α).evalAlg x = L(α) • (1 - L̃(x))` whenever
`L.eval α ≠ 0`. -/
theorem AffineLF.shift_evalAlg_eq_factor {F S : Type*} [Field F] [Ring S] [Algebra F S] {n : Nat}
    (α : Fin n → F) (L : AffineLF F n) (hα : L.eval α ≠ 0) (x : Fin n → S) :
    (L.shift α).evalAlg x = algebraMap F S (L.eval α) * (1 - L.evalNormHomAlg α x) := by
  simp only [AffineLF.shift, AffineLF.evalAlg, AffineLF.evalNormHomAlg,
    AffineLF.normalizedHomCoeff, mul_sub, mul_one, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hα, map_neg, neg_mul]

/-- The `n`-dimensional moment curve point `(β^1, β^2, ..., β^n)`. -/
def momentCurvePoint {F : Type*} [Monoid F] (n : Nat) (β : F) : Fin n → F :=
  fun j => β ^ (j.val + 1)

/-- Explicit finite subset `momentCurveSet n B ⊆ F^n` of cardinality `≤ B.card`. -/
def momentCurveSet {F : Type*} [Monoid F] [DecidableEq F] (n : Nat) (B : Finset F) :
    Finset (Fin n → F) :=
  B.image (momentCurvePoint n)

/-- Cardinality of `momentCurveSet n B` is bounded by `B.card`. -/
theorem card_momentCurveSet_le {F : Type*} [Monoid F] [DecidableEq F] (n : Nat) (B : Finset F) :
    (momentCurveSet n B).card ≤ B.card :=
  Finset.card_image_le

/-- Univariate polynomial `L(T, T^2, ..., T^n) ∈ F[T]` obtained by restricting `L` to the
moment curve. -/
noncomputable def AffineLF.momentPoly {F : Type*} [CommRing F] {n : Nat} (L : AffineLF F n) :
    Polynomial F :=
  Polynomial.C L.const + ∑ j : Fin n, Polynomial.C (L.coeff j) * Polynomial.X ^ (j.val + 1)

/-- Evaluating `L.momentPoly` at `β : F` equals `L.eval (momentCurvePoint n β)`. -/
@[simp]
theorem AffineLF.eval_momentPoly {F : Type*} [CommRing F] {n : Nat} (L : AffineLF F n) (β : F) :
    L.momentPoly.eval β = L.eval (momentCurvePoint n β) := by
  simp [AffineLF.momentPoly, AffineLF.eval, momentCurvePoint, Polynomial.eval_finsetSum]

/-- Degree of `L.momentPoly` is at most `n`. -/
theorem AffineLF.natDegree_momentPoly_le {F : Type*} [CommRing F] {n : Nat} (L : AffineLF F n) :
    L.momentPoly.natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  simp only [AffineLF.momentPoly, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hkj : k ≠ j.val + 1 := by have := j.isLt; omega
  simp [hkj]

/-- If `L` is nonzero (`L.IsNonzero`), then `L.momentPoly ≠ 0`. -/
theorem AffineLF.momentPoly_ne_zero {F : Type*} [CommRing F] [Nontrivial F] {n : Nat}
    {L : AffineLF F n} (hL : L.IsNonzero) : L.momentPoly ≠ 0 := by
  intro h0
  rcases hL with hc | ⟨i, hi⟩
  · have hcoeff0 := congrArg (fun p : Polynomial F => p.coeff 0) h0
    simp only [AffineLF.momentPoly, Polynomial.coeff_add, Polynomial.coeff_C, ite_true,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff0
    have hsum : ∑ j : Fin n, (if (0 : Nat) = j.val + 1 then L.coeff j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    rw [hsum, add_zero] at hcoeff0
    exact hc hcoeff0
  · have hcoeff := congrArg (fun p : Polynomial F => p.coeff (i.val + 1)) h0
    simp only [AffineLF.momentPoly, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
    have h0' : (if i.val + 1 = 0 then L.const else 0) = 0 := by simp
    rw [h0', zero_add, Finset.sum_eq_single i] at hcoeff
    · simp at hcoeff; exact hi hcoeff
    · intro j _ hj
      have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- **ACDM20 Lemma 10 (`acdm20_lemma10_moment_curve`):**
For any field `F`, any finite list `ls` of nonzero `n`-variate affine linear forms, and any finite
subset `B : Finset F` with `n * ls.length + 1 ≤ B.card`, there exists a point
`α ∈ momentCurveSet n B` such that `L.eval α ≠ 0` for every `L ∈ ls`. -/
theorem acdm20_lemma10_moment_curve {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (ls : List (AffineLF F n)) (hls : ∀ L ∈ ls, L.IsNonzero) (B : Finset F)
    (hB : n * ls.length + 1 ≤ B.card) :
    ∃ α ∈ momentCurveSet n B, ∀ L ∈ ls, L.eval α ≠ 0 := by
  let zeros : Finset F := ls.foldr (fun L acc => B.filter (fun β => L.eval (momentCurvePoint n β) = 0) ∪ acc) ∅
  have hzeros_card : zeros.card ≤ n * ls.length := by
    have hgen : ∀ (ms : List (AffineLF F n)), (∀ L ∈ ms, L.IsNonzero) →
        (ms.foldr (fun L acc => B.filter (fun β => L.eval (momentCurvePoint n β) = 0) ∪ acc) ∅).card ≤
          n * ms.length := by
      intro ms hms
      induction ms with
      | nil => simp
      | cons L rest ih =>
        simp only [List.foldr_cons, List.length_cons]
        have hLnz := hms L List.mem_cons_self
        have hrest := ih fun M hM => hms M (List.mem_cons_of_mem L hM)
        have hroot_le : (B.filter (fun β => L.eval (momentCurvePoint n β) = 0)).card ≤ n := by
          have hsub : B.filter (fun β => L.eval (momentCurvePoint n β) = 0) ⊆
              L.momentPoly.roots.toFinset := by
            intro β hβ
            rw [Finset.mem_filter] at hβ
            rw [Multiset.mem_toFinset, Polynomial.mem_roots (L.momentPoly_ne_zero hLnz)]
            simpa using hβ.2
          calc (B.filter (fun β => L.eval (momentCurvePoint n β) = 0)).card
              ≤ L.momentPoly.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ L.momentPoly.roots.card := Multiset.toFinset_card_le _
            _ ≤ L.momentPoly.natDegree := Polynomial.card_roots' _
            _ ≤ n := L.natDegree_momentPoly_le
        have hunion := Finset.card_union_le
          (B.filter (fun β => L.eval (momentCurvePoint n β) = 0))
          (rest.foldr (fun L acc => B.filter (fun β => L.eval (momentCurvePoint n β) = 0) ∪ acc) ∅)
        calc _ ≤ _ := hunion
          _ ≤ n + n * rest.length := Nat.add_le_add hroot_le hrest
          _ = n * (rest.length + 1) := by ring
    exact hgen ls hls
  have hlt : zeros.card < B.card := lt_of_le_of_lt hzeros_card (by omega)
  have hex : ∃ β ∈ B, β ∉ zeros := by
    by_contra hall
    push Not at hall
    exact not_le_of_gt hlt (Finset.card_le_card hall)
  obtain ⟨β, hβB, hβnot⟩ := hex
  refine ⟨momentCurvePoint n β, Finset.mem_image.mpr ⟨β, hβB, rfl⟩, fun L hL hev0 => ?_⟩
  apply hβnot
  have hmem_fold : ∀ (ms : List (AffineLF F n)) (L : AffineLF F n),
      L ∈ ms → L.eval (momentCurvePoint n β) = 0 →
      β ∈ ms.foldr (fun M acc => B.filter (fun γ => M.eval (momentCurvePoint n γ) = 0) ∪ acc) ∅ := by
    intro ms L hLm hL0
    induction ms with
    | nil => cases hLm
    | cons M rest ih =>
      simp only [List.foldr_cons, Finset.mem_union]
      rcases List.mem_cons.mp hLm with rfl | hrest
      · exact Or.inl (Finset.mem_filter.mpr ⟨hβB, hL0⟩)
      · exact Or.inr (ih hrest)
  exact hmem_fold ls L hL hev0

end AffineLinearForms

/-! ## Section 2: Generalized ABPs with Inverted Linear Forms & `ε`-Free `WFA` -/

section InvLinearABPModel

/-- Label on a multi-edge of a generalized ABP: either an affine linear form `L` or its
multiplicative inverse `L⁻¹`. -/
inductive EdgeLabel (F : Type*) (n : Nat) : Type _ where
  -- Non-inverted affine linear form edge label `L`.
  | lin (L : AffineLF F n) : EdgeLabel F n
  -- Inverted affine linear form edge label `L⁻¹`.
  | inv (L : AffineLF F n) : EdgeLabel F n
  deriving DecidableEq

/-- A directed multi-edge from layer `ℓ` (`src : Fin w₁`) to layer `ℓ + 1` (`dst : Fin w₂`)
carrying an `EdgeLabel F n`. -/
structure LayeredEdge (F : Type*) (n w₁ w₂ : Nat) : Type _ where
  -- Source vertex in layer `ℓ`.
  src : Fin w₁
  -- Target vertex in layer `ℓ + 1`.
  dst : Fin w₂
  -- Edge label (`L` or `L⁻¹`).
  label : EdgeLabel F n
  deriving DecidableEq

/-- Generalized layered algebraic branching program (`InvLinearABP F n d`) of depth `d` whose
multi-edges are labeled by affine linear forms or inverses of affine linear forms over `F`. -/
structure InvLinearABP (F : Type*) (n d : Nat) : Type _ where
  -- Number of vertices in each layer `0, ..., d`.
  width : Fin (d + 1) → Nat
  -- Initial weights on layer `0`.
  startVec : Fin (width 0) → F
  -- List of multi-edges from layer `ℓ` to layer `ℓ + 1`.
  edges : (ℓ : Fin d) → List (LayeredEdge F n (width ℓ.castSucc) (width ℓ.succ))
  -- Accepting weights on layer `d`.
  acceptVec : Fin (width (Fin.last d)) → F

/-- Total vertex count across all layers `0, ..., d`. -/
def InvLinearABP.numNodes {F : Type*} {n d : Nat} (A : InvLinearABP F n d) : Nat :=
  ∑ k : Fin (d + 1), A.width k

/-- Total multi-edge count across all transitions `0, ..., d - 1`. -/
def InvLinearABP.numEdges {F : Type*} {n d : Nat} (A : InvLinearABP F n d) : Nat :=
  ∑ ℓ : Fin d, (A.edges ℓ).length

/-- Syntactic size `numNodes + numEdges` of `A : InvLinearABP F n d`. -/
def InvLinearABP.size {F : Type*} {n d : Nat} (A : InvLinearABP F n d) : Nat :=
  A.numNodes + A.numEdges

/-- List of all affine linear forms appearing inverted (`L⁻¹`) on edges of `A`. -/
def InvLinearABP.invForms {F : Type*} {n d : Nat} (A : InvLinearABP F n d) :
    List (AffineLF F n) :=
  (List.finRange d).flatMap fun ℓ =>
    (A.edges ℓ).filterMap fun e =>
      match e.label with
      | .lin _ => none
      | .inv L => some L

/-- Bound on the number of inverted edge labels: `A.invForms.length ≤ A.numEdges`. -/
theorem InvLinearABP.invForms_length_le_numEdges {F : Type*} {n d : Nat}
    (A : InvLinearABP F n d) : A.invForms.length ≤ A.numEdges := by
  unfold InvLinearABP.invForms InvLinearABP.numEdges
  have hflat : ∀ (ls : List (Fin d)) (f : Fin d → List (AffineLF F n)),
      (ls.flatMap f).length = (ls.map fun ℓ => (f ℓ).length).sum := by
    intro ls f
    induction ls with
    | nil => simp
    | cons a tl ih => simp [List.flatMap_cons, ih]
  rw [hflat]
  have hsum : ∀ (g : Fin d → Nat),
      ((List.finRange d).map g).sum = ∑ ℓ : Fin d, g ℓ := by
    intro g
    have hlen : ∀ (m : List (Fin d)), (m.map g).sum = ∑ i : Fin m.length, g (m.get i) := by
      intro m
      induction m with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.length_cons]
        symm
        rw [Fin.sum_univ_succ]
        simp
    rw [hlen, ← Equiv.sum_comp (finCongr List.length_finRange) g]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  change ((List.finRange d).map fun ℓ => ((A.edges ℓ).filterMap _).length).sum ≤ _
  rw [hsum]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  exact List.length_filterMap_le _ _

/-- Validity invariant (`ValidInvForms`) restricting `InvLinearABP` to nonzero inverted linear
forms `L ≠ 0` so that the rational expression has a nonempty domain of definition. -/
def InvLinearABP.ValidInvForms {F : Type*} [Zero F] {n d : Nat} (A : InvLinearABP F n d) :
    Prop :=
  ∀ L ∈ A.invForms, L.IsNonzero

/-- Domain of definition of `A` in an `F`-algebra `S`: every inverted edge linear form evaluates
to a unit in `S`. -/
def InvLinearABP.DefinedInAlg {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S] {n d : Nat}
    (A : InvLinearABP F n d) (x : Fin n → S) : Prop :=
  ∀ L ∈ A.invForms, IsUnit (L.evalAlg x)

/-- `F`-algebra homomorphisms preserve `InvLinearABP.DefinedInAlg`. -/
theorem InvLinearABP.DefinedInAlg.map_algHom {F S T : Type*} [CommSemiring F] [Ring S]
    [Algebra F S] [Ring T] [Algebra F T] {n d : Nat} (ψ : S →ₐ[F] T)
    {A : InvLinearABP F n d} {x : Fin n → S} (hx : A.DefinedInAlg x) :
    A.DefinedInAlg (fun i => ψ (x i)) := by
  intro L hL
  rw [← L.map_evalAlg ψ x]
  exact (hx L hL).map ψ

/-- Shift an `InvLinearABP` by `α : Fin n → F` via `x_j ↦ α_j - x_j`. -/
def InvLinearABP.shift {F : Type*} [CommRing F] {n d : Nat} (α : Fin n → F)
    (A : InvLinearABP F n d) : InvLinearABP F n d where
  width := A.width
  startVec := A.startVec
  edges ℓ := (A.edges ℓ).map fun e =>
    { src := e.src
      dst := e.dst
      label := match e.label with
        | .lin L => .lin (L.shift α)
        | .inv L => .inv (L.shift α) }
  acceptVec := A.acceptVec

/-- Single edge evaluation in an `F`-algebra `S` (using `Ring.inverse` on inverted edges). -/
noncomputable def EdgeLabel.evalInAlg {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n : Nat} (lbl : EdgeLabel F n) (x : Fin n → S) : S :=
  match lbl with
  | .lin L => L.evalAlg x
  | .inv L => Ring.inverse (L.evalAlg x)

private lemma map_ring_inverse_of_isUnit {F S T : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    [Ring T] [Algebra F T] (ψ : S →ₐ[F] T) {a : S} (ha : IsUnit a) :
    ψ (Ring.inverse a) = Ring.inverse (ψ a) := by
  have hL : Ring.inverse (ψ a) * ψ a = 1 := Ring.inverse_mul_cancel (ψ a) (ha.map ψ)
  have hR : ψ a * ψ (Ring.inverse a) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel a ha, map_one]
  calc
    ψ (Ring.inverse a) = 1 * ψ (Ring.inverse a) := (one_mul _).symm
    _ = (Ring.inverse (ψ a) * ψ a) * ψ (Ring.inverse a) := by rw [hL]
    _ = Ring.inverse (ψ a) * (ψ a * ψ (Ring.inverse a)) := mul_assoc _ _ _
    _ = Ring.inverse (ψ a) * 1 := by rw [hR]
    _ = Ring.inverse (ψ a) := mul_one _

/-- Whenever `lbl` is either `.lin` or `.inv L` with `IsUnit (L.evalAlg x)`, `F`-algebra
homomorphisms preserve `lbl.evalInAlg x`. -/
theorem EdgeLabel.map_evalInAlg {F S T : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    [Ring T] [Algebra F T] {n : Nat} (ψ : S →ₐ[F] T) {lbl : EdgeLabel F n} {x : Fin n → S}
    (hx : ∀ L, lbl = .inv L → IsUnit (L.evalAlg x)) :
    ψ (lbl.evalInAlg x) = lbl.evalInAlg (fun i => ψ (x i)) := by
  cases lbl with
  | lin L => exact L.map_evalAlg ψ x
  | inv L =>
    simp only [EdgeLabel.evalInAlg]
    rw [← L.map_evalAlg ψ x]
    exact map_ring_inverse_of_isUnit ψ (hx L rfl)

/-- Layer-`ℓ` transition matrix of `A` at `x : Fin n → S`. -/
noncomputable def InvLinearABP.layerMatInAlg {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) (ℓ : Fin d) :
    Matrix (Fin (A.width ℓ.castSucc)) (Fin (A.width ℓ.succ)) S :=
  Matrix.of fun u v =>
    ((A.edges ℓ).map fun e => if e.src = u ∧ e.dst = v then e.label.evalInAlg x else 0).sum

/-- Reindexed layer-`ℓ` transition matrix at `ℓ : Nat` (`hℓ : ℓ < d`) with explicit `Fin (d + 1)`
indices `⟨ℓ, _⟩` and `⟨ℓ + 1, _⟩`. -/
noncomputable def InvLinearABP.layerMatAtInAlg {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) (ℓ : Nat) (hℓ : ℓ < d) :
    Matrix (Fin (A.width ⟨ℓ, by omega⟩)) (Fin (A.width ⟨ℓ + 1, by omega⟩)) S :=
  Matrix.reindex
    (finCongr (congrArg A.width (Fin.ext rfl)))
    (finCongr (congrArg A.width (Fin.ext rfl)))
    (A.layerMatInAlg x ⟨ℓ, hℓ⟩)

/-- Path matrix product starting at layer `ℓ₁` for `m` steps (`ℓ₁ + m ≤ d`) in
`InvLinearABP.evalInAlg`. -/
noncomputable def InvLinearABP.segMatInAlg {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) (ℓ₁ : Nat) :
    (m : Nat) → (hm : ℓ₁ + m ≤ d) →
    Matrix (Fin (A.width ⟨ℓ₁, by omega⟩)) (Fin (A.width ⟨ℓ₁ + m, by omega⟩)) S
  | 0, _ => 1
  | m + 1, hm =>
    A.segMatInAlg x ℓ₁ m (by omega) * A.layerMatAtInAlg x (ℓ₁ + m) hm

/-- Prefix matrix product from layer `0` to layer `d` in `InvLinearABP.evalInAlg`. -/
noncomputable def InvLinearABP.prefixMatInAlg {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) :
    Matrix (Fin (A.width 0)) (Fin (A.width (Fin.last d))) S :=
  Matrix.reindex (Equiv.refl _) (finCongr (congrArg A.width (Fin.ext (by simp))))
    (A.segMatInAlg x 0 d (by omega))

/-- Total `F`-algebra evaluation `startVec ᵥ* segMat(0, d) *ᵥ acceptVec` of `A : InvLinearABP F n d`
at `x : Fin n → S`. -/
noncomputable def InvLinearABP.evalInAlg {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) : S :=
  (Matrix.vecMul (fun u => algebraMap F S (A.startVec u)) (A.prefixMatInAlg x)) ⬝ᵥ
    (fun v => algebraMap F S (A.acceptVec v))

/-- Whenever `A.DefinedInAlg x` holds, `evalInAlg` at `(α - x)` for `A` equals `evalInAlg` at
`x` for `A.shift α`. -/
theorem InvLinearABP.evalInAlg_shift {F S : Type*} [CommRing F] [Ring S] [Algebra F S] {n d : Nat}
    (α : Fin n → F) (A : InvLinearABP F n d) (x : Fin n → S) :
    (A.shift α).evalInAlg x = A.evalInAlg (fun i => algebraMap F S (α i) - x i) := by
  have hlayer : ∀ ℓ : Fin d,
      (A.shift α).layerMatInAlg x ℓ = A.layerMatInAlg (fun i => algebraMap F S (α i) - x i) ℓ := by
    intro ℓ
    ext u v
    change (((A.shift α).edges ℓ).map fun e =>
        if e.src = u ∧ e.dst = v then e.label.evalInAlg x else 0).sum =
      ((A.edges ℓ).map fun e =>
        if e.src = u ∧ e.dst = v then e.label.evalInAlg (fun i => algebraMap F S (α i) - x i)
        else 0).sum
    dsimp only [InvLinearABP.shift]
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    rcases e with ⟨src, dst, lbl⟩
    dsimp only [Function.comp_apply]
    cases lbl with
    | lin L => simp [EdgeLabel.evalInAlg, L.shift_evalAlg]
    | inv L => simp [EdgeLabel.evalInAlg, L.shift_evalAlg]
  have hlayerAt : ∀ (ℓ : Nat) (hℓ : ℓ < d),
      (A.shift α).layerMatAtInAlg x ℓ hℓ =
        A.layerMatAtInAlg (fun i => algebraMap F S (α i) - x i) ℓ hℓ := by
    intro ℓ hℓ
    simp only [InvLinearABP.layerMatAtInAlg, hlayer ⟨ℓ, hℓ⟩]
    rfl
  have hseg : ∀ (ℓ₁ m : Nat) (hm : ℓ₁ + m ≤ d),
      (A.shift α).segMatInAlg x ℓ₁ m hm =
        A.segMatInAlg (fun i => algebraMap F S (α i) - x i) ℓ₁ m hm := by
    intro ℓ₁ m
    induction m with
    | zero => intro hm; rfl
    | succ m ih =>
      intro hm
      simp only [InvLinearABP.segMatInAlg]
      rw [ih (by omega), hlayerAt (ℓ₁ + m) hm]
      rfl
  unfold InvLinearABP.evalInAlg InvLinearABP.prefixMatInAlg
  rw [hseg 0 d (by omega)]
  rfl

/-- `F`-algebra homomorphisms preserve `InvLinearABP.evalInAlg` whenever `A.DefinedInAlg x`. -/
theorem InvLinearABP.map_evalInAlg {F S T : Type*} [CommRing F] [Ring S] [Algebra F S]
    [Ring T] [Algebra F T] {n d : Nat} (ψ : S →ₐ[F] T) (A : InvLinearABP F n d)
    {x : Fin n → S} (hx : A.DefinedInAlg x) :
    ψ (A.evalInAlg x) = A.evalInAlg (fun i => ψ (x i)) := by
  have hinv_edge : ∀ (ℓ : Fin d) (e : LayeredEdge F n (A.width ℓ.castSucc) (A.width ℓ.succ)),
      e ∈ A.edges ℓ → ∀ L, e.label = .inv L → IsUnit (L.evalAlg x) := by
    intro ℓ e he L hL
    apply hx L
    unfold InvLinearABP.invForms
    refine List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ, List.mem_filterMap.mpr ⟨e, he, ?_⟩⟩
    rw [hL]
  have hlayer : ∀ ℓ : Fin d,
      (A.layerMatInAlg x ℓ).map ψ = A.layerMatInAlg (fun i => ψ (x i)) ℓ := by
    intro ℓ
    ext u v
    change ψ (((A.edges ℓ).map fun e => if e.src = u ∧ e.dst = v then e.label.evalInAlg x else 0).sum) =
      ((A.edges ℓ).map fun e =>
        if e.src = u ∧ e.dst = v then e.label.evalInAlg (fun i => ψ (x i)) else 0).sum
    have hmap_sum : ∀ (es : List (LayeredEdge F n (A.width ℓ.castSucc) (A.width ℓ.succ))),
        (∀ e ∈ es, ∀ L, e.label = .inv L → IsUnit (L.evalAlg x)) →
        ψ ((es.map fun e => if e.src = u ∧ e.dst = v then e.label.evalInAlg x else 0).sum) =
          (es.map fun e =>
            if e.src = u ∧ e.dst = v then e.label.evalInAlg (fun i => ψ (x i)) else 0).sum := by
      intro es hes
      induction es with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons, map_add]
        rw [ih fun e' he' => hes e' (List.mem_cons_of_mem e he')]
        congr 1
        split_ifs
        · exact e.label.map_evalInAlg ψ (hes e List.mem_cons_self)
        · exact map_zero ψ
    exact hmap_sum (A.edges ℓ) (hinv_edge ℓ)
  have hlayerAt : ∀ (ℓ : Nat) (hℓ : ℓ < d),
      (A.layerMatAtInAlg x ℓ hℓ).map ψ = A.layerMatAtInAlg (fun i => ψ (x i)) ℓ hℓ := by
    intro ℓ hℓ
    ext u v
    have hm := congrArg (fun M => M
      ((finCongr (congrArg A.width (Fin.ext rfl))).symm u)
      ((finCongr (congrArg A.width (Fin.ext rfl))).symm v)) (hlayer ⟨ℓ, hℓ⟩)
    simpa [InvLinearABP.layerMatAtInAlg, Matrix.reindex_apply, Matrix.map_apply] using hm
  have hseg : ∀ (ℓ₁ m : Nat) (hm : ℓ₁ + m ≤ d),
      (A.segMatInAlg x ℓ₁ m hm).map ψ =
        A.segMatInAlg (fun i => ψ (x i)) ℓ₁ m hm := by
    intro ℓ₁ m
    induction m with
    | zero =>
      intro hm
      ext u v
      simp only [InvLinearABP.segMatInAlg, Matrix.map_apply, Matrix.one_apply]
      split_ifs
      · simp
      · simp
    | succ m ih =>
      intro hm
      simp only [InvLinearABP.segMatInAlg]
      have hmul : ((A.segMatInAlg x ℓ₁ m (by omega)) * (A.layerMatAtInAlg x (ℓ₁ + m) hm)).map ψ =
          (A.segMatInAlg x ℓ₁ m (by omega)).map ψ * (A.layerMatAtInAlg x (ℓ₁ + m) hm).map ψ := by
        ext u v; simp [Matrix.mul_apply, map_sum, map_mul]
      rw [hmul, ih (by omega), hlayerAt (ℓ₁ + m) hm]
  have hpref : (A.prefixMatInAlg x).map ψ = A.prefixMatInAlg (fun i => ψ (x i)) := by
    ext u v
    have hm := congrArg (fun M => M u ((finCongr (congrArg A.width (Fin.ext (by simp)))).symm v))
      (hseg 0 d (by omega))
    dsimp only [InvLinearABP.prefixMatInAlg, Matrix.map, Matrix.reindex, Matrix.submatrix,
      Matrix.of_apply, Equiv.coe_refl, id_eq] at hm ⊢
    exact hm
  unfold InvLinearABP.evalInAlg
  simp only [dotProduct, Matrix.vecMul, map_sum, map_mul, AlgHom.commutes]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  exact congrArg (fun M => M u v) hpref

/-- An `InvLinearABP F n d` is **identically zero in the free skew field `F⦓X⦔`**
(`IsZeroInFreeSkewField`) iff its domain of matrix substitutions is nonempty and it evaluates to
the zero matrix `0` at every matrix substitution `M ∈ (M_t(F))^n` (`t ≥ 1`) where it is defined. -/
def InvLinearABP.IsZeroInFreeSkewField {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) : Prop :=
  (∃ (t : Nat) (_ht : 0 < t) (M : Fin n → Matrix (Fin t) (Fin t) F), A.DefinedInAlg M) ∧
  (∀ (t : Nat) (M : Fin n → Matrix (Fin t) (Fin t) F),
    A.DefinedInAlg M → A.evalInAlg M = 0)

end InvLinearABPModel

/-! ## Section 3: Exact `ε`-Free `WFA` Construction (`Claim 12`) -/

section EpsilonFreeWFA

/-- Vertex index `(k, u)` in the shifted state space of an `InvLinearABP`. -/
abbrev ShiftNode {d : Nat} (width : Fin (d + 1) → Nat) : Type := Σ k : Fin (d + 1), Fin (width k)

/-- Edge-state index `(ℓ, idx)` allocated for inverted edges in the shifted `WFA`. -/
abbrev ShiftEdge {F : Type*} {n d : Nat} (A : InvLinearABP F n d) : Type :=
  Σ ℓ : Fin d, Fin (A.edges ℓ).length

/-- State space `Q = V ⊕ E` of the intermediate `ε`-automaton for `A : InvLinearABP F n d`, of
total cardinality `A.size = A.numNodes + A.numEdges`. -/
abbrev ShiftState {F : Type*} {n d : Nat} (A : InvLinearABP F n d) : Type :=
  ShiftNode A.width ⊕ ShiftEdge A

/-- Total cardinality of `ShiftState A` equals `A.size`. -/
theorem card_shiftState {F : Type*} {n d : Nat} (A : InvLinearABP F n d) :
    Fintype.card (ShiftState A) = A.size := by
  simp only [ShiftState, ShiftNode, ShiftEdge, InvLinearABP.size, InvLinearABP.numNodes,
    InvLinearABP.numEdges, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]

/-- Canonical equivalence `ShiftState A ≃ Fin A.size`. -/
noncomputable def shiftStateEquiv {F : Type*} {n d : Nat} (A : InvLinearABP F n d) :
    ShiftState A ≃ Fin A.size :=
  (Fintype.equivFin (ShiftState A)).trans (finCongr (card_shiftState A))

/-- Edge lookup helper at layer `ℓ` and index `idx : Fin (A.edges ℓ).length`. -/
def InvLinearABP.edgeAt {F : Type*} {n d : Nat} (A : InvLinearABP F n d)
    (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) :
    LayeredEdge F n (A.width ℓ.castSucc) (A.width ℓ.succ) :=
  let es := A.edges ℓ
  es[idx.val]

/-- Strictly increasing topological rank of each state in `ShiftState A`: layer nodes receive
even rank `2 * k` and edge states at layer `ℓ` receive odd rank `2 * ℓ + 1`. -/
def shiftRank {F : Type*} {n d : Nat} {A : InvLinearABP F n d} : ShiftState A → Nat
  | .inl ⟨k, _⟩ => 2 * k.val
  | .inr ⟨ℓ, _⟩ => 2 * ℓ.val + 1

/-- Every state in `ShiftState A` has rank at most `2 * d`. -/
theorem shiftRank_le {F : Type*} {n d : Nat} {A : InvLinearABP F n d} (q : ShiftState A) :
    shiftRank q ≤ 2 * d := by
  rcases q with ⟨k, _⟩ | ⟨ℓ, _⟩
  · have := k.isLt; simp only [shiftRank]; omega
  · have := ℓ.isLt; simp only [shiftRank]; omega

/-- Initial vector on `ShiftState A` supported on layer `0`. -/
def initQ {F : Type*} [Zero F] {n d : Nat} (A : InvLinearABP F n d) : ShiftState A → F
  | .inl ⟨k, u⟩ =>
    if hk : k.val = 0 then
      A.startVec (Fin.cast (congrArg A.width (Fin.ext (by simp [hk]))) u)
    else 0
  | .inr _ => 0

/-- Final vector on `ShiftState A` supported on layer `d`. -/
def finalQ {F : Type*} [Zero F] {n d : Nat} (A : InvLinearABP F n d) : ShiftState A → F
  | .inl ⟨k, v⟩ =>
    if hk : k.val = d then
      A.acceptVec (Fin.cast (congrArg A.width (Fin.ext (by simp [hk]))) v)
    else 0
  | .inr _ => 0

/-- Single-entry matrix having value `w` at `(p, q)` and `0` elsewhere. -/
def entryMat {Q R : Type*} [DecidableEq Q] [Zero R] (p q : Q) (w : R) : Matrix Q Q R :=
  Matrix.of fun r c => if r = p ∧ c = q then w else 0

/-- Coordinate lookup for the single-entry matrix `entryMat p q w`. -/
@[simp]
lemma entryMat_apply {Q R : Type*} [DecidableEq Q] [Zero R] (p q r c : Q) (w : R) :
    entryMat p q w r c = if r = p ∧ c = q then w else 0 := rfl

/-- Constant (`ε`) contribution of edge `(ℓ, idx)` of `A.shift α`. -/
noncomputable def edgeEpsMat {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) :
    Matrix (ShiftState A) (ShiftState A) F :=
  let e := A.edgeAt ℓ idx
  match e.label with
  | .lin L => entryMat (.inl ⟨ℓ.castSucc, e.src⟩) (.inl ⟨ℓ.succ, e.dst⟩) (L.eval α)
  | .inv L =>
    entryMat (.inl ⟨ℓ.castSucc, e.src⟩) (.inr ⟨ℓ, idx⟩) ((L.eval α)⁻¹) +
      entryMat (.inr ⟨ℓ, idx⟩) (.inl ⟨ℓ.succ, e.dst⟩) 1

/-- Variable `x_i` contribution of edge `(ℓ, idx)` of `A.shift α`. -/
noncomputable def edgeVarMat {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (ℓ : Fin d) (idx : Fin (A.edges ℓ).length)
    (i : Fin n) : Matrix (ShiftState A) (ShiftState A) F :=
  let e := A.edgeAt ℓ idx
  match e.label with
  | .lin L => entryMat (.inl ⟨ℓ.castSucc, e.src⟩) (.inl ⟨ℓ.succ, e.dst⟩) (-L.coeff i)
  | .inv L => entryMat (.inr ⟨ℓ, idx⟩) (.inr ⟨ℓ, idx⟩) (L.normalizedHomCoeff α i)

/-- Complete `ε`-transition matrix `A₀` on `ShiftState A`. -/
noncomputable def epsMat {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) : Matrix (ShiftState A) (ShiftState A) F :=
  ∑ ℓ : Fin d, ∑ idx : Fin (A.edges ℓ).length, edgeEpsMat A α ℓ idx

/-- Complete `x_i`-transition matrix `A_{x_i}` on `ShiftState A`. -/
noncomputable def varMat {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (i : Fin n) :
    Matrix (ShiftState A) (ShiftState A) F :=
  ∑ ℓ : Fin d, ∑ idx : Fin (A.edges ℓ).length, edgeVarMat A α ℓ idx i

private lemma epsMat_strictRank {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (p q : ShiftState A)
    (hpq : epsMat A α p q ≠ 0) : shiftRank p + 1 ≤ shiftRank q := by
  unfold epsMat at hpq
  simp only [Matrix.sum_apply] at hpq
  obtain ⟨ℓ, idx, hne⟩ : ∃ ℓ idx, edgeEpsMat A α ℓ idx p q ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hpq
    exact Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun idx _ => hall ℓ idx
  unfold edgeEpsMat at hne
  cases he : (A.edgeAt ℓ idx).label with
  | lin L =>
    rw [he] at hne
    simp only [entryMat_apply] at hne
    split_ifs at hne with h
    · rcases h with ⟨rfl, rfl⟩
      simp [shiftRank]
    · exact absurd rfl hne
  | inv L =>
    rw [he] at hne
    simp only [Matrix.add_apply, entryMat_apply] at hne
    by_cases h1 : p = .inl ⟨ℓ.castSucc, (A.edgeAt ℓ idx).src⟩ ∧ q = .inr ⟨ℓ, idx⟩
    · rcases h1 with ⟨rfl, rfl⟩
      simp [shiftRank]
    · by_cases h2 : p = .inr ⟨ℓ, idx⟩ ∧ q = .inl ⟨ℓ.succ, (A.edgeAt ℓ idx).dst⟩
      · rcases h2 with ⟨rfl, rfl⟩
        simp [shiftRank]; omega
      · simp [h1, h2] at hne

private lemma epsMat_pow_rank_le {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) :
    ∀ (k : Nat) (p q : ShiftState A),
      ((epsMat A α) ^ k) p q ≠ 0 → shiftRank p + k ≤ shiftRank q := by
  intro k
  induction k with
  | zero =>
    intro p q hpq
    simp only [pow_zero, Matrix.one_apply] at hpq
    split_ifs at hpq with h
    · subst h; omega
    · exact absurd rfl hpq
  | succ k ih =>
    intro p q hpq
    rw [pow_succ, Matrix.mul_apply] at hpq
    have hex : ∃ r : ShiftState A, ((epsMat A α) ^ k) p r * epsMat A α r q ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hpq (Finset.sum_eq_zero fun r _ => hall r)
    obtain ⟨r, hr⟩ := hex
    have hr1 : ((epsMat A α) ^ k) p r ≠ 0 := left_ne_zero_of_mul hr
    have hr2 : epsMat A α r q ≠ 0 := right_ne_zero_of_mul hr
    have h1 := ih p r hr1
    have h2 := epsMat_strictRank A α r q hr2
    omega

/-- Nilpotency of the `ε`-transition matrix `A₀`: `(epsMat A α) ^ (2 * d + 1) = 0`. -/
theorem epsMat_pow_eq_zero {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) :
    (epsMat A α) ^ (2 * d + 1) = 0 := by
  ext p q
  by_contra hne
  have h1 := epsMat_pow_rank_le A α (2 * d + 1) p q hne
  have h2 := shiftRank_le q
  omega

/-- Exact inverse `C₀ = ∑_{k < 2 * d + 1} A₀^k` of `I - A₀` (`Claim 12`). -/
noncomputable def epsElim {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) : Matrix (ShiftState A) (ShiftState A) F :=
  ∑ k ∈ Finset.range (2 * d + 1), (epsMat A α) ^ k

/-- `Claim 12` left inverse identity: `(1 - epsMat A α) * epsElim A α = 1`. -/
theorem one_sub_epsMat_mul_epsElim {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) :
    (1 - epsMat A α) * epsElim A α = 1 := by
  unfold epsElim
  rw [sub_mul, one_mul, Finset.mul_sum]
  have heq : (∑ x ∈ Finset.range (2 * d + 1), epsMat A α * (epsMat A α) ^ x) =
      ∑ k ∈ Finset.range (2 * d + 1), (epsMat A α) ^ (k + 1) :=
    Finset.sum_congr rfl fun k _ => (pow_succ' (epsMat A α) k).symm
  rw [heq]
  have htele : ∀ N : Nat, ∀ M : Matrix (ShiftState A) (ShiftState A) F,
      (∑ k ∈ Finset.range N, M ^ k) - ∑ k ∈ Finset.range N, M ^ (k + 1) = 1 - M ^ N := by
    intro N M
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        (∑ k ∈ Finset.range N, M ^ k + M ^ N) -
            (∑ k ∈ Finset.range N, M ^ (k + 1) + M ^ (N + 1))
          = ((∑ k ∈ Finset.range N, M ^ k) - ∑ k ∈ Finset.range N, M ^ (k + 1)) +
              (M ^ N - M ^ (N + 1)) := by abel
        _ = (1 - M ^ N) + (M ^ N - M ^ (N + 1)) := by rw [ih]
        _ = 1 - M ^ (N + 1) := by abel
  rw [htele (2 * d + 1) (epsMat A α), epsMat_pow_eq_zero, sub_zero]

/-- `Claim 12` right inverse identity: `epsElim A α * (1 - epsMat A α) = 1`. -/
theorem epsElim_mul_one_sub_epsMat {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) :
    epsElim A α * (1 - epsMat A α) = 1 := by
  have hcomm : epsElim A α * epsMat A α = epsMat A α * epsElim A α := by
    unfold epsElim
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Commute.pow_self (epsMat A α) k).eq
  calc
    epsElim A α * (1 - epsMat A α) = epsElim A α - epsElim A α * epsMat A α := by rw [mul_sub, mul_one]
    _ = epsElim A α - epsMat A α * epsElim A α := by rw [hcomm]
    _ = (1 - epsMat A α) * epsElim A α := by rw [sub_mul, one_mul]
    _ = 1 := one_sub_epsMat_mul_epsElim A α

/-- `ε`-free weighted finite automaton (`shiftedWFA A α : WFA (Fin n) F A.size`) realizing the
noncommutative series obtained by expanding `L⁻¹(α - x) = (L(α))⁻¹ ∑_{k ≥ 0} L̃(x)^k` (`Claim 12`). -/
noncomputable def shiftedWFA {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) : WFA (Fin n) F A.size where
  init := fun s => initQ A ((shiftStateEquiv A).symm s)
  trans := fun i =>
    Matrix.reindex (shiftStateEquiv A) (shiftStateEquiv A) (epsElim A α * varMat A α i)
  final := fun s => (epsElim A α *ᵥ finalQ A) ((shiftStateEquiv A).symm s)

/-- Auxiliary `ShiftState`-indexed word transition matrix of the `ε`-free `WFA`. -/
noncomputable def shiftTransWord {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) :
    List (Fin n) → Matrix (ShiftState A) (ShiftState A) F
  | [] => 1
  | i :: w => (epsElim A α * varMat A α i) * shiftTransWord A α w

/-- `wfaSeries (shiftedWFA A α) w` expressed directly on `ShiftState A`. -/
theorem wfaSeries_shiftedWFA_eq {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (w : List (Fin n)) :
    wfaSeries (shiftedWFA A α) w =
      initQ A ⬝ᵥ (shiftTransWord A α w *ᵥ (epsElim A α *ᵥ finalQ A)) := by
  have htw : (shiftedWFA A α).transWord w =
      Matrix.reindex (shiftStateEquiv A) (shiftStateEquiv A) (shiftTransWord A α w) := by
    induction w with
    | nil =>
      ext r c
      simp [WFA.transWord, shiftTransWord, Matrix.reindex_apply, Matrix.one_apply]
    | cons i w ih =>
      rw [WFA.transWord_cons, shiftTransWord, ih]
      dsimp only [shiftedWFA]
      ext r c
      simp only [Matrix.reindex_apply, Matrix.mul_apply, Matrix.submatrix_apply]
      exact (Fintype.sum_equiv (shiftStateEquiv A) _ _ fun k => by simp).symm
  unfold wfaSeries WFA.stateVec
  rw [htw]
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, shiftedWFA, Matrix.reindex_apply]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (shiftStateEquiv A).symm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp (shiftStateEquiv A).symm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp

private lemma segMatInAlg_cast {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) (ℓ₁ : Nat) {m₁ m₂ : Nat}
    (heq : m₁ = m₂) (h₁ : ℓ₁ + m₁ ≤ d) (h₂ : ℓ₁ + m₂ ≤ d)
    (u : Fin (A.width ⟨ℓ₁, by omega⟩)) (v : Fin (A.width ⟨ℓ₁ + m₁, by omega⟩)) :
    A.segMatInAlg x ℓ₁ m₁ h₁ u v =
      A.segMatInAlg x ℓ₁ m₂ h₂ u
        (Fin.cast (congrArg A.width (Fin.ext (by simp [heq]))) v) := by
  subst heq
  rfl

/-- Fin-indexed segment product from layer `k₁ : Fin (d + 1)` to `k₂ : Fin (d + 1)`, returning `0`
when `k₂ < k₁`. -/
noncomputable def InvLinearABP.segMatFin {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) (k₁ k₂ : Fin (d + 1)) :
    Matrix (Fin (A.width k₁)) (Fin (A.width k₂)) S :=
  if h : k₁.val ≤ k₂.val then
    Matrix.reindex
      (finCongr (congrArg A.width (Fin.ext rfl)))
      (finCongr (congrArg A.width (Fin.ext (by simp; omega))))
      (A.segMatInAlg x k₁.val (k₂.val - k₁.val) (by omega))
  else 0

/-- Self-segment matrix `A.segMatFin x k k` equals the identity `1`. -/
@[simp]
theorem InvLinearABP.segMatFin_self {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) (k : Fin (d + 1)) :
    A.segMatFin x k k = 1 := by
  unfold InvLinearABP.segMatFin
  split_ifs with h_le
  · ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      Matrix.one_apply]
    have hk_le : k.val + 0 ≤ d := by have := k.isLt; omega
    have h0 := segMatInAlg_cast A x k.val (Nat.sub_self k.val)
      (by omega) hk_le
      (Fin.cast (congrArg A.width (Fin.ext rfl)) u)
      (Fin.cast (congrArg A.width (Fin.ext (by simp))) v)
    rw [h0]
    simp [InvLinearABP.segMatInAlg, Matrix.one_apply]
  · exact absurd le_rfl h_le

/-- Reverse-ordered segment `A.segMatFin x k₁ k₂` with `k₂ < k₁` vanishes. -/
theorem InvLinearABP.segMatFin_of_lt {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) {k₁ k₂ : Fin (d + 1)}
    (hk : k₂.val < k₁.val) :
    A.segMatFin x k₁ k₂ = 0 := by
  unfold InvLinearABP.segMatFin
  have hn : ¬ k₁.val ≤ k₂.val := by omega
  simp [hn]

/-- Full-span segment `A.segMatFin x 0 (Fin.last d)` equals `A.prefixMatInAlg x`. -/
theorem InvLinearABP.segMatFin_0_last {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) :
    A.segMatFin x 0 (Fin.last d) = A.prefixMatInAlg x := by
  ext u v
  dsimp only [InvLinearABP.segMatFin, InvLinearABP.prefixMatInAlg]
  split_ifs with h0d
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
    rfl
  · exfalso; apply h0d; simp

private lemma layerMatAtInAlg_cast {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) {ℓ₁ ℓ₂ : Nat}
    (heq : ℓ₁ = ℓ₂) (h₁ : ℓ₁ < d) (h₂ : ℓ₂ < d)
    (u : Fin (A.width ⟨ℓ₁, by omega⟩)) (v : Fin (A.width ⟨ℓ₁ + 1, by omega⟩)) :
    A.layerMatAtInAlg x ℓ₁ h₁ u v =
      A.layerMatAtInAlg x ℓ₂ h₂
        (Fin.cast (congrArg A.width (Fin.ext (by simp [heq]))) u)
        (Fin.cast (congrArg A.width (Fin.ext (by simp [heq]))) v) := by
  subst heq
  rfl

private theorem segMatInAlg_left_peel {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) :
    ∀ (m ℓ₁ : Nat) (hm : ℓ₁ + (m + 1) ≤ d),
      A.segMatInAlg x ℓ₁ (m + 1) hm =
        Matrix.reindex (Equiv.refl _) (finCongr (congrArg A.width (Fin.ext (by simp; omega))))
          (A.layerMatAtInAlg x ℓ₁ (by omega) * A.segMatInAlg x (ℓ₁ + 1) m (by omega)) := by
  intro m
  induction m with
  | zero =>
    intro ℓ₁ hm
    ext u v
    simp only [InvLinearABP.segMatInAlg, Matrix.one_mul, Matrix.mul_one,
      Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
    rfl
  | succ m ih =>
    intro ℓ₁ hm
    have hm1 : ℓ₁ + (m + 1) ≤ d := by omega
    have hm2 : ℓ₁ + 1 + m ≤ d := by omega
    have hm1_lt : ℓ₁ + 1 + m < d := by omega
    have h1 := ih ℓ₁ hm1
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
    have hpeel : ∀ w : Fin (A.width ⟨ℓ₁ + (m + 1), by omega⟩),
        A.segMatInAlg x ℓ₁ (m + 1) hm1 u w =
          ∑ r : Fin (A.width ⟨ℓ₁ + 1, by omega⟩),
            A.layerMatAtInAlg x ℓ₁ (by omega) u r *
              A.segMatInAlg x (ℓ₁ + 1) m hm2 r
                (Fin.cast (congrArg A.width (Fin.ext (by simp; omega))) w) := by
      intro w
      have hw := congrArg (fun M => M u w) h1
      simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.coe_refl, id_eq, finCongr_symm, finCongr_apply, Matrix.mul_apply] using hw
    change ∑ w : Fin (A.width ⟨ℓ₁ + (m + 1), by omega⟩),
        A.segMatInAlg x ℓ₁ (m + 1) hm1 u w * A.layerMatAtInAlg x (ℓ₁ + (m + 1)) hm w v =
      ∑ r : Fin (A.width ⟨ℓ₁ + 1, by omega⟩),
        A.layerMatAtInAlg x ℓ₁ (by omega) u r *
          A.segMatInAlg x (ℓ₁ + 1) (m + 1) (by omega) r
            (Fin.cast (congrArg A.width (Fin.ext (by simp; omega))) v)
    calc
      ∑ w : Fin (A.width ⟨ℓ₁ + (m + 1), by omega⟩),
          A.segMatInAlg x ℓ₁ (m + 1) hm1 u w * A.layerMatAtInAlg x (ℓ₁ + (m + 1)) hm w v
        = ∑ w : Fin (A.width ⟨ℓ₁ + (m + 1), by omega⟩),
            (∑ r : Fin (A.width ⟨ℓ₁ + 1, by omega⟩),
              A.layerMatAtInAlg x ℓ₁ (by omega) u r *
                A.segMatInAlg x (ℓ₁ + 1) m hm2 r
                  (Fin.cast (congrArg A.width (Fin.ext (by simp; omega))) w)) *
              A.layerMatAtInAlg x (ℓ₁ + (m + 1)) hm w v := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hpeel w]
      _ = ∑ r : Fin (A.width ⟨ℓ₁ + 1, by omega⟩),
            A.layerMatAtInAlg x ℓ₁ (by omega) u r *
              ∑ w : Fin (A.width ⟨ℓ₁ + (m + 1), by omega⟩),
                A.segMatInAlg x (ℓ₁ + 1) m hm2 r
                  (Fin.cast (congrArg A.width (Fin.ext (by simp; omega))) w) *
                  A.layerMatAtInAlg x (ℓ₁ + (m + 1)) hm w v := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ r : Fin (A.width ⟨ℓ₁ + 1, by omega⟩),
            A.layerMatAtInAlg x ℓ₁ (by omega) u r *
              ∑ q : Fin (A.width ⟨ℓ₁ + 1 + m, by omega⟩),
                A.segMatInAlg x (ℓ₁ + 1) m hm2 r q *
                  A.layerMatAtInAlg x (ℓ₁ + 1 + m) hm1_lt q
                    (Fin.cast (congrArg A.width (Fin.ext (by simp; omega))) v) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          refine Fintype.sum_equiv
            (finCongr (congrArg A.width (Fin.ext (by simp; omega)))) _ _ fun w => ?_
          simp only [finCongr_apply]
          congr 1
          exact layerMatAtInAlg_cast A x (Nat.add_right_comm ℓ₁ 1 m).symm hm hm1_lt w v
      _ = ∑ r : Fin (A.width ⟨ℓ₁ + 1, by omega⟩),
            A.layerMatAtInAlg x ℓ₁ (by omega) u r *
              A.segMatInAlg x (ℓ₁ + 1) (m + 1) (by omega) r
                (Fin.cast (congrArg A.width (Fin.ext (by simp; omega))) v) := by
          rfl

/-- Left-step recurrence splitting layer `ℓ` off `A.segMatFin x ℓ.castSucc k₂`. -/
theorem InvLinearABP.segMatFin_succ_left {F S : Type*} [CommSemiring F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (x : Fin n → S) (ℓ : Fin d) (k₂ : Fin (d + 1))
    (hk : ℓ.succ.val ≤ k₂.val) :
    A.segMatFin x ℓ.castSucc k₂ = A.layerMatInAlg x ℓ * A.segMatFin x ℓ.succ k₂ := by
  have hk_val : ℓ.val + 1 ≤ k₂.val := by simpa [Fin.val_succ] using hk
  have hk2_le : k₂.val ≤ d := Nat.lt_succ_iff.mp k₂.isLt
  have hle : ℓ.castSucc.val ≤ k₂.val := by
    simp only [Fin.val_castSucc]; omega
  have hsub : k₂.val - ℓ.val = (k₂.val - ℓ.succ.val) + 1 := by
    simp only [Fin.val_succ]; omega
  unfold InvLinearABP.segMatFin
  simp only [hle, hk, ↓reduceDIte]
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    Matrix.mul_apply]
  have hm_peel : ℓ.val + ((k₂.val - ℓ.succ.val) + 1) ≤ d := by
    simp only [Fin.val_succ]; omega
  have hm_orig : ℓ.val + (k₂.val - ℓ.val) ≤ d := by omega
  have hpeel := segMatInAlg_left_peel A x (k₂.val - ℓ.succ.val) ℓ.val hm_peel
  have hcast_lhs := segMatInAlg_cast A x ℓ.val hsub hm_orig hm_peel
    (Fin.cast (congrArg A.width (Fin.ext rfl)) u)
    (Fin.cast (congrArg A.width (Fin.ext (by simp; omega))) v)
  change A.segMatInAlg x ℓ.val (k₂.val - ℓ.val) hm_orig
      (Fin.cast (congrArg A.width (Fin.ext rfl)) u)
      (Fin.cast (congrArg A.width (Fin.ext (by simp; omega))) v) = _
  rw [hcast_lhs, hpeel]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
    finCongr_symm, finCongr_apply, Matrix.mul_apply, InvLinearABP.layerMatAtInAlg]
  refine Fintype.sum_equiv (finCongr (congrArg A.width (Fin.ext rfl))) _ _ fun r => ?_
  simp only [finCongr_apply]
  rfl

private noncomputable def shiftInvBlock {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (U : (ℓ : Fin d) → Fin (A.edges ℓ).length → S)
    (r c : ShiftState A) : S :=
  match r, c with
  | .inl ⟨k₁, u⟩, .inl ⟨k₂, v⟩ => (A.shift α).segMatFin x k₁ k₂ u v
  | .inr ⟨ℓ, idx⟩, .inl ⟨k₂, v⟩ =>
    let e := A.edgeAt ℓ idx
    match e.label with
    | .lin _ => 0
    | .inv _ => U ℓ idx * (A.shift α).segMatFin x ℓ.succ k₂ e.dst v
  | .inl ⟨k₁, u⟩, .inr ⟨ℓ, idx⟩ =>
    let e := A.edgeAt ℓ idx
    match e.label with
    | .lin _ => 0
    | .inv L =>
      (A.shift α).segMatFin x k₁ ℓ.castSucc u e.src *
        (algebraMap F S ((L.eval α)⁻¹) * U ℓ idx)
  | .inr ⟨ℓ₁, idx₁⟩, .inr ⟨ℓ₂, idx₂⟩ =>
    if (⟨ℓ₁, idx₁⟩ : ShiftEdge A) = ⟨ℓ₂, idx₂⟩ then
      match (A.edgeAt ℓ₁ idx₁).label with
      | .lin _ => 1
      | .inv _ => U ℓ₁ idx₁
    else
      match (A.edgeAt ℓ₁ idx₁).label, (A.edgeAt ℓ₂ idx₂).label with
      | .inv _, .inv L₂ =>
        U ℓ₁ idx₁ *
          (A.shift α).segMatFin x ℓ₁.succ ℓ₂.castSucc (A.edgeAt ℓ₁ idx₁).dst
            (A.edgeAt ℓ₂ idx₂).src *
          (algebraMap F S ((L₂.eval α)⁻¹) * U ℓ₂ idx₂)
      | _, _ => 0

private lemma list_map_sum_eq_fin_sum {R : Type*} [AddCommMonoid R] {α : Type*}
    (xs : List α) (f : α → R) :
    (xs.map f).sum = ∑ idx : Fin xs.length, f (xs[idx.val]) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    rfl

private lemma epsMat_inl_apply {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (ℓ₁ : Fin d)
    (u : Fin (A.width ℓ₁.castSucc)) (r : ShiftState A) :
    epsMat A α (.inl ⟨ℓ₁.castSucc, u⟩) r =
      ∑ idx : Fin (A.edges ℓ₁).length,
        edgeEpsMat A α ℓ₁ idx (.inl ⟨ℓ₁.castSucc, u⟩) r := by
  unfold epsMat
  simp only [Matrix.sum_apply]
  refine Finset.sum_eq_single ℓ₁ ?_ (fun h => by simp at h)
  intro ℓ _ hne
  refine Finset.sum_eq_zero fun idx _ => ?_
  have hcs : (Sum.inl ⟨ℓ.castSucc, (A.edgeAt ℓ idx).src⟩ : ShiftState A) ≠
      Sum.inl ⟨ℓ₁.castSucc, u⟩ := by
    intro h
    have hval := congrArg (fun | Sum.inl p => p.1.val | Sum.inr _ => 0) h
    dsimp at hval
    exact hne (Fin.ext (by simpa using hval))
  have hne_lr : (Sum.inr ⟨ℓ, idx⟩ : ShiftState A) ≠ Sum.inl ⟨ℓ₁.castSucc, u⟩ := by
    intro h; cases h
  dsimp only [edgeEpsMat]
  cases hlbl : (A.edgeAt ℓ idx).label with
  | lin L => simp [entryMat_apply, hcs.symm]
  | inv L => simp [entryMat_apply, hcs.symm, hne_lr.symm]

private lemma varMat_inl_apply {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (i : Fin n) (ℓ₁ : Fin d)
    (u : Fin (A.width ℓ₁.castSucc)) (r : ShiftState A) :
    varMat A α i (.inl ⟨ℓ₁.castSucc, u⟩) r =
      ∑ idx : Fin (A.edges ℓ₁).length,
        edgeVarMat A α ℓ₁ idx i (.inl ⟨ℓ₁.castSucc, u⟩) r := by
  unfold varMat
  simp only [Matrix.sum_apply]
  refine Finset.sum_eq_single ℓ₁ ?_ (fun h => by simp at h)
  intro ℓ _ hne
  refine Finset.sum_eq_zero fun idx _ => ?_
  have hcs : (Sum.inl ⟨ℓ.castSucc, (A.edgeAt ℓ idx).src⟩ : ShiftState A) ≠
      Sum.inl ⟨ℓ₁.castSucc, u⟩ := by
    intro h
    have hval := congrArg (fun | Sum.inl p => p.1.val | Sum.inr _ => 0) h
    dsimp at hval
    exact hne (Fin.ext (by simpa using hval))
  have hne_lr : (Sum.inr ⟨ℓ, idx⟩ : ShiftState A) ≠ Sum.inl ⟨ℓ₁.castSucc, u⟩ := by
    intro h; cases h
  dsimp only [edgeVarMat]
  cases hlbl : (A.edgeAt ℓ idx).label with
  | lin L => simp [entryMat_apply, hcs.symm]
  | inv L => simp [entryMat_apply, hne_lr.symm]

private lemma epsMat_inr_apply {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (ℓ₁ : Fin d)
    (idx₁ : Fin (A.edges ℓ₁).length) (r : ShiftState A) :
    epsMat A α (.inr ⟨ℓ₁, idx₁⟩) r =
      match (A.edgeAt ℓ₁ idx₁).label with
      | .lin _ => 0
      | .inv _ => if r = .inl ⟨ℓ₁.succ, (A.edgeAt ℓ₁ idx₁).dst⟩ then 1 else 0 := by
  unfold epsMat
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single ℓ₁]
  · rw [Finset.sum_eq_single idx₁]
    · cases hlbl : (A.edgeAt ℓ₁ idx₁).label with
      | lin L => simp [edgeEpsMat, hlbl, entryMat_apply]
      | inv L =>
        have hne_lr :
            (Sum.inr ⟨ℓ₁, idx₁⟩ : ShiftState A) ≠
              Sum.inl ⟨ℓ₁.castSucc, (A.edgeAt ℓ₁ idx₁).src⟩ := by
          intro h; cases h
        simp [edgeEpsMat, hlbl, entryMat_apply, hne_lr]
    · intro idx _ hne
      cases hlbl : (A.edgeAt ℓ₁ idx).label with
      | lin _ => simp [edgeEpsMat, hlbl, entryMat_apply]
      | inv _ => simp [edgeEpsMat, hlbl, entryMat_apply, hne.symm]
    · intro h; simp at h
  · intro ℓ _ hne
    refine Finset.sum_eq_zero fun idx _ => ?_
    cases hlbl : (A.edgeAt ℓ idx).label with
    | lin _ => simp [edgeEpsMat, hlbl, entryMat_apply]
    | inv _ => simp [edgeEpsMat, hlbl, entryMat_apply, hne.symm]
  · intro h; simp at h

private lemma varMat_inr_apply {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (i : Fin n) (ℓ₁ : Fin d)
    (idx₁ : Fin (A.edges ℓ₁).length) (r : ShiftState A) :
    varMat A α i (.inr ⟨ℓ₁, idx₁⟩) r =
      match (A.edgeAt ℓ₁ idx₁).label with
      | .lin _ => 0
      | .inv L =>
        if r = .inr ⟨ℓ₁, idx₁⟩ then L.normalizedHomCoeff α i else 0 := by
  unfold varMat
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single ℓ₁]
  · rw [Finset.sum_eq_single idx₁]
    · cases hlbl : (A.edgeAt ℓ₁ idx₁).label with
      | lin L => simp [edgeVarMat, hlbl, entryMat_apply]
      | inv L => simp [edgeVarMat, hlbl, entryMat_apply]
    · intro idx _ hne
      cases hlbl : (A.edgeAt ℓ₁ idx).label with
      | lin _ => simp [edgeVarMat, hlbl, entryMat_apply]
      | inv _ => simp [edgeVarMat, hlbl, entryMat_apply, hne.symm]
    · intro h; simp at h
  · intro ℓ _ hne
    refine Finset.sum_eq_zero fun idx _ => ?_
    cases hlbl : (A.edgeAt ℓ idx).label with
    | lin _ => simp [edgeVarMat, hlbl, entryMat_apply]
    | inv _ => simp [edgeVarMat, hlbl, entryMat_apply, hne.symm]
  · intro h; simp at h

private lemma sum_inl_sigma_eq_iff {d : Nat} {width : Fin (d + 1) → Nat}
    {E : Type*} (k : Fin (d + 1)) (u v : Fin (width k)) :
    (Sum.inl ⟨k, u⟩ : (Σ k, Fin (width k)) ⊕ E) = Sum.inl ⟨k, v⟩ ↔ u = v := by
  constructor
  · intro h; exact eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj h)).2
  · intro h; subst h; rfl

private lemma sum_inl_fst_ne {d : Nat} {width : Fin (d + 1) → Nat} {E : Type*}
    {k₁ k₂ : Fin (d + 1)} (hk : k₁ ≠ k₂) (u : Fin (width k₁)) (v : Fin (width k₂)) :
    (Sum.inl ⟨k₁, u⟩ : (Σ k, Fin (width k)) ⊕ E) ≠ Sum.inl ⟨k₂, v⟩ := by
  intro h
  have hval := congrArg (fun | Sum.inl p => p.1.val | Sum.inr _ => 0) h
  dsimp at hval
  exact hk (Fin.ext hval)

private noncomputable def shiftLmat {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S) :
    Matrix (ShiftState A) (ShiftState A) S :=
  (epsMat A α).map (algebraMap F S) +
    ∑ i : Fin n, Matrix.of fun p q => algebraMap F S (varMat A α i p q) * x i

private lemma shiftLmat_ring_inv {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0)
    (U : (ℓ : Fin d) → Fin (A.edges ℓ).length → S)
    (hUL : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → (1 - L.evalNormHomAlg α x) * U ℓ idx = 1)
    (hUR : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → U ℓ idx * (1 - L.evalNormHomAlg α x) = 1)
    (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n)
    (hL : (A.edgeAt ℓ idx).label = .inv L) :
    Ring.inverse ((L.shift α).evalAlg x) = algebraMap F S ((L.eval α)⁻¹) * U ℓ idx := by
  have ha : L.eval α ≠ 0 := by
    apply hα L
    unfold InvLinearABP.invForms
    refine List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ, List.mem_filterMap.mpr
      ⟨A.edgeAt ℓ idx, List.getElem_mem idx.isLt, ?_⟩⟩
    rw [hL]
  have hfac := L.shift_evalAlg_eq_factor α ha x
  have hR : ((L.shift α).evalAlg x) * (U ℓ idx * algebraMap F S ((L.eval α)⁻¹)) = 1 := by
    rw [hfac, mul_assoc]
    have hmid : (1 - L.evalNormHomAlg α x) * (U ℓ idx * algebraMap F S ((L.eval α)⁻¹)) =
        algebraMap F S ((L.eval α)⁻¹) := by
      rw [← mul_assoc, hUL ℓ idx L hL, one_mul]
    rw [hmid, ← map_mul, mul_inv_cancel₀ ha, map_one]
  have hLunit : (U ℓ idx * algebraMap F S ((L.eval α)⁻¹)) * ((L.shift α).evalAlg x) = 1 := by
    rw [hfac, mul_assoc]
    have hmid : algebraMap F S ((L.eval α)⁻¹) *
        (algebraMap F S (L.eval α) * (1 - L.evalNormHomAlg α x)) =
        1 - L.evalNormHomAlg α x := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    rw [hmid, hUR ℓ idx L hL]
  have hunit : IsUnit ((L.shift α).evalAlg x) := ⟨⟨_, _, hR, hLunit⟩, rfl⟩
  have h1 : Ring.inverse ((L.shift α).evalAlg x) = U ℓ idx * algebraMap F S ((L.eval α)⁻¹) := by
    calc Ring.inverse ((L.shift α).evalAlg x)
      _ = Ring.inverse ((L.shift α).evalAlg x) *
            (((L.shift α).evalAlg x) * (U ℓ idx * algebraMap F S ((L.eval α)⁻¹))) := by
          rw [hR, mul_one]
      _ = (Ring.inverse ((L.shift α).evalAlg x) * (L.shift α).evalAlg x) *
            (U ℓ idx * algebraMap F S ((L.eval α)⁻¹)) := (mul_assoc _ _ _).symm
      _ = U ℓ idx * algebraMap F S ((L.eval α)⁻¹) := by
          rw [Ring.inverse_mul_cancel _ hunit, one_mul]
  rw [h1, (Algebra.commutes ((L.eval α)⁻¹) (U ℓ idx)).symm]

private lemma shiftLmat_inr {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (r : ShiftState A) :
    shiftLmat A α x (.inr ⟨ℓ, idx⟩) r =
      match (A.edgeAt ℓ idx).label with
      | .lin _ => 0
      | .inv L =>
        (if r = .inr ⟨ℓ, idx⟩ then L.evalNormHomAlg α x else 0) +
          (if r = .inl ⟨ℓ.succ, (A.edgeAt ℓ idx).dst⟩ then 1 else 0) := by
  dsimp only [shiftLmat]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.of_apply,
    epsMat_inr_apply, varMat_inr_apply]
  cases hlbl : (A.edgeAt ℓ idx).label with
  | lin L => simp
  | inv L =>
    simp only [AffineLF.evalNormHomAlg]
    have h1 : (algebraMap F S (if r = .inl ⟨ℓ.succ, (A.edgeAt ℓ idx).dst⟩ then (1 : F) else 0)) =
        if r = .inl ⟨ℓ.succ, (A.edgeAt ℓ idx).dst⟩ then (1 : S) else 0 := by
      split_ifs <;> simp
    have h2 : (∑ i : Fin n,
        algebraMap F S (if r = .inr ⟨ℓ, idx⟩ then L.normalizedHomCoeff α i else 0) * x i) =
        if r = .inr ⟨ℓ, idx⟩ then
          ∑ i : Fin n, algebraMap F S (L.normalizedHomCoeff α i) * x i else 0 := by
      split_ifs with h
      · rfl
      · simp
    rw [h1, h2, add_comm]

private lemma shiftLmat_layerMat {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0)
    (U : (ℓ : Fin d) → Fin (A.edges ℓ).length → S)
    (hUL : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → (1 - L.evalNormHomAlg α x) * U ℓ idx = 1)
    (hUR : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → U ℓ idx * (1 - L.evalNormHomAlg α x) = 1)
    (ℓ : Fin d) (u : Fin (A.width ℓ.castSucc)) (w : Fin (A.width ℓ.succ)) :
    (A.shift α).layerMatInAlg x ℓ u w =
      ∑ idx : Fin (A.edges ℓ).length,
        let e := A.edgeAt ℓ idx
        if e.src = u ∧ e.dst = w then
          match e.label with
          | .lin L => (L.shift α).evalAlg x
          | .inv L => algebraMap F S ((L.eval α)⁻¹) * U ℓ idx
        else 0 := by
  change (((A.shift α).edges ℓ).map fun e =>
      if e.src = u ∧ e.dst = w then e.label.evalInAlg x else 0).sum = _
  dsimp only [InvLinearABP.shift]
  rw [List.map_map, list_map_sum_eq_fin_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  change (let e := A.edgeAt ℓ idx; if e.src = u ∧ e.dst = w then
      (match e.label with
      | .lin L => EdgeLabel.lin (L.shift α)
      | .inv L => EdgeLabel.inv (L.shift α)).evalInAlg x else 0) = _
  dsimp only
  cases hlbl : (A.edgeAt ℓ idx).label with
  | lin L => simp [EdgeLabel.evalInAlg]
  | inv L =>
    split_ifs with h
    · simp only [EdgeLabel.evalInAlg]
      exact shiftLmat_ring_inv A α x hα U hUL hUR ℓ idx L hlbl
    · rfl

private lemma shiftLmat_inl_last_mul {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (U : (ℓ : Fin d) → Fin (A.edges ℓ).length → S)
    (u : Fin (A.width (Fin.last d))) (q : ShiftState A) :
    ((1 - shiftLmat A α x) * Matrix.of (shiftInvBlock A α x U)) (.inl ⟨Fin.last d, u⟩) q =
      (1 : Matrix (ShiftState A) (ShiftState A) S) (.inl ⟨Fin.last d, u⟩) q := by
  rw [Matrix.mul_apply]
  have hrow0 : ∀ r : ShiftState A, shiftLmat A α x (.inl ⟨Fin.last d, u⟩) r = 0 := by
    intro r
    have hlt_last : ∀ ℓ : Fin d, ∀ (w : Fin (A.width ℓ.castSucc)),
        (Sum.inl ⟨Fin.last d, u⟩ : ShiftState A) ≠ .inl ⟨ℓ.castSucc, w⟩ := fun ℓ w =>
      sum_inl_fst_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) u w
    have hne_lr : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length),
        (Sum.inl ⟨Fin.last d, u⟩ : ShiftState A) ≠ .inr ⟨ℓ, idx⟩ := by
      intro ℓ idx h; cases h
    have h1 : (∑ ℓ : Fin d, ∑ idx : Fin (A.edges ℓ).length,
        algebraMap F S (edgeEpsMat A α ℓ idx (.inl ⟨Fin.last d, u⟩) r)) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun idx _ => ?_
      dsimp only [edgeEpsMat]
      cases (A.edgeAt ℓ idx).label <;> simp [entryMat_apply, hlt_last ℓ, hne_lr ℓ idx]
    have h2 : (∑ i : Fin n, (∑ ℓ : Fin d, ∑ idx : Fin (A.edges ℓ).length,
        algebraMap F S (edgeVarMat A α ℓ idx i (.inl ⟨Fin.last d, u⟩) r)) * x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hz : (∑ ℓ : Fin d, ∑ idx : Fin (A.edges ℓ).length,
          algebraMap F S (edgeVarMat A α ℓ idx i (.inl ⟨Fin.last d, u⟩) r)) = 0 := by
        refine Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun idx _ => ?_
        dsimp only [edgeVarMat]
        cases (A.edgeAt ℓ idx).label <;> simp [entryMat_apply, hlt_last ℓ, hne_lr ℓ idx]
      rw [hz, zero_mul]
    dsimp only [shiftLmat, epsMat, varMat]
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.of_apply, map_sum]
    rw [h1, h2, add_zero]
  have h1sub : ∀ r : ShiftState A, (1 - shiftLmat A α x) (.inl ⟨Fin.last d, u⟩) r =
      if (.inl ⟨Fin.last d, u⟩ : ShiftState A) = r then 1 else 0 := fun r => by
    simp [Matrix.sub_apply, Matrix.one_apply, hrow0 r]
  simp only [h1sub, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rcases q with ⟨k₂, v⟩ | ⟨ℓ₂, idx₂⟩
  · simp only [Matrix.of_apply, shiftInvBlock, Matrix.one_apply]
    by_cases hk₂ : k₂ = Fin.last d
    · subst hk₂
      rw [(A.shift α).segMatFin_self x (Fin.last d)]
      erw [Matrix.one_apply]
      by_cases huv : u = v <;> simp [huv]
    · have hlt : k₂.val < (Fin.last d).val := by
        simp only [Fin.val_last]
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp k₂.isLt) fun h => hk₂ (Fin.ext (by simp [h]))
      rw [(A.shift α).segMatFin_of_lt x hlt]
      erw [Matrix.zero_apply]
      simp [sum_inl_fst_ne (Ne.symm hk₂) u v]
  · simp only [Matrix.of_apply, shiftInvBlock, Matrix.one_apply]
    cases hlbl : (A.edgeAt ℓ₂ idx₂).label with
    | lin _ => simp
    | inv L₂ =>
      have hlt : ℓ₂.castSucc.val < (Fin.last d).val := by
        simp only [Fin.val_castSucc, Fin.val_last]; exact ℓ₂.isLt
      rw [(A.shift α).segMatFin_of_lt x hlt]
      erw [Matrix.zero_apply]
      simp

private lemma shiftLmat_inl_node {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (ℓ₁ : Fin d) (u : Fin (A.width ℓ₁.castSucc))
    (k' : Fin (d + 1)) (w : Fin (A.width k')) :
    shiftLmat A α x (.inl ⟨ℓ₁.castSucc, u⟩) (.inl ⟨k', w⟩) =
      if hk' : k' = ℓ₁.succ then
        ∑ idx : Fin (A.edges ℓ₁).length,
          let e := A.edgeAt ℓ₁ idx
          if e.src = u ∧ e.dst = (Fin.cast (congrArg A.width hk') w) then
            match e.label with
            | .lin L => (L.shift α).evalAlg x
            | .inv _ => 0
          else 0
      else 0 := by
  dsimp only [shiftLmat]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.of_apply,
    epsMat_inl_apply, varMat_inl_apply, map_sum]
  have hswap : (∑ i : Fin n, (∑ idx : Fin (A.edges ℓ₁).length,
      algebraMap F S (edgeVarMat A α ℓ₁ idx i (.inl ⟨ℓ₁.castSucc, u⟩) (.inl ⟨k', w⟩))) * x i) =
      ∑ idx : Fin (A.edges ℓ₁).length, ∑ i : Fin n,
        algebraMap F S (edgeVarMat A α ℓ₁ idx i (.inl ⟨ℓ₁.castSucc, u⟩) (.inl ⟨k', w⟩)) * x i := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  by_cases hk' : k' = ℓ₁.succ
  · subst hk'
    simp only [↓reduceDIte, Fin.cast_refl, id_eq]
    refine Finset.sum_congr rfl fun idx _ => ?_
    dsimp only [edgeEpsMat, edgeVarMat]
    cases hlbl : (A.edgeAt ℓ₁ idx).label with
    | lin L =>
      simp only [entryMat_apply, sum_inl_sigma_eq_iff]
      by_cases h1 : (A.edgeAt ℓ₁ idx).src = u <;> by_cases h2 : (A.edgeAt ℓ₁ idx).dst = w
      · simp [h1, h2, AffineLF.shift, AffineLF.evalAlg, map_neg, neg_mul]
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1]
    | inv L =>
      simp [entryMat_apply]
  · simp only [hk', ↓reduceDIte]
    refine Finset.sum_eq_zero fun idx _ => ?_
    have hne_succ := sum_inl_fst_ne (E := ShiftEdge A) (Ne.symm hk') (A.edgeAt ℓ₁ idx).dst w
    dsimp only [edgeEpsMat, edgeVarMat]
    cases (A.edgeAt ℓ₁ idx).label <;>
      simp [entryMat_apply, hne_succ.symm]

private lemma shiftLmat_inl_edge {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (ℓ₁ : Fin d) (u : Fin (A.width ℓ₁.castSucc))
    (ℓ' : Fin d) (idx' : Fin (A.edges ℓ').length) :
    shiftLmat A α x (.inl ⟨ℓ₁.castSucc, u⟩) (.inr ⟨ℓ', idx'⟩) =
      if hℓ : ℓ' = ℓ₁ then
        let idx : Fin (A.edges ℓ₁).length :=
          Fin.cast (congrArg (fun t => (A.edges t).length) hℓ) idx'
        let e := A.edgeAt ℓ₁ idx
        if e.src = u then
          match e.label with
          | .lin _ => 0
          | .inv L => algebraMap F S ((L.eval α)⁻¹)
        else 0
      else 0 := by
  dsimp only [shiftLmat]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.of_apply,
    epsMat_inl_apply, varMat_inl_apply, map_sum]
  have hvar0 : (∑ i : Fin n, (∑ idx : Fin (A.edges ℓ₁).length,
      algebraMap F S (edgeVarMat A α ℓ₁ idx i (.inl ⟨ℓ₁.castSucc, u⟩)
        (.inr ⟨ℓ', idx'⟩))) * x i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : (∑ idx : Fin (A.edges ℓ₁).length,
        algebraMap F S (edgeVarMat A α ℓ₁ idx i (.inl ⟨ℓ₁.castSucc, u⟩)
          (.inr ⟨ℓ', idx'⟩))) = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      dsimp only [edgeVarMat]
      cases (A.edgeAt ℓ₁ idx).label <;> simp [entryMat_apply]
    rw [hz, zero_mul]
  rw [hvar0, add_zero]
  by_cases hℓ : ℓ' = ℓ₁
  · subst hℓ
    simp only [↓reduceDIte, Fin.cast_refl]
    rw [Finset.sum_eq_single idx']
    · dsimp only [edgeEpsMat]
      cases hlbl : (A.edgeAt ℓ' idx').label with
      | lin L =>
        simp only [entryMat_apply]
        by_cases hu : (A.edgeAt ℓ' idx').src = u <;> simp [hu, hlbl]
      | inv L =>
        simp only [Matrix.add_apply, entryMat_apply]
        have hne : (Sum.inl ⟨ℓ'.castSucc, u⟩ : ShiftState A) ≠ .inr ⟨ℓ', idx'⟩ := by
          intro h; cases h
        simp only [hne, false_and, ↓reduceIte, add_zero, sum_inl_sigma_eq_iff]
        by_cases hu : (A.edgeAt ℓ' idx').src = u
        · simp [hu, hlbl]
        · simp [hu, Ne.symm hu]
    · intro idx _ hne
      dsimp only [edgeEpsMat]
      have hne_e : (Sum.inr ⟨ℓ', idx'⟩ : ShiftState A) ≠ .inr ⟨ℓ', idx⟩ := fun h =>
        hne (eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2).symm
      cases (A.edgeAt ℓ' idx).label <;> simp [entryMat_apply, hne_e]
    · intro h; simp at h
  · simp only [hℓ, ↓reduceDIte]
    refine Finset.sum_eq_zero fun idx _ => ?_
    dsimp only [edgeEpsMat]
    have hne_e : (Sum.inr ⟨ℓ', idx'⟩ : ShiftState A) ≠ .inr ⟨ℓ₁, idx⟩ := fun h =>
      hℓ (congrArg Sigma.fst (Sum.inr.inj h))
    cases (A.edgeAt ℓ₁ idx).label <;> simp [entryMat_apply, hne_e]
private lemma shiftLmat_inl_castSucc_sum {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (U : (ℓ : Fin d) → Fin (A.edges ℓ).length → S)
    (ℓ₁ : Fin d) (u : Fin (A.width ℓ₁.castSucc)) (q : ShiftState A) :
    ((1 - shiftLmat A α x) * Matrix.of (shiftInvBlock A α x U)) (.inl ⟨ℓ₁.castSucc, u⟩) q =
      (shiftInvBlock A α x U (.inl ⟨ℓ₁.castSucc, u⟩) q -
        ∑ w : Fin (A.width ℓ₁.succ),
          (∑ idx : Fin (A.edges ℓ₁).length,
            let e := A.edgeAt ℓ₁ idx
            if e.src = u ∧ e.dst = w then
              match e.label with | .lin L => (L.shift α).evalAlg x | .inv _ => 0
            else 0) * shiftInvBlock A α x U (.inl ⟨ℓ₁.succ, w⟩) q) -
      ∑ idx : Fin (A.edges ℓ₁).length,
        (if (A.edgeAt ℓ₁ idx).src = u then
          match (A.edgeAt ℓ₁ idx).label with
          | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹)
        else 0) * shiftInvBlock A α x U (.inr ⟨ℓ₁, idx⟩) q := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hdiag : ∀ r : ShiftState A,
      (1 - shiftLmat A α x) (.inl ⟨ℓ₁.castSucc, u⟩) r * Matrix.of (shiftInvBlock A α x U) r q =
        (if r = .inl ⟨ℓ₁.castSucc, u⟩ then shiftInvBlock A α x U (.inl ⟨ℓ₁.castSucc, u⟩) q
          else 0) - shiftLmat A α x (.inl ⟨ℓ₁.castSucc, u⟩) r * shiftInvBlock A α x U r q := by
    intro r
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hr : r = .inl ⟨ℓ₁.castSucc, u⟩
    · subst hr; simp [sub_mul]
    · simp [hr, Ne.symm hr]
  simp_rw [hdiag, Finset.sum_sub_distrib]
  have hpos_inl : (∑ x_1 : ShiftNode A.width,
      if (Sum.inl x_1 : ShiftState A) = Sum.inl ⟨ℓ₁.castSucc, u⟩ then
        shiftInvBlock A α x U (.inl ⟨ℓ₁.castSucc, u⟩) q else 0) =
      shiftInvBlock A α x U (.inl ⟨ℓ₁.castSucc, u⟩) q := by
    rw [Finset.sum_eq_single ⟨ℓ₁.castSucc, u⟩]
    · simp
    · intro b _ hne; simp [hne]
    · intro h; simp at h
  have hpos_inr : (∑ x_1 : ShiftEdge A,
      if (Sum.inr x_1 : ShiftState A) = Sum.inl ⟨ℓ₁.castSucc, u⟩ then
        shiftInvBlock A α x U (.inl ⟨ℓ₁.castSucc, u⟩) q else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp
  have hnode_sum :
      (∑ x_1 : ShiftNode A.width,
        shiftLmat A α x (.inl ⟨ℓ₁.castSucc, u⟩) (.inl x_1) *
          shiftInvBlock A α x U (.inl x_1) q) =
      ∑ w : Fin (A.width ℓ₁.succ),
        (∑ idx : Fin (A.edges ℓ₁).length,
          let e := A.edgeAt ℓ₁ idx
          if e.src = u ∧ e.dst = w then
            match e.label with | .lin L => (L.shift α).evalAlg x | .inv _ => 0
          else 0) * shiftInvBlock A α x U (.inl ⟨ℓ₁.succ, w⟩) q := by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single ℓ₁.succ]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp [shiftLmat_inl_node]
    · intro k' _ hne
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [shiftLmat_inl_node, hne]
    · intro h; simp at h
  have hedge_sum :
      (∑ x_1 : ShiftEdge A,
        shiftLmat A α x (.inl ⟨ℓ₁.castSucc, u⟩) (.inr x_1) *
          shiftInvBlock A α x U (.inr x_1) q) =
      ∑ idx : Fin (A.edges ℓ₁).length,
        (if (A.edgeAt ℓ₁ idx).src = u then
          match (A.edgeAt ℓ₁ idx).label with
          | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹)
        else 0) * shiftInvBlock A α x U (.inr ⟨ℓ₁, idx⟩) q := by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single ℓ₁]
    · refine Finset.sum_congr rfl fun idx _ => ?_
      simp [shiftLmat_inl_edge]
    · intro ℓ' _ hne
      refine Finset.sum_eq_zero fun idx' _ => ?_
      simp [shiftLmat_inl_edge, hne]
    · intro h; simp at h
  rw [hpos_inl, hpos_inr, hnode_sum, hedge_sum, zero_sub]
  abel

private lemma shiftLmat_inl_castSucc_mul_inl {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0)
    (U : (ℓ : Fin d) → Fin (A.edges ℓ).length → S)
    (hUL : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → (1 - L.evalNormHomAlg α x) * U ℓ idx = 1)
    (hUR : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → U ℓ idx * (1 - L.evalNormHomAlg α x) = 1)
    (ℓ₁ : Fin d) (u : Fin (A.width ℓ₁.castSucc))
    (k₂ : Fin (d + 1)) (v : Fin (A.width k₂)) :
    ((1 - shiftLmat A α x) * Matrix.of (shiftInvBlock A α x U))
        (.inl ⟨ℓ₁.castSucc, u⟩) (.inl ⟨k₂, v⟩) =
      (1 : Matrix (ShiftState A) (ShiftState A) S) (.inl ⟨ℓ₁.castSucc, u⟩) (.inl ⟨k₂, v⟩) := by
  rw [shiftLmat_inl_castSucc_sum]
  simp only [Matrix.one_apply]
  have hinv_split :
      (∑ idx : Fin (A.edges ℓ₁).length,
        (if (A.edgeAt ℓ₁ idx).src = u then
          match (A.edgeAt ℓ₁ idx).label with
          | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹)
        else 0) * shiftInvBlock A α x U (.inr ⟨ℓ₁, idx⟩) (.inl ⟨k₂, v⟩)) =
      ∑ w : Fin (A.width ℓ₁.succ),
        (∑ idx : Fin (A.edges ℓ₁).length,
          let e := A.edgeAt ℓ₁ idx
          if e.src = u ∧ e.dst = w then
            match e.label with | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹) * U ℓ₁ idx
          else 0) * (A.shift α).segMatFin x ℓ₁.succ k₂ w v := by
    have hterm : ∀ idx : Fin (A.edges ℓ₁).length,
        (if (A.edgeAt ℓ₁ idx).src = u then
          match (A.edgeAt ℓ₁ idx).label with
          | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹)
        else 0) * shiftInvBlock A α x U (.inr ⟨ℓ₁, idx⟩) (.inl ⟨k₂, v⟩) =
        ∑ w : Fin (A.width ℓ₁.succ),
          (if (A.edgeAt ℓ₁ idx).src = u ∧ (A.edgeAt ℓ₁ idx).dst = w then
            match (A.edgeAt ℓ₁ idx).label with
            | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹) * U ℓ₁ idx
          else 0) * (A.shift α).segMatFin x ℓ₁.succ k₂ w v := by
      intro idx
      rw [Finset.sum_eq_single (A.edgeAt ℓ₁ idx).dst]
      · simp only [shiftInvBlock]
        cases (A.edgeAt ℓ₁ idx).label with
        | lin _ => simp
        | inv L =>
          by_cases hu : (A.edgeAt ℓ₁ idx).src = u
          · simp [hu, mul_assoc]
          · simp [hu]
      · intro w _ hne; cases (A.edgeAt ℓ₁ idx).label <;> simp [Ne.symm hne]
      · intro h; simp at h
    simp_rw [hterm, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hinv_split]
  have hcomb :
      (∑ w : Fin (A.width ℓ₁.succ),
        (∑ idx : Fin (A.edges ℓ₁).length,
          let e := A.edgeAt ℓ₁ idx
          if e.src = u ∧ e.dst = w then
            match e.label with | .lin L => (L.shift α).evalAlg x | .inv _ => 0
          else 0) * (A.shift α).segMatFin x ℓ₁.succ k₂ w v) +
      (∑ w : Fin (A.width ℓ₁.succ),
        (∑ idx : Fin (A.edges ℓ₁).length,
          let e := A.edgeAt ℓ₁ idx
          if e.src = u ∧ e.dst = w then
            match e.label with | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹) * U ℓ₁ idx
          else 0) * (A.shift α).segMatFin x ℓ₁.succ k₂ w v) =
      ((A.shift α).layerMatInAlg x ℓ₁ * (A.shift α).segMatFin x ℓ₁.succ k₂) u v := by
    rw [← Finset.sum_add_distrib]
    erw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← add_mul, shiftLmat_layerMat A α x hα U hUL hUR, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    dsimp only
    cases (A.edgeAt ℓ₁ idx).label <;>
      by_cases h1 : (A.edgeAt ℓ₁ idx).src = u ∧ (A.edgeAt ℓ₁ idx).dst = w <;> simp [h1]
  have hmain : (A.shift α).segMatFin x ℓ₁.castSucc k₂ u v -
        ((A.shift α).layerMatInAlg x ℓ₁ * (A.shift α).segMatFin x ℓ₁.succ k₂) u v =
      if (Sum.inl ⟨ℓ₁.castSucc, u⟩ : ShiftState A) = .inl ⟨k₂, v⟩ then 1 else 0 := by
    by_cases hk : ℓ₁.succ.val ≤ k₂.val
    · rw [(A.shift α).segMatFin_succ_left x ℓ₁ k₂ hk, sub_self]
      have hne_k : ℓ₁.castSucc ≠ k₂ := fun h => by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
      simp [sum_inl_fst_ne hne_k u v]
    · have hlt_succ : k₂.val < ℓ₁.succ.val := Nat.lt_of_not_le hk
      rw [(A.shift α).segMatFin_of_lt x hlt_succ, Matrix.mul_zero]
      erw [Matrix.zero_apply]
      rw [sub_zero]
      by_cases hk_eq : k₂ = ℓ₁.castSucc
      · subst hk_eq
        rw [(A.shift α).segMatFin_self x ℓ₁.castSucc]
        erw [Matrix.one_apply]
        by_cases huv : u = v <;> simp [huv]
      · have hlt_cs : k₂.val < ℓ₁.castSucc.val := by
          have h1 : k₂.val ≤ ℓ₁.val := by simpa [Fin.val_succ] using Nat.lt_succ_iff.mp hlt_succ
          exact lt_of_le_of_ne h1 (fun h => hk_eq (Fin.ext (by simp [h])))
        rw [(A.shift α).segMatFin_of_lt x hlt_cs]
        erw [Matrix.zero_apply]
        simp [sum_inl_fst_ne (Ne.symm hk_eq) u v]
  calc
    shiftInvBlock A α x U (.inl ⟨ℓ₁.castSucc, u⟩) (.inl ⟨k₂, v⟩) - _ - _
      = (A.shift α).segMatFin x ℓ₁.castSucc k₂ u v -
          ((A.shift α).layerMatInAlg x ℓ₁ * (A.shift α).segMatFin x ℓ₁.succ k₂) u v := by
        dsimp only [shiftInvBlock]; rw [sub_sub, hcomb]
    _ = _ := hmain

private lemma shiftLmat_inl_castSucc_mul_inr {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0)
    (U : (ℓ : Fin d) → Fin (A.edges ℓ).length → S)
    (hUL : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → (1 - L.evalNormHomAlg α x) * U ℓ idx = 1)
    (hUR : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → U ℓ idx * (1 - L.evalNormHomAlg α x) = 1)
    (ℓ₁ : Fin d) (u : Fin (A.width ℓ₁.castSucc))
    (ℓ₂ : Fin d) (idx₂ : Fin (A.edges ℓ₂).length) :
    ((1 - shiftLmat A α x) * Matrix.of (shiftInvBlock A α x U))
        (.inl ⟨ℓ₁.castSucc, u⟩) (.inr ⟨ℓ₂, idx₂⟩) =
      (1 : Matrix (ShiftState A) (ShiftState A) S) (.inl ⟨ℓ₁.castSucc, u⟩) (.inr ⟨ℓ₂, idx₂⟩) := by
  have hne_id : (Sum.inl ⟨ℓ₁.castSucc, u⟩ : ShiftState A) ≠ .inr ⟨ℓ₂, idx₂⟩ := by
    intro h; cases h
  simp only [Matrix.one_apply, hne_id, ↓reduceIte]
  rw [shiftLmat_inl_castSucc_sum]
  cases hlbl₂ : (A.edgeAt ℓ₂ idx₂).label with
  | lin _ =>
    have hS1 : (∑ w : Fin (A.width ℓ₁.succ),
        (∑ idx : Fin (A.edges ℓ₁).length,
          if (A.edgeAt ℓ₁ idx).src = u ∧ (A.edgeAt ℓ₁ idx).dst = w then
            match (A.edgeAt ℓ₁ idx).label with | .lin L => (L.shift α).evalAlg x | .inv _ => 0
          else 0) * shiftInvBlock A α x U (.inl ⟨ℓ₁.succ, w⟩) (.inr ⟨ℓ₂, idx₂⟩)) = 0 :=
      Finset.sum_eq_zero fun w _ => by simp [shiftInvBlock, hlbl₂]
    have hS2 : (∑ idx : Fin (A.edges ℓ₁).length,
        (if (A.edgeAt ℓ₁ idx).src = u then
          match (A.edgeAt ℓ₁ idx).label with
          | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹)
        else 0) * shiftInvBlock A α x U (.inr ⟨ℓ₁, idx⟩) (.inr ⟨ℓ₂, idx₂⟩)) = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      by_cases hs : (⟨ℓ₁, idx⟩ : ShiftEdge A) = ⟨ℓ₂, idx₂⟩
      · have h12 : ℓ₁ = ℓ₂ := congrArg Sigma.fst hs
        subst h12
        have hidx : idx = idx₂ := eq_of_heq (Sigma.ext_iff.mp hs).2
        subst hidx
        simp [hlbl₂]
      · simp [shiftInvBlock, hs, hlbl₂]
    rw [hS1, hS2]
    simp [shiftInvBlock, hlbl₂]
  | inv L₂ =>
    let tail := algebraMap F S ((L₂.eval α)⁻¹) * U ℓ₂ idx₂
    by_cases hlt : ℓ₁.val < ℓ₂.val
    · have hk2_ge : ℓ₁.succ.val ≤ ℓ₂.castSucc.val := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      have hne_lr : ∀ idx : Fin (A.edges ℓ₁).length,
          (⟨ℓ₁, idx⟩ : ShiftEdge A) ≠ ⟨ℓ₂, idx₂⟩ := fun idx h => by
        have := congrArg (Fin.val ∘ Sigma.fst) h; dsimp at this; omega
      have hnode_rw :
          (∑ w : Fin (A.width ℓ₁.succ),
            (∑ idx : Fin (A.edges ℓ₁).length,
              let e := A.edgeAt ℓ₁ idx
              if e.src = u ∧ e.dst = w then
                match e.label with | .lin L => (L.shift α).evalAlg x | .inv _ => 0
              else 0) * shiftInvBlock A α x U (.inl ⟨ℓ₁.succ, w⟩) (.inr ⟨ℓ₂, idx₂⟩)) =
          (∑ w : Fin (A.width ℓ₁.succ),
            (∑ idx : Fin (A.edges ℓ₁).length,
              let e := A.edgeAt ℓ₁ idx
              if e.src = u ∧ e.dst = w then
                match e.label with | .lin L => (L.shift α).evalAlg x | .inv _ => 0
              else 0) * (A.shift α).segMatFin x ℓ₁.succ ℓ₂.castSucc w
                (A.edgeAt ℓ₂ idx₂).src) * tail := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [shiftInvBlock, hlbl₂, tail, mul_assoc]
      have hedge_rw :
          (∑ idx : Fin (A.edges ℓ₁).length,
            (if (A.edgeAt ℓ₁ idx).src = u then
              match (A.edgeAt ℓ₁ idx).label with
              | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹)
            else 0) * shiftInvBlock A α x U (.inr ⟨ℓ₁, idx⟩) (.inr ⟨ℓ₂, idx₂⟩)) =
          (∑ w : Fin (A.width ℓ₁.succ),
            (∑ idx : Fin (A.edges ℓ₁).length,
              let e := A.edgeAt ℓ₁ idx
              if e.src = u ∧ e.dst = w then
                match e.label with
                | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹) * U ℓ₁ idx
              else 0) * (A.shift α).segMatFin x ℓ₁.succ ℓ₂.castSucc w
                (A.edgeAt ℓ₂ idx₂).src) * tail := by
        rw [Finset.sum_mul]
        have hterm : ∀ idx : Fin (A.edges ℓ₁).length,
            (if (A.edgeAt ℓ₁ idx).src = u then
              match (A.edgeAt ℓ₁ idx).label with
              | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹)
            else 0) * shiftInvBlock A α x U (.inr ⟨ℓ₁, idx⟩) (.inr ⟨ℓ₂, idx₂⟩) =
            ∑ w : Fin (A.width ℓ₁.succ),
              (if (A.edgeAt ℓ₁ idx).src = u ∧ (A.edgeAt ℓ₁ idx).dst = w then
                match (A.edgeAt ℓ₁ idx).label with
                | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹) * U ℓ₁ idx
              else 0) * ((A.shift α).segMatFin x ℓ₁.succ ℓ₂.castSucc w
                (A.edgeAt ℓ₂ idx₂).src * tail) := by
          intro idx
          rw [Finset.sum_eq_single (A.edgeAt ℓ₁ idx).dst]
          · simp only [shiftInvBlock, hne_lr idx, ↓reduceIte, hlbl₂]
            cases (A.edgeAt ℓ₁ idx).label with
            | lin _ => simp
            | inv L =>
              by_cases hu : (A.edgeAt ℓ₁ idx).src = u
              · simp [hu, tail, mul_assoc]
              · simp [hu]
          · intro w _ hne; cases (A.edgeAt ℓ₁ idx).label <;> simp [Ne.symm hne]
          · intro h; simp at h
        simp_rw [hterm, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp_rw [← mul_assoc]
      rw [hnode_rw, hedge_rw]
      have hcomb :
          (∑ w : Fin (A.width ℓ₁.succ),
            (∑ idx : Fin (A.edges ℓ₁).length,
              let e := A.edgeAt ℓ₁ idx
              if e.src = u ∧ e.dst = w then
                match e.label with | .lin L => (L.shift α).evalAlg x | .inv _ => 0
              else 0) * (A.shift α).segMatFin x ℓ₁.succ ℓ₂.castSucc w
                (A.edgeAt ℓ₂ idx₂).src) +
          (∑ w : Fin (A.width ℓ₁.succ),
            (∑ idx : Fin (A.edges ℓ₁).length,
              let e := A.edgeAt ℓ₁ idx
              if e.src = u ∧ e.dst = w then
                match e.label with
                | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹) * U ℓ₁ idx
              else 0) * (A.shift α).segMatFin x ℓ₁.succ ℓ₂.castSucc w
                (A.edgeAt ℓ₂ idx₂).src) =
          ((A.shift α).layerMatInAlg x ℓ₁ *
            (A.shift α).segMatFin x ℓ₁.succ ℓ₂.castSucc) u (A.edgeAt ℓ₂ idx₂).src := by
        rw [← Finset.sum_add_distrib]
        erw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← add_mul, shiftLmat_layerMat A α x hα U hUL hUR, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun idx _ => ?_
        dsimp only
        cases (A.edgeAt ℓ₁ idx).label <;>
          by_cases h1 : (A.edgeAt ℓ₁ idx).src = u ∧ (A.edgeAt ℓ₁ idx).dst = w <;> simp [h1]
      have hpeel := congrArg (fun M => M u (A.edgeAt ℓ₂ idx₂).src)
        ((A.shift α).segMatFin_succ_left x ℓ₁ ℓ₂.castSucc hk2_ge)
      simp only [shiftInvBlock, hlbl₂]
      rw [sub_sub, ← add_mul, hcomb, ← sub_mul, ← hpeel, sub_self, zero_mul]
    · have hlt_succ : ℓ₂.castSucc.val < ℓ₁.succ.val := by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      have hnode0 : (∑ w : Fin (A.width ℓ₁.succ),
          (∑ idx : Fin (A.edges ℓ₁).length,
            let e := A.edgeAt ℓ₁ idx
            if e.src = u ∧ e.dst = w then
              match e.label with | .lin L => (L.shift α).evalAlg x | .inv _ => 0
            else 0) * shiftInvBlock A α x U (.inl ⟨ℓ₁.succ, w⟩) (.inr ⟨ℓ₂, idx₂⟩)) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        simp only [shiftInvBlock, hlbl₂, (A.shift α).segMatFin_of_lt x hlt_succ]
        erw [Matrix.zero_apply]
        simp
      rw [hnode0, sub_zero]
      by_cases h12 : ℓ₁ = ℓ₂
      · subst h12
        have hhedge : (∑ idx : Fin (A.edges ℓ₁).length,
            (if (A.edgeAt ℓ₁ idx).src = u then
              match (A.edgeAt ℓ₁ idx).label with
              | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹)
            else 0) * shiftInvBlock A α x U (.inr ⟨ℓ₁, idx⟩) (.inr ⟨ℓ₁, idx₂⟩)) =
            if (A.edgeAt ℓ₁ idx₂).src = u then
              algebraMap F S ((L₂.eval α)⁻¹) * U ℓ₁ idx₂ else 0 := by
          rw [Finset.sum_eq_single idx₂]
          · simp [shiftInvBlock, hlbl₂]
          · intro idx _ hne
            have hne' : (⟨ℓ₁, idx⟩ : ShiftEdge A) ≠ ⟨ℓ₁, idx₂⟩ := fun h =>
              hne (eq_of_heq (Sigma.ext_iff.mp h).2)
            simp only [shiftInvBlock, hne', ↓reduceIte, hlbl₂,
              (A.shift α).segMatFin_of_lt x hlt_succ]
            cases (A.edgeAt ℓ₁ idx).label with
            | lin _ => simp
            | inv _ => erw [Matrix.zero_apply]; simp
          · intro h; simp at h
        rw [hhedge]
        simp only [shiftInvBlock, hlbl₂, (A.shift α).segMatFin_self x ℓ₁.castSucc]
        erw [Matrix.one_apply]
        by_cases hu : (A.edgeAt ℓ₁ idx₂).src = u
        · simp [hu]
        · simp [hu, Ne.symm hu]
      · have hne_lr : ∀ idx : Fin (A.edges ℓ₁).length,
            (⟨ℓ₁, idx⟩ : ShiftEdge A) ≠ ⟨ℓ₂, idx₂⟩ := fun idx h =>
          h12 (congrArg Sigma.fst h)
        have hlt_cs : ℓ₂.castSucc.val < ℓ₁.castSucc.val := by
          simp only [Fin.val_castSucc]; omega
        have hedge0 : (∑ idx : Fin (A.edges ℓ₁).length,
            (if (A.edgeAt ℓ₁ idx).src = u then
              match (A.edgeAt ℓ₁ idx).label with
              | .lin _ => 0 | .inv L => algebraMap F S ((L.eval α)⁻¹)
            else 0) * shiftInvBlock A α x U (.inr ⟨ℓ₁, idx⟩) (.inr ⟨ℓ₂, idx₂⟩)) = 0 := by
          refine Finset.sum_eq_zero fun idx _ => ?_
          simp only [shiftInvBlock, hne_lr idx, ↓reduceIte, hlbl₂,
            (A.shift α).segMatFin_of_lt x hlt_succ]
          cases (A.edgeAt ℓ₁ idx).label with
          | lin _ => simp
          | inv _ => erw [Matrix.zero_apply]; simp
        rw [hedge0, sub_zero]
        simp only [shiftInvBlock, hlbl₂, (A.shift α).segMatFin_of_lt x hlt_cs]
        erw [Matrix.zero_apply]
        simp

private lemma shiftLmat_inr_mul {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (U : (ℓ : Fin d) → Fin (A.edges ℓ).length → S)
    (hUL : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → (1 - L.evalNormHomAlg α x) * U ℓ idx = 1)
    (ℓ₁ : Fin d) (idx₁ : Fin (A.edges ℓ₁).length) (q : ShiftState A) :
    ((1 - shiftLmat A α x) * Matrix.of (shiftInvBlock A α x U)) (.inr ⟨ℓ₁, idx₁⟩) q =
      (1 : Matrix (ShiftState A) (ShiftState A) S) (.inr ⟨ℓ₁, idx₁⟩) q := by
  rw [Matrix.mul_apply]
  cases hlbl₁ : (A.edgeAt ℓ₁ idx₁).label with
  | lin L₁ =>
    have hrow : ∀ r : ShiftState A,
        (1 - shiftLmat A α x) (.inr ⟨ℓ₁, idx₁⟩) r =
          if (.inr ⟨ℓ₁, idx₁⟩ : ShiftState A) = r then 1 else 0 := fun r => by
      simp [Matrix.sub_apply, Matrix.one_apply, shiftLmat_inr, hlbl₁]
    simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rcases q with ⟨k₂, v⟩ | ⟨ℓ₂, idx₂⟩
    · simp [shiftInvBlock, hlbl₁]
    · simp only [Matrix.of_apply, shiftInvBlock, Matrix.one_apply]
      by_cases hsame : (⟨ℓ₁, idx₁⟩ : ShiftEdge A) = ⟨ℓ₂, idx₂⟩
      · have heq := congrArg Sigma.fst hsame
        subst heq
        have hidx : idx₁ = idx₂ := eq_of_heq (Sigma.ext_iff.mp hsame).2
        subst hidx
        simp [hlbl₁]
      · have hne : (Sum.inr ⟨ℓ₁, idx₁⟩ : ShiftState A) ≠ .inr ⟨ℓ₂, idx₂⟩ := fun h => by
          cases h; exact hsame rfl
        simp [hne, hsame, hlbl₁]
  | inv L₁ =>
    have hterm : ∀ r : ShiftState A,
        (1 - shiftLmat A α x) (.inr ⟨ℓ₁, idx₁⟩) r * Matrix.of (shiftInvBlock A α x U) r q =
          (if r = .inr ⟨ℓ₁, idx₁⟩ then
            (1 - L₁.evalNormHomAlg α x) * shiftInvBlock A α x U (.inr ⟨ℓ₁, idx₁⟩) q else 0) -
          (if r = .inl ⟨ℓ₁.succ, (A.edgeAt ℓ₁ idx₁).dst⟩ then
            shiftInvBlock A α x U (.inl ⟨ℓ₁.succ, (A.edgeAt ℓ₁ idx₁).dst⟩) q else 0) := by
      intro r
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, shiftLmat_inr, hlbl₁]
      by_cases h1 : r = .inr ⟨ℓ₁, idx₁⟩ <;> by_cases h2 : r = .inl ⟨ℓ₁.succ, (A.edgeAt ℓ₁ idx₁).dst⟩
      · subst h1; cases h2
      · subst h1; simp [h2]
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rcases q with ⟨k₂, v⟩ | ⟨ℓ₂, idx₂⟩
    · simp only [shiftInvBlock, hlbl₁, Matrix.one_apply]
      have hne : (Sum.inr ⟨ℓ₁, idx₁⟩ : ShiftState A) ≠ .inl ⟨k₂, v⟩ := by intro h; cases h
      simp only [hne, ↓reduceIte, ← mul_assoc, hUL ℓ₁ idx₁ L₁ hlbl₁, one_mul, sub_self]
    · simp only [shiftInvBlock, Matrix.one_apply]
      by_cases hsame : (⟨ℓ₁, idx₁⟩ : ShiftEdge A) = ⟨ℓ₂, idx₂⟩
      · have h12 : ℓ₁ = ℓ₂ := congrArg Sigma.fst hsame
        subst h12
        have hidx : idx₁ = idx₂ := eq_of_heq (Sigma.ext_iff.mp hsame).2
        subst hidx
        have hlt : ℓ₁.castSucc.val < ℓ₁.succ.val := by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega
        simp only [↓reduceIte, hlbl₁, (A.shift α).segMatFin_of_lt x hlt]
        erw [Matrix.zero_apply]
        simp only [zero_mul, sub_zero]
        exact hUL ℓ₁ idx₁ L₁ hlbl₁
      · have hne : (Sum.inr ⟨ℓ₁, idx₁⟩ : ShiftState A) ≠ .inr ⟨ℓ₂, idx₂⟩ := fun h => by
          cases h; exact hsame rfl
        simp only [hne, ↓reduceIte, hsame, hlbl₁]
        cases hlbl₂ : (A.edgeAt ℓ₂ idx₂).label with
        | lin _ => simp
        | inv L₂ =>
          dsimp only
          rw [← mul_assoc (1 - L₁.evalNormHomAlg α x),
            ← mul_assoc (1 - L₁.evalNormHomAlg α x), hUL ℓ₁ idx₁ L₁ hlbl₁, one_mul, sub_self]

private lemma one_sub_Lmat_mul_shiftInvBlock {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0)
    (U : (ℓ : Fin d) → Fin (A.edges ℓ).length → S)
    (hUL : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → (1 - L.evalNormHomAlg α x) * U ℓ idx = 1)
    (hUR : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → U ℓ idx * (1 - L.evalNormHomAlg α x) = 1) :
    (1 - shiftLmat A α x) * Matrix.of (shiftInvBlock A α x U) = 1 := by
  ext p q
  rcases p with ⟨k₁, u⟩ | ⟨ℓ₁, idx₁⟩
  · by_cases hk₁ : k₁ = Fin.last d
    · subst hk₁
      exact shiftLmat_inl_last_mul A α x U u q
    · obtain ⟨ℓ₁, rfl⟩ : ∃ ℓ₁ : Fin d, k₁ = ℓ₁.castSucc :=
        ⟨⟨k₁.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp k₁.isLt) fun h => hk₁ (Fin.ext (by simp [h]))⟩,
          Fin.ext rfl⟩
      rcases q with ⟨k₂, v⟩ | ⟨ℓ₂, idx₂⟩
      · exact shiftLmat_inl_castSucc_mul_inl A α x hα U hUL hUR ℓ₁ u k₂ v
      · exact shiftLmat_inl_castSucc_mul_inr A α x hα U hUL hUR ℓ₁ u ℓ₂ idx₂
  · exact shiftLmat_inr_mul A α x U hUL ℓ₁ idx₁ q

/-- **Generic Shifted-Automaton Matrix Factorization Theorem (`evalInAlg_shift_eq_S_mat`):**
For any `F`-algebra `S` and `x : Fin n → S`, whenever every inverted edge `(ℓ, idx)` has a
two-sided inverse `U ℓ idx` of `1 - L̃_e(x)` and `S_mat` is a left inverse of `1 - K_mat`
over `Matrix (ShiftState A) (ShiftState A) S`, evaluation `(A.shift α).evalInAlg x` equals
`initQ_S ⬝ᵥ (S_mat *ᵥ (epsElim_S *ᵥ finalQ_S))`. -/
theorem evalInAlg_shift_eq_S_mat {F S : Type*} [Field F] [Ring S] [Algebra F S]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (x : Fin n → S)
    (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0)
    (U : (ℓ : Fin d) → Fin (A.edges ℓ).length → S)
    (hUL : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → (1 - L.evalNormHomAlg α x) * U ℓ idx = 1)
    (hUR : ∀ (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) (L : AffineLF F n),
      (A.edgeAt ℓ idx).label = .inv L → U ℓ idx * (1 - L.evalNormHomAlg α x) = 1)
    (S_mat : Matrix (ShiftState A) (ShiftState A) S)
    (hS : S_mat * (1 - ∑ i : Fin n,
      Matrix.of fun p q => algebraMap F S ((epsElim A α * varMat A α i) p q) * x i) = 1) :
    (A.shift α).evalInAlg x =
      (fun p => algebraMap F S (initQ A p)) ⬝ᵥ
        (S_mat *ᵥ ((epsElim A α).map (algebraMap F S) *ᵥ
          (fun q => algebraMap F S (finalQ A q)))) := by
  let Lmat : Matrix (ShiftState A) (ShiftState A) S :=
    (epsMat A α).map (algebraMap F S) +
      ∑ i : Fin n, Matrix.of fun p q => algebraMap F S (varMat A α i p q) * x i
  let C₀S : Matrix (ShiftState A) (ShiftState A) S := (epsElim A α).map (algebraMap F S)
  let Kmat : Matrix (ShiftState A) (ShiftState A) S :=
    ∑ i : Fin n, Matrix.of fun p q => algebraMap F S ((epsElim A α * varMat A α i) p q) * x i
  let G_inv : Matrix (ShiftState A) (ShiftState A) S := Matrix.of (shiftInvBlock A α x U)
  have hL : (1 - Lmat) * G_inv = 1 :=
    one_sub_Lmat_mul_shiftInvBlock A α x hα U hUL hUR
  have hC₀_mul_right : ∀ (B : Matrix (ShiftState A) (ShiftState A) F) (s : S),
      C₀S * (Matrix.of fun p q => algebraMap F S (B p q) * s) =
        Matrix.of fun p q => algebraMap F S ((epsElim A α * B) p q) * s := by
    intro B s
    ext p q
    simp only [C₀S, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      Finset.sum_mul, mul_assoc]
  have hmap_mul : C₀S * ((epsMat A α).map (algebraMap F S)) =
      (epsElim A α * epsMat A α).map (algebraMap F S) := by
    ext p q
    simp only [C₀S, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  have hC₀L : C₀S * (1 - Lmat) = 1 - Kmat := by
    have h1 : C₀S * (1 - (epsMat A α).map (algebraMap F S)) = 1 := by
      have hmul : C₀S * ((1 - epsMat A α).map (algebraMap F S)) =
          (epsElim A α * (1 - epsMat A α)).map (algebraMap F S) := by
        ext p q
        simp only [C₀S, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
      have hsub_map : (1 : Matrix (ShiftState A) (ShiftState A) S) -
          (epsMat A α).map (algebraMap F S) = (1 - epsMat A α).map (algebraMap F S) := by
        ext p q
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, map_sub]
        split_ifs <;> simp
      rw [hsub_map, hmul, epsElim_mul_one_sub_epsMat A α]
      ext p q
      simp only [Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    have hL_split : (1 - Lmat) =
        (1 - (epsMat A α).map (algebraMap F S)) -
          ∑ i : Fin n, Matrix.of fun p q => algebraMap F S (varMat A α i p q) * x i := by
      dsimp only [Lmat]; abel
    rw [hL_split, mul_sub, h1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => hC₀_mul_right (varMat A α i) (x i)
  have hG_eq : G_inv = S_mat * C₀S := by
    calc
      G_inv = 1 * G_inv := (one_mul _).symm
      _ = (S_mat * (1 - Kmat)) * G_inv := by rw [hS]
      _ = (S_mat * (C₀S * (1 - Lmat))) * G_inv := by rw [hC₀L]
      _ = (S_mat * C₀S) * ((1 - Lmat) * G_inv) := by simp only [Matrix.mul_assoc]
      _ = S_mat * C₀S := by rw [hL, mul_one]
  -- Evaluate `initQ_S ⬝ᵥ (G_inv *ᵥ finalQ_S)` on the left and compare with `(A.shift α).evalInAlg x`.
  let initS : ShiftState A → S := fun p => algebraMap F S (initQ A p)
  let finalS : ShiftState A → S := fun q => algebraMap F S (finalQ A q)
  have heval_G : initS ⬝ᵥ (G_inv *ᵥ finalS) = (A.shift α).evalInAlg x := by
    rw [dotProduct, Fintype.sum_sum_type]
    have hinit_inr : (∑ p : ShiftEdge A, initS (.inr p) * (G_inv *ᵥ finalS) (.inr p)) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [initS, initQ]
    rw [hinit_inr, add_zero, Fintype.sum_sigma]
    rw [Finset.sum_eq_single (0 : Fin (d + 1))]
    · have hG_last : ∀ u : Fin (A.width 0),
          (G_inv *ᵥ finalS) (.inl ⟨0, u⟩) =
            ∑ v : Fin (A.width (Fin.last d)),
              (A.shift α).prefixMatInAlg x u v * algebraMap F S (A.acceptVec v) := by
        intro u
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        have hfin_inr : (∑ q : ShiftEdge A, G_inv (.inl ⟨0, u⟩) (.inr q) * finalS (.inr q)) = 0 :=
          Finset.sum_eq_zero fun q _ => by simp [finalS, finalQ]
        rw [hfin_inr, add_zero, Fintype.sum_sigma]
        rw [Finset.sum_eq_single (Fin.last d)]
        · refine Finset.sum_congr rfl fun v _ => ?_
          refine congrArg₂ (· * ·) ?_ ?_
          · have hseg := congrArg (fun M => M u v) ((A.shift α).segMatFin_0_last x)
            simpa [G_inv, shiftInvBlock] using hseg
          · simp [finalS, finalQ]
        · intro k _ hne
          refine Finset.sum_eq_zero fun v _ => ?_
          have hkd : k.val ≠ d := fun h => hne (Fin.ext (by simp [h]))
          simp [finalS, finalQ, hkd]
        · intro h; simp at h
      unfold InvLinearABP.evalInAlg
      simp only [dotProduct, Matrix.vecMul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hG_last u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hs : initQ A (.inl ⟨0, u⟩) = (A.shift α).startVec u := by
        simp [initQ, InvLinearABP.shift]
      have ha : A.acceptVec v = (A.shift α).acceptVec v := rfl
      dsimp only [initS]
      rw [hs, ha, mul_assoc]
    · intro k _ hne
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [initS, initQ, hne]
    · intro h; simp at h
  rw [← heval_G, hG_eq, Matrix.mulVec_mulVec]

end EpsilonFreeWFA

/-! ## Section 4: Zero-Analysis `Claim 13` over `M_t(F⟦T⟧)` and `Lemma 11` -/

section FormalPowerSeriesAndPathAutomaton

/-- Word product evaluation `M(w₀) * M(w₁) * ⋯ * M(w_{k-1})` in a monoid `S`. -/
def evalWord {S : Type*} [Monoid S] {n : Nat} (M : Fin n → S) : List (Fin n) → S
  | [] => 1
  | i :: w => M i * evalWord M w

/-- Empty-word product `evalWord M []` equals `1`. -/
@[simp]
theorem evalWord_nil {S : Type*} [Monoid S] {n : Nat} (M : Fin n → S) :
    evalWord M [] = 1 := rfl

/-- Cons-step product `evalWord M (i :: w)` equals `M i * evalWord M w`. -/
@[simp]
theorem evalWord_cons {S : Type*} [Monoid S] {n : Nat} (M : Fin n → S)
    (i : Fin n) (w : List (Fin n)) :
    evalWord M (i :: w) = M i * evalWord M w := rfl

/-- `evalWord` commutes with monoid/ring homomorphisms. -/
theorem map_evalWord {S T : Type*} [Ring S] [Ring T] {n : Nat}
    (φ : S →+* T) (M : Fin n → S) :
    ∀ w : List (Fin n), φ (evalWord M w) = evalWord (fun i => φ (M i)) w
  | [] => map_one φ
  | i :: w => by simp only [evalWord_cons, map_mul, map_evalWord φ M w]

private noncomputable def shiftKMat {F R₀ : Type*} [Field F] [Ring R₀] [Algebra F R₀]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → R₀) :
    Matrix (ShiftState A) (ShiftState A) R₀ :=
  ∑ i : Fin n, Matrix.of fun p q => algebraMap F R₀ ((epsElim A α * varMat A α i) p q) * M' i

private lemma shiftKMat_mul_scalar_right {F R₀ : Type*} [Field F] [Ring R₀] [Algebra F R₀]
    {Q : Type*} [Fintype Q] [DecidableEq Q] (B₁ B₂ : Matrix Q Q F) (s₁ s₂ : R₀) :
    (Matrix.of fun p q => algebraMap F R₀ (B₁ p q) * s₁) *
      (Matrix.of fun p q => algebraMap F R₀ (B₂ p q) * s₂) =
      Matrix.of fun p q => algebraMap F R₀ ((B₁ * B₂) p q) * (s₁ * s₂) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc
    (algebraMap F R₀ (B₁ p r) * s₁) * (algebraMap F R₀ (B₂ r q) * s₂)
      = algebraMap F R₀ (B₁ p r) * (s₁ * algebraMap F R₀ (B₂ r q)) * s₂ := by simp only [mul_assoc]
    _ = algebraMap F R₀ (B₁ p r) * (algebraMap F R₀ (B₂ r q) * s₁) * s₂ := by
        rw [Algebra.commutes (B₂ r q) s₁]
    _ = (algebraMap F R₀ (B₁ p r) * algebraMap F R₀ (B₂ r q)) * (s₁ * s₂) := by simp only [mul_assoc]

private lemma shiftKMat_pow_mul_epsElim {F R₀ : Type*} [Field F] [Ring R₀] [Algebra F R₀]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → R₀) :
    ∀ m : Nat,
      (shiftKMat A α M' ^ m) * (epsElim A α).map (algebraMap F R₀) =
        ∑ w : Fin m → Fin n, Matrix.of fun p q =>
          algebraMap F R₀ ((shiftTransWord A α (List.ofFn w) * epsElim A α) p q) *
            evalWord M' (List.ofFn w) := by
  intro m; induction m with
  | zero =>
    have h0 : (Fin 0 → Fin n) ≃ Unit :=
      ⟨fun _ => (), fun _ => Fin.elim0, fun _ => funext fun x => Fin.elim0 x, fun _ => rfl⟩
    rw [← Equiv.sum_comp h0.symm]; ext p q; simp [shiftTransWord]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_assoc, ih]; dsimp only [shiftKMat]; rw [Finset.sum_mul]
    have hprod :
        (∑ i : Fin n, (Matrix.of fun p q => algebraMap F R₀ ((epsElim A α * varMat A α i) p q) * M' i) *
            ∑ w : Fin m → Fin n, Matrix.of fun p q =>
              algebraMap F R₀ ((shiftTransWord A α (List.ofFn w) * epsElim A α) p q) *
                evalWord M' (List.ofFn w)) =
          ∑ i : Fin n, ∑ w : Fin m → Fin n, Matrix.of fun p q =>
            algebraMap F R₀ ((shiftTransWord A α (i :: List.ofFn w) * epsElim A α) p q) *
              evalWord M' (i :: List.ofFn w) := by
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [shiftKMat_mul_scalar_right]; simp only [shiftTransWord, evalWord, Matrix.mul_assoc]
    rw [hprod]
    let eCons : Fin n × (Fin m → Fin n) ≃ (Fin (m + 1) → Fin n) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun p => Prod.ext (by simp) (by funext j; simp)
        right_inv := fun f => funext fun j => Fin.cases rfl (fun _ => rfl) j }
    rw [← Fintype.sum_prod_type', Fintype.sum_equiv eCons]; intro p; simp [eCons, List.ofFn_succ]

private lemma shiftKMat_pow_series {F R₀ : Type*} [Field F] [Ring R₀] [Algebra F R₀]
    {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → R₀) (m : Nat) :
    (fun p => algebraMap F R₀ (initQ A p)) ⬝ᵥ
        ((shiftKMat A α M' ^ m) *ᵥ
          ((epsElim A α).map (algebraMap F R₀) *ᵥ (fun q => algebraMap F R₀ (finalQ A q)))) =
      ∑ w : Fin m → Fin n,
        algebraMap F R₀ (wfaSeries (shiftedWFA A α) (List.ofFn w)) * evalWord M' (List.ofFn w) := by
  rw [Matrix.mulVec_mulVec, shiftKMat_pow_mul_epsElim]
  have hdot : ∀ w : Fin m → Fin n,
      (fun p => algebraMap F R₀ (initQ A p)) ⬝ᵥ
        ((Matrix.of fun p q =>
          algebraMap F R₀ ((shiftTransWord A α (List.ofFn w) * epsElim A α) p q) *
            evalWord M' (List.ofFn w)) *ᵥ (fun q => algebraMap F R₀ (finalQ A q))) =
      algebraMap F R₀ (wfaSeries (shiftedWFA A α) (List.ofFn w)) * evalWord M' (List.ofFn w) := by
    intro w; rw [wfaSeries_shiftedWFA_eq]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mid _ => Finset.sum_congr rfl fun fin _ => ?_
    calc algebraMap F R₀ (initQ A p) * (algebraMap F R₀ (shiftTransWord A α (List.ofFn w) p mid) *
          algebraMap F R₀ (epsElim A α mid fin) * evalWord M' (List.ofFn w) * algebraMap F R₀ (finalQ A fin))
        = (algebraMap F R₀ (initQ A p) * (algebraMap F R₀ (shiftTransWord A α (List.ofFn w) p mid) *
          algebraMap F R₀ (epsElim A α mid fin))) * (evalWord M' (List.ofFn w) *
          algebraMap F R₀ (finalQ A fin)) := by simp only [mul_assoc]
      _ = (algebraMap F R₀ (initQ A p) * (algebraMap F R₀ (shiftTransWord A α (List.ofFn w) p mid) *
          algebraMap F R₀ (epsElim A α mid fin))) * (algebraMap F R₀ (finalQ A fin) *
          evalWord M' (List.ofFn w)) := by rw [Algebra.commutes (finalQ A fin) (evalWord M' (List.ofFn w))]
      _ = algebraMap F R₀ (initQ A p) * (algebraMap F R₀ (shiftTransWord A α (List.ofFn w) p mid) *
          (algebraMap F R₀ (epsElim A α mid fin) * algebraMap F R₀ (finalQ A fin))) *
          evalWord M' (List.ofFn w) := by simp only [mul_assoc]
  symm; simp only [← hdot, dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

@[simp] private lemma algebraMap_self_apply {F : Type*} [CommRing F] (c : F) :
    algebraMap F F c = c := rfl

private lemma matrix_algebraMap_apply {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]
    {t : Nat} (c : F) (a b : Fin t) :
    algebraMap F (Matrix (Fin t) (Fin t) R) c a b =
      if a = b then algebraMap F R c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
  split_ifs with h <;> simp [Algebra.smul_def]

private lemma matrix_algebraMap_mul_apply {F : Type*} [CommRing F] {t : Nat}
    (c : F) (B : Matrix (Fin t) (Fin t) F) (x y : Fin t) :
    (algebraMap F (Matrix (Fin t) (Fin t) F) c * B) x y = c * B x y := by
  simp only [Matrix.mul_apply, matrix_algebraMap_apply, algebraMap_self_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Scale every entry of a `t × t` matrix over `F` by `PowerSeries.X` inside `M_t(F⟦T⟧)`. -/
noncomputable def matMulT {F : Type*} [CommRing F] {t : Nat} (M : Matrix (Fin t) (Fin t) F) :
    Matrix (Fin t) (Fin t) (PowerSeries F) :=
  Matrix.of fun a b => PowerSeries.X * PowerSeries.C (M a b)

/-- Explicit formal Neumann series `(I_t - T • N)⁻¹ = ∑_{k ≥ 0} T^k N^k` in `M_t(F⟦T⟧)`. -/
noncomputable def neumannPS {F : Type*} [CommRing F] {t : Nat} (N : Matrix (Fin t) (Fin t) F) :
    Matrix (Fin t) (Fin t) (PowerSeries F) :=
  Matrix.of fun a b => PowerSeries.mk fun k => (N ^ k) a b

private lemma one_sub_matMulT_mul_neumannPS {F : Type*} [CommRing F] {t : Nat}
    (N : Matrix (Fin t) (Fin t) F) :
    (1 - matMulT N) * neumannPS N = 1 := by
  rw [sub_mul, one_mul]
  ext a b k
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, map_sub, map_sum]
  cases k with
  | zero =>
    have h0 : ∑ c : Fin t, PowerSeries.coeff 0 (matMulT N a c * neumannPS N c b) = 0 :=
      Finset.sum_eq_zero fun c _ => by simp [matMulT, mul_assoc]
    rw [h0, sub_zero]
    simp only [neumannPS, Matrix.of_apply, PowerSeries.coeff_mk, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k =>
    have hterm : ∀ c : Fin t,
        PowerSeries.coeff (k + 1) (matMulT N a c * neumannPS N c b) = N a c * (N ^ k) c b := fun c => by
      simp only [matMulT, neumannPS, Matrix.of_apply, mul_assoc, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    simp_rw [hterm]
    rw [← Matrix.mul_apply, ← pow_succ' N k]
    simp only [neumannPS, Matrix.of_apply, PowerSeries.coeff_mk, sub_self]
    split_ifs <;> simp

private lemma neumannPS_mul_one_sub_matMulT {F : Type*} [CommRing F] {t : Nat}
    (N : Matrix (Fin t) (Fin t) F) :
    neumannPS N * (1 - matMulT N) = 1 := by
  rw [mul_sub, mul_one]
  ext a b k
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, map_sub, map_sum]
  cases k with
  | zero =>
    have h0 : ∑ c : Fin t, PowerSeries.coeff 0 (neumannPS N a c * matMulT N c b) = 0 :=
      Finset.sum_eq_zero fun c _ => by
        simp only [matMulT, Matrix.of_apply]
        rw [← mul_assoc, PowerSeries.coeff_mul_C, PowerSeries.coeff_zero_mul_X, zero_mul]
    rw [h0, sub_zero]
    simp only [neumannPS, Matrix.of_apply, PowerSeries.coeff_mk, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k =>
    have hterm : ∀ c : Fin t,
        PowerSeries.coeff (k + 1) (neumannPS N a c * matMulT N c b) = (N ^ k) a c * N c b := fun c => by
      simp only [matMulT, neumannPS, Matrix.of_apply]
      rw [mul_left_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
    simp_rw [hterm]
    rw [← Matrix.mul_apply, ← pow_succ N k]
    simp only [neumannPS, Matrix.of_apply, PowerSeries.coeff_mk, sub_self]
    split_ifs <;> simp

private lemma sum_algebraMap_mul_apply {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]
    {n t : Nat} (f : Fin n → F) (B : Fin n → Matrix (Fin t) (Fin t) R) (a b : Fin t) :
    ∑ i : Fin n, (algebraMap F (Matrix (Fin t) (Fin t) R) (f i) * B i) a b =
      ∑ i : Fin n, algebraMap F R (f i) * B i a b := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, matrix_algebraMap_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma evalNormHomAlg_matMulT {F : Type*} [Field F] {n t : Nat}
    (L : AffineLF F n) (α : Fin n → F) (M' : Fin n → Matrix (Fin t) (Fin t) F) :
    L.evalNormHomAlg α (fun i => matMulT (M' i)) = matMulT (L.evalNormHomAlg α M') := by
  apply Matrix.ext
  intro a b
  dsimp only [AffineLF.evalNormHomAlg, matMulT]
  simp only [Matrix.of_apply, Matrix.sum_apply]
  rw [sum_algebraMap_mul_apply, sum_algebraMap_mul_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply, PowerSeries.algebraMap_apply, algebraMap_self_apply]
  rw [map_mul, mul_left_comm]

private noncomputable def seriesSMat {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → Matrix (Fin t) (Fin t) F) :
    Matrix (ShiftState A) (ShiftState A) (Matrix (Fin t) (Fin t) (PowerSeries F)) :=
  Matrix.of fun p q => Matrix.of fun a b => PowerSeries.mk fun k => ((shiftKMat A α M' ^ k) p q) a b

private lemma seriesSMat_mul_one_sub {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → Matrix (Fin t) (Fin t) F) :
    seriesSMat A α M' * (1 - ∑ i : Fin n, Matrix.of fun p q =>
      algebraMap F (Matrix (Fin t) (Fin t) (PowerSeries F))
        ((epsElim A α * varMat A α i) p q) * matMulT (M' i)) = 1 := by
  let Kps : Matrix (ShiftState A) (ShiftState A) (Matrix (Fin t) (Fin t) (PowerSeries F)) :=
    ∑ i : Fin n, Matrix.of fun p q =>
      algebraMap F (Matrix (Fin t) (Fin t) (PowerSeries F)) ((epsElim A α * varMat A α i) p q) *
        matMulT (M' i)
  have hK_entry : ∀ p q a b, (Kps p q) a b = PowerSeries.X * PowerSeries.C ((shiftKMat A α M' p q) a b) := by
    intro p q a b
    have hK1 : (Kps p q) a b = ∑ i : Fin n, (algebraMap F (Matrix (Fin t) (Fin t) (PowerSeries F))
        ((epsElim A α * varMat A α i) p q) * matMulT (M' i)) a b := by
      dsimp only [Kps]; simp only [Matrix.sum_apply, Matrix.of_apply]
    have hS1 : (shiftKMat A α M' p q) a b = ∑ i : Fin n,
        (algebraMap F (Matrix (Fin t) (Fin t) F) ((epsElim A α * varMat A α i) p q) * M' i) a b := by
      dsimp only [shiftKMat]; simp only [Matrix.sum_apply, Matrix.of_apply]
    rw [hK1, hS1, sum_algebraMap_mul_apply, sum_algebraMap_mul_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [matMulT, Matrix.of_apply, PowerSeries.algebraMap_apply, algebraMap_self_apply]
    rw [map_mul, mul_left_comm]
  rw [mul_sub, mul_one]; apply Matrix.ext; intro p q; apply Matrix.ext; intro a b; apply PowerSeries.ext; intro k
  have hMK : PowerSeries.coeff k ((seriesSMat A α M' * Kps) p q a b) = ∑ r : ShiftState A, ∑ c : Fin t,
      PowerSeries.coeff k (PowerSeries.mk (fun j => ((shiftKMat A α M' ^ j) p r) a c) * Kps r q c b) := by
    rw [Matrix.mul_apply, Matrix.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_apply, map_sum]; rfl
  rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, hMK]
  cases k with
  | zero =>
    have h0 : ∀ r c, PowerSeries.coeff 0
        (PowerSeries.mk (fun j => ((shiftKMat A α M' ^ j) p r) a c) * Kps r q c b) = 0 := fun r c => by
      rw [hK_entry r q c b, ← mul_assoc, PowerSeries.coeff_mul_C, PowerSeries.coeff_zero_mul_X, zero_mul]
    rw [Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => h0 r c, sub_zero]
    simp only [seriesSMat, Matrix.of_apply, PowerSeries.coeff_mk, pow_zero, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, Matrix.one_apply]; split_ifs <;> simp [PowerSeries.coeff_one]
    · simp [hpq]
  | succ k =>
    have hterm : ∀ r c, PowerSeries.coeff (k + 1)
        (PowerSeries.mk (fun j => ((shiftKMat A α M' ^ j) p r) a c) * Kps r q c b) =
        (shiftKMat A α M' ^ k) p r a c * shiftKMat A α M' r q c b := fun r c => by
      rw [hK_entry r q c b, mul_left_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C,
        PowerSeries.coeff_mk]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => hterm r c]
    have hpow : (∑ r : ShiftState A, ∑ c : Fin t, (shiftKMat A α M' ^ k) p r a c * shiftKMat A α M' r q c b) =
        ((shiftKMat A α M' ^ (k + 1)) p q) a b := by
      rw [pow_succ, Matrix.mul_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun r _ => Matrix.mul_apply.symm
    rw [hpow]; simp only [seriesSMat, Matrix.of_apply, PowerSeries.coeff_mk, sub_self]
    by_cases hpq : p = q
    · subst hpq; simp [Matrix.one_apply]; split_ifs <;> simp [PowerSeries.coeff_one]
    · simp [hpq]

private lemma algebraMap_mul_matrix_apply {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]
    {t : Nat} (c : F) (B : Matrix (Fin t) (Fin t) R) (a b : Fin t) :
    (algebraMap F (Matrix (Fin t) (Fin t) R) c * B) a b = algebraMap F R c * B a b := by
  simp only [Matrix.mul_apply, matrix_algebraMap_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact power-series coefficient identity linking `(A.shift α).evalInAlg (T • M')` in
`M_t(F⟦T⟧)` to the length-`m` homogeneous slice of `shiftedWFA A α` (`Claim 13`). -/
theorem coeff_evalInAlg_matMulT_eq_wfa {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0)
    (M' : Fin n → Matrix (Fin t) (Fin t) F) (m : Nat) (a b : Fin t) :
    PowerSeries.coeff m (((A.shift α).evalInAlg (fun i => matMulT (M' i))) a b) =
      ∑ w : Fin m → Fin n,
        wfaSeries (shiftedWFA A α) (List.ofFn w) * (evalWord M' (List.ofFn w)) a b := by
  let U : (ℓ : Fin d) → Fin (A.edges ℓ).length → Matrix (Fin t) (Fin t) (PowerSeries F) :=
    fun ℓ idx => match (A.edgeAt ℓ idx).label with
      | .lin _ => 0 | .inv L => neumannPS (L.evalNormHomAlg α M')
  have hUL : ∀ ℓ idx L, (A.edgeAt ℓ idx).label = .inv L →
      (1 - L.evalNormHomAlg α (fun i => matMulT (M' i))) * U ℓ idx = 1 := fun ℓ idx L hL => by
    dsimp only [U]; rw [hL, evalNormHomAlg_matMulT]; exact one_sub_matMulT_mul_neumannPS _
  have hUR : ∀ ℓ idx L, (A.edgeAt ℓ idx).label = .inv L →
      U ℓ idx * (1 - L.evalNormHomAlg α (fun i => matMulT (M' i))) = 1 := fun ℓ idx L hL => by
    dsimp only [U]; rw [hL, evalNormHomAlg_matMulT]; exact neumannPS_mul_one_sub_matMulT _
  rw [evalInAlg_shift_eq_S_mat A α (fun i => matMulT (M' i)) hα U hUL hUR
    (seriesSMat A α M') (seriesSMat_mul_one_sub A α M'), Matrix.mulVec_mulVec]
  have hseries := congrArg (fun M => M a b) (shiftKMat_pow_series A α M' m)
  simp only [Matrix.sum_apply, matrix_algebraMap_apply, algebraMap_self_apply, Matrix.mul_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hseries
  rw [← hseries, Matrix.mulVec_mulVec]; simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hrow : (∑ q : ShiftState A, (seriesSMat A α M' * (epsElim A α).map
      (algebraMap F (Matrix (Fin t) (Fin t) (PowerSeries F)))) p q *
      algebraMap F (Matrix (Fin t) (Fin t) (PowerSeries F)) (finalQ A q)) =
      ∑ q : ShiftState A, ∑ r : ShiftState A, seriesSMat A α M' p r *
        algebraMap F (Matrix (Fin t) (Fin t) (PowerSeries F)) (epsElim A α r q * finalQ A q) := by
    refine Finset.sum_congr rfl fun q _ => ?_; rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [Matrix.map_apply, mul_assoc, map_mul]
  have hrow0 : (∑ q : ShiftState A, ((shiftKMat A α M' ^ m) *
      (epsElim A α).map (algebraMap F (Matrix (Fin t) (Fin t) F))) p q *
      algebraMap F (Matrix (Fin t) (Fin t) F) (finalQ A q)) =
      ∑ q : ShiftState A, ∑ r : ShiftState A, (shiftKMat A α M' ^ m) p r *
        algebraMap F (Matrix (Fin t) (Fin t) F) (epsElim A α r q * finalQ A q) := by
    refine Finset.sum_congr rfl fun q _ => ?_; rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [Matrix.map_apply, mul_assoc, map_mul]
  rw [algebraMap_mul_matrix_apply, algebraMap_mul_matrix_apply,
    PowerSeries.algebraMap_apply, algebraMap_self_apply, PowerSeries.coeff_C_mul]
  congr 1; rw [hrow, hrow0, Matrix.sum_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_; rw [Matrix.sum_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_; dsimp only [seriesSMat, Matrix.of_apply]
  have hR1 : ∀ (M : Matrix (Fin t) (Fin t) (PowerSeries F)) (c : F),
      (M * algebraMap F (Matrix (Fin t) (Fin t) (PowerSeries F)) c) a b = M a b * PowerSeries.C c :=
    fun M c => by simp [Matrix.mul_apply, matrix_algebraMap_apply]
  have hR0 : ∀ (M : Matrix (Fin t) (Fin t) F) (c : F),
      (M * algebraMap F (Matrix (Fin t) (Fin t) F) c) a b = M a b * c :=
    fun M c => by simp [Matrix.mul_apply, matrix_algebraMap_apply]
  rw [hR1, hR0, Matrix.of_apply, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]

private noncomputable def matDetPoly {F : Type*} [Field F] {t : Nat}
    (N : Matrix (Fin t) (Fin t) F) : Polynomial F :=
  (1 - Matrix.of fun a b => Polynomial.X * Polynomial.C (N a b)).det

private noncomputable def invEdgePolyDenom {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → Matrix (Fin t) (Fin t) F)
    (ℓ : Fin d) (idx : Fin (A.edges ℓ).length) : Polynomial F :=
  match (A.edgeAt ℓ idx).label with
  | .lin _ => 1
  | .inv L => matDetPoly (L.evalNormHomAlg α M')

private noncomputable def allEdgesDenom {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → Matrix (Fin t) (Fin t) F) :
    Polynomial F :=
  ∏ e : ShiftEdge A, invEdgePolyDenom A α M' e.1 e.2

private noncomputable def clearedLayerMat {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → Matrix (Fin t) (Fin t) F)
    (ℓ : Fin d) :
    Matrix (Fin (A.width ℓ.castSucc)) (Fin (A.width ℓ.succ))
      (Matrix (Fin t) (Fin t) (Polynomial F)) :=
  let D := allEdgesDenom A α M'
  let Rpoly := Matrix (Fin t) (Fin t) (Polynomial F)
  Matrix.of fun u v =>
    ∑ idx : Fin (A.edges ℓ).length,
      let e := A.edgeAt ℓ idx
      if e.src = u ∧ e.dst = v then
        match e.label with
        | .lin L =>
          (algebraMap (Polynomial F) Rpoly D) *
            (L.shift α).evalAlg (fun i => Matrix.of fun a b => Polynomial.X * Polynomial.C (M' i a b))
        | .inv L =>
          let Drest := ∏ e' ∈ Finset.univ.erase (⟨ℓ, idx⟩ : ShiftEdge A),
            invEdgePolyDenom A α M' e'.1 e'.2
          (algebraMap (Polynomial F) Rpoly Drest) *
            (algebraMap F Rpoly ((L.eval α)⁻¹) *
              Matrix.adjugate (1 - Matrix.of fun a b => Polynomial.X * Polynomial.C
                ((L.evalNormHomAlg α M') a b)))
      else 0

private noncomputable def clearedEvalGo {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → Matrix (Fin t) (Fin t) F) :
    (m : Nat) → (hm : 0 + m ≤ d) →
      Matrix (Fin (A.width ⟨0, by omega⟩)) (Fin (A.width ⟨0 + m, by omega⟩))
        (Matrix (Fin t) (Fin t) (Polynomial F))
  | 0, _ => 1
  | m + 1, hm =>
    clearedEvalGo A α M' m (Nat.le_of_succ_le hm) *
      (Matrix.reindex (finCongr (congrArg A.width (Fin.ext rfl)))
        (finCongr (congrArg A.width (Fin.ext (Nat.add_assoc 0 m 1).symm)))
        (clearedLayerMat A α M' ⟨0 + m, hm⟩) :
          Matrix (Fin (A.width ⟨0 + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩))
            (Fin (A.width ⟨0 + (m + 1), Nat.lt_succ_of_le hm⟩)) _)

private noncomputable def clearedPref {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → Matrix (Fin t) (Fin t) F) :
    Matrix (Fin (A.width 0)) (Fin (A.width (Fin.last d)))
      (Matrix (Fin t) (Fin t) (Polynomial F)) :=
  let e0 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = 0 := Fin.ext rfl
  let ed : (⟨0 + d, Nat.lt_succ_of_le (Nat.zero_add d).le⟩ : Fin (d + 1)) = Fin.last d :=
    Fin.ext (Nat.zero_add d)
  Matrix.reindex (finCongr (congrArg A.width e0)) (finCongr (congrArg A.width ed))
    (clearedEvalGo A α M' d (by omega))

private noncomputable def clearedEval {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → Matrix (Fin t) (Fin t) F) :
    Matrix (Fin t) (Fin t) (Polynomial F) :=
  let Rpoly := Matrix (Fin t) (Fin t) (Polynomial F)
  (Matrix.vecMul (fun u => algebraMap F Rpoly (A.startVec u)) (clearedPref A α M')) ⬝ᵥ
    (fun v => algebraMap F Rpoly (A.acceptVec v))

private lemma eval_allEdgesDenom_one_ne_zero {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F)
    (M : Fin n → Matrix (Fin t) (Fin t) F)
    (hdef : A.DefinedInAlg M) (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0) :
    (allEdgesDenom A α (fun i => algebraMap F (Matrix (Fin t) (Fin t) F) (α i) - M i)).eval 1 ≠ 0 := by
  let M' : Fin n → Matrix (Fin t) (Fin t) F := fun i => algebraMap F _ (α i) - M i
  unfold allEdgesDenom
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro e _
  dsimp only [invEdgePolyDenom]
  cases hlbl : (A.edgeAt e.1 e.2).label with
  | lin _ => simp
  | inv L =>
    have hLmem : L ∈ A.invForms := by
      unfold InvLinearABP.invForms
      exact List.mem_flatMap.mpr ⟨e.1, List.mem_finRange e.1, List.mem_filterMap.mpr
        ⟨A.edgeAt e.1 e.2, List.getElem_mem e.2.isLt, by rw [hlbl]⟩⟩
    have ha : L.eval α ≠ 0 := hα L hLmem
    have hfac : (L.shift α).evalAlg M' = L.evalAlg M :=
      (L.shift_evalAlg α M').trans (by congr 1; funext i; dsimp only [M']; abel)
    have hunit1 : IsUnit (1 - L.evalNormHomAlg α M') := by
      have hu : IsUnit (algebraMap F (Matrix (Fin t) (Fin t) F) (L.eval α) *
          (1 - L.evalNormHomAlg α M')) := by
        rw [← L.shift_evalAlg_eq_factor α ha M', hfac]; exact hdef L hLmem
      exact isUnit_of_mul_isUnit_right hu
    have hmap1 : (matDetPoly (L.evalNormHomAlg α M')).eval 1 =
        (1 - L.evalNormHomAlg α M').det := by
      unfold matDetPoly
      rw [← Polynomial.coe_evalRingHom (R := F) 1, RingHom.map_det]
      congr 1; ext a b; simp [Matrix.one_apply]; split_ifs <;> simp
    rw [hmap1]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit1 |>.ne_zero

private lemma map_clearedEval_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {n d t : Nat} (A : InvLinearABP F n d) (α : Fin n → F)
    (M' : Fin n → Matrix (Fin t) (Fin t) F) (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0)
    (φ : Polynomial F →+* R) (hφC : ∀ c : F, φ (Polynomial.C c) = algebraMap F R c)
    (hinv : ∀ L ∈ A.invForms, IsUnit (1 - L.evalNormHomAlg α
      (fun i => Matrix.of fun a b => φ Polynomial.X * algebraMap F R (M' i a b)))) :
    let Dφ : R := φ (allEdgesDenom A α M')
    (clearedEval A α M').map φ =
      (Dφ ^ d) • ((A.shift α).evalInAlg
        (fun i => Matrix.of fun a b => φ Polynomial.X * algebraMap F R (M' i a b))) := by
  intro Dφ
  let M_R : Fin n → Matrix (Fin t) (Fin t) R :=
    fun i => Matrix.of fun a b => φ Polynomial.X * algebraMap F R (M' i a b)
  let ψ : Matrix (Fin t) (Fin t) (Polynomial F) →ₐ[F] Matrix (Fin t) (Fin t) R :=
    { toRingHom := RingHom.mapMatrix φ
      commutes' := fun c => by
        ext a b
        change φ (algebraMap F (Matrix (Fin t) (Fin t) (Polynomial F)) c a b) =
          algebraMap F (Matrix (Fin t) (Fin t) R) c a b
        rw [matrix_algebraMap_apply, matrix_algebraMap_apply]
        split_ifs <;> simp [hφC] }
  have hlay : ∀ (ℓ : Fin d) (u : Fin (A.width ℓ.castSucc)) (v : Fin (A.width ℓ.succ)),
      ψ (clearedLayerMat A α M' ℓ u v) = Dφ • ((A.shift α).layerMatInAlg M_R ℓ u v) := by
    intro ℓ u v
    dsimp only [clearedLayerMat]
    simp only [Matrix.of_apply, map_sum]
    change ∑ idx : Fin (A.edges ℓ).length, ψ _ =
      Dφ • (((A.shift α).edges ℓ).map fun e =>
        if e.src = u ∧ e.dst = v then e.label.evalInAlg M_R else 0).sum
    dsimp only [InvLinearABP.shift]
    rw [List.map_map, list_map_sum_eq_fin_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    by_cases he : (A.edgeAt ℓ idx).src = u ∧ (A.edgeAt ℓ idx).dst = v
    · simp only [he, and_self, ↓reduceIte, Function.comp_apply]
      change ψ _ = Dφ • (if (A.edgeAt ℓ idx).src = u ∧ (A.edgeAt ℓ idx).dst = v then
        (match (A.edgeAt ℓ idx).label with
          | .lin L => EdgeLabel.lin (L.shift α)
          | .inv L => EdgeLabel.inv (L.shift α)).evalInAlg M_R else 0)
      simp only [he, and_self, ↓reduceIte]
      cases hlbl : (A.edgeAt ℓ idx).label with
      | lin L =>
        simp only [EdgeLabel.evalInAlg, map_mul]
        have hx1 : (fun i => ψ (Matrix.of fun a b => Polynomial.X * Polynomial.C (M' i a b))) = M_R := by
          funext i
          apply Matrix.ext; intro a b
          change φ (Polynomial.X * Polynomial.C (M' i a b)) = M_R i a b
          simp only [M_R, Matrix.of_apply, map_mul, hφC]
        rw [(L.shift α).map_evalAlg ψ, hx1]
        have hD : ψ (algebraMap (Polynomial F) _ (allEdgesDenom A α M')) =
            Dφ • (1 : Matrix (Fin t) (Fin t) R) := by
          ext a b
          change φ (algebraMap (Polynomial F) (Matrix (Fin t) (Fin t) (Polynomial F))
            (allEdgesDenom A α M') a b) = (Dφ • (1 : Matrix (Fin t) (Fin t) R)) a b
          rw [matrix_algebraMap_apply, Matrix.smul_apply, Matrix.one_apply]
          split_ifs <;> simp [Dφ]
        rw [hD, smul_mul_assoc, one_mul]
      | inv L =>
        simp only [EdgeLabel.evalInAlg, map_mul, AlgHom.commutes]
        have hLmem : L ∈ A.invForms := List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ,
          List.mem_filterMap.mpr ⟨A.edgeAt ℓ idx, List.getElem_mem idx.isLt, by rw [hlbl]⟩⟩
        have ha : L.eval α ≠ 0 := hα L hLmem
        have hN_eq : L.evalNormHomAlg α M_R =
            Matrix.of fun a b => φ Polynomial.X * algebraMap F R ((L.evalNormHomAlg α M') a b) := by
          apply Matrix.ext; intro a b; dsimp only [AffineLF.evalNormHomAlg]
          simp only [Matrix.of_apply, Matrix.sum_apply]
          rw [sum_algebraMap_mul_apply, sum_algebraMap_mul_apply, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [M_R, Matrix.of_apply, algebraMap_self_apply, map_mul]
          rw [← mul_assoc, Algebra.commutes, mul_assoc]
        have hMat_eq : (1 - L.evalNormHomAlg α M_R) = φ.mapMatrix
            (1 - Matrix.of fun a b => Polynomial.X * Polynomial.C ((L.evalNormHomAlg α M') a b)) := by
          rw [hN_eq]; apply Matrix.ext; intro c d
          simp only [Matrix.sub_apply, Matrix.one_apply, RingHom.mapMatrix_apply,
            Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, hφC]
          split_ifs <;> simp only [map_one, map_zero]
        have hunit1 : IsUnit (1 - L.evalNormHomAlg α M_R) := hinv L hLmem
        have hunitS : IsUnit ((L.shift α).evalAlg M_R) := by
          rw [L.shift_evalAlg_eq_factor α ha M_R]
          exact ((RingHom.isUnit_map (algebraMap F (Matrix (Fin t) (Fin t) R))
            (Ne.isUnit ha))).mul hunit1
        have hadj : ψ (Matrix.adjugate (1 - Matrix.of fun a b => Polynomial.X *
            Polynomial.C ((L.evalNormHomAlg α M') a b))) = Matrix.adjugate (1 - L.evalNormHomAlg α M_R) := by
          rw [hMat_eq, ← RingHom.map_adjugate φ]; ext a b; rfl
        have hadj_eq : Matrix.adjugate (1 - L.evalNormHomAlg α M_R) =
            (1 - L.evalNormHomAlg α M_R).det • Ring.inverse (1 - L.evalNormHomAlg α M_R) := by
          calc Matrix.adjugate (1 - L.evalNormHomAlg α M_R)
            _ = (Ring.inverse _ * (1 - L.evalNormHomAlg α M_R)) * Matrix.adjugate _ := by
              rw [Ring.inverse_mul_cancel _ hunit1, one_mul]
            _ = Ring.inverse _ * ((1 - L.evalNormHomAlg α M_R) * Matrix.adjugate _) := mul_assoc _ _ _
            _ = _ := by rw [Matrix.mul_adjugate]; simp
        have hring_eq : Ring.inverse ((L.shift α).evalAlg M_R) =
            algebraMap F (Matrix (Fin t) (Fin t) R) ((L.eval α)⁻¹) *
              Ring.inverse (1 - L.evalNormHomAlg α M_R) := by
          have hR : (L.shift α).evalAlg M_R * (algebraMap F (Matrix (Fin t) (Fin t) R) ((L.eval α)⁻¹) *
              Ring.inverse (1 - L.evalNormHomAlg α M_R)) = 1 := by
            rw [L.shift_evalAlg_eq_factor α ha M_R, mul_assoc, ← mul_assoc (1 - L.evalNormHomAlg α M_R),
              ← Algebra.commutes ((L.eval α)⁻¹) (1 - L.evalNormHomAlg α M_R), mul_assoc,
              Ring.mul_inverse_cancel _ hunit1, mul_one, ← map_mul, mul_inv_cancel₀ ha, map_one]
          calc Ring.inverse ((L.shift α).evalAlg M_R) = Ring.inverse _ * (_ * _) := by rw [hR, mul_one]
            _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hunitS, one_mul]
        have hdet_eq : (1 - L.evalNormHomAlg α M_R).det = φ (invEdgePolyDenom A α M' ℓ idx) := by
          dsimp only [invEdgePolyDenom, matDetPoly]; rw [hlbl, hMat_eq, ← RingHom.map_det φ]
        have hsplitD : Dφ = φ (invEdgePolyDenom A α M' ℓ idx) * φ (∏ e' ∈ Finset.univ.erase
            (⟨ℓ, idx⟩ : ShiftEdge A), invEdgePolyDenom A α M' e'.1 e'.2) := by
          dsimp only [Dφ, allEdgesDenom]
          rw [← Finset.mul_prod_erase Finset.univ (fun e' : ShiftEdge A =>
            invEdgePolyDenom A α M' e'.1 e'.2) (Finset.mem_univ (⟨ℓ, idx⟩ : ShiftEdge A)), map_mul]
        have hDrest : ψ (algebraMap (Polynomial F) _ (∏ e' ∈ Finset.univ.erase
            (⟨ℓ, idx⟩ : ShiftEdge A), invEdgePolyDenom A α M' e'.1 e'.2)) =
            φ (∏ e' ∈ Finset.univ.erase (⟨ℓ, idx⟩ : ShiftEdge A),
              invEdgePolyDenom A α M' e'.1 e'.2) • (1 : Matrix (Fin t) (Fin t) R) := by
          ext a b
          change φ (algebraMap (Polynomial F) (Matrix (Fin t) (Fin t) (Polynomial F)) _ a b) =
            (φ (∏ e' ∈ Finset.univ.erase (⟨ℓ, idx⟩ : ShiftEdge A),
              invEdgePolyDenom A α M' e'.1 e'.2) • (1 : Matrix (Fin t) (Fin t) R)) a b
          rw [matrix_algebraMap_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
        rw [hadj, hadj_eq, hring_eq, hdet_eq, hDrest, smul_mul_assoc, one_mul,
          mul_smul_comm, smul_smul, mul_comm, ← hsplitD]
    · simp only [he, ↓reduceIte, map_zero, Function.comp_apply]
      change 0 = Dφ • (if (A.edgeAt ℓ idx).src = u ∧ (A.edgeAt ℓ idx).dst = v then _ else 0)
      simp [he]
  have hgo : ∀ (m : Nat) (hm : 0 + m ≤ d)
      (u : Fin (A.width ⟨0, by omega⟩)) (v : Fin (A.width ⟨0 + m, by omega⟩)),
      ψ (clearedEvalGo A α M' m hm u v) =
        Dφ ^ m • ((A.shift α).segMatInAlg M_R 0 m hm ⟨u.val, by exact u.isLt⟩
          ⟨v.val, by exact v.isLt⟩) := by
    intro m; induction m with
    | zero =>
      intro hm u v
      simp only [clearedEvalGo, InvLinearABP.segMatInAlg, Matrix.one_apply, pow_zero, one_smul]
      by_cases huv : u.val = v.val
      · simp only [Fin.ext huv, ite_true, map_one]
      · have hu : u ≠ v := fun h => huv (congrArg Fin.val h)
        have hu' : (⟨u.val, by exact u.isLt⟩ : Fin ((A.shift α).width ⟨0, by omega⟩)) ≠
            ⟨v.val, by exact v.isLt⟩ := fun h => huv (congrArg Fin.val h)
        simp only [hu, hu', ite_false, map_zero]
    | succ m ih =>
      intro hm u v
      change ψ ((clearedEvalGo A α M' m (Nat.le_of_succ_le hm) *
        (Matrix.reindex (finCongr (congrArg A.width (Fin.ext rfl)))
          (finCongr (congrArg A.width (Fin.ext (Nat.add_assoc 0 m 1).symm)))
          (clearedLayerMat A α M' ⟨0 + m, hm⟩) :
            Matrix (Fin (A.width ⟨0 + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩))
              (Fin (A.width ⟨0 + (m + 1), Nat.lt_succ_of_le hm⟩)) _)) u v) =
        Dφ ^ (m + 1) • (((A.shift α).segMatInAlg M_R 0 m (Nat.le_of_succ_le hm) *
          (A.shift α).layerMatAtInAlg M_R (0 + m) hm)
            ⟨u.val, by exact u.isLt⟩ ⟨v.val, by exact v.isLt⟩)
      rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_mul, ih (Nat.le_of_succ_le hm) u w]
      have hlay_w : ψ ((Matrix.reindex (finCongr (congrArg A.width (Fin.ext rfl)))
          (finCongr (congrArg A.width (Fin.ext (Nat.add_assoc 0 m 1).symm)))
          (clearedLayerMat A α M' ⟨0 + m, hm⟩) :
            Matrix (Fin (A.width ⟨0 + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩))
              (Fin (A.width ⟨0 + (m + 1), Nat.lt_succ_of_le hm⟩)) _) w v) =
          Dφ • ((A.shift α).layerMatAtInAlg M_R (0 + m) hm
            ⟨w.val, by exact w.isLt⟩ ⟨v.val, by exact v.isLt⟩) := by
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, InvLinearABP.layerMatAtInAlg]
        exact hlay ⟨0 + m, hm⟩ _ _
      rw [hlay_w, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (Dφ ^ m) Dφ, ← pow_succ']; rfl
  unfold clearedEval InvLinearABP.evalInAlg
  have hpref : ∀ (u : Fin (A.width 0)) (v : Fin (A.width (Fin.last d))),
      ψ (clearedPref A α M' u v) = Dφ ^ d • ((A.shift α).prefixMatInAlg M_R u v) := fun u v =>
    hgo d (by omega) ⟨u.val, u.isLt⟩
      ⟨v.val, Nat.lt_of_lt_of_eq v.isLt (congrArg A.width (Fin.ext (Nat.zero_add d).symm))⟩
  change ψ _ = _
  simp only [dotProduct, Matrix.vecMul, map_sum, map_mul, AlgHom.commutes, Finset.sum_mul]
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [hpref u v, mul_smul_comm, smul_mul_assoc]; rfl

private lemma map_clearedEval_evalOne {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (M : Fin n → Matrix (Fin t) (Fin t) F)
    (hdef : A.DefinedInAlg M) (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0) :
    let M' : Fin n → Matrix (Fin t) (Fin t) F := fun i => algebraMap F _ (α i) - M i
    (clearedEval A α M').map (Polynomial.eval 1) =
      ((allEdgesDenom A α M').eval 1 ^ d) • A.evalInAlg M := by
  intro M'
  have hMeq : (fun i => Matrix.of fun a b =>
      (Polynomial.evalRingHom 1) Polynomial.X * algebraMap F F (M' i a b)) = M' := by
    funext i; ext a b; simp
  have hinv : ∀ L ∈ A.invForms, IsUnit (1 - L.evalNormHomAlg α
      (fun i => Matrix.of fun a b => (Polynomial.evalRingHom 1) Polynomial.X * algebraMap F F (M' i a b))) := by
    intro L hLmem
    rw [hMeq]
    have hfac : (L.shift α).evalAlg M' = L.evalAlg M :=
      (L.shift_evalAlg α M').trans (by congr 1; funext i; dsimp only [M']; abel)
    have hu : IsUnit (algebraMap F (Matrix (Fin t) (Fin t) F) (L.eval α) *
        (1 - L.evalNormHomAlg α M')) := by
      rw [← L.shift_evalAlg_eq_factor α (hα L hLmem) M', hfac]; exact hdef L hLmem
    exact isUnit_of_mul_isUnit_right hu
  have h := map_clearedEval_alg A α M' hα (Polynomial.evalRingHom 1) (fun c => by simp) hinv
  rw [hMeq] at h
  have hsh : (A.shift α).evalInAlg M' = A.evalInAlg M :=
    (A.evalInAlg_shift α M').trans (by congr 1; funext i; dsimp only [M']; abel)
  rw [← hsh]
  exact h

private lemma map_clearedEval_toPS {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (M' : Fin n → Matrix (Fin t) (Fin t) F)
    (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0) :
    let D_ps : PowerSeries F := (allEdgesDenom A α M' : PowerSeries F)
    (clearedEval A α M').map (fun p : Polynomial F => (p : PowerSeries F)) =
      (D_ps ^ d) • ((A.shift α).evalInAlg (fun i => matMulT (M' i))) := by
  intro D_ps
  let coeR : Polynomial F →+* PowerSeries F := Polynomial.coeToPowerSeries.ringHom
  have hMeq : (fun i => Matrix.of fun a b =>
      coeR Polynomial.X * algebraMap F (PowerSeries F) (M' i a b)) =
      fun i => matMulT (M' i) := by
    funext i; ext a b; simp [coeR, matMulT]
  have hinv : ∀ L ∈ A.invForms, IsUnit (1 - L.evalNormHomAlg α (fun i =>
      Matrix.of fun a b => coeR Polynomial.X * algebraMap F (PowerSeries F) (M' i a b))) := by
    intro L _; rw [hMeq, evalNormHomAlg_matMulT]
    exact ⟨⟨_, _, one_sub_matMulT_mul_neumannPS _, neumannPS_mul_one_sub_matMulT _⟩, rfl⟩
  have hφC : ∀ c : F, coeR (Polynomial.C c) = algebraMap F (PowerSeries F) c := fun c => by
    simp [coeR]
  have h := map_clearedEval_alg A α M' hα coeR hφC hinv
  rw [hMeq] at h
  exact h

private lemma mulAddFinLt {p k n : Nat} (hp : p < k) (i : Fin n) : p * n + i.val < k * n :=
  calc p * n + i.val < p * n + n := Nat.add_lt_add_left i.isLt _
    _ = (p + 1) * n := (Nat.succ_mul p n).symm
    _ ≤ k * n := Nat.mul_le_mul_right n hp

/-- Strictly upper-triangular superdiagonal `(k + 1) × (k + 1)` matrix encoding `Fin k`
coordinate blocks of length `n` from flattened parameter vector `a : Fin (k * n) → R`. -/
def superDiagMat {R : Type*} [Zero R] {k n : Nat} (a : Fin (k * n) → R) (i : Fin n) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun p q =>
    if h : p.val + 1 = q.val then
      a ⟨p.val * n + i.val, mulAddFinLt (by have := q.isLt; omega) i⟩
    else 0

private lemma evalWord_superDiagMat_len {F : Type*} [CommRing F] {k n : Nat}
    (a : Fin (k * n) → F) : ∀ (u : List (Fin n)) (p q : Fin (k + 1)),
      evalWord (superDiagMat a) u p q ≠ 0 → p.val + u.length = q.val := by
  intro u; induction u with
  | nil =>
    intro p q hne; simp only [evalWord, Matrix.one_apply] at hne
    split_ifs at hne with h <;> [subst h; contradiction]; simp
  | cons c u' ih =>
    intro p q hne; simp only [evalWord, Matrix.mul_apply] at hne
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 := left_ne_zero_of_mul hr; have h2 := right_ne_zero_of_mul hr
    dsimp only [superDiagMat, Matrix.of_apply] at h1
    split_ifs at h1 with hstep <;> [ (have ih' := ih r q h2; simp; omega); exact absurd rfl h1 ]

private lemma evalWord_superDiagMat_entry {F : Type*} [CommRing F] {k n : Nat} (a : Fin (k * n) → F) :
    ∀ (u : List (Fin n)) (p : Fin (k + 1)) (hp : p.val + u.length = k),
      evalWord (superDiagMat a) u p ⟨k, Nat.lt_succ_self k⟩ =
        ∏ idx : Fin u.length, a ⟨(p.val + idx.val) * n + (u.get idx).val, mulAddFinLt (by omega) (u.get idx)⟩ := by
  intro u; induction u with
  | nil =>
    intro p hp; simp only [List.length_nil] at hp
    have hp_eq : p = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hp; subst hp_eq; simp [evalWord]
  | cons c u' ih =>
    intro p hp; simp only [List.length_cons] at hp; simp only [evalWord, Matrix.mul_apply]
    let r0 : Fin (k + 1) := ⟨p.val + 1, by omega⟩
    rw [Finset.sum_eq_single r0]
    · dsimp only [superDiagMat, Matrix.of_apply]
      have hstep : p.val + 1 = r0.val := rfl
      simp only [hstep, ↓reduceDIte]; rw [ih r0 (by dsimp only [r0]; omega)]
      symm; refine (Fin.prod_univ_succ _).trans (congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp))) ?_)
      exact Finset.prod_congr rfl fun idx _ => congrArg a (Fin.ext (congrArg₂ (· + ·)
        (congrArg (· * n) (by dsimp only [r0]; simp only [Fin.val_succ]; omega)) rfl))
    · intro r _ hne; dsimp only [superDiagMat, Matrix.of_apply]
      split_ifs with hstep; exact absurd (Fin.ext hstep.symm) hne; simp
    · intro h; exact absurd (Finset.mem_univ r0) h

private lemma superDiagMat_strictUpper {F : Type*} [Field F] {k n : Nat}
    (a : Fin (k * n) → F) (i : Fin n) : EABP.IsStrictUpper (superDiagMat a i) := by
  intro r s hrs; dsimp only [superDiagMat, Matrix.of_apply]; split_ifs with h; omega; rfl

private lemma shiftKMat_strictUpper_pow_zero {F : Type*} [Field F] {n d t : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (P : Fin n → Matrix (Fin t) (Fin t) F)
    (hP : ∀ i, EABP.IsStrictUpper (P i)) : shiftKMat A α P ^ t = 0 := by
  have hrank : ∀ (m : Nat) (p q : ShiftState A) (a b : Fin t),
      ((shiftKMat A α P ^ m) p q) a b ≠ 0 → a.val + m ≤ b.val := by
    intro m; induction m with
  | zero => intro p q a b hne; simp only [pow_zero, Matrix.one_apply] at hne
            split_ifs at hne with hpq <;> [subst hpq; exact absurd rfl hne]
            simp only [Matrix.one_apply] at hne; split_ifs at hne with hab <;> [subst hab; exact absurd rfl hne]; omega
  | succ m ih =>
    intro p q a b hne; rw [pow_succ, Matrix.mul_apply, Matrix.sum_apply] at hne
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne; rw [Matrix.mul_apply] at hr
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    have h1 : a.val + m ≤ c.val := ih p r a c (left_ne_zero_of_mul hc)
    have hK := right_ne_zero_of_mul hc
    dsimp only [shiftKMat] at hK; simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.mul_apply] at hK
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
    obtain ⟨c', _, hc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have hcc' : c = c' := by
      have hl := left_ne_zero_of_mul hc'
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply] at hl
      by_cases he : c = c'; exact he; simp [he] at hl
    have hup : c.val < b.val := by by_contra hge; exact right_ne_zero_of_mul hc' (hcc' ▸ hP i c' b (by omega))
    omega
  ext p q a b; by_contra hne; have := hrank t p q a b hne; have := b.isLt; omega

private lemma evalInAlg_strictUpper_sum {F : Type*} [Field F] {n d t : Nat}
    (ht : 0 < t) (A : InvLinearABP F n d) (α : Fin n → F) (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0)
    (P : Fin n → Matrix (Fin t) (Fin t) F) (hP : ∀ i, EABP.IsStrictUpper (P i)) :
    let R₀ := Matrix (Fin t) (Fin t) F
    let M : Fin n → R₀ := fun i => algebraMap F R₀ (α i) - P i
    A.DefinedInAlg M ∧ A.evalInAlg M = ∑ m ∈ Finset.range t, ∑ u : Fin m → Fin n,
        algebraMap F R₀ (wfaSeries (shiftedWFA A α) (List.ofFn u)) * evalWord P (List.ofFn u) := by
  intro R₀ M; have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hN_upper : ∀ L : AffineLF F n, EABP.IsStrictUpper (L.evalNormHomAlg α P) := fun L a b hab => by
    simp only [AffineLF.evalNormHomAlg, Matrix.sum_apply, Matrix.mul_apply, matrix_algebraMap_apply,
      algebraMap_self_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ => by rw [hP i a b hab, mul_zero]
  have hdef : A.DefinedInAlg M := fun L hL => by
    rw [← L.shift_evalAlg α P, L.shift_evalAlg_eq_factor α (hα L hL) P]
    exact (isUnit_map_iff (algebraMap F R₀) _ |>.mpr (Ne.isUnit (hα L hL))).mul
      ⟨⟨_, _, EABP.one_sub_mul_invSeries (hN_upper L), EABP.invSeries_mul_one_sub (hN_upper L)⟩, rfl⟩
  let U : (ℓ : Fin d) → Fin (A.edges ℓ).length → R₀ := fun ℓ idx =>
    match (A.edgeAt ℓ idx).label with | .lin _ => 0 | .inv L => EABP.invSeries (L.evalNormHomAlg α P)
  let S_mat : Matrix (ShiftState A) (ShiftState A) R₀ := ∑ m ∈ Finset.range t, shiftKMat A α P ^ m
  have hS : S_mat * (1 - shiftKMat A α P) = 1 := by
    dsimp only [S_mat]; rw [mul_sub, mul_one, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun k _ => (pow_succ (shiftKMat A α P) k).symm]
    have htele : ∀ N : Nat, (∑ k ∈ Finset.range N, shiftKMat A α P ^ k) -
        ∑ k ∈ Finset.range N, shiftKMat A α P ^ (k + 1) = 1 - shiftKMat A α P ^ N := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        calc _ = (∑ k ∈ Finset.range N, shiftKMat A α P ^ k - ∑ k ∈ Finset.range N, shiftKMat A α P ^ (k + 1)) +
              (shiftKMat A α P ^ N - shiftKMat A α P ^ (N + 1)) := by abel
          _ = (1 - shiftKMat A α P ^ N) + (shiftKMat A α P ^ N - shiftKMat A α P ^ (N + 1)) := by rw [ih]
          _ = 1 - shiftKMat A α P ^ (N + 1) := by abel
    rw [htele t, shiftKMat_strictUpper_pow_zero A α P hP, sub_zero]
  refine ⟨hdef, ?_⟩
  rw [show M = fun i => algebraMap F R₀ (α i) - P i from rfl, ← A.evalInAlg_shift α P,
    evalInAlg_shift_eq_S_mat A α P hα U
      (fun ℓ idx L hL => by dsimp only [U]; rw [hL]; exact EABP.one_sub_mul_invSeries (hN_upper L))
      (fun ℓ idx L hL => by dsimp only [U]; rw [hL]; exact EABP.invSeries_mul_one_sub (hN_upper L))
      S_mat hS]
  dsimp only [S_mat]; rw [Matrix.sum_mulVec]
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => shiftKMat_pow_series A α P m

private lemma evalInAlg_superDiag_entry {F : Type*} [Field F] {n d k : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0)
    (a : Fin (k * n) → F) :
    let P := superDiagMat a
    let M : Fin n → Matrix (Fin (k + 1)) (Fin (k + 1)) F := fun i => algebraMap F _ (α i) - P i
    A.DefinedInAlg M ∧
      (A.evalInAlg M) ⟨0, Nat.zero_lt_succ k⟩ ⟨k, Nat.lt_succ_self k⟩ =
        ∑ w : Fin k → Fin n,
          wfaSeries (shiftedWFA A α) (List.ofFn w) *
            ∏ j : Fin k, a ⟨j.val * n + (w j).val, mulAddFinLt j.isLt (w j)⟩ := by
  intro P M
  obtain ⟨hdef, heval_sum⟩ := evalInAlg_strictUpper_sum (Nat.zero_lt_succ k) A α hα P
    (superDiagMat_strictUpper a)
  refine ⟨hdef, ?_⟩; rw [heval_sum]; simp only [Matrix.sum_apply]; rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [matrix_algebraMap_mul_apply, evalWord_superDiagMat_entry a (List.ofFn w)
      ⟨0, Nat.zero_lt_succ k⟩ (by simp)]
    congr 1; refine Fintype.prod_equiv (finCongr List.length_ofFn) _ _ fun idx =>
      congrArg a (Fin.ext (by simp; rfl))
  · intro m _ hne; refine Finset.sum_eq_zero fun w _ => ?_
    have he0 : evalWord P (List.ofFn w) ⟨0, Nat.zero_lt_succ k⟩ ⟨k, Nat.lt_succ_self k⟩ = 0 := by
      by_contra hnz
      have := evalWord_superDiagMat_len a (List.ofFn w) ⟨0, Nat.zero_lt_succ k⟩
        ⟨k, Nat.lt_succ_self k⟩ hnz
      simp only [List.length_ofFn, Nat.zero_add] at this; exact hne this
    rw [matrix_algebraMap_mul_apply, he0, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

private def wordPathInd (F : Type*) [Zero F] [One F] {n : Nat} (W : Nat)
    (w₀ : List (Fin n)) (idx : Fin (W * n)) : F :=
  if ∃ j : Fin w₀.length, idx.val = j.val * n + (w₀.get ⟨j.val, j.isLt⟩).val then 1 else 0

private lemma sum_wordPathInd_mul_eq {F : Type*} [Field F] {n W : Nat} (w₀ : List (Fin n))
    (hk : w₀.length ≤ W) (g : List (Fin n) → F) :
    (∑ u : Fin w₀.length → Fin n, g (List.ofFn u) * ∏ j : Fin w₀.length,
        wordPathInd F W w₀ ⟨j.val * n + (u j).val,
          mulAddFinLt (Nat.lt_of_lt_of_le j.isLt hk) (u j)⟩) = g w₀ := by
  let wFun : Fin w₀.length → Fin n := fun j => w₀.get ⟨j.val, j.isLt⟩
  have h1 : ∀ j : Fin w₀.length, wordPathInd F W w₀ ⟨j.val * n + (wFun j).val,
      mulAddFinLt (Nat.lt_of_lt_of_le j.isLt hk) (wFun j)⟩ = 1 := fun j => by
    dsimp only [wordPathInd]; split_ifs with h; rfl; exact absurd ⟨j, rfl⟩ h
  have h0 : ∀ (j : Fin w₀.length) (c : Fin n), c ≠ wFun j →
      wordPathInd F W w₀ ⟨j.val * n + c.val, mulAddFinLt (Nat.lt_of_lt_of_le j.isLt hk) c⟩ = 0 :=
    fun j c hc => by
      dsimp only [wordPathInd]; split_ifs with h
      · exfalso; obtain ⟨j', hj'⟩ := h; have hn0 : 0 < n := Fin.pos c
        rw [Nat.mul_comm j.val n, Nat.mul_comm j'.val n] at hj'
        have hq : j.val = j'.val := by
          have hd := congrArg (· / n) hj'
          rwa [Nat.mul_add_div hn0, Nat.mul_add_div hn0, Nat.div_eq_of_lt c.isLt,
            Nat.div_eq_of_lt (w₀.get ⟨j'.val, j'.isLt⟩).isLt, add_zero, add_zero] at hd
        have hr : c.val = (w₀.get ⟨j'.val, j'.isLt⟩).val := by
          have hm := congrArg (· % n) hj'
          rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt,
            Nat.mod_eq_of_lt (w₀.get ⟨j'.val, j'.isLt⟩).isLt] at hm
        have hjeq : j = j' := Fin.ext hq; subst hjeq; exact hc (Fin.ext hr)
      · rfl
  rw [Finset.sum_eq_single wFun]
  · rw [show List.ofFn wFun = w₀ from List.ofFn_getElem, Finset.prod_eq_one fun j _ => h1 j, mul_one]
  · intro u _ hne
    obtain ⟨j, hj⟩ : ∃ j : Fin w₀.length, u j ≠ wFun j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (h0 j (u j) hj), mul_zero]
  · intro h; exact absurd (Finset.mem_univ wFun) h

/-- **`Claim 13` (Exact Non-Zero Matrix Evaluation Characterization via `shiftedWFA`):**
Assuming `hα : ∀ L ∈ A.invForms, L.eval α ≠ 0`, `A` admits a defined matrix point `M ∈ (M_t(F))^n`
with `A.evalInAlg M ≠ 0` if and only if `wfaSeries (shiftedWFA A α) ≠ seriesZero`. -/
theorem acdm20_claim13_eval_nonzero_iff_wfa_nonzero {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0) :
    (∃ (t : Nat) (_ht : 0 < t) (M : Fin n → Matrix (Fin t) (Fin t) F),
        A.DefinedInAlg M ∧ A.evalInAlg M ≠ 0) ↔
      wfaSeries (shiftedWFA A α) ≠ seriesZero := by
  constructor
  · rintro ⟨t, _, M, hdef, hev_nz⟩
    let M' : Fin n → Matrix (Fin t) (Fin t) F := fun i => algebraMap F _ (α i) - M i
    have hP1 : (clearedEval A α M').map (Polynomial.eval 1) ≠ 0 := by
      rw [map_clearedEval_evalOne A α M hdef hα]
      have hD1 : (allEdgesDenom A α M').eval 1 ^ d ≠ 0 :=
        pow_ne_zero d (eval_allEdgesDenom_one_ne_zero A α M hdef hα)
      intro h0; exact hev_nz ((smul_eq_zero.mp h0).resolve_left hD1)
    have hPS_nz : (clearedEval A α M').map (fun p : Polynomial F => (p : PowerSeries F)) ≠ 0 := by
      intro h0; apply hP1
      ext a b; simp [Polynomial.coe_injective F (by simpa using congrArg (fun X => X a b) h0)]
    have hevT_nz : (A.shift α).evalInAlg (fun i => matMulT (M' i)) ≠ 0 := by
      rw [map_clearedEval_toPS A α M' hα] at hPS_nz; intro h0; apply hPS_nz; rw [h0, smul_zero]
    have hex_entry : ∃ a b : Fin t, ((A.shift α).evalInAlg (fun i => matMulT (M' i))) a b ≠ 0 := by
      by_contra hall; push Not at hall; exact hevT_nz (Matrix.ext fun a b => hall a b)
    obtain ⟨a, b, hab⟩ := hex_entry
    have hex_m : ∃ m : Nat, PowerSeries.coeff m (((A.shift α).evalInAlg (fun i => matMulT (M' i))) a b) ≠ 0 := by
      by_contra hall; push Not at hall; exact hab (PowerSeries.ext fun m => hall m)
    obtain ⟨m, hm⟩ := hex_m; rw [coeff_evalInAlg_matMulT_eq_wfa A α hα M' m a b] at hm
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    intro hzero; exact left_ne_zero_of_mul hw (congrFun hzero (List.ofFn w))
  · intro hnz
    have hlt : ∃ w : List (Fin n), w.length < A.size ∧ wfaSeries (shiftedWFA A α) w ≠ 0 := by
      by_contra hall; push Not at hall; exact hnz ((wfaSeries_eq_zero_iff_lt (shiftedWFA A α)).mpr hall)
    obtain ⟨w, _, hw⟩ := hlt; let k := w.length; let ind := wordPathInd F k w
    obtain ⟨hdef, hentry⟩ := evalInAlg_superDiag_entry A α hα ind
    refine ⟨k + 1, Nat.zero_lt_succ k, fun i => algebraMap F _ (α i) - superDiagMat ind i,
      hdef, fun h0 => ?_⟩
    have h00 := congrArg (fun X => X ⟨0, Nat.zero_lt_succ k⟩ ⟨k, Nat.lt_succ_self k⟩) h0
    rw [hentry, sum_wordPathInd_mul_eq w le_rfl (wfaSeries (shiftedWFA A α))] at h00
    exact hw h00

/-- **`Lemma 11` (`acdm20_lemma11_zero_iff_wfa_zero`):**
When `A.ValidInvForms` and `α` evaluates every inverted edge form to a nonzero scalar
(`∀ L ∈ A.invForms, L.eval α ≠ 0`), `A` is identically zero in the free skew field if and only
if `wfaSeries (shiftedWFA A α) = seriesZero`. -/
theorem acdm20_lemma11_zero_iff_wfa_zero {F : Type*} [Field F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F)
    (_hvalid : A.ValidInvForms) (hα : ∀ L ∈ A.invForms, L.eval α ≠ 0) :
    A.IsZeroInFreeSkewField ↔ wfaSeries (shiftedWFA A α) = seriesZero := by
  have hdom : ∃ (t : Nat) (_ht : 0 < t) (M : Fin n → Matrix (Fin t) (Fin t) F), A.DefinedInAlg M := by
    refine ⟨1, Nat.one_pos, fun i => algebraMap F (Matrix (Fin 1) (Fin 1) F) (α i), fun L hL => ?_⟩
    have hev : L.evalAlg (fun i => algebraMap F (Matrix (Fin 1) (Fin 1) F) (α i)) =
        algebraMap F (Matrix (Fin 1) (Fin 1) F) (L.eval α) := by
      simpa using (L.map_evalAlg (Algebra.ofId F (Matrix (Fin 1) (Fin 1) F)) α).symm
    rw [hev]
    exact isUnit_map_iff _ _ |>.mpr (Ne.isUnit (hα L hL))
  have h13 := acdm20_claim13_eval_nonzero_iff_wfa_nonzero A α hα
  constructor
  · intro hzero; by_contra hnz
    obtain ⟨t, _, M, hdef, hev⟩ := h13.mpr hnz
    exact hev (hzero.2 t M hdef)
  · intro hsz
    refine ⟨hdom, fun t M hdef => ?_⟩
    by_cases ht : t = 0
    · subst ht; ext a b; exact a.elim0
    · by_contra hev
      exact (h13.mp ⟨t, Nat.pos_of_ne_zero ht, M, hdef, hev⟩) hsz

end FormalPowerSeriesAndPathAutomaton

/-! ## Section 5: White-Box Polynomial-Time and Black-Box Quasipolynomial RIT (Theorem 1) -/

section TheoremOneWhiteboxAndBlackbox

/-- Homogeneous non-commutative ABP of depth `k` computing all degree-`k` words accepted by the
weighted finite automaton `M : WFA (Fin n) F W`. -/
def wfaSliceABP {F : Type*} {n W : Nat} (M : WFA (Fin n) F W) (k : Nat) :
    HomogNCABP F n k W where
  startVec := M.init
  layerWeight := fun _ i u v => M.trans i u v
  acceptVec := M.final

private lemma wfaSliceABP_state_coeff {F : Type*} [Field F] {n k W : Nat}
    (M : WFA (Fin n) F W) :
    ∀ (m : Nat) (hm : m ≤ k) (u : List (Fin n)), u.length = m → ∀ (v : Fin W),
      ((wfaSliceABP M k).stateFormal m hm v).coeff (FreeMonoid.ofList u) = M.stateVec u v := by
  intro m
  induction m with
  | zero =>
    intro hm u hu v
    rw [List.length_eq_zero_iff.mp hu]
    simp only [wfaSliceABP, WFA.stateVec_nil]
    exact (wfaSliceABP M k).coeff_stateFormal_zero_one hm v
  | succ m ih =>
    intro hm u hu v
    have hne : u ≠ [] := fun h => by simp [h] at hu
    have hlen : u.dropLast.length = m := by simp [hu]
    rw [← List.dropLast_concat_getLast hne, FreeMonoid.ofList_append]
    have hm_lt : m < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
    change ((wfaSliceABP M k).stateFormal (m + 1) hm v).coeff
      (FreeMonoid.ofList u.dropLast * FreeMonoid.of (u.getLast hne)) = _
    rw [(wfaSliceABP M k).coeff_stateFormal_mul_of m hm_lt (FreeMonoid.ofList u.dropLast)
      (u.getLast hne) v, WFA.stateVec_concat]
    simp only [HomogNCABP.stepRow, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ih (Nat.le_of_succ_le hm) _ hlen r]; rfl

private lemma wfaSliceABP_evalFormal_eq_zero_iff {F : Type*} [Field F] {n k W : Nat}
    (M : WFA (Fin n) F W) :
    (wfaSliceABP M k).evalFormal = 0 ↔ ∀ w : List (Fin n), w.length = k → wfaSeries M w = 0 := by
  rw [HomogNCABP.evalFormal_eq_zero_iff_state_dot]
  constructor
  · intro h w hw
    have hdot := h (FreeMonoid.ofList w) hw
    simp only [wfaSeries, HomogNCABP.dotVec, dotProduct] at hdot ⊢
    exact (Finset.sum_congr rfl fun v _ => by
      rw [← wfaSliceABP_state_coeff M k le_rfl w hw v]; rfl).symm.trans hdot
  · intro h m hm
    have h0 := h m.toList hm
    simp only [wfaSeries, HomogNCABP.dotVec, dotProduct] at h0 ⊢
    exact (Finset.sum_congr rfl fun v _ => by
      rw [← wfaSliceABP_state_coeff M k le_rfl m.toList hm v]; rfl).trans h0

/-- Deterministic white-box polynomial-time RIT for an inverse-linear ABP `A` using a point
`α : Fin n → F` non-vanishing on every inverted edge label. -/
noncomputable def invABPRitWhiteboxTest {F : Type*} [Field F] [DecidableEq F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) : Bool :=
  (List.finRange A.size).all fun k => razShpilkaZeroTest (wfaSliceABP (shiftedWFA A α) k.val)

/-- Algebraic operation count of `invABPRitWhiteboxTest A α` summed over prefix lengths
`k < A.size` via the counted Raz–Shpilka homogeneous ABP zero-tester. -/
noncomputable def invABPRitWhiteboxOpCount {F : Type*} [Field F] [DecidableEq F] {n d : Nat}
    (A : InvLinearABP F n d) (α : Fin n → F) : Nat :=
  ∑ k : Fin A.size, (razShpilkaZeroTestCounted (wfaSliceABP (shiftedWFA A α) k.val)).ops

/-- **`Theorem 1` (White-Box Part, `acdm20_thm1_whitebox_pit`):**
Given `A.ValidInvForms` and `α : Fin n → F` non-vanishing on `A.invForms`, the white-box
test `invABPRitWhiteboxTest A α` decides `A.IsZeroInFreeSkewField` in polynomial algebraic
operations `≤ A.size * (6 * A.size * n * A.size ^ 3 + 2 * A.size ^ 2 + A.size + 1)`. Over
any `EvalPts : Finset F` with `n * A.invForms.length + 1 ≤ EvalPts.card`, such a point `α` exists in
`momentCurveSet n EvalPts`. -/
theorem acdm20_thm1_whitebox_pit {F : Type*} [Field F] [DecidableEq F] {n d : Nat}
    (A : InvLinearABP F n d) (hvalid : A.ValidInvForms) :
    (∀ α : Fin n → F, (∀ L ∈ A.invForms, L.eval α ≠ 0) →
      (invABPRitWhiteboxTest A α = true ↔ A.IsZeroInFreeSkewField) ∧
      invABPRitWhiteboxOpCount A α ≤
        A.size * (6 * A.size * n * A.size ^ 3 + 2 * A.size ^ 2 + A.size + 1)) ∧
    (∀ EvalPts : Finset F, n * A.invForms.length + 1 ≤ EvalPts.card →
      ∃ α ∈ momentCurveSet n EvalPts,
        (∀ L ∈ A.invForms, L.eval α ≠ 0) ∧
        (invABPRitWhiteboxTest A α = true ↔ A.IsZeroInFreeSkewField) ∧
        invABPRitWhiteboxOpCount A α ≤
          A.size * (6 * A.size * n * A.size ^ 3 + 2 * A.size ^ 2 + A.size + 1)) := by
  have hpoint : ∀ α : Fin n → F, (∀ L ∈ A.invForms, L.eval α ≠ 0) →
      (invABPRitWhiteboxTest A α = true ↔ A.IsZeroInFreeSkewField) ∧
      invABPRitWhiteboxOpCount A α ≤
        A.size * (6 * A.size * n * A.size ^ 3 + 2 * A.size ^ 2 + A.size + 1) := by
    intro α hα; constructor
    · rw [acdm20_lemma11_zero_iff_wfa_zero A α hvalid hα, wfaSeries_eq_zero_iff_lt]
      simp only [invABPRitWhiteboxTest, List.all_eq_true, List.mem_finRange, true_implies,
        raz_shpilka_ncabp_zero_iff, wfaSliceABP_evalFormal_eq_zero_iff]
      exact ⟨fun h w hw => h ⟨w.length, hw⟩ w rfl, fun h k w hw => h w (hw ▸ k.isLt)⟩
    · unfold invABPRitWhiteboxOpCount
      refine le_trans (Finset.sum_le_sum fun k _ => le_trans (raz_shpilka_opCount_bound _)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 6 k.isLt.le))) _) _) _)) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_rfl]
  refine ⟨hpoint, fun EvalPts hEval => ?_⟩
  obtain ⟨α, hα_mem, hα⟩ := acdm20_lemma10_moment_curve A.invForms hvalid EvalPts hEval
  exact ⟨α, hα_mem, hα, hpoint α hα⟩

private def e2W (W : Nat) : Fin W ⊕ Fin W ≃ Fin (2 * W) where
  toFun := Sum.elim (fun u => ⟨u.val, by omega⟩) (fun u => ⟨W + u.val, by omega⟩)
  invFun p := if h : p.val < W then Sum.inl ⟨p.val, h⟩ else Sum.inr ⟨p.val - W, by omega⟩
  left_inv := fun s => by cases s; simp; simp
  right_inv p := by by_cases h : p.val < W <;> [simp [h]; (simp [h, Fin.ext_iff]; omega)]

private def pairVec {R : Type*} [Zero R] {W : Nat} (v1 v2 : Fin W → R) : Fin (2 * W) → R :=
  fun p => if h : p.val < W then v1 ⟨p.val, h⟩ else v2 ⟨p.val - W, by omega⟩

private def topToTop {R : Type*} [Zero R] {W : Nat} (T : Matrix (Fin W) (Fin W) R) :
    Matrix (Fin (2 * W)) (Fin (2 * W)) R :=
  Matrix.of fun p q => if hp : p.val < W then if hq : q.val < W then T ⟨p.val, hp⟩ ⟨q.val, hq⟩ else 0 else 0

private def topToBot {R : Type*} [Zero R] {W : Nat} (T : Matrix (Fin W) (Fin W) R) :
    Matrix (Fin (2 * W)) (Fin (2 * W)) R :=
  Matrix.of fun p q =>
    if hp : p.val < W then if hq : ¬ q.val < W then T ⟨p.val, hp⟩ ⟨q.val - W, by omega⟩ else 0 else 0

private def botToTopId {R : Type*} [Zero R] [One R] (W : Nat) :
    Matrix (Fin (2 * W)) (Fin (2 * W)) R :=
  Matrix.of fun p q => if ¬ p.val < W ∧ q.val < W ∧ p.val = W + q.val then 1 else 0

private lemma pairVec_dot_zero {R : Type*} [CommRing R] {W : Nat} (u1 u2 v1 : Fin W → R) :
    pairVec u1 u2 ⬝ᵥ pairVec v1 0 = u1 ⬝ᵥ v1 := by
  rw [dotProduct, ← (e2W W).sum_comp, Fintype.sum_sum_type]; simp [e2W, pairVec, dotProduct]

private lemma pairVec_vecMul_topToTop {R : Type*} [CommRing R] {W : Nat}
    (v1 v2 : Fin W → R) (T : Matrix (Fin W) (Fin W) R) :
    Matrix.vecMul (pairVec v1 v2) (topToTop T) = pairVec (Matrix.vecMul v1 T) 0 := by
  have hW : ∀ u : Fin W, ¬ (W + u.val < W) := fun u => by omega
  ext q; rw [Matrix.vecMul, dotProduct, ← (e2W W).sum_comp, Fintype.sum_sum_type]
  by_cases hq : q.val < W <;> simp [e2W, pairVec, topToTop, hq, hW, Matrix.vecMul, dotProduct]

private lemma pairVec_vecMul_topToBot {R : Type*} [CommRing R] {W : Nat}
    (v1 v2 : Fin W → R) (T : Matrix (Fin W) (Fin W) R) :
    Matrix.vecMul (pairVec v1 v2) (topToBot T) = pairVec 0 (Matrix.vecMul v1 T) := by
  have hW : ∀ u : Fin W, ¬ (W + u.val < W) := fun u => by omega
  ext q; rw [Matrix.vecMul, dotProduct, ← (e2W W).sum_comp, Fintype.sum_sum_type]
  by_cases hq : q.val < W
  · simp [e2W, pairVec, topToBot, hq, hW]
  · simp [e2W, pairVec, topToBot, hq, hW, Matrix.vecMul, dotProduct, Fin.eta]; split_ifs <;> [rfl; omega]

private lemma pairVec_vecMul_botToTopId {R : Type*} [CommRing R] {W : Nat} (v1 v2 : Fin W → R) :
    Matrix.vecMul (pairVec v1 v2) (botToTopId W) = pairVec v2 0 := by
  have hW : ∀ u : Fin W, ¬ (W + u.val < W) := fun u => by omega
  ext q; rw [Matrix.vecMul, dotProduct, ← (e2W W).sum_comp, Fintype.sum_sum_type]
  by_cases hq : q.val < W
  · simp [e2W, pairVec, botToTopId, hq, hW]
    rw [Finset.sum_eq_zero fun x _ => by split_ifs with h; exact absurd x.isLt (by omega); rfl,
      zero_add, Finset.sum_eq_single ⟨q.val, hq⟩]
    · simp
    · intro b _ hne; split_ifs with hbe; exact absurd (Fin.ext hbe) hne; rfl
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp [e2W, pairVec, botToTopId, hq, hW]

private lemma pairVec_add {R : Type*} [Add R] [Zero R] {W : Nat} (u1 u2 v1 v2 : Fin W → R) :
    pairVec u1 u2 + pairVec v1 v2 = pairVec (u1 + v1) (u2 + v2) := by
  ext q; by_cases hq : q.val < W <;> simp [pairVec, hq]

private lemma pairVec_smul {R : Type*} [Semiring R] {W : Nat} (c : R) (v1 v2 : Fin W → R) :
    c • pairVec v1 v2 = pairVec (c • v1) (c • v2) := by ext q; by_cases hq : q.val < W <;> simp [pairVec, hq]

private def wfaWordLayer {F : Type} [Field F] {n W : Nat} (M : WFA (Fin n) F W) (k : Nat)
    (ℓ : Fin (W * n)) : MatPoly F (2 * W) :=
  if ℓ.val / n < k then
    let hn : 0 < n := Nat.pos_of_ne_zero fun h => by have hl := ℓ.isLt; simp [h] at hl
    let i : Fin n := ⟨ℓ.val % n, Nat.mod_lt _ hn⟩
    if ℓ.val % n + 1 < n then [1, topToBot (M.trans i)] else [botToTopId W, topToTop (M.trans i)]
  else [1]

/-- Width-`2 * W`, layer-length-`≤ 2` read-once oblivious branching program over `F` evaluating the
multilinear degree-`k` WFA generating form `∑ w : Fin k → Fin n, wfaSeries M w * ∏ j, x_{j, w j}`
with all remaining `W * n - k * n` layers padded by `[1]`. -/
def wfaWordRoabp {F : Type} [Field F] {n W : Nat} (M : WFA (Fin n) F W) (k : Nat) :
    ROABP F (W * n) (2 * W) where
  order := VarOrder.id (W * n); init := pairVec M.init 0; layers := wfaWordLayer M k; final := pairVec M.final 0

private lemma list_foldr_max_le : ∀ (xs : List Nat), (∀ x ∈ xs, x ≤ 2) → xs.foldr max 0 ≤ 2
  | [], _ => Nat.zero_le 2
  | x :: xs, hx => max_le (hx x List.mem_cons_self) (list_foldr_max_le xs fun y hy => hx y (List.mem_cons_of_mem x hy))

private lemma wfaWordRoabp_maxLayerLen {F : Type} [Field F] {n W : Nat} (M : WFA (Fin n) F W) (k : Nat) :
    (wfaWordRoabp M k).maxLayerLen ≤ 2 := by
  refine list_foldr_max_le _ fun x hx => ?_; obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hx
  dsimp only [wfaWordRoabp, wfaWordLayer]; split_ifs <;> simp

private lemma list_finRange_add (a b : Nat) :
    List.finRange (a + b) = (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange]
  split_ifs with h <;> [simp; (simp [Fin.ext_iff]; omega)]

private lemma prodMatList_finRange_mul {F : Type} [Field F] {w : Nat} (n m : Nat) (f : Nat → Matrix (Fin w) (Fin w) F) :
    prodMatList ((List.finRange (m * n)).map fun x => f x.val) = prodMatList ((List.finRange m).map fun j =>
        prodMatList ((List.finRange n).map fun i => f (j.val * n + i.val))) := by
  induction m with
  | zero => rw [Nat.zero_mul]; simp [prodMatList]
  | succ m ih =>
    rw [Nat.succ_mul, list_finRange_add, List.map_append, List.map_map, List.map_map,
      prodMatList_append, List.finRange_succ_last, List.map_append, List.map_map, prodMatList_append]
    simp only [Function.comp_def, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]
    rw [List.map_cons, List.map_nil, prodMatList, prodMatList, Matrix.mul_one, ih]; simp only [Fin.val_last]

private noncomputable def wfaPrefVec {F : Type*} [Field F] {n W : Nat}
    (M : WFA (Fin n) F W) (a : Fin (W * n) → F) (j : Nat) (hj : j ≤ W) : Fin W → F :=
  ∑ w : Fin j → Fin n,
    (∏ q : Fin j, a ⟨q.val * n + (w q).val, mulAddFinLt (Nat.lt_of_lt_of_le q.isLt hj) (w q)⟩) •
      M.stateVec (List.ofFn w)

private lemma wfaPrefVec_succ {F : Type*} [Field F] {n W : Nat}
    (M : WFA (Fin n) F W) (a : Fin (W * n) → F) (j : Nat) (hj : j < W) :
    (∑ i : Fin n, a ⟨j * n + i.val, mulAddFinLt hj i⟩ •
        Matrix.vecMul (wfaPrefVec M a j hj.le) (M.trans i)) = wfaPrefVec M a (j + 1) hj := by
  let eSucc : (Fin (j + 1) → Fin n) ≃ (Fin j → Fin n) × Fin n :=
    { toFun := fun w' => (fun q => w' q.castSucc, w' (Fin.last j))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun w' => by funext q; refine Fin.lastCases ?_ ?_ q <;> simp [Fin.snoc]
      right_inv := fun p => by ext q <;> simp [Fin.snoc] }
  dsimp only [wfaPrefVec]
  simp_rw [Matrix.sum_vecMul, Finset.smul_sum, Matrix.smul_vecMul]
  rw [Finset.sum_comm, ← eSucc.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
  have hof : List.ofFn (Fin.snoc w i) = List.ofFn w ++ [i] := by
    refine List.ext_getElem (by simp) fun t ht _ => ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    by_cases h : t < j
    · simp [Fin.snoc, h]
    · have htj : t = j := by simp at ht; omega
      subst htj; simp [Fin.snoc]
  rw [show eSucc.symm (w, i) = Fin.snoc w i from rfl, hof, WFA.stateVec_concat,
    Fin.prod_univ_castSucc, smul_smul, mul_comm (a ⟨j * n + i.val, _⟩)]
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun q _ => by simp [Fin.snoc_castSucc]
  · simp [Fin.snoc_last]

private lemma prodMatList_map_eq_one {F α : Type} [Field F] {w : Nat}
    (f : α → Matrix (Fin w) (Fin w) F) (hf : ∀ x, f x = 1) (ls : List α) :
    prodMatList (ls.map f) = 1 := by
  induction ls with
  | nil => rfl
  | cons x ls ih => rw [List.map_cons, prodMatList, ih, Matrix.mul_one, hf]

private lemma list_finRange_split {R : Type} [Field R] {w : Nat} (n : Nat) (hn : 0 < n)
    (f : Nat → Matrix (Fin w) (Fin w) R) :
    prodMatList ((List.finRange n).map fun i => f i.val) =
      prodMatList ((List.finRange (n - 1)).map fun s => f s.val) * f (n - 1) := by
  cases n with
  | zero => exact absurd rfl hn.ne
  | succ m => rw [List.finRange_succ_last, List.map_append, prodMatList_append]; simp [prodMatList]; rfl

private lemma fin_sum_split {R : Type*} [AddCommMonoid R] (n : Nat) (hn : 0 < n) (g : Fin n → R) :
    (∑ i : Fin n, g i) =
      (∑ s : Fin (n - 1), g ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le n 1)⟩) +
        g ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  cases n with
  | zero => exact absurd rfl hn.ne
  | succ m => exact Fin.sum_univ_castSucc g

private lemma wfaWordRoabp_eval {F : Type} [Field F] {n W : Nat} (M : WFA (Fin n) F W)
    (k : Nat) (hk : k ≤ W) (hn : k = 0 ∨ 0 < n) (a : Fin (W * n) → F) :
    (wfaWordRoabp M k).eval a = ∑ w : Fin k → Fin n,
        wfaSeries M (List.ofFn w) * ∏ j : Fin k, a ⟨j.val * n + (w j).val,
          mulAddFinLt (Nat.lt_of_lt_of_le j.isLt hk) (w j)⟩ := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
  · have hprod : (wfaWordRoabp M 0).evalLayerList (RingHom.id F) a (List.finRange (W * n)) = 1 :=
      prodMatList_map_eq_one (fun ℓ => evalMatPoly (RingHom.id F)
        (a (VarOrder.id (W * n) |>.posToVar ℓ)) (wfaWordLayer M 0 ℓ))
        (fun ℓ => by simp [wfaWordLayer, evalMatPoly_singleton]) _
    simp only [ROABP.eval, ROABP.evalHom, hprod, Matrix.vecMul_one]
    change pairVec M.init 0 ⬝ᵥ pairVec M.final 0 = _
    rw [pairVec_dot_zero, show M.init ⬝ᵥ M.final = wfaSeries M [] from by simp [wfaSeries]]
    exact (by rw [Fintype.sum_unique]; simp [List.ofFn_zero] :
      ∑ w : Fin 0 → Fin n, wfaSeries M (List.ofFn w) * ∏ j : Fin 0, a _ = wfaSeries M []).symm
  · have hn0 : 0 < n := hn.resolve_left (Nat.ne_of_gt hkpos)
    let stepMat : Nat → Matrix (Fin (2 * W)) (Fin (2 * W)) F := fun m =>
      if hm : m < W * n then evalMatPoly (RingHom.id F) (a ⟨m, hm⟩) (wfaWordLayer M k ⟨m, hm⟩) else 1
    have hsplit : (wfaWordRoabp M k).evalLayerList (RingHom.id F) a (List.finRange (W * n)) =
        prodMatList ((List.finRange (k * n)).map fun x => stepMat x.val) := by
      unfold ROABP.evalLayerList; dsimp only [wfaWordRoabp]
      have hmap : ((List.finRange (W * n)).map fun ℓ => evalMatPoly (RingHom.id F)
          (a ((VarOrder.id (W * n)).posToVar ℓ)) (wfaWordLayer M k ℓ)) =
          (List.finRange (W * n)).map fun x => stepMat x.val :=
        List.map_congr_left fun x _ => by dsimp only [stepMat]; simp [x.isLt]; rfl
      rw [hmap, show W * n = k * n + (W - k) * n by rw [← Nat.add_mul, Nat.add_sub_of_le hk],
        list_finRange_add, List.map_append, prodMatList_append, List.map_map, List.map_map]
      simp only [Function.comp_def, Fin.val_castAdd, Fin.val_natAdd]
      have hsuf : prodMatList ((List.finRange ((W - k) * n)).map
          (fun x : Fin ((W - k) * n) => stepMat (k * n + x.val))) = 1 :=
        prodMatList_map_eq_one _ (fun x => by
          have hge : ¬ (k * n + x.val) / n < k :=
            Nat.not_lt.mpr ((Nat.le_div_iff_mul_le hn0).mpr (Nat.le_add_right _ _))
          have hlt : k * n + x.val < W * n :=
            (Nat.add_lt_add_left x.isLt _).trans_eq (by rw [← Nat.add_mul, Nat.add_sub_of_le hk])
          simp only [stepMat, wfaWordLayer, hlt, ↓reduceDIte, hge, ↓reduceIte, evalMatPoly_singleton]
          ext c d; simp [Matrix.one_apply]) _
      rw [hsuf, Matrix.mul_one]
    have hblock : ∀ (j : Nat) (hj : j < k) (v : Fin W → F),
        Matrix.vecMul (pairVec v 0) (prodMatList ((List.finRange n).map fun i => stepMat (j * n + i.val))) =
          pairVec (∑ i : Fin n, a ⟨j * n + i.val, mulAddFinLt (hj.trans_le hk) i⟩ •
            Matrix.vecMul v (M.trans i)) 0 := by
      intro j hj v
      have hdm : ∀ s : Nat, s < n → (j * n + s) / n < k ∧ (j * n + s) % n = s := fun s hs =>
        ⟨by rw [Nat.mul_comm j n, Nat.mul_add_div hn0, Nat.div_eq_of_lt hs, add_zero]; exact hj,
         by rw [Nat.mul_comm j n, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]⟩
      have hpre : ∀ (t : Nat) (ht : t < n),
          Matrix.vecMul (pairVec v 0) (prodMatList ((List.finRange t).map fun s => stepMat (j * n + s.val))) =
            pairVec v (∑ s : Fin t, a ⟨j * n + s.val, mulAddFinLt (hj.trans_le hk) ⟨s.val, s.isLt.trans ht⟩⟩ •
              Matrix.vecMul v (M.trans ⟨s.val, s.isLt.trans ht⟩)) := by
        intro t; induction t with
        | zero => intro _; simp [prodMatList]
        | succ t ih =>
          intro ht; have ht0 : t < n := Nat.lt_of_succ_lt ht
          rw [List.finRange_succ_last, List.map_append, List.map_map, prodMatList_append, ← Matrix.vecMul_vecMul]
          dsimp only [Function.comp_def, Fin.val_castSucc]
          rw [ih ht0, List.map_cons, List.map_nil, prodMatList, prodMatList, Matrix.mul_one]
          simp only [Fin.val_last]; have hltW := mulAddFinLt (hj.trans_le hk) ⟨t, ht0⟩
          have hs : stepMat (j * n + t) = 1 + a ⟨j * n + t, hltW⟩ • topToBot (M.trans ⟨t, ht0⟩) := by
            dsimp only [stepMat, wfaWordLayer]
            simp only [hltW, ↓reduceDIte, (hdm t ht0).1, ↓reduceIte, (hdm t ht0).2, ht, evalMatPoly_pair]; rfl
          rw [hs, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul, pairVec_vecMul_topToBot,
            pairVec_smul, pairVec_add, smul_zero, add_zero, Fin.sum_univ_castSucc]; rfl
      have hn1lt : n - 1 < n := Nat.sub_lt hn0 Nat.one_pos
      have hlast_step : stepMat (j * n + (n - 1)) = botToTopId W +
          a ⟨j * n + (n - 1), mulAddFinLt (hj.trans_le hk) ⟨n - 1, hn1lt⟩⟩ • topToTop (M.trans ⟨n - 1, hn1lt⟩) := by
        have hltW := mulAddFinLt (hj.trans_le hk) ⟨n - 1, hn1lt⟩; have hmod : ¬ n - 1 + 1 < n := by omega
        dsimp only [stepMat, wfaWordLayer]
        simp only [hltW, ↓reduceDIte, (hdm (n - 1) hn1lt).1, ↓reduceIte, (hdm (n - 1) hn1lt).2,
          hmod, evalMatPoly_pair]; rfl
      rw [list_finRange_split n hn0 (fun s => stepMat (j * n + s)), ← Matrix.vecMul_vecMul, hpre (n - 1) hn1lt,
        hlast_step, Matrix.vecMul_add, Matrix.vecMul_smul, pairVec_vecMul_botToTopId, pairVec_vecMul_topToTop,
        pairVec_smul, pairVec_add, smul_zero, add_zero]
      congr 1; exact (fin_sum_split n hn0 fun i =>
        a ⟨j * n + i.val, mulAddFinLt (hj.trans_le hk) i⟩ • Matrix.vecMul v (M.trans i)).symm
    have hblocks : ∀ (m : Nat) (hm : m ≤ k),
        Matrix.vecMul (pairVec M.init 0) (prodMatList ((List.finRange m).map fun j =>
          prodMatList ((List.finRange n).map fun i => stepMat (j.val * n + i.val)))) =
          pairVec (wfaPrefVec M a m (hm.trans hk)) 0 := by
      intro m; induction m with
      | zero =>
        intro _; simp only [List.finRange_zero, List.map_nil, prodMatList, Matrix.vecMul_one,
          wfaPrefVec, Fintype.sum_unique, List.ofFn_zero, Fin.prod_univ_zero, one_smul, WFA.stateVec_nil]
      | succ m ih =>
        intro hm
        rw [List.finRange_succ_last, List.map_append, List.map_map, prodMatList_append, ← Matrix.vecMul_vecMul]
        dsimp only [Function.comp_def, Fin.val_castSucc]
        rw [ih (Nat.le_of_succ_le hm), List.map_cons, List.map_nil, prodMatList, prodMatList, Matrix.mul_one]
        dsimp only [Fin.val_last]
        rw [hblock m hm (wfaPrefVec M a m ((Nat.le_of_succ_le hm).trans hk)),
          wfaPrefVec_succ M a m (Nat.lt_of_lt_of_le hm hk)]
    rw [ROABP.eval, ROABP.evalHom, hsplit, prodMatList_finRange_mul]
    change Matrix.vecMul (pairVec M.init 0) _ ⬝ᵥ pairVec M.final 0 = _
    rw [hblocks k le_rfl, pairVec_dot_zero, wfaPrefVec, sum_dotProduct]; simp_rw [smul_dotProduct]
    refine Finset.sum_congr rfl fun w _ => ?_
    change _ * (M.stateVec (List.ofFn w) ⬝ᵥ M.final) = _; rw [mul_comm (_ : F)]; rfl

/-- Explicit black-box evaluation witness from `momentCurveSet n EvalPts` and
`ggRoabpHittingSet (A.size * n) (2 * A.size) 1 EvalPts` for **`Theorem 1`** (`acdm20_thm1_blackbox_pit`).
Whenever `A.ValidInvForms`, `¬ A.IsZeroInFreeSkewField`, `n * A.invForms.length + 1 ≤ EvalPts.card`,
and `ggMaxDeg (A.size * n) (2 * A.size) 1 < EvalPts.card`, some point `α` on the moment curve,
size `k < A.size`, and `a ∈ ggRoabpHittingSet (A.size * n) (2 * A.size) 1 EvalPts` witness a defined
`(k + 1) × (k + 1)` matrix evaluation `M i = α i • 1 - superDiagMat a i` with `A.evalInAlg M ≠ 0`. -/
theorem acdm20_thm1_blackbox_pit {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (A : InvLinearABP F n d) (hvalid : A.ValidInvForms) (hnz : ¬ A.IsZeroInFreeSkewField)
    (EvalPts : Finset F) (hInvPts : n * A.invForms.length + 1 ≤ EvalPts.card)
    (hRoabpPts : ggMaxDeg (A.size * n) (2 * A.size) 1 < EvalPts.card) :
    ∃ α ∈ momentCurveSet n EvalPts, ∃ (k : Nat) (hk : k < A.size),
      ∃ a ∈ ggRoabpHittingSet (A.size * n) (2 * A.size) 1 EvalPts,
        let a' : Fin (k * n) → F := fun idx =>
          a ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.mul_le_mul_right n hk.le)⟩
        let M : Fin n → Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
          fun i => algebraMap F _ (α i) - superDiagMat a' i
        A.DefinedInAlg M ∧ A.evalInAlg M ≠ 0 := by
  obtain ⟨α, hα_mem, hα⟩ := acdm20_lemma10_moment_curve A.invForms hvalid EvalPts hInvPts
  have hwfa_nz : wfaSeries (shiftedWFA A α) ≠ seriesZero := fun h0 =>
    hnz ((acdm20_lemma11_zero_iff_wfa_zero A α hvalid hα).mpr h0)
  have hlt : ∃ w₀ : List (Fin n), w₀.length < A.size ∧ wfaSeries (shiftedWFA A α) w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hwfa_nz ((wfaSeries_eq_zero_iff_lt _).mpr hall)
  obtain ⟨w₀, hk, hw₀⟩ := hlt; let k := w₀.length
  have hn : k = 0 ∨ 0 < n := by
    cases hw_eq : w₀ with
    | nil => exact Or.inl (by simp [k, hw_eq])
    | cons c _ => exact Or.inr (Fin.pos c)
  let B := wfaWordRoabp (shiftedWFA A α) k
  have hB_nz : B.toMvPoly ≠ 0 := by
    intro h0
    have hev0 : B.eval (wordPathInd F A.size w₀) = 0 := by rw [← B.eval_toMvPoly _, h0, map_zero]
    rw [wfaWordRoabp_eval (shiftedWFA A α) k hk.le hn (wordPathInd F A.size w₀),
      sum_wordPathInd_mul_eq w₀ hk.le (wfaSeries (shiftedWFA A α))] at hev0
    exact hw₀ hev0
  obtain ⟨a, ha_mem, ha_nz⟩ := gg20_roabp_hitting_set_spec EvalPts hRoabpPts B
    (wfaWordRoabp_maxLayerLen (shiftedWFA A α) k) hB_nz
  rw [B.eval_toMvPoly a, wfaWordRoabp_eval (shiftedWFA A α) k hk.le hn a] at ha_nz
  let a' : Fin (k * n) → F := fun idx =>
    a ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.mul_le_mul_right n hk.le)⟩
  obtain ⟨hdef, hentry⟩ := evalInAlg_superDiag_entry A α hα a'
  refine ⟨α, hα_mem, k, hk, a, ha_mem, hdef, fun hev0 => ha_nz ?_⟩
  have h00 := congrArg (fun X => X ⟨0, Nat.zero_lt_succ k⟩ ⟨k, Nat.lt_succ_self k⟩) hev0
  rw [hentry] at h00; exact h00

/-- Explicit cardinality bound on the product hitting set of `Theorem 1`:
at most `EvalPts.card * (A.size * (ggRoabpHittingSet (A.size * n) (2 * A.size) 1 EvalPts).card)`. -/
theorem acdm20_thm1_blackbox_hitting_set_card {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (A : InvLinearABP F n d) (EvalPts : Finset F) :
    (momentCurveSet n EvalPts ×ˢ
      (Finset.range A.size ×ˢ ggRoabpHittingSet (A.size * n) (2 * A.size) 1 EvalPts)).card ≤
      EvalPts.card * (A.size *
        (ggRoabpHittingSet (A.size * n) (2 * A.size) 1 EvalPts).card) := by
  rw [Finset.card_product, Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_right _ (card_momentCurveSet_le n EvalPts)

end TheoremOneWhiteboxAndBlackbox
