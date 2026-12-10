/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicNaturalProofsCore
import PNP.SchwartzZippelAndPITCore
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scaled Hadamard Product, Noncommutative Ryser Formula, and `ℚ` / `ℚ(i)` Depth-3 PIT (`ACDM '18`)

This module formalizes the characteristic-zero foundation and **Theorem 1** of
V. Arvind, Abhranil Chatterjee, Rajit Datta, and Partha Mukhopadhyay,
*Beating Brute Force for Polynomial Identity Testing of General Depth-3 Circuits*,
ECCC `TR18-111` (`https://eccc.weizmann.ac.il/report/2018/111/`, `2018-06-04`; earlier arXiv
preprint *A Note on Polynomial Identity Testing for Depth-3 Circuits*, arXiv:1805.06692,
`https://doi.org/10.48550/arXiv.1805.06692`):

1. **Homogeneous Depth-3 Circuits & Commutative-Ring Homogenization (`Section 1`):**
   - Formalizes fixed-degree homogeneous depth-3 circuits `HomogDepth3SPS R n d` and the
     padded homogenization `padDepth3Homog : Depth3SPS R n → HomogDepth3SPS R (n + 1) d`
     using `z ^ (d - d_i)` padding on sub-degree product gates (guarding `d = 0` and `s = 0`).
   - Proves `padDepth3Homog_isZero_iff` over every `[CommRing R]` (including `ZMod 2`) without
     inverting `z`, together with an explicit counterexample (`acdm18_e4_unpadded_homog_counterexample`)
     demonstrating that unpadded homogenization breaks zero-equivalence on uneven fan-ins.
2. **Noncommutative Ryser Permanent Formula (`Section 2`, `Lemma 1`):**
   - Proves `ncPerm A = ncRyser A` (`lemma1_nc_ryser_eq`) inline over any `[Ring R]`
     (commutative or noncommutative) using ordered `List.prod` over `List.finRange d`, together
     with the commutative specialization `lemma1_comm_ryser_eq`.
3. **Fraction-Free Monomial Symmetrization (`Section 3`, `Lemma 2`):**
   - Defines `wordToMonom` and `monomFact m = ∏ i, (m i)!`, and proves the fraction-free
     identity `(monomFact (wordToMonom w) : R) * [m] P = ∑ σ, ∏ j, L (σ j) (w j)`
     (`lemma2_fractionFree_symm_coeff_eq`) over arbitrary `[CommRing R]`.
4. **Scaled Hadamard Product & Bilinear Permanent Identity (`Section 4`, `Lemmas 3–5`):**
   - Defines `scaledHadamard f g = ∑ m, m! * [m] f * [m] g * m` and proves the bilinear
     permanent identity `lemma3_scaledHadamard_prod_perm` fraction-free over any `[CommRing R]`.
   - Constructs `ryserScaledHadamardGate` (`2 ^ d` top fan-in) and `ryserScaledHadamardCircuit`
     (`s₁ * s₂ * 2 ^ d` top fan-in) via Ryser's formula.
5. **Deterministic `2 ^ d · poly(n, s)` White-Box PIT over `ℚ` and `ℚ(i)` (`Section 5`, `Theorem 1`):**
   - Defines computable Gaussian rationals `GaussRat`, proves `(C ∘_s C)(1,…,1) = 0 ↔ C = 0`
     over `ℚ` and `(C ∘_s conj C)(1,…,1) = 0 ↔ C = 0` over `GaussRat`, and builds
     computable deterministic PIT deciders `acdm18Thm1RatPIT` and `acdm18Thm1GaussRatPIT`
     with exact `2 ^ d * poly(n, s)` arithmetic operation bounds (`acdm18Thm1Rat_opCount_bound`).
-/

set_option autoImplicit false

namespace PNP.ACDM18ScaledHadamardRyserCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT

/-! ## Section 1: Homogeneous Depth-3 Circuits & Padded Homogenization -/

/-- Formal multivariate polynomial `∑ i, L i * X_i` represented by a homogeneous linear form
`L : Fin n → R`. -/
noncomputable def homogLFToMvPoly {R : Type} [CommSemiring R] {n : Nat} (L : Fin n → R) :
    MvPolynomial (Fin n) R :=
  ∑ i : Fin n, MvPolynomial.C (L i) * MvPolynomial.X i

/-- A single homogeneous depth-3 product gate `coeff * ∏ j : Fin d, L_j` of exact fan-in `d`. -/
structure HomogDepth3Gate (R : Type) (n d : Nat) where
  -- Scalar gate multiplier.
  coeff : R
  -- Exact `d`-tuple of homogeneous linear forms.
  factors : Fin d → (Fin n → R)

/-- Formal polynomial computed by a `HomogDepth3Gate`. -/
noncomputable def HomogDepth3Gate.toMvPoly {R : Type} [CommSemiring R] {n d : Nat}
    (G : HomogDepth3Gate R n d) : MvPolynomial (Fin n) R :=
  MvPolynomial.C G.coeff * ∏ j : Fin d, homogLFToMvPoly (G.factors j)

/-- Homogeneous depth-3 `Σ[s]Π[d]Σ` circuit with top fan-in `gates.length` and exact product
fan-in `d`. -/
structure HomogDepth3SPS (R : Type) (n d : Nat) where
  -- List of homogeneous degree-`d` product gates.
  gates : List (HomogDepth3Gate R n d)

/-- Top fan-in (`size`) of a `HomogDepth3SPS` circuit. -/
def HomogDepth3SPS.size {R : Type} {n d : Nat} (C : HomogDepth3SPS R n d) : Nat :=
  C.gates.length

/-- Formal polynomial computed by a `HomogDepth3SPS` circuit. -/
noncomputable def HomogDepth3SPS.toMvPoly {R : Type} [CommSemiring R] {n d : Nat}
    (C : HomogDepth3SPS R n d) : MvPolynomial (Fin n) R :=
  (C.gates.map HomogDepth3Gate.toMvPoly).sum

/-- Convert a `HomogDepth3SPS R n d` circuit back into a `Depth3SPS R n` circuit with identical
polynomial semantics and `HasProdDegreeBound d`. -/
def HomogDepth3SPS.toDepth3SPS {R : Type} [Zero R] {n d : Nat}
    (C : HomogDepth3SPS R n d) : Depth3SPS R n where
  gates := C.gates.map fun G =>
    { coeff := G.coeff
      factors := List.ofFn fun j => ⟨0, G.factors j⟩ }

/-- `HomogDepth3SPS.toDepth3SPS` preserves size, product degree bound `d`, and `toMvPoly`. -/
theorem HomogDepth3SPS.toDepth3SPS_spec {R : Type} [CommSemiring R] {n d : Nat}
    (C : HomogDepth3SPS R n d) :
    C.toDepth3SPS.size = C.size ∧
    C.toDepth3SPS.HasProdDegreeBound d ∧
    C.toDepth3SPS.toMvPoly = C.toMvPoly := by
  refine ⟨by simp [HomogDepth3SPS.toDepth3SPS, Depth3SPS.size, HomogDepth3SPS.size], ?_, ?_⟩
  · intro G hG
    simp only [HomogDepth3SPS.toDepth3SPS, List.mem_map] at hG
    rcases hG with ⟨G', _, rfl⟩
    simp
  · simp only [HomogDepth3SPS.toDepth3SPS, Depth3SPS.toMvPoly, HomogDepth3SPS.toMvPoly,
      List.map_map]
    congr 1
    refine List.map_congr_left fun G _ => ?_
    simp only [Function.comp_apply, Depth3ProdGate.toMvPoly, HomogDepth3Gate.toMvPoly]
    congr 1
    have hmap : (List.ofFn fun j : Fin d => (⟨0, G.factors j⟩ : LinearForm R n)).map
        LinearForm.toMvPoly =
        List.ofFn fun j : Fin d => homogLFToMvPoly (G.factors j) := by
      rw [List.map_ofFn]
      refine congrArg List.ofFn (funext fun j => ?_)
      simp [LinearForm.toMvPoly, homogLFToMvPoly]
    rw [hmap, Fin.prod_ofFn]

/-- Homogenize an affine `LinearForm R n` into `Fin (n + 1) → R` using `Fin.last n` as `z`. -/
def linearFormToHomog {R : Type} {n : Nat} (L : LinearForm R n) : Fin (n + 1) → R :=
  Fin.snoc L.coeffs L.const

/-- Standard evaluation homomorphism setting `x_i ↦ X_i` and `z = Fin.last n ↦ 1`. -/
noncomputable def evalZOneHom (R : Type) [CommSemiring R] (n : Nat) :
    MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.snoc MvPolynomial.X 1)

/-- Evaluating `linearFormToHomog L` under `evalZOneHom` recovers `L.toMvPoly`. -/
@[simp] theorem evalZOneHom_linearFormToHomog {R : Type} [CommSemiring R] {n : Nat}
    (L : LinearForm R n) :
    evalZOneHom R n (homogLFToMvPoly (linearFormToHomog L)) = L.toMvPoly := by
  unfold evalZOneHom homogLFToMvPoly linearFormToHomog LinearForm.toMvPoly
  rw [map_sum, Fin.sum_univ_castSucc]
  simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Fin.snoc_castSucc, Fin.snoc_last, mul_one]
  rw [add_comm]

/-- Sub-degree-padded homogenization of `C : Depth3SPS R n` at formal degree `d`:
each gate `G` of `d_i ≤ d` factors is homogenized and padded with `d - d_i` copies of `z`. -/
def padDepth3Homog {R : Type} [Zero R] [One R] {n : Nat}
    (C : Depth3SPS R n) (d : Nat) : HomogDepth3SPS R (n + 1) d where
  gates := C.gates.map fun G =>
    { coeff := G.coeff
      factors := fun t =>
        if ht : t.val < G.factors.length then
          linearFormToHomog (G.factors[t.val]'ht)
        else
          fun k => if k = Fin.last n then 1 else 0 }

/-- `padDepth3Homog` preserves top fan-in. -/
@[simp] theorem padDepth3Homog_size {R : Type} [Zero R] [One R] {n : Nat}
    (C : Depth3SPS R n) (d : Nat) :
    (padDepth3Homog C d).size = C.size := by
  simp [padDepth3Homog, HomogDepth3SPS.size, Depth3SPS.size]

/-- Setting `z = 1` in `padDepth3Homog C d` recovers `C.toMvPoly` whenever `C.HasProdDegreeBound d`. -/
theorem evalZOneHom_padDepth3Homog {R : Type} [CommSemiring R] {n : Nat}
    (C : Depth3SPS R n) {d : Nat} (hd : C.HasProdDegreeBound d) :
    evalZOneHom R n (padDepth3Homog C d).toMvPoly = C.toMvPoly := by
  unfold padDepth3Homog HomogDepth3SPS.toMvPoly Depth3SPS.toMvPoly
  rw [List.map_map, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun G hG => ?_
  have hlen : G.factors.length ≤ d := hd G hG
  simp only [Function.comp_apply, HomogDepth3Gate.toMvPoly, Depth3ProdGate.toMvPoly,
    map_mul, evalZOneHom, MvPolynomial.eval₂Hom_C, map_prod]
  congr 1
  have hz_one : evalZOneHom R n (homogLFToMvPoly (fun k : Fin (n + 1) =>
      if k = Fin.last n then (1 : R) else 0)) = 1 := by
    unfold evalZOneHom homogLFToMvPoly
    rw [map_sum, Fin.sum_univ_castSucc]
    have hzero : (∑ i : Fin n,
        (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.snoc MvPolynomial.X 1))
          (MvPolynomial.C (if Fin.castSucc i = Fin.last n then (1 : R) else 0) *
            MvPolynomial.X (Fin.castSucc i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Fin.castSucc_ne_last]
    rw [hzero, zero_add]
    simp [Fin.snoc_last]
  have hprod : (∏ t : Fin d,
      (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.snoc MvPolynomial.X 1))
        (homogLFToMvPoly (if ht : t.val < G.factors.length then
          linearFormToHomog (G.factors[t.val]'ht)
          else fun k => if k = Fin.last n then 1 else 0))) =
      ∏ t : Fin G.factors.length, (G.factors[t.val]'t.isLt).toMvPoly := by
    let f : Fin d → MvPolynomial (Fin n) R := fun t =>
      if ht : t.val < G.factors.length then
        (G.factors[t.val]'ht).toMvPoly
      else 1
    have hcongr : ∀ t : Fin d,
        (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.snoc MvPolynomial.X 1))
          (homogLFToMvPoly (if ht : t.val < G.factors.length then
            linearFormToHomog (G.factors[t.val]'ht)
            else fun k => if k = Fin.last n then 1 else 0)) = f t := by
      intro t
      by_cases ht : t.val < G.factors.length
      · simp only [ht, ↓reduceDIte, f]
        exact evalZOneHom_linearFormToHomog (G.factors[t.val]'ht)
      · simp only [ht, ↓reduceDIte, f]
        exact hz_one
    rw [Finset.prod_congr rfl fun t _ => hcongr t]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
      (fun t => t.val < G.factors.length)]
    have hrest : (∏ t ∈ Finset.univ.filter (fun t : Fin d => ¬ t.val < G.factors.length), f t) = 1 := by
      refine Finset.prod_eq_one fun t ht => ?_
      have hnot : ¬ t.val < G.factors.length := (Finset.mem_filter.mp ht).2
      simp [f, hnot]
    rw [hrest, mul_one]
    refine Finset.prod_bij (fun (t : Fin d) (ht : t ∈ Finset.univ.filter (fun t : Fin d => t.val < G.factors.length)) =>
        (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin G.factors.length))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
      (fun j _ => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      (fun t ht => by
        have hlt : t.val < G.factors.length := (Finset.mem_filter.mp ht).2
        simp [hlt])
  rw [hprod]
  have hofFn : G.factors.map LinearForm.toMvPoly =
      List.ofFn fun t : Fin G.factors.length => (G.factors[t.val]'t.isLt).toMvPoly := by
    refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
    simp
  rw [hofFn, Fin.prod_ofFn]

/-- Homogeneous degree-`d` predicate for multivariate polynomials: every monomial in `P.support`
has total exponent sum `d`. -/
def IsHomogDeg {R : Type} [CommSemiring R] {n : Nat} (d : Nat)
    (P : MvPolynomial (Fin n) R) : Prop :=
  ∀ μ ∈ P.support, (∑ i : Fin n, μ i) = d

/-- The zero polynomial is `IsHomogDeg d` for every `d`. -/
theorem isHomogDeg_zero {R : Type} [CommSemiring R] {n d : Nat} :
    IsHomogDeg d (0 : MvPolynomial (Fin n) R) := by
  intro μ hμ
  simp at hμ

/-- `IsHomogDeg d` is closed under addition. -/
theorem isHomogDeg_add {R : Type} [CommSemiring R] {n d : Nat}
    {P Q : MvPolynomial (Fin n) R} (hP : IsHomogDeg d P) (hQ : IsHomogDeg d Q) :
    IsHomogDeg d (P + Q) := by
  intro μ hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
  · exact hP μ h
  · exact hQ μ h

/-- `IsHomogDeg 1` for every homogeneous linear form polynomial. -/
theorem homogLFToMvPoly_isHomogDeg {R : Type} [CommSemiring R] {n : Nat}
    (L : Fin n → R) :
    IsHomogDeg 1 (homogLFToMvPoly L) := by
  intro μ hμ
  classical
  have hmem : μ ∈ (Finset.univ : Finset (Fin n)).biUnion
      fun i => (MvPolynomial.C (L i) * MvPolynomial.X i).support := by
    unfold homogLFToMvPoly at hμ
    exact MvPolynomial.support_sum hμ
  rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩
  have hmon : (MvPolynomial.C (L i) * MvPolynomial.X i : MvPolynomial (Fin n) R) =
      MvPolynomial.monomial (Finsupp.single i 1) (L i) := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon] at hi
  have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hi)
  subst heq
  simp [Finsupp.single_apply]

private theorem isHomogDeg_C_mul {R : Type} [CommSemiring R] {n d : Nat}
    (c : R) {P : MvPolynomial (Fin n) R} (hP : IsHomogDeg d P) :
    IsHomogDeg d (MvPolynomial.C c * P) := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hμ
  exact hP μ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hμ))

private theorem isHomogDeg_prod_one {R : Type} [CommSemiring R] {n : Nat} :
    ∀ {ι : Type} (T : Finset ι) (f : ι → MvPolynomial (Fin n) R),
      (∀ t ∈ T, IsHomogDeg 1 (f t)) → IsHomogDeg T.card (∏ t ∈ T, f t) := by
  classical
  intro ι T f hf
  induction T using Finset.induction with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty]
      intro μ hμ
      rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hμ
      have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
      subst heq
      simp
  | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hfa := hf a (Finset.mem_insert_self a T)
      have hT := ih (fun t ht => hf t (Finset.mem_insert_of_mem ht))
      intro μ hμ
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ) with ⟨μ₁, h₁, μ₂, h₂, rfl⟩
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      rw [hfa μ₁ h₁, hT μ₂ h₂]
      ring

/-- Every `HomogDepth3SPS R n d` circuit computes a polynomial satisfying `IsHomogDeg d`. -/
theorem HomogDepth3SPS.toMvPoly_isHomogDeg {R : Type} [CommSemiring R] {n d : Nat}
    (C : HomogDepth3SPS R n d) :
    IsHomogDeg d C.toMvPoly := by
  rcases C with ⟨gates⟩
  induction gates with
  | nil =>
      change IsHomogDeg d (0 : MvPolynomial (Fin n) R)
      exact isHomogDeg_zero
  | cons G gs ih =>
      simp only [HomogDepth3SPS.toMvPoly, List.map_cons, List.sum_cons]
      refine isHomogDeg_add ?_ ih
      refine isHomogDeg_C_mul G.coeff ?_
      have hprod := isHomogDeg_prod_one Finset.univ
        (fun j : Fin d => homogLFToMvPoly (G.factors j))
        (fun j _ => homogLFToMvPoly_isHomogDeg _)
      simpa using hprod

/-- Degree-`d` homogeneous polynomials over `Fin (n + 1)` vanish identically iff their `z = 1`
dehomogenization vanishes over **any** `[CommSemiring R]` (with zero division by `z`). -/
theorem homog_evalZOne_eq_zero_iff {R : Type} [CommSemiring R] {n d : Nat}
    {H : MvPolynomial (Fin (n + 1)) R} (hH : IsHomogDeg d H) :
    H = 0 ↔ evalZOneHom R n H = 0 := by
  constructor
  · intro h; rw [h, map_zero]
  · intro heval
    apply MvPolynomial.ext
    intro μ
    change H.coeff μ = 0
    by_cases hdeg : (∑ k : Fin (n + 1), μ k) = d
    · let α : Fin n →₀ Nat := Finsupp.comapDomain Fin.castSucc μ (Fin.castSucc_injective n).injOn
      have heval_coeff : (evalZOneHom R n H).coeff α = H.coeff μ := by
        have hsum : evalZOneHom R n H =
            ∑ ν ∈ H.support, MvPolynomial.monomial
              (Finsupp.comapDomain Fin.castSucc ν (Fin.castSucc_injective n).injOn) (H.coeff ν) := by
          conv_lhs => rw [MvPolynomial.as_sum H, map_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          unfold evalZOneHom
          let pts : Fin (n + 1) → MvPolynomial (Fin n) R := Fin.snoc MvPolynomial.X 1
          change (MvPolynomial.eval₂Hom MvPolynomial.C pts) (MvPolynomial.monomial ν (H.coeff ν)) = _
          rw [MvPolynomial.eval₂Hom_monomial]
          have hprod : (Finsupp.prod ν fun k e => pts k ^ e) =
              MvPolynomial.monomial
                (Finsupp.comapDomain Fin.castSucc ν (Fin.castSucc_injective n).injOn) 1 := by
            rw [Finsupp.prod_of_support_subset ν (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            rw [Fin.prod_univ_castSucc]
            simp only [pts, Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
            have hfin : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ ν (Fin.castSucc i)) =
                MvPolynomial.monomial
                  (∑ i : Fin n, Finsupp.single i (ν (Fin.castSucc i))) 1 := by
              clear hH hdeg heval
              have hsplit : ∀ (S : Finset (Fin n)) (g : Fin n → Nat),
                  (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ g i) =
                    MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i (g i)) 1 := by
                intro S g
                induction S using Finset.induction with
                | empty => simp [MvPolynomial.monomial_zero']
                | insert a S ha ihS =>
                    rw [Finset.prod_insert ha, ihS, Finset.sum_insert ha,
                      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
              exact hsplit Finset.univ (fun i => ν (Fin.castSucc i))
            rw [hfin]
            have hmon_eq : (∑ i : Fin n, Finsupp.single i (ν (Fin.castSucc i))) =
                Finsupp.comapDomain Fin.castSucc ν (Fin.castSucc_injective n).injOn := by
              ext i
              simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
            rw [hmon_eq]
          rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
        rw [hsum, MvPolynomial.coeff_sum]
        by_cases hmem : μ ∈ H.support
        · rw [Finset.sum_eq_single μ]
          · simp [α]
          · intro ν hν hne
            rw [MvPolynomial.coeff_monomial]
            split_ifs with hcom
            · exfalso
              apply hne
              have hνdeg := hH ν hν
              ext k
              refine Fin.lastCases ?_ (fun i => ?_) k
              · have hw1 : (∑ k : Fin (n + 1), ν k) =
                    (∑ i : Fin n, ν (Fin.castSucc i)) + ν (Fin.last n) := Fin.sum_univ_castSucc _
                have hw2 : (∑ k : Fin (n + 1), μ k) =
                    (∑ i : Fin n, μ (Fin.castSucc i)) + μ (Fin.last n) := Fin.sum_univ_castSucc _
                have heq_cast : ∀ i : Fin n, ν (Fin.castSucc i) = μ (Fin.castSucc i) := fun i => by
                  simpa [α] using congrFun (congrArg DFunLike.coe hcom) i
                have hsum_cast : (∑ i : Fin n, ν (Fin.castSucc i)) = ∑ i : Fin n, μ (Fin.castSucc i) :=
                  Finset.sum_congr rfl fun i _ => heq_cast i
                omega
              · simpa [α] using congrFun (congrArg DFunLike.coe hcom) i
            · rfl
          · intro hnot; exact absurd hmem hnot
        · rw [MvPolynomial.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun ν hν => ?_
          rw [MvPolynomial.coeff_monomial]
          split_ifs with hcom
          · exfalso
            apply hmem
            have hνdeg := hH ν hν
            have hμν : ν = μ := by
              ext k
              refine Fin.lastCases ?_ (fun i => ?_) k
              · have hw1 : (∑ k : Fin (n + 1), ν k) =
                    (∑ i : Fin n, ν (Fin.castSucc i)) + ν (Fin.last n) := Fin.sum_univ_castSucc _
                have hw2 : (∑ k : Fin (n + 1), μ k) =
                    (∑ i : Fin n, μ (Fin.castSucc i)) + μ (Fin.last n) := Fin.sum_univ_castSucc _
                have heq_cast : ∀ i : Fin n, ν (Fin.castSucc i) = μ (Fin.castSucc i) := fun i => by
                  simpa [α] using congrFun (congrArg DFunLike.coe hcom) i
                have hsum_cast : (∑ i : Fin n, ν (Fin.castSucc i)) = ∑ i : Fin n, μ (Fin.castSucc i) :=
                  Finset.sum_congr rfl fun i _ => heq_cast i
                omega
              · simpa [α] using congrFun (congrArg DFunLike.coe hcom) i
            exact hμν ▸ hν
          · rfl
      rw [← heval_coeff, heval]
      rfl
    · by_contra hne
      exact hdeg (hH μ (MvPolynomial.mem_support_iff.mpr hne))

/-- **Homogenization Equivalence (`Fact 1` & `[P2-ACDM18-HOMOG-RING]`):**
For any `Depth3SPS R n` circuit `C` satisfying `C.HasProdDegreeBound d` over an arbitrary
`[CommSemiring R]` (including `GF(2)`, `ℤ`, `ℚ`, `d = 0`, `s = 0`), `C` computes the zero
polynomial if and only if its sub-degree-padded homogenization `padDepth3Homog C d` computes
the zero polynomial. -/
theorem padDepth3Homog_isZero_iff {R : Type} [CommSemiring R] {n : Nat}
    (C : Depth3SPS R n) {d : Nat} (hd : C.HasProdDegreeBound d) :
    C.toMvPoly = 0 ↔ (padDepth3Homog C d).toMvPoly = 0 := by
  rw [← evalZOneHom_padDepth3Homog C hd]
  exact (homog_evalZOne_eq_zero_iff (padDepth3Homog C d).toMvPoly_isHomogDeg).symm

/-- Explicit `[ACDM-E4]` falsification witness over `ℚ`:
`(x_0 + 1)(x_1 - 2) - (x_0 + 1) x_1 + 2(x_0 + 1) = 0`, yet homogenizing without `z^{d - d_i}`
padding yields a nonzero polynomial, whereas `padDepth3Homog` yields `0`. -/
theorem acdm18_e4_unpadded_homog_counterexample :
    let L01 : LinearForm ℚ 2 := ⟨1, ![1, 0]⟩
    let L1m2 : LinearForm ℚ 2 := ⟨-2, ![0, 1]⟩
    let L1 : LinearForm ℚ 2 := ⟨0, ![0, 1]⟩
    let C : Depth3SPS ℚ 2 := ⟨[⟨1, [L01, L1m2]⟩, ⟨-1, [L01, L1]⟩, ⟨2, [L01]⟩]⟩
    let unpadded : MvPolynomial (Fin 3) ℚ :=
      homogLFToMvPoly (linearFormToHomog L01) * homogLFToMvPoly (linearFormToHomog L1m2) -
      homogLFToMvPoly (linearFormToHomog L01) * homogLFToMvPoly (linearFormToHomog L1) +
      MvPolynomial.C 2 * homogLFToMvPoly (linearFormToHomog L01)
    C.HasProdDegreeBound 2 ∧
    C.toMvPoly = 0 ∧
    unpadded ≠ 0 ∧
    (padDepth3Homog C 2).toMvPoly = 0 := by
  intro L01 L1m2 L1 C unpadded
  have hbd : C.HasProdDegreeBound 2 := by
    intro G hG
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl | rfl <;> decide
  have hzero : C.toMvPoly = 0 := by
    simp [C, Depth3SPS.toMvPoly, Depth3ProdGate.toMvPoly, LinearForm.toMvPoly,
      L01, L1m2, L1, Fin.sum_univ_two]
    ring
  have hunpad : unpadded ≠ 0 := by
    intro hz
    have hv := congrArg (MvPolynomial.eval ![1, 0, 0]) hz
    simp [unpadded, homogLFToMvPoly, linearFormToHomog, L01, L1m2, L1, Fin.sum_univ_three] at hv
  have hpad : (padDepth3Homog C 2).toMvPoly = 0 :=
    (padDepth3Homog_isZero_iff C hbd).mp hzero
  exact ⟨hbd, hzero, hunpad, hpad⟩

/-! ## Section 2: Lemma 1 — Noncommutative Ryser Permanent Formula over `[Ring R]` -/

/-- Noncommutative permanent `∑_{σ ∈ S_d} ∏_{i=0}^{d-1} A i (σ i)` over an arbitrary `[Ring R]`. -/
def ncPerm {R : Type*} [Ring R] {d : Nat} (A : Fin d → Fin d → R) : R :=
  ∑ σ : Equiv.Perm (Fin d), ((List.finRange d).map fun i => A i (σ i)).prod

/-- Ryser inclusion–exclusion formula `∑_{S ⊆ Fin d} (-1)^{d - |S|} ∏_{i=0}^{d-1} ∑_{j ∈ S} A i j`
over an arbitrary `[Ring R]`. -/
def ncRyser {R : Type*} [Ring R] {d : Nat} (A : Fin d → Fin d → R) : R :=
  ∑ S : Finset (Fin d), (-1 : R) ^ (d - S.card) *
    ((List.finRange d).map fun i => ∑ j ∈ S, A i j).prod

private theorem list_prod_sum_expand {R : Type*} [Ring R] {d : Nat}
    (B : Fin d → Fin d → R) (S : Finset (Fin d)) :
    ∀ (l : List (Fin d)),
      (l.map fun i => ∑ j ∈ S, B i j).prod =
        ∑ g : (i : Fin l.length) → Fin d,
          if ∀ i : Fin l.length, g i ∈ S then
            ((List.finRange l.length).map fun i => B (l.get i) (g i)).prod
          else 0 := by
  intro l
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil, List.finRange_zero]
      symm
      rw [Finset.sum_eq_single (fun i => i.elim0)]
      · simp
      · intro g _ hg
        exfalso
        exact hg (funext fun i => i.elim0)
      · intro h
        exact absurd (Finset.mem_univ _) h
  | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [ih, Finset.sum_mul]
      let e : Fin d × ((i : Fin tl.length) → Fin d) ≃ ((i : Fin (tl.length + 1)) → Fin d) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun g => (g 0, Fin.tail g)
          left_inv := fun p => by ext <;> simp [Fin.tail]
          right_inv := fun g => by
            ext i
            refine Fin.cases rfl (fun j => rfl) i }
      let fR : ((i : Fin (tl.length + 1)) → Fin d) → R := fun x =>
        if ∀ i : Fin (tl.length + 1), x i ∈ S then
          ((List.finRange (tl.length + 1)).map fun i => B ((a :: tl).get i) (x i)).prod
        else 0
      have hrhs : (∑ x : (i : Fin (tl.length + 1)) → Fin d, fR x) =
          ∑ p : Fin d × ((i : Fin tl.length) → Fin d), fR (e p) :=
        (Equiv.sum_comp e fR).symm
      trans ∑ p : Fin d × ((i : Fin tl.length) → Fin d), fR (e p)
      swap
      · exact hrhs.symm
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ g : (i : Fin tl.length) → Fin d, ∑ j : Fin d, fR (e (j, g))
      swap
      · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [fR]
      by_cases hg : ∀ i : Fin tl.length, g i ∈ S
      · have hiff : ∀ j : Fin d, (∀ i : Fin (tl.length + 1), e (j, g) i ∈ S) ↔ j ∈ S := fun j =>
          ⟨fun h => h 0, fun hj i => Fin.cases hj (fun k => hg k) i⟩
        have hrhs_f : (∑ j : Fin d,
            if ∀ i : Fin (tl.length + 1), e (j, g) i ∈ S then
              ((List.finRange (tl.length + 1)).map fun i => B ((a :: tl).get i) (e (j, g) i)).prod
            else 0) =
            ∑ j ∈ S, ((List.finRange (tl.length + 1)).map fun i =>
              B ((a :: tl).get i) (e (j, g) i)).prod := by
          rw [← Finset.sum_filter (s := Finset.univ)
            (p := fun j : Fin d => ∀ i : Fin (tl.length + 1), e (j, g) i ∈ S)]
          have hsub : Finset.univ.filter (fun j : Fin d => ∀ i : Fin (tl.length + 1), e (j, g) i ∈ S) = S := by
            ext j
            simp [hiff j]
          rw [hsub]
        rw [hrhs_f]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hif : (if ∀ i : Fin tl.length, g i ∈ S then
            ((List.finRange tl.length).map fun i => B (tl.get i) (g i)).prod else 0) =
            ((List.finRange tl.length).map fun i => B (tl.get i) (g i)).prod := by
          split_ifs
          rfl
        rw [hif, List.finRange_succ]
        simp [List.map_cons, List.prod_cons, List.map_map, Function.comp_def, e]
      · have hif : (if ∀ i : Fin tl.length, g i ∈ S then
            ((List.finRange tl.length).map fun i => B (tl.get i) (g i)).prod else 0) = 0 := by
          split_ifs
          rfl
        rw [hif]
        simp only [mul_zero, Finset.sum_const_zero]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ ∀ i : Fin (tl.length + 1), e (j, g) i ∈ S := fun h =>
          hg fun k => h k.succ
        split_ifs
        rfl

/-- **Lemma 1 (`ncPermRyser`):**
Ryser's inclusion–exclusion permanent identity holds identically in **any** (possibly
noncommutative) ring `[Ring R]` and for every dimension `d : Nat`. -/
theorem lemma1_nc_ryser_eq {R : Type*} [Ring R] {d : Nat} (A : Fin d → Fin d → R) :
    ncPerm A = ncRyser A := by
  classical
  have hexp : ∀ S : Finset (Fin d),
      ((List.finRange d).map fun i => ∑ j ∈ S, A i j).prod =
        ∑ g : Fin d → Fin d,
          if ∀ i : Fin d, g i ∈ S then
            ((List.finRange d).map fun i => A i (g i)).prod
          else 0 := by
    intro S
    have h := list_prod_sum_expand A S (List.finRange d)
    have hlen : (List.finRange d).length = d := List.length_finRange
    let e : (Fin (List.finRange d).length → Fin d) ≃ (Fin d → Fin d) :=
      { toFun := fun g i => g (Fin.cast hlen.symm i)
        invFun := fun g i => g (Fin.cast hlen i)
        left_inv := fun g => funext fun i => by simp
        right_inv := fun g => funext fun i => by simp }
    rw [h, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun g _ => ?_
    have heq : (∀ i : Fin (List.finRange d).length, g i ∈ S) ↔ ∀ i : Fin d, e g i ∈ S := by
      constructor
      · intro hg i
        exact hg (Fin.cast hlen.symm i)
      · intro hg i
        simpa [e] using hg (Fin.cast hlen i)
    by_cases hcond : ∀ i : Fin (List.finRange d).length, g i ∈ S
    · have hcond' := heq.mp hcond
      split_ifs
      congr 1
      refine List.ext_getElem (by simp only [List.length_map, List.length_finRange, hlen])
        fun k hk1 hk2 => ?_
      rw [List.getElem_map, List.getElem_map]
      congr 1
      · apply Fin.ext
        simp
      · dsimp only [e]
        congr 1
        apply Fin.ext
        simp
    · simp [hcond, mt heq.mpr hcond]
  unfold ncRyser
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ g : Fin d → Fin d,
      (∑ S : Finset (Fin d), (-1 : R) ^ (d - S.card) *
        (if ∀ i : Fin d, g i ∈ S then ((List.finRange d).map fun i => A i (g i)).prod else 0)) =
      if Function.Injective g then ((List.finRange d).map fun i => A i (g i)).prod else 0 := by
    intro g
    have hpull : ∀ S : Finset (Fin d),
        (-1 : R) ^ (d - S.card) *
          (if ∀ i : Fin d, g i ∈ S then ((List.finRange d).map fun i => A i (g i)).prod else 0) =
        (if Finset.univ.image g ⊆ S then (-1 : R) ^ (d - S.card) else 0) *
          ((List.finRange d).map fun i => A i (g i)).prod := by
      intro S
      have hsub : (∀ i : Fin d, g i ∈ S) ↔ Finset.univ.image g ⊆ S := by
        simp [Finset.subset_iff]
      by_cases hc : ∀ i : Fin d, g i ∈ S
      · simp [hc, hsub.mp hc]
      · simp [hc, mt hsub.mpr hc]
    simp_rw [hpull, ← Finset.sum_mul]
    by_cases hinj : Function.Injective g
    · simp only [hinj, ↓reduceIte]
      have himg : Finset.univ.image g = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro y
        obtain ⟨x, hx⟩ := (Finite.injective_iff_bijective.mp hinj).2 y
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
      rw [himg, Finset.sum_eq_single Finset.univ]
      · simp
      · intro S _ hne
        have hnot : ¬ Finset.univ ⊆ S := fun h => hne (Finset.eq_univ_iff_forall.mpr fun x => h (Finset.mem_univ x))
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hinj, ↓reduceIte]
      have hmiss : ∃ k : Fin d, k ∉ Finset.univ.image g := by
        by_contra hall
        push Not at hall
        apply hinj
        have hsurj : Function.Surjective g := fun y => by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (hall y)
          exact ⟨x, hx⟩
        exact (Finite.surjective_iff_bijective.mp hsurj).1
      obtain ⟨k, hk⟩ := hmiss
      have hfilt : (∑ S : Finset (Fin d), if Finset.univ.image g ⊆ S then (-1 : R) ^ (d - S.card) else 0) =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => Finset.univ.image g ⊆ S),
            (-1 : R) ^ (d - S.card) := by
        rw [Finset.sum_filter]
      rw [hfilt]
      let U := (Finset.univ : Finset (Finset (Fin d))).filter (fun S => Finset.univ.image g ⊆ S)
      rw [← Finset.sum_filter_add_sum_filter_not U (fun S => k ∈ S)]
      have hbij : ∑ S ∈ U.filter (fun S => k ∈ S), (-1 : R) ^ (d - S.card) =
          ∑ S ∈ U.filter (fun S => k ∉ S), (-1 : R) ^ (d - (insert k S).card) := by
        refine Finset.sum_bij (fun T _ => T.erase k) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, U, Finset.mem_univ, true_and] at hT ⊢
          refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun hxk => hk (hxk ▸ hx), hT.1 hx⟩,
            Finset.notMem_erase k T⟩
        · intro T₁ hT₁ T₂ hT₂ heq
          simp only [Finset.mem_filter] at hT₁ hT₂
          rw [← Finset.insert_erase hT₁.2, heq, Finset.insert_erase hT₂.2]
        · intro S hS
          simp only [Finset.mem_filter, U, Finset.mem_univ, true_and] at hS
          exact ⟨insert k S, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.trans hS.1 (Finset.subset_insert k S)⟩,
              Finset.mem_insert_self k S⟩, Finset.erase_insert hS.2⟩
        · intro T hT
          simp only [Finset.mem_filter] at hT
          rw [Finset.insert_erase hT.2]
      rw [hbij, ← Finset.sum_add_distrib]
      have hzero : (∑ S ∈ U.filter (fun S => k ∉ S),
          ((-1 : R) ^ (d - (insert k S).card) + (-1 : R) ^ (d - S.card))) = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        have hnot : k ∉ S := (Finset.mem_filter.mp hS).2
        have hcard : S.card + 1 ≤ d := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ S, fun h => hnot (by rw [h]; exact Finset.mem_univ k)⟩)
          simpa using this
        rw [Finset.card_insert_of_notMem hnot, show d - S.card = (d - (S.card + 1)) + 1 by omega,
          pow_succ, mul_neg, mul_one, add_neg_cancel]
      rw [hzero, zero_mul]
  rw [Finset.sum_congr rfl fun g _ => hterm g]
  unfold ncPerm
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
    (t := (Finset.univ : Finset (Fin d → Fin d)).filter Function.Injective)
    (fun σ _ => (σ : Fin d → Fin d))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
    (fun σ₁ _ σ₂ _ h => Equiv.ext (congrFun h))
    (fun g hg => let hbi := Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hg).2
      ⟨Equiv.ofBijective g hbi, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Commutative specialization of `Lemma 1` using `Finset.prod` over `Fin d`. -/
theorem lemma1_comm_ryser_eq {R : Type*} [CommRing R] {d : Nat} (A : Fin d → Fin d → R) :
    (∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, A i (σ i)) =
      ∑ S : Finset (Fin d), (-1 : R) ^ (d - S.card) * ∏ i : Fin d, ∑ j ∈ S, A i j := by
  have h := lemma1_nc_ryser_eq A
  simp only [ncPerm, ncRyser] at h
  have hprod : ∀ f : Fin d → R, ((List.finRange d).map f).prod = ∏ i : Fin d, f i := fun f => by
    have h1 : (List.finRange d).map f = List.ofFn f := by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    rw [h1, Fin.prod_ofFn]
  simpa only [hprod] using h

/-! ## Section 3: Lemma 2 — Fraction-Free Monomial Symmetrization -/

/-- Monomial exponent `∑ j, single (w j) 1` associated to a variable tuple `w : Fin d → Fin n`. -/
noncomputable def wordToMonom {n d : Nat} (w : Fin d → Fin n) : Fin n →₀ Nat :=
  ∑ j : Fin d, Finsupp.single (w j) 1

/-- Multi-factorial `m! = ∏ i : Fin n, (m i)!` of a monomial exponent `m : Fin n →₀ Nat`. -/
def monomFact {n : Nat} (m : Fin n →₀ Nat) : Nat :=
  ∏ i : Fin n, (m i).factorial

/-- `monomFact m` is always strictly positive. -/
theorem monomFact_pos {n : Nat} (m : Fin n →₀ Nat) : 0 < monomFact m :=
  Finset.prod_pos fun i _ => Nat.factorial_pos (m i)

/-- Every monomial exponent `m` of total degree `d` is realized by at least one tuple `w : Fin d → Fin n`. -/
theorem exists_word_of_degree_eq {n d : Nat} (m : Fin n →₀ Nat)
    (hdeg : (∑ i : Fin n, m i) = d) :
    ∃ w : Fin d → Fin n, wordToMonom w = m := by
  classical
  have hgen : ∀ (k : Nat) (l : List (Fin n)) (f : Fin n → Nat),
      (∑ i : Fin n, f i) = k → (∀ i ∉ l, f i = 0) →
      ∃ u : Fin k → Fin n, (∑ j : Fin k, Finsupp.single (u j) 1) = ∑ i ∈ l.toFinset, Finsupp.single i (f i) := by
    intro k l
    induction l generalizing k with
    | nil =>
        intro f hk hf0
        have hk0 : k = 0 := by
          rw [← hk]
          exact Finset.sum_eq_zero fun i _ => hf0 i List.not_mem_nil
        subst hk0
        exact ⟨fun i => i.elim0, by simp⟩
    | cons a tl ih =>
        intro f hk hf0
        by_cases ha : a ∈ tl
        · have hto : (a :: tl).toFinset = tl.toFinset := by
            rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)]
          rw [hto]
          exact ih k f hk fun i hi => hf0 i (by
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact hi ha
            · exact hi htl)
        · let f' : Fin n → Nat := fun i => if i = a then 0 else f i
          have hsum_eq : f a + ∑ i : Fin n, f' i = k := by
            rw [← hk, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
            congr 1
            rw [← Finset.add_sum_erase Finset.univ f' (Finset.mem_univ a)]
            simp only [f', ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [(Finset.mem_erase.mp hi).1]
          have hf'0 : ∀ i ∉ tl, f' i = 0 := fun i hi => by
            dsimp only [f']
            split_ifs with hia
            · rfl
            · exact hf0 i (fun hmem => hi (List.mem_cons.mp hmem |>.resolve_left hia))
          obtain ⟨u, hu⟩ := ih (k - f a) f' (by omega) hf'0
          have hfa : f a + (k - f a) = k := by omega
          let e : Fin k ≃ Fin (f a) ⊕ Fin (k - f a) :=
            (Fin.castOrderIso hfa.symm).toEquiv.trans finSumFinEquiv.symm
          refine ⟨fun idx => match e idx with | Sum.inl _ => a | Sum.inr j => u j, ?_⟩
          rw [← Equiv.sum_comp e.symm]
          simp only [Fintype.sum_sum_type]
          have hfa_single : (∑ _ : Fin (f a), Finsupp.single a 1) = Finsupp.single a (f a) := by
            ext x
            simp [Finsupp.single_apply]
          have hu' : (∑ j : Fin (k - f a), Finsupp.single (u j) 1) =
              ∑ i ∈ tl.toFinset, Finsupp.single i (f i) := by
            rw [hu]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ a := fun h => ha (h ▸ List.mem_toFinset.mp hi)
            simp [f', hne]
          have hconv : (∑ x : Fin (f a), Finsupp.single (match e (e.symm (Sum.inl x)) with
              | Sum.inl _ => a | Sum.inr j => u j) 1) +
              (∑ y : Fin (k - f a), Finsupp.single (match e (e.symm (Sum.inr y)) with
              | Sum.inl _ => a | Sum.inr j => u j) 1) =
              Finsupp.single a (f a) + ∑ i ∈ tl.toFinset, Finsupp.single i (f i) := by
            simp [hfa_single, hu']
          rw [List.toFinset_cons, Finset.sum_insert (by simp [ha])]
          exact hconv
  obtain ⟨w, hw⟩ := hgen d (List.finRange n) m hdeg (fun i hi => absurd (List.mem_finRange i) hi)
  refine ⟨w, ?_⟩
  rw [wordToMonom, hw]
  ext i
  rw [Finsupp.finsetSum_apply]
  have hmem : i ∈ (List.finRange n).toFinset := List.mem_toFinset.mpr (List.mem_finRange i)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd hmem h)]
  simp

-- Equivalence between permutations `σ : Perm (Fin d)` satisfying `w ∘ σ = u` and
-- `(i : Fin n) → Perm {j : Fin d // u j = i}` whenever `wordToMonom u = wordToMonom w`.
private noncomputable def fiberPermEquiv {n d : Nat} {w u : Fin d → Fin n}
    (hwu : wordToMonom u = wordToMonom w) :
    { σ : Equiv.Perm (Fin d) // w ∘ σ = u } ≃ ((i : Fin n) → Equiv.Perm { j : Fin d // u j = i }) := by
  classical
  have hcnt : ∀ i : Fin n,
      (Finset.univ.filter fun j : Fin d => u j = i).card =
      (Finset.univ.filter fun j : Fin d => w j = i).card := fun i => by
    have h1 := congrFun (congrArg DFunLike.coe hwu) i
    simp only [wordToMonom, Finsupp.finsetSum_apply, Finsupp.single_apply] at h1
    rw [Finset.card_filter, Finset.card_filter]
    simpa only [eq_comm] using h1
  let e_fib : ∀ i : Fin n, { j : Fin d // u j = i } ≃ { j : Fin d // w j = i } := fun i =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, hcnt i])
  let g₀ : Fin d → Fin d := fun j => (e_fib (u j) ⟨j, rfl⟩).1
  have hg₀_w : ∀ j : Fin d, w (g₀ j) = u j := fun j => (e_fib (u j) ⟨j, rfl⟩).2
  have hg₀_inj : Function.Injective g₀ := by
    intro a b hab
    have hua : u a = u b := by rw [← hg₀_w a, ← hg₀_w b, hab]
    have hval : ∀ (i₁ i₂ : Fin n) (h : i₁ = i₂) (j : Fin d) (hj₁ : u j = i₁) (hj₂ : u j = i₂),
        (e_fib i₁ ⟨j, hj₁⟩).1 = (e_fib i₂ ⟨j, hj₂⟩).1 := by
      rintro i₁ _ rfl j hj₁ hj₂; rfl
    have heq_val : (e_fib (u a) ⟨a, rfl⟩).1 = (e_fib (u a) ⟨b, hua.symm⟩).1 := by
      rw [hval (u a) (u b) hua b hua.symm rfl]
      exact hab
    exact congrArg Subtype.val ((e_fib (u a)).injective (Subtype.ext heq_val))
  let σ₀ : Equiv.Perm (Fin d) := Equiv.ofBijective g₀ (Finite.injective_iff_bijective.mp hg₀_inj)
  have hσ₀ : w ∘ σ₀ = u := funext hg₀_w
  let fibDecomp : Fin d ≃ Σ i : Fin n, { j : Fin d // u j = i } :=
    { toFun := fun j => ⟨u j, j, rfl⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, j, hj⟩ => by subst hj; rfl }
  let mkPerm : ((i : Fin n) → Equiv.Perm { j : Fin d // u j = i }) → Equiv.Perm (Fin d) := fun π =>
    fibDecomp.trans ((Equiv.sigmaCongrRight π).trans (fibDecomp.symm.trans σ₀))
  have hmkPerm_apply : ∀ π (j : Fin d), mkPerm π j = σ₀ (π (u j) ⟨j, rfl⟩).1 := fun _ _ => rfl
  exact
    { toFun := fun ⟨σ, hσ⟩ i =>
        { toFun := fun ⟨j, hj⟩ => ⟨σ₀.symm (σ j), by
            have h1 : w (σ j) = u j := congrFun hσ j
            have h2 : w (σ₀ (σ₀.symm (σ j))) = u (σ₀.symm (σ j)) := congrFun hσ₀ _
            rw [Equiv.apply_symm_apply] at h2
            rw [← h2, h1, hj]⟩
          invFun := fun ⟨j, hj⟩ => ⟨σ.symm (σ₀ j), by
            have h1 : w (σ (σ.symm (σ₀ j))) = u (σ.symm (σ₀ j)) := congrFun hσ _
            rw [Equiv.apply_symm_apply] at h1
            have h2 : w (σ₀ j) = u j := congrFun hσ₀ j
            rw [← h1, h2, hj]⟩
          left_inv := fun ⟨j, hj⟩ => Subtype.ext (by simp)
          right_inv := fun ⟨j, hj⟩ => Subtype.ext (by simp) }
      invFun := fun π =>
        ⟨mkPerm π,
          funext fun j => by
            rw [Function.comp_apply, hmkPerm_apply]
            have h1 := congrFun hσ₀ (π (u j) ⟨j, rfl⟩).1
            dsimp only [Function.comp_apply] at h1
            rw [h1]
            exact (π (u j) ⟨j, rfl⟩).2⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        refine Subtype.ext (Equiv.ext fun j => ?_)
        dsimp only
        rw [hmkPerm_apply]
        simp
      right_inv := fun π => by
        ext i ⟨j, hj⟩
        dsimp only [Equiv.coe_fn_mk, Subtype.mk.injEq]
        rw [hmkPerm_apply, Equiv.symm_apply_apply]
        have hpt : ∀ (i₁ i₂ : Fin n) (h : i₁ = i₂) (hj₁ : u j = i₁) (hj₂ : u j = i₂),
            (π i₁ ⟨j, hj₁⟩).1 = (π i₂ ⟨j, hj₂⟩).1 := by
          rintro i₁ _ rfl hj₁ hj₂; rfl
        exact congrArg Fin.val (hpt (u j) i hj rfl hj) }

private theorem card_fiberPerm_eq_monomFact {n d : Nat} (w u : Fin d → Fin n)
    (hwu : wordToMonom u = wordToMonom w) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => w ∘ σ = u).card = monomFact (wordToMonom w) := by
  classical
  have h1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => w ∘ σ = u).card =
      Fintype.card { σ : Equiv.Perm (Fin d) // w ∘ σ = u } := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr (fiberPermEquiv hwu), Fintype.card_pi]
  unfold monomFact
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_perm, Fintype.card_subtype]
  congr 1
  rw [← hwu, wordToMonom, Finsupp.finsetSum_apply, Finset.card_filter]
  simp only [Finsupp.single_apply, eq_comm]

/-- **Lemma 2 (Fraction-Free Form over `[CommRing R]`):**
For any degree-`d` product `∏ j, L_j` of homogeneous linear forms over `[CommRing R]` and any
tuple `w : Fin d → Fin n`,
`m! * [m](∏ j, L_j) = ∑_{σ ∈ S_d} ∏ j, L_{σ(j)}(w_j)` where `m = wordToMonom w`. -/
theorem lemma2_fractionFree_symm_coeff_eq {R : Type} [CommRing R] {n d : Nat}
    (L : Fin d → Fin n → R) (w : Fin d → Fin n) :
    (monomFact (wordToMonom w) : R) *
        (∏ j : Fin d, homogLFToMvPoly (L j)).coeff (wordToMonom w) =
      ∑ σ : Equiv.Perm (Fin d), ∏ j : Fin d, L (σ j) (w j) := by
  classical
  have hprod : (∏ j : Fin d, homogLFToMvPoly (L j)) =
      ∑ u : Fin d → Fin n, MvPolynomial.monomial (wordToMonom u) (∏ j : Fin d, L j (u j)) := by
    unfold homogLFToMvPoly
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmul : (∏ j : Fin d, MvPolynomial.C (L j (u j)) * MvPolynomial.X (u j)) =
        (∏ j : Fin d, MvPolynomial.C (L j (u j))) * (∏ j : Fin d, MvPolynomial.X (u j)) :=
      Finset.prod_mul_distrib
    rw [hmul]
    have hc : (∏ j : Fin d, (MvPolynomial.C (L j (u j)) : MvPolynomial (Fin n) R)) =
        MvPolynomial.C (∏ j : Fin d, L j (u j)) :=
      (map_prod (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) _ _).symm
    have hx : (∏ j : Fin d, (MvPolynomial.X (u j) : MvPolynomial (Fin n) R)) =
        MvPolynomial.monomial (wordToMonom u) 1 := by
      unfold wordToMonom
      induction (Finset.univ : Finset (Fin d)) using Finset.induction with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hc, hx, MvPolynomial.C_mul_monomial, mul_one]
  rw [hprod, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hrhs : (∑ σ : Equiv.Perm (Fin d), ∏ j : Fin d, L (σ j) (w j)) =
      ∑ σ : Equiv.Perm (Fin d), ∏ j : Fin d, L j (w (σ j)) := by
    refine Finset.sum_bij (fun σ _ => σ⁻¹) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => inv_injective h)
      (fun σ _ => ⟨σ⁻¹, Finset.mem_univ _, inv_inv σ⟩)
      (fun σ _ => ?_)
    refine Finset.prod_bij (fun j _ => σ j) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => σ.injective h)
      (fun k _ => ⟨σ⁻¹ k, Finset.mem_univ _, σ.apply_symm_apply k⟩)
      (fun j _ => congrArg (L (σ j)) (congrArg w (σ.symm_apply_apply j).symm))
  rw [hrhs]
  have hgroup : (∑ σ : Equiv.Perm (Fin d), ∏ j : Fin d, L j (w (σ j))) =
      ∑ u : Fin d → Fin n,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => w ∘ σ = u),
          ∏ j : Fin d, L j (u j) := by
    have hpart : (∑ σ : Equiv.Perm (Fin d), ∏ j : Fin d, L j (w (σ j))) =
        ∑ u : Fin d → Fin n,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => w ∘ σ = u),
            ∏ j : Fin d, L j (w (σ j)) := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin d))) (fun σ => w ∘ σ)]
    rw [hpart]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun σ hσ => ?_
    have hwu : w ∘ σ = u := (Finset.mem_filter.mp hσ).2
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← congrFun hwu j]; rfl
  rw [hgroup]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hwu : wordToMonom u = wordToMonom w
  · simp only [hwu, ↓reduceIte, Finset.sum_const, nsmul_eq_mul,
      card_fiberPerm_eq_monomFact w u hwu]
  · simp only [hwu, ↓reduceIte, mul_zero]
    have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => w ∘ σ = u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ heq
      apply hwu
      rw [← heq]
      unfold wordToMonom
      refine Finset.sum_bij (fun j _ => σ j) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => σ.injective h)
        (fun k _ => ⟨σ⁻¹ k, Finset.mem_univ _, σ.apply_symm_apply k⟩)
        (fun _ _ => rfl)
    simp [hemp]

/-- Classical field-division form of `Lemma 2` whenever `(m! : F) ≠ 0`. -/
theorem lemma2_field_coeff_eq {F : Type} [Field F] {n d : Nat}
    (L : Fin d → Fin n → F) (w : Fin d → Fin n)
    (hm : (monomFact (wordToMonom w) : F) ≠ 0) :
    (∏ j : Fin d, homogLFToMvPoly (L j)).coeff (wordToMonom w) =
      (monomFact (wordToMonom w) : F)⁻¹ *
        ∑ σ : Equiv.Perm (Fin d), ∏ j : Fin d, L (σ j) (w j) := by
  rw [← lemma2_fractionFree_symm_coeff_eq L w, inv_mul_cancel_left₀ hm]

/-! ## Section 4: Scaled Hadamard Product & Bilinear Permanent Identity (`Lemmas 3–5`) -/

/-- Scaled Hadamard product `f ∘_s g = ∑_m (m! * [m]f * [m]g) · m` over any `[CommSemiring R]`. -/
noncomputable def scaledHadamard {R : Type} [CommSemiring R] {n : Nat}
    (f g : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ m ∈ f.support ∩ g.support,
    MvPolynomial.monomial m ((monomFact m : R) * f.coeff m * g.coeff m)

/-- Exact monomial coefficient formula for `scaledHadamard f g`. -/
@[simp] theorem coeff_scaledHadamard {R : Type} [CommSemiring R] {n : Nat}
    (f g : MvPolynomial (Fin n) R) (m : Fin n →₀ Nat) :
    (scaledHadamard f g).coeff m = (monomFact m : R) * f.coeff m * g.coeff m := by
  unfold scaledHadamard
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ f.support ∩ g.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [MvPolynomial.coeff_monomial, hkm]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · simp only [Finset.mem_inter, MvPolynomial.mem_support_iff, not_and] at hm
      by_cases hf : f.coeff m = 0
      · simp [hf]
      · have hg : g.coeff m = 0 := by
          by_contra hnz
          exact hm hf hnz
        simp [hg]
    · intro k hk
      have hkm : k ≠ m := fun h => hm (h ▸ hk)
      simp [MvPolynomial.coeff_monomial, hkm]

/-- Left additivity of `scaledHadamard`. -/
theorem scaledHadamard_add_left {R : Type} [CommSemiring R] {n : Nat}
    (f₁ f₂ g : MvPolynomial (Fin n) R) :
    scaledHadamard (f₁ + f₂) g = scaledHadamard f₁ g + scaledHadamard f₂ g := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_scaledHadamard]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp only [coeff_scaledHadamard]
  ring

/-- Right additivity of `scaledHadamard`. -/
theorem scaledHadamard_add_right {R : Type} [CommSemiring R] {n : Nat}
    (f g₁ g₂ : MvPolynomial (Fin n) R) :
    scaledHadamard f (g₁ + g₂) = scaledHadamard f g₁ + scaledHadamard f g₂ := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_scaledHadamard]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp only [coeff_scaledHadamard]
  ring

/-- Left `C c` scaling of `scaledHadamard`. -/
theorem scaledHadamard_C_mul_left {R : Type} [CommSemiring R] {n : Nat}
    (c : R) (f g : MvPolynomial (Fin n) R) :
    scaledHadamard (MvPolynomial.C c * f) g = MvPolynomial.C c * scaledHadamard f g := by
  ext m
  simp only [coeff_scaledHadamard, MvPolynomial.coeff_C_mul]
  ring

/-- Right `C c` scaling of `scaledHadamard`. -/
theorem scaledHadamard_C_mul_right {R : Type} [CommSemiring R] {n : Nat}
    (c : R) (f g : MvPolynomial (Fin n) R) :
    scaledHadamard f (MvPolynomial.C c * g) = MvPolynomial.C c * scaledHadamard f g := by
  ext m
  simp only [coeff_scaledHadamard, MvPolynomial.coeff_C_mul]
  ring

/-- Coordinatewise Hadamard product of two homogeneous linear forms. -/
def hadamardLF {R : Type} [Mul R] {n : Nat} (L₁ L₂ : Fin n → R) : Fin n → R :=
  fun i => L₁ i * L₂ i

/-- Sum of homogeneous linear forms. -/
def sumHomogLF {R : Type} [CommSemiring R] {n d : Nat} (S : Finset (Fin d))
    (L : Fin d → Fin n → R) : Fin n → R :=
  fun i => ∑ j ∈ S, L j i

/-- `homogLFToMvPoly` distributes over `sumHomogLF`. -/
@[simp] theorem homogLFToMvPoly_sumHomogLF {R : Type} [CommSemiring R] {n d : Nat}
    (S : Finset (Fin d)) (L : Fin d → Fin n → R) :
    homogLFToMvPoly (sumHomogLF S L) = ∑ j ∈ S, homogLFToMvPoly (L j) := by
  unfold homogLFToMvPoly sumHomogLF
  simp_rw [map_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Coefficient of any monomial `m` in a product of `d` homogeneous linear forms vanishes unless
`∑ i, m i = d`. -/
theorem coeff_prod_homogLF_eq_zero_of_sum_ne {R : Type} [CommSemiring R] {n d : Nat}
    (L : Fin d → Fin n → R) (m : Fin n →₀ Nat)
    (hm : (∑ i : Fin n, m i) ≠ d) :
    (∏ j : Fin d, homogLFToMvPoly (L j)).coeff m = 0 := by
  have hhom : IsHomogDeg d (∏ j : Fin d, homogLFToMvPoly (L j)) := by
    simpa using isHomogDeg_prod_one Finset.univ
      (fun j : Fin d => homogLFToMvPoly (L j))
      (fun j _ => homogLFToMvPoly_isHomogDeg _)
  by_contra hne
  exact hm (hhom m (MvPolynomial.mem_support_iff.mpr hne))

/-- **Lemma 3 (Fraction-Free Bilinear Permanent Identity over `[CommRing R]`):**
For any two `d`-fold products of homogeneous linear forms `L₁, L₂ : Fin d → Fin n → R`,
`(∏ i, L₁ i) ∘_s (∏ j, L₂ j) = ∑_{σ ∈ S_d} ∏ i, (L₁ i ∘_s L₂ (σ i))`. -/
theorem lemma3_scaledHadamard_prod_perm {R : Type} [CommRing R] {n d : Nat}
    (L₁ L₂ : Fin d → Fin n → R) :
    scaledHadamard (∏ i : Fin d, homogLFToMvPoly (L₁ i))
      (∏ j : Fin d, homogLFToMvPoly (L₂ j)) =
      ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, homogLFToMvPoly (hadamardLF (L₁ i) (L₂ (σ i))) := by
  classical
  ext m
  rw [coeff_scaledHadamard, MvPolynomial.coeff_sum]
  by_cases hdeg : (∑ i : Fin n, m i) = d
  · obtain ⟨w, rfl⟩ := exists_word_of_degree_eq m hdeg
    have hexpand : ∀ L : Fin d → Fin n → R,
        (∏ j : Fin d, homogLFToMvPoly (L j)).coeff (wordToMonom w) =
          ∑ u : Fin d → Fin n,
            if wordToMonom u = wordToMonom w then ∏ j : Fin d, L j (u j) else 0 := fun L => by
      unfold homogLFToMvPoly
      rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hmul : (∏ j : Fin d, MvPolynomial.C (L j (u j)) * MvPolynomial.X (u j)) =
          MvPolynomial.monomial (wordToMonom u) (∏ j : Fin d, L j (u j)) := by
        rw [Finset.prod_mul_distrib, ← map_prod (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) _ _]
        have hx : (∏ j : Fin d, (MvPolynomial.X (u j) : MvPolynomial (Fin n) R)) =
            MvPolynomial.monomial (wordToMonom u) 1 := by
          unfold wordToMonom
          induction (Finset.univ : Finset (Fin d)) using Finset.induction with
          | empty => simp [MvPolynomial.monomial_zero']
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X,
                MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hx, MvPolynomial.C_mul_monomial, mul_one]
      rw [hmul, MvPolynomial.coeff_monomial]
    have hcoeff1 := hexpand L₁
    have hrhs_exp : (∑ σ : Equiv.Perm (Fin d),
        (∏ i : Fin d, homogLFToMvPoly (hadamardLF (L₁ i) (L₂ (σ i)))).coeff (wordToMonom w)) =
        ∑ σ : Equiv.Perm (Fin d), ∑ u : Fin d → Fin n,
          if wordToMonom u = wordToMonom w then ∏ i : Fin d, L₁ i (u i) * L₂ (σ i) (u i) else 0 :=
      Finset.sum_congr rfl fun σ _ => hexpand (fun i => hadamardLF (L₁ i) (L₂ (σ i)))
    rw [hrhs_exp, Finset.sum_comm]
    have hinner : ∀ u : Fin d → Fin n,
        (∑ σ : Equiv.Perm (Fin d),
          if wordToMonom u = wordToMonom w then ∏ i : Fin d, L₁ i (u i) * L₂ (σ i) (u i) else 0) =
        if wordToMonom u = wordToMonom w then
          (∏ i : Fin d, L₁ i (u i)) *
            ((monomFact (wordToMonom w) : R) * (∏ j : Fin d, homogLFToMvPoly (L₂ j)).coeff (wordToMonom w))
        else 0 := fun u => by
      split_ifs with hwu
      · simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
        congr 1
        rw [← hwu, lemma2_fractionFree_symm_coeff_eq L₂ u]
      · simp
    rw [Finset.sum_congr rfl fun u _ => hinner u, hcoeff1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  · rw [coeff_prod_homogLF_eq_zero_of_sum_ne L₁ m hdeg, mul_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun σ _ => ?_
    exact coeff_prod_homogLF_eq_zero_of_sum_ne _ m hdeg

private theorem finset_sum_toList_eq {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  calc (s.toList.map f).sum
      = (↑(s.toList.map f) : Multiset M).sum := by simp
    _ = ((↑s.toList : Multiset α).map f).sum := by simp
    _ = (s.1.map f).sum := by rw [s.coe_toList]
    _ = s.sum f := rfl

/-- **Lemma 4 (Ryser Depth-3 Circuit for `G₁ ∘_s G₂`):**
Given two `HomogDepth3Gate R n d` gates, constructs an explicit `HomogDepth3SPS R n d` circuit
of top fan-in `2 ^ d` computing `scaledHadamard G₁.toMvPoly G₂.toMvPoly`. -/
noncomputable def ryserScaledHadamardGate {R : Type} [CommRing R] {n d : Nat}
    (G₁ G₂ : HomogDepth3Gate R n d) : HomogDepth3SPS R n d where
  gates := (Finset.univ : Finset (Finset (Fin d))).toList.map fun S =>
    { coeff := (-1 : R) ^ (d - S.card) * (G₁.coeff * G₂.coeff)
      factors := fun i => sumHomogLF S (fun j => hadamardLF (G₁.factors i) (G₂.factors j)) }

/-- Correctness and `2 ^ d` size bound of `ryserScaledHadamardGate`. -/
theorem ryserScaledHadamardGate_spec {R : Type} [CommRing R] {n d : Nat}
    (G₁ G₂ : HomogDepth3Gate R n d) :
    (ryserScaledHadamardGate G₁ G₂).size = 2 ^ d ∧
    (ryserScaledHadamardGate G₁ G₂).toMvPoly = scaledHadamard G₁.toMvPoly G₂.toMvPoly := by
  classical
  constructor
  · simp [ryserScaledHadamardGate, HomogDepth3SPS.size]
  · unfold ryserScaledHadamardGate HomogDepth3SPS.toMvPoly
    rw [List.map_map, finset_sum_toList_eq]
    simp only [Function.comp_apply, HomogDepth3Gate.toMvPoly, map_mul, homogLFToMvPoly_sumHomogLF]
    have hpull : (∑ S : Finset (Fin d),
        MvPolynomial.C ((-1 : R) ^ (d - S.card)) * (MvPolynomial.C G₁.coeff * MvPolynomial.C G₂.coeff) *
          ∏ i : Fin d, ∑ j ∈ S, homogLFToMvPoly (hadamardLF (G₁.factors i) (G₂.factors j))) =
        MvPolynomial.C (G₁.coeff * G₂.coeff) *
          ∑ S : Finset (Fin d), ((-1 : MvPolynomial (Fin n) R) ^ (d - S.card) *
            ∏ i : Fin d, ∑ j ∈ S, homogLFToMvPoly (hadamardLF (G₁.factors i) (G₂.factors j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hm1 : MvPolynomial.C ((-1 : R) ^ (d - S.card)) =
          (-1 : MvPolynomial (Fin n) R) ^ (d - S.card) := by
        simp [map_pow]
      rw [hm1, map_mul]
      ring
    rw [hpull, ← lemma1_comm_ryser_eq (fun i j => homogLFToMvPoly (hadamardLF (G₁.factors i) (G₂.factors j)))]
    rw [← lemma3_scaledHadamard_prod_perm G₁.factors G₂.factors]
    simp only [scaledHadamard_C_mul_left, scaledHadamard_C_mul_right, map_mul]
    ring

/-- **Lemma 5 (Ryser Depth-3 Circuit for `C₁ ∘_s C₂`):**
Given `C₁, C₂ : HomogDepth3SPS R n d`, constructs an explicit `HomogDepth3SPS R n d` circuit
of top fan-in `C₁.size * C₂.size * 2 ^ d` computing `scaledHadamard C₁.toMvPoly C₂.toMvPoly`. -/
noncomputable def ryserScaledHadamardCircuit {R : Type} [CommRing R] {n d : Nat}
    (C₁ C₂ : HomogDepth3SPS R n d) : HomogDepth3SPS R n d where
  gates := C₁.gates.flatMap fun G₁ =>
    C₂.gates.flatMap fun G₂ =>
      (ryserScaledHadamardGate G₁ G₂).gates

private theorem ryserGateList_toMvPoly {R : Type} [CommRing R] {n d : Nat}
    (G₁ : HomogDepth3Gate R n d) (gs₂ : List (HomogDepth3Gate R n d)) :
    ((gs₂.flatMap fun G₂ => (ryserScaledHadamardGate G₁ G₂).gates).map
        HomogDepth3Gate.toMvPoly).sum =
      scaledHadamard G₁.toMvPoly (gs₂.map HomogDepth3Gate.toMvPoly).sum := by
  induction gs₂ with
  | nil => simp [scaledHadamard]
  | cons G₂ tl₂ ih₂ =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons] at ih₂ ⊢
      change (ryserScaledHadamardGate G₁ G₂).toMvPoly + _ = _
      rw [ih₂, (ryserScaledHadamardGate_spec G₁ G₂).2, scaledHadamard_add_right]

private theorem ryserCircuit_toMvPoly {R : Type} [CommRing R] {n d : Nat}
    (gs₁ : List (HomogDepth3Gate R n d)) (C₂ : HomogDepth3SPS R n d) :
    (ryserScaledHadamardCircuit ⟨gs₁⟩ C₂).toMvPoly =
      scaledHadamard ({ gates := gs₁ } : HomogDepth3SPS R n d).toMvPoly C₂.toMvPoly := by
  induction gs₁ with
  | nil =>
      simp [ryserScaledHadamardCircuit, HomogDepth3SPS.toMvPoly, scaledHadamard]
  | cons G₁ tl₁ ih =>
      simp only [ryserScaledHadamardCircuit, List.flatMap_cons, HomogDepth3SPS.toMvPoly,
        List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
      rw [ryserGateList_toMvPoly G₁ C₂.gates, ih, scaledHadamard_add_left]

/-- Exact size `C₁.size * C₂.size * 2 ^ d` and polynomial identity for `ryserScaledHadamardCircuit`. -/
theorem ryserScaledHadamardCircuit_spec {R : Type} [CommRing R] {n d : Nat}
    (C₁ C₂ : HomogDepth3SPS R n d) :
    (ryserScaledHadamardCircuit C₁ C₂).size = C₁.size * C₂.size * 2 ^ d ∧
    (ryserScaledHadamardCircuit C₁ C₂).toMvPoly = scaledHadamard C₁.toMvPoly C₂.toMvPoly := by
  have hflat_len : ∀ {α β : Type} (l : List α) (f : α → List β) (k : Nat),
      (∀ x ∈ l, (f x).length = k) → (l.flatMap f).length = l.length * k := by
    intro α β l f k hk
    induction l with
    | nil => simp
    | cons a tl ih =>
        rw [List.flatMap_cons, List.length_append, hk a List.mem_cons_self,
          ih (fun x hx => hk x (List.mem_cons_of_mem a hx)), List.length_cons]
        ring
  have hsize : (ryserScaledHadamardCircuit C₁ C₂).size = C₁.size * C₂.size * 2 ^ d := by
    unfold ryserScaledHadamardCircuit HomogDepth3SPS.size
    rw [hflat_len C₁.gates _ (C₂.gates.length * 2 ^ d)]
    · ring
    · intro G₁ _
      exact hflat_len C₂.gates _ (2 ^ d) fun G₂ _ => (ryserScaledHadamardGate_spec G₁ G₂).1
  refine ⟨hsize, ?_⟩
  rcases C₁ with ⟨gs₁⟩
  exact ryserCircuit_toMvPoly gs₁ C₂

/-! ## Section 5: Computable `ℚ` & Gaussian Rational `ℚ(i)` PIT (`Theorem 1`) -/

/-- Explicit Gaussian rational `re + im * i` (`ℚ(i)`) with exact computable field arithmetic. -/
@[ext] structure GaussRat where
  -- Real part in `ℚ`.
  re : ℚ
  -- Imaginary part in `ℚ`.
  im : ℚ
  deriving DecidableEq, Repr

namespace GaussRat

/-- Zero Gaussian rational `0 + 0i`. -/
def zero : GaussRat := ⟨0, 0⟩
/-- Unit Gaussian rational `1 + 0i`. -/
def one : GaussRat := ⟨1, 0⟩
/-- Addition of Gaussian rationals. -/
def add (a b : GaussRat) : GaussRat := ⟨a.re + b.re, a.im + b.im⟩
/-- Negation of Gaussian rationals. -/
def neg (a : GaussRat) : GaussRat := ⟨-a.re, -a.im⟩
/-- Multiplication of Gaussian rationals. -/
def mul (a b : GaussRat) : GaussRat := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
/-- Squared Euclidean norm `re² + im²` in `ℚ`. -/
def normSq (a : GaussRat) : ℚ := a.re * a.re + a.im * a.im
/-- Multiplicative inverse of a Gaussian rational (`0⁻¹ = 0`). -/
def inv (a : GaussRat) : GaussRat :=
  let d := a.normSq
  ⟨a.re / d, -a.im / d⟩

instance : Zero GaussRat := ⟨zero⟩
instance : One GaussRat := ⟨one⟩
instance : Add GaussRat := ⟨add⟩
instance : Neg GaussRat := ⟨neg⟩
instance : Mul GaussRat := ⟨mul⟩
instance : Inv GaussRat := ⟨inv⟩

@[simp] private theorem zero_re : (0 : GaussRat).re = 0 := rfl
@[simp] private theorem zero_im : (0 : GaussRat).im = 0 := rfl
@[simp] private theorem one_re : (1 : GaussRat).re = 1 := rfl
@[simp] private theorem one_im : (1 : GaussRat).im = 0 := rfl
@[simp] private theorem add_re (a b : GaussRat) : (a + b).re = a.re + b.re := rfl
@[simp] private theorem add_im (a b : GaussRat) : (a + b).im = a.im + b.im := rfl
@[simp] private theorem neg_re (a : GaussRat) : (-a).re = -a.re := rfl
@[simp] private theorem neg_im (a : GaussRat) : (-a).im = -a.im := rfl
@[simp] private theorem mul_re (a b : GaussRat) :
    (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] private theorem mul_im (a b : GaussRat) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] private theorem inv_re (a : GaussRat) : a⁻¹.re = a.re / a.normSq := rfl
@[simp] private theorem inv_im (a : GaussRat) : a⁻¹.im = -a.im / a.normSq := rfl

instance : CommRing GaussRat where
  add := add
  add_assoc := fun a b c => by ext <;> dsimp [add] <;> ring
  zero := zero
  zero_add := fun a => by ext <;> dsimp [add, zero] <;> ring
  add_zero := fun a => by ext <;> dsimp [add, zero] <;> ring
  nsmul := nsmulRec
  neg := neg
  zsmul := zsmulRec
  neg_add_cancel := fun a => by ext <;> dsimp [add, neg, zero] <;> ring
  add_comm := fun a b => by ext <;> dsimp [add] <;> ring
  mul := mul
  mul_assoc := fun a b c => by ext <;> dsimp [mul] <;> ring
  one := one
  one_mul := fun a => by ext <;> dsimp [mul, one] <;> ring
  mul_one := fun a => by ext <;> dsimp [mul, one] <;> ring
  zero_mul := fun a => by ext <;> dsimp [mul, zero] <;> ring
  mul_zero := fun a => by ext <;> dsimp [mul, zero] <;> ring
  left_distrib := fun a b c => by ext <;> dsimp [add, mul] <;> ring
  right_distrib := fun a b c => by ext <;> dsimp [add, mul] <;> ring
  mul_comm := fun a b => by ext <;> dsimp [mul] <;> ring

/-- Complex conjugation ring homomorphism `a + bi ↦ a - bi` on `GaussRat`. -/
def conj : GaussRat →+* GaussRat where
  toFun a := ⟨a.re, -a.im⟩
  map_one' := by
    ext
    · rfl
    · change -(0 : ℚ) = 0; ring
  map_mul' a b := by
    ext
    · change a.re * b.re - a.im * b.im = a.re * b.re - (-a.im) * (-b.im)
      ring
    · change -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re
      ring
  map_zero' := by
    ext
    · rfl
    · change -(0 : ℚ) = 0; ring
  map_add' a b := by
    ext
    · change a.re + b.re = a.re + b.re; rfl
    · change -(a.im + b.im) = -a.im + -b.im; ring

/-- `a * conj a = ⟨a.normSq, 0⟩`. -/
theorem mul_conj (a : GaussRat) : a * conj a = ⟨a.normSq, 0⟩ := by
  ext
  · change a.re * a.re - a.im * (-a.im) = a.re * a.re + a.im * a.im
    ring
  · change a.re * (-a.im) + a.im * a.re = 0
    ring

/-- `a.normSq = 0 ↔ a = 0` in `GaussRat`. -/
theorem normSq_eq_zero_iff (a : GaussRat) : a.normSq = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hre : a.re * a.re = 0 := by
      have h1 : 0 ≤ a.re * a.re := mul_self_nonneg a.re
      have h2 : 0 ≤ a.im * a.im := mul_self_nonneg a.im
      change a.re * a.re + a.im * a.im = 0 at h
      linarith
    have him : a.im * a.im = 0 := by
      have h1 : 0 ≤ a.re * a.re := mul_self_nonneg a.re
      have h2 : 0 ≤ a.im * a.im := mul_self_nonneg a.im
      change a.re * a.re + a.im * a.im = 0 at h
      linarith
    ext
    · exact mul_self_eq_zero.mp hre
    · exact mul_self_eq_zero.mp him
  · intro h; subst h; simp [normSq]

/-- Nonnegativity of `GaussRat.normSq`. -/
theorem normSq_nonneg (a : GaussRat) : 0 ≤ a.normSq :=
  add_nonneg (mul_self_nonneg a.re) (mul_self_nonneg a.im)

instance : Field GaussRat where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a ha := by
    have hd : a.normSq ≠ 0 := fun h => ha ((normSq_eq_zero_iff a).mp h)
    ext
    · change a.re * (a.re / a.normSq) - a.im * (-a.im / a.normSq) = 1
      have hmul : a.re * (a.re / a.normSq) - a.im * (-a.im / a.normSq) =
          (a.re * a.re + a.im * a.im) / a.normSq := by ring
      rw [hmul]
      exact div_self hd
    · change a.re * (-a.im / a.normSq) + a.im * (a.re / a.normSq) = 0
      ring
  inv_zero := by
    ext
    · change (0 : ℚ) / normSq 0 = 0; simp
    · change -(0 : ℚ) / normSq 0 = 0; simp
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

end GaussRat

private theorem eval_monomial_ones {R : Type} [CommSemiring R] {n : Nat}
    (m : Fin n →₀ Nat) (c : R) :
    MvPolynomial.eval (fun _ => (1 : R)) (MvPolynomial.monomial m c) = c := by
  simp only [MvPolynomial.eval_monomial]
  have hp : m.prod (fun _ e => (1 : R) ^ e) = 1 :=
    Finset.prod_eq_one fun _ _ => one_pow _
  rw [hp, mul_one]

/-- Evaluate a polynomial `P : MvPolynomial (Fin n) R` at the all-ones point `(1, …, 1)`. -/
noncomputable def evalOnes {R : Type} [CommSemiring R] {n : Nat}
    (P : MvPolynomial (Fin n) R) : R :=
  MvPolynomial.eval (fun _ => (1 : R)) P

/-- Evaluating `scaledHadamard f f` at `(1, …, 1)` over `ℚ` yields `0` iff `f = 0`. -/
theorem evalOnes_scaledHadamard_self_rat_eq_zero_iff {n : Nat} (f : MvPolynomial (Fin n) ℚ) :
    evalOnes (scaledHadamard f f) = 0 ↔ f = 0 := by
  have heval : evalOnes (scaledHadamard f f) =
      ∑ m ∈ f.support, (monomFact m : ℚ) * (f.coeff m * f.coeff m) := by
    unfold evalOnes scaledHadamard
    rw [map_sum]
    have hinter : f.support ∩ f.support = f.support := Finset.inter_self _
    rw [hinter]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eval_monomial_ones, mul_assoc]
  rw [heval]
  constructor
  · intro hsum
    have hnonneg : ∀ m ∈ f.support, 0 ≤ (monomFact m : ℚ) * (f.coeff m * f.coeff m) := fun m _ =>
      mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    apply MvPolynomial.ext
    intro m
    change f.coeff m = 0
    by_cases hm : m ∈ f.support
    · have hterm := hall m hm
      have hpos : (0 : ℚ) < (monomFact m : ℚ) := Nat.cast_pos.mpr (monomFact_pos m)
      have hsq : f.coeff m * f.coeff m = 0 := (mul_eq_zero.mp hterm).resolve_left hpos.ne'
      exact mul_self_eq_zero.mp hsq
    · exact MvPolynomial.notMem_support_iff.mp hm
  · intro hf; subst hf; simp

/-- Evaluating `scaledHadamard f (MvPolynomial.map GaussRat.conj f)` at `(1, …, 1)` vanishes
if and only if `f = 0`. -/
theorem evalOnes_scaledHadamard_conj_gaussRat_eq_zero_iff {n : Nat}
    (f : MvPolynomial (Fin n) GaussRat) :
    evalOnes (scaledHadamard f (MvPolynomial.map GaussRat.conj f)) = 0 ↔ f = 0 := by
  have hsupp : (MvPolynomial.map GaussRat.conj f).support = f.support := by
    ext m
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    constructor
    · intro h hm; apply h; rw [hm, map_zero]
    · intro h hm; apply h
      have hre : (f.coeff m).re = 0 := by
        simpa [GaussRat.conj] using congrArg GaussRat.re hm
      have him : (f.coeff m).im = 0 := by
        have := congrArg GaussRat.im hm
        change -(f.coeff m).im = 0 at this
        linarith
      exact GaussRat.ext hre him
  have heval : evalOnes (scaledHadamard f (MvPolynomial.map GaussRat.conj f)) =
      ⟨∑ m ∈ f.support, (monomFact m : ℚ) * (f.coeff m).normSq, 0⟩ := by
    unfold evalOnes scaledHadamard
    rw [map_sum, hsupp, Finset.inter_self]
    have hterm : ∀ m : Fin n →₀ Nat,
        (MvPolynomial.eval (fun _ => (1 : GaussRat)))
          (MvPolynomial.monomial m
            ((monomFact m : GaussRat) * f.coeff m *
              (MvPolynomial.map GaussRat.conj f).coeff m)) =
        ⟨(monomFact m : ℚ) * (f.coeff m).normSq, 0⟩ := fun m => by
      rw [eval_monomial_ones, MvPolynomial.coeff_map, mul_assoc, GaussRat.mul_conj]
      have hcast : ∀ k : Nat, (k : GaussRat) = ⟨(k : ℚ), 0⟩ := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
            simp only [Nat.cast_succ, ih]
            ext <;> simp
      rw [hcast (monomFact m)]
      ext
      · change (monomFact m : ℚ) * (f.coeff m).normSq - 0 * 0 = _
        ring
      · change (monomFact m : ℚ) * 0 + 0 * (f.coeff m).normSq = 0
        ring
    simp_rw [hterm]
    clear hsupp
    induction f.support using Finset.induction with
    | empty => rfl
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        ext <;> simp
  rw [heval]
  constructor
  · intro hpair
    have hsum : (∑ m ∈ f.support, (monomFact m : ℚ) * (f.coeff m).normSq) = 0 :=
      congrArg GaussRat.re hpair
    have hnonneg : ∀ m ∈ f.support, 0 ≤ (monomFact m : ℚ) * (f.coeff m).normSq := fun m _ =>
      mul_nonneg (Nat.cast_nonneg _) (GaussRat.normSq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    apply MvPolynomial.ext
    intro m
    change f.coeff m = 0
    by_cases hm : m ∈ f.support
    · have hterm := hall m hm
      have hpos : (0 : ℚ) < (monomFact m : ℚ) := Nat.cast_pos.mpr (monomFact_pos m)
      have hns : (f.coeff m).normSq = 0 := (mul_eq_zero.mp hterm).resolve_left hpos.ne'
      exact (GaussRat.normSq_eq_zero_iff (f.coeff m)).mp hns
    · exact MvPolynomial.notMem_support_iff.mp hm
  · intro hf; subst hf; rfl

/-- Direct computable evaluation of `(G₁ ∘_s G₂)(1, …, 1)` over `[CommRing R]` via Ryser's
formula without allocating intermediate polynomials. -/
def ryserGateEvalOnes {R : Type} [CommRing R] {n d : Nat}
    (G₁ G₂ : HomogDepth3Gate R n d) : R :=
  let dotLF : Fin d → Fin d → R := fun i j =>
    ∑ k : Fin n, G₁.factors i k * G₂.factors j k
  let base : R := ∑ S : Finset (Fin d),
    (-1 : R) ^ (d - S.card) * ∏ i : Fin d, ∑ j ∈ S, dotLF i j
  G₁.coeff * G₂.coeff * base

/-- `ryserGateEvalOnes G₁ G₂` equals `evalOnes (scaledHadamard G₁.toMvPoly G₂.toMvPoly)`. -/
theorem ryserGateEvalOnes_eq {R : Type} [CommRing R] {n d : Nat}
    (G₁ G₂ : HomogDepth3Gate R n d) :
    ryserGateEvalOnes G₁ G₂ = evalOnes (scaledHadamard G₁.toMvPoly G₂.toMvPoly) := by
  classical
  rw [← (ryserScaledHadamardGate_spec G₁ G₂).2]
  unfold ryserScaledHadamardGate evalOnes HomogDepth3SPS.toMvPoly
  rw [List.map_map, finset_sum_toList_eq, map_sum]
  unfold ryserGateEvalOnes
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Function.comp_apply, HomogDepth3Gate.toMvPoly, map_mul, map_prod,
    MvPolynomial.eval_C]
  have hfac : ∀ i : Fin d,
      (MvPolynomial.eval (fun _ => (1 : R)))
        (homogLFToMvPoly (sumHomogLF S (fun j => hadamardLF (G₁.factors i) (G₂.factors j)))) =
      ∑ j ∈ S, ∑ k : Fin n, G₁.factors i k * G₂.factors j k := fun i => by
    simp only [homogLFToMvPoly, sumHomogLF, hadamardLF, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one]
    exact Finset.sum_comm
  simp_rw [hfac]
  ring

/-- Direct computable evaluation of `(C₁ ∘_s C₂)(1, …, 1)` over `[CommRing R]`. -/
def ryserCircuitEvalOnes {R : Type} [CommRing R] {n d : Nat}
    (C₁ C₂ : HomogDepth3SPS R n d) : R :=
  (C₁.gates.map fun G₁ => (C₂.gates.map fun G₂ => ryserGateEvalOnes G₁ G₂).sum).sum

private theorem ryserGateListEvalOnes_eq {R : Type} [CommRing R] {n d : Nat}
    (G₁ : HomogDepth3Gate R n d) (gs₂ : List (HomogDepth3Gate R n d)) :
    (gs₂.map fun G₂ => ryserGateEvalOnes G₁ G₂).sum =
      evalOnes (scaledHadamard G₁.toMvPoly (gs₂.map HomogDepth3Gate.toMvPoly).sum) := by
  induction gs₂ with
  | nil => simp [scaledHadamard, evalOnes]
  | cons G₂ tl₂ ih₂ =>
      simp only [List.map_cons, List.sum_cons] at ih₂ ⊢
      rw [ih₂, ryserGateEvalOnes_eq, scaledHadamard_add_right]
      simp [evalOnes]

/-- `ryserCircuitEvalOnes C₁ C₂` equals `evalOnes (scaledHadamard C₁.toMvPoly C₂.toMvPoly)`. -/
theorem ryserCircuitEvalOnes_eq {R : Type} [CommRing R] {n d : Nat}
    (C₁ C₂ : HomogDepth3SPS R n d) :
    ryserCircuitEvalOnes C₁ C₂ = evalOnes (scaledHadamard C₁.toMvPoly C₂.toMvPoly) := by
  unfold ryserCircuitEvalOnes
  rcases C₁ with ⟨gs₁⟩
  induction gs₁ with
  | nil => simp [HomogDepth3SPS.toMvPoly, scaledHadamard, evalOnes]
  | cons G₁ tl₁ ih =>
      simp only [List.map_cons, List.sum_cons, HomogDepth3SPS.toMvPoly] at ih ⊢
      rw [ih, ryserGateListEvalOnes_eq, scaledHadamard_add_left]
      simp [evalOnes]

/-- Map scalar coefficients of a `HomogDepth3SPS` circuit along a ring homomorphism. -/
def HomogDepth3SPS.mapRingHom {R S : Type} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) {n d : Nat}
    (C : HomogDepth3SPS R n d) : HomogDepth3SPS S n d where
  gates := C.gates.map fun G =>
    { coeff := φ G.coeff
      factors := fun j i => φ (G.factors j i) }

/-- `HomogDepth3SPS.mapRingHom φ` commutes with `MvPolynomial.map φ`. -/
theorem HomogDepth3SPS.mapRingHom_toMvPoly {R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {n d : Nat} (C : HomogDepth3SPS R n d) :
    (C.mapRingHom φ).toMvPoly = MvPolynomial.map φ C.toMvPoly := by
  unfold HomogDepth3SPS.mapRingHom HomogDepth3SPS.toMvPoly
  rcases C with ⟨gs⟩
  induction gs with
  | nil => simp
  | cons G tl ih =>
      simp only [List.map_cons, List.sum_cons, map_add] at ih ⊢
      rw [ih]
      congr 1
      simp only [HomogDepth3Gate.toMvPoly, map_mul, MvPolynomial.map_C, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [homogLFToMvPoly]

/-- Deterministic white-box PIT algorithm for `Depth3SPS ℚ n` circuits of product fan-in
bounded by `d` (**Theorem 1 over `ℚ`**). -/
def acdm18Thm1RatPIT {n : Nat} (C : Depth3SPS ℚ n) (d : Nat) : Bool :=
  let Ch := padDepth3Homog C d
  decide (ryserCircuitEvalOnes Ch Ch = 0)

/-- **Theorem 1 (`ℚ` Soundness & Completeness):**
For any `C : Depth3SPS ℚ n` with `C.HasProdDegreeBound d`, `acdm18Thm1RatPIT C d = true` if
and only if `C.toMvPoly = 0`. -/
theorem acdm18_thm1_rat_pit {n : Nat} (C : Depth3SPS ℚ n) {d : Nat}
    (hd : C.HasProdDegreeBound d) :
    acdm18Thm1RatPIT C d = true ↔ C.toMvPoly = 0 := by
  unfold acdm18Thm1RatPIT
  rw [decide_eq_true_eq, ryserCircuitEvalOnes_eq, evalOnes_scaledHadamard_self_rat_eq_zero_iff,
    ← padDepth3Homog_isZero_iff C hd]

/-- Deterministic white-box PIT algorithm for `Depth3SPS GaussRat n` (`ℚ(i)`) circuits of
product fan-in bounded by `d` (**Theorem 1 over `ℚ(i)`**). -/
def acdm18Thm1GaussRatPIT {n : Nat} (C : Depth3SPS GaussRat n) (d : Nat) : Bool :=
  let Ch := padDepth3Homog C d
  decide (ryserCircuitEvalOnes Ch (Ch.mapRingHom GaussRat.conj) = 0)

/-- **Theorem 1 (`ℚ(i)` Soundness & Completeness):**
For any `C : Depth3SPS GaussRat n` with `C.HasProdDegreeBound d`,
`acdm18Thm1GaussRatPIT C d = true` if and only if `C.toMvPoly = 0`. -/
theorem acdm18_thm1_gaussRat_pit {n : Nat} (C : Depth3SPS GaussRat n) {d : Nat}
    (hd : C.HasProdDegreeBound d) :
    acdm18Thm1GaussRatPIT C d = true ↔ C.toMvPoly = 0 := by
  unfold acdm18Thm1GaussRatPIT
  rw [decide_eq_true_eq, ryserCircuitEvalOnes_eq, HomogDepth3SPS.mapRingHom_toMvPoly,
    evalOnes_scaledHadamard_conj_gaussRat_eq_zero_iff, ← padDepth3Homog_isZero_iff C hd]

/-- Exact field-operation count for `ryserCircuitEvalOnes` on two `HomogDepth3SPS R n d` circuits
of sizes `s₁, s₂` over `n + 1` variables (`≤ s₁ * s₂ * (d² * (2n + 2) + 2^d * (d² + 2d + 2) + 3)`). -/
def acdm18Thm1OpCount (s n d : Nat) : Nat :=
  s * s * (d * d * (2 * (n + 1)) + 2 ^ d * (d * d + 2 * d + 2) + 3) + s + 1

/-- Explicit `2 ^ d · poly(n, s)` arithmetic-operation upper bound for `Theorem 1`. -/
theorem acdm18Thm1_opCount_bound (s n d : Nat) :
    acdm18Thm1OpCount s n d ≤
      2 ^ d * (s * s * (d * d * (2 * n + 5) + 5) + s + 1) := by
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  unfold acdm18Thm1OpCount
  have h1 : d * d * (2 * (n + 1)) ≤ 2 ^ d * (d * d * (2 * n + 2)) := by
    calc d * d * (2 * (n + 1)) = 1 * (d * d * (2 * n + 2)) := by ring
      _ ≤ 2 ^ d * (d * d * (2 * n + 2)) := Nat.mul_le_mul_right _ h2d
  have h2 : d * d + 2 * d + 2 ≤ d * d * 3 + 2 := by
    have hd : d ≤ d * d := Nat.le_mul_self d
    linarith
  have h3 : 2 ^ d * (d * d + 2 * d + 2) ≤ 2 ^ d * (d * d * 3 + 2) :=
    Nat.mul_le_mul_left _ h2
  calc s * s * (d * d * (2 * (n + 1)) + 2 ^ d * (d * d + 2 * d + 2) + 3) + s + 1
      ≤ s * s * (2 ^ d * (d * d * (2 * n + 2)) + 2 ^ d * (d * d * 3 + 2) + 2 ^ d * 3) +
          2 ^ d * s + 2 ^ d * 1 := by
        have hs1 : s ≤ 2 ^ d * s := Nat.le_mul_of_pos_left s h2d
        have h3le : 3 ≤ 2 ^ d * 3 := Nat.le_mul_of_pos_left 3 h2d
        nlinarith
    _ = 2 ^ d * (s * s * (d * d * (2 * n + 5) + 5) + s + 1) := by ring

/-- Compile any `Depth3SPS R n` circuit into an equivalent straight-line `AlgCircuit R n`. -/
def depth3ToAlgCircuit {R : Type} [CommRing R] {n : Nat}
    (C : Depth3SPS R n) : AlgCircuit R n :=
  let b0 := AlgBuilder.init R n
  let buildLF (b : AlgBuilder R n) (L : LinearForm R n) : AlgBuilder R n × Nat :=
    let init := b.emitConst L.const
    (List.finRange n).foldl (fun st i =>
      let tc := st.1.emitConst (L.coeffs i)
      let tv := tc.1.emitVar i
      let tm := tv.1.emitMul tc.2 tv.2
      tm.1.emitAdd st.2 tm.2) init
  let buildGate (b : AlgBuilder R n) (G : Depth3ProdGate R n) : AlgBuilder R n × Nat :=
    let init := b.emitConst G.coeff
    G.factors.foldl (fun st L =>
      let tl := buildLF st.1 L
      tl.1.emitMul st.2 tl.2) init
  let res := C.gates.foldl (fun st G =>
    let tg := buildGate st.1 G
    tg.1.emitAdd st.2 tg.2) (b0, 0)
  res.1.toCircuit res.2

/-- Soundness of `depth3ToAlgCircuit`: its formal polynomial matches `C.toMvPoly`. -/
theorem depth3ToAlgCircuit_toMvPoly {R : Type} [CommRing R] {n : Nat}
    (C : Depth3SPS R n) :
    (depth3ToAlgCircuit C).toMvPoly = C.toMvPoly := by
  have hb0 := AlgBuilder.init_seeded R n
  let buildLF : AlgBuilder R n → LinearForm R n → AlgBuilder R n × Nat := fun b L =>
    let init := b.emitConst L.const
    (List.finRange n).foldl (fun st i =>
      let tc := st.1.emitConst (L.coeffs i)
      let tv := tc.1.emitVar i
      let tm := tv.1.emitMul tc.2 tv.2
      tm.1.emitAdd st.2 tm.2) init
  let buildGate : AlgBuilder R n → Depth3ProdGate R n → AlgBuilder R n × Nat := fun b G =>
    let init := b.emitConst G.coeff
    G.factors.foldl (fun st L =>
      let tl := buildLF st.1 L
      tl.1.emitMul st.2 tl.2) init
  have hLF : ∀ (L : LinearForm R n) (b : AlgBuilder R n), b.Seeded →
      b.IsPrefix (buildLF b L).1 ∧ (buildLF b L).2 < (buildLF b L).1.gates.length ∧
      (buildLF b L).1.evalWire MvPolynomial.C MvPolynomial.X (buildLF b L).2 = L.toMvPoly := by
    intro L b hs
    let step : AlgBuilder R n × Nat → Fin n → AlgBuilder R n × Nat := fun st i =>
      let tc := st.1.emitConst (L.coeffs i)
      let tv := tc.1.emitVar i
      let tm := tv.1.emitMul tc.2 tv.2
      tm.1.emitAdd st.2 tm.2
    have hstep_spec : ∀ (xs : List (Fin n)) (b' : AlgBuilder R n) (acc : Nat),
        b'.Seeded → acc < b'.gates.length →
        b'.IsPrefix (xs.foldl step (b', acc)).1 ∧
        (xs.foldl step (b', acc)).2 < (xs.foldl step (b', acc)).1.gates.length ∧
        (xs.foldl step (b', acc)).1.evalWire MvPolynomial.C MvPolynomial.X (xs.foldl step (b', acc)).2 =
          b'.evalWire MvPolynomial.C MvPolynomial.X acc +
            (xs.map fun i => MvPolynomial.C (L.coeffs i) * MvPolynomial.X i).sum := by
      intro xs
      induction xs with
      | nil =>
          intro b' acc _ hlt
          exact ⟨AlgBuilder.IsPrefix.refl b', hlt, by simp⟩
      | cons i tl ih =>
          intro b' acc hs' hlt
          let tc := b'.emitConst (L.coeffs i)
          let tv := tc.1.emitVar i
          let tm := tv.1.emitMul tc.2 tv.2
          let ta := tm.1.emitAdd acc tm.2
          have h1 := b'.emitConst_spec (L.coeffs i) MvPolynomial.C MvPolynomial.X
          have h2 := tc.1.emitVar_spec i MvPolynomial.C MvPolynomial.X
          have h3 := tv.1.emitMul_spec tc.2 tv.2 MvPolynomial.C MvPolynomial.X
          have h4 := tm.1.emitAdd_spec acc tm.2 MvPolynomial.C MvPolynomial.X
          have hp14 : b'.IsPrefix ta.1 := h1.1.trans (h2.1.trans (h3.1.trans h4.1))
          have hih := ih ta.1 ta.2 (hs'.mono hp14) h4.2.2.1
          refine ⟨hp14.trans hih.1, hih.2.1, ?_⟩
          rw [List.foldl_cons]
          change (tl.foldl step ta).1.evalWire MvPolynomial.C MvPolynomial.X (tl.foldl step ta).2 = _
          rw [hih.2.2, List.map_cons, List.sum_cons, h4.2.2.2.1]
          have hacc_eval : tm.1.evalWire MvPolynomial.C MvPolynomial.X acc =
              b'.evalWire MvPolynomial.C MvPolynomial.X acc :=
            (h1.1.trans (h2.1.trans h3.1)).evalWire_eq hlt MvPolynomial.C MvPolynomial.X
          have htm_eval : tm.1.evalWire MvPolynomial.C MvPolynomial.X tm.2 =
              MvPolynomial.C (L.coeffs i) * MvPolynomial.X i := by
            rw [h3.2.2.2.1]
            have htc2 : tv.1.evalWire MvPolynomial.C MvPolynomial.X tc.2 = MvPolynomial.C (L.coeffs i) := by
              rw [h2.1.evalWire_eq h1.2.2.1, h1.2.2.2.1]
            rw [htc2, h2.2.2.2.1]
          rw [hacc_eval, htm_eval]
          ring
    have hinit := b.emitConst_spec L.const MvPolynomial.C MvPolynomial.X
    have hfold := hstep_spec (List.finRange n) (b.emitConst L.const).1 (b.emitConst L.const).2
      (hs.mono hinit.1) hinit.2.2.1
    refine ⟨hinit.1.trans hfold.1, hfold.2.1, ?_⟩
    rw [show buildLF b L = (List.finRange n).foldl step (b.emitConst L.const) from rfl, hfold.2.2,
      hinit.2.2.2.1]
    unfold LinearForm.toMvPoly
    congr 1
  have hGate : ∀ (G : Depth3ProdGate R n) (b : AlgBuilder R n), b.Seeded →
      b.IsPrefix (buildGate b G).1 ∧ (buildGate b G).2 < (buildGate b G).1.gates.length ∧
      (buildGate b G).1.evalWire MvPolynomial.C MvPolynomial.X (buildGate b G).2 = G.toMvPoly := by
    intro G b hs
    let stepG : AlgBuilder R n × Nat → LinearForm R n → AlgBuilder R n × Nat := fun st L =>
      let tl := buildLF st.1 L
      tl.1.emitMul st.2 tl.2
    have hstep_spec : ∀ (ls : List (LinearForm R n)) (b' : AlgBuilder R n) (acc : Nat),
        b'.Seeded → acc < b'.gates.length →
        b'.IsPrefix (ls.foldl stepG (b', acc)).1 ∧
        (ls.foldl stepG (b', acc)).2 < (ls.foldl stepG (b', acc)).1.gates.length ∧
        (ls.foldl stepG (b', acc)).1.evalWire MvPolynomial.C MvPolynomial.X (ls.foldl stepG (b', acc)).2 =
          b'.evalWire MvPolynomial.C MvPolynomial.X acc * (ls.map LinearForm.toMvPoly).prod := by
      intro ls
      induction ls with
      | nil =>
          intro b' acc _ hlt
          exact ⟨AlgBuilder.IsPrefix.refl b', hlt, by simp⟩
      | cons L tl ih =>
          intro b' acc hs' hlt
          let tlres := buildLF b' L
          let tm := tlres.1.emitMul acc tlres.2
          have hL := hLF L b' hs'
          have hm := tlres.1.emitMul_spec acc tlres.2 MvPolynomial.C MvPolynomial.X
          have hp := hL.1.trans hm.1
          have hih := ih tm.1 tm.2 (hs'.mono hp) hm.2.2.1
          refine ⟨hp.trans hih.1, hih.2.1, ?_⟩
          rw [List.foldl_cons]
          change (tl.foldl stepG tm).1.evalWire MvPolynomial.C MvPolynomial.X (tl.foldl stepG tm).2 = _
          rw [hih.2.2, List.map_cons, List.prod_cons, hm.2.2.2.1,
            hL.1.evalWire_eq hlt, hL.2.2]
          ring
    have hinit := b.emitConst_spec G.coeff MvPolynomial.C MvPolynomial.X
    have hfold := hstep_spec G.factors (b.emitConst G.coeff).1 (b.emitConst G.coeff).2
      (hs.mono hinit.1) hinit.2.2.1
    refine ⟨hinit.1.trans hfold.1, hfold.2.1, ?_⟩
    rw [show buildGate b G = G.factors.foldl stepG (b.emitConst G.coeff) from rfl, hfold.2.2,
      hinit.2.2.2.1]
    rfl
  let stepC : AlgBuilder R n × Nat → Depth3ProdGate R n → AlgBuilder R n × Nat := fun st G =>
    let tg := buildGate st.1 G
    tg.1.emitAdd st.2 tg.2
  have hstepC_spec : ∀ (gs : List (Depth3ProdGate R n)) (b' : AlgBuilder R n) (acc : Nat),
      b'.Seeded → acc < b'.gates.length →
      b'.IsPrefix (gs.foldl stepC (b', acc)).1 ∧
      (gs.foldl stepC (b', acc)).2 < (gs.foldl stepC (b', acc)).1.gates.length ∧
      (gs.foldl stepC (b', acc)).1.evalWire MvPolynomial.C MvPolynomial.X (gs.foldl stepC (b', acc)).2 =
        b'.evalWire MvPolynomial.C MvPolynomial.X acc + (gs.map Depth3ProdGate.toMvPoly).sum := by
    intro gs
    induction gs with
    | nil =>
        intro b' acc _ hlt
        exact ⟨AlgBuilder.IsPrefix.refl b', hlt, by simp⟩
    | cons G tl ih =>
        intro b' acc hs' hlt
        let tg := buildGate b' G
        let ta := tg.1.emitAdd acc tg.2
        have hG := hGate G b' hs'
        have ha := tg.1.emitAdd_spec acc tg.2 MvPolynomial.C MvPolynomial.X
        have hp := hG.1.trans ha.1
        have hih := ih ta.1 ta.2 (hs'.mono hp) ha.2.2.1
        refine ⟨hp.trans hih.1, hih.2.1, ?_⟩
        rw [List.foldl_cons]
        change (tl.foldl stepC ta).1.evalWire MvPolynomial.C MvPolynomial.X (tl.foldl stepC ta).2 = _
        rw [hih.2.2, List.map_cons, List.sum_cons, ha.2.2.2.1,
          hG.1.evalWire_eq hlt, hG.2.2]
        ring
  have hmain := hstepC_spec C.gates (AlgBuilder.init R n) 0 hb0.1 (by rw [hb0.2]; omega)
  have hbase0 : (AlgBuilder.init R n).evalWire MvPolynomial.C MvPolynomial.X 0 = 0 :=
    (hb0.1.base_wires MvPolynomial.C MvPolynomial.X).2.1
  unfold depth3ToAlgCircuit AlgCircuit.toMvPoly AlgBuilder.toCircuit AlgCircuit.evalHom
  dsimp only
  change (C.gates.foldl stepC (AlgBuilder.init R n, 0)).1.evalWire MvPolynomial.C MvPolynomial.X
    (C.gates.foldl stepC (AlgBuilder.init R n, 0)).2 = C.toMvPoly
  rw [hmain.2.2, hbase0, zero_add]
  rfl

/-- `depth3ToAlgCircuit C` computes the formal zero polynomial iff `C.toMvPoly = 0`. -/
theorem depth3ToAlgCircuit_isZeroPoly_iff {R : Type} [CommRing R] {n : Nat}
    (C : Depth3SPS R n) :
    (depth3ToAlgCircuit C).IsZeroPoly ↔ C.toMvPoly = 0 := by
  rw [AlgCircuit.isZeroPoly_iff_toMvPoly_eq_zero, depth3ToAlgCircuit_toMvPoly]

end PNP.ACDM18ScaledHadamardRyserCore
