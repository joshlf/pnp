/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GrigorievTseitinFourierCosetCore
import PNP.PCRSizeDegreeTradeoff
import PNP.AlekhnovichRazborovTseitinWidthLB
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Grigoriev's Linear Nullstellensatz and Polynomial Calculus Degree Lower Bounds for Tseitin

This module proves that Tseitin tautologies on expanders need linear degree in Nullstellensatz
(`NS`) and Polynomial Calculus (`PC`) over **every field of characteristic different from `2`**,
in the multiplicative `{±1}` encoding, in the `{0,1}` parity encoding, and in the standard CNF
encoding, and instantiates the bounds on the explicit constant-degree expander
`explicitMGTGraph n`.

1. **Generic degree-annihilator engine.** A `DegreeAnnihilator` packages an evaluation
   `x_i ↦ gen i` into the group algebra `F[𝔽₂^m]` (each `gen i` of support weight `≤ 1`) and a
   linear operator `R` with `R(1) ≠ 0`, `R(gen i · g) = 0` whenever `R(g) = 0` and `g` has weight
   `< d`, and `R` killing the evaluation of every axiom of degree `≤ d`. Every `NS` refutation
   (`algNS_deg_gt`) and every `PC` refutation (`pc_deg_gt`) then has degree `> d`; the same holds
   for the `{±1}`-basis systems `FourierNSRefutation` / `FourierPCProof`, whose Boolean axioms are
   `y_i² - 1`.
2. **Tseitin annihilators.** Grigoriev's coset operator `grigorievR` yields annihilators for
   `tseitinFourierSys`, `tseitinPolySys`, and the clause polynomials of `tseitinCNF` whenever
   `GrigorievHyp G E d` holds and all vertex degrees are `≤ d`
   (`grigoriev_tseitin_ns_degree_lb`, `grigoriev_tseitin_pc_degree_lb`).
3. **Explicit expanders.** On `simpleGraphToTseitin (explicitMGTGraph n)` (degree `≤ 22`,
   `≤ 22n` edges, boundary `≥ n / 93` on every middle-sized vertex set) every `NS`, `PC`, and `PCR`
   refutation over any field with `2 ≠ 0` has degree `> (n / 93 - 1) / 2 ≥ n / 200`
   (`grigoriev_explicit_tseitin_degree_lb`), and by the Impagliazzo–Pudlák–Sgall size–degree
   relation every `PCR` refutation of the Tseitin CNF has `2^{Ω(n)}` monomials
   (`grigoriev_explicit_tseitin_pcr_size_lb`).

## References

- Dima Grigoriev (1998), *Tseitin's tautologies and lower bounds for Nullstellensatz proofs*,
  FOCS 1998, 648–652.
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps between
  degrees for the polynomial calculus modulo distinct primes*, J. Comput. Syst. Sci. 62(2),
  267–289.
- Alexander A. Razborov (1998), *Lower bounds for the polynomial calculus*, Comput. Complexity
  7(4), 291–324.
- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall (1999), *Lower bounds for the polynomial
  calculus and the Gröbner basis algorithm*, Comput. Complexity 8(2), 127–144.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GrigorievLinearNSAndPCLowerBound

open PNP.PigeonholeTreeResolution (Lit Clause CNF Clause.eval CNF.eval)
open PNP.DAGResolutionWidthSize (TseitinGraph incEdges totalCharge tseitinCNF IsConnected Walk
  parityClausesAux)
open PNP.ExpanderCosetROperatorCore (ZModGroupAlg zmodWt zmodUnitVec)
open PNP.ExpanderCosetROperatorCore.ZModGroupAlg (basis ofScalar algSupportWtLe
  algSupportWtLe_mono algSupportWtLe_mul ofScalar_mul_eq_smul)
open PNP.AlgebraicProofCore (polyDeg clausePoly PCStep pcEvalStep pcLinesAux pcLines PCProof
  AlgNSRefutation PCRProof pcr_to_pc)
open PNP.GrigorievTseitinFourierCosetCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec explicitMGTGraph extNbrs mem_extNbrs_iff
  GraphConnected GraphReachIn explicitMGTGraph_connected explicitMGTGraph_vertexExpander)
open PNP.AlekhnovichRazborovTseitinWidthLB (simpleGraphToTseitin simpleGraphEdges
  explicit_mgt_tseitin_dagRes_exp_lb)

/-! ## Section 1: Polynomial Calculus and Nullstellensatz with General Boolean Axioms -/

section GeneralSystems

variable {F : Type} [Field F] {n : Nat}

/-- Evaluate one `PC` step when the Boolean axiom of variable `i` is `bools i`. -/
noncomputable def gpcEvalStep (bools : Fin n → MvPolynomial (Fin n) F)
    (axioms : List (MvPolynomial (Fin n) F)) (prev : List (MvPolynomial (Fin n) F)) :
    PCStep F n → MvPolynomial (Fin n) F
  | .axiomStep j => axioms.getD j 0
  | .boolStep i => bools i
  | .lincomb a i₁ b i₂ => a • prev.getD i₁ 0 + b • prev.getD i₂ 0
  | .mulVar idx v => MvPolynomial.X v * prev.getD idx 0

/-- Accumulated lines of a `PC` derivation with Boolean axioms `bools`. -/
noncomputable def gpcLinesAux (bools : Fin n → MvPolynomial (Fin n) F)
    (axioms : List (MvPolynomial (Fin n) F)) :
    List (MvPolynomial (Fin n) F) → List (PCStep F n) → List (MvPolynomial (Fin n) F)
  | acc, [] => acc
  | acc, s :: ss => gpcLinesAux bools axioms (acc ++ [gpcEvalStep bools axioms acc s]) ss

/-- The standard `PC` line list is the general one with Boolean axioms `x_i² - x_i`. -/
theorem pcLinesAux_eq_gpcLinesAux (axioms : List (MvPolynomial (Fin n) F)) :
    ∀ (acc : List (MvPolynomial (Fin n) F)) (ss : List (PCStep F n)),
      pcLinesAux axioms acc ss =
        gpcLinesAux (fun i => MvPolynomial.X i ^ 2 - MvPolynomial.X i) axioms acc ss := by
  intro acc ss
  induction ss generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      have hstep : pcEvalStep axioms acc s =
          gpcEvalStep (fun i => MvPolynomial.X i ^ 2 - MvPolynomial.X i) axioms acc s := by
        cases s <;> rfl
      change pcLinesAux axioms (acc ++ [pcEvalStep axioms acc s]) ss = _
      rw [hstep]
      exact ih _

/-- Earlier lines survive in the general line list. -/
theorem gpcLinesAux_prefix_mem (bools : Fin n → MvPolynomial (Fin n) F)
    (axioms : List (MvPolynomial (Fin n) F)) :
    ∀ (ss : List (PCStep F n)) (acc : List (MvPolynomial (Fin n) F)),
      ∀ x ∈ acc, x ∈ gpcLinesAux bools axioms acc ss := by
  intro ss
  induction ss with
  | nil => intro acc x hx; exact hx
  | cons s ss ih => intro acc x hx; exact ih _ x (List.mem_append_left _ hx)

/-- The Boolean axioms `y_i² - 1` of the multiplicative `{±1}` basis. -/
noncomputable def fourierBools (F : Type) [Field F] (n : Nat) : Fin n → MvPolynomial (Fin n) F :=
  fun i => MvPolynomial.X i ^ 2 - 1

/-- A Polynomial Calculus refutation in the `{±1}` basis: the Boolean axiom of `y_i` is
`y_i² - 1`. -/
structure FourierPCProof (axioms : List (MvPolynomial (Fin n) F)) where
  steps : List (PCStep F n)
  last_one : (gpcLinesAux (fourierBools F n) axioms [] steps).getLast? = some 1

/-- Degree of a `FourierPCProof`: the maximum degree of its lines. -/
noncomputable def FourierPCProof.deg {axioms : List (MvPolynomial (Fin n) F)}
    (π : FourierPCProof axioms) : Nat :=
  ((gpcLinesAux (fourierBools F n) axioms [] π.steps).map polyDeg).foldl max 0

/-- Monomial size of a `FourierPCProof`. -/
noncomputable def FourierPCProof.size {axioms : List (MvPolynomial (Fin n) F)}
    (π : FourierPCProof axioms) : Nat :=
  ((gpcLinesAux (fourierBools F n) axioms [] π.steps).map
    PNP.AlgebraicProofCore.polySize).sum + 1

/-- A Nullstellensatz refutation in the `{±1}` basis:
`∑_j p_j f_j + ∑_i q_i (y_i² - 1) = 1`. -/
structure FourierNSRefutation (axioms : List (MvPolynomial (Fin n) F)) where
  axPolys : List (MvPolynomial (Fin n) F)
  axLen : axPolys.length = axioms.length
  boolPolys : Fin n → MvPolynomial (Fin n) F
  sum_eq_one :
    (∑ j : Fin axioms.length,
      (axPolys[j.val]'(by rw [axLen]; exact j.isLt)) * axioms[j.val]) +
    (∑ i : Fin n, boolPolys i * (MvPolynomial.X i ^ 2 - 1)) = 1

open Classical in
/-- Degree of a `FourierNSRefutation`, ignoring identically zero products. -/
noncomputable def FourierNSRefutation.deg {axioms : List (MvPolynomial (Fin n) F)}
    (π : FourierNSRefutation axioms) : Nat :=
  max
    ((Finset.univ : Finset (Fin axioms.length)).sup fun j =>
      let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      if p = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg p + polyDeg axioms[j.val])
    ((Finset.univ : Finset (Fin n)).sup fun i =>
      if π.boolPolys i = 0 then 0 else polyDeg (π.boolPolys i) + 2)

/-- Soundness of `FourierNSRefutation`: no refutation exists if some `±1` point zeroes all
axioms. -/
theorem fourierNS_sound {axioms : List (MvPolynomial (Fin n) F)} (π : FourierNSRefutation axioms)
    (y : Fin n → F) (hax : ∀ f ∈ axioms, MvPolynomial.eval y f = 0)
    (hpm : ∀ i, y i ^ 2 - 1 = 0) : False := by
  have h := congrArg (MvPolynomial.eval y) π.sum_eq_one
  simp only [map_add, map_sum, map_mul, map_sub, map_pow, MvPolynomial.eval_X, map_one] at h
  have h1 : (∑ j : Fin axioms.length,
      MvPolynomial.eval y (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        MvPolynomial.eval y axioms[j.val]) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hax _ (List.getElem_mem j.isLt), mul_zero]
  have h2 : (∑ i : Fin n, MvPolynomial.eval y (π.boolPolys i) * (y i ^ 2 - 1)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hpm i, mul_zero]
  rw [h1, h2, zero_add] at h
  exact zero_ne_one h

/-- Soundness of general `PC` lines: a point zeroing the axioms and Boolean axioms zeroes every
line. -/
theorem gpcLinesAux_sound (bools : Fin n → MvPolynomial (Fin n) F)
    (axioms : List (MvPolynomial (Fin n) F)) (y : Fin n → F)
    (hax : ∀ f ∈ axioms, MvPolynomial.eval y f = 0)
    (hbool : ∀ i, MvPolynomial.eval y (bools i) = 0) :
    ∀ (ss : List (PCStep F n)) (acc : List (MvPolynomial (Fin n) F)),
      (∀ p ∈ acc, MvPolynomial.eval y p = 0) →
      ∀ p ∈ gpcLinesAux bools axioms acc ss, MvPolynomial.eval y p = 0 := by
  intro ss
  induction ss with
  | nil => intro acc hacc p hp; exact hacc p hp
  | cons s ss ih =>
      intro acc hacc p hp
      refine ih _ (fun q hq => ?_) p hp
      rcases List.mem_append.mp hq with hq | hq
      · exact hacc q hq
      · rw [List.mem_singleton.mp hq]
        have hget : ∀ idx, MvPolynomial.eval y (acc.getD idx 0) = 0 := by
          intro idx
          by_cases hidx : idx < acc.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
            exact hacc _ (List.getElem_mem hidx)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
              Option.getD_none, map_zero]
        cases s with
        | axiomStep j =>
            change MvPolynomial.eval y (axioms.getD j 0) = 0
            by_cases hj : j < axioms.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
              exact hax _ (List.getElem_mem hj)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                Option.getD_none, map_zero]
        | boolStep i => exact hbool i
        | lincomb a i₁ b i₂ =>
            change MvPolynomial.eval y (a • acc.getD i₁ 0 + b • acc.getD i₂ 0) = 0
            simp only [map_add, MvPolynomial.smul_eval, hget, mul_zero, add_zero]
        | mulVar idx v =>
            change MvPolynomial.eval y (MvPolynomial.X v * acc.getD idx 0) = 0
            rw [map_mul, hget, mul_zero]

/-- Soundness of `FourierPCProof`. -/
theorem fourierPC_sound {axioms : List (MvPolynomial (Fin n) F)} (π : FourierPCProof axioms)
    (y : Fin n → F) (hax : ∀ f ∈ axioms, MvPolynomial.eval y f = 0)
    (hpm : ∀ i, y i ^ 2 - 1 = 0) : False := by
  have hmem : (1 : MvPolynomial (Fin n) F) ∈ gpcLinesAux (fourierBools F n) axioms [] π.steps :=
    List.mem_of_getLast? π.last_one
  have h := gpcLinesAux_sound (fourierBools F n) axioms y hax
    (fun i => by simpa [fourierBools] using hpm i) π.steps [] (fun _ h => nomatch h) 1 hmem
  rw [map_one] at h
  exact one_ne_zero h

end GeneralSystems

/-! ## Section 2: The Degree-Annihilator Engine -/

section Engine

variable {F : Type} [Field F]

/-- A **degree-`d` annihilator** for an axiom list over `n` variables: an evaluation
`x_i ↦ gen i` into `F[𝔽₂^m]` by elements of support weight `≤ 1`, and a linear operator `R`
with `R(1) ≠ 0` that is stable under multiplication by generators below degree `d` and kills
the image of every axiom of degree `≤ d`. -/
structure DegreeAnnihilator (F : Type) [Field F] (n m d : Nat)
    (axioms : List (MvPolynomial (Fin n) F)) where
  gen : Fin n → ZModGroupAlg F 2 m
  R : ZModGroupAlg F 2 m →ₗ[F] ZModGroupAlg F 2 m
  gen_wt : ∀ i, algSupportWtLe 1 (gen i)
  R_one : R 1 ≠ 0
  step : ∀ (i : Fin n) (D : Nat) (g : ZModGroupAlg F 2 m), D + 1 ≤ d → algSupportWtLe D g →
    R g = 0 → R (gen i * g) = 0
  ax : ∀ f ∈ axioms, polyDeg f ≤ d → R (MvPolynomial.eval₂Hom (ofScalar F 2 m) gen f) = 0

namespace DegreeAnnihilator

variable {n m d : Nat} {axioms : List (MvPolynomial (Fin n) F)}
  (A : DegreeAnnihilator F n m d axioms)

/-- The evaluation homomorphism of an annihilator. -/
noncomputable def eval : MvPolynomial (Fin n) F →+* ZModGroupAlg F 2 m :=
  MvPolynomial.eval₂Hom (ofScalar F 2 m) A.gen

/-- `eval (C c) = c • 1`. -/
theorem eval_C (c : F) : A.eval (MvPolynomial.C c) = ofScalar F 2 m c :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- `eval (x_i) = gen i`. -/
theorem eval_X (i : Fin n) : A.eval (MvPolynomial.X i) = A.gen i :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- `R (eval (c • p)) = c • R (eval p)`. -/
theorem R_eval_smul (c : F) (p : MvPolynomial (Fin n) F) :
    A.R (A.eval (c • p)) = c • A.R (A.eval p) := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, A.eval_C, ofScalar_mul_eq_smul, map_smul]

/-- A polynomial of degree `≤ D` evaluates to an element of support weight `≤ D`. -/
theorem eval_wt (p : MvPolynomial (Fin n) F) {D : Nat} (hp : polyDeg p ≤ D) :
    algSupportWtLe D (A.eval p) := by
  have h := PNP.ExpanderCosetROperatorCore.ZModGroupAlg.algSupportWtLe_eval₂ (RingHom.id F)
    A.gen A.gen_wt p hp
  rwa [RingHom.comp_id] at h

/-- Powers of a generator preserve the annihilation invariant below degree `d`. -/
theorem pow_mul_zero (i : Fin n) : ∀ (k D : Nat) (g : ZModGroupAlg F 2 m), D + k ≤ d →
    algSupportWtLe D g → A.R g = 0 →
      A.R (A.gen i ^ k * g) = 0 ∧ algSupportWtLe (D + k) (A.gen i ^ k * g)
  | 0, D, g, _, hg, hR => by simpa using ⟨hR, hg⟩
  | k + 1, D, g, hk, hg, hR => by
      obtain ⟨h1, h2⟩ := pow_mul_zero i k D g (by omega) hg hR
      have heq : A.gen i ^ (k + 1) * g = A.gen i * (A.gen i ^ k * g) := by
        rw [pow_succ', mul_assoc]
      rw [heq]
      refine ⟨A.step i (D + k) _ (by omega) h2 h1, ?_⟩
      exact algSupportWtLe_mono (by omega) (algSupportWtLe_mul (A.gen_wt i) h2)

/-- Products of generator powers preserve the annihilation invariant below degree `d`. -/
theorem prod_mul_zero (μ : Fin n →₀ Nat) : ∀ (s : Finset (Fin n)) (D : Nat)
    (g : ZModGroupAlg F 2 m), D + ∑ i ∈ s, μ i ≤ d → algSupportWtLe D g → A.R g = 0 →
      A.R ((∏ i ∈ s, A.gen i ^ μ i) * g) = 0 ∧
        algSupportWtLe (D + ∑ i ∈ s, μ i) ((∏ i ∈ s, A.gen i ^ μ i) * g) := by
  intro s
  induction s using Finset.induction with
  | empty => intro D g _ hg hR; simpa using ⟨hR, hg⟩
  | @insert i s hi ih =>
      intro D g hle hg hR
      rw [Finset.sum_insert hi] at hle
      obtain ⟨h1, h2⟩ := ih D g (by omega) hg hR
      rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_assoc]
      obtain ⟨h3, h4⟩ := A.pow_mul_zero i (μ i) _ _ (by omega) h2 h1
      exact ⟨h3, algSupportWtLe_mono (by omega) h4⟩

/-- **Multiplier lemma.** If `R(g) = 0`, `g` has weight `≤ D`, and `deg q + D ≤ d`, then
`R(eval(q) · g) = 0`. -/
theorem poly_mul_zero (q : MvPolynomial (Fin n) F) {D : Nat} (g : ZModGroupAlg F 2 m)
    (hle : polyDeg q + D ≤ d) (hg : algSupportWtLe D g) (hR : A.R g = 0) :
    A.R (A.eval q * g) = 0 := by
  rw [MvPolynomial.as_sum q, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hμd : (∑ i ∈ μ.support, μ i) ≤ polyDeg q :=
    Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ
  rw [MvPolynomial.monomial_eq, map_mul A.eval, Finsupp.prod, map_prod A.eval, A.eval_C]
  simp only [map_pow, A.eval_X]
  rw [mul_assoc, ofScalar_mul_eq_smul, map_smul]
  rw [(A.prod_mul_zero μ μ.support D g (by omega) hg hR).1, smul_zero]

/-- **`NS` engine.** An identity `∑_j p_j f_j + ∑_i q_i b_i = 1` with `eval(b_i) = 0` and all
products of degree `≤ d` contradicts the annihilator. -/
theorem ns_absurd {bools : Fin n → MvPolynomial (Fin n) F} (hbool : ∀ i, A.eval (bools i) = 0)
    (axPolys : List (MvPolynomial (Fin n) F)) (hlen : axPolys.length = axioms.length)
    (boolPolys : Fin n → MvPolynomial (Fin n) F)
    (hsum : (∑ j : Fin axioms.length,
      (axPolys[j.val]'(by rw [hlen]; exact j.isLt)) * axioms[j.val]) +
      (∑ i : Fin n, boolPolys i * bools i) = 1)
    (hdeg : ∀ j : Fin axioms.length, axPolys[j.val]'(by rw [hlen]; exact j.isLt) ≠ 0 →
      axioms[j.val] ≠ 0 →
        polyDeg (axPolys[j.val]'(by rw [hlen]; exact j.isLt)) + polyDeg axioms[j.val] ≤ d) :
    False := by
  apply A.R_one
  have h := congrArg (fun p => A.R (A.eval p)) hsum
  simp only [map_one, map_add, map_sum, map_mul, hbool, mul_zero, map_zero,
    Finset.sum_const_zero, add_zero] at h
  rw [← h]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hp : axPolys[j.val]'(by rw [hlen]; exact j.isLt) = 0
  · rw [hp, map_zero, zero_mul, map_zero]
  by_cases hf : axioms[j.val] = 0
  · rw [hf, map_zero, mul_zero, map_zero]
  have hd := hdeg j hp hf
  exact A.poly_mul_zero _ _ hd (A.eval_wt _ le_rfl)
    (A.ax _ (List.getElem_mem j.isLt) (by omega))

/-- **`NS` degree lower bound from an annihilator** (Boolean axioms `x_i² - x_i`). -/
theorem algNS_deg_gt (hbool : ∀ i, A.eval (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 0)
    (π : AlgNSRefutation F axioms) : d < π.deg := by
  by_contra hle_not
  have hle : π.deg ≤ d := Nat.le_of_not_lt hle_not
  refine A.ns_absurd hbool π.axPolys π.axLen π.boolPolys π.sum_eq_one fun j hp hf => ?_
  have h1 := Finset.sup_le_iff.mp (le_of_max_le_left hle) j (Finset.mem_univ j)
  have hc : ¬ (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) = 0 ∨ axioms[j.val] = 0) := by
    rintro (hc | hc)
    · exact hp hc
    · exact hf hc
  simp only [hc, ↓reduceIte] at h1
  exact h1

/-- **`NS` degree lower bound from an annihilator** (Boolean axioms `y_i² - 1`). -/
theorem fourierNS_deg_gt (hbool : ∀ i, A.eval (MvPolynomial.X i ^ 2 - 1) = 0)
    (π : FourierNSRefutation axioms) : d < π.deg := by
  by_contra hle_not
  have hle : π.deg ≤ d := Nat.le_of_not_lt hle_not
  refine A.ns_absurd hbool π.axPolys π.axLen π.boolPolys π.sum_eq_one fun j hp hf => ?_
  have h1 := Finset.sup_le_iff.mp (le_of_max_le_left hle) j (Finset.mem_univ j)
  have hc : ¬ (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) = 0 ∨ axioms[j.val] = 0) := by
    rintro (hc | hc)
    · exact hp hc
    · exact hf hc
  simp only [hc, ↓reduceIte] at h1
  exact h1

-- Helper: every element of a list is bounded by its `foldl max`.
private theorem le_foldl_max : ∀ (xs : List Nat) (init : Nat),
    init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init
  | [], init => ⟨le_rfl, fun _ h => nomatch h⟩
  | a :: as, init => by
      obtain ⟨h1, h2⟩ := le_foldl_max as (max init a)
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx

-- Helper: `deg (X v * q) ≤ d` with `q ≠ 0` gives `deg q + 1 ≤ d`.
private theorem polyDeg_add_one_le_of_mul_X {n' : Nat} {q : MvPolynomial (Fin n') F}
    {v : Fin n'} {d' : Nat} (hq : q ≠ 0) (h : polyDeg (MvPolynomial.X v * q) ≤ d') :
    polyDeg q + 1 ≤ d' := by
  unfold polyDeg at h ⊢
  rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero v) hq,
    MvPolynomial.totalDegree_X] at h
  omega

/-- **Line invariant for general `PC`.** Every line of a derivation all of whose lines have
degree `≤ d` is annihilated. -/
theorem gpc_lines_zero {bools : Fin n → MvPolynomial (Fin n) F}
    (hbool : ∀ i, A.eval (bools i) = 0) :
    ∀ (ss : List (PCStep F n)) (acc : List (MvPolynomial (Fin n) F)),
      (∀ p ∈ acc, polyDeg p ≤ d ∧ A.R (A.eval p) = 0) →
      (∀ p ∈ gpcLinesAux bools axioms acc ss, polyDeg p ≤ d) →
      ∀ p ∈ gpcLinesAux bools axioms acc ss, A.R (A.eval p) = 0 := by
  intro ss
  induction ss with
  | nil => intro acc hacc _ p hp; exact (hacc p hp).2
  | cons s ss ih =>
      intro acc hacc hall p hp
      have hmem : gpcEvalStep bools axioms acc s ∈ gpcLinesAux bools axioms acc (s :: ss) :=
        gpcLinesAux_prefix_mem bools axioms ss _ _ (List.mem_append_right _ List.mem_cons_self)
      have hdeg_new := hall _ hmem
      have hget : ∀ idx, A.R (A.eval (acc.getD idx 0)) = 0 := by
        intro idx
        by_cases hidx : idx < acc.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          exact (hacc _ (List.getElem_mem hidx)).2
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
            Option.getD_none, map_zero, map_zero]
      have hR_new : A.R (A.eval (gpcEvalStep bools axioms acc s)) = 0 := by
        cases s with
        | axiomStep j =>
            change A.R (A.eval (axioms.getD j 0)) = 0
            change polyDeg (axioms.getD j 0) ≤ d at hdeg_new
            by_cases hj : j < axioms.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                at hdeg_new ⊢
              exact A.ax _ (List.getElem_mem hj) hdeg_new
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                Option.getD_none, map_zero, map_zero]
        | boolStep i =>
            change A.R (A.eval (bools i)) = 0
            rw [hbool i, map_zero]
        | lincomb a i₁ b i₂ =>
            change A.R (A.eval (a • acc.getD i₁ 0 + b • acc.getD i₂ 0)) = 0
            rw [map_add, map_add, A.R_eval_smul, A.R_eval_smul, hget, hget, smul_zero, smul_zero,
              add_zero]
        | mulVar idx v =>
            change A.R (A.eval (MvPolynomial.X v * acc.getD idx 0)) = 0
            change polyDeg (MvPolynomial.X v * acc.getD idx 0) ≤ d at hdeg_new
            by_cases hq : acc.getD idx 0 = 0
            · rw [hq, mul_zero, map_zero, map_zero]
            · have hD := polyDeg_add_one_le_of_mul_X hq hdeg_new
              rw [map_mul, A.eval_X]
              exact A.step v _ _ hD (A.eval_wt _ le_rfl) (hget idx)
      refine ih _ (fun q hq => ?_) hall p hp
      rcases List.mem_append.mp hq with hq | hq
      · exact hacc q hq
      · rw [List.mem_singleton.mp hq]; exact ⟨hdeg_new, hR_new⟩

/-- **General `PC` degree lower bound from an annihilator.** -/
theorem gpc_deg_gt {bools : Fin n → MvPolynomial (Fin n) F} (hbool : ∀ i, A.eval (bools i) = 0)
    (steps : List (PCStep F n))
    (hlast : (gpcLinesAux bools axioms [] steps).getLast? = some 1) :
    d < ((gpcLinesAux bools axioms [] steps).map polyDeg).foldl max 0 := by
  by_contra hle_not
  have hle := Nat.le_of_not_lt hle_not
  have hall : ∀ p ∈ gpcLinesAux bools axioms [] steps, polyDeg p ≤ d := fun p hp =>
    le_trans ((le_foldl_max _ 0).2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) hle
  have h1 := A.gpc_lines_zero hbool steps [] (fun _ h => nomatch h) hall 1
    (List.mem_of_getLast? hlast)
  rw [map_one] at h1
  exact A.R_one h1

/-- **`PC` degree lower bound from an annihilator** (Boolean axioms `x_i² - x_i`). -/
theorem pc_deg_gt (hbool : ∀ i, A.eval (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 0)
    (π : PCProof F axioms) : d < π.deg := by
  have h := A.gpc_deg_gt hbool π.steps (by
    rw [← pcLinesAux_eq_gpcLinesAux]; exact π.last_one)
  unfold PCProof.deg pcLines
  rwa [pcLinesAux_eq_gpcLinesAux]

/-- **`PC` degree lower bound from an annihilator** (Boolean axioms `y_i² - 1`). -/
theorem fourierPC_deg_gt (hbool : ∀ i, A.eval (MvPolynomial.X i ^ 2 - 1) = 0)
    (π : FourierPCProof axioms) : d < π.deg :=
  A.gpc_deg_gt (bools := fourierBools F n) hbool π.steps π.last_one

end DegreeAnnihilator

end Engine

/-! ## Section 3: Grigoriev Annihilators for the Tseitin Systems -/

section TseitinAnnihilators

variable {F : Type} [Field F] {G : TseitinGraph} {χ : Fin G.numV → Bool} {E d : Nat}

/-- `1 ≠ 0` in the group algebra `F[𝔽₂^m]`. -/
theorem galg_one_ne_zero {m : Nat} : (1 : ZModGroupAlg F 2 m) ≠ 0 := by
  intro h
  have hc := congrArg (fun x : ZModGroupAlg F 2 m => x.coeff 0) h
  simp at hc

/-- The Boolean generator step: `R(g) = 0` with `g` of weight `< d` gives `R((1 - Z^{e}) g / 2)
= 0`. -/
theorem grigorievR_boolGen_step (hyp : GrigorievHyp G E d) (i : Fin G.numE) (D : Nat)
    (g : ZModGroupAlg F 2 G.numE) (hD : D + 1 ≤ d) (hg : algSupportWtLe D g)
    (hR : grigorievR F G χ d g = 0) : grigorievR F G χ d (boolGen F G.numE i * g) = 0 := by
  unfold boolGen
  rw [mul_assoc, grigorievR_ofScalar_mul, sub_mul, one_mul, map_sub, hR,
    show unitZ F G.numE i * g = basis (zmodUnitVec i 1) * g from rfl,
    grigorievR_mul_unit_of_zero hyp i hD g hg hR, sub_zero, smul_zero]

/-- **Fourier annihilator** for `tseitinFourierSys F G χ`. -/
noncomputable def fourierAnnihilator (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    DegreeAnnihilator F G.numE G.numE d (tseitinFourierSys F G χ) where
  gen := unitZ F G.numE
  R := grigorievR F G χ d
  gen_wt := algSupportWtLe_unitZ
  R_one := by rw [grigorievR_one hyp]; exact galg_one_ne_zero
  step i D g hD hg hR := grigorievR_mul_unit_of_zero hyp i hD g hg hR
  ax f hf _ := by
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf
      change grigorievR F G χ d (fourierEval F G.numE (MvPolynomial.X e ^ 2 - 1)) = 0
      rw [fourierEval_edge, map_zero]
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
      exact grigorievR_fourierVertex hyp v (hΔ v)

/-- **Boolean annihilator** for `tseitinPolySys F G χ`. -/
noncomputable def boolAnnihilator (h2 : (2 : F) ≠ 0) (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    DegreeAnnihilator F G.numE G.numE d (tseitinPolySys F G χ) where
  gen := boolGen F G.numE
  R := grigorievR F G χ d
  gen_wt := algSupportWtLe_boolGen
  R_one := by rw [grigorievR_one hyp]; exact galg_one_ne_zero
  step i D g hD hg hR := grigorievR_boolGen_step hyp i D g hD hg hR
  ax f hf _ := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    exact grigorievR_boolVertex h2 hyp v (hΔ v)

/-- **CNF annihilator** for the clause polynomials of `tseitinCNF G χ`. -/
noncomputable def cnfAnnihilator (h2 : (2 : F) ≠ 0) (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    DegreeAnnihilator F G.numE G.numE d ((tseitinCNF G χ).map (clausePoly F)) where
  gen := boolGen F G.numE
  R := grigorievR F G χ d
  gen_wt := algSupportWtLe_boolGen
  R_one := by rw [grigorievR_one hyp]; exact galg_one_ne_zero
  step i D g hD hg hR := grigorievR_boolGen_step hyp i D g hD hg hR
  ax f hf _ := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    exact grigorievR_boolEval_clausePoly h2 hyp hΔ hc

/-- **Grigoriev's (1998) `NS` degree lower bound for Tseitin (`grigoriev_tseitin_ns_degree_lb`).**
Over every field with `2 ≠ 0`, if `GrigorievHyp G E d` holds and all vertex degrees are `≤ d`,
every Nullstellensatz refutation of the `{±1}` system, of the `{0,1}` parity system, and of the
CNF clause polynomials has degree `> d`. -/
theorem grigoriev_tseitin_ns_degree_lb (h2 : (2 : F) ≠ 0) (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    (∀ π : FourierNSRefutation (tseitinFourierSys F G χ), d < π.deg) ∧
    (∀ π : AlgNSRefutation F (tseitinPolySys F G χ), d < π.deg) ∧
    (∀ π : AlgNSRefutation F ((tseitinCNF G χ).map (clausePoly F)), d < π.deg) :=
  ⟨fun π => (fourierAnnihilator hyp hΔ).fourierNS_deg_gt (fun i => fourierEval_edge i) π,
    fun π => (boolAnnihilator h2 hyp hΔ).algNS_deg_gt (fun i => boolEval_boolAxiom h2 i) π,
    fun π => (cnfAnnihilator h2 hyp hΔ).algNS_deg_gt (fun i => boolEval_boolAxiom h2 i) π⟩

/-- **Buss–Grigoriev–Impagliazzo–Pitassi `PC` degree lower bound for Tseitin
(`grigoriev_tseitin_pc_degree_lb`).** Under the same hypotheses, every Polynomial Calculus
refutation of the `{±1}` system, of the parity system, and of the CNF, and every `PCR`
refutation of the CNF, has degree `> d`. -/
theorem grigoriev_tseitin_pc_degree_lb (h2 : (2 : F) ≠ 0) (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    (∀ π : FourierPCProof (tseitinFourierSys F G χ), d < π.deg) ∧
    (∀ π : PCProof F (tseitinPolySys F G χ), d < π.deg) ∧
    (∀ π : PCProof F ((tseitinCNF G χ).map (clausePoly F)), d < π.deg) ∧
    (∀ π : PCRProof F (tseitinCNF G χ), d < π.deg) := by
  have hcnf : ∀ π : PCProof F ((tseitinCNF G χ).map (clausePoly F)), d < π.deg := fun π =>
    (cnfAnnihilator h2 hyp hΔ).pc_deg_gt (fun i => boolEval_boolAxiom h2 i) π
  refine ⟨fun π => (fourierAnnihilator hyp hΔ).fourierPC_deg_gt (fun i => fourierEval_edge i) π,
    fun π => (boolAnnihilator h2 hyp hΔ).pc_deg_gt (fun i => boolEval_boolAxiom h2 i) π,
    hcnf, fun π => ?_⟩
  obtain ⟨π', hdeg, _⟩ := pcr_to_pc (fun _ => (0 : Fin 1)) π
  exact lt_of_lt_of_le (hcnf π') hdeg

end TseitinAnnihilators

/-! ## Section 4: The Explicit Constant-Degree Expander -/

section Explicit

/-- The Tseitin graph of the explicit Margulis–Gabber–Galil-type expander on `n` vertices. -/
abbrev explicitTseitinGraph (n : Nat) : TseitinGraph := simpleGraphToTseitin (explicitMGTGraph n)

-- Helper: membership in `simpleGraphEdges`.
private theorem mem_simpleGraphEdges' {n : Nat} (G : SimpleGraphSpec n) (p : Fin n × Fin n) :
    p ∈ simpleGraphEdges G ↔ p.1.val < p.2.val ∧ G.adj p.1 p.2 = true := by
  simp only [simpleGraphEdges, List.mem_filter, List.mem_flatMap, List.mem_map,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p.1, List.mem_finRange p.1, p.2, List.mem_finRange p.2, Prod.eta p⟩, h1, h2⟩

-- Helper: every adjacency of `G` is realised by an edge of `simpleGraphToTseitin G`.
private theorem exists_edge_of_adj {n : Nat} (G : SimpleGraphSpec n) {a b : Fin n}
    (hadj : G.adj a b = true) :
    ∃ e : Fin (simpleGraphToTseitin G).numE,
      (simpleGraphToTseitin G).endpoints e = (a, b) ∨
        (simpleGraphToTseitin G).endpoints e = (b, a) := by
  have hne : a ≠ b := fun heq => by subst heq; rw [G.irrefl a] at hadj; cases hadj
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp
      ((mem_simpleGraphEdges' G (a, b)).mpr ⟨hlt, hadj⟩)
    exact ⟨⟨idx, hlt_len⟩, Or.inl hidx⟩
  · have hadj' : G.adj b a = true := by rw [G.symm]; exact hadj
    obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp
      ((mem_simpleGraphEdges' G (b, a)).mpr ⟨hgt, hadj'⟩)
    exact ⟨⟨idx, hlt_len⟩, Or.inr hidx⟩

/-- `simpleGraphToTseitin` preserves connectivity. -/
theorem simpleGraphToTseitin_isConnected {n : Nat} (G : SimpleGraphSpec n)
    (hconn : GraphConnected G) : IsConnected (simpleGraphToTseitin G) := by
  intro (u : Fin n) (v : Fin n)
  have hreach := hconn u v
  induction hreach with
  | refl _ => exact .nil _
  | @step a b c _ hadj _ ih =>
      obtain ⟨e, he⟩ := exists_edge_of_adj G hadj
      exact .step e he ih

/-- In `simpleGraphToTseitin G`, the number of outer neighbours of `X` is at most the weight of
`∂X`: the outer endpoint map sends the boundary edges onto the outer neighbours. -/
theorem extNbrs_length_le_zmodWt_cutVec {n : Nat} (G : SimpleGraphSpec n) (X : Finset (Fin n)) :
    (extNbrs G X.toList).length ≤ zmodWt (cutVec (simpleGraphToTseitin G) X) := by
  classical
  let T := simpleGraphToTseitin G
  let outer : Fin T.numE → Fin n := fun e =>
    if (T.endpoints e).1 ∈ X then (T.endpoints e).2 else (T.endpoints e).1
  have hnd : (extNbrs G X.toList).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : (extNbrs G X.toList).toFinset ⊆
      (Finset.univ.filter fun e => cutVec T X e ≠ 0).image outer := by
    intro w hw
    obtain ⟨hwX, u, huX, hadj⟩ := (mem_extNbrs_iff G X.toList w).mp (List.mem_toFinset.mp hw)
    have hwX' : w ∉ X := fun h => hwX (Finset.mem_toList.mpr h)
    have huX' : u ∈ X := Finset.mem_toList.mp huX
    obtain ⟨e, he⟩ := exists_edge_of_adj G hadj
    refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change ind X (T.endpoints e).1 + ind X (T.endpoints e).2 ≠ 0
      rcases he with he | he <;> rw [he] <;> simp [ind, huX', hwX', zmod2_one_add_one]
    · change (if (T.endpoints e).1 ∈ X then (T.endpoints e).2 else (T.endpoints e).1) = w
      rcases he with he | he <;> rw [he]
      · exact ite_eq_left_of_eq_true _ _ (eq_true huX')
      · exact ite_eq_right_of_eq_false _ _ (eq_false hwX')
  calc (extNbrs G X.toList).toFinset.card
      ≤ ((Finset.univ.filter fun e => cutVec T X e ≠ 0).image outer).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun e => cutVec T X e ≠ 0).card := Finset.card_image_le
    _ = zmodWt (cutVec T X) := rfl

/-- **Explicit middle-range expansion.** For `n ≥ 64`, every vertex set `U` of the explicit
expander with `n / 3 < |U| ≤ 2n / 3` has boundary weight at least `n / 93`. -/
theorem explicit_cutVec_expansion (n : Nat) (hn : 64 ≤ n) (U : Finset (Fin n))
    (hlo : n / 3 < U.card) (hhi : U.card ≤ 2 * n / 3) :
    n / 93 ≤ zmodWt (cutVec (explicitTseitinGraph n) U) := by
  have hexp := explicitMGTGraph_vertexExpander n hn
  have key : ∀ X : Finset (Fin n), 1 ≤ X.card → X.card ≤ n / 2 →
      X.card ≤ 31 * zmodWt (cutVec (explicitTseitinGraph n) X) := by
    intro X h1 h2
    have h := hexp X.toList (Finset.nodup_toList X) (by rwa [Finset.length_toList])
      (by rwa [Finset.length_toList])
    rw [Finset.length_toList] at h
    exact le_trans h (Nat.mul_le_mul_left 31 (extNbrs_length_le_zmodWt_cutVec _ X))
  by_cases hhalf : U.card ≤ n / 2
  · have h := key U (by omega) hhalf
    omega
  · have hc : (Uᶜ : Finset (Fin n)).card = n - U.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have h := key Uᶜ (by omega) (by omega)
    have h' : Uᶜ.card ≤ 31 * zmodWt (cutVec (explicitTseitinGraph n) U) := by
      convert h using 3
      exact (cutVec_compl (G := explicitTseitinGraph n) U).symm
    omega

/-- `GrigorievHyp` for the explicit expander with `E = n / 93` and any `d` with `2d < n / 93`. -/
theorem explicit_grigorievHyp (n : Nat) (hn : 64 ≤ n) (d : Nat) (hd : 2 * d < n / 93) :
    GrigorievHyp (explicitTseitinGraph n) (n / 93) d where
  conn := simpleGraphToTseitin_isConnected _ (explicitMGTGraph_connected n (by omega))
  three_le := by change 3 ≤ n; omega
  expansion U hlo hhi := explicit_cutVec_expansion n hn U hlo hhi
  two_d_lt := hd

/-- **Grigoriev's linear degree lower bounds on explicit expanders
(`grigoriev_explicit_tseitin_degree_lb`).** For every field `F` with `2 ≠ 0`, every `n ≥ 4200`,
and every odd charge `χ` on `G = simpleGraphToTseitin (explicitMGTGraph n)` (degree `≤ 22`,
`≤ 22n` edges), every `NS`, `PC`, and `PCR` refutation of the Tseitin formula on `G` (in the
`{±1}`, `{0,1}`-parity, and CNF encodings) has degree `> (n / 93 - 1) / 2`. -/
theorem grigoriev_explicit_tseitin_degree_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n : Nat)
    (hn : 4200 ≤ n) (χ : Fin (explicitTseitinGraph n).numV → Bool)
    (hodd : totalCharge (explicitTseitinGraph n) χ = true) :
    (∀ π : FourierNSRefutation (tseitinFourierSys F (explicitTseitinGraph n) χ),
      (n / 93 - 1) / 2 < π.deg) ∧
    (∀ π : AlgNSRefutation F (tseitinPolySys F (explicitTseitinGraph n) χ),
      (n / 93 - 1) / 2 < π.deg) ∧
    (∀ π : AlgNSRefutation F ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly F)),
      (n / 93 - 1) / 2 < π.deg) ∧
    (∀ π : FourierPCProof (tseitinFourierSys F (explicitTseitinGraph n) χ),
      (n / 93 - 1) / 2 < π.deg) ∧
    (∀ π : PCProof F (tseitinPolySys F (explicitTseitinGraph n) χ), (n / 93 - 1) / 2 < π.deg) ∧
    (∀ π : PCProof F ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly F)),
      (n / 93 - 1) / 2 < π.deg) ∧
    (∀ π : PCRProof F (tseitinCNF (explicitTseitinGraph n) χ), (n / 93 - 1) / 2 < π.deg) := by
  have hyp := explicit_grigorievHyp n (by omega) ((n / 93 - 1) / 2) (by omega)
  have hΔ : ∀ v, (incEdges (explicitTseitinGraph n) v).length ≤ (n / 93 - 1) / 2 := fun v =>
    le_trans ((explicit_mgt_tseitin_dagRes_exp_lb n (by omega) χ hodd).1 v) (by omega)
  obtain ⟨h1, h2', h3⟩ := grigoriev_tseitin_ns_degree_lb (χ := χ) h2 hyp hΔ
  obtain ⟨h4, h5, h6, h7⟩ := grigoriev_tseitin_pc_degree_lb (χ := χ) h2 hyp hΔ
  exact ⟨h1, h2', h3, h4, h5, h6, h7⟩

/-- **Clean linear form:** under the hypotheses of `grigoriev_explicit_tseitin_degree_lb`, every
`NS`, `PC`, and `PCR` refutation has degree `> n / 200`. -/
theorem grigoriev_explicit_tseitin_degree_lb_linear {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (n : Nat) (hn : 4200 ≤ n) (χ : Fin (explicitTseitinGraph n).numV → Bool)
    (hodd : totalCharge (explicitTseitinGraph n) χ = true) :
    (∀ π : FourierNSRefutation (tseitinFourierSys F (explicitTseitinGraph n) χ),
      n / 200 < π.deg) ∧
    (∀ π : AlgNSRefutation F (tseitinPolySys F (explicitTseitinGraph n) χ), n / 200 < π.deg) ∧
    (∀ π : FourierPCProof (tseitinFourierSys F (explicitTseitinGraph n) χ), n / 200 < π.deg) ∧
    (∀ π : PCProof F (tseitinPolySys F (explicitTseitinGraph n) χ), n / 200 < π.deg) ∧
    (∀ π : PCRProof F (tseitinCNF (explicitTseitinGraph n) χ), n / 200 < π.deg) := by
  obtain ⟨h1, h2', _, h4, h5, _, h7⟩ := grigoriev_explicit_tseitin_degree_lb h2 n hn χ hodd
  have hle : n / 200 ≤ (n / 93 - 1) / 2 := by omega
  exact ⟨fun π => lt_of_le_of_lt hle (h1 π), fun π => lt_of_le_of_lt hle (h2' π),
    fun π => lt_of_le_of_lt hle (h4 π), fun π => lt_of_le_of_lt hle (h5 π),
    fun π => lt_of_le_of_lt hle (h7 π)⟩

/-- Every clause of `parityClausesAux vs t` has at most `|vs|` literals. -/
theorem parityClausesAux_length_le' {m : Nat} (vs : List (Fin m)) :
    ∀ (t : Bool) (c : Clause m), c ∈ parityClausesAux vs t → c.length ≤ vs.length := by
  induction vs with
  | nil =>
      intro t c hc
      cases t with
      | false => simp [parityClausesAux] at hc
      | true =>
          simp only [parityClausesAux, ↓reduceIte, List.mem_singleton] at hc
          subst hc
          exact le_rfl
  | cons v vs ih =>
      intro t c hc
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
      · exact Nat.succ_le_succ (ih _ c' hc')
      · exact Nat.succ_le_succ (ih _ c' hc')

/-- A connected Tseitin graph with at least two vertices has an edge. -/
theorem numE_pos_of_connected {G : TseitinGraph} (hconn : IsConnected G) (hV : 2 ≤ G.numV) :
    0 < G.numE := by
  have key : ∀ a b : Fin G.numV, Walk G a b → a ≠ b → 0 < G.numE := by
    intro a b hw
    cases hw with
    | nil => intro h; exact absurd rfl h
    | step e _ _ => intro _; exact Fin.pos e
  exact key ⟨0, by omega⟩ ⟨1, by omega⟩ (hconn _ _) (fun h => by simp [Fin.ext_iff] at h)

/-- **Grigoriev's explicit `2^{Ω(n)}` `PCR` size lower bound
(`grigoriev_explicit_tseitin_pcr_size_lb`).** Under the hypotheses of
`grigoriev_explicit_tseitin_degree_lb`, every `PCR` refutation of the Tseitin CNF on the explicit
expander has at least `2 ^ (((n / 93 - 1) / 2 - 22)² / (176 n))` monomials, by the
Impagliazzo–Pudlák–Sgall size–degree relation (`pcr_degree_to_monomial_size_lb`). -/
theorem grigoriev_explicit_tseitin_pcr_size_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n : Nat)
    (hn : 4200 ≤ n) (χ : Fin (explicitTseitinGraph n).numV → Bool)
    (hodd : totalCharge (explicitTseitinGraph n) χ = true)
    (π : PCRProof F (tseitinCNF (explicitTseitinGraph n) χ)) :
    2 ^ (((n / 93 - 1) / 2 - 22) ^ 2 / (176 * n)) ≤ π.size := by
  have hmin : ∀ π' : PCRProof F (tseitinCNF (explicitTseitinGraph n) χ),
      (n / 93 - 1) / 2 + 1 ≤ π'.deg := fun π' =>
    (grigoriev_explicit_tseitin_degree_lb h2 n hn χ hodd).2.2.2.2.2.2 π'
  have hips := PNP.PCRSizeDegreeTradeoff.pcr_degree_to_monomial_size_lb hmin π
  have hexpl := explicit_mgt_tseitin_dagRes_exp_lb n (by omega) χ hodd
  have hΔ : ∀ v, (incEdges (explicitTseitinGraph n) v).length ≤ 22 := hexpl.1
  have hE : (explicitTseitinGraph n).numE ≤ 22 * n := hexpl.2.1
  have hmax : PNP.PCRMultilinearizationCore.cnfMaxLen (tseitinCNF (explicitTseitinGraph n) χ)
      ≤ 22 := by
    refine PNP.PCRMultilinearizationCore.cnfMaxLen_le_of_all fun c hc => ?_
    rw [tseitinCNF, List.mem_flatMap] at hc
    obtain ⟨v, _, hcv⟩ := hc
    exact le_trans (parityClausesAux_length_le' _ _ c hcv) (hΔ v)
  have hEpos : 0 < (explicitTseitinGraph n).numE :=
    numE_pos_of_connected (explicit_grigorievHyp n (by omega) 0 (by omega)).conn
      (by change 2 ≤ n; omega)
  refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hips
  have hsq : ((n / 93 - 1) / 2 - 22) ^ 2 ≤ ((n / 93 - 1) / 2 + 1 -
      (PNP.PCRMultilinearizationCore.cnfMaxLen (tseitinCNF (explicitTseitinGraph n) χ) + 1)) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  exact Nat.div_le_div hsq (by omega) (by omega)

end Explicit

end PNP.GrigorievLinearNSAndPCLowerBound
